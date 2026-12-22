#!/usr/bin/env python3
"""Load sampler for run.sh: every INTERVAL s append one TSV row to OUT until SIGTERM.
Reads /proc only (never pgrep). foreign_cores = busy cores on the host not owned by the
process tree rooted at ROOT_PID. Usage: sampler.py ROOT_PID INTERVAL OUT [GPU_INDEX]"""
import os, signal, subprocess, sys, time

root, interval, out = int(sys.argv[1]), float(sys.argv[2]), sys.argv[3]
gpu = sys.argv[4] if len(sys.argv) > 4 else ""
hz = os.sysconf("SC_CLK_TCK")
stop = False


def on_term(*_):
    global stop
    stop = True


signal.signal(signal.SIGTERM, on_term)
signal.signal(signal.SIGINT, on_term)


def host_busy():
    f = open("/proc/stat").readline().split()[1:]
    v = list(map(int, f))
    idle = v[3] + (v[4] if len(v) > 4 else 0)
    return sum(v[:8]) - idle  # jiffies, all cores


def tree_ticks():
    ppid, ticks = {}, {}
    for d in os.listdir("/proc"):
        if not d.isdigit():
            continue
        try:
            s = open(f"/proc/{d}/stat").read()
            r = s[s.rindex(")") + 2:].split()
            ppid[int(d)] = int(r[1])
            ticks[int(d)] = sum(int(x) for x in r[11:15])  # utime stime cutime cstime
        except Exception:
            continue
    mine, grew = {root}, True
    while grew:
        grew = False
        for p, pp in ppid.items():
            if pp in mine and p not in mine:
                mine.add(p); grew = True
    return sum(ticks.get(p, 0) for p in mine), len(mine)


def mem_avail_gib():
    for l in open("/proc/meminfo"):
        if l.startswith("MemAvailable"):
            return int(l.split()[1]) / 2**20
    return -1


def gpu_info():
    if not gpu:
        return "-", "-"
    try:
        mem = subprocess.run(["nvidia-smi", "-i", gpu, "--query-gpu=memory.used", "--format=csv,noheader,nounits"],
                             capture_output=True, text=True, timeout=10).stdout.strip()
        idx = subprocess.run(["nvidia-smi", "--query-gpu=index,uuid", "--format=csv,noheader"],
                             capture_output=True, text=True, timeout=10).stdout
        uuid = [l.split(",")[1].strip() for l in idx.splitlines() if l.split(",")[0].strip() == gpu][0]
        apps = subprocess.run(["nvidia-smi", "--query-compute-apps=pid,gpu_uuid", "--format=csv,noheader"],
                              capture_output=True, text=True, timeout=10).stdout
        pids = [int(l.split(",")[0]) for l in apps.splitlines() if l.split(",")[1].strip() == uuid]
        # a pid owned by our tree is not foreign; the tree check is done by walking ancestry
        foreign = 0
        for p in pids:
            q, own = p, False
            while q > 1:
                if q == root:
                    own = True; break
                try:
                    q = int(open(f"/proc/{q}/stat").read().rsplit(")", 1)[1].split()[1])
                except Exception:
                    break
            if not own:
                foreign += 1
        return mem, str(foreign)
    except Exception:
        return "?", "?"


with open(out, "a") as o:
    o.write("epoch\tload1\thost_busy_cores\tmine_cores\tforeign_cores\tmine_procs\tmem_avail_gib\tgpu_mem_mib\tgpu_foreign_procs\n")
    pb, pt = host_busy(), tree_ticks()[0]
    pw = time.time()
    first = True
    while True:
        t0, wait = time.time(), (2.0 if first else interval)
        while time.time() - t0 < wait and not stop:
            time.sleep(0.5)
        first = False
        now = time.time()
        b, (t, n) = host_busy(), tree_ticks()
        dt = max(now - pw, 1e-6)
        busy = (b - pb) / hz / dt
        mine = max(0.0, (t - pt) / hz / dt)
        gm, gf = gpu_info()
        o.write(f"{now:.0f}\t{os.getloadavg()[0]:.1f}\t{busy:.1f}\t{mine:.1f}\t{max(0.0, busy - mine):.1f}\t{n}\t{mem_avail_gib():.0f}\t{gm}\t{gf}\n")
        o.flush()
        pb, pt, pw = b, t, now
        if stop:
            break
