/// The program id of the leaf (`guest/elf/pico-lean-leaf.elf`): the eight words of the id
/// `pico-lean vkey` prints for it, in order, each word eight hex digits. `guest/build-elfs.sh`
/// writes this file from the leaf ELF before it builds the aggregator, and a test holds it to
/// the committed leaf ELF.
pub const LEAF_ID: [u32; 8] = [
    0x708733ed, 0x2e9320d5, 0x1d6ed4e8, 0x116cf22a, 0x085ac1c3, 0x69af16d0, 0x608497b2, 0x44cee2ef,
];
