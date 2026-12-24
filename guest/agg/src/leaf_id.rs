/// The program id of the leaf (`guest/elf/pico-lean-leaf.elf`): the eight words of the id
/// `pico-lean vkey` prints for it, in order, each word eight hex digits. `guest/build-elfs.sh`
/// writes this file from the leaf ELF before it builds the aggregator, and a test holds it to
/// the committed leaf ELF.
pub const LEAF_ID: [u32; 8] = [
    0x1260059d, 0x1d905367, 0x2f8ba729, 0x4bd90fbd, 0x195b4938, 0x3a72522e, 0x39f02488, 0x060628fb,
];
