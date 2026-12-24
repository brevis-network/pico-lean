/// The program id of the leaf (`guest/elf/pico-lean-leaf.elf`): the eight words of the id
/// `pico-lean vkey` prints for it, in order, each word eight hex digits. `guest/build-elfs.sh`
/// writes this file from the leaf ELF before it builds the aggregator, and a test holds it to
/// the committed leaf ELF.
pub const LEAF_ID: [u32; 8] = [
    0x652efed2, 0x0d542b90, 0x767f85f4, 0x75f0dedb, 0x4dd41a72, 0x48f85993, 0x38f7a508, 0x470cf6ce,
];
