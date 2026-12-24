/// The program id of the leaf (`guest/elf/pico-lean-leaf.elf`): the eight words of the id
/// `pico-lean vkey` prints for it, in order, each word eight hex digits. `guest/build-elfs.sh`
/// writes this file from the leaf ELF before it builds the aggregator, and a test holds it to
/// the committed leaf ELF.
pub const LEAF_ID: [u32; 8] = [
    0x47b07fa0, 0x53c37039, 0x0099867c, 0x6e55c08e, 0x0796a384, 0x786459f1, 0x5821235c, 0x235c2b81,
];
