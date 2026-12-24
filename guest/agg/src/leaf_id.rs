/// The program id of the leaf (`guest/elf/pico-lean-leaf.elf`): the eight words of the id
/// `pico-lean vkey` prints for it, in order, each word eight hex digits. `guest/build-elfs.sh`
/// writes this file from the leaf ELF before it builds the aggregator, and a test holds it to
/// the committed leaf ELF.
pub const LEAF_ID: [u32; 8] = [
    0x0d8b7df0, 0x57bfe7d0, 0x201cc0c1, 0x16552735, 0x77464b99, 0x21cf1bd9, 0x492b88c8, 0x6bb319a5,
];
