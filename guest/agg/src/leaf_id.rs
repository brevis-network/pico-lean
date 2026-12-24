/// The program id of the leaf (`guest/elf/pico-lean-leaf.elf`): the eight words of the id
/// `pico-lean vkey` prints for it, in order, each word eight hex digits. `guest/build-elfs.sh`
/// writes this file from the leaf ELF before it builds the aggregator, and a test holds it to
/// the committed leaf ELF.
pub const LEAF_ID: [u32; 8] = [
    0x35dcbcfe, 0x2f8f606a, 0x1e9a66d0, 0x317dac62, 0x5226cf74, 0x393a7a33, 0x4239c2b9, 0x464bf6cd,
];
