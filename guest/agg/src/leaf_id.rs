/// The program id of the leaf (`guest/elf/pico-lean-leaf.elf`): the eight words of the id
/// `pico-lean vkey` prints for it, in order, each word eight hex digits. `guest/build-elfs.sh`
/// writes this file from the leaf ELF before it builds the aggregator, and a test holds it to
/// the committed leaf ELF.
pub const LEAF_ID: [u32; 8] = [
    0x21b9aded, 0x4e36bad9, 0x56295aca, 0x74136b1f, 0x21510df4, 0x59e49de6, 0x39cd3d6e, 0x726e1c98,
];
