/// The program id of the leaf (`guest/elf/pico-lean-leaf.elf`): the eight words of the id
/// `pico-lean vkey` prints for it, in order, each word eight hex digits. `guest/build-elfs.sh`
/// writes this file from the leaf ELF before it builds the aggregator, and a test holds it to
/// the committed leaf ELF.
pub const LEAF_ID: [u32; 8] = [
    0x75d34f5a, 0x171df447, 0x58ca2cbf, 0x67879401, 0x74dce38a, 0x74092b08, 0x05b24da7, 0x13b6dd6a,
];
