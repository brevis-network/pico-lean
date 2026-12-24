/-!
Proofs that hold by the kernel's reading of a string literal: `""` is `String.ofList []`. The
checker builds that reading from five names of the export (`Char`, `Char.ofNat`, `List.nil`,
`List.cons`, `String.ofList`) and gives up if one is missing; for the empty string it looks up
none of `Char.ofNat` and `List.cons` in the environment. Unlike the other files here this one
uses Lean's library, since Lean does not let a file declare `String` itself.
-/

theorem Priv.written : String.ofList [] = "" := rfl

theorem Priv.read : "" = String.ofList [] := rfl

theorem Priv.target : String.ofList [] = "" ∧ "" = String.ofList [] := ⟨Priv.written, Priv.read⟩
