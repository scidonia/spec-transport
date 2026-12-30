import SpecTransport.Pack.Spec
import SpecTransport.Pack.C
import SpecTransport.Pack.Zig

/-!
Two-route agreement obligations for `packSpec`, not asserted by a declaration
in this module:

- `pack_paths_agree`: on the shared domain `PackDomain`, the direct
  C-to-LLVM specification and the C-to-Zig-to-LLVM specification agree on
  public obligations after decoding.
- `pack_candidates_agree`: a client proved once against the common public
  observation reuses its result on either accepted candidate.
-/
