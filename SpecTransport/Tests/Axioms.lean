/-
Axiom census for the cross-language spec-transport theorems and the pinned
SeaLean source kernel they cite. Every report must name only `propext`,
`Classical.choice` and `Quot.sound`, with no `sorryAx`.
-/

import SpecTransport.Core.Interface
import SpecTransport.Pack.Spec
import SpecTransport.Pack.Zig
import SpecTransport.Pack.C
import SpecTransport.Tests.Negative

#print axioms SpecTransport.LanguageModel.observes_unique
#print axioms SpecTransport.validated_of_realises
#print axioms SpecTransport.Pack.packSpec_witness
#print axioms SpecTransport.Pack.countNZ_eq_retained_length
#print axioms SpecTransport.Pack.nthNZ_eq_retained_get
#print axioms SpecTransport.Pack.packPost_ordered_prefix
#print axioms SpecTransport.Pack.zig_terminatesTo_allMaximal
#print axioms SpecTransport.Pack.zigPack_covers
#print axioms SpecTransport.Pack.zig_control_realises
#print axioms SpecTransport.Pack.cPack_covers
#print axioms SpecTransport.Pack.cPack_realises
#print axioms SpecTransport.Tests.reversed_prefix_counterexample
#print axioms Sealean.C.Source.cPackProgram_check
#print axioms Sealean.C.Source.cPackProgram_typed
#print axioms Sealean.C.Source.cPack_satisfies
#print axioms Sealean.C.Source.cPack_result
