/-
Axiom census for the cross-language spec-transport theorems and the pinned
SeaLean source kernel they cite. Every report must name only `propext`,
`Classical.choice` and `Quot.sound`, with no `sorryAx`.
-/

import SpecTransport.Core.Interface
import SpecTransport.Core.Correspondence
import SpecTransport.Core.OpenCTTBridge
import SpecTransport.Pack.Spec
import SpecTransport.Pack.Zig
import SpecTransport.Pack.C
import SpecTransport.Pack.OpenCTT
import SpecTransport.Tests.Negative
import SpecTransport.Tests.Counterexamples
import SpecTransport.Pack.LLVM
import SpecTransport.Pack.ZigToLLVM
import SpecTransport.Pack.SameType
import SpecTransport.Tests.LLVMControls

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
#print axioms SpecTransport.realises_iff_realisesOn
#print axioms SpecTransport.agree_iff_validated
#print axioms SpecTransport.agree_symm
#print axioms SpecTransport.realisesOn_unique
#print axioms SpecTransport.agree_of_realisesOn
#print axioms SpecTransport.exists_common_realisesOfAgree
#print axioms SpecTransport.common_realises_unique
#print axioms SpecTransport.agree_iff_exists_unique_common_realises
#print axioms SpecTransport.realisesOn_agree_iff
#print axioms SpecTransport.openCTT_same_iff_agree
#print axioms SpecTransport.openCTT_same_iff_validated
#print axioms SpecTransport.agree_trans
#print axioms SpecTransport.openCTT_supports_iff
#print axioms SpecTransport.openCTT_shared_behaviour_absent_in_zig
#print axioms SpecTransport.Pack.cPackNeutralDecode_unique
#print axioms SpecTransport.Pack.cPackNeutralDecode_iff_pack
#print axioms SpecTransport.Pack.cPack_neutral_observation_eq_packF
#print axioms SpecTransport.Pack.cPack_returnsOfTotal
#print axioms SpecTransport.Pack.zigNeutralDecode_unique
#print axioms SpecTransport.Pack.zigNeutralDecode_iff_pack
#print axioms SpecTransport.Pack.zig_neutral_observation_eq_packF
#print axioms SpecTransport.Pack.zigPack_returnsOfTotal
#print axioms SpecTransport.Pack.pack_c_zig_agree
#print axioms SpecTransport.Pack.pack_c_zig_same
#print axioms SpecTransport.Pack.pack_taggedPER_c_mem_iff
#print axioms SpecTransport.Pack.zig_realises_of_c_agree
#print axioms SpecTransport.Tests.no_copy_second_behaviour
#print axioms SpecTransport.Tests.zero_no_copy_counterexample
#print axioms SpecTransport.Tests.reversed_prefix_observation_counterexample
#print axioms SpecTransport.Tests.missing_middle_state_vacuity
#print axioms SpecTransport.Tests.safety_without_returns_uniqueness_failure
#print axioms SpecTransport.Tests.domain_restricted_equality_failure
#print axioms Sealean.C.Source.cPackProgram_check
#print axioms Sealean.C.Source.cPackProgram_typed
#print axioms Sealean.C.Source.cPack_satisfies
#print axioms Sealean.C.Source.cPack_result
#print axioms OpenCTT.same_symm
#print axioms OpenCTT.same_trans
#print axioms OpenCTT.taggedPER_mem_at_iff
#print axioms OpenCTT.sameComp_iff
#print axioms OpenCTT.sameComp_eq_iff_supportCoverage
#print axioms OpenCTT.KeepClear.clear_endpoints_same
#print axioms OpenCTT.KeepClear.no_zig_witness_for_clear
#print axioms OpenCTT.KeepClear.completed_triangles_commute
#print axioms OpenCTT.KeepClear.zig_factorisation_fails
#print axioms SpecTransport.Pack.llvmNeutralDecode_unique
#print axioms SpecTransport.Pack.llvmPack_returnsOfTotal
#print axioms SpecTransport.Pack.llvmPack_covers
#print axioms SpecTransport.Pack.llvmPack_witness
#print axioms SpecTransport.Pack.llvmRepresent_of_placed
#print axioms SpecTransport.Pack.llvm_neutralDecode_of_PackFinished
#print axioms SpecTransport.Pack.llvmPack_realises
#print axioms SpecTransport.Pack.llvm_zig_agree
#print axioms SpecTransport.Pack.pack_zig_llvm_same
#print axioms SpecTransport.Pack.pack_c_llvm_same_and_agree
#print axioms SpecTransport.Pack.packFamilyLLVM_preserves_old
#print axioms SpecTransport.Pack.packFamilyLLVM_llvm_mem_iff
#print axioms SpecTransport.Pack.pack_three_language_relation
#print axioms SpecTransport.Pack.llvmNoCopy_realises
#print axioms SpecTransport.Pack.llvm_no_copy_tagged_and_distinct
#print axioms SpecTransport.Tests.llvm_decoder_mutation_controls
#print axioms SpecTransport.Tests.llvm_ub_and_divergence_controls
#print axioms Zigolean.Lowering.Pack.pack_lower
#print axioms Zigolean.Lowering.Pack.pack_lower_satisfies
