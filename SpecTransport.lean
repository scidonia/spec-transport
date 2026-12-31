/-
`spec-transport` — language-independent interfaces, adapters, graph laws and
experiments for verified specification translations across C, Zig and LLVM.
-/

import SpecTransport.Smoke
import SpecTransport.Core.Interface
import SpecTransport.Core.Correspondence
import SpecTransport.Core.OpenCTTBridge
import SpecTransport.Pack.Spec
import SpecTransport.Pack.Zig
import SpecTransport.Pack.C
import SpecTransport.Pack.OpenCTT
import SpecTransport.Pack.CToZig
import SpecTransport.Pack.Diamond
import SpecTransport.Pack.LLVM
import SpecTransport.Pack.ZigToLLVM
import SpecTransport.Pack.SameType
import SpecTransport.Tests.LLVMControls
import SpecTransport.Tests.Negative
import SpecTransport.Tests.Counterexamples
import SpecTransport.Tests.Axioms
