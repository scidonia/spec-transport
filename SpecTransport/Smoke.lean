/-
Smoke imports for the three pinned language repositories and the shared
LeanLLVM copy.

Each import is the actual submodule the handoff names, not a root facade. A
build of this module proves that the resolved package graph contains one
LeanLLVM copy and that the native public projections are importable together.
-/

import Sealean.External
import Zigolean.Theory.Source.Contracts.PackNonzero
import Zigolean.Lowering.Pack.Loop
import Zigolean.Lowering.Pack.Compose
import LeanLLVM.Refinement.Relation
