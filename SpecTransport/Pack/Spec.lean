/-
The shared `packNonzero` contract: ordered bytes, retained count, and the
admitted input domain over source and destination buffers.
-/

import SpecTransport.Core.Interface

namespace SpecTransport.Pack

abbrev PackInput := List UInt8 × List UInt8
abbrev PackOutcome := Nat × List UInt8 × List UInt8

def retained (x : List UInt8) : List UInt8 := x.filter (fun b => b != 0)

def packF (p : PackInput) : PackOutcome :=
  let u := retained p.1
  (u.length, p.1, u ++ p.2.drop u.length)

def PackDomain (p : PackInput) : Prop :=
  p.1.length ≤ p.2.length ∧ p.1.length < 2 ^ 64 ∧ p.2.length < 2 ^ 64 ∧
    p.1.length ≤ 2 ^ 63

def packSpec : DirectedSpec PackInput PackOutcome :=
  { domain := PackDomain, fn := packF }

theorem packSpec_witness :
    PackDomain ([7, 0, 9], [40, 41, 42, 43]) ∧
      packF ([7, 0, 9], [40, 41, 42, 43]) = (2, [7, 0, 9], [7, 9, 42, 43]) ∧
      PackDomain ([], []) ∧ packF ([], []) = (0, [], []) := by
  unfold PackDomain
  decide

end SpecTransport.Pack
