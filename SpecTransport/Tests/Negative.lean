/-
Counterexample for the reversed-prefix mutation: the same count and byte sum
with a different ordered destination prefix.
-/

import SpecTransport.Pack.Spec

namespace SpecTransport.Tests
open SpecTransport.Pack

def reversedPrefixF (p : PackInput) : PackOutcome :=
  let u := retained p.1
  (u.length, p.1, u.reverse ++ p.2.drop u.length)

def bytesSum (xs : List UInt8) : Nat := xs.foldl (fun a b => a + b.toNat) 0

theorem reversed_prefix_counterexample :
    SpecTransport.Tests.reversedPrefixF ([7, 0, 9], [40, 41, 42, 43]) =
        (2, [7, 0, 9], [9, 7, 42, 43]) ∧
      SpecTransport.Pack.packF ([7, 0, 9], [40, 41, 42, 43]) =
        (2, [7, 0, 9], [7, 9, 42, 43]) ∧
      SpecTransport.Tests.bytesSum
          (SpecTransport.Tests.reversedPrefixF ([7, 0, 9], [40, 41, 42, 43])).2.2 =
        SpecTransport.Tests.bytesSum
          (SpecTransport.Pack.packF ([7, 0, 9], [40, 41, 42, 43])).2.2 ∧
      (SpecTransport.Tests.reversedPrefixF ([7, 0, 9], [40, 41, 42, 43])).2.2[0]? =
        some 9 ∧
      (SpecTransport.Pack.packF ([7, 0, 9], [40, 41, 42, 43])).2.2[0]? =
        some 7 := by
  unfold reversedPrefixF packF retained bytesSum
  decide

end SpecTransport.Tests
