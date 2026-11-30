/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import CarmichaelTotient.K10ForestPrimeData1
public import CarmichaelTotient.K10ForestPrimeData2
public import CarmichaelTotient.K10ForestPrimeData3
public import CarmichaelTotient.K10ForestPrimeData4

@[expose] public section

namespace CarmichaelTotient.K10Forest

/-- Complete radix tree of all 3154 primes used in the `K = 60` `k = 10` descent forest. -/
def k10PrimeTree : BinTree Nat :=
  .node 2 (.node 3 k10PrimeSub0 k10PrimeSub1) (.node 5 k10PrimeSub2 k10PrimeSub3)

/-- Total prime lookup function returning `2` outside `[0, 3154)`. -/
def getK10Prime (idx : Nat) : Nat :=
  if Nat.blt idx 3154 then k10PrimeTree.getD 2 idx else 2

theorem getK10Prime_zero : getK10Prime 0 = 2 := by decide
theorem getK10Prime_two : getK10Prime 2 = 5 := by decide

end CarmichaelTotient.K10Forest
