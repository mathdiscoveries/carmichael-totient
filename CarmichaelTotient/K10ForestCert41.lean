/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import CarmichaelTotient.K10ForestPrimeTable

@[expose] public section

namespace CarmichaelTotient.K10Forest

def forestEntries41 : List (K10CoverKind × K10CertTree) := [
  (.point 120 32, (.lemmaC [] [0] [(2,30)] 0 false [(1,(.power [] 1 (.lemmaC [] [2] [(0,87)] 0 true [(4,(.power [] 4 (.lemmaC [] [0] [(2,9)] 0 false [(6,(.closed [] [0,2,4,6])),(2949,(.closed [] [0,2,2949]))]) (.closed [] [0,2,4]))),(3058,(.closed [] [0,2,3058]))]) (.closed [⟨3147,[2],[(0,115),(1,1)],0,true⟩] [0,2,3147]))),(3143,(.closed [] [0,2,3143]))]))
]

theorem forestCert41_ok :
    checkCoverBatch getK10Prime tenPow60 forestEntries41 = true := by decide

end CarmichaelTotient.K10Forest
