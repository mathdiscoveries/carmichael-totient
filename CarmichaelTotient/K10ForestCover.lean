/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import CarmichaelTotient.K10ForestCert01
public import CarmichaelTotient.K10ForestCert02
public import CarmichaelTotient.K10ForestCert03
public import CarmichaelTotient.K10ForestCert04
public import CarmichaelTotient.K10ForestCert05
public import CarmichaelTotient.K10ForestCert06
public import CarmichaelTotient.K10ForestCert07
public import CarmichaelTotient.K10ForestCert08
public import CarmichaelTotient.K10ForestCert09
public import CarmichaelTotient.K10ForestCert10
public import CarmichaelTotient.K10ForestCert11
public import CarmichaelTotient.K10ForestCert12
public import CarmichaelTotient.K10ForestCert13
public import CarmichaelTotient.K10ForestCert14
public import CarmichaelTotient.K10ForestCert15
public import CarmichaelTotient.K10ForestCert16
public import CarmichaelTotient.K10ForestCert17
public import CarmichaelTotient.K10ForestCert18
public import CarmichaelTotient.K10ForestCert19
public import CarmichaelTotient.K10ForestCert20
public import CarmichaelTotient.K10ForestCert21
public import CarmichaelTotient.K10ForestCert22
public import CarmichaelTotient.K10ForestCert23
public import CarmichaelTotient.K10ForestCert24
public import CarmichaelTotient.K10ForestCert25
public import CarmichaelTotient.K10ForestCert26
public import CarmichaelTotient.K10ForestCert27
public import CarmichaelTotient.K10ForestCert28
public import CarmichaelTotient.K10ForestCert29
public import CarmichaelTotient.K10ForestCert30
public import CarmichaelTotient.K10ForestCert31
public import CarmichaelTotient.K10ForestCert32
public import CarmichaelTotient.K10ForestCert33
public import CarmichaelTotient.K10ForestCert34
public import CarmichaelTotient.K10ForestCert35
public import CarmichaelTotient.K10ForestCert36
public import CarmichaelTotient.K10ForestCert37
public import CarmichaelTotient.K10ForestCert38
public import CarmichaelTotient.K10ForestCert39
public import CarmichaelTotient.K10ForestCert40
public import CarmichaelTotient.K10ForestCert41
public import CarmichaelTotient.K10ForestCoverData

/-!
# Pure-Kernel Coverage Verification for All 8,243 `k = 10` Roots Below `10 ^ 60`

Verifies inside Lean 4's pure kernel (`Init`-only, zero `native_decide`, zero `set_option`):
1. Every horizontal ray, vertical ray, and point entry in `coverMap60` points to a real verified
   certificate entry inside `allForestShardsTree`.
2. Every admissible valuation-pair root `(a, b)` with `2 ≤ a`, `2 ≤ b`, and
   `2 ^ (a + 1) * 5 ^ (b - 1) < 10 ^ 60` (all 8,243 roots across five row bands) is covered by
   `coverMap60`.
-/

@[expose] public section

namespace CarmichaelTotient.K10Forest

/-- Balanced radix tree of all 41 verified forest shards (`0..40`). -/
def allForestShardsTree : BinTree (List (K10CoverKind × K10CertTree)) :=
  (.node forestEntries01 (.node forestEntries02 (.node forestEntries04 (.node forestEntries08 (.node
  forestEntries16 (.node forestEntries32 .empty .empty) .empty) (.node forestEntries24 (.node forestEntries40
  .empty .empty) .empty)) (.node forestEntries12 (.node forestEntries20 (.node forestEntries36 .empty .empty)
  .empty) (.node forestEntries28 .empty .empty))) (.node forestEntries06 (.node forestEntries10 (.node
  forestEntries18 (.node forestEntries34 .empty .empty) .empty) (.node forestEntries26 .empty .empty)) (.node
  forestEntries14 (.node forestEntries22 (.node forestEntries38 .empty .empty) .empty) (.node forestEntries30
  .empty .empty)))) (.node forestEntries03 (.node forestEntries05 (.node forestEntries09 (.node forestEntries17
  (.node forestEntries33 .empty .empty) .empty) (.node forestEntries25 (.node forestEntries41 .empty .empty)
  .empty)) (.node forestEntries13 (.node forestEntries21 (.node forestEntries37 .empty .empty) .empty) (.node
  forestEntries29 .empty .empty))) (.node forestEntries07 (.node forestEntries11 (.node forestEntries19 (.node
  forestEntries35 .empty .empty) .empty) (.node forestEntries27 .empty .empty)) (.node forestEntries15 (.node
  forestEntries23 (.node forestEntries39 .empty .empty) .empty) (.node forestEntries31 .empty .empty)))))

theorem k10_cover_hMin_ok :
    checkCoverMapHMin allForestShardsTree coverMap60.hMin = true := by decide

theorem k10_cover_vMin_ok :
    checkCoverMapVMin allForestShardsTree coverMap60.vMin = true := by decide

theorem k10_cover_pts_ok :
    checkCoverMapPts allForestShardsTree coverMap60.pts = true := by decide

theorem k10_cover_rows_02_17 :
    checkAllRowsPow2 coverMap60 tenPow60 4 2 40 = true := by decide

theorem k10_cover_rows_18_33 :
    checkAllRowsPow2 coverMap60 tenPow60 4 18 6103515625000 = true := by decide

theorem k10_cover_rows_34_49 :
    checkAllRowsPow2 coverMap60 tenPow60 4 34 931322574615478515625000 = true := by decide

theorem k10_cover_rows_50_65 :
    checkAllRowsPow2 coverMap60 tenPow60 4 50 142108547152020037174224853515625000 = true := by decide

theorem k10_cover_rows_66_97 :
    checkAllRowsPow2 coverMap60 tenPow60 5 66 21684043449710088680149056017398834228515625000 = true := by decide

end CarmichaelTotient.K10Forest
