module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyu Sun, Cheng Zhang, Frank Nijhoff, "On
   consistency around a $3 \times 3\times 3$ cube and Q3 analogue of the lattice Boussinesq
   equation", arXiv:2601.05565 (v1), https://arxiv.org/abs/2601.05565. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05565.Defs
public import Papers.arxiv_2601_05565.LpBSQ
public import Papers.arxiv_2601_05565.LpBSQNinePoint
public import Papers.arxiv_2601_05565.LpBSQCompanion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generic `FracPoly 15` Consistency Identities for the `3 × 3 × 3` lpBSQ Cube

Constructs a universal `3 × 3 × 3` three-component lpBSQ solution in `FracPoly 15` by lifting a
nondegenerate rational base point via `RatLoc cubeVals0` and proves all `6` Step-3 planar checks
and all `5` Step-4 compatibility equations (`Theorem 3.8` in universal rational functions).

## Main declarations

* `lpBSQ9Pt_eq_solvePlanarQ_of_val`: planar nine-point consistency criterion from `3`-component
  faces.
* `cubeVals0`, `fracCubeX`, `fracCube27_identities`: universal `FracPoly 15` verification of all `6`
  Step-3 planar checks and all `5` Step-4 compatibility equations for Theorem 3.8.

## Source correspondence

* `main.tex` (`arXiv:2601.05565v1`):
  - Fig. 8 (, lines 1457–1486) and Theorem 3.8 (lines 1613–1617):
    `fracCube27_identities`.
-/

public section

namespace Papers.arxiv_2601_05565

/-! ### 1. Pointwise face criteria and rational-localization helpers -/

section FracHelpers

variable {K : Type*} [Field K]

theorem lpBSQ9Pt_eq_solvePlanarQ_of_val {w00 w10 w20 w01 w11 w21 w02 w12 w22 α β : K}
    {x21 x12 y10 y01 : K}
    (h00y : w00 = (y01 - y10) / (w01 - w10))
    (h21x : x21 = w10 * w21 - y10 + (β ^ 3 - α ^ 3) / (w11 - w20))
    (h12x : x12 = w01 * w12 - y01 + (β ^ 3 - α ^ 3) / (w02 - w11))
    (h22w : w22 = (x12 - x21) / (w12 - w21))
    (hd00 : w01 - w10 ≠ 0) (hd0 : w11 - w20 ≠ 0) (hd1 : w02 - w11 ≠ 0) :
    w22 = solvePlanarQ α β w00 w10 w20 w01 w11 w21 w02 w12 := by
  have hm00 : w00 * (w01 - w10) = y01 - y10 := (eq_div_iff hd00).mp h00y
  rw [solvePlanarQ_def, h22w, h12x, h21x]
  have hy : y10 - y01 = -(w00 * (w01 - w10)) := by linear_combination hm00
  have hnum :
      w01 * w12 - y01 + (β ^ 3 - α ^ 3) / (w02 - w11) -
          (w10 * w21 - y10 + (β ^ 3 - α ^ 3) / (w11 - w20)) =
        w00 * (w10 - w01) + (w01 * w12 - w10 * w21) +
          (α ^ 3 - β ^ 3) / (w11 - w20) - (α ^ 3 - β ^ 3) / (w02 - w11) := by
    calc _ = (y10 - y01) + (w01 * w12 - w10 * w21) +
          (α ^ 3 - β ^ 3) / (w11 - w20) - (α ^ 3 - β ^ 3) / (w02 - w11) := by
          field_simp [hd0, hd1]; ring
      _ = _ := by rw [hy]; ring
  rw [hnum]

private lemma lpBSQCompanion_eq_zero_of_step {w0 wt wh wb wtb whb wthb xtb xhb y0 a1 a2 a3 : K}
    (htb : xtb = w0 * wtb - y0 + (a3 ^ 3 - a1 ^ 3) / (wb - wt))
    (hhb : xhb = w0 * whb - y0 + (a3 ^ 3 - a2 ^ 3) / (wb - wh))
    (hw : wthb = (xhb - xtb) / (whb - wtb)) (hd3 : whb - wtb ≠ 0) :
    (wtb - whb) * (w0 - wthb) + ((a1 ^ 3 - a3 ^ 3) / (wt - wb) -
      (a2 ^ 3 - a3 ^ 3) / (wh - wb)) = 0 := by
  have hm : wthb * (whb - wtb) = xhb - xtb := (eq_div_iff hd3).mp hw
  rw [htb, hhb] at hm
  have h1 : (a3 ^ 3 - a1 ^ 3) / (wb - wt) = (a1 ^ 3 - a3 ^ 3) / (wt - wb) := by
    rw [← neg_sub (a1 ^ 3) (a3 ^ 3), ← neg_sub wt wb, neg_div_neg_eq]
  have h2 : (a3 ^ 3 - a2 ^ 3) / (wb - wh) = (a2 ^ 3 - a3 ^ 3) / (wh - wb) := by
    rw [← neg_sub (a2 ^ 3) (a3 ^ 3), ← neg_sub wh wb, neg_div_neg_eq]
  rw [h1, h2] at hm
  linear_combination hm

private lemma cube_solve_of_companions
    (w0 w12 w13 w23 w123 Fab Fbc : K)
    (hc1 : (w13 - w23) * (w0 - w123) + Fab = 0)
    (hc2 : (w12 - w13) * (w0 - w123) + Fbc = 0)
    (hden : w13 - w23 ≠ 0) (hFab : Fab ≠ 0) :
    w12 = w13 + (Fbc / Fab) * (w13 - w23) ∧ w123 = w0 + Fab / (w13 - w23) := by
  have htop : w123 = w0 + Fab / (w13 - w23) := by
    have hm : (w0 - w123) * (w13 - w23) = -Fab := by linear_combination hc1
    linear_combination -((eq_div_iff hden).mpr hm)
  have hdiff : w0 - w123 = -Fab / (w13 - w23) := by rw [htop]; field_simp [hden]; ring
  rw [hdiff] at hc2
  have hm1 : (w12 - w13) * (-Fab / (w13 - w23)) = -Fbc := by linear_combination hc2
  have hm2 : (w12 - w13) * (-Fab) = -Fbc * (w13 - w23) := by
    calc (w12 - w13) * (-Fab) = (w12 - w13) * (-Fab / (w13 - w23)) * (w13 - w23) := by
          field_simp [hden]
      _ = -Fbc * (w13 - w23) := congrArg (· * (w13 - w23)) hm1
  have hm3 : w12 - w13 = (Fbc / Fab) * (w13 - w23) := by
    apply mul_right_cancel₀ (neg_ne_zero.mpr hFab)
    rw [hm2]; field_simp [hFab]
  exact ⟨by linear_combination hm3, htop⟩

private lemma cube_modes_of_faces
    {w0 wt wh wb wth wtb whb wthb xth xtb xhb y0 a1 a2 a3 : K}
    (hthx : xth = w0 * wth - y0 + (a2 ^ 3 - a1 ^ 3) / (wh - wt))
    (htbx : xtb = w0 * wtb - y0 + (a3 ^ 3 - a1 ^ 3) / (wb - wt))
    (hhbx : xhb = w0 * whb - y0 + (a3 ^ 3 - a2 ^ 3) / (wb - wh))
    (hwN : wthb = (xtb - xth) / (wtb - wth))
    (hwM : wthb = (xhb - xth) / (whb - wth))
    (hwL : wthb = (xhb - xtb) / (whb - wtb))
    (htb_th : wtb - wth ≠ 0) (hhb_th : whb - wth ≠ 0) (hhb_tb : whb - wtb ≠ 0)
    (hFab : (a1 ^ 3 - a3 ^ 3) / (wt - wb) - (a2 ^ 3 - a3 ^ 3) / (wh - wb) ≠ 0)
    (hFbc : (a2 ^ 3 - a1 ^ 3) / (wh - wt) - (a3 ^ 3 - a1 ^ 3) / (wb - wt) ≠ 0)
    (hFca : (a3 ^ 3 - a2 ^ 3) / (wb - wh) - (a1 ^ 3 - a2 ^ 3) / (wt - wh) ≠ 0) :
    ((wth, wthb) = solveCubeMode1 a1 a2 a3 w0 wt wh wb wtb whb) ∧
    ((wtb, wthb) = solveCubeMode2 a1 a2 a3 w0 wt wh wb whb wth) ∧
    ((whb, wthb) = solveCubeMode3 a1 a2 a3 w0 wt wh wb wth wtb) := by
  have hwt_b_ne : wtb - whb ≠ 0 := neg_ne_zero.mp (by rw [neg_sub]; exact hhb_tb)
  have hwth_hb_ne : wth - whb ≠ 0 := neg_ne_zero.mp (by rw [neg_sub]; exact hhb_th)
  have hthx' : xth = w0 * wth - y0 + (a1 ^ 3 - a2 ^ 3) / (wt - wh) := by
    rw [hthx, ← neg_sub (a1 ^ 3) (a2 ^ 3), ← neg_sub wt wh, neg_div_neg_eq]
  have hhbx' : xhb = w0 * whb - y0 + (a2 ^ 3 - a3 ^ 3) / (wh - wb) := by
    rw [hhbx, ← neg_sub (a2 ^ 3) (a3 ^ 3), ← neg_sub wh wb, neg_div_neg_eq]
  have htbx' : xtb = w0 * wtb - y0 + (a1 ^ 3 - a3 ^ 3) / (wt - wb) := by
    rw [htbx, ← neg_sub (a1 ^ 3) (a3 ^ 3), ← neg_sub wt wb, neg_div_neg_eq]
  have hwM' : wthb = (xth - xhb) / (wth - whb) := by
    rw [hwM, ← neg_sub xth xhb, ← neg_sub wth whb, neg_div_neg_eq]
  have hc12 : (wtb - whb) * (w0 - wthb) +
      ((a1 ^ 3 - a3 ^ 3) / (wt - wb) - (a2 ^ 3 - a3 ^ 3) / (wh - wb)) = 0 :=
    lpBSQCompanion_eq_zero_of_step htbx hhbx hwL hhb_tb
  have hc23 : (wth - wtb) * (w0 - wthb) +
      ((a2 ^ 3 - a1 ^ 3) / (wh - wt) - (a3 ^ 3 - a1 ^ 3) / (wb - wt)) = 0 :=
    lpBSQCompanion_eq_zero_of_step hthx' htbx' hwN htb_th
  have hc31 : (whb - wth) * (w0 - wthb) +
      ((a3 ^ 3 - a2 ^ 3) / (wb - wh) - (a1 ^ 3 - a2 ^ 3) / (wt - wh)) = 0 :=
    lpBSQCompanion_eq_zero_of_step hhbx' hthx hwM' hwth_hb_ne
  have hm1 := cube_solve_of_companions w0 wth wtb whb wthb _ _ hc12 hc23 hwt_b_ne hFab
  have hm2 := cube_solve_of_companions w0 wtb whb wth wthb _ _ hc31 hc12 hhb_th hFca
  have hm3 := cube_solve_of_companions w0 whb wth wtb wthb _ _ hc23 hc31
    (neg_ne_zero.mp (by rw [neg_sub]; exact htb_th)) hFbc
  refine ⟨?_, ?_, ?_⟩
  · rw [solveCubeMode1_def]; exact Prod.ext hm1.1 hm1.2
  · rw [solveCubeMode2_def, solveCubeMode1_def]; exact Prod.ext hm2.1 hm2.2
  · rw [solveCubeMode3_def, solveCubeMode1_def]; exact Prod.ext hm3.1 hm3.2

end FracHelpers

/-! ### 2. Opaque `RatLoc cubeVals0` definitions for all `27` vertices -/

section CubeLocDefs

/-- Nondegenerate rational seed in `ℚ^15` (12 Step-0 vertices plus `(α, β, γ)`). -/
def cubeVals0 : Fin 15 → ℚ :=
  ![0, 3, 2, 2, 3, 1, 4, -1, -1, 0, -2, 1, 0, 1, 2]

/-- Coordinate injection `Fin 15 → FracPoly 15`. -/
noncomputable def fracCubeX (i : Fin 15) : FracPoly 15 :=
  algebraMap (RatPoly 15) (FracPoly 15) (MvPolynomial.X i)

theorem fracCubeX_def (i : Fin 15) :
    fracCubeX i = algebraMap (RatPoly 15) (FracPoly 15) (MvPolynomial.X i) := by rfl

private noncomputable def mkCubeL (i : Fin 15) : RatLoc cubeVals0 :=
  algebraMap (RatPoly 15) (RatLoc cubeVals0) (MvPolynomial.X i)

private lemma mkCubeL_pi (i : Fin 15) : ratLiftπ cubeVals0 (mkCubeL i) = cubeVals0 i := by
  simp [mkCubeL]

private lemma mkCubeL_iota (i : Fin 15) : ratLiftι cubeVals0 (mkCubeL i) = fracCubeX i := by
  simp [mkCubeL, fracCubeX]

private lemma pi0_ne_imp_iota0_ne {b : RatLoc cubeVals0} (hb : ratLiftπ cubeVals0 b ≠ 0) :
    ratLiftι cubeVals0 b ≠ 0 :=
  fun h ↦ hb (by
    have := ratLiftι_injective cubeVals0 (h.trans (map_zero _).symm)
    rw [this, map_zero])

private noncomputable def stepLoc (w w1 w2 x1 x2 y a1 a2 : RatLoc cubeVals0) :
    RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  (ratDiv cubeVals0 (x2 - x1) (w2 - w1),
   w * ratDiv cubeVals0 (x2 - x1) (w2 - w1) - y + ratDiv cubeVals0 (a2 ^ 3 - a1 ^ 3) (w2 - w1),
   ratDiv cubeVals0 (w1 * x2 - w2 * x1) (w2 - w1))

private lemma stepLoc_pi {w w1 w2 x1 x2 y a1 a2 : RatLoc cubeVals0}
    {wQ w1Q w2Q x1Q x2Q yQ a1Q a2Q : ℚ}
    (hw : ratLiftπ cubeVals0 w = wQ) (hw1 : ratLiftπ cubeVals0 w1 = w1Q)
    (hw2 : ratLiftπ cubeVals0 w2 = w2Q) (hx1 : ratLiftπ cubeVals0 x1 = x1Q)
    (hx2 : ratLiftπ cubeVals0 x2 = x2Q) (hy : ratLiftπ cubeVals0 y = yQ)
    (ha1 : ratLiftπ cubeVals0 a1 = a1Q) (ha2 : ratLiftπ cubeVals0 a2 = a2Q) (hden : w2Q ≠ w1Q) :
    let res := stepLoc w w1 w2 x1 x2 y a1 a2
    ratLiftπ cubeVals0 res.1 = (x2Q - x1Q) / (w2Q - w1Q) ∧
    ratLiftπ cubeVals0 res.2.1 =
      wQ * ((x2Q - x1Q) / (w2Q - w1Q)) - yQ + (a2Q ^ 3 - a1Q ^ 3) / (w2Q - w1Q) ∧
    ratLiftπ cubeVals0 res.2.2 = (w1Q * x2Q - w2Q * x1Q) / (w2Q - w1Q) := by
  have hd : ratLiftπ cubeVals0 (w2 - w1) ≠ 0 := by
    rw [map_sub, hw2, hw1]; exact sub_ne_zero.mpr hden
  dsimp only [stepLoc]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [ratLiftπ_ratDiv cubeVals0 _ _ hd, map_add, map_sub, map_mul, map_pow,
      hw, hw1, hw2, hx1, hx2, hy, ha1, ha2]

private lemma stepLoc_iota {w w1 w2 x1 x2 y a1 a2 : RatLoc cubeVals0}
    (hd : ratLiftπ cubeVals0 (w2 - w1) ≠ 0) :
    let res := stepLoc w w1 w2 x1 x2 y a1 a2
    (ratLiftι cubeVals0 res.1, ratLiftι cubeVals0 res.2.1, ratLiftι cubeVals0 res.2.2) =
      lpBSQ3CompStep (ratLiftι cubeVals0 w) (ratLiftι cubeVals0 w1) (ratLiftι cubeVals0 w2)
        (ratLiftι cubeVals0 x1) (ratLiftι cubeVals0 x2) (ratLiftι cubeVals0 y) 0
        (ratLiftι cubeVals0 a1) (ratLiftι cubeVals0 a2) := by
  dsimp only [stepLoc]; rw [lpBSQ3CompStep_def]
  have h1 := ratLiftι_ratDiv cubeVals0 (x2 - x1) (w2 - w1) hd
  have h2 := ratLiftι_ratDiv cubeVals0 (a2 ^ 3 - a1 ^ 3) (w2 - w1) hd
  have h3 := ratLiftι_ratDiv cubeVals0 (w1 * x2 - w2 * x1) (w2 - w1) hd
  simp only [map_add, map_sub, map_mul, map_pow] at h1 h2 h3 ⊢
  rw [h1, h2, h3]; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring

private noncomputable def aL : RatLoc cubeVals0 := mkCubeL 12
private noncomputable def bL : RatLoc cubeVals0 := mkCubeL 13
private noncomputable def cL : RatLoc cubeVals0 := mkCubeL 14
private noncomputable def c000 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  (mkCubeL 0, 0, 0)
private noncomputable def c100 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  (mkCubeL 1, 0, mkCubeL 0 * mkCubeL 1)
private noncomputable def c010 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  (mkCubeL 3, mkCubeL 4 * (mkCubeL 3 - mkCubeL 1), mkCubeL 0 * mkCubeL 3)
private noncomputable def c001 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  (mkCubeL 8, mkCubeL 9 * (mkCubeL 8 - mkCubeL 1), mkCubeL 0 * mkCubeL 8)
private noncomputable def c110 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  stepLoc c000.1 c100.1 c010.1 c100.2.1 c010.2.1 c000.2.2 aL bL
private noncomputable def c101 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  stepLoc c000.1 c100.1 c001.1 c100.2.1 c001.2.1 c000.2.2 aL cL
private noncomputable def c011 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  stepLoc c000.1 c010.1 c001.1 c010.2.1 c001.2.1 c000.2.2 bL cL
private noncomputable def c200 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  (mkCubeL 2, c110.2.1 - mkCubeL 5 * (mkCubeL 4 - mkCubeL 2), mkCubeL 1 * mkCubeL 2 - c100.2.1)
private noncomputable def c020 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  (mkCubeL 6, c110.2.1 + mkCubeL 7 * (mkCubeL 6 - mkCubeL 4), mkCubeL 3 * mkCubeL 6 - c010.2.1)
private noncomputable def c002 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  (mkCubeL 10, c101.2.1 + mkCubeL 11 * (mkCubeL 10 - mkCubeL 9), mkCubeL 8 * mkCubeL 10 - c001.2.1)
private noncomputable def c111 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  stepLoc c100.1 c110.1 c101.1 c110.2.1 c101.2.1 c100.2.2 bL cL
private noncomputable def c210 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  stepLoc c100.1 c200.1 c110.1 c200.2.1 c110.2.1 c100.2.2 aL bL
private noncomputable def c201 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  stepLoc c100.1 c200.1 c101.1 c200.2.1 c101.2.1 c100.2.2 aL cL
private noncomputable def c120 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  stepLoc c010.1 c110.1 c020.1 c110.2.1 c020.2.1 c010.2.2 aL bL
private noncomputable def c021 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  stepLoc c010.1 c020.1 c011.1 c020.2.1 c011.2.1 c010.2.2 bL cL
private noncomputable def c102 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  stepLoc c001.1 c101.1 c002.1 c101.2.1 c002.2.1 c001.2.2 aL cL
private noncomputable def c012 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  stepLoc c001.1 c011.1 c002.1 c011.2.1 c002.2.1 c001.2.2 bL cL
private noncomputable def c211 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  stepLoc c200.1 c210.1 c201.1 c210.2.1 c201.2.1 c200.2.2 bL cL
private noncomputable def c121 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  stepLoc c110.1 c120.1 c111.1 c120.2.1 c111.2.1 c110.2.2 bL cL
private noncomputable def c112 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  stepLoc c101.1 c111.1 c102.1 c111.2.1 c102.2.1 c101.2.2 bL cL
private noncomputable def c220 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  stepLoc c110.1 c210.1 c120.1 c210.2.1 c120.2.1 c110.2.2 aL bL
private noncomputable def c202 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  stepLoc c101.1 c201.1 c102.1 c201.2.1 c102.2.1 c101.2.2 aL cL
private noncomputable def c022 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  stepLoc c011.1 c021.1 c012.1 c021.2.1 c012.2.1 c011.2.2 bL cL
private noncomputable def c221 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  stepLoc c210.1 c220.1 c211.1 c220.2.1 c211.2.1 c210.2.2 bL cL
private noncomputable def c212 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  stepLoc c201.1 c211.1 c202.1 c211.2.1 c202.2.1 c201.2.2 bL cL
private noncomputable def c122 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  stepLoc c111.1 c121.1 c112.1 c121.2.1 c112.2.1 c111.2.2 bL cL
private noncomputable def c222 : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0 :=
  stepLoc c211.1 c221.1 c212.1 c221.2.1 c212.2.1 c211.2.2 bL cL

private noncomputable def fOf (c : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0) :
    FracPoly 15 × FracPoly 15 × FracPoly 15 :=
  (ratLiftι cubeVals0 c.1, ratLiftι cubeVals0 c.2.1, ratLiftι cubeVals0 c.2.2)

private lemma aL_pi : ratLiftπ cubeVals0 aL = 0 := by rw [aL, mkCubeL_pi]; simp [cubeVals0]
private lemma bL_pi : ratLiftπ cubeVals0 bL = 1 := by rw [bL, mkCubeL_pi]; simp [cubeVals0]
private lemma cL_pi : ratLiftπ cubeVals0 cL = 2 := by rw [cL, mkCubeL_pi]; simp [cubeVals0]
private lemma aL_iota : ratLiftι cubeVals0 aL = fracCubeX 12 := mkCubeL_iota 12
private lemma bL_iota : ratLiftι cubeVals0 bL = fracCubeX 13 := mkCubeL_iota 13
private lemma cL_iota : ratLiftι cubeVals0 cL = fracCubeX 14 := mkCubeL_iota 14

private lemma ne_fOf {u v : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0} {uQ vQ : ℚ}
    (hu : ratLiftπ cubeVals0 u.1 = uQ) (hv : ratLiftπ cubeVals0 v.1 = vQ) (hne : uQ ≠ vQ) :
    (fOf u).1 ≠ (fOf v).1 := fun h0 ↦
  pi0_ne_imp_iota0_ne (b := u.1 - v.1) (by rw [map_sub, hu, hv]; exact sub_ne_zero.mpr hne)
    (by change ratLiftι cubeVals0 u.1 = ratLiftι cubeVals0 v.1 at h0; rw [map_sub, h0, sub_self])

private lemma fab_ne_frac {wt wh wb : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0}
    {i1 i2 i3 : Fin 15} {wtQ whQ wbQ : ℚ}
    (hwt : ratLiftπ cubeVals0 wt.1 = wtQ) (hwh : ratLiftπ cubeVals0 wh.1 = whQ)
    (hwb : ratLiftπ cubeVals0 wb.1 = wbQ) (hdw1 : wtQ ≠ wbQ) (hdw2 : whQ ≠ wbQ)
    (hne : (cubeVals0 i1 ^ 3 - cubeVals0 i3 ^ 3) / (wtQ - wbQ) -
      (cubeVals0 i2 ^ 3 - cubeVals0 i3 ^ 3) / (whQ - wbQ) ≠ 0) :
    (fracCubeX i1 ^ 3 - fracCubeX i3 ^ 3) / ((fOf wt).1 - (fOf wb).1) -
      (fracCubeX i2 ^ 3 - fracCubeX i3 ^ 3) / ((fOf wh).1 - (fOf wb).1) ≠ 0 := by
  rw [← mkCubeL_iota i1, ← mkCubeL_iota i2, ← mkCubeL_iota i3]
  change (ratLiftι cubeVals0 (mkCubeL i1) ^ 3 - ratLiftι cubeVals0 (mkCubeL i3) ^ 3) /
      (ratLiftι cubeVals0 wt.1 - ratLiftι cubeVals0 wb.1) -
    (ratLiftι cubeVals0 (mkCubeL i2) ^ 3 - ratLiftι cubeVals0 (mkCubeL i3) ^ 3) /
      (ratLiftι cubeVals0 wh.1 - ratLiftι cubeVals0 wb.1) ≠ 0
  intro h0
  have d1 : ratLiftι cubeVals0 wt.1 - ratLiftι cubeVals0 wb.1 ≠ 0 :=
    sub_ne_zero.mpr (ne_fOf hwt hwb hdw1)
  have d2 : ratLiftι cubeVals0 wh.1 - ratLiftι cubeVals0 wb.1 ≠ 0 :=
    sub_ne_zero.mpr (ne_fOf hwh hwb hdw2)
  have hnum0 : ratLiftι cubeVals0 ((mkCubeL i1 ^ 3 - mkCubeL i3 ^ 3) * (wh.1 - wb.1) -
      (wt.1 - wb.1) * (mkCubeL i2 ^ 3 - mkCubeL i3 ^ 3)) = 0 := by
    simp only [map_sub, map_mul, map_pow]
    rw [div_sub_div _ _ d1 d2, div_eq_zero_iff] at h0
    exact h0.resolve_right (mul_ne_zero d1 d2)
  have hπ0 : ratLiftπ cubeVals0 ((mkCubeL i1 ^ 3 - mkCubeL i3 ^ 3) * (wh.1 - wb.1) -
      (wt.1 - wb.1) * (mkCubeL i2 ^ 3 - mkCubeL i3 ^ 3)) ≠ 0 := by
    simp only [map_sub, map_mul, map_pow, mkCubeL_pi, hwt, hwh, hwb]
    intro hc; apply hne
    rw [div_sub_div _ _ (sub_ne_zero.mpr hdw1) (sub_ne_zero.mpr hdw2), hc, zero_div]
  exact pi0_ne_imp_iota0_ne hπ0 hnum0

private lemma hS_fOf {wt wh wb : RatLoc cubeVals0 × RatLoc cubeVals0 × RatLoc cubeVals0}
    {wtQ whQ wbQ xtQ xhQ xbQ : ℚ}
    (hw1 : ratLiftπ cubeVals0 wt.1 = wtQ) (hw2 : ratLiftπ cubeVals0 wh.1 = whQ)
    (hw3 : ratLiftπ cubeVals0 wb.1 = wbQ) (hx1 : ratLiftπ cubeVals0 wt.2.1 = xtQ)
    (hx2 : ratLiftπ cubeVals0 wh.2.1 = xhQ) (hx3 : ratLiftπ cubeVals0 wb.2.1 = xbQ)
    (hne : wtQ * (xhQ - xbQ) + whQ * (xbQ - xtQ) + wbQ * (xtQ - xhQ) ≠ 0) :
    (fOf wt).1 * ((fOf wh).2.1 - (fOf wb).2.1) + (fOf wh).1 * ((fOf wb).2.1 - (fOf wt).2.1) +
      (fOf wb).1 * ((fOf wt).2.1 - (fOf wh).2.1) ≠ 0 := by
  have hπS : ratLiftπ cubeVals0
      (wt.1 * (wh.2.1 - wb.2.1) + wh.1 * (wb.2.1 - wt.2.1) + wb.1 * (wt.2.1 - wh.2.1)) ≠ 0 := by
    simp only [map_add, map_sub, map_mul, hw1, hw2, hw3, hx1, hx2, hx3]; exact hne
  intro h0
  exact pi0_ne_imp_iota0_ne hπS (by simpa only [fOf, map_add, map_sub, map_mul] using h0)

private lemma c000_pi : ratLiftπ cubeVals0 c000.1 = 0 ∧ ratLiftπ cubeVals0 c000.2.1 = 0 ∧
    ratLiftπ cubeVals0 c000.2.2 = 0 := by
  simp only [c000, mkCubeL_pi, map_zero]; simp [cubeVals0]
private lemma c100_pi : ratLiftπ cubeVals0 c100.1 = 3 ∧ ratLiftπ cubeVals0 c100.2.1 = 0 ∧
    ratLiftπ cubeVals0 c100.2.2 = 0 := by
  simp only [c100, mkCubeL_pi, map_zero, map_mul]; simp [cubeVals0]
private lemma c010_pi : ratLiftπ cubeVals0 c010.1 = 2 ∧ ratLiftπ cubeVals0 c010.2.1 = -3 ∧
    ratLiftπ cubeVals0 c010.2.2 = 0 := by
  simp only [c010, mkCubeL_pi, map_sub, map_mul]; simp [cubeVals0]; norm_num
private lemma c001_pi : ratLiftπ cubeVals0 c001.1 = -1 ∧ ratLiftπ cubeVals0 c001.2.1 = 0 ∧
    ratLiftπ cubeVals0 c001.2.2 = 0 := by
  simp only [c001, mkCubeL_pi, map_sub, map_mul]; simp [cubeVals0]
private lemma c110_pi : ratLiftπ cubeVals0 c110.1 = 3 ∧ ratLiftπ cubeVals0 c110.2.1 = -1 ∧
    ratLiftπ cubeVals0 c110.2.2 = 9 := by
  have h := stepLoc_pi c000_pi.1 c100_pi.1 c010_pi.1 c100_pi.2.1 c010_pi.2.1 c000_pi.2.2
    aL_pi bL_pi (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
private lemma c101_pi : ratLiftπ cubeVals0 c101.1 = 0 ∧ ratLiftπ cubeVals0 c101.2.1 = -2 ∧
    ratLiftπ cubeVals0 c101.2.2 = 0 := by
  have h := stepLoc_pi c000_pi.1 c100_pi.1 c001_pi.1 c100_pi.2.1 c001_pi.2.1 c000_pi.2.2
    aL_pi cL_pi (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
private lemma c011_pi : ratLiftπ cubeVals0 c011.1 = -1 ∧ ratLiftπ cubeVals0 c011.2.1 = -7 / 3 ∧
    ratLiftπ cubeVals0 c011.2.2 = 1 := by
  have h := stepLoc_pi c000_pi.1 c010_pi.1 c001_pi.1 c010_pi.2.1 c001_pi.2.1 c000_pi.2.2
    bL_pi cL_pi (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
private lemma c200_pi : ratLiftπ cubeVals0 c200.1 = 2 ∧ ratLiftπ cubeVals0 c200.2.1 = -2 ∧
    ratLiftπ cubeVals0 c200.2.2 = 6 := by
  simp only [c200, map_sub, map_mul, mkCubeL_pi, c110_pi.2.1, c100_pi.2.1]
  simp [cubeVals0]; norm_num
private lemma c020_pi : ratLiftπ cubeVals0 c020.1 = 4 ∧ ratLiftπ cubeVals0 c020.2.1 = -2 ∧
    ratLiftπ cubeVals0 c020.2.2 = 11 := by
  simp only [c020, map_sub, map_add, map_mul, mkCubeL_pi, c110_pi.2.1, c010_pi.2.1]
  simp [cubeVals0]; norm_num
private lemma c002_pi : ratLiftπ cubeVals0 c002.1 = -2 ∧ ratLiftπ cubeVals0 c002.2.1 = -4 ∧
    ratLiftπ cubeVals0 c002.2.2 = 2 := by
  simp only [c002, map_sub, map_add, map_mul, mkCubeL_pi, c101_pi.2.1, c001_pi.2.1]
  simp [cubeVals0]; norm_num
private lemma c111_pi : ratLiftπ cubeVals0 c111.1 = 1 / 3 ∧ ratLiftπ cubeVals0 c111.2.1 = -4 / 3 ∧
    ratLiftπ cubeVals0 c111.2.2 = 2 := by
  have h := stepLoc_pi c100_pi.1 c110_pi.1 c101_pi.1 c110_pi.2.1 c101_pi.2.1 c100_pi.2.2
    bL_pi cL_pi (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
private lemma c210_pi : ratLiftπ cubeVals0 c210.1 = 1 ∧ ratLiftπ cubeVals0 c210.2.1 = 4 ∧
    ratLiftπ cubeVals0 c210.2.2 = 4 := by
  have h := stepLoc_pi c100_pi.1 c200_pi.1 c110_pi.1 c200_pi.2.1 c110_pi.2.1 c100_pi.2.2
    aL_pi bL_pi (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
private lemma c201_pi : ratLiftπ cubeVals0 c201.1 = 0 ∧ ratLiftπ cubeVals0 c201.2.1 = -4 ∧
    ratLiftπ cubeVals0 c201.2.2 = 2 := by
  have h := stepLoc_pi c100_pi.1 c200_pi.1 c101_pi.1 c200_pi.2.1 c101_pi.2.1 c100_pi.2.2
    aL_pi cL_pi (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
private lemma c120_pi : ratLiftπ cubeVals0 c120.1 = -1 ∧ ratLiftπ cubeVals0 c120.2.1 = -1 ∧
    ratLiftπ cubeVals0 c120.2.2 = -2 := by
  have h := stepLoc_pi c010_pi.1 c110_pi.1 c020_pi.1 c110_pi.2.1 c020_pi.2.1 c010_pi.2.2
    aL_pi bL_pi (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
private lemma c021_pi : ratLiftπ cubeVals0 c021.1 = 1 / 15 ∧
    ratLiftπ cubeVals0 c021.2.1 = -19 / 15 ∧ ratLiftπ cubeVals0 c021.2.2 = 34 / 15 := by
  have h := stepLoc_pi c010_pi.1 c020_pi.1 c011_pi.1 c020_pi.2.1 c011_pi.2.1 c010_pi.2.2
    bL_pi cL_pi (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
private lemma c102_pi : ratLiftπ cubeVals0 c102.1 = 1 ∧ ratLiftπ cubeVals0 c102.2.1 = -5 ∧
    ratLiftπ cubeVals0 c102.2.2 = 2 := by
  have h := stepLoc_pi c001_pi.1 c101_pi.1 c002_pi.1 c101_pi.2.1 c002_pi.2.1 c001_pi.2.2
    aL_pi cL_pi (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
private lemma c012_pi : ratLiftπ cubeVals0 c012.1 = 5 / 3 ∧
    ratLiftπ cubeVals0 c012.2.1 = -26 / 3 ∧ ratLiftπ cubeVals0 c012.2.2 = 2 / 3 := by
  have h := stepLoc_pi c001_pi.1 c011_pi.1 c002_pi.1 c011_pi.2.1 c002_pi.2.1 c001_pi.2.2
    bL_pi cL_pi (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
private lemma c211_pi : ratLiftπ cubeVals0 c211.1 = 8 ∧ ratLiftπ cubeVals0 c211.2.1 = 3 ∧
    ratLiftπ cubeVals0 c211.2.2 = 4 := by
  have h := stepLoc_pi c200_pi.1 c210_pi.1 c201_pi.1 c210_pi.2.1 c201_pi.2.1 c200_pi.2.2
    bL_pi cL_pi (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
private lemma c121_pi : ratLiftπ cubeVals0 c121.1 = -1 / 4 ∧
    ratLiftπ cubeVals0 c121.2.1 = -9 / 2 ∧ ratLiftπ cubeVals0 c121.2.2 = 5 / 4 := by
  have h := stepLoc_pi c110_pi.1 c120_pi.1 c111_pi.1 c120_pi.2.1 c111_pi.2.1 c110_pi.2.2
    bL_pi cL_pi (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
private lemma c112_pi : ratLiftπ cubeVals0 c112.1 = -11 / 2 ∧
    ratLiftπ cubeVals0 c112.2.1 = 21 / 2 ∧ ratLiftπ cubeVals0 c112.2.2 = -1 / 2 := by
  have h := stepLoc_pi c101_pi.1 c111_pi.1 c102_pi.1 c111_pi.2.1 c102_pi.2.1 c101_pi.2.2
    bL_pi cL_pi (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
private lemma c220_pi : ratLiftπ cubeVals0 c220.1 = 5 / 2 ∧
    ratLiftπ cubeVals0 c220.2.1 = -2 ∧ ratLiftπ cubeVals0 c220.2.2 = -3 / 2 := by
  have h := stepLoc_pi c110_pi.1 c210_pi.1 c120_pi.1 c210_pi.2.1 c120_pi.2.1 c110_pi.2.2
    aL_pi bL_pi (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
private lemma c202_pi : ratLiftπ cubeVals0 c202.1 = -1 ∧ ratLiftπ cubeVals0 c202.2.1 = 8 ∧
    ratLiftπ cubeVals0 c202.2.2 = 4 := by
  have h := stepLoc_pi c101_pi.1 c201_pi.1 c102_pi.1 c201_pi.2.1 c102_pi.2.1 c101_pi.2.2
    aL_pi cL_pi (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
private lemma c022_pi : ratLiftπ cubeVals0 c022.1 = -37 / 8 ∧
    ratLiftπ cubeVals0 c022.2.1 = 8 ∧ ratLiftπ cubeVals0 c022.2.2 = 23 / 24 := by
  have h := stepLoc_pi c011_pi.1 c021_pi.1 c012_pi.1 c021_pi.2.1 c012_pi.2.1 c011_pi.2.2
    bL_pi cL_pi (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
private lemma c221_pi : ratLiftπ cubeVals0 c221.1 = 10 / 11 ∧
    ratLiftπ cubeVals0 c221.2.1 = -20 / 11 ∧ ratLiftπ cubeVals0 c221.2.2 = 47 / 11 := by
  have h := stepLoc_pi c210_pi.1 c220_pi.1 c211_pi.1 c220_pi.2.1 c211_pi.2.1 c210_pi.2.2
    bL_pi cL_pi (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
private lemma c212_pi : ratLiftπ cubeVals0 c212.1 = -5 / 9 ∧
    ratLiftπ cubeVals0 c212.2.1 = -25 / 9 ∧ ratLiftπ cubeVals0 c212.2.2 = -67 / 9 := by
  have h := stepLoc_pi c201_pi.1 c211_pi.1 c202_pi.1 c211_pi.2.1 c202_pi.2.1 c201_pi.2.2
    bL_pi cL_pi (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
private lemma c122_pi : ratLiftπ cubeVals0 c122.1 = -20 / 7 ∧
    ratLiftπ cubeVals0 c122.2.1 = -30 / 7 ∧ ratLiftπ cubeVals0 c122.2.2 = 73 / 14 := by
  have h := stepLoc_pi c111_pi.1 c121_pi.1 c112_pi.1 c121_pi.2.1 c112_pi.2.1 c111_pi.2.2
    bL_pi cL_pi (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩
private lemma c222_pi : ratLiftπ cubeVals0 c222.1 = 19 / 29 ∧
    ratLiftπ cubeVals0 c222.2.1 = -513 / 145 ∧ ratLiftπ cubeVals0 c222.2.2 = 70 / 29 := by
  have h := stepLoc_pi c211_pi.1 c221_pi.1 c212_pi.1 c221_pi.2.1 c212_pi.2.1 c211_pi.2.2
    bL_pi cL_pi (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.1.trans (by norm_num), h.2.2.trans (by norm_num)⟩

end CubeLocDefs

/-! ### 3. Stepwise `FracPoly 15` equations and `fracCube27_identities` -/

section FracProof

private lemma nz_sub {u v : RatLoc cubeVals0} {uQ vQ : ℚ}
    (hu : ratLiftπ cubeVals0 u = uQ) (hv : ratLiftπ cubeVals0 v = vQ) (hne : uQ ≠ vQ) :
    ratLiftπ cubeVals0 (u - v) ≠ 0 := by
  rw [map_sub, hu, hv]; exact sub_ne_zero.mpr hne

private lemma f110_step : fOf c110 = lpBSQ3CompStep (fOf c000).1 (fOf c100).1 (fOf c010).1
    (fOf c100).2.1 (fOf c010).2.1 (fOf c000).2.2 0 (fracCubeX 12) (fracCubeX 13) := by
  rw [fOf, c110, ← aL_iota, ← bL_iota]
  exact stepLoc_iota (nz_sub c010_pi.1 c100_pi.1 (by norm_num))
private lemma f101_step : fOf c101 = lpBSQ3CompStep (fOf c000).1 (fOf c100).1 (fOf c001).1
    (fOf c100).2.1 (fOf c001).2.1 (fOf c000).2.2 0 (fracCubeX 12) (fracCubeX 14) := by
  rw [fOf, c101, ← aL_iota, ← cL_iota]
  exact stepLoc_iota (nz_sub c001_pi.1 c100_pi.1 (by norm_num))
private lemma f011_step : fOf c011 = lpBSQ3CompStep (fOf c000).1 (fOf c010).1 (fOf c001).1
    (fOf c010).2.1 (fOf c001).2.1 (fOf c000).2.2 0 (fracCubeX 13) (fracCubeX 14) := by
  rw [fOf, c011, ← bL_iota, ← cL_iota]
  exact stepLoc_iota (nz_sub c001_pi.1 c010_pi.1 (by norm_num))
private lemma f111_step : fOf c111 = cubePathN (fOf c100).1 (fOf c110).1 (fOf c101).1
    (fOf c110).2.1 (fOf c101).2.1 (fOf c100).2.2 0 (fracCubeX 13) (fracCubeX 14) := by
  rw [cubePathN_def, fOf, c111, ← bL_iota, ← cL_iota]
  exact stepLoc_iota (nz_sub c101_pi.1 c110_pi.1 (by norm_num))
private lemma f210_step : fOf c210 = lpBSQ3CompStep (fOf c100).1 (fOf c200).1 (fOf c110).1
    (fOf c200).2.1 (fOf c110).2.1 (fOf c100).2.2 0 (fracCubeX 12) (fracCubeX 13) := by
  rw [fOf, c210, ← aL_iota, ← bL_iota]
  exact stepLoc_iota (nz_sub c110_pi.1 c200_pi.1 (by norm_num))
private lemma f201_step : fOf c201 = lpBSQ3CompStep (fOf c100).1 (fOf c200).1 (fOf c101).1
    (fOf c200).2.1 (fOf c101).2.1 (fOf c100).2.2 0 (fracCubeX 12) (fracCubeX 14) := by
  rw [fOf, c201, ← aL_iota, ← cL_iota]
  exact stepLoc_iota (nz_sub c101_pi.1 c200_pi.1 (by norm_num))
private lemma f120_step : fOf c120 = lpBSQ3CompStep (fOf c010).1 (fOf c110).1 (fOf c020).1
    (fOf c110).2.1 (fOf c020).2.1 (fOf c010).2.2 0 (fracCubeX 12) (fracCubeX 13) := by
  rw [fOf, c120, ← aL_iota, ← bL_iota]
  exact stepLoc_iota (nz_sub c020_pi.1 c110_pi.1 (by norm_num))
private lemma f021_step : fOf c021 = lpBSQ3CompStep (fOf c010).1 (fOf c020).1 (fOf c011).1
    (fOf c020).2.1 (fOf c011).2.1 (fOf c010).2.2 0 (fracCubeX 13) (fracCubeX 14) := by
  rw [fOf, c021, ← bL_iota, ← cL_iota]
  exact stepLoc_iota (nz_sub c011_pi.1 c020_pi.1 (by norm_num))
private lemma f102_step : fOf c102 = lpBSQ3CompStep (fOf c001).1 (fOf c101).1 (fOf c002).1
    (fOf c101).2.1 (fOf c002).2.1 (fOf c001).2.2 0 (fracCubeX 12) (fracCubeX 14) := by
  rw [fOf, c102, ← aL_iota, ← cL_iota]
  exact stepLoc_iota (nz_sub c002_pi.1 c101_pi.1 (by norm_num))
private lemma f012_step : fOf c012 = lpBSQ3CompStep (fOf c001).1 (fOf c011).1 (fOf c002).1
    (fOf c011).2.1 (fOf c002).2.1 (fOf c001).2.2 0 (fracCubeX 13) (fracCubeX 14) := by
  rw [fOf, c012, ← bL_iota, ← cL_iota]
  exact stepLoc_iota (nz_sub c002_pi.1 c011_pi.1 (by norm_num))
private lemma f211_step : fOf c211 = cubePathN (fOf c200).1 (fOf c210).1 (fOf c201).1
    (fOf c210).2.1 (fOf c201).2.1 (fOf c200).2.2 0 (fracCubeX 13) (fracCubeX 14) := by
  rw [cubePathN_def, fOf, c211, ← bL_iota, ← cL_iota]
  exact stepLoc_iota (nz_sub c201_pi.1 c210_pi.1 (by norm_num))
private lemma f121_step : fOf c121 = cubePathN (fOf c110).1 (fOf c120).1 (fOf c111).1
    (fOf c120).2.1 (fOf c111).2.1 (fOf c110).2.2 0 (fracCubeX 13) (fracCubeX 14) := by
  rw [cubePathN_def, fOf, c121, ← bL_iota, ← cL_iota]
  exact stepLoc_iota (nz_sub c111_pi.1 c120_pi.1 (by norm_num))
private lemma f112_step : fOf c112 = cubePathN (fOf c101).1 (fOf c111).1 (fOf c102).1
    (fOf c111).2.1 (fOf c102).2.1 (fOf c101).2.2 0 (fracCubeX 13) (fracCubeX 14) := by
  rw [cubePathN_def, fOf, c112, ← bL_iota, ← cL_iota]
  exact stepLoc_iota (nz_sub c102_pi.1 c111_pi.1 (by norm_num))
private lemma f220_step : fOf c220 = lpBSQ3CompStep (fOf c110).1 (fOf c210).1 (fOf c120).1
    (fOf c210).2.1 (fOf c120).2.1 (fOf c110).2.2 0 (fracCubeX 12) (fracCubeX 13) := by
  rw [fOf, c220, ← aL_iota, ← bL_iota]
  exact stepLoc_iota (nz_sub c120_pi.1 c210_pi.1 (by norm_num))
private lemma f202_step : fOf c202 = lpBSQ3CompStep (fOf c101).1 (fOf c201).1 (fOf c102).1
    (fOf c201).2.1 (fOf c102).2.1 (fOf c101).2.2 0 (fracCubeX 12) (fracCubeX 14) := by
  rw [fOf, c202, ← aL_iota, ← cL_iota]
  exact stepLoc_iota (nz_sub c102_pi.1 c201_pi.1 (by norm_num))
private lemma f022_step : fOf c022 = lpBSQ3CompStep (fOf c011).1 (fOf c021).1 (fOf c012).1
    (fOf c021).2.1 (fOf c012).2.1 (fOf c011).2.2 0 (fracCubeX 13) (fracCubeX 14) := by
  rw [fOf, c022, ← bL_iota, ← cL_iota]
  exact stepLoc_iota (nz_sub c012_pi.1 c021_pi.1 (by norm_num))
private lemma f221_step : fOf c221 = cubePathN (fOf c210).1 (fOf c220).1 (fOf c211).1
    (fOf c220).2.1 (fOf c211).2.1 (fOf c210).2.2 0 (fracCubeX 13) (fracCubeX 14) := by
  rw [cubePathN_def, fOf, c221, ← bL_iota, ← cL_iota]
  exact stepLoc_iota (nz_sub c211_pi.1 c220_pi.1 (by norm_num))
private lemma f212_step : fOf c212 = cubePathN (fOf c201).1 (fOf c211).1 (fOf c202).1
    (fOf c211).2.1 (fOf c202).2.1 (fOf c201).2.2 0 (fracCubeX 13) (fracCubeX 14) := by
  rw [cubePathN_def, fOf, c212, ← bL_iota, ← cL_iota]
  exact stepLoc_iota (nz_sub c202_pi.1 c211_pi.1 (by norm_num))
private lemma f122_step : fOf c122 = cubePathN (fOf c111).1 (fOf c121).1 (fOf c112).1
    (fOf c121).2.1 (fOf c112).2.1 (fOf c111).2.2 0 (fracCubeX 13) (fracCubeX 14) := by
  rw [cubePathN_def, fOf, c122, ← bL_iota, ← cL_iota]
  exact stepLoc_iota (nz_sub c112_pi.1 c121_pi.1 (by norm_num))
private lemma f222_step : fOf c222 = cubePathN (fOf c211).1 (fOf c221).1 (fOf c212).1
    (fOf c221).2.1 (fOf c212).2.1 (fOf c211).2.2 0 (fracCubeX 13) (fracCubeX 14) := by
  rw [cubePathN_def, fOf, c222, ← bL_iota, ← cL_iota]
  exact stepLoc_iota (nz_sub c212_pi.1 c221_pi.1 (by norm_num))

private lemma f110_w : (fOf c110).1 = fracCubeX 4 := by
  rw [f110_step, lpBSQ3CompStep_fst]
  have hd : (fOf c010).1 - (fOf c100).1 ≠ 0 :=
    sub_ne_zero.mpr (ne_fOf c010_pi.1 c100_pi.1 (by norm_num))
  simp only [fOf, c010, c100, map_sub, map_mul, mkCubeL_iota] at hd ⊢
  field_simp [hd]; simp

private lemma f101_w : (fOf c101).1 = fracCubeX 9 := by
  rw [f101_step, lpBSQ3CompStep_fst]
  have hd : (fOf c001).1 - (fOf c100).1 ≠ 0 :=
    sub_ne_zero.mpr (ne_fOf c001_pi.1 c100_pi.1 (by norm_num))
  simp only [fOf, c001, c100, map_sub, map_mul, mkCubeL_iota] at hd ⊢
  field_simp [hd]; simp

private lemma f210_w : (fOf c210).1 = fracCubeX 5 := by
  rw [f210_step, lpBSQ3CompStep_fst]
  have hd : (fOf c110).1 - (fOf c200).1 ≠ 0 :=
    sub_ne_zero.mpr (ne_fOf c110_pi.1 c200_pi.1 (by norm_num))
  have h1 : (fOf c110).1 = fracCubeX 4 := f110_w
  have h2 : (fOf c200).1 = fracCubeX 2 := by simp [fOf, c200, mkCubeL_iota]
  have hx1 : (fOf c200).2.1 = (fOf c110).2.1 - fracCubeX 5 * (fracCubeX 4 - fracCubeX 2) := by
    simp [fOf, c200, mkCubeL_iota]
  rw [h1, h2] at hd
  rw [hx1, h1, h2]; field_simp [hd]; ring

private lemma f120_w : (fOf c120).1 = fracCubeX 7 := by
  rw [f120_step, lpBSQ3CompStep_fst]
  have hd : (fOf c020).1 - (fOf c110).1 ≠ 0 :=
    sub_ne_zero.mpr (ne_fOf c020_pi.1 c110_pi.1 (by norm_num))
  have h1 : (fOf c110).1 = fracCubeX 4 := f110_w
  have h2 : (fOf c020).1 = fracCubeX 6 := by simp [fOf, c020, mkCubeL_iota]
  have hx2 : (fOf c020).2.1 = (fOf c110).2.1 + fracCubeX 7 * (fracCubeX 6 - fracCubeX 4) := by
    simp [fOf, c020, mkCubeL_iota]
  rw [h2, h1] at hd
  rw [hx2, h1, h2]; field_simp [hd]; ring

private lemma f102_w : (fOf c102).1 = fracCubeX 11 := by
  rw [f102_step, lpBSQ3CompStep_fst]
  have hd : (fOf c002).1 - (fOf c101).1 ≠ 0 :=
    sub_ne_zero.mpr (ne_fOf c002_pi.1 c101_pi.1 (by norm_num))
  have h1 : (fOf c101).1 = fracCubeX 9 := f101_w
  have h2 : (fOf c002).1 = fracCubeX 10 := by simp [fOf, c002, mkCubeL_iota]
  have hx2 : (fOf c002).2.1 = (fOf c101).2.1 + fracCubeX 11 * (fracCubeX 10 - fracCubeX 9) := by
    simp [fOf, c002, mkCubeL_iota]
  rw [h2, h1] at hd
  rw [hx2, h1, h2]; field_simp [hd]; ring

private lemma subcube000_faces :
    let f000 := fOf c000; let f100 := fOf c100; let f010 := fOf c010; let f001 := fOf c001
    let f110 := fOf c110; let f101 := fOf c101; let f011 := fOf c011; let f111 := fOf c111
    let α := fracCubeX 12; let β := fracCubeX 13; let γ := fracCubeX 14
    f111 = cubePathM f010.1 f110.1 f011.1 f110.2.1 f011.2.1 f010.2.2 0 α γ ∧
    cubePathM f010.1 f110.1 f011.1 f110.2.1 f011.2.1 f010.2.2 0 α γ =
      cubePathL f001.1 f101.1 f011.1 f101.2.1 f011.2.1 f001.2.2 0 α β ∧
    (f110.1 = (f010.2.1 - f100.2.1) / (f010.1 - f100.1) ∧
      f000.1 = (f010.2.2 - f100.2.2) / (f010.1 - f100.1) ∧
      f110.2.1 = f000.1 * f110.1 - f000.2.2 + (β ^ 3 - α ^ 3) / (f010.1 - f100.1)) ∧
    (f101.1 = (f001.2.1 - f100.2.1) / (f001.1 - f100.1) ∧
      f000.1 = (f001.2.2 - f100.2.2) / (f001.1 - f100.1) ∧
      f101.2.1 = f000.1 * f101.1 - f000.2.2 + (γ ^ 3 - α ^ 3) / (f001.1 - f100.1)) ∧
    (f011.1 = (f001.2.1 - f010.2.1) / (f001.1 - f010.1) ∧
      f000.1 = (f001.2.2 - f010.2.2) / (f001.1 - f010.1) ∧
      f011.2.1 = f000.1 * f011.1 - f000.2.2 + (γ ^ 3 - β ^ 3) / (f001.1 - f010.1)) ∧
    (f111.1 = (f101.2.1 - f110.2.1) / (f101.1 - f110.1) ∧
      f100.1 = (f101.2.2 - f110.2.2) / (f101.1 - f110.1) ∧
      f111.2.1 = f100.1 * f111.1 - f100.2.2 + (γ ^ 3 - β ^ 3) / (f101.1 - f110.1)) ∧
    (f111.1 = (f011.2.1 - f110.2.1) / (f011.1 - f110.1) ∧
      f010.1 = (f011.2.2 - f110.2.2) / (f011.1 - f110.1) ∧
      f111.2.1 = f010.1 * f111.1 - f010.2.2 + (γ ^ 3 - α ^ 3) / (f011.1 - f110.1)) ∧
    (f111.1 = (f011.2.1 - f101.2.1) / (f011.1 - f101.1) ∧
      f001.1 = (f011.2.2 - f101.2.2) / (f011.1 - f101.1) ∧
      f111.2.1 = f001.1 * f111.1 - f001.2.2 + (β ^ 3 - α ^ 3) / (f011.1 - f101.1)) := by
  have hy_nm :
      (fOf c000).1 = ((fOf c010).2.2 - (fOf c100).2.2) / ((fOf c010).1 - (fOf c100).1) := by
    rw [eq_div_iff (sub_ne_zero.mpr (ne_fOf c010_pi.1 c100_pi.1 (by norm_num)))]
    simp [fOf, c000, c100, c010]; ring
  have hy_nl :
      (fOf c000).1 = ((fOf c001).2.2 - (fOf c100).2.2) / ((fOf c001).1 - (fOf c100).1) := by
    rw [eq_div_iff (sub_ne_zero.mpr (ne_fOf c001_pi.1 c100_pi.1 (by norm_num)))]
    simp [fOf, c000, c100, c001]; ring
  have hy_ml :
      (fOf c000).1 = ((fOf c001).2.2 - (fOf c010).2.2) / ((fOf c001).1 - (fOf c010).1) := by
    rw [eq_div_iff (sub_ne_zero.mpr (ne_fOf c001_pi.1 c010_pi.1 (by norm_num)))]
    simp [fOf, c000, c010, c001]; ring
  have hC := bsq3Comp_cube_all_faces (fOf c000).1 (fOf c100).1 (fOf c010).1 (fOf c001).1
    (fOf c000).2.1 (fOf c100).2.1 (fOf c010).2.1 (fOf c001).2.1
    (fOf c000).2.2 (fOf c100).2.2 (fOf c010).2.2 (fOf c001).2.2 0 0
    (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
    (ne_fOf c010_pi.1 c100_pi.1 (by norm_num))
    (ne_fOf c001_pi.1 c100_pi.1 (by norm_num))
    (ne_fOf c001_pi.1 c010_pi.1 (by norm_num))
    hy_nm hy_nl hy_ml
    (hS_fOf c100_pi.1 c010_pi.1 c001_pi.1 c100_pi.2.1 c010_pi.2.1 c001_pi.2.1 (by norm_num))
  dsimp only at hC
  rwa [← f110_step, ← f101_step, ← f011_step, ← f111_step] at hC

private lemma subcube100_faces :
    let f100 := fOf c100; let f200 := fOf c200; let f110 := fOf c110; let f101 := fOf c101
    let f210 := fOf c210; let f201 := fOf c201; let f111 := fOf c111; let f211 := fOf c211
    let α := fracCubeX 12; let β := fracCubeX 13; let γ := fracCubeX 14
    f211 = cubePathM f110.1 f210.1 f111.1 f210.2.1 f111.2.1 f110.2.2 0 α γ ∧
    cubePathM f110.1 f210.1 f111.1 f210.2.1 f111.2.1 f110.2.2 0 α γ =
      cubePathL f101.1 f201.1 f111.1 f201.2.1 f111.2.1 f101.2.2 0 α β ∧
    (f210.1 = (f110.2.1 - f200.2.1) / (f110.1 - f200.1) ∧
      f100.1 = (f110.2.2 - f200.2.2) / (f110.1 - f200.1) ∧
      f210.2.1 = f100.1 * f210.1 - f100.2.2 + (β ^ 3 - α ^ 3) / (f110.1 - f200.1)) ∧
    (f201.1 = (f101.2.1 - f200.2.1) / (f101.1 - f200.1) ∧
      f100.1 = (f101.2.2 - f200.2.2) / (f101.1 - f200.1) ∧
      f201.2.1 = f100.1 * f201.1 - f100.2.2 + (γ ^ 3 - α ^ 3) / (f101.1 - f200.1)) ∧
    (f111.1 = (f101.2.1 - f110.2.1) / (f101.1 - f110.1) ∧
      f100.1 = (f101.2.2 - f110.2.2) / (f101.1 - f110.1) ∧
      f111.2.1 = f100.1 * f111.1 - f100.2.2 + (γ ^ 3 - β ^ 3) / (f101.1 - f110.1)) ∧
    (f211.1 = (f201.2.1 - f210.2.1) / (f201.1 - f210.1) ∧
      f200.1 = (f201.2.2 - f210.2.2) / (f201.1 - f210.1) ∧
      f211.2.1 = f200.1 * f211.1 - f200.2.2 + (γ ^ 3 - β ^ 3) / (f201.1 - f210.1)) ∧
    (f211.1 = (f111.2.1 - f210.2.1) / (f111.1 - f210.1) ∧
      f110.1 = (f111.2.2 - f210.2.2) / (f111.1 - f210.1) ∧
      f211.2.1 = f110.1 * f211.1 - f110.2.2 + (γ ^ 3 - α ^ 3) / (f111.1 - f210.1)) ∧
    (f211.1 = (f111.2.1 - f201.2.1) / (f111.1 - f201.1) ∧
      f101.1 = (f111.2.2 - f201.2.2) / (f111.1 - f201.1) ∧
      f211.2.1 = f101.1 * f211.1 - f101.2.2 + (β ^ 3 - α ^ 3) / (f111.1 - f201.1)) := by
  have hy_nm :
      (fOf c100).1 = ((fOf c110).2.2 - (fOf c200).2.2) / ((fOf c110).1 - (fOf c200).1) := by
    have h110y : (fOf c110).2.2 = (fOf c100).1 * (fOf c110).1 - (fOf c100).2.1 := by
      rw [f110_step, lpBSQ3CompStep_snd_snd, lpBSQ3CompStep_fst]
      have hd := sub_ne_zero.mpr (ne_fOf c010_pi.1 c100_pi.1 (by norm_num))
      field_simp [hd]; ring
    have h200y : (fOf c200).2.2 = (fOf c100).1 * (fOf c200).1 - (fOf c100).2.1 := by
      simp [fOf, c100, c200]
    rw [eq_div_iff (sub_ne_zero.mpr (ne_fOf c110_pi.1 c200_pi.1 (by norm_num))), h110y, h200y]
    ring
  have hy_nl :
      (fOf c100).1 = ((fOf c101).2.2 - (fOf c200).2.2) / ((fOf c101).1 - (fOf c200).1) := by
    have h101y : (fOf c101).2.2 = (fOf c100).1 * (fOf c101).1 - (fOf c100).2.1 := by
      rw [f101_step, lpBSQ3CompStep_snd_snd, lpBSQ3CompStep_fst]
      have hd := sub_ne_zero.mpr (ne_fOf c001_pi.1 c100_pi.1 (by norm_num))
      field_simp [hd]; ring
    have h200y : (fOf c200).2.2 = (fOf c100).1 * (fOf c200).1 - (fOf c100).2.1 := by
      simp [fOf, c100, c200]
    rw [eq_div_iff (sub_ne_zero.mpr (ne_fOf c101_pi.1 c200_pi.1 (by norm_num))), h101y, h200y]
    ring
  have hC := bsq3Comp_cube_all_faces (fOf c100).1 (fOf c200).1 (fOf c110).1 (fOf c101).1
    (fOf c100).2.1 (fOf c200).2.1 (fOf c110).2.1 (fOf c101).2.1
    (fOf c100).2.2 (fOf c200).2.2 (fOf c110).2.2 (fOf c101).2.2 0 0
    (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
    (ne_fOf c110_pi.1 c200_pi.1 (by norm_num))
    (ne_fOf c101_pi.1 c200_pi.1 (by norm_num))
    (ne_fOf c101_pi.1 c110_pi.1 (by norm_num))
    hy_nm hy_nl subcube000_faces.2.2.2.2.2.1.2.1
    (hS_fOf c200_pi.1 c110_pi.1 c101_pi.1 c200_pi.2.1 c110_pi.2.1 c101_pi.2.1 (by norm_num))
  dsimp only at hC
  have hb : lpBSQ3CompStep (fOf c100).1 (fOf c110).1 (fOf c101).1
      (fOf c110).2.1 (fOf c101).2.1 (fOf c100).2.2 0 (fracCubeX 13) (fracCubeX 14) = fOf c111 := by
    rw [f111_step, cubePathN_def]
  rwa [← f210_step, ← f201_step, hb, ← f211_step] at hC

private lemma subcube010_faces :
    let f010 := fOf c010; let f110 := fOf c110; let f020 := fOf c020; let f011 := fOf c011
    let f120 := fOf c120; let f111 := fOf c111; let f021 := fOf c021; let f121 := fOf c121
    let α := fracCubeX 12; let β := fracCubeX 13; let γ := fracCubeX 14
    f121 = cubePathM f020.1 f120.1 f021.1 f120.2.1 f021.2.1 f020.2.2 0 α γ ∧
    cubePathM f020.1 f120.1 f021.1 f120.2.1 f021.2.1 f020.2.2 0 α γ =
      cubePathL f011.1 f111.1 f021.1 f111.2.1 f021.2.1 f011.2.2 0 α β ∧
    (f120.1 = (f020.2.1 - f110.2.1) / (f020.1 - f110.1) ∧
      f010.1 = (f020.2.2 - f110.2.2) / (f020.1 - f110.1) ∧
      f120.2.1 = f010.1 * f120.1 - f010.2.2 + (β ^ 3 - α ^ 3) / (f020.1 - f110.1)) ∧
    (f111.1 = (f011.2.1 - f110.2.1) / (f011.1 - f110.1) ∧
      f010.1 = (f011.2.2 - f110.2.2) / (f011.1 - f110.1) ∧
      f111.2.1 = f010.1 * f111.1 - f010.2.2 + (γ ^ 3 - α ^ 3) / (f011.1 - f110.1)) ∧
    (f021.1 = (f011.2.1 - f020.2.1) / (f011.1 - f020.1) ∧
      f010.1 = (f011.2.2 - f020.2.2) / (f011.1 - f020.1) ∧
      f021.2.1 = f010.1 * f021.1 - f010.2.2 + (γ ^ 3 - β ^ 3) / (f011.1 - f020.1)) ∧
    (f121.1 = (f111.2.1 - f120.2.1) / (f111.1 - f120.1) ∧
      f110.1 = (f111.2.2 - f120.2.2) / (f111.1 - f120.1) ∧
      f121.2.1 = f110.1 * f121.1 - f110.2.2 + (γ ^ 3 - β ^ 3) / (f111.1 - f120.1)) ∧
    (f121.1 = (f021.2.1 - f120.2.1) / (f021.1 - f120.1) ∧
      f020.1 = (f021.2.2 - f120.2.2) / (f021.1 - f120.1) ∧
      f121.2.1 = f020.1 * f121.1 - f020.2.2 + (γ ^ 3 - α ^ 3) / (f021.1 - f120.1)) ∧
    (f121.1 = (f021.2.1 - f111.2.1) / (f021.1 - f111.1) ∧
      f011.1 = (f021.2.2 - f111.2.2) / (f021.1 - f111.1) ∧
      f121.2.1 = f011.1 * f121.1 - f011.2.2 + (β ^ 3 - α ^ 3) / (f021.1 - f111.1)) := by
  have hy_nm :
      (fOf c010).1 = ((fOf c020).2.2 - (fOf c110).2.2) / ((fOf c020).1 - (fOf c110).1) := by
    have h110y : (fOf c110).2.2 = (fOf c010).1 * (fOf c110).1 - (fOf c010).2.1 := by
      rw [f110_step, lpBSQ3CompStep_snd_snd, lpBSQ3CompStep_fst]
      have hd := sub_ne_zero.mpr (ne_fOf c010_pi.1 c100_pi.1 (by norm_num))
      field_simp [hd]; ring
    have h020y : (fOf c020).2.2 = (fOf c010).1 * (fOf c020).1 - (fOf c010).2.1 := by
      simp [fOf, c010, c020]
    rw [eq_div_iff (sub_ne_zero.mpr (ne_fOf c020_pi.1 c110_pi.1 (by norm_num))), h110y, h020y]
    ring
  have hy_ml :
      (fOf c010).1 = ((fOf c011).2.2 - (fOf c020).2.2) / ((fOf c011).1 - (fOf c020).1) := by
    have h011y : (fOf c011).2.2 = (fOf c010).1 * (fOf c011).1 - (fOf c010).2.1 := by
      rw [f011_step, lpBSQ3CompStep_snd_snd, lpBSQ3CompStep_fst]
      have hd := sub_ne_zero.mpr (ne_fOf c001_pi.1 c010_pi.1 (by norm_num))
      field_simp [hd]; ring
    have h020y : (fOf c020).2.2 = (fOf c010).1 * (fOf c020).1 - (fOf c010).2.1 := by
      simp [fOf, c010, c020]
    rw [eq_div_iff (sub_ne_zero.mpr (ne_fOf c011_pi.1 c020_pi.1 (by norm_num))), h011y, h020y]
    ring
  have hC := bsq3Comp_cube_all_faces (fOf c010).1 (fOf c110).1 (fOf c020).1 (fOf c011).1
    (fOf c010).2.1 (fOf c110).2.1 (fOf c020).2.1 (fOf c011).2.1
    (fOf c010).2.2 (fOf c110).2.2 (fOf c020).2.2 (fOf c011).2.2 0 0
    (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
    (ne_fOf c020_pi.1 c110_pi.1 (by norm_num))
    (ne_fOf c011_pi.1 c110_pi.1 (by norm_num))
    (ne_fOf c011_pi.1 c020_pi.1 (by norm_num))
    hy_nm subcube000_faces.2.2.2.2.2.2.1.2.1 hy_ml
    (hS_fOf c110_pi.1 c020_pi.1 c011_pi.1 c110_pi.2.1 c020_pi.2.1 c011_pi.2.1 (by norm_num))
  dsimp only at hC
  have htb : lpBSQ3CompStep (fOf c010).1 (fOf c110).1 (fOf c011).1
      (fOf c110).2.1 (fOf c011).2.1 (fOf c010).2.2 0 (fracCubeX 12) (fracCubeX 14) = fOf c111 := by
    have hm : cubePathM (fOf c010).1 (fOf c110).1 (fOf c011).1
        (fOf c110).2.1 (fOf c011).2.1 (fOf c010).2.2 0 (fracCubeX 12) (fracCubeX 14) = fOf c111 :=
      subcube000_faces.1.symm
    simpa only [cubePathM_def] using hm
  rwa [← f120_step, htb, ← f021_step, ← f121_step] at hC

private lemma subcube001_faces :
    let f001 := fOf c001; let f101 := fOf c101; let f011 := fOf c011; let f002 := fOf c002
    let f111 := fOf c111; let f102 := fOf c102; let f012 := fOf c012; let f112 := fOf c112
    let α := fracCubeX 12; let β := fracCubeX 13; let γ := fracCubeX 14
    f112 = cubePathM f011.1 f111.1 f012.1 f111.2.1 f012.2.1 f011.2.2 0 α γ ∧
    cubePathM f011.1 f111.1 f012.1 f111.2.1 f012.2.1 f011.2.2 0 α γ =
      cubePathL f002.1 f102.1 f012.1 f102.2.1 f012.2.1 f002.2.2 0 α β ∧
    (f111.1 = (f011.2.1 - f101.2.1) / (f011.1 - f101.1) ∧
      f001.1 = (f011.2.2 - f101.2.2) / (f011.1 - f101.1) ∧
      f111.2.1 = f001.1 * f111.1 - f001.2.2 + (β ^ 3 - α ^ 3) / (f011.1 - f101.1)) ∧
    (f102.1 = (f002.2.1 - f101.2.1) / (f002.1 - f101.1) ∧
      f001.1 = (f002.2.2 - f101.2.2) / (f002.1 - f101.1) ∧
      f102.2.1 = f001.1 * f102.1 - f001.2.2 + (γ ^ 3 - α ^ 3) / (f002.1 - f101.1)) ∧
    (f012.1 = (f002.2.1 - f011.2.1) / (f002.1 - f011.1) ∧
      f001.1 = (f002.2.2 - f011.2.2) / (f002.1 - f011.1) ∧
      f012.2.1 = f001.1 * f012.1 - f001.2.2 + (γ ^ 3 - β ^ 3) / (f002.1 - f011.1)) ∧
    (f112.1 = (f102.2.1 - f111.2.1) / (f102.1 - f111.1) ∧
      f101.1 = (f102.2.2 - f111.2.2) / (f102.1 - f111.1) ∧
      f112.2.1 = f101.1 * f112.1 - f101.2.2 + (γ ^ 3 - β ^ 3) / (f102.1 - f111.1)) ∧
    (f112.1 = (f012.2.1 - f111.2.1) / (f012.1 - f111.1) ∧
      f011.1 = (f012.2.2 - f111.2.2) / (f012.1 - f111.1) ∧
      f112.2.1 = f011.1 * f112.1 - f011.2.2 + (γ ^ 3 - α ^ 3) / (f012.1 - f111.1)) ∧
    (f112.1 = (f012.2.1 - f102.2.1) / (f012.1 - f102.1) ∧
      f002.1 = (f012.2.2 - f102.2.2) / (f012.1 - f102.1) ∧
      f112.2.1 = f002.1 * f112.1 - f002.2.2 + (β ^ 3 - α ^ 3) / (f012.1 - f102.1)) := by
  have hy_nl :
      (fOf c001).1 = ((fOf c002).2.2 - (fOf c101).2.2) / ((fOf c002).1 - (fOf c101).1) := by
    have h101y : (fOf c101).2.2 = (fOf c001).1 * (fOf c101).1 - (fOf c001).2.1 := by
      rw [f101_step, lpBSQ3CompStep_snd_snd, lpBSQ3CompStep_fst]
      have hd := sub_ne_zero.mpr (ne_fOf c001_pi.1 c100_pi.1 (by norm_num))
      field_simp [hd]; ring
    have h002y : (fOf c002).2.2 = (fOf c001).1 * (fOf c002).1 - (fOf c001).2.1 := by
      simp [fOf, c001, c002]
    rw [eq_div_iff (sub_ne_zero.mpr (ne_fOf c002_pi.1 c101_pi.1 (by norm_num))), h101y, h002y]
    ring
  have hy_ml :
      (fOf c001).1 = ((fOf c002).2.2 - (fOf c011).2.2) / ((fOf c002).1 - (fOf c011).1) := by
    have h011y : (fOf c011).2.2 = (fOf c001).1 * (fOf c011).1 - (fOf c001).2.1 := by
      rw [f011_step, lpBSQ3CompStep_snd_snd, lpBSQ3CompStep_fst]
      have hd := sub_ne_zero.mpr (ne_fOf c001_pi.1 c010_pi.1 (by norm_num))
      field_simp [hd]; ring
    have h002y : (fOf c002).2.2 = (fOf c001).1 * (fOf c002).1 - (fOf c001).2.1 := by
      simp [fOf, c001, c002]
    rw [eq_div_iff (sub_ne_zero.mpr (ne_fOf c002_pi.1 c011_pi.1 (by norm_num))), h011y, h002y]
    ring
  have hC := bsq3Comp_cube_all_faces (fOf c001).1 (fOf c101).1 (fOf c011).1 (fOf c002).1
    (fOf c001).2.1 (fOf c101).2.1 (fOf c011).2.1 (fOf c002).2.1
    (fOf c001).2.2 (fOf c101).2.2 (fOf c011).2.2 (fOf c002).2.2 0 0
    (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
    (ne_fOf c011_pi.1 c101_pi.1 (by norm_num))
    (ne_fOf c002_pi.1 c101_pi.1 (by norm_num))
    (ne_fOf c002_pi.1 c011_pi.1 (by norm_num))
    subcube000_faces.2.2.2.2.2.2.2.2.1 hy_nl hy_ml
    (hS_fOf c101_pi.1 c011_pi.1 c002_pi.1 c101_pi.2.1 c011_pi.2.1 c002_pi.2.1 (by norm_num))
  dsimp only at hC
  have hth : lpBSQ3CompStep (fOf c001).1 (fOf c101).1 (fOf c011).1
      (fOf c101).2.1 (fOf c011).2.1 (fOf c001).2.2 0 (fracCubeX 12) (fracCubeX 13) = fOf c111 := by
    have hl : cubePathL (fOf c001).1 (fOf c101).1 (fOf c011).1
        (fOf c101).2.1 (fOf c011).2.1 (fOf c001).2.2 0 (fracCubeX 12) (fracCubeX 13) =
        fOf c111 := by
      rw [← subcube000_faces.2.1, ← subcube000_faces.1]
    simpa only [cubePathL_def] using hl
  rwa [hth, ← f102_step, ← f012_step, ← f112_step] at hC

private lemma y_eq_of_top_pair {F : Type*} [Field F] {w w1 w2 w3 y1 y2 y3 : F}
    (h1 : w = (y3 - y1) / (w3 - w1)) (h2 : w = (y3 - y2) / (w3 - w2))
    (hd1 : w3 - w1 ≠ 0) (hd2 : w3 - w2 ≠ 0) (hd3 : w2 - w1 ≠ 0) :
    w = (y2 - y1) / (w2 - w1) := by
  have m1 := (eq_div_iff hd1).mp h1
  have m2 := (eq_div_iff hd2).mp h2
  rw [eq_div_iff hd3]; linear_combination m1 - m2

private lemma y_eq_of_bot_pair {F : Type*} [Field F] {w w0 w1 w2 y0 y1 y2 : F}
    (h1 : w = (y1 - y0) / (w1 - w0)) (h2 : w = (y2 - y0) / (w2 - w0))
    (hd1 : w1 - w0 ≠ 0) (hd2 : w2 - w0 ≠ 0) (hd3 : w2 - w1 ≠ 0) :
    w = (y2 - y1) / (w2 - w1) := by
  have m1 := (eq_div_iff hd1).mp h1
  have m2 := (eq_div_iff hd2).mp h2
  rw [eq_div_iff hd3]; linear_combination m2 - m1

private lemma subcube110_faces :
    let f110 := fOf c110; let f210 := fOf c210; let f120 := fOf c120; let f111 := fOf c111
    let f220 := fOf c220; let f211 := fOf c211; let f121 := fOf c121; let f221 := fOf c221
    let α := fracCubeX 12; let β := fracCubeX 13; let γ := fracCubeX 14
    f221 = cubePathM f120.1 f220.1 f121.1 f220.2.1 f121.2.1 f120.2.2 0 α γ ∧
    cubePathM f120.1 f220.1 f121.1 f220.2.1 f121.2.1 f120.2.2 0 α γ =
      cubePathL f111.1 f211.1 f121.1 f211.2.1 f121.2.1 f111.2.2 0 α β ∧
    (f220.1 = (f120.2.1 - f210.2.1) / (f120.1 - f210.1) ∧
      f110.1 = (f120.2.2 - f210.2.2) / (f120.1 - f210.1) ∧
      f220.2.1 = f110.1 * f220.1 - f110.2.2 + (β ^ 3 - α ^ 3) / (f120.1 - f210.1)) ∧
    (f211.1 = (f111.2.1 - f210.2.1) / (f111.1 - f210.1) ∧
      f110.1 = (f111.2.2 - f210.2.2) / (f111.1 - f210.1) ∧
      f211.2.1 = f110.1 * f211.1 - f110.2.2 + (γ ^ 3 - α ^ 3) / (f111.1 - f210.1)) ∧
    (f121.1 = (f111.2.1 - f120.2.1) / (f111.1 - f120.1) ∧
      f110.1 = (f111.2.2 - f120.2.2) / (f111.1 - f120.1) ∧
      f121.2.1 = f110.1 * f121.1 - f110.2.2 + (γ ^ 3 - β ^ 3) / (f111.1 - f120.1)) ∧
    (f221.1 = (f211.2.1 - f220.2.1) / (f211.1 - f220.1) ∧
      f210.1 = (f211.2.2 - f220.2.2) / (f211.1 - f220.1) ∧
      f221.2.1 = f210.1 * f221.1 - f210.2.2 + (γ ^ 3 - β ^ 3) / (f211.1 - f220.1)) ∧
    (f221.1 = (f121.2.1 - f220.2.1) / (f121.1 - f220.1) ∧
      f120.1 = (f121.2.2 - f220.2.2) / (f121.1 - f220.1) ∧
      f221.2.1 = f120.1 * f221.1 - f120.2.2 + (γ ^ 3 - α ^ 3) / (f121.1 - f220.1)) ∧
    (f221.1 = (f121.2.1 - f211.2.1) / (f121.1 - f211.1) ∧
      f111.1 = (f121.2.2 - f211.2.2) / (f121.1 - f211.1) ∧
      f221.2.1 = f111.1 * f221.1 - f111.2.2 + (β ^ 3 - α ^ 3) / (f121.1 - f211.1)) := by
  have hy_nl := subcube100_faces.2.2.2.2.2.2.1.2.1
  have hy_ml := subcube010_faces.2.2.2.2.2.1.2.1
  have hy_nm :
      (fOf c110).1 = ((fOf c120).2.2 - (fOf c210).2.2) / ((fOf c120).1 - (fOf c210).1) :=
    y_eq_of_top_pair hy_nl hy_ml
      (sub_ne_zero.mpr (ne_fOf c111_pi.1 c210_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c111_pi.1 c120_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c120_pi.1 c210_pi.1 (by norm_num)))
  have hC := bsq3Comp_cube_all_faces (fOf c110).1 (fOf c210).1 (fOf c120).1 (fOf c111).1
    (fOf c110).2.1 (fOf c210).2.1 (fOf c120).2.1 (fOf c111).2.1
    (fOf c110).2.2 (fOf c210).2.2 (fOf c120).2.2 (fOf c111).2.2 0 0
    (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
    (ne_fOf c120_pi.1 c210_pi.1 (by norm_num))
    (ne_fOf c111_pi.1 c210_pi.1 (by norm_num))
    (ne_fOf c111_pi.1 c120_pi.1 (by norm_num))
    hy_nm hy_nl hy_ml
    (hS_fOf c210_pi.1 c120_pi.1 c111_pi.1 c210_pi.2.1 c120_pi.2.1 c111_pi.2.1 (by norm_num))
  dsimp only at hC
  have htb : lpBSQ3CompStep (fOf c110).1 (fOf c210).1 (fOf c111).1
      (fOf c210).2.1 (fOf c111).2.1 (fOf c110).2.2 0 (fracCubeX 12) (fracCubeX 14) = fOf c211 := by
    have hm : cubePathM (fOf c110).1 (fOf c210).1 (fOf c111).1
        (fOf c210).2.1 (fOf c111).2.1 (fOf c110).2.2 0 (fracCubeX 12) (fracCubeX 14) = fOf c211 :=
      subcube100_faces.1.symm
    simpa only [cubePathM_def] using hm
  have hhb : lpBSQ3CompStep (fOf c110).1 (fOf c120).1 (fOf c111).1
      (fOf c120).2.1 (fOf c111).2.1 (fOf c110).2.2 0 (fracCubeX 13) (fracCubeX 14) = fOf c121 := by
    simpa only [cubePathN_def] using f121_step.symm
  rwa [← f220_step, htb, hhb, ← f221_step] at hC

private lemma subcube101_faces :
    let f101 := fOf c101; let f201 := fOf c201; let f111 := fOf c111; let f102 := fOf c102
    let f211 := fOf c211; let f202 := fOf c202; let f112 := fOf c112; let f212 := fOf c212
    let α := fracCubeX 12; let β := fracCubeX 13; let γ := fracCubeX 14
    f212 = cubePathM f111.1 f211.1 f112.1 f211.2.1 f112.2.1 f111.2.2 0 α γ ∧
    cubePathM f111.1 f211.1 f112.1 f211.2.1 f112.2.1 f111.2.2 0 α γ =
      cubePathL f102.1 f202.1 f112.1 f202.2.1 f112.2.1 f102.2.2 0 α β ∧
    (f211.1 = (f111.2.1 - f201.2.1) / (f111.1 - f201.1) ∧
      f101.1 = (f111.2.2 - f201.2.2) / (f111.1 - f201.1) ∧
      f211.2.1 = f101.1 * f211.1 - f101.2.2 + (β ^ 3 - α ^ 3) / (f111.1 - f201.1)) ∧
    (f202.1 = (f102.2.1 - f201.2.1) / (f102.1 - f201.1) ∧
      f101.1 = (f102.2.2 - f201.2.2) / (f102.1 - f201.1) ∧
      f202.2.1 = f101.1 * f202.1 - f101.2.2 + (γ ^ 3 - α ^ 3) / (f102.1 - f201.1)) ∧
    (f112.1 = (f102.2.1 - f111.2.1) / (f102.1 - f111.1) ∧
      f101.1 = (f102.2.2 - f111.2.2) / (f102.1 - f111.1) ∧
      f112.2.1 = f101.1 * f112.1 - f101.2.2 + (γ ^ 3 - β ^ 3) / (f102.1 - f111.1)) ∧
    (f212.1 = (f202.2.1 - f211.2.1) / (f202.1 - f211.1) ∧
      f201.1 = (f202.2.2 - f211.2.2) / (f202.1 - f211.1) ∧
      f212.2.1 = f201.1 * f212.1 - f201.2.2 + (γ ^ 3 - β ^ 3) / (f202.1 - f211.1)) ∧
    (f212.1 = (f112.2.1 - f211.2.1) / (f112.1 - f211.1) ∧
      f111.1 = (f112.2.2 - f211.2.2) / (f112.1 - f211.1) ∧
      f212.2.1 = f111.1 * f212.1 - f111.2.2 + (γ ^ 3 - α ^ 3) / (f112.1 - f211.1)) ∧
    (f212.1 = (f112.2.1 - f202.2.1) / (f112.1 - f202.1) ∧
      f102.1 = (f112.2.2 - f202.2.2) / (f112.1 - f202.1) ∧
      f212.2.1 = f102.1 * f212.1 - f102.2.2 + (β ^ 3 - α ^ 3) / (f112.1 - f202.1)) := by
  have hy_nm := subcube100_faces.2.2.2.2.2.2.2.2.1
  have hy_ml := subcube001_faces.2.2.2.2.2.1.2.1
  have hy_nl :
      (fOf c101).1 = ((fOf c102).2.2 - (fOf c201).2.2) / ((fOf c102).1 - (fOf c201).1) := by
    have m1 := (eq_div_iff (sub_ne_zero.mpr (ne_fOf c111_pi.1 c201_pi.1 (by norm_num)))).mp hy_nm
    have m2 := (eq_div_iff (sub_ne_zero.mpr (ne_fOf c102_pi.1 c111_pi.1 (by norm_num)))).mp hy_ml
    rw [eq_div_iff (sub_ne_zero.mpr (ne_fOf c102_pi.1 c201_pi.1 (by norm_num)))]
    linear_combination m1 + m2
  have hC := bsq3Comp_cube_all_faces (fOf c101).1 (fOf c201).1 (fOf c111).1 (fOf c102).1
    (fOf c101).2.1 (fOf c201).2.1 (fOf c111).2.1 (fOf c102).2.1
    (fOf c101).2.2 (fOf c201).2.2 (fOf c111).2.2 (fOf c102).2.2 0 0
    (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
    (ne_fOf c111_pi.1 c201_pi.1 (by norm_num))
    (ne_fOf c102_pi.1 c201_pi.1 (by norm_num))
    (ne_fOf c102_pi.1 c111_pi.1 (by norm_num))
    hy_nm hy_nl hy_ml
    (hS_fOf c201_pi.1 c111_pi.1 c102_pi.1 c201_pi.2.1 c111_pi.2.1 c102_pi.2.1 (by norm_num))
  dsimp only at hC
  have hth : lpBSQ3CompStep (fOf c101).1 (fOf c201).1 (fOf c111).1
      (fOf c201).2.1 (fOf c111).2.1 (fOf c101).2.2 0 (fracCubeX 12) (fracCubeX 13) = fOf c211 := by
    have hl : cubePathL (fOf c101).1 (fOf c201).1 (fOf c111).1
        (fOf c201).2.1 (fOf c111).2.1 (fOf c101).2.2 0 (fracCubeX 12) (fracCubeX 13) =
        fOf c211 := by
      rw [← subcube100_faces.2.1, ← subcube100_faces.1]
    simpa only [cubePathL_def] using hl
  have hhb : lpBSQ3CompStep (fOf c101).1 (fOf c111).1 (fOf c102).1
      (fOf c111).2.1 (fOf c102).2.1 (fOf c101).2.2 0 (fracCubeX 13) (fracCubeX 14) = fOf c112 := by
    simpa only [cubePathN_def] using f112_step.symm
  rwa [hth, ← f202_step, hhb, ← f212_step] at hC

private lemma subcube011_faces :
    let f011 := fOf c011; let f111 := fOf c111; let f021 := fOf c021; let f012 := fOf c012
    let f121 := fOf c121; let f112 := fOf c112; let f022 := fOf c022; let f122 := fOf c122
    let α := fracCubeX 12; let β := fracCubeX 13; let γ := fracCubeX 14
    f122 = cubePathM f021.1 f121.1 f022.1 f121.2.1 f022.2.1 f021.2.2 0 α γ ∧
    cubePathM f021.1 f121.1 f022.1 f121.2.1 f022.2.1 f021.2.2 0 α γ =
      cubePathL f012.1 f112.1 f022.1 f112.2.1 f022.2.1 f012.2.2 0 α β ∧
    (f121.1 = (f021.2.1 - f111.2.1) / (f021.1 - f111.1) ∧
      f011.1 = (f021.2.2 - f111.2.2) / (f021.1 - f111.1) ∧
      f121.2.1 = f011.1 * f121.1 - f011.2.2 + (β ^ 3 - α ^ 3) / (f021.1 - f111.1)) ∧
    (f112.1 = (f012.2.1 - f111.2.1) / (f012.1 - f111.1) ∧
      f011.1 = (f012.2.2 - f111.2.2) / (f012.1 - f111.1) ∧
      f112.2.1 = f011.1 * f112.1 - f011.2.2 + (γ ^ 3 - α ^ 3) / (f012.1 - f111.1)) ∧
    (f022.1 = (f012.2.1 - f021.2.1) / (f012.1 - f021.1) ∧
      f011.1 = (f012.2.2 - f021.2.2) / (f012.1 - f021.1) ∧
      f022.2.1 = f011.1 * f022.1 - f011.2.2 + (γ ^ 3 - β ^ 3) / (f012.1 - f021.1)) ∧
    (f122.1 = (f112.2.1 - f121.2.1) / (f112.1 - f121.1) ∧
      f111.1 = (f112.2.2 - f121.2.2) / (f112.1 - f121.1) ∧
      f122.2.1 = f111.1 * f122.1 - f111.2.2 + (γ ^ 3 - β ^ 3) / (f112.1 - f121.1)) ∧
    (f122.1 = (f022.2.1 - f121.2.1) / (f022.1 - f121.1) ∧
      f021.1 = (f022.2.2 - f121.2.2) / (f022.1 - f121.1) ∧
      f122.2.1 = f021.1 * f122.1 - f021.2.2 + (γ ^ 3 - α ^ 3) / (f022.1 - f121.1)) ∧
    (f122.1 = (f022.2.1 - f112.2.1) / (f022.1 - f112.1) ∧
      f012.1 = (f022.2.2 - f112.2.2) / (f022.1 - f112.1) ∧
      f122.2.1 = f012.1 * f122.1 - f012.2.2 + (β ^ 3 - α ^ 3) / (f022.1 - f112.1)) := by
  have hy_nm := subcube010_faces.2.2.2.2.2.2.2.2.1
  have hy_nl := subcube001_faces.2.2.2.2.2.2.1.2.1
  have hy_ml :
      (fOf c011).1 = ((fOf c012).2.2 - (fOf c021).2.2) / ((fOf c012).1 - (fOf c021).1) :=
    y_eq_of_bot_pair hy_nm hy_nl
      (sub_ne_zero.mpr (ne_fOf c021_pi.1 c111_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c012_pi.1 c111_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c012_pi.1 c021_pi.1 (by norm_num)))
  have hC := bsq3Comp_cube_all_faces (fOf c011).1 (fOf c111).1 (fOf c021).1 (fOf c012).1
    (fOf c011).2.1 (fOf c111).2.1 (fOf c021).2.1 (fOf c012).2.1
    (fOf c011).2.2 (fOf c111).2.2 (fOf c021).2.2 (fOf c012).2.2 0 0
    (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
    (ne_fOf c021_pi.1 c111_pi.1 (by norm_num))
    (ne_fOf c012_pi.1 c111_pi.1 (by norm_num))
    (ne_fOf c012_pi.1 c021_pi.1 (by norm_num))
    hy_nm hy_nl hy_ml
    (hS_fOf c111_pi.1 c021_pi.1 c012_pi.1 c111_pi.2.1 c021_pi.2.1 c012_pi.2.1 (by norm_num))
  dsimp only at hC
  have hth : lpBSQ3CompStep (fOf c011).1 (fOf c111).1 (fOf c021).1
      (fOf c111).2.1 (fOf c021).2.1 (fOf c011).2.2 0 (fracCubeX 12) (fracCubeX 13) = fOf c121 := by
    have hl : cubePathL (fOf c011).1 (fOf c111).1 (fOf c021).1
        (fOf c111).2.1 (fOf c021).2.1 (fOf c011).2.2 0 (fracCubeX 12) (fracCubeX 13) =
        fOf c121 := by
      rw [← subcube010_faces.2.1, ← subcube010_faces.1]
    simpa only [cubePathL_def] using hl
  have htb : lpBSQ3CompStep (fOf c011).1 (fOf c111).1 (fOf c012).1
      (fOf c111).2.1 (fOf c012).2.1 (fOf c011).2.2 0 (fracCubeX 12) (fracCubeX 14) = fOf c112 := by
    have hm : cubePathM (fOf c011).1 (fOf c111).1 (fOf c012).1
        (fOf c111).2.1 (fOf c012).2.1 (fOf c011).2.2 0 (fracCubeX 12) (fracCubeX 14) = fOf c112 :=
      subcube001_faces.1.symm
    simpa only [cubePathM_def] using hm
  rwa [hth, htb, ← f022_step, ← f122_step] at hC

private lemma subcube111_faces :
    let f111 := fOf c111; let f211 := fOf c211; let f121 := fOf c121; let f112 := fOf c112
    let f221 := fOf c221; let f212 := fOf c212; let f122 := fOf c122; let f222 := fOf c222
    let α := fracCubeX 12; let β := fracCubeX 13; let γ := fracCubeX 14
    f222 = cubePathM f121.1 f221.1 f122.1 f221.2.1 f122.2.1 f121.2.2 0 α γ ∧
    cubePathM f121.1 f221.1 f122.1 f221.2.1 f122.2.1 f121.2.2 0 α γ =
      cubePathL f112.1 f212.1 f122.1 f212.2.1 f122.2.1 f112.2.2 0 α β ∧
    (f221.1 = (f121.2.1 - f211.2.1) / (f121.1 - f211.1) ∧
      f111.1 = (f121.2.2 - f211.2.2) / (f121.1 - f211.1) ∧
      f221.2.1 = f111.1 * f221.1 - f111.2.2 + (β ^ 3 - α ^ 3) / (f121.1 - f211.1)) ∧
    (f212.1 = (f112.2.1 - f211.2.1) / (f112.1 - f211.1) ∧
      f111.1 = (f112.2.2 - f211.2.2) / (f112.1 - f211.1) ∧
      f212.2.1 = f111.1 * f212.1 - f111.2.2 + (γ ^ 3 - α ^ 3) / (f112.1 - f211.1)) ∧
    (f122.1 = (f112.2.1 - f121.2.1) / (f112.1 - f121.1) ∧
      f111.1 = (f112.2.2 - f121.2.2) / (f112.1 - f121.1) ∧
      f122.2.1 = f111.1 * f122.1 - f111.2.2 + (γ ^ 3 - β ^ 3) / (f112.1 - f121.1)) ∧
    (f222.1 = (f212.2.1 - f221.2.1) / (f212.1 - f221.1) ∧
      f211.1 = (f212.2.2 - f221.2.2) / (f212.1 - f221.1) ∧
      f222.2.1 = f211.1 * f222.1 - f211.2.2 + (γ ^ 3 - β ^ 3) / (f212.1 - f221.1)) ∧
    (f222.1 = (f122.2.1 - f221.2.1) / (f122.1 - f221.1) ∧
      f121.1 = (f122.2.2 - f221.2.2) / (f122.1 - f221.1) ∧
      f222.2.1 = f121.1 * f222.1 - f121.2.2 + (γ ^ 3 - α ^ 3) / (f122.1 - f221.1)) ∧
    (f222.1 = (f122.2.1 - f212.2.1) / (f122.1 - f212.1) ∧
      f112.1 = (f122.2.2 - f212.2.2) / (f122.1 - f212.1) ∧
      f222.2.1 = f112.1 * f222.1 - f112.2.2 + (β ^ 3 - α ^ 3) / (f122.1 - f212.1)) := by
  have hy_nm := subcube110_faces.2.2.2.2.2.2.2.2.1
  have hy_nl := subcube101_faces.2.2.2.2.2.2.1.2.1
  have hy_ml := subcube011_faces.2.2.2.2.2.1.2.1
  have hC := bsq3Comp_cube_all_faces (fOf c111).1 (fOf c211).1 (fOf c121).1 (fOf c112).1
    (fOf c111).2.1 (fOf c211).2.1 (fOf c121).2.1 (fOf c112).2.1
    (fOf c111).2.2 (fOf c211).2.2 (fOf c121).2.2 (fOf c112).2.2 0 0
    (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
    (ne_fOf c121_pi.1 c211_pi.1 (by norm_num))
    (ne_fOf c112_pi.1 c211_pi.1 (by norm_num))
    (ne_fOf c112_pi.1 c121_pi.1 (by norm_num))
    hy_nm hy_nl hy_ml
    (hS_fOf c211_pi.1 c121_pi.1 c112_pi.1 c211_pi.2.1 c121_pi.2.1 c112_pi.2.1 (by norm_num))
  dsimp only at hC
  have hth : lpBSQ3CompStep (fOf c111).1 (fOf c211).1 (fOf c121).1
      (fOf c211).2.1 (fOf c121).2.1 (fOf c111).2.2 0 (fracCubeX 12) (fracCubeX 13) = fOf c221 := by
    have hl : cubePathL (fOf c111).1 (fOf c211).1 (fOf c121).1
        (fOf c211).2.1 (fOf c121).2.1 (fOf c111).2.2 0 (fracCubeX 12) (fracCubeX 13) =
        fOf c221 := by
      rw [← subcube110_faces.2.1, ← subcube110_faces.1]
    simpa only [cubePathL_def] using hl
  have htb : lpBSQ3CompStep (fOf c111).1 (fOf c211).1 (fOf c112).1
      (fOf c211).2.1 (fOf c112).2.1 (fOf c111).2.2 0 (fracCubeX 12) (fracCubeX 14) = fOf c212 := by
    have hm : cubePathM (fOf c111).1 (fOf c211).1 (fOf c112).1
        (fOf c211).2.1 (fOf c112).2.1 (fOf c111).2.2 0 (fracCubeX 12) (fracCubeX 14) = fOf c212 :=
      subcube101_faces.1.symm
    simpa only [cubePathM_def] using hm
  have hhb : lpBSQ3CompStep (fOf c111).1 (fOf c121).1 (fOf c112).1
      (fOf c121).2.1 (fOf c112).2.1 (fOf c111).2.2 0 (fracCubeX 13) (fracCubeX 14) = fOf c122 := by
    simpa only [cubePathN_def] using f122_step.symm
  rwa [hth, htb, hhb, ← f222_step] at hC

private lemma subcube000_mode3 :
    ((fOf c011).1, (fOf c111).1) = solveCubeMode3 (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
      (fOf c000).1 (fOf c100).1 (fOf c010).1 (fOf c001).1 (fOf c110).1 (fOf c101).1 :=
  (cube_modes_of_faces
    subcube000_faces.2.2.1.2.2 subcube000_faces.2.2.2.1.2.2 subcube000_faces.2.2.2.2.1.2.2
    subcube000_faces.2.2.2.2.2.1.1 subcube000_faces.2.2.2.2.2.2.1.1
    subcube000_faces.2.2.2.2.2.2.2.1
    (sub_ne_zero.mpr (ne_fOf c101_pi.1 c110_pi.1 (by norm_num)))
    (sub_ne_zero.mpr (ne_fOf c011_pi.1 c110_pi.1 (by norm_num)))
    (sub_ne_zero.mpr (ne_fOf c011_pi.1 c101_pi.1 (by norm_num)))
    (fab_ne_frac c100_pi.1 c010_pi.1 c001_pi.1 (i1 := 12) (i2 := 13) (i3 := 14)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))
    (fab_ne_frac c010_pi.1 c001_pi.1 c100_pi.1 (i1 := 13) (i2 := 14) (i3 := 12)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))
    (fab_ne_frac c001_pi.1 c100_pi.1 c010_pi.1 (i1 := 14) (i2 := 12) (i3 := 13)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))).2.2

private lemma subcube100_mode2 :
    ((fOf c201).1, (fOf c211).1) = solveCubeMode2 (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
      (fOf c100).1 (fOf c200).1 (fOf c110).1 (fOf c101).1 (fOf c111).1 (fOf c210).1 :=
  (cube_modes_of_faces
    subcube100_faces.2.2.1.2.2 subcube100_faces.2.2.2.1.2.2 subcube100_faces.2.2.2.2.1.2.2
    subcube100_faces.2.2.2.2.2.1.1 subcube100_faces.2.2.2.2.2.2.1.1
    subcube100_faces.2.2.2.2.2.2.2.1
    (sub_ne_zero.mpr (ne_fOf c201_pi.1 c210_pi.1 (by norm_num)))
    (sub_ne_zero.mpr (ne_fOf c111_pi.1 c210_pi.1 (by norm_num)))
    (sub_ne_zero.mpr (ne_fOf c111_pi.1 c201_pi.1 (by norm_num)))
    (fab_ne_frac c200_pi.1 c110_pi.1 c101_pi.1 (i1 := 12) (i2 := 13) (i3 := 14)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))
    (fab_ne_frac c110_pi.1 c101_pi.1 c200_pi.1 (i1 := 13) (i2 := 14) (i3 := 12)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))
    (fab_ne_frac c101_pi.1 c200_pi.1 c110_pi.1 (i1 := 14) (i2 := 12) (i3 := 13)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))).2.1

private lemma subcube010_mode3 :
    ((fOf c021).1, (fOf c121).1) = solveCubeMode3 (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
      (fOf c010).1 (fOf c110).1 (fOf c020).1 (fOf c011).1 (fOf c120).1 (fOf c111).1 :=
  (cube_modes_of_faces
    subcube010_faces.2.2.1.2.2 subcube010_faces.2.2.2.1.2.2 subcube010_faces.2.2.2.2.1.2.2
    subcube010_faces.2.2.2.2.2.1.1 subcube010_faces.2.2.2.2.2.2.1.1
    subcube010_faces.2.2.2.2.2.2.2.1
    (sub_ne_zero.mpr (ne_fOf c111_pi.1 c120_pi.1 (by norm_num)))
    (sub_ne_zero.mpr (ne_fOf c021_pi.1 c120_pi.1 (by norm_num)))
    (sub_ne_zero.mpr (ne_fOf c021_pi.1 c111_pi.1 (by norm_num)))
    (fab_ne_frac c110_pi.1 c020_pi.1 c011_pi.1 (i1 := 12) (i2 := 13) (i3 := 14)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))
    (fab_ne_frac c020_pi.1 c011_pi.1 c110_pi.1 (i1 := 13) (i2 := 14) (i3 := 12)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))
    (fab_ne_frac c011_pi.1 c110_pi.1 c020_pi.1 (i1 := 14) (i2 := 12) (i3 := 13)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))).2.2

private lemma subcube001_mode3 :
    ((fOf c012).1, (fOf c112).1) = solveCubeMode3 (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
      (fOf c001).1 (fOf c101).1 (fOf c011).1 (fOf c002).1 (fOf c111).1 (fOf c102).1 :=
  (cube_modes_of_faces
    subcube001_faces.2.2.1.2.2 subcube001_faces.2.2.2.1.2.2 subcube001_faces.2.2.2.2.1.2.2
    subcube001_faces.2.2.2.2.2.1.1 subcube001_faces.2.2.2.2.2.2.1.1
    subcube001_faces.2.2.2.2.2.2.2.1
    (sub_ne_zero.mpr (ne_fOf c102_pi.1 c111_pi.1 (by norm_num)))
    (sub_ne_zero.mpr (ne_fOf c012_pi.1 c111_pi.1 (by norm_num)))
    (sub_ne_zero.mpr (ne_fOf c012_pi.1 c102_pi.1 (by norm_num)))
    (fab_ne_frac c101_pi.1 c011_pi.1 c002_pi.1 (i1 := 12) (i2 := 13) (i3 := 14)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))
    (fab_ne_frac c011_pi.1 c002_pi.1 c101_pi.1 (i1 := 13) (i2 := 14) (i3 := 12)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))
    (fab_ne_frac c002_pi.1 c101_pi.1 c011_pi.1 (i1 := 14) (i2 := 12) (i3 := 13)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))).2.2

private lemma subcube110_mode1 :
    ((fOf c220).1, (fOf c221).1) = solveCubeMode1 (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
      (fOf c110).1 (fOf c210).1 (fOf c120).1 (fOf c111).1 (fOf c211).1 (fOf c121).1 :=
  (cube_modes_of_faces
    subcube110_faces.2.2.1.2.2 subcube110_faces.2.2.2.1.2.2 subcube110_faces.2.2.2.2.1.2.2
    subcube110_faces.2.2.2.2.2.1.1 subcube110_faces.2.2.2.2.2.2.1.1
    subcube110_faces.2.2.2.2.2.2.2.1
    (sub_ne_zero.mpr (ne_fOf c211_pi.1 c220_pi.1 (by norm_num)))
    (sub_ne_zero.mpr (ne_fOf c121_pi.1 c220_pi.1 (by norm_num)))
    (sub_ne_zero.mpr (ne_fOf c121_pi.1 c211_pi.1 (by norm_num)))
    (fab_ne_frac c210_pi.1 c120_pi.1 c111_pi.1 (i1 := 12) (i2 := 13) (i3 := 14)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))
    (fab_ne_frac c120_pi.1 c111_pi.1 c210_pi.1 (i1 := 13) (i2 := 14) (i3 := 12)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))
    (fab_ne_frac c111_pi.1 c210_pi.1 c120_pi.1 (i1 := 14) (i2 := 12) (i3 := 13)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))).1

private lemma subcube101_mode2 :
    ((fOf c202).1, (fOf c212).1) = solveCubeMode2 (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
      (fOf c101).1 (fOf c201).1 (fOf c111).1 (fOf c102).1 (fOf c112).1 (fOf c211).1 :=
  (cube_modes_of_faces
    subcube101_faces.2.2.1.2.2 subcube101_faces.2.2.2.1.2.2 subcube101_faces.2.2.2.2.1.2.2
    subcube101_faces.2.2.2.2.2.1.1 subcube101_faces.2.2.2.2.2.2.1.1
    subcube101_faces.2.2.2.2.2.2.2.1
    (sub_ne_zero.mpr (ne_fOf c202_pi.1 c211_pi.1 (by norm_num)))
    (sub_ne_zero.mpr (ne_fOf c112_pi.1 c211_pi.1 (by norm_num)))
    (sub_ne_zero.mpr (ne_fOf c112_pi.1 c202_pi.1 (by norm_num)))
    (fab_ne_frac c201_pi.1 c111_pi.1 c102_pi.1 (i1 := 12) (i2 := 13) (i3 := 14)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))
    (fab_ne_frac c111_pi.1 c102_pi.1 c201_pi.1 (i1 := 13) (i2 := 14) (i3 := 12)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))
    (fab_ne_frac c102_pi.1 c201_pi.1 c111_pi.1 (i1 := 14) (i2 := 12) (i3 := 13)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))).2.1

private lemma subcube011_mode3 :
    ((fOf c022).1, (fOf c122).1) = solveCubeMode3 (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
      (fOf c011).1 (fOf c111).1 (fOf c021).1 (fOf c012).1 (fOf c121).1 (fOf c112).1 :=
  (cube_modes_of_faces
    subcube011_faces.2.2.1.2.2 subcube011_faces.2.2.2.1.2.2 subcube011_faces.2.2.2.2.1.2.2
    subcube011_faces.2.2.2.2.2.1.1 subcube011_faces.2.2.2.2.2.2.1.1
    subcube011_faces.2.2.2.2.2.2.2.1
    (sub_ne_zero.mpr (ne_fOf c112_pi.1 c121_pi.1 (by norm_num)))
    (sub_ne_zero.mpr (ne_fOf c022_pi.1 c121_pi.1 (by norm_num)))
    (sub_ne_zero.mpr (ne_fOf c022_pi.1 c112_pi.1 (by norm_num)))
    (fab_ne_frac c111_pi.1 c021_pi.1 c012_pi.1 (i1 := 12) (i2 := 13) (i3 := 14)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))
    (fab_ne_frac c021_pi.1 c012_pi.1 c111_pi.1 (i1 := 13) (i2 := 14) (i3 := 12)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))
    (fab_ne_frac c012_pi.1 c111_pi.1 c021_pi.1 (i1 := 14) (i2 := 12) (i3 := 13)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))).2.2

private lemma subcube111_modes :
    (((fOf c221).1, (fOf c222).1) = solveCubeMode1 (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
      (fOf c111).1 (fOf c211).1 (fOf c121).1 (fOf c112).1 (fOf c212).1 (fOf c122).1) ∧
    (((fOf c212).1, (fOf c222).1) = solveCubeMode2 (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
      (fOf c111).1 (fOf c211).1 (fOf c121).1 (fOf c112).1 (fOf c122).1 (fOf c221).1) ∧
    (((fOf c122).1, (fOf c222).1) = solveCubeMode3 (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
      (fOf c111).1 (fOf c211).1 (fOf c121).1 (fOf c112).1 (fOf c221).1 (fOf c212).1) :=
  cube_modes_of_faces
    subcube111_faces.2.2.1.2.2 subcube111_faces.2.2.2.1.2.2 subcube111_faces.2.2.2.2.1.2.2
    subcube111_faces.2.2.2.2.2.1.1 subcube111_faces.2.2.2.2.2.2.1.1
    subcube111_faces.2.2.2.2.2.2.2.1
    (sub_ne_zero.mpr (ne_fOf c212_pi.1 c221_pi.1 (by norm_num)))
    (sub_ne_zero.mpr (ne_fOf c122_pi.1 c221_pi.1 (by norm_num)))
    (sub_ne_zero.mpr (ne_fOf c122_pi.1 c212_pi.1 (by norm_num)))
    (fab_ne_frac c211_pi.1 c121_pi.1 c112_pi.1 (i1 := 12) (i2 := 13) (i3 := 14)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))
    (fab_ne_frac c121_pi.1 c112_pi.1 c211_pi.1 (i1 := 13) (i2 := 14) (i3 := 12)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))
    (fab_ne_frac c112_pi.1 c211_pi.1 c121_pi.1 (i1 := 14) (i2 := 12) (i3 := 13)
      (by norm_num) (by norm_num) (by simp [cubeVals0]; norm_num))

/-- Universal `FracPoly 15` proof of all `6` Step-3 planar checks and `5` Step-4 mode/planar checks
for any `3 × 3 × 3` grid obeying the Steps 0–4 evolutionary equations. -/
theorem fracCube27_identities (w : Fin 3 → Fin 3 → Fin 3 → FracPoly 15)
    (hw000 : w 0 0 0 = fracCubeX 0) (hw100 : w 1 0 0 = fracCubeX 1)
    (hw200 : w 2 0 0 = fracCubeX 2) (hw010 : w 0 1 0 = fracCubeX 3)
    (hw110 : w 1 1 0 = fracCubeX 4) (hw210 : w 2 1 0 = fracCubeX 5)
    (hw020 : w 0 2 0 = fracCubeX 6) (hw120 : w 1 2 0 = fracCubeX 7)
    (hw001 : w 0 0 1 = fracCubeX 8) (hw101 : w 1 0 1 = fracCubeX 9)
    (hw002 : w 0 0 2 = fracCubeX 10) (hw102 : w 1 0 2 = fracCubeX 11)
    (h011 : (w 0 1 1, w 1 1 1) = solveCubeMode3 (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
      (w 0 0 0) (w 1 0 0) (w 0 1 0) (w 0 0 1) (w 1 1 0) (w 1 0 1))
    (h201 : (w 2 0 1, w 2 1 1) = solveCubeMode2 (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
      (w 1 0 0) (w 2 0 0) (w 1 1 0) (w 1 0 1) (w 1 1 1) (w 2 1 0))
    (h021 : (w 0 2 1, w 1 2 1) = solveCubeMode3 (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
      (w 0 1 0) (w 1 1 0) (w 0 2 0) (w 0 1 1) (w 1 2 0) (w 1 1 1))
    (h012 : (w 0 1 2, w 1 1 2) = solveCubeMode3 (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
      (w 0 0 1) (w 1 0 1) (w 0 1 1) (w 0 0 2) (w 1 1 1) (w 1 0 2))
    (h220 : (w 2 2 0, w 2 2 1) = solveCubeMode1 (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
      (w 1 1 0) (w 2 1 0) (w 1 2 0) (w 1 1 1) (w 2 1 1) (w 1 2 1))
    (h202 : (w 2 0 2, w 2 1 2) = solveCubeMode2 (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
      (w 1 0 1) (w 2 0 1) (w 1 1 1) (w 1 0 2) (w 1 1 2) (w 2 1 1))
    (h022 : (w 0 2 2, w 1 2 2) = solveCubeMode3 (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
      (w 0 1 1) (w 1 1 1) (w 0 2 1) (w 0 1 2) (w 1 2 1) (w 1 1 2))
    (h222 : w 2 2 2 = (solveCubeMode1 (fracCubeX 12) (fracCubeX 13) (fracCubeX 14)
      (w 1 1 1) (w 2 1 1) (w 1 2 1) (w 1 1 2) (w 2 1 2) (w 1 2 2)).2) :
    let α := fracCubeX 12; let β := fracCubeX 13; let γ := fracCubeX 14
    (w 2 2 0 = solvePlanarQ α β (w 0 0 0) (w 1 0 0) (w 2 0 0) (w 0 1 0) (w 1 1 0) (w 2 1 0)
        (w 0 2 0) (w 1 2 0) ∧
     w 2 2 1 = solvePlanarQ α β (w 0 0 1) (w 1 0 1) (w 2 0 1) (w 0 1 1) (w 1 1 1) (w 2 1 1)
        (w 0 2 1) (w 1 2 1) ∧
     w 2 0 2 = solvePlanarQ γ α (w 0 0 0) (w 0 0 1) (w 0 0 2) (w 1 0 0) (w 1 0 1) (w 1 0 2)
        (w 2 0 0) (w 2 0 1) ∧
     w 2 1 2 = solvePlanarQ γ α (w 0 1 0) (w 0 1 1) (w 0 1 2) (w 1 1 0) (w 1 1 1) (w 1 1 2)
        (w 2 1 0) (w 2 1 1) ∧
     w 0 2 2 = solvePlanarQ β γ (w 0 0 0) (w 0 1 0) (w 0 2 0) (w 0 0 1) (w 0 1 1) (w 0 2 1)
        (w 0 0 2) (w 0 1 2) ∧
     w 1 2 2 = solvePlanarQ β γ (w 1 0 0) (w 1 1 0) (w 1 2 0) (w 1 0 1) (w 1 1 1) (w 1 2 1)
        (w 1 0 2) (w 1 1 2)) ∧
    (w 2 2 2 = (solveCubeMode2 α β γ (w 1 1 1) (w 2 1 1) (w 1 2 1) (w 1 1 2)
        (w 1 2 2) (w 2 2 1)).2 ∧
     w 2 2 2 = (solveCubeMode3 α β γ (w 1 1 1) (w 2 1 1) (w 1 2 1) (w 1 1 2)
        (w 2 2 1) (w 2 1 2)).2 ∧
     w 2 2 2 = solvePlanarQ α β (w 0 0 2) (w 1 0 2) (w 2 0 2) (w 0 1 2) (w 1 1 2) (w 2 1 2)
        (w 0 2 2) (w 1 2 2) ∧
     w 2 2 2 = solvePlanarQ β γ (w 2 0 0) (w 2 1 0) (w 2 2 0) (w 2 0 1) (w 2 1 1) (w 2 2 1)
        (w 2 0 2) (w 2 1 2) ∧
     w 2 2 2 = solvePlanarQ γ α (w 0 2 0) (w 0 2 1) (w 0 2 2) (w 1 2 0) (w 1 2 1) (w 1 2 2)
        (w 2 2 0) (w 2 2 1)) := by
  intro α β γ
  have pw000 : w 0 0 0 = (fOf c000).1 := by simp [hw000, fOf, c000, mkCubeL_iota]
  have pw100 : w 1 0 0 = (fOf c100).1 := by simp [hw100, fOf, c100, mkCubeL_iota]
  have pw200 : w 2 0 0 = (fOf c200).1 := by simp [hw200, fOf, c200, mkCubeL_iota]
  have pw010 : w 0 1 0 = (fOf c010).1 := by simp [hw010, fOf, c010, mkCubeL_iota]
  have pw110 : w 1 1 0 = (fOf c110).1 := hw110.trans f110_w.symm
  have pw210 : w 2 1 0 = (fOf c210).1 := hw210.trans f210_w.symm
  have pw020 : w 0 2 0 = (fOf c020).1 := by simp [hw020, fOf, c020, mkCubeL_iota]
  have pw120 : w 1 2 0 = (fOf c120).1 := hw120.trans f120_w.symm
  have pw001 : w 0 0 1 = (fOf c001).1 := by simp [hw001, fOf, c001, mkCubeL_iota]
  have pw101 : w 1 0 1 = (fOf c101).1 := hw101.trans f101_w.symm
  have pw002 : w 0 0 2 = (fOf c002).1 := by simp [hw002, fOf, c002, mkCubeL_iota]
  have pw102 : w 1 0 2 = (fOf c102).1 := hw102.trans f102_w.symm
  have pw011 : w 0 1 1 = (fOf c011).1 := by
    rw [pw000, pw100, pw010, pw001, pw110, pw101, ← subcube000_mode3] at h011
    exact congrArg Prod.fst h011
  have pw111 : w 1 1 1 = (fOf c111).1 := by
    rw [pw000, pw100, pw010, pw001, pw110, pw101, ← subcube000_mode3] at h011
    exact congrArg Prod.snd h011
  have pw201 : w 2 0 1 = (fOf c201).1 := by
    rw [pw100, pw200, pw110, pw101, pw111, pw210, ← subcube100_mode2] at h201
    exact congrArg Prod.fst h201
  have pw211 : w 2 1 1 = (fOf c211).1 := by
    rw [pw100, pw200, pw110, pw101, pw111, pw210, ← subcube100_mode2] at h201
    exact congrArg Prod.snd h201
  have pw021 : w 0 2 1 = (fOf c021).1 := by
    rw [pw010, pw110, pw020, pw011, pw120, pw111, ← subcube010_mode3] at h021
    exact congrArg Prod.fst h021
  have pw121 : w 1 2 1 = (fOf c121).1 := by
    rw [pw010, pw110, pw020, pw011, pw120, pw111, ← subcube010_mode3] at h021
    exact congrArg Prod.snd h021
  have pw012 : w 0 1 2 = (fOf c012).1 := by
    rw [pw001, pw101, pw011, pw002, pw111, pw102, ← subcube001_mode3] at h012
    exact congrArg Prod.fst h012
  have pw112 : w 1 1 2 = (fOf c112).1 := by
    rw [pw001, pw101, pw011, pw002, pw111, pw102, ← subcube001_mode3] at h012
    exact congrArg Prod.snd h012
  have pw220 : w 2 2 0 = (fOf c220).1 := by
    rw [pw110, pw210, pw120, pw111, pw211, pw121, ← subcube110_mode1] at h220
    exact congrArg Prod.fst h220
  have pw221 : w 2 2 1 = (fOf c221).1 := by
    rw [pw110, pw210, pw120, pw111, pw211, pw121, ← subcube110_mode1] at h220
    exact congrArg Prod.snd h220
  have pw202 : w 2 0 2 = (fOf c202).1 := by
    rw [pw101, pw201, pw111, pw102, pw112, pw211, ← subcube101_mode2] at h202
    exact congrArg Prod.fst h202
  have pw212 : w 2 1 2 = (fOf c212).1 := by
    rw [pw101, pw201, pw111, pw102, pw112, pw211, ← subcube101_mode2] at h202
    exact congrArg Prod.snd h202
  have pw022 : w 0 2 2 = (fOf c022).1 := by
    rw [pw011, pw111, pw021, pw012, pw121, pw112, ← subcube011_mode3] at h022
    exact congrArg Prod.fst h022
  have pw122 : w 1 2 2 = (fOf c122).1 := by
    rw [pw011, pw111, pw021, pw012, pw121, pw112, ← subcube011_mode3] at h022
    exact congrArg Prod.snd h022
  have pw222 : w 2 2 2 = (fOf c222).1 := by
    rw [pw111, pw211, pw121, pw112, pw212, pw122, ← subcube111_modes.1] at h222
    exact h222
  rw [pw000, pw100, pw200, pw010, pw110, pw210, pw020, pw120, pw220,
    pw001, pw101, pw201, pw011, pw111, pw211, pw021, pw121, pw221,
    pw002, pw102, pw202, pw012, pw112, pw212, pw022, pw122, pw222]
  have hC000 := subcube000_faces; have hC100 := subcube100_faces
  have hC010 := subcube010_faces; have hC001 := subcube001_faces
  have hC110 := subcube110_faces; have hC101 := subcube101_faces
  have hC011 := subcube011_faces; have hC111 := subcube111_faces
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact lpBSQ9Pt_eq_solvePlanarQ_of_val
      hC000.2.2.1.2.1 hC100.2.2.1.2.2 hC010.2.2.1.2.2 hC110.2.2.1.1
      (sub_ne_zero.mpr (ne_fOf c010_pi.1 c100_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c110_pi.1 c200_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c020_pi.1 c110_pi.1 (by norm_num)))
  · exact lpBSQ9Pt_eq_solvePlanarQ_of_val
      hC001.2.2.1.2.1 hC101.2.2.1.2.2 hC011.2.2.1.2.2 hC111.2.2.1.1
      (sub_ne_zero.mpr (ne_fOf c011_pi.1 c101_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c111_pi.1 c201_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c021_pi.1 c111_pi.1 (by norm_num)))
  · have hx01 : (fOf c201).2.1 = (fOf c100).1 * (fOf c201).1 - (fOf c100).2.2 +
        (α ^ 3 - γ ^ 3) / ((fOf c200).1 - (fOf c101).1) := by
      rw [hC100.2.2.2.1.2.2, ← neg_sub (α ^ 3) (γ ^ 3), ← neg_sub (fOf c200).1 (fOf c101).1,
        neg_div_neg_eq]
    have hx10 : (fOf c102).2.1 = (fOf c001).1 * (fOf c102).1 - (fOf c001).2.2 +
        (α ^ 3 - γ ^ 3) / ((fOf c101).1 - (fOf c002).1) := by
      rw [hC001.2.2.2.1.2.2, ← neg_sub (α ^ 3) (γ ^ 3), ← neg_sub (fOf c101).1 (fOf c002).1,
        neg_div_neg_eq]
    have hw22 : (fOf c202).1 =
        ((fOf c201).2.1 - (fOf c102).2.1) / ((fOf c201).1 - (fOf c102).1) := by
      rw [hC101.2.2.2.1.1, ← neg_sub (fOf c201).2.1 (fOf c102).2.1,
        ← neg_sub (fOf c201).1 (fOf c102).1, neg_div_neg_eq]
    exact lpBSQ9Pt_eq_solvePlanarQ_of_val
      (by rw [hC000.2.2.2.1.2.1, ← neg_sub (fOf c100).2.2 (fOf c001).2.2,
        ← neg_sub (fOf c100).1 (fOf c001).1, neg_div_neg_eq])
      hx10 hx01 hw22
      (sub_ne_zero.mpr (ne_fOf c100_pi.1 c001_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c101_pi.1 c002_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c200_pi.1 c101_pi.1 (by norm_num)))
  · have hx01 : (fOf c211).2.1 = (fOf c110).1 * (fOf c211).1 - (fOf c110).2.2 +
        (α ^ 3 - γ ^ 3) / ((fOf c210).1 - (fOf c111).1) := by
      rw [hC110.2.2.2.1.2.2, ← neg_sub (α ^ 3) (γ ^ 3), ← neg_sub (fOf c210).1 (fOf c111).1,
        neg_div_neg_eq]
    have hx10 : (fOf c112).2.1 = (fOf c011).1 * (fOf c112).1 - (fOf c011).2.2 +
        (α ^ 3 - γ ^ 3) / ((fOf c111).1 - (fOf c012).1) := by
      rw [hC011.2.2.2.1.2.2, ← neg_sub (α ^ 3) (γ ^ 3), ← neg_sub (fOf c111).1 (fOf c012).1,
        neg_div_neg_eq]
    have hw22 : (fOf c212).1 =
        ((fOf c211).2.1 - (fOf c112).2.1) / ((fOf c211).1 - (fOf c112).1) := by
      rw [hC111.2.2.2.1.1, ← neg_sub (fOf c211).2.1 (fOf c112).2.1,
        ← neg_sub (fOf c211).1 (fOf c112).1, neg_div_neg_eq]
    exact lpBSQ9Pt_eq_solvePlanarQ_of_val
      (by rw [hC010.2.2.2.1.2.1, ← neg_sub (fOf c110).2.2 (fOf c011).2.2,
        ← neg_sub (fOf c110).1 (fOf c011).1, neg_div_neg_eq])
      hx10 hx01 hw22
      (sub_ne_zero.mpr (ne_fOf c110_pi.1 c011_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c111_pi.1 c012_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c210_pi.1 c111_pi.1 (by norm_num)))
  · exact lpBSQ9Pt_eq_solvePlanarQ_of_val
      hC000.2.2.2.2.1.2.1 hC010.2.2.2.2.1.2.2 hC001.2.2.2.2.1.2.2 hC011.2.2.2.2.1.1
      (sub_ne_zero.mpr (ne_fOf c001_pi.1 c010_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c011_pi.1 c020_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c002_pi.1 c011_pi.1 (by norm_num)))
  · exact lpBSQ9Pt_eq_solvePlanarQ_of_val
      hC100.2.2.2.2.1.2.1 hC110.2.2.2.2.1.2.2 hC101.2.2.2.2.1.2.2 hC111.2.2.2.2.1.1
      (sub_ne_zero.mpr (ne_fOf c101_pi.1 c110_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c111_pi.1 c120_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c102_pi.1 c111_pi.1 (by norm_num)))
  · rw [← subcube111_modes.2.1]
  · rw [← subcube111_modes.2.2]
  · exact lpBSQ9Pt_eq_solvePlanarQ_of_val
      hC001.2.2.2.2.2.2.2.2.1 hC101.2.2.2.2.2.2.2.2.2 hC011.2.2.2.2.2.2.2.2.2 hC111.2.2.2.2.2.2.2.1
      (sub_ne_zero.mpr (ne_fOf c012_pi.1 c102_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c112_pi.1 c202_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c022_pi.1 c112_pi.1 (by norm_num)))
  · exact lpBSQ9Pt_eq_solvePlanarQ_of_val
      hC100.2.2.2.2.2.1.2.1 hC110.2.2.2.2.2.1.2.2 hC101.2.2.2.2.2.1.2.2 hC111.2.2.2.2.2.1.1
      (sub_ne_zero.mpr (ne_fOf c201_pi.1 c210_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c211_pi.1 c220_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c202_pi.1 c211_pi.1 (by norm_num)))
  · have hx01 : (fOf c221).2.1 = (fOf c120).1 * (fOf c221).1 - (fOf c120).2.2 +
        (α ^ 3 - γ ^ 3) / ((fOf c220).1 - (fOf c121).1) := by
      rw [hC110.2.2.2.2.2.2.1.2.2, ← neg_sub (α ^ 3) (γ ^ 3), ← neg_sub (fOf c220).1 (fOf c121).1,
        neg_div_neg_eq]
    have hx10 : (fOf c122).2.1 = (fOf c021).1 * (fOf c122).1 - (fOf c021).2.2 +
        (α ^ 3 - γ ^ 3) / ((fOf c121).1 - (fOf c022).1) := by
      rw [hC011.2.2.2.2.2.2.1.2.2, ← neg_sub (α ^ 3) (γ ^ 3), ← neg_sub (fOf c121).1 (fOf c022).1,
        neg_div_neg_eq]
    have hw22 : (fOf c222).1 =
        ((fOf c221).2.1 - (fOf c122).2.1) / ((fOf c221).1 - (fOf c122).1) := by
      rw [hC111.2.2.2.2.2.2.1.1, ← neg_sub (fOf c221).2.1 (fOf c122).2.1,
        ← neg_sub (fOf c221).1 (fOf c122).1, neg_div_neg_eq]
    exact lpBSQ9Pt_eq_solvePlanarQ_of_val
      (by rw [hC010.2.2.2.2.2.2.1.2.1, ← neg_sub (fOf c120).2.2 (fOf c021).2.2,
        ← neg_sub (fOf c120).1 (fOf c021).1, neg_div_neg_eq])
      hx10 hx01 hw22
      (sub_ne_zero.mpr (ne_fOf c120_pi.1 c021_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c121_pi.1 c022_pi.1 (by norm_num)))
      (sub_ne_zero.mpr (ne_fOf c220_pi.1 c121_pi.1 (by norm_num)))

end FracProof

end Papers.arxiv_2601_05565
