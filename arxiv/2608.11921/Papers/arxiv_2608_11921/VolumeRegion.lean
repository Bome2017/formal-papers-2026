module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan-Hui Yang and Lilu Zhao, "Products of
   Two Integers Avoiding Perfect Powers", arXiv:2608.11921 (2026-08-12 source),
   https://arxiv.org/abs/2608.11921. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.LinearCoarea
public import Papers.arxiv_2608_11921.Defs

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Volume Asymptotics of the Two-Height Region

Formalization of Section 4 (`\label{lem:volume}`, `\eqref{eq:logintegral}`–`\eqref{eq:volumeasymp}`)
of Quan-Hui Yang and Lilu Zhao, *Products of Two Integers Avoiding Perfect Powers*
(`arXiv:2608.11921`).

## Main declarations
- **Two-height linear map & Jacobian**: `twoHeightLin`, `twoHeightLin_def`,
  `twoHeightLin_apply_zero`, `twoHeightLin_apply_one`, `twoHeightLin_add_coords`,
  `surjective_twoHeightLin`, `finrank_ker_twoHeightLin`, `det_normalGram_twoHeightLin`,
  `normalJacobian_twoHeightLin`.
- **Fiber measure, errata disproofs, boundedness & continuity**: `twoHeightFiberMeasure`,
  `twoHeightFiberMeasure_def`, `twoHeightFiberMeasure_nonneg`, `twoHeightFiberMeasure_one_one`,
  `twoHeightFiberMeasure_eq_zero_of_neg`, `not_mem_image_twoHeightLin_nonneg`,
  `twoHeightFiberMeasure_three_one_zero`, `twoHeightFiberMeasure_three_one_quarter`,
  `twoHeightFiberMeasure_three_one_one`, `exists_twoHeightFiberMeasure_le`,
  `tendsto_twoHeightFiberMeasure_one_one`, `measurable_twoHeightFiberMeasure`.
- **Volume asymptotics**: `isClosed_twoHeightRegion`, `measurableSet_twoHeightRegion`,
  `volume_twoHeightRegion_ne_top`, `tendsto_volume_twoHeightRegion_div`.

## Source correspondence
- Section 4 (`lines 491–592`): `twoHeightLin`, `det_normalGram_twoHeightLin`,
  `normalJacobian_twoHeightLin`, `twoHeightFiberMeasure`, `tendsto_volume_twoHeightRegion_div`
  (`\label{lem:volume}`, `\eqref{eq:logintegral}`, `\eqref{eq:sumheights}`,
  `\eqref{eq:Jcalculation}`, `\eqref{eq:volumeasymp}`).

## Formalization Notes
- `YangZhao20260810.tex:546` (arXiv:2608.11921): the proof asserts that `[0, 1]^2` is contained in
  the image of `T` on `[0, 1]^{d-1}` (and hence in `T(ℝ_{\ge 0}^{d-1})`), and that for `d = 3`
  the fiber measure `h \equiv 1` on `[0, 1]^2`. Both assertions are false: for every `d \ge 3`,
  `(1, 0) \notin T(ℝ_{\ge 0}^{d-1})` (`not_mem_image_twoHeightLin_nonneg`), and for `d = 3` we
  have `h(1, 0) = 0` (`twoHeightFiberMeasure_three_one_zero`) and `h(1, 1/4) = 0`
  (`twoHeightFiberMeasure_three_one_quarter`), whereas `h(1, 1) = 1`
  (`twoHeightFiberMeasure_three_one_one`). The volume asymptotic proof only requires uniform
  boundedness of `h(s, t)` on `{s \le 1, t \le 1}` (`exists_twoHeightFiberMeasure_le`) and
  continuity of `h` at `(1, 1)` (`tendsto_twoHeightFiberMeasure_one_one`), both established here
  directly. -/

@[expose] public section

namespace Papers.arxiv_2608_11921

open Filter MeasureTheory Set
open scoped ENNReal Matrix RealInnerProductSpace Topology

section ImportedHelpers

private lemma mem_twoHeightPolytope_iff {d : ℕ} {y : EuclideanSpace ℝ (Fin (d - 1))} :
    y ∈ twoHeightPolytope d ↔
      (∀ j, 0 ≤ y j) ∧ (∑ j : Fin (d - 1), (j.1 + 1 : ℝ) * y j = 1) ∧
        (∑ j : Fin (d - 1), ((d : ℝ) - (j.1 + 1 : ℝ)) * y j = 1) :=
  Iff.rfl

private lemma twoHeightJacobian_eq (d : ℕ) :
    twoHeightJacobian d = (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) - 1) * √(((d : ℝ) - 2) / 12) :=
  rfl

private lemma alphaConst_eq (d : ℕ) :
    alphaConst d = (twoHeightJacobian d)⁻¹ * (d : ℝ) ^ 2 *
      (μHE[d - 3] (twoHeightPolytope d)).toReal :=
  rfl

private lemma mem_twoHeightRegion_iff {d : ℕ} {X : ℝ} {x : EuclideanSpace ℝ (Fin (d - 1))} :
    x ∈ twoHeightRegion d X ↔
      (∀ j, 1 ≤ x j) ∧ (∏ j : Fin (d - 1), (x j) ^ (j.1 + 1) ≤ X) ∧
        (∏ j : Fin (d - 1), (x j) ^ (d - (j.1 + 1)) ≤ X) :=
  Iff.rfl

end ImportedHelpers

section TwoHeightLinearMap

/-- The two-height linear map $T\mathbf{y} = (\sum_{j=1}^{d-1} j y_j, \sum_{j=1}^{d-1} (d-j) y_j)$
from $\mathbb{R}^{d-1}$ to $\mathbb{R}^2$. -/
noncomputable def twoHeightLin (d : ℕ) :
    EuclideanSpace ℝ (Fin (d - 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun y := WithLp.toLp 2
    ![∑ j : Fin (d - 1), (j.1 + 1 : ℝ) * y j,
      ∑ j : Fin (d - 1), ((d : ℝ) - (j.1 + 1 : ℝ)) * y j]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [Finset.mul_sum, mul_left_comm]

/-- Definitional unfolding of `twoHeightLin`. -/
theorem twoHeightLin_def (d : ℕ) (y : EuclideanSpace ℝ (Fin (d - 1))) :
    twoHeightLin d y = WithLp.toLp 2
      ![∑ j : Fin (d - 1), (j.1 + 1 : ℝ) * y j,
        ∑ j : Fin (d - 1), ((d : ℝ) - (j.1 + 1 : ℝ)) * y j] :=
  rfl

/-- First coordinate of `twoHeightLin d y`. -/
@[simp, grind =]
theorem twoHeightLin_apply_zero (d : ℕ) (y : EuclideanSpace ℝ (Fin (d - 1))) :
    twoHeightLin d y 0 = ∑ j : Fin (d - 1), (j.1 + 1 : ℝ) * y j :=
  rfl

/-- Second coordinate of `twoHeightLin d y`. -/
@[simp, grind =]
theorem twoHeightLin_apply_one (d : ℕ) (y : EuclideanSpace ℝ (Fin (d - 1))) :
    twoHeightLin d y 1 = ∑ j : Fin (d - 1), ((d : ℝ) - (j.1 + 1 : ℝ)) * y j :=
  rfl

/-- Sum of the two coordinates: `twoHeightLin d y 0 + twoHeightLin d y 1 = d * ∑ j, y j`. -/
theorem twoHeightLin_add_coords (d : ℕ) (y : EuclideanSpace ℝ (Fin (d - 1))) :
    twoHeightLin d y 0 + twoHeightLin d y 1 = (d : ℝ) * ∑ j : Fin (d - 1), y j := by
  simp only [twoHeightLin_apply_zero, twoHeightLin_apply_one, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For `3 ≤ d`, `twoHeightLin d` is surjective. -/
theorem surjective_twoHeightLin {d : ℕ} (hd : 3 ≤ d) :
    Function.Surjective (twoHeightLin d) := by
  intro v
  have hd_pos : (0 : ℝ) < d := by positivity
  let e0 : EuclideanSpace ℝ (Fin (d - 1)) := WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ 1)
  let e1 : EuclideanSpace ℝ (Fin (d - 1)) := WithLp.toLp 2 (Pi.single ⟨1, by omega⟩ 1)
  have he0_0 : twoHeightLin d e0 0 = 1 := by simp [e0]
  have he0_1 : twoHeightLin d e0 1 = (d : ℝ) - 1 := by simp [e0]
  have he1_0 : twoHeightLin d e1 0 = 2 := by simp [e1]; norm_num
  have he1_1 : twoHeightLin d e1 1 = (d : ℝ) - 2 := by simp [e1]; ring
  let w := ((2 * v 1 - ((d : ℝ) - 2) * v 0) / d) • e0 +
      ((((d : ℝ) - 1) * v 0 - v 1) / d) • e1
  refine ⟨w, ?_⟩
  have h0 : twoHeightLin d w 0 = v 0 := by
    simp only [w, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0_0, he1_0]
    field_simp [hd_pos.ne']
    ring
  have h1 : twoHeightLin d w 1 = v 1 := by
    simp only [w, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0_1, he1_1]
    field_simp [hd_pos.ne']
    ring
  ext i
  fin_cases i <;> [exact h0; exact h1]

/-- For `3 ≤ d`, the kernel of `twoHeightLin d` has dimension `d - 3`. -/
theorem finrank_ker_twoHeightLin {d : ℕ} (hd : 3 ≤ d) :
    Module.finrank ℝ (LinearMap.ker (twoHeightLin d)) = d - 3 := by
  have hrn := (twoHeightLin d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (surjective_twoHeightLin hd), finrank_top,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrn
  omega

private lemma sum_fin_succ_eq (m : ℕ) :
    ∑ j : Fin m, (j.1 + 1 : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private lemma sum_fin_succ_sq_eq (m : ℕ) :
    ∑ j : Fin m, (j.1 + 1 : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-- Determinant of the normal Gram operator `twoHeightLin d ∘ₗ (twoHeightLin d).adjoint`. -/
theorem det_normalGram_twoHeightLin (d : ℕ) :
    LinearMap.det (twoHeightLin d ∘ₗ (twoHeightLin d).adjoint) =
      (d : ℝ) ^ 3 * ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) / 12 := by
  rw [LinearMap.det_normalGram_euclideanSpace (twoHeightLin d)]
  let b1 := (EuclideanSpace.basisFun (Fin (d - 1)) ℝ).toBasis
  let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let M := (twoHeightLin d).toMatrix b1 b2
  have hM0 : ∀ j : Fin (d - 1), M 0 j = (j.1 + 1 : ℝ) := fun j ↦ by
    simp [M, b1, b2, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr]
  have hM1 : ∀ j : Fin (d - 1), M 1 j = (d : ℝ) - (j.1 + 1 : ℝ) := fun j ↦ by
    simp [M, b1, b2, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr]
  change (M * Mᵀ).det = _
  rw [Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hM0, hM1]
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · simp
  have hm : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd1, Nat.cast_one]
  have hS1 : (∑ j : Fin (d - 1), (j.1 + 1 : ℝ) * (j.1 + 1 : ℝ)) =
      ((d : ℝ) - 1) * (d : ℝ) * (2 * (d : ℝ) - 1) / 6 := by
    have h := sum_fin_succ_sq_eq (d - 1)
    simp_rw [sq] at h
    rw [hm] at h
    linarith
  have hS_lin : (∑ j : Fin (d - 1), (j.1 + 1 : ℝ)) = ((d : ℝ) - 1) * (d : ℝ) / 2 := by
    have h := sum_fin_succ_eq (d - 1)
    rw [hm, sub_add_cancel] at h
    exact h
  have hS2 : (∑ j : Fin (d - 1), (j.1 + 1 : ℝ) * ((d : ℝ) - (j.1 + 1 : ℝ))) =
      ((d : ℝ) - 1) * (d : ℝ) * ((d : ℝ) + 1) / 6 := by
    have hcon : (∑ j : Fin (d - 1), (j.1 + 1 : ℝ) * ((d : ℝ) - (j.1 + 1 : ℝ))) =
        ∑ j : Fin (d - 1), ((j.1 + 1 : ℝ) * (d : ℝ) - (j.1 + 1 : ℝ) * (j.1 + 1 : ℝ)) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
    rw [hcon, Finset.sum_sub_distrib, ← Finset.sum_mul, hS_lin, hS1]
    ring
  have hS2' : (∑ j : Fin (d - 1), ((d : ℝ) - (j.1 + 1 : ℝ)) * (j.1 + 1 : ℝ)) =
      ((d : ℝ) - 1) * (d : ℝ) * ((d : ℝ) + 1) / 6 := by
    simpa only [mul_comm] using hS2
  have hS3 : (∑ j : Fin (d - 1), ((d : ℝ) - (j.1 + 1 : ℝ)) * ((d : ℝ) - (j.1 + 1 : ℝ))) =
      ((d : ℝ) - 1) * (d : ℝ) * (2 * (d : ℝ) - 1) / 6 := by
    have hcon : (∑ j : Fin (d - 1), ((d : ℝ) - (j.1 + 1 : ℝ)) * ((d : ℝ) - (j.1 + 1 : ℝ))) =
        ∑ j : Fin (d - 1), ((d : ℝ) ^ 2 - 2 * (d : ℝ) * (j.1 + 1 : ℝ) +
          (j.1 + 1 : ℝ) * (j.1 + 1 : ℝ)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcon, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hm, hS_lin, hS1]
    ring
  rw [hS1, hS2, hS2', hS3]
  ring

/-- The normal Jacobian of `twoHeightLin d` equals `twoHeightJacobian d`. -/
theorem normalJacobian_twoHeightLin (d : ℕ) :
    (twoHeightLin d).normalJacobian = twoHeightJacobian d := by
  rw [LinearMap.normalJacobian_def, det_normalGram_twoHeightLin, twoHeightJacobian_eq]
  by_cases hd : d < 3
  · interval_cases d <;> norm_num
  · have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast Nat.le_of_not_lt hd
    have hpow : (d : ℝ) ^ 3 = ((d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_natCast ((d : ℝ) ^ ((3 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
    have hfac : (d : ℝ) ^ 3 * ((d : ℝ) - 1) ^ 2 * ((d : ℝ) - 2) / 12 =
        ((d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) - 1)) ^ 2 * (((d : ℝ) - 2) / 12) := by
      rw [hpow]
      ring
    have hnn : 0 ≤ (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) - 1) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith)
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn]

end TwoHeightLinearMap

section FiberMeasureAndErrata

/-- The $(d-3)$-dimensional Euclidean Hausdorff measure of the nonnegative fiber
$h(s, t) = \mathcal{H}^{d-3}\{\mathbf{y} \in \mathbb{R}_{\ge 0}^{d-1} : T\mathbf{y} = (s, t)\}$. -/
noncomputable def twoHeightFiberMeasure (d : ℕ) (s t : ℝ) : ℝ :=
  (μHE[d - 3] {y : EuclideanSpace ℝ (Fin (d - 1)) |
    (∀ j, 0 ≤ y j) ∧ twoHeightLin d y = WithLp.toLp 2 ![s, t]}).toReal

/-- Definitional unfolding of `twoHeightFiberMeasure`. -/
theorem twoHeightFiberMeasure_def (d : ℕ) (s t : ℝ) :
    twoHeightFiberMeasure d s t = (μHE[d - 3] {y : EuclideanSpace ℝ (Fin (d - 1)) |
      (∀ j, 0 ≤ y j) ∧ twoHeightLin d y = WithLp.toLp 2 ![s, t]}).toReal :=
  rfl

/-- `twoHeightFiberMeasure d s t` is always nonnegative. -/
theorem twoHeightFiberMeasure_nonneg (d : ℕ) (s t : ℝ) :
    0 ≤ twoHeightFiberMeasure d s t :=
  ENNReal.toReal_nonneg

private lemma fiber_one_one_eq_polytope (d : ℕ) :
    {y : EuclideanSpace ℝ (Fin (d - 1)) |
      (∀ j, 0 ≤ y j) ∧ twoHeightLin d y = WithLp.toLp 2 ![(1 : ℝ), 1]} =
      twoHeightPolytope d := by
  ext y
  rw [mem_twoHeightPolytope_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h,
      by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h⟩
  · intro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [h0, h1]

/-- At `(1, 1)`, `twoHeightFiberMeasure d 1 1` equals
`(μHE[d - 3] (twoHeightPolytope d)).toReal`. -/
theorem twoHeightFiberMeasure_one_one (d : ℕ) :
    twoHeightFiberMeasure d 1 1 = (μHE[d - 3] (twoHeightPolytope d)).toReal := by
  rw [twoHeightFiberMeasure_def, fiber_one_one_eq_polytope]

private lemma twoHeightLin_nonneg_of_nonneg {d : ℕ} {y : EuclideanSpace ℝ (Fin (d - 1))}
    (hy : ∀ j, 0 ≤ y j) : 0 ≤ twoHeightLin d y 0 ∧ 0 ≤ twoHeightLin d y 1 := by
  refine ⟨?_, ?_⟩
  · rw [twoHeightLin_apply_zero]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hy j)
  · rw [twoHeightLin_apply_one]
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (hy j)
    have hj : j.1 + 1 ≤ d := by omega
    have hjR : (j.1 + 1 : ℝ) ≤ d := by exact_mod_cast hj
    linarith

/-- Whenever `s < 0` or `t < 0`, the nonnegative fiber is empty and
`twoHeightFiberMeasure` vanishes. -/
theorem twoHeightFiberMeasure_eq_zero_of_neg {d : ℕ} {s t : ℝ} (hneg : s < 0 ∨ t < 0) :
    twoHeightFiberMeasure d s t = 0 := by
  have hemp : {y : EuclideanSpace ℝ (Fin (d - 1)) |
      (∀ j, 0 ≤ y j) ∧ twoHeightLin d y = WithLp.toLp 2 ![s, t]} = ∅ := by
    ext y; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]; intro hy heq
    have hnn := twoHeightLin_nonneg_of_nonneg hy
    have h0 : twoHeightLin d y 0 = s := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    have h1 : twoHeightLin d y 1 = t := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    rcases hneg with hs | ht <;> linarith
  rw [twoHeightFiberMeasure_def, hemp, measure_empty, ENNReal.toReal_zero]

/-- Disproof of the `YangZhao20260810.tex:546` image claim: for every `3 ≤ d`,
`(1, 0)` does not lie in the image of `{y | ∀ j, 0 ≤ y j}` under `twoHeightLin d`. -/
theorem not_mem_image_twoHeightLin_nonneg {d : ℕ} (hd : 3 ≤ d) :
    WithLp.toLp 2 ![(1 : ℝ), 0] ∉
      twoHeightLin d '' {y : EuclideanSpace ℝ (Fin (d - 1)) | ∀ j, 0 ≤ y j} := by
  rintro ⟨y, hy, heq⟩
  have h0 : ∑ j : Fin (d - 1), (j.1 + 1 : ℝ) * y j = 1 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  have h1 : ∑ j : Fin (d - 1), ((d : ℝ) - (j.1 + 1 : ℝ)) * y j = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  have hterm_pos : ∀ j : Fin (d - 1), 0 < (d : ℝ) - (j.1 + 1 : ℝ) := fun j ↦ by
    have : (j.1 + 1 : ℝ) < d := by exact_mod_cast (show j.1 + 1 < d by omega)
    linarith
  have hy0 : ∀ j : Fin (d - 1), y j = 0 := fun j ↦
    (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hterm_pos k).le (hy k)).mp h1 j (Finset.mem_univ j))).resolve_left
      (hterm_pos j).ne'
  simp [hy0] at h0

/-- Disproof of the `YangZhao20260810.tex:546` claim `h ≡ 1` on `[0, 1]^2` for `d = 3`:
at `(1, 0) ∈ [0, 1]^2`, `twoHeightFiberMeasure 3 1 0 = 0`. -/
theorem twoHeightFiberMeasure_three_one_zero : twoHeightFiberMeasure 3 1 0 = 0 := by
  have hemp : {y : EuclideanSpace ℝ (Fin (3 - 1)) |
      (∀ j, 0 ≤ y j) ∧ twoHeightLin 3 y = WithLp.toLp 2 ![(1 : ℝ), 0]} = ∅ := by
    ext y; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun hy heq ↦ not_mem_image_twoHeightLin_nonneg (by omega : 3 ≤ 3) ⟨y, hy, heq⟩
  rw [twoHeightFiberMeasure_def, hemp, measure_empty, ENNReal.toReal_zero]

/-- Disproof of `h ≡ 1` on `(0, 1]^2` for `d = 3`: at `(1, 1/4) ∈ (0, 1]^2`,
`twoHeightFiberMeasure 3 1 (1 / 4) = 0`. -/
theorem twoHeightFiberMeasure_three_one_quarter :
    twoHeightFiberMeasure 3 1 (1 / 4) = 0 := by
  have hemp : {y : EuclideanSpace ℝ (Fin (3 - 1)) |
      (∀ j, 0 ≤ y j) ∧ twoHeightLin 3 y = WithLp.toLp 2 ![(1 : ℝ), 1 / 4]} = ∅ := by
    ext y; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]; intro hy heq
    have h0 : y 0 + 2 * y 1 = 1 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      rw [twoHeightLin_apply_zero, Fin.sum_univ_two] at h; norm_num at h; exact h
    have h1 : 2 * y 0 + y 1 = 1 / 4 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
      rw [twoHeightLin_apply_one, Fin.sum_univ_two] at h; norm_num at h; exact h
    linarith [hy 0]
  rw [twoHeightFiberMeasure_def, hemp, measure_empty, ENNReal.toReal_zero]

/-- At `(1, 1)`, the `d = 3` fiber measure equals `1`. -/
theorem twoHeightFiberMeasure_three_one_one : twoHeightFiberMeasure 3 1 1 = 1 := by
  let y0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 1 / 3]
  have hsing : {y : EuclideanSpace ℝ (Fin (3 - 1)) |
      (∀ j, 0 ≤ y j) ∧ twoHeightLin 3 y = WithLp.toLp 2 ![(1 : ℝ), 1]} = {y0} := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨_, heq⟩
      have h0 : y 0 + 2 * y 1 = 1 := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
        rw [twoHeightLin_apply_zero, Fin.sum_univ_two] at h; norm_num at h; exact h
      have h1 : 2 * y 0 + y 1 = 1 := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
        rw [twoHeightLin_apply_one, Fin.sum_univ_two] at h; norm_num at h; exact h
      ext i; fin_cases i <;> dsimp [y0] <;> linarith
    · rintro rfl
      refine ⟨fun j ↦ by fin_cases j <;> norm_num [y0], ?_⟩
      ext i; fin_cases i <;> dsimp [y0]
      · rw [twoHeightLin_apply_zero, Fin.sum_univ_two]; norm_num
      · rw [twoHeightLin_apply_one, Fin.sum_univ_two]; norm_num
  rw [twoHeightFiberMeasure_def, hsing, Measure.euclideanHausdorffMeasure_zero,
    Measure.hausdorffMeasure_zero_singleton, ENNReal.toReal_one]

private noncomputable def fiberCenterVec (d : ℕ) : EuclideanSpace ℝ (Fin (d - 1)) :=
  WithLp.toLp 2 (fun _ : Fin (d - 1) ↦ 2 / ((d : ℝ) * ((d : ℝ) - 1)))

private lemma twoHeightLin_fiberCenterVec {d : ℕ} (hd : 3 ≤ d) :
    twoHeightLin d (fiberCenterVec d) = WithLp.toLp 2 ![(1 : ℝ), 1] := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hsum1 : (∑ j : Fin (d - 1), (j.1 + 1 : ℝ)) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    have h := sum_fin_succ_eq (d - 1)
    rw [Nat.cast_sub hd1, Nat.cast_one] at h
    linarith
  have hsum2 : (∑ j : Fin (d - 1), ((d : ℝ) - (j.1 + 1 : ℝ))) =
      (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    have h := sum_fin_succ_eq (d - 1)
    rw [Nat.cast_sub hd1, Nat.cast_one] at h
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hd1, Nat.cast_one]
    linarith
  ext i
  fin_cases i
  · change (∑ j : Fin (d - 1), (j.1 + 1 : ℝ) * (2 / ((d : ℝ) * ((d : ℝ) - 1)))) = 1
    rw [← Finset.sum_mul, hsum1]
    field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) - 1 ≠ 0 by linarith]
  · change (∑ j : Fin (d - 1), ((d : ℝ) - (j.1 + 1 : ℝ)) *
      (2 / ((d : ℝ) * ((d : ℝ) - 1)))) = 1
    rw [← Finset.sum_mul, hsum2]
    field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) - 1 ≠ 0 by linarith]

private lemma fiber_norm_le_sum {d : ℕ} {x : EuclideanSpace ℝ (Fin (d - 1))}
    (hx : ∀ j, 0 ≤ x j) {R : ℝ} (hR : ∑ j, x j ≤ R) : ‖x‖ ≤ R := by
  have hR0 : 0 ≤ R := (Finset.sum_nonneg fun j _ ↦ hx j).trans hR
  rw [← Real.sqrt_sq hR0, EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt (by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hx j).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ hx j) hR 2))

private lemma fiber_measure_le_closedBall {d : ℕ} (hd : 3 ≤ d) (s t R : ℝ)
    (hR0 : 0 ≤ R) (hR : (s + t) / d ≤ R) :
    μHE[d - 3] {y : EuclideanSpace ℝ (Fin (d - 1)) |
      (∀ j, 0 ≤ y j) ∧ twoHeightLin d y = WithLp.toLp 2 ![s, t]} ≤
      volume (Metric.closedBall (0 : LinearMap.ker (twoHeightLin d)) R) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  let q : (LinearMap.ker (twoHeightLin d))ᗮ :=
    ((twoHeightLin d).orthogonalRestrictionEquiv (surjective_twoHeightLin hd)).symm
      (WithLp.toLp 2 ![s, t])
  let φ : LinearMap.ker (twoHeightLin d) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun a ↦ (q : EuclideanSpace ℝ (Fin (d - 1))) + (a : EuclideanSpace ℝ (Fin (d - 1)))
  have hφ_iso : Isometry φ := (isometry_add_left _).comp isometry_subtype_coe
  have hsub : {y : EuclideanSpace ℝ (Fin (d - 1)) |
      (∀ j, 0 ≤ y j) ∧ twoHeightLin d y = WithLp.toLp 2 ![s, t]} ⊆
      φ '' Metric.closedBall (0 : LinearMap.ker (twoHeightLin d)) R := by
    intro y ⟨hy, heq⟩
    have hq_T : twoHeightLin d (q : EuclideanSpace ℝ (Fin (d - 1))) = WithLp.toLp 2 ![s, t] :=
      (twoHeightLin d).apply_orthogonalRestrictionEquiv_symm (surjective_twoHeightLin hd) _
    have hker : y - (q : EuclideanSpace ℝ (Fin (d - 1))) ∈ LinearMap.ker (twoHeightLin d) := by
      rw [LinearMap.mem_ker, map_sub, heq, hq_T, sub_self]
    let a : LinearMap.ker (twoHeightLin d) := ⟨y - (q : EuclideanSpace ℝ (Fin (d - 1))), hker⟩
    have hsum_y : ∑ j : Fin (d - 1), y j ≤ R := by
      have hadd := twoHeightLin_add_coords d y
      rw [heq] at hadd
      have h01 : (d : ℝ) * ∑ j : Fin (d - 1), y j = s + t := by
        simpa only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using hadd.symm
      have hdiv : ∑ j : Fin (d - 1), y j = (s + t) / d :=
        (eq_div_iff hd_pos.ne').mpr (by linarith)
      exact hdiv.le.trans hR
    have hy_norm : ‖y‖ ≤ R := fiber_norm_le_sum hy hsum_y
    have horth : ⟪(q : EuclideanSpace ℝ (Fin (d - 1))), (a : EuclideanSpace ℝ (Fin (d - 1)))⟫ =
        0 := Submodule.inner_left_of_mem_orthogonal a.2 q.2
    have hpyth : ‖(q : EuclideanSpace ℝ (Fin (d - 1))) +
        (a : EuclideanSpace ℝ (Fin (d - 1)))‖ ^ 2 =
        ‖(q : EuclideanSpace ℝ (Fin (d - 1)))‖ ^ 2 +
        ‖(a : EuclideanSpace ℝ (Fin (d - 1)))‖ ^ 2 := by
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    have hqa : (q : EuclideanSpace ℝ (Fin (d - 1))) + (a : EuclideanSpace ℝ (Fin (d - 1))) = y := by
      simp [a]
    have ha_norm : ‖a‖ ≤ R := by
      rw [← sq_le_sq₀ (norm_nonneg a) hR0]
      change ‖(a : EuclideanSpace ℝ (Fin (d - 1)))‖ ^ 2 ≤ R ^ 2
      have hsq : ‖y‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg y) hR0).mpr hy_norm
      nlinarith [sq_nonneg ‖(q : EuclideanSpace ℝ (Fin (d - 1)))‖, hqa ▸ hpyth]
    exact ⟨a, by simpa [Metric.mem_closedBall, dist_zero_right] using ha_norm, hqa⟩
  have hfin : μHE[d - 3] (φ '' Metric.closedBall (0 : LinearMap.ker (twoHeightLin d)) R) =
      volume (Metric.closedBall (0 : LinearMap.ker (twoHeightLin d)) R) := by
    rw [hφ_iso.euclideanHausdorffMeasure_image, ← finrank_ker_twoHeightLin hd,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  exact (measure_mono hsub).trans_eq hfin

/-- Uniform upper bound on `twoHeightFiberMeasure d s t` for all `s ≤ 1, t ≤ 1`. -/
theorem exists_twoHeightFiberMeasure_le {d : ℕ} (hd : 3 ≤ d) :
    ∃ M_h : ℝ, ∀ s t : ℝ, s ≤ 1 → t ≤ 1 → twoHeightFiberMeasure d s t ≤ M_h := by
  refine ⟨(volume (Metric.closedBall (0 : LinearMap.ker (twoHeightLin d)) 1)).toReal,
    fun s t hs ht ↦ ?_⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hle := fiber_measure_le_closedBall hd s t 1 zero_le_one
    (div_le_one_of_le₀ (by linarith) (by positivity))
  rw [twoHeightFiberMeasure_def]
  exact ENNReal.toReal_mono measure_closedBall_lt_top.ne hle

private lemma twoHeightFiber_measure_lt_top {d : ℕ} (hd : 3 ≤ d) (s t : ℝ) :
    μHE[d - 3] {y : EuclideanSpace ℝ (Fin (d - 1)) |
      (∀ j, 0 ≤ y j) ∧ twoHeightLin d y = WithLp.toLp 2 ![s, t]} < ⊤ :=
  (fiber_measure_le_closedBall hd s t (max 0 ((s + t) / d))
    (le_max_left _ _) (le_max_right _ _)).trans_lt measure_closedBall_lt_top

private lemma homothety_translate_fiber_measure {d : ℕ}
    (c q : EuclideanSpace ℝ (Fin (d - 1))) {α : ℝ} (hα : 0 < α)
    (S T : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (himg : (fun y ↦ q + AffineMap.homothety c α y) '' S ⊆ T)
    (hTfin : μHE[d - 3] T < ⊤) :
    α ^ (d - 3) * (μHE[d - 3] S).toReal ≤ (μHE[d - 3] T).toReal := by
  have hmeas : μHE[d - 3] ((fun y ↦ q + AffineMap.homothety c α y) '' S) =
      ((‖α‖₊ : ℝ≥0∞) ^ (d - 3)) * μHE[d - 3] S := by
    have hcomp : (fun y ↦ q + AffineMap.homothety c α y) '' S =
        (fun z ↦ q + z) '' (AffineMap.homothety c α '' S) := by
      rw [← Set.image_comp]
      rfl
    rw [hcomp, (isometry_add_left q).euclideanHausdorffMeasure_image,
      MeasureTheory.euclideanHausdorffMeasure_homothety_image (d - 3) c hα.ne' S]
    simp [ENNReal.smul_def]
  have hle : ((‖α‖₊ : ℝ≥0∞) ^ (d - 3)) * μHE[d - 3] S ≤ μHE[d - 3] T :=
    hmeas ▸ measure_mono himg
  have hSfin : μHE[d - 3] S ≠ ⊤ := by
    have hpow_ne0 : ((‖α‖₊ : ℝ≥0∞) ^ (d - 3)) ≠ 0 :=
      pow_ne_zero _ (by simp [hα.ne'])
    intro htop
    rw [htop, ENNReal.mul_top hpow_ne0] at hle
    exact hTfin.not_ge hle
  have hreal := ENNReal.toReal_mono hTfin.ne hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, coe_nnNorm,
    Real.norm_of_nonneg hα.le] at hreal

/-- Continuity of `twoHeightFiberMeasure` at `(1, 1)` for all `3 ≤ d`. -/
theorem tendsto_twoHeightFiberMeasure_one_one {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun p : ℝ × ℝ ↦ twoHeightFiberMeasure d p.1 p.2)
      (𝓝 (1, 1)) (𝓝 (twoHeightFiberMeasure d 1 1)) := by
  let hdR : ℝ := d
  have hd_gt : (3 : ℝ) ≤ hdR := by dsimp [hdR]; exact_mod_cast hd
  let r0 : ℝ := 2 / (hdR * (hdR - 1))
  have hr0 : 0 < r0 := div_pos zero_lt_two (by nlinarith)
  let c0 := fiberCenterVec d
  have hc0_T : twoHeightLin d c0 = WithLp.toLp 2 ![(1 : ℝ), 1] := twoHeightLin_fiberCenterVec hd
  let L := ((twoHeightLin d).orthogonalRestrictionEquiv (surjective_twoHeightLin hd)).symm
  let qfun : ℝ × ℝ → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun p ↦ (L (WithLp.toLp 2 ![p.1 - 1, p.2 - 1]) : EuclideanSpace ℝ (Fin (d - 1)))
  have hq_cont : Continuous qfun := by
    have hpair : Continuous (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1 - 1, p.2 - 1]) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact continuous_fst.sub continuous_const
      · exact continuous_snd.sub continuous_const
    exact continuous_subtype_val.comp
      ((L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
        (LinearMap.ker (twoHeightLin d))ᗮ).continuous_of_finiteDimensional.comp hpair)
  have hq_one : qfun (1, 1) = 0 := by
    have h0 : WithLp.toLp 2 ![(1 : ℝ) - 1, 1 - 1] = 0 := by
      ext i
      fin_cases i <;> simp
    dsimp [qfun]
    rw [h0, map_zero, ZeroMemClass.coe_zero]
  have hq_norm : Tendsto (fun p : ℝ × ℝ ↦ ‖qfun p‖) (𝓝 (1, 1)) (𝓝 0) := by
    simpa [hq_one] using (hq_cont.norm.tendsto (1, 1))
  let F11 := {y : EuclideanSpace ℝ (Fin (d - 1)) |
    (∀ j, 0 ≤ y j) ∧ twoHeightLin d y = WithLp.toLp 2 ![(1 : ℝ), 1]}
  have hF11_fin : μHE[d - 3] F11 < ⊤ := twoHeightFiber_measure_lt_top hd 1 1
  have hlow_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (1, 1),
      (1 - ‖qfun p‖ / r0) ^ (d - 3) * twoHeightFiberMeasure d 1 1 ≤
        twoHeightFiberMeasure d p.1 p.2 := by
    filter_upwards [hq_norm.eventually (gt_mem_nhds hr0)] with p hp
    let α : ℝ := 1 - ‖qfun p‖ / r0
    have hα : 0 < α := sub_pos.mpr ((div_lt_one hr0).mpr hp)
    let Fp := {y : EuclideanSpace ℝ (Fin (d - 1)) |
      (∀ j, 0 ≤ y j) ∧ twoHeightLin d y = WithLp.toLp 2 ![p.1, p.2]}
    have himg : (fun y ↦ qfun p + AffineMap.homothety c0 α y) '' F11 ⊆ Fp := by
      rintro _ ⟨y, ⟨hy, hyT⟩, rfl⟩
      refine ⟨fun j ↦ ?_, ?_⟩
      · change 0 ≤ qfun p j + (α * (y j - c0 j) + c0 j)
        have hqj : -‖qfun p‖ ≤ qfun p j :=
          (abs_le.mp (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (qfun p) j)).1
        have hdiff : (1 - α) * c0 j = ‖qfun p‖ := by
          change (1 - (1 - ‖qfun p‖ / r0)) * r0 = ‖qfun p‖; field_simp [hr0.ne']; ring
        nlinarith [hy j]
      · have hqT : twoHeightLin d (qfun p) = WithLp.toLp 2 ![p.1 - 1, p.2 - 1] :=
          (twoHeightLin d).apply_orthogonalRestrictionEquiv_symm (surjective_twoHeightLin hd) _
        change twoHeightLin d (qfun p + (α • (y - c0) + c0)) = WithLp.toLp 2 ![p.1, p.2]
        rw [map_add, map_add, map_smul, map_sub, hqT, hyT, hc0_T, sub_self, smul_zero, zero_add]
        ext i; fin_cases i <;> simp
    exact homothety_translate_fiber_measure c0 (qfun p) hα F11 Fp himg
      (twoHeightFiber_measure_lt_top hd p.1 p.2)
  have hup_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (1, 1),
      twoHeightFiberMeasure d p.1 p.2 ≤
        ((r0 / (r0 + ‖qfun p‖)) ^ (d - 3))⁻¹ * twoHeightFiberMeasure d 1 1 := by
    refine Filter.Eventually.of_forall fun p ↦ ?_
    let α' : ℝ := r0 / (r0 + ‖qfun p‖)
    have hden : 0 < r0 + ‖qfun p‖ := by positivity
    have hα' : 0 < α' := div_pos hr0 hden
    let Fp := {y : EuclideanSpace ℝ (Fin (d - 1)) |
      (∀ j, 0 ≤ y j) ∧ twoHeightLin d y = WithLp.toLp 2 ![p.1, p.2]}
    have himg : (fun y ↦ (-qfun p) + AffineMap.homothety (c0 + qfun p) α' y) '' Fp ⊆ F11 := by
      rintro _ ⟨y, ⟨hy, hyT⟩, rfl⟩
      refine ⟨fun j ↦ ?_, ?_⟩
      · change 0 ≤ -qfun p j + (α' * (y j - (c0 j + qfun p j)) + (c0 j + qfun p j))
        have hqj : qfun p j ≤ ‖qfun p‖ :=
          (abs_le.mp (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (qfun p) j)).2
        have hbal : (1 - α') * c0 j = α' * ‖qfun p‖ := by
          change (1 - r0 / (r0 + ‖qfun p‖)) * r0 = r0 / (r0 + ‖qfun p‖) * ‖qfun p‖
          field_simp [hden.ne']; ring
        nlinarith [hy j]
      · have hqT : twoHeightLin d (qfun p) = WithLp.toLp 2 ![p.1 - 1, p.2 - 1] :=
          (twoHeightLin d).apply_orthogonalRestrictionEquiv_symm (surjective_twoHeightLin hd) _
        change twoHeightLin d (-qfun p + (α' • (y - (c0 + qfun p)) + (c0 + qfun p))) =
          WithLp.toLp 2 ![(1 : ℝ), 1]
        have hcancel : twoHeightLin d y - (twoHeightLin d c0 + twoHeightLin d (qfun p)) = 0 := by
          rw [hyT, hc0_T, hqT]; ext i; fin_cases i <;> simp
        rw [map_add, map_neg, map_add, map_smul, map_sub, map_add, hcancel, smul_zero, zero_add]
        simp [hc0_T]
    exact (le_inv_mul_iff₀ (pow_pos hα' _)).mpr
      (homothety_translate_fiber_measure (c0 + qfun p) (-qfun p) hα' Fp F11 himg hF11_fin)
  have hlow_lim : Tendsto
      (fun p : ℝ × ℝ ↦ (1 - ‖qfun p‖ / r0) ^ (d - 3) * twoHeightFiberMeasure d 1 1)
      (𝓝 (1, 1)) (𝓝 (twoHeightFiberMeasure d 1 1)) := by
    have h1 : Tendsto (fun p : ℝ × ℝ ↦ (1 - ‖qfun p‖ / r0) ^ (d - 3)) (𝓝 (1, 1)) (𝓝 1) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (hq_norm.div_const r0)).pow (d - 3))
    simpa using h1.mul tendsto_const_nhds
  have hup_lim : Tendsto
      (fun p : ℝ × ℝ ↦ ((r0 / (r0 + ‖qfun p‖)) ^ (d - 3))⁻¹ * twoHeightFiberMeasure d 1 1)
      (𝓝 (1, 1)) (𝓝 (twoHeightFiberMeasure d 1 1)) := by
    have h1 : Tendsto (fun p : ℝ × ℝ ↦ r0 / (r0 + ‖qfun p‖)) (𝓝 (1, 1)) (𝓝 1) := by
      convert (tendsto_const_nhds (x := r0)).div (tendsto_const_nhds.add hq_norm)
        (by linarith : r0 + 0 ≠ 0) using 1
      rw [add_zero, div_self hr0.ne']
    have h2 : Tendsto (fun p : ℝ × ℝ ↦ ((r0 / (r0 + ‖qfun p‖)) ^ (d - 3))⁻¹)
        (𝓝 (1, 1)) (𝓝 1) := by
      simpa using (h1.pow (d - 3)).inv₀ (by norm_num)
    simpa using h2.mul tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim hlow_ev hup_ev

/-- Measurability of `(s, t) ↦ twoHeightFiberMeasure d s t` on `ℝ × ℝ`. -/
theorem measurable_twoHeightFiberMeasure {d : ℕ} (hd : 3 ≤ d) :
    Measurable (fun p : ℝ × ℝ ↦ twoHeightFiberMeasure d p.1 p.2) := by
  let S0 : Set (EuclideanSpace ℝ (Fin (d - 1))) := {y | ∀ j, 0 ≤ y j}
  have hS0_closed : IsClosed S0 := by
    simpa only [S0, Set.ofPred_forall] using
      isClosed_iInter fun j ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)
  have hfib_meas := measurable_fiber_hausdorffMeasure_inter
    (twoHeightLin d) (surjective_twoHeightLin hd) hS0_closed.measurableSet
  rw [finrank_ker_twoHeightLin hd] at hfib_meas
  have hpair : Continuous (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have hcomp := (hfib_meas.comp hpair.measurable).ennreal_toReal
  have heq : (fun p : ℝ × ℝ ↦ (μHE[d - 3]
      (S0 ∩ twoHeightLin d ⁻¹' {WithLp.toLp 2 ![p.1, p.2]})).toReal) =
      fun p : ℝ × ℝ ↦ twoHeightFiberMeasure d p.1 p.2 := by
    ext p
    rw [twoHeightFiberMeasure_def]
    rfl
  rwa [← heq]

end FiberMeasureAndErrata

section TwoHeightRegionVolume

/-- `twoHeightRegion d X` is closed (and hence measurable). -/
theorem isClosed_twoHeightRegion (d : ℕ) (X : ℝ) : IsClosed (twoHeightRegion d X) := by
  have heq : twoHeightRegion d X =
      (⋂ j : Fin (d - 1), {x : EuclideanSpace ℝ (Fin (d - 1)) | 1 ≤ x j}) ∩
        {x : EuclideanSpace ℝ (Fin (d - 1)) | ∏ j : Fin (d - 1), (x j) ^ (j.1 + 1) ≤ X} ∩
        {x : EuclideanSpace ℝ (Fin (d - 1)) | ∏ j : Fin (d - 1), (x j) ^ (d - (j.1 + 1)) ≤ X} := by
    ext x
    rw [mem_twoHeightRegion_iff]
    simp [Set.mem_iInter, and_assoc]
  rw [heq]
  exact ((isClosed_iInter fun j ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)).inter
    (isClosed_le (by fun_prop) continuous_const)).inter
    (isClosed_le (by fun_prop) continuous_const)

/-- `twoHeightRegion d X` is Borel measurable. -/
theorem measurableSet_twoHeightRegion (d : ℕ) (X : ℝ) :
    MeasurableSet (twoHeightRegion d X) :=
  (isClosed_twoHeightRegion d X).measurableSet

/-- `twoHeightRegion d X` has finite Lebesgue volume for every `d` and `X`. -/
theorem volume_twoHeightRegion_ne_top (d : ℕ) (X : ℝ) :
    volume (twoHeightRegion d X) ≠ ⊤ := by
  let R : ℝ := (d : ℝ) * max 1 X
  have hsub : twoHeightRegion d X ⊆ Metric.closedBall 0 R := by
    intro x hx
    rw [mem_twoHeightRegion_iff] at hx
    rcases hx with ⟨hx1, hprod1, _⟩
    have hx_le : ∀ j : Fin (d - 1), x j ≤ max 1 X := fun j ↦ by
      have hge1 : ∀ k : Fin (d - 1), 1 ≤ (x k) ^ (k.1 + 1) :=
        fun k ↦ one_le_pow₀ (hx1 k)
      have hsingle : (x j) ^ (j.1 + 1) ≤ ∏ k : Fin (d - 1), (x k) ^ (k.1 + 1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans (hx1 j)) _)
          (Finset.prod_induction _ (fun v ↦ 1 ≤ v)
            (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun k _ ↦ hge1 k)
      have hpow : x j ≤ (x j) ^ (j.1 + 1) :=
        le_self_pow₀ (hx1 j) (by omega)
      exact (hpow.trans (hsingle.trans hprod1)).trans (le_max_right 1 X)
    have hsum : ∑ j : Fin (d - 1), x j ≤ R := by
      calc ∑ j : Fin (d - 1), x j
          ≤ ∑ _j : Fin (d - 1), max 1 X := Finset.sum_le_sum fun j _ ↦ hx_le j
        _ = ((d - 1 : ℕ) : ℝ) * max 1 X := by simp
        _ ≤ (d : ℝ) * max 1 X :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le d 1)
            (le_trans zero_le_one (le_max_left 1 X))
    rw [Metric.mem_closedBall, dist_zero_right]
    exact fiber_norm_le_sum (fun j ↦ zero_le_one.trans (hx1 j)) hsum
  exact ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hsub)

private noncomputable def expScaleMap (d : ℕ) (L : ℝ) :
    EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) :=
  fun y ↦ WithLp.toLp 2 (fun j ↦ Real.exp (L * y j))

private noncomputable def diagCLM (d : ℕ) (w : Fin (d - 1) → ℝ) :
    EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
  ({ toFun := fun v ↦ WithLp.toLp 2 (fun j ↦ w j * v j)
     map_add' := fun u v ↦ by ext j; simp [mul_add]
     map_smul' := fun c u ↦ by ext j; simp; ring } :
    EuclideanSpace ℝ (Fin (d - 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d - 1))).toContinuousLinearMap

private lemma det_diagCLM (d : ℕ) (w : Fin (d - 1) → ℝ) :
    (diagCLM d w).det = ∏ j : Fin (d - 1), w j := by
  let b := (EuclideanSpace.basisFun (Fin (d - 1)) ℝ).toBasis
  change LinearMap.det (diagCLM d w : EuclideanSpace ℝ (Fin (d - 1)) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin (d - 1))) = _
  rw [← LinearMap.det_toMatrix b]
  have hmat : (diagCLM d w : EuclideanSpace ℝ (Fin (d - 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (d - 1))).toMatrix b b = Matrix.diagonal w := by
    ext i j
    simp [b, diagCLM, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr, Matrix.diagonal_apply]
  rw [hmat, Matrix.det_diagonal]

private lemma hasFDerivAt_expScaleMap (d : ℕ) (L : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))) :
    HasFDerivAt (expScaleMap d L) (diagCLM d (fun j ↦ L * Real.exp (L * y j))) y := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro j
  have hlin : HasDerivAt (fun t : ℝ ↦ L * t) L (y j) := by
    simpa using (hasDerivAt_id (y j)).const_mul L
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (L * t)) (L * Real.exp (L * y j)) (y j) := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (L * y j)).comp (y j) hlin
  have h2 := h1.comp_hasFDerivAt y (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y j)
  have hproj : PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (d - 1) ↦ ℝ) j ∘L
      diagCLM d (fun k ↦ L * Real.exp (L * y k)) =
      (L * Real.exp (L * y j)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (d - 1) ↦ ℝ) j := by
    ext v; simp [diagCLM]
  rw [hproj]
  exact h2.hasFDerivWithinAt

private lemma injective_expScaleMap (d : ℕ) {L : ℝ} (hL : L ≠ 0) :
    Function.Injective (expScaleMap d L) := by
  intro y₁ y₂ heq
  ext j
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin (d - 1)) ↦ v j) heq
  simp only [expScaleMap, PiLp.toLp_apply] at hj
  exact mul_left_cancel₀ hL (Real.exp_injective hj)

private lemma twoHeightRegion_eq_image_expScaleMap {d : ℕ} {X : ℝ} (hX : 1 < X) :
    twoHeightRegion d X = expScaleMap d (Real.log X) ''
      {y : EuclideanSpace ℝ (Fin (d - 1)) |
        (∀ j, 0 ≤ y j) ∧ twoHeightLin d y 0 ≤ 1 ∧ twoHeightLin d y 1 ≤ 1} := by
  have hXpos : 0 < X := zero_lt_one.trans hX
  let L := Real.log X
  have hLpos : 0 < L := Real.log_pos hX
  have hLne : L ≠ 0 := hLpos.ne'
  ext x
  rw [mem_twoHeightRegion_iff, Set.mem_image]
  constructor
  · rintro ⟨hx1, hp1, hp2⟩
    let y : EuclideanSpace ℝ (Fin (d - 1)) := WithLp.toLp 2 (fun j ↦ Real.log (x j) / L)
    have hxy : expScaleMap d L y = x := by
      ext j
      have hxj : 0 < x j := lt_of_lt_of_le zero_lt_one (hx1 j)
      simp only [expScaleMap, y, PiLp.toLp_apply]
      rw [mul_div_cancel₀ _ hLne, Real.exp_log hxj]
    refine ⟨y, ⟨fun j ↦ div_nonneg (Real.log_nonneg (hx1 j)) hLpos.le, ?_, ?_⟩, hxy⟩
    · have hexp : Real.exp (L * twoHeightLin d y 0) ≤ Real.exp L := by
        have hsum : L * twoHeightLin d y 0 =
            ∑ j : Fin (d - 1), (j.1 + 1 : ℝ) * Real.log (x j) := by
          simp only [twoHeightLin_apply_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change L * ((j.1 + 1 : ℝ) * (Real.log (x j) / L)) = _
          field_simp [hLne]
        rw [hsum, Real.exp_sum, Real.exp_log hXpos]
        refine le_trans (le_of_eq (Finset.prod_congr rfl fun j _ ↦ ?_)) hp1
        have hxj : 0 < x j := lt_of_lt_of_le zero_lt_one (hx1 j)
        rw [show (j.1 + 1 : ℝ) = ((j.1 + 1 : ℕ) : ℝ) by push_cast; rfl, Real.exp_nat_mul,
          Real.exp_log hxj]
      exact (mul_le_iff_le_one_right hLpos).mp (Real.exp_le_exp.mp hexp)
    · have hexp : Real.exp (L * twoHeightLin d y 1) ≤ Real.exp L := by
        have hsum : L * twoHeightLin d y 1 =
            ∑ j : Fin (d - 1), ((d - (j.1 + 1) : ℕ) : ℝ) * Real.log (x j) := by
          simp only [twoHeightLin_apply_one, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj : j.1 + 1 ≤ d := by omega
          change L * (((d : ℝ) - (j.1 + 1 : ℝ)) * (Real.log (x j) / L)) = _
          rw [Nat.cast_sub hj, Nat.cast_add, Nat.cast_one]
          field_simp [hLne]
        rw [hsum, Real.exp_sum, Real.exp_log hXpos]
        refine le_trans (le_of_eq (Finset.prod_congr rfl fun j _ ↦ ?_)) hp2
        have hxj : 0 < x j := lt_of_lt_of_le zero_lt_one (hx1 j)
        rw [Real.exp_nat_mul, Real.exp_log hxj]
      exact (mul_le_iff_le_one_right hLpos).mp (Real.exp_le_exp.mp hexp)
  · rintro ⟨y, ⟨hy, hy0, hy1⟩, rfl⟩
    refine ⟨fun j ↦ Real.one_le_exp (mul_nonneg hLpos.le (hy j)), ?_, ?_⟩
    · calc ∏ j : Fin (d - 1), (expScaleMap d L y j) ^ (j.1 + 1)
          = ∏ j : Fin (d - 1), Real.exp ((j.1 + 1 : ℝ) * (L * y j)) :=
            Finset.prod_congr rfl fun j _ ↦ by
              simp only [expScaleMap, PiLp.toLp_apply, ← Real.exp_nat_mul]
              push_cast; rfl
        _ = Real.exp (L * twoHeightLin d y 0) := by
            rw [← Real.exp_sum]
            congr 1
            simp only [twoHeightLin_apply_zero, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (mul_le_of_le_one_right hLpos.le hy0)
        _ = X := Real.exp_log hXpos
    · calc ∏ j : Fin (d - 1), (expScaleMap d L y j) ^ (d - (j.1 + 1))
          = ∏ j : Fin (d - 1), Real.exp (((d : ℝ) - (j.1 + 1 : ℝ)) * (L * y j)) :=
            Finset.prod_congr rfl fun j _ ↦ by
              have hj : j.1 + 1 ≤ d := by omega
              simp only [expScaleMap, PiLp.toLp_apply, ← Real.exp_nat_mul,
                Nat.cast_sub hj, Nat.cast_add, Nat.cast_one]
        _ = Real.exp (L * twoHeightLin d y 1) := by
            rw [← Real.exp_sum]
            congr 1
            simp only [twoHeightLin_apply_one, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (mul_le_of_le_one_right hLpos.le hy1)
        _ = X := Real.exp_log hXpos

private lemma integral_eq_inv_mul_integral_one_sub_div (f : ℝ → ℝ) {L : ℝ} (hL : 0 < L) :
    ∫ s : ℝ, f s = L⁻¹ * ∫ u : ℝ, f (1 - u / L) := by
  have h1 : ∫ u : ℝ, f (1 - u / L) = ∫ u : ℝ, f (1 + (-L⁻¹) * u) := by
    congr 1 with u
    ring_nf
  rw [h1, Measure.integral_comp_mul_left (fun t ↦ f (1 + t)) (-L⁻¹),
    integral_add_left_eq_self f 1, abs_inv, abs_neg, abs_inv, abs_of_pos hL, inv_inv,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]

private lemma integrable_quadrant_exp {d : ℕ} (hd : 0 < d) :
    Integrable (fun q : ℝ × ℝ ↦
      if 0 ≤ q.1 ∧ 0 ≤ q.2 then Real.exp (-(q.1 + q.2) / d) else 0) volume := by
  have hdR : (0 : ℝ) < d := by positivity
  have h1d : IntegrableOn (fun u : ℝ ↦ Real.exp (-u / d)) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (by
      simpa [neg_div, div_eq_inv_mul] using exp_neg_integrableOn_Ioi 0 (inv_pos.mpr hdR))
  have h1d_ind : Integrable ((Set.Ici (0 : ℝ)).indicator (fun u ↦ Real.exp (-u / d))) :=
    (integrable_indicator_iff measurableSet_Ici).mpr h1d
  have hprod_ind : Integrable (fun q : ℝ × ℝ ↦
      (Set.Ici (0 : ℝ)).indicator (fun u ↦ Real.exp (-u / d)) q.1 *
      (Set.Ici (0 : ℝ)).indicator (fun v ↦ Real.exp (-v / d)) q.2) (volume.prod volume) :=
    h1d_ind.mul_prod h1d_ind
  rw [← Measure.volume_eq_prod] at hprod_ind
  refine hprod_ind.congr (Filter.Eventually.of_forall fun ⟨u, v⟩ ↦ ?_)
  by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
  · simp only [Set.indicator_of_mem (Set.mem_Ici.mpr hu),
      Set.indicator_of_mem (Set.mem_Ici.mpr hv), hu, hv, and_self, ↓reduceIte, ← Real.exp_add]
    congr 1
    ring
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]

private lemma measurable_quadrant_fiber_integrand {d : ℕ} (hd : 3 ≤ d) (X : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ if 0 ≤ q.1 ∧ 0 ≤ q.2 then
      Real.exp (-(q.1 + q.2) / d) *
        twoHeightFiberMeasure d (1 - q.1 / Real.log X) (1 - q.2 / Real.log X) else 0) := by
  have hQ_meas : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} :=
    (isClosed_le continuous_const continuous_fst |>.inter
      (isClosed_le continuous_const continuous_snd)).measurableSet
  have hexp_m : Measurable (fun q : ℝ × ℝ ↦ Real.exp (-(q.1 + q.2) / d)) := by fun_prop
  have harg_m : Measurable (fun q : ℝ × ℝ ↦ (1 - q.1 / Real.log X, 1 - q.2 / Real.log X)) := by
    fun_prop
  exact Measurable.ite hQ_meas (hexp_m.mul ((measurable_twoHeightFiberMeasure hd).comp harg_m))
    measurable_const

private lemma integrable_quadrant_fiber_integrand {d : ℕ} (hd : 3 ≤ d) {X : ℝ} (hX : 1 < X)
    {M : ℝ} (hMh : ∀ s t : ℝ, s ≤ 1 → t ≤ 1 → twoHeightFiberMeasure d s t ≤ M) :
    Integrable (fun q : ℝ × ℝ ↦ if 0 ≤ q.1 ∧ 0 ≤ q.2 then
      Real.exp (-(q.1 + q.2) / d) *
        twoHeightFiberMeasure d (1 - q.1 / Real.log X) (1 - q.2 / Real.log X) else 0) volume := by
  have hL : 0 < Real.log X := Real.log_pos hX
  refine ((integrable_quadrant_exp (by omega : 0 < d)).const_mul M).mono'
    (measurable_quadrant_fiber_integrand hd X).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q ↦ ?_)
  split_ifs with hq
  · have hs1 : 1 - q.1 / Real.log X ≤ 1 := by linarith [div_nonneg hq.1 hL.le]
    have ht1 : 1 - q.2 / Real.log X ≤ 1 := by linarith [div_nonneg hq.2 hL.le]
    have hnn : 0 ≤ Real.exp (-(q.1 + q.2) / d) *
        twoHeightFiberMeasure d (1 - q.1 / Real.log X) (1 - q.2 / Real.log X) :=
      mul_nonneg (Real.exp_pos _).le (twoHeightFiberMeasure_nonneg _ _ _)
    rw [Real.norm_of_nonneg hnn, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hMh _ _ hs1 ht1) (Real.exp_pos _).le
  · simp

private lemma isClosed_logHeightSet (d : ℕ) :
    IsClosed {y : EuclideanSpace ℝ (Fin (d - 1)) |
      (∀ j, 0 ≤ y j) ∧ twoHeightLin d y 0 ≤ 1 ∧ twoHeightLin d y 1 ≤ 1} := by
  have heq : {y : EuclideanSpace ℝ (Fin (d - 1)) |
      (∀ j, 0 ≤ y j) ∧ twoHeightLin d y 0 ≤ 1 ∧ twoHeightLin d y 1 ≤ 1} =
      (⋂ j, {y | 0 ≤ y j}) ∩ {y | twoHeightLin d y 0 ≤ 1} ∩ {y | twoHeightLin d y 1 ≤ 1} := by
    ext y; simp [Set.mem_iInter, and_assoc]
  rw [heq]
  exact ((isClosed_iInter fun j ↦ isClosed_le continuous_const
    (PiLp.continuous_apply 2 _ j)).inter
    (isClosed_le ((PiLp.continuous_apply 2 _ 0).comp
      (twoHeightLin d).continuous_of_finiteDimensional) continuous_const)).inter
    (isClosed_le ((PiLp.continuous_apply 2 _ 1).comp
      (twoHeightLin d).continuous_of_finiteDimensional) continuous_const)

private lemma volume_real_twoHeightRegion_eq_exp_integral (d : ℕ) {X : ℝ} (hX : 1 < X) :
    volume.real (twoHeightRegion d X) =
      (Real.log X) ^ (d - 1) *
        ∫ y in {y : EuclideanSpace ℝ (Fin (d - 1)) |
          (∀ j, 0 ≤ y j) ∧ twoHeightLin d y 0 ≤ 1 ∧ twoHeightLin d y 1 ≤ 1},
          Real.exp (Real.log X * ∑ j : Fin (d - 1), y j) := by
  let L := Real.log X
  have hLpos : 0 < L := Real.log_pos hX
  have hS_meas := (isClosed_logHeightSet d).measurableSet
  have h1 : volume.real (twoHeightRegion d X) = ∫ _x in twoHeightRegion d X, (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, twoHeightRegion_eq_image_expScaleMap hX,
    integral_image_eq_integral_abs_det_fderiv_smul volume hS_meas
      (fun y _ ↦ (hasFDerivAt_expScaleMap d L y).hasFDerivWithinAt)
      (injective_expScaleMap d hLpos.ne').injOn (fun _ ↦ (1 : ℝ)),
    ← integral_const_mul]
  refine setIntegral_congr_fun hS_meas fun y _ ↦ ?_
  rw [det_diagCLM, smul_eq_mul, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← Finset.mul_sum,
    abs_of_pos (mul_pos (pow_pos hLpos _) (Real.exp_pos _))]

private lemma volume_real_twoHeightRegion_eq_integral {d : ℕ} (hd : 3 ≤ d) {X : ℝ} (hX : 1 < X) :
    volume.real (twoHeightRegion d X) =
      (twoHeightJacobian d)⁻¹ * X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3) *
        ∫ q : ℝ × ℝ, if 0 ≤ q.1 ∧ 0 ≤ q.2 then
          Real.exp (-(q.1 + q.2) / d) *
            twoHeightFiberMeasure d (1 - q.1 / Real.log X) (1 - q.2 / Real.log X)
          else 0 := by
  have hXpos : 0 < X := zero_lt_one.trans hX
  let L := Real.log X
  have hLpos : 0 < L := Real.log_pos hX
  have hdR : (0 : ℝ) < d := by positivity
  let S_y : Set (EuclideanSpace ℝ (Fin (d - 1))) :=
    {y | (∀ j, 0 ≤ y j) ∧ twoHeightLin d y 0 ≤ 1 ∧ twoHeightLin d y 1 ≤ 1}
  have hS_closed : IsClosed S_y := isClosed_logHeightSet d
  have hS_compact : IsCompact S_y :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 1).of_isClosed_subset hS_closed
      fun y ⟨hy, hy0, hy1⟩ ↦ by
        have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
        rw [Metric.mem_closedBall, dist_zero_right]
        exact fiber_norm_le_sum hy (by nlinarith [twoHeightLin_add_coords d y])
  let g : EuclideanSpace ℝ (Fin (d - 1)) → ℝ :=
    S_y.indicator (fun y ↦ Real.exp (L * ∑ j : Fin (d - 1), y j))
  have hg_int : Integrable g volume := by
    rw [← integrableOn_univ]
    exact (integrable_indicator_iff hS_closed.measurableSet).mpr
      ((Continuous.continuousOn (by fun_prop)).integrableOn_compact hS_compact)
  have hco := integral_eq_normalJacobian_inv_mul_integral_fiber
    (twoHeightLin d) (surjective_twoHeightLin hd) hg_int
  have hfib_eval : ∀ p : EuclideanSpace ℝ (Fin 2),
      ∫ z in twoHeightLin d ⁻¹' {p}, g z ∂μHE[Module.finrank ℝ (LinearMap.ker (twoHeightLin d))] =
        if p 0 ≤ 1 ∧ p 1 ≤ 1 then
          Real.exp (L * (p 0 + p 1) / d) * twoHeightFiberMeasure d (p 0) (p 1)
        else 0 := fun p ↦ by
    rw [finrank_ker_twoHeightLin hd]
    have hconst : ∀ z ∈ twoHeightLin d ⁻¹' {p} ∩ S_y,
        Real.exp (L * ∑ j : Fin (d - 1), z j) = Real.exp (L * (p 0 + p 1) / d) := by
      intro z ⟨hzp, _⟩
      have hadd := twoHeightLin_add_coords d z
      rw [(hzp : twoHeightLin d z = p)] at hadd
      rw [(eq_div_iff hdR.ne').mpr (by linarith : (∑ j, z j) * d = p 0 + p 1), mul_div_assoc']
    have hsplit : ∫ z in twoHeightLin d ⁻¹' {p}, g z ∂μHE[d - 3] =
        ∫ z in twoHeightLin d ⁻¹' {p} ∩ S_y, Real.exp (L * ∑ j : Fin (d - 1), z j) ∂μHE[d - 3] := by
      dsimp only [g]; rw [setIntegral_indicator hS_closed.measurableSet, inter_comm]
    rw [hsplit, setIntegral_congr_fun ((twoHeightLin d).continuous_of_finiteDimensional.measurable
      (measurableSet_singleton p) |>.inter hS_closed.measurableSet) hconst, setIntegral_const]
    split_ifs with hp
    · have hset : twoHeightLin d ⁻¹' {p} ∩ S_y = {y : EuclideanSpace ℝ (Fin (d - 1)) |
          (∀ j, 0 ≤ y j) ∧ twoHeightLin d y = WithLp.toLp 2 ![p 0, p 1]} := by
        ext z
        have hp_eq : p = WithLp.toLp 2 ![p 0, p 1] := by ext i; fin_cases i <;> rfl
        exact ⟨fun ⟨hzp, hzS⟩ ↦ ⟨hzS.1, (hzp : twoHeightLin d z = p).trans hp_eq⟩,
          fun ⟨hz0, hzeq⟩ ↦ by
            have hz' : twoHeightLin d z = p := hzeq.trans hp_eq.symm
            exact ⟨hz', ⟨hz0, by simpa [hz'] using hp.1, by simpa [hz'] using hp.2⟩⟩⟩
      rw [hset, smul_eq_mul, mul_comm, twoHeightFiberMeasure_def, Measure.real]
    · have hemp : twoHeightLin d ⁻¹' {p} ∩ S_y = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
          not_and]
        exact fun hzp hzS ↦ hp ⟨by simpa [hzp] using hzS.2.1, by simpa [hzp] using hzS.2.2⟩
      simp [hemp]
  let e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he2_mp : MeasurePreserving e2 volume (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  let H : ℝ × ℝ → ℝ := fun p ↦
    if p.1 ≤ 1 ∧ p.2 ≤ 1 then Real.exp (L * (p.1 + p.2) / d) * twoHeightFiberMeasure d p.1 p.2
    else 0
  have houter : ∫ p : EuclideanSpace ℝ (Fin 2),
      (if p 0 ≤ 1 ∧ p 1 ≤ 1 then
        Real.exp (L * (p 0 + p 1) / d) * twoHeightFiberMeasure d (p 0) (p 1)
      else 0) = ∫ p : ℝ × ℝ, H p := by
    rw [← he2_mp.integral_comp' H]; rfl
  have hH_int : Integrable H volume := by
    have hint_f := integrable_integral_fiber (twoHeightLin d) (surjective_twoHeightLin hd) hg_int
    have heq_f : (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ∫ z in twoHeightLin d ⁻¹' {p}, g z
          ∂μHE[Module.finrank ℝ (LinearMap.ker (twoHeightLin d))]) = H ∘ e2 := by
      ext p; rw [hfib_eval p]; rfl
    rw [heq_f, ← e2.measurableEmbedding.integrable_map_iff, he2_mp.map_eq] at hint_f
    exact hint_f
  have hH_uv : ∀ q : ℝ × ℝ, H (1 - q.1 / L, 1 - q.2 / L) =
      X ^ ((2 : ℝ) / d) *
        (if 0 ≤ q.1 ∧ 0 ≤ q.2 then
          Real.exp (-(q.1 + q.2) / d) * twoHeightFiberMeasure d (1 - q.1 / L) (1 - q.2 / L)
        else 0) := fun q ↦ by
    have hcond : (1 - q.1 / L ≤ 1 ∧ 1 - q.2 / L ≤ 1) ↔ (0 ≤ q.1 ∧ 0 ≤ q.2) := by
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
      · exact (div_nonneg_iff.mp (by linarith)).elim And.left fun h ↦ absurd h.2 hLpos.not_ge
      · exact (div_nonneg_iff.mp (by linarith)).elim And.left fun h ↦ absurd h.2 hLpos.not_ge
      · linarith [div_nonneg h1 hLpos.le]
      · linarith [div_nonneg h2 hLpos.le]
    dsimp only [H]; rw [if_congr hcond rfl rfl]
    split_ifs with hq
    · have hexp_X : Real.exp (L * ((1 - q.1 / L) + (1 - q.2 / L)) / d) =
          X ^ ((2 : ℝ) / d) * Real.exp (-(q.1 + q.2) / d) := by
        rw [Real.rpow_def_of_pos hXpos, ← Real.exp_add]; congr 1
        field_simp [hLpos.ne', hdR.ne']; ring
      rw [hexp_X, mul_assoc]
    · ring
  obtain ⟨M_h, hMh⟩ := exists_twoHeightFiberMeasure_le hd
  have hH_uv_int : Integrable (fun q : ℝ × ℝ ↦ H (1 - q.1 / L, 1 - q.2 / L))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((integrable_quadrant_fiber_integrand hd hX hMh).const_mul (X ^ ((2 : ℝ) / d))).congr
      (Filter.Eventually.of_forall fun q ↦ (hH_uv q).symm)
  have hsub_uv : ∫ p : ℝ × ℝ, H p =
      (L ^ 2)⁻¹ * ∫ q : ℝ × ℝ, H (1 - q.1 / L, 1 - q.2 / L) := by
    rw [Measure.volume_eq_prod] at hH_int ⊢
    rw [integral_prod _ hH_int, integral_eq_inv_mul_integral_one_sub_div _ hLpos]
    have hinner : (fun u : ℝ ↦ ∫ t : ℝ, H (1 - u / L, t)) =
        fun u : ℝ ↦ L⁻¹ * ∫ v : ℝ, H (1 - u / L, 1 - v / L) :=
      funext fun u ↦ integral_eq_inv_mul_integral_one_sub_div (fun t ↦ H (1 - u / L, t)) hLpos
    rw [hinner, integral_const_mul, ← integral_prod _ hH_uv_int]; ring
  have hint_g : ∫ y in S_y, Real.exp (L * ∑ j : Fin (d - 1), y j) = ∫ y, g y := by
    simpa [g] using (integral_indicator hS_closed.measurableSet).symm
  rw [volume_real_twoHeightRegion_eq_exp_integral d hX, hint_g, hco]
  simp_rw [hfib_eval]
  rw [houter, hsub_uv]
  simp_rw [hH_uv, integral_const_mul]
  rw [normalJacobian_twoHeightLin]
  have hL_pow : L ^ (d - 1) * (L ^ 2)⁻¹ = L ^ (d - 3) := by
    rw [show d - 1 = (d - 3) + 2 by omega, pow_add, mul_assoc,
      mul_inv_cancel₀ (pow_pos hLpos 2).ne', mul_one]
  calc L ^ (d - 1) * ((twoHeightJacobian d)⁻¹ * ((L ^ 2)⁻¹ * (X ^ ((2 : ℝ) / d) *
        ∫ q : ℝ × ℝ, if 0 ≤ q.1 ∧ 0 ≤ q.2 then
          Real.exp (-(q.1 + q.2) / d) * twoHeightFiberMeasure d (1 - q.1 / L) (1 - q.2 / L)
          else 0)))
      = (twoHeightJacobian d)⁻¹ * X ^ ((2 : ℝ) / d) * (L ^ (d - 1) * (L ^ 2)⁻¹) *
          ∫ q : ℝ × ℝ, if 0 ≤ q.1 ∧ 0 ≤ q.2 then
            Real.exp (-(q.1 + q.2) / d) * twoHeightFiberMeasure d (1 - q.1 / L) (1 - q.2 / L)
            else 0 := by ring
    _ = _ := by rw [hL_pow]

private lemma integral_exp_neg_div_Ici {d : ℕ} (hd : 0 < d) :
    ∫ u in Set.Ici (0 : ℝ), Real.exp (-u / d) = (d : ℝ) := by
  have hdR : (0 : ℝ) < d := by positivity
  rw [integral_Ici_eq_integral_Ioi]
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(d : ℝ) * Real.exp (-t / d)) (Real.exp (-x / d)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t / (d : ℝ)) (-1 / (d : ℝ)) x := by
      simpa using (hasDerivAt_id x).neg.div_const (d : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / d)) (Real.exp (-x / d) * (-1 / d)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x / d)).comp x h1
    convert h2.const_mul (-(d : ℝ)) using 1
    field_simp [hdR.ne']
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t / d)) (Set.Ioi 0) := by
    simpa [neg_div, div_eq_inv_mul] using exp_neg_integrableOn_Ioi 0 (inv_pos.mpr hdR)
  have hlim : Tendsto (fun t : ℝ ↦ -(d : ℝ) * Real.exp (-t / d)) atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -t / (d : ℝ)) atTop atBot :=
      tendsto_neg_atTop_atBot.atBot_div_const hdR
    simpa using (tendsto_const_nhds (x := -(d : ℝ))).mul (Real.tendsto_exp_atBot.comp harg)
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simpa using hval

/-- Asymptotic volume of the two-height region: for every fixed `3 ≤ d`,
`volume.real (twoHeightRegion d X) ~ alphaConst d * X ^ (2 / d) * (Real.log X) ^ (d - 3)`
as `X → ∞`. -/
theorem tendsto_volume_twoHeightRegion_div {d : ℕ} (hd : 3 ≤ d) :
    Tendsto
      (fun X : ℝ ↦ volume.real (twoHeightRegion d X) /
        (alphaConst d * X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)))
      atTop (𝓝 1) := by
  have hd_pos : 0 < d := by omega
  obtain ⟨M_h, hMh⟩ := exists_twoHeightFiberMeasure_le hd
  let M : ℝ := max 0 M_h
  have hMh' : ∀ s t : ℝ, s ≤ 1 → t ≤ 1 → twoHeightFiberMeasure d s t ≤ M :=
    fun s t hs ht ↦ (hMh s t hs ht).trans (le_max_right 0 M_h)
  let F : ℝ → ℝ × ℝ → ℝ := fun X q ↦
    if 0 ≤ q.1 ∧ 0 ≤ q.2 then
      Real.exp (-(q.1 + q.2) / d) *
        twoHeightFiberMeasure d (1 - q.1 / Real.log X) (1 - q.2 / Real.log X)
    else 0
  let Flim : ℝ × ℝ → ℝ := fun q ↦
    if 0 ≤ q.1 ∧ 0 ≤ q.2 then
      Real.exp (-(q.1 + q.2) / d) * twoHeightFiberMeasure d 1 1
    else 0
  let bound : ℝ × ℝ → ℝ := fun q ↦
    if 0 ≤ q.1 ∧ 0 ≤ q.2 then M * Real.exp (-(q.1 + q.2) / d) else 0
  have hF_meas : ∀ᶠ X : ℝ in atTop, AEStronglyMeasurable (F X) volume :=
    Filter.Eventually.of_forall fun X ↦
      (measurable_quadrant_fiber_integrand hd X).aestronglyMeasurable
  have hbound_int : Integrable bound volume := by
    have heq_b : bound = fun q : ℝ × ℝ ↦ M *
        (if 0 ≤ q.1 ∧ 0 ≤ q.2 then Real.exp (-(q.1 + q.2) / d) else 0) := by
      ext q
      by_cases h : 0 ≤ q.1 ∧ 0 ≤ q.2 <;> simp [bound, h]
    rw [heq_b]
    exact (integrable_quadrant_exp hd_pos).const_mul M
  have hbound_ae : ∀ᶠ X : ℝ in atTop, ∀ᵐ q : ℝ × ℝ, ‖F X q‖ ≤ bound q := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have hL : 0 < Real.log X := Real.log_pos hX
    refine Filter.Eventually.of_forall fun q ↦ ?_
    dsimp only [F, bound]
    split_ifs with hq
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (twoHeightFiberMeasure_nonneg _ _ _)),
        mul_comm M]
      exact mul_le_mul_of_nonneg_left
        (hMh' _ _ (by linarith [div_nonneg hq.1 hL.le]) (by linarith [div_nonneg hq.2 hL.le]))
        (Real.exp_pos _).le
    · simp
  have hlim_ae : ∀ᵐ q : ℝ × ℝ, Tendsto (fun X : ℝ ↦ F X q) atTop (𝓝 (Flim q)) := by
    refine Filter.Eventually.of_forall fun q ↦ ?_
    dsimp only [F, Flim]
    split_ifs with hq
    · have h1 : Tendsto (fun X : ℝ ↦ 1 - q.1 / Real.log X) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
      have h2 : Tendsto (fun X : ℝ ↦ 1 - q.2 / Real.log X) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
      exact tendsto_const_nhds.mul ((tendsto_twoHeightFiberMeasure_one_one hd).comp
        (h1.prodMk_nhds h2))
    · exact tendsto_const_nhds
  have hdom : Tendsto (fun X : ℝ ↦ ∫ q : ℝ × ℝ, F X q) atTop (𝓝 (∫ q : ℝ × ℝ, Flim q)) :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas hbound_ae hbound_int hlim_ae
  have hFlim_val : ∫ q : ℝ × ℝ, Flim q = (d : ℝ) ^ 2 * twoHeightFiberMeasure d 1 1 := by
    have heq_f : Flim = (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)).indicator (fun q : ℝ × ℝ ↦
        Real.exp (-q.1 / d) * Real.exp (-q.2 / d) * twoHeightFiberMeasure d 1 1) := by
      ext q
      by_cases h : 0 ≤ q.1 ∧ 0 ≤ q.2
      · rw [Set.indicator_of_mem (show q ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) from ⟨h.1, h.2⟩)]
        dsimp only [Flim]; rw [ite_eq_left h, ← Real.exp_add]; congr 2; ring
      · rw [Set.indicator_of_notMem (show q ∉ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) from
          fun hm ↦ h ⟨hm.1, hm.2⟩)]
        dsimp only [Flim]; rw [ite_eq_right h]
    rw [heq_f, integral_indicator (measurableSet_Ici.prod measurableSet_Ici),
      integral_mul_const, Measure.volume_eq_prod,
      setIntegral_prod_mul (fun u : ℝ ↦ Real.exp (-u / d)) (fun v : ℝ ↦ Real.exp (-v / d))
        (Set.Ici 0) (Set.Ici 0),
      integral_exp_neg_div_Ici hd_pos]
    ring
  rw [hFlim_val] at hdom
  have ha_pos : 0 < alphaConst d := alphaConst_pos hd
  have hnorm_lim : Tendsto
      (fun X : ℝ ↦ ((twoHeightJacobian d)⁻¹ * ∫ q : ℝ × ℝ, F X q) / alphaConst d)
      atTop (𝓝 1) := by
    have hnum := ((tendsto_const_nhds (x := (twoHeightJacobian d)⁻¹)).mul hdom).div_const
      (alphaConst d)
    have hid : (twoHeightJacobian d)⁻¹ * ((d : ℝ) ^ 2 * twoHeightFiberMeasure d 1 1) /
        alphaConst d = 1 := by
      have hnum_eq : (twoHeightJacobian d)⁻¹ * ((d : ℝ) ^ 2 * twoHeightFiberMeasure d 1 1) =
          alphaConst d := by
        rw [twoHeightFiberMeasure_one_one, alphaConst_eq, mul_assoc]
      rw [hnum_eq, div_self ha_pos.ne']
    rwa [hid] at hnum
  refine hnorm_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  have hXpos : 0 < X ^ ((2 : ℝ) / d) := Real.rpow_pos_of_pos (zero_lt_one.trans hX) _
  have hLpos : 0 < (Real.log X) ^ (d - 3) := pow_pos (Real.log_pos hX) _
  rw [volume_real_twoHeightRegion_eq_integral hd hX]
  change ((twoHeightJacobian d)⁻¹ * ∫ q : ℝ × ℝ, F X q) / alphaConst d =
    ((twoHeightJacobian d)⁻¹ * X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3) *
      ∫ q : ℝ × ℝ, F X q) / (alphaConst d * X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3))
  field_simp [ha_pos.ne', hXpos.ne', hLpos.ne']

end TwoHeightRegionVolume

end Papers.arxiv_2608_11921
