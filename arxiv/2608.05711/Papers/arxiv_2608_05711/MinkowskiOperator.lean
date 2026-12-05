module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ao Xiao, "Positive solutions to
   semipositone problems with mean curvature operator in Minkowski space", arXiv:2608.05711,
   https://arxiv.org/abs/2608.05711v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ao Xiao, "Positive solutions to semipositone
problems with mean curvature operator in Minkowski space", arXiv:2608.05711 (v1),
https://arxiv.org/abs/2608.05711v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2608_05711/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Minkowski Mean-Curvature Operator and Semipositone Mixed BVPs

This module formalizes the one-dimensional Minkowski mean-curvature homeomorphism
`φ(s) = s / √(1 - s²)`, its global inverse `φ⁻¹(s) = s / √(1 + s²)`, the auxiliary truncation
`h(s) = √(1 - s²)³` for `|s| ≤ 1` (`0` for `|s| > 1`), the mixed boundary value problems on
`[0, 1]`, hypotheses `(H1)`–`(H5)`, the equivalence between the Minkowski problem and its
truncated auxiliary problem, and uniform *a priori* derivative and amplitude bounds from Ao Xiao,
*Positive solutions to semipositone problems with mean curvature operator in Minkowski space*
(`arXiv:2608.05711v1`, https://arxiv.org/abs/2608.05711v1).

## Main declarations

* Minkowski flux homeomorphism: `minkowskiPhi`, `minkowskiPhiInv`,
  `minkowskiPhiOrderIso`, `hasDerivAt_minkowskiPhi`, `hasDerivAt_minkowskiPhiInv`,
  `strictMonoOn_minkowskiPhi`, `strictMono_minkowskiPhiInv`, `self_le_minkowskiPhi`,
  `minkowskiPhi_le_div`, `hasDerivAt_sqrt_two_mul_sub_sq`,
  `integral_minkowskiPhi_one_sub`.
* Auxiliary truncation: `minkowskiAuxH`, `continuous_minkowskiAuxH`,
  `minkowskiAuxH_nonneg`, `minkowskiAuxH_le_one`, `pow_three_le_minkowskiAuxH`.
* Problem predicates and hypotheses: `IsMinkowskiMixedSol`, `IsPositiveMinkowskiMixedSol`,
  `IsAuxMixedSol`, `IsPositiveAuxMixedSol`, `IsNonzeroContinuousWeight`,
  `IsSemipositoneNonlinearity`, `HasOriginSuperlinearBound`, `HasUnitSublinearBound`,
  `HasOriginSublinearBound`, `HasUnitSuperlinearBound`.
* Equivalence and *a priori* bounds: `isMinkowskiMixedSol_iff_isAuxMixedSol_of_continuousOn`,
  `isMinkowskiMixedSol_iff_isAuxMixedSol`,
  `isPositiveMinkowskiMixedSol_iff_isPositiveAuxMixedSol`,
  `IsMinkowskiMixedSol.derivWithin_eq`, `IsMinkowskiMixedSol.lt_one_sub`,
  `IsMinkowskiMixedSol.le_one_sub`, `exists_apriori_bound_of_hasUnitSublinearBound`.

## Source correspondence

* Section 1, `(1.2)`–`(1.4)` and `(H1)`–`(H5)`: `minkowskiPhi`, `minkowskiPhiInv`,
  `abs_minkowskiPhiInv_lt_one`, `IsMinkowskiMixedSol`, `IsSemipositoneNonlinearity`,
  `HasOriginSuperlinearBound`, `HasUnitSublinearBound`, `HasOriginSublinearBound`,
  `HasUnitSuperlinearBound`.
* Section 2, `(2.1)`–`(2.4)` and Lemma 2.1: `minkowskiAuxH`, `IsAuxMixedSol`,
  `isMinkowskiMixedSol_iff_isAuxMixedSol`, `exists_apriori_bound_of_hasUnitSublinearBound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_05711

open Filter Interval MeasureTheory Set Topology

private lemma sq_lt_one_iff_abs {s : ℝ} : s ^ 2 < 1 ↔ |s| < 1 := by
  refine ⟨fun h ↦ lt_of_not_ge fun hge ↦ ?_, fun h ↦ ?_⟩
  · have hprod : 0 ≤ (|s| - 1) * (|s| + 1) := mul_nonneg (sub_nonneg.mpr hge) (by positivity)
    have hid : (|s| - 1) * (|s| + 1) = s ^ 2 - 1 := by rw [← sq_abs]; ring
    linarith
  · have hprod : 0 < (1 - |s|) * (1 + |s|) := mul_pos (sub_pos.mpr h) (by positivity)
    have hid : (1 - |s|) * (1 + |s|) = 1 - s ^ 2 := by rw [← sq_abs]; ring
    linarith

/-! ### 1. Minkowski Curvature Homeomorphism `φ` and `φ⁻¹` -/

/-- The one-dimensional Minkowski mean-curvature flux map `φ(s) = s / √(1 - s²)`. -/
noncomputable def minkowskiPhi (s : ℝ) : ℝ := s / √(1 - s ^ 2)

/-- The inverse Minkowski mean-curvature flux map `φ⁻¹(s) = s / √(1 + s²)`. -/
noncomputable def minkowskiPhiInv (s : ℝ) : ℝ := s / √(1 + s ^ 2)

lemma minkowskiPhi_def (s : ℝ) : minkowskiPhi s = s / √(1 - s ^ 2) := rfl
lemma minkowskiPhiInv_def (s : ℝ) : minkowskiPhiInv s = s / √(1 + s ^ 2) := rfl

@[simp, grind =] lemma minkowskiPhi_zero : minkowskiPhi 0 = 0 := by simp [minkowskiPhi]
@[simp, grind =] lemma minkowskiPhiInv_zero : minkowskiPhiInv 0 = 0 := by simp [minkowskiPhiInv]

/-- Oddness of the Minkowski flux map `minkowskiPhi`. -/
@[simp, grind =]
lemma minkowskiPhi_neg (s : ℝ) : minkowskiPhi (-s) = -minkowskiPhi s := by
  simp [minkowskiPhi, neg_div]

/-- Oddness of the inverse Minkowski flux map `minkowskiPhiInv`. -/
@[simp, grind =]
lemma minkowskiPhiInv_neg (s : ℝ) : minkowskiPhiInv (-s) = -minkowskiPhiInv s := by
  simp [minkowskiPhiInv, neg_div]

/-- Nonnegativity of `minkowskiPhi s` for `0 ≤ s`. -/
lemma minkowskiPhi_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ minkowskiPhi s :=
  div_nonneg hs (Real.sqrt_nonneg _)

/-- Absolute value commutes with `minkowskiPhiInv`: `|φ⁻¹(s)| = φ⁻¹(|s|)`. -/
theorem abs_minkowskiPhiInv (s : ℝ) : |minkowskiPhiInv s| = minkowskiPhiInv |s| := by
  rw [minkowskiPhiInv, minkowskiPhiInv, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), sq_abs]

/-- Global upper bound `φ⁻¹(s) < 1` for all `s : ℝ`. -/
theorem minkowskiPhiInv_lt_one (s : ℝ) : minkowskiPhiInv s < 1 := by
  rw [minkowskiPhiInv, div_lt_one (Real.sqrt_pos.mpr (by positivity))]
  rcases le_or_gt s 0 with hs | hs
  · exact hs.trans_lt (Real.sqrt_pos.mpr (by positivity))
  · exact (Real.sqrt_sq hs.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith))

/-- Global lower bound `-1 < φ⁻¹(s)` for all `s : ℝ`. -/
theorem neg_one_lt_minkowskiPhiInv (s : ℝ) : -1 < minkowskiPhiInv s := by
  have h := minkowskiPhiInv_lt_one (-s); rwa [minkowskiPhiInv_neg, neg_lt] at h

/-- Global magnitude bound `|φ⁻¹(s)| < 1` for all `s : ℝ`. -/
theorem abs_minkowskiPhiInv_lt_one (s : ℝ) : |minkowskiPhiInv s| < 1 :=
  abs_lt.mpr ⟨neg_one_lt_minkowskiPhiInv s, minkowskiPhiInv_lt_one s⟩

/-- Membership `φ⁻¹(s) ∈ (-1, 1)` for all `s : ℝ`. -/
theorem minkowskiPhiInv_mem_Ioo (s : ℝ) : minkowskiPhiInv s ∈ Ioo (-1 : ℝ) 1 :=
  ⟨neg_one_lt_minkowskiPhiInv s, minkowskiPhiInv_lt_one s⟩

/-- Right-inverse identity `φ(φ⁻¹(s)) = s` for all `s : ℝ`. -/
@[simp, grind =]
theorem minkowskiPhi_minkowskiPhiInv (s : ℝ) : minkowskiPhi (minkowskiPhiInv s) = s := by
  have hpos : 0 < 1 + s ^ 2 := by positivity
  have hsqrt : 0 < √(1 + s ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : 1 - (s / √(1 + s ^ 2)) ^ 2 = 1 / (1 + s ^ 2) := by
    rw [div_pow, Real.sq_sqrt hpos.le]; field_simp; ring
  rw [minkowskiPhi, minkowskiPhiInv, hsq, Real.sqrt_div zero_le_one, Real.sqrt_one]; field_simp

/-- Left-inverse identity `φ⁻¹(φ(s)) = s` for all `s` with `|s| < 1`. -/
theorem minkowskiPhiInv_minkowskiPhi {s : ℝ} (hs : |s| < 1) :
    minkowskiPhiInv (minkowskiPhi s) = s := by
  have hpos : 0 < 1 - s ^ 2 := sub_pos.mpr (sq_lt_one_iff_abs.mpr hs)
  have hsqrt : 0 < √(1 - s ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : 1 + (s / √(1 - s ^ 2)) ^ 2 = 1 / (1 - s ^ 2) := by
    rw [div_pow, Real.sq_sqrt hpos.le]; field_simp; ring
  rw [minkowskiPhiInv, minkowskiPhi, hsq, Real.sqrt_div zero_le_one, Real.sqrt_one]; field_simp

/-- Derivative of `minkowskiPhi` on `(-1, 1)`: `φ'(s) = (√(1 - s²)³)⁻¹`. -/
theorem hasDerivAt_minkowskiPhi {s : ℝ} (hs : |s| < 1) :
    HasDerivAt minkowskiPhi ((√(1 - s ^ 2)) ^ 3)⁻¹ s := by
  have hpos : 0 < 1 - s ^ 2 := sub_pos.mpr (sq_lt_one_iff_abs.mpr hs)
  set r : ℝ := √(1 - s ^ 2)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : r ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hpos.le
  have hd_inner : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_sub (1 : ℝ)
  have hd_sqrt : HasDerivAt (fun x : ℝ ↦ √(1 - x ^ 2)) (-s / r) s := by
    refine (hd_inner.sqrt hpos.ne').congr_deriv ?_
    rw [neg_div, mul_div_mul_left s r two_ne_zero, neg_div]
  refine ((hasDerivAt_id s).div hd_sqrt hr).congr_deriv ?_
  calc
    (1 * r - id s * (-s / r)) / r ^ 2 = (r ^ 2 + s ^ 2) / r ^ 3 := by
      dsimp only [id_eq]; field_simp [hr]; ring
    _ = 1 / r ^ 3 := by rw [hsq]; ring
    _ = (r ^ 3)⁻¹ := one_div _

/-- Derivative of `minkowskiPhiInv` on `ℝ`: `(φ⁻¹)'(s) = (√(1 + s²)³)⁻¹`. -/
theorem hasDerivAt_minkowskiPhiInv (s : ℝ) :
    HasDerivAt minkowskiPhiInv ((√(1 + s ^ 2)) ^ 3)⁻¹ s := by
  have hpos : 0 < 1 + s ^ 2 := by positivity
  set r : ℝ := √(1 + s ^ 2)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : r ^ 2 = 1 + s ^ 2 := Real.sq_sqrt hpos.le
  have hd_inner : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add (1 : ℝ)
  have hd_sqrt : HasDerivAt (fun x : ℝ ↦ √(1 + x ^ 2)) (s / r) s :=
    (hd_inner.sqrt hpos.ne').congr_deriv (mul_div_mul_left s r two_ne_zero)
  refine ((hasDerivAt_id s).div hd_sqrt hr).congr_deriv ?_
  calc
    (1 * r - id s * (s / r)) / r ^ 2 = (r ^ 2 - s ^ 2) / r ^ 3 := by
      dsimp only [id_eq]; field_simp [hr]
    _ = 1 / r ^ 3 := by rw [hsq]; ring
    _ = (r ^ 3)⁻¹ := one_div _

/-- Continuity of `minkowskiPhi` on `(-1, 1)`. -/
theorem continuousOn_minkowskiPhi : ContinuousOn minkowskiPhi (Ioo (-1 : ℝ) 1) := fun _ hs ↦
  (hasDerivAt_minkowskiPhi (abs_lt.mpr hs)).continuousAt.continuousWithinAt

/-- Global continuity of `minkowskiPhiInv` on `ℝ`. -/
theorem continuous_minkowskiPhiInv : Continuous minkowskiPhiInv :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_minkowskiPhiInv s).continuousAt

/-- Strict monotonicity of `minkowskiPhi` on `(-1, 1)`. -/
theorem strictMonoOn_minkowskiPhi : StrictMonoOn minkowskiPhi (Ioo (-1 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-1 : ℝ) 1) continuousOn_minkowskiPhi ?_
  rw [interior_Ioo]; intro s hs
  rw [(hasDerivAt_minkowskiPhi (abs_lt.mpr hs)).deriv]
  have hsqrt : 0 < √(1 - s ^ 2) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt_one_iff_abs.mpr (abs_lt.mpr hs)))
  positivity

/-- Global strict monotonicity of `minkowskiPhiInv` on `ℝ`. -/
theorem strictMono_minkowskiPhiInv : StrictMono minkowskiPhiInv := by
  refine strictMono_of_deriv_pos fun s ↦ ?_
  rw [(hasDerivAt_minkowskiPhiInv s).deriv]
  have hsqrt : 0 < √(1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Bundled order isomorphism `(-1, 1) ≃o ℝ` given by `minkowskiPhi` and `minkowskiPhiInv`. -/
noncomputable def minkowskiPhiOrderIso : Ioo (-1 : ℝ) 1 ≃o ℝ where
  toFun s := minkowskiPhi s.1
  invFun y := ⟨minkowskiPhiInv y, minkowskiPhiInv_mem_Ioo y⟩
  left_inv s := Subtype.ext <| minkowskiPhiInv_minkowskiPhi (abs_lt.mpr s.2)
  right_inv y := minkowskiPhi_minkowskiPhiInv y
  map_rel_iff' {a b} :=
    ⟨fun h ↦ by
      change minkowskiPhi a.1 ≤ minkowskiPhi b.1 at h
      have hm := strictMono_minkowskiPhiInv.monotone h
      rwa [minkowskiPhiInv_minkowskiPhi (abs_lt.mpr a.2),
        minkowskiPhiInv_minkowskiPhi (abs_lt.mpr b.2)] at hm,
      fun h ↦ strictMonoOn_minkowskiPhi.monotoneOn a.2 b.2 h⟩

@[simp, grind =]
lemma minkowskiPhiOrderIso_apply (s : Ioo (-1 : ℝ) 1) : minkowskiPhiOrderIso s = minkowskiPhi s :=
  rfl

@[simp, grind =]
lemma minkowskiPhiOrderIso_symm_apply (y : ℝ) :
    minkowskiPhiOrderIso.symm y = ⟨minkowskiPhiInv y, minkowskiPhiInv_mem_Ioo y⟩ := rfl

/-- Pointwise lower comparison `u ≤ φ(u)` for `u ∈ [0, 1)`. -/
theorem self_le_minkowskiPhi {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : u ≤ minkowskiPhi u := by
  have habs : |u| < 1 := by rw [abs_of_nonneg hu.1]; exact hu.2
  have hsqrt_pos : 0 < √(1 - u ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt_one_iff_abs.mpr habs))
  have hsqrt_le : √(1 - u ^ 2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (sub_le_self (1 : ℝ) (sq_nonneg u))
  rw [minkowskiPhi, le_div_iff₀ hsqrt_pos]
  exact mul_le_of_le_one_right hu.1 hsqrt_le

/-- Pointwise upper comparison `φ(u) ≤ u / ρ` whenever `0 ≤ u`, `0 < ρ`, and `u² ≤ 1 - ρ²`. -/
theorem minkowskiPhi_le_div {u ρ : ℝ} (hu : 0 ≤ u) (hρ : 0 < ρ) (hsq : u ^ 2 ≤ 1 - ρ ^ 2) :
    minkowskiPhi u ≤ u / ρ :=
  div_le_div_of_nonneg_left hu hρ
    ((Real.sqrt_sq hρ.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith)))

/-- Exact antiderivative `d/ds √(2s - s²) = φ(1 - s)` for `s ∈ (0, 1)`. -/
theorem hasDerivAt_sqrt_two_mul_sub_sq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ √(2 * x - x ^ 2)) (minkowskiPhi (1 - s)) s := by
  have hpos : 0 < 2 * s - s ^ 2 := by
    have hfac : 2 * s - s ^ 2 = s * (2 - s) := by ring
    rw [hfac]; exact mul_pos hs.1 (by linarith [hs.2])
  have hd_poly : HasDerivAt (fun x : ℝ ↦ 2 * x - x ^ 2) (2 - 2 * s) s := by
    convert ((hasDerivAt_id s).const_mul (2 : ℝ)).sub (hasDerivAt_pow 2 s) using 1
    · rfl
    · norm_num
  refine (hd_poly.sqrt hpos.ne').congr_deriv ?_
  have heq : 1 - (1 - s) ^ 2 = 2 * s - s ^ 2 := by ring
  rw [minkowskiPhi, heq]
  have hsqrt : √(2 * s - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsqrt]

/-- Interval integrability of `s ↦ φ(1 - s)` on `0..t` for every `t ∈ [0, 1]`. -/
theorem intervalIntegrable_minkowskiPhi_one_sub {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s ↦ minkowskiPhi (1 - s)) volume 0 t := by
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := fun s ↦ √(2 * s - s ^ 2))
    (Continuous.sqrt (by fun_prop)).continuousOn ?_ ?_
  · intro s hs; rw [min_eq_left ht.1, max_eq_right ht.1] at hs
    exact hasDerivAt_sqrt_two_mul_sub_sq ⟨hs.1, hs.2.trans_le ht.2⟩
  · intro s hs; rw [min_eq_left ht.1, max_eq_right ht.1] at hs
    exact minkowskiPhi_nonneg (by linarith [hs.2, ht.2])

/-- Exact improper interval integral `∫₀ᵗ φ(1 - s) ds = √(2t - t²)` for `t ∈ [0, 1]`. -/
theorem integral_minkowskiPhi_one_sub {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..t, minkowskiPhi (1 - s) = √(2 * t - t ^ 2) := by
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (Continuous.sqrt (by fun_prop)).continuousOn
    (fun s hs ↦ hasDerivAt_sqrt_two_mul_sub_sq ⟨hs.1, hs.2.trans_le ht.2⟩)
    (intervalIntegrable_minkowskiPhi_one_sub ht)

/-! ### 2. Auxiliary Truncation `h` -/

/-- Auxiliary truncation `h(s) = √(1 - s²)³` for `|s| ≤ 1` and `0` for `|s| > 1`. -/
noncomputable def minkowskiAuxH (s : ℝ) : ℝ := if |s| ≤ 1 then √(1 - s ^ 2) ^ 3 else 0

lemma minkowskiAuxH_def (s : ℝ) : minkowskiAuxH s = if |s| ≤ 1 then √(1 - s ^ 2) ^ 3 else 0 := rfl

/-- Evaluation of `minkowskiAuxH s` when `|s| ≤ 1`. -/
theorem minkowskiAuxH_of_abs_le {s : ℝ} (hs : |s| ≤ 1) :
    minkowskiAuxH s = √(1 - s ^ 2) ^ 3 := by simp [minkowskiAuxH, hs]

/-- Vanishing of `minkowskiAuxH s` when `1 < |s|`. -/
theorem minkowskiAuxH_of_one_lt_abs {s : ℝ} (hs : 1 < |s|) :
    minkowskiAuxH s = 0 := by simp [minkowskiAuxH, hs.not_ge]

private lemma minkowskiAuxH_eq_sqrt_pow (s : ℝ) : minkowskiAuxH s = √(1 - s ^ 2) ^ 3 := by
  by_cases hs : |s| ≤ 1
  · exact minkowskiAuxH_of_abs_le hs
  · push Not at hs
    have hsq : 1 < s ^ 2 := by
      simpa [sq_abs] using pow_lt_pow_left₀ hs zero_le_one (by norm_num : 2 ≠ 0)
    rw [minkowskiAuxH_of_one_lt_abs hs, Real.sqrt_eq_zero_of_nonpos (by linarith)]; norm_num

@[simp, grind =] lemma minkowskiAuxH_zero : minkowskiAuxH 0 = 1 := by simp [minkowskiAuxH]

/-- Global continuity of the auxiliary truncation `minkowskiAuxH`. -/
theorem continuous_minkowskiAuxH : Continuous minkowskiAuxH := by
  rw [funext minkowskiAuxH_eq_sqrt_pow]; exact (Continuous.sqrt (by fun_prop)).pow 3

/-- Global nonnegativity `0 ≤ minkowskiAuxH s`. -/
theorem minkowskiAuxH_nonneg (s : ℝ) : 0 ≤ minkowskiAuxH s := by
  rw [minkowskiAuxH_eq_sqrt_pow]; positivity

/-- Global upper bound `minkowskiAuxH s ≤ 1`. -/
theorem minkowskiAuxH_le_one (s : ℝ) : minkowskiAuxH s ≤ 1 := by
  rw [minkowskiAuxH_eq_sqrt_pow]
  have hle : √(1 - s ^ 2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (sub_le_self (1 : ℝ) (sq_nonneg s))
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 3).trans_eq (one_pow 3)

/-- Lower bound `ρ³ ≤ minkowskiAuxH s` whenever `0 ≤ ρ` and `s² ≤ 1 - ρ²`. -/
theorem pow_three_le_minkowskiAuxH {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : s ^ 2 ≤ 1 - ρ ^ 2) :
    ρ ^ 3 ≤ minkowskiAuxH s := by
  rw [minkowskiAuxH_eq_sqrt_pow]
  exact pow_le_pow_left₀ hρ ((Real.sqrt_sq hρ).symm.trans_le (Real.sqrt_le_sqrt (by linarith))) 3

/-! ### 3. Mixed Boundary Value Problems and Semipositone Hypotheses -/

/-- Classical solution of the one-dimensional Minkowski mixed boundary value problem
`-(φ(u'))' = f(t, u(t))` on `(0, 1)` with `u'(0) = 0 = u(1)`, values `u(t) ∈ [0, 1)`, and
strictly sub-unit slope `‖u'‖_∞² ≤ 1 - ρ²` for some `ρ ∈ (0, 1)`. -/
def IsMinkowskiMixedSol (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u (Icc 0 1) ∧ ContDiffOn ℝ 2 u (Ioo 0 1) ∧ (∀ t ∈ Icc 0 1, u t ∈ Ico 0 1) ∧
    (∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc 0 1, derivWithin u (Icc 0 1) t ^ 2 ≤ 1 - ρ ^ 2) ∧
    (∀ t ∈ Ioo 0 1, -deriv (fun s ↦ minkowskiPhi (deriv u s)) t = f t (u t)) ∧
    derivWithin u (Icc 0 1) 0 = 0 ∧ u 1 = 0

lemma isMinkowskiMixedSol_def (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsMinkowskiMixedSol f u = (ContDiffOn ℝ 1 u (Icc 0 1) ∧ ContDiffOn ℝ 2 u (Ioo 0 1) ∧
      (∀ t ∈ Icc 0 1, u t ∈ Ico 0 1) ∧
      (∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc 0 1, derivWithin u (Icc 0 1) t ^ 2 ≤ 1 - ρ ^ 2) ∧
      (∀ t ∈ Ioo 0 1, -deriv (fun s ↦ minkowskiPhi (deriv u s)) t = f t (u t)) ∧
      derivWithin u (Icc 0 1) 0 = 0 ∧ u 1 = 0) := rfl

lemma isMinkowskiMixedSol_iff {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} :
    IsMinkowskiMixedSol f u ↔ ContDiffOn ℝ 1 u (Icc 0 1) ∧ ContDiffOn ℝ 2 u (Ioo 0 1) ∧
      (∀ t ∈ Icc 0 1, u t ∈ Ico 0 1) ∧
      (∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc 0 1, derivWithin u (Icc 0 1) t ^ 2 ≤ 1 - ρ ^ 2) ∧
      (∀ t ∈ Ioo 0 1, -deriv (fun s ↦ minkowskiPhi (deriv u s)) t = f t (u t)) ∧
      derivWithin u (Icc 0 1) 0 = 0 ∧ u 1 = 0 := Iff.rfl

/-- Positive classical solution of the Minkowski mixed boundary value problem. -/
def IsPositiveMinkowskiMixedSol (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  IsMinkowskiMixedSol f u ∧ ∀ t ∈ Ioo 0 1, 0 < u t

lemma isPositiveMinkowskiMixedSol_def (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsPositiveMinkowskiMixedSol f u = (IsMinkowskiMixedSol f u ∧ ∀ t ∈ Ioo 0 1, 0 < u t) := rfl
lemma isPositiveMinkowskiMixedSol_iff {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} :
    IsPositiveMinkowskiMixedSol f u ↔ IsMinkowskiMixedSol f u ∧ ∀ t ∈ Ioo 0 1, 0 < u t := Iff.rfl

/-- Classical solution of the truncated auxiliary mixed boundary value problem
`-u''(t) = f(t, u(t)) h(u'(t))` on `(0, 1)` with `u'(0) = 0 = u(1)` and values `u(t) ∈ [0, 1)`. -/
def IsAuxMixedSol (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u (Icc 0 1) ∧ ContDiffOn ℝ 2 u (Ioo 0 1) ∧ (∀ t ∈ Icc 0 1, u t ∈ Ico 0 1) ∧
    (∀ t ∈ Ioo 0 1, -deriv (deriv u) t = f t (u t) * minkowskiAuxH (deriv u t)) ∧
    derivWithin u (Icc 0 1) 0 = 0 ∧ u 1 = 0

lemma isAuxMixedSol_def (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsAuxMixedSol f u = (ContDiffOn ℝ 1 u (Icc 0 1) ∧ ContDiffOn ℝ 2 u (Ioo 0 1) ∧
      (∀ t ∈ Icc 0 1, u t ∈ Ico 0 1) ∧
      (∀ t ∈ Ioo 0 1, -deriv (deriv u) t = f t (u t) * minkowskiAuxH (deriv u t)) ∧
      derivWithin u (Icc 0 1) 0 = 0 ∧ u 1 = 0) := rfl
lemma isAuxMixedSol_iff {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} :
    IsAuxMixedSol f u ↔ ContDiffOn ℝ 1 u (Icc 0 1) ∧ ContDiffOn ℝ 2 u (Ioo 0 1) ∧
      (∀ t ∈ Icc 0 1, u t ∈ Ico 0 1) ∧
      (∀ t ∈ Ioo 0 1, -deriv (deriv u) t = f t (u t) * minkowskiAuxH (deriv u t)) ∧
      derivWithin u (Icc 0 1) 0 = 0 ∧ u 1 = 0 := Iff.rfl

/-- Positive classical solution of the truncated auxiliary mixed boundary value problem. -/
def IsPositiveAuxMixedSol (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  IsAuxMixedSol f u ∧ ∀ t ∈ Ioo 0 1, 0 < u t

lemma isPositiveAuxMixedSol_def (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsPositiveAuxMixedSol f u = (IsAuxMixedSol f u ∧ ∀ t ∈ Ioo 0 1, 0 < u t) := rfl
lemma isPositiveAuxMixedSol_iff {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} :
    IsPositiveAuxMixedSol f u ↔ IsAuxMixedSol f u ∧ ∀ t ∈ Ioo 0 1, 0 < u t := Iff.rfl

/-- Nonnegative continuous weight function on `[0, 1]` that does not vanish identically. -/
def IsNonzeroContinuousWeight (b : ℝ → ℝ) : Prop :=
  ContinuousOn b (Icc 0 1) ∧ (∀ t ∈ Icc 0 1, 0 ≤ b t) ∧ ∃ t ∈ Icc 0 1, b t ≠ 0

lemma isNonzeroContinuousWeight_def (b : ℝ → ℝ) :
    IsNonzeroContinuousWeight b =
      (ContinuousOn b (Icc 0 1) ∧ (∀ t ∈ Icc 0 1, 0 ≤ b t) ∧ ∃ t ∈ Icc 0 1, b t ≠ 0) := rfl
lemma isNonzeroContinuousWeight_iff {b : ℝ → ℝ} :
    IsNonzeroContinuousWeight b ↔
      ContinuousOn b (Icc 0 1) ∧ (∀ t ∈ Icc 0 1, 0 ≤ b t) ∧ ∃ t ∈ Icc 0 1, b t ≠ 0 := Iff.rfl

/-- Standing semipositone nonlinearity condition: `f` is continuous on `[0, 1] × [0, 1)` with
`f(t, 0) = 0`, and `β ≥ 0` is continuous on `[0, 1]` with `f(t, u) ≥ -β(t) u`. -/
def IsSemipositoneNonlinearity (f : ℝ → ℝ → ℝ) (β : ℝ → ℝ) : Prop :=
  ContinuousOn f.uncurry (Icc 0 1 ×ˢ Ico 0 1) ∧ (∀ t ∈ Icc 0 1, f t 0 = 0) ∧
    ContinuousOn β (Icc 0 1) ∧ (∀ t ∈ Icc 0 1, 0 ≤ β t) ∧
    ∀ t ∈ Icc 0 1, ∀ u ∈ Ico 0 1, -β t * u ≤ f t u

lemma isSemipositoneNonlinearity_def (f : ℝ → ℝ → ℝ) (β : ℝ → ℝ) :
    IsSemipositoneNonlinearity f β = (ContinuousOn f.uncurry (Icc 0 1 ×ˢ Ico 0 1) ∧
      (∀ t ∈ Icc 0 1, f t 0 = 0) ∧ ContinuousOn β (Icc 0 1) ∧ (∀ t ∈ Icc 0 1, 0 ≤ β t) ∧
      ∀ t ∈ Icc 0 1, ∀ u ∈ Ico 0 1, -β t * u ≤ f t u) := rfl
lemma isSemipositoneNonlinearity_iff {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ} :
    IsSemipositoneNonlinearity f β ↔ ContinuousOn f.uncurry (Icc 0 1 ×ˢ Ico 0 1) ∧
      (∀ t ∈ Icc 0 1, f t 0 = 0) ∧ ContinuousOn β (Icc 0 1) ∧ (∀ t ∈ Icc 0 1, 0 ≤ β t) ∧
      ∀ t ∈ Icc 0 1, ∀ u ∈ Ico 0 1, -β t * u ≤ f t u := Iff.rfl

/-- Lower linear comparison `b₀(t) u ≤ f(t, u)` near `u = 0` (`u ∈ [0, 1)` with `u ≤ σ`). -/
def HasOriginSuperlinearBound (f : ℝ → ℝ → ℝ) (σ : ℝ) (b₀ : ℝ → ℝ) : Prop :=
  0 < σ ∧ IsNonzeroContinuousWeight b₀ ∧ ∀ t ∈ Icc 0 1, ∀ u ∈ Ico 0 1, u ≤ σ → b₀ t * u ≤ f t u

lemma hasOriginSuperlinearBound_def (f : ℝ → ℝ → ℝ) (σ : ℝ) (b₀ : ℝ → ℝ) :
    HasOriginSuperlinearBound f σ b₀ = (0 < σ ∧ IsNonzeroContinuousWeight b₀ ∧
      ∀ t ∈ Icc 0 1, ∀ u ∈ Ico 0 1, u ≤ σ → b₀ t * u ≤ f t u) := rfl
lemma hasOriginSuperlinearBound_iff {f : ℝ → ℝ → ℝ} {σ : ℝ} {b₀ : ℝ → ℝ} :
    HasOriginSuperlinearBound f σ b₀ ↔ 0 < σ ∧ IsNonzeroContinuousWeight b₀ ∧
      ∀ t ∈ Icc 0 1, ∀ u ∈ Ico 0 1, u ≤ σ → b₀ t * u ≤ f t u := Iff.rfl

/-- Upper Minkowski-flux comparison `f(t, u) ≤ b₁(t) φ(u)` near `u = 1` (`u ∈ [γ, 1)`). -/
def HasUnitSublinearBound (f : ℝ → ℝ → ℝ) (γ : ℝ) (b₁ : ℝ → ℝ) : Prop :=
  γ ∈ Ioo (0 : ℝ) 1 ∧ IsNonzeroContinuousWeight b₁ ∧
    ∀ t ∈ Icc 0 1, ∀ u ∈ Ico γ 1, f t u ≤ b₁ t * minkowskiPhi u

lemma hasUnitSublinearBound_def (f : ℝ → ℝ → ℝ) (γ : ℝ) (b₁ : ℝ → ℝ) :
    HasUnitSublinearBound f γ b₁ = (γ ∈ Ioo (0 : ℝ) 1 ∧ IsNonzeroContinuousWeight b₁ ∧
      ∀ t ∈ Icc 0 1, ∀ u ∈ Ico γ 1, f t u ≤ b₁ t * minkowskiPhi u) := rfl
lemma hasUnitSublinearBound_iff {f : ℝ → ℝ → ℝ} {γ : ℝ} {b₁ : ℝ → ℝ} :
    HasUnitSublinearBound f γ b₁ ↔ γ ∈ Ioo (0 : ℝ) 1 ∧ IsNonzeroContinuousWeight b₁ ∧
      ∀ t ∈ Icc 0 1, ∀ u ∈ Ico γ 1, f t u ≤ b₁ t * minkowskiPhi u := Iff.rfl

/-- Upper linear comparison `f(t, u) ≤ b₂(t) u` near `u = 0` (`u ∈ [0, 1)` with `u ≤ σ`). -/
def HasOriginSublinearBound (f : ℝ → ℝ → ℝ) (σ : ℝ) (b₂ : ℝ → ℝ) : Prop :=
  0 < σ ∧ IsNonzeroContinuousWeight b₂ ∧ ∀ t ∈ Icc 0 1, ∀ u ∈ Ico 0 1, u ≤ σ → f t u ≤ b₂ t * u

lemma hasOriginSublinearBound_def (f : ℝ → ℝ → ℝ) (σ : ℝ) (b₂ : ℝ → ℝ) :
    HasOriginSublinearBound f σ b₂ = (0 < σ ∧ IsNonzeroContinuousWeight b₂ ∧
      ∀ t ∈ Icc 0 1, ∀ u ∈ Ico 0 1, u ≤ σ → f t u ≤ b₂ t * u) := rfl
lemma hasOriginSublinearBound_iff {f : ℝ → ℝ → ℝ} {σ : ℝ} {b₂ : ℝ → ℝ} :
    HasOriginSublinearBound f σ b₂ ↔ 0 < σ ∧ IsNonzeroContinuousWeight b₂ ∧
      ∀ t ∈ Icc 0 1, ∀ u ∈ Ico 0 1, u ≤ σ → f t u ≤ b₂ t * u := Iff.rfl

/-- Lower Minkowski-flux comparison `b₃(t) φ(u) ≤ f(t, u)` near `u = 1` (`u ∈ [γ, 1)`). -/
def HasUnitSuperlinearBound (f : ℝ → ℝ → ℝ) (γ : ℝ) (b₃ : ℝ → ℝ) : Prop :=
  γ ∈ Ioo (0 : ℝ) 1 ∧ IsNonzeroContinuousWeight b₃ ∧
    ∀ t ∈ Icc 0 1, ∀ u ∈ Ico γ 1, b₃ t * minkowskiPhi u ≤ f t u

lemma hasUnitSuperlinearBound_def (f : ℝ → ℝ → ℝ) (γ : ℝ) (b₃ : ℝ → ℝ) :
    HasUnitSuperlinearBound f γ b₃ = (γ ∈ Ioo (0 : ℝ) 1 ∧ IsNonzeroContinuousWeight b₃ ∧
      ∀ t ∈ Icc 0 1, ∀ u ∈ Ico γ 1, b₃ t * minkowskiPhi u ≤ f t u) := rfl
lemma hasUnitSuperlinearBound_iff {f : ℝ → ℝ → ℝ} {γ : ℝ} {b₃ : ℝ → ℝ} :
    HasUnitSuperlinearBound f γ b₃ ↔ γ ∈ Ioo (0 : ℝ) 1 ∧ IsNonzeroContinuousWeight b₃ ∧
      ∀ t ∈ Icc 0 1, ∀ u ∈ Ico γ 1, b₃ t * minkowskiPhi u ≤ f t u := Iff.rfl

/-! ### 4. Equivalence of Mixed BVPs and A Priori Bounds -/

private lemma hasDerivAt_deriv_of_contDiffOn_two {u : ℝ → ℝ} {t : ℝ}
    (hu2 : ContDiffOn ℝ 2 u (Ioo 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv u) (deriv (deriv u) t) t :=
  ((((hu2.deriv_of_isOpen (m := 1) isOpen_Ioo (by norm_num)).differentiableOn
    one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt)

private lemma hasDerivAt_minkowskiPhi_deriv {u : ℝ → ℝ} {t : ℝ}
    (hu2 : ContDiffOn ℝ 2 u (Ioo 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) (hd : |deriv u t| < 1) :
    HasDerivAt (fun s ↦ minkowskiPhi (deriv u s))
      (deriv (deriv u) t / minkowskiAuxH (deriv u t)) t := by
  refine ((hasDerivAt_minkowskiPhi hd).comp t
    (hasDerivAt_deriv_of_contDiffOn_two hu2 ht)).congr_deriv ?_
  rw [minkowskiAuxH_of_abs_le hd.le, inv_mul_eq_div]

private lemma neg_deriv_minkowskiPhi_iff {u : ℝ → ℝ} {ρ t rhs : ℝ}
    (hu2 : ContDiffOn ℝ 2 u (Ioo 0 1)) (hρ : 0 < ρ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hsq : derivWithin u (Icc 0 1) t ^ 2 ≤ 1 - ρ ^ 2) :
    -deriv (fun s ↦ minkowskiPhi (deriv u s)) t = rhs ↔
      -deriv (deriv u) t = rhs * minkowskiAuxH (deriv u t) := by
  have hd_sq : deriv u t ^ 2 ≤ 1 - ρ ^ 2 := by
    rwa [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have hd_abs : |deriv u t| < 1 := sq_lt_one_iff_abs.mp (by have := sq_pos_of_pos hρ; linarith)
  have haux_ne : minkowskiAuxH (deriv u t) ≠ 0 :=
    (lt_of_lt_of_le (pow_pos hρ 3) (pow_three_le_minkowskiAuxH hρ.le hd_sq)).ne'
  rw [(hasDerivAt_minkowskiPhi_deriv hu2 ht hd_abs).deriv, ← neg_div, div_eq_iff haux_ne]

private lemma continuousOn_comp_sol {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Icc 0 1 ×ˢ Ico 0 1))
    (hu1 : ContDiffOn ℝ 1 u (Icc 0 1)) (hu_mem : ∀ t ∈ Icc 0 1, u t ∈ Ico 0 1) :
    ContinuousOn (fun s ↦ f s (u s)) (Icc 0 1) :=
  hf.comp (continuousOn_id.prodMk hu1.continuousOn) fun s hs ↦ ⟨hs, hu_mem s hs⟩

private lemma exists_mem_Ioo_neg_eq_derivWithin_mul {u : ℝ → ℝ} {t : ℝ}
    (hu1 : ContDiffOn ℝ 1 u (Icc 0 1)) (hu_one : u 1 = 0) (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ c ∈ Ioo (0 : ℝ) 1, -u t = derivWithin u (Icc 0 1) c * (1 - t) := by
  have hcont : ContinuousOn u (Icc t 1) := hu1.continuousOn.mono (Icc_subset_Icc_left ht.1)
  have hdiff : DifferentiableOn ℝ u (Ioo t 1) := fun s hs ↦
    ((hu1.differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds (ht.1.trans_lt hs.1) hs.2)).differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope u ht.2 hcont hdiff
  have hc_Ioo : c ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.trans_lt hc.1, hc.2⟩
  rw [hu_one, zero_sub, eq_div_iff (sub_pos.mpr ht.2).ne',
    ← derivWithin_of_mem_nhds (Icc_mem_nhds hc_Ioo.1 hc_Ioo.2)] at hslope
  exact ⟨c, hc_Ioo, hslope.symm⟩

private lemma derivWithin_eq_on_subinterval {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hf : ContinuousOn f.uncurry (Icc 0 1 ×ˢ Ico 0 1)) (hu : IsAuxMixedSol f u)
    (ht : t ∈ Icc (0 : ℝ) 1) (hsub : ∀ s ∈ Icc 0 t, |derivWithin u (Icc 0 1) s| < 1) :
    derivWithin u (Icc 0 1) t = -minkowskiPhiInv (∫ s in (0 : ℝ)..t, f s (u s)) := by
  rcases hu with ⟨hu1, hu2, hu_mem, heq, hu0, -⟩
  set v : ℝ → ℝ := derivWithin u (Icc 0 1)
  have hv_cont : ContinuousOn v (Icc 0 1) :=
    hu1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hw_cont : ContinuousOn (fun s ↦ minkowskiPhi (v s)) (Icc 0 t) :=
    continuousOn_minkowskiPhi.comp (hv_cont.mono (Icc_subset_Icc_right ht.2)) fun s hs ↦
      abs_lt.mp (hsub s hs)
  have hw_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r ↦ minkowskiPhi (v r)) (-f s (u s)) s := by
    intro s hs
    have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hv_eq : v =ᶠ[𝓝 s] deriv u := by
      filter_upwards [Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2] with r hr
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
    have hd_abs : |deriv u s| < 1 := by
      rw [← hv_eq.self_of_nhds]; exact hsub s ⟨hs.1.le, hs.2.le⟩
    have haux_pos : 0 < minkowskiAuxH (deriv u s) := by
      rw [minkowskiAuxH_of_abs_le hd_abs.le]
      have hsqrt : 0 < √(1 - deriv u s ^ 2) :=
        Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt_one_iff_abs.mpr hd_abs))
      positivity
    refine ((hasDerivAt_minkowskiPhi_deriv hu2 hs_Ioo hd_abs).congr_of_eventuallyEq
      (hv_eq.fun_comp minkowskiPhi)).congr_deriv ?_
    have hode := heq s hs_Ioo
    rw [div_eq_iff haux_pos.ne']; linarith
  have hg_cont : ContinuousOn (fun s ↦ -f s (u s)) (Icc 0 t) :=
    ((continuousOn_comp_sol hf hu1 hu_mem).neg).mono (Icc_subset_Icc_right ht.2)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hw_cont hw_deriv
    (hg_cont.intervalIntegrable_of_Icc ht.1)
  have hphi_t : minkowskiPhi (v t) = -∫ s in (0 : ℝ)..t, f s (u s) := by
    rw [intervalIntegral.integral_neg] at hint; simpa [v, hu0] using hint.symm
  rw [(minkowskiPhiInv_minkowskiPhi (hsub t ⟨ht.1, le_rfl⟩)).symm, hphi_t, minkowskiPhiInv_neg]

/-- Every classical solution of the truncated auxiliary problem satisfies `|u'(t)| < 1` across
`[0, 1]` whenever `f` is continuous on `[0, 1] × [0, 1)`. -/
theorem IsAuxMixedSol.abs_derivWithin_lt_one {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hu : IsAuxMixedSol f u) (hf : ContinuousOn f.uncurry (Icc 0 1 ×ˢ Ico 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |derivWithin u (Icc 0 1) t| < 1 := by
  by_contra hnot; push Not at hnot
  set v : ℝ → ℝ := derivWithin u (Icc 0 1)
  have hv_cont : ContinuousOn v (Icc 0 1) :=
    hu.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  set S : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | 1 ≤ |v s|}
  have hS_ne : S.Nonempty := ⟨t, ht, hnot⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ (hs : _ ∈ S) ↦ hs.1.1⟩
  set t₀ : ℝ := sInf S
  have ht₀_cl : t₀ ∈ closure S := csInf_mem_closure hS_ne hS_bdd
  have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) 1 :=
    closure_minimal (fun _ (hs : _ ∈ S) ↦ hs.1) isClosed_Icc ht₀_cl
  have hne : (𝓝[S] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht₀_cl
  have htend_abs : Tendsto (fun s ↦ |v s|) (𝓝[S] t₀) (𝓝 |v t₀|) :=
    ((hv_cont.abs) t₀ ht₀_Icc).mono fun _ hs ↦ hs.1
  have hge_one : 1 ≤ |v t₀| :=
    ge_of_tendsto htend_abs (eventually_nhdsWithin_of_forall fun _ hs ↦ hs.2)
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_Icc.1 fun h0 ↦ by
    have hv0 : v 0 = 0 := hu.2.2.2.2.1
    rw [← h0, hv0, abs_zero] at hge_one; linarith
  have hlt_before : ∀ s ∈ Ico 0 t₀, |v s| < 1 := fun s hs ↦ lt_of_not_ge fun hge ↦
    hs.2.not_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₀_Icc.2⟩, hge⟩)
  have hg_int : IntegrableOn (fun s ↦ f s (u s)) [[0, 1]] volume := by
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact (continuousOn_comp_sol hf hu.1 hu.2.2.1).integrableOn_Icc
  have hprim_cont : ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, f s (u s)) (Icc 0 1) := by
    simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
      intervalIntegral.continuousOn_primitive_interval hg_int
  set F : ℝ → ℝ := fun r ↦ -minkowskiPhiInv (∫ s in (0 : ℝ)..r, f s (u s))
  have hF_cont : ContinuousOn F (Icc 0 1) :=
    (continuous_minkowskiPhiInv.neg).comp_continuousOn hprim_cont
  have heq_Ico : EqOn v F (Ico 0 t₀) := fun r hr ↦
    derivWithin_eq_on_subinterval hf hu ⟨hr.1, hr.2.le.trans ht₀_Icc.2⟩ fun s hs ↦
      hlt_before s ⟨hs.1, hs.2.trans_lt hr.2⟩
  have ht₀_cl_Ico : t₀ ∈ closure (Ico 0 t₀) := by
    rw [closure_Ico ht₀_pos.ne]; exact ⟨ht₀_pos.le, le_rfl⟩
  have hne_Ico : (𝓝[Ico 0 t₀] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht₀_cl_Ico
  have hsub_Ico : Ico 0 t₀ ⊆ Icc (0 : ℝ) 1 := fun _ hs ↦ ⟨hs.1, hs.2.le.trans ht₀_Icc.2⟩
  have hvt₀_eq : v t₀ = F t₀ := tendsto_nhds_unique ((hv_cont t₀ ht₀_Icc).mono hsub_Ico)
    (((hF_cont t₀ ht₀_Icc).mono hsub_Ico).congr'
      (eventually_nhdsWithin_of_forall fun r hr ↦ (heq_Ico hr).symm))
  have hlt_one : |v t₀| < 1 := by
    rw [hvt₀_eq]; simpa [F] using abs_minkowskiPhiInv_lt_one (∫ s in (0 : ℝ)..t₀, f s (u s))
  linarith

/-- Equivalence between the Minkowski mixed BVP and the truncated auxiliary mixed BVP under
continuity of `f` on `[0, 1] × [0, 1)`. -/
theorem isMinkowskiMixedSol_iff_isAuxMixedSol_of_continuousOn {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Icc 0 1 ×ˢ Ico 0 1)) :
    IsMinkowskiMixedSol f u ↔ IsAuxMixedSol f u := by
  constructor
  · rintro ⟨hu1, hu2, hu_mem, ⟨ρ, hρ, hsq⟩, heq, hu0, hu1_val⟩
    refine ⟨hu1, hu2, hu_mem, fun t ht ↦ ?_, hu0, hu1_val⟩
    exact (neg_deriv_minkowskiPhi_iff hu2 hρ.1 ht (hsq t ⟨ht.1.le, ht.2.le⟩)).mp (heq t ht)
  · intro hu
    have hv_cont : ContinuousOn (fun t ↦ |derivWithin u (Icc 0 1) t|) (Icc 0 1) :=
      (hu.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).abs
    obtain ⟨t_max, ht_max, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hv_cont
    let M : ℝ := |derivWithin u (Icc 0 1) t_max|
    have hM_lt : M < 1 := hu.abs_derivWithin_lt_one hf ht_max
    have hpos_M : 0 < 1 - M ^ 2 :=
      sub_pos.mpr (sq_lt_one_iff_abs.mpr (by rwa [abs_of_nonneg (abs_nonneg _)]))
    let ρ : ℝ := √(1 - M ^ 2) / 2
    have hsqrt_pos : 0 < √(1 - M ^ 2) := Real.sqrt_pos.mpr hpos_M
    have hsqrt_le : √(1 - M ^ 2) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (sub_le_self (1 : ℝ) (sq_nonneg M))
    have hρ_mem : ρ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, show √(1 - M ^ 2) / 2 < 1 by linarith⟩
    have hρ_sq : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin u (Icc 0 1) t ^ 2 ≤ 1 - ρ ^ 2 := by
      intro t ht
      have hsq_M : derivWithin u (Icc 0 1) t ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hmax ht) 2
      have hρ2 : ρ ^ 2 = (1 - M ^ 2) / 4 := by
        dsimp [ρ]; rw [div_pow, Real.sq_sqrt hpos_M.le]; norm_num
      linarith
    rcases hu with ⟨hu1, hu2, hu_mem, heq, hu0, hu1_val⟩
    refine ⟨hu1, hu2, hu_mem, ⟨ρ, hρ_mem, hρ_sq⟩, fun t ht ↦ ?_, hu0, hu1_val⟩
    exact (neg_deriv_minkowskiPhi_iff hu2 hρ_mem.1 ht (hρ_sq t ⟨ht.1.le, ht.2.le⟩)).mpr (heq t ht)

/-- Equivalence between the Minkowski mixed BVP and the truncated auxiliary mixed BVP under the
semipositone nonlinearity hypothesis. -/
theorem isMinkowskiMixedSol_iff_isAuxMixedSol {f : ℝ → ℝ → ℝ} {β u : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) : IsMinkowskiMixedSol f u ↔ IsAuxMixedSol f u :=
  isMinkowskiMixedSol_iff_isAuxMixedSol_of_continuousOn hf.1

/-- Equivalence between positive solutions of the Minkowski mixed BVP and positive solutions of the
truncated auxiliary mixed BVP under continuity of `f`. -/
theorem isPositiveMinkowskiMixedSol_iff_isPositiveAuxMixedSol_of_continuousOn
    {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} (hf : ContinuousOn f.uncurry (Icc 0 1 ×ˢ Ico 0 1)) :
    IsPositiveMinkowskiMixedSol f u ↔ IsPositiveAuxMixedSol f u :=
  and_congr_left' (isMinkowskiMixedSol_iff_isAuxMixedSol_of_continuousOn hf)

/-- Equivalence between positive solutions of the Minkowski mixed BVP and positive solutions of the
truncated auxiliary mixed BVP under the semipositone nonlinearity hypothesis. -/
theorem isPositiveMinkowskiMixedSol_iff_isPositiveAuxMixedSol {f : ℝ → ℝ → ℝ} {β u : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) :
    IsPositiveMinkowskiMixedSol f u ↔ IsPositiveAuxMixedSol f u :=
  isPositiveMinkowskiMixedSol_iff_isPositiveAuxMixedSol_of_continuousOn hf.1

/-- Exact integrated derivative representation `u'(t) = -φ⁻¹(∫₀ᵗ f(s, u(s)) ds)` for any classical
solution of the Minkowski mixed BVP. -/
theorem IsMinkowskiMixedSol.derivWithin_eq {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hu : IsMinkowskiMixedSol f u) (hf : ContinuousOn f.uncurry (Icc 0 1 ×ˢ Ico 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin u (Icc 0 1) t = -minkowskiPhiInv (∫ s in (0 : ℝ)..t, f s (u s)) := by
  have hu_aux : IsAuxMixedSol f u :=
    (isMinkowskiMixedSol_iff_isAuxMixedSol_of_continuousOn hf).mp hu
  exact derivWithin_eq_on_subinterval hf hu_aux ht fun s hs ↦
    hu_aux.abs_derivWithin_lt_one hf ⟨hs.1, hs.2.trans ht.2⟩

/-- Strict amplitude bound `u(t) < 1 - t` on `[0, 1)` for any solution of the Minkowski mixed
BVP. -/
theorem IsMinkowskiMixedSol.lt_one_sub {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hu : IsMinkowskiMixedSol f u) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : u t < 1 - t := by
  rcases hu with ⟨hu1, -, -, ⟨ρ, hρ, hsq⟩, -, -, hu1_val⟩
  obtain ⟨c, hc, hslope⟩ := exists_mem_Ioo_neg_eq_derivWithin_mul hu1 hu1_val ht
  have hd_sq : derivWithin u (Icc 0 1) c ^ 2 < 1 := by
    have hle := hsq c ⟨hc.1.le, hc.2.le⟩
    have := sq_pos_of_pos hρ.1; linarith
  have hd_gt : -1 < derivWithin u (Icc 0 1) c := (abs_lt.mp (sq_lt_one_iff_abs.mp hd_sq)).1
  have hmul : -(1 - t) < derivWithin u (Icc 0 1) c * (1 - t) := by
    simpa using mul_lt_mul_of_pos_right hd_gt (sub_pos.mpr ht.2)
  linarith

/-- Non-strict amplitude bound `u(t) ≤ 1 - t` on `[0, 1]` for any solution of the Minkowski mixed
BVP. -/
theorem IsMinkowskiMixedSol.le_one_sub {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hu : IsMinkowskiMixedSol f u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : u t ≤ 1 - t := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simp [hu.2.2.2.2.2.2]
  · exact (hu.lt_one_sub ⟨ht.1, hlt⟩).le

/-- Uniform *a priori* derivative and amplitude bound `κ ∈ (0, 1)` across the homotopy family
`μ ∈ [0, 1]` for auxiliary solutions under the semipositone and unit-sublinear hypotheses. -/
theorem exists_apriori_bound_of_hasUnitSublinearBound {f : ℝ → ℝ → ℝ} {β b₁ : ℝ → ℝ} {γ : ℝ}
    (hf : IsSemipositoneNonlinearity f β) (hb₁ : HasUnitSublinearBound f γ b₁) :
    ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ μ ∈ Icc (0 : ℝ) 1,
      ∀ u, IsAuxMixedSol (fun t x ↦ μ * f t x) u →
        (∀ t ∈ Icc 0 1, |derivWithin u (Icc 0 1) t| ≤ κ) ∧ ∀ t ∈ Icc 0 1, u t ≤ κ := by
  rcases hf with ⟨hf_cont, -, hβ_cont, hβ_nonneg, hf_lower⟩
  rcases hb₁ with ⟨hγ, ⟨hb₁_cont, hb₁_nonneg, -⟩, hf_upper⟩
  obtain ⟨t_β, ht_β, hβ_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hβ_cont
  set Bβ : ℝ := β t_β
  have hBβ_nonneg : 0 ≤ Bβ := hβ_nonneg t_β ht_β
  obtain ⟨t_b, ht_b, hb₁_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hb₁_cont
  set B₁ : ℝ := b₁ t_b
  have hB₁_nonneg : 0 ≤ B₁ := hb₁_nonneg t_b ht_b
  have hK_sub : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) γ ⊆ Icc (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 :=
    prod_mono Subset.rfl fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hγ.2⟩
  obtain ⟨p₀, -, hf_max_K⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr hγ.1.le⟩⟩ (hf_cont.mono hK_sub)
  set M₀ : ℝ := max 0 (f.uncurry p₀)
  have hM₀_nonneg : 0 ≤ M₀ := le_max_left _ _
  have hf_le_all : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Ico (0 : ℝ) 1,
      f s x ≤ M₀ + B₁ * minkowskiPhi x := by
    intro s hs x hx
    rcases le_or_gt x γ with hxγ | hxγ
    · have hle : f s x ≤ M₀ :=
        (hf_max_K (show (s, x) ∈ Icc 0 1 ×ˢ Icc 0 γ from ⟨hs, ⟨hx.1, hxγ⟩⟩)).trans
          (le_max_right 0 (f.uncurry p₀))
      linarith [mul_nonneg hB₁_nonneg (minkowskiPhi_nonneg hx.1)]
    · linarith [hf_upper s hs x ⟨hxγ.le, hx.2⟩,
        mul_le_mul_of_nonneg_right (hb₁_max hs) (minkowskiPhi_nonneg hx.1)]
  set L : ℝ := max Bβ (M₀ + B₁)
  have hL_nonneg : 0 ≤ L := hBβ_nonneg.trans (le_max_left _ _)
  set κ : ℝ := minkowskiPhiInv (L + 1)
  have hκ_pos : 0 < κ := by
    rw [← minkowskiPhiInv_zero]; exact strictMono_minkowskiPhiInv (by linarith)
  refine ⟨κ, ⟨hκ_pos, minkowskiPhiInv_lt_one (L + 1)⟩, fun μ hμ u hu_aux ↦ ?_⟩
  have hμf_cont : ContinuousOn (fun t x ↦ μ * f t x).uncurry (Icc 0 1 ×ˢ Ico 0 1) :=
    continuousOn_const.mul hf_cont
  have hu_mink : IsMinkowskiMixedSol (fun t x ↦ μ * f t x) u :=
    (isMinkowskiMixedSol_iff_isAuxMixedSol_of_continuousOn hμf_cont).mpr hu_aux
  have hderiv_le : ∀ t ∈ Icc (0 : ℝ) 1, |derivWithin u (Icc 0 1) t| ≤ κ := by
    intro t ht
    rw [hu_mink.derivWithin_eq hμf_cont ht, abs_neg, abs_minkowskiPhiInv]
    let I : ℝ := ∫ s in (0 : ℝ)..t, μ * f s (u s)
    have hμf_int : IntervalIntegrable (fun s ↦ μ * f s (u s)) volume 0 t :=
      ((continuousOn_comp_sol hμf_cont hu_aux.1 hu_aux.2.2.1).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hI_lower : -Bβ ≤ I := by
      have hconst_le : ∫ s in (0 : ℝ)..t, (-Bβ) ≤ I := by
        refine intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const hμf_int fun s hs ↦ ?_
        have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
        have hus : u s ∈ Ico (0 : ℝ) 1 := hu_aux.2.2.1 s hs_Icc
        have hfl := hf_lower s hs_Icc (u s) hus
        have hβs : β s * u s ≤ Bβ :=
          (mul_le_mul (hβ_max hs_Icc) hus.2.le hus.1 hBβ_nonneg).trans_eq (mul_one Bβ)
        linarith [mul_le_mul_of_nonneg_left (by linarith : -Bβ ≤ f s (u s)) hμ.1,
          mul_le_of_le_one_left hBβ_nonneg hμ.2]
      have hval : ∫ s in (0 : ℝ)..t, (-Bβ) = -Bβ * t := by simp [mul_comm]
      rw [hval] at hconst_le
      linarith [mul_le_of_le_one_right hBβ_nonneg ht.2]
    have hI_upper : I ≤ M₀ + B₁ := by
      have hmaj_int : IntervalIntegrable (fun s ↦ M₀ + B₁ * minkowskiPhi (1 - s)) volume 0 t :=
        intervalIntegrable_const.add ((intervalIntegrable_minkowskiPhi_one_sub ht).const_mul B₁)
      have hle_maj : I ≤ ∫ s in (0 : ℝ)..t, (M₀ + B₁ * minkowskiPhi (1 - s)) := by
        dsimp only [I]
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
        refine setIntegral_mono_on hμf_int.1 hmaj_int.1 measurableSet_Ioc fun s hs ↦ ?_
        have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hus : u s ∈ Ico (0 : ℝ) 1 := hu_aux.2.2.1 s hs_Icc
        have hphi_le : minkowskiPhi (u s) ≤ minkowskiPhi (1 - s) := by
          rcases eq_or_lt_of_le hs_Icc.2 with rfl | hs_lt
          · simp [hu_aux.2.2.2.2.2]
          · exact strictMonoOn_minkowskiPhi.monotoneOn
              ⟨by linarith [hus.1], hus.2⟩ ⟨by linarith, by linarith [hs.1]⟩
              (hu_mink.le_one_sub hs_Icc)
        have hf_s : f s (u s) ≤ M₀ + B₁ * minkowskiPhi (1 - s) :=
          (hf_le_all s hs_Icc (u s) hus).trans
            (add_le_add_right (mul_le_mul_of_nonneg_left hphi_le hB₁_nonneg) M₀)
        have hmaj_nonneg : 0 ≤ M₀ + B₁ * minkowskiPhi (1 - s) :=
          add_nonneg hM₀_nonneg
            (mul_nonneg hB₁_nonneg (minkowskiPhi_nonneg (by linarith [hs_Icc.2])))
        exact (mul_le_mul_of_nonneg_left hf_s hμ.1).trans (mul_le_of_le_one_left hmaj_nonneg hμ.2)
      have hmaj_eval :
          ∫ s in (0 : ℝ)..t, (M₀ + B₁ * minkowskiPhi (1 - s)) = M₀ * t + B₁ * √(2 * t - t ^ 2) := by
        rw [intervalIntegral.integral_add intervalIntegrable_const
          ((intervalIntegrable_minkowskiPhi_one_sub ht).const_mul B₁),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t M₀,
          intervalIntegral.integral_const_mul, integral_minkowskiPhi_one_sub ht]
      have hsqrt_le : √(2 * t - t ^ 2) ≤ 1 := by
        have h2t : 2 * t - t ^ 2 ≤ 1 := by
          have hid : 2 * t - t ^ 2 = 1 - (1 - t) ^ 2 := by ring
          linarith [sq_nonneg (1 - t)]
        simpa using Real.sqrt_le_sqrt h2t
      rw [hmaj_eval] at hle_maj
      linarith [mul_le_of_le_one_right hM₀_nonneg ht.2, mul_le_of_le_one_right hB₁_nonneg hsqrt_le]
    refine strictMono_minkowskiPhiInv.monotone (abs_le.mpr ?_)
    exact ⟨by linarith [le_max_left Bβ (M₀ + B₁)], by linarith [le_max_right Bβ (M₀ + B₁)]⟩
  refine ⟨hderiv_le, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [hu_aux.2.2.2.2.2]; exact hκ_pos.le
  · obtain ⟨c, hc, hslope⟩ :=
      exists_mem_Ioo_neg_eq_derivWithin_mul hu_aux.1 hu_aux.2.2.2.2.2 ⟨ht.1, hlt⟩
    have hdc_le : -κ ≤ derivWithin u (Icc 0 1) c :=
      (abs_le.mp (hderiv_le c ⟨hc.1.le, hc.2.le⟩)).1
    have h1 : -(κ * (1 - t)) ≤ derivWithin u (Icc 0 1) c * (1 - t) := by
      simpa [neg_mul] using mul_le_mul_of_nonneg_right hdc_le (sub_pos.mpr hlt).le
    linarith [mul_le_of_le_one_right hκ_pos.le (by linarith [ht.1] : 1 - t ≤ 1)]

end Papers.arxiv_2608_05711
