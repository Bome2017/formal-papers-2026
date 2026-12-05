module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J.S. Isneri, Piero Montecchiari,
   "Prescribed–energy connecting orbits for quasilinear conservative systems", arXiv:2606.22031,
   https://arxiv.org/abs/2606.22031, DOI: https://doi.org/10.1016/j.jde.2026.114667. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22031.Profiles
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Momentum Regularity, Weak Euler–Lagrange Equations, and Variational Geometry

Local and global `C¹` invertibility of the conjugate momentum field (`lem:ginvC1` and
`r:regolaritàglobale`), weak Euler–Lagrange equations (`IsWeakEulerLagrangeOn`), potential
sublevel separation `(V_c)` (`IsSublevelSeparated`), compact shells (`separatedShell`),
bounded minimization `(J_c)` (`HasBoundedMinimization`), and `EReal` intervals and limit
filters for `Piero-Renan_2026_.tex`.

## Main declarations

* `Papers.arxiv_2606_22031.momentumFDeriv`,
  `Papers.arxiv_2606_22031.IsQuasilinearProfile.momentumFDerivEquiv`,
  `Papers.arxiv_2606_22031.IsQuasilinearProfile.contDiffOn_momentumInv_compl_zero`,
  `Papers.arxiv_2606_22031.IsQuasilinearProfile.contDiff_momentumInv_of_contDiffOn_Ici`:
  `C¹` regularity.
* `Papers.arxiv_2606_22031.IsWeakEulerLagrangeOn`:
  weak Euler–Lagrange equation `(ϕ(‖q'‖) q')' = ∇V(q)`.
* `Papers.arxiv_2606_22031.sublevel`, `Papers.arxiv_2606_22031.setDist`,
  `Papers.arxiv_2606_22031.IsSublevelSeparated`,
  `Papers.arxiv_2606_22031.separatedShell`, `Papers.arxiv_2606_22031.HasBoundedMinimization`,
  `Papers.arxiv_2606_22031.ae_norm_le_iff_forall_norm_le`: `(V_c)`, shells, and `(J_c)`.
* `Papers.arxiv_2606_22031.openInterval`, `Papers.arxiv_2606_22031.closedInterval`,
  `Papers.arxiv_2606_22031.rightAt`, `Papers.arxiv_2606_22031.leftAt`:
  `EReal` intervals and one-sided endpoint filters.

## Source correspondence

* `\label{lem:ginvC1}`, `\label{R:connectors}`: Sections 2–3.

## Formalization Notes

See `README.md#formalization-notes` regarding the uniqueness remark in
`\label{r:regolaritàglobale}`; the `C¹` regularity upgrade formalized here is unconditional.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2606_22031

/-! ### Section 2.3: Gradient of `x ↦ Φ ‖x‖`, `lem:ginvC1`, and global `C¹` invertibility -/

section MomentumRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasStrictFDerivAt_norm_of_ne_zero {x : E} (hx : x ≠ 0) :
    HasStrictFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : HasStrictFDerivAt (fun y : E ↦ √(‖y‖ ^ 2))
      ((1 / (2 * √(‖x‖ ^ 2))) • (2 • innerSL ℝ x)) x :=
    (Real.hasStrictDerivAt_sqrt (pow_ne_zero 2 hx_pos.ne')).comp_hasStrictFDerivAt x
      (hasStrictFDerivAt_norm_sq x)
  have hfun : (fun y : E ↦ √(‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ := by
    ext y; exact Real.sqrt_sq (norm_nonneg y)
  have hder : (1 / (2 * √(‖x‖ ^ 2))) • (2 • innerSL ℝ x) = ‖x‖⁻¹ • innerSL ℝ x := by
    rw [Real.sqrt_sq hx_pos.le]; ext v; simp; field_simp [hx_pos.ne']
  rwa [hfun, hder] at h1

/-- Fréchet derivative operator of `momentumField ϕ` at `x ≠ 0`. -/
def momentumFDeriv (ϕ : ℝ → ℝ) (x : E) : E →L[ℝ] E :=
  ϕ ‖x‖ • ContinuousLinearMap.id ℝ E + (deriv ϕ ‖x‖ / ‖x‖) • (innerSL ℝ x).smulRight x
theorem momentumFDeriv_def (ϕ : ℝ → ℝ) (x : E) :
    momentumFDeriv ϕ x =
      ϕ ‖x‖ • ContinuousLinearMap.id ℝ E + (deriv ϕ ‖x‖ / ‖x‖) • (innerSL ℝ x).smulRight x := rfl
@[simp, grind =]
theorem momentumFDeriv_apply (ϕ : ℝ → ℝ) (x v : E) :
    momentumFDeriv ϕ x v = ϕ ‖x‖ • v + (deriv ϕ ‖x‖ / ‖x‖ * ⟪x, v⟫_ℝ) • x := by
  simp [momentumFDeriv_def, mul_smul]

/-- Explicit Sherman–Morrison inverse operator of `momentumFDeriv ϕ x` for `x ≠ 0`. -/
def momentumFDerivInv (ϕ : ℝ → ℝ) (x : E) : E →L[ℝ] E :=
  (ϕ ‖x‖)⁻¹ • ContinuousLinearMap.id ℝ E -
    (deriv ϕ ‖x‖ / (‖x‖ * ϕ ‖x‖ * deriv (fun r ↦ ϕ r * r) ‖x‖)) • (innerSL ℝ x).smulRight x
@[simp]
theorem momentumFDerivInv_apply (ϕ : ℝ → ℝ) (x v : E) :
    momentumFDerivInv ϕ x v =
      (ϕ ‖x‖)⁻¹ • v -
        (deriv ϕ ‖x‖ / (‖x‖ * ϕ ‖x‖ * deriv (fun r ↦ ϕ r * r) ‖x‖) * ⟪x, v⟫_ℝ) • x := by
  simp [momentumFDerivInv, mul_smul]

namespace IsQuasilinearProfile

variable {ϕ : ℝ → ℝ} {ℓ m : ℝ}

/-- Everywhere Fréchet differentiability of `x ↦ Φ ‖x‖` (including at `x = 0`). -/
theorem hasFDerivAt_nFunctionOfDensity_norm (h : IsQuasilinearProfile ϕ ℓ m) (x : E) :
    HasFDerivAt (fun z : E ↦ nFunctionOfDensity ϕ ‖z‖) (innerSL ℝ (momentumField ϕ x)) x := by
  by_cases hx : x = 0
  · subst hx; rw [momentumField_zero, map_zero, hasFDerivAt_iff_tendsto]
    have ht : Tendsto (fun z : E ↦ ‖z‖⁻¹ * |nFunctionOfDensity ϕ ‖z‖|) (𝓝 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds_nhds]; intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.tendsto_nhdsWithin_nhds.1 h.isNFunction.tendsto_div_nhdsWithin_zero ε hε
      refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
      by_cases hz0 : z = 0; · simp [hz0, hε]
      have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      simpa [div_eq_inv_mul, Real.dist_eq, abs_of_nonneg (h.isNFunction.nonneg _)] using
        hδ hpos (by simpa [Real.dist_eq, abs_of_pos hpos] using hz)
    simpa [h.isNFunction.map_zero] using ht
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    refine ((h.isNFunctionDensity.hasDerivAt hx_pos).comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_of_ne_zero hx).hasFDerivAt).congr_fderiv ?_
    ext v; simp [momentumField_def]; field_simp [hx_pos.ne']

theorem hasGradientAt_nFunctionOfDensity_norm [CompleteSpace E]
    (h : IsQuasilinearProfile ϕ ℓ m) (x : E) :
    HasGradientAt (fun z : E ↦ nFunctionOfDensity ϕ ‖z‖) (momentumField ϕ x) x :=
  hasGradientAt_iff_hasFDerivAt.2 (h.hasFDerivAt_nFunctionOfDensity_norm x)

theorem contDiff_nFunctionOfDensity_norm (h : IsQuasilinearProfile ϕ ℓ m) :
    ContDiff ℝ 1 (fun z : E ↦ nFunctionOfDensity ϕ ‖z‖) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (h.hasFDerivAt_nFunctionOfDensity_norm x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun z : E ↦ nFunctionOfDensity ϕ ‖z‖) =
      fun x : E ↦ innerSL ℝ (momentumField ϕ x) from
    funext fun x ↦ (h.hasFDerivAt_nFunctionOfDensity_norm x).fderiv]
  exact (innerSL ℝ).continuous.comp h.continuous_momentumField

theorem hasDerivAt_nFunctionOfDensity_norm_add_smul (h : IsQuasilinearProfile ϕ ℓ m)
    (x v : E) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ nFunctionOfDensity ϕ ‖x + s • v‖)
      ⟪momentumField ϕ (x + τ • v), v⟫_ℝ τ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ x + s • v) v τ := by
    simpa using ((hasDerivAt_id τ).smul_const v).const_add x
  convert (h.hasFDerivAt_nFunctionOfDensity_norm (x + τ • v)).comp_hasDerivAt τ hlin using 1
  · rfl
  · simp

/-- Uniform Mean-Value domination of `|(Φ ‖x + τ • v‖ - Φ ‖x‖) / τ|` for `|τ| ≤ 1`. -/
theorem abs_div_nFunctionOfDensity_norm_add_smul_sub_le (h : IsQuasilinearProfile ϕ ℓ m)
    (x v : E) {τ : ℝ} (hτ1 : |τ| ≤ 1) :
    |(nFunctionOfDensity ϕ ‖x + τ • v‖ - nFunctionOfDensity ϕ ‖x‖) / τ| ≤
      (m * 2 ^ (m - 1) * (nFunctionOfDensity ϕ ‖x‖ + nFunctionOfDensity ϕ ‖v‖) + ϕ 1) * ‖v‖ := by
  let M := (m * 2 ^ (m - 1) * (nFunctionOfDensity ϕ ‖x‖ + nFunctionOfDensity ϕ ‖v‖) + ϕ 1) * ‖v‖
  have hM_nn : 0 ≤ M := mul_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg h.right_pos.le (Real.rpow_pos_of_pos zero_lt_two _).le)
      (add_nonneg (h.isNFunction.nonneg _) (h.isNFunction.nonneg _))) (h.pos zero_lt_one).le)
    (norm_nonneg v)
  by_cases hτ0 : τ = 0; · rw [hτ0, div_zero, abs_zero]; exact hM_nn
  have hbound : ∀ s ∈ Icc (-1 : ℝ) 1, ‖⟪momentumField ϕ (x + s • v), v⟫_ℝ‖ ≤ M := fun s hs ↦ by
    have hconv : nFunctionOfDensity ϕ ‖x + s • v‖ ≤
        2 ^ (m - 1) * (nFunctionOfDensity ϕ ‖x‖ + nFunctionOfDensity ϕ ‖v‖) := by
      simpa using h.nFunctionOfDensity_norm_smul_add_smul_le
        (by norm_num : |(1 : ℝ)| ≤ 1) (abs_le.2 hs) x v
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
      (h.norm_momentumField_le _) (norm_nonneg v)).trans
      (mul_le_mul_of_nonneg_right
        (by have := mul_le_mul_of_nonneg_left hconv h.right_pos.le; linarith) (norm_nonneg v)))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ ↦ nFunctionOfDensity ϕ ‖x + s • v‖)
    (f' := fun s : ℝ ↦ ⟪momentumField ϕ (x + s • v), v⟫_ℝ)
    (s := Icc (-1 : ℝ) 1)
    (fun s _ ↦ (h.hasDerivAt_nFunctionOfDensity_norm_add_smul x v s).hasDerivWithinAt)
    hbound (convex_Icc _ _) (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-1) 1) (abs_le.1 hτ1)
  simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at hmvt
  rwa [abs_div, div_le_iff₀ (abs_pos.2 hτ0)]

theorem contDiffAt_momentumField (h : IsQuasilinearProfile ϕ ℓ m) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (momentumField ϕ : E → E) x :=
  ((h.contDiffAt (norm_pos_iff.2 hx)).comp x (contDiffAt_norm ℝ hx)).smul contDiffAt_id
theorem contDiffOn_momentumField_compl_zero (h : IsQuasilinearProfile ϕ ℓ m) :
    ContDiffOn ℝ 1 (momentumField ϕ : E → E) ({0}ᶜ) :=
  fun _ hx ↦ (h.contDiffAt_momentumField hx).contDiffWithinAt

theorem hasFDerivAt_momentumField (h : IsQuasilinearProfile ϕ ℓ m) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (momentumField ϕ : E → E) (momentumFDeriv ϕ x) x := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hϕ_norm : HasFDerivAt (fun y : E ↦ ϕ ‖y‖) ((deriv ϕ ‖x‖ / ‖x‖) • innerSL ℝ x) x := by
    refine ((h.differentiableAt hx_pos).hasDerivAt.comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_of_ne_zero hx).hasFDerivAt).congr_fderiv ?_
    ext v; simp [div_eq_mul_inv]; ring
  refine (hϕ_norm.smul (hasFDerivAt_id x)).congr_fderiv ?_
  ext v; simp [momentumFDeriv_apply, mul_smul]

theorem hasStrictFDerivAt_momentumField (h : IsQuasilinearProfile ϕ ℓ m) {x : E} (hx : x ≠ 0) :
    HasStrictFDerivAt (momentumField ϕ : E → E) (momentumFDeriv ϕ x) x :=
  (h.contDiffAt_momentumField hx).hasStrictFDerivAt (h.hasFDerivAt_momentumField hx) one_ne_zero

theorem le_inner_momentumFDeriv_self (h : IsQuasilinearProfile ϕ ℓ m) {x : E} (hx : x ≠ 0)
    (v : E) :
    min (ϕ ‖x‖) (deriv (fun r ↦ ϕ r * r) ‖x‖) * ‖v‖ ^ 2 ≤ ⟪momentumFDeriv ϕ x v, v⟫_ℝ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hcs : ⟪x, v⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖v‖ ^ 2 :=
    (sq_le_sq.2 (by rw [abs_mul, abs_norm, abs_norm]; exact abs_real_inner_le_norm x v)).trans_eq
      (mul_pow ‖x‖ ‖v‖ 2)
  rw [momentumFDeriv_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq,
    show deriv ϕ ‖x‖ / ‖x‖ * ⟪x, v⟫_ℝ * ⟪x, v⟫_ℝ = deriv ϕ ‖x‖ / ‖x‖ * ⟪x, v⟫_ℝ ^ 2 by ring]
  rcases le_or_gt 0 (deriv ϕ ‖x‖) with hd | hd
  · have hnn : 0 ≤ deriv ϕ ‖x‖ / ‖x‖ * ⟪x, v⟫_ℝ ^ 2 :=
      mul_nonneg (div_nonneg hd hx_pos.le) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_right (min_le_left (ϕ ‖x‖) (deriv (fun r ↦ ϕ r * r) ‖x‖))
      (sq_nonneg ‖v‖)]
  · have hmul := mul_le_mul_of_nonpos_left hcs (div_nonpos_of_nonpos_of_nonneg hd.le hx_pos.le)
    have hsimp : deriv ϕ ‖x‖ / ‖x‖ * (‖x‖ ^ 2 * ‖v‖ ^ 2) = deriv ϕ ‖x‖ * ‖x‖ * ‖v‖ ^ 2 := by
      field_simp [hx_pos.ne']
    have hm := mul_le_mul_of_nonneg_right (min_le_right (ϕ ‖x‖) (deriv (fun r ↦ ϕ r * r) ‖x‖))
      (sq_nonneg ‖v‖)
    have hsplit : deriv (fun r ↦ ϕ r * r) ‖x‖ * ‖v‖ ^ 2 =
        deriv ϕ ‖x‖ * ‖x‖ * ‖v‖ ^ 2 + ϕ ‖x‖ * ‖v‖ ^ 2 := by rw [h.deriv_mul_self_eq hx_pos]; ring
    linarith

/-- Continuous linear equivalence packaging `momentumFDeriv ϕ x` and its Sherman–Morrison inverse
at `x ≠ 0`. -/
def momentumFDerivEquiv (h : IsQuasilinearProfile ϕ ℓ m) {x : E} (hx : x ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (momentumFDeriv ϕ x) (momentumFDerivInv ϕ x)
    (fun v ↦ by
      have hr := norm_pos_iff.2 hx; have ha := h.pos hr
      have hbd := h.deriv_mul_self_eq hr; have hb' := hbd ▸ (h.deriv_mul_pos hr).ne'
      rw [momentumFDerivInv_apply, momentumFDeriv_apply, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, smul_add, smul_smul, smul_smul,
        inv_mul_cancel₀ ha.ne', one_smul]
      suffices (ϕ ‖x‖)⁻¹ * (deriv ϕ ‖x‖ / ‖x‖ * ⟪x, v⟫_ℝ) =
          deriv ϕ ‖x‖ / (‖x‖ * ϕ ‖x‖ * deriv (fun r ↦ ϕ r * r) ‖x‖) *
            (ϕ ‖x‖ * ⟪x, v⟫_ℝ + deriv ϕ ‖x‖ / ‖x‖ * ⟪x, v⟫_ℝ * ‖x‖ ^ 2) by rw [this]; abel
      rw [hbd]; field_simp [hr.ne', ha.ne', hb']; ring)
    (fun v ↦ by
      have hr := norm_pos_iff.2 hx; have ha := h.pos hr
      have hbd := h.deriv_mul_self_eq hr; have hb' := hbd ▸ (h.deriv_mul_pos hr).ne'
      rw [momentumFDeriv_apply, momentumFDerivInv_apply, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, smul_sub, smul_smul, smul_smul,
        mul_inv_cancel₀ ha.ne', one_smul]
      suffices ϕ ‖x‖ * (deriv ϕ ‖x‖ / (‖x‖ * ϕ ‖x‖ * deriv (fun r ↦ ϕ r * r) ‖x‖) * ⟪x, v⟫_ℝ) =
          deriv ϕ ‖x‖ / ‖x‖ * ((ϕ ‖x‖)⁻¹ * ⟪x, v⟫_ℝ -
            deriv ϕ ‖x‖ / (‖x‖ * ϕ ‖x‖ * deriv (fun r ↦ ϕ r * r) ‖x‖) * ⟪x, v⟫_ℝ * ‖x‖ ^ 2) by
        rw [this]; abel
      rw [hbd]; field_simp [hr.ne', ha.ne', hb']; ring)

@[simp]
theorem coe_momentumFDerivEquiv (h : IsQuasilinearProfile ϕ ℓ m) {x : E} (hx : x ≠ 0) :
    (h.momentumFDerivEquiv hx : E →L[ℝ] E) = momentumFDeriv ϕ x := rfl

/-- Inverse Function Theorem away from `0`. -/
theorem contDiffAt_momentumInv [CompleteSpace E] (h : IsQuasilinearProfile ϕ ℓ m)
    {y : E} (hy : y ≠ 0) : ContDiffAt ℝ 1 (momentumInv ϕ : E → E) y := by
  have hx : momentumInv ϕ y ≠ 0 := mt h.momentumInv_eq_zero_iff.1 hy
  exact h.momentumHomeomorph.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ y)
    (f₀' := h.momentumFDerivEquiv hx)
    (h.hasFDerivAt_momentumField hx) (h.contDiffAt_momentumField hx)

theorem contDiffOn_momentumInv_compl_zero [CompleteSpace E] (h : IsQuasilinearProfile ϕ ℓ m) :
    ContDiffOn ℝ 1 (momentumInv ϕ : E → E) ({0}ᶜ) :=
  fun _ hy ↦ (h.contDiffAt_momentumInv hy).contDiffWithinAt

theorem locallyLipschitzOn_momentumInv_compl_zero [CompleteSpace E]
    (h : IsQuasilinearProfile ϕ ℓ m) :
    LocallyLipschitzOn ({0}ᶜ : Set E) (momentumInv ϕ : E → E) := fun _ hy ↦ by
  obtain ⟨L, t, ht, hlip⟩ := (h.contDiffAt_momentumInv hy).exists_lipschitzOnWith
  exact ⟨L, t, nhdsWithin_le_nhds ht, hlip⟩

theorem hasFDerivAt_momentumField_zero_of_continuousWithinAt
    (hcont0 : ContinuousWithinAt ϕ (Ici 0) 0) :
    HasFDerivAt (momentumField ϕ : E → E) (ϕ 0 • ContinuousLinearMap.id ℝ E) 0 := by
  rw [hasFDerivAt_iff_tendsto]
  have hnorm0 : Tendsto (fun y : E ↦ ‖y‖) (𝓝 (0 : E)) (𝓝[≥] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using continuous_norm.tendsto (0 : E)) (Eventually.of_forall norm_nonneg)
  have ht : Tendsto (fun y : E ↦ |ϕ ‖y‖ - ϕ 0|) (𝓝 (0 : E)) (𝓝 0) := by
    simpa [sub_self] using ((hcont0.tendsto.comp hnorm0).sub_const (ϕ 0)).abs
  refine squeeze_zero (fun _ ↦ by positivity) (fun y ↦ ?_) ht
  by_cases hy : y = 0; · simp [hy]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy; refine le_of_eq ?_
  rw [sub_zero, momentumField_zero, sub_zero, smul_apply, ContinuousLinearMap.id_apply,
    momentumField_def, ← sub_smul, norm_smul, Real.norm_eq_abs]
  field_simp [hy_pos.ne']

/-- Global `C¹` upgrade for `momentumField ϕ` when `ϕ` is `C¹` on `[0, ∞)`. -/
theorem contDiff_momentumField_of_contDiffOn_Ici (h : IsQuasilinearProfile ϕ ℓ m)
    (hcd0 : ContDiffOn ℝ 1 ϕ (Ici 0)) : ContDiff ℝ 1 (momentumField ϕ : E → E) := by
  classical
  have hcont0 : ContinuousWithinAt ϕ (Ici 0) 0 := hcd0.continuousOn 0 (le_rfl : (0 : ℝ) ∈ Ici 0)
  have hf0 := hasFDerivAt_momentumField_zero_of_continuousWithinAt (E := E) hcont0
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ if hx : x = 0 then hx ▸ hf0.differentiableAt else
      (h.hasFDerivAt_momentumField hx).differentiableAt, ?_⟩
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x = 0
  · subst hx; rw [ContinuousAt, hf0.fderiv]
    have hd_within : ContinuousWithinAt (derivWithin ϕ (Ici 0)) (Ici 0) 0 :=
      (hcd0.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl) 0 (le_rfl : (0 : ℝ) ∈ Ici 0)
    have hnorm0 : Tendsto (fun y : E ↦ ‖y‖) (𝓝 (0 : E)) (𝓝[≥] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using continuous_norm.tendsto (0 : E)) (Eventually.of_forall norm_nonneg)
    have hϕ_lim : Tendsto (fun y : E ↦ |ϕ ‖y‖ - ϕ 0|) (𝓝 (0 : E)) (𝓝 0) := by
      simpa [sub_self] using ((hcont0.tendsto.comp hnorm0).sub_const (ϕ 0)).abs
    have hd_lim : Tendsto (fun y : E ↦ |derivWithin ϕ (Ici 0) ‖y‖| * ‖y‖) (𝓝 (0 : E)) (𝓝 0) := by
      have hm := (hd_within.tendsto.comp hnorm0).abs.mul (continuous_norm.tendsto (0 : E))
      rw [norm_zero, mul_zero] at hm; exact hm.congr fun _ ↦ rfl
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
      (by simpa using (hϕ_lim.mul_const ‖ContinuousLinearMap.id ℝ E‖).add hd_lim)
    by_cases hy : y = 0; · subst hy; simp [hf0.fderiv]
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
    rw [(h.hasFDerivAt_momentumField hy).fderiv, momentumFDeriv_def, add_sub_right_comm, ← sub_smul]
    refine (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs]) ?_)
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply,
      innerSL_apply_norm, abs_div, abs_of_pos hy_pos,
      ← derivWithin_of_mem_nhds (Ici_mem_nhds hy_pos)]
    exact le_of_eq (by field_simp [hy_pos.ne'])
  · exact (h.contDiffAt_momentumField hx).continuousAt_fderiv one_ne_zero

/-- Global `C¹` upgrade for `momentumInv ϕ` when `ϕ` is `C¹` on `[0, ∞)` and `0 < ϕ 0`. -/
theorem contDiff_momentumInv_of_contDiffOn_Ici [CompleteSpace E]
    (h : IsQuasilinearProfile ϕ ℓ m) (hcd0 : ContDiffOn ℝ 1 ϕ (Ici 0)) (hϕ0 : 0 < ϕ 0) :
    ContDiff ℝ 1 (momentumInv ϕ : E → E) := by
  classical
  let e0 : E ≃L[ℝ] E := (Units.mk0 (ϕ 0) hϕ0.ne') • ContinuousLinearEquiv.refl ℝ E
  let f' : E → E ≃L[ℝ] E := fun x ↦ if hx : x = 0 then e0 else h.momentumFDerivEquiv hx
  have hf' : ∀ x : E, HasFDerivAt h.momentumHomeomorph (f' x : E →L[ℝ] E) x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx
      have he0 : ((f' 0 : E ≃L[ℝ] E) : E →L[ℝ] E) = ϕ 0 • ContinuousLinearMap.id ℝ E := by
        ext v; simp [f', e0]
      rw [he0]
      exact hasFDerivAt_momentumField_zero_of_continuousWithinAt
        (hcd0.continuousOn 0 (le_rfl : (0 : ℝ) ∈ Ici 0))
    · have hex : ((f' x : E ≃L[ℝ] E) : E →L[ℝ] E) = momentumFDeriv ϕ x := by simp [f', hx]
      rw [hex]; exact h.hasFDerivAt_momentumField hx
  exact h.momentumHomeomorph.contDiff_symm hf' (h.contDiff_momentumField_of_contDiffOn_Ici hcd0)

theorem locallyLipschitz_momentumInv_of_contDiffOn_Ici [CompleteSpace E]
    (h : IsQuasilinearProfile ϕ ℓ m) (hcd0 : ContDiffOn ℝ 1 ϕ (Ici 0)) (hϕ0 : 0 < ϕ 0) :
    LocallyLipschitz (momentumInv ϕ : E → E) :=
  (h.contDiff_momentumInv_of_contDiffOn_Ici hcd0 hϕ0).locallyLipschitz

end IsQuasilinearProfile

end MomentumRegularity

/-! ### Section 2.4: Weak Euler–Lagrange equations, `(V_c)`, `(J_c)`, and `EReal` intervals -/

section WeakEulerLagrange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Weak solution predicate for `(ϕ(‖q'‖) q')' = ∇V(q)` on `U : Opens ℝ`. -/
def IsWeakEulerLagrangeOn (ϕ : ℝ → ℝ) (V : E → ℝ) (U : Opens ℝ) (q q' : ℝ → E) : Prop :=
  TauCeti.HasWeakLineDerivOn volume U (fun t ↦ momentumField ϕ (q' t))
    (fun t ↦ gradient V (q t)) 1
theorem isWeakEulerLagrangeOn_def (ϕ : ℝ → ℝ) (V : E → ℝ) (U : Opens ℝ) (q q' : ℝ → E) :
    IsWeakEulerLagrangeOn ϕ V U q q' =
      TauCeti.HasWeakLineDerivOn volume U (fun t ↦ momentumField ϕ (q' t))
        (fun t ↦ gradient V (q t)) 1 := rfl
@[simp, grind =]
theorem isWeakEulerLagrangeOn_iff {ϕ : ℝ → ℝ} {V : E → ℝ} {U : Opens ℝ} {q q' : ℝ → E} :
    IsWeakEulerLagrangeOn ϕ V U q q' ↔
      TauCeti.HasWeakLineDerivOn volume U (fun t ↦ momentumField ϕ (q' t))
        (fun t ↦ gradient V (q t)) 1 := Iff.rfl

/-- Equivalence of `IsWeakEulerLagrangeOn` with the vector-valued variational identity
`∫ t, (⟪momentumField ϕ (q' t), deriv η t⟫ + ⟪∇V(q t), η t⟫) = 0` for all `η ∈ C_c^∞(U; E)`. -/
theorem isWeakEulerLagrangeOn_iff_vectorTestFunction [FiniteDimensional ℝ E]
    {ϕ : ℝ → ℝ} {V : E → ℝ} {U : Opens ℝ} {q q' : ℝ → E} :
    IsWeakEulerLagrangeOn ϕ V U q q' ↔
      LocallyIntegrableOn (fun t ↦ momentumField ϕ (q' t)) U volume ∧
        LocallyIntegrableOn (fun t ↦ gradient V (q t)) U volume ∧
        ∀ η : ℝ → E, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ U →
          ∫ t, (⟪momentumField ϕ (q' t), deriv η t⟫_ℝ + ⟪gradient V (q t), η t⟫_ℝ) = 0 := by
  refine ⟨fun h ↦ ⟨h.locallyIntegrableOn, h.locallyIntegrableOn_deriv, fun η hη hηc hηs ↦ ?_⟩,
    fun ⟨hu, hu', hvec⟩ ↦
      TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hu, hu', fun φ ↦ ?_⟩⟩
  · let b := stdOrthonormalBasis ℝ E
    let coord : Fin (Module.finrank ℝ E) → 𝓓(U, ℝ) := fun i ↦
      ⟨fun t ↦ ⟪b i, η t⟫_ℝ, (innerSL ℝ (b i)).contDiff.comp hη,
        hηc.comp_left (inner_zero_right (b i)),
        (closure_mono (Function.support_comp_subset (inner_zero_right (b i)) η)).trans hηs⟩
    have hd_coord : ∀ i t, lineDeriv ℝ (coord i : ℝ → ℝ) t 1 = ⟪b i, deriv η t⟫_ℝ := fun i t ↦ by
      rw [(((coord i).contDiff.differentiable (by simp)) t).lineDeriv_eq_fderiv,
        fderiv_apply_one_eq_deriv]
      exact ((innerSL ℝ (b i)).hasFDerivAt.comp_hasDerivAt t
        (((hη.differentiable (by simp)) t).hasDerivAt)).deriv
    have hterm : ∀ i,
        Integrable (fun t ↦ lineDeriv ℝ (coord i : ℝ → ℝ) t 1 * ⟪b i, momentumField ϕ (q' t)⟫_ℝ +
          (coord i : ℝ → ℝ) t * ⟪b i, gradient V (q t)⟫_ℝ) volume ∧
        ∫ t, (lineDeriv ℝ (coord i : ℝ → ℝ) t 1 * ⟪b i, momentumField ϕ (q' t)⟫_ℝ +
          (coord i : ℝ → ℝ) t * ⟪b i, gradient V (q t)⟫_ℝ) = 0 := fun i ↦ by
      have hi1_v := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
        h.locallyIntegrableOn (coord i) 1
      have hi2_v := (coord i).integrable_smul h.locallyIntegrableOn_deriv
      have hi1 := (innerSL ℝ (b i)).integrable_comp hi1_v
      have hi2 := (innerSL ℝ (b i)).integrable_comp hi2_v
      simp only [map_smul, innerSL_apply_apply, smul_eq_mul] at hi1 hi2
      have h1 := (innerSL ℝ (b i)).integral_comp_comm hi1_v
      have h2 := (innerSL ℝ (b i)).integral_comp_comm hi2_v
      simp only [map_smul, innerSL_apply_apply, smul_eq_mul] at h1 h2
      refine ⟨hi1.add hi2, ?_⟩
      rw [integral_add hi1 hi2, h1, h2, h.integral_lineDeriv_smul_eq_neg_integral_smul (coord i),
        inner_neg_right, neg_add_cancel]
    have hcongr : ∀ t, ⟪momentumField ϕ (q' t), deriv η t⟫_ℝ + ⟪gradient V (q t), η t⟫_ℝ =
        ∑ i, (lineDeriv ℝ (coord i : ℝ → ℝ) t 1 * ⟪b i, momentumField ϕ (q' t)⟫_ℝ +
          (coord i : ℝ → ℝ) t * ⟪b i, gradient V (q t)⟫_ℝ) := fun t ↦ by
      have hd_sum : deriv η t = ∑ i, lineDeriv ℝ (coord i : ℝ → ℝ) t 1 • b i := by
        simpa [hd_coord] using (b.sum_repr' (deriv η t)).symm
      rw [hd_sum, (b.sum_repr' (η t)).symm, inner_sum (𝕜 := ℝ), inner_sum (𝕜 := ℝ),
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm (b i),
          real_inner_comm (b i)]; rfl
    simp_rw [hcongr]; rw [integral_finsetSum _ fun i _ ↦ (hterm i).1]
    exact Finset.sum_eq_zero fun i _ ↦ (hterm i).2
  · set I₁ := ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • momentumField ϕ (q' t)
    set I₂ := ∫ t, (φ : ℝ → ℝ) t • gradient V (q t)
    suffices I₁ + I₂ = 0 from eq_neg_of_add_eq_zero_left this
    set e := I₁ + I₂; refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
    let η : ℝ → E := fun t ↦ (φ : ℝ → ℝ) t • e
    have hdη : ∀ t, deriv η t = lineDeriv ℝ (φ : ℝ → ℝ) t 1 • e := fun t ↦ by
      rw [((((φ.contDiff.differentiable (by simp)) t).hasDerivAt).smul_const e).deriv,
        ((φ.contDiff.differentiable (by simp)) t).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]
    have h0 := hvec η (φ.contDiff.smul contDiff_const) φ.hasCompactSupport.smul_right
      ((tsupport_smul_subset_left _ _).trans φ.tsupport_subset)
    have hi1 := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu φ 1
    have hi2 := φ.integrable_smul hu'
    have hrew : ∀ t, ⟪momentumField ϕ (q' t), deriv η t⟫_ℝ + ⟪gradient V (q t), η t⟫_ℝ =
        (innerSL ℝ e) (lineDeriv ℝ (φ : ℝ → ℝ) t 1 • momentumField ϕ (q' t)) +
          (innerSL ℝ e) ((φ : ℝ → ℝ) t • gradient V (q t)) := fun t ↦ by
      dsimp only [η]; rw [hdη t, innerSL_apply_apply, innerSL_apply_apply,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm _ e, real_inner_comm _ e]
    simp_rw [hrew] at h0
    rw [integral_add ((innerSL ℝ e).integrable_comp hi1) ((innerSL ℝ e).integrable_comp hi2),
      (innerSL ℝ e).integral_comp_comm hi1, (innerSL ℝ e).integral_comp_comm hi2,
      innerSL_apply_apply, innerSL_apply_apply, ← inner_add_right] at h0
    exact h0

namespace IsWeakEulerLagrangeOn

variable {ϕ : ℝ → ℝ} {V : E → ℝ} {U : Opens ℝ} {q q' : ℝ → E}

theorem mono {U' : Opens ℝ} (h : IsWeakEulerLagrangeOn ϕ V U q q') (hU : U' ≤ U) :
    IsWeakEulerLagrangeOn ϕ V U' q q' := TauCeti.HasWeakLineDerivOn.mono h hU

theorem congr_ae {q₁ q₁' : ℝ → E} (h : IsWeakEulerLagrangeOn ϕ V U q q')
    (hq : q =ᵐ[volume.restrict U] q₁) (hq' : q' =ᵐ[volume.restrict U] q₁') :
    IsWeakEulerLagrangeOn ϕ V U q₁ q₁' :=
  (TauCeti.HasWeakLineDerivOn.congr_ae h (hq'.mono fun _ ht ↦ congrArg (momentumField ϕ) ht))
    |>.congr_ae_deriv (hq.mono fun _ ht ↦ congrArg (gradient V) ht)

/-- Fundamental theorem of calculus representation on `(a, b)`. -/
theorem exists_ae_eq_add_integral_gradient {a b t₀ : ℝ}
    (h : IsWeakEulerLagrangeOn ϕ V ⟨Ioo a b, isOpen_Ioo⟩ q q') (ht₀ : t₀ ∈ Ioo a b) :
    ∃ c : E, (fun t ↦ momentumField ϕ (q' t)) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ c + ∫ s in t₀..t, gradient V (q s) :=
  h.exists_ae_eq_add_intervalIntegral ht₀

theorem integral_gradient_eq_sub_of_ae_eq {a b : ℝ} {p : ℝ → E}
    (h : IsWeakEulerLagrangeOn ϕ V ⟨Ioo a b, isOpen_Ioo⟩ q q')
    (hp_cont : ContinuousOn p (Ioo a b))
    (hae : (fun t ↦ momentumField ϕ (q' t)) =ᵐ[volume.restrict (Ioo a b)] p)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    ∫ s in t₀..t, gradient V (q s) = p t - p t₀ := by
  let α := min t₀ t; let β := max t₀ t
  have hsub : Icc α β ⊆ Ioo a b := Icc_subset_Ioo (lt_min ht₀.1 ht.1) (max_lt ht₀.2 ht.2)
  have hsub_open : Ioo α β ⊆ Ioo a b := Ioo_subset_Icc_self.trans hsub
  exact (h.mono (U' := ⟨Ioo α β, isOpen_Ioo⟩) hsub_open).integral_eq_sub
    ((h.locallyIntegrableOn_deriv.integrableOn_compact_subset hsub isCompact_Icc).mono_set
      Ioo_subset_Icc_self)
    (hp_cont.mono hsub) (ae_restrict_of_ae_restrict_of_subset hsub_open hae)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩

theorem integral_gradient_eq_sub {a b : ℝ}
    (h : IsWeakEulerLagrangeOn ϕ V ⟨Ioo a b, isOpen_Ioo⟩ q q')
    (hcont : ContinuousOn (fun t ↦ momentumField ϕ (q' t)) (Ioo a b))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    ∫ s in t₀..t, gradient V (q s) = momentumField ϕ (q' t) - momentumField ϕ (q' t₀) :=
  h.integral_gradient_eq_sub_of_ae_eq hcont EventuallyEq.rfl ht₀ ht

theorem of_classical {ϕ : ℝ → ℝ} {V : E → ℝ} {U : Opens ℝ} {q q' : ℝ → E}
    (hp_cont : ContinuousOn (fun t ↦ momentumField ϕ (q' t)) U)
    (hg_cont : ContinuousOn (fun t ↦ gradient V (q t)) U)
    (hd : ∀ t ∈ (U : Set ℝ), HasDerivAt (fun s ↦ momentumField ϕ (q' s)) (gradient V (q t)) t) :
    IsWeakEulerLagrangeOn ϕ V U q q' :=
  TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (hp_cont.locallyIntegrableOn U.isOpen.measurableSet)
    (hg_cont.locallyIntegrableOn U.isOpen.measurableSet)
    fun t ht ↦ by simpa using (hd t ht).hasFDerivAt.hasLineDerivAt 1

/-- Autonomous time-translation invariance of `IsWeakEulerLagrangeOn` by `τ : ℝ`. -/
theorem translate (h : IsWeakEulerLagrangeOn ϕ V U q q') (τ : ℝ) :
    IsWeakEulerLagrangeOn ϕ V
      ⟨(· + τ) ⁻¹' (U : Set ℝ), (continuous_id.add continuous_const).isOpen_preimage _ U.isOpen⟩
      (fun t ↦ q (t + τ)) (fun t ↦ q' (t + τ)) := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.addRight τ
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume τ
  have hloc : ∀ {w : ℝ → E}, LocallyIntegrableOn w U volume →
      LocallyIntegrableOn (w ∘ e) (e ⁻¹' (U : Set ℝ)) volume := fun hw ↦ by
    rw [MeasureTheory.locallyIntegrableOn_iff
      (e.continuous.isOpen_preimage _ U.isOpen).isLocallyClosed]
    intro k hk hkc
    simpa [e.preimage_image] using (he.integrableOn_comp_preimage e.measurableEmbedding).2
      (hw.integrableOn_compact_subset (image_subset_iff.2 hk) (hkc.image e.continuous))
  have hu := hloc h.locallyIntegrableOn; have hu' := hloc h.locallyIntegrableOn_deriv
  refine (TauCeti.hasWeakLineDerivOn_iff hu hu').2 fun φ hφ hφc hφs ↦ ?_
  let ψ : ℝ → ℝ := φ ∘ e.symm
  have hψ_cd : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.sub contDiff_const)
  have hψ_cs : HasCompactSupport ψ := hφc.comp_homeomorph e.symm
  have hψ_ts : tsupport ψ ⊆ U := by
    rw [tsupport, Function.support_comp_eq_preimage, ← e.symm.preimage_closure]
    intro s hs; have hm := hφs hs; simpa [e, Homeomorph.addRight, sub_add_cancel] using hm
  have hd : ∀ t, lineDeriv ℝ φ t 1 = lineDeriv ℝ ψ (e t) 1 := fun t ↦ by
    have hf1 : HasFDerivAt φ (fderiv ℝ φ t) (e.symm (e t)) := by
      simpa [e.symm_apply_apply] using ((hφ.differentiable (by simp)) t).hasFDerivAt
    have hf2 : HasFDerivAt e.symm (ContinuousLinearMap.id ℝ ℝ) (e t) :=
      ((hasFDerivAt_id (e t)).sub_const τ).congr_fderiv (by ext; simp)
    rw [((hφ.differentiable (by simp)) t).lineDeriv_eq_fderiv,
      ((hψ_cd.differentiable (by simp)) (e t)).lineDeriv_eq_fderiv,
      (hf1.comp (e t) hf2).fderiv, ContinuousLinearMap.comp_id]
  have htest := (TauCeti.hasWeakLineDerivOn_iff h.locallyIntegrableOn
    h.locallyIntegrableOn_deriv).1 h ψ hψ_cd hψ_cs hψ_ts
  have hL : (∫ x, lineDeriv ℝ φ x 1 • momentumField ϕ (q' (x + τ))) =
      ∫ y, lineDeriv ℝ ψ y 1 • momentumField ϕ (q' y) := by
    simp_rw [hd]; exact he.integral_comp e.measurableEmbedding
      (fun y ↦ lineDeriv ℝ ψ y 1 • momentumField ϕ (q' y))
  have hR : (∫ x, φ x • gradient V (q (x + τ))) = ∫ y, ψ y • gradient V (q y) := by
    have hφψ : ∀ x, φ x = ψ (e x) := fun x ↦ by simp [ψ]
    simp_rw [hφψ]; exact he.integral_comp e.measurableEmbedding (fun y ↦ ψ y • gradient V (q y))
  rw [hL, hR, htest]

end IsWeakEulerLagrangeOn

end WeakEulerLagrange

section VariationalGeometry

/-- Potential sublevel set `V_c = {x | V x ≤ c}`. -/
def sublevel {X : Type*} (V : X → ℝ) (c : ℝ) : Set X := {x : X | V x ≤ c}
theorem sublevel_def {X : Type*} (V : X → ℝ) (c : ℝ) : sublevel V c = {x : X | V x ≤ c} := rfl
@[simp, grind =] theorem mem_sublevel_iff {X : Type*} {V : X → ℝ} {c : ℝ} {x : X} :
    x ∈ sublevel V c ↔ V x ≤ c := Iff.rfl
theorem isClosed_sublevel {X : Type*} [TopologicalSpace X] {V : X → ℝ} (hV : Continuous V)
    (c : ℝ) : IsClosed (sublevel V c) := isClosed_le hV continuous_const

section SetDist

variable {X : Type*} [PseudoMetricSpace X]

/-- Metric set-to-set infimal distance `dist(A, B) = inf {dist x y | x ∈ A, y ∈ B}`. -/
def setDist (A B : Set X) : ℝ := sInf {d : ℝ | ∃ x ∈ A, ∃ y ∈ B, d = dist x y}
theorem setDist_def (A B : Set X) :
    setDist A B = sInf {d : ℝ | ∃ x ∈ A, ∃ y ∈ B, d = dist x y} := rfl
theorem setDist_comm (A B : Set X) : setDist A B = setDist B A := by
  rw [setDist_def, setDist_def]; congr 1; ext d
  exact ⟨fun ⟨x, hx, y, hy, hd⟩ ↦ ⟨y, hy, x, hx, hd.trans (dist_comm x y)⟩,
    fun ⟨y, hy, x, hx, hd⟩ ↦ ⟨x, hx, y, hy, hd.trans (dist_comm y x)⟩⟩
theorem setDist_nonneg (A B : Set X) : 0 ≤ setDist A B :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, hd⟩ ↦ hd ▸ dist_nonneg
theorem setDist_le_dist {A B : Set X} {x y : X} (hx : x ∈ A) (hy : y ∈ B) :
    setDist A B ≤ dist x y :=
  csInf_le ⟨0, fun _ ⟨_, _, _, _, hd⟩ ↦ hd ▸ dist_nonneg⟩ ⟨x, hx, y, hy, rfl⟩
theorem le_setDist_iff {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) {ρ : ℝ} :
    ρ ≤ setDist A B ↔ ∀ x ∈ A, ∀ y ∈ B, ρ ≤ dist x y :=
  ⟨fun h _ hx _ hy ↦ h.trans (setDist_le_dist hx hy),
    fun h ↦ le_csInf ⟨dist hA.some hB.some, hA.some, hA.some_mem, hB.some, hB.some_mem, rfl⟩
      fun _ ⟨x, hx, y, hy, hd⟩ ↦ hd ▸ h x hx y hy⟩
theorem setDist_le_infDist_of_mem {A B : Set X} {x : X} (hx : x ∈ A) (hB : B.Nonempty) :
    setDist A B ≤ Metric.infDist x B := (Metric.le_infDist hB).2 fun _ hy ↦ setDist_le_dist hx hy
theorem setDist_le_add_infDist {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) (z : X) :
    setDist A B ≤ Metric.infDist z A + Metric.infDist z B := by
  have h1 : ∀ y ∈ B, setDist A B - dist z y ≤ Metric.infDist z A := fun y hy ↦
    (Metric.le_infDist hA).2 fun x hx ↦
      sub_le_iff_le_add.2 ((setDist_le_dist hx hy).trans (dist_triangle_left x y z))
  linarith [(Metric.le_infDist hB).2 fun y hy ↦ (by linarith [h1 y hy] :
    setDist A B - Metric.infDist z A ≤ dist z y)]

/-- Separated sublevel decomposition `(V_c)`. -/
def IsSublevelSeparated (V : X → ℝ) (c : ℝ) (VcMinus VcPlus : Set X) : Prop :=
  IsClosed VcMinus ∧ IsClosed VcPlus ∧ VcMinus.Nonempty ∧ VcPlus.Nonempty ∧
    VcMinus ∪ VcPlus = sublevel V c ∧ 0 < setDist VcMinus VcPlus
@[simp, grind =]
theorem isSublevelSeparated_iff {V : X → ℝ} {c : ℝ} {VcMinus VcPlus : Set X} :
    IsSublevelSeparated V c VcMinus VcPlus ↔
      IsClosed VcMinus ∧ IsClosed VcPlus ∧ VcMinus.Nonempty ∧ VcPlus.Nonempty ∧
        VcMinus ∪ VcPlus = sublevel V c ∧ 0 < setDist VcMinus VcPlus := Iff.rfl

namespace IsSublevelSeparated

variable {V : X → ℝ} {c : ℝ} {VcMinus VcPlus : Set X}

theorem isClosed_left (h : IsSublevelSeparated V c VcMinus VcPlus) : IsClosed VcMinus := h.1
theorem isClosed_right (h : IsSublevelSeparated V c VcMinus VcPlus) : IsClosed VcPlus := h.2.1
theorem nonempty_left (h : IsSublevelSeparated V c VcMinus VcPlus) : VcMinus.Nonempty := h.2.2.1
theorem nonempty_right (h : IsSublevelSeparated V c VcMinus VcPlus) : VcPlus.Nonempty := h.2.2.2.1
theorem union_eq (h : IsSublevelSeparated V c VcMinus VcPlus) :
    VcMinus ∪ VcPlus = sublevel V c := h.2.2.2.2.1
theorem setDist_pos (h : IsSublevelSeparated V c VcMinus VcPlus) :
    0 < setDist VcMinus VcPlus := h.2.2.2.2.2
theorem subset_sublevel_left (h : IsSublevelSeparated V c VcMinus VcPlus) :
    VcMinus ⊆ sublevel V c := h.union_eq ▸ subset_union_left
theorem subset_sublevel_right (h : IsSublevelSeparated V c VcMinus VcPlus) :
    VcPlus ⊆ sublevel V c := h.union_eq ▸ subset_union_right
theorem nonempty_sublevel (h : IsSublevelSeparated V c VcMinus VcPlus) :
    (sublevel V c).Nonempty := h.nonempty_left.mono h.subset_sublevel_left
theorem disjoint (h : IsSublevelSeparated V c VcMinus VcPlus) : Disjoint VcMinus VcPlus :=
  disjoint_left.2 fun x hx1 hx2 ↦ by
    have hd := setDist_le_dist hx1 hx2; rw [dist_self] at hd; linarith [h.setDist_pos]
theorem symm (h : IsSublevelSeparated V c VcMinus VcPlus) :
    IsSublevelSeparated V c VcPlus VcMinus :=
  ⟨h.isClosed_right, h.isClosed_left, h.nonempty_right, h.nonempty_left,
    union_comm VcMinus VcPlus ▸ h.union_eq, setDist_comm VcMinus VcPlus ▸ h.setDist_pos⟩
theorem infDist_sublevel_eq_min (h : IsSublevelSeparated V c VcMinus VcPlus) (x : X) :
    Metric.infDist x (sublevel V c) = min (Metric.infDist x VcMinus) (Metric.infDist x VcPlus) := by
  rw [← h.union_eq]
  refine le_antisymm (le_min
      (Metric.infDist_le_infDist_of_subset subset_union_left h.nonempty_left)
      (Metric.infDist_le_infDist_of_subset subset_union_right h.nonempty_right))
    ((Metric.le_infDist (h.nonempty_left.mono subset_union_left)).2 fun y hy ↦ hy.elim
      (fun hyA ↦ (min_le_left _ _).trans (Metric.infDist_le_dist_of_mem hyA))
      (fun hyB ↦ (min_le_right _ _).trans (Metric.infDist_le_dist_of_mem hyB)))

end IsSublevelSeparated

end SetDist

section NormedGeometry

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Compact shell `K_{r, C} = {x | ‖x‖ ≤ C ∧ r ≤ dist(x, V_c)}` from `\label{remark1}`. -/
def separatedShell (V : E → ℝ) (c r C : ℝ) : Set E :=
  {x : E | ‖x‖ ≤ C ∧ r ≤ Metric.infDist x (sublevel V c)}
theorem separatedShell_def (V : E → ℝ) (c r C : ℝ) :
    separatedShell V c r C = {x : E | ‖x‖ ≤ C ∧ r ≤ Metric.infDist x (sublevel V c)} := rfl
@[simp, grind =] theorem mem_separatedShell_iff {V : E → ℝ} {c r C : ℝ} {x : E} :
    x ∈ separatedShell V c r C ↔ ‖x‖ ≤ C ∧ r ≤ Metric.infDist x (sublevel V c) := Iff.rfl
theorem isClosed_separatedShell (V : E → ℝ) (c r C : ℝ) : IsClosed (separatedShell V c r C) :=
  (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
theorem isCompact_separatedShell [ProperSpace E] (V : E → ℝ) (c r C : ℝ) :
    IsCompact (separatedShell V c r C) :=
  (isCompact_closedBall (0 : E) C).of_isClosed_subset (isClosed_separatedShell V c r C)
    fun _ hx ↦ by simpa using hx.1

/-- Strict potential gap on `separatedShell V c r C`. -/
theorem exists_pos_add_le_on_separatedShell [ProperSpace E] {V : E → ℝ} (hV : Continuous V)
    (c C : ℝ) {r : ℝ} (hr : 0 < r) : ∃ d > 0, ∀ x ∈ separatedShell V c r C, c + d ≤ V x := by
  have hgt : ∀ x ∈ separatedShell V c r C, c < V x := fun x hx ↦ by
    by_contra hle; push Not at hle
    have h0 : Metric.infDist x (sublevel V c) = 0 := Metric.infDist_zero_of_mem hle
    linarith [hx.2]
  rcases (separatedShell V c r C).eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, zero_lt_one, by simp [hemp]⟩
  · obtain ⟨x₀, hx₀, hmin⟩ :=
      (isCompact_separatedShell V c r C).exists_isMinOn hne hV.continuousOn
    exact ⟨V x₀ - c, sub_pos.2 (hgt x₀ hx₀), fun x hx ↦ by linarith [isMinOn_iff.1 hmin x hx]⟩

/-- Bounded action-minimization hypothesis `(J_c)`. -/
def HasBoundedMinimization (actionFun : (ℝ → E) → ℝ≥0∞) (Gamma : Set (ℝ → E)) (R : ℝ) : Prop :=
  0 < R ∧ (⨅ q ∈ Gamma, actionFun q) = ⨅ q ∈ {q ∈ Gamma | ∀ t, ‖q t‖ ≤ R}, actionFun q
@[simp, grind =]
theorem hasBoundedMinimization_iff {actionFun : (ℝ → E) → ℝ≥0∞} {Gamma : Set (ℝ → E)} {R : ℝ} :
    HasBoundedMinimization actionFun Gamma R ↔
      0 < R ∧ (⨅ q ∈ Gamma, actionFun q) = ⨅ q ∈ {q ∈ Gamma | ∀ t, ‖q t‖ ≤ R}, actionFun q :=
  Iff.rfl
theorem HasBoundedMinimization.pos {actionFun : (ℝ → E) → ℝ≥0∞} {Gamma : Set (ℝ → E)} {R : ℝ}
    (h : HasBoundedMinimization actionFun Gamma R) : 0 < R := h.1
theorem HasBoundedMinimization.iInf_eq {actionFun : (ℝ → E) → ℝ≥0∞} {Gamma : Set (ℝ → E)} {R : ℝ}
    (h : HasBoundedMinimization actionFun Gamma R) :
    (⨅ q ∈ Gamma, actionFun q) = ⨅ q ∈ {q ∈ Gamma | ∀ t, ‖q t‖ ≤ R}, actionFun q := h.2
theorem HasBoundedMinimization.exists_lt_of_lt {actionFun : (ℝ → E) → ℝ≥0∞} {Gamma : Set (ℝ → E)}
    {R : ℝ} (h : HasBoundedMinimization actionFun Gamma R) {S : ℝ≥0∞}
    (hS : (⨅ q ∈ Gamma, actionFun q) < S) :
    ∃ q ∈ Gamma, (∀ t, ‖q t‖ ≤ R) ∧ actionFun q < S := by
  rw [h.iInf_eq] at hS; simp_rw [iInf_lt_iff, exists_prop] at hS
  obtain ⟨q, ⟨hqG, hqR⟩, hlt⟩ := hS; exact ⟨q, hqG, hqR, hlt⟩
theorem hasBoundedMinimization_iff_forall_lt {actionFun : (ℝ → E) → ℝ≥0∞} {Gamma : Set (ℝ → E)}
    {R : ℝ} :
    HasBoundedMinimization actionFun Gamma R ↔
      0 < R ∧ ∀ S > ⨅ q ∈ Gamma, actionFun q,
        ∃ q ∈ Gamma, (∀ t, ‖q t‖ ≤ R) ∧ actionFun q < S := by
  refine ⟨fun h ↦ ⟨h.pos, fun _ hS ↦ h.exists_lt_of_lt hS⟩, fun ⟨hR, hex⟩ ↦ ⟨hR, ?_⟩⟩
  refine le_antisymm (le_iInf₂ fun q hq ↦ iInf₂_le q hq.1) (le_of_forall_gt fun S hS ↦ ?_)
  obtain ⟨q, hqG, hqR, hlt⟩ := hex S hS; exact (iInf₂_le q ⟨hqG, hqR⟩).trans_lt hlt

/-- On `ℝ`, an almost-everywhere norm bound for a continuous curve holds everywhere. -/
theorem ae_norm_le_iff_forall_norm_le {q : ℝ → E} (hq : Continuous q) (R : ℝ) :
    (∀ᵐ t : ℝ, ‖q t‖ ≤ R) ↔ ∀ t : ℝ, ‖q t‖ ≤ R := by
  refine ⟨fun hae t ↦ by_contra fun hgt ↦ ?_, Eventually.of_forall⟩; push Not at hgt
  exact (isOpen_lt continuous_const (continuous_norm.comp hq)).measure_ne_zero volume ⟨t, hgt⟩
    (measure_mono_null (fun _ hs ↦ not_le.2 hs) (ae_iff.1 hae))

/-- Asymptotic potential value along a bounded trajectory approaching `S ⊆ sublevel V c` from
above: `V(q(t)) → c`. -/
theorem tendsto_potential_of_infDist_tendsto_zero {α : Type*} [ProperSpace E]
    {V : E → ℝ} (hV : Continuous V) {c M : ℝ} {S : Set E} (hS_ne : S.Nonempty)
    (hS_sub : S ⊆ sublevel V c) {l : Filter α} {q : α → E}
    (hbdd : ∀ᶠ t in l, ‖q t‖ ≤ M) (hge : ∀ᶠ t in l, c ≤ V (q t))
    (hdist : Tendsto (fun t ↦ Metric.infDist (q t) S) l (𝓝 0)) :
    Tendsto (fun t ↦ V (q t)) l (𝓝 c) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : E) (|M| + 1)).uniformContinuousOn_of_continuous hV.continuousOn)
    ε hε
  filter_upwards [hbdd, hge,
    (tendsto_order.1 hdist).2 (min δ 1) (lt_min hδ_pos zero_lt_one)] with t hqt hct hdt
  obtain ⟨y, hyS, hdy⟩ := (Metric.infDist_lt_iff hS_ne).1 hdt
  have hqB : q t ∈ Metric.closedBall (0 : E) (|M| + 1) := by
    simp only [Metric.mem_closedBall, dist_zero_right]; linarith [le_abs_self M]
  have hyB : y ∈ Metric.closedBall (0 : E) (|M| + 1) := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    have htri : dist y 0 ≤ dist y (q t) + dist (q t) 0 := dist_triangle y (q t) 0
    rw [dist_zero_right, dist_zero_right, dist_comm] at htri
    linarith [le_abs_self M, lt_of_lt_of_le hdy (min_le_right δ 1)]
  have hclose := hδ (q t) hqB y hyB (lt_of_lt_of_le hdy (min_le_left δ 1))
  rw [Real.dist_eq, abs_lt] at hclose ⊢; have hyc : V y ≤ c := hS_sub hyS
  exact ⟨by linarith, by linarith⟩

/-- Vanishing velocity limit `q' t → 0`. -/
theorem IsQuasilinearProfile.tendsto_zero_of_energy_eq_neg {α : Type*} [ProperSpace E]
    {ϕ : ℝ → ℝ} {ℓ m : ℝ} (h : IsQuasilinearProfile ϕ ℓ m)
    {V : E → ℝ} (hV : Continuous V) {c M : ℝ} {S : Set E} (hS_ne : S.Nonempty)
    (hS_sub : S ⊆ sublevel V c) {l : Filter α} {q q' : α → E}
    (hbdd : ∀ᶠ t in l, ‖q t‖ ≤ M) (hge : ∀ᶠ t in l, c ≤ V (q t))
    (hen : ∀ᶠ t in l, energyDensity ϕ ‖q' t‖ - V (q t) = -c)
    (hdist : Tendsto (fun t ↦ Metric.infDist (q t) S) l (𝓝 0)) : Tendsto q' l (𝓝 0) := by
  have hVc := tendsto_potential_of_infDist_tendsto_zero hV hS_ne hS_sub hbdd hge hdist
  have hsub : Tendsto (fun t ↦ V (q t) - c) l (𝓝 0) := by simpa using hVc.sub_const c
  exact h.tendsto_zero_of_energyDensity_tendsto_zero
    (hsub.congr' (hen.mono fun _ ht ↦ by linarith))

end NormedGeometry

/-- Open interval `(α, β) ⊆ ℝ` indexed by extended reals `α, β : EReal`. -/
def openInterval (α β : EReal) : Set ℝ := {t : ℝ | α < (t : EReal) ∧ (t : EReal) < β}
/-- Closed interval `[α, β] ∩ ℝ` indexed by extended reals `α, β : EReal`. -/
def closedInterval (α β : EReal) : Set ℝ := {t : ℝ | α ≤ (t : EReal) ∧ (t : EReal) ≤ β}
/-- One-sided right-limit filter `t → α⁺`. -/
def rightAt (α : EReal) : Filter ℝ := EReal.rec atBot (fun a ↦ 𝓝[>] a) ⊥ α
/-- One-sided left-limit filter `t → β⁻`. -/
def leftAt (β : EReal) : Filter ℝ := EReal.rec ⊤ (fun b ↦ 𝓝[<] b) atTop β

theorem openInterval_def (α β : EReal) :
    openInterval α β = {t : ℝ | α < (t : EReal) ∧ (t : EReal) < β} := rfl
theorem closedInterval_def (α β : EReal) :
    closedInterval α β = {t : ℝ | α ≤ (t : EReal) ∧ (t : EReal) ≤ β} := rfl
@[simp, grind =] theorem mem_openInterval_iff {α β : EReal} {t : ℝ} :
    t ∈ openInterval α β ↔ α < (t : EReal) ∧ (t : EReal) < β := Iff.rfl
@[simp, grind =] theorem mem_closedInterval_iff {α β : EReal} {t : ℝ} :
    t ∈ closedInterval α β ↔ α ≤ (t : EReal) ∧ (t : EReal) ≤ β := Iff.rfl
@[simp] theorem openInterval_coe_coe (a b : ℝ) :
    openInterval (a : EReal) (b : EReal) = Ioo a b := by
  ext; simp [openInterval_def]
@[simp] theorem openInterval_bot_coe (b : ℝ) :
    openInterval ⊥ (b : EReal) = Iio b := by
  ext; simp [openInterval_def]
@[simp] theorem openInterval_coe_top (a : ℝ) :
    openInterval (a : EReal) ⊤ = Ioi a := by
  ext; simp [openInterval_def]
@[simp] theorem openInterval_bot_top :
    openInterval (⊥ : EReal) (⊤ : EReal) = univ := by
  ext; simp [openInterval_def]
@[simp] theorem closedInterval_coe_coe (a b : ℝ) :
    closedInterval (a : EReal) (b : EReal) = Icc a b := by
  ext; simp [closedInterval_def]
@[simp] theorem closedInterval_bot_coe (b : ℝ) :
    closedInterval ⊥ (b : EReal) = Iic b := by
  ext; simp [closedInterval_def]
@[simp] theorem closedInterval_coe_top (a : ℝ) :
    closedInterval (a : EReal) ⊤ = Ici a := by
  ext; simp [closedInterval_def]
@[simp] theorem closedInterval_bot_top :
    closedInterval (⊥ : EReal) (⊤ : EReal) = univ := by
  ext; simp [closedInterval_def]
@[simp] theorem rightAt_bot : rightAt (⊥ : EReal) = atBot := rfl
@[simp] theorem rightAt_coe (a : ℝ) : rightAt (a : EReal) = 𝓝[>] a := rfl
@[simp] theorem rightAt_top : rightAt (⊤ : EReal) = ⊥ := rfl
@[simp] theorem leftAt_bot : leftAt (⊥ : EReal) = ⊤ := rfl
@[simp] theorem leftAt_coe (b : ℝ) : leftAt (b : EReal) = 𝓝[<] b := rfl
@[simp] theorem leftAt_top : leftAt (⊤ : EReal) = atTop := rfl

theorem openInterval_subset_closedInterval (α β : EReal) :
    openInterval α β ⊆ closedInterval α β := fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩

private lemma open_ray_left (α : EReal) :
    IsOpen {t : ℝ | α < (t : EReal)} ∧ Convex ℝ {t : ℝ | α < (t : EReal)} := by
  induction α using EReal.rec with
  | bot => simp [convex_univ]
  | coe a =>
    rw [show {t : ℝ | (a : EReal) < (t : EReal)} = Ioi a by ext; simp]
    exact ⟨isOpen_Ioi, convex_Ioi a⟩
  | top => simp [convex_empty]

private lemma open_ray_right (β : EReal) :
    IsOpen {t : ℝ | (t : EReal) < β} ∧ Convex ℝ {t : ℝ | (t : EReal) < β} := by
  induction β using EReal.rec with
  | bot => simp [convex_empty]
  | coe b =>
    rw [show {t : ℝ | (t : EReal) < (b : EReal)} = Iio b by ext; simp]
    exact ⟨isOpen_Iio, convex_Iio b⟩
  | top => simp [convex_univ]

private lemma closed_ray_left (α : EReal) :
    IsClosed {t : ℝ | α ≤ (t : EReal)} ∧ Convex ℝ {t : ℝ | α ≤ (t : EReal)} := by
  induction α using EReal.rec with
  | bot => simp [convex_univ]
  | coe a =>
    rw [show {t : ℝ | (a : EReal) ≤ (t : EReal)} = Ici a by ext; simp]
    exact ⟨isClosed_Ici, convex_Ici a⟩
  | top => simp [convex_empty]

private lemma closed_ray_right (β : EReal) :
    IsClosed {t : ℝ | (t : EReal) ≤ β} ∧ Convex ℝ {t : ℝ | (t : EReal) ≤ β} := by
  induction β using EReal.rec with
  | bot => simp [convex_empty]
  | coe b =>
    rw [show {t : ℝ | (t : EReal) ≤ (b : EReal)} = Iic b by ext; simp]
    exact ⟨isClosed_Iic, convex_Iic b⟩
  | top => simp [convex_univ]

theorem isOpen_openInterval (α β : EReal) : IsOpen (openInterval α β) :=
  (open_ray_left α).1.inter (open_ray_right β).1
theorem convex_openInterval (α β : EReal) : Convex ℝ (openInterval α β) :=
  (open_ray_left α).2.inter (open_ray_right β).2
theorem isClosed_closedInterval (α β : EReal) : IsClosed (closedInterval α β) :=
  (closed_ray_left α).1.inter (closed_ray_right β).1
theorem convex_closedInterval (α β : EReal) : Convex ℝ (closedInterval α β) :=
  (closed_ray_left α).2.inter (closed_ray_right β).2

theorem openInterval_nonempty_iff {α β : EReal} : (openInterval α β).Nonempty ↔ α < β := by
  refine ⟨fun ⟨t, ht⟩ ↦ ht.1.trans ht.2, fun h ↦ ?_⟩
  induction α using EReal.rec with
  | bot => induction β using EReal.rec with
    | bot => exact absurd h (lt_irrefl _)
    | coe b => exact ⟨b - 1, by simp⟩
    | top => exact ⟨0, by simp⟩
  | coe a => induction β using EReal.rec with
    | bot => exact absurd h not_lt_bot
    | coe b => rw [openInterval_coe_coe]; exact nonempty_Ioo.2 (EReal.coe_lt_coe_iff.1 h)
    | top => exact ⟨a + 1, by simp⟩
  | top => exact absurd h not_top_lt

theorem closure_openInterval_eq_closedInterval {α β : EReal} (h : α < β) :
    closure (openInterval α β) = closedInterval α β := by
  cases α <;> cases β
  · exact absurd h (lt_irrefl _)
  · simp [closure_Iio]
  · simp
  · exact absurd h not_lt_bot
  · simp [closure_Ioo (EReal.coe_lt_coe_iff.1 h).ne]
  · simp [closure_Ioi]
  · exact absurd h not_lt_bot
  · exact absurd h not_top_lt
  · exact absurd h (lt_irrefl _)

theorem uniqueDiffOn_openInterval (α β : EReal) : UniqueDiffOn ℝ (openInterval α β) :=
  (isOpen_openInterval α β).uniqueDiffOn

theorem uniqueDiffOn_closedInterval {α β : EReal} (h : α < β) :
    UniqueDiffOn ℝ (closedInterval α β) := by
  induction α using EReal.rec with
  | bot => induction β using EReal.rec with
    | bot => exact absurd h (lt_irrefl _)
    | coe b => rw [closedInterval_bot_coe]; exact uniqueDiffOn_Iic b
    | top => rw [closedInterval_bot_top]; exact uniqueDiffOn_univ
  | coe a => induction β using EReal.rec with
    | bot => exact absurd h not_lt_bot
    | coe b => rw [closedInterval_coe_coe]; exact uniqueDiffOn_Icc (EReal.coe_lt_coe_iff.1 h)
    | top => rw [closedInterval_coe_top]; exact uniqueDiffOn_Ici a
  | top => exact absurd h not_top_lt

theorem rightAt_neBot {α : EReal} (hα : α < ⊤) : (rightAt α).NeBot := by
  cases α
  · exact atBot_neBot
  · exact nhdsGT_neBot _
  · exact absurd hα (lt_irrefl _)

theorem leftAt_neBot {β : EReal} (hβ : ⊥ < β) : (leftAt β).NeBot := by
  cases β
  · exact absurd hβ (lt_irrefl _)
  · exact nhdsLT_neBot _
  · exact atTop_neBot

theorem eventually_mem_openInterval_rightAt {α β : EReal} (h : α < β) :
    ∀ᶠ t in rightAt α, t ∈ openInterval α β := by
  induction α using EReal.rec with
  | bot => induction β using EReal.rec with
    | bot => exact absurd h (lt_irrefl _)
    | coe b => rw [rightAt_bot, openInterval_bot_coe]; exact Iio_mem_atBot b
    | top => simp
  | coe a => induction β using EReal.rec with
    | bot => exact absurd h not_lt_bot
    | coe b =>
      rw [rightAt_coe, openInterval_coe_coe]; exact Ioo_mem_nhdsGT (EReal.coe_lt_coe_iff.1 h)
    | top => rw [rightAt_coe, openInterval_coe_top]; exact self_mem_nhdsWithin
  | top => exact absurd h not_top_lt

theorem eventually_mem_openInterval_leftAt {α β : EReal} (h : α < β) :
    ∀ᶠ t in leftAt β, t ∈ openInterval α β := by
  induction α using EReal.rec with
  | bot => induction β using EReal.rec with
    | bot => exact absurd h (lt_irrefl _)
    | coe b => rw [leftAt_coe, openInterval_bot_coe]; exact self_mem_nhdsWithin
    | top => simp
  | coe a => induction β using EReal.rec with
    | bot => exact absurd h not_lt_bot
    | coe b =>
      rw [leftAt_coe, openInterval_coe_coe]; exact Ioo_mem_nhdsLT (EReal.coe_lt_coe_iff.1 h)
    | top => rw [leftAt_top, openInterval_coe_top]; exact Ioi_mem_atTop a
  | top => exact absurd h not_top_lt

end VariationalGeometry

/-! ### Section 2.5: Positive and negative witnesses -/

section Witnesses

/-- Positive witness for `IsWeakEulerLagrangeOn` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
theorem isWeakEulerLagrangeOn_linear_witness (d : ℕ) [NeZero d] :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    IsWeakEulerLagrangeOn (fun s ↦ 1 + s ^ 2) (fun _ ↦ 0) ⊤ (fun t ↦ t • e₀) (fun _ ↦ e₀) := by
  intro e₀
  have hg0 : ∀ x : EuclideanSpace ℝ (Fin d), gradient (fun _ ↦ (0 : ℝ)) x = 0 := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.2 (by simpa using hasFDerivAt_const (0 : ℝ) x)).gradient
  refine IsWeakEulerLagrangeOn.of_classical continuousOn_const
    (by simp_rw [hg0]; exact continuousOn_const) fun t _ ↦ ?_
  rw [hg0]; exact hasDerivAt_const t (momentumField (fun s ↦ 1 + s ^ 2) e₀)

/-- Negative witness for `IsWeakEulerLagrangeOn` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
theorem not_isWeakEulerLagrangeOn_harmonic_const {d : ℕ} [NeZero d] :
    ¬ IsWeakEulerLagrangeOn (fun _ ↦ 1) (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
        ⊤ (fun _ ↦ EuclideanSpace.single 0 1) (fun _ ↦ 0) := by
  intro h; set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have hgrad : gradient (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) e₀ = e₀ :=
    (hasGradientAt_iff_hasFDerivAt.2
      (((hasStrictFDerivAt_norm_sq e₀).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv
        (by ext w; simp))).gradient
  have hint := (h.mono (U' := ⟨Ioo (-1) 1, isOpen_Ioo⟩) le_top).integral_gradient_eq_sub
    (by simpa only [momentumField_zero] using continuousOn_const)
    (t₀ := 0) (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  simp only [hgrad, momentumField_zero, sub_self, intervalIntegral.integral_const] at hint
  have he0 : e₀ = 0 := (smul_eq_zero.1 hint).resolve_left (by norm_num)
  have hnorm : ‖e₀‖ = 1 := by simp [e₀]
  rw [he0, norm_zero] at hnorm; norm_num at hnorm

/-- Positive witness for `IsSublevelSeparated` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
theorem isSublevelSeparated_doubleWell {d : ℕ} [NeZero d] :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    IsSublevelSeparated (fun x ↦ ‖x - e₀‖ ^ 2 * ‖x + e₀‖ ^ 2) 0 {-e₀} {e₀} := by
  intro e₀; have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨isClosed_singleton, isClosed_singleton, singleton_nonempty _, singleton_nonempty _,
    ?_, ?_⟩
  · ext x; simp only [mem_union, mem_singleton_iff, mem_sublevel_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases hx with rfl | rfl <;> simp
    · rcases mul_eq_zero.1 (le_antisymm hx (mul_nonneg (sq_nonneg _) (sq_nonneg _))) with h1 | h1
      · right; exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 h1))
      · left; exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (sq_eq_zero_iff.1 h1))
  · have hdist : dist (-e₀) e₀ = 2 := by
      rw [dist_eq_norm, show -e₀ - e₀ = (-2 : ℝ) • e₀ by module, norm_smul, Real.norm_eq_abs,
        he0_norm]; norm_num
    linarith [(le_setDist_iff (singleton_nonempty (-e₀)) (singleton_nonempty e₀)).2
      fun x hx y hy ↦ by rw [mem_singleton_iff.1 hx, mem_singleton_iff.1 hy, hdist]]

/-- Negative witness for `IsSublevelSeparated` on nontrivial `EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem not_exists_isSublevelSeparated_norm_sq (d : ℕ) :
    ¬ ∃ A B : Set (EuclideanSpace ℝ (Fin (d + 1))),
        IsSublevelSeparated (fun x ↦ ‖x‖ ^ 2) 0 A B := by
  rintro ⟨A, B, h⟩
  obtain ⟨x, hx⟩ := h.nonempty_left; obtain ⟨y, hy⟩ := h.nonempty_right
  have hx0 : x = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1
    (le_antisymm (h.subset_sublevel_left hx) (sq_nonneg _)))
  have hy0 : y = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1
    (le_antisymm (h.subset_sublevel_right hy) (sq_nonneg _)))
  exact h.disjoint.ne_of_mem hx hy (hx0.trans hy0.symm)

/-- Positive witness for `HasBoundedMinimization` on `EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem hasBoundedMinimization_witness (d : ℕ) :
    HasBoundedMinimization (fun q : ℝ → EuclideanSpace ℝ (Fin (d + 1)) ↦ (‖q 0‖₊ : ℝ≥0∞))
      univ 1 := by
  refine ⟨zero_lt_one, le_antisymm (le_iInf₂ fun q hq ↦ iInf₂_le q hq.1) ?_⟩
  exact le_trans (iInf₂_le 0 ⟨mem_univ _, fun _ ↦ by simp⟩) (by simp)

/-- Negative witness for `HasBoundedMinimization` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
theorem not_hasBoundedMinimization_witness {d : ℕ} [NeZero d] :
    ¬ HasBoundedMinimization (fun _ : ℝ → EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ≥0∞))
        {q | 2 ≤ ‖q 0‖} 1 := by
  rintro ⟨_, heq⟩
  let q₀ : ℝ → EuclideanSpace ℝ (Fin d) := fun _ ↦ (2 : ℝ) • EuclideanSpace.single 0 1
  have hq₀ : q₀ ∈ {q : ℝ → EuclideanSpace ℝ (Fin d) | 2 ≤ ‖q 0‖} := by simp [q₀, norm_smul]
  have hL : (⨅ q ∈ {q : ℝ → EuclideanSpace ℝ (Fin d) | 2 ≤ ‖q 0‖}, (0 : ℝ≥0∞)) = 0 :=
    le_antisymm (iInf₂_le q₀ hq₀) zero_le
  have hemp : {q ∈ {q : ℝ → EuclideanSpace ℝ (Fin d) | 2 ≤ ‖q 0‖} | ∀ t, ‖q t‖ ≤ 1} = ∅ := by
    ext q; simp only [mem_empty_iff_false, iff_false]
    rintro ⟨h2, h1⟩; change 2 ≤ ‖q 0‖ at h2; linarith [h1 0]
  rw [hL, hemp, iInf_emptyset] at heq; exact ENNReal.zero_ne_top heq

end Witnesses

end Papers.arxiv_2606_22031
