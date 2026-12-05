module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Ichida, "Minimal speed of unbounded
   traveling wave solutions for a 1D reaction-diffusion equation and their relationship with the
   dynamics at infinity", arXiv:2605.07198v1, https://arxiv.org/abs/2605.07198v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_07198/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2605_07198.PlanarODE
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cutoff Vector Fields, Perron Space, and Reduced-Flow Bounds at the Origin

Formalizes the cutoff vector fields `(fcδ, gcδ)` for the diagonalized desingularized ODE around
`E₀`, the `C¹` Perron function space `perronC1Set`, the reduced flow `redFlow` / `pflow` along
a candidate graph, and the Lipschitz, Grönwall, and variational derivative bounds needed for the
local center-manifold contraction in Yu Ichida's preprint (`arXiv:2605.07198v1`, Section 3.1)
under standard Lean axioms.

## Main declarations

* `cut₁`, `cutM₁`, `cutM₂`, `cutoff`: smooth radial cutoff and its first/second derivative bounds.
* `fc₀`, `gc₀`, `fcδ`, `gcδ`, `gcK`, `fc₁`, `fc₂`, `gc₁`, `gc₂`, `cutM₀`, `fcL`: nonlinear
  remainder terms, cutoff versions, partial derivatives, and Lipschitz/growth bounds.
* `perronC1Set`, `isClosed_perronC1Set`, `nonempty_perronC1Set`, `perron_lip`,
  `perron_abs_le`: complete metric space of `C¹` candidate graphs.
* `redField`, `redFieldDeriv`, `redFlow`, `pflow`, `pflowDeriv`: reduced center-direction ODE,
  flow estimates, variational derivative bounds, and `hasDerivAt_pflow`.

## Source correspondence

Corresponds to `arXiv-ichidayu.tex`, Subsection 3.1
(`\label{sub:UBTW-dyn1}`, `\label{eq:UBTW-dyn4}`–`\label{eq:UBTW-dyn5}`).

## Formalization Notes

None (uses the exact diagonalized vector field `diagDesingField` from `PlanarODE.lean`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff NNReal

namespace Papers.arxiv_2605_07198

/-! ### 1. Smooth Cutoff Function and Derivative Bounds -/

section Cutoff

/-- Smooth `C^∞` cutoff multiplier equal to `t` for `|t| ≤ 1/2` and `0` for `|t| ≥ 1`. -/
noncomputable def cut₁ (t : ℝ) : ℝ := t * (1 - Real.smoothTransition (4 * t ^ 2 - 1))

theorem cut₁_def : cut₁ = fun t : ℝ ↦ t * (1 - Real.smoothTransition (4 * t ^ 2 - 1)) := (rfl)

theorem cut₁_apply (t : ℝ) : cut₁ t = t * (1 - Real.smoothTransition (4 * t ^ 2 - 1)) := (rfl)

/-- Smoothness of `cut₁`. -/
theorem contDiff_cut₁ : ContDiff ℝ ∞ cut₁ :=
  contDiff_id.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)))

/-- `cut₁` acts as the identity on `[-1/2, 1/2]`. -/
theorem cut₁_eq_self {t : ℝ} (ht : |t| ≤ 2⁻¹) : cut₁ t = t := by
  have hle : 4 * t ^ 2 - 1 ≤ 0 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  rw [cut₁_apply, Real.smoothTransition.zero_of_nonpos hle, sub_zero, mul_one]

private lemma cut₁_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : cut₁ t = 0 := by
  have hge : 1 ≤ 4 * t ^ 2 - 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  rw [cut₁_apply, Real.smoothTransition.one_of_one_le hge, sub_self, mul_zero]

private lemma abs_cut₁_le_abs (t : ℝ) : |cut₁ t| ≤ |t| := by
  rw [cut₁_apply, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg t) (abs_le.mpr ⟨?_, ?_⟩) <;>
    linarith [Real.smoothTransition.nonneg (4 * t ^ 2 - 1),
      Real.smoothTransition.le_one (4 * t ^ 2 - 1)]

private lemma abs_cut₁_le_one (t : ℝ) : |cut₁ t| ≤ 1 := by
  rcases le_total |t| 1 with ht | ht
  · exact (abs_cut₁_le_abs t).trans ht
  · rw [cut₁_eq_zero ht, abs_zero]; exact zero_le_one

private lemma deriv_cut₁_eq_zero {t : ℝ} (ht : 1 < |t|) :
    deriv cut₁ t = 0 ∧ deriv (deriv cut₁) t = 0 := by
  have hev : cut₁ =ᶠ[𝓝 t] 0 := by
    have ho : IsOpen (Ioi (1 : ℝ) ∪ Iio (-1 : ℝ)) := isOpen_Ioi.union isOpen_Iio
    have hmem : t ∈ Ioi (1 : ℝ) ∪ Iio (-1 : ℝ) := by
      rcases lt_abs.mp ht with h | h
      · exact Or.inl h
      · exact Or.inr (Set.mem_Iio.mpr (by linarith))
    filter_upwards [ho.mem_nhds hmem] with u hu
    refine cut₁_eq_zero ?_
    rcases hu with h | h
    · exact (Set.mem_Ioi.mp h).le.trans (le_abs_self u)
    · exact (neg_le_abs u).trans' (by linarith [Set.mem_Iio.mp h])
  have hd : deriv cut₁ =ᶠ[𝓝 t] 0 := by
    filter_upwards [hev.eventuallyEq_nhds] with u hu
    simpa using hu.deriv_eq
  exact ⟨by simpa using hev.deriv_eq, by simpa using hd.deriv_eq⟩

/-- Uniform bound `≥ 1` on `|deriv cut₁|` over `ℝ`. -/
noncomputable def cutM₁ : ℝ := max 1 (sSup ((fun t : ℝ ↦ |deriv cut₁ t|) '' Icc (-1) 1))

theorem cutM₁_def : cutM₁ = max 1 (sSup ((fun t : ℝ ↦ |deriv cut₁ t|) '' Icc (-1) 1)) := (rfl)

/-- Uniform bound `≥ 1` on `|deriv (deriv cut₁)|` over `ℝ`. -/
noncomputable def cutM₂ : ℝ :=
  max 1 (sSup ((fun t : ℝ ↦ |deriv (deriv cut₁) t|) '' Icc (-1) 1))

theorem cutM₂_def :
    cutM₂ = max 1 (sSup ((fun t : ℝ ↦ |deriv (deriv cut₁) t|) '' Icc (-1) 1)) := (rfl)

/-- Lower bound `1 ≤ cutM₁`. -/
theorem one_le_cutM₁ : 1 ≤ cutM₁ := le_max_left _ _

/-- Lower bound `1 ≤ cutM₂`. -/
theorem one_le_cutM₂ : 1 ≤ cutM₂ := le_max_left _ _

private lemma abs_deriv_cut₁_le (t : ℝ) : |deriv cut₁ t| ≤ cutM₁ := by
  rcases le_or_gt |t| 1 with ht | hlt
  · have hbd : BddAbove ((fun u : ℝ ↦ |deriv cut₁ u|) '' Icc (-1) 1) :=
      (isCompact_Icc.image (contDiff_cut₁.continuous_deriv (by norm_num)).abs).bddAbove
    exact le_max_of_le_right (le_csSup hbd ⟨t, abs_le.mp ht, rfl⟩)
  · rw [(deriv_cut₁_eq_zero hlt).1, abs_zero]; exact le_trans zero_le_one one_le_cutM₁

private lemma abs_snd_deriv_cut₁_le (t : ℝ) : |deriv (deriv cut₁) t| ≤ cutM₂ := by
  rcases le_or_gt |t| 1 with ht | hlt
  · have hcd : ContDiff ℝ 1 (deriv cut₁) := by
      simpa using (contDiff_succ_iff_deriv.mp
        (contDiff_cut₁.of_le (by simp : (1 + 1 : ℕ∞) ≤ ∞))).2.2
    have hbd : BddAbove ((fun u : ℝ ↦ |deriv (deriv cut₁) u|) '' Icc (-1) 1) :=
      (isCompact_Icc.image (hcd.continuous_deriv (by norm_num)).abs).bddAbove
    exact le_max_of_le_right (le_csSup hbd ⟨t, abs_le.mp ht, rfl⟩)
  · rw [(deriv_cut₁_eq_zero hlt).2, abs_zero]; exact le_trans zero_le_one one_le_cutM₂

/-- Scaled smooth cutoff `cutoff δ u = δ * cut₁ (u / δ)`. -/
noncomputable def cutoff (δ u : ℝ) : ℝ := δ * cut₁ (u / δ)

theorem cutoff_def (δ : ℝ) : cutoff δ = fun u : ℝ ↦ δ * cut₁ (u / δ) := (rfl)

theorem cutoff_apply (δ u : ℝ) : cutoff δ u = δ * cut₁ (u / δ) := (rfl)

/-- `cutoff δ 0 = 0`. -/
theorem cutoff_zero (δ : ℝ) : cutoff δ 0 = 0 := by simp [cutoff_apply, cut₁_apply]

/-- `|cutoff δ u| ≤ δ` for `δ > 0`. -/
theorem abs_cutoff_le {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : |cutoff δ u| ≤ δ := by
  rw [cutoff_apply, abs_mul, abs_of_pos hδ]
  exact mul_le_of_le_one_right hδ.le (abs_cut₁_le_one _)

/-- `|cutoff δ u| ≤ |u|` for `δ > 0`. -/
theorem abs_cutoff_le_abs {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : |cutoff δ u| ≤ |u| := by
  rw [cutoff_apply, abs_mul, abs_of_pos hδ]
  exact (mul_le_mul_of_nonneg_left (abs_cut₁_le_abs _) hδ.le).trans_eq (by
    rw [abs_div, abs_of_pos hδ, mul_div_cancel₀ _ hδ.ne'])

/-- `cutoff δ u = u` whenever `|u| ≤ δ / 2`. -/
theorem cutoff_eq_self {δ u : ℝ} (hδ : 0 < δ) (hu : |u| ≤ δ / 2) : cutoff δ u = u := by
  rw [cutoff_apply, cut₁_eq_self, mul_div_cancel₀ _ hδ.ne']
  rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]; linarith

/-- Derivative of `cutoff δ` at `u` is `deriv cut₁ (u / δ)`. -/
theorem hasDerivAt_cutoff {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    HasDerivAt (cutoff δ) (deriv cut₁ (u / δ)) u := by
  have hd := ((contDiff_cut₁.differentiable (by norm_num) (u / δ)).hasDerivAt.scomp u
    ((hasDerivAt_id' u).div_const δ)).const_mul δ
  refine hd.congr_deriv ?_
  simp only [smul_eq_mul]
  field_simp [hδ.ne']

private lemma hasDerivAt_deriv_cutoff {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    HasDerivAt (deriv (cutoff δ)) (δ⁻¹ * deriv (deriv cut₁) (u / δ)) u := by
  have hdeq : deriv (cutoff δ) = fun x ↦ deriv cut₁ (x / δ) :=
    funext fun x ↦ (hasDerivAt_cutoff hδ x).deriv
  have hcd : ContDiff ℝ 1 (deriv cut₁) := by
    simpa using (contDiff_succ_iff_deriv.mp
      (contDiff_cut₁.of_le (by simp : (1 + 1 : ℕ∞) ≤ ∞))).2.2
  rw [hdeq]
  refine ((hcd.differentiable (by norm_num) (u / δ)).hasDerivAt.scomp u
    ((hasDerivAt_id' u).div_const δ)).congr_deriv ?_
  simp only [smul_eq_mul, inv_eq_one_div]

private lemma abs_deriv_cutoff_le {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : |deriv (cutoff δ) u| ≤ cutM₁ := by
  rw [(hasDerivAt_cutoff hδ u).deriv]; exact abs_deriv_cut₁_le _

private lemma lipschitzWith_cutoff {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal cutM₁) (cutoff δ) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun u ↦ (hasDerivAt_cutoff hδ u).differentiableAt) fun u ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    Real.coe_toNNReal _ (by linarith [one_le_cutM₁])]
  exact abs_deriv_cutoff_le hδ u

private lemma lipschitzWith_deriv_cutoff {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal (cutM₂ / δ)) (deriv (cutoff δ)) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun u ↦ (hasDerivAt_deriv_cutoff hδ u).differentiableAt) fun u ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    Real.coe_toNNReal _ (div_nonneg (by linarith [one_le_cutM₂]) hδ.le),
    (hasDerivAt_deriv_cutoff hδ u).deriv, abs_mul, abs_of_pos (inv_pos.mpr hδ),
    div_eq_inv_mul cutM₂ δ]
  exact mul_le_mul_of_nonneg_left (abs_snd_deriv_cut₁_le _) (inv_pos.mpr hδ).le

end Cutoff

/-! ### 2. Cutoff Nonlinearities, Partial Derivatives, and Lipschitz Bounds -/

section CutoffFields

/-- First-coordinate cubic nonlinearity `-c⁻¹ * (x + y) ^ 3` of `diagDesingField`. -/
noncomputable def fc₀ (c : ℝ) (p : ℝ × ℝ) : ℝ := -c⁻¹ * (p.1 + p.2) ^ 3

theorem fc₀_def (c : ℝ) : fc₀ c = fun p : ℝ × ℝ ↦ -c⁻¹ * (p.1 + p.2) ^ 3 := (rfl)

theorem fc₀_apply (c : ℝ) (p : ℝ × ℝ) : fc₀ c p = -c⁻¹ * (p.1 + p.2) ^ 3 := (rfl)

/-- Second-coordinate cubic nonlinearity of `diagDesingField`. -/
noncomputable def gc₀ (c s : ℝ) (p : ℝ × ℝ) : ℝ :=
  c⁻¹ * p.1 ^ 3 + (c⁻¹ - c * s) * p.2 ^ 3 +
    (3 * c⁻¹ - c * s) * p.1 ^ 2 * p.2 + (3 * c⁻¹ - 2 * c * s) * p.1 * p.2 ^ 2

theorem gc₀_def (c s : ℝ) : gc₀ c s = fun p : ℝ × ℝ ↦
    c⁻¹ * p.1 ^ 3 + (c⁻¹ - c * s) * p.2 ^ 3 +
      (3 * c⁻¹ - c * s) * p.1 ^ 2 * p.2 + (3 * c⁻¹ - 2 * c * s) * p.1 * p.2 ^ 2 := (rfl)

theorem gc₀_apply (c s : ℝ) (p : ℝ × ℝ) : gc₀ c s p =
    c⁻¹ * p.1 ^ 3 + (c⁻¹ - c * s) * p.2 ^ 3 +
      (3 * c⁻¹ - c * s) * p.1 ^ 2 * p.2 + (3 * c⁻¹ - 2 * c * s) * p.1 * p.2 ^ 2 := (rfl)

/-- Smoothly cutoff first-coordinate nonlinearity `fcδ(p) = fc₀(cutoff δ p.1, cutoff δ p.2)`. -/
noncomputable def fcδ (c δ : ℝ) (p : ℝ × ℝ) : ℝ := fc₀ c (cutoff δ p.1, cutoff δ p.2)

theorem fcδ_def (c δ : ℝ) : fcδ c δ = fun p : ℝ × ℝ ↦ fc₀ c (cutoff δ p.1, cutoff δ p.2) := (rfl)

theorem fcδ_apply (c δ : ℝ) (p : ℝ × ℝ) : fcδ c δ p = fc₀ c (cutoff δ p.1, cutoff δ p.2) := (rfl)

/-- Smoothly cutoff second-coordinate nonlinearity `gcδ(p) = gc₀(cutoff δ p.1, cutoff δ p.2)`. -/
noncomputable def gcδ (c s δ : ℝ) (p : ℝ × ℝ) : ℝ := gc₀ c s (cutoff δ p.1, cutoff δ p.2)

theorem gcδ_def (c s δ : ℝ) :
    gcδ c s δ = fun p : ℝ × ℝ ↦ gc₀ c s (cutoff δ p.1, cutoff δ p.2) := (rfl)

theorem gcδ_apply (c s δ : ℝ) (p : ℝ × ℝ) :
    gcδ c s δ p = gc₀ c s (cutoff δ p.1, cutoff δ p.2) := (rfl)

/-- Coefficient sum `gcK` bounding `|gc₀|` and `|gcδ|` in terms of `c` and `s`. -/
noncomputable def gcK (c s : ℝ) : ℝ :=
  c⁻¹ + |c⁻¹ - c * s| + |3 * c⁻¹ - c * s| + |3 * c⁻¹ - 2 * c * s|

theorem gcK_def (c s : ℝ) :
    gcK c s = c⁻¹ + |c⁻¹ - c * s| + |3 * c⁻¹ - c * s| + |3 * c⁻¹ - 2 * c * s| := (rfl)

theorem gcK_apply (c s : ℝ) :
    gcK c s = c⁻¹ + |c⁻¹ - c * s| + |3 * c⁻¹ - c * s| + |3 * c⁻¹ - 2 * c * s| := (rfl)

/-- Decomposition of `diagDesingField` into `(fc₀ p, -c * p.2 + gc₀ p)`. -/
theorem diagDesingField_eq (c s : ℝ) (p : ℝ × ℝ) :
    diagDesingField c s p = (fc₀ c p, -c * p.2 + gc₀ c s p) := by
  ext
  · simp only [diagDesingField_fst, fc₀_apply]
  · simp only [diagDesingField_snd, gc₀_apply]; ring

private lemma abs_add4_le (x y z w : ℝ) : |x + y + z + w| ≤ |x| + |y| + |z| + |w| :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)

private lemma abs_cube_sub_cube_le {δ a b : ℝ} (ha : |a| ≤ δ) (hb : |b| ≤ δ) :
    |a ^ 3 - b ^ 3| ≤ 3 * δ ^ 2 * |a - b| := by
  have hδ : 0 ≤ δ := (abs_nonneg a).trans ha
  rw [show a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) by ring, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have htri : |a ^ 2 + a * b + b ^ 2| ≤ |a| ^ 2 + |a| * |b| + |b| ^ 2 := by
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq ?_
    simp [abs_pow, abs_mul]
  calc |a ^ 2 + a * b + b ^ 2| ≤ |a| ^ 2 + |a| * |b| + |b| ^ 2 := htri
    _ ≤ δ ^ 2 + δ * δ + δ ^ 2 := by gcongr
    _ = 3 * δ ^ 2 := by ring

private lemma abs_sq_mul_sub_le {δ x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : |x₁| ≤ δ) (hx₂ : |x₂| ≤ δ) (hy₂ : |y₂| ≤ δ) :
    |x₁ ^ 2 * y₁ - x₂ ^ 2 * y₂| ≤ 3 * δ ^ 2 * max |x₁ - x₂| |y₁ - y₂| := by
  have hδ : 0 ≤ δ := (abs_nonneg x₁).trans hx₁
  let d := max |x₁ - x₂| |y₁ - y₂|
  rw [show x₁ ^ 2 * y₁ - x₂ ^ 2 * y₂ = x₁ ^ 2 * (y₁ - y₂) + (x₁ + x₂) * (x₁ - x₂) * y₂ by ring]
  calc _ ≤ |x₁| ^ 2 * |y₁ - y₂| + (|x₁| + |x₂|) * |x₁ - x₂| * |y₂| := by
        refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_pow]) ?_)
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)) (abs_nonneg _)
    _ ≤ δ ^ 2 * d + (δ + δ) * d * δ := by gcongr; exacts [le_max_right _ _, le_max_left _ _]
    _ = 3 * δ ^ 2 * d := by ring

private lemma lipschitzWith_fcδ {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal (24 * cutM₁ * c⁻¹ * δ ^ 2)) (fcδ c δ) := by
  have hM1 : 0 ≤ cutM₁ := by linarith [one_le_cutM₁]
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, fcδ_apply, fcδ_apply, fc₀_apply, fc₀_apply,
    show -c⁻¹ * (cutoff δ p.1 + cutoff δ p.2) ^ 3 -
      -c⁻¹ * (cutoff δ q.1 + cutoff δ q.2) ^ 3 =
      -c⁻¹ * ((cutoff δ p.1 + cutoff δ p.2) ^ 3 - (cutoff δ q.1 + cutoff δ q.2) ^ 3) by ring,
    abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hc)]
  have hp : |cutoff δ p.1 + cutoff δ p.2| ≤ 2 * δ :=
    (abs_add_le _ _).trans (by linarith [abs_cutoff_le hδ p.1, abs_cutoff_le hδ p.2])
  have hq : |cutoff δ q.1 + cutoff δ q.2| ≤ 2 * δ :=
    (abs_add_le _ _).trans (by linarith [abs_cutoff_le hδ q.1, abs_cutoff_le hδ q.2])
  have h1 := (lipschitzWith_cutoff hδ).dist_le_mul p.1 q.1
  have h2 := (lipschitzWith_cutoff hδ).dist_le_mul p.2 q.2
  simp only [Real.coe_toNNReal _ hM1, Real.dist_eq] at h1 h2
  have h1' : |cutoff δ p.1 - cutoff δ q.1| ≤ cutM₁ * dist p q :=
    h1.trans (mul_le_mul_of_nonneg_left (by rw [Prod.dist_eq]; exact le_max_left _ _) hM1)
  have h2' : |cutoff δ p.2 - cutoff δ q.2| ≤ cutM₁ * dist p q :=
    h2.trans (mul_le_mul_of_nonneg_left (by rw [Prod.dist_eq]; exact le_max_right _ _) hM1)
  have hdiff : |(cutoff δ p.1 + cutoff δ p.2) - (cutoff δ q.1 + cutoff δ q.2)| ≤
      2 * cutM₁ * dist p q := by
    rw [show (cutoff δ p.1 + cutoff δ p.2) - (cutoff δ q.1 + cutoff δ q.2) =
      (cutoff δ p.1 - cutoff δ q.1) + (cutoff δ p.2 - cutoff δ q.2) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  exact (mul_le_mul_of_nonneg_left ((abs_cube_sub_cube_le hp hq).trans
    (mul_le_mul_of_nonneg_left hdiff (by positivity))) (inv_pos.mpr hc).le).trans_eq (by ring)

/-- Global Lipschitz bound for `gcδ c s δ` with constant `3 * cutM₁ * gcK c s * δ ^ 2`. -/
theorem lipschitzWith_gcδ {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal (3 * cutM₁ * gcK c s * δ ^ 2)) (gcδ c s δ) := by
  have hK : 0 ≤ gcK c s := by dsimp [gcK]; positivity
  have hM1 : 0 ≤ cutM₁ := by linarith [one_le_cutM₁]
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  let a₁ := cutoff δ p.1
  let a₂ := cutoff δ q.1
  let b₁ := cutoff δ p.2
  let b₂ := cutoff δ q.2
  have ha₁ := abs_cutoff_le hδ p.1
  have ha₂ := abs_cutoff_le hδ q.1
  have hb₁ := abs_cutoff_le hδ p.2
  have hb₂ := abs_cutoff_le hδ q.2
  have h1 := (lipschitzWith_cutoff hδ).dist_le_mul p.1 q.1
  have h2 := (lipschitzWith_cutoff hδ).dist_le_mul p.2 q.2
  simp only [Real.coe_toNNReal _ hM1, Real.dist_eq] at h1 h2
  have hd : max |a₁ - a₂| |b₁ - b₂| ≤ cutM₁ * dist p q := max_le
    (h1.trans (mul_le_mul_of_nonneg_left (by rw [Prod.dist_eq]; exact le_max_left _ _) hM1))
    (h2.trans (mul_le_mul_of_nonneg_left (by rw [Prod.dist_eq]; exact le_max_right _ _) hM1))
  have hc1 := (abs_cube_sub_cube_le ha₁ ha₂).trans
    (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) hd) (by positivity))
  have hc2 := (abs_cube_sub_cube_le hb₁ hb₂).trans
    (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) hd) (by positivity))
  have hm1 := (abs_sq_mul_sub_le ha₁ ha₂ hb₂).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have hm2 := (abs_sq_mul_sub_le (y₁ := a₁) hb₁ hb₂ ha₂).trans
    (mul_le_mul_of_nonneg_left (max_comm |a₁ - a₂| |b₁ - b₂| ▸ hd) (by positivity))
  rw [gcδ_apply, gcδ_apply, gc₀_apply, gc₀_apply,
    show (c⁻¹ * a₁ ^ 3 + (c⁻¹ - c * s) * b₁ ^ 3 +
      (3 * c⁻¹ - c * s) * a₁ ^ 2 * b₁ + (3 * c⁻¹ - 2 * c * s) * a₁ * b₁ ^ 2) -
      (c⁻¹ * a₂ ^ 3 + (c⁻¹ - c * s) * b₂ ^ 3 +
        (3 * c⁻¹ - c * s) * a₂ ^ 2 * b₂ + (3 * c⁻¹ - 2 * c * s) * a₂ * b₂ ^ 2) =
      c⁻¹ * (a₁ ^ 3 - a₂ ^ 3) + (c⁻¹ - c * s) * (b₁ ^ 3 - b₂ ^ 3) +
      (3 * c⁻¹ - c * s) * (a₁ ^ 2 * b₁ - a₂ ^ 2 * b₂) +
      (3 * c⁻¹ - 2 * c * s) * (b₁ ^ 2 * a₁ - b₂ ^ 2 * a₂) by ring]
  calc _ ≤ c⁻¹ * |a₁ ^ 3 - a₂ ^ 3| + |c⁻¹ - c * s| * |b₁ ^ 3 - b₂ ^ 3| +
        |3 * c⁻¹ - c * s| * |a₁ ^ 2 * b₁ - a₂ ^ 2 * b₂| +
        |3 * c⁻¹ - 2 * c * s| * |b₁ ^ 2 * a₁ - b₂ ^ 2 * a₂| := by
        refine (abs_add4_le _ _ _ _).trans ?_
        simp only [abs_mul, abs_of_pos (inv_pos.mpr hc)]; exact le_rfl
    _ ≤ (c⁻¹ + |c⁻¹ - c * s| + |3 * c⁻¹ - c * s| + |3 * c⁻¹ - 2 * c * s|) *
        (3 * δ ^ 2 * (cutM₁ * dist p q)) := by simp only [add_mul]; gcongr
    _ = 3 * cutM₁ * gcK c s * δ ^ 2 * dist p q := by dsimp [gcK]; ring

/-- Cubic bound `|fcδ c δ (u, v)| ≤ 8 * c⁻¹ * |u| ^ 3` when `|v| ≤ |u|`. -/
theorem abs_fcδ_le {c δ u v : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hv : |v| ≤ |u|) :
    |fcδ c δ (u, v)| ≤ 8 * c⁻¹ * |u| ^ 3 := by
  have hu := abs_cutoff_le_abs hδ u
  have hv' := (abs_cutoff_le_abs hδ v).trans hv
  rw [fcδ_apply, fc₀_apply, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hc), abs_pow]
  calc c⁻¹ * |cutoff δ u + cutoff δ v| ^ 3 ≤ c⁻¹ * (2 * |u|) ^ 3 := by
        gcongr; exact (abs_add_le _ _).trans (by linarith)
    _ = 8 * c⁻¹ * |u| ^ 3 := by ring

/-- Remainder bound `|gcδ c s δ (u, v) - c⁻¹ * (cutoff δ u) ^ 3| ≤ gcK c s * |u| ^ 2 * |v|`. -/
theorem abs_gcδ_sub_le {c s δ u v : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hv : |v| ≤ |u|) :
    |gcδ c s δ (u, v) - c⁻¹ * (cutoff δ u) ^ 3| ≤ gcK c s * |u| ^ 2 * |v| := by
  let a := cutoff δ u
  let b := cutoff δ v
  have ha := abs_cutoff_le_abs hδ u
  have hb := (abs_cutoff_le_abs hδ v).trans hv
  have hbv := abs_cutoff_le_abs hδ v
  have hb3 : |b| ^ 3 ≤ |u| ^ 2 * |v| := by
    rw [pow_succ]; exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hb 2) hbv
      (abs_nonneg _) (sq_nonneg _)
  have ha2b : |a| ^ 2 * |b| ≤ |u| ^ 2 * |v| :=
    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha 2) hbv (abs_nonneg _) (sq_nonneg _)
  have hab2 : |a| * |b| ^ 2 ≤ |u| ^ 2 * |v| := by
    rw [sq |b|, sq |u|, ← mul_assoc]
    exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) (abs_nonneg _)) hbv (abs_nonneg _)
      (by positivity)
  have hKle : |c⁻¹ - c * s| + |3 * c⁻¹ - c * s| + |3 * c⁻¹ - 2 * c * s| ≤ gcK c s := by
    dsimp [gcK]; linarith [(inv_pos.mpr hc).le]
  rw [gcδ_apply, gc₀_apply, show c⁻¹ * a ^ 3 + (c⁻¹ - c * s) * b ^ 3 +
      (3 * c⁻¹ - c * s) * a ^ 2 * b + (3 * c⁻¹ - 2 * c * s) * a * b ^ 2 - c⁻¹ * a ^ 3 =
      (c⁻¹ - c * s) * b ^ 3 + (3 * c⁻¹ - c * s) * (a ^ 2 * b) +
      (3 * c⁻¹ - 2 * c * s) * (a * b ^ 2) by ring]
  calc _ ≤ |c⁻¹ - c * s| * |b| ^ 3 + |3 * c⁻¹ - c * s| * (|a| ^ 2 * |b|) +
        |3 * c⁻¹ - 2 * c * s| * (|a| * |b| ^ 2) := by
        refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq ?_
        simp [abs_mul, abs_pow]
    _ ≤ (|c⁻¹ - c * s| + |3 * c⁻¹ - c * s| + |3 * c⁻¹ - 2 * c * s|) * (|u| ^ 2 * |v|) := by
        rw [add_mul, add_mul]; gcongr
    _ ≤ gcK c s * |u| ^ 2 * |v| :=
        (mul_le_mul_of_nonneg_right hKle (mul_nonneg (sq_nonneg |u|) (abs_nonneg v))).trans_eq
          (by ring)

private lemma abs_gc₀_le {c s M : ℝ} (hc : 0 < c) {a b : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |gc₀ c s (a, b)| ≤ gcK c s * M ^ 3 := by
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  rw [gc₀_apply]
  calc _ ≤ c⁻¹ * |a| ^ 3 + |c⁻¹ - c * s| * |b| ^ 3 + |3 * c⁻¹ - c * s| * a ^ 2 * |b| +
        |3 * c⁻¹ - 2 * c * s| * |a| * b ^ 2 := by
        refine (abs_add4_le _ _ _ _).trans ?_
        simp only [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hc), sq_abs]; gcongr
    _ ≤ (c⁻¹ + |c⁻¹ - c * s| + |3 * c⁻¹ - c * s| + |3 * c⁻¹ - 2 * c * s|) * M ^ 3 := by
        rw [← sq_abs a, ← sq_abs b]; simp only [add_mul]
        calc _ ≤ c⁻¹ * M ^ 3 + |c⁻¹ - c * s| * M ^ 3 + |3 * c⁻¹ - c * s| * M ^ 2 * M +
              |3 * c⁻¹ - 2 * c * s| * M * M ^ 2 := by gcongr
          _ = _ := by ring
    _ = gcK c s * M ^ 3 := rfl

/-- Cubic bound `|gcδ c s δ (u, v)| ≤ gcK c s * |u| ^ 3` when `|v| ≤ |u|`. -/
theorem abs_gcδ_le {c s δ u v : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hv : |v| ≤ |u|) :
    |gcδ c s δ (u, v)| ≤ gcK c s * |u| ^ 3 :=
  abs_gc₀_le hc (abs_cutoff_le_abs hδ u) ((abs_cutoff_le_abs hδ v).trans hv)

/-- Uniform global bound `|gcδ c s δ p| ≤ gcK c s * δ ^ 3`. -/
theorem abs_gcδ_le_delta {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (p : ℝ × ℝ) :
    |gcδ c s δ p| ≤ gcK c s * δ ^ 3 :=
  abs_gc₀_le hc (abs_cutoff_le hδ p.1) (abs_cutoff_le hδ p.2)

/-- First partial derivative of `fcδ c δ`. -/
noncomputable def fc₁ (c δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  -3 * c⁻¹ * (cutoff δ p.1 + cutoff δ p.2) ^ 2 * deriv (cutoff δ) p.1

theorem fc₁_def (c δ : ℝ) :
    fc₁ c δ = fun p : ℝ × ℝ ↦ -3 * c⁻¹ * (cutoff δ p.1 + cutoff δ p.2) ^ 2 * deriv (cutoff δ) p.1 :=
  (rfl)

theorem fc₁_apply (c δ : ℝ) (p : ℝ × ℝ) :
    fc₁ c δ p = -3 * c⁻¹ * (cutoff δ p.1 + cutoff δ p.2) ^ 2 * deriv (cutoff δ) p.1 := (rfl)

/-- Second partial derivative of `fcδ c δ`. -/
noncomputable def fc₂ (c δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  -3 * c⁻¹ * (cutoff δ p.1 + cutoff δ p.2) ^ 2 * deriv (cutoff δ) p.2

theorem fc₂_def (c δ : ℝ) :
    fc₂ c δ = fun p : ℝ × ℝ ↦ -3 * c⁻¹ * (cutoff δ p.1 + cutoff δ p.2) ^ 2 * deriv (cutoff δ) p.2 :=
  (rfl)

theorem fc₂_apply (c δ : ℝ) (p : ℝ × ℝ) :
    fc₂ c δ p = -3 * c⁻¹ * (cutoff δ p.1 + cutoff δ p.2) ^ 2 * deriv (cutoff δ) p.2 := (rfl)

/-- First partial derivative of `gcδ c s δ`. -/
noncomputable def gc₁ (c s δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (3 * c⁻¹ * cutoff δ p.1 ^ 2 + 2 * (3 * c⁻¹ - c * s) * cutoff δ p.1 * cutoff δ p.2 +
    (3 * c⁻¹ - 2 * c * s) * cutoff δ p.2 ^ 2) * deriv (cutoff δ) p.1

theorem gc₁_def (c s δ : ℝ) : gc₁ c s δ = fun p : ℝ × ℝ ↦
    (3 * c⁻¹ * cutoff δ p.1 ^ 2 + 2 * (3 * c⁻¹ - c * s) * cutoff δ p.1 * cutoff δ p.2 +
      (3 * c⁻¹ - 2 * c * s) * cutoff δ p.2 ^ 2) * deriv (cutoff δ) p.1 := (rfl)

theorem gc₁_apply (c s δ : ℝ) (p : ℝ × ℝ) : gc₁ c s δ p =
    (3 * c⁻¹ * cutoff δ p.1 ^ 2 + 2 * (3 * c⁻¹ - c * s) * cutoff δ p.1 * cutoff δ p.2 +
      (3 * c⁻¹ - 2 * c * s) * cutoff δ p.2 ^ 2) * deriv (cutoff δ) p.1 := (rfl)

/-- Second partial derivative of `gcδ c s δ`. -/
noncomputable def gc₂ (c s δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (3 * (c⁻¹ - c * s) * cutoff δ p.2 ^ 2 + (3 * c⁻¹ - c * s) * cutoff δ p.1 ^ 2 +
    2 * (3 * c⁻¹ - 2 * c * s) * cutoff δ p.1 * cutoff δ p.2) * deriv (cutoff δ) p.2

theorem gc₂_def (c s δ : ℝ) : gc₂ c s δ = fun p : ℝ × ℝ ↦
    (3 * (c⁻¹ - c * s) * cutoff δ p.2 ^ 2 + (3 * c⁻¹ - c * s) * cutoff δ p.1 ^ 2 +
      2 * (3 * c⁻¹ - 2 * c * s) * cutoff δ p.1 * cutoff δ p.2) * deriv (cutoff δ) p.2 := (rfl)

theorem gc₂_apply (c s δ : ℝ) (p : ℝ × ℝ) : gc₂ c s δ p =
    (3 * (c⁻¹ - c * s) * cutoff δ p.2 ^ 2 + (3 * c⁻¹ - c * s) * cutoff δ p.1 ^ 2 +
      2 * (3 * c⁻¹ - 2 * c * s) * cutoff δ p.1 * cutoff δ p.2) * deriv (cutoff δ) p.2 := (rfl)

/-- Combined cutoff derivative constant `2 * cutM₁ ^ 2 + cutM₂`. -/
noncomputable def cutM₀ : ℝ := 2 * cutM₁ ^ 2 + cutM₂

theorem cutM₀_def : cutM₀ = 2 * cutM₁ ^ 2 + cutM₂ := (rfl)

private lemma abs_mul_mul_diff_le {δ M₁ M₂ d u₁ u₂ v₁ v₂ b₁ b₂ : ℝ} (hδ : 0 < δ)
    (hu₂ : |u₂| ≤ δ) (hv₁ : |v₁| ≤ δ) (hv₂ : |v₂| ≤ δ)
    (hb₁ : |b₁| ≤ M₁) (hdu : |u₁ - u₂| ≤ M₁ * d) (hdv : |v₁ - v₂| ≤ M₁ * d)
    (hdb : |b₁ - b₂| ≤ (M₂ / δ) * d) :
    |u₁ * v₁ * b₁ - u₂ * v₂ * b₂| ≤ (2 * M₁ ^ 2 + M₂) * δ * d := by
  have hM1 : 0 ≤ M₁ := (abs_nonneg _).trans hb₁
  have hMd : 0 ≤ M₁ * d := (abs_nonneg _).trans hdu
  rw [show u₁ * v₁ * b₁ - u₂ * v₂ * b₂ =
    (u₁ - u₂) * v₁ * b₁ + u₂ * (v₁ - v₂) * b₁ + u₂ * v₂ * (b₁ - b₂) by ring]
  calc _ ≤ |u₁ - u₂| * |v₁| * |b₁| + |u₂| * |v₁ - v₂| * |b₁| + |u₂| * |v₂| * |b₁ - b₂| := by
        refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq ?_
        simp [abs_mul]
    _ ≤ (M₁ * d) * δ * M₁ + δ * (M₁ * d) * M₁ + δ * δ * ((M₂ / δ) * d) := by gcongr
    _ = (2 * M₁ ^ 2 + M₂) * δ * d := by field_simp [hδ.ne']; ring

/-- Chain rule for `t ↦ fcδ c δ (t, h t)`. -/
theorem hasDerivAt_fcδ_comp {c δ : ℝ} (hδ : 0 < δ) {h g : ℝ → ℝ} {x : ℝ}
    (hh : HasDerivAt h (g x) x) :
    HasDerivAt (fun t ↦ fcδ c δ (t, h t)) (fc₁ c δ (x, h x) + fc₂ c δ (x, h x) * g x) x := by
  have h1 : HasDerivAt (fun t ↦ cutoff δ t) (deriv (cutoff δ) x) x :=
    (hasDerivAt_cutoff hδ x).congr_deriv (hasDerivAt_cutoff hδ x).deriv.symm
  have h2 : HasDerivAt (fun t ↦ cutoff δ (h t)) (deriv (cutoff δ) (h x) * g x) x :=
    ((hasDerivAt_cutoff hδ (h x)).congr_deriv (hasDerivAt_cutoff hδ (h x)).deriv.symm).comp x hh
  have hd := (((h1.add h2).pow 3).const_mul (-c⁻¹))
  exact hd.congr_deriv (by simp only [fc₁_apply, fc₂_apply, Pi.add_apply]; ring)

/-- Chain rule for `t ↦ gcδ c s δ (t, h t)`. -/
theorem hasDerivAt_gcδ_comp {c s δ : ℝ} (hδ : 0 < δ) {h g : ℝ → ℝ} {x : ℝ}
    (hh : HasDerivAt h (g x) x) :
    HasDerivAt (fun t ↦ gcδ c s δ (t, h t)) (gc₁ c s δ (x, h x) + gc₂ c s δ (x, h x) * g x) x := by
  have h1 : HasDerivAt (fun t ↦ cutoff δ t) (deriv (cutoff δ) x) x :=
    (hasDerivAt_cutoff hδ x).congr_deriv (hasDerivAt_cutoff hδ x).deriv.symm
  have h2 : HasDerivAt (fun t ↦ cutoff δ (h t)) (deriv (cutoff δ) (h x) * g x) x :=
    ((hasDerivAt_cutoff hδ (h x)).congr_deriv (hasDerivAt_cutoff hδ (h x)).deriv.symm).comp x hh
  exact (((((h1.pow 3).const_mul c⁻¹).add ((h2.pow 3).const_mul (c⁻¹ - c * s))).add
    (((h1.pow 2).const_mul (3 * c⁻¹ - c * s)).mul h2)).add
    ((h1.const_mul (3 * c⁻¹ - 2 * c * s)).mul (h2.pow 2))).congr_deriv
      (by simp only [gc₁_apply, gc₂_apply, Pi.pow_apply]; ring)

private lemma abs_fc₁_or_fc₂_le {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (p : ℝ × ℝ) :
    |fc₁ c δ p| ≤ 12 * cutM₁ * c⁻¹ * δ ^ 2 ∧ |fc₂ c δ p| ≤ 12 * cutM₁ * c⁻¹ * δ ^ 2 := by
  have hM1 : 0 ≤ cutM₁ := by linarith [one_le_cutM₁]
  have hs : |cutoff δ p.1 + cutoff δ p.2| ≤ 2 * δ :=
    (abs_add_le _ _).trans (by linarith [abs_cutoff_le hδ p.1, abs_cutoff_le hδ p.2])
  have hstep : ∀ u : ℝ, |-3 * c⁻¹ * (cutoff δ p.1 + cutoff δ p.2) ^ 2 * deriv (cutoff δ) u| ≤
      12 * cutM₁ * c⁻¹ * δ ^ 2 := fun u ↦ by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (inv_pos.mpr hc), abs_pow]
    calc 3 * c⁻¹ * |cutoff δ p.1 + cutoff δ p.2| ^ 2 * |deriv (cutoff δ) u|
        ≤ 3 * c⁻¹ * (2 * δ) ^ 2 * cutM₁ := by gcongr; exact abs_deriv_cutoff_le hδ u
      _ = 12 * cutM₁ * c⁻¹ * δ ^ 2 := by ring
  exact ⟨hstep p.1, hstep p.2⟩

/-- Pointwise bound `|gc₁ c s δ p| ≤ 3 * cutM₁ * gcK c s * δ ^ 2`. -/
theorem abs_gc₁_le {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (p : ℝ × ℝ) :
    |gc₁ c s δ p| ≤ 3 * cutM₁ * gcK c s * δ ^ 2 := by
  have ha := abs_cutoff_le hδ p.1
  have hb := abs_cutoff_le hδ p.2
  have hM1 : 0 ≤ cutM₁ := by linarith [one_le_cutM₁]
  have hK : 0 ≤ gcK c s := by dsimp [gcK]; positivity
  rw [gc₁_apply, abs_mul]
  have hab : |cutoff δ p.1| * |cutoff δ p.2| ≤ δ ^ 2 :=
    (mul_le_mul ha hb (abs_nonneg _) hδ.le).trans_eq (sq δ).symm
  have h1 : |3 * c⁻¹ * cutoff δ p.1 ^ 2 + 2 * (3 * c⁻¹ - c * s) * cutoff δ p.1 * cutoff δ p.2 +
      (3 * c⁻¹ - 2 * c * s) * cutoff δ p.2 ^ 2| ≤ 3 * gcK c s * δ ^ 2 := by
    calc _ ≤ 3 * c⁻¹ * |cutoff δ p.1| ^ 2 + 2 * |3 * c⁻¹ - c * s| *
          (|cutoff δ p.1| * |cutoff δ p.2|) + |3 * c⁻¹ - 2 * c * s| * |cutoff δ p.2| ^ 2 := by
          refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq ?_
          simp [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hc), mul_assoc]
      _ ≤ (3 * c⁻¹ + 2 * |3 * c⁻¹ - c * s| + |3 * c⁻¹ - 2 * c * s|) * δ ^ 2 := by
          simp only [add_mul]; gcongr
      _ ≤ 3 * gcK c s * δ ^ 2 := by
          dsimp [gcK]; nlinarith [(inv_pos.mpr hc).le, abs_nonneg (c⁻¹ - c * s),
            abs_nonneg (3 * c⁻¹ - c * s), abs_nonneg (3 * c⁻¹ - 2 * c * s), sq_nonneg δ]
  exact (mul_le_mul h1 (abs_deriv_cutoff_le hδ p.1) (abs_nonneg _) (by positivity)).trans_eq
    (by ring)

/-- Pointwise bound `|gc₂ c s δ p| ≤ 3 * cutM₁ * gcK c s * δ ^ 2`. -/
theorem abs_gc₂_le {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (p : ℝ × ℝ) :
    |gc₂ c s δ p| ≤ 3 * cutM₁ * gcK c s * δ ^ 2 := by
  have ha := abs_cutoff_le hδ p.1
  have hb := abs_cutoff_le hδ p.2
  have hM1 : 0 ≤ cutM₁ := by linarith [one_le_cutM₁]
  have hK : 0 ≤ gcK c s := by dsimp [gcK]; positivity
  rw [gc₂_apply, abs_mul]
  have hab : |cutoff δ p.1| * |cutoff δ p.2| ≤ δ ^ 2 :=
    (mul_le_mul ha hb (abs_nonneg _) hδ.le).trans_eq (sq δ).symm
  have h1 : |3 * (c⁻¹ - c * s) * cutoff δ p.2 ^ 2 + (3 * c⁻¹ - c * s) * cutoff δ p.1 ^ 2 +
      2 * (3 * c⁻¹ - 2 * c * s) * cutoff δ p.1 * cutoff δ p.2| ≤ 3 * gcK c s * δ ^ 2 := by
    calc _ ≤ 3 * |c⁻¹ - c * s| * |cutoff δ p.2| ^ 2 + |3 * c⁻¹ - c * s| * |cutoff δ p.1| ^ 2 +
          2 * |3 * c⁻¹ - 2 * c * s| * (|cutoff δ p.1| * |cutoff δ p.2|) := by
          refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq ?_
          simp [abs_mul, abs_pow, mul_assoc]
      _ ≤ (3 * |c⁻¹ - c * s| + |3 * c⁻¹ - c * s| + 2 * |3 * c⁻¹ - 2 * c * s|) * δ ^ 2 := by
          simp only [add_mul]; gcongr
      _ ≤ 3 * gcK c s * δ ^ 2 := by
          dsimp [gcK]; nlinarith [(inv_pos.mpr hc).le, abs_nonneg (c⁻¹ - c * s),
            abs_nonneg (3 * c⁻¹ - c * s), abs_nonneg (3 * c⁻¹ - 2 * c * s), sq_nonneg δ]
  exact (mul_le_mul h1 (abs_deriv_cutoff_le hδ p.2) (abs_nonneg _) (by positivity)).trans_eq
    (by ring)

private lemma cutoff_coord_sub {δ : ℝ} (hδ : 0 < δ) (p q : ℝ × ℝ) :
    |cutoff δ p.1 - cutoff δ q.1| ≤ cutM₁ * dist p q ∧
    |cutoff δ p.2 - cutoff δ q.2| ≤ cutM₁ * dist p q ∧
    |deriv (cutoff δ) p.1 - deriv (cutoff δ) q.1| ≤ (cutM₂ / δ) * dist p q ∧
    |deriv (cutoff δ) p.2 - deriv (cutoff δ) q.2| ≤ (cutM₂ / δ) * dist p q := by
  have hM1 : 0 ≤ cutM₁ := by linarith [one_le_cutM₁]
  have hM2 : 0 ≤ cutM₂ := by linarith [one_le_cutM₂]
  have c1 : |cutoff δ p.1 - cutoff δ q.1| ≤ cutM₁ * dist p q := by
    have h := (lipschitzWith_cutoff hδ).dist_le_mul p.1 q.1
    rw [Real.coe_toNNReal _ hM1, Real.dist_eq, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by rw [Prod.dist_eq]; exact le_max_left _ _) hM1)
  have c2 : |cutoff δ p.2 - cutoff δ q.2| ≤ cutM₁ * dist p q := by
    have h := (lipschitzWith_cutoff hδ).dist_le_mul p.2 q.2
    rw [Real.coe_toNNReal _ hM1, Real.dist_eq, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by rw [Prod.dist_eq]; exact le_max_right _ _) hM1)
  have d1 : |deriv (cutoff δ) p.1 - deriv (cutoff δ) q.1| ≤ (cutM₂ / δ) * dist p q := by
    have h := (lipschitzWith_deriv_cutoff hδ).dist_le_mul p.1 q.1
    rw [Real.coe_toNNReal _ (div_nonneg hM2 hδ.le), Real.dist_eq, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by rw [Prod.dist_eq]; exact le_max_left _ _)
      (div_nonneg hM2 hδ.le))
  have d2 : |deriv (cutoff δ) p.2 - deriv (cutoff δ) q.2| ≤ (cutM₂ / δ) * dist p q := by
    have h := (lipschitzWith_deriv_cutoff hδ).dist_le_mul p.2 q.2
    rw [Real.coe_toNNReal _ (div_nonneg hM2 hδ.le), Real.dist_eq, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by rw [Prod.dist_eq]; exact le_max_right _ _)
      (div_nonneg hM2 hδ.le))
  exact ⟨c1, c2, d1, d2⟩

private lemma abs_fc₁_or_fc₂_sub_le {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (p q : ℝ × ℝ) :
    |fc₁ c δ p - fc₁ c δ q| ≤ 12 * c⁻¹ * cutM₀ * δ * dist p q ∧
    |fc₂ c δ p - fc₂ c δ q| ≤ 12 * c⁻¹ * cutM₀ * δ * dist p q := by
  have hM1 : 0 ≤ cutM₁ := by linarith [one_le_cutM₁]
  have hM2 : 0 ≤ cutM₂ := by linarith [one_le_cutM₂]
  obtain ⟨c1, c2, d1, d2⟩ := cutoff_coord_sub hδ p q
  let s₁ := cutoff δ p.1 + cutoff δ p.2
  let s₂ := cutoff δ q.1 + cutoff δ q.2
  have hs1 : |s₁| ≤ 2 * δ :=
    (abs_add_le _ _).trans (by linarith [abs_cutoff_le hδ p.1, abs_cutoff_le hδ p.2])
  have hs2 : |s₂| ≤ 2 * δ :=
    (abs_add_le _ _).trans (by linarith [abs_cutoff_le hδ q.1, abs_cutoff_le hδ q.2])
  have hs : |s₁ - s₂| ≤ 2 * cutM₁ * dist p q := by
    rw [show s₁ - s₂ = (cutoff δ p.1 - cutoff δ q.1) + (cutoff δ p.2 - cutoff δ q.2) by
      dsimp [s₁, s₂]; ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hstep : ∀ u v : ℝ, |deriv (cutoff δ) u| ≤ cutM₁ →
      |deriv (cutoff δ) u - deriv (cutoff δ) v| ≤ (cutM₂ / δ) * dist p q →
      |-3 * c⁻¹ * s₁ ^ 2 * deriv (cutoff δ) u -
        -3 * c⁻¹ * s₂ ^ 2 * deriv (cutoff δ) v| ≤
        12 * c⁻¹ * cutM₀ * δ * dist p q := fun u v hbu hduv ↦ by
    have hmm : |s₁ ^ 2 * deriv (cutoff δ) u - s₂ ^ 2 * deriv (cutoff δ) v| ≤
        4 * cutM₀ * δ * dist p q := by
      rw [show s₁ ^ 2 * deriv (cutoff δ) u - s₂ ^ 2 * deriv (cutoff δ) v =
        (s₁ - s₂) * (s₁ + s₂) * deriv (cutoff δ) u +
          s₂ ^ 2 * (deriv (cutoff δ) u - deriv (cutoff δ) v) by ring]
      calc _ ≤ |s₁ - s₂| * (|s₁| + |s₂|) * |deriv (cutoff δ) u| +
            |s₂| ^ 2 * |deriv (cutoff δ) u - deriv (cutoff δ) v| := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_mul]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)) (abs_nonneg _)
            · rw [abs_mul, abs_pow]
        _ ≤ (2 * cutM₁ * dist p q) * (2 * δ + 2 * δ) * cutM₁ +
            (2 * δ) ^ 2 * ((cutM₂ / δ) * dist p q) := by gcongr
        _ = 4 * cutM₀ * δ * dist p q := by dsimp [cutM₀]; field_simp [hδ.ne']; ring
    rw [show -3 * c⁻¹ * s₁ ^ 2 * deriv (cutoff δ) u - -3 * c⁻¹ * s₂ ^ 2 * deriv (cutoff δ) v =
      -3 * c⁻¹ * (s₁ ^ 2 * deriv (cutoff δ) u - s₂ ^ 2 * deriv (cutoff δ) v) by ring,
      abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (inv_pos.mpr hc)]
    exact (mul_le_mul_of_nonneg_left hmm (by positivity)).trans_eq (by ring)
  exact ⟨hstep p.1 q.1 (abs_deriv_cutoff_le hδ p.1) d1,
    hstep p.2 q.2 (abs_deriv_cutoff_le hδ p.2) d2⟩

/-- Lipschitz bounds for the partial derivatives `gc₁` and `gc₂`. -/
theorem abs_gc₁_and_gc₂_sub_le {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (p q : ℝ × ℝ) :
    |gc₁ c s δ p - gc₁ c s δ q| ≤ 3 * gcK c s * cutM₀ * δ * dist p q ∧
    |gc₂ c s δ p - gc₂ c s δ q| ≤ 3 * gcK c s * cutM₀ * δ * dist p q := by
  obtain ⟨c1, c2, d1, d2⟩ := cutoff_coord_sub hδ p q
  have hmc : ∀ u₁ u₂ : ℝ, |u₁ - u₂| ≤ cutM₁ * dist p q → ∀ v₁ v₂ : ℝ, |v₁ - v₂| ≤ cutM₁ * dist p q →
      |u₂| ≤ δ → |v₁| ≤ δ → |v₂| ≤ δ → ∀ b₁ b₂ : ℝ, |b₁| ≤ cutM₁ →
      |b₁ - b₂| ≤ (cutM₂ / δ) * dist p q → |u₁ * v₁ * b₁ - u₂ * v₂ * b₂| ≤ cutM₀ * δ * dist p q :=
    fun _ _ hdu _ _ hdv hu₂ hv₁ hv₂ _ _ hb₁ hdb ↦
      abs_mul_mul_diff_le hδ hu₂ hv₁ hv₂ hb₁ hdu hdv hdb
  have hm11 := fun b₁ b₂ hb db ↦ hmc _ _ c1 _ _ c1 (abs_cutoff_le hδ q.1)
    (abs_cutoff_le hδ p.1) (abs_cutoff_le hδ q.1) b₁ b₂ hb db
  have hm12 := fun b₁ b₂ hb db ↦ hmc _ _ c1 _ _ c2 (abs_cutoff_le hδ q.1)
    (abs_cutoff_le hδ p.2) (abs_cutoff_le hδ q.2) b₁ b₂ hb db
  have hm22 := fun b₁ b₂ hb db ↦ hmc _ _ c2 _ _ c2 (abs_cutoff_le hδ q.2)
    (abs_cutoff_le hδ p.2) (abs_cutoff_le hδ q.2) b₁ b₂ hb db
  have hM1 : 0 ≤ cutM₁ := by linarith [one_le_cutM₁]
  have hM2 : 0 ≤ cutM₂ := by linarith [one_le_cutM₂]
  have hM : 0 ≤ cutM₀ * δ * dist p q := by dsimp [cutM₀]; positivity
  refine ⟨?_, ?_⟩
  · have h11 := hm11 _ _ (abs_deriv_cutoff_le hδ p.1) d1
    have h12 := hm12 _ _ (abs_deriv_cutoff_le hδ p.1) d1
    have h22 := hm22 _ _ (abs_deriv_cutoff_le hδ p.1) d1
    rw [gc₁_apply, gc₁_apply, show (3 * c⁻¹ * cutoff δ p.1 ^ 2 + 2 * (3 * c⁻¹ - c * s) *
        cutoff δ p.1 * cutoff δ p.2 + (3 * c⁻¹ - 2 * c * s) * cutoff δ p.2 ^ 2) *
        deriv (cutoff δ) p.1 -
        (3 * c⁻¹ * cutoff δ q.1 ^ 2 + 2 * (3 * c⁻¹ - c * s) * cutoff δ q.1 * cutoff δ q.2 +
        (3 * c⁻¹ - 2 * c * s) * cutoff δ q.2 ^ 2) * deriv (cutoff δ) q.1 =
        3 * c⁻¹ * (cutoff δ p.1 * cutoff δ p.1 * deriv (cutoff δ) p.1 -
          cutoff δ q.1 * cutoff δ q.1 * deriv (cutoff δ) q.1) +
        2 * (3 * c⁻¹ - c * s) * (cutoff δ p.1 * cutoff δ p.2 * deriv (cutoff δ) p.1 -
          cutoff δ q.1 * cutoff δ q.2 * deriv (cutoff δ) q.1) +
        (3 * c⁻¹ - 2 * c * s) * (cutoff δ p.2 * cutoff δ p.2 * deriv (cutoff δ) p.1 -
          cutoff δ q.2 * cutoff δ q.2 * deriv (cutoff δ) q.1) by ring]
    have hle : 3 * c⁻¹ + 2 * |3 * c⁻¹ - c * s| + |3 * c⁻¹ - 2 * c * s| ≤ 3 * gcK c s := by
      dsimp [gcK]; linarith [abs_nonneg (c⁻¹ - c * s), abs_nonneg (3 * c⁻¹ - c * s),
        abs_nonneg (3 * c⁻¹ - 2 * c * s)]
    calc _ ≤ 3 * c⁻¹ * |cutoff δ p.1 * cutoff δ p.1 * deriv (cutoff δ) p.1 -
            cutoff δ q.1 * cutoff δ q.1 * deriv (cutoff δ) q.1| +
          2 * |3 * c⁻¹ - c * s| * |cutoff δ p.1 * cutoff δ p.2 * deriv (cutoff δ) p.1 -
            cutoff δ q.1 * cutoff δ q.2 * deriv (cutoff δ) q.1| +
          |3 * c⁻¹ - 2 * c * s| * |cutoff δ p.2 * cutoff δ p.2 * deriv (cutoff δ) p.1 -
            cutoff δ q.2 * cutoff δ q.2 * deriv (cutoff δ) q.1| := by
          refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq ?_
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (inv_pos.mpr hc)]
      _ ≤ (3 * c⁻¹ + 2 * |3 * c⁻¹ - c * s| + |3 * c⁻¹ - 2 * c * s|) *
            (cutM₀ * δ * dist p q) := by simp only [add_mul]; gcongr
      _ ≤ 3 * gcK c s * cutM₀ * δ * dist p q :=
          (mul_le_mul_of_nonneg_right hle hM).trans_eq (by ring)
  · have h11 := hm11 _ _ (abs_deriv_cutoff_le hδ p.2) d2
    have h12 := hm12 _ _ (abs_deriv_cutoff_le hδ p.2) d2
    have h22 := hm22 _ _ (abs_deriv_cutoff_le hδ p.2) d2
    rw [gc₂_apply, gc₂_apply, show (3 * (c⁻¹ - c * s) * cutoff δ p.2 ^ 2 +
        (3 * c⁻¹ - c * s) * cutoff δ p.1 ^ 2 +
        2 * (3 * c⁻¹ - 2 * c * s) * cutoff δ p.1 * cutoff δ p.2) * deriv (cutoff δ) p.2 -
        (3 * (c⁻¹ - c * s) * cutoff δ q.2 ^ 2 + (3 * c⁻¹ - c * s) * cutoff δ q.1 ^ 2 +
        2 * (3 * c⁻¹ - 2 * c * s) * cutoff δ q.1 * cutoff δ q.2) * deriv (cutoff δ) q.2 =
        3 * (c⁻¹ - c * s) * (cutoff δ p.2 * cutoff δ p.2 * deriv (cutoff δ) p.2 -
          cutoff δ q.2 * cutoff δ q.2 * deriv (cutoff δ) q.2) +
        (3 * c⁻¹ - c * s) * (cutoff δ p.1 * cutoff δ p.1 * deriv (cutoff δ) p.2 -
          cutoff δ q.1 * cutoff δ q.1 * deriv (cutoff δ) q.2) +
        2 * (3 * c⁻¹ - 2 * c * s) * (cutoff δ p.1 * cutoff δ p.2 * deriv (cutoff δ) p.2 -
          cutoff δ q.1 * cutoff δ q.2 * deriv (cutoff δ) q.2) by ring]
    have hle : 3 * |c⁻¹ - c * s| + |3 * c⁻¹ - c * s| + 2 * |3 * c⁻¹ - 2 * c * s| ≤ 3 * gcK c s := by
      dsimp [gcK]; linarith [(inv_pos.mpr hc).le, abs_nonneg (c⁻¹ - c * s),
        abs_nonneg (3 * c⁻¹ - c * s), abs_nonneg (3 * c⁻¹ - 2 * c * s)]
    calc _ ≤ 3 * |c⁻¹ - c * s| * |cutoff δ p.2 * cutoff δ p.2 * deriv (cutoff δ) p.2 -
            cutoff δ q.2 * cutoff δ q.2 * deriv (cutoff δ) q.2| +
          |3 * c⁻¹ - c * s| * |cutoff δ p.1 * cutoff δ p.1 * deriv (cutoff δ) p.2 -
            cutoff δ q.1 * cutoff δ q.1 * deriv (cutoff δ) q.2| +
          2 * |3 * c⁻¹ - 2 * c * s| * |cutoff δ p.1 * cutoff δ p.2 * deriv (cutoff δ) p.2 -
            cutoff δ q.1 * cutoff δ q.2 * deriv (cutoff δ) q.2| := by
          refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq ?_
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (3 * |c⁻¹ - c * s| + |3 * c⁻¹ - c * s| + 2 * |3 * c⁻¹ - 2 * c * s|) *
            (cutM₀ * δ * dist p q) := by simp only [add_mul]; gcongr
      _ ≤ 3 * gcK c s * cutM₀ * δ * dist p q :=
          (mul_le_mul_of_nonneg_right hle hM).trans_eq (by ring)

/-- Lipschitz constant `fcL c δ = 24 * cutM₁ * c⁻¹ * δ ^ 2` for `fcδ` and `redField`. -/
noncomputable def fcL (c δ : ℝ) : ℝ := 24 * cutM₁ * c⁻¹ * δ ^ 2

theorem fcL_def (c δ : ℝ) : fcL c δ = 24 * cutM₁ * c⁻¹ * δ ^ 2 := (rfl)

theorem fcL_apply (c δ : ℝ) : fcL c δ = 24 * cutM₁ * c⁻¹ * δ ^ 2 := (rfl)

/-- Positivity `0 < fcL c δ` when `0 < c` and `0 < δ`. -/
theorem fcL_pos {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) : 0 < fcL c δ := by
  have := one_le_cutM₁; dsimp [fcL]; positivity

end CutoffFields

/-! ### 3. Perron C¹ Function Space and Reduced Flow Bounds -/

section PerronSpaceAndFlow

/-- Complete metric space of bounded `C¹` candidate graphs `(h, h')` on `ℝ` with `h 0 = 0`,
`‖h‖ ≤ δ / 2`, `‖h'‖ ≤ 1/2`, and `1`-Lipschitz derivative `h'`. -/
def perronC1Set (δ : ℝ) : Set ((ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)) :=
  { p | p.1 0 = 0 ∧ (∀ x : ℝ, HasDerivAt p.1 (p.2 x) x) ∧
    ‖p.1‖ ≤ δ / 2 ∧ ‖p.2‖ ≤ 2⁻¹ ∧ LipschitzWith 1 p.2 }

theorem perronC1Set_def (δ : ℝ) : perronC1Set δ =
    { p | p.1 0 = 0 ∧ (∀ x : ℝ, HasDerivAt p.1 (p.2 x) x) ∧
      ‖p.1‖ ≤ δ / 2 ∧ ‖p.2‖ ≤ 2⁻¹ ∧ LipschitzWith 1 p.2 } := (rfl)

@[simp, grind =] theorem mem_perronC1Set_iff {δ : ℝ} {p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)} :
    p ∈ perronC1Set δ ↔ p.1 0 = 0 ∧ (∀ x : ℝ, HasDerivAt p.1 (p.2 x) x) ∧
      ‖p.1‖ ≤ δ / 2 ∧ ‖p.2‖ ≤ 2⁻¹ ∧ LipschitzWith 1 p.2 := Iff.rfl

/-- Origin condition `p.1.1 0 = 0` for `p : perronC1Set δ`. -/
theorem perron_zero {δ : ℝ} (p : perronC1Set δ) : p.1.1 0 = 0 := p.2.1

/-- Differentiability condition `HasDerivAt p.1.1 (p.1.2 x) x` for `p : perronC1Set δ`. -/
theorem perron_hasDerivAt {δ : ℝ} (p : perronC1Set δ) (x : ℝ) :
    HasDerivAt p.1.1 (p.1.2 x) x := p.2.2.1 x

/-- Uniform bound `‖p.1.1‖ ≤ δ / 2` for `p : perronC1Set δ`. -/
theorem perron_norm_fst_le {δ : ℝ} (p : perronC1Set δ) : ‖p.1.1‖ ≤ δ / 2 := p.2.2.2.1

/-- Slope bound `‖p.1.2‖ ≤ 2⁻¹` for `p : perronC1Set δ`. -/
theorem perron_norm_snd_le {δ : ℝ} (p : perronC1Set δ) : ‖p.1.2‖ ≤ 2⁻¹ := p.2.2.2.2.1

/-- Lipschitz bound `LipschitzWith 1 p.1.2` for `p : perronC1Set δ`. -/
theorem perron_lip_snd {δ : ℝ} (p : perronC1Set δ) : LipschitzWith 1 p.1.2 := p.2.2.2.2.2

private lemma intervalIntegral_bcs_continuous (a b : ℝ) :
    Continuous fun g : ℝ →ᵇ ℝ ↦ ∫ t in a..b, g t := by
  rw [Metric.continuous_iff]; intro g ε hε
  refine ⟨ε / (|b - a| + 1), by positivity, fun g' hg' ↦ ?_⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (g'.continuous.intervalIntegrable a b)
    (g.continuous.intervalIntegrable a b)]
  have hbd : ∀ t ∈ uIoc a b, ‖g' t - g t‖ ≤ dist g' g := fun t _ ↦ by
    simpa [Real.dist_eq] using BoundedContinuousFunction.dist_coe_le_dist t (f := g') (g := g)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs] at hnorm
  calc |∫ t in a..b, (g' t - g t)| ≤ dist g' g * |b - a| := hnorm
    _ < (ε / (|b - a| + 1)) * (|b - a| + 1) := by
        rcases eq_or_lt_of_le (abs_nonneg (b - a)) with h0 | hpos
        · rw [← h0, mul_zero]; positivity
        · exact mul_lt_mul'' hg' (by linarith) dist_nonneg (abs_nonneg _)
    _ = ε := div_mul_cancel₀ _ (by positivity)

/-- Closedness of `perronC1Set δ` in `(ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)`. -/
theorem isClosed_perronC1Set (δ : ℝ) : IsClosed (perronC1Set δ) := by
  have hev : ∀ x : ℝ, Continuous fun p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) ↦ p.1 x :=
    fun x ↦ (continuous_apply x).comp (BoundedContinuousFunction.continuous_coe.comp continuous_fst)
  have hder : IsClosed { p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) | ∀ x : ℝ, HasDerivAt p.1 (p.2 x) x } := by
    have heq : { p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) | ∀ x : ℝ, HasDerivAt p.1 (p.2 x) x } =
        ⋂ x : ℝ, { p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) | p.1 x - p.1 0 = ∫ t in (0 : ℝ)..x, p.2 t } := by
      ext ⟨h, g⟩; simp only [Set.mem_iInter, Set.mem_ofPred_eq]; constructor
      · intro hp x
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hp t)
          (g.continuous.intervalIntegrable 0 x)).symm
      · intro hint x
        have hfun : (h : ℝ → ℝ) = fun u ↦ h 0 + ∫ t in (0 : ℝ)..u, g t :=
          funext fun u ↦ by linarith [hint u]
        rw [hfun]
        exact (intervalIntegral.integral_hasDerivAt_right (g.continuous.intervalIntegrable 0 x)
          (g.continuous.stronglyMeasurableAtFilter _ _) g.continuous.continuousAt).const_add _
    rw [heq]; exact isClosed_iInter fun x ↦ isClosed_eq ((hev x).sub (hev 0))
      ((intervalIntegral_bcs_continuous 0 x).comp continuous_snd)
  have hlip : IsClosed { p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) | LipschitzWith 1 p.2 } := by
    rw [show { p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) | LipschitzWith 1 p.2 } = ⋂ x : ℝ, ⋂ y : ℝ,
        { p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) | dist (p.2 x) (p.2 y) ≤ (1 : ℝ≥0) * dist x y } by
      ext p; simp [lipschitzWith_iff_dist_le_mul]]
    have hev2 : ∀ x : ℝ, Continuous fun p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) ↦ p.2 x := fun x ↦
      (continuous_apply x).comp (BoundedContinuousFunction.continuous_coe.comp continuous_snd)
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le ((hev2 x).dist (hev2 y)) continuous_const
  exact (isClosed_eq (hev 0) continuous_const).inter (hder.inter
    ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isClosed_le (continuous_norm.comp continuous_snd) continuous_const).inter hlip)))

/-- Nonemptiness of `perronC1Set δ` for `0 ≤ δ` (witnessed by `(0, 0)`). -/
theorem nonempty_perronC1Set {δ : ℝ} (hδ : 0 ≤ δ) : Nonempty (perronC1Set δ) :=
  ⟨(0, 0), rfl, fun x ↦ hasDerivAt_const x (0 : ℝ), by simp; linarith, by simp,
    LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp⟩

/-- A `perronC1Set` graph is `(1/2)`-Lipschitz. -/
theorem perron_lip {δ : ℝ} (p : perronC1Set δ) : LipschitzWith (2⁻¹ : ℝ≥0) p.1.1 := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (p.2.2.1 x).differentiableAt) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, (p.2.2.1 x).deriv]
  exact (BoundedContinuousFunction.norm_coe_le_norm p.1.2 x).trans p.2.2.2.2.1

/-- Linear growth bound `|p.1.1 x| ≤ |x| / 2` for `p : perronC1Set δ`. -/
theorem perron_abs_le {δ : ℝ} (p : perronC1Set δ) (x : ℝ) : |p.1.1 x| ≤ |x| / 2 := by
  have hd := (perron_lip p).dist_le_mul x 0
  rw [p.2.1, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hd
  simpa [NNReal.coe_inv, div_eq_mul_inv, mul_comm] using hd

/-- Reduced center-direction vector field `x ↦ fcδ c δ (x, h x)`. -/
noncomputable def redField (c δ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ := fcδ c δ (x, h x)

theorem redField_def (c δ : ℝ) (h : ℝ → ℝ) : redField c δ h = fun x ↦ fcδ c δ (x, h x) := (rfl)

theorem redField_apply (c δ : ℝ) (h : ℝ → ℝ) (x : ℝ) : redField c δ h x = fcδ c δ (x, h x) := (rfl)

/-- Spatial derivative `fc₁(x, h x) + fc₂(x, h x) * h'(x)` of `redField`. -/
noncomputable def redFieldDeriv (c δ : ℝ) (p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)) (x : ℝ) : ℝ :=
  fc₁ c δ (x, p.1 x) + fc₂ c δ (x, p.1 x) * p.2 x

theorem redFieldDeriv_def (c δ : ℝ) (p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)) :
    redFieldDeriv c δ p = fun x ↦ fc₁ c δ (x, p.1 x) + fc₂ c δ (x, p.1 x) * p.2 x := (rfl)

theorem redFieldDeriv_apply (c δ : ℝ) (p : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)) (x : ℝ) :
    redFieldDeriv c δ p x = fc₁ c δ (x, p.1 x) + fc₂ c δ (x, p.1 x) * p.2 x := (rfl)

/-- Global `fcL c δ`-Lipschitz property of `redField c δ h` when `h` is `(1/2)`-Lipschitz. -/
theorem lipschitzWith_redField {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) {h : ℝ → ℝ}
    (hh : LipschitzWith (2⁻¹ : ℝ≥0) h) :
    LipschitzWith (Real.toNNReal (fcL c δ)) (redField c δ h) := by
  change LipschitzWith _ (fcδ c δ ∘ fun x ↦ (x, h x))
  have hcomp := (lipschitzWith_fcδ hc hδ).comp (LipschitzWith.id.prodMk hh)
  rw [show (1 ⊔ (2⁻¹ : ℝ≥0)) = 1 from max_eq_left (by norm_num), mul_one] at hcomp
  exact hcomp

/-- Global flow of the reduced center-direction ODE `x' = redField c δ h x`. -/
noncomputable abbrev redFlow {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) {h : ℝ → ℝ}
    (hh : LipschitzWith (2⁻¹ : ℝ≥0) h) (x₀ : ℝ) : ℝ → ℝ :=
  ODE.globalSolution (redField c δ h) (lipschitzWith_redField hc hδ hh) x₀

theorem redFlow_def {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) {h : ℝ → ℝ}
    (hh : LipschitzWith (2⁻¹ : ℝ≥0) h) (x₀ : ℝ) :
    redFlow hc hδ hh x₀ =
      ODE.globalSolution (redField c δ h) (lipschitzWith_redField hc hδ hh) x₀ :=
  (rfl)

/-- Global flow of the reduced center-direction ODE associated to `p : perronC1Set δ`. -/
noncomputable abbrev pflow {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (p : perronC1Set δ) (x₀ : ℝ) : ℝ → ℝ := redFlow hc hδ (perron_lip p) x₀

theorem pflow_def {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (p : perronC1Set δ) (x₀ : ℝ) : pflow hc hδ p x₀ = redFlow hc hδ (perron_lip p) x₀ := (rfl)

/-- Equilibrium at `0` for `redFlow` when `h 0 = 0`. -/
theorem redFlow_zero_init {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) {h : ℝ → ℝ}
    (hh : LipschitzWith (2⁻¹ : ℝ≥0) h) (h0 : h 0 = 0) (τ : ℝ) : redFlow hc hδ hh 0 τ = 0 := by
  have hconst : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (redField c δ h 0) t := fun t ↦ by
    rw [redField_apply, h0, fcδ_apply, fc₀_apply, cutoff_zero]
    simpa using hasDerivAt_const t (0 : ℝ)
  exact (congrFun (ODE.eq_globalSolution _ (lipschitzWith_redField hc hδ hh) hconst) τ).symm

/-- Grönwall bound in initial condition `x₁, x₂` for `redFlow` on `τ ≤ 0`. -/
theorem redFlow_dist_init_le {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) {h : ℝ → ℝ}
    (hh : LipschitzWith (2⁻¹ : ℝ≥0) h) (x₁ x₂ : ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    |redFlow hc hδ hh x₁ τ - redFlow hc hδ hh x₂ τ| ≤ |x₁ - x₂| * Real.exp (-fcL c δ * τ) := by
  have hderiv : ∀ x t : ℝ, HasDerivWithinAt (fun u ↦ redFlow hc hδ hh x (-u))
      (-redField c δ h (redFlow hc hδ hh x (-t))) (Ici t) t := fun x t ↦
    (((ODE.hasDerivAt_globalSolution _ _ x (-t)).scomp t (hasDerivAt_neg t)).congr_deriv
      (by simp [smul_eq_mul])).hasDerivWithinAt
  have hgron := dist_le_of_trajectories_ODE (K := Real.toNNReal (fcL c δ))
    (v := fun _ y ↦ -redField c δ h y) (fun _ ↦ (lipschitzWith_redField hc hδ hh).neg)
    ((ODE.continuous_globalSolution_apply _ _ x₁).comp continuous_neg).continuousOn
    (fun t _ ↦ hderiv x₁ t)
    ((ODE.continuous_globalSolution_apply _ _ x₂).comp continuous_neg).continuousOn
    (fun t _ ↦ hderiv x₂ t)
    (by simp only [Function.comp_apply, neg_zero, ODE.globalSolution_zero]; exact le_rfl)
    (-τ) ⟨neg_nonneg.mpr hτ, le_rfl⟩
  simpa [Real.dist_eq, Real.coe_toNNReal _ (fcL_pos hc hδ).le, sub_zero, mul_neg, neg_neg]
    using hgron

/-- Growth bound `|redFlow ... x τ| ≤ |x| * exp (-fcL c δ * τ)` for `τ ≤ 0`. -/
theorem redFlow_abs_le {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) {h : ℝ → ℝ}
    (hh : LipschitzWith (2⁻¹ : ℝ≥0) h) (h0 : h 0 = 0) (x : ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    |redFlow hc hδ hh x τ| ≤ |x| * Real.exp (-fcL c δ * τ) := by
  simpa [redFlow_zero_init hc hδ hh h0 τ] using redFlow_dist_init_le hc hδ hh x 0 hτ

/-- Grönwall stability of `redFlow` with respect to the graph `h₁, h₂ : ℝ →ᵇ ℝ` for `τ ≤ 0`. -/
theorem redFlow_dist_h_le {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) {h₁ h₂ : ℝ →ᵇ ℝ}
    (hh₁ : LipschitzWith (2⁻¹ : ℝ≥0) h₁) (hh₂ : LipschitzWith (2⁻¹ : ℝ≥0) h₂)
    (x : ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    |redFlow hc hδ hh₁ x τ - redFlow hc hδ hh₂ x τ| ≤ dist h₁ h₂ * Real.exp (-fcL c δ * τ) := by
  have hLF := fcL_pos hc hδ
  have hderiv : ∀ (h : ℝ → ℝ) (hh : LipschitzWith (2⁻¹ : ℝ≥0) h) (t : ℝ),
      HasDerivWithinAt (fun u ↦ redFlow hc hδ hh x (-u))
        (-redField c δ h (redFlow hc hδ hh x (-t))) (Ici t) t := fun h hh t ↦
    (((ODE.hasDerivAt_globalSolution _ _ x (-t)).scomp t (hasDerivAt_neg t)).congr_deriv
      (by simp [smul_eq_mul])).hasDerivWithinAt
  have hbd₂ : ∀ t ∈ Ico 0 (-τ), dist (-redField c δ h₂ (redFlow hc hδ hh₂ x (-t)))
      (-redField c δ h₁ (redFlow hc hδ hh₂ x (-t))) ≤ fcL c δ * dist h₁ h₂ := fun t _ ↦ by
    rw [dist_neg_neg, dist_comm]
    refine ((lipschitzWith_fcδ hc hδ).dist_le_mul
      (redFlow hc hδ hh₂ x (-t), h₁ (redFlow hc hδ hh₂ x (-t)))
      (redFlow hc hδ hh₂ x (-t), h₂ (redFlow hc hδ hh₂ x (-t)))).trans ?_
    rw [← fcL_apply c δ, Real.coe_toNNReal _ hLF.le, Prod.dist_eq, dist_self,
      max_eq_right dist_nonneg]
    exact mul_le_mul_of_nonneg_left
      (BoundedContinuousFunction.dist_coe_le_dist (redFlow hc hδ hh₂ x (-t))) hLF.le
  have hgron := dist_le_of_approx_trajectories_ODE (K := Real.toNNReal (fcL c δ))
    (v := fun _ y ↦ -redField c δ h₁ y) (εf := 0) (εg := fcL c δ * dist h₁ h₂)
    (fun _ ↦ (lipschitzWith_redField hc hδ hh₁).neg)
    ((ODE.continuous_globalSolution_apply _ _ x).comp continuous_neg).continuousOn
    (fun t _ ↦ hderiv h₁ hh₁ t) (fun t _ ↦ by rw [Function.comp_apply, dist_self])
    ((ODE.continuous_globalSolution_apply _ _ x).comp continuous_neg).continuousOn
    (fun t _ ↦ hderiv h₂ hh₂ t) hbd₂
    (by simp only [Function.comp_apply, neg_zero, ODE.globalSolution_zero, dist_self]; exact le_rfl)
    (-τ) ⟨neg_nonneg.mpr hτ, le_rfl⟩
  rw [zero_add, sub_zero, gronwallBound_of_K_ne_0
    (by rw [Real.coe_toNNReal _ hLF.le]; exact hLF.ne')] at hgron
  dsimp only at hgron
  rw [zero_mul, zero_add, Real.coe_toNNReal _ hLF.le, mul_div_cancel_left₀ _ hLF.ne'] at hgron
  have hle : dist h₁ h₂ * (Real.exp (fcL c δ * -τ) - 1) ≤ dist h₁ h₂ * Real.exp (-fcL c δ * τ) := by
    rw [show fcL c δ * -τ = -fcL c δ * τ by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
  simpa [Real.dist_eq] using hgron.trans hle

/-- Cubic displacement estimate `|pflow ... x τ - x| ≤ 8 * c⁻¹ * |x| ^ 3 * (-τ) * ...`. -/
theorem redFlow_sub_self_le {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (p : perronC1Set δ)
    (x : ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    |pflow hc hδ p x τ - x| ≤ 8 * c⁻¹ * |x| ^ 3 * (-τ) * Real.exp (-3 * fcL c δ * τ) := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := τ) (b := 0)
    (fun t _ ↦ ODE.hasDerivAt_globalSolution (redField c δ p.1.1)
      (lipschitzWith_redField hc hδ (perron_lip p)) x t)
    (((lipschitzWith_redField hc hδ (perron_lip p)).continuous.comp
      (ODE.continuous_globalSolution_apply (redField c δ p.1.1)
        (lipschitzWith_redField hc hδ (perron_lip p)) x)).intervalIntegrable τ 0)
  rw [ODE.globalSolution_zero] at hFTC
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t ↦
    redField c δ p.1.1 (pflow hc hδ p x t)) (a := τ) (b := 0)
    (C := 8 * c⁻¹ * |x| ^ 3 * Real.exp (-3 * fcL c δ * τ)) fun t ht ↦ by
      rw [uIoc_of_le hτ] at ht; rw [Real.norm_eq_abs]
      have hφt := redFlow_abs_le hc hδ (perron_lip p) p.2.1 x ht.2
      have hv : |p.1.1 (pflow hc hδ p x t)| ≤ |pflow hc hδ p x t| :=
        (perron_abs_le p _).trans (by linarith [abs_nonneg (pflow hc hδ p x t)])
      calc |fcδ c δ (pflow hc hδ p x t, p.1.1 (pflow hc hδ p x t))|
          ≤ 8 * c⁻¹ * |pflow hc hδ p x t| ^ 3 := abs_fcδ_le hc hδ hv
        _ ≤ 8 * c⁻¹ * (|x| * Real.exp (-fcL c δ * t)) ^ 3 := by gcongr
        _ = 8 * c⁻¹ * |x| ^ 3 * Real.exp (-3 * fcL c δ * t) := by
            rw [mul_pow, ← Real.exp_nat_mul,
              show (↑(3 : ℕ) : ℝ) * (-fcL c δ * t) = -3 * fcL c δ * t by norm_num; ring]
            ring
        _ ≤ 8 * c⁻¹ * |x| ^ 3 * Real.exp (-3 * fcL c δ * τ) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.1, fcL_pos hc hδ]))
              (by positivity)
  rw [hFTC, Real.norm_eq_abs, abs_sub_comm, zero_sub, abs_neg, abs_of_nonpos hτ] at hnorm
  linarith [hnorm]

private lemma abs_redFieldDeriv_le {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (p : perronC1Set δ)
    (x : ℝ) : |redFieldDeriv c δ p.1 x| ≤ fcL c δ := by
  have hM1 : 0 ≤ cutM₁ := by linarith [one_le_cutM₁]
  have ⟨h1, h2⟩ := abs_fc₁_or_fc₂_le hc hδ (x, p.1.1 x)
  have hg : |p.1.2 x| ≤ 2⁻¹ :=
    (BoundedContinuousFunction.norm_coe_le_norm p.1.2 x).trans p.2.2.2.2.1
  calc |fc₁ c δ (x, p.1.1 x) + fc₂ c δ (x, p.1.1 x) * p.1.2 x|
      ≤ |fc₁ c δ (x, p.1.1 x)| + |fc₂ c δ (x, p.1.1 x)| * |p.1.2 x| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul])
    _ ≤ 12 * cutM₁ * c⁻¹ * δ ^ 2 + (12 * cutM₁ * c⁻¹ * δ ^ 2) * 2⁻¹ := by gcongr
    _ ≤ fcL c δ := by
        have hpos : 0 ≤ cutM₁ * c⁻¹ * δ ^ 2 := by positivity
        dsimp [fcL]; linarith

/-- Difference bound for `redFieldDeriv` across candidate graphs and basepoints. -/
theorem redFieldDeriv_diff_le {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (p₁ p₂ : perronC1Set δ) (x₁ x₂ : ℝ) :
    |redFieldDeriv c δ p₁.1 x₁ - redFieldDeriv c δ p₂.1 x₂| ≤
      (24 * c⁻¹ * cutM₀ * δ + fcL c δ) * max |x₁ - x₂| |p₁.1.1 x₁ - p₂.1.1 x₂| +
        fcL c δ * dist p₁.1.2 p₂.1.2 := by
  have hM1 : 0 ≤ cutM₁ := by linarith [one_le_cutM₁]
  have hM2 : 0 ≤ cutM₂ := by linarith [one_le_cutM₂]
  have hM : 0 ≤ cutM₀ := by dsimp [cutM₀]; positivity
  let d := max |x₁ - x₂| |p₁.1.1 x₁ - p₂.1.1 x₂|
  have hdd : 0 ≤ d := le_trans (abs_nonneg _) (le_max_left _ _)
  have hdist : dist (x₁, p₁.1.1 x₁) (x₂, p₂.1.1 x₂) = d := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have ⟨hf1, hf2⟩ := abs_fc₁_or_fc₂_sub_le hc hδ (x₁, p₁.1.1 x₁) (x₂, p₂.1.1 x₂)
  rw [hdist] at hf1 hf2
  have hF2 := (abs_fc₁_or_fc₂_le hc hδ (x₂, p₂.1.1 x₂)).2
  have hg1 : |p₁.1.2 x₁| ≤ 2⁻¹ :=
    (BoundedContinuousFunction.norm_coe_le_norm p₁.1.2 x₁).trans p₁.2.2.2.2.1
  have hgp : |p₁.1.2 x₁ - p₂.1.2 x₂| ≤ d + dist p₁.1.2 p₂.1.2 := by
    have h1 := p₁.2.2.2.2.2.dist_le_mul x₁ x₂
    have h2 := BoundedContinuousFunction.dist_coe_le_dist x₂ (f := p₁.1.2) (g := p₂.1.2)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1 h2
    exact (abs_sub_le _ _ _).trans (add_le_add (h1.trans (le_max_left _ _)) h2)
  rw [redFieldDeriv_apply, redFieldDeriv_apply, show (fc₁ c δ (x₁, p₁.1.1 x₁) +
      fc₂ c δ (x₁, p₁.1.1 x₁) * p₁.1.2 x₁) -
      (fc₁ c δ (x₂, p₂.1.1 x₂) + fc₂ c δ (x₂, p₂.1.1 x₂) * p₂.1.2 x₂) =
      (fc₁ c δ (x₁, p₁.1.1 x₁) - fc₁ c δ (x₂, p₂.1.1 x₂)) + (fc₂ c δ (x₁, p₁.1.1 x₁) -
        fc₂ c δ (x₂, p₂.1.1 x₂)) * p₁.1.2 x₁ + fc₂ c δ (x₂, p₂.1.1 x₂) * (p₁.1.2 x₁ - p₂.1.2 x₂) by
      ring]
  have htri : |fc₁ c δ (x₁, p₁.1.1 x₁) - fc₁ c δ (x₂, p₂.1.1 x₂) +
      (fc₂ c δ (x₁, p₁.1.1 x₁) - fc₂ c δ (x₂, p₂.1.1 x₂)) * p₁.1.2 x₁ +
      fc₂ c δ (x₂, p₂.1.1 x₂) * (p₁.1.2 x₁ - p₂.1.2 x₂)| ≤
      |fc₁ c δ (x₁, p₁.1.1 x₁) - fc₁ c δ (x₂, p₂.1.1 x₂)| +
      |fc₂ c δ (x₁, p₁.1.1 x₁) - fc₂ c δ (x₂, p₂.1.1 x₂)| * |p₁.1.2 x₁| +
      |fc₂ c δ (x₂, p₂.1.1 x₂)| * |p₁.1.2 x₁ - p₂.1.2 x₂| := by
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq ?_
    simp [abs_mul]
  calc _ ≤ _ := htri
    _ ≤ 12 * c⁻¹ * cutM₀ * δ * d + (12 * c⁻¹ * cutM₀ * δ * d) * 2⁻¹ +
        (12 * cutM₁ * c⁻¹ * δ ^ 2) * (d + dist p₁.1.2 p₂.1.2) := by gcongr
    _ ≤ (24 * c⁻¹ * cutM₀ * δ + fcL c δ) * d + fcL c δ * dist p₁.1.2 p₂.1.2 := by
        have h1 : 0 ≤ c⁻¹ * cutM₀ * δ * d := by positivity
        have h2 : 0 ≤ cutM₁ * c⁻¹ * δ ^ 2 * d := by positivity
        have h3 : 0 ≤ cutM₁ * c⁻¹ * δ ^ 2 * dist p₁.1.2 p₂.1.2 := by positivity
        dsimp [fcL]; linarith

/-- Continuity of `redFieldDeriv c δ p.1`. -/
theorem continuous_redFieldDeriv {c δ : ℝ} (hδ : 0 < δ) (p : perronC1Set δ) :
    Continuous (redFieldDeriv c δ p.1) := by
  have hcut : Continuous (cutoff δ) :=
    continuous_const.mul (contDiff_cut₁.continuous.comp (continuous_id.div_const δ))
  have hdcut : Continuous (deriv (cutoff δ)) := by
    rw [show deriv (cutoff δ) = fun x ↦ deriv cut₁ (x / δ) from
      funext fun x ↦ (hasDerivAt_cutoff hδ x).deriv]
    exact (contDiff_cut₁.continuous_deriv (by norm_num)).comp (continuous_id.div_const δ)
  have hp1 := p.1.1.continuous
  have hp2 := p.1.2.continuous
  refine (((continuous_const.mul ((hcut.add (hcut.comp hp1)).pow 2)).mul hdcut)).add
    (((continuous_const.mul ((hcut.add (hcut.comp hp1)).pow 2)).mul (hdcut.comp hp1)).mul hp2)

/-- Variational derivative `∂_{x₀} pflow(x₀, τ) = exp (∫₀^τ redFieldDeriv ...)`. -/
noncomputable def pflowDeriv {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (p : perronC1Set δ) (x₀ τ : ℝ) : ℝ :=
  Real.exp (∫ u in (0 : ℝ)..τ, redFieldDeriv c δ p.1 (pflow hc hδ p x₀ u))

theorem pflowDeriv_def {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (p : perronC1Set δ) (x₀ : ℝ) :
    pflowDeriv hc hδ p x₀ =
      fun τ : ℝ ↦ Real.exp (∫ u in (0 : ℝ)..τ, redFieldDeriv c δ p.1 (pflow hc hδ p x₀ u)) :=
  (rfl)

theorem pflowDeriv_apply {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (p : perronC1Set δ) (x₀ τ : ℝ) :
    pflowDeriv hc hδ p x₀ τ =
      Real.exp (∫ u in (0 : ℝ)..τ, redFieldDeriv c δ p.1 (pflow hc hδ p x₀ u)) := (rfl)

/-- Positivity `0 < pflowDeriv hc hδ p x₀ τ`. -/
theorem pflowDeriv_pos {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (p : perronC1Set δ) (x₀ τ : ℝ) : 0 < pflowDeriv hc hδ p x₀ τ := Real.exp_pos _

/-- Exponential bound `pflowDeriv hc hδ p x₀ τ ≤ exp (-fcL c δ * τ)` for `τ ≤ 0`. -/
theorem pflowDeriv_le {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (p : perronC1Set δ) (x₀ : ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    pflowDeriv hc hδ p x₀ τ ≤ Real.exp (-fcL c δ * τ) := by
  rw [pflowDeriv_apply, Real.exp_le_exp, intervalIntegral.integral_symm,
    show -fcL c δ * τ = fcL c δ * (-τ) by ring]
  have hcont : Continuous fun u ↦ -redFieldDeriv c δ p.1 (pflow hc hδ p x₀ u) :=
    ((continuous_redFieldDeriv hδ p).comp (ODE.continuous_globalSolution_apply _ _ x₀)).neg
  have hle : ∫ u in τ..0, (-redFieldDeriv c δ p.1 (pflow hc hδ p x₀ u)) ≤
      ∫ _ in τ..0, fcL c δ :=
    intervalIntegral.integral_mono_on hτ (hcont.intervalIntegrable τ 0)
      (continuous_const.intervalIntegrable τ 0)
      fun u _ ↦ (neg_le_abs _).trans (abs_redFieldDeriv_le hc hδ p _)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const, smul_eq_mul, zero_sub]
    at hle
  linarith

private lemma abs_exp_sub_exp_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)), neg_sub,
    abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
      Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
    rw [← hslope]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (hξ.2.le.trans hb)) (sub_nonneg.mpr hab)

/-- Difference bound for `pflowDeriv` across candidate graphs and basepoints for `τ ≤ 0`. -/
theorem pflowDeriv_diff_le {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (p₁ p₂ : perronC1Set δ) (x₁ x₂ : ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    |pflowDeriv hc hδ p₁ x₁ τ - pflowDeriv hc hδ p₂ x₂ τ| ≤
      (-τ) * Real.exp (-2 * fcL c δ * τ) *
        ((24 * c⁻¹ * cutM₀ * δ + fcL c δ) * (|x₁ - x₂| + dist p₁.1.1 p₂.1.1) +
          fcL c δ * dist p₁.1.2 p₂.1.2) := by
  have hM1 : 0 ≤ cutM₁ := by linarith [one_le_cutM₁]
  have hM2 : 0 ≤ cutM₂ := by linarith [one_le_cutM₂]
  let a₁ := fun u ↦ redFieldDeriv c δ p₁.1 (pflow hc hδ p₁ x₁ u)
  let a₂ := fun u ↦ redFieldDeriv c δ p₂.1 (pflow hc hδ p₂ x₂ u)
  have hc1 : Continuous a₁ :=
    (continuous_redFieldDeriv hδ p₁).comp (ODE.continuous_globalSolution_apply _ _ x₁)
  have hc2 : Continuous a₂ :=
    (continuous_redFieldDeriv hδ p₂).comp (ODE.continuous_globalSolution_apply _ _ x₂)
  have hbd1 : ∫ u in (0 : ℝ)..τ, a₁ u ≤ -fcL c δ * τ :=
    Real.exp_le_exp.mp (pflowDeriv_le hc hδ p₁ x₁ hτ)
  have hbd2 : ∫ u in (0 : ℝ)..τ, a₂ u ≤ -fcL c δ * τ :=
    Real.exp_le_exp.mp (pflowDeriv_le hc hδ p₂ x₂ hτ)
  have hexp := abs_exp_sub_exp_le hbd1 hbd2
  let D : ℝ := (|x₁ - x₂| + dist p₁.1.1 p₂.1.1) * Real.exp (-fcL c δ * τ)
  have hD : 0 ≤ D := by positivity
  have hdiff : ∀ u ∈ uIoc τ 0, ‖a₁ u - a₂ u‖ ≤
      ((24 * c⁻¹ * cutM₀ * δ + fcL c δ) * (|x₁ - x₂| + dist p₁.1.1 p₂.1.1) +
        fcL c δ * dist p₁.1.2 p₂.1.2) * Real.exp (-fcL c δ * τ) := fun u hu ↦ by
    rw [uIoc_of_le hτ] at hu; rw [Real.norm_eq_abs]
    let φ₁ := pflow hc hδ p₁ x₁ u
    let φ₂ := pflow hc hδ p₂ x₂ u
    have hφ1 := redFlow_dist_init_le hc hδ (perron_lip p₁) x₁ x₂ hu.2
    have hφ2 := redFlow_dist_h_le hc hδ (perron_lip p₁) (perron_lip p₂) x₂ hu.2
    have hexp' : Real.exp (-fcL c δ * u) ≤ Real.exp (-fcL c δ * τ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu.1.le (neg_nonpos.mpr (fcL_pos hc hδ).le))
    have hexp1 : 1 ≤ Real.exp (-fcL c δ * τ) := Real.one_le_exp
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (fcL_pos hc hδ).le) hτ)
    have hφ : |φ₁ - φ₂| ≤ D := (abs_sub_le _ _ _).trans ((add_le_add hφ1 hφ2).trans (by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_left hexp' (by positivity)))
    have hh12 : |p₁.1.1 φ₁ - p₂.1.1 φ₂| ≤ (3 / 2) * D := by
      have hl := (perron_lip p₁).dist_le_mul φ₁ φ₂
      have hb := BoundedContinuousFunction.dist_coe_le_dist φ₂ (f := p₁.1.1) (g := p₂.1.1)
      simp only [NNReal.coe_inv, NNReal.coe_ofNat, Real.dist_eq] at hl hb
      have h1 : |p₁.1.1 φ₁ - p₁.1.1 φ₂| ≤ (1 / 2) * D :=
        hl.trans (mul_le_mul_of_nonneg_left hφ (by norm_num) |>.trans_eq (by ring))
      have h2 : |p₁.1.1 φ₂ - p₂.1.1 φ₂| ≤ D := by
        have hle := hb.trans (le_mul_of_one_le_right dist_nonneg hexp1)
        exact hle.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (abs_nonneg _)) (Real.exp_pos _).le)
      exact (abs_sub_le _ (p₁.1.1 φ₂) _).trans (by linarith)
    let s₁ := cutoff δ φ₁ + cutoff δ (p₁.1.1 φ₁)
    let s₂ := cutoff δ φ₂ + cutoff δ (p₂.1.1 φ₂)
    have hs1 : |s₁| ≤ 2 * δ :=
      (abs_add_le _ _).trans (by linarith [abs_cutoff_le hδ φ₁, abs_cutoff_le hδ (p₁.1.1 φ₁)])
    have hs2 : |s₂| ≤ 2 * δ :=
      (abs_add_le _ _).trans (by linarith [abs_cutoff_le hδ φ₂, abs_cutoff_le hδ (p₂.1.1 φ₂)])
    have hcφ : |cutoff δ φ₁ - cutoff δ φ₂| ≤ cutM₁ * D := by
      have h := (lipschitzWith_cutoff hδ).dist_le_mul φ₁ φ₂
      rw [Real.coe_toNNReal _ hM1, Real.dist_eq, Real.dist_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_left hφ hM1)
    have hch : |cutoff δ (p₁.1.1 φ₁) - cutoff δ (p₂.1.1 φ₂)| ≤ (3 / 2) * cutM₁ * D := by
      have h := (lipschitzWith_cutoff hδ).dist_le_mul (p₁.1.1 φ₁) (p₂.1.1 φ₂)
      rw [Real.coe_toNNReal _ hM1, Real.dist_eq, Real.dist_eq] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hh12 hM1).trans_eq (by ring))
    have hs : |s₁ - s₂| ≤ (5 / 2) * cutM₁ * D := by
      rw [show s₁ - s₂ = (cutoff δ φ₁ - cutoff δ φ₂) +
        (cutoff δ (p₁.1.1 φ₁) - cutoff δ (p₂.1.1 φ₂)) by dsimp [s₁, s₂]; ring]
      exact (abs_add_le _ _).trans (by linarith)
    have hdφ : |deriv (cutoff δ) φ₁ - deriv (cutoff δ) φ₂| ≤ (cutM₂ / δ) * D := by
      have h := (lipschitzWith_deriv_cutoff hδ).dist_le_mul φ₁ φ₂
      rw [Real.coe_toNNReal _ (div_nonneg hM2 hδ.le), Real.dist_eq, Real.dist_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_left hφ (div_nonneg hM2 hδ.le))
    have hdh : |deriv (cutoff δ) (p₁.1.1 φ₁) - deriv (cutoff δ) (p₂.1.1 φ₂)| ≤
        (3 / 2) * (cutM₂ / δ) * D := by
      have h := (lipschitzWith_deriv_cutoff hδ).dist_le_mul (p₁.1.1 φ₁) (p₂.1.1 φ₂)
      rw [Real.coe_toNNReal _ (div_nonneg hM2 hδ.le), Real.dist_eq, Real.dist_eq] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hh12 (div_nonneg hM2 hδ.le)).trans_eq (by ring))
    have hsq_diff : ∀ {b₁ b₂ k : ℝ}, 0 ≤ k → |b₁| ≤ cutM₁ →
        |b₁ - b₂| ≤ k * (cutM₂ / δ) * D →
        |-3 * c⁻¹ * s₁ ^ 2 * b₁ - -3 * c⁻¹ * s₂ ^ 2 * b₂| ≤
          (30 * cutM₁ ^ 2 + 12 * k * cutM₂) * c⁻¹ * δ * D := fun {b₁ b₂ k} _ hb₁ hdb ↦ by
      have hmm : |s₁ ^ 2 * b₁ - s₂ ^ 2 * b₂| ≤ (10 * cutM₁ ^ 2 + 4 * k * cutM₂) * δ * D := by
        rw [show s₁ ^ 2 * b₁ - s₂ ^ 2 * b₂ = (s₁ - s₂) * (s₁ + s₂) * b₁ + s₂ ^ 2 * (b₁ - b₂)
          by ring]
        calc _ ≤ |s₁ - s₂| * (|s₁| + |s₂|) * |b₁| + |s₂| ^ 2 * |b₁ - b₂| := by
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [abs_mul, abs_mul]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)) (abs_nonneg _)
              · rw [abs_mul, abs_pow]
          _ ≤ ((5 / 2) * cutM₁ * D) * (2 * δ + 2 * δ) * cutM₁ +
              (2 * δ) ^ 2 * (k * (cutM₂ / δ) * D) := by gcongr
          _ = (10 * cutM₁ ^ 2 + 4 * k * cutM₂) * δ * D := by field_simp [hδ.ne']; ring
      rw [show -3 * c⁻¹ * s₁ ^ 2 * b₁ - -3 * c⁻¹ * s₂ ^ 2 * b₂ =
          -3 * c⁻¹ * (s₁ ^ 2 * b₁ - s₂ ^ 2 * b₂) by ring,
        abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (inv_pos.mpr hc)]
      exact (mul_le_mul_of_nonneg_left hmm (by positivity)).trans_eq (by ring)
    have hf1 : |fc₁ c δ (φ₁, p₁.1.1 φ₁) - fc₁ c δ (φ₂, p₂.1.1 φ₂)| ≤
        (30 * cutM₁ ^ 2 + 12 * cutM₂) * c⁻¹ * δ * D := by
      rw [fc₁_apply, fc₁_apply]
      exact (hsq_diff zero_le_one (abs_deriv_cutoff_le hδ φ₁)
        (by simpa only [one_mul] using hdφ)).trans_eq (by ring)
    have hf2 : |fc₂ c δ (φ₁, p₁.1.1 φ₁) - fc₂ c δ (φ₂, p₂.1.1 φ₂)| ≤
        (30 * cutM₁ ^ 2 + 18 * cutM₂) * c⁻¹ * δ * D := by
      rw [fc₂_apply, fc₂_apply]
      exact (hsq_diff (k := 3 / 2) (by norm_num) (abs_deriv_cutoff_le hδ (p₁.1.1 φ₁))
        hdh).trans_eq (by ring)
    have hF2 := (abs_fc₁_or_fc₂_le hc hδ (φ₂, p₂.1.1 φ₂)).2
    have hg1 : |p₁.1.2 φ₁| ≤ 2⁻¹ :=
      (BoundedContinuousFunction.norm_coe_le_norm p₁.1.2 φ₁).trans p₁.2.2.2.2.1
    have hgp : |p₁.1.2 φ₁ - p₂.1.2 φ₂| ≤ D + dist p₁.1.2 p₂.1.2 * Real.exp (-fcL c δ * τ) := by
      have h1 := p₁.2.2.2.2.2.dist_le_mul φ₁ φ₂
      have h2 := BoundedContinuousFunction.dist_coe_le_dist φ₂ (f := p₁.1.2) (g := p₂.1.2)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1 h2
      exact (abs_sub_le _ _ _).trans (add_le_add (h1.trans hφ)
        (h2.trans (le_mul_of_one_le_right dist_nonneg hexp1)))
    have htri : |a₁ u - a₂ u| ≤
        |fc₁ c δ (φ₁, p₁.1.1 φ₁) - fc₁ c δ (φ₂, p₂.1.1 φ₂)| +
        |fc₂ c δ (φ₁, p₁.1.1 φ₁) - fc₂ c δ (φ₂, p₂.1.1 φ₂)| * |p₁.1.2 φ₁| +
        |fc₂ c δ (φ₂, p₂.1.1 φ₂)| * |p₁.1.2 φ₁ - p₂.1.2 φ₂| := by
      dsimp only [a₁, a₂]; rw [redFieldDeriv_apply, redFieldDeriv_apply, show
        (fc₁ c δ (φ₁, p₁.1.1 φ₁) + fc₂ c δ (φ₁, p₁.1.1 φ₁) * p₁.1.2 φ₁) -
        (fc₁ c δ (φ₂, p₂.1.1 φ₂) + fc₂ c δ (φ₂, p₂.1.1 φ₂) * p₂.1.2 φ₂) =
        (fc₁ c δ (φ₁, p₁.1.1 φ₁) - fc₁ c δ (φ₂, p₂.1.1 φ₂)) +
        (fc₂ c δ (φ₁, p₁.1.1 φ₁) - fc₂ c δ (φ₂, p₂.1.1 φ₂)) * p₁.1.2 φ₁ +
        fc₂ c δ (φ₂, p₂.1.1 φ₂) * (p₁.1.2 φ₁ - p₂.1.2 φ₂) by ring]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq ?_
      simp [abs_mul]
    calc |a₁ u - a₂ u| ≤ _ := htri
      _ ≤ (30 * cutM₁ ^ 2 + 12 * cutM₂) * c⁻¹ * δ * D +
            ((30 * cutM₁ ^ 2 + 18 * cutM₂) * c⁻¹ * δ * D) * 2⁻¹ +
            (12 * cutM₁ * c⁻¹ * δ ^ 2) * (D + dist p₁.1.2 p₂.1.2 * Real.exp (-fcL c δ * τ)) := by
            gcongr
      _ ≤ (24 * c⁻¹ * cutM₀ * δ + 24 * cutM₁ * c⁻¹ * δ ^ 2) * D +
            (24 * cutM₁ * c⁻¹ * δ ^ 2) * (dist p₁.1.2 p₂.1.2 * Real.exp (-fcL c δ * τ)) := by
          have h1 : 0 ≤ cutM₁ ^ 2 * c⁻¹ * δ * D := by positivity
          have h2 : 0 ≤ cutM₂ * c⁻¹ * δ * D := by positivity
          have h3 : 0 ≤ cutM₁ * c⁻¹ * δ ^ 2 * D := by positivity
          have h4 : 0 ≤ cutM₁ * c⁻¹ * δ ^ 2 * (dist p₁.1.2 p₂.1.2 * Real.exp (-fcL c δ * τ)) := by
            positivity
          dsimp only [cutM₀]; linarith
      _ = ((24 * c⁻¹ * cutM₀ * δ + fcL c δ) * (|x₁ - x₂| + dist p₁.1.1 p₂.1.1) +
            fcL c δ * dist p₁.1.2 p₂.1.2) * Real.exp (-fcL c δ * τ) := by
          rw [← fcL_apply c δ]; dsimp only [D]; ring
  have hint : |(∫ u in (0 : ℝ)..τ, a₁ u) - ∫ u in (0 : ℝ)..τ, a₂ u| ≤
      ((24 * c⁻¹ * cutM₀ * δ + fcL c δ) * (|x₁ - x₂| + dist p₁.1.1 p₂.1.1) +
        fcL c δ * dist p₁.1.2 p₂.1.2) * Real.exp (-fcL c δ * τ) * (-τ) := by
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 τ) (hc2.intervalIntegrable 0 τ),
      intervalIntegral.integral_symm, abs_neg]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hdiff
    rw [Real.norm_eq_abs, zero_sub, abs_neg, abs_of_nonpos hτ] at hnorm
    linarith [hnorm]
  have hexp2 : Real.exp (-fcL c δ * τ) * Real.exp (-fcL c δ * τ) = Real.exp (-2 * fcL c δ * τ) := by
    rw [← Real.exp_add]; congr 1; ring
  calc |pflowDeriv hc hδ p₁ x₁ τ - pflowDeriv hc hδ p₂ x₂ τ|
      ≤ Real.exp (-fcL c δ * τ) * |(∫ u in (0 : ℝ)..τ, a₁ u) - ∫ u in (0 : ℝ)..τ, a₂ u| := hexp
    _ ≤ Real.exp (-fcL c δ * τ) * (((24 * c⁻¹ * cutM₀ * δ + fcL c δ) *
          (|x₁ - x₂| + dist p₁.1.1 p₂.1.1) + fcL c δ * dist p₁.1.2 p₂.1.2) *
          Real.exp (-fcL c δ * τ) * (-τ)) := mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le
    _ = (-τ) * (Real.exp (-fcL c δ * τ) * Real.exp (-fcL c δ * τ)) *
          ((24 * c⁻¹ * cutM₀ * δ + fcL c δ) * (|x₁ - x₂| + dist p₁.1.1 p₂.1.1) +
            fcL c δ * dist p₁.1.2 p₂.1.2) := by ring
    _ = _ := by rw [hexp2]

/-- Spatial differentiability `HasDerivAt (fun x ↦ pflow hc hδ p x τ) (pflowDeriv ...) x₀`. -/
theorem hasDerivAt_pflow {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (p : perronC1Set δ)
    (x₀ : ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    HasDerivAt (fun x ↦ pflow hc hδ p x τ) (pflowDeriv hc hδ p x₀ τ) x₀ := by
  let t : ℝ := -τ
  have ht : 0 ≤ t := neg_nonneg.mpr hτ
  let ψ : ℝ → ℝ → ℝ := fun x u ↦ pflow hc hδ p x (-u)
  let a : ℝ → ℝ := fun u ↦ redFieldDeriv c δ p.1 (ψ x₀ u)
  let v : ℝ → ℝ := fun u ↦ pflowDeriv hc hδ p x₀ (-u)
  have hψ_deriv : ∀ x u : ℝ, HasDerivAt (ψ x) (-redField c δ p.1.1 (ψ x u)) u := fun x u ↦
    ((ODE.hasDerivAt_globalSolution _ _ x (-u)).scomp u (hasDerivAt_neg u)).congr_deriv
      (by dsimp only [ψ, pflow, redFlow]; simp [smul_eq_mul])
  have ha_cont : Continuous a :=
    (continuous_redFieldDeriv hδ p).comp
      ((ODE.continuous_globalSolution_apply _ _ x₀).comp continuous_neg)
  have hv_eq : ∀ u : ℝ, v u = Real.exp (-∫ s in (0 : ℝ)..u, a s) := fun u ↦ by
    dsimp only [v, pflowDeriv]
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun s ↦ redFieldDeriv c δ p.1 (pflow hc hδ p x₀ s)) (a := 0) (b := u)
    rw [neg_zero, intervalIntegral.integral_symm 0 (-u)] at hcomp
    have hcomp' : ∫ s in (0 : ℝ)..-u, redFieldDeriv c δ p.1 (pflow hc hδ p x₀ s) =
        -∫ x in (0 : ℝ)..u, a x := by
      dsimp only [a, ψ]; linarith
    exact congrArg Real.exp hcomp'
  have hv_deriv : ∀ u : ℝ, HasDerivAt v (-a u * v u) u := fun u ↦ by
    rw [show v = fun y ↦ Real.exp (-∫ s in (0 : ℝ)..y, a s) from funext hv_eq]
    exact ((intervalIntegral.integral_hasDerivAt_right (ha_cont.intervalIntegrable 0 u)
      (ha_cont.stronglyMeasurableAtFilter _ _) ha_cont.continuousAt).neg.exp).congr_deriv
      (by dsimp only [Pi.neg_apply]; rw [← hv_eq u]; ring)
  have hC : 0 ≤ 24 * c⁻¹ * cutM₀ * δ + fcL c δ := by
    have := one_le_cutM₁; have := one_le_cutM₂; have := (fcL_pos hc hδ).le
    dsimp [cutM₀]; positivity
  let B : ℝ := (24 * c⁻¹ * cutM₀ * δ + fcL c δ) * Real.exp (2 * fcL c δ * t)
  have hq : ∀ k : ℝ, k ≠ 0 → |((ψ (x₀ + k) t - ψ x₀ t) / k - v t)| ≤
      gronwallBound 0 (fcL c δ) (B * |k|) t := fun k hk ↦ by
    let q : ℝ → ℝ := fun u ↦ (ψ (x₀ + k) u - ψ x₀ u) / k - v u
    let q' : ℝ → ℝ := fun u ↦
      -(redField c δ p.1.1 (ψ (x₀ + k) u) - redField c δ p.1.1 (ψ x₀ u)) / k + a u * v u
    have hq_cont : ContinuousOn q (Icc 0 t) :=
      (((((ODE.continuous_globalSolution_apply _ _ (x₀ + k)).comp continuous_neg).sub
        ((ODE.continuous_globalSolution_apply _ _ x₀).comp continuous_neg)).div_const k).sub
        (by rw [show v = fun y ↦ Real.exp (-∫ s in (0 : ℝ)..y, a s) from funext hv_eq]
            exact Real.continuous_exp.comp
              (intervalIntegral.continuous_primitive (fun c d ↦ ha_cont.intervalIntegrable c d)
                0).neg)).continuousOn
    have hq_deriv : ∀ u ∈ Ico 0 t, HasDerivWithinAt q (q' u) (Ici u) u := fun u _ ↦
      (((((hψ_deriv (x₀ + k) u).sub (hψ_deriv x₀ u)).div_const k).sub (hv_deriv u)).congr_deriv
        (by dsimp [q']; ring)).hasDerivWithinAt
    have hq0 : ‖q 0‖ ≤ 0 := by
      simp [q, ψ, v, pflowDeriv, ODE.globalSolution_zero, div_self hk]
    have hbd : ∀ u ∈ Ico 0 t, ‖q' u‖ ≤ fcL c δ * ‖q u‖ + B * |k| := fun u hu ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have hψu : |ψ (x₀ + k) u - ψ x₀ u| ≤ |k| * Real.exp (fcL c δ * t) := by
        have hu' : -u ≤ 0 := neg_nonpos.mpr hu.1
        refine (redFlow_dist_init_le hc hδ (perron_lip p) (x₀ + k) x₀ hu').trans ?_
        rw [add_sub_cancel_left, neg_mul_neg]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hu.2.le (fcL_pos hc hδ).le)) (abs_nonneg k)
      have hrf : ∀ y : ℝ, HasDerivAt (redField c δ p.1.1) (redFieldDeriv c δ p.1 y) y := fun y ↦ by
        rw [redField_def]; simpa only [redFieldDeriv_apply] using hasDerivAt_fcδ_comp hδ (p.2.2.1 y)
      have hmvt : ∃ ξ : ℝ, |ξ - ψ x₀ u| ≤ |ψ (x₀ + k) u - ψ x₀ u| ∧
          redField c δ p.1.1 (ψ (x₀ + k) u) - redField c δ p.1.1 (ψ x₀ u) =
            redFieldDeriv c δ p.1 ξ * (ψ (x₀ + k) u - ψ x₀ u) := by
        rcases lt_trichotomy (ψ x₀ u) (ψ (x₀ + k) u) with hlt | heq | hgt
        · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope (redField c δ p.1.1)
            (redFieldDeriv c δ p.1) hlt (fun y _ ↦ (hrf y).continuousAt.continuousWithinAt)
            (fun y _ ↦ hrf y)
          refine ⟨ξ, ?_, by rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hs; exact hs.symm⟩
          rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos (sub_pos.mpr hlt)]; linarith [hξ.2]
        · exact ⟨ψ x₀ u, by simp [heq], by simp [heq]⟩
        · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope (redField c δ p.1.1)
            (redFieldDeriv c δ p.1) hgt (fun y _ ↦ (hrf y).continuousAt.continuousWithinAt)
            (fun y _ ↦ hrf y)
          refine ⟨ξ, ?_, ?_⟩
          · rw [abs_sub_comm, abs_sub_comm (ψ (x₀ + k) u),
              abs_of_pos (sub_pos.mpr hξ.2), abs_of_pos (sub_pos.mpr hgt)]; linarith [hξ.1]
          · rw [← neg_sub (redField c δ p.1.1 (ψ x₀ u)),
              ← neg_sub (ψ x₀ u), neg_eq_iff_eq_neg.mpr ?_]
            rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hs; linarith
      obtain ⟨ξ, hξ, hslope⟩ := hmvt
      have hξdiff : |redFieldDeriv c δ p.1 ξ - a u| ≤
          (24 * c⁻¹ * cutM₀ * δ + fcL c δ) * (|k| * Real.exp (fcL c δ * t)) := by
        have hthis := redFieldDeriv_diff_le hc hδ p p ξ (ψ x₀ u)
        have hlip : |p.1.1 ξ - p.1.1 (ψ x₀ u)| ≤ |ξ - ψ x₀ u| := by
          have hl := (perron_lip p).dist_le_mul ξ (ψ x₀ u)
          rw [NNReal.coe_inv, NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq] at hl
          linarith [abs_nonneg (ξ - ψ x₀ u)]
        rw [dist_self, mul_zero, add_zero, max_eq_left hlip] at hthis
        exact hthis.trans (mul_le_mul_of_nonneg_left (hξ.trans hψu) hC)
      rw [show q' u = -a u * q u - (redFieldDeriv c δ p.1 ξ - a u) *
          ((ψ (x₀ + k) u - ψ x₀ u) / k) by dsimp [q', q]; rw [hslope]; field_simp [hk]; ring]
      calc _ ≤ |-a u * q u| + |(redFieldDeriv c δ p.1 ξ - a u) * ((ψ (x₀ + k) u - ψ x₀ u) / k)| :=
            abs_sub _ _
        _ ≤ fcL c δ * |q u| + ((24 * c⁻¹ * cutM₀ * δ + fcL c δ) * (|k| * Real.exp (fcL c δ * t))) *
            Real.exp (fcL c δ * t) := by
            rw [abs_mul, abs_neg, abs_mul, abs_div]
            refine add_le_add (mul_le_mul_of_nonneg_right (abs_redFieldDeriv_le hc hδ p _)
              (abs_nonneg _)) (mul_le_mul hξdiff ((div_le_iff₀ (abs_pos.mpr hk)).mpr
              (by simpa [mul_comm] using hψu)) (div_nonneg (abs_nonneg _) (abs_nonneg _))
              (by positivity))
        _ = fcL c δ * |q u| + B * |k| := by
            dsimp [B]; rw [show Real.exp (2 * fcL c δ * t) =
              Real.exp (fcL c δ * t) * Real.exp (fcL c δ * t) from by
                rw [← Real.exp_add]; congr 1; ring]
            ring
    simpa [q] using norm_le_gronwallBound_of_norm_deriv_right_le hq_cont hq_deriv hq0 hbd t
      ⟨ht, le_rfl⟩
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  let K₁ : ℝ := B * (Real.exp (fcL c δ * t) - 1) / fcL c δ
  have hK₁ : 0 ≤ K₁ := div_nonneg (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le)
    (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (fcL_pos hc hδ).le ht)))) (fcL_pos hc hδ).le
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hε (by linarith : 0 < K₁ + 1))] with k hk
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hk
  rcases eq_or_ne k 0 with rfl | hne
  · simp
  · have hqt := hq k hne
    rw [gronwallBound_of_K_ne_0 (fcL_pos hc hδ).ne'] at hqt
    dsimp only at hqt
    rw [zero_mul, zero_add] at hqt
    have hmul := (mul_le_mul_of_nonneg_right hqt (abs_nonneg k)).trans_eq' (by
      rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hne])
    rw [show pflow hc hδ p (x₀ + k) τ = ψ (x₀ + k) t from by simp [ψ, t],
      show pflow hc hδ p x₀ τ = ψ x₀ t from by simp [ψ, t],
      show pflowDeriv hc hδ p x₀ τ = v t from by simp [v, t]]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
    calc |ψ (x₀ + k) t - ψ x₀ t - k * v t|
        ≤ |k| * (B * |k| * (Real.exp (fcL c δ * t) - 1) / fcL c δ) := by
          rw [mul_comm k (v t)]; exact hmul.trans_eq (by ring)
      _ = (K₁ * |k|) * |k| := by dsimp [K₁]; ring
      _ ≤ ε * |k| := mul_le_mul_of_nonneg_right (by
          calc K₁ * |k| ≤ K₁ * (ε / (K₁ + 1)) := mul_le_mul_of_nonneg_left hk.le hK₁
            _ ≤ (K₁ + 1) * (ε / (K₁ + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = ε := mul_div_cancel₀ _ (by linarith)) (abs_nonneg k)

end PerronSpaceAndFlow

end Papers.arxiv_2605_07198
