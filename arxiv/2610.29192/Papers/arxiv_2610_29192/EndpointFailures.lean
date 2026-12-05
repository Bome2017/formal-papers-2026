module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Oikonomou, Nicolas Loizou,
   "Curvature-Scaled Sharpness-Aware Minimization: Convergence Beyond Smoothness",
   arXiv:2610.29192 (arXiv:2610.29192v1), https://arxiv.org/abs/2610.29192. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2610_29192.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Endpoint Distortion Failures and Necessary Collinear Scaling (`arXiv:2610.29192v1`)

Endpoint counterexamples for fixed-radius SAM and unnormalized SAM (USAM) on one-dimensional
convex objectives, together with the sharp necessary scaling law for collinear gradient-norm
perturbations to achieve uniformly bounded relative gradient distortion across all
$(L_0, L_1)$-smooth objectives, from Section 2.1 and Appendix C of Dimitris Oikonomou and
Nicolas Loizou, *Curvature-Scaled Sharpness-Aware Minimization: Convergence Beyond Smoothness*
(`arXiv:2610.29192v1`, `main.tex`). All declarations are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Quadratic counterexample for SAM: `quadObj`, `gradient_quadObj`, `convexOn_quadObj`,
  `isMinOn_quadObj_zero`, `infVal_quadObj`, `isSmoothObjective_quadObj`, `samPerturb_quadObj`,
  `relGradDistortion_quadObj_sign`, `relGradDistortion_quadObj_samPerturb`, `samStep_quadObj`,
  `samStep_quadObj_eq_distortion`, `samTwoCycleAmp`, `samTwoCycleAmp_pos`,
  `abs_samStep_quadObj_lt`, `lt_abs_samStep_quadObj`, `samStep_quadObj_of_abs_eq`,
  `samStep_quadObj_twoCycleAmp`, `samStep_quadObj_neg_twoCycleAmp`,
  `samIter_quadObj_twoCycleAmp_even`, `samIter_quadObj_twoCycleAmp_odd`,
  `samIter_quadObj_not_tendsto_zero`, `prop_endpoint_failures_sam`.
- Quartic counterexample for USAM: `quarticObj`, `gradient_quarticObj`, `convexOn_quarticObj`,
  `isMinOn_quarticObj_zero`, `infVal_quarticObj`, `isL0L1Objective_quarticObj`,
  `usamPerturb_quarticObj`, `relGradDistortion_quarticObj_cube`,
  `relGradDistortion_quarticObj_usamPerturb`, `usamStep_quarticObj`,
  `usamStep_quarticObj_eq_distortion`, `usamIter_quarticObj_ne_zero`,
  `usamIter_quarticObj_mul_succ_neg`, `sign_usamIter_quarticObj_succ`,
  `lt_abs_usamIter_quarticObj_succ`, `tendsto_abs_usamIter_quarticObj_atTop`,
  `prop_endpoint_failures_usam`.
- Necessary scaling for collinear perturbations: `thm_necessary_scaling`,
  `not_uniform_relGradDistortion_sam`, `not_uniform_relGradDistortion_usam`,
  `csSam_gradMultiplier_le_necessary_bound`.

## Source correspondence

-  (i) (`main.tex` L186–194, L932–938, L951–972): `quadObj`,
  `isSmoothObjective_quadObj`, `relGradDistortion_quadObj_sign`, `samStep_quadObj_eq_distortion`,
  `samTwoCycleAmp`, `abs_samStep_quadObj_lt`, `lt_abs_samStep_quadObj`,
  `samStep_quadObj_of_abs_eq`, `samIter_quadObj_twoCycleAmp_even`,
  `samIter_quadObj_twoCycleAmp_odd`, `samIter_quadObj_not_tendsto_zero`,
  `prop_endpoint_failures_sam`.
-  (ii) (`main.tex` L195–203, L940–948, L973–990): `quarticObj`,
  `isL0L1Objective_quarticObj`, `relGradDistortion_quarticObj_cube`,
  `usamStep_quarticObj_eq_distortion`, `usamIter_quarticObj_mul_succ_neg`,
  `lt_abs_usamIter_quarticObj_succ`, `tendsto_abs_usamIter_quarticObj_atTop`,
  `prop_endpoint_failures_usam`.
- ,  (`main.tex` L207–217, L992–1026):
  `thm_necessary_scaling`, `not_uniform_relGradDistortion_sam`,
  `not_uniform_relGradDistortion_usam`, `csSam_gradMultiplier_le_necessary_bound`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2610_29192

/-! ### Quadratic objective and fixed-radius SAM two-cycle failure -/

section QuadraticSAM

/-- The one-dimensional convex quadratic objective $f(x) = x^2 / 2$. -/
noncomputable def quadObj (x : ℝ) : ℝ := x ^ 2 / 2

/-- Definitional unfolding of `quadObj`. -/
theorem quadObj_def (x : ℝ) : quadObj x = x ^ 2 / 2 := by rfl

@[simp, grind =]
theorem quadObj_apply (x : ℝ) : quadObj x = x ^ 2 / 2 := by rfl

private lemma hasDerivAt_quadObj (x : ℝ) : HasDerivAt quadObj x x :=
  ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)

/-- The Euclidean gradient of `quadObj` at `x` equals `x`. -/
theorem gradient_quadObj (x : ℝ) : gradient quadObj x = x := by
  rw [gradient_eq_deriv']; exact (hasDerivAt_quadObj x).deriv

/-- Convexity of `quadObj` on `Set.univ`. -/
theorem convexOn_quadObj : ConvexOn ℝ univ quadObj := by
  refine ((Even.convexOn_pow (𝕜 := ℝ) (n := 2) (by decide)).smul
    (by positivity : (0 : ℝ) ≤ 1 / 2)).congr fun x _ ↦ ?_
  simp only [quadObj_apply, smul_eq_mul]; ring

/-- Global minimality of `0` for `quadObj` on `Set.univ`. -/
theorem isMinOn_quadObj_zero : IsMinOn quadObj univ 0 := by
  intro x _
  change quadObj 0 ≤ quadObj x
  rw [quadObj_apply, quadObj_apply]
  nlinarith [sq_nonneg x]

/-- The global infimum of `quadObj` is `0`. -/
theorem infVal_quadObj : infVal quadObj = 0 := by
  rw [infVal_eq_of_isMinOn isMinOn_quadObj_zero, quadObj_apply]; norm_num

/-- `quadObj` satisfies classical $L$-smoothness with constant `L = 1`. -/
theorem isSmoothObjective_quadObj : IsSmoothObjective 1 quadObj := by
  have hc2 : ContDiff ℝ 2 quadObj := (contDiff_id.pow 2).div_const 2
  have hderiv1 : deriv quadObj = id := funext fun y ↦ (hasDerivAt_quadObj y).deriv
  rw [isSmoothObjective_iff]
  refine ⟨by norm_num, bddBelow_range_of_isMinOn isMinOn_quadObj_zero, hc2, fun x ↦ ?_⟩
  rw [norm_fderiv_gradient_real hc2 x, hderiv1, deriv_id]
  norm_num

private lemma div_abs_mul_self_eq_sign {x : ℝ} (hx : x ≠ 0) (r : ℝ) :
    r / |x| * x = r * Real.sign x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [abs_of_neg hneg, Real.sign_of_neg hneg]
    field_simp [hx]
  · rw [abs_of_pos hpos, Real.sign_of_pos hpos]
    field_simp [hx]

private lemma abs_sign_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · simp [Real.sign_of_neg hneg]
  · simp [Real.sign_of_pos hpos]

/-- For `x ≠ 0`, the SAM perturbed point on `quadObj` is `x + r * Real.sign x`. -/
theorem samPerturb_quadObj {r x : ℝ} (hx : x ≠ 0) :
    samPerturb quadObj r x = x + r * Real.sign x := by
  rw [samPerturb_apply, gradient_quadObj, Real.norm_eq_abs, smul_eq_mul,
    div_abs_mul_self_eq_sign hx]

/-- For `r > 0` and `x ≠ 0`, the relative gradient distortion of `r * Real.sign x` on `quadObj`
equals `r / |x|`. -/
theorem relGradDistortion_quadObj_sign {r x : ℝ} (hr : 0 < r) (hx : x ≠ 0) :
    relGradDistortion quadObj x (r * Real.sign x) = r / |x| := by
  rw [relGradDistortion_apply, gradient_quadObj, gradient_quadObj, add_sub_cancel_left,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hr, abs_sign_of_ne_zero hx, mul_one]

/-- For `r > 0` and `x ≠ 0`, the relative gradient distortion of the SAM perturbation on
`quadObj` equals `r / |x|`. -/
theorem relGradDistortion_quadObj_samPerturb {r x : ℝ} (hr : 0 < r) (hx : x ≠ 0) :
    relGradDistortion quadObj x (samPerturb quadObj r x - x) = r / |x| := by
  rw [samPerturb_quadObj hx, add_sub_cancel_left, relGradDistortion_quadObj_sign hr hx]

/-- For `x ≠ 0`, a single SAM outer step on `quadObj` multiplies `x` by
`1 - η * (1 + r / |x|)`. -/
theorem samStep_quadObj {r η x : ℝ} (hx : x ≠ 0) :
    samStep quadObj r η x = (1 - η * (1 + r / |x|)) * x := by
  rw [samStep_apply, samPerturb_quadObj hx, gradient_quadObj, smul_eq_mul,
    ← div_abs_mul_self_eq_sign hx]
  ring

/-- For `r > 0` and `x ≠ 0`, a single SAM outer step on `quadObj` writes as
`(1 - η * (1 + relGradDistortion quadObj x (r * Real.sign x))) * x`. -/
theorem samStep_quadObj_eq_distortion {r η x : ℝ} (hr : 0 < r) (hx : x ≠ 0) :
    samStep quadObj r η x =
      (1 - η * (1 + relGradDistortion quadObj x (r * Real.sign x))) * x := by
  rw [samStep_quadObj hx, relGradDistortion_quadObj_sign hr hx]

/-- Two-cycle amplitude $a = \eta r / (2 - \eta)$ of fixed-radius SAM on `quadObj`. -/
noncomputable def samTwoCycleAmp (r η : ℝ) : ℝ := η * r / (2 - η)

/-- Definitional unfolding of `samTwoCycleAmp`. -/
theorem samTwoCycleAmp_def (r η : ℝ) : samTwoCycleAmp r η = η * r / (2 - η) := by rfl

@[simp, grind =]
theorem samTwoCycleAmp_apply (r η : ℝ) : samTwoCycleAmp r η = η * r / (2 - η) := by rfl

/-- Strict positivity of `samTwoCycleAmp r η` for `r > 0` and `η ∈ (0, 2)`. -/
theorem samTwoCycleAmp_pos {r η : ℝ} (hr : 0 < r) (hη0 : 0 < η) (hη2 : η < 2) :
    0 < samTwoCycleAmp r η := by
  rw [samTwoCycleAmp_apply]
  exact div_pos (mul_pos hη0 hr) (sub_pos.mpr hη2)

/-- Above the two-cycle amplitude (`samTwoCycleAmp r η < |x|`), a SAM step on `quadObj` strictly
contracts `|x|`. -/
theorem abs_samStep_quadObj_lt {r η x : ℝ} (hr : 0 < r) (hη0 : 0 < η) (hη2 : η < 2)
    (hx : samTwoCycleAmp r η < |x|) :
    |samStep quadObj r η x| < |x| := by
  have ha : 0 < samTwoCycleAmp r η := samTwoCycleAmp_pos hr hη0 hη2
  have hxpos : 0 < |x| := ha.trans hx
  have hx0 : x ≠ 0 := abs_pos.mp hxpos
  rw [samTwoCycleAmp_apply, div_lt_iff₀ (sub_pos.mpr hη2)] at hx
  have hdiv_lt : η * r / |x| < 2 - η :=
    (div_lt_iff₀ hxpos).mpr (by linarith)
  have hdiv_pos : 0 < η * (r / |x|) := by positivity
  have hc : |1 - η * (1 + r / |x|)| < 1 := by
    rw [abs_lt]
    have hrew : η * (r / |x|) = η * r / |x| := by ring
    constructor <;> linarith
  rw [samStep_quadObj hx0, abs_mul]
  calc |1 - η * (1 + r / |x|)| * |x|
      < 1 * |x| := mul_lt_mul_of_pos_right hc hxpos
    _ = |x| := one_mul _

/-- Strictly inside the two-cycle radius (`x ≠ 0` and `|x| < samTwoCycleAmp r η`), a SAM step on
`quadObj` strictly expands `|x|`. -/
theorem lt_abs_samStep_quadObj {r η x : ℝ} (hr : 0 < r) (hη2 : η < 2) (hx0 : x ≠ 0)
    (hx : |x| < samTwoCycleAmp r η) :
    |x| < |samStep quadObj r η x| := by
  have hxpos : 0 < |x| := abs_pos.mpr hx0
  have h2η : 0 < 2 - η := sub_pos.mpr hη2
  rw [samTwoCycleAmp_apply, lt_div_iff₀ h2η] at hx
  have hηpos : 0 < η := by
    have hηr : 0 < η * r := (mul_pos hxpos h2η).trans hx
    exact pos_of_mul_pos_left hηr hr.le
  have hdiv_gt : 2 - η < η * r / |x| :=
    (lt_div_iff₀ hxpos).mpr (by linarith)
  have hc_lt : 1 - η * (1 + r / |x|) < -1 := by
    have hrew : η * (r / |x|) = η * r / |x| := by ring
    linarith
  have hc_gt : 1 < |1 - η * (1 + r / |x|)| := by
    rw [abs_of_neg (by linarith)]
    linarith [hηpos]
  rw [samStep_quadObj hx0, abs_mul]
  calc |x| = 1 * |x| := (one_mul _).symm
    _ < |1 - η * (1 + r / |x|)| * |x| := mul_lt_mul_of_pos_right hc_gt hxpos

/-- On the two-cycle sphere (`|x| = samTwoCycleAmp r η`), a SAM step on `quadObj` negates `x`. -/
theorem samStep_quadObj_of_abs_eq {r η x : ℝ} (hr : 0 < r) (hη0 : 0 < η) (hη2 : η < 2)
    (hx : |x| = samTwoCycleAmp r η) :
    samStep quadObj r η x = -x := by
  have ha : 0 < samTwoCycleAmp r η := samTwoCycleAmp_pos hr hη0 hη2
  have hx0 : x ≠ 0 := abs_pos.mp (hx ▸ ha)
  have h2η : 2 - η ≠ 0 := (sub_pos.mpr hη2).ne'
  rw [samStep_quadObj hx0, hx, samTwoCycleAmp_apply]
  field_simp [hr.ne', hη0.ne', h2η]
  ring

/-- `samStep` maps `samTwoCycleAmp r η` to `-samTwoCycleAmp r η` on `quadObj`. -/
theorem samStep_quadObj_twoCycleAmp {r η : ℝ} (hr : 0 < r) (hη0 : 0 < η) (hη2 : η < 2) :
    samStep quadObj r η (samTwoCycleAmp r η) = -samTwoCycleAmp r η :=
  samStep_quadObj_of_abs_eq hr hη0 hη2 (abs_of_pos (samTwoCycleAmp_pos hr hη0 hη2))

/-- `samStep` maps `-samTwoCycleAmp r η` back to `samTwoCycleAmp r η` on `quadObj`. -/
theorem samStep_quadObj_neg_twoCycleAmp {r η : ℝ} (hr : 0 < r) (hη0 : 0 < η) (hη2 : η < 2) :
    samStep quadObj r η (-samTwoCycleAmp r η) = samTwoCycleAmp r η := by
  have h := samStep_quadObj_of_abs_eq hr hη0 hη2 (x := -samTwoCycleAmp r η)
    (by rw [abs_neg, abs_of_pos (samTwoCycleAmp_pos hr hη0 hη2)])
  simpa using h

/-- Even iterates of SAM initialized at `samTwoCycleAmp r η` stay at `samTwoCycleAmp r η`. -/
theorem samIter_quadObj_twoCycleAmp_even {r η : ℝ} (hr : 0 < r) (hη0 : 0 < η) (hη2 : η < 2)
    (k : ℕ) :
    samIter quadObj r η (samTwoCycleAmp r η) (2 * k) = samTwoCycleAmp r η := by
  induction k with
  | zero => simp [samIter_zero]
  | succ k ih =>
    have hstep : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [hstep, samIter_succ, samIter_succ, ih, samStep_quadObj_twoCycleAmp hr hη0 hη2,
      samStep_quadObj_neg_twoCycleAmp hr hη0 hη2]

/-- Odd iterates of SAM initialized at `samTwoCycleAmp r η` equal `-samTwoCycleAmp r η`. -/
theorem samIter_quadObj_twoCycleAmp_odd {r η : ℝ} (hr : 0 < r) (hη0 : 0 < η) (hη2 : η < 2)
    (k : ℕ) :
    samIter quadObj r η (samTwoCycleAmp r η) (2 * k + 1) = -samTwoCycleAmp r η := by
  rw [samIter_succ, samIter_quadObj_twoCycleAmp_even hr hη0 hη2 k,
    samStep_quadObj_twoCycleAmp hr hη0 hη2]

/-- No SAM trajectory on `quadObj` with `r > 0` and `η ∈ (0, 2)` converges to the minimizer `0`
unless some iterate lands on `0` exactly. -/
theorem samIter_quadObj_not_tendsto_zero {r η x₀ : ℝ} (hr : 0 < r) (hη0 : 0 < η) (hη2 : η < 2)
    (hne : ∀ t : ℕ, samIter quadObj r η x₀ t ≠ 0) :
    ¬ Tendsto (samIter quadObj r η x₀) atTop (nhds 0) := by
  intro htend
  have ha : 0 < samTwoCycleAmp r η := samTwoCycleAmp_pos hr hη0 hη2
  rcases Metric.tendsto_atTop.mp htend (samTwoCycleAmp r η) ha with ⟨N, hN⟩
  have hlt_a : ∀ t ≥ N, |samIter quadObj r η x₀ t| < samTwoCycleAmp r η := by
    intro t ht
    simpa [Real.dist_eq] using hN t ht
  have hmono : ∀ t ≥ N, |samIter quadObj r η x₀ N| ≤ |samIter quadObj r η x₀ t| := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      rw [samIter_succ]
      exact ih.trans (lt_abs_samStep_quadObj hr hη2 (hne k) (hlt_a k hk)).le
  have hxN_pos : 0 < |samIter quadObj r η x₀ N| := abs_pos.mpr (hne N)
  rcases Metric.tendsto_atTop.mp htend |samIter quadObj r η x₀ N| hxN_pos with ⟨M, hM⟩
  have hlt_N : |samIter quadObj r η x₀ (max N M)| < |samIter quadObj r η x₀ N| := by
    simpa [Real.dist_eq] using hM (max N M) (le_max_right N M)
  exact lt_irrefl _ ((hmono (max N M) (le_max_left N M)).trans_lt hlt_N)

/-- Complete summary of the quadratic endpoint failure of fixed-radius SAM (`r > 0`,
`η ∈ (0, 2)`): `quadObj` is `1`-smooth, its SAM distortion is `r / |x|`, `samTwoCycleAmp r η`
separates strict contraction from strict expansion and forms a nonzero two-cycle `±a`, and no
trajectory avoiding `0` converges to `0`. -/
theorem prop_endpoint_failures_sam {r η : ℝ} (hr : 0 < r) (hη0 : 0 < η) (hη2 : η < 2) :
    IsSmoothObjective 1 quadObj ∧
      (∀ x : ℝ, x ≠ 0 →
        relGradDistortion quadObj x (r * Real.sign x) = r / |x| ∧
          samStep quadObj r η x =
            (1 - η * (1 + relGradDistortion quadObj x (r * Real.sign x))) * x) ∧
      (∀ x : ℝ, samTwoCycleAmp r η < |x| → |samStep quadObj r η x| < |x|) ∧
      (∀ x : ℝ, x ≠ 0 → |x| < samTwoCycleAmp r η → |x| < |samStep quadObj r η x|) ∧
      (∀ x : ℝ, |x| = samTwoCycleAmp r η → samStep quadObj r η x = -x) ∧
      (∀ k : ℕ,
        samIter quadObj r η (samTwoCycleAmp r η) (2 * k) = samTwoCycleAmp r η ∧
          samIter quadObj r η (samTwoCycleAmp r η) (2 * k + 1) = -samTwoCycleAmp r η) ∧
      (∀ x₀ : ℝ, (∀ t : ℕ, samIter quadObj r η x₀ t ≠ 0) →
        ¬ Tendsto (samIter quadObj r η x₀) atTop (nhds 0)) :=
  ⟨isSmoothObjective_quadObj,
    fun _ hx ↦ ⟨relGradDistortion_quadObj_sign hr hx, samStep_quadObj_eq_distortion hr hx⟩,
    fun _ hx ↦ abs_samStep_quadObj_lt hr hη0 hη2 hx,
    fun _ hx0 hx ↦ lt_abs_samStep_quadObj hr hη2 hx0 hx,
    fun _ hx ↦ samStep_quadObj_of_abs_eq hr hη0 hη2 hx,
    fun k ↦ ⟨samIter_quadObj_twoCycleAmp_even hr hη0 hη2 k,
      samIter_quadObj_twoCycleAmp_odd hr hη0 hη2 k⟩,
    fun _ hne ↦ samIter_quadObj_not_tendsto_zero hr hη0 hη2 hne⟩

end QuadraticSAM

/-! ### Quartic objective and unnormalized SAM divergence -/

section QuarticUSAM

/-- The one-dimensional convex quartic objective $f(x) = x^4 / 4$. -/
noncomputable def quarticObj (x : ℝ) : ℝ := x ^ 4 / 4

/-- Definitional unfolding of `quarticObj`. -/
theorem quarticObj_def (x : ℝ) : quarticObj x = x ^ 4 / 4 := by rfl

@[simp, grind =]
theorem quarticObj_apply (x : ℝ) : quarticObj x = x ^ 4 / 4 := by rfl

private lemma hasDerivAt_quarticObj (x : ℝ) : HasDerivAt quarticObj (x ^ 3) x :=
  ((hasDerivAt_pow 4 x).div_const 4).congr_deriv (by ring)

/-- The Euclidean gradient of `quarticObj` at `x` equals `x ^ 3`. -/
theorem gradient_quarticObj (x : ℝ) : gradient quarticObj x = x ^ 3 := by
  rw [gradient_eq_deriv']; exact (hasDerivAt_quarticObj x).deriv

/-- Convexity of `quarticObj` on `Set.univ`. -/
theorem convexOn_quarticObj : ConvexOn ℝ univ quarticObj := by
  refine ((Even.convexOn_pow (𝕜 := ℝ) (n := 4) (by decide)).smul
    (by positivity : (0 : ℝ) ≤ 1 / 4)).congr fun x _ ↦ ?_
  simp only [quarticObj_apply, smul_eq_mul]; ring

/-- Global minimality of `0` for `quarticObj` on `Set.univ`. -/
theorem isMinOn_quarticObj_zero : IsMinOn quarticObj univ 0 := by
  intro x _
  change quarticObj 0 ≤ quarticObj x
  rw [quarticObj_apply, quarticObj_apply]
  linarith [show 0 ≤ x ^ 4 by positivity]

/-- The global infimum of `quarticObj` is `0`. -/
theorem infVal_quarticObj : infVal quarticObj = 0 := by
  rw [infVal_eq_of_isMinOn isMinOn_quarticObj_zero, quarticObj_apply]; norm_num

/-- `quarticObj` satisfies $(L_0, L_1)$-smoothness with `(L₀, L₁) = (4, 1)`. -/
theorem isL0L1Objective_quarticObj : IsL0L1Objective 4 1 quarticObj := by
  have hc2 : ContDiff ℝ 2 quarticObj := (contDiff_id.pow 4).div_const 4
  have hderiv1 : deriv quarticObj = fun y : ℝ ↦ y ^ 3 :=
    funext fun y ↦ (hasDerivAt_quarticObj y).deriv
  rw [isL0L1Objective_iff]
  refine ⟨by norm_num, by norm_num, bddBelow_range_of_isMinOn isMinOn_quarticObj_zero, hc2,
    fun x ↦ ?_⟩
  have hderiv2 : deriv (fun y : ℝ ↦ y ^ 3) x = 3 * x ^ 2 :=
    ((hasDerivAt_pow 3 x).congr_deriv (by ring)).deriv
  rw [norm_fderiv_gradient_real hc2 x, hderiv1, hderiv2, gradCurvatureScale_apply,
    gradient_quarticObj, Real.norm_eq_abs, abs_pow, abs_of_nonneg (by positivity : 0 ≤ 3 * x ^ 2)]
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  have hfac : 0 ≤ (|x| + 1) * (|x| - 2) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have hid : (|x| + 1) * (|x| - 2) ^ 2 = 4 + |x| ^ 3 - 3 * |x| ^ 2 := by ring
  linarith

/-- On `quarticObj`, the USAM perturbed point is `x + ρ * x ^ 3`. -/
theorem usamPerturb_quarticObj (ρ x : ℝ) :
    usamPerturb quarticObj ρ x = x + ρ * x ^ 3 := by
  rw [usamPerturb_apply, gradient_quarticObj, smul_eq_mul]

/-- For `ρ > 0` and `x ≠ 0`, the relative gradient distortion of `ρ * x ^ 3` on `quarticObj`
equals `(1 + ρ * x ^ 2) ^ 3 - 1`. -/
theorem relGradDistortion_quarticObj_cube {ρ x : ℝ} (hρ : 0 < ρ) (hx : x ≠ 0) :
    relGradDistortion quarticObj x (ρ * x ^ 3) = (1 + ρ * x ^ 2) ^ 3 - 1 := by
  have hx3 : |x ^ 3| ≠ 0 := abs_ne_zero.mpr (pow_ne_zero 3 hx)
  have hnonneg : 0 ≤ (1 + ρ * x ^ 2) ^ 3 - 1 := by
    linarith [pow_le_pow_left₀ zero_le_one (by nlinarith [sq_nonneg x] : 1 ≤ 1 + ρ * x ^ 2) 3]
  have hdiff : (x + ρ * x ^ 3) ^ 3 - x ^ 3 = ((1 + ρ * x ^ 2) ^ 3 - 1) * x ^ 3 := by ring
  rw [relGradDistortion_apply, gradient_quarticObj, gradient_quarticObj, Real.norm_eq_abs,
    Real.norm_eq_abs, hdiff, abs_mul, abs_of_nonneg hnonneg, mul_div_cancel_right₀ _ hx3]

/-- For `ρ > 0` and `x ≠ 0`, the relative gradient distortion of the USAM perturbation on
`quarticObj` equals `(1 + ρ * x ^ 2) ^ 3 - 1`. -/
theorem relGradDistortion_quarticObj_usamPerturb {ρ x : ℝ} (hρ : 0 < ρ) (hx : x ≠ 0) :
    relGradDistortion quarticObj x (usamPerturb quarticObj ρ x - x) =
      (1 + ρ * x ^ 2) ^ 3 - 1 := by
  rw [usamPerturb_quarticObj, add_sub_cancel_left, relGradDistortion_quarticObj_cube hρ hx]

/-- Single-step formula for USAM on `quarticObj`. -/
theorem usamStep_quarticObj (ρ η x : ℝ) :
    usamStep quarticObj ρ η x = (1 - η * (1 + ρ * x ^ 2) ^ 3 * x ^ 2) * x := by
  rw [usamStep_apply, usamPerturb_quarticObj, gradient_quarticObj, smul_eq_mul]; ring

/-- Single-step formula for USAM on `quarticObj` expressed via `relGradDistortion` for `ρ > 0`
and `x ≠ 0`. -/
theorem usamStep_quarticObj_eq_distortion {ρ η x : ℝ} (hρ : 0 < ρ) (hx : x ≠ 0) :
    usamStep quarticObj ρ η x =
      (1 - η * (1 + relGradDistortion quarticObj x (ρ * x ^ 3)) * x ^ 2) * x := by
  rw [usamStep_quarticObj, relGradDistortion_quarticObj_cube hρ hx]; ring

private lemma two_lt_eta_rho_cube_pow_eight {ρ η x : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (hx : (2 / (η * ρ ^ 3)) ^ (1 / 8 : ℝ) < |x|) :
    2 < η * ρ ^ 3 * x ^ 8 := by
  have hden : 0 < η * ρ ^ 3 := by positivity
  have hbase : 0 ≤ 2 / (η * ρ ^ 3) := by positivity
  have hpow : ((2 / (η * ρ ^ 3)) ^ (1 / 8 : ℝ)) ^ 8 < |x| ^ 8 :=
    pow_lt_pow_left₀ hx (Real.rpow_nonneg hbase _) (by decide)
  rw [← Real.rpow_mul_natCast hbase, show (1 / 8 : ℝ) * (8 : ℕ) = 1 by norm_num, Real.rpow_one,
    Even.pow_abs (by decide : Even 8) x, div_lt_iff₀ hden] at hpow
  linarith

private lemma usamStep_quarticObj_step_bounds {ρ η x : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (hx : 2 < η * ρ ^ 3 * x ^ 8) :
    x ≠ 0 ∧
      usamStep quarticObj ρ η x * x < 0 ∧
      Real.sign (usamStep quarticObj ρ η x) = -Real.sign x ∧
      (η * ρ ^ 3 * x ^ 8 - 1) * |x| ≤ |usamStep quarticObj ρ η x| ∧
      |x| < |usamStep quarticObj ρ η x| ∧
      2 < η * ρ ^ 3 * (usamStep quarticObj ρ η x) ^ 8 := by
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have hxpos : 0 < |x| := abs_pos.mpr hx0
  have hcube : (ρ * x ^ 2) ^ 3 ≤ (1 + ρ * x ^ 2) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hterm : η * ρ ^ 3 * x ^ 8 ≤ η * (1 + ρ * x ^ 2) ^ 3 * x ^ 2 := by
    calc η * ρ ^ 3 * x ^ 8 = η * (ρ * x ^ 2) ^ 3 * x ^ 2 := by ring
      _ ≤ η * (1 + ρ * x ^ 2) ^ 3 * x ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcube hη.le) (sq_nonneg x)
  set c := 1 - η * (1 + ρ * x ^ 2) ^ 3 * x ^ 2
  have hc_le : c ≤ 1 - η * ρ ^ 3 * x ^ 8 := by linarith
  have hc_neg : c < 0 := by linarith
  have hstep : usamStep quarticObj ρ η x = c * x := usamStep_quarticObj ρ η x
  have hmul_neg : usamStep quarticObj ρ η x * x < 0 := by
    rw [hstep, show c * x * x = c * x ^ 2 by ring]
    exact mul_neg_of_neg_of_pos hc_neg (sq_pos_of_ne_zero hx0)
  have hsign : Real.sign (usamStep quarticObj ρ η x) = -Real.sign x := by
    rw [hstep]
    rcases lt_or_gt_of_ne hx0 with hxn | hxp
    · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hc_neg hxn), Real.sign_of_neg hxn, neg_neg]
    · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hc_neg hxp), Real.sign_of_pos hxp]
  have habs_ge : (η * ρ ^ 3 * x ^ 8 - 1) * |x| ≤ |usamStep quarticObj ρ η x| := by
    rw [hstep, abs_mul, abs_of_neg hc_neg]
    exact mul_le_mul_of_nonneg_right (by linarith) hxpos.le
  have habs_gt : |x| < |usamStep quarticObj ρ η x| := by
    linarith [mul_lt_mul_of_pos_right (by linarith : 1 < η * ρ ^ 3 * x ^ 8 - 1) hxpos]
  have hpow8 : x ^ 8 < (usamStep quarticObj ρ η x) ^ 8 := by
    have hp := pow_lt_pow_left₀ habs_gt (abs_nonneg x) (by decide : 8 ≠ 0)
    rwa [Even.pow_abs (by decide : Even 8) x,
      Even.pow_abs (by decide : Even 8) (usamStep quarticObj ρ η x)] at hp
  have hnext : 2 < η * ρ ^ 3 * (usamStep quarticObj ρ η x) ^ 8 := by
    linarith [mul_lt_mul_of_pos_left hpow8 (by positivity : 0 < η * ρ ^ 3)]
  exact ⟨hx0, hmul_neg, hsign, habs_ge, habs_gt, hnext⟩

private lemma two_lt_eta_rho_cube_usamIter_pow_eight {ρ η x₀ : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (hx₀ : (2 / (η * ρ ^ 3)) ^ (1 / 8 : ℝ) < |x₀|) (t : ℕ) :
    2 < η * ρ ^ 3 * (usamIter quarticObj ρ η x₀ t) ^ 8 := by
  induction t with
  | zero => rw [usamIter_zero]; exact two_lt_eta_rho_cube_pow_eight hρ hη hx₀
  | succ t ih => rw [usamIter_succ]; exact (usamStep_quarticObj_step_bounds hρ hη ih).2.2.2.2.2

/-- Above the divergence threshold `(2 / (η * ρ ^ 3)) ^ (1 / 8) < |x₀|`, every USAM iterate on
`quarticObj` is nonzero. -/
theorem usamIter_quarticObj_ne_zero {ρ η x₀ : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (hx₀ : (2 / (η * ρ ^ 3)) ^ (1 / 8 : ℝ) < |x₀|) (t : ℕ) :
    usamIter quarticObj ρ η x₀ t ≠ 0 :=
  (usamStep_quarticObj_step_bounds hρ hη
    (two_lt_eta_rho_cube_usamIter_pow_eight hρ hη hx₀ t)).1

/-- Above the divergence threshold `(2 / (η * ρ ^ 3)) ^ (1 / 8) < |x₀|`, consecutive USAM
iterates on `quarticObj` have strictly opposite signs (`x_{t+1} * x_t < 0`). -/
theorem usamIter_quarticObj_mul_succ_neg {ρ η x₀ : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (hx₀ : (2 / (η * ρ ^ 3)) ^ (1 / 8 : ℝ) < |x₀|) (t : ℕ) :
    usamIter quarticObj ρ η x₀ (t + 1) * usamIter quarticObj ρ η x₀ t < 0 := by
  rw [usamIter_succ]
  exact (usamStep_quarticObj_step_bounds hρ hη
    (two_lt_eta_rho_cube_usamIter_pow_eight hρ hη hx₀ t)).2.1

/-- Above the divergence threshold `(2 / (η * ρ ^ 3)) ^ (1 / 8) < |x₀|`, the sign of consecutive
USAM iterates on `quarticObj` alternates (`Real.sign x_{t+1} = -Real.sign x_t`). -/
theorem sign_usamIter_quarticObj_succ {ρ η x₀ : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (hx₀ : (2 / (η * ρ ^ 3)) ^ (1 / 8 : ℝ) < |x₀|) (t : ℕ) :
    Real.sign (usamIter quarticObj ρ η x₀ (t + 1)) =
      -Real.sign (usamIter quarticObj ρ η x₀ t) := by
  rw [usamIter_succ]
  exact (usamStep_quarticObj_step_bounds hρ hη
    (two_lt_eta_rho_cube_usamIter_pow_eight hρ hη hx₀ t)).2.2.1

/-- Above the divergence threshold `(2 / (η * ρ ^ 3)) ^ (1 / 8) < |x₀|`, the magnitudes of USAM
iterates on `quarticObj` increase strictly at every step. -/
theorem lt_abs_usamIter_quarticObj_succ {ρ η x₀ : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (hx₀ : (2 / (η * ρ ^ 3)) ^ (1 / 8 : ℝ) < |x₀|) (t : ℕ) :
    |usamIter quarticObj ρ η x₀ t| < |usamIter quarticObj ρ η x₀ (t + 1)| := by
  rw [usamIter_succ]
  exact (usamStep_quarticObj_step_bounds hρ hη
    (two_lt_eta_rho_cube_usamIter_pow_eight hρ hη hx₀ t)).2.2.2.2.1

/-- Above the divergence threshold `(2 / (η * ρ ^ 3)) ^ (1 / 8) < |x₀|`, the USAM trajectory on
`quarticObj` diverges to infinity in magnitude (`|x_t| → ∞`). -/
theorem tendsto_abs_usamIter_quarticObj_atTop {ρ η x₀ : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (hx₀ : (2 / (η * ρ ^ 3)) ^ (1 / 8 : ℝ) < |x₀|) :
    Tendsto (fun t ↦ |usamIter quarticObj ρ η x₀ t|) atTop atTop := by
  have hx0_eight : 2 < η * ρ ^ 3 * x₀ ^ 8 := two_lt_eta_rho_cube_pow_eight hρ hη hx₀
  have hx0_pos : 0 < |x₀| :=
    abs_pos.mpr (by simpa [usamIter_zero] using usamIter_quarticObj_ne_zero hρ hη hx₀ 0)
  have hmono0 : ∀ t : ℕ, |x₀| ≤ |usamIter quarticObj ρ η x₀ t| := by
    intro t
    induction t with
    | zero => simp [usamIter_zero]
    | succ t ih => exact ih.trans (lt_abs_usamIter_quarticObj_succ hρ hη hx₀ t).le
  set q := η * ρ ^ 3 * x₀ ^ 8 - 1
  have hq : 1 < q := by linarith
  have hgeom : ∀ t : ℕ, q ^ t * |x₀| ≤ |usamIter quarticObj ρ η x₀ t| := by
    intro t
    induction t with
    | zero => simp [usamIter_zero]
    | succ t ih =>
      have ht_eight := two_lt_eta_rho_cube_usamIter_pow_eight hρ hη hx₀ t
      have hstep_ge := (usamStep_quarticObj_step_bounds hρ hη ht_eight).2.2.2.1
      have hpow8 : x₀ ^ 8 ≤ (usamIter quarticObj ρ η x₀ t) ^ 8 := by
        have hp := pow_le_pow_left₀ (abs_nonneg x₀) (hmono0 t) 8
        rwa [Even.pow_abs (by decide : Even 8) x₀,
          Even.pow_abs (by decide : Even 8) (usamIter quarticObj ρ η x₀ t)] at hp
      have hq_le : q ≤ η * ρ ^ 3 * (usamIter quarticObj ρ η x₀ t) ^ 8 - 1 := by
        have hηρ : 0 ≤ η * ρ ^ 3 := by positivity
        linarith [mul_le_mul_of_nonneg_left hpow8 hηρ]
      rw [usamIter_succ, pow_succ', mul_assoc]
      calc q * (q ^ t * |x₀|)
          ≤ q * |usamIter quarticObj ρ η x₀ t| := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ (η * ρ ^ 3 * (usamIter quarticObj ρ η x₀ t) ^ 8 - 1) *
              |usamIter quarticObj ρ η x₀ t| :=
            mul_le_mul_of_nonneg_right hq_le (abs_nonneg _)
        _ ≤ |usamStep quarticObj ρ η (usamIter quarticObj ρ η x₀ t)| := hstep_ge
  exact tendsto_atTop_mono hgeom
    ((tendsto_pow_atTop_atTop_of_one_lt hq).atTop_mul_const hx0_pos)

/-- Complete summary of the quartic endpoint failure of unnormalized SAM (`ρ > 0`, `η > 0`):
`quarticObj` is `(4, 1)`-smooth, its USAM distortion is `(1 + ρ * x ^ 2) ^ 3 - 1`, and for every
initialization `|x₀| > (2 / (η * ρ ^ 3)) ^ (1 / 8)` the iterates alternate sign, strictly grow in
magnitude at every step, and diverge to infinity. -/
theorem prop_endpoint_failures_usam {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    IsL0L1Objective 4 1 quarticObj ∧
      (∀ x : ℝ, x ≠ 0 →
        relGradDistortion quarticObj x (ρ * x ^ 3) = (1 + ρ * x ^ 2) ^ 3 - 1 ∧
          usamStep quarticObj ρ η x =
            (1 - η * (1 + relGradDistortion quarticObj x (ρ * x ^ 3)) * x ^ 2) * x) ∧
      (∀ x₀ : ℝ, (2 / (η * ρ ^ 3)) ^ (1 / 8 : ℝ) < |x₀| →
        (∀ t : ℕ, usamIter quarticObj ρ η x₀ (t + 1) * usamIter quarticObj ρ η x₀ t < 0) ∧
          (∀ t : ℕ,
            |usamIter quarticObj ρ η x₀ t| < |usamIter quarticObj ρ η x₀ (t + 1)|) ∧
          Tendsto (fun t ↦ |usamIter quarticObj ρ η x₀ t|) atTop atTop) :=
  ⟨isL0L1Objective_quarticObj,
    fun _ hx ↦ ⟨relGradDistortion_quarticObj_cube hρ hx,
      usamStep_quarticObj_eq_distortion hρ hx⟩,
    fun _ hx₀ ↦ ⟨usamIter_quarticObj_mul_succ_neg hρ hη hx₀,
      lt_abs_usamIter_quarticObj_succ hρ hη hx₀,
      tendsto_abs_usamIter_quarticObj_atTop hρ hη hx₀⟩⟩

end QuarticUSAM

/-! ### Necessary scaling for collinear gradient-norm perturbations -/

section NecessaryScaling

private noncomputable def scaledQuadObj (L₀ x : ℝ) : ℝ := L₀ * x ^ 2 / 2

private lemma hasDerivAt_scaledQuadObj (L₀ x : ℝ) :
    HasDerivAt (scaledQuadObj L₀) (L₀ * x) x :=
  (((hasDerivAt_pow 2 x).const_mul L₀).div_const 2).congr_deriv (by ring)

private lemma gradient_scaledQuadObj (L₀ x : ℝ) :
    gradient (scaledQuadObj L₀) x = L₀ * x := by
  rw [gradient_eq_deriv']; exact (hasDerivAt_scaledQuadObj L₀ x).deriv

private lemma isL0L1Objective_scaledQuadObj {L₀ L₁ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 ≤ L₁) :
    IsL0L1Objective L₀ L₁ (scaledQuadObj L₀) := by
  have hc2 : ContDiff ℝ 2 (scaledQuadObj L₀) :=
    (contDiff_const.mul (contDiff_id.pow 2)).div_const 2
  have hderiv1 : deriv (scaledQuadObj L₀) = fun y : ℝ ↦ L₀ * y :=
    funext fun y ↦ (hasDerivAt_scaledQuadObj L₀ y).deriv
  have hbdd : BddBelow (range (scaledQuadObj L₀)) :=
    ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ div_nonneg (mul_nonneg hL₀.le (sq_nonneg x)) (by norm_num)⟩
  rw [isL0L1Objective_iff]
  refine ⟨hL₀, hL₁, hbdd, hc2, fun x ↦ ?_⟩
  have hderiv2 : deriv (fun y : ℝ ↦ L₀ * y) x = L₀ :=
    (((hasDerivAt_id x).const_mul L₀).congr_deriv (mul_one L₀)).deriv
  rw [norm_fderiv_gradient_real hc2 x, hderiv1, hderiv2, abs_of_pos hL₀, gradCurvatureScale_apply]
  exact le_add_of_nonneg_right (mul_nonneg hL₁ (norm_nonneg _))

private noncomputable def scaledExpObj (L₁ x : ℝ) : ℝ := Real.exp (L₁ * x) / L₁ ^ 2

private lemma hasDerivAt_scaledExpObj {L₁ : ℝ} (hL₁ : L₁ ≠ 0) (x : ℝ) :
    HasDerivAt (scaledExpObj L₁) (Real.exp (L₁ * x) / L₁) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ L₁ * y) L₁ x :=
    ((hasDerivAt_id x).const_mul L₁).congr_deriv (mul_one L₁)
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (L₁ * y)) (Real.exp (L₁ * x) * L₁) x :=
    (Real.hasDerivAt_exp (L₁ * x)).comp x hlin
  exact (hexp.div_const (L₁ ^ 2)).congr_deriv (by field_simp [hL₁])

private lemma gradient_scaledExpObj {L₁ : ℝ} (hL₁ : L₁ ≠ 0) (x : ℝ) :
    gradient (scaledExpObj L₁) x = Real.exp (L₁ * x) / L₁ := by
  rw [gradient_eq_deriv']; exact (hasDerivAt_scaledExpObj hL₁ x).deriv

private lemma isL0L1Objective_scaledExpObj {L₀ L₁ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) :
    IsL0L1Objective L₀ L₁ (scaledExpObj L₁) := by
  have hc2 : ContDiff ℝ 2 (scaledExpObj L₁) :=
    ((contDiff_const.mul contDiff_id).exp).div_const (L₁ ^ 2)
  have hderiv1 : deriv (scaledExpObj L₁) = fun y : ℝ ↦ Real.exp (L₁ * y) / L₁ :=
    funext fun y ↦ (hasDerivAt_scaledExpObj hL₁.ne' y).deriv
  have hbdd : BddBelow (range (scaledExpObj L₁)) :=
    ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ div_nonneg (Real.exp_pos _).le (sq_nonneg L₁)⟩
  rw [isL0L1Objective_iff]
  refine ⟨hL₀, hL₁.le, hbdd, hc2, fun x ↦ ?_⟩
  have hlin : HasDerivAt (fun y : ℝ ↦ L₁ * y) L₁ x :=
    ((hasDerivAt_id x).const_mul L₁).congr_deriv (mul_one L₁)
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (L₁ * y)) (Real.exp (L₁ * x) * L₁) x :=
    (Real.hasDerivAt_exp (L₁ * x)).comp x hlin
  have hderiv2 : deriv (fun y : ℝ ↦ Real.exp (L₁ * y) / L₁) x = Real.exp (L₁ * x) :=
    ((hexp.div_const L₁).congr_deriv (by field_simp [hL₁.ne'])).deriv
  rw [norm_fderiv_gradient_real hc2 x, hderiv1, hderiv2, abs_of_pos (Real.exp_pos _),
    gradCurvatureScale_apply, gradient_scaledExpObj hL₁.ne', Real.norm_eq_abs,
    abs_of_pos (div_pos (Real.exp_pos _) hL₁), mul_div_cancel₀ _ hL₁.ne']
  linarith

/-- Necessary scaling condition for collinear perturbations $d(x) = \alpha(\|\nabla f(x)\|)
\nabla f(x)$: if `α` is nonnegative on `(0, ∞)` and achieves `relGradDistortion f x d(x) ≤ δ` on
every one-dimensional `(L₀, L₁)`-smooth objective (`L₀ > 0`, `L₁ > 0`) at all points with nonzero
gradient, then `α s ≤ min (δ / L₀) (Real.log (1 + δ) / (L₁ * s))` for every `s > 0`. -/
theorem thm_necessary_scaling {L₀ L₁ δ : ℝ} {α : ℝ → ℝ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hα : ∀ s : ℝ, 0 < s → 0 ≤ α s)
    (hD : ∀ f : ℝ → ℝ, IsL0L1Objective L₀ L₁ f →
      ∀ x : ℝ, gradient f x ≠ 0 → relGradDistortion f x (collinearPerturb f α x) ≤ δ)
    {s : ℝ} (hs : 0 < s) :
    α s ≤ min (δ / L₀) (Real.log (1 + δ) / (L₁ * s)) := by
  have hαs : 0 ≤ α s := hα s hs
  have hfq := isL0L1Objective_scaledQuadObj hL₀ hL₁.le
  let xq : ℝ := s / L₀
  have hgq : gradient (scaledQuadObj L₀) xq = s := by
    rw [gradient_scaledQuadObj, mul_div_cancel₀ _ hL₀.ne']
  have hDq := hD (scaledQuadObj L₀) hfq xq (hgq ▸ hs.ne')
  have hDq_eq :
      relGradDistortion (scaledQuadObj L₀) xq (collinearPerturb (scaledQuadObj L₀) α xq) =
        L₀ * α s := by
    rw [collinearPerturb_apply, relGradDistortion_apply, hgq]
    simp only [Real.norm_eq_abs, abs_of_pos hs, smul_eq_mul, gradient_scaledQuadObj]
    have hdiff : L₀ * (xq + α s * s) - s = L₀ * α s * s := by
      dsimp [xq]; field_simp [hL₀.ne']; ring
    rw [hdiff, abs_of_nonneg (by positivity), mul_div_cancel_right₀ _ hs.ne']
  rw [hDq_eq] at hDq
  have hδ_nonneg : 0 ≤ δ := le_trans (by positivity : 0 ≤ L₀ * α s) hDq
  have hbound1 : α s ≤ δ / L₀ := (le_div_iff₀ hL₀).mpr (by linarith)
  have hfe := isL0L1Objective_scaledExpObj hL₀ hL₁
  have hL₁s : 0 < L₁ * s := mul_pos hL₁ hs
  let xe : ℝ := Real.log (L₁ * s) / L₁
  have hL₁xe : L₁ * xe = Real.log (L₁ * s) := mul_div_cancel₀ _ hL₁.ne'
  have hge : gradient (scaledExpObj L₁) xe = s := by
    rw [gradient_scaledExpObj hL₁.ne', hL₁xe, Real.exp_log hL₁s, mul_div_cancel_left₀ _ hL₁.ne']
  have hDe := hD (scaledExpObj L₁) hfe xe (hge ▸ hs.ne')
  have hDe_eq :
      relGradDistortion (scaledExpObj L₁) xe (collinearPerturb (scaledExpObj L₁) α xe) =
        Real.exp (L₁ * α s * s) - 1 := by
    rw [collinearPerturb_apply, relGradDistortion_apply, hge]
    simp only [Real.norm_eq_abs, abs_of_pos hs, smul_eq_mul, gradient_scaledExpObj hL₁.ne']
    have hexp : Real.exp (L₁ * (xe + α s * s)) / L₁ - s =
        (Real.exp (L₁ * α s * s) - 1) * s := by
      rw [mul_add, hL₁xe, Real.exp_add, Real.exp_log hL₁s,
        show L₁ * (α s * s) = L₁ * α s * s by ring]
      field_simp [hL₁.ne']
    have hexp_nonneg : 0 ≤ Real.exp (L₁ * α s * s) - 1 := by
      linarith [Real.one_le_exp (by positivity : 0 ≤ L₁ * α s * s)]
    rw [hexp, abs_mul, abs_of_nonneg hexp_nonneg, abs_of_pos hs, mul_div_cancel_right₀ _ hs.ne']
  rw [hDe_eq] at hDe
  have hlog : L₁ * α s * s ≤ Real.log (1 + δ) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  exact le_min hbound1 ((le_div_iff₀ hL₁s).mpr (by linarith))

/-- Fixed-radius SAM (`α(s) = r / s` with `r > 0`) violates the small-gradient scaling bound and
therefore cannot achieve uniformly bounded relative gradient distortion over all one-dimensional
`(L₀, L₁)`-smooth objectives (`L₀ > 0`, `L₁ > 0`). -/
theorem not_uniform_relGradDistortion_sam {L₀ L₁ r δ : ℝ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hr : 0 < r) :
    ¬ (∀ f : ℝ → ℝ, IsL0L1Objective L₀ L₁ f →
        ∀ x : ℝ, gradient f x ≠ 0 → relGradDistortion f x (samPerturb f r x - x) ≤ δ) := by
  intro hsam
  have hD : ∀ f : ℝ → ℝ, IsL0L1Objective L₀ L₁ f →
      ∀ x : ℝ, gradient f x ≠ 0 →
        relGradDistortion f x (collinearPerturb f (fun s ↦ r / s) x) ≤ δ := by
    intro f hf x hx
    rw [show collinearPerturb f (fun s ↦ r / s) x = samPerturb f r x - x by
      rw [collinearPerturb_apply, samPerturb_apply, add_sub_cancel_left]]
    exact hsam f hf x hx
  have hα : ∀ s : ℝ, 0 < s → 0 ≤ r / s := fun _ hs ↦ div_nonneg hr.le hs.le
  have h1 := (thm_necessary_scaling hL₀ hL₁ hα hD one_pos).trans (min_le_left _ _)
  have hδ_nonneg : 0 ≤ δ := by
    have hrL₀ : 0 ≤ r * L₀ := by positivity
    linarith [(le_div_iff₀ hL₀).mp h1]
  let s : ℝ := L₀ * r / (δ + 1)
  have hs : 0 < s := div_pos (mul_pos hL₀ hr) (by linarith)
  have hnec := (thm_necessary_scaling hL₀ hL₁ hα hD hs).trans (min_le_left _ _)
  have hrs : r / s = (δ + 1) / L₀ := by
    dsimp [s]; field_simp [hL₀.ne', hr.ne', show δ + 1 ≠ 0 by linarith]
  rw [hrs, div_le_div_iff_of_pos_right hL₀] at hnec
  linarith

/-- Unnormalized SAM (`α(s) = ρ` with `ρ > 0`) violates the large-gradient scaling bound and
therefore cannot achieve uniformly bounded relative gradient distortion over all one-dimensional
`(L₀, L₁)`-smooth objectives (`L₀ > 0`, `L₁ > 0`). -/
theorem not_uniform_relGradDistortion_usam {L₀ L₁ ρ δ : ℝ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hρ : 0 < ρ) :
    ¬ (∀ f : ℝ → ℝ, IsL0L1Objective L₀ L₁ f →
        ∀ x : ℝ, gradient f x ≠ 0 → relGradDistortion f x (usamPerturb f ρ x - x) ≤ δ) := by
  intro husam
  have hD : ∀ f : ℝ → ℝ, IsL0L1Objective L₀ L₁ f →
      ∀ x : ℝ, gradient f x ≠ 0 →
        relGradDistortion f x (collinearPerturb f (fun _ ↦ ρ) x) ≤ δ := by
    intro f hf x hx
    rw [show collinearPerturb f (fun _ ↦ ρ) x = usamPerturb f ρ x - x by
      rw [collinearPerturb_apply, usamPerturb_apply, add_sub_cancel_left]]
    exact husam f hf x hx
  have hα : ∀ s : ℝ, 0 < s → 0 ≤ ρ := fun _ _ ↦ hρ.le
  have h1 := (thm_necessary_scaling hL₀ hL₁ hα hD one_pos).trans (min_le_left _ _)
  have hδ_pos : 0 < δ := by
    have hρL₀ : 0 < ρ * L₀ := mul_pos hρ hL₀
    linarith [(le_div_iff₀ hL₀).mp h1]
  have hlog_nonneg : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  let s : ℝ := (Real.log (1 + δ) + 1) / (L₁ * ρ)
  have hs : 0 < s := div_pos (by linarith) (mul_pos hL₁ hρ)
  have hnec := (thm_necessary_scaling hL₀ hL₁ hα hD hs).trans (min_le_right _ _)
  have hL₁s : 0 < L₁ * s := mul_pos hL₁ hs
  have hmul : ρ * (L₁ * s) = Real.log (1 + δ) + 1 := by
    dsimp [s]; field_simp [hL₁.ne', hρ.ne']
  linarith [(le_div_iff₀ hL₁s).mp hnec]

/-- The curvature-scaled multiplier `α(s) = ρ / (L₀ + L₁ * s)` (`ρ ≥ 0`) satisfies the necessary
collinear scaling bound for every `s > 0` with distortion budget `δ = exp ρ - 1`. -/
theorem csSam_gradMultiplier_le_necessary_bound {L₀ L₁ ρ s : ℝ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hρ : 0 ≤ ρ) (hs : 0 < s) :
    ρ / (L₀ + L₁ * s) ≤
      min ((Real.exp ρ - 1) / L₀) (Real.log (1 + (Real.exp ρ - 1)) / (L₁ * s)) := by
  have hL₁s : 0 < L₁ * s := mul_pos hL₁ hs
  refine le_min ?_ ?_
  · calc ρ / (L₀ + L₁ * s)
        ≤ ρ / L₀ := div_le_div_of_nonneg_left hρ hL₀ (by linarith)
      _ ≤ (Real.exp ρ - 1) / L₀ :=
          div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp ρ]) hL₀.le
  · rw [show 1 + (Real.exp ρ - 1) = Real.exp ρ by ring, Real.log_exp]
    exact div_le_div_of_nonneg_left hρ hL₁s (by linarith)

end NecessaryScaling

end Papers.arxiv_2610_29192
