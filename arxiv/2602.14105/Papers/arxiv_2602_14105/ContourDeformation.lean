module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, Gonzalo Ordonez,
   "Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The One-Body Problem",
   arXiv:2602.14105 (v1), https://arxiv.org/abs/2602.14105v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14105.ContourDynamicsAndBessel
public import Papers.arxiv_2602_14105.QuadraticCompleteness

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Cauchy Residue Contour Deformation & Pole Separation (`arXiv:2602.14105`)

Formalization of the `λ`-plane Cauchy residue contour deformation (`Fig. 17(a)`--`(b)`,
`RMP-Hatano-Ordonez.tex` Sec. 3.3 `L1800`--`L1834`, `eqG10`), separating resonant poles
(`Im λ_n > 0` for `t > 0`) and anti-resonant poles (`Im λ_n < 0` for `t < 0`) from the
real-axis principal-value background integral, together with the concrete Table 1 instantiation.

## Main declarations

* `joukowskyPoleResidue`, `joukowskyPoleResidue_def`, `norm_joukowskyPoleResidue`.
* `realAxisModeIntegral`, `realAxisModeIntegral_def`, `realAxisOperatorIntegral`,
  `realAxisOperatorIntegral_def`.
* `circleIntegral_joukowskyModeIntegrand_deform_upper`,
  `circleIntegral_joukowskyModeIntegrand_deform_lower`.
* `feshbachP_timeEvol_contour_deform_pos`, `feshbachP_timeEvol_contour_deform_neg`,
  `tableOne_contour_deform_pos_neg`.

## Axioms

Proved under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2602_14105

open scoped Real Matrix Topology
open Filter Set

noncomputable section

/-! ### 1. Pole Residue and Real-Axis Principal Value Integral (`eqG10`) -/

/-- Pole residue `(1 - λ_n²) exp(-i E(λ_n) t / ℏ)` picked up by the `λ`-plane contour deformation
around a simple pole `λ_n` (`L1824`, `eqG10`). -/
def joukowskyPoleResidue (tb : TightBindingImpurity) (lam_n : ℂ) (t ℏ : ℝ) : ℂ :=
  (1 - lam_n ^ 2) * Complex.exp (-Complex.I * tb.energyOfLambda lam_n * (t : ℂ) / (ℏ : ℂ))
theorem joukowskyPoleResidue_def (tb : TightBindingImpurity) (lam_n : ℂ) (t ℏ : ℝ) :
    joukowskyPoleResidue tb lam_n t ℏ =
      (1 - lam_n ^ 2) *
        Complex.exp (-Complex.I * tb.energyOfLambda lam_n * (t : ℂ) / (ℏ : ℂ)) := by rfl
/-- Exact exponential decay/growth modulus of the pole residue:
`‖joukowskyPoleResidue tb lam_n t ℏ‖ = ‖1 - λ_n²‖ exp((Im E(λ_n)) t / ℏ)` (`L1824`). -/
theorem norm_joukowskyPoleResidue (tb : TightBindingImpurity) (lam_n : ℂ) (t ℏ : ℝ) :
    ‖joukowskyPoleResidue tb lam_n t ℏ‖ =
      ‖1 - lam_n ^ 2‖ * Real.exp ((tb.energyOfLambda lam_n).im * t / ℏ) := by
  rw [joukowskyPoleResidue_def, norm_mul, Complex.norm_exp]; congr 2
  rw [show -Complex.I * tb.energyOfLambda lam_n * (t : ℂ) / (ℏ : ℂ) =
      (-Complex.I * tb.energyOfLambda lam_n) * ((t / ℏ : ℝ) : ℂ) by rw [Complex.ofReal_div]; ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_re,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; ring
/-- Truncated real-axis integral `∫_{-R}^{-ε} + ∫_{ε}^{R}` of a single mode integrand (`eqG10`). -/
def realAxisModeIntegral (tb : TightBindingImpurity) (lam_n : ℂ) (t ℏ ε R : ℝ) : ℂ :=
  (∫ x in (-R)..(-ε), joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) +
    (∫ x in ε..R, joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ)
theorem realAxisModeIntegral_def (tb : TightBindingImpurity) (lam_n : ℂ) (t ℏ ε R : ℝ) :
    realAxisModeIntegral tb lam_n t ℏ ε R =
      (∫ x in (-R)..(-ε), joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) +
        (∫ x in ε..R, joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) := by rfl
/-- Operator-valued truncated real-axis principal value integral on `SplitHilbert` (`eqG10`). -/
def realAxisOperatorIntegral (tb : TightBindingImpurity) (lam_n : Fin 4 → ℂ)
    (ψ : Fin 4 → (Fin 2 → ℂ)) (t ℏ ε R : ℝ) : SplitHilbert →L[ℂ] SplitHilbert :=
  ∑ n : Fin 4, realAxisModeIntegral tb (lam_n n) t ℏ ε R •
    ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0
theorem realAxisOperatorIntegral_def (tb : TightBindingImpurity) (lam_n : Fin 4 → ℂ)
    (ψ : Fin 4 → (Fin 2 → ℂ)) (t ℏ ε R : ℝ) :
    realAxisOperatorIntegral tb lam_n ψ t ℏ ε R =
      ∑ n : Fin 4, realAxisModeIntegral tb (lam_n n) t ℏ ε R •
        ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0 := by
  rfl

/-! ### 2. Log-Polar Half-Annulus Cauchy Residue Deformation (`Fig. 17(a)`, `Fig. 17(b)`) -/

private lemma integral_boundary_rect_inv_sub {z w p : ℂ}
    (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    (∫ x : ℝ in z.re..w.re, ((x : ℂ) + (z.im : ℂ) * Complex.I - p)⁻¹) -
      (∫ x : ℝ in z.re..w.re, ((x : ℂ) + (w.im : ℂ) * Complex.I - p)⁻¹) +
      Complex.I * (∫ y : ℝ in z.im..w.im, ((w.re : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) -
      Complex.I * (∫ y : ℝ in z.im..w.im, ((z.re : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) =
      2 * (Real.pi : ℂ) * Complex.I := by
  have hfr : p ∉ frontier (Complex.Rectangle z w) := disjoint_left.1 disjoint_interior_frontier
    ((Complex.interior_rectangle (hp.1.1.trans hp.1.2).le (hp.2.1.trans hp.2.2).le).symm ▸ hp)
  have hpc1 := Complex.isPiecewiseC1On_rectBoundary z w
  have havoid : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z w t ≠ p :=
    fun t _ h ↦ hfr (h ▸ Complex.rectBoundary_mem_frontier t)
  have hwind := TauCeti.Contour.windingNumber_rectBoundary_eq_one hp
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hpc1.continuousOn havoid
    (TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hpc1.continuousOn havoid
      hpc1.intervalIntegrable_deriv)] at hwind
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hint_eq : ∫ t in (0 : ℝ)..4,
      deriv (Complex.rectBoundary z w) t • (Complex.rectBoundary z w t - p)⁻¹ =
      2 * (Real.pi : ℂ) * Complex.I := by
    have hmul := congrArg (fun c : ℂ ↦ (2 * (Real.pi : ℂ) * Complex.I) * c) hwind
    rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul, mul_one] at hmul
    exact (intervalIntegral.integral_congr fun t _ ↦ by simp [smul_eq_mul, mul_comm]).trans hmul
  have hcf : ContinuousOn (fun u : ℂ ↦ (u - p)⁻¹) (frontier (Complex.Rectangle z w)) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun u hu h0 ↦
      hfr (by rwa [sub_eq_zero.mp (show u - p = 0 from h0)] at hu)
  have hrect := Complex.integral_rectBoundary hcf
  rw [hint_eq] at hrect; simpa [smul_eq_mul] using hrect.symm

private lemma integral_boundary_rect_eq_of_simple_pole {f : ℂ → ℂ} {z w p r L : ℂ}
    (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hdiff : ∀ u ∈ Complex.Rectangle z w, u ≠ p → DifferentiableAt ℂ f u)
    (htend : Tendsto (fun u ↦ f u - r * (u - p)⁻¹) (𝓝[≠] p) (𝓝 L)) :
    (∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (z.im : ℂ) * Complex.I)) -
      (∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (w.im : ℂ) * Complex.I)) +
      Complex.I * (∫ y : ℝ in z.im..w.im, f ((w.re : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ in z.im..w.im, f ((z.re : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * r := by
  classical
  have hre : z.re ≤ w.re := (hp.1.1.trans hp.1.2).le
  have him : z.im ≤ w.im := (hp.2.1.trans hp.2.2).le
  let g : ℂ → ℂ := fun u ↦ if u = p then L else f u - r * (u - p)⁻¹
  have hg_cont : ContinuousAt g p := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, show g p = L by simp [g]]
    exact htend.congr' (eventually_of_mem self_mem_nhdsWithin fun u (hu : u ≠ p) ↦ by simp [g, hu])
  have hg_diff : ∀ u ∈ Complex.Rectangle z w, u ≠ p → DifferentiableAt ℂ g u := fun u hu hne ↦
    ((hdiff u hu hne).sub ((differentiableAt_const r).mul ((differentiableAt_id.sub
      (differentiableAt_const p)).inv (sub_ne_zero.mpr hne)))).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ne.mem_nhds hne) fun v (hv : v ≠ p) ↦ by simp [g, hv])
  have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable g z w
    {p} (Set.countable_singleton p)
    (fun u hu ↦ if hup : u = p then hup ▸ hg_cont.continuousWithinAt
      else (hg_diff u hu hup).continuousAt.continuousWithinAt)
    (by
      rw [min_eq_left hre, max_eq_right hre, min_eq_left him, max_eq_right him]
      rintro u ⟨hu_in, hu_ne⟩; refine hg_diff u ?_ (by simpa using hu_ne)
      change u ∈ uIcc z.re w.re ×ℂ uIcc z.im w.im; rw [uIcc_of_le hre, uIcc_of_le him]
      exact ⟨Ioo_subset_Icc_self hu_in.1, Ioo_subset_Icc_self hu_in.2⟩)
  have hsplit : ∀ (γ : ℝ → ℂ) (a b : ℝ), Continuous γ →
      (∀ t ∈ uIcc a b, γ t ∈ Complex.Rectangle z w) → (∀ t ∈ uIcc a b, γ t ≠ p) →
      (∫ t in a..b, g (γ t)) = (∫ t in a..b, f (γ t)) - r * ∫ t in a..b, (γ t - p)⁻¹ :=
    fun γ a b hγ hR hne ↦ by
      have hgi : IntervalIntegrable (fun t ↦ g (γ t)) MeasureTheory.volume a b :=
        ContinuousOn.intervalIntegrable fun t ht ↦
          ((hg_diff (γ t) (hR t ht) (hne t ht)).continuousAt.comp
            hγ.continuousAt).continuousWithinAt
      have hpi : IntervalIntegrable (fun t ↦ r * (γ t - p)⁻¹) MeasureTheory.volume a b :=
        ContinuousOn.intervalIntegrable (continuousOn_const.mul ((hγ.continuousOn.sub
          continuousOn_const).inv₀ fun t ht h0 ↦ hne t ht (sub_eq_zero.mp h0)))
      have hf_eq : (∫ t in a..b, f (γ t)) =
          (∫ t in a..b, g (γ t)) + r * ∫ t in a..b, (γ t - p)⁻¹ := by
        rw [intervalIntegral.integral_congr (g := fun t ↦ g (γ t) + r * (γ t - p)⁻¹)
              (fun t ht ↦ by simp [g, hne t ht]),
          intervalIntegral.integral_add hgi hpi, intervalIntegral.integral_const_mul]
      linear_combination -hf_eq
  have hH : ∀ y₀, y₀ = z.im ∨ y₀ = w.im → (∀ x ∈ uIcc z.re w.re,
      (x : ℂ) + (y₀ : ℂ) * Complex.I ∈ Complex.Rectangle z w) ∧
      (∀ x ∈ uIcc z.re w.re, (x : ℂ) + (y₀ : ℂ) * Complex.I ≠ p) := fun y₀ hy ↦
    ⟨fun x hx ↦ by
        change _ ∈ uIcc z.re w.re ×ℂ uIcc z.im w.im
        rw [uIcc_of_le hre] at hx; rw [uIcc_of_le hre, uIcc_of_le him]
        exact ⟨by simpa using hx, by rcases hy with rfl | rfl <;> simp [him]⟩,
     fun x _ h ↦ by
        have := congrArg Complex.im h; simp at this
        rcases hy with rfl | rfl <;> linarith [hp.2.1, hp.2.2]⟩
  have hV : ∀ x₀, x₀ = z.re ∨ x₀ = w.re → (∀ y ∈ uIcc z.im w.im,
      (x₀ : ℂ) + (y : ℂ) * Complex.I ∈ Complex.Rectangle z w) ∧
      (∀ y ∈ uIcc z.im w.im, (x₀ : ℂ) + (y : ℂ) * Complex.I ≠ p) := fun x₀ hx ↦
    ⟨fun y hy ↦ by
        change _ ∈ uIcc z.re w.re ×ℂ uIcc z.im w.im
        rw [uIcc_of_le him] at hy; rw [uIcc_of_le hre, uIcc_of_le him]
        exact ⟨by rcases hx with rfl | rfl <;> simp [hre], by simpa using hy⟩,
     fun y _ h ↦ by
        have := congrArg Complex.re h; simp at this
        rcases hx with rfl | rfl <;> linarith [hp.1.1, hp.1.2]⟩
  rw [hsplit _ z.re w.re (by fun_prop) (hH z.im (Or.inl rfl)).1 (hH z.im (Or.inl rfl)).2,
    hsplit _ z.re w.re (by fun_prop) (hH w.im (Or.inr rfl)).1 (hH w.im (Or.inr rfl)).2,
    hsplit _ z.im w.im (by fun_prop) (hV w.re (Or.inr rfl)).1 (hV w.re (Or.inr rfl)).2,
    hsplit _ z.im w.im (by fun_prop) (hV z.re (Or.inl rfl)).1 (hV z.re (Or.inl rfl)).2] at hzero
  simp only [smul_eq_mul] at hzero
  linear_combination hzero + r * integral_boundary_rect_inv_sub hp

private def joukowskyLogPullback (tb : TightBindingImpurity) (lam_n w : ℂ) (t ℏ : ℝ) : ℂ :=
  joukowskyModeIntegrand tb lam_n (Complex.exp w) t ℏ * Complex.exp w

private lemma joukowskyLogPullback_eq (tb : TightBindingImpurity) (lam_n w : ℂ) (t ℏ : ℝ) :
    joukowskyLogPullback tb lam_n w t ℏ =
      ((2 * Real.pi * Complex.I)⁻¹ * Complex.exp (Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) *
          (Complex.exp w + (Complex.exp w)⁻¹)) * (1 - Complex.exp w ^ 2)) *
        (1 - Complex.exp w * lam_n⁻¹)⁻¹ := by
  dsimp only [joukowskyLogPullback]; rw [joukowskyModeIntegrand_def]
  have he : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
  by_cases hsub : 1 - Complex.exp w * lam_n⁻¹ = 0
  · have hsub' : (Complex.exp w)⁻¹ - lam_n⁻¹ = 0 := by
      linear_combination (Complex.exp w)⁻¹ * hsub + lam_n⁻¹ * inv_mul_cancel₀ he
    simp [hsub, hsub']
  · have hsub' : (Complex.exp w)⁻¹ - lam_n⁻¹ ≠ 0 :=
      fun h ↦ hsub (by linear_combination -mul_inv_cancel₀ he + Complex.exp w * h)
    rw [zpow_neg (Complex.exp w) 2]; field_simp [he, hsub, hsub']; ring

private lemma joukowskyLogPullback_differentiableAt (tb : TightBindingImpurity) {lam_n w : ℂ}
    (hlamn : lam_n ≠ 0) (hne : Complex.exp w ≠ lam_n) (t ℏ : ℝ) :
    DifferentiableAt ℂ (fun u ↦ joukowskyLogPullback tb lam_n u t ℏ) w := by
  rw [show (fun u ↦ joukowskyLogPullback tb lam_n u t ℏ) = fun u ↦
      ((2 * Real.pi * Complex.I)⁻¹ * Complex.exp (Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) *
          (Complex.exp u + (Complex.exp u)⁻¹)) * (1 - Complex.exp u ^ 2)) *
        (1 - Complex.exp u * lam_n⁻¹)⁻¹ from funext fun u ↦ joukowskyLogPullback_eq tb lam_n u t ℏ]
  have hden : 1 - Complex.exp w * lam_n⁻¹ ≠ 0 := fun h ↦
    hne (by linear_combination -lam_n * h - Complex.exp w * inv_mul_cancel₀ hlamn)
  have hexp : DifferentiableAt ℂ Complex.exp w := Complex.differentiableAt_exp
  exact ((((Complex.differentiableAt_exp.comp w
    ((hexp.add (hexp.inv (Complex.exp_ne_zero w))).const_mul _)).const_mul _).mul
    ((differentiableAt_const (1 : ℂ)).sub (hexp.pow 2)))).mul
    (((differentiableAt_const (1 : ℂ)).sub (hexp.mul_const lam_n⁻¹)).inv hden)

private lemma tendsto_inv_one_sub_exp_sub_neg_inv :
    Tendsto (fun z : ℂ ↦ (1 - Complex.exp z)⁻¹ - (-1 : ℂ) * z⁻¹) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hslope : Tendsto (fun z : ℂ ↦ (Complex.exp z - 1) / z) (𝓝[≠] 0) (𝓝 1) := by
    simpa [zero_add, Complex.exp_zero, smul_eq_mul, div_eq_inv_mul] using
      hasDerivAt_iff_tendsto_slope_zero.mp (Complex.hasDerivAt_exp 0)
  have hquad : Tendsto (fun z : ℂ ↦ (Complex.exp z - 1 - z) / z ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (lt_min zero_lt_one hε)),
      self_mem_nhdsWithin] with z hz hzne
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hzne' : z ≠ 0 := hzne
    have hb := Complex.exp_bound (hz.trans_le (min_le_left _ _)).le (n := 3) (by norm_num)
    rw [show ∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ) = 1 + z + z ^ 2 / 2 by
      simp [Finset.sum_range_succ]] at hb
    norm_num [Nat.factorial] at hb
    rw [show dist ((Complex.exp z - 1 - z) / z ^ 2) (1 / 2) =
      ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ / ‖z‖ ^ 2 by
      rw [dist_eq_norm, ← norm_pow, ← norm_div]; congr 1; field_simp [hzne']; ring]
    refine (div_le_div_of_nonneg_right hb (sq_pos_of_pos (norm_pos_iff.mpr hzne')).le).trans_lt ?_
    have hsimp : ‖z‖ ^ 3 * (2 / 9 : ℝ) / ‖z‖ ^ 2 = (2 / 9 : ℝ) * ‖z‖ := by
      field_simp [(norm_pos_iff.mpr hzne').ne']
    rw [hsimp]
    linarith [hz.trans_le (min_le_right _ _), norm_nonneg z]
  have hdiv := hquad.div hslope one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hslope.eventually_ne one_ne_zero, self_mem_nhdsWithin] with z hz hzne
  dsimp only [Pi.div_apply]
  have hzne' : z ≠ 0 := hzne; have hez : Complex.exp z - 1 ≠ 0 := fun h0 ↦ hz (by simp [h0])
  have h1e : 1 - Complex.exp z ≠ 0 := fun h ↦ hez (by linear_combination -h)
  field_simp [hzne', hez, h1e]; ring

private lemma tendsto_joukowskyLogPullback_sub_residue (tb : TightBindingImpurity) {lam_n : ℂ}
    (hlamn : lam_n ≠ 0) (t ℏ : ℝ) :
    ∃ L : ℂ, Tendsto (fun w : ℂ ↦ joukowskyLogPullback tb lam_n w t ℏ -
        (-(2 * Real.pi * Complex.I)⁻¹ * joukowskyPoleResidue tb lam_n t ℏ) *
          (w - Complex.log lam_n)⁻¹)
      (𝓝[≠] Complex.log lam_n) (𝓝 L) := by
  let w₀ : ℂ := Complex.log lam_n; have hew₀ : Complex.exp w₀ = lam_n := Complex.exp_log hlamn
  let h : ℂ → ℂ := fun w ↦ (2 * Real.pi * Complex.I)⁻¹ *
    Complex.exp (Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) *
      (Complex.exp w + (Complex.exp w)⁻¹)) * (1 - Complex.exp w ^ 2)
  have hh_diff : DifferentiableAt ℂ h w₀ :=
    (((Complex.differentiableAt_exp.comp w₀ ((Complex.differentiableAt_exp.add
      (Complex.differentiableAt_exp.inv (Complex.exp_ne_zero w₀))).const_mul _)).const_mul _).mul
      ((differentiableAt_const (1 : ℂ)).sub (Complex.differentiableAt_exp.pow 2)))
  have hsub0 : Tendsto (fun w : ℂ ↦ w - w₀) (𝓝[≠] w₀) (𝓝 0) := by
    simpa using ((continuous_sub_right w₀).continuousAt (x := w₀)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hf_tend : Tendsto (fun w : ℂ ↦ (1 - Complex.exp w * lam_n⁻¹)⁻¹ - (-1 : ℂ) * (w - w₀)⁻¹)
      (𝓝[≠] w₀) (𝓝 (1 / 2)) :=
    (tendsto_inv_one_sub_exp_sub_neg_inv.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hsub0, eventually_of_mem self_mem_nhdsWithin fun w hw ↦ sub_ne_zero.mpr hw⟩)).congr
      fun w ↦ by
        simp only [Function.comp_apply, Complex.exp_sub, hew₀, div_eq_mul_inv]
  have hsl : Tendsto (fun w : ℂ ↦ (w - w₀)⁻¹ * (h w - h w₀)) (𝓝[≠] w₀) (𝓝 (deriv h w₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hh_diff.hasDerivAt).congr fun w ↦ by
      rw [slope_def_field, div_eq_inv_mul]
  refine ⟨(1 / 2 : ℂ) * h w₀ + (-1 : ℂ) * deriv h w₀,
    ((hf_tend.mul (hh_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).add
      (hsl.const_mul (-1 : ℂ))).congr fun w ↦ ?_⟩
  have hval : (-1 : ℂ) * h w₀ =
      -(2 * Real.pi * Complex.I)⁻¹ * joukowskyPoleResidue tb lam_n t ℏ := by
    dsimp only [h]; rw [hew₀, joukowskyPoleResidue_def, TightBindingImpurity.energyOfLambda_apply]
    rw [show Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) * (lam_n + lam_n⁻¹) =
      -Complex.I * (-(tb.W : ℂ) * (lam_n + lam_n⁻¹)) * (t : ℂ) / (ℏ : ℂ) by ring]; ring
  rw [joukowskyLogPullback_eq, ← hval]; dsimp only [h]; ring

private lemma continuousOn_joukowskyModeIntegrand_real (tb : TightBindingImpurity) {lam_n : ℂ}
    (him : lam_n.im ≠ 0) {a b : ℝ} (h0 : (0 : ℝ) ∉ uIcc a b) (t ℏ : ℝ) :
    ContinuousOn (fun x : ℝ ↦ joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) (uIcc a b) := by
  have hfun : (fun x : ℝ ↦ joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) = fun x : ℝ ↦
      (2 * Real.pi * Complex.I)⁻¹ *
        Complex.exp (Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) * ((x : ℂ) + (x : ℂ)⁻¹)) *
        (1 / ((x : ℂ)⁻¹ - lam_n⁻¹)) * (-1 + (x : ℂ) ^ (-2 : ℤ)) :=
    funext fun x ↦ joukowskyModeIntegrand_def tb lam_n (x : ℂ) t ℏ
  rw [hfun]; intro x hx
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fun h ↦ h0 (h ▸ hx))
  have hxne : (x : ℂ) ≠ lam_n := fun h ↦ him (by rw [← h, Complex.ofReal_im])
  have hden : (x : ℂ)⁻¹ - lam_n⁻¹ ≠ 0 := fun h ↦ hxne (inv_injective (sub_eq_zero.mp h))
  have hid_inv : DifferentiableAt ℂ (fun z : ℂ ↦ z⁻¹) (x : ℂ) :=
    (differentiableAt_id : DifferentiableAt ℂ id (x : ℂ)).inv hx0
  have hdiff_den : DifferentiableAt ℂ (fun z : ℂ ↦ z⁻¹ - lam_n⁻¹) (x : ℂ) :=
    hid_inv.sub (differentiableAt_const lam_n⁻¹)
  have hdiff_all : DifferentiableAt ℂ (fun z : ℂ ↦
      (2 * Real.pi * Complex.I)⁻¹ *
        Complex.exp (Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) * (z + z⁻¹)) *
        (1 / (z⁻¹ - lam_n⁻¹)) * (-1 + z ^ (-2 : ℤ))) (x : ℂ) :=
    (((Complex.differentiableAt_exp.comp (x : ℂ) ((differentiableAt_id.add
      hid_inv).const_mul _)).const_mul _).mul
      ((differentiableAt_const (1 : ℂ)).div hdiff_den hden)).mul
      ((differentiableAt_const (-1 : ℂ)).add (differentiableAt_zpow.mpr (Or.inl hx0)))
  exact (hdiff_all.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt

private lemma integral_comp_mul_deriv_complex {a b : ℝ} {f f' : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (uIcc a b))
    (hg : ContinuousOn g (f '' uIcc a b)) :
    (∫ x in a..b, (f' x : ℂ) * g (f x)) = ∫ y in f a..f b, g y := by
  have hfc : ContinuousOn f (uIcc a b) := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hci : IntervalIntegrable (fun x ↦ (f' x : ℂ) * g (f x)) MeasureTheory.volume a b :=
    ((Complex.continuous_ofReal.comp_continuousOn hf').mul
      (hg.comp hfc (mapsTo_image f _))).intervalIntegrable
  have hgi : IntervalIntegrable g MeasureTheory.volume (f a) (f b) :=
    (hg.mono (intermediate_value_uIcc hfc)).intervalIntegrable
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hci,
      ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hgi]
    have h := intervalIntegral.integral_comp_mul_deriv' hf hf'
      (Complex.continuous_re.comp_continuousOn hg)
    simpa [Complex.reCLM_apply, Complex.mul_re, mul_comm] using h
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hci,
      ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hgi]
    have h := intervalIntegral.integral_comp_mul_deriv' hf hf'
      (Complex.continuous_im.comp_continuousOn hg)
    simpa [Complex.imCLM_apply, Complex.mul_im, mul_comm] using h

private lemma integral_logPullback_zero_im (tb : TightBindingImpurity) {lam_n : ℂ}
    (him : lam_n.im ≠ 0) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (t ℏ : ℝ) :
    (∫ u in Real.log r₁..Real.log r₂,
        joukowskyLogPullback tb lam_n ((u : ℂ) + (0 : ℂ) * Complex.I) t ℏ) =
      ∫ x in r₁..r₂, joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ := by
  have hr₂ : 0 < r₂ := hr₁.trans h12
  have hcont := continuousOn_joukowskyModeIntegrand_real tb him
    (by rw [uIcc_of_le h12.le]; intro h; linarith [h.1]) t ℏ
  have hsub := integral_comp_mul_deriv_complex (a := Real.log r₁) (b := Real.log r₂)
    (f := Real.exp) (f' := Real.exp) (g := fun x : ℝ ↦ joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ)
    (fun u _ ↦ Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn (hcont.mono fun _ h ↦ by
      rcases h with ⟨u, hu, rfl⟩; rw [uIcc_of_le (Real.log_le_log hr₁ h12.le)] at hu
      rw [uIcc_of_le h12.le]
      exact ⟨(Real.exp_log hr₁).symm.trans_le (Real.exp_le_exp.mpr hu.1),
        (Real.exp_le_exp.mpr hu.2).trans_eq (Real.exp_log hr₂)⟩)
  rw [Real.exp_log hr₁, Real.exp_log hr₂] at hsub; rw [← hsub]
  exact intervalIntegral.integral_congr fun u _ ↦ by
    simp only [joukowskyLogPullback, zero_mul, add_zero, Complex.ofReal_exp]; ring

private lemma integral_logPullback_pi_im (tb : TightBindingImpurity) {lam_n : ℂ}
    (him : lam_n.im ≠ 0) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) {θ : ℝ}
    (hθ : θ = Real.pi ∨ θ = -Real.pi) (t ℏ : ℝ) :
    (∫ u in Real.log r₁..Real.log r₂,
        joukowskyLogPullback tb lam_n ((u : ℂ) + (θ : ℂ) * Complex.I) t ℏ) =
      -(∫ x in (-r₂)..(-r₁), joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) := by
  have hr₂ : 0 < r₂ := hr₁.trans h12
  have hexp_θ : Complex.exp ((θ : ℂ) * Complex.I) = -1 := by
    rcases hθ with rfl | rfl
    · exact Complex.exp_pi_mul_I
    · rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hcont := continuousOn_joukowskyModeIntegrand_real tb him
    (by rw [uIcc_of_le (by linarith : -r₂ ≤ -r₁)]; intro h; linarith [h.2]) t ℏ
  have hsub := integral_comp_mul_deriv_complex (a := Real.log r₁) (b := Real.log r₂)
    (f := fun u ↦ -Real.exp u) (f' := fun u ↦ -Real.exp u)
    (g := fun x : ℝ ↦ joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ)
    (fun u _ ↦ (Real.hasDerivAt_exp u).neg) Real.continuous_exp.neg.continuousOn
    (hcont.mono fun _ h ↦ by
      rcases h with ⟨u, hu, rfl⟩; rw [uIcc_of_le (Real.log_le_log hr₁ h12.le)] at hu
      have h1 : r₁ ≤ Real.exp u := (Real.exp_log hr₁).symm.trans_le (Real.exp_le_exp.mpr hu.1)
      have h2 : Real.exp u ≤ r₂ := (Real.exp_le_exp.mpr hu.2).trans_eq (Real.exp_log hr₂)
      rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩)
  rw [Real.exp_log hr₁, Real.exp_log hr₂, intervalIntegral.integral_symm (-r₂) (-r₁)] at hsub
  rw [← hsub]; refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [joukowskyLogPullback, show Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) =
      ((-Real.exp u : ℝ) : ℂ) by
    rw [Complex.exp_add, hexp_θ, ← Complex.ofReal_exp, Complex.ofReal_neg]; ring]; ring

private lemma integral_logPullback_vert (tb : TightBindingImpurity) (lam_n : ℂ) {r : ℝ}
    (hr : 0 < r) (a b t ℏ : ℝ) :
    Complex.I * (∫ φ in a..b,
        joukowskyLogPullback tb lam_n ((Real.log r : ℂ) + (φ : ℂ) * Complex.I) t ℏ) =
      ∫ φ in a..b, joukowskyArcIntegrand tb lam_n t ℏ r φ := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [joukowskyLogPullback, show Complex.exp ((Real.log r : ℂ) + (φ : ℂ) * Complex.I) =
      (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr, mul_comm Complex.I],
    joukowskyArcIntegrand_def]; ring

private lemma rect_logPullback_eq_pole (tb : TightBindingImpurity) {lam_n : ℂ} (hlamn : lam_n ≠ 0)
    {r₁ r₂ a b : ℝ} (hr₁ : 0 < r₁) (hba : b - a ≤ Real.pi)
    (hr_lo : r₁ < ‖lam_n‖) (hr_hi : ‖lam_n‖ < r₂)
    (ha_arg : a < Complex.arg lam_n) (hb_arg : Complex.arg lam_n < b) (t ℏ : ℝ) :
    (∫ u in Real.log r₁..Real.log r₂,
        joukowskyLogPullback tb lam_n ((u : ℂ) + (a : ℂ) * Complex.I) t ℏ) -
      (∫ u in Real.log r₁..Real.log r₂,
        joukowskyLogPullback tb lam_n ((u : ℂ) + (b : ℂ) * Complex.I) t ℏ) +
      Complex.I * (∫ φ in a..b,
        joukowskyLogPullback tb lam_n ((Real.log r₂ : ℂ) + (φ : ℂ) * Complex.I) t ℏ) -
      Complex.I * (∫ φ in a..b,
        joukowskyLogPullback tb lam_n ((Real.log r₁ : ℂ) + (φ : ℂ) * Complex.I) t ℏ) =
      -joukowskyPoleResidue tb lam_n t ℏ := by
  obtain ⟨L, hL⟩ := tendsto_joukowskyLogPullback_sub_residue tb hlamn t ℏ
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hab : a ≤ b := (ha_arg.trans hb_arg).le
  refine (integral_boundary_rect_eq_of_simple_pole
    (f := fun w ↦ joukowskyLogPullback tb lam_n w t ℏ)
    (z := ⟨Real.log r₁, a⟩) (w := ⟨Real.log r₂, b⟩) (p := Complex.log lam_n)
    (r := -(2 * Real.pi * Complex.I)⁻¹ * joukowskyPoleResidue tb lam_n t ℏ) (L := L)
    ⟨⟨by rw [Complex.log_re]; exact Real.log_lt_log hr₁ hr_lo,
      by rw [Complex.log_re]; exact Real.log_lt_log (norm_pos_iff.mpr hlamn) hr_hi⟩,
      ⟨by rw [Complex.log_im]; exact ha_arg, by rw [Complex.log_im]; exact hb_arg⟩⟩
    (fun u hu hne ↦ by
      refine joukowskyLogPullback_differentiableAt tb hlamn (fun hexp ↦ hne ?_) t ℏ
      rw [← Complex.exp_log hlamn, Complex.exp_eq_exp_iff_exists_int] at hexp
      obtain ⟨k, hk⟩ := hexp
      have him_eq : u.im = Complex.arg lam_n + (k : ℝ) * (2 * Real.pi) := by
        simpa [Complex.log_im] using congrArg Complex.im hk
      have hu_im : u.im ∈ Icc a b := uIcc_of_le hab ▸ hu.2
      have hk0 : k = 0 := by
        by_contra hkn
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkn
        have h2 : 2 * Real.pi ≤ |u.im - Complex.arg lam_n| := by
          rw [show u.im - Complex.arg lam_n = (k : ℝ) * (2 * Real.pi) by linarith, abs_mul,
            abs_of_pos Real.two_pi_pos]; nlinarith [Real.pi_pos]
        have h3 : |u.im - Complex.arg lam_n| ≤ Real.pi :=
          abs_le.mpr ⟨by linarith [hu_im.1, hb_arg, hba], by linarith [hu_im.2, ha_arg, hba]⟩
        linarith [Real.pi_pos]
      simpa [hk0] using hk) hL).trans (by field_simp [h2piI])

private lemma exp_ne_of_re_le_log {lam_n u : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    (hlt : r₂ < ‖lam_n‖) (hu : u.re ∈ uIcc (Real.log r₁) (Real.log r₂)) :
    Complex.exp u ≠ lam_n := by
  intro hexp
  have hn : ‖Complex.exp u‖ ≤ r₂ := by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr (uIcc_of_le (Real.log_le_log hr₁ h12.le) ▸ hu).2).trans_eq
      (Real.exp_log (hr₁.trans h12))
  rw [hexp] at hn; linarith

private lemma half_annulus_upper (tb : TightBindingImpurity) {lam_n : ℂ}
    (hlamn : lam_n ≠ 0) (him : lam_n.im ≠ 0) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    (hcase : r₂ < ‖lam_n‖ ∨ (r₁ < ‖lam_n‖ ∧ ‖lam_n‖ < r₂)) (t ℏ : ℝ) :
    (∫ x in r₁..r₂, joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) +
      (∫ x in (-r₂)..(-r₁), joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) +
      (∫ φ in (0 : ℝ)..Real.pi, joukowskyArcIntegrand tb lam_n t ℏ r₂ φ) -
      (∫ φ in (0 : ℝ)..Real.pi, joukowskyArcIntegrand tb lam_n t ℏ r₁ φ) =
      if r₁ < ‖lam_n‖ ∧ ‖lam_n‖ < r₂ ∧ 0 < lam_n.im then -joukowskyPoleResidue tb lam_n t ℏ
      else 0 := by
  have hbot := integral_logPullback_zero_im tb him hr₁ h12 t ℏ
  have htop := integral_logPullback_pi_im tb him hr₁ h12 (Or.inl rfl) t ℏ
  have hright := integral_logPullback_vert tb lam_n (hr₁.trans h12) 0 Real.pi t ℏ
  have hleft := integral_logPullback_vert tb lam_n hr₁ 0 Real.pi t ℏ
  split_ifs with hcond
  · have hrect := rect_logPullback_eq_pole tb hlamn hr₁ (by linarith) hcond.1 hcond.2.1
      (lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hcond.2.2.le)
        fun h ↦ hcond.2.2.ne' (Complex.arg_eq_zero_iff.mp h.symm).2)
      (Complex.arg_lt_pi_iff.mpr (Or.inr hcond.2.2.ne')) t ℏ
    simp only [Complex.ofReal_zero] at hrect
    rw [hbot, htop, hright, hleft] at hrect; linear_combination hrect
  · have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (fun w ↦ joukowskyLogPullback tb lam_n w t ℏ) ⟨Real.log r₁, 0⟩ ⟨Real.log r₂, Real.pi⟩
      fun u hu ↦ (joukowskyLogPullback_differentiableAt tb hlamn (by
        rcases hcase with hlt | ⟨hlo, hhi⟩
        · exact exp_ne_of_re_le_log hr₁ h12 hlt hu.1
        · intro hexp
          have him_neg : lam_n.im < 0 :=
            lt_of_le_of_ne (not_lt.mp fun hp ↦ hcond ⟨hlo, hhi, hp⟩) him
          have hu_im : u.im ∈ Icc 0 Real.pi := uIcc_of_le Real.pi_pos.le ▸ hu.2
          have hsin : 0 ≤ (Complex.exp u).im := Complex.exp_im u ▸ mul_nonneg (Real.exp_pos _).le
            (Real.sin_nonneg_of_nonneg_of_le_pi hu_im.1 hu_im.2)
          rw [hexp] at hsin; linarith) t ℏ).differentiableWithinAt
    dsimp only at hrect; simp only [smul_eq_mul, Complex.ofReal_zero] at hrect
    rw [hbot, htop, hright, hleft] at hrect; linear_combination hrect

private lemma half_annulus_lower (tb : TightBindingImpurity) {lam_n : ℂ}
    (hlamn : lam_n ≠ 0) (him : lam_n.im ≠ 0) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    (hcase : r₂ < ‖lam_n‖ ∨ (r₁ < ‖lam_n‖ ∧ ‖lam_n‖ < r₂)) (t ℏ : ℝ) :
    -(∫ x in (-r₂)..(-r₁), joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) -
      (∫ x in r₁..r₂, joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) +
      (∫ φ in (-Real.pi)..0, joukowskyArcIntegrand tb lam_n t ℏ r₂ φ) -
      (∫ φ in (-Real.pi)..0, joukowskyArcIntegrand tb lam_n t ℏ r₁ φ) =
      if r₁ < ‖lam_n‖ ∧ ‖lam_n‖ < r₂ ∧ lam_n.im < 0 then -joukowskyPoleResidue tb lam_n t ℏ
      else 0 := by
  have hbot := integral_logPullback_pi_im tb him hr₁ h12 (Or.inr rfl) t ℏ
  have htop := integral_logPullback_zero_im tb him hr₁ h12 t ℏ
  have hright := integral_logPullback_vert tb lam_n (hr₁.trans h12) (-Real.pi) 0 t ℏ
  have hleft := integral_logPullback_vert tb lam_n hr₁ (-Real.pi) 0 t ℏ
  split_ifs with hcond
  · have hrect := rect_logPullback_eq_pole tb hlamn hr₁ (by linarith) hcond.1 hcond.2.1
      (Complex.neg_pi_lt_arg lam_n) (Complex.arg_neg_iff.mpr hcond.2.2) t ℏ
    simp only [Complex.ofReal_zero] at hrect
    rw [hbot, htop, hright, hleft] at hrect; linear_combination hrect
  · have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (fun w ↦ joukowskyLogPullback tb lam_n w t ℏ) ⟨Real.log r₁, -Real.pi⟩ ⟨Real.log r₂, 0⟩
      fun u hu ↦ (joukowskyLogPullback_differentiableAt tb hlamn (by
        rcases hcase with hlt | ⟨hlo, hhi⟩
        · exact exp_ne_of_re_le_log hr₁ h12 hlt hu.1
        · intro hexp
          have him_pos : 0 < lam_n.im :=
            lt_of_le_of_ne (not_lt.mp fun hn ↦ hcond ⟨hlo, hhi, hn⟩) him.symm
          have hu_im : u.im ∈ Icc (-Real.pi) 0 :=
            uIcc_of_le (neg_nonpos.mpr Real.pi_pos.le) ▸ hu.2
          have hsin : (Complex.exp u).im ≤ 0 := Complex.exp_im u ▸ mul_nonpos_of_nonneg_of_nonpos
            (Real.exp_pos _).le (Real.sin_nonpos_of_nonpos_of_neg_pi_le hu_im.2 hu_im.1)
          rw [hexp] at hsin; linarith) t ℏ).differentiableWithinAt
    dsimp only at hrect; simp only [smul_eq_mul, Complex.ofReal_zero] at hrect
    rw [hbot, htop, hright, hleft] at hrect; linear_combination hrect

private lemma continuous_joukowskyArcIntegrand_of_ne (tb : TightBindingImpurity) {lam_n : ℂ}
    (hlamn : lam_n ≠ 0) {r : ℝ} (hr0 : 0 < r) (hrn : r ≠ ‖lam_n‖) (t ℏ : ℝ) :
    Continuous (fun φ : ℝ ↦ joukowskyArcIntegrand tb lam_n t ℏ r φ) := by
  have hfun : (fun φ : ℝ ↦ joukowskyArcIntegrand tb lam_n t ℏ r φ) = fun φ : ℝ ↦
      Complex.I * joukowskyLogPullback tb lam_n ((Real.log r : ℂ) + (φ : ℂ) * Complex.I) t ℏ := by
    ext φ; rw [joukowskyLogPullback, show Complex.exp ((Real.log r : ℂ) + (φ : ℂ) * Complex.I) =
      (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr0, mul_comm Complex.I],
      joukowskyArcIntegrand_def]; ring
  rw [hfun]; refine continuous_const.mul (continuous_iff_continuousAt.mpr fun φ ↦ ?_)
  have hne : Complex.exp ((Real.log r : ℂ) + (φ : ℂ) * Complex.I) ≠ lam_n := fun h ↦ hrn <| by
    have hn := congrArg norm h; rw [Complex.norm_exp] at hn; simpa [Real.exp_log hr0] using hn
  exact ContinuousAt.comp
    (g := fun w : ℂ ↦ joukowskyLogPullback tb lam_n w t ℏ)
    (f := fun φ : ℝ ↦ (Real.log r : ℂ) + (φ : ℂ) * Complex.I)
    (joukowskyLogPullback_differentiableAt tb hlamn hne t ℏ).continuousAt
    (show Continuous (fun φ : ℝ ↦ (Real.log r : ℂ) + (φ : ℂ) * Complex.I) by fun_prop).continuousAt

private lemma circleIntegral_joukowskyModeIntegrand_eq_split (tb : TightBindingImpurity)
    {lam_n : ℂ} (hlamn : lam_n ≠ 0) {r : ℝ} (hr0 : 0 < r) (hrn : r ≠ ‖lam_n‖) (t ℏ : ℝ) :
    (∮ lam in C(0, r), joukowskyModeIntegrand tb lam_n lam t ℏ) =
      (∫ φ in (-Real.pi)..0, joukowskyArcIntegrand tb lam_n t ℏ r φ) +
        (∫ φ in (0 : ℝ)..Real.pi, joukowskyArcIntegrand tb lam_n t ℏ r φ) := by
  have hcont := continuous_joukowskyArcIntegrand_of_ne tb hlamn hr0 hrn t ℏ
  have hper : Function.Periodic (fun φ : ℝ ↦ joukowskyArcIntegrand tb lam_n t ℏ r φ)
      (2 * Real.pi) := fun φ ↦ by
    simp only [joukowskyArcIntegrand_def]
    rw [Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one]
  have hmatch : (∮ lam in C(0, r), joukowskyModeIntegrand tb lam_n lam t ℏ) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), joukowskyArcIntegrand tb lam_n t ℏ r φ :=
    intervalIntegral.integral_congr fun φ _ ↦ by
      have hcm : circleMap 0 r φ = (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
        simp only [circleMap, zero_add, mul_comm Complex.I]
      rw [deriv_circleMap, hcm, smul_eq_mul, joukowskyArcIntegrand_def]; ring
  have hshift := hper.intervalIntegral_add_eq (0 : ℝ) (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift; rw [hmatch, hshift]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-Real.pi) 0) (hcont.intervalIntegrable 0 Real.pi)).symm

private lemma realAxis_split (tb : TightBindingImpurity) {lam_n : ℂ} (him : lam_n.im ≠ 0)
    {ε r R : ℝ} (hε0 : 0 < ε) (hεr : ε < r) (hrR : r < R) (t ℏ : ℝ) :
    realAxisModeIntegral tb lam_n t ℏ ε R =
      (∫ x in (-R)..(-r), joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) +
        (∫ x in (-r)..(-ε), joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) +
        ((∫ x in ε..r, joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ) +
          (∫ x in r..R, joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ)) := by
  have hint : ∀ {a b : ℝ}, (0 : ℝ) ∉ uIcc a b →
      IntervalIntegrable (fun x : ℝ ↦ joukowskyModeIntegrand tb lam_n (x : ℂ) t ℏ)
        MeasureTheory.volume a b := fun h0 ↦
    (continuousOn_joukowskyModeIntegrand_real tb him h0 t ℏ).intervalIntegrable
  have h1 := (intervalIntegral.integral_add_adjacent_intervals
    (hint (by rw [uIcc_of_le (by linarith : -R ≤ -r)]; intro h; linarith [h.2]))
    (hint (by rw [uIcc_of_le (by linarith : -r ≤ -ε)]; intro h; linarith [h.2]))).symm
  have h2 := (intervalIntegral.integral_add_adjacent_intervals
    (hint (by rw [uIcc_of_le hεr.le]; intro h; linarith [h.1]))
    (hint (by rw [uIcc_of_le hrR.le]; intro h; linarith [h.1]))).symm
  rw [realAxisModeIntegral_def, h1, h2]

/-- **Cauchy Residue Contour Deformation for `t > 0` (`Fig. 17(a)`)**: deforms `C(0, r)` into the
lower small semicircle of radius `ε`, the upper large semicircle of radius `R`, the real-axis
principal value segments `[-R, -ε] ∪ [ε, R]`, and the resonant pole residue (when `Im λ_n > 0`). -/
theorem circleIntegral_joukowskyModeIntegrand_deform_upper (tb : TightBindingImpurity)
    {lam_n : ℂ} (hlamn : lam_n ≠ 0) (him : lam_n.im ≠ 0)
    {ε r R : ℝ} (hε0 : 0 < ε) (hεr : ε < r) (hrn : r < ‖lam_n‖) (hnR : ‖lam_n‖ < R) (t ℏ : ℝ) :
    (∮ lam in C(0, r), joukowskyModeIntegrand tb lam_n lam t ℏ) =
      (if 0 < lam_n.im then joukowskyPoleResidue tb lam_n t ℏ else 0) +
      (∫ φ in (-Real.pi)..0, joukowskyArcIntegrand tb lam_n t ℏ ε φ) +
      (∫ φ in (0 : ℝ)..Real.pi, joukowskyArcIntegrand tb lam_n t ℏ R φ) +
      realAxisModeIntegral tb lam_n t ℏ ε R := by
  have hr0 : 0 < r := hε0.trans hεr; have hrR : r < R := hrn.trans hnR
  have hlo := half_annulus_lower tb hlamn him hε0 hεr (Or.inl hrn) t ℏ
  have hup := half_annulus_upper tb hlamn him hr0 hrR (Or.inr ⟨hrn, hnR⟩) t ℏ
  have hno_lo : ¬(ε < ‖lam_n‖ ∧ ‖lam_n‖ < r ∧ lam_n.im < 0) := fun h ↦ hrn.not_gt h.2.1
  simp only [hno_lo, ↓reduceIte] at hlo; simp only [hrn, hnR, true_and] at hup
  rw [circleIntegral_joukowskyModeIntegrand_eq_split tb hlamn hr0 hrn.ne t ℏ,
    realAxis_split tb him hε0 hεr hrR t ℏ]
  split_ifs at hup ⊢ <;> linear_combination hlo - hup

/-- **Cauchy Residue Contour Deformation for `t < 0` (`Fig. 17(b)`)**: deforms `C(0, r)` into the
upper small semicircle of radius `ε`, the lower large semicircle of radius `R`, minus the real-axis
principal value segments, and the anti-resonant pole residue (when `Im λ_n < 0`). -/
theorem circleIntegral_joukowskyModeIntegrand_deform_lower (tb : TightBindingImpurity)
    {lam_n : ℂ} (hlamn : lam_n ≠ 0) (him : lam_n.im ≠ 0)
    {ε r R : ℝ} (hε0 : 0 < ε) (hεr : ε < r) (hrn : r < ‖lam_n‖) (hnR : ‖lam_n‖ < R) (t ℏ : ℝ) :
    (∮ lam in C(0, r), joukowskyModeIntegrand tb lam_n lam t ℏ) =
      (if lam_n.im < 0 then joukowskyPoleResidue tb lam_n t ℏ else 0) +
      (∫ φ in (0 : ℝ)..Real.pi, joukowskyArcIntegrand tb lam_n t ℏ ε φ) +
      (∫ φ in (-Real.pi)..0, joukowskyArcIntegrand tb lam_n t ℏ R φ) -
      realAxisModeIntegral tb lam_n t ℏ ε R := by
  have hr0 : 0 < r := hε0.trans hεr; have hrR : r < R := hrn.trans hnR
  have hup := half_annulus_upper tb hlamn him hε0 hεr (Or.inl hrn) t ℏ
  have hlo := half_annulus_lower tb hlamn him hr0 hrR (Or.inr ⟨hrn, hnR⟩) t ℏ
  have hno_up : ¬(ε < ‖lam_n‖ ∧ ‖lam_n‖ < r ∧ 0 < lam_n.im) := fun h ↦ hrn.not_gt h.2.1
  simp only [hno_up, ↓reduceIte] at hup; simp only [hrn, hnR, true_and] at hlo
  rw [circleIntegral_joukowskyModeIntegrand_eq_split tb hlamn hr0 hrn.ne t ℏ,
    realAxis_split tb him hε0 hεr hrR t ℏ]
  split_ifs at hlo ⊢ <;> linear_combination hup - hlo

/-! ### 3. Operator-Level `ε → 0⁺, R → ∞` Contour Deformation Limits (`L1800`--`L1834`) -/

private def largeAsymp (tb : TightBindingImpurity) (lam_k : ℂ) (t ℏ R φ : ℝ) : ℂ :=
  let lam : ℂ := (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  (2 * (Real.pi : ℂ))⁻¹ *
    Complex.exp (Complex.I * (tb.W : ℂ) * (t : ℂ) / (ℏ : ℂ) * (lam + lam⁻¹)) * (lam_k * lam)

private lemma sum_lam_smul_blockOp_eq_zero (tb : TightBindingImpurity)
    (lam_n : Fin 4 → ℂ) (Ψ : Fin 4 → (Fin 2 ⊕ Fin 2 → ℂ))
    (hEig : ∀ n, (QuadraticPencil.ofTightBinding tb).matA *ᵥ Ψ n =
      lam_n n • ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n) =
      if m = n then 1 else 0) :
    let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
    ∑ n : Fin 4, lam_n n •
      (ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0 :
        SplitHilbert →L[ℂ] SplitHilbert) = 0 := by
  dsimp only; set ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
  have hzero :=
    sum_lam_smul_vecMulVec_eq_zero (QuadraticPencil.ofTightBinding tb) lam_n Ψ hEig hOrth
  have hsum_mat : ∑ n : Fin 4, lam_n n • matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n)) = 0 := by
    have hm : matrixToSystemOp (∑ n : Fin 4, lam_n n • Matrix.vecMulVec (ψ n) (ψ n)) = 0 := by
      rw [hzero]; ext v k; simp [matrixToSystemOp_apply]
    rw [← hm]; ext v k
    simp [matrixToSystemOp_apply, Matrix.sum_apply, Finset.sum_mul, mul_add,
      Finset.sum_add_distrib, mul_assoc]
  have hblk : ∀ (s : Finset (Fin 4)),
      (∑ n ∈ s, lam_n n • (ContinuousLinearMap.blockOp
        (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0 :
          SplitHilbert →L[ℂ] SplitHilbert)) =
      ContinuousLinearMap.blockOp
        (∑ n ∈ s, lam_n n • matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0 := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => ext y; simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ih]
      apply ContinuousLinearMap.ext; intro y
      apply WithLp.ofLp_injective 2
      exact Prod.ext (by simp [ContinuousLinearMap.blockOp_apply])
        (by simp [ContinuousLinearMap.blockOp_apply])
  rw [hblk Finset.univ, hsum_mat]; ext x; simp

private lemma sum_largeArc_eq_sub_asymp (tb : TightBindingImpurity)
    (lam_n : Fin 4 → ℂ) (Ψ : Fin 4 → (Fin 2 ⊕ Fin 2 → ℂ))
    (hEig : ∀ n, (QuadraticPencil.ofTightBinding tb).matA *ᵥ Ψ n =
      lam_n n • ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n) =
      if m = n then 1 else 0)
    (hn0 : ∀ n, lam_n n ≠ 0) {R : ℝ} (hR0 : 0 < R) (hRn : ∀ n, ‖lam_n n‖ < R) (a b t ℏ : ℝ) :
    let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
    let P_n : Fin 4 → (SplitHilbert →L[ℂ] SplitHilbert) := fun n ↦
      ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0
    (∑ n : Fin 4, (∫ φ in a..b, joukowskyArcIntegrand tb (lam_n n) t ℏ R φ) • P_n n) =
      ∑ n : Fin 4, (∫ φ in a..b, (joukowskyArcIntegrand tb (lam_n n) t ℏ R φ -
        largeAsymp tb (lam_n n) t ℏ R φ)) • P_n n := by
  dsimp only; set ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
  set P_n : Fin 4 → (SplitHilbert →L[ℂ] SplitHilbert) := fun n ↦
    ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0
  let base : ℝ → ℂ := fun φ ↦ largeAsymp tb 1 t ℏ R φ
  have hlam_cont : Continuous (fun φ : ℝ ↦ (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hbase_cont : Continuous base :=
    (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul (hlam_cont.add
      (hlam_cont.inv₀ fun _ ↦
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hR0.ne') (Complex.exp_ne_zero _)))))).mul
      (continuous_const.mul hlam_cont)
  have hzero_P : ∑ n : Fin 4, lam_n n • P_n n = 0 :=
    sum_lam_smul_blockOp_eq_zero tb lam_n Ψ hEig hOrth
  have hcancel : ∑ n : Fin 4, (∫ φ in a..b, lam_n n * base φ) • P_n n = 0 := by
    have h1 : ∀ n : Fin 4, (∫ φ in a..b, lam_n n * base φ) • P_n n =
        (∫ φ in a..b, base φ) • (lam_n n • P_n n) := fun n ↦ by
      rw [intervalIntegral.integral_const_mul, smul_smul, mul_comm]
    rw [Finset.sum_congr rfl fun n _ ↦ h1 n, ← Finset.smul_sum, hzero_P, smul_zero]
  rw [← sub_zero (∑ n : Fin 4, _), ← hcancel, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change (∫ φ in a..b, joukowskyArcIntegrand tb (lam_n n) t ℏ R φ) • P_n n -
      (∫ φ in a..b, lam_n n * base φ) • P_n n =
    (∫ φ in a..b, (joukowskyArcIntegrand tb (lam_n n) t ℏ R φ -
      largeAsymp tb (lam_n n) t ℏ R φ)) • P_n n
  rw [← sub_smul]; congr 1
  rw [← intervalIntegral.integral_sub
    ((continuous_joukowskyArcIntegrand_of_ne tb (hn0 n) hR0 (hRn n).ne' t ℏ).intervalIntegrable a b)
    ((hbase_cont.const_mul (lam_n n)).intervalIntegrable a b)]
  exact intervalIntegral.integral_congr fun φ _ ↦ by dsimp only [base, largeAsymp]; ring

private lemma exists_inner_radius (tb : TightBindingImpurity) (lam_n : Fin 4 → ℂ)
    (hn0 : ∀ n, lam_n n ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ‖tbBlockOp tb‖ < tb.W * (r⁻¹ - r) ∧ ∀ n, r < ‖lam_n n‖ := by
  let D : ℝ := ‖tbBlockOp tb‖ + tb.W + 1
  have hD : 0 < D := by dsimp only [D]; linarith [norm_nonneg (tbBlockOp tb), tb.hW]
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun n : Fin 4 ↦ ‖lam_n n‖
  have hm : 0 < m :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun n _ ↦ norm_pos_iff.mpr (hn0 n)
  let r : ℝ := min (min (1 / 2) (tb.W / (2 * D))) (m / 2)
  have hr0 : 0 < r := lt_min (lt_min (by norm_num) (div_pos tb.hW (by positivity))) (half_pos hm)
  have hr12 : r ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hrH : ‖tbBlockOp tb‖ < tb.W * (r⁻¹ - r) := by
    have h1 : 2 * D * r ≤ tb.W :=
      (le_div_iff₀' (by positivity : 0 < 2 * D)).mp ((min_le_left _ _).trans (min_le_right _ _))
    have hmul : 2 * D ≤ tb.W * r⁻¹ :=
      (by field_simp [hr0.ne'] : 2 * D = (2 * D * r) * r⁻¹).trans_le (by gcongr)
    dsimp only [D] at hmul; nlinarith [norm_nonneg (tbBlockOp tb), tb.hW]
  exact ⟨r, hr0, by linarith, hrH, fun n ↦
    ((min_le_right _ _).trans_lt (half_lt_self hm)).trans_le
      (Finset.inf'_le (fun k : Fin 4 ↦ ‖lam_n k‖) (Finset.mem_univ n))⟩

private lemma feshbachP_timeEvol_contour_deform_aux (tb : TightBindingImpurity)
    (lam_n : Fin 4 → ℂ) (Ψ : Fin 4 → (Fin 2 ⊕ Fin 2 → ℂ))
    (hEig : ∀ n, (QuadraticPencil.ofTightBinding tb).matA *ᵥ Ψ n =
      lam_n n • ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n) =
      if m = n then 1 else 0)
    (hn0 : ∀ n, lam_n n ≠ 0) (t ℏ a₁ b₁ a₂ b₂ : ℝ)
    (F : ℝ → ℝ → (SplitHilbert →L[ℂ] SplitHilbert))
    (hsmall : ∀ n : Fin 4, Tendsto (fun ε : ℝ ↦ ∫ φ in a₁..b₁,
      joukowskyArcIntegrand tb (lam_n n) t ℏ ε φ) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hlarge : ∀ n : Fin 4, Tendsto (fun R : ℝ ↦ ∫ φ in a₂..b₂,
      (joukowskyArcIntegrand tb (lam_n n) t ℏ R φ - largeAsymp tb (lam_n n) t ℏ R φ))
      atTop (𝓝 0))
    (hsplit : ∀ {ε r R : ℝ}, 0 < ε → ε < r → (∀ n, r < ‖lam_n n‖) → (∀ n, ‖lam_n n‖ < R) →
      let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
      let P_n : Fin 4 → (SplitHilbert →L[ℂ] SplitHilbert) := fun n ↦
        ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0
      ∑ n : Fin 4, (∮ lam in C(0, r), joukowskyModeIntegrand tb (lam_n n) lam t ℏ) • P_n n =
        F ε R +
        (∑ n : Fin 4, (∫ φ in a₁..b₁, joukowskyArcIntegrand tb (lam_n n) t ℏ ε φ) • P_n n) +
        (∑ n : Fin 4, (∫ φ in a₂..b₂, joukowskyArcIntegrand tb (lam_n n) t ℏ R φ) • P_n n)) :
    Tendsto (fun p : ℝ × ℝ ↦ F p.1 p.2) ((𝓝[>] (0 : ℝ)) ×ˢ atTop)
      (𝓝 (feshbachP ∘L timeEvolCLM (tbBlockOp tb) t ℏ ∘L feshbachP)) := by
  let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
  let P_n : Fin 4 → (SplitHilbert →L[ℂ] SplitHilbert) := fun n ↦
    ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0
  let T : SplitHilbert →L[ℂ] SplitHilbert :=
    feshbachP ∘L timeEvolCLM (tbBlockOp tb) t ℏ ∘L feshbachP
  obtain ⟨r, hr0, hr1, hrH, hrlam⟩ := exists_inner_radius tb lam_n hn0
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun n : Fin 4 ↦ ‖lam_n n‖
  have hM0 : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr (hn0 0))
    (Finset.le_sup' (fun n : Fin 4 ↦ ‖lam_n n‖) (Finset.mem_univ 0))
  let smallSum : ℝ → (SplitHilbert →L[ℂ] SplitHilbert) := fun ε ↦
    ∑ n : Fin 4, (∫ φ in a₁..b₁, joukowskyArcIntegrand tb (lam_n n) t ℏ ε φ) • P_n n
  let largeRem : ℝ → (SplitHilbert →L[ℂ] SplitHilbert) := fun R ↦
    ∑ n : Fin 4, (∫ φ in a₂..b₂, (joukowskyArcIntegrand tb (lam_n n) t ℏ R φ -
      largeAsymp tb (lam_n n) t ℏ R φ)) • P_n n
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum4 : ∀ {f : Fin 4 → ℝ × ℝ → ℝ},
      (∀ n, Tendsto (f n) ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 0)) →
      Tendsto (fun p ↦ ∑ n : Fin 4, f n p) ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 0) := fun hf ↦ by
    simp_rw [Fin.sum_univ_four]; simpa using (((hf 0).add (hf 1)).add (hf 2)).add (hf 3)
  have hsmall_n : Tendsto (fun p : ℝ × ℝ ↦
      ∑ n : Fin 4, ‖∫ φ in a₁..b₁, joukowskyArcIntegrand tb (lam_n n) t ℏ p.1 φ‖ * ‖P_n n‖)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 0) :=
    hsum4 fun n ↦ by simpa [zero_mul] using ((hsmall n).norm.comp tendsto_fst).mul_const ‖P_n n‖
  have hlarge_n : Tendsto (fun p : ℝ × ℝ ↦
      ∑ n : Fin 4, ‖∫ φ in a₂..b₂, (joukowskyArcIntegrand tb (lam_n n) t ℏ p.2 φ -
        largeAsymp tb (lam_n n) t ℏ p.2 φ)‖ * ‖P_n n‖)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 0) :=
    hsum4 fun n ↦ by simpa [zero_mul] using ((hlarge n).norm.comp tendsto_snd).mul_const ‖P_n n‖
  have hbound_t : Tendsto (fun p : ℝ × ℝ ↦
      (∑ n : Fin 4, ‖∫ φ in a₁..b₁, joukowskyArcIntegrand tb (lam_n n) t ℏ p.1 φ‖ * ‖P_n n‖) +
      (∑ n : Fin 4, ‖∫ φ in a₂..b₂, (joukowskyArcIntegrand tb (lam_n n) t ℏ p.2 φ -
        largeAsymp tb (lam_n n) t ℏ p.2 φ)‖ * ‖P_n n‖))
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 0) := by
    simpa only [add_zero] using hsmall_n.add hlarge_n
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_t
  filter_upwards [tendsto_fst.eventually (Ioo_mem_nhdsGT hr0),
    tendsto_snd.eventually (eventually_gt_atTop M)] with p ⟨hε0, hεr⟩ hMR
  have hRn : ∀ n : Fin 4, ‖lam_n n‖ < p.2 := fun n ↦
    lt_of_le_of_lt (Finset.le_sup' (fun k : Fin 4 ↦ ‖lam_n k‖) (Finset.mem_univ n)) hMR
  have hT : T = ∑ n : Fin 4,
      (∮ lam in C(0, r), joukowskyModeIntegrand tb (lam_n n) lam t ℏ) • P_n n :=
    feshbachP_timeEvol_eq_eq1180 tb lam_n Ψ hEig hOrth hn0 hr0 hr1 hrH hrlam t ℏ
  have hlg : (∑ n : Fin 4, (∫ φ in a₂..b₂, joukowskyArcIntegrand tb (lam_n n) t ℏ p.2 φ) • P_n n) =
      largeRem p.2 :=
    sum_largeArc_eq_sub_asymp tb lam_n Ψ hEig hOrth hn0 (hM0.trans hMR) hRn a₂ b₂ t ℏ
  have hsp : ∑ n : Fin 4, (∮ lam in C(0, r), joukowskyModeIntegrand tb (lam_n n) lam t ℏ) • P_n n =
      F p.1 p.2 + smallSum p.1 +
        (∑ n : Fin 4, (∫ φ in a₂..b₂, joukowskyArcIntegrand tb (lam_n n) t ℏ p.2 φ) • P_n n) :=
    hsplit hε0 hεr hrlam hRn
  have hdiff : F p.1 p.2 - T = -(smallSum p.1 + largeRem p.2) := by
    have heq : T = F p.1 p.2 + (smallSum p.1 + largeRem p.2) := by
      rw [hT, hsp, hlg, add_assoc]
    rw [heq]; exact sub_add_cancel_left (F p.1 p.2) (smallSum p.1 + largeRem p.2)
  rw [hdiff, norm_neg]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ norm_smul _ _)
  · exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ norm_smul _ _)

/-- **Operator-level Cauchy Contour Deformation for `t > 0` (`Fig. 17(a)`, `L1800`--`L1828`)**:
as `(ε, R) → (0⁺, ∞)`, the resonant pole residues (`Im λ_n > 0`) plus the truncated real-axis
principal value integral converge in operator norm to `P exp(-i H t / ℏ) P`. -/
theorem feshbachP_timeEvol_contour_deform_pos (tb : TightBindingImpurity)
    (lam_n : Fin 4 → ℂ) (Ψ : Fin 4 → (Fin 2 ⊕ Fin 2 → ℂ))
    (hEig : ∀ n, (QuadraticPencil.ofTightBinding tb).matA *ᵥ Ψ n =
      lam_n n • ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n) =
      if m = n then 1 else 0)
    (hn0 : ∀ n, lam_n n ≠ 0) (him : ∀ n, (lam_n n).im ≠ 0)
    {t ℏ : ℝ} (ht : 0 < t) (hℏ : 0 < ℏ) :
    let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
    let P_n : Fin 4 → (SplitHilbert →L[ℂ] SplitHilbert) := fun n ↦
      ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0
    Tendsto
      (fun p : ℝ × ℝ ↦
        (∑ n : Fin 4,
          (if 0 < (lam_n n).im then joukowskyPoleResidue tb (lam_n n) t ℏ else 0) • P_n n) +
        realAxisOperatorIntegral tb lam_n ψ t ℏ p.1 p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop)
      (𝓝 (feshbachP ∘L timeEvolCLM (tbBlockOp tb) t ℏ ∘L feshbachP)) := by
  dsimp only
  let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
  let P_n : Fin 4 → (SplitHilbert →L[ℂ] SplitHilbert) := fun n ↦
    ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0
  refine feshbachP_timeEvol_contour_deform_aux tb lam_n Ψ hEig hOrth hn0 t ℏ (-Real.pi) 0 0 Real.pi
    (fun ε R ↦ (∑ n : Fin 4,
        (if 0 < (lam_n n).im then joukowskyPoleResidue tb (lam_n n) t ℏ else 0) • P_n n) +
      realAxisOperatorIntegral tb lam_n ψ t ℏ ε R)
    (fun n ↦ tendsto_smallSemicircle_upper_zero tb (hn0 n) ht hℏ)
    (fun n ↦ (tendsto_largeSemicircle_sub_asymptote_zero tb (hn0 n) hℏ).1 ht)
    fun {ε r R} hε0 hεr hrlam hRn ↦ ?_
  dsimp only; rw [realAxisOperatorIntegral_def]; simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [circleIntegral_joukowskyModeIntegrand_deform_upper tb (hn0 n) (him n) hε0 hεr (hrlam n)
    (hRn n) t ℏ]
  ext x; simp only [P_n, ψ, add_apply, smul_apply, add_smul]; abel

/-- **Operator-level Cauchy Contour Deformation for `t < 0` (`Fig. 17(b)`, `L1830`--`L1835`)**:
as `(ε, R) → (0⁺, ∞)`, the anti-resonant pole residues (`Im λ_n < 0`) minus the truncated real-axis
principal value integral converge in operator norm to `P exp(-i H t / ℏ) P`. -/
theorem feshbachP_timeEvol_contour_deform_neg (tb : TightBindingImpurity)
    (lam_n : Fin 4 → ℂ) (Ψ : Fin 4 → (Fin 2 ⊕ Fin 2 → ℂ))
    (hEig : ∀ n, (QuadraticPencil.ofTightBinding tb).matA *ᵥ Ψ n =
      lam_n n • ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ ((QuadraticPencil.ofTightBinding tb).matB *ᵥ Ψ n) =
      if m = n then 1 else 0)
    (hn0 : ∀ n, lam_n n ≠ 0) (him : ∀ n, (lam_n n).im ≠ 0)
    {t ℏ : ℝ} (ht : t < 0) (hℏ : 0 < ℏ) :
    let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
    let P_n : Fin 4 → (SplitHilbert →L[ℂ] SplitHilbert) := fun n ↦
      ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0
    Tendsto
      (fun p : ℝ × ℝ ↦
        (∑ n : Fin 4,
          (if (lam_n n).im < 0 then joukowskyPoleResidue tb (lam_n n) t ℏ else 0) • P_n n) -
        realAxisOperatorIntegral tb lam_n ψ t ℏ p.1 p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop)
      (𝓝 (feshbachP ∘L timeEvolCLM (tbBlockOp tb) t ℏ ∘L feshbachP)) := by
  dsimp only
  let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
  let P_n : Fin 4 → (SplitHilbert →L[ℂ] SplitHilbert) := fun n ↦
    ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0
  refine feshbachP_timeEvol_contour_deform_aux tb lam_n Ψ hEig hOrth hn0 t ℏ 0 Real.pi (-Real.pi) 0
    (fun ε R ↦ (∑ n : Fin 4,
        (if (lam_n n).im < 0 then joukowskyPoleResidue tb (lam_n n) t ℏ else 0) • P_n n) -
      realAxisOperatorIntegral tb lam_n ψ t ℏ ε R)
    (fun n ↦ tendsto_smallSemicircle_lower_zero tb (hn0 n) ht hℏ)
    (fun n ↦ (tendsto_largeSemicircle_sub_asymptote_zero tb (hn0 n) hℏ).2 ht)
    fun {ε r R} hε0 hεr hrlam hRn ↦ ?_
  dsimp only; rw [realAxisOperatorIntegral_def]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [circleIntegral_joukowskyModeIntegrand_deform_lower tb (hn0 n) (him n) hε0 hεr (hrlam n)
    (hRn n) t ℏ]
  ext x; simp only [P_n, ψ, add_apply, sub_apply, smul_apply, add_smul, sub_smul]; abel

/-- Unconditional Table 1 contour-deformation instantiation (`Fig. 17(a)`--`(b)`, `tab1`):
for `t > 0`, only the two decaying resonant poles `λ₁, λ₃` (`Im λ_k > 0`, `Im E(λ_k) < 0`)
enter the pole sum; for `t < 0`, only the two anti-resonant poles `λ₂, λ₄` (`Im λ_k < 0`,
`Im E(λ_k) > 0`) enter the pole sum. -/
theorem tableOne_contour_deform_pos_neg {ℏ : ℝ} (hℏ : 0 < ℏ) :
    let lam_n : Fin 4 → ℂ :=
      fun | 0 => tableOneLam₁ | 1 => tableOneLam₂ | 2 => tableOneLam₃ | 3 => tableOneLam₄
    let pv : Fin 4 → (Fin 2 → ℂ) :=
      fun | 0 => ![1, 1] | 1 => ![1, 1] | 2 => ![1, -1] | 3 => ![1, -1]
    let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦
      Complex.exp (Complex.log ((2 * (1 - (3 / 4 : ℂ) * lam_n n ^ 2))⁻¹) / 2) • pv n
    let P_n : Fin 4 → (SplitHilbert →L[ℂ] SplitHilbert) := fun n ↦
      ContinuousLinearMap.blockOp (matrixToSystemOp (Matrix.vecMulVec (ψ n) (ψ n))) 0 0 0
    (0 < tableOneLam₁.im ∧ tableOneLam₂.im < 0 ∧ 0 < tableOneLam₃.im ∧ tableOneLam₄.im < 0) ∧
    ((tableOneConfig.energyOfLambda tableOneLam₁).im < 0 ∧
      0 < (tableOneConfig.energyOfLambda tableOneLam₂).im ∧
      (tableOneConfig.energyOfLambda tableOneLam₃).im < 0 ∧
      0 < (tableOneConfig.energyOfLambda tableOneLam₄).im) ∧
    (∀ t : ℝ, 0 < t →
      Tendsto
        (fun p : ℝ × ℝ ↦
          joukowskyPoleResidue tableOneConfig tableOneLam₁ t ℏ • P_n 0 +
          joukowskyPoleResidue tableOneConfig tableOneLam₃ t ℏ • P_n 2 +
          realAxisOperatorIntegral tableOneConfig lam_n ψ t ℏ p.1 p.2)
        ((𝓝[>] (0 : ℝ)) ×ˢ atTop)
        (𝓝 (feshbachP ∘L timeEvolCLM (tbBlockOp tableOneConfig) t ℏ ∘L feshbachP))) ∧
    (∀ t : ℝ, t < 0 →
      Tendsto
        (fun p : ℝ × ℝ ↦
          joukowskyPoleResidue tableOneConfig tableOneLam₂ t ℏ • P_n 1 +
          joukowskyPoleResidue tableOneConfig tableOneLam₄ t ℏ • P_n 3 -
          realAxisOperatorIntegral tableOneConfig lam_n ψ t ℏ p.1 p.2)
        ((𝓝[>] (0 : ℝ)) ×ˢ atTop)
        (𝓝 (feshbachP ∘L timeEvolCLM (tbBlockOp tableOneConfig) t ℏ ∘L feshbachP))) := by
  dsimp only
  let lam_n : Fin 4 → ℂ :=
    fun | 0 => tableOneLam₁ | 1 => tableOneLam₂ | 2 => tableOneLam₃ | 3 => tableOneLam₄
  let pv : Fin 4 → (Fin 2 → ℂ) :=
    fun | 0 => ![1, 1] | 1 => ![1, 1] | 2 => ![1, -1] | 3 => ![1, -1]
  let nf : Fin 4 → ℂ :=
    fun n ↦ Complex.exp (Complex.log ((2 * (1 - (3 / 4 : ℂ) * lam_n n ^ 2))⁻¹) / 2)
  let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ nf n • pv n
  let Ψ : Fin 4 → (Fin 2 ⊕ Fin 2 → ℂ) := fun n ↦ pencilLift (lam_n n) (ψ n)
  have hl : ∀ {p s : ℝ} {lam : ℂ}, lam = resonanceRoot tableOneConfig p s → p ^ 2 = 1 →
      lam.re = -p / 3 ∧ lam.im = s * Real.sqrt (11 / 4) / (3 / 2) := fun {p s lam} h hp ↦ by
    rw [h]; simp only [resonanceRoot_re, resonanceRoot_im, tableOneConfig_v₀, tableOneConfig_w₁,
      tableOneConfig_theta]
    rw [show 4 * (3 / 4 : ℝ) - (0 + p * (1 / 2)) ^ 2 = 11 / 4 by linear_combination -(hp / 4)]
    exact ⟨by ring, by ring⟩
  have h0 := hl tableOneBenchmark_row1.1 (by norm_num)
  have h1 := hl tableOneBenchmark_row2.1 (by norm_num)
  have h2 := hl tableOneBenchmark_row3.1 (by norm_num)
  have h3 := hl tableOneBenchmark_row4.1 (by norm_num)
  have hsq : 0 < Real.sqrt (11 / 4) / (3 / 2) := by positivity
  have him0 : 0 < tableOneLam₁.im := by rw [h0.2]; linarith
  have him1 : tableOneLam₂.im < 0 := by rw [h1.2]; linarith
  have him2 : 0 < tableOneLam₃.im := by rw [h2.2]; linarith
  have him3 : tableOneLam₄.im < 0 := by rw [h3.2]; linarith
  have hnsq : ∀ n : Fin 4, ‖lam_n n‖ ^ 2 = 4 / 3 := fun n ↦ match n with
    | 0 => tableOneBenchmark_row1.2.2.2.2.1 | 1 => tableOneBenchmark_row2.2.2.2.2.1
    | 2 => tableOneBenchmark_row3.2.2.2.2.1 | 3 => tableOneBenchmark_row4.2.2.2.2.1
  have hn0 : ∀ n : Fin 4, lam_n n ≠ 0 := fun n ↦
    norm_pos_iff.mp (by nlinarith [hnsq n, norm_nonneg (lam_n n)])
  have him : ∀ n : Fin 4, (lam_n n).im ≠ 0 := fun n ↦ by
    fin_cases n <;> first | exact him0.ne' | exact him1.ne | exact him2.ne' | exact him3.ne
  have hEim : ∀ n : Fin 4,
      (tableOneConfig.energyOfLambda (lam_n n)).im = -(1 / 4) * (lam_n n).im := fun n ↦ by
    rw [(energyOfLambda_re_im tableOneConfig (hn0 n)).2, hnsq n, tableOneConfig_W]; ring
  have hden : ∀ n : Fin 4, 2 * (1 - (3 / 4 : ℂ) * lam_n n ^ 2) ≠ 0 := fun n hc ↦ by
    have him' := congrArg Complex.im hc
    simp only [Complex.mul_im, Complex.sub_im, Complex.one_im, Complex.zero_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im, sq] at him'
    fin_cases n <;> simp only [lam_n, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2] at him' <;>
      linarith
  have hinj : Function.Injective lam_n := fun m n h ↦ by
    have hre := congrArg Complex.re h; have him' := congrArg Complex.im h
    fin_cases m <;> fin_cases n <;> first | rfl |
      (simp only [lam_n, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2] at hre him'; linarith)
  have hEig : ∀ n, (QuadraticPencil.ofTightBinding tableOneConfig).matA *ᵥ Ψ n =
      lam_n n • ((QuadraticPencil.ofTightBinding tableOneConfig).matB *ᵥ Ψ n) := fun n ↦ by
    rw [show Ψ n = pencilLift (lam_n n) (ψ n) from rfl, matA_mulVec_eq_smul_matB_iff,
      show ψ n = nf n • pv n from rfl, Matrix.mulVec_smul]
    suffices h : (QuadraticPencil.ofTightBinding tableOneConfig).eval (lam_n n) *ᵥ pv n = 0 by
      rw [h, smul_zero]
    rw [← effectiveMatrix_eigen_iff_ofTightBinding_eval tableOneConfig (hn0 n)]
    exact match n with
      | 0 => tableOneBenchmark_row1.2.2.1 ▸ tableOneBenchmark_row1.2.2.2.1
      | 1 => tableOneBenchmark_row2.2.2.1 ▸ tableOneBenchmark_row2.2.2.2.1
      | 2 => tableOneBenchmark_row3.2.2.1 ▸ tableOneBenchmark_row3.2.2.2.1
      | 3 => tableOneBenchmark_row4.2.2.1 ▸ tableOneBenchmark_row4.2.2.2.1
  have hOrth : ∀ m n, Ψ m ⬝ᵥ ((QuadraticPencil.ofTightBinding tableOneConfig).matB *ᵥ Ψ n) =
      if m = n then 1 else 0 := fun m n ↦
    (biorthogonal_eq980 (QuadraticPencil.ofTightBinding tableOneConfig) lam_n Ψ hEig hinj
      fun k ↦ by
        have hθ : (tableOneConfig.theta : ℂ) = 3 / 4 := by rw [tableOneConfig_theta]; norm_num
        have hnf2 : nf k ^ 2 = (2 * (1 - (3 / 4 : ℂ) * lam_n k ^ 2))⁻¹ := by
          dsimp only [nf]; rw [sq, ← Complex.exp_add, add_halves,
            Complex.exp_log (inv_ne_zero (hden k))]
        have h1' : Ψ k ⬝ᵥ ((QuadraticPencil.ofTightBinding tableOneConfig).matB *ᵥ Ψ k) =
            nf k ^ 2 * (2 * (1 - (3 / 4 : ℂ) * lam_n k ^ 2)) := by
          rw [QuadraticPencil.matB_def, QuadraticPencil.ofTightBinding_thetaMat, hθ]
          fin_cases k <;> simp [Ψ, ψ, pv, lam_n, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
            Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] <;> ring
        rw [h1', hnf2, inv_mul_cancel₀ (hden k)]).1 m n
  have hC : ∀ n : Fin 4, (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n = ψ n :=
    fun n ↦ matC_transpose_mulVec_pencilLift _ _
  refine ⟨⟨him0, him1, him2, him3⟩,
    ⟨by linarith [hEim 0], by linarith [hEim 1], by linarith [hEim 2], by linarith [hEim 3]⟩,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · refine (feshbachP_timeEvol_contour_deform_pos tableOneConfig lam_n Ψ hEig hOrth hn0 him
      ht hℏ).congr fun p ↦ ?_
    ext x
    simp only [hC, Fin.sum_univ_four, lam_n, him0, him2, him1.not_gt, him3.not_gt, ↓reduceIte,
      add_apply, smul_apply, zero_smul, add_zero]; rfl
  · refine (feshbachP_timeEvol_contour_deform_neg tableOneConfig lam_n Ψ hEig hOrth hn0 him
      ht hℏ).congr fun p ↦ ?_
    ext x
    simp only [hC, Fin.sum_univ_four, lam_n, him1, him3, him0.not_gt, him2.not_gt, ↓reduceIte,
      add_apply, sub_apply, smul_apply, zero_smul, zero_add, add_zero]; rfl

end

end Papers.arxiv_2602_14105
