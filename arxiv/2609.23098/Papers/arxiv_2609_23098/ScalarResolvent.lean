module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, "A short operator proof
   of Hoeffding inequalities for Markov chains", arXiv:2609.23098 (v1),
   https://arxiv.org/abs/2609.23098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23098.ScalarMulOperators

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.SubGaussian

/-!
# One-Step Rank-One Resolvent Bound and Effective Bernoulli Shrinkage

Formalization of the one-step rank-one resolvent bound (`\label{lem:rank1-resolvent}`),
positivity of the resolvent denominator (`\label{prop:cs-weights-positive}`), and the effective
Bernoulli parameter shrinkage (`\label{rem:meaning-of-p}`, `\label{eq:p-shrinkage}`) from
Section 2 of Oleksii Kachaiev, *"A short operator proof of Hoeffding inequalities for Markov
chains"* (`arXiv:2609.23098v1`).

## Main declarations

* `effectiveBernoulliParam` and `effectiveBernoulliParam_sub_half`: shrunk Bernoulli parameter
  `p = (λ + (1 - λ) μ) / (1 + λ)` and `p - 1 / 2 = ((1 - λ) / (1 + λ)) (μ - 1 / 2)`.
* `scalarResolventTarget` and `scalar_resolvent_denominator_pos`: target one-step bound `R_θ`
  (`\label{eq:r-theta-def}`) and strict positivity of `R_θ - λ e^{θ x}` on `[a, b]`
  (`\label{prop:cs-weights-positive}`).
* `psiResolvent`, `convexOn_psiResolvent`, `psiResolvent_le_endpoint_interp`,
  `resolvent_criterion`, and `rankOne_resolvent_bound`: convexity of
  `ψ_r(x) = e^{θ x} / (r - λ e^{θ x})`, resolvent criterion `(1 - λ) π(ψ_r ∘ f) ≤ 1`, and the
  symmetrized one-step operator norm bound `‖M_{e^{θ f}}^{1/2} Q_λ M_{e^{θ f}}^{1/2}‖ ≤ R_θ`
  (`\label{lem:rank1-resolvent}`).

## Source correspondence

* Section 2, Rank-one resolvent bound (`main.tex`,
  lines 362–530, `\label{lem:rank1-resolvent}`, `\label{rem:meaning-of-p}`,
  `\label{prop:cs-weights-positive}`): `effectiveBernoulliParam`,
  `effectiveBernoulliParam_sub_half`, `scalarResolventTarget`,
  `scalar_resolvent_denominator_pos`, `psiResolvent`, `convexOn_psiResolvent`,
  `psiResolvent_le_endpoint_interp`, `resolvent_criterion`, `rankOne_resolvent_bound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_23098

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProduct

/-! ### Effective Bernoulli parameter (`rem:meaning-of-p`) -/

section BernoulliParam

/-- The effective Bernoulli parameter `p = (λ + (1 - λ) μ) / (1 + λ)` arising in the
one-step scalar resolvent reduction (`\label{eq:prob-p}`, `\label{rem:meaning-of-p}`). -/
def effectiveBernoulliParam (lam μ : ℝ) : ℝ :=
  (lam + (1 - lam) * μ) / (1 + lam)

/-- Definition lemma for `effectiveBernoulliParam`. -/
theorem effectiveBernoulliParam_def (lam μ : ℝ) :
    effectiveBernoulliParam lam μ = (lam + (1 - lam) * μ) / (1 + lam) :=
  (rfl)

/-- For `lam ∈ [0, 1)` and `μ ∈ [0, 1]`, `effectiveBernoulliParam lam μ` lies in `[0, 1]`. -/
theorem effectiveBernoulliParam_mem_Icc {lam μ : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    effectiveBernoulliParam lam μ ∈ Set.Icc 0 1 := by
  rw [effectiveBernoulliParam_def]
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1.le
  have hden : 0 < 1 + lam := by linarith
  exact ⟨div_nonneg (by nlinarith) hden.le, (div_le_one hden).mpr (by nlinarith)⟩

/-- Shrinkage identity (`\label{eq:p-shrinkage}`, `\label{rem:meaning-of-p}`):
`p - 1 / 2 = ((1 - λ) / (1 + λ)) * (μ - 1 / 2)`. -/
theorem effectiveBernoulliParam_sub_half (lam μ : ℝ) (hlam : lam ≠ -1) :
    effectiveBernoulliParam lam μ - 1 / 2 = (1 - lam) / (1 + lam) * (μ - 1 / 2) := by
  rw [effectiveBernoulliParam_def]
  have h1 : 1 + lam ≠ 0 := fun h ↦ hlam (by linarith)
  field_simp
  ring

private lemma effectiveBernoulliParam_mean_eq {lam μ a b : ℝ} (hlam : lam ≠ -1) :
    (1 - effectiveBernoulliParam lam μ) * a + effectiveBernoulliParam lam μ * b =
      ((1 - lam) * ((1 - μ) * a + μ * b) + lam * (a + b)) / (1 + lam) := by
  rw [effectiveBernoulliParam_def]
  have h1 : 1 + lam ≠ 0 := fun h ↦ hlam (by linarith)
  field_simp
  ring

private lemma one_add_mul_effectiveBernoulliParam_comb {lam μ A B : ℝ} (hlam : lam ≠ -1) :
    (1 + lam) * ((1 - effectiveBernoulliParam lam μ) * A + effectiveBernoulliParam lam μ * B) =
      lam * (A + B) + (1 - lam) * ((1 - μ) * A + μ * B) := by
  rw [effectiveBernoulliParam_def]
  have h1 : 1 + lam ≠ 0 := fun h ↦ hlam (by linarith)
  field_simp
  ring

end BernoulliParam

/-! ### Scalar resolvent target and denominator positivity (`prop:cs-weights-positive`) -/

section ResolventTarget

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The one-step scalar resolvent target
`R_θ = exp(θ * ∫ y, f y ∂π + ((1 + λ) / (1 - λ)) * (θ ^ 2 * (b - a) ^ 2 / 8))`
(`\label{eq:r-theta-def}`). -/
def scalarResolventTarget (π : Measure 𝒳) (a b : ℝ) (f : 𝒳 → ℝ) (lam θ : ℝ) : ℝ :=
  Real.exp (θ * ∫ y, f y ∂π + (1 + lam) / (1 - lam) * (θ ^ 2 * (b - a) ^ 2 / 8))

/-- Definition lemma for `scalarResolventTarget`. -/
theorem scalarResolventTarget_def (π : Measure 𝒳) (a b : ℝ) (f : 𝒳 → ℝ) (lam θ : ℝ) :
    scalarResolventTarget π a b f lam θ =
      Real.exp (θ * ∫ y, f y ∂π + (1 + lam) / (1 - lam) * (θ ^ 2 * (b - a) ^ 2 / 8)) :=
  (rfl)

/-- `scalarResolventTarget` is strictly positive. -/
theorem scalarResolventTarget_pos (π : Measure 𝒳) (a b : ℝ) (f : 𝒳 → ℝ) (lam θ : ℝ) :
    0 < scalarResolventTarget π a b f lam θ :=
  Real.exp_pos _

private lemma log_helper_pos {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    0 < -2 * (1 - lam) / (1 + lam) - Real.log lam := by
  let g : ℝ → ℝ := fun t ↦ -2 * (1 - t) / (1 + t) - Real.log t
  have hg1 : g 1 = 0 := by simp [g]
  have hderiv : ∀ t ∈ Set.Ioo lam 1, HasDerivAt g (-(1 - t) ^ 2 / (t * (1 + t) ^ 2)) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans hlam0 ht.1)
    have h1t : 1 + t ≠ 0 := by linarith [lt_trans hlam0 ht.1]
    have h1 : HasDerivAt (fun s ↦ -2 * (1 - s)) 2 t := by
      simpa using ((hasDerivAt_id t).const_sub 1).const_mul (-2 : ℝ)
    have h2 : HasDerivAt (fun s ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    convert (h1.div h2 h1t).sub (Real.hasDerivAt_log ht0) using 1
    field_simp
    ring
  have hcont : ContinuousOn g (Set.Icc lam 1) := ContinuousOn.sub
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by linarith [ht.1])
    (Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le hlam0 ht.1))
  have hanti : StrictAntiOn g (Set.Icc lam 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc lam 1) hcont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hderiv t ht).deriv]
    have htpos : 0 < t := lt_trans hlam0 ht.1
    exact div_neg_of_neg_of_pos
      (neg_lt_zero.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt ht.2)))) (by positivity)
  have hlt : g 1 < g lam := hanti ⟨le_rfl, hlam1.le⟩ ⟨hlam1.le, le_rfl⟩ hlam1
  rwa [hg1] at hlt

private lemma integral_mem_Icc_of_mem_Icc (π : Measure 𝒳) [IsProbabilityMeasure π]
    {a b : ℝ} {f : 𝒳 → ℝ} (hf : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc a b) :
    ∫ x, f x ∂π ∈ Set.Icc a b := by
  have hint : Integrable f π :=
    Integrable.of_mem_Icc a b hf.aemeasurable (Eventually.of_forall hf_mem)
  exact ⟨(by simp [probReal_univ] : a = ∫ _, a ∂π).trans_le
      (integral_mono (integrable_const a) hint fun x ↦ (hf_mem x).1),
    (integral_mono hint (integrable_const b) fun x ↦ (hf_mem x).2).trans_eq
      (by simp [probReal_univ])⟩

/-- Positivity of the resolvent denominator (`\label{prop:cs-weights-positive}`): for `a < b`,
measurable `f : 𝒳 → [a, b]`, `lam ∈ [0, 1)`, `θ : ℝ`, and `x ∈ [a, b]`, the resolvent denominator
`R_θ - λ e^{θ x}` is strictly positive. -/
theorem scalar_resolvent_denominator_pos (π : Measure 𝒳) [IsProbabilityMeasure π]
    {a b : ℝ} (hab : a < b) {f : 𝒳 → ℝ} (hf : Measurable f)
    (hf_mem : ∀ x, f x ∈ Set.Icc a b) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (θ : ℝ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    0 < scalarResolventTarget π a b f lam θ - lam * Real.exp (θ * x) := by
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · simp [scalarResolventTarget_pos]
  · have hmean := integral_mem_Icc_of_mem_Icc π hf hf_mem
    have hdiff : -(b - a) * |θ| ≤ θ * (∫ y, f y ∂π) - θ * x := by
      rcases le_total 0 θ with hθ | hθ
      · rw [abs_of_nonneg hθ]
        linarith [mul_le_mul_of_nonneg_left hmean.1 hθ, mul_le_mul_of_nonneg_left hx.2 hθ]
      · rw [abs_of_nonpos hθ]
        linarith [mul_le_mul_of_nonpos_right hmean.2 hθ, mul_le_mul_of_nonpos_right hx.1 hθ]
    have h1m : 0 < 1 - lam := sub_pos.mpr hlam1
    have h1p : 0 < 1 + lam := by linarith
    have hba : 0 < b - a := sub_pos.mpr hab
    set c : ℝ := (1 + lam) / (1 - lam) * (b - a) ^ 2 / 8
    have hc : 0 < c := by positivity
    have hquad : -2 * (1 - lam) / (1 + lam) ≤ c * |θ| ^ 2 - (b - a) * |θ| := by
      have hsq : 0 ≤ c * (|θ| - (b - a) / (2 * c)) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
      have hid : c * |θ| ^ 2 - (b - a) * |θ| =
          c * (|θ| - (b - a) / (2 * c)) ^ 2 - (b - a) ^ 2 / (4 * c) := by
        have hc0 : c ≠ 0 := ne_of_gt hc
        field_simp
        ring
      have hmin : (b - a) ^ 2 / (4 * c) = 2 * (1 - lam) / (1 + lam) := by
        dsimp [c]
        have h1m0 : 1 - lam ≠ 0 := ne_of_gt h1m
        have h1p0 : 1 + lam ≠ 0 := ne_of_gt h1p
        have hba0 : b - a ≠ 0 := ne_of_gt hba
        field_simp
        ring
      have hneg : -(2 * (1 - lam) / (1 + lam)) = -2 * (1 - lam) / (1 + lam) := by ring
      linarith
    have hg : 0 < -2 * (1 - lam) / (1 + lam) - Real.log lam := log_helper_pos hlam_pos hlam1
    have hrew : (1 + lam) / (1 - lam) * (θ ^ 2 * (b - a) ^ 2 / 8) = c * |θ| ^ 2 := by
      dsimp [c]
      rw [sq_abs]
      ring
    rw [sub_pos, scalarResolventTarget_def, show lam * Real.exp (θ * x) =
      Real.exp (Real.log lam + θ * x) by rw [Real.exp_add, Real.exp_log hlam_pos]]
    exact Real.exp_lt_exp.mpr (by rw [hrew]; linarith)

end ResolventTarget

/-! ### Scalar resolvent convexity and rank-one resolvent bound (`lem:rank1-resolvent`) -/

section RankOneResolvent

/-- The scalar resolvent integrand `ψ_r(x) = exp(θ * x) / (r - λ * exp(θ * x))`
(`\label{eq:psi-r-def}`). -/
def psiResolvent (lam θ r x : ℝ) : ℝ :=
  Real.exp (θ * x) / (r - lam * Real.exp (θ * x))

/-- Definition lemma for `psiResolvent`. -/
theorem psiResolvent_def (lam θ r x : ℝ) :
    psiResolvent lam θ r x = Real.exp (θ * x) / (r - lam * Real.exp (θ * x)) :=
  (rfl)

/-- `psiResolvent lam θ r x` is non-negative whenever `r - lam * exp (θ * x) > 0`. -/
theorem psiResolvent_nonneg {lam θ r x : ℝ} (hpos : 0 < r - lam * Real.exp (θ * x)) :
    0 ≤ psiResolvent lam θ r x :=
  div_nonneg (Real.exp_nonneg _) hpos.le

private lemma convex_resolventDomain {lam θ r : ℝ} (hlam : 0 ≤ lam) :
    Convex ℝ {x : ℝ | 0 < r - lam * Real.exp (θ * x)} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simpa using hx
  · have hconv := convexOn_exp.2 (Set.mem_univ (θ * x)) (Set.mem_univ (θ * y)) ha hb hab
    simp only [smul_eq_mul] at hconv ⊢
    rw [show θ * (a * x + b * y) = a * (θ * x) + b * (θ * y) by ring]
    have hmul : lam * Real.exp (a * (θ * x) + b * (θ * y)) ≤
        a * (lam * Real.exp (θ * x)) + b * (lam * Real.exp (θ * y)) :=
      (mul_le_mul_of_nonneg_left hconv hlam_pos.le).trans_eq (by ring)
    have hr_comb : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    have hstrict : a * (lam * Real.exp (θ * x)) + b * (lam * Real.exp (θ * y)) < r := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hab
        subst hab
        simpa using hy
      · linarith [mul_lt_mul_of_pos_left (sub_pos.mp hx) ha_pos,
          mul_le_mul_of_nonneg_left (sub_pos.mp hy).le hb]
    linarith

/-- Convexity of `x ↦ ψ_r(x)` on `[a, b]` whenever `0 ≤ lam`, `0 < r`, and
`r - lam * exp (θ * x) > 0` for all `x ∈ [a, b]` (`\label{lem:rank1-resolvent}`). -/
theorem convexOn_psiResolvent {a b lam θ r : ℝ} (hlam : 0 ≤ lam) (hr : 0 < r)
    (hadm : ∀ x ∈ Set.Icc a b, 0 < r - lam * Real.exp (θ * x)) :
    ConvexOn ℝ (Set.Icc a b) (psiResolvent lam θ r) := by
  let D : Set ℝ := {x : ℝ | 0 < r - lam * Real.exp (θ * x)}
  have hD_open : IsOpen D := isOpen_lt continuous_const (by fun_prop)
  let f1 : ℝ → ℝ := fun x ↦ θ * r * Real.exp (θ * x) / (r - lam * Real.exp (θ * x)) ^ 2
  let f2 : ℝ → ℝ := fun x ↦ θ ^ 2 * r * Real.exp (θ * x) * (r + lam * Real.exp (θ * x)) /
    (r - lam * Real.exp (θ * x)) ^ 3
  have hf_cont : ContinuousOn (psiResolvent lam θ r) D :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ne_of_gt hx
  have hf1_deriv : ∀ x ∈ interior D,
      HasDerivWithinAt (psiResolvent lam θ r) (f1 x) (interior D) x := by
    intro x hx
    rw [hD_open.interior_eq] at hx
    have hden0 : r - lam * Real.exp (θ * x) ≠ 0 := ne_of_gt hx
    have hexp : HasDerivAt (fun s ↦ Real.exp (θ * s)) (Real.exp (θ * x) * θ) x := by
      simpa using ((hasDerivAt_id x).const_mul θ).exp
    refine (hexp.div ((hexp.const_mul lam).const_sub r) hden0).hasDerivWithinAt.congr_deriv ?_
    dsimp [f1]
    field_simp
    ring
  have hf2_deriv : ∀ x ∈ interior D, HasDerivWithinAt f1 (f2 x) (interior D) x := by
    intro x hx
    rw [hD_open.interior_eq] at hx
    have hden0 : r - lam * Real.exp (θ * x) ≠ 0 := ne_of_gt hx
    have hexp : HasDerivAt (fun s ↦ Real.exp (θ * s)) (Real.exp (θ * x) * θ) x := by
      simpa using ((hasDerivAt_id x).const_mul θ).exp
    refine ((hexp.const_mul (θ * r)).div (((hexp.const_mul lam).const_sub r).pow 2)
      (pow_ne_zero 2 hden0)).hasDerivWithinAt.congr_deriv ?_
    dsimp [f2]
    field_simp
    ring
  have hf2_nonneg : ∀ x ∈ interior D, 0 ≤ f2 x := by
    intro x hx
    rw [hD_open.interior_eq] at hx
    dsimp [f2]
    have h1 : 0 ≤ r + lam * Real.exp (θ * x) := by positivity
    have h2 : 0 < (r - lam * Real.exp (θ * x)) ^ 3 := pow_pos hx 3
    positivity
  exact (convexOn_of_hasDerivWithinAt2_nonneg (convex_resolventDomain hlam) hf_cont
    hf1_deriv hf2_deriv hf2_nonneg).subset (fun x hx ↦ hadm x hx) (convex_Icc a b)

/-- Endpoint convex interpolation bound (`\label{eq:psi-r-fx-convexity}`):
`ψ_r(y) ≤ ((b - y) / (b - a)) ψ_r(a) + ((y - a) / (b - a)) ψ_r(b)` for `y ∈ [a, b]`. -/
theorem psiResolvent_le_endpoint_interp {a b lam θ r y : ℝ} (hab : a < b) (hlam : 0 ≤ lam)
    (hr : 0 < r) (hadm : ∀ x ∈ Set.Icc a b, 0 < r - lam * Real.exp (θ * x)) (hy : y ∈ Set.Icc a b) :
    psiResolvent lam θ r y ≤
      (b - y) / (b - a) * psiResolvent lam θ r a + (y - a) / (b - a) * psiResolvent lam θ r b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hba0 : b - a ≠ 0 := ne_of_gt hba
  have hwsum : (b - y) / (b - a) + (y - a) / (b - a) = 1 := by field_simp; ring
  have hy_eq : (b - y) / (b - a) * a + (y - a) / (b - a) * b = y := by field_simp; ring
  simpa only [smul_eq_mul, hy_eq] using (convexOn_psiResolvent hlam hr hadm).2
    (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
    (div_nonneg (sub_nonneg.mpr hy.2) hba.le) (div_nonneg (sub_nonneg.mpr hy.1) hba.le) hwsum

section OperatorResolvent

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma integral_norm_sq_eq (π : Measure 𝒳) (h : Lp ℂ 2 π) :
    ∫ x, ‖h x‖ ^ 2 ∂π = ‖h‖ ^ 2 := by
  have hae : (fun x ↦ inner ℂ (h x) (h x)) =ᵐ[π] fun x ↦ ((‖h x‖ ^ 2 : ℝ) : ℂ) :=
    Eventually.of_forall fun x ↦ by
      dsimp only
      rw [RCLike.inner_apply, mul_comm, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_injective (by
    rw [integral_complex_ofReal.symm, ← integral_congr_ae hae, ← L2.inner_def,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    push_cast; rfl)

/-- Quadratic form expansion of the symmetrized one-step operator `M_m^{1/2} Q_λ M_m^{1/2}`
(`\label{eq:ort-decomposition-mqm}`). -/
theorem re_inner_symmetrized_step_eq (π : Measure 𝒳) [IsProbabilityMeasure π]
    (m : 𝒳 → ℝ) (hm : Measurable m) (hm0 : ∀ x, 0 ≤ m x) (hmb : ∃ C : ℝ, ∀ x, m x ≤ C)
    (lam : ℝ) (h : Lp ℂ 2 π) :
    let u : 𝒳 → ℝ := fun x ↦ Real.sqrt (m x)
    have hu_meas : Measurable u := hm.sqrt
    have hu_bdd : ∃ C : ℝ, ∀ x, |u x| ≤ C := bounded_sqrt_of_bdd hmb
    let M_half := realMulOp π u (hf := hu_meas) (hb := hu_bdd)
    (inner ℂ h ((M_half * leonPerronOp π lam * M_half) h)).re =
      lam * ∫ x, m x * ‖h x‖ ^ 2 ∂π +
        (1 - lam) * ‖inner ℂ (constOne π) (M_half h)‖ ^ 2 := by
  intro u hu_meas hu_bdd M_half
  have h_adj : inner ℂ h ((M_half * leonPerronOp π lam * M_half) h) =
      inner ℂ (M_half h) (leonPerronOp π lam (M_half h)) := by
    change inner ℂ h (M_half (leonPerronOp π lam (M_half h))) = _
    rw [← ContinuousLinearMap.adjoint_inner_left, (isSelfAdjoint_realMulOp π u).adjoint_eq]
  rw [h_adj, leonPerronOp_eq_add, add_apply, smul_apply, smul_apply, one_apply_eq_self,
    inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  · congr 1
    have hint_sq : Integrable (fun x ↦ inner ℂ ((M_half h) x) ((M_half h) x)) π :=
      (Complex.ofRealCLM.integrable_comp (Lp.memLp (M_half h)).norm.integrable_sq).congr
        (Eventually.of_forall fun x ↦ by
          dsimp only
          rw [RCLike.inner_apply, mul_comm, ← Complex.normSq_eq_conj_mul_self,
            Complex.normSq_eq_norm_sq]; rfl)
    rw [L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re hint_sq]
    refine integral_congr_ae ?_
    filter_upwards [realMulOp_ae_eq π u h] with x hx
    rw [hx, RCLike.inner_apply, starRingEnd_apply, star_mul, Complex.star_def, Complex.conj_ofReal]
    have hprod : ((Real.sqrt (m x) : ℂ) * h x) * (starRingEnd ℂ (h x) * (Real.sqrt (m x) : ℂ)) =
        ((m x * ‖h x‖ ^ 2 : ℝ) : ℂ) := by
      calc ((Real.sqrt (m x) : ℂ) * h x) * (starRingEnd ℂ (h x) * (Real.sqrt (m x) : ℂ))
        _ = (((Real.sqrt (m x) * Real.sqrt (m x) : ℝ) : ℂ)) * (starRingEnd ℂ (h x) * h x) := by
            push_cast; ring
        _ = ((m x : ℂ)) * ((‖h x‖ ^ 2 : ℝ) : ℂ) := by
            rw [Real.mul_self_sqrt (hm0 x), ← Complex.normSq_eq_conj_mul_self,
              Complex.normSq_eq_norm_sq]
        _ = ((m x * ‖h x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hre := congrArg Complex.re hprod
    rw [Complex.ofReal_re] at hre
    exact hre
  · rw [constProj_apply, inner_smul_right, mul_comm (inner ℂ (constOne π) (M_half h)),
      ← inner_conj_symm (M_half h) (constOne π)]
    have hprod : starRingEnd ℂ (inner ℂ (constOne π) (M_half h)) *
        inner ℂ (constOne π) (M_half h) = ((‖inner ℂ (constOne π) (M_half h)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [hprod, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma re_inner_symmetrized_step_nonneg (π : Measure 𝒳) [IsProbabilityMeasure π]
    (m : 𝒳 → ℝ) (hm : Measurable m) (hm0 : ∀ x, 0 ≤ m x) (hmb : ∃ C : ℝ, ∀ x, m x ≤ C)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (h : Lp ℂ 2 π) :
    let u : 𝒳 → ℝ := fun x ↦ Real.sqrt (m x)
    have hu_meas : Measurable u := hm.sqrt
    have hu_bdd : ∃ C : ℝ, ∀ x, |u x| ≤ C := bounded_sqrt_of_bdd hmb
    let M_half := realMulOp π u (hf := hu_meas) (hb := hu_bdd)
    0 ≤ (inner ℂ h ((M_half * leonPerronOp π lam * M_half) h)).re := by
  intro u hu_meas hu_bdd M_half
  have hquad := re_inner_symmetrized_step_eq π m hm hm0 hmb lam h
  dsimp only at hquad
  rw [hquad]
  have h1 : 0 ≤ ∫ x, m x * ‖h x‖ ^ 2 ∂π :=
    integral_nonneg fun x ↦ mul_nonneg (hm0 x) (sq_nonneg _)
  have h2 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  positivity

private lemma opNorm_le_of_isSelfAdjoint_re_inner_le (π : Measure 𝒳)
    {B : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π} (hsa : IsSelfAdjoint B)
    {r : ℝ} (hr0 : 0 ≤ r) (hpos : ∀ h : Lp ℂ 2 π, 0 ≤ (inner ℂ h (B h)).re)
    (hle : ∀ h : Lp ℂ 2 π, (inner ℂ h (B h)).re ≤ r * ‖h‖ ^ 2) : ‖B‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound _ hr0 fun y ↦ ?_
  by_cases hy : y = 0; · simp [hy]
  have hy_norm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  by_cases hBy : B y = 0; · simp [hBy, mul_nonneg hr0 hy_norm.le]
  have hBy_norm : 0 < ‖B y‖ := norm_pos_iff.mpr hBy
  set u : Lp ℂ 2 π := ((‖y‖⁻¹ : ℝ) : ℂ) • y
  set v : Lp ℂ 2 π := ((‖B y‖⁻¹ : ℝ) : ℂ) • B y
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hy_norm.le),
      inv_mul_cancel₀ (ne_of_gt hy_norm)]
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hBy_norm.le),
      inv_mul_cancel₀ (ne_of_gt hBy_norm)]
  have hpol : 4 * (inner ℂ v (B u)).re ≤ 4 * r := by
    have hadj : inner ℂ u (B v) = starRingEnd ℂ (inner ℂ v (B u)) := by
      conv_lhs => rw [← hsa.adjoint_eq]
      rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
    have hsum_id : inner ℂ (v + u) (B (v + u)) - inner ℂ (v - u) (B (v - u)) =
        2 * (inner ℂ v (B u) + inner ℂ u (B v)) := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      ring
    have hre_id : (inner ℂ (v + u) (B (v + u))).re - (inner ℂ (v - u) (B (v - u))).re =
        4 * (inner ℂ v (B u)).re := by
      have h := congrArg Complex.re hsum_id
      rw [Complex.sub_re, Complex.mul_re, Complex.add_re, hadj, Complex.conj_re] at h
      simp only [map_add, map_sub]
      norm_num at h
      linarith
    have hnorm_sum : ‖v + u‖ ^ 2 ≤ 4 :=
      ((sq_le_sq' (by linarith [norm_nonneg (v + u)]) (norm_add_le v u)).trans_eq
        (by rw [hv_norm, hu_norm]; norm_num))
    calc 4 * (inner ℂ v (B u)).re
      _ = (inner ℂ (v + u) (B (v + u))).re - (inner ℂ (v - u) (B (v - u))).re := hre_id.symm
      _ ≤ (inner ℂ (v + u) (B (v + u))).re - 0 := sub_le_sub_left (hpos (v - u)) _
      _ ≤ r * ‖v + u‖ ^ 2 := (sub_zero _).trans_le (hle (v + u))
      _ ≤ r * 4 := mul_le_mul_of_nonneg_left hnorm_sum hr0
      _ = 4 * r := by ring
  have hBu : B u = ((‖y‖⁻¹ : ℝ) : ℂ) • B y := map_smul B ((‖y‖⁻¹ : ℝ) : ℂ) y
  have hvu : (inner ℂ v (B u)).re = ‖B y‖ * ‖y‖⁻¹ := by
    rw [hBu]
    change (inner ℂ (((‖B y‖⁻¹ : ℝ) : ℂ) • B y) (((‖y‖⁻¹ : ℝ) : ℂ) • B y)).re = _
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
    have hcast : ((‖B y‖⁻¹ : ℝ) : ℂ) * (((‖y‖⁻¹ : ℝ) : ℂ) * (RCLike.ofReal ‖B y‖) ^ 2) =
        ((‖B y‖⁻¹ * (‖y‖⁻¹ * ‖B y‖ ^ 2) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
    have hBy0 : ‖B y‖ ≠ 0 := ne_of_gt hBy_norm
    field_simp
  rw [hvu] at hpol
  exact (mul_inv_le_iff₀ hy_norm).mp (by linarith)

private lemma isSelfAdjoint_symmetrized_step (π : Measure 𝒳) [IsProbabilityMeasure π]
    (u : 𝒳 → ℝ) (hu_meas : Measurable u) (hu_bdd : ∃ C : ℝ, ∀ x, |u x| ≤ C) (lam : ℝ) :
    IsSelfAdjoint (realMulOp π u (hf := hu_meas) (hb := hu_bdd) *
      leonPerronOp π lam * realMulOp π u (hf := hu_meas) (hb := hu_bdd)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ← ContinuousLinearMap.star_eq_adjoint, star_mul,
    star_mul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    (isSelfAdjoint_realMulOp π u).adjoint_eq, (isSelfAdjoint_leonPerronOp π lam).adjoint_eq,
    mul_assoc]

/-- General weight resolvent criterion (`\label{eq:fan-to-prove}`): for any bounded measurable
non-negative weight `m : 𝒳 → ℝ` with `r - λ m ≥ δ > 0` `π`-a.e. and
`(1 - λ) ∫ x, m(x) / (r - λ m(x)) ∂π ≤ 1`, one has `M_m^{1/2} Q_λ M_m^{1/2} ⪯ r I` and
`‖M_m^{1/2} Q_λ M_m^{1/2}‖ ≤ r`. -/
theorem weight_resolvent_criterion (π : Measure 𝒳) [IsProbabilityMeasure π]
    (m : 𝒳 → ℝ) (hm : Measurable m) (hm0 : ∀ x, 0 ≤ m x) (hmb : ∃ C : ℝ, ∀ x, m x ≤ C)
    {lam r δ : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hr : 0 < r) (hδ : 0 < δ)
    (hadm : ∀ᵐ x ∂π, δ ≤ r - lam * m x) (hsec : (1 - lam) * ∫ x, m x / (r - lam * m x) ∂π ≤ 1) :
    let u : 𝒳 → ℝ := fun x ↦ Real.sqrt (m x)
    have hu_meas : Measurable u := hm.sqrt
    have hu_bdd : ∃ C : ℝ, ∀ x, |u x| ≤ C := bounded_sqrt_of_bdd hmb
    let M_half := realMulOp π u (hf := hu_meas) (hb := hu_bdd)
    (∀ h : Lp ℂ 2 π, (inner ℂ h ((M_half * leonPerronOp π lam * M_half) h)).re ≤ r * ‖h‖ ^ 2) ∧
      ‖M_half * leonPerronOp π lam * M_half‖ ≤ r := by
  intro u hu_meas hu_bdd M_half
  have ⟨C, hC⟩ := hmb
  let w : 𝒳 → ℝ := fun x ↦ r - lam * m x
  have hw_meas : Measurable w := measurable_const.sub (measurable_const.mul hm)
  have hw_le_r : ∀ x, w x ≤ r := fun x ↦ by dsimp [w]; linarith [mul_nonneg hlam0 (hm0 x)]
  let α_fun : 𝒳 → ℝ := fun x ↦ Real.sqrt (m x) / Real.sqrt (w x)
  have hα_mem : MemLp α_fun 2 π := MemLp.of_bound (hm.sqrt.div hw_meas.sqrt).aestronglyMeasurable
      (Real.sqrt (max C 0) / Real.sqrt δ) (by
        filter_upwards [hadm] with x hx
        dsimp [α_fun, w]
        rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        exact div_le_div₀ (Real.sqrt_nonneg _)
          (Real.sqrt_le_sqrt ((hC x).trans (le_max_left C 0)))
          (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt hx))
  let α : Lp ℝ 2 π := hα_mem.toLp α_fun
  have hα_norm_sq : ‖α‖ ^ 2 = ∫ x, m x / w x ∂π := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    refine integral_congr_ae ?_
    filter_upwards [hα_mem.coeFn_toLp, hadm] with x hx hwx
    rw [hx]
    dsimp [α_fun, w] at hwx ⊢
    rw [div_mul_div_comm, Real.mul_self_sqrt (hm0 x),
      Real.mul_self_sqrt (lt_of_lt_of_le hδ hwx).le]
  have hquad : ∀ h : Lp ℂ 2 π,
      (inner ℂ h ((M_half * leonPerronOp π lam * M_half) h)).re ≤ r * ‖h‖ ^ 2 := by
    intro h
    let β_fun : 𝒳 → ℝ := fun x ↦ Real.sqrt (w x) * ‖h x‖
    have hβ_mem : MemLp β_fun 2 π := ((Lp.memLp h).norm.const_mul (Real.sqrt r)).mono'
      (hw_meas.sqrt.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h).norm)
      (Eventually.of_forall fun x ↦ by
        dsimp [β_fun]
        rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hw_le_r x)) (norm_nonneg _))
    let β : Lp ℝ 2 π := hβ_mem.toLp β_fun
    have hβ_norm_sq : ‖β‖ ^ 2 = ∫ x, w x * ‖h x‖ ^ 2 ∂π := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp_rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
      refine integral_congr_ae ?_
      filter_upwards [hβ_mem.coeFn_toLp, hadm] with x hx hwx
      rw [hx]
      dsimp [β_fun, w] at hwx ⊢
      calc Real.sqrt (r - lam * m x) * ‖h x‖ * (Real.sqrt (r - lam * m x) * ‖h x‖)
        _ = (Real.sqrt (r - lam * m x) * Real.sqrt (r - lam * m x)) * ‖h x‖ ^ 2 := by ring
        _ = (r - lam * m x) * ‖h x‖ ^ 2 := by rw [Real.mul_self_sqrt (lt_of_lt_of_le hδ hwx).le]
    have hcs : ‖inner ℂ (constOne π) (M_half h)‖ ^ 2 ≤
        (∫ x, m x / w x ∂π) * (∫ x, w x * ‖h x‖ ^ 2 ∂π) := by
      have h_int_le : ‖inner ℂ (constOne π) (M_half h)‖ ≤ inner ℝ α β := by
        rw [inner_constOne_eq_integral, L2.inner_def]
        have heq_inner : ∫ x, inner ℝ (α x) (β x) ∂π = ∫ x, Real.sqrt (m x) * ‖h x‖ ∂π := by
          refine integral_congr_ae ?_
          filter_upwards [hα_mem.coeFn_toLp, hβ_mem.coeFn_toLp, hadm] with x hxα hxβ hwx
          rw [hxα, hxβ, RCLike.inner_apply, starRingEnd_apply, star_trivial]
          dsimp [α_fun, β_fun, w] at hwx ⊢
          have hsq_ne : Real.sqrt (r - lam * m x) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hδ hwx))
          field_simp
        rw [heq_inner]
        calc ‖∫ x, (M_half h) x ∂π‖ ≤ ∫ x, ‖(M_half h) x‖ ∂π := norm_integral_le_integral_norm _
          _ = ∫ x, Real.sqrt (m x) * ‖h x‖ ∂π := by
            refine integral_congr_ae ?_
            filter_upwards [realMulOp_ae_eq π u h] with x hx
            rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have habs : (inner ℝ α β) ^ 2 ≤ ‖α‖ ^ 2 * ‖β‖ ^ 2 := by
        have h1 := abs_le.mp (abs_real_inner_le_norm α β)
        nlinarith [norm_nonneg α, norm_nonneg β]
      calc ‖inner ℂ (constOne π) (M_half h)‖ ^ 2 ≤ (inner ℝ α β) ^ 2 := by gcongr
        _ ≤ ‖α‖ ^ 2 * ‖β‖ ^ 2 := habs
        _ = (∫ x, m x / w x ∂π) * (∫ x, w x * ‖h x‖ ^ 2 ∂π) := by rw [hα_norm_sq, hβ_norm_sq]
    have h_int_w : ∫ x, w x * ‖h x‖ ^ 2 ∂π = r * ‖h‖ ^ 2 - lam * ∫ x, m x * ‖h x‖ ^ 2 ∂π := by
      have hint_h : Integrable (fun x ↦ ‖h x‖ ^ 2) π := (Lp.memLp h).norm.integrable_sq
      have hint_m : Integrable (fun x ↦ m x * ‖h x‖ ^ 2) π :=
        (hint_h.const_mul (max C 0)).mono' (hm.aestronglyMeasurable.mul hint_h.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hm0 x) (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left C 0)) (sq_nonneg _))
      rw [show (fun x ↦ w x * ‖h x‖ ^ 2) = fun x ↦ r * ‖h x‖ ^ 2 - lam * (m x * ‖h x‖ ^ 2) by
            ext x; dsimp [w]; ring,
        integral_sub (hint_h.const_mul r) (hint_m.const_mul lam), integral_const_mul,
        integral_const_mul, integral_norm_sq_eq]
    have h_int_w_nonneg : 0 ≤ ∫ x, w x * ‖h x‖ ^ 2 ∂π := integral_nonneg_of_ae
      (hadm.mono fun x hwx ↦ mul_nonneg (le_trans hδ.le hwx) (sq_nonneg _))
    have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1.le
    have hquad_eq := re_inner_symmetrized_step_eq π m hm hm0 hmb lam h
    dsimp only at hquad_eq
    rw [hquad_eq]
    calc lam * ∫ x, m x * ‖h x‖ ^ 2 ∂π + (1 - lam) * ‖inner ℂ (constOne π) (M_half h)‖ ^ 2
      _ ≤ lam * ∫ x, m x * ‖h x‖ ^ 2 ∂π +
            (1 - lam) * ((∫ x, m x / w x ∂π) * (∫ x, w x * ‖h x‖ ^ 2 ∂π)) := by gcongr
      _ = lam * ∫ x, m x * ‖h x‖ ^ 2 ∂π +
            ((1 - lam) * ∫ x, m x / w x ∂π) * (∫ x, w x * ‖h x‖ ^ 2 ∂π) := by ring
      _ ≤ lam * ∫ x, m x * ‖h x‖ ^ 2 ∂π + 1 * (∫ x, w x * ‖h x‖ ^ 2 ∂π) := by gcongr
      _ = r * ‖h‖ ^ 2 := by rw [one_mul, h_int_w]; ring
  exact ⟨hquad, opNorm_le_of_isSelfAdjoint_re_inner_le π
    (isSelfAdjoint_symmetrized_step π _ hm.sqrt (bounded_sqrt_of_bdd hmb) lam) hr.le
    (re_inner_symmetrized_step_nonneg π m hm hm0 hmb hlam0 hlam1.le) hquad⟩

/-- Resolvent criterion (`\label{eq:fan-to-prove}`): if `(1 - λ) π(ψ_r ∘ f) ≤ 1` with
`r - λ e^{θ x} > 0` on `[a, b]`, then `M_{e^{θ f}}^{1/2} Q_λ M_{e^{θ f}}^{1/2} ⪯ r I`
and `‖M_{e^{θ f}}^{1/2} Q_λ M_{e^{θ f}}^{1/2}‖ ≤ r`. -/
theorem resolvent_criterion (π : Measure 𝒳) [IsProbabilityMeasure π]
    {a b : ℝ} (hab : a ≤ b) {f : 𝒳 → ℝ} (hf : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc a b)
    {lam r : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hr : 0 < r) (θ : ℝ)
    (hadm : ∀ x ∈ Set.Icc a b, 0 < r - lam * Real.exp (θ * x))
    (hsec : (1 - lam) * ∫ x, psiResolvent lam θ r (f x) ∂π ≤ 1) :
    let u : 𝒳 → ℝ := fun x ↦ Real.exp (θ * f x / 2)
    have hu_meas : Measurable u := Real.measurable_exp.comp ((measurable_const.mul hf).div_const 2)
    have hu_bdd : ∃ C : ℝ, ∀ x, |u x| ≤ C := bounded_exp_mul_half_of_Icc hf_mem θ
    let M_half := realMulOp π u (hf := hu_meas) (hb := hu_bdd)
    (∀ h : Lp ℂ 2 π, (inner ℂ h ((M_half * leonPerronOp π lam * M_half) h)).re ≤ r * ‖h‖ ^ 2) ∧
      ‖M_half * leonPerronOp π lam * M_half‖ ≤ r := by
  intro u hu_meas hu_bdd M_half
  have hcont : ContinuousOn (fun y : ℝ ↦ r - lam * Real.exp (θ * y)) (Set.Icc a b) := by fun_prop
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hcont
  have h_u_eq : u = fun x ↦ Real.sqrt (Real.exp (θ * f x)) := by
    ext x
    dsimp [u]
    rw [← Real.exp_half, mul_div_assoc]
  have hres := weight_resolvent_criterion π (fun x ↦ Real.exp (θ * f x))
    (Real.measurable_exp.comp (measurable_const.mul hf)) (fun x ↦ Real.exp_nonneg _)
    ⟨Real.exp (|θ| * max |a| |b|), fun x ↦ by
      rw [Real.exp_le_exp]
      exact (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (abs_le_max_abs_abs (hf_mem x).1 (hf_mem x).2) (abs_nonneg θ)))⟩
    hlam0 hlam1 hr (hadm y₀ hy₀_mem) (Eventually.of_forall fun x ↦ hy₀_min (hf_mem x)) hsec
  simpa only [M_half, h_u_eq] using hres

private lemma bernoulli_hoeffding_two_point {a b p : ℝ} (hab : a ≤ b)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (θ : ℝ) :
    (1 - p) * Real.exp (θ * a) + p * Real.exp (θ * b) ≤
      Real.exp (θ * ((1 - p) * a + p * b) + θ ^ 2 * (b - a) ^ 2 / 8) := by
  let ν : Measure Bool :=
    ENNReal.ofReal (1 - p) • Measure.dirac false + ENNReal.ofReal p • Measure.dirac true
  have : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac false) := ⟨by simp⟩
  have : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac true) := ⟨by simp⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    dsimp [ν]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]⟩
  set m : ℝ := (1 - p) * a + p * b
  let Y : Bool → ℝ := fun z ↦ (if z then b else a) - m
  have hY_int : ∫ z, Y z ∂ν = 0 := by
    dsimp [ν, Y]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
    simp only [integral_smul_measure, integral_dirac, Bool.false_eq_true, ↓reduceIte,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0, smul_eq_mul]
    dsimp [m]
    ring
  have hY_mem : ∀ z : Bool, Y z ∈ Set.Icc (a - m) (b - m) := fun z ↦ by
    cases z <;> dsimp [Y, m] <;> constructor <;> nlinarith
  have hmgf := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (Measurable.aemeasurable (by fun_prop)) (Eventually.of_forall hY_mem) hY_int).mgf_le θ
  have hmgf_val : mgf Y ν θ =
      Real.exp (-θ * m) * ((1 - p) * Real.exp (θ * a) + p * Real.exp (θ * b)) := by
    dsimp [mgf, ν, Y]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
    simp only [integral_smul_measure, integral_dirac, Bool.false_eq_true, ↓reduceIte,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0, smul_eq_mul]
    rw [show Real.exp (θ * (a - m)) = Real.exp (-θ * m) * Real.exp (θ * a) by
          rw [← Real.exp_add]; congr 1; ring,
        show Real.exp (θ * (b - m)) = Real.exp (-θ * m) * Real.exp (θ * b) by
          rw [← Real.exp_add]; congr 1; ring]
    ring
  have hnn_eq : (((‖(b - m) - (a - m)‖₊ / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) * θ ^ 2 / 2 =
      θ ^ 2 * (b - a) ^ 2 / 8 := by
    have hsub : (b - m) - (a - m) = b - a := by ring
    push_cast
    rw [hsub, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
    ring
  rw [hmgf_val, hnn_eq] at hmgf
  have hz : θ * m + -θ * m = 0 := by ring
  calc (1 - p) * Real.exp (θ * a) + p * Real.exp (θ * b)
    _ = Real.exp (θ * m) *
          (Real.exp (-θ * m) * ((1 - p) * Real.exp (θ * a) + p * Real.exp (θ * b))) := by
        rw [← mul_assoc, ← Real.exp_add, hz, Real.exp_zero, one_mul]
    _ ≤ Real.exp (θ * m) * Real.exp (θ ^ 2 * (b - a) ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)
    _ = Real.exp (θ * m + θ ^ 2 * (b - a) ^ 2 / 8) := (Real.exp_add _ _).symm

/-- Rank-one resolvent bound (`\label{lem:rank1-resolvent}`): for `a < b`, measurable
`f : 𝒳 → [a, b]`, `lam ∈ [0, 1)`, and `θ : ℝ`,
`‖M_{e^{θ f}}^{1/2} Q_λ M_{e^{θ f}}^{1/2}‖ ≤ scalarResolventTarget π a b f lam θ`. -/
theorem rankOne_resolvent_bound (π : Measure 𝒳) [IsProbabilityMeasure π]
    {a b : ℝ} (hab : a < b) {f : 𝒳 → ℝ} (hf : Measurable f)
    (hf_mem : ∀ x, f x ∈ Set.Icc a b) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (θ : ℝ) :
    let u : 𝒳 → ℝ := fun x ↦ Real.exp (θ * f x / 2)
    have hu_meas : Measurable u := Real.measurable_exp.comp ((measurable_const.mul hf).div_const 2)
    have hu_bdd : ∃ C : ℝ, ∀ x, |u x| ≤ C := bounded_exp_mul_half_of_Icc hf_mem θ
    ‖realMulOp π u (hf := hu_meas) (hb := hu_bdd) * leonPerronOp π lam *
        realMulOp π u (hf := hu_meas) (hb := hu_bdd)‖ ≤
      scalarResolventTarget π a b f lam θ := by
  intro u hu_meas hu_bdd
  set r : ℝ := scalarResolventTarget π a b f lam θ
  have hr : 0 < r := scalarResolventTarget_pos ..
  have hadm : ∀ x ∈ Set.Icc a b, 0 < r - lam * Real.exp (θ * x) :=
    fun x hx ↦ scalar_resolvent_denominator_pos π hab hf hf_mem hlam0 hlam1 θ hx
  refine (resolvent_criterion π hab.le hf hf_mem hlam0 hlam1 hr θ hadm ?_).2
  have hba : 0 < b - a := sub_pos.mpr hab
  have hba0 : b - a ≠ 0 := ne_of_gt hba
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1plam : 0 < 1 + lam := by linarith
  have h1plam_ne : lam ≠ -1 := by linarith
  have hint_f : Integrable f π :=
    Integrable.of_mem_Icc a b hf.aemeasurable (Eventually.of_forall hf_mem)
  set μ : ℝ := ((∫ x, f x ∂π) - a) / (b - a)
  have hmean := integral_mem_Icc_of_mem_Icc π hf hf_mem
  have hμ0 : 0 ≤ μ := div_nonneg (sub_nonneg.mpr hmean.1) hba.le
  have hμ1 : μ ≤ 1 := (div_le_one hba).mpr (by linarith [hmean.2])
  set ψa := psiResolvent lam θ r a
  set ψb := psiResolvent lam θ r b
  have hint_ψ : ∫ x, psiResolvent lam θ r (f x) ∂π ≤ (1 - μ) * ψa + μ * ψb := by
    have hpt : ∀ x, psiResolvent lam θ r (f x) ≤
        (b - f x) / (b - a) * ψa + (f x - a) / (b - a) * ψb :=
      fun x ↦ psiResolvent_le_endpoint_interp hab hlam0 hr hadm (hf_mem x)
    have hint_w1 : Integrable (fun x ↦ (b - f x) / (b - a) * ψa) π := by
      simpa [Pi.sub_apply] using
        (((integrable_const (μ := π) b).sub hint_f).div_const _).mul_const _
    have hint_w2 : Integrable (fun x ↦ (f x - a) / (b - a) * ψb) π := by
      simpa [Pi.sub_apply] using
        ((hint_f.sub (integrable_const (μ := π) a)).div_const _).mul_const _
    have hpsi_meas : Measurable (psiResolvent lam θ r) :=
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).div (measurable_const.sub
        (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))))
    have hpsi_le : ∀ x, psiResolvent lam θ r (f x) ≤ max ψa ψb := fun x ↦ by
      have hw1 : 0 ≤ (b - f x) / (b - a) := div_nonneg (sub_nonneg.mpr (hf_mem x).2) hba.le
      have hw2 : 0 ≤ (f x - a) / (b - a) := div_nonneg (sub_nonneg.mpr (hf_mem x).1) hba.le
      have hwsum : (b - f x) / (b - a) + (f x - a) / (b - a) = 1 := by field_simp; ring
      exact (hpt x).trans ((add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hw1)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hw2)).trans_eq
        (by rw [← add_mul, hwsum, one_mul]))
    calc ∫ x, psiResolvent lam θ r (f x) ∂π
      _ ≤ ∫ x, ((b - f x) / (b - a) * ψa + (f x - a) / (b - a) * ψb) ∂π :=
          integral_mono (Integrable.of_mem_Icc 0 (max ψa ψb) (hpsi_meas.comp hf).aemeasurable
            (Eventually.of_forall fun x ↦ ⟨psiResolvent_nonneg (hadm _ (hf_mem x)), hpsi_le x⟩))
            (hint_w1.add hint_w2) hpt
      _ = (1 - μ) * ψa + μ * ψb := by
          have hs1 : ∫ x, (b - f x) ∂π = b - ∫ x, f x ∂π := by
            simpa [Pi.sub_apply, integral_const, probReal_univ] using
              integral_sub (integrable_const (μ := π) b) hint_f
          have hs2 : ∫ x, (f x - a) ∂π = (∫ x, f x ∂π) - a := by
            simpa [Pi.sub_apply, integral_const, probReal_univ] using
              integral_sub hint_f (integrable_const (μ := π) a)
          rw [integral_add hint_w1 hint_w2, integral_mul_const, integral_mul_const,
            integral_div, integral_div, hs1, hs2]
          dsimp [μ]
          field_simp
          ring
  set A : ℝ := Real.exp (θ * a)
  set B : ℝ := Real.exp (θ * b)
  set p : ℝ := effectiveBernoulliParam lam μ
  have hp_mem : p ∈ Set.Icc 0 1 := effectiveBernoulliParam_mem_Icc hlam0 hlam1 hμ0 hμ1
  have hrA : 0 < r - lam * A := hadm a (Set.left_mem_Icc.mpr hab.le)
  have hrB : 0 < r - lam * B := hadm b (Set.right_mem_Icc.mpr hab.le)
  have hamgm : (1 - p) * A + p * B ≤ (r + lam * A * B / r) / (1 + lam) := by
    have hAB_pos : 0 < A * B / r := div_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hr
    have h1p0 : 1 + lam ≠ 0 := ne_of_gt h1plam
    have hrpow : r ^ (1 / (1 + lam)) * (A * B / r) ^ (lam / (1 + lam)) =
        Real.exp (θ * ((1 - p) * a + p * b) + θ ^ 2 * (b - a) ^ 2 / 8) := by
      rw [Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hAB_pos, ← Real.exp_add]
      congr 1
      have hlog_AB : Real.log (A * B / r) = θ * (a + b) - Real.log r := by
        dsimp [A, B]
        rw [Real.log_div (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _))
          (ne_of_gt hr), Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _),
          Real.log_exp, Real.log_exp]
        ring
      have hlog_r : Real.log r =
          θ * ((1 - μ) * a + μ * b) + (1 + lam) / (1 - lam) * (θ ^ 2 * (b - a) ^ 2 / 8) := by
        dsimp [r]; rw [scalarResolventTarget_def, Real.log_exp]; congr 1
        dsimp [μ]; field_simp; ring
      rw [hlog_AB, hlog_r]; dsimp [p]; rw [effectiveBernoulliParam_mean_eq h1plam_ne]
      have h1m0 : 1 - lam ≠ 0 := ne_of_gt h1lam; field_simp; ring
    calc (1 - p) * A + p * B ≤ Real.exp (θ * ((1 - p) * a + p * b) + θ ^ 2 * (b - a) ^ 2 / 8) :=
        bernoulli_hoeffding_two_point hab.le hp_mem.1 hp_mem.2 θ
      _ = r ^ (1 / (1 + lam)) * (A * B / r) ^ (lam / (1 + lam)) := hrpow.symm
      _ ≤ 1 / (1 + lam) * r + lam / (1 + lam) * (A * B / r) :=
        Real.geom_mean_le_arith_mean2_weighted (div_nonneg zero_le_one h1plam.le)
          (div_nonneg hlam0 h1plam.le) hr.le hAB_pos.le (by field_simp)
      _ = (r + lam * A * B / r) / (1 + lam) := by field_simp
  have hstep2 : r * ((1 + lam) * ((1 - p) * A + p * B)) ≤ r * (r + lam * A * B / r) :=
    mul_le_mul_of_nonneg_left ((le_div_iff₀' h1plam).mp hamgm) hr.le
  rw [one_add_mul_effectiveBernoulliParam_comb h1plam_ne] at hstep2
  have hstep3 : (1 - lam) * ((1 - μ) * A * (r - lam * B) + μ * B * (r - lam * A)) ≤
      (r - lam * A) * (r - lam * B) := by
    have hr0 : r ≠ 0 := ne_of_gt hr
    rw [show r * (r + lam * A * B / r) = r ^ 2 + lam * A * B by field_simp] at hstep2; nlinarith
  have hquad_r : (1 - lam) * ((1 - μ) * ψa + μ * ψb) ≤ 1 := by
    dsimp [ψa, ψb]; rw [psiResolvent_def, psiResolvent_def]
    have hrA0 : r - lam * A ≠ 0 := ne_of_gt hrA; have hrB0 : r - lam * B ≠ 0 := ne_of_gt hrB
    have hdiv : (1 - lam) * ((1 - μ) * (A / (r - lam * A)) + μ * (B / (r - lam * B))) =
        ((1 - lam) * ((1 - μ) * A * (r - lam * B) + μ * B * (r - lam * A))) /
          ((r - lam * A) * (r - lam * B)) := by field_simp
    rw [hdiv, div_le_one (mul_pos hrA hrB)]; exact hstep3
  exact (mul_le_mul_of_nonneg_left hint_ψ h1lam.le).trans hquad_r

end OperatorResolvent

end RankOneResolvent

end

end Papers.arxiv_2609_23098
