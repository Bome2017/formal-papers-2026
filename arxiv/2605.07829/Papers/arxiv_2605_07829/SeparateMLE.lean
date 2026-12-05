module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato de Paula, Helena Mouriño, Tiago Dias
   Domingues, "Parametric ROC Analysis and Optimal Cutoff Selection under Scale Mixtures of
   Skew-Normal Distributions: A Decision-Theoretic Framework with Asymptotic Inference",
   arXiv:2605.07829 (v1), https://arxiv.org/abs/2605.07829v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2605_07829.CramerMLE
public import Papers.arxiv_2605_07829.Defs
public import Papers.arxiv_2605_07829.LocalRegularity
public import Papers.arxiv_2605_07829.RocAndCutoff
public import Papers.arxiv_2605_07829.YoudenAndAsymptotics

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Asymptotic Distribution under Separate Parametric Maximum Likelihood Fits

Proves Proposition 5.14 of de Paula, Mouriño, and Domingues
(`arXiv:2605.07829v1`) under standard Lean axioms, combining independent two-group Cramér MLE
asymptotic normality (`CramerMLE`), Theorem 5.5 local cutoff regularity and block variance
decomposition (`LocalRegularity`), Proposition 5.7 MLR cutoff uniqueness (`RocAndCutoff`), and
Theorem 5.12 delta-method cutoff asymptotics (`YoudenAndAsymptotics`).

## Main declarations

* `contDiffOn_jointEstimatingFunction`, `isOpen_joinParams_prod`: smoothness and open-domain
  helpers for two-group separate parametric models.
* `separate_mle_joint_and_cutoff_asymptotics`: Proposition 5.14 for independent group-wise
  estimators on varying product probability spaces `(P₀ m).prod (P₁ m)` with total sample size
  `n m = n₀ m + n₁ m → ∞` and limiting proportions `η₀, η₁ ∈ (0, 1)`.
* `separate_mle_local_root_cutoff_asymptotics_nat`: direct `Theorem 5.12` local-root corollary
  indexed by total sample size `n = n₀ n + n₁ n`.
* `separate_mle_pi_joint_and_cutoff_asymptotics`: end-to-end `Measure.pi` Proposition 5.14 from
  group-wise `IsRegularParametricModel` and empirical log-likelihood maximizers.

## Source correspondence

Anchored to `main.tex` (`arXiv:2605.07829v1`):
* `\label{prop:separate-mle}`, `\label{eq:v-sep-expanded}`:
  `separate_mle_joint_and_cutoff_asymptotics`, `separate_mle_local_root_cutoff_asymptotics_nat`,
  `separate_mle_pi_joint_and_cutoff_asymptotics`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_07829

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### 1. Smoothness and Open-Domain Helpers for Joint Estimating Functions -/

section Helpers

variable {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]

private def joinLeftCLM : EuclideanSpace ℝ ι₀ →L[ℝ] EuclideanSpace ℝ (ι₀ ⊕ ι₁) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ₀ ↦ joinParams θ₀ 0
      map_add' := fun a₀ b₀ ↦ by ext k; cases k <;> simp
      map_smul' := fun r θ₀ ↦ by ext k; cases k <;> simp }

private def joinRightCLM : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ (ι₀ ⊕ ι₁) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ₁ ↦ joinParams 0 θ₁
      map_add' := fun a₁ b₁ ↦ by ext k; cases k <;> simp
      map_smul' := fun r θ₁ ↦ by ext k; cases k <;> simp }

private lemma joinParams_eq_add_left (θ₀ : EuclideanSpace ℝ ι₀) (θ₁ : EuclideanSpace ℝ ι₁) :
    joinParams θ₀ θ₁ = joinLeftCLM θ₀ + joinParams 0 θ₁ := by
  ext k; cases k <;> simp [joinLeftCLM]

private lemma joinParams_eq_add_right (θ₀ : EuclideanSpace ℝ ι₀) (θ₁ : EuclideanSpace ℝ ι₁) :
    joinParams θ₀ θ₁ = joinParams θ₀ 0 + joinRightCLM θ₁ := by
  ext k; cases k <;> simp [joinRightCLM]

private lemma differentiableAt_groups_of_jointEstimatingFunction
    {lam₀ lam₁ π₀ π₁ cStar₀ : ℝ} (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁)
    {f₀ : ℝ → EuclideanSpace ℝ ι₀ → ℝ} {f₁ : ℝ → EuclideanSpace ℝ ι₁ → ℝ}
    {θStar₀ : EuclideanSpace ℝ ι₀} {θStar₁ : EuclideanSpace ℝ ι₁}
    {V : Set (ℝ × EuclideanSpace ℝ (ι₀ ⊕ ι₁))} (hV : IsOpen V)
    (hmemV : (cStar₀, joinParams θStar₀ θStar₁) ∈ V)
    (hφ_smooth : ContDiffOn ℝ 1
      (Function.uncurry (jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁)) V)
    (hf₀_c : DifferentiableAt ℝ (fun x ↦ f₀ x θStar₀) cStar₀) :
    DifferentiableAt ℝ (fun x ↦ f₁ x θStar₁) cStar₀ ∧
      DifferentiableAt ℝ (f₀ cStar₀) θStar₀ ∧
      DifferentiableAt ℝ (f₁ cStar₀) θStar₁ := by
  have hφ_diff : DifferentiableAt ℝ
      (Function.uncurry (jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁))
      (cStar₀, joinParams θStar₀ θStar₁) :=
    (hφ_smooth.contDiffAt (hV.mem_nhds hmemV)).differentiableAt one_ne_zero
  have hc_φ : DifferentiableAt ℝ
      (fun x ↦ jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ x
        (joinParams θStar₀ θStar₁)) cStar₀ := by
    have hinj : DifferentiableAt ℝ (fun x : ℝ ↦ (x, joinParams θStar₀ θStar₁)) cStar₀ :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact hφ_diff.comp cStar₀ hinj
  have hf₁_c : DifferentiableAt ℝ (fun x ↦ f₁ x θStar₁) cStar₀ := by
    have hfun : (fun x ↦ f₁ x θStar₁) = fun x ↦ (lam₁ * π₁)⁻¹ *
        (jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ x (joinParams θStar₀ θStar₁) +
          lam₀ * π₀ * f₀ x θStar₀) := by
      ext x; simp only [jointEstimatingFunction_apply, projGroup0_joinParams,
        projGroup1_joinParams]
      have hne : lam₁ * π₁ ≠ 0 := (mul_pos hlam₁ hπ₁).ne'
      field_simp; ring
    rw [hfun]; exact (hc_φ.add (hf₀_c.const_mul _)).const_mul _
  have hθ₀_φ : DifferentiableAt ℝ
      (fun t₀ ↦ jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ cStar₀
        (joinParams t₀ θStar₁)) θStar₀ := by
    have hinj : DifferentiableAt ℝ
        (fun t₀ : EuclideanSpace ℝ ι₀ ↦ (cStar₀, joinParams t₀ θStar₁)) θStar₀ := by
      rw [show (fun t₀ : EuclideanSpace ℝ ι₀ ↦ (cStar₀, joinParams t₀ θStar₁)) =
          fun t₀ ↦ (cStar₀, joinLeftCLM t₀ + joinParams 0 θStar₁) from
        funext fun t₀ ↦ congrArg (cStar₀, ·) (joinParams_eq_add_left t₀ θStar₁)]
      exact (differentiableAt_const _).prodMk
        (joinLeftCLM.differentiableAt.add (differentiableAt_const _))
    change DifferentiableAt ℝ
      ((Function.uncurry (jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁)) ∘
        fun t₀ ↦ (cStar₀, joinParams t₀ θStar₁)) θStar₀
    exact hφ_diff.comp θStar₀ hinj
  have hf₀_θ : DifferentiableAt ℝ (f₀ cStar₀) θStar₀ := by
    have hfun : f₀ cStar₀ = fun t₀ ↦ (lam₀ * π₀)⁻¹ * (lam₁ * π₁ * f₁ cStar₀ θStar₁ -
        jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ cStar₀ (joinParams t₀ θStar₁)) := by
      ext t₀; simp only [jointEstimatingFunction_apply, projGroup0_joinParams,
        projGroup1_joinParams]
      have hne : lam₀ * π₀ ≠ 0 := (mul_pos hlam₀ hπ₀).ne'
      field_simp; ring
    rw [hfun]; exact ((differentiableAt_const _).sub hθ₀_φ).const_mul _
  have hθ₁_φ : DifferentiableAt ℝ
      (fun t₁ ↦ jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ cStar₀
        (joinParams θStar₀ t₁)) θStar₁ := by
    have hinj : DifferentiableAt ℝ
        (fun t₁ : EuclideanSpace ℝ ι₁ ↦ (cStar₀, joinParams θStar₀ t₁)) θStar₁ := by
      rw [show (fun t₁ : EuclideanSpace ℝ ι₁ ↦ (cStar₀, joinParams θStar₀ t₁)) =
          fun t₁ ↦ (cStar₀, joinParams θStar₀ 0 + joinRightCLM t₁) from
        funext fun t₁ ↦ congrArg (cStar₀, ·) (joinParams_eq_add_right θStar₀ t₁)]
      exact (differentiableAt_const _).prodMk
        ((differentiableAt_const _).add joinRightCLM.differentiableAt)
    change DifferentiableAt ℝ
      ((Function.uncurry (jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁)) ∘
        fun t₁ ↦ (cStar₀, joinParams θStar₀ t₁)) θStar₁
    exact hφ_diff.comp θStar₁ hinj
  have hf₁_θ : DifferentiableAt ℝ (f₁ cStar₀) θStar₁ := by
    have hfun : f₁ cStar₀ = fun t₁ ↦ (lam₁ * π₁)⁻¹ *
        (jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ cStar₀ (joinParams θStar₀ t₁) +
          lam₀ * π₀ * f₀ cStar₀ θStar₀) := by
      ext t₁; simp only [jointEstimatingFunction_apply, projGroup0_joinParams,
        projGroup1_joinParams]
      have hne : lam₁ * π₁ ≠ 0 := (mul_pos hlam₁ hπ₁).ne'
      field_simp; ring
    rw [hfun]; exact (hθ₁_φ.add (differentiableAt_const _)).const_mul _
  exact ⟨hf₁_c, hf₀_θ, hf₁_θ⟩

/-- Product open neighborhood in `EuclideanSpace ℝ (ι₀ ⊕ ι₁)` pulling back two open group
parameter sets `Θ₀` and `Θ₁`. -/
theorem isOpen_joinParams_prod {Θ₀ : Set (EuclideanSpace ℝ ι₀)}
    {Θ₁ : Set (EuclideanSpace ℝ ι₁)} (hΘ₀ : IsOpen Θ₀) (hΘ₁ : IsOpen Θ₁) :
    IsOpen {θ : EuclideanSpace ℝ (ι₀ ⊕ ι₁) | projGroup0 θ ∈ Θ₀ ∧ projGroup1 θ ∈ Θ₁} :=
  (hΘ₀.preimage projGroup0.continuous).inter (hΘ₁.preimage projGroup1.continuous)

/-- Two-group $C^1$ smoothness lifts to `jointEstimatingFunction` on the pulled-back open domain
`{p | (p.1, projGroup0 p.2) ∈ V₀ ∧ (p.1, projGroup1 p.2) ∈ V₁}`. -/
theorem contDiffOn_jointEstimatingFunction (lam₀ lam₁ π₀ π₁ : ℝ)
    {f₀ : ℝ → EuclideanSpace ℝ ι₀ → ℝ} {f₁ : ℝ → EuclideanSpace ℝ ι₁ → ℝ}
    {V₀ : Set (ℝ × EuclideanSpace ℝ ι₀)} {V₁ : Set (ℝ × EuclideanSpace ℝ ι₁)}
    (hf₀ : ContDiffOn ℝ 1 (Function.uncurry f₀) V₀)
    (hf₁ : ContDiffOn ℝ 1 (Function.uncurry f₁) V₁) :
    ContDiffOn ℝ 1 (Function.uncurry (jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁))
      {p : ℝ × EuclideanSpace ℝ (ι₀ ⊕ ι₁) |
        (p.1, projGroup0 p.2) ∈ V₀ ∧ (p.1, projGroup1 p.2) ∈ V₁} := by
  have heq : Function.uncurry (jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁) =
      fun p : ℝ × EuclideanSpace ℝ (ι₀ ⊕ ι₁) ↦
        lam₁ * π₁ * Function.uncurry f₁ (p.1, projGroup1 p.2) -
          lam₀ * π₀ * Function.uncurry f₀ (p.1, projGroup0 p.2) := by
    ext ⟨c, θ⟩; exact jointEstimatingFunction_apply lam₀ lam₁ π₀ π₁ f₀ f₁ c θ
  rw [heq]
  have hp₀ : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (ι₀ ⊕ ι₁) ↦ (p.1, projGroup0 p.2)) :=
    contDiff_fst.prodMk ((projGroup0 (ι₀ := ι₀) (ι₁ := ι₁)).contDiff.comp contDiff_snd)
  have hp₁ : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (ι₀ ⊕ ι₁) ↦ (p.1, projGroup1 p.2)) :=
    contDiff_fst.prodMk ((projGroup1 (ι₀ := ι₀) (ι₁ := ι₁)).contDiff.comp contDiff_snd)
  let S : Set (ℝ × EuclideanSpace ℝ (ι₀ ⊕ ι₁)) :=
    {p | (p.1, projGroup0 p.2) ∈ V₀ ∧ (p.1, projGroup1 p.2) ∈ V₁}
  have hm₀ : MapsTo (fun p : ℝ × EuclideanSpace ℝ (ι₀ ⊕ ι₁) ↦ (p.1, projGroup0 p.2)) S V₀ :=
    fun _ hp ↦ hp.1
  have hm₁ : MapsTo (fun p : ℝ × EuclideanSpace ℝ (ι₀ ⊕ ι₁) ↦ (p.1, projGroup1 p.2)) S V₁ :=
    fun _ hp ↦ hp.2
  exact (contDiffOn_const.mul (hf₁.comp hp₁.contDiffOn hm₁)).sub
    (contDiffOn_const.mul (hf₀.comp hp₀.contDiffOn hm₀))

end Helpers

/-! ### 2. Proposition 5.14: Separate-Group MLE and Plug-in Cutoff Asymptotics -/

section SeparateMLEProp514

variable {ι₀ ι₁ : Type*} [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁]

private lemma isLittleOP_cutoff_taylor_remainder_rate {ι : Type*} [Fintype ι]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {r : ℕ → ℝ} (hr_top : Tendsto r atTop atTop)
    {θHat : (m : ℕ) → Ω m → EuclideanSpace ℝ ι} {θStar gradCStar : EuclideanSpace ℝ ι}
    {Z : Ω' → EuclideanSpace ℝ ι} {cBranch : EuclideanSpace ℝ ι → ℝ} {cStar₀ : ℝ}
    (hc_self : cBranch θStar = cStar₀) (hc_fderiv : HasFDerivAt cBranch (innerSL ℝ gradCStar) θStar)
    (hθHat : TendstoInDistribution (fun m ω ↦ r m • (θHat m ω - θStar)) atTop Z P P') :
    IsLittleOP P (fun m ω ↦ cBranch (θHat m ω) - cStar₀ - ⟪gradCStar, θHat m ω - θStar⟫)
      (fun m ↦ (r m)⁻¹) := by
  let ell : EuclideanSpace ℝ ι → ℝ := fun θ ↦ cBranch θ - cStar₀ - ⟪gradCStar, θ - θStar⟫
  have hr_pos : ∀ᶠ m : ℕ in atTop, 0 < r m := hr_top.eventually_gt_atTop 0
  have hbig : IsBigOP P (fun m ω ↦ ‖θHat m ω - θStar‖) (fun m ↦ (r m)⁻¹) :=
    isBigOP_norm_iff.mpr (isBigOP_of_tendstoInDistribution_smul hr_pos hθHat)
  have hnorm_rem : IsLittleOP P (fun m ω ↦ ell (θHat m ω) / ‖θHat m ω - θStar‖) (fun _ ↦ 1) := by
    rw [isLittleOP_iff]; intro η hη
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.eventually_nhds_iff.mp (hc_fderiv.isLittleO.bound (half_pos hη))
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono fun ω hω ↦ ?_)
      (tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr_top hθHat hδ_pos)
    simp only [mem_ofPred_eq, div_one, Real.norm_eq_abs] at hω ⊢; by_contra! hlt
    by_cases hzero : ‖θHat m ω - θStar‖ = 0
    · rw [hzero, div_zero, abs_zero] at hω; exact not_lt_of_ge hω hη
    · have hpos : 0 < ‖θHat m ω - θStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
      have hbnd := hδ (by rwa [dist_eq_norm] : dist (θHat m ω) θStar < δ)
      simp only [hc_self, innerSL_apply_apply, Real.norm_eq_abs] at hbnd
      have hdiv_le : |ell (θHat m ω) / ‖θHat m ω - θStar‖| ≤ η / 2 := by
        rwa [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      linarith [half_lt_self hη]
  have hprod := hbig.mul_isLittleOP_one hnorm_rem
  refine isLittleOP_iff.mpr fun δ hδ ↦ (isLittleOP_iff.mp hprod δ hδ).congr fun m ↦ ?_
  congr 1; ext ω; simp only [mem_ofPred_eq]
  have hfact : ell (θHat m ω) = ‖θHat m ω - θStar‖ * (ell (θHat m ω) / ‖θHat m ω - θStar‖) := by
    by_cases hzero : ‖θHat m ω - θStar‖ = 0
    · simp [ell, sub_eq_zero.mp (norm_eq_zero.mp hzero), hc_self]
    · exact (mul_div_cancel₀ _ hzero).symm
  dsimp only [ell] at hfact; rw [← hfact]

private lemma tendsto_measureReal_cutoff_sub_ge_rate {ι : Type*} [Finite ι]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {r : ℕ → ℝ} (hr_top : Tendsto r atTop atTop)
    {θHat : (m : ℕ) → Ω m → EuclideanSpace ℝ ι} {θStar : EuclideanSpace ℝ ι}
    {Z : Ω' → EuclideanSpace ℝ ι} {cBranch : EuclideanSpace ℝ ι → ℝ} {cStar₀ : ℝ}
    (hc_cont : ContinuousAt cBranch θStar) (hc_self : cBranch θStar = cStar₀)
    (hθHat : TendstoInDistribution (fun m ω ↦ r m • (θHat m ω - θStar)) atTop Z P P')
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real {ω | ε ≤ |cBranch (θHat m ω) - cStar₀|}) atTop (𝓝 0) := by
  cases nonempty_fintype ι
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hc_cont ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono fun ω hω ↦ ?_)
    (tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr_top hθHat hδ_pos)
  simp only [mem_ofPred_eq] at hω ⊢; by_contra! hlt
  have hlt_c := hδ (by rwa [dist_eq_norm]); rw [Real.dist_eq, hc_self] at hlt_c
  exact not_lt_of_ge hω hlt_c

/-- **Proposition 5.14 (Asymptotic Distribution under Separate Parametric Maximum Likelihood
Fits)** on independent two-group product sample spaces `(P₀ m).prod (P₁ m)`
with total sample size `n m = n₀ m + n₁ m → ∞` and limiting group proportions
`n_k m / n m → η_k ∈ (0, 1)`. Proves joint parameter consistency and asymptotic normality
(`\eqref{eq:joint-an-separate}`–`\eqref{eq:sigma-sep}`), local cutoff branch consistency and
$o_p(n^{-1/2})$ expansion, asymptotic normality of `cHat = cBranch ∘ θHat`
(`\eqref{eq:chat-an-separate}`–`\eqref{eq:v-sep}`), and equivalence with the expanded two-group
inverse-Fisher variance formula (`\eqref{eq:v-sep-expanded}`). -/
theorem separate_mle_joint_and_cutoff_asymptotics
    {Ω₀ Ω₁ : ℕ → Type*} [∀ m, MeasurableSpace (Ω₀ m)] [∀ m, MeasurableSpace (Ω₁ m)]
    {P₀ : (m : ℕ) → Measure (Ω₀ m)} [∀ m, IsProbabilityMeasure (P₀ m)]
    {P₁ : (m : ℕ) → Measure (Ω₁ m)} [∀ m, IsProbabilityMeasure (P₁ m)]
    {Ω₀' Ω₁' : Type*} [MeasurableSpace Ω₀'] {P₀' : Measure Ω₀'} [IsProbabilityMeasure P₀']
    [MeasurableSpace Ω₁'] {P₁' : Measure Ω₁'} [IsProbabilityMeasure P₁']
    {a b lam₀ lam₁ π₀ π₁ cStar₀ η₀ η₁ : ℝ} {F₀ F₁ : ℝ → ℝ}
    {f₀ : ℝ → EuclideanSpace ℝ ι₀ → ℝ} {f₁ : ℝ → EuclideanSpace ℝ ι₁ → ℝ}
    {Θ₀ : Set (EuclideanSpace ℝ ι₀)} {Θ₁ : Set (EuclideanSpace ℝ ι₁)}
    {θStar₀ : EuclideanSpace ℝ ι₀} {θStar₁ : EuclideanSpace ℝ ι₁}
    {I₀ : Matrix ι₀ ι₀ ℝ} {I₁ : Matrix ι₁ ι₁ ℝ}
    {n₀ n₁ : ℕ → ℕ}
    {θHat₀ : (m : ℕ) → Ω₀ m → EuclideanSpace ℝ ι₀}
    {θHat₁ : (m : ℕ) → Ω₁ m → EuclideanSpace ℝ ι₁}
    {Z₀ : Ω₀' → EuclideanSpace ℝ ι₀} {Z₁ : Ω₁' → EuclideanSpace ℝ ι₁}
    {V : Set (ℝ × EuclideanSpace ℝ (ι₀ ⊕ ι₁))}
    (hab : a < b) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁)
    (hF₀_cont : ContinuousOn F₀ (Icc a b)) (hF₁_cont : ContinuousOn F₁ (Icc a b))
    (hF₀_deriv : ∀ c ∈ Ioo a b, HasDerivAt F₀ (f₀ c θStar₀) c)
    (hF₁_deriv : ∀ c ∈ Ioo a b, HasDerivAt F₁ (f₁ c θStar₁) c)
    (hf₀_cont : ContinuousOn (fun c ↦ f₀ c θStar₀) (Ioo a b))
    (hf₁_cont : ContinuousOn (fun c ↦ f₁ c θStar₁) (Ioo a b))
    (hf₀_pos : ∀ c ∈ Ioo a b, 0 < f₀ c θStar₀)
    (hmlr : StrictMonoOn (likelihoodRatio (fun c ↦ f₀ c θStar₀) (fun c ↦ f₁ c θStar₁)) (Ioo a b))
    (hLa : ∃ La : EReal, Tendsto (fun c ↦
      (likelihoodRatio (fun c ↦ f₀ c θStar₀) (fun c ↦ f₁ c θStar₁) c : EReal)) (𝓝[>] a) (𝓝 La) ∧
      La < (costPrevRatio lam₀ lam₁ π₀ π₁ : EReal))
    (hLb : ∃ Lb : EReal, Tendsto (fun c ↦
      (likelihoodRatio (fun c ↦ f₀ c θStar₀) (fun c ↦ f₁ c θStar₁) c : EReal)) (𝓝[<] b) (𝓝 Lb) ∧
      (costPrevRatio lam₀ lam₁ π₀ π₁ : EReal) < Lb)
    (hcStar₀_opt : cStar₀ ∈ optimalCutoffSet a b lam₀ lam₁ π₀ π₁ F₀ F₁)
    (hΘ₀ : IsOpen Θ₀) (hθStar₀ : θStar₀ ∈ Θ₀) (hΘ₁ : IsOpen Θ₁) (hθStar₁ : θStar₁ ∈ Θ₁)
    (hV : IsOpen V) (hmemV : (cStar₀, joinParams θStar₀ θStar₁) ∈ V)
    (hφ_smooth : ContDiffOn ℝ 1
      (Function.uncurry (jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁)) V)
    (hφ_slope : deriv (fun c ↦
      jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ c (joinParams θStar₀ θStar₁)) cStar₀ ≠ 0)
    (hf₀_c : DifferentiableAt ℝ (fun x ↦ f₀ x θStar₀) cStar₀)
    (hI₀ : I₀.PosDef) (hI₁ : I₁.PosDef)
    (hθ₀_meas : ∀ m, AEMeasurable (θHat₀ m) (P₀ m))
    (hθ₁_meas : ∀ m, AEMeasurable (θHat₁ m) (P₁ m))
    (hAN₀ : TendstoInDistribution (fun m ω₀ ↦ √(n₀ m : ℝ) • (θHat₀ m ω₀ - θStar₀)) atTop Z₀ P₀ P₀')
    (hZ₀ : HasLaw Z₀ (multivariateGaussian 0 I₀⁻¹) P₀')
    (hAN₁ : TendstoInDistribution (fun m ω₁ ↦ √(n₁ m : ℝ) • (θHat₁ m ω₁ - θStar₁)) atTop Z₁ P₁ P₁')
    (hZ₁ : HasLaw Z₁ (multivariateGaussian 0 I₁⁻¹) P₁')
    (hn : Tendsto (fun m ↦ n₀ m + n₁ m) atTop atTop) (hη₀ : η₀ ∈ Ioo 0 1) (hη₁ : η₁ ∈ Ioo 0 1)
    (hrat₀ : Tendsto (fun m ↦ (n₀ m : ℝ) / ((n₀ m + n₁ m : ℕ) : ℝ)) atTop (𝓝 η₀))
    (hrat₁ : Tendsto (fun m ↦ (n₁ m : ℝ) / ((n₀ m + n₁ m : ℕ) : ℝ)) atTop (𝓝 η₁)) :
    let φ := jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁
    let θStar := joinParams θStar₀ θStar₁
    let SigmaSep := separateGroupCovMatrix η₀ η₁ I₀ I₁
    let V_sep := asymptoticCutoffVariance (gradTheta φ cStar₀ θStar) SigmaSep
      (deriv (fun c ↦ φ c θStar) cStar₀)
    let V_exp :=
      (lam₀ ^ 2 * π₀ ^ 2 * ((gradTheta f₀ cStar₀ θStar₀).ofLp ⬝ᵥ
          (η₀⁻¹ • I₀⁻¹).mulVec (gradTheta f₀ cStar₀ θStar₀).ofLp)) /
        (lam₁ * π₁ * deriv (fun x ↦ f₁ x θStar₁) cStar₀ -
          lam₀ * π₀ * deriv (fun x ↦ f₀ x θStar₀) cStar₀) ^ 2 +
      (lam₁ ^ 2 * π₁ ^ 2 * ((gradTheta f₁ cStar₀ θStar₁).ofLp ⬝ᵥ
          (η₁⁻¹ • I₁⁻¹).mulVec (gradTheta f₁ cStar₀ θStar₁).ofLp)) /
        (lam₁ * π₁ * deriv (fun x ↦ f₁ x θStar₁) cStar₀ -
          lam₀ * π₀ * deriv (fun x ↦ f₀ x θStar₀) cStar₀) ^ 2
    let gradCStar := -(deriv (fun c ↦ φ c θStar) cStar₀)⁻¹ • gradTheta φ cStar₀ θStar
    let P : (m : ℕ) → Measure (Ω₀ m × Ω₁ m) := fun m ↦ (P₀ m).prod (P₁ m)
    let θHat : (m : ℕ) → Ω₀ m × Ω₁ m → EuclideanSpace ℝ (ι₀ ⊕ ι₁) :=
      fun m ω ↦ joinParams (θHat₀ m ω.1) (θHat₁ m ω.2)
    let n : ℕ → ℕ := fun m ↦ n₀ m + n₁ m
    SigmaSep.PosDef ∧ 0 ≤ V_sep ∧ V_sep = V_exp ∧
      (∀ ε > 0, Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖θHat m ω - θStar‖}) atTop (𝓝 0)) ∧
      (∀ {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
        {ZJoint : Ω'' → EuclideanSpace ℝ (ι₀ ⊕ ι₁)},
        HasLaw ZJoint (multivariateGaussian 0 SigmaSep) P'' →
        TendstoInDistribution (fun m ω ↦ √(n m : ℝ) • (θHat m ω - θStar)) atTop ZJoint P P'') ∧
      ∃ (U : Set (EuclideanSpace ℝ (ι₀ ⊕ ι₁))) (W₀ : Set ℝ)
        (cBranch : EuclideanSpace ℝ (ι₀ ⊕ ι₁) → ℝ),
        IsOpen U ∧ U ⊆ {θ | projGroup0 θ ∈ Θ₀ ∧ projGroup1 θ ∈ Θ₁} ∧ θStar ∈ U ∧
        IsOpen W₀ ∧ W₀ ⊆ Ioo a b ∧ cStar₀ ∈ W₀ ∧
        Measurable cBranch ∧ ContDiffOn ℝ 1 cBranch U ∧ cBranch θStar = cStar₀ ∧
        (∀ θ ∈ U, ∀ c ∈ W₀, φ c θ = 0 ↔ c = cBranch θ) ∧
        (∀ ε > 0, Tendsto (fun m ↦ (P m).real {ω | ε ≤ |cBranch (θHat m ω) - cStar₀|})
          atTop (𝓝 0)) ∧
        IsLittleOP P (fun m ω ↦ cBranch (θHat m ω) - cStar₀) (fun _ ↦ 1) ∧
        IsLittleOP P (fun m ω ↦ cBranch (θHat m ω) - cStar₀ - ⟪gradCStar, θHat m ω - θStar⟫)
          (fun m ↦ (√(n m : ℝ))⁻¹) ∧
        ∀ {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
          {WCutoff : Ω'' → ℝ} (hV_nn : 0 ≤ V_sep),
          HasLaw WCutoff (gaussianReal 0 ⟨V_sep, hV_nn⟩) P'' →
          TendstoInDistribution (fun m ω ↦ √(n m : ℝ) * (cBranch (θHat m ω) - cStar₀))
            atTop WCutoff P P'' := by
  intro φ θStar SigmaSep V_sep V_exp gradCStar P θHat n
  have hS_pos : SigmaSep.PosDef := posDef_separateGroupCovMatrix hη₀.1 hη₁.1 hI₀ hI₁
  have hS_psd : SigmaSep.PosSemidef := hS_pos.posSemidef
  have hV_nn : 0 ≤ V_sep := asymptoticCutoffVariance_nonneg _ hS_psd _
  obtain ⟨hf₁_c, hf₀_θ, hf₁_θ⟩ := differentiableAt_groups_of_jointEstimatingFunction
    hlam₀ hlam₁ hπ₀ hπ₁ hV hmemV hφ_smooth hf₀_c
  have hV_eq : V_sep = V_exp := by
    have h0c : DifferentiableAt ℝ (fun x ↦ f₀ x (projGroup0 θStar)) cStar₀ := by
      simpa only [θStar, projGroup0_joinParams] using hf₀_c
    have h1c : DifferentiableAt ℝ (fun x ↦ f₁ x (projGroup1 θStar)) cStar₀ := by
      simpa only [θStar, projGroup1_joinParams] using hf₁_c
    have h0θ : DifferentiableAt ℝ (f₀ cStar₀) (projGroup0 θStar) := by
      simpa only [θStar, projGroup0_joinParams] using hf₀_θ
    have h1θ : DifferentiableAt ℝ (f₁ cStar₀) (projGroup1 θStar) := by
      simpa only [θStar, projGroup1_joinParams] using hf₁_θ
    simpa only [V_sep, V_exp, φ, θStar, SigmaSep, projGroup0_joinParams, projGroup1_joinParams]
      using asymptoticCutoffVariance_separateGroupCovMatrix lam₀ lam₁ π₀ π₁ η₀ η₁ I₀ I₁
        h0c h1c h0θ h1θ
  have hcons_θ : ∀ ε > 0,
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖θHat m ω - θStar‖}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_joinParams_separateGroup hn hη₀.1 hη₁.1 hI₀ hI₁ hrat₀ hrat₁
      hθ₀_meas hθ₁_meas hAN₀ hZ₀ hAN₁ hZ₁ hε
  obtain ⟨⟨c₀, ⟨hc₀_mem, hc₀_LR⟩, _⟩, hopt⟩ := existsUnique_optimalCutoff_of_mlr hab hlam₀ hlam₁
    hπ₀ hπ₁ hF₀_cont hF₁_cont hF₀_deriv hF₁_deriv hf₀_cont hf₁_cont hf₀_pos hmlr hLa hLb
  have hc₀_eq : c₀ = cStar₀ :=
    (mem_singleton_iff.mp ((hopt c₀ hc₀_mem hc₀_LR).1 ▸ hcStar₀_opt)).symm
  have hcStar₀_mem : cStar₀ ∈ Ioo a b := hc₀_eq ▸ hc₀_mem
  have hφ_zero : φ cStar₀ θStar = 0 := by
    rw [show φ cStar₀ θStar = estimatingFunction lam₀ lam₁ π₀ π₁
        (fun c ↦ f₀ c θStar₀) (fun c ↦ f₁ c θStar₁) cStar₀ by
      simp only [φ, θStar, jointEstimatingFunction_def, projGroup0_joinParams,
        projGroup1_joinParams]]
    exact (estimatingFunction_eq_zero_iff_likelihoodRatio hlam₁ hπ₁
      (hf₀_pos cStar₀ hcStar₀_mem).ne').mpr (hc₀_eq ▸ hc₀_LR)
  have hΘ_prod : IsOpen {θ : EuclideanSpace ℝ (ι₀ ⊕ ι₁) |
      projGroup0 θ ∈ Θ₀ ∧ projGroup1 θ ∈ Θ₁} := isOpen_joinParams_prod hΘ₀ hΘ₁
  have hθStar_mem : θStar ∈ {θ : EuclideanSpace ℝ (ι₀ ⊕ ι₁) |
      projGroup0 θ ∈ Θ₀ ∧ projGroup1 θ ∈ Θ₁} := by
    simpa only [mem_ofPred_eq, θStar, projGroup0_joinParams, projGroup1_joinParams]
      using ⟨hθStar₀, hθStar₁⟩
  obtain ⟨U, W₀, cBranch, hU_open, hU_sub, hθU, hW₀_open, hW₀_sub, hc₀W₀, hc_meas, hc_smooth,
    _, _, _, hc_self, _, hroot_iff, _, hc_fderiv, _⟩ :=
    exists_local_regular_cutoff_branch hcStar₀_mem hΘ_prod hθStar_mem hV hmemV hφ_zero
      hφ_smooth hφ_slope
  have hc_contAt : ContinuousAt cBranch θStar :=
    (hc_smooth.contDiffAt (hU_open.mem_nhds hθU)).continuousAt
  have hc_fderiv_star : HasFDerivAt cBranch (innerSL ℝ gradCStar) θStar := by
    simpa only [hc_self] using hc_fderiv θStar hθU
  have hr_top : Tendsto (fun m ↦ √(n m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hAN_base := tendstoInDistribution_joinParams_separateGroup hn hη₀.1 hη₁.1 hI₀ hI₁
    hrat₀ hrat₁ hθ₀_meas hθ₁_meas hAN₀ hZ₀ hAN₁ hZ₁
    (HasLaw.id (μ := multivariateGaussian 0 SigmaSep))
  have hc_cons : ∀ ε > 0,
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |cBranch (θHat m ω) - cStar₀|}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_cutoff_sub_ge_rate hr_top hc_contAt hc_self hAN_base hε
  have hc_op1 : IsLittleOP P (fun m ω ↦ cBranch (θHat m ω) - cStar₀) (fun _ ↦ 1) :=
    isLittleOP_iff.mpr fun _ hδ ↦ by simpa only [Real.norm_eq_abs, div_one] using hc_cons _ hδ
  have hc_rem : IsLittleOP P
      (fun m ω ↦ cBranch (θHat m ω) - cStar₀ - ⟪gradCStar, θHat m ω - θStar⟫)
      (fun m ↦ (√(n m : ℝ))⁻¹) :=
    isLittleOP_cutoff_taylor_remainder_rate hr_top hc_self hc_fderiv_star hAN_base
  have hjoin_cont : Continuous
      (fun p : EuclideanSpace ℝ ι₀ × EuclideanSpace ℝ ι₁ ↦ joinParams p.1 p.2) := by
    rw [show (fun p : EuclideanSpace ℝ ι₀ × EuclideanSpace ℝ ι₁ ↦ joinParams p.1 p.2) =
        fun p ↦ toLp 2 (Sum.elim p.1.ofLp p.2.ofLp) from funext fun p ↦ joinParams_def p.1 p.2]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
    cases k with
    | inl i => exact (PiLp.continuous_apply 2 _ i).comp continuous_fst
    | inr j => exact (PiLp.continuous_apply 2 _ j).comp continuous_snd
  refine ⟨hS_pos, hV_nn, hV_eq, hcons_θ,
    fun hZJoint ↦ tendstoInDistribution_joinParams_separateGroup hn hη₀.1 hη₁.1 hI₀ hI₁
      hrat₀ hrat₁ hθ₀_meas hθ₁_meas hAN₀ hZ₀ hAN₁ hZ₁ hZJoint,
    U, W₀, cBranch, hU_open, hU_sub, hθU, hW₀_open, hW₀_sub, hc₀W₀, hc_meas, hc_smooth,
    hc_self, hroot_iff, hc_cons, hc_op1, hc_rem, fun hV_nn' hWCutoff ↦ ?_⟩
  have hV_quad : V_sep = gradCStar.ofLp ⬝ᵥ SigmaSep.mulVec gradCStar.ofLp :=
    (dotProduct_neg_inv_smul_eq_asymptoticCutoffVariance _ _ _).symm
  have hmeas_c : ∀ m, AEMeasurable (fun ω ↦ cBranch (θHat m ω)) (P m) := fun m ↦ by
    have hf₀ := (hθ₀_meas m).comp_quasiMeasurePreserving
      (measurePreserving_fst (μ := P₀ m) (ν := P₁ m)).quasiMeasurePreserving
    have hf₁ := (hθ₁_meas m).comp_quasiMeasurePreserving
      (measurePreserving_snd (μ := P₀ m) (ν := P₁ m)).quasiMeasurePreserving
    exact hc_meas.comp_aemeasurable (hjoin_cont.measurable.comp_aemeasurable (hf₀.prodMk hf₁))
  have hnn_eq : (⟨V_sep, hV_nn'⟩ : ℝ≥0) =
      ⟨gradCStar.ofLp ⬝ᵥ SigmaSep.mulVec gradCStar.ofLp,
        hS_psd.dotProduct_mulVec_nonneg gradCStar.ofLp⟩ := Subtype.ext hV_quad
  have hdelta := tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt hS_psd hr_top
    hAN_base HasLaw.id hmeas_c hc_fderiv_star (hnn_eq ▸ hWCutoff)
  exact hc_self ▸ hdelta

/-- Direct **Theorem 5.12** local-root corollary of Proposition 5.14:
any measurable sequence `cTilde n ω` solving `φ (cTilde n ω) (θHat n ω) = 0` inside `W₀` whenever
`θHat n ω ∈ U` (indexed directly by total sample size `n : ℕ`) shares the consistency,
$o_p(n^{-1/2})$ expansion, and $\mathcal{N}(0, V_{\mathrm{sep}})$ limit of `cBranch`. -/
theorem separate_mle_local_root_cutoff_asymptotics_nat
    {Ω₀ Ω₁ : ℕ → Type*} [∀ n, MeasurableSpace (Ω₀ n)] [∀ n, MeasurableSpace (Ω₁ n)]
    {P₀ : (n : ℕ) → Measure (Ω₀ n)} [∀ n, IsProbabilityMeasure (P₀ n)]
    {P₁ : (n : ℕ) → Measure (Ω₁ n)} [∀ n, IsProbabilityMeasure (P₁ n)]
    {Ω₀' Ω₁' : Type*} [MeasurableSpace Ω₀'] {P₀' : Measure Ω₀'} [IsProbabilityMeasure P₀']
    [MeasurableSpace Ω₁'] {P₁' : Measure Ω₁'} [IsProbabilityMeasure P₁']
    {lam₀ lam₁ π₀ π₁ cStar₀ η₀ η₁ : ℝ}
    {f₀ : ℝ → EuclideanSpace ℝ ι₀ → ℝ} {f₁ : ℝ → EuclideanSpace ℝ ι₁ → ℝ}
    {θStar₀ : EuclideanSpace ℝ ι₀} {θStar₁ : EuclideanSpace ℝ ι₁}
    {I₀ : Matrix ι₀ ι₀ ℝ} {I₁ : Matrix ι₁ ι₁ ℝ}
    {n₀ n₁ : ℕ → ℕ}
    {θHat₀ : (n : ℕ) → Ω₀ n → EuclideanSpace ℝ ι₀}
    {θHat₁ : (n : ℕ) → Ω₁ n → EuclideanSpace ℝ ι₁}
    {Z₀ : Ω₀' → EuclideanSpace ℝ ι₀} {Z₁ : Ω₁' → EuclideanSpace ℝ ι₁}
    {U : Set (EuclideanSpace ℝ (ι₀ ⊕ ι₁))} {W₀ : Set ℝ}
    {cBranch : EuclideanSpace ℝ (ι₀ ⊕ ι₁) → ℝ}
    {cTilde : (n : ℕ) → Ω₀ n × Ω₁ n → ℝ}
    (hU_open : IsOpen U) (hθU : joinParams θStar₀ θStar₁ ∈ U) (hc_meas : Measurable cBranch)
    (hc_smooth : ContDiffOn ℝ 1 cBranch U) (hc_self : cBranch (joinParams θStar₀ θStar₁) = cStar₀)
    (hroot_iff : ∀ θ ∈ U, ∀ c ∈ W₀,
      jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ c θ = 0 ↔ c = cBranch θ)
    (hc_fderiv : HasFDerivAt cBranch
      (innerSL ℝ (-(deriv (fun c ↦ jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ c
        (joinParams θStar₀ θStar₁)) cStar₀)⁻¹ •
        gradTheta (jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁) cStar₀
          (joinParams θStar₀ θStar₁)))
      (joinParams θStar₀ θStar₁))
    (hI₀ : I₀.PosDef) (hI₁ : I₁.PosDef)
    (hθ₀_meas : ∀ n, AEMeasurable (θHat₀ n) (P₀ n))
    (hθ₁_meas : ∀ n, AEMeasurable (θHat₁ n) (P₁ n))
    (hAN₀ : TendstoInDistribution (fun n ω₀ ↦ √(n₀ n : ℝ) • (θHat₀ n ω₀ - θStar₀)) atTop Z₀ P₀ P₀')
    (hZ₀ : HasLaw Z₀ (multivariateGaussian 0 I₀⁻¹) P₀')
    (hAN₁ : TendstoInDistribution (fun n ω₁ ↦ √(n₁ n : ℝ) • (θHat₁ n ω₁ - θStar₁)) atTop Z₁ P₁ P₁')
    (hZ₁ : HasLaw Z₁ (multivariateGaussian 0 I₁⁻¹) P₁')
    (hη₀ : η₀ ∈ Ioo 0 1) (hη₁ : η₁ ∈ Ioo 0 1)
    (hrat₀ : Tendsto (fun n ↦ (n₀ n : ℝ) / (n : ℝ)) atTop (𝓝 η₀))
    (hrat₁ : Tendsto (fun n ↦ (n₁ n : ℝ) / (n : ℝ)) atTop (𝓝 η₁))
    (hcTilde_meas : ∀ n, AEMeasurable (cTilde n) ((P₀ n).prod (P₁ n)))
    (hcTilde_root : ∀ n ω, joinParams (θHat₀ n ω.1) (θHat₁ n ω.2) ∈ U →
      cTilde n ω ∈ W₀ ∧
        jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ (cTilde n ω)
          (joinParams (θHat₀ n ω.1) (θHat₁ n ω.2)) = 0) :
    let φ := jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁
    let θStar := joinParams θStar₀ θStar₁
    let SigmaSep := separateGroupCovMatrix η₀ η₁ I₀ I₁
    let V_sep := asymptoticCutoffVariance (gradTheta φ cStar₀ θStar) SigmaSep
      (deriv (fun c ↦ φ c θStar) cStar₀)
    let gradCStar := -(deriv (fun c ↦ φ c θStar) cStar₀)⁻¹ • gradTheta φ cStar₀ θStar
    let P : (n : ℕ) → Measure (Ω₀ n × Ω₁ n) := fun n ↦ (P₀ n).prod (P₁ n)
    let θHat : (n : ℕ) → Ω₀ n × Ω₁ n → EuclideanSpace ℝ (ι₀ ⊕ ι₁) :=
      fun n ω ↦ joinParams (θHat₀ n ω.1) (θHat₁ n ω.2)
    (∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |cTilde n ω - cStar₀|}) atTop (𝓝 0)) ∧
      IsLittleOP P (fun n ω ↦ cTilde n ω - cStar₀) (fun _ ↦ 1) ∧
      IsLittleOP P (fun n ω ↦ cTilde n ω - cStar₀ - ⟪gradCStar, θHat n ω - θStar⟫)
        (fun n ↦ (√(n : ℝ))⁻¹) ∧
      ∀ {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
        {WCutoff : Ω'' → ℝ} (hV_nn : 0 ≤ V_sep),
        HasLaw WCutoff (gaussianReal 0 ⟨V_sep, hV_nn⟩) P'' →
        TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (cTilde n ω - cStar₀))
          atTop WCutoff P P'' := by
  intro φ θStar SigmaSep V_sep gradCStar P θHat
  have hS_psd : SigmaSep.PosSemidef :=
    (posDef_separateGroupCovMatrix hη₀.1 hη₁.1 hI₀ hI₁).posSemidef
  have hAN := tendstoInDistribution_joinParams_separateGroup tendsto_id hη₀.1 hη₁.1 hI₀ hI₁
    hrat₀ hrat₁ hθ₀_meas hθ₁_meas hAN₀ hZ₀ hAN₁ hZ₁
    (HasLaw.id (μ := multivariateGaussian 0 SigmaSep))
  have hAN' : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θStar))
      atTop (id : EuclideanSpace ℝ (ι₀ ⊕ ι₁) → EuclideanSpace ℝ (ι₀ ⊕ ι₁)) P
      (multivariateGaussian 0 SigmaSep) := hAN
  let v0 : ℝ≥0 := ⟨asymptoticCutoffVariance (gradTheta φ cStar₀ θStar) SigmaSep
    (deriv (fun c ↦ φ c θStar) cStar₀), asymptoticCutoffVariance_nonneg _ hS_psd _⟩
  have : IsProbabilityMeasure (gaussianReal 0 v0) := instIsProbabilityMeasureGaussianReal 0 v0
  have hloc := tendstoInDistribution_local_root_cutoff_estimator hU_open hθU hc_meas hc_smooth
    hc_self hroot_iff hc_fderiv hS_psd hAN' HasLaw.id hcTilde_meas hcTilde_root
    (HasLaw.id (μ := gaussianReal 0 v0))
  refine ⟨hloc.1, hloc.2.1, hloc.2.2.1, fun hV_nn hWC ↦ ?_⟩
  exact (tendstoInDistribution_local_root_cutoff_estimator hU_open hθU hc_meas hc_smooth
    hc_self hroot_iff hc_fderiv hS_psd hAN' HasLaw.id hcTilde_meas hcTilde_root
    (by convert hWC)).2.2.2

/-- End-to-end **Proposition 5.14** on finite-sample two-group
product measures `(Measure.pi fun _ : Fin (n₀ m) ↦ densityMeasure f₀ θStar₀).prod
(Measure.pi fun _ : Fin (n₁ m) ↦ densityMeasure f₁ θStar₁)` under group-wise Cramér regularity
`IsRegularParametricModel` and separate empirical log-likelihood maximizers. -/
theorem separate_mle_pi_joint_and_cutoff_asymptotics
    {a b lam₀ lam₁ π₀ π₁ cStar₀ η₀ η₁ : ℝ}
    {Θ₀ K₀ : Set (EuclideanSpace ℝ ι₀)} {f₀ : ℝ → EuclideanSpace ℝ ι₀ → ℝ}
    {score₀ : ℝ → EuclideanSpace ℝ ι₀ → EuclideanSpace ℝ ι₀}
    {hess₀ : ℝ → EuclideanSpace ℝ ι₀ → Matrix ι₀ ι₀ ℝ}
    {θStar₀ : EuclideanSpace ℝ ι₀} {I₀ : Matrix ι₀ ι₀ ℝ}
    {Θ₁ K₁ : Set (EuclideanSpace ℝ ι₁)} {f₁ : ℝ → EuclideanSpace ℝ ι₁ → ℝ}
    {score₁ : ℝ → EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₁}
    {hess₁ : ℝ → EuclideanSpace ℝ ι₁ → Matrix ι₁ ι₁ ℝ}
    {θStar₁ : EuclideanSpace ℝ ι₁} {I₁ : Matrix ι₁ ι₁ ℝ}
    {n₀ n₁ : ℕ → ℕ}
    {θHat₀ : (m : ℕ) → (Fin (n₀ m) → ℝ) → EuclideanSpace ℝ ι₀}
    {θHat₁ : (m : ℕ) → (Fin (n₁ m) → ℝ) → EuclideanSpace ℝ ι₁}
    {V : Set (ℝ × EuclideanSpace ℝ (ι₀ ⊕ ι₁))}
    (hReg₀ : IsRegularParametricModel Θ₀ K₀ f₀ score₀ hess₀ θStar₀ I₀)
    (hReg₁ : IsRegularParametricModel Θ₁ K₁ f₁ score₁ hess₁ θStar₁ I₁)
    (hθ₀_meas : ∀ m, AEMeasurable (θHat₀ m)
      (Measure.pi fun _ : Fin (n₀ m) ↦ densityMeasure f₀ θStar₀))
    (hθ₁_meas : ∀ m, AEMeasurable (θHat₁ m)
      (Measure.pi fun _ : Fin (n₁ m) ↦ densityMeasure f₁ θStar₁))
    (hmax₀ : ∀ m (x₀ : Fin (n₀ m) → ℝ), 1 ≤ n₀ m → IsEmpiricalMaximizerOn K₀
      (fun θ₀ ↦ (n₀ m : ℝ)⁻¹ * ∑ i : Fin (n₀ m), Real.log (f₀ (x₀ i) θ₀)) (θHat₀ m x₀))
    (hmax₁ : ∀ m (x₁ : Fin (n₁ m) → ℝ), 1 ≤ n₁ m → IsEmpiricalMaximizerOn K₁
      (fun θ₁ ↦ (n₁ m : ℝ)⁻¹ * ∑ j : Fin (n₁ m), Real.log (f₁ (x₁ j) θ₁)) (θHat₁ m x₁))
    (hab : a < b) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁)
    (hF₀_cont : ContinuousOn (cdf (densityMeasure f₀ θStar₀)) (Icc a b))
    (hF₁_cont : ContinuousOn (cdf (densityMeasure f₁ θStar₁)) (Icc a b))
    (hF₀_deriv : ∀ c ∈ Ioo a b, HasDerivAt (cdf (densityMeasure f₀ θStar₀)) (f₀ c θStar₀) c)
    (hF₁_deriv : ∀ c ∈ Ioo a b, HasDerivAt (cdf (densityMeasure f₁ θStar₁)) (f₁ c θStar₁) c)
    (hf₀_cont : ContinuousOn (fun c ↦ f₀ c θStar₀) (Ioo a b))
    (hf₁_cont : ContinuousOn (fun c ↦ f₁ c θStar₁) (Ioo a b))
    (hmlr : StrictMonoOn (likelihoodRatio (fun c ↦ f₀ c θStar₀) (fun c ↦ f₁ c θStar₁)) (Ioo a b))
    (hLa : ∃ La : EReal, Tendsto (fun c ↦
      (likelihoodRatio (fun c ↦ f₀ c θStar₀) (fun c ↦ f₁ c θStar₁) c : EReal)) (𝓝[>] a) (𝓝 La) ∧
      La < (costPrevRatio lam₀ lam₁ π₀ π₁ : EReal))
    (hLb : ∃ Lb : EReal, Tendsto (fun c ↦
      (likelihoodRatio (fun c ↦ f₀ c θStar₀) (fun c ↦ f₁ c θStar₁) c : EReal)) (𝓝[<] b) (𝓝 Lb) ∧
      (costPrevRatio lam₀ lam₁ π₀ π₁ : EReal) < Lb)
    (hcStar₀_opt : cStar₀ ∈ optimalCutoffSet a b lam₀ lam₁ π₀ π₁
      (cdf (densityMeasure f₀ θStar₀)) (cdf (densityMeasure f₁ θStar₁)))
    (hV : IsOpen V) (hmemV : (cStar₀, joinParams θStar₀ θStar₁) ∈ V)
    (hφ_smooth : ContDiffOn ℝ 1
      (Function.uncurry (jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁)) V)
    (hφ_slope : deriv (fun c ↦
      jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ c (joinParams θStar₀ θStar₁)) cStar₀ ≠ 0)
    (hf₀_c : DifferentiableAt ℝ (fun x ↦ f₀ x θStar₀) cStar₀)
    (hn : Tendsto (fun m ↦ n₀ m + n₁ m) atTop atTop) (hη₀ : η₀ ∈ Ioo 0 1) (hη₁ : η₁ ∈ Ioo 0 1)
    (hrat₀ : Tendsto (fun m ↦ (n₀ m : ℝ) / ((n₀ m + n₁ m : ℕ) : ℝ)) atTop (𝓝 η₀))
    (hrat₁ : Tendsto (fun m ↦ (n₁ m : ℝ) / ((n₀ m + n₁ m : ℕ) : ℝ)) atTop (𝓝 η₁)) :
    have := hReg₀.isProbabilityMeasure
    have := hReg₁.isProbabilityMeasure
    let φ := jointEstimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁
    let θStar := joinParams θStar₀ θStar₁
    let SigmaSep := separateGroupCovMatrix η₀ η₁ I₀ I₁
    let V_sep := asymptoticCutoffVariance (gradTheta φ cStar₀ θStar) SigmaSep
      (deriv (fun c ↦ φ c θStar) cStar₀)
    let V_exp :=
      (lam₀ ^ 2 * π₀ ^ 2 * ((gradTheta f₀ cStar₀ θStar₀).ofLp ⬝ᵥ
          (η₀⁻¹ • I₀⁻¹).mulVec (gradTheta f₀ cStar₀ θStar₀).ofLp)) /
        (lam₁ * π₁ * deriv (fun x ↦ f₁ x θStar₁) cStar₀ -
          lam₀ * π₀ * deriv (fun x ↦ f₀ x θStar₀) cStar₀) ^ 2 +
      (lam₁ ^ 2 * π₁ ^ 2 * ((gradTheta f₁ cStar₀ θStar₁).ofLp ⬝ᵥ
          (η₁⁻¹ • I₁⁻¹).mulVec (gradTheta f₁ cStar₀ θStar₁).ofLp)) /
        (lam₁ * π₁ * deriv (fun x ↦ f₁ x θStar₁) cStar₀ -
          lam₀ * π₀ * deriv (fun x ↦ f₀ x θStar₀) cStar₀) ^ 2
    let gradCStar := -(deriv (fun c ↦ φ c θStar) cStar₀)⁻¹ • gradTheta φ cStar₀ θStar
    let P : (m : ℕ) → Measure ((Fin (n₀ m) → ℝ) × (Fin (n₁ m) → ℝ)) := fun m ↦
      (Measure.pi fun _ : Fin (n₀ m) ↦ densityMeasure f₀ θStar₀).prod
        (Measure.pi fun _ : Fin (n₁ m) ↦ densityMeasure f₁ θStar₁)
    let θHat : (m : ℕ) → (Fin (n₀ m) → ℝ) × (Fin (n₁ m) → ℝ) → EuclideanSpace ℝ (ι₀ ⊕ ι₁) :=
      fun m ω ↦ joinParams (θHat₀ m ω.1) (θHat₁ m ω.2)
    let n : ℕ → ℕ := fun m ↦ n₀ m + n₁ m
    SigmaSep.PosDef ∧ 0 ≤ V_sep ∧ V_sep = V_exp ∧
      (∀ ε > 0, Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖θHat m ω - θStar‖}) atTop (𝓝 0)) ∧
      (∀ {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
        {ZJoint : Ω'' → EuclideanSpace ℝ (ι₀ ⊕ ι₁)},
        HasLaw ZJoint (multivariateGaussian 0 SigmaSep) P'' →
        TendstoInDistribution (fun m ω ↦ √(n m : ℝ) • (θHat m ω - θStar)) atTop ZJoint P P'') ∧
      ∃ (U : Set (EuclideanSpace ℝ (ι₀ ⊕ ι₁))) (W₀ : Set ℝ)
        (cBranch : EuclideanSpace ℝ (ι₀ ⊕ ι₁) → ℝ),
        IsOpen U ∧ U ⊆ {θ | projGroup0 θ ∈ Θ₀ ∧ projGroup1 θ ∈ Θ₁} ∧ θStar ∈ U ∧
        IsOpen W₀ ∧ W₀ ⊆ Ioo a b ∧ cStar₀ ∈ W₀ ∧
        Measurable cBranch ∧ ContDiffOn ℝ 1 cBranch U ∧ cBranch θStar = cStar₀ ∧
        (∀ θ ∈ U, ∀ c ∈ W₀, φ c θ = 0 ↔ c = cBranch θ) ∧
        (∀ ε > 0, Tendsto (fun m ↦ (P m).real {ω | ε ≤ |cBranch (θHat m ω) - cStar₀|})
          atTop (𝓝 0)) ∧
        IsLittleOP P (fun m ω ↦ cBranch (θHat m ω) - cStar₀) (fun _ ↦ 1) ∧
        IsLittleOP P (fun m ω ↦ cBranch (θHat m ω) - cStar₀ - ⟪gradCStar, θHat m ω - θStar⟫)
          (fun m ↦ (√(n m : ℝ))⁻¹) ∧
        ∀ {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
          {WCutoff : Ω'' → ℝ} (hV_nn : 0 ≤ V_sep),
          HasLaw WCutoff (gaussianReal 0 ⟨V_sep, hV_nn⟩) P'' →
          TendstoInDistribution (fun m ω ↦ √(n m : ℝ) * (cBranch (θHat m ω) - cStar₀))
            atTop WCutoff P P'' := by
  have := hReg₀.isProbabilityMeasure; have := hReg₁.isProbabilityMeasure
  have hReg₀' := hReg₀; have hReg₁' := hReg₁
  rw [isRegularParametricModel_iff] at hReg₀' hReg₁'
  have hΘ₀ : IsOpen Θ₀ := hReg₀'.1
  have hθStar₀ : θStar₀ ∈ Θ₀ := hReg₀'.2.2.1 (interior_subset hReg₀'.2.2.2.1)
  have hΘ₁ : IsOpen Θ₁ := hReg₁'.1
  have hθStar₁ : θStar₁ ∈ Θ₁ := hReg₁'.2.2.1 (interior_subset hReg₁'.2.2.2.1)
  have hf₀_pos : ∀ c ∈ Ioo a b, 0 < f₀ c θStar₀ :=
    fun c _ ↦ hReg₀'.2.2.2.2.1 c θStar₀ (interior_subset hReg₀'.2.2.2.1)
  have hI₀ : I₀.PosDef := hReg₀'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hI₁ : I₁.PosDef := hReg₁'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have := hI₀.inv.posSemidef; have := hI₁.inv.posSemidef
  exact separate_mle_joint_and_cutoff_asymptotics hab hlam₀ hlam₁ hπ₀ hπ₁ hF₀_cont hF₁_cont
    hF₀_deriv hF₁_deriv hf₀_cont hf₁_cont hf₀_pos hmlr hLa hLb hcStar₀_opt hΘ₀ hθStar₀ hΘ₁
    hθStar₁ hV hmemV hφ_smooth hφ_slope hf₀_c hI₀ hI₁ hθ₀_meas hθ₁_meas
    (tendstoInDistribution_mle_pi hReg₀ (tendsto_nat_atTop_of_ratio_pos hn hη₀.1 hrat₀)
      hθ₀_meas hmax₀ HasLaw.id) HasLaw.id
    (tendstoInDistribution_mle_pi hReg₁ (tendsto_nat_atTop_of_ratio_pos hn hη₁.1 hrat₁)
      hθ₁_meas hmax₁ HasLaw.id) HasLaw.id hn hη₀ hη₁ hrat₀ hrat₁

end SeparateMLEProp514

end Papers.arxiv_2605_07829
