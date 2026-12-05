module

public import Papers.arxiv_2602_06730.SurrogateRegularity

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Convex.Strong

/-!
# Distributionally Robust Repeated Risk Minimization (`arXiv:2602.06730v2`)

Population distributionally robust repeated risk minimization (DR-RRM) objectives and operators,
unique minimizer existence, strong convexity and differentiation under the expectation for
frozen-perturbation objectives, first-order variational characterizations, fixed-point equivalence
with robust performative stability, contraction and perturbation bounds, equilibrium existence and
uniqueness, linear convergence rates, and a strict inexactness witness for Siyi Wang, Zifan Wang,
and Karl H. Johansson, *Wasserstein Robust Performative Prediction via Lagrangian Relaxation*
(`arXiv:2602.06730v2`).

## Main declarations

- **Decoupled-risk regularity**: `continuous_worstCaseSurrogate`, `continuous_decoupledRisk_snd`,
  `existsUnique_isMinOn_decoupledRisk_snd`.
- **DR-RRM objectives and operators (`Algorithm 1`)**: `rrmObj`, `rrmObj_def`, `rrmObj_apply`,
  `inexactRrmOp`, `inexactRrmOp_def`, `exactRrmOp`, `exactRrmOp_def`.
- **Objective regularity and optimality**: `integrable_robustSurrogate_of_isApproxAdvSelector`,
  `continuous_rrmObj`, `strongConvexOn_rrmObj`, `hasGradientAt_rrmObj`, `gradient_rrmObj`,
  `existsUnique_isMinOn_rrmObj`, `inexactRrmOp_mem_and_isMinOn`, `eq_inexactRrmOp_iff`,
  `isFirstOrderOptimalOn_inexactRrmOp`, `exactRrmOp_mem_and_isMinOn`, `eq_exactRrmOp_iff`,
  `isFirstOrderOptimalOn_exactRrmOp`, `exactRrmOp_eq_self_iff_isRobustPerformativeStable`.
- **Theorem 1 (contraction, stability, error bound, convergence)**: `norm_exactRrmOp_sub_le`,
  `existsUnique_isRobustPerformativeStable`, `norm_inexactRrmOp_sub_exactRrmOp_le`,
  `norm_inexactRrmOp_sub_stable_le`, `norm_inexactRrmOp_iterate_sub_stable_le`,
  `norm_exactRrmOp_iterate_sub_stable_le`, `tendsto_exactRrmOp_iterate_stable`.
- **Joint non-vacuity and strict inexactness witness**: `exists_strict_inexactRrmOp_witness`.

## Source correspondence

Anchored to `{3algorithm,6appendix}.tex`:

- `3algorithm.tex` (`\label{eq:maximizer z}`, lines 113–137)
  and `6appendix.tex` (lines 142–156, 213–228): `rrmObj`, `inexactRrmOp`, `exactRrmOp`,
  `integrable_robustSurrogate_of_isApproxAdvSelector`, `continuous_rrmObj`, `strongConvexOn_rrmObj`,
  `hasGradientAt_rrmObj`, `gradient_rrmObj`, `existsUnique_isMinOn_rrmObj`,
  `inexactRrmOp_mem_and_isMinOn`, `eq_inexactRrmOp_iff`, `isFirstOrderOptimalOn_inexactRrmOp`,
  `exactRrmOp_mem_and_isMinOn`, `eq_exactRrmOp_iff`, `isFirstOrderOptimalOn_exactRrmOp`,
  `exactRrmOp_eq_self_iff_isRobustPerformativeStable`.
- `3algorithm.tex` (Theorem 1, lines 170–181) and `6appendix.tex`
  (lines 140–265): `norm_exactRrmOp_sub_le`, `existsUnique_isRobustPerformativeStable`,
  `norm_inexactRrmOp_sub_exactRrmOp_le`, `norm_inexactRrmOp_sub_stable_le`,
  `norm_inexactRrmOp_iterate_sub_stable_le`, `norm_exactRrmOp_iterate_sub_stable_le`,
  `tendsto_exactRrmOp_iterate_stable`.
-/

public section

namespace Papers.arxiv_2602_06730

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology
open Performative (IsEpsilonSensitive IsFirstOrderOptimalOn isEpsilonSensitive_dirac_iff
  isFirstOrderOptimalOn_iff isFirstOrderOptimalOn_of_isMinOn isMinOn_of_isFirstOrderOptimalOn
  norm_integral_grad_sub_le_of_isEpsilonSensitive
  norm_sub_le_of_isFirstOrderOptimalOn_strongConvex)

/-! ### Decoupled-risk continuity and minimizer existence -/

section DecoupledRiskRegularity

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {Θ : Set E} {Ξ : Set F} {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam γ_l : ℝ}
  {l : E → F → ℝ} {lam : E → ℝ}

private lemma continuousOn_robustSurrogate_zeta_rm
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) (lam : E → ℝ) (θ : E) (ξ : F) :
    ContinuousOn (robustSurrogate l lam sqDistCost θ ξ) Ξ := by
  have hfun : robustSurrogate l lam sqDistCost θ ξ =
      (fun ζ ↦ l θ ζ) - (fun _ ↦ lam θ) * fun ζ ↦ sqDistCost ξ ζ :=
    funext fun ζ ↦ by simp only [Pi.sub_apply, Pi.mul_apply, robustSurrogate_apply]
  rw [hfun]
  exact ((hl.continuous.comp (continuous_const.prodMk continuous_id)).sub
    (continuous_const.mul (continuous_sqDistCost.comp (continuous_const.prodMk continuous_id))))
    |>.continuousOn

private lemma continuous_robustSurrogate_prod
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam) :
    Continuous (fun q : E × F × F ↦ robustSurrogate l lam sqDistCost q.1 q.2.1 q.2.2) := by
  have hfun : (fun q : E × F × F ↦ robustSurrogate l lam sqDistCost q.1 q.2.1 q.2.2) =
      ((fun q ↦ l q.1 q.2.2) - (fun q ↦ lam q.1) * fun q ↦ sqDistCost q.2.1 q.2.2) :=
    funext fun q ↦ by simp only [Pi.sub_apply, Pi.mul_apply, robustSurrogate_apply]
  rw [hfun]
  exact (hl.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).sub
    (((isPenaltyRegularOn_iff.mp hlam).1.continuous.comp continuous_fst).mul
      (continuous_sqDistCost.comp continuous_snd))

private lemma continuous_gradient_robustSurrogate_theta_prod
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam) :
    Continuous (fun q : E × F × F ↦
      gradient (fun w ↦ robustSurrogate l lam sqDistCost w q.2.1 q.2.2) q.1) := by
  have heq : (fun q : E × F × F ↦
      gradient (fun w ↦ robustSurrogate l lam sqDistCost w q.2.1 q.2.2) q.1) =
      fun q : E × F × F ↦ gradient (fun w ↦ l w q.2.2) q.1 -
        sqDistCost q.2.1 q.2.2 • gradient lam q.1 :=
    funext fun q ↦ gradient_robustSurrogate_theta hl hlam q.1 q.2.1 q.2.2
  rw [heq]
  exact (hl.continuous_gradient_fst.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).sub
    ((continuous_sqDistCost.comp continuous_snd).smul
      (hlam.continuous_gradient.comp continuous_fst))

/-- Joint continuity of `(θ, ξ) ↦ worstCaseSurrogate l lam sqDistCost Ξ θ ξ` on `E × F` when `Ξ`
is compact, `l` satisfies `IsLossSmoothOn`, and `lam` satisfies `IsPenaltyRegularOn`. -/
theorem continuous_worstCaseSurrogate
    (hΞ : IsCompact Ξ) (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam) :
    Continuous (fun p : E × F ↦ worstCaseSurrogate l lam sqDistCost Ξ p.1 p.2) := by
  have hphi_cont : Continuous (fun q : (E × F) × F ↦
      robustSurrogate l lam sqDistCost q.1.1 q.1.2 q.2) :=
    (continuous_robustSurrogate_prod hl hlam).comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hsup := hΞ.continuous_sSup
    (f := fun (p : E × F) (ζ : F) ↦ robustSurrogate l lam sqDistCost p.1 p.2 ζ) hphi_cont
  have heq : (fun p : E × F ↦
      sSup ((fun ζ ↦ robustSurrogate l lam sqDistCost p.1 p.2 ζ) '' Ξ)) =
      fun p : E × F ↦ worstCaseSurrogate l lam sqDistCost Ξ p.1 p.2 :=
    funext fun p ↦ (worstCaseSurrogate_def l lam sqDistCost Ξ p.1 p.2).symm
  rwa [heq] at hsup

section DecoupledRiskExistence

variable [MeasurableSpace F] [OpensMeasurableSpace F]

/-- Continuity of `x ↦ decoupledRisk l lam sqDistCost Ξ P_hat θ₀ x` on `E` when `Ξ` is compact,
`l` satisfies `IsLossSmoothOn`, `lam` satisfies `IsPenaltyRegularOn`, and
`P_hat θ₀ ∈ supportedProbMeasures Ξ`. -/
theorem continuous_decoupledRisk_snd {P_hat : E → Measure F} {θ₀ : E}
    (hΞ : IsCompact Ξ) (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hP : P_hat θ₀ ∈ supportedProbMeasures Ξ) :
    Continuous (fun x ↦ decoupledRisk l lam sqDistCost Ξ P_hat θ₀ x) := by
  have hprob : IsProbabilityMeasure (P_hat θ₀) :=
    isProbabilityMeasure_of_mem_supportedProbMeasures hP
  have hcont_wc := continuous_worstCaseSurrogate hΞ hl hlam
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [show (fun x ↦ decoupledRisk l lam sqDistCost Ξ P_hat θ₀ x) =
      fun x ↦ ∫ ξ, worstCaseSurrogate l lam sqDistCost Ξ x ξ ∂(P_hat θ₀) from
    funext fun x ↦ decoupledRisk_apply l lam sqDistCost Ξ P_hat θ₀ x]
  have hopen : IsOpen {p : E × F |
      |worstCaseSurrogate l lam sqDistCost Ξ p.1 p.2 -
        worstCaseSurrogate l lam sqDistCost Ξ x₀ p.2| < 1} :=
    isOpen_Iio.preimage
      (hcont_wc.sub (hcont_wc.comp (continuous_const.prodMk continuous_snd))).abs
  have hsub : ({x₀} : Set E) ×ˢ Ξ ⊆ {p : E × F |
      |worstCaseSurrogate l lam sqDistCost Ξ p.1 p.2 -
        worstCaseSurrogate l lam sqDistCost Ξ x₀ p.2| < 1} := by
    rintro ⟨x, ξ⟩ ⟨hx, _⟩
    have hxeq : x = x₀ := mem_singleton_iff.mp hx
    simp [hxeq]
  obtain ⟨u, v, hu, _, hxu, hΞv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hΞ hopen hsub
  refine continuousAt_of_dominated
    (bound := fun ξ ↦ ‖worstCaseSurrogate l lam sqDistCost Ξ x₀ ξ‖ + 1) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x ↦
      (integrable_worstCaseSurrogate_xi hΞ hl hP lam x).aestronglyMeasurable
  · filter_upwards [hu.mem_nhds (singleton_subset_iff.mp hxu)] with x hx
    filter_upwards [ae_mem_of_mem_supportedProbMeasures hP] with ξ hξ
    have hlt : |worstCaseSurrogate l lam sqDistCost Ξ x ξ -
        worstCaseSurrogate l lam sqDistCost Ξ x₀ ξ| < 1 := huv (mk_mem_prod hx (hΞv hξ))
    have htri := abs_sub_abs_le_abs_sub
      (worstCaseSurrogate l lam sqDistCost Ξ x ξ) (worstCaseSurrogate l lam sqDistCost Ξ x₀ ξ)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith [sub_le_iff_le_add.mp htri]
  · exact (integrable_worstCaseSurrogate_xi hΞ hl hP lam x₀).norm.add (integrable_const 1)
  · exact Eventually.of_forall fun ξ ↦
      (hcont_wc.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- **Existence and uniqueness of the decoupled-risk minimizer**: on nonempty closed convex `Θ`
and compact `Ξ`, `decoupledRisk l lam sqDistCost Ξ P_hat θ₀` has a unique minimizer on `Θ`. -/
theorem existsUnique_isMinOn_decoupledRisk_snd {P_hat : E → Measure F} {θ₀ : E}
    (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ))
    (hγ : 0 < γ_l - H_lam * Metric.diam Ξ ^ 2) (hP : P_hat θ₀ ∈ supportedProbMeasures Ξ) :
    ∃! x, x ∈ Θ ∧ IsMinOn (decoupledRisk l lam sqDistCost Ξ P_hat θ₀) Θ x := by
  have hsc := strongConvexOn_decoupledRisk_snd hΘconv hΞ hl hlam hl_sc hP
  have hconc : StrongConcaveOn Θ (γ_l - H_lam * Metric.diam Ξ ^ 2)
      (-decoupledRisk l lam sqDistCost Ξ P_hat θ₀) :=
    Optimization.strongConcaveOn_iff_strongConvexOn_neg.mpr (by simpa only [neg_neg] using hsc)
  obtain ⟨x, ⟨hxΘ, hxmax⟩, huniq⟩ := Optimization.existsUnique_isMaxOn_of_strongConcaveOn hΘne hΘcl
    (continuous_decoupledRisk_snd hΞ hl hlam hP).neg.continuousOn hconc hγ
  have hmin_iff : ∀ y, IsMaxOn (-decoupledRisk l lam sqDistCost Ξ P_hat θ₀) Θ y ↔
      IsMinOn (decoupledRisk l lam sqDistCost Ξ P_hat θ₀) Θ y := fun y ↦ by
    simp only [isMaxOn_iff, isMinOn_iff, Pi.neg_apply, neg_le_neg_iff]
  exact ⟨x, ⟨hxΘ, (hmin_iff x).mp hxmax⟩, fun y hy ↦ huniq y ⟨hy.1, (hmin_iff y).mpr hy.2⟩⟩

end DecoupledRiskExistence

end DecoupledRiskRegularity

/-! ### DR-RRM objectives and operators -/

section RrmDefinitions

/-- The frozen-perturbation DR-RRM objective
$F_\theta^\epsilon(x) = \mathbb{E}_{\xi \sim \hat{P}(\theta)}[\phi(x, \xi, z(\theta, \xi))]$
minimized at each iteration of distributionally robust repeated risk minimization. -/
noncomputable def rrmObj {E F : Type*} [MeasurableSpace F] (l : E → F → ℝ) (lam : E → ℝ)
    (c : F → F → ℝ) (P_hat : E → Measure F) (z : E → F → F) (θ x : E) : ℝ :=
  ∫ ξ, robustSurrogate l lam c x ξ (z θ ξ) ∂(P_hat θ)

/-- Definitional unfolding of `rrmObj`. -/
theorem rrmObj_def {E F : Type*} [MeasurableSpace F] (l : E → F → ℝ) (lam : E → ℝ)
    (c : F → F → ℝ) (P_hat : E → Measure F) (z : E → F → F) (θ x : E) :
    rrmObj l lam c P_hat z θ x = ∫ ξ, robustSurrogate l lam c x ξ (z θ ξ) ∂(P_hat θ) := by rfl

/-- Evaluation of `rrmObj`. -/
@[simp, grind =]
theorem rrmObj_apply {E F : Type*} [MeasurableSpace F] (l : E → F → ℝ) (lam : E → ℝ)
    (c : F → F → ℝ) (P_hat : E → Measure F) (z : E → F → F) (θ x : E) :
    rrmObj l lam c P_hat z θ x = ∫ ξ, robustSurrogate l lam c x ξ (z θ ξ) ∂(P_hat θ) := by rfl

/-- The inexact DR-RRM update operator
$G^\epsilon(\theta) = \arg\min_{x \in \Theta} F_\theta^\epsilon(x)$, selecting a minimizer on
`Θ` of `rrmObj l lam c P_hat z θ`
when one exists and defaulting to `0` otherwise. -/
noncomputable def inexactRrmOp {E F : Type*} [Zero E] [MeasurableSpace F] (Θ : Set E)
    (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (P_hat : E → Measure F)
    (z : E → F → F) (θ : E) : E := by
  classical
  exact if h : ∃ x ∈ Θ, IsMinOn (rrmObj l lam c P_hat z θ) Θ x then h.choose else 0

/-- Definitional unfolding of `inexactRrmOp`. -/
theorem inexactRrmOp_def {E F : Type*} [Zero E] [MeasurableSpace F] (Θ : Set E)
    (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (P_hat : E → Measure F)
    (z : E → F → F) (θ : E) :
    inexactRrmOp Θ l lam c P_hat z θ = by
      classical
      exact if h : ∃ x ∈ Θ, IsMinOn (rrmObj l lam c P_hat z θ) Θ x then h.choose else 0 := by
  rfl

/-- The exact DR-RRM update operator
$G(\theta) = \arg\min_{x \in \Theta} F_\theta(x)$, obtained from
`inexactRrmOp` with the exact adversarial perturbation selector `advPerturbation l lam c Ξ`. -/
noncomputable def exactRrmOp {E F : Type*} [Zero E] [Zero F] [MeasurableSpace F]
    (Θ : Set E) (Ξ : Set F) (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ)
    (P_hat : E → Measure F) (θ : E) : E :=
  inexactRrmOp Θ l lam c P_hat (advPerturbation l lam c Ξ) θ

/-- Definitional unfolding of `exactRrmOp`. -/
theorem exactRrmOp_def {E F : Type*} [Zero E] [Zero F] [MeasurableSpace F]
    (Θ : Set E) (Ξ : Set F) (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ)
    (P_hat : E → Measure F) (θ : E) :
    exactRrmOp Θ Ξ l lam c P_hat θ =
      inexactRrmOp Θ l lam c P_hat (advPerturbation l lam c Ξ) θ := by rfl

private lemma inexactRrmOp_congr_measure {E F : Type*} [Zero E] [MeasurableSpace F]
    {Θ : Set E} {l : E → F → ℝ} {lam : E → ℝ} {c : F → F → ℝ}
    {P₁ P₂ : E → Measure F} {z : E → F → F} {θ : E} (h : P₁ θ = P₂ θ) :
    inexactRrmOp Θ l lam c P₁ z θ = inexactRrmOp Θ l lam c P₂ z θ := by
  classical
  have hrrm : rrmObj l lam c P₁ z θ = rrmObj l lam c P₂ z θ :=
    funext fun x ↦ by simp only [rrmObj_apply, h]
  rw [inexactRrmOp_def, inexactRrmOp_def]
  exact congrArg (fun f : E → ℝ ↦ if h' : ∃ x ∈ Θ, IsMinOn f Θ x then h'.choose else 0) hrrm

end RrmDefinitions

/-! ### Regularity, differentiability, and optimality of `rrmObj`, `inexactRrmOp`,
  and `exactRrmOp` -/

section RrmObjProperties

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [OpensMeasurableSpace F]
  {Θ : Set E} {Ξ : Set F} {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam γ_l ε_tol μ : ℝ}
  {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F} {z : E → F → F}

private lemma advPerturbation_mem_and_aestronglyMeasurable {θ : E}
    (hΞ : IsCompact Ξ) (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hP : P_hat θ ∈ supportedProbMeasures Ξ) (hθ : θ ∈ Θ) :
    (∀ ξ ∈ Ξ, advPerturbation l lam sqDistCost Ξ θ ξ ∈ Ξ) ∧
      AEStronglyMeasurable (advPerturbation l lam sqDistCost Ξ θ) (P_hat θ) := by
  have hΞne : Ξ.Nonempty := nonempty_of_mem_supportedProbMeasures hP
  refine ⟨fun ξ _ ↦ (advPerturbation_mem_and_isMaxOn hΞne hΞ
    (continuousOn_robustSurrogate_zeta_rm hl lam θ ξ)).1, ?_⟩
  have hcont : ContinuousOn (advPerturbation l lam sqDistCost Ξ θ) Ξ := fun ξ hξ ↦
    (ContinuousAt.comp (g := fun p : E × F ↦ advPerturbation l lam sqDistCost Ξ p.1 p.2)
      (f := fun y : F ↦ (θ, y))
      (continuousAt_advPerturbation_prod hΞne hΞ hl hconc hlam hθ hξ)
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  exact (integrable_of_continuousOn_of_mem_supportedProbMeasures hΞ hcont hP).aestronglyMeasurable

private lemma isApproxAdvSelector_advPerturbation
    (hΞ : IsCompact Ξ) (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ) :
    IsApproxAdvSelector Θ Ξ l lam P_hat 0 (advPerturbation l lam sqDistCost Ξ) := by
  refine isApproxAdvSelector_iff.mpr ⟨le_rfl, fun θ hθ ↦ ?_⟩
  obtain ⟨hmem, hmeas⟩ :=
    advPerturbation_mem_and_aestronglyMeasurable hΞ hl hconc hlam (hP θ hθ) hθ
  exact ⟨fun ξ hξ ↦ ⟨hmem ξ hξ, by simp⟩, hmeas⟩

variable [SecondCountableTopology F]

private lemma integrable_gradient_robustSurrogate_of_selector {ν : Measure F} {u : F → F}
    (hΞ : IsCompact Ξ) (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hν : ν ∈ supportedProbMeasures Ξ)
    (hu_mem : ∀ ξ ∈ Ξ, u ξ ∈ Ξ) (hu_meas : AEStronglyMeasurable u ν) (x : E) :
    Integrable (fun ξ ↦ gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ (u ξ)) x) ν :=
  integrable_comp_selector_of_continuous hΞ hν
    ((continuous_gradient_robustSurrogate_theta_prod hl hlam).comp
      (continuous_const.prodMk continuous_id)) hu_mem hu_meas

/-- Bochner integrability of `ξ ↦ robustSurrogate l lam sqDistCost x ξ (z θ ξ)` against
`P_hat θ` under `IsApproxAdvSelector`. -/
theorem integrable_robustSurrogate_of_isApproxAdvSelector {θ : E}
    (hΞ : IsCompact Ξ) (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hP : P_hat θ ∈ supportedProbMeasures Ξ)
    (hz : IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z) (hθ : θ ∈ Θ) (x : E) :
    Integrable (fun ξ ↦ robustSurrogate l lam sqDistCost x ξ (z θ ξ)) (P_hat θ) := by
  have hzθ := (isApproxAdvSelector_iff.mp hz).2 θ hθ
  have hg : Continuous (fun p : F × F ↦ robustSurrogate l lam sqDistCost x p.1 p.2) := by
    have hfun : (fun p : F × F ↦ robustSurrogate l lam sqDistCost x p.1 p.2) =
        ((fun p ↦ l x p.2) - (fun _ ↦ lam x) * fun p ↦ sqDistCost p.1 p.2) :=
      funext fun p ↦ by simp only [Pi.sub_apply, Pi.mul_apply, robustSurrogate_apply]
    rw [hfun]
    exact (hl.continuous.comp (continuous_const.prodMk continuous_snd)).sub
      (continuous_const.mul continuous_sqDistCost)
  exact integrable_comp_selector_of_continuous hΞ hP hg (fun ξ hξ ↦ (hzθ.1 ξ hξ).1) hzθ.2

/-- Continuity of `x ↦ rrmObj l lam sqDistCost P_hat z θ x` on `E` under `IsApproxAdvSelector`. -/
theorem continuous_rrmObj {θ : E}
    (hΞ : IsCompact Ξ) (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hP : P_hat θ ∈ supportedProbMeasures Ξ)
    (hz : IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z) (hθ : θ ∈ Θ) :
    Continuous (rrmObj l lam sqDistCost P_hat z θ) := by
  have hprob : IsProbabilityMeasure (P_hat θ) :=
    isProbabilityMeasure_of_mem_supportedProbMeasures hP
  have hz_mem : ∀ ξ ∈ Ξ, z θ ξ ∈ Ξ :=
    fun ξ hξ ↦ ((isApproxAdvSelector_iff.mp hz).2 θ hθ).1 ξ hξ |>.1
  have hphi_cont := continuous_robustSurrogate_prod hl hlam
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [show rrmObj l lam sqDistCost P_hat z θ =
      fun x ↦ ∫ ξ, robustSurrogate l lam sqDistCost x ξ (z θ ξ) ∂(P_hat θ) from
    funext fun x ↦ rrmObj_apply l lam sqDistCost P_hat z θ x]
  have hopen : IsOpen {q : E × F × F |
      |robustSurrogate l lam sqDistCost q.1 q.2.1 q.2.2 -
        robustSurrogate l lam sqDistCost x₀ q.2.1 q.2.2| < 1} :=
    isOpen_Iio.preimage
      (hphi_cont.sub (hphi_cont.comp (continuous_const.prodMk continuous_snd))).abs
  have hsub : ({x₀} : Set E) ×ˢ (Ξ ×ˢ Ξ) ⊆ {q : E × F × F |
      |robustSurrogate l lam sqDistCost q.1 q.2.1 q.2.2 -
        robustSurrogate l lam sqDistCost x₀ q.2.1 q.2.2| < 1} := by
    rintro ⟨x, ξ, ζ⟩ ⟨hx, _⟩
    have hxeq : x = x₀ := mem_singleton_iff.mp hx
    simp [hxeq]
  obtain ⟨u, v, hu, _, hxu, hΞv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton (hΞ.prod hΞ) hopen hsub
  refine continuousAt_of_dominated
    (bound := fun ξ ↦ ‖robustSurrogate l lam sqDistCost x₀ ξ (z θ ξ)‖ + 1) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x ↦
      (integrable_robustSurrogate_of_isApproxAdvSelector hΞ hl hP hz hθ x).aestronglyMeasurable
  · filter_upwards [hu.mem_nhds (singleton_subset_iff.mp hxu)] with x hx
    filter_upwards [ae_mem_of_mem_supportedProbMeasures hP] with ξ hξ
    have hlt : |robustSurrogate l lam sqDistCost x ξ (z θ ξ) -
        robustSurrogate l lam sqDistCost x₀ ξ (z θ ξ)| < 1 :=
      huv (mk_mem_prod hx (hΞv (mk_mem_prod hξ (hz_mem ξ hξ))))
    have htri := abs_sub_abs_le_abs_sub
      (robustSurrogate l lam sqDistCost x ξ (z θ ξ))
      (robustSurrogate l lam sqDistCost x₀ ξ (z θ ξ))
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith [sub_le_iff_le_add.mp htri]
  · exact (integrable_robustSurrogate_of_isApproxAdvSelector hΞ hl hP hz hθ x₀).norm.add
      (integrable_const 1)
  · exact Eventually.of_forall fun ξ ↦
      (hphi_cont.comp (continuous_id.prodMk (continuous_const (y := (ξ, z θ ξ))))).continuousAt

/-- **Strong convexity of `rrmObj`**: `x ↦ rrmObj l lam sqDistCost P_hat z θ x` is
`(γ_l - H_lam * Metric.diam Ξ ^ 2)`-strongly convex on convex `Θ` under `IsApproxAdvSelector`. -/
theorem strongConvexOn_rrmObj {θ : E}
    (hΘ : Convex ℝ Θ) (hΞ : IsCompact Ξ) (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun x ↦ l x ζ))
    (hP : P_hat θ ∈ supportedProbMeasures Ξ)
    (hz : IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z) (hθ : θ ∈ Θ) :
    StrongConvexOn Θ (γ_l - H_lam * Metric.diam Ξ ^ 2)
      (rrmObj l lam sqDistCost P_hat z θ) := by
  classical
  have hz_mem : ∀ ξ ∈ Ξ, z θ ξ ∈ Ξ :=
    fun ξ hξ ↦ ((isApproxAdvSelector_iff.mp hz).2 θ hθ).1 ξ hξ |>.1
  obtain ⟨ξ₀, hξ₀⟩ := nonempty_of_mem_supportedProbMeasures hP
  have hprob : IsProbabilityMeasure (P_hat θ) :=
    isProbabilityMeasure_of_mem_supportedProbMeasures hP
  let ℓ : E → F → ℝ := fun x ξ ↦
    if ξ ∈ Ξ then robustSurrogate l lam sqDistCost x ξ (z θ ξ)
    else robustSurrogate l lam sqDistCost x ξ₀ ξ₀
  have hℓ_sc : ∀ ξ : F, StrongConvexOn Θ (γ_l - H_lam * Metric.diam Ξ ^ 2) (fun x ↦ ℓ x ξ) := by
    intro ξ; by_cases hξ : ξ ∈ Ξ
    · simpa only [ℓ, hξ, ↓reduceIte] using strongConvexOn_robustSurrogate_theta hΘ hΞ.isBounded
        hlam hξ (hz_mem ξ hξ) (hl_sc (z θ ξ) (hz_mem ξ hξ))
    · simpa only [ℓ, hξ, ↓reduceIte] using
        strongConvexOn_robustSurrogate_theta hΘ hΞ.isBounded hlam hξ₀ hξ₀ (hl_sc ξ₀ hξ₀)
  have hae_eq : ∀ x : E, ℓ x =ᵐ[P_hat θ] fun ξ ↦ robustSurrogate l lam sqDistCost x ξ (z θ ξ) :=
    fun x ↦ (ae_mem_of_mem_supportedProbMeasures hP).mono fun ξ hξ ↦ by simp [ℓ, hξ]
  have hint : ∀ x ∈ Θ, Integrable (ℓ x) (P_hat θ) := fun x _ ↦
    (integrable_robustSurrogate_of_isApproxAdvSelector hΞ hl hP hz hθ x).congr (hae_eq x).symm
  have hsc_int := Performative.strongConvexOn_integral hΘ hℓ_sc hint
  have hcongr : ∀ x : E, ∫ ξ, ℓ x ξ ∂(P_hat θ) = rrmObj l lam sqDistCost P_hat z θ x := fun x ↦ by
    rw [rrmObj_apply]; exact integral_congr_ae (hae_eq x)
  simpa only [funext hcongr] using hsc_int

/-- **Differentiation under the expectation for `rrmObj`**: for every `x : E`,
`rrmObj l lam sqDistCost P_hat z θ` has gradient
`∫ ξ, gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ (z θ ξ)) x ∂(P_hat θ)` at `x`. -/
theorem hasGradientAt_rrmObj {θ : E}
    (hΞ : IsCompact Ξ) (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hP : P_hat θ ∈ supportedProbMeasures Ξ)
    (hz : IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z) (hθ : θ ∈ Θ) (x : E) :
    HasGradientAt (rrmObj l lam sqDistCost P_hat z θ)
      (∫ ξ, gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ (z θ ξ)) x ∂(P_hat θ)) x := by
  have hzθ := (isApproxAdvSelector_iff.mp hz).2 θ hθ
  have hz_mem : ∀ ξ ∈ Ξ, z θ ξ ∈ Ξ := fun ξ hξ ↦ (hzθ.1 ξ hξ).1
  have hprob : IsProbabilityMeasure (P_hat θ) :=
    isProbabilityMeasure_of_mem_supportedProbMeasures hP
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL, hasFDerivAt_iff_isLittleO,
    Asymptotics.isLittleO_iff]
  intro ε hε
  let g : E → F × F → E := fun w p ↦ gradient (fun y ↦ robustSurrogate l lam sqDistCost y p.1 p.2) w
  have hg_cont : Continuous (fun q : E × F × F ↦ g q.1 q.2) :=
    continuous_gradient_robustSurrogate_theta_prod hl hlam
  have hopen : IsOpen {q : E × F × F | ‖g q.1 q.2 - g x q.2‖ < ε} :=
    isOpen_Iio.preimage (hg_cont.sub (hg_cont.comp (continuous_const.prodMk continuous_snd))).norm
  have hsub : ({x} : Set E) ×ˢ (Ξ ×ˢ Ξ) ⊆ {q : E × F × F | ‖g q.1 q.2 - g x q.2‖ < ε} := by
    rintro ⟨w, p⟩ ⟨hw, _⟩
    have hweq : w = x := mem_singleton_iff.mp hw
    simpa [hweq] using hε
  obtain ⟨u, v, hu, _, hxu, hΞv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton (hΞ.prod hΞ) hopen hsub
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hu x (singleton_subset_iff.mp hxu)
  filter_upwards [Metric.ball_mem_nhds x hδpos] with y hy
  have hpt : ∀ ξ ∈ Ξ,
      |robustSurrogate l lam sqDistCost y ξ (z θ ξ) -
        robustSurrogate l lam sqDistCost x ξ (z θ ξ) -
        ⟪gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ (z θ ξ)) x, y - x⟫_ℝ| ≤
        ε * ‖y - x‖ := by
    intro ξ hξ
    let ψ : E → ℝ := fun w ↦
      robustSurrogate l lam sqDistCost w ξ (z θ ξ) - innerSL ℝ (g x (ξ, z θ ξ)) w
    have hψ_deriv : ∀ w ∈ Metric.ball x δ,
        HasFDerivWithinAt ψ (innerSL ℝ (g w (ξ, z θ ξ) - g x (ξ, z θ ξ)))
          (Metric.ball x δ) w := fun w _ ↦ by
      have hg1 : HasGradientAt (fun u ↦ robustSurrogate l lam sqDistCost u ξ (z θ ξ))
          (g w (ξ, z θ ξ)) w := by
        dsimp only [g]
        rw [gradient_robustSurrogate_theta hl hlam w ξ (z θ ξ)]
        exact hasGradientAt_robustSurrogate_theta hl hlam w ξ (z θ ξ)
      have hd := (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp hg1).sub
        ((innerSL ℝ (g x (ξ, z θ ξ))).hasFDerivAt (x := w))
      have hlin : innerSL ℝ (g w (ξ, z θ ξ)) - innerSL ℝ (g x (ξ, z θ ξ)) =
          innerSL ℝ (g w (ξ, z θ ξ) - g x (ξ, z θ ξ)) := by
        ext v; simp only [sub_apply, innerSL_apply_apply, inner_sub_left]
      exact (hlin ▸ hd).hasFDerivWithinAt
    have hψ_bound : ∀ w ∈ Metric.ball x δ,
        ‖innerSL ℝ (g w (ξ, z θ ξ) - g x (ξ, z θ ξ))‖ ≤ ε := fun w hw ↦ by
      rw [innerSL_apply_norm]
      exact (huv (mk_mem_prod (hball hw) (hΞv (mk_mem_prod hξ (hz_mem ξ hξ))))).le
    have hseg := (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hψ_deriv hψ_bound (Metric.mem_ball_self hδpos) hy
    have hdiff : ψ y - ψ x = robustSurrogate l lam sqDistCost y ξ (z θ ξ) -
        robustSurrogate l lam sqDistCost x ξ (z θ ξ) -
        ⟪gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ (z θ ξ)) x, y - x⟫_ℝ := by
      simp only [ψ, g, innerSL_apply_apply]; rw [inner_sub_right]; ring
    rwa [hdiff, Real.norm_eq_abs] at hseg
  have hint_fy := integrable_robustSurrogate_of_isApproxAdvSelector hΞ hl hP hz hθ y
  have hint_fx := integrable_robustSurrogate_of_isApproxAdvSelector hΞ hl hP hz hθ x
  have hint_diff : Integrable (fun ξ ↦ robustSurrogate l lam sqDistCost y ξ (z θ ξ) -
      robustSurrogate l lam sqDistCost x ξ (z θ ξ)) (P_hat θ) := hint_fy.sub hint_fx
  have hint_g := integrable_gradient_robustSurrogate_of_selector hΞ hl hlam hP hz_mem hzθ.2 x
  let L_step : E →L[ℝ] ℝ := (innerSL ℝ).flip (y - x)
  have hint_inner : Integrable
      (fun ξ ↦ ⟪gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ (z θ ξ)) x, y - x⟫_ℝ)
      (P_hat θ) := L_step.integrable_comp hint_g
  have hcomm_inner : ∫ ξ,
      ⟪gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ (z θ ξ)) x, y - x⟫_ℝ ∂(P_hat θ) =
      ⟪∫ ξ, gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ (z θ ξ)) x ∂(P_hat θ),
        y - x⟫_ℝ := L_step.integral_comp_comm hint_g
  rw [rrmObj_apply, rrmObj_apply, innerSL_apply_apply, ← hcomm_inner,
    ← integral_sub hint_fy hint_fx, ← integral_sub hint_diff hint_inner]
  calc
    ‖∫ ξ, (robustSurrogate l lam sqDistCost y ξ (z θ ξ) -
        robustSurrogate l lam sqDistCost x ξ (z θ ξ) -
        ⟪gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ (z θ ξ)) x, y - x⟫_ℝ)
        ∂(P_hat θ)‖
        ≤ ∫ ξ, ‖robustSurrogate l lam sqDistCost y ξ (z θ ξ) -
            robustSurrogate l lam sqDistCost x ξ (z θ ξ) -
            ⟪gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ (z θ ξ)) x, y - x⟫_ℝ‖
            ∂(P_hat θ) := norm_integral_le_integral_norm _
    _ ≤ ∫ _ξ, ε * ‖y - x‖ ∂(P_hat θ) :=
        integral_mono_ae (hint_diff.sub hint_inner).norm (integrable_const _)
          ((ae_mem_of_mem_supportedProbMeasures hP).mono fun ξ hξ ↦
            (Real.norm_eq_abs _).trans_le (hpt ξ hξ))
    _ = ε * ‖y - x‖ := by rw [integral_const, probReal_univ, one_smul]

/-- Evaluation of `gradient (rrmObj l lam sqDistCost P_hat z θ) x` under `IsApproxAdvSelector`. -/
theorem gradient_rrmObj {θ : E}
    (hΞ : IsCompact Ξ) (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hP : P_hat θ ∈ supportedProbMeasures Ξ)
    (hz : IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z) (hθ : θ ∈ Θ) (x : E) :
    gradient (rrmObj l lam sqDistCost P_hat z θ) x =
      ∫ ξ, gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ (z θ ξ)) x ∂(P_hat θ) :=
  (hasGradientAt_rrmObj hΞ hl hlam hP hz hθ x).gradient

/-- **Existence and uniqueness of the inexact DR-RRM minimizer**:
`rrmObj l lam sqDistCost P_hat z θ` admits a unique minimizer on closed convex `Θ`. -/
theorem existsUnique_isMinOn_rrmObj {θ : E}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun x ↦ l x ζ))
    (hγ : 0 < γ_l - H_lam * Metric.diam Ξ ^ 2) (hP : P_hat θ ∈ supportedProbMeasures Ξ)
    (hz : IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z) (hθ : θ ∈ Θ) :
    ∃! x, x ∈ Θ ∧ IsMinOn (rrmObj l lam sqDistCost P_hat z θ) Θ x := by
  have hsc := strongConvexOn_rrmObj hΘconv hΞ hl hlam hl_sc hP hz hθ
  have hconc : StrongConcaveOn Θ (γ_l - H_lam * Metric.diam Ξ ^ 2)
      (-rrmObj l lam sqDistCost P_hat z θ) :=
    Optimization.strongConcaveOn_iff_strongConvexOn_neg.mpr (by simpa only [neg_neg] using hsc)
  obtain ⟨x, ⟨hxΘ, hxmax⟩, huniq⟩ := Optimization.existsUnique_isMaxOn_of_strongConcaveOn ⟨θ, hθ⟩
    hΘcl (continuous_rrmObj hΞ hl hlam hP hz hθ).neg.continuousOn hconc hγ
  have hmin_iff : ∀ y, IsMaxOn (-rrmObj l lam sqDistCost P_hat z θ) Θ y ↔
      IsMinOn (rrmObj l lam sqDistCost P_hat z θ) Θ y := fun y ↦ by
    simp only [isMaxOn_iff, isMinOn_iff, Pi.neg_apply, neg_le_neg_iff]
  exact ⟨x, ⟨hxΘ, (hmin_iff x).mp hxmax⟩, fun y hy ↦ huniq y ⟨hy.1, (hmin_iff y).mpr hy.2⟩⟩

/-- `inexactRrmOp Θ l lam sqDistCost P_hat z θ` lies in `Θ` and minimizes
`rrmObj l lam sqDistCost P_hat z θ` on `Θ`. -/
theorem inexactRrmOp_mem_and_isMinOn {θ : E}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun x ↦ l x ζ))
    (hγ : 0 < γ_l - H_lam * Metric.diam Ξ ^ 2) (hP : P_hat θ ∈ supportedProbMeasures Ξ)
    (hz : IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z) (hθ : θ ∈ Θ) :
    inexactRrmOp Θ l lam sqDistCost P_hat z θ ∈ Θ ∧
      IsMinOn (rrmObj l lam sqDistCost P_hat z θ) Θ
        (inexactRrmOp Θ l lam sqDistCost P_hat z θ) := by
  classical
  obtain ⟨x, hx, _⟩ := existsUnique_isMinOn_rrmObj hΘcl hΘconv hΞ hl hlam hl_sc hγ hP hz hθ
  have hex : ∃ y ∈ Θ, IsMinOn (rrmObj l lam sqDistCost P_hat z θ) Θ y := ⟨x, hx.1, hx.2⟩
  rw [inexactRrmOp_def]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec

/-- Uniqueness characterization of `inexactRrmOp`: `x = inexactRrmOp Θ l lam sqDistCost P_hat z θ`
if and only if `x ∈ Θ` and `x` minimizes `rrmObj l lam sqDistCost P_hat z θ` on `Θ`. -/
theorem eq_inexactRrmOp_iff {θ x : E}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun x ↦ l x ζ))
    (hγ : 0 < γ_l - H_lam * Metric.diam Ξ ^ 2) (hP : P_hat θ ∈ supportedProbMeasures Ξ)
    (hz : IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z) (hθ : θ ∈ Θ) :
    x = inexactRrmOp Θ l lam sqDistCost P_hat z θ ↔
      x ∈ Θ ∧ IsMinOn (rrmObj l lam sqDistCost P_hat z θ) Θ x := by
  have huniq := existsUnique_isMinOn_rrmObj hΘcl hΘconv hΞ hl hlam hl_sc hγ hP hz hθ
  have hex := inexactRrmOp_mem_and_isMinOn hΘcl hΘconv hΞ hl hlam hl_sc hγ hP hz hθ
  exact ⟨fun h ↦ h ▸ hex, fun hx ↦ huniq.unique hx hex⟩

/-- First-order variational optimality of `inexactRrmOp Θ l lam sqDistCost P_hat z θ` on `Θ`. -/
theorem isFirstOrderOptimalOn_inexactRrmOp {θ : E}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun x ↦ l x ζ))
    (hγ : 0 < γ_l - H_lam * Metric.diam Ξ ^ 2) (hP : P_hat θ ∈ supportedProbMeasures Ξ)
    (hz : IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z) (hθ : θ ∈ Θ) :
    IsFirstOrderOptimalOn Θ
      (fun x ↦ ∫ ξ, gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ (z θ ξ)) x ∂(P_hat θ))
      (inexactRrmOp Θ l lam sqDistCost P_hat z θ) := by
  obtain ⟨hx, hmin⟩ := inexactRrmOp_mem_and_isMinOn hΘcl hΘconv hΞ hl hlam hl_sc hγ hP hz hθ
  have hgrad := hasGradientAt_rrmObj hΞ hl hlam hP hz hθ (inexactRrmOp Θ l lam sqDistCost P_hat z θ)
  exact isFirstOrderOptimalOn_of_isMinOn hΘconv hx hmin
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp hgrad)

/-- `exactRrmOp Θ Ξ l lam sqDistCost P_hat θ` lies in `Θ` and minimizes
`rrmObj l lam sqDistCost P_hat (advPerturbation l lam sqDistCost Ξ) θ` on `Θ`. -/
theorem exactRrmOp_mem_and_isMinOn {θ : E}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun x ↦ l x ζ))
    (hγ : 0 < γ_l - H_lam * Metric.diam Ξ ^ 2)
    (hP : P_hat θ ∈ supportedProbMeasures Ξ) (hθ : θ ∈ Θ) :
    exactRrmOp Θ Ξ l lam sqDistCost P_hat θ ∈ Θ ∧
      IsMinOn (rrmObj l lam sqDistCost P_hat (advPerturbation l lam sqDistCost Ξ) θ) Θ
        (exactRrmOp Θ Ξ l lam sqDistCost P_hat θ) := by
  let P_c : E → Measure F := fun _ ↦ P_hat θ
  have hz := isApproxAdvSelector_advPerturbation (P_hat := P_c) hΞ hl hconc hlam (fun _ _ ↦ hP)
  have h := inexactRrmOp_mem_and_isMinOn hΘcl hΘconv hΞ hl hlam hl_sc hγ (P_hat := P_c) hP hz hθ
  rw [exactRrmOp_def, inexactRrmOp_congr_measure (P₁ := P_hat) (P₂ := P_c) rfl]; exact h

/-- Uniqueness characterization of `exactRrmOp`: `x = exactRrmOp Θ Ξ l lam sqDistCost P_hat θ`
if and only if `x ∈ Θ` and `x` minimizes
`rrmObj l lam sqDistCost P_hat (advPerturbation l lam sqDistCost Ξ) θ` on `Θ`. -/
theorem eq_exactRrmOp_iff {θ x : E}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun x ↦ l x ζ))
    (hγ : 0 < γ_l - H_lam * Metric.diam Ξ ^ 2)
    (hP : P_hat θ ∈ supportedProbMeasures Ξ) (hθ : θ ∈ Θ) :
    x = exactRrmOp Θ Ξ l lam sqDistCost P_hat θ ↔
      x ∈ Θ ∧
        IsMinOn (rrmObj l lam sqDistCost P_hat (advPerturbation l lam sqDistCost Ξ) θ) Θ x := by
  let P_c : E → Measure F := fun _ ↦ P_hat θ
  have hz := isApproxAdvSelector_advPerturbation (P_hat := P_c) hΞ hl hconc hlam (fun _ _ ↦ hP)
  have h := eq_inexactRrmOp_iff (x := x) hΘcl hΘconv hΞ hl hlam hl_sc hγ (P_hat := P_c) hP hz hθ
  rw [exactRrmOp_def, inexactRrmOp_congr_measure (P₁ := P_hat) (P₂ := P_c) rfl]; exact h

/-- First-order variational optimality of `exactRrmOp Θ Ξ l lam sqDistCost P_hat θ` on `Θ`. -/
theorem isFirstOrderOptimalOn_exactRrmOp {θ : E}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun x ↦ l x ζ))
    (hγ : 0 < γ_l - H_lam * Metric.diam Ξ ^ 2)
    (hP : P_hat θ ∈ supportedProbMeasures Ξ) (hθ : θ ∈ Θ) :
    IsFirstOrderOptimalOn Θ
      (fun x ↦ ∫ ξ, gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ
        (advPerturbation l lam sqDistCost Ξ θ ξ)) x ∂(P_hat θ))
      (exactRrmOp Θ Ξ l lam sqDistCost P_hat θ) := by
  let P_c : E → Measure F := fun _ ↦ P_hat θ
  have hz := isApproxAdvSelector_advPerturbation (P_hat := P_c) hΞ hl hconc hlam (fun _ _ ↦ hP)
  have h := isFirstOrderOptimalOn_inexactRrmOp hΘcl hΘconv hΞ hl hlam hl_sc hγ (P_hat := P_c)
    hP hz hθ
  rw [exactRrmOp_def, inexactRrmOp_congr_measure (P₁ := P_hat) (P₂ := P_c) rfl]; exact h

/-- **Fixed-point characterization of robust performative stability**: for `θ_s ∈ Θ`,
`exactRrmOp Θ Ξ l lam sqDistCost P_hat θ_s = θ_s` if and only if
`IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s` (`3algorithm.tex`, lines 135–137). -/
theorem exactRrmOp_eq_self_iff_isRobustPerformativeStable {θ_s : E}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun x ↦ l x ζ))
    (hγ : 0 < γ_l - H_lam * Metric.diam Ξ ^ 2)
    (hP : P_hat θ_s ∈ supportedProbMeasures Ξ) (hθ_s : θ_s ∈ Θ) :
    exactRrmOp Θ Ξ l lam sqDistCost P_hat θ_s = θ_s ↔
      IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s := by
  have hΞne : Ξ.Nonempty := nonempty_of_mem_supportedProbMeasures hP
  let P_c : E → Measure F := fun _ ↦ P_hat θ_s
  have hz := isApproxAdvSelector_advPerturbation (P_hat := P_c) hΞ hl hconc hlam (fun _ _ ↦ hP)
  rw [eq_comm, eq_exactRrmOp_iff hΘcl hΘconv hΞ hl hconc hlam hl_sc hγ hP hθ_s,
    isRobustPerformativeStable_iff]
  let g_F : E → E := fun x ↦
    ∫ ξ, gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ
      (advPerturbation l lam sqDistCost Ξ θ_s ξ)) x ∂(P_hat θ_s)
  let g_D : E → E := fun x ↦
    ∫ ξ, gradient (fun w ↦ worstCaseSurrogate l lam sqDistCost Ξ w ξ) x ∂(P_hat θ_s)
  have hgrad_F : HasFDerivAt
      (rrmObj l lam sqDistCost P_hat (advPerturbation l lam sqDistCost Ξ) θ_s)
      (innerSL ℝ (g_F θ_s)) θ_s :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_rrmObj (P_hat := P_c) hΞ hl hlam hP hz hθ_s θ_s)
  have hgrad_D : HasFDerivAt (decoupledRisk l lam sqDistCost Ξ P_hat θ_s)
      (innerSL ℝ (g_D θ_s)) θ_s :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_decoupledRisk_snd hΞ hl hconc hlam hP hθ_s)
  have hg_eq : g_F θ_s = g_D θ_s :=
    integral_congr_ae ((ae_mem_of_mem_supportedProbMeasures hP).mono fun ξ hξ ↦
      (gradient_worstCaseSurrogate_theta hΞne hΞ hl hconc hlam hθ_s hξ).symm)
  have hsc_F : StrongConvexOn Θ (γ_l - H_lam * Metric.diam Ξ ^ 2)
      (rrmObj l lam sqDistCost P_hat (advPerturbation l lam sqDistCost Ξ) θ_s) :=
    strongConvexOn_rrmObj (P_hat := P_c) hΘconv hΞ hl hlam hl_sc hP hz hθ_s
  have hsc_D := strongConvexOn_decoupledRisk_snd hΘconv hΞ hl hlam hl_sc hP
  constructor
  · rintro ⟨_, hmin_F⟩
    refine ⟨hθ_s, isMinOn_of_isFirstOrderOptimalOn hγ.le hsc_D hgrad_D ?_⟩
    have hfo_F := isFirstOrderOptimalOn_of_isMinOn hΘconv hθ_s hmin_F hgrad_F
    exact isFirstOrderOptimalOn_iff.mpr ⟨hθ_s, fun y hy ↦ by
      simpa only [← hg_eq] using (isFirstOrderOptimalOn_iff.mp hfo_F).2 y hy⟩
  · rintro ⟨_, hmin_D⟩
    refine ⟨hθ_s, isMinOn_of_isFirstOrderOptimalOn hγ.le hsc_F hgrad_F ?_⟩
    have hfo_D := isFirstOrderOptimalOn_of_isMinOn hΘconv hθ_s hmin_D hgrad_D
    exact isFirstOrderOptimalOn_iff.mpr ⟨hθ_s, fun y hy ↦ by
      simpa only [hg_eq] using (isFirstOrderOptimalOn_iff.mp hfo_D).2 y hy⟩

end RrmObjProperties

/-! ### Theorem 1: contraction, equilibrium uniqueness, perturbation bound,
  and linear convergence -/

section RrmConvergence

section LipConstants

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {Θ : Set E} {Ξ : Set F} {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam γ_l ε μ : ℝ}
  {l : E → F → ℝ} {lam : E → ℝ}

private lemma phiLipThetaZeta_nonneg
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam) :
    0 ≤ phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ) := by
  obtain ⟨_, _, hL_θζ0, _, _, _, _⟩ := isLossSmoothOn_iff.mp hl
  obtain ⟨_, _, _, hL_lam0, _, _, _, _⟩ := isPenaltyRegularOn_iff.mp hlam
  rw [phiLipThetaZeta_apply]; have := Metric.diam_nonneg (s := Ξ); positivity

private lemma phiLipZetaTheta_nonneg
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam) :
    0 ≤ phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ) := by
  obtain ⟨_, _, _, hL_ζθ0, _, _, _⟩ := isLossSmoothOn_iff.mp hl
  obtain ⟨_, _, _, hL_lam0, _, _, _, _⟩ := isPenaltyRegularOn_iff.mp hlam
  rw [phiLipZetaTheta_apply]; have := Metric.diam_nonneg (s := Ξ); positivity

private lemma surrogateLipThetaXi_nonneg
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam) :
    0 ≤ surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ := by
  obtain ⟨_, _, hL_θζ0, _, _, _, _⟩ := isLossSmoothOn_iff.mp hl
  obtain ⟨_, hlam_min0, hminmax, hL_lam0, _, _, _, _⟩ := isPenaltyRegularOn_iff.mp hlam
  have := hlam_min0.trans hminmax; have := hconc.pos; have := Metric.diam_nonneg (s := Ξ)
  rw [surrogateLipThetaXi_apply]; positivity

private lemma rrmRate_nonneg
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hγ : 0 < γ_l - H_lam * Metric.diam Ξ ^ 2) (hε : 0 ≤ ε) :
    0 ≤ rrmRate (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ) ε
      (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ))
      (phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ)) μ
      (γ_l - H_lam * Metric.diam Ξ ^ 2) := by
  have := surrogateLipThetaXi_nonneg hl hconc hlam
  have := phiLipThetaZeta_nonneg hl hlam
  have := phiLipZetaTheta_nonneg hl hlam
  have := hconc.pos
  rw [rrmRate_apply]; positivity

private lemma norm_gradient_frozenAdv_sub_xi_le
    (hΞne : Ξ.Nonempty) (hΞ : IsCompact Ξ) (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l)
    (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    {x θ' : E} {ξ₁ ξ₂ : F} (hx : x ∈ Θ) (hθ' : θ' ∈ Θ) (hξ₁ : ξ₁ ∈ Ξ) (hξ₂ : ξ₂ ∈ Ξ) :
    ‖gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ₁
        (advPerturbation l lam sqDistCost Ξ θ' ξ₁)) x -
      gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ₂
        (advPerturbation l lam sqDistCost Ξ θ' ξ₂)) x‖ ≤
      surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ * ‖ξ₁ - ξ₂‖ := by
  set u₁ := advPerturbation l lam sqDistCost Ξ θ' ξ₁
  set u₂ := advPerturbation l lam sqDistCost Ξ θ' ξ₂
  have hu₁ :=
    (advPerturbation_mem_and_isMaxOn hΞne hΞ (continuousOn_robustSurrogate_zeta_rm hl lam θ' ξ₁)).1
  have hu₂ :=
    (advPerturbation_mem_and_isMaxOn hΞne hΞ (continuousOn_robustSurrogate_zeta_rm hl lam θ' ξ₂)).1
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ₁ u₁) x)
    (gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ₁ u₂) x)
    (gradient (fun w ↦ robustSurrogate l lam sqDistCost w ξ₂ u₂) x)
  have h1 := (norm_gradient_robustSurrogate_theta_sub_zeta_le hΞ.isBounded hl hlam hx hξ₁ hu₁ hu₂)
    |>.trans (mul_le_mul_of_nonneg_left
      (norm_advPerturbation_sub_xi_le hΞne hΞ hl hconc hlam hθ' hξ₁ hξ₂)
      (phiLipThetaZeta_nonneg hl hlam))
  have h2 := norm_gradient_robustSurrogate_theta_sub_xi_le hΞ.isBounded hl hlam hx hξ₁ hξ₂ hu₂
  have hconst : phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ) *
        (phiLipZetaXi lam_max / μ * ‖ξ₁ - ξ₂‖) +
      phiLipThetaXi L_lam (Metric.diam Ξ) * ‖ξ₁ - ξ₂‖ =
      surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ * ‖ξ₁ - ξ₂‖ := by
    simp only [phiLipThetaZeta_apply, phiLipZetaXi_apply, phiLipThetaXi_apply,
      surrogateLipThetaXi_apply]; ring
  linarith

end LipConstants

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]
  {Θ : Set E} {Ξ : Set F} {L_θθ L_θζ L_ζθ lam_min lam_max L_lam H_lam γ_l ε ε_tol μ : ℝ}
  {l : E → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F} {z : E → F → F}

private lemma affine_contraction_iterate_le {κ C : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hC : 0 ≤ C)
    {u : ℕ → ℝ} (hstep : ∀ n : ℕ, u (n + 1) ≤ κ * u n + C) (t : ℕ) :
    u t ≤ κ ^ t * u 0 + C / (1 - κ) := by
  have h1mκ : 0 < 1 - κ := sub_pos.mpr hκ1
  have haux : ∀ n : ℕ, u n ≤ κ ^ n * u 0 + C / (1 - κ) * (1 - κ ^ n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hle := (hstep n).trans (add_le_add (mul_le_mul_of_nonneg_left ih hκ0) le_rfl)
      have hid : κ * (κ ^ n * u 0 + C / (1 - κ) * (1 - κ ^ n)) + C =
          κ ^ (n + 1) * u 0 + C / (1 - κ) * (1 - κ ^ (n + 1)) := by
        have hne : 1 - κ ≠ 0 := h1mκ.ne'
        field_simp [hne]; ring
      linarith
  have hle1 : C / (1 - κ) * (1 - κ ^ t) ≤ C / (1 - κ) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (sub_le_self 1 (pow_nonneg hκ0 t)) (div_nonneg hC h1mκ.le)
  exact (haux t).trans (add_le_add le_rfl hle1)

/-- **Contraction bound for the exact DR-RRM operator**
(`6appendix.tex`, eq. `eq:gamma Gs difference 2`): for all `θ, θ' ∈ Θ`,
`‖exactRrmOp Θ Ξ l lam sqDistCost P_hat θ - exactRrmOp Θ Ξ l lam sqDistCost P_hat θ'‖ ≤
  rrmRate L_θξ_f ε L_θζ_φ L_ζθ_φ μ γ * ‖θ - θ'‖`. -/
theorem norm_exactRrmOp_sub_le {θ θ' : E}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hD : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ))
    (hγ : 0 < γ_l - H_lam * Metric.diam Ξ ^ 2) (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) :
    ‖exactRrmOp Θ Ξ l lam sqDistCost P_hat θ -
      exactRrmOp Θ Ξ l lam sqDistCost P_hat θ'‖ ≤
      rrmRate (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ) ε
        (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ))
        (phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ)) μ
        (γ_l - H_lam * Metric.diam Ξ ^ 2) * ‖θ - θ'‖ := by
  set γ : ℝ := γ_l - H_lam * Metric.diam Ξ ^ 2
  set L_θξ_f : ℝ := surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ
  set L_θζ_φ : ℝ := phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ)
  set L_ζθ_φ : ℝ := phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ)
  have hPθ := hP θ hθ; have hPθ' := hP θ' hθ'
  have hprobθ : IsProbabilityMeasure (P_hat θ) :=
    isProbabilityMeasure_of_mem_supportedProbMeasures hPθ
  obtain ⟨ξ₀, hξ₀⟩ := nonempty_of_mem_supportedProbMeasures hPθ
  have hΞne : Ξ.Nonempty := ⟨ξ₀, hξ₀⟩
  have hΞconv : Convex ℝ Ξ :=
    (Optimization.strongConcaveOn_iff_strongConvexOn_neg.mp (hconc.strongConcaveOn hθ hξ₀)).1
  have hz_adv := isApproxAdvSelector_advPerturbation hΞ hl hconc hlam hP
  obtain ⟨hmem_θ, hmeas_θ⟩ := advPerturbation_mem_and_aestronglyMeasurable hΞ hl hconc hlam hPθ hθ
  obtain ⟨hmem_θ', _⟩ := advPerturbation_mem_and_aestronglyMeasurable hΞ hl hconc hlam hPθ' hθ'
  set x := exactRrmOp Θ Ξ l lam sqDistCost P_hat θ
  set x' := exactRrmOp Θ Ξ l lam sqDistCost P_hat θ'
  have hx' : x' ∈ Θ :=
    (exactRrmOp_mem_and_isMinOn hΘcl hΘconv hΞ hl hconc hlam hl_sc hγ hPθ' hθ').1
  let g₁ : E → E := fun w ↦ ∫ ξ, gradient (fun y ↦ robustSurrogate l lam sqDistCost y ξ
    (advPerturbation l lam sqDistCost Ξ θ ξ)) w ∂(P_hat θ)
  let g₂ : E → E := fun w ↦ ∫ ξ, gradient (fun y ↦ robustSurrogate l lam sqDistCost y ξ
    (advPerturbation l lam sqDistCost Ξ θ' ξ)) w ∂(P_hat θ')
  have hL_θξ_nn : 0 ≤ L_θξ_f := surrogateLipThetaXi_nonneg hl hconc hlam
  have hL_θζ_nn : 0 ≤ L_θζ_φ := phiLipThetaZeta_nonneg hl hlam
  have hgrad_bound : ‖g₁ x' - g₂ x'‖ ≤ (L_θξ_f * ε + L_θζ_φ * L_ζθ_φ / μ) * ‖θ - θ'‖ := by
    let h_mid : F → E := fun ξ ↦ gradient (fun y ↦ robustSurrogate l lam sqDistCost y ξ
      (advPerturbation l lam sqDistCost Ξ θ' ξ)) x'
    let m : E := ∫ ξ, h_mid ξ ∂(P_hat θ)
    have htri := norm_sub_le_norm_sub_add_norm_sub (g₁ x') m (g₂ x')
    have hterm1 : ‖g₁ x' - m‖ ≤ (L_θζ_φ * L_ζθ_φ / μ) * ‖θ - θ'‖ := by
      have hint₁ :=
        integrable_gradient_robustSurrogate_of_selector hΞ hl hlam hPθ hmem_θ hmeas_θ x'
      have hcont_adv' : ContinuousOn (advPerturbation l lam sqDistCost Ξ θ') Ξ := fun ξ hξ ↦
        (ContinuousAt.comp (g := fun p : E × F ↦ advPerturbation l lam sqDistCost Ξ p.1 p.2)
          (f := fun y : F ↦ (θ', y))
          (continuousAt_advPerturbation_prod hΞne hΞ hl hconc hlam hθ' hξ)
          (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
      have hint_m : Integrable h_mid (P_hat θ) :=
        integrable_gradient_robustSurrogate_of_selector hΞ hl hlam hPθ hmem_θ'
          (integrable_of_continuousOn_of_mem_supportedProbMeasures hΞ hcont_adv'
            hPθ).aestronglyMeasurable x'
      rw [show g₁ x' - m = ∫ ξ, (gradient (fun y ↦ robustSurrogate l lam sqDistCost y ξ
          (advPerturbation l lam sqDistCost Ξ θ ξ)) x' - h_mid ξ) ∂(P_hat θ) from
        (integral_sub hint₁ hint_m).symm]
      calc
        ‖∫ ξ, (gradient (fun y ↦ robustSurrogate l lam sqDistCost y ξ
            (advPerturbation l lam sqDistCost Ξ θ ξ)) x' - h_mid ξ) ∂(P_hat θ)‖
            ≤ ∫ ξ, ‖gradient (fun y ↦ robustSurrogate l lam sqDistCost y ξ
                (advPerturbation l lam sqDistCost Ξ θ ξ)) x' - h_mid ξ‖ ∂(P_hat θ) :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ _ξ, (L_θζ_φ * L_ζθ_φ / μ) * ‖θ - θ'‖ ∂(P_hat θ) := by
          refine integral_mono_ae (hint₁.sub hint_m).norm (integrable_const _) ?_
          filter_upwards [ae_mem_of_mem_supportedProbMeasures hPθ] with ξ hξ
          have hlip := norm_gradient_robustSurrogate_theta_sub_zeta_le hΞ.isBounded hl hlam hx'
            hξ (hmem_θ ξ hξ) (hmem_θ' ξ hξ)
          have hadv := norm_advPerturbation_sub_theta_le hΘconv hΞne hΞ hl hconc hlam hθ hθ' hξ
          exact (hlip.trans (mul_le_mul_of_nonneg_left hadv hL_θζ_nn)).trans_eq (by ring)
        _ = (L_θζ_φ * L_ζθ_φ / μ) * ‖θ - θ'‖ := by rw [integral_const, probReal_univ, one_smul]
    have hterm2 : ‖m - g₂ x'‖ ≤ L_θξ_f * ε * ‖θ - θ'‖ := by
      let g_ext : E → F → E := fun w ξ ↦
        gradient (fun y ↦ robustSurrogate l lam sqDistCost y (projOn Ξ ξ)
          (advPerturbation l lam sqDistCost Ξ θ' (projOn Ξ ξ))) w
      have hg_lip : ∀ ξ₁ ξ₂ : F, ‖g_ext x' ξ₁ - g_ext x' ξ₂‖ ≤ L_θξ_f * dist ξ₁ ξ₂ := by
        intro ξ₁ ξ₂
        have h1 := norm_gradient_frozenAdv_sub_xi_le hΞne hΞ hl hconc hlam hx' hθ'
          (projOn_mem hΞne hΞ.isClosed hΞconv ξ₁) (projOn_mem hΞne hΞ.isClosed hΞconv ξ₂)
        have h2 := norm_projOn_sub_projOn_le hΞne hΞ.isClosed hΞconv ξ₁ ξ₂
        rw [← dist_eq_norm ξ₁ ξ₂] at h2
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hL_θξ_nn)
      have hae_eq₁ : g_ext x' =ᵐ[P_hat θ] h_mid :=
        (ae_mem_of_mem_supportedProbMeasures hPθ).mono fun ξ hξ ↦ by
          simp only [g_ext, h_mid, projOn_eq_self_of_mem hΞne hΞ.isClosed hΞconv hξ]
      have hae_eq₂ : g_ext x' =ᵐ[P_hat θ'] h_mid :=
        (ae_mem_of_mem_supportedProbMeasures hPθ').mono fun ξ hξ ↦ by
          simp only [g_ext, h_mid, projOn_eq_self_of_mem hΞne hΞ.isClosed hΞconv hξ]
      have hcont_hmid : ContinuousOn h_mid Ξ :=
        ((lipschitzOnWith_iff_norm_sub_le (C := Real.toNNReal L_θξ_f)).mpr fun ξ₁ hξ₁ ξ₂ hξ₂ ↦ by
          rw [Real.coe_toNNReal L_θξ_f hL_θξ_nn]
          exact norm_gradient_frozenAdv_sub_xi_le hΞne hΞ hl hconc hlam hx' hθ' hξ₁ hξ₂)
          |>.continuousOn
      have hshift := norm_integral_grad_sub_le_of_isEpsilonSensitive hD hL_θξ_nn hg_lip
        measurable_edist (y₁ := (⟨θ, hθ⟩ : Θ)) (y₂ := (⟨θ', hθ'⟩ : Θ))
        ((integrable_of_continuousOn_of_mem_supportedProbMeasures hΞ hcont_hmid hPθ).congr
          hae_eq₁.symm)
        ((integrable_of_continuousOn_of_mem_supportedProbMeasures hΞ hcont_hmid hPθ').congr
          hae_eq₂.symm)
      have hdist_sub : dist (⟨θ, hθ⟩ : Θ) (⟨θ', hθ'⟩ : Θ) = ‖θ - θ'‖ := by
        rw [Subtype.dist_eq, dist_eq_norm]
      rwa [integral_congr_ae hae_eq₁, integral_congr_ae hae_eq₂, hdist_sub] at hshift
    linarith
  have hmain := norm_sub_le_of_isFirstOrderOptimalOn_strongConvex hγ
    (strongConvexOn_rrmObj hΘconv hΞ hl hlam hl_sc hPθ hz_adv hθ)
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_rrmObj hΞ hl hlam hPθ hz_adv hθ x))
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_rrmObj hΞ hl hlam hPθ hz_adv hθ x'))
    (isFirstOrderOptimalOn_exactRrmOp hΘcl hΘconv hΞ hl hconc hlam hl_sc hγ hPθ hθ)
    (isFirstOrderOptimalOn_exactRrmOp hΘcl hΘconv hΞ hl hconc hlam hl_sc hγ hPθ' hθ')
    hgrad_bound
  have heq : (L_θξ_f * ε + L_θζ_φ * L_ζθ_φ / μ) * ‖θ - θ'‖ / γ =
      rrmRate L_θξ_f ε L_θζ_φ L_ζθ_φ μ γ * ‖θ - θ'‖ := by rw [rrmRate_apply]; ring
  rwa [heq] at hmain

/-- **Existence and uniqueness of a robust performative stable point**: when the DR-RRM
contraction factor `rrmRate L_θξ_f ε L_θζ_φ L_ζθ_φ μ γ < 1` on nonempty closed convex `Θ`, there
exists a unique `θ_s : E` satisfying `IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s`.
-/
theorem existsUnique_isRobustPerformativeStable
    (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hD : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ))
    (hγ : 0 < γ_l - H_lam * Metric.diam Ξ ^ 2)
    (hκ : rrmRate (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ) ε
      (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ)) (phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ)) μ
      (γ_l - H_lam * Metric.diam Ξ ^ 2) < 1) :
    ∃! θ_s, IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s := by
  let T : E → E := exactRrmOp Θ Ξ l lam sqDistCost P_hat
  have hMaps : MapsTo T Θ Θ := fun θ hθ ↦
    (exactRrmOp_mem_and_isMinOn hΘcl hΘconv hΞ hl hconc hlam hl_sc hγ (hP θ hθ) hθ).1
  let T_sub : Θ → Θ := hMaps.restrict T Θ Θ
  have : Nonempty Θ := hΘne.to_subtype
  have : CompleteSpace Θ := hΘcl.isComplete.completeSpace_coe
  set κ : ℝ := rrmRate (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ) ε
    (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ))
    (phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ)) μ (γ_l - H_lam * Metric.diam Ξ ^ 2)
  let K : ℝ≥0 := Real.toNNReal κ
  have hK_eq : (K : ℝ) = κ := Real.coe_toNNReal κ (rrmRate_nonneg hl hconc hlam hγ hD.nonneg)
  have hLip : LipschitzWith K T_sub := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [hK_eq, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact norm_exactRrmOp_sub_le hΘcl hΘconv hΞ hP hD hl hconc hlam hl_sc hγ x.2 y.2
  have hCW : ContractingWith K T_sub := ⟨NNReal.coe_lt_one.mp (hK_eq ▸ hκ), hLip⟩
  let θ_sub : Θ := hCW.fixedPoint T_sub
  have hfix : T θ_sub.1 = θ_sub.1 := Subtype.ext_iff.mp hCW.fixedPoint_isFixedPt
  have hstab := (exactRrmOp_eq_self_iff_isRobustPerformativeStable hΘcl hΘconv hΞ hl hconc hlam
    hl_sc hγ (hP θ_sub.1 θ_sub.2) θ_sub.2).mp hfix
  refine ⟨θ_sub.1, hstab, fun y hy ↦ ?_⟩
  have hyΘ : y ∈ Θ := (isRobustPerformativeStable_iff.mp hy).1
  have hy_sub_fix : Function.IsFixedPt T_sub ⟨y, hyΘ⟩ :=
    Subtype.ext ((exactRrmOp_eq_self_iff_isRobustPerformativeStable hΘcl hΘconv hΞ hl hconc hlam
      hl_sc hγ (hP y hyΘ) hyΘ).mpr hy)
  exact Subtype.ext_iff.mp (hCW.fixedPoint_unique hy_sub_fix)

/-- **One-step inner-maximization error bound (`6appendix.tex`, eq. `eq:G aprox bound`)**:
for any `ε_tol`-approximate adversarial selector `z` and `θ ∈ Θ`,
`‖inexactRrmOp Θ l lam sqDistCost P_hat z θ - exactRrmOp Θ Ξ l lam sqDistCost P_hat θ‖ ≤
  rrmErrorBound L_θζ_φ ε_tol γ`. -/
theorem norm_inexactRrmOp_sub_exactRrmOp_le {θ : E}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ))
    (hγ : 0 < γ_l - H_lam * Metric.diam Ξ ^ 2) (hP : P_hat θ ∈ supportedProbMeasures Ξ)
    (hz : IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z) (hθ : θ ∈ Θ) :
    ‖inexactRrmOp Θ l lam sqDistCost P_hat z θ - exactRrmOp Θ Ξ l lam sqDistCost P_hat θ‖ ≤
      rrmErrorBound (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ)) ε_tol
        (γ_l - H_lam * Metric.diam Ξ ^ 2) := by
  have hprob : IsProbabilityMeasure (P_hat θ) :=
    isProbabilityMeasure_of_mem_supportedProbMeasures hP
  let P_c : E → Measure F := fun _ ↦ P_hat θ
  have hz_adv := isApproxAdvSelector_advPerturbation (P_hat := P_c) hΞ hl hconc hlam (fun _ _ ↦ hP)
  have hzθ := (isApproxAdvSelector_iff.mp hz).2 θ hθ
  obtain ⟨hmem_adv, hmeas_adv⟩ :=
    advPerturbation_mem_and_aestronglyMeasurable hΞ hl hconc hlam hP hθ
  set x := exactRrmOp Θ Ξ l lam sqDistCost P_hat θ
  set x_eps := inexactRrmOp Θ l lam sqDistCost P_hat z θ
  have hx_eps : x_eps ∈ Θ :=
    (inexactRrmOp_mem_and_isMinOn hΘcl hΘconv hΞ hl hlam hl_sc hγ hP hz hθ).1
  let g₁ : E → E := fun w ↦ ∫ ξ, gradient (fun y ↦ robustSurrogate l lam sqDistCost y ξ
    (advPerturbation l lam sqDistCost Ξ θ ξ)) w ∂(P_hat θ)
  let g₂ : E → E := fun w ↦
    ∫ ξ, gradient (fun y ↦ robustSurrogate l lam sqDistCost y ξ (z θ ξ)) w ∂(P_hat θ)
  have hL_nn := phiLipThetaZeta_nonneg hl hlam
  have hint₁ :=
    integrable_gradient_robustSurrogate_of_selector hΞ hl hlam hP hmem_adv hmeas_adv x_eps
  have hint₂ := integrable_gradient_robustSurrogate_of_selector hΞ hl hlam hP
    (fun ξ hξ ↦ (hzθ.1 ξ hξ).1) hzθ.2 x_eps
  have hgrad_err : ‖g₁ x_eps - g₂ x_eps‖ ≤ phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ) * ε_tol := by
    rw [show g₁ x_eps - g₂ x_eps = ∫ ξ, (gradient (fun y ↦ robustSurrogate l lam sqDistCost y ξ
        (advPerturbation l lam sqDistCost Ξ θ ξ)) x_eps -
        gradient (fun y ↦ robustSurrogate l lam sqDistCost y ξ (z θ ξ)) x_eps) ∂(P_hat θ) from
      (integral_sub hint₁ hint₂).symm]
    calc
      ‖∫ ξ, (gradient (fun y ↦ robustSurrogate l lam sqDistCost y ξ
          (advPerturbation l lam sqDistCost Ξ θ ξ)) x_eps -
          gradient (fun y ↦ robustSurrogate l lam sqDistCost y ξ (z θ ξ)) x_eps) ∂(P_hat θ)‖
          ≤ ∫ ξ, ‖gradient (fun y ↦ robustSurrogate l lam sqDistCost y ξ
              (advPerturbation l lam sqDistCost Ξ θ ξ)) x_eps -
              gradient (fun y ↦ robustSurrogate l lam sqDistCost y ξ (z θ ξ)) x_eps‖ ∂(P_hat θ) :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _ξ, phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ) * ε_tol ∂(P_hat θ) := by
        refine integral_mono_ae (hint₁.sub hint₂).norm (integrable_const _) ?_
        filter_upwards [ae_mem_of_mem_supportedProbMeasures hP] with ξ hξ
        have hzξ := hzθ.1 ξ hξ
        have hlip := norm_gradient_robustSurrogate_theta_sub_zeta_le hΞ.isBounded hl hlam hx_eps hξ
          (hmem_adv ξ hξ) hzξ.1
        exact hlip.trans (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hzξ.2) hL_nn)
      _ = phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ) * ε_tol := by
        rw [integral_const, probReal_univ, one_smul]
  have hmain := norm_sub_le_of_isFirstOrderOptimalOn_strongConvex hγ
    (strongConvexOn_rrmObj (P_hat := P_c) hΘconv hΞ hl hlam hl_sc hP hz_adv hθ)
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_rrmObj (P_hat := P_c) hΞ hl hlam hP hz_adv hθ x))
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_rrmObj (P_hat := P_c) hΞ hl hlam hP hz_adv hθ x_eps))
    (isFirstOrderOptimalOn_exactRrmOp hΘcl hΘconv hΞ hl hconc hlam hl_sc hγ hP hθ)
    (isFirstOrderOptimalOn_inexactRrmOp hΘcl hΘconv hΞ hl hlam hl_sc hγ hP hz hθ)
    hgrad_err
  rw [norm_sub_rev, ← rrmErrorBound_apply] at hmain
  exact hmain

/-- **One-step quasi-contraction of inexact DR-RRM toward a robust performative stable point**
(`6appendix.tex`, lines 251–263): for a robust performative stable point `θ_s`, an
`ε_tol`-approximate selector `z`, and `θ ∈ Θ`,
`‖inexactRrmOp Θ l lam sqDistCost P_hat z θ - θ_s‖ ≤
  rrmRate L_θξ_f ε L_θζ_φ L_ζθ_φ μ γ * ‖θ - θ_s‖ + rrmErrorBound L_θζ_φ ε_tol γ`. -/
theorem norm_inexactRrmOp_sub_stable_le {θ θ_s : E}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hD : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ))
    (hγ : 0 < γ_l - H_lam * Metric.diam Ξ ^ 2)
    (hz : IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z)
    (hstab : IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s) (hθ : θ ∈ Θ) :
    ‖inexactRrmOp Θ l lam sqDistCost P_hat z θ - θ_s‖ ≤
      rrmRate (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ) ε
          (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ))
          (phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ)) μ
          (γ_l - H_lam * Metric.diam Ξ ^ 2) * ‖θ - θ_s‖ +
        rrmErrorBound (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ)) ε_tol
          (γ_l - H_lam * Metric.diam Ξ ^ 2) := by
  have hθ_s : θ_s ∈ Θ := (isRobustPerformativeStable_iff.mp hstab).1
  have hfix : exactRrmOp Θ Ξ l lam sqDistCost P_hat θ_s = θ_s :=
    (exactRrmOp_eq_self_iff_isRobustPerformativeStable hΘcl hΘconv hΞ hl hconc hlam hl_sc hγ
      (hP θ_s hθ_s) hθ_s).mpr hstab
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (inexactRrmOp Θ l lam sqDistCost P_hat z θ) (exactRrmOp Θ Ξ l lam sqDistCost P_hat θ) θ_s
  have herr := norm_inexactRrmOp_sub_exactRrmOp_le hΘcl hΘconv hΞ hl hconc hlam hl_sc hγ
    (hP θ hθ) hz hθ
  have hcontr := norm_exactRrmOp_sub_le hΘcl hΘconv hΞ hP hD hl hconc hlam hl_sc hγ hθ hθ_s
  rw [hfix] at hcontr; linarith

/-- **Linear convergence to a neighborhood for inexact DR-RRM**: when `rrmRate < 1`, for any
`ε_tol`-approximate selector `z`, robust performative stable point `θ_s`, and `θ₀ ∈ Θ`, the
iterates `θ_t = (inexactRrmOp Θ l lam sqDistCost P_hat z)^[t] θ₀` stay in `Θ` and satisfy
`‖θ_t - θ_s‖ ≤ κ_rm ^ t * ‖θ₀ - θ_s‖ + L_θζ_φ * ε_tol / (γ * (1 - κ_rm))`. -/
theorem norm_inexactRrmOp_iterate_sub_stable_le {θ₀ θ_s : E}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hD : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ))
    (hγ : 0 < γ_l - H_lam * Metric.diam Ξ ^ 2)
    (hκ : rrmRate (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ) ε
      (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ)) (phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ)) μ
      (γ_l - H_lam * Metric.diam Ξ ^ 2) < 1)
    (hz : IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z)
    (hstab : IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s) (hθ₀ : θ₀ ∈ Θ) :
    ∀ t : ℕ, (inexactRrmOp Θ l lam sqDistCost P_hat z)^[t] θ₀ ∈ Θ ∧
      ‖(inexactRrmOp Θ l lam sqDistCost P_hat z)^[t] θ₀ - θ_s‖ ≤
        rrmRate (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ) ε
            (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ))
            (phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ)) μ
            (γ_l - H_lam * Metric.diam Ξ ^ 2) ^ t * ‖θ₀ - θ_s‖ +
          rrmErrorBound (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ)) ε_tol
            (γ_l - H_lam * Metric.diam Ξ ^ 2) /
            (1 - rrmRate (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ) ε
              (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ))
              (phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ)) μ
              (γ_l - H_lam * Metric.diam Ξ ^ 2)) := by
  set κ : ℝ := rrmRate (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ) ε
    (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ))
    (phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ)) μ (γ_l - H_lam * Metric.diam Ξ ^ 2)
  set C : ℝ := rrmErrorBound (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ)) ε_tol
    (γ_l - H_lam * Metric.diam Ξ ^ 2)
  have hmem : ∀ t : ℕ, (inexactRrmOp Θ l lam sqDistCost P_hat z)^[t] θ₀ ∈ Θ := fun t ↦ by
    induction t with
    | zero => exact hθ₀
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact (inexactRrmOp_mem_and_isMinOn hΘcl hΘconv hΞ hl hlam hl_sc hγ (hP _ ih) hz ih).1
  have hC0 : 0 ≤ C := by
    have := phiLipThetaZeta_nonneg hl hlam; have := (isApproxAdvSelector_iff.mp hz).1
    rw [show C = rrmErrorBound _ _ _ from rfl, rrmErrorBound_apply]; positivity
  have hstep : ∀ n : ℕ, ‖(inexactRrmOp Θ l lam sqDistCost P_hat z)^[n + 1] θ₀ - θ_s‖ ≤
      κ * ‖(inexactRrmOp Θ l lam sqDistCost P_hat z)^[n] θ₀ - θ_s‖ + C := fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact norm_inexactRrmOp_sub_stable_le hΘcl hΘconv hΞ hP hD hl hconc hlam hl_sc hγ hz hstab
      (hmem n)
  exact fun t ↦ ⟨hmem t, affine_contraction_iterate_le
    (u := fun n ↦ ‖(inexactRrmOp Θ l lam sqDistCost P_hat z)^[n] θ₀ - θ_s‖)
    (rrmRate_nonneg hl hconc hlam hγ hD.nonneg) hκ hC0 hstep t⟩

/-- **Geometric decay bound for exact DR-RRM**: for a robust performative stable point `θ_s` and
initial parameter `θ₀ ∈ Θ`, the exact DR-RRM iterates satisfy
`‖(exactRrmOp Θ Ξ l lam sqDistCost P_hat)^[t] θ₀ - θ_s‖ ≤ κ_rm ^ t * ‖θ₀ - θ_s‖` for all `t : ℕ`.
-/
theorem norm_exactRrmOp_iterate_sub_stable_le {θ₀ θ_s : E}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hD : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ))
    (hγ : 0 < γ_l - H_lam * Metric.diam Ξ ^ 2)
    (hstab : IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s) (hθ₀ : θ₀ ∈ Θ) :
    ∀ t : ℕ,
      ‖(exactRrmOp Θ Ξ l lam sqDistCost P_hat)^[t] θ₀ - θ_s‖ ≤
        rrmRate (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ) ε
          (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ))
          (phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ)) μ
          (γ_l - H_lam * Metric.diam Ξ ^ 2) ^ t * ‖θ₀ - θ_s‖ := by
  set κ : ℝ := rrmRate (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ) ε
    (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ))
    (phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ)) μ (γ_l - H_lam * Metric.diam Ξ ^ 2)
  have hθ_s : θ_s ∈ Θ := (isRobustPerformativeStable_iff.mp hstab).1
  have hfix : exactRrmOp Θ Ξ l lam sqDistCost P_hat θ_s = θ_s :=
    (exactRrmOp_eq_self_iff_isRobustPerformativeStable hΘcl hΘconv hΞ hl hconc hlam hl_sc hγ
      (hP θ_s hθ_s) hθ_s).mpr hstab
  have hmem : ∀ t : ℕ, (exactRrmOp Θ Ξ l lam sqDistCost P_hat)^[t] θ₀ ∈ Θ := fun t ↦ by
    induction t with
    | zero => exact hθ₀
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact (exactRrmOp_mem_and_isMinOn hΘcl hΘconv hΞ hl hconc hlam hl_sc hγ (hP _ ih) ih).1
  have hκ0 : 0 ≤ κ := rrmRate_nonneg hl hconc hlam hγ hD.nonneg
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hstep : ‖exactRrmOp Θ Ξ l lam sqDistCost P_hat
        ((exactRrmOp Θ Ξ l lam sqDistCost P_hat)^[t] θ₀) - θ_s‖ ≤
        κ * ‖(exactRrmOp Θ Ξ l lam sqDistCost P_hat)^[t] θ₀ - θ_s‖ := by
      simpa only [hfix] using
        norm_exactRrmOp_sub_le hΘcl hΘconv hΞ hP hD hl hconc hlam hl_sc hγ (hmem t) hθ_s
    exact (hstep.trans (mul_le_mul_of_nonneg_left ih hκ0)).trans_eq (by rw [pow_succ']; ring)

/-- **Linear convergence of exact DR-RRM to the unique stable point**: when `rrmRate < 1`, the
iterates `(exactRrmOp Θ Ξ l lam sqDistCost P_hat)^[t] θ₀` started at any `θ₀ ∈ Θ` converge to
`θ_s`. -/
theorem tendsto_exactRrmOp_iterate_stable {θ₀ θ_s : E}
    (hΘcl : IsClosed Θ) (hΘconv : Convex ℝ Θ) (hΞ : IsCompact Ξ)
    (hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hD : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε)
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) (hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost μ)
    (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam)
    (hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ γ_l (fun θ ↦ l θ ζ))
    (hγ : 0 < γ_l - H_lam * Metric.diam Ξ ^ 2)
    (hκ : rrmRate (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ) ε
      (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ)) (phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ)) μ
      (γ_l - H_lam * Metric.diam Ξ ^ 2) < 1)
    (hstab : IsRobustPerformativeStable Θ Ξ l lam sqDistCost P_hat θ_s) (hθ₀ : θ₀ ∈ Θ) :
    Tendsto (fun t : ℕ ↦ (exactRrmOp Θ Ξ l lam sqDistCost P_hat)^[t] θ₀) atTop (𝓝 θ_s) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set κ : ℝ := rrmRate (surrogateLipThetaXi lam_max L_θζ L_lam (Metric.diam Ξ) μ) ε
    (phiLipThetaZeta L_θζ L_lam (Metric.diam Ξ))
    (phiLipZetaTheta L_ζθ L_lam (Metric.diam Ξ)) μ (γ_l - H_lam * Metric.diam Ξ ^ 2)
  have hrhs : Tendsto (fun t : ℕ ↦ κ ^ t * ‖θ₀ - θ_s‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (rrmRate_nonneg hl hconc hlam hγ hD.nonneg) hκ).mul
        tendsto_const_nhds
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall (norm_exactRrmOp_iterate_sub_stable_le hΘcl hΘconv hΞ hP hD hl
      hconc hlam hl_sc hγ hstab hθ₀)) hrhs

end RrmConvergence

/-! ### Joint non-vacuity and strict inexactness witness -/

section InexactRrmWitness

/-- **Joint non-vacuity and strict inexactness witness**: on `Θ = Ξ = Set.Icc (-1 : ℝ) 1`, the
strongly convex loss `l θ ζ = (1 / 2) * θ ^ 2 + (1 / 2) * θ * ζ`, unit penalty `lam _ = 1`, and
non-constant distribution map `P_hat θ = Measure.dirac ((1 / 8) * θ)` satisfy every standing
regularity hypothesis for DR-RRM with sensitivity `ε = 1 / 8 > 0` and contraction factor
`rrmRate = 3 / 16 < 1`, while an explicit `1 / 4`-approximate selector `z` yields
`inexactRrmOp ... z ≠ exactRrmOp ...` and is not `0`-approximate. -/
theorem exists_strict_inexactRrmOp_witness :
    ∃ (Θ Ξ : Set ℝ) (l : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (P_hat : ℝ → Measure ℝ)
      (z : ℝ → ℝ → ℝ) (ε ε_tol : ℝ),
      Θ.Nonempty ∧ IsClosed Θ ∧ Convex ℝ Θ ∧
      Ξ.Nonempty ∧ IsCompact Ξ ∧ Convex ℝ Ξ ∧
      (∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ) ∧
      0 < ε ∧ IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) ε ∧
      (∃ θ₁ ∈ Θ, ∃ θ₂ ∈ Θ, P_hat θ₁ ≠ P_hat θ₂) ∧
      IsLossSmoothOn Θ Ξ 1 (1 / 2) (1 / 2) l ∧
      IsSurrogateConcaveOn Θ Ξ l lam sqDistCost 2 ∧
      IsPenaltyRegularOn Θ 1 1 0 0 lam ∧
      (∀ ζ ∈ Ξ, StrongConvexOn Θ 1 (fun θ ↦ l θ ζ)) ∧
      0 < (1 : ℝ) - 0 * Metric.diam Ξ ^ 2 ∧
      rrmRate (surrogateLipThetaXi 1 (1 / 2) 0 (Metric.diam Ξ) 2) ε
        (phiLipThetaZeta (1 / 2) 0 (Metric.diam Ξ))
        (phiLipZetaTheta (1 / 2) 0 (Metric.diam Ξ)) 2
        ((1 : ℝ) - 0 * Metric.diam Ξ ^ 2) < 1 ∧
      0 < ε_tol ∧
      IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z ∧
      inexactRrmOp Θ l lam sqDistCost P_hat z ≠ exactRrmOp Θ Ξ l lam sqDistCost P_hat ∧
      ¬ IsApproxAdvSelector Θ Ξ l lam P_hat 0 z := by
  classical
  let Θ : Set ℝ := Icc (-1) 1
  let Ξ : Set ℝ := Icc (-1) 1
  let l : ℝ → ℝ → ℝ := fun θ ζ ↦ (1 / 2 : ℝ) * θ ^ 2 + (1 / 2 : ℝ) * θ * ζ
  let lam : ℝ → ℝ := fun _ ↦ 1
  let P_hat : ℝ → Measure ℝ := fun θ ↦ Measure.dirac ((1 / 8 : ℝ) * θ)
  let z : ℝ → ℝ → ℝ := fun θ ξ ↦
    if θ = 0 ∧ ξ = 0 then (1 / 4 : ℝ) else advPerturbation l lam sqDistCost Ξ θ ξ
  have hΘne : Θ.Nonempty := ⟨0, by norm_num [Θ]⟩
  have hΘcl : IsClosed Θ := isClosed_Icc
  have hΘconv : Convex ℝ Θ := convex_Icc (-1) 1
  have hΞne : Ξ.Nonempty := ⟨0, by norm_num [Ξ]⟩
  have hΞ : IsCompact Ξ := isCompact_Icc
  have hΞconv : Convex ℝ Ξ := convex_Icc (-1) 1
  have hP : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ := fun θ hθ ↦
    dirac_mem_supportedProbMeasures measurableSet_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hD : IsEpsilonSensitive (fun θ : Θ ↦ P_hat θ) (1 / 8) := by
    rw [show (fun θ : Θ ↦ P_hat θ) = fun θ : Θ ↦ Measure.dirac ((1 / 8 : ℝ) * θ.1) from rfl,
      isEpsilonSensitive_dirac_iff]
    refine ⟨by norm_num, fun θ₁ θ₂ ↦ ?_⟩
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  have hP_nonconst : ∃ θ₁ ∈ Θ, ∃ θ₂ ∈ Θ, P_hat θ₁ ≠ P_hat θ₂ := by
    refine ⟨0, by norm_num [Θ], 1, by norm_num [Θ], fun heq ↦ ?_⟩
    have h0 : P_hat 0 {0} = P_hat 1 {0} := congrArg (fun μ : Measure ℝ ↦ μ {0}) heq
    simp [P_hat] at h0
  have hgrad_l_fst : ∀ θ ζ : ℝ, gradient (fun x ↦ l x ζ) θ = θ + (1 / 2 : ℝ) * ζ := fun θ ζ ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ l x ζ) (θ + (1 / 2 : ℝ) * ζ) θ := by
      convert ((hasDerivAt_pow 2 θ).const_mul (1 / 2 : ℝ)).add
        (((hasDerivAt_id θ).const_mul (1 / 2 : ℝ)).mul_const ζ) using 1
      · funext x; simp [l]
      · ring
    simpa using hd.hasGradientAt.gradient
  have hgrad_l_snd : ∀ θ ζ : ℝ, gradient (fun w ↦ l θ w) ζ = (1 / 2 : ℝ) * θ := fun θ ζ ↦ by
    have hd : HasDerivAt (fun w : ℝ ↦ l θ w) ((1 / 2 : ℝ) * θ) ζ := by
      convert (hasDerivAt_const ζ ((1 / 2 : ℝ) * θ ^ 2)).add
        ((hasDerivAt_id ζ).const_mul ((1 / 2 : ℝ) * θ)) using 1
      · funext w; simp [l]
      · ring
    simpa using hd.hasGradientAt.gradient
  have hgrad_lam : ∀ θ : ℝ, gradient lam θ = 0 := fun θ ↦
    (hasDerivAt_const θ (1 : ℝ)).hasGradientAt.gradient
  have hl : IsLossSmoothOn Θ Ξ 1 (1 / 2) (1 / 2) l := by
    rw [isLossSmoothOn_iff]
    refine ⟨(contDiff_const.mul (contDiff_fst.pow 2)).add
      ((contDiff_const.mul contDiff_fst).mul contDiff_snd), zero_le_one, by norm_num, by norm_num,
      fun θ _ θ' _ ζ _ ↦ by rw [hgrad_l_fst, hgrad_l_fst]; simp [add_sub_add_right_eq_sub],
      fun θ _ ζ _ ζ' _ ↦ by
        rw [hgrad_l_fst, hgrad_l_fst, add_sub_add_left_eq_sub, ← mul_sub, norm_mul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)],
      fun θ _ θ' _ ζ _ ↦ by
        rw [hgrad_l_snd, hgrad_l_snd, ← mul_sub, norm_mul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]⟩
  have hlam : IsPenaltyRegularOn Θ 1 1 0 0 lam :=
    isPenaltyRegularOn_iff.mpr ⟨contDiff_const, zero_le_one, le_rfl, le_rfl, le_rfl,
      fun _ _ ↦ ⟨le_rfl, le_rfl⟩, fun θ _ ↦ by simp [hgrad_lam], fun θ _ θ' _ ↦ by simp [hgrad_lam]⟩
  have hloss_conc : IsLossConcaveOn Θ Ξ l := isLossConcaveOn_iff.mpr fun θ _ ↦
    ⟨hΞconv, fun x _ y _ a b _ _ hab ↦ by simp only [l, smul_eq_mul]; nlinarith⟩
  have hconc : IsSurrogateConcaveOn Θ Ξ l lam sqDistCost 2 := by
    simpa only [mul_one] using
      isSurrogateConcaveOn_of_isLossConcaveOn hΞconv hloss_conc hlam zero_lt_one
  have hl_sc : ∀ ζ ∈ Ξ, StrongConvexOn Θ 1 (fun θ ↦ l θ ζ) := fun ζ _ ↦
    ⟨hΘconv, fun x _ y _ a b _ _ hab ↦ by
      simp only [l, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      rw [show b = 1 - a by linarith]; ring_nf; exact le_rfl⟩
  have hadv0 : advPerturbation l lam sqDistCost Ξ 0 0 = 0 := Eq.symm <|
    (eq_advPerturbation_of_unique (ζ := (0 : ℝ))
      (existsUnique_isMaxOn_robustSurrogate hΞne hΞ hl hconc (by norm_num [Θ])
        (by norm_num [Ξ]))).mpr ⟨by norm_num [Ξ], isMaxOn_iff.mpr fun ζ _ ↦ by
          simp only [robustSurrogate_apply, sqDistCost_apply, l, lam, Real.norm_eq_abs, sq_abs,
            zero_sub, neg_sq]; nlinarith [sq_nonneg ζ]⟩
  have hz : IsApproxAdvSelector Θ Ξ l lam P_hat (1 / 4) z := by
    refine isApproxAdvSelector_iff.mpr ⟨by norm_num, fun θ _ ↦ ⟨fun ξ _ ↦ ?_,
      (integrable_dirac (a := (1 / 8 : ℝ) * θ) (f := z θ) eNorm_lt_top).aestronglyMeasurable⟩⟩
    by_cases h0 : θ = 0 ∧ ξ = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp only [z, and_self, ↓reduceIte, hadv0, sub_zero, Real.norm_eq_abs]; norm_num [Ξ]
    · have hadv := advPerturbation_mem_and_isMaxOn hΞne hΞ
        (continuousOn_robustSurrogate_zeta_rm hl lam θ ξ)
      simp only [z, h0, ↓reduceIte, sub_self, norm_zero]; exact ⟨hadv.1, by norm_num⟩
  have hexact0 : exactRrmOp Θ Ξ l lam sqDistCost P_hat 0 = 0 := Eq.symm <|
    (eq_exactRrmOp_iff hΘcl hΘconv hΞ hl hconc hlam hl_sc (by norm_num)
      (hP 0 (by norm_num [Θ])) (by norm_num [Θ])).mpr ⟨by norm_num [Θ], isMinOn_iff.mpr fun x _ ↦ by
        simp only [rrmObj_apply, P_hat, mul_zero, integral_dirac, hadv0, robustSurrogate_apply,
          sqDistCost_self, l, lam]; nlinarith [sq_nonneg x]⟩
  have hinexact0 : inexactRrmOp Θ l lam sqDistCost P_hat z 0 = -(1 / 8 : ℝ) := Eq.symm <|
    (eq_inexactRrmOp_iff hΘcl hΘconv hΞ hl hlam hl_sc (by norm_num)
      (hP 0 (by norm_num [Θ])) hz (by norm_num [Θ])).mpr ⟨by norm_num [Θ],
        isMinOn_iff.mpr fun x _ ↦ by
          simp only [rrmObj_apply, P_hat, mul_zero, integral_dirac, z, and_self, ↓reduceIte,
            robustSurrogate_apply, sqDistCost_apply, l, lam, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (x + 1 / 8)]⟩
  refine ⟨Θ, Ξ, l, lam, P_hat, z, 1 / 8, 1 / 4, hΘne, hΘcl, hΘconv, hΞne, hΞ, hΞconv, hP,
    by norm_num, hD, hP_nonconst, hl, hconc, hlam, hl_sc, by norm_num, ?_, by norm_num, hz, ?_, ?_⟩
  · simp only [rrmRate_apply, surrogateLipThetaXi_apply, phiLipThetaZeta_apply,
      phiLipZetaTheta_apply]; norm_num
  · intro heq; have h0 := congrFun heq 0; rw [hinexact0, hexact0] at h0; norm_num at h0
  · intro h0
    have hle := (((isApproxAdvSelector_iff.mp h0).2 0 (by norm_num [Θ])).1 0 (by norm_num [Ξ])).2
    simp only [z, and_self, ↓reduceIte, hadv0, sub_zero, Real.norm_eq_abs] at hle; norm_num at hle

end InexactRrmWitness

end Papers.arxiv_2602_06730
