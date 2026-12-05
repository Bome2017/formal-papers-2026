module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvo, Daniel Russo, Yash Kanoria,
   "Policy Optimization in Hybrid Discrete-Continuous Action Spaces via Mixed Gradients",
   arXiv:2605.14297 (v1), https://arxiv.org/abs/2605.14297. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14297.StochasticGradient

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Score-Function Policy Gradients and Stochastic Regularity (Appendix B.4)

Defines the log-density scores (`sfLogScorePhi`, `sfLogScoreKappa`, `sfJointLogScore`), the
additive log-score decomposition `sfJointLogScore_eq`, the expected score-function policy gradient
formula `sfPolicyGrad` (`\label{eq:sf-gradient}`), and local parameter-neighborhood regularity
`HasStochasticSFRegularity` with single-step almost-everywhere and everywhere-differentiable
constructors for Appendix B.4 (`\label{appendix:sf-estimator}`, lines 1424--1456) of Alvo, Russo,
and Kanoria (`arXiv:2605.14297v1`).

## Main declarations

- `Papers.«arxiv-2605.14297».sfLogScorePhi`,
  `Papers.«arxiv-2605.14297».sfLogScoreKappa`,
  `Papers.«arxiv-2605.14297».sfJointLogScore`,
  `Papers.«arxiv-2605.14297».sfJointLogScore_eq`: log-density scores.
- `Papers.«arxiv-2605.14297».sfPolicyGradPhi`,
  `Papers.«arxiv-2605.14297».sfPolicyGradKappa`,
  `Papers.«arxiv-2605.14297».sfPolicyGrad`: score-function policy gradient estimators.
- `Papers.«arxiv-2605.14297».HasStochasticSFRegularity`,
  `Papers.«arxiv-2605.14297».HasStochasticSFRegularity.of_measurable_ae`,
  `Papers.«arxiv-2605.14297».HasStochasticSFRegularity.of_differentiable`: stochastic policy
  regularity and constructors.

## Source correspondence

Corresponds to `neurips_2026.tex` (`arXiv:2605.14297v1`):
Appendix B.4 (`\label{appendix:sf-estimator}`, `\label{eq:sf-gradient}`, lines 1424--1456).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_14297

open Filter Function InnerProductSpace MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology ENNReal NNReal Papers.arxiv_2605_14297

private abbrev SpgSt (dS : ℕ) := EuclideanSpace ℝ (Fin dS)
private abbrev SpgZ (p : ℕ) (X Ξ : Type*) := (X × EuclideanSpace ℝ (Fin p)) × Ξ

/-! ### 1. Log-Scores and Policy Gradient Formulas (`eq:sf-gradient`) -/

section Scores
variable {Φ K : Type*} {dS p : ℕ} {X : Type*} [Fintype X]

section PhiScore
variable [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
  (P : ParamStochasticHybridPolicy Φ K dS p X) (φ : Φ) (s : EuclideanSpace ℝ (Fin dS))
  (a : X × EuclideanSpace ℝ (Fin p))

/-- Discrete log-probability score $\nabla_\phi \log \pi^{\mathcal{X}}_\phi(x \mid s)$. -/
def sfLogScorePhi : Φ := gradient (fun φ' ↦ Real.log ((P.disc φ').prob s a.1)) φ

lemma sfLogScorePhi_def :
    sfLogScorePhi P φ s a = gradient (fun φ' ↦ Real.log ((P.disc φ').prob s a.1)) φ := by rfl

@[simp] lemma sfLogScorePhi_apply :
    sfLogScorePhi P φ s a = gradient (fun φ' ↦ Real.log ((P.disc φ').prob s a.1)) φ := by rfl
end PhiScore

section KappaScore
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  (P : ParamStochasticHybridPolicy Φ K dS p X) (κ : K) (s : EuclideanSpace ℝ (Fin dS))
  (a : X × EuclideanSpace ℝ (Fin p))

/-- Continuous log-density score $\nabla_\kappa \log p_\kappa(b \mid s, x)$. -/
def sfLogScoreKappa : K := gradient (fun κ' ↦ Real.log ((P.cont κ').density s a.1 a.2)) κ

lemma sfLogScoreKappa_def :
    sfLogScoreKappa P κ s a = gradient (fun κ' ↦ Real.log ((P.cont κ').density s a.1 a.2)) κ := by
  rfl

@[simp] lemma sfLogScoreKappa_apply :
    sfLogScoreKappa P κ s a = gradient (fun κ' ↦ Real.log ((P.cont κ').density s a.1 a.2)) κ := by
  rfl
end KappaScore

section JointScore
variable [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  (P : ParamStochasticHybridPolicy Φ K dS p X) (θ : WithLp 2 (Φ × K))
  (s : EuclideanSpace ℝ (Fin dS)) (a : X × EuclideanSpace ℝ (Fin p))

/-- Joint log-density score $\nabla_\theta \log \pi_\theta((x, b) \mid s)$
(`\label{eq:sf-gradient}`). -/
def sfJointLogScore : WithLp 2 (Φ × K) :=
  gradient (fun z' : WithLp 2 (Φ × K) ↦ Real.log (stochasticJointDensity P (WithLp.ofLp z') s a)) θ

lemma sfJointLogScore_def : sfJointLogScore P θ s a =
    gradient (fun z' : WithLp 2 (Φ × K) ↦
      Real.log (stochasticJointDensity P (WithLp.ofLp z') s a)) θ := by rfl

@[simp] lemma sfJointLogScore_apply : sfJointLogScore P θ s a =
    gradient (fun z' : WithLp 2 (Φ × K) ↦
      Real.log (stochasticJointDensity P (WithLp.ofLp z') s a)) θ := by rfl

/-- Additive decomposition of the joint log-density score:
$\nabla_\theta \log \pi_\theta(a \mid s) = (\nabla_\phi \log \pi^{\mathcal{X}}_\phi(x \mid s),
\nabla_\kappa \log p_\kappa(b \mid s, x))$. -/
theorem sfJointLogScore_eq {φ : Φ} {κ : K}
    (hp_pos : 0 < (P.disc φ).prob s a.1)
    (hp_diff : DifferentiableAt ℝ (fun φ' ↦ (P.disc φ').prob s a.1) φ)
    (hd_pos : 0 < (P.cont κ).density s a.1 a.2)
    (hd_diff : DifferentiableAt ℝ (fun κ' ↦ (P.cont κ').density s a.1 a.2) κ) :
    sfJointLogScore P (WithLp.toLp 2 (φ, κ)) s a =
      WithLp.toLp 2 (sfLogScorePhi P φ s a, sfLogScoreKappa P κ s a) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ Φ K
  let fstL : WithLp 2 (Φ × K) →L[ℝ] Φ :=
    (ContinuousLinearMap.fst ℝ Φ K).comp e.toContinuousLinearMap
  let sndL : WithLp 2 (Φ × K) →L[ℝ] K :=
    (ContinuousLinearMap.snd ℝ Φ K).comp e.toContinuousLinearMap
  let z₀ : WithLp 2 (Φ × K) := WithLp.toLp 2 (φ, κ)
  have hp_c : ContinuousAt (fun z' : WithLp 2 (Φ × K) ↦ (P.disc (WithLp.ofLp z').1).prob s a.1)
      z₀ := by
    change ContinuousAt ((fun φ' ↦ (P.disc φ').prob s a.1) ∘ fstL) z₀
    exact (hp_diff.continuousAt (x := fstL z₀)).comp fstL.continuous.continuousAt
  have hd_c : ContinuousAt
      (fun z' : WithLp 2 (Φ × K) ↦ (P.cont (WithLp.ofLp z').2).density s a.1 a.2) z₀ := by
    change ContinuousAt ((fun κ' ↦ (P.cont κ').density s a.1 a.2) ∘ sndL) z₀
    exact (hd_diff.continuousAt (x := sndL z₀)).comp sndL.continuous.continuousAt
  have hev : (fun z' : WithLp 2 (Φ × K) ↦
        Real.log (stochasticJointDensity P (WithLp.ofLp z') s a)) =ᶠ[𝓝 z₀]
      fun z' ↦ Real.log ((P.disc (WithLp.ofLp z').1).prob s a.1) +
        Real.log ((P.cont (WithLp.ofLp z').2).density s a.1 a.2) := by
    filter_upwards [hp_c.eventually (isOpen_Ioi.mem_nhds hp_pos),
      hd_c.eventually (isOpen_Ioi.mem_nhds hd_pos)] with z' hp' hd'
    rw [stochasticJointDensity_apply, Real.log_mul hp'.ne' hd'.ne']
  have hg1 : HasGradientAt (fun φ' ↦ Real.log ((P.disc φ').prob s a.1))
      (sfLogScorePhi P φ s a) φ := (hp_diff.log hp_pos.ne').hasGradientAt
  have hg2 : HasGradientAt (fun κ' ↦ Real.log ((P.cont κ').density s a.1 a.2))
      (sfLogScoreKappa P κ s a) κ := (hd_diff.log hd_pos.ne').hasGradientAt
  have hsum : HasGradientAt (fun z' : WithLp 2 (Φ × K) ↦
      Real.log ((P.disc (WithLp.ofLp z').1).prob s a.1) +
        Real.log ((P.cont (WithLp.ofLp z').2).density s a.1 a.2))
      (WithLp.toLp 2 (sfLogScorePhi P φ s a, sfLogScoreKappa P κ s a)) z₀ := by
    have hf1 : HasFDerivAt (fun z' : WithLp 2 (Φ × K) ↦
        Real.log ((P.disc (WithLp.ofLp z').1).prob s a.1))
        ((toDual ℝ Φ (sfLogScorePhi P φ s a)).comp fstL) z₀ := by
      rw [show (fun z' : WithLp 2 (Φ × K) ↦ Real.log ((P.disc (WithLp.ofLp z').1).prob s a.1)) =
          (fun φ' ↦ Real.log ((P.disc φ').prob s a.1)) ∘ fstL from
        funext fun _ ↦ by simp [fstL, e]]
      exact hg1.hasFDerivAt.comp z₀ fstL.hasFDerivAt
    have hf2 : HasFDerivAt (fun z' : WithLp 2 (Φ × K) ↦
        Real.log ((P.cont (WithLp.ofLp z').2).density s a.1 a.2))
        ((toDual ℝ K (sfLogScoreKappa P κ s a)).comp sndL) z₀ := by
      rw [show (fun z' : WithLp 2 (Φ × K) ↦
            Real.log ((P.cont (WithLp.ofLp z').2).density s a.1 a.2)) =
          (fun κ' ↦ Real.log ((P.cont κ').density s a.1 a.2)) ∘ sndL from
        funext fun _ ↦ by simp [sndL, e]]
      exact hg2.hasFDerivAt.comp z₀ sndL.hasFDerivAt
    refine (hf1.add hf2).congr_fderiv ?_
    ext1 w
    simp only [add_apply, ContinuousLinearMap.comp_apply, toDual_apply_apply,
      WithLp.prod_inner_apply]
    rfl
  exact (hsum.congr_of_eventuallyEq hev).gradient
end JointScore

section ExpectedSF
variable {Ξ : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
  (M : HybridMDP dS p X Ξ) (P : ParamStochasticHybridPolicy Φ K dS p X) (γ : ℝ)
  (s₀ : EuclideanSpace ℝ (Fin dS))

/-- Discrete score-function component of `sfPolicyGrad`. -/
def sfPolicyGradPhi [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
    (θ : Φ × K) : Φ :=
  ∫ ω, (∑' t : ℕ, (γ ^ t * sfActionValueFn M γ (P.disc θ.1) (P.cont θ.2)
    (sfTrajState M s₀ ω t) (ω t).1) • sfLogScorePhi P θ.1 (sfTrajState M s₀ ω t) (ω t).1)
    ∂(sfTrajMeasure M (P.disc θ.1) (P.cont θ.2) s₀)

lemma sfPolicyGradPhi_def [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
    (θ : Φ × K) : sfPolicyGradPhi M P γ s₀ θ = ∫ ω, (∑' t : ℕ, (γ ^ t *
    sfActionValueFn M γ (P.disc θ.1) (P.cont θ.2) (sfTrajState M s₀ ω t) (ω t).1) •
    sfLogScorePhi P θ.1 (sfTrajState M s₀ ω t) (ω t).1)
    ∂(sfTrajMeasure M (P.disc θ.1) (P.cont θ.2) s₀) := by rfl

/-- Continuous score-function component of `sfPolicyGrad`. -/
def sfPolicyGradKappa [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (θ : Φ × K) : K :=
  ∫ ω, (∑' t : ℕ, (γ ^ t * sfActionValueFn M γ (P.disc θ.1) (P.cont θ.2)
    (sfTrajState M s₀ ω t) (ω t).1) • sfLogScoreKappa P θ.2 (sfTrajState M s₀ ω t) (ω t).1)
    ∂(sfTrajMeasure M (P.disc θ.1) (P.cont θ.2) s₀)

lemma sfPolicyGradKappa_def [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (θ : Φ × K) : sfPolicyGradKappa M P γ s₀ θ = ∫ ω, (∑' t : ℕ, (γ ^ t *
    sfActionValueFn M γ (P.disc θ.1) (P.cont θ.2) (sfTrajState M s₀ ω t) (ω t).1) •
    sfLogScoreKappa P θ.2 (sfTrajState M s₀ ω t) (ω t).1)
    ∂(sfTrajMeasure M (P.disc θ.1) (P.cont θ.2) s₀) := by rfl

/-- Full score-function policy gradient estimator formula (`\label{eq:sf-gradient}`, lines
1445--1455): $\mathbb{E}_\theta[\sum_{t=0}^\infty \gamma^t \nabla_\theta \log \pi_\theta(a_t \mid
s_t)\, Q_{\pi_\theta}(s_t, a_t)]$. -/
def sfPolicyGrad [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (θ : WithLp 2 (Φ × K)) : WithLp 2 (Φ × K) :=
  ∫ ω, (∑' t : ℕ, (γ ^ t * sfActionValueFn M γ (P.disc (WithLp.ofLp θ).1)
    (P.cont (WithLp.ofLp θ).2) (sfTrajState M s₀ ω t) (ω t).1) •
    sfJointLogScore P θ (sfTrajState M s₀ ω t) (ω t).1)
    ∂(sfTrajMeasure M (P.disc (WithLp.ofLp θ).1) (P.cont (WithLp.ofLp θ).2) s₀)

lemma sfPolicyGrad_def [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (θ : WithLp 2 (Φ × K)) : sfPolicyGrad M P γ s₀ θ = ∫ ω, (∑' t : ℕ, (γ ^ t *
    sfActionValueFn M γ (P.disc (WithLp.ofLp θ).1) (P.cont (WithLp.ofLp θ).2)
      (sfTrajState M s₀ ω t) (ω t).1) •
    sfJointLogScore P θ (sfTrajState M s₀ ω t) (ω t).1)
    ∂(sfTrajMeasure M (P.disc (WithLp.ofLp θ).1) (P.cont (WithLp.ofLp θ).2) s₀) := by rfl
end ExpectedSF
end Scores

/-! ### 2. Stochastic Policy Regularity and Single-Step Constructors -/

/-- Local neighborhood regularity for the fully stochastic score-function policy gradient theorem
(`\label{appendix:sf-estimator}`, `\label{eq:sf-gradient}`). -/
structure HasStochasticSFRegularity
    {Φ K : Type*} [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {dS p : ℕ} {X Ξ : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (P : ParamStochasticHybridPolicy Φ K dS p X) (γ : ℝ)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (U_Φ : Set Φ) (U_K : Set K)
    (φ₀ : Φ) (κ₀ : K) (B_c B_score_phi B_score_kappa : ℝ) : Prop where
  hasBoundedCost : M.HasBoundedCost B_c
  gamma_nonneg : 0 ≤ γ
  gamma_lt_one : γ < 1
  isOpen_U_phi : IsOpen U_Φ
  isPreconnected_U_phi : IsPreconnected U_Φ
  mem_U_phi : φ₀ ∈ U_Φ
  isOpen_U_kappa : IsOpen U_K
  isPreconnected_U_kappa : IsPreconnected U_K
  mem_U_kappa : κ₀ ∈ U_K
  score_phi_nonneg : 0 ≤ B_score_phi
  score_kappa_nonneg : 0 ≤ B_score_kappa
  prob_pos : ∀ φ ∈ U_Φ, ∀ s x, 0 < (P.disc φ).prob s x
  differentiableAt_prob_phi : ∀ φ ∈ U_Φ, ∀ s x, DifferentiableAt ℝ (fun φ' ↦ (P.disc φ').prob s x) φ
  norm_fderiv_log_prob_phi_le : ∀ φ ∈ U_Φ, ∀ s x,
    ‖fderiv ℝ (fun φ' ↦ Real.log ((P.disc φ').prob s x)) φ‖ ≤ B_score_phi
  ae_regular_cont : ∀ t : ℕ,
    ∀ᵐ q ∂(Measure.pi (fun _ : Fin (t + 1) ↦ sfBaseStep p M)), ∀ u : Fin (t + 1), ∀ κ ∈ U_K,
      0 < (P.cont κ).density (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 (q u).1.2 ∧
      DifferentiableAt ℝ (fun κ' ↦ (P.cont κ').density
        (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 (q u).1.2) κ ∧
      ‖fderiv ℝ (fun κ' ↦ Real.log ((P.cont κ').density
        (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 (q u).1.2)) κ‖ ≤ B_score_kappa

section SFConstructors

section DroppedPrefix
variable {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]

private def sfPrefixStateDropped (M : HybridMDP dS p X Ξ) (s₀ : SpgSt dS)
    {t : ℕ} (u : Fin (t + 1)) (q₀ : Fin t → SpgZ p X Ξ) :
    ∀ k : ℕ, k ≤ u.1 → SpgSt dS
  | 0, _ => s₀
  | k + 1, hk => M.step (sfPrefixStateDropped M s₀ u q₀ k (Nat.le_of_succ_le hk))
      (q₀ ⟨k, Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ u.2)⟩).1
      (q₀ ⟨k, Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ u.2)⟩).2

private lemma sfPrefixState_insertNth_eq (M : HybridMDP dS p X Ξ) (s₀ : SpgSt dS)
    {t : ℕ} (u : Fin (t + 1)) (z : SpgZ p X Ξ) (q₀ : Fin t → SpgZ p X Ξ) :
    ∀ (k : ℕ) (hk : k ≤ u.1),
      sfPrefixState M s₀ (u.insertNth z q₀) k (hk.trans (Nat.le_of_lt u.2)) =
        sfPrefixStateDropped M s₀ u q₀ k hk
  | 0, _ => by rw [sfPrefixState_zero]; rfl
  | k + 1, hk => by
    rw [sfPrefixState_succ, sfPrefixState_insertNth_eq M s₀ u z q₀ k (Nat.le_of_succ_le hk)]
    have hidx : (⟨k, Nat.lt_of_le_of_lt (Nat.le_of_succ_le hk) u.2⟩ : Fin (t + 1)) =
        Fin.castSucc ⟨k, Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ u.2)⟩ := rfl
    have hlt : (⟨k, Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ u.2)⟩ : Fin t).castSucc < u := hk
    have hstep : (u.insertNth (α := fun _ ↦ SpgZ p X Ξ) z q₀)
          ⟨k, Nat.lt_of_le_of_lt (Nat.le_of_succ_le hk) u.2⟩ =
        q₀ ⟨k, Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ u.2)⟩ := by
      rw [hidx, Fin.insertNth_apply_below hlt]
      simp only [Fin.castSucc_mk, eq_rec_constant]
      exact congrArg q₀ (Fin.ext rfl)
    dsimp only [sfPrefixStateDropped]
    rw [hstep]

private lemma measurable_sfPrefixStateDropped [Finite X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (M : HybridMDP dS p X Ξ) (s₀ : SpgSt dS)
    {t : ℕ} (u : Fin (t + 1)) :
    ∀ (k : ℕ) (hk : k ≤ u.1), Measurable (fun q₀ : Fin t → SpgZ p X Ξ ↦
      sfPrefixStateDropped M s₀ u q₀ k hk)
  | 0, _ => measurable_const
  | k + 1, hk =>
    let idx : Fin t := ⟨k, Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ u.2)⟩
    have hq : Measurable (fun q₀ : Fin t → SpgZ p X Ξ ↦ q₀ idx) := measurable_pi_apply idx
    measurable_sfCase (measurable_fst.comp (measurable_fst.comp hq)) fun x ↦
      (M.measurable_step x).comp
        (((measurable_sfPrefixStateDropped M s₀ u k (Nat.le_of_succ_le hk)).prodMk
          (measurable_snd.comp (measurable_fst.comp hq))).prodMk (measurable_snd.comp hq))
end DroppedPrefix

variable {Φ K : Type*} [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {dS p : ℕ} {X Ξ : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
  [MeasurableSpace Ξ]

/-- Single-step measurable-null-set constructor for `HasStochasticSFRegularity`: if `Bad x` is a
measurable set of `(s, b)` with `volume {b | (s, b) ∈ Bad x} = 0` for all `(s, x)`, and off `Bad`
the density is positive, differentiable in `κ`, with `‖fderiv log density‖ ≤ B_kappa`, then
`HasStochasticSFRegularity` holds across all prefix steps. -/
theorem HasStochasticSFRegularity.of_measurable_ae
    {M : HybridMDP dS p X Ξ} {P : ParamStochasticHybridPolicy Φ K dS p X} {γ : ℝ}
    {s₀ : EuclideanSpace ℝ (Fin dS)} {U_Φ : Set Φ} {U_K : Set K}
    {φ₀ : Φ} {κ₀ : K} {B_c B_phi B_kappa : ℝ}
    (hCost : M.HasBoundedCost B_c) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hUφ_open : IsOpen U_Φ) (hUφ_conn : IsPreconnected U_Φ) (hφ₀ : φ₀ ∈ U_Φ)
    (hUκ_open : IsOpen U_K) (hUκ_conn : IsPreconnected U_K) (hκ₀ : κ₀ ∈ U_K)
    (hBφ : 0 ≤ B_phi) (hBκ : 0 ≤ B_kappa)
    (hPosPhi : ∀ φ ∈ U_Φ, ∀ s x, 0 < (P.disc φ).prob s x)
    (hDiffPhi : ∀ φ ∈ U_Φ, ∀ s x, DifferentiableAt ℝ (fun φ' ↦ (P.disc φ').prob s x) φ)
    (hBdPhi : ∀ φ ∈ U_Φ, ∀ s x,
      ‖fderiv ℝ (fun φ' ↦ Real.log ((P.disc φ').prob s x)) φ‖ ≤ B_phi)
    (Bad : X → Set (EuclideanSpace ℝ (Fin dS) × EuclideanSpace ℝ (Fin p)))
    (hBad_m : ∀ x, MeasurableSet (Bad x))
    (hBad_null : ∀ s x, volume {b | (s, b) ∈ Bad x} = 0)
    (hGood : ∀ x s b, (s, b) ∉ Bad x → ∀ κ ∈ U_K,
      0 < (P.cont κ).density s x b ∧
      DifferentiableAt ℝ (fun κ' ↦ (P.cont κ').density s x b) κ ∧
      ‖fderiv ℝ (fun κ' ↦ Real.log ((P.cont κ').density s x b)) κ‖ ≤ B_kappa) :
    HasStochasticSFRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa where
  hasBoundedCost := hCost
  gamma_nonneg := hγ0
  gamma_lt_one := hγ1
  isOpen_U_phi := hUφ_open
  isPreconnected_U_phi := hUφ_conn
  mem_U_phi := hφ₀
  isOpen_U_kappa := hUκ_open
  isPreconnected_U_kappa := hUκ_conn
  mem_U_kappa := hκ₀
  score_phi_nonneg := hBφ
  score_kappa_nonneg := hBκ
  prob_pos := hPosPhi
  differentiableAt_prob_phi := hDiffPhi
  norm_fderiv_log_prob_phi_le := hBdPhi
  ae_regular_cont t := by
    let ν : Measure (Fin (t + 1) → SpgZ p X Ξ) := Measure.pi (fun _ : Fin (t + 1) ↦ sfBaseStep p M)
    let ν₀ : Measure (Fin t → SpgZ p X Ξ) := Measure.pi (fun _ : Fin t ↦ sfBaseStep p M)
    suffices hfin : ∀ u : Fin (t + 1),
        ∀ᵐ q ∂ν, (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2), (q u).1.2) ∉ Bad (q u).1.1 by
      rw [ae_iff]
      have hsub : {q | ¬ ∀ u : Fin (t + 1), ∀ κ ∈ U_K,
          0 < (P.cont κ).density (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 (q u).1.2 ∧
          DifferentiableAt ℝ (fun κ' ↦ (P.cont κ').density
            (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 (q u).1.2) κ ∧
          ‖fderiv ℝ (fun κ' ↦ Real.log ((P.cont κ').density
            (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2)) (q u).1.1 (q u).1.2)) κ‖ ≤ B_kappa} ⊆
          ⋃ u : Fin (t + 1),
            {q | (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2), (q u).1.2) ∈ Bad (q u).1.1} := by
        intro q hq
        simp only [Set.mem_ofPred_eq, not_forall] at hq
        rcases hq with ⟨u, κ, hκ, hbad'⟩
        refine Set.mem_iUnion.2 ⟨u, ?_⟩
        by_contra hnot
        exact hbad' (hGood _ _ _ hnot κ hκ)
      refine measure_mono_null hsub (measure_iUnion_null fun u ↦ ?_)
      simpa [ae_iff] using hfin u
    intro u
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ SpgZ p X Ξ) u).symm
    have he_mp : MeasurePreserving e ((sfBaseStep p M).prod ν₀) ν :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ sfBaseStep p M) u).symm
    have hswap : MeasurePreserving Prod.swap
        (ν₀.prod (sfBaseStep p M)) ((sfBaseStep p M).prod ν₀) :=
      Measure.measurePreserving_swap
    have hmp : MeasurePreserving (e ∘ Prod.swap) (ν₀.prod (sfBaseStep p M)) ν :=
      he_mp.comp hswap
    let SBad : Set ((Fin t → SpgZ p X Ξ) × SpgZ p X Ξ) :=
      {pr | (sfPrefixStateDropped M s₀ u pr.1 u.1 le_rfl, pr.2.1.2) ∈ Bad pr.2.1.1}
    have hSBad_m : MeasurableSet SBad := by
      have heq : SBad = ⋃ x : X, {pr : (Fin t → SpgZ p X Ξ) × SpgZ p X Ξ | pr.2.1.1 = x} ∩
          {pr | (sfPrefixStateDropped M s₀ u pr.1 u.1 le_rfl, pr.2.1.2) ∈ Bad x} := by
        ext ⟨q₀, z⟩
        simp [SBad]
      rw [heq]
      refine MeasurableSet.iUnion fun x ↦ ?_
      have hm1 : MeasurableSet
          {pr : (Fin t → SpgZ p X Ξ) × SpgZ p X Ξ | pr.2.1.1 = x} :=
        (measurable_fst.comp (measurable_fst.comp measurable_snd)) (measurableSet_singleton x)
      have hm2 : MeasurableSet {pr : (Fin t → SpgZ p X Ξ) × SpgZ p X Ξ |
          (sfPrefixStateDropped M s₀ u pr.1 u.1 le_rfl, pr.2.1.2) ∈ Bad x} :=
        (hBad_m x).preimage (((measurable_sfPrefixStateDropped M s₀ u u.1 le_rfl).comp
          measurable_fst).prodMk (measurable_snd.comp (measurable_fst.comp measurable_snd)))
      exact hm1.inter hm2
    have hzero : (ν₀.prod (sfBaseStep p M)) SBad = 0 := by
      rw [Measure.prod_apply hSBad_m]
      have hq_zero : ∀ q₀ : Fin t → SpgZ p X Ξ, sfBaseStep p M (Prod.mk q₀ ⁻¹' SBad) = 0 := by
        intro q₀
        let Bq : Set (X × EuclideanSpace ℝ (Fin p)) :=
          {a | (sfPrefixStateDropped M s₀ u q₀ u.1 le_rfl, a.2) ∈ Bad a.1}
        have hBq_m : MeasurableSet Bq := by
          have heq : Bq = ⋃ x : X, {a : X × EuclideanSpace ℝ (Fin p) | a.1 = x} ∩
              {a | (sfPrefixStateDropped M s₀ u q₀ u.1 le_rfl, a.2) ∈ Bad x} := by
            ext ⟨x, b⟩; simp [Bq]
          rw [heq]
          exact MeasurableSet.iUnion fun x ↦
            (measurable_fst (measurableSet_singleton x)).inter
              ((hBad_m x).preimage (measurable_const.prodMk measurable_snd))
        have hpre : Prod.mk q₀ ⁻¹' SBad = Bq ×ˢ (Set.univ : Set Ξ) := by
          ext ⟨⟨x, b⟩, ξ⟩; simp [SBad, Bq]
        rw [hpre, sfBaseStep_def, Measure.prod_prod, measure_univ, mul_one,
          Measure.prod_apply hBq_m]
        have hx_zero : ∀ x : X, volume (Prod.mk x ⁻¹' Bq) = 0 := fun x ↦ by
          simpa [Bq] using hBad_null (sfPrefixStateDropped M s₀ u q₀ u.1 le_rfl) x
        simp_rw [hx_zero, lintegral_zero]
      simp_rw [hq_zero, lintegral_zero]
    have hinv : ∀ pr : (Fin t → SpgZ p X Ξ) × SpgZ p X Ξ,
        (sfPrefixState M s₀ (e pr.swap) u.1 (Nat.le_of_lt u.2), (e pr.swap u).1.2) =
          (sfPrefixStateDropped M s₀ u pr.1 u.1 le_rfl, pr.2.1.2) ∧
        (e pr.swap u).1.1 = pr.2.1.1 := fun pr ↦ by
      have he_eq : e pr.swap = u.insertNth pr.2 pr.1 := funext fun k ↦ by
        simp only [e, MeasurableEquiv.piFinSuccAbove]
        rfl
      rw [he_eq, sfPrefixState_insertNth_eq M s₀ u pr.2 pr.1 u.1 le_rfl,
        Fin.insertNth_apply_same]
      exact ⟨rfl, rfl⟩
    rw [ae_iff]
    have hpre_eq : ((e ∘ Prod.swap) ⁻¹' {q |
        (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2), (q u).1.2) ∈ Bad (q u).1.1}) = SBad := by
      ext pr
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq, SBad]
      rw [(hinv pr).1, (hinv pr).2]
    have hm_q : NullMeasurableSet {q : Fin (t + 1) → SpgZ p X Ξ |
        (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2), (q u).1.2) ∈ Bad (q u).1.1} ν := by
      have hset : {q : Fin (t + 1) → SpgZ p X Ξ |
          (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2), (q u).1.2) ∈ Bad (q u).1.1} =
          ⋃ x : X, {q | (q u).1.1 = x} ∩
            {q | (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2), (q u).1.2) ∈ Bad x} := by
        ext q; simp
      rw [hset]
      refine (MeasurableSet.iUnion fun x ↦ ?_).nullMeasurableSet
      have hm1 : MeasurableSet {q : Fin (t + 1) → SpgZ p X Ξ | (q u).1.1 = x} :=
        (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply u)))
          (measurableSet_singleton x)
      have hm2 : MeasurableSet {q : Fin (t + 1) → SpgZ p X Ξ |
          (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2), (q u).1.2) ∈ Bad x} :=
        (hBad_m x).preimage (((measurable_sfPrefixState M u.1 (Nat.le_of_lt u.2)).comp
          ((measurable_const (a := s₀)).prodMk measurable_id)).prodMk
          (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply u))))
      exact hm1.inter hm2
    have hpush : ν {q | (sfPrefixState M s₀ q u.1 (Nat.le_of_lt u.2), (q u).1.2) ∈
        Bad (q u).1.1} = 0 := by
      rw [← hmp.measure_preimage hm_q, hpre_eq, hzero]
    simpa [ae_iff] using hpush

/-- Everywhere-differentiable sufficient condition for `HasStochasticSFRegularity`. -/
theorem HasStochasticSFRegularity.of_differentiable
    {M : HybridMDP dS p X Ξ} {P : ParamStochasticHybridPolicy Φ K dS p X} {γ : ℝ}
    {s₀ : EuclideanSpace ℝ (Fin dS)} {U_Φ : Set Φ} {U_K : Set K}
    {φ₀ : Φ} {κ₀ : K} {B_c B_phi B_kappa : ℝ}
    (hCost : M.HasBoundedCost B_c) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hUφ_open : IsOpen U_Φ) (hUφ_conn : IsPreconnected U_Φ) (hφ₀ : φ₀ ∈ U_Φ)
    (hUκ_open : IsOpen U_K) (hUκ_conn : IsPreconnected U_K) (hκ₀ : κ₀ ∈ U_K)
    (hBφ : 0 ≤ B_phi) (hBκ : 0 ≤ B_kappa)
    (hPosPhi : ∀ φ ∈ U_Φ, ∀ s x, 0 < (P.disc φ).prob s x)
    (hDiffPhi : ∀ φ ∈ U_Φ, ∀ s x, DifferentiableAt ℝ (fun φ' ↦ (P.disc φ').prob s x) φ)
    (hBdPhi : ∀ φ ∈ U_Φ, ∀ s x,
      ‖fderiv ℝ (fun φ' ↦ Real.log ((P.disc φ').prob s x)) φ‖ ≤ B_phi)
    (hPosCont : ∀ κ ∈ U_K, ∀ s x b, 0 < (P.cont κ).density s x b)
    (hDiffCont : ∀ κ ∈ U_K, ∀ s x b, DifferentiableAt ℝ (fun κ' ↦ (P.cont κ').density s x b) κ)
    (hBdCont : ∀ κ ∈ U_K, ∀ s x b,
      ‖fderiv ℝ (fun κ' ↦ Real.log ((P.cont κ').density s x b)) κ‖ ≤ B_kappa) :
    HasStochasticSFRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa :=
  HasStochasticSFRegularity.of_measurable_ae hCost hγ0 hγ1 hUφ_open hUφ_conn hφ₀ hUκ_open hUκ_conn
    hκ₀ hBφ hBκ hPosPhi hDiffPhi hBdPhi (fun _ ↦ ∅) (fun _ ↦ MeasurableSet.empty)
    (fun _ _ ↦ by simp) (fun _ _ _ _ κ hκ ↦ ⟨hPosCont κ hκ _ _ _, hDiffCont κ hκ _ _ _,
      hBdCont κ hκ _ _ _⟩)
end SFConstructors

end Papers.arxiv_2605_14297
