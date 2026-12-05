module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "OptEMA: Adaptive Exponential
   Moving Average for Stochastic Optimization with Zero-Noise Optimality", arXiv:2603.09923,
   https://arxiv.org/abs/2603.09923. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09923.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.CondExp

/-!
# Filtration Measurability, Conditional Moments, and Integrability for OptEMA

Measurability, conditional unbiasedness, conditional variance bounds, almost-sure boundedness,
integrability, and uniform random-output expectation identities for the unified OptEMA trajectory.

## Main declarations

* `optEMA_measurable_all`: filtration measurability of `x_{t+1}` (`ℱ_t`-measurable) and all
  step-`t` quantities (`g_t, G_t, ρ_t, α_t, β_t, m_t, v_t, M_t, γ_t` are `ℱ_t`-measurable).
* `optEMAM_measurable_rules`, `optEMAV_measurable_rules`: measurability of OptEMA-M / OptEMA-V
  update rules.
* `condExp_optEMAG_ae_eq_gradient`: conditional unbiasedness `E[g_t | ℱ_{t-1}] = ∇f(x_t)` a.s.
* `ae_norm_gradient_optEMAX_le`: Jensen bound `‖∇f(x_t)‖ ≤ \hat{G}` a.s. for all `t`.
* `condExp_norm_optEMANoise_sq_ae_le`, `integral_norm_optEMANoise_sq_le`: conditional and total
  variance bounds `E[‖g_t - ∇f(x_t)‖^2] ≤ σ^2`.
* `ae_norm_optEMAX_sub_le`, `integrable_f_sub_optEMAX`: pathwise iterate drift bound and `L^1`
  integrability of `f(x_t) - fStar`.
* `integral_random_index_eq_avg`: expectation identity for `R ~ Unif{1,...,T}`
  independent of `ℱ_T`.

## Source correspondence

* Section 2: conditional unbiasedness, variance bound,
  and Jensen gradient norm bound.
* Section 4: natural filtration `\FF_{t-1}` measurability in
  `\label{app:lemma:bound:eee:1}` and `\label{app:lemma:OptEMA:V:suff:dec}`, and random-output
  identity in Theorems `\label{the:it:EMA:M}` and `\label{the:it:EMA:V}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2603_09923

/-! ### Measurability of elementwise Euclidean operations -/

section ElemMeasurable

variable {n : ℕ}

/-- `vecSq` is Borel measurable on `EuclideanSpace ℝ (Fin n)`. -/
theorem measurable_vecSq : Measurable (vecSq (n := n)) := by
  have hfun : (vecSq (n := n)) = WithLp.toLp 2 ∘ (fun x : EuclideanSpace ℝ (Fin n) ↦
      fun i : Fin n ↦ x i ^ 2) := by
    ext x i; simp [vecSq_apply]
  rw [hfun]
  refine (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  exact ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin n → ℝ))).pow_const 2

/-- `vecSqrt` is Borel measurable on `EuclideanSpace ℝ (Fin n)`. -/
theorem measurable_vecSqrt : Measurable (vecSqrt (n := n)) := by
  have hfun : (vecSqrt (n := n)) = WithLp.toLp 2 ∘ (fun v : EuclideanSpace ℝ (Fin n) ↦
      fun i : Fin n ↦ Real.sqrt (v i)) := by
    ext v i; simp [vecSqrt_apply]
  rw [hfun]
  refine (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  exact Real.continuous_sqrt.measurable.comp
    ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin n → ℝ)))

/-- `scalarAddVec c` is Borel measurable on `EuclideanSpace ℝ (Fin n)`. -/
theorem measurable_scalarAddVec (c : ℝ) : Measurable (scalarAddVec (n := n) c) := by
  have hfun : (scalarAddVec (n := n) c) = WithLp.toLp 2 ∘ (fun v : EuclideanSpace ℝ (Fin n) ↦
      fun i : Fin n ↦ c + v i) := by
    ext v i; simp [scalarAddVec_apply]
  rw [hfun]
  refine (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  exact measurable_const.add
    ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin n → ℝ)))

/-- `vecDiv` is jointly Borel measurable on pairs in `EuclideanSpace ℝ (Fin n)`. -/
theorem measurable_vecDiv :
    Measurable (Function.uncurry (vecDiv (n := n))) := by
  have hfun : Function.uncurry (vecDiv (n := n)) =
      WithLp.toLp 2 ∘ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fun i : Fin n ↦ p.1 i / p.2 i) := by
    ext p i
    rw [Function.uncurry_apply_pair, vecDiv_apply]
    rfl
  rw [hfun]
  refine (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1 i) :=
    (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp measurable_fst)
  have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.2 i) :=
    (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp measurable_snd)
  exact h1.div h2

end ElemMeasurable

/-! ### Filtration measurability of OptEMA trajectories -/

section TrajectoryMeasurability

variable {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]

/-- Measurability of the OptEMA-M update rules. -/
theorem optEMAM_measurable_rules (βFix : ℝ) :
    (∀ _ : ℕ, Measurable (fun r : ℝ ↦ r)) ∧
      (∀ _ : ℕ, Measurable (fun _ : ℝ ↦ βFix)) ∧
      Measurable (Function.uncurry optEMAMGammaRule) := by
  refine ⟨fun _ ↦ measurable_id, fun _ ↦ measurable_const, ?_⟩
  have hfn : Function.uncurry optEMAMGammaRule =
      fun p : ℝ × ℝ ↦ min p.1 (Real.sqrt p.1 / Real.sqrt (1 + p.2)) := by
    ext p
    rw [Function.uncurry_apply_pair, optEMAMGammaRule_def]
  rw [hfn]
  refine measurable_fst.min ?_
  exact (Real.continuous_sqrt.measurable.comp measurable_fst).div
    (Real.continuous_sqrt.measurable.comp (measurable_const.add measurable_snd))

/-- Measurability of the OptEMA-V update rules for any deterministic sequence `αSeq : ℕ → ℝ`. -/
theorem optEMAV_measurable_rules (αSeq : ℕ → ℝ) :
    (∀ k : ℕ, Measurable (fun _ : ℝ ↦ αSeq (k + 1))) ∧
      (∀ _ : ℕ, Measurable (fun r : ℝ ↦ r)) ∧
      Measurable (Function.uncurry optEMAVGammaRule) := by
  refine ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_id, ?_⟩
  have hfn : Function.uncurry optEMAVGammaRule =
      fun p : ℝ × ℝ ↦ (Real.sqrt (1 + p.2))⁻¹ := by
    ext p
    rw [Function.uncurry_apply_pair, optEMAVGammaRule_def, one_div]
  rw [hfn]
  exact (Real.continuous_sqrt.measurable.comp (measurable_const.add measurable_snd)).inv

/-- All step-`t` OptEMA trajectory variables are `ℱ t`-measurable, and the next iterate `x_{t+1}`
is already `ℱ t`-measurable (`x_t` is `ℱ_{t-1}`-measurable for `t ≥ 1`). -/
theorem optEMA_measurable_all
    {stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    (hsg : StronglyMeasurable (Function.uncurry stochGrad))
    (x₁ : EuclideanSpace ℝ (Fin n)) {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t : ℕ, 1 ≤ t → Measurable[ℱ t] (ξ t)) (θ ε τ : ℝ)
    {chooseAlpha : ℕ → ℝ → ℝ} {chooseBeta : ℕ → ℝ → ℝ} {chooseGamma : ℝ → ℝ → ℝ}
    (hα : ∀ k : ℕ, Measurable (chooseAlpha (k + 1)))
    (hβ : ∀ k : ℕ, Measurable (chooseBeta (k + 1)))
    (hγ : Measurable (Function.uncurry chooseGamma)) (k : ℕ) :
    Measurable[ℱ k] (fun ω ↦ optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAM stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAV stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAGradEnergy stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAMNormSum stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMARho stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAAlpha stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMABeta stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAGamma stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma k) ∧
      Measurable[ℱ k] (fun ω ↦ optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma (k + 1)) := by
  let x t ω := optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t
  let m t ω := optEMAM stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t
  let v t ω := optEMAV stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t
  let g t ω := optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t
  let G t ω :=
    optEMAGradEnergy stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t
  let M t ω :=
    optEMAMNormSum stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t
  let ρ t ω := optEMARho stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t
  let α t ω := optEMAAlpha stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t
  let β t ω := optEMABeta stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t
  let γ t ω := optEMAGamma stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t
  change Measurable[ℱ k] (x k) ∧ Measurable[ℱ k] (m k) ∧ Measurable[ℱ k] (v k) ∧
    Measurable[ℱ k] (g k) ∧ Measurable[ℱ k] (G k) ∧ Measurable[ℱ k] (M k) ∧
    Measurable[ℱ k] (ρ k) ∧ Measurable[ℱ k] (α k) ∧ Measurable[ℱ k] (β k) ∧
    Measurable[ℱ k] (γ k) ∧ Measurable[ℱ k] (x (k + 1))
  induction k with
  | zero =>
    simp only [x, m, v, g, G, M, ρ, α, β, γ, optEMAX_zero, optEMAM_zero, optEMAV_zero,
      optEMAG_zero, optEMAGradEnergy_zero, optEMAMNormSum_zero, optEMARho_zero, optEMAAlpha_zero,
      optEMABeta_zero, optEMAGamma_zero, Nat.zero_add, optEMAX_one]
    exact ⟨measurable_const, measurable_const, measurable_const, measurable_const,
      measurable_const, measurable_const, measurable_const, measurable_const, measurable_const,
      measurable_const, measurable_const⟩
  | succ k ih =>
    rcases ih with ⟨_, hm, hv, _, hG, hM, _, _, _, _, hxNext⟩
    have hle := ℱ.mono (Nat.le_succ k)
    have hxSucc : Measurable[ℱ (k + 1)] (x (k + 1)) := hxNext.mono hle le_rfl
    have hgSucc : Measurable[ℱ (k + 1)] (g (k + 1)) := by
      have hfun : g (k + 1) = Function.uncurry stochGrad ∘ fun ω ↦ (x (k + 1) ω, ξ (k + 1) ω) := by
        ext ω; simp [g, x, optEMAG_succ]
      rw [hfun]
      exact hsg.measurable.comp (hxSucc.prodMk (hξ (k + 1) (Nat.succ_pos k)))
    have hGSucc : Measurable[ℱ (k + 1)] (G (k + 1)) := by
      have hfun : G (k + 1) = fun ω ↦ G k ω + ‖g (k + 1) ω‖ ^ 2 := by
        ext ω; exact optEMAGradEnergy_succ _ _ _ _ _ _ _ _ _ k
      rw [hfun]
      exact (hG.mono hle le_rfl).add ((continuous_norm.measurable.comp hgSucc).pow_const 2)
    have hRhoSucc : Measurable[ℱ (k + 1)] (ρ (k + 1)) := by
      have hfun : ρ (k + 1) =
          fun ω ↦ Real.sqrt ((1 + (τ / ((k + 1 : ℕ) : ℝ)) * G (k + 1) ω) / (1 + G (k + 1) ω)) := by
        ext ω; exact optEMARho_succ _ _ _ _ _ _ _ _ _ k
      rw [hfun]
      exact Real.continuous_sqrt.measurable.comp
        ((measurable_const.add (measurable_const.mul hGSucc)).div (measurable_const.add hGSucc))
    have hAlphaSucc : Measurable[ℱ (k + 1)] (α (k + 1)) := by
      have hfun : α (k + 1) = chooseAlpha (k + 1) ∘ ρ (k + 1) := by
        ext ω; exact optEMAAlpha_succ _ _ _ _ _ _ _ _ _ k
      rw [hfun]
      exact (hα k).comp hRhoSucc
    have hBetaSucc : Measurable[ℱ (k + 1)] (β (k + 1)) := by
      have hfun : β (k + 1) = chooseBeta (k + 1) ∘ ρ (k + 1) := by
        ext ω; exact optEMABeta_succ _ _ _ _ _ _ _ _ _ k
      rw [hfun]
      exact (hβ k).comp hRhoSucc
    have hmSucc : Measurable[ℱ (k + 1)] (m (k + 1)) := by
      have hfun : m (k + 1) = fun ω ↦ (1 - α (k + 1) ω) • m k ω + α (k + 1) ω • g (k + 1) ω := by
        funext ω; exact optEMAM_succ _ _ _ _ _ _ _ _ _ k
      rw [hfun]
      exact ((measurable_const.sub hAlphaSucc).smul (hm.mono hle le_rfl)).add
        (hAlphaSucc.smul hgSucc)
    have hvSucc : Measurable[ℱ (k + 1)] (v (k + 1)) := by
      have hfun : v (k + 1) =
          fun ω ↦ (1 - β (k + 1) ω) • v k ω + β (k + 1) ω • vecSq (g (k + 1) ω) := by
        funext ω; exact optEMAV_succ _ _ _ _ _ _ _ _ _ k
      rw [hfun]
      exact ((measurable_const.sub hBetaSucc).smul (hv.mono hle le_rfl)).add
        (hBetaSucc.smul (measurable_vecSq.comp hgSucc))
    have hMSucc : Measurable[ℱ (k + 1)] (M (k + 1)) := by
      have hfun : M (k + 1) = fun ω ↦ M k ω + ‖m (k + 1) ω‖ ^ 2 := by
        ext ω; exact optEMAMNormSum_succ _ _ _ _ _ _ _ _ _ k
      rw [hfun]
      exact (hM.mono hle le_rfl).add ((continuous_norm.measurable.comp hmSucc).pow_const 2)
    have hGammaSucc : Measurable[ℱ (k + 1)] (γ (k + 1)) := by
      have hfun : γ (k + 1) =
          Function.uncurry chooseGamma ∘ fun ω ↦ (α (k + 1) ω, M (k + 1) ω) := by
        ext ω; simp [γ, α, M, optEMAGamma_succ]
      rw [hfun]
      exact hγ.comp (hAlphaSucc.prodMk hMSucc)
    have hxNextSucc : Measurable[ℱ (k + 1)] (x (k + 2)) := by
      have hfun : x (k + 2) = fun ω ↦ x (k + 1) ω - (θ * γ (k + 1) ω) •
          vecDiv (m (k + 1) ω) (scalarAddVec ε (vecSqrt (v (k + 1) ω))) := by
        funext ω; exact optEMAX_succ _ _ _ _ _ _ _ _ _ (k + 1)
      rw [hfun]
      have hden := (measurable_scalarAddVec ε).comp (measurable_vecSqrt.comp hvSucc)
      exact hxSucc.sub ((measurable_const.mul hGammaSucc).smul
        (measurable_vecDiv.comp (hmSucc.prodMk hden)))
    exact ⟨hxSucc, hmSucc, hvSucc, hgSucc, hGSucc, hMSucc, hRhoSucc, hAlphaSucc, hBetaSucc,
      hGammaSucc, hxNextSucc⟩

/-- For every `t ≥ 1`, the iterate `x_t` is `ℱ (t - 1)`-measurable. -/
theorem measurable_optEMAX_pred
    {stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    (hsg : StronglyMeasurable (Function.uncurry stochGrad))
    (x₁ : EuclideanSpace ℝ (Fin n)) {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t : ℕ, 1 ≤ t → Measurable[ℱ t] (ξ t)) (θ ε τ : ℝ)
    {chooseAlpha : ℕ → ℝ → ℝ} {chooseBeta : ℕ → ℝ → ℝ} {chooseGamma : ℝ → ℝ → ℝ}
    (hα : ∀ k : ℕ, Measurable (chooseAlpha (k + 1)))
    (hβ : ∀ k : ℕ, Measurable (chooseBeta (k + 1)))
    (hγ : Measurable (Function.uncurry chooseGamma)) {t : ℕ} (ht : 1 ≤ t) :
    Measurable[ℱ (t - 1)] (fun ω ↦ optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
      chooseAlpha chooseBeta chooseGamma t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp ht)
  exact (optEMA_measurable_all hsg x₁ hξ θ ε τ hα hβ hγ k).2.2.2.2.2.2.2.2.2.2

end TrajectoryMeasurability

/-! ### Conditional unbiasedness, Jensen gradient bound, and variance bound -/

section ConditionalMoments

variable {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [mΞ : MeasurableSpace Ξ]

/-- Almost-everywhere boundedness of a strongly `m`-measurable function implies `MemLp 2`. -/
private lemma memLp_two_of_stronglyMeasurable_of_ae_norm_le {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f : Ω → E} (hf : StronglyMeasurable[m] f) {C : ℝ} (hC : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C) :
    MemLp f 2 μ :=
  MemLp.of_bound (hf.mono hm).aestronglyMeasurable C hC

/-- Conditional unbiasedness `\mathbb{E}[g_t \mid \mathcal{F}_{t-1}] = \nabla f(x_t)` a.s.
under Assumptions `\label{ass:sigma}` and `\label{ass:BG}`. -/
theorem condExp_optEMAG_ae_eq_gradient
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f stochGrad D σ)
    (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) (θ ε τ : ℝ)
    {chooseAlpha : ℕ → ℝ → ℝ} {chooseBeta : ℕ → ℝ → ℝ} {chooseGamma : ℝ → ℝ → ℝ}
    (hα : ∀ k : ℕ, Measurable (chooseAlpha (k + 1)))
    (hβ : ∀ k : ℕ, Measurable (chooseBeta (k + 1)))
    (hγ : Measurable (Function.uncurry chooseGamma))
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t)
      μ gHat)
    {t : ℕ} (ht : 1 ≤ t) :
    μ[fun ω ↦ optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma t | ℱ (t - 1)] =ᵐ[μ]
      fun ω ↦ gradient f (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma t) := by
  rcases isStochGradOracle_iff.mp hσ with ⟨_, hsg, _, hmean, _⟩
  rcases isAdaptedIIDNoise_iff.mp hIID with ⟨hξ, hindep, hmap⟩
  rcases hasBoundedStochGrad_iff.mp hBG with ⟨_, hBG_bdd⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  rw [Nat.add_sub_cancel]
  have hx : Measurable[ℱ k] (fun ω ↦ optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
      chooseAlpha chooseBeta chooseGamma (k + 1)) := by
    simpa [Nat.add_sub_cancel] using measurable_optEMAX_pred hsg x₁ hξ θ ε τ hα hβ hγ ht
  have hξt : Measurable (ξ (k + 1)) := (hξ (k + 1) ht).mono (ℱ.le (k + 1)) le_rfl
  have hg_meas := (optEMA_measurable_all hsg x₁ hξ θ ε τ hα hβ hγ (k + 1)).2.2.2.1
  have hg_int : Integrable (fun ω ↦ optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
      chooseAlpha chooseBeta chooseGamma (k + 1)) μ :=
    (memLp_two_of_stronglyMeasurable_of_ae_norm_le (ℱ.le (k + 1)) hg_meas.stronglyMeasurable
      (hBG_bdd (k + 1) ht)).integrable one_le_two
  have hfun : (fun ω ↦ optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma (k + 1)) =
      fun ω ↦ Function.uncurry stochGrad
        (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1),
          ξ (k + 1) ω) := by
    ext ω; simp [optEMAG_succ]
  have hind : Indep (mΞ.comap (ξ (k + 1))) (ℱ k) μ := by
    simpa [Nat.add_sub_cancel] using hindep (k + 1) ht
  have hmapt := hmap (k + 1) ht
  rw [hfun]
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (m := ℱ k) (μ := μ) (ℱ.le k) hx hξt hind hsg (hfun ▸ hg_int)
  filter_upwards [hcond] with ω hω
  rw [hω, hmapt]
  exact hmean _

/-- Jensen's inequality consequence of `\label{ass:BG}`: `‖∇f(x_t)‖ ≤ \hat{G}` a.s. for all
`t : ℕ`. -/
theorem ae_norm_gradient_optEMAX_le
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f stochGrad D σ)
    (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) (θ ε τ : ℝ)
    {chooseAlpha : ℕ → ℝ → ℝ} {chooseBeta : ℕ → ℝ → ℝ} {chooseGamma : ℝ → ℝ → ℝ}
    (hα : ∀ k : ℕ, Measurable (chooseAlpha (k + 1)))
    (hβ : ∀ k : ℕ, Measurable (chooseBeta (k + 1)))
    (hγ : Measurable (Function.uncurry chooseGamma))
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t)
      μ gHat)
    (t : ℕ) :
    ∀ᵐ ω ∂μ, ‖gradient f (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
      chooseAlpha chooseBeta chooseGamma t)‖ ≤ gHat := by
  rcases isStochGradOracle_iff.mp hσ with ⟨_, hsg, _, _, _⟩
  rcases isAdaptedIIDNoise_iff.mp hIID with ⟨hξ, _, _⟩
  rcases hasBoundedStochGrad_iff.mp hBG with ⟨_, hBG_bdd⟩
  have h_pos_one : ∀ s : ℕ, 1 ≤ s → ∀ᵐ ω ∂μ, ‖gradient f (optEMAX stochGrad x₁ (fun j ↦ ξ j ω)
      θ ε τ chooseAlpha chooseBeta chooseGamma s)‖ ≤ gHat := by
    intro s hs
    have hg_meas := (optEMA_measurable_all hsg x₁ hξ θ ε τ hα hβ hγ s).2.2.2.1
    have hg_int : Integrable (fun ω ↦ optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma s) μ :=
      (memLp_two_of_stronglyMeasurable_of_ae_norm_le (ℱ.le s) hg_meas.stronglyMeasurable
        (hBG_bdd s hs)).integrable one_le_two
    have hcond := condExp_optEMAG_ae_eq_gradient hσ x₁ hIID θ ε τ hα hβ hγ hBG hs
    have hnorm : (fun ω ↦ ‖μ[fun ω' ↦ optEMAG stochGrad x₁ (fun j ↦ ξ j ω') θ ε τ
        chooseAlpha chooseBeta chooseGamma s | ℱ (s - 1)] ω‖) ≤ᵐ[μ]
        μ[fun ω' ↦ ‖optEMAG stochGrad x₁ (fun j ↦ ξ j ω') θ ε τ
          chooseAlpha chooseBeta chooseGamma s‖ | ℱ (s - 1)] :=
      norm_condExp_le _
    have hmono : μ[fun ω' ↦ ‖optEMAG stochGrad x₁ (fun j ↦ ξ j ω') θ ε τ
          chooseAlpha chooseBeta chooseGamma s‖ | ℱ (s - 1)] ≤ᵐ[μ]
        μ[fun _ : Ω ↦ gHat | ℱ (s - 1)] :=
      condExp_mono hg_int.norm (integrable_const gHat) (hBG_bdd s hs)
    have hconst : μ[fun _ : Ω ↦ gHat | ℱ (s - 1)] = fun _ ↦ gHat :=
      condExp_const (ℱ.le (s - 1)) gHat
    filter_upwards [hcond, hnorm, hmono] with ω hωc hωn hωm
    rw [← hωc]
    rw [hconst] at hωm
    exact hωn.trans hωm
  cases t with
  | zero =>
    filter_upwards [h_pos_one 1 le_rfl] with ω hω
    simpa [optEMAX_zero, optEMAX_one] using hω
  | succ k =>
    exact h_pos_one (k + 1) (Nat.succ_pos k)

/-- Conditional variance bound `E[‖g_t - ∇f(x_t)‖^2 | ℱ_{t-1}] ≤ σ^2` a.s. for `t ≥ 1`. -/
theorem condExp_norm_optEMANoise_sq_ae_le
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : Optimization.IsLipschitzGrad L f)
    {stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f stochGrad D σ)
    (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) (θ ε τ : ℝ)
    {chooseAlpha : ℕ → ℝ → ℝ} {chooseBeta : ℕ → ℝ → ℝ} {chooseGamma : ℝ → ℝ → ℝ}
    (hα : ∀ k : ℕ, Measurable (chooseAlpha (k + 1)))
    (hβ : ∀ k : ℕ, Measurable (chooseBeta (k + 1)))
    (hγ : Measurable (Function.uncurry chooseGamma))
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t)
      μ gHat)
    {t : ℕ} (ht : 1 ≤ t) :
    μ[(fun ω ↦ ‖optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
          chooseAlpha chooseBeta chooseGamma t -
        gradient f (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
          chooseAlpha chooseBeta chooseGamma t)‖ ^ 2) | ℱ (t - 1)] ≤ᵐ[μ]
      fun _ ↦ σ ^ 2 := by
  rcases isStochGradOracle_iff.mp hσ with ⟨_, hsg, _, _, hvar⟩
  rcases isAdaptedIIDNoise_iff.mp hIID with ⟨hξ, hindep, hmap⟩
  rcases hasBoundedStochGrad_iff.mp hBG with ⟨_, hBG_bdd⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  rw [Nat.add_sub_cancel]
  have hx : Measurable[ℱ k] (fun ω ↦ optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
      chooseAlpha chooseBeta chooseGamma (k + 1)) := by
    simpa [Nat.add_sub_cancel] using measurable_optEMAX_pred hsg x₁ hξ θ ε τ hα hβ hγ ht
  have hξt : Measurable (ξ (k + 1)) := (hξ (k + 1) ht).mono (ℱ.le (k + 1)) le_rfl
  have hg_meas := (optEMA_measurable_all hsg x₁ hξ θ ε τ hα hβ hγ (k + 1)).2.2.2.1
  have hx_amb := (optEMA_measurable_all hsg x₁ hξ θ ε τ hα hβ hγ (k + 1)).1
  have hgrad_meas : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ gradient f (optEMAX stochGrad x₁
      (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1))) :=
    (hf.continuous_gradient.measurable.comp hx_amb).stronglyMeasurable
  have hdiff_meas : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
      optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) -
      gradient f (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma (k + 1))) :=
    hg_meas.stronglyMeasurable.sub hgrad_meas
  have hdiff_bdd : ∀ᵐ ω ∂μ, ‖optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
      chooseAlpha chooseBeta chooseGamma (k + 1) -
      gradient f (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma (k + 1))‖ ≤ 2 * gHat := by
    filter_upwards [hBG_bdd (k + 1) ht,
      ae_norm_gradient_optEMAX_le hσ x₁ hIID θ ε τ hα hβ hγ hBG (k + 1)] with ω hgω hgradω
    calc ‖optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) -
          gradient f (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
            chooseAlpha chooseBeta chooseGamma (k + 1))‖
        ≤ ‖optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
              chooseAlpha chooseBeta chooseGamma (k + 1)‖ +
          ‖gradient f (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
            chooseAlpha chooseBeta chooseGamma (k + 1))‖ := norm_sub_le _ _
      _ ≤ gHat + gHat := add_le_add hgω hgradω
      _ = 2 * gHat := by ring
  have hdiff_sq_int : Integrable (fun ω ↦
      ‖optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) -
        gradient f (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
          chooseAlpha chooseBeta chooseGamma (k + 1))‖ ^ 2) μ :=
    (memLp_two_of_stronglyMeasurable_of_ae_norm_le (ℱ.le (k + 1)) hdiff_meas
      hdiff_bdd).integrable_norm_pow (by norm_num)
  let F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ :=
    fun p ↦ ‖stochGrad p.1 p.2 - gradient f p.1‖ ^ 2
  have hF_meas : StronglyMeasurable F := by
    have hgrad_prod : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × Ξ ↦
        gradient f p.1) :=
      (hf.continuous_gradient.measurable.comp measurable_fst).stronglyMeasurable
    exact ((hsg.sub hgrad_prod).norm.pow 2)
  have hfun : (fun ω ↦ ‖optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
          chooseAlpha chooseBeta chooseGamma (k + 1) -
        gradient f (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
          chooseAlpha chooseBeta chooseGamma (k + 1))‖ ^ 2) =
      fun ω ↦ F (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma (k + 1), ξ (k + 1) ω) := by
    ext ω; simp [F, optEMAG_succ]
  have hind : Indep (mΞ.comap (ξ (k + 1))) (ℱ k) μ := by
    simpa [Nat.add_sub_cancel] using hindep (k + 1) ht
  have hmapt := hmap (k + 1) ht
  rw [hfun]
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (m := ℱ k) (μ := μ) (ℱ.le k) hx hξt hind hF_meas (hfun ▸ hdiff_sq_int)
  filter_upwards [hcond] with ω hω
  rw [hω, hmapt]
  exact hvar _

/-- Total variance bound `\mathbb{E}[\|g_t - \nabla f(x_t)\|^2] \le \sigma^2` for `t ≥ 1`. -/
theorem integral_norm_optEMANoise_sq_le
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : Optimization.IsLipschitzGrad L f)
    {stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f stochGrad D σ)
    (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) (θ ε τ : ℝ)
    {chooseAlpha : ℕ → ℝ → ℝ} {chooseBeta : ℕ → ℝ → ℝ} {chooseGamma : ℝ → ℝ → ℝ}
    (hα : ∀ k : ℕ, Measurable (chooseAlpha (k + 1)))
    (hβ : ∀ k : ℕ, Measurable (chooseBeta (k + 1)))
    (hγ : Measurable (Function.uncurry chooseGamma))
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t)
      μ gHat)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, ‖optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t -
        gradient f (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
          chooseAlpha chooseBeta chooseGamma t)‖ ^ 2 ∂μ ≤ σ ^ 2 := by
  have hcond := condExp_norm_optEMANoise_sq_ae_le hf hσ x₁ hIID θ ε τ hα hβ hγ hBG ht
  have hint : Integrable (μ[(fun ω ↦ ‖optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
      chooseAlpha chooseBeta chooseGamma t -
      gradient f (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma t)‖ ^ 2) | ℱ (t - 1)]) μ := integrable_condExp
  calc ∫ ω, ‖optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t -
        gradient f (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
          chooseAlpha chooseBeta chooseGamma t)‖ ^ 2 ∂μ
      = ∫ ω, μ[(fun ω' ↦ ‖optEMAG stochGrad x₁ (fun j ↦ ξ j ω') θ ε τ
          chooseAlpha chooseBeta chooseGamma t -
          gradient f (optEMAX stochGrad x₁ (fun j ↦ ξ j ω') θ ε τ
            chooseAlpha chooseBeta chooseGamma t)‖ ^ 2) | ℱ (t - 1)] ω ∂μ :=
        (integral_condExp (ℱ.le (t - 1))).symm
    _ ≤ ∫ _ : Ω, σ ^ 2 ∂μ := integral_mono_ae hint (integrable_const (σ ^ 2)) hcond
    _ = σ ^ 2 := by simp

end ConditionalMoments

/-! ### Pathwise bounds, objective integrability, and uniform random-output identity -/

section BoundsAndRandomOutput

variable {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}

/-- Deterministic momentum norm bound `‖m_t‖ ≤ M` whenever `α_k ∈ [0, 1]` and `‖g_k‖ ≤ M` for
`1 ≤ k ≤ t`. -/
theorem norm_optEMAM_le_of_forall
    (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε τ : ℝ)
    (chooseAlpha : ℕ → ℝ → ℝ) (chooseBeta : ℕ → ℝ → ℝ) (chooseGamma : ℝ → ℝ → ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hα : ∀ k : ℕ, 0 ≤ optEMAAlpha stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) ∧
      optEMAAlpha stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) ≤ 1)
    {t : ℕ} (hg : ∀ i : ℕ, 1 ≤ i → i ≤ t →
      ‖optEMAG stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma i‖ ≤ M) :
    ‖optEMAM stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma t‖ ≤ M := by
  let m := optEMAM stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma
  let g := optEMAG stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma
  let α := optEMAAlpha stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma
  change ‖m t‖ ≤ M
  induction t with
  | zero => simpa [m] using hM
  | succ k ih =>
    have hm_rec : m (k + 1) = (1 - α (k + 1)) • m k + α (k + 1) • g (k + 1) := optEMAM_succ ..
    obtain ⟨ha0, ha1⟩ := hα k
    have hm_prev := ih fun i hi1 hik ↦ hg i hi1 (hik.trans (Nat.le_succ k))
    have hg_curr := hg (k + 1) (Nat.succ_pos k) le_rfl
    rw [hm_rec]
    calc ‖(1 - α (k + 1)) • m k + α (k + 1) • g (k + 1)‖
        ≤ ‖(1 - α (k + 1)) • m k‖ + ‖α (k + 1) • g (k + 1)‖ := norm_add_le _ _
      _ = (1 - α (k + 1)) * ‖m k‖ + α (k + 1) * ‖g (k + 1)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha1),
            Real.norm_of_nonneg ha0]
      _ ≤ (1 - α (k + 1)) * M + α (k + 1) * M := by gcongr
      _ = M := by ring

/-- Deterministic second-moment norm bound `‖v_t‖ ≤ M ^ 2` whenever `β_k ∈ [0, 1]` and
`‖g_k‖ ≤ M` for `1 ≤ k ≤ t`. -/
theorem norm_optEMAV_le_of_forall
    (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (θ ε τ : ℝ)
    (chooseAlpha : ℕ → ℝ → ℝ) (chooseBeta : ℕ → ℝ → ℝ) (chooseGamma : ℝ → ℝ → ℝ)
    {M : ℝ}
    (hβ : ∀ k : ℕ, 0 ≤ optEMABeta stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) ∧
      optEMABeta stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) ≤ 1)
    {t : ℕ} (hg : ∀ i : ℕ, 1 ≤ i → i ≤ t →
      ‖optEMAG stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma i‖ ≤ M) :
    ‖optEMAV stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma t‖ ≤ M ^ 2 := by
  let v := optEMAV stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma
  let g := optEMAG stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma
  let β := optEMABeta stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma
  change ‖v t‖ ≤ M ^ 2
  induction t with
  | zero => simpa [v] using sq_nonneg M
  | succ k ih =>
    have hv_rec : v (k + 1) = (1 - β (k + 1)) • v k + β (k + 1) • vecSq (g (k + 1)) :=
      optEMAV_succ ..
    obtain ⟨hb0, hb1⟩ := hβ k
    have hv_prev := ih fun i hi1 hik ↦ hg i hi1 (hik.trans (Nat.le_succ k))
    have hsq_curr : ‖vecSq (g (k + 1))‖ ≤ M ^ 2 :=
      (norm_vecSq_le _).trans (pow_le_pow_left₀ (norm_nonneg _)
        (hg (k + 1) (Nat.succ_pos k) le_rfl) 2)
    rw [hv_rec]
    calc ‖(1 - β (k + 1)) • v k + β (k + 1) • vecSq (g (k + 1))‖
        ≤ ‖(1 - β (k + 1)) • v k‖ + ‖β (k + 1) • vecSq (g (k + 1))‖ := norm_add_le _ _
      _ = (1 - β (k + 1)) * ‖v k‖ + β (k + 1) * ‖vecSq (g (k + 1))‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hb1),
            Real.norm_of_nonneg hb0]
      _ ≤ (1 - β (k + 1)) * M ^ 2 + β (k + 1) * M ^ 2 := by gcongr
      _ = M ^ 2 := by ring

/-- Deterministic iterate drift bound `‖x_t - x_1‖ ≤ t * (θ * M / ε)` when `0 ≤ γ_k ≤ 1` and
`‖g_i‖ ≤ M` for `1 ≤ i ≤ t`. -/
theorem norm_optEMAX_sub_le_of_forall
    (stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) {θ ε τ : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (chooseAlpha : ℕ → ℝ → ℝ) (chooseBeta : ℕ → ℝ → ℝ) (chooseGamma : ℝ → ℝ → ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hα : ∀ k : ℕ, 0 ≤ optEMAAlpha stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) ∧
      optEMAAlpha stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1) ≤ 1)
    (hγ : ∀ k : ℕ, 0 ≤ optEMAGamma stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma k ∧
      optEMAGamma stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma k ≤ 1)
    {t : ℕ} (hg : ∀ i : ℕ, 1 ≤ i → i ≤ t →
      ‖optEMAG stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma i‖ ≤ M) :
    ‖optEMAX stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma t - x₁‖ ≤
      (t : ℝ) * (θ * M / ε) := by
  let x := optEMAX stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma
  let m := optEMAM stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma
  let v := optEMAV stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma
  let γ := optEMAGamma stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma
  change ‖x t - x₁‖ ≤ (t : ℝ) * (θ * M / ε)
  induction t with
  | zero => simp [x]
  | succ k ih =>
    have hg_k : ∀ i : ℕ, 1 ≤ i → i ≤ k →
        ‖optEMAG stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma i‖ ≤ M :=
      fun i hi1 hik ↦ hg i hi1 (hik.trans (Nat.le_succ k))
    have ihk := ih hg_k
    have hm_k : ‖m k‖ ≤ M :=
      norm_optEMAM_le_of_forall stochGrad x₁ ξ θ ε τ chooseAlpha chooseBeta chooseGamma
        hM hα hg_k
    obtain ⟨hg0, hg1⟩ := hγ k
    have hx_rec : x (k + 1) =
        x k - (θ * γ k) • vecDiv (m k) (scalarAddVec ε (vecSqrt (v k))) :=
      optEMAX_succ ..
    have hstep : ‖x (k + 1) - x k‖ ≤ θ * M / ε := by
      rw [hx_rec, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hθ.le hg0)]
      have hdiv := norm_vecDiv_scalarAddVec_sqrt_le hε (m k) (v k)
      calc θ * γ k * ‖vecDiv (m k) (scalarAddVec ε (vecSqrt (v k)))‖
          ≤ θ * 1 * (M / ε) := by
            gcongr
            exact hdiv.trans (div_le_div_of_nonneg_right hm_k hε.le)
        _ = θ * M / ε := by ring
    have htri : ‖x (k + 1) - x₁‖ ≤ ‖x (k + 1) - x k‖ + ‖x k - x₁‖ := by
      simpa [sub_eq_add_neg, add_assoc] using norm_sub_le_norm_sub_add_norm_sub (x (k + 1)) (x k) x₁
    push_cast
    linarith

/-- Almost-sure iterate drift bound `‖x_t - x_1‖ ≤ t * (θ * gHat / ε)` when `0 ≤ γ_k ≤ 1`. -/
theorem ae_norm_optEMAX_sub_le
    {μ : Measure Ω}
    {stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    (x₁ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) {θ ε τ : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    {chooseAlpha : ℕ → ℝ → ℝ} {chooseBeta : ℕ → ℝ → ℝ} {chooseGamma : ℝ → ℝ → ℝ}
    (hα : ∀ ω k, 0 ≤ optEMAAlpha stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma (k + 1) ∧
      optEMAAlpha stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma (k + 1) ≤ 1)
    (hγ : ∀ ω k, 0 ≤ optEMAGamma stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma k ∧
      optEMAGamma stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma k ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t)
      μ gHat)
    (t : ℕ) :
    ∀ᵐ ω ∂μ, ‖optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
      chooseAlpha chooseBeta chooseGamma t - x₁‖ ≤ (t : ℝ) * (θ * gHat / ε) := by
  rcases hasBoundedStochGrad_iff.mp hBG with ⟨hgHat_pos, hBG_bdd⟩
  have h_all : ∀ᵐ ω ∂μ, ∀ i : ℕ, 1 ≤ i → i ≤ t →
      ‖optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma i‖ ≤ gHat := by
    rw [ae_all_iff]
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ t
    · filter_upwards [hBG_bdd i hi.1] with ω hω _ _
      exact hω
    · exact ae_of_all _ fun ω hi1 hit ↦ (hi ⟨hi1, hit⟩).elim
  filter_upwards [h_all] with ω hω
  exact norm_optEMAX_sub_le_of_forall stochGrad x₁ (fun j ↦ ξ j ω) hθ hε chooseAlpha chooseBeta
    chooseGamma hgHat_pos.le (hα ω) (hγ ω) hω

/-- Objective values `f (x_t ω) - fStar` are `μ`-integrable at every iteration `t`. -/
theorem integrable_f_sub_optEMAX [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L fStar : ℝ}
    (hf : Optimization.IsLipschitzGrad L f) (hfF : IsLowerBounded f fStar)
    {stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {gHat : ℝ}
    (hsg : StronglyMeasurable (Function.uncurry stochGrad))
    (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t : ℕ, 1 ≤ t → Measurable[ℱ t] (ξ t)) {θ ε τ : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    {chooseAlpha : ℕ → ℝ → ℝ} {chooseBeta : ℕ → ℝ → ℝ} {chooseGamma : ℝ → ℝ → ℝ}
    (hαm : ∀ k : ℕ, Measurable (chooseAlpha (k + 1)))
    (hβm : ∀ k : ℕ, Measurable (chooseBeta (k + 1)))
    (hγm : Measurable (Function.uncurry chooseGamma))
    (hα : ∀ ω k, 0 ≤ optEMAAlpha stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma (k + 1) ∧
      optEMAAlpha stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma (k + 1) ≤ 1)
    (hγ : ∀ ω k, 0 ≤ optEMAGamma stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma k ∧
      optEMAGamma stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma k ≤ 1)
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t)
      μ gHat)
    (t : ℕ) :
    Integrable (fun ω ↦ f (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
      chooseAlpha chooseBeta chooseGamma t) - fStar) μ := by
  have hx_meas := (optEMA_measurable_all hsg x₁ hξ θ ε τ hαm hβm hγm t).1.mono (ℱ.le t) le_rfl
  have hf_cont : Continuous f := hf.differentiable.continuous
  have hf_sm : AEStronglyMeasurable (fun ω ↦ f (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
      chooseAlpha chooseBeta chooseGamma t) - fStar) μ :=
    ((hf_cont.measurable.comp hx_meas).sub measurable_const).aestronglyMeasurable
  let R : ℝ := (t : ℝ) * (θ * gHat / ε)
  let B : ℝ := max 0 (f x₁ - fStar + ‖gradient f x₁‖ * R + (L / 2) * R ^ 2)
  refine (MemLp.of_bound hf_sm B ?_).integrable one_le_two
  filter_upwards [ae_norm_optEMAX_sub_le x₁ ξ hθ hε hα hγ hBG t] with ω hω
  have hlow : 0 ≤ f (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
      chooseAlpha chooseBeta chooseGamma t) - fStar := sub_nonneg.mpr (isLowerBounded_iff.mp hfF _)
  have hquad := hf.apply_le_quadratic_upper x₁ (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
    chooseAlpha chooseBeta chooseGamma t)
  have hcs : inner ℝ (gradient f x₁) (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
      chooseAlpha chooseBeta chooseGamma t - x₁) ≤
      ‖gradient f x₁‖ * R :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hω (norm_nonneg _))
  have hsq : (L / 2) * ‖optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
      chooseAlpha chooseBeta chooseGamma t - x₁‖ ^ 2 ≤ (L / 2) * R ^ 2 := by
    have hL : 0 ≤ L := hf.nonneg
    gcongr
  rw [Real.norm_of_nonneg hlow]
  exact (show f (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
      chooseAlpha chooseBeta chooseGamma t) - fStar ≤
    f x₁ - fStar + ‖gradient f x₁‖ * R + (L / 2) * R ^ 2 by linarith).trans (le_max_right _ _)

/-- **Uniform random-output expectation identity**: if `R : Ω → ℕ` is uniformly distributed on
`{1, ..., T}` (`1 ≤ T`) and independent of `ℱ T`, and each `φ t` (`1 ≤ t ≤ T`) is `ℱ T`-measurable
and `μ`-integrable, then `E[φ (R ω) ω] = E[(1 / T) ∑_{t=1}^T φ t ω]`. -/
theorem integral_random_index_eq_avg
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {T : ℕ} (hT : 1 ≤ T) {R : Ω → ℕ}
    (hR : Measurable R)
    (hR_indep : Indep (MeasurableSpace.comap R inferInstance) (ℱ T) μ)
    (hR_unif : ∀ t ∈ Finset.Icc 1 T, μ.real {ω | R ω = t} = (T : ℝ)⁻¹)
    {φ : ℕ → Ω → ℝ}
    (hφ_meas : ∀ t ∈ Finset.Icc 1 T, Measurable[ℱ T] (φ t))
    (hφ_int : ∀ t ∈ Finset.Icc 1 T, Integrable (φ t) μ) :
    ∫ ω, φ (R ω) ω ∂μ = ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, φ t ω ∂μ := by
  have hs_meas : ∀ t : ℕ, MeasurableSet {ω | R ω = t} := fun t ↦ hR (measurableSet_singleton t)
  have hdisj : (Finset.Icc 1 T : Set ℕ).PairwiseDisjoint (fun t ↦ {ω | R ω = t}) := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro ω ha hb
    exact hab (ha.symm.trans hb)
  let U : Set Ω := ⋃ t ∈ Finset.Icc 1 T, {ω | R ω = t}
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion _ fun t _ ↦ hs_meas t
  have hU_measure : μ U = 1 := by
    rw [measure_biUnion_finset hdisj (fun t _ ↦ hs_meas t)]
    have hterm : ∀ t ∈ Finset.Icc 1 T, μ {ω | R ω = t} = ENNReal.ofReal (T : ℝ)⁻¹ := fun t ht ↦ by
      rw [← hR_unif t ht, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg T)]
    have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_inv_cancel₀ hT0, ENNReal.ofReal_one]
  have hae_mem : ∀ᵐ ω ∂μ, R ω ∈ Finset.Icc 1 T := by
    have hcompl : μ Uᶜ = 0 := by
      rw [measure_compl hU_meas (measure_ne_top μ U), measure_univ, hU_measure, tsub_self]
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hcompl
    intro hU
    rcases Set.mem_iUnion₂.mp hU with ⟨t, ht, hRt⟩
    exact hω (hRt ▸ ht)
  have hae_eq : (fun ω ↦ φ (R ω) ω) =ᵐ[μ]
      fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ({ω' | R ω' = t}.indicator (φ t)) ω := by
    filter_upwards [hae_mem] with ω hω
    have hsplit : ∑ t ∈ Finset.Icc 1 T, ({ω' | R ω' = t}.indicator (φ t)) ω =
        ({ω' | R ω' = R ω}.indicator (φ (R ω))) ω :=
      Finset.sum_eq_single (R ω)
        (fun t _ hne ↦ Set.indicator_of_notMem (by simpa [Set.mem_ofPred_eq] using hne.symm) _)
        (fun hnot ↦ (hnot hω).elim)
    rw [hsplit, Set.indicator_of_mem rfl]
  have hterm_int : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ ({ω' | R ω' = t}.indicator (φ t)) ω) μ := fun t ht ↦
    (hφ_int t ht).indicator (hs_meas t)
  rw [integral_congr_ae hae_eq, integral_finsetSum _ hterm_int]
  have hsingle : ∀ t ∈ Finset.Icc 1 T,
      ∫ ω, ({ω' | R ω' = t}.indicator (φ t)) ω ∂μ = (T : ℝ)⁻¹ * ∫ ω, φ t ω ∂μ := by
    intro t ht
    rw [integral_indicator (hs_meas t)]
    have hmR : MeasurableSpace.comap R inferInstance ≤ mΩ := hR.comap_le
    have hA : MeasurableSet[MeasurableSpace.comap R inferInstance] {ω | R ω = t} :=
      ⟨{t}, measurableSet_singleton t, rfl⟩
    have hφt : Measurable[mΩ] (φ t) := (hφ_meas t ht).mono (ℱ.le T) le_rfl
    have hind_φ : Indep ((inferInstance : MeasurableSpace ℝ).comap (φ t))
        (MeasurableSpace.comap R inferInstance) μ :=
      indep_of_indep_of_le_left hR_indep.symm (hφ_meas t ht).comap_le
    have hX : Measurable[MeasurableSpace.comap R inferInstance] (fun _ : Ω ↦ ()) := measurable_const
    have hf_sm : StronglyMeasurable (fun p : Unit × ℝ ↦ p.2) := continuous_snd.stronglyMeasurable
    have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      hmR hX hφt hind_φ hf_sm (hφ_int t ht)
    have hmap : ∫ y : ℝ, y ∂(μ.map (φ t)) = ∫ ω, φ t ω ∂μ :=
      integral_map hφt.aemeasurable stronglyMeasurable_id.aestronglyMeasurable
    have hset : ∫ ω in {ω | R ω = t}, μ[φ t | MeasurableSpace.comap R inferInstance] ω ∂μ =
        ∫ ω in {ω | R ω = t}, φ t ω ∂μ :=
      setIntegral_condExp hmR (hφ_int t ht) hA
    have hset_congr :
        ∫ ω in {ω | R ω = t}, μ[φ t | MeasurableSpace.comap R inferInstance] ω ∂μ =
          ∫ ω in {ω | R ω = t}, (∫ ω', φ t ω' ∂μ) ∂μ := by
      refine setIntegral_congr_ae (hs_meas t) ?_
      filter_upwards [hcond] with ω hω _
      rw [hω, hmap]
    rw [← hset, hset_congr, setIntegral_const, smul_eq_mul, hR_unif t ht]
  rw [Finset.sum_congr rfl hsingle, ← Finset.mul_sum,
    ← integral_finsetSum _ (fun t ht ↦ hφ_int t ht), ← integral_const_mul]

end BoundsAndRandomOutput

end Papers.arxiv_2603_09923
