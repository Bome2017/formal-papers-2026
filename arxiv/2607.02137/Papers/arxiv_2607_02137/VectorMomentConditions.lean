/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilie Huang, Wenpin Tang, Xun Yu Zhou,
   "Adaptive Reparametrized Time for Score-Based Diffusion Sampling", arXiv:2607.02137 (v1),
   https://arxiv.org/abs/2607.02137. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Papers.arxiv_2607_02137.MartingaleCharacterization

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Neural-Network Parameterization and Vector Moment Conditions for ART-RL

Formalization of the actor-critic parameterization (`\eqref{eq_parameterization}`) and coupled
vector martingale orthogonality / moment conditions (`\eqref{eq_moment_conditions}`) from Section
5.2 of `main_v1.tex` (`arXiv:2607.02137v1`):
- `paramValue`, `paramPolicy`, `stateTimeToEuclid`, `annScalarEval`, `twoLayerAnn`: neural-network
  value/policy parameterization and canonical `NeuralNetwork.ANN` Euclidean realizations.
- `vecCriticOrthoSum`, `vecActorOrthoSum`, `tendsto_vecCriticOrthoSum_eq_zero`,
  `tendsto_vecActorOrthoSum`: vector martingale orthogonality functionals and convergence via
  Theorem 3 (`MartingaleCharacterization.lean`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set

open scoped NNReal Topology

namespace Papers.arxiv_2607_02137

/-! ### 1. Neural-Network Parameterization and Canonical `ANN` Realization -/

section Parameterization

variable {H Θc Θa : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Critic neural-network parameterization**:
`Vhat^{θ_c}(t, x, ψ) = NN_c(θ_c, t, x, ψ) + lam * t`. -/
@[expose] noncomputable def paramValue (NN_c : Θc → ℝ → H → ℝ → ℝ) (lam : ℝ) (θc : Θc)
    (t : ℝ) (x : H) (ψ : ℝ) : ℝ :=
  NN_c θc t x ψ + lam * t

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
lemma paramValue_def (NN_c : Θc → ℝ → H → ℝ → ℝ) (lam : ℝ) (θc : Θc) :
    paramValue NN_c lam θc = fun t x ψ ↦ NN_c θc t x ψ + lam * t := by rfl

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
@[simp]
lemma paramValue_apply (NN_c : Θc → ℝ → H → ℝ → ℝ) (lam : ℝ) (θc : Θc)
    (t : ℝ) (x : H) (ψ : ℝ) :
    paramValue NN_c lam θc t x ψ = NN_c θc t x ψ + lam * t := by rfl

/-- **Actor Gaussian policy parameterization**:
`πhat^{θ_a}(· | t, x, ψ) = N(NN_a(θ_a, t, x, ψ), lam / ‖Q(x, ψ)‖)`. -/
@[expose] noncomputable def paramPolicy (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_a : Θa → ℝ → H → ℝ → ℝ) (lam : ℝ) (θa : Θa) (t : ℝ) (x : H) (ψ : ℝ) : Measure ℝ :=
  gaussianPolicy T f g Shat (NN_a θa) lam t x ψ

lemma paramPolicy_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_a : Θa → ℝ → H → ℝ → ℝ) (lam : ℝ) (θa : Θa) :
    paramPolicy T f g Shat NN_a lam θa = gaussianPolicy T f g Shat (NN_a θa) lam := by rfl

@[simp]
lemma paramPolicy_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_a : Θa → ℝ → H → ℝ → ℝ) (lam : ℝ) (θa : Θa) (t : ℝ) (x : H) (ψ : ℝ) :
    paramPolicy T f g Shat NN_a lam θa t x ψ =
      gaussianPolicy T f g Shat (NN_a θa) lam t x ψ := by rfl

/-- Every `paramPolicy` is a probability measure on `ℝ`. -/
lemma paramPolicy_isProbabilityMeasure (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (NN_a : Θa → ℝ → H → ℝ → ℝ) (lam : ℝ) (θa : Θa) (t : ℝ) (x : H) (ψ : ℝ) :
    IsProbabilityMeasure (paramPolicy T f g Shat NN_a lam θa t x ψ) := by
  rw [paramPolicy_apply]; exact gaussianPolicy_isProbabilityMeasure T f g Shat (NN_a θa) lam t x ψ

/-- Embed `(t, x, ψ) ∈ ℝ × EuclideanSpace ℝ (Fin d) × ℝ` into `EuclideanSpace ℝ (Fin (d + 2))`
with `t` at index `0`, `x` on middle coordinates, and `ψ` at the last coordinate. -/
@[expose] def stateTimeToEuclid {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ψ : ℝ) :
    EuclideanSpace ℝ (Fin (d + 2)) :=
  WithLp.toLp 2 (Fin.snoc (Fin.cons t x.ofLp) ψ)

lemma stateTimeToEuclid_def {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ψ : ℝ) :
    stateTimeToEuclid t x ψ = WithLp.toLp 2 (Fin.snoc (Fin.cons t x.ofLp) ψ) := by rfl

@[simp]
lemma ofLp_stateTimeToEuclid {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ψ : ℝ) :
    (stateTimeToEuclid t x ψ).ofLp = Fin.snoc (Fin.cons t x.ofLp) ψ := rfl

/-- `stateTimeToEuclid` is continuous jointly in `(t, x, ψ)`. -/
theorem continuous_stateTimeToEuclid {d : ℕ} :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
      stateTimeToEuclid p.1 p.2.1 p.2.2) := by
  dsimp only [stateTimeToEuclid]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 2) ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact continuous_snd.comp continuous_snd
  | cast j =>
    induction j using Fin.cases with
    | zero =>
      simp only [Fin.snoc_castSucc, Fin.cons_zero]
      exact continuous_fst
    | succ k =>
      simp only [Fin.snoc_castSucc, Fin.cons_succ]
      exact (continuous_apply k).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp
        (continuous_fst.comp continuous_snd))

/-- Scalar realization of a `NeuralNetwork.ANN` with `inDim = d + 2` and `outDim = 1` on
`(t, x, ψ) ∈ ℝ × EuclideanSpace ℝ (Fin d) × ℝ`. -/
@[expose] def annScalarEval {d : ℕ} (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hin : Φ.inDim = d + 2) (hout : Φ.outDim = 1)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ψ : ℝ) : ℝ :=
  Φ.realizeEuclidScalar act hin hout (stateTimeToEuclid t x ψ)

lemma annScalarEval_def {d : ℕ} (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hin : Φ.inDim = d + 2) (hout : Φ.outDim = 1)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ψ : ℝ) :
    annScalarEval Φ act hin hout t x ψ =
      Φ.realizeEuclidScalar act hin hout (stateTimeToEuclid t x ψ) := by rfl

/-- For every continuous activation `act`, `annScalarEval` is jointly continuous in `(t, x, ψ)`. -/
theorem continuous_annScalarEval {d : ℕ} (Φ : NeuralNetwork.ANN) {act : ℝ → ℝ}
    (ha : Continuous act) (hin : Φ.inDim = d + 2) (hout : Φ.outDim = 1) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
      annScalarEval Φ act hin hout p.1 p.2.1 p.2.2) :=
  (Φ.continuous_realizeEuclidScalar ha hin hout).comp continuous_stateTimeToEuclid

/-- Concrete depth-2 `NeuralNetwork.ANN` on `ℝ^{d+2}` with fixed first layer `L₁` (`h` hidden
units) and trainable output-layer weights/bias `θ ∈ EuclideanSpace ℝ (Fin (h + 1))`. -/
@[expose] def twoLayerAnn {d h : ℕ} (L₁ : NeuralNetwork.AffineLayer (d + 2) h)
    (θ : EuclideanSpace ℝ (Fin (h + 1))) : NeuralNetwork.ANN :=
  ⟨d + 2, 1, NeuralNetwork.ANNChain.cons L₁
    (NeuralNetwork.ANNChain.single ⟨Matrix.of (fun _ j ↦ θ j.succ), fun _ ↦ θ 0⟩)⟩

lemma twoLayerAnn_def {d h : ℕ} (L₁ : NeuralNetwork.AffineLayer (d + 2) h)
    (θ : EuclideanSpace ℝ (Fin (h + 1))) :
    twoLayerAnn L₁ θ = ⟨d + 2, 1, NeuralNetwork.ANNChain.cons L₁
      (NeuralNetwork.ANNChain.single ⟨Matrix.of (fun _ j ↦ θ j.succ), fun _ ↦ θ 0⟩)⟩ := rfl

@[simp]
lemma twoLayerAnn_inDim {d h : ℕ} (L₁ : NeuralNetwork.AffineLayer (d + 2) h)
    (θ : EuclideanSpace ℝ (Fin (h + 1))) : (twoLayerAnn L₁ θ).inDim = d + 2 := by rfl

@[simp]
lemma twoLayerAnn_outDim {d h : ℕ} (L₁ : NeuralNetwork.AffineLayer (d + 2) h)
    (θ : EuclideanSpace ℝ (Fin (h + 1))) : (twoLayerAnn L₁ θ).outDim = 1 := by rfl

@[simp]
lemma twoLayerAnn_length {d h : ℕ} (L₁ : NeuralNetwork.AffineLayer (d + 2) h)
    (θ : EuclideanSpace ℝ (Fin (h + 1))) : (twoLayerAnn L₁ θ).length = 2 := by rfl

/-- When `0 < h`, `twoLayerAnn L₁ θ` has strictly positive layer dimensions (`HasPosDims`). -/
theorem twoLayerAnn_hasPosDims {d h : ℕ} (hh : 0 < h)
    (L₁ : NeuralNetwork.AffineLayer (d + 2) h) (θ : EuclideanSpace ℝ (Fin (h + 1))) :
    (twoLayerAnn L₁ θ).HasPosDims := by
  rw [twoLayerAnn_def, NeuralNetwork.ANN.hasPosDims_mk, NeuralNetwork.ANNChain.hasPosDims_cons,
    NeuralNetwork.ANNChain.hasPosDims_single]
  exact ⟨Nat.succ_pos _, hh, Nat.one_pos⟩

/-- Closed-form evaluation of `annScalarEval` on `twoLayerAnn L₁ θ`. -/
lemma annScalarEval_twoLayerAnn {d h : ℕ} (L₁ : NeuralNetwork.AffineLayer (d + 2) h)
    (θ : EuclideanSpace ℝ (Fin (h + 1))) (act : ℝ → ℝ)
    {hin : (twoLayerAnn L₁ θ).inDim = d + 2} {hout : (twoLayerAnn L₁ θ).outDim = 1}
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ψ : ℝ) :
    annScalarEval (twoLayerAnn L₁ θ) act hin hout t x ψ =
      (∑ j : Fin h, θ j.succ * act (L₁.eval (stateTimeToEuclid t x ψ).ofLp j)) + θ 0 := rfl

end Parameterization

/-! ### 2. Coupled Vector Moment Conditions (`\eqref{eq_moment_conditions}`) -/

section MomentConditions

variable {H Θc Θa : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Θc] [InnerProductSpace ℝ Θc] [CompleteSpace Θc]
  [NormedAddCommGroup Θa] [InnerProductSpace ℝ Θa] [CompleteSpace Θa]

/-- **Vector critic martingale orthogonality functional**: expectation in `Θc` of the discrete
TD-residual weighted by test gradient `ξ`. -/
noncomputable def vecCriticOrthoSum (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)
    (μ : ℝ → H → ℝ → ℝ) (lam : ℝ) (Vhat : ℝ → H → ℝ → ℝ) (ξ : ℝ → H → ℝ → Θc)
    (s : ℝ) (N : ℕ) (y : H) (φ : ℝ) : Θc :=
  let h := (T - s) / N; let st := rolloutState T f g Shat μ lam s h N y φ
  let ctrl := rolloutControl T f g Shat μ lam s h N y φ
  ∫ ω, ∑ k : Fin N, (Vhat (s + ((k.1 + 1 : ℕ) : ℝ) * h) (st (k.1 + 1) ω).1 (st (k.1 + 1) ω).2 -
      Vhat (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 -
      (‖eulerErrorCoeff T f g Shat (st k.1 ω).1 (st k.1 ω).2‖ * ctrl k.1 ω ^ 2 +
        γ * ctrl k.1 ω) * h) •
    ξ (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 ∂(gaussianNoiseMeasure N)

omit [CompleteSpace H] [CompleteSpace Θc] in
lemma vecCriticOrthoSum_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)
    (μ : ℝ → H → ℝ → ℝ) (lam : ℝ) (Vhat : ℝ → H → ℝ → ℝ) (ξ : ℝ → H → ℝ → Θc) :
    vecCriticOrthoSum T f g Shat γ μ lam Vhat ξ = fun (s : ℝ) (N : ℕ) (y : H) (φ : ℝ) ↦
      let h := (T - s) / N; let st := rolloutState T f g Shat μ lam s h N y φ
      let ctrl := rolloutControl T f g Shat μ lam s h N y φ
      ∫ ω, ∑ k : Fin N, (Vhat (s + ((k.1 + 1 : ℕ) : ℝ) * h) (st (k.1 + 1) ω).1
            (st (k.1 + 1) ω).2 -
          Vhat (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 -
          (‖eulerErrorCoeff T f g Shat (st k.1 ω).1 (st k.1 ω).2‖ * ctrl k.1 ω ^ 2 +
            γ * ctrl k.1 ω) * h) •
        ξ (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 ∂(gaussianNoiseMeasure N) := by rfl

/-- **Vector actor martingale orthogonality functional**: expectation in `Θa` of
`(θ_k - μhat_k)` times the TD-residual weighted by test gradient `η`. -/
noncomputable def vecActorOrthoSum (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)
    (μhat : ℝ → H → ℝ → ℝ) (lam : ℝ) (J : ℝ → H → ℝ → ℝ) (η : ℝ → H → ℝ → Θa)
    (s : ℝ) (N : ℕ) (y : H) (φ : ℝ) : Θa :=
  let h := (T - s) / N; let st := rolloutState T f g Shat μhat lam s h N y φ
  let ctrl := rolloutControl T f g Shat μhat lam s h N y φ
  ∫ ω, ∑ k : Fin N, ((ctrl k.1 ω - μhat (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2) *
      (J (s + ((k.1 + 1 : ℕ) : ℝ) * h) (st (k.1 + 1) ω).1 (st (k.1 + 1) ω).2 -
        J (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 -
        (‖eulerErrorCoeff T f g Shat (st k.1 ω).1 (st k.1 ω).2‖ * ctrl k.1 ω ^ 2 +
          γ * ctrl k.1 ω) * h)) •
    η (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 ∂(gaussianNoiseMeasure N)

omit [CompleteSpace H] [CompleteSpace Θa] in
lemma vecActorOrthoSum_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)
    (μhat : ℝ → H → ℝ → ℝ) (lam : ℝ) (J : ℝ → H → ℝ → ℝ) (η : ℝ → H → ℝ → Θa) :
    vecActorOrthoSum T f g Shat γ μhat lam J η = fun (s : ℝ) (N : ℕ) (y : H) (φ : ℝ) ↦
      let h := (T - s) / N; let st := rolloutState T f g Shat μhat lam s h N y φ
      let ctrl := rolloutControl T f g Shat μhat lam s h N y φ
      ∫ ω, ∑ k : Fin N, ((ctrl k.1 ω - μhat (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2) *
          (J (s + ((k.1 + 1 : ℕ) : ℝ) * h) (st (k.1 + 1) ω).1 (st (k.1 + 1) ω).2 -
            J (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 -
            (‖eulerErrorCoeff T f g Shat (st k.1 ω).1 (st k.1 ω).2‖ * ctrl k.1 ω ^ 2 +
              γ * ctrl k.1 ω) * h)) •
        η (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 ∂(gaussianNoiseMeasure N) := by rfl

omit [CompleteSpace H] in
/-- Inner product of `w : Θc` with `vecCriticOrthoSum` equals the scalar `criticOrthogonalitySum`
tested against `fun t x ψ ↦ inner ℝ w (ξ t x ψ)`. -/
theorem inner_vecCriticOrthoSum_eq (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)
    (μ : ℝ → H → ℝ → ℝ) (lam : ℝ) (Vhat : ℝ → H → ℝ → ℝ) (ξ : ℝ → H → ℝ → Θc)
    (s : ℝ) (N : ℕ) (y : H) (φ : ℝ) (w : Θc)
    (hint : Integrable (fun ω ↦
      let h := (T - s) / N; let st := rolloutState T f g Shat μ lam s h N y φ
      let ctrl := rolloutControl T f g Shat μ lam s h N y φ
      ∑ k : Fin N, (Vhat (s + ((k.1 + 1 : ℕ) : ℝ) * h) (st (k.1 + 1) ω).1 (st (k.1 + 1) ω).2 -
          Vhat (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 -
          (‖eulerErrorCoeff T f g Shat (st k.1 ω).1 (st k.1 ω).2‖ * ctrl k.1 ω ^ 2 +
            γ * ctrl k.1 ω) * h) •
        ξ (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2) (gaussianNoiseMeasure N)) :
    inner ℝ w (vecCriticOrthoSum T f g Shat γ μ lam Vhat ξ s N y φ) =
      criticOrthogonalitySum T f g Shat γ μ lam Vhat
        (fun t x ψ ↦ inner ℝ w (ξ t x ψ)) s N y φ := by
  rw [vecCriticOrthoSum_def, criticOrthogonalitySum_apply]
  dsimp only
  have hcomm := (innerSL ℝ w).integral_comp_comm hint
  simp only [coe_innerSL_apply] at hcomm
  rw [← hcomm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

omit [CompleteSpace H] in
/-- Inner product of `w : Θa` with `vecActorOrthoSum` equals the scalar `actorOrthogonalitySum`
tested against `fun t x ψ ↦ inner ℝ w (η t x ψ)`. -/
theorem inner_vecActorOrthoSum_eq (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)
    (μhat : ℝ → H → ℝ → ℝ) (lam : ℝ) (J : ℝ → H → ℝ → ℝ) (η : ℝ → H → ℝ → Θa)
    (s : ℝ) (N : ℕ) (y : H) (φ : ℝ) (w : Θa)
    (hint : Integrable (fun ω ↦
      let h := (T - s) / N; let st := rolloutState T f g Shat μhat lam s h N y φ
      let ctrl := rolloutControl T f g Shat μhat lam s h N y φ
      ∑ k : Fin N, ((ctrl k.1 ω - μhat (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2) *
          (J (s + ((k.1 + 1 : ℕ) : ℝ) * h) (st (k.1 + 1) ω).1 (st (k.1 + 1) ω).2 -
            J (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 -
            (‖eulerErrorCoeff T f g Shat (st k.1 ω).1 (st k.1 ω).2‖ * ctrl k.1 ω ^ 2 +
              γ * ctrl k.1 ω) * h)) •
        η (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2) (gaussianNoiseMeasure N)) :
    inner ℝ w (vecActorOrthoSum T f g Shat γ μhat lam J η s N y φ) =
      actorOrthogonalitySum T f g Shat γ μhat lam J
        (fun t x ψ ↦ inner ℝ w (η t x ψ)) s N y φ := by
  rw [vecActorOrthoSum_def, actorOrthogonalitySum_apply]
  dsimp only
  have hcomm := (innerSL ℝ w).integral_comp_comm hint
  simp only [coe_innerSL_apply] at hcomm
  rw [← hcomm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

omit [CompleteSpace H] in
private lemma tendsto_of_tendsto_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {u : ℕ → E} {L : E}
    (h : ∀ w : E, Tendsto (fun N ↦ inner ℝ w (u N)) atTop (𝓝 (inner ℝ w L))) :
    Tendsto u atTop (𝓝 L) := by
  let b := stdOrthonormalBasis ℝ E
  have hsum : Tendsto (fun N ↦ ∑ i, inner ℝ (b i) (u N) • b i) atTop
      (𝓝 (∑ i, inner ℝ (b i) L • b i)) :=
    tendsto_finsetSum _ fun i _ ↦ (h (b i)).smul_const (b i)
  simpa only [b.sum_repr'] using hsum

section VectorLimits

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
private lemma continuous_of_lip3_normed {E : Type*} [NormedAddCommGroup E]
    {ξ : ℝ → H → ℝ → E} {L_ξ : ℝ}
    (hξ_lip : ∀ t₁ t₂ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖ξ t₁ x₁ ψ₁ - ξ t₂ x₂ ψ₂‖ ≤ L_ξ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|)) :
    Continuous (fun p : ℝ × H × ℝ ↦ ξ p.1 p.2.1 p.2.2) :=
  Metric.continuous_iff.mpr fun p ε hε ↦ by
    have hpos : (0 : ℝ) < max L_ξ 1 := by positivity
    refine ⟨ε / (3 * max L_ξ 1), div_pos hε (by positivity), fun q hq ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Prod.dist_eq, max_lt_iff, dist_eq_norm,
      Real.dist_eq] at hq
    rw [dist_eq_norm]
    have hd : |q.1 - p.1| + ‖q.2.1 - p.2.1‖ + |q.2.2 - p.2.2| < ε / max L_ξ 1 := by
      have : 3 * (ε / (3 * max L_ξ 1)) = ε / max L_ξ 1 := by field_simp [hpos.ne']
      linarith [hq.1, hq.2.1, hq.2.2]
    exact ((hξ_lip q.1 p.1 q.2.1 p.2.1 q.2.2 p.2.2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))).trans_lt
      ((mul_lt_mul_of_pos_left hd hpos).trans_eq (by field_simp [hpos.ne']))

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
private lemma continuousOn_of_lip_state_comp {E : Type*} [NormedAddCommGroup E]
    {Φ : H → ℝ → E} {L : ℝ}
    (hLip : ∀ x₁ x₂ ψ₁ ψ₂, ‖Φ x₁ ψ₁ - Φ x₂ ψ₂‖ ≤ L * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    {x : ℝ → H} {ψ : ℝ → ℝ} {s : Set ℝ}
    (hx : ContinuousOn x s) (hψ : ContinuousOn ψ s) :
    ContinuousOn (fun t ↦ Φ (x t) (ψ t)) s := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have hpos : (0 : ℝ) < max L 1 := by positivity
  rw [Metric.continuousOn_iff] at hx hψ
  obtain ⟨δ₁, hδ₁, hxδ⟩ := hx t ht (ε / (2 * max L 1)) (div_pos hε (by positivity))
  obtain ⟨δ₂, hδ₂, hψδ⟩ := hψ t ht (ε / (2 * max L 1)) (div_pos hε (by positivity))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t' ht' hdist ↦ ?_⟩
  have hx' := hxδ t' ht' (hdist.trans_le (min_le_left _ _))
  have hψ' := hψδ t' ht' (hdist.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at hx' ⊢
  rw [Real.dist_eq] at hψ'
  have hd : ‖x t' - x t‖ + |ψ t' - ψ t| < ε / max L 1 := by
    have : 2 * (ε / (2 * max L 1)) = ε / max L 1 := by field_simp [hpos.ne']
    linarith
  exact ((hLip _ _ _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by positivity))).trans_lt ((mul_lt_mul_of_pos_left hd hpos).trans_eq
      (by field_simp [hpos.ne']))

private lemma tdRes_step_measurable_and_bound {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {γ : ℝ}
    {μ vbar : ℝ → H → ℝ → ℝ} {lam s₀ s : ℝ} {y : H} {φ : ℝ}
    {c_Q M_Q M_F M_μ M_vt M_vx M_vψ L_vt L_vx L_vψ : ℝ}
    (hs₀s : s₀ ≤ s) (hsT : s < T) (hlam : 0 ≤ lam)
    (hv_c1 : IsStateTimeC1 s₀ T vbar)
    (hc_Q : 0 < c_Q) (hQ_lb : ∀ x ψ, c_Q ≤ ‖eulerErrorCoeff T f g Shat x ψ‖)
    (hQ_bd : ∀ x ψ, ‖eulerErrorCoeff T f g Shat x ψ‖ ≤ M_Q)
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hμ_meas : ∀ t : ℝ, Measurable (fun p : H × ℝ ↦ μ t p.1 p.2))
    (hvt_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun τ ↦ vbar τ x ψ) t| ≤ M_vt)
    (hvx_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), ‖gradient (fun y ↦ vbar t y ψ) x‖ ≤ M_vx)
    (hvψ_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun ψ' ↦ vbar t x ψ') ψ| ≤ M_vψ)
    (hvt_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun τ ↦ vbar τ x₁ ψ₁) t₁ - deriv (fun τ ↦ vbar τ x₂ ψ₂) t₂| ≤
        L_vt * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvx_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖gradient (fun y ↦ vbar t₁ y ψ₁) x₁ - gradient (fun y ↦ vbar t₂ y ψ₂) x₂‖ ≤
        L_vx * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvψ_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun ψ' ↦ vbar t₁ x₁ ψ') ψ₁ - deriv (fun ψ' ↦ vbar t₂ x₂ ψ') ψ₂| ≤
        L_vψ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ A₀ A₁ : ℝ, 0 ≤ A₀ ∧ 0 ≤ A₁ ∧ ∀ k : Fin N,
      let h := (T - s) / N; let st := rolloutState T f g Shat μ lam s h N y φ
      let ctrl := rolloutControl T f g Shat μ lam s h N y φ
      let td := fun ω ↦ (vbar (s + ((k.1 + 1 : ℕ) : ℝ) * h) (st (k.1 + 1) ω).1
            (st (k.1 + 1) ω).2 + lam * (s + ((k.1 + 1 : ℕ) : ℝ) * h)) -
          (vbar (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 + lam * (s + (k.1 : ℝ) * h)) -
          (‖eulerErrorCoeff T f g Shat (st k.1 ω).1 (st k.1 ω).2‖ * ctrl k.1 ω ^ 2 +
            γ * ctrl k.1 ω) * h
      Measurable td ∧ ∀ ω, |td ω| ≤ A₀ + A₁ * ω ⟨k.1, k.2⟩ ^ 2 := by
  have hM_Q : 0 ≤ M_Q := hc_Q.le.trans ((hQ_lb y φ).trans (hQ_bd y φ))
  have hM_F : 0 ≤ M_F := (norm_nonneg _).trans (hF_bd y φ)
  have hM_μ : 0 ≤ M_μ := (abs_nonneg _).trans (hμ_bd s y φ)
  have hM_vt : 0 ≤ M_vt := (abs_nonneg _).trans (hvt_bd s ⟨hs₀s, hsT.le⟩ y φ)
  have hM_vx : 0 ≤ M_vx := (norm_nonneg _).trans (hvx_bd s ⟨hs₀s, hsT.le⟩ y φ)
  have hM_vψ : 0 ≤ M_vψ := (abs_nonneg _).trans (hvψ_bd s ⟨hs₀s, hsT.le⟩ y φ)
  obtain ⟨C_rem, hC_rem, hTaylor⟩ := isStateTimeC1_euler_taylor_rem hv_c1 hvt_lip hvx_lip
    hvψ_lip hM_F
  let h : ℝ := (T - s) / N
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hsT) (Nat.cast_pos.mpr hN)
  let B₀ : ℝ := C_rem * h ^ 2 + h * (M_vt + M_vx * M_F + M_vψ + |lam| + |γ|)
  let B₁ : ℝ := C_rem * h ^ 2 + h * (M_vx * M_F + M_vψ + M_Q + |γ|)
  refine ⟨B₀ + B₁ * (2 * M_μ ^ 2), B₁ * (2 * (lam / c_Q)), by positivity, by positivity, ?_⟩
  intro k
  dsimp only
  have hk_mem := step_time_mem_Icc hs₀s hsT hN k
  have hv_cont := (isStateTimeC1_iff.mp hv_c1).1
  have hst_m := fun j ↦ measurable_rolloutState (T := T) (f := f) (g := g) (Shat := Shat)
    (μ := μ) lam s h N y φ hF_meas hQ_meas (fun _ ↦ hμ_meas _) j
  have hv1_m : Measurable (fun ω ↦
      vbar (s + ((k.1 + 1 : ℕ) : ℝ) * h)
        (rolloutState T f g Shat μ lam s h N y φ (k.1 + 1) ω).1
        (rolloutState T f g Shat μ lam s h N y φ (k.1 + 1) ω).2) :=
    (measurable_slice_continuousOn hv_cont hk_mem.2).comp (hst_m (k.1 + 1))
  have hv0_m : Measurable (fun ω ↦
      vbar (s + (k.1 : ℝ) * h)
        (rolloutState T f g Shat μ lam s h N y φ k.1 ω).1
        (rolloutState T f g Shat μ lam s h N y φ k.1 ω).2) :=
    (measurable_slice_continuousOn hv_cont hk_mem.1).comp (hst_m k.1)
  have hctrl_m : Measurable (fun ω ↦
      rolloutControl T f g Shat μ lam s h N y φ k.1 ω) := by
    have heq : (fun ω ↦ rolloutControl T f g Shat μ lam s h N y φ k.1 ω) =
        fun ω ↦ μ (s + (k.1 : ℝ) * h)
            (rolloutState T f g Shat μ lam s h N y φ k.1 ω).1
            (rolloutState T f g Shat μ lam s h N y φ k.1 ω).2 +
          Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat
            (rolloutState T f g Shat μ lam s h N y φ k.1 ω).1
            (rolloutState T f g Shat μ lam s h N y φ k.1 ω).2‖) * ω ⟨k.1, k.2⟩ :=
      funext fun ω ↦ by rw [rolloutControl_apply]; simp [k.2]
    rw [heq]
    exact ((hμ_meas _).comp (hst_m k.1)).add
      ((Real.continuous_sqrt.measurable.comp (measurable_const.div
        (continuous_norm.measurable.comp (hQ_meas.comp (hst_m k.1))))).mul
        (measurable_pi_apply _))
  have hq_m : Measurable (fun ω ↦
      ‖eulerErrorCoeff T f g Shat
        (rolloutState T f g Shat μ lam s h N y φ k.1 ω).1
        (rolloutState T f g Shat μ lam s h N y φ k.1 ω).2‖) :=
    continuous_norm.measurable.comp (hQ_meas.comp (hst_m k.1))
  refine ⟨((hv1_m.add measurable_const).sub (hv0_m.add measurable_const)).sub
    (((hq_m.mul (hctrl_m.pow_const 2)).add (measurable_const.mul hctrl_m)).mul
      measurable_const), fun ω ↦ ?_⟩
  let st := rolloutState T f g Shat μ lam s h N y φ k.1 ω
  let θ := rolloutControl T f g Shat μ lam s h N y φ k.1 ω
  let tk := s + (k.1 : ℝ) * h
  have htk1 : s + ((k.1 + 1 : ℕ) : ℝ) * h = tk + h := by dsimp only [tk]; push_cast; ring
  have hsucc : rolloutState T f g Shat μ lam s h N y φ (k.1 + 1) ω =
      (st.1 + h • (θ • probFlowField T f g Shat st.1 st.2), st.2 + h * θ) := by
    dsimp only [st, θ]; rw [rolloutState_succ, rolloutStep_apply, rolloutControl_apply]
  have hrem := hTaylor (t := tk) (h := h) (x := st.1) (v := probFlowField T f g Shat st.1 st.2)
    (ψ := st.2) (θ := θ) hk_mem.1 (htk1 ▸ hk_mem.2) hh_pos.le (hF_bd st.1 st.2)
  have hlin : h * |deriv (fun τ ↦ vbar τ st.1 st.2) tk +
      inner ℝ (gradient (fun z ↦ vbar tk z st.2) st.1)
        (θ • probFlowField T f g Shat st.1 st.2) +
      deriv (fun ψ' ↦ vbar tk st.1 ψ') st.2 * θ| ≤
      h * (M_vt + (M_vx * M_F + M_vψ) * |θ|) := by
    refine mul_le_mul_of_nonneg_left ?_ hh_pos.le
    rw [add_mul, ← add_assoc]
    have h2 : |inner ℝ (gradient (fun z ↦ vbar tk z st.2) st.1)
        (θ • probFlowField T f g Shat st.1 st.2)| ≤ M_vx * M_F * |θ| := by
      rw [inner_smul_right, abs_mul]
      have h1 := (abs_real_inner_le_norm (gradient (fun z ↦ vbar tk z st.2) st.1)
        (probFlowField T f g Shat st.1 st.2)).trans
        (mul_le_mul (hvx_bd tk hk_mem.1 st.1 st.2) (hF_bd st.1 st.2) (norm_nonneg _) hM_vx)
      exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (by ring)
    have h3 : |deriv (fun ψ' ↦ vbar tk st.1 ψ') st.2 * θ| ≤ M_vψ * |θ| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hvψ_bd tk hk_mem.1 st.1 st.2) (abs_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (hvt_bd tk hk_mem.1 st.1 st.2) h2)) h3)
  have hcost : |(‖eulerErrorCoeff T f g Shat st.1 st.2‖ * θ ^ 2 + γ * θ) * h| ≤
      h * (M_Q * θ ^ 2 + |γ| * |θ|) := by
    rw [abs_mul, abs_of_nonneg hh_pos.le, mul_comm _ h]
    have hc1 : |‖eulerErrorCoeff T f g Shat st.1 st.2‖ * θ ^ 2| ≤ M_Q * θ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg _), abs_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (hQ_bd st.1 st.2) (sq_nonneg _)
    have hc2 : |γ * θ| ≤ |γ| * |θ| := (abs_mul γ θ).le
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hc1 hc2)) hh_pos.le
  have hθ_abs : |θ| ≤ 1 + θ ^ 2 := by nlinarith [sq_abs θ, sq_nonneg (|θ| - 1)]
  have hθ_sq : θ ^ 2 ≤ 2 * M_μ ^ 2 + 2 * (lam / c_Q) * ω ⟨k.1, k.2⟩ ^ 2 := by
    have hθ_eq : θ = μ tk st.1 st.2 +
        Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat st.1 st.2‖) * ω ⟨k.1, k.2⟩ := by
      dsimp only [θ, st, tk]; rw [rolloutControl_apply]; simp [k.2]
    have hμ_sq : μ tk st.1 st.2 ^ 2 ≤ M_μ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hμ_bd tk st.1 st.2) 2
    have hσ_sq : Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat st.1 st.2‖) ^ 2 ≤ lam / c_Q := by
      rw [Real.sq_sqrt (div_nonneg hlam (norm_nonneg _))]
      exact div_le_div_of_nonneg_left hlam hc_Q (hQ_lb st.1 st.2)
    rw [hθ_eq]
    calc (μ tk st.1 st.2 +
            Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat st.1 st.2‖) * ω ⟨k.1, k.2⟩) ^ 2
      _ ≤ 2 * μ tk st.1 st.2 ^ 2 +
            2 * (Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat st.1 st.2‖) ^ 2 *
              ω ⟨k.1, k.2⟩ ^ 2) := by
          nlinarith [sq_nonneg (μ tk st.1 st.2 -
            Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat st.1 st.2‖) * ω ⟨k.1, k.2⟩)]
      _ ≤ 2 * M_μ ^ 2 + 2 * (lam / c_Q) * ω ⟨k.1, k.2⟩ ^ 2 := by
          nlinarith [sq_nonneg (ω ⟨k.1, k.2⟩)]
  have hlam_eq : (vbar (s + ((k.1 + 1 : ℕ) : ℝ) * h)
        (rolloutState T f g Shat μ lam s h N y φ (k.1 + 1) ω).1
        (rolloutState T f g Shat μ lam s h N y φ (k.1 + 1) ω).2 +
      lam * (s + ((k.1 + 1 : ℕ) : ℝ) * h)) -
      (vbar (s + (k.1 : ℝ) * h) st.1 st.2 + lam * (s + (k.1 : ℝ) * h)) -
      (‖eulerErrorCoeff T f g Shat st.1 st.2‖ * θ ^ 2 + γ * θ) * h =
      (vbar (tk + h) (st.1 + h • (θ • probFlowField T f g Shat st.1 st.2)) (st.2 + h * θ) -
        vbar tk st.1 st.2 - h * (deriv (fun τ ↦ vbar τ st.1 st.2) tk +
          inner ℝ (gradient (fun z ↦ vbar tk z st.2) st.1)
            (θ • probFlowField T f g Shat st.1 st.2) +
          deriv (fun ψ' ↦ vbar tk st.1 ψ') st.2 * θ)) +
      h * (deriv (fun τ ↦ vbar τ st.1 st.2) tk +
          inner ℝ (gradient (fun z ↦ vbar tk z st.2) st.1)
            (θ • probFlowField T f g Shat st.1 st.2) +
          deriv (fun ψ' ↦ vbar tk st.1 ψ') st.2 * θ) +
      lam * h - (‖eulerErrorCoeff T f g Shat st.1 st.2‖ * θ ^ 2 + γ * θ) * h := by
    rw [htk1, hsucc]; ring
  rw [hlam_eq]
  have htri : |vbar (tk + h) (st.1 + h • (θ • probFlowField T f g Shat st.1 st.2))
      (st.2 + h * θ) - vbar tk st.1 st.2 - h * (deriv (fun τ ↦ vbar τ st.1 st.2) tk +
        inner ℝ (gradient (fun z ↦ vbar tk z st.2) st.1)
          (θ • probFlowField T f g Shat st.1 st.2) +
        deriv (fun ψ' ↦ vbar tk st.1 ψ') st.2 * θ) +
      h * (deriv (fun τ ↦ vbar τ st.1 st.2) tk +
        inner ℝ (gradient (fun z ↦ vbar tk z st.2) st.1)
          (θ • probFlowField T f g Shat st.1 st.2) +
        deriv (fun ψ' ↦ vbar tk st.1 ψ') st.2 * θ) +
      lam * h - (‖eulerErrorCoeff T f g Shat st.1 st.2‖ * θ ^ 2 + γ * θ) * h| ≤
      C_rem * h ^ 2 * (1 + θ ^ 2) + h * (M_vt + (M_vx * M_F + M_vψ) * |θ|) +
        |lam| * h + h * (M_Q * θ ^ 2 + |γ| * |θ|) := by
    have h_diff := abs_sub
      (vbar (tk + h) (st.1 + h • (θ • probFlowField T f g Shat st.1 st.2)) (st.2 + h * θ) -
        vbar tk st.1 st.2 - h * (deriv (fun τ ↦ vbar τ st.1 st.2) tk +
          inner ℝ (gradient (fun z ↦ vbar tk z st.2) st.1)
            (θ • probFlowField T f g Shat st.1 st.2) +
          deriv (fun ψ' ↦ vbar tk st.1 ψ') st.2 * θ) +
        h * (deriv (fun τ ↦ vbar τ st.1 st.2) tk +
          inner ℝ (gradient (fun z ↦ vbar tk z st.2) st.1)
            (θ • probFlowField T f g Shat st.1 st.2) +
          deriv (fun ψ' ↦ vbar tk st.1 ψ') st.2 * θ) +
        lam * h)
      ((‖eulerErrorCoeff T f g Shat st.1 st.2‖ * θ ^ 2 + γ * θ) * h)
    have h_abs1 : |h * (deriv (fun τ ↦ vbar τ st.1 st.2) tk +
          inner ℝ (gradient (fun z ↦ vbar tk z st.2) st.1)
            (θ • probFlowField T f g Shat st.1 st.2) +
          deriv (fun ψ' ↦ vbar tk st.1 ψ') st.2 * θ)| ≤
        h * (M_vt + (M_vx * M_F + M_vψ) * |θ|) := by
      rwa [abs_mul, abs_of_nonneg hh_pos.le]
    have h_abs2 : |lam * h| = |lam| * h := by rw [abs_mul, abs_of_nonneg hh_pos.le]
    have h_sum1 := (abs_add_le _ _).trans (add_le_add hrem h_abs1)
    have h_sum2 := (abs_add_le _ _).trans (add_le_add h_sum1 h_abs2.le)
    linarith [h_diff, h_sum2, hcost]
  calc _ ≤ C_rem * h ^ 2 * (1 + θ ^ 2) + h * (M_vt + (M_vx * M_F + M_vψ) * |θ|) +
        |lam| * h + h * (M_Q * θ ^ 2 + |γ| * |θ|) := htri
    _ ≤ B₀ + B₁ * θ ^ 2 := by
        have hmix : h * (M_vx * M_F + M_vψ + |γ|) * |θ| ≤
            h * (M_vx * M_F + M_vψ + |γ|) * (1 + θ ^ 2) :=
          mul_le_mul_of_nonneg_left hθ_abs (by positivity)
        dsimp only [B₀, B₁]
        linarith
    _ ≤ B₀ + B₁ * (2 * M_μ ^ 2) + B₁ * (2 * (lam / c_Q)) * ω ⟨k.1, k.2⟩ ^ 2 := by
        have hB1 : 0 ≤ B₁ := by positivity
        nlinarith [hθ_sq]

private lemma integrable_vecCriticOrthoSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {γ : ℝ} {μ vbar : ℝ → H → ℝ → ℝ}
    {ξ : ℝ → H → ℝ → E} {lam s₀ s : ℝ} {y : H} {φ : ℝ}
    {c_Q M_Q M_F M_μ M_vt M_vx M_vψ L_vt L_vx L_vψ M_ξ L_ξ : ℝ}
    (hs₀s : s₀ ≤ s) (hsT : s ≤ T) (hlam : 0 ≤ lam) (hv_c1 : IsStateTimeC1 s₀ T vbar)
    (hc_Q : 0 < c_Q) (hQ_lb : ∀ x ψ, c_Q ≤ ‖eulerErrorCoeff T f g Shat x ψ‖)
    (hQ_bd : ∀ x ψ, ‖eulerErrorCoeff T f g Shat x ψ‖ ≤ M_Q)
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hμ_meas : ∀ t : ℝ, Measurable (fun p : H × ℝ ↦ μ t p.1 p.2))
    (hvt_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun τ ↦ vbar τ x ψ) t| ≤ M_vt)
    (hvx_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), ‖gradient (fun y ↦ vbar t y ψ) x‖ ≤ M_vx)
    (hvψ_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun ψ' ↦ vbar t x ψ') ψ| ≤ M_vψ)
    (hvt_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun τ ↦ vbar τ x₁ ψ₁) t₁ - deriv (fun τ ↦ vbar τ x₂ ψ₂) t₂| ≤
        L_vt * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvx_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖gradient (fun y ↦ vbar t₁ y ψ₁) x₁ - gradient (fun y ↦ vbar t₂ y ψ₂) x₂‖ ≤
        L_vx * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvψ_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun ψ' ↦ vbar t₁ x₁ ψ') ψ₁ - deriv (fun ψ' ↦ vbar t₂ x₂ ψ') ψ₂| ≤
        L_vψ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hξ_bd : ∀ t (x : H) (ψ : ℝ), ‖ξ t x ψ‖ ≤ M_ξ)
    (hξ_lip : ∀ t₁ t₂ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖ξ t₁ x₁ ψ₁ - ξ t₂ x₂ ψ₂‖ ≤ L_ξ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (N : ℕ) :
    Integrable (fun ω ↦
      let h := (T - s) / N; let st := rolloutState T f g Shat μ lam s h N y φ
      let ctrl := rolloutControl T f g Shat μ lam s h N y φ
      ∑ k : Fin N, ((vbar (s + ((k.1 + 1 : ℕ) : ℝ) * h) (st (k.1 + 1) ω).1
              (st (k.1 + 1) ω).2 + lam * (s + ((k.1 + 1 : ℕ) : ℝ) * h)) -
          (vbar (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 + lam * (s + (k.1 : ℝ) * h)) -
          (‖eulerErrorCoeff T f g Shat (st k.1 ω).1 (st k.1 ω).2‖ * ctrl k.1 ω ^ 2 +
            γ * ctrl k.1 ω) * h) •
        ξ (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2) (gaussianNoiseMeasure N) := by
  rcases eq_or_lt_of_le hsT with rfl | hsT_lt
  · simp [rolloutState_step_zero]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  obtain ⟨A₀, A₁, hA₀, hA₁, htd⟩ := tdRes_step_measurable_and_bound (γ := γ) hs₀s hsT_lt hlam
    hv_c1 hc_Q hQ_lb hQ_bd hQ_meas hF_bd hF_meas hμ_bd hμ_meas hvt_bd hvx_bd hvψ_bd
    hvt_lip hvx_lip hvψ_lip hN
  have hM_ξ : 0 ≤ M_ξ := (norm_nonneg _).trans (hξ_bd s y φ)
  have hξ_cont : Continuous (fun p : ℝ × H × ℝ ↦ ξ p.1 p.2.1 p.2.2) :=
    continuous_of_lip3_normed hξ_lip
  refine integrable_finsetSum _ fun k _ ↦ ?_
  have htd_m := (htd k).1
  have htd_bd := (htd k).2
  have hst_m := measurable_rolloutState (T := T) (f := f) (g := g) (Shat := Shat) (μ := μ) lam s
    ((T - s) / N) N y φ hF_meas hQ_meas (fun _ ↦ hμ_meas _) k.1
  have hξ_aesm : AEStronglyMeasurable (fun ω ↦ ξ (s + (k.1 : ℝ) * ((T - s) / N))
      (rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω).1
      (rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω).2)
      (gaussianNoiseMeasure N) :=
    (hξ_cont.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable
      hst_m.aestronglyMeasurable
  have hdom : Integrable (fun ω : Fin N → ℝ ↦ (A₀ * M_ξ) + (A₁ * M_ξ) * ω ⟨k.1, k.2⟩ ^ 2)
      (gaussianNoiseMeasure N) :=
    (integrable_const _).add ((integrable_pow_gaussianNoise ⟨k.1, k.2⟩ 2).const_mul _)
  refine hdom.mono' (htd_m.aestronglyMeasurable.smul hξ_aesm)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul (htd_bd ω) (hξ_bd _ _ _) (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma integrable_vecActorOrthoSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {γ : ℝ} {μhat vbar : ℝ → H → ℝ → ℝ}
    {η : ℝ → H → ℝ → E} {lam s₀ s : ℝ} {y : H} {φ : ℝ}
    {c_Q M_Q M_F M_μ M_vt M_vx M_vψ L_vt L_vx L_vψ M_η L_η : ℝ}
    (hs₀s : s₀ ≤ s) (hsT : s ≤ T) (hlam : 0 ≤ lam) (hv_c1 : IsStateTimeC1 s₀ T vbar)
    (hc_Q : 0 < c_Q) (hQ_lb : ∀ x ψ, c_Q ≤ ‖eulerErrorCoeff T f g Shat x ψ‖)
    (hQ_bd : ∀ x ψ, ‖eulerErrorCoeff T f g Shat x ψ‖ ≤ M_Q)
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hμ_bd : ∀ t x ψ, |μhat t x ψ| ≤ M_μ)
    (hμ_meas : ∀ t : ℝ, Measurable (fun p : H × ℝ ↦ μhat t p.1 p.2))
    (hvt_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun τ ↦ vbar τ x ψ) t| ≤ M_vt)
    (hvx_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), ‖gradient (fun y ↦ vbar t y ψ) x‖ ≤ M_vx)
    (hvψ_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun ψ' ↦ vbar t x ψ') ψ| ≤ M_vψ)
    (hvt_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun τ ↦ vbar τ x₁ ψ₁) t₁ - deriv (fun τ ↦ vbar τ x₂ ψ₂) t₂| ≤
        L_vt * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvx_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖gradient (fun y ↦ vbar t₁ y ψ₁) x₁ - gradient (fun y ↦ vbar t₂ y ψ₂) x₂‖ ≤
        L_vx * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvψ_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun ψ' ↦ vbar t₁ x₁ ψ') ψ₁ - deriv (fun ψ' ↦ vbar t₂ x₂ ψ') ψ₂| ≤
        L_vψ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hη_bd : ∀ t (x : H) (ψ : ℝ), ‖η t x ψ‖ ≤ M_η)
    (hη_lip : ∀ t₁ t₂ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖η t₁ x₁ ψ₁ - η t₂ x₂ ψ₂‖ ≤ L_η * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (N : ℕ) :
    Integrable (fun ω ↦
      let h := (T - s) / N; let st := rolloutState T f g Shat μhat lam s h N y φ
      let ctrl := rolloutControl T f g Shat μhat lam s h N y φ
      ∑ k : Fin N, ((ctrl k.1 ω - μhat (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2) *
          ((vbar (s + ((k.1 + 1 : ℕ) : ℝ) * h) (st (k.1 + 1) ω).1
              (st (k.1 + 1) ω).2 + lam * (s + ((k.1 + 1 : ℕ) : ℝ) * h)) -
            (vbar (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 + lam * (s + (k.1 : ℝ) * h)) -
            (‖eulerErrorCoeff T f g Shat (st k.1 ω).1 (st k.1 ω).2‖ * ctrl k.1 ω ^ 2 +
              γ * ctrl k.1 ω) * h)) •
        η (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2) (gaussianNoiseMeasure N) := by
  rcases eq_or_lt_of_le hsT with rfl | hsT_lt
  · simp [rolloutState_step_zero]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  obtain ⟨A₀, A₁, hA₀, hA₁, htd⟩ := tdRes_step_measurable_and_bound (γ := γ) hs₀s hsT_lt hlam
    hv_c1 hc_Q hQ_lb hQ_bd hQ_meas hF_bd hF_meas hμ_bd hμ_meas hvt_bd hvx_bd hvψ_bd
    hvt_lip hvx_lip hvψ_lip hN
  have hM_η : 0 ≤ M_η := (norm_nonneg _).trans (hη_bd s y φ)
  have hη_cont : Continuous (fun p : ℝ × H × ℝ ↦ η p.1 p.2.1 p.2.2) :=
    continuous_of_lip3_normed hη_lip
  let M_σ : ℝ := Real.sqrt (lam / c_Q)
  refine integrable_finsetSum _ fun k _ ↦ ?_
  have htd_m := (htd k).1
  have htd_bd := (htd k).2
  have hst_m := measurable_rolloutState (T := T) (f := f) (g := g) (Shat := Shat) (μ := μhat)
    lam s ((T - s) / N) N y φ hF_meas hQ_meas (fun _ ↦ hμ_meas _) k.1
  have hdiff_m : Measurable (fun ω ↦
      rolloutControl T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω -
        μhat (s + (k.1 : ℝ) * ((T - s) / N))
          (rolloutState T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω).1
          (rolloutState T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω).2) := by
    have heq : (fun ω ↦ rolloutControl T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω -
          μhat (s + (k.1 : ℝ) * ((T - s) / N))
            (rolloutState T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω).1
            (rolloutState T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω).2) =
        fun ω ↦ Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat
          (rolloutState T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω).1
          (rolloutState T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω).2‖) *
          ω ⟨k.1, k.2⟩ :=
      funext fun ω ↦ by rw [rolloutControl_apply]; simp [k.2]
    rw [heq]
    exact (Real.continuous_sqrt.measurable.comp (measurable_const.div
      (continuous_norm.measurable.comp (hQ_meas.comp hst_m)))).mul (measurable_pi_apply _)
  have hη_aesm : AEStronglyMeasurable (fun ω ↦ η (s + (k.1 : ℝ) * ((T - s) / N))
      (rolloutState T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω).1
      (rolloutState T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω).2)
      (gaussianNoiseMeasure N) :=
    (hη_cont.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable
      hst_m.aestronglyMeasurable
  let C_bnd : ℝ := M_σ * (A₀ + A₁) * M_η
  have hdom : Integrable (fun ω : Fin N → ℝ ↦ C_bnd + C_bnd * ω ⟨k.1, k.2⟩ ^ 4)
      (gaussianNoiseMeasure N) :=
    (integrable_const _).add ((integrable_pow_gaussianNoise ⟨k.1, k.2⟩ 4).const_mul _)
  refine hdom.mono' ((hdiff_m.mul htd_m).aestronglyMeasurable.smul hη_aesm)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hdiff_bd : |rolloutControl T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω -
      μhat (s + (k.1 : ℝ) * ((T - s) / N))
        (rolloutState T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω).1
        (rolloutState T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω).2| ≤
      M_σ * |ω ⟨k.1, k.2⟩| := by
    rw [rolloutControl_apply]; simp only [k.2, ↓reduceDIte, add_sub_cancel_left]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left hlam hc_Q (hQ_lb _ _))) (abs_nonneg _)
  let z := ω ⟨k.1, k.2⟩
  have hz4 : z ^ 4 = |z| ^ 4 := by rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, ← sq_abs z]; ring
  have hz1 : |z| ≤ 1 + z ^ 4 := by
    rcases le_total |z| 1 with h1 | h1
    · exact h1.trans (le_add_of_nonneg_right (by positivity))
    · have hpow : |z| ≤ |z| ^ 4 := by
        calc |z| = |z| * 1 := (mul_one _).symm
          _ ≤ |z| * |z| ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1) (abs_nonneg _)
          _ = |z| ^ 4 := by ring
      rw [hz4]; exact hpow.trans (le_add_of_nonneg_left zero_le_one)
  have hz3 : |z| ^ 3 ≤ 1 + z ^ 4 := by
    rcases le_total |z| 1 with h1 | h1
    · exact (pow_le_one₀ (abs_nonneg _) h1).trans (le_add_of_nonneg_right (by positivity))
    · have hpow : |z| ^ 3 ≤ |z| ^ 4 := by
        calc |z| ^ 3 = |z| ^ 3 * 1 := (mul_one _).symm
          _ ≤ |z| ^ 3 * |z| := mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg _) 3)
          _ = |z| ^ 4 := by ring
      rw [hz4]; exact hpow.trans (le_add_of_nonneg_left zero_le_one)
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  calc (|rolloutControl T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω - _| * |_|) * ‖_‖
    _ ≤ (M_σ * |z| * (A₀ + A₁ * z ^ 2)) * M_η :=
        mul_le_mul (mul_le_mul hdiff_bd (htd_bd ω) (abs_nonneg _) (by positivity))
          (hη_bd _ _ _) (norm_nonneg _) (by positivity)
    _ = M_σ * M_η * (A₀ * |z| + A₁ * |z| ^ 3) := by
        rw [show z ^ 2 = |z| ^ 2 from (sq_abs z).symm]; ring
    _ ≤ M_σ * M_η * (A₀ * (1 + z ^ 4) + A₁ * (1 + z ^ 4)) := by
        gcongr
    _ = C_bnd + C_bnd * z ^ 4 := by dsimp only [C_bnd]; ring

/-- **Critic moment condition convergence (weak form)**: when `vbar` solves
`IsPolicyEvalPDESolution` with bounded Lipschitz partials and `ξ : ℝ → H → ℝ → Θc` is bounded
Lipschitz, every component `inner ℝ w (vecCriticOrthoSum ...)` converges to `0`. -/
theorem tendsto_inner_vecCriticOrthoSum_eq_zero {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {γ : ℝ} {μ vbar : ℝ → H → ℝ → ℝ} {ξ : ℝ → H → ℝ → Θc} {lam s₀ s : ℝ} {y : H} {φ : ℝ}
    {c_Q M_Q M_F M_μ M_vt M_vx M_vψ L_vt L_vx L_vψ L_t M_ξ L_ξ : ℝ}
    (hs₀s : s₀ ≤ s) (hsT : s ≤ T) (hlam : 0 ≤ lam)
    (hv : IsPolicyEvalPDESolution T f g Shat γ μ s₀ vbar)
    (hc_Q : 0 < c_Q) (hQ_lb : ∀ x ψ, c_Q ≤ ‖eulerErrorCoeff T f g Shat x ψ‖)
    (hQ_bd : ∀ x ψ, ‖eulerErrorCoeff T f g Shat x ψ‖ ≤ M_Q)
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hμ_meas : ∀ t : ℝ, Measurable (fun p : H × ℝ ↦ μ t p.1 p.2))
    (hμ_lip_time : ∀ t₁ t₂ x ψ, |μ t₁ x ψ - μ t₂ x ψ| ≤ L_t * |t₁ - t₂|)
    (hvt_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun τ ↦ vbar τ x ψ) t| ≤ M_vt)
    (hvx_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), ‖gradient (fun y ↦ vbar t y ψ) x‖ ≤ M_vx)
    (hvψ_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun ψ' ↦ vbar t x ψ') ψ| ≤ M_vψ)
    (hvt_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun τ ↦ vbar τ x₁ ψ₁) t₁ - deriv (fun τ ↦ vbar τ x₂ ψ₂) t₂| ≤
        L_vt * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvx_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖gradient (fun y ↦ vbar t₁ y ψ₁) x₁ - gradient (fun y ↦ vbar t₂ y ψ₂) x₂‖ ≤
        L_vx * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvψ_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun ψ' ↦ vbar t₁ x₁ ψ') ψ₁ - deriv (fun ψ' ↦ vbar t₂ x₂ ψ') ψ₂| ≤
        L_vψ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hξ_bd : ∀ t (x : H) (ψ : ℝ), ‖ξ t x ψ‖ ≤ M_ξ)
    (hξ_lip : ∀ t₁ t₂ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖ξ t₁ x₁ ψ₁ - ξ t₂ x₂ ψ₂‖ ≤ L_ξ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (w : Θc) :
    Tendsto (fun N : ℕ ↦ inner ℝ w (vecCriticOrthoSum T f g Shat γ μ lam
        (fun t x ψ ↦ vbar t x ψ + lam * t) ξ s N y φ))
      atTop (𝓝 (0 : ℝ)) := by
  have hint := fun N ↦ integrable_vecCriticOrthoSum (γ := γ) (y := y) (φ := φ) hs₀s hsT hlam
    (isPolicyEvalPDESolution_iff.mp hv).1 hc_Q hQ_lb hQ_bd hQ_meas hF_bd hF_meas hμ_bd hμ_meas
    hvt_bd hvx_bd hvψ_bd hvt_lip hvx_lip hvψ_lip hξ_bd hξ_lip N
  simp_rw [fun N ↦ inner_vecCriticOrthoSum_eq T f g Shat γ μ lam
    (fun t x ψ ↦ vbar t x ψ + lam * t) ξ s N y φ w (hint N)]
  exact tendsto_criticOrthogonalitySum_eq_zero_of_pde hs₀s hsT hlam hv hc_Q hQ_lb hQ_bd hQ_meas
    hF_bd hF_meas hμ_bd hμ_meas hμ_lip_time hvt_bd hvx_bd hvψ_bd hvt_lip hvx_lip hvψ_lip
    (M_ξ := ‖w‖ * M_ξ) (L_ξ := ‖w‖ * L_ξ)
    (fun t x ψ ↦ (abs_real_inner_le_norm w _).trans (mul_le_mul_of_nonneg_left (hξ_bd t x ψ)
      (norm_nonneg w)))
    (fun t₁ t₂ x₁ x₂ ψ₁ ψ₂ ↦ by
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm w _).trans ((mul_le_mul_of_nonneg_left (hξ_lip _ _ _ _ _ _)
        (norm_nonneg w)).trans_eq (mul_assoc _ _ _).symm))

/-- **Critic moment condition convergence (norm form in finite-dimensional `Θc`)**:
`vecCriticOrthoSum` converges to `0` as `N → ∞`. -/
theorem tendsto_vecCriticOrthoSum_eq_zero [FiniteDimensional ℝ Θc] {T : ℝ} {f g : ℝ → ℝ}
    {Shat : ℝ → H → H} {γ : ℝ} {μ vbar : ℝ → H → ℝ → ℝ} {ξ : ℝ → H → ℝ → Θc}
    {lam s₀ s : ℝ} {y : H} {φ : ℝ}
    {c_Q M_Q M_F M_μ M_vt M_vx M_vψ L_vt L_vx L_vψ L_t M_ξ L_ξ : ℝ}
    (hs₀s : s₀ ≤ s) (hsT : s ≤ T) (hlam : 0 ≤ lam)
    (hv : IsPolicyEvalPDESolution T f g Shat γ μ s₀ vbar)
    (hc_Q : 0 < c_Q) (hQ_lb : ∀ x ψ, c_Q ≤ ‖eulerErrorCoeff T f g Shat x ψ‖)
    (hQ_bd : ∀ x ψ, ‖eulerErrorCoeff T f g Shat x ψ‖ ≤ M_Q)
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hμ_meas : ∀ t : ℝ, Measurable (fun p : H × ℝ ↦ μ t p.1 p.2))
    (hμ_lip_time : ∀ t₁ t₂ x ψ, |μ t₁ x ψ - μ t₂ x ψ| ≤ L_t * |t₁ - t₂|)
    (hvt_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun τ ↦ vbar τ x ψ) t| ≤ M_vt)
    (hvx_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), ‖gradient (fun y ↦ vbar t y ψ) x‖ ≤ M_vx)
    (hvψ_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun ψ' ↦ vbar t x ψ') ψ| ≤ M_vψ)
    (hvt_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun τ ↦ vbar τ x₁ ψ₁) t₁ - deriv (fun τ ↦ vbar τ x₂ ψ₂) t₂| ≤
        L_vt * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvx_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖gradient (fun y ↦ vbar t₁ y ψ₁) x₁ - gradient (fun y ↦ vbar t₂ y ψ₂) x₂‖ ≤
        L_vx * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvψ_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun ψ' ↦ vbar t₁ x₁ ψ') ψ₁ - deriv (fun ψ' ↦ vbar t₂ x₂ ψ') ψ₂| ≤
        L_vψ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hξ_bd : ∀ t (x : H) (ψ : ℝ), ‖ξ t x ψ‖ ≤ M_ξ)
    (hξ_lip : ∀ t₁ t₂ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖ξ t₁ x₁ ψ₁ - ξ t₂ x₂ ψ₂‖ ≤ L_ξ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|)) :
    Tendsto (fun N : ℕ ↦ vecCriticOrthoSum T f g Shat γ μ lam
        (fun t x ψ ↦ vbar t x ψ + lam * t) ξ s N y φ)
      atTop (𝓝 (0 : Θc)) :=
  tendsto_of_tendsto_inner fun w ↦ by
    simpa only [inner_zero_right] using tendsto_inner_vecCriticOrthoSum_eq_zero hs₀s hsT hlam hv
      hc_Q hQ_lb hQ_bd hQ_meas hF_bd hF_meas hμ_bd hμ_meas hμ_lip_time hvt_bd hvx_bd hvψ_bd
      hvt_lip hvx_lip hvψ_lip hξ_bd hξ_lip w

/-- **Actor moment condition convergence (weak form)**: every component
`inner ℝ w (vecActorOrthoSum ...)` converges to the policy-gradient integral along
`(xStar, ψStar)`. -/
theorem tendsto_inner_vecActorOrthoSum {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {γ : ℝ}
    {μhat vbar : ℝ → H → ℝ → ℝ} {η : ℝ → H → ℝ → Θa} {lam s₀ s : ℝ} {y : H} {φ : ℝ}
    {xStar : ℝ → H} {ψStar : ℝ → ℝ}
    {c_Q M_Q L_Q M_F L_F M_μ L_μ L_t M_vt M_vx M_vψ L_vt L_vx L_vψ M_η L_η : ℝ}
    (hs₀s : s₀ ≤ s) (hsT : s ≤ T) (hlam : 0 ≤ lam) (hx0 : xStar s = y) (hψ0 : ψStar s = φ)
    (htraj : IsExploratoryTrajectory T f g Shat μhat s xStar ψStar)
    (hc_Q : 0 < c_Q) (hQ_lb : ∀ x ψ, c_Q ≤ ‖eulerErrorCoeff T f g Shat x ψ‖)
    (hQ_bd : ∀ x ψ, ‖eulerErrorCoeff T f g Shat x ψ‖ ≤ M_Q)
    (hQ_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖eulerErrorCoeff T f g Shat x₁ ψ₁ - eulerErrorCoeff T f g Shat x₂ ψ₂‖ ≤
        L_Q * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
    (hF_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖probFlowField T f g Shat x₁ ψ₁ - probFlowField T f g Shat x₂ ψ₂‖ ≤
        L_F * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_bd : ∀ t x ψ, |μhat t x ψ| ≤ M_μ)
    (hμ_lip_state : ∀ t x₁ x₂ ψ₁ ψ₂,
      |μhat t x₁ ψ₁ - μhat t x₂ ψ₂| ≤ L_μ * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_lip_time : ∀ t₁ t₂ x ψ, |μhat t₁ x ψ - μhat t₂ x ψ| ≤ L_t * |t₁ - t₂|)
    (hv_c1 : IsStateTimeC1 s₀ T vbar)
    (hvt_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun τ ↦ vbar τ x ψ) t| ≤ M_vt)
    (hvx_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), ‖gradient (fun y ↦ vbar t y ψ) x‖ ≤ M_vx)
    (hvψ_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun ψ' ↦ vbar t x ψ') ψ| ≤ M_vψ)
    (hvt_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun τ ↦ vbar τ x₁ ψ₁) t₁ - deriv (fun τ ↦ vbar τ x₂ ψ₂) t₂| ≤
        L_vt * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvx_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖gradient (fun y ↦ vbar t₁ y ψ₁) x₁ - gradient (fun y ↦ vbar t₂ y ψ₂) x₂‖ ≤
        L_vx * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvψ_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun ψ' ↦ vbar t₁ x₁ ψ') ψ₁ - deriv (fun ψ' ↦ vbar t₂ x₂ ψ') ψ₂| ≤
        L_vψ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hη_bd : ∀ t (x : H) (ψ : ℝ), ‖η t x ψ‖ ≤ M_η)
    (hη_lip : ∀ t₁ t₂ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖η t₁ x₁ ψ₁ - η t₂ x₂ ψ₂‖ ≤ L_η * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (w : Θa) :
    Tendsto (fun N : ℕ ↦ inner ℝ w (vecActorOrthoSum T f g Shat γ μhat lam
        (fun t x ψ ↦ vbar t x ψ + lam * t) η s N y φ))
      atTop
      (𝓝 (∫ t in s..T,
        inner ℝ w (η t (xStar t) (ψStar t)) *
          (lam / ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖) *
          (inner ℝ (gradient (fun y' ↦ vbar t y' (ψStar t)) (xStar t))
              (probFlowField T f g Shat (xStar t) (ψStar t)) +
            deriv (fun ψ' ↦ vbar t (xStar t) ψ') (ψStar t) - γ -
            2 * ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ *
              μhat t (xStar t) (ψStar t)))) := by
  have hQ_m : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2) :=
    (continuous_of_lip_state hQ_lip).measurable
  have hF_m : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2) :=
    (continuous_of_lip_state hF_lip).measurable
  have hμ_m : ∀ t : ℝ, Measurable (fun p : H × ℝ ↦ μhat t p.1 p.2) :=
    fun t ↦ (continuous_of_lip_state (hμ_lip_state t)).measurable
  have hint := fun N ↦ integrable_vecActorOrthoSum (γ := γ) (y := y) (φ := φ) hs₀s hsT hlam hv_c1
    hc_Q hQ_lb hQ_bd hQ_m hF_bd hF_m hμ_bd hμ_m hvt_bd hvx_bd hvψ_bd hvt_lip hvx_lip hvψ_lip
    hη_bd hη_lip N
  simp_rw [fun N ↦ inner_vecActorOrthoSum_eq T f g Shat γ μhat lam
    (fun t x ψ ↦ vbar t x ψ + lam * t) η s N y φ w (hint N)]
  exact tendsto_actorOrthogonalitySum hs₀s hsT hlam hx0 hψ0 htraj hc_Q hQ_lb hQ_bd hQ_lip hF_bd
    hF_lip hμ_bd hμ_lip_state hμ_lip_time hv_c1 hvt_bd hvx_bd hvψ_bd hvt_lip hvx_lip hvψ_lip
    (M_η := ‖w‖ * M_η) (L_η := ‖w‖ * L_η)
    (fun t x ψ ↦ (abs_real_inner_le_norm w _).trans (mul_le_mul_of_nonneg_left (hη_bd t x ψ)
      (norm_nonneg w)))
    (fun t₁ t₂ x₁ x₂ ψ₁ ψ₂ ↦ by
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm w _).trans ((mul_le_mul_of_nonneg_left (hη_lip _ _ _ _ _ _)
        (norm_nonneg w)).trans_eq (mul_assoc _ _ _).symm))

/-- **Actor moment condition convergence (norm form in finite-dimensional `Θa`)**:
`vecActorOrthoSum` converges to the `Θa`-valued policy-gradient integral along
`(xStar, ψStar)`. -/
theorem tendsto_vecActorOrthoSum [FiniteDimensional ℝ Θa] {T : ℝ} {f g : ℝ → ℝ}
    {Shat : ℝ → H → H} {γ : ℝ} {μhat vbar : ℝ → H → ℝ → ℝ} {η : ℝ → H → ℝ → Θa}
    {lam s₀ s : ℝ} {y : H} {φ : ℝ} {xStar : ℝ → H} {ψStar : ℝ → ℝ}
    {c_Q M_Q L_Q M_F L_F M_μ L_μ L_t M_vt M_vx M_vψ L_vt L_vx L_vψ M_η L_η : ℝ}
    (hs₀s : s₀ ≤ s) (hsT : s ≤ T) (hlam : 0 ≤ lam) (hx0 : xStar s = y) (hψ0 : ψStar s = φ)
    (htraj : IsExploratoryTrajectory T f g Shat μhat s xStar ψStar)
    (hc_Q : 0 < c_Q) (hQ_lb : ∀ x ψ, c_Q ≤ ‖eulerErrorCoeff T f g Shat x ψ‖)
    (hQ_bd : ∀ x ψ, ‖eulerErrorCoeff T f g Shat x ψ‖ ≤ M_Q)
    (hQ_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖eulerErrorCoeff T f g Shat x₁ ψ₁ - eulerErrorCoeff T f g Shat x₂ ψ₂‖ ≤
        L_Q * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
    (hF_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖probFlowField T f g Shat x₁ ψ₁ - probFlowField T f g Shat x₂ ψ₂‖ ≤
        L_F * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_bd : ∀ t x ψ, |μhat t x ψ| ≤ M_μ)
    (hμ_lip_state : ∀ t x₁ x₂ ψ₁ ψ₂,
      |μhat t x₁ ψ₁ - μhat t x₂ ψ₂| ≤ L_μ * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_lip_time : ∀ t₁ t₂ x ψ, |μhat t₁ x ψ - μhat t₂ x ψ| ≤ L_t * |t₁ - t₂|)
    (hv_c1 : IsStateTimeC1 s₀ T vbar)
    (hvt_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun τ ↦ vbar τ x ψ) t| ≤ M_vt)
    (hvx_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), ‖gradient (fun y ↦ vbar t y ψ) x‖ ≤ M_vx)
    (hvψ_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun ψ' ↦ vbar t x ψ') ψ| ≤ M_vψ)
    (hvt_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun τ ↦ vbar τ x₁ ψ₁) t₁ - deriv (fun τ ↦ vbar τ x₂ ψ₂) t₂| ≤
        L_vt * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvx_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖gradient (fun y ↦ vbar t₁ y ψ₁) x₁ - gradient (fun y ↦ vbar t₂ y ψ₂) x₂‖ ≤
        L_vx * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvψ_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun ψ' ↦ vbar t₁ x₁ ψ') ψ₁ - deriv (fun ψ' ↦ vbar t₂ x₂ ψ') ψ₂| ≤
        L_vψ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hη_bd : ∀ t (x : H) (ψ : ℝ), ‖η t x ψ‖ ≤ M_η)
    (hη_lip : ∀ t₁ t₂ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖η t₁ x₁ ψ₁ - η t₂ x₂ ψ₂‖ ≤ L_η * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|)) :
    Tendsto (fun N : ℕ ↦ vecActorOrthoSum T f g Shat γ μhat lam
        (fun t x ψ ↦ vbar t x ψ + lam * t) η s N y φ)
      atTop
      (𝓝 (∫ t in s..T,
        ((lam / ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖) *
          (inner ℝ (gradient (fun y' ↦ vbar t y' (ψStar t)) (xStar t))
              (probFlowField T f g Shat (xStar t) (ψStar t)) +
            deriv (fun ψ' ↦ vbar t (xStar t) ψ') (ψStar t) - γ -
            2 * ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ *
              μhat t (xStar t) (ψStar t))) •
          η t (xStar t) (ψStar t))) := by
  have htraj_art := isExploratoryTrajectory_iff.mp htraj
  rw [isArtTrajectory_iff] at htraj_art
  obtain ⟨_, _, hv_dx, hv_dψ, _⟩ := isStateTimeC1_iff.mp hv_c1
  have hxy_cont : ContinuousOn (fun t ↦ (xStar t, ψStar t)) (Icc s T) :=
    htraj_art.1.prodMk htraj_art.2.1
  have hp_cont : ContinuousOn (fun t ↦ (t, xStar t, ψStar t)) (Icc s T) :=
    continuousOn_id.prodMk hxy_cont
  have hp_map : MapsTo (fun t ↦ (t, xStar t, ψStar t)) (Icc s T)
      (Icc s₀ T ×ˢ univ ×ˢ univ) := fun t ht ↦ ⟨⟨hs₀s.trans ht.1, ht.2⟩, trivial, trivial⟩
  have hμ_cont : Continuous (fun p : ℝ × H × ℝ ↦ μhat p.1 p.2.1 p.2.2) :=
    continuous_of_lip3 (L := max L_t L_μ) (fun p₁ p₂ ↦
      (abs_sub_le (μhat p₁.1 p₁.2.1 p₁.2.2) (μhat p₂.1 p₁.2.1 p₁.2.2) _).trans <| by
        have ht := mul_le_mul_of_nonneg_right (le_max_left L_t L_μ) (abs_nonneg (p₁.1 - p₂.1))
        have hs := mul_le_mul_of_nonneg_right (le_max_right L_t L_μ)
          (add_nonneg (norm_nonneg (p₁.2.1 - p₂.2.1)) (abs_nonneg (p₁.2.2 - p₂.2.2)))
        linarith [hμ_lip_time p₁.1 p₂.1 p₁.2.1 p₁.2.2,
          hμ_lip_state p₂.1 p₁.2.1 p₂.2.1 p₁.2.2 p₂.2.2])
  have hη_cont : Continuous (fun p : ℝ × H × ℝ ↦ η p.1 p.2.1 p.2.2) :=
    continuous_of_lip3_normed hη_lip
  have hscalar_cont : ContinuousOn (fun t ↦
      (lam / ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖) *
        (inner ℝ (gradient (fun y' ↦ vbar t y' (ψStar t)) (xStar t))
            (probFlowField T f g Shat (xStar t) (ψStar t)) +
          deriv (fun ψ' ↦ vbar t (xStar t) ψ') (ψStar t) - γ -
          2 * ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ *
            μhat t (xStar t) (ψStar t))) (Icc s T) := by
    have hq_path : ContinuousOn (fun t ↦ ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖)
        (Icc s T) :=
      (continuousOn_of_lip_state_comp hQ_lip htraj_art.1 htraj_art.2.1).norm
    have hF_path : ContinuousOn (fun t ↦ probFlowField T f g Shat (xStar t) (ψStar t))
        (Icc s T) :=
      continuousOn_of_lip_state_comp hF_lip htraj_art.1 htraj_art.2.1
    have hμ_path : ContinuousOn (fun t ↦ μhat t (xStar t) (ψStar t)) (Icc s T) :=
      hμ_cont.comp_continuousOn' hp_cont
    refine (continuousOn_const.div hq_path fun t _ ↦
      (hc_Q.trans_le (hQ_lb (xStar t) (ψStar t))).ne').mul ?_
    exact ((((hv_dx.comp' hp_cont hp_map).inner (𝕜 := ℝ) hF_path).add
      (hv_dψ.comp' hp_cont hp_map)).sub continuousOn_const).sub
      ((continuousOn_const.mul hq_path).mul hμ_path)
  have hη_path : ContinuousOn (fun t ↦ η t (xStar t) (ψStar t)) (Icc s T) :=
    hη_cont.comp_continuousOn' hp_cont
  have hint_rhs : IntervalIntegrable (fun t ↦
      ((lam / ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖) *
        (inner ℝ (gradient (fun y' ↦ vbar t y' (ψStar t)) (xStar t))
            (probFlowField T f g Shat (xStar t) (ψStar t)) +
          deriv (fun ψ' ↦ vbar t (xStar t) ψ') (ψStar t) - γ -
          2 * ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ *
            μhat t (xStar t) (ψStar t))) •
        η t (xStar t) (ψStar t)) volume s T :=
    (hscalar_cont.smul hη_path).intervalIntegrable_of_Icc hsT
  refine tendsto_of_tendsto_inner fun w ↦ ?_
  have hcomm := (innerSL ℝ w).intervalIntegral_comp_comm hint_rhs
  simp only [coe_innerSL_apply, inner_smul_right] at hcomm
  rw [← hcomm]
  have heq_int : (∫ t in s..T,
      ((lam / ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖) *
        (inner ℝ (gradient (fun y' ↦ vbar t y' (ψStar t)) (xStar t))
            (probFlowField T f g Shat (xStar t) (ψStar t)) +
          deriv (fun ψ' ↦ vbar t (xStar t) ψ') (ψStar t) - γ -
          2 * ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ *
            μhat t (xStar t) (ψStar t))) *
        inner ℝ w (η t (xStar t) (ψStar t))) =
      ∫ t in s..T, inner ℝ w (η t (xStar t) (ψStar t)) *
        (lam / ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖) *
        (inner ℝ (gradient (fun y' ↦ vbar t y' (ψStar t)) (xStar t))
            (probFlowField T f g Shat (xStar t) (ψStar t)) +
          deriv (fun ψ' ↦ vbar t (xStar t) ψ') (ψStar t) - γ -
          2 * ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ *
            μhat t (xStar t) (ψStar t)) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [heq_int]
  exact tendsto_inner_vecActorOrthoSum hs₀s hsT hlam hx0 hψ0 htraj hc_Q hQ_lb hQ_bd hQ_lip
    hF_bd hF_lip hμ_bd hμ_lip_state hμ_lip_time hv_c1 hvt_bd hvx_bd hvψ_bd hvt_lip hvx_lip
    hvψ_lip hη_bd hη_lip w

end VectorLimits

end MomentConditions

end Papers.arxiv_2607_02137

end
