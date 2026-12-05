module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elijah Cadenhead, Cristian McGee, Xin Li,
   El Houcine Bergou, Aritra Dutta, "Beyond LoRA: Is Sparsity-Induced Adaptation Better?",
   arXiv:2606.13767 (v1), https://arxiv.org/abs/2606.13767. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SinkhornScaling.Taylor
public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockSketching
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Core Definitions for Sparsity-Induced LoRA Generalization and Adaptation

Core definitions for `arXiv:2606.13767v1` ("Beyond LoRA: Is Sparsity-Induced Adaptation
Better?"): $L$-layer feedforward neural networks, empirical/true risk and generalization error,
standing assumptions on bounded inputs, Lipschitz losses, Lipschitz activations, bounded losses,
and sub-Gaussian losses, PEFT adapter parameterizations (LoRA, CoLA, Asymmetric LoRA, RAC-LoRA,
LoRA+, cLA, r-cLA, $c^3$LA, r-$c^3$LA, s-cLA / s-r-$c^3$LA column-selection masks, PaCA),
recursive perturbation bookkeeping (`P`, `H`, `F`, `Phi`), and single-head self-attention blocks.

## Main declarations

* `Papers.«arxiv-2606.13767».LayerWeights`, `Papers.«arxiv-2606.13767».LayerActivations`,
  `Papers.«arxiv-2606.13767».ffnEvalUpTo`, `Papers.«arxiv-2606.13767».ffnEval`:
  $L$-layer feedforward network architecture.
* `Papers.«arxiv-2606.13767».empiricalRisk`, `Papers.«arxiv-2606.13767».trueRisk`,
  `Papers.«arxiv-2606.13767».generalizationError`: empirical risk, population risk, and
  generalization gap.
* `Papers.«arxiv-2606.13767».IsInputBounded`, `Papers.«arxiv-2606.13767».IsLossLipschitz`,
  `Papers.«arxiv-2606.13767».AreActivationsLipschitz`,
  `Papers.«arxiv-2606.13767».IsLossBounded`, `Papers.«arxiv-2606.13767».IsLossNonnegBounded`,
  `Papers.«arxiv-2606.13767».IsModelLossSubgaussian`: regularity and concentration hypotheses.
* `Papers.«arxiv-2606.13767».loraLayerUpdate`, `Papers.«arxiv-2606.13767».colaLayerUpdate`,
  `Papers.«arxiv-2606.13767».claMaskMatrix`, `Papers.«arxiv-2606.13767».c3laMaskMatrix`,
  `Papers.«arxiv-2606.13767».colSelectMatrix`, `Papers.«arxiv-2606.13767».claLayerUpdate`,
  `Papers.«arxiv-2606.13767».c3laLayerUpdate`, `Papers.«arxiv-2606.13767».gatherVec`:
  PEFT matrix parameterizations and sparse gather operator.
* `Papers.«arxiv-2606.13767».pFactor`, `Papers.«arxiv-2606.13767».hFactor`,
  `Papers.«arxiv-2606.13767».fOffsetTerm`, `Papers.«arxiv-2606.13767».phiDeltaW`,
  `Papers.«arxiv-2606.13767».phiW0` (plus `*Literal` variants): repaired and literal recursive
  bookkeeping quantities for the generalization bound.
* `Papers.«arxiv-2606.13767».qkvLinear`, `Papers.«arxiv-2606.13767».attnQKVNonlin`,
  `Papers.«arxiv-2606.13767».attnHead`: self-attention head decomposition using
  `Matrix.rowSoftmax`.

## Source correspondence

* `Sections/2-Background.tex` (`\label{eq:FFN}`, `\label{eq:FFT}`, `\label{eq:LoRA}`,
  `\label{eq:COLA}`, `\label{eq:Asymm}`, `\label{eq:rac}`, `\label{eq:cLA}`,
  `\label{eq:c^3LA}`).
* `Sections/3-Theoretical_Insights.tex` (`\label{definition:generalization}`,
  `\label{ass:bounded feature vector}`–`\label{ass:activationlipschitz}`,
  `\label{theorem:nonlinearGenBound}`).
* `Sections/6-Appendix.tex` (`\label{subsubsec:transformer}`,
  `\label{assumption:lipchitz_1}`, `\label{assumption:bounded_func}`,
  `\label{assumption:sigma_subgaussian}`, `\label{subsec:efficiency}`).

## Formalization notes

Literal `P`, `H`, and `\Phi_{W_0}` index discrepancies from `theorem:nonlinearGenBound` are
isolated in `pFactorLiteral`, `hFactorLiteral`, `fOffsetTermLiteral`, `phiDeltaWLiteral`, and
`phiW0Literal` for formal refutation in `GeneralizationBounds.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2606_13767

/-! ### 1. Feedforward Neural Network and Risk Definitions -/

section NetworkAndRisk

/-- Layer weight matrices for an `L`-layer network with layer widths `d : Fin (L + 1) → ℕ`. -/
abbrev LayerWeights (L : ℕ) (d : Fin (L + 1) → ℕ) : Type :=
  ∀ i : Fin L, Matrix (Fin (d i.succ)) (Fin (d i.castSucc)) ℝ

/-- Layer activation maps for an `L`-layer network with layer widths `d : Fin (L + 1) → ℕ`. -/
abbrev LayerActivations (L : ℕ) (d : Fin (L + 1) → ℕ) : Type :=
  ∀ i : Fin L, EuclideanSpace ℝ (Fin (d i.succ)) → EuclideanSpace ℝ (Fin (d i.succ))

/-- Forward evaluation through the first `k` layers (`k ≤ L`) of an `L`-layer feedforward
neural network (`\label{eq:FFN}`). -/
noncomputable def ffnEvalUpTo (L : ℕ) (d : Fin (L + 1) → ℕ) (W : LayerWeights L d)
    (σ : LayerActivations L d) :
    ∀ (k : ℕ) (hk : k ≤ L), EuclideanSpace ℝ (Fin (d 0)) →
      EuclideanSpace ℝ (Fin (d ⟨k, Nat.lt_succ_of_le hk⟩))
  | 0, _, x => x
  | k + 1, hk, x =>
      σ ⟨k, hk⟩ ((W ⟨k, hk⟩).toEuclideanLin (ffnEvalUpTo L d W σ k (Nat.le_of_lt hk) x))

/-- Forward evaluation `f_{\mathbf{W}}(x)` of an `L`-layer feedforward network
(`\label{eq:FFN}`). -/
noncomputable def ffnEval (L : ℕ) (d : Fin (L + 1) → ℕ) (W : LayerWeights L d)
    (σ : LayerActivations L d) (x : EuclideanSpace ℝ (Fin (d 0))) :
    EuclideanSpace ℝ (Fin (d (Fin.last L))) :=
  ffnEvalUpTo L d W σ L le_rfl x

/-- Base-case evaluation `ffnEvalUpTo` at `k = 0`. -/
@[simp] theorem ffnEvalUpTo_zero (L : ℕ) (d : Fin (L + 1) → ℕ) (W : LayerWeights L d)
    (σ : LayerActivations L d) (h0 : 0 ≤ L) (x : EuclideanSpace ℝ (Fin (d 0))) :
    ffnEvalUpTo L d W σ 0 h0 x = x := (rfl)

/-- Inductive layer evaluation `ffnEvalUpTo` at `k + 1`. -/
@[simp] theorem ffnEvalUpTo_succ (L : ℕ) (d : Fin (L + 1) → ℕ) (W : LayerWeights L d)
    (σ : LayerActivations L d) (k : ℕ) (hk : k + 1 ≤ L)
    (x : EuclideanSpace ℝ (Fin (d 0))) :
    ffnEvalUpTo L d W σ (k + 1) hk x =
      σ ⟨k, hk⟩ ((W ⟨k, hk⟩).toEuclideanLin (ffnEvalUpTo L d W σ k (Nat.le_of_lt hk) x)) :=
  (rfl)

/-- Definitional unfolding of `ffnEval`. -/
theorem ffnEval_def (L : ℕ) (d : Fin (L + 1) → ℕ) (W : LayerWeights L d)
    (σ : LayerActivations L d) (x : EuclideanSpace ℝ (Fin (d 0))) :
    ffnEval L d W σ x = ffnEvalUpTo L d W σ L le_rfl x := (rfl)

/-- Continuity of `(W, x) ↦ ffnEvalUpTo L d W σ k hk x` when activations are continuous. -/
theorem continuous_ffnEvalUpTo {L : ℕ} {d : Fin (L + 1) → ℕ}
    {σ : LayerActivations L d} (hσ : ∀ i, Continuous (σ i)) :
    ∀ (k : ℕ) (hk : k ≤ L),
      Continuous (fun p : LayerWeights L d × EuclideanSpace ℝ (Fin (d 0)) ↦
        ffnEvalUpTo L d p.1 σ k hk p.2)
  | 0, _ => by
      change Continuous (fun p : LayerWeights L d × EuclideanSpace ℝ (Fin (d 0)) ↦ p.2)
      exact continuous_snd
  | k + 1, hk => by
      have ih := continuous_ffnEvalUpTo hσ k (Nat.le_of_lt hk)
      have hlin : Continuous (fun p : LayerWeights L d × EuclideanSpace ℝ (Fin (d 0)) ↦
          (p.1 ⟨k, hk⟩).toEuclideanLin (ffnEvalUpTo L d p.1 σ k (Nat.le_of_lt hk) p.2)) := by
        have hcomp :
            (fun q : LayerWeights L d × EuclideanSpace ℝ (Fin (d 0)) ↦
              (q.1 ⟨k, hk⟩).toEuclideanLin (ffnEvalUpTo L d q.1 σ k (Nat.le_of_lt hk) q.2)) =
            (WithLp.toLp 2 : (Fin (d (⟨k, hk⟩ : Fin L).succ) → ℝ) →
              EuclideanSpace ℝ (Fin (d (⟨k, hk⟩ : Fin L).succ))) ∘
              (fun q r ↦ ∑ c : Fin (d (⟨k, hk⟩ : Fin L).castSucc),
                q.1 ⟨k, hk⟩ r c * (ffnEvalUpTo L d q.1 σ k (Nat.le_of_lt hk) q.2).ofLp c) := by
          funext q
          ext r
          rfl
        rw [hcomp]
        refine (PiLp.continuous_toLp 2
          (fun _ : Fin (d (⟨k, hk⟩ : Fin L).succ) ↦ ℝ)).comp (continuous_pi fun r ↦ ?_)
        have hsum : ∀ s : Finset (Fin (d (⟨k, hk⟩ : Fin L).castSucc)),
            Continuous (fun q : LayerWeights L d × EuclideanSpace ℝ (Fin (d 0)) ↦
              ∑ c ∈ s, q.1 ⟨k, hk⟩ r c *
                (ffnEvalUpTo L d q.1 σ k (Nat.le_of_lt hk) q.2).ofLp c) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a s ha hrec =>
              simp only [Finset.sum_insert ha]
              refine Continuous.add (Continuous.mul ?_ ?_) hrec
              · exact (continuous_apply a).comp ((continuous_apply r).comp
                  ((continuous_apply (⟨k, hk⟩ : Fin L)).comp continuous_fst))
              · exact (EuclideanSpace.proj a).continuous.comp ih
        exact hsum Finset.univ
      change Continuous (fun p : LayerWeights L d × EuclideanSpace ℝ (Fin (d 0)) ↦
        σ ⟨k, hk⟩ ((p.1 ⟨k, hk⟩).toEuclideanLin
          (ffnEvalUpTo L d p.1 σ k (Nat.le_of_lt hk) p.2)))
      exact (hσ ⟨k, hk⟩).comp hlin

/-- Continuity of `(W, x) ↦ ffnEval L d W σ x` when layer activations are continuous. -/
theorem continuous_ffnEval {L : ℕ} {d : Fin (L + 1) → ℕ} {σ : LayerActivations L d}
    (hσ : ∀ i, Continuous (σ i)) :
    Continuous (fun p : LayerWeights L d × EuclideanSpace ℝ (Fin (d 0)) ↦ ffnEval L d p.1 σ p.2) :=
  continuous_ffnEvalUpTo hσ L le_rfl

/-- Empirical risk `\mathcal{L}` on a finite sample `N : Fin n → 𝒳 × 𝒴`. -/
noncomputable def empiricalRisk {𝒳 𝒴 : Type*} {n : ℕ} (ℓ : 𝒴 → 𝒴 → ℝ)
    (f : 𝒳 → 𝒴) (N : Fin n → 𝒳 × 𝒴) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (f (N i).1) (N i).2

/-- Definitional unfolding of `empiricalRisk`. -/
theorem empiricalRisk_def {𝒳 𝒴 : Type*} {n : ℕ} (ℓ : 𝒴 → 𝒴 → ℝ)
    (f : 𝒳 → 𝒴) (N : Fin n → 𝒳 × 𝒴) :
    empiricalRisk ℓ f N = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (f (N i).1) (N i).2 := (rfl)

/-- True population risk `\hat{\mathcal{L}}_{\rm global}` with respect to `ν`. -/
noncomputable def trueRisk {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒴 → ℝ) (f : 𝒳 → 𝒴) (ν : Measure (𝒳 × 𝒴)) : ℝ :=
  ∫ p, ℓ (f p.1) p.2 ∂ν

/-- Definitional unfolding of `trueRisk`. -/
theorem trueRisk_def {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒴 → ℝ) (f : 𝒳 → 𝒴) (ν : Measure (𝒳 × 𝒴)) :
    trueRisk ℓ f ν = ∫ p, ℓ (f p.1) p.2 ∂ν := (rfl)

/-- Generalization error `\mathcal{G} = \hat{\mathcal{L}}_{\rm global} - \mathcal{L}`
(`\label{definition:generalization}`). -/
noncomputable def generalizationError {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {n : ℕ} (ℓ : 𝒴 → 𝒴 → ℝ) (f : 𝒳 → 𝒴) (ν : Measure (𝒳 × 𝒴))
    (N : Fin n → 𝒳 × 𝒴) : ℝ :=
  trueRisk ℓ f ν - empiricalRisk ℓ f N

/-- Definitional unfolding of `generalizationError`. -/
theorem generalizationError_def {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {n : ℕ} (ℓ : 𝒴 → 𝒴 → ℝ) (f : 𝒳 → 𝒴) (ν : Measure (𝒳 × 𝒴))
    (N : Fin n → 𝒳 × 𝒴) :
    generalizationError ℓ f ν N = trueRisk ℓ f ν - empiricalRisk ℓ f N := (rfl)

/-- Boundedness of input vectors on `𝒳` (`\label{ass:bounded feature vector}`). -/
def IsInputBounded {d_in : ℕ} (C : ℝ) (𝒳 : Set (EuclideanSpace ℝ (Fin d_in))) : Prop :=
  0 ≤ C ∧ ∀ x ∈ 𝒳, ‖x‖ ≤ C

/-- Definitional unfolding of `IsInputBounded`. -/
theorem isInputBounded_def {d_in : ℕ} (C : ℝ) (𝒳 : Set (EuclideanSpace ℝ (Fin d_in))) :
    IsInputBounded C 𝒳 = (0 ≤ C ∧ ∀ x ∈ 𝒳, ‖x‖ ≤ C) := (rfl)

/-- Equivalence characterization of `IsInputBounded`. -/
@[simp] theorem isInputBounded_iff {d_in : ℕ} (C : ℝ)
    (𝒳 : Set (EuclideanSpace ℝ (Fin d_in))) :
    IsInputBounded C 𝒳 ↔ 0 ≤ C ∧ ∀ x ∈ 𝒳, ‖x‖ ≤ C := (Iff.rfl)

/-- `L_L`-Lipschitz continuity of the loss in its prediction argument
(`\label{ass:smoothness}`). -/
def IsLossLipschitz {𝒴 𝒵 : Type*} [SeminormedAddCommGroup 𝒵]
    (L_L : ℝ) (ℓ : 𝒵 → 𝒴 → ℝ) : Prop :=
  0 ≤ L_L ∧ ∀ z₁ z₂ : 𝒵, ∀ y : 𝒴, |ℓ z₁ y - ℓ z₂ y| ≤ L_L * ‖z₁ - z₂‖

/-- Definitional unfolding of `IsLossLipschitz`. -/
theorem isLossLipschitz_def {𝒴 𝒵 : Type*} [SeminormedAddCommGroup 𝒵]
    (L_L : ℝ) (ℓ : 𝒵 → 𝒴 → ℝ) :
    IsLossLipschitz L_L ℓ = (0 ≤ L_L ∧ ∀ z₁ z₂ : 𝒵, ∀ y : 𝒴, |ℓ z₁ y - ℓ z₂ y| ≤ L_L * ‖z₁ - z₂‖) :=
  (rfl)

/-- Equivalence characterization of `IsLossLipschitz`. -/
@[simp] theorem isLossLipschitz_iff {𝒴 𝒵 : Type*} [SeminormedAddCommGroup 𝒵]
    (L_L : ℝ) (ℓ : 𝒵 → 𝒴 → ℝ) :
    IsLossLipschitz L_L ℓ ↔ 0 ≤ L_L ∧ ∀ z₁ z₂ : 𝒵, ∀ y : 𝒴, |ℓ z₁ y - ℓ z₂ y| ≤ L_L * ‖z₁ - z₂‖ :=
  (Iff.rfl)

/-- Layerwise Lipschitz continuity of activation maps `\sigma_i`
(`\label{ass:activationlipschitz}`). -/
def AreActivationsLipschitz {L : ℕ} {d : Fin (L + 1) → ℕ}
    (L_σ : Fin L → ℝ) (σ : LayerActivations L d) : Prop :=
  ∀ i : Fin L, 0 ≤ L_σ i ∧ ∀ u v, ‖σ i u - σ i v‖ ≤ L_σ i * ‖u - v‖

/-- Definitional unfolding of `AreActivationsLipschitz`. -/
theorem areActivationsLipschitz_def {L : ℕ} {d : Fin (L + 1) → ℕ}
    (L_σ : Fin L → ℝ) (σ : LayerActivations L d) :
    AreActivationsLipschitz L_σ σ =
      (∀ i : Fin L, 0 ≤ L_σ i ∧ ∀ u v, ‖σ i u - σ i v‖ ≤ L_σ i * ‖u - v‖) := (rfl)

/-- Equivalence characterization of `AreActivationsLipschitz`. -/
@[simp] theorem areActivationsLipschitz_iff {L : ℕ} {d : Fin (L + 1) → ℕ}
    (L_σ : Fin L → ℝ) (σ : LayerActivations L d) :
    AreActivationsLipschitz L_σ σ ↔
      ∀ i : Fin L, 0 ≤ L_σ i ∧ ∀ u v, ‖σ i u - σ i v‖ ≤ L_σ i * ‖u - v‖ := (Iff.rfl)

/-- Continuity of each layer activation under `AreActivationsLipschitz`. -/
theorem AreActivationsLipschitz.continuous {L : ℕ} {d : Fin (L + 1) → ℕ}
    {L_σ : Fin L → ℝ} {σ : LayerActivations L d} (hσ : AreActivationsLipschitz L_σ σ)
    (i : Fin L) : Continuous (σ i) := by
  have hlip : LipschitzWith ⟨L_σ i, (hσ i).1⟩ (σ i) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      change dist (σ i u) (σ i v) ≤ (L_σ i) * dist u v
      simpa only [dist_eq_norm] using (hσ i).2 u v
  exact hlip.continuous

/-- Boundedness of the loss `|\ell(z, y)| \le C_2` (`\label{assumption:bounded_func}`). -/
def IsLossBounded {𝒴 𝒵 : Type*} (C₂ : ℝ) (ℓ : 𝒵 → 𝒴 → ℝ) : Prop :=
  0 ≤ C₂ ∧ ∀ z : 𝒵, ∀ y : 𝒴, |ℓ z y| ≤ C₂

/-- Definitional unfolding of `IsLossBounded`. -/
theorem isLossBounded_def {𝒴 𝒵 : Type*} (C₂ : ℝ) (ℓ : 𝒵 → 𝒴 → ℝ) :
    IsLossBounded C₂ ℓ = (0 ≤ C₂ ∧ ∀ z : 𝒵, ∀ y : 𝒴, |ℓ z y| ≤ C₂) := (rfl)

/-- Equivalence characterization of `IsLossBounded`. -/
@[simp] theorem isLossBounded_iff {𝒴 𝒵 : Type*} (C₂ : ℝ) (ℓ : 𝒵 → 𝒴 → ℝ) :
    IsLossBounded C₂ ℓ ↔ 0 ≤ C₂ ∧ ∀ z : 𝒵, ∀ y : 𝒴, |ℓ z y| ≤ C₂ := (Iff.rfl)

/-- Nonnegative boundedness `\ell(z, y) \in [0, C_2]` matching the nonnegative loss convention
of `\S 3` and the PAC-Bayes bound. -/
def IsLossNonnegBounded {𝒴 𝒵 : Type*} (C₂ : ℝ) (ℓ : 𝒵 → 𝒴 → ℝ) : Prop :=
  0 ≤ C₂ ∧ ∀ z : 𝒵, ∀ y : 𝒴, ℓ z y ∈ Set.Icc 0 C₂

/-- Definitional unfolding of `IsLossNonnegBounded`. -/
theorem isLossNonnegBounded_def {𝒴 𝒵 : Type*} (C₂ : ℝ) (ℓ : 𝒵 → 𝒴 → ℝ) :
    IsLossNonnegBounded C₂ ℓ = (0 ≤ C₂ ∧ ∀ z : 𝒵, ∀ y : 𝒴, ℓ z y ∈ Set.Icc 0 C₂) := (rfl)

/-- Equivalence characterization of `IsLossNonnegBounded`. -/
@[simp] theorem isLossNonnegBounded_iff {𝒴 𝒵 : Type*} (C₂ : ℝ) (ℓ : 𝒵 → 𝒴 → ℝ) :
    IsLossNonnegBounded C₂ ℓ ↔ 0 ≤ C₂ ∧ ∀ z : 𝒵, ∀ y : 𝒴, ℓ z y ∈ Set.Icc 0 C₂ := (Iff.rfl)

/-- `\sigma`-sub-Gaussian assumption on a parameterized loss family
(`\label{assumption:sigma_subgaussian}`). -/
def IsModelLossSubgaussian {Θ 𝒳 𝒴 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (σ2 : ℝ≥0) (ℓ : 𝒵 → 𝒴 → ℝ) (model : Θ → 𝒳 → 𝒵) (ν : Measure (𝒳 × 𝒴)) : Prop :=
  ∀ θ : Θ,
    ProbabilityTheory.HasSubgaussianMGF
      (fun p : 𝒳 × 𝒴 ↦ ℓ (model θ p.1) p.2 - ∫ q, ℓ (model θ q.1) q.2 ∂ν) σ2 ν

/-- Definitional unfolding of `IsModelLossSubgaussian`. -/
theorem isModelLossSubgaussian_def {Θ 𝒳 𝒴 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (σ2 : ℝ≥0) (ℓ : 𝒵 → 𝒴 → ℝ) (model : Θ → 𝒳 → 𝒵) (ν : Measure (𝒳 × 𝒴)) :
    IsModelLossSubgaussian σ2 ℓ model ν =
      (∀ θ : Θ, ProbabilityTheory.HasSubgaussianMGF
        (fun p : 𝒳 × 𝒴 ↦ ℓ (model θ p.1) p.2 - ∫ q, ℓ (model θ q.1) q.2 ∂ν) σ2 ν) := (rfl)

/-- Equivalence characterization of `IsModelLossSubgaussian`. -/
@[simp] theorem isModelLossSubgaussian_iff {Θ 𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (σ2 : ℝ≥0) (ℓ : 𝒵 → 𝒴 → ℝ) (model : Θ → 𝒳 → 𝒵) (ν : Measure (𝒳 × 𝒴)) :
    IsModelLossSubgaussian σ2 ℓ model ν ↔
      ∀ θ : Θ, ProbabilityTheory.HasSubgaussianMGF
        (fun p : 𝒳 × 𝒴 ↦ ℓ (model θ p.1) p.2 - ∫ q, ℓ (model θ q.1) q.2 ∂ν) σ2 ν := (Iff.rfl)

end NetworkAndRisk

/-! ### 2. PEFT Parameterizations and Column-Selection Masks -/

section PeftParameterizations

/-- LoRA single-layer update `(\alpha / r) \cdot (B A)` (`\label{eq:LoRA}`). -/
noncomputable def loraLayerUpdate {n m r : ℕ} (α : ℝ) (B : Matrix (Fin n) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  (α / (r : ℝ)) • (B * A)

/-- Definitional unfolding of `loraLayerUpdate`. -/
theorem loraLayerUpdate_def {n m r : ℕ} (α : ℝ) (B : Matrix (Fin n) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin m) ℝ) :
    loraLayerUpdate α B A = (α / (r : ℝ)) • (B * A) := (rfl)

/-- Entrywise evaluation of `loraLayerUpdate`. -/
@[simp] theorem loraLayerUpdate_apply {n m r : ℕ} (α : ℝ) (B : Matrix (Fin n) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    loraLayerUpdate α B A i j = (α / (r : ℝ)) * (B * A) i j := (rfl)

/-- CoLA single-layer chained update `\sum_{j=1}^k (\alpha / r) \cdot B^j A^j`
(`\label{eq:COLA}`). -/
noncomputable def colaLayerUpdate {n m r k : ℕ} (α : ℝ)
    (B : Fin k → Matrix (Fin n) (Fin r) ℝ) (A : Fin k → Matrix (Fin r) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  ∑ j : Fin k, loraLayerUpdate α (B j) (A j)

/-- Definitional unfolding of `colaLayerUpdate`. -/
theorem colaLayerUpdate_def {n m r k : ℕ} (α : ℝ)
    (B : Fin k → Matrix (Fin n) (Fin r) ℝ) (A : Fin k → Matrix (Fin r) (Fin m) ℝ) :
    colaLayerUpdate α B A = ∑ j : Fin k, loraLayerUpdate α (B j) (A j) := (rfl)

/-- Column-selection matrix `A \in \mathbb{R}^{r \times m}` placing `1` at `(i, c i)` and `0`
elsewhere; specializes to cLA (`c i = i`), `c^3LA` (`c i = s * r + i`), r-cLA, and PaCA. -/
noncomputable def colSelectMatrix {r m : ℕ} (c : Fin r → Fin m) : Matrix (Fin r) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if j = c i then 1 else 0

/-- Entrywise evaluation of `colSelectMatrix`. -/
@[simp] theorem colSelectMatrix_apply {r m : ℕ} (c : Fin r → Fin m) (i : Fin r) (j : Fin m) :
    colSelectMatrix c i j = if j = c i then 1 else 0 := (rfl)

/-- Sparse gather vector `[x_{c(0)}, \dots, x_{c(r-1)}]` used in s-cLA and s-r-$c^3$LA
(`\label{subsec:efficiency}`). -/
def gatherVec {r m : ℕ} (c : Fin r → Fin m) (x : Fin m → ℝ) : Fin r → ℝ :=
  fun i ↦ x (c i)

/-- Entrywise evaluation of `gatherVec`. -/
@[simp] theorem gatherVec_apply {r m : ℕ} (c : Fin r → Fin m) (x : Fin m → ℝ) (i : Fin r) :
    gatherVec c x i = x (c i) := (rfl)

/-- cLA fixed projection matrix `[I_r \mid 0_{r \times (m - r)}]` (`\label{eq:cLA}`). -/
noncomputable def claMaskMatrix (r m : ℕ) : Matrix (Fin r) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if (j : ℕ) = (i : ℕ) then 1 else 0

/-- Entrywise evaluation of `claMaskMatrix`. -/
@[simp] theorem claMaskMatrix_apply (r m : ℕ) (i : Fin r) (j : Fin m) :
    claMaskMatrix r m i j = if (j : ℕ) = (i : ℕ) then 1 else 0 := (rfl)

/-- $c^3$LA shifted projection matrix `[0_{r \times s r} \mid I_r \mid 0_{r \times (m - (s+1)r)}]`
for chain index `s` (`\label{eq:c^3LA}`). -/
noncomputable def c3laMaskMatrix (r m s : ℕ) : Matrix (Fin r) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if (j : ℕ) = s * r + (i : ℕ) then 1 else 0

/-- Entrywise evaluation of `c3laMaskMatrix`. -/
@[simp] theorem c3laMaskMatrix_apply (r m s : ℕ) (i : Fin r) (j : Fin m) :
    c3laMaskMatrix r m s i j = if (j : ℕ) = s * r + (i : ℕ) then 1 else 0 := (rfl)

/-- At chain index `s = 0`, `c3laMaskMatrix` equals `claMaskMatrix`. -/
@[simp] theorem c3laMaskMatrix_zero (r m : ℕ) : c3laMaskMatrix r m 0 = claMaskMatrix r m := by
  ext i j; simp

/-- When `r ≤ m`, `claMaskMatrix r m` equals `colSelectMatrix` along the prefix inclusion. -/
theorem claMaskMatrix_eq_colSelectMatrix {r m : ℕ} (hr : r ≤ m) :
    claMaskMatrix r m = colSelectMatrix (Fin.castLE hr) := by
  ext i j
  simp [Fin.ext_iff]

/-- When `(s + 1) * r ≤ m`, `c3laMaskMatrix r m s` equals `colSelectMatrix` along shifted block
indices. -/
theorem c3laMaskMatrix_eq_colSelectMatrix {r m s : ℕ} (hsr : (s + 1) * r ≤ m) :
    c3laMaskMatrix r m s = colSelectMatrix (fun i : Fin r ↦
      ⟨s * r + i.1, by nlinarith [i.2]⟩) := by
  ext i j
  simp [Fin.ext_iff]

/-- cLA single-layer update `(\alpha / r) \cdot B \cdot [I_r \mid 0]` (`\label{eq:cLA}`). -/
noncomputable def claLayerUpdate {n m r : ℕ} (α : ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  loraLayerUpdate α B (claMaskMatrix r m)

/-- Definitional unfolding of `claLayerUpdate`. -/
theorem claLayerUpdate_def {n m r : ℕ} (α : ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    claLayerUpdate (m := m) α B = loraLayerUpdate α B (claMaskMatrix r m) := (rfl)

/-- $c^3$LA single-layer chained update `\sum_{s=0}^{k-1} (\alpha / r) B^s A_0^s`
(`\label{eq:c^3LA}`). -/
noncomputable def c3laLayerUpdate {n m r k : ℕ} (α : ℝ)
    (B : Fin k → Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  ∑ s : Fin k, loraLayerUpdate α (B s) (c3laMaskMatrix r m s.1)

/-- Definitional unfolding of `c3laLayerUpdate`. -/
theorem c3laLayerUpdate_def {n m r k : ℕ} (α : ℝ)
    (B : Fin k → Matrix (Fin n) (Fin r) ℝ) :
    c3laLayerUpdate (m := m) α B = ∑ s : Fin k, loraLayerUpdate α (B s) (c3laMaskMatrix r m s.1) :=
  (rfl)

/-- Diagonal column mask matrix `\mathcal{K} = \mathrm{Diag}(1,\dots,1,0,\dots,0)`
selecting the first `r` columns via `Matrix.rowBlockProj` (`\label{thm:cla_paca_thm}`). -/
noncomputable def prefixColumnMask (r m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.rowBlockProj (Fin m) (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < r)

/-- Definitional unfolding of `prefixColumnMask`. -/
theorem prefixColumnMask_def (r m : ℕ) :
    prefixColumnMask r m =
      Matrix.rowBlockProj (Fin m) (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < r) := (rfl)

/-- Entrywise evaluation of `prefixColumnMask`. -/
@[simp] theorem prefixColumnMask_apply (r m : ℕ) (i j : Fin m) :
    prefixColumnMask r m i j = if i = j then (if (i : ℕ) < r then 1 else 0) else 0 := by
  simp [prefixColumnMask, Matrix.rowBlockProj_apply]

end PeftParameterizations

/-! ### 3. Recursive Bookkeeping Terms for Generalization Bounds -/

section GeneralizationBookkeeping

/-- Integer binary logarithm `\psi(i) = \lfloor \log_2(i) \rfloor`
(`\label{theorem:nonlinearGenBound}`). -/
def psiLog (i : ℕ) : ℕ :=
  Nat.log 2 i

/-- Definitional unfolding of `psiLog`. -/
theorem psiLog_def (i : ℕ) : psiLog i = Nat.log 2 i := (rfl)

/-- Repaired spectral-norm selector `P_L(i, j)` using bit shift `2^{L - j}` (as proved in
`\label{subsubsec:proof_of_theorem}`, `6-Appendix.tex:930-931`). -/
noncomputable def pFactor {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W₀ ΔW : LayerWeights L d) (i j : ℕ) : ℝ :=
  if hj : 1 ≤ j ∧ j ≤ L then
    let idx : Fin L := ⟨L - j, by omega⟩
    if ((i - 1) / 2 ^ (L - j)) % 2 = 1 then
      Matrix.spectralNorm (W₀ idx)
    else
      Matrix.spectralNorm (ΔW idx)
  else 0

/-- Literal spectral-norm selector `P(i, j)` from `\label{theorem:nonlinearGenBound}`
(`3-Theoretical_Insights.tex:99-100`, `6-Appendix.tex:698-699`), using `2^{L - 1}` instead of
`2^{L - j}`. -/
noncomputable def pFactorLiteral {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W₀ ΔW : LayerWeights L d) (i j : ℕ) : ℝ :=
  if hj : 1 ≤ j ∧ j ≤ L then
    let idx : Fin L := ⟨L - j, by omega⟩
    if ((i - 1) / 2 ^ (L - 1)) % 2 = 1 then
      Matrix.spectralNorm (W₀ idx)
    else
      Matrix.spectralNorm (ΔW idx)
  else 0

/-- Repaired zero-activation selector `H(i, j)`: odd bit selects `\|W_0^{L-j+1}\|_2`, even bit
selects `\|\Delta W^{L-j+1}\|_2`, matching the recursive collapse in
`\label{fig:AB_recursivecollapse}` and `\label{subsubsec:proof_of_theorem}`. -/
noncomputable def hFactor {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W₀ ΔW : LayerWeights L d) (i j : ℕ) : ℝ :=
  if hj : 1 ≤ j ∧ j ≤ L then
    let idx : Fin L := ⟨L - j, by omega⟩
    if (i / 2 ^ (psiLog i - j)) % 2 = 1 then
      Matrix.spectralNorm (W₀ idx)
    else
      Matrix.spectralNorm (ΔW idx)
  else 0

/-- Literal zero-activation selector `H(i, j)` from `\label{theorem:nonlinearGenBound}`
(`3-Theoretical_Insights.tex:105-106`, `6-Appendix.tex:704-705`), with odd/even branches
swapped. -/
noncomputable def hFactorLiteral {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W₀ ΔW : LayerWeights L d) (i j : ℕ) : ℝ :=
  if hj : 1 ≤ j ∧ j ≤ L then
    let idx : Fin L := ⟨L - j, by omega⟩
    if (i / 2 ^ (psiLog i - j)) % 2 = 1 then
      Matrix.spectralNorm (ΔW idx)
    else
      Matrix.spectralNorm (W₀ idx)
  else 0

/-- Repaired offset term
`F(i) = \|\sigma_{L-\psi(i)}(0)\| \prod_{j=1}^{\psi(i)} L_{\sigma_{L-j+1}} H(i, j)`. -/
noncomputable def fOffsetTerm {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ) (σ : LayerActivations L d) (i : ℕ) : ℝ :=
  if h : psiLog i < L then
    ‖σ ⟨L - psiLog i - 1, by omega⟩ 0‖ *
      ∏ j ∈ Finset.Icc 1 (psiLog i),
        if hj : 1 ≤ j ∧ j ≤ L then
          L_σ ⟨L - j, by omega⟩ * hFactor W₀ ΔW i j
        else 0
  else 0

/-- Literal offset term `F(i)` using `hFactorLiteral`. -/
noncomputable def fOffsetTermLiteral {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ) (σ : LayerActivations L d) (i : ℕ) : ℝ :=
  if h : psiLog i < L then
    ‖σ ⟨L - psiLog i - 1, by omega⟩ 0‖ *
      ∏ j ∈ Finset.Icc 1 (psiLog i),
        if hj : 1 ≤ j ∧ j ≤ L then
          L_σ ⟨L - j, by omega⟩ * hFactorLiteral W₀ ΔW i j
        else 0
  else 0

/-- Predicate asserting `i` is not of the form `2^a - 1` for `a \in \{1, \dots, L\}`. -/
def NotPowTwoSubOne (L i : ℕ) : Prop :=
  ∀ a ∈ Finset.Icc 1 L, i ≠ 2 ^ a - 1

/-- Decidability of `NotPowTwoSubOne`. -/
instance instDecidableNotPowTwoSubOne (L i : ℕ) : Decidable (NotPowTwoSubOne L i) :=
  inferInstanceAs (Decidable (∀ a ∈ Finset.Icc 1 L, i ≠ 2 ^ a - 1))

/-- Predicate asserting `i` is not of the form `2^a` for `a \in \{1, \dots, L\}`. -/
def NotPowTwo (L i : ℕ) : Prop :=
  ∀ a ∈ Finset.Icc 1 L, i ≠ 2 ^ a

/-- Decidability of `NotPowTwo`. -/
instance instDecidableNotPowTwo (L i : ℕ) : Decidable (NotPowTwo L i) :=
  inferInstanceAs (Decidable (∀ a ∈ Finset.Icc 1 L, i ≠ 2 ^ a))

/-- Repaired perturbation correction term `\Phi_{\Delta \mathbf{W}}`
(`\label{theorem:nonlinearGenBound}`). -/
noncomputable def phiDeltaW {L : ℕ} {d : Fin (L + 1) → ℕ}
    (C L_L : ℝ) (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ)
    (σ : LayerActivations L d) : ℝ :=
  2 * L_L *
    (C * (∏ i : Fin L, L_σ i) *
        ∑ i ∈ Finset.Icc 1 (2 ^ L - 1), ∏ j ∈ Finset.Icc 1 L, pFactor W₀ ΔW i j +
      ∑ i ∈ (Finset.Icc 1 (2 ^ L - 2)).filter (NotPowTwoSubOne L),
        fOffsetTerm W₀ ΔW L_σ σ i)

/-- Repaired perturbation correction term `\Phi_{\mathbf{W}_0}` (with lower summation index
`i = 3` from `6-Appendix.tex:1015`). -/
noncomputable def phiW0 {L : ℕ} {d : Fin (L + 1) → ℕ}
    (C L_L : ℝ) (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ)
    (σ : LayerActivations L d) : ℝ :=
  2 * L_L *
    (C * (∏ i : Fin L, L_σ i) *
        ∑ i ∈ Finset.Icc 2 (2 ^ L), ∏ j ∈ Finset.Icc 1 L, pFactor W₀ ΔW i j +
      ∑ i ∈ (Finset.Icc 3 (2 ^ L - 1)).filter (NotPowTwo L),
        fOffsetTerm W₀ ΔW L_σ σ i)

/-- Literal `\Phi_{\Delta \mathbf{W}}` from `3-Theoretical_Insights.tex:90` using
`pFactorLiteral` and `fOffsetTermLiteral`. -/
noncomputable def phiDeltaWLiteral {L : ℕ} {d : Fin (L + 1) → ℕ}
    (C L_L : ℝ) (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ)
    (σ : LayerActivations L d) : ℝ :=
  2 * L_L *
    (C * (∏ i : Fin L, L_σ i) *
        ∑ i ∈ Finset.Icc 1 (2 ^ L - 1), ∏ j ∈ Finset.Icc 1 L, pFactorLiteral W₀ ΔW i j +
      ∑ i ∈ (Finset.Icc 1 (2 ^ L - 2)).filter (NotPowTwoSubOne L),
        fOffsetTermLiteral W₀ ΔW L_σ σ i)

/-- Literal `\Phi_{\mathbf{W}_0}` from `3-Theoretical_Insights.tex:91-92` using `pFactorLiteral`,
`fOffsetTermLiteral`, and omitted lower index `i = 1`. -/
noncomputable def phiW0Literal {L : ℕ} {d : Fin (L + 1) → ℕ}
    (C L_L : ℝ) (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ)
    (σ : LayerActivations L d) : ℝ :=
  2 * L_L *
    (C * (∏ i : Fin L, L_σ i) *
        ∑ i ∈ Finset.Icc 2 (2 ^ L), ∏ j ∈ Finset.Icc 1 L, pFactorLiteral W₀ ΔW i j +
      ∑ i ∈ (Finset.Icc 1 (2 ^ L - 1)).filter (NotPowTwo L),
        fOffsetTermLiteral W₀ ΔW L_σ σ i)

/-- Definitional unfolding of `pFactor`. -/
theorem pFactor_def {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W₀ ΔW : LayerWeights L d) (i j : ℕ) :
    pFactor W₀ ΔW i j =
      if hj : 1 ≤ j ∧ j ≤ L then
        let idx : Fin L := ⟨L - j, by omega⟩
        if ((i - 1) / 2 ^ (L - j)) % 2 = 1 then
          Matrix.spectralNorm (W₀ idx)
        else
          Matrix.spectralNorm (ΔW idx)
      else 0 := (rfl)

/-- Definitional unfolding of `pFactorLiteral`. -/
theorem pFactorLiteral_def {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W₀ ΔW : LayerWeights L d) (i j : ℕ) :
    pFactorLiteral W₀ ΔW i j =
      if hj : 1 ≤ j ∧ j ≤ L then
        let idx : Fin L := ⟨L - j, by omega⟩
        if ((i - 1) / 2 ^ (L - 1)) % 2 = 1 then
          Matrix.spectralNorm (W₀ idx)
        else
          Matrix.spectralNorm (ΔW idx)
      else 0 := (rfl)

/-- Definitional unfolding of `hFactor`. -/
theorem hFactor_def {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W₀ ΔW : LayerWeights L d) (i j : ℕ) :
    hFactor W₀ ΔW i j =
      if hj : 1 ≤ j ∧ j ≤ L then
        let idx : Fin L := ⟨L - j, by omega⟩
        if (i / 2 ^ (psiLog i - j)) % 2 = 1 then
          Matrix.spectralNorm (W₀ idx)
        else
          Matrix.spectralNorm (ΔW idx)
      else 0 := (rfl)

/-- Definitional unfolding of `hFactorLiteral`. -/
theorem hFactorLiteral_def {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W₀ ΔW : LayerWeights L d) (i j : ℕ) :
    hFactorLiteral W₀ ΔW i j =
      if hj : 1 ≤ j ∧ j ≤ L then
        let idx : Fin L := ⟨L - j, by omega⟩
        if (i / 2 ^ (psiLog i - j)) % 2 = 1 then
          Matrix.spectralNorm (ΔW idx)
        else
          Matrix.spectralNorm (W₀ idx)
      else 0 := (rfl)

/-- Definitional unfolding of `fOffsetTerm`. -/
theorem fOffsetTerm_def {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ) (σ : LayerActivations L d) (i : ℕ) :
    fOffsetTerm W₀ ΔW L_σ σ i =
      if h : psiLog i < L then
        ‖σ ⟨L - psiLog i - 1, by omega⟩ 0‖ *
          ∏ j ∈ Finset.Icc 1 (psiLog i),
            if hj : 1 ≤ j ∧ j ≤ L then
              L_σ ⟨L - j, by omega⟩ * hFactor W₀ ΔW i j
            else 0
      else 0 := (rfl)

/-- Definitional unfolding of `fOffsetTermLiteral`. -/
theorem fOffsetTermLiteral_def {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ) (σ : LayerActivations L d) (i : ℕ) :
    fOffsetTermLiteral W₀ ΔW L_σ σ i =
      if h : psiLog i < L then
        ‖σ ⟨L - psiLog i - 1, by omega⟩ 0‖ *
          ∏ j ∈ Finset.Icc 1 (psiLog i),
            if hj : 1 ≤ j ∧ j ≤ L then
              L_σ ⟨L - j, by omega⟩ * hFactorLiteral W₀ ΔW i j
            else 0
      else 0 := (rfl)

/-- Definitional unfolding of `phiDeltaW`. -/
theorem phiDeltaW_def {L : ℕ} {d : Fin (L + 1) → ℕ}
    (C L_L : ℝ) (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ)
    (σ : LayerActivations L d) :
    phiDeltaW C L_L W₀ ΔW L_σ σ =
      2 * L_L *
        (C * (∏ i : Fin L, L_σ i) *
            ∑ i ∈ Finset.Icc 1 (2 ^ L - 1), ∏ j ∈ Finset.Icc 1 L, pFactor W₀ ΔW i j +
          ∑ i ∈ (Finset.Icc 1 (2 ^ L - 2)).filter (NotPowTwoSubOne L),
            fOffsetTerm W₀ ΔW L_σ σ i) := (rfl)

/-- Definitional unfolding of `phiW0`. -/
theorem phiW0_def {L : ℕ} {d : Fin (L + 1) → ℕ}
    (C L_L : ℝ) (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ)
    (σ : LayerActivations L d) :
    phiW0 C L_L W₀ ΔW L_σ σ =
      2 * L_L *
        (C * (∏ i : Fin L, L_σ i) *
            ∑ i ∈ Finset.Icc 2 (2 ^ L), ∏ j ∈ Finset.Icc 1 L, pFactor W₀ ΔW i j +
          ∑ i ∈ (Finset.Icc 3 (2 ^ L - 1)).filter (NotPowTwo L),
            fOffsetTerm W₀ ΔW L_σ σ i) := (rfl)

/-- Definitional unfolding of `phiDeltaWLiteral`. -/
theorem phiDeltaWLiteral_def {L : ℕ} {d : Fin (L + 1) → ℕ}
    (C L_L : ℝ) (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ)
    (σ : LayerActivations L d) :
    phiDeltaWLiteral C L_L W₀ ΔW L_σ σ =
      2 * L_L *
        (C * (∏ i : Fin L, L_σ i) *
            ∑ i ∈ Finset.Icc 1 (2 ^ L - 1), ∏ j ∈ Finset.Icc 1 L, pFactorLiteral W₀ ΔW i j +
          ∑ i ∈ (Finset.Icc 1 (2 ^ L - 2)).filter (NotPowTwoSubOne L),
            fOffsetTermLiteral W₀ ΔW L_σ σ i) := (rfl)

/-- Definitional unfolding of `phiW0Literal`. -/
theorem phiW0Literal_def {L : ℕ} {d : Fin (L + 1) → ℕ}
    (C L_L : ℝ) (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ)
    (σ : LayerActivations L d) :
    phiW0Literal C L_L W₀ ΔW L_σ σ =
      2 * L_L *
        (C * (∏ i : Fin L, L_σ i) *
            ∑ i ∈ Finset.Icc 2 (2 ^ L), ∏ j ∈ Finset.Icc 1 L, pFactorLiteral W₀ ΔW i j +
          ∑ i ∈ (Finset.Icc 1 (2 ^ L - 1)).filter (NotPowTwo L),
            fOffsetTermLiteral W₀ ΔW L_σ σ i) := (rfl)

end GeneralizationBookkeeping

/-! ### 4. Self-Attention Head Definitions -/

section AttentionHead

/-- Horizontal concatenation `[W_Q | W_K | W_V]` of three `mHat × d_k` projection matrices
into `Matrix (Fin mHat) (Fin d_k ⊕ Fin d_k ⊕ Fin d_k) ℝ` (`\label{thm:attn_head}`). -/
def qkvConcat {mHat d_k : ℕ} (W_Q W_K W_V : Matrix (Fin mHat) (Fin d_k) ℝ) :
    Matrix (Fin mHat) (Fin d_k ⊕ Fin d_k ⊕ Fin d_k) ℝ :=
  Matrix.of fun i c ↦ match c with
    | Sum.inl j => W_Q i j
    | Sum.inr (Sum.inl j) => W_K i j
    | Sum.inr (Sum.inr j) => W_V i j

/-- Entrywise evaluation of `qkvConcat`. -/
@[simp] theorem qkvConcat_inl {mHat d_k : ℕ} (W_Q W_K W_V : Matrix (Fin mHat) (Fin d_k) ℝ)
    (i : Fin mHat) (j : Fin d_k) : qkvConcat W_Q W_K W_V i (Sum.inl j) = W_Q i j := (rfl)

/-- Entrywise evaluation of `qkvConcat` on the key block. -/
@[simp] theorem qkvConcat_inr_inl {mHat d_k : ℕ} (W_Q W_K W_V : Matrix (Fin mHat) (Fin d_k) ℝ)
    (i : Fin mHat) (j : Fin d_k) :
    qkvConcat W_Q W_K W_V i (Sum.inr (Sum.inl j)) = W_K i j := (rfl)

/-- Entrywise evaluation of `qkvConcat` on the value block. -/
@[simp] theorem qkvConcat_inr_inr {mHat d_k : ℕ} (W_Q W_K W_V : Matrix (Fin mHat) (Fin d_k) ℝ)
    (i : Fin mHat) (j : Fin d_k) :
    qkvConcat W_Q W_K W_V i (Sum.inr (Sum.inr j)) = W_V i j := (rfl)

/-- Linear map `\mathcal{T}_{\mathbf{W}}(X) = [X W_Q \mid X W_K \mid X W_V]`
(`\label{thm:attn_head}`). -/
def qkvLinear {nHat mHat d_k : ℕ} (X : Matrix (Fin nHat) (Fin mHat) ℝ)
    (W_Q W_K W_V : Matrix (Fin mHat) (Fin d_k) ℝ) :
    Matrix (Fin nHat) (Fin d_k ⊕ Fin d_k ⊕ Fin d_k) ℝ :=
  X * qkvConcat W_Q W_K W_V

/-- Definitional unfolding of `qkvLinear`. -/
theorem qkvLinear_def {nHat mHat d_k : ℕ} (X : Matrix (Fin nHat) (Fin mHat) ℝ)
    (W_Q W_K W_V : Matrix (Fin mHat) (Fin d_k) ℝ) :
    qkvLinear X W_Q W_K W_V = X * qkvConcat W_Q W_K W_V := (rfl)

/-- Extraction of `(Q, K, V)` blocks from a concatenated `nHat × (3 * d_k)` matrix. -/
def extractQBlock {nHat d_k : ℕ} (T : Matrix (Fin nHat) (Fin d_k ⊕ Fin d_k ⊕ Fin d_k) ℝ) :
    Matrix (Fin nHat) (Fin d_k) ℝ :=
  Matrix.of fun i j ↦ T i (Sum.inl j)

/-- Extraction of the `K` block from a concatenated `nHat × (3 * d_k)` matrix. -/
def extractKBlock {nHat d_k : ℕ} (T : Matrix (Fin nHat) (Fin d_k ⊕ Fin d_k ⊕ Fin d_k) ℝ) :
    Matrix (Fin nHat) (Fin d_k) ℝ :=
  Matrix.of fun i j ↦ T i (Sum.inr (Sum.inl j))

/-- Extraction of the `V` block from a concatenated `nHat × (3 * d_k)` matrix. -/
def extractVBlock {nHat d_k : ℕ} (T : Matrix (Fin nHat) (Fin d_k ⊕ Fin d_k ⊕ Fin d_k) ℝ) :
    Matrix (Fin nHat) (Fin d_k) ℝ :=
  Matrix.of fun i j ↦ T i (Sum.inr (Sum.inr j))

/-- Block extraction recovers `X * W_Q`. -/
@[simp] theorem extractQBlock_qkvLinear {nHat mHat d_k : ℕ}
    (X : Matrix (Fin nHat) (Fin mHat) ℝ) (W_Q W_K W_V : Matrix (Fin mHat) (Fin d_k) ℝ) :
    extractQBlock (qkvLinear X W_Q W_K W_V) = X * W_Q := by
  ext i j; rfl

/-- Block extraction recovers `X * W_K`. -/
@[simp] theorem extractKBlock_qkvLinear {nHat mHat d_k : ℕ}
    (X : Matrix (Fin nHat) (Fin mHat) ℝ) (W_Q W_K W_V : Matrix (Fin mHat) (Fin d_k) ℝ) :
    extractKBlock (qkvLinear X W_Q W_K W_V) = X * W_K := by
  ext i j; rfl

/-- Block extraction recovers `X * W_V`. -/
@[simp] theorem extractVBlock_qkvLinear {nHat mHat d_k : ℕ}
    (X : Matrix (Fin nHat) (Fin mHat) ℝ) (W_Q W_K W_V : Matrix (Fin mHat) (Fin d_k) ℝ) :
    extractVBlock (qkvLinear X W_Q W_K W_V) = X * W_V := by
  ext i j; rfl

/-- Nonlinear self-attention score operator
`\sigma_{(QKV)}(Q, K, V) = \mathrm{Softmax}(Q K^\top / \sqrt{d_k} + M) V`
(`\label{thm:attn_head}`). -/
noncomputable def attnQKVNonlin {nHat d_k : ℕ} (M : Matrix (Fin nHat) (Fin nHat) ℝ)
    (T : Matrix (Fin nHat) (Fin d_k ⊕ Fin d_k ⊕ Fin d_k) ℝ) :
    Matrix (Fin nHat) (Fin d_k) ℝ :=
  let Q := extractQBlock T
  let K := extractKBlock T
  let V := extractVBlock T
  Matrix.rowSoftmax ((1 / Real.sqrt (d_k : ℝ)) • (Q * Kᵀ) + M) * V

/-- Definitional unfolding of `attnQKVNonlin`. -/
theorem attnQKVNonlin_def {nHat d_k : ℕ} (M : Matrix (Fin nHat) (Fin nHat) ℝ)
    (T : Matrix (Fin nHat) (Fin d_k ⊕ Fin d_k ⊕ Fin d_k) ℝ) :
    attnQKVNonlin M T =
      Matrix.rowSoftmax
          ((1 / Real.sqrt (d_k : ℝ)) • (extractQBlock T * (extractKBlock T)ᵀ) + M) *
        extractVBlock T := (rfl)

/-- Single self-attention head output
`\mathcal{V}_{\mathbf{W}}(X) = (\sigma_{(QKV)} \circ \mathcal{T}_{\mathbf{W}}(X)) W_O`
(`\label{thm:attn_head}`). -/
noncomputable def attnHead {nHat mHat d_k d_out : ℕ}
    (M : Matrix (Fin nHat) (Fin nHat) ℝ) (W_Q W_K W_V : Matrix (Fin mHat) (Fin d_k) ℝ)
    (W_O : Matrix (Fin d_k) (Fin d_out) ℝ) (X : Matrix (Fin nHat) (Fin mHat) ℝ) :
    Matrix (Fin nHat) (Fin d_out) ℝ :=
  attnQKVNonlin M (qkvLinear X W_Q W_K W_V) * W_O

/-- Definitional unfolding of `attnHead`. -/
theorem attnHead_def {nHat mHat d_k d_out : ℕ}
    (M : Matrix (Fin nHat) (Fin nHat) ℝ) (W_Q W_K W_V : Matrix (Fin mHat) (Fin d_k) ℝ)
    (W_O : Matrix (Fin d_k) (Fin d_out) ℝ) (X : Matrix (Fin nHat) (Fin mHat) ℝ) :
    attnHead M W_Q W_K W_V W_O X = attnQKVNonlin M (qkvLinear X W_Q W_K W_V) * W_O := (rfl)

end AttentionHead

end Papers.arxiv_2606_13767
