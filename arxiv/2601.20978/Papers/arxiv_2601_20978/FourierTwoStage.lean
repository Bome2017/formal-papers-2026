module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omid Khosravi and Mehdi Tatari,
   "Characteristic-Based Physics-Informed Neural Networks for Advection Equations with a Focus
   on Discontinuous Solutions", arXiv:2601.20978v2, https://arxiv.org/abs/2601.20978v2. Original
   paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.FourierFeature
public import PaperLib.NumericalAnalysis.NeuralNetwork.LoopedNetwork
public import Papers.arxiv_2601_20978.AdvectionProblem

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Fourier Feature Mapping and Two-Stage Trainable Fourier-PINN Model

Formalizes Section 3.2 (`\label{sec:fourier}`, lines 193--212) of Omid Khosravi and Mehdi Tatari,
*Characteristic-Based Physics-Informed Neural Networks for Advection Equations with a Focus on
Discontinuous Solutions* (`arXiv:2601.20978v2`, `PINNs_en.tex`),
using standard Lean axioms.

## Main declarations

- **`d`-dimensional Fourier mapping (lines 193--207)**: `spaceTimeInput`, `spaceTimeFourierMap`,
  `spaceTimeFourierKernel`, `sum_sq_spaceTimeFourierMap`, `norm_spaceTimeFourierEuclid`,
  `integral_spaceTimeFourierKernel_gaussian`, `expected_spaceTimeFourierKernel_strictAnti_of_ne`,
  `contDiff_spaceTimeInput`, `contDiff_spaceTimeFourierMap`.
- **1D specialization**: `advectionInput`, `advectionFourierMap`, `advectionFourierKernel`,
  `sum_sq_advectionFourierMap`, `norm_advectionFourierEuclid`,
  `integral_advectionFourierKernel_gaussian`, `expected_advectionFourierKernel_strictAnti_of_ne`,
  `contDiff_advectionInput`, `contDiff_advectionFourierMap`.
- **Two-stage model (lines 208--212)**: `affineLayerOfParams`, `annChainOfParams`,
  `twoStageParamModelDim`, `contDiff_twoStageParamModelDim{_tanh}`, `twoStageParamModel`,
  `contDiff_twoStageParamModel{_tanh}`, `hasDerivAt_tanh`, zero-bias characterization via canonical
  `NeuralNetwork.ANNChain.ZeroBias` (`zeroBias_iff_layerAt`), `IsGlorotUniformBoundedChain`,
  `witnessTwoStageTemplate` (4 witness theorems), `twoStageIBVPLoss`, `twoStageIBVPLoss_descent`,
  `twoStageIBVPLoss_coordMin_preserved_of_fixed`, `twoStageIBVPLoss_coordMin_not_globalMin_witness`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2601_20978

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-! ### 1. `d`-Dimensional Space-Time Fourier Feature Mapping (lines 193--207) -/

/-- `(d + 1)`-dimensional space-time input `[x, t]ᵀ : Fin (d + 1) → ℝ` (`PINNs_en.tex:204`). -/
def spaceTimeInput {d : ℕ} (x : Fin d → ℝ) (t : ℝ) : Fin (d + 1) → ℝ := Fin.snoc x t
lemma spaceTimeInput_def {d : ℕ} (x : Fin d → ℝ) (t : ℝ) :
    spaceTimeInput x t = Fin.snoc x t := by rw [spaceTimeInput]
@[simp, grind =] lemma spaceTimeInput_apply {d : ℕ} (x : Fin d → ℝ) (t : ℝ) (i : Fin (d + 1)) :
    spaceTimeInput x t i = Fin.snoc (α := fun _ ↦ ℝ) x t i := by rw [spaceTimeInput]
lemma spaceTimeInput_castSucc {d : ℕ} (x : Fin d → ℝ) (t : ℝ) (i : Fin d) :
    spaceTimeInput x t i.castSucc = x i := by rw [spaceTimeInput_apply, Fin.snoc_castSucc]
lemma spaceTimeInput_last {d : ℕ} (x : Fin d → ℝ) (t : ℝ) :
    spaceTimeInput x t (Fin.last d) = t := by rw [spaceTimeInput_apply, Fin.snoc_last]
lemma mulVec_spaceTimeInput {d D : ℕ} (B : Matrix (Fin D) (Fin (d + 1)) ℝ)
    (x : Fin d → ℝ) (t : ℝ) (i : Fin D) : (B.mulVec (spaceTimeInput x t)) i =
      (∑ j : Fin d, B i j.castSucc * x j) + B i (Fin.last d) * t := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

/-- `d`-dimensional space-time Fourier feature mapping (`\label{eq:fourier}`, lines 198--205). -/
def spaceTimeFourierMap {d D : ℕ} (B : Matrix (Fin D) (Fin (d + 1)) ℝ)
    (x : Fin d → ℝ) (t : ℝ) : Fin (2 * D) → ℝ :=
  NeuralNetwork.fourierFeatureMap B (spaceTimeInput x t)
lemma spaceTimeFourierMap_def {d D : ℕ} (B : Matrix (Fin D) (Fin (d + 1)) ℝ) (x : Fin d → ℝ)
    (t : ℝ) : spaceTimeFourierMap B x t =
      NeuralNetwork.fourierFeatureMap B (spaceTimeInput x t) := by rw [spaceTimeFourierMap]
@[simp, grind =] lemma spaceTimeFourierMap_apply {d D : ℕ} (B : Matrix (Fin D) (Fin (d + 1)) ℝ)
    (x : Fin d → ℝ) (t : ℝ) (i : Fin (2 * D)) : spaceTimeFourierMap B x t i =
      NeuralNetwork.fourierFeatureMap B (spaceTimeInput x t) i := by rw [spaceTimeFourierMap]
lemma spaceTimeFourierMap_castAdd {d D : ℕ} (B : Matrix (Fin D) (Fin (d + 1)) ℝ)
    (x : Fin d → ℝ) (t : ℝ) (i : Fin D) :
    spaceTimeFourierMap B x t ((Fin.castAdd D i).cast (Nat.two_mul D).symm) =
      Real.cos ((∑ j : Fin d, B i j.castSucc * x j) + B i (Fin.last d) * t) := by
  rw [spaceTimeFourierMap_apply, NeuralNetwork.fourierFeatureMap_castAdd, mulVec_spaceTimeInput]
lemma spaceTimeFourierMap_natAdd {d D : ℕ} (B : Matrix (Fin D) (Fin (d + 1)) ℝ)
    (x : Fin d → ℝ) (t : ℝ) (i : Fin D) :
    spaceTimeFourierMap B x t ((i.addNat D).cast (Nat.two_mul D).symm) =
      Real.sin ((∑ j : Fin d, B i j.castSucc * x j) + B i (Fin.last d) * t) := by
  rw [spaceTimeFourierMap_apply, NeuralNetwork.fourierFeatureMap_natAdd, mulVec_spaceTimeInput]

/-- Empirical Fourier feature kernel `K_B((x₁, t₁), (x₂, t₂))` for `d`-dimensional inputs. -/
def spaceTimeFourierKernel {d D : ℕ} (B : Matrix (Fin D) (Fin (d + 1)) ℝ)
    (x₁ : Fin d → ℝ) (t₁ : ℝ) (x₂ : Fin d → ℝ) (t₂ : ℝ) : ℝ :=
  NeuralNetwork.fourierFeatureKernel B (spaceTimeInput x₁ t₁) (spaceTimeInput x₂ t₂)
lemma spaceTimeFourierKernel_def {d D : ℕ} (B : Matrix (Fin D) (Fin (d + 1)) ℝ)
    (x₁ : Fin d → ℝ) (t₁ : ℝ) (x₂ : Fin d → ℝ) (t₂ : ℝ) :
    spaceTimeFourierKernel B x₁ t₁ x₂ t₂ = NeuralNetwork.fourierFeatureKernel B
      (spaceTimeInput x₁ t₁) (spaceTimeInput x₂ t₂) := by rw [spaceTimeFourierKernel]
@[simp, grind =] lemma spaceTimeFourierKernel_apply {d D : ℕ}
    (B : Matrix (Fin D) (Fin (d + 1)) ℝ) (x₁ : Fin d → ℝ) (t₁ : ℝ) (x₂ : Fin d → ℝ) (t₂ : ℝ) :
    spaceTimeFourierKernel B x₁ t₁ x₂ t₂ = NeuralNetwork.fourierFeatureKernel B
      (spaceTimeInput x₁ t₁) (spaceTimeInput x₂ t₂) := by rw [spaceTimeFourierKernel]

/-- Explicit cosine-sum expansion of `spaceTimeFourierKernel`. -/
theorem spaceTimeFourierKernel_eq_sum_cos {d D : ℕ} (B : Matrix (Fin D) (Fin (d + 1)) ℝ)
    (x₁ : Fin d → ℝ) (t₁ : ℝ) (x₂ : Fin d → ℝ) (t₂ : ℝ) :
    spaceTimeFourierKernel B x₁ t₁ x₂ t₂ =
      (∑ i : Fin D, Real.cos ((∑ j : Fin d, B i j.castSucc * (x₁ j - x₂ j)) +
        B i (Fin.last d) * (t₁ - t₂))) / (D : ℝ) := by
  rw [spaceTimeFourierKernel_def, NeuralNetwork.fourierFeatureKernel_eq_sum_cos]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

/-- Every `d`-dimensional space-time Fourier feature vector has squared `ℓ²` norm `D`. -/
theorem sum_sq_spaceTimeFourierMap {d D : ℕ} (B : Matrix (Fin D) (Fin (d + 1)) ℝ)
    (x : Fin d → ℝ) (t : ℝ) :
    (∑ i : Fin (2 * D), (spaceTimeFourierMap B x t i) ^ 2) = (D : ℝ) :=
  NeuralNetwork.sum_sq_fourierFeatureMap B (spaceTimeInput x t)

/-- The Euclidean `L²` norm of `WithLp.toLp 2 (spaceTimeFourierMap B x t)` equals `√D`. -/
@[simp, grind =] theorem norm_spaceTimeFourierEuclid {d D : ℕ}
    (B : Matrix (Fin D) (Fin (d + 1)) ℝ) (x : Fin d → ℝ) (t : ℝ) :
    ‖WithLp.toLp 2 (spaceTimeFourierMap B x t)‖ = Real.sqrt (D : ℝ) := by
  simpa [spaceTimeFourierMap_def, NeuralNetwork.fourierFeatureEuclid_def] using
    NeuralNetwork.norm_fourierFeatureEuclid B (WithLp.toLp 2 (spaceTimeInput x t))

/-- Gaussian random Fourier feature unbiasedness (line 204): expected empirical kernel under
independent `N(0, σ²)` entries of `B` equals the isotropic `(d + 1)`-dimensional Gaussian RBF. -/
theorem integral_spaceTimeFourierKernel_gaussian {d D : ℕ} (hD : 0 < D) (σ : ℝ)
    (x₁ : Fin d → ℝ) (t₁ : ℝ) (x₂ : Fin d → ℝ) (t₂ : ℝ) :
    ∫ B : Fin D → Fin (d + 1) → ℝ, spaceTimeFourierKernel (Matrix.of B) x₁ t₁ x₂ t₂
      ∂(Measure.pi fun _ : Fin D ↦ Measure.pi fun _ : Fin (d + 1) ↦
        gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) =
      Real.exp (-σ ^ 2 * ((∑ j : Fin d, (x₁ j - x₂ j) ^ 2) + (t₁ - t₂) ^ 2) / 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change ∫ B, NeuralNetwork.fourierFeatureKernel (Matrix.of B) (spaceTimeInput x₁ t₁)
    (spaceTimeInput x₂ t₂) ∂(Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 v) = _
  rw [NeuralNetwork.integral_fourierFeatureKernel_gaussian hD v]
  congr 1; simp only [Fin.sum_univ_castSucc, spaceTimeInput_castSucc, spaceTimeInput_last]; rfl

/-- Strict monotone spectral localization (line 204): increasing `0 ≤ σ₁ < σ₂` strictly decreases
the expected Gaussian random Fourier feature kernel at distinct `(x₁, t₁) ≠ (x₂, t₂)`. -/
theorem expected_spaceTimeFourierKernel_strictAnti_of_ne {d D : ℕ} (hD : 0 < D)
    {σ₁ σ₂ : ℝ} {x₁ : Fin d → ℝ} {t₁ : ℝ} {x₂ : Fin d → ℝ} {t₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσlt : σ₁ < σ₂) (hne : (x₁, t₁) ≠ (x₂, t₂)) :
    (∫ B : Fin D → Fin (d + 1) → ℝ, spaceTimeFourierKernel (Matrix.of B) x₁ t₁ x₂ t₂
      ∂(Measure.pi fun _ : Fin D ↦ Measure.pi fun _ : Fin (d + 1) ↦
        gaussianReal 0 ⟨σ₂ ^ 2, sq_nonneg σ₂⟩)) <
    (∫ B : Fin D → Fin (d + 1) → ℝ, spaceTimeFourierKernel (Matrix.of B) x₁ t₁ x₂ t₂
      ∂(Measure.pi fun _ : Fin D ↦ Measure.pi fun _ : Fin (d + 1) ↦
        gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩)) := by
  rw [integral_spaceTimeFourierKernel_gaussian hD σ₂,
    integral_spaceTimeFourierKernel_gaussian hD σ₁, Real.exp_lt_exp]
  have hr : 0 < (∑ j : Fin d, (x₁ j - x₂ j) ^ 2) + (t₁ - t₂) ^ 2 := by
    by_contra! hle
    have hs : 0 ≤ ∑ j : Fin d, (x₁ j - x₂ j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact hne (Prod.ext (funext fun j ↦ by
      have hj := Finset.single_le_sum (fun k _ ↦ sq_nonneg (x₁ k - x₂ k)) (Finset.mem_univ j)
      nlinarith [sq_nonneg (x₁ j - x₂ j), sq_nonneg (t₁ - t₂)])
      (by nlinarith [sq_nonneg (t₁ - t₂)]))
  linarith [mul_lt_mul_of_pos_right (sq_lt_sq' (by linarith) hσlt) hr]

/-- The `(d + 1)`-dimensional space-time input embedding is `ContDiff ℝ k` for every `k`. -/
theorem contDiff_spaceTimeInput {d : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : (Fin d → ℝ) × ℝ ↦ spaceTimeInput p.1 p.2) := by
  refine contDiff_pi.mpr fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [show (fun p : (Fin d → ℝ) × ℝ ↦ spaceTimeInput p.1 p.2 (Fin.last d)) =
      fun p ↦ p.2 from funext fun p ↦ spaceTimeInput_last p.1 p.2]
    exact contDiff_snd
  · rw [show (fun p : (Fin d → ℝ) × ℝ ↦ spaceTimeInput p.1 p.2 j.castSucc) =
      (fun f : Fin d → ℝ ↦ f j) ∘ Prod.fst
      from funext fun p ↦ spaceTimeInput_castSucc p.1 p.2 j]
    exact (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).comp contDiff_fst

/-- The `d`-dimensional space-time Fourier feature map is `ContDiff ℝ k` for every `k`. -/
theorem contDiff_spaceTimeFourierMap {d D : ℕ} (B : Matrix (Fin D) (Fin (d + 1)) ℝ)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : (Fin d → ℝ) × ℝ ↦ spaceTimeFourierMap B p.1 p.2) :=
  (NeuralNetwork.contDiff_fourierFeatureMap B).comp contDiff_spaceTimeInput

/-! ### 2. 1D Space-Time Specialization of the Fourier Feature Mapping -/

/-- Two-dimensional space-time input `[x, t]ᵀ : Fin 2 → ℝ` for 1D advection. -/
def advectionInput (x t : ℝ) : Fin 2 → ℝ := ![x, t]
lemma advectionInput_def (x t : ℝ) : advectionInput x t = ![x, t] := by rw [advectionInput]
@[simp, grind =] lemma advectionInput_apply (x t : ℝ) (i : Fin 2) :
    advectionInput x t i = ![x, t] i := by rw [advectionInput]
lemma advectionInput_zero (x t : ℝ) : advectionInput x t 0 = x := by rw [advectionInput]; rfl
lemma advectionInput_one (x t : ℝ) : advectionInput x t 1 = t := by rw [advectionInput]; rfl
lemma advectionInput_eq_spaceTimeInput (x t : ℝ) :
    advectionInput x t = spaceTimeInput (fun _ : Fin 1 ↦ x) t := by
  ext i; fin_cases i <;> [exact advectionInput_zero x t;
    exact (advectionInput_one x t).trans (spaceTimeInput_last _ t).symm]
lemma mulVec_advectionInput {D : ℕ} (B : Matrix (Fin D) (Fin 2) ℝ) (x t : ℝ) (i : Fin D) :
    (B.mulVec (advectionInput x t)) i = B i 0 * x + B i 1 * t := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- 1D advection Fourier feature mapping (`\label{eq:fourier}`, lines 198--205). -/
def advectionFourierMap {D : ℕ} (B : Matrix (Fin D) (Fin 2) ℝ) (x t : ℝ) : Fin (2 * D) → ℝ :=
  NeuralNetwork.fourierFeatureMap B (advectionInput x t)
lemma advectionFourierMap_def {D : ℕ} (B : Matrix (Fin D) (Fin 2) ℝ) (x t : ℝ) :
    advectionFourierMap B x t =
      NeuralNetwork.fourierFeatureMap B (advectionInput x t) := by rw [advectionFourierMap]
@[simp, grind =] lemma advectionFourierMap_apply {D : ℕ} (B : Matrix (Fin D) (Fin 2) ℝ) (x t : ℝ)
    (i : Fin (2 * D)) : advectionFourierMap B x t i =
      NeuralNetwork.fourierFeatureMap B (advectionInput x t) i := by rw [advectionFourierMap]
lemma advectionFourierMap_castAdd {D : ℕ} (B : Matrix (Fin D) (Fin 2) ℝ) (x t : ℝ) (i : Fin D) :
    advectionFourierMap B x t ((Fin.castAdd D i).cast (Nat.two_mul D).symm) =
      Real.cos (B i 0 * x + B i 1 * t) := by
  rw [advectionFourierMap_apply, NeuralNetwork.fourierFeatureMap_castAdd, mulVec_advectionInput]
lemma advectionFourierMap_natAdd {D : ℕ} (B : Matrix (Fin D) (Fin 2) ℝ) (x t : ℝ) (i : Fin D) :
    advectionFourierMap B x t ((i.addNat D).cast (Nat.two_mul D).symm) =
      Real.sin (B i 0 * x + B i 1 * t) := by
  rw [advectionFourierMap_apply, NeuralNetwork.fourierFeatureMap_natAdd, mulVec_advectionInput]

/-- Empirical Fourier feature kernel `K_B((x₁, t₁), (x₂, t₂))` for 1D space-time inputs. -/
def advectionFourierKernel {D : ℕ} (B : Matrix (Fin D) (Fin 2) ℝ) (x₁ t₁ x₂ t₂ : ℝ) : ℝ :=
  NeuralNetwork.fourierFeatureKernel B (advectionInput x₁ t₁) (advectionInput x₂ t₂)
lemma advectionFourierKernel_def {D : ℕ} (B : Matrix (Fin D) (Fin 2) ℝ) (x₁ t₁ x₂ t₂ : ℝ) :
    advectionFourierKernel B x₁ t₁ x₂ t₂ = NeuralNetwork.fourierFeatureKernel B
      (advectionInput x₁ t₁) (advectionInput x₂ t₂) := by rw [advectionFourierKernel]
@[simp, grind =] lemma advectionFourierKernel_apply {D : ℕ} (B : Matrix (Fin D) (Fin 2) ℝ)
    (x₁ t₁ x₂ t₂ : ℝ) : advectionFourierKernel B x₁ t₁ x₂ t₂ = NeuralNetwork.fourierFeatureKernel B
      (advectionInput x₁ t₁) (advectionInput x₂ t₂) := by rw [advectionFourierKernel]

/-- Explicit cosine-sum expansion of `advectionFourierKernel`. -/
theorem advectionFourierKernel_eq_sum_cos {D : ℕ} (B : Matrix (Fin D) (Fin 2) ℝ)
    (x₁ t₁ x₂ t₂ : ℝ) : advectionFourierKernel B x₁ t₁ x₂ t₂ =
      (∑ i : Fin D, Real.cos (B i 0 * (x₁ - x₂) + B i 1 * (t₁ - t₂))) / (D : ℝ) := by
  rw [advectionFourierKernel_def, NeuralNetwork.fourierFeatureKernel_eq_sum_cos]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Every 1D advection Fourier feature vector has squared `ℓ²` norm `D`. -/
theorem sum_sq_advectionFourierMap {D : ℕ} (B : Matrix (Fin D) (Fin 2) ℝ) (x t : ℝ) :
    (∑ i : Fin (2 * D), (advectionFourierMap B x t i) ^ 2) = (D : ℝ) :=
  NeuralNetwork.sum_sq_fourierFeatureMap B (advectionInput x t)

/-- The Euclidean `L²` norm of `WithLp.toLp 2 (advectionFourierMap B x t)` equals `√D`. -/
@[simp, grind =] theorem norm_advectionFourierEuclid {D : ℕ} (B : Matrix (Fin D) (Fin 2) ℝ)
    (x t : ℝ) : ‖WithLp.toLp 2 (advectionFourierMap B x t)‖ = Real.sqrt (D : ℝ) := by
  simpa [advectionFourierMap_def, NeuralNetwork.fourierFeatureEuclid_def] using
    NeuralNetwork.norm_fourierFeatureEuclid B (WithLp.toLp 2 (advectionInput x t))

/-- Gaussian random Fourier feature unbiasedness in 1D (line 204). -/
theorem integral_advectionFourierKernel_gaussian {D : ℕ} (hD : 0 < D) (σ x₁ t₁ x₂ t₂ : ℝ) :
    ∫ B : Fin D → Fin 2 → ℝ, advectionFourierKernel (Matrix.of B) x₁ t₁ x₂ t₂
      ∂(Measure.pi fun _ : Fin D ↦ Measure.pi fun _ : Fin 2 ↦
        gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) =
      Real.exp (-σ ^ 2 * ((x₁ - x₂) ^ 2 + (t₁ - t₂) ^ 2) / 2) := by
  simpa [advectionFourierKernel_def, spaceTimeFourierKernel_def, advectionInput_eq_spaceTimeInput]
    using integral_spaceTimeFourierKernel_gaussian (d := 1) hD σ (fun _ ↦ x₁) t₁ (fun _ ↦ x₂) t₂

/-- Strict monotone spectral localization in 1D (line 204). -/
theorem expected_advectionFourierKernel_strictAnti_of_ne {D : ℕ} (hD : 0 < D)
    {σ₁ σ₂ x₁ t₁ x₂ t₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσlt : σ₁ < σ₂) (hne : (x₁, t₁) ≠ (x₂, t₂)) :
    (∫ B : Fin D → Fin 2 → ℝ, advectionFourierKernel (Matrix.of B) x₁ t₁ x₂ t₂
      ∂(Measure.pi fun _ : Fin D ↦ Measure.pi fun _ : Fin 2 ↦
        gaussianReal 0 ⟨σ₂ ^ 2, sq_nonneg σ₂⟩)) <
    (∫ B : Fin D → Fin 2 → ℝ, advectionFourierKernel (Matrix.of B) x₁ t₁ x₂ t₂
      ∂(Measure.pi fun _ : Fin D ↦ Measure.pi fun _ : Fin 2 ↦
        gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩)) := by
  have hne1 : ((fun _ : Fin 1 ↦ x₁), t₁) ≠ ((fun _ : Fin 1 ↦ x₂), t₂) := fun h ↦
    hne (Prod.ext (congrFun (Prod.mk.inj h).1 0) (Prod.mk.inj h).2)
  simpa [advectionFourierKernel_def, spaceTimeFourierKernel_def, advectionInput_eq_spaceTimeInput]
    using expected_spaceTimeFourierKernel_strictAnti_of_ne (d := 1) hD hσ₁ hσlt hne1

/-- The 1D space-time input embedding `(x, t) ↦ advectionInput x t` is `ContDiff ℝ k`. -/
theorem contDiff_advectionInput {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : ℝ × ℝ ↦ advectionInput p.1 p.2) := by
  refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i <;> [exact contDiff_fst; exact contDiff_snd]

/-- The 1D advection Fourier feature map `(x, t) ↦ advectionFourierMap B x t` is `ContDiff ℝ k`. -/
theorem contDiff_advectionFourierMap {D : ℕ} (B : Matrix (Fin D) (Fin 2) ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : ℝ × ℝ ↦ advectionFourierMap B p.1 p.2) :=
  (NeuralNetwork.contDiff_fourierFeatureMap B).comp contDiff_advectionInput

/-! ### 3. Trainable Fourier Feature Mapping and Two-Stage Model (lines 208--212) -/

-- Local parameter-flattening helpers on canonical `NeuralNetwork.AffineLayer` / `ANNChain`
-- (the upstream `PseudoDimension` module is currently unbuildable due to transitive errors in
-- `PaperLib.LinearAlgebra.PiTensorProduct.Basic` and `Projectivization.ZeroLocus`).

/-- Construct an `AffineLayer m n` from a flat parameter vector `θ : Fin (n * (m + 1)) → ℝ`. -/
def affineLayerOfParams {m n : ℕ} (θ : Fin (n * (m + 1)) → ℝ) : NeuralNetwork.AffineLayer m n where
  weight i j := θ (finProdFinEquiv (i, j.castSucc))
  bias i := θ (finProdFinEquiv (i, Fin.last m))
lemma affineLayerOfParams_def {m n : ℕ} (θ : Fin (n * (m + 1)) → ℝ) :
    affineLayerOfParams θ = ⟨fun i j ↦ θ (finProdFinEquiv (i, j.castSucc)),
      fun i ↦ θ (finProdFinEquiv (i, Fin.last m))⟩ := by rw [affineLayerOfParams]
@[simp, grind =] lemma affineLayerOfParams_weight {m n : ℕ} (θ : Fin (n * (m + 1)) → ℝ)
    (i : Fin n) (j : Fin m) : (affineLayerOfParams θ).weight i j =
      θ (finProdFinEquiv (i, j.castSucc)) := by rw [affineLayerOfParams]
@[simp, grind =] lemma affineLayerOfParams_bias {m n : ℕ} (θ : Fin (n * (m + 1)) → ℝ)
    (i : Fin n) : (affineLayerOfParams θ).bias i =
      θ (finProdFinEquiv (i, Fin.last m)) := by rw [affineLayerOfParams]

/-- Populate an `ANNChain m n` matching `c₀`'s shape from `θ : Fin c₀.paramCount → ℝ`. -/
def annChainOfParams : {m n : ℕ} → (c₀ : NeuralNetwork.ANNChain m n) →
    (Fin c₀.paramCount → ℝ) → NeuralNetwork.ANNChain m n
  | _, _, .single _, θ => .single (affineLayerOfParams θ)
  | m, _, @NeuralNetwork.ANNChain.cons _ k _ _ tail₀, θ =>
      .cons (affineLayerOfParams fun p ↦ θ (Fin.castAdd tail₀.paramCount p))
        (annChainOfParams tail₀ fun q ↦ θ (Fin.natAdd (k * (m + 1)) q))
@[simp, grind =] lemma annChainOfParams_single {m n : ℕ} (L₀ : NeuralNetwork.AffineLayer m n)
    (θ : Fin (n * (m + 1)) → ℝ) :
    annChainOfParams (.single L₀) θ = .single (affineLayerOfParams θ) :=
  annChainOfParams.eq_1 _ _ L₀ θ
@[simp, grind =] lemma annChainOfParams_cons {m k n : ℕ} (head₀ : NeuralNetwork.AffineLayer m k)
    (tail₀ : NeuralNetwork.ANNChain k n) (θ : Fin (k * (m + 1) + tail₀.paramCount) → ℝ) :
    annChainOfParams (.cons head₀ tail₀) θ =
      .cons (affineLayerOfParams fun p ↦ θ (Fin.castAdd tail₀.paramCount p))
        (annChainOfParams tail₀ fun q ↦ θ (Fin.natAdd (k * (m + 1)) q)) :=
  annChainOfParams.eq_2 _ _ _ head₀ tail₀ θ

section ParamModelDim

variable {d D : ℕ} (Φ₀ : NeuralNetwork.ANN) (h_in : Φ₀.inDim = 2 * D) (h_out : Φ₀.outDim = 1)
  (a : ℝ → ℝ) (B : Matrix (Fin D) (Fin (d + 1)) ℝ) (θ₂ : Fin Φ₀.chain.paramCount → ℝ)

/-- General `d`-dimensional parametric two-stage Fourier-PINN model
`û(x, t; B, θ₂) = N(γ(x, t; B); θ₂)` (`\label{sec:trainable_fourier}`, line 211). -/
def twoStageParamModelDim (p : (Fin d → ℝ) × ℝ) : ℝ :=
  NeuralNetwork.fourierANNRealizeScalar B
    ⟨Φ₀.inDim, Φ₀.outDim, annChainOfParams Φ₀.chain θ₂⟩ a h_in h_out
    (spaceTimeInput p.1 p.2)
lemma twoStageParamModelDim_def (p : (Fin d → ℝ) × ℝ) :
    twoStageParamModelDim Φ₀ h_in h_out a B θ₂ p =
      NeuralNetwork.fourierANNRealizeScalar B
        ⟨Φ₀.inDim, Φ₀.outDim, annChainOfParams Φ₀.chain θ₂⟩
        a h_in h_out (spaceTimeInput p.1 p.2) := by rw [twoStageParamModelDim]
@[simp, grind =] lemma twoStageParamModelDim_apply (x : Fin d → ℝ) (t : ℝ) :
    twoStageParamModelDim Φ₀ h_in h_out a B θ₂ (x, t) =
      NeuralNetwork.fourierANNRealizeScalar B
        ⟨Φ₀.inDim, Φ₀.outDim, annChainOfParams Φ₀.chain θ₂⟩
        a h_in h_out (spaceTimeInput x t) := by rw [twoStageParamModelDim]

end ParamModelDim

/-- Smoothness (`ContDiff ℝ k`) of `twoStageParamModelDim` for `ContDiff ℝ k` activation `a`. -/
theorem contDiff_twoStageParamModelDim {d D : ℕ} (Φ₀ : NeuralNetwork.ANN)
    (h_in : Φ₀.inDim = 2 * D) (h_out : Φ₀.outDim = 1) {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ k a) (B : Matrix (Fin D) (Fin (d + 1)) ℝ)
    (θ₂ : Fin Φ₀.chain.paramCount → ℝ) :
    ContDiff ℝ k (twoStageParamModelDim Φ₀ h_in h_out a B θ₂) :=
  (NeuralNetwork.contDiff_fourierANNRealizeScalar B
    ⟨Φ₀.inDim, Φ₀.outDim, annChainOfParams Φ₀.chain θ₂⟩ ha h_in h_out).comp
      contDiff_spaceTimeInput

/-- Every `Real.tanh`-activated `twoStageParamModelDim` is `ContDiff ℝ k` for every `k`. -/
theorem contDiff_twoStageParamModelDim_tanh {d D : ℕ} (Φ₀ : NeuralNetwork.ANN)
    (h_in : Φ₀.inDim = 2 * D) (h_out : Φ₀.outDim = 1) {k : WithTop ℕ∞}
    (B : Matrix (Fin D) (Fin (d + 1)) ℝ) (θ₂ : Fin Φ₀.chain.paramCount → ℝ) :
    ContDiff ℝ k (twoStageParamModelDim Φ₀ h_in h_out Real.tanh B θ₂) :=
  contDiff_twoStageParamModelDim Φ₀ h_in h_out NeuralNetwork.contDiff_tanh B θ₂

section ParamModel1D

variable {D : ℕ} (Φ₀ : NeuralNetwork.ANN) (h_in : Φ₀.inDim = 2 * D) (h_out : Φ₀.outDim = 1)
  (a : ℝ → ℝ) (B : Matrix (Fin D) (Fin 2) ℝ) (θ₂ : Fin Φ₀.chain.paramCount → ℝ)

/-- 1D parametric two-stage Fourier-PINN model `û(x, t; B, θ₂) = N(γ(x, t; B); θ₂)`
(`\label{sec:trainable_fourier}`, line 211). -/
def twoStageParamModel (p : ℝ × ℝ) : ℝ :=
  NeuralNetwork.fourierANNRealizeScalar B
    ⟨Φ₀.inDim, Φ₀.outDim, annChainOfParams Φ₀.chain θ₂⟩ a h_in h_out
    (advectionInput p.1 p.2)
lemma twoStageParamModel_def (p : ℝ × ℝ) :
    twoStageParamModel Φ₀ h_in h_out a B θ₂ p =
      NeuralNetwork.fourierANNRealizeScalar B
        ⟨Φ₀.inDim, Φ₀.outDim, annChainOfParams Φ₀.chain θ₂⟩
        a h_in h_out (advectionInput p.1 p.2) := by rw [twoStageParamModel]
@[simp, grind =] lemma twoStageParamModel_apply (x t : ℝ) :
    twoStageParamModel Φ₀ h_in h_out a B θ₂ (x, t) =
      NeuralNetwork.fourierANNRealizeScalar B
        ⟨Φ₀.inDim, Φ₀.outDim, annChainOfParams Φ₀.chain θ₂⟩
        a h_in h_out (advectionInput x t) := by rw [twoStageParamModel]
lemma twoStageParamModel_eq_twoStageParamModelDim (x t : ℝ) :
    twoStageParamModel Φ₀ h_in h_out a B θ₂ (x, t) =
      twoStageParamModelDim Φ₀ h_in h_out a B θ₂ (fun _ : Fin 1 ↦ x, t) := by
  rw [twoStageParamModel_apply, twoStageParamModelDim_apply, advectionInput_eq_spaceTimeInput]

end ParamModel1D

/-- Smoothness (`ContDiff ℝ k`) of `twoStageParamModel` for `ContDiff ℝ k` activation `a`. -/
theorem contDiff_twoStageParamModel {D : ℕ} (Φ₀ : NeuralNetwork.ANN)
    (h_in : Φ₀.inDim = 2 * D) (h_out : Φ₀.outDim = 1) {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ k a) (B : Matrix (Fin D) (Fin 2) ℝ) (θ₂ : Fin Φ₀.chain.paramCount → ℝ) :
    ContDiff ℝ k (twoStageParamModel Φ₀ h_in h_out a B θ₂) :=
  (NeuralNetwork.contDiff_fourierANNRealizeScalar B
    ⟨Φ₀.inDim, Φ₀.outDim, annChainOfParams Φ₀.chain θ₂⟩ ha h_in h_out).comp
      contDiff_advectionInput

/-- Every `Real.tanh`-activated `twoStageParamModel` is `ContDiff ℝ k` for every `k`. -/
theorem contDiff_twoStageParamModel_tanh {D : ℕ} (Φ₀ : NeuralNetwork.ANN)
    (h_in : Φ₀.inDim = 2 * D) (h_out : Φ₀.outDim = 1) {k : WithTop ℕ∞}
    (B : Matrix (Fin D) (Fin 2) ℝ) (θ₂ : Fin Φ₀.chain.paramCount → ℝ) :
    ContDiff ℝ k (twoStageParamModel Φ₀ h_in h_out Real.tanh B θ₂) :=
  contDiff_twoStageParamModel Φ₀ h_in h_out NeuralNetwork.contDiff_tanh B θ₂

/-- Pointwise derivative `HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x`. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  rw [show Real.tanh = fun y : ℝ ↦ Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv
    ?_
  have hid := Real.cosh_sq_sub_sinh_sq x
  field_simp [(Real.cosh_pos x).ne']; linarith

/-! #### Zero-Bias and Glorot Initialization Predicates and Witness (line 211) -/

/-- Canonical `NeuralNetwork.ANNChain.ZeroBias` holds iff `(c.layerAt j).bias = 0` for all
`j < c.length` (`\label{sec:trainable_fourier}`, line 211). -/
theorem zeroBias_iff_layerAt {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    c.ZeroBias ↔ ∀ j < c.length, (c.layerAt j).bias = 0 := by
  induction c with
  | single L =>
    rw [NeuralNetwork.ANNChain.zeroBias_single, NeuralNetwork.AffineLayer.zeroBias_iff]
    refine ⟨fun h j hj ↦ ?_, fun h i ↦ by
      have h0 : L.bias = 0 := h 0 (by simp)
      rw [h0]; rfl⟩
    rw [show j = 0 by simpa using hj]
    funext i
    exact h i
  | cons head tail ih =>
    rw [NeuralNetwork.ANNChain.zeroBias_cons, NeuralNetwork.AffineLayer.zeroBias_iff, ih]
    refine ⟨fun ⟨hh, ht⟩ j hj ↦ ?_, fun h ↦ ⟨fun i ↦ by
      have h0 : head.bias = 0 := h 0 (by simp)
      rw [h0]; rfl, fun j hj ↦ h (j + 1) (by simp; omega)⟩⟩
    cases j with
    | zero => funext i; exact hh i
    | succ j' => exact ht j' (by simp at hj; omega)

/-- Predicate asserting that every layer weight matrix entry lies within the Glorot uniform
initialization interval `[-√(6/(nIn + nOut)), √(6/(nIn + nOut))]` (`\label{sec:trainable_fourier}`,
line 211). -/
def IsGlorotUniformBoundedChain : {m n : ℕ} → NeuralNetwork.ANNChain m n → Prop
  | m, n, .single L => ∀ i j, |L.weight i j| ≤ NeuralNetwork.glorotUniformBound m n
  | m, _, .cons (k := k) head tail =>
      (∀ i j, |head.weight i j| ≤ NeuralNetwork.glorotUniformBound m k) ∧
        IsGlorotUniformBoundedChain tail
@[simp, grind =] lemma isGlorotUniformBoundedChain_single {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n) : IsGlorotUniformBoundedChain (.single L) ↔
      ∀ i j, |L.weight i j| ≤ NeuralNetwork.glorotUniformBound m n := by
  rw [IsGlorotUniformBoundedChain]
@[simp, grind =] lemma isGlorotUniformBoundedChain_cons {m k n : ℕ}
    (head : NeuralNetwork.AffineLayer m k) (tail : NeuralNetwork.ANNChain k n) :
    IsGlorotUniformBoundedChain (.cons head tail) ↔
      (∀ i j, |head.weight i j| ≤ NeuralNetwork.glorotUniformBound m k) ∧
        IsGlorotUniformBoundedChain tail := by rw [IsGlorotUniformBoundedChain]

/-- Concrete depth-2 `Real.tanh` template network (`[4, 2, 1]`, `D = 2` Fourier pairs) with
positive dimensions, zero biases, and Glorot-uniform-bounded weights. -/
def witnessTwoStageTemplate : NeuralNetwork.ANN :=
  ⟨4, 1, .cons (⟨Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0, 0⟩ :
      NeuralNetwork.AffineLayer 4 2)
    (.single (⟨Matrix.of fun _ _ ↦ 1, 0⟩ : NeuralNetwork.AffineLayer 2 1))⟩
@[simp, grind =] lemma witnessTwoStageTemplate_inDim : witnessTwoStageTemplate.inDim = 4 := by
  rw [witnessTwoStageTemplate]
@[simp, grind =] lemma witnessTwoStageTemplate_outDim : witnessTwoStageTemplate.outDim = 1 := by
  rw [witnessTwoStageTemplate]
@[simp, grind =] lemma witnessTwoStageTemplate_length : witnessTwoStageTemplate.length = 2 := by
  rw [witnessTwoStageTemplate]; rfl

/-- `witnessTwoStageTemplate` has strictly positive layer dimensions (`[4, 2, 1]`). -/
theorem witnessTwoStageTemplate_hasPosDims : witnessTwoStageTemplate.HasPosDims := by
  simp [witnessTwoStageTemplate]

/-- `witnessTwoStageTemplate` has identically zero biases (`NeuralNetwork.ANNChain.ZeroBias`). -/
theorem zeroBias_witnessTwoStageTemplate :
    witnessTwoStageTemplate.chain.ZeroBias := by
  rw [witnessTwoStageTemplate]; dsimp only
  rw [NeuralNetwork.ANNChain.zeroBias_cons, NeuralNetwork.ANNChain.zeroBias_single,
    NeuralNetwork.AffineLayer.zeroBias_iff, NeuralNetwork.AffineLayer.zeroBias_iff]
  exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `witnessTwoStageTemplate` satisfies `IsGlorotUniformBoundedChain`. -/
theorem isGlorotUniformBoundedChain_witnessTwoStageTemplate :
    IsGlorotUniformBoundedChain witnessTwoStageTemplate.chain := by
  rw [witnessTwoStageTemplate]; dsimp only
  rw [isGlorotUniformBoundedChain_cons, isGlorotUniformBoundedChain_single]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [show NeuralNetwork.glorotUniformBound 4 2 = 1 by
      rw [NeuralNetwork.glorotUniformBound_def]; norm_num]
    fin_cases i <;> fin_cases j <;> simp
  · have hbd : 1 ≤ NeuralNetwork.glorotUniformBound 2 1 := by
      rw [NeuralNetwork.glorotUniformBound_def]; exact Real.one_le_sqrt.mpr (by norm_num)
    simpa using hbd

/-- Nontriviality witness for `witnessTwoStageTemplate`: there exist `B` and `θ₂` realizing a
zero-bias, Glorot-uniform-bounded `Real.tanh` two-stage model separating `(0, 0)` and `(1, 0)`. -/
theorem witnessTwoStageTemplate_nontrivial :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ)
      (θ₂ : Fin witnessTwoStageTemplate.chain.paramCount → ℝ) (p₁ p₂ : ℝ × ℝ),
      (annChainOfParams witnessTwoStageTemplate.chain θ₂).ZeroBias ∧
      IsGlorotUniformBoundedChain (annChainOfParams witnessTwoStageTemplate.chain θ₂) ∧
      twoStageParamModel witnessTwoStageTemplate witnessTwoStageTemplate_inDim
        witnessTwoStageTemplate_outDim Real.tanh B θ₂ p₁ ≠
        twoStageParamModel witnessTwoStageTemplate witnessTwoStageTemplate_inDim
          witnessTwoStageTemplate_outDim Real.tanh B θ₂ p₂ := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then Real.pi else 0
  let L_h : NeuralNetwork.AffineLayer 4 2 :=
    ⟨Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0, 0⟩
  let L_t : NeuralNetwork.AffineLayer 2 1 := ⟨Matrix.of fun _ _ ↦ 1, 0⟩
  let θ_h : Fin (2 * (4 + 1)) → ℝ := fun p ↦
    if (finProdFinEquiv.symm p).2.1 = (finProdFinEquiv.symm p).1.1 then 1 else 0
  let θ_t : Fin (1 * (2 + 1)) → ℝ := fun p ↦
    if (finProdFinEquiv.symm p).2 = Fin.last 2 then 0 else 1
  let θ₂_raw : Fin (2 * (4 + 1) + 1 * (2 + 1)) → ℝ := Fin.addCases θ_h θ_t
  let θ₂ : Fin witnessTwoStageTemplate.chain.paramCount → ℝ := θ₂_raw ∘ Fin.cast rfl
  have hchain : annChainOfParams witnessTwoStageTemplate.chain θ₂ =
      witnessTwoStageTemplate.chain := by
    have h1 := (annChainOfParams_cons L_h (.single L_t) θ₂_raw).trans
      (congrArg (NeuralNetwork.ANNChain.cons _)
        (annChainOfParams_single L_t fun q ↦ θ₂_raw (Fin.natAdd (2 * (4 + 1)) q)))
    change annChainOfParams (.cons L_h (.single L_t)) θ₂_raw = .cons L_h (.single L_t)
    rw [h1]; congr 1
    · ext i j
      · simp [L_h, θ₂_raw, θ_h, eq_comm]
      · fin_cases i <;> simp [L_h, θ₂_raw, θ_h]
    · congr 1; ext i j
      · fin_cases j <;> simp [L_t, θ₂_raw, θ_t]
      · simp [L_t, θ₂_raw, θ_t]
  have heval0 : twoStageParamModel witnessTwoStageTemplate witnessTwoStageTemplate_inDim
      witnessTwoStageTemplate_outDim Real.tanh B θ₂ (0, 0) = 2 * Real.tanh 1 := by
    rw [twoStageParamModel_apply, NeuralNetwork.fourierANNRealizeScalar_apply,
      NeuralNetwork.ANN.realizeAt_apply, NeuralNetwork.ANN.realize_mk, hchain]
    simp only [witnessTwoStageTemplate, NeuralNetwork.ANNChain.realize_cons,
      NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply,
      Pi.zero_apply, add_zero, NeuralNetwork.multidimAct_apply, NeuralNetwork.fourierFeatureMap_def,
      NeuralNetwork.castVec_rfl]
    norm_num [mulVec_advectionInput, advectionInput_zero, advectionInput_one]; ring
  have heval1 : twoStageParamModel witnessTwoStageTemplate witnessTwoStageTemplate_inDim
      witnessTwoStageTemplate_outDim Real.tanh B θ₂ (1, 0) = 0 := by
    rw [twoStageParamModel_apply, NeuralNetwork.fourierANNRealizeScalar_apply,
      NeuralNetwork.ANN.realizeAt_apply, NeuralNetwork.ANN.realize_mk, hchain]
    simp only [witnessTwoStageTemplate, NeuralNetwork.ANNChain.realize_cons,
      NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply,
      Pi.zero_apply, add_zero, NeuralNetwork.multidimAct_apply, NeuralNetwork.fourierFeatureMap_def,
      NeuralNetwork.castVec_rfl]
    norm_num [B, mulVec_advectionInput, advectionInput_zero, advectionInput_one]
  have htanh_pos : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    exact div_pos (by linarith [Real.exp_lt_exp.mpr (show (-1 : ℝ) < 1 by norm_num)])
      (Real.cosh_pos 1)
  refine ⟨B, θ₂, (0, 0), (1, 0), ?_, ?_, ?_⟩
  · rw [hchain]; exact zeroBias_witnessTwoStageTemplate
  · rw [hchain]; exact isGlorotUniformBoundedChain_witnessTwoStageTemplate
  · rw [heval0, heval1]; linarith

/-! ### 4. Two-Stage IBVP Loss and Coordinate Optimization Descent (lines 211--212) -/

section OneDimLoss

variable {D : ℕ} {ι_pde ι_ic ι_bc : Type*} [Fintype ι_pde] [Fintype ι_ic] [Fintype ι_bc]
  (Φ₀ : NeuralNetwork.ANN) (h_in : Φ₀.inDim = 2 * D) (h_out : Φ₀.outDim = 1)
  (a : ℝ → ℝ) (lam_pde lam_ic lam_bc : ℝ)
  (N_op B_op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (u₀ : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
  (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bc : ι_bc → ℝ × ℝ)
  (B : Matrix (Fin D) (Fin 2) ℝ) (θ₂ : Fin Φ₀.chain.paramCount → ℝ)

/-- 1D composite PINN IBVP loss evaluated on `twoStageParamModel Φ₀ h_in h_out a B θ₂`. -/
def twoStageIBVPLoss : ℝ :=
  ibvpTotalLoss lam_pde lam_ic lam_bc N_op B_op u₀ g pts_pde pts_ic pts_bc
    (twoStageParamModel Φ₀ h_in h_out a B θ₂)
lemma twoStageIBVPLoss_def : twoStageIBVPLoss Φ₀ h_in h_out a lam_pde lam_ic lam_bc N_op B_op u₀ g
    pts_pde pts_ic pts_bc B θ₂ = ibvpTotalLoss lam_pde lam_ic lam_bc N_op B_op u₀ g
    pts_pde pts_ic pts_bc (twoStageParamModel Φ₀ h_in h_out a B θ₂) := by rw [twoStageIBVPLoss]
@[simp, grind =] lemma twoStageIBVPLoss_apply :
    twoStageIBVPLoss Φ₀ h_in h_out a lam_pde lam_ic lam_bc N_op B_op u₀ g
        pts_pde pts_ic pts_bc B θ₂ =
      lam_pde * ibvpPDELoss N_op pts_pde (twoStageParamModel Φ₀ h_in h_out a B θ₂) +
        lam_ic * ibvpICLoss u₀ pts_ic (twoStageParamModel Φ₀ h_in h_out a B θ₂) +
        lam_bc * ibvpBCLoss B_op g pts_bc (twoStageParamModel Φ₀ h_in h_out a B θ₂) := by
  rw [twoStageIBVPLoss_def, ibvpTotalLoss_def]

end OneDimLoss

/-- `twoStageIBVPLoss` is nonnegative whenever all three weights are nonnegative. -/
theorem twoStageIBVPLoss_nonneg {D : ℕ} {ι_pde ι_ic ι_bc : Type*}
    [Fintype ι_pde] [Fintype ι_ic] [Fintype ι_bc]
    (Φ₀ : NeuralNetwork.ANN) (h_in : Φ₀.inDim = 2 * D) (h_out : Φ₀.outDim = 1)
    (a : ℝ → ℝ) {lam_pde lam_ic lam_bc : ℝ}
    (hpde : 0 ≤ lam_pde) (hic : 0 ≤ lam_ic) (hbc : 0 ≤ lam_bc)
    (N_op B_op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (u₀ : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bc : ι_bc → ℝ × ℝ)
    (B : Matrix (Fin D) (Fin 2) ℝ) (θ₂ : Fin Φ₀.chain.paramCount → ℝ) :
    0 ≤ twoStageIBVPLoss Φ₀ h_in h_out a lam_pde lam_ic lam_bc N_op B_op u₀ g
      pts_pde pts_ic pts_bc B θ₂ :=
  ibvpTotalLoss_nonneg hpde hic hbc N_op B_op u₀ g pts_pde pts_ic pts_bc
    (twoStageParamModel Φ₀ h_in h_out a B θ₂)

section CoordinateDescent

variable {D : ℕ} {ι_pde ι_ic ι_bc : Type*} [Fintype ι_pde] [Fintype ι_ic] [Fintype ι_bc]
  (Φ₀ : NeuralNetwork.ANN) (h_in : Φ₀.inDim = 2 * D) (h_out : Φ₀.outDim = 1)
  (a : ℝ → ℝ) (lam_pde lam_ic lam_bc : ℝ) (N_op B_op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ)
  (u₀ : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ)
  (pts_bc : ι_bc → ℝ × ℝ) (S₁ : Set (Matrix (Fin D) (Fin 2) ℝ))
  (S₂ : Set (Fin Φ₀.chain.paramCount → ℝ))
  {B₀ B₁ : Matrix (Fin D) (Fin 2) ℝ} {θ₂₀ θ₂₁ : Fin Φ₀.chain.paramCount → ℝ}

/-- Two-stage coordinate optimization descent theorem (lines 211--212): optimizing `B` on `S₁`
with `θ₂₀` fixed and then optimizing `θ₂` on `S₂` with `B₁` fixed monotonically reduces
`twoStageIBVPLoss` and yields joint coordinatewise optimality at a Stage-2 fixed point. -/
theorem twoStageIBVPLoss_descent (hB₀ : B₀ ∈ S₁) (hθ₂₀ : θ₂₀ ∈ S₂)
    (hStage1 : IsMinOn (fun B ↦ twoStageIBVPLoss Φ₀ h_in h_out a lam_pde lam_ic lam_bc
      N_op B_op u₀ g pts_pde pts_ic pts_bc B θ₂₀) S₁ B₁)
    (hStage2 : IsMinOn (fun θ₂ ↦ twoStageIBVPLoss Φ₀ h_in h_out a lam_pde lam_ic lam_bc
      N_op B_op u₀ g pts_pde pts_ic pts_bc B₁ θ₂) S₂ θ₂₁) :
    let L := twoStageIBVPLoss Φ₀ h_in h_out a lam_pde lam_ic lam_bc
      N_op B_op u₀ g pts_pde pts_ic pts_bc
    L B₁ θ₂₀ ≤ L B₀ θ₂₀ ∧ L B₁ θ₂₁ ≤ L B₁ θ₂₀ ∧ L B₁ θ₂₁ ≤ L B₀ θ₂₀ ∧
    IsMinOn (fun θ₂ ↦ L B₁ θ₂) S₂ θ₂₁ ∧
    (θ₂₁ = θ₂₀ → IsMinOn (fun B ↦ L B θ₂₁) S₁ B₁ ∧ IsMinOn (fun θ₂ ↦ L B₁ θ₂) S₂ θ₂₁) := by
  have h1 := hStage1 hB₀; have h2 := hStage2 hθ₂₀
  refine ⟨h1, h2, h2.trans h1, hStage2, ?_⟩; rintro rfl; exact ⟨hStage1, hStage2⟩

/-- Preservation of coordinatewise optimality under strict-improvement tie-breaking. -/
theorem twoStageIBVPLoss_coordMin_preserved_of_fixed
    (hB₁_mem : B₁ ∈ S₁) (hθ₂₁_mem : θ₂₁ ∈ S₂)
    (hminB₀ : IsMinOn (fun B ↦ twoStageIBVPLoss Φ₀ h_in h_out a lam_pde lam_ic lam_bc
      N_op B_op u₀ g pts_pde pts_ic pts_bc B θ₂₀) S₁ B₀)
    (hminθ₀ : IsMinOn (fun θ₂ ↦ twoStageIBVPLoss Φ₀ h_in h_out a lam_pde lam_ic lam_bc
      N_op B_op u₀ g pts_pde pts_ic pts_bc B₀ θ₂) S₂ θ₂₀)
    (htie1 : ¬ (twoStageIBVPLoss Φ₀ h_in h_out a lam_pde lam_ic lam_bc
      N_op B_op u₀ g pts_pde pts_ic pts_bc B₁ θ₂₀ <
      twoStageIBVPLoss Φ₀ h_in h_out a lam_pde lam_ic lam_bc
      N_op B_op u₀ g pts_pde pts_ic pts_bc B₀ θ₂₀) → B₁ = B₀)
    (htie2 : ¬ (twoStageIBVPLoss Φ₀ h_in h_out a lam_pde lam_ic lam_bc
      N_op B_op u₀ g pts_pde pts_ic pts_bc B₁ θ₂₁ <
      twoStageIBVPLoss Φ₀ h_in h_out a lam_pde lam_ic lam_bc
      N_op B_op u₀ g pts_pde pts_ic pts_bc B₁ θ₂₀) → θ₂₁ = θ₂₀) :
    let L := twoStageIBVPLoss Φ₀ h_in h_out a lam_pde lam_ic lam_bc
      N_op B_op u₀ g pts_pde pts_ic pts_bc
    B₁ = B₀ ∧ θ₂₁ = θ₂₀ ∧
    IsMinOn (fun B ↦ L B θ₂₁) S₁ B₁ ∧ IsMinOn (fun θ₂ ↦ L B₁ θ₂) S₂ θ₂₁ := by
  have hB_eq : B₁ = B₀ := htie1 (not_lt_of_ge (hminB₀ hB₁_mem)); subst hB_eq
  have hθ_eq : θ₂₁ = θ₂₀ := htie2 (not_lt_of_ge (hminθ₀ hθ₂₁_mem)); subst hθ_eq
  exact ⟨rfl, rfl, hminB₀, hminθ₀⟩

end CoordinateDescent

/-- Canonical `[2, 1, 1]` template network used in concrete depth-2 `Real.tanh` witnesses. -/
def depth2WitnessANN : NeuralNetwork.ANN :=
  ⟨2, 1, .cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 2 1)
    (.single (⟨0, 0⟩ : NeuralNetwork.AffineLayer 1 1))⟩
lemma depth2WitnessANN_inDim : depth2WitnessANN.inDim = 2 * 1 := by rw [depth2WitnessANN]
lemma depth2WitnessANN_outDim : depth2WitnessANN.outDim = 1 := by rw [depth2WitnessANN]
lemma depth2WitnessANN_paramCount : depth2WitnessANN.chain.paramCount = 5 := by
  rw [depth2WitnessANN]; rfl

/-- Closed-form evaluation of `twoStageParamModel` on `depth2WitnessANN` for `θ : Fin 5 → ℝ`. -/
lemma twoStage_depth2_eval (B : Matrix (Fin 1) (Fin 2) ℝ) (θ : Fin 5 → ℝ) (x t : ℝ) :
    twoStageParamModel depth2WitnessANN depth2WitnessANN_inDim depth2WitnessANN_outDim
        Real.tanh B (θ ∘ Fin.cast depth2WitnessANN_paramCount) (x, t) =
      θ 3 * Real.tanh (θ 0 * Real.cos (B 0 0 * x + B 0 1 * t) +
        θ 1 * Real.sin (B 0 0 * x + B 0 1 * t) + θ 2) + θ 4 := by
  rw [twoStageParamModel_apply, NeuralNetwork.fourierANNRealizeScalar_apply,
    NeuralNetwork.ANN.realizeAt_apply, NeuralNetwork.ANN.realize_mk]
  let θ₁ : Fin (1 * (2 + 1)) → ℝ := fun p ↦ θ (Fin.castAdd 2 p)
  let θ₂ : Fin (1 * (1 + 1)) → ℝ := fun q ↦ θ (Fin.natAdd 3 q)
  have heval : ((annChainOfParams depth2WitnessANN.chain
        (θ ∘ Fin.cast depth2WitnessANN_paramCount)).realize Real.tanh
        (NeuralNetwork.castVec depth2WitnessANN_inDim
          (NeuralNetwork.fourierFeatureMap B (advectionInput x t))))
        ((0 : Fin 1).cast depth2WitnessANN_outDim.symm) =
      ((NeuralNetwork.ANNChain.cons (affineLayerOfParams θ₁)
          (.single (affineLayerOfParams θ₂))).realize Real.tanh
        (NeuralNetwork.fourierFeatureMap B (advectionInput x t))) 0 := rfl
  rw [heval, NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
    NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply,
    affineLayerOfParams_weight, affineLayerOfParams_bias,
    NeuralNetwork.fourierFeatureMap_def, advectionInput_zero, advectionInput_one]
  dsimp [θ₁, θ₂, finProdFinEquiv]

private lemma advectionOp_const2_traveling {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (p : ℝ × ℝ) :
    advectionOp (fun _ _ _ ↦ 2) (fun _ _ ↦ 0) (fun q ↦ φ (q.1 - 2 * q.2)) p = 0 := by
  have ht : HasDerivAt (fun s ↦ φ (p.1 - 2 * s)) (deriv φ (p.1 - 2 * p.2) * (-2)) p.2 :=
    (hφ _).hasDerivAt.comp p.2 (by simpa using ((hasDerivAt_id p.2).const_mul 2).const_sub p.1)
  have hx : HasDerivAt (fun y ↦ φ (y - 2 * p.2)) (deriv φ (p.1 - 2 * p.2) * 1) p.1 :=
    (hφ _).hasDerivAt.comp p.1 ((hasDerivAt_id _).sub_const _)
  rw [advectionOp_apply, timePartial_apply, spacePartial_apply, ht.deriv, hx.deriv]; ring

/-- Sharpness witness for coordinate optimization (lines 211--212, Section 4.2 lines 324--335):
on a genuine depth-2 `Real.tanh` template (`HasPosDims`) solving `u_t + 2 u_x = 0` with
`u₀ = fivePlateauIC`, there exists `(B*, θ₂*)` that is a global minimum along each coordinate
slice with loss `3 / 8`, yet there exists `(B', θ₂')` achieving loss `0 < 3 / 8`. -/
theorem twoStageIBVPLoss_coordMin_not_globalMin_witness :
    ∃ (Φ₀ : NeuralNetwork.ANN) (hin : Φ₀.inDim = 2 * 1) (hout : Φ₀.outDim = 1)
      (pts_pde : Fin 1 → ℝ × ℝ) (pts_ic : Fin 2 → ℝ) (pts_bc : Fin 1 → ℝ × ℝ)
      (B_star B_opt : Matrix (Fin 1) (Fin 2) ℝ) (θ_star θ_opt : Fin Φ₀.chain.paramCount → ℝ),
      Φ₀.length = 2 ∧ Φ₀.HasPosDims ∧
      IsMinOn (fun B ↦ twoStageIBVPLoss Φ₀ hin hout Real.tanh 1 1 1
        (advectionOp (fun _ _ _ ↦ 2) (fun _ _ ↦ 0)) (fun u p ↦ u p)
        fivePlateauIC (fun _ _ ↦ 0) pts_pde pts_ic pts_bc B θ_star) Set.univ B_star ∧
      IsMinOn (fun θ₂ ↦ twoStageIBVPLoss Φ₀ hin hout Real.tanh 1 1 1
        (advectionOp (fun _ _ _ ↦ 2) (fun _ _ ↦ 0)) (fun u p ↦ u p)
        fivePlateauIC (fun _ _ ↦ 0) pts_pde pts_ic pts_bc B_star θ₂) Set.univ θ_star ∧
      twoStageIBVPLoss Φ₀ hin hout Real.tanh 1 1 1 (advectionOp (fun _ _ _ ↦ 2) (fun _ _ ↦ 0))
        (fun u p ↦ u p) fivePlateauIC (fun _ _ ↦ 0) pts_pde pts_ic pts_bc B_opt θ_opt <
      twoStageIBVPLoss Φ₀ hin hout Real.tanh 1 1 1 (advectionOp (fun _ _ _ ↦ 2) (fun _ _ ↦ 0))
        (fun u p ↦ u p) fivePlateauIC (fun _ _ ↦ 0) pts_pde pts_ic pts_bc B_star θ_star := by
  let N_op := advectionOp (fun _ _ _ ↦ 2) (fun _ _ ↦ 0)
  let B_op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun u p ↦ u p
  let pt0 : Fin 1 → ℝ × ℝ := fun _ ↦ (0, 0)
  let pts_ic : Fin 2 → ℝ := ![0, 0.9]
  let L := twoStageIBVPLoss depth2WitnessANN depth2WitnessANN_inDim depth2WitnessANN_outDim
    Real.tanh 1 1 1 N_op B_op fivePlateauIC (fun _ _ ↦ 0) pt0 pts_ic pt0
  let θ_star : Fin depth2WitnessANN.chain.paramCount → ℝ :=
    (![0, 0, 0, 0, 1 / 4] : Fin 5 → ℝ) ∘ Fin.cast depth2WitnessANN_paramCount
  let B_star : Matrix (Fin 1) (Fin 2) ℝ := 0
  let B_opt : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦
    if j = 0 then Real.pi / 0.9 else -2 * Real.pi / 0.9
  let θ_opt : Fin depth2WitnessANN.chain.paramCount → ℝ :=
    (![1, 0, 0, -1 / (2 * Real.tanh 1), 1 / 2] : Fin 5 → ℝ) ∘
      Fin.cast depth2WitnessANN_paramCount
  have hic0 : fivePlateauIC (pts_ic 0) = 0 := by
    simpa [pts_ic] using fivePlateauIC_zero_of_le_zero le_rfl
  have hic1 : fivePlateauIC (pts_ic 1) = 1 :=
    (fivePlateauIC_plateau3 (by norm_num [pts_ic])).trans (by norm_num)
  have hconst_loss : ∀ c : ℝ, ibvpTotalLoss 1 1 1 N_op B_op fivePlateauIC (fun _ _ ↦ 0)
      pt0 pts_ic pt0 (fun _ ↦ c) = 2 * c ^ 2 - c + 1 / 2 := fun c ↦ by
    rw [ibvpTotalLoss_def, ibvpPDELoss_eq_sum, ibvpICLoss_eq_sum, ibvpBCLoss_eq_sum,
      Fin.sum_univ_two, hic0, hic1]
    simp [N_op, B_op, advectionOp_apply, pt0, sq_abs]; ring
  have hconst_B : ∀ B : Matrix (Fin 1) (Fin 2) ℝ,
      twoStageParamModel depth2WitnessANN depth2WitnessANN_inDim depth2WitnessANN_outDim
        Real.tanh B θ_star = fun _ ↦ 1 / 4 := fun B ↦ funext fun ⟨x, t⟩ ↦ by
    rw [show θ_star = (![0, 0, 0, 0, 1 / 4] : Fin 5 → ℝ) ∘ Fin.cast depth2WitnessANN_paramCount
      from rfl, twoStage_depth2_eval]; simp
  have hstar_val : L B_star θ_star = 3 / 8 := by
    dsimp only [L]; rw [twoStageIBVPLoss_def, hconst_B B_star, hconst_loss]; norm_num
  have hminB : IsMinOn (fun B ↦ L B θ_star) Set.univ B_star := fun B _ ↦ by
    change L B_star θ_star ≤ L B θ_star
    rw [hstar_val]; dsimp only [L]; rw [twoStageIBVPLoss_def, hconst_B B, hconst_loss]; norm_num
  have hminθ : IsMinOn (fun θ₂ ↦ L B_star θ₂) Set.univ θ_star := fun θ₂ _ ↦ by
    change L B_star θ_star ≤ L B_star θ₂
    let θ' : Fin 5 → ℝ := θ₂ ∘ Fin.cast depth2WitnessANN_paramCount.symm
    let c : ℝ := θ' 3 * Real.tanh (θ' 0 + θ' 2) + θ' 4
    have hc : twoStageParamModel depth2WitnessANN depth2WitnessANN_inDim depth2WitnessANN_outDim
        Real.tanh B_star θ₂ = fun _ ↦ c := funext fun ⟨x, t⟩ ↦ by
      rw [show θ₂ = θ' ∘ Fin.cast depth2WitnessANN_paramCount from
        funext fun _ ↦ congrArg θ₂ (Fin.ext rfl), twoStage_depth2_eval]; simp [B_star, c]
    rw [hstar_val]; dsimp only [L]; rw [twoStageIBVPLoss_def, hc, hconst_loss]
    linarith [sq_nonneg (c - 1 / 4),
      show 2 * c ^ 2 - c + 1 / 2 - 3 / 8 = 2 * (c - 1 / 4) ^ 2 by ring]
  have htanh1_ne : Real.tanh 1 ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    exact div_ne_zero (by linarith [Real.exp_lt_exp.mpr (show (-1 : ℝ) < 1 by norm_num)])
      (Real.cosh_pos 1).ne'
  let φ : ℝ → ℝ := fun z ↦
    (-1 / (2 * Real.tanh 1)) * Real.tanh (Real.cos (Real.pi / 0.9 * z)) + 1 / 2
  have hu_opt_eq : twoStageParamModel depth2WitnessANN depth2WitnessANN_inDim
      depth2WitnessANN_outDim Real.tanh B_opt θ_opt = fun p : ℝ × ℝ ↦ φ (p.1 - 2 * p.2) := by
    ext ⟨x, t⟩
    rw [show θ_opt = (![1, 0, 0, -1 / (2 * Real.tanh 1), 1 / 2] : Fin 5 → ℝ) ∘
      Fin.cast depth2WitnessANN_paramCount from rfl, twoStage_depth2_eval]
    simp [φ, B_opt,
      show Real.pi / 0.9 * x + -(2 * Real.pi) / 0.9 * t = Real.pi / 0.9 * (x - 2 * t) by ring]
  have hv0 : φ 0 = 0 := by simp only [φ, mul_zero, Real.cos_zero]; field_simp [htanh1_ne]; ring
  have hv1 : φ 0.9 = 1 := by
    dsimp only [φ]; rw [show Real.pi / 0.9 * 0.9 = Real.pi by norm_num, Real.cos_pi, Real.tanh_neg]
    field_simp [htanh1_ne]; ring
  have hopt_val : L B_opt θ_opt = 0 := by
    have hφ : Differentiable ℝ φ := fun z ↦
      ((hasDerivAt_tanh _).comp z ((Real.hasDerivAt_cos _).comp z
        ((hasDerivAt_id z).const_mul (Real.pi / 0.9)))).differentiableAt.const_mul _ |>.add_const _
    dsimp only [L]
    rw [twoStageIBVPLoss_apply, ibvpPDELoss_eq_sum, ibvpICLoss_eq_sum, ibvpBCLoss_eq_sum,
      hu_opt_eq, Fin.sum_univ_two, hic0, hic1]
    simp [N_op, B_op, advectionOp_const2_traveling hφ, pts_ic, pt0, hv0, hv1]
  refine ⟨depth2WitnessANN, depth2WitnessANN_inDim, depth2WitnessANN_outDim,
    pt0, pts_ic, pt0, B_star, B_opt, θ_star, θ_opt, rfl,
    by simp [depth2WitnessANN], hminB, hminθ, ?_⟩
  change L B_opt θ_opt < L B_star θ_star; rw [hopt_val, hstar_val]; norm_num

end Papers.arxiv_2601_20978
