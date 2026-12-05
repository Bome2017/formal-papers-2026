module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Dent, Jared Tanner, "How Controlling
   the Variance can Improve Training Stability of Sparsely Activated DNNs and CNNs",
   arXiv:2602.05779 (v2), https://arxiv.org/abs/2602.05779. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2602_05779.EdgeOfChaos
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Multi-Layer Input-Output Jacobian Chain Rule and $J J^T$ Spectral Analysis

This module formalizes Appendix A (*Further on $\chi_1$*, `app_further_on_chi`) of Emily Dent and
Jared Tanner, *"How Controlling the Variance can Improve Training Stability of Sparsely Activated
DNNs and CNNs"* (`arXiv:2602.05779v2`) under standard Lean axioms:

1. **Multi-layer feedforward network and chain-rule Jacobian**:
   - Depth-$L$ constant-width feedforward map `networkOutput` and layerwise pre-activation record
     `networkPreActivation`, built recursively from canonical `NeuralNetwork.AffineLayer.eval` and
     `NeuralNetwork.multidimAct`.
   - Variable-width `NeuralNetwork.ANNChain` chain-rule Jacobian `annJacobian`, differentiability
     predicate `annDifferentiableAt`, Fréchet-derivative theorems
     `hasFDerivAt_multidimAct_annChain_realize` and `fderiv_multidimAct_annChain_realize`, and
     exact constant-width bridge `constWidthANNChain`
     (`networkOutput_eq_multidimAct_constWidthANNChain`, `annJacobian_constWidthANNChain`,
     `hasFDerivAt_constWidthANNChain`).
   - Diagonal post-activation derivative matrix `layerDiagJacobian`, single-layer Jacobian
     `layerJacobian`, and depth-$L$ matrix product `inputOutputJacobian`
     ($J = \prod_{\ell=1}^L D^{(\ell)} W^{(\ell)}$).
   - Multivariate Fréchet-derivative identity `hasFDerivAt_networkOutput` and `fderiv_networkOutput`
     proving $\partial x^{(L)} / \partial x^{(0)} = \prod_{\ell=1}^L D^{(\ell)} W^{(\ell)}$
     whenever $\phi$ is differentiable at every pre-activation coordinate.
2. **Expected normalized squared Jacobian trace $m_1 = (\sigma_w^2 \mu_1)^L = \chi_1^L$**:
   - Under canonical product Gaussian laws `Measure.pi` with independent weights
     $W_{ij}^{(\ell)} \sim \mathcal{N}(0, \sigma_w^2 / n)$ and normalized pre-activations
     $h_i^{(\ell)} = \sqrt{q^*} z_i^{(\ell)}$, $z_i^{(\ell)} \sim \mathcal{N}(0, 1)$,
     `integral_normalizedTrace_inputOutputJacobian` proves
     $\mathbb{E}[\frac{1}{n}\mathrm{tr}(J_L J_L^T)] = (\sigma_w^2 \mu_1)^L = \chi_1(q^*)^L$
     (`integral_normalizedTrace_inputOutputJacobian_eq_chiOne_pow`), which equals $1$ at
     Edge-of-Chaos initialization (`integral_normalizedTrace_inputOutputJacobian_eoc`).
3. **Diagonal Jacobian moment bounds and dead-zone spectral-variance growth**:
   - Cauchy–Schwarz inequality `sq_diagJacobianMoment_one_le_two` ($\mu_1^2 \le \mu_2$) and
     quantitative dead-zone lower bound `one_lt_diagJacobianMoment_ratio_of_deadZone`
     ($\mu_2 / \mu_1^2 \ge (1 - \mathrm{erf}(\tau / \sqrt{2q^*}))^{-1} > 1$) for any activation
     vanishing on $[-\tau, \tau]$ with $\tau > 0$.
   - Edge-of-Chaos asymptotic spectral-variance reduction `eoc_spectralVariance_algebraic_eq` and
     strict positivity / linear depth growth `deadZone_spectralVariance_pos_and_strictMono` (with
     specializations at $s_1 = -1$ for Gaussian weights and $s_1 = 0$ for orthonormal weights),
     showing that no $L$-independent spectral variance is possible in the presence of a positive
     dead zone.

## Main declarations

* `Papers.arxiv_2602_05779.layerDiagJacobian`, `Papers.arxiv_2602_05779.layerJacobian`,
  `Papers.arxiv_2602_05779.inputOutputJacobian`
* `Papers.arxiv_2602_05779.networkOutput`, `Papers.arxiv_2602_05779.networkPreActivation`,
  `Papers.arxiv_2602_05779.hasFDerivAt_networkOutput`,
  `Papers.arxiv_2602_05779.fderiv_networkOutput`,
  `Papers.arxiv_2602_05779.annJacobian`, `Papers.arxiv_2602_05779.annDifferentiableAt`,
  `Papers.arxiv_2602_05779.hasFDerivAt_multidimAct_annChain_realize`,
  `Papers.arxiv_2602_05779.fderiv_multidimAct_annChain_realize`,
  `Papers.arxiv_2602_05779.constWidthANNChain`,
  `Papers.arxiv_2602_05779.networkOutput_eq_multidimAct_constWidthANNChain`,
  `Papers.arxiv_2602_05779.annJacobian_constWidthANNChain`,
  `Papers.arxiv_2602_05779.hasFDerivAt_constWidthANNChain`
* `Papers.arxiv_2602_05779.integral_normalizedTrace_inputOutputJacobian`,
  `Papers.arxiv_2602_05779.integral_normalizedTrace_inputOutputJacobian_eq_chiOne_pow`,
  `Papers.arxiv_2602_05779.integral_normalizedTrace_inputOutputJacobian_eoc`
* `Papers.arxiv_2602_05779.sq_diagJacobianMoment_one_le_two`,
  `Papers.arxiv_2602_05779.one_lt_diagJacobianMoment_ratio_of_deadZone`,
  `Papers.arxiv_2602_05779.eoc_spectralVariance_algebraic_eq`,
  `Papers.arxiv_2602_05779.deadZone_spectralVariance_pos_and_strictMono`,
  `Papers.arxiv_2602_05779.deadZone_spectralVariance_gaussian_pos_and_strictMono`,
  `Papers.arxiv_2602_05779.deadZone_spectralVariance_orthonormal_pos_and_strictMono`

## Source correspondence

* Section 2 (`hidden_layer`) & Appendix A (`app_further_on_chi`,
  `eq:moments_of_diag_jacobian_general`): `networkOutput`, `networkPreActivation`,
  `layerDiagJacobian`, `layerJacobian`, `inputOutputJacobian`, `hasFDerivAt_networkOutput`,
  `annJacobian`, `hasFDerivAt_multidimAct_annChain_realize`, `constWidthANNChain`,
  `networkOutput_eq_multidimAct_constWidthANNChain`,
  `integral_normalizedTrace_inputOutputJacobian`, `sq_diagJacobianMoment_one_le_two`,
  `one_lt_diagJacobianMoment_ratio_of_deadZone`, `eoc_spectralVariance_algebraic_eq`,
  `deadZone_spectralVariance_pos_and_strictMono`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology NNReal Matrix

namespace Papers.arxiv_2602_05779

/-! ### Multi-layer feedforward network and chain-rule input-output Jacobian -/

/-- Diagonal post-activation derivative matrix $D^{(\ell)} = \mathrm{diag}(\phi'(h^{(\ell)}))$ of
a width-`n` layer. -/
def layerDiagJacobian (φ : ℝ → ℝ) {n : ℕ} (h : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ deriv φ (h i))

/-- Defining formula for `layerDiagJacobian`. -/
theorem layerDiagJacobian_def (φ : ℝ → ℝ) {n : ℕ} (h : Fin n → ℝ) :
    layerDiagJacobian φ h = Matrix.diagonal (fun i ↦ deriv φ (h i)) := by
  rfl

/-- Single-layer input-output Jacobian factor $D^{(\ell)} W^{(\ell)}$. -/
def layerJacobian (φ : ℝ → ℝ) {nIn nOut : ℕ} (h : Fin nOut → ℝ)
    (W : Matrix (Fin nOut) (Fin nIn) ℝ) : Matrix (Fin nOut) (Fin nIn) ℝ :=
  layerDiagJacobian φ h * W

/-- Defining formula for `layerJacobian`. -/
theorem layerJacobian_def (φ : ℝ → ℝ) {nIn nOut : ℕ} (h : Fin nOut → ℝ)
    (W : Matrix (Fin nOut) (Fin nIn) ℝ) :
    layerJacobian φ h W = layerDiagJacobian φ h * W := by
  rfl

/-- Depth-$L$ constant-width input-output Jacobian matrix
$J = D^{(L)} W^{(L)} \cdots D^{(1)} W^{(1)}$, defined recursively across layers. -/
def inputOutputJacobian (φ : ℝ → ℝ) {n : ℕ} :
    (L : ℕ) → (Fin L → Fin n → ℝ) → (Fin L → Matrix (Fin n) (Fin n) ℝ) →
      Matrix (Fin n) (Fin n) ℝ
  | 0, _, _ => 1
  | L + 1, h, W =>
      layerJacobian φ (h (Fin.last L)) (W (Fin.last L)) *
        inputOutputJacobian φ L (fun i ↦ h i.castSucc) (fun i ↦ W i.castSucc)

/-- Base case $L = 0$ for `inputOutputJacobian`. -/
@[simp]
theorem inputOutputJacobian_zero (φ : ℝ → ℝ) {n : ℕ} (h : Fin 0 → Fin n → ℝ)
    (W : Fin 0 → Matrix (Fin n) (Fin n) ℝ) :
    inputOutputJacobian φ 0 h W = 1 := by
  rfl

/-- Recursive step for `inputOutputJacobian`. -/
@[simp]
theorem inputOutputJacobian_succ (φ : ℝ → ℝ) {n : ℕ} (L : ℕ)
    (h : Fin (L + 1) → Fin n → ℝ) (W : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) :
    inputOutputJacobian φ (L + 1) h W =
      layerJacobian φ (h (Fin.last L)) (W (Fin.last L)) *
        inputOutputJacobian φ L (fun i ↦ h i.castSucc) (fun i ↦ W i.castSucc) := by
  rfl

/-- Depth-$L$ constant-width feedforward network map $x^{(0)} \mapsto x^{(L)}$ built recursively
from canonical `NeuralNetwork.AffineLayer.eval` and `NeuralNetwork.multidimAct`. -/
def networkOutput (φ : ℝ → ℝ) {n : ℕ} :
    (L : ℕ) → (Fin L → Matrix (Fin n) (Fin n) ℝ) → (Fin L → Fin n → ℝ) →
      (Fin n → ℝ) → (Fin n → ℝ)
  | 0, _, _, x0 => x0
  | L + 1, W, b, x0 =>
      NeuralNetwork.multidimAct φ
        ((NeuralNetwork.AffineLayer.mk (W (Fin.last L)) (b (Fin.last L))).eval
          (networkOutput φ L (fun ℓ ↦ W ℓ.castSucc) (fun ℓ ↦ b ℓ.castSucc) x0))

/-- Base case $L = 0$ for `networkOutput`. -/
@[simp]
theorem networkOutput_zero (φ : ℝ → ℝ) {n : ℕ}
    (W : Fin 0 → Matrix (Fin n) (Fin n) ℝ) (b : Fin 0 → Fin n → ℝ) (x0 : Fin n → ℝ) :
    networkOutput φ 0 W b x0 = x0 := by
  rfl

/-- Recursive step for `networkOutput`. -/
@[simp]
theorem networkOutput_succ (φ : ℝ → ℝ) {n : ℕ} (L : ℕ)
    (W : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (L + 1) → Fin n → ℝ) (x0 : Fin n → ℝ) :
    networkOutput φ (L + 1) W b x0 =
      NeuralNetwork.multidimAct φ
        ((NeuralNetwork.AffineLayer.mk (W (Fin.last L)) (b (Fin.last L))).eval
          (networkOutput φ L (fun ℓ ↦ W ℓ.castSucc) (fun ℓ ↦ b ℓ.castSucc) x0)) := by
  rfl

/-- Layerwise pre-activation vectors $(h^{(1)}, \dots, h^{(L)})$ generated by input $x^{(0)}$
through a depth-$L$ constant-width feedforward network. -/
def networkPreActivation (φ : ℝ → ℝ) {n : ℕ} :
    (L : ℕ) → (Fin L → Matrix (Fin n) (Fin n) ℝ) → (Fin L → Fin n → ℝ) →
      (Fin n → ℝ) → (Fin L → Fin n → ℝ)
  | 0, _, _, _ => Fin.elim0
  | L + 1, W, b, x0 =>
      Fin.snoc
        (networkPreActivation φ L (fun ℓ ↦ W ℓ.castSucc) (fun ℓ ↦ b ℓ.castSucc) x0)
        ((NeuralNetwork.AffineLayer.mk (W (Fin.last L)) (b (Fin.last L))).eval
          (networkOutput φ L (fun ℓ ↦ W ℓ.castSucc) (fun ℓ ↦ b ℓ.castSucc) x0))

/-- Base case $L = 0$ for `networkPreActivation`. -/
@[simp]
theorem networkPreActivation_zero (φ : ℝ → ℝ) {n : ℕ}
    (W : Fin 0 → Matrix (Fin n) (Fin n) ℝ) (b : Fin 0 → Fin n → ℝ) (x0 : Fin n → ℝ) :
    networkPreActivation φ 0 W b x0 = Fin.elim0 := by
  rfl

/-- Recursive step for `networkPreActivation`. -/
theorem networkPreActivation_succ (φ : ℝ → ℝ) {n : ℕ} (L : ℕ)
    (W : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (L + 1) → Fin n → ℝ) (x0 : Fin n → ℝ) :
    networkPreActivation φ (L + 1) W b x0 =
      Fin.snoc
        (networkPreActivation φ L (fun ℓ ↦ W ℓ.castSucc) (fun ℓ ↦ b ℓ.castSucc) x0)
        ((NeuralNetwork.AffineLayer.mk (W (Fin.last L)) (b (Fin.last L))).eval
          (networkOutput φ L (fun ℓ ↦ W ℓ.castSucc) (fun ℓ ↦ b ℓ.castSucc) x0)) := by
  rfl

/-- Top-layer pre-activation entry of `networkPreActivation`. -/
@[simp]
theorem networkPreActivation_last (φ : ℝ → ℝ) {n : ℕ} (L : ℕ)
    (W : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (L + 1) → Fin n → ℝ) (x0 : Fin n → ℝ) :
    networkPreActivation φ (L + 1) W b x0 (Fin.last L) =
      (NeuralNetwork.AffineLayer.mk (W (Fin.last L)) (b (Fin.last L))).eval
        (networkOutput φ L (fun ℓ ↦ W ℓ.castSucc) (fun ℓ ↦ b ℓ.castSucc) x0) := by
  rw [networkPreActivation_succ, Fin.snoc_last]

/-- Prefix-layer pre-activation entries of `networkPreActivation`. -/
@[simp]
theorem networkPreActivation_castSucc (φ : ℝ → ℝ) {n : ℕ} (L : ℕ)
    (W : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (L + 1) → Fin n → ℝ)
    (x0 : Fin n → ℝ) (ℓ : Fin L) :
    networkPreActivation φ (L + 1) W b x0 ℓ.castSucc =
      networkPreActivation φ L (fun k ↦ W k.castSucc) (fun k ↦ b k.castSucc) x0 ℓ := by
  rw [networkPreActivation_succ, Fin.snoc_castSucc]

private lemma hasFDerivAt_singleLayer {φ : ℝ → ℝ} {nIn nOut : ℕ}
    (W : Matrix (Fin nOut) (Fin nIn) ℝ) (b : Fin nOut → ℝ) (x : Fin nIn → ℝ)
    (hdiff : ∀ i : Fin nOut,
      DifferentiableAt ℝ φ ((NeuralNetwork.AffineLayer.mk W b).eval x i)) :
    HasFDerivAt
      (fun y ↦ NeuralNetwork.multidimAct φ ((NeuralNetwork.AffineLayer.mk W b).eval y))
      (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin
          (layerJacobian φ ((NeuralNetwork.AffineLayer.mk W b).eval x) W))) x := by
  set L : NeuralNetwork.AffineLayer nIn nOut := NeuralNetwork.AffineLayer.mk W b
  set h := L.eval x
  have hpre : HasFDerivAt L.eval
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin W)) x := by
    rw [show L.eval = fun y ↦ W.mulVec y + b from
      funext fun y ↦ NeuralNetwork.AffineLayer.eval_def L y]
    have hlin : HasFDerivAt (fun y ↦ W.mulVec y)
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin W)) x := by
      simpa [Matrix.coe_mulVecLin] using
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin W)).hasFDerivAt
    exact hlin.add_const b
  have hpost : HasFDerivAt (NeuralNetwork.multidimAct φ)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (layerDiagJacobian φ h))) h := by
    refine hasFDerivAt_pi'' fun i ↦ ?_
    rw [show (fun x : Fin nOut → ℝ ↦ NeuralNetwork.multidimAct φ x i) =
        φ ∘ fun y : Fin nOut → ℝ ↦ y i from
      funext fun y ↦ NeuralNetwork.multidimAct_apply φ y i]
    have hproj : HasFDerivAt (fun y : Fin nOut → ℝ ↦ y i) (ContinuousLinearMap.proj i) h :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin nOut ↦ ℝ) i).hasFDerivAt
    refine ((hdiff i).hasDerivAt.comp_hasFDerivAt h hproj).congr_fderiv ?_
    ext v; simp [layerDiagJacobian_def, Matrix.mulVec_diagonal, mul_comm]
  refine (hpost.comp x hpre).congr_fderiv ?_
  ext v; simp [layerJacobian_def, Matrix.mulVecLin_mul]

/-- If $\phi$ is differentiable at every hidden pre-activation coordinate generated by input
$x^{(0)}$, then the depth-$L$ feedforward network `networkOutput φ L W b` is Fréchet-differentiable
at $x^{(0)}$ with Jacobian matrix `inputOutputJacobian φ L (networkPreActivation φ L W b x0) W`. -/
theorem hasFDerivAt_networkOutput {φ : ℝ → ℝ} {n : ℕ} (L : ℕ)
    (W : Fin L → Matrix (Fin n) (Fin n) ℝ) (b : Fin L → Fin n → ℝ) (x0 : Fin n → ℝ)
    (hdiff : ∀ ℓ : Fin L, ∀ i : Fin n,
      DifferentiableAt ℝ φ (networkPreActivation φ L W b x0 ℓ i)) :
    HasFDerivAt (networkOutput φ L W b)
      (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (inputOutputJacobian φ L (networkPreActivation φ L W b x0) W)))
      x0 := by
  induction L with
  | zero =>
    refine (hasFDerivAt_id x0).congr_fderiv ?_
    ext v; simp [Matrix.mulVecLin_one]
  | succ k ih =>
    set W' : Fin k → Matrix (Fin n) (Fin n) ℝ := fun ℓ ↦ W ℓ.castSucc
    set b' : Fin k → Fin n → ℝ := fun ℓ ↦ b ℓ.castSucc
    have hprev := ih W' b' fun ℓ i ↦ by simpa [W', b'] using hdiff ℓ.castSucc i
    have htop := hasFDerivAt_singleLayer (W (Fin.last k)) (b (Fin.last k))
      (networkOutput φ k W' b' x0) fun i ↦ by simpa [W', b'] using hdiff (Fin.last k) i
    have hfun : networkOutput φ (k + 1) W b =
        (fun y ↦ NeuralNetwork.multidimAct φ
          ((NeuralNetwork.AffineLayer.mk (W (Fin.last k)) (b (Fin.last k))).eval y)) ∘
          networkOutput φ k W' b' := by ext x i; rfl
    rw [hfun]
    refine (htop.comp x0 hprev).congr_fderiv ?_
    ext v; simp [inputOutputJacobian_succ, networkPreActivation_last, W', b', Matrix.mulVecLin_mul]

/-- Fréchet derivative evaluation `fderiv ℝ (networkOutput φ L W b) x0` in terms of
`inputOutputJacobian`. -/
theorem fderiv_networkOutput {φ : ℝ → ℝ} {n : ℕ} (L : ℕ)
    (W : Fin L → Matrix (Fin n) (Fin n) ℝ) (b : Fin L → Fin n → ℝ) (x0 : Fin n → ℝ)
    (hdiff : ∀ ℓ : Fin L, ∀ i : Fin n,
      DifferentiableAt ℝ φ (networkPreActivation φ L W b x0 ℓ i)) :
    fderiv ℝ (networkOutput φ L W b) x0 =
      LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (inputOutputJacobian φ L (networkPreActivation φ L W b x0) W)) :=
  (hasFDerivAt_networkOutput L W b x0 hdiff).fderiv

/-- Exact input-output Jacobian matrix of a variable-width `NeuralNetwork.ANNChain m n` with
coordinatewise activation $\phi$ evaluated at input $x$:
$J = \prod_{\ell=1}^L D^{(\ell)} W^{(\ell)}$. -/
def annJacobian (φ : ℝ → ℝ) :
    {m n : ℕ} → NeuralNetwork.ANNChain m n → (Fin m → ℝ) → Matrix (Fin n) (Fin m) ℝ
  | _, _, NeuralNetwork.ANNChain.single L, x => layerJacobian φ (L.eval x) L.weight
  | _, _, NeuralNetwork.ANNChain.cons head tail, x =>
      annJacobian φ tail (NeuralNetwork.multidimAct φ (head.eval x)) *
        layerJacobian φ (head.eval x) head.weight

/-- Pointwise evaluation equation for `annJacobian` on a single layer. -/
@[simp]
theorem annJacobian_single (φ : ℝ → ℝ) {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (x : Fin m → ℝ) :
    annJacobian φ (NeuralNetwork.ANNChain.single L) x = layerJacobian φ (L.eval x) L.weight := by
  rfl

/-- Recursive chain-rule equation for `annJacobian` on a prepended layer. -/
@[simp]
theorem annJacobian_cons (φ : ℝ → ℝ) {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) (x : Fin m → ℝ) :
    annJacobian φ (NeuralNetwork.ANNChain.cons head tail) x =
      annJacobian φ tail (NeuralNetwork.multidimAct φ (head.eval x)) *
        layerJacobian φ (head.eval x) head.weight := by
  rfl

/-- Differentiability predicate for $\phi$ at every pre-activation coordinate along a
variable-width `NeuralNetwork.ANNChain`. -/
def annDifferentiableAt (φ : ℝ → ℝ) :
    {m n : ℕ} → NeuralNetwork.ANNChain m n → (Fin m → ℝ) → Prop
  | _, n, NeuralNetwork.ANNChain.single L, x =>
      ∀ i : Fin n, DifferentiableAt ℝ φ (L.eval x i)
  | _, _, NeuralNetwork.ANNChain.cons head tail, x =>
      (∀ i, DifferentiableAt ℝ φ (head.eval x i)) ∧
        annDifferentiableAt φ tail (NeuralNetwork.multidimAct φ (head.eval x))

/-- Base case for `annDifferentiableAt` on a single layer. -/
@[simp]
theorem annDifferentiableAt_single (φ : ℝ → ℝ) {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (x : Fin m → ℝ) :
    annDifferentiableAt φ (NeuralNetwork.ANNChain.single L) x ↔
      ∀ i : Fin n, DifferentiableAt ℝ φ (L.eval x i) :=
  Iff.rfl

/-- Recursive step for `annDifferentiableAt` on a prepended layer. -/
@[simp]
theorem annDifferentiableAt_cons (φ : ℝ → ℝ) {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) (x : Fin m → ℝ) :
    annDifferentiableAt φ (NeuralNetwork.ANNChain.cons head tail) x ↔
      (∀ i, DifferentiableAt ℝ φ (head.eval x i)) ∧
        annDifferentiableAt φ tail (NeuralNetwork.multidimAct φ (head.eval x)) :=
  Iff.rfl

/-- Fréchet derivative of a variable-width `NeuralNetwork.ANNChain` with post-activation on every
layer including the output layer (`multidimAct φ ∘ c.realize φ`), formalizing
`\eqref{hidden_layer}` and $J = \prod_{\ell=1}^L D^\ell W^\ell$ for arbitrary layer widths. -/
theorem hasFDerivAt_multidimAct_annChain_realize (φ : ℝ → ℝ) :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (x0 : Fin m → ℝ),
      annDifferentiableAt φ c x0 →
      HasFDerivAt (fun x ↦ NeuralNetwork.multidimAct φ (c.realize φ x))
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (annJacobian φ c x0))) x0
  | _, _, NeuralNetwork.ANNChain.single L, x0, hdiff => by
    rw [annDifferentiableAt_single] at hdiff
    simpa only [NeuralNetwork.ANNChain.realize_single, annJacobian_single] using
      hasFDerivAt_singleLayer L.weight L.bias x0 hdiff
  | _, _, NeuralNetwork.ANNChain.cons head tail, x0, hdiff => by
    rw [annDifferentiableAt_cons] at hdiff
    obtain ⟨hhead, htail⟩ := hdiff
    have h1 := hasFDerivAt_singleLayer head.weight head.bias x0 hhead
    have h2 := hasFDerivAt_multidimAct_annChain_realize φ tail
      (NeuralNetwork.multidimAct φ (head.eval x0)) htail
    have hfun : (fun x ↦ NeuralNetwork.multidimAct φ
        ((NeuralNetwork.ANNChain.cons head tail).realize φ x)) =
        (fun y ↦ NeuralNetwork.multidimAct φ (tail.realize φ y)) ∘
          (fun x ↦ NeuralNetwork.multidimAct φ (head.eval x)) := by
      ext x i
      rfl
    rw [hfun]
    refine (h2.comp x0 h1).congr_fderiv ?_
    ext v
    simp [annJacobian_cons, Matrix.mulVecLin_mul]

/-- Fréchet derivative evaluation `fderiv` for `fun x ↦ multidimAct φ (c.realize φ x)`. -/
theorem fderiv_multidimAct_annChain_realize (φ : ℝ → ℝ) {m n : ℕ}
    (c : NeuralNetwork.ANNChain m n) (x0 : Fin m → ℝ) (hdiff : annDifferentiableAt φ c x0) :
    fderiv ℝ (fun x ↦ NeuralNetwork.multidimAct φ (c.realize φ x)) x0 =
      LinearMap.toContinuousLinearMap (Matrix.mulVecLin (annJacobian φ c x0)) :=
  (hasFDerivAt_multidimAct_annChain_realize φ c x0 hdiff).fderiv

/-- Canonical `NeuralNetwork.ANNChain n n` representing a constant-width depth-$(k + 1)$ network
with layer weights `W` and biases `b`. -/
def constWidthANNChain {n : ℕ} :
    (k : ℕ) → (Fin (k + 1) → Matrix (Fin n) (Fin n) ℝ) → (Fin (k + 1) → Fin n → ℝ) →
      NeuralNetwork.ANNChain n n
  | 0, W, b => NeuralNetwork.ANNChain.single (NeuralNetwork.AffineLayer.mk (W 0) (b 0))
  | k + 1, W, b =>
      NeuralNetwork.ANNChain.cons (NeuralNetwork.AffineLayer.mk (W 0) (b 0))
        (constWidthANNChain k (fun ℓ ↦ W ℓ.succ) (fun ℓ ↦ b ℓ.succ))

private lemma networkOutput_eq_succ_tail (φ : ℝ → ℝ) {n : ℕ} :
    ∀ (k : ℕ) (W : Fin (k + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (k + 1) → Fin n → ℝ)
      (x0 : Fin n → ℝ),
      networkOutput φ (k + 1) W b x0 =
        networkOutput φ k (fun ℓ ↦ W ℓ.succ) (fun ℓ ↦ b ℓ.succ)
          (NeuralNetwork.multidimAct φ ((NeuralNetwork.AffineLayer.mk (W 0) (b 0)).eval x0))
  | 0, W, b, x0 => by
    rw [networkOutput_succ, networkOutput_zero, networkOutput_zero]
    rfl
  | k + 1, W, b, x0 => by
    conv_lhs =>
      rw [networkOutput_succ,
        networkOutput_eq_succ_tail φ k (fun ℓ ↦ W ℓ.castSucc) (fun ℓ ↦ b ℓ.castSucc) x0]
    conv_rhs => rw [networkOutput_succ]
    simp only [Fin.succ_last, Fin.castSucc_succ, Fin.castSucc_zero]

/-- Exact identification between `networkOutput φ (k + 1) W b` and the canonical
`NeuralNetwork.ANNChain` realization `multidimAct φ ∘ (constWidthANNChain k W b).realize φ`. -/
theorem networkOutput_eq_multidimAct_constWidthANNChain (φ : ℝ → ℝ) {n : ℕ} :
    ∀ (k : ℕ) (W : Fin (k + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (k + 1) → Fin n → ℝ)
      (x0 : Fin n → ℝ),
      networkOutput φ (k + 1) W b x0 =
        NeuralNetwork.multidimAct φ ((constWidthANNChain k W b).realize φ x0)
  | 0, W, b, x0 => by
    rw [networkOutput_succ, networkOutput_zero]
    rfl
  | k + 1, W, b, x0 => by
    rw [networkOutput_eq_succ_tail, networkOutput_eq_multidimAct_constWidthANNChain φ k]
    rfl

private lemma networkPreActivation_zero_eq (φ : ℝ → ℝ) {n : ℕ} :
    ∀ (k : ℕ) (W : Fin (k + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (k + 1) → Fin n → ℝ)
      (x0 : Fin n → ℝ),
      networkPreActivation φ (k + 1) W b x0 0 =
        (NeuralNetwork.AffineLayer.mk (W 0) (b 0)).eval x0
  | 0, W, b, x0 => by
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, networkPreActivation_last, networkOutput_zero]
  | k + 1, W, b, x0 => by
    rw [show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl,
      networkPreActivation_castSucc, networkPreActivation_zero_eq φ k]

private lemma networkPreActivation_succ_eq (φ : ℝ → ℝ) {n : ℕ} :
    ∀ (k : ℕ) (W : Fin (k + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (k + 1) → Fin n → ℝ)
      (x0 : Fin n → ℝ) (ℓ : Fin k),
      networkPreActivation φ (k + 1) W b x0 ℓ.succ =
        networkPreActivation φ k (fun j ↦ W j.succ) (fun j ↦ b j.succ)
          (NeuralNetwork.multidimAct φ ((NeuralNetwork.AffineLayer.mk (W 0) (b 0)).eval x0)) ℓ
  | 0, _, _, _, ℓ => ℓ.elim0
  | k + 1, W, b, x0, ℓ => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) ℓ
    · rw [Fin.succ_last, networkPreActivation_last, networkPreActivation_last,
        networkOutput_eq_succ_tail]
      simp only [Fin.succ_last, Fin.castSucc_succ, Fin.castSucc_zero]
    · rw [← Fin.castSucc_succ, networkPreActivation_castSucc, networkPreActivation_castSucc,
        networkPreActivation_succ_eq φ k]
      rfl

private lemma annDifferentiableAt_constWidthANNChain (φ : ℝ → ℝ) {n : ℕ} :
    ∀ (k : ℕ) (W : Fin (k + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (k + 1) → Fin n → ℝ)
      (x0 : Fin n → ℝ),
      (∀ ℓ : Fin (k + 1), ∀ i : Fin n,
        DifferentiableAt ℝ φ (networkPreActivation φ (k + 1) W b x0 ℓ i)) →
      annDifferentiableAt φ (constWidthANNChain k W b) x0
  | 0, W, b, x0, hdiff => fun i ↦ by
    simpa [networkPreActivation_zero_eq] using hdiff 0 i
  | k + 1, W, b, x0, hdiff => by
    refine ⟨fun i ↦ ?_, annDifferentiableAt_constWidthANNChain φ k _ _ _ fun ℓ i ↦ ?_⟩
    · simpa [networkPreActivation_zero_eq] using hdiff 0 i
    · simpa [networkPreActivation_succ_eq] using hdiff ℓ.succ i

private lemma inputOutputJacobian_eq_mul_tail (φ : ℝ → ℝ) {n : ℕ} :
    ∀ (k : ℕ) (h : Fin (k + 1) → Fin n → ℝ) (W : Fin (k + 1) → Matrix (Fin n) (Fin n) ℝ),
      inputOutputJacobian φ (k + 1) h W =
        inputOutputJacobian φ k (fun ℓ ↦ h ℓ.succ) (fun ℓ ↦ W ℓ.succ) *
          layerJacobian φ (h 0) (W 0)
  | 0, h, W => by
    rw [inputOutputJacobian_succ, inputOutputJacobian_zero, inputOutputJacobian_zero,
      one_mul, mul_one]
    rfl
  | k + 1, h, W => by
    conv_lhs =>
      rw [inputOutputJacobian_succ,
        inputOutputJacobian_eq_mul_tail φ k (fun ℓ ↦ h ℓ.castSucc) (fun ℓ ↦ W ℓ.castSucc)]
    conv_rhs => rw [inputOutputJacobian_succ]
    rw [Matrix.mul_assoc]
    simp only [Fin.succ_last, Fin.castSucc_succ, Fin.castSucc_zero]

/-- Exact identification between the variable-width `annJacobian` of `constWidthANNChain k W b`
and the constant-width `inputOutputJacobian` at the layerwise pre-activations. -/
theorem annJacobian_constWidthANNChain (φ : ℝ → ℝ) {n : ℕ} :
    ∀ (k : ℕ) (W : Fin (k + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (k + 1) → Fin n → ℝ)
      (x0 : Fin n → ℝ),
      annJacobian φ (constWidthANNChain k W b) x0 =
        inputOutputJacobian φ (k + 1) (networkPreActivation φ (k + 1) W b x0) W
  | 0, W, b, x0 => by
    rw [constWidthANNChain, annJacobian_single, inputOutputJacobian_eq_mul_tail,
      inputOutputJacobian_zero, one_mul, networkPreActivation_zero_eq]
  | k + 1, W, b, x0 => by
    rw [constWidthANNChain, annJacobian_cons,
      annJacobian_constWidthANNChain φ k (fun ℓ ↦ W ℓ.succ) (fun ℓ ↦ b ℓ.succ)]
    conv_rhs => rw [inputOutputJacobian_eq_mul_tail, networkPreActivation_zero_eq]
    have hpre :
        networkPreActivation φ (k + 1) (fun j ↦ W j.succ) (fun j ↦ b j.succ)
          (NeuralNetwork.multidimAct φ ((NeuralNetwork.AffineLayer.mk (W 0) (b 0)).eval x0)) =
        fun ℓ : Fin (k + 1) ↦ networkPreActivation φ (k + 1 + 1) W b x0 ℓ.succ :=
      funext fun ℓ ↦ (networkPreActivation_succ_eq φ (k + 1) W b x0 ℓ).symm
    rw [hpre]

/-- Constant-width differentiability specialization of `hasFDerivAt_multidimAct_annChain_realize`
identifying the Fréchet derivative of `constWidthANNChain k W b` with `inputOutputJacobian`. -/
theorem hasFDerivAt_constWidthANNChain (φ : ℝ → ℝ) {n : ℕ} (k : ℕ)
    (W : Fin (k + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (k + 1) → Fin n → ℝ)
    (x0 : Fin n → ℝ)
    (hdiff : ∀ ℓ : Fin (k + 1), ∀ i : Fin n,
      DifferentiableAt ℝ φ (networkPreActivation φ (k + 1) W b x0 ℓ i)) :
    HasFDerivAt (fun x ↦ NeuralNetwork.multidimAct φ ((constWidthANNChain k W b).realize φ x))
      (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (inputOutputJacobian φ (k + 1) (networkPreActivation φ (k + 1) W b x0)
          W)))
      x0 := by
  rw [← annJacobian_constWidthANNChain φ k W b x0]
  exact hasFDerivAt_multidimAct_annChain_realize φ (constWidthANNChain k W b) x0
    (annDifferentiableAt_constWidthANNChain φ k W b x0 hdiff)

/-! ### Expected normalized squared Frobenius norm / trace of $J_L J_L^T$ -/

private abbrev WeightEnsemble (L n : ℕ) := Fin L → Fin n × Fin n → ℝ

private abbrev matFamily {L n : ℕ} (W : WeightEnsemble L n) : Fin L → Matrix (Fin n) (Fin n) ℝ :=
  fun ℓ ↦ Matrix.of fun a b ↦ W ℓ (a, b)

private lemma trace_mul_transpose_eq_sum_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (M * Mᵀ) = ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma integral_id_gaussianReal_zero (v : ℝ≥0) : (∫ t : ℝ, t ∂gaussianReal 0 v) = 0 := by
  simp

private lemma integrable_and_integral_coord_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ℝ≥0) (p q : ι) :
    Integrable (fun w : ι → ℝ ↦ w p * w q) (Measure.pi (fun _ : ι ↦ gaussianReal 0 v)) ∧
      (∫ w : ι → ℝ, w p * w q ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 v)) =
        if p = q then (v : ℝ) else 0 := by
  by_cases hpq : p = q
  · subst hpq
    set f : ι → ℝ → ℝ := fun idx t ↦ if idx = p then t ^ 2 else 1
    have hprod_eq : (fun w : ι → ℝ ↦ w p * w p) = fun w ↦ ∏ idx : ι, f idx (w idx) := by
      ext w; simp [f, sq]
    have hf_int : ∀ idx : ι, Integrable (f idx) (gaussianReal 0 v) := fun idx ↦ by
      by_cases h : idx = p
      · simp only [f, h, ↓reduceIte]
        simpa [sq_abs, Real.norm_eq_abs] using
          (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_norm_rpow
            (by norm_num) ENNReal.coe_ne_top
      · simp [f, h]
    simp only [↓reduceIte, hprod_eq]
    refine ⟨MeasureTheory.Integrable.fintype_prod hf_int, ?_⟩
    rw [MeasureTheory.integral_fintype_prod_eq_prod]
    have heval : ∀ idx : ι,
        (∫ t : ℝ, f idx t ∂gaussianReal 0 v) = if idx = p then (v : ℝ) else 1 := fun idx ↦ by
      by_cases h : idx = p
      · simp only [f, h, ↓reduceIte]; simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v
      · simp [f, h]
    simp_rw [heval]; simp
  · set f : ι → ℝ → ℝ := fun idx t ↦ if idx = p then t else if idx = q then t else 1
    have hprod_eq : (fun w : ι → ℝ ↦ w p * w q) = fun w ↦ ∏ idx : ι, f idx (w idx) := by
      ext w
      have hp_mem : p ∈ (Finset.univ : Finset ι) := Finset.mem_univ p
      have hq_mem : q ∈ (Finset.univ.erase p : Finset ι) :=
        Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_univ q⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun idx ↦ f idx (w idx)) hp_mem,
        ← Finset.mul_prod_erase (Finset.univ.erase p) (fun idx ↦ f idx (w idx)) hq_mem]
      have hrest : ∏ idx ∈ (Finset.univ.erase p).erase q, f idx (w idx) = 1 :=
        Finset.prod_eq_one fun idx hidx ↦ by
          simp [f, (Finset.mem_erase.mp (Finset.mem_erase.mp hidx).2).1,
            (Finset.mem_erase.mp hidx).1]
      rw [hrest, mul_one]; simp [f, Ne.symm hpq]
    have hf_int : ∀ idx : ι, Integrable (f idx) (gaussianReal 0 v) := fun idx ↦ by
      by_cases hp : idx = p
      · have hfn : f idx = id := by ext t; simp [f, hp]
        rw [hfn]
        exact (TauCeti.Probability.integrable_abs_gaussianReal 0 v).mono'
          aestronglyMeasurable_id (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs])
      · by_cases hq : idx = q
        · have hfn : f idx = id := by ext t; simp [f, hq]
          rw [hfn]
          exact (TauCeti.Probability.integrable_abs_gaussianReal 0 v).mono'
            aestronglyMeasurable_id (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs])
        · simp [f, hp, hq]
    simp only [hpq, ↓reduceIte, hprod_eq]
    refine ⟨MeasureTheory.Integrable.fintype_prod hf_int, ?_⟩
    rw [MeasureTheory.integral_fintype_prod_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ p)
      (by simp only [f, ↓reduceIte, integral_id_gaussianReal_zero])

private lemma cont_finset_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma int_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_eq {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (int_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma inputOutputJacobian_succ_apply (φ : ℝ → ℝ) {n : ℕ} (L : ℕ)
    (h : Fin (L + 1) → Fin n → ℝ) (W : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) :
    inputOutputJacobian φ (L + 1) h W i k =
      ∑ m : Fin n, deriv φ (h (Fin.last L) i) * W (Fin.last L) i m *
        inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (fun ℓ ↦ W ℓ.castSucc) m k := by
  rw [inputOutputJacobian_succ, layerJacobian_def, layerDiagJacobian_def,
    Matrix.mul_assoc, Matrix.diagonal_mul]
  simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]

private lemma piFinSuccAbove_last_symm {α : Type*} [MeasurableSpace α] (L : ℕ)
    (p : α × (Fin L → α)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) ↦ α) (Fin.last L)).symm p (Fin.last L) =
      p.1 ∧
    (fun ℓ : Fin L ↦
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) ↦ α) (Fin.last L)).symm p ℓ.castSucc) =
      p.2 := by
  constructor
  · simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  · ext ℓ
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      ← Fin.succAbove_last, Fin.insertNth_apply_succAbove]

private lemma entry_sq_piFinSuccAbove (φ : ℝ → ℝ) {n : ℕ} (L : ℕ)
    (h : Fin (L + 1) → Fin n → ℝ) (i k : Fin n)
    (p : (Fin n × Fin n → ℝ) × WeightEnsemble L n) :
    (inputOutputJacobian φ (L + 1) h
      (matFamily ((MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (L + 1) ↦ Fin n × Fin n → ℝ) (Fin.last L)).symm p)) i k) ^ 2 =
    ∑ j1 : Fin n, ∑ j2 : Fin n,
      ((deriv φ (h (Fin.last L) i)) ^ 2 * (p.1 (i, j1) * p.1 (i, j2))) *
        (inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily p.2) j1 k *
         inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily p.2) j2 k) := by
  rcases piFinSuccAbove_last_symm L p with ⟨hlast, hprev⟩
  have hmat : (fun ℓ : Fin L ↦ (matFamily ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (L + 1) ↦ Fin n × Fin n → ℝ) (Fin.last L)).symm p)) ℓ.castSucc) =
      matFamily p.2 := by
    ext ℓ a b; exact congr_fun (congr_fun hprev ℓ) (a, b)
  rw [inputOutputJacobian_succ_apply, hmat]
  simp only [matFamily, Matrix.of_apply, hlast, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma continuous_entry_inputOutputJacobian (φ : ℝ → ℝ) {n : ℕ} :
    ∀ (L : ℕ) (h : Fin L → Fin n → ℝ) (i k : Fin n),
      Continuous (fun W : WeightEnsemble L n ↦ inputOutputJacobian φ L h (matFamily W) i k)
  | 0, _, _, _ => continuous_const
  | L + 1, h, i, k => by
    have hfun : (fun W : WeightEnsemble (L + 1) n ↦
        inputOutputJacobian φ (L + 1) h (matFamily W) i k) =
        fun W ↦ ∑ m : Fin n, deriv φ (h (Fin.last L) i) * W (Fin.last L) (i, m) *
          inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc)
            (matFamily fun ℓ ↦ W ℓ.castSucc) m k := by
      ext W; rw [inputOutputJacobian_succ_apply]; rfl
    rw [hfun]
    refine cont_finset_sum _ fun m _ ↦ ?_
    have hprev := continuous_entry_inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) m k
    have hproj : Continuous (fun W : WeightEnsemble (L + 1) n ↦
        fun ℓ : Fin L ↦ W ℓ.castSucc) := by fun_prop
    have hw : Continuous (fun W : WeightEnsemble (L + 1) n ↦
        deriv φ (h (Fin.last L) i) * W (Fin.last L) (i, m)) := by fun_prop
    exact hw.mul (hprev.comp hproj)

private lemma integrable_entry_sq_inputOutputJacobian (φ : ℝ → ℝ) {n : ℕ} (v : ℝ≥0) :
    ∀ (L : ℕ) (h : Fin L → Fin n → ℝ) (i k : Fin n),
      Integrable (fun W : WeightEnsemble L n ↦ (inputOutputJacobian φ L h (matFamily W) i k) ^ 2)
        (Measure.pi (fun _ : Fin L ↦ Measure.pi (fun _ : Fin n × Fin n ↦ gaussianReal 0 v)))
  | 0, _, _, _ => by simp
  | L + 1, h, i, k => by
    set μ1 := Measure.pi (fun _ : Fin n × Fin n ↦ gaussianReal 0 v)
    set mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (L + 1) ↦ μ1) (Fin.last L)).symm
    have hemb := MeasurableEquiv.measurableEmbedding
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) ↦ Fin n × Fin n → ℝ) (Fin.last L)).symm
    rw [← mp.integrable_comp_emb hemb, show ((fun W : WeightEnsemble (L + 1) n ↦
        (inputOutputJacobian φ (L + 1) h (matFamily W) i k) ^ 2) ∘
        (MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (L + 1) ↦ Fin n × Fin n → ℝ) (Fin.last L)).symm) =
        fun p ↦ ∑ j1 : Fin n, ∑ j2 : Fin n,
          ((deriv φ (h (Fin.last L) i)) ^ 2 * (p.1 (i, j1) * p.1 (i, j2))) *
            (inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily p.2) j1 k *
             inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily p.2) j2 k) from
      funext (entry_sq_piFinSuccAbove φ L h i k)]
    refine int_finset_sum _ fun j1 _ ↦ int_finset_sum _ fun j2 _ ↦ ?_
    have hw := (integrable_and_integral_coord_mul v (i, j1) (i, j2)).1.const_mul
      ((deriv φ (h (Fin.last L) i)) ^ 2)
    have hp1 := integrable_entry_sq_inputOutputJacobian φ v L (fun ℓ ↦ h ℓ.castSucc) j1 k
    have hp2 := integrable_entry_sq_inputOutputJacobian φ v L (fun ℓ ↦ h ℓ.castSucc) j2 k
    refine hw.mul_prod (((hp1.add hp2).div_const 2).mono'
      (((continuous_entry_inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) j1 k).mul
        (continuous_entry_inputOutputJacobian φ L
          (fun ℓ ↦ h ℓ.castSucc) j2 k)).aestronglyMeasurable)
      (ae_of_all _ fun wPrev ↦ ?_))
    simp only [Pi.add_apply, Pi.mul_apply, Real.norm_eq_abs, abs_le]
    set a := inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily wPrev) j1 k
    set b := inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily wPrev) j2 k
    constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]

private lemma integrable_pair_prod (φ : ℝ → ℝ) {n : ℕ} (v : ℝ≥0) (L : ℕ)
    (h : Fin (L + 1) → Fin n → ℝ) (i j1 j2 k : Fin n) :
    Integrable (fun p : (Fin n × Fin n → ℝ) × WeightEnsemble L n ↦
      ((deriv φ (h (Fin.last L) i)) ^ 2 * (p.1 (i, j1) * p.1 (i, j2))) *
        (inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily p.2) j1 k *
         inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily p.2) j2 k))
      ((Measure.pi (fun _ : Fin n × Fin n ↦ gaussianReal 0 v)).prod
        (Measure.pi (fun _ : Fin L ↦ Measure.pi (fun _ : Fin n × Fin n ↦ gaussianReal 0 v)))) := by
  have hw := (integrable_and_integral_coord_mul v (i, j1) (i, j2)).1.const_mul
    ((deriv φ (h (Fin.last L) i)) ^ 2)
  have hp1 := integrable_entry_sq_inputOutputJacobian φ v L (fun ℓ ↦ h ℓ.castSucc) j1 k
  have hp2 := integrable_entry_sq_inputOutputJacobian φ v L (fun ℓ ↦ h ℓ.castSucc) j2 k
  refine hw.mul_prod (((hp1.add hp2).div_const 2).mono'
    (((continuous_entry_inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) j1 k).mul
      (continuous_entry_inputOutputJacobian φ L
        (fun ℓ ↦ h ℓ.castSucc) j2 k)).aestronglyMeasurable)
    (ae_of_all _ fun wPrev ↦ ?_))
  simp only [Pi.add_apply, Pi.mul_apply, Real.norm_eq_abs, abs_le]
  set a := inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily wPrev) j1 k
  set b := inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily wPrev) j2 k
  constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]

private lemma integral_trace_step_weights (φ : ℝ → ℝ) {n : ℕ} (v : ℝ≥0) (L : ℕ)
    (h : Fin (L + 1) → Fin n → ℝ) :
    (∫ W : WeightEnsemble (L + 1) n,
      Matrix.trace (inputOutputJacobian φ (L + 1) h (matFamily W) *
        (inputOutputJacobian φ (L + 1) h (matFamily W))ᵀ)
      ∂Measure.pi (fun _ : Fin (L + 1) ↦ Measure.pi (fun _ : Fin n × Fin n ↦ gaussianReal 0 v))) =
    ((∑ i : Fin n, (deriv φ (h (Fin.last L) i)) ^ 2) * (v : ℝ)) *
      (∫ wPrev : WeightEnsemble L n,
        Matrix.trace (inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily wPrev) *
          (inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily wPrev))ᵀ)
        ∂Measure.pi (fun _ : Fin L ↦ Measure.pi (fun _ : Fin n × Fin n ↦ gaussianReal 0 v))) := by
  set μ1 := Measure.pi (fun _ : Fin n × Fin n ↦ gaussianReal 0 v)
  set μL := Measure.pi (fun _ : Fin L ↦ μ1)
  simp_rw [trace_mul_transpose_eq_sum_sq]
  rw [integral_finset_sum_eq _ fun i _ ↦ int_finset_sum _ fun k _ ↦
    integrable_entry_sq_inputOutputJacobian φ v (L + 1) h i k]
  have hentry : ∀ i k : Fin n,
      (∫ W : WeightEnsemble (L + 1) n,
        (inputOutputJacobian φ (L + 1) h (matFamily W) i k) ^ 2
        ∂Measure.pi (fun _ : Fin (L + 1) ↦ μ1)) =
      (deriv φ (h (Fin.last L) i)) ^ 2 * (v : ℝ) *
        ∑ j : Fin n, ∫ wPrev : WeightEnsemble L n,
          (inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily wPrev) j k) ^ 2 ∂μL := by
    intro i k
    rw [← (measurePreserving_piFinSuccAbove
      (fun _ : Fin (L + 1) ↦ μ1) (Fin.last L)).symm.integral_comp',
      MeasureTheory.integral_congr_ae (ae_of_all _ (entry_sq_piFinSuccAbove φ L h i k)),
      integral_finset_sum_eq _ fun j1 _ ↦ int_finset_sum _ fun j2 _ ↦
        integrable_pair_prod φ v L h i j1 j2 k]
    have hinner_sum : ∀ j1 : Fin n,
        (∫ p : (Fin n × Fin n → ℝ) × WeightEnsemble L n,
          ∑ j2 : Fin n, ((deriv φ (h (Fin.last L) i)) ^ 2 * (p.1 (i, j1) * p.1 (i, j2))) *
            (inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily p.2) j1 k *
             inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily p.2) j2 k) ∂μ1.prod μL) =
        (deriv φ (h (Fin.last L) i)) ^ 2 * (v : ℝ) *
          ∫ wPrev : WeightEnsemble L n,
            (inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily wPrev) j1 k) ^ 2 ∂μL := by
      intro j1
      rw [integral_finset_sum_eq _ fun j2 _ ↦ integrable_pair_prod φ v L h i j1 j2 k]
      have hterm : ∀ j2 : Fin n,
          (∫ p : (Fin n × Fin n → ℝ) × WeightEnsemble L n,
            ((deriv φ (h (Fin.last L) i)) ^ 2 * (p.1 (i, j1) * p.1 (i, j2))) *
              (inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily p.2) j1 k *
               inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily p.2) j2 k) ∂μ1.prod μL) =
          if j1 = j2 then
            (deriv φ (h (Fin.last L) i)) ^ 2 * (v : ℝ) *
              ∫ wPrev : WeightEnsemble L n,
                (inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily wPrev) j1 k) ^ 2 ∂μL
          else 0 := by
        intro j2
        rw [MeasureTheory.integral_prod_mul (μ := μ1) (ν := μL)
          (f := fun w ↦ (deriv φ (h (Fin.last L) i)) ^ 2 * (w (i, j1) * w (i, j2)))
          (g := fun wPrev ↦
            inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily wPrev) j1 k *
            inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily wPrev) j2 k),
          MeasureTheory.integral_const_mul,
          (integrable_and_integral_coord_mul v (i, j1) (i, j2)).2]
        by_cases hj : j1 = j2
        · subst hj; simp [sq]
        · have hpne : (i, j1) ≠ (i, j2) := fun heq ↦ hj (Prod.mk.inj heq).2
          simp [hj, hpne]
      rw [Finset.sum_congr rfl fun j2 _ ↦ hterm j2]; simp
    rw [Finset.sum_congr rfl fun j1 _ ↦ hinner_sum j1, ← Finset.mul_sum]
  have hrow : ∀ i : Fin n,
      (∫ W : WeightEnsemble (L + 1) n,
        ∑ k : Fin n, (inputOutputJacobian φ (L + 1) h (matFamily W) i k) ^ 2
        ∂Measure.pi (fun _ : Fin (L + 1) ↦ μ1)) =
      (deriv φ (h (Fin.last L) i)) ^ 2 * (v : ℝ) *
        (∫ wPrev : WeightEnsemble L n, ∑ j : Fin n, ∑ k : Fin n,
          (inputOutputJacobian φ L (fun ℓ ↦ h ℓ.castSucc) (matFamily wPrev) j k) ^ 2 ∂μL) := by
    intro i
    rw [integral_finset_sum_eq _ fun k _ ↦
      integrable_entry_sq_inputOutputJacobian φ v (L + 1) h i k,
      Finset.sum_congr rfl fun k _ ↦ hentry i k, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm, integral_finset_sum_eq _ fun j _ ↦ int_finset_sum _ fun k _ ↦
      integrable_entry_sq_inputOutputJacobian φ v L (fun ℓ ↦ h ℓ.castSucc) j k]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_finset_sum_eq _ fun k _ ↦
      integrable_entry_sq_inputOutputJacobian φ v L (fun ℓ ↦ h ℓ.castSucc) j k).symm
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, ← Finset.sum_mul, ← Finset.sum_mul]

private lemma integrable_deriv_sq_gaussianReal {φ : ℝ → ℝ} {qStar : ℝ}
    (hint : Integrable (fun t ↦ (deriv φ (√qStar * t)) ^ 2 * gaussianPDFReal 0 1 t)) :
    Integrable (fun t ↦ (deriv φ (√qStar * t)) ^ 2) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  refine hint.congr (ae_of_all _ fun t ↦ ?_)
  simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t), mul_comm]

private lemma integral_trace_inputOutputJacobian_aux {φ : ℝ → ℝ} {qStar : ℝ} {n : ℕ} (v : ℝ≥0)
    (hint : Integrable (fun t ↦ (deriv φ (√qStar * t)) ^ 2 * gaussianPDFReal 0 1 t)) :
    ∀ L : ℕ,
      (∫ z : Fin L → Fin n → ℝ,
        (∫ W : WeightEnsemble L n,
          Matrix.trace (inputOutputJacobian φ L (fun ℓ i ↦ √qStar * z ℓ i) (matFamily W) *
            (inputOutputJacobian φ L (fun ℓ i ↦ √qStar * z ℓ i) (matFamily W))ᵀ)
          ∂Measure.pi (fun _ : Fin L ↦ Measure.pi (fun _ : Fin n × Fin n ↦ gaussianReal 0 v)))
        ∂Measure.pi (fun _ : Fin L ↦ Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1))) =
      (n : ℝ) * ((n : ℝ) * (v : ℝ) * diagJacobianMoment φ qStar 1) ^ L
  | 0 => by simp [Matrix.trace_one]
  | L + 1 => by
    set μZ1 := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
    set μW1 := Measure.pi (fun _ : Fin n × Fin n ↦ gaussianReal 0 v)
    refine (congr_arg (MeasureTheory.integral (Measure.pi fun _ : Fin (L + 1) ↦ μZ1))
      (funext fun z ↦ integral_trace_step_weights φ v L (fun ℓ i ↦ √qStar * z ℓ i))).trans ?_
    rw [← (measurePreserving_piFinSuccAbove
      (fun _ : Fin (L + 1) ↦ μZ1) (Fin.last L)).symm.integral_comp']
    have hcompZ : ∀ p : (Fin n → ℝ) × (Fin L → Fin n → ℝ),
        (let z := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) ↦ Fin n → ℝ)
          (Fin.last L)).symm p;
         ((∑ i : Fin n, (deriv φ (√qStar * z (Fin.last L) i)) ^ 2) * (v : ℝ)) *
          (∫ wPrev : WeightEnsemble L n,
            Matrix.trace
              (inputOutputJacobian φ L (fun ℓ i ↦ √qStar * z ℓ.castSucc i) (matFamily wPrev) *
                (inputOutputJacobian φ L (fun ℓ i ↦ √qStar * z ℓ.castSucc i) (matFamily wPrev))ᵀ)
            ∂Measure.pi (fun _ : Fin L ↦ μW1))) =
        ((∑ i : Fin n, (deriv φ (√qStar * p.1 i)) ^ 2) * (v : ℝ)) *
          (∫ wPrev : WeightEnsemble L n,
            Matrix.trace
              (inputOutputJacobian φ L (fun ℓ i ↦ √qStar * p.2 ℓ i) (matFamily wPrev) *
                (inputOutputJacobian φ L (fun ℓ i ↦ √qStar * p.2 ℓ i) (matFamily wPrev))ᵀ)
            ∂Measure.pi (fun _ : Fin L ↦ μW1)) := fun p ↦ by
      rcases piFinSuccAbove_last_symm L p with ⟨hlast, hprev⟩
      have hz : (fun ℓ : Fin L ↦ fun i : Fin n ↦
          √qStar * (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) ↦ Fin n → ℝ)
            (Fin.last L)).symm p ℓ.castSucc i) = fun ℓ i ↦ √qStar * p.2 ℓ i := by
        ext ℓ i; rw [congr_fun (congr_fun hprev ℓ) i]
      dsimp only; rw [hlast, hz]
    refine (congr_arg (MeasureTheory.integral (μZ1.prod (Measure.pi fun _ : Fin L ↦ μZ1)))
      (funext hcompZ)).trans ?_
    rw [MeasureTheory.integral_prod_mul (μ := μZ1) (ν := Measure.pi fun _ : Fin L ↦ μZ1)
      (f := fun zLast ↦ (∑ i : Fin n, (deriv φ (√qStar * zLast i)) ^ 2) * (v : ℝ))
      (g := fun zPrev ↦ ∫ wPrev : WeightEnsemble L n,
        Matrix.trace
          (inputOutputJacobian φ L (fun ℓ i ↦ √qStar * zPrev ℓ i) (matFamily wPrev) *
            (inputOutputJacobian φ L (fun ℓ i ↦ √qStar * zPrev ℓ i) (matFamily wPrev))ᵀ)
          ∂Measure.pi (fun _ : Fin L ↦ μW1)),
      integral_trace_inputOutputJacobian_aux v hint L]
    have hint_g := integrable_deriv_sq_gaussianReal hint
    have hcoord : ∀ i : Fin n,
        Integrable (fun zLast : Fin n → ℝ ↦ (deriv φ (√qStar * zLast i)) ^ 2) μZ1 ∧
          (∫ zLast : Fin n → ℝ, (deriv φ (√qStar * zLast i)) ^ 2 ∂μZ1) =
            diagJacobianMoment φ qStar 1 := by
      intro i
      set f : Fin n → ℝ → ℝ := fun j t ↦ if j = i then (deriv φ (√qStar * t)) ^ 2 else 1
      have hprod_eq : (fun zLast : Fin n → ℝ ↦ (deriv φ (√qStar * zLast i)) ^ 2) =
          fun zLast ↦ ∏ j : Fin n, f j (zLast j) := by ext zLast; simp [f]
      have hf_int : ∀ j : Fin n, Integrable (f j) (gaussianReal 0 1) := fun j ↦ by
        by_cases hj : j = i <;> simp [f, hj, hint_g]
      rw [hprod_eq]
      refine ⟨MeasureTheory.Integrable.fintype_prod hf_int, ?_⟩
      rw [MeasureTheory.integral_fintype_prod_eq_prod]
      have heval : ∀ j : Fin n, (∫ t : ℝ, f j t ∂gaussianReal 0 1) =
          if j = i then diagJacobianMoment φ qStar 1 else 1 := fun j ↦ by
        by_cases hj : j = i
        · simp only [f, hj, ↓reduceIte, diagJacobianMoment_def, mul_one,
            integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul]
          congr 1; ext t; ring
        · simp [f, hj]
      simp_rw [heval]; simp
    rw [MeasureTheory.integral_mul_const, integral_finset_sum_eq _ fun i _ ↦ (hcoord i).1,
      Finset.sum_congr rfl fun i _ ↦ (hcoord i).2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
    ring

/-- Across depth $L$ of a width-$n$ ($n \ne 0$) network with independent isotropic Gaussian weights
$W_{ij}^{(\ell)} \sim \mathcal{N}(0, \sigma_w^2 / n)$ ($\sigma_w^2 \ge 0$) and normalized
pre-activations $h_i^{(\ell)} = \sqrt{q^*}\,z_i^{(\ell)}$ ($z_i^{(\ell)} \sim \mathcal{N}(0, 1)$),
the expected normalized squared Frobenius norm $\frac{1}{n}\mathrm{tr}(J_L J_L^T)$ of
`inputOutputJacobian` equals $(\sigma_w^2 \mu_1)^L$. -/
theorem integral_normalizedTrace_inputOutputJacobian {φ : ℝ → ℝ} {σwSq qStar : ℝ} {n : ℕ}
    (hn : n ≠ 0) (hσw : 0 ≤ σwSq)
    (hint : Integrable (fun t ↦ (deriv φ (√qStar * t)) ^ 2 * gaussianPDFReal 0 1 t))
    (L : ℕ) :
    (∫ z : Fin L → Fin n → ℝ,
      (∫ W : Fin L → Fin n × Fin n → ℝ,
        ((1 : ℝ) / (n : ℝ)) *
          Matrix.trace
            (inputOutputJacobian φ L (fun ℓ i ↦ √qStar * z ℓ i)
                (fun ℓ ↦ Matrix.of fun a b ↦ W ℓ (a, b)) *
              (inputOutputJacobian φ L (fun ℓ i ↦ √qStar * z ℓ i)
                (fun ℓ ↦ Matrix.of fun a b ↦ W ℓ (a, b)))ᵀ)
        ∂Measure.pi (fun _ : Fin L ↦
          Measure.pi (fun _ : Fin n × Fin n ↦ gaussianReal 0 (Real.toNNReal (σwSq / n)))))
      ∂Measure.pi (fun _ : Fin L ↦ Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1))) =
      (σwSq * diagJacobianMoment φ qStar 1) ^ L := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  set v : ℝ≥0 := Real.toNNReal (σwSq / (n : ℝ))
  have hv_coe : (v : ℝ) = σwSq / (n : ℝ) := Real.coe_toNNReal _ (by positivity)
  simp_rw [MeasureTheory.integral_const_mul]
  rw [integral_trace_inputOutputJacobian_aux v hint L, hv_coe]
  field_simp [hnR]

/-- Identification $\mathbb{E}[\frac{1}{n}\mathrm{tr}(J_L J_L^T)] = (\chi_1(q^*))^L$ between the
expected normalized trace of $J_L J_L^T$ and the depth-$L$ power of `chiOne`. -/
theorem integral_normalizedTrace_inputOutputJacobian_eq_chiOne_pow {φ : ℝ → ℝ} {σwSq qStar : ℝ}
    {n : ℕ} (hn : n ≠ 0) (hσw : 0 ≤ σwSq)
    (hint : Integrable (fun t ↦ (deriv φ (√qStar * t)) ^ 2 * gaussianPDFReal 0 1 t)) (L : ℕ) :
    (∫ z : Fin L → Fin n → ℝ,
      (∫ W : Fin L → Fin n × Fin n → ℝ,
        ((1 : ℝ) / (n : ℝ)) *
          Matrix.trace
            (inputOutputJacobian φ L (fun ℓ i ↦ √qStar * z ℓ i)
                (fun ℓ ↦ Matrix.of fun a b ↦ W ℓ (a, b)) *
              (inputOutputJacobian φ L (fun ℓ i ↦ √qStar * z ℓ i)
                (fun ℓ ↦ Matrix.of fun a b ↦ W ℓ (a, b)))ᵀ)
        ∂Measure.pi (fun _ : Fin L ↦
          Measure.pi (fun _ : Fin n × Fin n ↦ gaussianReal 0 (Real.toNNReal (σwSq / n)))))
      ∂Measure.pi (fun _ : Fin L ↦ Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1))) =
      (chiOne φ σwSq qStar) ^ L := by
  rw [integral_normalizedTrace_inputOutputJacobian hn hσw hint L,
    chiOne_eq_mul_diagJacobianMoment_one]

/-- At Edge-of-Chaos weight variance $\sigma_w^2 = \mathrm{eocWeightVar}\;\phi\;q^*$ (when
$\mu_1 > 0$), the expected normalized trace $\mathbb{E}[\frac{1}{n}\mathrm{tr}(J_L J_L^T)]$ equals
$1$ at every depth $L$. -/
theorem integral_normalizedTrace_inputOutputJacobian_eoc {φ : ℝ → ℝ} {qStar : ℝ} {n : ℕ}
    (hn : n ≠ 0) (hμ1 : 0 < diagJacobianMoment φ qStar 1) (L : ℕ) :
    (∫ z : Fin L → Fin n → ℝ,
      (∫ W : Fin L → Fin n × Fin n → ℝ,
        ((1 : ℝ) / (n : ℝ)) *
          Matrix.trace
            (inputOutputJacobian φ L (fun ℓ i ↦ √qStar * z ℓ i)
                (fun ℓ ↦ Matrix.of fun a b ↦ W ℓ (a, b)) *
              (inputOutputJacobian φ L (fun ℓ i ↦ √qStar * z ℓ i)
                (fun ℓ ↦ Matrix.of fun a b ↦ W ℓ (a, b)))ᵀ)
        ∂Measure.pi (fun _ : Fin L ↦
          Measure.pi (fun _ : Fin n × Fin n ↦
            gaussianReal 0 (Real.toNNReal (eocWeightVar φ qStar / n)))))
      ∂Measure.pi (fun _ : Fin L ↦ Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1))) = 1 := by
  have hint1 : Integrable (fun t ↦ (deriv φ (√qStar * t)) ^ 2 * gaussianPDFReal 0 1 t) := by
    by_contra hni
    have hzero : diagJacobianMoment φ qStar 1 = 0 := by
      simpa [diagJacobianMoment_def] using integral_undef hni
    exact hμ1.ne' hzero
  have hσw_nonneg : 0 ≤ eocWeightVar φ qStar := by
    rw [eocWeightVar_def]; positivity
  rw [integral_normalizedTrace_inputOutputJacobian_eq_chiOne_pow hn hσw_nonneg hint1 L,
    chiOne_eocWeightVar hμ1.ne', one_pow]

/-! ### Diagonal Jacobian moment bounds and dead-zone spectral-variance growth -/

/-- Cauchy–Schwarz inequality $\mu_1^2 \le \mu_2$ between the first two even moments of the
diagonal Jacobian when both integrands are integrable, yielding $\mu_2 / \mu_1^2 \ge 1$ whenever
$\mu_1 \ne 0$. -/
theorem sq_diagJacobianMoment_one_le_two {φ : ℝ → ℝ} {qStar : ℝ}
    (hint1 : Integrable (fun z ↦ (deriv φ (√qStar * z)) ^ 2 * gaussianPDFReal 0 1 z))
    (hint2 : Integrable (fun z ↦ (deriv φ (√qStar * z)) ^ 4 * gaussianPDFReal 0 1 z)) :
    (diagJacobianMoment φ qStar 1) ^ 2 ≤ diagJacobianMoment φ qStar 2 := by
  set μ1 := diagJacobianMoment φ qStar 1
  have hnonneg :
      0 ≤ ∫ z : ℝ, ((deriv φ (√qStar * z)) ^ 2 - μ1) ^ 2 * gaussianPDFReal 0 1 z :=
    integral_nonneg (fun z ↦ mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 1 z))
  have hint_sub : Integrable (fun z ↦ (deriv φ (√qStar * z)) ^ 4 * gaussianPDFReal 0 1 z -
      2 * μ1 * ((deriv φ (√qStar * z)) ^ 2 * gaussianPDFReal 0 1 z)) :=
    hint2.sub (hint1.const_mul (2 * μ1))
  have hint_const : Integrable (fun z ↦ μ1 ^ 2 * gaussianPDFReal 0 1 z) :=
    (integrable_gaussianPDFReal 0 1).const_mul (μ1 ^ 2)
  have heval :
      (∫ z : ℝ, ((deriv φ (√qStar * z)) ^ 2 - μ1) ^ 2 * gaussianPDFReal 0 1 z) =
        diagJacobianMoment φ qStar 2 - 2 * μ1 * μ1 + μ1 ^ 2 := by
    have hexpand :
        (fun z ↦ ((deriv φ (√qStar * z)) ^ 2 - μ1) ^ 2 * gaussianPDFReal 0 1 z) =
          fun z ↦ ((deriv φ (√qStar * z)) ^ 4 * gaussianPDFReal 0 1 z -
            2 * μ1 * ((deriv φ (√qStar * z)) ^ 2 * gaussianPDFReal 0 1 z)) +
            μ1 ^ 2 * gaussianPDFReal 0 1 z := by ext z; ring
    rw [hexpand, MeasureTheory.integral_add hint_sub hint_const,
      MeasureTheory.integral_sub hint2 (hint1.const_mul (2 * μ1)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]
    simp [μ1, diagJacobianMoment_def]
  linarith

/-- For any activation $\phi$ that vanishes on a nontrivial dead zone $[-\tau, \tau]$ with
$\tau > 0$ at variance $q^* > 0$, if $\mu_1 \ne 0$ and the fourth-power derivative integrand is
integrable, the active Gaussian mass is strictly less than $1$ and therefore
$\mu_2 / \mu_1^2 \ge (1 - \mathrm{erf}(\tau / \sqrt{2q^*}))^{-1} > 1$, precluding $\mu_2 / \mu_1^2$
from approaching $1$. -/
theorem one_lt_diagJacobianMoment_ratio_of_deadZone {φ : ℝ → ℝ} {qStar τ : ℝ}
    (hq : 0 < qStar) (hτ : 0 < τ) (hdead : ∀ y, |y| ≤ τ → φ y = 0)
    (hμ1 : diagJacobianMoment φ qStar 1 ≠ 0)
    (hint2 : Integrable (fun z ↦ (deriv φ (√qStar * z)) ^ 4 * gaussianPDFReal 0 1 z)) :
    1 / (1 - TauCeti.Real.erf (τ / √(2 * qStar))) ≤
      diagJacobianMoment φ qStar 2 / (diagJacobianMoment φ qStar 1) ^ 2 ∧
    1 < diagJacobianMoment φ qStar 2 / (diagJacobianMoment φ qStar 1) ^ 2 := by
  have hint1 : Integrable (fun z ↦ (deriv φ (√qStar * z)) ^ 2 * gaussianPDFReal 0 1 z) := by
    by_contra hni
    exact hμ1 (by simpa [diagJacobianMoment_def] using integral_undef hni)
  have hsqrt_pos : 0 < √qStar := Real.sqrt_pos.mpr hq
  set a := τ / √qStar
  set S : Set ℝ := (Set.Icc (-a) a)ᶜ
  have hS_meas : MeasurableSet S := measurableSet_Icc.compl
  have hzero_Ioo : ∀ z ∈ Set.Ioo (-a) a, deriv φ (√qStar * z) = 0 := by
    intro z hz
    have hlt : |√qStar * z| < τ := by
      rw [abs_mul, abs_of_pos hsqrt_pos, mul_comm, ← lt_div_iff₀ hsqrt_pos]
      exact abs_lt.mpr hz
    refine ((hasDerivAt_const (√qStar * z) (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hlt).1 (abs_lt.mp hlt).2] with y hy
    exact hdead y (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
  have hae : (fun z ↦ S.indicator (fun _ : ℝ ↦ (1 : ℝ)) z *
      (deriv φ (√qStar * z)) ^ 2 * gaussianPDFReal 0 1 z) =ᵐ[volume]
      (fun z ↦ (deriv φ (√qStar * z)) ^ 2 * gaussianPDFReal 0 1 z) := by
    have hnull : volume ({-a} ∪ {a} : Set ℝ) = 0 :=
      measure_union_null (measure_singleton (-a)) (measure_singleton a)
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨({-a} ∪ {a})ᶜ,
      mem_ae_iff.mpr (by simpa using hnull), fun z hz ↦ ?_⟩
    by_cases hmem : z ∈ S
    · simp [S.indicator_of_mem hmem]
    · simp only [S, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hmem
      push Not at hmem
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, not_or] at hz
      dsimp only
      rw [hzero_Ioo z ⟨lt_of_le_of_ne hmem.1 (Ne.symm hz.1), lt_of_le_of_ne hmem.2 hz.2⟩]
      ring
  set p := 1 - TauCeti.Real.erf (τ / √(2 * qStar))
  have hp_pos : 0 < p := sub_pos.mpr (TauCeti.Real.erf_lt_one _)
  have hp_lt_one : p < 1 := by
    linarith [TauCeti.Real.erf_pos (by positivity : 0 < τ / √(2 * qStar))]
  have hint_ind : Integrable (fun z ↦ S.indicator (fun _ : ℝ ↦ (1 : ℝ)) z *
      gaussianPDFReal 0 1 z) := by
    have heq : (fun z ↦ S.indicator (fun _ : ℝ ↦ (1 : ℝ)) z * gaussianPDFReal 0 1 z) =
        S.indicator (gaussianPDFReal 0 1) := by ext z; by_cases hz : z ∈ S <;> simp [hz]
    rw [heq]; exact (integrable_gaussianPDFReal 0 1).indicator hS_meas
  have hp_int : (∫ z : ℝ, S.indicator (fun _ : ℝ ↦ (1 : ℝ)) z * gaussianPDFReal 0 1 z) = p := by
    have ha_pos : 0 < a := div_pos hτ hsqrt_pos
    have hsplit : (∫ z in Set.Icc (-a) a, gaussianPDFReal 0 1 z) +
        (∫ z : ℝ, S.indicator (fun _ : ℝ ↦ (1 : ℝ)) z * gaussianPDFReal 0 1 z) = 1 := by
      have heq : (fun z ↦ S.indicator (fun _ : ℝ ↦ (1 : ℝ)) z * gaussianPDFReal 0 1 z) =
          S.indicator (gaussianPDFReal 0 1) := by ext z; by_cases hz : z ∈ S <;> simp [hz]
      rw [heq, integral_indicator hS_meas,
        MeasureTheory.integral_add_compl measurableSet_Icc (integrable_gaussianPDFReal 0 1),
        integral_gaussianPDFReal_eq_one 0 one_ne_zero]
    have hIcc : (∫ z in Set.Icc (-a) a, gaussianPDFReal 0 1 z) =
        TauCeti.Real.erf (τ / √(2 * qStar)) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
        intervalIntegral_gaussianPDFReal_zero_one]
      have hdiv : a / √2 = τ / √(2 * qStar) := by
        simp only [a]; rw [div_div, ← Real.sqrt_mul hq.le, mul_comm qStar 2]
      rw [neg_div, hdiv, TauCeti.Real.erf_neg]; ring
    linarith
  set μ1 := diagJacobianMoment φ qStar 1
  set t := μ1 / p
  have hsq_ind : ∀ z : ℝ, (S.indicator (fun _ : ℝ ↦ (1 : ℝ)) z) ^ 2 =
      S.indicator (fun _ : ℝ ↦ (1 : ℝ)) z := fun z ↦ by by_cases hz : z ∈ S <;> simp [hz]
  have hint_cross : Integrable (fun z ↦ S.indicator (fun _ : ℝ ↦ (1 : ℝ)) z *
      (deriv φ (√qStar * z)) ^ 2 * gaussianPDFReal 0 1 z) := hint1.congr hae.symm
  have hnonneg : 0 ≤ ∫ z : ℝ,
      ((deriv φ (√qStar * z)) ^ 2 - t * S.indicator (fun _ : ℝ ↦ (1 : ℝ)) z) ^ 2 *
        gaussianPDFReal 0 1 z :=
    integral_nonneg (fun z ↦ mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 1 z))
  have hint_sub : Integrable (fun z ↦ (deriv φ (√qStar * z)) ^ 4 * gaussianPDFReal 0 1 z -
      2 * t * (S.indicator (fun _ : ℝ ↦ (1 : ℝ)) z *
        (deriv φ (√qStar * z)) ^ 2 * gaussianPDFReal 0 1 z)) :=
    hint2.sub (hint_cross.const_mul (2 * t))
  have heval : (∫ z : ℝ,
      ((deriv φ (√qStar * z)) ^ 2 - t * S.indicator (fun _ : ℝ ↦ (1 : ℝ)) z) ^ 2 *
        gaussianPDFReal 0 1 z) =
      diagJacobianMoment φ qStar 2 - 2 * t * μ1 + t ^ 2 * p := by
    have hexpand : (fun z ↦
        ((deriv φ (√qStar * z)) ^ 2 - t * S.indicator (fun _ : ℝ ↦ (1 : ℝ)) z) ^ 2 *
          gaussianPDFReal 0 1 z) =
        fun z ↦ ((deriv φ (√qStar * z)) ^ 4 * gaussianPDFReal 0 1 z -
          2 * t * (S.indicator (fun _ : ℝ ↦ (1 : ℝ)) z *
            (deriv φ (√qStar * z)) ^ 2 * gaussianPDFReal 0 1 z)) +
          t ^ 2 * (S.indicator (fun _ : ℝ ↦ (1 : ℝ)) z * gaussianPDFReal 0 1 z) := by
      ext z; linear_combination t ^ 2 * gaussianPDFReal 0 1 z * hsq_ind z
    rw [hexpand, MeasureTheory.integral_add hint_sub (hint_ind.const_mul (t ^ 2)),
      MeasureTheory.integral_sub hint2 (hint_cross.const_mul (2 * t)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_congr_ae hae, hp_int]
    simp [μ1, diagJacobianMoment_def]
  have halg : 2 * t * μ1 - t ^ 2 * p = μ1 ^ 2 / p := by
    simp only [t]; field_simp [hp_pos.ne']; ring
  have hle : μ1 ^ 2 / p ≤ diagJacobianMoment φ qStar 2 := by linarith
  have hmain : 1 / p ≤ diagJacobianMoment φ qStar 2 / μ1 ^ 2 := by
    rw [div_le_div_iff₀ hp_pos (sq_pos_of_ne_zero hμ1), one_mul]
    exact (div_le_iff₀ hp_pos).mp hle
  exact ⟨hmain, ((one_lt_div hp_pos).mpr hp_lt_one).trans_le hmain⟩

/-- At Edge-of-Chaos susceptibility $\chi_1(q^*) = \sigma_w^2 \mu_1 = 1$ for positive depth
$L \ne 0$, the asymptotic difference $m_2 - m_1^2$ between the free-probability second spectral
moment $(\sigma_w^2 \mu_1)^{2L} L (\mu_2 / \mu_1^2 + 1/L - 1 - s_1)$ and $(\sigma_w^2 \mu_1)^{2L}$
reduces to $L (\mu_2 / \mu_1^2 - 1 - s_1)$. -/
theorem eoc_spectralVariance_algebraic_eq {φ : ℝ → ℝ} {σwSq qStar s1 : ℝ} {L : ℕ} (hL : L ≠ 0)
    (heoc : chiOne φ σwSq qStar = 1) :
    (σwSq * diagJacobianMoment φ qStar 1) ^ (2 * L) * (L : ℝ) *
        (diagJacobianMoment φ qStar 2 / (diagJacobianMoment φ qStar 1) ^ 2 +
          1 / (L : ℝ) - 1 - s1) -
      ((σwSq * diagJacobianMoment φ qStar 1) ^ L) ^ 2 =
      (L : ℝ) * (diagJacobianMoment φ qStar 2 / (diagJacobianMoment φ qStar 1) ^ 2 - 1 - s1) := by
  have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  rw [← chiOne_eq_mul_diagJacobianMoment_one, heoc, one_pow, one_pow, one_mul]
  field_simp [hLR]
  ring

/-- For any dead-zone activation vanishing on $[-\tau, \tau]$ with $\tau > 0$ at variance
$q^* > 0$, if $\mu_1 \ne 0$, the fourth-power derivative integrand is integrable, and $s_1 \le 0$,
then the Edge-of-Chaos spectral variance $L (\mu_2 / \mu_1^2 - 1 - s_1)$ is strictly positive for
every $L \ge 1$, strictly increasing in $L$, and diverges to $+\infty$ as $L \to \infty$. -/
theorem deadZone_spectralVariance_pos_and_strictMono {φ : ℝ → ℝ} {qStar τ s1 : ℝ}
    (hq : 0 < qStar) (hτ : 0 < τ) (hdead : ∀ y, |y| ≤ τ → φ y = 0)
    (hμ1 : diagJacobianMoment φ qStar 1 ≠ 0)
    (hint2 : Integrable (fun z ↦ (deriv φ (√qStar * z)) ^ 4 * gaussianPDFReal 0 1 z))
    (hs1 : s1 ≤ 0) :
    (∀ L : ℕ, 0 < L →
      0 < (L : ℝ) *
        (diagJacobianMoment φ qStar 2 / (diagJacobianMoment φ qStar 1) ^ 2 - 1 - s1)) ∧
    StrictMono (fun L : ℕ ↦
      (L : ℝ) * (diagJacobianMoment φ qStar 2 / (diagJacobianMoment φ qStar 1) ^ 2 - 1 - s1)) ∧
    Tendsto (fun L : ℕ ↦
      (L : ℝ) * (diagJacobianMoment φ qStar 2 / (diagJacobianMoment φ qStar 1) ^ 2 - 1 - s1))
      atTop atTop := by
  have hgt := (one_lt_diagJacobianMoment_ratio_of_deadZone hq hτ hdead hμ1 hint2).2
  set c := diagJacobianMoment φ qStar 2 / (diagJacobianMoment φ qStar 1) ^ 2 - 1 - s1
  have hc_pos : 0 < c := by simp only [c]; linarith
  refine ⟨fun L hL ↦ mul_pos (Nat.cast_pos.mpr hL) hc_pos,
    fun L1 L2 hlt ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) hc_pos, ?_⟩
  exact tendsto_natCast_atTop_atTop.atTop_mul_const hc_pos

/-- Specialization of `deadZone_spectralVariance_pos_and_strictMono` to Gaussian weight
initialization ($s_1 = -1$). -/
theorem deadZone_spectralVariance_gaussian_pos_and_strictMono {φ : ℝ → ℝ} {qStar τ : ℝ}
    (hq : 0 < qStar) (hτ : 0 < τ) (hdead : ∀ y, |y| ≤ τ → φ y = 0)
    (hμ1 : diagJacobianMoment φ qStar 1 ≠ 0)
    (hint2 : Integrable (fun z ↦ (deriv φ (√qStar * z)) ^ 4 * gaussianPDFReal 0 1 z)) :
    (∀ L : ℕ, 0 < L →
      0 < (L : ℝ) *
        (diagJacobianMoment φ qStar 2 / (diagJacobianMoment φ qStar 1) ^ 2 - 1 - (-1))) ∧
    StrictMono (fun L : ℕ ↦
      (L : ℝ) * (diagJacobianMoment φ qStar 2 / (diagJacobianMoment φ qStar 1) ^ 2 - 1 - (-1))) ∧
    Tendsto (fun L : ℕ ↦
      (L : ℝ) * (diagJacobianMoment φ qStar 2 / (diagJacobianMoment φ qStar 1) ^ 2 - 1 - (-1)))
      atTop atTop :=
  deadZone_spectralVariance_pos_and_strictMono hq hτ hdead hμ1 hint2 (by norm_num)

/-- Specialization of `deadZone_spectralVariance_pos_and_strictMono` to orthonormal weight
initialization ($s_1 = 0$), showing that even orthonormal weights cannot achieve $L$-independent
spectral variance when $\phi$ vanishes on $[-\tau, \tau]$ with $\tau > 0$. -/
theorem deadZone_spectralVariance_orthonormal_pos_and_strictMono {φ : ℝ → ℝ} {qStar τ : ℝ}
    (hq : 0 < qStar) (hτ : 0 < τ) (hdead : ∀ y, |y| ≤ τ → φ y = 0)
    (hμ1 : diagJacobianMoment φ qStar 1 ≠ 0)
    (hint2 : Integrable (fun z ↦ (deriv φ (√qStar * z)) ^ 4 * gaussianPDFReal 0 1 z)) :
    (∀ L : ℕ, 0 < L →
      0 < (L : ℝ) *
        (diagJacobianMoment φ qStar 2 / (diagJacobianMoment φ qStar 1) ^ 2 - 1 - 0)) ∧
    StrictMono (fun L : ℕ ↦
      (L : ℝ) * (diagJacobianMoment φ qStar 2 / (diagJacobianMoment φ qStar 1) ^ 2 - 1 - 0)) ∧
    Tendsto (fun L : ℕ ↦
      (L : ℝ) * (diagJacobianMoment φ qStar 2 / (diagJacobianMoment φ qStar 1) ^ 2 - 1 - 0))
      atTop atTop :=
  deadZone_spectralVariance_pos_and_strictMono hq hτ hdead hμ1 hint2 le_rfl

end Papers.arxiv_2602_05779

end

end
