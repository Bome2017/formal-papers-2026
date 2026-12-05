module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Hofgard, Asaf Cohen, Mathieu
   Laurière, "Operator Learning for Families of Finite-State Mean-Field Games",
   arXiv:2602.13169 (v1), https://arxiv.org/abs/2602.13169v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Norm-Constrained ReLU Neural Networks and Excess-Risk Decomposition

This module formalizes feedforward ReLU neural networks, induced $\ell^\infty$ row-sum weight
norms, essential network algebra APIs (`zeroNetwork`, `ReLUNetwork.scaleOutput`,
`ReLUNetwork.precomposeAffine`, `stackScalarNetworks`, `linearCombineScalarNetworks`), and
empirical/population squared-$L^2$ risk and excess-risk decomposition for `arXiv:2602.13169v1`.

## Main declarations

- `Papers.arxiv_2602_13169.layerDim`, `Papers.arxiv_2602_13169.fold_max_zero_nonneg`,
  `Papers.arxiv_2602_13169.le_fold_max_zero`, `Papers.arxiv_2602_13169.fold_max_zero_le_iff`,
  `Papers.arxiv_2602_13169.fold_max_zero_lt_iff`,
  `Papers.arxiv_2602_13169.ReLUNetwork`: feedforward ReLU network architecture with hidden
  evaluation `ReLUNetwork.evalHidden` and output `ReLUNetwork.eval` / `ReLUNetwork.evalEuclidean`.
- `Papers.arxiv_2602_13169.ReLUNetwork.width`,
  `Papers.arxiv_2602_13169.ReLUNetwork.augRowNorm`,
  `Papers.arxiv_2602_13169.ReLUNetwork.outRowNorm`,
  `Papers.arxiv_2602_13169.ReLUNetwork.weightNormProd`,
  `Papers.arxiv_2602_13169.InNNClass`, `Papers.arxiv_2602_13169.nnClass`: norm-constrained
  ReLU network class $\mathcal{NN}(W, L, K)$ with pointwise $\ell^\infty$ bounds, global Lipschitz
  bounds, `zeroNetwork`, `ReLUNetwork.scaleOutput`, `ReLUNetwork.precomposeAffine`, and
  `stackScalarNetworks`.
- `Papers.arxiv_2602_13169.empiricalLoss`, `Papers.arxiv_2602_13169.empiricalSqLoss`,
  `Papers.arxiv_2602_13169.empiricalSqRisk`, `Papers.arxiv_2602_13169.populationSqRisk`,
  `Papers.arxiv_2602_13169.IsApproxERM`, `Papers.arxiv_2602_13169.clampCoord`,
  `Papers.arxiv_2602_13169.expected_excess_risk_decomposition`: empirical risk minimization and
  expected excess-risk decomposition (both unclipped and coordinatewise clamped).

## Source correspondence

- Section 3 (`Architecture`, `Training method`, Eq. `eq:emp-loss`): `ReLUNetwork`,
  `ReLUNetwork.eval`, `ReLUNetwork.width`, `empiricalLoss`, `empiricalSqLoss`.
- Section 4 (`p({A_j}, {b_j})`, $\mathcal{NN}(W, L, K)$, Eq. `eqn:trained-erm`, expected
  excess-risk inequality): `ReLUNetwork.weightNormProd`, `InNNClass`, `nnClass`, `IsApproxERM`,
  `expected_excess_risk_decomposition`, `expected_excess_risk_decomposition_clamped`.
- Appendix E.2 (`Proof of Corollary 4.3`): `stackScalarNetworks`, `ReLUNetwork.precomposeAffine`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2602_13169

open NeuralNetwork (relu relu_def relu_zero relu_nonneg relu_eq_self_of_nonneg
  relu_eq_zero_of_nonpos relu_mul_of_nonneg)

/-! ### 1. ReLU Activation and Finite $\ell^\infty$ Fold Helpers -/

theorem le_relu (t : ℝ) : t ≤ relu t := by
  rw [relu_def]; exact le_max_left t 0

theorem abs_relu_le (t : ℝ) : |relu t| ≤ |t| := by
  rw [abs_of_nonneg (relu_nonneg t), relu_def]
  exact max_le (le_abs_self t) (abs_nonneg t)

theorem abs_relu_sub_relu_le (s t : ℝ) : |relu s - relu t| ≤ |s - t| := by
  have hle : ∀ a b : ℝ, relu a - relu b ≤ |a - b| := fun a b ↦ by
    cases le_total a 0 with
    | inl ha => rw [relu_eq_zero_of_nonpos ha]; linarith [relu_nonneg b, abs_nonneg (a - b)]
    | inr ha => rw [relu_eq_self_of_nonneg ha]; linarith [le_relu b, le_abs_self (a - b)]
  exact abs_le.mpr ⟨by linarith [hle t s, abs_sub_comm s t], hle s t⟩

theorem lipschitzWith_relu : LipschitzWith 1 relu :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by simpa [Real.dist_eq] using abs_relu_sub_relu_le s t

theorem fold_max_zero_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max 0 f := by
  rw [Finset.le_fold_max]; exact Or.inl le_rfl

theorem le_fold_max_zero {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) :
    f i ≤ Finset.univ.fold max 0 f := by
  rw [Finset.le_fold_max]; exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩

theorem fold_max_zero_le_iff {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ℝ) :
    Finset.univ.fold max 0 f ≤ c ↔ 0 ≤ c ∧ ∀ i : ι, f i ≤ c := by
  simp [Finset.fold_max_le]

theorem fold_max_zero_lt_iff {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ℝ) :
    Finset.univ.fold max 0 f < c ↔ 0 < c ∧ ∀ i : ι, f i < c := by
  simp [Finset.fold_max_lt]

private theorem mul_fold_max_zero_of_nonneg {ι : Type*} (s : Finset ι) {c : ℝ}
    (hc : 0 ≤ c) (f : ι → ℝ) : s.fold max 0 (fun i ↦ c * f i) = c * s.fold max 0 f := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih => simp only [Finset.fold_cons, ih, mul_max_of_nonneg _ _ hc]

/-! ### 2. Feedforward ReLU Neural Networks and Induced Weight Norms -/

/-- Layer dimension profile of a depth-$L$ network with input dimension $k_1$ and hidden widths
$w : \mathrm{Fin}\,L \to \mathbb{N}$. -/
def layerDim (k₁ : ℕ) {L : ℕ} (w : Fin L → ℕ) (j : Fin (L + 1)) : ℕ := Fin.cases k₁ w j

@[simp, grind =] theorem layerDim_zero (k₁ : ℕ) {L : ℕ} (w : Fin L → ℕ) :
    layerDim k₁ w 0 = k₁ := rfl

@[simp, grind =] theorem layerDim_succ (k₁ : ℕ) {L : ℕ} (w : Fin L → ℕ) (j : Fin L) :
    layerDim k₁ w j.succ = w j := rfl

/-- Pure data representation of a fully-connected feedforward ReLU neural network mapping
$\mathbb{R}^{k_1} \to \mathbb{R}^{k_2}$ with $L$ hidden layers. -/
structure ReLUNetwork (k₁ k₂ L : ℕ) where
  /-- Number of neurons in each hidden layer $j \in \{0, \dots, L - 1\}$. -/
  hiddenWidths : Fin L → ℕ
  /-- Weight matrix $A_j$ mapping layer $j$ into hidden layer $j + 1$. -/
  weights : ∀ j : Fin L,
    Matrix (Fin (hiddenWidths j)) (Fin (layerDim k₁ hiddenWidths j.castSucc)) ℝ
  /-- Bias vector $b_j$ at hidden layer $j + 1$. -/
  biases : ∀ j : Fin L, Fin (hiddenWidths j) → ℝ
  /-- Linear output weight matrix $A_L$ mapping the final hidden layer to $\mathbb{R}^{k_2}$. -/
  outWeight : Matrix (Fin k₂) (Fin (layerDim k₁ hiddenWidths (Fin.last L))) ℝ

/-- Recursive hidden-layer evaluation $\phi_j(x) \in \mathbb{R}^{N_j}$ for $0 \le j \le L$. -/
def ReLUNetwork.evalHidden {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L)
    (j : Fin (L + 1)) (x : Fin k₁ → ℝ) : Fin (layerDim k₁ net.hiddenWidths j) → ℝ :=
  Fin.induction x (fun s prev i ↦ relu ((∑ r, net.weights s i r * prev r) + net.biases s i)) j

@[simp, grind =] theorem ReLUNetwork.evalHidden_zero {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L)
    (x : Fin k₁ → ℝ) : net.evalHidden 0 x = x := rfl

@[simp, grind =] theorem ReLUNetwork.evalHidden_succ {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L)
    (j : Fin L) (x : Fin k₁ → ℝ) (i : Fin (net.hiddenWidths j)) :
    net.evalHidden j.succ x i =
      relu ((∑ r, net.weights j i r * net.evalHidden j.castSucc x r) + net.biases j i) := rfl

/-- Full input-output evaluation $\phi(x) = A_L \phi_L(x) \in \mathbb{R}^{k_2}$. -/
def ReLUNetwork.eval {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) (x : Fin k₁ → ℝ) : Fin k₂ → ℝ :=
  net.outWeight.mulVec (net.evalHidden (Fin.last L) x)

theorem ReLUNetwork.eval_def {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) (x : Fin k₁ → ℝ) :
    net.eval x = net.outWeight.mulVec (net.evalHidden (Fin.last L) x) := rfl

@[simp, grind =] theorem ReLUNetwork.eval_apply {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L)
    (x : Fin k₁ → ℝ) (i : Fin k₂) :
    net.eval x i = ∑ r, net.outWeight i r * net.evalHidden (Fin.last L) x r := rfl

/-- Euclidean-space wrapper around `ReLUNetwork.eval`. -/
def ReLUNetwork.evalEuclidean {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L)
    (x : EuclideanSpace ℝ (Fin k₁)) : EuclideanSpace ℝ (Fin k₂) :=
  WithLp.toLp 2 (net.eval (WithLp.ofLp x))

@[simp, grind =] theorem ReLUNetwork.ofLp_evalEuclidean {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L)
    (x : EuclideanSpace ℝ (Fin k₁)) :
    WithLp.ofLp (net.evalEuclidean x) = net.eval (WithLp.ofLp x) := rfl

/-- Dimension equality connecting `net.tailNet`'s layer dimensions to `net`'s shifted layer
dimensions. -/
theorem layerDim_succ_eq (k₁ : ℕ) {L' : ℕ} (w : Fin (L' + 1) → ℕ) (j : Fin (L' + 1)) :
    layerDim (w 0) (fun t ↦ w t.succ) j = layerDim k₁ w j.succ := by
  cases j using Fin.cases <;> rfl

/-- Tail subnetwork obtained by peeling off the first hidden layer of `net`. -/
def ReLUNetwork.tailNet {k₁ k₂ L' : ℕ} (net : ReLUNetwork k₁ k₂ (L' + 1)) :
    ReLUNetwork (net.hiddenWidths 0) k₂ L' where
  hiddenWidths := fun s ↦ net.hiddenWidths s.succ
  weights := fun s i c ↦
    net.weights s.succ i (c.cast (layerDim_succ_eq k₁ net.hiddenWidths s.castSucc))
  biases := fun s ↦ net.biases s.succ
  outWeight := fun r c ↦
    net.outWeight r (c.cast (layerDim_succ_eq k₁ net.hiddenWidths (Fin.last L')))

/-- Zero-hidden-layer output affine map of `net : ReLUNetwork k₁ k₂ 0` packaged as a
`NeuralNetwork.AffineLayer k₁ k₂`. -/
def ReLUNetwork.zeroAffineLayer {k₁ k₂ : ℕ} (net : ReLUNetwork k₁ k₂ 0) :
    NeuralNetwork.AffineLayer k₁ k₂ where
  weight := net.outWeight
  bias := 0

/-- First hidden affine layer of `net : ReLUNetwork k₁ k₂ (L' + 1)` packaged as a
`NeuralNetwork.AffineLayer k₁ (net.hiddenWidths 0)`. -/
def ReLUNetwork.firstAffineLayer {k₁ k₂ L' : ℕ} (net : ReLUNetwork k₁ k₂ (L' + 1)) :
    NeuralNetwork.AffineLayer k₁ (net.hiddenWidths 0) where
  weight := net.weights 0
  bias := net.biases 0

private theorem ReLUNetwork.tailNet_evalHidden {k₁ k₂ L' : ℕ} (net : ReLUNetwork k₁ k₂ (L' + 1))
    (j : Fin (L' + 1)) (x : Fin k₁ → ℝ)
    (i : Fin (layerDim (net.hiddenWidths 0) net.tailNet.hiddenWidths j)) :
    net.tailNet.evalHidden j
        (NeuralNetwork.multidimAct NeuralNetwork.relu (net.firstAffineLayer.eval x)) i =
      net.evalHidden j.succ x (i.cast (layerDim_succ_eq k₁ net.hiddenWidths j)) := by
  induction j using Fin.induction with
  | zero => rfl
  | succ s ih =>
    change relu ((∑ r : Fin (layerDim (net.hiddenWidths 0) net.tailNet.hiddenWidths s.castSucc),
        net.weights s.succ i (r.cast (layerDim_succ_eq k₁ net.hiddenWidths s.castSucc)) *
          net.tailNet.evalHidden s.castSucc _ r) + net.biases s.succ i) =
      relu ((∑ r : Fin (layerDim k₁ net.hiddenWidths s.succ.castSucc),
        net.weights s.succ (i.cast (layerDim_succ_eq k₁ net.hiddenWidths s.succ)) r *
          net.evalHidden s.succ.castSucc x r) + net.biases s.succ i)
    congr 1; congr 1
    let e : Fin (layerDim (net.hiddenWidths 0) net.tailNet.hiddenWidths s.castSucc) ≃
        Fin (layerDim k₁ net.hiddenWidths s.succ.castSucc) :=
      (Fin.castOrderIso (layerDim_succ_eq k₁ net.hiddenWidths s.castSucc)).toEquiv
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ih r]; rfl

/-- Convert `ReLUNetwork k₁ k₂ L` into a canonical `NeuralNetwork.ANNChain k₁ k₂` of length
`L + 1`. -/
def ReLUNetwork.toANNChain : {k₁ k₂ L : ℕ} → ReLUNetwork k₁ k₂ L → NeuralNetwork.ANNChain k₁ k₂
  | _, _, 0, net => NeuralNetwork.ANNChain.single net.zeroAffineLayer
  | _, _, _ + 1, net =>
    NeuralNetwork.ANNChain.cons net.firstAffineLayer net.tailNet.toANNChain

/-- Convert `ReLUNetwork k₁ k₂ L` into a canonical bundled `NeuralNetwork.ANN`. -/
def ReLUNetwork.toANN {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) : NeuralNetwork.ANN :=
  ⟨k₁, k₂, net.toANNChain⟩

@[simp, grind =] theorem ReLUNetwork.toANN_inDim {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) :
    net.toANN.inDim = k₁ := rfl

@[simp, grind =] theorem ReLUNetwork.toANN_outDim {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) :
    net.toANN.outDim = k₂ := rfl

@[simp, grind =] theorem ReLUNetwork.toANN_length {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) :
    net.toANN.length = L + 1 := by
  induction L generalizing k₁ k₂ with
  | zero => rfl
  | succ L' ih =>
    change net.tailNet.toANN.length + 1 = L' + 2
    rw [ih]

/-- Realization equivalence connecting `ReLUNetwork.eval` to `NeuralNetwork.ANNChain.realize`. -/
theorem ReLUNetwork.toANNChain_realize {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) (x : Fin k₁ → ℝ) :
    net.toANNChain.realize NeuralNetwork.relu x = net.eval x := by
  induction L generalizing k₁ k₂ with
  | zero =>
    ext i
    change (net.outWeight.mulVec x + 0) i = net.outWeight.mulVec x i
    simp
  | succ L' ih =>
    change net.tailNet.toANNChain.realize NeuralNetwork.relu
        (NeuralNetwork.multidimAct NeuralNetwork.relu (net.firstAffineLayer.eval x)) =
      net.eval x
    rw [ih]
    ext r
    simp only [ReLUNetwork.eval_apply]
    let e : Fin (layerDim (net.hiddenWidths 0) net.tailNet.hiddenWidths (Fin.last L')) ≃
        Fin (layerDim k₁ net.hiddenWidths (Fin.last (L' + 1))) :=
      (Fin.castOrderIso (layerDim_succ_eq k₁ net.hiddenWidths (Fin.last L'))).toEquiv
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [net.tailNet_evalHidden (Fin.last L') x c]; rfl

/-- Realization equivalence connecting `ReLUNetwork.eval` to the canonical `NeuralNetwork.ANN`
carrier in `PaperLib.NumericalAnalysis.NeuralNetwork`. -/
theorem ReLUNetwork.toANN_realize {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) (x : Fin k₁ → ℝ) :
    net.toANN.realize NeuralNetwork.relu x = net.eval x :=
  net.toANNChain_realize x





/-- Maximum hidden-layer width $W = \max_{0 \le j < L} N_{j + 1}$ of a ReLU network. -/
def ReLUNetwork.width {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) : ℕ :=
  Finset.univ.sup net.hiddenWidths

theorem ReLUNetwork.width_def {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) :
    net.width = Finset.univ.sup net.hiddenWidths := rfl

/-- Induced $\ell^\infty$ row-sum norm $\|(A_j, b_j)\|_\infty$ at hidden layer $j$. -/
def ReLUNetwork.augRowNorm {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) (j : Fin L) : ℝ :=
  Finset.univ.fold max 0 (fun i ↦ (∑ r, |net.weights j i r|) + |net.biases j i|)

theorem ReLUNetwork.augRowNorm_def {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) (j : Fin L) :
    net.augRowNorm j =
      Finset.univ.fold max 0 (fun i ↦ (∑ r, |net.weights j i r|) + |net.biases j i|) := rfl

@[simp] theorem ReLUNetwork.augRowNorm_nonneg {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L)
    (j : Fin L) : 0 ≤ net.augRowNorm j := fold_max_zero_nonneg _ _

/-- Induced $\ell^\infty$ row-sum operator norm $\|A_L\|_\infty$ of the output matrix. -/
def ReLUNetwork.outRowNorm {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) : ℝ :=
  Finset.univ.fold max 0 (fun i ↦ ∑ r, |net.outWeight i r|)

theorem ReLUNetwork.outRowNorm_def {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) :
    net.outRowNorm = Finset.univ.fold max 0 (fun i ↦ ∑ r, |net.outWeight i r|) := rfl

@[simp] theorem ReLUNetwork.outRowNorm_nonneg {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) :
    0 ≤ net.outRowNorm := fold_max_zero_nonneg _ _

/-- Total multiplicative weight norm bound
$p(\{A_j\}, \{b_j\}) = \|A_L\|_\infty \prod_{j = 0}^{L - 1} \max(\|(A_j, b_j)\|_\infty, 1)$. -/
def ReLUNetwork.weightNormProd {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) : ℝ :=
  net.outRowNorm * ∏ j : Fin L, max (net.augRowNorm j) 1

theorem ReLUNetwork.weightNormProd_def {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) :
    net.weightNormProd = net.outRowNorm * ∏ j : Fin L, max (net.augRowNorm j) 1 := rfl

@[simp] theorem ReLUNetwork.weightNormProd_nonneg {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) :
    0 ≤ net.weightNormProd :=
  mul_nonneg net.outRowNorm_nonneg
    (Finset.prod_nonneg fun j _ ↦ le_trans zero_le_one (le_max_right (net.augRowNorm j) 1))

/-- Membership predicate for the norm-constrained class $\mathcal{NN}(W, L, K)$. -/
def InNNClass {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) (W : ℕ) (K : ℝ) : Prop :=
  net.width ≤ W ∧ net.weightNormProd ≤ K

theorem inNNClass_def {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) (W : ℕ) (K : ℝ) :
    InNNClass net W K ↔ net.width ≤ W ∧ net.weightNormProd ≤ K := Iff.rfl

/-- Set of depth-$L$ ReLU networks $\mathbb{R}^{k_1} \to \mathbb{R}^{k_2}$ in
$\mathcal{NN}(W, L, K)$. -/
def nnClass (k₁ k₂ W L : ℕ) (K : ℝ) : Set (ReLUNetwork k₁ k₂ L) := {net | InNNClass net W K}

@[simp, grind =] theorem mem_nnClass_iff {k₁ k₂ W L : ℕ} {K : ℝ} {net : ReLUNetwork k₁ k₂ L} :
    net ∈ nnClass k₁ k₂ W L K ↔ InNNClass net W K := Iff.rfl

/-! ### 3. Essential Network Algebra APIs -/

private def prefixLayerProd {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) (j : Fin (L + 1)) : ℝ :=
  ∏ s ∈ Finset.univ.filter (fun s : Fin L ↦ s.castSucc < j), max (net.augRowNorm s) 1

private theorem one_le_prefixLayerProd {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L)
    (j : Fin (L + 1)) : 1 ≤ prefixLayerProd net j :=
  Finset.one_le_prod₀ fun s _ ↦ le_max_right (net.augRowNorm s) 1

private theorem prefixLayerProd_zero {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) :
    prefixLayerProd net 0 = 1 := by
  have h : Finset.univ.filter (fun s : Fin L ↦ s.castSucc < (0 : Fin (L + 1))) = ∅ := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_lt]; exact Fin.zero_le _
  rw [prefixLayerProd, h, Finset.prod_empty]

private theorem prefixLayerProd_succ {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) (j : Fin L) :
    prefixLayerProd net j.succ = max (net.augRowNorm j) 1 * prefixLayerProd net j.castSucc := by
  have hset : Finset.univ.filter (fun s : Fin L ↦ s.castSucc < j.succ) =
      insert j (Finset.univ.filter (fun s : Fin L ↦ s.castSucc < j.castSucc)) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
  have hj : j ∉ Finset.univ.filter (fun s : Fin L ↦ s.castSucc < j.castSucc) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact le_rfl
  rw [prefixLayerProd, hset, Finset.prod_insert hj, ← prefixLayerProd]

private theorem prefixLayerProd_last {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) :
    prefixLayerProd net (Fin.last L) = ∏ s : Fin L, max (net.augRowNorm s) 1 := by
  have h : Finset.univ.filter (fun s : Fin L ↦ s.castSucc < Fin.last L) = Finset.univ := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.lt_def,
      Fin.val_castSucc, Fin.val_last]; exact s.isLt
  rw [prefixLayerProd, h]

/-- Hidden-layer pointwise $\ell^\infty$ bound in terms of the prefix weight-norm product. -/
theorem ReLUNetwork.abs_evalHidden_le {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L)
    (j : Fin (L + 1)) (x : Fin k₁ → ℝ) (i : Fin (layerDim k₁ net.hiddenWidths j)) :
    |net.evalHidden j x i| ≤
      (∏ s ∈ Finset.univ.filter (fun s : Fin L ↦ s.castSucc < j), max (net.augRowNorm s) 1) *
        max (Finset.univ.fold max 0 (fun r ↦ |x r|)) 1 := by
  change |net.evalHidden j x i| ≤
    prefixLayerProd net j * max (Finset.univ.fold max 0 (fun r ↦ |x r|)) 1
  set Mx : ℝ := max (Finset.univ.fold max 0 (fun r ↦ |x r|)) 1
  have hMx : 1 ≤ Mx := le_max_right _ 1
  induction j using Fin.induction with
  | zero =>
    rw [evalHidden_zero, prefixLayerProd_zero, one_mul]
    exact le_trans (le_fold_max_zero (fun r ↦ |x r|) i) (le_max_left _ 1)
  | succ s ih =>
    change |net.evalHidden s.succ x i| ≤ prefixLayerProd net s.succ * Mx
    have heval : net.evalHidden s.succ x i =
        relu ((∑ r, net.weights s i r * net.evalHidden s.castSucc x r) + net.biases s i) := rfl
    rw [heval, prefixLayerProd_succ]
    set Ps : ℝ := prefixLayerProd net s.castSucc
    have hPM : 1 ≤ Ps * Mx := one_le_mul_of_one_le_of_one_le (one_le_prefixLayerProd net _) hMx
    have hPM0 : 0 ≤ Ps * Mx := le_trans zero_le_one hPM
    calc |relu ((∑ r, net.weights s i r * net.evalHidden s.castSucc x r) + net.biases s i)|
        ≤ |(∑ r, net.weights s i r * net.evalHidden s.castSucc x r) + net.biases s i| :=
          abs_relu_le _
      _ ≤ (∑ r, |net.weights s i r| * |net.evalHidden s.castSucc x r|) + |net.biases s i| :=
          (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun r _ ↦ abs_mul _ _)) le_rfl)
      _ ≤ (∑ r, |net.weights s i r| * (Ps * Mx)) + |net.biases s i| * (Ps * Mx) :=
          add_le_add (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (ih r) (abs_nonneg _))
            (le_mul_of_one_le_right (abs_nonneg _) hPM)
      _ = ((∑ r, |net.weights s i r|) + |net.biases s i|) * (Ps * Mx) := by
          rw [← Finset.sum_mul, add_mul]
      _ ≤ net.augRowNorm s * (Ps * Mx) := mul_le_mul_of_nonneg_right
          (le_fold_max_zero (fun q ↦ (∑ r, |net.weights s q r|) + |net.biases s q|) i) hPM0
      _ ≤ max (net.augRowNorm s) 1 * Ps * Mx := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ 1) hPM0

/-- Pointwise $\ell^\infty$ bound for a ReLU network on $\mathbb{R}^{k_1}$. -/
theorem ReLUNetwork.abs_eval_le {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L)
    (x : Fin k₁ → ℝ) (i : Fin k₂) :
    |net.eval x i| ≤
      net.weightNormProd * max (Finset.univ.fold max 0 (fun r ↦ |x r|)) 1 := by
  set Mx : ℝ := max (Finset.univ.fold max 0 (fun r ↦ |x r|)) 1
  set P : ℝ := ∏ s : Fin L, max (net.augRowNorm s) 1
  have hP0 : 0 ≤ P :=
    Finset.prod_nonneg fun s _ ↦ le_trans zero_le_one (le_max_right (net.augRowNorm s) 1)
  have hMx0 : 0 ≤ Mx := le_trans zero_le_one (le_max_right _ 1)
  calc |net.eval x i|
      = |∑ r, net.outWeight i r * net.evalHidden (Fin.last L) x r| := rfl
    _ ≤ ∑ r, |net.outWeight i r| * |net.evalHidden (Fin.last L) x r| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ abs_mul _ _)
    _ ≤ ∑ r, |net.outWeight i r| * (P * Mx) := by
        refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simpa [P, Mx, prefixLayerProd_last] using net.abs_evalHidden_le (Fin.last L) x r
    _ = (∑ r, |net.outWeight i r|) * (P * Mx) := (Finset.sum_mul _ _ _).symm
    _ ≤ net.outRowNorm * (P * Mx) := mul_le_mul_of_nonneg_right
        (le_fold_max_zero (fun q ↦ ∑ r, |net.outWeight q r|) i) (mul_nonneg hP0 hMx0)
    _ = net.weightNormProd * Mx := by rw [weightNormProd, ← mul_assoc]

/-- On inputs with $\|x\|_\infty \le 1$, every output coordinate satisfies
$|\phi(x)_i| \le p(\{A_j\}, \{b_j\})$. -/
theorem ReLUNetwork.abs_eval_le_weightNormProd_of_abs_le_one {k₁ k₂ L : ℕ}
    (net : ReLUNetwork k₁ k₂ L) {x : Fin k₁ → ℝ} (hx : ∀ r, |x r| ≤ 1) (i : Fin k₂) :
    |net.eval x i| ≤ net.weightNormProd := by
  have hfold : Finset.univ.fold max 0 (fun r ↦ |x r|) ≤ 1 :=
    (fold_max_zero_le_iff _ 1).mpr ⟨zero_le_one, hx⟩
  simpa [max_eq_right hfold] using net.abs_eval_le x i

/-- Global hidden-layer $\ell^\infty$ Lipschitz estimate in terms of the prefix norm product. -/
theorem ReLUNetwork.abs_evalHidden_sub_le {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L)
    (j : Fin (L + 1)) (x y : Fin k₁ → ℝ) (i : Fin (layerDim k₁ net.hiddenWidths j)) :
    |net.evalHidden j x i - net.evalHidden j y i| ≤
      (∏ s ∈ Finset.univ.filter (fun s : Fin L ↦ s.castSucc < j), max (net.augRowNorm s) 1) *
        Finset.univ.fold max 0 (fun r ↦ |x r - y r|) := by
  change |net.evalHidden j x i - net.evalHidden j y i| ≤
    prefixLayerProd net j * Finset.univ.fold max 0 (fun r ↦ |x r - y r|)
  set D : ℝ := Finset.univ.fold max 0 (fun r ↦ |x r - y r|)
  have hD0 : 0 ≤ D := fold_max_zero_nonneg _ _
  induction j using Fin.induction with
  | zero =>
    rw [evalHidden_zero, evalHidden_zero, prefixLayerProd_zero, one_mul]
    exact le_fold_max_zero (fun r ↦ |x r - y r|) i
  | succ s ih =>
    change |net.evalHidden s.succ x i - net.evalHidden s.succ y i| ≤ prefixLayerProd net s.succ * D
    have hx : net.evalHidden s.succ x i =
        relu ((∑ r, net.weights s i r * net.evalHidden s.castSucc x r) + net.biases s i) := rfl
    have hy : net.evalHidden s.succ y i =
        relu ((∑ r, net.weights s i r * net.evalHidden s.castSucc y r) + net.biases s i) := rfl
    rw [hx, hy, prefixLayerProd_succ]
    set Ps : ℝ := prefixLayerProd net s.castSucc
    have hPD0 : 0 ≤ Ps * D := mul_nonneg (le_trans zero_le_one (one_le_prefixLayerProd net _)) hD0
    have hsub :
        ((∑ r, net.weights s i r * net.evalHidden s.castSucc x r) + net.biases s i) -
          ((∑ r, net.weights s i r * net.evalHidden s.castSucc y r) + net.biases s i) =
          ∑ r, net.weights s i r *
            (net.evalHidden s.castSucc x r - net.evalHidden s.castSucc y r) := by
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ (mul_sub _ _ _).symm
    calc |relu ((∑ r, net.weights s i r * net.evalHidden s.castSucc x r) + net.biases s i) -
          relu ((∑ r, net.weights s i r * net.evalHidden s.castSucc y r) + net.biases s i)|
        ≤ |∑ r, net.weights s i r *
            (net.evalHidden s.castSucc x r - net.evalHidden s.castSucc y r)| := by
          simpa [hsub] using abs_relu_sub_relu_le
            ((∑ r, net.weights s i r * net.evalHidden s.castSucc x r) + net.biases s i)
            ((∑ r, net.weights s i r * net.evalHidden s.castSucc y r) + net.biases s i)
      _ ≤ ∑ r, |net.weights s i r| *
            |net.evalHidden s.castSucc x r - net.evalHidden s.castSucc y r| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ abs_mul _ _)
      _ ≤ ∑ r, |net.weights s i r| * (Ps * D) :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (ih r) (abs_nonneg _)
      _ = (∑ r, |net.weights s i r|) * (Ps * D) := (Finset.sum_mul _ _ _).symm
      _ ≤ ((∑ r, |net.weights s i r|) + |net.biases s i|) * (Ps * D) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hPD0
      _ ≤ net.augRowNorm s * (Ps * D) := mul_le_mul_of_nonneg_right
          (le_fold_max_zero (fun q ↦ (∑ r, |net.weights s q r|) + |net.biases s q|) i) hPD0
      _ ≤ max (net.augRowNorm s) 1 * Ps * D := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ 1) hPD0

/-- Global $\ell^\infty$ Lipschitz bound for a ReLU neural network. -/
theorem ReLUNetwork.abs_eval_sub_le {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L)
    (x y : Fin k₁ → ℝ) (i : Fin k₂) :
    |net.eval x i - net.eval y i| ≤
      net.weightNormProd * Finset.univ.fold max 0 (fun r ↦ |x r - y r|) := by
  set D : ℝ := Finset.univ.fold max 0 (fun r ↦ |x r - y r|)
  set P : ℝ := ∏ s : Fin L, max (net.augRowNorm s) 1
  have hP0 : 0 ≤ P :=
    Finset.prod_nonneg fun s _ ↦ le_trans zero_le_one (le_max_right (net.augRowNorm s) 1)
  have hD0 : 0 ≤ D := fold_max_zero_nonneg _ _
  have hsub : net.eval x i - net.eval y i = ∑ r, net.outWeight i r *
      (net.evalHidden (Fin.last L) x r - net.evalHidden (Fin.last L) y r) := by
    simp only [eval_apply, ← Finset.sum_sub_distrib, mul_sub]
  calc |net.eval x i - net.eval y i|
      = |∑ r, net.outWeight i r *
          (net.evalHidden (Fin.last L) x r - net.evalHidden (Fin.last L) y r)| := by rw [hsub]
    _ ≤ ∑ r, |net.outWeight i r| *
          |net.evalHidden (Fin.last L) x r - net.evalHidden (Fin.last L) y r| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ abs_mul _ _)
    _ ≤ ∑ r, |net.outWeight i r| * (P * D) := by
        refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simpa [P, D, prefixLayerProd_last] using net.abs_evalHidden_sub_le (Fin.last L) x y r
    _ = (∑ r, |net.outWeight i r|) * (P * D) := (Finset.sum_mul _ _ _).symm
    _ ≤ net.outRowNorm * (P * D) := mul_le_mul_of_nonneg_right
        (le_fold_max_zero (fun q ↦ ∑ r, |net.outWeight q r|) i) (mul_nonneg hP0 hD0)
    _ = net.weightNormProd * D := by rw [weightNormProd, ← mul_assoc]

theorem ReLUNetwork.continuous_eval {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) :
    Continuous net.eval := by
  have hcont_relu : Continuous relu := lipschitzWith_relu.continuous
  have hhidden : ∀ j : Fin (L + 1), Continuous (net.evalHidden j) := by
    intro j
    induction j using Fin.induction with
    | zero => exact continuous_id
    | succ s ih =>
      refine continuous_pi fun i ↦ hcont_relu.comp (Continuous.add ?_ continuous_const)
      exact continuous_finsetSum Finset.univ fun r _ ↦
        continuous_const.mul ((continuous_apply r).comp ih)
  refine continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun r _ ↦
    continuous_const.mul ((continuous_apply r).comp (hhidden (Fin.last L)))

theorem ReLUNetwork.continuous_evalEuclidean {k₁ k₂ L : ℕ} (net : ReLUNetwork k₁ k₂ L) :
    Continuous net.evalEuclidean :=
  (PiLp.continuous_toLp 2 _).comp (net.continuous_eval.comp (PiLp.continuous_ofLp 2 _))

/-- Zero ReLU neural network of depth $L$ with all hidden widths $0$ and zero output weights. -/
def zeroNetwork (k₁ k₂ L : ℕ) : ReLUNetwork k₁ k₂ L where
  hiddenWidths := fun _ ↦ 0
  weights := fun _ ↦ 0
  biases := fun _ ↦ 0
  outWeight := 0

@[simp, grind =] theorem zeroNetwork_eval {k₁ k₂ L : ℕ} (x : Fin k₁ → ℝ) :
    (zeroNetwork k₁ k₂ L).eval x = 0 := by ext i; simp [ReLUNetwork.eval_apply, zeroNetwork]

@[simp, grind =] theorem zeroNetwork_evalEuclidean {k₁ k₂ L : ℕ}
    (x : EuclideanSpace ℝ (Fin k₁)) : (zeroNetwork k₁ k₂ L).evalEuclidean x = 0 := by
  ext i; simp [ReLUNetwork.evalEuclidean]

@[simp, grind =] theorem zeroNetwork_width (k₁ k₂ L : ℕ) : (zeroNetwork k₁ k₂ L).width = 0 := by
  simp [ReLUNetwork.width, zeroNetwork]

@[simp, grind =] theorem zeroNetwork_augRowNorm (k₁ k₂ L : ℕ) (j : Fin L) :
    (zeroNetwork k₁ k₂ L).augRowNorm j = 0 := by
  refine le_antisymm ?_ (fold_max_zero_nonneg _ _)
  exact (fold_max_zero_le_iff _ 0).mpr ⟨le_rfl, fun i ↦ Fin.elim0 i⟩

@[simp, grind =] theorem zeroNetwork_outRowNorm (k₁ k₂ L : ℕ) :
    (zeroNetwork k₁ k₂ L).outRowNorm = 0 := by
  refine le_antisymm ?_ (fold_max_zero_nonneg _ _)
  exact (fold_max_zero_le_iff _ 0).mpr ⟨le_rfl, fun _ ↦ by simp [zeroNetwork]⟩

@[simp, grind =] theorem zeroNetwork_weightNormProd (k₁ k₂ L : ℕ) :
    (zeroNetwork k₁ k₂ L).weightNormProd = 0 := by simp [ReLUNetwork.weightNormProd]

theorem zeroNetwork_inNNClass (k₁ k₂ L W : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    InNNClass (zeroNetwork k₁ k₂ L) W K := ⟨by simp, by simpa using hK⟩

theorem nnClass_nonempty (k₁ k₂ W L : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    (nnClass k₁ k₂ W L K).Nonempty := ⟨zeroNetwork k₁ k₂ L, zeroNetwork_inNNClass k₁ k₂ L W hK⟩

/-- Scalar multiplication of a ReLU network at its linear output layer. -/
def ReLUNetwork.scaleOutput {k₁ k₂ L : ℕ} (c : ℝ) (net : ReLUNetwork k₁ k₂ L) :
    ReLUNetwork k₁ k₂ L where
  hiddenWidths := net.hiddenWidths
  weights := net.weights
  biases := net.biases
  outWeight := c • net.outWeight

@[simp, grind =] theorem ReLUNetwork.scaleOutput_eval {k₁ k₂ L : ℕ} (c : ℝ)
    (net : ReLUNetwork k₁ k₂ L) (x : Fin k₁ → ℝ) : (net.scaleOutput c).eval x = c • net.eval x := by
  have hhidden : ∀ j : Fin (L + 1), (net.scaleOutput c).evalHidden j x = net.evalHidden j x := by
    intro j
    induction j using Fin.induction with
    | zero => rfl
    | succ s ih =>
      ext q
      change relu ((∑ r, net.weights s q r * (net.scaleOutput c).evalHidden s.castSucc x r) +
          net.biases s q) =
        relu ((∑ r, net.weights s q r * net.evalHidden s.castSucc x r) + net.biases s q)
      rw [ih]
  ext i
  change ∑ r, (c • net.outWeight) i r * (net.scaleOutput c).evalHidden (Fin.last L) x r =
    c * ∑ r, net.outWeight i r * net.evalHidden (Fin.last L) x r
  rw [hhidden (Fin.last L), Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]

@[simp, grind =] theorem ReLUNetwork.scaleOutput_width {k₁ k₂ L : ℕ} (c : ℝ)
    (net : ReLUNetwork k₁ k₂ L) : (net.scaleOutput c).width = net.width := rfl

@[simp, grind =] theorem ReLUNetwork.scaleOutput_augRowNorm {k₁ k₂ L : ℕ} (c : ℝ)
    (net : ReLUNetwork k₁ k₂ L) (j : Fin L) : (net.scaleOutput c).augRowNorm j = net.augRowNorm j :=
  rfl

@[simp, grind =] theorem ReLUNetwork.scaleOutput_outRowNorm {k₁ k₂ L : ℕ} (c : ℝ)
    (net : ReLUNetwork k₁ k₂ L) : (net.scaleOutput c).outRowNorm = |c| * net.outRowNorm := by
  simp only [outRowNorm, scaleOutput, Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
  exact mul_fold_max_zero_of_nonneg Finset.univ (abs_nonneg c) _

@[simp, grind =] theorem ReLUNetwork.scaleOutput_weightNormProd {k₁ k₂ L : ℕ} (c : ℝ)
    (net : ReLUNetwork k₁ k₂ L) :
    (net.scaleOutput c).weightNormProd = |c| * net.weightNormProd := by
  simp [weightNormProd, mul_assoc]

/-- Induced $\ell^\infty$ row-sum norm $\|(M, v)\|_\infty$ of an affine input map
$x \mapsto M x + v$. -/
def augMatrixNorm {k₁ k₀ : ℕ} (M : Matrix (Fin k₁) (Fin k₀) ℝ) (v : Fin k₁ → ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun r ↦ (∑ s, |M r s|) + |v r|)

theorem augMatrixNorm_def {k₁ k₀ : ℕ} (M : Matrix (Fin k₁) (Fin k₀) ℝ) (v : Fin k₁ → ℝ) :
    augMatrixNorm M v = Finset.univ.fold max 0 (fun r ↦ (∑ s, |M r s|) + |v r|) := rfl

@[simp] theorem augMatrixNorm_nonneg {k₁ k₀ : ℕ} (M : Matrix (Fin k₁) (Fin k₀) ℝ)
    (v : Fin k₁ → ℝ) : 0 ≤ augMatrixNorm M v := fold_max_zero_nonneg _ _

/-- Pre-composition of a depth-$(L' + 1)$ ReLU network with an affine input transformation
$x \mapsto M x + v$, absorbed into the first hidden layer. -/
def ReLUNetwork.precomposeAffine {k₀ k₁ k₂ L' : ℕ} (net : ReLUNetwork k₁ k₂ (L' + 1))
    (M : Matrix (Fin k₁) (Fin k₀) ℝ) (v : Fin k₁ → ℝ) : ReLUNetwork k₀ k₂ (L' + 1) where
  hiddenWidths := net.hiddenWidths
  weights := Fin.cases (fun i s ↦ ∑ r : Fin k₁, net.weights 0 i r * M r s)
    (fun s ↦ net.weights s.succ)
  biases := Fin.cases (fun i ↦ (∑ r : Fin k₁, net.weights 0 i r * v r) + net.biases 0 i)
    (fun s ↦ net.biases s.succ)
  outWeight := net.outWeight

theorem ReLUNetwork.precomposeAffine_evalHidden_succ {k₀ k₁ k₂ L' : ℕ}
    (net : ReLUNetwork k₁ k₂ (L' + 1)) (M : Matrix (Fin k₁) (Fin k₀) ℝ) (v : Fin k₁ → ℝ)
    (j : Fin (L' + 1)) (x : Fin k₀ → ℝ) :
    (net.precomposeAffine M v).evalHidden j.succ x =
      net.evalHidden j.succ (M.mulVec x + v) := by
  induction j using Fin.induction with
  | zero =>
    ext i
    change relu ((∑ s : Fin k₀, (∑ r : Fin k₁, net.weights 0 i r * M r s) * x s) +
        ((∑ r : Fin k₁, net.weights 0 i r * v r) + net.biases 0 i)) =
      relu ((∑ r : Fin k₁, net.weights 0 i r * (M.mulVec x + v) r) + net.biases 0 i)
    congr 1
    have hsum : ∑ s : Fin k₀, (∑ r : Fin k₁, net.weights 0 i r * M r s) * x s =
        ∑ r : Fin k₁, net.weights 0 i r * ∑ s : Fin k₀, M r s * x s := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hsum]; simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ (mul_add _ _ _).symm
  | succ s ih =>
    ext i
    change relu ((∑ r : Fin (net.hiddenWidths s.castSucc),
          net.weights s.succ i r *
            (net.precomposeAffine M v).evalHidden (Fin.castSucc s).succ x r) +
        net.biases s.succ i) =
      relu ((∑ r : Fin (net.hiddenWidths s.castSucc),
          net.weights s.succ i r *
            net.evalHidden (Fin.castSucc s).succ (M.mulVec x + v) r) +
        net.biases s.succ i)
    rw [ih]

@[simp, grind =] theorem ReLUNetwork.precomposeAffine_eval {k₀ k₁ k₂ L' : ℕ}
    (net : ReLUNetwork k₁ k₂ (L' + 1)) (M : Matrix (Fin k₁) (Fin k₀) ℝ) (v : Fin k₁ → ℝ)
    (x : Fin k₀ → ℝ) : (net.precomposeAffine M v).eval x = net.eval (M.mulVec x + v) := by
  change (net.precomposeAffine M v).outWeight.mulVec
      ((net.precomposeAffine M v).evalHidden (Fin.last L').succ x) =
    net.outWeight.mulVec (net.evalHidden (Fin.last L').succ (M.mulVec x + v))
  rw [precomposeAffine_evalHidden_succ]; rfl

@[simp, grind =] theorem ReLUNetwork.precomposeAffine_width {k₀ k₁ k₂ L' : ℕ}
    (net : ReLUNetwork k₁ k₂ (L' + 1)) (M : Matrix (Fin k₁) (Fin k₀) ℝ) (v : Fin k₁ → ℝ) :
    (net.precomposeAffine M v).width = net.width := rfl

theorem ReLUNetwork.precomposeAffine_augRowNorm_zero {k₀ k₁ k₂ L' : ℕ}
    (net : ReLUNetwork k₁ k₂ (L' + 1)) (M : Matrix (Fin k₁) (Fin k₀) ℝ) (v : Fin k₁ → ℝ) :
    (net.precomposeAffine M v).augRowNorm 0 ≤
      net.augRowNorm 0 * max (augMatrixNorm M v) 1 := by
  set B : ℝ := max (augMatrixNorm M v) 1
  have hB1 : 1 ≤ B := le_max_right _ 1
  have hB0 : 0 ≤ B := le_trans zero_le_one hB1
  rw [augRowNorm]
  refine (fold_max_zero_le_iff _ _).mpr ⟨mul_nonneg (net.augRowNorm_nonneg 0) hB0, fun i ↦ ?_⟩
  dsimp only [precomposeAffine, Fin.cases_zero]
  have h1 : ∑ s : Fin k₀, |∑ r : Fin k₁, net.weights 0 i r * M r s| ≤
      ∑ r : Fin k₁, |net.weights 0 i r| * ∑ s : Fin k₀, |M r s| := by
    calc ∑ s, |∑ r, net.weights 0 i r * M r s|
        ≤ ∑ s, ∑ r, |net.weights 0 i r| * |M r s| := Finset.sum_le_sum fun s _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ abs_mul _ _)
      _ = ∑ r, |net.weights 0 i r| * ∑ s, |M r s| := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
  have h2 : |(∑ r : Fin k₁, net.weights 0 i r * v r) + net.biases 0 i| ≤
      (∑ r : Fin k₁, |net.weights 0 i r| * |v r|) + |net.biases 0 i| :=
    (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun r _ ↦ abs_mul _ _)) le_rfl)
  calc (∑ s, |∑ r, net.weights 0 i r * M r s|) + |(∑ r, net.weights 0 i r * v r) + net.biases 0 i|
      ≤ (∑ r, |net.weights 0 i r| * ∑ s, |M r s|) +
          ((∑ r, |net.weights 0 i r| * |v r|) + |net.biases 0 i|) := add_le_add h1 h2
    _ = (∑ r, |net.weights 0 i r| * ((∑ s, |M r s|) + |v r|)) + |net.biases 0 i| := by
        rw [← add_assoc, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun r _ ↦ (mul_add _ _ _).symm
    _ ≤ (∑ r, |net.weights 0 i r| * B) + |net.biases 0 i| * B := add_le_add
        (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
          (le_trans (le_fold_max_zero (fun r' ↦ (∑ s, |M r' s|) + |v r'|) r) (le_max_left _ 1))
          (abs_nonneg _))
        (le_mul_of_one_le_right (abs_nonneg _) hB1)
    _ = ((∑ r, |net.weights 0 i r|) + |net.biases 0 i|) * B := by rw [← Finset.sum_mul, add_mul]
    _ ≤ net.augRowNorm 0 * B := mul_le_mul_of_nonneg_right
        (le_fold_max_zero (fun q ↦ (∑ r, |net.weights 0 q r|) + |net.biases 0 q|) i) hB0

@[simp, grind =] theorem ReLUNetwork.precomposeAffine_augRowNorm_succ {k₀ k₁ k₂ L' : ℕ}
    (net : ReLUNetwork k₁ k₂ (L' + 1)) (M : Matrix (Fin k₁) (Fin k₀) ℝ) (v : Fin k₁ → ℝ)
    (s : Fin L') : (net.precomposeAffine M v).augRowNorm s.succ = net.augRowNorm s.succ := rfl

@[simp, grind =] theorem ReLUNetwork.precomposeAffine_outRowNorm {k₀ k₁ k₂ L' : ℕ}
    (net : ReLUNetwork k₁ k₂ (L' + 1)) (M : Matrix (Fin k₁) (Fin k₀) ℝ) (v : Fin k₁ → ℝ) :
    (net.precomposeAffine M v).outRowNorm = net.outRowNorm := rfl

theorem ReLUNetwork.precomposeAffine_weightNormProd_le {k₀ k₁ k₂ L' : ℕ}
    (net : ReLUNetwork k₁ k₂ (L' + 1)) (M : Matrix (Fin k₁) (Fin k₀) ℝ) (v : Fin k₁ → ℝ) :
    (net.precomposeAffine M v).weightNormProd ≤
      net.weightNormProd * max (augMatrixNorm M v) 1 := by
  set B : ℝ := max (augMatrixNorm M v) 1
  have hB1 : 1 ≤ B := le_max_right _ 1
  have hmax0 : max ((net.precomposeAffine M v).augRowNorm 0) 1 ≤ max (net.augRowNorm 0) 1 * B :=
    max_le ((net.precomposeAffine_augRowNorm_zero M v).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ 1) (le_trans zero_le_one hB1))) (one_le_mul_of_one_le_of_one_le
        (le_max_right _ 1) hB1)
  rw [weightNormProd, weightNormProd, precomposeAffine_outRowNorm, Fin.prod_univ_succ,
    Fin.prod_univ_succ]
  simp only [precomposeAffine_augRowNorm_succ]
  have htail : 0 ≤ ∏ s : Fin L', max (net.augRowNorm s.succ) 1 :=
    Finset.prod_nonneg fun s _ ↦ le_trans zero_le_one (le_max_right _ 1)
  calc net.outRowNorm * (max ((net.precomposeAffine M v).augRowNorm 0) 1 *
          ∏ s : Fin L', max (net.augRowNorm s.succ) 1)
      ≤ net.outRowNorm * ((max (net.augRowNorm 0) 1 * B) *
          ∏ s : Fin L', max (net.augRowNorm s.succ) 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmax0 htail) net.outRowNorm_nonneg
    _ = net.outRowNorm * (max (net.augRowNorm 0) 1 *
          ∏ s : Fin L', max (net.augRowNorm s.succ) 1) * B := by ring

/-- Equivalence flattening a dependent sigma of `Fin (w r)` into `Fin (∑ r, w r)`. -/
def sigmaWidthEquiv {ι : Type*} [Fintype ι] (w : ι → ℕ) :
    (Σ r : ι, Fin (w r)) ≃ Fin (∑ r : ι, w r) := Fintype.equivOfCardEq (by simp)

private theorem sum_sigmaWidthEquiv_dite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (r : ι) (g : Fin (w r) → ℝ) :
    (∑ col : Fin (∑ r' : ι, w r'),
        if h : ((sigmaWidthEquiv w).symm col).1 = r then
          g (h ▸ ((sigmaWidthEquiv w).symm col).2) else 0) =
      ∑ q : Fin (w r), g q := by
  let e := sigmaWidthEquiv w
  rw [← e.sum_comp, Fintype.sum_sigma]
  rw [Finset.sum_eq_single r]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    change (if h : (e.symm (e ⟨r, q⟩)).1 = r then g (h ▸ (e.symm (e ⟨r, q⟩)).2) else 0) = g q
    have he : e.symm (e ⟨r, q⟩) = ⟨r, q⟩ := e.symm_apply_apply _
    generalize e.symm (e ⟨r, q⟩) = p at he
    cases he; simp
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    change (if h : (e.symm (e ⟨r', q⟩)).1 = r then g (h ▸ (e.symm (e ⟨r', q⟩)).2) else 0) = 0
    rw [e.symm_apply_apply]
    exact dite_eq_right hr'
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- Block-diagonal hidden weight matrices obtained by placing scalar subnetworks in parallel. -/
def blockStackHiddenWeights {ι : Type*} [Fintype ι] [DecidableEq ι] {k₁ L' : ℕ}
    (nets : ι → ReLUNetwork k₁ 1 (L' + 1)) (j : Fin (L' + 1)) :
    Matrix (Fin (∑ r : ι, (nets r).hiddenWidths j))
      (Fin (layerDim k₁ (fun s ↦ ∑ r : ι, (nets r).hiddenWidths s) j.castSucc)) ℝ :=
  Fin.cases
    (fun row col ↦
      let p := (sigmaWidthEquiv (fun r ↦ (nets r).hiddenWidths 0)).symm row
      (nets p.1).weights 0 p.2 col)
    (fun s row col ↦
      let p := (sigmaWidthEquiv (fun r ↦ (nets r).hiddenWidths s.succ)).symm row
      let q := (sigmaWidthEquiv (fun r ↦ (nets r).hiddenWidths s.castSucc)).symm col
      if h : q.1 = p.1 then (nets p.1).weights s.succ p.2 (h ▸ q.2) else 0)
    j

/-- Concatenated hidden bias vectors for a parallel block-stacked ReLU network. -/
def blockStackBiases {ι : Type*} [Fintype ι] {k₁ L : ℕ}
    (nets : ι → ReLUNetwork k₁ 1 L) (j : Fin L) : Fin (∑ r : ι, (nets r).hiddenWidths j) → ℝ :=
  fun row ↦ (nets ((sigmaWidthEquiv (fun r ↦ (nets r).hiddenWidths j)).symm row).1).biases j
    ((sigmaWidthEquiv (fun r ↦ (nets r).hiddenWidths j)).symm row).2

/-- Parallel block-stacked ReLU network combining scalar subnetworks with a shared output matrix. -/
def blockStackNet {ι : Type*} [Fintype ι] [DecidableEq ι] {k₁ k₂ L' : ℕ}
    (nets : ι → ReLUNetwork k₁ 1 (L' + 1))
    (outW : Matrix (Fin k₂) (Fin (∑ r : ι, (nets r).hiddenWidths (Fin.last L'))) ℝ) :
    ReLUNetwork k₁ k₂ (L' + 1) where
  hiddenWidths := fun j ↦ ∑ r : ι, (nets r).hiddenWidths j
  weights := blockStackHiddenWeights nets
  biases := blockStackBiases nets
  outWeight := outW

/-- Parallel stacking of $m$ scalar ReLU networks of depth $L$ into an $\mathbb{R}^m$-valued
ReLU network of depth $L$. -/
def stackScalarNetworks {k₁ m L : ℕ} (nets : Fin m → ReLUNetwork k₁ 1 L) :
    ReLUNetwork k₁ m L :=
  match L with
  | 0 =>
    { hiddenWidths := Fin.elim0
      weights := fun j ↦ Fin.elim0 j
      biases := fun j ↦ Fin.elim0 j
      outWeight := fun r col ↦ (nets r).outWeight 0 col }
  | L' + 1 =>
    blockStackNet nets fun r col ↦
      let q := (sigmaWidthEquiv (fun r' ↦ (nets r').hiddenWidths (Fin.last L'))).symm col
      if h : q.1 = r then (nets r).outWeight 0 (h ▸ q.2) else 0

theorem evalHidden_blockStackNet_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k₁ k₂ L' : ℕ} (nets : ι → ReLUNetwork k₁ 1 (L' + 1))
    (outW : Matrix (Fin k₂) (Fin (∑ r : ι, (nets r).hiddenWidths (Fin.last L'))) ℝ)
    (j : Fin (L' + 1)) (x : Fin k₁ → ℝ) (r : ι) (i : Fin ((nets r).hiddenWidths j)) :
    (blockStackNet nets outW).evalHidden j.succ x
        (sigmaWidthEquiv (fun r' ↦ (nets r').hiddenWidths j) ⟨r, i⟩) =
      (nets r).evalHidden j.succ x i := by
  induction j using Fin.induction with
  | zero =>
    let e0 := sigmaWidthEquiv (fun r' ↦ (nets r').hiddenWidths 0)
    have h0 : e0.symm (e0 ⟨r, i⟩) = ⟨r, i⟩ := e0.symm_apply_apply _
    change relu ((∑ col : Fin k₁, ((nets (e0.symm (e0 ⟨r, i⟩)).1).weights 0
        (e0.symm (e0 ⟨r, i⟩)).2 col) * x col) +
      (nets (e0.symm (e0 ⟨r, i⟩)).1).biases 0 (e0.symm (e0 ⟨r, i⟩)).2) =
      relu ((∑ col : Fin k₁, (nets r).weights 0 i col * x col) + (nets r).biases 0 i)
    generalize e0.symm (e0 ⟨r, i⟩) = p at h0
    cases h0; rfl
  | succ s ih =>
    let e_out := sigmaWidthEquiv (fun r' ↦ (nets r').hiddenWidths s.succ)
    let e_in := sigmaWidthEquiv (fun r' ↦ (nets r').hiddenWidths s.castSucc)
    have hout : e_out.symm (e_out ⟨r, i⟩) = ⟨r, i⟩ := e_out.symm_apply_apply _
    change relu ((∑ col : Fin (∑ r', (nets r').hiddenWidths s.castSucc),
        (if h : (e_in.symm col).1 = (e_out.symm (e_out ⟨r, i⟩)).1 then
          (nets (e_out.symm (e_out ⟨r, i⟩)).1).weights s.succ (e_out.symm (e_out ⟨r, i⟩)).2
            (h ▸ (e_in.symm col).2) else 0) *
          (blockStackNet nets outW).evalHidden s.succ.castSucc x col) +
        (nets (e_out.symm (e_out ⟨r, i⟩)).1).biases s.succ (e_out.symm (e_out ⟨r, i⟩)).2) =
      relu ((∑ r_1 : Fin ((nets r).hiddenWidths s.castSucc),
        (nets r).weights s.succ i r_1 * (nets r).evalHidden s.succ.castSucc x r_1) +
        (nets r).biases s.succ i)
    generalize e_out.symm (e_out ⟨r, i⟩) = p at hout
    cases hout
    congr 1; congr 1
    rw [← e_in.sum_comp, Fintype.sum_sigma]
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      have he : e_in.symm (e_in ⟨r, q⟩) = ⟨r, q⟩ := e_in.symm_apply_apply _
      change (if h : (e_in.symm (e_in ⟨r, q⟩)).1 = r then
            (nets r).weights s.succ i (h ▸ (e_in.symm (e_in ⟨r, q⟩)).2) else 0) *
          (blockStackNet nets outW).evalHidden s.succ.castSucc x (e_in ⟨r, q⟩) =
        (nets r).weights s.succ i q * (nets r).evalHidden s.succ.castSucc x q
      generalize e_in.symm (e_in ⟨r, q⟩) = p' at he
      cases he
      rw [dite_eq_left rfl]
      congr 1
      exact ih q
    · intro r' _ hr'; refine Finset.sum_eq_zero fun q _ ↦ ?_
      change (if h : (e_in.symm (e_in ⟨r', q⟩)).1 = r then
          (nets r).weights s.succ i (h ▸ (e_in.symm (e_in ⟨r', q⟩)).2) else 0) * _ = 0
      rw [e_in.symm_apply_apply, dite_eq_right hr', zero_mul]
    · intro hr; exact absurd (Finset.mem_univ r) hr

theorem augRowNorm_blockStackNet_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k₁ k₂ L' : ℕ} (nets : ι → ReLUNetwork k₁ 1 (L' + 1))
    (outW : Matrix (Fin k₂) (Fin (∑ r : ι, (nets r).hiddenWidths (Fin.last L'))) ℝ)
    (j : Fin (L' + 1)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ r : ι, (nets r).augRowNorm j ≤ B) :
    (blockStackNet nets outW).augRowNorm j ≤ B := by
  rw [ReLUNetwork.augRowNorm]
  refine (fold_max_zero_le_iff _ B).mpr ⟨hB0, fun row ↦ ?_⟩
  cases j using Fin.cases with
  | zero =>
    dsimp only [blockStackNet, blockStackHiddenWeights, blockStackBiases, Fin.cases_zero, layerDim]
    let p := (sigmaWidthEquiv (fun r' ↦ (nets r').hiddenWidths 0)).symm row
    exact (le_fold_max_zero
      (fun q ↦ (∑ c, |(nets p.1).weights 0 q c|) + |(nets p.1).biases 0 q|) p.2).trans (hB p.1)
  | succ s =>
    dsimp only [blockStackNet, blockStackHiddenWeights, blockStackBiases, Fin.cases_succ, layerDim]
    let p := (sigmaWidthEquiv (fun r' ↦ (nets r').hiddenWidths s.succ)).symm row
    let e := sigmaWidthEquiv (fun r' ↦ (nets r').hiddenWidths s.castSucc)
    have hsum :
        (∑ col : Fin (∑ r', (nets r').hiddenWidths s.castSucc),
          |if h : (e.symm col).1 = p.1 then (nets p.1).weights s.succ p.2 (h ▸ (e.symm col).2)
            else 0|) =
          ∑ q : Fin ((nets p.1).hiddenWidths s.castSucc), |(nets p.1).weights s.succ p.2 q| := by
      have h0 : ∀ col : Fin (∑ r', (nets r').hiddenWidths s.castSucc),
          |if h : (e.symm col).1 = p.1 then (nets p.1).weights s.succ p.2 (h ▸ (e.symm col).2)
            else 0| =
          if h : (e.symm col).1 = p.1 then |(nets p.1).weights s.succ p.2 (h ▸ (e.symm col).2)|
            else 0 := fun col ↦ by split_ifs <;> simp
      simp_rw [h0]
      exact sum_sigmaWidthEquiv_dite (fun r' ↦ (nets r').hiddenWidths s.castSucc) p.1
        (fun q ↦ |(nets p.1).weights s.succ p.2 q|)
    change (∑ col : Fin (∑ r', (nets r').hiddenWidths s.castSucc),
        |if h : (e.symm col).1 = p.1 then (nets p.1).weights s.succ p.2 (h ▸ (e.symm col).2)
          else 0|) + |(nets p.1).biases s.succ p.2| ≤ B
    rw [hsum]
    exact (le_fold_max_zero
      (fun q ↦ (∑ c, |(nets p.1).weights s.succ q c|) + |(nets p.1).biases s.succ q|)
      p.2).trans (hB p.1)

@[grind =] theorem stackScalarNetworks_eval {k₁ m L : ℕ}
    (nets : Fin m → ReLUNetwork k₁ 1 L) (x : Fin k₁ → ℝ) (r : Fin m) :
    (stackScalarNetworks nets).eval x r = (nets r).eval x 0 := by
  cases L with
  | zero =>
    rw [ReLUNetwork.eval_apply, ReLUNetwork.eval_apply]
    change ∑ col : Fin k₁, (nets r).outWeight 0 col * x col =
      ∑ col : Fin k₁, (nets r).outWeight 0 col * x col
    rfl
  | succ L' =>
    rw [ReLUNetwork.eval_apply, ReLUNetwork.eval_apply]
    dsimp only [stackScalarNetworks, blockStackNet, layerDim]
    let e := sigmaWidthEquiv (fun r' : Fin m ↦ (nets r').hiddenWidths (Fin.last L'))
    change ∑ col : Fin (∑ r', (nets r').hiddenWidths (Fin.last L')),
        (if h : (e.symm col).1 = r then (nets r).outWeight 0 (h ▸ (e.symm col).2) else 0) *
          (blockStackNet nets _).evalHidden (Fin.last (L' + 1)) x col =
      ∑ r_1 : Fin ((nets r).hiddenWidths (Fin.last L')),
        (nets r).outWeight 0 r_1 * (nets r).evalHidden (Fin.last (L' + 1)) x r_1
    rw [← e.sum_comp, Fintype.sum_sigma]
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      have he : e.symm (e ⟨r, q⟩) = ⟨r, q⟩ := e.symm_apply_apply _
      change (if h : (e.symm (e ⟨r, q⟩)).1 = r then
            (nets r).outWeight 0 (h ▸ (e.symm (e ⟨r, q⟩)).2) else 0) *
          (blockStackNet nets _).evalHidden (Fin.last L').succ x (e ⟨r, q⟩) =
        (nets r).outWeight 0 q * (nets r).evalHidden (Fin.last L').succ x q
      generalize e.symm (e ⟨r, q⟩) = p at he
      cases he
      rw [dite_eq_left rfl]
      congr 1; exact evalHidden_blockStackNet_succ nets _ (Fin.last L') x r q
    · intro r' _ hr'; refine Finset.sum_eq_zero fun q _ ↦ ?_
      change (if h : (e.symm (e ⟨r', q⟩)).1 = r then
          (nets r).outWeight 0 (h ▸ (e.symm (e ⟨r', q⟩)).2) else 0) * _ = 0
      rw [e.symm_apply_apply, dite_eq_right hr', zero_mul]
    · intro hr; exact absurd (Finset.mem_univ r) hr

theorem stackScalarNetworks_width_le {k₁ m L W₀ : ℕ} (nets : Fin m → ReLUNetwork k₁ 1 L)
    (hW : ∀ r : Fin m, (nets r).width ≤ W₀) : (stackScalarNetworks nets).width ≤ m * W₀ := by
  cases L with
  | zero =>
    simp only [ReLUNetwork.width, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
    intro j; exact Fin.elim0 j
  | succ L' =>
    simp only [stackScalarNetworks, ReLUNetwork.width, Finset.sup_le_iff,
      Finset.mem_univ, forall_true_left]
    intro j
    calc ∑ r : Fin m, (nets r).hiddenWidths j
        ≤ ∑ _r : Fin m, W₀ := Finset.sum_le_sum fun r _ ↦
          (Finset.le_sup (f := (nets r).hiddenWidths) (Finset.mem_univ j)).trans (hW r)
      _ = m * W₀ := by simp

theorem stackScalarNetworks_augRowNorm_le {k₁ m L : ℕ} (nets : Fin m → ReLUNetwork k₁ 1 L)
    (j : Fin L) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ r : Fin m, (nets r).augRowNorm j ≤ B) :
    (stackScalarNetworks nets).augRowNorm j ≤ B := by
  cases L with
  | zero => exact Fin.elim0 j
  | succ L' =>
    change (blockStackNet nets _).augRowNorm j ≤ B
    exact augRowNorm_blockStackNet_le nets _ j hB0 hB

theorem stackScalarNetworks_outRowNorm_le {k₁ m L : ℕ} (nets : Fin m → ReLUNetwork k₁ 1 L)
    {B_out : ℝ} (hB0 : 0 ≤ B_out) (hB : ∀ r : Fin m, (nets r).outRowNorm ≤ B_out) :
    (stackScalarNetworks nets).outRowNorm ≤ B_out := by
  cases L with
  | zero =>
    rw [ReLUNetwork.outRowNorm]
    refine (fold_max_zero_le_iff _ B_out).mpr ⟨hB0, fun r ↦ ?_⟩
    change ∑ col : Fin k₁, |(nets r).outWeight 0 col| ≤ B_out
    exact (le_fold_max_zero (fun q ↦ ∑ c, |(nets r).outWeight q c|) 0).trans (hB r)
  | succ L' =>
    rw [ReLUNetwork.outRowNorm]
    refine (fold_max_zero_le_iff _ B_out).mpr ⟨hB0, fun r ↦ ?_⟩
    dsimp only [stackScalarNetworks, blockStackNet, layerDim]
    let e := sigmaWidthEquiv (fun r' : Fin m ↦ (nets r').hiddenWidths (Fin.last L'))
    have h0 : ∀ col : Fin (∑ r', (nets r').hiddenWidths (Fin.last L')),
        |if h : (e.symm col).1 = r then (nets r).outWeight 0 (h ▸ (e.symm col).2) else 0| =
        if h : (e.symm col).1 = r then |(nets r).outWeight 0 (h ▸ (e.symm col).2)| else 0 :=
      fun col ↦ by split_ifs <;> simp
    change (∑ col : Fin (∑ r', (nets r').hiddenWidths (Fin.last L')),
        |if h : (e.symm col).1 = r then (nets r).outWeight 0 (h ▸ (e.symm col).2) else 0|) ≤ B_out
    simp_rw [h0]
    exact (sum_sigmaWidthEquiv_dite (fun r' ↦ (nets r').hiddenWidths (Fin.last L')) r
      (fun q ↦ |(nets r).outWeight 0 q|)).le.trans
      ((le_fold_max_zero (fun q ↦ ∑ c, |(nets r).outWeight q c|) 0).trans (hB r))

theorem stackScalarNetworks_inNNClass {k₁ m L W₀ : ℕ} (nets : Fin m → ReLUNetwork k₁ 1 L)
    {B : Fin L → ℝ} {B_out K : ℝ} (hB1 : ∀ j, 1 ≤ B j) (hB_out0 : 0 ≤ B_out)
    (hK : B_out * ∏ j : Fin L, B j ≤ K) (hW : ∀ r : Fin m, (nets r).width ≤ W₀)
    (haug : ∀ r j, (nets r).augRowNorm j ≤ B j) (hout : ∀ r, (nets r).outRowNorm ≤ B_out) :
    InNNClass (stackScalarNetworks nets) (m * W₀) K := by
  refine ⟨stackScalarNetworks_width_le nets hW, ?_⟩
  have hout_le : (stackScalarNetworks nets).outRowNorm ≤ B_out :=
    stackScalarNetworks_outRowNorm_le nets hB_out0 hout
  have hprod_le :
      (∏ j : Fin L, max ((stackScalarNetworks nets).augRowNorm j) 1) ≤ ∏ j : Fin L, B j := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ le_trans zero_le_one (le_max_right _ 1)) fun j _ ↦ ?_
    exact max_le (stackScalarNetworks_augRowNorm_le nets j (le_trans zero_le_one (hB1 j))
      (fun r ↦ haug r j)) (hB1 j)
  calc (stackScalarNetworks nets).weightNormProd
      = (stackScalarNetworks nets).outRowNorm *
          ∏ j : Fin L, max ((stackScalarNetworks nets).augRowNorm j) 1 := rfl
    _ ≤ B_out * ∏ j : Fin L, B j := mul_le_mul hout_le hprod_le
        (Finset.prod_nonneg fun j _ ↦ le_trans zero_le_one (le_max_right _ 1)) hB_out0
    _ ≤ K := hK

/-- Linear combination $\sum_{r \in \iota} c_r \phi_r(x)$ of a finite family of scalar
depth-$(L' + 1)$ ReLU networks. -/
def linearCombineScalarNetworks {ι : Type*} [Fintype ι] [DecidableEq ι] {k₁ L' : ℕ}
    (nets : ι → ReLUNetwork k₁ 1 (L' + 1)) (coeffs : ι → ℝ) : ReLUNetwork k₁ 1 (L' + 1) :=
  blockStackNet nets fun _ col ↦
    let q := (sigmaWidthEquiv (fun r ↦ (nets r).hiddenWidths (Fin.last L'))).symm col
    coeffs q.1 * (nets q.1).outWeight 0 q.2

theorem linearCombineScalarNetworks_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k₁ L' : ℕ} (nets : ι → ReLUNetwork k₁ 1 (L' + 1)) (coeffs : ι → ℝ) (x : Fin k₁ → ℝ) :
    (linearCombineScalarNetworks nets coeffs).eval x 0 =
      ∑ r : ι, coeffs r * (nets r).eval x 0 := by
  rw [ReLUNetwork.eval_apply]
  dsimp only [linearCombineScalarNetworks, blockStackNet, layerDim]
  let e := sigmaWidthEquiv (fun r : ι ↦ (nets r).hiddenWidths (Fin.last L'))
  change ∑ col : Fin (∑ r, (nets r).hiddenWidths (Fin.last L')),
      coeffs (e.symm col).1 * (nets (e.symm col).1).outWeight 0 (e.symm col).2 *
        (blockStackNet nets _).evalHidden (Fin.last L').succ x col =
    ∑ r : ι, coeffs r * (nets r).eval x 0
  rw [← e.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ReLUNetwork.eval_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have he : e.symm (e ⟨r, q⟩) = ⟨r, q⟩ := e.symm_apply_apply _
  change coeffs (e.symm (e ⟨r, q⟩)).1 *
        (nets (e.symm (e ⟨r, q⟩)).1).outWeight 0 (e.symm (e ⟨r, q⟩)).2 *
      (blockStackNet nets _).evalHidden (Fin.last L').succ x (e ⟨r, q⟩) =
    coeffs r * ((nets r).outWeight 0 q * (nets r).evalHidden (Fin.last L').succ x q)
  generalize e.symm (e ⟨r, q⟩) = p at he
  cases he
  rw [mul_assoc]; congr 2; exact evalHidden_blockStackNet_succ nets _ (Fin.last L') x r q

theorem linearCombineScalarNetworks_width_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k₁ L' W₀ : ℕ} (nets : ι → ReLUNetwork k₁ 1 (L' + 1)) (coeffs : ι → ℝ)
    (hW : ∀ r : ι, (nets r).width ≤ W₀) :
    (linearCombineScalarNetworks nets coeffs).width ≤ Fintype.card ι * W₀ := by
  simp only [linearCombineScalarNetworks, blockStackNet, ReLUNetwork.width, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left]
  intro j
  calc ∑ r : ι, (nets r).hiddenWidths j
      ≤ ∑ _r : ι, W₀ := Finset.sum_le_sum fun r _ ↦
        (Finset.le_sup (f := (nets r).hiddenWidths) (Finset.mem_univ j)).trans (hW r)
    _ = Fintype.card ι * W₀ := by simp

theorem linearCombineScalarNetworks_augRowNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k₁ L' : ℕ} (nets : ι → ReLUNetwork k₁ 1 (L' + 1)) (coeffs : ι → ℝ)
    (j : Fin (L' + 1)) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ r : ι, (nets r).augRowNorm j ≤ B) :
    (linearCombineScalarNetworks nets coeffs).augRowNorm j ≤ B :=
  augRowNorm_blockStackNet_le nets _ j hB0 hB

theorem linearCombineScalarNetworks_outRowNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k₁ L' : ℕ} (nets : ι → ReLUNetwork k₁ 1 (L' + 1)) (coeffs : ι → ℝ)
    {C_coeff B_out : ℝ} (hC0 : 0 ≤ C_coeff) (hB0 : 0 ≤ B_out)
    (hC : ∀ r : ι, |coeffs r| ≤ C_coeff) (hB : ∀ r : ι, (nets r).outRowNorm ≤ B_out) :
    (linearCombineScalarNetworks nets coeffs).outRowNorm ≤
      (Fintype.card ι : ℝ) * (C_coeff * B_out) := by
  rw [ReLUNetwork.outRowNorm]
  refine (fold_max_zero_le_iff _ _).mpr ⟨by positivity, fun _ ↦ ?_⟩
  dsimp only [linearCombineScalarNetworks, blockStackNet, layerDim]
  let e := sigmaWidthEquiv (fun r : ι ↦ (nets r).hiddenWidths (Fin.last L'))
  change ∑ col : Fin (∑ r, (nets r).hiddenWidths (Fin.last L')),
      |coeffs (e.symm col).1 * (nets (e.symm col).1).outWeight 0 (e.symm col).2| ≤
    (Fintype.card ι : ℝ) * (C_coeff * B_out)
  rw [← e.sum_comp, Fintype.sum_sigma]
  have hsum_eq : (∑ r : ι, ∑ q : Fin ((nets r).hiddenWidths (Fin.last L')),
        |coeffs (e.symm (e ⟨r, q⟩)).1 *
          (nets (e.symm (e ⟨r, q⟩)).1).outWeight 0 (e.symm (e ⟨r, q⟩)).2|) =
      ∑ r : ι, |coeffs r| *
        ∑ q : Fin ((nets r).hiddenWidths (Fin.last L')), |(nets r).outWeight 0 q| := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have he : e.symm (e ⟨r, q⟩) = ⟨r, q⟩ := e.symm_apply_apply _
    generalize e.symm (e ⟨r, q⟩) = p at he
    cases he; exact abs_mul _ _
  calc (∑ r : ι, ∑ q : Fin ((nets r).hiddenWidths (Fin.last L')),
        |coeffs (e.symm (e ⟨r, q⟩)).1 *
          (nets (e.symm (e ⟨r, q⟩)).1).outWeight 0 (e.symm (e ⟨r, q⟩)).2|)
      = ∑ r : ι, |coeffs r| *
          ∑ q : Fin ((nets r).hiddenWidths (Fin.last L')), |(nets r).outWeight 0 q| := hsum_eq
    _ ≤ ∑ _r : ι, C_coeff * B_out := Finset.sum_le_sum fun r _ ↦ mul_le_mul (hC r)
        ((le_fold_max_zero (fun q ↦ ∑ c, |(nets r).outWeight q c|) 0).trans (hB r))
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hC0
    _ = (Fintype.card ι : ℝ) * (C_coeff * B_out) := by simp

/-! ### 4. Empirical & Population Squared-$L^2$ Risk and Excess-Risk Decomposition -/

/-- General empirical loss $\mathcal{L}_n(f) = \frac{1}{n} \sum_{i = 1}^n \ell(f(x_i), y_i)$. -/
def empiricalLoss {X Y : Type*} {n : ℕ} (ℓ : Y → Y → ℝ) (f : X → Y)
    (samples : Fin n → X × Y) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (f (samples i).1) (samples i).2

theorem empiricalLoss_def {X Y : Type*} {n : ℕ} (ℓ : Y → Y → ℝ) (f : X → Y)
    (samples : Fin n → X × Y) :
    empiricalLoss ℓ f samples = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (f (samples i).1) (samples i).2 := rfl

/-- Empirical squared Euclidean loss of a ReLU neural network on $n$ labeled pairs. -/
def empiricalSqLoss {k₁ k₂ L n : ℕ} (net : ReLUNetwork k₁ k₂ L)
    (samples : Fin n → (Fin k₁ → ℝ) × EuclideanSpace ℝ (Fin k₂)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    ‖net.evalEuclidean (WithLp.toLp 2 (samples i).1) - (samples i).2‖ ^ 2

theorem empiricalSqLoss_def {k₁ k₂ L n : ℕ} (net : ReLUNetwork k₁ k₂ L)
    (samples : Fin n → (Fin k₁ → ℝ) × EuclideanSpace ℝ (Fin k₂)) :
    empiricalSqLoss net samples = (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖net.evalEuclidean (WithLp.toLp 2 (samples i).1) - (samples i).2‖ ^ 2 := rfl

theorem empiricalSqLoss_eq_empiricalLoss {k₁ k₂ L n : ℕ} (net : ReLUNetwork k₁ k₂ L)
    (samples : Fin n → (Fin k₁ → ℝ) × EuclideanSpace ℝ (Fin k₂)) :
    empiricalSqLoss net samples =
      empiricalLoss (fun u v ↦ ‖u - v‖ ^ 2)
        (fun x ↦ net.evalEuclidean (WithLp.toLp 2 x)) samples := rfl

@[simp] theorem empiricalSqLoss_nonneg {k₁ k₂ L n : ℕ} (net : ReLUNetwork k₁ k₂ L)
    (samples : Fin n → (Fin k₁ → ℝ) × EuclideanSpace ℝ (Fin k₂)) :
    0 ≤ empiricalSqLoss net samples :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Empirical squared-$L^2$ risk on $n$ noiseless sample inputs. -/
def empiricalSqRisk {k₁ k₂ n : ℕ} (f Φ : (Fin k₁ → ℝ) → EuclideanSpace ℝ (Fin k₂))
    (S : Fin n → (Fin k₁ → ℝ)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖f (S i) - Φ (S i)‖ ^ 2

theorem empiricalSqRisk_def {k₁ k₂ n : ℕ} (f Φ : (Fin k₁ → ℝ) → EuclideanSpace ℝ (Fin k₂))
    (S : Fin n → (Fin k₁ → ℝ)) :
    empiricalSqRisk f Φ S = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖f (S i) - Φ (S i)‖ ^ 2 := rfl

@[simp] theorem empiricalSqLoss_noiseless {k₁ k₂ L n : ℕ} (net : ReLUNetwork k₁ k₂ L)
    (Φ : (Fin k₁ → ℝ) → EuclideanSpace ℝ (Fin k₂)) (S : Fin n → (Fin k₁ → ℝ)) :
    empiricalSqLoss net (fun i ↦ (S i, Φ (S i))) =
      empiricalSqRisk (fun x ↦ net.evalEuclidean (WithLp.toLp 2 x)) Φ S := rfl

@[simp] theorem empiricalSqRisk_nonneg {k₁ k₂ n : ℕ}
    (f Φ : (Fin k₁ → ℝ) → EuclideanSpace ℝ (Fin k₂)) (S : Fin n → (Fin k₁ → ℝ)) :
    0 ≤ empiricalSqRisk f Φ S :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Population squared-$L^2(\rho)$ risk $\|f - \Phi\|_{L^2(\rho)}^2$. -/
def populationSqRisk {k₁ k₂ : ℕ} (f Φ : (Fin k₁ → ℝ) → EuclideanSpace ℝ (Fin k₂))
    (ρ : Measure (Fin k₁ → ℝ)) : ℝ := ∫ x, ‖f x - Φ x‖ ^ 2 ∂ρ

theorem populationSqRisk_def {k₁ k₂ : ℕ} (f Φ : (Fin k₁ → ℝ) → EuclideanSpace ℝ (Fin k₂))
    (ρ : Measure (Fin k₁ → ℝ)) :
    populationSqRisk f Φ ρ = ∫ x, ‖f x - Φ x‖ ^ 2 ∂ρ := rfl

@[simp] theorem populationSqRisk_nonneg {k₁ k₂ : ℕ}
    (f Φ : (Fin k₁ → ℝ) → EuclideanSpace ℝ (Fin k₂)) (ρ : Measure (Fin k₁ → ℝ)) :
    0 ≤ populationSqRisk f Φ ρ := integral_nonneg fun _ ↦ sq_nonneg _

/-- Approximate empirical risk minimizer over $\mathcal{NN}(W, L, K)$ up to
$\varepsilon_{\mathrm{opt}}$. -/
def IsApproxERM {k₁ k₂ L n : ℕ} (W : ℕ) (K ε_opt : ℝ)
    (samples : Fin n → (Fin k₁ → ℝ) × EuclideanSpace ℝ (Fin k₂))
    (net : ReLUNetwork k₁ k₂ L) : Prop :=
  InNNClass net W K ∧
    ∀ Ψ : ReLUNetwork k₁ k₂ L, InNNClass Ψ W K →
      empiricalSqLoss net samples ≤ empiricalSqLoss Ψ samples + ε_opt

theorem isApproxERM_def {k₁ k₂ L n : ℕ} (W : ℕ) (K ε_opt : ℝ)
    (samples : Fin n → (Fin k₁ → ℝ) × EuclideanSpace ℝ (Fin k₂)) (net : ReLUNetwork k₁ k₂ L) :
    IsApproxERM W K ε_opt samples net ↔ InNNClass net W K ∧
      ∀ Ψ : ReLUNetwork k₁ k₂ L, InNNClass Ψ W K →
        empiricalSqLoss net samples ≤ empiricalSqLoss Ψ samples + ε_opt := Iff.rfl

theorem isApproxERM_iff_sInf {k₁ k₂ L n : ℕ} (W : ℕ) {K : ℝ} (hK : 0 ≤ K) (ε_opt : ℝ)
    (samples : Fin n → (Fin k₁ → ℝ) × EuclideanSpace ℝ (Fin k₂))
    (net : ReLUNetwork k₁ k₂ L) :
    IsApproxERM W K ε_opt samples net ↔
      InNNClass net W K ∧
        empiricalSqLoss net samples ≤
          sInf ((fun Ψ ↦ empiricalSqLoss Ψ samples) '' nnClass k₁ k₂ W L K) + ε_opt := by
  have hne : ((fun Ψ ↦ empiricalSqLoss Ψ samples) '' nnClass k₁ k₂ W L K).Nonempty :=
    (nnClass_nonempty k₁ k₂ W L hK).image _
  have hbdd : BddBelow ((fun Ψ ↦ empiricalSqLoss Ψ samples) '' nnClass k₁ k₂ W L K) :=
    ⟨0, by rintro _ ⟨Ψ, -, rfl⟩; exact empiricalSqLoss_nonneg Ψ samples⟩
  refine and_congr_right fun _ ↦ ?_
  rw [← sub_le_iff_le_add, le_csInf_iff hbdd hne]
  exact ⟨fun h _ ⟨Ψ, hΨ, h_eq⟩ ↦ by subst h_eq; linarith [h Ψ hΨ],
    fun h Ψ hΨ ↦ by linarith [h (empiricalSqLoss Ψ samples) ⟨Ψ, hΨ, rfl⟩]⟩

theorem integrable_empiricalSqRisk {k₁ k₂ n : ℕ}
    {f Φ : (Fin k₁ → ℝ) → EuclideanSpace ℝ (Fin k₂)} {ρ : Measure (Fin k₁ → ℝ)}
    [IsProbabilityMeasure ρ] (hf : Integrable (fun x ↦ ‖f x - Φ x‖ ^ 2) ρ) :
    Integrable (fun S : Fin n → (Fin k₁ → ℝ) ↦ empiricalSqRisk f Φ S)
      (Measure.pi (fun _ : Fin n ↦ ρ)) := by
  refine Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦ ?_) (n : ℝ)⁻¹
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ ρ) i).integrable_comp_of_integrable
    hf

theorem integral_empiricalSqRisk_eq_populationSqRisk {k₁ k₂ n : ℕ} (hn : 0 < n)
    {f Φ : (Fin k₁ → ℝ) → EuclideanSpace ℝ (Fin k₂)} {ρ : Measure (Fin k₁ → ℝ)}
    [IsProbabilityMeasure ρ] (hf : Integrable (fun x ↦ ‖f x - Φ x‖ ^ 2) ρ) :
    (∫ S, empiricalSqRisk f Φ S ∂Measure.pi (fun _ : Fin n ↦ ρ)) = populationSqRisk f Φ ρ := by
  let μn := Measure.pi (fun _ : Fin n ↦ ρ)
  have hterm : ∀ i : Fin n, (∫ S, ‖f (S i) - Φ (S i)‖ ^ 2 ∂μn) = populationSqRisk f Φ ρ := by
    intro i
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ ρ) i
    have hmap : (∫ x, ‖f x - Φ x‖ ^ 2 ∂Measure.map (Function.eval i) μn) =
        ∫ S, ‖f (S i) - Φ (S i)‖ ^ 2 ∂μn :=
      integral_map (measurable_pi_apply i).aemeasurable (hmp.map_eq.symm ▸ hf.aestronglyMeasurable)
    rw [← hmap, hmp.map_eq, populationSqRisk]
  simp only [empiricalSqRisk]
  rw [integral_const_mul, integral_finsetSum]
  · simp only [μn] at hterm
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  · intro i _
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ ρ) i).integrable_comp_of_integrable
      hf

/-- Expected excess-risk decomposition for an $\varepsilon_{\mathrm{opt}}$-approximate empirical
risk minimizer under $n$ i.i.d. samples from $\rho$. -/
theorem expected_excess_risk_decomposition {k₁ k₂ n : ℕ} (hn : 0 < n)
    {Φ f_star : (Fin k₁ → ℝ) → EuclideanSpace ℝ (Fin k₂)}
    {f_hat : (Fin n → (Fin k₁ → ℝ)) → (Fin k₁ → ℝ) → EuclideanSpace ℝ (Fin k₂)}
    {ρ : Measure (Fin k₁ → ℝ)} [IsProbabilityMeasure ρ] {ε_opt : ℝ}
    (hf_star : Integrable (fun x ↦ ‖f_star x - Φ x‖ ^ 2) ρ)
    (hf_hat_pop : Integrable (fun S ↦ populationSqRisk (f_hat S) Φ ρ)
      (Measure.pi (fun _ : Fin n ↦ ρ)))
    (hf_hat_emp : Integrable (fun S ↦ empiricalSqRisk (f_hat S) Φ S)
      (Measure.pi (fun _ : Fin n ↦ ρ)))
    (herm : ∀ S, empiricalSqRisk (f_hat S) Φ S ≤ empiricalSqRisk f_star Φ S + ε_opt) :
    (∫ S, populationSqRisk (f_hat S) Φ ρ ∂Measure.pi (fun _ : Fin n ↦ ρ)) ≤
      populationSqRisk f_star Φ ρ +
        (∫ S, (populationSqRisk (f_hat S) Φ ρ - empiricalSqRisk (f_hat S) Φ S)
          ∂Measure.pi (fun _ : Fin n ↦ ρ)) + ε_opt := by
  let μn := Measure.pi (fun _ : Fin n ↦ ρ)
  have hf_star_emp : Integrable (fun S ↦ empiricalSqRisk f_star Φ S) μn :=
    integrable_empiricalSqRisk hf_star
  have hdiff_int : Integrable (fun S ↦ populationSqRisk (f_hat S) Φ ρ -
      empiricalSqRisk (f_hat S) Φ S) μn := Integrable.sub hf_hat_pop hf_hat_emp
  have htail_int : Integrable (fun S ↦ empiricalSqRisk f_star Φ S + ε_opt) μn :=
    Integrable.add hf_star_emp (integrable_const ε_opt)
  have hrhs_int : Integrable (fun S ↦
      (populationSqRisk (f_hat S) Φ ρ - empiricalSqRisk (f_hat S) Φ S) +
        (empiricalSqRisk f_star Φ S + ε_opt)) μn := Integrable.add hdiff_int htail_int
  calc (∫ S, populationSqRisk (f_hat S) Φ ρ ∂μn)
      ≤ ∫ S, ((populationSqRisk (f_hat S) Φ ρ - empiricalSqRisk (f_hat S) Φ S) +
          (empiricalSqRisk f_star Φ S + ε_opt)) ∂μn :=
        integral_mono hf_hat_pop hrhs_int fun S ↦ by linarith [herm S]
    _ = (∫ S, (populationSqRisk (f_hat S) Φ ρ - empiricalSqRisk (f_hat S) Φ S) ∂μn) +
          ((∫ S, empiricalSqRisk f_star Φ S ∂μn) + ∫ _S, ε_opt ∂μn) := by
        rw [integral_add hdiff_int htail_int, integral_add hf_star_emp (integrable_const ε_opt)]
    _ = populationSqRisk f_star Φ ρ +
          (∫ S, (populationSqRisk (f_hat S) Φ ρ - empiricalSqRisk (f_hat S) Φ S) ∂μn) +
          ε_opt := by
        rw [integral_empiricalSqRisk_eq_populationSqRisk hn hf_star, integral_const]
        simp [μn]; ring

/-- Scalar clamping onto $[-B, B]$. -/
def clampScalar (B t : ℝ) : ℝ := max (-B) (min t B)

/-- Coordinatewise clamping onto $[-B, B]^{k_2}$. -/
def clampCoord {k₂ : ℕ} (B : ℝ) (z : Fin k₂ → ℝ) : Fin k₂ → ℝ := fun i ↦ clampScalar B (z i)

/-- Euclidean-space wrapper for coordinatewise clamping onto $[-B, B]^{k_2}$. -/
def clampEuclidean {k₂ : ℕ} (B : ℝ) (z : EuclideanSpace ℝ (Fin k₂)) :
    EuclideanSpace ℝ (Fin k₂) :=
  WithLp.toLp 2 (clampCoord B (WithLp.ofLp z))

theorem abs_clampScalar_le {B : ℝ} (hB : 0 ≤ B) (t : ℝ) : |clampScalar B t| ≤ B := by
  rw [clampScalar, abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right t B)⟩

theorem clampScalar_eq_self {B t : ℝ} (ht : |t| ≤ B) : clampScalar B t = t := by
  rw [abs_le] at ht; rw [clampScalar, min_eq_left ht.2, max_eq_right ht.1]

theorem abs_clampScalar_sub_clampScalar_le (B s t : ℝ) :
    |clampScalar B s - clampScalar B t| ≤ |s - t| := by
  have hmin : ∀ a b : ℝ, min a B - min b B ≤ |a - b| := fun a b ↦ by
    cases le_total a B with
    | inl ha =>
      rw [min_eq_left ha]
      cases le_total b B with
      | inl hb => rw [min_eq_left hb]; exact le_abs_self (a - b)
      | inr hb => rw [min_eq_right hb]; linarith [abs_nonneg (a - b)]
    | inr ha =>
      rw [min_eq_right ha]
      cases le_total b B with
      | inl hb => rw [min_eq_left hb]; linarith [le_abs_self (a - b)]
      | inr hb => rw [min_eq_right hb, sub_self]; exact abs_nonneg _
  have hmax : ∀ u v : ℝ, max (-B) u - max (-B) v ≤ |u - v| := fun u v ↦ by
    cases le_total (-B) u with
    | inl hu =>
      rw [max_eq_right hu]
      cases le_total (-B) v with
      | inl hv => rw [max_eq_right hv]; exact le_abs_self (u - v)
      | inr hv => rw [max_eq_left hv]; linarith [le_abs_self (u - v)]
    | inr hu =>
      rw [max_eq_left hu]
      cases le_total (-B) v with
      | inl hv => rw [max_eq_right hv]; linarith [abs_nonneg (u - v)]
      | inr hv => rw [max_eq_left hv, sub_self]; exact abs_nonneg _
  have h1 : |min s B - min t B| ≤ |s - t| :=
    abs_le.mpr ⟨by linarith [hmin t s, abs_sub_comm s t], hmin s t⟩
  have h2 : |max (-B) (min s B) - max (-B) (min t B)| ≤ |min s B - min t B| :=
    abs_le.mpr ⟨by linarith [hmax (min t B) (min s B), abs_sub_comm (min s B) (min t B)],
      hmax (min s B) (min t B)⟩
  exact h2.trans h1

theorem lipschitzWith_clampScalar (B : ℝ) : LipschitzWith 1 (clampScalar B) :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    simpa [Real.dist_eq] using abs_clampScalar_sub_clampScalar_le B s t

theorem abs_clampScalar_sub_le_of_abs_le {B y : ℝ} (hy : |y| ≤ B) (z : ℝ) :
    |clampScalar B z - y| ≤ |z - y| := by
  simpa [clampScalar_eq_self hy] using abs_clampScalar_sub_clampScalar_le B z y

theorem norm_clampEuclidean_sub_sq_le {k₂ : ℕ} {B : ℝ} {y : EuclideanSpace ℝ (Fin k₂)}
    (hy : ∀ i, |(WithLp.ofLp y) i| ≤ B) (z : EuclideanSpace ℝ (Fin k₂)) :
    ‖clampEuclidean B z - y‖ ^ 2 ≤ ‖z - y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_le_sq, abs_abs, abs_abs]
  exact abs_clampScalar_sub_le_of_abs_le (hy i) ((WithLp.ofLp z) i)

theorem empiricalSqRisk_clampEuclidean_le {k₁ k₂ n : ℕ} {B : ℝ}
    (f Φ : (Fin k₁ → ℝ) → EuclideanSpace ℝ (Fin k₂)) (S : Fin n → (Fin k₁ → ℝ))
    (hΦ : ∀ i r, |(WithLp.ofLp (Φ (S i))) r| ≤ B) :
    empiricalSqRisk (fun x ↦ clampEuclidean B (f x)) Φ S ≤ empiricalSqRisk f Φ S := by
  simp only [empiricalSqRisk]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact norm_clampEuclidean_sub_sq_le (hΦ i) (f (S i))

/-- Expected excess-risk decomposition for the coordinatewise clamped estimator when the target
$\Phi$ takes values in $[-B, B]^{k_2}$. -/
theorem expected_excess_risk_decomposition_clamped {k₁ k₂ n : ℕ} (hn : 0 < n) {B : ℝ}
    {Φ f_star : (Fin k₁ → ℝ) → EuclideanSpace ℝ (Fin k₂)}
    {f_hat : (Fin n → (Fin k₁ → ℝ)) → (Fin k₁ → ℝ) → EuclideanSpace ℝ (Fin k₂)}
    {ρ : Measure (Fin k₁ → ℝ)} [IsProbabilityMeasure ρ] {ε_opt : ℝ}
    (hΦ : ∀ x r, |(WithLp.ofLp (Φ x)) r| ≤ B)
    (hf_star : Integrable (fun x ↦ ‖f_star x - Φ x‖ ^ 2) ρ)
    (hclamped_pop : Integrable
      (fun S ↦ populationSqRisk (fun x ↦ clampEuclidean B (f_hat S x)) Φ ρ)
      (Measure.pi (fun _ : Fin n ↦ ρ)))
    (hclamped_emp : Integrable
      (fun S ↦ empiricalSqRisk (fun x ↦ clampEuclidean B (f_hat S x)) Φ S)
      (Measure.pi (fun _ : Fin n ↦ ρ)))
    (herm : ∀ S, empiricalSqRisk (f_hat S) Φ S ≤ empiricalSqRisk f_star Φ S + ε_opt) :
    (∫ S, populationSqRisk (fun x ↦ clampEuclidean B (f_hat S x)) Φ ρ
        ∂Measure.pi (fun _ : Fin n ↦ ρ)) ≤
      populationSqRisk f_star Φ ρ +
        (∫ S, (populationSqRisk (fun x ↦ clampEuclidean B (f_hat S x)) Φ ρ -
            empiricalSqRisk (fun x ↦ clampEuclidean B (f_hat S x)) Φ S)
          ∂Measure.pi (fun _ : Fin n ↦ ρ)) + ε_opt :=
  expected_excess_risk_decomposition hn hf_star hclamped_pop hclamped_emp fun S ↦
    (empiricalSqRisk_clampEuclidean_le (f_hat S) Φ S (fun i r ↦ hΦ (S i) r)).trans (herm S)

end Papers.arxiv_2602_13169
