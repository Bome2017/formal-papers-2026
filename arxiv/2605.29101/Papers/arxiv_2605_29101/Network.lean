module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bethan Evans, Benjamin Etheridge, Stephen Roberts, and Jared Tanner, "Model Merging by
Output-Space Projection", arXiv:2605.29101 (v1), https://arxiv.org/abs/2605.29101. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Multi-Layer Linear Networks, Layer Factorizations, and First-Order Linearisation

Formalizes the multi-layer linear network setup and single-layer residual-update factorization of
Evans, Etheridge, Roberts, and Tanner (*Model Merging by Output-Space Projection*,
`arXiv:2605.29101v1`, Section 2, `setup.tex`):

1. **Multi-layer linear networks (`prefixProd`, `suffixProd`, `networkMatrix`, `baseEval`)**:
   an $M$-layer linear network with layer widths `dims : ℕ → ℕ` and weight matrices
   `W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ`, evaluating input
   `x : EuclideanSpace ℝ (Fin (dims 0))` to `baseEval W x = (W_{M-1} ⋯ W_0) x`.
2. **Upper and lower layer compositions (`lowerComp`, `upperComp`, `perturbedEval`)**:
   factorization $Z := \prod_{\ell=0}^{N-1} W_\ell$ and $L := \prod_{\ell=N+1}^{M-1} W_\ell$
   around a merged layer $N$, proving invariance of $Z$ and $L$ under single-layer weight updates
   $W_N \mapsto W_N + \delta$, factorized evaluation
   $h(x; \theta + \delta_N) = L (W_N + \delta) Z x$, and affine decomposition
   $h(x; \theta + \delta_N) = h(x; \theta) + L \delta Z x$.
3. **Feedforward ANN bridge (`toLinearANN`) and nonlinear first-order linearisation**:
   identification of `baseEval W` with zero-bias identity-activation
   `NeuralNetwork.ANN.realize` and Fréchet differentiability for smooth nonlinear downstream maps.

## Main declarations

- `Papers.arxiv_2605_29101.ModelMerging.prefixProd`,
  `Papers.arxiv_2605_29101.ModelMerging.suffixProd`,
  `Papers.arxiv_2605_29101.ModelMerging.networkMatrix`,
  `Papers.arxiv_2605_29101.ModelMerging.lowerComp`,
  `Papers.arxiv_2605_29101.ModelMerging.upperComp`,
  `Papers.arxiv_2605_29101.ModelMerging.baseEval`,
  `Papers.arxiv_2605_29101.ModelMerging.perturbedEval`,
  `Papers.arxiv_2605_29101.ModelMerging.fineTunedEval`.
- `Papers.arxiv_2605_29101.ModelMerging.networkMatrix_eq_upperComp_mul_weight_mul_lowerComp`,
  `Papers.arxiv_2605_29101.ModelMerging.networkMatrix_update_eq`,
  `Papers.arxiv_2605_29101.ModelMerging.baseEval_eq_factorized`,
  `Papers.arxiv_2605_29101.ModelMerging.perturbedEval_eq_factorized`,
  `Papers.arxiv_2605_29101.ModelMerging.perturbedEval_eq_baseEval_add`.
- `Papers.arxiv_2605_29101.ModelMerging.toLinearANN`,
  `Papers.arxiv_2605_29101.ModelMerging.realize_toLinearANN`,
  `Papers.arxiv_2605_29101.ModelMerging.isLittleO_nonlinear_merge_linearisation`.

## Source correspondence

- `setup.tex`, Section 2 (lines 1–37):
  Equations (1)–(3), unnumbered factorized forms, and the nonlinear first-order linearisation
  paragraph.
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace Papers.arxiv_2605_29101.ModelMerging

section LinearNetwork

variable {M : ℕ} {dims : ℕ → ℕ}

/-- Left-accumulated product `W_{k-1} * ⋯ * W_0` of the first `k` weight matrices of an `M`-layer
linear network, mapping `ℝ^{dims 0}` to `ℝ^{dims k}`. -/
def prefixProd (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (k : ℕ) (hk : k ≤ M) : Matrix (Fin (dims k)) (Fin (dims 0)) ℝ :=
  match k with
  | 0 => 1
  | k + 1 => W ⟨k, hk⟩ * prefixProd W k (Nat.le_of_lt hk)

@[simp, grind =]
theorem prefixProd_zero
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (h0 : 0 ≤ M := Nat.zero_le M) :
    prefixProd W 0 h0 = 1 := rfl

@[simp, grind =]
theorem prefixProd_succ
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (k : ℕ) (hk : k + 1 ≤ M) :
    prefixProd W (k + 1) hk = W ⟨k, hk⟩ * prefixProd W k (Nat.le_of_lt hk) := rfl

/-- Right-accumulated product `W_{M-1} * ⋯ * W_k` of layers `k, ..., M - 1` of an `M`-layer linear
network, mapping `ℝ^{dims k}` to `ℝ^{dims M}`. -/
def suffixProd (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (k : ℕ) (hk : k ≤ M) : Matrix (Fin (dims M)) (Fin (dims k)) ℝ :=
  if hlt : k < M then
    suffixProd W (k + 1) hlt * W ⟨k, hlt⟩
  else
    have hEq : k = M := Nat.le_antisymm hk (Nat.not_lt.mp hlt)
    hEq ▸ (1 : Matrix (Fin (dims M)) (Fin (dims M)) ℝ)
termination_by M - k

theorem suffixProd_def
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (k : ℕ) (hk : k ≤ M) :
    suffixProd W k hk =
      if hlt : k < M then
        suffixProd W (k + 1) hlt * W ⟨k, hlt⟩
      else
        (Nat.le_antisymm hk (Nat.not_lt.mp hlt)) ▸
          (1 : Matrix (Fin (dims M)) (Fin (dims M)) ℝ) := by
  rw [suffixProd]

@[simp, grind =]
theorem suffixProd_self
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) :
    suffixProd W M le_rfl = 1 := by
  rw [suffixProd_def, dite_eq_right]
  intro hlt
  exact absurd hlt (lt_irrefl M)

@[simp, grind =]
theorem suffixProd_of_lt
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (k : ℕ) (hk : k < M) :
    suffixProd W k (Nat.le_of_lt hk) = suffixProd W (k + 1) hk * W ⟨k, hk⟩ := by
  rw [suffixProd_def, dite_eq_left]

/-- Total weight matrix `W_{M-1} * ⋯ * W_0` of an `M`-layer linear network. -/
def networkMatrix (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) :
    Matrix (Fin (dims M)) (Fin (dims 0)) ℝ :=
  prefixProd W M le_rfl

theorem networkMatrix_def
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) :
    networkMatrix W = prefixProd W M le_rfl := rfl

/-- Splitting identity: for every `k ≤ M`,
`suffixProd W k hk * prefixProd W k hk = networkMatrix W`. -/
theorem suffixProd_mul_prefixProd
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (k : ℕ) (hk : k ≤ M) :
    suffixProd W k hk * prefixProd W k hk = networkMatrix W := by
  induction hd : M - k generalizing k with
  | zero =>
    have hEq : k = M := by omega
    subst hEq
    rw [suffixProd_self, Matrix.one_mul, networkMatrix_def]
  | succ d ih =>
    have hlt : k < M := by omega
    rw [suffixProd_of_lt W k hlt, Matrix.mul_assoc, ← prefixProd_succ W k hlt]
    exact ih (k + 1) hlt (by omega)

/-- Lower composition `Z := ∏_{ℓ < N} W_ℓ` mapping network inputs to the input space of layer `N`.
-/
def lowerComp (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) : Matrix (Fin (dims N.val)) (Fin (dims 0)) ℝ :=
  prefixProd W N.val (Nat.le_of_lt N.isLt)

theorem lowerComp_def
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) :
    lowerComp W N = prefixProd W N.val (Nat.le_of_lt N.isLt) := rfl

/-- At the first layer `N = 0`, the lower composition is the identity matrix `1`. -/
theorem lowerComp_zero {M' : ℕ}
    (W : ∀ ℓ : Fin (M' + 1), Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) :
    lowerComp W ⟨0, Nat.zero_lt_succ M'⟩ = 1 := rfl

/-- Upper composition `L := ∏_{ℓ > N} W_ℓ` mapping the output space of layer `N` to network
outputs. -/
def upperComp (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) : Matrix (Fin (dims M)) (Fin (dims (N.val + 1))) ℝ :=
  suffixProd W (N.val + 1) N.isLt

theorem upperComp_def
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) :
    upperComp W N = suffixProd W (N.val + 1) N.isLt := rfl

@[simp, grind =]
theorem upperComp_last {M' : ℕ}
    (W : ∀ ℓ : Fin (M' + 1), Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) :
    upperComp W ⟨M', Nat.lt_succ_self M'⟩ = 1 :=
  suffixProd_self W

/-- Factorization of the full linear network matrix around layer `N`:
`networkMatrix W = upperComp W N * W N * lowerComp W N` (`L * W_N * Z`). -/
theorem networkMatrix_eq_upperComp_mul_weight_mul_lowerComp
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) :
    networkMatrix W = upperComp W N * W N * lowerComp W N := by
  rw [upperComp_def, lowerComp_def, Matrix.mul_assoc]
  have hpref : W N * prefixProd W N.val (Nat.le_of_lt N.isLt) =
      prefixProd W (N.val + 1) N.isLt := rfl
  rw [hpref]
  exact (suffixProd_mul_prefixProd W (N.val + 1) N.isLt).symm

private lemma prefixProd_update_of_le
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (W' : Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ)
    (k : ℕ) (hk : k ≤ N.val) :
    prefixProd (Function.update W N W') k (hk.trans (Nat.le_of_lt N.isLt)) =
      prefixProd W k (hk.trans (Nat.le_of_lt N.isLt)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hne : (⟨k, hk.trans (Nat.le_of_lt N.isLt)⟩ : Fin M) ≠ N :=
      Fin.ne_of_val_ne (Nat.ne_of_lt hk)
    rw [prefixProd_succ, prefixProd_succ, Function.update_of_ne hne, ih (Nat.le_of_lt hk)]

private lemma suffixProd_update_of_gt
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (W' : Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ)
    (k : ℕ) (hk : N.val < k) (hkM : k ≤ M) :
    suffixProd (Function.update W N W') k hkM = suffixProd W k hkM := by
  induction hd : M - k generalizing k with
  | zero =>
    have hEq : k = M := by omega
    subst hEq
    rw [suffixProd_self, suffixProd_self]
  | succ d ih =>
    have hlt : k < M := by omega
    have hne : (⟨k, hlt⟩ : Fin M) ≠ N := Fin.ne_of_val_ne (Nat.ne_of_gt hk)
    rw [suffixProd_of_lt _ k hlt, suffixProd_of_lt _ k hlt, Function.update_of_ne hne,
      ih (k + 1) (Nat.lt_succ_of_lt hk) hlt (by omega)]

/-- Updating layer `N` leaves the lower composition `Z = lowerComp W N` unchanged. -/
@[simp, grind =]
theorem lowerComp_update
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (W' : Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ) :
    lowerComp (Function.update W N W') N = lowerComp W N :=
  prefixProd_update_of_le W N W' N.val le_rfl

/-- Updating layer `N` leaves the upper composition `L = upperComp W N` unchanged. -/
@[simp, grind =]
theorem upperComp_update
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (W' : Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ) :
    upperComp (Function.update W N W') N = upperComp W N :=
  suffixProd_update_of_gt W N W' (N.val + 1) (Nat.lt_succ_self N.val) N.isLt

/-- Perturbing layer `N` by `δ` produces the factorized network matrix
`upperComp W N * (W N + δ) * lowerComp W N`. -/
theorem networkMatrix_update_eq
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (δ : Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ) :
    networkMatrix (Function.update W N (W N + δ)) =
      upperComp W N * (W N + δ) * lowerComp W N := by
  rw [networkMatrix_eq_upperComp_mul_weight_mul_lowerComp (Function.update W N (W N + δ)) N,
    upperComp_update, lowerComp_update, Function.update_self]

/-- Base-model evaluation `h(x; θ) = W_{M-1} ⋯ W_0 x` on Euclidean input `x`. -/
noncomputable def baseEval
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    EuclideanSpace ℝ (Fin (dims M)) :=
  (networkMatrix W).toEuclideanLin x

theorem baseEval_def
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    baseEval W x = (networkMatrix W).toEuclideanLin x := rfl

/-- Single-layer perturbed model evaluation `h(x; θ + δ_N)` with residual `δ` at layer `N`. -/
noncomputable def perturbedEval
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (δ : Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    EuclideanSpace ℝ (Fin (dims M)) :=
  baseEval (Function.update W N (W N + δ)) x

theorem perturbedEval_def
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (δ : Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    perturbedEval W N δ x = baseEval (Function.update W N (W N + δ)) x := rfl

@[simp, grind =]
theorem perturbedEval_zero
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (x : EuclideanSpace ℝ (Fin (dims 0))) :
    perturbedEval W N 0 x = baseEval W x := by
  simp [perturbedEval_def]

/-- Fine-tuned model `k` evaluation `h^{(k)}(x) = L (W_N + δ_N^{(k)}) Z x`. -/
noncomputable def fineTunedEval {K : ℕ}
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (δ : Fin K → Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin (dims 0))) :
    EuclideanSpace ℝ (Fin (dims M)) :=
  perturbedEval W N (δ k) x

theorem fineTunedEval_def {K : ℕ}
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (δ : Fin K → Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin (dims 0))) :
    fineTunedEval W N δ k x = perturbedEval W N (δ k) x := rfl

private lemma mul_mul_toEuclideanLin {a b c d : ℕ}
    (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ) (C : Matrix (Fin c) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (A * B * C).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin (C.toEuclideanLin x)) := by
  rw [Matrix.mul_assoc, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  rfl

/-- Factorized form of the base model: `h(x; θ) = L W_N Z x`. -/
theorem baseEval_eq_factorized
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (x : EuclideanSpace ℝ (Fin (dims 0))) :
    baseEval W x =
      (upperComp W N).toEuclideanLin ((W N).toEuclideanLin ((lowerComp W N).toEuclideanLin x)) := by
  rw [baseEval_def, networkMatrix_eq_upperComp_mul_weight_mul_lowerComp W N, mul_mul_toEuclideanLin]

/-- Factorized form of a perturbed model: `h(x; θ + δ_N) = L (W_N + δ) Z x`. -/
theorem perturbedEval_eq_factorized
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (δ : Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    perturbedEval W N δ x =
      (upperComp W N).toEuclideanLin
        ((W N + δ).toEuclideanLin ((lowerComp W N).toEuclideanLin x)) := by
  rw [perturbedEval_def, baseEval_def, networkMatrix_update_eq, mul_mul_toEuclideanLin]

/-- Affine decomposition of single-layer perturbation:
`h(x; θ + δ_N) = h(x; θ) + L δ Z x`. -/
theorem perturbedEval_eq_baseEval_add
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (δ : Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    perturbedEval W N δ x =
      baseEval W x +
        (upperComp W N).toEuclideanLin (δ.toEuclideanLin ((lowerComp W N).toEuclideanLin x)) := by
  rw [perturbedEval_eq_factorized, baseEval_eq_factorized, map_add, LinearMap.add_apply, map_add]

end LinearNetwork

section ANNBridge

open NeuralNetwork

private lemma suffixProd_one_eq_networkMatrix_succ {M : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin (M + 1), Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) :
    suffixProd W 1 (Nat.succ_le_succ (Nat.zero_le M)) =
      networkMatrix (dims := fun k ↦ dims (k + 1)) (fun ℓ : Fin M ↦ W ℓ.succ) := by
  let dims' : ℕ → ℕ := fun k ↦ dims (k + 1)
  let tailW : ∀ ℓ : Fin M, Matrix (Fin (dims' (ℓ.val + 1))) (Fin (dims' ℓ.val)) ℝ :=
    fun ℓ ↦ W ℓ.succ
  have hgen : ∀ (k : ℕ) (hk : k ≤ M),
      suffixProd W (k + 1) (Nat.succ_le_succ hk) = suffixProd tailW k hk := by
    intro k hk
    induction hd : M - k generalizing k with
    | zero =>
      have hEq : k = M := by omega
      subst hEq
      rw [suffixProd_self, suffixProd_self]
    | succ d ih =>
      have hlt : k < M := by omega
      have hlt' : k + 1 < M + 1 := Nat.succ_lt_succ hlt
      rw [suffixProd_of_lt W (k + 1) hlt', suffixProd_of_lt tailW k hlt,
        ih (k + 1) hlt (by omega)]
      rfl
  have h1 := hgen 0 (Nat.zero_le M)
  have hsplit := suffixProd_mul_prefixProd tailW 0 (Nat.zero_le M)
  rw [prefixProd_zero, Matrix.mul_one] at hsplit
  exact h1.trans hsplit

/-- Converts an `(M + 1)`-layer linear weight family `W` into a zero-bias `NeuralNetwork.ANNChain`.
-/
def toLinearChain {M : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin (M + 1), Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) :
    ANNChain (dims 0) (dims (M + 1)) :=
  match M with
  | 0 => ANNChain.single ⟨W ⟨0, Nat.zero_lt_succ 0⟩, 0⟩
  | M + 1 =>
    ANNChain.cons ⟨W ⟨0, Nat.zero_lt_succ (M + 1)⟩, 0⟩
      (toLinearChain (dims := fun k ↦ dims (k + 1)) (fun ℓ : Fin (M + 1) ↦ W ℓ.succ))

private lemma toLinearChain_realize {M : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin (M + 1), Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (x : Fin (dims 0) → ℝ) :
    (toLinearChain W).realize id x = (networkMatrix W) *ᵥ x := by
  induction M generalizing dims with
  | zero =>
    simp [toLinearChain, AffineLayer.eval_def, networkMatrix_def]
  | succ M ih =>
    let dims' : ℕ → ℕ := fun k ↦ dims (k + 1)
    let tailW : ∀ ℓ : Fin (M + 1), Matrix (Fin (dims' (ℓ.val + 1))) (Fin (dims' ℓ.val)) ℝ :=
      fun ℓ ↦ W ℓ.succ
    let w0 : Matrix (Fin (dims 1)) (Fin (dims 0)) ℝ := W ⟨0, Nat.zero_lt_succ (M + 1)⟩
    have hsplit := suffixProd_mul_prefixProd W 1 (Nat.succ_le_succ (Nat.zero_le (M + 1)))
    have hpref1 : prefixProd W 1 (Nat.succ_le_succ (Nat.zero_le (M + 1))) = w0 := by
      rw [prefixProd_succ, prefixProd_zero, Matrix.mul_one]
    have hnet : networkMatrix W = networkMatrix tailW * w0 := by
      rw [← hsplit, suffixProd_one_eq_networkMatrix_succ, hpref1]
    rw [toLinearChain, ANNChain.realize_cons, multidimAct_id, AffineLayer.eval_def]
    dsimp only
    rw [add_zero, ih tailW, hnet, Matrix.mulVec_mulVec]

/-- Realizes an `(M + 1)`-layer linear weight family `W` as a zero-bias `NeuralNetwork.ANN`. -/
def toLinearANN {M : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin (M + 1), Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) :
    ANN where
  inDim := dims 0
  outDim := dims (M + 1)
  chain := toLinearChain W

@[simp, grind =]
theorem inDim_toLinearANN {M : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin (M + 1), Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) :
    (toLinearANN W).inDim = dims 0 := rfl

@[simp, grind =]
theorem outDim_toLinearANN {M : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin (M + 1), Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) :
    (toLinearANN W).outDim = dims (M + 1) := rfl

/-- Evaluating `toLinearANN W` with identity activation agrees identically with `baseEval W`. -/
theorem realize_toLinearANN {M : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin (M + 1), Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    WithLp.toLp 2 ((toLinearANN W).realize id x.ofLp) = baseEval W x := by
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_toLp]
  exact toLinearChain_realize W x.ofLp

end ANNBridge

section NonlinearLinearisation

/-- First-order linearisation around layer `N` for a general nonlinear downstream map
`hDown : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin c)` differentiable at the base hidden
activation `z₀ = (W_N * Z) x`: the residual `hDown (z₀ + v) - (hDown z₀ + L v)` is `o(v)` as
`v → 0`, where `L = fderiv ℝ hDown z₀`. -/
theorem isLittleO_nonlinear_merge_linearisation {d₀ rIn r c : ℕ}
    (Z : Matrix (Fin rIn) (Fin d₀) ℝ) (W_N : Matrix (Fin r) (Fin rIn) ℝ)
    (hDown : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin c))
    (x : EuclideanSpace ℝ (Fin d₀))
    (hDiff : DifferentiableAt ℝ hDown ((W_N * Z).toEuclideanLin x)) :
    (fun v : EuclideanSpace ℝ (Fin r) ↦
      hDown ((W_N * Z).toEuclideanLin x + v) -
        (hDown ((W_N * Z).toEuclideanLin x) +
          (fderiv ℝ hDown ((W_N * Z).toEuclideanLin x)) v)) =o[nhds 0]
      (fun v : EuclideanSpace ℝ (Fin r) ↦ v) := by
  let z₀ := (W_N * Z).toEuclideanLin x
  have htend : Tendsto (fun v : EuclideanSpace ℝ (Fin r) ↦ z₀ + v) (nhds 0) (nhds z₀) := by
    have h0 : Tendsto (fun v : EuclideanSpace ℝ (Fin r) ↦ z₀ + v) (nhds 0) (nhds (z₀ + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rwa [add_zero] at h0
  simpa only [z₀, Function.comp_def, add_sub_cancel_left, sub_add_eq_sub_sub] using
    hDiff.hasFDerivAt.isLittleO.comp_tendsto htend

end NonlinearLinearisation

end Papers.arxiv_2605_29101.ModelMerging
