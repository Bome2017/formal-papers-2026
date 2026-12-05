module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjukta Krishnagopal, "Spectral Graph
   Sparsification Preserves Representation Geometry in Graph Neural Networks", arXiv:2605.01136
   (v2), https://arxiv.org/abs/2605.01136. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01136.OneLayerTraining

/-!
# Multilayer GNN Parameter Space, Forward/Backward States, and Training Objective

This module formalizes the multilayer polynomial-filter GNN parameter space equipped with the
product Frobenius norm and inner product, relative parameter gap, preactivations, backpropagated
state gradients, squared Frobenius training objective, block weight gradients using `deriv (σ k)`,
and full-batch gradient-descent iterates from Sanjukta Krishnagopal, *Spectral Graph Sparsification
Preserves Representation Geometry in Graph Neural Networks* (`arXiv:2605.01136v2`), under standard
Lean axioms.

## Main declarations

* `ParamTuple`, `paramFrobNorm`, `paramFrobInner`, `ParamTupleFin`, `relativeParamGap`:
  multilayer weight parameter tuples, product Frobenius norm and inner product, finite-layer
  Euclidean product space, and relative parameter gap.
* `gnnPreactivation`, `gnnBackpropDelta`, `multilayerLoss`, `multilayerGrad`, `multilayerGDIter`,
  `multilayerLossFin`, `multilayerGradFin`, `gnnHidden_congr_lt`: multilayer forward/backward
  states, loss, exact weight-block gradients using `deriv (σ k)`, gradient-descent trajectory,
  and finite-layer restriction/congruence lemmas.

## Source correspondence

* Section 2.5, Section 3.3, and Appendix A.7 (`\label{app:multilayer_training_stability}`,
  Equations (14)–(17), `\label{eq:app_multilayer_forward_dense}`,
  `\label{eq:app_multilayer_forward_sparse}`, `\label{eq:app_delta_recursion}`,
  `\label{eq:app_multilayer_weight_gradient}`): `ParamTuple`, `paramFrobNorm`, `relativeParamGap`,
  `gnnPreactivation`, `gnnBackpropDelta`, `multilayerLoss`, `multilayerGrad`, `multilayerGDIter`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_01136

open Matrix WithLp
open scoped BigOperators Matrix InnerProductSpace

/-! ### Multilayer Parameter Space, Product Frobenius Norm, and Inner Product -/

/-- A multilayer weight parameter tuple `Θ = (W_0, W_1, …)` with layer dimensions
`d k × d (k + 1)`. -/
abbrev ParamTuple (d : ℕ → ℕ) : Type :=
  ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d (k + 1))) ℝ

/-- The product Frobenius norm `‖Θ‖_F = (∑_{k=0}^{K-1} ‖W_k‖_F^2)^{1/2}` on the first `K`
layers. -/
def paramFrobNorm {d : ℕ → ℕ} (K : ℕ) (Θ : ParamTuple d) : ℝ :=
  Real.sqrt (∑ k ∈ Finset.range K, frobNorm (Θ k) ^ 2)

/-- Definitional unfolding of `paramFrobNorm`. -/
theorem paramFrobNorm_def {d : ℕ → ℕ} (K : ℕ) (Θ : ParamTuple d) :
    paramFrobNorm K Θ = Real.sqrt (∑ k ∈ Finset.range K, frobNorm (Θ k) ^ 2) := by
  rfl

/-- The product Frobenius inner product `⟪Θ, Φ⟫_F = ∑_{k=0}^{K-1} ⟪W_k, V_k⟫_F` on the first `K`
layers. -/
def paramFrobInner {d : ℕ → ℕ} (K : ℕ) (Θ Φ : ParamTuple d) : ℝ :=
  ∑ k ∈ Finset.range K, frobInner (Θ k) (Φ k)

/-- Definitional unfolding of `paramFrobInner`. -/
theorem paramFrobInner_def {d : ℕ → ℕ} (K : ℕ) (Θ Φ : ParamTuple d) :
    paramFrobInner K Θ Φ = ∑ k ∈ Finset.range K, frobInner (Θ k) (Φ k) := by
  rfl

/-- The product Frobenius norm of the difference of two parameter tuples `Θ` and `Φ`. -/
abbrev paramDiffFrobNorm {d : ℕ → ℕ} (K : ℕ) (Θ Φ : ParamTuple d) : ℝ :=
  paramFrobNorm K (Θ - Φ)

/-- The product Frobenius norm is nonnegative. -/
theorem paramFrobNorm_nonneg {d : ℕ → ℕ} (K : ℕ) (Θ : ParamTuple d) :
    0 ≤ paramFrobNorm K Θ :=
  Real.sqrt_nonneg _

/-- The squared product Frobenius norm equals the sum of squared layer Frobenius norms. -/
theorem paramFrobNorm_sq {d : ℕ → ℕ} (K : ℕ) (Θ : ParamTuple d) :
    paramFrobNorm K Θ ^ 2 = ∑ k ∈ Finset.range K, frobNorm (Θ k) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The product Frobenius norm of the zero parameter tuple is zero. -/
@[simp, grind =]
theorem paramFrobNorm_zero {d : ℕ → ℕ} (K : ℕ) : paramFrobNorm K (0 : ParamTuple d) = 0 := by
  simp [paramFrobNorm]

/-- The product Frobenius norm is invariant under negation. -/
@[simp, grind =]
theorem paramFrobNorm_neg {d : ℕ → ℕ} (K : ℕ) (Θ : ParamTuple d) :
    paramFrobNorm K (-Θ) = paramFrobNorm K Θ := by
  simp [paramFrobNorm]

/-- The product Frobenius norm of a difference is symmetric. -/
theorem paramFrobNorm_sub_comm {d : ℕ → ℕ} (K : ℕ) (Θ Φ : ParamTuple d) :
    paramFrobNorm K (Θ - Φ) = paramFrobNorm K (Φ - Θ) := by
  rw [← paramFrobNorm_neg K (Θ - Φ), neg_sub]

/-- The product Frobenius norm is homogeneous with respect to real scalar multiplication. -/
theorem paramFrobNorm_smul {d : ℕ → ℕ} (K : ℕ) (c : ℝ) (Θ : ParamTuple d) :
    paramFrobNorm K (c • Θ) = |c| * paramFrobNorm K Θ := by
  refine (sq_eq_sq₀ (paramFrobNorm_nonneg K (c • Θ))
    (mul_nonneg (abs_nonneg c) (paramFrobNorm_nonneg K Θ))).mp ?_
  rw [paramFrobNorm_sq, mul_pow, sq_abs, paramFrobNorm_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change frobNorm (c • Θ k) ^ 2 = c ^ 2 * frobNorm (Θ k) ^ 2
  rw [frobNorm_smul, mul_pow, sq_abs]

/-- Each layer block `Θ k` (`k < K`) is bounded in Frobenius norm by `paramFrobNorm K Θ`. -/
theorem frobNorm_le_paramFrobNorm {d : ℕ → ℕ} {K k : ℕ} (hk : k < K) (Θ : ParamTuple d) :
    frobNorm (Θ k) ≤ paramFrobNorm K Θ := by
  refine (sq_le_sq₀ (frobNorm_nonneg (Θ k)) (paramFrobNorm_nonneg K Θ)).mp ?_
  rw [paramFrobNorm_sq]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (frobNorm (Θ i))) (Finset.mem_range.mpr hk)

private theorem sum_sq_le_sq_sum_range (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (K : ℕ) :
    ∑ k ∈ Finset.range K, f k ^ 2 ≤ (∑ k ∈ Finset.range K, f k) ^ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsum : 0 ≤ ∑ k ∈ Finset.range K, f k := Finset.sum_nonneg fun k _ ↦ hf k
    have hfk : 0 ≤ f K := hf K
    nlinarith

/-- The product Frobenius norm is bounded above by the sum of the layer Frobenius norms. -/
theorem paramFrobNorm_le_sum_frobNorm {d : ℕ → ℕ} (K : ℕ) (Θ : ParamTuple d) :
    paramFrobNorm K Θ ≤ ∑ k ∈ Finset.range K, frobNorm (Θ k) := by
  refine (sq_le_sq₀ (paramFrobNorm_nonneg K Θ)
    (Finset.sum_nonneg fun k _ ↦ frobNorm_nonneg (Θ k))).mp ?_
  rw [paramFrobNorm_sq]
  exact sum_sq_le_sq_sum_range (fun k ↦ frobNorm (Θ k)) (fun k ↦ frobNorm_nonneg (Θ k)) K

/-- The sum of the layer Frobenius norms is bounded by `√K ‖Θ‖_F`. -/
theorem sum_frobNorm_le_sqrt_mul_paramFrobNorm {d : ℕ → ℕ} (K : ℕ) (Θ : ParamTuple d) :
    ∑ k ∈ Finset.range K, frobNorm (Θ k) ≤ Real.sqrt (K : ℝ) * paramFrobNorm K Θ := by
  refine (sq_le_sq₀ (Finset.sum_nonneg fun k _ ↦ frobNorm_nonneg (Θ k))
    (mul_nonneg (Real.sqrt_nonneg _) (paramFrobNorm_nonneg K Θ))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K), paramFrobNorm_sq]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
    (fun _ ↦ (1 : ℝ)) (fun k ↦ frobNorm (Θ k))

/-- Triangle inequality for the product Frobenius norm on `ParamTuple d`. -/
theorem paramFrobNorm_add_le {d : ℕ → ℕ} (K : ℕ) (Θ Φ : ParamTuple d) :
    paramFrobNorm K (Θ + Φ) ≤ paramFrobNorm K Θ + paramFrobNorm K Φ := by
  refine (sq_le_sq₀ (paramFrobNorm_nonneg K (Θ + Φ))
    (add_nonneg (paramFrobNorm_nonneg K Θ) (paramFrobNorm_nonneg K Φ))).mp ?_
  rw [paramFrobNorm_sq]
  have hcs : ∑ k ∈ Finset.range K, frobNorm (Θ k) * frobNorm (Φ k) ≤
      paramFrobNorm K Θ * paramFrobNorm K Φ := by
    refine (sq_le_sq₀
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))
      (mul_nonneg (paramFrobNorm_nonneg K Θ) (paramFrobNorm_nonneg K Φ))).mp ?_
    rw [mul_pow, paramFrobNorm_sq, paramFrobNorm_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
      (fun k ↦ frobNorm (Θ k)) (fun k ↦ frobNorm (Φ k))
  have hterm : ∑ k ∈ Finset.range K, frobNorm ((Θ + Φ) k) ^ 2 ≤
      ∑ k ∈ Finset.range K, (frobNorm (Θ k) + frobNorm (Φ k)) ^ 2 :=
    Finset.sum_le_sum fun k _ ↦
      pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_add_le (Θ k) (Φ k)) 2
  simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at hterm
  have hsq1 := paramFrobNorm_sq K Θ
  have hsq2 := paramFrobNorm_sq K Φ
  nlinarith

/-- Triangle inequality for differences in the product Frobenius norm on `ParamTuple d`. -/
theorem paramFrobNorm_sub_le {d : ℕ → ℕ} (K : ℕ) (Θ Φ : ParamTuple d) :
    paramFrobNorm K (Θ - Φ) ≤ paramFrobNorm K Θ + paramFrobNorm K Φ := by
  simpa only [sub_eq_add_neg, paramFrobNorm_neg] using paramFrobNorm_add_le K Θ (-Φ)

/-- Relative parameter gap `‖Θ - Θtilde‖_F / ‖Θ‖_F` comparing dense and sparse trajectories
(Section 3.3). -/
def relativeParamGap {d : ℕ → ℕ} (K : ℕ) (Θ Θtilde : ParamTuple d) : ℝ :=
  paramFrobNorm K (Θ - Θtilde) / paramFrobNorm K Θ

/-- Definitional unfolding of `relativeParamGap`. -/
theorem relativeParamGap_def {d : ℕ → ℕ} (K : ℕ) (Θ Θtilde : ParamTuple d) :
    relativeParamGap K Θ Θtilde = paramFrobNorm K (Θ - Θtilde) / paramFrobNorm K Θ := by
  rfl

/-- The relative parameter gap is always nonnegative. -/
theorem relativeParamGap_nonneg {d : ℕ → ℕ} (K : ℕ) (Θ Θtilde : ParamTuple d) :
    0 ≤ relativeParamGap K Θ Θtilde :=
  div_nonneg (paramFrobNorm_nonneg K _) (paramFrobNorm_nonneg K _)

/-- The relative parameter gap between identical parameter trajectories is zero. -/
@[simp, grind =]
theorem relativeParamGap_self {d : ℕ → ℕ} (K : ℕ) (Θ : ParamTuple d) :
    relativeParamGap K Θ Θ = 0 := by
  simp [relativeParamGap]

/-- Finite-layer parameter space `∏_{k=0}^{K-1} ℝ^{d_k × d_{k+1}}` equipped with the `L^2`
product Frobenius inner product (`PiLp 2`). -/
abbrev ParamTupleFin (d : ℕ → ℕ) (K : ℕ) : Type :=
  PiLp 2 (fun k : Fin K ↦ Matrix (Fin (d k.1)) (Fin (d (k.1 + 1))) ℝ)

/-- Embed a `K`-layer `ParamTupleFin d K` into `ParamTuple d` by zero-padding layers `k ≥ K`. -/
def paramTupleOfFin {d : ℕ → ℕ} {K : ℕ} (Θ : ParamTupleFin d K) : ParamTuple d :=
  fun k ↦ if h : k < K then Θ.ofLp ⟨k, h⟩ else 0

/-- Restrict a `ParamTuple d` to its first `K` layers in `ParamTupleFin d K`. -/
def paramTupleToFin {d : ℕ → ℕ} (K : ℕ) (Θ : ParamTuple d) : ParamTupleFin d K :=
  WithLp.toLp 2 fun k : Fin K ↦ Θ k.1

@[simp, grind =]
theorem paramTupleOfFin_of_lt {d : ℕ → ℕ} {K k : ℕ} (Θ : ParamTupleFin d K) (hk : k < K) :
    paramTupleOfFin Θ k = Θ.ofLp ⟨k, hk⟩ := by
  simp [paramTupleOfFin, hk]

@[simp, grind =]
theorem paramTupleToFin_apply {d : ℕ → ℕ} (K : ℕ) (Θ : ParamTuple d) (k : Fin K) :
    (paramTupleToFin K Θ).ofLp k = Θ k.1 := by
  rfl

/-! ### Multilayer Preactivations, Backpropagated State Gradients, and Weight Gradients -/

section MultilayerDefinitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Preactivation matrix `U_k = p_k(L) H^{(k)} W_k` at layer `k` of a multilayer GNN. -/
def gnnPreactivation (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ)
    (Θ : ParamTuple d) (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) (k : ℕ) :
    Matrix V (Fin (d (k + 1))) ℝ :=
  polyFilter (p k) L * gnnHidden d p σ Θ L X k * Θ k

/-- Definitional unfolding of `gnnPreactivation`. -/
theorem gnnPreactivation_def (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ)
    (Θ : ParamTuple d) (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) (k : ℕ) :
    gnnPreactivation d p σ Θ L X k = polyFilter (p k) L * gnnHidden d p σ Θ L X k * Θ k := by
  rfl

/-- Backpropagated state gradients `Δ_k` for a `K`-layer polynomial-filter GNN, using the exact
derivative `deriv (σ k)` directly (Appendix A.7, Equation (16)). -/
def gnnBackpropDelta (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ)
    (Θ : ParamTuple d) (K : ℕ) (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ)
    (Y : Matrix V (Fin (d K)) ℝ) (k : ℕ) : Matrix V (Fin (d k)) ℝ :=
  if _hk : k < K then
    (polyFilter (p k) L)ᵀ *
      ((gnnBackpropDelta d p σ Θ K L X Y (k + 1) ⊙
        (gnnPreactivation d p σ Θ L X k).map (deriv (σ k))) * (Θ k)ᵀ)
  else if h_eq : k = K then h_eq ▸ (gnnFinal d p σ Θ K L X - Y)
  else 0
termination_by K - k

/-- At the output layer `k = K`, the backpropagated state gradient equals `H^{(K)} - Y`. -/
@[simp, grind =]
theorem gnnBackpropDelta_self (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ)
    (Θ : ParamTuple d) (K : ℕ) (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ)
    (Y : Matrix V (Fin (d K)) ℝ) :
    gnnBackpropDelta d p σ Θ K L X Y K = gnnFinal d p σ Θ K L X - Y := by
  rw [gnnBackpropDelta]
  simp

/-- For any hidden layer `k < K`, `Δ_k = p_k(L)ᵀ ((Δ_{k+1} ⊙ σ_k'(U_k)) W_kᵀ)`. -/
@[simp, grind =]
theorem gnnBackpropDelta_of_lt (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ)
    (Θ : ParamTuple d) (K : ℕ) (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ)
    (Y : Matrix V (Fin (d K)) ℝ) {k : ℕ} (hk : k < K) :
    gnnBackpropDelta d p σ Θ K L X Y k =
      (polyFilter (p k) L)ᵀ *
        ((gnnBackpropDelta d p σ Θ K L X Y (k + 1) ⊙
          (gnnPreactivation d p σ Θ L X k).map (deriv (σ k))) * (Θ k)ᵀ) := by
  rw [gnnBackpropDelta]
  simp [hk]

/-- Squared Frobenius training objective `J(Θ; L) = (1/2) ‖H^{(K)} - Y‖_F^2`. -/
def multilayerLoss (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (K : ℕ)
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) (Y : Matrix V (Fin (d K)) ℝ)
    (Θ : ParamTuple d) : ℝ :=
  (1 / 2 : ℝ) * frobNorm (gnnFinal d p σ Θ K L X - Y) ^ 2

/-- Definitional unfolding of `multilayerLoss`. -/
theorem multilayerLoss_def (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (K : ℕ)
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) (Y : Matrix V (Fin (d K)) ℝ)
    (Θ : ParamTuple d) :
    multilayerLoss d p σ K L X Y Θ =
      (1 / 2 : ℝ) * frobNorm (gnnFinal d p σ Θ K L X - Y) ^ 2 := by
  rfl

/-- The multilayer squared Frobenius loss is always nonnegative. -/
theorem multilayerLoss_nonneg (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (K : ℕ)
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) (Y : Matrix V (Fin (d K)) ℝ)
    (Θ : ParamTuple d) : 0 ≤ multilayerLoss d p σ K L X Y Θ :=
  mul_nonneg (by norm_num) (sq_nonneg _)

/-- Full multilayer parameter gradient `∇_Θ J(Θ; L)` using `deriv (σ k)` directly
(Appendix A.7, Equation (17)). -/
def multilayerGrad (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (K : ℕ)
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) (Y : Matrix V (Fin (d K)) ℝ)
    (Θ : ParamTuple d) : ParamTuple d :=
  fun k ↦
    if k < K then
      (gnnHidden d p σ Θ L X k)ᵀ * (polyFilter (p k) L)ᵀ *
        (gnnBackpropDelta d p σ Θ K L X Y (k + 1) ⊙
          (gnnPreactivation d p σ Θ L X k).map (deriv (σ k)))
    else 0

/-- For `k < K`, the `k`-th block of `multilayerGrad` is
`(H^{(k)})ᵀ p_k(L)ᵀ (Δ_{k+1} ⊙ σ_k'(U_k))`. -/
@[simp, grind =]
theorem multilayerGrad_apply_of_lt (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (K : ℕ)
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) (Y : Matrix V (Fin (d K)) ℝ)
    (Θ : ParamTuple d) {k : ℕ} (hk : k < K) :
    multilayerGrad d p σ K L X Y Θ k =
      (gnnHidden d p σ Θ L X k)ᵀ * (polyFilter (p k) L)ᵀ *
        (gnnBackpropDelta d p σ Θ K L X Y (k + 1) ⊙
          (gnnPreactivation d p σ Θ L X k).map (deriv (σ k))) := by
  simp [multilayerGrad, hk]

/-- Full-batch gradient-descent trajectory `Θ^{t+1} = Θ^t - η ∇_Θ J(Θ^t; L)`. -/
def multilayerGDIter (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (K : ℕ)
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) (Y : Matrix V (Fin (d K)) ℝ)
    (η : ℝ) (Θ₀ : ParamTuple d) : ℕ → ParamTuple d
  | 0 => Θ₀
  | t + 1 =>
    let Θ_t := multilayerGDIter d p σ K L X Y η Θ₀ t
    Θ_t - η • multilayerGrad d p σ K L X Y Θ_t

/-- At step `0`, the multilayer gradient-descent iterate equals `Θ₀`. -/
@[simp, grind =]
theorem multilayerGDIter_zero (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (K : ℕ)
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) (Y : Matrix V (Fin (d K)) ℝ)
    (η : ℝ) (Θ₀ : ParamTuple d) :
    multilayerGDIter d p σ K L X Y η Θ₀ 0 = Θ₀ := by
  rfl

/-- At step `t + 1`, the multilayer gradient-descent iterate performs a gradient step from
`t`. -/
@[simp, grind =]
theorem multilayerGDIter_succ (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (K : ℕ)
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) (Y : Matrix V (Fin (d K)) ℝ)
    (η : ℝ) (Θ₀ : ParamTuple d) (t : ℕ) :
    multilayerGDIter d p σ K L X Y η Θ₀ (t + 1) =
      multilayerGDIter d p σ K L X Y η Θ₀ t -
        η • multilayerGrad d p σ K L X Y (multilayerGDIter d p σ K L X Y η Θ₀ t) := by
  rfl

/-- Multilayer squared Frobenius training objective restricted to `ParamTupleFin d K`. -/
def multilayerLossFin (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (K : ℕ)
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) (Y : Matrix V (Fin (d K)) ℝ)
    (Θ : ParamTupleFin d K) : ℝ :=
  multilayerLoss d p σ K L X Y (paramTupleOfFin Θ)

/-- Definitional unfolding of `multilayerLossFin`. -/
@[simp, grind =]
theorem multilayerLossFin_def (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (K : ℕ)
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) (Y : Matrix V (Fin (d K)) ℝ)
    (Θ : ParamTupleFin d K) :
    multilayerLossFin d p σ K L X Y Θ = multilayerLoss d p σ K L X Y (paramTupleOfFin Θ) := by
  rfl

/-- Multilayer backpropagation gradient restricted to `ParamTupleFin d K`. -/
def multilayerGradFin (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (K : ℕ)
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) (Y : Matrix V (Fin (d K)) ℝ)
    (Θ : ParamTupleFin d K) : ParamTupleFin d K :=
  paramTupleToFin K (multilayerGrad d p σ K L X Y (paramTupleOfFin Θ))

/-- Definitional unfolding of `multilayerGradFin`. -/
@[simp, grind =]
theorem multilayerGradFin_def (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (K : ℕ)
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) (Y : Matrix V (Fin (d K)) ℝ)
    (Θ : ParamTupleFin d K) :
    multilayerGradFin d p σ K L X Y Θ =
      paramTupleToFin K (multilayerGrad d p σ K L X Y (paramTupleOfFin Θ)) := by
  rfl

/-- `gnnHidden` at layer `k` depends only on weight blocks `j < k`. -/
theorem gnnHidden_congr_lt (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ)
    {Θ Φ : ParamTuple d} (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ) {k : ℕ}
    (h : ∀ j < k, Θ j = Φ j) :
    gnnHidden d p σ Θ L X k = gnnHidden d p σ Φ L X k := by
  induction k with
  | zero => simp only [gnnHidden_zero]
  | succ k ih =>
    rw [gnnHidden_succ, gnnHidden_succ, ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)),
      h k (Nat.lt_succ_self k)]

end MultilayerDefinitions

end Papers.arxiv_2605_01136
