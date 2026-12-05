module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Sittoni, Emanuele Zangrando, Angelo
   A. Casulli, Nicola Guglielmi, Francesco Tudisco, "Neural-HSS: Hierarchical Semi-Separable
   Neural PDE Solver", arXiv:2602.18248 (v1), https://arxiv.org/abs/2602.18248. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal
public import Papers.arxiv_2602_18248.Defs
public import Papers.arxiv_2602_18248.HSSStructure

import Mathlib.Algebra.Polynomial.Roots

/-!
# Neural-HSS Modal Layers, CP Lifting, and Universal Approximation (`arXiv:2602.18248v1`)

Multi-dimensional modal-product HSS layers, parameter-efficiency bounds against dense multi-mode
tensor maps, Canonical Polyadic (CP) lifting and projection operators for multi-channel PDE
systems, non-polynomiality of `LeakyReLU_α` for `α ≠ 1`, and universal approximation on compact
subsets of `ℝ^d` for *Neural-HSS: Hierarchical Semi-Separable Neural PDE Solver*
(`arXiv:2602.18248v1`), verified under standard Lean axioms.

## Main declarations

- **Multi-dimensional modal-product HSS layers**: `modalProd_apply_eq`,
  `ndimHSSLayer_eq_sum_seqModeProd`, `ndimHSSLayer_outerProd`, `ndimHSSLayer_fin_one_apply`,
  `ndimHSSLayer_one_apply`, `ndimHSSLayer_one_vec`, `ndimHSSLayerLinearMap`,
  `balancedHSSTreeParamCount`, `TelescopicDecomp.paramCount_eq_balancedHSSTreeParamCount`,
  `ndimHSSUniformParamBound`, `sum_paramCount_ndimHSSLayer_le_uniformParamBound`,
  `denseTensorMapParamCount`, `ndimHSSUniformParamBound_le_pow`,
  `ndimHSSUniformParamBound_lt_pow`, and `ndimHSSUniformParamBound_poisson3d_lt`.
- **CP lifting and projection for PDE systems**: `cpLiftingMap_eq_sum_frobeniusInner`,
  `cpLiftingMap_outerProd`, `cpLiftingMapLinearMap`, `cpLiftingParamCount`,
  `denseLiftingParamCount`, `cpLiftingParamCount_le_denseLiftingParamCount`, and
  `cpLiftingParamCount_pde3d_twoChannel_lt`.
- **Universal approximation of Neural-HSS**: `leakyRelu_not_isPolynomialFun`,
  `leakyRelu_one_isPolynomialFun`, `leakyRelu_isPolynomialFun_iff`,
  `hssNetEval_leaf_realize_singleHiddenLayerMulti`, `neuralHSS_universal_approx_compact`,
  `neuralHSS_universal_approx_euclidVec_compact`, `neuralHSS_deep_universal_approx_compact`, and
  `not_neuralHSS_approx_sq_of_slopes_one`.

## Source correspondence

From `arxiv_preprint.tex`:
- `\label{sec:model_overview}`, `\label{def:modal_product}`, `\label{eq:ndimHSS_layer}`, and
  `\label{tab:3d_poisson_hyper}`: `modalProd_apply_eq`, `ndimHSSLayer_eq_sum_seqModeProd`,
  `ndimHSSLayer_one_apply`, `ndimHSSLayerLinearMap`, `balancedHSSTreeParamCount`,
  `TelescopicDecomp.paramCount_eq_balancedHSSTreeParamCount`, `ndimHSSUniformParamBound`,
  `sum_paramCount_ndimHSSLayer_le_uniformParamBound`, `ndimHSSUniformParamBound_le_pow`, and
  `ndimHSSUniformParamBound_poisson3d_lt`.
- Appendix E (`Lifting for system of PDEs`): `cpLiftingMap_eq_sum_frobeniusInner`,
  `cpLiftingMapLinearMap`, `cpLiftingParamCount`, and `denseLiftingParamCount`.
- Contribution 1, `\label{fig:model_diagram}`, and Section 2.2 (universal approximation):
  `leakyRelu_not_isPolynomialFun`, `leakyRelu_one_isPolynomialFun`,
  `neuralHSS_universal_approx_compact`, `neuralHSS_universal_approx_euclidVec_compact`, and
  `neuralHSS_deep_universal_approx_compact`.
-/

public section

namespace Papers.arxiv_2602_18248

open scoped Matrix

/-! ### 1. Multi-Dimensional Modal-Product HSS Layers and Parameter Efficiency -/

section NdimHSSLayer

/-- Fiber contraction formula for `modalProd`: the `k`-th modal product contracts mode `k` of `G`
against the rows of `M` while leaving all other mode indices fixed. -/
theorem modalProd_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (k : ι) {m : ℕ}
    (M : Matrix (Fin m) (Fin (n k)) ℝ) (G : ((d : ι) → Fin (n d)) → ℝ)
    (i : (d : ι) → Fin (Function.update n k m d)) :
    modalProd k M G i = ∑ j : Fin (n k),
      G (Matrix.updateModeIndex k i j) * M (Fin.cast (Function.update_self k m n) (i k)) j := by
  exact (Matrix.modeProd_apply k M G i).trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Equivalence between `ndimHSSLayer` (all-mode multilinear contraction) and the sequential
`m`-fold modal product `Matrix.seqModeProd` across modes `0, …, m - 1`. -/
theorem ndimHSSLayer_eq_sum_seqModeProd {m d rOut : ℕ}
    (W : Fin rOut → Fin m → Matrix (Fin d) (Fin d) ℝ) (Z : (Fin m → Fin d) → ℝ) :
    ndimHSSLayer W Z = ∑ k : Fin rOut,
      Matrix.castDimTensor (Matrix.seqModeProdDim_self (fun _ ↦ d) (fun _ ↦ d))
        (Matrix.seqModeProd (W k) Z m le_rfl) := by
  rw [ndimHSSLayer_def]
  exact Finset.sum_congr rfl fun k _ ↦ (Matrix.seqModeProd_eq_multilinearContract (W k) Z).symm

/-- Action of `ndimHSSLayer` on a rank-one separable tensor `Matrix.outerProd u`: each outer-rank
summand applies the one-dimensional factor matrices `W k j` independently along every mode `j`. -/
theorem ndimHSSLayer_outerProd {m d rOut : ℕ}
    (W : Fin rOut → Fin m → Matrix (Fin d) (Fin d) ℝ) (u : Fin m → Fin d → ℝ) :
    ndimHSSLayer W (Matrix.outerProd u) =
      ∑ k : Fin rOut, Matrix.outerProd fun j ↦ W k j *ᵥ u j := by
  rw [ndimHSSLayer_def]
  exact Finset.sum_congr rfl fun k _ ↦ Matrix.multilinearContract_outerProd (W k) u

/-- In one spatial dimension (`m = 1`), `ndimHSSLayer` sums standard matrix-vector products
`W k 0 *ᵥ _` over `k : Fin rOut`. -/
theorem ndimHSSLayer_fin_one_apply {d rOut : ℕ}
    (W : Fin rOut → Fin 1 → Matrix (Fin d) (Fin d) ℝ) (Z : (Fin 1 → Fin d) → ℝ)
    (idx : Fin 1 → Fin d) :
    ndimHSSLayer W Z idx = ∑ k : Fin rOut, (W k 0 *ᵥ fun j ↦ Z (fun _ ↦ j)) (idx 0) := by
  rw [ndimHSSLayer_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.multilinearContract_apply, Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun θ ↦ ?_
  have hθ : (fun _ : Fin 1 ↦ θ 0) = θ := funext fun s ↦ congrArg θ (Subsingleton.elim 0 s)
  simp [hθ]

/-- One-dimensional single-term specialization (`m = 1, rOut = 1`): `ndimHSSLayer` reduces to
standard matrix-vector multiplication by `W 0 0`. -/
theorem ndimHSSLayer_one_apply {d : ℕ} (W : Fin 1 → Fin 1 → Matrix (Fin d) (Fin d) ℝ)
    (Z : (Fin 1 → Fin d) → ℝ) (idx : Fin 1 → Fin d) :
    ndimHSSLayer W Z idx = (W 0 0 *ᵥ fun j ↦ Z (fun _ ↦ j)) (idx 0) := by
  rw [ndimHSSLayer_fin_one_apply, Fin.sum_univ_one]

/-- Vector-level one-dimensional specialization (`m = 1, rOut = 1`): embedding `z : Fin d → ℝ`
as a 1-mode tensor and reading out the single mode recovers `W 0 0 *ᵥ z`. -/
theorem ndimHSSLayer_one_vec {d : ℕ} (W : Fin 1 → Fin 1 → Matrix (Fin d) (Fin d) ℝ)
    (z : Fin d → ℝ) :
    (fun i ↦ ndimHSSLayer W (fun idx ↦ z (idx 0)) (fun _ ↦ i)) = W 0 0 *ᵥ z := by
  ext i; rw [ndimHSSLayer_one_apply]

/-- `ndimHSSLayer W` maps the zero tensor `0` to `0`. -/
@[simp, grind =] theorem ndimHSSLayer_zero {m d rOut : ℕ}
    (W : Fin rOut → Fin m → Matrix (Fin d) (Fin d) ℝ) : ndimHSSLayer W 0 = 0 := by
  rw [ndimHSSLayer_def]; simp

/-- `ndimHSSLayer W` preserves tensor addition. -/
theorem ndimHSSLayer_add {m d rOut : ℕ} (W : Fin rOut → Fin m → Matrix (Fin d) (Fin d) ℝ)
    (Z₁ Z₂ : (Fin m → Fin d) → ℝ) :
    ndimHSSLayer W (Z₁ + Z₂) = ndimHSSLayer W Z₁ + ndimHSSLayer W Z₂ := by
  rw [ndimHSSLayer_def, ndimHSSLayer_def, ndimHSSLayer_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ Matrix.multilinearContract_add (W k) Z₁ Z₂

/-- `ndimHSSLayer W` commutes with scalar multiplication. -/
theorem ndimHSSLayer_smul {m d rOut : ℕ} (W : Fin rOut → Fin m → Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (Z : (Fin m → Fin d) → ℝ) :
    ndimHSSLayer W (c • Z) = c • ndimHSSLayer W Z := by
  rw [ndimHSSLayer_def, ndimHSSLayer_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Matrix.multilinearContract_smul (W k) c Z

/-- `ndimHSSLayer W` commutes with tensor negation. -/
theorem ndimHSSLayer_neg {m d rOut : ℕ} (W : Fin rOut → Fin m → Matrix (Fin d) (Fin d) ℝ)
    (Z : (Fin m → Fin d) → ℝ) : ndimHSSLayer W (-Z) = -ndimHSSLayer W Z := by
  simpa using ndimHSSLayer_smul W (-1 : ℝ) Z

/-- `ndimHSSLayer W` preserves tensor subtraction. -/
theorem ndimHSSLayer_sub {m d rOut : ℕ} (W : Fin rOut → Fin m → Matrix (Fin d) (Fin d) ℝ)
    (Z₁ Z₂ : (Fin m → Fin d) → ℝ) :
    ndimHSSLayer W (Z₁ - Z₂) = ndimHSSLayer W Z₁ - ndimHSSLayer W Z₂ := by
  rw [sub_eq_add_neg, ndimHSSLayer_add, ndimHSSLayer_neg, ← sub_eq_add_neg]

/-- `ndimHSSLayer W` bundled as an `ℝ`-linear endomorphism on `(Fin m → Fin d) → ℝ`. -/
noncomputable def ndimHSSLayerLinearMap {m d rOut : ℕ}
    (W : Fin rOut → Fin m → Matrix (Fin d) (Fin d) ℝ) :
    ((Fin m → Fin d) → ℝ) →ₗ[ℝ] ((Fin m → Fin d) → ℝ) where
  toFun := ndimHSSLayer W
  map_add' := ndimHSSLayer_add W
  map_smul' := ndimHSSLayer_smul W

theorem ndimHSSLayerLinearMap_def {m d rOut : ℕ}
    (W : Fin rOut → Fin m → Matrix (Fin d) (Fin d) ℝ) :
    ndimHSSLayerLinearMap W =
      { toFun := ndimHSSLayer W, map_add' := ndimHSSLayer_add W,
        map_smul' := ndimHSSLayer_smul W } := by rfl

@[simp, grind =] theorem ndimHSSLayerLinearMap_apply {m d rOut : ℕ}
    (W : Fin rOut → Fin m → Matrix (Fin d) (Fin d) ℝ) (Z : (Fin m → Fin d) → ℝ) :
    ndimHSSLayerLinearMap W Z = ndimHSSLayer W Z := by rfl

private theorem isHSS_leaf_self (r d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    IsHSS r (ClusterTree.leaf d) A :=
  (isHSS_iff r (ClusterTree.leaf d) A).mpr ⟨TelescopicDecomp.leaf A A rfl⟩

/-- On `ClusterTree.leaf d`, every family of factor matrices satisfies `IsNdimHSSWeights`. -/
theorem isNdimHSSWeights_leaf {m d rOut : ℕ} (r : Fin rOut → Fin m → ℕ)
    (W : Fin rOut → Fin m → Matrix (Fin d) (Fin d) ℝ) :
    IsNdimHSSWeights (ClusterTree.leaf d) r W :=
  (isNdimHSSWeights_iff (ClusterTree.leaf d) r W).mpr fun k j ↦ isHSS_leaf_self (r k j) d (W k j)

/-- Exact recursive generator entry count of a rank-`r` telescopic HSS matrix on a balanced
depth-`L` cluster tree with uniform leaf size `2 * r` (`d = 2 ^ L * (2 * r)`). -/
def balancedHSSTreeParamCount (r : ℕ) : ℕ → ℕ
  | 0 => (2 * r) * (2 * r)
  | L + 1 =>
    2 ^ (L + 1) * ((2 * r) * (2 * r) + 2 * ((2 * r) * r)) + balancedHSSTreeParamCount r L

@[simp, grind =] theorem balancedHSSTreeParamCount_zero (r : ℕ) :
    balancedHSSTreeParamCount r 0 = (2 * r) * (2 * r) := by rfl

@[simp, grind =] theorem balancedHSSTreeParamCount_succ (r L : ℕ) :
    balancedHSSTreeParamCount r (L + 1) =
      2 ^ (L + 1) * ((2 * r) * (2 * r) + 2 * ((2 * r) * r)) + balancedHSSTreeParamCount r L := by
  rfl

/-- Linear-in-`d * r` upper bound `balancedHSSTreeParamCount r L ≤ 8 * r * d` for balanced
depth-`L` cluster trees of dimension `d = 2 ^ L * (2 * r)`. -/
theorem balancedHSSTreeParamCount_le (r : ℕ) :
    ∀ L : ℕ, balancedHSSTreeParamCount r L ≤ 8 * r * (2 ^ L * (2 * r))
  | 0 => by
    rw [balancedHSSTreeParamCount_zero]
    have h₁ : (2 * r) * (2 * r) = 4 * (r * r) := by ring
    have h₂ : 8 * r * (2 ^ 0 * (2 * r)) = 16 * (r * r) := by ring
    omega
  | L + 1 => by
    rw [balancedHSSTreeParamCount_succ]
    have ih := balancedHSSTreeParamCount_le r L
    have hleaf :
        2 ^ (L + 1) * ((2 * r) * (2 * r) + 2 * ((2 * r) * r)) = 16 * (2 ^ L * (r * r)) := by
      rw [pow_succ]; ring
    have hcoarse : 8 * r * (2 ^ L * (2 * r)) = 16 * (2 ^ L * (r * r)) := by ring
    have hrhs : 8 * r * (2 ^ (L + 1) * (2 * r)) = 32 * (2 ^ L * (r * r)) := by
      rw [pow_succ]; ring
    omega

/-- Uniform parameter-budget upper bound `8 * rOut * m * r * d` for an `m`-dimensional HSS layer
of outer CP rank `rOut` and uniform HSS rank `r` on a grid of side length `d`. -/
def ndimHSSUniformParamBound (rOut m r d : ℕ) : ℕ := 8 * rOut * m * r * d

theorem ndimHSSUniformParamBound_def :
    ndimHSSUniformParamBound = fun rOut m r d ↦ 8 * rOut * m * r * d := by rfl

@[simp, grind =] theorem ndimHSSUniformParamBound_apply (rOut m r d : ℕ) :
    ndimHSSUniformParamBound rOut m r d = 8 * rOut * m * r * d := by rfl

/-- Total generator storage across all `rOut * m` factor matrices on a balanced depth-`L` tree
with leaf size `2 * r` (`d = 2 ^ L * (2 * r)`) is bounded by `ndimHSSUniformParamBound`. -/
theorem mul_balancedHSSTreeParamCount_le_uniformParamBound {L rOut m r d : ℕ}
    (hd : d = 2 ^ L * (2 * r)) :
    rOut * m * balancedHSSTreeParamCount r L ≤ ndimHSSUniformParamBound rOut m r d := by
  subst hd
  refine (Nat.mul_le_mul_left (rOut * m) (balancedHSSTreeParamCount_le r L)).trans_eq ?_
  rw [ndimHSSUniformParamBound_apply]; ring

private theorem paramCount_eq_balancedHSSTreeParamCount_of_leafSize {r : ℕ} :
    ∀ {L d : ℕ} {t : ClusterTree L d} {A : Matrix (Fin d) (Fin d) ℝ}
      (td : TelescopicDecomp r t A), (∀ i : Fin (2 ^ L), t.leafSize i = 2 * r) →
      td.paramCount = balancedHSSTreeParamCount r L
  | 0, d, .leaf _, _, td, hleaf => by
    have hd : d = 2 * r := by simpa [ClusterTree.leafSize_leaf] using hleaf 0
    rw [TelescopicDecomp.paramCount_leaf, balancedHSSTreeParamCount_zero, hd]
  | L + 1, _, .split left right, _, td, hleaf => by
    rw [TelescopicDecomp.paramCount_split, balancedHSSTreeParamCount_succ]
    have hsum : (∑ i : Fin (2 ^ (L + 1)), ((ClusterTree.split left right).leafSize i ^ 2 +
        2 * (ClusterTree.split left right).leafSize i * r)) =
        2 ^ (L + 1) * ((2 * r) * (2 * r) + 2 * ((2 * r) * r)) := by
      simp [hleaf, sq, mul_assoc]
    rw [hsum, paramCount_eq_balancedHSSTreeParamCount_of_leafSize td.td_coarse
      ((ClusterTree.split left right).leafSize_coarseTree r)]

/-- Exact coincidence between the structural telescopic generator count `td.paramCount` and the
closed-form recursion `balancedHSSTreeParamCount r L` on every balanced cluster tree
`ClusterTree.balanced L (2 * r)`. -/
theorem TelescopicDecomp.paramCount_eq_balancedHSSTreeParamCount {r L : ℕ}
    {A : Matrix (Fin (2 ^ L * (2 * r))) (Fin (2 ^ L * (2 * r))) ℝ}
    (td : TelescopicDecomp r (ClusterTree.balanced L (2 * r)) A) :
    td.paramCount = balancedHSSTreeParamCount r L :=
  paramCount_eq_balancedHSSTreeParamCount_of_leafSize td (ClusterTree.leafSize_balanced L (2 * r))

/-- Total telescopic generator storage across all `rOut * m` factor matrices of an `m`-dimensional
Neural-HSS layer on `ClusterTree.balanced L (2 * r)` is bounded by
`ndimHSSUniformParamBound rOut m r (2 ^ L * (2 * r))`. -/
theorem sum_paramCount_ndimHSSLayer_le_uniformParamBound {L rOut m r : ℕ}
    {W : Fin rOut → Fin m → Matrix (Fin (2 ^ L * (2 * r))) (Fin (2 ^ L * (2 * r))) ℝ}
    (td : ∀ k j, TelescopicDecomp r (ClusterTree.balanced L (2 * r)) (W k j)) :
    ∑ k : Fin rOut, ∑ j : Fin m, (td k j).paramCount ≤
      ndimHSSUniformParamBound rOut m r (2 ^ L * (2 * r)) := by
  simp_rw [(td _ _).paramCount_eq_balancedHSSTreeParamCount]
  simpa [Finset.sum_const, smul_eq_mul, mul_assoc] using
    mul_balancedHSSTreeParamCount_le_uniformParamBound (L := L) (rOut := rOut) (m := m) (r := r)
      rfl

/-- Entry count `d ^ (2 * m)` of an unconstrained dense linear map on `(Fin m → Fin d) → ℝ`. -/
def denseTensorMapParamCount (m d : ℕ) : ℕ := d ^ (2 * m)

theorem denseTensorMapParamCount_def (m d : ℕ) :
    denseTensorMapParamCount m d = d ^ (2 * m) := by rfl

/-- Index-set cardinality of a dense linear map on `(Fin m → Fin d) → ℝ` equals
`denseTensorMapParamCount m d`. -/
theorem card_denseTensorMapParamIndex (m d : ℕ) :
    Fintype.card ((Fin m → Fin d) × (Fin m → Fin d)) = denseTensorMapParamCount m d := by
  simp [denseTensorMapParamCount_def, ← pow_add, ← two_mul]

/-- Parameter-efficiency bound: whenever `1 ≤ m` and `8 * rOut * m * r ≤ d ^ (2 * m - 1)`, the
structured `m`-dimensional HSS parameter budget `8 * rOut * m * r * d` is at most
`d ^ (2 * m)`. -/
theorem ndimHSSUniformParamBound_le_pow {rOut m r d : ℕ} (hm : 1 ≤ m)
    (hbound : 8 * rOut * m * r ≤ d ^ (2 * m - 1)) :
    ndimHSSUniformParamBound rOut m r d ≤ d ^ (2 * m) := by
  rw [ndimHSSUniformParamBound_apply]
  have hexp : 2 * m - 1 + 1 = 2 * m := by omega
  exact (Nat.mul_le_mul_right d hbound).trans_eq
    ((pow_succ d (2 * m - 1)).symm.trans (by rw [hexp]))

/-- Strict parameter-efficiency bound: whenever `0 < d`, `1 ≤ m`, and
`8 * rOut * m * r < d ^ (2 * m - 1)`, the `m`-dimensional HSS parameter budget is strictly smaller
than the dense `d ^ (2 * m)` parameter count. -/
theorem ndimHSSUniformParamBound_lt_pow {rOut m r d : ℕ} (hd : 0 < d) (hm : 1 ≤ m)
    (hbound : 8 * rOut * m * r < d ^ (2 * m - 1)) :
    ndimHSSUniformParamBound rOut m r d < d ^ (2 * m) := by
  rw [ndimHSSUniformParamBound_apply]
  have hexp : 2 * m - 1 + 1 = 2 * m := by omega
  exact (Nat.mul_lt_mul_of_pos_right hbound hd).trans_eq
    ((pow_succ d (2 * m - 1)).symm.trans (by rw [hexp]))

/-- Balanced-tree parameter-efficiency bound when `d = 2 ^ L * (2 * r)` and
`8 * rOut * m * r ≤ d ^ (2 * m - 1)`. -/
theorem balancedHSSLayerParamCount_le_pow {L rOut m r d : ℕ}
    (hd : d = 2 ^ L * (2 * r)) (hm : 1 ≤ m) (hbound : 8 * rOut * m * r ≤ d ^ (2 * m - 1)) :
    rOut * m * balancedHSSTreeParamCount r L ≤ d ^ (2 * m) :=
  (mul_balancedHSSTreeParamCount_le_uniformParamBound hd).trans
    (ndimHSSUniformParamBound_le_pow hm hbound)

/-- Concrete 3D Poisson parameter-efficiency witness (`m = 3, d = 128, r = 4, rOut = 2`):
`ndimHSSUniformParamBound 2 3 4 128 = 24576 < 128 ^ 6 = 4398046511104`. -/
theorem ndimHSSUniformParamBound_poisson3d_lt :
    ndimHSSUniformParamBound 2 3 4 128 = 24576 ∧
      ndimHSSUniformParamBound 2 3 4 128 < 128 ^ (2 * 3) := by
  rw [ndimHSSUniformParamBound_apply]; norm_num

end NdimHSSLayer

/-! ### 2. Canonical Polyadic Lifting and Projection Maps for PDE Systems -/

section CPLifting

/-- Factorized evaluation identity for `cpLiftingMap`: contracting against the rank-`r` CP kernel
`cpTensor c u v` reduces to `r` scalar Frobenius inner products against the rank-one input factors
`Matrix.outerProd (v i)` without materializing the dense `(∏ d_j) × (∏ D_j)` tensor. -/
theorem cpLiftingMap_eq_sum_frobeniusInner {m M r : ℕ} {d : Fin m → ℕ} {D : Fin M → ℕ}
    (c : Fin r → ℝ) (u : Fin r → (j : Fin m) → Fin (d j) → ℝ)
    (v : Fin r → (j : Fin M) → Fin (D j) → ℝ) (Z : ((j : Fin M) → Fin (D j)) → ℝ) :
    cpLiftingMap c u v Z =
      ∑ i : Fin r, (c i * Matrix.frobeniusInner (Matrix.outerProd (v i)) Z) •
        Matrix.outerProd (u i) := by
  ext α
  rw [cpLiftingMap_apply, Finset.sum_apply]
  simp only [cpTensor_def, Finset.sum_mul, Pi.smul_apply, smul_eq_mul, Matrix.frobeniusInner_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    (∑ β : (j : Fin M) → Fin (D j),
        c i * Matrix.outerProd (u i) α * Matrix.outerProd (v i) β * Z β)
        = ∑ β : (j : Fin M) → Fin (D j),
            (c i * Matrix.outerProd (u i) α) * (Matrix.outerProd (v i) β * Z β) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (c i * Matrix.outerProd (u i) α) *
          ∑ β : (j : Fin M) → Fin (D j), Matrix.outerProd (v i) β * Z β :=
      (Finset.mul_sum _ _ _).symm
    _ = c i * (∑ β : (j : Fin M) → Fin (D j), Matrix.outerProd (v i) β * Z β) *
          Matrix.outerProd (u i) α := by ring

/-- Action of `cpLiftingMap` on a rank-one separable input `Matrix.outerProd w`: each Frobenius
inner product collapses to the product of one-dimensional dot products `∏ j, (v i j ⬝ᵥ w j)`. -/
theorem cpLiftingMap_outerProd {m M r : ℕ} {d : Fin m → ℕ} {D : Fin M → ℕ}
    (c : Fin r → ℝ) (u : Fin r → (j : Fin m) → Fin (d j) → ℝ)
    (v : Fin r → (j : Fin M) → Fin (D j) → ℝ) (w : (j : Fin M) → Fin (D j) → ℝ) :
    cpLiftingMap c u v (Matrix.outerProd w) =
      ∑ i : Fin r, (c i * ∏ j : Fin M, (v i j ⬝ᵥ w j)) • Matrix.outerProd (u i) := by
  rw [cpLiftingMap_eq_sum_frobeniusInner]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.frobeniusInner_outerProd]

/-- `cpLiftingMap c u v` maps the zero tensor `0` to `0`. -/
@[simp, grind =] theorem cpLiftingMap_zero {m M r : ℕ} {d : Fin m → ℕ} {D : Fin M → ℕ}
    (c : Fin r → ℝ) (u : Fin r → (j : Fin m) → Fin (d j) → ℝ)
    (v : Fin r → (j : Fin M) → Fin (D j) → ℝ) : cpLiftingMap c u v 0 = 0 := by
  rw [cpLiftingMap_eq_sum_frobeniusInner]; simp

/-- `cpLiftingMap c u v` preserves tensor addition. -/
theorem cpLiftingMap_add {m M r : ℕ} {d : Fin m → ℕ} {D : Fin M → ℕ}
    (c : Fin r → ℝ) (u : Fin r → (j : Fin m) → Fin (d j) → ℝ)
    (v : Fin r → (j : Fin M) → Fin (D j) → ℝ) (Z₁ Z₂ : ((j : Fin M) → Fin (D j)) → ℝ) :
    cpLiftingMap c u v (Z₁ + Z₂) = cpLiftingMap c u v Z₁ + cpLiftingMap c u v Z₂ := by
  simp only [cpLiftingMap_eq_sum_frobeniusInner, Matrix.frobeniusInner_add_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_add, add_smul]

/-- `cpLiftingMap c u v` commutes with scalar multiplication. -/
theorem cpLiftingMap_smul {m M r : ℕ} {d : Fin m → ℕ} {D : Fin M → ℕ}
    (c : Fin r → ℝ) (u : Fin r → (j : Fin m) → Fin (d j) → ℝ)
    (v : Fin r → (j : Fin M) → Fin (D j) → ℝ) (a : ℝ) (Z : ((j : Fin M) → Fin (D j)) → ℝ) :
    cpLiftingMap c u v (a • Z) = a • cpLiftingMap c u v Z := by
  simp only [cpLiftingMap_eq_sum_frobeniusInner, Matrix.frobeniusInner_smul_right, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul]; congr 1; ring

/-- `cpLiftingMap c u v` commutes with tensor negation. -/
theorem cpLiftingMap_neg {m M r : ℕ} {d : Fin m → ℕ} {D : Fin M → ℕ}
    (c : Fin r → ℝ) (u : Fin r → (j : Fin m) → Fin (d j) → ℝ)
    (v : Fin r → (j : Fin M) → Fin (D j) → ℝ) (Z : ((j : Fin M) → Fin (D j)) → ℝ) :
    cpLiftingMap c u v (-Z) = -cpLiftingMap c u v Z := by
  simpa using cpLiftingMap_smul c u v (-1 : ℝ) Z

/-- `cpLiftingMap c u v` preserves tensor subtraction. -/
theorem cpLiftingMap_sub {m M r : ℕ} {d : Fin m → ℕ} {D : Fin M → ℕ}
    (c : Fin r → ℝ) (u : Fin r → (j : Fin m) → Fin (d j) → ℝ)
    (v : Fin r → (j : Fin M) → Fin (D j) → ℝ) (Z₁ Z₂ : ((j : Fin M) → Fin (D j)) → ℝ) :
    cpLiftingMap c u v (Z₁ - Z₂) = cpLiftingMap c u v Z₁ - cpLiftingMap c u v Z₂ := by
  rw [sub_eq_add_neg, cpLiftingMap_add, cpLiftingMap_neg, ← sub_eq_add_neg]

/-- `cpLiftingMap c u v` bundled as an `ℝ`-linear map between multi-mode tensor spaces. -/
noncomputable def cpLiftingMapLinearMap {m M r : ℕ} {d : Fin m → ℕ} {D : Fin M → ℕ}
    (c : Fin r → ℝ) (u : Fin r → (j : Fin m) → Fin (d j) → ℝ)
    (v : Fin r → (j : Fin M) → Fin (D j) → ℝ) :
    (((j : Fin M) → Fin (D j)) → ℝ) →ₗ[ℝ] (((j : Fin m) → Fin (d j)) → ℝ) where
  toFun := cpLiftingMap c u v
  map_add' := cpLiftingMap_add c u v
  map_smul' := cpLiftingMap_smul c u v

theorem cpLiftingMapLinearMap_def {m M r : ℕ} {d : Fin m → ℕ} {D : Fin M → ℕ}
    (c : Fin r → ℝ) (u : Fin r → (j : Fin m) → Fin (d j) → ℝ)
    (v : Fin r → (j : Fin M) → Fin (D j) → ℝ) :
    cpLiftingMapLinearMap c u v =
      { toFun := cpLiftingMap c u v, map_add' := cpLiftingMap_add c u v,
        map_smul' := cpLiftingMap_smul c u v } := by rfl

@[simp, grind =] theorem cpLiftingMapLinearMap_apply {m M r : ℕ} {d : Fin m → ℕ} {D : Fin M → ℕ}
    (c : Fin r → ℝ) (u : Fin r → (j : Fin m) → Fin (d j) → ℝ)
    (v : Fin r → (j : Fin M) → Fin (D j) → ℝ) (Z : ((j : Fin M) → Fin (D j)) → ℝ) :
    cpLiftingMapLinearMap c u v Z = cpLiftingMap c u v Z := by rfl

/-- Trainable scalar parameter count `r * (1 + ∑_j d_j + ∑_j D_j)` of a rank-`r` CP lifting map
with weights `c_i`, output factors `u_i^{(j)} ∈ ℝ^{d_j}`, and input factors
`v_i^{(j)} ∈ ℝ^{D_j}`. -/
def cpLiftingParamCount (m M r : ℕ) (d : Fin m → ℕ) (D : Fin M → ℕ) : ℕ :=
  r * (1 + (∑ j : Fin m, d j) + (∑ j : Fin M, D j))

theorem cpLiftingParamCount_def (m M r : ℕ) (d : Fin m → ℕ) (D : Fin M → ℕ) :
    cpLiftingParamCount m M r d D = r * (1 + (∑ j : Fin m, d j) + (∑ j : Fin M, D j)) := by rfl

/-- Scalar entry count `(∏_j d_j) * (∏_j D_j)` of an unconstrained dense linear tensor map from
`ℝ^{D_1 × … × D_M}` to `ℝ^{d_1 × … × d_m}`. -/
def denseLiftingParamCount (m M : ℕ) (d : Fin m → ℕ) (D : Fin M → ℕ) : ℕ :=
  (∏ j : Fin m, d j) * (∏ j : Fin M, D j)

theorem denseLiftingParamCount_def (m M : ℕ) (d : Fin m → ℕ) (D : Fin M → ℕ) :
    denseLiftingParamCount m M d D = (∏ j : Fin m, d j) * (∏ j : Fin M, D j) := by rfl

/-- Index-set cardinality of the CP parameter tuple `(c, u, v)` equals `cpLiftingParamCount`. -/
theorem card_cpLiftingParamIndex (m M r : ℕ) (d : Fin m → ℕ) (D : Fin M → ℕ) :
    Fintype.card (Fin r × ((Unit ⊕ Σ j : Fin m, Fin (d j)) ⊕ Σ j : Fin M, Fin (D j))) =
      cpLiftingParamCount m M r d D := by
  simp [cpLiftingParamCount_def, add_assoc]

/-- Index-set cardinality of a dense `(∏ d_j) × (∏ D_j)` kernel tensor equals
`denseLiftingParamCount`. -/
theorem card_denseLiftingParamIndex (m M : ℕ) (d : Fin m → ℕ) (D : Fin M → ℕ) :
    Fintype.card (((j : Fin m) → Fin (d j)) × ((j : Fin M) → Fin (D j))) =
      denseLiftingParamCount m M d D := by
  simp [denseLiftingParamCount_def]

/-- Uniform-dimension simplification of `cpLiftingParamCount`. -/
theorem cpLiftingParamCount_const (m M r d₀ D₀ : ℕ) :
    cpLiftingParamCount m M r (fun _ ↦ d₀) (fun _ ↦ D₀) = r * (1 + m * d₀ + M * D₀) := by
  simp [cpLiftingParamCount_def]

/-- Uniform-dimension simplification of `denseLiftingParamCount`. -/
theorem denseLiftingParamCount_const (m M d₀ D₀ : ℕ) :
    denseLiftingParamCount m M (fun _ ↦ d₀) (fun _ ↦ D₀) = d₀ ^ m * D₀ ^ M := by
  simp [denseLiftingParamCount_def]

/-- Parameter-count comparison between CP lifting and a dense multi-mode tensor map. -/
theorem cpLiftingParamCount_le_denseLiftingParamCount {m M r : ℕ} {d : Fin m → ℕ} {D : Fin M → ℕ}
    (h : r * (1 + (∑ j : Fin m, d j) + (∑ j : Fin M, D j)) ≤
      (∏ j : Fin m, d j) * (∏ j : Fin M, D j)) :
    cpLiftingParamCount m M r d D ≤ denseLiftingParamCount m M d D := by
  rw [cpLiftingParamCount_def, denseLiftingParamCount_def]; exact h

/-- Concrete 2-channel 3D PDE system lifting comparison on `(128, 128, 128, 2)` at CP rank `r = 8`:
`cpLiftingParamCount = 6184 < 17592186044416 = denseLiftingParamCount`. -/
theorem cpLiftingParamCount_pde3d_twoChannel_lt :
    let dims : Fin 4 → ℕ := ![128, 128, 128, 2]
    cpLiftingParamCount 4 4 8 dims dims = 6184 ∧
      cpLiftingParamCount 4 4 8 dims dims < denseLiftingParamCount 4 4 dims dims := by
  dsimp only
  simp [cpLiftingParamCount_def, denseLiftingParamCount_def, Fin.sum_univ_four, Fin.prod_univ_four]

end CPLifting

/-! ### 3. Non-Polynomiality of LeakyReLU and Universal Approximation of Neural-HSS -/

section UniversalApproximation

/-- For every slope `α ≠ 1`, `leakyRelu α` is not a polynomial function on `ℝ`. -/
theorem leakyRelu_not_isPolynomialFun {α : ℝ} (hα : α ≠ 1) :
    ¬ NeuralNetwork.IsPolynomialFun (leakyRelu α) := by
  rw [NeuralNetwork.isPolynomialFun_iff]
  rintro ⟨p, hp⟩
  have hinf : {x : ℝ | p.eval x = Polynomial.X.eval x}.Infinite := by
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨n, rfl⟩; simp [hp (n : ℝ)]
  have hpX : p = Polynomial.X := Polynomial.eq_of_infinite_eval_eq p Polynomial.X hinf
  have hneg := hp (-1)
  rw [hpX, Polynomial.eval_X, leakyRelu_apply_neg α (by norm_num)] at hneg
  exact hα (by linarith)

/-- Sharpness at `α = 1`: `leakyRelu 1` is the identity map and hence is a polynomial function. -/
theorem leakyRelu_one_isPolynomialFun : NeuralNetwork.IsPolynomialFun (leakyRelu 1) := by
  rw [NeuralNetwork.isPolynomialFun_iff]
  exact ⟨Polynomial.X, fun x ↦ by simp⟩

/-- Exact characterization: `leakyRelu α` is a polynomial function on `ℝ` if and only if `α = 1`. -/
theorem leakyRelu_isPolynomialFun_iff (α : ℝ) :
    NeuralNetwork.IsPolynomialFun (leakyRelu α) ↔ α = 1 :=
  ⟨fun h ↦ by_contra fun hne ↦ leakyRelu_not_isPolynomialFun hne h,
    fun h ↦ h ▸ leakyRelu_one_isPolynomialFun⟩

/-- At unit hidden-backbone weight `1 : Matrix (Fin N) (Fin N) ℝ` (rank-`N` HSS on
`ClusterTree.leaf N`), affine lifting `W₁ *ᵥ x + b₁`, 1-layer `hssNetEval`, and linear projection
`W₂` coincide pointwise with `NeuralNetwork.ANN.singleHiddenLayerMulti`. -/
theorem hssNetEval_leaf_realize_singleHiddenLayerMulti {d N ℓ : ℕ}
    (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin ℓ) (Fin N) ℝ)
    (α : ℝ) (x : Fin d → ℝ) :
    W₂ *ᵥ hssNetEval (fun _ : Fin 1 ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) (fun _ : Fin 1 ↦ α)
        (W₁ *ᵥ x + b₁) =
      (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize (leakyRelu α) x := by
  rw [hssNetEval_succ, hssNetEval_zero, Matrix.one_mulVec, leakyReluVec_def,
    NeuralNetwork.ANN.realize_singleHiddenLayerMulti]

private theorem hssNetEval_cons_one_tail_ones {N : ℕ} (k : ℕ) (α : ℝ) (z : Fin N → ℝ) :
    hssNetEval (fun _ : Fin (k + 1) ↦ (1 : Matrix (Fin N) (Fin N) ℝ))
        (Fin.cons α (fun _ : Fin k ↦ (1 : ℝ))) z = leakyReluVec α z := by
  have hprod :
      (List.ofFn (fun _ : Fin k ↦ (1 : Matrix (Fin N) (Fin N) ℝ))).reverse.prod = 1 := by
    induction k with
    | zero => simp
    | succ _ ih =>
      rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton, mul_one]
      exact ih
  have htailW :
      Fin.tail (fun _ : Fin (k + 1) ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) = fun _ ↦ 1 := rfl
  rw [hssNetEval_succ, Fin.cons_zero, Fin.tail_cons, Matrix.one_mulVec, htailW,
    hssNetEval_eq_prod_of_slopes_one, hprod, Matrix.one_mulVec]

/-- **Universal Approximation for Neural-HSS (Multi-Output Form)**: for any input dimension `d`,
output dimension `ℓ`, slope `α ≠ 1`, compact domain `K ⊆ EuclideanSpace ℝ (Fin d)`, componentwise
continuous target map `f : EuclideanSpace ℝ (Fin d) → (Fin ℓ → ℝ)` on `K`, and tolerance `ε > 0`,
there exist hidden width `N`, affine lifting `(W₁, b₁)`, a depth-`0` rank-`N` HSS backbone matrix
`W_hss` on `ClusterTree.leaf N`, and linear projection `W₂` approximating `f` uniformly within `ε`
on `K` both in Euclidean `ℓ²` norm and in every output coordinate. -/
theorem neuralHSS_universal_approx_compact {d ℓ : ℕ} {α : ℝ} (hα : α ≠ 1)
    {K : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → (Fin ℓ → ℝ)} {ε : ℝ}
    (hK : IsCompact K) (hf : ∀ j : Fin ℓ, ContinuousOn (fun x ↦ f x j) K) (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ)
      (W_hss : Matrix (Fin N) (Fin N) ℝ) (W₂ : Matrix (Fin ℓ) (Fin N) ℝ),
      IsHSS N (ClusterTree.leaf N) W_hss ∧
        ∀ x ∈ K,
          ‖WithLp.toLp 2
              (W₂ *ᵥ hssNetEval (fun _ : Fin 1 ↦ W_hss) (fun _ : Fin 1 ↦ α)
                (W₁ *ᵥ x.ofLp + b₁)) - WithLp.toLp 2 (f x)‖ < ε ∧
          ∀ j : Fin ℓ,
            |(W₂ *ᵥ hssNetEval (fun _ : Fin 1 ↦ W_hss) (fun _ : Fin 1 ↦ α)
                (W₁ *ᵥ x.ofLp + b₁)) j - f x j| < ε := by
  obtain ⟨N, W₁, b₁, W₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial
      (continuous_leakyRelu α) (leakyRelu_not_isPolynomialFun hα) hK hf hε
  refine ⟨N, W₁, b₁, 1, W₂, isHSS_leaf_self N N 1, fun x hx ↦ ?_⟩
  rw [hssNetEval_leaf_realize_singleHiddenLayerMulti]
  exact happrox x hx

/-- **Universal Approximation for Neural-HSS (Euclidean Vector-Field Form)**: for any slope
`α ≠ 1`, compact set `K ⊆ EuclideanSpace ℝ (Fin d)`, continuous operator
`f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` on `K`, and `ε > 0`, a depth-`0`
Neural-HSS network with affine lifting and linear projection approximates `f` uniformly within `ε`
in the `EuclideanSpace` norm on `K`. -/
theorem neuralHSS_universal_approx_euclidVec_compact {d : ℕ} {α : ℝ} (hα : α ≠ 1)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ)
      (W_hss : Matrix (Fin N) (Fin N) ℝ) (W₂ : Matrix (Fin d) (Fin N) ℝ),
      IsHSS N (ClusterTree.leaf N) W_hss ∧
        ∀ x ∈ K,
          ‖WithLp.toLp 2
              (W₂ *ᵥ hssNetEval (fun _ : Fin 1 ↦ W_hss) (fun _ : Fin 1 ↦ α)
                (W₁ *ᵥ x.ofLp + b₁)) - f x‖ < ε := by
  obtain ⟨N, W₁, b₁, W₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayerMulti_realizeEuclidVec_approx_compact_of_not_polynomial
      (continuous_leakyRelu α) (leakyRelu_not_isPolynomialFun hα) hK hf hε
  refine ⟨N, W₁, b₁, 1, W₂, isHSS_leaf_self N N 1, fun x hx ↦ ?_⟩
  rw [hssNetEval_succ, hssNetEval_zero, Matrix.one_mulVec, leakyReluVec_def,
    ← NeuralNetwork.ANN.realizeEuclidVec_singleHiddenLayerMulti]
  exact happrox x hx

/-- **Deep Neural-HSS Universal Approximation**: for any prescribed positive backbone depth `k + 1`
and non-linear slope `α₀ ≠ 1`, there exist hidden width `N`, lifting `(W₁, b₁)`, `k + 1` HSS
backbone matrices `W_hss : Fin (k + 1) → Matrix (Fin N) (Fin N) ℝ` on `ClusterTree.leaf N`,
layer slopes `α : Fin (k + 1) → ℝ` with `α 0 = α₀`, and projection `W₂` uniformly approximating
any continuous target `f : EuclideanSpace ℝ (Fin d) → (Fin ℓ → ℝ)` within `ε` on compact `K`. -/
theorem neuralHSS_deep_universal_approx_compact {d ℓ : ℕ} (k : ℕ) {α₀ : ℝ} (hα₀ : α₀ ≠ 1)
    {K : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → (Fin ℓ → ℝ)} {ε : ℝ}
    (hK : IsCompact K) (hf : ∀ j : Fin ℓ, ContinuousOn (fun x ↦ f x j) K) (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ)
      (W_hss : Fin (k + 1) → Matrix (Fin N) (Fin N) ℝ) (α : Fin (k + 1) → ℝ)
      (W₂ : Matrix (Fin ℓ) (Fin N) ℝ),
      α 0 = α₀ ∧ (∀ i : Fin (k + 1), IsHSS N (ClusterTree.leaf N) (W_hss i)) ∧
        ∀ x ∈ K, ∀ j : Fin ℓ,
          |(W₂ *ᵥ hssNetEval W_hss α (W₁ *ᵥ x.ofLp + b₁)) j - f x j| < ε := by
  obtain ⟨N, W₁, b₁, W₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial
      (continuous_leakyRelu α₀) (leakyRelu_not_isPolynomialFun hα₀) hK hf hε
  refine ⟨N, W₁, b₁, fun _ ↦ 1, Fin.cons α₀ (fun _ ↦ 1), W₂, rfl,
    fun _ ↦ isHSS_leaf_self N N 1, fun x hx j ↦ ?_⟩
  rw [hssNetEval_cons_one_tail_ones, leakyReluVec_def,
    ← NeuralNetwork.ANN.realize_singleHiddenLayerMulti]
  exact (happrox x hx).2 j

/-- Sharpness of `α ≠ 1`: when all layer slopes equal `1`, any lifted-and-projected `hssNetEval`
collapses to a single affine map `M *ᵥ x + c` and therefore cannot uniformly approximate `x ↦ x ^ 2`
within `1 / 16` on `[0, 1]`. -/
theorem not_neuralHSS_approx_sq_of_slopes_one (N ℓ_net : ℕ)
    (W₁ : Matrix (Fin N) (Fin 1) ℝ) (b₁ : Fin N → ℝ)
    (W_hss : Fin ℓ_net → Matrix (Fin N) (Fin N) ℝ) (W₂ : Matrix (Fin 1) (Fin N) ℝ) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1,
      (1 : ℝ) / 16 ≤
        |(W₂ *ᵥ hssNetEval W_hss (fun _ ↦ 1) (W₁ *ᵥ (fun _ ↦ x) + b₁)) 0 - x ^ 2| := by
  let P : Matrix (Fin N) (Fin N) ℝ := (List.ofFn W_hss).reverse.prod
  set a : ℝ := (W₂ *ᵥ (P *ᵥ (W₁ *ᵥ fun _ ↦ (1 : ℝ)))) 0
  set c : ℝ := (W₂ *ᵥ (P *ᵥ b₁)) 0
  have haff : ∀ x : ℝ,
      (W₂ *ᵥ hssNetEval W_hss (fun _ ↦ 1) (W₁ *ᵥ (fun _ ↦ x) + b₁)) 0 = x * a + c := fun x ↦ by
    have hvec : (fun _ : Fin 1 ↦ x) = x • (fun _ : Fin 1 ↦ (1 : ℝ)) := by ext; simp
    rw [hssNetEval_eq_prod_of_slopes_one, Matrix.mulVec_add, Matrix.mulVec_add, hvec,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
  by_contra! hlt
  have h0 := hlt 0 ⟨by norm_num, by norm_num⟩
  have h1 := hlt 1 ⟨by norm_num, by norm_num⟩
  have hhalf := hlt (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [haff 0, abs_lt] at h0
  rw [haff 1, abs_lt] at h1
  rw [haff (1 / 2), abs_lt] at hhalf
  linarith

end UniversalApproximation

end Papers.arxiv_2602_18248
