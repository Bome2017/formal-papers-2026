module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayoub Ghriss, Sourav Chakraborty,
   "Kernelized Linear Attention: Breaking the Capacity Wall with Symmetric Cones",
   arXiv:2607.17419 (v1), https://arxiv.org/abs/2607.17419. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.SymmetricKronecker
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Low-Rank PSD Packing, Chunkwise Linear Attention, and Associative Tree Scans

This module formalizes the hardware-aware PSD feature families, exact chunkwise linear-attention
forward pass, and parallel associative tree-scan inter-chunk reduction of `arXiv:2607.17419v1`
under standard Lean axioms:

1. **Reduced PSD feature families (`kataSigmaMap`, `kataMultiMap`)**:
   block partitioning `blockPartition`, summed outer-product features `kataSigmaMap` in
   `ProperCone.psdCone (Fin m)`, multi-block outer-product features `kataMultiMap` with each
   block in `ProperCone.psdCone (Fin m)`, exact Frobenius kernel identities, packed state
   dimensions, and cone-preserving linear isometric equivalence with full rank-one PSD features at
   `g = 1`.
2. **Sequential vs. chunkwise linear attention (`chunkwise_forward_eq_sequential`)**:
   tokenwise causal linear attention (`seqStateS`, `seqStateZ`, `seqNum`, `seqDen`, `seqOut`),
   zero-padded chunked matrices (`chunkSlice`, `causalMask`, `chunkAttnMask`, `chunkStateS`,
   `chunkStateZ`, `chunkNum`, `chunkDen`, `chunkOut`), and exact equivalence for every sequence
   length `T` and positive chunk size `C` regardless of whether `C` divides `T`.
3. **Associative tree-scan inter-chunk reduction (`inclusiveTreeScan`, `exclusiveTreeScan`)**:
   Hillis–Steele power-of-two stride parallel scan in `Nat.clog 2 N_C` rounds on any additive
   commutative monoid, exact inclusive and exclusive prefix-sum theorems, and instantiation on the
   inter-chunk state `(S_{[c]}, Z_{[c]})`.

## Main declarations

- `Papers.arxiv_2607_17419.blockPartition`, `Papers.arxiv_2607_17419.kataSigmaMap`,
  `Papers.arxiv_2607_17419.kataMultiMap`, `Papers.arxiv_2607_17419.kataMultiOneEquiv`,
  `Papers.arxiv_2607_17419.kataSigma_and_kataMulti_state_finrank_div`.
- `Papers.arxiv_2607_17419.seqStateS`, `Papers.arxiv_2607_17419.seqStateZ`,
  `Papers.arxiv_2607_17419.seqOut`, `Papers.arxiv_2607_17419.chunkStateS`,
  `Papers.arxiv_2607_17419.chunkStateZ`, `Papers.arxiv_2607_17419.chunkOut`,
  `Papers.arxiv_2607_17419.chunkwise_forward_eq_sequential`.
- `Papers.arxiv_2607_17419.inclusiveTreeScan`, `Papers.arxiv_2607_17419.exclusiveTreeScan`,
  `Papers.arxiv_2607_17419.inclusiveTreeScan_eq_sum`,
  `Papers.arxiv_2607_17419.exclusiveTreeScan_eq_prefix_sum`,
  `Papers.arxiv_2607_17419.exclusiveTreeScan_chunkLocalStateSZ`.

## Source correspondence

- , : `blockPartition`, `kataSigmaMap`,
  `kataSigmaMap_mem_psdCone`, `inner_kataSigmaMap`, `kataSigma_state_finrank`, `kataMultiMap`,
  `kataMultiMap_apply_mem_psdCone`, `inner_kataMultiMap`, `kataMulti_state_finrank`,
  `kataSigma_and_kataMulti_state_finrank_div`, `kataSigmaMap_one_eq_outerSelf`,
  `kataMultiOneEquiv`, `kataMultiOneEquiv_mem_psdCone_iff`, `kataMultiOneEquiv_kataMultiMap`.
- , , , :
  `seqStateS`, `seqStateZ`, `seqNum`, `seqDen`, `seqOut`, `numChunks`, `chunkSlice`, `causalMask`,
  `chunkAttnMask`, `chunkStateS`, `chunkStateZ`, `chunkNum`, `chunkDen`, `chunkOut`,
  `chunkOut_eq_inv_diagonal_mul`, `chunkwise_forward_eq_sequential`, `chunkForwardOut_eq_seqOut`.
- , , : `treeScanStep`,
  `treeScanRounds`, `inclusiveTreeScan`, `exclusiveTreeScan`, `treeScanRounds_eq_window_sum`,
  `inclusiveTreeScan_eq_sum`, `exclusiveTreeScan_eq_prefix_sum`, `chunkLocalStateSZ`,
  `exclusiveTreeScan_chunkLocalStateSZ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_17419

open scoped InnerProductSpace Matrix

/-! ### 1. Reduced PSD Feature Families: KATA-`Σg` and KATA-`Mg` -/

private lemma inner_outerSelf_outerSelf {n : Type*} [Fintype n] (x y : EuclideanSpace ℝ n) :
    ⟪Matrix.SymmFrobenius.outerSelf x, Matrix.SymmFrobenius.outerSelf y⟫_ℝ = ⟪x, y⟫_ℝ ^ 2 := by
  rw [Matrix.SymmFrobenius.inner_outerSelf_left, PiLp.inner_apply]
  simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, dotProduct, Matrix.mulVec,
    RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Isometric block partition of $\mathbb{R}^{g m}$ into $g$ blocks in $\mathbb{R}^m$ along
`finProdFinEquiv : Fin g × Fin m ≃ Fin (g * m)`. -/
noncomputable def blockPartition (g m : ℕ) :
    EuclideanSpace ℝ (Fin (g * m)) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin g ↦ EuclideanSpace ℝ (Fin m)) where
  toFun x := WithLp.toLp 2 fun a : Fin g ↦
    WithLp.toLp 2 fun i : Fin m ↦ x.ofLp (finProdFinEquiv (a, i))
  invFun u := WithLp.toLp 2 fun idx : Fin (g * m) ↦
    (u.ofLp (finProdFinEquiv.symm idx).1).ofLp (finProdFinEquiv.symm idx).2
  left_inv x := by
    ext idx
    exact congrArg x.ofLp (finProdFinEquiv.apply_symm_apply idx)
  right_inv u := by
    ext a i
    dsimp only
    rw [finProdFinEquiv.symm_apply_apply]
  map_add' x y := by ext a i; simp
  map_smul' c x := by ext a i; simp
  norm_map' x := by
    change ‖(WithLp.toLp 2 fun a : Fin g ↦
      WithLp.toLp 2 fun i : Fin m ↦ x.ofLp (finProdFinEquiv (a, i)) :
      PiLp 2 (fun _ : Fin g ↦ EuclideanSpace ℝ (Fin m)))‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq]
    dsimp only
    simp_rw [EuclideanSpace.norm_sq_eq]
    rw [← Equiv.sum_comp finProdFinEquiv fun idx ↦ ‖x.ofLp idx‖ ^ 2, Fintype.sum_prod_type]

/-- Raw Euclidean inner product decomposes as the sum of block inner products under
`blockPartition`. -/
theorem inner_eq_sum_blockPartition {g m : ℕ} (q k : EuclideanSpace ℝ (Fin (g * m))) :
    ⟪q, k⟫_ℝ = ∑ a : Fin g, ⟪(blockPartition g m q).ofLp a, (blockPartition g m k).ofLp a⟫_ℝ := by
  rw [← (blockPartition g m).inner_map_map q k, PiLp.inner_apply]

/-- Summed-block PSD feature map $\psi_{\Sigma g}(u) = \sum_{a=1}^g u_a u_a^\top \in \mathbb{S}_+^m$
compressing $g$ blocks in $\mathbb{R}^m$ into a single symmetric matrix. -/
noncomputable def kataSigmaMap {g m : ℕ} (u : Fin g → EuclideanSpace ℝ (Fin m)) :
    Matrix.SymmFrobenius (Fin m) :=
  ∑ a : Fin g, Matrix.SymmFrobenius.outerSelf (u a)

/-- Definitional expansion of `kataSigmaMap` as the sum of rank-one `outerSelf` blocks. -/
lemma kataSigmaMap_def {g m : ℕ} (u : Fin g → EuclideanSpace ℝ (Fin m)) :
    kataSigmaMap u = ∑ a : Fin g, Matrix.SymmFrobenius.outerSelf (u a) := rfl

/-- Every `kataSigmaMap` value lies in the positive semidefinite proper cone
`ProperCone.psdCone (Fin m)`. -/
theorem kataSigmaMap_mem_psdCone {g m : ℕ} (u : Fin g → EuclideanSpace ℝ (Fin m)) :
    kataSigmaMap u ∈ ProperCone.psdCone (Fin m) := by
  rw [kataSigmaMap_def]
  exact Submodule.sum_mem (ProperCone.psdCone (Fin m)).toPointedCone
    fun a _ ↦ ProperCone.outerSelf_mem_psdCone (u a)

/-- Frobenius inner product of `kataSigmaMap` features equals the all-pairs sum of squared block
inner products $\sum_{a, b} \langle q_a, k_b \rangle^2$. -/
theorem inner_kataSigmaMap {g m : ℕ} (q k : Fin g → EuclideanSpace ℝ (Fin m)) :
    ⟪kataSigmaMap q, kataSigmaMap k⟫_ℝ = ∑ a : Fin g, ∑ b : Fin g, ⟪q a, k b⟫_ℝ ^ 2 := by
  rw [kataSigmaMap_def, kataSigmaMap_def, sum_inner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun b _ ↦ inner_outerSelf_outerSelf (q a) (k b)

/-- Real vector-space dimension of `Matrix.SymmFrobenius (Fin m)` is `m * (m + 1) / 2`. -/
theorem finrank_symmFrobenius (m : ℕ) :
    Module.finrank ℝ (Matrix.SymmFrobenius (Fin m)) = m * (m + 1) / 2 := by
  rw [(Matrix.SymmFrobenius.svecLinearEquiv m).finrank_eq, Module.finrank_pi,
    Matrix.card_upperTriIdx]

/-- Dominant feature-value state dimension of `kataSigmaMap` for block width `m` and value width
`d_v` equals `(m * (m + 1) / 2) * d_v`. -/
theorem kataSigma_state_finrank (m d_v : ℕ) :
    Module.finrank ℝ (Matrix.SymmFrobenius (Fin m)) * d_v = (m * (m + 1) / 2) * d_v := by
  rw [finrank_symmFrobenius]

/-- Multi-block PSD feature map $\psi_{\mathrm{M}g}(u) = (u_1 u_1^\top, \ldots, u_g u_g^\top)$
living in the $L^2$ direct product of $g$ copies of `Matrix.SymmFrobenius (Fin m)`. -/
noncomputable def kataMultiMap {g m : ℕ} (u : Fin g → EuclideanSpace ℝ (Fin m)) :
    PiLp 2 (fun _ : Fin g ↦ Matrix.SymmFrobenius (Fin m)) :=
  WithLp.toLp 2 fun a : Fin g ↦ Matrix.SymmFrobenius.outerSelf (u a)

/-- Definitional expansion of `kataMultiMap`. -/
lemma kataMultiMap_def {g m : ℕ} (u : Fin g → EuclideanSpace ℝ (Fin m)) :
    kataMultiMap u = WithLp.toLp 2 fun a : Fin g ↦ Matrix.SymmFrobenius.outerSelf (u a) := rfl

/-- Block `a` of `kataMultiMap u` equals `Matrix.SymmFrobenius.outerSelf (u a)`. -/
@[simp, grind =] lemma kataMultiMap_apply {g m : ℕ} (u : Fin g → EuclideanSpace ℝ (Fin m))
    (a : Fin g) :
    (kataMultiMap u).ofLp a = Matrix.SymmFrobenius.outerSelf (u a) := rfl

/-- Each block coordinate of `kataMultiMap u` belongs to `ProperCone.psdCone (Fin m)`. -/
theorem kataMultiMap_apply_mem_psdCone {g m : ℕ} (u : Fin g → EuclideanSpace ℝ (Fin m))
    (a : Fin g) :
    (kataMultiMap u).ofLp a ∈ ProperCone.psdCone (Fin m) :=
  ProperCone.outerSelf_mem_psdCone (u a)

/-- Inner product of `kataMultiMap` features equals the diagonal-block sum of squared inner
products $\sum_{a=1}^g \langle q_a, k_a \rangle^2$. -/
theorem inner_kataMultiMap {g m : ℕ} (q k : Fin g → EuclideanSpace ℝ (Fin m)) :
    ⟪kataMultiMap q, kataMultiMap k⟫_ℝ = ∑ a : Fin g, ⟪q a, k a⟫_ℝ ^ 2 := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun a _ ↦ inner_outerSelf_outerSelf (q a) (k a)

/-- Dominant feature-value state dimension of `kataMultiMap` equals
`g * (m * (m + 1) / 2) * d_v`. -/
theorem kataMulti_state_finrank (g m d_v : ℕ) :
    Module.finrank ℝ (PiLp 2 (fun _ : Fin g ↦ Matrix.SymmFrobenius (Fin m))) * d_v =
      g * (m * (m + 1) / 2) * d_v := by
  have heq : Module.finrank ℝ (PiLp 2 (fun _ : Fin g ↦ Matrix.SymmFrobenius (Fin m))) =
      g * (m * (m + 1) / 2) := by
    rw [(WithLp.linearEquiv 2 ℝ (Fin g → Matrix.SymmFrobenius (Fin m))).finrank_eq,
      Module.finrank_pi_fintype]
    simp [finrank_symmFrobenius]
  rw [heq]

/-- When `g ∣ d` (`0 < g`), the packed state dimensions of `kataSigmaMap` and `kataMultiMap` on
block width `m = d / g` equal `((d / g) * (d / g + 1) / 2) * d_v` and
`(d * (d / g + 1) / 2) * d_v` respectively. -/
theorem kataSigma_and_kataMulti_state_finrank_div {d g : ℕ} (hd : g ∣ d) (d_v : ℕ) :
    Module.finrank ℝ (Matrix.SymmFrobenius (Fin (d / g))) * d_v =
        ((d / g) * (d / g + 1) / 2) * d_v ∧
      Module.finrank ℝ (PiLp 2 (fun _ : Fin g ↦ Matrix.SymmFrobenius (Fin (d / g)))) * d_v =
        (d * (d / g + 1) / 2) * d_v := by
  refine ⟨kataSigma_state_finrank (d / g) d_v, ?_⟩
  rw [kataMulti_state_finrank]
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self (d / g)
  have hmul : d * (d / g + 1) = g * ((d / g) * (d / g + 1)) := by
    rw [← mul_assoc, Nat.mul_div_cancel' hd]
  rw [show k + k = 2 * k by ring] at hk
  rw [hmul, hk, Nat.mul_div_cancel_left k zero_lt_two,
    show g * (2 * k) = 2 * (g * k) by ring, Nat.mul_div_cancel_left (g * k) zero_lt_two]

/-- At `g = 1`, `kataSigmaMap` coincides identically with the full rank-one PSD map `outerSelf` on
the single block. -/
theorem kataSigmaMap_one_eq_outerSelf {m : ℕ} (u : Fin 1 → EuclideanSpace ℝ (Fin m)) :
    kataSigmaMap u = Matrix.SymmFrobenius.outerSelf (u 0) := by
  simp [kataSigmaMap_def]

/-- Canonical linear isometry equivalence identifying the 1-block $L^2$ product
`PiLp 2 (fun _ : Fin 1 ↦ Matrix.SymmFrobenius (Fin m))` with `Matrix.SymmFrobenius (Fin m)`. -/
noncomputable def kataMultiOneEquiv (m : ℕ) :
    PiLp 2 (fun _ : Fin 1 ↦ Matrix.SymmFrobenius (Fin m)) ≃ₗᵢ[ℝ] Matrix.SymmFrobenius (Fin m) where
  toFun x := x.ofLp 0
  invFun X := WithLp.toLp 2 (fun _ : Fin 1 ↦ X)
  left_inv x := by ext a; fin_cases a; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖x.ofLp 0‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    simp

/-- `kataMultiOneEquiv` preserves positive semidefinite cone membership in both directions. -/
theorem kataMultiOneEquiv_mem_psdCone_iff {m : ℕ}
    (x : PiLp 2 (fun _ : Fin 1 ↦ Matrix.SymmFrobenius (Fin m))) :
    kataMultiOneEquiv m x ∈ ProperCone.psdCone (Fin m) ↔
      ∀ a : Fin 1, x.ofLp a ∈ ProperCone.psdCone (Fin m) :=
  ⟨fun h a ↦ by fin_cases a; exact h, fun h ↦ h 0⟩

/-- At `g = 1`, `kataMultiOneEquiv` intertwines `kataMultiMap` with both `outerSelf` and
`kataSigmaMap`. -/
theorem kataMultiOneEquiv_kataMultiMap {m : ℕ} (u : Fin 1 → EuclideanSpace ℝ (Fin m)) :
    kataMultiOneEquiv m (kataMultiMap u) = Matrix.SymmFrobenius.outerSelf (u 0) ∧
      kataMultiOneEquiv m (kataMultiMap u) = kataSigmaMap u :=
  ⟨rfl, (kataSigmaMap_one_eq_outerSelf u).symm⟩

/-! ### 2. Sequential vs. Chunkwise Forward Pass -/

/-- Splitting off the `< m + 1` prefix sum over `Fin N` into the `< m` prefix sum plus
`f ⟨m, hm⟩`. -/
lemma sum_lt_succ_fin {M : Type*} [AddCommMonoid M] {N : ℕ} (f : Fin N → M) {m : ℕ}
    (hm : m < N) :
    (∑ i : Fin N, if i.val < m + 1 then f i else 0) =
      (∑ i : Fin N, if i.val < m then f i else 0) + f ⟨m, hm⟩ := by
  have hsplit : ∀ i : Fin N,
      (if i.val < m + 1 then f i else 0) =
        (if i.val < m then f i else 0) + (if i = ⟨m, hm⟩ then f i else 0) := by
    intro i
    by_cases hi : i = ⟨m, hm⟩
    · subst hi; simp
    · have hne : i.val ≠ m := fun hv ↦ hi (Fin.ext hv)
      split_ifs <;> first | exact (add_zero _).symm | omega
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

/-- Rank-one matrix outer product $k v^\top$ with $(i, j)$-entry $k_i v_j$. -/
def outerRankOne {α β : Type*} (k : α → ℝ) (v : β → ℝ) : Matrix α β ℝ :=
  Matrix.vecMulVec k v

/-- Definitional equality between `outerRankOne` and `Matrix.vecMulVec`. -/
lemma outerRankOne_def {α β : Type*} (k : α → ℝ) (v : β → ℝ) :
    outerRankOne k v = Matrix.vecMulVec k v := rfl

/-- Entrywise evaluation `(outerRankOne k v) i j = k i * v j`. -/
@[simp, grind =] lemma outerRankOne_apply {α β : Type*} (k : α → ℝ) (v : β → ℝ) (i : α) (j : β) :
    outerRankOne k v i j = k i * v j := rfl

/-- Scalar multiplication on `outerRankOne` absorbs into the right factor. -/
lemma smul_outerRankOne {α β : Type*} (c : ℝ) (k : α → ℝ) (w : β → ℝ) :
    c • outerRankOne k w = outerRankOne k (c • w) := by
  ext i j
  simp only [Matrix.smul_apply, outerRankOne_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Transpose-matrix-vector multiplication distributes over finite matrix sums. -/
lemma transpose_sum_mulVec {ι : Type*} {m n : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin n) ℝ) (q : Fin m → ℝ) :
    (∑ x ∈ s, f x)ᵀ *ᵥ q = ∑ x ∈ s, (f x)ᵀ *ᵥ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Matrix.transpose_add, Matrix.add_mulVec, ih, Finset.sum_insert ha]

/-- Reading out a rank-one outer product `(outerRankOne k w)ᵀ *ᵥ q` yields `(k ⬝ᵥ q) • w`. -/
lemma transpose_outerRankOne_mulVec {m n : ℕ} (k q : Fin m → ℝ) (w : Fin n → ℝ) :
    (outerRankOne k w)ᵀ *ᵥ q = (k ⬝ᵥ q) • w := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, outerRankOne_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Column-times-row form `Matrix.replicateCol (Fin 1) k * Matrix.replicateRow (Fin 1) v` equals
`outerRankOne k v`. -/
theorem replicateCol_mul_replicateRow_eq_outerRankOne {α β : Type*} (k : α → ℝ) (v : β → ℝ) :
    Matrix.replicateCol (Fin 1) k * Matrix.replicateRow (Fin 1) v = outerRankOne k v := by
  ext i j
  simp [Matrix.mul_apply]

/-- Sequential causal feature-value state $S_t = \sum_{i \le t} k_i v_i^\top$. -/
def seqStateS {T n_ψ d_v : ℕ} (K : Matrix (Fin T) (Fin n_ψ) ℝ)
    (V : Matrix (Fin T) (Fin d_v) ℝ) (t : Fin T) : Matrix (Fin n_ψ) (Fin d_v) ℝ :=
  ∑ i : Fin T, if i ≤ t then Matrix.replicateCol (Fin 1) (K i) * Matrix.replicateRow (Fin 1) (V i)
    else 0

/-- Sequential causal denominator state $Z_t = \sum_{i \le t} k_i$. -/
def seqStateZ {T n_ψ : ℕ} (K : Matrix (Fin T) (Fin n_ψ) ℝ) (t : Fin T) : Fin n_ψ → ℝ :=
  ∑ i : Fin T, if i ≤ t then K i else 0

/-- Definitional expansion of `seqStateZ`. -/
lemma seqStateZ_def {T n_ψ : ℕ} (K : Matrix (Fin T) (Fin n_ψ) ℝ) (t : Fin T) :
    seqStateZ K t = ∑ i : Fin T, if i ≤ t then K i else 0 := rfl

/-- Sequential numerator readout $S_t^\top q_t \in \mathbb{R}^{d_v}$. -/
def seqNum {T n_ψ d_v : ℕ} (Q K : Matrix (Fin T) (Fin n_ψ) ℝ)
    (V : Matrix (Fin T) (Fin d_v) ℝ) (t : Fin T) : Fin d_v → ℝ :=
  (seqStateS K V t)ᵀ *ᵥ Q t

/-- Sequential denominator readout $q_t^\top Z_t \in \mathbb{R}$. -/
def seqDen {T n_ψ : ℕ} (Q K : Matrix (Fin T) (Fin n_ψ) ℝ) (t : Fin T) : ℝ :=
  Q t ⬝ᵥ seqStateZ K t

/-- Definitional expansion of `seqDen`. -/
lemma seqDen_def {T n_ψ : ℕ} (Q K : Matrix (Fin T) (Fin n_ψ) ℝ) (t : Fin T) :
    seqDen Q K t = Q t ⬝ᵥ seqStateZ K t := rfl

/-- Normalized sequential linear-attention output $(q_t^\top Z_t)^{-1} (S_t^\top q_t)$. -/
noncomputable def seqOut {T n_ψ d_v : ℕ} (Q K : Matrix (Fin T) (Fin n_ψ) ℝ)
    (V : Matrix (Fin T) (Fin d_v) ℝ) (t : Fin T) : Fin d_v → ℝ :=
  (seqDen Q K t)⁻¹ • seqNum Q K V t

/-- Additive tokenwise recurrence $S_{t+1} = S_t + k_{t+1} v_{t+1}^\top$ for `seqStateS`. -/
theorem seqStateS_succ {T n_ψ d_v : ℕ} (K : Matrix (Fin T) (Fin n_ψ) ℝ)
    (V : Matrix (Fin T) (Fin d_v) ℝ) {t : ℕ} (ht : t + 1 < T) :
    seqStateS K V ⟨t + 1, ht⟩ =
      seqStateS K V ⟨t, by omega⟩ +
        Matrix.replicateCol (Fin 1) (K ⟨t + 1, ht⟩) *
          Matrix.replicateRow (Fin 1) (V ⟨t + 1, ht⟩) := by
  let f := fun i : Fin T ↦ Matrix.replicateCol (Fin 1) (K i) * Matrix.replicateRow (Fin 1) (V i)
  have h1 : seqStateS K V ⟨t + 1, ht⟩ = ∑ i : Fin T, if i.val < (t + 1) + 1 then f i else 0 :=
    Finset.sum_congr rfl fun i _ ↦
      ite_congr (propext (by rw [Fin.le_def]; dsimp only; omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h2 : seqStateS K V ⟨t, by omega⟩ = ∑ i : Fin T, if i.val < t + 1 then f i else 0 :=
    Finset.sum_congr rfl fun i _ ↦
      ite_congr (propext (by rw [Fin.le_def]; dsimp only; omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [h1, h2, sum_lt_succ_fin f ht]

/-- Additive tokenwise recurrence $Z_{t+1} = Z_t + k_{t+1}$ for `seqStateZ`. -/
theorem seqStateZ_succ {T n_ψ : ℕ} (K : Matrix (Fin T) (Fin n_ψ) ℝ) {t : ℕ} (ht : t + 1 < T) :
    seqStateZ K ⟨t + 1, ht⟩ = seqStateZ K ⟨t, by omega⟩ + K ⟨t + 1, ht⟩ := by
  have h1 : seqStateZ K ⟨t + 1, ht⟩ = ∑ i : Fin T, if i.val < (t + 1) + 1 then K i else 0 :=
    Finset.sum_congr rfl fun i _ ↦
      ite_congr (propext (by rw [Fin.le_def]; dsimp only; omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h2 : seqStateZ K ⟨t, by omega⟩ = ∑ i : Fin T, if i.val < t + 1 then K i else 0 :=
    Finset.sum_congr rfl fun i _ ↦
      ite_congr (propext (by rw [Fin.le_def]; dsimp only; omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [h1, h2, sum_lt_succ_fin K ht]

/-- Ceiling chunk count $N_C = \lceil T / C \rceil = (T + C - 1) / C$. -/
def numChunks (T C : ℕ) : ℕ := (T + C - 1) / C

/-- Every valid token index `t < T` maps to a valid chunk index `t / C < numChunks T C` for any
positive chunk size `0 < C`. -/
theorem div_lt_numChunks {T C : ℕ} (hC : 0 < C) (t : Fin T) :
    t.val / C < numChunks T C := by
  rw [numChunks, Nat.lt_iff_add_one_le]
  have hmod := Nat.div_add_mod t.val C
  have hlt := t.isLt
  have hle : (t.val / C + 1) * C ≤ T + C - 1 := by
    have h1 : C * (t.val / C) + 1 ≤ T := by omega
    calc (t.val / C + 1) * C
      _ = C * (t.val / C) + C := by ring
      _ ≤ T + C - 1 := by omega
  exact (Nat.le_div_iff_mul_le hC).mpr hle

/-- Zero-padded chunk slice $X_{[c]} \in \mathbb{R}^{C \times n}$ extracting rows
`c * C + r` when `< T` and padding out-of-range tail positions with `0`. -/
def chunkSlice {T n : ℕ} (C : ℕ) (X : Matrix (Fin T) (Fin n) ℝ) (c : ℕ) :
    Matrix (Fin C) (Fin n) ℝ :=
  Matrix.of fun r j ↦ if h : c * C + r.val < T then X ⟨c * C + r.val, h⟩ j else 0

/-- Entrywise formula for `chunkSlice`. -/
@[simp] lemma chunkSlice_apply {T n : ℕ} (C : ℕ) (X : Matrix (Fin T) (Fin n) ℝ) (c : ℕ)
    (r : Fin C) (j : Fin n) :
    chunkSlice C X c r j = if h : c * C + r.val < T then X ⟨c * C + r.val, h⟩ j else 0 := rfl

/-- Lower-triangular $\{0, 1\}$ causal mask $M \in \mathbb{R}^{C \times C}$. -/
def causalMask (C : ℕ) : Matrix (Fin C) (Fin C) ℝ :=
  Matrix.of fun i j ↦ if j ≤ i then 1 else 0

/-- Entrywise formula for `causalMask`. -/
@[simp] lemma causalMask_apply (C : ℕ) (i j : Fin C) :
    causalMask C i j = if j ≤ i then 1 else 0 := rfl

/-- Masked intra-chunk attention matrix $P_c = (Q_{[c]} K_{[c]}^\top) \odot M$. -/
def chunkAttnMask {T n_ψ : ℕ} (C : ℕ) (Q K : Matrix (Fin T) (Fin n_ψ) ℝ) (c : ℕ) :
    Matrix (Fin C) (Fin C) ℝ :=
  (chunkSlice C Q c * (chunkSlice C K c)ᵀ) ⊙ causalMask C

/-- Inter-chunk feature-value state recurrence $S_{[0]} = 0$,
$S_{[c+1]} = S_{[c]} + K_{[c]}^\top V_{[c]}$. -/
def chunkStateS {T n_ψ d_v : ℕ} (C : ℕ) (K : Matrix (Fin T) (Fin n_ψ) ℝ)
    (V : Matrix (Fin T) (Fin d_v) ℝ) : ℕ → Matrix (Fin n_ψ) (Fin d_v) ℝ
  | 0 => 0
  | c + 1 => chunkStateS C K V c + (chunkSlice C K c)ᵀ * chunkSlice C V c

/-- Inter-chunk normalizer state recurrence $Z_{[0]} = 0$,
$Z_{[c+1]} = Z_{[c]} + K_{[c]}^\top \mathbf{1}_C$. -/
def chunkStateZ {T n_ψ : ℕ} (C : ℕ) (K : Matrix (Fin T) (Fin n_ψ) ℝ) : ℕ → (Fin n_ψ → ℝ)
  | 0 => 0
  | c + 1 => chunkStateZ C K c + (chunkSlice C K c)ᵀ *ᵥ 1

/-- Chunkwise numerator $N_{[c]} = Q_{[c]} S_{[c]} + P_c V_{[c]} \in \mathbb{R}^{C \times d_v}$. -/
def chunkNum {T n_ψ d_v : ℕ} (C : ℕ) (Q K : Matrix (Fin T) (Fin n_ψ) ℝ)
    (V : Matrix (Fin T) (Fin d_v) ℝ) (c : ℕ) : Matrix (Fin C) (Fin d_v) ℝ :=
  chunkSlice C Q c * chunkStateS C K V c + chunkAttnMask C Q K c * chunkSlice C V c

/-- Chunkwise denominator $D_{[c]} = Q_{[c]} Z_{[c]} + P_c \mathbf{1}_C \in \mathbb{R}^C$. -/
def chunkDen {T n_ψ : ℕ} (C : ℕ) (Q K : Matrix (Fin T) (Fin n_ψ) ℝ) (c : ℕ) : Fin C → ℝ :=
  chunkSlice C Q c *ᵥ chunkStateZ C K c + chunkAttnMask C Q K c *ᵥ 1

/-- Chunkwise normalized output $O_{[c]} = \mathrm{diag}(D_{[c]}^{-1}) N_{[c]}$. -/
noncomputable def chunkOut {T n_ψ d_v : ℕ} (C : ℕ) (Q K : Matrix (Fin T) (Fin n_ψ) ℝ)
    (V : Matrix (Fin T) (Fin d_v) ℝ) (c : ℕ) : Matrix (Fin C) (Fin d_v) ℝ :=
  Matrix.diagonal (chunkDen C Q K c)⁻¹ * chunkNum C Q K V c

/-- Truncated full-sequence output returned by the chunkwise forward pass. -/
noncomputable def chunkForwardOut {T n_ψ d_v : ℕ} (C : ℕ) (hC : 0 < C)
    (Q K : Matrix (Fin T) (Fin n_ψ) ℝ) (V : Matrix (Fin T) (Fin d_v) ℝ) :
    Matrix (Fin T) (Fin d_v) ℝ :=
  Matrix.of fun t b ↦ chunkOut C Q K V (t.val / C) ⟨t.val % C, Nat.mod_lt t.val hC⟩ b

/-- Whenever every row denominator in chunk `c` is nonzero, `chunkOut` equals the nonsingular
matrix-inverse expression `(Matrix.diagonal (chunkDen C Q K c))⁻¹ * chunkNum C Q K V c`. -/
theorem chunkOut_eq_inv_diagonal_mul {T n_ψ d_v : ℕ} (C : ℕ)
    (Q K : Matrix (Fin T) (Fin n_ψ) ℝ) (V : Matrix (Fin T) (Fin d_v) ℝ) (c : ℕ)
    (hD : ∀ r : Fin C, chunkDen C Q K c r ≠ 0) :
    chunkOut C Q K V c = (Matrix.diagonal (chunkDen C Q K c))⁻¹ * chunkNum C Q K V c := by
  have hinv : (Matrix.diagonal (chunkDen C Q K c))⁻¹ = Matrix.diagonal (chunkDen C Q K c)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (hD i)]
    · simp [hij]
  rw [chunkOut, hinv]

private lemma sum_range_extend_eq {M : Type*} [AddCommMonoid M] {T : ℕ} (f : Fin T → M) (L : ℕ) :
    (∑ n ∈ Finset.range L, if h : n < T then f ⟨n, h⟩ else 0) =
      ∑ i : Fin T, if i.val < L then f i else 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hL : L < T
    · simp only [hL, ↓reduceDIte]
      exact (sum_lt_succ_fin f hL).symm
    · simp only [hL, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiT := i.isLt
      split_ifs <;> first | rfl | omega

private lemma sum_lt_succ_mul_chunk {M : Type*} [AddCommMonoid M] {T C : ℕ} (f : Fin T → M)
    (c : ℕ) :
    (∑ i : Fin T, if i.val < c * C then f i else 0) +
        (∑ s : Fin C, if h : c * C + s.val < T then f ⟨c * C + s.val, h⟩ else 0) =
      ∑ i : Fin T, if i.val < (c + 1) * C then f i else 0 := by
  let g : ℕ → M := fun n ↦ if h : n < T then f ⟨n, h⟩ else 0
  have h1 := (sum_range_extend_eq f (c * C)).symm
  have h2 := (sum_range_extend_eq f ((c + 1) * C)).symm
  have h3 : (∑ s : Fin C, if h : c * C + s.val < T then f ⟨c * C + s.val, h⟩ else 0) =
      ∑ r ∈ Finset.range C, g (c * C + r) :=
    Fin.sum_univ_eq_sum_range (fun r ↦ g (c * C + r)) C
  rw [h1, h2, h3, show (c + 1) * C = c * C + C by ring, Finset.sum_range_add]

private lemma sum_lt_add_causal_chunk {M : Type*} [AddCommMonoid M] {T C : ℕ} (hC : 0 < C)
    (f : Fin T → M) (t : Fin T) :
    (∑ i : Fin T, if i.val < (t.val / C) * C then f i else 0) +
        (∑ s : Fin C,
          if s ≤ ⟨t.val % C, Nat.mod_lt t.val hC⟩ then
            if h : (t.val / C) * C + s.val < T then f ⟨(t.val / C) * C + s.val, h⟩ else 0
          else 0) =
      ∑ i : Fin T, if i ≤ t then f i else 0 := by
  let c := t.val / C
  let r := t.val % C
  let g : ℕ → M := fun n ↦ if h : n < T then f ⟨n, h⟩ else 0
  have hct : c * C + r = t.val := by
    dsimp only [c, r]
    rw [mul_comm, Nat.div_add_mod]
  have hcr : c * C + (r + 1) = t.val + 1 := by omega
  have hrC : r + 1 ≤ C := Nat.succ_le_of_lt (Nat.mod_lt t.val hC)
  have hcausal :
      (∑ s : Fin C,
        if s ≤ ⟨r, Nat.mod_lt t.val hC⟩ then
          if h : c * C + s.val < T then f ⟨c * C + s.val, h⟩ else 0
        else 0) = ∑ k ∈ Finset.range (r + 1), g (c * C + k) := by
    have hfin := Fin.sum_univ_eq_sum_range
      (fun k ↦ if k ≤ r then g (c * C + k) else 0) C
    have hlhs : (∑ s : Fin C,
          if s ≤ ⟨r, Nat.mod_lt t.val hC⟩ then
            if h : c * C + s.val < T then f ⟨c * C + s.val, h⟩ else 0
          else 0) =
        ∑ s : Fin C, if s.val ≤ r then g (c * C + s.val) else 0 := rfl
    have hrange : Finset.range C = Finset.range ((r + 1) + (C - (r + 1))) :=
      congrArg Finset.range (by omega)
    rw [hlhs, hfin, hrange, Finset.sum_range_add]
    have hleft : (∑ k ∈ Finset.range (r + 1), if k ≤ r then g (c * C + k) else 0) =
        ∑ k ∈ Finset.range (r + 1), g (c * C + k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega : k ≤ r) hnot
    have hright : (∑ k ∈ Finset.range (C - (r + 1)),
        if r + 1 + k ≤ r then g (c * C + (r + 1 + k)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega)
    rw [hleft, hright, add_zero]
  rw [← sum_range_extend_eq f (c * C), hcausal, ← Finset.sum_range_add, hcr,
    sum_range_extend_eq f (t.val + 1)]
  exact Finset.sum_congr rfl fun i _ ↦
    ite_congr (propext (by rw [Fin.le_def]; omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Inter-chunk state `chunkStateS` equals the sum of outer products over all tokens strictly
preceding chunk `c`. -/
theorem chunkStateS_eq_sum_lt {T n_ψ d_v : ℕ} (C : ℕ) (K : Matrix (Fin T) (Fin n_ψ) ℝ)
    (V : Matrix (Fin T) (Fin d_v) ℝ) (c : ℕ) :
    chunkStateS C K V c =
      ∑ i : Fin T,
        if i.val < c * C then
          Matrix.replicateCol (Fin 1) (K i) * Matrix.replicateRow (Fin 1) (V i)
        else 0 := by
  induction c with
  | zero => simp [chunkStateS]
  | succ c ih =>
    rw [chunkStateS, ih]
    have hloc : (chunkSlice C K c)ᵀ * chunkSlice C V c =
        ∑ s : Fin C,
          if h : c * C + s.val < T then
            Matrix.replicateCol (Fin 1) (K ⟨c * C + s.val, h⟩) *
              Matrix.replicateRow (Fin 1) (V ⟨c * C + s.val, h⟩)
          else 0 := by
      ext p b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, chunkSlice_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with h
      · simp [Matrix.mul_apply]
      · simp
    rw [hloc]
    exact sum_lt_succ_mul_chunk _ c

/-- Inter-chunk denominator accumulator `chunkStateZ` equals the sum of keys over all tokens
strictly preceding chunk `c`. -/
theorem chunkStateZ_eq_sum_lt {T n_ψ : ℕ} (C : ℕ) (K : Matrix (Fin T) (Fin n_ψ) ℝ) (c : ℕ) :
    chunkStateZ C K c = ∑ i : Fin T, if i.val < c * C then K i else 0 := by
  induction c with
  | zero => simp [chunkStateZ]
  | succ c ih =>
    rw [chunkStateZ, ih]
    have hloc : (chunkSlice C K c)ᵀ *ᵥ 1 =
        ∑ s : Fin C, if h : c * C + s.val < T then K ⟨c * C + s.val, h⟩ else 0 := by
      ext p
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, chunkSlice_apply, Pi.one_apply,
        mul_one, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> rfl
    rw [hloc]
    exact sum_lt_succ_mul_chunk _ c

/-- **Chunkwise Forward Pass Equivalence**: for every sequence length `T`, every positive chunk
size `0 < C` (whether or not `C ∣ T`), and every token `t : Fin T` at chunk `c = t.val / C` and
offset `r = t.val % C`, the chunkwise numerator, denominator, and normalized output match the
sequential tokenwise linear-attention quantities identically. -/
theorem chunkwise_forward_eq_sequential {T n_ψ d_v : ℕ} {C : ℕ} (hC : 0 < C)
    (Q K : Matrix (Fin T) (Fin n_ψ) ℝ) (V : Matrix (Fin T) (Fin d_v) ℝ) (t : Fin T) :
    let c := t.val / C
    let r : Fin C := ⟨t.val % C, Nat.mod_lt t.val hC⟩
    c < numChunks T C ∧
      chunkNum C Q K V c r = seqNum Q K V t ∧
      chunkDen C Q K c r = seqDen Q K t ∧
      chunkOut C Q K V c r = seqOut Q K V t := by
  intro c r
  have hct : c * C + r.val = t.val := by
    dsimp only [c, r]
    rw [mul_comm, Nat.div_add_mod]
  have hcrT : c * C + r.val < T := by
    rw [hct]
    exact t.isLt
  have hQ : chunkSlice C Q c r = Q t := by
    ext p
    simp only [chunkSlice_apply, hcrT, ↓reduceDIte]
    congr 1
    exact Fin.ext hct
  have hnum : chunkNum C Q K V c r = seqNum Q K V t := by
    ext b
    have hinter : (chunkSlice C Q c * chunkStateS C K V c) r b =
        ∑ i : Fin T, if i.val < c * C then (Q t ⬝ᵥ K i) * V i b else 0 := by
      rw [chunkStateS_eq_sum_lt, Matrix.mul_apply]
      have hQ' : ∀ p, chunkSlice C Q c r p = Q t p := congrFun hQ
      simp only [hQ', Matrix.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.val < c * C
      · simp only [hi, ↓reduceIte, replicateCol_mul_replicateRow_eq_outerRankOne,
          outerRankOne_apply, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      · simp [hi]
    have hintra : (chunkAttnMask C Q K c * chunkSlice C V c) r b =
        ∑ s : Fin C,
          if s ≤ r then
            if h : c * C + s.val < T then (Q t ⬝ᵥ K ⟨c * C + s.val, h⟩) * V ⟨c * C + s.val, h⟩ b
            else 0
          else 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [chunkAttnMask, Matrix.hadamard_apply, causalMask_apply, Matrix.mul_apply,
        Matrix.transpose_apply]
      have hQ' : ∀ p, chunkSlice C Q c r p = Q t p := congrFun hQ
      simp only [hQ']
      by_cases hsr : s ≤ r
      · simp only [ite_true, hsr, mul_one, chunkSlice_apply]
        by_cases hsT : c * C + s.val < T
        · simp [hsT, dotProduct]
        · simp [hsT]
      · simp [hsr]
    have hseq : seqNum Q K V t b =
        ∑ i : Fin T, if i ≤ t then (Q t ⬝ᵥ K i) * V i b else 0 := by
      rw [seqNum, seqStateS]
      simp_rw [replicateCol_mul_replicateRow_eq_outerRankOne]
      rw [transpose_sum_mulVec, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ≤ t
      · simp [hi, transpose_outerRankOne_mulVec, dotProduct_comm (K i) (Q t)]
      · simp [hi]
    rw [chunkNum, Matrix.add_apply, hinter, hintra, hseq]
    exact sum_lt_add_causal_chunk hC (fun i ↦ (Q t ⬝ᵥ K i) * V i b) t
  have hden : chunkDen C Q K c r = seqDen Q K t := by
    have hinter : (chunkSlice C Q c *ᵥ chunkStateZ C K c) r =
        ∑ i : Fin T, if i.val < c * C then Q t ⬝ᵥ K i else 0 := by
      rw [chunkStateZ_eq_sum_lt, Matrix.mulVec, dotProduct]
      have hQ' : ∀ p, chunkSlice C Q c r p = Q t p := congrFun hQ
      simp only [hQ', Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.val < c * C
      · simp [hi, dotProduct]
      · simp [hi]
    have hintra : (chunkAttnMask C Q K c *ᵥ 1) r =
        ∑ s : Fin C,
          if s ≤ r then
            if h : c * C + s.val < T then Q t ⬝ᵥ K ⟨c * C + s.val, h⟩ else 0
          else 0 := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [chunkAttnMask, Matrix.hadamard_apply, causalMask_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Pi.one_apply, mul_one]
      have hQ' : ∀ p, chunkSlice C Q c r p = Q t p := congrFun hQ
      simp only [hQ']
      by_cases hsr : s ≤ r
      · simp only [ite_true, hsr, mul_one, chunkSlice_apply]
        by_cases hsT : c * C + s.val < T
        · simp [hsT, dotProduct]
        · simp [hsT]
      · simp [hsr]
    have hseq : seqDen Q K t = ∑ i : Fin T, if i ≤ t then Q t ⬝ᵥ K i else 0 := by
      simp only [seqDen, seqStateZ, dotProduct, Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [chunkDen, Pi.add_apply, hinter, hintra, hseq]
    exact sum_lt_add_causal_chunk hC (fun i ↦ Q t ⬝ᵥ K i) t
  have hout : chunkOut C Q K V c r = seqOut Q K V t := by
    ext b
    simp only [chunkOut, Matrix.diagonal_mul, Pi.inv_apply, seqOut, Pi.smul_apply, smul_eq_mul]
    rw [hden, ← congrFun hnum b]
  exact ⟨div_lt_numChunks hC t, hnum, hden, hout⟩

/-- Truncating the chunkwise forward pass to `T` tokens reproduces `seqOut` identically at every
token `t : Fin T`. -/
theorem chunkForwardOut_eq_seqOut {T n_ψ d_v : ℕ} {C : ℕ} (hC : 0 < C)
    (Q K : Matrix (Fin T) (Fin n_ψ) ℝ) (V : Matrix (Fin T) (Fin d_v) ℝ) (t : Fin T) :
    chunkForwardOut C hC Q K V t = seqOut Q K V t := by
  ext b
  exact congrFun (chunkwise_forward_eq_sequential hC Q K V t).2.2.2 b

/-! ### 3. Associative Tree-Scan Inter-Chunk Reduction -/

/-- One Hillis–Steele parallel associative-scan round of stride `d` on `Fin N → M`. -/
def treeScanStep {M : Type*} [AddCommMonoid M] {N : ℕ} (d : ℕ) (x : Fin N → M) (i : Fin N) : M :=
  if h : d ≤ i.val then x ⟨i.val - d, by omega⟩ + x i else x i

/-- Iterated power-of-two stride associative scan rounds `k = 0, ..., R - 1`. -/
def treeScanRounds {M : Type*} [AddCommMonoid M] {N : ℕ} : ℕ → (Fin N → M) → (Fin N → M)
  | 0, x => x
  | k + 1, x => treeScanStep (2 ^ k) (treeScanRounds k x)

/-- Inclusive parallel tree scan over `Nat.clog 2 N` rounds (`⌈log₂ N⌉`). -/
def inclusiveTreeScan {M : Type*} [AddCommMonoid M] {N : ℕ} (x : Fin N → M) : Fin N → M :=
  treeScanRounds (Nat.clog 2 N) x

/-- Exclusive parallel tree scan obtained by shifting `inclusiveTreeScan` right by one chunk and
inserting `0` at chunk `0`. -/
def exclusiveTreeScan {M : Type*} [AddCommMonoid M] {N : ℕ} (x : Fin N → M) (c : Fin N) : M :=
  if hc : 0 < c.val then inclusiveTreeScan x ⟨c.val - 1, by omega⟩ else 0

/-- **Tree-Scan Window Invariant**: after `k` associative-scan rounds, slot `i` holds the sum of
`x j` over the causal window `{j ≤ i | i < j + 2^k}` of width `2^k`. -/
theorem treeScanRounds_eq_window_sum {M : Type*} [AddCommMonoid M] {N : ℕ} (k : ℕ)
    (x : Fin N → M) (i : Fin N) :
    treeScanRounds k x i =
      ∑ j : Fin N, if i.val < j.val + 2 ^ k ∧ j.val ≤ i.val then x j else 0 := by
  induction k generalizing i with
  | zero =>
    simp only [treeScanRounds, pow_zero]
    have heq : (∑ j : Fin N, if i.val < j.val + 1 ∧ j.val ≤ i.val then x j else 0) =
        ∑ j : Fin N, if j = i then x j else 0 :=
      Finset.sum_congr rfl fun j _ ↦
        ite_congr (propext (by rw [Fin.ext_iff]; omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [heq]
    simp
  | succ k ih =>
    simp only [treeScanRounds, treeScanStep]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hd : 2 ^ k ≤ i.val
    · simp only [hd, ↓reduceDIte]
      rw [ih, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only
      split_ifs <;> first | exact add_zero _ | exact zero_add _ | omega
    · simp only [hd, ↓reduceDIte]
      rw [ih]
      exact Finset.sum_congr rfl fun j _ ↦
        ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- **Inclusive Tree-Scan Prefix Theorem**: after `Nat.clog 2 N` parallel rounds,
`inclusiveTreeScan x c` equals the exact inclusive prefix sum $\sum_{c' \le c} x_{c'}$. -/
theorem inclusiveTreeScan_eq_sum {M : Type*} [AddCommMonoid M] {N : ℕ} (x : Fin N → M)
    (c : Fin N) :
    inclusiveTreeScan x c = ∑ c' : Fin N, if c' ≤ c then x c' else 0 := by
  rw [inclusiveTreeScan, treeScanRounds_eq_window_sum]
  have hclog : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog one_lt_two N
  have hcN : c.val < N := c.isLt
  exact Finset.sum_congr rfl fun c' _ ↦
    ite_congr (propext (by rw [Fin.le_def]; omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- **Exclusive Tree-Scan Prefix Theorem**: after `Nat.clog 2 N` rounds and the 1-slot shift,
`exclusiveTreeScan x c` equals the exact exclusive prefix sum $\sum_{c' < c} x_{c'}$. -/
theorem exclusiveTreeScan_eq_prefix_sum {M : Type*} [AddCommMonoid M] {N : ℕ} (x : Fin N → M)
    (c : Fin N) :
    exclusiveTreeScan x c = ∑ c' : Fin N, if c' < c then x c' else 0 := by
  rw [exclusiveTreeScan]
  by_cases hc : 0 < c.val
  · simp only [hc, ↓reduceDIte]
    rw [inclusiveTreeScan_eq_sum]
    exact Finset.sum_congr rfl fun c' _ ↦
      ite_congr (propext (by rw [Fin.le_def, Fin.lt_def]; dsimp only; omega))
        (fun _ ↦ rfl) (fun _ ↦ rfl)
  · simp only [hc, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun c' _ ↦ ?_
    exact ite_eq_right_iff.mpr fun hlt ↦ by rw [Fin.lt_def] at hlt; omega

/-- Per-chunk local state pair $(S_{[c]}^{\mathrm{loc}}, Z_{[c]}^{\mathrm{loc}}) =
(K_{[c]}^\top V_{[c]}, K_{[c]}^\top \mathbf{1}_C)$ computed independently across chunks. -/
def chunkLocalStateSZ {T n_ψ d_v : ℕ} (C : ℕ) (K : Matrix (Fin T) (Fin n_ψ) ℝ)
    (V : Matrix (Fin T) (Fin d_v) ℝ) (c : Fin (numChunks T C)) :
    Matrix (Fin n_ψ) (Fin d_v) ℝ × (Fin n_ψ → ℝ) :=
  ((chunkSlice C K c.val)ᵀ * chunkSlice C V c.val, (chunkSlice C K c.val)ᵀ *ᵥ 1)

/-- Applying `exclusiveTreeScan` to `chunkLocalStateSZ` reproduces the exact sequential inter-chunk
state `(chunkStateS C K V c, chunkStateZ C K c)` in `Nat.clog 2 (numChunks T C)` parallel rounds. -/
theorem exclusiveTreeScan_chunkLocalStateSZ {T n_ψ d_v : ℕ} (C : ℕ)
    (K : Matrix (Fin T) (Fin n_ψ) ℝ) (V : Matrix (Fin T) (Fin d_v) ℝ)
    (c : Fin (numChunks T C)) :
    exclusiveTreeScan (chunkLocalStateSZ C K V) c =
      (chunkStateS C K V c.val, chunkStateZ C K c.val) := by
  rw [exclusiveTreeScan_eq_prefix_sum]
  have hprefix : ∀ m : ℕ, (hm : m ≤ numChunks T C) →
      (∑ c' : Fin (numChunks T C),
        if c'.val < m then chunkLocalStateSZ C K V c' else 0) =
      (chunkStateS C K V m, chunkStateZ C K m) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, chunkStateS, chunkStateZ]
      rfl
    | succ m ih =>
      have hm' : m < numChunks T C := Nat.lt_of_succ_le hm
      rw [sum_lt_succ_fin _ hm', ih (Nat.le_of_lt hm')]
      simp [chunkLocalStateSZ, chunkStateS, chunkStateZ]
  simpa only [Fin.lt_def] using hprefix c.val (Nat.le_of_lt c.isLt)

end Papers.arxiv_2607_17419
