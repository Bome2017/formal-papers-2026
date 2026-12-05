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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2607_17419.ChunkedRecurrence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Gated and Delta KATA Recurrences and WY-Free Chunked Delta Forward and Backward Passes

This module formalizes the gated and content-erase delta recurrences of Section 5.2 and Appendix
D of
`arXiv:2607.17419v1` under standard Lean axioms, including the complete 11-equation per-chunk
reverse-mode backward pass  (`sections/99_appendix.tex:840-896`):

1. **Gated, convex-gated, and content-erase delta recurrences**: multiplicative unrolling of
   `gatedKataState`, Frobenius norm invariance of `convexGatedKataState`, unit-feature readout
   interpolation and exact overwrite at `β = 1` for `deltaStep` and `gatedDeltaStep`, and causal
   forward-substitution unrolling `seqDeltaState_eq_sum_outer` and `seqDeltaOut_eq_state_readout`.
2. **WY-free chunked delta-rule forward pass via nilpotent Neumann doubling**: strictly
   lower-triangular erase matrix `deltaChunkN`, nilpotency `deltaChunkN_pow_eq_zero`, exact
   inversion of `1 + N` in `Nat.clog 2 C` doublings `neumannDoubling_clog_eq_deltaChunkT`, and
   exact equivalence `chunked_delta_forward_eq_sequential`.
3. **Complete 11-equation per-chunk reverse-mode backward pass**:
   resolvent perturbation `delta_inverse_perturbation`, primitive matrix-inverse and symmetric
   rank-one VJPs (`delta_inverse_vjp_trace_adj`, `outer_self_vjp_trace_adj`), all 11 backward
   cotangent equations (`deltaChunkBwdAqk`, `deltaChunkBwdU`, `deltaChunkBwdT`,
   `deltaChunkBwdVPrime`, `deltaChunkBwdN`, `deltaChunkBwdAkk`, `deltaChunkBwdV`, `deltaChunkBwdS`,
   `deltaChunkBwdK`, `deltaChunkBwdQ`, `deltaChunkBwdBeta`), linearized forward differentials
   (`deltaChunkLinOut`, `deltaChunkLinNextState`), the unconditional Frobenius cotangent VJP adjoint
   identity `delta_chunk_backward_vjp_trace_adj`, and the nonlinear directional-derivative theorem
   `hasDerivAt_delta_chunk_cotangent_pairing`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_17419

open scoped InnerProductSpace Matrix Topology

/-! ### 1. GatedKATA, DeltaKATA, and GatedDeltaKATA Recurrences -/

/-- Multiplicatively gated linear-attention state recurrence
$S_0 = 0$, $S_{t+1} = \gamma_t S_t + k_t v_t^\top$. -/
def gatedKataState {n_ψ d_v : ℕ} (γ : ℕ → ℝ) (k : ℕ → Fin n_ψ → ℝ) (v : ℕ → Fin d_v → ℝ) :
    ℕ → Matrix (Fin n_ψ) (Fin d_v) ℝ
  | 0 => 0
  | t + 1 => γ t • gatedKataState γ k v t + outerRankOne (k t) (v t)

/-- Unrolling `gatedKataState` assigns each write $s < t$ the cumulative multiplicative gate weight
$\prod_{r \in (s, t)} \gamma_r$. -/
theorem gatedKataState_eq_sum {n_ψ d_v : ℕ} (γ : ℕ → ℝ) (k : ℕ → Fin n_ψ → ℝ)
    (v : ℕ → Fin d_v → ℝ) (t : ℕ) :
    gatedKataState γ k v t =
      ∑ s ∈ Finset.range t, (∏ r ∈ Finset.Ioo s t, γ r) • outerRankOne (k s) (v s) := by
  induction t with
  | zero => simp [gatedKataState]
  | succ t ih =>
    rw [gatedKataState, ih, Finset.sum_range_succ, Finset.smul_sum]
    have hlast : ∏ r ∈ Finset.Ioo t (t + 1), γ r = 1 := by
      have hemp : Finset.Ioo t (t + 1) = ∅ := by ext r; simp
      rw [hemp, Finset.prod_empty]
    rw [hlast, one_smul]; congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    have hIoo : Finset.Ioo s (t + 1) = insert t (Finset.Ioo s t) := by
      ext r; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [hIoo, Finset.prod_insert (by simp), mul_smul]

/-- Convex-gate ablation state recurrence $S_0 = 0$,
$S_{t+1} = \gamma_t S_t + (1 - \gamma_t) k_t v_t^\top$. -/
def convexGatedKataState {n_ψ d_v : ℕ} (γ : ℕ → ℝ) (k : ℕ → Fin n_ψ → ℝ)
    (v : ℕ → Fin d_v → ℝ) : ℕ → Matrix (Fin n_ψ) (Fin d_v) ℝ
  | 0 => 0
  | t + 1 => γ t • convexGatedKataState γ k v t + (1 - γ t) • outerRankOne (k t) (v t)

open scoped Matrix.Norms.Frobenius in
/-- For gates $\gamma_s \in [0, 1]$ and instantaneous bindings bounded in Frobenius norm by
$B \ge 0$, every state `convexGatedKataState γ k v t` stays bounded in Frobenius norm by $B$. -/
theorem norm_convexGatedKataState_le {n_ψ d_v : ℕ} (γ : ℕ → ℝ) (k : ℕ → Fin n_ψ → ℝ)
    (v : ℕ → Fin d_v → ℝ) {B : ℝ} (hB : 0 ≤ B) (t : ℕ)
    (hγ : ∀ s < t, 0 ≤ γ s ∧ γ s ≤ 1) (hkv : ∀ s < t, ‖outerRankOne (k s) (v s)‖ ≤ B) :
    ‖convexGatedKataState γ k v t‖ ≤ B := by
  induction t with
  | zero => simpa [convexGatedKataState] using hB
  | succ t ih =>
    rw [convexGatedKataState]
    have ht := hγ t (Nat.lt_succ_self t)
    have hprev := ih (fun s hs ↦ hγ s (Nat.lt_succ_of_lt hs))
      (fun s hs ↦ hkv s (Nat.lt_succ_of_lt hs))
    have hcur := hkv t (Nat.lt_succ_self t)
    calc ‖γ t • convexGatedKataState γ k v t + (1 - γ t) • outerRankOne (k t) (v t)‖
      _ ≤ ‖γ t • convexGatedKataState γ k v t‖ + ‖(1 - γ t) • outerRankOne (k t) (v t)‖ :=
          norm_add_le _ _
      _ = |γ t| * ‖convexGatedKataState γ k v t‖ + |1 - γ t| * ‖outerRankOne (k t) (v t)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = γ t * ‖convexGatedKataState γ k v t‖ + (1 - γ t) * ‖outerRankOne (k t) (v t)‖ := by
          rw [abs_of_nonneg ht.1, abs_of_nonneg (by linarith)]
      _ ≤ γ t * B + (1 - γ t) * B :=
          add_le_add (mul_le_mul_of_nonneg_left hprev ht.1)
            (mul_le_mul_of_nonneg_left hcur (by linarith))
      _ = B := by ring

/-- One content-erase delta-rule step $S + \beta k (v - S^\top k)^\top$. -/
def deltaStep {n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : ℝ) (k : Fin n_ψ → ℝ)
    (v : Fin d_v → ℝ) : Matrix (Fin n_ψ) (Fin d_v) ℝ :=
  S + β • outerRankOne k (v - Sᵀ *ᵥ k)

/-- One gated delta-rule step $\gamma (S - \beta k (S^\top k)^\top) + \beta k v^\top$. -/
def gatedDeltaStep {n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (γ β : ℝ)
    (k : Fin n_ψ → ℝ) (v : Fin d_v → ℝ) : Matrix (Fin n_ψ) (Fin d_v) ℝ :=
  γ • (S - β • outerRankOne k (Sᵀ *ᵥ k)) + β • outerRankOne k v

/-- Matrix-projection equivalence $\gamma (S - \beta (k k^\top) S) + \beta k v^\top$ for
`gatedDeltaStep`. -/
theorem gatedDeltaStep_eq_erase_mul {n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (γ β : ℝ)
    (k : Fin n_ψ → ℝ) (v : Fin d_v → ℝ) :
    gatedDeltaStep S γ β k v = γ • (S - β • (outerRankOne k k * S)) + β • outerRankOne k v := by
  have herase : outerRankOne k k * S = outerRankOne k (Sᵀ *ᵥ k) := by
    ext i j
    simp only [Matrix.mul_apply, outerRankOne_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [herase, gatedDeltaStep]

/-- At unit decay gate `γ = 1`, `gatedDeltaStep` reduces identically to `deltaStep`. -/
@[simp] theorem gatedDeltaStep_one {n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : ℝ)
    (k : Fin n_ψ → ℝ) (v : Fin d_v → ℝ) :
    gatedDeltaStep S 1 β k v = deltaStep S β k v := by
  ext i j
  simp only [gatedDeltaStep, deltaStep, one_smul, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, outerRankOne_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- For any unit-norm feature vector `k ⬝ᵥ k = 1`, reading `deltaStep S β k v` at `k` interpolates
linearly as `(1 - β) • (Sᵀ *ᵥ k) + β • v`. -/
theorem deltaStep_readout_of_unit {n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : ℝ)
    {k : Fin n_ψ → ℝ} (hk : k ⬝ᵥ k = 1) (v : Fin d_v → ℝ) :
    (deltaStep S β k v)ᵀ *ᵥ k = (1 - β) • (Sᵀ *ᵥ k) + β • v := by
  rw [deltaStep, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mulVec,
    Matrix.smul_mulVec, transpose_outerRankOne_mulVec, hk, one_smul]
  ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- **Exact Delta-Rule Overwrite**: for unit-norm feature `k ⬝ᵥ k = 1` and full step strength
`β = 1`, reading `deltaStep S 1 k v` at `k` recovers `v` with zero residual interference. -/
theorem deltaStep_exact_overwrite {n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ)
    {k : Fin n_ψ → ℝ} (hk : k ⬝ᵥ k = 1) (v : Fin d_v → ℝ) :
    (deltaStep S 1 k v)ᵀ *ᵥ k = v := by
  rw [deltaStep_readout_of_unit S 1 hk v]; simp

/-- Sequential delta-rule state trajectory starting from an entering state `S₀` over `C` steps. -/
def seqDeltaStateFrom {C n_ψ d_v : ℕ} (S₀ : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : Fin C → ℝ)
    (K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c : Matrix (Fin C) (Fin d_v) ℝ) :
    ℕ → Matrix (Fin n_ψ) (Fin d_v) ℝ
  | 0 => S₀
  | t + 1 =>
      if h : t < C then
        deltaStep (seqDeltaStateFrom S₀ β K_c V_c t) (β ⟨t, h⟩) (K_c ⟨t, h⟩) (V_c ⟨t, h⟩)
      else seqDeltaStateFrom S₀ β K_c V_c t

/-- Sequential delta-rule state after token `t : Fin T` starting from zero initial state. -/
def seqDeltaState {T n_ψ d_v : ℕ} (β : Fin T → ℝ) (K : Matrix (Fin T) (Fin n_ψ) ℝ)
    (V : Matrix (Fin T) (Fin d_v) ℝ) (t : Fin T) : Matrix (Fin n_ψ) (Fin d_v) ℝ :=
  seqDeltaStateFrom 0 β K V (t.val + 1)

/-- Sequential delta-rule pseudo-values defined by causal forward substitution
$u_t = \beta_t (v_t - \sum_{s < t} (k_s \cdot k_t) u_s)$. -/
def seqDeltaPseudoVal {T n_ψ d_v : ℕ} (β : Fin T → ℝ) (K : Matrix (Fin T) (Fin n_ψ) ℝ)
    (V : Matrix (Fin T) (Fin d_v) ℝ) (t : Fin T) : Fin d_v → ℝ :=
  β t • (V t - ∑ s ∈ Finset.univ.attach,
    if s.1 < t then (K s.1 ⬝ᵥ K t) • seqDeltaPseudoVal β K V s.1 else 0)
termination_by t.val
decreasing_by assumption

/-- Causal forward-substitution formula for `seqDeltaPseudoVal`. -/
theorem seqDeltaPseudoVal_eq {T n_ψ d_v : ℕ} (β : Fin T → ℝ)
    (K : Matrix (Fin T) (Fin n_ψ) ℝ) (V : Matrix (Fin T) (Fin d_v) ℝ) (t : Fin T) :
    seqDeltaPseudoVal β K V t =
      β t • (V t - ∑ s : Fin T,
        if s < t then (K s ⬝ᵥ K t) • seqDeltaPseudoVal β K V s else 0) := by
  conv_lhs => rw [seqDeltaPseudoVal]
  congr 2
  exact Finset.sum_attach Finset.univ fun s ↦
    if s < t then (K s ⬝ᵥ K t) • seqDeltaPseudoVal β K V s else 0

/-- Sequential unnormalized delta-rule readout $o_t = \sum_{s \le t} (q_t \cdot k_s) u_s$. -/
def seqDeltaOut {T n_ψ d_v : ℕ} (β : Fin T → ℝ) (Q K : Matrix (Fin T) (Fin n_ψ) ℝ)
    (V : Matrix (Fin T) (Fin d_v) ℝ) (t : Fin T) : Fin d_v → ℝ :=
  ∑ s : Fin T, if s ≤ t then (Q t ⬝ᵥ K s) • seqDeltaPseudoVal β K V s else 0

private lemma seqDeltaStateFrom_eq_add_sum {C n_ψ d_v : ℕ} (S₀ : Matrix (Fin n_ψ) (Fin d_v) ℝ)
    (β : Fin C → ℝ) (K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c : Matrix (Fin C) (Fin d_v) ℝ)
    {m : ℕ} (hm : m ≤ C) :
    seqDeltaStateFrom S₀ β K_c V_c m =
      S₀ + ∑ s : Fin C,
        if s.val < m then outerRankOne (K_c s) (seqDeltaPseudoVal β K_c (V_c - K_c * S₀) s)
        else 0 := by
  induction m with
  | zero => simp [seqDeltaStateFrom]
  | succ m ih =>
    have hmC : m < C := Nat.lt_of_succ_le hm
    simp only [seqDeltaStateFrom, hmC, ↓reduceDIte]
    rw [ih (Nat.le_of_lt hmC)]
    let t : Fin C := ⟨m, hmC⟩
    let u := seqDeltaPseudoVal β K_c (V_c - K_c * S₀)
    have hread :
        (S₀ + ∑ s : Fin C, if s.val < m then outerRankOne (K_c s) (u s) else 0)ᵀ *ᵥ K_c t =
          S₀ᵀ *ᵥ K_c t + ∑ s : Fin C, if s < t then (K_c s ⬝ᵥ K_c t) • u s else 0 := by
      rw [Matrix.transpose_add, Matrix.add_mulVec, transpose_sum_mulVec]; congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change (if s < t then outerRankOne (K_c s) (u s) else 0)ᵀ *ᵥ K_c t =
        if s < t then (K_c s ⬝ᵥ K_c t) • u s else 0
      by_cases hs : s < t <;> simp [hs, transpose_outerRankOne_mulVec]
    have hVsub : V_c t - S₀ᵀ *ᵥ K_c t = (V_c - K_c * S₀) t := by
      ext j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    change deltaStep (S₀ + ∑ s : Fin C, if s.val < m then outerRankOne (K_c s) (u s) else 0)
        (β t) (K_c t) (V_c t) =
      S₀ + ∑ s : Fin C, if s.val < m + 1 then outerRankOne (K_c s) (u s) else 0
    rw [deltaStep, hread, sub_add_eq_sub_sub, hVsub, smul_outerRankOne,
      ← seqDeltaPseudoVal_eq β K_c (V_c - K_c * S₀) t, add_assoc,
      ← sum_lt_succ_fin (fun s ↦ outerRankOne (K_c s) (u s)) hmC]

/-- Sequential `deltaStep` state at token `t` equals $\sum_{s \le t} k_s u_s^\top$ where $u_s$ are
the causal forward-substitution pseudo-values `seqDeltaPseudoVal`. -/
theorem seqDeltaState_eq_sum_outer {T n_ψ d_v : ℕ} (β : Fin T → ℝ)
    (K : Matrix (Fin T) (Fin n_ψ) ℝ) (V : Matrix (Fin T) (Fin d_v) ℝ) (t : Fin T) :
    seqDeltaState β K V t =
      ∑ s : Fin T, if s ≤ t then outerRankOne (K s) (seqDeltaPseudoVal β K V s) else 0 := by
  rw [seqDeltaState, seqDeltaStateFrom_eq_add_sum 0 β K V (Nat.succ_le_of_lt t.isLt), zero_add]
  simp only [Matrix.mul_zero, sub_zero]
  exact Finset.sum_congr rfl fun s _ ↦
    ite_congr (propext (by rw [Fin.le_def]; omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Sequential pseudo-value readout `seqDeltaOut` equals the linear state readout
`(seqDeltaState β K V t)ᵀ *ᵥ Q t`. -/
theorem seqDeltaOut_eq_state_readout {T n_ψ d_v : ℕ} (β : Fin T → ℝ)
    (Q K : Matrix (Fin T) (Fin n_ψ) ℝ) (V : Matrix (Fin T) (Fin d_v) ℝ) (t : Fin T) :
    seqDeltaOut β Q K V t = (seqDeltaState β K V t)ᵀ *ᵥ Q t := by
  rw [seqDeltaState_eq_sum_outer, transpose_sum_mulVec, seqDeltaOut]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs with hs
  · rw [transpose_outerRankOne_mulVec, dotProduct_comm]
  · simp

/-! ### 2. WY-Free Chunked Delta-Rule Forward Pass and Neumann Doubling -/

/-- Pairwise feature inner-product block $A = X Y^\top \in \mathbb{R}^{C \times C}$ with
$A_{i j} = X_i \cdot Y_j$. -/
def gramBlock {C n_ψ : ℕ} (X Y : Matrix (Fin C) (Fin n_ψ) ℝ) : Matrix (Fin C) (Fin C) ℝ := X * Yᵀ

/-- Entrywise evaluation `(gramBlock X Y) i j = X i ⬝ᵥ Y j`. -/
@[simp] lemma gramBlock_apply {C n_ψ : ℕ} (X Y : Matrix (Fin C) (Fin n_ψ) ℝ) (i j : Fin C) :
    gramBlock X Y i j = X i ⬝ᵥ Y j := by simp [gramBlock, Matrix.mul_apply, dotProduct]

/-- Under isometric `svec` packing of `kataSigmaMap`, `gramBlock` evaluates directly from raw
block projections as $\sum_{a, b} \langle q_{i, a}, k_{j, b} \rangle^2$ without materializing
$n_\psi \times n_\psi$ matrices. -/
theorem gramBlock_svec_kataSigmaMap {C g m : ℕ}
    (q k : Fin C → Fin g → EuclideanSpace ℝ (Fin m)) (i j : Fin C) :
    let ψ := fun u : Fin g → EuclideanSpace ℝ (Fin m) ↦ (kataSigmaMap u).toMatrix.svec
    (Matrix.of (fun r ↦ ψ (q r)) * (Matrix.of (fun r ↦ ψ (k r)))ᵀ) i j =
      ∑ a : Fin g, ∑ b : Fin g, ⟪q i a, k j b⟫_ℝ ^ 2 := by
  intro ψ
  have hdot : ψ (q i) ⬝ᵥ ψ (k j) = ⟪kataSigmaMap (q i), kataSigmaMap (k j)⟫_ℝ := by
    rw [Matrix.dotProduct_svec_eq_trace_mul (kataSigmaMap (q i)).isSymm_toMatrix
      (kataSigmaMap (k j)).isSymm_toMatrix, ← Matrix.SymmFrobenius.inner_eq_trace_mul]
  calc (Matrix.of (fun r ↦ ψ (q r)) * (Matrix.of (fun r ↦ ψ (k r)))ᵀ) i j
    _ = ψ (q i) ⬝ᵥ ψ (k j) := by simp [Matrix.mul_apply, dotProduct]
    _ = ∑ a : Fin g, ∑ b : Fin g, ⟪q i a, k j b⟫_ℝ ^ 2 := hdot.trans (inner_kataSigmaMap _ _)

/-- Strictly lower-triangular truncation $\mathrm{tril}(M, -1)$. -/
def trilStrict {C : ℕ} (M : Matrix (Fin C) (Fin C) ℝ) : Matrix (Fin C) (Fin C) ℝ :=
  Matrix.of fun i j ↦ if j < i then M i j else 0

/-- Entrywise formula for `trilStrict`. -/
@[simp] lemma trilStrict_apply {C : ℕ} (M : Matrix (Fin C) (Fin C) ℝ) (i j : Fin C) :
    trilStrict M i j = if j < i then M i j else 0 := rfl

/-- Weakly lower-triangular causal truncation $\mathrm{tril}(M)$. -/
def trilWeak {C : ℕ} (M : Matrix (Fin C) (Fin C) ℝ) : Matrix (Fin C) (Fin C) ℝ :=
  Matrix.of fun i j ↦ if j ≤ i then M i j else 0

/-- Entrywise formula for `trilWeak`. -/
@[simp] lemma trilWeak_apply {C : ℕ} (M : Matrix (Fin C) (Fin C) ℝ) (i j : Fin C) :
    trilWeak M i j = if j ≤ i then M i j else 0 := rfl

/-- Strictly lower-triangular in-chunk erase matrix
$N = \mathrm{diag}(\beta)\,\mathrm{tril}(K_c K_c^\top, -1)$. -/
def deltaChunkN {C n_ψ : ℕ} (β : Fin C → ℝ) (K_c : Matrix (Fin C) (Fin n_ψ) ℝ) :
    Matrix (Fin C) (Fin C) ℝ :=
  Matrix.diagonal β * trilStrict (gramBlock K_c K_c)

private lemma pow_apply_eq_zero_of_strict_lower {C : ℕ} {M : Matrix (Fin C) (Fin C) ℝ}
    (hM : ∀ i j : Fin C, i ≤ j → M i j = 0) (r : ℕ) {i j : Fin C} (hij : i.val < j.val + r) :
    (M ^ r) i j = 0 := by
  induction r generalizing i j with
  | zero => have hne : i ≠ j := fun h ↦ by subst h; omega
            simp [hne]
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkj : k ≤ j
    · rw [hM k j hkj, mul_zero]
    · rw [ih (by rw [Fin.not_le, Fin.lt_def] at hkj; omega), zero_mul]

/-- Every strictly lower-triangular `C × C` matrix satisfies `M ^ r = 0` for all `r ≥ C`. -/
theorem pow_eq_zero_of_strict_lower {C : ℕ} {M : Matrix (Fin C) (Fin C) ℝ}
    (hM : ∀ i j : Fin C, i ≤ j → M i j = 0) {r : ℕ} (hr : C ≤ r) : M ^ r = 0 := by
  ext i j; exact pow_apply_eq_zero_of_strict_lower hM r (by have := i.isLt; omega)

/-- `deltaChunkN β K_c` is strictly lower-triangular (`i ≤ j → N i j = 0`). -/
theorem deltaChunkN_eq_zero_of_le {C n_ψ : ℕ} (β : Fin C → ℝ)
    (K_c : Matrix (Fin C) (Fin n_ψ) ℝ) {i j : Fin C} (hij : i ≤ j) :
    deltaChunkN β K_c i j = 0 := by
  simp [deltaChunkN, Matrix.diagonal_mul, not_lt_of_ge hij]

/-- **Nilpotency of `deltaChunkN`**: `(deltaChunkN β K_c) ^ C = 0`. -/
theorem deltaChunkN_pow_eq_zero {C n_ψ : ℕ} (β : Fin C → ℝ) (K_c : Matrix (Fin C) (Fin n_ψ) ℝ) :
    deltaChunkN β K_c ^ C = 0 :=
  pow_eq_zero_of_strict_lower (fun _ _ h ↦ deltaChunkN_eq_zero_of_le β K_c h) le_rfl

/-- Truncated Neumann series $T = \sum_{r=0}^{C-1} (-N)^r$ inverting $I + N$ for strictly
lower-triangular $N$. -/
def deltaChunkT {C : ℕ} (N : Matrix (Fin C) (Fin C) ℝ) : Matrix (Fin C) (Fin C) ℝ :=
  ∑ r ∈ Finset.range C, (-N) ^ r

private lemma one_sub_mul_geom_sum {R : Type*} [Ring R] (X : R) (n : ℕ) :
    (1 - X) * (∑ r ∈ Finset.range n, X ^ r) = 1 - X ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel

private lemma geom_sum_mul_one_sub {R : Type*} [Ring R] (X : R) (n : ℕ) :
    (∑ r ∈ Finset.range n, X ^ r) * (1 - X) = 1 - X ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]; abel

/-- For any strictly lower-triangular `N`, `(1 + N) * deltaChunkT N = 1`. -/
theorem one_add_mul_deltaChunkT {C : ℕ} {N : Matrix (Fin C) (Fin C) ℝ}
    (hN : ∀ i j : Fin C, i ≤ j → N i j = 0) : (1 + N) * deltaChunkT N = 1 := by
  have hneg : ∀ i j : Fin C, i ≤ j → (-N) i j = 0 := fun i j hij ↦ by simp [hN i j hij]
  by_cases hC : C = 0
  · subst hC; ext i; exact Fin.elim0 i
  · rw [show 1 + N = 1 - (-N) by abel, deltaChunkT, one_sub_mul_geom_sum,
      pow_eq_zero_of_strict_lower hneg le_rfl, sub_zero]

/-- For any strictly lower-triangular `N`, `deltaChunkT N * (1 + N) = 1`. -/
theorem deltaChunkT_mul_one_add {C : ℕ} {N : Matrix (Fin C) (Fin C) ℝ}
    (hN : ∀ i j : Fin C, i ≤ j → N i j = 0) : deltaChunkT N * (1 + N) = 1 := by
  have hneg : ∀ i j : Fin C, i ≤ j → (-N) i j = 0 := fun i j hij ↦ by simp [hN i j hij]
  by_cases hC : C = 0
  · subst hC; ext i; exact Fin.elim0 i
  · rw [show 1 + N = 1 - (-N) by abel, deltaChunkT, geom_sum_mul_one_sub,
      pow_eq_zero_of_strict_lower hneg le_rfl, sub_zero]

/-- For any strictly lower-triangular `N`, `1 + N` is a unit with exact inverse `deltaChunkT N`. -/
theorem isUnit_one_add_and_inv_eq_deltaChunkT {C : ℕ} {N : Matrix (Fin C) (Fin C) ℝ}
    (hN : ∀ i j : Fin C, i ≤ j → N i j = 0) :
    IsUnit (1 + N) ∧ (1 + N)⁻¹ = deltaChunkT N := by
  have hL := one_add_mul_deltaChunkT hN
  exact ⟨⟨⟨1 + N, deltaChunkT N, hL, deltaChunkT_mul_one_add hN⟩, rfl⟩, Matrix.inv_eq_right_inv hL⟩

/-- Iterated Neumann doubling product $\prod_{j=0}^{d-1} (I + (-N)^{2^j})$. -/
def neumannDoubling {C : ℕ} (N : Matrix (Fin C) (Fin C) ℝ) : ℕ → Matrix (Fin C) (Fin C) ℝ
  | 0 => 1
  | d + 1 => neumannDoubling N d * (1 + (-N) ^ (2 ^ d))

/-- List-product representation of `neumannDoubling N d`. -/
theorem neumannDoubling_eq_list_prod {C : ℕ} (N : Matrix (Fin C) (Fin C) ℝ) (d : ℕ) :
    neumannDoubling N d = ((List.range d).map fun j ↦ 1 + (-N) ^ (2 ^ j)).prod := by
  induction d with
  | zero => simp [neumannDoubling]
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ← ih, neumannDoubling]

private lemma one_add_mul_neumannDoubling {C : ℕ} (N : Matrix (Fin C) (Fin C) ℝ) (d : ℕ) :
    (1 + N) * neumannDoubling N d = 1 - (-N) ^ (2 ^ d) := by
  induction d with
  | zero => simp only [neumannDoubling, mul_one, pow_zero, pow_one]; abel
  | succ d ih =>
    rw [neumannDoubling, ← Matrix.mul_assoc, ih]
    have hmul : ∀ A : Matrix (Fin C) (Fin C) ℝ, (1 - A) * (1 + A) = 1 - A * A := fun A ↦ by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]; abel
    rw [hmul, ← pow_add, show 2 ^ d + 2 ^ d = 2 ^ (d + 1) by ring]

/-- **Neumann Doubling Exactness**: for any strictly lower-triangular `C × C` matrix `N`,
`Nat.clog 2 C` (`⌈log₂ C⌉`) Neumann doublings equal the exact inverse `deltaChunkT N`. -/
theorem neumannDoubling_clog_eq_deltaChunkT {C : ℕ} {N : Matrix (Fin C) (Fin C) ℝ}
    (hN : ∀ i j : Fin C, i ≤ j → N i j = 0) :
    neumannDoubling N (Nat.clog 2 C) = deltaChunkT N := by
  by_cases hC : C = 0
  · subst hC; ext i; exact Fin.elim0 i
  · have hneg : ∀ i j : Fin C, i ≤ j → (-N) i j = 0 := fun i j hij ↦ by simp [hN i j hij]
    have hR : (1 + N) * neumannDoubling N (Nat.clog 2 C) = 1 := by
      rw [one_add_mul_neumannDoubling,
        pow_eq_zero_of_strict_lower hneg (Nat.le_pow_clog one_lt_two C), sub_zero]
    calc neumannDoubling N (Nat.clog 2 C)
      _ = (deltaChunkT N * (1 + N)) * neumannDoubling N (Nat.clog 2 C) := by
          rw [deltaChunkT_mul_one_add hN, Matrix.one_mul]
      _ = deltaChunkT N * ((1 + N) * neumannDoubling N (Nat.clog 2 C)) := Matrix.mul_assoc _ _ _
      _ = deltaChunkT N := by rw [hR, Matrix.mul_one]

/-- Residual chunk values $V' = V_c - K_c S$ entering a WY-free delta-rule chunk. -/
def deltaChunkVPrime {C n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ)
    (K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c : Matrix (Fin C) (Fin d_v) ℝ) :
    Matrix (Fin C) (Fin d_v) ℝ := V_c - K_c * S

/-- WY-free chunked pseudo-value matrix $U = T\,\mathrm{diag}(\beta)\,V'$. -/
def deltaChunkU {C n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : Fin C → ℝ)
    (K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c : Matrix (Fin C) (Fin d_v) ℝ) :
    Matrix (Fin C) (Fin d_v) ℝ :=
  deltaChunkT (deltaChunkN β K_c) * Matrix.diagonal β * deltaChunkVPrime S K_c V_c

/-- WY-free chunked delta-rule output $O_c = Q_c S + \mathrm{tril}(Q_c K_c^\top) U$. -/
def deltaChunkOut {C n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : Fin C → ℝ)
    (Q_c K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c : Matrix (Fin C) (Fin d_v) ℝ) :
    Matrix (Fin C) (Fin d_v) ℝ :=
  Q_c * S + trilWeak (gramBlock Q_c K_c) * deltaChunkU S β K_c V_c

/-- WY-free chunked delta-rule outgoing state $S' = S + K_c^\top U$. -/
def deltaChunkNextState {C n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : Fin C → ℝ)
    (K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c : Matrix (Fin C) (Fin d_v) ℝ) :
    Matrix (Fin n_ψ) (Fin d_v) ℝ := S + K_cᵀ * deltaChunkU S β K_c V_c

/-- **WY-Free Chunked Delta-Rule Forward Equivalence**: for any entering state `S`, per-token
strengths `β`, queries `Q_c`, keys `K_c`, and values `V_c` on a chunk of length `C`:
1. `U = deltaChunkU S β K_c V_c` solves `(1 + N) * U = Matrix.diagonal β * V'` and agrees rowwise
   with `seqDeltaPseudoVal β K_c V'`;
2. `deltaChunkNextState S β K_c V_c` equals the sequential `deltaStep` state after all `C` tokens;
3. `deltaChunkOut S β Q_c K_c V_c r` equals the sequential `deltaStep` readout at every token
   `r : Fin C`. -/
theorem chunked_delta_forward_eq_sequential {C n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ)
    (β : Fin C → ℝ) (Q_c K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c : Matrix (Fin C) (Fin d_v) ℝ) :
    let N := deltaChunkN β K_c
    let V' := deltaChunkVPrime S K_c V_c
    let U := deltaChunkU S β K_c V_c
    (1 + N) * U = Matrix.diagonal β * V' ∧
      (∀ r : Fin C, U r = seqDeltaPseudoVal β K_c V' r) ∧
      deltaChunkNextState S β K_c V_c = seqDeltaStateFrom S β K_c V_c C ∧
      (∀ r : Fin C,
        deltaChunkOut S β Q_c K_c V_c r =
          (seqDeltaStateFrom S β K_c V_c (r.val + 1))ᵀ *ᵥ Q_c r) := by
  intro N V' U
  have hN : ∀ i j : Fin C, i ≤ j → N i j = 0 := fun _ _ h ↦ deltaChunkN_eq_zero_of_le β K_c h
  have hlin : (1 + N) * U = Matrix.diagonal β * V' := by
    change (1 + N) * (deltaChunkT N * Matrix.diagonal β * V') = Matrix.diagonal β * V'
    rw [Matrix.mul_assoc (deltaChunkT N), ← Matrix.mul_assoc (1 + N),
      one_add_mul_deltaChunkT hN, Matrix.one_mul]
  let Useq : Matrix (Fin C) (Fin d_v) ℝ := Matrix.of fun r j ↦ seqDeltaPseudoVal β K_c V' r j
  have hUseq_lin : (1 + N) * Useq = Matrix.diagonal β * V' := by
    ext r j
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.diagonal_mul]
    have hr := congrFun (seqDeltaPseudoVal_eq β K_c V' r) j
    simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, ite_apply, Pi.zero_apply,
      smul_eq_mul] at hr
    have hNr : (N * Useq) r j =
        β r * ∑ s : Fin C,
          if s < r then (K_c s ⬝ᵥ K_c r) * seqDeltaPseudoVal β K_c V' s j else 0 := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [N, deltaChunkN, Matrix.diagonal_mul, trilStrict_apply, gramBlock_apply, Useq,
        Matrix.of_apply]
      by_cases hsr : s < r
      · simp only [hsr, ite_true, dotProduct_comm (K_c r) (K_c s)]; ring
      · simp [hsr]
    change seqDeltaPseudoVal β K_c V' r j + (N * Useq) r j = β r * V' r j
    rw [hr, hNr]; ring
  have hU_eq : deltaChunkU S β K_c V_c = Useq := by
    calc deltaChunkU S β K_c V_c
      _ = deltaChunkT N * ((1 + N) * U) := by
          change U = deltaChunkT N * ((1 + N) * U)
          rw [← Matrix.mul_assoc, deltaChunkT_mul_one_add hN, Matrix.one_mul]
      _ = deltaChunkT N * ((1 + N) * Useq) := by rw [hlin, hUseq_lin]
      _ = Useq := by rw [← Matrix.mul_assoc, deltaChunkT_mul_one_add hN, Matrix.one_mul]
  have hU_row : ∀ r : Fin C, U r = seqDeltaPseudoVal β K_c V' r := fun r ↦ by
    change deltaChunkU S β K_c V_c r = _; rw [hU_eq]; rfl
  have hS' : deltaChunkNextState S β K_c V_c = seqDeltaStateFrom S β K_c V_c C := by
    rw [deltaChunkNextState, hU_eq, seqDeltaStateFrom_eq_add_sum S β K_c V_c le_rfl]
    congr 1; ext p j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Useq, Matrix.of_apply,
      V', deltaChunkVPrime]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [s.isLt]
  have hO : ∀ r : Fin C,
      deltaChunkOut S β Q_c K_c V_c r =
        (seqDeltaStateFrom S β K_c V_c (r.val + 1))ᵀ *ᵥ Q_c r := by
    intro r
    rw [deltaChunkOut, hU_eq, seqDeltaStateFrom_eq_add_sum S β K_c V_c (Nat.succ_le_of_lt r.isLt),
      Matrix.transpose_add, Matrix.add_mulVec, transpose_sum_mulVec]
    have hQS : (Q_c * S) r = Sᵀ *ᵥ Q_c r := by
      ext j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    have hAU : (trilWeak (gramBlock Q_c K_c) * Useq) r =
        ∑ s : Fin C,
          if s.val < r.val + 1 then
            (outerRankOne (K_c s) (seqDeltaPseudoVal β K_c (V_c - K_c * S) s))ᵀ *ᵥ Q_c r
          else 0 := by
      ext j; rw [Matrix.mul_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [trilWeak_apply, gramBlock_apply, Useq, Matrix.of_apply, V', deltaChunkVPrime]
      by_cases hsr : s ≤ r
      · have hlt : s.val < r.val + 1 := by rw [Fin.le_def] at hsr; omega
        simp only [hsr, hlt, ↓reduceIte, transpose_outerRankOne_mulVec, Pi.smul_apply, smul_eq_mul,
          dotProduct_comm (K_c s) (Q_c r)]
      · simp [hsr, show ¬ (s.val < r.val + 1) by rw [Fin.not_le, Fin.lt_def] at hsr; omega]
    change (Q_c * S) r + (trilWeak (gramBlock Q_c K_c) * Useq) r = _
    rw [hQS, hAU]
    refine congrArg (Sᵀ *ᵥ Q_c r + ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
    by_cases hs : s.val < r.val + 1 <;> simp [hs]
  exact ⟨hlin, hU_row, hS', hO⟩

/-! ### 3. Complete Per-Chunk Reverse-Mode Backward Pass -/

/-- Exact resolvent perturbation and second-order Taylor remainder for `T = deltaChunkT N`
inverting `1 + N`: for any perturbation `Δ` such that `1 + N + Δ` is invertible (including every
strictly lower-triangular `Δ`), `(1 + N + Δ)⁻¹ - T = -(T * Δ * (1 + N + Δ)⁻¹)` with linear part
`-(T * Δ * T)`. -/
theorem delta_inverse_perturbation {C : ℕ} {N Δ : Matrix (Fin C) (Fin C) ℝ}
    (hN : ∀ i j : Fin C, i ≤ j → N i j = 0) (hpert : IsUnit (1 + N + Δ)) :
    let T := deltaChunkT N
    (1 + N + Δ)⁻¹ - T = -(T * Δ * (1 + N + Δ)⁻¹) ∧
      (1 + N + Δ)⁻¹ - T - (-(T * Δ * T)) = T * Δ * T * Δ * (1 + N + Δ)⁻¹ := by
  intro T
  have hTR : T * (1 + N) = 1 := deltaChunkT_mul_one_add hN
  have hpertL : (1 + N + Δ) * (1 + N + Δ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpert)
  have h1 : (1 + N + Δ)⁻¹ - T = -(T * Δ * (1 + N + Δ)⁻¹) := by
    calc (1 + N + Δ)⁻¹ - T
      _ = (T * (1 + N)) * (1 + N + Δ)⁻¹ - (T * (1 + N + Δ)) * (1 + N + Δ)⁻¹ := by
          rw [hTR, Matrix.one_mul, Matrix.mul_assoc T (1 + N + Δ), hpertL, Matrix.mul_one]
      _ = (T * ((1 + N) - (1 + N + Δ))) * (1 + N + Δ)⁻¹ := by rw [← Matrix.sub_mul, Matrix.mul_sub]
      _ = -(T * Δ * (1 + N + Δ)⁻¹) := by
          rw [show (1 + N) - (1 + N + Δ) = -Δ by abel, Matrix.mul_neg, Matrix.neg_mul]
  refine ⟨h1, ?_⟩
  rw [h1, sub_neg_eq_add]
  have hdiff : T - (1 + N + Δ)⁻¹ = T * Δ * (1 + N + Δ)⁻¹ := by rw [← neg_sub, h1, neg_neg]
  calc -(T * Δ * (1 + N + Δ)⁻¹) + T * Δ * T
    _ = (T * Δ) * (T - (1 + N + Δ)⁻¹) := by rw [Matrix.mul_sub]; abel
    _ = T * Δ * T * Δ * (1 + N + Δ)⁻¹ := by rw [hdiff]; simp only [Matrix.mul_assoc]

/-- **Matrix-Inverse Frobenius VJP Adjoint Identity**: the Fréchet derivative `Δ ↦ -(T * Δ * T)` of
`N ↦ (1 + N)⁻¹` has exact Frobenius trace adjoint `dN = -(Tᵀ * dT * Tᵀ)` against any cotangent
`dT`. -/
theorem delta_inverse_vjp_trace_adj {C : ℕ} (T dT Δ : Matrix (Fin C) (Fin C) ℝ) :
    (dTᵀ * -(T * Δ * T)).trace = ((-(Tᵀ * dT * Tᵀ))ᵀ * Δ).trace := by
  have htr : (-(Tᵀ * dT * Tᵀ))ᵀ = -(T * dTᵀ * T) := by
    rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.mul_neg, Matrix.trace_neg, htr, Matrix.neg_mul, Matrix.trace_neg]; congr 1
  calc (dTᵀ * (T * Δ * T)).trace
    _ = ((dTᵀ * T * Δ) * T).trace := by simp only [Matrix.mul_assoc]
    _ = (T * (dTᵀ * T * Δ)).trace := Matrix.trace_mul_comm _ T
    _ = ((T * dTᵀ * T) * Δ).trace := by simp only [Matrix.mul_assoc]

/-- **Symmetric Rank-One Feature Frobenius VJP Adjoint Identity**: the perturbation of
`k ↦ outerRankOne k k` decomposes as `outerRankOne Δk k + outerRankOne k Δk + outerRankOne Δk Δk`,
and its linear part `Δk ↦ outerRankOne Δk k + outerRankOne k Δk` has exact Frobenius trace adjoint
`dk = (G + Gᵀ) *ᵥ k` against any cotangent `G`. -/
theorem outer_self_vjp_trace_adj {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (k Δk : Fin m → ℝ) :
    outerRankOne (k + Δk) (k + Δk) - outerRankOne k k =
        outerRankOne Δk k + outerRankOne k Δk + outerRankOne Δk Δk ∧
      (Gᵀ * (outerRankOne Δk k + outerRankOne k Δk)).trace = ((G + Gᵀ) *ᵥ k) ⬝ᵥ Δk := by
  refine ⟨by ext i j; simp [outerRankOne_apply]; ring, ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.add_apply, outerRankOne_apply, Matrix.mulVec, dotProduct]
  have hsplit : (∑ i : Fin m, ∑ j : Fin m, G j i * (Δk j * k i + k j * Δk i)) =
      (∑ i : Fin m, ∑ j : Fin m, G j i * k i * Δk j) +
      (∑ i : Fin m, ∑ j : Fin m, G j i * k j * Δk i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, Finset.sum_comm (f := fun i j ↦ G j i * k i * Δk j), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Row-wise sum $\mathrm{rowsum}(M)_i = \sum_j M_{i j}$ of an $m \times n$ real matrix. -/
def matrixRowSum {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Fin m → ℝ :=
  fun i ↦ ∑ j : Fin n, M i j

/-- Entrywise evaluation `(matrixRowSum M) i = ∑ j, M i j`. -/
@[simp] lemma matrixRowSum_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    matrixRowSum M i = ∑ j : Fin n, M i j := rfl

/-- Backward query-key Gram cotangent
$\mathrm{d}A^{qk} = \mathrm{tril}(\mathrm{d}O_c\,U^\top)$. -/
def deltaChunkBwdAqk {C n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : Fin C → ℝ)
    (K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c dO_c : Matrix (Fin C) (Fin d_v) ℝ) :
    Matrix (Fin C) (Fin C) ℝ := trilWeak (dO_c * (deltaChunkU S β K_c V_c)ᵀ)

/-- Backward pseudo-value cotangent
$\mathrm{d}U = \mathrm{tril}(A^{qk})^\top \mathrm{d}O_c + K_c\,\mathrm{d}S_+$. -/
def deltaChunkBwdU {C n_ψ d_v : ℕ} (Q_c K_c : Matrix (Fin C) (Fin n_ψ) ℝ)
    (dO_c : Matrix (Fin C) (Fin d_v) ℝ) (dS_plus : Matrix (Fin n_ψ) (Fin d_v) ℝ) :
    Matrix (Fin C) (Fin d_v) ℝ := (trilWeak (gramBlock Q_c K_c))ᵀ * dO_c + K_c * dS_plus

/-- Backward inverse-factor cotangent
$\mathrm{d}T = \mathrm{d}U\,(\mathrm{diag}(\beta)\,V')^\top$. -/
def deltaChunkBwdT {C n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : Fin C → ℝ)
    (Q_c K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c dO_c : Matrix (Fin C) (Fin d_v) ℝ)
    (dS_plus : Matrix (Fin n_ψ) (Fin d_v) ℝ) : Matrix (Fin C) (Fin C) ℝ :=
  deltaChunkBwdU Q_c K_c dO_c dS_plus * (Matrix.diagonal β * deltaChunkVPrime S K_c V_c)ᵀ

/-- Backward residual-value cotangent
$\mathrm{d}V' = \mathrm{diag}(\beta)\,T^\top \mathrm{d}U$. -/
def deltaChunkBwdVPrime {C n_ψ d_v : ℕ} (β : Fin C → ℝ)
    (Q_c K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (dO_c : Matrix (Fin C) (Fin d_v) ℝ)
    (dS_plus : Matrix (Fin n_ψ) (Fin d_v) ℝ) : Matrix (Fin C) (Fin d_v) ℝ :=
  Matrix.diagonal β * (deltaChunkT (deltaChunkN β K_c))ᵀ * deltaChunkBwdU Q_c K_c dO_c dS_plus

/-- Backward nilpotent-matrix cotangent
$\mathrm{d}N = -T^\top \mathrm{d}T\,T^\top$. -/
def deltaChunkBwdN {C n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : Fin C → ℝ)
    (Q_c K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c dO_c : Matrix (Fin C) (Fin d_v) ℝ)
    (dS_plus : Matrix (Fin n_ψ) (Fin d_v) ℝ) : Matrix (Fin C) (Fin C) ℝ :=
  let T := deltaChunkT (deltaChunkN β K_c); -(Tᵀ * deltaChunkBwdT S β Q_c K_c V_c dO_c dS_plus * Tᵀ)

/-- Backward key-key Gram cotangent
$\mathrm{d}A^{kk} = \mathrm{diag}(\beta)\,\mathrm{tril}(\mathrm{d}N, -1)$. -/
def deltaChunkBwdAkk {C n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : Fin C → ℝ)
    (Q_c K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c dO_c : Matrix (Fin C) (Fin d_v) ℝ)
    (dS_plus : Matrix (Fin n_ψ) (Fin d_v) ℝ) : Matrix (Fin C) (Fin C) ℝ :=
  Matrix.diagonal β * trilStrict (deltaChunkBwdN S β Q_c K_c V_c dO_c dS_plus)

/-- Backward chunk-value cotangent $\mathrm{d}V_c = \mathrm{d}V'$. -/
def deltaChunkBwdV {C n_ψ d_v : ℕ} (β : Fin C → ℝ)
    (Q_c K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (dO_c : Matrix (Fin C) (Fin d_v) ℝ)
    (dS_plus : Matrix (Fin n_ψ) (Fin d_v) ℝ) : Matrix (Fin C) (Fin d_v) ℝ :=
  deltaChunkBwdVPrime β Q_c K_c dO_c dS_plus

/-- Backward entering-state cotangent
$\mathrm{d}S = Q_c^\top \mathrm{d}O_c + \mathrm{d}S_+ - K_c^\top \mathrm{d}V'$
streamed back to chunk $c - 1$. -/
def deltaChunkBwdS {C n_ψ d_v : ℕ} (β : Fin C → ℝ)
    (Q_c K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (dO_c : Matrix (Fin C) (Fin d_v) ℝ)
    (dS_plus : Matrix (Fin n_ψ) (Fin d_v) ℝ) : Matrix (Fin n_ψ) (Fin d_v) ℝ :=
  Q_cᵀ * dO_c + dS_plus - K_cᵀ * deltaChunkBwdVPrime β Q_c K_c dO_c dS_plus

/-- Backward feature-key cotangent
$\mathrm{d}K_c = U\,\mathrm{d}S_+^\top - \mathrm{d}V'\,S^\top +
(\mathrm{d}A^{kk} + (\mathrm{d}A^{kk})^\top) K_c + (\mathrm{d}A^{qk})^\top Q_c$. -/
def deltaChunkBwdK {C n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : Fin C → ℝ)
    (Q_c K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c dO_c : Matrix (Fin C) (Fin d_v) ℝ)
    (dS_plus : Matrix (Fin n_ψ) (Fin d_v) ℝ) : Matrix (Fin C) (Fin n_ψ) ℝ :=
  let U := deltaChunkU S β K_c V_c
  let dV' := deltaChunkBwdVPrime β Q_c K_c dO_c dS_plus
  let dAkk := deltaChunkBwdAkk S β Q_c K_c V_c dO_c dS_plus
  let dAqk := deltaChunkBwdAqk S β K_c V_c dO_c
  U * dS_plusᵀ - dV' * Sᵀ + (dAkk + dAkkᵀ) * K_c + dAqkᵀ * Q_c

/-- Backward feature-query cotangent
$\mathrm{d}Q_c = \mathrm{d}O_c\,S^\top + \mathrm{d}A^{qk} K_c$. -/
def deltaChunkBwdQ {C n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : Fin C → ℝ)
    (K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c dO_c : Matrix (Fin C) (Fin d_v) ℝ) :
    Matrix (Fin C) (Fin n_ψ) ℝ :=
  dO_c * Sᵀ + deltaChunkBwdAqk S β K_c V_c dO_c * K_c

/-- Backward per-token step-strength cotangent
$\mathrm{d}\beta = \mathrm{rowsum}(V' \odot T^\top \mathrm{d}U) +
\mathrm{rowsum}(\mathrm{tril}(A^{kk}, -1) \odot \mathrm{d}N)$. -/
def deltaChunkBwdBeta {C n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : Fin C → ℝ)
    (Q_c K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c dO_c : Matrix (Fin C) (Fin d_v) ℝ)
    (dS_plus : Matrix (Fin n_ψ) (Fin d_v) ℝ) : Fin C → ℝ :=
  let V' := deltaChunkVPrime S K_c V_c
  let T := deltaChunkT (deltaChunkN β K_c)
  let dU := deltaChunkBwdU Q_c K_c dO_c dS_plus
  let dN := deltaChunkBwdN S β Q_c K_c V_c dO_c dS_plus
  matrixRowSum (V' ⊙ (Tᵀ * dU)) + matrixRowSum (trilStrict (gramBlock K_c K_c) ⊙ dN)

/-- Linearized forward differential of `deltaChunkN` in direction `(Δβ, ΔK_c)`. -/
def deltaChunkLinN {C n_ψ : ℕ} (β Δβ : Fin C → ℝ) (K_c ΔK_c : Matrix (Fin C) (Fin n_ψ) ℝ) :
    Matrix (Fin C) (Fin C) ℝ :=
  Matrix.diagonal Δβ * trilStrict (gramBlock K_c K_c) +
    Matrix.diagonal β * trilStrict (ΔK_c * K_cᵀ + K_c * ΔK_cᵀ)

/-- Linearized forward differential `-(T * ΔN * T)` of `deltaChunkT (deltaChunkN β K_c)`. -/
def deltaChunkLinT {C n_ψ : ℕ} (β Δβ : Fin C → ℝ) (K_c ΔK_c : Matrix (Fin C) (Fin n_ψ) ℝ) :
    Matrix (Fin C) (Fin C) ℝ :=
  let T := deltaChunkT (deltaChunkN β K_c); -(T * deltaChunkLinN β Δβ K_c ΔK_c * T)

/-- Linearized forward differential `ΔV_c - ΔK_c * S - K_c * ΔS` of `deltaChunkVPrime`. -/
def deltaChunkLinVPrime {C n_ψ d_v : ℕ} (S ΔS : Matrix (Fin n_ψ) (Fin d_v) ℝ)
    (K_c ΔK_c : Matrix (Fin C) (Fin n_ψ) ℝ) (ΔV_c : Matrix (Fin C) (Fin d_v) ℝ) :
    Matrix (Fin C) (Fin d_v) ℝ := ΔV_c - ΔK_c * S - K_c * ΔS

/-- Linearized forward differential of `deltaChunkU` in direction `(ΔS, Δβ, ΔK_c, ΔV_c)`. -/
def deltaChunkLinU {C n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : Fin C → ℝ)
    (K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c : Matrix (Fin C) (Fin d_v) ℝ)
    (ΔS : Matrix (Fin n_ψ) (Fin d_v) ℝ) (Δβ : Fin C → ℝ)
    (ΔK_c : Matrix (Fin C) (Fin n_ψ) ℝ) (ΔV_c : Matrix (Fin C) (Fin d_v) ℝ) :
    Matrix (Fin C) (Fin d_v) ℝ :=
  let T := deltaChunkT (deltaChunkN β K_c)
  let V' := deltaChunkVPrime S K_c V_c
  deltaChunkLinT β Δβ K_c ΔK_c * Matrix.diagonal β * V' + T * Matrix.diagonal Δβ * V' +
    T * Matrix.diagonal β * deltaChunkLinVPrime S ΔS K_c ΔK_c ΔV_c

/-- Linearized forward differential of `deltaChunkOut` in direction
`(ΔS, Δβ, ΔQ_c, ΔK_c, ΔV_c)`. -/
def deltaChunkLinOut {C n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : Fin C → ℝ)
    (Q_c K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c : Matrix (Fin C) (Fin d_v) ℝ)
    (ΔS : Matrix (Fin n_ψ) (Fin d_v) ℝ) (Δβ : Fin C → ℝ)
    (ΔQ_c ΔK_c : Matrix (Fin C) (Fin n_ψ) ℝ) (ΔV_c : Matrix (Fin C) (Fin d_v) ℝ) :
    Matrix (Fin C) (Fin d_v) ℝ :=
  ΔQ_c * S + Q_c * ΔS + trilWeak (ΔQ_c * K_cᵀ + Q_c * ΔK_cᵀ) * deltaChunkU S β K_c V_c +
    trilWeak (gramBlock Q_c K_c) * deltaChunkLinU S β K_c V_c ΔS Δβ ΔK_c ΔV_c

/-- Linearized forward differential of `deltaChunkNextState` in direction
`(ΔS, Δβ, ΔK_c, ΔV_c)`. -/
def deltaChunkLinNextState {C n_ψ d_v : ℕ} (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : Fin C → ℝ)
    (K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c : Matrix (Fin C) (Fin d_v) ℝ)
    (ΔS : Matrix (Fin n_ψ) (Fin d_v) ℝ) (Δβ : Fin C → ℝ)
    (ΔK_c : Matrix (Fin C) (Fin n_ψ) ℝ) (ΔV_c : Matrix (Fin C) (Fin d_v) ℝ) :
    Matrix (Fin n_ψ) (Fin d_v) ℝ :=
  ΔS + ΔK_cᵀ * deltaChunkU S β K_c V_c + K_cᵀ * deltaChunkLinU S β K_c V_c ΔS Δβ ΔK_c ΔV_c

private lemma trace_transpose_mul_add {m n : ℕ} (G X Y : Matrix (Fin m) (Fin n) ℝ) :
    (Gᵀ * (X + Y)).trace = (Gᵀ * X).trace + (Gᵀ * Y).trace := by
  rw [Matrix.mul_add, Matrix.trace_add]

private lemma trace_transpose_mul_sub {m n : ℕ} (G X Y : Matrix (Fin m) (Fin n) ℝ) :
    (Gᵀ * (X - Y)).trace = (Gᵀ * X).trace - (Gᵀ * Y).trace := by
  rw [Matrix.mul_sub, Matrix.trace_sub]

private lemma trace_add_transpose_mul {m n : ℕ} (G H X : Matrix (Fin m) (Fin n) ℝ) :
    ((G + H)ᵀ * X).trace = (Gᵀ * X).trace + (Hᵀ * X).trace := by
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]

private lemma trace_sub_transpose_mul {m n : ℕ} (G H X : Matrix (Fin m) (Fin n) ℝ) :
    ((G - H)ᵀ * X).trace = (Gᵀ * X).trace - (Hᵀ * X).trace := by
  rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]

private lemma trace_transpose_mul_left_adj {m n p : ℕ} (G : Matrix (Fin m) (Fin p) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    (Gᵀ * (A * X)).trace = ((Aᵀ * G)ᵀ * X).trace := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private lemma trace_transpose_mul_right_adj {m n p : ℕ} (G : Matrix (Fin m) (Fin p) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    (Gᵀ * (X * B)).trace = ((G * Bᵀ)ᵀ * X).trace := by
  calc (Gᵀ * (X * B)).trace
    _ = (B * (Gᵀ * X)).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ B]
    _ = ((G * Bᵀ)ᵀ * X).trace := by
        rw [← Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma trace_transpose_mul_transpose {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) : (Hᵀ * Xᵀ).trace = ((Hᵀ)ᵀ * X).trace := by
  calc (Hᵀ * Xᵀ).trace
    _ = (X * H)ᵀ.trace := by rw [Matrix.transpose_mul]
    _ = ((Hᵀ)ᵀ * X).trace := by
        rw [Matrix.trace_transpose, Matrix.trace_mul_comm X H, Matrix.transpose_transpose]

private lemma trace_transpose_mul_trilWeak {C : ℕ} (G X : Matrix (Fin C) (Fin C) ℝ) :
    (Gᵀ * trilWeak X).trace = ((trilWeak G)ᵀ * X).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    trilWeak_apply]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring

private lemma trace_transpose_mul_trilStrict {C : ℕ} (G X : Matrix (Fin C) (Fin C) ℝ) :
    (Gᵀ * trilStrict X).trace = ((trilStrict G)ᵀ * X).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    trilStrict_apply]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring

private lemma trilStrict_diagonal_mul {C : ℕ} (β : Fin C → ℝ) (G : Matrix (Fin C) (Fin C) ℝ) :
    trilStrict (Matrix.diagonal β * G) = Matrix.diagonal β * trilStrict G := by
  ext i j; simp only [trilStrict_apply, Matrix.diagonal_mul]; split_ifs <;> ring

private lemma trace_transpose_mul_diagonal_mul {C k : ℕ} (G M : Matrix (Fin C) (Fin k) ℝ)
    (Δβ : Fin C → ℝ) :
    (Gᵀ * (Matrix.diagonal Δβ * M)).trace = matrixRowSum (M ⊙ G) ⬝ᵥ Δβ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, matrixRowSum_apply, Matrix.hadamard_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.diagonal_apply]; ring

/-- **Exact Per-Chunk Delta-Rule Frobenius VJP Adjoint Identity**:
without any auxiliary hypotheses on dimensions, step sizes, or norms, the Frobenius pairing of
incoming cotangents `(dO_c, dS_plus)` against the linearized forward differentials
`(deltaChunkLinOut, deltaChunkLinNextState)` equals the Frobenius/Euclidean pairing of the 11-step
reverse-mode backward outputs `(dS, dβ, dQ_c, dK_c, dV_c)` against `(ΔS, Δβ, ΔQ_c, ΔK_c, ΔV_c)`. -/
theorem delta_chunk_backward_vjp_trace_adj {C n_ψ d_v : ℕ}
    (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : Fin C → ℝ)
    (Q_c K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c dO_c : Matrix (Fin C) (Fin d_v) ℝ)
    (dS_plus ΔS : Matrix (Fin n_ψ) (Fin d_v) ℝ) (Δβ : Fin C → ℝ)
    (ΔQ_c ΔK_c : Matrix (Fin C) (Fin n_ψ) ℝ) (ΔV_c : Matrix (Fin C) (Fin d_v) ℝ) :
    let ΔO_c := deltaChunkLinOut S β Q_c K_c V_c ΔS Δβ ΔQ_c ΔK_c ΔV_c
    let ΔS' := deltaChunkLinNextState S β K_c V_c ΔS Δβ ΔK_c ΔV_c
    let dS := deltaChunkBwdS β Q_c K_c dO_c dS_plus
    let dβ := deltaChunkBwdBeta S β Q_c K_c V_c dO_c dS_plus
    let dQ_c := deltaChunkBwdQ S β K_c V_c dO_c
    let dK_c := deltaChunkBwdK S β Q_c K_c V_c dO_c dS_plus
    let dV_c := deltaChunkBwdV β Q_c K_c dO_c dS_plus
    (dO_cᵀ * ΔO_c).trace + (dS_plusᵀ * ΔS').trace =
      (dSᵀ * ΔS).trace + (dβ ⬝ᵥ Δβ) + (dQ_cᵀ * ΔQ_c).trace +
        (dK_cᵀ * ΔK_c).trace + (dV_cᵀ * ΔV_c).trace := by
  intro ΔO_c ΔS' dS dβ dQ_c dK_c dV_c
  let T := deltaChunkT (deltaChunkN β K_c)
  let V' := deltaChunkVPrime S K_c V_c
  let U := deltaChunkU S β K_c V_c
  let dAqk := deltaChunkBwdAqk S β K_c V_c dO_c
  let dU := deltaChunkBwdU Q_c K_c dO_c dS_plus
  let dT := deltaChunkBwdT S β Q_c K_c V_c dO_c dS_plus
  let dV' := deltaChunkBwdVPrime β Q_c K_c dO_c dS_plus
  let dN := deltaChunkBwdN S β Q_c K_c V_c dO_c dS_plus
  let dAkk := deltaChunkBwdAkk S β Q_c K_c V_c dO_c dS_plus
  let ΔN := deltaChunkLinN β Δβ K_c ΔK_c
  let ΔT := deltaChunkLinT β Δβ K_c ΔK_c
  let ΔV' := deltaChunkLinVPrime S ΔS K_c ΔK_c ΔV_c
  let ΔU := deltaChunkLinU S β K_c V_c ΔS Δβ ΔK_c ΔV_c
  have hAqk : (dO_cᵀ * (trilWeak (ΔQ_c * K_cᵀ + Q_c * ΔK_cᵀ) * U)).trace =
      ((dAqk * K_c)ᵀ * ΔQ_c).trace + ((dAqkᵀ * Q_c)ᵀ * ΔK_c).trace := by
    rw [trace_transpose_mul_right_adj, trace_transpose_mul_trilWeak]
    change (dAqkᵀ * (ΔQ_c * K_cᵀ + Q_c * ΔK_cᵀ)).trace = _
    rw [trace_transpose_mul_add, trace_transpose_mul_right_adj, Matrix.transpose_transpose,
      trace_transpose_mul_left_adj, trace_transpose_mul_transpose,
      show (Q_cᵀ * dAqk)ᵀ = dAqkᵀ * Q_c by rw [Matrix.transpose_mul, Matrix.transpose_transpose]]
  have hKu : (dS_plusᵀ * (ΔK_cᵀ * U)).trace = ((U * dS_plusᵀ)ᵀ * ΔK_c).trace := by
    rw [trace_transpose_mul_right_adj, trace_transpose_mul_transpose,
      show (dS_plus * Uᵀ)ᵀ = U * dS_plusᵀ by rw [Matrix.transpose_mul, Matrix.transpose_transpose]]
  have hOutS' : (dO_cᵀ * ΔO_c).trace + (dS_plusᵀ * ΔS').trace =
      ((dO_c * Sᵀ)ᵀ * ΔQ_c).trace + ((Q_cᵀ * dO_c)ᵀ * ΔS).trace +
        (dO_cᵀ * (trilWeak (ΔQ_c * K_cᵀ + Q_c * ΔK_cᵀ) * U)).trace +
        (dS_plusᵀ * ΔS).trace + (dS_plusᵀ * (ΔK_cᵀ * U)).trace + (dUᵀ * ΔU).trace := by
    dsimp only [ΔO_c, ΔS', deltaChunkLinOut, deltaChunkLinNextState, dU, deltaChunkBwdU]
    rw [trace_transpose_mul_add, trace_transpose_mul_add, trace_transpose_mul_add,
      trace_transpose_mul_add, trace_transpose_mul_add, trace_transpose_mul_right_adj,
      trace_transpose_mul_left_adj (G := dO_c) (A := Q_c),
      trace_transpose_mul_left_adj (G := dO_c) (A := trilWeak (gramBlock Q_c K_c)),
      trace_transpose_mul_left_adj (G := dS_plus) (A := K_cᵀ),
      Matrix.transpose_transpose, trace_add_transpose_mul]
    ring
  have hdN : (dTᵀ * ΔT).trace = (dNᵀ * ΔN).trace := delta_inverse_vjp_trace_adj T dT ΔN
  have hdN_exp : (dNᵀ * ΔN).trace =
      (matrixRowSum (trilStrict (gramBlock K_c K_c) ⊙ dN) ⬝ᵥ Δβ) +
        (((dAkk + dAkkᵀ) * K_c)ᵀ * ΔK_c).trace := by
    dsimp only [ΔN, deltaChunkLinN]
    rw [trace_transpose_mul_add, trace_transpose_mul_diagonal_mul,
      trace_transpose_mul_left_adj, Matrix.diagonal_transpose, trace_transpose_mul_trilStrict,
      trilStrict_diagonal_mul]
    change (matrixRowSum (trilStrict (gramBlock K_c K_c) ⊙ dN) ⬝ᵥ Δβ) +
      (dAkkᵀ * (ΔK_c * K_cᵀ + K_c * ΔK_cᵀ)).trace = _
    rw [trace_transpose_mul_add, trace_transpose_mul_right_adj, Matrix.transpose_transpose,
      trace_transpose_mul_left_adj, trace_transpose_mul_transpose,
      show (K_cᵀ * dAkk)ᵀ = dAkkᵀ * K_c by rw [Matrix.transpose_mul, Matrix.transpose_transpose],
      ← trace_add_transpose_mul, ← Matrix.add_mul]
  have hdV'_exp : (dV'ᵀ * ΔV').trace =
      (dV_cᵀ * ΔV_c).trace - ((dV' * Sᵀ)ᵀ * ΔK_c).trace - ((K_cᵀ * dV')ᵀ * ΔS).trace := by
    dsimp only [ΔV', deltaChunkLinVPrime, dV_c, deltaChunkBwdV]
    rw [trace_transpose_mul_sub, trace_transpose_mul_sub, trace_transpose_mul_right_adj,
      trace_transpose_mul_left_adj]
  have hdU : (dUᵀ * ΔU).trace =
      (dTᵀ * ΔT).trace + (matrixRowSum (V' ⊙ (Tᵀ * dU)) ⬝ᵥ Δβ) + (dV'ᵀ * ΔV').trace := by
    dsimp only [ΔU, deltaChunkLinU]
    rw [trace_transpose_mul_add, trace_transpose_mul_add]
    have h1 : (dUᵀ * (ΔT * Matrix.diagonal β * V')).trace = (dTᵀ * ΔT).trace := by
      rw [Matrix.mul_assoc ΔT, trace_transpose_mul_right_adj]; rfl
    have h2 : (dUᵀ * (T * Matrix.diagonal Δβ * V')).trace =
        matrixRowSum (V' ⊙ (Tᵀ * dU)) ⬝ᵥ Δβ := by
      rw [Matrix.mul_assoc T, trace_transpose_mul_left_adj, trace_transpose_mul_diagonal_mul]
    have h3 : (dUᵀ * (T * Matrix.diagonal β * ΔV')).trace = (dV'ᵀ * ΔV').trace := by
      rw [Matrix.mul_assoc T, trace_transpose_mul_left_adj, trace_transpose_mul_left_adj,
        Matrix.diagonal_transpose]
      dsimp only [dV', deltaChunkBwdVPrime, T]
      rw [Matrix.mul_assoc (Matrix.diagonal β) Tᵀ dU]
    rw [h1, h2, h3]
  have hdS_eq : (dSᵀ * ΔS).trace =
      ((Q_cᵀ * dO_c)ᵀ * ΔS).trace + (dS_plusᵀ * ΔS).trace - ((K_cᵀ * dV')ᵀ * ΔS).trace := by
    dsimp only [dS, deltaChunkBwdS, dV']; rw [trace_sub_transpose_mul, trace_add_transpose_mul]
  have hdβ_eq : dβ ⬝ᵥ Δβ =
      (matrixRowSum (V' ⊙ (Tᵀ * dU)) ⬝ᵥ Δβ) +
        (matrixRowSum (trilStrict (gramBlock K_c K_c) ⊙ dN) ⬝ᵥ Δβ) := by
    dsimp only [dβ, deltaChunkBwdBeta, V', T, dU, dN]; exact add_dotProduct _ _ Δβ
  have hdQ_eq : (dQ_cᵀ * ΔQ_c).trace =
      ((dO_c * Sᵀ)ᵀ * ΔQ_c).trace + ((dAqk * K_c)ᵀ * ΔQ_c).trace := by
    dsimp only [dQ_c, deltaChunkBwdQ, dAqk]; rw [trace_add_transpose_mul]
  have hdK_eq : (dK_cᵀ * ΔK_c).trace =
      ((U * dS_plusᵀ)ᵀ * ΔK_c).trace - ((dV' * Sᵀ)ᵀ * ΔK_c).trace +
        (((dAkk + dAkkᵀ) * K_c)ᵀ * ΔK_c).trace + ((dAqkᵀ * Q_c)ᵀ * ΔK_c).trace := by
    dsimp only [dK_c, deltaChunkBwdK, U, dV', dAkk, dAqk]
    rw [trace_add_transpose_mul, trace_add_transpose_mul, trace_sub_transpose_mul]
  rw [hOutS', hAqk, hKu, hdU, hdN, hdN_exp, hdV'_exp, hdS_eq, hdβ_eq, hdQ_eq, hdK_eq]
  ring

/-! ### 4. Genuine Nonlinear Directional Derivatives of the Chunked Delta Pass -/

private lemma hasDerivAt_matrix_iff {m n : ℕ} {f : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {f' : Matrix (Fin m) (Fin n) ℝ} {x : ℝ} :
    HasDerivAt f f' x ↔ ∀ i j, HasDerivAt (fun t ↦ f t i j) (f' i j) x :=
  (hasDerivAt_pi (φ := fun t i j ↦ f t i j)).trans <| forall_congr' fun _ ↦ hasDerivAt_pi

private lemma hasDerivAt_const_matrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (x : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ X) 0 x :=
  hasDerivAt_matrix_iff.mpr fun i j ↦ hasDerivAt_const x (X i j)

private lemma hasDerivAt_line_matrix {m n : ℕ} (X ΔX : Matrix (Fin m) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ X + t • ΔX) ΔX 0 := by
  rw [hasDerivAt_matrix_iff]; intro i j
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ΔX i j)).const_add (X i j)

private lemma hasDerivAt_matrix_add {m n : ℕ} {A B : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {A' B' : Matrix (Fin m) (Fin n) ℝ} {x : ℝ}
    (hA : HasDerivAt A A' x) (hB : HasDerivAt B B' x) :
    HasDerivAt (fun t ↦ A t + B t) (A' + B') x := by
  rw [hasDerivAt_matrix_iff] at hA hB ⊢; exact fun i j ↦ (hA i j).fun_add (hB i j)

private lemma hasDerivAt_matrix_sub {m n : ℕ} {A B : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {A' B' : Matrix (Fin m) (Fin n) ℝ} {x : ℝ}
    (hA : HasDerivAt A A' x) (hB : HasDerivAt B B' x) :
    HasDerivAt (fun t ↦ A t - B t) (A' - B') x := by
  rw [hasDerivAt_matrix_iff] at hA hB ⊢; exact fun i j ↦ (hA i j).fun_sub (hB i j)

private lemma hasDerivAt_matrix_transpose {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {A' : Matrix (Fin m) (Fin n) ℝ} {x : ℝ} (hA : HasDerivAt A A' x) :
    HasDerivAt (fun t ↦ (A t)ᵀ) A'ᵀ x := by
  rw [hasDerivAt_matrix_iff] at hA ⊢; exact fun i j ↦ hA j i

private lemma hasDerivAt_matrix_mul {m n p : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin p) ℝ} {A' : Matrix (Fin m) (Fin n) ℝ}
    {B' : Matrix (Fin n) (Fin p) ℝ} {x : ℝ}
    (hA : HasDerivAt A A' x) (hB : HasDerivAt B B' x) :
    HasDerivAt (fun t ↦ A t * B t) (A' * B x + A x * B') x := by
  rw [hasDerivAt_matrix_iff] at hA hB ⊢; intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ ↦ (hA i k).mul (hB k j)

private lemma hasDerivAt_trilWeak {C : ℕ} {A : ℝ → Matrix (Fin C) (Fin C) ℝ}
    {A' : Matrix (Fin C) (Fin C) ℝ} {x : ℝ} (hA : HasDerivAt A A' x) :
    HasDerivAt (fun t ↦ trilWeak (A t)) (trilWeak A') x := by
  rw [hasDerivAt_matrix_iff] at hA ⊢; intro i j; simp only [trilWeak_apply]
  split_ifs <;> [exact hA i j; exact hasDerivAt_const x 0]

private lemma hasDerivAt_trilStrict {C : ℕ} {A : ℝ → Matrix (Fin C) (Fin C) ℝ}
    {A' : Matrix (Fin C) (Fin C) ℝ} {x : ℝ} (hA : HasDerivAt A A' x) :
    HasDerivAt (fun t ↦ trilStrict (A t)) (trilStrict A') x := by
  rw [hasDerivAt_matrix_iff] at hA ⊢; intro i j; simp only [trilStrict_apply]
  split_ifs <;> [exact hA i j; exact hasDerivAt_const x 0]

private lemma hasDerivAt_diagonal_line {C : ℕ} (β Δβ : Fin C → ℝ) :
    HasDerivAt (fun t : ℝ ↦ Matrix.diagonal (β + t • Δβ)) (Matrix.diagonal Δβ) 0 := by
  rw [hasDerivAt_matrix_iff]; intro i j
  by_cases hij : i = j
  · subst hij; simpa [Matrix.diagonal] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (Δβ i)).const_add (β i)
  · simp [Matrix.diagonal, hij, hasDerivAt_const]

private lemma hasDerivAt_trace {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {A' : Matrix (Fin m) (Fin m) ℝ} {x : ℝ} (hA : HasDerivAt A A' x) :
    HasDerivAt (fun t ↦ (A t).trace) A'.trace x :=
  HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_matrix_iff.mp hA) i i

private lemma hasDerivAt_deltaChunkT {C : ℕ} {N : ℝ → Matrix (Fin C) (Fin C) ℝ}
    {ΔN : Matrix (Fin C) (Fin C) ℝ}
    (hstrict : ∀ t : ℝ, ∀ i j : Fin C, i ≤ j → N t i j = 0) (hN : HasDerivAt N ΔN 0) :
    HasDerivAt (fun t ↦ deltaChunkT (N t))
      (-(deltaChunkT (N 0) * ΔN * deltaChunkT (N 0))) 0 := by
  let T := deltaChunkT (N 0)
  rw [hasDerivAt_matrix_iff] at hN ⊢
  have hcont_N : ContinuousAt N 0 :=
    continuousAt_pi.mpr fun p ↦ continuousAt_pi.mpr fun q ↦ (hN p q).continuousAt
  have hcont_Tmap : Continuous (deltaChunkT : Matrix (Fin C) (Fin C) ℝ → _) :=
    continuous_finsetSum _ fun r _ ↦ continuous_neg.pow r
  have hcont_T : ContinuousAt (fun t ↦ deltaChunkT (N t)) 0 :=
    hcont_Tmap.continuousAt.comp hcont_N
  have hdiff_eq : ∀ t : ℝ,
      deltaChunkT (N (0 + t)) - T = -(T * (N (0 + t) - N 0) * deltaChunkT (N (0 + t))) := fun t ↦ by
    have hunit := isUnit_one_add_and_inv_eq_deltaChunkT (hstrict (0 + t))
    have hsum : 1 + N 0 + (N (0 + t) - N 0) = 1 + N (0 + t) := by abel
    have hdiff := (delta_inverse_perturbation (hstrict 0) (hsum ▸ hunit.1)).1
    rwa [hsum, hunit.2] at hdiff
  intro i j
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hfun : (fun t : ℝ ↦ t⁻¹ • (deltaChunkT (N (0 + t)) i j - T i j)) =
      fun t : ℝ ↦ -(∑ p : Fin C, ∑ q : Fin C,
        T i p * (t⁻¹ • (N (0 + t) p q - N 0 p q)) * deltaChunkT (N t) q j) := by
    ext t
    have ht := congrFun (congrFun (hdiff_eq t) i) j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, smul_eq_mul, zero_add]
      at ht ⊢
    rw [ht, mul_neg, Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hgoal : (-(T * ΔN * T)) i j =
      -(∑ p : Fin C, ∑ q : Fin C, T i p * ΔN p q * T q j) := by
    simp only [Matrix.neg_apply, Matrix.mul_apply]; congr 1
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  rw [hfun, hgoal]
  refine Filter.Tendsto.neg (tendsto_finsetSum _ fun p _ ↦ tendsto_finsetSum _ fun q _ ↦ ?_)
  have h1 := tendsto_const_nhds (x := T i p) |>.mul (hN p q).tendsto_slope_zero
  have h2 : Filter.Tendsto (fun t ↦ deltaChunkT (N t) q j) (𝓝[≠] 0) (𝓝 (T q j)) :=
    (continuousAt_pi.mp (continuousAt_pi.mp hcont_T q) j).tendsto.mono_left nhdsWithin_le_nhds
  exact h1.mul h2

private lemma hasDerivAt_deltaChunkU {C n_ψ d_v : ℕ}
    (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : Fin C → ℝ)
    (K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c : Matrix (Fin C) (Fin d_v) ℝ)
    (ΔS : Matrix (Fin n_ψ) (Fin d_v) ℝ) (Δβ : Fin C → ℝ)
    (ΔK_c : Matrix (Fin C) (Fin n_ψ) ℝ) (ΔV_c : Matrix (Fin C) (Fin d_v) ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ deltaChunkU (S + t • ΔS) (β + t • Δβ) (K_c + t • ΔK_c) (V_c + t • ΔV_c))
      (deltaChunkLinU S β K_c V_c ΔS Δβ ΔK_c ΔV_c) 0 := by
  have hS := hasDerivAt_line_matrix S ΔS
  have hK := hasDerivAt_line_matrix K_c ΔK_c
  have hV := hasDerivAt_line_matrix V_c ΔV_c
  have hdiag := hasDerivAt_diagonal_line β Δβ
  have hKK : HasDerivAt (fun t : ℝ ↦ gramBlock (K_c + t • ΔK_c) (K_c + t • ΔK_c))
      (ΔK_c * K_cᵀ + K_c * ΔK_cᵀ) 0 := by
    simpa [gramBlock] using hasDerivAt_matrix_mul hK (hasDerivAt_matrix_transpose hK)
  have hN : HasDerivAt (fun t : ℝ ↦ deltaChunkN (β + t • Δβ) (K_c + t • ΔK_c))
      (deltaChunkLinN β Δβ K_c ΔK_c) 0 := by
    simpa [deltaChunkN, deltaChunkLinN] using
      hasDerivAt_matrix_mul hdiag (hasDerivAt_trilStrict hKK)
  have hT : HasDerivAt
      (fun t : ℝ ↦ deltaChunkT (deltaChunkN (β + t • Δβ) (K_c + t • ΔK_c)))
      (deltaChunkLinT β Δβ K_c ΔK_c) 0 := by
    simpa [deltaChunkLinT] using
      hasDerivAt_deltaChunkT (fun _ _ _ h ↦ deltaChunkN_eq_zero_of_le _ _ h) hN
  have hV' : HasDerivAt
      (fun t : ℝ ↦ deltaChunkVPrime (S + t • ΔS) (K_c + t • ΔK_c) (V_c + t • ΔV_c))
      (deltaChunkLinVPrime S ΔS K_c ΔK_c ΔV_c) 0 := by
    have hKS : HasDerivAt (fun t : ℝ ↦ (K_c + t • ΔK_c) * (S + t • ΔS))
        (ΔK_c * S + K_c * ΔS) 0 := by simpa using hasDerivAt_matrix_mul hK hS
    simpa [deltaChunkVPrime, deltaChunkLinVPrime, sub_sub] using hasDerivAt_matrix_sub hV hKS
  simpa [deltaChunkU, deltaChunkLinU, Matrix.add_mul] using
    hasDerivAt_matrix_mul (hasDerivAt_matrix_mul hT hdiag) hV'

/-- Directional derivative at `t = 0` of the nonlinear chunked forward output `deltaChunkOut`
equals `deltaChunkLinOut`. -/
theorem hasDerivAt_deltaChunkOut {C n_ψ d_v : ℕ}
    (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : Fin C → ℝ)
    (Q_c K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c : Matrix (Fin C) (Fin d_v) ℝ)
    (ΔS : Matrix (Fin n_ψ) (Fin d_v) ℝ) (Δβ : Fin C → ℝ)
    (ΔQ_c ΔK_c : Matrix (Fin C) (Fin n_ψ) ℝ) (ΔV_c : Matrix (Fin C) (Fin d_v) ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        deltaChunkOut (S + t • ΔS) (β + t • Δβ) (Q_c + t • ΔQ_c)
          (K_c + t • ΔK_c) (V_c + t • ΔV_c))
      (deltaChunkLinOut S β Q_c K_c V_c ΔS Δβ ΔQ_c ΔK_c ΔV_c) 0 := by
  have hS := hasDerivAt_line_matrix S ΔS
  have hQ := hasDerivAt_line_matrix Q_c ΔQ_c
  have hK := hasDerivAt_line_matrix K_c ΔK_c
  have hU := hasDerivAt_deltaChunkU S β K_c V_c ΔS Δβ ΔK_c ΔV_c
  have hQS : HasDerivAt (fun t : ℝ ↦ (Q_c + t • ΔQ_c) * (S + t • ΔS))
      (ΔQ_c * S + Q_c * ΔS) 0 := by simpa using hasDerivAt_matrix_mul hQ hS
  have hQK : HasDerivAt (fun t : ℝ ↦ gramBlock (Q_c + t • ΔQ_c) (K_c + t • ΔK_c))
      (ΔQ_c * K_cᵀ + Q_c * ΔK_cᵀ) 0 := by
    simpa [gramBlock] using hasDerivAt_matrix_mul hQ (hasDerivAt_matrix_transpose hK)
  simpa [deltaChunkOut, deltaChunkLinOut, add_assoc] using
    hasDerivAt_matrix_add hQS (hasDerivAt_matrix_mul (hasDerivAt_trilWeak hQK) hU)

/-- Directional derivative at `t = 0` of the nonlinear chunked outgoing state `deltaChunkNextState`
equals `deltaChunkLinNextState`. -/
theorem hasDerivAt_deltaChunkNextState {C n_ψ d_v : ℕ}
    (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : Fin C → ℝ)
    (K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c : Matrix (Fin C) (Fin d_v) ℝ)
    (ΔS : Matrix (Fin n_ψ) (Fin d_v) ℝ) (Δβ : Fin C → ℝ)
    (ΔK_c : Matrix (Fin C) (Fin n_ψ) ℝ) (ΔV_c : Matrix (Fin C) (Fin d_v) ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        deltaChunkNextState (S + t • ΔS) (β + t • Δβ) (K_c + t • ΔK_c) (V_c + t • ΔV_c))
      (deltaChunkLinNextState S β K_c V_c ΔS Δβ ΔK_c ΔV_c) 0 := by
  have hS := hasDerivAt_line_matrix S ΔS
  have hK := hasDerivAt_line_matrix K_c ΔK_c
  have hU := hasDerivAt_deltaChunkU S β K_c V_c ΔS Δβ ΔK_c ΔV_c
  simpa [deltaChunkNextState, deltaChunkLinNextState, add_assoc] using
    hasDerivAt_matrix_add hS (hasDerivAt_matrix_mul (hasDerivAt_matrix_transpose hK) hU)

private lemma hasDerivAt_trace_const_mul {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} {A' : Matrix (Fin m) (Fin n) ℝ} (hA : HasDerivAt A A' 0) :
    HasDerivAt (fun t : ℝ ↦ (Gᵀ * A t).trace) (Gᵀ * A').trace 0 := by
  have hmul := hasDerivAt_matrix_mul (hasDerivAt_const_matrix Gᵀ 0) hA
  rw [Matrix.zero_mul, zero_add] at hmul; exact hasDerivAt_trace hmul

/-- **Nonlinear Directional Derivative of the Per-Chunk Reverse-Mode Backward Pass**:
differentiating the exact nonlinear chunk loss pairing
`t ↦ ⟨dO_c, O_c(t)⟩_F + ⟨dS_plus, S'(t)⟩_F` along any perturbation `(ΔS, Δβ, ΔQ_c, ΔK_c, ΔV_c)` at
`t = 0` yields the exact cotangent inner product computed by the 11-equation backward pass. -/
theorem hasDerivAt_delta_chunk_cotangent_pairing {C n_ψ d_v : ℕ}
    (S : Matrix (Fin n_ψ) (Fin d_v) ℝ) (β : Fin C → ℝ)
    (Q_c K_c : Matrix (Fin C) (Fin n_ψ) ℝ) (V_c dO_c : Matrix (Fin C) (Fin d_v) ℝ)
    (dS_plus ΔS : Matrix (Fin n_ψ) (Fin d_v) ℝ) (Δβ : Fin C → ℝ)
    (ΔQ_c ΔK_c : Matrix (Fin C) (Fin n_ψ) ℝ) (ΔV_c : Matrix (Fin C) (Fin d_v) ℝ) :
    let dS := deltaChunkBwdS β Q_c K_c dO_c dS_plus
    let dβ := deltaChunkBwdBeta S β Q_c K_c V_c dO_c dS_plus
    let dQ_c := deltaChunkBwdQ S β K_c V_c dO_c
    let dK_c := deltaChunkBwdK S β Q_c K_c V_c dO_c dS_plus
    let dV_c := deltaChunkBwdV β Q_c K_c dO_c dS_plus
    HasDerivAt
      (fun t : ℝ ↦
        (dO_cᵀ * deltaChunkOut (S + t • ΔS) (β + t • Δβ) (Q_c + t • ΔQ_c)
          (K_c + t • ΔK_c) (V_c + t • ΔV_c)).trace +
        (dS_plusᵀ * deltaChunkNextState (S + t • ΔS) (β + t • Δβ)
          (K_c + t • ΔK_c) (V_c + t • ΔV_c)).trace)
      ((dSᵀ * ΔS).trace + (dβ ⬝ᵥ Δβ) + (dQ_cᵀ * ΔQ_c).trace +
        (dK_cᵀ * ΔK_c).trace + (dV_cᵀ * ΔV_c).trace) 0 := by
  intro dS dβ dQ_c dK_c dV_c
  have hO := hasDerivAt_trace_const_mul dO_c
    (hasDerivAt_deltaChunkOut S β Q_c K_c V_c ΔS Δβ ΔQ_c ΔK_c ΔV_c)
  have hS' := hasDerivAt_trace_const_mul dS_plus
    (hasDerivAt_deltaChunkNextState S β K_c V_c ΔS Δβ ΔK_c ΔV_c)
  rw [← delta_chunk_backward_vjp_trace_adj S β Q_c K_c V_c dO_c dS_plus ΔS Δβ ΔQ_c ΔK_c ΔV_c]
  exact hO.fun_add hS'

/-- **Intended-Domain Multi-Chunk Non-Vacuity**: on sequence length `T = 3` and chunk size `C = 2`
(`¬ (2 ∣ 3)`, `numChunks 3 2 = 2` with a zero-padded final chunk), with `g = 2` blocks of width
`m = 2` (`n_ψ = 3` packed symmetric coordinates via `svec`), there exist concrete `kataSigmaMap`
feature matrices `Q, K : Matrix (Fin 3) (Fin 3) ℝ` and values `V : Matrix (Fin 3) (Fin 2) ℝ` such
that every token denominator `seqDen Q K t` is strictly positive, chunk `0` has strictly nonzero
denominators on all rows (activating `chunkOut_eq_inv_diagonal_mul`), `deltaChunkN` on chunk `0` is
nonzero yet square-zero (`deltaChunkT ≠ 1`), and `chunkForwardOut` matches `seqOut` across all
three tokens. -/
theorem exists_nondegenerate_chunked_kata :
    ∃ (Q K : Matrix (Fin 3) (Fin 3) ℝ) (V : Matrix (Fin 3) (Fin 2) ℝ),
      numChunks 3 2 = 2 ∧
      (∀ t : Fin 3, 0 < seqDen Q K t) ∧
      (∀ r : Fin 2, chunkDen 2 Q K 0 r ≠ 0) ∧
      deltaChunkN (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (chunkSlice 2 K 0) ≠ 0 ∧
      deltaChunkT (deltaChunkN (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (chunkSlice 2 K 0)) ≠ 1 ∧
      ∀ t : Fin 3, chunkForwardOut 2 zero_lt_two Q K V t = seqOut Q K V t := by
  let e : Matrix.UpperTriIdx 2 ≃ Fin 3 := Fintype.equivFinOfCardEq (Matrix.card_upperTriIdx 2)
  let u₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let ψ₀ : Fin 3 → ℝ := fun idx ↦ (kataSigmaMap u₀).toMatrix.svec (e.symm idx)
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ j ↦ ψ₀ j
  let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ j ↦ ψ₀ j
  let V : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun t b ↦ ((t.val + b.val + 1 : ℕ) : ℝ)
  have hψdot : ψ₀ ⬝ᵥ ψ₀ = 16 := by
    have h1 : ψ₀ ⬝ᵥ ψ₀ = (kataSigmaMap u₀).toMatrix.svec ⬝ᵥ (kataSigmaMap u₀).toMatrix.svec := by
      simp only [dotProduct, ψ₀]
      exact Equiv.sum_comp e.symm fun u ↦
        (kataSigmaMap u₀).toMatrix.svec u * (kataSigmaMap u₀).toMatrix.svec u
    rw [h1, Matrix.dotProduct_svec_eq_trace_mul (kataSigmaMap u₀).isSymm_toMatrix
      (kataSigmaMap u₀).isSymm_toMatrix, ← Matrix.SymmFrobenius.inner_eq_trace_mul,
      inner_kataSigmaMap]
    have hu : ∀ a b : Fin 2, ⟪u₀ a, u₀ b⟫_ℝ = 2 := fun _ _ ↦ by
      rw [PiLp.inner_apply]; norm_num [u₀, Fin.sum_univ_two]
    simp only [hu]; norm_num [Fin.sum_univ_two]
  have hden_pos : ∀ t : Fin 3, 0 < seqDen Q K t := fun t ↦ by
    have hsum : seqDen Q K t = ∑ i : Fin 3, if i ≤ t then (16 : ℝ) else 0 := by
      simp only [seqDen_def, seqStateZ_def, dotProduct, Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ≤ t
      · simp only [hi, ↓reduceIte, Q, K, Matrix.of_apply]; exact hψdot
      · simp [hi]
    rw [hsum]; fin_cases t <;> norm_num [Fin.sum_univ_three]
  have hchunk0_ne : ∀ r : Fin 2, chunkDen 2 Q K 0 r ≠ 0 := fun r ↦ by
    let t : Fin 3 := ⟨r.val, by omega⟩
    have hd := (chunkwise_forward_eq_sequential (C := 2) zero_lt_two Q K V t).2.2.1
    have hr2 := r.isLt
    have hc0 : t.val / 2 = 0 := by change r.val / 2 = 0; omega
    have hr0 : (⟨t.val % 2, Nat.mod_lt t.val zero_lt_two⟩ : Fin 2) = r := by
      ext; change r.val % 2 = r.val; omega
    rw [hc0, hr0] at hd; exact hd ▸ (hden_pos t).ne'
  let β₀ : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let N₀ := deltaChunkN β₀ (chunkSlice 2 K 0)
  have hN10 : N₀ 1 0 = 8 := by
    have hgk : gramBlock (chunkSlice 2 K 0) (chunkSlice 2 K 0) 1 0 = 16 := by
      rw [gramBlock_apply]
      change (fun j ↦ chunkSlice 2 K 0 1 j) ⬝ᵥ (fun j ↦ chunkSlice 2 K 0 0 j) = 16
      have hc1 : (fun j ↦ chunkSlice 2 K 0 1 j) = ψ₀ := by ext j; simp [K]
      have hc0 : (fun j ↦ chunkSlice 2 K 0 0 j) = ψ₀ := by ext j; simp [K]
      rw [hc1, hc0, hψdot]
    have hlt : (0 : Fin 2) < 1 := by decide
    simp only [N₀, deltaChunkN, Matrix.diagonal_mul, trilStrict_apply, hlt, ↓reduceIte, hgk, β₀]
    norm_num
  have hN_ne : N₀ ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 1) 0; simp [hN10] at this
  have hT_ne : deltaChunkT N₀ ≠ 1 := fun h1 ↦ by
    have hmul := one_add_mul_deltaChunkT (N := N₀) (fun _ _ h ↦ deltaChunkN_eq_zero_of_le _ _ h)
    rw [h1, Matrix.mul_one] at hmul
    have := congrFun (congrFun hmul 1) 0; simp [hN10] at this
  exact ⟨Q, K, V, rfl, hden_pos, hchunk0_ne, hN_ne, hT_ne,
    fun t ↦ chunkForwardOut_eq_seqOut zero_lt_two Q K V t⟩

end Papers.arxiv_2607_17419
