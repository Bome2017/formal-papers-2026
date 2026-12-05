module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Domunco, Andis Draguns, Philip Torr,
   Isaac Robinson, Christian Schroeder de Witt, "Exploring the Cryptographic Limits of
   Transformer Networks", arXiv:2606.29389, https://arxiv.org/abs/2606.29389. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29389.MerkleDamgard
public import CslibFrontier.Crypto.Computational.MerkleTree

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Merkle Tree Construction, Layered Circuits, Table 4, and MD–MT Trade-off

This module formalizes the Merkle Tree (MT) construction from Section 2.5, Section 4.3, Appendix D,
and the Section 6 Merkle–Damgård vs. Merkle Tree comparison of *Exploring the Cryptographic Limits
of Transformer Networks* (`arXiv:2606.29389`):

- The divide-and-conquer interval recurrence `merkleIntervalHash` (Section 2.5,
  Eqs. `eq:merkle_base`, `eq:merkle_rec`).
- Complete binary Merkle trees on `2 ^ k` leaves (`merkleTreeEval`, `merkleReduce`), equivalence
  with `merkleIntervalHash`, and semantic bridge `ofFn_merkleTreeEval_eq_cslib` to
  `Cslib.Crypto.merkleRoot`.
- General layered threshold circuit `merkleTreeCircuit` with exact evaluation, depth, width, gate
  count, and asymptotic bounds (Section 4.3, Eqs. 17–18).
- Toy Keccak leaf and node instantiations (`mtKeccakLeafCircuit`, `mtKeccakCircuit`), exact depth
  and width scaling laws (Section 4.3, Eqs. 15–16), and verification of all 16 rows of Table 4
  (`tab:mt-formula-check`, Appendix D).
- Quantitative MD vs. MT depth–width trade-off and `O(N_b · n_c)` total work comparison
  (Section 6).

## Main definitions

- `Papers.arxiv_2606_29389.merkleIntervalHash`: Section 2.5 interval Merkle recurrence `H(i, j)`.
- `Papers.arxiv_2606_29389.merkleTreeEval`: complete binary Merkle tree over `2 ^ k` leaves.
- `Papers.arxiv_2606_29389.merkleTreeCircuit`: general layered threshold circuit for a `2 ^ k`
  Merkle tree.
- `Papers.arxiv_2606_29389.mtKeccakLeafCircuit`, `Papers.arxiv_2606_29389.mtKeccakCircuit`:
  toy Keccak Merkle tree circuit instantiation.

## Main results

- `Papers.arxiv_2606_29389.merkleIntervalHash_eq_merkleTreeEval`: agreement between Section 2.5's
  interval recurrence and the complete binary Merkle tree on `2 ^ k` blocks.
- `Papers.arxiv_2606_29389.ofFn_merkleTreeEval_eq_cslib`: bridge to `Cslib.Crypto.merkleRoot`.
- `Papers.arxiv_2606_29389.eval_merkleTreeCircuit`, `depth_merkleTreeCircuit`,
  `width_merkleTreeCircuit`, `gateCount_merkleTreeCircuit`, `merkleTreeCircuit_width_bound`,
  `merkleTreeCircuit_depth_bound`: exact semantics and Eqs. (17)–(18).
- `Papers.arxiv_2606_29389.depth_mtKeccakCircuit`, `width_mtKeccakCircuit`, `mt_table4_verified`:
  Eqs. (15)–(16) and all 16 rows of Table 4.
- `Papers.arxiv_2606_29389.md_vs_mt_tradeoff`, `md_vs_mt_keccak_tradeoff`: Section 6 depth–width
  trade-off and `O(N_b · n_c)` total work comparison.
-/

public section

namespace Papers.arxiv_2606_29389

open Cslib LayeredThresholdCircuit

/-! ### 1. Merkle Tree Interval Recurrence (Section 2.5) and Complete Binary Trees -/

/-- Divide-and-conquer Merkle tree interval recurrence `H(i, j)` (Section 2.5,
Eqs. `eq:merkle_base` and `eq:merkle_rec`):
- `H(i, i) = fLeaf (blocks i)` (and for `j ≤ i`),
- `H(i, j) = fNode (H(i, ⌊(i + j) / 2⌋) ‖ H(⌊(i + j) / 2⌋ + 1, j))` for `i < j`. -/
@[expose]
def merkleIntervalHash {bSize dSize : ℕ} (fLeaf : BitString bSize → BitString dSize)
    (fNode : BitString (dSize + dSize) → BitString dSize) (blocks : ℕ → BitString bSize)
    (i j : ℕ) : BitString dSize :=
  if h : i < j then
    let mid := (i + j) / 2
    fNode (Fin.append (merkleIntervalHash fLeaf fNode blocks i mid)
      (merkleIntervalHash fLeaf fNode blocks (mid + 1) j))
  else
    fLeaf (blocks i)
termination_by j - i
decreasing_by all_goals omega

/-- **Section 2.5, Eq. (`eq:merkle_base`)**: base case `H(i, i) = fLeaf (blocks i)`. -/
@[simp]
theorem merkleIntervalHash_self {bSize dSize : ℕ} (fLeaf : BitString bSize → BitString dSize)
    (fNode : BitString (dSize + dSize) → BitString dSize) (blocks : ℕ → BitString bSize)
    (i : ℕ) :
    merkleIntervalHash fLeaf fNode blocks i i = fLeaf (blocks i) := by
  rw [merkleIntervalHash]
  simp

/-- **Section 2.5, Eq. (`eq:merkle_rec`)**: recursive split at midpoint `⌊(i + j) / 2⌋` for
`i < j`. -/
theorem merkleIntervalHash_of_lt {bSize dSize : ℕ} (fLeaf : BitString bSize → BitString dSize)
    (fNode : BitString (dSize + dSize) → BitString dSize) (blocks : ℕ → BitString bSize)
    {i j : ℕ} (hij : i < j) :
    merkleIntervalHash fLeaf fNode blocks i j =
      fNode (Fin.append (merkleIntervalHash fLeaf fNode blocks i ((i + j) / 2))
        (merkleIntervalHash fLeaf fNode blocks ((i + j) / 2 + 1) j)) := by
  rw [merkleIntervalHash]
  simp [hij]

/-- Top-down complete binary Merkle tree evaluation on `2 ^ k` leaf blocks. -/
@[expose]
def merkleTreeEval {bSize dSize : ℕ} (fLeaf : BitString bSize → BitString dSize)
    (fNode : BitString (dSize + dSize) → BitString dSize) :
    (k : ℕ) → (Fin (2 ^ k) → BitString bSize) → BitString dSize
  | 0, blocks => fLeaf (blocks 0)
  | k + 1, blocks =>
    fNode (Fin.append
      (merkleTreeEval fLeaf fNode k fun i ↦
        blocks ⟨i.val, by have := i.isLt; simp [pow_succ]; omega⟩)
      (merkleTreeEval fLeaf fNode k fun i ↦
        blocks ⟨2 ^ k + i.val, by have := i.isLt; simp [pow_succ]; omega⟩))

/-- Agreement between the Section 2.5 interval recurrence `merkleIntervalHash` over any shifted
window `[base, base + 2 ^ k - 1]` and `merkleTreeEval`. -/
theorem merkleIntervalHash_shifted_eq_merkleTreeEval {bSize dSize : ℕ}
    (fLeaf : BitString bSize → BitString dSize)
    (fNode : BitString (dSize + dSize) → BitString dSize)
    (blocks : ℕ → BitString bSize) :
    ∀ (k base : ℕ),
      merkleIntervalHash fLeaf fNode blocks base (base + 2 ^ k - 1) =
        merkleTreeEval fLeaf fNode k (fun i ↦ blocks (base + i.val))
  | 0, base => by
    have h0 : base + 2 ^ 0 - 1 = base := by simp
    rw [h0, merkleIntervalHash_self]
    simp [merkleTreeEval]
  | k + 1, base => by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hlt : base < base + 2 ^ (k + 1) - 1 := by
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    have hmid : (base + (base + 2 ^ (k + 1) - 1)) / 2 = base + 2 ^ k - 1 := by
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    have hmid1 : base + 2 ^ k - 1 + 1 = base + 2 ^ k := by omega
    have hright : base + 2 ^ (k + 1) - 1 = (base + 2 ^ k) + 2 ^ k - 1 := by
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    rw [merkleIntervalHash_of_lt _ _ _ hlt, hmid, hmid1]
    rw [merkleIntervalHash_shifted_eq_merkleTreeEval fLeaf fNode blocks k base]
    conv_lhs => rw [hright]
    rw [merkleIntervalHash_shifted_eq_merkleTreeEval fLeaf fNode blocks k (base + 2 ^ k)]
    simp only [merkleTreeEval, Nat.add_assoc]

/-- Agreement on `[0, 2 ^ k - 1]`: `merkleIntervalHash` coincides with `merkleTreeEval`. -/
theorem merkleIntervalHash_eq_merkleTreeEval {bSize dSize : ℕ}
    (fLeaf : BitString bSize → BitString dSize)
    (fNode : BitString (dSize + dSize) → BitString dSize)
    (k : ℕ) (blocks : Fin (2 ^ k) → BitString bSize) :
    merkleIntervalHash fLeaf fNode
        (fun idx ↦ if h : idx < 2 ^ k then blocks ⟨idx, h⟩ else fun _ ↦ false)
        0 (2 ^ k - 1) =
      merkleTreeEval fLeaf fNode k blocks := by
  have h := merkleIntervalHash_shifted_eq_merkleTreeEval fLeaf fNode
    (fun idx ↦ if h : idx < 2 ^ k then blocks ⟨idx, h⟩ else fun _ ↦ false) k 0
  simp only [Nat.zero_add] at h
  rw [h]
  congr 1
  funext i
  simp [i.isLt]

/-- Bottom-up reduction of `2 ^ k` digests via adjacent-pair hashing with `fNode`. -/
@[expose]
def merkleReduce {dSize : ℕ} (fNode : BitString (dSize + dSize) → BitString dSize) :
    (k : ℕ) → (Fin (2 ^ k) → BitString dSize) → BitString dSize
  | 0, nodes => nodes 0
  | k + 1, nodes =>
    merkleReduce fNode k fun i : Fin (2 ^ k) ↦
      fNode (Fin.append
        (nodes ⟨2 * i.val, by have := i.isLt; simp [pow_succ]; omega⟩)
        (nodes ⟨2 * i.val + 1, by have := i.isLt; simp [pow_succ]; omega⟩))

/-- Bottom-up reduction splits into left and right halves of size `2 ^ k`. -/
theorem merkleReduce_succ_split {dSize : ℕ}
    (fNode : BitString (dSize + dSize) → BitString dSize) :
    ∀ (k : ℕ) (nodes : Fin (2 ^ (k + 1)) → BitString dSize),
      merkleReduce fNode (k + 1) nodes =
        fNode (Fin.append
          (merkleReduce fNode k fun i ↦
            nodes ⟨i.val, by have := i.isLt; simp [pow_succ]; omega⟩)
          (merkleReduce fNode k fun i ↦
            nodes ⟨2 ^ k + i.val, by have := i.isLt; simp [pow_succ]; omega⟩))
  | 0, nodes => by
    simp [merkleReduce]
  | k + 1, nodes => by
    unfold merkleReduce
    rw [merkleReduce_succ_split fNode k]
    congr 1
    congr 1
    congr 1
    funext i
    have h1 : 2 * (2 ^ k + i.val) = 2 ^ (k + 1) + 2 * i.val := by ring
    have h2 : 2 * (2 ^ k + i.val) + 1 = 2 ^ (k + 1) + (2 * i.val + 1) := by ring
    congr 1
    congr 1
    · exact congrArg nodes (Fin.ext h1)
    · exact congrArg nodes (Fin.ext h2)

/-- Bottom-up reduction of hashed leaves equals top-down `merkleTreeEval`. -/
theorem merkleReduce_eq_merkleTreeEval {bSize dSize : ℕ}
    (fLeaf : BitString bSize → BitString dSize)
    (fNode : BitString (dSize + dSize) → BitString dSize) :
    ∀ (k : ℕ) (blocks : Fin (2 ^ k) → BitString bSize),
      merkleReduce fNode k (fun i ↦ fLeaf (blocks i)) =
        merkleTreeEval fLeaf fNode k blocks
  | 0, blocks => rfl
  | k + 1, blocks => by
    rw [merkleReduce_succ_split]
    simp only [merkleTreeEval]
    rw [merkleReduce_eq_merkleTreeEval fLeaf fNode k,
      merkleReduce_eq_merkleTreeEval fLeaf fNode k]

/-! ### 2. Semantic Bridge to `Cslib.Crypto.merkleRoot` -/

private theorem merkleLevel_eq_ofFn {bSize dSize : ℕ}
    (H : List Bool → List Bool → List Bool) (key : List Bool)
    (fLeaf : BitString bSize → BitString dSize)
    (fNode : BitString (dSize + dSize) → BitString dSize)
    (hLeaf : ∀ x : BitString bSize, H key (List.ofFn x) = List.ofFn (fLeaf x))
    (hNode : ∀ u v : BitString dSize,
      H key (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
        (List.ofFn u, List.ofFn v)) = List.ofFn (fNode (Fin.append u v)))
    {d : ℕ} (blocks : Fin (2 ^ d) → BitString bSize) :
    ∀ (j : ℕ) (hj : j ≤ d),
      Cslib.Crypto.merkleLevel H key (List.ofFn fun i : Fin (2 ^ d) ↦ List.ofFn (blocks i)) j =
        List.ofFn fun i : Fin (2 ^ (d - j)) ↦
          List.ofFn (merkleTreeEval fLeaf fNode j fun t ↦
            blocks ⟨i.val * 2 ^ j + t.val, by
              have hi := i.isLt
              have ht := t.isLt
              have hmul : 2 ^ (d - j) * 2 ^ j = 2 ^ d := by
                rw [← pow_add, Nat.sub_add_cancel hj]
              have hstep : (i.val + 1) * 2 ^ j ≤ 2 ^ (d - j) * 2 ^ j :=
                Nat.mul_le_mul_right _ hi
              linarith⟩)
  | 0, _ => by
    have hclog : Nat.clog 2 (List.ofFn fun i : Fin (2 ^ d) ↦ List.ofFn (blocks i)).length = d := by
      rw [List.length_ofFn, Nat.clog_pow 2 d (by omega)]
    rw [Cslib.Crypto.merkleLevel, Function.iterate_zero_apply, Cslib.Crypto.merkleLeafLevel, hclog]
    refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Nat.sub_zero]
    have hlt : idx < 2 ^ d := by simpa using h2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte,
      Option.getD_some, hLeaf]
    simp [merkleTreeEval]
  | j + 1, hj => by
    rw [Cslib.Crypto.merkleLevel_succ,
      merkleLevel_eq_ofFn H key fLeaf fNode hLeaf hNode blocks j (by omega)]
    have hdiv : 2 ^ (d - j) / 2 = 2 ^ (d - (j + 1)) := by
      have hsub : d - j = (d - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      omega
    refine List.ext_getElem (by simp [Cslib.Crypto.merkleParents, hdiv]) fun idx h1 h2 ↦ ?_
    have hidx : idx < 2 ^ (d - (j + 1)) := by simpa using h2
    simp only [Cslib.Crypto.merkleParents, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have h2l : 2 * idx < 2 ^ (d - j) := by
      have hsub : d - j = (d - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      omega
    have h2r : 2 * idx + 1 < 2 ^ (d - j) := by
      have hsub : d - j = (d - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h2l, h2r, ↓reduceDIte,
      Option.getD_some, hNode]
    congr 1
    simp only [merkleTreeEval]
    congr 1
    congr 1
    · congr 1
      funext t
      congr 1
      apply Fin.ext
      dsimp only
      ring
    · congr 1
      funext t
      congr 1
      apply Fin.ext
      dsimp only
      ring

/-- Semantic bridge to `Cslib.Crypto.merkleRoot` (`CslibFrontier.Crypto.Computational.MerkleTree`):
whenever a keyed `Cslib` hash `H key` agrees with `fLeaf` on `bSize`-bit blocks and with `fNode`
on `encPair`-encoded pairs of `dSize`-bit digests, `Cslib.Crypto.merkleRoot` computes
`merkleTreeEval fLeaf fNode d blocks` identically on `2 ^ d` leaves. -/
theorem ofFn_merkleTreeEval_eq_cslib {bSize dSize : ℕ}
    (H : List Bool → List Bool → List Bool) (key : List Bool)
    (fLeaf : BitString bSize → BitString dSize)
    (fNode : BitString (dSize + dSize) → BitString dSize)
    (hLeaf : ∀ x : BitString bSize, H key (List.ofFn x) = List.ofFn (fLeaf x))
    (hNode : ∀ u v : BitString dSize,
      H key (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
        (List.ofFn u, List.ofFn v)) = List.ofFn (fNode (Fin.append u v)))
    (d : ℕ) (blocks : Fin (2 ^ d) → BitString bSize) :
    List.ofFn (merkleTreeEval fLeaf fNode d blocks) =
      Cslib.Crypto.merkleRoot H key (List.ofFn fun i : Fin (2 ^ d) ↦ List.ofFn (blocks i)) := by
  have hclog : Nat.clog 2 (List.ofFn fun i : Fin (2 ^ d) ↦ List.ofFn (blocks i)).length = d := by
    rw [List.length_ofFn, Nat.clog_pow 2 d (by omega)]
  rw [Cslib.Crypto.merkleRoot, hclog,
    merkleLevel_eq_ofFn H key fLeaf fNode hLeaf hNode blocks d le_rfl]
  have h0 : d - d = 0 := Nat.sub_self d
  have hlen : 0 < (List.ofFn fun i : Fin (2 ^ (d - d)) ↦
      List.ofFn (merkleTreeEval fLeaf fNode d fun t ↦
        blocks ⟨i.val * 2 ^ d + t.val, by
          have hi := i.isLt
          have ht := t.isLt
          have hmul : 2 ^ (d - d) * 2 ^ d = 2 ^ d := by simp
          have hstep : (i.val + 1) * 2 ^ d ≤ 2 ^ (d - d) * 2 ^ d := Nat.mul_le_mul_right _ hi
          linarith⟩)).length := by
    simp
  have hhead : ∀ {α : Type} (l : List α) (h : 0 < l.length) (x : α), l.headD x = l[0] := by
    intro α l h x
    cases l with
    | nil => simp at h
    | cons a as => rfl
  rw [hhead _ hlen, List.getElem_ofFn]
  congr 1
  congr 1
  funext t
  simp

/-! ### 3. General Layered Threshold Circuit for Binary Merkle Trees (Section 4.3, Eqs. 17–18) -/

private theorem mt_eval_eqRec_in {n₁ n₂ m : ℕ} (h : n₁ = n₂)
    (c : LayeredThresholdCircuit n₁ m) (x : BitString n₂) :
    (h ▸ c).eval x = c.eval (x ∘ Fin.cast h) := by
  subst h; rfl

private theorem mt_depth_eqRec_in {n₁ n₂ m : ℕ} (h : n₁ = n₂)
    (c : LayeredThresholdCircuit n₁ m) :
    (h ▸ c).depth = c.depth := by
  subst h; rfl

private theorem mt_width_eqRec_in {n₁ n₂ m : ℕ} (h : n₁ = n₂)
    (c : LayeredThresholdCircuit n₁ m) :
    (h ▸ c).width = c.width := by
  subst h; rfl

private theorem mt_gateCount_eqRec_in {n₁ n₂ m : ℕ} (h : n₁ = n₂)
    (c : LayeredThresholdCircuit n₁ m) :
    (h ▸ c).gateCount = c.gateCount := by
  subst h; rfl

/-- Internal-node reduction circuit hashing `2 ^ k` digests in `k` parallel levels down to 1 root
digest using `nodeComp`. -/
@[expose]
def merkleReduceCircuit {dSize : ℕ}
    (nodeComp : LayeredThresholdCircuit (dSize + dSize) dSize) :
    (k : ℕ) → LayeredThresholdCircuit (2 ^ k * dSize) dSize
  | 0 => (show dSize = 2 ^ 0 * dSize by simp) ▸ .nil dSize
  | k + 1 =>
    have hsplit : 2 ^ k * (dSize + dSize) = 2 ^ (k + 1) * dSize := by ring
    (hsplit ▸ (nodeComp.replicateParallel (2 ^ k))).append (merkleReduceCircuit nodeComp k)

/-- Evaluating `merkleReduceCircuit nodeComp k` computes `merkleReduce nodeComp.eval k`. -/
theorem eval_merkleReduceCircuit {dSize : ℕ}
    (nodeComp : LayeredThresholdCircuit (dSize + dSize) dSize) :
    ∀ (k : ℕ) (nodes : Fin (2 ^ k) → BitString dSize),
      (merkleReduceCircuit nodeComp k).eval (flattenBlocks nodes) =
        merkleReduce nodeComp.eval k nodes
  | 0, nodes => by
    unfold merkleReduceCircuit
    rw [mt_eval_eqRec_in]
    simp only [eval_nil, merkleReduce]
    funext i
    have hd_pos : 0 < dSize := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    simp only [Function.comp_apply]
    rw [flattenBlocks_get nodes _ hd_pos]
    have hdiv : i.val / dSize = 0 := Nat.div_eq_of_lt i.isLt
    have hmod : i.val % dSize = i.val := Nat.mod_eq_of_lt i.isLt
    exact congrArg₂ nodes (Fin.ext hdiv) (Fin.ext hmod)
  | k + 1, nodes => by
    unfold merkleReduceCircuit
    dsimp only
    have hsplit : 2 ^ k * (dSize + dSize) = 2 ^ (k + 1) * dSize := by ring
    rw [eval_append, mt_eval_eqRec_in hsplit]
    have hpair :
        flattenBlocks nodes ∘ Fin.cast hsplit =
          flattenBlocks (fun i : Fin (2 ^ k) ↦
            Fin.append
              (nodes ⟨2 * i.val, by have := i.isLt; simp [pow_succ]; omega⟩)
              (nodes ⟨2 * i.val + 1, by have := i.isLt; simp [pow_succ]; omega⟩)) := by
      funext idx
      have hd_pos : 0 < dSize := by
        by_contra h0
        have hd0 : dSize = 0 := by omega
        have hidx : idx.val < 2 ^ k * (dSize + dSize) := idx.isLt
        have hzero : 2 ^ k * (dSize + dSize) = 0 := by rw [hd0]; simp
        omega
      simp only [Function.comp_apply]
      rw [flattenBlocks_get nodes _ hd_pos, flattenBlocks_get _ _ (by omega : 0 < dSize + dSize)]
      simp only [Fin.val_cast]
      set q := idx.val / (dSize + dSize)
      set r := idx.val % (dSize + dSize)
      have hqr : idx.val = (dSize + dSize) * q + r := (Nat.div_add_mod idx.val (dSize + dSize)).symm
      have hr : r < dSize + dSize := Nat.mod_lt _ (by omega)
      have hmul2 : (dSize + dSize) * q = dSize * (2 * q) := by ring
      have hmul21 : (dSize + dSize) * q + dSize = dSize * (2 * q + 1) := by ring
      by_cases hlt : r < dSize
      · have hdiv : idx.val / dSize = 2 * q := by
          have heq : idx.val = r + dSize * (2 * q) := by omega
          rw [heq, Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt hlt, Nat.zero_add]
        have hmod : idx.val % dSize = r := by
          have heq : idx.val = r + dSize * (2 * q) := by omega
          rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        have hcast : (⟨r, hr⟩ : Fin (dSize + dSize)) = Fin.castAdd dSize ⟨r, hlt⟩ := Fin.ext rfl
        rw [hcast, Fin.append_left]
        exact congrArg₂ nodes (Fin.ext hdiv) (Fin.ext hmod)
      · have hdiv : idx.val / dSize = 2 * q + 1 := by
          have heq : idx.val = (r - dSize) + dSize * (2 * q + 1) := by omega
          rw [heq, Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hmod : idx.val % dSize = r - dSize := by
          have heq : idx.val = (r - dSize) + dSize * (2 * q + 1) := by omega
          rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hcast : (⟨r, hr⟩ : Fin (dSize + dSize)) = Fin.natAdd dSize ⟨r - dSize, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hcast, Fin.append_right]
        exact congrArg₂ nodes (Fin.ext hdiv) (Fin.ext hmod)
    rw [hpair, eval_replicateParallel, eval_merkleReduceCircuit nodeComp k]
    rfl

/-- Exact depth of `merkleReduceCircuit nodeComp k` is `k * nodeComp.depth`. -/
@[simp]
theorem depth_merkleReduceCircuit {dSize : ℕ}
    (nodeComp : LayeredThresholdCircuit (dSize + dSize) dSize) (k : ℕ) :
    (merkleReduceCircuit nodeComp k).depth = k * nodeComp.depth := by
  induction k with
  | zero =>
    unfold merkleReduceCircuit
    rw [mt_depth_eqRec_in]
    simp
  | succ k ih =>
    unfold merkleReduceCircuit
    dsimp only
    rw [depth_append, mt_depth_eqRec_in, depth_replicateParallel, ih]
    ring

/-- Exact width of `merkleReduceCircuit nodeComp k`: `0` when `k = 0`, and
`2 ^ (k - 1) * nodeComp.width` when `1 ≤ k`. -/
theorem width_merkleReduceCircuit_le {dSize : ℕ}
    (nodeComp : LayeredThresholdCircuit (dSize + dSize) dSize) (k : ℕ) :
    (merkleReduceCircuit nodeComp k).width ≤
      if k = 0 then 0 else 2 ^ (k - 1) * nodeComp.width := by
  induction k with
  | zero =>
    unfold merkleReduceCircuit
    rw [mt_width_eqRec_in]
    simp
  | succ k ih =>
    unfold merkleReduceCircuit
    dsimp only
    rw [width_append, mt_width_eqRec_in, width_replicateParallel]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    cases k with
    | zero =>
      simp only [↓reduceIte, pow_zero, one_mul] at ih ⊢
      omega
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at ih
      have hle : 2 ^ m * nodeComp.width ≤ 2 ^ (m + 1) * nodeComp.width := by
        have hpow : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.mul_le_mul_right _ hpow
      omega

/-- Exact gate count of `merkleReduceCircuit nodeComp k` is `(2 ^ k - 1) * nodeComp.gateCount`. -/
@[simp]
theorem gateCount_merkleReduceCircuit {dSize : ℕ}
    (nodeComp : LayeredThresholdCircuit (dSize + dSize) dSize) (k : ℕ) :
    (merkleReduceCircuit nodeComp k).gateCount = (2 ^ k - 1) * nodeComp.gateCount := by
  induction k with
  | zero =>
    unfold merkleReduceCircuit
    rw [mt_gateCount_eqRec_in]
    simp
  | succ k ih =>
    unfold merkleReduceCircuit
    dsimp only
    rw [gateCount_append, mt_gateCount_eqRec_in, gateCount_replicateParallel, ih]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow2 : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    rw [hpow2, Nat.add_mul]

/-- Complete strictly layered threshold circuit for a `2 ^ k`-leaf binary Merkle tree (Section 4.3):
`2 ^ k` parallel copies of `leafComp`, followed by `k` levels of parallel `nodeComp` reductions,
followed by 1 output copy layer. -/
@[expose]
def merkleTreeCircuit {bSize dSize : ℕ}
    (leafComp : LayeredThresholdCircuit bSize dSize)
    (nodeComp : LayeredThresholdCircuit (dSize + dSize) dSize)
    (k : ℕ) : LayeredThresholdCircuit (2 ^ k * bSize) dSize :=
  ((leafComp.replicateParallel (2 ^ k)).append (merkleReduceCircuit nodeComp k)).append
    (.single (ThresholdLayer.idLayer dSize))

/-- `merkleTreeCircuit leafComp nodeComp k` computes `merkleTreeEval` identically. -/
theorem eval_merkleTreeCircuit {bSize dSize : ℕ}
    (leafComp : LayeredThresholdCircuit bSize dSize)
    (nodeComp : LayeredThresholdCircuit (dSize + dSize) dSize)
    (k : ℕ) (blocks : Fin (2 ^ k) → BitString bSize) :
    (merkleTreeCircuit leafComp nodeComp k).eval (flattenBlocks blocks) =
      merkleTreeEval leafComp.eval nodeComp.eval k blocks := by
  simp only [merkleTreeCircuit, eval_append, eval_replicateParallel, eval_merkleReduceCircuit,
    eval_single, ThresholdLayer.eval_idLayer]
  exact merkleReduce_eq_merkleTreeEval leafComp.eval nodeComp.eval k blocks

/-- Exact depth of `merkleTreeCircuit leafComp nodeComp k`:
`leafComp.depth + k * nodeComp.depth + 1`. -/
theorem depth_merkleTreeCircuit {bSize dSize : ℕ}
    (leafComp : LayeredThresholdCircuit bSize dSize)
    (nodeComp : LayeredThresholdCircuit (dSize + dSize) dSize)
    (k : ℕ) :
    (merkleTreeCircuit leafComp nodeComp k).depth =
      leafComp.depth + k * nodeComp.depth + 1 := by
  simp only [merkleTreeCircuit, depth_append, depth_replicateParallel, depth_merkleReduceCircuit,
    depth_single]

/-- Exact width of `merkleTreeCircuit leafComp nodeComp k` is `2 ^ k * leafComp.width` whenever
`nodeComp.width ≤ 2 * leafComp.width` and `dSize ≤ leafComp.width` (as holds when leaves and
internal nodes share the same compression-function width). -/
theorem width_merkleTreeCircuit {bSize dSize : ℕ}
    (leafComp : LayeredThresholdCircuit bSize dSize)
    (nodeComp : LayeredThresholdCircuit (dSize + dSize) dSize)
    (k : ℕ) (hnode : nodeComp.width ≤ 2 * leafComp.width) (hd : dSize ≤ leafComp.width) :
    (merkleTreeCircuit leafComp nodeComp k).width = 2 ^ k * leafComp.width := by
  simp only [merkleTreeCircuit, width_append, width_replicateParallel, width_single]
  have hred := width_merkleReduceCircuit_le nodeComp k
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hd_le : dSize ≤ 2 ^ k * leafComp.width :=
    le_trans hd (Nat.le_mul_of_pos_left _ hpow)
  have hred_le : (merkleReduceCircuit nodeComp k).width ≤ 2 ^ k * leafComp.width := by
    cases k with
    | zero =>
      simp only [↓reduceIte] at hred
      omega
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at hred
      have hmul : 2 ^ m * nodeComp.width ≤ 2 ^ m * (2 * leafComp.width) :=
        Nat.mul_le_mul_left _ hnode
      have hpow2 : 2 ^ m * (2 * leafComp.width) = 2 ^ (m + 1) * leafComp.width := by ring
      omega
  omega

/-- Exact gate count of `merkleTreeCircuit leafComp nodeComp k`:
`2 ^ k * leafComp.gateCount + (2 ^ k - 1) * nodeComp.gateCount + dSize`. -/
theorem gateCount_merkleTreeCircuit {bSize dSize : ℕ}
    (leafComp : LayeredThresholdCircuit bSize dSize)
    (nodeComp : LayeredThresholdCircuit (dSize + dSize) dSize)
    (k : ℕ) :
    (merkleTreeCircuit leafComp nodeComp k).gateCount =
      2 ^ k * leafComp.gateCount + (2 ^ k - 1) * nodeComp.gateCount + dSize := by
  simp only [merkleTreeCircuit, gateCount_append, gateCount_replicateParallel,
    gateCount_merkleReduceCircuit, gateCount_single]

/-- **Section 4.3, Eq. (17)**: Asymptotic width scaling `width_circuit = O(n_leaves * width_c)`
with explicit constant `1` for `n_leaves = 2 ^ k`. -/
theorem merkleTreeCircuit_width_bound {bSize dSize : ℕ}
    (leafComp : LayeredThresholdCircuit bSize dSize)
    (nodeComp : LayeredThresholdCircuit (dSize + dSize) dSize)
    (k : ℕ) (hnode : nodeComp.width ≤ 2 * leafComp.width) (hd : dSize ≤ leafComp.width) :
    (merkleTreeCircuit leafComp nodeComp k).width ≤ 2 ^ k * leafComp.width :=
  le_of_eq (width_merkleTreeCircuit leafComp nodeComp k hnode hd)

/-- **Section 4.3, Eq. (18)**: Asymptotic depth scaling
`depth_circuit = O(depth_c * (1 + log_2 n_leaves))` with explicit constant `2` for
`n_leaves = 2 ^ k`, `depth_c = max leafComp.depth nodeComp.depth ≥ 1`. -/
theorem merkleTreeCircuit_depth_bound {bSize dSize : ℕ}
    (leafComp : LayeredThresholdCircuit bSize dSize)
    (nodeComp : LayeredThresholdCircuit (dSize + dSize) dSize)
    (k : ℕ) (hpos : 1 ≤ max leafComp.depth nodeComp.depth) :
    (merkleTreeCircuit leafComp nodeComp k).depth ≤
      2 * max leafComp.depth nodeComp.depth * (1 + Nat.log 2 (2 ^ k)) := by
  rw [depth_merkleTreeCircuit, Nat.log_pow (by omega : 1 < 2)]
  set d := max leafComp.depth nodeComp.depth
  have h1 : leafComp.depth ≤ d := le_max_left _ _
  have h2 : nodeComp.depth ≤ d := le_max_right _ _
  have h3 : k * nodeComp.depth ≤ k * d := Nat.mul_le_mul_left k h2
  nlinarith

/-! ### 4. Toy Keccak Instantiation and Table 4 (Section 4.3, Eqs. 15–16, Appendix D) -/

/-- Leaf compression circuit `f_leaves(blk) = trunc_{dSize} (KeccakF(zeroPad(blk)))`
(Section 4.3, lines 422–438): 1 state-initialization layer + `6 * nRounds` Keccak layers with the
final layer truncated to `dSize` outputs (total depth `1 + 6 * nRounds`). -/
@[expose]
def mtKeccakLeafCircuit (l bSize dSize nRounds : ℕ)
    (hdSize : dSize ≤ keccakStateBits l) :
    LayeredThresholdCircuit bSize dSize :=
  truncateOutputLayer (fun i : Fin dSize ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hdSize⟩)
    (.cons (keccakInitLayer l bSize) (keccakFCircuit l nRounds))
    (by simp)

/-- `mtKeccakLeafCircuit` computes the first `dSize` bits of `keccakF l nRounds` applied to the
zero-padded `bSize`-bit leaf block. -/
theorem eval_mtKeccakLeafCircuit (l bSize dSize nRounds : ℕ)
    (hdSize : dSize ≤ keccakStateBits l) (blk : BitString bSize) :
    (mtKeccakLeafCircuit l bSize dSize nRounds hdSize).eval blk =
      fun i : Fin dSize ↦
        keccakF l nRounds
          (fun j : Fin (keccakStateBits l) ↦ if h : j.val < bSize then blk ⟨j.val, h⟩ else false)
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt hdSize⟩ := by
  simp [mtKeccakLeafCircuit]
  rfl

/-- Depth of `mtKeccakLeafCircuit` is `1 + 6 * nRounds` (`7` for `nRounds = 1`). -/
@[simp]
theorem depth_mtKeccakLeafCircuit (l bSize dSize nRounds : ℕ)
    (hdSize : dSize ≤ keccakStateBits l) :
    (mtKeccakLeafCircuit l bSize dSize nRounds hdSize).depth = 1 + 6 * nRounds := by
  simp only [mtKeccakLeafCircuit, depth_truncateOutputLayer, depth_cons, depth_keccakFCircuit]

/-- Width of `mtKeccakLeafCircuit` is `11 * 25 * 2^l`. -/
theorem width_mtKeccakLeafCircuit (l bSize dSize nRounds : ℕ)
    (hdSize : dSize ≤ keccakStateBits l) (hn : 1 ≤ nRounds) :
    (mtKeccakLeafCircuit l bSize dSize nRounds hdSize).width = 11 * keccakStateBits l := by
  have hassoc : ∀ {a b c d : ℕ} (x : LayeredThresholdCircuit a b)
      (y : LayeredThresholdCircuit b c) (z : LayeredThresholdCircuit c d),
      (x.append y).append z = x.append (y.append z) := by
    intro a b c d x y z
    induction x with
    | nil _ => rfl
    | cons L rest ih => simp [append, ih]
  have hsplit : keccakFCircuit l nRounds =
      (keccakFCircuit l (nRounds - 1)).append (keccakRoundCircuit l (nRounds - 1)) := by
    cases nRounds with
    | zero => omega
    | succ m => rfl
  have hround : keccakRoundCircuit l (nRounds - 1) =
      ((thetaCircuit l).append ((chiCircuit l).rewireInput (keccakRhoPiSource l) (by simp))).append
        (iotaCircuit l (nRounds - 1)) := by
    rw [keccakRoundCircuit_eq]
    exact (hassoc _ _ _).symm
  have hfull :
      LayeredThresholdCircuit.cons (keccakInitLayer l bSize) (keccakFCircuit l nRounds) =
      (((LayeredThresholdCircuit.single (keccakInitLayer l bSize)).append
        (keccakFCircuit l (nRounds - 1))).append
        ((thetaCircuit l).append
          ((chiCircuit l).rewireInput (keccakRhoPiSource l) (by simp)))).append
        (iotaCircuit l (nRounds - 1)) := by
    change (LayeredThresholdCircuit.single (keccakInitLayer l bSize)).append
      (keccakFCircuit l nRounds) = _
    rw [hsplit, hround, ← hassoc, ← hassoc]
  have hw_pref :
      (((LayeredThresholdCircuit.single (keccakInitLayer l bSize)).append
        (keccakFCircuit l (nRounds - 1))).append
        ((thetaCircuit l).append
          ((chiCircuit l).rewireInput (keccakRhoPiSource l) (by simp)))).width =
      11 * keccakStateBits l := by
    have hfk : (keccakFCircuit l (nRounds - 1)).width ≤ 11 * keccakStateBits l :=
      width_keccakFCircuit_le l (nRounds - 1)
    have hchi : ((chiCircuit l).rewireInput (keccakRhoPiSource l) (by simp)).width =
        2 * keccakStateBits l :=
      (width_rewireInput (keccakRhoPiSource l) (chiCircuit l) (by simp)).trans (width_chiCircuit l)
    simp only [width_append, width_single, width_thetaCircuit, hchi]
    omega
  have h1 : (iotaCircuit l (nRounds - 1)).width ≤
      (((LayeredThresholdCircuit.single (keccakInitLayer l bSize)).append
        (keccakFCircuit l (nRounds - 1))).append
        ((thetaCircuit l).append
          ((chiCircuit l).rewireInput (keccakRhoPiSource l) (by simp)))).width := by
    rw [hw_pref, width_iotaCircuit]; omega
  have h2 : dSize ≤
      (((LayeredThresholdCircuit.single (keccakInitLayer l bSize)).append
        (keccakFCircuit l (nRounds - 1))).append
        ((thetaCircuit l).append
          ((chiCircuit l).rewireInput (keccakRhoPiSource l) (by simp)))).width := by
    rw [hw_pref]; omega
  have hres := width_truncateOutputLayer_eq_of_append
    (fun i : Fin dSize ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hdSize⟩)
    (((LayeredThresholdCircuit.single (keccakInitLayer l bSize)).append
      (keccakFCircuit l (nRounds - 1))).append
      ((thetaCircuit l).append ((chiCircuit l).rewireInput (keccakRhoPiSource l) (by simp))))
    (iotaCircuit l (nRounds - 1)) (by simp) h1 h2
  rw [hw_pref] at hres
  have hcong : ∀ {a b : ℕ} {c₁ c₂ : LayeredThresholdCircuit a b} (hc : c₁ = c₂)
      (hp₁ : 0 < c₁.depth) (hp₂ : 0 < c₂.depth) (f : Fin dSize → Fin b),
      (truncateOutputLayer f c₁ hp₁).width = (truncateOutputLayer f c₂ hp₂).width := by
    intro a b c₁ c₂ hc hp₁ hp₂ f; subst hc; rfl
  unfold mtKeccakLeafCircuit
  rw [hcong hfull (by simp) (by simp) _]
  exact hres

/-- Full binary Merkle tree circuit instantiated with toy Keccak leaf compression `f_leaves` and
XOR-then-Keccak internal node compression `f_nodes` (`mdKeccakCompressionCircuit`) on `2 ^ k`
leaves (Section 4.3 & Appendix D). -/
@[expose]
def mtKeccakCircuit (l bSize dSize k nRounds : ℕ)
    (hdSize : dSize ≤ keccakStateBits l) :
    LayeredThresholdCircuit (2 ^ k * bSize) dSize :=
  merkleTreeCircuit
    (mtKeccakLeafCircuit l bSize dSize nRounds hdSize)
    (mdKeccakCompressionCircuit l dSize nRounds hdSize)
    k

/-- **Section 4.3, Eq. (15)**: Exact Merkle tree depth is
`k * (3 + 6 * nRounds) + 2 + 6 * nRounds` where `k = log_2(n_leaves)`. -/
theorem depth_mtKeccakCircuit (l bSize dSize k nRounds : ℕ)
    (hdSize : dSize ≤ keccakStateBits l) :
    (mtKeccakCircuit l bSize dSize k nRounds hdSize).depth =
      k * (3 + 6 * nRounds) + 2 + 6 * nRounds := by
  simp only [mtKeccakCircuit, depth_merkleTreeCircuit, depth_mtKeccakLeafCircuit,
    depth_mdKeccakCompressionCircuit]
  omega

/-- **Section 4.3, Eq. (16)**: Exact Merkle tree width is `2 ^ k * (11 * 25 * 2^l)`. -/
theorem width_mtKeccakCircuit (l bSize dSize k nRounds : ℕ)
    (hdSize : dSize ≤ keccakStateBits l) (hn : 1 ≤ nRounds) :
    (mtKeccakCircuit l bSize dSize k nRounds hdSize).width =
      2 ^ k * (11 * keccakStateBits l) := by
  unfold mtKeccakCircuit
  have hwL := width_mtKeccakLeafCircuit l bSize dSize nRounds hdSize hn
  have hwN := width_mdKeccakCompressionCircuit l dSize nRounds hdSize hn
  rw [width_merkleTreeCircuit _ _ k (by rw [hwL, hwN]; omega) (by rw [hwL]; omega), hwL]

/-- **Table 4 verification (`tab:mt-formula-check`, Appendix D lines 911–926)**:
all 16 tested `(log w, nRounds, n_leaves = 2 ^ k)` configurations match `depth_mtKeccakCircuit`
and `width_mtKeccakCircuit` identically. -/
theorem mt_table4_verified :
    (∀ l ∈ [1, 2], ∀ nRounds ∈ [1, 2], ∀ k ∈ [0, 1, 2, 3],
      k * (3 + 6 * nRounds) + 2 + 6 * nRounds =
        (if nRounds = 1 then 8 + 9 * k else 14 + 15 * k) ∧
      2 ^ k * (11 * keccakStateBits l) =
        2 ^ k * (if l = 1 then 550 else 1100)) ∧
    (mtKeccakCircuit 1 4 4 0 1 (by decide)).depth = 8 ∧
    (mtKeccakCircuit 1 4 4 0 1 (by decide)).width = 550 ∧
    (mtKeccakCircuit 1 4 4 1 1 (by decide)).depth = 17 ∧
    (mtKeccakCircuit 1 4 4 1 1 (by decide)).width = 1100 ∧
    (mtKeccakCircuit 1 4 4 2 1 (by decide)).depth = 26 ∧
    (mtKeccakCircuit 1 4 4 2 1 (by decide)).width = 2200 ∧
    (mtKeccakCircuit 1 4 4 3 1 (by decide)).depth = 35 ∧
    (mtKeccakCircuit 1 4 4 3 1 (by decide)).width = 4400 ∧
    (mtKeccakCircuit 1 4 4 3 2 (by decide)).depth = 59 ∧
    (mtKeccakCircuit 1 4 4 3 2 (by decide)).width = 4400 ∧
    (mtKeccakCircuit 2 4 4 0 2 (by decide)).depth = 14 ∧
    (mtKeccakCircuit 2 4 4 0 2 (by decide)).width = 1100 ∧
    (mtKeccakCircuit 2 4 4 3 2 (by decide)).depth = 59 ∧
    (mtKeccakCircuit 2 4 4 3 2 (by decide)).width = 8800 := by
  simp only [depth_mtKeccakCircuit]
  have h1 := width_mtKeccakCircuit 1 4 4 0 1 (by decide) (by decide)
  have h2 := width_mtKeccakCircuit 1 4 4 1 1 (by decide) (by decide)
  have h3 := width_mtKeccakCircuit 1 4 4 2 1 (by decide) (by decide)
  have h4 := width_mtKeccakCircuit 1 4 4 3 1 (by decide) (by decide)
  have h5 := width_mtKeccakCircuit 1 4 4 3 2 (by decide) (by decide)
  have h6 := width_mtKeccakCircuit 2 4 4 0 2 (by decide) (by decide)
  have h7 := width_mtKeccakCircuit 2 4 4 3 2 (by decide) (by decide)
  rw [h1, h2, h3, h4, h5, h6, h7]
  decide

/-! ### 5. Section 6: MD vs. MT Depth–Width Trade-off and Total Work Comparison -/

private theorem add_one_lt_two_pow : ∀ k : ℕ, 2 ≤ k → k + 1 < 2 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | k + 3, _ => by
    have ih := add_one_lt_two_pow (k + 2) (by omega)
    have hpow : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
    omega

/-- **Section 6 (lines 563–568)**: Quantitative depth–width trade-off and `O(N_b · n_c)` total
work comparison between Merkle–Damgård (`mdCircuit nodeComp (2 ^ k)`) and Merkle Tree
(`merkleTreeCircuit leafComp nodeComp k`) on `N_b = 2 ^ k` input blocks:
1. **Depth trade-off**: MD has linear depth `2 + 2 ^ k * d_c`, whereas MT has logarithmic depth
   `leafComp.depth + k * d_c + 1`; for `k ≥ 2` (`N_b ≥ 4`) and `leafComp.depth ≤ d_c` (`d_c ≥ 1`),
   MT is strictly shallower than MD.
2. **Width trade-off**: MD has additive width `w_c + (2 ^ k - 1) * dSize`, whereas MT has
   multiplicative width `2 ^ k * w_c`; for `k ≥ 1` (`N_b ≥ 2`) and `dSize < w_c`, MD is strictly
   narrower than MT.
3. **Total work**: MD executes `N_b = 2 ^ k` compression-function calls (`N_b * n_c` compression
   gates), while MT executes `2 ^ k` leaf compressions and `2 ^ k - 1` node compressions
   (`2 * N_b - 1` calls total) and has full layered gate count at most
   `2 * 2 ^ k * max leafComp.gateCount nodeComp.gateCount + dSize = O(N_b · n_c)`. -/
theorem md_vs_mt_tradeoff {dSize : ℕ}
    (leafComp : LayeredThresholdCircuit dSize dSize)
    (nodeComp : LayeredThresholdCircuit (dSize + dSize) dSize)
    (k : ℕ)
    (hd_pos : 1 ≤ nodeComp.depth)
    (hd_le : leafComp.depth ≤ nodeComp.depth)
    (hw_eq : leafComp.width = nodeComp.width)
    (hw_lt : dSize + dSize ≤ nodeComp.width) :
    let md := mdCircuit nodeComp (2 ^ k)
    let mt := merkleTreeCircuit leafComp nodeComp k
    (md.depth = 1 + nodeComp.depth * 2 ^ k + 1) ∧
    (mt.depth = leafComp.depth + k * nodeComp.depth + 1) ∧
    (2 ≤ k → mt.depth < md.depth) ∧
    (md.width = nodeComp.width + (2 ^ k - 1) * dSize) ∧
    (mt.width = 2 ^ k * nodeComp.width) ∧
    (1 ≤ k → dSize < nodeComp.width → md.width < mt.width) ∧
    (mt.gateCount ≤ 2 * 2 ^ k * max leafComp.gateCount nodeComp.gateCount + dSize) := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  refine ⟨depth_mdCircuit nodeComp (2 ^ k), depth_merkleTreeCircuit leafComp nodeComp k, ?_,
    width_mdCircuit nodeComp hpow hd_pos hw_lt, ?_, ?_, ?_⟩
  · intro hk
    rw [depth_merkleTreeCircuit, depth_mdCircuit]
    have hlt := add_one_lt_two_pow k hk
    have hmul : (k + 1) * nodeComp.depth < 2 ^ k * nodeComp.depth :=
      Nat.mul_lt_mul_of_pos_right hlt hd_pos
    nlinarith
  · rw [width_merkleTreeCircuit leafComp nodeComp k (by omega) (by omega), hw_eq]
  · intro hk hdw
    rw [width_mdCircuit nodeComp hpow hd_pos hw_lt,
      width_merkleTreeCircuit leafComp nodeComp k (by omega) (by omega), hw_eq]
    have h2 : 2 ≤ 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      simpa using this
    have hmul : (2 ^ k - 1) * dSize < (2 ^ k - 1) * nodeComp.width :=
      Nat.mul_lt_mul_of_pos_left hdw (by omega)
    have hsplit : 2 ^ k * nodeComp.width = nodeComp.width + (2 ^ k - 1) * nodeComp.width := by
      cases h2k : 2 ^ k with
      | zero => omega
      | succ m => simp [Nat.add_mul, Nat.add_comm]
    omega
  · rw [gateCount_merkleTreeCircuit]
    set g := max leafComp.gateCount nodeComp.gateCount
    have hg1 : leafComp.gateCount ≤ g := le_max_left _ _
    have hg2 : nodeComp.gateCount ≤ g := le_max_right _ _
    have h1 : 2 ^ k * leafComp.gateCount ≤ 2 ^ k * g := Nat.mul_le_mul_left _ hg1
    have h2 : (2 ^ k - 1) * nodeComp.gateCount ≤ 2 ^ k * g :=
      le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.mul_le_mul_left _ hg2)
    have h2mul : 2 * 2 ^ k * g = 2 ^ k * g + 2 ^ k * g := by ring
    omega

/-- Specialized Section 6 trade-off for the paper's toy Keccak MD and MT circuits on
`N_b = 2 ^ k` blocks (`k ≥ 2`): `mtKeccakCircuit` is strictly shallower (`O(nRounds · log N_b)`
vs. `O(nRounds · N_b)`), while `mdKeccakCircuit` is strictly narrower
(`11 · 25w + (N_b - 1) · nSize` vs. `N_b · 11 · 25w`). -/
theorem md_vs_mt_keccak_tradeoff (l nSize k nRounds : ℕ)
    (hnSize : nSize ≤ keccakStateBits l) (hn : 1 ≤ nRounds) (hk : 2 ≤ k) :
    (mtKeccakCircuit l nSize nSize k nRounds hnSize).depth <
      (mdKeccakCircuit l nSize (2 ^ k) nRounds hnSize).depth ∧
    (mdKeccakCircuit l nSize (2 ^ k) nRounds hnSize).width <
      (mtKeccakCircuit l nSize nSize k nRounds hnSize).width := by
  have hwL := width_mtKeccakLeafCircuit l nSize nSize nRounds hnSize hn
  have hwN := width_mdKeccakCompressionCircuit l nSize nRounds hnSize hn
  have h := md_vs_mt_tradeoff
    (mtKeccakLeafCircuit l nSize nSize nRounds hnSize)
    (mdKeccakCompressionCircuit l nSize nRounds hnSize)
    k (by simp; omega) (by simp) (by rw [hwL, hwN]) (by rw [hwN]; omega)
  refine ⟨h.2.2.1 hk, h.2.2.2.2.2.1 (by omega) ?_⟩
  rw [hwN]
  have hpos : 0 < keccakStateBits l := keccakStateBits_pos l
  omega

end Papers.arxiv_2606_29389
