module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "Negative
   Avoiding Sequences", arXiv:2603.25286, https://arxiv.org/abs/2603.25286. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25286.Correspondence

/-!
# The Lempel Homomorphism, Period Upper Bound, and Pair-Selecting Sequences

This module formalizes Sections 3.4, 4, and 8 of Mitchell and Wild, *Negative Avoiding Sequences*
(`arXiv:2603.25286`):

1. **The Lempel homomorphism $D$ (`lempelMap`, `lempelLift`, `lempelPreimage`)**:
   - $D : \mathbb{Z}_k^{m+1} \to \mathbb{Z}_k^m$ defined by $D(\mathbf{a})_i = a_{i+1} - a_i$,
     together with its explicit right inverse `lempelLift x₀ b` ($a_i = x_0 + \sum_{j < i} b_j$).
   - **Lemma 3.3 (`ncard_lempelMap_preimage`)**: $|D^{-1}(\mathbf{b})| = k$ for every
     $\mathbf{b} \in \mathbb{Z}_k^m$.
   - **Lemma 3.4 (`edgeCount_lempelPreimage`, `isAntinegative_lempelPreimage`,
     `isBalanced_lempelPreimage`)**: for an antinegative subgraph $T$ of $B_k(m)$, its preimage
     $D^{-1}(T)$ in $B_k(m+1)$ has $k|E(T)|$ edges, is antinegative, preserves vertex in-degrees
     and out-degrees (`lempelPreimage_inDegree`, `lempelPreimage_outDegree`), and is balanced
     whenever $T$ is balanced.
   - Directed step and path lifting (`exists_lempelPreimage_adj_of_adj`,
     `exists_lempelPreimage_reflTransGen_of_reflTransGen`).
2. **Self-negative tuples, the period upper bound, and small examples (Section 4)**:
   - Exact count of self-negative $n$-tuples (`ncard_selfNegativeSet`: $1$ if $k$ is odd, $2^n$
     if $k$ is even).
   - **Theorem 4.1 (`period_le_nasBound`)**: every $\mathcal{NAS}_k(n)$ ($k \ge 3$, $n \ge 2$) of
     period $m$ satisfies $m \le \mathrm{nasBound}(k, n)$.
   - Decidability bridge `isNAS_listCycleSeq_iff` and **Example 4.1** (`isMaximalNAS_example_3_2`,
     `isMaximalNAS_example_4_2`, `isMaximalNAS_example_3_3`).
3. **Pair-selecting sequences (Section 8)**:
   - `IsPairSelectingSeq`, reversal (`tupleReverseEquiv`), and the general period upper bound
     `period_le_pairSelectingBound`.

## Main declarations

- `Papers.«arxiv-2603.25286».lempelMap`, `Papers.«arxiv-2603.25286».lempelLift`,
  `Papers.«arxiv-2603.25286».ncard_lempelMap_preimage`, `Papers.«arxiv-2603.25286».lempelPreimage`
- `Papers.«arxiv-2603.25286».edgeCount_lempelPreimage`,
  `Papers.«arxiv-2603.25286».isAntinegative_lempelPreimage`,
  `Papers.«arxiv-2603.25286».isBalanced_lempelPreimage`
- `Papers.«arxiv-2603.25286».selfNegativeSet`, `Papers.«arxiv-2603.25286».ncard_selfNegativeSet`,
  `Papers.«arxiv-2603.25286».period_le_nasBound`
- `Papers.«arxiv-2603.25286».isNAS_listCycleSeq_iff`,
  `Papers.«arxiv-2603.25286».isMaximalNAS_example_3_2`,
  `Papers.«arxiv-2603.25286».isMaximalNAS_example_4_2`,
  `Papers.«arxiv-2603.25286».isMaximalNAS_example_3_3`
- `Papers.«arxiv-2603.25286».IsPairSelectingSeq`,
  `Papers.«arxiv-2603.25286».period_le_pairSelectingBound`

## Source correspondence

- `NAS_combined_260423_w_bbl.tex`:
  - Definition 3.5 (`\label{Lempel}`): `lempelMap`, `lempelLift`, `lempelPreimage`.
  - Lemma 3.3 (`\label{lempel inverse size}`): `ncard_lempelMap_preimage`.
  - Lemma 3.4 (`\label{lemma:Lempel_antisymmetry}`): `edgeCount_lempelPreimage`,
    `isAntinegative_lempelPreimage`, `lempelPreimage_inDegree`, `lempelPreimage_outDegree`,
    `isBalanced_lempelPreimage`.
  - Theorem 4.1 (`\label{theorem:NAS_bound}`): `ncard_selfNegativeSet`, `period_le_nasBound`.
  - Example 4.1 (`\label{example:small_examples}`): `isMaximalNAS_example_3_2`,
    `isMaximalNAS_example_4_2`, `isMaximalNAS_example_3_3`.
  - Section 8 (`\section{Conclusions and open questions}`): `IsPairSelectingSeq`,
    `tupleReverseEquiv`, `isNAS_iff_isPairSelectingSeq_neg`, `period_le_pairSelectingBound`.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2603_25286

section LempelHomomorphism

/-- The Lempel homomorphism `D : (Fin (m + 1) → ZMod k) → (Fin m → ZMod k)`, sending
`(a_0, a_1, ..., a_m)` to `(a_1 - a_0, a_2 - a_1, ..., a_m - a_{m-1})`. -/
def lempelMap {k m : ℕ} (a : Fin (m + 1) → ZMod k) : Fin m → ZMod k :=
  fun i ↦ a i.succ - a i.castSucc

/-- Definitional unfolding of `lempelMap`. -/
lemma lempelMap_def {k m : ℕ} (a : Fin (m + 1) → ZMod k) :
    lempelMap a = fun i ↦ a i.succ - a i.castSucc := rfl

@[simp, grind =]
theorem lempelMap_apply {k m : ℕ} (a : Fin (m + 1) → ZMod k) (i : Fin m) :
    lempelMap a i = a i.succ - a i.castSucc := rfl

@[simp]
theorem lempelMap_neg {k m : ℕ} (a : Fin (m + 1) → ZMod k) :
    lempelMap (-a) = -lempelMap a := by
  ext i
  simp only [lempelMap_apply, Pi.neg_apply]
  abel

@[simp]
theorem lempelMap_add {k m : ℕ} (a₁ a₂ : Fin (m + 1) → ZMod k) :
    lempelMap (a₁ + a₂) = lempelMap a₁ + lempelMap a₂ := by
  ext i
  simp only [lempelMap_apply, Pi.add_apply]
  abel

@[simp]
theorem lempelMap_const {k m : ℕ} (c : ZMod k) :
    lempelMap (fun _ : Fin (m + 1) ↦ c) = 0 := by
  ext i
  simp [lempelMap_apply]

/-- Cumulative-sum lift `lempelLift x₀ b : Fin (m + 1) → ZMod k`, the unique preimage of `b`
under `lempelMap` whose `0`-th coordinate equals `x₀`. -/
def lempelLift {k m : ℕ} (x₀ : ZMod k) (b : Fin m → ZMod k) : Fin (m + 1) → ZMod k :=
  fun i ↦ x₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), b j

/-- Definitional unfolding of `lempelLift`. -/
lemma lempelLift_def {k m : ℕ} (x₀ : ZMod k) (b : Fin m → ZMod k) :
    lempelLift x₀ b = fun i ↦ x₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), b j := rfl

@[simp]
theorem lempelLift_zero {k m : ℕ} (x₀ : ZMod k) (b : Fin m → ZMod k) :
    lempelLift x₀ b 0 = x₀ := by
  simp [lempelLift]

theorem lempelLift_succ {k m : ℕ} (x₀ : ZMod k) (b : Fin m → ZMod k) (i : Fin m) :
    lempelLift x₀ b i.succ = lempelLift x₀ b i.castSucc + b i := by
  have hins : Finset.univ.filter (fun j : Fin m ↦ j.1 < i.succ.1) =
      insert i (Finset.univ.filter (fun j : Fin m ↦ j.1 < i.castSucc.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.castSucc.1) := by
    simp
  simp only [lempelLift, hins, Finset.sum_insert hnotmem]
  abel

@[simp]
theorem lempelMap_lempelLift {k m : ℕ} (x₀ : ZMod k) (b : Fin m → ZMod k) :
    lempelMap (lempelLift x₀ b) = b := by
  ext i
  rw [lempelMap_apply, lempelLift_succ, add_sub_cancel_left]

@[simp]
theorem lempelLift_lempelMap {k m : ℕ} (a : Fin (m + 1) → ZMod k) :
    lempelLift (a 0) (lempelMap a) = a := by
  ext ⟨i, hi⟩
  induction i with
  | zero => exact lempelLift_zero (a 0) (lempelMap a)
  | succ i ih =>
    have hsucc : (⟨i + 1, hi⟩ : Fin (m + 1)) = (⟨i, by omega⟩ : Fin m).succ := rfl
    have hcast : (⟨i, by omega⟩ : Fin (m + 1)) = (⟨i, by omega⟩ : Fin m).castSucc := rfl
    rw [hsucc, lempelLift_succ, ← hcast, ih (by omega), lempelMap_apply, ← hcast, ← hsucc,
      add_sub_cancel]

theorem lempelMap_eq_iff {k m : ℕ} (a : Fin (m + 1) → ZMod k) (b : Fin m → ZMod k) :
    lempelMap a = b ↔ a = lempelLift (a 0) b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, lempelLift_lempelMap]
  · rw [h, lempelMap_lempelLift]

theorem lempelLift_inj_left {k m : ℕ} {x₁ x₂ : ZMod k} {b : Fin m → ZMod k} :
    lempelLift x₁ b = lempelLift x₂ b ↔ x₁ = x₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h0 := congrFun h 0
  simpa only [lempelLift_zero] using h0

theorem lempelMap_surjective (k m : ℕ) : Function.Surjective (@lempelMap k m) :=
  fun b ↦ ⟨lempelLift 0 b, lempelMap_lempelLift 0 b⟩

/-- Every `m`-tuple `b : Fin m → ZMod k` (`[NeZero k]`) has exactly `k` preimages under
`lempelMap` in `Fin (m + 1) → ZMod k`. -/
theorem ncard_lempelMap_preimage {k m : ℕ} [NeZero k] (b : Fin m → ZMod k) :
    { a : Fin (m + 1) → ZMod k | lempelMap a = b }.ncard = k := by
  have hrange : { a : Fin (m + 1) → ZMod k | lempelMap a = b } =
      Set.range (fun x₀ : ZMod k ↦ lempelLift x₀ b) := by
    ext a
    simp only [Set.mem_range, lempelMap_eq_iff]
    exact ⟨fun h ↦ ⟨a 0, h.symm⟩, fun ⟨x₀, hx⟩ ↦ by subst hx; simp⟩
  have hinj : Function.Injective (fun x₀ : ZMod k ↦ lempelLift x₀ b) :=
    fun _ _ h ↦ lempelLift_inj_left.mp h
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, ZMod.card]

theorem lempelMap_edgeSrc {k m : ℕ} (e : Fin (m + 1 + 1) → ZMod k) :
    lempelMap (edgeSrc e) = edgeSrc (lempelMap e) := rfl

theorem lempelMap_edgeTgt {k m : ℕ} (e : Fin (m + 1 + 1) → ZMod k) :
    lempelMap (edgeTgt e) = edgeTgt (lempelMap e) := rfl

/-- `lempelMap` is a directed graph homomorphism from `B_k(m + 1)` to `B_k(m)` for `1 ≤ m`. -/
theorem lempelMap_adj {k m : ℕ} (hm : 1 ≤ m) {x y : Fin (m + 1) → ZMod k}
    (hadj : (deBruijnDigraphZMod k (m + 1)).Adj x y) :
    (deBruijnDigraphZMod k m).Adj (lempelMap x) (lempelMap y) := by
  rw [deBruijnDigraphZMod_adj_iff (by omega)] at hadj
  rw [deBruijnDigraphZMod_adj_iff hm]
  intro i hi
  simp only [lempelMap_apply, Fin.succ_mk, Fin.castSucc_mk]
  rw [hadj i (by omega), hadj (i + 1) (by omega)]

/-- The inverse image `D⁻¹(T)` of a subdigraph `T` of `B_k(m)` as a subdigraph of `B_k(m + 1)`. -/
def lempelPreimage {k m : ℕ} (T : (deBruijnDigraphZMod k m).Subgraph) :
    (deBruijnDigraphZMod k (m + 1)).Subgraph where
  verts := { x | lempelMap x ∈ T.verts }
  Adj x y := (deBruijnDigraphZMod k (m + 1)).Adj x y ∧ T.Adj (lempelMap x) (lempelMap y)
  adj_sub h := h.1
  head_vert h := T.head_vert h.2
  tail_vert h := T.tail_vert h.2

@[simp]
theorem lempelPreimage_adj_iff {k m : ℕ} (T : (deBruijnDigraphZMod k m).Subgraph)
    (x y : Fin (m + 1) → ZMod k) :
    (lempelPreimage T).Adj x y ↔
      (deBruijnDigraphZMod k (m + 1)).Adj x y ∧ T.Adj (lempelMap x) (lempelMap y) := Iff.rfl

/-- For `1 ≤ m`, the edge labels of `D⁻¹(T)` are precisely `lempelMap ⁻¹' (edgeSetOf T)`. -/
@[simp]
theorem edgeSetOf_lempelPreimage {k m : ℕ} (hm : 1 ≤ m)
    (T : (deBruijnDigraphZMod k m).Subgraph) :
    edgeSetOf (lempelPreimage T) = lempelMap ⁻¹' edgeSetOf T := by
  ext e
  simp only [mem_edgeSetOf_iff, lempelPreimage_adj_iff, Set.mem_preimage, lempelMap_edgeSrc,
    lempelMap_edgeTgt]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨deBruijnDigraphZMod_adj_edgeSrc_edgeTgt (by omega) e, h⟩⟩

/-- Explicit next vertex in `B_k(m + 1)` lifting a step `lempelMap x → w` in `B_k(m)`. -/
def lempelStepTarget {k m : ℕ} (hm : 1 ≤ m) (x : Fin (m + 1) → ZMod k) (w : Fin m → ZMod k) :
    Fin (m + 1) → ZMod k :=
  Fin.snoc (Fin.tail x) (x (Fin.last m) + w ⟨m - 1, by omega⟩)

theorem deBruijnDigraphZMod_adj_lempelStepTarget {k m : ℕ} (hm : 1 ≤ m)
    (x : Fin (m + 1) → ZMod k) (w : Fin m → ZMod k) :
    (deBruijnDigraphZMod k (m + 1)).Adj x (lempelStepTarget hm x w) := by
  rw [deBruijnDigraphZMod_adj_iff (by omega)]
  intro i hi
  have hcast : (⟨i, by omega⟩ : Fin (m + 1)) = (⟨i, Nat.lt_of_succ_lt_succ hi⟩ : Fin m).castSucc :=
    rfl
  simp only [lempelStepTarget, hcast, Fin.snoc_castSucc]
  rfl

theorem lempelMap_lempelStepTarget {k m : ℕ} (hm : 1 ≤ m) {x : Fin (m + 1) → ZMod k}
    {w : Fin m → ZMod k} (hadj : (deBruijnDigraphZMod k m).Adj (lempelMap x) w) :
    lempelMap (lempelStepTarget hm x w) = w := by
  rw [deBruijnDigraphZMod_adj_iff hm] at hadj
  ext ⟨i, hi⟩
  rw [lempelMap_apply]
  by_cases hlt : i + 1 < m
  · have hsucc : (⟨i, hi⟩ : Fin m).succ = (⟨i + 1, hlt⟩ : Fin m).castSucc := rfl
    simp only [lempelStepTarget, hsucc, Fin.snoc_castSucc]
    change (Fin.tail x) ⟨i + 1, hlt⟩ - (Fin.tail x) ⟨i, hi⟩ = w ⟨i, hi⟩
    have hstep := hadj i hlt
    simp only [lempelMap_apply, Fin.succ_mk, Fin.castSucc_mk] at hstep
    exact hstep.symm
  · have him : i = m - 1 := by omega
    subst him
    have hsucc : (⟨m - 1, hi⟩ : Fin m).succ = Fin.last m := by
      ext; simp only [Fin.val_succ, Fin.val_last]; omega
    simp only [lempelStepTarget, hsucc, Fin.snoc_last]
    rw [Fin.snoc_castSucc]
    have htail : Fin.tail x ⟨m - 1, hi⟩ = x (Fin.last m) := by
      dsimp only [Fin.tail]
      congr 1
    rw [htail, add_sub_cancel_left]

/-- **Directed step lifting**: every edge `lempelMap x → w` in `T` lifts to a directed edge
`x → y` in `D⁻¹(T)` with `lempelMap y = w`. -/
theorem exists_lempelPreimage_adj_of_adj {k m : ℕ} (hm : 1 ≤ m)
    {T : (deBruijnDigraphZMod k m).Subgraph} {x : Fin (m + 1) → ZMod k} {w : Fin m → ZMod k}
    (hadj : T.Adj (lempelMap x) w) :
    ∃ y : Fin (m + 1) → ZMod k, (lempelPreimage T).Adj x y ∧ lempelMap y = w := by
  refine ⟨lempelStepTarget hm x w, ?_, lempelMap_lempelStepTarget hm (T.adj_sub hadj)⟩
  refine ⟨deBruijnDigraphZMod_adj_lempelStepTarget hm x w, ?_⟩
  rwa [lempelMap_lempelStepTarget hm (T.adj_sub hadj)]

/-- **Directed path lifting**: every directed walk `lempelMap x →* w` in `T` lifts to a directed
walk `x →* y` in `D⁻¹(T)` with `lempelMap y = w`. -/
theorem exists_lempelPreimage_reflTransGen_of_reflTransGen {k m : ℕ} (hm : 1 ≤ m)
    {T : (deBruijnDigraphZMod k m).Subgraph} {x : Fin (m + 1) → ZMod k} {w : Fin m → ZMod k}
    (hwalk : Relation.ReflTransGen T.Adj (lempelMap x) w) :
    ∃ y : Fin (m + 1) → ZMod k,
      Relation.ReflTransGen (lempelPreimage T).Adj x y ∧ lempelMap y = w := by
  induction hwalk with
  | refl => exact ⟨x, .refl, rfl⟩
  | @tail u v _ huv ih =>
    obtain ⟨y, hxy, rfl⟩ := ih
    obtain ⟨z, hyz, rfl⟩ := exists_lempelPreimage_adj_of_adj hm huv
    exact ⟨z, hxy.tail hyz, rfl⟩

/-- For `1 ≤ m` and `[NeZero k]`, `|E(D⁻¹(T))| = k · |E(T)|`. -/
theorem edgeCount_lempelPreimage {k m : ℕ} [NeZero k] (hm : 1 ≤ m)
    (T : (deBruijnDigraphZMod k m).Subgraph) :
    edgeCount (lempelPreimage T) = k * edgeCount T := by
  classical
  have hfinT : (edgeSetOf T).Finite := Set.toFinite _
  have hfinP : (edgeSetOf (lempelPreimage T)).Finite := Set.toFinite _
  rw [edgeCount_def, edgeCount_def, ← hfinP.coe_toFinset, ← hfinT.coe_toFinset,
    Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hfiber : ∀ b ∈ hfinT.toFinset,
      #{e ∈ hfinP.toFinset | lempelMap e = b} = k := by
    intro b hb
    rw [hfinT.mem_toFinset] at hb
    rw [← Set.ncard_coe_finset]
    have hset : (↑({e ∈ hfinP.toFinset | lempelMap e = b}) : Set (Fin (m + 1 + 1) → ZMod k)) =
        { a | lempelMap a = b } := by
      ext e
      rw [Finset.mem_coe, Finset.mem_filter, hfinP.mem_toFinset, edgeSetOf_lempelPreimage hm,
        Set.mem_preimage]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hb, h⟩⟩
    rw [hset, ncard_lempelMap_preimage b]
  have hmaps : ∀ e ∈ hfinP.toFinset, lempelMap e ∈ hfinT.toFinset := by
    intro e he
    rw [hfinP.mem_toFinset, edgeSetOf_lempelPreimage hm, Set.mem_preimage] at he
    exact hfinT.mem_toFinset.mpr he
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  simp only [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-- For `1 ≤ m`, if `T` is antinegative in `B_k(m)`, then `D⁻¹(T)` is antinegative in
`B_k(m + 1)`. -/
theorem isAntinegative_lempelPreimage {k m : ℕ} (hm : 1 ≤ m)
    {T : (deBruijnDigraphZMod k m).Subgraph} (hant : IsAntinegative T) :
    IsAntinegative (lempelPreimage T) := by
  rw [isAntinegative_iff_edgeSetOf (by omega), edgeSetOf_lempelPreimage hm]
  intro e he hneg
  simp only [Set.mem_preimage, lempelMap_neg] at he hneg
  exact (isAntinegative_iff_edgeSetOf hm).mp hant _ he hneg

/-- For `1 ≤ m`, the in-degree of `x` in `D⁻¹(T)` equals the in-degree of `D(x)` in `T`. -/
theorem lempelPreimage_inDegree {k m : ℕ} [Fintype (ZMod k)] (hm : 1 ≤ m)
    (T : (deBruijnDigraphZMod k m).Subgraph) (x : Fin (m + 1) → ZMod k) :
    (lempelPreimage T).spanningCoe.inDegree x = T.spanningCoe.inDegree (lempelMap x) := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  refine Finset.card_bij (fun u _ ↦ lempelMap u) (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ h ↦ ?_)
    (fun w hw ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj,
      lempelPreimage_adj_iff] at hu ⊢
    exact hu.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj,
      lempelPreimage_adj_iff] at hu₁ hu₂
    have hadj₁ := (deBruijnDigraphZMod_adj_iff (by omega)).mp hu₁.1
    have hadj₂ := (deBruijnDigraphZMod_adj_iff (by omega)).mp hu₂.1
    ext ⟨j, hj⟩
    cases j with
    | zero =>
      have h0 := congrFun h ⟨0, hm⟩
      simp only [lempelMap_apply, Fin.succ_mk, Fin.castSucc_mk] at h0
      have h1₁ := hadj₁ 0 (by omega)
      have h1₂ := hadj₂ 0 (by omega)
      rw [← h1₁, ← h1₂] at h0
      exact sub_right_inj.mp h0
    | succ r =>
      exact (hadj₁ r hj).symm.trans (hadj₂ r hj)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Digraph.Subgraph.spanningCoe_adj] at hw
    let u : Fin (m + 1) → ZMod k := Fin.cons (x ⟨0, by omega⟩ - w ⟨0, hm⟩) (Fin.init x)
    have hadj_ux : (deBruijnDigraphZMod k (m + 1)).Adj u x := by
      rw [deBruijnDigraphZMod_adj_iff (by omega)]
      intro r hr
      have hsucc : (⟨r + 1, hr⟩ : Fin (m + 1)) = (⟨r, by omega⟩ : Fin m).succ := rfl
      simp only [u, hsucc, Fin.cons_succ]
      rfl
    have hmap_u : lempelMap u = w := by
      have hadj_w := (deBruijnDigraphZMod_adj_iff hm).mp (T.adj_sub hw)
      ext ⟨r, hr⟩
      rw [lempelMap_apply]
      cases r with
      | zero =>
        have h0 : (⟨0, hr⟩ : Fin m).castSucc = (0 : Fin (m + 1)) := rfl
        simp only [u, h0, Fin.cons_succ, Fin.cons_zero]
        change x ⟨0, by omega⟩ - (x ⟨0, by omega⟩ - w ⟨0, hm⟩) = w ⟨0, hm⟩
        exact sub_sub_cancel _ _
      | succ r' =>
        have hc : (⟨r' + 1, hr⟩ : Fin m).castSucc = (⟨r', by omega⟩ : Fin m).succ := rfl
        simp only [u, hc, Fin.cons_succ]
        have hstep := hadj_w r' hr
        simp only [lempelMap_apply, Fin.succ_mk, Fin.castSucc_mk] at hstep
        exact hstep
    refine ⟨u, ?_, hmap_u⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj,
      lempelPreimage_adj_iff]
    exact ⟨hadj_ux, hmap_u ▸ hw⟩

/-- For `1 ≤ m`, the out-degree of `x` in `D⁻¹(T)` equals the out-degree of `D(x)` in `T`. -/
theorem lempelPreimage_outDegree {k m : ℕ} [Fintype (ZMod k)] (hm : 1 ≤ m)
    (T : (deBruijnDigraphZMod k m).Subgraph) (x : Fin (m + 1) → ZMod k) :
    (lempelPreimage T).spanningCoe.outDegree x = T.spanningCoe.outDegree (lempelMap x) := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  refine Finset.card_bij (fun y _ ↦ lempelMap y) (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hu₂ h ↦ ?_)
    (fun w hw ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj,
      lempelPreimage_adj_iff] at hy ⊢
    exact hy.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj,
      lempelPreimage_adj_iff] at hy₁ hu₂
    have hadj₁ := (deBruijnDigraphZMod_adj_iff (by omega)).mp hy₁.1
    have hadj₂ := (deBruijnDigraphZMod_adj_iff (by omega)).mp hu₂.1
    ext ⟨j, hj⟩
    induction j with
    | zero => exact (hadj₁ 0 (by omega)).trans (hadj₂ 0 (by omega)).symm
    | succ r ih =>
      have hr := congrFun h ⟨r, by omega⟩
      simp only [lempelMap_apply, Fin.succ_mk, Fin.castSucc_mk] at hr
      rw [ih (by omega)] at hr
      exact sub_left_inj.mp hr
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Digraph.Subgraph.spanningCoe_adj] at hw
    obtain ⟨y, hy_adj, hy_map⟩ := exists_lempelPreimage_adj_of_adj hm hw
    refine ⟨y, ?_, hy_map⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj]
    exact hy_adj

/-- For `1 ≤ m`, if `T` is balanced in `B_k(m)`, then `D⁻¹(T)` is balanced in `B_k(m + 1)`. -/
theorem isBalanced_lempelPreimage {k m : ℕ} [Fintype (ZMod k)] (hm : 1 ≤ m)
    {T : (deBruijnDigraphZMod k m).Subgraph} (hbal : T.spanningCoe.IsBalanced) :
    (lempelPreimage T).spanningCoe.IsBalanced := by
  intro x
  rw [lempelPreimage_inDegree hm T x, lempelPreimage_outDegree hm T x, hbal (lempelMap x)]

end LempelHomomorphism

section BoundAndPairSelecting

/-- The set of self-negative `n`-tuples `a = -a` in `Fin n → ZMod k`. -/
def selfNegativeSet (k n : ℕ) : Set (Fin n → ZMod k) :=
  { a | IsSelfNegative a }

@[simp]
theorem mem_selfNegativeSet_iff {k n : ℕ} {a : Fin n → ZMod k} :
    a ∈ selfNegativeSet k n ↔ a = -a := Iff.rfl

private lemma eq_neg_iff_of_odd_aux {k : ℕ} [NeZero k] (hk : Odd k) (x : ZMod k) :
    x = -x ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hsum0 : x + x = 0 := by
    nth_rw 2 [h]
    exact add_neg_cancel x
  have hval : (x.val + x.val) % k = 0 := by
    have hv := congrArg ZMod.val hsum0
    rwa [ZMod.val_add, ZMod.val_zero] at hv
  have hlt : x.val < k := ZMod.val_lt x
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hval
  have hq2 : q < 2 := by
    by_contra hge
    have : k * 2 ≤ k * q := Nat.mul_le_mul_left k (by omega)
    omega
  obtain ⟨m, rfl⟩ := hk
  have hq01 : q = 0 ∨ q = 1 := by omega
  have hx0 : x.val = 0 := by
    rcases hq01 with rfl | rfl <;> omega
  exact (ZMod.val_eq_zero x).mp hx0

/-- For odd `k`, the only element `x : ZMod k` with `x = -x` is `0`. -/
theorem eq_neg_iff_of_odd {k : ℕ} (hk : Odd k) (x : ZMod k) : x = -x ↔ x = 0 := by
  have hk_pos : 0 < k := by obtain ⟨m, rfl⟩ := hk; omega
  exact @eq_neg_iff_of_odd_aux k ⟨Nat.pos_iff_ne_zero.mp hk_pos⟩ hk x

private lemma eq_neg_iff_of_even_aux {k : ℕ} [NeZero k] (hk : Even k) (x : ZMod k) :
    x = -x ↔ x = 0 ∨ x = ((k / 2 : ℕ) : ZMod k) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsum0 : x + x = 0 := by
      nth_rw 2 [h]
      exact add_neg_cancel x
    have hval : (x.val + x.val) % k = 0 := by
      have hv := congrArg ZMod.val hsum0
      rwa [ZMod.val_add, ZMod.val_zero] at hv
    have hlt : x.val < k := ZMod.val_lt x
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hval
    have hq2 : q < 2 := by
      by_contra hge
      have : k * 2 ≤ k * q := Nat.mul_le_mul_left k (by omega)
      omega
    obtain ⟨m, rfl⟩ := hk
    have hq01 : q = 0 ∨ q = 1 := by omega
    rcases hq01 with rfl | rfl
    · left
      exact (ZMod.val_eq_zero x).mp (by omega)
    · right
      have hxval : x.val = (m + m) / 2 := by omega
      rw [← ZMod.natCast_zmod_val x, hxval]
  · obtain ⟨m, rfl⟩ := hk
    have hhalf : ((m + m) / 2 : ℕ) = m := by omega
    rcases h with rfl | rfl
    · simp
    · rw [hhalf]
      symm
      apply neg_eq_iff_add_eq_zero.mpr
      rw [← Nat.cast_add, ZMod.natCast_self]

/-- For even `k ≥ 2`, an element `x : ZMod k` satisfies `x = -x` iff `x = 0` or `x = k / 2`. -/
theorem eq_neg_iff_of_even {k : ℕ} (hk2 : 2 ≤ k) (hk : Even k) (x : ZMod k) :
    x = -x ↔ x = 0 ∨ x = ((k / 2 : ℕ) : ZMod k) :=
  @eq_neg_iff_of_even_aux k ⟨by omega⟩ hk x

/-- For odd `k`, the only self-negative `n`-tuple is `0`, so `(selfNegativeSet k n).ncard = 1`. -/
theorem ncard_selfNegativeSet_of_odd {k : ℕ} (hk : Odd k) (n : ℕ) :
    (selfNegativeSet k n).ncard = 1 := by
  have hsingle : selfNegativeSet k n = {0} := by
    ext a
    simp only [mem_selfNegativeSet_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ funext fun i ↦ (eq_neg_iff_of_odd hk (a i)).mp (congrFun h i),
      fun h ↦ by simp [h]⟩
  rw [hsingle, Set.ncard_singleton]

private lemma ncard_selfNegativeSet_of_even_aux {k : ℕ} [NeZero k] (hk3 : 3 ≤ k) (hk : Even k)
    (n : ℕ) :
    (selfNegativeSet k n).ncard = 2 ^ n := by
  classical
  let half : ZMod k := ((k / 2 : ℕ) : ZMod k)
  have hhalf_ne : half ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have hfin : (selfNegativeSet k n).Finite := Set.toFinite _
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  symm
  have hcard_bool : #(Finset.univ : Finset (Fin n → Bool)) = 2 ^ n := by
    simp
  rw [← hcard_bool]
  refine Finset.card_bij (fun (b : Fin n → Bool) _ (i : Fin n) ↦ if b i then half else 0)
    (fun b _ ↦ ?_) (fun b₁ _ b₂ _ h ↦ ?_) (fun a ha ↦ ?_)
  · rw [hfin.mem_toFinset, mem_selfNegativeSet_iff]
    ext i
    by_cases hbi : b i
    · simp only [hbi, ↓reduceIte, Pi.neg_apply]
      exact (eq_neg_iff_of_even_aux hk half).mpr (.inr rfl)
    · simp [hbi]
  · ext i
    have hi := congrFun h i
    cases h1 : b₁ i <;> cases h2 : b₂ i
    · rfl
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hi
      exact False.elim (hhalf_ne hi.symm)
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hi
      exact False.elim (hhalf_ne hi)
    · rfl
  · rw [hfin.mem_toFinset, mem_selfNegativeSet_iff] at ha
    refine ⟨fun i ↦ decide (a i = half), Finset.mem_univ _, ?_⟩
    ext i
    have hai := (eq_neg_iff_of_even_aux hk (a i)).mp (congrFun ha i)
    rcases hai with h0 | hhalf
    · simp [h0, hhalf_ne.symm]
    · dsimp only [half]; simp [hhalf]

/-- For even `k ≥ 3`, there are `2 ^ n` self-negative `n`-tuples in `Fin n → ZMod k`. -/
theorem ncard_selfNegativeSet_of_even {k : ℕ} (hk3 : 3 ≤ k) (hk : Even k) (n : ℕ) :
    (selfNegativeSet k n).ncard = 2 ^ n :=
  @ncard_selfNegativeSet_of_even_aux k ⟨by omega⟩ hk3 hk n

/-- Combined formula for the number of self-negative `n`-tuples when `k ≥ 3`. -/
theorem ncard_selfNegativeSet {k : ℕ} (hk3 : 3 ≤ k) (n : ℕ) :
    (selfNegativeSet k n).ncard = if Odd k then 1 else 2 ^ n := by
  by_cases hodd : Odd k
  · simp [hodd, ncard_selfNegativeSet_of_odd hodd n]
  · have heven : Even k := Nat.not_odd_iff_even.mp hodd
    simp [hodd, ncard_selfNegativeSet_of_even hk3 heven n]

/-- A `k`-ary `n`-window sequence `S` of period `m` is *pair-selecting* for a permutation `p` of
`Fin n → ZMod k` if whenever `a` occurs in `S`, `p a` does not occur in `S`. -/
def IsPairSelectingSeq (k n m : ℕ) (p : Equiv.Perm (Fin n → ZMod k)) (S : ℕ → ZMod k) : Prop :=
  IsWindowSeq k n m S ∧ ∀ i j : ℕ, window S n i ≠ p (window S n j)

/-- Definitional unfolding of `IsPairSelectingSeq`. -/
lemma isPairSelectingSeq_def (k n m : ℕ) (p : Equiv.Perm (Fin n → ZMod k)) (S : ℕ → ZMod k) :
    IsPairSelectingSeq k n m p S =
      (IsWindowSeq k n m S ∧ ∀ i j : ℕ, window S n i ≠ p (window S n j)) := rfl

/-- Reversal `a^R = (a_{n-1}, ..., a_0)` of an `n`-tuple `a : Fin n → ZMod k`. -/
def tupleReverse {k n : ℕ} (a : Fin n → ZMod k) : Fin n → ZMod k :=
  fun i ↦ a i.rev

/-- Reversal as an involutive permutation of `Fin n → ZMod k` (for orientable sequences). -/
def tupleReverseEquiv (k n : ℕ) : Equiv.Perm (Fin n → ZMod k) where
  toFun := tupleReverse
  invFun := tupleReverse
  left_inv a := by ext i; simp [tupleReverse]
  right_inv a := by ext i; simp [tupleReverse]

theorem involutive_tupleReverseEquiv (k n : ℕ) :
    Function.Involutive (tupleReverseEquiv k n) := by
  intro a
  ext i
  simp [tupleReverseEquiv, tupleReverse]

/-- Negative Avoiding Sequences coincide with pair-selecting sequences for `p(a) = -a`. -/
theorem isNAS_iff_isPairSelectingSeq_neg (k n m : ℕ) (S : ℕ → ZMod k) :
    IsNAS k n m S ↔ IsPairSelectingSeq k n m (Equiv.neg (Fin n → ZMod k)) S := Iff.rfl

/-- For any involutive permutation `p` of `Fin n → ZMod k` (`p (p a) = a`), the period `m` of a
pair-selecting sequence for `p` (`[NeZero k]`) satisfies
`m ≤ (k ^ n - { a | p a = a }.ncard) / 2`. -/
theorem period_le_pairSelectingBound {k n m : ℕ} [NeZero k]
    {p : Equiv.Perm (Fin n → ZMod k)} (hp : Function.Involutive p)
    {S : ℕ → ZMod k} (hS : IsPairSelectingSeq k n m p S) :
    m ≤ (k ^ n - { a | p a = a }.ncard) / 2 := by
  classical
  have hm : 0 < m := hS.1.1
  have huniq := hS.1.2.2
  have hinj : Set.InjOn (window S n) (Finset.range m) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    exact Nat.ModEq.eq_of_lt_of_lt (huniq i j hij) hi hj
  let E : Finset (Fin n → ZMod k) := (Finset.range m).image (window S n)
  let pE : Finset (Fin n → ZMod k) := E.image p
  let F : Finset (Fin n → ZMod k) := Finset.univ.filter (fun a ↦ p a = a)
  have hcardE : #E = m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hcardpE : #pE = m := by
    rw [Finset.card_image_of_injective E p.injective, hcardE]
  have hdisj_EpE : Disjoint E pE := by
    rw [Finset.disjoint_left]
    intro x hxE hxpE
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxE
    obtain ⟨y, hyE, hyx⟩ := Finset.mem_image.mp hxpE
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyE
    exact hS.2 i j hyx.symm
  have hdisj_F : Disjoint (E ∪ pE) F := by
    rw [Finset.disjoint_left]
    intro x hx hxF
    rw [Finset.mem_filter] at hxF
    rcases Finset.mem_union.mp hx with hxE | hxpE
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxE
      exact hS.2 i i hxF.2.symm
    · obtain ⟨y, hyE, rfl⟩ := Finset.mem_image.mp hxpE
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyE
      exact hS.2 j j (hxF.2.symm.trans (hp (window S n j))).symm
  have hsub : #(E ∪ pE ∪ F) ≤ k ^ n := by
    simpa [ZMod.card] using Finset.card_le_univ (E ∪ pE ∪ F)
  rw [Finset.card_union_of_disjoint hdisj_F, Finset.card_union_of_disjoint hdisj_EpE,
    hcardE, hcardpE] at hsub
  have hF_ncard : { a : Fin n → ZMod k | p a = a }.ncard = #F := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext a
    simp [F]
  rw [hF_ncard]
  omega

/-- For `k ≥ 3`, if `S` is a `k`-ary Negative Avoiding Sequence of span `n` and period `m`, then
`m ≤ nasBound k n` (`(k ^ n - 1) / 2` for odd `k` and `(k ^ n - 2 ^ n) / 2` for even `k`). -/
theorem period_le_nasBound {k n m : ℕ} (hk : 3 ≤ k)
    {S : ℕ → ZMod k} (hnas : IsNAS k n m S) :
    m ≤ nasBound k n := by
  have hp_inv : Function.Involutive (Equiv.neg (Fin n → ZMod k)) := fun a ↦ neg_neg a
  have hbound := @period_le_pairSelectingBound k n m ⟨by omega⟩
    (Equiv.neg (Fin n → ZMod k)) hp_inv S hnas
  have hfix : { a : Fin n → ZMod k | (Equiv.neg (Fin n → ZMod k)) a = a } =
      selfNegativeSet k n := by
    ext a
    simp only [Set.mem_ofPred_eq, Equiv.neg_apply, mem_selfNegativeSet_iff, eq_comm]
  rw [hfix, ncard_selfNegativeSet hk n] at hbound
  exact hbound

end BoundAndPairSelecting

section SmallExamples

/-- Finite-domain window extraction on `Fin l.length` for a cyclic list `l`. -/
def listWindowFin {k : ℕ} (l : List (ZMod k)) (hm : 0 < l.length) (n : ℕ)
    (i : Fin l.length) : Fin n → ZMod k :=
  fun j ↦ l[(i.1 + j.1) % l.length]'(Nat.mod_lt _ hm)

theorem window_listCycleSeq {k : ℕ} (l : List (ZMod k)) (hm : 0 < l.length) (n t : ℕ) :
    window (listCycleSeq l) n t = listWindowFin l hm n ⟨t % l.length, Nat.mod_lt t hm⟩ := by
  ext j
  have hl : l ≠ [] := List.length_pos_iff_ne_nil.mp hm
  rw [window_apply, listCycleSeq_of_ne_nil hl (t + j.1)]
  simp only [listWindowFin, Nat.mod_add_mod]

/-- Decidable finite characterization of `IsNAS k n l.length (listCycleSeq l)`. -/
theorem isNAS_listCycleSeq_iff {k n : ℕ} (l : List (ZMod k)) (hm : 0 < l.length) :
    IsNAS k n l.length (listCycleSeq l) ↔
      (∀ i j : Fin l.length, listWindowFin l hm n i = listWindowFin l hm n j → i = j) ∧
      (∀ i j : Fin l.length, listWindowFin l hm n i ≠ -listWindowFin l hm n j) := by
  refine ⟨fun hnas ↦ ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩, fun ⟨hinj, hneg⟩ ↦ ?_⟩
  · have hwi : listWindowFin l hm n i = window (listCycleSeq l) n i.1 := by
      rw [window_listCycleSeq l hm n i.1]
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt i.2).symm
    have hwj : listWindowFin l hm n j = window (listCycleSeq l) n j.1 := by
      rw [window_listCycleSeq l hm n j.1]
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt j.2).symm
    rw [hwi, hwj] at hij
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (hnas.1.2.2 i.1 j.1 hij) i.2 j.2)
  · have hwi : listWindowFin l hm n i = window (listCycleSeq l) n i.1 := by
      rw [window_listCycleSeq l hm n i.1]
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt i.2).symm
    have hwj : listWindowFin l hm n j = window (listCycleSeq l) n j.1 := by
      rw [window_listCycleSeq l hm n j.1]
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt j.2).symm
    rw [hwi, hwj] at hij
    exact hnas.2 i.1 j.1 hij
  · refine ⟨⟨hm, periodic_listCycleSeq l, fun s t hst ↦ ?_⟩, fun s t hst ↦ ?_⟩
    · rw [window_listCycleSeq l hm n s, window_listCycleSeq l hm n t] at hst
      exact congrArg Fin.val (hinj _ _ hst)
    · rw [window_listCycleSeq l hm n s, window_listCycleSeq l hm n t] at hst
      exact hneg _ _ hst

/-- `[0, 1, 1, 2]` is a maximal `3`-ary Negative Avoiding Sequence of span `2` and period `4`. -/
theorem isMaximalNAS_example_3_2 :
    IsMaximalNAS 3 2 4 (listCycleSeq [0, 1, 1, 2]) := by
  refine ⟨(isNAS_listCycleSeq_iff [0, 1, 1, 2] (by decide)).mpr ⟨by decide, by decide⟩, ?_⟩
  rw [nasBound_of_odd (by decide)]
  decide

/-- `[1, 3, 0, 1, 2, 1]` is a maximal `4`-ary Negative Avoiding Sequence of span `2` and
period `6`. -/
theorem isMaximalNAS_example_4_2 :
    IsMaximalNAS 4 2 6 (listCycleSeq [1, 3, 0, 1, 2, 1]) := by
  refine ⟨(isNAS_listCycleSeq_iff [1, 3, 0, 1, 2, 1] (by decide)).mpr ⟨by decide, by decide⟩, ?_⟩
  rw [nasBound_of_even (by decide)]
  decide

/-- `[0, 1, 0, 0, 1, 1, 1, 0, 1, 2, 1, 1, 2]` is a maximal `3`-ary Negative Avoiding Sequence of
span `3` and period `13`. -/
theorem isMaximalNAS_example_3_3 :
    IsMaximalNAS 3 3 13 (listCycleSeq [0, 1, 0, 0, 1, 1, 1, 0, 1, 2, 1, 1, 2]) := by
  refine ⟨(isNAS_listCycleSeq_iff [0, 1, 0, 0, 1, 1, 1, 0, 1, 2, 1, 1, 2]
    (by decide)).mpr ⟨by decide, by decide⟩, ?_⟩
  rw [nasBound_of_odd (by decide)]
  decide

end SmallExamples

end Papers.arxiv_2603_25286
