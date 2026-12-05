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

public import Papers.arxiv_2603_25286.OddOrder

/-!
# Lempel Preimage of the Odd-Order Subgraph and Lifted Self-Negative Circuits

Formalization of the first half of Section 7 of Mitchell and Wild, *Negative Avoiding Sequences*
(`arXiv:2603.25286`):

1. **Lempel preimage $D^{-1}(W_k(n - 1))$**:
   structural identification `subgraphOfEdges_preimage_lempelMap` and edge count, antinegativity,
   and Eulerianness of $D^{-1}(W_k(n - 1))$ for $k \ge 3$ and odd $n \ge 3$
   (`edgeCount_lempelPreimage_oddOrderSubgraph`,
   `isAntinegative_lempelPreimage_oddOrderSubgraph`,
   `isEulerianSubgraph_lempelPreimage_oddOrderSubgraph`).
2. **Self-negative subgraph $T_k(n - 1)$ and cumulative-sum lifted circuits $\mathbf{a}_x$**:
   `selfNegSubgraph`, Eulerianness `isEulerianSubgraph_selfNegSubgraph`, canonical Eulerian
   $n$-window sequence `selfNegCircuitSeq` of period `selfNegPeriod k n = δ^n`, zero-period-sum
   identity `sum_selfNegCircuitSeq_eq_zero`, cumulative-sum lifted sequence `liftedSelfNegSeq`,
   and lifted circuit edge sets `liftedSelfNegEdges` partitioning $D^{-1}(E(T_k(n - 1)))$.

## Main declarations

- `subgraphOfEdges_preimage_lempelMap`, `edgeCount_lempelPreimage_oddOrderSubgraph`,
  `isAntinegative_lempelPreimage_oddOrderSubgraph`,
  `isEulerianSubgraph_lempelPreimage_oddOrderSubgraph`
- `selfNegSubgraph`, `selfNegPeriod`, `isEulerianSubgraph_selfNegSubgraph`, `selfNegCircuitSeq`,
  `isWindowSeq_selfNegCircuitSeq`, `edgeGraph_selfNegCircuitSeq`,
  `sum_selfNegCircuitSeq_eq_zero`
- `liftedSelfNegSeq`, `liftedSelfNegEdges`, `periodic_liftedSelfNegSeq`,
  `lempelMap_window_liftedSelfNegSeq`, `isWindowSeq_liftedSelfNegSeq`,
  `liftedSelfNegEdges_eq_edgeSetOf`, `isEulerianSubgraph_liftedSelfNegSubgraph`,
  `ncard_liftedSelfNegEdges`, `liftedSelfNegEdges_of_odd`, `liftedSelfNegEdges_disjoint`,
  `preimage_selfNegativeSet_eq_iUnion_liftedSelfNegEdges`, `neg_image_liftedSelfNegEdges`,
  `exists_shared_vert_liftedSelfNegEdges` (all in `Papers.«arxiv-2603.25286»`)

## Source correspondence (`NAS_combined_260423_w_bbl.tex`)

- Section 7 (`\label{section:maximal_neven}`), Lemma 7.1 (`\label{lemma:Wkn_properties even}`):
  `edgeCount_lempelPreimage_oddOrderSubgraph`, `isAntinegative_lempelPreimage_oddOrderSubgraph`,
  `isEulerianSubgraph_lempelPreimage_oddOrderSubgraph`.
- Section 7, $T_k(n - 1)$ and $D^{-1}(\mathbf{a})$ cumulative-sum circuits $\mathbf{b}_x$:
  `selfNegSubgraph`, `isEulerianSubgraph_selfNegSubgraph`, `selfNegCircuitSeq`,
  `sum_selfNegCircuitSeq_eq_zero`, `liftedSelfNegSeq`, `liftedSelfNegEdges`,
  `preimage_selfNegativeSet_eq_iUnion_liftedSelfNegEdges`, `neg_image_liftedSelfNegEdges`,
  `exists_shared_vert_liftedSelfNegEdges`.
-/

public section

open Finset Function

namespace Papers.arxiv_2603_25286

section LempelPreimageOddOrder

/-- Reachability in an induced subgraph `H₁` transports to reachability in any larger subgraph
`H₂` (`H₁ ≤ H₂`). -/
theorem reachable_coe_of_le {V : Type*} {D : Digraph V} {H₁ H₂ : D.Subgraph} (hle : H₁ ≤ H₂)
    {u v : V} (hu : u ∈ H₁.verts) (hv : v ∈ H₁.verts)
    (hreach : H₁.coe.toSimpleGraphInclusive.Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    H₂.coe.toSimpleGraphInclusive.Reachable ⟨u, hle.1 hu⟩ ⟨v, hle.1 hv⟩ := by
  let f : H₁.coe.toSimpleGraphInclusive →g H₂.coe.toSimpleGraphInclusive :=
    { toFun := fun w ↦ ⟨w.1, hle.1 w.2⟩
      map_rel' := by
        intro a b hadj
        simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
          Digraph.Subgraph.coe_adj] at hadj ⊢
        exact ⟨fun h ↦ hadj.1 (Subtype.ext (congrArg (Subtype.val : H₂.verts → V) h)),
          hadj.2.imp (fun h ↦ hle.2 h) (fun h ↦ hle.2 h)⟩ }
  exact hreach.map f

/-- A directed walk `Relation.ReflTransGen T.Adj u v` between vertices of `T` yields undirected
reachability in `T.coe.toSimpleGraphInclusive`. -/
theorem reachable_coe_of_reflTransGen {V : Type*} {D : Digraph V} (T : D.Subgraph)
    {u v : V} (hu : u ∈ T.verts) (hv : v ∈ T.verts) (hwalk : Relation.ReflTransGen T.Adj u v) :
    T.coe.toSimpleGraphInclusive.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  have hcoe : Relation.ReflTransGen T.coe.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
    induction hwalk with
    | refl => exact .refl
    | @tail a b _ hbc ih => exact (ih (T.head_vert hbc)).tail hbc
  exact Digraph.reflTransGen_imp_reachable hcoe

/-- For `1 ≤ m`, `subgraphOfEdges k (m + 1) (lempelMap ⁻¹' E)` coincides with
`lempelPreimage (subgraphOfEdges k m E)` as a subgraph of `B_k(m + 1)`. -/
theorem subgraphOfEdges_preimage_lempelMap {k m : ℕ} (hm : 1 ≤ m)
    (E : Set (Fin (m + 1) → ZMod k)) :
    subgraphOfEdges k (m + 1) (lempelMap ⁻¹' E) =
      lempelPreimage (subgraphOfEdges k m E) := by
  let G₁ := subgraphOfEdges k (m + 1) (lempelMap ⁻¹' E)
  let T := subgraphOfEdges k m E
  let G₂ := lempelPreimage T
  have hadj_eq : ∀ x y, G₁.Adj x y ↔ G₂.Adj x y := by
    intro x y
    rw [adj_iff_mem_edgeSetOf (by omega), adj_iff_mem_edgeSetOf (by omega),
      edgeSetOf_subgraphOfEdges (by omega), edgeSetOf_lempelPreimage hm,
      edgeSetOf_subgraphOfEdges hm]
  ext x y
  · refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨e, he, rfl | rfl⟩ := hx
      · exact G₂.head_vert ((hadj_eq _ _).mp
          ((subgraphOfEdges_adj_iff (by omega) _ _ _).mpr ⟨e, he, rfl, rfl⟩))
      · exact G₂.tail_vert ((hadj_eq _ _).mp
          ((subgraphOfEdges_adj_iff (by omega) _ _ _).mpr ⟨e, he, rfl, rfl⟩))
    · obtain ⟨b, hb, hsrc | htgt⟩ := hx
      · have hadjT : T.Adj (lempelMap x) (edgeTgt b) :=
          (subgraphOfEdges_adj_iff hm E _ _).mpr ⟨b, hb, hsrc, rfl⟩
        obtain ⟨z, hz, _⟩ := exists_lempelPreimage_adj_of_adj hm hadjT
        exact G₁.head_vert ((hadj_eq x z).mpr hz)
      · let w := edgeSrc b
        have hadjT : T.Adj w (lempelMap x) :=
          (subgraphOfEdges_adj_iff hm E _ _).mpr ⟨b, hb, rfl, htgt⟩
        let u : Fin (m + 1) → ZMod k := Fin.cons (x ⟨0, by omega⟩ - w ⟨0, hm⟩) (Fin.init x)
        have hadj_ux : (deBruijnDigraphZMod k (m + 1)).Adj u x := by
          rw [deBruijnDigraphZMod_adj_iff (by omega)]
          intro r hr
          have hsucc : (⟨r + 1, hr⟩ : Fin (m + 1)) = (⟨r, by omega⟩ : Fin m).succ := rfl
          simp only [u, hsucc, Fin.cons_succ]
          rfl
        have hmap_u : lempelMap u = w := by
          have hadj_w := (deBruijnDigraphZMod_adj_iff hm).mp (T.adj_sub hadjT)
          ext ⟨r, hr⟩
          rw [lempelMap_apply]
          cases r with
          | zero =>
            have h0 : (⟨0, hr⟩ : Fin m).castSucc = (0 : Fin (m + 1)) := rfl
            simp only [u, h0, Fin.cons_succ, Fin.cons_zero]
            exact sub_sub_cancel (x ⟨0, by omega⟩) (w ⟨0, hm⟩)
          | succ r' =>
            have hc : (⟨r' + 1, hr⟩ : Fin m).castSucc = (⟨r', by omega⟩ : Fin m).succ := rfl
            simp only [u, hc, Fin.cons_succ, Fin.init]
            simpa only [lempelMap_apply, Fin.succ_mk, Fin.castSucc_mk] using hadj_w r' hr
        have hadjG₂ : G₂.Adj u x := ⟨hadj_ux, hmap_u ▸ hadjT⟩
        exact G₁.tail_vert ((hadj_eq u x).mpr hadjG₂)
  · exact hadj_eq x y

/-- For `3 ≤ k` and odd `n ≥ 3`, `D⁻¹(W_k(n - 1))` has `(k ^ (n + 1) - k * δ ^ n) / 2` edges,
where `δ = 1` for odd `k` and `δ = 2` for even `k`. -/
theorem edgeCount_lempelPreimage_oddOrderSubgraph {k n : ℕ} (hk : 3 ≤ k) (hn3 : 3 ≤ n)
    (hodd : Odd n) :
    edgeCount (lempelPreimage (oddOrderSubgraph k (n - 1))) =
      (k ^ (n + 1) - k * (if Odd k then 1 else 2 ^ n)) / 2 := by
  have : NeZero k := ⟨by omega⟩
  rw [edgeCount_lempelPreimage (by omega : 1 ≤ n - 1), edgeCount_oddOrderSubgraph hk hn3 hodd,
    nasBound_def]
  have hd_even : ∃ q, k ^ n - (if Odd k then 1 else 2 ^ n) = 2 * q := by
    by_cases hkod : Odd k
    · obtain ⟨q, hq⟩ := hkod.pow (n := n)
      refine ⟨q, ?_⟩
      simp only [hkod, ↓reduceIte, hq]
      omega
    · have hke : Even k := Nat.not_odd_iff_even.mp hkod
      obtain ⟨a, ha⟩ := even_iff_exists_two_mul.mp hke
      have hkn : k ^ n = 2 * (a * k ^ (n - 1)) := by
        calc k ^ n = k * k ^ (n - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
          _ = 2 * (a * k ^ (n - 1)) := by rw [ha]; ring
      have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
      refine ⟨a * k ^ (n - 1) - 2 ^ (n - 1), ?_⟩
      simp only [hkod, ↓reduceIte, hkn, h2n]
      omega
  obtain ⟨q, hq⟩ := hd_even
  have hmul : k ^ (n + 1) - k * (if Odd k then 1 else 2 ^ n) = 2 * (k * q) := by
    rw [pow_succ', ← Nat.mul_sub_left_distrib, hq]
    ring
  rw [hq, hmul, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
    Nat.mul_div_cancel_left _ (by omega : 0 < 2)]

/-- For `3 ≤ k` and odd `n ≥ 3`, `D⁻¹(W_k(n - 1))` is antinegative in `B_k(n)`. -/
theorem isAntinegative_lempelPreimage_oddOrderSubgraph {k n : ℕ} (hk : 3 ≤ k) (hn3 : 3 ≤ n)
    (hodd : Odd n) :
    IsAntinegative (lempelPreimage (oddOrderSubgraph k (n - 1))) :=
  isAntinegative_lempelPreimage (by omega : 1 ≤ n - 1)
    (isAntinegative_oddOrderSubgraph hk hn3 hodd)

/-- For `3 ≤ k` and odd `n ≥ 3`, `D⁻¹(W_k(n - 1))` is an Eulerian subgraph of `B_k(n)`. -/
theorem isEulerianSubgraph_lempelPreimage_oddOrderSubgraph {k n : ℕ} [Fintype (ZMod k)]
    (hk : 3 ≤ k) (hn3 : 3 ≤ n) (hodd : Odd n) :
    IsEulerianSubgraph (lempelPreimage (oddOrderSubgraph k (n - 1))) := by
  refine ⟨isBalanced_lempelPreimage (by omega : 1 ≤ n - 1)
    (isBalanced_oddOrderSubgraph hk hn3 hodd), ?_⟩
  let U := belowHalfSubgraph k (n - 1)
  let W := oddOrderSubgraph k (n - 1)
  have hUW : U ≤ W := belowHalfSubgraph_le_oddOrderSubgraph k (n - 1)
  have hle : lempelPreimage U ≤ lempelPreimage W :=
    ⟨fun _ hv ↦ hUW.1 hv, fun _ _ h ↦ ⟨h.1, hUW.2 h.2⟩⟩
  have hconnU := connected_lempelPreimage_belowHalfSubgraph hk (by omega : 1 ≤ n - 1)
  obtain ⟨⟨r₀, hr₀U⟩⟩ := hconnU.nonempty
  have hr₀W : r₀ ∈ (lempelPreimage W).verts := hle.1 hr₀U
  have honesU : (fun _ : Fin (n - 1) ↦ (1 : ZMod k)) ∈ U.verts :=
    ⟨fun _ ↦ 1, allOnes_mem_belowHalfPseudoWeightSet hk (by omega), .inl (by ext; rfl)⟩
  have hreach_root : ∀ v : (lempelPreimage W).verts,
      (lempelPreimage W).coe.toSimpleGraphInclusive.Reachable v ⟨r₀, hr₀W⟩ := by
    rintro ⟨v, hvW⟩
    have hwalkW := reflTransGen_oddOrderSubgraph_allOnes hk hn3 hodd hvW
    obtain ⟨y, hwalkP, hy_map⟩ :=
      exists_lempelPreimage_reflTransGen_of_reflTransGen (by omega : 1 ≤ n - 1) hwalkW
    have hyU : y ∈ (lempelPreimage U).verts := by
      change lempelMap y ∈ U.verts
      rwa [hy_map]
    have hyW : y ∈ (lempelPreimage W).verts := hle.1 hyU
    exact (reachable_coe_of_reflTransGen (lempelPreimage W) hvW hyW hwalkP).trans
      (reachable_coe_of_le hle hyU hr₀U (hconnU.preconnected ⟨y, hyU⟩ ⟨r₀, hr₀U⟩))
  have : Nonempty (lempelPreimage W).verts := ⟨⟨r₀, hr₀W⟩⟩
  exact SimpleGraph.Connected.mk fun u v ↦ (hreach_root u).trans (hreach_root v).symm

end LempelPreimageOddOrder

section SelfNegSubgraphAndLiftedCircuits

/-- The subgraph `T_k(m)` of `B_k(m)` whose edges correspond to all self-negative `(m + 1)`-tuples
and whose vertices are those incident to such edges. -/
def selfNegSubgraph (k m : ℕ) : (deBruijnDigraphZMod k m).Subgraph :=
  subgraphOfEdges k m (selfNegativeSet k (m + 1))

/-- Definitional unfolding of `selfNegSubgraph`. -/
lemma selfNegSubgraph_def (k m : ℕ) :
    selfNegSubgraph k m = subgraphOfEdges k m (selfNegativeSet k (m + 1)) := by rfl

/-- For `1 ≤ m`, the edge label set of `selfNegSubgraph k m` is `selfNegativeSet k (m + 1)`. -/
@[simp]
theorem edgeSetOf_selfNegSubgraph {k m : ℕ} (hm : 1 ≤ m) :
    edgeSetOf (selfNegSubgraph k m) = selfNegativeSet k (m + 1) :=
  edgeSetOf_subgraphOfEdges hm _

/-- Period `δ^n` (`1` for odd `k`, `2 ^ n` for even `k`) of an Eulerian circuit of
`T_k(n - 1)`. -/
def selfNegPeriod (k n : ℕ) : ℕ :=
  if Odd k then 1 else 2 ^ n

/-- Definitional unfolding of `selfNegPeriod`. -/
lemma selfNegPeriod_def (k n : ℕ) :
    selfNegPeriod k n = if Odd k then 1 else 2 ^ n := by rfl

/-- Evaluation of `selfNegPeriod` for odd `k`. -/
@[simp]
theorem selfNegPeriod_of_odd {k : ℕ} (hk : Odd k) (n : ℕ) : selfNegPeriod k n = 1 := by
  simp [selfNegPeriod, hk]

/-- Evaluation of `selfNegPeriod` for even `k`. -/
@[simp]
theorem selfNegPeriod_of_even {k : ℕ} (hk : Even k) (n : ℕ) : selfNegPeriod k n = 2 ^ n := by
  simp [selfNegPeriod, Nat.not_odd_iff_even.mpr hk]

/-- `selfNegPeriod k n` is always at least `1`. -/
theorem one_le_selfNegPeriod (k n : ℕ) : 1 ≤ selfNegPeriod k n := by
  rw [selfNegPeriod_def]
  split_ifs
  · exact le_rfl
  · exact Nat.one_le_pow n 2 (by omega)

/-- For `3 ≤ k` and `2 ≤ n`, `T_k(n - 1)` has `selfNegPeriod k n` edges. -/
theorem edgeCount_selfNegSubgraph {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    edgeCount (selfNegSubgraph k (n - 1)) = selfNegPeriod k n := by
  rw [edgeCount_def, edgeSetOf_selfNegSubgraph (by omega), show n - 1 + 1 = n by omega,
    ncard_selfNegativeSet hk n, selfNegPeriod_def]

private lemma mem_selfNegativeSet_iff_zero_or_half {k m : ℕ} (hk : 3 ≤ k)
    {a : Fin m → ZMod k} :
    a ∈ selfNegativeSet k m ↔
      ∀ i : Fin m, a i = 0 ∨ (Even k ∧ a i = ((k / 2 : ℕ) : ZMod k)) := by
  rw [mem_selfNegativeSet_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rcases Nat.even_or_odd k with heven | hodd
  · rw [Pi.neg_apply, eq_neg_iff_of_even (by omega) heven]
    exact ⟨fun h ↦ h.imp id (fun h' ↦ ⟨heven, h'⟩), fun h ↦ h.imp id And.right⟩
  · rw [Pi.neg_apply, eq_neg_iff_of_odd hodd]
    exact ⟨fun h ↦ .inl h,
      fun h ↦ h.elim id fun ⟨he, _⟩ ↦ absurd hodd (Nat.not_odd_iff_even.mpr he)⟩

private def shiftZero {k m : ℕ} (v : Fin m → ZMod k) (x : ZMod k) : Fin m → ZMod k :=
  fun i ↦ if hi : i.1 + 1 < m then v ⟨i.1 + 1, hi⟩ else x

private lemma edgeTgt_snoc_eq_shiftZero {k m : ℕ} (hm : 1 ≤ m)
    (v : Fin m → ZMod k) (x : ZMod k) :
    edgeTgt (Fin.snoc v x) = shiftZero v x := by
  ext ⟨j, hj⟩
  by_cases hlt : j + 1 < m
  · have hsucc : (⟨j, hj⟩ : Fin m).succ = (⟨j + 1, hlt⟩ : Fin m).castSucc := rfl
    simp only [edgeTgt_apply, hsucc, Fin.snoc_castSucc, shiftZero, hlt, ↓reduceDIte]
  · have hjm : j = m - 1 := by omega
    subst hjm
    have hsucc : (⟨m - 1, hj⟩ : Fin m).succ = Fin.last m := by
      ext; simp only [Fin.val_succ, Fin.val_last]; omega
    simp only [edgeTgt_apply, hsucc, Fin.snoc_last, shiftZero, hlt, ↓reduceDIte]

/-- For `3 ≤ k` and `2 ≤ n`, the self-negative subgraph `T_k(n - 1)` is an Eulerian subgraph of
`B_k(n - 1)`. -/
theorem isEulerianSubgraph_selfNegSubgraph {k n : ℕ} [Fintype (ZMod k)]
    (hk : 3 ≤ k) (hn : 2 ≤ n) :
    IsEulerianSubgraph (selfNegSubgraph k (n - 1)) := by
  classical
  let m := n - 1
  have hm : 1 ≤ m := by omega
  have hbal : (selfNegSubgraph k m).spanningCoe.IsBalanced := by
    intro v
    rw [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
    refine Finset.card_bij
      (fun u _ ↦ shiftZero v (u ⟨0, hm⟩))
      (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ h ↦ ?_) (fun w hw ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj,
        selfNegSubgraph_def, subgraphOfEdges_adj_iff hm] at hu ⊢
      obtain ⟨e, he, hu_src, hv_tgt⟩ := hu
      refine ⟨Fin.snoc v (u ⟨0, hm⟩), ?_, Fin.init_snoc _ _, edgeTgt_snoc_eq_shiftZero hm v _⟩
      rw [mem_selfNegativeSet_iff_zero_or_half hk] at he ⊢
      intro i
      refine Fin.lastCases ?_ (fun r ↦ ?_) i
      · rw [Fin.snoc_last, ← hu_src]
        exact he ⟨0, by omega⟩
      · rw [Fin.snoc_castSucc, ← hv_tgt]
        exact he r.succ
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj,
        selfNegSubgraph_def, subgraphOfEdges_adj_iff hm] at hu₁ hu₂
      obtain ⟨_, _, hu₁_src, hv₁_tgt⟩ := hu₁
      obtain ⟨_, _, hu₂_src, hv₂_tgt⟩ := hu₂
      ext ⟨j, hj⟩
      cases j with
      | zero =>
        have h0 := congrFun h ⟨m - 1, by omega⟩
        have hnot : ¬ (m - 1 + 1 < m) := by omega
        simpa only [shiftZero, hnot, ↓reduceDIte] using h0
      | succ r =>
        have h1 := congrFun hu₁_src ⟨r + 1, hj⟩
        have h2 := congrFun hu₂_src ⟨r + 1, hj⟩
        have hv1 := congrFun hv₁_tgt ⟨r, by omega⟩
        have hv2 := congrFun hv₂_tgt ⟨r, by omega⟩
        exact h1.symm.trans (hv1.trans (hv2.symm.trans h2))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj,
        selfNegSubgraph_def, subgraphOfEdges_adj_iff hm] at hw
      obtain ⟨e, he, hv_src, hw_tgt⟩ := hw
      let x : ZMod k := w ⟨m - 1, by omega⟩
      let u : Fin m → ZMod k := fun i ↦ if hi : i.1 = 0 then x else v ⟨i.1 - 1, by omega⟩
      have hu0 : u ⟨0, hm⟩ = x := by simp [u]
      have hu_eq : shiftZero v (u ⟨0, hm⟩) = w := by
        rw [hu0]
        ext ⟨j, hj⟩
        by_cases hlt : j + 1 < m
        · simp only [shiftZero, hlt, ↓reduceDIte]
          exact ((deBruijnDigraphZMod_adj_iff hm).mp
            (hv_src ▸ hw_tgt ▸ deBruijnDigraphZMod_adj_edgeSrc_edgeTgt hm e) j hlt).symm
        · have hjm : j = m - 1 := by omega
          subst hjm
          have hnot : ¬ (m - 1 + 1 < m) := by omega
          simp only [shiftZero, hnot, ↓reduceDIte, x]
      refine ⟨u, ?_, hu_eq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj,
        selfNegSubgraph_def, subgraphOfEdges_adj_iff hm]
      refine ⟨Fin.cons x v, ?_, ?_, Fin.tail_cons _ _⟩
      · rw [mem_selfNegativeSet_iff_zero_or_half hk] at he ⊢
        intro i
        refine Fin.cases ?_ (fun r ↦ ?_) i
        · rw [Fin.cons_zero]
          have hwt := congrFun hw_tgt ⟨m - 1, by omega⟩
          have hlast : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := by
            ext; simp only [Fin.val_succ, Fin.val_last]; omega
          dsimp only [x]
          rw [← hwt, edgeTgt_apply, hlast]
          exact he (Fin.last m)
        · rw [Fin.cons_succ, ← hv_src]
          exact he r.castSucc
      · ext ⟨j, hj⟩
        cases j with
        | zero => simp [edgeSrc_apply, u]
        | succ r => rfl
  have h0_mem : (0 : Fin m → ZMod k) ∈ (selfNegSubgraph k m).verts :=
    ⟨0, by simp [mem_selfNegativeSet_iff], .inl (by ext; rfl)⟩
  have hreach : ∀ v ∈ (selfNegSubgraph k m).verts,
      Relation.ReflTransGen (selfNegSubgraph k m).Adj v 0 := by
    intro v hv
    have hv_sn : v ∈ selfNegativeSet k m := by
      obtain ⟨e, he, rfl | rfl⟩ := hv
      · rw [mem_selfNegativeSet_iff, ← edgeSrc_neg]
        exact congrArg edgeSrc he
      · rw [mem_selfNegativeSet_iff, ← edgeTgt_neg]
        exact congrArg edgeTgt he
    have hstep : ∀ (t : ℕ) (w : Fin m → ZMod k), w ∈ selfNegativeSet k m →
        ∃ w' : Fin m → ZMod k,
          Relation.ReflTransGen (selfNegSubgraph k m).Adj w w' ∧
          w' ∈ selfNegativeSet k m ∧
          ∀ (i : ℕ) (hi : m - t ≤ i) (him : i < m), w' ⟨i, him⟩ = 0 := by
      intro t
      induction t with
      | zero => exact fun w hw ↦ ⟨w, .refl, hw, fun _ hi him ↦ by omega⟩
      | succ t ih =>
        intro w hw
        obtain ⟨w₁, hwalk₁, hw₁, htail₁⟩ := ih w hw
        let w₂ := shiftZero w₁ 0
        have he_sn : Fin.snoc w₁ (0 : ZMod k) ∈ selfNegativeSet k (m + 1) := by
          rw [mem_selfNegativeSet_iff_zero_or_half hk] at hw₁ ⊢
          intro i
          exact Fin.lastCases (by simp) (fun r ↦ by simpa using hw₁ r) i
        have hadj : (selfNegSubgraph k m).Adj w₁ w₂ := by
          rw [selfNegSubgraph_def, subgraphOfEdges_adj_iff hm]
          exact ⟨Fin.snoc w₁ 0, he_sn, Fin.init_snoc _ _, edgeTgt_snoc_eq_shiftZero hm w₁ 0⟩
        have hw₂_sn : w₂ ∈ selfNegativeSet k m := by
          dsimp only [w₂]
          rw [← edgeTgt_snoc_eq_shiftZero hm w₁ 0, mem_selfNegativeSet_iff, ← edgeTgt_neg]
          exact congrArg edgeTgt he_sn
        refine ⟨w₂, hwalk₁.tail hadj, hw₂_sn, fun i hi him ↦ ?_⟩
        by_cases hlt : i + 1 < m
        · simp only [w₂, shiftZero, hlt, ↓reduceDIte]
          exact htail₁ (i + 1) (by omega) hlt
        · simp only [w₂, shiftZero, hlt, ↓reduceDIte]
    obtain ⟨w, hwalk, _, hzero⟩ := hstep m v hv_sn
    have hweq : w = 0 := funext fun i ↦ hzero i.1 (by omega) i.2
    exact hweq ▸ hwalk
  exact ⟨hbal, connected_coe_of_forall_reflTransGen (selfNegSubgraph k m) ⟨0, h0_mem⟩ 0 hreach⟩

/-- Canonical Eulerian `n`-window sequence `a` in `T_k(n - 1)` of period `selfNegPeriod k n`
for `3 ≤ k` and `2 ≤ n` (totalized to `0` outside that range). -/
noncomputable def selfNegCircuitSeq (k n : ℕ) : ℕ → ZMod k :=
  if h : 3 ≤ k ∧ 2 ≤ n then
    let _ : NeZero k := ⟨by omega⟩
    (exists_isWindowSeq_of_eulerianSubgraph h.2 (one_le_selfNegPeriod k n)
      (isEulerianSubgraph_selfNegSubgraph h.1 h.2)
      (edgeCount_selfNegSubgraph h.1 h.2)).choose
  else fun _ ↦ 0

/-- Definitional unfolding of `selfNegCircuitSeq`. -/
lemma selfNegCircuitSeq_def (k n : ℕ) :
    selfNegCircuitSeq k n =
      if h : 3 ≤ k ∧ 2 ≤ n then
        let _ : NeZero k := ⟨by omega⟩
        (exists_isWindowSeq_of_eulerianSubgraph h.2 (one_le_selfNegPeriod k n)
          (isEulerianSubgraph_selfNegSubgraph h.1 h.2)
          (edgeCount_selfNegSubgraph h.1 h.2)).choose
      else fun _ ↦ 0 := by rfl

/-- For `3 ≤ k` and `2 ≤ n`, `selfNegCircuitSeq k n` is a `k`-ary `n`-window sequence of period
`selfNegPeriod k n`. -/
theorem isWindowSeq_selfNegCircuitSeq {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    IsWindowSeq k n (selfNegPeriod k n) (selfNegCircuitSeq k n) := by
  have h : 3 ≤ k ∧ 2 ≤ n := ⟨hk, hn⟩
  have : NeZero k := ⟨by omega⟩
  rw [selfNegCircuitSeq_def]
  simp only [h]
  exact (exists_isWindowSeq_of_eulerianSubgraph hn (one_le_selfNegPeriod k n)
    (isEulerianSubgraph_selfNegSubgraph hk hn) (edgeCount_selfNegSubgraph hk hn)).choose_spec.1

/-- For `3 ≤ k` and `2 ≤ n`, the edge-graph of `selfNegCircuitSeq k n` equals
`selfNegSubgraph k (n - 1)`. -/
theorem edgeGraph_selfNegCircuitSeq {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    edgeGraph k n (selfNegPeriod k n) (selfNegCircuitSeq k n) = selfNegSubgraph k (n - 1) := by
  have h : 3 ≤ k ∧ 2 ≤ n := ⟨hk, hn⟩
  have : NeZero k := ⟨by omega⟩
  rw [selfNegCircuitSeq_def]
  simp only [h]
  exact (exists_isWindowSeq_of_eulerianSubgraph hn (one_le_selfNegPeriod k n)
    (isEulerianSubgraph_selfNegSubgraph hk hn) (edgeCount_selfNegSubgraph hk hn)).choose_spec.2

/-- For `3 ≤ k` and `2 ≤ n`, the `n`-windows of `selfNegCircuitSeq k n` over one period exhaust
`selfNegativeSet k n`. -/
theorem setOf_window_selfNegCircuitSeq {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    { window (selfNegCircuitSeq k n) n i | i < selfNegPeriod k n } = selfNegativeSet k n := by
  have hn1 : 1 ≤ n := by omega
  have heq := congrArg edgeSetOf (edgeGraph_selfNegCircuitSeq hk hn)
  rw [edgeSetOf_edgeGraph hn, edgeSetOf_selfNegSubgraph (by omega)] at heq
  ext a
  refine ⟨?_, fun ha ↦ ?_⟩
  · rintro ⟨i, hi, rfl⟩
    have hmem : windowPred hn1 (selfNegCircuitSeq k n) i ∈ selfNegativeSet k (n - 1 + 1) := by
      rw [← heq]
      exact ⟨i, hi, rfl⟩
    rw [mem_selfNegativeSet_iff] at hmem ⊢
    exact (windowPred_eq_neg_iff hn1).mp hmem
  · have hcast : tupleCast (Nat.sub_add_cancel hn1).symm a ∈ selfNegativeSet k (n - 1 + 1) := by
      rw [mem_selfNegativeSet_iff, ← tupleCast_neg]
      exact congrArg _ ha
    rw [← heq] at hcast
    obtain ⟨i, hi, hwin⟩ := hcast
    refine ⟨i, hi, ?_⟩
    exact (tupleCastEquiv k (Nat.sub_add_cancel hn1).symm).injective hwin

/-- Every `n`-window of `selfNegCircuitSeq k n` (`3 ≤ k`, `2 ≤ n`) is self-negative. -/
theorem window_selfNegCircuitSeq_mem {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) (i : ℕ) :
    window (selfNegCircuitSeq k n) n i ∈ selfNegativeSet k n := by
  have hwin := isWindowSeq_selfNegCircuitSeq hk hn
  rw [← window_mod hwin.2.1 n i, ← setOf_window_selfNegCircuitSeq hk hn]
  exact ⟨i % selfNegPeriod k n, Nat.mod_lt i hwin.1, rfl⟩

/-- Every symbol of `selfNegCircuitSeq k n` (`3 ≤ k`, `2 ≤ n`) is self-negative in `ZMod k`. -/
theorem neg_selfNegCircuitSeq {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) (i : ℕ) :
    -selfNegCircuitSeq k n i = selfNegCircuitSeq k n i := by
  have h := congrFun (window_selfNegCircuitSeq_mem hk hn i) ⟨0, by omega⟩
  simpa only [window_apply, Nat.add_zero, Pi.neg_apply] using h.symm

/-- For `3 ≤ k` and `2 ≤ n`, the sum of `selfNegCircuitSeq k n` over one period
`selfNegPeriod k n` vanishes in `ZMod k`. -/
theorem sum_selfNegCircuitSeq_eq_zero {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    ∑ j ∈ Finset.range (selfNegPeriod k n), selfNegCircuitSeq k n j = 0 := by
  classical
  have : NeZero k := ⟨by omega⟩
  rcases Nat.even_or_odd k with heven | hodd
  · have hM : selfNegPeriod k n = 2 ^ n := selfNegPeriod_of_even heven n
    have hwin := isWindowSeq_selfNegCircuitSeq hk hn
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let SN : Finset (Fin n → ZMod k) := (selfNegativeSet k n).toFinset
    have hsum_bij : ∑ j ∈ Finset.range (selfNegPeriod k n), selfNegCircuitSeq k n j =
        ∑ a ∈ SN, a i₀ := by
      refine Finset.sum_bij (fun j _ ↦ window (selfNegCircuitSeq k n) n j)
        (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun a ha ↦ ?_)
        (fun j _ ↦ by simp [i₀, window_apply])
      · rw [Set.mem_toFinset, ← setOf_window_selfNegCircuitSeq hk hn]
        exact ⟨j, Finset.mem_range.mp hj, rfl⟩
      · exact Nat.ModEq.eq_of_lt_of_lt (hwin.2.2 j₁ j₂ h)
          (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂)
      · rw [Set.mem_toFinset, ← setOf_window_selfNegCircuitSeq hk hn] at ha
        obtain ⟨j, hj, rfl⟩ := ha
        exact ⟨j, Finset.mem_range.mpr hj, rfl⟩
    rw [hsum_bij]
    let half : ZMod k := ((k / 2 : ℕ) : ZMod k)
    have hhalf_neg : half = -half := (eq_neg_iff_of_even (by omega) heven half).mpr (.inr rfl)
    have hhalf_add : half + half = 0 := by nth_rw 2 [hhalf_neg]; exact add_neg_cancel half
    have hhalf_ne : half ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      obtain ⟨q, rfl⟩ := heven
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
      omega
    let δ₁ : Fin n → ZMod k := fun r ↦ if r = i₁ then half else 0
    have hδ_neg : δ₁ = -δ₁ := by
      ext r; dsimp only [δ₁, Pi.neg_apply]; split_ifs with hr
      · exact hhalf_neg
      · simp
    have hδ_add : ∀ a : Fin n → ZMod k, a + δ₁ + δ₁ = a := by
      intro a; ext r; dsimp only [δ₁, Pi.add_apply]; split_ifs
      · rw [add_assoc, hhalf_add, add_zero]
      · simp
    let S₀ := SN.filter (fun a ↦ a i₁ = 0)
    let S₁ := SN.filter (fun a ↦ ¬ a i₁ = 0)
    rw [← Finset.sum_filter_add_sum_filter_not SN (fun a ↦ a i₁ = 0)]
    have hS₁ : ∑ a ∈ S₁, a i₀ = ∑ a ∈ S₀, a i₀ := by
      symm
      refine Finset.sum_bij (fun a _ ↦ a + δ₁)
        (fun a ha ↦ ?_) (fun a₁ _ a₂ _ h ↦ add_right_cancel h) (fun b hb ↦ ?_)
        (fun a _ ↦ by simp [δ₁, i₀, i₁])
      · simp only [S₀, S₁, SN, Finset.mem_filter, Set.mem_toFinset,
          mem_selfNegativeSet_iff] at ha ⊢
        refine ⟨?_, ?_⟩
        · rw [neg_add, ← ha.1, ← hδ_neg]
        · simp [δ₁, ha.2, hhalf_ne]
      · simp only [S₁, SN, Finset.mem_filter, Set.mem_toFinset, mem_selfNegativeSet_iff] at hb
        have hb₁ : b i₁ = half :=
          ((eq_neg_iff_of_even (by omega) heven (b i₁)).mp (congrFun hb.1 i₁)).resolve_left hb.2
        refine ⟨b + δ₁, ?_, hδ_add b⟩
        simp only [S₀, SN, Finset.mem_filter, Set.mem_toFinset, mem_selfNegativeSet_iff]
        exact ⟨by rw [neg_add, ← hb.1, ← hδ_neg], by simp [δ₁, hb₁, hhalf_add]⟩
    change (∑ a ∈ S₀, a i₀) + ∑ a ∈ S₁, a i₀ = 0
    rw [hS₁, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    simp only [S₀, SN, Finset.mem_filter, Set.mem_toFinset, mem_selfNegativeSet_iff] at ha
    have ha0 := congrFun ha.1 i₀
    nth_rw 2 [ha0]
    exact add_neg_cancel (a i₀)
  · rw [selfNegPeriod_of_odd hodd, Finset.sum_range_one]
    exact (eq_neg_iff_of_odd hodd _).mp (neg_selfNegCircuitSeq hk hn 0).symm

/-- Cumulative-sum lifted sequence `b_i = x + ∑_{j < i} a_j` in `ZMod k` starting at `x`. -/
noncomputable def liftedSelfNegSeq (k n : ℕ) (x : ZMod k) (i : ℕ) : ZMod k :=
  x + ∑ j ∈ Finset.range i, selfNegCircuitSeq k n j

/-- Definitional unfolding of `liftedSelfNegSeq`. -/
lemma liftedSelfNegSeq_def (k n : ℕ) (x : ZMod k) (i : ℕ) :
    liftedSelfNegSeq k n x i = x + ∑ j ∈ Finset.range i, selfNegCircuitSeq k n j := by rfl

/-- Initial value `liftedSelfNegSeq k n x 0 = x`. -/
@[simp]
theorem liftedSelfNegSeq_zero (k n : ℕ) (x : ZMod k) : liftedSelfNegSeq k n x 0 = x := by
  simp [liftedSelfNegSeq]

/-- Step recurrence `liftedSelfNegSeq k n x (i + 1) = liftedSelfNegSeq k n x i + a_i`. -/
theorem liftedSelfNegSeq_succ (k n : ℕ) (x : ZMod k) (i : ℕ) :
    liftedSelfNegSeq k n x (i + 1) = liftedSelfNegSeq k n x i + selfNegCircuitSeq k n i := by
  simp only [liftedSelfNegSeq, Finset.sum_range_succ, add_assoc]

/-- The edge set `{ window (liftedSelfNegSeq k n x) (n + 1) i | i < selfNegPeriod k n }` of the
cumulative-sum lifted circuit `a_x` in `B_k(n)`. -/
def liftedSelfNegEdges (k n : ℕ) (x : ZMod k) : Set (Fin (n + 1) → ZMod k) :=
  { window (liftedSelfNegSeq k n x) (n + 1) i | i < selfNegPeriod k n }

/-- Definitional unfolding of `liftedSelfNegEdges`. -/
lemma liftedSelfNegEdges_def (k n : ℕ) (x : ZMod k) :
    liftedSelfNegEdges k n x =
      { window (liftedSelfNegSeq k n x) (n + 1) i | i < selfNegPeriod k n } := by rfl

/-- Membership characterization for `liftedSelfNegEdges`. -/
@[simp, grind =]
theorem mem_liftedSelfNegEdges_iff {k n : ℕ} {x : ZMod k} {e : Fin (n + 1) → ZMod k} :
    e ∈ liftedSelfNegEdges k n x ↔
      ∃ i < selfNegPeriod k n, window (liftedSelfNegSeq k n x) (n + 1) i = e := Iff.rfl

/-- For `3 ≤ k` and `2 ≤ n`, `liftedSelfNegSeq k n x` is periodic with period
`selfNegPeriod k n`. -/
theorem periodic_liftedSelfNegSeq {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) (x : ZMod k) :
    Function.Periodic (liftedSelfNegSeq k n x) (selfNegPeriod k n) := by
  have hper := (isWindowSeq_selfNegCircuitSeq hk hn).2.1
  intro i
  induction i with
  | zero =>
    rw [Nat.zero_add, liftedSelfNegSeq_def, sum_selfNegCircuitSeq_eq_zero hk hn, add_zero,
      liftedSelfNegSeq_zero]
  | succ i ih =>
    rw [Nat.succ_add, liftedSelfNegSeq_succ, ih, hper i, ← liftedSelfNegSeq_succ]

/-- Applying `lempelMap` to any `(n + 1)`-window of `liftedSelfNegSeq k n x` recovers the
corresponding `n`-window of `selfNegCircuitSeq k n`. -/
@[simp]
theorem lempelMap_window_liftedSelfNegSeq (k n : ℕ) (x : ZMod k) (i : ℕ) :
    lempelMap (window (liftedSelfNegSeq k n x) (n + 1) i) =
      window (selfNegCircuitSeq k n) n i := by
  ext r
  simp only [lempelMap_apply, window_apply, Fin.val_succ, Fin.val_castSucc, ← Nat.add_assoc,
    liftedSelfNegSeq_succ, add_sub_cancel_left]

/-- For `3 ≤ k` and `2 ≤ n`, `liftedSelfNegSeq k n x` is an `(n + 1)`-window sequence of period
`selfNegPeriod k n`. -/
theorem isWindowSeq_liftedSelfNegSeq {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) (x : ZMod k) :
    IsWindowSeq k (n + 1) (selfNegPeriod k n) (liftedSelfNegSeq k n x) := by
  refine ⟨one_le_selfNegPeriod k n, periodic_liftedSelfNegSeq hk hn x, fun i j hij ↦ ?_⟩
  have hmap := congrArg lempelMap hij
  rw [lempelMap_window_liftedSelfNegSeq, lempelMap_window_liftedSelfNegSeq] at hmap
  exact (isWindowSeq_selfNegCircuitSeq hk hn).2.2 i j hmap

/-- The edge-graph of `liftedSelfNegSeq k n x` coincides with
`subgraphOfEdges k n (liftedSelfNegEdges k n x)`. -/
theorem edgeGraph_liftedSelfNegSeq_eq (k n : ℕ) (x : ZMod k) :
    edgeGraph k (n + 1) (selfNegPeriod k n) (liftedSelfNegSeq k n x) =
      subgraphOfEdges k n (liftedSelfNegEdges k n x) := by
  rw [edgeGraph_of_one_le (Nat.succ_pos n)]
  rfl

/-- For `1 ≤ n`, the edge label set of the edge-graph of `liftedSelfNegSeq k n x` is
`liftedSelfNegEdges k n x`. -/
theorem liftedSelfNegEdges_eq_edgeSetOf {k n : ℕ} (hn : 1 ≤ n) (x : ZMod k) :
    edgeSetOf (edgeGraph k (n + 1) (selfNegPeriod k n) (liftedSelfNegSeq k n x)) =
      liftedSelfNegEdges k n x := by
  rw [edgeGraph_liftedSelfNegSeq_eq, edgeSetOf_subgraphOfEdges hn]

/-- Every `n`-window sequence `S` (`2 ≤ n`) of period `m` has an Eulerian edge-graph `E_n(S)` with
`m` edges. -/
theorem isEulerianSubgraph_edgeGraph_of_isWindowSeq {k n m : ℕ} [Fintype (ZMod k)]
    (hn : 2 ≤ n) {S : ℕ → ZMod k} (hwin : IsWindowSeq k n m S) :
    IsEulerianSubgraph (edgeGraph k n m S) ∧ edgeCount (edgeGraph k n m S) = m := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hnp : 1 ≤ n - 1 := by omega
  obtain ⟨hm, hper, huniq⟩ := hwin
  have hinj : Set.InjOn (windowPred hn1 S) (Finset.range m) := fun i hi j hj hij ↦
    Nat.ModEq.eq_of_lt_of_lt (huniq i j ((windowPred_inj hn1).mp hij))
      (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  have hcard : edgeCount (edgeGraph k n m S) = m := by
    have hfin : (edgeSetOf (edgeGraph k n m S)).Finite := Set.toFinite _
    have htofin : hfin.toFinset = (Finset.range m).image (windowPred hn1 S) := by
      ext e; simp [edgeSetOf_edgeGraph hn]
    rw [edgeCount_def, ← hfin.coe_toFinset, htofin, Set.ncard_coe_finset,
      Finset.card_image_of_injOn hinj, Finset.card_range]
  have hbal : (edgeGraph k n m S).spanningCoe.IsBalanced := by
    intro v
    rw [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
    let Efin : Finset (Fin (n - 1 + 1) → ZMod k) := (edgeSetOf (edgeGraph k n m S)).toFinset
    have hIn : #{u | (edgeGraph k n m S).spanningCoe.Adj u v} =
        #{i ∈ Finset.range m | window S (n - 1) ((i + 1) % m) = v} := by
      symm
      refine Finset.card_bij (fun i _ ↦ window S (n - 1) i)
        (fun i hi ↦ ?_) (fun i hi j hj h ↦ ?_) (fun u hu ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and,
          Digraph.Subgraph.spanningCoe_adj, edgeGraph_of_one_le hn1,
          subgraphOfEdges_adj_iff hnp] at hi ⊢
        exact ⟨windowPred hn1 S i, ⟨i, hi.1, rfl⟩, edgeSrc_windowPred hn S i,
          by rw [edgeTgt_windowPred hn S i, ← window_mod hper, hi.2]⟩
      · simp only [Finset.mem_filter, Finset.mem_range] at hi hj
        have hlbl : edgeLabel hnp (window S (n - 1) i) v =
            edgeLabel hnp (window S (n - 1) j) v := by rw [h]
        have heq_w : windowPred hn1 S i = windowPred hn1 S j := by
          have hi_v : edgeTgt (windowPred hn1 S i) = v := by
            rw [edgeTgt_windowPred hn S i, ← window_mod hper, hi.2]
          have hj_v : edgeTgt (windowPred hn1 S j) = v := by
            rw [edgeTgt_windowPred hn S j, ← window_mod hper, hj.2]
          rw [← edgeLabel_edgeSrc_edgeTgt hnp (windowPred hn1 S i), edgeSrc_windowPred hn S i,
            hi_v, hlbl, ← edgeSrc_windowPred hn S j, ← hj_v, edgeLabel_edgeSrc_edgeTgt]
        exact hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr hi.1))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hj.1)) heq_w
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Digraph.Subgraph.spanningCoe_adj, edgeGraph_of_one_le hn1,
          subgraphOfEdges_adj_iff hnp] at hu
        obtain ⟨_, ⟨i, hi, rfl⟩, rfl, htgt⟩ := hu
        refine ⟨i, ?_, edgeSrc_windowPred hn S i⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨hi, by rw [window_mod hper, ← edgeTgt_windowPred hn S i, htgt]⟩
    have hOut : #{w | (edgeGraph k n m S).spanningCoe.Adj v w} =
        #{i ∈ Finset.range m | window S (n - 1) i = v} := by
      symm
      refine Finset.card_bij (fun i _ ↦ window S (n - 1) (i + 1))
        (fun i hi ↦ ?_) (fun i hi j hj h ↦ ?_) (fun w hw ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and,
          Digraph.Subgraph.spanningCoe_adj, edgeGraph_of_one_le hn1,
          subgraphOfEdges_adj_iff hnp] at hi ⊢
        exact ⟨windowPred hn1 S i, ⟨i, hi.1, rfl⟩, by rw [edgeSrc_windowPred hn S i, hi.2],
          edgeTgt_windowPred hn S i⟩
      · simp only [Finset.mem_filter, Finset.mem_range] at hi hj
        have hlbl : edgeLabel hnp v (window S (n - 1) (i + 1)) =
            edgeLabel hnp v (window S (n - 1) (j + 1)) := by rw [h]
        have heq_w : windowPred hn1 S i = windowPred hn1 S j := by
          rw [← edgeLabel_edgeSrc_edgeTgt hnp (windowPred hn1 S i), edgeSrc_windowPred hn S i,
            hi.2, edgeTgt_windowPred hn S i, hlbl, ← hj.2, ← edgeSrc_windowPred hn S j,
            ← edgeTgt_windowPred hn S j, edgeLabel_edgeSrc_edgeTgt]
        exact hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr hi.1))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hj.1)) heq_w
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Digraph.Subgraph.spanningCoe_adj, edgeGraph_of_one_le hn1,
          subgraphOfEdges_adj_iff hnp] at hw
        obtain ⟨_, ⟨i, hi, rfl⟩, hsrc, rfl⟩ := hw
        refine ⟨i, ?_, (edgeTgt_windowPred hn S i).symm⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨hi, by rw [← edgeSrc_windowPred hn S i, hsrc]⟩
    have hRot : #{i ∈ Finset.range m | window S (n - 1) ((i + 1) % m) = v} =
        #{i ∈ Finset.range m | window S (n - 1) i = v} := by
      refine Finset.card_bij (fun i _ ↦ (i + 1) % m)
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
          exact ⟨Nat.mod_lt _ hm, hi.2⟩)
        (fun i hi j hj h ↦ by
          simp only [Finset.mem_filter, Finset.mem_range] at hi hj
          have h1 : (i + 1 + (m - 1)) % m = i := by
            rw [show i + 1 + (m - 1) = i + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi.1]
          have h2 : (j + 1 + (m - 1)) % m = j := by
            rw [show j + 1 + (m - 1) = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj.1]
          rw [← h1, ← h2, ← Nat.mod_add_mod, h, Nat.mod_add_mod])
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_range] at hj
          have hstep : ((j + m - 1) % m + 1) % m = j := by
            rw [Nat.mod_add_mod, show j + m - 1 + 1 = j + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hj.1]
          exact ⟨(j + m - 1) % m, by simp [Nat.mod_lt _ hm, hstep, hj.2], hstep⟩)
    rw [hIn, hRot, hOut]
  have hwalk_le : ∀ {a b : ℕ}, a ≤ b →
      Relation.ReflTransGen (edgeGraph k n m S).Adj (window S (n - 1) a) (window S (n - 1) b) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact .refl
    | succ d ih =>
      refine (ih (by omega)).tail ?_
      rw [edgeGraph_of_one_le hn1, subgraphOfEdges_adj_iff hnp]
      exact ⟨windowPred hn1 S (a + d), ⟨(a + d) % m, Nat.mod_lt _ hm, windowPred_mod hn1 hper _⟩,
        edgeSrc_windowPred hn S _, edgeTgt_windowPred hn S _⟩
  have hr : window S (n - 1) 0 ∈ (edgeGraph k n m S).verts := by
    rw [edgeGraph_of_one_le hn1]
    exact ⟨windowPred hn1 S 0, ⟨0, hm, rfl⟩, .inl (edgeSrc_windowPred hn S 0)⟩
  have hconn : (edgeGraph k n m S).coe.toSimpleGraphInclusive.Connected := by
    refine connected_coe_of_forall_reflTransGen _ ⟨_, hr⟩ (window S (n - 1) 0) fun v hv ↦ ?_
    rw [edgeGraph_of_one_le hn1] at hv
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl | rfl⟩ := hv
    · rw [edgeSrc_windowPred hn S i, ← window_periodic hper (n - 1) 0, Nat.zero_add]
      exact hwalk_le (by omega)
    · rw [edgeTgt_windowPred hn S i, ← window_periodic hper (n - 1) 0, Nat.zero_add]
      exact hwalk_le (by omega)
  exact ⟨⟨hbal, hconn⟩, hcard⟩

/-- For `3 ≤ k` and `2 ≤ n`, `subgraphOfEdges k n (liftedSelfNegEdges k n x)` is an Eulerian
subgraph of `B_k(n)`. -/
theorem isEulerianSubgraph_liftedSelfNegSubgraph {k n : ℕ} [Fintype (ZMod k)]
    (hk : 3 ≤ k) (hn : 2 ≤ n) (x : ZMod k) :
    IsEulerianSubgraph (subgraphOfEdges k n (liftedSelfNegEdges k n x)) := by
  rw [← edgeGraph_liftedSelfNegSeq_eq]
  exact (isEulerianSubgraph_edgeGraph_of_isWindowSeq (by omega)
    (isWindowSeq_liftedSelfNegSeq hk hn x)).1

/-- For `3 ≤ k` and `2 ≤ n`, `liftedSelfNegEdges k n x` has cardinality `selfNegPeriod k n`. -/
theorem ncard_liftedSelfNegEdges {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) (x : ZMod k) :
    (liftedSelfNegEdges k n x).ncard = selfNegPeriod k n := by
  have : NeZero k := ⟨by omega⟩
  rw [← liftedSelfNegEdges_eq_edgeSetOf (by omega), ← edgeCount_def]
  exact (isEulerianSubgraph_edgeGraph_of_isWindowSeq (by omega)
    (isWindowSeq_liftedSelfNegSeq hk hn x)).2

/-- For odd `k` (`3 ≤ k`, `2 ≤ n`), `liftedSelfNegEdges k n x` consists solely of the constant
`(n + 1)`-tuple `(x, ..., x)`. -/
theorem liftedSelfNegEdges_of_odd {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) (hodd : Odd k)
    (x : ZMod k) :
    liftedSelfNegEdges k n x = { fun _ ↦ x } := by
  have hzero : ∀ j, selfNegCircuitSeq k n j = 0 := fun j ↦
    (eq_neg_iff_of_odd hodd _).mp (neg_selfNegCircuitSeq hk hn j).symm
  ext e
  simp only [mem_liftedSelfNegEdges_iff, selfNegPeriod_of_odd hodd, Nat.lt_one_iff,
    exists_eq_left, Set.mem_singleton_iff]
  have hconst : window (liftedSelfNegSeq k n x) (n + 1) 0 = fun _ ↦ x := by
    ext j
    simp [window_apply, liftedSelfNegSeq_def, hzero]
  rw [hconst, eq_comm]

/-- Distinct starting offsets `x ≠ y` in `ZMod k` yield disjoint lifted edge sets
`liftedSelfNegEdges k n x` and `liftedSelfNegEdges k n y` (`3 ≤ k`, `2 ≤ n`). -/
theorem liftedSelfNegEdges_disjoint {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) {x y : ZMod k}
    (hxy : x ≠ y) :
    Disjoint (liftedSelfNegEdges k n x) (liftedSelfNegEdges k n y) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, heq⟩
  have hmap := congrArg lempelMap heq
  rw [lempelMap_window_liftedSelfNegSeq, lempelMap_window_liftedSelfNegSeq] at hmap
  have hij : i = j := Nat.ModEq.eq_of_lt_of_lt
    ((isWindowSeq_selfNegCircuitSeq hk hn).2.2 i j hmap.symm) hi hj
  subst hij
  have h0 := congrFun heq 0
  simp only [window_apply, Fin.val_zero, Nat.add_zero, liftedSelfNegSeq_def] at h0
  exact hxy (add_right_cancel h0.symm)

/-- For `3 ≤ k` and `2 ≤ n`, the Lempel preimage `D⁻¹(selfNegativeSet k n)` decomposes into the
union `⋃ x : ZMod k, liftedSelfNegEdges k n x`. -/
theorem preimage_selfNegativeSet_eq_iUnion_liftedSelfNegEdges {k n : ℕ} (hk : 3 ≤ k)
    (hn : 2 ≤ n) :
    lempelMap ⁻¹' selfNegativeSet k n = ⋃ x : ZMod k, liftedSelfNegEdges k n x := by
  refine Set.Subset.antisymm (fun e he ↦ ?_) (Set.iUnion_subset fun x _ ↦ ?_)
  · rw [Set.mem_preimage, ← setOf_window_selfNegCircuitSeq hk hn] at he
    obtain ⟨i, hi, hmap⟩ := he
    let c := ∑ j ∈ Finset.range i, selfNegCircuitSeq k n j
    refine Set.mem_iUnion.mpr ⟨e 0 - c, i, hi, ?_⟩
    have h0 : window (liftedSelfNegSeq k n (e 0 - c)) (n + 1) i 0 = e 0 := by
      simp [window_apply, liftedSelfNegSeq_def, c]
    calc window (liftedSelfNegSeq k n (e 0 - c)) (n + 1) i
        = lempelLift (window (liftedSelfNegSeq k n (e 0 - c)) (n + 1) i 0)
            (lempelMap (window (liftedSelfNegSeq k n (e 0 - c)) (n + 1) i)) :=
          (lempelLift_lempelMap _).symm
      _ = lempelLift (e 0) (lempelMap e) := by rw [h0, lempelMap_window_liftedSelfNegSeq, hmap]
      _ = e := lempelLift_lempelMap e
  · rintro ⟨i, _, rfl⟩
    rw [Set.mem_preimage, lempelMap_window_liftedSelfNegSeq]
    exact window_selfNegCircuitSeq_mem hk hn i

/-- Negating every edge of `liftedSelfNegEdges k n x` yields `liftedSelfNegEdges k n (-x)`
(`3 ≤ k`, `2 ≤ n`). -/
theorem neg_image_liftedSelfNegEdges {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) (x : ZMod k) :
    Neg.neg '' liftedSelfNegEdges k n x = liftedSelfNegEdges k n (-x) := by
  have hneg_seq : ∀ i, -liftedSelfNegSeq k n x i = liftedSelfNegSeq k n (-x) i := by
    intro i
    simp only [liftedSelfNegSeq_def, neg_add, ← Finset.sum_neg_distrib,
      neg_selfNegCircuitSeq hk hn]
  ext e
  simp only [Set.mem_image, mem_liftedSelfNegEdges_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    refine ⟨i, hi, ?_⟩
    ext r
    simp [window_apply, hneg_seq]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨window (liftedSelfNegSeq k n x) (n + 1) i, ⟨i, hi, rfl⟩, ?_⟩
    ext r
    simp [window_apply, hneg_seq]

/-- Every lifted self-negative edge set `liftedSelfNegEdges k n x` is disjoint from
`D⁻¹(F_k(n))` (`3 ≤ k`, odd `n ≥ 3`). -/
theorem disjoint_preimage_oddOrderEdges_liftedSelfNegEdges {k n : ℕ} (hk : 3 ≤ k) (hn3 : 3 ≤ n)
    (hodd : Odd n) (x : ZMod k) :
    Disjoint (lempelMap ⁻¹' oddOrderEdges k n) (liftedSelfNegEdges k n x) := by
  rw [Set.disjoint_left]
  rintro e he ⟨i, _, rfl⟩
  rw [Set.mem_preimage, lempelMap_window_liftedSelfNegSeq] at he
  have hsn : window (selfNegCircuitSeq k n) n i = -window (selfNegCircuitSeq k n) n i :=
    window_selfNegCircuitSeq_mem hk (by omega) i
  have hant := (isAntinegative_iff_edgeSetOf (by omega : 1 ≤ n - 1)).mp
    (isAntinegative_oddOrderSubgraph hk hn3 hodd)
  rw [edgeSetOf_oddOrderSubgraph (by omega), show n - 1 + 1 = n by omega] at hant
  exact hant _ he (hsn ▸ he)

/-- For `3 ≤ k` and `2 ≤ n`, every lifted self-negative circuit
`subgraphOfEdges k n (liftedSelfNegEdges k n x)` shares a vertex with
`subgraphOfEdges k n (lempelMap ⁻¹' oddOrderEdges k n)` (whose image under reindexing to
`Fin (n - 1 + 1) → ZMod k` lies in `D⁻¹(W_k(n - 1))`). -/
theorem exists_shared_vert_liftedSelfNegEdges {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    (x : ZMod k) :
    ∃ v : Fin n → ZMod k,
      v ∈ (subgraphOfEdges k n (liftedSelfNegEdges k n x)).verts ∧
      v ∈ (subgraphOfEdges k n (lempelMap ⁻¹' oddOrderEdges k n)).verts ∧
      tupleCast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm v ∈
        (lempelPreimage (oddOrderSubgraph k (n - 1))).verts := by
  have h0_mem : (0 : Fin n → ZMod k) ∈ selfNegativeSet k n := by simp [mem_selfNegativeSet_iff]
  rw [← setOf_window_selfNegCircuitSeq hk hn] at h0_mem
  obtain ⟨i₀, hi₀, hwin0⟩ := h0_mem
  let e := window (liftedSelfNegSeq k n x) (n + 1) i₀
  let v : Fin n → ZMod k := edgeSrc e
  have hv_lift : v ∈ (subgraphOfEdges k n (liftedSelfNegEdges k n x)).verts :=
    ⟨e, ⟨i₀, hi₀, rfl⟩, .inl rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm : 1 ≤ m := by omega
  have hmap_v : lempelMap v = 0 := by
    dsimp only [v, e]
    rw [lempelMap_edgeSrc, lempelMap_window_liftedSelfNegSeq, hwin0]
    ext r
    rfl
  have h0_below : (0 : Fin m → ZMod k) ∈ (belowHalfSubgraph k m).verts :=
    (reflTransGen_belowHalfSubgraph_allOnes_of_le hk hm (by rw [pseudoWeight_zero])).1
  have h0_odd : (0 : Fin m → ZMod k) ∈ (oddOrderSubgraph k m).verts :=
    (belowHalfSubgraph_le_oddOrderSubgraph k m).1 h0_below
  have hv_pre : v ∈ (lempelPreimage (oddOrderSubgraph k m)).verts := by
    change lempelMap v ∈ (oddOrderSubgraph k m).verts
    rwa [hmap_v]
  refine ⟨v, hv_lift, ?_, ?_⟩
  · rw [subgraphOfEdges_preimage_lempelMap hm]
    have hsub_eq : subgraphOfEdges k m (oddOrderEdges k (m + 1)) = oddOrderSubgraph k m := by
      rw [oddOrderSubgraph_def, oddOrderSubgraphOf_def, oddOrderEdges_def]
    rwa [hsub_eq]
  · simpa using hv_pre

end SelfNegSubgraphAndLiftedCircuits

end Papers.arxiv_2603_25286
