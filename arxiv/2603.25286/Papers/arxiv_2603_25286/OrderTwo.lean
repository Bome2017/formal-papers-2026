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

public import Papers.arxiv_2603_25286.PseudoWeight

/-!
# Maximal Negative Avoiding Sequences of Span Two

Formalization of maximal $k$-ary Negative Avoiding Sequences of span $n = 2$ for all $k \ge 3$
(Mitchell and Wild, *Negative Avoiding Sequences*, `arXiv:2603.25286`, Section 6), covering:
- Section 6.1 (odd $k \ge 3$): subgraph $Y_k$, cardinality $(k^2 - 1)/2$, Eulerian and
  antinegative properties, existence of maximal NAS, and explicit $k = 3$ example.
- Section 6.2 (even $k \ge 4$): modified subgraph $U_k'(1)$, balancedness, Eulerian and
  antinegative properties, cardinality $(k^2 - 4)/2$, existence of maximal NAS for all $k \ge 3$,
  and explicit $k = 4$ example.

## Main declarations

- `oddOrderTwoSet`, `oddOrderTwoSubgraph`, `ncard_oddOrderTwoSet`,
  `isEulerianSubgraph_oddOrderTwoSubgraph`, `isAntinegative_oddOrderTwoSubgraph`,
  `exists_maximal_NAS_two_of_odd`, `oddOrderTwoSet_three_eq`, `edgeSetOf_example_3_2`
- `evenOrderTwoRemoveSet`, `evenOrderTwoAddSet`, `evenOrderTwoEdgeSet`, `evenOrderTwoSubgraph`,
  `isAntinegative_evenOrderTwoSubgraph`, `isBalanced_evenOrderTwoSubgraph`,
  `isEulerianSubgraph_evenOrderTwoSubgraph`, `ncard_evenOrderTwoEdgeSet`,
  `edgeCount_evenOrderTwoSubgraph`, `exists_maximal_NAS_two_of_even`, `exists_maximal_NAS_two`
- `belowHalfPseudoWeightSet_four_two_eq`, `evenOrderTwoEdgeSet_four_eq`,
  `isMaximalNAS_example_4_2_alt`, `edgeSetOf_example_4_2_alt`

## Source correspondence (`NAS_combined_260423_w_bbl.tex`)

- Section 6.1, Definition 6.1, Lemma 6.1 (`\label{lemma:construction_n2}`), Theorem 6.2
  (`\label{theorem:maximal_NAS_n2_kodd}`), and Example 6.1 (lines 610–664): `oddOrderTwoSet`,
  `oddOrderTwoSubgraph`, `ncard_oddOrderTwoSet`, `isEulerianSubgraph_oddOrderTwoSubgraph`,
  `isAntinegative_oddOrderTwoSubgraph`, `exists_maximal_NAS_two_of_odd`, `oddOrderTwoSet_three_eq`,
  `edgeSetOf_example_3_2`.
- Section 6.2, Construction 6.1 (`\label{construction_n2_even}`), Lemma 6.3, Theorem 6.4
  (`\label{theorem:maximal_NAS_n2_keven}`), and Example 6.2 (lines 666–705):
  `evenOrderTwoRemoveSet`, `evenOrderTwoAddSet`, `evenOrderTwoEdgeSet`, `evenOrderTwoSubgraph`,
  `isAntinegative_evenOrderTwoSubgraph`, `isEulerianSubgraph_evenOrderTwoSubgraph`,
  `ncard_evenOrderTwoEdgeSet`, `exists_maximal_NAS_two_of_even`, `exists_maximal_NAS_two`,
  `belowHalfPseudoWeightSet_four_two_eq`, `evenOrderTwoEdgeSet_four_eq`,
  `isMaximalNAS_example_4_2_alt`, `edgeSetOf_example_4_2_alt`.
-/

public section

open Finset Function

namespace Papers.arxiv_2603_25286

section OrderOneDigraphHelpers

private lemma fin2_ext {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma vec2_zero {α : Type*} (a b : α) : ![a, b] 0 = a := rfl
private lemma vec2_one {α : Type*} (a b : α) : ![a, b] 1 = b := rfl

private lemma edgeLabel_one_eq {k : ℕ} (x y : Fin 1 → ZMod k) :
    edgeLabel le_rfl x y = ![x 0, y 0] := by
  ext i; fin_cases i
  · exact congrFun (edgeSrc_edgeLabel le_rfl x y) 0
  · exact congrFun (edgeTgt_edgeLabel le_rfl (deBruijnDigraphZMod_one_adj k x y)) 0

private lemma subgraphOfEdges_one_adj_iff {k : ℕ} (E : Set (Fin 2 → ZMod k))
    (x y : Fin 1 → ZMod k) : (subgraphOfEdges k 1 E).Adj x y ↔ ![x 0, y 0] ∈ E := by
  rw [adj_iff_mem_edgeSetOf le_rfl, edgeSetOf_subgraphOfEdges le_rfl,
    edgeLabel_one_eq, and_iff_right (deBruijnDigraphZMod_one_adj k x y)]

private lemma inDegree_subgraphOfEdges_one {k : ℕ} [Fintype (ZMod k)]
    (E : Finset (Fin 2 → ZMod k)) (v : Fin 1 → ZMod k) :
    (subgraphOfEdges k 1 (E : Set (Fin 2 → ZMod k))).spanningCoe.inDegree v =
      #(E.filter (fun e ↦ e 1 = v 0)) := by
  classical
  rw [Digraph.inDegree_eq_card_filter]
  refine Finset.card_bij (fun u _ ↦ ![u 0, v 0])
    (fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj,
        subgraphOfEdges_one_adj_iff, Finset.mem_coe] at hu ⊢; exact ⟨hu, vec2_one _ _⟩)
    (fun _ _ _ _ h ↦ funext fun i ↦ by fin_cases i; exact congrFun h 0)
    (fun e he ↦ by
      rw [Finset.mem_filter] at he
      have heq : ![e 0, v 0] = e := fin2_ext (u := ![e 0, v 0]) rfl he.2.symm
      refine ⟨fun _ ↦ e 0, ?_, heq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj,
        subgraphOfEdges_one_adj_iff, Finset.mem_coe]
      rw [show ![(fun _ : Fin 1 ↦ e 0) 0, v 0] = e from heq]; exact he.1)

private lemma outDegree_subgraphOfEdges_one {k : ℕ} [Fintype (ZMod k)]
    (E : Finset (Fin 2 → ZMod k)) (v : Fin 1 → ZMod k) :
    (subgraphOfEdges k 1 (E : Set (Fin 2 → ZMod k))).spanningCoe.outDegree v =
      #(E.filter (fun e ↦ e 0 = v 0)) := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  refine Finset.card_bij (fun w _ ↦ ![v 0, w 0])
    (fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj,
        subgraphOfEdges_one_adj_iff, Finset.mem_coe] at hw ⊢; exact ⟨hw, vec2_zero _ _⟩)
    (fun _ _ _ _ h ↦ funext fun i ↦ by fin_cases i; exact congrFun h 1)
    (fun e he ↦ by
      rw [Finset.mem_filter] at he; refine ⟨fun _ ↦ e 1, ?_, fin2_ext he.2.symm rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj,
        subgraphOfEdges_one_adj_iff, Finset.mem_coe]
      rw [fin2_ext (u := ![v 0, e 1]) he.2.symm rfl]; exact he.1)

private lemma val_add_val_neg {k : ℕ} [NeZero k] {z : ZMod k} (hz : z ≠ 0) :
    z.val + (-z).val = k := by
  rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h ↦ False.elim (hz h))]
  have := ZMod.val_lt z; omega

private lemma val_pos_of_ne_zero {k : ℕ} {z : ZMod k} (hz : z ≠ 0) : 0 < z.val :=
  Nat.pos_of_ne_zero fun hv ↦ hz ((ZMod.val_eq_zero z).mp hv)

private lemma ne_zero_of_val_pos {k : ℕ} {z : ZMod k} (hz : 0 < z.val) : z ≠ 0 :=
  fun h ↦ by rw [h, ZMod.val_zero] at hz; omega

private lemma val_one_of_two_le {k : ℕ} (hk : 2 ≤ k) : (1 : ZMod k).val = 1 := by
  rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma val_half_of_four_le {k : ℕ} (hk : 4 ≤ k) : ((k / 2 : ℕ) : ZMod k).val = k / 2 := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma zmod_natCast_injOn {k a b : ℕ} (ha : a < k) (hb : b < k)
    (h : (a : ZMod k) = (b : ZMod k)) : a = b := by
  have : NeZero k := ⟨by omega⟩; have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv

private lemma card_filter_congr {α : Type*} (S : Finset α) {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ a, p a ↔ q a) : #(S.filter p) = #(S.filter q) :=
  congrArg Finset.card (Finset.filter_congr fun a _ ↦ h a)

end OrderOneDigraphHelpers

section OddOrderTwo

/-- The set `Y_k` of `k`-ary `2`-tuples for odd `k ≥ 3`. -/
def oddOrderTwoSet (k : ℕ) : Set (Fin 2 → ZMod k) :=
  { u | (1 ≤ (u 1 - u 0).val ∧ (u 1 - u 0).val ≤ (k - 1) / 2) ∨
    (u 1 = u 0 ∧ 1 ≤ (u 0).val ∧ (u 0).val ≤ (k - 1) / 2) }

/-- Definitional unfolding of `oddOrderTwoSet`. -/
lemma oddOrderTwoSet_def (k : ℕ) :
    oddOrderTwoSet k = { u | (1 ≤ (u 1 - u 0).val ∧ (u 1 - u 0).val ≤ (k - 1) / 2) ∨
      (u 1 = u 0 ∧ 1 ≤ (u 0).val ∧ (u 0).val ≤ (k - 1) / 2) } := by rfl

/-- Membership characterization of `oddOrderTwoSet k`. -/
@[simp, grind =]
theorem mem_oddOrderTwoSet_iff {k : ℕ} {u : Fin 2 → ZMod k} : u ∈ oddOrderTwoSet k ↔
    (1 ≤ (u 1 - u 0).val ∧ (u 1 - u 0).val ≤ (k - 1) / 2) ∨
    (u 1 = u 0 ∧ 1 ≤ (u 0).val ∧ (u 0).val ≤ (k - 1) / 2) := by rfl

/-- The subgraph of `B_k(1)` whose edge set is `oddOrderTwoSet k`. -/
def oddOrderTwoSubgraph (k : ℕ) : (deBruijnDigraphZMod k 1).Subgraph :=
  subgraphOfEdges k 1 (oddOrderTwoSet k)

/-- Definitional unfolding of `oddOrderTwoSubgraph`. -/
lemma oddOrderTwoSubgraph_def (k : ℕ) :
    oddOrderTwoSubgraph k = subgraphOfEdges k 1 (oddOrderTwoSet k) := by rfl

/-- The edge set of `oddOrderTwoSubgraph k` equals `oddOrderTwoSet k`. -/
@[simp, grind =]
theorem edgeSetOf_oddOrderTwoSubgraph (k : ℕ) :
    edgeSetOf (oddOrderTwoSubgraph k) = oddOrderTwoSet k :=
  edgeSetOf_subgraphOfEdges le_rfl _

private lemma oddOrderTwoSubgraph_adj_iff (k : ℕ) (x y : Fin 1 → ZMod k) :
    (oddOrderTwoSubgraph k).Adj x y ↔ ![x 0, y 0] ∈ oddOrderTwoSet k :=
  subgraphOfEdges_one_adj_iff (oddOrderTwoSet k) x y

/-- For odd `k ≥ 3`, `oddOrderTwoSet k` has cardinality `(k ^ 2 - 1) / 2`. -/
theorem ncard_oddOrderTwoSet {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    (oddOrderTwoSet k).ncard = (k ^ 2 - 1) / 2 := by
  have : NeZero k := ⟨by omega⟩
  let A : Set (Fin 2 → ZMod k) := { u | 1 ≤ (u 1 - u 0).val ∧ (u 1 - u 0).val ≤ (k - 1) / 2 }
  let B : Set (Fin 2 → ZMod k) := { u | u 1 = u 0 ∧ 1 ≤ (u 0).val ∧ (u 0).val ≤ (k - 1) / 2 }
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun u ⟨h1, _⟩ ⟨heq, _⟩ ↦ by
    rw [heq, sub_self, ZMod.val_zero] at h1; omega
  let fA : ZMod k × Fin ((k - 1) / 2) → Fin 2 → ZMod k :=
    fun p ↦ ![p.1, p.1 + ((p.2.1 + 1 : ℕ) : ZMod k)]
  have hfA : Function.Injective fA := fun ⟨x₁, d₁⟩ ⟨x₂, d₂⟩ h ↦ by
    have h0 : x₁ = x₂ := congrFun h 0; subst h0
    exact Prod.ext rfl (Fin.ext (Nat.succ.inj
      (zmod_natCast_injOn (by omega) (by omega) (add_left_cancel (congrFun h 1)))))
  have hA : A = Set.range fA := by
    ext u; refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(u 0, ⟨(u 1 - u 0).val - 1, by omega⟩), fin2_ext rfl (by
      simp only [fA, vec2_one, Nat.sub_add_cancel h1, ZMod.natCast_zmod_val,
        add_sub_cancel])⟩, fun ⟨⟨x, d⟩, hu⟩ ↦ by
        rw [← hu]; have hd := d.2; simp only [A, Set.mem_ofPred_eq, fA, vec2_zero, vec2_one,
          add_sub_cancel_left, ZMod.val_natCast]; rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
  let fB : Fin ((k - 1) / 2) → Fin 2 → ZMod k :=
    fun d ↦ ![((d.1 + 1 : ℕ) : ZMod k), ((d.1 + 1 : ℕ) : ZMod k)]
  have hfB : Function.Injective fB := fun d₁ d₂ h ↦
    Fin.ext (Nat.succ.inj (zmod_natCast_injOn (by omega) (by omega) (congrFun h 0)))
  have hB : B = Set.range fB := by
    ext u; refine ⟨fun ⟨heq, h1, h2⟩ ↦ ⟨⟨(u 0).val - 1, by omega⟩, fin2_ext ?_ ?_⟩,
      fun ⟨d, hu⟩ ↦ by
        rw [← hu]; have hd := d.2; simp only [B, Set.mem_ofPred_eq, fB, vec2_zero, vec2_one,
          true_and, ZMod.val_natCast]; rw [Nat.mod_eq_of_lt (by omega)]; omega⟩ <;>
      simp only [fB, vec2_zero, vec2_one, Nat.sub_add_cancel h1, ZMod.natCast_zmod_val, heq]
  rw [show oddOrderTwoSet k = A ∪ B from rfl,
    Set.ncard_union_eq hdisj (Set.toFinite A) (Set.toFinite B), hA,
    Set.ncard_range_of_injective hfA, hB, Set.ncard_range_of_injective hfB,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card,
    Fintype.card_fin]
  obtain ⟨m, rfl⟩ := hodd; rw [show (2 * m + 1 - 1) / 2 = m by omega]
  have hsq : ((2 * m + 1) ^ 2 - 1) / 2 = 2 * m ^ 2 + 2 * m := by
    rw [show (2 * m + 1) ^ 2 = 2 * (2 * m ^ 2 + 2 * m) + 1 by ring, Nat.add_sub_cancel,
      Nat.mul_div_right _ (by omega)]
  rw [hsq]; ring

/-- For odd `k ≥ 3`, `oddOrderTwoSubgraph k` is an Eulerian subgraph of `B_k(1)`. -/
theorem isEulerianSubgraph_oddOrderTwoSubgraph {k : ℕ} [Fintype (ZMod k)]
    (hk : 3 ≤ k) (hodd : Odd k) :
    IsEulerianSubgraph (oddOrderTwoSubgraph k) := by
  classical
  have : NeZero k := ⟨by omega⟩; refine ⟨fun v ↦ ?_, ?_⟩
  · rw [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
    refine Finset.card_bij (fun u _ ↦ fun _ : Fin 1 ↦ 2 * v 0 - u 0)
      (fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj,
          oddOrderTwoSubgraph_adj_iff, mem_oddOrderTwoSet_iff, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hu ⊢
        rcases hu with ⟨h1, h2⟩ | ⟨heq, h1, h2⟩
        · exact .inl (by rw [show 2 * v 0 - u 0 - v 0 = v 0 - u 0 by ring]; exact ⟨h1, h2⟩)
        · rw [← heq] at h1 h2; exact .inr ⟨by rw [heq]; ring, h1, h2⟩)
      (fun _ _ _ _ h ↦ funext fun i ↦ by fin_cases i; exact sub_right_inj.mp (congrFun h 0))
      (fun w hw ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj,
          oddOrderTwoSubgraph_adj_iff, mem_oddOrderTwoSet_iff, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hw ⊢
        refine ⟨fun _ ↦ 2 * v 0 - w 0, ?_, by funext i; rw [Fin.eq_zero i]; dsimp only; ring⟩
        rcases hw with ⟨h1, h2⟩ | ⟨heq, h1, h2⟩
        · exact .inl (by rw [show v 0 - (2 * v 0 - w 0) = w 0 - v 0 by ring]; exact ⟨h1, h2⟩)
        · have hv0 : 2 * v 0 - w 0 = v 0 := by rw [heq]; ring
          exact .inr ⟨hv0.symm, (by
            rw [show (fun _ : Fin 1 ↦ 2 * v 0 - w 0) 0 = v 0 from hv0]; exact ⟨h1, h2⟩)⟩)
  · have hadj01 : (oddOrderTwoSubgraph k).Adj 0 (fun _ ↦ 1) := by
      rw [oddOrderTwoSubgraph_adj_iff, mem_oddOrderTwoSet_iff]
      exact .inl (by
        rw [show ![(0 : Fin 1 → ZMod k) 0, (1 : ZMod k)] 1 -
          ![(0 : Fin 1 → ZMod k) 0, (1 : ZMod k)] 0 = 1 - 0 from rfl,
          sub_zero, val_one_of_two_le (by omega)]
        omega)
    refine SimpleGraph.Connected.mk
      (nonempty := ⟨⟨0, (oddOrderTwoSubgraph k).head_vert hadj01⟩⟩) fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · have hne : v.1 0 - u.1 0 ≠ 0 :=
        fun h0 ↦ huv (Subtype.ext (by ext i; fin_cases i; exact (sub_eq_zero.mp h0).symm))
      have hneg_eq : u.1 0 - v.1 0 = -(v.1 0 - u.1 0) := by ring
      have hsum := hneg_eq ▸ val_add_val_neg hne
      have hp1 := val_pos_of_ne_zero hne
      have hp2 := val_pos_of_ne_zero (hneg_eq ▸ neg_ne_zero.mpr hne)
      obtain ⟨m, rfl⟩ := hodd; have hm_div : (2 * m + 1 - 1) / 2 = m := by omega
      refine SimpleGraph.Adj.reachable ⟨huv, ?_⟩
      by_cases hle : (v.1 0 - u.1 0).val ≤ m
      · exact .inl ((oddOrderTwoSubgraph_adj_iff _ _ _).mpr (by
          rw [mem_oddOrderTwoSet_iff, vec2_zero, vec2_one, hm_div]; exact .inl ⟨hp1, hle⟩))
      · exact .inr ((oddOrderTwoSubgraph_adj_iff _ _ _).mpr (by
          rw [mem_oddOrderTwoSet_iff, vec2_zero, vec2_one, hm_div]; exact .inl ⟨hp2, by omega⟩))

/-- For odd `k ≥ 3`, `oddOrderTwoSubgraph k` is an antinegative subgraph of `B_k(1)`. -/
theorem isAntinegative_oddOrderTwoSubgraph {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    IsAntinegative (oddOrderTwoSubgraph k) := by
  have : NeZero k := ⟨by omega⟩
  rw [isAntinegative_iff_edgeSetOf le_rfl, edgeSetOf_oddOrderTwoSubgraph]
  intro u hu hneg; obtain ⟨m, rfl⟩ := hodd
  rw [mem_oddOrderTwoSet_iff, show (2 * m + 1 - 1) / 2 = m by omega] at hu hneg
  simp only [Pi.neg_apply] at hneg
  rcases hu with ⟨h1, h2⟩ | ⟨heq, h1, h2⟩ <;> rcases hneg with ⟨h1', h2'⟩ | ⟨heq', h1', h2'⟩
  · rw [show -u 1 - -u 0 = -(u 1 - u 0) by ring] at h1' h2'
    have hsum := val_add_val_neg (ne_zero_of_val_pos h1); omega
  · rw [neg_inj.mp heq', sub_self, ZMod.val_zero] at h1; omega
  · rw [heq, sub_self, ZMod.val_zero] at h1'; omega
  · have hsum := val_add_val_neg (ne_zero_of_val_pos h1); omega

/-- For odd `k ≥ 3`, there exists a maximal `k`-ary Negative Avoiding Sequence of span `2`. -/
theorem exists_maximal_NAS_two_of_odd {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    ExistsMaximalNAS k 2 := by
  have : NeZero k := ⟨by omega⟩
  have hm_pos : 1 ≤ (k ^ 2 - 1) / 2 := by have : 9 ≤ k ^ 2 := (by nlinarith); omega
  obtain ⟨S, hnas, _⟩ := exists_isNAS_of_eulerianSubgraph (k := k) (n := 2) le_rfl hm_pos
    (isAntinegative_oddOrderTwoSubgraph hk hodd) (isEulerianSubgraph_oddOrderTwoSubgraph hk hodd)
    (by rw [edgeCount_def, edgeSetOf_oddOrderTwoSubgraph, ncard_oddOrderTwoSet hk hodd])
  exact ⟨(k ^ 2 - 1) / 2, S, hnas, (nasBound_of_odd hodd 2).symm⟩

/-- Explicit edge set `Y_3 = {(0, 1), (1, 2), (2, 0), (1, 1)}` for `k = 3`. -/
theorem oddOrderTwoSet_three_eq :
    oddOrderTwoSet 3 = {![0, 1], ![1, 2], ![2, 0], ![1, 1]} := by
  ext e; simp only [mem_oddOrderTwoSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; revert e
  decide

/-- The edges of `E_2([0, 1, 1, 2])` over `ZMod 3` coincide with `Y_3`. -/
theorem edgeSetOf_example_3_2 :
    edgeSetOf (edgeGraph 3 2 4 (listCycleSeq [0, 1, 1, 2])) = oddOrderTwoSet 3 := by
  rw [oddOrderTwoSet_three_eq]; ext e; rw [edgeSetOf_edgeGraph (by decide)]
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; revert e; decide

end OddOrderTwo

section EvenOrderTwo

/-- The set of edges `{(0, i), (i, i) | 0 < i.val < k / 2}` removed from `U_k(1)`. -/
def evenOrderTwoRemoveSet (k : ℕ) : Set (Fin 2 → ZMod k) :=
  { u | ∃ i : ZMod k, 0 < i.val ∧ i.val < k / 2 ∧ (u = ![0, i] ∨ u = ![i, i]) }

/-- Definitional unfolding of `evenOrderTwoRemoveSet`. -/
lemma evenOrderTwoRemoveSet_def (k : ℕ) : evenOrderTwoRemoveSet k =
    { u | ∃ i : ZMod k, 0 < i.val ∧ i.val < k / 2 ∧ (u = ![0, i] ∨ u = ![i, i]) } := by rfl

/-- Membership characterization of `evenOrderTwoRemoveSet k`. -/
@[simp, grind =]
theorem mem_evenOrderTwoRemoveSet_iff {k : ℕ} {u : Fin 2 → ZMod k} :
    u ∈ evenOrderTwoRemoveSet k ↔
      ∃ i : ZMod k, 0 < i.val ∧ i.val < k / 2 ∧ (u = ![0, i] ∨ u = ![i, i]) := by rfl

/-- The set of edges `{(0, -i), (-i, -i), (-i, i) | 0 < i.val < k / 2}` adjoined to `U_k(1)`. -/
def evenOrderTwoAddSet (k : ℕ) : Set (Fin 2 → ZMod k) :=
  { u | ∃ i : ZMod k, 0 < i.val ∧ i.val < k / 2 ∧
    (u = ![0, -i] ∨ u = ![-i, -i] ∨ u = ![-i, i]) }

/-- Definitional unfolding of `evenOrderTwoAddSet`. -/
lemma evenOrderTwoAddSet_def (k : ℕ) :
    evenOrderTwoAddSet k = { u | ∃ i : ZMod k, 0 < i.val ∧ i.val < k / 2 ∧
      (u = ![0, -i] ∨ u = ![-i, -i] ∨ u = ![-i, i]) } := by rfl

/-- Membership characterization of `evenOrderTwoAddSet k`. -/
@[simp, grind =]
theorem mem_evenOrderTwoAddSet_iff {k : ℕ} {u : Fin 2 → ZMod k} : u ∈ evenOrderTwoAddSet k ↔
    ∃ i : ZMod k, 0 < i.val ∧ i.val < k / 2 ∧
      (u = ![0, -i] ∨ u = ![-i, -i] ∨ u = ![-i, i]) := by rfl

/-- The edge set `(E_k(2) \ evenOrderTwoRemoveSet k) ∪ evenOrderTwoAddSet k` of `U_k'(1)`. -/
def evenOrderTwoEdgeSet (k : ℕ) : Set (Fin 2 → ZMod k) :=
  (belowHalfPseudoWeightSet k 2 \ evenOrderTwoRemoveSet k) ∪ evenOrderTwoAddSet k

/-- Definitional unfolding of `evenOrderTwoEdgeSet`. -/
lemma evenOrderTwoEdgeSet_def (k : ℕ) : evenOrderTwoEdgeSet k =
    (belowHalfPseudoWeightSet k 2 \ evenOrderTwoRemoveSet k) ∪ evenOrderTwoAddSet k := by rfl

/-- Membership characterization of `evenOrderTwoEdgeSet k`. -/
@[simp, grind =]
theorem mem_evenOrderTwoEdgeSet_iff {k : ℕ} {u : Fin 2 → ZMod k} : u ∈ evenOrderTwoEdgeSet k ↔
    (u ∈ belowHalfPseudoWeightSet k 2 ∧ u ∉ evenOrderTwoRemoveSet k) ∨
    u ∈ evenOrderTwoAddSet k := by rfl

/-- The modified subgraph `U_k'(1)` of `B_k(1)` for even `k ≥ 4`. -/
def evenOrderTwoSubgraph (k : ℕ) : (deBruijnDigraphZMod k 1).Subgraph :=
  subgraphOfEdges k 1 (evenOrderTwoEdgeSet k)

/-- Definitional unfolding of `evenOrderTwoSubgraph`. -/
lemma evenOrderTwoSubgraph_def (k : ℕ) :
    evenOrderTwoSubgraph k = subgraphOfEdges k 1 (evenOrderTwoEdgeSet k) := by rfl

/-- The edge set of `evenOrderTwoSubgraph k` equals `evenOrderTwoEdgeSet k`. -/
@[simp, grind =]
theorem edgeSetOf_evenOrderTwoSubgraph (k : ℕ) :
    edgeSetOf (evenOrderTwoSubgraph k) = evenOrderTwoEdgeSet k :=
  edgeSetOf_subgraphOfEdges le_rfl _

private lemma twoTimesSymbolPseudoWeight_zero (k : ℕ) :
    twoTimesSymbolPseudoWeight (0 : ZMod k) = k :=
  Nat.cast_injective (by rw [twoTimesSymbolPseudoWeight_cast, symbolPseudoWeight_zero]; ring)

private lemma twoTimesSymbolPseudoWeight_of_ne_zero {k : ℕ} {z : ZMod k} (hz : z ≠ 0) :
    twoTimesSymbolPseudoWeight z = 2 * z.val :=
  Nat.cast_injective (by
    rw [twoTimesSymbolPseudoWeight_cast, symbolPseudoWeight_of_ne_zero hz]; push_cast; ring)

private lemma twoTimesPseudoWeight_vec2 {k : ℕ} (x y : ZMod k) :
    twoTimesPseudoWeight ![x, y] =
      twoTimesSymbolPseudoWeight x + twoTimesSymbolPseudoWeight y :=
  Nat.cast_injective (by
    push_cast; rw [twoTimesPseudoWeight_cast, twoTimesSymbolPseudoWeight_cast,
      twoTimesSymbolPseudoWeight_cast, pseudoWeight_def, Fin.sum_univ_two, vec2_zero, vec2_one]
    ring)

private lemma mem_belowHalfPseudoWeightSet_vec2_iff {k : ℕ} (x y : ZMod k) :
    ![x, y] ∈ belowHalfPseudoWeightSet k 2 ↔
      twoTimesSymbolPseudoWeight x + twoTimesSymbolPseudoWeight y < 2 * k := by
  rw [mem_belowHalfPseudoWeightSet_iff, pseudoWeight_lt_half_iff, twoTimesPseudoWeight_vec2]

private lemma twoTimesPseudoWeight_neg_add {k : ℕ} (hk : 3 ≤ k) (u : Fin 2 → ZMod k) :
    twoTimesPseudoWeight (-u) + twoTimesPseudoWeight u = 4 * k := by
  have h := pseudoWeight_neg_add (n := 2) hk u
  exact_mod_cast (show (twoTimesPseudoWeight (-u) + twoTimesPseudoWeight u : ℚ) = 4 * k by
    rw [twoTimesPseudoWeight_cast, twoTimesPseudoWeight_cast]; push_cast at h; linarith)

private lemma neg_val_range_of_even {k : ℕ} [NeZero k] (heven : Even k) {i : ZMod k}
    (h1 : 0 < i.val) (h2 : i.val < k / 2) :
    k / 2 < (-i).val ∧ (-i).val < k ∧ -i ≠ 0 := by
  have hi_ne := ne_zero_of_val_pos h1; have hsum := val_add_val_neg hi_ne
  have := ZMod.val_lt (-i); obtain ⟨m, rfl⟩ := heven
  rw [show (m + m) / 2 = m by omega] at h2 ⊢; exact ⟨by omega, by omega, neg_ne_zero.mpr hi_ne⟩

private lemma mem_evenOrderTwoRemoveSet_coord_iff {k : ℕ} {u : Fin 2 → ZMod k} :
    u ∈ evenOrderTwoRemoveSet k ↔
      (u 0 = 0 ∨ u 0 = u 1) ∧ 0 < (u 1).val ∧ (u 1).val < k / 2 := by
  rw [mem_evenOrderTwoRemoveSet_iff]
  exact ⟨by rintro ⟨i, h1, h2, rfl | rfl⟩ <;> simp [h1, h2],
    by rintro ⟨h0 | h01, h1, h2⟩ <;>
      [exact ⟨u 1, h1, h2, .inl (fin2_ext h0 rfl)⟩; exact ⟨u 1, h1, h2, .inr (fin2_ext h01 rfl)⟩]⟩

private lemma removeSet_subset_belowHalf {k : ℕ} (hk : 4 ≤ k) :
    evenOrderTwoRemoveSet k ⊆ belowHalfPseudoWeightSet k 2 := by
  have : NeZero k := ⟨by omega⟩
  rintro u ⟨i, h1, h2, rfl | rfl⟩ <;>
  · rw [mem_belowHalfPseudoWeightSet_vec2_iff,
      twoTimesSymbolPseudoWeight_of_ne_zero (ne_zero_of_val_pos h1)]
    try rw [twoTimesSymbolPseudoWeight_zero]
    omega

private lemma disjoint_belowHalf_addSet {k : ℕ} (hk : 4 ≤ k) (heven : Even k) :
    Disjoint (belowHalfPseudoWeightSet k 2) (evenOrderTwoAddSet k) := by
  have : NeZero k := ⟨by omega⟩
  rw [Set.disjoint_left]; rintro u hu ⟨i, h1, h2, rfl | rfl | rfl⟩ <;>
  · obtain ⟨hgt, _, hneg_ne⟩ := neg_val_range_of_even heven h1 h2
    have hsum := val_add_val_neg (ne_zero_of_val_pos h1)
    rw [mem_belowHalfPseudoWeightSet_vec2_iff,
      twoTimesSymbolPseudoWeight_of_ne_zero hneg_ne] at hu
    try rw [twoTimesSymbolPseudoWeight_zero] at hu
    try rw [twoTimesSymbolPseudoWeight_of_ne_zero (ne_zero_of_val_pos h1)] at hu
    omega

/-- For even `k ≥ 4`, `evenOrderTwoSubgraph k` is an antinegative subgraph of `B_k(1)`. -/
theorem isAntinegative_evenOrderTwoSubgraph {k : ℕ} (hk : 4 ≤ k) (heven : Even k) :
    IsAntinegative (evenOrderTwoSubgraph k) := by
  have : NeZero k := ⟨by omega⟩
  have hdiff : ∀ {u : Fin 2 → ZMod k}, u ∈ evenOrderTwoAddSet k →
      -u ∉ belowHalfPseudoWeightSet k 2 \ evenOrderTwoRemoveSet k := by
    rintro u ⟨i, h1, h2, rfl | rfl | rfl⟩
    · exact fun h ↦ h.2 ⟨i, h1, h2, .inl (fin2_ext (by simp) (by simp))⟩
    · exact fun h ↦ h.2 ⟨i, h1, h2, .inr (fin2_ext (by simp) (by simp))⟩
    · intro h; have hi_ne := ne_zero_of_val_pos h1; have hsum := val_add_val_neg hi_ne
      have hmem := h.1
      rw [show -![-i, i] = ![i, -i] from fin2_ext (by simp) (by simp),
        mem_belowHalfPseudoWeightSet_vec2_iff, twoTimesSymbolPseudoWeight_of_ne_zero hi_ne,
        twoTimesSymbolPseudoWeight_of_ne_zero (neg_ne_zero.mpr hi_ne)] at hmem; omega
  rw [isAntinegative_iff_edgeSetOf le_rfl, edgeSetOf_evenOrderTwoSubgraph]
  intro u hu hneg; rw [mem_evenOrderTwoEdgeSet_iff] at hu hneg
  rcases hu with ⟨hu_bel, hu_nrem⟩ | hu_add
  · rcases hneg with ⟨hneg_bel, _⟩ | hneg_add
    · exact neg_not_mem_belowHalfPseudoWeightSet (by omega) hu_bel hneg_bel
    · exact hdiff hneg_add ⟨by simpa using hu_bel, by simpa using hu_nrem⟩
  · rcases hneg with ⟨hneg_bel, hneg_nrem⟩ | ⟨j, hj1, hj2, hneg⟩
    · exact hdiff hu_add ⟨hneg_bel, hneg_nrem⟩
    · obtain ⟨hgt, _, _⟩ := neg_val_range_of_even heven hj1 hj2
      have hneg_pos : ((-u) 0 = 0 ∧ k / 2 < ((-u) 1).val) ∨ k / 2 < ((-u) 0).val := by
        rcases hneg with h | h | h <;> rw [h] <;>
          [exact .inl ⟨rfl, hgt⟩; exact .inr hgt; exact .inr hgt]
      rcases hu_add with ⟨i, hi1, hi2, rfl | rfl | rfl⟩
      · rcases hneg_pos with ⟨_, hlt⟩ | hlt <;>
          simp only [Pi.neg_apply, vec2_zero, vec2_one, neg_zero, neg_neg,
            ZMod.val_zero] at hlt <;> omega
      all_goals
        rcases hneg_pos with ⟨h0, _⟩ | hlt
        · simp only [Pi.neg_apply, vec2_zero, neg_neg] at h0
          rw [h0, ZMod.val_zero] at hi1; omega
        · simp only [Pi.neg_apply, vec2_zero, neg_neg] at hlt; omega

private def evenBelowHalfFinset (k : ℕ) [Fintype (ZMod k)] : Finset (Fin 2 → ZMod k) :=
  Finset.univ.filter (fun u ↦ twoTimesPseudoWeight u < 2 * k)

private def evenIntervalFinset (k : ℕ) [Fintype (ZMod k)] : Finset (ZMod k) :=
  Finset.univ.filter (fun i : ZMod k ↦ 0 < i.val ∧ i.val < k / 2)

private def evenRemoveFun {k : ℕ} : Fin 2 × ZMod k → Fin 2 → ZMod k
  | (0, i) => ![0, i]
  | (1, i) => ![i, i]

private def evenAddFun {k : ℕ} : Fin 3 × ZMod k → Fin 2 → ZMod k
  | (0, i) => ![0, -i]
  | (1, i) => ![-i, -i]
  | (2, i) => ![-i, i]

private def evenRemoveFinset (k : ℕ) [Fintype (ZMod k)] : Finset (Fin 2 → ZMod k) :=
  ((Finset.univ : Finset (Fin 2)) ×ˢ evenIntervalFinset k).image evenRemoveFun

private def evenAddFinset (k : ℕ) [Fintype (ZMod k)] : Finset (Fin 2 → ZMod k) :=
  ((Finset.univ : Finset (Fin 3)) ×ˢ evenIntervalFinset k).image evenAddFun

private lemma evenRemoveFun_injOn {k : ℕ} [Fintype (ZMod k)] :
    Set.InjOn (evenRemoveFun (k := k))
      (((Finset.univ : Finset (Fin 2)) ×ˢ evenIntervalFinset k : Finset _) :
        Set (Fin 2 × ZMod k)) := by
  rintro ⟨t₁, i₁⟩ h₁ ⟨t₂, i₂⟩ h₂ h
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
    evenIntervalFinset, Finset.mem_filter] at h₁ h₂
  fin_cases t₁ <;> fin_cases t₂ <;> simp only [evenRemoveFun, Matrix.vecCons_inj, and_true] at h
  · exact Prod.ext rfl h.2
  · exfalso; rw [← h.1, ZMod.val_zero] at h₂; omega
  · exfalso; rw [h.1, ZMod.val_zero] at h₁; omega
  · exact Prod.ext rfl h.1

private lemma evenAddFun_injOn {k : ℕ} [NeZero k] [Fintype (ZMod k)] (heven : Even k) :
    Set.InjOn (evenAddFun (k := k))
      (((Finset.univ : Finset (Fin 3)) ×ˢ evenIntervalFinset k : Finset _) :
        Set (Fin 3 × ZMod k)) := by
  rintro ⟨t₁, i₁⟩ h₁ ⟨t₂, i₂⟩ h₂ h
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
    evenIntervalFinset, Finset.mem_filter] at h₁ h₂
  obtain ⟨hgt₁, _, hne₁⟩ := neg_val_range_of_even heven h₁.1 h₁.2
  obtain ⟨hgt₂, _, hne₂⟩ := neg_val_range_of_even heven h₂.1 h₂.2
  fin_cases t₁ <;> fin_cases t₂ <;> simp only [evenAddFun, Matrix.vecCons_inj, and_true,
    neg_inj] at h
  · exact Prod.ext rfl h.2
  · exact False.elim (hne₂ h.1.symm)
  · exact False.elim (hne₂ h.1.symm)
  · exact False.elim (hne₁ h.1)
  · exact Prod.ext rfl h.1
  · obtain ⟨rfl, h2⟩ := h; rw [h2] at hgt₂; omega
  · exact False.elim (hne₁ h.1)
  · obtain ⟨rfl, h2⟩ := h; rw [← h2] at hgt₁; omega
  · exact Prod.ext rfl h.1

private lemma coe_evenBelowHalfFinset {k : ℕ} [Fintype (ZMod k)] :
    (evenBelowHalfFinset k : Set (Fin 2 → ZMod k)) = belowHalfPseudoWeightSet k 2 := by
  ext u; simp only [Finset.mem_coe, evenBelowHalfFinset, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_belowHalfPseudoWeightSet_iff, pseudoWeight_lt_half_iff]

private lemma coe_evenRemoveFinset {k : ℕ} [Fintype (ZMod k)] :
    (evenRemoveFinset k : Set (Fin 2 → ZMod k)) = evenOrderTwoRemoveSet k := by
  ext u; simp only [Finset.mem_coe, evenRemoveFinset, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, true_and, evenIntervalFinset, Finset.mem_filter,
    mem_evenOrderTwoRemoveSet_iff]
  exact ⟨fun ⟨⟨t, i⟩, ⟨h1, h2⟩, hu⟩ ↦ by
      fin_cases t <;> exact ⟨i, h1, h2, by simp [← hu, evenRemoveFun]⟩,
    fun ⟨i, h1, h2, h⟩ ↦ by
      rcases h with rfl | rfl <;> [exact ⟨(0, i), ⟨h1, h2⟩, rfl⟩; exact ⟨(1, i), ⟨h1, h2⟩, rfl⟩]⟩

private lemma coe_evenAddFinset {k : ℕ} [Fintype (ZMod k)] :
    (evenAddFinset k : Set (Fin 2 → ZMod k)) = evenOrderTwoAddSet k := by
  ext u; simp only [Finset.mem_coe, evenAddFinset, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, true_and, evenIntervalFinset, Finset.mem_filter, mem_evenOrderTwoAddSet_iff]
  exact ⟨fun ⟨⟨t, i⟩, ⟨h1, h2⟩, hu⟩ ↦ by
      fin_cases t <;> exact ⟨i, h1, h2, by simp [← hu, evenAddFun]⟩,
    fun ⟨i, h1, h2, h⟩ ↦ by
      rcases h with rfl | rfl | rfl <;>
        [exact ⟨(0, i), ⟨h1, h2⟩, rfl⟩; exact ⟨(1, i), ⟨h1, h2⟩, rfl⟩;
          exact ⟨(2, i), ⟨h1, h2⟩, rfl⟩]⟩

private lemma evenRemoveFinset_subset {k : ℕ} [Fintype (ZMod k)] (hk : 4 ≤ k) :
    evenRemoveFinset k ⊆ evenBelowHalfFinset k := fun _ he ↦ Finset.mem_coe.mp
  (coe_evenBelowHalfFinset (k := k) ▸
    removeSet_subset_belowHalf hk (coe_evenRemoveFinset (k := k) ▸ Finset.mem_coe.mpr he))

private lemma disjoint_evenBelowHalf_evenAddFinset {k : ℕ} [Fintype (ZMod k)]
    (hk : 4 ≤ k) (heven : Even k) :
    Disjoint (evenBelowHalfFinset k \ evenRemoveFinset k) (evenAddFinset k) :=
  Finset.disjoint_left.mpr fun _ he1 he2 ↦
    Set.disjoint_left.mp (disjoint_belowHalf_addSet hk heven)
      (coe_evenBelowHalfFinset (k := k) ▸ Finset.mem_coe.mpr (Finset.mem_sdiff.mp he1).1)
      (coe_evenAddFinset (k := k) ▸ Finset.mem_coe.mpr he2)

/-- Every vertex of `B_k(1)` has equal in-degree and out-degree in `evenOrderTwoSubgraph k`
when `k ≥ 4` is even. -/
theorem isBalanced_evenOrderTwoSubgraph {k : ℕ} [Fintype (ZMod k)]
    (hk : 4 ≤ k) (heven : Even k) :
    (evenOrderTwoSubgraph k).spanningCoe.IsBalanced := by
  classical
  have : NeZero k := ⟨by omega⟩
  let E₀ := evenBelowHalfFinset k; let R := evenRemoveFinset k; let A := evenAddFinset k
  let E' := (E₀ \ R) ∪ A
  intro v
  rw [show evenOrderTwoSubgraph k = subgraphOfEdges k 1 (E' : Set (Fin 2 → ZMod k)) from by
      simp only [evenOrderTwoSubgraph_def, E', E₀, R, A, Finset.coe_union, Finset.coe_sdiff,
        coe_evenBelowHalfFinset, coe_evenRemoveFinset, coe_evenAddFinset,
        evenOrderTwoEdgeSet_def],
    inDegree_subgraphOfEdges_one, outDegree_subgraphOfEdges_one]
  let x : ZMod k := v 0
  have hsplit : ∀ (p : (Fin 2 → ZMod k) → Prop) [DecidablePred p],
      #(E'.filter p) + #(R.filter p) = #(E₀.filter p) + #(A.filter p) := fun p _ ↦ by
    have hsdiff : (E₀ \ R).filter p = E₀.filter p \ R.filter p := by
      ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
    dsimp only [E']
    rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (disjoint_evenBelowHalf_evenAddFinset hk heven)),
      hsdiff, add_right_comm, Finset.card_sdiff_add_card_eq_card
        (Finset.filter_subset_filter _ (evenRemoveFinset_subset hk))]
  have hbal0 : #(E₀.filter (fun e ↦ e 1 = x)) = #(E₀.filter (fun e ↦ e 0 = x)) := by
    have hb := isBalanced_belowHalfSubgraph (k := k) (m := 1) le_rfl v
    rwa [belowHalfSubgraph_def, ← coe_evenBelowHalfFinset, inDegree_subgraphOfEdges_one,
      outDegree_subgraphOfEdges_one] at hb
  let I := evenIntervalFinset k; let c0 := #(I.filter (fun _ ↦ (0 : ZMod k) = x))
  let c1 := #(I.filter (fun i ↦ i = x)); let cn := #(I.filter (fun i ↦ -i = x))
  have hR_filt : ∀ (p : (Fin 2 → ZMod k) → Prop) [DecidablePred p],
      #(R.filter p) = #(I.filter (fun i ↦ p ![0, i])) + #(I.filter (fun i ↦ p ![i, i])) :=
    fun p _ ↦ by
      dsimp only [R, evenRemoveFinset, I]
      rw [Finset.filter_image, Finset.card_image_of_injOn
          (evenRemoveFun_injOn.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))),
        Finset.card_filter, Finset.sum_product, Fin.sum_univ_two,
        ← Finset.card_filter, ← Finset.card_filter]
      exact congrArg₂ (· + ·) (card_filter_congr _ fun _ ↦ by simp [evenRemoveFun])
        (card_filter_congr _ fun _ ↦ by simp [evenRemoveFun])
  have hA_filt : ∀ (p : (Fin 2 → ZMod k) → Prop) [DecidablePred p],
      #(A.filter p) = #(I.filter (fun i ↦ p ![0, -i])) +
        #(I.filter (fun i ↦ p ![-i, -i])) + #(I.filter (fun i ↦ p ![-i, i])) := fun p _ ↦ by
    dsimp only [A, evenAddFinset, I]
    rw [Finset.filter_image, Finset.card_image_of_injOn
          ((evenAddFun_injOn heven).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))),
        Finset.card_filter, Finset.sum_product, Fin.sum_univ_three,
        ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (card_filter_congr _ fun _ ↦ by simp [evenAddFun])
      (card_filter_congr _ fun _ ↦ by simp [evenAddFun]))
      (card_filter_congr _ fun _ ↦ by simp [evenAddFun])
  have hR1 : #(R.filter (fun e ↦ e 1 = x)) = c1 + c1 := by rw [hR_filt]; congr 1
  have hR0 : #(R.filter (fun e ↦ e 0 = x)) = c0 + c1 := by rw [hR_filt]; congr 1
  have hA0 : #(A.filter (fun e ↦ e 0 = x)) = c0 + cn + cn := by rw [hA_filt]; congr 1
  have hA1 : #(A.filter (fun e ↦ e 1 = x)) = cn + cn + c1 := by rw [hA_filt]; congr 1
  have hin := hsplit (fun e ↦ e 1 = x); have hout := hsplit (fun e ↦ e 0 = x)
  change #(E'.filter (fun e ↦ e 1 = x)) = #(E'.filter (fun e ↦ e 0 = x)); omega

/-- For even `k ≥ 4`, `evenOrderTwoSubgraph k` is an Eulerian subgraph of `B_k(1)`. -/
theorem isEulerianSubgraph_evenOrderTwoSubgraph {k : ℕ} [Fintype (ZMod k)]
    (hk : 4 ≤ k) (heven : Even k) :
    IsEulerianSubgraph (evenOrderTwoSubgraph k) := by
  have : NeZero k := ⟨by omega⟩; refine ⟨isBalanced_evenOrderTwoSubgraph hk heven, ?_⟩
  have h1_val : (1 : ZMod k).val = 1 := val_one_of_two_le (by omega)
  have h1_ne : (1 : ZMod k) ≠ 0 := ne_zero_of_val_pos (by omega)
  have hto0 : ∀ y : ZMod k, 0 < y.val → y.val < k / 2 →
      (evenOrderTwoSubgraph k).Adj (fun _ ↦ y) 0 := fun y hy1 hy2 ↦ by
    rw [evenOrderTwoSubgraph_def, subgraphOfEdges_one_adj_iff, mem_evenOrderTwoEdgeSet_iff]
    refine .inl ⟨?_, ?_⟩
    · rw [show (0 : Fin 1 → ZMod k) 0 = 0 from rfl, mem_belowHalfPseudoWeightSet_vec2_iff,
        twoTimesSymbolPseudoWeight_of_ne_zero (ne_zero_of_val_pos hy1),
        twoTimesSymbolPseudoWeight_zero]; omega
    · rw [mem_evenOrderTwoRemoveSet_coord_iff]; rintro ⟨_, h0, _⟩
      rw [show ![y, (0 : Fin 1 → ZMod k) 0] 1 = 0 from rfl, ZMod.val_zero] at h0; omega
  refine connected_coe_of_forall_reflTransGen (evenOrderTwoSubgraph k)
    ⟨0, (evenOrderTwoSubgraph k).tail_vert (hto0 1 (by omega) (by omega))⟩ 0 fun v _ ↦ ?_
  let x : ZMod k := v 0; have hv_eq : v = fun _ : Fin 1 ↦ x := by ext i; fin_cases i; rfl
  by_cases hx0 : x = 0
  · rw [hv_eq, hx0]; exact .refl
  · by_cases hx_lt : x.val < k / 2
    · rw [hv_eq]; exact Relation.ReflTransGen.single (hto0 x (val_pos_of_ne_zero hx0) hx_lt)
    · by_cases hneg_lt : (-x).val < k / 2
      · have hnx1 : 0 < (-x).val := val_pos_of_ne_zero (neg_ne_zero.mpr hx0)
        exact (Relation.ReflTransGen.single (by
          rw [evenOrderTwoSubgraph_def, subgraphOfEdges_one_adj_iff, mem_evenOrderTwoEdgeSet_iff]
          exact .inr ⟨-x, hnx1, hneg_lt, .inr (.inr (by simp [x, neg_neg]))⟩)).tail
            (hto0 (-x) hnx1 hneg_lt)
      · have hx_half : x.val = k / 2 := by
          have hsum := val_add_val_neg hx0; obtain ⟨m, rfl⟩ := heven; omega
        refine (Relation.ReflTransGen.single ?_).tail (hto0 1 (by omega) (by omega))
        rw [evenOrderTwoSubgraph_def, subgraphOfEdges_one_adj_iff, mem_evenOrderTwoEdgeSet_iff]
        refine .inl ⟨?_, ?_⟩
        · rw [mem_belowHalfPseudoWeightSet_vec2_iff, twoTimesSymbolPseudoWeight_of_ne_zero hx0,
            twoTimesSymbolPseudoWeight_of_ne_zero h1_ne, hx_half, h1_val]; omega
        · rw [mem_evenOrderTwoRemoveSet_coord_iff]; rintro ⟨h0 | h01, _⟩
          · exact hx0 h0
          · have hv : x.val = (1 : ZMod k).val := congrArg ZMod.val h01; omega

private lemma twoTimesPseudoWeight_vec2_eq_two_mul_iff {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    (heven : Even k) (x y : ZMod k) :
    twoTimesPseudoWeight ![x, y] = 2 * k ↔
      (x = 0 ∧ y = ((k / 2 : ℕ) : ZMod k)) ∨
      (x = ((k / 2 : ℕ) : ZMod k) ∧ y = 0) ∨ y = -x := by
  have hhalf_val := val_half_of_four_le hk
  have hhalf_ne : ((k / 2 : ℕ) : ZMod k) ≠ 0 := ne_zero_of_val_pos (by omega)
  have hk_even : 2 * (k / 2) = k := by obtain ⟨m, rfl⟩ := heven; omega
  rw [twoTimesPseudoWeight_vec2]; constructor
  · intro heq; by_cases hx : x = 0 <;> by_cases hy : y = 0
    · exact .inr (.inr (by simp [hx, hy]))
    · rw [hx, twoTimesSymbolPseudoWeight_zero, twoTimesSymbolPseudoWeight_of_ne_zero hy] at heq
      exact .inl ⟨hx, (ZMod.val_injective k) (by omega)⟩
    · rw [hy, twoTimesSymbolPseudoWeight_zero, twoTimesSymbolPseudoWeight_of_ne_zero hx] at heq
      exact .inr (.inl ⟨(ZMod.val_injective k) (by omega), hy⟩)
    · rw [twoTimesSymbolPseudoWeight_of_ne_zero hx, twoTimesSymbolPseudoWeight_of_ne_zero hy]
        at heq; have hsum := val_add_val_neg hx
      exact .inr (.inr ((ZMod.val_injective k) (by omega)))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl)
    · rw [twoTimesSymbolPseudoWeight_zero, twoTimesSymbolPseudoWeight_of_ne_zero hhalf_ne]; omega
    · rw [twoTimesSymbolPseudoWeight_zero, twoTimesSymbolPseudoWeight_of_ne_zero hhalf_ne]; omega
    · by_cases hx : x = 0
      · subst hx; simp [twoTimesSymbolPseudoWeight_zero]; omega
      · have hsum := val_add_val_neg hx
        rw [twoTimesSymbolPseudoWeight_of_ne_zero hx,
          twoTimesSymbolPseudoWeight_of_ne_zero (neg_ne_zero.mpr hx)]; omega

/-- For even `k ≥ 4`, `evenOrderTwoEdgeSet k` has cardinality `(k ^ 2 - 4) / 2`. -/
theorem ncard_evenOrderTwoEdgeSet {k : ℕ} (hk : 4 ≤ k) (heven : Even k) :
    (evenOrderTwoEdgeSet k).ncard = (k ^ 2 - 4) / 2 := by
  have : NeZero k := ⟨by omega⟩; let half : ZMod k := ((k / 2 : ℕ) : ZMod k)
  have hhalf_val := val_half_of_four_le hk
  have hhalf_ne : half ≠ 0 := ne_zero_of_val_pos (by dsimp only [half]; omega)
  let L := evenBelowHalfFinset k
  let M : Finset (Fin 2 → ZMod k) := Finset.univ.filter (fun u ↦ twoTimesPseudoWeight u = 2 * k)
  let Rset := L.image Neg.neg
  have hRset_mem : ∀ u, u ∈ Rset ↔ 2 * k < twoTimesPseudoWeight u := fun u ↦ by
    simp only [Rset, L, Finset.mem_image, evenBelowHalfFinset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨w, hw, hwu⟩ ↦ ?_, fun hu ↦ ⟨-u, ?_, neg_neg u⟩⟩
    · have := twoTimesPseudoWeight_neg_add (by omega) w; rw [← hwu]; omega
    · have := twoTimesPseudoWeight_neg_add (by omega) u; omega
  have hsum_all : 2 * #L + #M = k ^ 2 := by
    have huniv : L ∪ M ∪ Rset = Finset.univ := by
      ext u; simp only [Finset.mem_union, hRset_mem, M, L, evenBelowHalfFinset,
        Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    have hd1 : Disjoint L M := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
      simp only [Finset.mem_filter, L, evenBelowHalfFinset, M] at h1 h2; omega
    have hd2 : Disjoint (L ∪ M) Rset := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
      rw [hRset_mem] at h2; simp only [Finset.mem_union, Finset.mem_filter, L,
        evenBelowHalfFinset, M] at h1; omega
    have hcard : #(Finset.univ : Finset (Fin 2 → ZMod k)) = k ^ 2 := by simp [ZMod.card]
    rw [← huniv, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective L neg_injective] at hcard; omega
  let M₁ : Finset (Fin 2 → ZMod k) := {![0, half], ![half, 0]}
  let M₂ : Finset (Fin 2 → ZMod k) := Finset.univ.image (fun x ↦ ![x, -x])
  have hM_card : #M = k + 2 := by
    have hM_eq : M = M₁ ∪ M₂ := by
      ext u; simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, M₁, M₂,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
      rw [show u = ![u 0, u 1] from fin2_ext rfl rfl,
        twoTimesPseudoWeight_vec2_eq_two_mul_iff hk heven]
      exact ⟨by
          rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | h10)
          · exact .inl (.inl (fin2_ext h0 h1))
          · exact .inl (.inr (fin2_ext h0 h1))
          · exact .inr ⟨u 0, fin2_ext rfl h10.symm⟩,
        by
          rintro ((h | h) | ⟨x, h⟩)
          · exact .inl ⟨congrFun h 0, congrFun h 1⟩
          · exact .inr (.inl ⟨congrFun h 0, congrFun h 1⟩)
          · exact .inr (.inr ((congrFun h 1).symm.trans (congrArg Neg.neg (congrFun h 0))))⟩
    have hM_disj : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun _ hu1 hu2 ↦ by
      simp only [M₂, Finset.mem_image, Finset.mem_univ, true_and] at hu2
      obtain ⟨x, rfl⟩ := hu2; simp only [M₁, Finset.mem_insert, Finset.mem_singleton] at hu1
      rcases hu1 with h | h
      · exact hhalf_ne (by simpa [show x = 0 from congrFun h 0] using (congrFun h 1).symm)
      · exact hhalf_ne (by simpa [neg_eq_zero.mp (congrFun h 1)] using (congrFun h 0).symm)
    rw [hM_eq, Finset.card_union_of_disjoint hM_disj,
      Finset.card_pair (fun h ↦ hhalf_ne (congrFun h 1)),
      Finset.card_image_of_injective _ (fun _ _ h ↦ congrFun h 0), Finset.card_univ, ZMod.card]
    omega
  have hI_card : #(evenIntervalFinset k) = k / 2 - 1 := by
    have him : (evenIntervalFinset k).image ZMod.val = Finset.Ioo 0 (k / 2) := by
      ext m; simp only [Finset.mem_image, evenIntervalFinset, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_Ioo]
      exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hm ↦ ⟨(m : ZMod k), by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; exact ⟨hm, rfl⟩⟩⟩
    rw [← Finset.card_image_of_injective (evenIntervalFinset k) (ZMod.val_injective k),
      him, Nat.card_Ioo]; omega
  have hR_card : #(evenRemoveFinset k) = 2 * (k / 2 - 1) := by
    rw [evenRemoveFinset, Finset.card_image_of_injOn evenRemoveFun_injOn, Finset.card_product,
      Finset.card_univ, Fintype.card_fin, hI_card]
  have hA_card : #(evenAddFinset k) = 3 * (k / 2 - 1) := by
    rw [evenAddFinset, Finset.card_image_of_injOn (evenAddFun_injOn heven), Finset.card_product,
      Finset.card_univ, Fintype.card_fin, hI_card]
  let E' := (L \ evenRemoveFinset k) ∪ evenAddFinset k
  have hE'_card : #E' + #(evenRemoveFinset k) = #L + #(evenAddFinset k) := by
    dsimp only [E']; rw [Finset.card_union_of_disjoint (disjoint_evenBelowHalf_evenAddFinset hk
      heven), Nat.add_right_comm, Finset.card_sdiff_add_card_eq_card (evenRemoveFinset_subset hk)]
  have hnc : (evenOrderTwoEdgeSet k).ncard = #E' := by
    rw [← Set.ncard_coe_finset E']; congr 1
    simp only [E', L, Finset.coe_union, Finset.coe_sdiff, coe_evenBelowHalfFinset,
      coe_evenRemoveFinset, coe_evenAddFinset, evenOrderTwoEdgeSet_def]
  obtain ⟨m, rfl⟩ := heven; rw [show (m + m) / 2 = m by omega] at hR_card hA_card
  have hsq : (m + m) ^ 2 = 4 * m ^ 2 := by ring
  have hdiv : (4 * m ^ 2 - 4) / 2 = 2 * m ^ 2 - 2 := by
    rw [show 4 * m ^ 2 - 4 = 2 * (2 * m ^ 2 - 2) by omega, Nat.mul_div_right _ (by omega)]
  omega

/-- For even `k ≥ 4`, `edgeCount (evenOrderTwoSubgraph k) = nasBound k 2`. -/
theorem edgeCount_evenOrderTwoSubgraph {k : ℕ} (hk : 4 ≤ k) (heven : Even k) :
    edgeCount (evenOrderTwoSubgraph k) = nasBound k 2 := by
  rw [edgeCount_def, edgeSetOf_evenOrderTwoSubgraph, ncard_evenOrderTwoEdgeSet hk heven,
    nasBound_of_even heven 2]; norm_num

/-- For even `k ≥ 4`, there exists a maximal `k`-ary Negative Avoiding Sequence of span `2`. -/
theorem exists_maximal_NAS_two_of_even {k : ℕ} (hk : 4 ≤ k) (heven : Even k) :
    ExistsMaximalNAS k 2 := by
  have : NeZero k := ⟨by omega⟩
  have hm_pos : 1 ≤ (k ^ 2 - 4) / 2 := by have : 16 ≤ k ^ 2 := (by nlinarith); omega
  obtain ⟨S, hnas, _⟩ := exists_isNAS_of_eulerianSubgraph (k := k) (n := 2) le_rfl hm_pos
    (isAntinegative_evenOrderTwoSubgraph hk heven)
    (isEulerianSubgraph_evenOrderTwoSubgraph hk heven)
    (by rw [edgeCount_def, edgeSetOf_evenOrderTwoSubgraph, ncard_evenOrderTwoEdgeSet hk heven])
  exact ⟨(k ^ 2 - 4) / 2, S, hnas, by rw [nasBound_of_even heven 2]; norm_num⟩

/-- For every `k ≥ 3`, there exists a maximal `k`-ary Negative Avoiding Sequence of span `2`. -/
theorem exists_maximal_NAS_two {k : ℕ} (hk : 3 ≤ k) : ExistsMaximalNAS k 2 := by
  rcases Nat.even_or_odd k with heven | hodd
  · exact exists_maximal_NAS_two_of_even (by obtain ⟨m, rfl⟩ := heven; omega) heven
  · exact exists_maximal_NAS_two_of_odd hk hodd

/-- Explicit edge set `E_4(2) = {(0, 1), (1, 0), (1, 1), (1, 2), (2, 1)}` of `U_4(1)`. -/
theorem belowHalfPseudoWeightSet_four_two_eq :
    belowHalfPseudoWeightSet 4 2 = {![0, 1], ![1, 0], ![1, 1], ![1, 2], ![2, 1]} := by
  ext e; simp only [mem_belowHalfPseudoWeightSet_iff, pseudoWeight_lt_half_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]; revert e; decide

/-- Explicit edge set `{(0, 3), (1, 0), (3, 3), (3, 1), (1, 2), (2, 1)}` of `U_4'(1)`. -/
theorem evenOrderTwoEdgeSet_four_eq :
    evenOrderTwoEdgeSet 4 = {![0, 3], ![1, 0], ![3, 3], ![3, 1], ![1, 2], ![2, 1]} := by
  ext e; simp only [mem_evenOrderTwoEdgeSet_iff, mem_belowHalfPseudoWeightSet_iff,
    pseudoWeight_lt_half_iff, mem_evenOrderTwoRemoveSet_iff, mem_evenOrderTwoAddSet_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]; revert e; decide

/-- `[0, 3, 3, 1, 2, 1]` is a maximal `4`-ary Negative Avoiding Sequence of span `2` and
period `6`. -/
theorem isMaximalNAS_example_4_2_alt :
    IsMaximalNAS 4 2 6 (listCycleSeq [0, 3, 3, 1, 2, 1]) := by
  refine ⟨(isNAS_listCycleSeq_iff [0, 3, 3, 1, 2, 1] (by decide)).mpr ⟨by decide, by decide⟩, ?_⟩
  rw [nasBound_of_even (by decide)]; decide

/-- The edges of `E_2([0, 3, 3, 1, 2, 1])` over `ZMod 4` coincide with `evenOrderTwoEdgeSet 4`. -/
theorem edgeSetOf_example_4_2_alt :
    edgeSetOf (edgeGraph 4 2 6 (listCycleSeq [0, 3, 3, 1, 2, 1])) = evenOrderTwoEdgeSet 4 := by
  rw [evenOrderTwoEdgeSet_four_eq]; ext e; rw [edgeSetOf_edgeGraph (by decide)]
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; revert e; decide

end EvenOrderTwo

end Papers.arxiv_2603_25286
