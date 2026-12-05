module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yongtang Shi, "A cubic
   refinement of Jackson's Chvátal--Erdős condition for Hamilton cycles in digraphs",
   arXiv:2606.08401, https://arxiv.org/abs/2606.08401. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.SymmetricConnectivity

/-!
# Counterexamples to the Literal Integer Statement of Lemma 2.1

This module formalizes the literal integer hypotheses of Lemma 2.1 (`lem:jackson`, `BJ1.tex`
lines 70--84) of Ai and Shi (arXiv:2606.08401) and proves two concrete counterexamples under
standard Lean axioms:

1. **`counterexample_literal_lemma_2_1_m2`** ($m = t = 2$, $V = \mathrm{Fin}\ 10$):
   two copies of $K_5 - e$ joined by a single bridge edge $\{0, 5\}$ (`bridgeK5MinusEdgeGraph`).
   Each induced symmetric piece $H_i$ satisfies $\alpha_2(H_i) = 2$ and $k(H_i) = 3 > 2 =
   (2m - 3)\alpha_2(H_i)$, while the whole digraph satisfies $k(D) = 1 > 0 =
   2\sum_{i=1}^2 ((2 - 1 - i)\alpha_2(H_i) + 1) + (2 - 2)$ in $\mathbb{Z}$, yet $D$ has no
   directed Hamilton cycle because vertex $0$ separates $\{1,2,3,4\}$ from $\{5,6,7,8,9\}$.
2. **`counterexample_literal_lemma_2_1_m1`** ($m = t = 1$, $V = \mathrm{Fin}\ 5$):
   the bidirected complete bipartite graph $K_{2,3}$ (`k23Graph`), covered by itself as a single
   symmetric piece $H_0 = D$ with $\alpha_2(H_0) = 3$ and $k(H_0) = k(D) = 2$. In $\mathbb{Z}$,
   both $(2m - 3)\alpha_2(H_0) = -3 < 2$ and $2((m - 1 - 1)\alpha_2(H_0) + 1) + (m - t) = -4 < 2$
   hold, yet $D$ has no directed Hamilton cycle by bipartite parity on $5$ vertices.

These counterexamples refute the literal integer reading of Lemma 2.1 both unconditionally
(`not_literal_lemma_2_1`) and under $2 \le m$, $1 \le t$ (`not_literal_lemma_2_1_of_two_le_m`),
motivating the sharp repair matching Jackson (1987, Lemma 5): requiring $2 \le m$ and truncating
$(m - 1 - i)$ at $0$. All results rely on standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2606_08401

open Finset

/-! ### Literal Integer Hypotheses of the Symmetric-Cover Linking Lemma -/

/-- The literal integer hypotheses for covering a finite digraph `D` by `m` vertex-disjoint
nonempty symmetric loopless subdigraphs `H_i` (with at most `t ≤ m` non-singleton pieces):
(i) `α₂(H_i)` is antitone in `i`;
(ii) `|V(H_i)| = 1` for all `i ≥ t` (0-indexed);
(iii) each `H_i` is either complete symmetric or satisfies `k(H_i) > (2m - 3) α₂(H_i)` in `ℤ`;
(iv) `k(D) > 2 ∑_{i < t} ((m - 2 - i) α₂(H_i) + 1) + (m - t)` in `ℤ`. -/
def LiteralJacksonCoverHyp {V : Type*} (D : Digraph V) (m t : ℕ) : Prop :=
  ∃ (ht : t ≤ m) (part : Fin m → Finset V) (H : (i : Fin m) → Digraph (part i : Set V)),
    (∀ i, (part i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (part i) (part j)) ∧
    (∀ v : V, ∃ i : Fin m, v ∈ part i) ∧ (∀ i, H i ≤ D.induce (part i : Set V)) ∧
    (∀ i, (H i).IsLoopless) ∧ (∀ i, (H i).IsSymmetric) ∧
    (∀ i j : Fin m, i < j → (H j).alphaTwo ≤ (H i).alphaTwo) ∧
    (∀ i : Fin m, t ≤ i.val → (part i).card = 1) ∧
    (∀ i : Fin m, H i = (⊤ : SimpleGraph (part i : Set V)).toDigraph ∨
      (2 * (m : ℤ) - 3) * ((H i).alphaTwo : ℤ) <
        ((TauCeti.vertexStrongConnectivity (H i).AdjHom).toNat : ℤ)) ∧
    2 * (∑ i : Fin t, (((m : ℤ) - 2 - (i.val : ℤ)) *
      ((H ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩).alphaTwo : ℤ) + 1)) +
      ((m : ℤ) - (t : ℤ)) < ((TauCeti.vertexStrongConnectivity D.AdjHom).toNat : ℤ)

/-- Definitional unfolding of `LiteralJacksonCoverHyp`. -/
lemma literalJacksonCoverHyp_def {V : Type*} (D : Digraph V) (m t : ℕ) :
    LiteralJacksonCoverHyp D m t =
      (∃ (ht : t ≤ m) (part : Fin m → Finset V) (H : (i : Fin m) → Digraph (part i : Set V)),
        (∀ i, (part i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (part i) (part j)) ∧
        (∀ v : V, ∃ i : Fin m, v ∈ part i) ∧ (∀ i, H i ≤ D.induce (part i : Set V)) ∧
        (∀ i, (H i).IsLoopless) ∧ (∀ i, (H i).IsSymmetric) ∧
        (∀ i j : Fin m, i < j → (H j).alphaTwo ≤ (H i).alphaTwo) ∧
        (∀ i : Fin m, t ≤ i.val → (part i).card = 1) ∧
        (∀ i : Fin m, H i = (⊤ : SimpleGraph (part i : Set V)).toDigraph ∨
          (2 * (m : ℤ) - 3) * ((H i).alphaTwo : ℤ) <
            ((TauCeti.vertexStrongConnectivity (H i).AdjHom).toNat : ℤ)) ∧
        2 * (∑ i : Fin t, (((m : ℤ) - 2 - (i.val : ℤ)) *
          ((H ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩).alphaTwo : ℤ) + 1)) +
          ((m : ℤ) - (t : ℤ)) <
          ((TauCeti.vertexStrongConnectivity D.AdjHom).toNat : ℤ)) := by rfl

/-- Characterization of `LiteralJacksonCoverHyp`. -/
@[simp] theorem literalJacksonCoverHyp_iff {V : Type*} (D : Digraph V) (m t : ℕ) :
    LiteralJacksonCoverHyp D m t ↔
      ∃ (ht : t ≤ m) (part : Fin m → Finset V) (H : (i : Fin m) → Digraph (part i : Set V)),
        (∀ i, (part i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (part i) (part j)) ∧
        (∀ v : V, ∃ i : Fin m, v ∈ part i) ∧ (∀ i, H i ≤ D.induce (part i : Set V)) ∧
        (∀ i, (H i).IsLoopless) ∧ (∀ i, (H i).IsSymmetric) ∧
        (∀ i j : Fin m, i < j → (H j).alphaTwo ≤ (H i).alphaTwo) ∧
        (∀ i : Fin m, t ≤ i.val → (part i).card = 1) ∧
        (∀ i : Fin m, H i = (⊤ : SimpleGraph (part i : Set V)).toDigraph ∨
          (2 * (m : ℤ) - 3) * ((H i).alphaTwo : ℤ) <
            ((TauCeti.vertexStrongConnectivity (H i).AdjHom).toNat : ℤ)) ∧
        2 * (∑ i : Fin t, (((m : ℤ) - 2 - (i.val : ℤ)) *
          ((H ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩).alphaTwo : ℤ) + 1)) +
          ((m : ℤ) - (t : ℤ)) <
          ((TauCeti.vertexStrongConnectivity D.AdjHom).toNat : ℤ) := .rfl

/-! ### Private Helpers -/

private lemma induce_toDigraph {V : Type*} (G : SimpleGraph V) (S : Set V) :
    G.toDigraph.induce S = (G.induce S).toDigraph := by
  ext u v; simp

private lemma alphaTwo_induce_toDigraph_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {S : Set V} (e : (G.induce S) ≃g H) :
    (G.toDigraph.induce S).alphaTwo = H.indepNum := by
  rw [induce_toDigraph]
  let φ : (G.induce S).toDigraph.Iso H.toDigraph :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {a b} ↦ by simpa using e.map_rel_iff' (a := a) (b := b) }
  rw [φ.alphaTwo_eq, Digraph.alphaTwo_toDigraph]

private lemma vertexStrongConnectivity_induce_toDigraph_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {S : Set V} (e : (G.induce S) ≃g H) :
    TauCeti.vertexStrongConnectivity (G.toDigraph.induce S).AdjHom = H.vertexConnectivity := by
  rw [induce_toDigraph, SimpleGraph.vertexStrongConnectivity_toDigraph,
    ← e.vertexConnectivity_eq]

private lemma exists_notMem_of_encard_lt {V : Type*} {A : Finset V} {s : Set V}
    (hs : s.encard < A.card) : ∃ x ∈ A, x ∉ s := by
  by_contra h
  push Not at h
  have hle : (A.card : ℕ∞) ≤ s.encard := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_le_encard fun x hx ↦ h x hx
  exact not_lt_of_ge hle hs

private lemma vertexConnectivity_eq_of_isVertexConnected_of_not_succ {V : Type*}
    [Finite V] [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (hconn : G.IsVertexConnected k) (hnot : ¬ G.IsVertexConnected (k + 1)) :
    G.vertexConnectivity = k := by
  apply le_antisymm
  · by_contra hgt
    cases h : G.vertexConnectivity with
    | top => exact absurd h G.vertexConnectivity_ne_top
    | coe n =>
      have hlt : k < n := by exact_mod_cast (h ▸ lt_of_not_ge hgt)
      have hle : ((k + 1 : ℕ) : ℕ∞) ≤ G.vertexConnectivity := by
        rw [h]; exact_mod_cast hlt
      exact hnot ((G.isVertexConnected_iff_le_vertexConnectivity (k + 1)).mpr hle)
  · exact (G.isVertexConnected_iff_le_vertexConnectivity k).mp hconn

/-! ### Counterexample 1: Two Bridged Copies of `K_5 - e` (`m = t = 2`, `Fin 10`) -/

/-- The five-vertex graph `K_5 - {3, 4}`, missing only the edge between vertices `3` and `4`. -/
def k5MinusEdge : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ¬ ((u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3))
  symm := ⟨fun _ _ ⟨hne, hno⟩ ↦ ⟨hne.symm, fun h ↦ hno (by omega)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `k5MinusEdge`. -/
theorem k5MinusEdge_def :
    k5MinusEdge = SimpleGraph.mk
      (fun u v : Fin 5 ↦ u ≠ v ∧ ¬ ((u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3)))
      ⟨fun _ _ ⟨hne, hno⟩ ↦ ⟨hne.symm, fun h ↦ hno (by omega)⟩⟩
      ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ := by ext u v; rfl

/-- Adjacency characterization for `k5MinusEdge`. -/
@[simp] theorem k5MinusEdge_adj (u v : Fin 5) :
    k5MinusEdge.Adj u v ↔
      u ≠ v ∧ ¬ ((u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3)) := .rfl

/-- The independence number of `K_5 - e` is `2`. -/
theorem k5MinusEdge_indepNum : k5MinusEdge.indepNum = 2 := by
  apply le_antisymm
  · obtain ⟨s, hs, hcard⟩ := k5MinusEdge.exists_isNIndepSet_indepNum
    by_contra hgt
    have hnot_sub : ¬ s ⊆ ({3, 4} : Finset (Fin 5)) := fun hsub ↦ by
      have hle := Finset.card_le_card hsub
      have hpair : ({3, 4} : Finset (Fin 5)).card = 2 := by decide
      omega
    obtain ⟨a, ha, ha_not⟩ := Finset.not_subset.mp hnot_sub
    have ha_lt : a.val < 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_not
      push Not at ha_not
      have h3 : a.val ≠ 3 := fun h ↦ ha_not.1 (Fin.ext h)
      have h4 : a.val ≠ 4 := fun h ↦ ha_not.2 (Fin.ext h)
      omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
    exact hs ha (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1.symm
      ((k5MinusEdge_adj a b).mpr ⟨(Finset.mem_erase.mp hb).1.symm, by omega⟩)
  · have hind : k5MinusEdge.IsIndepSet (({3, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
      intro u hu v hv hne hadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rw [k5MinusEdge_adj] at hadj
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
    simpa [show ({3, 4} : Finset (Fin 5)).card = 2 by decide] using hind.card_le_indepNum

/-- `K_5 - e` is `3`-vertex-connected. -/
theorem k5MinusEdge_isVertexConnected_three : k5MinusEdge.IsVertexConnected 3 := by
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨by norm_num, fun s hs ↦ ?_⟩
  have hcardA : (({0, 1, 2} : Finset (Fin 5)).card : ℕ∞) = 3 := by decide
  obtain ⟨c, hcA, hcs⟩ := exists_notMem_of_encard_lt (A := ({0, 1, 2} : Finset (Fin 5)))
    (by simpa [hcardA] using hs)
  have hc_lt : c.val < 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcA
    rcases hcA with rfl | rfl | rfl <;> decide
  have hreach_c : ∀ x : (sᶜ : Set (Fin 5)), (k5MinusEdge.induce sᶜ).Reachable ⟨c, hcs⟩ x := by
    intro x
    by_cases hxc : x.1 = c
    · have hx_eq : x = ⟨c, hcs⟩ := Subtype.ext hxc; rw [hx_eq]
    · exact SimpleGraph.Adj.reachable
        (show k5MinusEdge.Adj c x.1 from (k5MinusEdge_adj c x.1).mpr ⟨Ne.symm hxc, by omega⟩)
  exact fun u v ↦ (hreach_c u).symm.trans (hreach_c v)

/-- The vertex connectivity of `K_5 - e` is `3`. -/
theorem k5MinusEdge_vertexConnectivity : k5MinusEdge.vertexConnectivity = 3 := by
  refine vertexConnectivity_eq_of_isVertexConnected_of_not_succ
    k5MinusEdge_isVertexConnected_three fun h4 ↦ ?_
  rw [SimpleGraph.isVertexConnected_iff] at h4
  let s : Set (Fin 5) := ({0, 1, 2} : Finset (Fin 5))
  have hs_lt : s.encard < (4 : ℕ) := by
    have : s.encard = 3 := by
      change (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)).encard = 3
      rw [Set.encard_coe_eq_coe_finsetCard]; decide
    rw [this]; norm_num
  obtain ⟨p⟩ := h4.2 hs_lt ⟨3, by decide⟩ ⟨4, by decide⟩
  cases p with
  | @cons _ w _ hadj _ =>
    have hw_not : w.1 ∉ s := w.2
    have h0 : w.1 ≠ 0 := fun h ↦ hw_not (by simp [s, h])
    have h1 : w.1 ≠ 1 := fun h ↦ hw_not (by simp [s, h])
    have h2 : w.1 ≠ 2 := fun h ↦ hw_not (by simp [s, h])
    have hadj' : k5MinusEdge.Adj 3 w.1 := hadj
    rw [k5MinusEdge_adj] at hadj'
    have hne : (3 : Fin 5).val ≠ w.1.val := fun h ↦ hadj'.1 (Fin.ext h)
    exact hadj'.2 (Or.inl ⟨rfl, by omega⟩)

/-- Two vertex-disjoint copies of `K_5 - e` on `{0, 1, 2, 3, 4}` and `{5, 6, 7, 8, 9}` joined by
the single bridge edge `{0, 5}`. -/
def bridgeK5MinusEdgeGraph : SimpleGraph (Fin 10) where
  Adj u v :=
    u ≠ v ∧
      ((u.val < 5 ∧ v.val < 5 ∧ ¬ ((u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3))) ∨
       (5 ≤ u.val ∧ 5 ≤ v.val ∧ ¬ ((u.val = 8 ∧ v.val = 9) ∨ (u.val = 9 ∧ v.val = 8))) ∨
       (u.val = 0 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨hu, hv, hno⟩ | ⟨hu, hv, hno⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨hv, hu, fun h' ↦ hno (by omega)⟩
    · exact Or.inr (Or.inl ⟨hv, hu, fun h' ↦ hno (by omega)⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hv, hu⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hv, hu⟩))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `bridgeK5MinusEdgeGraph`. -/
theorem bridgeK5MinusEdgeGraph_def :
    bridgeK5MinusEdgeGraph = SimpleGraph.mk
      (fun u v : Fin 10 ↦
        u ≠ v ∧
          ((u.val < 5 ∧ v.val < 5 ∧ ¬ ((u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3))) ∨
           (5 ≤ u.val ∧ 5 ≤ v.val ∧ ¬ ((u.val = 8 ∧ v.val = 9) ∨ (u.val = 9 ∧ v.val = 8))) ∨
           (u.val = 0 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 0)))
      ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
        rcases h with ⟨hu, hv, hno⟩ | ⟨hu, hv, hno⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨hv, hu, fun h' ↦ hno (by omega)⟩
        · exact Or.inr (Or.inl ⟨hv, hu, fun h' ↦ hno (by omega)⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨hv, hu⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hv, hu⟩))⟩⟩
      ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ := by ext u v; rfl

/-- Adjacency characterization for `bridgeK5MinusEdgeGraph`. -/
@[simp] theorem bridgeK5MinusEdgeGraph_adj (u v : Fin 10) :
    bridgeK5MinusEdgeGraph.Adj u v ↔
      u ≠ v ∧
        ((u.val < 5 ∧ v.val < 5 ∧ ¬ ((u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3))) ∨
         (5 ≤ u.val ∧ 5 ≤ v.val ∧ ¬ ((u.val = 8 ∧ v.val = 9) ∨ (u.val = 9 ∧ v.val = 8))) ∨
         (u.val = 0 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 0)) := .rfl

/-- `bridgeK5MinusEdgeGraph` is `1`-vertex-connected. -/
theorem bridgeK5MinusEdgeGraph_isVertexConnected_one :
    bridgeK5MinusEdgeGraph.IsVertexConnected 1 := by
  rw [SimpleGraph.isVertexConnected_one]
  refine ⟨⟨fun u v ↦ ?_⟩, inferInstance⟩
  have h05 : bridgeK5MinusEdgeGraph.Adj 0 5 :=
    (bridgeK5MinusEdgeGraph_adj 0 5).mpr ⟨by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hreach0 : ∀ x : Fin 10, bridgeK5MinusEdgeGraph.Reachable 0 x := by
    intro x
    by_cases hx : x.val < 5
    · by_cases hx0 : x = 0
      · subst hx0; rfl
      · exact SimpleGraph.Adj.reachable
          ((bridgeK5MinusEdgeGraph_adj 0 x).mpr ⟨Ne.symm hx0, Or.inl ⟨by decide, hx, by omega⟩⟩)
    · by_cases hx5 : x = 5
      · subst hx5; exact h05.reachable
      · exact h05.reachable.trans (SimpleGraph.Adj.reachable
          ((bridgeK5MinusEdgeGraph_adj 5 x).mpr
            ⟨Ne.symm hx5, Or.inr (Or.inl ⟨by decide, by omega, by omega⟩)⟩))
  exact (hreach0 u).symm.trans (hreach0 v)

private lemma bridgeK5MinusEdgeGraph_lt_five_iff_of_ne_zero {u v : Fin 10}
    (hu : u ≠ 0) (hv : v ≠ 0) (hadj : bridgeK5MinusEdgeGraph.Adj u v) :
    u.val < 5 ↔ v.val < 5 := by
  rw [bridgeK5MinusEdgeGraph_adj] at hadj
  have hu0 : u.val ≠ 0 := fun h ↦ hu (Fin.ext h)
  have hv0 : v.val ≠ 0 := fun h ↦ hv (Fin.ext h)
  rcases hadj.2 with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
  · exact iff_of_true h1 h2
  · exact iff_of_false (by omega) (by omega)
  · exact absurd h1 hu0
  · exact absurd h2 hv0

private lemma bridgeK5MinusEdgeGraph_lt_five_of_walk_avoid_zero :
    ∀ {u v : (({0} : Set (Fin 10))ᶜ : Set (Fin 10))},
      (bridgeK5MinusEdgeGraph.induce ({0} : Set (Fin 10))ᶜ).Walk u v →
      u.1.val < 5 → v.1.val < 5
  | _, _, .nil, hu => hu
  | u, _, .cons (v := w) hadj p, hu =>
    bridgeK5MinusEdgeGraph_lt_five_of_walk_avoid_zero p
      ((bridgeK5MinusEdgeGraph_lt_five_iff_of_ne_zero u.2 w.2 hadj).mp hu)

/-- The vertex connectivity of `bridgeK5MinusEdgeGraph` is `1`. -/
theorem bridgeK5MinusEdgeGraph_vertexConnectivity :
    bridgeK5MinusEdgeGraph.vertexConnectivity = 1 := by
  refine vertexConnectivity_eq_of_isVertexConnected_of_not_succ
    bridgeK5MinusEdgeGraph_isVertexConnected_one fun h2 ↦ ?_
  rw [SimpleGraph.isVertexConnected_iff] at h2
  have hs_lt : ({0} : Set (Fin 10)).encard < (2 : ℕ) := by rw [Set.encard_singleton]; norm_num
  obtain ⟨p⟩ := h2.2 hs_lt ⟨1, by decide⟩ ⟨5, by decide⟩
  exact absurd (bridgeK5MinusEdgeGraph_lt_five_of_walk_avoid_zero p
    (show (1 : Fin 10).val < 5 by decide)) (show ¬ (5 : Fin 10).val < 5 by decide)

private def bridgePart : Fin 2 → Finset (Fin 10)
  | ⟨0, _⟩ => Finset.univ.filter (fun v : Fin 10 ↦ v.val < 5)
  | ⟨1, _⟩ => Finset.univ.filter (fun v : Fin 10 ↦ 5 ≤ v.val)

private def bridgePartIso (i : Fin 2) :
    (bridgeK5MinusEdgeGraph.induce (bridgePart i : Set (Fin 10))) ≃g k5MinusEdge :=
  match i with
  | ⟨0, _⟩ =>
    { toFun := fun x ↦ ⟨x.1.val, by simpa [bridgePart] using x.2⟩
      invFun := fun y ↦ ⟨⟨y.val, by omega⟩, by simp [bridgePart, y.isLt]⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by
        have ha : a.1.val < 5 := by simpa [bridgePart] using a.2
        have hb : b.1.val < 5 := by simpa [bridgePart] using b.2
        change k5MinusEdge.Adj ⟨a.1.val, ha⟩ ⟨b.1.val, hb⟩ ↔
          bridgeK5MinusEdgeGraph.Adj a.1 b.1
        rw [k5MinusEdge_adj, bridgeK5MinusEdgeGraph_adj]
        refine ⟨fun ⟨hne, hno⟩ ↦ ⟨fun h ↦ hne (Fin.ext (by simp [h])),
          Or.inl ⟨ha, hb, by simpa using hno⟩⟩, fun ⟨hne, h⟩ ↦
          ⟨fun hEq ↦ hne (Fin.ext (by simpa using congrArg Fin.val hEq)), ?_⟩⟩
        rcases h with ⟨_, _, hno⟩ | ⟨h1, _, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · simpa using hno
        · omega
        · omega
        · omega }
  | ⟨1, _⟩ =>
    { toFun := fun x ↦ ⟨x.1.val - 5, by
        have : 5 ≤ x.1.val := by simpa [bridgePart] using x.2
        omega⟩
      invFun := fun y ↦ ⟨⟨y.val + 5, by omega⟩, by simp [bridgePart]⟩
      left_inv := fun ⟨⟨v, _⟩, hx⟩ ↦ by
        have : 5 ≤ v := by simpa [bridgePart] using hx
        apply Subtype.ext; apply Fin.ext; dsimp; omega
      right_inv := fun ⟨_, _⟩ ↦ by apply Fin.ext; dsimp; omega
      map_rel_iff' := fun {a b} ↦ by
        have ha : 5 ≤ a.1.val := by simpa [bridgePart] using a.2
        have hb : 5 ≤ b.1.val := by simpa [bridgePart] using b.2
        change k5MinusEdge.Adj ⟨a.1.val - 5, by omega⟩ ⟨b.1.val - 5, by omega⟩ ↔
          bridgeK5MinusEdgeGraph.Adj a.1 b.1
        rw [k5MinusEdge_adj, bridgeK5MinusEdgeGraph_adj]
        refine ⟨fun ⟨hne, hno⟩ ↦ ⟨fun h ↦ hne (Fin.ext (by simp [h])),
          Or.inr (Or.inl ⟨ha, hb, fun hbad ↦ hno (by dsimp only; omega)⟩)⟩, fun ⟨hne, h⟩ ↦
          ⟨fun hEq ↦ hne (Fin.ext (by
            have hval := congrArg Fin.val hEq; dsimp only at hval; omega)), ?_⟩⟩
        rcases h with ⟨h1, _, _⟩ | ⟨_, _, hno⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · omega
        · exact fun hbad ↦ hno (by dsimp only at hbad; omega)
        · omega
        · omega }

/-- `bridgeK5MinusEdgeGraph.toDigraph` satisfies `LiteralJacksonCoverHyp` for `m = t = 2`. -/
theorem literalJacksonCoverHyp_bridgeK5MinusEdgeGraph :
    LiteralJacksonCoverHyp bridgeK5MinusEdgeGraph.toDigraph 2 2 := by
  have halpha : ∀ i : Fin 2,
      (bridgeK5MinusEdgeGraph.toDigraph.induce (bridgePart i : Set (Fin 10))).alphaTwo = 2 :=
    fun i ↦ by rw [alphaTwo_induce_toDigraph_of_iso (bridgePartIso i), k5MinusEdge_indepNum]
  have hconnP : ∀ i : Fin 2, TauCeti.vertexStrongConnectivity
      (bridgeK5MinusEdgeGraph.toDigraph.induce (bridgePart i : Set (Fin 10))).AdjHom = 3 :=
    fun i ↦ by rw [vertexStrongConnectivity_induce_toDigraph_of_iso (bridgePartIso i),
      k5MinusEdge_vertexConnectivity]
  rw [literalJacksonCoverHyp_iff]
  refine ⟨le_rfl, bridgePart,
    fun i ↦ bridgeK5MinusEdgeGraph.toDigraph.induce (bridgePart i : Set (Fin 10)),
    ?_, ?_, ?_, fun _ ↦ le_rfl, fun _ ↦ bridgeK5MinusEdgeGraph.isLoopless_toDigraph.induce _,
    fun _ ↦ bridgeK5MinusEdgeGraph.isSymmetric_toDigraph.induce _,
    fun i j _ ↦ by rw [halpha i, halpha j], fun i hi ↦ by omega,
    fun i ↦ Or.inr (by rw [halpha i, hconnP i]; norm_num), ?_⟩
  · intro i; fin_cases i
    · exact ⟨0, by simp [bridgePart]⟩
    · exact ⟨5, by simp [bridgePart]⟩
  · intro i j hne; fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · rw [Finset.disjoint_left]; intro v hv0 hv1
      simp only [bridgePart, Finset.mem_filter, Finset.mem_univ, true_and] at hv0 hv1; omega
    · rw [Finset.disjoint_left]; intro v hv1 hv0
      simp only [bridgePart, Finset.mem_filter, Finset.mem_univ, true_and] at hv0 hv1; omega
    · exact absurd rfl hne
  · intro v; by_cases hv : v.val < 5
    · exact ⟨0, by simp [bridgePart, hv]⟩
    · exact ⟨1, by simp [bridgePart]; omega⟩
  · have hconn :
        TauCeti.vertexStrongConnectivity bridgeK5MinusEdgeGraph.toDigraph.AdjHom = 1 := by
      rw [SimpleGraph.vertexStrongConnectivity_toDigraph,
        bridgeK5MinusEdgeGraph_vertexConnectivity]
    rw [hconn, Fin.sum_univ_two]
    change 2 * (((2 : ℤ) - 2 - (0 : ℕ)) *
        ((bridgeK5MinusEdgeGraph.toDigraph.induce (bridgePart 0 : Set (Fin 10))).alphaTwo : ℤ) +
        1 + (((2 : ℤ) - 2 - (1 : ℕ)) *
        ((bridgeK5MinusEdgeGraph.toDigraph.induce (bridgePart 1 : Set (Fin 10))).alphaTwo : ℤ) +
        1)) + ((2 : ℤ) - (2 : ℤ)) < ((1 : ℕ∞).toNat : ℤ)
    rw [halpha 0, halpha 1]; norm_num

/-- `bridgeK5MinusEdgeGraph.toDigraph` has no directed Hamilton cycle because vertex `0` separates
`{1, 2, 3, 4}` from `{5, 6, 7, 8, 9}`. -/
theorem not_hasDirectedHamiltonCycle_bridgeK5MinusEdgeGraph :
    ¬ bridgeK5MinusEdgeGraph.toDigraph.HasDirectedHamiltonCycle := by
  intro hham
  obtain ⟨ψ, hψ⟩ := Digraph.hasDirectedHamiltonCycle_iff.mp hham
  generalize hcard : Fintype.card (Fin 10) = n at ψ hψ
  have hn : n = 10 := hcard.symm.trans (Fintype.card_fin 10)
  subst hn
  have he : ∀ t : ZMod 10, bridgeK5MinusEdgeGraph.Adj (ψ t) (ψ (t + 1)) := fun t ↦ by
    simpa [SimpleGraph.toDigraph_adj] using hψ t
  let t₀ : ZMod 10 := ψ.symm 0
  have ht₀ : ψ t₀ = 0 := ψ.apply_symm_apply 0
  have hne0 : ∀ k : ℕ, 1 ≤ k → k < 10 → ψ (t₀ + (k : ZMod 10)) ≠ 0 := by
    intro k hk1 hk10 hEq
    have hk0 : (k : ZMod 10) = 0 := by
      simpa using congrArg (· - t₀) (ψ.injective (hEq.trans ht₀.symm))
    have hval : ((k : ZMod 10)).val = 0 := by simp [hk0]
    rw [ZMod.val_natCast_of_lt hk10] at hval; omega
  have hinv : ∀ k : ℕ, 1 ≤ k → k < 10 →
      ((ψ (t₀ + (k : ZMod 10))).val < 5 ↔ (ψ (t₀ + 1)).val < 5) := by
    intro k hk1 hk10
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp
      · have hadd : t₀ + ((m + 1 : ℕ) : ZMod 10) = (t₀ + (m : ZMod 10)) + 1 := by
          push_cast; ring
        have hadj : bridgeK5MinusEdgeGraph.Adj (ψ (t₀ + (m : ZMod 10)))
            (ψ (t₀ + ((m + 1 : ℕ) : ZMod 10))) := hadd ▸ he (t₀ + (m : ZMod 10))
        exact (bridgeK5MinusEdgeGraph_lt_five_iff_of_ne_zero
          (hne0 m (by omega) (by omega)) (hne0 (m + 1) (by omega) hk10) hadj).symm.trans
          (ih (by omega) (by omega))
  have hall : ∀ v : Fin 10, v ≠ 0 → (v.val < 5 ↔ (ψ (t₀ + 1)).val < 5) := by
    intro v hv
    let d : ZMod 10 := ψ.symm v - t₀
    have hd_ne : d ≠ 0 := fun hd0 ↦
      hv (by rw [← ψ.apply_symm_apply v, sub_eq_zero.mp hd0, ht₀])
    have hd_pos : 1 ≤ d.val := by
      by_contra h0; exact hd_ne ((ZMod.val_eq_zero d).mp (by omega))
    have hv_eq : ψ (t₀ + (d.val : ZMod 10)) = v := by
      rw [ZMod.natCast_zmod_val, add_sub_cancel, ψ.apply_symm_apply]
    have h := hinv d.val hd_pos (ZMod.val_lt d)
    rwa [hv_eq] at h
  exact absurd (((hall 1 (by decide)).trans (hall 5 (by decide)).symm).mp (by decide)) (by decide)

/-- Counterexample in the `m = t = 2` regime (`Fin 10`): a loopless symmetric digraph satisfying
`LiteralJacksonCoverHyp D 2 2` that has no directed Hamilton cycle. -/
theorem counterexample_literal_lemma_2_1_m2 :
    ∃ D : Digraph (Fin 10),
      D.IsLoopless ∧ LiteralJacksonCoverHyp D 2 2 ∧ ¬ D.HasDirectedHamiltonCycle :=
  ⟨bridgeK5MinusEdgeGraph.toDigraph,
    bridgeK5MinusEdgeGraph.isLoopless_toDigraph,
    literalJacksonCoverHyp_bridgeK5MinusEdgeGraph,
    not_hasDirectedHamiltonCycle_bridgeK5MinusEdgeGraph⟩

/-! ### Counterexample 2: Complete Bipartite Graph `K_{2,3}` (`m = t = 1`, `Fin 5`) -/

/-- The complete bipartite graph `K_{2,3}` on `Fin 5` with bipartition `{0, 1}` and `{2, 3, 4}`. -/
def k23Graph : SimpleGraph (Fin 5) where
  Adj u v := (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Definitional unfolding of `k23Graph`. -/
theorem k23Graph_def :
    k23Graph = SimpleGraph.mk
      (fun u v : Fin 5 ↦ (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2))
      ⟨fun _ _ h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩⟩
      ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ := by ext u v; rfl

/-- Adjacency characterization for `k23Graph`. -/
@[simp] theorem k23Graph_adj (u v : Fin 5) :
    k23Graph.Adj u v ↔ (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2) := .rfl

/-- The independence number of `K_{2,3}` is `3`. -/
theorem k23Graph_indepNum : k23Graph.indepNum = 3 := by
  apply le_antisymm
  · obtain ⟨s, hs, hcard⟩ := k23Graph.exists_isNIndepSet_indepNum
    by_cases hleft : ∃ a ∈ s, a.val < 2
    · obtain ⟨a, ha, ha_lt⟩ := hleft
      have hsub : s ⊆ ({0, 1} : Finset (Fin 5)) := fun b hb ↦ by
        have hb_lt : b.val < 2 := by
          by_contra hge
          exact hs ha hb (fun h ↦ by subst h; omega) (Or.inl ⟨ha_lt, by omega⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hle := Finset.card_le_card hsub
      have hpair : ({0, 1} : Finset (Fin 5)).card = 2 := by decide
      omega
    · push Not at hleft
      have hsub : s ⊆ ({2, 3, 4} : Finset (Fin 5)) := fun b hb ↦ by
        have := hleft b hb
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hle := Finset.card_le_card hsub
      have htri : ({2, 3, 4} : Finset (Fin 5)).card = 3 := by decide
      omega
  · have hind : k23Graph.IsIndepSet (({2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
      intro u hu v hv _ hadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rw [k23Graph_adj] at hadj
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> omega
    simpa [show ({2, 3, 4} : Finset (Fin 5)).card = 3 by decide] using hind.card_le_indepNum

/-- `K_{2,3}` is `2`-vertex-connected. -/
theorem k23Graph_isVertexConnected_two : k23Graph.IsVertexConnected 2 := by
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨by norm_num, fun s hs ↦ ?_⟩
  have hcardL : (({0, 1} : Finset (Fin 5)).card : ℕ∞) = 2 := by decide
  have hcardR : (({2, 3, 4} : Finset (Fin 5)).card : ℕ∞) = 3 := by decide
  obtain ⟨a, haL, has⟩ := exists_notMem_of_encard_lt (A := ({0, 1} : Finset (Fin 5)))
    (by simpa [hcardL] using hs)
  obtain ⟨b, hbR, hbs⟩ := exists_notMem_of_encard_lt (A := ({2, 3, 4} : Finset (Fin 5)))
    (lt_trans hs (by norm_num [hcardR]))
  have ha_lt : a.val < 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at haL
    rcases haL with rfl | rfl <;> decide
  have hb_ge : 2 ≤ b.val := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbR
    rcases hbR with rfl | rfl | rfl <;> decide
  have hab : (k23Graph.induce sᶜ).Adj ⟨a, has⟩ ⟨b, hbs⟩ := Or.inl ⟨ha_lt, hb_ge⟩
  have hreach_b : ∀ x : (sᶜ : Set (Fin 5)), (k23Graph.induce sᶜ).Reachable ⟨b, hbs⟩ x := by
    intro x
    by_cases hx : x.1.val < 2
    · exact SimpleGraph.Adj.reachable (show k23Graph.Adj b x.1 from Or.inr ⟨hb_ge, hx⟩)
    · exact hab.symm.reachable.trans (SimpleGraph.Adj.reachable
        (show k23Graph.Adj a x.1 from Or.inl ⟨ha_lt, by omega⟩))
  exact fun u v ↦ (hreach_b u).symm.trans (hreach_b v)

/-- The vertex connectivity of `K_{2,3}` is `2`. -/
theorem k23Graph_vertexConnectivity : k23Graph.vertexConnectivity = 2 := by
  refine vertexConnectivity_eq_of_isVertexConnected_of_not_succ
    k23Graph_isVertexConnected_two fun h3 ↦ ?_
  rw [SimpleGraph.isVertexConnected_iff] at h3
  let s : Set (Fin 5) := ({0, 1} : Finset (Fin 5))
  have hs_lt : s.encard < (3 : ℕ) := by
    have : s.encard = 2 := by
      change (({0, 1} : Finset (Fin 5)) : Set (Fin 5)).encard = 2
      rw [Set.encard_coe_eq_coe_finsetCard]; decide
    rw [this]; norm_num
  obtain ⟨p⟩ := h3.2 hs_lt ⟨2, by decide⟩ ⟨3, by decide⟩
  cases p with
  | @cons _ w _ hadj _ =>
    have hw_not : w.1 ∉ s := w.2
    have h0 : w.1 ≠ 0 := fun h ↦ hw_not (by simp [s, h])
    have h1 : w.1 ≠ 1 := fun h ↦ hw_not (by simp [s, h])
    have hadj' : k23Graph.Adj 2 w.1 := hadj
    rw [k23Graph_adj] at hadj'; omega

/-- `k23Graph.toDigraph` satisfies `LiteralJacksonCoverHyp` for `m = t = 1`. -/
theorem literalJacksonCoverHyp_k23Graph :
    LiteralJacksonCoverHyp k23Graph.toDigraph 1 1 := by
  rw [literalJacksonCoverHyp_iff]
  let part : Fin 1 → Finset (Fin 5) := fun _ ↦ Finset.univ
  have hiso : (k23Graph.induce ((Finset.univ : Finset (Fin 5)) : Set (Fin 5))) ≃g k23Graph :=
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, by simp⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have halpha :
      (k23Graph.toDigraph.induce ((Finset.univ : Finset (Fin 5)) : Set (Fin 5))).alphaTwo = 3 := by
    rw [alphaTwo_induce_toDigraph_of_iso hiso, k23Graph_indepNum]
  have hconn_ind : TauCeti.vertexStrongConnectivity
      (k23Graph.toDigraph.induce ((Finset.univ : Finset (Fin 5)) : Set (Fin 5))).AdjHom = 2 := by
    rw [vertexStrongConnectivity_induce_toDigraph_of_iso hiso, k23Graph_vertexConnectivity]
  have hconn : TauCeti.vertexStrongConnectivity k23Graph.toDigraph.AdjHom = 2 := by
    rw [SimpleGraph.vertexStrongConnectivity_toDigraph, k23Graph_vertexConnectivity]
  refine ⟨le_rfl, part, fun i ↦ k23Graph.toDigraph.induce (part i : Set (Fin 5)),
    fun _ ↦ ⟨0, by simp [part]⟩,
    fun i j hne ↦ by fin_cases i; fin_cases j; exact absurd rfl hne,
    fun _ ↦ ⟨0, by simp [part]⟩, fun _ ↦ le_rfl,
    fun _ ↦ k23Graph.isLoopless_toDigraph.induce _,
    fun _ ↦ k23Graph.isSymmetric_toDigraph.induce _,
    fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _),
    fun i hi ↦ by omega,
    fun _ ↦ Or.inr (by simp only [part]; rw [halpha, hconn_ind]; norm_num),
    by rw [hconn, Fin.sum_univ_one]; simp only [part]; rw [halpha]; norm_num⟩

/-- `k23Graph.toDigraph` has no directed Hamilton cycle by bipartite parity on five vertices. -/
theorem not_hasDirectedHamiltonCycle_k23Graph :
    ¬ k23Graph.toDigraph.HasDirectedHamiltonCycle := by
  intro hham
  obtain ⟨ψ, hψ⟩ := Digraph.hasDirectedHamiltonCycle_iff.mp hham
  generalize hcard : Fintype.card (Fin 5) = n at ψ hψ
  have hn : n = 5 := hcard.symm.trans (Fintype.card_fin 5)
  subst hn
  have hflip : ∀ t : ZMod 5, decide ((ψ (t + 1)).val < 2) = !decide ((ψ t).val < 2) := by
    intro t
    have hadj : k23Graph.Adj (ψ t) (ψ (t + 1)) := by simpa [SimpleGraph.toDigraph_adj] using hψ t
    rw [k23Graph_adj] at hadj
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [decide_eq_false (by omega), decide_eq_true h1]; rfl
    · rw [decide_eq_true h2, decide_eq_false (by omega)]; rfl
  have h1 : decide ((ψ 1).val < 2) = !decide ((ψ 0).val < 2) := by simpa using hflip 0
  have h2 : decide ((ψ 2).val < 2) = decide ((ψ 0).val < 2) := by
    have := hflip 1; rw [show (1 : ZMod 5) + 1 = 2 by decide, h1, Bool.not_not] at this; exact this
  have h3 : decide ((ψ 3).val < 2) = !decide ((ψ 0).val < 2) := by
    have := hflip 2; rw [show (2 : ZMod 5) + 1 = 3 by decide, h2] at this; exact this
  have h4 : decide ((ψ 4).val < 2) = decide ((ψ 0).val < 2) := by
    have := hflip 3; rw [show (3 : ZMod 5) + 1 = 4 by decide, h3, Bool.not_not] at this; exact this
  have h5 : decide ((ψ 0).val < 2) = !decide ((ψ 0).val < 2) := by
    have := hflip 4; rw [show (4 : ZMod 5) + 1 = 0 by decide, h4] at this; exact this
  cases h : decide ((ψ 0).val < 2) <;> simp at h5

/-- Counterexample in the `m = t = 1` regime (`Fin 5`): a loopless symmetric digraph satisfying
`LiteralJacksonCoverHyp D 1 1` that has no directed Hamilton cycle. -/
theorem counterexample_literal_lemma_2_1_m1 :
    ∃ D : Digraph (Fin 5),
      D.IsLoopless ∧ LiteralJacksonCoverHyp D 1 1 ∧ ¬ D.HasDirectedHamiltonCycle :=
  ⟨k23Graph.toDigraph,
    k23Graph.isLoopless_toDigraph,
    literalJacksonCoverHyp_k23Graph,
    not_hasDirectedHamiltonCycle_k23Graph⟩

/-! ### Negations of the Literal Integer Linking Statement -/

/-- The literal integer statement of the symmetric-cover linking lemma is false. -/
theorem not_literal_lemma_2_1 :
    ¬ (∀ (V : Type) [Fintype V] (D : Digraph V) (m t : ℕ),
      D.IsLoopless → LiteralJacksonCoverHyp D m t → D.HasDirectedHamiltonCycle) := by
  intro hall
  obtain ⟨D, hloop, hhyp, hnot⟩ := counterexample_literal_lemma_2_1_m2
  exact hnot (hall (Fin 10) D 2 2 hloop hhyp)

/-- Even when restricted to covers with `2 ≤ m` and `1 ≤ t`, the literal integer statement of the
symmetric-cover linking lemma remains false. -/
theorem not_literal_lemma_2_1_of_two_le_m :
    ¬ (∀ (V : Type) [Fintype V] (D : Digraph V) (m t : ℕ),
      2 ≤ m → 1 ≤ t → D.IsLoopless → LiteralJacksonCoverHyp D m t →
      D.HasDirectedHamiltonCycle) := by
  intro hall
  obtain ⟨D, hloop, hhyp, hnot⟩ := counterexample_literal_lemma_2_1_m2
  exact hnot (hall (Fin 10) D 2 2 (by omega) (by omega) hloop hhyp)

end Papers.arxiv_2606_08401
