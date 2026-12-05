module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_16921.OddCycleShortening

/-!
# Odd Ear Decompositions and Odd-Cycle Factor-Critical Partitions

Formalization of the odd ear decomposition, induced odd-cycle contraction, and odd-cycle
factor-critical partition theorems from Section 2.1 of Eli Berger and Ron Holzman,
"A sharp bound on the integrality gap in the 3-set cover problem" (`arXiv:2606.16921v1`).

## Main declarations

* Odd ear decompositions and cycle contraction:
  `Papers.arxiv_2606_16921.SimpleGraph.singletonSubgraph`,
  `Papers.arxiv_2606_16921.SimpleGraph.pathSubgraph`,
  `Papers.arxiv_2606_16921.SimpleGraph.cycleSubgraph`,
  `Papers.arxiv_2606_16921.SimpleGraph.IsOddEarSubgraph`,
  `IsOddEarSubgraph.verts_nonempty`, `IsOddEarSubgraph.isFactorCritical`,
  `IsFactorCritical.exists_isOddEarSubgraph_top`,
  `Papers.arxiv_2606_16921.SimpleGraph.IsFactorCritical.exists_isInducedOddCycle_contract`.
* Odd-cycle factor-critical partitions:
  `Papers.arxiv_2606_16921.SimpleGraph.IsOddCyclePartition`,
  `isOddCyclePartition_def`, `isOddCyclePartition_iff`, `IsOddCyclePartition.isFactorCritical`,
  `IsFactorCritical.exists_isOddCyclePartition`,
  `Papers.arxiv_2606_16921.SimpleGraph.isFactorCritical_iff_exists_odd_cycle_partition`.

## Source correspondence

Corresponds to the second half of Section 2.1 of `3_cover.tex`
(`arXiv:2606.16921v1`): Lemma `\label{lem:Ind}`
(`IsFactorCritical.exists_isInducedOddCycle_contract`) and Lemma `\label{lem:Odd}`
(`isFactorCritical_iff_exists_odd_cycle_partition`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_16921

namespace SimpleGraph

open Finset _root_.SimpleGraph

private lemma fin_val_add_one {n : ℕ} [NeZero n] (k : Fin n) (hk : k.1 + 1 < n) :
    (k + 1).1 = k.1 + 1 := by
  change (k.1 + 1 % n) % n = k.1 + 1
  rw [Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt hk]

private lemma fin_val_add_one_eq_zero {n : ℕ} [NeZero n] (k : Fin n) (hk : k.1 + 1 = n) :
    (k + 1).1 = 0 := by
  change (k.1 + 1 % n) % n = 0; by_cases hn1 : n = 1
  · subst hn1; simp
  · rw [Nat.mod_eq_of_lt (show 1 < n by omega), hk, Nat.mod_self]

/-! ### 1. Perfect-Matching Transport Helpers -/

section MatchingHelpers

variable {V : Type*}

/-- Transport a perfect matching across a graph isomorphism given by explicit maps. -/
private lemma exists_isPerfectMatching_of_bij {W₁ W₂ : Type*}
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (toFun : W₁ → W₂) (invFun : W₂ → W₁)
    (left_inv : ∀ x, invFun (toFun x) = x) (right_inv : ∀ y, toFun (invFun y) = y)
    (map_adj : ∀ x y, G₂.Adj (toFun x) (toFun y) ↔ G₁.Adj x y)
    (h : ∃ M : G₁.Subgraph, M.IsPerfectMatching) : ∃ M : G₂.Subgraph, M.IsPerfectMatching :=
  (exists_isPerfectMatching_iff_of_iso
    { toEquiv := { toFun, invFun, left_inv, right_inv }, map_rel_iff' := map_adj _ _ }).mp h

/-- Transport a perfect matching between induced subgraphs via `.1`-preserving subtype maps. -/
private lemma exists_isPerfectMatching_induce_equiv {G : SimpleGraph V} {S T : Set V}
    (toFun : S → T) (invFun : T → S) (h1 : ∀ x, (toFun x).1 = x.1) (h2 : ∀ y, (invFun y).1 = y.1)
    (h : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) :
    ∃ M : (G.induce T).Subgraph, M.IsPerfectMatching :=
  exists_isPerfectMatching_of_bij toFun invFun (fun x ↦ Subtype.ext ((h2 _).trans (h1 x)))
    (fun y ↦ Subtype.ext ((h1 _).trans (h2 y))) (fun x y ↦ by simp [h1 x, h1 y]) h

/-- Transport a perfect matching across an equality of vertex sets. -/
private lemma exists_isPerfectMatching_induce_congr {W : Type*} {G : SimpleGraph W} {S T : Set W}
    (hST : S = T) (h : ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching) :
    ∃ M : (G.induce T).Subgraph, M.IsPerfectMatching := hST ▸ h

/-- Construct a perfect matching on `G` from a symmetric relation with unique neighbors. -/
private lemma exists_isPerfectMatching_of_rel {W : Type*} {G : SimpleGraph W}
    (R : W → W → Prop) (hsub : ∀ x y, R x y → G.Adj x y)
    (hsym : ∀ x y, R x y → R y x) (huniq : ∀ x, ∃! y, R x y) :
    ∃ M : G.Subgraph, M.IsPerfectMatching :=
  ⟨{ verts := Set.univ, Adj := R, adj_sub := hsub _ _, edge_vert := fun _ ↦ trivial,
     symm := ⟨fun _ _ h ↦ hsym _ _ h⟩ }, Subgraph.isPerfectMatching_iff.mpr huniq⟩

/-- Combine perfect matchings on two disjoint sets `A` and `B` into one on `A ∪ B`. -/
private lemma exists_isPerfectMatching_union_of_disjoint {W : Type*} {G : SimpleGraph W}
    {A B : Set W} (hdisj : Disjoint A B)
    (hA : ∃ M : (G.induce A).Subgraph, M.IsPerfectMatching)
    (hB : ∃ M : (G.induce B).Subgraph, M.IsPerfectMatching) :
    ∃ M : (G.induce (A ∪ B)).Subgraph, M.IsPerfectMatching := by
  classical
  obtain ⟨MA, hMA⟩ := hA; obtain ⟨MB, hMB⟩ := hB; refine exists_isPerfectMatching_of_rel
    (fun x y ↦ (∃ (hxA : x.1 ∈ A) (hyA : y.1 ∈ A), MA.Adj ⟨x.1, hxA⟩ ⟨y.1, hyA⟩) ∨
               (∃ (hxB : x.1 ∈ B) (hyB : y.1 ∈ B), MB.Adj ⟨x.1, hxB⟩ ⟨y.1, hyB⟩))
    (by rintro x y (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact h.adj_sub)
    (by rintro x y (⟨a, b, h⟩ | ⟨a, b, h⟩) <;> [exact Or.inl ⟨b, a, h.symm⟩;
          exact Or.inr ⟨b, a, h.symm⟩]) fun x ↦ ?_
  rcases x.2 with hxA | hxB
  · obtain ⟨y, hy, hyu⟩ := Subgraph.isPerfectMatching_iff.mp hMA ⟨x.1, hxA⟩
    exact ⟨⟨y.1, Or.inl y.2⟩, Or.inl ⟨hxA, y.2, hy⟩, fun z hz ↦ hz.elim
      (fun ⟨_, hzA, hzw⟩ ↦ Subtype.ext (congrArg (Subtype.val : A → W) (hyu ⟨z.1, hzA⟩ hzw)))
      fun ⟨hxB, _, _⟩ ↦ (Set.disjoint_left.mp hdisj hxA hxB).elim⟩
  · obtain ⟨y, hy, hyu⟩ := Subgraph.isPerfectMatching_iff.mp hMB ⟨x.1, hxB⟩
    exact ⟨⟨y.1, Or.inr y.2⟩, Or.inr ⟨hxB, y.2, hy⟩, fun z hz ↦ hz.elim
      (fun ⟨hxA, _, _⟩ ↦ (Set.disjoint_left.mp hdisj hxA hxB).elim)
      fun ⟨_, hzB, hzw⟩ ↦ Subtype.ext (congrArg (Subtype.val : B → W) (hyu ⟨z.1, hzB⟩ hzw))⟩

/-- A single edge `{x, y}` induces a subgraph with a perfect matching. -/
private lemma exists_isPerfectMatching_pair {W : Type*} {G : SimpleGraph W} {x y : W}
    (hadj : G.Adj x y) : ∃ M : (G.induce ({x, y} : Set W)).Subgraph, M.IsPerfectMatching :=
  exists_isPerfectMatching_of_rel (fun a b ↦ a ≠ b)
    (by rintro ⟨a, ha⟩ ⟨b, hb⟩ hne; rcases ha with rfl | rfl <;>
        rcases hb with rfl | rfl <;> first | exact (hne rfl).elim | exact hadj | exact hadj.symm)
    (fun _ _ h ↦ h.symm) fun ⟨a, ha⟩ ↦ by
      rcases ha with rfl | rfl
      · exact ⟨⟨y, Or.inr rfl⟩, fun h ↦ G.ne_of_adj hadj (congrArg Subtype.val h),
          fun ⟨z, hz⟩ hne ↦ hz.elim (fun h ↦ (hne (Subtype.ext h.symm)).elim)
            (fun h ↦ Subtype.ext h)⟩
      · exact ⟨⟨x, Or.inl rfl⟩, fun h ↦ G.ne_of_adj hadj (congrArg Subtype.val h).symm,
          fun ⟨z, hz⟩ hne ↦ hz.elim (fun h ↦ Subtype.ext h)
            (fun h ↦ (hne (Subtype.ext h.symm)).elim)⟩

/-- Given an injective sequence `f : Fin (2 * r) → V` of adjacent pairs
`G.Adj (f ⟨2 * t, _⟩) (f ⟨2 * t + 1, _⟩)`, `G.induce (Set.range f)` has a perfect matching. -/
private lemma exists_isPerfectMatching_of_even_pairs {G : SimpleGraph V} {r : ℕ}
    {f : Fin (2 * r) → V} (hinj : Function.Injective f)
    (hadj : ∀ (t : ℕ) (ht : 2 * t + 1 < 2 * r), G.Adj (f ⟨2 * t, by omega⟩) (f ⟨2 * t + 1, ht⟩)) :
    ∃ M : (G.induce (Set.range f)).Subgraph, M.IsPerfectMatching := by
  induction r with
  | zero => exact ⟨⊥, Subgraph.isPerfectMatching_iff.mpr fun ⟨_, ⟨j, _⟩⟩ ↦ Fin.elim0 j⟩
  | succ r ih =>
    let f' : Fin (2 * r) → V := fun s ↦ f ⟨s.1, by omega⟩
    have hsplit : Set.range f' ∪ {f ⟨2 * r, by omega⟩, f ⟨2 * r + 1, by omega⟩} = Set.range f := by
      ext v; simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, f']
      refine ⟨by rintro (⟨s, hs⟩ | h | h) <;>
          [exact ⟨⟨s.1, by omega⟩, hs⟩; exact ⟨⟨2 * r, by omega⟩, h.symm⟩;
           exact ⟨⟨2 * r + 1, by omega⟩, h.symm⟩], fun ⟨j, hj⟩ ↦ ?_⟩
      subst hj; have hj2 := j.2; by_cases h1 : j.1 = 2 * r
      · exact Or.inr (Or.inl (congrArg f (Fin.ext h1)))
      · by_cases h2 : j.1 = 2 * r + 1
        · exact Or.inr (Or.inr (congrArg f (Fin.ext h2)))
        · exact Or.inl ⟨⟨j.1, by omega⟩, rfl⟩
    exact exists_isPerfectMatching_induce_congr hsplit
      (exists_isPerfectMatching_union_of_disjoint
        (Set.disjoint_left.mpr fun v hv1 hv2 ↦ by
          obtain ⟨s, rfl⟩ := hv1; have hs2 := s.2
          rcases hv2 with h | h <;> have := congrArg Fin.val (hinj h) <;> dsimp at this <;> omega)
        (ih (fun a b h ↦ Fin.ext (congrArg (Fin.val : Fin (2 * r + 2) → ℕ) (hinj h)))
          fun t ht ↦ hadj t (by omega))
        (exists_isPerfectMatching_pair (hadj r (by omega))))

/-- Equivalence between `({⟨w, hw⟩} : Set S)ᶜ` and `S \ {w}` preserving the induced graph. -/
private lemma exists_isPerfectMatching_compl_singleton_iff {G : SimpleGraph V} {S : Set V}
    {w : V} (hw : w ∈ S) :
    (∃ M : ((G.induce S).induce ({(⟨w, hw⟩ : S)}ᶜ : Set S)).Subgraph, M.IsPerfectMatching) ↔
      ∃ M : (G.induce (S \ {w})).Subgraph, M.IsPerfectMatching :=
  ⟨exists_isPerfectMatching_of_bij (fun x ↦ ⟨x.1.1, ⟨x.1.2, fun h ↦ x.2 (Subtype.ext h)⟩⟩)
      (fun x ↦ ⟨⟨x.1, x.2.1⟩, fun h ↦ x.2.2 (congrArg (Subtype.val : S → V) h)⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl),
   exists_isPerfectMatching_of_bij (fun x ↦ ⟨⟨x.1, x.2.1⟩, fun h ↦ x.2.2 (congrArg Subtype.val h)⟩)
      (fun x ↦ ⟨x.1.1, ⟨x.1.2, fun h ↦ x.2 (Subtype.ext h)⟩⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl)⟩

/-- Transport a near-perfect matching of `G.induce S` avoiding `w ∈ S` to `G.induce (S \ {w})`. -/
private lemma IsFactorCritical.exists_isPerfectMatching_sdiff_singleton {G : SimpleGraph V}
    {S : Set V} (hfc : (G.induce S).IsFactorCritical) {w : V} (hw : w ∈ S) :
    ∃ M : (G.induce (S \ {w})).Subgraph, M.IsPerfectMatching :=
  (exists_isPerfectMatching_compl_singleton_iff hw).mp (hfc ⟨w, hw⟩)

end MatchingHelpers

/-! ### 2. Odd Ear Decompositions and Contraction of Induced Odd Cycles (`lem:Ind`) -/

section OddEarAndContraction

variable {V : Type*}

/-- Subgraph consisting of a single isolated vertex `v`. -/
def singletonSubgraph (G : SimpleGraph V) (v : V) : G.Subgraph where
  verts := {v}; Adj _ _ := False; adj_sub h := h.elim; edge_vert h := h.elim
  symm := ⟨fun _ _ h ↦ h.elim⟩

/-- Subgraph spanned by an odd path `p : Fin (2 * k + 2) → V` of length `2 * k + 1` in `G`. -/
def pathSubgraph (G : SimpleGraph V) (k : ℕ) (p : Fin (2 * k + 2) → V)
    (hp : ∀ i : Fin (2 * k + 1), G.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩)) :
    G.Subgraph where
  verts := Set.range p
  Adj u w := ∃ i : Fin (2 * k + 1), (u = p ⟨i.1, by omega⟩ ∧ w = p ⟨i.1 + 1, by omega⟩) ∨
    (u = p ⟨i.1 + 1, by omega⟩ ∧ w = p ⟨i.1, by omega⟩)
  adj_sub := by rintro u w ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> [exact hp i; exact (hp i).symm]
  edge_vert := by rintro u w ⟨i, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> exact ⟨_, rfl⟩
  symm := ⟨by rintro u w ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    [exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩; exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩]⟩

/-- Subgraph spanned by an odd cycle `c : Fin (2 * k + 3) → V` of length `2 * k + 3` in `G`. -/
def cycleSubgraph (G : SimpleGraph V) (k : ℕ) (c : Fin (2 * k + 3) → V)
    (hc : IsOddCycle G k c) : G.Subgraph where
  verts := Set.range c
  Adj u w := ∃ i : Fin (2 * k + 3), (u = c i ∧ w = c (i + 1)) ∨ (u = c (i + 1) ∧ w = c i)
  adj_sub := by
    rintro u w ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> [exact hc.adj_succ i; exact (hc.adj_succ i).symm]
  edge_vert := by rintro u w ⟨i, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> exact ⟨_, rfl⟩
  symm := ⟨by rintro u w ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    [exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩; exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩]⟩

/-- Inductive predicate characterizing subgraphs `H : G.Subgraph` admitting Lovász's odd ear
decomposition: starting from a single vertex and successively attaching either an odd path
sharing only its two endpoints with the previous subgraph, or an odd cycle sharing a single
vertex with the previous subgraph. -/
inductive IsOddEarSubgraph (G : SimpleGraph V) : G.Subgraph → Prop
  | base (v : V) : IsOddEarSubgraph G (singletonSubgraph G v)
  | addPath {H : G.Subgraph} (hH : IsOddEarSubgraph G H) (k : ℕ) (p : Fin (2 * k + 2) → V)
      (hinj : Function.Injective p)
      (hp : ∀ i : Fin (2 * k + 1), G.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩))
      (hp0 : p 0 ∈ H.verts) (hplast : p (Fin.last (2 * k + 1)) ∈ H.verts)
      (hpint : ∀ j : Fin (2 * k + 2), j ≠ 0 → j ≠ Fin.last (2 * k + 1) → p j ∉ H.verts)
      (hpedge : ∀ i : Fin (2 * k + 1), ¬ H.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩)) :
      IsOddEarSubgraph G (H ⊔ pathSubgraph G k p hp)
  | addCycle {H : G.Subgraph} (hH : IsOddEarSubgraph G H) (k : ℕ) (c : Fin (2 * k + 3) → V)
      (hc : IsOddCycle G k c) (hc0 : c 0 ∈ H.verts)
      (hcint : ∀ j : Fin (2 * k + 3), j ≠ 0 → c j ∉ H.verts) :
      IsOddEarSubgraph G (H ⊔ cycleSubgraph G k c hc)

lemma IsOddEarSubgraph.verts_nonempty {G : SimpleGraph V} {H : G.Subgraph}
    (hH : IsOddEarSubgraph G H) : H.verts.Nonempty := by
  induction hH with
  | base v => exact ⟨v, rfl⟩
  | addPath _ _ _ _ _ hp0 _ _ _ => exact ⟨_, Or.inl hp0⟩
  | addCycle _ _ _ _ hc0 _ => exact ⟨_, Or.inl hc0⟩

/-- Transport a perfect matching on `H.coe.induce S` to `G.induce (Subtype.val '' S)`. -/
private lemma exists_isPerfectMatching_induce_of_subgraph {G : SimpleGraph V} {H : G.Subgraph}
    {S : Set H.verts} (hM : ∃ M : (H.coe.induce S).Subgraph, M.IsPerfectMatching) :
    ∃ M : (G.induce (Subtype.val '' S)).Subgraph, M.IsPerfectMatching := by
  classical
  obtain ⟨M₀, hM₀⟩ := hM
  refine exists_isPerfectMatching_of_rel (G := G.induce (Subtype.val '' S))
    (fun x y ↦ ∃ (hxH : x.1 ∈ H.verts) (hyH : y.1 ∈ H.verts)
      (hxS : (⟨x.1, hxH⟩ : H.verts) ∈ S) (hyS : (⟨y.1, hyH⟩ : H.verts) ∈ S),
      M₀.Adj ⟨⟨x.1, hxH⟩, hxS⟩ ⟨⟨y.1, hyH⟩, hyS⟩)
    (fun _ _ ⟨_, _, _, _, hadj⟩ ↦ hadj.adj_sub.adj_sub)
    (fun _ _ ⟨hxH, hyH, hxS, hyS, hadj⟩ ↦ ⟨hyH, hxH, hyS, hxS, hadj.symm⟩) fun x ↦ ?_
  obtain ⟨⟨u, huH⟩, huS, hux⟩ := x.2; dsimp at hux; cases hux
  obtain ⟨y, hy, hyu⟩ := Subgraph.isPerfectMatching_iff.mp hM₀ ⟨⟨x.1, huH⟩, huS⟩
  exact ⟨⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩, ⟨huH, y.1.2, huS, y.2, hy⟩, fun z ⟨_, hzH, _, hzS, hzw⟩ ↦
    Subtype.ext (congrArg (fun a : S ↦ a.1.1) (hyu ⟨⟨z.1, hzH⟩, hzS⟩ hzw))⟩

/-- Combine perfect matchings on `H₁.coe.induce S₁` and `H₂.coe.induce S₂` into a perfect
matching on `(H₁ ⊔ H₂).coe.induce T` whenever `Subtype.val '' S₁` and `Subtype.val '' S₂` are
disjoint sets in `V` whose union equals `Subtype.val '' T`. -/
private lemma exists_isPerfectMatching_sup_coe {G : SimpleGraph V} {H₁ H₂ : G.Subgraph}
    {S₁ : Set H₁.verts} {S₂ : Set H₂.verts} {T : Set (H₁ ⊔ H₂).verts}
    (hdisj : Disjoint (Subtype.val '' S₁) (Subtype.val '' S₂))
    (hunion : Subtype.val '' S₁ ∪ Subtype.val '' S₂ = Subtype.val '' T)
    (hM₁ : ∃ M : (H₁.coe.induce S₁).Subgraph, M.IsPerfectMatching)
    (hM₂ : ∃ M : (H₂.coe.induce S₂).Subgraph, M.IsPerfectMatching) :
    ∃ M : ((H₁ ⊔ H₂).coe.induce T).Subgraph, M.IsPerfectMatching := by
  classical
  obtain ⟨M₁, hM₁⟩ := hM₁; obtain ⟨M₂, hM₂⟩ := hM₂
  let R (K : G.Subgraph) (SK : Set K.verts) (MK : (K.coe.induce SK).Subgraph)
      (a b : (H₁ ⊔ H₂).verts) : Prop :=
    ∃ (ha : a.1 ∈ K.verts) (hb : b.1 ∈ K.verts) (haS : ⟨a.1, ha⟩ ∈ SK) (hbS : ⟨b.1, hb⟩ ∈ SK),
      MK.Adj ⟨⟨a.1, ha⟩, haS⟩ ⟨⟨b.1, hb⟩, hbS⟩
  have hstep : ∀ {K : G.Subgraph} {SK : Set K.verts} (MK : (K.coe.induce SK).Subgraph),
      MK.IsPerfectMatching → (∀ y : SK, y.1.1 ∈ Subtype.val '' T) →
      ∀ (x : T) (hu : x.1.1 ∈ K.verts) (huS : ⟨x.1.1, hu⟩ ∈ SK),
        ∃ w : T, R K SK MK x.1 w.1 ∧ ∀ z : T, R K SK MK x.1 z.1 → z = w := by
    intro K SK MK hMK hsub x hu huS
    obtain ⟨y, hy, hyu⟩ := Subgraph.isPerfectMatching_iff.mp hMK ⟨⟨x.1.1, hu⟩, huS⟩
    obtain ⟨w, hwT, hwy⟩ := hsub y
    have hyK : w.1 ∈ K.verts := hwy.symm ▸ y.1.2; have hyS : ⟨w.1, hyK⟩ ∈ SK := by convert y.2
    have hy' : MK.Adj ⟨⟨x.1.1, hu⟩, huS⟩ ⟨⟨w.1, hyK⟩, hyS⟩ := by convert hy using 2; ext; exact hwy
    exact ⟨⟨w, hwT⟩, ⟨hu, hyK, huS, hyS, hy'⟩, fun z ⟨_, hzK, _, hzS, hzw⟩ ↦ Subtype.ext
      (Subtype.ext ((congrArg (fun a : SK ↦ a.1.1) (hyu ⟨⟨z.1.1, hzK⟩, hzS⟩ hzw)).trans hwy.symm))⟩
  refine exists_isPerfectMatching_of_rel (fun x y ↦ R H₁ S₁ M₁ x.1 y.1 ∨ R H₂ S₂ M₂ x.1 y.1)
    (by rintro x y (⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩) <;> [exact Or.inl h.adj_sub;
          exact Or.inr h.adj_sub])
    (by rintro x y (⟨ha, hb, haS, hbS, h⟩ | ⟨ha, hb, haS, hbS, h⟩) <;>
          [exact Or.inl ⟨hb, ha, hbS, haS, h.symm⟩; exact Or.inr ⟨hb, ha, hbS, haS, h.symm⟩])
    fun x ↦ ?_
  rcases (hunion ▸ ⟨x.1, x.2, rfl⟩ : x.1.1 ∈ Subtype.val '' S₁ ∪ Subtype.val '' S₂) with
    ⟨⟨u, hu₁⟩, huS, hux⟩ | ⟨⟨u, hu₂⟩, huS, hux⟩ <;> dsimp at hux <;> cases hux
  · obtain ⟨w, hw, hwu⟩ := hstep M₁ hM₁ (fun y ↦ hunion ▸ Or.inl ⟨y.1, y.2, rfl⟩) x hu₁ huS
    exact ⟨w, Or.inl hw, fun z hz ↦ hz.elim (hwu z) fun ⟨_, _, hzS₂, _, _⟩ ↦
      (Set.disjoint_left.mp hdisj ⟨⟨x.1.1, hu₁⟩, huS, rfl⟩ ⟨⟨x.1.1, _⟩, hzS₂, rfl⟩).elim⟩
  · obtain ⟨w, hw, hwu⟩ := hstep M₂ hM₂ (fun y ↦ hunion ▸ Or.inr ⟨y.1, y.2, rfl⟩) x hu₂ huS
    exact ⟨w, Or.inr hw, fun z hz ↦ hz.elim (fun ⟨hx₁, _, hzS₁, _, _⟩ ↦
      (Set.disjoint_left.mp hdisj ⟨⟨x.1.1, hx₁⟩, hzS₁, rfl⟩ ⟨⟨x.1.1, hu₂⟩, huS, rfl⟩).elim) (hwu z)⟩

/-- Deleting any vertex `c i` from `cycleSubgraph` leaves an induced subgraph with a perfect
matching using only cycle edges. -/
private lemma exists_isPerfectMatching_cycleSubgraph_erase_idx {G : SimpleGraph V} {k : ℕ}
    {c : Fin (2 * k + 3) → V} (hc : IsOddCycle G k c) (i : Fin (2 * k + 3)) :
    ∃ M : ((cycleSubgraph G k c hc).coe.induce
      {x : (cycleSubgraph G k c hc).verts | x.1 ≠ c i}).Subgraph, M.IsPerfectMatching := by
  let C := cycleSubgraph G k c hc
  let f : Fin (2 * (k + 1)) → C.verts := fun s ↦ ⟨c (i + ⟨s.1 + 1, by omega⟩), ⟨_, rfl⟩⟩
  have hfinj : Function.Injective f := fun a b h ↦ Fin.ext (by
    have hv := congrArg Fin.val (add_left_cancel (hc.injective (congrArg Subtype.val h)))
    dsimp at hv; omega)
  have hfrange : Set.range f = {x : C.verts | x.1 ≠ c i} := by
    ext ⟨v, ⟨j, rfl⟩⟩; simp only [Set.mem_range, Set.mem_ofPred_eq, f]; refine ⟨?_, fun hne ↦ ?_⟩
    · rintro ⟨s, hs⟩ hci; have hv := congrArg Fin.val (add_left_cancel
        ((hc.injective ((congrArg Subtype.val hs).trans hci)).trans (add_zero i).symm))
      change s.1 + 1 = 0 at hv; omega
    · have hpos : 0 < (j - i).1 := Nat.pos_of_ne_zero fun h ↦
        hne (congrArg c (sub_eq_zero.mp (Fin.ext h)))
      exact ⟨⟨(j - i).1 - 1, by omega⟩, Subtype.ext (by
        rw [show (⟨(j - i).1 - 1 + 1, by omega⟩ : Fin (2 * k + 3)) = j - i from
          Fin.ext (by dsimp; omega), add_sub_cancel])⟩
  exact exists_isPerfectMatching_induce_congr hfrange
    (exists_isPerfectMatching_of_even_pairs hfinj fun t ht ↦ by
      have h1 : (⟨(⟨2 * t + 1, ht⟩ : Fin (2 * (k + 1))).1 + 1, by omega⟩ : Fin (2 * k + 3)) =
          (⟨2 * t + 1, by omega⟩ : Fin (2 * k + 3)) + 1 :=
        Fin.ext (by dsimp; rw [fin_val_add_one ⟨2 * t + 1, by omega⟩ (by dsimp; omega)])
      exact ⟨i + ⟨2 * t + 1, by omega⟩,
        Or.inl ⟨rfl, congrArg c ((congrArg (i + ·) h1).trans (add_assoc i _ 1).symm)⟩⟩)

/-- Helper: two disjoint consecutive even-length segments along `pathSubgraph` yield a perfect
matching on any subset `S` characterized by membership in the two index intervals. -/
private lemma exists_isPerfectMatching_path_two_segments {G : SimpleGraph V} {k : ℕ}
    {p : Fin (2 * k + 2) → V} (hinj : Function.Injective p)
    (hp : ∀ i : Fin (2 * k + 1), G.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩))
    (a₁ r₁ a₂ r₂ : ℕ) (h12 : a₁ + 2 * r₁ ≤ a₂) (hb2 : a₂ + 2 * r₂ ≤ 2 * k + 2)
    (S : Set (pathSubgraph G k p hp).verts)
    (hS : ∀ q : Fin (2 * k + 2), (⟨p q, ⟨q, rfl⟩⟩ : (pathSubgraph G k p hp).verts) ∈ S ↔
      (a₁ ≤ q.1 ∧ q.1 < a₁ + 2 * r₁) ∨ (a₂ ≤ q.1 ∧ q.1 < a₂ + 2 * r₂)) :
    ∃ M : ((pathSubgraph G k p hp).coe.induce S).Subgraph, M.IsPerfectMatching := by
  let P := pathSubgraph G k p hp
  let seg (off r : ℕ) (hb : off + 2 * r ≤ 2 * k + 2) : Set P.verts :=
    Set.range fun s : Fin (2 * r) ↦ ⟨p ⟨off + s.1, by omega⟩, ⟨_, rfl⟩⟩
  have hseg : ∀ (off r : ℕ) (hb : off + 2 * r ≤ 2 * k + 2),
      ∃ M : (P.coe.induce (seg off r hb)).Subgraph, M.IsPerfectMatching := fun off r hb ↦
    exists_isPerfectMatching_of_even_pairs (fun a b h ↦ Fin.ext (by
        have h' := congrArg Fin.val (hinj (congrArg Subtype.val h)); dsimp at h'; omega))
      fun t ht ↦ ⟨⟨off + 2 * t, by omega⟩, Or.inl ⟨rfl, by dsimp; congr 2⟩⟩
  have hdisj : Disjoint (seg a₁ r₁ (by omega)) (seg a₂ r₂ hb2) :=
    Set.disjoint_left.mpr fun _ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ ↦ by
      have hs1 := s₁.2; have hs2 := s₂.2
      have h' := congrArg Fin.val (hinj (congrArg Subtype.val (hs₁.trans hs₂.symm)))
      dsimp at h'; omega
  have hunion : seg a₁ r₁ (by omega) ∪ seg a₂ r₂ hb2 = S := by
    ext ⟨v, ⟨q, rfl⟩⟩; have hq2 := q.2; rw [hS q]; simp only [Set.mem_union, seg, Set.mem_range]
    exact ⟨by rintro (⟨s, hs⟩ | ⟨s, hs⟩) <;>
        (have hs2 := s.2; have h' := congrArg Fin.val (hinj (congrArg Subtype.val hs)).symm
         dsimp at h'; omega),
      fun h ↦ h.elim (fun ⟨hlo, _⟩ ↦ Or.inl ⟨⟨q.1 - a₁, by omega⟩,
          Subtype.ext (congrArg p (Fin.ext (by dsimp; omega)))⟩)
        (fun ⟨hlo, _⟩ ↦ Or.inr ⟨⟨q.1 - a₂, by omega⟩,
          Subtype.ext (congrArg p (Fin.ext (by dsimp; omega)))⟩)⟩
  exact exists_isPerfectMatching_induce_congr hunion
    (exists_isPerfectMatching_union_of_disjoint hdisj (hseg a₁ r₁ (by omega)) (hseg a₂ r₂ hb2))

/-- In an injective odd path `p : Fin (2 * k + 2) → V`, the `2 * k` internal vertices admit a
perfect matching using edges of `pathSubgraph`. -/
private lemma exists_isPerfectMatching_path_interior {G : SimpleGraph V} {k : ℕ}
    {p : Fin (2 * k + 2) → V} (hinj : Function.Injective p)
    (hp : ∀ i : Fin (2 * k + 1), G.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩)) :
    ∃ M : ((pathSubgraph G k p hp).coe.induce
      {x : (pathSubgraph G k p hp).verts | x.1 ≠ p 0 ∧ x.1 ≠ p (Fin.last (2 * k + 1))}).Subgraph,
      M.IsPerfectMatching := by
  refine exists_isPerfectMatching_path_two_segments hinj hp 1 k (2 * k + 1) 0 (by omega) (by omega)
    _ fun q ↦ ?_
  have hq := q.2; have h0 : (0 : Fin (2 * k + 2)).1 = 0 := rfl
  have hl : (Fin.last (2 * k + 1)).1 = 2 * k + 1 := Fin.val_last _
  change p q ≠ p 0 ∧ p q ≠ p (Fin.last (2 * k + 1)) ↔ _
  simp only [ne_eq, hinj.eq_iff, Fin.ext_iff, h0, hl]; omega

/-- Deleting an internal vertex `p j` (`0 < j.1 < 2 * k + 1`) from an odd path leaves a perfect
matching in `pathSubgraph` that avoids either `p 0` (if `j.1` is odd) or `p (Fin.last _)`
(if `j.1` is even). -/
private lemma exists_isPerfectMatching_path_erase_interior {G : SimpleGraph V} {k : ℕ}
    {p : Fin (2 * k + 2) → V} (hinj : Function.Injective p)
    (hp : ∀ i : Fin (2 * k + 1), G.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩))
    {j : Fin (2 * k + 2)} (hj0 : j ≠ 0) (hjl : j ≠ Fin.last (2 * k + 1)) :
    ∃ w : V, (w = p 0 ∨ w = p (Fin.last (2 * k + 1))) ∧ ∃ M : ((pathSubgraph G k p hp).coe.induce
        {x : (pathSubgraph G k p hp).verts | x.1 ≠ w ∧ x.1 ≠ p j}).Subgraph,
        M.IsPerfectMatching := by
  have hj1 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
  have hj2 : j.1 ≠ 2 * k + 1 := fun h ↦ hjl (Fin.ext h); have hj_lt : j.1 < 2 * k + 2 := j.2
  rcases Nat.even_or_odd j.1 with ⟨r, hr⟩ | ⟨r, hr⟩
  · refine ⟨p (Fin.last (2 * k + 1)), Or.inr rfl, exists_isPerfectMatching_path_two_segments hinj hp
      0 r (2 * r + 1) (k - r) (by omega) (by omega) _ fun q ↦ ?_⟩
    have hq_lt := q.2; have hl : (Fin.last (2 * k + 1)).1 = 2 * k + 1 := Fin.val_last _
    change p q ≠ p (Fin.last (2 * k + 1)) ∧ p q ≠ p j ↔ _
    simp only [ne_eq, hinj.eq_iff, Fin.ext_iff, hl]; omega
  · refine ⟨p 0, Or.inl rfl, exists_isPerfectMatching_path_two_segments hinj hp
      1 r (2 * r + 2) (k - r) (by omega) (by omega) _ fun q ↦ ?_⟩
    have hq_lt := q.2; have h0 : (0 : Fin (2 * k + 2)).1 = 0 := rfl
    change p q ≠ p 0 ∧ p q ≠ p j ↔ _; simp only [ne_eq, hinj.eq_iff, Fin.ext_iff, h0]; omega

/-- Combine near-perfect matchings on `H` and `E` into a near-perfect matching on `H ⊔ E`. -/
private lemma exists_isPerfectMatching_sup_erase {G : SimpleGraph V} {H E : G.Subgraph}
    {vH : V} (hvH : vH ∈ H.verts) {SE : Set E.verts} {vDel : V} (hvDel : vDel ∈ (H ⊔ E).verts)
    (hdisj : Disjoint (H.verts \ {vH}) (Subtype.val '' SE))
    (hunion : (H.verts \ {vH}) ∪ (Subtype.val '' SE) = (H ⊔ E).verts \ {vDel})
    (hMH : ∃ M : (H.coe.induce ({(⟨vH, hvH⟩ : H.verts)}ᶜ)).Subgraph, M.IsPerfectMatching)
    (hME : ∃ M : (E.coe.induce SE).Subgraph, M.IsPerfectMatching) :
    ∃ M : ((H ⊔ E).coe.induce ({(⟨vDel, hvDel⟩ : (H ⊔ E).verts)}ᶜ)).Subgraph,
      M.IsPerfectMatching := by
  have himg : ∀ (K : G.Subgraph) {w : V} (hw : w ∈ K.verts),
      Subtype.val '' ({(⟨w, hw⟩ : K.verts)}ᶜ) = K.verts \ {w} := fun K w hw ↦ by
    ext u; simp only [Set.mem_image, Subtype.exists, Set.mem_compl_singleton_iff, ne_eq,
      Subtype.ext_iff, exists_and_right, exists_eq_right, exists_prop, Set.mem_sdiff,
      Set.mem_singleton_iff]
  exact exists_isPerfectMatching_sup_coe (himg H hvH ▸ hdisj)
    (by rw [himg H hvH, himg (H ⊔ E) hvDel]; exact hunion) hMH hME

/-- Disjointness and union identity when attaching an odd path `p` with endpoints in `H.verts`
and internal vertices outside `H.verts`, avoiding any subset `B ⊆ H.verts`. -/
private lemma path_interior_disjoint_union {G : SimpleGraph V} {H : G.Subgraph} {k : ℕ}
    {p : Fin (2 * k + 2) → V}
    (hp : ∀ i : Fin (2 * k + 1), G.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩))
    (hp0 : p 0 ∈ H.verts) (hplast : p (Fin.last (2 * k + 1)) ∈ H.verts)
    (hpint : ∀ j : Fin (2 * k + 2), j ≠ 0 → j ≠ Fin.last (2 * k + 1) → p j ∉ H.verts)
    {B : Set V} (hB : B ⊆ H.verts) :
    Disjoint (H.verts \ B) (Subtype.val '' ({x : (pathSubgraph G k p hp).verts |
      x.1 ≠ p 0 ∧ x.1 ≠ p (Fin.last (2 * k + 1))} : Set (pathSubgraph G k p hp).verts)) ∧
    (H.verts \ B) ∪ (Subtype.val '' ({x : (pathSubgraph G k p hp).verts |
      x.1 ≠ p 0 ∧ x.1 ≠ p (Fin.last (2 * k + 1))} : Set (pathSubgraph G k p hp).verts)) =
      (H ⊔ pathSubgraph G k p hp).verts \ B := by
  refine ⟨Set.disjoint_left.mpr fun u hu₁ ⟨⟨_, ⟨j, rfl⟩⟩, ⟨hj0, hjl⟩, hju⟩ ↦ by
      cases hju; exact hpint j (fun h ↦ hj0 (congrArg p h)) (fun h ↦ hjl (congrArg p h)) hu₁.1, ?_⟩
  ext u; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Subtype.exists,
    exists_and_right, exists_eq_right]
  refine ⟨by rintro (⟨huH, huB⟩ | ⟨⟨j, rfl⟩, hj0, hjl⟩)
             · exact ⟨Or.inl huH, huB⟩
             · exact ⟨Or.inr ⟨j, rfl⟩, fun huB ↦
                 hpint j (fun h ↦ hj0 (congrArg p h)) (fun h ↦ hjl (congrArg p h)) (hB huB)⟩, ?_⟩
  rintro ⟨huH | huP, huB⟩; · exact Or.inl ⟨huH, huB⟩
  · by_cases hu0 : u = p 0; · exact Or.inl ⟨hu0 ▸ hp0, huB⟩
    · by_cases hul : u = p (Fin.last (2 * k + 1)); · exact Or.inl ⟨hul ▸ hplast, huB⟩
      · exact Or.inr ⟨huP, hu0, hul⟩

/-- Disjointness and union identity when attaching an odd cycle `c` meeting `H.verts` only at
`c 0`, avoiding any subset `B ⊆ H.verts`. -/
private lemma cycle_interior_disjoint_union {G : SimpleGraph V} {H : G.Subgraph} {k : ℕ}
    {c : Fin (2 * k + 3) → V} (hc : IsOddCycle G k c)
    (hc0 : c 0 ∈ H.verts) (hcint : ∀ j : Fin (2 * k + 3), j ≠ 0 → c j ∉ H.verts)
    {B : Set V} (hB : B ⊆ H.verts) :
    Disjoint (H.verts \ B) (Subtype.val ''
      ({x : (cycleSubgraph G k c hc).verts | x.1 ≠ c 0} : Set (cycleSubgraph G k c hc).verts)) ∧
    (H.verts \ B) ∪ (Subtype.val ''
      ({x : (cycleSubgraph G k c hc).verts | x.1 ≠ c 0} : Set (cycleSubgraph G k c hc).verts)) =
      (H ⊔ cycleSubgraph G k c hc).verts \ B := by
  refine ⟨Set.disjoint_left.mpr fun u hu₁ ⟨⟨_, ⟨j, rfl⟩⟩, hj0, hju⟩ ↦ by
      cases hju; exact hcint j (fun h ↦ hj0 (congrArg c h)) hu₁.1, ?_⟩
  ext u; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Subtype.exists,
    exists_and_right, exists_eq_right, exists_prop, Set.mem_ofPred_eq]
  refine ⟨by rintro (⟨huH, huB⟩ | ⟨⟨j, rfl⟩, hj0⟩)
             · exact ⟨Or.inl huH, huB⟩
             · exact ⟨Or.inr ⟨j, rfl⟩, fun huB ↦ hcint j (fun h ↦ hj0 (congrArg c h)) (hB huB)⟩, ?_⟩
  rintro ⟨huH | huC, huB⟩; · exact Or.inl ⟨huH, huB⟩
  · by_cases hu0 : u = c 0; · exact Or.inl ⟨hu0 ▸ hc0, huB⟩
    · exact Or.inr ⟨huC, hu0⟩

/-- Every subgraph admitting an odd ear decomposition is factor-critical. -/
theorem IsOddEarSubgraph.isFactorCritical {G : SimpleGraph V} {H : G.Subgraph}
    (hH : IsOddEarSubgraph G H) : H.coe.IsFactorCritical := by
  classical
  induction hH with
  | base v => exact fun ⟨x, hx⟩ ↦ ⟨⊥, Subgraph.isPerfectMatching_iff.mpr fun ⟨y, hy⟩ ↦
      (hy (Subtype.ext (y.2.trans hx.symm))).elim⟩
  | @addPath H hH k p hinj hp hp0 hplast hpint _ ih =>
    let P := pathSubgraph G k p hp
    have hp_end_ne : p 0 ≠ p (Fin.last (2 * k + 1)) := fun h ↦ by
      have hv := congrArg Fin.val (hinj h)
      rw [Fin.val_last] at hv; change 0 = 2 * k + 1 at hv; omega
    intro ⟨v, hv⟩; by_cases hvH : v ∈ H.verts
    · obtain ⟨hd, hu⟩ :=
        path_interior_disjoint_union hp hp0 hplast hpint (Set.singleton_subset_iff.mpr hvH)
      exact exists_isPerfectMatching_sup_erase hvH hv hd hu (ih ⟨v, hvH⟩)
        (exists_isPerfectMatching_path_interior hinj hp)
    · obtain ⟨j, rfl⟩ := hv.resolve_left hvH
      obtain ⟨w, hw_end, MP, hMP⟩ := exists_isPerfectMatching_path_erase_interior hinj hp
        (fun h ↦ hvH (congrArg p h ▸ hp0)) (fun h ↦ hvH (congrArg p h ▸ hplast))
      let w' : V := if w = p 0 then p (Fin.last (2 * k + 1)) else p 0
      have hw'H : w' ∈ H.verts := by dsimp only [w']; split_ifs <;> assumption
      have hww' : w ≠ w' := by
        dsimp only [w']; split_ifs with h0
        · exact h0 ▸ hp_end_ne
        · exact (hw_end.resolve_left h0) ▸ hp_end_ne.symm
      have hw_cases : ∀ z : V, (z = p 0 ∨ z = p (Fin.last (2 * k + 1))) → z = w ∨ z = w' := by
        intro z hz; dsimp only [w']; split_ifs with h0
        · exact hz.elim (fun h ↦ Or.inl (h.trans h0.symm)) Or.inr
        · exact hz.elim Or.inr (fun h ↦ Or.inl (h.trans (hw_end.resolve_left h0).symm))
      refine exists_isPerfectMatching_sup_erase hw'H hv ?_ ?_ (ih ⟨w', hw'H⟩) ⟨MP, hMP⟩
      · refine Set.disjoint_left.mpr fun u hu₁ ⟨⟨_, ⟨s, rfl⟩⟩, ⟨hsw, _⟩, hsu⟩ ↦ ?_
        cases hsu
        exact hpint s (fun hs0 ↦ (hw_cases (p s) (Or.inl (congrArg p hs0))).elim hsw hu₁.2)
          (fun hsl ↦ (hw_cases (p s) (Or.inr (congrArg p hsl))).elim hsw hu₁.2) hu₁.1
      · ext u; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image,
          Set.mem_ofPred_eq]; refine ⟨?_, fun ⟨huHP, hupj⟩ ↦ ?_⟩
        · rintro (⟨huH, _⟩ | ⟨⟨_, huP⟩, ⟨_, hupj⟩, hup⟩)
          · exact ⟨Or.inl huH, fun h ↦ hvH (h ▸ huH)⟩
          · exact ⟨Or.inr (hup ▸ huP), hup ▸ hupj⟩
        · by_cases huH : u ∈ H.verts
          · by_cases huw' : u = w'
            · have huP : u ∈ P.verts := by
                dsimp only [w'] at huw'; split_ifs at huw' <;> exact huw' ▸ ⟨_, rfl⟩
              exact Or.inr ⟨⟨u, huP⟩, ⟨fun h ↦ hww' (h.symm.trans huw'), hupj⟩, rfl⟩
            · exact Or.inl ⟨huH, huw'⟩
          · exact Or.inr ⟨⟨u, huHP.resolve_left huH⟩,
              ⟨fun h ↦ huH (by rcases hw_end with rfl | rfl <;> simp_all), hupj⟩, rfl⟩
  | @addCycle H hH k c hc hc0 hcint ih =>
    intro ⟨v, hv⟩; by_cases hvH : v ∈ H.verts
    · obtain ⟨hd, hu⟩ :=
        cycle_interior_disjoint_union hc hc0 hcint (Set.singleton_subset_iff.mpr hvH)
      exact exists_isPerfectMatching_sup_erase hvH hv hd hu (ih ⟨v, hvH⟩)
        (exists_isPerfectMatching_cycleSubgraph_erase_idx hc 0)
    · obtain ⟨j, rfl⟩ := hv.resolve_left hvH
      refine exists_isPerfectMatching_sup_erase hc0 hv
        (Set.disjoint_left.mpr fun u hu₁ ⟨⟨_, ⟨s, rfl⟩⟩, _, hsu⟩ ↦ by
          cases hsu; exact hcint s (fun h ↦ hu₁.2 (congrArg c h)) hu₁.1) ?_ (ih ⟨c 0, hc0⟩)
        (exists_isPerfectMatching_cycleSubgraph_erase_idx hc j)
      ext u; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image,
        Set.mem_ofPred_eq]; refine ⟨?_, fun ⟨huHC, hucj⟩ ↦ ?_⟩
      · rintro (⟨huH, _⟩ | ⟨⟨_, huC⟩, hucj, huc⟩)
        · exact ⟨Or.inl huH, fun h ↦ hvH (h ▸ huH)⟩
        · exact ⟨Or.inr (huc ▸ huC), huc ▸ hucj⟩
      · by_cases huH : u ∈ H.verts
        · by_cases hu0 : u = c 0; · exact Or.inr ⟨⟨u, hu0 ▸ ⟨0, rfl⟩⟩, hucj, rfl⟩
          · exact Or.inl ⟨huH, hu0⟩
        · exact Or.inr ⟨⟨u, huHC.resolve_left huH⟩, hucj, rfl⟩

/-- Every odd ear subgraph with at least two vertices contains an odd cycle whose complement
in `H.verts` admits a perfect matching in `G`. -/
private lemma IsOddEarSubgraph.exists_isOddCycle_sdiff_perfectMatching [Finite V]
    {G : SimpleGraph V} {H : G.Subgraph} (hH : IsOddEarSubgraph G H) (hcard : 1 < H.verts.ncard) :
    ∃ (m₀ : ℕ) (c₀ : Fin (2 * m₀ + 3) → V), IsOddCycle G m₀ c₀ ∧ Set.range c₀ ⊆ H.verts ∧
      ∃ M : (G.induce (H.verts \ Set.range c₀)).Subgraph, M.IsPerfectMatching := by
  induction hH with
  | base v => have h1 : (singletonSubgraph G v).verts.ncard = 1 := Set.ncard_singleton v; omega
  | @addPath H hH k p hinj hp hp0 hplast hpint _ ih =>
    have hH_ge : 1 ≤ H.verts.ncard := hH.verts_nonempty.ncard_pos
    by_cases hH_gt : 1 < H.verts.ncard
    · obtain ⟨m₀, c₀, hc₀, hsub₀, hpm₀⟩ := ih hH_gt
      obtain ⟨hd, hu⟩ := path_interior_disjoint_union hp hp0 hplast hpint hsub₀
      exact ⟨m₀, c₀, hc₀, hsub₀.trans Set.subset_union_left,
        exists_isPerfectMatching_induce_congr hu (exists_isPerfectMatching_union_of_disjoint hd
          hpm₀ (exists_isPerfectMatching_induce_of_subgraph
            (exists_isPerfectMatching_path_interior hinj hp)))⟩
    · obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (show H.verts.ncard = 1 by omega); rw [hx] at hp0 hplast
      have hv := congrArg Fin.val (hinj ((hp0 : p 0 = x).trans (hplast : p _ = x).symm))
      rw [Fin.val_last] at hv; change 0 = 2 * k + 1 at hv; omega
  | @addCycle H hH k c hc hc0 hcint ih =>
    have hH_ge : 1 ≤ H.verts.ncard := hH.verts_nonempty.ncard_pos
    by_cases hH_gt : 1 < H.verts.ncard
    · obtain ⟨m₀, c₀, hc₀, hsub₀, hpm₀⟩ := ih hH_gt
      obtain ⟨hd, hu⟩ := cycle_interior_disjoint_union hc hc0 hcint hsub₀
      exact ⟨m₀, c₀, hc₀, hsub₀.trans Set.subset_union_left,
        exists_isPerfectMatching_induce_congr hu (exists_isPerfectMatching_union_of_disjoint hd
          hpm₀ (exists_isPerfectMatching_induce_of_subgraph
            (exists_isPerfectMatching_cycleSubgraph_erase_idx hc 0)))⟩
    · obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (show H.verts.ncard = 1 by omega)
      have hemp : (H ⊔ cycleSubgraph G k c hc).verts \ Set.range c = ∅ := by
        ext u; simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
        rintro (huH | huC)
        · rw [hx] at huH hc0; exact ((huH : u = x).trans (hc0 : c 0 = x).symm) ▸ ⟨0, rfl⟩
        · exact huC
      exact ⟨k, c, hc, Set.subset_union_right, ⊥,
        Subgraph.isPerfectMatching_iff.mpr fun x ↦ ((hemp ▸ x.2 : x.1 ∈ (∅ : Set V))).elim⟩

/-- One-step ear extension: if `G` is finite and factor-critical, `H` is an odd ear subgraph
whose complement has a perfect matching, and `H.verts ≠ Set.univ`, then `H` can be strictly
enlarged to an odd ear subgraph `H'` whose complement still has a perfect matching. -/
private lemma IsOddEarSubgraph.exists_strict_extension [Finite V] {G : SimpleGraph V}
    (hfc : G.IsFactorCritical) {H : G.Subgraph} (hH : IsOddEarSubgraph G H)
    (hM : ∃ M : (G.induce H.vertsᶜ).Subgraph, M.IsPerfectMatching) (hne : H.verts ≠ Set.univ) :
    ∃ H' : G.Subgraph, IsOddEarSubgraph G H' ∧ H.verts ⊂ H'.verts ∧
      ∃ M' : (G.induce H'.vertsᶜ).Subgraph, M'.IsPerfectMatching := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let W' := Option {v : V // v ∉ H.verts}; let G' : SimpleGraph W' := contract G H.verts
  have hfc' : G'.IsFactorCritical := IsFactorCritical.contract_of_hasPerfectMatching hfc hM
  obtain ⟨v₀, hv₀⟩ := Set.nonempty_compl.mpr hne
  obtain ⟨walk⟩ := IsFactorCritical.connected hfc' none (some ⟨v₀, hv₀⟩)
  obtain ⟨v, u₂, hu₂, hadj_u₂v⟩ : ∃ v : {w : V // w ∉ H.verts}, G'.Adj none (some v) := by
    cases walk with | @cons _ b _ hadj _ =>
      cases b with | none => exact (G'.loopless.irrefl none hadj).elim | some v => exact ⟨v, hadj⟩
  obtain ⟨m₀, hm₀, hm₀_card⟩ : ∃ m₀, G'.IsMatchOn (Finset.univ.erase none) m₀ ∧
      matchedOn (Finset.univ.erase none) m₀ = Fintype.card W' - 1 := by
    rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ (none : W')),
      ← exists_isPerfectMatching_iff_exists_isMatchOn]
    exact exists_isPerfectMatching_induce_equiv
      (fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨Set.mem_compl_singleton_iff.mp x.2, Finset.mem_univ _⟩⟩)
      (fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
      ((exists_isPerfectMatching_iff_of_iso (contractDeleteNoneIso G H.verts)).mpr hM)
  obtain ⟨m₁, hm₁, hm₁_card⟩ := (isFactorCritical_iff_forall_exists_isMatchOn G').mp hfc' (some v)
  have hm₀_none : m₀ none = none := isMatchOn_none_of_notMem hm₀ (Finset.notMem_erase _ _)
  have hm₁_v : m₁ (some v) = none := isMatchOn_none_of_notMem hm₁ (Finset.notMem_erase _ _)
  have hmatch_all : ∀ (u_ex : W') (m : W' → Option W'), G'.IsMatchOn (Finset.univ.erase u_ex) m →
      matchedOn (Finset.univ.erase u_ex) m = Fintype.card W' - 1 →
      ∀ a : W', a ≠ u_ex → ∃ b : W', b ≠ u_ex ∧ m a = some b ∧ m b = some a ∧ G'.Adj a b := by
    intro u_ex m hm hm_card a ha
    have hsub : (Finset.univ.erase u_ex).filter (fun z ↦ (m z).isSome) = Finset.univ.erase u_ex :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
        rw [← matchedOn_def, hm_card, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ])
    have ha_in : a ∈ (Finset.univ.erase u_ex).filter (fun z ↦ (m z).isSome) :=
      hsub.symm ▸ Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
    obtain ⟨b, hm_a⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp ha_in).2
    exact ⟨b, (Finset.mem_erase.mp (hm.1 a b hm_a).2.1).1, hm_a, hm.2 a b hm_a, (hm.1 a b hm_a).2.2⟩
  let m_at (k : ℕ) : W' → Option W' := if Even k then m₁ else m₀
  let ex_at (k : ℕ) : W' := if Even k then some v else none
  have hm_at_sym : ∀ k a b, m_at k a = some b → m_at k b = some a := fun k a b h ↦ by
    dsimp only [m_at] at h ⊢; split_ifs at h ⊢ <;> [exact hm₁.2 _ _ h; exact hm₀.2 _ _ h]
  have hm_at_all : ∀ k a, a ≠ ex_at k → ∃ b, b ≠ ex_at k ∧ m_at k a = some b ∧
      m_at k b = some a ∧ G'.Adj a b := fun k a ha ↦ by
    dsimp only [m_at, ex_at] at ha ⊢; split_ifs at ha ⊢ <;>
    [exact hmatch_all (some v) m₁ hm₁ hm₁_card a ha; exact hmatch_all none m₀ hm₀ hm₀_card a ha]
  let alt : ℕ → W' := Nat.rec none fun n prev ↦ (m_at n prev).getD none
  let stepRel (k : ℕ) : Prop := m_at k (alt k) = some (alt (k + 1)) ∧
    m_at k (alt (k + 1)) = some (alt k) ∧ G'.Adj (alt k) (alt (k + 1))
  have halt_props : ∀ n : ℕ, (∀ i < n, alt i ≠ some v) →
      (∀ i j : ℕ, i < j → j ≤ n → alt i ≠ alt j) ∧ (∀ k : ℕ, 1 ≤ k → k ≤ n → alt k ≠ none) ∧
      (∀ k : ℕ, k < n → stepRel k) := by
    intro n; induction n with
    | zero => exact fun _ ↦ ⟨fun _ _ _ _ ↦ by omega, fun _ _ _ ↦ by omega, fun _ _ ↦ by omega⟩
    | succ n ih =>
      intro hnav
      obtain ⟨ih_inj, ih_ne_none, ih_step⟩ := ih fun i hi ↦ hnav i (Nat.lt_succ_of_lt hi)
      have hne_ex : alt n ≠ ex_at n := by
        dsimp only [ex_at]; split_ifs with hev
        · exact hnav n (Nat.lt_succ_self n)
        · exact ih_ne_none n (Nat.pos_of_ne_zero fun h ↦ hev (h ▸ Even.zero)) le_rfl
      have hstep_n : stepRel n := by
        obtain ⟨b, _, hb1, hb2, hadj⟩ := hm_at_all n (alt n) hne_ex
        have halt_succ : alt (n + 1) = b := by
          change (m_at n (alt n)).getD none = b; rw [hb1]; rfl
        refine ⟨?_, ?_, ?_⟩ <;> rw [halt_succ] <;> assumption
      have hstep_all : ∀ k < n + 1, stepRel k := fun k hk ↦
        (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (ih_step k) (fun h ↦ h ▸ hstep_n)
      have hne_none_succ : alt (n + 1) ≠ none := fun hnone ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · have h01 := hstep_n.2.2; rw [show alt 0 = none from rfl, hnone] at h01
          exact G'.loopless.irrefl none h01
        · have hb := hstep_n.2.1; rw [hnone] at hb; by_cases hev : Even n
          · have hm01 : m_at n none = some (alt 1) := by
              change (if Even n then m₁ else m₀) none = _; rw [ite_eq_left hev]
              exact (hstep_all 0 (by omega)).1
            rcases Nat.eq_or_lt_of_le hn_pos with rfl | hgt1
            · exact absurd hev (by decide)
            · exact ih_inj 1 n hgt1 le_rfl (Option.some.inj (hm01.symm.trans hb))
          · have hm0n : m_at n none = none := by
              change (if Even n then m₁ else m₀) none = none; rw [ite_eq_right hev]; exact hm₀_none
            rw [hm0n] at hb; cases hb
      have hinj_all : ∀ i j, i < j → j ≤ n + 1 → alt i ≠ alt j := fun i j hij hjn heq ↦ by
        rcases Nat.le_succ_iff.mp hjn with hle | rfl; · exact ih_inj i j hij hle heq
        · rcases Nat.eq_zero_or_pos i with rfl | hipos; · exact hne_none_succ heq.symm
          · by_cases hpar : Even i ↔ Even n
            · have hm_eq : m_at i = m_at n := by simp only [m_at, hpar]
              have h1 := (hstep_all i (by omega)).1; rw [hm_eq, heq] at h1
              have hne_succ : i + 1 ≠ n := fun h ↦ by
                have h2 : Even (i + 1) ↔ ¬ Even i := Nat.even_add_one
                rw [h] at h2; tauto
              have hine : i ≠ n := fun hin ↦ by
                rw [hin] at heq
                exact G'.loopless.irrefl (alt n) (by have h := hstep_n.2.2; rwa [← heq] at h)
              have hilt : i + 1 < n :=
                Nat.lt_of_le_of_ne (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hij) hine) hne_succ
              exact ih_inj (i + 1) n hilt le_rfl (Option.some.inj (h1.symm.trans hstep_n.2.1))
            · have h2 : Even ((i - 1) + 1) ↔ ¬ Even (i - 1) := Nat.even_add_one
              rw [show i - 1 + 1 = i by omega] at h2
              have hm_eq : m_at (i - 1) = m_at n := by simp only [m_at]; split_ifs <;> tauto
              have h1 := (hstep_all (i - 1) (by omega)).1
              rw [show i - 1 + 1 = i by omega, hm_eq, heq] at h1
              exact ih_inj (i - 1) n (by omega) le_rfl
                (Option.some.inj ((hm_at_sym n _ _ h1).symm.trans hstep_n.2.1))
      exact ⟨hinj_all, fun k hk1 hkn ↦ (Nat.le_succ_iff.mp hkn).elim (ih_ne_none k hk1)
        (fun h ↦ h ▸ hne_none_succ), hstep_all⟩
  have hex_hit : ∃ n : ℕ, alt n = some v := by
    apply Classical.byContradiction; intro hno; push Not at hno
    obtain ⟨hinj, _, _⟩ := halt_props (Fintype.card W') fun i _ ↦ hno i
    have hcard := Finset.card_le_card_of_injOn (s := Finset.range (Fintype.card W' + 1)) alt
      (fun _ _ ↦ Finset.mem_univ _) fun a ha b hb hab ↦ by
        have ha' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hb' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact (hinj a b hlt hb' hab).elim
        · rfl
        · exact (hinj b a hgt ha' hab.symm).elim
    rw [Finset.card_range, Finset.card_univ] at hcard; omega
  let N := @Nat.find (fun n ↦ alt n = some v) (Classical.decPred _) hex_hit
  have hN_eq : alt N = some v :=
    @Nat.find_spec (fun n ↦ alt n = some v) (Classical.decPred _) hex_hit
  obtain ⟨hN_inj, hN_ne_none, hN_step⟩ := halt_props N fun i hi ↦
    @Nat.find_min (fun n ↦ alt n = some v) (Classical.decPred _) hex_hit i hi
  have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero fun hN0 ↦ by rw [hN0] at hN_eq; cases hN_eq
  have hN_even : Even N := by
    by_contra hodd; have h1 : Even ((N - 1) + 1) ↔ ¬ Even (N - 1) := Nat.even_add_one
    rw [show N - 1 + 1 = N by omega] at h1
    have hb := (hN_step (N - 1) (by omega)).2.1; rw [show N - 1 + 1 = N by omega, hN_eq] at hb
    change (if Even (N - 1) then m₁ else m₀) (some v) = _ at hb
    rw [ite_eq_left (by tauto), hm₁_v] at hb; cases hb
  obtain ⟨t, htN⟩ := hN_even
  have htN' : N = 2 * t := htN.trans (two_mul t).symm
  have ht_pos : 1 ≤ t := by omega
  let xSub : Fin (2 * t) → {w : V // w ∉ H.verts} := fun s ↦ (alt (s.1 + 1)).getD v
  have hxSub_spec : ∀ s : Fin (2 * t), alt (s.1 + 1) = some (xSub s) := fun s ↦ by
    have hne := hN_ne_none (s.1 + 1) (by omega) (by omega)
    cases hval : alt (s.1 + 1) with | none => exact (hne hval).elim | some w => simp [xSub, hval]
  have hxSub_inj : Function.Injective xSub := fun a b hab ↦ by
    by_contra hne; have hne' : a.1 + 1 ≠ b.1 + 1 := fun h ↦ hne (Fin.ext (by omega))
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hN_inj (a.1 + 1) (b.1 + 1) hlt (by omega)
        ((hxSub_spec a).trans ((congrArg some hab).trans (hxSub_spec b).symm))
    · exact hN_inj (b.1 + 1) (a.1 + 1) hgt (by omega)
        ((hxSub_spec b).trans ((congrArg some hab.symm).trans (hxSub_spec a).symm))
  have hxSub_last : xSub ⟨2 * t - 1, by omega⟩ = v := Option.some.inj
    ((hxSub_spec ⟨2 * t - 1, by omega⟩).symm.trans
      (by rw [show (2 * t - 1) + 1 = N by omega, hN_eq]))
  have hxSub_adj : ∀ (s : ℕ) (hs : s + 1 < 2 * t),
      G.Adj (xSub ⟨s, by omega⟩).1 (xSub ⟨s + 1, hs⟩).1 := fun s hs ↦ by
    have hadj := (hN_step (s + 1) (by omega)).2.2
    rw [hxSub_spec ⟨s, by omega⟩, hxSub_spec ⟨s + 1, hs⟩] at hadj; exact hadj
  obtain ⟨u₁, hu₁, hadj_u₁⟩ : ∃ u₁ ∈ H.verts, G.Adj u₁ (xSub ⟨0, by omega⟩).1 := by
    have hadj := (hN_step 0 (by omega)).2.2; rwa [hxSub_spec ⟨0, by omega⟩] at hadj
  let Xnew : Set V := Set.range (fun s : Fin (2 * t) ↦ (xSub s).1)
  have hpm_new : ∃ M' : (G.induce (H.verts ∪ Xnew)ᶜ).Subgraph, M'.IsPerfectMatching := by
    have hstep_m0 : ∀ (r : ℕ) (hr : 2 * r + 1 < 2 * t),
        m₀ (some (xSub ⟨2 * r, by omega⟩)) = some (some (xSub ⟨2 * r + 1, hr⟩)) ∧
        m₀ (some (xSub ⟨2 * r + 1, hr⟩)) = some (some (xSub ⟨2 * r, by omega⟩)) := fun r hr ↦ by
      have hs := hN_step (2 * r + 1) (by omega); dsimp only [stepRel, m_at] at hs
      rw [ite_eq_right (fun ⟨c, hc⟩ ↦ by omega), hxSub_spec ⟨2 * r, by omega⟩,
        hxSub_spec ⟨2 * r + 1, hr⟩] at hs; exact ⟨hs.1, hs.2.1⟩
    have hpair_m0 : ∀ s : Fin (2 * t), ∃ s' : Fin (2 * t),
        m₀ (some (xSub s)) = some (some (xSub s')) := fun s ↦ by
      rcases Nat.even_or_odd s.1 with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨⟨2 * r + 1, by omega⟩, (congrArg (fun q : Fin (2 * t) ↦ m₀ (some (xSub q)))
          (Fin.ext (by dsimp; omega))).symm.trans (hstep_m0 r (by omega)).1⟩
      · exact ⟨⟨2 * r, by omega⟩, (congrArg (fun q : Fin (2 * t) ↦ m₀ (some (xSub q)))
          (Fin.ext (by dsimp; omega))).symm.trans (hstep_m0 r (by omega)).2⟩
    refine exists_isPerfectMatching_of_rel (fun a b ↦ ∃ (haH : a.1 ∉ H.verts)
        (hbH : b.1 ∉ H.verts), m₀ (some ⟨a.1, haH⟩) = some (some ⟨b.1, hbH⟩))
      (fun _ _ ⟨_, _, hadj⟩ ↦ (hm₀.1 _ _ hadj).2.2)
      (fun _ _ ⟨haH, hbH, hadj⟩ ↦ ⟨hbH, haH, hm₀.2 _ _ hadj⟩) fun a ↦ ?_
    have haH : a.1 ∉ H.verts := fun h ↦ a.2 (Or.inl h); obtain ⟨_ | z, hb_ne, hb1, hb2, _⟩ :=
      hmatch_all none m₀ hm₀ hm₀_card (some ⟨a.1, haH⟩) (Option.some_ne_none _)
    · exact (hb_ne rfl).elim
    · have hzX : z.1 ∉ Xnew := fun ⟨s, hsz⟩ ↦ by
        obtain ⟨s', hs'⟩ := hpair_m0 s; rw [Subtype.ext hsz] at hs'; exact a.2 (Or.inr ⟨s',
          congrArg Subtype.val (Option.some.inj (Option.some.inj (hs'.symm.trans hb2)))⟩)
      exact ⟨⟨z.1, fun h ↦ h.elim z.2 hzX⟩, ⟨haH, z.2, hb1⟩, fun w ⟨_, hwH, hw1⟩ ↦ Subtype.ext
        (congrArg (Subtype.val : {y : V // y ∉ H.verts} → V)
          (Option.some.inj (Option.some.inj (hw1.symm.trans hb1))))⟩
  let p : Fin (2 * t + 2) → V := fun s ↦ if hs0 : s.1 = 0 then u₁ else
    if hsl : s.1 = 2 * t + 1 then u₂ else (xSub ⟨s.1 - 1, by have := s.2; omega⟩).1
  have hp0_eq : p 0 = u₁ := dite_eq_left rfl
  have hp_last : p (Fin.last (2 * t + 1)) = u₂ := by
    dsimp only [p, Fin.last]; rw [dite_eq_right (by omega), dite_eq_left rfl]
  have hp_mid : ∀ {s : Fin (2 * t + 2)} (hs0 : s.1 ≠ 0) (hsl : s.1 ≠ 2 * t + 1),
      p s = (xSub ⟨s.1 - 1, by have := s.2; omega⟩).1 := fun hs0 hsl ↦ by
    dsimp only [p]; rw [dite_eq_right hs0, dite_eq_right hsl]
  have hp_step : ∀ (r : ℕ) (hr : r < 2 * t), p ⟨r + 1, by omega⟩ = (xSub ⟨r, hr⟩).1 := fun r hr ↦ by
    rw [hp_mid (by dsimp; omega) (by dsimp; omega)]; rfl
  have hp_inj_prefix : ∀ a b : Fin (2 * t + 2),
      a.1 < 2 * t + 1 → b.1 < 2 * t + 1 → p a = p b → a = b := fun a b ha_lt hb_lt hab ↦ by
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
    · exact Fin.ext (ha0.trans hb0.symm)
    · rw [show p a = u₁ from dite_eq_left ha0, hp_mid hb0 (by omega)] at hab
      exact ((xSub ⟨b.1 - 1, by omega⟩).2 (hab ▸ hu₁)).elim
    · rw [hp_mid ha0 (by omega), show p b = u₁ from dite_eq_left hb0] at hab
      exact ((xSub ⟨a.1 - 1, by omega⟩).2 (hab.symm ▸ hu₁)).elim
    · rw [hp_mid ha0 (by omega), hp_mid hb0 (by omega)] at hab
      have h' := congrArg Fin.val (hxSub_inj (Subtype.ext hab)); dsimp at h'
      exact Fin.ext (by omega)
  have hp_adj : ∀ i : Fin (2 * t + 1),
      G.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩) := fun i ↦ by
    have hi2 := i.2; by_cases hi0 : i.1 = 0
    · rw [show (⟨i.1, by omega⟩ : Fin (2 * t + 2)) = 0 from Fin.ext hi0, hp0_eq,
        show (⟨i.1 + 1, by omega⟩ : Fin (2 * t + 2)) = ⟨0 + 1, by omega⟩ from
          Fin.ext (show i.1 + 1 = 0 + 1 by omega),
        hp_step 0 (by omega)]; exact hadj_u₁
    · by_cases hil : i.1 = 2 * t
      · rw [show (⟨i.1, by omega⟩ : Fin (2 * t + 2)) = ⟨(2 * t - 1) + 1, by omega⟩ from
              Fin.ext (by dsimp; omega), hp_step (2 * t - 1) (by omega), hxSub_last,
            show (⟨i.1 + 1, by omega⟩ : Fin (2 * t + 2)) = Fin.last (2 * t + 1) from
              Fin.ext (by change i.1 + 1 = _; rw [Fin.val_last]; omega), hp_last]
        exact hadj_u₂v.symm
      · rw [show (⟨i.1, by omega⟩ : Fin (2 * t + 2)) = ⟨(i.1 - 1) + 1, by omega⟩ from
              Fin.ext (by dsimp; omega), hp_step (i.1 - 1) (by omega),
            show (⟨i.1 + 1, by omega⟩ : Fin (2 * t + 2)) = ⟨(i.1 - 1 + 1) + 1, by omega⟩ from
              Fin.ext (by dsimp; omega), hp_step (i.1 - 1 + 1) (by omega)]
        exact hxSub_adj (i.1 - 1) (by omega)
  have hp0 : p 0 ∈ H.verts := hp0_eq ▸ hu₁
  have hplast : p (Fin.last (2 * t + 1)) ∈ H.verts := hp_last ▸ hu₂
  have hpint : ∀ j : Fin (2 * t + 2), j ≠ 0 → j ≠ Fin.last (2 * t + 1) → p j ∉ H.verts :=
    fun j hj0 hjl ↦ by
      have hj2 := j.2
      have hj0' : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have hjl' : j.1 ≠ 2 * t + 1 := fun h ↦ hjl (Fin.ext (h.trans (Fin.val_last _).symm))
      rw [hp_mid hj0' hjl']
      exact (xSub ⟨j.1 - 1, by omega⟩).2
  have hunion_p : H.verts ∪ Set.range p = H.verts ∪ Xnew := by
    ext w; simp only [Set.mem_union, Set.mem_range, Xnew]; refine ⟨?_, ?_⟩
    · rintro (hwH | ⟨s, rfl⟩); · exact Or.inl hwH
      · have hs2 := s.2; dsimp only [p]; split_ifs
        · exact Or.inl hu₁
        · exact Or.inl hu₂
        · exact Or.inr ⟨⟨s.1 - 1, by omega⟩, rfl⟩
    · rintro (hwH | ⟨s, rfl⟩); · exact Or.inl hwH
      · exact Or.inr ⟨⟨s.1 + 1, by omega⟩, hp_step s.1 s.2⟩
  have hex_ear : ∃ H' : G.Subgraph, IsOddEarSubgraph G H' ∧ H'.verts = H.verts ∪ Xnew := by
    by_cases hu12 : u₁ = u₂
    · let k : ℕ := t - 1; have hk_eq : 2 * k + 2 = 2 * t := by dsimp [k]; omega
      let c : Fin (2 * k + 3) → V := fun s ↦ p ⟨s.1, by have := s.2; omega⟩
      have hc_adj : ∀ s : Fin (2 * k + 3), G.Adj (c s) (c (s + 1)) := fun s ↦ by
        have hs2 := s.2; by_cases hslast : s.1 = 2 * k + 2
        · have hs10 : (s + 1).1 = 0 := fin_val_add_one_eq_zero s (by omega)
          rw [show c s = p ⟨2 * t, by omega⟩ by dsimp [c]; congr 1; ext; dsimp; omega,
            show c (s + 1) = p ⟨2 * t + 1, by omega⟩ by
              dsimp [c]
              rw [show (⟨(s + 1).1, by omega⟩ : Fin (2 * t + 2)) = 0 from Fin.ext hs10, hp0_eq,
                hu12, show (⟨2 * t + 1, by omega⟩ : Fin (2 * t + 2)) = Fin.last (2 * t + 1) from
                  Fin.ext (Fin.val_last _).symm, hp_last]]
          exact hp_adj ⟨2 * t, by omega⟩
        · rw [show c (s + 1) = p ⟨s.1 + 1, by omega⟩ by
              dsimp [c]; congr 1; ext; exact fin_val_add_one s (by omega)]
          exact hp_adj ⟨s.1, by omega⟩
      have hc : IsOddCycle G k c := (isOddCycle_iff G k c).mpr ⟨fun a b hab ↦ by
          have ha2 := a.2; have hb2 := b.2
          exact Fin.ext (congrArg (Fin.val : Fin (2 * t + 2) → ℕ) (hp_inj_prefix
            ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ (by dsimp; omega) (by dsimp; omega) hab)), hc_adj⟩
      have hcint : ∀ j : Fin (2 * k + 3), j ≠ 0 → c j ∉ H.verts := fun j hj0 ↦ by
        have hj2 := j.2
        exact hpint ⟨j.1, by omega⟩ (fun h ↦ hj0 (Fin.ext (by simpa using congrArg Fin.val h)))
          (fun h ↦ by have hv := (congrArg Fin.val h).trans (Fin.val_last _); dsimp at hv; omega)
      have hrc : Set.range c = Set.range p :=
        Set.Subset.antisymm (by rintro _ ⟨s, rfl⟩; exact ⟨_, rfl⟩)
        (by rintro _ ⟨s, rfl⟩; have hs2 := s.2; by_cases hsl : s.1 = 2 * t + 1
            · exact ⟨0, by rw [(Fin.ext (hsl.trans (Fin.val_last _).symm) : s = Fin.last _),
                hp_last, ← hu12]; rfl⟩
            · exact ⟨⟨s.1, by omega⟩, rfl⟩)
      exact ⟨H ⊔ cycleSubgraph G k c hc, hH.addCycle k c hc hp0 hcint,
        by change H.verts ∪ Set.range c = H.verts ∪ Xnew; rw [hrc]; exact hunion_p⟩
    · have hlast_ne : ∀ s : Fin (2 * t + 2), s.1 < 2 * t + 1 → p s ≠ u₂ := fun s hs hsu ↦ by
        by_cases hs0 : s.1 = 0; · exact hu12 ((dite_eq_left hs0).symm.trans hsu)
        · rw [hp_mid hs0 (by omega)] at hsu; exact (xSub ⟨s.1 - 1, by omega⟩).2 (hsu ▸ hu₂)
      have hp_inj : Function.Injective p := fun a b hab ↦ by
        have ha2 := a.2; have hb2 := b.2
        by_cases hal : a.1 = 2 * t + 1 <;> by_cases hbl : b.1 = 2 * t + 1
        · exact Fin.ext (hal.trans hbl.symm)
        · rw [show a = Fin.last _ from Fin.ext (hal.trans (Fin.val_last _).symm), hp_last] at hab
          exact (hlast_ne b (by omega) hab.symm).elim
        · rw [show b = Fin.last _ from Fin.ext (hbl.trans (Fin.val_last _).symm), hp_last] at hab
          exact (hlast_ne a (by omega) hab).elim
        · exact hp_inj_prefix a b (by omega) (by omega) hab
      have hpedge : ∀ i : Fin (2 * t + 1),
          ¬ H.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩) := fun i hadjH ↦ by
        have hi2 := i.2; by_cases hi0 : i.1 = 0
        · exact hpint ⟨i.1 + 1, by omega⟩
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
            (fun h ↦ by
              have hv := congrArg Fin.val h; change i.1 + 1 = 2 * t + 1 at hv; omega)
            (H.edge_vert hadjH.symm)
        · exact hpint ⟨i.1, by omega⟩
            (fun h ↦ hi0 (congrArg Fin.val h))
            (fun h ↦ by
              have hv := congrArg Fin.val h; change i.1 = 2 * t + 1 at hv; omega)
            (H.edge_vert hadjH)
      exact ⟨H ⊔ pathSubgraph G t p hp_adj,
        hH.addPath t p hp_inj hp_adj hp0 hplast hpint hpedge, hunion_p⟩
  obtain ⟨H', hH', hverts_eq⟩ := hex_ear
  exact ⟨H', hH', hverts_eq ▸ ⟨Set.subset_union_left, fun hsub ↦
      (xSub ⟨0, by omega⟩).2 (hsub (Or.inr ⟨⟨0, by omega⟩, rfl⟩))⟩,
    exists_isPerfectMatching_induce_congr (congrArg compl hverts_eq.symm) hpm_new⟩

/-- Every nonempty finite factor-critical graph admits Lovász's odd ear decomposition (`⊤`). -/
theorem IsFactorCritical.exists_isOddEarSubgraph_top [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hfc : G.IsFactorCritical) : IsOddEarSubgraph G ⊤ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨v₀⟩ := ‹Nonempty V›
  suffices hrem : ∀ (d : ℕ) (H : G.Subgraph), IsOddEarSubgraph G H →
      (∃ M : (G.induce H.vertsᶜ).Subgraph, M.IsPerfectMatching) →
      Fintype.card V - H.verts.ncard ≤ d → ∃ H' : G.Subgraph, IsOddEarSubgraph G H' ∧
        H'.verts = Set.univ from by
    obtain ⟨H₀, hH₀, hverts₀⟩ := hrem (Fintype.card V) (singletonSubgraph G v₀)
      (IsOddEarSubgraph.base v₀) (hfc v₀) (Nat.sub_le _ _)
    let subEdges (H : G.Subgraph) : Finset (Sym2 V) :=
      G.edgeFinset.filter fun e ↦ e ∈ H.edgeSet
    suffices hedges : ∀ (m : ℕ) (H : G.Subgraph), IsOddEarSubgraph G H → H.verts = Set.univ →
        (G.edgeFinset \ subEdges H).card ≤ m → IsOddEarSubgraph G ⊤ from
      hedges (G.edgeFinset \ subEdges H₀).card H₀ hH₀ hverts₀ le_rfl
    intro m; induction m with
    | zero =>
      intro H hH hverts hm
      have hemp : G.edgeFinset \ subEdges H = ∅ := Finset.card_eq_zero.mp (by omega)
      have heq : H = ⊤ := Subgraph.ext (by simp [hverts]) (funext fun u ↦ funext fun w ↦ propext
        ⟨fun h ↦ h.adj_sub, fun hadj ↦ by
          by_contra hnot; exact Finset.notMem_empty _ (hemp ▸ Finset.mem_sdiff.mpr
            ⟨G.mem_edgeFinset.mpr hadj,
             fun h ↦ hnot (H.mem_edgeSet.mp (Finset.mem_filter.mp h).2)⟩)⟩)
      rwa [heq] at hH
    | succ m ih =>
      intro H hH hverts hm; by_cases hemp : G.edgeFinset \ subEdges H = ∅
      · exact ih H hH hverts (by simp [hemp])
      · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        obtain ⟨heG, heH⟩ := Finset.mem_sdiff.mp he; induction e using Sym2.ind with
        | _ u w =>
          have hadj : G.Adj u w := G.mem_edgeFinset.mp heG; let p : Fin 2 → V := ![u, w]
          have hpadj : ∀ i : Fin 1, G.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩) :=
            fun i ↦ by fin_cases i; exact hadj
          have hsub : G.edgeFinset \ subEdges (H ⊔ pathSubgraph G 0 p hpadj) ⊂
              G.edgeFinset \ subEdges H := Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ by
            obtain ⟨hxG, hxH'⟩ := Finset.mem_sdiff.mp hx; induction x using Sym2.ind with
            | _ a b => exact Finset.mem_sdiff.mpr ⟨hxG, fun hxH ↦ hxH'
                (Finset.mem_filter.mpr ⟨hxG, Or.inl (Finset.mem_filter.mp hxH).2⟩)⟩,
            fun heq ↦ (Finset.mem_sdiff.mp (heq.symm ▸ he)).2
              (Finset.mem_filter.mpr ⟨heG, Or.inr ⟨0, Or.inl ⟨rfl, rfl⟩⟩⟩)⟩
          exact ih (H ⊔ pathSubgraph G 0 p hpadj) (hH.addPath 0 p
              (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [p, G.ne_of_adj hadj])
              hpadj (by simp [hverts]) (by simp [hverts])
              (fun j hj0 hjl ↦ by fin_cases j <;> [exact (hj0 rfl).elim; exact (hjl rfl).elim])
              (fun i hadjH ↦ by fin_cases i; exact heH (Finset.mem_filter.mpr ⟨heG, hadjH⟩)))
            (by simp [hverts]) (by have := Finset.card_lt_card hsub; omega)
  intro d; induction d with
  | zero => intro H hH _ _; refine ⟨H, hH, Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_⟩
            rw [Set.ncard_univ, Nat.card_eq_fintype_card]; omega
  | succ d ih =>
    intro H hH hM hd; by_cases huniv : H.verts = Set.univ; · exact ⟨H, hH, huniv⟩
    · obtain ⟨H', hH', hstrict, hM'⟩ := hH.exists_strict_extension hfc hM huniv
      have hlt := Set.ncard_lt_ncard hstrict; have hle : H'.verts.ncard ≤ Fintype.card V := by
        simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
          Set.ncard_le_ncard (Set.subset_univ H'.verts)
      exact ih H' hH' hM' (by omega)

/-- **Lemma**: Every finite factor-critical graph `G` with `1 < Nat.card V`
contains an induced odd cycle `O` such that the contraction `G / V(O)` is factor-critical. -/
theorem IsFactorCritical.exists_isInducedOddCycle_contract [Finite V] {G : SimpleGraph V}
    (hfc : G.IsFactorCritical) (hcard : 1 < Nat.card V) :
    ∃ (m : ℕ) (c : Fin (2 * m + 3) → V),
      IsInducedOddCycle G m c ∧ (contract G (Set.range c)).IsFactorCritical := by
  have : Nonempty V := (Nat.card_pos_iff.mp (Nat.zero_lt_of_lt hcard)).1
  obtain ⟨m₀, c₀, hc₀, _, hpm₀⟩ := (IsFactorCritical.exists_isOddEarSubgraph_top hfc
    : IsOddEarSubgraph G ⊤).exists_isOddCycle_sdiff_perfectMatching
    (by simpa [Set.ncard_univ] using hcard)
  obtain ⟨m, c, _, hc, hsub, _, hpm_diff⟩ := hc₀.exists_oddShortening
  have hsplit : (Set.range c₀)ᶜ ∪ (Set.range c₀ \ Set.range c) = (Set.range c)ᶜ := by
    ext v; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]
    exact ⟨fun h hvc ↦ h.elim (fun h1 ↦ h1 (hsub hvc)) (fun h2 ↦ h2.2 hvc),
      fun hvc ↦ by_cases (fun hvc₀ ↦ Or.inr ⟨hvc₀, hvc⟩) Or.inl⟩
  exact ⟨m, c, hc, IsFactorCritical.contract_of_hasPerfectMatching hfc
    (exists_isPerfectMatching_induce_congr hsplit (exists_isPerfectMatching_union_of_disjoint
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2.1)
      (exists_isPerfectMatching_induce_congr (by ext v; simp) hpm₀) hpm_diff))⟩

end OddEarAndContraction

/-! ### 3. Odd-Cycle Factor-Critical Partitions (`lem:Odd`) -/

section OddCyclePartition

universe u

variable {V : Type u}

/-- An odd-cycle factor-critical partition `U : Fin (2 * k + 1) → Set V` (`1 ≤ k`) of a simple
graph `G`: the parts `U i` are pairwise disjoint, nonempty, cover `Set.univ`, each induce a
factor-critical subgraph, and distinct parts `U i, U j` have a crossing edge iff `i` and `j`
are cyclically adjacent in `Fin (2 * k + 1)`. -/
def IsOddCyclePartition (G : SimpleGraph V) (k : ℕ) (U : Fin (2 * k + 1) → Set V) : Prop :=
  1 ≤ k ∧ (∀ i j : Fin (2 * k + 1), i ≠ j → Disjoint (U i) (U j)) ∧ (⋃ i, U i) = Set.univ ∧
  (∀ i, (U i).Nonempty) ∧ (∀ i, (G.induce (U i)).IsFactorCritical) ∧
  (∀ i j : Fin (2 * k + 1), i ≠ j → ((∃ u ∈ U i, ∃ v ∈ U j, G.Adj u v) ↔ (j = i + 1 ∨ i = j + 1)))

/-- Definitional equality for `Papers.arxiv_2606_16921.SimpleGraph.IsOddCyclePartition`. -/
lemma isOddCyclePartition_def (G : SimpleGraph V) (k : ℕ) (U : Fin (2 * k + 1) → Set V) :
    IsOddCyclePartition G k U = (1 ≤ k ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      (⋃ i, U i) = Set.univ ∧ (∀ i, (U i).Nonempty) ∧ (∀ i, (G.induce (U i)).IsFactorCritical) ∧
      (∀ i j, i ≠ j → ((∃ u ∈ U i, ∃ v ∈ U j, G.Adj u v) ↔ (j = i + 1 ∨ i = j + 1)))) := by
  unfold IsOddCyclePartition; rfl

@[simp, grind =]
lemma isOddCyclePartition_iff (G : SimpleGraph V) (k : ℕ) (U : Fin (2 * k + 1) → Set V) :
    IsOddCyclePartition G k U ↔ 1 ≤ k ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      (⋃ i, U i) = Set.univ ∧ (∀ i, (U i).Nonempty) ∧ (∀ i, (G.induce (U i)).IsFactorCritical) ∧
      (∀ i j, i ≠ j → ((∃ u ∈ U i, ∃ v ∈ U j, G.Adj u v) ↔ (j = i + 1 ∨ i = j + 1))) := by
  unfold IsOddCyclePartition; rfl

/-- Backward direction of Lemma `\label{lem:Odd}`: any graph admitting an odd-cycle
factor-critical partition is factor-critical. -/
theorem IsOddCyclePartition.isFactorCritical {G : SimpleGraph V} {k : ℕ}
    {U : Fin (2 * k + 1) → Set V} (hU : IsOddCyclePartition G k U) : G.IsFactorCritical := by
  obtain ⟨hk, hdisj, hunion, _, hfcU, hadjU⟩ := hU
  intro v; obtain ⟨i₀, hvi₀⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ v)
  let U' : Fin (2 * k + 1) → Set V := fun s ↦ U (i₀ + s)
  have hU'_disj : ∀ a b : Fin (2 * k + 1), a ≠ b → Disjoint (U' a) (U' b) :=
    fun a b hab ↦ hdisj (i₀ + a) (i₀ + b) fun h ↦ hab (add_left_cancel h)
  have hU'_disj_val : ∀ {a b : Fin (2 * k + 1)}, a.1 ≠ b.1 → Disjoint (U' a) (U' b) :=
    fun hne ↦ hU'_disj _ _ fun h ↦ hne (congrArg Fin.val h)
  have hU'_union : (⋃ s, U' s) = Set.univ := by
    rw [← hunion]; ext x; simp only [Set.mem_iUnion, U']
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨i₀ + s, hs⟩, fun ⟨j, hj⟩ ↦ ⟨j - i₀, by simpa [add_sub_cancel] using hj⟩⟩
  have hU'_fc : ∀ s, (G.induce (U' s)).IsFactorCritical := fun s ↦ hfcU (i₀ + s)
  have hv0 : v ∈ U' 0 := by simpa [U'] using hvi₀
  have hex_edge : ∀ r : Fin k, ∃ a ∈ U' ⟨2 * r.1 + 1, by omega⟩,
      ∃ b ∈ U' ⟨2 * r.1 + 2, by omega⟩, G.Adj a b := fun r ↦ by
    let s₁ : Fin (2 * k + 1) := ⟨2 * r.1 + 1, by omega⟩
    let s₂ : Fin (2 * k + 1) := ⟨2 * r.1 + 2, by omega⟩
    have hs12 : s₂ = s₁ + 1 := Fin.ext (by
      dsimp [s₁, s₂]; rw [fin_val_add_one ⟨2 * r.1 + 1, by omega⟩ (by dsimp; omega)])
    exact (hadjU (i₀ + s₁) (i₀ + s₂) fun h ↦ by
        have := congrArg Fin.val (add_left_cancel h); simp [s₁, s₂] at this).mpr
      (Or.inl (hs12 ▸ (add_assoc i₀ s₁ 1).symm))
  let a : Fin k → V := fun r ↦ (hex_edge r).choose
  let b : Fin k → V := fun r ↦ (hex_edge r).choose_spec.2.choose
  have hab_spec : ∀ r : Fin k, a r ∈ U' ⟨2 * r.1 + 1, by omega⟩ ∧
      b r ∈ U' ⟨2 * r.1 + 2, by omega⟩ ∧ G.Adj (a r) (b r) := fun r ↦
    ⟨(hex_edge r).choose_spec.1, (hex_edge r).choose_spec.2.choose_spec.1,
     (hex_edge r).choose_spec.2.choose_spec.2⟩
  let pairSet : Fin k → Set V := fun r ↦
    U' ⟨2 * r.1 + 1, by omega⟩ ∪ U' ⟨2 * r.1 + 2, by omega⟩
  let partSet : ℕ → Set V := fun t ↦ (U' 0 \ {v}) ∪ ⋃ (r : Fin k) (_ : r.1 < t), pairSet r
  have hpm_pair : ∀ r : Fin k,
      ∃ M : (G.induce (pairSet r)).Subgraph, M.IsPerfectMatching := fun r ↦ by
    let idx1 : Fin (2 * k + 1) := ⟨2 * r.1 + 1, by omega⟩
    let idx2 : Fin (2 * k + 1) := ⟨2 * r.1 + 2, by omega⟩
    have hidx_ne : idx1 ≠ idx2 := fun h ↦ by have := congrArg Fin.val h; simp [idx1, idx2] at this
    obtain ⟨Mab, hMab⟩ := exists_isPerfectMatching_union_of_disjoint
      ((hU'_disj idx1 idx2 hidx_ne).mono Set.sdiff_subset Set.sdiff_subset)
      (IsFactorCritical.exists_isPerfectMatching_sdiff_singleton (hU'_fc idx1) (hab_spec r).1)
      (IsFactorCritical.exists_isPerfectMatching_sdiff_singleton (hU'_fc idx2) (hab_spec r).2.1)
    have hunion_r : ((U' idx1 \ {a r}) ∪ (U' idx2 \ {b r})) ∪ ({a r, b r} : Set V) = pairSet r := by
      ext z; simp only [pairSet, idx1, idx2, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨by rintro ((⟨h, _⟩ | ⟨h, _⟩) | (rfl | rfl)) <;>
          [exact Or.inl h; exact Or.inr h;
           exact Or.inl (hab_spec r).1; exact Or.inr (hab_spec r).2.1],
        fun h ↦ h.elim
          (fun h1 ↦ by_cases (fun e ↦ Or.inr (Or.inl e)) (fun e ↦ Or.inl (Or.inl ⟨h1, e⟩)))
          (fun h2 ↦ by_cases (fun e ↦ Or.inr (Or.inr e)) (fun e ↦ Or.inl (Or.inr ⟨h2, e⟩)))⟩
    have hdisj_pair : Disjoint ((U' idx1 \ {a r}) ∪ (U' idx2 \ {b r})) ({a r, b r} : Set V) :=
      Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
        have hd := Set.disjoint_left.mp (hU'_disj idx1 idx2 hidx_ne); rcases hz2 with rfl | rfl
        · exact hz1.elim (·.2 rfl) (hd (hab_spec r).1 ·.1)
        · exact hz1.elim (hd ·.1 (hab_spec r).2.1) (·.2 rfl)
    exact exists_isPerfectMatching_induce_congr hunion_r
      (exists_isPerfectMatching_union_of_disjoint hdisj_pair ⟨Mab, hMab⟩
        (exists_isPerfectMatching_pair (hab_spec r).2.2))
  have hpm_part : ∀ t : ℕ, t ≤ k → ∃ M : (G.induce (partSet t)).Subgraph, M.IsPerfectMatching := by
    intro t; induction t with
    | zero =>
      intro _
      exact exists_isPerfectMatching_induce_congr (by ext z; simp [partSet])
        (IsFactorCritical.exists_isPerfectMatching_sdiff_singleton (hU'_fc 0) hv0)
    | succ t ih =>
      intro htk; let r₀ : Fin k := ⟨t, by omega⟩
      have hdisj_prev : Disjoint (partSet t) (pairSet r₀) := by
        refine Set.disjoint_left.mpr fun z hzp hzr ↦ ?_
        dsimp only [partSet, pairSet, r₀] at hzp hzr
        simp only [Set.mem_union, Set.mem_iUnion] at hzp
        have hno : ∀ {s : Fin (2 * k + 1)}, s.1 < 2 * t + 1 → z ∈ U' s → False := fun hs hzs ↦
          hzr.elim (Set.disjoint_left.mp (hU'_disj_val (by dsimp; omega)) hzs)
            (Set.disjoint_left.mp (hU'_disj_val (by dsimp; omega)) hzs)
        rcases hzp with ⟨hz0, _⟩ | ⟨r, hr, hz1' | hz2'⟩
        · exact hno (by simp) hz0
        · exact hno (by dsimp; omega) hz1'
        · exact hno (by dsimp; omega) hz2'
      have hpart_succ : partSet t ∪ pairSet r₀ = partSet (t + 1) := by
        ext z; simp only [partSet, Set.mem_union, Set.mem_iUnion]
        refine ⟨by rintro ((hz0 | ⟨r, hr, hzr⟩) | hzr₀) <;>
            [exact Or.inl hz0; exact Or.inr ⟨r, Nat.lt_succ_of_lt hr, hzr⟩;
             exact Or.inr ⟨r₀, Nat.lt_succ_self t, hzr₀⟩],
          fun h ↦ h.elim (fun hz0 ↦ Or.inl (Or.inl hz0)) fun ⟨r, hr, hzr⟩ ↦
            (Nat.lt_succ_iff_lt_or_eq.mp hr).elim (fun hlt ↦ Or.inl (Or.inr ⟨r, hlt, hzr⟩))
              fun heq ↦ by have hr_eq : r = r₀ := Fin.ext heq; subst hr_eq; exact Or.inr hzr⟩
      exact exists_isPerfectMatching_induce_congr hpart_succ
        (exists_isPerfectMatching_union_of_disjoint hdisj_prev (ih (by omega)) (hpm_pair r₀))
  have hpart_k : partSet k = ({v} : Set V)ᶜ := by
    ext z; simp only [partSet, pairSet, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_iUnion, Set.mem_compl_singleton_iff]
    refine ⟨?_, fun hzv ↦ ?_⟩
    · rintro (⟨_, hzv⟩ | ⟨r, _, hz1 | hz2⟩); · exact hzv
      · exact fun h ↦ Set.disjoint_left.mp (hU'_disj_val (by dsimp; omega)) (h ▸ hv0) hz1
      · exact fun h ↦ Set.disjoint_left.mp (hU'_disj_val (by dsimp; omega)) (h ▸ hv0) hz2
    · obtain ⟨s, hzs⟩ := Set.mem_iUnion.mp (hU'_union.symm ▸ Set.mem_univ z)
      rcases Nat.eq_zero_or_pos s.1 with hs0 | hspos
      · exact Or.inl ⟨(Fin.ext hs0 : s = 0) ▸ hzs, hzv⟩
      · rcases Nat.even_or_odd s.1 with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact Or.inr ⟨⟨r - 1, by omega⟩, by omega, Or.inr ((Fin.ext (by dsimp; omega) :
            (⟨2 * (r - 1) + 2, by omega⟩ : Fin (2 * k + 1)) = s).symm ▸ hzs)⟩
        · exact Or.inr ⟨⟨r, by omega⟩, by omega, Or.inl ((Fin.ext (by dsimp; omega) :
            (⟨2 * r + 1, by omega⟩ : Fin (2 * k + 1)) = s).symm ▸ hzs)⟩
  exact exists_isPerfectMatching_induce_congr hpart_k (hpm_part k le_rfl)

/-- Forward direction of Lemma `\label{lem:Odd}`: every finite factor-critical graph `G` with
`1 < Nat.card V` admits an odd-cycle factor-critical partition. -/
theorem IsFactorCritical.exists_isOddCyclePartition [Finite V] {G : SimpleGraph V}
    (hfc : G.IsFactorCritical) (hcard : 1 < Nat.card V) :
    ∃ (k : ℕ) (U : Fin (2 * k + 1) → Set V), IsOddCyclePartition G k U := by
  suffices hstrong : ∀ (n : ℕ) {W : Type u} [Finite W] (H : SimpleGraph W),
      Nat.card W = n → H.IsFactorCritical → 1 < Nat.card W →
      ∃ (k : ℕ) (U : Fin (2 * k + 1) → Set W), IsOddCyclePartition H k U from
    hstrong (Nat.card V) G rfl hfc hcard
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H hn hfcH hcardH; have : Fintype W := Fintype.ofFinite W
    obtain ⟨m, c, hc_ind, hfc_contract⟩ :=
      IsFactorCritical.exists_isInducedOddCycle_contract hfcH hcardH
    let Rem := {w : W // w ∉ Set.range c}; let W' := Option Rem
    let H' : SimpleGraph W' := contract H (Set.range c)
    have hcard_lt : Nat.card W' < Nat.card W :=
      natCard_contract_verts_lt (by have := hc_ind.toIsOddCycle.three_le_ncard; omega)
    by_cases hcard'_le : Nat.card W' ≤ 1
    · classical
      have hemp : IsEmpty Rem := ⟨fun x ↦ by
        have := Fintype.card_pos_iff.mpr ⟨x⟩
        have h1 : Nat.card W' = Fintype.card Rem + 1 :=
          Nat.card_eq_fintype_card.trans Fintype.card_option
        omega⟩
      refine ⟨m + 1, fun i : Fin (2 * (m + 1) + 1) ↦ {c ⟨i.1, by omega⟩}, by omega,
        fun i j hij ↦ Set.disjoint_singleton.mpr fun h ↦
          hij (Fin.ext (congrArg Fin.val (hc_ind.toIsOddCycle.injective h))),
        by ext w; simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]
           obtain ⟨j, rfl⟩ : w ∈ Set.range c := by by_contra h; exact hemp.false ⟨w, h⟩
           exact ⟨⟨j.1, by have := j.2; omega⟩, rfl⟩,
        fun i ↦ ⟨c ⟨i.1, by have := i.2; omega⟩, rfl⟩,
        fun i ↦ by classical exact isFactorCritical_of_card_eq_one _ Fintype.card_unique, ?_⟩
      intro i j hij; have hi2 := i.2; have hj2 := j.2
      simp only [Set.mem_singleton_iff, exists_eq_left]
      let i' : Fin (2 * m + 3) := ⟨i.1, by omega⟩; let j' : Fin (2 * m + 3) := ⟨j.1, by omega⟩
      have hsucc : j = i + 1 ↔ j' = i' + 1 := by
        constructor <;> intro h <;> rw [Fin.ext_iff, Fin.val_add] at h ⊢ <;>
          dsimp [i', j'] at h ⊢ <;> omega
      have hpred : i = j + 1 ↔ i' = j' + 1 := by
        constructor <;> intro h <;> rw [Fin.ext_iff, Fin.val_add] at h ⊢ <;>
          dsimp [i', j'] at h ⊢ <;> omega
      rw [hsucc, hpred]; refine ⟨fun hadj ↦ hc_ind.no_chord hadj, fun hadj_idx ↦ ?_⟩
      rcases hadj_idx with hji | hij'
      · simpa [i', j', hji] using hc_ind.toIsOddCycle.adj_succ i'
      · simpa [i', j', hij'] using (hc_ind.toIsOddCycle.adj_succ j').symm
    · obtain ⟨k, U', hk, hU'_disj, hU'_union, hU'_ne, hU'_fc, hU'_adj⟩ :=
        ih (Nat.card W') (hn ▸ hcard_lt) H' rfl hfc_contract (by omega)
      classical
      let proj : W → W' := fun w ↦ if hw : w ∈ Set.range c then none else some ⟨w, hw⟩
      obtain ⟨i₀, hnone_i₀⟩ := Set.mem_iUnion.mp (hU'_union.symm ▸ Set.mem_univ (none : W'))
      let U : Fin (2 * k + 1) → Set W := fun i ↦ proj ⁻¹' (U' i)
      have hproj_mem : ∀ w ∈ Set.range c, proj w = none := fun _ hw ↦ dite_eq_left hw
      have hproj_notMem : ∀ (w : W) (hw : w ∉ Set.range c), proj w = some ⟨w, hw⟩ :=
        fun _ hw ↦ dite_eq_right hw
      refine ⟨k, U, hk, fun i j hij ↦ (hU'_disj i j hij).preimage proj,
        by rw [← Set.preimage_iUnion, hU'_union, Set.preimage_univ], ?_, ?_, ?_⟩
      · intro i; by_cases hi : i = i₀
        · subst i; exact ⟨c 0, by simp [U, hproj_mem (c 0) ⟨0, rfl⟩, hnone_i₀]⟩
        · obtain ⟨_ | w, ha⟩ := hU'_ne i
          · exact (Set.disjoint_left.mp (hU'_disj i i₀ hi) ha hnone_i₀).elim
          · exact ⟨w.1, by simp [U, hproj_notMem w.1 w.2, ha]⟩
      · intro i; by_cases hi : i = i₀
        · subst i
          have hpm_cyc : ∀ {y : W}, y ∈ Set.range c →
              ∃ M : ((H.induce (U i₀)).induce {x : U i₀ | x.1 ∈ Set.range c ∧ x.1 ≠ y}).Subgraph,
                M.IsPerfectMatching := fun {y} hyc ↦ exists_isPerfectMatching_of_bij
            (fun x : (Set.range c \ {y} : Set W) ↦
              (⟨⟨x.1, by simp only [U, Set.mem_preimage, hproj_mem x.1 x.2.1]; exact hnone_i₀⟩,
                x.2⟩ : {x : U i₀ | x.1 ∈ Set.range c ∧ x.1 ≠ y}))
            (fun x ↦ ⟨x.1.1, x.2⟩) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl)
            (hc_ind.toIsOddCycle.exists_perfectMatching_erase hyc)
          have hlift : ∀ (S' : Set (U' i₀)), (∀ y : U' i₀, y ∈ S' → y.1 ≠ none) →
              (∃ M : ((H'.induce (U' i₀)).induce S').Subgraph, M.IsPerfectMatching) →
              ∃ M : ((H.induce (U i₀)).induce {x : U i₀ | ⟨proj x.1, x.2⟩ ∈ S'}).Subgraph,
                M.IsPerfectMatching := fun S' hS' ⟨M', hM'⟩ ↦ by
            refine exists_isPerfectMatching_of_rel
              (fun a b ↦ M'.Adj ⟨⟨proj a.1.1, a.1.2⟩, a.2⟩ ⟨⟨proj b.1.1, b.1.2⟩, b.2⟩)
              (fun a b hadj ↦ by
                have hanc : a.1.1 ∉ Set.range c := fun hc ↦ hS' _ a.2 (by simp [hproj_mem _ hc])
                have hbnc : b.1.1 ∉ Set.range c := fun hc ↦ hS' _ b.2 (by simp [hproj_mem _ hc])
                have hadj' : H'.Adj (proj a.1.1) (proj b.1.1) := hadj.adj_sub
                rwa [hproj_notMem a.1.1 hanc, hproj_notMem b.1.1 hbnc] at hadj')
              (fun _ _ h ↦ h.symm) fun a ↦ by
              obtain ⟨b', hb', hbu'⟩ := Subgraph.isPerfectMatching_iff.mp hM' ⟨_, a.2⟩
              cases hb_eq : b'.1.1 with
              | none => exact (hS' b'.1 b'.2 hb_eq).elim
              | some q =>
                have hqU : q.1 ∈ U i₀ := by
                  have hm := b'.1.2; rw [hb_eq] at hm; simpa [U, hproj_notMem q.1 q.2] using hm
                have hb_sub : (⟨proj q.1, hqU⟩ : U' i₀) = b'.1 :=
                  Subtype.ext ((hproj_notMem q.1 q.2).trans hb_eq.symm)
                have hqb' : (⟨proj q.1, hqU⟩ : U' i₀) ∈ S' := hb_sub ▸ b'.2
                have hb'_eq : (⟨⟨proj q.1, hqU⟩, hqb'⟩ : S') = b' := Subtype.ext hb_sub
                refine ⟨⟨⟨q.1, hqU⟩, hqb'⟩, ?_, fun d hd ↦ ?_⟩
                · change M'.Adj ⟨⟨proj a.1.1, a.1.2⟩, a.2⟩ ⟨⟨proj q.1, hqU⟩, hqb'⟩
                  rwa [hb'_eq]
                · have hd_eq : (⟨⟨proj d.1.1, d.1.2⟩, d.2⟩ : S') = b' := hbu' _ hd
                  have hd_val : proj d.1.1 = some q :=
                    (congrArg (fun v : S' ↦ v.1.1) hd_eq).trans hb_eq
                  have hdnc : d.1.1 ∉ Set.range c := fun hc ↦ by simp [hproj_mem _ hc] at hd_val
                  rw [hproj_notMem _ hdnc] at hd_val
                  exact Subtype.ext (Subtype.ext
                    (congrArg (Subtype.val : Rem → W) (Option.some.inj hd_val)))
          intro ⟨w, hw⟩; by_cases hwc : w ∈ Set.range c
          · let S' : Set (U' i₀) := ({⟨none, hnone_i₀⟩} : Set (U' i₀))ᶜ
            have hS'_eq : {x : U i₀ | ⟨proj x.1, x.2⟩ ∈ S'} =
                ({⟨w, hw⟩} : Set (U i₀))ᶜ \ {x : U i₀ | x.1 ∈ Set.range c ∧ x.1 ≠ w} := by
              ext x; change (⟨proj x.1, x.2⟩ : U' i₀) ≠ ⟨none, hnone_i₀⟩ ↔
                x ≠ ⟨w, hw⟩ ∧ ¬ (x.1 ∈ Set.range c ∧ x.1 ≠ w)
              rw [ne_eq, ne_eq, Subtype.ext_iff, Subtype.ext_iff]; dsimp only
              by_cases hxc : x.1 ∈ Set.range c
              · rw [hproj_mem x.1 hxc]
                exact ⟨fun h ↦ (h rfl).elim, fun ⟨hxw, hno⟩ ↦ (hno ⟨hxc, hxw⟩).elim⟩
              · rw [hproj_notMem x.1 hxc]
                exact ⟨fun _ ↦ ⟨fun h ↦ hxc (h ▸ hwc), fun h ↦ hxc h.1⟩, fun _ h ↦ by cases h⟩
            exact exists_isPerfectMatching_induce_congr
              (Set.union_sdiff_cancel (s := {x : U i₀ | x.1 ∈ Set.range c ∧ x.1 ≠ w})
                (t := ({⟨w, hw⟩} : Set (U i₀))ᶜ) fun x hx hxw ↦ hx.2 (congrArg Subtype.val hxw))
              (exists_isPerfectMatching_union_of_disjoint disjoint_sdiff_self_right
                (hpm_cyc hwc) (exists_isPerfectMatching_induce_congr hS'_eq
                  (hlift S' (fun y hy h ↦ hy (Subtype.ext h)) (hU'_fc i₀ ⟨none, hnone_i₀⟩))))
          · have hw_mem' : (some ⟨w, hwc⟩ : W') ∈ U' i₀ := by
              have hm := hw; simp only [U, Set.mem_preimage, hproj_notMem w hwc] at hm; exact hm
            obtain ⟨M_u, hM_u⟩ := hU'_fc i₀ ⟨some ⟨w, hwc⟩, hw_mem'⟩
            let Cw : Set (U' i₀) := ({⟨some ⟨w, hwc⟩, hw_mem'⟩} : Set (U' i₀))ᶜ
            let noneSub : Cw := ⟨⟨none, hnone_i₀⟩, fun h ↦ nomatch congrArg Subtype.val h⟩
            obtain ⟨y, hy_adj, hy_uniq⟩ := Subgraph.isPerfectMatching_iff.mp hM_u noneSub
            have hy_adj_H' : H'.Adj none y.1.1 := hy_adj.adj_sub; cases hy_eq : y.1.1 with
            | none => rw [hy_eq] at hy_adj_H'; exact (H'.loopless.irrefl none hy_adj_H').elim
            | some u =>
              rw [hy_eq] at hy_adj_H'; obtain ⟨z, hzc, hadj_zu⟩ := hy_adj_H'
              have hz_Ui₀ : z ∈ U i₀ := by
                simp only [U, Set.mem_preimage, hproj_mem z hzc]; exact hnone_i₀
              have hu_Ui₀ : u.1 ∈ U i₀ := by
                have hm := y.1.2; rw [hy_eq] at hm
                simp only [U, Set.mem_preimage, hproj_notMem u.1 u.2]; exact hm
              let S' : Set (U' i₀) := ({⟨some ⟨w, hwc⟩, hw_mem'⟩, ⟨none, hnone_i₀⟩, y.1} : Set _)ᶜ
              have hMS' : ∃ M : ((H'.induce (U' i₀)).induce S').Subgraph, M.IsPerfectMatching :=
                exists_isPerfectMatching_of_rel
                  (fun a b ↦ ∃ (ha : a.1 ∈ Cw) (hb : b.1 ∈ Cw), M_u.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩)
                  (fun _ _ ⟨_, _, h⟩ ↦ h.adj_sub)
                  (fun _ _ ⟨ha, hb, h⟩ ↦ ⟨hb, ha, h.symm⟩) fun a ↦ by
                  have haCw : a.1 ∈ Cw := fun h ↦ a.2 (Or.inl h)
                  obtain ⟨b, hb, hbu⟩ := Subgraph.isPerfectMatching_iff.mp hM_u ⟨a.1, haCw⟩
                  have hbS' : b.1 ∈ S' := by
                    rintro (hb1 | hb2 | hb3); · exact b.2 hb1
                    · have hb_eq_none : b = noneSub := Subtype.ext hb2
                      have ha_eq : (⟨a.1, haCw⟩ : Cw) = y :=
                        hy_uniq ⟨a.1, haCw⟩ (hb_eq_none ▸ hb.symm)
                      exact a.2 (Or.inr (Or.inr (congrArg Subtype.val ha_eq)))
                    · have hb_eq_y : b = y := Subtype.ext hb3
                      obtain ⟨z₀, _, hz₀u⟩ := Subgraph.isPerfectMatching_iff.mp hM_u y
                      have h1 : noneSub = z₀ := hz₀u noneSub hy_adj.symm
                      have h2 : (⟨a.1, haCw⟩ : Cw) = z₀ := hz₀u ⟨a.1, haCw⟩ (hb_eq_y ▸ hb.symm)
                      exact a.2 (Or.inr (Or.inl (congrArg Subtype.val (h2.trans h1.symm))))
                  exact ⟨⟨b.1, hbS'⟩, ⟨haCw, b.2, hb⟩, fun d ⟨_, hdCw, hd⟩ ↦
                    Subtype.ext (congrArg (Subtype.val : Cw → U' i₀) (hbu ⟨d.1, hdCw⟩ hd))⟩
              let Q1 : Set (U i₀) := {x : U i₀ | x.1 ∈ Set.range c ∧ x.1 ≠ z}
              let Qpair : Set (U i₀) := {⟨z, hz_Ui₀⟩, ⟨u.1, hu_Ui₀⟩}
              have hQrest_eq : {x : U i₀ | ⟨proj x.1, x.2⟩ ∈ S'} =
                  (({⟨w, hw⟩} : Set (U i₀))ᶜ \ Q1) \ Qpair := by
                ext x; change (⟨proj x.1, x.2⟩ : U' i₀) ∉
                    ({⟨some ⟨w, hwc⟩, hw_mem'⟩, ⟨none, hnone_i₀⟩, y.1} : Set (U' i₀)) ↔
                  ((x ≠ ⟨w, hw⟩ ∧ ¬ (x.1 ∈ Set.range c ∧ x.1 ≠ z)) ∧
                    ¬ (x = ⟨z, hz_Ui₀⟩ ∨ x = ⟨u.1, hu_Ui₀⟩))
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, not_and, not_not,
                  ne_eq, Subtype.ext_iff]
                by_cases hxc : x.1 ∈ Set.range c
                · rw [hproj_mem x.1 hxc]
                  exact ⟨fun h ↦ (h.2.1 rfl).elim,
                    fun ⟨⟨_, h2⟩, hxz, _⟩ ↦ (hxz (h2 hxc)).elim⟩
                · rw [hproj_notMem x.1 hxc, hy_eq]
                  have hsw : ¬ (some ⟨x.1, hxc⟩ : W') = some ⟨w, hwc⟩ ↔ x.1 ≠ w :=
                    ⟨fun h hxw ↦ h (congrArg some (Subtype.ext hxw)),
                     fun hxw h ↦ hxw (congrArg Subtype.val (Option.some.inj h))⟩
                  have hsn : ¬ (some ⟨x.1, hxc⟩ : W') = none := by simp
                  have hsu : ¬ (some ⟨x.1, hxc⟩ : W') = some u ↔ x.1 ≠ u.1 :=
                    ⟨fun h hxu ↦ h (congrArg some (Subtype.ext hxu)),
                     fun hxu h ↦ hxu (congrArg Subtype.val (Option.some.inj h))⟩
                  rw [hsw, hsu]
                  refine ⟨fun ⟨hxw, _, hxu⟩ ↦ ⟨⟨hxw, fun hc ↦ (hxc hc).elim⟩,
                      fun hxz ↦ hxc (hxz ▸ hzc), hxu⟩,
                    fun ⟨⟨hxw, _⟩, _, hxu⟩ ↦ ⟨hxw, hsn, hxu⟩⟩
              have hadj_zu' : (H.induce (U i₀)).Adj ⟨z, hz_Ui₀⟩ ⟨u.1, hu_Ui₀⟩ := hadj_zu
              have hQ2 :
                  ∃ M : ((H.induce (U i₀)).induce (({⟨w, hw⟩} : Set (U i₀))ᶜ \ Q1)).Subgraph,
                    M.IsPerfectMatching := exists_isPerfectMatching_induce_congr
                (Set.union_sdiff_cancel (s := Qpair) (t := ({⟨w, hw⟩} : Set (U i₀))ᶜ \ Q1)
                  fun x hx ↦ by
                    rcases hx with rfl | rfl
                    · exact ⟨fun h ↦ hwc (by
                        have hzw : z = w := congrArg (Subtype.val : U i₀ → W) h
                        exact hzw ▸ hzc), fun h ↦ h.2 rfl⟩
                    · refine ⟨fun h ↦ y.2 (Subtype.ext (hy_eq.trans (congrArg some (Subtype.ext
                        (congrArg (Subtype.val : U i₀ → W) h))))), fun h ↦ u.2 h.1⟩)
                (exists_isPerfectMatching_union_of_disjoint disjoint_sdiff_self_right
                  (exists_isPerfectMatching_pair hadj_zu')
                  (exists_isPerfectMatching_induce_congr hQrest_eq
                    (hlift S' (fun a ha h ↦ ha (Or.inr (Or.inl (Subtype.ext h)))) hMS')))
              exact exists_isPerfectMatching_induce_congr
                (Set.union_sdiff_cancel (s := Q1) (t := ({⟨w, hw⟩} : Set (U i₀))ᶜ)
                  fun x hx heq ↦ hwc (by
                    have hxw : x.1 = w := congrArg (Subtype.val : U i₀ → W) heq
                    exact hxw ▸ hx.1))
                (exists_isPerfectMatching_union_of_disjoint disjoint_sdiff_self_right
                  (hpm_cyc hzc) hQ2)
        · have hnone_not : (none : W') ∉ U' i :=
            fun hmem ↦ Set.disjoint_left.mp (hU'_disj i i₀ hi) hmem hnone_i₀
          have hnot_c : ∀ y : W, y ∈ U i → y ∉ Set.range c := fun y hy hyc ↦ by
            simp only [U, Set.mem_preimage, hproj_mem y hyc] at hy; exact hnone_not hy
          let invU : U' i → U i := fun y ↦ match y.1, y.2 with
            | none, h => (hnone_not h).elim
            | some q, hm =>
              ⟨q.1, by simp only [U, Set.mem_preimage, hproj_notMem q.1 q.2]; exact hm⟩
          exact (Iso.isFactorCritical_iff
            { toEquiv :=
                { toFun := fun x ↦ ⟨proj x.1, x.2⟩, invFun := invU,
                  left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
                    have hp := hproj_notMem x (hnot_c x hx)
                    have h1 : (⟨proj x, hx⟩ : U' i) = ⟨some ⟨x, hnot_c x hx⟩, hp ▸ hx⟩ :=
                      Subtype.ext hp
                    change (invU ⟨proj x, hx⟩).1 = x; rw [h1]),
                  right_inv := by rintro ⟨_ | q, hq⟩
                                  · exact (hnone_not hq).elim
                                  · exact Subtype.ext (hproj_notMem q.1 q.2) },
              map_rel_iff' := fun {x₁ x₂} ↦ by
                change H'.Adj (proj x₁.1) (proj x₂.1) ↔ H.Adj x₁.1 x₂.1
                rw [hproj_notMem x₁.1 (hnot_c x₁.1 x₁.2), hproj_notMem x₂.1 (hnot_c x₂.1 x₂.2)]
                exact Iff.rfl }).mpr (hU'_fc i)
      · intro i j hij; rw [← hU'_adj i j hij]; constructor
        · rintro ⟨x, hx, y, hy, hadj⟩; refine ⟨proj x, hx, proj y, hy, ?_⟩
          by_cases hxc : x ∈ Set.range c <;> by_cases hyc : y ∈ Set.range c
          · exact (Set.disjoint_left.mp (hU'_disj i j hij)
              (by simpa [U, hproj_mem x hxc] using hx)
              (by simpa [U, hproj_mem y hyc] using hy)).elim
          · simp only [H', hproj_mem x hxc, hproj_notMem y hyc]; exact ⟨x, hxc, hadj⟩
          · simp only [H', hproj_notMem x hxc, hproj_mem y hyc]; exact ⟨y, hyc, hadj⟩
          · simp only [H', hproj_notMem x hxc, hproj_notMem y hyc]; exact hadj
        · rintro ⟨_ | x, ha, _ | y, hb, hadj⟩; · exact (H'.loopless.irrefl none hadj).elim
          · obtain ⟨x, hxc, hadj_xy⟩ := hadj
            exact ⟨x, by simpa [U, hproj_mem x hxc] using ha,
              y.1, by simpa [U, hproj_notMem y.1 y.2] using hb, hadj_xy⟩
          · obtain ⟨y, hyc, hadj_xy⟩ := hadj
            exact ⟨x.1, by simpa [U, hproj_notMem x.1 x.2] using ha,
              y, by simpa [U, hproj_mem y hyc] using hb, hadj_xy⟩
          · exact ⟨x.1, by simpa [U, hproj_notMem x.1 x.2] using ha,
              y.1, by simpa [U, hproj_notMem y.1 y.2] using hb, hadj⟩

/-- **Lemma**: A finite simple graph `G` with `1 < Nat.card V` is
factor-critical if and only if there exist `k ≥ 1` and a partition `U : Fin (2 * k + 1) → Set V`
into nonempty factor-critical sets such that distinct parts have a crossing edge if and only if
their indices are cyclically adjacent. -/
theorem isFactorCritical_iff_exists_odd_cycle_partition [Finite V] (G : SimpleGraph V)
    (hcard : 1 < Nat.card V) :
    G.IsFactorCritical ↔ ∃ (k : ℕ) (U : Fin (2 * k + 1) → Set V), IsOddCyclePartition G k U :=
  ⟨fun hfc ↦ IsFactorCritical.exists_isOddCyclePartition hfc hcard,
   fun ⟨_, _, hU⟩ ↦ hU.isFactorCritical⟩

end OddCyclePartition

end SimpleGraph

end Papers.arxiv_2606_16921
