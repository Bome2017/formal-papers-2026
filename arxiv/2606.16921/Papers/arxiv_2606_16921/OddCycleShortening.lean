module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_16921.GraphPrelims

import Mathlib.Combinatorics.SimpleGraph.Walk.Chord

/-!
# Odd Cycles, Induced Odd Cycles, and Odd Shortenings

Formalization of the odd-cycle and odd-shortening results from Section 2.1 of Eli Berger and
Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem"
(`arXiv:2606.16921v1`).

## Main declarations

* Odd cycles and induced odd cycles:
  `Papers.arxiv_2606_16921.SimpleGraph.IsOddCycle`, `isOddCycle_def`, `isOddCycle_iff`,
  `IsInducedOddCycle`, `isInducedOddCycle_def`, `isInducedOddCycle_iff`,
  `IsOddCycle.injective`, `IsOddCycle.adj_succ`, `IsOddCycle.adj_pred`, `IsOddCycle.shift`,
  `IsOddCycle.ncard_range`, `IsOddCycle.three_le_ncard`, `IsOddCycle.odd_ncard`,
  `IsOddCycle.exists_perfectMatching_erase_idx`, `IsOddCycle.exists_perfectMatching_erase`,
  `IsOddCycle.exists_perfectMatching_erase_three_consecutive`, `IsOddCycle.isFactorCritical_induce`,
  `IsInducedOddCycle.toIsOddCycle`, `IsInducedOddCycle.no_chord`,
  `IsInducedOddCycle.of_le`, `IsInducedOddCycle.walk_isChordless`.
* Odd shortenings:
  `Papers.arxiv_2606_16921.SimpleGraph.IsOddShortening`, `isOddShortening_def`,
  `isOddShortening_iff`, `IsOddShortening.toIsOddCycle`, `IsOddShortening.range_subset`,
  `IsOddShortening.le_length`, `IsOddShortening.lt_length_of_not_isInduced`,
  `IsOddShortening.exists_perfectMatching_sdiff`, `IsOddShortening.exists_induced_of_le`,
  `Papers.arxiv_2606_16921.SimpleGraph.IsOddCycle.exists_oddShortening`,
  `Papers.arxiv_2606_16921.SimpleGraph.IsOddCycle.exists_strict_induced_oddShortening`,
  `Papers.arxiv_2606_16921.SimpleGraph.exists_isInducedOddCycle_subset`.

## Source correspondence

Corresponds to the first half of Section 2.1 of `3_cover.tex`
(`arXiv:2606.16921v1`): definitions of odd cycles, induced odd cycles, and odd shortenings,
near-perfect matchings on odd cycles, and Lemma `\label{lem:Short}`
(`IsOddShortening.exists_induced_of_le`, `IsOddCycle.exists_oddShortening`,
`IsOddCycle.exists_strict_induced_oddShortening`, `exists_isInducedOddCycle_subset`).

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

/-! ### 1. Odd Cycles and Induced Odd Cycles -/

section OddCycles

variable {V : Type*}

/-- An odd cycle of length `2 * m + 3` in a simple graph `G`, parametrized cyclically by
`c : Fin (2 * m + 3) → V`. -/
def IsOddCycle (G : SimpleGraph V) (m : ℕ) (c : Fin (2 * m + 3) → V) : Prop :=
  Function.Injective c ∧ ∀ i : Fin (2 * m + 3), G.Adj (c i) (c (i + 1))

/-- Definitional equality for `Papers.arxiv_2606_16921.SimpleGraph.IsOddCycle`. -/
lemma isOddCycle_def (G : SimpleGraph V) (m : ℕ) (c : Fin (2 * m + 3) → V) :
    IsOddCycle G m c =
      (Function.Injective c ∧ ∀ i : Fin (2 * m + 3), G.Adj (c i) (c (i + 1))) := by
  unfold IsOddCycle; rfl

@[simp, grind =]
lemma isOddCycle_iff (G : SimpleGraph V) (m : ℕ) (c : Fin (2 * m + 3) → V) :
    IsOddCycle G m c ↔ Function.Injective c ∧ ∀ i : Fin (2 * m + 3), G.Adj (c i) (c (i + 1)) := by
  unfold IsOddCycle; rfl

/-- An induced (chordless) odd cycle of length `2 * m + 3` in `G`. -/
def IsInducedOddCycle (G : SimpleGraph V) (m : ℕ) (c : Fin (2 * m + 3) → V) : Prop :=
  IsOddCycle G m c ∧ ∀ i j : Fin (2 * m + 3), G.Adj (c i) (c j) → j = i + 1 ∨ i = j + 1

/-- Definitional equality for `Papers.arxiv_2606_16921.SimpleGraph.IsInducedOddCycle`. -/
lemma isInducedOddCycle_def (G : SimpleGraph V) (m : ℕ) (c : Fin (2 * m + 3) → V) :
    IsInducedOddCycle G m c =
      (IsOddCycle G m c ∧ ∀ i j : Fin (2 * m + 3), G.Adj (c i) (c j) → j = i + 1 ∨ i = j + 1) := by
  unfold IsInducedOddCycle; rfl

@[simp, grind =]
lemma isInducedOddCycle_iff (G : SimpleGraph V) (m : ℕ) (c : Fin (2 * m + 3) → V) :
    IsInducedOddCycle G m c ↔
      IsOddCycle G m c ∧ ∀ i j : Fin (2 * m + 3), G.Adj (c i) (c j) → j = i + 1 ∨ i = j + 1 := by
  unfold IsInducedOddCycle; rfl

lemma IsOddCycle.injective {G : SimpleGraph V} {m : ℕ} {c : Fin (2 * m + 3) → V}
    (hc : IsOddCycle G m c) : Function.Injective c := hc.1

lemma IsOddCycle.adj_succ {G : SimpleGraph V} {m : ℕ} {c : Fin (2 * m + 3) → V}
    (hc : IsOddCycle G m c) (i : Fin (2 * m + 3)) : G.Adj (c i) (c (i + 1)) := hc.2 i

lemma IsOddCycle.adj_pred {G : SimpleGraph V} {m : ℕ} {c : Fin (2 * m + 3) → V}
    (hc : IsOddCycle G m c) (i : Fin (2 * m + 3)) : G.Adj (c i) (c (i - 1)) := by
  have h := (hc.2 (i - 1)).symm; rwa [sub_add_cancel] at h

/-- Cyclically shifting an odd cycle yields an odd cycle with the same vertex set. -/
lemma IsOddCycle.shift {G : SimpleGraph V} {m : ℕ} {c : Fin (2 * m + 3) → V}
    (hc : IsOddCycle G m c) (i₀ : Fin (2 * m + 3)) : IsOddCycle G m (fun k ↦ c (i₀ + k)) :=
  ⟨fun _ _ h ↦ add_left_cancel (hc.1 h), fun k ↦ by simpa [add_assoc] using hc.2 (i₀ + k)⟩

/-- The vertex set of an odd cycle of length `2 * m + 3` has `ncard` equal to `2 * m + 3`. -/
lemma IsOddCycle.ncard_range {G : SimpleGraph V} {m : ℕ} {c : Fin (2 * m + 3) → V}
    (hc : IsOddCycle G m c) : (Set.range c).ncard = 2 * m + 3 := by
  rw [Set.ncard_range_of_injective hc.1, Nat.card_fin]

/-- Every odd cycle has at least `3` vertices. -/
lemma IsOddCycle.three_le_ncard {G : SimpleGraph V} {m : ℕ} {c : Fin (2 * m + 3) → V}
    (hc : IsOddCycle G m c) : 3 ≤ (Set.range c).ncard := by rw [hc.ncard_range]; omega

/-- Every odd cycle has an odd number of vertices. -/
lemma IsOddCycle.odd_ncard {G : SimpleGraph V} {m : ℕ} {c : Fin (2 * m + 3) → V}
    (hc : IsOddCycle G m c) : Odd (Set.range c).ncard := by
  rw [hc.ncard_range]; exact ⟨m + 1, by omega⟩

/-- Transport a perfect matching across a graph isomorphism given by explicit maps. -/
private lemma exists_isPerfectMatching_of_bij {W₁ W₂ : Type*}
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (toFun : W₁ → W₂) (invFun : W₂ → W₁)
    (left_inv : ∀ x, invFun (toFun x) = x) (right_inv : ∀ y, toFun (invFun y) = y)
    (map_adj : ∀ x y, G₂.Adj (toFun x) (toFun y) ↔ G₁.Adj x y)
    (h : ∃ M : G₁.Subgraph, M.IsPerfectMatching) : ∃ M : G₂.Subgraph, M.IsPerfectMatching :=
  (exists_isPerfectMatching_iff_of_iso
    { toEquiv := { toFun, invFun, left_inv, right_inv }, map_rel_iff' := map_adj _ _ }).mp h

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

/-- Any even-length contiguous arc `c (i + ⟨offset + s.1, _⟩)` (`s < 2 * r`) of an odd cycle
induces a subgraph with a perfect matching. -/
private lemma IsOddCycle.exists_isPerfectMatching_arc {G : SimpleGraph V} {m : ℕ}
    {c : Fin (2 * m + 3) → V} (hc : IsOddCycle G m c) (i : Fin (2 * m + 3))
    (offset r : ℕ) (hbound : offset + 2 * r ≤ 2 * m + 3) (S : Set V) (hS_sub : S ⊆ Set.range c)
    (hS : ∀ q : Fin (2 * m + 3), c (i + q) ∈ S ↔ offset ≤ q.1 ∧ q.1 < offset + 2 * r) :
    ∃ M : (G.induce S).Subgraph, M.IsPerfectMatching := by
  let f : Fin (2 * r) → V := fun s ↦ c (i + ⟨offset + s.1, by omega⟩)
  have hrange : Set.range f = S := by
    ext v; simp only [Set.mem_range, f]; refine ⟨?_, fun hvS ↦ ?_⟩
    · rintro ⟨s, rfl⟩
      exact (hS ⟨offset + s.1, by omega⟩).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left s.2 offset⟩
    · obtain ⟨j, rfl⟩ := hS_sub hvS
      obtain ⟨hlo, hhi⟩ := (hS (j - i)).mp (by simpa [add_sub_cancel] using hvS)
      exact ⟨⟨(j - i).1 - offset, by omega⟩,
        (congrArg (fun d ↦ c (i + d)) (Fin.ext (by dsimp; omega) :
          (⟨offset + ((j - i).1 - offset), by omega⟩ : Fin (2 * m + 3)) = j - i)).trans
        (congrArg c (add_sub_cancel i j))⟩
  exact exists_isPerfectMatching_induce_congr hrange
    (exists_isPerfectMatching_of_even_pairs (fun a b h ↦ Fin.ext (by
        have h2 : offset + a.1 = offset + b.1 := congrArg Fin.val (add_left_cancel (hc.1 h))
        omega))
      fun t ht ↦ by
        have hidx : i + (⟨offset + 2 * t, by omega⟩ : Fin (2 * m + 3)) + 1 =
            i + ⟨offset + (2 * t + 1), by omega⟩ := by
          rw [add_assoc]; congr 1
          exact Fin.ext ((fin_val_add_one ⟨offset + 2 * t, by omega⟩ (by dsimp; omega)).trans
            (by dsimp; omega))
        dsimp only [f]; rw [← hidx]; exact hc.2 _)

/-- Deleting any vertex `c i` from an odd cycle leaves an induced subgraph with a perfect
matching. -/
lemma IsOddCycle.exists_perfectMatching_erase_idx {G : SimpleGraph V} {m : ℕ}
    {c : Fin (2 * m + 3) → V} (hc : IsOddCycle G m c) (i : Fin (2 * m + 3)) :
    ∃ M : (G.induce (Set.range c \ {c i})).Subgraph, M.IsPerfectMatching := by
  refine hc.exists_isPerfectMatching_arc i 1 (m + 1) (by omega) _ Set.sdiff_subset fun q ↦ ?_
  have hq := q.2; have h0 : c (i + q) = c i ↔ q.1 = 0 := by
    rw [hc.1.eq_iff, ← add_zero i, add_assoc, zero_add, add_left_cancel_iff, Fin.ext_iff,
      Fin.val_zero]
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_range, exists_apply_eq_apply,
    true_and, h0]; omega

/-- Deleting any vertex `v ∈ Set.range c` from an odd cycle leaves an induced subgraph with a
perfect matching. -/
lemma IsOddCycle.exists_perfectMatching_erase {G : SimpleGraph V} {m : ℕ}
    {c : Fin (2 * m + 3) → V} (hc : IsOddCycle G m c) {v : V} (hv : v ∈ Set.range c) :
    ∃ M : (G.induce (Set.range c \ {v})).Subgraph, M.IsPerfectMatching := by
  obtain ⟨i, rfl⟩ := hv; exact hc.exists_perfectMatching_erase_idx i

/-- Deleting three consecutive vertices `c i, c (i + 1), c (i + 2)` from an odd cycle leaves an
induced subgraph with a perfect matching. -/
lemma IsOddCycle.exists_perfectMatching_erase_three_consecutive {G : SimpleGraph V} {m : ℕ}
    {c : Fin (2 * m + 3) → V} (hc : IsOddCycle G m c) (i : Fin (2 * m + 3)) :
    ∃ M : (G.induce (Set.range c \ {c i, c (i + 1), c (i + 2)})).Subgraph, M.IsPerfectMatching := by
  refine hc.exists_isPerfectMatching_arc i 3 m (by omega) _ Set.sdiff_subset fun q ↦ ?_
  have hq := q.2
  have h_nat : ∀ (r : ℕ) (hr : r < 2 * m + 3), c (i + q) = c (i + ⟨r, hr⟩) ↔ q.1 = r :=
    fun r hr ↦ by rw [hc.1.eq_iff, add_left_cancel_iff, Fin.ext_iff]
  have h0 : c (i + q) = c i ↔ q.1 = 0 := by simpa using h_nat 0 (by omega)
  have h1 : c (i + q) = c (i + 1) ↔ q.1 = 1 := by
    simpa [show (⟨1, by omega⟩ : Fin (2 * m + 3)) = 1 from
      Fin.ext (Nat.mod_eq_of_lt (by omega)).symm] using h_nat 1 (by omega)
  have h2 : c (i + q) = c (i + 2) ↔ q.1 = 2 := by
    simpa [show (⟨2, by omega⟩ : Fin (2 * m + 3)) = 2 from
      Fin.ext (Nat.mod_eq_of_lt (by omega)).symm] using h_nat 2 (by omega)
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
    exists_apply_eq_apply, true_and, h0, h1, h2]; omega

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

/-- Every odd cycle induces a factor-critical subgraph. -/
lemma IsOddCycle.isFactorCritical_induce {G : SimpleGraph V} {m : ℕ}
    {c : Fin (2 * m + 3) → V} (hc : IsOddCycle G m c) :
    (G.induce (Set.range c)).IsFactorCritical := fun ⟨_, hv⟩ ↦
  (exists_isPerfectMatching_compl_singleton_iff hv).mpr (hc.exists_perfectMatching_erase hv)

/-- Underlying odd cycle of an induced odd cycle. -/
lemma IsInducedOddCycle.toIsOddCycle {G : SimpleGraph V} {m : ℕ}
    {c : Fin (2 * m + 3) → V} (hc : IsInducedOddCycle G m c) : IsOddCycle G m c := hc.1

/-- An induced odd cycle has no chords: adjacent cycle vertices are consecutive. -/
lemma IsInducedOddCycle.no_chord {G : SimpleGraph V} {m : ℕ}
    {c : Fin (2 * m + 3) → V} (hc : IsInducedOddCycle G m c)
    {i j : Fin (2 * m + 3)} (hadj : G.Adj (c i) (c j)) : j = i + 1 ∨ i = j + 1 :=
  hc.2 i j hadj

/-- If `c` is an induced odd cycle in a supergraph `G'` and `c` is an odd cycle in `G ≤ G'`,
then `c` is already an induced odd cycle in `G`. -/
lemma IsInducedOddCycle.of_le {G G' : SimpleGraph V} (hle : G ≤ G') {m : ℕ}
    {c : Fin (2 * m + 3) → V} (hc : IsOddCycle G m c) (hc' : IsInducedOddCycle G' m c) :
    IsInducedOddCycle G m c := ⟨hc, fun i j hadj ↦ hc'.2 i j (hle hadj)⟩

/-- Any walk supported on an induced odd cycle `c` that contains every cycle edge between
vertices of its support is chordless. -/
lemma IsInducedOddCycle.walk_isChordless {G : SimpleGraph V} {m : ℕ}
    {c : Fin (2 * m + 3) → V} (hc : IsInducedOddCycle G m c) {u v : V} (p : G.Walk u v)
    (hsupp : ∀ w ∈ p.support, w ∈ Set.range c)
    (hedges : ∀ i : Fin (2 * m + 3),
      c i ∈ p.support → c (i + 1) ∈ p.support → s(c i, c (i + 1)) ∈ p.edges) : p.IsChordless := by
  rw [Walk.isChordless_iff_forall_mem_edges]; intro x y hx hy hadj
  obtain ⟨i, rfl⟩ := hsupp x hx; obtain ⟨j, rfl⟩ := hsupp y hy
  rcases hc.2 i j hadj with rfl | rfl
  · exact hedges i hx hy
  · rw [Sym2.eq_swap]; exact hedges j hy hx

end OddCycles

/-! ### 2. Odd Shortenings (`lem:Short`) -/

section OddShortening

variable {V : Type*}

/-- An odd cycle `c'` of length `2 * m' + 3` in `G` is an *odd shortening* of an odd cycle `c` of
length `2 * m + 3` if `c'` is obtained by partitioning `c` into `2 * m' + 3` consecutive arcs of
odd length along `c` (each either an original cycle edge of length `1` or an odd path of length
`≥ 3` replaced by a chord in `G`). Equivalently, up to a cyclic shift `a` of `c`, the vertices of
`c'` appear in strictly increasing index order `0 = f 0 < f 1 < ... < f (2 * m' + 2) < 2 * m + 3`
with odd consecutive gaps `f r.succ - f r.castSucc` and even `f (Fin.last (2 * m' + 2))` (so the
wrap-around gap `(2 * m + 3) - f (Fin.last (2 * m' + 2))` is also odd). -/
def IsOddShortening (G : SimpleGraph V) {m m' : ℕ}
    (c : Fin (2 * m + 3) → V) (c' : Fin (2 * m' + 3) → V) : Prop :=
  IsOddCycle G m' c' ∧
    ∃ (a : Fin (2 * m + 3)) (f : Fin (2 * m' + 3) → ℕ)
      (hfbnd : ∀ r : Fin (2 * m' + 3), f r < 2 * m + 3),
      f 0 = 0 ∧ StrictMono f ∧ Even (f (Fin.last (2 * m' + 2))) ∧
      (∀ r : Fin (2 * m' + 2), Odd (f r.succ - f r.castSucc)) ∧
      ∀ r : Fin (2 * m' + 3), c' r = c (a + ⟨f r, hfbnd r⟩)

/-- Definitional equality for `Papers.arxiv_2606_16921.SimpleGraph.IsOddShortening`. -/
lemma isOddShortening_def (G : SimpleGraph V) {m m' : ℕ}
    (c : Fin (2 * m + 3) → V) (c' : Fin (2 * m' + 3) → V) :
    IsOddShortening G c c' =
      (IsOddCycle G m' c' ∧
        ∃ (a : Fin (2 * m + 3)) (f : Fin (2 * m' + 3) → ℕ)
          (hfbnd : ∀ r : Fin (2 * m' + 3), f r < 2 * m + 3),
          f 0 = 0 ∧ StrictMono f ∧ Even (f (Fin.last (2 * m' + 2))) ∧
          (∀ r : Fin (2 * m' + 2), Odd (f r.succ - f r.castSucc)) ∧
          ∀ r : Fin (2 * m' + 3), c' r = c (a + ⟨f r, hfbnd r⟩)) := by
  unfold IsOddShortening; rfl

@[simp, grind =]
lemma isOddShortening_iff (G : SimpleGraph V) {m m' : ℕ}
    (c : Fin (2 * m + 3) → V) (c' : Fin (2 * m' + 3) → V) :
    IsOddShortening G c c' ↔
      IsOddCycle G m' c' ∧
        ∃ (a : Fin (2 * m + 3)) (f : Fin (2 * m' + 3) → ℕ)
          (hfbnd : ∀ r : Fin (2 * m' + 3), f r < 2 * m + 3),
          f 0 = 0 ∧ StrictMono f ∧ Even (f (Fin.last (2 * m' + 2))) ∧
          (∀ r : Fin (2 * m' + 2), Odd (f r.succ - f r.castSucc)) ∧
          ∀ r : Fin (2 * m' + 3), c' r = c (a + ⟨f r, hfbnd r⟩) := by
  unfold IsOddShortening; rfl

/-- The underlying odd cycle of an odd shortening. -/
lemma IsOddShortening.toIsOddCycle {G : SimpleGraph V} {m m' : ℕ}
    {c : Fin (2 * m + 3) → V} {c' : Fin (2 * m' + 3) → V}
    (hshort : IsOddShortening G c c') : IsOddCycle G m' c' := hshort.1

/-- An odd shortening uses only vertices of the original cycle. -/
lemma IsOddShortening.range_subset {G : SimpleGraph V} {m m' : ℕ}
    {c : Fin (2 * m + 3) → V} {c' : Fin (2 * m' + 3) → V}
    (hshort : IsOddShortening G c c') : Set.range c' ⊆ Set.range c := by
  obtain ⟨_, a, f, hfbnd, _, _, _, _, hc'eq⟩ := hshort
  rintro _ ⟨r, rfl⟩
  exact ⟨a + ⟨f r, hfbnd r⟩, (hc'eq r).symm⟩

private lemma strictMono_val_le {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) :
    ∀ r : Fin n, r.1 ≤ f r := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : f ⟨k, Nat.lt_of_succ_lt hk⟩ < f ⟨k + 1, hk⟩ :=
      hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have hle := ih (Nat.lt_of_succ_lt hk)
    dsimp only at hle ⊢
    omega

/-- An odd shortening never increases the cycle length. -/
lemma IsOddShortening.le_length {G : SimpleGraph V} {m m' : ℕ}
    {c : Fin (2 * m + 3) → V} {c' : Fin (2 * m' + 3) → V}
    (hshort : IsOddShortening G c c') : m' ≤ m := by
  obtain ⟨_, _, f, hfbnd, _, hfmono, _, _, _⟩ := hshort
  have hlo : (Fin.last (2 * m' + 2)).1 ≤ f (Fin.last (2 * m' + 2)) := strictMono_val_le hfmono _
  have hhi : f (Fin.last (2 * m' + 2)) < 2 * m + 3 := hfbnd _
  rw [Fin.val_last] at hlo
  omega

/-- An induced odd shortening of a non-induced odd cycle has strictly smaller length. -/
lemma IsOddShortening.lt_length_of_not_isInduced {G : SimpleGraph V} {m m' : ℕ}
    {c : Fin (2 * m + 3) → V} {c' : Fin (2 * m' + 3) → V}
    (hshort : IsOddShortening G c c') (hc : IsOddCycle G m c)
    (hnot : ¬ IsInducedOddCycle G m c) (hc' : IsInducedOddCycle G m' c') : m' < m := by
  have hle : m' ≤ m := hshort.le_length
  by_contra hge
  have hmeq : m = m' := by omega
  rcases hmeq with rfl
  obtain ⟨_, a, f, hfbnd, _, hfmono, _, _, hc'eq⟩ := hshort
  have hf_le : ∀ (d : ℕ) (hd : d ≤ 2 * m + 2),
      f ⟨2 * m + 2 - d, by omega⟩ ≤ 2 * m + 2 - d := by
    intro d
    induction d with
    | zero =>
      intro _
      have hhi := hfbnd ⟨2 * m + 2 - 0, by omega⟩
      omega
    | succ d ih =>
      intro hd
      have hlt : f ⟨2 * m + 2 - (d + 1), by omega⟩ < f ⟨2 * m + 2 - d, by omega⟩ :=
        hfmono (Fin.mk_lt_mk.mpr (by omega))
      have hprev := ih (by omega)
      omega
  have hf_id : ∀ r : Fin (2 * m + 3), f r = r.1 := fun r ↦ by
    have hlo : r.1 ≤ f r := strictMono_val_le hfmono r
    have hhi_raw := hf_le (2 * m + 2 - r.1) (by have := r.2; omega)
    have hidx : (⟨2 * m + 2 - (2 * m + 2 - r.1), by have := r.2; omega⟩ : Fin (2 * m + 3)) = r :=
      Fin.ext (by have := r.2; dsimp only; omega)
    rw [hidx] at hhi_raw
    have := r.2; omega
  have hc'_shift : ∀ r : Fin (2 * m + 3), c' r = c (a + r) := fun r ↦ by
    rw [hc'eq r]; congr 2; exact Fin.ext (hf_id r)
  apply hnot
  refine ⟨hc, fun i j hadj ↦ ?_⟩
  have hadj' : G.Adj (c' (i - a)) (c' (j - a)) := by
    rwa [hc'_shift (i - a), hc'_shift (j - a), add_sub_cancel, add_sub_cancel]
  rcases hc'.no_chord hadj' with h1 | h2
  · left
    calc j = a + (j - a) := (add_sub_cancel a j).symm
      _ = a + ((i - a) + 1) := by rw [h1]
      _ = (a + (i - a)) + 1 := (add_assoc _ _ _).symm
      _ = i + 1 := by rw [add_sub_cancel]
  · right
    calc i = a + (i - a) := (add_sub_cancel a i).symm
      _ = a + ((j - a) + 1) := by rw [h2]
      _ = (a + (j - a)) + 1 := (add_assoc _ _ _).symm
      _ = j + 1 := by rw [add_sub_cancel]

/-- A contiguous even-length arc `{c₀ (a + q) | start ≤ q.1 ∧ q.1 < start + 2 * t}` on an odd
cycle `c₀` admits a perfect matching in `G₀`. -/
private lemma exists_pm_cycle_arc {G₀ : SimpleGraph V} {m₀ : ℕ}
    {c₀ : Fin (2 * m₀ + 3) → V} (hc₀ : IsOddCycle G₀ m₀ c₀)
    (a : Fin (2 * m₀ + 3)) (start t : ℕ) (hb : start + 2 * t ≤ 2 * m₀ + 3) :
    ∃ M : (G₀.induce {v | ∃ q : Fin (2 * m₀ + 3),
      start ≤ q.1 ∧ q.1 < start + 2 * t ∧ c₀ (a + q) = v}).Subgraph, M.IsPerfectMatching :=
  hc₀.exists_isPerfectMatching_arc a start t hb _
    (by rintro _ ⟨q, _, _, rfl⟩; exact ⟨_, rfl⟩)
    fun q ↦ ⟨fun ⟨q', hlo, hhi, hq'⟩ ↦ by
        have hqq' : q' = q := add_left_cancel (hc₀.injective hq')
        subst hqq'; exact ⟨hlo, hhi⟩,
      fun ⟨hlo, hhi⟩ ↦ ⟨q, hlo, hhi, rfl⟩⟩

/-- Deleting the vertices of an odd shortening `c'` from an odd cycle `c` in `G₀` leaves an
induced subgraph of `G₀` admitting a perfect matching (using only edges of `c`). -/
lemma IsOddShortening.exists_perfectMatching_sdiff {G₀ G : SimpleGraph V} {m m' : ℕ}
    {c : Fin (2 * m + 3) → V} {c' : Fin (2 * m' + 3) → V}
    (hshort : IsOddShortening G c c') (hc₀ : IsOddCycle G₀ m c) :
    ∃ M : (G₀.induce (Set.range c \ Set.range c')).Subgraph, M.IsPerfectMatching := by
  obtain ⟨_, a, f, hfbnd, hf0, hfmono, hfeven, hfgaps, hc'eq⟩ := hshort
  have hrange_c' : Set.range c' =
      Set.range (fun r : Fin (2 * m' + 3) ↦ c (a + ⟨f r, hfbnd r⟩)) := by
    ext v; simp only [Set.mem_range, hc'eq]
  rw [hrange_c']
  let c₁ : Fin (2 * m' + 3) → V := fun r ↦ c (a + ⟨f r, hfbnd r⟩)
  let gapSet : ℕ → Set V := fun t ↦ {v | ∃ (r : ℕ) (hr : r < t) (hr' : r < 2 * m' + 2)
    (q : Fin (2 * m + 3)), f ⟨r, by omega⟩ < q.1 ∧ q.1 < f ⟨r + 1, by omega⟩ ∧ c (a + q) = v}
  have hpm_gaps : ∀ (t : ℕ) (ht : t ≤ 2 * m' + 2),
      ∃ M : (G₀.induce (gapSet t)).Subgraph, M.IsPerfectMatching := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨⊥, Subgraph.isPerfectMatching_iff.mpr fun x ↦ ?_⟩
      rcases x.2 with ⟨r, hr, _⟩
      omega
    | succ t ih =>
      intro ht
      obtain ⟨k, hk⟩ := hfgaps ⟨t, by omega⟩
      let start := f ⟨t, by omega⟩ + 1
      let singleGap : Set V := {v | ∃ q : Fin (2 * m + 3),
        start ≤ q.1 ∧ q.1 < start + 2 * k ∧ c (a + q) = v}
      have hbnd_single : start + 2 * k ≤ 2 * m + 3 := by
        have hlt := hfbnd ⟨t + 1, by omega⟩
        dsimp [start]; change f ⟨t + 1, _⟩ - f ⟨t, _⟩ = 2 * k + 1 at hk
        omega
      have hdisj : Disjoint (gapSet t) singleGap := by
        rw [Set.disjoint_left]
        rintro w ⟨r, hrt, _, q₁, _, hq₁_hi, rfl⟩ ⟨q₂, hq₂_lo, _, hq₂⟩
        have hqeq : q₁ = q₂ := add_left_cancel (hc₀.injective hq₂.symm)
        subst hqeq
        have hle_t : f ⟨r + 1, by omega⟩ ≤ f ⟨t, by omega⟩ :=
          hfmono.monotone (Fin.mk_le_mk.mpr (by omega))
        dsimp [start] at hq₂_lo
        omega
      have hunion : gapSet t ∪ singleGap = gapSet (t + 1) := by
        ext w
        simp only [gapSet, singleGap, start, Set.mem_union, Set.mem_ofPred_eq]
        change (∃ (r : ℕ) (_ : r < t) (_ : r < 2 * m' + 2) (q : Fin (2 * m + 3)),
            f ⟨r, _⟩ < q.1 ∧ q.1 < f ⟨r + 1, _⟩ ∧ c (a + q) = w) ∨ _ ↔ _
        change f ⟨t + 1, _⟩ - f ⟨t, _⟩ = 2 * k + 1 at hk
        constructor
        · rintro (⟨r, hrt, hr', q, hlo, hhi, rfl⟩ | ⟨q, hlo, hhi, rfl⟩)
          · exact ⟨r, by omega, hr', q, hlo, hhi, rfl⟩
          · exact ⟨t, by omega, by omega, q, by omega, by omega, rfl⟩
        · rintro ⟨r, hrt, hr', q, hlo, hhi, rfl⟩
          by_cases hrt' : r < t
          · exact Or.inl ⟨r, hrt', hr', q, hlo, hhi, rfl⟩
          · have hreq : r = t := by omega
            subst hreq
            exact Or.inr ⟨q, by omega, by omega, rfl⟩
      exact exists_isPerfectMatching_induce_congr hunion
        (exists_isPerfectMatching_union_of_disjoint hdisj (ih (by omega))
          (exists_pm_cycle_arc hc₀ a start k hbnd_single))
  obtain ⟨k_end, hk_end⟩ := hfeven
  have hflast : f (Fin.last (2 * m' + 2)) < 2 * m + 3 := hfbnd _
  let tailStart := f (Fin.last (2 * m' + 2)) + 1
  let tailLen := m + 1 - k_end
  let tailSet : Set V := {v | ∃ q : Fin (2 * m + 3),
    tailStart ≤ q.1 ∧ q.1 < tailStart + 2 * tailLen ∧ c (a + q) = v}
  have hbnd_tail : tailStart + 2 * tailLen ≤ 2 * m + 3 := by
    dsimp [tailStart, tailLen]; omega
  have hdisj_tail : Disjoint (gapSet (2 * m' + 2)) tailSet := by
    rw [Set.disjoint_left]
    rintro w ⟨r, hr, _, q₁, _, hq₁_hi, rfl⟩ ⟨q₂, hq₂_lo, _, hq₂⟩
    have hqeq : q₁ = q₂ := add_left_cancel (hc₀.injective hq₂.symm)
    subst hqeq
    have hle_last : f ⟨r + 1, by omega⟩ ≤ f (Fin.last (2 * m' + 2)) :=
      hfmono.monotone (Fin.mk_le_mk.mpr (by omega))
    dsimp [tailStart] at hq₂_lo
    omega
  have hunion_all : gapSet (2 * m' + 2) ∪ tailSet = Set.range c \ Set.range c₁ := by
    ext w
    simp only [gapSet, tailSet, tailStart, tailLen, c₁, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_sdiff, Set.mem_range]
    constructor
    · rintro (⟨r, hr, _, q, hlo, hhi, rfl⟩ | ⟨q, hlo, _, rfl⟩)
      · refine ⟨⟨a + q, rfl⟩, fun ⟨s, hs⟩ ↦ ?_⟩
        have hqeq : ⟨f s, hfbnd s⟩ = q := add_left_cancel (hc₀.injective hs)
        have hv := congrArg Fin.val hqeq; dsimp only at hv
        by_cases hsr : s.1 ≤ r
        · have hle1 : f s ≤ f ⟨r, by omega⟩ := hfmono.monotone hsr
          omega
        · have hle2 : f ⟨r + 1, by omega⟩ ≤ f s := hfmono.monotone (Nat.not_le.mp hsr)
          omega
      · refine ⟨⟨a + q, rfl⟩, fun ⟨s, hs⟩ ↦ ?_⟩
        have hqeq : ⟨f s, hfbnd s⟩ = q := add_left_cancel (hc₀.injective hs)
        have hv := congrArg Fin.val hqeq; dsimp only at hv
        have hs2 := s.2
        have hle3 : f s ≤ f (Fin.last (2 * m' + 2)) :=
          hfmono.monotone (Fin.le_last s)
        omega
    · rintro ⟨⟨s, rfl⟩, hnot⟩
      let q := s - a
      have hsq : c (a + q) = c s := by simp [q, add_sub_cancel]
      have hq_not_f : ∀ r : Fin (2 * m' + 3), q.1 ≠ f r := by
        intro r hqr
        apply hnot
        refine ⟨r, ?_⟩
        have hqeq : (⟨f r, hfbnd r⟩ : Fin (2 * m + 3)) = q := Fin.ext hqr.symm
        rw [hqeq]; exact hsq
      by_cases hq_gt : f (Fin.last (2 * m' + 2)) < q.1
      · have hq2 := q.2
        have hq_gt' : k_end + k_end < (s - a).1 := by
          have h1 : f (Fin.last (2 * m' + 2)) < (s - a).1 := hq_gt
          rwa [hk_end] at h1
        have hq2' : (s - a).1 < 2 * m + 3 := hq2
        exact Or.inr ⟨q, by omega, by omega, hsq⟩
      · have hq_lt_last : q.1 < f (Fin.last (2 * m' + 2)) :=
          lt_of_le_of_ne (Nat.not_lt.mp hq_gt) (hq_not_f (Fin.last (2 * m' + 2)))
        have hex_r : ∃ (r : ℕ) (hr : r < 2 * m' + 2),
            f ⟨r, by omega⟩ < q.1 ∧ q.1 < f ⟨r + 1, by omega⟩ := by
          by_contra hno_r
          push Not at hno_r
          have hall_le : ∀ (t : ℕ) (ht : t ≤ 2 * m' + 2), f ⟨t, by omega⟩ < q.1 := by
            intro t
            induction t with
            | zero =>
              intro _
              have h0 : (⟨0, by omega⟩ : Fin (2 * m' + 3)) = 0 := rfl
              rw [h0, hf0]
              have hne0 := hq_not_f 0
              rw [hf0] at hne0
              omega
            | succ t ih =>
              intro ht
              have hprev := ih (by omega)
              have hle' := hno_r t (by omega) hprev
              have hne' := hq_not_f ⟨t + 1, by omega⟩
              omega
          have hlast_lt := hall_le (2 * m' + 2) le_rfl
          have hlast_eq : (⟨2 * m' + 2, by omega⟩ : Fin (2 * m' + 3)) =
              Fin.last (2 * m' + 2) := Fin.ext rfl
          rw [hlast_eq] at hlast_lt
          omega
        obtain ⟨r, hr, hlo, hhi⟩ := hex_r
        exact Or.inl ⟨r, hr, hr, q, hlo, hhi, hsq⟩
  exact exists_isPerfectMatching_induce_congr hunion_all
    (exists_isPerfectMatching_union_of_disjoint hdisj_tail (hpm_gaps (2 * m' + 2) le_rfl)
      (exists_pm_cycle_arc hc₀ a tailStart tailLen hbnd_tail))

/-- **Lemma**: Every odd cycle `c` in a subgraph `G₀ ≤ G` admits an odd
shortening `c'` in `G` (`m' ≤ m`) that is an induced odd cycle in `G`. -/
theorem IsOddShortening.exists_induced_of_le {G₀ G : SimpleGraph V} (hle : G₀ ≤ G) {m : ℕ}
    {c : Fin (2 * m + 3) → V} (hc₀ : IsOddCycle G₀ m c) :
    ∃ (m' : ℕ) (c' : Fin (2 * m' + 3) → V),
      m' ≤ m ∧ IsOddShortening G c c' ∧ IsInducedOddCycle G m' c' := by
  suffices h_mono : ∀ (k : ℕ) (a : Fin (2 * m + 3)) (f : Fin (2 * k + 3) → ℕ)
      (hfbnd : ∀ r : Fin (2 * k + 3), f r < 2 * m + 3),
      f 0 = 0 → StrictMono f → Even (f (Fin.last (2 * k + 2))) →
      (∀ r : Fin (2 * k + 2), Odd (f r.succ - f r.castSucc)) →
      IsOddCycle G k (fun r ↦ c (a + ⟨f r, hfbnd r⟩)) →
      ∃ (m' : ℕ) (c' : Fin (2 * m' + 3) → V),
        IsOddShortening G c c' ∧ IsInducedOddCycle G m' c' by
    have hc_G : IsOddCycle G m c := ⟨hc₀.injective, fun i ↦ hle (hc₀.adj_succ i)⟩
    have hc_eq : (fun r : Fin (2 * m + 3) ↦ c (0 + ⟨r.1, r.2⟩)) = c := by
      ext r; simp
    obtain ⟨m', c', hshort, hind⟩ := h_mono m 0 (fun r ↦ r.1) (fun r ↦ r.2) rfl
      (fun _ _ h ↦ h) ⟨m + 1, by dsimp [Fin.last]; omega⟩
      (fun r ↦ ⟨0, by dsimp [Fin.succ, Fin.castSucc]; omega⟩) (by rwa [hc_eq])
    exact ⟨m', c', hshort.le_length, hshort, hind⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a f hfbnd hf0 hfmono hfeven hfgaps hc
    let c' : Fin (2 * k + 3) → V := fun r ↦ c (a + ⟨f r, hfbnd r⟩)
    by_cases hind : ∀ i j : Fin (2 * k + 3), G.Adj (c' i) (c' j) → j = i + 1 ∨ i = j + 1
    · exact ⟨k, c', ⟨hc, a, f, hfbnd, hf0, hfmono, hfeven, hfgaps, fun _ ↦ rfl⟩, ⟨hc, hind⟩⟩
    · push Not at hind
      obtain ⟨i₀, j₀, hadj₀, hj1₀, hi1₀⟩ := hind
      have hex_ordered : ∃ i j : Fin (2 * k + 3),
          G.Adj (c' i) (c' j) ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧ i.1 < j.1 := by
        rcases lt_trichotomy i₀.1 j₀.1 with hlt | heq | hgt
        · exact ⟨i₀, j₀, hadj₀, hj1₀, hi1₀, hlt⟩
        · exact (G.loopless.irrefl (c' i₀) ((Fin.ext heq : i₀ = j₀) ▸ hadj₀)).elim
        · exact ⟨j₀, i₀, hadj₀.symm, hi1₀, hj1₀, hgt⟩
      obtain ⟨i, j, hadj, hj1, hi1, hij⟩ := hex_ordered
      have hi2 := i.2
      have hj2 := j.2
      have hd_ne1 : j.1 - i.1 ≠ 1 := fun hd1 ↦ hj1 (Fin.ext (by
        rw [fin_val_add_one i (by omega)]; omega))
      have hd_ne_last : j.1 - i.1 ≠ 2 * k + 2 := fun hdl ↦ hi1 (Fin.ext (by
        rw [fin_val_add_one_eq_zero j (by omega)]; omega))
      have hd_bounds : 2 ≤ j.1 - i.1 ∧ j.1 - i.1 ≤ 2 * k + 1 := by omega
      have h_parity : ∀ (d : ℕ) (hd : i.1 + d < 2 * k + 3),
          Even d ↔ Even (f ⟨i.1 + d, hd⟩ - f i) := by
        intro d
        induction d with
        | zero =>
          intro hd
          have hieq : (⟨i.1 + 0, hd⟩ : Fin (2 * k + 3)) = i := Fin.ext (by simp)
          rw [hieq, Nat.sub_self]
        | succ d ih_d =>
          intro hd
          have hstep_le : f i ≤ f ⟨i.1 + d, by omega⟩ :=
            hfmono.monotone (Fin.mk_le_mk.mpr (by omega))
          have hstep_lt : f ⟨i.1 + d, by omega⟩ ≤ f ⟨i.1 + (d + 1), hd⟩ :=
            (hfmono (Fin.mk_lt_mk.mpr (by omega))).le
          let A : ℕ := f ⟨i.1 + d, by omega⟩ - f i
          let B : ℕ := f ⟨i.1 + (d + 1), hd⟩ - f ⟨i.1 + d, by omega⟩
          have hdiff : f ⟨i.1 + (d + 1), hd⟩ - f i = A + B := by
            dsimp [A, B]; omega
          have hodd_step : Odd B := by
            have hraw := hfgaps ⟨i.1 + d, by omega⟩
            have heq_idx : (⟨i.1 + d, by omega⟩ : Fin (2 * k + 2)).succ =
                ⟨i.1 + (d + 1), hd⟩ := Fin.ext (by dsimp only [Fin.succ]; omega)
            have heq_cast : (⟨i.1 + d, by omega⟩ : Fin (2 * k + 2)).castSucc =
                ⟨i.1 + d, by omega⟩ := rfl
            change Odd (f ⟨i.1 + (d + 1), hd⟩ - f ⟨i.1 + d, by omega⟩)
            rwa [heq_idx, heq_cast] at hraw
          have h_ih : Even d ↔ Even A := ih_d (by omega)
          rw [hdiff]
          obtain ⟨u, hu⟩ := hodd_step
          constructor
          · rintro ⟨v, hv⟩
            rcases Nat.even_or_odd A with ⟨w, hw⟩ | ⟨w, hw⟩
            · obtain ⟨z, hz⟩ := h_ih.mpr ⟨w, hw⟩
              omega
            · exact ⟨w + u + 1, by omega⟩
          · rintro ⟨w, hw⟩
            rcases Nat.even_or_odd d with ⟨z, hz⟩ | ⟨z, hz⟩
            · obtain ⟨v, hv⟩ := h_ih.mp ⟨z, hz⟩
              omega
            · exact ⟨z + 1, by omega⟩
      have h_par_ij : Even (j.1 - i.1) ↔ Even (f j - f i) := by
        have h1 := h_parity (j.1 - i.1) (by omega)
        have hjeq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin (2 * k + 3)) = j :=
          Fin.ext (by dsimp only; omega)
        rwa [hjeq] at h1
      rcases Nat.even_or_odd (j.1 - i.1) with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hq_bounds : 1 ≤ q ∧ q ≤ k := by omega
        let k₁ : ℕ := q - 1
        let a₁ : Fin (2 * m + 3) := a + ⟨f i, hfbnd i⟩
        let f₁ : Fin (2 * k₁ + 3) → ℕ := fun r ↦ f ⟨i.1 + r.1, by have := r.2; omega⟩ - f i
        have hf₁0 : f₁ 0 = 0 := by
          dsimp [f₁]; rw [Nat.sub_self]
        have hf₁mono : StrictMono f₁ := by
          intro r₁ r₂ hr
          dsimp [f₁]
          have h1 : f i ≤ f ⟨i.1 + r₁.1, by have := r₁.2; omega⟩ :=
            hfmono.monotone (Fin.mk_le_mk.mpr (by omega))
          have h2 : f ⟨i.1 + r₁.1, by have := r₁.2; omega⟩ <
              f ⟨i.1 + r₂.1, by have := r₂.2; omega⟩ :=
            hfmono (Fin.mk_lt_mk.mpr (by omega))
          omega
        have hf₁bnd : ∀ r : Fin (2 * k₁ + 3), f₁ r < 2 * m + 3 := by
          intro r
          have hlt := hfbnd ⟨i.1 + r.1, by have := r.2; omega⟩
          dsimp [f₁]; omega
        have hf₁last_eq : f₁ (Fin.last (2 * k₁ + 2)) = f j - f i := by
          dsimp [f₁, Fin.last]
          have hjeq : (⟨i.1 + (2 * k₁ + 2), by omega⟩ : Fin (2 * k + 3)) = j :=
            Fin.ext (by dsimp only [k₁]; omega)
          rw [hjeq]
        have hf₁even : Even (f₁ (Fin.last (2 * k₁ + 2))) := by
          rw [hf₁last_eq]
          exact h_par_ij.mp ⟨q, hq⟩
        have hf₁gaps : ∀ r : Fin (2 * k₁ + 2), Odd (f₁ r.succ - f₁ r.castSucc) := by
          intro r
          have hr := r.2
          dsimp [f₁, Fin.succ, Fin.castSucc]
          have h1 : f i ≤ f ⟨i.1 + r.1, by omega⟩ :=
            hfmono.monotone (Fin.mk_le_mk.mpr (by omega))
          have h2 : f ⟨i.1 + r.1, by omega⟩ ≤ f ⟨i.1 + (r.1 + 1), by omega⟩ :=
            (hfmono (Fin.mk_lt_mk.mpr (by omega))).le
          have hdiff : (f ⟨i.1 + (r.1 + 1), by omega⟩ - f i) - (f ⟨i.1 + r.1, by omega⟩ - f i) =
              f (⟨i.1 + r.1, by omega⟩ : Fin (2 * k + 2)).succ -
                f (⟨i.1 + r.1, by omega⟩ : Fin (2 * k + 2)).castSucc := by
            have heq : (⟨i.1 + (r.1 + 1), by omega⟩ : Fin (2 * k + 3)) =
                (⟨i.1 + r.1, by omega⟩ : Fin (2 * k + 2)).succ :=
              Fin.ext (by dsimp only [Fin.succ]; omega)
            have heq_cast : (⟨i.1 + r.1, by omega⟩ : Fin (2 * k + 2)).castSucc =
                ⟨i.1 + r.1, by omega⟩ := rfl
            rw [heq_cast, ← heq]; omega
          rw [hdiff]
          exact hfgaps ⟨i.1 + r.1, by omega⟩
        let c₁ : Fin (2 * k₁ + 3) → V := fun r ↦ c (a₁ + ⟨f₁ r, hf₁bnd r⟩)
        have hc₁_eq : ∀ r : Fin (2 * k₁ + 3), c₁ r = c' ⟨i.1 + r.1, by have := r.2; omega⟩ := by
          intro r
          dsimp only [c₁, c', a₁]
          rw [add_assoc]
          congr 2
          ext
          rw [Fin.val_add]
          dsimp only [f₁]
          have h1 : f i ≤ f ⟨i.1 + r.1, by have := r.2; omega⟩ :=
            hfmono.monotone (Fin.mk_le_mk.mpr (by omega))
          have h2 := hfbnd ⟨i.1 + r.1, by have := r.2; omega⟩
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        have hc₁_cycle : IsOddCycle G k₁ c₁ := by
          refine ⟨fun r₁ r₂ hr ↦ ?_, fun r ↦ ?_⟩
          · have h1 := add_left_cancel (hc₀.injective hr)
            have hv := congrArg Fin.val h1
            dsimp only at hv
            exact hf₁mono.injective hv
          · have hr2 := r.2
            by_cases hrlast : r.1 = 2 * k₁ + 2
            · have hr0 : r + 1 = 0 := Fin.ext (fin_val_add_one_eq_zero r (by omega))
              rw [hc₁_eq r, hc₁_eq (r + 1), hr0]
              have h_end : (⟨i.1 + r.1, by omega⟩ : Fin (2 * k + 3)) = j :=
                Fin.ext (by dsimp only; omega)
              have h_beg : (⟨i.1 + (0 : Fin (2 * k₁ + 3)).1, by omega⟩ : Fin (2 * k + 3)) = i :=
                Fin.ext (by simp)
              rw [h_end, h_beg]
              exact hadj.symm
            · rw [hc₁_eq r, hc₁_eq (r + 1)]
              have hr1_val : (r + 1).1 = r.1 + 1 := fin_val_add_one r (by omega)
              have h_step : (⟨i.1 + (r + 1).1, by omega⟩ : Fin (2 * k + 3)) =
                  ⟨i.1 + r.1, by omega⟩ + 1 := Fin.ext (by
                dsimp only
                rw [hr1_val, fin_val_add_one ⟨i.1 + r.1, by omega⟩ (by dsimp; omega)]
                dsimp only; omega)
              rw [h_step]
              exact hc.adj_succ _
        exact ih k₁ (by omega) a₁ f₁ hf₁bnd hf₁0 hf₁mono hf₁even hf₁gaps hc₁_cycle
      · have hq_bounds : 1 ≤ q ∧ q ≤ k := by omega
        let k₁ : ℕ := k - q
        let skip := 2 * q
        let f₁ : Fin (2 * k₁ + 3) → ℕ := fun r ↦
          if hr : r.1 ≤ i.1 then f ⟨r.1, by omega⟩
          else f ⟨r.1 + skip, by have := r.2; dsimp [k₁, skip]; omega⟩
        have hf₁0 : f₁ 0 = 0 := by
          dsimp [f₁]; exact hf0
        have hf₁mono : StrictMono f₁ := by
          intro r₁ r₂ hr
          have hr1 := r₁.2; have hr2 := r₂.2
          dsimp [f₁]
          split_ifs with h1 h2 h2
          · exact hfmono (Fin.mk_lt_mk.mpr hr)
          · exact hfmono (Fin.mk_lt_mk.mpr (by dsimp [skip]; omega))
          · omega
          · exact hfmono (Fin.mk_lt_mk.mpr (by dsimp [skip]; omega))
        have hf₁bnd : ∀ r : Fin (2 * k₁ + 3), f₁ r < 2 * m + 3 := by
          intro r
          dsimp [f₁]
          split_ifs with hr
          · exact hfbnd _
          · exact hfbnd _
        have hf₁last_eq : f₁ (Fin.last (2 * k₁ + 2)) = f (Fin.last (2 * k + 2)) := by
          dsimp [f₁, Fin.last]
          split_ifs with hle_i
          · dsimp [k₁] at hle_i; omega
          · congr 1; ext; dsimp only [k₁, skip]; omega
        have hf₁even : Even (f₁ (Fin.last (2 * k₁ + 2))) := by
          rw [hf₁last_eq]; exact hfeven
        have hf₁gaps : ∀ r : Fin (2 * k₁ + 2), Odd (f₁ r.succ - f₁ r.castSucc) := by
          intro r
          have hr := r.2
          dsimp [f₁, Fin.succ, Fin.castSucc]
          split_ifs with h1 h2 h2
          · exact hfgaps ⟨r.1, by omega⟩
          · omega
          · have hreq : r.1 = i.1 := by omega
            have hjeq : (⟨r.1 + 1 + skip, by dsimp [k₁, skip] at hr ⊢; omega⟩ :
                Fin (2 * k + 3)) = j := Fin.ext (by dsimp only [skip]; omega)
            have hieq : (⟨r.1, by omega⟩ : Fin (2 * k + 3)) = i := Fin.ext hreq
            rw [hjeq, hieq]
            by_contra hev
            rw [Nat.not_odd_iff_even] at hev
            obtain ⟨u, hu⟩ := h_par_ij.mpr hev
            omega
          · have hsucc : (⟨r.1 + 1 + skip, by dsimp [k₁, skip] at hr ⊢; omega⟩ :
                Fin (2 * k + 3)) =
                (⟨r.1 + skip, by dsimp [k₁, skip] at hr ⊢; omega⟩ : Fin (2 * k + 2)).succ :=
              Fin.ext (by dsimp only [Fin.succ]; omega)
            rw [hsucc]
            exact hfgaps ⟨r.1 + skip, by dsimp [k₁, skip] at hr ⊢; omega⟩
        let c₁ : Fin (2 * k₁ + 3) → V := fun r ↦ c (a + ⟨f₁ r, hf₁bnd r⟩)
        have hc₁_eq : ∀ r : Fin (2 * k₁ + 3),
            c₁ r = c' (if hr : r.1 ≤ i.1 then ⟨r.1, by omega⟩
              else ⟨r.1 + skip, by have := r.2; dsimp [k₁, skip]; omega⟩) := by
          intro r
          dsimp only [c₁, c', f₁]
          split_ifs with hr <;> rfl
        have hc₁_cycle : IsOddCycle G k₁ c₁ := by
          refine ⟨fun r₁ r₂ hr ↦ ?_, fun r ↦ ?_⟩
          · have h1 := add_left_cancel (hc₀.injective hr)
            have hv := congrArg Fin.val h1
            dsimp only at hv
            exact hf₁mono.injective hv
          · have hr2 := r.2
            by_cases hrlast : r.1 = 2 * k₁ + 2
            · have hr0 : r + 1 = 0 := Fin.ext (fin_val_add_one_eq_zero r (by omega))
              rw [hc₁_eq r, hc₁_eq (r + 1), hr0]
              split_ifs with h1 h2 h2
              · dsimp [k₁] at h1; omega
              · dsimp [k₁] at h1; omega
              · have h_end : (⟨r.1 + skip, by dsimp [k₁, skip]; omega⟩ : Fin (2 * k + 3)) =
                    ⟨2 * k + 2, by omega⟩ := Fin.ext (by dsimp only [k₁, skip]; omega)
                have h_beg : (⟨(0 : Fin (2 * k₁ + 3)).1, by omega⟩ : Fin (2 * k + 3)) = 0 :=
                  Fin.ext rfl
                have h_wrap : (⟨2 * k + 2, by omega⟩ : Fin (2 * k + 3)) + 1 = 0 :=
                  Fin.ext (fin_val_add_one_eq_zero ⟨2 * k + 2, by omega⟩ rfl)
                rw [h_end, h_beg, ← h_wrap]
                exact hc.adj_succ _
              · exact (h2 (Nat.zero_le _)).elim
            · rw [hc₁_eq r, hc₁_eq (r + 1)]
              have hr1_val : (r + 1).1 = r.1 + 1 := fin_val_add_one r (by omega)
              split_ifs with h1 h2 h2
              · have h_step : (⟨(r + 1).1, by omega⟩ : Fin (2 * k + 3)) =
                    ⟨r.1, by omega⟩ + 1 := Fin.ext (by
                  dsimp only
                  rw [hr1_val, fin_val_add_one ⟨r.1, by omega⟩ (by dsimp; omega)])
                rw [h_step]
                exact hc.adj_succ _
              · have h_lhs : (⟨r.1, by omega⟩ : Fin (2 * k + 3)) = i :=
                  Fin.ext (by dsimp only; omega)
                have h_rhs : (⟨(r + 1).1 + skip,
                    by dsimp [k₁, skip]; rw [hr1_val]; omega⟩ : Fin (2 * k + 3)) = j :=
                  Fin.ext (by dsimp only [skip]; rw [hr1_val]; omega)
                rw [h_lhs, h_rhs]
                exact hadj
              · omega
              · have h_step : (⟨(r + 1).1 + skip,
                    by dsimp [k₁, skip]; rw [hr1_val]; omega⟩ : Fin (2 * k + 3)) =
                    ⟨r.1 + skip, by dsimp [k₁, skip]; omega⟩ + 1 := Fin.ext (by
                  dsimp only
                  rw [hr1_val,
                    fin_val_add_one ⟨r.1 + skip, by dsimp [k₁, skip]; omega⟩
                      (by dsimp [k₁, skip]; omega)]
                  dsimp only; omega)
                rw [h_step]
                exact hc.adj_succ _
        exact ih k₁ (by omega) a f₁ hf₁bnd hf₁0 hf₁mono hf₁even hf₁gaps hc₁_cycle

/-- **Lemma**: Every odd cycle `(m, c)` in `G` has an odd shortening
`(m', c')` (`m' ≤ m`) that is an induced odd cycle in `G`, with `Set.range c' ⊆ Set.range c` and
`Set.range c \ Set.range c'` admitting a perfect matching in `G`. -/
theorem IsOddCycle.exists_oddShortening {G : SimpleGraph V} {m : ℕ}
    {c : Fin (2 * m + 3) → V} (hc : IsOddCycle G m c) :
    ∃ (m' : ℕ) (c' : Fin (2 * m' + 3) → V), m' ≤ m ∧ IsInducedOddCycle G m' c' ∧
      Set.range c' ⊆ Set.range c ∧ IsOddShortening G c c' ∧
      ∃ M : (G.induce (Set.range c \ Set.range c')).Subgraph, M.IsPerfectMatching := by
  obtain ⟨m', c', hm', hshort, hc'⟩ := IsOddShortening.exists_induced_of_le le_rfl hc
  exact ⟨m', c', hm', hc', hshort.range_subset, hshort, hshort.exists_perfectMatching_sdiff hc⟩

/-- **Lemma** (strict form): If an odd cycle `(m, c)` in `G` is not induced,
then it has an odd shortening `(m', c')` of strictly smaller length (`m' < m`) that is an induced
odd cycle in `G`. -/
theorem IsOddCycle.exists_strict_induced_oddShortening {G : SimpleGraph V} {m : ℕ}
    {c : Fin (2 * m + 3) → V} (hc : IsOddCycle G m c) (hnot : ¬ IsInducedOddCycle G m c) :
    ∃ (m' : ℕ) (c' : Fin (2 * m' + 3) → V),
      m' < m ∧ IsOddShortening G c c' ∧ IsInducedOddCycle G m' c' := by
  obtain ⟨m', c', _, hshort, hc'⟩ := IsOddShortening.exists_induced_of_le le_rfl hc
  exact ⟨m', c', hshort.lt_length_of_not_isInduced hc hnot hc', hshort, hc'⟩

/-- Convenience wrapper for Lemma `\label{lem:Short}` returning an induced odd cycle inside the
vertex set of any given odd cycle. -/
theorem exists_isInducedOddCycle_subset {G : SimpleGraph V} {m : ℕ}
    {c : Fin (2 * m + 3) → V} (hc : IsOddCycle G m c) :
    ∃ (m' : ℕ) (c' : Fin (2 * m' + 3) → V),
      m' ≤ m ∧ IsInducedOddCycle G m' c' ∧ Set.range c' ⊆ Set.range c := by
  obtain ⟨m', c', hm', hc', hsub, _, _⟩ := hc.exists_oddShortening; exact ⟨m', c', hm', hc', hsub⟩

end OddShortening

end SimpleGraph

end Papers.arxiv_2606_16921
