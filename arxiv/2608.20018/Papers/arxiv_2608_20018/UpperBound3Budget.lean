module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Chukhin, Alexander S. Kulikov, Ivan
   Mihajlin, Alexander Smal, "The Greedy Superstring Algorithm Achieves Ratio 2 for Strings of
   Length 6 Already", arXiv:2608.20018, https://arxiv.org/abs/2608.20018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20018.UpperBound3Setup
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith

/-!
# Length-3 Upper Bound Budget, Trail Accounting, and Zero-Budget Bundles

This file formalizes the second half of Section 5.3 of Chukhin, Kulikov, Mihajlin, and Smal
(`arXiv:2608.20018`):
* Non-loop trails `C*`, loops, loop assignment to internal occurrences on trails of `C*`, free
  internal positions `free(P)`, trail budget `δ_P`, and total budget `σ`.
* **Lemma 5.6 (`lem:trail-accounting`)**: `2 κ₂ + σ ≤ n + τ(𝒢(S))`.
* **Lemma 5.7 (`lem:zero-delta-shape`)**: every closed `P ∈ C*` with `δ_P = 0` has exactly two
  transitions (one at the root), uses exactly two distinct letters, and receives an assigned loop
  at every constant position.
* Zero-budget bundles `Z_{a,b}`: size at most `2`, pairwise disjoint `𝒢`-vertex sets, and
  single-trail coverability of each bundle together with its assigned loops in `ℳ`.

## Main definitions

* `trailLetter`, `trailVertex`, `trailVertexSet`, `trailLetters`, `transitions`: letter, pair,
  and transition API for length-3 de Bruijn trails.
* `ThreeGreedyDecomp.cStar`, `loops`, `nonIsoLoops`, `isoLoops`, `assignTarget`,
  `assignedLoopsAt`, `freePos`, `budget`, `totalBudget`: loop assignment and budget accounting.
* `ThreeGreedyDecomp.bundle`, `isBundle`, `bundleVertices`, `bundleLoops`: zero-budget bundles.

## Main results

* `two_mul_kappa2_add_sigma_le`: Lemma 5.6 (`lem:trail-accounting`).
* `zero_delta_shape`: Lemma 5.7 (`lem:zero-delta-shape`).
* `bundle_card_le_two`, `bundle_vertexSet_disjoint`, `bundle_exists_single_M_trail`: structural
  properties of zero-budget bundles.

## References

* N. Chukhin, A. S. Kulikov, I. Mihajlin, A. Smal, *The Greedy Superstring Algorithm Achieves
  Ratio 2 for Strings of Length 6 Already*, arXiv:2608.20018, Section 5.3.
-/

namespace Papers.arxiv_2608_20018

public section

variable {α : Type*}

/-! ### Letter, vertex, and transition API for trails in `𝒢(S)` -/

/-- The `i`-th letter `a_i` of `spellDeBruijnTrail P` (with fallback `a₀` out of bounds). -/
def trailLetter (a₀ : α) (P : List (List α)) (i : ℕ) : α :=
  (spellDeBruijnTrail P).getD i a₀

/-- The `i`-th pair vertex `P_i = [a_i, a_{i+1}]` along `P`. -/
def trailVertex (a₀ : α) (P : List (List α)) (i : ℕ) : List α :=
  [trailLetter a₀ P i, trailLetter a₀ P (i + 1)]

theorem trailVertex_eq (a₀ : α) (P : List (List α)) (i : ℕ) :
    trailVertex a₀ P i = [trailLetter a₀ P i, trailLetter a₀ P (i + 1)] := by rfl

/-- The finset of pair vertices visited by `P`: `{P_0, …, P_{e(P)}}`. -/
def trailVertexSet [DecidableEq α] (a₀ : α) (P : List (List α)) : Finset (List α) :=
  (Finset.range (P.length + 1)).image (trailVertex a₀ P)

theorem mem_trailVertexSet_iff [DecidableEq α] {a₀ : α} {P : List (List α)} {v : List α} :
    v ∈ trailVertexSet a₀ P ↔ ∃ i ≤ P.length, trailVertex a₀ P i = v := by
  simp only [trailVertexSet, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

/-- The finset of letters `{a_0, …, a_{e(P)-1}}` occurring on `P`. -/
def trailLetters [DecidableEq α] (a₀ : α) (P : List (List α)) : Finset α :=
  (Finset.range P.length).image (trailLetter a₀ P)

/-- The finset of transition positions `{i < e(P) : a_i ≠ a_{i+1}}`. -/
def transitions [DecidableEq α] (a₀ : α) (P : List (List α)) : Finset ℕ :=
  (Finset.range P.length).filter fun i ↦ trailLetter a₀ P i ≠ trailLetter a₀ P (i + 1)

theorem mem_transitions_iff [DecidableEq α] {a₀ : α} {P : List (List α)} {i : ℕ} :
    i ∈ transitions a₀ P ↔ i < P.length ∧ trailLetter a₀ P i ≠ trailLetter a₀ P (i + 1) := by
  simp only [transitions, Finset.mem_filter, Finset.mem_range]

theorem trail_spell_length {S : Finset (List α)} (hS : IsKInstance 3 S)
    {P : List (List α)} (hP : (deBruijnSubgraph 3 S).IsTrail P) :
    (spellDeBruijnTrail P).length = P.length + 2 := by
  have htr := (deBruijnSubgraph 3 S).isTrail_iff.mp hP
  simp only [deBruijnSubgraph_edges] at htr
  have := spellDeBruijnTrail_length (k := 3) (by omega) htr.1
    (fun s hs ↦ hS.length_eq (htr.2.2.1 s hs))
  omega

theorem trailLetter_eq_getElem {a₀ : α} {S : Finset (List α)} (hS : IsKInstance 3 S)
    {P : List (List α)} (hP : (deBruijnSubgraph 3 S).IsTrail P)
    {i : ℕ} (hi : i < P.length + 2) :
    trailLetter a₀ P i =
      (spellDeBruijnTrail P)[i]'(by rw [trail_spell_length hS hP]; exact hi) := by
  have hlt : i < (spellDeBruijnTrail P).length := by rw [trail_spell_length hS hP]; exact hi
  simp [trailLetter, List.getD_eq_getElem?_getD, hlt]

theorem trail_getElem_eq_letters {a₀ : α} {S : Finset (List α)} (hS : IsKInstance 3 S)
    {P : List (List α)} (hP : (deBruijnSubgraph 3 S).IsTrail P)
    {i : ℕ} (hi : i < P.length) :
    P[i] = [trailLetter a₀ P i, trailLetter a₀ P (i + 1), trailLetter a₀ P (i + 2)] := by
  have htr := (deBruijnSubgraph 3 S).isTrail_iff.mp hP
  simp only [deBruijnSubgraph_edges, deBruijnSubgraph_src, deBruijnSubgraph_tgt] at htr
  rw [trail_getElem_eq_triple (fun s hs ↦ hS.length_eq (htr.2.2.1 s hs)) htr.2.2.2 i hi]
  simp only [trailLetter_eq_getElem hS hP (by omega : i < P.length + 2),
    trailLetter_eq_getElem hS hP (by omega : i + 1 < P.length + 2),
    trailLetter_eq_getElem hS hP (by omega : i + 2 < P.length + 2)]

theorem trail_src_getElem {a₀ : α} {S : Finset (List α)} (hS : IsKInstance 3 S)
    {P : List (List α)} (hP : (deBruijnSubgraph 3 S).IsTrail P)
    {i : ℕ} (hi : i < P.length) :
    (deBruijnSubgraph 3 S).src (P[i]) = trailVertex a₀ P i := by
  rw [deBruijnSubgraph_src, trail_getElem_eq_letters (a₀ := a₀) hS hP hi]
  rfl

theorem trail_tgt_getElem {a₀ : α} {S : Finset (List α)} (hS : IsKInstance 3 S)
    {P : List (List α)} (hP : (deBruijnSubgraph 3 S).IsTrail P)
    {i : ℕ} (hi : i < P.length) :
    (deBruijnSubgraph 3 S).tgt (P[i]) = trailVertex a₀ P (i + 1) := by
  rw [deBruijnSubgraph_tgt, trail_getElem_eq_letters (a₀ := a₀) hS hP hi]
  rfl

theorem isTrailStart_iff_trailVertex {a₀ : α} {S : Finset (List α)} (hS : IsKInstance 3 S)
    {P : List (List α)} (hP : (deBruijnSubgraph 3 S).IsTrail P) {v : List α} :
    (deBruijnSubgraph 3 S).IsTrailStart P v ↔ trailVertex a₀ P 0 = v := by
  have hne : P ≠ [] := ((deBruijnSubgraph 3 S).isTrail_iff.mp hP).1
  have hpos : 0 < P.length := List.length_pos_of_ne_nil hne
  rw [(deBruijnSubgraph 3 S).isTrailStart_iff]
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [List.head?_eq_some_head hne, Option.some.injEq] at he
    rw [← he, ← List.getElem_zero hpos]
    exact (trail_src_getElem hS hP hpos).symm
  · rintro rfl
    refine ⟨P[0]'hpos, ?_, trail_src_getElem hS hP hpos⟩
    rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero]

theorem isTrailEnd_iff_trailVertex {a₀ : α} {S : Finset (List α)} (hS : IsKInstance 3 S)
    {P : List (List α)} (hP : (deBruijnSubgraph 3 S).IsTrail P) {v : List α} :
    (deBruijnSubgraph 3 S).IsTrailEnd P v ↔ trailVertex a₀ P P.length = v := by
  have hne : P ≠ [] := ((deBruijnSubgraph 3 S).isTrail_iff.mp hP).1
  have hpos : 0 < P.length := List.length_pos_of_ne_nil hne
  rw [(deBruijnSubgraph 3 S).isTrailEnd_iff]
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at he
    rw [← he, List.getLast_eq_getElem]
    have h := trail_tgt_getElem (a₀ := a₀) hS hP (by omega : P.length - 1 < P.length)
    have hsub : P.length - 1 + 1 = P.length := by omega
    rw [hsub] at h
    exact h.symm
  · rintro rfl
    refine ⟨P[P.length - 1]'(by omega), ?_, ?_⟩
    · rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    · have h := trail_tgt_getElem (a₀ := a₀) hS hP (by omega : P.length - 1 < P.length)
      have hsub : P.length - 1 + 1 = P.length := by omega
      rwa [hsub] at h

theorem isClosedTrail_iff_trailVertex {a₀ : α} {S : Finset (List α)} (hS : IsKInstance 3 S)
    {P : List (List α)} (hP : (deBruijnSubgraph 3 S).IsTrail P) :
    (deBruijnSubgraph 3 S).IsClosedTrail P ↔
      trailVertex a₀ P 0 = trailVertex a₀ P P.length := by
  rw [(deBruijnSubgraph 3 S).isClosedTrail_iff]
  constructor
  · rintro ⟨v, hs, he⟩
    rw [(isTrailStart_iff_trailVertex hS hP).mp hs, (isTrailEnd_iff_trailVertex hS hP).mp he]
  · intro heq
    exact ⟨trailVertex a₀ P 0, (isTrailStart_iff_trailVertex hS hP).mpr rfl,
      (isTrailEnd_iff_trailVertex hS hP).mpr heq.symm⟩

theorem isClosedTrail_letters {a₀ : α} {S : Finset (List α)} (hS : IsKInstance 3 S)
    {P : List (List α)} (hP : (deBruijnSubgraph 3 S).IsTrail P)
    (hcl : (deBruijnSubgraph 3 S).IsClosedTrail P) :
    trailLetter a₀ P 0 = trailLetter a₀ P P.length ∧
      trailLetter a₀ P 1 = trailLetter a₀ P (P.length + 1) := by
  have hv := (isClosedTrail_iff_trailVertex (a₀ := a₀) hS hP).mp hcl
  unfold trailVertex at hv
  simp only [List.cons.injEq, and_true] at hv
  exact hv

theorem trailGraphM_src_eq_letter {a₀ : α} {S : Finset (List α)} (hS : IsKInstance 3 S)
    {C : Finset (List (List α))} {P : List (List α)}
    (hP : (deBruijnSubgraph 3 S).IsTrail P) :
    (trailGraphM a₀ C).src P = trailLetter a₀ P 0 := by
  rw [trailGraphM_src, trailLetter_eq_getElem hS hP (by omega : 0 < P.length + 2)]
  have hpos : 0 < (spellDeBruijnTrail P).length := by rw [trail_spell_length hS hP]; omega
  have hne : spellDeBruijnTrail P ≠ [] := List.ne_nil_of_length_pos hpos
  rw [List.headD_eq_head?, List.head?_eq_some_head hne, Option.getD_some,
    List.head_eq_getElem_zero]

theorem trailGraphM_tgt_eq_letter {a₀ : α} {S : Finset (List α)} (hS : IsKInstance 3 S)
    {C : Finset (List (List α))} {P : List (List α)}
    (hP : (deBruijnSubgraph 3 S).IsTrail P) :
    (trailGraphM a₀ C).tgt P = trailLetter a₀ P (P.length + 1) := by
  rw [trailGraphM_tgt, trailLetter_eq_getElem hS hP (by omega : P.length + 1 < P.length + 2)]
  have hlen : (spellDeBruijnTrail P).length = P.length + 2 := trail_spell_length hS hP
  have hne : spellDeBruijnTrail P ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  simp only [Option.getD_some, List.getLast_eq_getElem]
  congr 1; omega

theorem trailGraphM_tgt_of_closed {a₀ : α} {S : Finset (List α)} (hS : IsKInstance 3 S)
    {C : Finset (List (List α))} {P : List (List α)}
    (hP : (deBruijnSubgraph 3 S).IsTrail P) (hcl : (deBruijnSubgraph 3 S).IsClosedTrail P) :
    (trailGraphM a₀ C).tgt P = trailLetter a₀ P 1 := by
  rw [trailGraphM_tgt_eq_letter hS hP, (isClosedTrail_letters hS hP hcl).2]

theorem mem_trailVertexSet_iff_exists_edge [DecidableEq α] {a₀ : α} {S : Finset (List α)}
    (hS : IsKInstance 3 S) {P : List (List α)} (hP : (deBruijnSubgraph 3 S).IsTrail P)
    {v : List α} :
    v ∈ trailVertexSet a₀ P ↔
      ∃ e ∈ P, (deBruijnSubgraph 3 S).src e = v ∨ (deBruijnSubgraph 3 S).tgt e = v := by
  simp only [trailVertexSet, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hlt : i < P.length
    · exact ⟨P[i]'hlt, List.getElem_mem hlt, Or.inl (trail_src_getElem hS hP hlt)⟩
    · have hne : P ≠ [] := ((deBruijnSubgraph 3 S).isTrail_iff.mp hP).1
      have hpos : 0 < P.length := List.length_pos_of_ne_nil hne
      have hi_eq : i = P.length := by omega
      subst hi_eq
      refine ⟨P[P.length - 1]'(by omega), List.getElem_mem _, Or.inr ?_⟩
      have h := trail_tgt_getElem (a₀ := a₀) hS hP (by omega : P.length - 1 < P.length)
      have hsub : P.length - 1 + 1 = P.length := by omega
      rwa [hsub] at h
  · rintro ⟨e, heP, hst⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heP
    rcases hst with hsrc | htgt
    · exact ⟨i, by omega, (trail_src_getElem hS hP hi).symm.trans hsrc⟩
    · exact ⟨i + 1, by omega, (trail_tgt_getElem hS hP hi).symm.trans htgt⟩

theorem isLoop_iff_exists_triple {S : Finset (List α)} (hS : IsKInstance 3 S)
    {P : List (List α)} (hP : (deBruijnSubgraph 3 S).IsTrail P) :
    ((deBruijnSubgraph 3 S).IsClosedTrail P ∧ P.length = 1) ↔ ∃ a : α, P = [[a, a, a]] := by
  constructor
  · rintro ⟨hcl, hlen⟩
    have htr := (deBruijnSubgraph 3 S).isTrail_iff.mp hP
    simp only [deBruijnSubgraph_edges] at htr
    obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp hlen
    have hs3 : s.length = 3 := hS.length_eq (htr.2.2.1 s List.mem_cons_self)
    match s, hs3 with
    | [a, b, c], _ =>
      obtain ⟨v, hst, hen⟩ := (deBruijnSubgraph 3 S).isClosedTrail_iff.mp hcl
      obtain ⟨e₁, he₁, hv₁⟩ := (deBruijnSubgraph 3 S).isTrailStart_iff.mp hst
      obtain ⟨e₂, he₂, hv₂⟩ := (deBruijnSubgraph 3 S).isTrailEnd_iff.mp hen
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at he₁ he₂
      subst he₁; subst he₂
      simp only [deBruijnSubgraph_src, deBruijnSubgraph_tgt] at hv₁ hv₂
      have heq : [a, b] = [b, c] := hv₁.trans hv₂.symm
      simp only [List.cons.injEq, and_true] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    refine ⟨?_, rfl⟩
    rw [(deBruijnSubgraph 3 S).isClosedTrail_iff]
    refine ⟨[a, a], ?_, ?_⟩
    · exact (deBruijnSubgraph 3 S).isTrailStart_iff.mpr
        ⟨[a, a, a], rfl, by simp [deBruijnSubgraph_src]⟩
    · exact (deBruijnSubgraph 3 S).isTrailEnd_iff.mpr
        ⟨[a, a, a], rfl, by simp [deBruijnSubgraph_tgt]⟩

/-- The root pair vertex of a loop `[[a, a, a]]` is `[a, a]`. -/
theorem trailVertex_singleton_triple {a₀ a : α} {S : Finset (List α)} (hS : IsKInstance 3 S)
    (hL : (deBruijnSubgraph 3 S).IsTrail [[a, a, a]]) :
    trailVertex a₀ [[a, a, a]] 0 = [a, a] := by
  have h := trail_src_getElem (a₀ := a₀) hS hL (i := 0) (by simp)
  simpa [deBruijnSubgraph_src] using h.symm

/-! ### `C*`, loops, loop assignment, free positions, and budgets -/

section Budget

variable [DecidableEq α] {S : Finset (List α)} {g : List α}

/-- `C* = {P ∈ C : P is open or e(P) > 1}` (all non-loop trails in `D.C`). -/
noncomputable def ThreeGreedyDecomp.cStar (D : ThreeGreedyDecomp S g) : Finset (List (List α)) := by
  classical
  exact D.C.filter fun P ↦ (deBruijnSubgraph 3 S).IsOpenTrail P ∨ 1 < P.length

/-- The loops in `D.C`: closed length-1 trails `[[a, a, a]]`. -/
noncomputable def ThreeGreedyDecomp.loops (D : ThreeGreedyDecomp S g) : Finset (List (List α)) := by
  classical
  exact D.C.filter fun P ↦ (deBruijnSubgraph 3 S).IsClosedTrail P ∧ P.length = 1

theorem ThreeGreedyDecomp.mem_cStar_iff (D : ThreeGreedyDecomp S g) {P : List (List α)} :
    P ∈ D.cStar ↔ P ∈ D.C ∧ ((deBruijnSubgraph 3 S).IsOpenTrail P ∨ 1 < P.length) := by
  classical simp [ThreeGreedyDecomp.cStar]

theorem ThreeGreedyDecomp.mem_loops_iff (D : ThreeGreedyDecomp S g) {P : List (List α)} :
    P ∈ D.loops ↔ P ∈ D.C ∧ (deBruijnSubgraph 3 S).IsClosedTrail P ∧ P.length = 1 := by
  classical simp [ThreeGreedyDecomp.loops]

theorem ThreeGreedyDecomp.disjoint_cStar_loops (D : ThreeGreedyDecomp S g) :
    Disjoint D.cStar D.loops := by
  rw [Finset.disjoint_left]
  intro P hP1 hP2
  have h1 := (D.mem_cStar_iff.mp hP1).2
  have h2 := (D.mem_loops_iff.mp hP2).2
  rcases h1 with hopen | hgt
  · have hne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    exact ((deBruijnSubgraph 3 S).isOpenTrail_iff_not_isClosedTrail hne).mp hopen h2.1
  · omega

theorem ThreeGreedyDecomp.cStar_union_loops (D : ThreeGreedyDecomp S g) :
    D.cStar ∪ D.loops = D.C := by
  have hcov := ((deBruijnSubgraph 3 S).isMaximalTrailCover_iff.mp D.maxTrailCover).1
  have hcov' := (deBruijnSubgraph 3 S).isTrailCover_iff.mp hcov
  ext P
  simp only [Finset.mem_union, D.mem_cStar_iff, D.mem_loops_iff]
  constructor
  · rintro (⟨hPC, _⟩ | ⟨hPC, _⟩) <;> exact hPC
  · intro hPC
    have htr := (deBruijnSubgraph 3 S).isTrail_iff.mp (hcov'.1 P hPC)
    have hpos : 0 < P.length := List.length_pos_of_ne_nil htr.1
    by_cases hcl : (deBruijnSubgraph 3 S).IsClosedTrail P
    · by_cases hlen : P.length = 1
      · exact Or.inr ⟨hPC, hcl, hlen⟩
      · exact Or.inl ⟨hPC, Or.inr (by omega)⟩
    · exact Or.inl ⟨hPC, Or.inl (((deBruijnSubgraph 3 S).isOpenTrail_iff_not_isClosedTrail
        htr.1).mpr hcl)⟩

/-- A loop `L ∈ D.loops` is non-isolated if some `P ∈ D.cStar` visits its vertex internally. -/
def ThreeGreedyDecomp.IsNonIsoLoop (D : ThreeGreedyDecomp S g) (L : List (List α)) : Prop :=
  L ∈ D.loops ∧
    ∃ P ∈ D.cStar, ∃ i, 0 < i ∧ i < P.length ∧ trailVertex D.a₀ P i = trailVertex D.a₀ L 0

/-- The finset of non-isolated loops in `D.loops`. -/
noncomputable def ThreeGreedyDecomp.nonIsoLoops (D : ThreeGreedyDecomp S g) :
    Finset (List (List α)) := by
  classical
  exact D.loops.filter D.IsNonIsoLoop

/-- The finset of isolated loops in `D.loops`. -/
noncomputable def ThreeGreedyDecomp.isoLoops (D : ThreeGreedyDecomp S g) :
    Finset (List (List α)) := by
  classical
  exact D.loops.filter fun L ↦ ¬ D.IsNonIsoLoop L

theorem ThreeGreedyDecomp.mem_nonIsoLoops_iff (D : ThreeGreedyDecomp S g) {L : List (List α)} :
    L ∈ D.nonIsoLoops ↔ D.IsNonIsoLoop L := by
  classical
  simp only [ThreeGreedyDecomp.nonIsoLoops, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

theorem ThreeGreedyDecomp.nonIsoLoops_subset_loops (D : ThreeGreedyDecomp S g) :
    D.nonIsoLoops ⊆ D.loops := fun _ h ↦ (D.mem_nonIsoLoops_iff.mp h).1

theorem ThreeGreedyDecomp.mem_isoLoops_iff (D : ThreeGreedyDecomp S g) {L : List (List α)} :
    L ∈ D.isoLoops ↔ L ∈ D.loops ∧ ¬ D.IsNonIsoLoop L := by
  classical simp [ThreeGreedyDecomp.isoLoops]

/-- Every trail `P ∈ D.C` is a valid trail in `deBruijnSubgraph 3 S`. -/
theorem ThreeGreedyDecomp.isTrail_of_mem_C (D : ThreeGreedyDecomp S g)
    {P : List (List α)} (hP : P ∈ D.C) : (deBruijnSubgraph 3 S).IsTrail P :=
  ((deBruijnSubgraph 3 S).isTrailCover_iff.mp
    ((deBruijnSubgraph 3 S).isMaximalTrailCover_iff.mp D.maxTrailCover).1).1 P hP

/-- An isolated loop `L = [[a, a, a]] ∈ D.isoLoops` forms a singleton weak component of `𝒢(S)`. -/
theorem ThreeGreedyDecomp.isoLoop_componentEdges (hS : IsKInstance 3 S)
    (D : ThreeGreedyDecomp S g) {L : List (List α)} (hL : L ∈ D.isoLoops) {a : α}
    (hLa : L = [[a, a, a]]) :
    (deBruijnSubgraph 3 S).componentEdges [a, a] = {[a, a, a]} := by
  set G := deBruijnSubgraph 3 S
  have hcov := (G.isMaximalTrailCover_iff.mp D.maxTrailCover).1
  have hcov' := G.isTrailCover_iff.mp hcov
  have hmax := (G.isMaximalTrailCover_iff.mp D.maxTrailCover).2
  have hLloops : L ∈ D.loops := (D.mem_isoLoops_iff.mp hL).1
  have hLnot : ¬ D.IsNonIsoLoop L := (D.mem_isoLoops_iff.mp hL).2
  have hLC : L ∈ D.C := (D.mem_loops_iff.mp hLloops).1
  have ha_mem : [a, a, a] ∈ G.edges := by
    have htr := G.isTrail_iff.mp (D.isTrail_of_mem_C hLC)
    exact htr.2.2.1 [a, a, a] (by simp [hLa])
  -- First show no other edge `e ≠ [a, a, a]` in `G` is incident to `[a, a]`.
  have hno_inc : ∀ e ∈ G.edges, e ≠ [a, a, a] → G.src e ≠ [a, a] ∧ G.tgt e ≠ [a, a] := by
    intro e he hne
    obtain ⟨P, hPC, heP⟩ := hcov'.2.2 e he
    have hPL : P ≠ L := by intro h; subst h; rw [hLa, List.mem_singleton] at heP; exact hne heP
    have hPtr := D.isTrail_of_mem_C hPC
    have hLv : trailVertex D.a₀ L 0 = [a, a] := by
      rw [hLa]; exact trailVertex_singleton_triple hS (hLa ▸ D.isTrail_of_mem_C hLC)
    have hno_visit : ∀ i, i ≤ P.length → trailVertex D.a₀ P i ≠ [a, a] := by
      intro i hi hvi
      by_cases hi0 : i = 0
      · subst hi0
        exact hmax L hLC P hPC hPL.symm [a, a]
          ((isTrailEnd_iff_trailVertex (a₀ := D.a₀) hS (D.isTrail_of_mem_C hLC)).mpr
            (by rw [(isClosedTrail_iff_trailVertex hS (D.isTrail_of_mem_C hLC)).mp
              (D.mem_loops_iff.mp hLloops).2.1 |>.symm]; exact hLv))
          ((isTrailStart_iff_trailVertex (a₀ := D.a₀) hS hPtr).mpr hvi)
      · by_cases hiL : i = P.length
        · subst hiL
          exact hmax P hPC L hLC hPL [a, a]
            ((isTrailEnd_iff_trailVertex (a₀ := D.a₀) hS hPtr).mpr hvi)
            ((isTrailStart_iff_trailVertex (a₀ := D.a₀) hS (D.isTrail_of_mem_C hLC)).mpr hLv)
        · have hPcstar : P ∈ D.cStar := D.mem_cStar_iff.mpr ⟨hPC, Or.inr (by omega)⟩
          exact hLnot ⟨hLloops, P, hPcstar, i, by omega, by omega, hvi.trans hLv.symm⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem heP
    exact ⟨by rw [trail_src_getElem (a₀ := D.a₀) hS hPtr hj]; exact hno_visit j (by omega),
      by rw [trail_tgt_getElem (a₀ := D.a₀) hS hPtr hj]; exact hno_visit (j + 1) (by omega)⟩
  -- Hence no vertex ≠ `[a, a]` is weakly reachable from `[a, a]`.
  have hreach_eq : ∀ v, G.WeakReach [a, a] v → v = [a, a] := by
    intro v hr
    by_contra hne
    obtain ⟨e, heG, hcross⟩ := G.exists_edge_crossing_of_weakReach (S := {[a, a]}) hr
      (Finset.mem_singleton_self _) (by simp [hne])
    have hea : e ≠ [a, a, a] := by
      rintro rfl
      simp [G, deBruijnSubgraph_src, deBruijnSubgraph_tgt] at hcross
    simp only [Finset.mem_singleton] at hcross
    rcases hcross with ⟨hs, _⟩ | ⟨_, ht⟩
    · exact (hno_inc e heG hea).1 hs
    · exact (hno_inc e heG hea).2 ht
  ext e
  rw [G.mem_componentEdges_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨heG, hreach⟩
    have hsrc_aa : G.src e = [a, a] := hreach_eq (G.src e) hreach
    by_contra hne
    exact (hno_inc e heG hne).1 hsrc_aa
  · rintro rfl
    refine ⟨ha_mem, ?_⟩
    have hsrc : G.src [a, a, a] = [a, a] := by simp [G, deBruijnSubgraph_src]
    rw [hsrc]
    exact G.weakReach_refl _

/-- Chosen assignment `(P, i)` of a non-isolated loop `L ∈ D.nonIsoLoops`. -/
noncomputable def ThreeGreedyDecomp.assignTarget (D : ThreeGreedyDecomp S g)
    (L : List (List α)) : List (List α) × ℕ := by
  classical
  exact if h : D.IsNonIsoLoop L then
    let P := Classical.choose h.2
    let hP := Classical.choose_spec h.2
    let i := Classical.choose hP.2
    (P, i)
  else ([], 0)

theorem ThreeGreedyDecomp.assignTarget_spec (D : ThreeGreedyDecomp S g)
    {L : List (List α)} (hL : L ∈ D.nonIsoLoops) :
    (D.assignTarget L).1 ∈ D.cStar ∧
      0 < (D.assignTarget L).2 ∧
      (D.assignTarget L).2 < (D.assignTarget L).1.length ∧
      trailVertex D.a₀ (D.assignTarget L).1 (D.assignTarget L).2 = trailVertex D.a₀ L 0 := by
  classical
  have h := D.mem_nonIsoLoops_iff.mp hL
  simp only [ThreeGreedyDecomp.assignTarget, h, ↓reduceDIte]
  exact ⟨(Classical.choose_spec h.2).1, Classical.choose_spec (Classical.choose_spec h.2).2⟩

theorem ThreeGreedyDecomp.assignTarget_injOn (hS : IsKInstance 3 S)
    (D : ThreeGreedyDecomp S g) :
    Set.InjOn D.assignTarget (D.nonIsoLoops : Set (List (List α))) := by
  intro L₁ hL₁ L₂ hL₂ heq
  have h1 := D.assignTarget_spec hL₁
  have h2 := D.assignTarget_spec hL₂
  have hL₁_loops : L₁ ∈ D.loops := (D.mem_nonIsoLoops_iff.mp hL₁).1
  have hL₂_loops : L₂ ∈ D.loops := (D.mem_nonIsoLoops_iff.mp hL₂).1
  obtain ⟨a₁, ha₁⟩ := (isLoop_iff_exists_triple hS (D.isTrail_of_mem_C
    (D.mem_loops_iff.mp hL₁_loops).1)).mp (D.mem_loops_iff.mp hL₁_loops).2
  obtain ⟨a₂, ha₂⟩ := (isLoop_iff_exists_triple hS (D.isTrail_of_mem_C
    (D.mem_loops_iff.mp hL₂_loops).1)).mp (D.mem_loops_iff.mp hL₂_loops).2
  have hv_eq : trailVertex D.a₀ L₁ 0 = trailVertex D.a₀ L₂ 0 := by
    rw [← h1.2.2.2, heq, h2.2.2.2]
  have hv1 : trailVertex D.a₀ L₁ 0 = [a₁, a₁] := by
    rw [ha₁]
    exact trailVertex_singleton_triple hS
      (ha₁ ▸ D.isTrail_of_mem_C (D.mem_loops_iff.mp hL₁_loops).1)
  have hv2 : trailVertex D.a₀ L₂ 0 = [a₂, a₂] := by
    rw [ha₂]
    exact trailVertex_singleton_triple hS
      (ha₂ ▸ D.isTrail_of_mem_C (D.mem_loops_iff.mp hL₂_loops).1)
  rw [hv1, hv2] at hv_eq
  simp only [List.cons.injEq, and_true] at hv_eq
  rw [ha₁, ha₂, hv_eq.1]

/-- The finset of non-isolated loops assigned to a trail `P ∈ D.cStar`. -/
noncomputable def ThreeGreedyDecomp.assignedLoopsAt (D : ThreeGreedyDecomp S g)
    (P : List (List α)) : Finset (List (List α)) := by
  classical
  exact D.nonIsoLoops.filter fun L ↦ (D.assignTarget L).1 = P

theorem ThreeGreedyDecomp.mem_assignedLoopsAt_iff (D : ThreeGreedyDecomp S g)
    {P L : List (List α)} :
    L ∈ D.assignedLoopsAt P ↔ L ∈ D.nonIsoLoops ∧ (D.assignTarget L).1 = P := by
  classical simp [ThreeGreedyDecomp.assignedLoopsAt]

/-- The internal positions of `P` occupied by assigned loops. -/
noncomputable def ThreeGreedyDecomp.usedPos (D : ThreeGreedyDecomp S g)
    (P : List (List α)) : Finset ℕ :=
  (D.assignedLoopsAt P).image fun L ↦ (D.assignTarget L).2

theorem ThreeGreedyDecomp.mem_usedPos_iff (D : ThreeGreedyDecomp S g) {P : List (List α)} {i : ℕ} :
    i ∈ D.usedPos P ↔ ∃ L ∈ D.assignedLoopsAt P, (D.assignTarget L).2 = i := by
  simp [ThreeGreedyDecomp.usedPos]

/-- The free internal positions `free(P) = {0 < i < e(P) : no loop is assigned to P_i}`. -/
noncomputable def ThreeGreedyDecomp.freePos (D : ThreeGreedyDecomp S g)
    (P : List (List α)) : Finset ℕ :=
  Finset.Ioo 0 P.length \ D.usedPos P

theorem ThreeGreedyDecomp.mem_freePos_iff (D : ThreeGreedyDecomp S g) {P : List (List α)} {i : ℕ} :
    i ∈ D.freePos P ↔ 0 < i ∧ i < P.length ∧ i ∉ D.usedPos P := by
  simp only [ThreeGreedyDecomp.freePos, Finset.mem_sdiff, Finset.mem_Ioo, and_assoc]

/-- The budget `δ_P` of a trail `P ∈ D.cStar`: `|free(P)|` if open, `|free(P)| - 1` if closed. -/
noncomputable def ThreeGreedyDecomp.budget (D : ThreeGreedyDecomp S g)
    (P : List (List α)) : ℕ := by
  classical
  exact if (deBruijnSubgraph 3 S).IsOpenTrail P then (D.freePos P).card else (D.freePos P).card - 1

theorem ThreeGreedyDecomp.budget_of_isOpenTrail (D : ThreeGreedyDecomp S g) {P : List (List α)}
    (ho : (deBruijnSubgraph 3 S).IsOpenTrail P) : D.budget P = (D.freePos P).card := by
  classical simp [ThreeGreedyDecomp.budget, ho]

theorem ThreeGreedyDecomp.budget_of_not_isOpenTrail (D : ThreeGreedyDecomp S g) {P : List (List α)}
    (hno : ¬ (deBruijnSubgraph 3 S).IsOpenTrail P) : D.budget P = (D.freePos P).card - 1 := by
  classical simp [ThreeGreedyDecomp.budget, hno]

/-- Total budget `σ = ∑_{P ∈ C*} δ_P`. -/
noncomputable def ThreeGreedyDecomp.totalBudget (D : ThreeGreedyDecomp S g) : ℕ :=
  ∑ P ∈ D.cStar, D.budget P

theorem ThreeGreedyDecomp.totalBudget_eq_sum (D : ThreeGreedyDecomp S g) :
    D.totalBudget = ∑ P ∈ D.cStar, D.budget P := by rfl

theorem ThreeGreedyDecomp.usedPos_subset_Ioo (D : ThreeGreedyDecomp S g)
    (P : List (List α)) : D.usedPos P ⊆ Finset.Ioo 0 P.length := by
  classical
  intro i hi
  obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hLni, hLP⟩ := Finset.mem_filter.mp hL
  have hspec := D.assignTarget_spec hLni
  rw [Finset.mem_Ioo, ← hLP]
  exact ⟨hspec.2.1, hspec.2.2.1⟩

theorem ThreeGreedyDecomp.card_usedPos (hS : IsKInstance 3 S) (D : ThreeGreedyDecomp S g)
    (P : List (List α)) : (D.usedPos P).card = (D.assignedLoopsAt P).card := by
  classical
  unfold ThreeGreedyDecomp.usedPos
  rw [Finset.card_image_of_injOn]
  intro L₁ hL₁ L₂ hL₂ heq
  obtain ⟨h1ni, h1P⟩ := Finset.mem_filter.mp hL₁
  obtain ⟨h2ni, h2P⟩ := Finset.mem_filter.mp hL₂
  exact D.assignTarget_injOn hS h1ni h2ni (Prod.ext (h1P.trans h2P.symm) heq)

theorem ThreeGreedyDecomp.card_freePos_add_assigned (hS : IsKInstance 3 S)
    (D : ThreeGreedyDecomp S g) (P : List (List α)) :
    (D.freePos P).card + (D.assignedLoopsAt P).card = P.length - 1 := by
  have hsub := D.usedPos_subset_Ioo P
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [← D.card_usedPos hS P]
  have hIoo : (Finset.Ioo 0 P.length).card = P.length - 1 := by simp
  rwa [hIoo] at hcard

/-- Every position in `usedPos P` is a constant position (`a_i = a_{i+1}`). -/
theorem ThreeGreedyDecomp.usedPos_constant (hS : IsKInstance 3 S) (D : ThreeGreedyDecomp S g)
    {P : List (List α)} {i : ℕ} (hi : i ∈ D.usedPos P) :
    trailLetter D.a₀ P i = trailLetter D.a₀ P (i + 1) := by
  classical
  obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hLni, hLP⟩ := Finset.mem_filter.mp hL
  have hspec := D.assignTarget_spec hLni
  have hLloops : L ∈ D.loops := (D.mem_nonIsoLoops_iff.mp hLni).1
  obtain ⟨a, ha⟩ := (isLoop_iff_exists_triple hS (D.isTrail_of_mem_C
    (D.mem_loops_iff.mp hLloops).1)).mp (D.mem_loops_iff.mp hLloops).2
  have hvL : trailVertex D.a₀ L 0 = [a, a] := by
    rw [ha]
    exact trailVertex_singleton_triple hS (ha ▸ D.isTrail_of_mem_C (D.mem_loops_iff.mp hLloops).1)
  have hvP : trailVertex D.a₀ P (D.assignTarget L).2 = [a, a] := by
    rw [← hLP, hspec.2.2.2, hvL]
  unfold trailVertex at hvP
  simp only [List.cons.injEq, and_true] at hvP
  exact hvP.1.trans hvP.2.symm

/-- Every non-root transition of `P` belongs to `freePos P`. -/
theorem ThreeGreedyDecomp.transitions_erase_zero_subset_freePos (hS : IsKInstance 3 S)
    (D : ThreeGreedyDecomp S g) (P : List (List α)) :
    (transitions D.a₀ P).erase 0 ⊆ D.freePos P := by
  intro i hi
  rw [Finset.mem_erase, transitions, Finset.mem_filter, Finset.mem_range] at hi
  rw [ThreeGreedyDecomp.freePos, Finset.mem_sdiff, Finset.mem_Ioo]
  refine ⟨⟨by omega, hi.2.1⟩, fun hused ↦ hi.2.2 (D.usedPos_constant hS hused)⟩

/-- Every closed trail `P ∈ D.cStar` has at least two transitions. -/
theorem two_le_card_transitions_of_closed (hS : IsKInstance 3 S)
    {a₀ : α} {P : List (List α)} (hP : (deBruijnSubgraph 3 S).IsTrail P)
    (hcl : (deBruijnSubgraph 3 S).IsClosedTrail P) (hlen : 1 < P.length) :
    2 ≤ (transitions a₀ P).card := by
  have htr := (deBruijnSubgraph 3 S).isTrail_iff.mp hP
  have hcl_l := isClosedTrail_letters (a₀ := a₀) hS hP hcl
  -- There exists `j < P.length` with `a_j ≠ a_0` (else `P[0] = P[1]`, contradicting `Nodup`).
  have hex_ne : ∃ j < P.length, trailLetter a₀ P j ≠ trailLetter a₀ P 0 := by
    by_contra hall
    push Not at hall
    have hall' : ∀ j ≤ P.length + 1, trailLetter a₀ P j = trailLetter a₀ P 0 := fun j hj ↦ by
      by_cases hlt : j < P.length
      · exact hall j hlt
      · by_cases heq : j = P.length
        · exact heq ▸ hcl_l.1.symm
        · rw [show j = P.length + 1 by omega, ← hcl_l.2]; exact hall 1 (by omega)
    have h0 : P[0]'(by omega) = [trailLetter a₀ P 0, trailLetter a₀ P 0, trailLetter a₀ P 0] := by
      rw [trail_getElem_eq_letters (a₀ := a₀) hS hP (by omega : 0 < P.length),
        hall' 1 (by omega), hall' 2 (by omega)]
    have h1 : P[1]'(by omega) = [trailLetter a₀ P 0, trailLetter a₀ P 0, trailLetter a₀ P 0] := by
      rw [trail_getElem_eq_letters (a₀ := a₀) hS hP (by omega : 1 < P.length),
        hall' 1 (by omega), hall' 2 (by omega), hall' 3 (by omega)]
    have hfin : (⟨0, by omega⟩ : Fin P.length) = ⟨1, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp htr.2.1) (h0.trans h1.symm)
    simp at hfin
  let N := (Finset.range P.length).filter fun j ↦ trailLetter a₀ P j ≠ trailLetter a₀ P 0
  have hNne : N.Nonempty := by
    obtain ⟨j, hj, hne⟩ := hex_ne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hne⟩⟩
  let jmin := N.min' hNne
  let jmax := N.max' hNne
  have hjmin_mem := Finset.mem_filter.mp (Finset.min'_mem N hNne)
  have hjmax_mem := Finset.mem_filter.mp (Finset.max'_mem N hNne)
  have hjmin_lt : jmin < P.length := Finset.mem_range.mp hjmin_mem.1
  have hjmax_lt : jmax < P.length := Finset.mem_range.mp hjmax_mem.1
  have hjmin_pos : 0 < jmin := by
    by_contra h0
    have heq : jmin = 0 := by omega
    exact hjmin_mem.2 (by change trailLetter a₀ P jmin = _; rw [heq])
  have hjmin_le_max : jmin ≤ jmax := Finset.min'_le N jmax (Finset.max'_mem N hNne)
  have ht1 : jmin - 1 ∈ transitions a₀ P := by
    rw [transitions, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hprev : trailLetter a₀ P (jmin - 1) = trailLetter a₀ P 0 := by
      by_contra hne
      have hmem : jmin - 1 ∈ N :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
      have hle := Finset.min'_le N (jmin - 1) hmem
      omega
    have hsucc : jmin - 1 + 1 = jmin := by omega
    rw [hprev, hsucc]
    exact hjmin_mem.2.symm
  have ht2 : jmax ∈ transitions a₀ P := by
    rw [transitions, Finset.mem_filter, Finset.mem_range]
    refine ⟨hjmax_lt, ?_⟩
    have hnext : trailLetter a₀ P (jmax + 1) = trailLetter a₀ P 0 := by
      by_cases hlast : jmax + 1 < P.length
      · by_contra hne
        have hmem : jmax + 1 ∈ N :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlast, hne⟩
        have hle := Finset.le_max' N (jmax + 1) hmem
        omega
      · have heq : jmax + 1 = P.length := by omega
        rw [heq]; exact hcl_l.1.symm
    rw [hnext]
    exact hjmax_mem.2
  have hne12 : jmin - 1 ≠ jmax := by omega
  have hsub : ({jmin - 1, jmax} : Finset ℕ) ⊆ transitions a₀ P := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ht1
    · rw [Finset.mem_singleton.mp hx']; exact ht2
  calc 2 = ({jmin - 1, jmax} : Finset ℕ).card := (Finset.card_pair hne12).symm
    _ ≤ (transitions a₀ P).card := Finset.card_le_card hsub

/-- Every closed trail `P ∈ D.cStar` has at least one free internal position. -/
theorem ThreeGreedyDecomp.one_le_card_freePos_of_closed (hS : IsKInstance 3 S)
    (D : ThreeGreedyDecomp S g) {P : List (List α)} (hP : P ∈ D.cStar)
    (hcl : (deBruijnSubgraph 3 S).IsClosedTrail P) :
    1 ≤ (D.freePos P).card := by
  have hPtr := D.isTrail_of_mem_C (D.mem_cStar_iff.mp hP).1
  have hlen : 1 < P.length := by
    rcases (D.mem_cStar_iff.mp hP).2 with hopen | hgt
    · exact absurd hcl (((deBruijnSubgraph 3 S).isOpenTrail_iff_not_isClosedTrail
        ((deBruijnSubgraph 3 S).isTrail_iff.mp hPtr).1).mp hopen)
    · exact hgt
  have h2 := two_le_card_transitions_of_closed hS (a₀ := D.a₀) hPtr hcl hlen
  have hsub := D.transitions_erase_zero_subset_freePos hS P
  have hcard := Finset.card_le_card hsub
  have herase : (transitions D.a₀ P).card - 1 ≤ ((transitions D.a₀ P).erase 0).card :=
    Finset.pred_card_le_card_erase
  omega

/-! ### Lemma 5.6 (`lem:trail-accounting`) -/

/-- **Lemma 5.6 (`lem:trail-accounting`)**:
`2 * D.C.card + D.totalBudget ≤ S.card + (deBruijnSubgraph 3 S).trailCoverNum`. -/
theorem two_mul_kappa2_add_sigma_le (hS : IsKInstance 3 S) (D : ThreeGreedyDecomp S g) :
    2 * D.C.card + D.totalBudget ≤ S.card + (deBruijnSubgraph 3 S).trailCoverNum := by
  classical
  set G := deBruijnSubgraph 3 S
  have hcov := (G.isMaximalTrailCover_iff.mp D.maxTrailCover).1
  -- Per-trail contribution in `D.cStar`
  have hcStar_eq : ∀ P ∈ D.cStar,
      2 + D.budget P + (D.assignedLoopsAt P).card =
        P.length + if G.IsOpenTrail P then 1 else 0 := by
    intro P hP
    have hfa := D.card_freePos_add_assigned hS P
    have hPtr := D.isTrail_of_mem_C (D.mem_cStar_iff.mp hP).1
    have hpos : 1 ≤ P.length := List.length_pos_of_ne_nil (G.isTrail_iff.mp hPtr).1
    unfold ThreeGreedyDecomp.budget
    split_ifs with hopen
    · omega
    · have hcl : G.IsClosedTrail P := by
        by_contra hnc
        exact hopen ((G.isOpenTrail_iff_not_isClosedTrail (G.isTrail_iff.mp hPtr).1).mpr hnc)
      have hfree1 := D.one_le_card_freePos_of_closed hS hP hcl
      omega
  have hsum_cStar :
      2 * D.cStar.card + D.totalBudget + ∑ P ∈ D.cStar, (D.assignedLoopsAt P).card =
        (∑ P ∈ D.cStar, P.length) + (G.openTrails D.C).card := by
    have hsum1 := Finset.sum_congr rfl hcStar_eq
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, Nat.mul_comm D.cStar.card 2] at hsum1
    have hopen_eq :
        ∑ P ∈ D.cStar, (if G.IsOpenTrail P then 1 else 0) = (G.openTrails D.C).card := by
      rw [← Finset.card_filter]
      congr 1
      ext P
      simp only [Finset.mem_filter, D.mem_cStar_iff, G.mem_openTrails_iff]
      tauto
    rwa [hopen_eq] at hsum1
  -- Sum of `(D.assignedLoopsAt P).card` over `P ∈ D.cStar` equals `D.nonIsoLoops.card`
  have hsum_assigned : ∑ P ∈ D.cStar, (D.assignedLoopsAt P).card = D.nonIsoLoops.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext L
      simp only [Finset.mem_biUnion, ThreeGreedyDecomp.assignedLoopsAt, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hLni, _⟩; exact hLni
      · intro hLni
        exact ⟨(D.assignTarget L).1, (D.assignTarget_spec hLni).1, hLni, rfl⟩
    · intro P₁ _ P₂ _ hne
      change Disjoint (D.assignedLoopsAt P₁) (D.assignedLoopsAt P₂)
      rw [Finset.disjoint_left]
      intro L hL₁ hL₂
      exact hne ((Finset.mem_filter.mp hL₁).2.symm.trans (Finset.mem_filter.mp hL₂).2)
  -- Partition `D.loops` into `D.nonIsoLoops` and `D.isoLoops`
  have hloops_part : D.nonIsoLoops.card + D.isoLoops.card = D.loops.card := by
    have hd : Disjoint D.nonIsoLoops D.isoLoops := by
      rw [Finset.disjoint_left]
      intro L h1 h2
      exact (D.mem_isoLoops_iff.mp h2).2 (D.mem_nonIsoLoops_iff.mp h1)
    have hu : D.nonIsoLoops ∪ D.isoLoops = D.loops := by
      ext L
      simp only [Finset.mem_union, D.mem_nonIsoLoops_iff, D.mem_isoLoops_iff]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact h.1
        · exact h
      · intro h
        by_cases hni : D.IsNonIsoLoop L
        · exact Or.inl hni
        · exact Or.inr ⟨h, hni⟩
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hC_card : D.cStar.card + D.loops.card = D.C.card := by
    rw [← Finset.card_union_of_disjoint D.disjoint_cStar_loops, D.cStar_union_loops]
  have hsum_len : (∑ P ∈ D.cStar, P.length) + D.loops.card = S.card := by
    have htot := sum_length_eq_card_of_isTrailCover hcov
    have hsplit : ∑ P ∈ D.C, P.length = (∑ P ∈ D.cStar, P.length) + ∑ P ∈ D.loops, P.length := by
      rw [← D.cStar_union_loops, Finset.sum_union D.disjoint_cStar_loops]
    have hloop_len : ∑ P ∈ D.loops, P.length = D.loops.card := by
      calc ∑ P ∈ D.loops, P.length = ∑ _P ∈ D.loops, 1 :=
            Finset.sum_congr rfl fun L hL ↦ (D.mem_loops_iff.mp hL).2.2
        _ = D.loops.card := by simp
    omega
  -- Bound `(G.openTrails D.C).card + D.isoLoops.card ≤ G.trailCoverNum` via Lemma 5.5
  have hopen_add_iso : (G.openTrails D.C).card + D.isoLoops.card ≤ G.trailCoverNum := by
    rw [G.trailCoverNum_eq_sum_weakComponents, G.card_openTrails_eq_posImbalance_of_maximal
      D.maxTrailCover]
    -- Map each isolated loop `L = [[a, a, a]]` to its singleton weak component `{[a, a, a]}`
    let isoComp : List (List α) → Finset (List α) := fun L ↦ L.toFinset
    have hiso_mem : ∀ L ∈ D.isoLoops,
        isoComp L ∈ G.weakComponentEdgeSets ∧ (G.restrict (isoComp L)).posImbalance = 0 := by
      intro L hL
      have hLloops := (D.mem_isoLoops_iff.mp hL).1
      have hLC := (D.mem_loops_iff.mp hLloops).1
      obtain ⟨a, ha⟩ := (isLoop_iff_exists_triple hS (D.isTrail_of_mem_C hLC)).mp
        (D.mem_loops_iff.mp hLloops).2
      have hcomp := D.isoLoop_componentEdges hS hL ha
      have ha_mem : [a, a, a] ∈ G.edges := by
        have htr := G.isTrail_iff.mp (D.isTrail_of_mem_C hLC)
        exact htr.2.2.1 [a, a, a] (by simp [ha])
      have heq : isoComp L = G.componentEdges [a, a] := by
        rw [hcomp]; simp [isoComp, ha]
      refine ⟨G.mem_weakComponentEdgeSets_iff.mpr ⟨[a, a, a], ha_mem, by
        simp [G, deBruijnSubgraph_src, heq]⟩, ?_⟩
      -- `G.restrict {[a, a, a]}` is balanced (single loop edge `[a, a] → [a, a]`)
      have hbal : (G.restrict (isoComp L)).IsBalanced := by
        rw [(G.restrict (isoComp L)).isBalanced_iff]
        intro v
        have heq1 : isoComp L = {[a, a, a]} := by simp [isoComp, ha]
        rw [(G.restrict (isoComp L)).outDeg_eq_card_filter,
          (G.restrict (isoComp L)).inDeg_eq_card_filter]
        simp only [FinMultidigraph.restrict_edges, FinMultidigraph.restrict_src,
          FinMultidigraph.restrict_tgt, heq1, Finset.filter_singleton, G,
          deBruijnSubgraph_src, deBruijnSubgraph_tgt]
        rfl
      exact (G.restrict (isoComp L)).isBalanced_iff_posImbalance_eq_zero.mp hbal
    have hiso_inj : Set.InjOn isoComp (D.isoLoops : Set (List (List α))) := by
      intro L₁ hL₁ L₂ hL₂ heq
      obtain ⟨a₁, ha₁⟩ := (isLoop_iff_exists_triple hS (D.isTrail_of_mem_C
        (D.mem_loops_iff.mp (D.mem_isoLoops_iff.mp hL₁).1).1)).mp
        (D.mem_loops_iff.mp (D.mem_isoLoops_iff.mp hL₁).1).2
      obtain ⟨a₂, ha₂⟩ := (isLoop_iff_exists_triple hS (D.isTrail_of_mem_C
        (D.mem_loops_iff.mp (D.mem_isoLoops_iff.mp hL₂).1).1)).mp
        (D.mem_loops_iff.mp (D.mem_isoLoops_iff.mp hL₂).1).2
      have hs : ({[a₁, a₁, a₁]} : Finset (List α)) = {[a₂, a₂, a₂]} := by
        simpa [isoComp, ha₁, ha₂] using heq
      have htriple : [a₁, a₁, a₁] = [a₂, a₂, a₂] := Finset.singleton_injective hs
      rw [ha₁, ha₂, htriple]
    have hpos_sum : G.posImbalance =
        ∑ E' ∈ G.weakComponentEdgeSets, (G.restrict E').posImbalance := by
      rw [← G.card_openTrails_eq_posImbalance_of_maximal D.maxTrailCover]
      have hpart_open : G.openTrails D.C =
          G.weakComponentEdgeSets.biUnion (G.componentOpenTrails D.C) := by
        ext P
        simp only [Finset.mem_biUnion, G.mem_openTrails_iff, G.mem_componentOpenTrails_iff]
        constructor
        · rintro ⟨hPC, hopen⟩
          have hPtr := G.isTrail_iff.mp (D.isTrail_of_mem_C hPC)
          obtain ⟨e₀, he₀P⟩ := List.exists_mem_of_ne_nil P hPtr.1
          refine ⟨G.componentEdges (G.src e₀),
            G.mem_weakComponentEdgeSets_iff.mpr ⟨e₀, hPtr.2.2.1 e₀ he₀P, rfl⟩, hPC, ?_, hopen⟩
          intro e heP
          exact G.mem_componentEdges_iff.mpr
            ⟨hPtr.2.2.1 e heP, G.weakReach_of_mem_isTrail (D.isTrail_of_mem_C hPC) he₀P heP⟩
        · rintro ⟨_, _, hPC, _, hopen⟩; exact ⟨hPC, hopen⟩
      rw [hpart_open, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun E' hE' ↦ G.card_openTrails_in_component D.maxTrailCover hE'
      · intro E₁ h₁ E₂ h₂ hne
        change Disjoint (G.componentOpenTrails D.C E₁) (G.componentOpenTrails D.C E₂)
        rw [Finset.disjoint_left]
        intro P hP₁ hP₂
        have hPtr := G.isTrail_iff.mp (D.isTrail_of_mem_C (G.mem_componentOpenTrails_iff.mp hP₁).1)
        obtain ⟨e, heP⟩ := List.exists_mem_of_ne_nil P hPtr.1
        exact Finset.disjoint_left.mp (G.disjoint_weakComponentEdgeSets h₁ h₂ hne)
          ((G.mem_componentOpenTrails_iff.mp hP₁).2.1 e heP)
          ((G.mem_componentOpenTrails_iff.mp hP₂).2.1 e heP)
    let isoComps : Finset (Finset (List α)) := D.isoLoops.image isoComp
    have hiso_sub : isoComps ⊆ G.weakComponentEdgeSets := fun E' hE' ↦ by
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hE'
      exact (hiso_mem L hL).1
    have hiso_card : D.isoLoops.card = isoComps.card :=
      (Finset.card_image_of_injOn hiso_inj).symm
    rw [hpos_sum, hiso_card]
    have hsplit_sum :
        (∑ E' ∈ G.weakComponentEdgeSets, (G.restrict E').posImbalance) + isoComps.card =
        ∑ E' ∈ G.weakComponentEdgeSets,
          ((G.restrict E').posImbalance + if E' ∈ isoComps then 1 else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hiso_sub]
    rw [hsplit_sum]
    refine Finset.sum_le_sum fun E' _ ↦ ?_
    split_ifs with hE'
    · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hE'
      rw [(hiso_mem L hL).2]; simp
    · omega
  omega

/-! ### Lemma 5.7 (`lem:zero-delta-shape`) and zero-budget bundles -/

/-- **Lemma 5.7 (`lem:zero-delta-shape`)**: if `P ∈ D.cStar` is closed and `D.budget P = 0`, then:
1. `P` has exactly two transitions (`(transitions D.a₀ P).card = 2`);
2. one transition occurs at the root (`0 ∈ transitions D.a₀ P`, i.e., `a_0 ≠ a_1`);
3. every constant position `i < e(P)` with `a_i = a_{i+1}` receives an assigned loop;
4. the letters occurring on `P` are exactly `{a_0, a_1}` (so `(trailLetters D.a₀ P).card = 2`). -/
theorem zero_delta_shape (hS : IsKInstance 3 S) (D : ThreeGreedyDecomp S g)
    {P : List (List α)} (hP : P ∈ D.cStar)
    (hcl : (deBruijnSubgraph 3 S).IsClosedTrail P) (hδ : D.budget P = 0) :
    (transitions D.a₀ P).card = 2 ∧
      0 ∈ transitions D.a₀ P ∧
      (∀ i < P.length, trailLetter D.a₀ P i = trailLetter D.a₀ P (i + 1) → i ∈ D.usedPos P) ∧
      trailLetters D.a₀ P = {trailLetter D.a₀ P 0, trailLetter D.a₀ P 1} := by
  classical
  set G := deBruijnSubgraph 3 S
  have hPtr := D.isTrail_of_mem_C (D.mem_cStar_iff.mp hP).1
  have hnot_open : ¬ G.IsOpenTrail P :=
    fun ho ↦ ((G.isOpenTrail_iff_not_isClosedTrail (G.isTrail_iff.mp hPtr).1).mp ho) hcl
  have hlen : 1 < P.length := by
    rcases (D.mem_cStar_iff.mp hP).2 with ho | hgt
    · exact absurd ho hnot_open
    · exact hgt
  have hfree1 : (D.freePos P).card = 1 := by
    have hge1 := D.one_le_card_freePos_of_closed hS hP hcl
    unfold ThreeGreedyDecomp.budget at hδ
    split_ifs at hδ with ho
    · exact absurd ho hnot_open
    · omega
  have hused_card : (D.usedPos P).card = P.length - 2 := by
    have := D.card_freePos_add_assigned hS P
    rw [← D.card_usedPos hS P] at this
    omega
  -- `usedPos P` is a subset of constant positions `constPos := range P.length \ transitions`
  let constPos := (Finset.range P.length).filter
    fun i ↦ trailLetter D.a₀ P i = trailLetter D.a₀ P (i + 1)
  have hpart_pos : (transitions D.a₀ P).card + constPos.card = P.length := by
    have hd : Disjoint (transitions D.a₀ P) constPos := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hu : transitions D.a₀ P ∪ constPos = Finset.range P.length := by
      ext i
      simp only [Finset.mem_union, transitions, constPos, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_range]
  have hused_sub_const : D.usedPos P ⊆ constPos := by
    intro i hi
    have hIoo := D.usedPos_subset_Ioo P hi
    rw [Finset.mem_Ioo] at hIoo
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hIoo.2, D.usedPos_constant hS hi⟩
  have hη_ge : 2 ≤ (transitions D.a₀ P).card :=
    two_le_card_transitions_of_closed hS hPtr hcl hlen
  have hconst_ge : (D.usedPos P).card ≤ constPos.card := Finset.card_le_card hused_sub_const
  have hη_eq : (transitions D.a₀ P).card = 2 := by omega
  have hused_eq_const : D.usedPos P = constPos :=
    Finset.eq_of_subset_of_card_le hused_sub_const (by omega)
  have h0_mem : 0 ∈ transitions D.a₀ P := by
    by_contra h0not
    have h0const : 0 ∈ constPos := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      by_contra hne
      exact h0not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩)
    rw [← hused_eq_const] at h0const
    have hIoo := D.usedPos_subset_Ioo P h0const
    rw [Finset.mem_Ioo] at hIoo
    omega
  have hall_const : ∀ i < P.length, trailLetter D.a₀ P i = trailLetter D.a₀ P (i + 1) →
      i ∈ D.usedPos P := by
    intro i hi heq
    rw [hused_eq_const]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, heq⟩
  -- Deduce `trailLetters D.a₀ P = {a_0, a_1}`
  have hletters : trailLetters D.a₀ P = {trailLetter D.a₀ P 0, trailLetter D.a₀ P 1} := by
    have hcl_l := isClosedTrail_letters (a₀ := D.a₀) hS hPtr hcl
    have hcard_erase : ((transitions D.a₀ P).erase 0).card = 1 := by
      rw [Finset.card_erase_of_mem h0_mem, hη_eq]
    obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.mp hcard_erase
    have ht_mem : t ∈ transitions D.a₀ P := by
      have : t ∈ (transitions D.a₀ P).erase 0 := by rw [ht_eq]; exact Finset.mem_singleton_self t
      exact Finset.mem_of_mem_erase this
    have ht_pos : 0 < t := by
      have : t ∈ (transitions D.a₀ P).erase 0 := by rw [ht_eq]; exact Finset.mem_singleton_self t
      exact Nat.pos_of_ne_zero (Finset.ne_of_mem_erase this)
    have ht_lt : t < P.length := Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1
    have hno_other : ∀ j < P.length, j ≠ 0 → j ≠ t →
        trailLetter D.a₀ P j = trailLetter D.a₀ P (j + 1) := by
      intro j hj hj0 hjt
      by_contra hne
      have hj_tr : j ∈ (transitions D.a₀ P).erase 0 :=
        Finset.mem_erase.mpr ⟨hj0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hne⟩⟩
      rw [ht_eq, Finset.mem_singleton] at hj_tr
      exact hjt hj_tr
    -- Letters on `1 .. t` are all `a_1`
    have hleft : ∀ j, 1 ≤ j → j ≤ t → trailLetter D.a₀ P j = trailLetter D.a₀ P 1 := by
      intro j h1 hle
      induction j with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; rfl
        · rw [← hno_other k (by omega) hk0 (by omega)]
          exact ih (by omega) (by omega)
    -- Letters on `t + 1 .. P.length` are all `a_{P.length} = a_0`
    have hright : ∀ k, t + 1 + k ≤ P.length →
        trailLetter D.a₀ P (P.length - k) = trailLetter D.a₀ P 0 := by
      intro k
      induction k with
      | zero => intro _; simp [hcl_l.1]
      | succ m ih =>
        intro hm
        have hstep := hno_other (P.length - (m + 1)) (by omega) (by omega) (by omega)
        have hadd : P.length - (m + 1) + 1 = P.length - m := by omega
        rw [hstep, hadd]
        exact ih (by omega)
    ext x
    simp only [trailLetters, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases hj0 : j = 0
      · subst hj0; exact Or.inl rfl
      · by_cases hjt : j ≤ t
        · exact Or.inr (hleft j (by omega) hjt)
        · left
          have h := hright (P.length - j) (by omega)
          have hsub : P.length - (P.length - j) = j := by omega
          rwa [hsub] at h
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
  exact ⟨hη_eq, h0_mem, hall_const, hletters⟩

/-- Detailed vertex and loop structure of a zero-budget closed trail `P ∈ D.cStar`:
if `a = a_0` and `b = a_1`, then `a ≠ b`, `P` visits both `[a, b]` and `[b, a]`, every vertex of
`P` is in `{[a, b], [b, a], [a, a], [b, b]}`, and any constant vertex `[c, c]` visited by `P` has
the loop `[[c, c, c]]` assigned to `P`. -/
theorem zero_delta_vertex_structure (hS : IsKInstance 3 S) (D : ThreeGreedyDecomp S g)
    {P : List (List α)} (hP : P ∈ D.cStar)
    (hcl : (deBruijnSubgraph 3 S).IsClosedTrail P) (hδ : D.budget P = 0) :
    let a := trailLetter D.a₀ P 0
    let b := trailLetter D.a₀ P 1
    a ≠ b ∧
      [a, b] ∈ trailVertexSet D.a₀ P ∧
      [b, a] ∈ trailVertexSet D.a₀ P ∧
      (∀ v ∈ trailVertexSet D.a₀ P, v = [a, b] ∨ v = [b, a] ∨ v = [a, a] ∨ v = [b, b]) ∧
      (∀ c, [c, c] ∈ trailVertexSet D.a₀ P → [[c, c, c]] ∈ D.assignedLoopsAt P) := by
  classical
  obtain ⟨hη, h0, hconst, hlet⟩ := zero_delta_shape hS D hP hcl hδ
  have hPtr := D.isTrail_of_mem_C (D.mem_cStar_iff.mp hP).1
  have hcl_l := isClosedTrail_letters (a₀ := D.a₀) hS hPtr hcl
  have hab : trailLetter D.a₀ P 0 ≠ trailLetter D.a₀ P 1 := (Finset.mem_filter.mp h0).2
  have hletter_mem : ∀ j ≤ P.length + 1,
      trailLetter D.a₀ P j = trailLetter D.a₀ P 0 ∨
        trailLetter D.a₀ P j = trailLetter D.a₀ P 1 := by
    intro j hj
    by_cases hlt : j < P.length
    · have hm : trailLetter D.a₀ P j ∈ trailLetters D.a₀ P :=
        Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hlt, rfl⟩
      rw [hlet, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm
    · by_cases heq : j = P.length
      · subst heq; exact Or.inl hcl_l.1.symm
      · have heq1 : j = P.length + 1 := by omega
        subst heq1; exact Or.inr hcl_l.2.symm
  -- Find the unique internal transition `t`: `trailVertex P t = [b, a]`
  have hcard_erase : ((transitions D.a₀ P).erase 0).card = 1 := by
    rw [Finset.card_erase_of_mem h0, hη]
  obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.mp hcard_erase
  have ht_er : t ∈ (transitions D.a₀ P).erase 0 := by rw [ht_eq]; exact Finset.mem_singleton_self t
  have ht_pos : 0 < t := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase ht_er)
  have ht_mem := Finset.mem_filter.mp (Finset.mem_of_mem_erase ht_er)
  have ht_lt : t < P.length := Finset.mem_range.mp ht_mem.1
  have hno_other : ∀ j < P.length, j ≠ 0 → j ≠ t →
      trailLetter D.a₀ P j = trailLetter D.a₀ P (j + 1) := by
    intro j hj hj0 hjt
    by_contra hne
    have hm : j ∈ (transitions D.a₀ P).erase 0 :=
      Finset.mem_erase.mpr ⟨hj0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hne⟩⟩
    rw [ht_eq, Finset.mem_singleton] at hm
    exact hjt hm
  have hat : trailLetter D.a₀ P t = trailLetter D.a₀ P 1 := by
    have hleft : ∀ j, 1 ≤ j → j ≤ t → trailLetter D.a₀ P j = trailLetter D.a₀ P 1 := by
      intro j h1 hle
      induction j with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; rfl
        · rw [← hno_other k (by omega) hk0 (by omega)]
          exact ih (by omega) (by omega)
    exact hleft t ht_pos le_rfl
  have hat1 : trailLetter D.a₀ P (t + 1) = trailLetter D.a₀ P 0 := by
    rcases hletter_mem (t + 1) (by omega) with h0' | h1'
    · exact h0'
    · exact absurd (hat.trans h1'.symm) ht_mem.2
  refine ⟨hab, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  · refine Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), ?_⟩
    unfold trailVertex; rw [hat, hat1]
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_range] at hi
    unfold trailVertex
    rcases hletter_mem i (by omega) with h1 | h1 <;>
      rcases hletter_mem (i + 1) (by omega) with h2 | h2 <;>
      rw [h1, h2] <;> simp
  · intro c hcc
    obtain ⟨i, hi, hvi⟩ := Finset.mem_image.mp hcc
    rw [Finset.mem_range] at hi
    have hi_lt : i < P.length := by
      by_contra hge
      have hieq : i = P.length := by omega
      subst hieq
      unfold trailVertex at hvi
      simp only [List.cons.injEq, and_true] at hvi
      exact hab ((hcl_l.1.trans hvi.1).trans (hcl_l.2.trans hvi.2).symm)
    have hci : trailLetter D.a₀ P i = c ∧ trailLetter D.a₀ P (i + 1) = c := by
      unfold trailVertex at hvi
      simpa only [List.cons.injEq, and_true] using hvi
    have hi_used : i ∈ D.usedPos P := hconst i hi_lt (hci.1.trans hci.2.symm)
    obtain ⟨L, hL, hiL⟩ := Finset.mem_image.mp hi_used
    obtain ⟨hLni, hLP⟩ := Finset.mem_filter.mp hL
    have hLloops : L ∈ D.loops := (D.mem_nonIsoLoops_iff.mp hLni).1
    obtain ⟨x, hx⟩ := (isLoop_iff_exists_triple hS (D.isTrail_of_mem_C
      (D.mem_loops_iff.mp hLloops).1)).mp (D.mem_loops_iff.mp hLloops).2
    have hvL : trailVertex D.a₀ L 0 = [x, x] := by
      rw [hx]
      exact trailVertex_singleton_triple hS (hx ▸ D.isTrail_of_mem_C (D.mem_loops_iff.mp hLloops).1)
    have hspec := D.assignTarget_spec hLni
    have hv_eq : [c, c] = [x, x] := by
      rw [← hvi, ← hiL, ← hLP, hspec.2.2.2, hvL]
    simp only [List.cons.injEq, and_true] at hv_eq
    have hL_eq : L = [[c, c, c]] := hx.trans (by rw [hv_eq.1])
    exact hL_eq ▸ hL

/-! ### Zero-budget bundles `Z_{a,b}` -/

/-- The bundle `Z_p` for an unordered pair `p : Finset α` (`p.card = 2`): all closed zero-budget
trails in `D.cStar` whose letter set equals `p`. -/
noncomputable def ThreeGreedyDecomp.bundle (D : ThreeGreedyDecomp S g) (p : Finset α) :
    Finset (List (List α)) := by
  classical
  exact D.cStar.filter fun P ↦
    (deBruijnSubgraph 3 S).IsClosedTrail P ∧ D.budget P = 0 ∧ trailLetters D.a₀ P = p

/-- Predicate asserting that `p` defines a nonempty bundle (`|p| = 2` and `Z_p ≠ ∅`). -/
def ThreeGreedyDecomp.IsBundle (D : ThreeGreedyDecomp S g) (p : Finset α) : Prop :=
  p.card = 2 ∧ (D.bundle p).Nonempty

/-- The `𝒢`-vertex set `V(Z_p) = ⋃_{P ∈ Z_p} V(P)` of a bundle `Z_p`. -/
noncomputable def ThreeGreedyDecomp.bundleVertices (D : ThreeGreedyDecomp S g)
    (p : Finset α) : Finset (List α) :=
  (D.bundle p).biUnion (trailVertexSet D.a₀)

theorem ThreeGreedyDecomp.mem_bundleVertices_iff (D : ThreeGreedyDecomp S g)
    {p : Finset α} {v : List α} :
    v ∈ D.bundleVertices p ↔ ∃ P ∈ D.bundle p, v ∈ trailVertexSet D.a₀ P := by
  simp [ThreeGreedyDecomp.bundleVertices]

/-- The loops assigned to trails in a bundle `Z_p`. -/
noncomputable def ThreeGreedyDecomp.bundleLoops (D : ThreeGreedyDecomp S g)
    (p : Finset α) : Finset (List (List α)) :=
  (D.bundle p).biUnion D.assignedLoopsAt

theorem ThreeGreedyDecomp.mem_bundleLoops_iff (D : ThreeGreedyDecomp S g)
    {p : Finset α} {L : List (List α)} :
    L ∈ D.bundleLoops p ↔ ∃ P ∈ D.bundle p, L ∈ D.assignedLoopsAt P := by
  simp [ThreeGreedyDecomp.bundleLoops]

theorem ThreeGreedyDecomp.mem_bundle_iff (D : ThreeGreedyDecomp S g)
    {p : Finset α} {P : List (List α)} :
    P ∈ D.bundle p ↔
      P ∈ D.cStar ∧ (deBruijnSubgraph 3 S).IsClosedTrail P ∧
        D.budget P = 0 ∧ trailLetters D.a₀ P = p := by
  classical simp [ThreeGreedyDecomp.bundle]

/-- A closed `P ∈ D.C` cannot share its root with the start of a distinct `Q ∈ D.C`. -/
theorem ThreeGreedyDecomp.root_injOn_closed (hS : IsKInstance 3 S) (D : ThreeGreedyDecomp S g)
    {P Q : List (List α)} (hP : P ∈ D.C) (hQ : Q ∈ D.C)
    (hPcl : (deBruijnSubgraph 3 S).IsClosedTrail P)
    (hroot : trailVertex D.a₀ P 0 = trailVertex D.a₀ Q 0) : P = Q := by
  by_contra hPQ
  have hmax := ((deBruijnSubgraph 3 S).isMaximalTrailCover_iff.mp D.maxTrailCover).2
  have hPtr := D.isTrail_of_mem_C hP
  have hQtr := D.isTrail_of_mem_C hQ
  exact hmax P hP Q hQ hPQ (trailVertex D.a₀ P 0)
    ((isTrailEnd_iff_trailVertex hS hPtr).mpr
      ((isClosedTrail_iff_trailVertex hS hPtr).mp hPcl).symm)
    ((isTrailStart_iff_trailVertex hS hQtr).mpr hroot.symm)

/-- Source of an edge `P` in `D.M` equals its first letter `trailLetter D.a₀ P 0`. -/
theorem ThreeGreedyDecomp.M_src_eq_letter (hS : IsKInstance 3 S) (D : ThreeGreedyDecomp S g)
    {P : List (List α)} (hP : (deBruijnSubgraph 3 S).IsTrail P) :
    D.M.src P = trailLetter D.a₀ P 0 := by
  rw [D.M_src, ← trailGraphM_src (a₀ := D.a₀) (C := D.C)]
  exact trailGraphM_src_eq_letter hS hP

/-- Target of an edge `P` in `D.M` equals its last letter `trailLetter D.a₀ P (P.length + 1)`. -/
theorem ThreeGreedyDecomp.M_tgt_eq_letter (hS : IsKInstance 3 S) (D : ThreeGreedyDecomp S g)
    {P : List (List α)} (hP : (deBruijnSubgraph 3 S).IsTrail P) :
    D.M.tgt P = trailLetter D.a₀ P (P.length + 1) := by
  rw [D.M_tgt, ← trailGraphM_tgt (a₀ := D.a₀) (C := D.C)]
  exact trailGraphM_tgt_eq_letter hS hP

/-- Target of a closed trail `P` in `D.M` equals `trailLetter D.a₀ P 1`. -/
theorem ThreeGreedyDecomp.M_tgt_of_closed (hS : IsKInstance 3 S) (D : ThreeGreedyDecomp S g)
    {P : List (List α)} (hP : (deBruijnSubgraph 3 S).IsTrail P)
    (hcl : (deBruijnSubgraph 3 S).IsClosedTrail P) :
    D.M.tgt P = trailLetter D.a₀ P 1 := by
  rw [D.M_tgt, ← trailGraphM_tgt (a₀ := D.a₀) (C := D.C)]
  exact trailGraphM_tgt_of_closed hS hP hcl

/-- Every bundle `Z_{a,b}` has cardinality at most `2`, and each trail in `Z_{a,b}` has root
`[a, b]` or `[b, a]`. -/
theorem ThreeGreedyDecomp.bundle_card_le_two (hS : IsKInstance 3 S) (D : ThreeGreedyDecomp S g)
    {a b : α} :
    (D.bundle {a, b}).card ≤ 2 ∧
      ∀ P ∈ D.bundle {a, b},
        (trailVertex D.a₀ P 0 = [a, b] ∧ D.M.src P = a ∧ D.M.tgt P = b) ∨
        (trailVertex D.a₀ P 0 = [b, a] ∧ D.M.src P = b ∧ D.M.tgt P = a) := by
  have hroot_mem : ∀ P ∈ D.bundle {a, b},
      (trailVertex D.a₀ P 0 = [a, b] ∧ D.M.src P = a ∧ D.M.tgt P = b) ∨
      (trailVertex D.a₀ P 0 = [b, a] ∧ D.M.src P = b ∧ D.M.tgt P = a) := by
    intro P hP
    obtain ⟨hPc, hcl, hδ, hlet⟩ := D.mem_bundle_iff.mp hP
    have hPtr := D.isTrail_of_mem_C (D.mem_cStar_iff.mp hPc).1
    obtain ⟨_, h0, _, hlet01⟩ := zero_delta_shape hS D hPc hcl hδ
    have hne01 : trailLetter D.a₀ P 0 ≠ trailLetter D.a₀ P 1 := (Finset.mem_filter.mp h0).2
    have hpair : ({trailLetter D.a₀ P 0, trailLetter D.a₀ P 1} : Finset α) = {a, b} :=
      hlet01.symm.trans hlet
    have hm0 : trailLetter D.a₀ P 0 ∈ ({a, b} : Finset α) := hpair ▸ Finset.mem_insert_self _ _
    have hm1 : trailLetter D.a₀ P 1 ∈ ({a, b} : Finset α) :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
    have hsrc : D.M.src P = trailLetter D.a₀ P 0 := D.M_src_eq_letter hS hPtr
    have htgt : D.M.tgt P = trailLetter D.a₀ P 1 := D.M_tgt_of_closed hS hPtr hcl
    rcases hm0 with h0a | h0b <;> rcases hm1 with h1a | h1b
    · exact absurd (h0a.trans h1a.symm) hne01
    · left; exact ⟨by unfold trailVertex; rw [h0a, h1b], hsrc.trans h0a, htgt.trans h1b⟩
    · right; exact ⟨by unfold trailVertex; rw [h0b, h1a], hsrc.trans h0b, htgt.trans h1a⟩
    · exact absurd (h0b.trans h1b.symm) hne01
  refine ⟨?_, hroot_mem⟩
  have hinj : Set.InjOn (fun P ↦ trailVertex D.a₀ P 0) (D.bundle {a, b} : Set (List (List α))) := by
    intro P hP Q hQ heq
    have hP' := D.mem_bundle_iff.mp hP
    have hQ' := D.mem_bundle_iff.mp hQ
    exact D.root_injOn_closed hS (D.mem_cStar_iff.mp hP'.1).1 (D.mem_cStar_iff.mp hQ'.1).1
      hP'.2.1 heq
  have hsub : (D.bundle {a, b}).image (fun P ↦ trailVertex D.a₀ P 0) ⊆ {[a, b], [b, a]} := by
    intro v hv
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hroot_mem P hP with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  calc (D.bundle {a, b}).card
      = ((D.bundle {a, b}).image (fun P ↦ trailVertex D.a₀ P 0)).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ ({[a, b], [b, a]} : Finset (List α)).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- Distinct bundles have disjoint `𝒢`-vertex sets. -/
theorem ThreeGreedyDecomp.bundle_vertexSet_disjoint (hS : IsKInstance 3 S)
    (D : ThreeGreedyDecomp S g) {p₁ p₂ : Finset α} (hne : p₁ ≠ p₂) :
    Disjoint (D.bundleVertices p₁) (D.bundleVertices p₂) := by
  classical
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨P₁, hP₁, hvP₁⟩ := Finset.mem_biUnion.mp hv₁
  obtain ⟨P₂, hP₂, hvP₂⟩ := Finset.mem_biUnion.mp hv₂
  obtain ⟨hP₁c, hP₁cl, hP₁δ, hP₁let⟩ := D.mem_bundle_iff.mp hP₁
  obtain ⟨hP₂c, hP₂cl, hP₂δ, hP₂let⟩ := D.mem_bundle_iff.mp hP₂
  obtain ⟨hne1, _, _, h1v, h1loop⟩ := zero_delta_vertex_structure hS D hP₁c hP₁cl hP₁δ
  obtain ⟨_, _, _, h2v, h2loop⟩ := zero_delta_vertex_structure hS D hP₂c hP₂cl hP₂δ
  obtain ⟨_, _, _, hlet1⟩ := zero_delta_shape hS D hP₁c hP₁cl hP₁δ
  obtain ⟨_, _, _, hlet2⟩ := zero_delta_shape hS D hP₂c hP₂cl hP₂δ
  have hp₁_eq : p₁ = {trailLetter D.a₀ P₁ 0, trailLetter D.a₀ P₁ 1} := hP₁let.symm.trans hlet1
  have hp₂_eq : p₂ = {trailLetter D.a₀ P₂ 0, trailLetter D.a₀ P₂ 1} := hP₂let.symm.trans hlet2
  have hcc : ∀ c, [c, c] ∈ trailVertexSet D.a₀ P₁ → [c, c] ∈ trailVertexSet D.a₀ P₂ → False := by
    intro c hc1 hc2
    have hPeq : P₁ = P₂ :=
      (Finset.mem_filter.mp (h1loop c hc1)).2.symm.trans (Finset.mem_filter.mp (h2loop c hc2)).2
    exact hne (hP₁let.symm.trans (hPeq ▸ hP₂let))
  rcases h1v v hvP₁ with rfl | rfl | rfl | rfl
  · rcases h2v _ hvP₂ with h | h | h | h <;> simp only [List.cons.injEq, and_true] at h
    · exact hne (by rw [hp₁_eq, hp₂_eq, h.1, h.2])
    · exact hne (by rw [hp₁_eq, hp₂_eq, h.1, h.2, Finset.pair_comm])
    · exact hne1 (h.1.trans h.2.symm)
    · exact hne1 (h.1.trans h.2.symm)
  · rcases h2v _ hvP₂ with h | h | h | h <;> simp only [List.cons.injEq, and_true] at h
    · exact hne (by rw [hp₁_eq, hp₂_eq, h.1, h.2, Finset.pair_comm])
    · exact hne (by rw [hp₁_eq, hp₂_eq, h.1, h.2])
    · exact hne1 (h.2.trans h.1.symm)
    · exact hne1 (h.2.trans h.1.symm)
  · exact hcc _ hvP₁ hvP₂
  · exact hcc _ hvP₁ hvP₂

/-- Every loop assigned to a trail in `Z_{a,b}` is either `[[a, a, a]]` (an edge `a → a` in `ℳ`)
or `[[b, b, b]]` (an edge `b → b` in `ℳ`). -/
theorem ThreeGreedyDecomp.bundleLoops_subset (hS : IsKInstance 3 S) (D : ThreeGreedyDecomp S g)
    {a b : α} (L : List (List α)) (hL : L ∈ D.bundleLoops {a, b}) :
    L = [[a, a, a]] ∨ L = [[b, b, b]] := by
  classical
  obtain ⟨P, hP, hLP⟩ := Finset.mem_biUnion.mp hL
  obtain ⟨hPc, hcl, hδ, hlet⟩ := D.mem_bundle_iff.mp hP
  obtain ⟨hLni, hassignP⟩ := Finset.mem_filter.mp hLP
  have hLloops : L ∈ D.loops := (D.mem_nonIsoLoops_iff.mp hLni).1
  obtain ⟨c, hc⟩ := (isLoop_iff_exists_triple hS (D.isTrail_of_mem_C
    (D.mem_loops_iff.mp hLloops).1)).mp (D.mem_loops_iff.mp hLloops).2
  have hspec := D.assignTarget_spec hLni
  have hvL : trailVertex D.a₀ L 0 = [c, c] := by
    rw [hc]
    exact trailVertex_singleton_triple hS (hc ▸ D.isTrail_of_mem_C (D.mem_loops_iff.mp hLloops).1)
  have hmem_c : c ∈ trailLetters D.a₀ P := by
    have hvP : trailVertex D.a₀ P (D.assignTarget L).2 = [c, c] := by
      rw [← hassignP, hspec.2.2.2, hvL]
    unfold trailVertex at hvP
    simp only [List.cons.injEq, and_true] at hvP
    exact Finset.mem_image.mpr ⟨(D.assignTarget L).2,
      Finset.mem_range.mpr (hassignP ▸ hspec.2.2.1), hvP.1⟩
  rw [hlet, Finset.mem_insert, Finset.mem_singleton] at hmem_c
  rcases hmem_c with rfl | rfl
  · exact Or.inl hc
  · exact Or.inr hc

/-- Build a trail from a single edge `e : u → v` together with optional self-loops `lu` at `u` and
`lv` at `v`. -/
private theorem isTrail_with_opt_loops {V E : Type*} (G : FinMultidigraph V E)
    {u v : V} {e lu lv : E} (he : e ∈ G.edges) (hsu : G.src e = u) (htv : G.tgt e = v)
    {pu pv : Prop} [Decidable pu] [Decidable pv]
    (hlu : pu → lu ∈ G.edges ∧ G.src lu = u ∧ G.tgt lu = u ∧ lu ≠ e)
    (hlv : pv → lv ∈ G.edges ∧ G.src lv = v ∧ G.tgt lv = v ∧ lv ≠ e)
    (hlne : pu → pv → lu ≠ lv) :
    let T := (if pu then [lu] else []) ++ [e] ++ (if pv then [lv] else [])
    G.IsTrail T ∧ G.IsTrailStart T u ∧ G.IsTrailEnd T v ∧
      (∀ x, x ∈ T ↔ x = e ∨ (pu ∧ x = lu) ∨ (pv ∧ x = lv)) := by
  intro T
  have he_tr : G.IsTrail [e] := G.isTrail_singleton he
  have he_st : G.IsTrailStart [e] u := G.isTrailStart_iff.mpr ⟨e, rfl, hsu⟩
  have he_en : G.IsTrailEnd [e] v := G.isTrailEnd_iff.mpr ⟨e, rfl, htv⟩
  -- Step 1: prepend optional `lu`
  set T₁ := (if pu then [lu] else []) ++ [e]
  have hT₁ : G.IsTrail T₁ ∧ G.IsTrailStart T₁ u ∧ G.IsTrailEnd T₁ v ∧
      (∀ x, x ∈ T₁ ↔ x = e ∨ (pu ∧ x = lu)) := by
    by_cases h1 : pu
    · obtain ⟨hlu_e, hlu_s, hlu_t, hlu_ne⟩ := hlu h1
      have hT1eq : T₁ = [lu] ++ [e] := by simp [T₁, h1]
      rw [hT1eq]
      refine ⟨G.isTrail_append (G.isTrail_singleton hlu_e) he_tr
          (by
            intro x hx1 hx2
            simp only [List.mem_singleton] at hx1 hx2
            exact hlu_ne (hx1.symm.trans hx2))
          (G.isTrailEnd_iff.mpr ⟨lu, rfl, hlu_t⟩) he_st,
        G.isTrailStart_append (List.cons_ne_nil _ _) (G.isTrailStart_iff.mpr ⟨lu, rfl, hlu_s⟩),
        G.isTrailEnd_append (List.cons_ne_nil _ _) he_en,
        fun x ↦ by simp [h1, or_comm]⟩
    · have hT1eq : T₁ = [e] := by simp [T₁, h1]
      rw [hT1eq]
      exact ⟨he_tr, he_st, he_en, fun x ↦ by simp [h1]⟩
  -- Step 2: append optional `lv`
  have hT_eq : T = T₁ ++ (if pv then [lv] else []) := rfl
  rw [hT_eq]
  by_cases h2 : pv
  · obtain ⟨hlv_e, hlv_s, hlv_t, hlv_ne⟩ := hlv h2
    simp only [h2, ↓reduceIte]
    have hdisj : T₁.Disjoint [lv] := by
      intro x hx1 hx2
      rw [List.mem_singleton] at hx2; subst hx2
      rcases (hT₁.2.2.2 x).mp hx1 with rfl | ⟨h1, hlu_eq⟩
      · exact hlv_ne rfl
      · exact hlne h1 h2 hlu_eq.symm
    refine ⟨G.isTrail_append hT₁.1 (G.isTrail_singleton hlv_e) hdisj
        hT₁.2.2.1 (G.isTrailStart_iff.mpr ⟨lv, rfl, hlv_s⟩),
      G.isTrailStart_append (G.isTrail_iff.mp hT₁.1).1 hT₁.2.1,
      G.isTrailEnd_append (List.cons_ne_nil _ _) (G.isTrailEnd_iff.mpr ⟨lv, rfl, hlv_t⟩),
      fun x ↦ by
        rw [List.mem_append, hT₁.2.2.2 x, List.mem_singleton]
        simp [or_assoc]⟩
  · simp only [h2, ↓reduceIte, List.append_nil]
    exact ⟨hT₁.1, hT₁.2.1, hT₁.2.2.1, fun x ↦ by rw [hT₁.2.2.2 x]; simp⟩

/-- Every bundle `Z_{a,b}` together with its assigned loops is covered by a single trail in `ℳ`.
Moreover, if `Z_{a,b}` consists of a single trail `Q` rooted at `[b, a]`, then the covering trail
in `ℳ` starts at `b` and ends at `a`. -/
theorem ThreeGreedyDecomp.bundle_exists_single_M_trail (hS : IsKInstance 3 S)
    (D : ThreeGreedyDecomp S g) {a b : α} (hab : a ≠ b) (hne : (D.bundle {a, b}).Nonempty) :
    ∃ T : List (List (List α)),
      D.M.IsTrail T ∧
      T.toFinset = D.bundle {a, b} ∪ D.bundleLoops {a, b} ∧
      (∀ Q, D.bundle {a, b} = {Q} → trailVertex D.a₀ Q 0 = [b, a] →
        D.M.IsTrailStart T b ∧ D.M.IsTrailEnd T a) := by
  classical
  have hcard2 := D.bundle_card_le_two (a := a) (b := b) hS
  let Zab := (D.bundle {a, b}).filter fun P ↦ trailVertex D.a₀ P 0 = [a, b]
  let Zba := (D.bundle {a, b}).filter fun P ↦ trailVertex D.a₀ P 0 = [b, a]
  have hroot_card_le1 : ∀ v, ((D.bundle {a, b}).filter fun P ↦ trailVertex D.a₀ P 0 = v).card ≤ 1 :=
    fun v ↦ Finset.card_le_one.mpr fun P hP Q hQ ↦
      D.root_injOn_closed hS
        (D.mem_cStar_iff.mp (D.mem_bundle_iff.mp (Finset.mem_filter.mp hP).1).1).1
        (D.mem_cStar_iff.mp (D.mem_bundle_iff.mp (Finset.mem_filter.mp hQ).1).1).1
        (D.mem_bundle_iff.mp (Finset.mem_filter.mp hP).1).2.1
        ((Finset.mem_filter.mp hP).2.trans (Finset.mem_filter.mp hQ).2.symm)
  have hZab_le1 : Zab.card ≤ 1 := hroot_card_le1 [a, b]
  have hZba_le1 : Zba.card ≤ 1 := hroot_card_le1 [b, a]
  have hZ_union : Zab ∪ Zba = D.bundle {a, b} := by
    ext P
    simp only [Zab, Zba, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
      (hcard2.2 P h).elim (fun r ↦ Or.inl ⟨h, r.1⟩) (fun r ↦ Or.inr ⟨h, r.1⟩)⟩
  let La : List (List α) := [[a, a, a]]
  let Lb : List (List α) := [[b, b, b]]
  have hL_C : ∀ L ∈ D.bundleLoops {a, b}, L ∈ D.M.edges := fun L h ↦ by
    obtain ⟨_, _, hLP⟩ := Finset.mem_biUnion.mp h
    rw [D.M_edges]
    exact (D.mem_loops_iff.mp (D.mem_nonIsoLoops_iff.mp (Finset.mem_filter.mp hLP).1).1).1
  have hL_ne_Z : ∀ L ∈ D.bundleLoops {a, b}, ∀ P ∈ D.bundle {a, b}, L ≠ P := by
    intro L hL P hP heq; subst heq
    obtain ⟨_, _, hLP⟩ := Finset.mem_biUnion.mp hL
    exact Finset.disjoint_left.mp D.disjoint_cStar_loops (D.mem_bundle_iff.mp hP).1
      (D.mem_nonIsoLoops_iff.mp (Finset.mem_filter.mp hLP).1).1
  have hLa_ne_Lb : La ≠ Lb := fun h ↦ by
    simp only [La, Lb, List.cons.injEq] at h; exact hab h.1.1
  have hZab_info : ∀ Q ∈ Zab,
      Q ∈ D.bundle {a, b} ∧ trailVertex D.a₀ Q 0 = [a, b] ∧
        D.M.src Q = a ∧ D.M.tgt Q = b ∧ Q ∈ D.M.edges := fun Q hQ ↦ by
    obtain ⟨hQb, hQr⟩ := Finset.mem_filter.mp hQ
    refine ⟨hQb, hQr, ?_, ?_, by
      rw [D.M_edges]; exact (D.mem_cStar_iff.mp (D.mem_bundle_iff.mp hQb).1).1⟩
    all_goals
      rcases hcard2.2 Q hQb with ⟨_, hs, ht⟩ | ⟨hr, _⟩
      · first | exact hs | exact ht
      · exfalso; rw [hQr] at hr; simp only [List.cons.injEq] at hr; exact hab hr.1
  have hZba_info : ∀ Q ∈ Zba,
      Q ∈ D.bundle {a, b} ∧ trailVertex D.a₀ Q 0 = [b, a] ∧
        D.M.src Q = b ∧ D.M.tgt Q = a ∧ Q ∈ D.M.edges := fun Q hQ ↦ by
    obtain ⟨hQb, hQr⟩ := Finset.mem_filter.mp hQ
    refine ⟨hQb, hQr, ?_, ?_, by
      rw [D.M_edges]; exact (D.mem_cStar_iff.mp (D.mem_bundle_iff.mp hQb).1).1⟩
    all_goals
      rcases hcard2.2 Q hQb with ⟨hr, _⟩ | ⟨_, hs, ht⟩
      · exfalso; rw [hQr] at hr; simp only [List.cons.injEq] at hr; exact hab hr.1.symm
      · first | exact hs | exact ht
  by_cases hba_ne : Zba.Nonempty
  · obtain ⟨Qba, hQba_eq⟩ := Finset.card_eq_one.mp
      (le_antisymm hZba_le1 (Finset.card_pos.mpr hba_ne))
    obtain ⟨hQba_b, hQba_r, hQba_s, hQba_t, hQba_M⟩ :=
      hZba_info Qba (hQba_eq ▸ Finset.mem_singleton_self Qba)
    have hT1 := isTrail_with_opt_loops D.M hQba_M hQba_s hQba_t
      (pu := Lb ∈ D.bundleLoops {a, b}) (pv := La ∈ D.bundleLoops {a, b})
      (fun h ↦ ⟨hL_C Lb h, by simp [Lb], by simp [Lb], hL_ne_Z Lb h Qba hQba_b⟩)
      (fun h ↦ ⟨hL_C La h, by simp [La], by simp [La], hL_ne_Z La h Qba hQba_b⟩)
      (fun _ _ ↦ hLa_ne_Lb.symm)
    set T₁ := (if Lb ∈ D.bundleLoops {a, b} then [Lb] else []) ++ [Qba] ++
      (if La ∈ D.bundleLoops {a, b} then [La] else [])
    by_cases hab_ne : Zab.Nonempty
    · obtain ⟨Qab, hQab_eq⟩ := Finset.card_eq_one.mp
        (le_antisymm hZab_le1 (Finset.card_pos.mpr hab_ne))
      obtain ⟨hQab_b, hQab_r, hQab_s, _, hQab_M⟩ :=
        hZab_info Qab (hQab_eq ▸ Finset.mem_singleton_self Qab)
      have hQne : Qba ≠ Qab := fun h ↦ by
        subst h; rw [hQba_r] at hQab_r
        simp only [List.cons.injEq] at hQab_r; exact hab hQab_r.1.symm
      have hdisj : T₁.Disjoint [Qab] := by
        intro x hx1 hx2; rw [List.mem_singleton] at hx2; subst hx2
        rcases (hT1.2.2.2 x).mp hx1 with h1 | ⟨hb, h2⟩ | ⟨ha, h2⟩
        · exact hQne h1.symm
        · exact hL_ne_Z Lb hb x hQab_b h2.symm
        · exact hL_ne_Z La ha x hQab_b h2.symm
      refine ⟨T₁ ++ [Qab],
        D.M.isTrail_append hT1.1 (D.M.isTrail_singleton hQab_M) hdisj hT1.2.2.1
          (D.M.isTrailStart_iff.mpr ⟨Qab, rfl, hQab_s⟩), ?_, ?_⟩
      · ext x
        simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, hT1.2.2.2 x,
          Finset.mem_union, ← hZ_union, hQab_eq, hQba_eq, Finset.mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro ((rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩) | rfl) <;> [exact Or.inl (Or.inr rfl);
            exact Or.inr h; exact Or.inr h; exact Or.inl (Or.inl rfl)]
        · rintro ((rfl | rfl) | hxL)
          · exact Or.inr rfl
          · exact Or.inl (Or.inl rfl)
          · rcases D.bundleLoops_subset hS x hxL with rfl | rfl <;>
              [exact Or.inl (Or.inr (Or.inr ⟨hxL, rfl⟩)); exact Or.inl (Or.inr (Or.inl ⟨hxL, rfl⟩))]
      · intro Q hQeq _; exfalso
        have h1 : Qab = Q := Finset.mem_singleton.mp (hQeq ▸ hQab_b)
        have h2 : Qba = Q := Finset.mem_singleton.mp (hQeq ▸ hQba_b)
        exact hQne (h2.trans h1.symm)
    · have hZab_empty : Zab = ∅ := Finset.not_nonempty_iff_eq_empty.mp hab_ne
      refine ⟨T₁, hT1.1, ?_, fun _ _ _ ↦ ⟨hT1.2.1, hT1.2.2.1⟩⟩
      ext x
      simp only [List.mem_toFinset, hT1.2.2.2 x, Finset.mem_union, ← hZ_union, hZab_empty,
        hQba_eq, Finset.empty_union, Finset.mem_singleton]
      refine ⟨fun h ↦ by rcases h with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> tauto, ?_⟩
      rintro (rfl | hxL)
      · exact Or.inl rfl
      · rcases D.bundleLoops_subset hS x hxL with rfl | rfl <;>
          [exact Or.inr (Or.inr ⟨hxL, rfl⟩); exact Or.inr (Or.inl ⟨hxL, rfl⟩)]
  · have hZba_empty : Zba = ∅ := Finset.not_nonempty_iff_eq_empty.mp hba_ne
    have hab_ne : Zab.Nonempty := by rwa [← hZ_union, hZba_empty, Finset.union_empty] at hne
    obtain ⟨Qab, hQab_eq⟩ := Finset.card_eq_one.mp
      (le_antisymm hZab_le1 (Finset.card_pos.mpr hab_ne))
    obtain ⟨hQab_b, hQab_r, hQab_s, hQab_t, hQab_M⟩ :=
      hZab_info Qab (hQab_eq ▸ Finset.mem_singleton_self Qab)
    have hT2 := isTrail_with_opt_loops D.M hQab_M hQab_s hQab_t
      (pu := La ∈ D.bundleLoops {a, b}) (pv := Lb ∈ D.bundleLoops {a, b})
      (fun h ↦ ⟨hL_C La h, by simp [La], by simp [La], hL_ne_Z La h Qab hQab_b⟩)
      (fun h ↦ ⟨hL_C Lb h, by simp [Lb], by simp [Lb], hL_ne_Z Lb h Qab hQab_b⟩)
      (fun _ _ ↦ hLa_ne_Lb)
    refine ⟨_, hT2.1, ?_, ?_⟩
    · ext x
      simp only [List.mem_toFinset, hT2.2.2.2 x, Finset.mem_union, ← hZ_union, hZba_empty,
        hQab_eq, Finset.union_empty, Finset.mem_singleton]
      refine ⟨fun h ↦ by rcases h with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> tauto, ?_⟩
      rintro (rfl | hxL)
      · exact Or.inl rfl
      · rcases D.bundleLoops_subset hS x hxL with rfl | rfl <;>
          [exact Or.inr (Or.inl ⟨hxL, rfl⟩); exact Or.inr (Or.inr ⟨hxL, rfl⟩)]
    · intro Q hQeq hQr; exfalso
      have h1 : Qab = Q := Finset.mem_singleton.mp (hQeq ▸ hQab_b)
      subst h1; rw [hQab_r] at hQr; simp only [List.cons.injEq] at hQr; exact hab hQr.1

end Budget

end

end Papers.arxiv_2608_20018
