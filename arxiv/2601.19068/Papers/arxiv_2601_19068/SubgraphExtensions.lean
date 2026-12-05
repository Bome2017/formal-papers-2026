module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoliang Tang, Hehui Wu, Junchi Zhang,
   "The linear Turán number of the 3-graph $P_5$", arXiv:2601.19068 (v1),
   https://arxiv.org/abs/2601.19068. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19068.ExtremalGraph

/-!
# Shortest Linear Paths and `4`-Edge Connected Linear Extensions of `P_3`, `C_3`, and `L_{15}`

This module proves pure combinatorial lemmas on linear `3`-uniform hypergraphs used across the
connected-component and subgraph-exclusion arguments:

1. Extracting an ordered linear path sequence (`IsLinearPathSeq`) from vertex reachability in any
   linear `3`-uniform hypergraph by shortcutting a minimum-length edge chain, together with the
   `k ≥ 2` extension from an edge `e₀` to an external reachable vertex `y ∉ e₀`.
2. Classifying every `4`-edge connected linear extension of `P_3` (`loosePath 3 3`) by a new
   intersecting hyperedge `g` into one of the seven `4`-edge linear `3`-graphs `P_4`, `C_4`,
   `L_{14}`, `L_{11}`, `L_{12}`, `L_8`, or `L_{13}`, and deducing that any connected linear
   `3`-graph embedding `P_3` while avoiding all seven extensions is isomorphic to `P_3`.
3. Classifying every `4`-edge linear extension of `C_3` (`looseCycle 3 3`) by a hyperedge `g`
   meeting `C_3` in `1` or `2` vertices into `L_{11}`, `L_{12}`, `L_{14}`, or `L_{15}`, proving
   that `P_3` embeds into `L_{11}`, `L_{12}`, and `L_{14}`, and proving that adding any `1`- or
   `2`-intersecting hyperedge to `L_{15}` produces a copy of `P_3`.

## Main declarations

- `Papers.arxiv_2601_19068.exists_isLinearPathSeq_of_vertReachable`,
  `exists_isLinearPathSeq_from_edge_to_vertex`: shortest reachability chains give ordered linear
  paths.
- `Papers.arxiv_2601_19068.embeds_of_p3_add_edge`,
  `isIso_loosePath_three_of_embeds_of_no_extensions`: classification of `4`-edge linear extensions
  of `P_3` and characterization of `P_3`-components avoiding those extensions.
- `Papers.arxiv_2601_19068.embeds_of_c3_add_edge`, `embeds_loosePath_three_graphL11`,
  `embeds_loosePath_three_graphL12`, `embeds_loosePath_three_graphL14`,
  `embeds_loosePath_three_or_graphL15_of_c3_add_edge`,
  `embeds_loosePath_three_of_graphL15_add_edge`: `4`-edge extensions of `C_3` and `5`-edge
  extensions of `L_{15}`.

## Source correspondence

- `main.tex` (`arXiv:2601.19068v1`):
  - Line 704 (`\label{4P2}` proof): `exists_isLinearPathSeq_of_vertReachable`,
    `exists_isLinearPathSeq_from_edge_to_vertex`.
  - Lines 707–711: `embeds_of_p3_add_edge`,
    `isIso_loosePath_three_of_embeds_of_no_extensions`.
  - Lines 1185, 1306: `embeds_of_c3_add_edge`, `embeds_loosePath_three_graphL11`,
    `embeds_loosePath_three_graphL12`, `embeds_loosePath_three_graphL14`,
    `embeds_loosePath_three_or_graphL15_of_c3_add_edge`,
    `embeds_loosePath_three_of_graphL15_add_edge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_19068

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Shortest Reachability Walks Yield Ordered Linear Paths -/

section ShortestLinearPaths

private def HasEdgeChain {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (x y : V) (k : ℕ) : Prop :=
  ∃ (hk : 1 ≤ k) (E : Fin k → Finset V),
    (∀ i : Fin k, E i ∈ H.edges) ∧
    x ∈ E ⟨0, by omega⟩ ∧
    y ∈ E ⟨k - 1, by omega⟩ ∧
    ∀ i : Fin (k - 1), (E ⟨i.1, by omega⟩ ∩ E ⟨i.1 + 1, by omega⟩).Nonempty

private lemma exists_hasEdgeChain_of_reflTransGen {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {x y : V}
    (hrel : Relation.ReflTransGen H.toHypergraph.Adj x y) (hxy : x ≠ y) :
    ∃ k : ℕ, HasEdgeChain H x y k := by
  induction hrel with
  | refl => exact (hxy rfl).elim
  | @tail u z _ hadj ih =>
    rcases hadj with ⟨s, hs, hu, hz⟩
    rw [toHypergraph_edgeSet] at hs
    rcases hs with ⟨e, he, rfl⟩
    by_cases hxu : x = u
    · subst hxu
      exact ⟨1, le_rfl, fun _ ↦ e, fun _ ↦ he, hu, hz, fun i ↦ Fin.elim0 i⟩
    · obtain ⟨k, hk1, E, hEmem, hx0, hu_last, hEadj⟩ := ih hxu
      let E' : Fin (k + 1) → Finset V := fun i ↦ if h : i.1 < k then E ⟨i.1, h⟩ else e
      refine ⟨k + 1, by omega, E', fun i ↦ ?_, ?_, ?_, fun i ↦ ?_⟩
      · dsimp only [E']; split_ifs with h
        · exact hEmem ⟨i.1, h⟩
        · exact he
      · have h0 : (0 : ℕ) < k := by omega
        simpa [E', h0] using hx0
      · have hk_not : ¬ (k + 1 - 1 < k) := by omega
        simpa [E', hk_not] using hz
      · dsimp only [E']
        by_cases hi : i.1 + 1 < k
        · have hi0 : i.1 < k := by omega
          simp only [hi0, hi, ↓reduceDIte]
          exact hEadj ⟨i.1, by omega⟩
        · have hi0 : i.1 < k := by omega
          simp only [hi0, hi, ↓reduceDIte]
          have hidx : (⟨i.1, hi0⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]
          exact ⟨u, mem_inter.mpr ⟨hu_last, hu⟩⟩

private lemma chain_disjoint_of_min {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {x y : V} {k : ℕ} (_hk1 : 1 ≤ k) {E : Fin k → Finset V}
    (hEmem : ∀ i, E i ∈ H.edges) (hx0 : x ∈ E ⟨0, by omega⟩)
    (hy_last : y ∈ E ⟨k - 1, by omega⟩)
    (hEadj : ∀ i : Fin (k - 1), (E ⟨i.1, by omega⟩ ∩ E ⟨i.1 + 1, by omega⟩).Nonempty)
    (hmin : ∀ m < k, ¬ HasEdgeChain H x y m)
    {i j : Fin k} (hij : i.1 + 2 ≤ j.1) :
    Disjoint (E i) (E j) := by
  rw [disjoint_iff_inter_eq_empty]
  by_contra hne
  obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr hne
  rcases mem_inter.mp hz with ⟨hzi, hzj⟩
  let m : ℕ := i.1 + 1 + (k - j.1)
  have hm_lt : m < k := by have := j.2; omega
  have hm1 : 1 ≤ m := by omega
  let E' : Fin m → Finset V := fun t ↦
    if _ : t.1 ≤ i.1 then E ⟨t.1, by omega⟩
    else E ⟨j.1 + (t.1 - (i.1 + 1)), by omega⟩
  refine hmin m hm_lt ⟨hm1, E', fun t ↦ ?_, ?_, ?_, fun t ↦ ?_⟩
  · dsimp only [E']; split_ifs <;> exact hEmem _
  · have h0 : (0 : ℕ) ≤ i.1 := Nat.zero_le i.1
    simpa [E', h0] using hx0
  · dsimp only [E']
    have hnot : ¬ (m - 1 ≤ i.1) := by have := j.2; omega
    simp only [hnot, ↓reduceDIte]
    have hidx : (⟨j.1 + (m - 1 - (i.1 + 1)), by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
      Fin.ext (by have := j.2; dsimp [m]; omega)
    rwa [hidx]
  · dsimp only [E']
    by_cases ht1 : t.1 + 1 ≤ i.1
    · have ht0 : t.1 ≤ i.1 := by omega
      simp only [ht0, ht1, ↓reduceDIte]
      exact hEadj ⟨t.1, by omega⟩
    · by_cases ht0 : t.1 ≤ i.1
      · simp only [ht0, ht1, ↓reduceDIte]
        have hi_eq : (⟨t.1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
        have hj_eq : (⟨j.1 + (t.1 + 1 - (i.1 + 1)), by omega⟩ : Fin k) = j :=
          Fin.ext (by dsimp; omega)
        rw [hi_eq, hj_eq]
        exact ⟨z, mem_inter.mpr ⟨hzi, hzj⟩⟩
      · simp only [ht0, ht1, ↓reduceDIte]
        have hidx : (⟨j.1 + (t.1 + 1 - (i.1 + 1)), by omega⟩ : Fin k) =
            ⟨j.1 + (t.1 - (i.1 + 1)) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
        exact hEadj ⟨j.1 + (t.1 - (i.1 + 1)), by omega⟩

private lemma chain_ne_succ_of_min {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {x y : V} {k : ℕ} (_hk1 : 1 ≤ k) {E : Fin k → Finset V}
    (hEmem : ∀ i, E i ∈ H.edges) (hx0 : x ∈ E ⟨0, by omega⟩)
    (hy_last : y ∈ E ⟨k - 1, by omega⟩)
    (hEadj : ∀ i : Fin (k - 1), (E ⟨i.1, by omega⟩ ∩ E ⟨i.1 + 1, by omega⟩).Nonempty)
    (hmin : ∀ m < k, ¬ HasEdgeChain H x y m)
    (t : Fin (k - 1)) :
    E ⟨t.1, by omega⟩ ≠ E ⟨t.1 + 1, by omega⟩ := by
  intro heq
  have hk2 : 2 ≤ k := by have := t.2; omega
  let E' : Fin (k - 1) → Finset V := fun s ↦
    if s.1 ≤ t.1 then E ⟨s.1, by omega⟩ else E ⟨s.1 + 1, by omega⟩
  refine hmin (k - 1) (by omega) ⟨by omega, E', fun s ↦ ?_, ?_, ?_, fun s ↦ ?_⟩
  · dsimp only [E']; split_ifs <;> exact hEmem _
  · dsimp only [E']
    have h0 : (0 : ℕ) ≤ t.1 := Nat.zero_le _
    simp only [h0, ↓reduceIte]
    exact hx0
  · dsimp only [E']
    split_ifs with hlast
    · have hs_eq : (⟨k - 1 - 1, by omega⟩ : Fin k) = ⟨t.1, by omega⟩ :=
        Fin.ext (by have := t.2; dsimp; omega)
      have ht1_eq : (⟨t.1 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
        Fin.ext (by have := t.2; dsimp; omega)
      rw [hs_eq, heq, ht1_eq]
      exact hy_last
    · have hs_eq : (⟨k - 1 - 1 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hs_eq]
  · dsimp only [E']
    by_cases hs1 : s.1 + 1 ≤ t.1
    · have hs0 : s.1 ≤ t.1 := by omega
      simp only [hs0, hs1, ↓reduceIte]
      exact hEadj ⟨s.1, by omega⟩
    · by_cases hs0 : s.1 ≤ t.1
      · simp only [hs0, hs1, ↓reduceIte]
        have h1 : (⟨s.1, by omega⟩ : Fin k) = ⟨t.1, by omega⟩ := Fin.ext (by dsimp; omega)
        have h2 : (⟨s.1 + 1 + 1, by omega⟩ : Fin k) = ⟨t.1 + 1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h1, heq, h2]
        exact hEadj ⟨t.1 + 1, by omega⟩
      · simp only [hs0, hs1, ↓reduceIte]
        exact hEadj ⟨s.1 + 1, by omega⟩

private lemma chain_notMem_one_of_min {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {x y : V} {k : ℕ} (hk2 : 2 ≤ k) {E : Fin k → Finset V}
    (hEmem : ∀ i, E i ∈ H.edges) (hy_last : y ∈ E ⟨k - 1, by omega⟩)
    (hEadj : ∀ i : Fin (k - 1), (E ⟨i.1, by omega⟩ ∩ E ⟨i.1 + 1, by omega⟩).Nonempty)
    (hmin : ∀ m < k, ¬ HasEdgeChain H x y m) :
    x ∉ E ⟨1, by omega⟩ := by
  intro hx1
  refine hmin (k - 1) (by omega)
    ⟨by omega, fun s ↦ E ⟨s.1 + 1, by omega⟩, fun s ↦ hEmem _, hx1, ?_,
      fun s ↦ hEadj ⟨s.1 + 1, by omega⟩⟩
  dsimp only
  have hidx : (⟨k - 1 - 1 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rwa [hidx]

private lemma chain_notMem_penult_of_min {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {x y : V} {k : ℕ} (hk2 : 2 ≤ k) {E : Fin k → Finset V}
    (hEmem : ∀ i, E i ∈ H.edges) (hx0 : x ∈ E ⟨0, by omega⟩)
    (hEadj : ∀ i : Fin (k - 1), (E ⟨i.1, by omega⟩ ∩ E ⟨i.1 + 1, by omega⟩).Nonempty)
    (hmin : ∀ m < k, ¬ HasEdgeChain H x y m) :
    y ∉ E ⟨k - 2, by omega⟩ := by
  intro hy2
  refine hmin (k - 1) (by omega)
    ⟨by omega, fun s ↦ E ⟨s.1, by omega⟩, fun s ↦ hEmem _, hx0, ?_,
      fun s ↦ hEadj ⟨s.1, by omega⟩⟩
  dsimp only
  have hidx : (⟨k - 1 - 1, by omega⟩ : Fin k) = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
  rwa [hidx]

/-- In any linear `3`-uniform hypergraph `H`, if `x ≠ y` and `y` is vertex-reachable from `x`,
then there exists an ordered linear path sequence of length `k ≥ 1` in `H` from `x` to `y`. -/
theorem exists_isLinearPathSeq_of_vertReachable {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hlin : H.IsLinear) {x y : V} (hxy : x ≠ y)
    (hreach : H.toHypergraph.VertReachable x y) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ w : Fin (2 * k + 1) → V,
      IsLinearPathSeq H k w ∧ w ⟨0, by omega⟩ = x ∧ w ⟨2 * k, by omega⟩ = y := by
  classical
  have hex : ∃ k : ℕ, HasEdgeChain H x y k :=
    exists_hasEdgeChain_of_reflTransGen (Hypergraph.vertReachable_def _ _ _ |>.mp hreach).2.2 hxy
  obtain ⟨k, hk, hmin⟩ : ∃ k : ℕ, HasEdgeChain H x y k ∧ ∀ m < k, ¬ HasEdgeChain H x y m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩
  obtain ⟨hk1, E, hEmem, hx0, hy_last, hEadj⟩ := hk
  have hdisj : ∀ {i j : Fin k}, i.1 + 2 ≤ j.1 → Disjoint (E i) (E j) := fun hij ↦
    chain_disjoint_of_min hk1 hEmem hx0 hy_last hEadj hmin hij
  have hne_succ : ∀ t : Fin (k - 1), E ⟨t.1, by omega⟩ ≠ E ⟨t.1 + 1, by omega⟩ :=
    chain_ne_succ_of_min hk1 hEmem hx0 hy_last hEadj hmin
  let v : Fin (k + 1) → V := fun i ↦
    if _ : i.1 = 0 then x
    else if _ : i.1 = k then y
    else (hEadj ⟨i.1 - 1, by omega⟩).choose
  have hv0 : v ⟨0, by omega⟩ = x := by simp [v]
  have hvk : v ⟨k, by omega⟩ = y := by
    have hk_ne : k ≠ 0 := by omega
    simp [v, hk_ne]
  have hv_mid : ∀ {i : Fin (k + 1)} (h0 : i.1 ≠ 0) (hk_ne : i.1 ≠ k),
      v i ∈ E ⟨i.1 - 1, by omega⟩ ∧ v i ∈ E ⟨i.1, by omega⟩ := fun {i} h0 hk_ne ↦ by
    let z : V := (hEadj ⟨i.1 - 1, by omega⟩).choose
    have hv_def : v i = z := by
      dsimp only [v, z]
      simp only [h0, hk_ne, ↓reduceDIte]
    have hmem : z ∈ E ⟨i.1 - 1, by omega⟩ ∧ z ∈ E ⟨i.1 - 1 + 1, by omega⟩ :=
      mem_inter.mp (hEadj ⟨i.1 - 1, by omega⟩).choose_spec
    have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin k) = ⟨i.1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at hmem
    rwa [hv_def]
  have hv_left : ∀ j : Fin k, v ⟨j.1, by omega⟩ ∈ E j := fun j ↦ by
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      have hv_eq : (⟨j.1, by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hv_eq, hv0, hj_eq]; exact hx0
    · exact (hv_mid (i := ⟨j.1, by omega⟩) hj0 (by have := j.2; dsimp; omega)).2
  have hv_right : ∀ j : Fin k, v ⟨j.1 + 1, by omega⟩ ∈ E j := fun j ↦ by
    by_cases hjk : j.1 + 1 = k
    · have hj_eq : j = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hv_eq : (⟨j.1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext hjk
      rw [hv_eq, hvk, hj_eq]; exact hy_last
    · have hm := (hv_mid (i := ⟨j.1 + 1, by omega⟩) (by dsimp; omega) hjk).1
      simpa using hm
  have hv_ne : ∀ j : Fin k, v ⟨j.1, by omega⟩ ≠ v ⟨j.1 + 1, by omega⟩ := fun j heq ↦ by
    by_cases hj0 : j.1 = 0
    · by_cases hjk : k = 1
      · have h0 : (⟨j.1, by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ := Fin.ext hj0
        have h1 : (⟨j.1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h0, h1, hv0, hvk] at heq
        exact hxy heq
      · have hk2 : 2 ≤ k := by omega
        have h0 : (⟨j.1, by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ := Fin.ext hj0
        have h1_in : v ⟨j.1 + 1, by omega⟩ ∈ E ⟨1, by omega⟩ := by
          have := hv_left ⟨1, by omega⟩
          simpa [hj0] using this
        rw [← heq, h0, hv0] at h1_in
        exact chain_notMem_one_of_min hk2 hEmem hy_last hEadj hmin h1_in
    · by_cases hjk : j.1 + 1 = k
      · have hk2 : 2 ≤ k := by omega
        have h1 : (⟨j.1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext hjk
        have hprev : v ⟨j.1, by omega⟩ ∈ E ⟨k - 2, by omega⟩ := by
          have hm := (hv_mid (i := ⟨j.1, by omega⟩) hj0 (by dsimp; omega)).1
          have hidx : (⟨j.1 - 1, by omega⟩ : Fin k) = ⟨k - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hidx] at hm
        rw [heq, h1, hvk] at hprev
        exact chain_notMem_penult_of_min hk2 hEmem hx0 hEadj hmin hprev
      · have hm1 := (hv_mid (i := ⟨j.1, by omega⟩) hj0 (by dsimp; omega)).1
        have hm2 := hv_left ⟨j.1 + 1, by omega⟩
        rw [heq] at hm1
        exact disjoint_left.mp (hdisj (by dsimp; omega)) hm1 hm2
  have hv_mem_iff : ∀ (i : Fin (k + 1)) (t : Fin k),
      v i ∈ E t ↔ t.1 = i.1 ∨ t.1 + 1 = i.1 := fun i t ↦ by
    refine ⟨fun hvt ↦ ?_, fun hor ↦ ?_⟩
    · by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hne1, hne2⟩
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, hv0] at hvt
        by_cases ht1 : t.1 = 1
        · have hk2 : 2 ≤ k := by have := t.2; omega
          have ht_eq : t = ⟨1, by omega⟩ := Fin.ext ht1
          rw [ht_eq] at hvt
          exact chain_notMem_one_of_min hk2 hEmem hy_last hEadj hmin hvt
        · exact disjoint_left.mp (hdisj (i := ⟨0, by omega⟩) (j := t) (by dsimp; omega)) hx0 hvt
      · by_cases hik : i.1 = k
        · have hi_eq : i = ⟨k, by omega⟩ := Fin.ext hik
          rw [hi_eq, hvk] at hvt
          by_cases htk2 : t.1 = k - 2
          · have hk2 : 2 ≤ k := by omega
            have ht_eq : t = ⟨k - 2, by omega⟩ := Fin.ext htk2
            rw [ht_eq] at hvt
            exact chain_notMem_penult_of_min hk2 hEmem hx0 hEadj hmin hvt
          · exact disjoint_left.mp
              (hdisj (i := t) (j := ⟨k - 1, by omega⟩) (by have := t.2; dsimp; omega)) hvt hy_last
        · rcases hv_mid hi0 hik with ⟨hleft, hright⟩
          by_cases hlt : t.1 < i.1
          · exact disjoint_left.mp
              (hdisj (i := t) (j := ⟨i.1, by omega⟩) (by dsimp; omega)) hvt hright
          · exact disjoint_left.mp
              (hdisj (i := ⟨i.1 - 1, by omega⟩) (j := t) (by dsimp; omega)) hleft hvt
    · rcases hor with h1 | h2
      · have hi_eq : i = ⟨t.1, by omega⟩ := Fin.ext h1.symm
        rw [hi_eq]; exact hv_left t
      · have hi_eq : i = ⟨t.1 + 1, by omega⟩ := Fin.ext h2.symm
        rw [hi_eq]; exact hv_right t
  have hsdiff_card : ∀ j : Fin k,
      #(E j \ {v ⟨j.1, by omega⟩, v ⟨j.1 + 1, by omega⟩}) = 1 := fun j ↦ by
    have hsub : ({v ⟨j.1, by omega⟩, v ⟨j.1 + 1, by omega⟩} : Finset V) ⊆ E j := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu'
      · exact hv_left j
      · rw [mem_singleton.mp hu']; exact hv_right j
    rw [card_sdiff_of_subset hsub, H.edge_card (E j) (hEmem j), card_pair (hv_ne j)]
  let m : Fin k → V := fun j ↦ (card_pos.mp (by rw [hsdiff_card j]; decide)).choose
  have hm_spec : ∀ j : Fin k,
      m j ∈ E j ∧ m j ≠ v ⟨j.1, by omega⟩ ∧ m j ≠ v ⟨j.1 + 1, by omega⟩ := fun j ↦ by
    have hmem : m j ∈ E j \ {v ⟨j.1, by omega⟩, v ⟨j.1 + 1, by omega⟩} :=
      (card_pos.mp (by rw [hsdiff_card j]; decide)).choose_spec
    rcases mem_sdiff.mp hmem with ⟨hmE, hm_not⟩
    refine ⟨hmE, fun h ↦ hm_not (h ▸ mem_insert_self _ _),
      fun h ↦ hm_not (h ▸ mem_insert_of_mem (mem_singleton_self _))⟩
  have hE_eq : ∀ j : Fin k,
      E j = {v ⟨j.1, by omega⟩, m j, v ⟨j.1 + 1, by omega⟩} := fun j ↦ by
    rcases hm_spec j with ⟨hmE, hmv0, hmv1⟩
    have hsub : ({v ⟨j.1, by omega⟩, m j, v ⟨j.1 + 1, by omega⟩} : Finset V) ⊆ E j := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact hv_left j
      · exact hmE
      · exact hv_right j
    have hcard3 : #({v ⟨j.1, by omega⟩, m j, v ⟨j.1 + 1, by omega⟩} : Finset V) = 3 := by
      rw [card_insert_of_notMem (by simp [hmv0.symm, hv_ne j]), card_pair hmv1]
    exact (eq_of_subset_of_card_le hsub (by rw [H.edge_card (E j) (hEmem j), hcard3])).symm
  have hm_mem_iff : ∀ (j t : Fin k), m j ∈ E t ↔ t = j := fun j t ↦ by
    refine ⟨fun hmt ↦ ?_, fun htj ↦ htj ▸ (hm_spec j).1⟩
    by_contra hne
    rcases hm_spec j with ⟨hmj, hmj0, hmj1⟩
    by_cases hlt2 : t.1 + 2 ≤ j.1
    · exact disjoint_left.mp (hdisj hlt2) hmt hmj
    · by_cases hgt2 : j.1 + 2 ≤ t.1
      · exact disjoint_left.mp (hdisj hgt2) hmj hmt
      · by_cases hpred : t.1 + 1 = j.1
        · have hv_in_t : v ⟨j.1, by omega⟩ ∈ E t := by
            have := hv_right t
            simpa [hpred] using this
          have heq := hlin.eq_of_pair_subset (hEmem t) (hEmem j) hmj0
            hmt hv_in_t hmj (hv_left j)
          have ht_eq : (⟨t.1, by omega⟩ : Fin k) = t := Fin.ext rfl
          have hj_eq : (⟨t.1 + 1, by omega⟩ : Fin k) = j := Fin.ext hpred
          exact hne_succ ⟨t.1, by omega⟩ (by rw [ht_eq, hj_eq]; exact heq)
        · have hsucc : j.1 + 1 = t.1 := by
            have : t.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
            omega
          have hv_in_t : v ⟨j.1 + 1, by omega⟩ ∈ E t := by
            have := hv_left t
            simpa [hsucc] using this
          have heq := hlin.eq_of_pair_subset (hEmem j) (hEmem t) hmj1
            hmj (hv_right j) hmt hv_in_t
          have hj_eq : (⟨j.1, by omega⟩ : Fin k) = j := Fin.ext rfl
          have ht_eq : (⟨j.1 + 1, by omega⟩ : Fin k) = t := Fin.ext hsucc
          exact hne_succ ⟨j.1, by omega⟩ (by rw [hj_eq, ht_eq]; exact heq)
  let w : Fin (2 * k + 1) → V := fun r ↦
    if _ : r.1 % 2 = 0 then v ⟨r.1 / 2, by omega⟩ else m ⟨r.1 / 2, by omega⟩
  have hw_even : ∀ i : Fin (k + 1), w ⟨2 * i.1, by omega⟩ = v i := fun i ↦ by
    dsimp only [w]
    have hmod : (2 * i.1) % 2 = 0 := by omega
    simp only [hmod, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  have hw_odd : ∀ j : Fin k, w ⟨2 * j.1 + 1, by omega⟩ = m j := fun j ↦ by
    dsimp only [w]
    have hmod : ¬ ((2 * j.1 + 1) % 2 = 0) := by omega
    simp only [hmod, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  have hw_mem_iff : ∀ (r : Fin (2 * k + 1)) (t : Fin k),
      w r ∈ E t ↔ 2 * t.1 ≤ r.1 ∧ r.1 ≤ 2 * t.1 + 2 := fun r t ↦ by
    by_cases hr : r.1 % 2 = 0
    · have hreq : (⟨2 * (r.1 / 2), by omega⟩ : Fin (2 * k + 1)) = r :=
        Fin.ext (by dsimp; omega)
      rw [← hreq, hw_even ⟨r.1 / 2, by omega⟩, hv_mem_iff]; dsimp; omega
    · have hreq : (⟨2 * (r.1 / 2) + 1, by omega⟩ : Fin (2 * k + 1)) = r :=
        Fin.ext (by dsimp; omega)
      rw [← hreq, hw_odd ⟨r.1 / 2, by omega⟩, hm_mem_iff, Fin.ext_iff]; dsimp; omega
  have hwinj : Function.Injective w := fun r₁ r₂ hweq ↦ by
    let t : Fin k := ⟨min (r₁.1 / 2) (k - 1), by omega⟩
    have hr₁ : 2 * t.1 ≤ r₁.1 ∧ r₁.1 ≤ 2 * t.1 + 2 := by have := r₁.2; dsimp [t]; omega
    have hr₂ : 2 * t.1 ≤ r₂.1 ∧ r₂.1 ≤ 2 * t.1 + 2 :=
      (hw_mem_iff r₂ t).mp (hweq ▸ (hw_mem_iff r₁ t).mpr hr₁)
    rcases hm_spec t with ⟨_, hmt0, hmt1⟩
    have hvt_ne := hv_ne t
    have hcases : ∀ {r : Fin (2 * k + 1)}, 2 * t.1 ≤ r.1 → r.1 ≤ 2 * t.1 + 2 →
        (r.1 = 2 * t.1 ∧ w r = v ⟨t.1, by omega⟩) ∨
        (r.1 = 2 * t.1 + 1 ∧ w r = m t) ∨
        (r.1 = 2 * t.1 + 2 ∧ w r = v ⟨t.1 + 1, by omega⟩) := fun {r} hlo hhi ↦ by
      rcases (by omega : r.1 = 2 * t.1 ∨ r.1 = 2 * t.1 + 1 ∨ r.1 = 2 * t.1 + 2) with h | h | h
      · exact Or.inl ⟨h, (Fin.ext h : r = ⟨2 * t.1, by omega⟩) ▸ hw_even ⟨t.1, by omega⟩⟩
      · exact Or.inr (Or.inl ⟨h, (Fin.ext h : r = ⟨2 * t.1 + 1, by omega⟩) ▸ hw_odd t⟩)
      · have h2 : r = ⟨2 * (t.1 + 1), by omega⟩ := Fin.ext (by omega)
        exact Or.inr (Or.inr ⟨h, h2 ▸ hw_even ⟨t.1 + 1, by omega⟩⟩)
    rcases hcases hr₁.1 hr₁.2 with ⟨h1, hw1⟩ | ⟨h1, hw1⟩ | ⟨h1, hw1⟩ <;>
      rcases hcases hr₂.1 hr₂.2 with ⟨h2, hw2⟩ | ⟨h2, hw2⟩ | ⟨h2, hw2⟩ <;>
      rw [hw1, hw2] at hweq
    all_goals first
      | exact Fin.ext (h1.trans h2.symm)
      | exact (hmt0 hweq).elim
      | exact (hmt0 hweq.symm).elim
      | exact (hmt1 hweq).elim
      | exact (hmt1 hweq.symm).elim
      | exact (hvt_ne hweq).elim
      | exact (hvt_ne hweq.symm).elim
  have hw_seq : IsLinearPathSeq H k w := by
    rw [isLinearPathSeq_def]
    refine ⟨hwinj, fun j ↦ ?_⟩
    have h2j2 : (⟨2 * j.1 + 2, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * (j.1 + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hw_even ⟨j.1, by omega⟩, hw_odd j, h2j2, hw_even ⟨j.1 + 1, by omega⟩, ← hE_eq j]
    exact hEmem j
  have hw0_eq : w ⟨0, by omega⟩ = x := by
    simpa using (hw_even ⟨0, by omega⟩).trans hv0
  have hwk_eq : w ⟨2 * k, by omega⟩ = y := by
    simpa using (hw_even ⟨k, by omega⟩).trans hvk
  exact ⟨k, hk1, w, hw_seq, hw0_eq, hwk_eq⟩

/-- In a linear `3`-uniform hypergraph `H`, if `e₀ ∈ H.edges`, `y ∉ e₀`, and some `x ∈ e₀` reaches
`y`, then there exists an ordered linear path sequence of length `k ≥ 2` in `H` ending at `y`. -/
theorem exists_isLinearPathSeq_from_edge_to_vertex {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hlin : H.IsLinear) {e₀ : Finset V} (he₀ : e₀ ∈ H.edges)
    {y : V} (hy_not : y ∉ e₀) (hreach : ∃ x ∈ e₀, H.toHypergraph.VertReachable x y) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ w : Fin (2 * k + 1) → V,
      IsLinearPathSeq H k w ∧ w ⟨2 * k, by omega⟩ = y := by
  obtain ⟨x, hxe₀, hxy_reach⟩ := hreach
  have hxy : x ≠ y := fun h ↦ hy_not (h ▸ hxe₀)
  obtain ⟨k, hk1, w, hw, hw0, hwk⟩ :=
    exists_isLinearPathSeq_of_vertReachable hlin hxy hxy_reach
  by_cases hk2 : 2 ≤ k
  · exact ⟨k, hk2, w, hw, hwk⟩
  · have hkeq : k = 1 := by omega
    subst hkeq
    rcases isLinearPathSeq_def H 1 w ▸ hw with ⟨hwinj, hwedge⟩
    have he₁ : ({w 0, w 1, w 2} : Finset V) ∈ H.edges := hwedge 0
    have hw0_eq : w 0 = x := hw0
    have hw2_eq : w 2 = y := hwk
    have he₀_ne : e₀ ≠ {w 0, w 1, w 2} := fun h ↦
      hy_not (h ▸ hw2_eq ▸ by simp)
    have hcard_sdiff : #(e₀ \ {x}) = 2 := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hxe₀), H.edge_card e₀ he₀, card_singleton]
    obtain ⟨a, b, hab, hsdiff⟩ := card_eq_two.mp hcard_sdiff
    have ha_mem : a ∈ e₀ \ {x} := hsdiff ▸ mem_insert_self a {b}
    have hb_mem : b ∈ e₀ \ {x} := hsdiff ▸ mem_insert_of_mem (mem_singleton_self b)
    rcases mem_sdiff.mp ha_mem with ⟨hae₀, hax⟩
    rcases mem_sdiff.mp hb_mem with ⟨hbe₀, hbx⟩
    have hax' : a ≠ x := mem_singleton.not.mp hax
    have hbx' : b ≠ x := mem_singleton.not.mp hbx
    have he₀_eq : ({a, b, x} : Finset V) = e₀ := by
      have hsub : ({a, b, x} : Finset V) ⊆ e₀ := by
        intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      have hc3 : #({a, b, x} : Finset V) = 3 := by
        rw [card_insert_of_notMem (by simp [hab, hax']), card_pair hbx']
      exact eq_of_subset_of_card_le hsub (by rw [H.edge_card e₀ he₀, hc3])
    have ha_not_e₁ : a ∉ ({w 0, w 1, w 2} : Finset V) := fun ha₁ ↦
      he₀_ne (hlin.eq_of_pair_subset he₀ he₁ hax' hae₀ hxe₀ ha₁ (by simp [hw0_eq]))
    have hb_not_e₁ : b ∉ ({w 0, w 1, w 2} : Finset V) := fun hb₁ ↦
      he₀_ne (hlin.eq_of_pair_subset he₀ he₁ hbx' hbe₀ hxe₀ hb₁ (by simp [hw0_eq]))
    let w' : Fin 5 → V := ![a, b, w 0, w 1, w 2]
    have hw01 : w 0 ≠ w 1 := hwinj.ne (by decide)
    have hw02 : w 0 ≠ w 2 := hwinj.ne (by decide)
    have hw12 : w 1 ≠ w 2 := hwinj.ne (by decide)
    have hw'_inj : Function.Injective w' := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [w']
    have hw'_seq : IsLinearPathSeq H 2 w' := by
      rw [isLinearPathSeq_def]
      refine ⟨hw'_inj, fun j ↦ ?_⟩
      fin_cases j
      · change ({a, b, w 0} : Finset V) ∈ H.edges
        rwa [hw0_eq, he₀_eq]
      · exact he₁
    exact ⟨2, le_rfl, w', hw'_seq, hw2_eq⟩

end ShortestLinearPaths

/-! ### 2. Finite-Model Helpers for `4`-Edge Hypergraph Extensions -/

section ExtensionHelpers

private lemma loosePathEdge_three_eq {k : ℕ} (j : Fin k) :
    loosePathEdge 3 k j =
      {⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩, ⟨2 * j.1 + 2, by omega⟩} := by
  ext v
  simp only [mem_loosePathEdge_iff, mem_insert, mem_singleton, Fin.ext_iff]
  omega

private def listP3 : List (Finset (Fin 7)) :=
  [{0, 1, 2}, {2, 3, 4}, {4, 5, 6}]

private lemma edges_loosePath_three_eq : (loosePath 3 3).edges = listP3.toFinset := by
  ext e
  simp only [mem_edges_loosePath_iff, listP3, List.toFinset_cons, List.toFinset_nil,
    insert_empty_eq, mem_insert, mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩; fin_cases j <;> simp [loosePathEdge_three_eq]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, loosePathEdge_three_eq 0⟩
    · exact ⟨1, loosePathEdge_three_eq 1⟩
    · exact ⟨2, loosePathEdge_three_eq 2⟩

private def listP4 : List (Finset (Fin 9)) :=
  [{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {6, 7, 8}]

private lemma edges_loosePath_four_eq : (loosePath 3 4).edges = listP4.toFinset := by
  ext e
  simp only [mem_edges_loosePath_iff, listP4, List.toFinset_cons, List.toFinset_nil,
    insert_empty_eq, mem_insert, mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩; fin_cases j <;> simp [loosePathEdge_three_eq]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, loosePathEdge_three_eq 0⟩
    · exact ⟨1, loosePathEdge_three_eq 1⟩
    · exact ⟨2, loosePathEdge_three_eq 2⟩
    · exact ⟨3, loosePathEdge_three_eq 3⟩

private def listC3 : List (Finset (Fin 6)) :=
  [{0, 1, 2}, {2, 3, 4}, {0, 4, 5}]

private lemma edges_looseCycle_three_eq : (looseCycle 3 3).edges = listC3.toFinset := by
  rw [edges_looseCycle_three_three]
  decide

private def listC4 : List (Finset (Fin 8)) :=
  [{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {0, 6, 7}]

private lemma overlappingCycleEdge_three_one_four_0 :
    overlappingCycleEdge 3 1 4 0 = ({0, 1, 2} : Finset (Fin 8)) := by
  ext x; rw [mem_overlappingCycleEdge_iff]; fin_cases x <;> decide

private lemma overlappingCycleEdge_three_one_four_1 :
    overlappingCycleEdge 3 1 4 1 = ({2, 3, 4} : Finset (Fin 8)) := by
  ext x; rw [mem_overlappingCycleEdge_iff]; fin_cases x <;> decide

private lemma overlappingCycleEdge_three_one_four_2 :
    overlappingCycleEdge 3 1 4 2 = ({4, 5, 6} : Finset (Fin 8)) := by
  ext x; rw [mem_overlappingCycleEdge_iff]; fin_cases x <;> decide

private lemma overlappingCycleEdge_three_one_four_3 :
    overlappingCycleEdge 3 1 4 3 = ({0, 6, 7} : Finset (Fin 8)) := by
  ext x; rw [mem_overlappingCycleEdge_iff]; fin_cases x <;> decide

private lemma edges_looseCycle_four_eq : (looseCycle 3 4).edges = listC4.toFinset := by
  ext e
  rw [mem_looseCycle_edges_iff]
  simp only [listC4, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    mem_insert, mem_singleton]
  constructor
  · rintro ⟨_, i, hi, rfl⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · simp [overlappingCycleEdge_three_one_four_0]
    · simp [overlappingCycleEdge_three_one_four_1]
    · simp [overlappingCycleEdge_three_one_four_2]
    · simp [overlappingCycleEdge_three_one_four_3]
  · intro h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨by decide, 0, by decide, overlappingCycleEdge_three_one_four_0.symm⟩
    · exact ⟨by decide, 1, by decide, overlappingCycleEdge_three_one_four_1.symm⟩
    · exact ⟨by decide, 2, by decide, overlappingCycleEdge_three_one_four_2.symm⟩
    · exact ⟨by decide, 3, by decide, overlappingCycleEdge_three_one_four_3.symm⟩

private def listGraphL8 : List (Finset (Fin 9)) :=
  [{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {4, 7, 8}]

private lemma edges_graphL8_toFinset : graphL8.edges = listGraphL8.toFinset := by
  rw [edges_graphL8]; simp [listGraphL8]

private def listGraphL11 : List (Finset (Fin 8)) :=
  [{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {0, 6, 7}]

private lemma edges_graphL11_toFinset : graphL11.edges = listGraphL11.toFinset := by
  rw [edges_graphL11]; simp [listGraphL11]

private def listGraphL12 : List (Finset (Fin 8)) :=
  [{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {1, 6, 7}]

private lemma edges_graphL12_toFinset : graphL12.edges = listGraphL12.toFinset := by
  rw [edges_graphL12]; simp [listGraphL12]

private def listGraphL13 : List (Finset (Fin 9)) :=
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {2, 7, 8}]

private lemma edges_graphL13_toFinset : graphL13.edges = listGraphL13.toFinset := by
  rw [edges_graphL13]; simp [listGraphL13]

private def listGraphL14 : List (Finset (Fin 7)) :=
  [{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {0, 3, 6}]

private lemma edges_graphL14_toFinset : graphL14.edges = listGraphL14.toFinset := by
  rw [edges_graphL14]; simp [listGraphL14]

private def listGraphL15 : List (Finset (Fin 7)) :=
  [{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {2, 5, 6}]

private lemma edges_graphL15_toFinset : graphL15.edges = listGraphL15.toFinset := by
  rw [edges_graphL15]; simp [listGraphL15]

private def finInjBool {m k : ℕ} (σ : Fin m → Fin k) : Bool :=
  (List.finRange m).all fun x ↦ (List.finRange m).all fun y ↦ (x == y) || !(σ x == σ y)

private lemma injective_of_finInjBool {m k : ℕ} {σ : Fin m → Fin k}
    (h : finInjBool σ = true) : Function.Injective σ := fun x y hxy ↦ by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h x (List.mem_finRange x))
    y (List.mem_finRange y)
  rcases Bool.or_eq_true_iff.mp h1 with heq | hne
  · exact beq_iff_eq.mp heq
  · simp [hxy] at hne

private def validMap {m k : ℕ} (LF : List (Finset (Fin m))) (L : List (Finset (Fin k)))
    (σ : Fin m → Fin k) : Bool :=
  finInjBool σ && LF.all (fun e ↦ L.any (fun f ↦ decide (e.image σ = f)))

private lemma embeds_induce_of_validMap {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} {S : Finset V} {m k : ℕ}
    {F : UniformHypergraph 3 (Fin m)} {LF : List (Finset (Fin m))}
    (hLF : F.edges = LF.toFinset)
    {ψ : Fin k → V} (hψ_inj : Function.Injective ψ) (hψ_mem : ∀ t : Fin k, ψ t ∈ S)
    {L : List (Finset (Fin k))} (hL : ∀ e ∈ L, e.image ψ ∈ G.edges)
    {σ : Fin m → Fin k} (hvalid : validMap LF L σ = true) :
    F.Embeds (G.induce S) := by
  rcases Bool.and_eq_true_iff.mp hvalid with ⟨hinj, hall⟩
  have hσ_inj : Function.Injective σ := injective_of_finInjBool hinj
  refine embeds_iff.mpr ⟨ψ ∘ σ, isEmbed_iff.mpr ⟨hψ_inj.comp hσ_inj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rw [hLF, List.mem_toFinset] at he
  obtain ⟨f, hfL, hfeq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall e he)
  have himg : e.image (ψ ∘ σ) = f.image ψ := by
    rw [← image_image, of_decide_eq_true hfeq]
  rw [himg, mem_induce_edges_iff]
  refine ⟨hL f hfL, fun v hv ↦ ?_⟩
  rcases mem_image.mp hv with ⟨t, _, rfl⟩
  exact hψ_mem t

private lemma embeds_of_validMap_fin {m k : ℕ}
    {F : UniformHypergraph 3 (Fin m)} {LF : List (Finset (Fin m))} (hLF : F.edges = LF.toFinset)
    {H : UniformHypergraph 3 (Fin k)} {LH : List (Finset (Fin k))} (hLH : H.edges = LH.toFinset)
    {σ : Fin m → Fin k} (hvalid : validMap LF LH σ = true) :
    F.Embeds H := by
  rcases Bool.and_eq_true_iff.mp hvalid with ⟨hinj, hall⟩
  refine embeds_iff.mpr ⟨σ, isEmbed_iff.mpr ⟨injective_of_finInjBool hinj,
    isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rw [hLF, List.mem_toFinset] at he
  obtain ⟨f, hfL, hfeq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall e he)
  rw [of_decide_eq_true hfeq, hLH, List.mem_toFinset]
  exact hfL

private def extOne {V : Type*} {n : ℕ} (f : Fin n → V) (a : V) : Fin (n + 1) → V :=
  fun t ↦ if h : t.1 < n then f ⟨t.1, h⟩ else a

private lemma extOne_castSucc {V : Type*} {n : ℕ} (f : Fin n → V) (a : V) (i : Fin n) :
    extOne f a i.castSucc = f i := by
  simp [extOne, i.2]

private lemma extOne_last {V : Type*} {n : ℕ} (f : Fin n → V) (a : V) :
    extOne f a (Fin.last n) = a := by
  simp [extOne]

private lemma injective_extOne {V : Type*} [DecidableEq V] {n : ℕ} {f : Fin n → V}
    (hf : Function.Injective f) {a : V} (ha : a ∉ univ.image f) :
    Function.Injective (extOne f a) := fun x y hxy ↦ by
  dsimp only [extOne] at hxy
  by_cases hx : x.1 < n <;> by_cases hy : y.1 < n <;> simp only [hx, hy, ↓reduceDIte] at hxy
  · exact Fin.ext (Fin.mk.inj (hf hxy))
  · exact (ha (mem_image.mpr ⟨⟨x.1, hx⟩, mem_univ _, hxy⟩)).elim
  · exact (ha (mem_image.mpr ⟨⟨y.1, hy⟩, mem_univ _, hxy.symm⟩)).elim
  · exact Fin.ext (by omega)

private def extTwo {V : Type*} {n : ℕ} (f : Fin n → V) (a b : V) : Fin (n + 2) → V :=
  fun t ↦ if h : t.1 < n then f ⟨t.1, h⟩ else if t.1 = n then a else b

private lemma extTwo_castAdd {V : Type*} {n : ℕ} (f : Fin n → V) (a b : V) (i : Fin n) :
    extTwo f a b (Fin.castAdd 2 i) = f i := by
  simp [extTwo, i.2]

private lemma extTwo_natAdd_zero {V : Type*} {n : ℕ} (f : Fin n → V) (a b : V) :
    extTwo f a b (Fin.natAdd n (0 : Fin 2)) = a := by
  simp [extTwo]

private lemma extTwo_natAdd_one {V : Type*} {n : ℕ} (f : Fin n → V) (a b : V) :
    extTwo f a b (Fin.natAdd n (1 : Fin 2)) = b := by
  have h1 : ¬ (n + 1 < n) := by omega
  simp [extTwo, h1]

private lemma injective_extTwo {V : Type*} [DecidableEq V] {n : ℕ} {f : Fin n → V}
    (hf : Function.Injective f) {a b : V} (ha : a ∉ univ.image f) (hb : b ∉ univ.image f)
    (hab : a ≠ b) :
    Function.Injective (extTwo f a b) := fun x y hxy ↦ by
  dsimp only [extTwo] at hxy
  by_cases hx : x.1 < n <;> by_cases hy : y.1 < n <;> simp only [hx, hy, ↓reduceDIte] at hxy
  · exact Fin.ext (Fin.mk.inj (hf hxy))
  · split_ifs at hxy with hy2
    · exact (ha (mem_image.mpr ⟨⟨x.1, hx⟩, mem_univ _, hxy⟩)).elim
    · exact (hb (mem_image.mpr ⟨⟨x.1, hx⟩, mem_univ _, hxy⟩)).elim
  · split_ifs at hxy with hx2
    · exact (ha (mem_image.mpr ⟨⟨y.1, hy⟩, mem_univ _, hxy.symm⟩)).elim
    · exact (hb (mem_image.mpr ⟨⟨y.1, hy⟩, mem_univ _, hxy.symm⟩)).elim
  · by_cases hx2 : x.1 = n <;> by_cases hy2 : y.1 = n <;>
      simp only [hx2, hy2, ↓reduceIte] at hxy
    · exact Fin.ext (by omega)
    · exact (hab hxy).elim
    · exact (hab hxy.symm).elim
    · exact Fin.ext (by omega)

private def addOneList {n : ℕ} (L₀ : List (Finset (Fin n))) (i j : Fin n) :
    List (Finset (Fin (n + 1))) :=
  {i.castSucc, j.castSucc, Fin.last n} :: L₀.map (fun e ↦ e.image Fin.castSucc)

private def addTwoList {n : ℕ} (L₀ : List (Finset (Fin n))) (i : Fin n) :
    List (Finset (Fin (n + 2))) :=
  {Fin.castAdd 2 i, Fin.natAdd n (0 : Fin 2), Fin.natAdd n (1 : Fin 2)} ::
    L₀.map (fun e ↦ e.image (Fin.castAdd 2))

private lemma embeds_induce_of_extOne {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} {m n : ℕ}
    {F : UniformHypergraph 3 (Fin m)} {LF : List (Finset (Fin m))} (hLF : F.edges = LF.toFinset)
    {f : Fin n → V} (hfinj : Function.Injective f)
    {L₀ : List (Finset (Fin n))} (hL₀ : ∀ e ∈ L₀, e.image f ∈ G.edges)
    {g : Finset V} (hg : g ∈ G.edges) {i j : Fin n} {a : V}
    (ha : a ∉ univ.image f) (hg_eq : g = {f i, f j, a})
    {σ : Fin m → Fin (n + 1)} (hvalid : validMap LF (addOneList L₀ i j) σ = true) :
    F.Embeds (G.induce (univ.image f ∪ g)) := by
  refine embeds_induce_of_validMap hLF (injective_extOne hfinj ha) (fun t ↦ ?_) (fun e he ↦ ?_)
    hvalid
  · dsimp only [extOne]
    split_ifs
    · exact mem_union_left _ (mem_image_of_mem f (mem_univ _))
    · exact mem_union_right _ (hg_eq ▸ by simp)
  · simp only [addOneList, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨e₀, he₀, rfl⟩
    · simp only [image_insert, image_singleton, extOne_castSucc, extOne_last, ← hg_eq]
      exact hg
    · have hcomp : extOne f a ∘ Fin.castSucc = f := funext (extOne_castSucc f a)
      rw [image_image, hcomp]
      exact hL₀ e₀ he₀

private lemma embeds_induce_of_extTwo {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} {m n : ℕ}
    {F : UniformHypergraph 3 (Fin m)} {LF : List (Finset (Fin m))} (hLF : F.edges = LF.toFinset)
    {f : Fin n → V} (hfinj : Function.Injective f)
    {L₀ : List (Finset (Fin n))} (hL₀ : ∀ e ∈ L₀, e.image f ∈ G.edges)
    {g : Finset V} (hg : g ∈ G.edges) {i : Fin n} {a b : V}
    (hab : a ≠ b) (ha : a ∉ univ.image f) (hb : b ∉ univ.image f)
    (hg_eq : g = {f i, a, b})
    {σ : Fin m → Fin (n + 2)} (hvalid : validMap LF (addTwoList L₀ i) σ = true) :
    F.Embeds (G.induce (univ.image f ∪ g)) := by
  refine embeds_induce_of_validMap hLF (injective_extTwo hfinj ha hb hab) (fun t ↦ ?_)
    (fun e he ↦ ?_) hvalid
  · dsimp only [extTwo]
    split_ifs
    · exact mem_union_left _ (mem_image_of_mem f (mem_univ _))
    · exact mem_union_right _ (hg_eq ▸ by simp)
    · exact mem_union_right _ (hg_eq ▸ by simp)
  · simp only [addTwoList, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨e₀, he₀, rfl⟩
    · simp only [image_insert, image_singleton, extTwo_castAdd, extTwo_natAdd_zero,
        extTwo_natAdd_one, ← hg_eq]
      exact hg
    · have hcomp : extTwo f a b ∘ Fin.castAdd 2 = f := funext (extTwo_castAdd f a b)
      rw [image_image, hcomp]
      exact hL₀ e₀ he₀

private lemma eq_inter_union_sdiff {V : Type*} [DecidableEq V] (g s : Finset V) :
    g = (g ∩ s) ∪ (g \ s) := by
  ext z
  simp only [mem_union, mem_inter, mem_sdiff]
  by_cases hz : z ∈ s
  · exact ⟨fun hg ↦ Or.inl ⟨hg, hz⟩, fun h ↦ h.elim And.left And.left⟩
  · exact ⟨fun hg ↦ Or.inr ⟨hg, hz⟩, fun h ↦ h.elim And.left And.left⟩

private lemma decomp_edge_inter_one {V : Type*} [DecidableEq V] {n : ℕ} {f : Fin n → V}
    {g : Finset V} (hg3 : #g = 3) (hc : #(g ∩ univ.image f) = 1) :
    ∃ (i : Fin n) (a b : V),
      a ≠ b ∧ a ∉ univ.image f ∧ b ∉ univ.image f ∧ g = {f i, a, b} := by
  obtain ⟨u, hu⟩ := card_eq_one.mp hc
  have hu_mem : u ∈ g ∩ univ.image f := hu ▸ mem_singleton_self u
  obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_inter.mp hu_mem).2
  have hsdiff_card : #(g \ univ.image f) = 2 := by
    have hadd := card_inter_add_card_sdiff g (univ.image f)
    omega
  obtain ⟨a, b, hab, hsdiff⟩ := card_eq_two.mp hsdiff_card
  have ha_mem : a ∈ g \ univ.image f := hsdiff ▸ mem_insert_self a {b}
  have hb_mem : b ∈ g \ univ.image f := hsdiff ▸ mem_insert_of_mem (mem_singleton_self b)
  refine ⟨i, a, b, hab, (mem_sdiff.mp ha_mem).2, (mem_sdiff.mp hb_mem).2, ?_⟩
  have hpart := eq_inter_union_sdiff g (univ.image f)
  rw [hu, hsdiff] at hpart
  ext z
  rw [hpart]
  simp only [mem_union, mem_insert, mem_singleton]

private lemma decomp_edge_inter_two {V : Type*} [DecidableEq V] {n : ℕ} {f : Fin n → V}
    {g : Finset V} (hg3 : #g = 3) (hc : #(g ∩ univ.image f) = 2) :
    ∃ (i j : Fin n) (a : V),
      i < j ∧ a ∉ univ.image f ∧ g = {f i, f j, a} := by
  obtain ⟨u, v, huv, huv_eq⟩ := card_eq_two.mp hc
  have hu_mem : u ∈ g ∩ univ.image f := huv_eq ▸ mem_insert_self u {v}
  have hv_mem : v ∈ g ∩ univ.image f := huv_eq ▸ mem_insert_of_mem (mem_singleton_self v)
  obtain ⟨i₀, _, rfl⟩ := mem_image.mp (mem_inter.mp hu_mem).2
  obtain ⟨j₀, _, rfl⟩ := mem_image.mp (mem_inter.mp hv_mem).2
  have hij_ne : i₀ ≠ j₀ := fun h ↦ huv (congrArg f h)
  have hsdiff_card : #(g \ univ.image f) = 1 := by
    have hadd := card_inter_add_card_sdiff g (univ.image f)
    omega
  obtain ⟨a, ha_eq⟩ := card_eq_one.mp hsdiff_card
  have ha_mem : a ∈ g \ univ.image f := ha_eq ▸ mem_singleton_self a
  have hpart := eq_inter_union_sdiff g (univ.image f)
  rw [huv_eq, ha_eq] at hpart
  have hg_eq : g = {f i₀, f j₀, a} := by
    ext z; rw [hpart]; simp only [mem_union, mem_insert, mem_singleton]; exact or_assoc
  rcases lt_or_gt_of_ne hij_ne with hlt | hgt
  · exact ⟨i₀, j₀, a, hlt, (mem_sdiff.mp ha_mem).2, hg_eq⟩
  · refine ⟨j₀, i₀, a, hgt, (mem_sdiff.mp ha_mem).2, ?_⟩
    rw [hg_eq]; ext z; simp only [mem_insert, mem_singleton, or_left_comm]

private lemma triple_perm_132 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, c, b} : Finset α) = {a, b, c} := by
  ext x; simp only [mem_insert, mem_singleton]
  exact ⟨fun h ↦ h.elim Or.inl (fun h2 ↦ h2.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)),
    fun h ↦ h.elim Or.inl (fun h2 ↦ h2.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl))⟩

private lemma triple_perm_213 {α : Type*} [DecidableEq α] (a b c : α) :
    ({b, a, c} : Finset α) = {a, b, c} := by
  ext x; simp only [mem_insert, mem_singleton, or_left_comm]

private lemma sort_three_fin {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ i j k : Fin n, i < j ∧ j < k ∧ ({i, j, k} : Finset (Fin n)) = {a, b, c} := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact ⟨a, b, c, h1, h3, rfl⟩
  · exact ⟨a, c, b, h2, h3, triple_perm_132 a b c⟩
  · omega
  · exact ⟨c, a, b, h2, h1, (triple_perm_213 a c b).trans (triple_perm_132 a b c)⟩
  · exact ⟨b, a, c, h1, h2, triple_perm_213 a b c⟩
  · omega
  · exact ⟨b, c, a, h3, h2, (triple_perm_132 b a c).trans (triple_perm_213 a b c)⟩
  · exact ⟨c, b, a, h3, h1,
      (triple_perm_213 b c a).trans ((triple_perm_132 b a c).trans (triple_perm_213 a b c))⟩

private lemma decomp_edge_inter_three {V : Type*} [DecidableEq V] {n : ℕ} {f : Fin n → V}
    (hf : Function.Injective f) {g : Finset V} (hg3 : #g = 3) (hc : #(g ∩ univ.image f) = 3) :
    ∃ (i j k : Fin n), i < j ∧ j < k ∧ g = {f i, f j, f k} := by
  have hsub : g ⊆ univ.image f := by
    have heq := eq_of_subset_of_card_le inter_subset_left (by omega : #g ≤ #(g ∩ univ.image f))
    exact heq ▸ inter_subset_right
  let S : Finset (Fin n) := univ.filter fun t ↦ f t ∈ g
  have hS_img : S.image f = g := by
    ext v
    simp only [S, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨t, hft, hfv⟩ ↦ hfv ▸ hft, fun hv ↦ by
      obtain ⟨t, _, rfl⟩ := mem_image.mp (hsub hv)
      exact ⟨t, hv, rfl⟩⟩
  have hS_card : #S = 3 := by
    rw [← card_image_of_injective S hf, hS_img, hg3]
  obtain ⟨a, b, c, hab, hac, hbc, hS_eq⟩ := card_eq_three.mp hS_card
  obtain ⟨i, j, k, hij, hjk, hijk⟩ := sort_three_fin hab hac hbc
  refine ⟨i, j, k, hij, hjk, ?_⟩
  rw [← hS_img, hS_eq, ← hijk]
  simp [image_insert]

private lemma false_of_two_mem_edge {V : Type*} {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {n : ℕ} {f : Fin n → V} (hf : Function.Injective f)
    {g : Finset V} (hg : g ∈ G.edges) {e₀ : Finset V}
    (he₀ : e₀ ∈ G.edges) (hne_edge : g ≠ e₀)
    {i j : Fin n} (hij : i ≠ j) (hi_g : f i ∈ g) (hj_g : f j ∈ g)
    (hi_e : f i ∈ e₀) (hj_e : f j ∈ e₀) : False :=
  hne_edge (hlin.eq_of_pair_subset hg he₀ (hf.ne hij) hi_g hj_g hi_e hj_e)

private def badPair {n : ℕ} (L₀ : List (Finset (Fin n))) (i j : Fin n) : Bool :=
  !(decide (i < j)) || L₀.any (fun e ↦ decide (i ∈ e ∧ j ∈ e))

private lemma false_of_badPair {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {n : ℕ} {f : Fin n → V} (hf : Function.Injective f)
    {g : Finset V} (hg : g ∈ G.edges) {L₀ : List (Finset (Fin n))}
    (hL₀ : ∀ e ∈ L₀, e.image f ∈ G.edges) (hneL₀ : ∀ e ∈ L₀, g ≠ e.image f)
    {i j : Fin n} (hij : i < j) (hi_g : f i ∈ g) (hj_g : f j ∈ g)
    (hbad : badPair L₀ i j = true) : False := by
  rcases Bool.or_eq_true_iff.mp hbad with hnotlt | hany
  · simp [hij] at hnotlt
  · obtain ⟨e, heL, hmem⟩ := List.any_eq_true.mp hany
    rcases of_decide_eq_true hmem with ⟨hi_e, hj_e⟩
    exact hneL₀ e heL (hlin.eq_of_pair_subset hg (hL₀ e heL) (hf.ne (ne_of_lt hij))
      hi_g hj_g (mem_image_of_mem f hi_e) (mem_image_of_mem f hj_e))

private lemma embeds_of_embeds_induce {r : ℕ} {U V : Type*} [DecidableEq V]
    {F : UniformHypergraph r U} {G : UniformHypergraph r V} {S : Finset V}
    (h : F.Embeds (G.induce S)) : F.Embeds G := by
  obtain ⟨f, hf⟩ := embeds_iff.mp h
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  exact embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦
    (mem_induce_edges_iff.mp (hfhom.image_mem he)).1⟩⟩

end ExtensionHelpers

/-! ### 3. `4`-Edge Connected Linear Extensions of `P_3` -/

section P3Extensions

/-- In any linear `3`-uniform hypergraph `G`, if `w : Fin 7 → V` is a linear path of length `3` and
`g ∈ G.edges` is a distinct hyperedge intersecting `univ.image w`, then
`G.induce (univ.image w ∪ g)` embeds at least one of `loosePath 3 4`, `looseCycle 3 4`,
`graphL14`, `graphL11`, `graphL12`, `graphL8`, or `graphL13`. -/
theorem embeds_of_p3_add_edge {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {w : Fin 7 → V} (hw : IsLinearPathSeq G 3 w)
    {g : Finset V} (hg : g ∈ G.edges)
    (hg_not : g ∉ ({{w 0, w 1, w 2}, {w 2, w 3, w 4}, {w 4, w 5, w 6}} : Finset (Finset V)))
    (hg_inter : (g ∩ univ.image w).Nonempty) :
    (loosePath 3 4).Embeds (G.induce (univ.image w ∪ g)) ∨
      (looseCycle 3 4).Embeds (G.induce (univ.image w ∪ g)) ∨
      graphL14.Embeds (G.induce (univ.image w ∪ g)) ∨
      graphL11.Embeds (G.induce (univ.image w ∪ g)) ∨
      graphL12.Embeds (G.induce (univ.image w ∪ g)) ∨
      graphL8.Embeds (G.induce (univ.image w ∪ g)) ∨
      graphL13.Embeds (G.induce (univ.image w ∪ g)) := by
  rcases isLinearPathSeq_def G 3 w ▸ hw with ⟨hwinj, hwedge⟩
  have he₀ : ({w 0, w 1, w 2} : Finset V) ∈ G.edges := hwedge 0
  have he₁ : ({w 2, w 3, w 4} : Finset V) ∈ G.edges := hwedge 1
  have he₂ : ({w 4, w 5, w 6} : Finset V) ∈ G.edges := hwedge 2
  have hL₀ : ∀ e ∈ listP3, e.image w ∈ G.edges := by
    intro e he
    simp only [listP3, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp only [image_insert, image_singleton]
    · exact he₀
    · exact he₁
    · exact he₂
  have hne₀ : g ≠ {w 0, w 1, w 2} := fun h ↦ hg_not (by simp [h])
  have hne₁ : g ≠ {w 2, w 3, w 4} := fun h ↦ hg_not (by simp [h])
  have hne₂ : g ≠ {w 4, w 5, w 6} := fun h ↦ hg_not (by simp [h])
  have hneP3 : ∀ e ∈ listP3, g ≠ e.image w := by
    intro e he
    simp only [listP3, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp only [image_insert, image_singleton]
    · exact hne₀
    · exact hne₁
    · exact hne₂
  have hg3 : #g = 3 := G.edge_card g hg
  have hc_pos : 1 ≤ #(g ∩ univ.image w) := card_pos.mpr hg_inter
  have hc_le : #(g ∩ univ.image w) ≤ 3 := (card_le_card inter_subset_left).trans_eq hg3
  rcases (by omega :
      #(g ∩ univ.image w) = 1 ∨ #(g ∩ univ.image w) = 2 ∨ #(g ∩ univ.image w) = 3) with
    hc1 | hc2 | hc3
  · obtain ⟨i, a, b, hab, ha_not, hb_not, hg_eq⟩ := decomp_edge_inter_one hg3 hc1
    fin_cases i
    · exact Or.inl (embeds_induce_of_extTwo edges_loosePath_four_eq hwinj hL₀ hg hab ha_not hb_not
        hg_eq (σ := ![7, 8, 0, 1, 2, 3, 4, 5, 6]) (by decide))
    · exact Or.inl (embeds_induce_of_extTwo edges_loosePath_four_eq hwinj hL₀ hg hab ha_not hb_not
        hg_eq (σ := ![7, 8, 1, 0, 2, 3, 4, 5, 6]) (by decide))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (embeds_induce_of_extTwo edges_graphL8_toFinset hwinj hL₀ hg hab ha_not hb_not hg_eq
          (σ := ![6, 5, 4, 3, 2, 0, 1, 7, 8]) (by decide)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (embeds_induce_of_extTwo edges_graphL13_toFinset hwinj hL₀ hg hab ha_not hb_not hg_eq
          (σ := ![2, 3, 4, 0, 1, 7, 8, 5, 6]) (by decide)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (embeds_induce_of_extTwo edges_graphL8_toFinset hwinj hL₀ hg hab ha_not hb_not hg_eq
          (σ := ![0, 1, 2, 3, 4, 5, 6, 7, 8]) (by decide)))))))
    · exact Or.inl (embeds_induce_of_extTwo edges_loosePath_four_eq hwinj hL₀ hg hab ha_not hb_not
        hg_eq (σ := ![0, 1, 2, 3, 4, 6, 5, 7, 8]) (by decide))
    · exact Or.inl (embeds_induce_of_extTwo edges_loosePath_four_eq hwinj hL₀ hg hab ha_not hb_not
        hg_eq (σ := ![0, 1, 2, 3, 4, 5, 6, 7, 8]) (by decide))
  · obtain ⟨i, j, a, hij, ha_not, hg_eq⟩ := decomp_edge_inter_two hg3 hc2
    have hwi_g : w i ∈ g := hg_eq ▸ by simp
    have hwj_g : w j ∈ g := hg_eq ▸ by simp
    fin_cases i <;> fin_cases j <;>
      try exact (false_of_badPair hlin hwinj hg hL₀ hneP3 hij hwi_g hwj_g (by decide)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (embeds_induce_of_extOne edges_graphL12_toFinset hwinj hL₀ hg ha_not hg_eq
          (σ := ![2, 4, 3, 7, 0, 1, 5, 6]) (by decide))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (embeds_induce_of_extOne edges_graphL11_toFinset hwinj hL₀ hg ha_not hg_eq
          (σ := ![4, 3, 2, 1, 0, 7, 5, 6]) (by decide)))))
    · exact Or.inr (Or.inl (embeds_induce_of_extOne edges_looseCycle_four_eq hwinj hL₀ hg ha_not
        hg_eq (σ := ![0, 1, 2, 3, 4, 6, 5, 7]) (by decide)))
    · exact Or.inr (Or.inl (embeds_induce_of_extOne edges_looseCycle_four_eq hwinj hL₀ hg ha_not
        hg_eq (σ := ![0, 1, 2, 3, 4, 5, 6, 7]) (by decide)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (embeds_induce_of_extOne edges_graphL12_toFinset hwinj hL₀ hg ha_not hg_eq
          (σ := ![2, 4, 3, 7, 1, 0, 5, 6]) (by decide))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (embeds_induce_of_extOne edges_graphL11_toFinset hwinj hL₀ hg ha_not hg_eq
          (σ := ![4, 3, 2, 0, 1, 7, 5, 6]) (by decide)))))
    · exact Or.inr (Or.inl (embeds_induce_of_extOne edges_looseCycle_four_eq hwinj hL₀ hg ha_not
        hg_eq (σ := ![1, 0, 2, 3, 4, 6, 5, 7]) (by decide)))
    · exact Or.inr (Or.inl (embeds_induce_of_extOne edges_looseCycle_four_eq hwinj hL₀ hg ha_not
        hg_eq (σ := ![1, 0, 2, 3, 4, 5, 6, 7]) (by decide)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (embeds_induce_of_extOne edges_graphL11_toFinset hwinj hL₀ hg ha_not hg_eq
          (σ := ![2, 3, 4, 6, 5, 7, 0, 1]) (by decide)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (embeds_induce_of_extOne edges_graphL11_toFinset hwinj hL₀ hg ha_not hg_eq
          (σ := ![2, 3, 4, 5, 6, 7, 0, 1]) (by decide)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (embeds_induce_of_extOne edges_graphL12_toFinset hwinj hL₀ hg ha_not hg_eq
          (σ := ![4, 2, 3, 7, 5, 6, 0, 1]) (by decide))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (embeds_induce_of_extOne edges_graphL12_toFinset hwinj hL₀ hg ha_not hg_eq
          (σ := ![4, 2, 3, 7, 6, 5, 0, 1]) (by decide))))))
  · obtain ⟨i, j, k, hij, hjk, hg_eq⟩ := decomp_edge_inter_three hwinj hg3 hc3
    have hwi_g : w i ∈ g := hg_eq ▸ by simp
    have hwj_g : w j ∈ g := hg_eq ▸ by simp
    have hwk_g : w k ∈ g := hg_eq ▸ by simp
    have h_no_e₀ : ∀ {a b : Fin 7}, a ≠ b → w a ∈ g → w b ∈ g → a.1 ≤ 2 → b.1 ≤ 2 → False :=
      fun {a b} hab ha hb ha2 hb2 ↦
        false_of_two_mem_edge hlin hwinj hg he₀ hne₀ hab ha hb
          (by fin_cases a <;> first | (dsimp at *; omega) | simp)
          (by fin_cases b <;> first | (dsimp at *; omega) | simp)
    have h_no_e₁ : ∀ {a b : Fin 7}, a ≠ b → w a ∈ g → w b ∈ g →
        2 ≤ a.1 → a.1 ≤ 4 → 2 ≤ b.1 → b.1 ≤ 4 → False :=
      fun {a b} hab ha hb ha1 ha2 hb1 hb2 ↦
        false_of_two_mem_edge hlin hwinj hg he₁ hne₁ hab ha hb
          (by fin_cases a <;> first | (dsimp at *; omega) | simp)
          (by fin_cases b <;> first | (dsimp at *; omega) | simp)
    have h_no_e₂ : ∀ {a b : Fin 7}, a ≠ b → w a ∈ g → w b ∈ g → 4 ≤ a.1 → 4 ≤ b.1 → False :=
      fun {a b} hab ha hb ha4 hb4 ↦
        false_of_two_mem_edge hlin hwinj hg he₂ hne₂ hab ha hb
          (by fin_cases a <;> first | (dsimp at *; omega) | simp)
          (by fin_cases b <;> first | (dsimp at *; omega) | simp)
    have hi_lt2 : i.1 < 2 := by
      by_contra hi2
      by_cases hj4 : j.1 ≤ 4
      · exact h_no_e₁ (ne_of_lt hij) hwi_g hwj_g (by omega) (by omega) (by omega) hj4
      · exact h_no_e₂ (ne_of_lt hjk) hwj_g hwk_g (by omega) (by omega)
    have hj_gt2 : 2 < j.1 := by
      by_contra hj2
      exact h_no_e₀ (ne_of_lt hij) hwi_g hwj_g (by omega) (by omega)
    have hk_gt4 : 4 < k.1 := by
      by_contra hk4
      exact h_no_e₁ (ne_of_lt hjk) hwj_g hwk_g (by omega) (by omega) (by omega) (by omega)
    have hj_lt4 : j.1 < 4 := by
      by_contra hj4
      exact h_no_e₂ (ne_of_lt hjk) hwj_g hwk_g (by omega) (by omega)
    have hj3 : j = 3 := Fin.ext (by omega)
    subst hj3
    have hi01 : i = 0 ∨ i = 1 := by
      fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
    have hk56 : k = 5 ∨ k = 6 := by
      fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
    have hw_mem : ∀ t : Fin 7, w t ∈ univ.image w ∪ g :=
      fun t ↦ mem_union_left _ (mem_image_of_mem w (mem_univ t))
    have hL3 : ∀ (i₀ k₀ : Fin 7), g = {w i₀, w 3, w k₀} →
        ∀ e ∈ ({i₀, 3, k₀} :: listP3 : List (Finset (Fin 7))), e.image w ∈ G.edges := by
      intro i₀ k₀ hgeq e he
      rcases List.mem_cons.mp he with rfl | he'
      · simp only [image_insert, image_singleton, ← hgeq]; exact hg
      · exact hL₀ e he'
    refine Or.inr (Or.inr (Or.inl ?_))
    rcases hi01 with rfl | rfl <;> rcases hk56 with rfl | rfl
    · exact embeds_induce_of_validMap edges_graphL14_toFinset hwinj hw_mem (hL3 0 5 hg_eq)
        (σ := ![0, 1, 2, 3, 4, 6, 5]) (by decide)
    · exact embeds_induce_of_validMap edges_graphL14_toFinset hwinj hw_mem (hL3 0 6 hg_eq)
        (σ := ![0, 1, 2, 3, 4, 5, 6]) (by decide)
    · exact embeds_induce_of_validMap edges_graphL14_toFinset hwinj hw_mem (hL3 1 5 hg_eq)
        (σ := ![1, 0, 2, 3, 4, 6, 5]) (by decide)
    · exact embeds_induce_of_validMap edges_graphL14_toFinset hwinj hw_mem (hL3 1 6 hg_eq)
        (σ := ![1, 0, 2, 3, 4, 5, 6]) (by decide)

private lemma exists_edge_notMem_inter_of_reflTransGen {W : Type*} [DecidableEq W]
    {H : UniformHypergraph 3 W} {U₀ : Finset W} {F_U : Finset (Finset W)}
    (hF_sub : ∀ e ∈ F_U, e ⊆ U₀) {u v : W}
    (hrel : Relation.ReflTransGen H.toHypergraph.Adj u v) (hu : u ∈ U₀) (hv : v ∉ U₀) :
    ∃ g ∈ H.edges, g ∉ F_U ∧ (g ∩ U₀).Nonempty := by
  induction hrel with
  | refl => exact (hv hu).elim
  | @tail z y _ hadj ih =>
    by_cases hz : z ∈ U₀
    · rcases hadj with ⟨s, hs, hzs, hys⟩
      rw [toHypergraph_edgeSet] at hs
      rcases hs with ⟨g, hgH, rfl⟩
      refine ⟨g, hgH, fun hgF ↦ hv (hF_sub g hgF hys), ⟨z, mem_inter.mpr ⟨hzs, hz⟩⟩⟩
    · exact ih hz

/-- Any connected linear `3`-uniform hypergraph `H` that embeds `loosePath 3 3` and embeds none of
`loosePath 3 4`, `looseCycle 3 4`, `graphL14`, `graphL11`, `graphL12`, `graphL8`, or
`graphL13` is isomorphic to `loosePath 3 3`. -/
theorem isIso_loosePath_three_of_embeds_of_no_extensions {W : Type*} [DecidableEq W]
    {H : UniformHypergraph 3 W} (hconn : H.toHypergraph.IsConnected) (hlin : H.IsLinear)
    (hemb : (loosePath 3 3).Embeds H)
    (hnoP4 : ¬ (loosePath 3 4).Embeds H)
    (hnoC4 : ¬ (looseCycle 3 4).Embeds H)
    (hnoL14 : ¬ graphL14.Embeds H)
    (hnoL11 : ¬ graphL11.Embeds H)
    (hnoL12 : ¬ graphL12.Embeds H)
    (hnoL8 : ¬ graphL8.Embeds H)
    (hnoL13 : ¬ graphL13.Embeds H) :
    H.IsIso (loosePath 3 3) := by
  obtain ⟨w, hw⟩ := (exists_isLinearPathSeq_iff_embeds_loosePath H 3).mpr hemb
  rcases isLinearPathSeq_def H 3 w ▸ hw with ⟨hwinj, hwedge⟩
  let U₀ : Finset W := univ.image w
  let F_U : Finset (Finset W) := {{w 0, w 1, w 2}, {w 2, w 3, w 4}, {w 4, w 5, w 6}}
  have hF_sub : ∀ e ∈ F_U, e ⊆ U₀ := by
    intro e he v hv
    simp only [F_U, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      (simp only [mem_insert, mem_singleton] at hv
       rcases hv with rfl | rfl | rfl <;> exact mem_image_of_mem w (mem_univ _))
  have hF_edges : F_U ⊆ H.edges := by
    intro e he
    simp only [F_U, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hwedge 0
    · exact hwedge 1
    · exact hwedge 2
  have hno_ext : ¬ ∃ g ∈ H.edges, g ∉ F_U ∧ (g ∩ U₀).Nonempty := by
    rintro ⟨g, hgH, hg_not, hg_inter⟩
    rcases embeds_of_p3_add_edge hlin hw hgH hg_not hg_inter with
      h1 | h2 | h3 | h4 | h5 | h6 | h7
    · exact hnoP4 (embeds_of_embeds_induce h1)
    · exact hnoC4 (embeds_of_embeds_induce h2)
    · exact hnoL14 (embeds_of_embeds_induce h3)
    · exact hnoL11 (embeds_of_embeds_induce h4)
    · exact hnoL12 (embeds_of_embeds_induce h5)
    · exact hnoL8 (embeds_of_embeds_induce h6)
    · exact hnoL13 (embeds_of_embeds_induce h7)
  have hH_edges : H.edges = F_U := by
    refine Subset.antisymm (fun e₁ he₁ ↦ ?_) hF_edges
    by_contra he₁_not
    by_cases hinter : (e₁ ∩ U₀).Nonempty
    · exact hno_ext ⟨e₁, he₁, he₁_not, hinter⟩
    · obtain ⟨y, hy⟩ : e₁.Nonempty := card_pos.mp (by rw [H.edge_card e₁ he₁]; decide)
      have hy_not : y ∉ U₀ := fun hyU ↦ hinter ⟨y, mem_inter.mpr ⟨hy, hyU⟩⟩
      have hreach : H.toHypergraph.VertReachable (w 0) y := hconn.2 (by simp) (by simp)
      exact hno_ext (exists_edge_notMem_inter_of_reflTransGen hF_sub
        (Hypergraph.vertReachable_def _ _ _ |>.mp hreach).2.2
        (mem_image_of_mem w (mem_univ 0)) hy_not)
  have hsurj : Function.Surjective w := fun v ↦ by
    by_contra hv_not
    have hv_not_U : v ∉ U₀ := fun hvU ↦ by
      rcases mem_image.mp hvU with ⟨i, _, hwi⟩
      exact hv_not ⟨i, hwi⟩
    have hreach : H.toHypergraph.VertReachable (w 0) v := hconn.2 (by simp) (by simp)
    exact hno_ext (exists_edge_notMem_inter_of_reflTransGen hF_sub
      (Hypergraph.vertReachable_def _ _ _ |>.mp hreach).2.2
      (mem_image_of_mem w (mem_univ 0)) hv_not_U)
  let φ : Fin 7 ≃ W := Equiv.ofBijective w ⟨hwinj, hsurj⟩
  have hφ : ∀ x : Fin 7, φ x = w x := fun _ ↦ rfl
  have hiso : (loosePath 3 3).IsIso H := by
    refine isIso_iff.mpr ⟨⟨φ, fun e _ ↦ ?_⟩⟩
    rw [hH_edges, edges_loosePath_three_eq]
    simp only [listP3, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, F_U,
      mem_insert, mem_singleton]
    have hmap : ∀ a b c : Fin 7,
        ({a, b, c} : Finset (Fin 7)).map φ.toEmbedding = {w a, w b, w c} := fun a b c ↦ by
      ext z; simp [hφ]
    rw [← hmap 0 1 2, ← hmap 2 3 4, ← hmap 4 5 6]
    simp only [Finset.map_inj]
  exact hiso.symm

end P3Extensions

/-! ### 4. `4`-Edge Linear Extensions of `C_3` and `5`-Edge Extensions of `L_{15}` -/

section C3AndL15Extensions

/-- `loosePath 3 3` embeds into `graphL11`. -/
theorem embeds_loosePath_three_graphL11 : (loosePath 3 3).Embeds graphL11 :=
  embeds_of_validMap_fin edges_loosePath_three_eq edges_graphL11_toFinset
    (σ := ![3, 2, 4, 5, 0, 6, 7]) (by decide)

/-- `loosePath 3 3` embeds into `graphL12`. -/
theorem embeds_loosePath_three_graphL12 : (loosePath 3 3).Embeds graphL12 :=
  embeds_of_validMap_fin edges_loosePath_three_eq edges_graphL12_toFinset
    (σ := ![5, 4, 0, 2, 1, 6, 7]) (by decide)

/-- `loosePath 3 3` embeds into `graphL14`. -/
theorem embeds_loosePath_three_graphL14 : (loosePath 3 3).Embeds graphL14 :=
  embeds_of_validMap_fin edges_loosePath_three_eq edges_graphL14_toFinset
    (σ := ![0, 1, 2, 3, 4, 5, 6]) (by decide)

/-- In any linear `3`-uniform hypergraph `G`, if `f : Fin 6 → V` embeds `looseCycle 3 3`
into `G` and `g ∈ G.edges` meets `univ.image f` in `1` or `2` vertices, then
`G.induce (univ.image f ∪ g)` embeds at least one of `graphL11`, `graphL12`, `graphL14`, or
`graphL15` (with `graphL14` arising when `g ∩ univ.image f` consists of two degree-`1` vertices of
the `3`-cycle and `graphL15` arising when `g ∩ univ.image f` is one of its three center pairs). -/
theorem embeds_of_c3_add_edge {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {f : Fin 6 → V} (hf : (looseCycle 3 3).IsEmbed G f)
    {g : Finset V} (hg : g ∈ G.edges)
    (hg1 : 1 ≤ #(g ∩ univ.image f)) (hg2 : #(g ∩ univ.image f) ≤ 2) :
    graphL11.Embeds (G.induce (univ.image f ∪ g)) ∨
      graphL12.Embeds (G.induce (univ.image f ∪ g)) ∨
      graphL14.Embeds (G.induce (univ.image f ∪ g)) ∨
      graphL15.Embeds (G.induce (univ.image f ∪ g)) := by
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have hmemC3 : ∀ e ∈ listC3, e.image f ∈ G.edges := fun e he ↦
    hfhom.image_mem (edges_looseCycle_three_eq ▸ List.mem_toFinset.mpr he)
  have hg3 : #g = 3 := G.edge_card g hg
  have hneC3 : ∀ e ∈ listC3, g ≠ e.image f := fun e _ hge ↦ by
    have hsub : e.image f ⊆ univ.image f := image_subset_image (subset_univ e)
    rw [hge, inter_eq_left.mpr hsub] at hg2
    rw [hge] at hg3
    omega
  rcases (by omega : #(g ∩ univ.image f) = 1 ∨ #(g ∩ univ.image f) = 2) with hc1 | hc2
  · obtain ⟨i, a, b, hab, ha_not, hb_not, hg_eq⟩ := decomp_edge_inter_one hg3 hc1
    fin_cases i
    · exact Or.inl (embeds_induce_of_extTwo edges_graphL11_toFinset hfinj hmemC3 hg hab ha_not
        hb_not hg_eq (σ := ![0, 1, 2, 3, 4, 5, 6, 7]) (by decide))
    · exact Or.inr (Or.inl (embeds_induce_of_extTwo edges_graphL12_toFinset hfinj hmemC3 hg hab
        ha_not hb_not hg_eq (σ := ![0, 1, 2, 3, 4, 5, 6, 7]) (by decide)))
    · exact Or.inl (embeds_induce_of_extTwo edges_graphL11_toFinset hfinj hmemC3 hg hab ha_not
        hb_not hg_eq (σ := ![2, 3, 4, 5, 0, 1, 6, 7]) (by decide))
    · exact Or.inr (Or.inl (embeds_induce_of_extTwo edges_graphL12_toFinset hfinj hmemC3 hg hab
        ha_not hb_not hg_eq (σ := ![2, 3, 4, 5, 0, 1, 6, 7]) (by decide)))
    · exact Or.inl (embeds_induce_of_extTwo edges_graphL11_toFinset hfinj hmemC3 hg hab ha_not
        hb_not hg_eq (σ := ![4, 5, 0, 1, 2, 3, 6, 7]) (by decide))
    · exact Or.inr (Or.inl (embeds_induce_of_extTwo edges_graphL12_toFinset hfinj hmemC3 hg hab
        ha_not hb_not hg_eq (σ := ![4, 5, 0, 1, 2, 3, 6, 7]) (by decide)))
  · obtain ⟨i, j, a, hij, ha_not, hg_eq⟩ := decomp_edge_inter_two hg3 hc2
    have hfi_g : f i ∈ g := hg_eq ▸ by simp
    have hfj_g : f j ∈ g := hg_eq ▸ by simp
    fin_cases i <;> fin_cases j <;>
      try exact (false_of_badPair hlin hfinj hg hmemC3 hneC3 hij hfi_g hfj_g (by decide)).elim
    · exact Or.inr (Or.inr (Or.inr (embeds_induce_of_extOne edges_graphL15_toFinset
        hfinj hmemC3 hg ha_not hg_eq (σ := ![4, 5, 0, 1, 2, 3, 6]) (by decide))))
    · exact Or.inr (Or.inr (Or.inl (embeds_induce_of_extOne edges_graphL14_toFinset
        hfinj hmemC3 hg ha_not hg_eq (σ := ![4, 5, 0, 2, 1, 6, 3]) (by decide))))
    · exact Or.inr (Or.inr (Or.inr (embeds_induce_of_extOne edges_graphL15_toFinset
        hfinj hmemC3 hg ha_not hg_eq (σ := ![2, 3, 4, 5, 0, 1, 6]) (by decide))))
    · exact Or.inr (Or.inr (Or.inl (embeds_induce_of_extOne edges_graphL14_toFinset
        hfinj hmemC3 hg ha_not hg_eq (σ := ![2, 3, 4, 0, 5, 6, 1]) (by decide))))
    · exact Or.inr (Or.inr (Or.inr (embeds_induce_of_extOne edges_graphL15_toFinset
        hfinj hmemC3 hg ha_not hg_eq (σ := ![0, 1, 2, 3, 4, 5, 6]) (by decide))))
    · exact Or.inr (Or.inr (Or.inl (embeds_induce_of_extOne edges_graphL14_toFinset
        hfinj hmemC3 hg ha_not hg_eq (σ := ![0, 1, 2, 4, 3, 6, 5]) (by decide))))

/-- Consequence of `embeds_of_c3_add_edge`: adding any `1`- or `2`-intersecting hyperedge `g` to an
embedded `looseCycle 3 3` produces either a copy of `loosePath 3 3` (inside a `4`-edge
subgraph) or a copy of `graphL15` in `G.induce (univ.image f ∪ g)`. -/
theorem embeds_loosePath_three_or_graphL15_of_c3_add_edge {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {f : Fin 6 → V}
    (hf : (looseCycle 3 3).IsEmbed G f) {g : Finset V} (hg : g ∈ G.edges)
    (hg1 : 1 ≤ #(g ∩ univ.image f)) (hg2 : #(g ∩ univ.image f) ≤ 2) :
    (loosePath 3 3).Embeds (G.induce (univ.image f ∪ g)) ∨
      graphL15.Embeds (G.induce (univ.image f ∪ g)) := by
  have hcomp : ∀ {m : ℕ} {F : UniformHypergraph 3 (Fin m)},
      (loosePath 3 3).Embeds F → F.Embeds (G.induce (univ.image f ∪ g)) →
      (loosePath 3 3).Embeds (G.induce (univ.image f ∪ g)) := fun h1 h2 ↦ by
    obtain ⟨f₁, hf₁⟩ := embeds_iff.mp h1
    obtain ⟨f₂, hf₂⟩ := embeds_iff.mp h2
    exact (hf₂.comp hf₁).embeds
  rcases embeds_of_c3_add_edge hlin hf hg hg1 hg2 with h11 | h12 | h14 | h15
  · exact Or.inl (hcomp embeds_loosePath_three_graphL11 h11)
  · exact Or.inl (hcomp embeds_loosePath_three_graphL12 h12)
  · exact Or.inl (hcomp embeds_loosePath_three_graphL14 h14)
  · exact Or.inr h15

/-- In any linear `3`-uniform hypergraph `G`, if `f : Fin 7 → V` embeds `graphL15` into `G` and
`g ∈ G.edges` meets `univ.image f` in `1` or `2` vertices, then `G.induce (univ.image f ∪ g)`
embeds `loosePath 3 3` (with at least `5` edges in `G.induce (univ.image f ∪ g)`). -/
theorem embeds_loosePath_three_of_graphL15_add_edge {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {f : Fin 7 → V}
    (hf : graphL15.IsEmbed G f) {g : Finset V} (hg : g ∈ G.edges)
    (hg1 : 1 ≤ #(g ∩ univ.image f)) (hg2 : #(g ∩ univ.image f) ≤ 2) :
    (loosePath 3 3).Embeds (G.induce (univ.image f ∪ g)) := by
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have hmemL15 : ∀ e ∈ listGraphL15, e.image f ∈ G.edges := fun e he ↦
    hfhom.image_mem (edges_graphL15_toFinset ▸ List.mem_toFinset.mpr he)
  have hg3 : #g = 3 := G.edge_card g hg
  have hneL15 : ∀ e ∈ listGraphL15, g ≠ e.image f := fun e _ hge ↦ by
    have hsub : e.image f ⊆ univ.image f := image_subset_image (subset_univ e)
    rw [hge, inter_eq_left.mpr hsub] at hg2
    rw [hge] at hg3
    omega
  rcases (by omega : #(g ∩ univ.image f) = 1 ∨ #(g ∩ univ.image f) = 2) with hc1 | hc2
  · obtain ⟨i, a, b, hab, ha_not, hb_not, hg_eq⟩ := decomp_edge_inter_one hg3 hc1
    fin_cases i
    · exact embeds_induce_of_extTwo edges_loosePath_three_eq hfinj hmemL15 hg hab ha_not hb_not
        hg_eq (σ := ![7, 8, 0, 1, 2, 3, 4]) (by decide)
    · exact embeds_induce_of_extTwo edges_loosePath_three_eq hfinj hmemL15 hg hab ha_not hb_not
        hg_eq (σ := ![7, 8, 1, 0, 2, 3, 4]) (by decide)
    · exact embeds_induce_of_extTwo edges_loosePath_three_eq hfinj hmemL15 hg hab ha_not hb_not
        hg_eq (σ := ![7, 8, 2, 3, 4, 0, 5]) (by decide)
    · exact embeds_induce_of_extTwo edges_loosePath_three_eq hfinj hmemL15 hg hab ha_not hb_not
        hg_eq (σ := ![7, 8, 3, 4, 2, 0, 1]) (by decide)
    · exact embeds_induce_of_extTwo edges_loosePath_three_eq hfinj hmemL15 hg hab ha_not hb_not
        hg_eq (σ := ![7, 8, 4, 3, 2, 0, 1]) (by decide)
    · exact embeds_induce_of_extTwo edges_loosePath_three_eq hfinj hmemL15 hg hab ha_not hb_not
        hg_eq (σ := ![7, 8, 5, 6, 2, 0, 1]) (by decide)
    · exact embeds_induce_of_extTwo edges_loosePath_three_eq hfinj hmemL15 hg hab ha_not hb_not
        hg_eq (σ := ![7, 8, 6, 5, 2, 0, 1]) (by decide)
  · obtain ⟨i, j, a, hij, ha_not, hg_eq⟩ := decomp_edge_inter_two hg3 hc2
    have hfi_g : f i ∈ g := hg_eq ▸ by simp
    have hfj_g : f j ∈ g := hg_eq ▸ by simp
    fin_cases i <;> fin_cases j <;>
      try exact (false_of_badPair hlin hfinj hg hmemL15 hneL15 hij hfi_g hfj_g (by decide)).elim
    · exact embeds_induce_of_extOne edges_loosePath_three_eq hfinj hmemL15 hg ha_not hg_eq
        (σ := ![6, 5, 2, 1, 0, 7, 3]) (by decide)
    · exact embeds_induce_of_extOne edges_loosePath_three_eq hfinj hmemL15 hg ha_not hg_eq
        (σ := ![3, 4, 2, 1, 0, 7, 6]) (by decide)
    · exact embeds_induce_of_extOne edges_loosePath_three_eq hfinj hmemL15 hg ha_not hg_eq
        (σ := ![5, 4, 0, 2, 1, 7, 3]) (by decide)
    · exact embeds_induce_of_extOne edges_loosePath_three_eq hfinj hmemL15 hg ha_not hg_eq
        (σ := ![6, 5, 2, 0, 1, 7, 4]) (by decide)
    · exact embeds_induce_of_extOne edges_loosePath_three_eq hfinj hmemL15 hg ha_not hg_eq
        (σ := ![3, 4, 2, 0, 1, 7, 5]) (by decide)
    · exact embeds_induce_of_extOne edges_loosePath_three_eq hfinj hmemL15 hg ha_not hg_eq
        (σ := ![5, 4, 0, 2, 1, 7, 6]) (by decide)
    · exact embeds_induce_of_extOne edges_loosePath_three_eq hfinj hmemL15 hg ha_not hg_eq
        (σ := ![1, 0, 2, 4, 3, 7, 5]) (by decide)
    · exact embeds_induce_of_extOne edges_loosePath_three_eq hfinj hmemL15 hg ha_not hg_eq
        (σ := ![5, 0, 4, 2, 3, 7, 6]) (by decide)
    · exact embeds_induce_of_extOne edges_loosePath_three_eq hfinj hmemL15 hg ha_not hg_eq
        (σ := ![1, 0, 2, 3, 4, 7, 6]) (by decide)

end C3AndL15Extensions

end Papers.arxiv_2601_19068
