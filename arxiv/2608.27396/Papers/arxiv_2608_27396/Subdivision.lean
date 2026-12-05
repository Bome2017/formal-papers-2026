module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpan Sadhukhan, Suraj Kumar Sahoo, "Sharp
   quadratic χ-binding functions for powers of bipartite graphs", arXiv:2608.27396,
   https://arxiv.org/abs/2608.27396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Subdivisions and Power-Graph Transfer

This module formalizes the uniform `L`-subdivision `S_L(H)` of a simple graph `H` and proves
the subdivision transfer properties for higher graph powers:

* `uniformSubdivision H L` is bipartite whenever `H` is bipartite and `1 ≤ L`.
* For `2 ≤ L`, distances between original vertices scale by `L`:
  `edist_{S_L(H)}(u, v) = L * edist_H(u, v)`.
* For `2 ≤ L` and `r ∈ {2L, 2L + 1}`, the subgraph of `(S_L(H))^r` induced on the original
  vertices is `H^2`.
* For `C_4`-free bipartite `H`, any family of edges whose subdivided paths have internal
  vertices pairwise at distance at most `2L + 1` has size at most `4 * Δ(H)`, yielding the
  clique-number bound `ω((S_L(H))^r) ≤ ω(H^2) + 4 (L - 1) Δ(H)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_27396

open SimpleGraph

variable {V : Type*}

/-! ## Uniform `L`-subdivision -/

/-- Vertex type of the uniform `L`-subdivision of `H`: original vertices together with `L - 1`
internal vertices along each edge of `H`. -/
abbrev SubdivVert (H : SimpleGraph V) (L : ℕ) : Type _ :=
  V ⊕ (H.edgeSet × Fin (L - 1))

/-- Chosen first endpoint of an edge `e : H.edgeSet`. -/
noncomputable def edgeFst {H : SimpleGraph V} (e : H.edgeSet) : V :=
  e.val.out.1

/-- Chosen second endpoint of an edge `e : H.edgeSet`. -/
noncomputable def edgeSnd {H : SimpleGraph V} (e : H.edgeSet) : V :=
  e.val.out.2

/-- The unordered pair `{edgeFst e, edgeSnd e}` recovers the edge `e.val`. -/
@[simp]
theorem mk_edgeFst_edgeSnd {H : SimpleGraph V} (e : H.edgeSet) :
    s(edgeFst e, edgeSnd e) = e.val := by
  exact Quot.out_eq e.val

/-- The chosen endpoints of an edge in `H.edgeSet` are adjacent in `H`. -/
theorem edgeFst_adj_edgeSnd {H : SimpleGraph V} (e : H.edgeSet) :
    H.Adj (edgeFst e) (edgeSnd e) := by
  have hmem : s(edgeFst e, edgeSnd e) ∈ H.edgeSet := by
    rw [mk_edgeFst_edgeSnd]
    exact e.property
  exact H.mem_edgeSet.mp hmem

/-- The chosen endpoints of an edge in `H.edgeSet` are distinct. -/
theorem edgeFst_ne_edgeSnd {H : SimpleGraph V} (e : H.edgeSet) :
    edgeFst e ≠ edgeSnd e :=
  (edgeFst_adj_edgeSnd e).ne

/-- `edgeFst e` is an endpoint of `e`. -/
theorem edgeFst_mem {H : SimpleGraph V} (e : H.edgeSet) :
    edgeFst e ∈ e.val := by
  rw [← mk_edgeFst_edgeSnd e]
  exact Sym2.mem_mk_left _ _

/-- `edgeSnd e` is an endpoint of `e`. -/
theorem edgeSnd_mem {H : SimpleGraph V} (e : H.edgeSet) :
    edgeSnd e ∈ e.val := by
  rw [← mk_edgeFst_edgeSnd e]
  exact Sym2.mem_mk_right _ _

/-- Membership in `e.val` is equivalent to being `edgeFst e` or `edgeSnd e`. -/
theorem mem_edge_iff_eq_edgeFst_or_edgeSnd {H : SimpleGraph V} (e : H.edgeSet) (u : V) :
    u ∈ e.val ↔ u = edgeFst e ∨ u = edgeSnd e := by
  rw [← mk_edgeFst_edgeSnd e, Sym2.mem_iff]

/-- Adjacency relation for the uniform `L`-subdivision of `H`. -/
private def uniformSubdivisionAdj (H : SimpleGraph V) (L : ℕ) :
    SubdivVert H L → SubdivVert H L → Prop
  | Sum.inl u, Sum.inl v => L ≤ 1 ∧ H.Adj u v
  | Sum.inl u, Sum.inr (e, i) =>
      2 ≤ L ∧ ((i.val = 0 ∧ u = edgeFst e) ∨ (i.val + 1 = L - 1 ∧ u = edgeSnd e))
  | Sum.inr (e, i), Sum.inl u =>
      2 ≤ L ∧ ((i.val = 0 ∧ u = edgeFst e) ∨ (i.val + 1 = L - 1 ∧ u = edgeSnd e))
  | Sum.inr (e₁, i), Sum.inr (e₂, j) =>
      2 ≤ L ∧ e₁ = e₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)

/-- The uniform `L`-subdivision `S_L(H)`, obtained from `H` by replacing each edge with an
internally disjoint path of length `L`. For `L ≤ 1`, no internal vertices exist and the graph
is isomorphic to `H`. -/
noncomputable def uniformSubdivision (H : SimpleGraph V) (L : ℕ) :
    SimpleGraph (SubdivVert H L) where
  Adj := uniformSubdivisionAdj H L
  symm := ⟨by
    rintro (u | ⟨e₁, i⟩) (v | ⟨e₂, j⟩) h
    · exact ⟨h.1, h.2.symm⟩
    · exact h
    · exact h
    · exact ⟨h.1, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨by
    rintro (u | ⟨e, i⟩) h
    · exact H.loopless.irrefl u h.2
    · rcases h.2.2 with h1 | h1 <;> omega⟩

/-- Adjacency of two original vertices in `uniformSubdivision H L`. -/
@[simp]
theorem uniformSubdivision_adj_inl_inl {H : SimpleGraph V} {L : ℕ} {u v : V} :
    (uniformSubdivision H L).Adj (Sum.inl u) (Sum.inl v) ↔ L ≤ 1 ∧ H.Adj u v :=
  Iff.rfl

/-- Adjacency between an original vertex and an internal vertex in `uniformSubdivision H L`. -/
@[simp]
theorem uniformSubdivision_adj_inl_inr {H : SimpleGraph V} {L : ℕ} {u : V}
    {e : H.edgeSet} {i : Fin (L - 1)} :
    (uniformSubdivision H L).Adj (Sum.inl u) (Sum.inr (e, i)) ↔
      2 ≤ L ∧ ((i.val = 0 ∧ u = edgeFst e) ∨ (i.val + 1 = L - 1 ∧ u = edgeSnd e)) :=
  Iff.rfl

/-- Adjacency between an internal vertex and an original vertex in `uniformSubdivision H L`. -/
@[simp]
theorem uniformSubdivision_adj_inr_inl {H : SimpleGraph V} {L : ℕ}
    {e : H.edgeSet} {i : Fin (L - 1)} {u : V} :
    (uniformSubdivision H L).Adj (Sum.inr (e, i)) (Sum.inl u) ↔
      2 ≤ L ∧ ((i.val = 0 ∧ u = edgeFst e) ∨ (i.val + 1 = L - 1 ∧ u = edgeSnd e)) :=
  Iff.rfl

/-- Adjacency between two internal vertices in `uniformSubdivision H L`. -/
@[simp]
theorem uniformSubdivision_adj_inr_inr {H : SimpleGraph V} {L : ℕ}
    {e₁ e₂ : H.edgeSet} {i j : Fin (L - 1)} :
    (uniformSubdivision H L).Adj (Sum.inr (e₁, i)) (Sum.inr (e₂, j)) ↔
      2 ≤ L ∧ e₁ = e₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) :=
  Iff.rfl

/-- For `2 ≤ L`, no two original vertices are adjacent in `uniformSubdivision H L`. -/
theorem not_uniformSubdivision_adj_inl_inl {H : SimpleGraph V} {L : ℕ} (hL : 2 ≤ L) (u v : V) :
    ¬(uniformSubdivision H L).Adj (Sum.inl u) (Sum.inl v) := by
  rw [uniformSubdivision_adj_inl_inl]
  omega

/-- The `1`-subdivision `S_1(H)` is isomorphic to `H`. -/
noncomputable def uniformSubdivision_one_iso (H : SimpleGraph V) :
    uniformSubdivision H 1 ≃g H where
  toFun x := x.elim id (fun p ↦ p.2.elim0)
  invFun := Sum.inl
  left_inv x := by
    cases x with
    | inl u => rfl
    | inr p => exact p.2.elim0
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        change H.Adj u v ↔ (uniformSubdivision H 1).Adj (Sum.inl u) (Sum.inl v)
        rw [uniformSubdivision_adj_inl_inl]
        simp
      | inr p => exact p.2.elim0
    | inr p => exact p.2.elim0

/-! ## Bipartiteness of `S_L(H)` -/

/-- The `L`-subdivision of a bipartite graph is bipartite for every `L ≥ 1`. -/
theorem uniformSubdivision_isBipartite {H : SimpleGraph V} (hH : H.IsBipartite)
    {L : ℕ} (hL : 1 ≤ L) : (uniformSubdivision H L).IsBipartite := by
  obtain ⟨X, Y, hXY⟩ := hH.exists_isBipartiteWith
  rcases Nat.eq_or_lt_of_le hL with rfl | hL2
  · have e := uniformSubdivision_one_iso H
    refine IsBipartiteWith.isBipartite (s := e ⁻¹' X) (t := e ⁻¹' Y) ?_
    refine ⟨hXY.disjoint.preimage _, ?_⟩
    intro a b hab
    exact hXY.mem_of_adj (e.map_rel_iff.mpr hab)
  · have hLge : 2 ≤ L := hL2
    rcases Nat.even_or_odd L with hEven | hOdd
    · let s : Set (SubdivVert H L) :=
        {v | match v with
          | Sum.inl _ => True
          | Sum.inr (_, i) => Odd i.val}
      let t : Set (SubdivVert H L) :=
        {v | match v with
          | Sum.inl _ => False
          | Sum.inr (_, i) => Even i.val}
      refine IsBipartiteWith.isBipartite (s := s) (t := t) ⟨?_, ?_⟩
      · rw [Set.disjoint_left]
        rintro (u | ⟨e, i⟩) hs ht
        · exact ht
        · exact Nat.not_even_iff_odd.mpr hs ht
      · rintro (u | ⟨e₁, i⟩) (v | ⟨e₂, j⟩) hab
        · exact absurd hab (not_uniformSubdivision_adj_inl_inl hLge u v)
        · left
          refine ⟨trivial, ?_⟩
          rcases (uniformSubdivision_adj_inl_inr.mp hab).2 with ⟨hi, _⟩ | ⟨hi, _⟩
          · simp [t, hi]
          · obtain ⟨m, hm⟩ := hEven
            exact ⟨m - 1, by omega⟩
        · right
          refine ⟨?_, trivial⟩
          rcases (uniformSubdivision_adj_inr_inl.mp hab).2 with ⟨hi, _⟩ | ⟨hi, _⟩
          · simp [t, hi]
          · obtain ⟨m, hm⟩ := hEven
            exact ⟨m - 1, by omega⟩
        · rcases (uniformSubdivision_adj_inr_inr.mp hab).2.2 with hij | hji
          · rcases Nat.even_or_odd i.val with hiE | hiO
            · right
              exact ⟨hiE, by change Odd j.val; rw [← hij]; exact hiE.add_one⟩
            · left
              exact ⟨hiO, by change Even j.val; rw [← hij]; exact hiO.add_one⟩
          · rcases Nat.even_or_odd j.val with hjE | hjO
            · left
              exact ⟨by change Odd i.val; rw [← hji]; exact hjE.add_one, hjE⟩
            · right
              exact ⟨by change Even i.val; rw [← hji]; exact hjO.add_one, hjO⟩
    · let s : Set (SubdivVert H L) :=
        {v | match v with
          | Sum.inl u => u ∈ X
          | Sum.inr (e, i) => (edgeFst e ∈ X ∧ Odd i.val) ∨ (edgeFst e ∈ Y ∧ Even i.val)}
      let t : Set (SubdivVert H L) :=
        {v | match v with
          | Sum.inl u => u ∈ Y
          | Sum.inr (e, i) => (edgeFst e ∈ X ∧ Even i.val) ∨ (edgeFst e ∈ Y ∧ Odd i.val)}
      have hdisj : Disjoint s t := by
        rw [Set.disjoint_left]
        rintro (u | ⟨e, i⟩) hs ht
        · exact Set.disjoint_left.mp hXY.disjoint hs ht
        · rcases hs with ⟨hX, hO⟩ | ⟨hY, hE⟩ <;> rcases ht with ⟨hX', hE'⟩ | ⟨hY', hO'⟩
          · exact Nat.not_even_iff_odd.mpr hO hE'
          · exact Set.disjoint_left.mp hXY.disjoint hX hY'
          · exact Set.disjoint_left.mp hXY.disjoint hX' hY
          · exact Nat.not_even_iff_odd.mpr hO' hE
      refine IsBipartiteWith.isBipartite (s := s) (t := t) ⟨hdisj, ?_⟩
      rintro (u | ⟨e₁, i⟩) (v | ⟨e₂, j⟩) hab
      · exact absurd hab (not_uniformSubdivision_adj_inl_inl hLge u v)
      · rcases hXY.mem_of_adj (edgeFst_adj_edgeSnd e₂) with ⟨hFstX, hSndY⟩ | ⟨hFstY, hSndX⟩
        · rcases (uniformSubdivision_adj_inl_inr.mp hab).2 with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
          · left
            exact ⟨hFstX, Or.inl ⟨hFstX, by simp [hi]⟩⟩
          · right
            refine ⟨hSndY, Or.inl ⟨hFstX, ?_⟩⟩
            obtain ⟨m, hm⟩ := hOdd
            exact ⟨m - 1, by omega⟩
        · rcases (uniformSubdivision_adj_inl_inr.mp hab).2 with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
          · right
            exact ⟨hFstY, Or.inr ⟨hFstY, by simp [hi]⟩⟩
          · left
            refine ⟨hSndX, Or.inr ⟨hFstY, ?_⟩⟩
            obtain ⟨m, hm⟩ := hOdd
            exact ⟨m - 1, by omega⟩
      · rcases hXY.mem_of_adj (edgeFst_adj_edgeSnd e₁) with ⟨hFstX, hSndY⟩ | ⟨hFstY, hSndX⟩
        · rcases (uniformSubdivision_adj_inr_inl.mp hab).2 with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
          · right
            exact ⟨Or.inl ⟨hFstX, by simp [hi]⟩, hFstX⟩
          · left
            refine ⟨Or.inl ⟨hFstX, ?_⟩, hSndY⟩
            obtain ⟨m, hm⟩ := hOdd
            exact ⟨m - 1, by omega⟩
        · rcases (uniformSubdivision_adj_inr_inl.mp hab).2 with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
          · left
            exact ⟨Or.inr ⟨hFstY, by simp [hi]⟩, hFstY⟩
          · right
            refine ⟨Or.inr ⟨hFstY, ?_⟩, hSndX⟩
            obtain ⟨m, hm⟩ := hOdd
            exact ⟨m - 1, by omega⟩
      · obtain ⟨_, rfl, hstep⟩ := uniformSubdivision_adj_inr_inr.mp hab
        rcases hXY.mem_of_adj (edgeFst_adj_edgeSnd e₁) with ⟨hFstX, _⟩ | ⟨hFstY, _⟩
        · rcases hstep with hij | hji
          · rcases Nat.even_or_odd i.val with hiE | hiO
            · right
              exact ⟨Or.inl ⟨hFstX, hiE⟩, Or.inl ⟨hFstX, by rw [← hij]; exact hiE.add_one⟩⟩
            · left
              exact ⟨Or.inl ⟨hFstX, hiO⟩, Or.inl ⟨hFstX, by rw [← hij]; exact hiO.add_one⟩⟩
          · rcases Nat.even_or_odd j.val with hjE | hjO
            · left
              exact ⟨Or.inl ⟨hFstX, by rw [← hji]; exact hjE.add_one⟩, Or.inl ⟨hFstX, hjE⟩⟩
            · right
              exact ⟨Or.inl ⟨hFstX, by rw [← hji]; exact hjO.add_one⟩, Or.inl ⟨hFstX, hjO⟩⟩
        · rcases hstep with hij | hji
          · rcases Nat.even_or_odd i.val with hiE | hiO
            · left
              exact ⟨Or.inr ⟨hFstY, hiE⟩, Or.inr ⟨hFstY, by rw [← hij]; exact hiE.add_one⟩⟩
            · right
              exact ⟨Or.inr ⟨hFstY, hiO⟩, Or.inr ⟨hFstY, by rw [← hij]; exact hiO.add_one⟩⟩
          · rcases Nat.even_or_odd j.val with hjE | hjO
            · right
              exact ⟨Or.inr ⟨hFstY, by rw [← hji]; exact hjE.add_one⟩, Or.inr ⟨hFstY, hjE⟩⟩
            · left
              exact ⟨Or.inr ⟨hFstY, by rw [← hji]; exact hjO.add_one⟩, Or.inr ⟨hFstY, hjO⟩⟩

/-! ## Distance scaling on original vertices -/

/-- Walk from an internal vertex `(e, i)` to the second endpoint `edgeSnd e` of length
`L - 1 - i`. -/
private lemma exists_walk_inr_to_edgeSnd {H : SimpleGraph V} {L : ℕ} (hL : 2 ≤ L)
    (e : H.edgeSet) :
    ∀ (k : ℕ) (i : Fin (L - 1)), i.val + k = L - 1 →
      ∃ p : (uniformSubdivision H L).Walk (Sum.inr (e, i)) (Sum.inl (edgeSnd e)),
        p.length = k
  | 0, i, hi => by omega
  | 1, i, hi => by
    have hadj : (uniformSubdivision H L).Adj (Sum.inr (e, i)) (Sum.inl (edgeSnd e)) :=
      ⟨hL, Or.inr ⟨hi, rfl⟩⟩
    exact ⟨Walk.cons hadj Walk.nil, rfl⟩
  | k + 2, i, hi => by
    let j : Fin (L - 1) := ⟨i.val + 1, by omega⟩
    have hadj : (uniformSubdivision H L).Adj (Sum.inr (e, i)) (Sum.inr (e, j)) :=
      ⟨hL, rfl, Or.inl rfl⟩
    obtain ⟨p, hp⟩ := exists_walk_inr_to_edgeSnd hL e (k + 1) j (by simp [j]; omega)
    exact ⟨Walk.cons hadj p, by simp [hp]⟩

/-- Any edge of `H` lifts to a walk of length `L` between its endpoints in
`uniformSubdivision H L`. -/
private lemma exists_walk_edge {H : SimpleGraph V} {L : ℕ} (hL : 2 ≤ L) {a b : V}
    (hab : H.Adj a b) :
    ∃ p : (uniformSubdivision H L).Walk (Sum.inl a) (Sum.inl b), p.length = L := by
  let e : H.edgeSet := ⟨s(a, b), hab⟩
  let i0 : Fin (L - 1) := ⟨0, by omega⟩
  obtain ⟨p₀, hp₀⟩ := exists_walk_inr_to_edgeSnd hL e (L - 1) i0 (by simp [i0])
  have hadj0 : (uniformSubdivision H L).Adj (Sum.inl (edgeFst e)) (Sum.inr (e, i0)) :=
    ⟨hL, Or.inl ⟨rfl, rfl⟩⟩
  let pf : (uniformSubdivision H L).Walk (Sum.inl (edgeFst e)) (Sum.inl (edgeSnd e)) :=
    Walk.cons hadj0 p₀
  have hpf : pf.length = L := by
    simp [pf, hp₀]
    omega
  have heq : s(edgeFst e, edgeSnd e) = s(a, b) := mk_edgeFst_edgeSnd e
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨pf.copy (by rw [h1]) (by rw [h2]), by simp [hpf]⟩
  · exact ⟨pf.reverse.copy (by rw [h2]) (by rw [h1]), by simp [hpf]⟩

/-- Every walk of length `m` in `H` lifts to a walk of length `L * m` in
`uniformSubdivision H L`. -/
private lemma exists_walk_lift {H : SimpleGraph V} {L : ℕ} (hL : 2 ≤ L) {u v : V}
    (w : H.Walk u v) :
    ∃ p : (uniformSubdivision H L).Walk (Sum.inl u) (Sum.inl v),
      p.length = L * w.length := by
  induction w with
  | nil => exact ⟨Walk.nil, by simp⟩
  | @cons a b c hab w' ih =>
    obtain ⟨p₁, hp₁⟩ := exists_walk_edge hL hab
    obtain ⟨p₂, hp₂⟩ := ih
    refine ⟨p₁.append p₂, ?_⟩
    simp [hp₁, hp₂]
    ring

/-- Any walk in `uniformSubdivision H L` from an internal vertex `(e, i)` to an original vertex
`Sum.inl v` must first exit the subdivided path of `e` through `edgeFst e` or `edgeSnd e`,
using at least `i + 1` or `L - 1 - i` steps respectively. -/
private lemma first_inl_from_inr {H : SimpleGraph V} {L : ℕ} (hL : 2 ≤ L)
    {e : H.edgeSet} {v : V} :
    ∀ {i : Fin (L - 1)}
      (p : (uniformSubdivision H L).Walk (Sum.inr (e, i)) (Sum.inl v)),
      ∃ (x : V) (k : ℕ) (p₂ : (uniformSubdivision H L).Walk (Sum.inl x) (Sum.inl v)),
        (x = edgeFst e ∨ x = edgeSnd e) ∧
        k + p₂.length = p.length ∧
        1 ≤ k ∧
        (x = edgeFst e → i.val + 1 ≤ k) ∧
        (x = edgeSnd e → L - 1 - i.val ≤ k) := by
  intro i p
  generalize hu : (Sum.inr (e, i) : SubdivVert H L) = a at p
  generalize hv : (Sum.inl v : SubdivVert H L) = b at p
  induction p generalizing i with
  | nil =>
    rw [← hu] at hv
    exact absurd hv (by simp)
  | @cons a z b hstep p' ih =>
    subst hu; subst hv
    cases z with
    | inl x =>
      have hne := edgeFst_ne_edgeSnd e
      rcases (uniformSubdivision_adj_inr_inl.mp hstep).2 with ⟨hi0, rfl⟩ | ⟨hiL, rfl⟩
      · refine ⟨edgeFst e, 1, p', Or.inl rfl, by simp [Nat.add_comm], le_rfl,
          fun _ ↦ by omega, fun h ↦ absurd h hne⟩
      · refine ⟨edgeSnd e, 1, p', Or.inr rfl, by simp [Nat.add_comm], le_rfl,
          fun h ↦ absurd h.symm hne, fun _ ↦ by omega⟩
    | inr ej =>
      rcases ej with ⟨e', j⟩
      obtain ⟨_, rfl, hij⟩ := uniformSubdivision_adj_inr_inr.mp hstep
      obtain ⟨x, k', p₂, hx, hlen, hk', hfst, hsnd⟩ := ih rfl rfl
      refine ⟨x, k' + 1, p₂, hx, ?_, by omega, ?_, ?_⟩
      · simp only [Walk.length_cons]
        omega
      · intro hxf
        have := hfst hxf
        omega
      · intro hxs
        have := hsnd hxs
        omega

/-- Lower bound on walk lengths between original vertices in `uniformSubdivision H L`. -/
private lemma mul_edist_le_walk_length {H : SimpleGraph V} {L : ℕ} (hL : 2 ≤ L) :
    ∀ (n : ℕ) {u v : V} (w : (uniformSubdivision H L).Walk (Sum.inl u) (Sum.inl v)),
      w.length = n → (L : ℕ∞) * H.edist u v ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v w hw
    cases w with
    | nil =>
      simp [SimpleGraph.edist_self]
    | @cons _ y _ hadj w₁ =>
      cases y with
      | inl z =>
        exact absurd hadj (not_uniformSubdivision_adj_inl_inl hL u z)
      | inr ei =>
        rcases ei with ⟨e, i⟩
        obtain ⟨x, k, p₂, hx, hlen, hk1, hfst, hsnd⟩ := first_inl_from_inr hL w₁
        have hp2_lt : p₂.length < n := by
          simp only [Walk.length_cons] at hw
          omega
        have hIH : (L : ℕ∞) * H.edist x v ≤ p₂.length := ih p₂.length hp2_lt p₂ rfl
        by_cases hxu : x = u
        · subst hxu
          have hle : (p₂.length : ℕ∞) ≤ n := by
            exact_mod_cast (show p₂.length ≤ n by omega)
          exact hIH.trans hle
        · have hstep_info : H.Adj u x ∧ L ≤ 1 + k := by
            rcases (uniformSubdivision_adj_inl_inr.mp hadj).2 with ⟨hi0, rfl⟩ | ⟨hiL, rfl⟩
            · rcases hx with hxf | hxs
              · exact absurd hxf hxu
              · subst hxs
                have := hsnd rfl
                exact ⟨edgeFst_adj_edgeSnd e, by omega⟩
            · rcases hx with hxf | hxs
              · subst hxf
                have := hfst rfl
                exact ⟨(edgeFst_adj_edgeSnd e).symm, by omega⟩
              · exact absurd hxs hxu
          have htri : H.edist u v ≤ 1 + H.edist x v := by
            calc H.edist u v
                ≤ H.edist u x + H.edist x v := H.edist_triangle
              _ = 1 + H.edist x v := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hstep_info.1]
          have hsum : L + p₂.length ≤ n := by
            simp only [Walk.length_cons] at hw
            omega
          calc (L : ℕ∞) * H.edist u v
              ≤ (L : ℕ∞) * (1 + H.edist x v) := mul_le_mul_right htri _
            _ = (L : ℕ∞) + (L : ℕ∞) * H.edist x v := by rw [mul_add, mul_one]
            _ ≤ (L : ℕ∞) + (p₂.length : ℕ∞) := add_le_add_right hIH _
            _ = ((L + p₂.length : ℕ) : ℕ∞) := by norm_cast
            _ ≤ (n : ℕ∞) := by exact_mod_cast hsum

/-- For `2 ≤ L`, distances between original vertices in `uniformSubdivision H L` equal `L`
times their distances in `H`. -/
theorem uniformSubdivision_edist_orig {H : SimpleGraph V} {L : ℕ} (hL : 2 ≤ L) (u v : V) :
    (uniformSubdivision H L).edist (Sum.inl u) (Sum.inl v) = (L : ℕ∞) * H.edist u v := by
  apply le_antisymm
  · by_cases hr : H.Reachable u v
    · obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_edist
      obtain ⟨p, hp⟩ := exists_walk_lift hL w
      calc (uniformSubdivision H L).edist (Sum.inl u) (Sum.inl v)
          ≤ (p.length : ℕ∞) := SimpleGraph.edist_le p
        _ = ((L * w.length : ℕ) : ℕ∞) := by rw [hp]
        _ = (L : ℕ∞) * (w.length : ℕ∞) := by norm_cast
        _ = (L : ℕ∞) * H.edist u v := by rw [hw]
    · rw [SimpleGraph.edist_eq_top_of_not_reachable hr]
      have hLne : (L : ℕ∞) ≠ 0 := by
        exact_mod_cast (show L ≠ 0 by omega)
      rw [ENat.mul_top hLne]
      exact le_top
  · by_cases hr : (uniformSubdivision H L).Reachable (Sum.inl u) (Sum.inl v)
    · obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_edist
      rw [← hw]
      exact mul_edist_le_walk_length hL w.length w rfl
    · rw [SimpleGraph.edist_eq_top_of_not_reachable hr]
      exact le_top

/-! ## Induced subgraph on original vertices -/

/-- For `2 ≤ L` and `r ∈ {2L, 2L + 1}`, pulling back `(uniformSubdivision H L).graphPower r`
along `Sum.inl` yields `H.graphPower 2`. -/
theorem uniformSubdivision_graphPower_comap_orig {H : SimpleGraph V} {L r : ℕ}
    (hL : 2 ≤ L) (hr : r = 2 * L ∨ r = 2 * L + 1) :
    ((uniformSubdivision H L).graphPower r).comap Sum.inl = H.graphPower 2 := by
  ext u v
  simp only [comap_adj, graphPower_adj, uniformSubdivision_edist_orig hL, ne_eq, Sum.inl.injEq]
  refine and_congr_right fun _ ↦ ?_
  cases hd : H.edist u v with
  | top =>
    have hLne : (L : ℕ∞) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    simp [ENat.mul_top hLne]
  | coe m =>
    have hmul : (L : ℕ∞) * (m : ℕ∞) = ((L * m : ℕ) : ℕ∞) := by norm_cast
    rw [hmul]
    norm_cast
    constructor
    · intro h
      by_contra hm
      have h3 : 3 ≤ m := by omega
      have h3L : 3 * L ≤ L * m := by nlinarith
      omega
    · intro hm
      have h2L : L * m ≤ 2 * L := by nlinarith
      omega

/-- For `2 ≤ L` and `r ∈ {2L, 2L + 1}`, the subgraph of `(uniformSubdivision H L).graphPower r`
induced on the original vertices is isomorphic to `H.graphPower 2`. -/
noncomputable def uniformSubdivision_graphPower_induce_iso {H : SimpleGraph V} {L r : ℕ}
    (hL : 2 ≤ L) (hr : r = 2 * L ∨ r = 2 * L + 1) :
    ((uniformSubdivision H L).graphPower r).induce (Set.range Sum.inl) ≃g H.graphPower 2 where
  toEquiv := (Equiv.ofInjective (Sum.inl : V → SubdivVert H L) Sum.inl_injective).symm
  map_rel_iff' := by
    intro a b
    rcases a with ⟨_, ⟨u, rfl⟩⟩
    rcases b with ⟨_, ⟨v, rfl⟩⟩
    have hcomap := uniformSubdivision_graphPower_comap_orig (H := H) hL hr
    have hadj : ((uniformSubdivision H L).graphPower r).Adj (Sum.inl u) (Sum.inl v) ↔
        (H.graphPower 2).Adj u v := by
      have := congrArg (fun G : SimpleGraph V ↦ G.Adj u v) hcomap
      simpa [comap_adj] using this
    simpa [SimpleGraph.induce_adj] using hadj.symm

/-! ## Internal-vertex proximity and edge-family bound -/

/-- Any walk between internal vertices of distinct edges must pass through an endpoint of the
starting edge. -/
private lemma first_inl_between_distinct_edges {H : SimpleGraph V} {L : ℕ}
    {e f : H.edgeSet} (hef : e ≠ f) {j : Fin (L - 1)} :
    ∀ {i : Fin (L - 1)}
      (w : (uniformSubdivision H L).Walk (Sum.inr (e, i)) (Sum.inr (f, j))),
      ∃ (u : V) (k : ℕ)
        (p : (uniformSubdivision H L).Walk (Sum.inl u) (Sum.inr (f, j))),
        u ∈ e.val ∧ 1 ≤ k ∧ k + p.length = w.length := by
  intro i w
  generalize hu : (Sum.inr (e, i) : SubdivVert H L) = a at w
  generalize hv : (Sum.inr (f, j) : SubdivVert H L) = b at w
  induction w generalizing i with
  | nil =>
    rw [← hu] at hv
    have h1 : (e, i) = (f, j) := Sum.inr.inj hv.symm
    exact absurd (congrArg Prod.fst h1) hef
  | @cons a z b hstep w' ih =>
    subst hu; subst hv
    cases z with
    | inl u =>
      have hu_mem : u ∈ e.val := by
        rcases (uniformSubdivision_adj_inr_inl.mp hstep).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact edgeFst_mem e
        · exact edgeSnd_mem e
      exact ⟨u, 1, w', hu_mem, le_rfl, by simp [Nat.add_comm]⟩
    | inr ei' =>
      rcases ei' with ⟨e', i'⟩
      obtain ⟨_, rfl, _⟩ := uniformSubdivision_adj_inr_inr.mp hstep
      obtain ⟨u, k', p, hu_mem, hk', hlen⟩ := ih rfl rfl
      refine ⟨u, k' + 1, p, hu_mem, by omega, ?_⟩
      simp only [Walk.length_cons]
      omega

/-- If two edges `e, f` of `H` have neither a common endpoint nor adjacent endpoints, then
every pair of internal vertices on their subdivided paths lies at distance at least `2L + 2`. -/
theorem edist_internal_ge_of_nonadj_edges {H : SimpleGraph V} {L : ℕ} (hL : 2 ≤ L)
    {e f : H.edgeSet} (hne : ∀ u ∈ e.val, ∀ v ∈ f.val, u ≠ v ∧ ¬H.Adj u v)
    (i j : Fin (L - 1)) :
    ((2 * L + 2 : ℕ) : ℕ∞) ≤
      (uniformSubdivision H L).edist (Sum.inr (e, i)) (Sum.inr (f, j)) := by
  have hef : e ≠ f := by
    rintro rfl
    exact (hne (edgeFst e) (edgeFst_mem e) (edgeFst e) (edgeFst_mem e)).1 rfl
  by_cases hr : (uniformSubdivision H L).Reachable (Sum.inr (e, i)) (Sum.inr (f, j))
  · obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_edist
    rw [← hw]
    obtain ⟨u, k₁, p, hu_mem, hk₁, hlen₁⟩ := first_inl_between_distinct_edges hef w
    obtain ⟨v, k₂, q, hv_or, hlen₂, hk₂, _, _⟩ := first_inl_from_inr hL p.reverse
    have hv_mem : v ∈ f.val := (mem_edge_iff_eq_edgeFst_or_edgeSnd f v).mpr hv_or
    obtain ⟨huv_ne, huv_nadj⟩ := hne u hu_mem v hv_mem
    have hge2 : (2 : ℕ∞) ≤ H.edist v u := by
      by_contra hlt
      push Not at hlt
      have hle1 : H.edist v u ≤ 1 := by
        cases h : H.edist v u with
        | top => simp [h] at hlt
        | coe m =>
          rw [h] at hlt
          have hm : m < 2 := by exact_mod_cast hlt
          exact_mod_cast (show m ≤ 1 by omega)
      rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp hle1 with hadj | rfl
      · exact huv_nadj hadj.symm
      · exact huv_ne rfl
    have hq_ge : ((2 * L : ℕ) : ℕ∞) ≤ (q.length : ℕ∞) := by
      calc ((2 * L : ℕ) : ℕ∞)
          = (L : ℕ∞) * (2 : ℕ∞) := by norm_cast; ring
        _ ≤ (L : ℕ∞) * H.edist v u := mul_le_mul_right hge2 _
        _ ≤ (q.length : ℕ∞) := mul_edist_le_walk_length hL q.length q rfl
    have hq_nat : 2 * L ≤ q.length := by exact_mod_cast hq_ge
    have hp_rev : p.reverse.length = p.length := Walk.length_reverse p
    have hw_ge : 2 * L + 2 ≤ w.length := by omega
    exact_mod_cast hw_ge
  · rw [SimpleGraph.edist_eq_top_of_not_reachable hr]
    exact le_top

/-- A `C_4`-free graph contains no four-cycle on vertices `v0, v1, v2, v3` with `v0 ≠ v2` and
`v1 ≠ v3`. -/
private lemma not_four_cycle_of_free {H : SimpleGraph V}
    (hC4 : (SimpleGraph.cycleGraph 4).Free H)
    {v0 v1 v2 v3 : V}
    (h01 : H.Adj v0 v1) (h12 : H.Adj v1 v2) (h23 : H.Adj v2 v3) (h30 : H.Adj v3 v0)
    (h02 : v0 ≠ v2) (h13 : v1 ≠ v3) : False := by
  let f : Fin 4 → V := ![v0, v1, v2, v3]
  have hinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | rfl
      | exact absurd hab h01.ne
      | exact absurd hab h01.ne.symm
      | exact absurd hab h12.ne
      | exact absurd hab h12.ne.symm
      | exact absurd hab h23.ne
      | exact absurd hab h23.ne.symm
      | exact absurd hab h30.ne
      | exact absurd hab h30.ne.symm
      | exact absurd hab h02
      | exact absurd hab h02.symm
      | exact absurd hab h13
      | exact absurd hab h13.symm
  have hmap : ∀ {a b : Fin 4}, (SimpleGraph.cycleGraph 4).Adj a b → H.Adj (f a) (f b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd hab (by decide)
      | exact h01
      | exact h01.symm
      | exact h12
      | exact h12.symm
      | exact h23
      | exact h23.symm
      | exact h30
      | exact h30.symm
  exact hC4 ⟨SimpleGraph.Copy.mk ⟨f, hmap⟩ hinj⟩

/-- In a `C_4`-free bipartite graph with bipartition `(X, Y)`, if every edge in a subfamily
`S ⊆ F` avoids `b ∈ Y` and has its `X`-endpoint adjacent to `b`, then all edges in `S` share
the same `X`-endpoint, so `S.card ≤ H.maxDegree`. -/
private lemma card_adj_side_edges_le_maxDegree [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {X Y : Set V} (hXY : H.IsBipartiteWith X Y) (hC4 : (SimpleGraph.cycleGraph 4).Free H)
    {F : Finset H.edgeSet}
    (hF : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → ∃ u ∈ e.val, ∃ v ∈ f.val, u = v ∨ H.Adj u v)
    (endX endY : H.edgeSet → V)
    (hendX_mem : ∀ e, endX e ∈ X) (hendY_mem : ∀ e, endY e ∈ Y)
    (hend_adj : ∀ e, H.Adj (endX e) (endY e))
    (hend_eq : ∀ e, s(endX e, endY e) = e.val)
    {b : V} (S : Finset H.edgeSet) (hSF : S ⊆ F)
    (hSnb : ∀ e ∈ S, endY e ≠ b) (hSadj : ∀ e ∈ S, H.Adj (endX e) b) :
    S.card ≤ H.maxDegree := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨e₁, he₁⟩
  · simp
  let x₀ : V := endX e₁
  have hXY_ne : ∀ {x y : V}, x ∈ X → y ∈ Y → x ≠ y := by
    rintro x y hx hy rfl
    exact Set.disjoint_left.mp hXY.disjoint hx hy
  have hXY_nadj_X : ∀ {x₁ x₂ : V}, x₁ ∈ X → x₂ ∈ X → ¬H.Adj x₁ x₂ :=
    fun hx₁ hx₂ hadj ↦ Set.disjoint_left.mp hXY.disjoint hx₂ (hXY.mem_of_mem_adj hx₁ hadj)
  have hXY_nadj_Y : ∀ {y₁ y₂ : V}, y₁ ∈ Y → y₂ ∈ Y → ¬H.Adj y₁ y₂ :=
    fun hy₁ hy₂ hadj ↦ Set.disjoint_left.mp hXY.disjoint (hXY.mem_of_mem_adj' hy₁ hadj.symm) hy₂
  have hend_mem_iff : ∀ (e : H.edgeSet) (u : V), u ∈ e.val ↔ u = endX e ∨ u = endY e := by
    intro e u
    rw [← hend_eq e, Sym2.mem_iff]
  have hsameX : ∀ e ∈ S, endX e = x₀ := by
    intro e he
    by_contra hneX
    have hx0b : H.Adj (endX e₁) b := hSadj e₁ he₁
    have hxb : H.Adj (endX e) b := hSadj e he
    by_cases hy_eq : endY e₁ = endY e
    · exact not_four_cycle_of_free hC4 (hend_adj e₁) (hy_eq ▸ (hend_adj e).symm)
        hxb hx0b.symm (Ne.symm hneX) (hSnb e₁ he₁)
    · have hee1 : e₁ ≠ e := fun h ↦ hneX (by rw [← h])
      obtain ⟨u, hu, v, hv, huv⟩ := hF e₁ (hSF he₁) e (hSF he) hee1
      rw [hend_mem_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rcases huv with h | h
        · exact absurd h.symm hneX
        · exact absurd h (hXY_nadj_X (hendX_mem e₁) (hendX_mem e))
      · rcases huv with h | h
        · exact absurd h (hXY_ne (hendX_mem e₁) (hendY_mem e))
        · exact not_four_cycle_of_free hC4 h (hend_adj e).symm hxb hx0b.symm
            (Ne.symm hneX) (hSnb e he)
      · rcases huv with h | h
        · exact absurd h.symm (hXY_ne (hendX_mem e) (hendY_mem e₁))
        · exact not_four_cycle_of_free hC4 h.symm (hend_adj e₁).symm hx0b hxb.symm
            hneX (hSnb e₁ he₁)
      · rcases huv with h | h
        · exact absurd h hy_eq
        · exact absurd h (hXY_nadj_Y (hendY_mem e₁) (hendY_mem e))
  have hinj : Set.InjOn endY (S : Set H.edgeSet) := by
    intro e₂ he₂ e₃ he₃ hYeq
    apply Subtype.ext
    rw [← hend_eq e₂, ← hend_eq e₃, hsameX e₂ he₂, hsameX e₃ he₃, hYeq]
  have hsub : S.image endY ⊆ H.neighborFinset x₀ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
    rw [SimpleGraph.mem_neighborFinset, ← hsameX e he]
    exact hend_adj e
  calc S.card
      = (S.image endY).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (H.neighborFinset x₀).card := Finset.card_le_card hsub
    _ = H.degree x₀ := H.card_neighborFinset_eq_degree x₀
    _ ≤ H.maxDegree := H.degree_le_maxDegree x₀

/-- In a `C_4`-free bipartite graph `H`, any family `F` of edges such that any two distinct
edges in `F` either share an endpoint or have adjacent endpoints has cardinality at most
`4 * H.maxDegree`. -/
theorem card_edge_family_le_four_mul_maxDegree [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (hBip : H.IsBipartite) (hC4 : (SimpleGraph.cycleGraph 4).Free H)
    (F : Finset H.edgeSet)
    (hF : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → ∃ u ∈ e.val, ∃ v ∈ f.val, u = v ∨ H.Adj u v) :
    F.card ≤ 4 * H.maxDegree := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · simp
  obtain ⟨X, Y, hXY⟩ := hBip.exists_isBipartiteWith
  let endX (e : H.edgeSet) : V := if edgeFst e ∈ X then edgeFst e else edgeSnd e
  let endY (e : H.edgeSet) : V := if edgeFst e ∈ X then edgeSnd e else edgeFst e
  have hendX_mem : ∀ e : H.edgeSet, endX e ∈ X := by
    intro e
    dsimp [endX]
    split_ifs with h
    · exact h
    · rcases hXY.mem_of_adj (edgeFst_adj_edgeSnd e) with ⟨hX, _⟩ | ⟨_, hX⟩
      · exact absurd hX h
      · exact hX
  have hendY_mem : ∀ e : H.edgeSet, endY e ∈ Y := by
    intro e
    dsimp [endY]
    split_ifs with h
    · exact hXY.mem_of_mem_adj h (edgeFst_adj_edgeSnd e)
    · rcases hXY.mem_of_adj (edgeFst_adj_edgeSnd e) with ⟨hX, _⟩ | ⟨hY, _⟩
      · exact absurd hX h
      · exact hY
  have hend_adj : ∀ e : H.edgeSet, H.Adj (endX e) (endY e) := by
    intro e
    dsimp [endX, endY]
    split_ifs
    · exact edgeFst_adj_edgeSnd e
    · exact (edgeFst_adj_edgeSnd e).symm
  have hend_eq : ∀ e : H.edgeSet, s(endX e, endY e) = e.val := by
    intro e
    dsimp [endX, endY]
    split_ifs
    · exact mk_edgeFst_edgeSnd e
    · rw [Sym2.eq_swap, mk_edgeFst_edgeSnd e]
  have hend_mem_iff : ∀ (e : H.edgeSet) (u : V), u ∈ e.val ↔ u = endX e ∨ u = endY e := by
    intro e u
    rw [← hend_eq e, Sym2.mem_iff]
  have hXY_ne : ∀ {x y : V}, x ∈ X → y ∈ Y → x ≠ y := by
    rintro x y hx hy rfl
    exact Set.disjoint_left.mp hXY.disjoint hx hy
  have hXY_nadj_X : ∀ {x₁ x₂ : V}, x₁ ∈ X → x₂ ∈ X → ¬H.Adj x₁ x₂ :=
    fun hx₁ hx₂ hadj ↦ Set.disjoint_left.mp hXY.disjoint hx₂ (hXY.mem_of_mem_adj hx₁ hadj)
  have hXY_nadj_Y : ∀ {y₁ y₂ : V}, y₁ ∈ Y → y₂ ∈ Y → ¬H.Adj y₁ y₂ :=
    fun hy₁ hy₂ hadj ↦ Set.disjoint_left.mp hXY.disjoint (hXY.mem_of_mem_adj' hy₁ hadj.symm) hy₂
  let a : V := endX e₀
  let b : V := endY e₀
  have haX : a ∈ X := hendX_mem e₀
  have hbY : b ∈ Y := hendY_mem e₀
  let F_a : Finset H.edgeSet := F.filter (fun e ↦ endX e = a)
  let F_b : Finset H.edgeSet := F.filter (fun e ↦ endY e = b)
  let F₀ : Finset H.edgeSet := F_a ∪ F_b
  let F_X : Finset H.edgeSet := (F \ F₀).filter (fun e ↦ H.Adj (endX e) b)
  let F_Y : Finset H.edgeSet := (F \ F₀).filter (fun e ↦ H.Adj a (endY e))
  have hcover : F ⊆ F₀ ∪ (F_X ∪ F_Y) := by
    intro e he
    by_cases he0 : e ∈ F₀
    · exact Finset.mem_union_left _ he0
    · refine Finset.mem_union_right _ ?_
      have hne_a : endX e ≠ a := fun h ↦
        he0 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h⟩))
      have hne_b : endY e ≠ b := fun h ↦
        he0 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h⟩))
      have hee0 : e ≠ e₀ := fun h ↦ hne_a (by rw [h])
      obtain ⟨u, hu, v, hv, huv⟩ := hF e he e₀ he₀ hee0
      rw [hend_mem_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rcases huv with h | h
        · exact absurd h hne_a
        · exact absurd h (hXY_nadj_X (hendX_mem e) haX)
      · rcases huv with h | h
        · exact absurd h (hXY_ne (hendX_mem e) hbY)
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he, he0⟩, h⟩)
      · rcases huv with h | h
        · exact absurd h.symm (hXY_ne haX (hendY_mem e))
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he, he0⟩, h.symm⟩)
      · rcases huv with h | h
        · exact absurd h hne_b
        · exact absurd h (hXY_nadj_Y (hendY_mem e) hbY)
  have hFa_card : F_a.card ≤ H.degree a := by
    have hinj : Set.InjOn endY (F_a : Set H.edgeSet) := by
      intro e₁ he₁ e₂ he₂ hYeq
      apply Subtype.ext
      rw [← hend_eq e₁, ← hend_eq e₂, (Finset.mem_filter.mp he₁).2,
        (Finset.mem_filter.mp he₂).2, hYeq]
    have hsub : F_a.image endY ⊆ H.neighborFinset a := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
      rw [SimpleGraph.mem_neighborFinset, ← (Finset.mem_filter.mp he).2]
      exact hend_adj e
    calc F_a.card
        = (F_a.image endY).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (H.neighborFinset a).card := Finset.card_le_card hsub
      _ = H.degree a := H.card_neighborFinset_eq_degree a
  have hFb_card : F_b.card ≤ H.degree b := by
    have hinj : Set.InjOn endX (F_b : Set H.edgeSet) := by
      intro e₁ he₁ e₂ he₂ hXeq
      apply Subtype.ext
      rw [← hend_eq e₁, ← hend_eq e₂, (Finset.mem_filter.mp he₁).2,
        (Finset.mem_filter.mp he₂).2, hXeq]
    have hsub : F_b.image endX ⊆ H.neighborFinset b := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
      rw [SimpleGraph.mem_neighborFinset, ← (Finset.mem_filter.mp he).2]
      exact (hend_adj e).symm
    calc F_b.card
        = (F_b.image endX).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (H.neighborFinset b).card := Finset.card_le_card hsub
      _ = H.degree b := H.card_neighborFinset_eq_degree b
  have hF0_card : F₀.card ≤ 2 * H.maxDegree := by
    have he0_inter : e₀ ∈ F_a ∩ F_b :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨he₀, rfl⟩, Finset.mem_filter.mpr ⟨he₀, rfl⟩⟩
    have hinter_pos : 1 ≤ (F_a ∩ F_b).card := Finset.one_le_card.mpr ⟨e₀, he0_inter⟩
    have huni := Finset.card_union_add_card_inter F_a F_b
    have hda := H.degree_le_maxDegree a
    have hdb := H.degree_le_maxDegree b
    change (F_a ∪ F_b).card ≤ 2 * H.maxDegree
    omega
  have hFX_card : F_X.card ≤ H.maxDegree :=
    card_adj_side_edges_le_maxDegree hXY hC4 hF endX endY hendX_mem hendY_mem hend_adj hend_eq
      F_X (fun e he ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1)
      (fun e he h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).2
        (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1, h⟩)))
      (fun e he ↦ (Finset.mem_filter.mp he).2)
  have hFY_card : F_Y.card ≤ H.maxDegree :=
    card_adj_side_edges_le_maxDegree hXY.symm hC4 hF endY endX hendY_mem hendX_mem
      (fun e ↦ (hend_adj e).symm) (fun e ↦ by rw [Sym2.eq_swap]; exact hend_eq e)
      F_Y (fun e he ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1)
      (fun e he h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).2
        (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1, h⟩)))
      (fun e he ↦ (Finset.mem_filter.mp he).2.symm)
  calc F.card
      ≤ (F₀ ∪ (F_X ∪ F_Y)).card := Finset.card_le_card hcover
    _ ≤ F₀.card + (F_X ∪ F_Y).card := Finset.card_union_le _ _
    _ ≤ F₀.card + (F_X.card + F_Y.card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ 2 * H.maxDegree + (H.maxDegree + H.maxDegree) := by omega
    _ = 4 * H.maxDegree := by ring

/-! ## Subdivision transfer lemma -/

/-- Subdivision transfer for higher powers of `C_4`-free bipartite graphs: for `2 ≤ L` and
`r ∈ {2L, 2L + 1}`, the uniform `L`-subdivision `G = S_L(H)` is bipartite, satisfies
`G^r[V(H)] = H^2`, and obeys `ω(G^r) ≤ ω(H^2) + 4 (L - 1) Δ(H)`. -/
theorem subdivision_transfer [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (hBip : H.IsBipartite) (hC4 : (SimpleGraph.cycleGraph 4).Free H)
    {L r : ℕ} (hL : 2 ≤ L) (hr : r = 2 * L ∨ r = 2 * L + 1) :
    (uniformSubdivision H L).IsBipartite ∧
      ((uniformSubdivision H L).graphPower r).comap Sum.inl = H.graphPower 2 ∧
      ((uniformSubdivision H L).graphPower r).cliqueNum ≤
        (H.graphPower 2).cliqueNum + 4 * (L - 1) * H.maxDegree := by
  refine ⟨uniformSubdivision_isBipartite hBip (by omega),
    uniformSubdivision_graphPower_comap_orig hL hr, ?_⟩
  classical
  set G := uniformSubdivision H L
  obtain ⟨C, hC_clique, hC_card⟩ := (G.graphPower r).exists_isNClique_cliqueNum
  let S₀ : Finset V := C.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)
  let P_int : Finset (H.edgeSet × Fin (L - 1)) :=
    C.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h)
  have hS₀_clique : (H.graphPower 2).IsClique (S₀ : Set V) := by
    intro u hu v hv huv
    have hu' : Sum.inl u ∈ C := Finset.mem_preimage.mp hu
    have hv' : Sum.inl v ∈ C := Finset.mem_preimage.mp hv
    have hadj : (G.graphPower r).Adj (Sum.inl u) (Sum.inl v) :=
      hC_clique hu' hv' (fun h ↦ huv (Sum.inl.inj h))
    have hcomap := uniformSubdivision_graphPower_comap_orig (H := H) hL hr
    have hEq := congrArg (fun K : SimpleGraph V ↦ K.Adj u v) hcomap
    exact hEq.mp hadj
  have hS₀_le : S₀.card ≤ (H.graphPower 2).cliqueNum := hS₀_clique.card_le_cliqueNum
  let F : Finset H.edgeSet := P_int.image Prod.fst
  have hF : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → ∃ u ∈ e.val, ∃ v ∈ f.val, u = v ∨ H.Adj u v := by
    intro e he f hf hef
    rcases Finset.mem_image.mp he with ⟨⟨e', i⟩, hei, rfl⟩
    rcases Finset.mem_image.mp hf with ⟨⟨f', j⟩, hfj, rfl⟩
    have heiC : Sum.inr (e', i) ∈ C := Finset.mem_preimage.mp hei
    have hfjC : Sum.inr (f', j) ∈ C := Finset.mem_preimage.mp hfj
    have hne_vert : (Sum.inr (e', i) : SubdivVert H L) ≠ Sum.inr (f', j) := fun h ↦
      hef (congrArg Prod.fst (Sum.inr.inj h))
    have hed : G.edist (Sum.inr (e', i)) (Sum.inr (f', j)) ≤ r :=
      (SimpleGraph.graphPower_adj.mp (hC_clique heiC hfjC hne_vert)).2
    by_contra hnone
    push Not at hnone
    have hge := edist_internal_ge_of_nonadj_edges hL hnone i j
    have hle : ((2 * L + 2 : ℕ) : ℕ∞) ≤ (r : ℕ∞) := hge.trans hed
    have hle_nat : 2 * L + 2 ≤ r := by exact_mod_cast hle
    omega
  have hF_le : F.card ≤ 4 * H.maxDegree :=
    card_edge_family_le_four_mul_maxDegree hBip hC4 F hF
  have hP_sub : P_int ⊆ F ×ˢ (Finset.univ : Finset (Fin (L - 1))) := by
    intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_univ p.2⟩
  have hP_le : P_int.card ≤ 4 * (L - 1) * H.maxDegree := by
    calc P_int.card
        ≤ (F ×ˢ (Finset.univ : Finset (Fin (L - 1)))).card := Finset.card_le_card hP_sub
      _ = F.card * (L - 1) := by simp
      _ ≤ (4 * H.maxDegree) * (L - 1) := Nat.mul_le_mul_right (L - 1) hF_le
      _ = 4 * (L - 1) * H.maxDegree := by ring
  have hC_sub : C ⊆ S₀.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      P_int.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    intro x hx
    cases x with
    | inl u =>
      exact Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨u, Finset.mem_preimage.mpr hx, rfl⟩)
    | inr p =>
      exact Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨p, Finset.mem_preimage.mpr hx, rfl⟩)
  calc (G.graphPower r).cliqueNum
      = C.card := hC_card.symm
    _ ≤ (S₀.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          P_int.map ⟨Sum.inr, Sum.inr_injective⟩).card := Finset.card_le_card hC_sub
    _ ≤ (S₀.map ⟨Sum.inl, Sum.inl_injective⟩).card +
          (P_int.map ⟨Sum.inr, Sum.inr_injective⟩).card := Finset.card_union_le _ _
    _ = S₀.card + P_int.card := by simp
    _ ≤ (H.graphPower 2).cliqueNum + 4 * (L - 1) * H.maxDegree :=
        Nat.add_le_add hS₀_le hP_le

end Papers.arxiv_2608_27396
