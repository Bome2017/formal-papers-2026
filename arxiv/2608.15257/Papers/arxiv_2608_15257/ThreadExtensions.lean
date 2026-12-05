module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Wu, Yong Lu, "A Proof of the
   Chen--Raspaud Conjecture", arXiv:2608.15257, https://arxiv.org/abs/2608.15257. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_15257/README.md.
-/

public import Papers.arxiv_2608_15257.GraphPotential

import Mathlib.Data.Finset.Max

/-!
# Strong-Thread Extensions and Uniqueness

This module develops the basic structural API for internal vertices of threads, extensions of
threads to strong maximal threads, and deterministic uniqueness along degree-two chains in a
finite connected simple graph without pendent cycles, from Section 2 of Qi
Wu and Yong Lu, *A Proof of the Chen--Raspaud Conjecture* (`arXiv:2608.15257`).

## Main declarations

- **Internal vertices and neighborhood of threads**: `IsStrongThread.isPath`,
  `IsStrongThread.length_pos`, `IsStrongThread.ne`, `IsStrongThread.three_le_degree_fst`,
  `IsStrongThread.three_le_degree_snd`, `IsStrongThread.degree_getVert_eq_two`,
  `walkInternalVerts`, `walkInternalVerts_def`, `mem_walkInternalVerts`,
  `walkInternalVerts_reverse`, `start_notMem_walkInternalVerts`, `end_notMem_walkInternalVerts`,
  `mem_walkInternalVerts_iff_of_isPath`, `card_walkInternalVerts_of_isPath`,
  `isThread_neighborFinset_internal`, `isThread_adj_mem_edgeSet_of_mem_walkInternalVerts`,
  `mem_edgeSet_start_adj_eq_of_isPath`, `walk_adj_getVert_succ_and_mem_edges`,
  `isPath_getVert_injOn`.
- **Strong-thread extension and uniqueness**: `exists_mem_support_three_le_degree_of_isCycle`,
  `exists_strongThread_extending`, `exists_strongThread_extending_of_isThread`,
  `walk_eq_of_getVert_one_eq_of_deg_two`, `strongThread_eq_of_getVert_one_eq`,
  `strongThread_edgeSet_eq_of_mem_walkInternalVerts`,
  `existsUnique_strongThreadEdgeSet_of_degree_eq_two`.

## Source correspondence

Corresponds to `A_Proof_of_the_Chen__Raspaud_Conjecture.tex`,
Section 2 (, lines 228--233): extending degree-two chains in both
directions to unique strong maximal threads when $\delta(G) \ge 2$ and no pendent cycle exists.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15257

open SimpleGraph

/-! ### 1. Internal Vertices and Edges of Walks and Threads -/

section WalkInternals

variable {V : Type*} {G : SimpleGraph V}

/-- For any index `j < p.length`, `p.getVert j` is adjacent to `p.getVert (j + 1)` and their
edge `s(p.getVert j, p.getVert (j + 1))` belongs to `p.edges`. -/
theorem walk_adj_getVert_succ_and_mem_edges {u v : V} (p : G.Walk u v) {j : ℕ}
    (hj : j < p.length) :
    G.Adj (p.getVert j) (p.getVert (j + 1)) ∧
      s(p.getVert j, p.getVert (j + 1)) ∈ p.edges := by
  induction p generalizing j with
  | nil => simp at hj
  | cons hadj q ih =>
    cases j with
    | zero => exact ⟨by simpa using hadj, by simp⟩
    | succ j =>
      simp only [Walk.length_cons, Nat.add_lt_add_iff_right] at hj
      obtain ⟨hadj', hmem⟩ := ih hj
      exact ⟨hadj', List.mem_cons_of_mem _ hmem⟩

/-- On a simple path `p`, `getVert` is injective on `[0, p.length]`. -/
theorem isPath_getVert_injOn {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have hi_len : i < p.support.length := by rw [Walk.length_support]; omega
  have hj_len : j < p.support.length := by rw [Walk.length_support]; omega
  have helem : p.support[i] = p.support[j] := by
    rw [Walk.support_getElem_eq_getVert, Walk.support_getElem_eq_getVert, heq]
  exact hp.support_nodup.getElem_inj_iff.mp helem

/-- On a simple path `p : G.Walk a b`, any edge in `p.edgeSet` incident to the start vertex `a`
has other endpoint `p.getVert 1`. -/
theorem mem_edgeSet_start_adj_eq_of_isPath {a b z : V} {p : G.Walk a b} (hp : p.IsPath)
    (he : s(a, z) ∈ p.edgeSet) : z = p.getVert 1 :=
  (Walk.IsPath.snd_of_toSubgraph_adj hp (p.mem_edges_toSubgraph.mpr he)).symm

section FiniteWalkInternals

variable [Fintype V]

/-- A strong thread `p` is a simple path. -/
theorem IsStrongThread.isPath [DecidableRel G.Adj] {u v : V} {p : G.Walk u v}
    (hp : IsStrongThread G p) : p.IsPath :=
  (isStrongThread_iff.mp hp).1

/-- A strong thread `p` has length at least `1`. -/
theorem IsStrongThread.length_pos [DecidableRel G.Adj] {u v : V} {p : G.Walk u v}
    (hp : IsStrongThread G p) : 1 ≤ p.length :=
  (isStrongThread_iff.mp hp).2.1

/-- The endpoints of a strong thread `p` are distinct. -/
theorem IsStrongThread.ne [DecidableRel G.Adj] {u v : V} {p : G.Walk u v}
    (hp : IsStrongThread G p) : u ≠ v :=
  (isStrongThread_iff.mp hp).2.2.1

/-- The start vertex of a strong thread has degree at least `3`. -/
theorem IsStrongThread.three_le_degree_fst [DecidableRel G.Adj] {u v : V} {p : G.Walk u v}
    (hp : IsStrongThread G p) : 3 ≤ G.degree u :=
  (isStrongThread_iff.mp hp).2.2.2.1

/-- The end vertex of a strong thread has degree at least `3`. -/
theorem IsStrongThread.three_le_degree_snd [DecidableRel G.Adj] {u v : V} {p : G.Walk u v}
    (hp : IsStrongThread G p) : 3 ≤ G.degree v :=
  (isStrongThread_iff.mp hp).2.2.2.2.1

/-- Every internal vertex of a strong thread has degree `2`. -/
theorem IsStrongThread.degree_getVert_eq_two [DecidableRel G.Adj] {u v : V} {p : G.Walk u v}
    (hp : IsStrongThread G p) {i : ℕ} (hi0 : 0 < i) (hil : i < p.length) :
    G.degree (p.getVert i) = 2 :=
  (isStrongThread_iff.mp hp).2.2.2.2.2 i hi0 hil

/-- The finite set of internal vertices `p.getVert i` (`0 < i < p.length`) of a walk
`p : G.Walk u v`. -/
noncomputable def walkInternalVerts {u v : V} (p : G.Walk u v) : Finset V := by
  classical
  exact Finset.univ.filter fun w : V ↦ ∃ i : ℕ, 0 < i ∧ i < p.length ∧ p.getVert i = w

/-- Definitional expansion of `walkInternalVerts`. -/
theorem walkInternalVerts_def {u v : V} (p : G.Walk u v) :
    walkInternalVerts p =
      @Finset.filter V (fun w : V ↦ ∃ i : ℕ, 0 < i ∧ i < p.length ∧ p.getVert i = w)
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_walkInternalVerts {u v : V} {p : G.Walk u v} {w : V} :
    w ∈ walkInternalVerts p ↔ ∃ i : ℕ, 0 < i ∧ i < p.length ∧ p.getVert i = w := by
  classical
  rw [walkInternalVerts_def, @Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ w, h⟩⟩

/-- Reversing a walk preserves its internal vertex set `walkInternalVerts`. -/
@[simp]
theorem walkInternalVerts_reverse {u v : V} (p : G.Walk u v) :
    walkInternalVerts p.reverse = walkInternalVerts p := by
  ext w
  simp only [mem_walkInternalVerts, Walk.length_reverse]
  constructor
  · rintro ⟨i, hi0, hil, hget⟩
    refine ⟨p.length - i, by omega, by omega, ?_⟩
    rwa [← Walk.getVert_reverse p i]
  · rintro ⟨i, hi0, hil, hget⟩
    refine ⟨p.length - i, by omega, by omega, ?_⟩
    rw [Walk.getVert_reverse p (p.length - i)]
    have hsub : p.length - (p.length - i) = i := by omega
    rwa [hsub]

/-- The start vertex of a simple path `p` is not an internal vertex of `p`. -/
theorem start_notMem_walkInternalVerts {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    u ∉ walkInternalVerts p := by
  rw [mem_walkInternalVerts]
  rintro ⟨i, hi0, hil, hget⟩
  have h0 : p.getVert i = p.getVert 0 := by simpa using hget
  have := isPath_getVert_injOn hp (by omega) (Nat.zero_le _) h0
  omega

/-- The end vertex of a simple path `p` is not an internal vertex of `p`. -/
theorem end_notMem_walkInternalVerts {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    v ∉ walkInternalVerts p := by
  rw [mem_walkInternalVerts]
  rintro ⟨i, hi0, hil, hget⟩
  have hl : p.getVert i = p.getVert p.length := by simpa using hget
  have := isPath_getVert_injOn hp (by omega) le_rfl hl
  omega

/-- Membership in `walkInternalVerts p` for a simple path `p` coincides with being in `p.support`
and distinct from both endpoints. -/
theorem mem_walkInternalVerts_iff_of_isPath {u v : V} {p : G.Walk u v} (hp : p.IsPath) {w : V} :
    w ∈ walkInternalVerts p ↔ w ∈ p.support ∧ w ≠ u ∧ w ≠ v := by
  constructor
  · intro hw
    obtain ⟨i, hi0, hil, rfl⟩ := mem_walkInternalVerts.mp hw
    refine ⟨p.getVert_mem_support i, ?_, ?_⟩
    · intro h
      have h0 : p.getVert i = p.getVert 0 := by simpa using h
      have := isPath_getVert_injOn hp (by omega) (Nat.zero_le _) h0
      omega
    · intro h
      have hl : p.getVert i = p.getVert p.length := by simpa using h
      have := isPath_getVert_injOn hp (by omega) le_rfl hl
      omega
  · rintro ⟨hw, hwu, hwv⟩
    obtain ⟨i, hi_len, rfl⟩ := List.mem_iff_getElem.mp hw
    rw [Walk.length_support] at hi_len
    rw [Walk.support_getElem_eq_getVert] at hwu hwv ⊢
    refine mem_walkInternalVerts.mpr ⟨i, ?_, ?_, rfl⟩
    · by_contra hi0
      have : i = 0 := by omega
      subst this
      exact hwu (Walk.getVert_zero p)
    · by_contra hil
      have : i = p.length := by omega
      subst this
      exact hwv (Walk.getVert_length p)

/-- The number of internal vertices of a positive-length simple path `p` is `p.length - 1`. -/
theorem card_walkInternalVerts_of_isPath {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hlen : 1 ≤ p.length) : (walkInternalVerts p).card = p.length - 1 := by
  have hcard : (Finset.univ : Finset (Fin (p.length - 1))).card = p.length - 1 := Finset.card_fin _
  rw [← hcard]
  refine (Finset.card_bij (fun i _ ↦ p.getVert (i.1 + 1)) ?_ ?_ ?_).symm
  · intro i _
    exact mem_walkInternalVerts.mpr ⟨i.1 + 1, Nat.succ_pos _, by omega, rfl⟩
  · intro i _ j _ hij
    exact Fin.ext (by
      have := isPath_getVert_injOn hp (by omega) (by omega) hij
      omega)
  · intro w hw
    obtain ⟨i, hi0, hil, rfl⟩ := mem_walkInternalVerts.mp hw
    exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by simp [show i - 1 + 1 = i by omega]⟩

/-- At an internal vertex `p.getVert i` (`0 < i < p.length`) of a `t`-thread `p`, the neighbor
finset in `G` is exactly `{p.getVert (i - 1), p.getVert (i + 1)}`. -/
theorem isThread_neighborFinset_internal [DecidableRel G.Adj] [DecidableEq V] {u v : V}
    {p : G.Walk u v} {t : ℕ} (hp : IsThread G p t) {i : ℕ} (hi0 : 0 < i) (hil : i < p.length) :
    G.neighborFinset (p.getVert i) = {p.getVert (i - 1), p.getVert (i + 1)} := by
  have hsub : {p.getVert (i - 1), p.getVert (i + 1)} ⊆ G.neighborFinset (p.getVert i) := by
    intro y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [mem_neighborFinset]
    rcases hy with rfl | rfl
    · have hadj := (walk_adj_getVert_succ_and_mem_edges p (by omega : i - 1 < p.length)).1
      have hsucc : i - 1 + 1 = i := by omega
      rw [hsucc] at hadj
      exact hadj.symm
    · exact (walk_adj_getVert_succ_and_mem_edges p hil).1
  have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
    intro h
    have := isPath_getVert_injOn hp.isPath (by omega) (by omega) h
    omega
  have hcard_pair : ({p.getVert (i - 1), p.getVert (i + 1)} : Finset V).card = 2 :=
    Finset.card_pair hne
  have hdeg : (G.neighborFinset (p.getVert i)).card = 2 := by
    rw [card_neighborFinset_eq_degree]
    exact hp.degree_getVert_eq_two hi0 hil
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Every `G`-edge incident to an internal vertex of a `t`-thread `p` belongs to `p.edgeSet`. -/
theorem isThread_adj_mem_edgeSet_of_mem_walkInternalVerts [DecidableRel G.Adj] {u v : V}
    {p : G.Walk u v} {t : ℕ} (hp : IsThread G p t) {w y : V}
    (hw : w ∈ walkInternalVerts p) (hadj : G.Adj w y) : s(w, y) ∈ p.edgeSet := by
  classical
  obtain ⟨i, hi0, hil, rfl⟩ := mem_walkInternalVerts.mp hw
  have hy : y ∈ G.neighborFinset (p.getVert i) := (mem_neighborFinset G _ _).mpr hadj
  rw [isThread_neighborFinset_internal hp hi0 hil, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · have hmem := (walk_adj_getVert_succ_and_mem_edges p (by omega : i - 1 < p.length)).2
    have hsucc : i - 1 + 1 = i := by omega
    rw [hsucc] at hmem
    rw [Sym2.eq_swap]
    exact hmem
  · exact (walk_adj_getVert_succ_and_mem_edges p hil).2

end FiniteWalkInternals

end WalkInternals

/-! ### 2. Strong-Thread Extension and Uniqueness -/

section StrongThreadExtension

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In a connected finite simple graph with minimum degree at least `2` and at least one
`3⁺`-vertex, every simple cycle contains at least one `3⁺`-vertex. -/
theorem exists_mem_support_three_le_degree_of_isCycle (hconn : G.Connected)
    (hmin : ∀ w, 2 ≤ G.degree w) (hthree : ∃ w, 3 ≤ G.degree w)
    {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    ∃ w ∈ c.support, 3 ≤ G.degree w := by
  classical
  by_contra hnone
  push Not at hnone
  have hdeg2 : ∀ w ∈ c.support, G.degree w = 2 := fun w hw ↦ by
    have h1 := hmin w
    have h2 := hnone w hw
    omega
  have hclosed : ∀ x ∈ c.support, ∀ y : V, G.Adj x y → y ∈ c.support := by
    intro x hx y hxy
    let N_sub : Finset V :=
      (c.toSubgraph.neighborSet x).toFinset
    have hsub_nf : N_sub ⊆ G.neighborFinset x := by
      intro z hz
      rw [Set.mem_toFinset, Subgraph.mem_neighborSet] at hz
      exact (mem_neighborFinset G x z).mpr (c.toSubgraph.adj_sub hz)
    have hsub_card : N_sub.card = 2 := by
      rw [Set.toFinset_card, Set.fintypeCard_eq_ncard]
      exact hc.ncard_neighborSet_toSubgraph_eq_two hx
    have hnf_card : (G.neighborFinset x).card = 2 := by
      rw [card_neighborFinset_eq_degree, hdeg2 x hx]
    have heq := Finset.eq_of_subset_of_card_le hsub_nf (by omega)
    have hy : y ∈ N_sub := by
      rw [heq]
      exact (mem_neighborFinset G x y).mpr hxy
    rw [Set.mem_toFinset, Subgraph.mem_neighborSet] at hy
    exact c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hy.symm)
  obtain ⟨w₀, hw₀⟩ := hthree
  obtain ⟨w⟩ := hconn.preconnected v w₀
  have hw₀_supp : w₀ ∈ c.support := by
    have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ c.support → b ∈ c.support := by
      intro a b q ha
      induction q with
      | nil => exact ha
      | cons hadj _ ih => exact ih (hclosed _ ha _ hadj)
    exact hwalk w c.start_mem_support
  have := hdeg2 w₀ hw₀_supp
  omega

/-- Auxiliary left-extension step for a positive-length path with degree-2 internal vertices. -/
private lemma extend_left_of_degree_eq_two (hconn : G.Connected)
    (hmin : ∀ w, 2 ≤ G.degree w) (hthree : ∃ w, 3 ≤ G.degree w)
    (hnocyc : ¬ HasPendentCycle G) {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (hlen : 1 ≤ p.length) (hint : ∀ i : ℕ, 0 < i → i < p.length → G.degree (p.getVert i) = 2)
    (hdu : G.degree u = 2) :
    ∃ (u' : V) (_ : G.Adj u' u), u' ∉ p.support := by
  classical
  have hadj01 : G.Adj u (p.getVert 1) := by
    simpa only [Walk.getVert_zero] using
      (walk_adj_getVert_succ_and_mem_edges p (j := 0) (by omega)).1
  have hmem1 : p.getVert 1 ∈ G.neighborFinset u := (mem_neighborFinset G u _).mpr hadj01
  have herase_card : ((G.neighborFinset u).erase (p.getVert 1)).card = 1 := by
    rw [Finset.card_erase_of_mem hmem1, card_neighborFinset_eq_degree, hdu]
  obtain ⟨u', hu'⟩ :=
    Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset u).erase (p.getVert 1)).card)
  rw [Finset.mem_erase, mem_neighborFinset] at hu'
  rcases hu' with ⟨hu'_ne1, hu'_adj⟩
  refine ⟨u', hu'_adj.symm, fun hu'_supp ↦ ?_⟩
  obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hu'_supp
  rw [Walk.length_support] at hi_len
  rw [Walk.support_getElem_eq_getVert] at hi_eq
  rw [← hi_eq] at hu'_ne1 hu'_adj
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simp at hu'_adj
  · rcases lt_or_eq_of_le (by omega : i ≤ p.length) with hi_lt | rfl
    · have hi_ge2 : 2 ≤ i := by
        by_contra h
        have hi1 : i = 1 := by omega
        subst hi1
        exact hu'_ne1 rfl
      have hth : IsThread G p p.length := isThread_iff.mpr ⟨hp, rfl, hint⟩
      have hmem_nf : u ∈ G.neighborFinset (p.getVert i) :=
        (mem_neighborFinset G _ _).mpr hu'_adj.symm
      rw [isThread_neighborFinset_internal hth hi_pos hi_lt, Finset.mem_insert,
        Finset.mem_singleton] at hmem_nf
      have hu_eq : u = p.getVert 0 := (Walk.getVert_zero p).symm
      rcases hmem_nf with heq | heq
      · have := isPath_getVert_injOn hp (Nat.zero_le _) (by omega) (hu_eq.symm.trans heq)
        omega
      · have := isPath_getVert_injOn hp (Nat.zero_le _) (by omega) (hu_eq.symm.trans heq)
        omega
    · rw [Walk.getVert_length p] at hu'_ne1 hu'_adj
      have hu'_ne_v : v ≠ p.getVert 1 := hu'_ne1
      have hedge_not : s(v, u) ∉ p.edges := by
        intro hmem
        cases p with
        | nil => simp at hlen
        | @cons _ y _ h_uy q =>
          simp only [Walk.edges_cons, List.mem_cons] at hmem
          rcases hmem with heq | hmem_q
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hvu, _⟩ | ⟨hvy, _⟩
            · exact G.ne_of_adj hu'_adj.symm hvu
            · exact hu'_ne_v (by simpa using hvy)
          · have hu_in : u ∈ q.support := Walk.snd_mem_support_of_mem_edges q hmem_q
            have := hp.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at this
            exact this.1 hu_in
      let cyc : G.Walk v v := Walk.cons hu'_adj.symm p
      have hcyc : cyc.IsCycle := (Walk.cons_isCycle_iff p hu'_adj.symm).mpr ⟨hp, hedge_not⟩
      have hsupp_cyc : ∀ w ∈ cyc.support, w ≠ v → G.degree w = 2 := by
        intro w hw hne
        rw [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hwp
        · exact False.elim (hne rfl)
        · by_cases hwu : w = u
          · exact hwu ▸ hdu
          · obtain ⟨j, hj0, hjl, rfl⟩ := mem_walkInternalVerts.mp
              ((mem_walkInternalVerts_iff_of_isPath hp).mpr ⟨hwp, hwu, hne⟩)
            exact hint j hj0 hjl
      by_cases hdv : 3 ≤ G.degree v
      · exact hnocyc (hasPendentCycle_iff.mpr ⟨v, cyc, hcyc, hdv, hsupp_cyc⟩)
      · obtain ⟨w, hw, hw3⟩ := exists_mem_support_three_le_degree_of_isCycle hconn hmin hthree hcyc
        by_cases hwv : w = v
        · exact hdv (hwv ▸ hw3)
        · have := hsupp_cyc w hw hwv
          omega

/-- In a connected finite graph with minimum degree at least `2`, at least one `3⁺`-vertex, and
no pendent cycle, every `t`-thread (`1 ≤ t`) extends to a strong thread of length at least `t`. -/
theorem exists_strongThread_extending (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G) :
    ∀ {n : ℕ} {u v : V} (p : G.Walk u v),
      Fintype.card V - p.length = n → p.IsPath → 1 ≤ p.length →
      (∀ i : ℕ, 0 < i → i < p.length → G.degree (p.getVert i) = 2) →
      ∃ (a b : V) (T : G.Walk a b),
        IsStrongThread G T ∧ p.IsSubwalk T ∧ p.length ≤ T.length := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v p hn hp hlen hint
    have hlen_lt_card : p.length < Fintype.card V := by
      have := hp.support_nodup.length_le_card
      rw [Walk.length_support] at this
      omega
    by_cases hdu3 : 3 ≤ G.degree u
    · by_cases hdv3 : 3 ≤ G.degree v
      · have huv : u ≠ v := by
          rintro rfl
          have := isPath_getVert_injOn hp (Nat.zero_le _) le_rfl (by simp)
          omega
        exact ⟨u, v, p, isStrongThread_iff.mpr ⟨hp, hlen, huv, hdu3, hdv3, hint⟩,
          ⟨.nil, .nil, by simp⟩, le_rfl⟩
      · have hdv2 : G.degree v = 2 := by have := hmin v; omega
        have hp_rev : p.reverse.IsPath := hp.reverse
        have hlen_rev : 1 ≤ p.reverse.length := by rwa [Walk.length_reverse]
        have hint_rev : ∀ i : ℕ, 0 < i → i < p.reverse.length →
            G.degree (p.reverse.getVert i) = 2 := by
          intro i hi0 hil
          rw [Walk.length_reverse] at hil
          rw [Walk.getVert_reverse p i]
          exact hint (p.length - i) (by omega) (by omega)
        obtain ⟨v', hadj, hv'_not⟩ :=
          extend_left_of_degree_eq_two hconn hmin hthree hnocyc p.reverse hp_rev hlen_rev hint_rev
            hdv2
        have hv'_not_p : v' ∉ p.support := by simpa using hv'_not
        let p' : G.Walk u v' := p.concat hadj.symm
        have hp' : p'.IsPath := hp.concat hv'_not_p hadj.symm
        have hlen' : p'.length = p.length + 1 := Walk.length_concat p hadj.symm
        have hint' : ∀ i : ℕ, 0 < i → i < p'.length → G.degree (p'.getVert i) = 2 := by
          intro i hi0 hil
          rw [hlen'] at hil
          have hget : p'.getVert i = p.getVert i := by
            simpa [p', Walk.concat_eq_append, show i ≤ p.length by omega] using
              Walk.getVert_append' p (Walk.cons hadj.symm Walk.nil) i
          rw [hget]
          rcases lt_or_eq_of_le (by omega : i ≤ p.length) with hi_lt | rfl
          · exact hint i hi0 hi_lt
          · rwa [Walk.getVert_length]
        have hsub : p.IsSubwalk p' :=
          ⟨.nil, Walk.cons hadj.symm .nil, by simp [p', Walk.concat_eq_append]⟩
        have hn' : Fintype.card V - p'.length < n := by omega
        obtain ⟨a, b, T, hT, hsub', hlenT⟩ := ih _ hn' p' rfl hp' (by omega) hint'
        exact ⟨a, b, T, hT, hsub.trans hsub', by omega⟩
    · have hdu2 : G.degree u = 2 := by have := hmin u; omega
      obtain ⟨u', hadj, hu'_not⟩ :=
        extend_left_of_degree_eq_two hconn hmin hthree hnocyc p hp hlen hint hdu2
      let p' : G.Walk u' v := Walk.cons hadj p
      have hp' : p'.IsPath := hp.cons hu'_not
      have hlen' : p'.length = p.length + 1 := Walk.length_cons hadj p
      have hint' : ∀ i : ℕ, 0 < i → i < p'.length → G.degree (p'.getVert i) = 2 := by
        intro i hi0 hil
        cases i with
        | zero => omega
        | succ i =>
          simp only [p', Walk.length_cons, Nat.add_lt_add_iff_right] at hil
          simp only [p', Walk.getVert_cons_succ]
          rcases Nat.eq_zero_or_pos i with rfl | hi_pos
          · change G.degree (p.getVert 0) = 2
            rw [Walk.getVert_zero]
            exact hdu2
          · exact hint i hi_pos hil
      have hsub : p.IsSubwalk p' := ⟨Walk.cons hadj .nil, .nil, by simp [p']⟩
      have hn' : Fintype.card V - p'.length < n := by omega
      obtain ⟨a, b, T, hT, hsub', hlenT⟩ := ih _ hn' p' rfl hp' (by omega) hint'
      exact ⟨a, b, T, hT, hsub.trans hsub', by omega⟩

/-- Convenience wrapper for `exists_strongThread_extending` without the explicit induction
measure parameter `n`. -/
theorem exists_strongThread_extending_of_isThread (hconn : G.Connected)
    (hmin : ∀ w, 2 ≤ G.degree w) (hthree : ∃ w, 3 ≤ G.degree w)
    (hnocyc : ¬ HasPendentCycle G) {u v : V} {p : G.Walk u v} {t : ℕ}
    (hp : IsThread G p t) (ht : 1 ≤ t) :
    ∃ (a b : V) (T : G.Walk a b),
      IsStrongThread G T ∧ p.IsSubwalk T ∧ t ≤ T.length := by
  have hlen : 1 ≤ p.length := hp.length_eq.symm ▸ ht
  obtain ⟨a, b, T, hT, hsub, hle⟩ :=
    exists_strongThread_extending hconn hmin hthree hnocyc p rfl hp.isPath hlen
      (fun _ hi0 hil ↦ hp.degree_getVert_eq_two hi0 hil)
  exact ⟨a, b, T, hT, hsub, hp.length_eq ▸ hle⟩

/-- **Deterministic forward uniqueness along degree-2 paths**: two positive-length simple paths
starting at `a` with the same first step `q₁.getVert 1 = q₂.getVert 1`, internal vertices of
degree `2`, and endpoints of degree at least `3` must have the same endpoint and be equal. -/
theorem walk_eq_of_getVert_one_eq_of_deg_two {a b₁ b₂ : V} (q₁ : G.Walk a b₁) (q₂ : G.Walk a b₂)
    (hl₁ : 1 ≤ q₁.length) (hl₂ : 1 ≤ q₂.length) (hp₁ : q₁.IsPath) (hp₂ : q₂.IsPath)
    (hd₁ : 3 ≤ G.degree b₁) (hd₂ : 3 ≤ G.degree b₂)
    (hi₁ : ∀ i : ℕ, 0 < i → i < q₁.length → G.degree (q₁.getVert i) = 2)
    (hi₂ : ∀ i : ℕ, 0 < i → i < q₂.length → G.degree (q₂.getVert i) = 2)
    (hstep : q₁.getVert 1 = q₂.getVert 1) :
    (⟨b₁, q₁⟩ : Σ x, G.Walk a x) = ⟨b₂, q₂⟩ := by
  classical
  induction q₁ generalizing b₂ with
  | nil => simp at hl₁
  | @cons a u₁ b₁ h₁ r₁ ih =>
    cases q₂ with
    | nil => simp at hl₂
    | @cons _ u₂ _ h₂ r₂ =>
      have hu_eq : u₁ = u₂ := by simpa using hstep
      subst hu_eq
      have h1_path : r₁.IsPath := hp₁.of_cons
      have h2_path : r₂.IsPath := hp₂.of_cons
      cases r₁ with
      | nil =>
        cases r₂ with
        | nil => rfl
        | @cons _ z₂ _ h₂' r₂' =>
          have hdeg_u : G.degree u₁ = 2 := hi₂ 1 (by omega) (by simp)
          omega
      | @cons _ z₁ _ h₁' r₁' =>
        have hdeg_u : G.degree u₁ = 2 := hi₁ 1 (by omega) (by simp)
        cases r₂ with
        | nil => omega
        | @cons _ z₂ _ h₂' r₂' =>
          have ha_mem : a ∈ G.neighborFinset u₁ := (mem_neighborFinset G u₁ a).mpr h₁.symm
          have hz₁_ne : z₁ ≠ a := by
            intro h; subst h
            have hnod := hp₁.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnod
            exact hnod.1 (by simp)
          have hz₂_ne : z₂ ≠ a := by
            intro h; subst h
            have hnod := hp₂.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnod
            exact hnod.1 (by simp)
          have hcard1 : ((G.neighborFinset u₁).erase a).card = 1 := by
            rw [Finset.card_erase_of_mem ha_mem, card_neighborFinset_eq_degree, hdeg_u]
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
          have hz₁_er : z₁ ∈ (G.neighborFinset u₁).erase a :=
            Finset.mem_erase.mpr ⟨hz₁_ne, (mem_neighborFinset G u₁ z₁).mpr h₁'⟩
          have hz₂_er : z₂ ∈ (G.neighborFinset u₁).erase a :=
            Finset.mem_erase.mpr ⟨hz₂_ne, (mem_neighborFinset G u₁ z₂).mpr h₂'⟩
          rw [hw, Finset.mem_singleton] at hz₁_er hz₂_er
          have hih := ih (Walk.cons h₂' r₂') (by simp) (by simp) h1_path h2_path hd₁ hd₂
            (fun i hi0 hil ↦
              hi₁ (i + 1) (by omega) (by simp only [Walk.length_cons] at hil ⊢; omega))
            (fun i hi0 hil ↦
              hi₂ (i + 1) (by omega) (by simp only [Walk.length_cons] at hil ⊢; omega))
            (by simpa using hz₁_er.trans hz₂_er.symm)
          injection hih with hb_eq hwalk_eq
          subst hb_eq
          have heq_walk : Walk.cons h₁' r₁' = Walk.cons h₂' r₂' := eq_of_heq hwalk_eq
          rw [heq_walk]

/-- **Deterministic forward uniqueness of strong threads**: two strong threads starting at the
same vertex `v` with the same first vertex `p₁.getVert 1 = p₂.getVert 1` must have the same far
endpoint and be equal as walks. -/
theorem strongThread_eq_of_getVert_one_eq {v x₁ x₂ : V} {p₁ : G.Walk v x₁} {p₂ : G.Walk v x₂}
    (hp₁ : IsStrongThread G p₁) (hp₂ : IsStrongThread G p₂)
    (hstep : p₁.getVert 1 = p₂.getVert 1) :
    (⟨x₁, p₁⟩ : Σ x, G.Walk v x) = ⟨x₂, p₂⟩ :=
  walk_eq_of_getVert_one_eq_of_deg_two p₁ p₂ hp₁.length_pos hp₂.length_pos hp₁.isPath hp₂.isPath
    hp₁.three_le_degree_snd hp₂.three_le_degree_snd
    (fun _ hi0 hil ↦ hp₁.degree_getVert_eq_two hi0 hil)
    (fun _ hi0 hil ↦ hp₂.degree_getVert_eq_two hi0 hil) hstep

/-- **Walk-splitting uniqueness**: if an internal vertex of a strong thread `p₁` lies on the
support of a strong thread `p₂`, then `p₂.edgeSet = p₁.edgeSet` and `(a₂, b₂)` is `(a₁, b₁)` or
`(b₁, a₁)`. -/
theorem strongThread_edgeSet_eq_of_mem_walkInternalVerts {a₁ b₁ a₂ b₂ : V}
    {p₁ : G.Walk a₁ b₁} {p₂ : G.Walk a₂ b₂}
    (hp₁ : IsStrongThread G p₁) (hp₂ : IsStrongThread G p₂)
    {w : V} (hw₁ : w ∈ walkInternalVerts p₁) (hw₂ : w ∈ p₂.support) :
    p₂.edgeSet = p₁.edgeSet ∧ ((a₂ = a₁ ∧ b₂ = b₁) ∨ (a₂ = b₁ ∧ b₂ = a₁)) := by
  classical
  have hdw : G.degree w = 2 := by
    obtain ⟨i, hi0, hil, rfl⟩ := mem_walkInternalVerts.mp hw₁
    exact hp₁.degree_getVert_eq_two hi0 hil
  have hw_a₂ : w ≠ a₂ := fun h ↦ by have := hp₂.three_le_degree_fst; subst h; omega
  have hw_b₂ : w ≠ b₂ := fun h ↦ by have := hp₂.three_le_degree_snd; subst h; omega
  obtain ⟨q₁, r₁, hq₁_path, hr₁_path, hqr₁⟩ := hp₁.isPath.mem_support_iff_exists_append.mp
    ((mem_walkInternalVerts_iff_of_isPath hp₁.isPath).mp hw₁).1
  obtain ⟨q₂, r₂, hq₂_path, hr₂_path, hqr₂⟩ := hp₂.isPath.mem_support_iff_exists_append.mp hw₂
  have hq₁_pos : 1 ≤ q₁.length := by
    by_contra h
    have ha₁ : a₁ = w := q₁.eq_of_length_eq_zero (by omega)
    exact start_notMem_walkInternalVerts hp₁.isPath (ha₁ ▸ hw₁)
  have hr₁_pos : 1 ≤ r₁.length := by
    by_contra h
    have hb₁ : w = b₁ := r₁.eq_of_length_eq_zero (by omega)
    exact end_notMem_walkInternalVerts hp₁.isPath (hb₁ ▸ hw₁)
  have hq₂_pos : 1 ≤ q₂.length := by
    by_contra h; exact hw_a₂ (q₂.eq_of_length_eq_zero (by omega)).symm
  have hr₂_pos : 1 ≤ r₂.length := by
    by_contra h; exact hw_b₂ (r₂.eq_of_length_eq_zero (by omega))
  have hr1_adj := (walk_adj_getVert_succ_and_mem_edges r₁ (j := 0) hr₁_pos).1
  have hq1_adj :=
    (walk_adj_getVert_succ_and_mem_edges q₁.reverse (j := 0) (by rwa [Walk.length_reverse])).1
  have hr2_adj := (walk_adj_getVert_succ_and_mem_edges r₂ (j := 0) hr₂_pos).1
  have hq2_adj :=
    (walk_adj_getVert_succ_and_mem_edges q₂.reverse (j := 0) (by rwa [Walk.length_reverse])).1
  have hnf_sub : ({q₁.reverse.getVert 1, r₁.getVert 1} : Finset V) ⊆ G.neighborFinset w := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]
    rcases hz with rfl | rfl
    · simpa using hq1_adj
    · simpa using hr1_adj
  have hdisj_step : ∀ {x y : V} (q : G.Walk x w) (r : G.Walk w y) (p : G.Walk x y),
      p.IsPath → p = q.append r → 1 ≤ r.length → q.reverse.getVert 1 ≠ r.getVert 1 := by
    intro x y q r p hp hqr hr_pos h
    have h1 := Walk.IsPath.ne_of_mem_support_of_append (hqr ▸ hp)
      (x := q.reverse.getVert 1) (y := r.getVert 1)
    have hmem_q : q.reverse.getVert 1 ∈ q.support := by
      rw [← List.mem_reverse, ← Walk.support_reverse]; exact q.reverse.getVert_mem_support 1
    have hne_w : r.getVert 1 ≠ w := by
      intro hw_eq
      have : r.getVert 1 = r.getVert 0 := by simpa using hw_eq
      have := isPath_getVert_injOn (hqr ▸ hp).of_append_right (by omega) (Nat.zero_le _) this
      omega
    exact h1 hne_w hmem_q (r.getVert_mem_support 1) h
  have hq1_ne_r1 := hdisj_step q₁ r₁ p₁ hp₁.isPath hqr₁ hr₁_pos
  have hq2_ne_r2 := hdisj_step q₂ r₂ p₂ hp₂.isPath hqr₂ hr₂_pos
  have hnf_eq : G.neighborFinset w = {q₁.reverse.getVert 1, r₁.getVert 1} := by
    refine (Finset.eq_of_subset_of_card_le hnf_sub ?_).symm
    rw [Finset.card_pair hq1_ne_r1, card_neighborFinset_eq_degree, hdw]
  have hint_append_left : ∀ {a b : V} (q : G.Walk a w) (r : G.Walk w b) (p : G.Walk a b),
      IsStrongThread G p → p = q.append r →
      ∀ i : ℕ, 0 < i → i < q.reverse.length → G.degree (q.reverse.getVert i) = 2 := by
    intro a b q r p hp heq i hi0 hil
    rw [Walk.length_reverse] at hil
    rw [Walk.getVert_reverse q i]
    have hget : p.getVert (q.length - i) = q.getVert (q.length - i) := by
      rw [heq, Walk.getVert_append]
      simp [show q.length - i < q.length by omega]
    rw [← hget]
    exact hp.degree_getVert_eq_two (by omega) (by rw [heq, Walk.length_append]; omega)
  have hint_append_right : ∀ {a b : V} (q : G.Walk a w) (r : G.Walk w b) (p : G.Walk a b),
      IsStrongThread G p → p = q.append r →
      ∀ i : ℕ, 0 < i → i < r.length → G.degree (r.getVert i) = 2 := by
    intro a b q r p hp heq i hi0 hil
    have hget : p.getVert (q.length + i) = r.getVert i := by
      rw [heq, Walk.getVert_append]
      simp only [show ¬ q.length + i < q.length by omega, ↓reduceIte]
      congr 1; omega
    rw [← hget]
    exact hp.degree_getVert_eq_two (by omega) (by rw [heq, Walk.length_append]; omega)
  have hmem_r2 : r₂.getVert 1 ∈ ({q₁.reverse.getVert 1, r₁.getVert 1} : Finset V) := by
    rw [← hnf_eq, mem_neighborFinset]; simpa using hr2_adj
  have hmem_q2 : q₂.reverse.getVert 1 ∈ ({q₁.reverse.getVert 1, r₁.getVert 1} : Finset V) := by
    rw [← hnf_eq, mem_neighborFinset]; simpa using hq2_adj
  rw [Finset.mem_insert, Finset.mem_singleton] at hmem_r2 hmem_q2
  rcases hmem_r2 with hr2_q1 | hr2_r1
  · have hq2_r1 : q₂.reverse.getVert 1 = r₁.getVert 1 := by
      rcases hmem_q2 with h | h
      · exact False.elim (hq2_ne_r2 (h.trans hr2_q1.symm))
      · exact h
    have hr := walk_eq_of_getVert_one_eq_of_deg_two r₁ q₂.reverse hr₁_pos
      (by rwa [Walk.length_reverse]) hr₁_path hq₂_path.reverse hp₁.three_le_degree_snd
      hp₂.three_le_degree_fst
      (hint_append_right q₁ r₁ p₁ hp₁ hqr₁) (hint_append_left q₂ r₂ p₂ hp₂ hqr₂) hq2_r1.symm
    have hq := walk_eq_of_getVert_one_eq_of_deg_two q₁.reverse r₂ (by rwa [Walk.length_reverse])
      hr₂_pos hq₁_path.reverse hr₂_path hp₁.three_le_degree_fst hp₂.three_le_degree_snd
      (hint_append_left q₁ r₁ p₁ hp₁ hqr₁) (hint_append_right q₂ r₂ p₂ hp₂ hqr₂) hr2_q1.symm
    injection hr with hb₁a₂ hr_walk
    injection hq with ha₁b₂ hq_walk
    subst hb₁a₂ ha₁b₂
    have hr_eq : r₁ = q₂.reverse := eq_of_heq hr_walk
    have hq_eq : q₁.reverse = r₂ := eq_of_heq hq_walk
    refine ⟨?_, Or.inr ⟨rfl, rfl⟩⟩
    rw [hqr₁, hqr₂, Walk.edgeSet_append, Walk.edgeSet_append, hr_eq, ← hq_eq,
      Walk.edgeSet_reverse q₂, Walk.edgeSet_reverse q₁, Set.union_comm]
  · have hq2_q1 : q₂.reverse.getVert 1 = q₁.reverse.getVert 1 := by
      rcases hmem_q2 with h | h
      · exact h
      · exact False.elim (hq2_ne_r2 (h.trans hr2_r1.symm))
    have hr := walk_eq_of_getVert_one_eq_of_deg_two r₁ r₂ hr₁_pos hr₂_pos hr₁_path hr₂_path
      hp₁.three_le_degree_snd hp₂.three_le_degree_snd (hint_append_right q₁ r₁ p₁ hp₁ hqr₁)
      (hint_append_right q₂ r₂ p₂ hp₂ hqr₂) hr2_r1.symm
    have hq := walk_eq_of_getVert_one_eq_of_deg_two q₁.reverse q₂.reverse
      (by rwa [Walk.length_reverse]) (by rwa [Walk.length_reverse]) hq₁_path.reverse
      hq₂_path.reverse hp₁.three_le_degree_fst hp₂.three_le_degree_fst
      (hint_append_left q₁ r₁ p₁ hp₁ hqr₁)
      (hint_append_left q₂ r₂ p₂ hp₂ hqr₂) hq2_q1.symm
    injection hr with hb_eq hr_walk
    injection hq with ha_eq hq_walk
    subst hb_eq ha_eq
    have hr_eq : r₁ = r₂ := eq_of_heq hr_walk
    have hq_eq : q₁.reverse = q₂.reverse := eq_of_heq hq_walk
    refine ⟨?_, Or.inl ⟨rfl, rfl⟩⟩
    rw [hqr₁, hqr₂, Walk.edgeSet_append, Walk.edgeSet_append, hr_eq, ← Walk.edgeSet_reverse q₁,
      ← Walk.edgeSet_reverse q₂, hq_eq]

/-- Every degree-two vertex in a connected finite graph with minimum degree at least `2`, at least
one `3⁺`-vertex, and no pendent cycle lies internally on a unique strong-thread edge set
`E ∈ strongThreadEdgeSets G`. -/
theorem existsUnique_strongThreadEdgeSet_of_degree_eq_two (hconn : G.Connected)
    (hmin : ∀ w, 2 ≤ G.degree w) (hthree : ∃ w, 3 ≤ G.degree w)
    (hnocyc : ¬ HasPendentCycle G) {z : V} (hz : G.degree z = 2) :
    ∃! E ∈ strongThreadEdgeSets G,
      ∃ (a b : V) (p : G.Walk a b),
        IsStrongThread G p ∧ (E : Set (Sym2 V)) = p.edgeSet ∧ z ∈ walkInternalVerts p := by
  classical
  have hz_pos : 0 < (G.neighborFinset z).card := by
    rw [card_neighborFinset_eq_degree]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hz_pos
  rw [mem_neighborFinset] at hw
  obtain ⟨a, b, T, hT, hsub, _⟩ :=
    exists_strongThread_extending hconn hmin hthree hnocyc hw.toWalk rfl hw.isPath_toWalk
      (by simp) (fun _ hi0 hil ↦ by simp at hil; omega)
  have hz_supp : z ∈ T.support := hsub.support_subset hw.toWalk.start_mem_support
  have hza : z ≠ a := fun h ↦ by have := hT.three_le_degree_fst; subst h; omega
  have hzb : z ≠ b := fun h ↦ by have := hT.three_le_degree_snd; subst h; omega
  have hz_int : z ∈ walkInternalVerts T :=
    (mem_walkInternalVerts_iff_of_isPath hT.isPath).mpr ⟨hz_supp, hza, hzb⟩
  refine ⟨T.edges.toFinset, ⟨hT.mem_strongThreadEdgeSets, a, b, T, hT,
    by rw [List.coe_toFinset]; rfl, hz_int⟩, ?_⟩
  rintro E' ⟨_, a', b', T', hT', hE', hz_int'⟩
  have hz_supp' : z ∈ T'.support :=
    ((mem_walkInternalVerts_iff_of_isPath hT'.isPath).mp hz_int').1
  obtain ⟨hedge_eq, _⟩ := strongThread_edgeSet_eq_of_mem_walkInternalVerts hT hT' hz_int hz_supp'
  rw [← Finset.coe_inj, hE', hedge_eq, List.coe_toFinset]
  rfl

end StrongThreadExtension

end Papers.arxiv_2608_15257
