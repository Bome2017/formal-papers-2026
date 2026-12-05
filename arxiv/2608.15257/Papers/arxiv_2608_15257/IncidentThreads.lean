module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Wu, Yong Lu, "A Proof of the
   Chen--Raspaud Conjecture", arXiv:2608.15257, https://arxiv.org/abs/2608.15257. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_15257/README.md.
-/

public import Papers.arxiv_2608_15257.ThreadExtensions

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Incident Strong Maximal Threads, Star-Deletion Bookkeeping, and Double Counting

This module builds on `ThreadExtensions` to construct the indexed family of incident strong
maximal threads at a `3⁺`-vertex `v` (`T_1, ..., T_d`), prove pairwise disjointness of their
internal vertex sets and edge sets, prove `3 ≤ t_i + t_j` when far ends coincide, analyze the
deleted vertex and edge sets of a star neighborhood around `v`, and establish the discharging
double-counting identities from Sections 2, 3, and 5 of Qi Wu and Yong Lu,
*A Proof of the Chen--Raspaud Conjecture* (`arXiv:2608.15257`).

## Main declarations

- **Sub-threads and incident strong threads**: `exists_isThread_of_isThread_of_le`,
  `isStrongThread_length_le_of_no_two_mul_thread`, `exists_strongThread_with_firstStep`,
  `incidentEnd`, `incidentWalk`, `incidentLen`, `incidentLen_def`,
  `incidentWalk_isStrongThread`, `incidentWalk_getVert_one`, `incidentEnd_ne`,
  `three_le_degree_incidentEnd`, `one_le_incidentLen`, `strongThread_eq_incidentWalk`.
- **Disjointness and coincident far ends**:
  `notMem_support_of_mem_walkInternalVerts_incidentWalk`,
  `disjoint_walkInternalVerts_incidentWalk`, `disjoint_edges_incidentWalk`,
  `three_le_add_incidentLen_of_end_eq`.
- **Deleted vertex/edge bookkeeping**: `deletedSubVerts`, `deletedSubVerts_def`,
  `mem_deletedSubVerts`, `card_deletedSubVerts`, `incidentEnd_notMem_deletedSubVerts`,
  `mem_edgeSet_incidentWalk_hits_deletedSubVerts`, `removedVerts`, `removedVerts_def`,
  `adj_hits_removedVerts_iff`, `mem_incidentWalk_end_of_adj_removedVerts`.
- **Double counting for discharging**: `card_degree_eq_two_eq_sum_strongThreadEdgeSets`,
  `sum_threePlus_incidentLen_sub_one_eq_two_mul_card_degree_eq_two`.

## Source correspondence

Corresponds to `A_Proof_of_the_Chen__Raspaud_Conjecture.tex`:
- Section 2 (, lines 228--256): bounding strong-thread lengths below `2k`,
  incident strong maximal threads `T_1, ..., T_d`, disjointness of interiors and edges, and
  `3 ≤ t_i + t_j` when `x_i = x_j`.
- Section 3 (, lines 399--403) and Section 5 (,
  lines 762--778): double-counting degree-two vertices against strong-thread endpoints at
  `3⁺`-vertices.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15257

open SimpleGraph

/-! ### 1. Sub-threads and Length Bounds -/

section SubThreads

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every `s`-thread `p : G.Walk u v` and `t ≤ s` contain a `t`-thread prefix starting at `u`. -/
theorem exists_isThread_of_isThread_of_le {u v : V} {p : G.Walk u v} {s t : ℕ}
    (hp : IsThread G p s) (ht : t ≤ s) :
    ∃ (w : V) (q : G.Walk u w), IsThread G q t := by
  classical
  have hp' := isThread_iff.mp hp
  have hlt : t ≤ p.length := hp'.2.1.symm ▸ ht
  let w := p.getVert t
  have hw : w ∈ p.support := p.getVert_mem_support t
  let q := p.takeUntil w hw
  have hq_path : q.IsPath := hp'.1.takeUntil hw
  have hget : p.getVert q.length = p.getVert t := p.getVert_length_takeUntil hw
  have hq_len : q.length = t :=
    isPath_getVert_injOn hp'.1 (p.length_takeUntil_le_length hw) hlt hget
  refine ⟨w, q, isThread_iff.mpr ⟨hq_path, hq_len, fun i hi0 hil ↦ ?_⟩⟩
  rw [hq_len] at hil
  have hi_le : i ≤ q.length := (hq_len.symm ▸ hil).le
  rw [show q.getVert i = p.getVert i from Walk.getVert_takeUntil hw hi_le]
  exact hp'.2.2 i hi0 (lt_of_lt_of_le hil hlt)

/-- If `G` contains no `(2 * k)`-thread (`1 ≤ k`), then every strong thread in `G` has length at
most `2 * k - 1`. -/
theorem isStrongThread_length_le_of_no_two_mul_thread {k : ℕ}
    (hno : ¬ ∃ (a b : V) (q : G.Walk a b), IsThread G q (2 * k))
    {u v : V} {p : G.Walk u v} (hp : IsStrongThread G p) :
    p.length ≤ 2 * k - 1 := by
  by_contra hlt
  have hge : 2 * k ≤ p.length := by omega
  obtain ⟨w, q, hq⟩ := exists_isThread_of_isThread_of_le hp.isThread hge
  exact hno ⟨u, w, q, hq⟩

end SubThreads

/-! ### 2. Incident Strong Maximal Threads at a `3⁺`-Vertex -/

section IncidentThreads

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every `3⁺`-vertex `v` and neighbor `u ∈ G.neighborFinset v` determine a strong maximal thread
starting at `v` with first step `u`. -/
theorem exists_strongThread_with_firstStep (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v u : V} (hv : 3 ≤ G.degree v) (hu : u ∈ G.neighborFinset v) :
    ∃ (x : V) (p : G.Walk v x), IsStrongThread G p ∧ p.getVert 1 = u := by
  have hadj : G.Adj v u := (mem_neighborFinset G v u).mp hu
  let q : G.Walk v u := hadj.toWalk
  obtain ⟨a, b, T, hT, hsub, _⟩ :=
    exists_strongThread_extending hconn hmin hthree hnocyc q rfl hadj.isPath_toWalk
      (by simp [q]) (fun _ hi0 hil ↦ by simp [q] at hil; omega)
  obtain ⟨r₁, r₂, hT_eq⟩ := hsub
  have hv_supp : v ∈ T.support := by
    rw [hT_eq]
    exact Walk.support_subset_support_append_left (r₁.append q) r₂
      (Walk.support_subset_support_append_right r₁ q q.start_mem_support)
  have hv_not_int : v ∉ walkInternalVerts T := by
    intro h
    obtain ⟨i, hi0, hil, hget⟩ := mem_walkInternalVerts.mp h
    have := hT.degree_getVert_eq_two hi0 hil
    rw [hget] at this
    omega
  have hva_or_b : v = a ∨ v = b := by
    by_contra hne
    push Not at hne
    exact hv_not_int ((mem_walkInternalVerts_iff_of_isPath hT.isPath).mpr ⟨hv_supp, hne.1, hne.2⟩)
  have hvb : v ≠ b := by
    rintro rfl
    have hget1 : T.getVert r₁.length = v := by
      have hlt : r₁.length < (r₁.append q).length := by simp [q]
      simp only [hT_eq, Walk.getVert_append, hlt, ↓reduceIte, lt_self_iff_false, Nat.sub_self,
        Walk.getVert_zero]
    have hget2 : T.getVert T.length = v := Walk.getVert_length T
    have hlen_lt : r₁.length < T.length := by
      rw [hT_eq, Walk.length_append, Walk.length_append]
      simp only [q, Adj.toWalk, Walk.length_cons, Walk.length_nil]
      omega
    have := isPath_getVert_injOn hT.isPath hlen_lt.le le_rfl (hget1.trans hget2.symm)
    omega
  have hva : v = a := hva_or_b.resolve_right hvb
  subst hva
  have hr₁_len : r₁.length = 0 := by
    have hget0 : T.getVert 0 = v := Walk.getVert_zero T
    have hget1 : T.getVert r₁.length = v := by
      have hlt : r₁.length < (r₁.append q).length := by simp [q]
      simp only [hT_eq, Walk.getVert_append, hlt, ↓reduceIte, lt_self_iff_false, Nat.sub_self,
        Walk.getVert_zero]
    have hlen_le : r₁.length ≤ T.length := by
      rw [hT_eq, Walk.length_append, Walk.length_append]
      omega
    exact (isPath_getVert_injOn hT.isPath (Nat.zero_le _) hlen_le (hget0.trans hget1.symm)).symm
  have hr₁_nil : r₁ = .nil := by
    cases r₁ with
    | nil => rfl
    | cons _ _ => simp at hr₁_len
  have hT_start : T = Walk.cons hadj r₂ := by
    rw [hT_eq, hr₁_nil, Walk.nil_append]
    simp [q, Adj.toWalk]
  exact ⟨b, T, hT, by simp [hT_start]⟩

/-- The far `3⁺`-endpoint of the unique strong maximal thread leaving `v` via neighbor `u`. -/
noncomputable def incidentEnd (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) (u : G.neighborFinset v) : V :=
  (exists_strongThread_with_firstStep hconn hmin hthree hnocyc hv u.2).choose

/-- The unique strong maximal thread leaving `v` via neighbor `u`. -/
noncomputable def incidentWalk (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) (u : G.neighborFinset v) :
    G.Walk v (incidentEnd hconn hmin hthree hnocyc hv u) :=
  (exists_strongThread_with_firstStep hconn hmin hthree hnocyc hv u.2).choose_spec.choose

/-- The length `t_i = |E(T_i)|` of the incident strong maximal thread `incidentWalk` for neighbor
`u`. -/
noncomputable def incidentLen (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) (u : G.neighborFinset v) : ℕ :=
  (incidentWalk hconn hmin hthree hnocyc hv u).length

/-- Definitional expansion of `incidentLen`. -/
theorem incidentLen_def (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) (u : G.neighborFinset v) :
    incidentLen hconn hmin hthree hnocyc hv u =
      (incidentWalk hconn hmin hthree hnocyc hv u).length := by
  rfl

/-- `incidentWalk` is a strong thread. -/
theorem incidentWalk_isStrongThread (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) (u : G.neighborFinset v) :
    IsStrongThread G (incidentWalk hconn hmin hthree hnocyc hv u) :=
  (exists_strongThread_with_firstStep hconn hmin hthree hnocyc hv u.2).choose_spec.choose_spec.1

/-- The first step of `incidentWalk` from `v` is `u.1`. -/
theorem incidentWalk_getVert_one (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) (u : G.neighborFinset v) :
    (incidentWalk hconn hmin hthree hnocyc hv u).getVert 1 = u.1 :=
  (exists_strongThread_with_firstStep hconn hmin hthree hnocyc hv u.2).choose_spec.choose_spec.2

/-- The far endpoint `incidentEnd` of an incident strong thread is distinct from `v`. -/
theorem incidentEnd_ne (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) (u : G.neighborFinset v) :
    incidentEnd hconn hmin hthree hnocyc hv u ≠ v :=
  (incidentWalk_isStrongThread hconn hmin hthree hnocyc hv u).ne.symm

/-- The far endpoint `incidentEnd` of an incident strong thread has degree at least `3`. -/
theorem three_le_degree_incidentEnd (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) (u : G.neighborFinset v) :
    3 ≤ G.degree (incidentEnd hconn hmin hthree hnocyc hv u) :=
  (incidentWalk_isStrongThread hconn hmin hthree hnocyc hv u).three_le_degree_snd

/-- Every incident strong thread has length at least `1`. -/
theorem one_le_incidentLen (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) (u : G.neighborFinset v) :
    1 ≤ incidentLen hconn hmin hthree hnocyc hv u :=
  (incidentWalk_isStrongThread hconn hmin hthree hnocyc hv u).length_pos

/-- Any strong thread starting at `v` with first step `u.1` equals `incidentWalk` up to the far
endpoint. -/
theorem strongThread_eq_incidentWalk (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) (u : G.neighborFinset v)
    {x : V} {p : G.Walk v x} (hp : IsStrongThread G p) (hstep : p.getVert 1 = u.1) :
    (⟨x, p⟩ : Σ y, G.Walk v y) =
      ⟨incidentEnd hconn hmin hthree hnocyc hv u,
        incidentWalk hconn hmin hthree hnocyc hv u⟩ :=
  strongThread_eq_of_getVert_one_eq hp (incidentWalk_isStrongThread hconn hmin hthree hnocyc hv u)
    (hstep.trans (incidentWalk_getVert_one hconn hmin hthree hnocyc hv u).symm)

/-! ### 3. Disjointness and Coincident Far Ends -/

/-- Internal vertices of `incidentWalk` for distinct neighbors `u₁ ≠ u₂` of `v` do not lie on
the support of the other thread. -/
theorem notMem_support_of_mem_walkInternalVerts_incidentWalk (hconn : G.Connected)
    (hmin : ∀ w, 2 ≤ G.degree w) (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {u₁ u₂ : G.neighborFinset v} (hne : u₁ ≠ u₂) {w : V}
    (hw : w ∈ walkInternalVerts (incidentWalk hconn hmin hthree hnocyc hv u₁)) :
    w ∉ (incidentWalk hconn hmin hthree hnocyc hv u₂).support := by
  intro hw₂
  let p₁ := incidentWalk hconn hmin hthree hnocyc hv u₁
  let p₂ := incidentWalk hconn hmin hthree hnocyc hv u₂
  have h1 := incidentWalk_isStrongThread hconn hmin hthree hnocyc hv u₁
  have h2 := incidentWalk_isStrongThread hconn hmin hthree hnocyc hv u₂
  obtain ⟨hedge, hcase⟩ := strongThread_edgeSet_eq_of_mem_walkInternalVerts h1 h2 hw hw₂
  rcases hcase with ⟨_, _⟩ | ⟨hrev, _⟩
  · have hmem1 : s(v, u₁.1) ∈ p₁.edgeSet := by
      have hm := (walk_adj_getVert_succ_and_mem_edges p₁ (j := 0) h1.length_pos).2
      rw [Walk.getVert_zero, zero_add,
        incidentWalk_getVert_one hconn hmin hthree hnocyc hv u₁] at hm
      exact hm
    have hmem2 : s(v, u₁.1) ∈ p₂.edgeSet := hedge.symm ▸ hmem1
    have hstep := mem_edgeSet_start_adj_eq_of_isPath h2.isPath hmem2
    rw [incidentWalk_getVert_one hconn hmin hthree hnocyc hv u₂] at hstep
    exact hne (Subtype.ext hstep)
  · exact h1.ne hrev

/-- Distinct neighbors `u₁ ≠ u₂` of `v` yield disjoint internal vertex sets for their incident
strong maximal threads. -/
theorem disjoint_walkInternalVerts_incidentWalk (hconn : G.Connected)
    (hmin : ∀ w, 2 ≤ G.degree w) (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {u₁ u₂ : G.neighborFinset v} (hne : u₁ ≠ u₂) :
    Disjoint (walkInternalVerts (incidentWalk hconn hmin hthree hnocyc hv u₁))
      (walkInternalVerts (incidentWalk hconn hmin hthree hnocyc hv u₂)) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  have h1 := incidentWalk_isStrongThread hconn hmin hthree hnocyc hv u₁
  have h2 := incidentWalk_isStrongThread hconn hmin hthree hnocyc hv u₂
  have hsupp := ((mem_walkInternalVerts_iff_of_isPath h2.isPath).mp hw₂).1
  exact notMem_support_of_mem_walkInternalVerts_incidentWalk hconn hmin hthree hnocyc hv hne hw₁
    hsupp

/-- Distinct neighbors `u₁ ≠ u₂` of `v` yield disjoint edge sets for their incident strong maximal
threads. -/
theorem disjoint_edges_incidentWalk [DecidableEq V] (hconn : G.Connected)
    (hmin : ∀ w, 2 ≤ G.degree w) (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {u₁ u₂ : G.neighborFinset v} (hne : u₁ ≠ u₂) :
    Disjoint (incidentWalk hconn hmin hthree hnocyc hv u₁).edges.toFinset
      (incidentWalk hconn hmin hthree hnocyc hv u₂).edges.toFinset := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rw [List.mem_toFinset] at he₁ he₂
  induction e using Sym2.ind with
  | _ x y =>
    let p₁ := incidentWalk hconn hmin hthree hnocyc hv u₁
    let p₂ := incidentWalk hconn hmin hthree hnocyc hv u₂
    have h1 := incidentWalk_isStrongThread hconn hmin hthree hnocyc hv u₁
    have h2 := incidentWalk_isStrongThread hconn hmin hthree hnocyc hv u₂
    have hx_supp₁ : x ∈ p₁.support := Walk.fst_mem_support_of_mem_edges p₁ he₁
    have hy_supp₁ : y ∈ p₁.support := Walk.snd_mem_support_of_mem_edges p₁ he₁
    have hx_supp₂ : x ∈ p₂.support := Walk.fst_mem_support_of_mem_edges p₂ he₂
    have hy_supp₂ : y ∈ p₂.support := Walk.snd_mem_support_of_mem_edges p₂ he₂
    by_cases hx_int : x ∈ walkInternalVerts p₁
    · exact notMem_support_of_mem_walkInternalVerts_incidentWalk hconn hmin hthree hnocyc hv hne
        hx_int hx_supp₂
    · by_cases hy_int : y ∈ walkInternalVerts p₁
      · exact notMem_support_of_mem_walkInternalVerts_incidentWalk hconn hmin hthree hnocyc hv hne
          hy_int hy_supp₂
      · rw [mem_walkInternalVerts_iff_of_isPath h1.isPath] at hx_int hy_int
        push Not at hx_int hy_int
        have hxy_ne : x ≠ y := G.ne_of_adj (p₁.edges_subset_edgeSet he₁)
        have hx_end := hx_int hx_supp₁
        have hy_end' := hy_int hy_supp₁
        have hvu₁_mem : s(v, incidentEnd hconn hmin hthree hnocyc hv u₁) ∈ p₂.edgeSet := by
          by_cases hxv : x = v
          · subst hxv
            have hy_e : y = incidentEnd hconn hmin hthree hnocyc hv u₁ :=
              hy_end' (fun hy ↦ hxy_ne hy.symm)
            subst hy_e
            exact he₂
          · have hx_e : x = incidentEnd hconn hmin hthree hnocyc hv u₁ := hx_end hxv
            have hyv : y = v := by
              by_contra hyv'
              exact hxy_ne (hx_e.trans (hy_end' hyv').symm)
            subst hx_e hyv
            rwa [Sym2.eq_swap]
        have hu₁_eq : incidentEnd hconn hmin hthree hnocyc hv u₁ = p₁.getVert 1 :=
          mem_edgeSet_start_adj_eq_of_isPath h1.isPath (by
            by_cases hxv : x = v
            · subst hxv
              have hy_e : y = incidentEnd hconn hmin hthree hnocyc hv u₁ :=
                hy_end' (fun hy ↦ hxy_ne hy.symm)
              subst hy_e
              exact he₁
            · have hx_e : x = incidentEnd hconn hmin hthree hnocyc hv u₁ := hx_end hxv
              have hyv : y = v := by
                by_contra hyv'
                exact hxy_ne (hx_e.trans (hy_end' hyv').symm)
              subst hx_e hyv
              rwa [Sym2.eq_swap])
        rw [incidentWalk_getVert_one hconn hmin hthree hnocyc hv u₁] at hu₁_eq
        rw [hu₁_eq] at hvu₁_mem
        have hu₂_eq := mem_edgeSet_start_adj_eq_of_isPath h2.isPath hvu₁_mem
        rw [incidentWalk_getVert_one hconn hmin hthree hnocyc hv u₂] at hu₂_eq
        exact hne (Subtype.ext hu₂_eq)

/-- If two distinct incident strong maximal threads at `v` share the same far endpoint
(`x_i = x_j`), then the sum of their lengths is at least `3` (because two distinct length-`1`
threads cannot share both endpoints in a simple graph). -/
theorem three_le_add_incidentLen_of_end_eq (hconn : G.Connected)
    (hmin : ∀ w, 2 ≤ G.degree w) (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {u₁ u₂ : G.neighborFinset v} (hne : u₁ ≠ u₂)
    (hend : incidentEnd hconn hmin hthree hnocyc hv u₁ =
      incidentEnd hconn hmin hthree hnocyc hv u₂) :
    3 ≤ incidentLen hconn hmin hthree hnocyc hv u₁ +
      incidentLen hconn hmin hthree hnocyc hv u₂ := by
  have hl1 := one_le_incidentLen hconn hmin hthree hnocyc hv u₁
  have hl2 := one_le_incidentLen hconn hmin hthree hnocyc hv u₂
  by_contra hlt
  have h1 : (incidentWalk hconn hmin hthree hnocyc hv u₁).length = 1 := by
    rw [← incidentLen_def]; omega
  have h2 : (incidentWalk hconn hmin hthree hnocyc hv u₂).length = 1 := by
    rw [← incidentLen_def]; omega
  have he1 : u₁.1 = incidentEnd hconn hmin hthree hnocyc hv u₁ := by
    rw [← incidentWalk_getVert_one hconn hmin hthree hnocyc hv u₁, ← h1]
    exact Walk.getVert_length _
  have he2 : u₂.1 = incidentEnd hconn hmin hthree hnocyc hv u₂ := by
    rw [← incidentWalk_getVert_one hconn hmin hthree hnocyc hv u₂, ← h2]
    exact Walk.getVert_length _
  exact hne (Subtype.ext (he1.trans (hend.trans he2.symm)))

/-! ### 4. Deleted Vertex and Edge Bookkeeping for Star Replacement -/

/-- The subset of vertices consisting of `v` together with the internal vertices of the incident
strong maximal threads indexed by `S : Finset (G.neighborFinset v)`. -/
noncomputable def deletedSubVerts (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) (S : Finset (G.neighborFinset v)) : Finset V :=
  let := Classical.decEq V
  insert v (S.biUnion fun u ↦ walkInternalVerts (incidentWalk hconn hmin hthree hnocyc hv u))

/-- Definitional expansion of `deletedSubVerts`. -/
theorem deletedSubVerts_def (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) (S : Finset (G.neighborFinset v)) :
    deletedSubVerts hconn hmin hthree hnocyc hv S =
      let := Classical.decEq V
      insert v (S.biUnion fun u ↦ walkInternalVerts (incidentWalk hconn hmin hthree hnocyc hv u)) :=
  by rfl

/-- Membership characterization for `deletedSubVerts`. -/
theorem mem_deletedSubVerts (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {S : Finset (G.neighborFinset v)} {w : V} :
    w ∈ deletedSubVerts hconn hmin hthree hnocyc hv S ↔
      w = v ∨ ∃ u ∈ S, w ∈ walkInternalVerts (incidentWalk hconn hmin hthree hnocyc hv u) := by
  let := Classical.decEq V
  rw [deletedSubVerts_def, Finset.mem_insert, Finset.mem_biUnion]

/-- Cardinality of `deletedSubVerts`: deleting `v` and the interiors of the incident threads in `S`
removes `1 + ∑ u ∈ S, (incidentLen u - 1)` vertices. -/
theorem card_deletedSubVerts (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) (S : Finset (G.neighborFinset v)) :
    (deletedSubVerts hconn hmin hthree hnocyc hv S).card =
      1 + ∑ u ∈ S, (incidentLen hconn hmin hthree hnocyc hv u - 1) := by
  let := Classical.decEq V
  have hv_not :
      v ∉ S.biUnion (fun u ↦ walkInternalVerts (incidentWalk hconn hmin hthree hnocyc hv u)) := by
    rw [Finset.mem_biUnion]
    rintro ⟨u, _, hvu⟩
    exact start_notMem_walkInternalVerts
      (incidentWalk_isStrongThread hconn hmin hthree hnocyc hv u).isPath hvu
  have hdisj : (S : Set (G.neighborFinset v)).PairwiseDisjoint
      (fun u ↦ walkInternalVerts (incidentWalk hconn hmin hthree hnocyc hv u)) := by
    intro u₁ _ u₂ _ hne
    exact disjoint_walkInternalVerts_incidentWalk hconn hmin hthree hnocyc hv hne
  rw [deletedSubVerts_def, Finset.card_insert_of_notMem hv_not, Finset.card_biUnion hdisj]
  have hcards : ∑ u ∈ S, (walkInternalVerts (incidentWalk hconn hmin hthree hnocyc hv u)).card =
      ∑ u ∈ S, (incidentLen hconn hmin hthree hnocyc hv u - 1) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact card_walkInternalVerts_of_isPath
      (incidentWalk_isStrongThread hconn hmin hthree hnocyc hv u).isPath
      (one_le_incidentLen hconn hmin hthree hnocyc hv u)
  rw [hcards]
  omega

/-- No far endpoint `incidentEnd u'` lies in `deletedSubVerts S`. -/
theorem incidentEnd_notMem_deletedSubVerts (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) (S : Finset (G.neighborFinset v))
    (u' : G.neighborFinset v) :
    incidentEnd hconn hmin hthree hnocyc hv u' ∉
      deletedSubVerts hconn hmin hthree hnocyc hv S := by
  rw [mem_deletedSubVerts, not_or]
  refine ⟨incidentEnd_ne hconn hmin hthree hnocyc hv u', ?_⟩
  rintro ⟨u, _, hmem⟩
  obtain ⟨i, hi0, hil, hget⟩ := mem_walkInternalVerts.mp hmem
  have h2 :=
    (incidentWalk_isStrongThread hconn hmin hthree hnocyc hv u).degree_getVert_eq_two hi0 hil
  have h3 := three_le_degree_incidentEnd hconn hmin hthree hnocyc hv u'
  rw [hget] at h2
  omega

/-- Every edge of `incidentWalk u` (`u ∈ S`) has at least one endpoint in `deletedSubVerts S`. -/
theorem mem_edgeSet_incidentWalk_hits_deletedSubVerts (hconn : G.Connected)
    (hmin : ∀ w, 2 ≤ G.degree w) (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {S : Finset (G.neighborFinset v)} {u : G.neighborFinset v}
    (hu : u ∈ S) {x y : V}
    (he : s(x, y) ∈ (incidentWalk hconn hmin hthree hnocyc hv u).edgeSet) :
    x ∈ deletedSubVerts hconn hmin hthree hnocyc hv S ∨
      y ∈ deletedSubVerts hconn hmin hthree hnocyc hv S := by
  let p := incidentWalk hconn hmin hthree hnocyc hv u
  have hp := incidentWalk_isStrongThread hconn hmin hthree hnocyc hv u
  have hxy_ne : x ≠ y := G.ne_of_adj (p.edges_subset_edgeSet he)
  have hx_supp : x ∈ p.support := Walk.fst_mem_support_of_mem_edges p he
  have hy_supp : y ∈ p.support := Walk.snd_mem_support_of_mem_edges p he
  by_cases hxv : x = v
  · exact Or.inl ((mem_deletedSubVerts hconn hmin hthree hnocyc hv).mpr (Or.inl hxv))
  · by_cases hyv : y = v
    · exact Or.inr ((mem_deletedSubVerts hconn hmin hthree hnocyc hv).mpr (Or.inl hyv))
    · by_cases hxe : x = incidentEnd hconn hmin hthree hnocyc hv u
      · have hye : y ≠ incidentEnd hconn hmin hthree hnocyc hv u :=
          fun hy ↦ hxy_ne (hxe.trans hy.symm)
        have hy_int := (mem_walkInternalVerts_iff_of_isPath hp.isPath).mpr ⟨hy_supp, hyv, hye⟩
        exact Or.inr
          ((mem_deletedSubVerts hconn hmin hthree hnocyc hv).mpr (Or.inr ⟨u, hu, hy_int⟩))
      · have hx_int := (mem_walkInternalVerts_iff_of_isPath hp.isPath).mpr ⟨hx_supp, hxv, hxe⟩
        exact Or.inl
          ((mem_deletedSubVerts hconn hmin hthree hnocyc hv).mpr (Or.inr ⟨u, hu, hx_int⟩))

/-- The full set of deleted vertices (`v` and all internal vertices of incident strong threads at
`v`) during star/triangular/triangle--star replacement. -/
noncomputable def removedVerts (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) : Finset V :=
  deletedSubVerts hconn hmin hthree hnocyc hv Finset.univ

/-- Definitional expansion of `removedVerts`. -/
theorem removedVerts_def (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) :
    removedVerts hconn hmin hthree hnocyc hv =
      deletedSubVerts hconn hmin hthree hnocyc hv Finset.univ := by
  rfl

/-- An edge `G.Adj x y` hits `removedVerts hv` if and only if it belongs to `incidentWalk u` for
some neighbor `u` of `v`. -/
theorem adj_hits_removedVerts_iff (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {x y : V} (hxy : G.Adj x y) :
    (x ∈ removedVerts hconn hmin hthree hnocyc hv ∨
        y ∈ removedVerts hconn hmin hthree hnocyc hv) ↔
      ∃ u : G.neighborFinset v,
        s(x, y) ∈ (incidentWalk hconn hmin hthree hnocyc hv u).edgeSet := by
  constructor
  · have hit : ∀ {a b : V}, G.Adj a b → a ∈ removedVerts hconn hmin hthree hnocyc hv →
        ∃ u : G.neighborFinset v,
          s(a, b) ∈ (incidentWalk hconn hmin hthree hnocyc hv u).edgeSet := by
      intro a b hab ha
      rw [removedVerts_def, mem_deletedSubVerts] at ha
      rcases ha with ha_eq | ⟨u, _, ha_int⟩
      · let u : G.neighborFinset v := ⟨b, (mem_neighborFinset G v b).mpr (ha_eq ▸ hab)⟩
        have hu_len := one_le_incidentLen hconn hmin hthree hnocyc hv u
        have hm := (walk_adj_getVert_succ_and_mem_edges
          (incidentWalk hconn hmin hthree hnocyc hv u) (j := 0) hu_len).2
        rw [Walk.getVert_zero, zero_add,
          incidentWalk_getVert_one hconn hmin hthree hnocyc hv u] at hm
        exact ⟨u, ha_eq ▸ hm⟩
      · exact ⟨u, isThread_adj_mem_edgeSet_of_mem_walkInternalVerts
          (incidentWalk_isStrongThread hconn hmin hthree hnocyc hv u).isThread ha_int hab⟩
    rintro (hx | hy)
    · exact hit hxy hx
    · obtain ⟨u, hu⟩ := hit hxy.symm hy
      exact ⟨u, by simpa [Sym2.eq_swap] using hu⟩
  · rintro ⟨u, hu⟩
    exact mem_edgeSet_incidentWalk_hits_deletedSubVerts hconn hmin hthree hnocyc hv
      (Finset.mem_univ u) hu

/-- If an old vertex `x ∉ removedVerts hv` is adjacent in `G` to a deleted vertex
`y ∈ removedVerts hv`, then `x` is the far endpoint `incidentEnd u` of the incident strong thread
containing `s(x, y)`. -/
theorem mem_incidentWalk_end_of_adj_removedVerts (hconn : G.Connected)
    (hmin : ∀ w, 2 ≤ G.degree w) (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {x y : V} (hxy : G.Adj x y)
    (hx : x ∉ removedVerts hconn hmin hthree hnocyc hv)
    (hy : y ∈ removedVerts hconn hmin hthree hnocyc hv) :
    ∃ u : G.neighborFinset v,
      x = incidentEnd hconn hmin hthree hnocyc hv u ∧
        s(x, y) ∈ (incidentWalk hconn hmin hthree hnocyc hv u).edgeSet := by
  obtain ⟨u, hu⟩ := (adj_hits_removedVerts_iff hconn hmin hthree hnocyc hv hxy).mp (Or.inr hy)
  refine ⟨u, ?_, hu⟩
  have hp := incidentWalk_isStrongThread hconn hmin hthree hnocyc hv u
  have hx_supp := Walk.fst_mem_support_of_mem_edges _ hu
  have hxv : x ≠ v := fun h ↦
    hx ((mem_deletedSubVerts hconn hmin hthree hnocyc hv).mpr (Or.inl h))
  have hx_not_int : x ∉ walkInternalVerts (incidentWalk hconn hmin hthree hnocyc hv u) := fun h ↦
    hx ((mem_deletedSubVerts hconn hmin hthree hnocyc hv).mpr (Or.inr ⟨u, Finset.mem_univ u, h⟩))
  by_contra hxe
  exact hx_not_int ((mem_walkInternalVerts_iff_of_isPath hp.isPath).mpr ⟨hx_supp, hxv, hxe⟩)

end IncidentThreads

/-! ### 5. Double Counting for Discharging -/

section DischargingDoubleCounting

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The number of degree-`2` vertices equals `∑ E ∈ strongThreadEdgeSets G, (E.card - 1)`. -/
theorem card_degree_eq_two_eq_sum_strongThreadEdgeSets (hconn : G.Connected)
    (hmin : ∀ w, 2 ≤ G.degree w) (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G) :
    (Finset.univ.filter fun z : V ↦ G.degree z = 2).card =
      ∑ E ∈ strongThreadEdgeSets G, (E.card - 1) := by
  classical
  let D₂ : Finset V := Finset.univ.filter fun z : V ↦ G.degree z = 2
  let f : V → Finset (Sym2 V) := fun z ↦
    if hz : G.degree z = 2 then
      (existsUnique_strongThreadEdgeSet_of_degree_eq_two hconn hmin hthree hnocyc hz).choose
    else ∅
  have hf_maps : (D₂ : Set V).MapsTo f (strongThreadEdgeSets G) := by
    intro z hz
    have hdz : G.degree z = 2 := (Finset.mem_filter.mp hz).2
    simpa [f, hdz] using
      (existsUnique_strongThreadEdgeSet_of_degree_eq_two
        hconn hmin hthree hnocyc hdz).choose_spec.1.1
  rw [Finset.card_eq_sum_card_fiberwise hf_maps]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  obtain ⟨a, b, p, hp, hE_eq⟩ := mem_strongThreadEdgeSets.mp hE
  have hfiber : D₂.filter (fun z ↦ f z = E) = walkInternalVerts p := by
    ext z
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hzD, hfz⟩
      have hdz : G.degree z = 2 := (Finset.mem_filter.mp hzD).2
      have hfz_eq : f z =
          (existsUnique_strongThreadEdgeSet_of_degree_eq_two
            hconn hmin hthree hnocyc hdz).choose := by
        simp only [f, hdz, ↓reduceDIte]
      have hspec := (existsUnique_strongThreadEdgeSet_of_degree_eq_two
        hconn hmin hthree hnocyc hdz).choose_spec.1.2
      have hEz : ((existsUnique_strongThreadEdgeSet_of_degree_eq_two
          hconn hmin hthree hnocyc hdz).choose : Set (Sym2 V)) = E := by
        rw [← hfz_eq, hfz]
      obtain ⟨a', b', p', hp', hEp', hz_int'⟩ := hspec
      have hz_supp' := ((mem_walkInternalVerts_iff_of_isPath hp'.isPath).mp hz_int').1
      have hpos' : 1 ≤ p'.length := hp'.length_pos
      have hz_mem_edges' : ∃ e ∈ p'.edges, z ∈ e :=
        (p'.mem_support_iff_exists_mem_edges_of_not_nil
          (fun h ↦ by cases h; simp at hpos')).mp hz_supp'
      obtain ⟨e, he_p', hze⟩ := hz_mem_edges'
      have he_p : e ∈ p.edges := by
        have he_E : e ∈ (E : Set (Sym2 V)) := by
          rw [← hEz, hEp']
          exact he_p'
        rw [← Walk.mem_edgeSet, ← hE_eq]
        exact he_E
      have hz_supp : z ∈ p.support := Walk.mem_support_of_mem_edges he_p hze
      have hza : z ≠ a := fun h ↦ by have := hp.three_le_degree_fst; subst h; omega
      have hzb : z ≠ b := fun h ↦ by have := hp.three_le_degree_snd; subst h; omega
      exact (mem_walkInternalVerts_iff_of_isPath hp.isPath).mpr ⟨hz_supp, hza, hzb⟩
    · intro hz_int
      obtain ⟨i, hi0, hil, hget⟩ := mem_walkInternalVerts.mp hz_int
      have hdz : G.degree z = 2 := hget ▸ hp.degree_getVert_eq_two hi0 hil
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hdz⟩, ?_⟩
      have huniq := (existsUnique_strongThreadEdgeSet_of_degree_eq_two
        hconn hmin hthree hnocyc hdz).choose_spec.2 E ⟨hE, a, b, p, hp, hE_eq, hz_int⟩
      simp only [f, hdz, ↓reduceDIte]
      exact huniq.symm
  rw [hfiber, card_walkInternalVerts_of_isPath hp.isPath hp.length_pos,
    hp.card_eq_length_of_coe_eq_edgeSet hE_eq]

/-- Summing `t - 1` over all incident strong maximal threads at all `3⁺`-vertices counts every
degree-`2` vertex twice. -/
theorem sum_threePlus_incidentLen_sub_one_eq_two_mul_card_degree_eq_two (hconn : G.Connected)
    (hmin : ∀ w, 2 ≤ G.degree w) (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G) :
    ∑ v : {w : V // 3 ≤ G.degree w}, ∑ u : G.neighborFinset v.1,
        (incidentLen hconn hmin hthree hnocyc v.2 u - 1) =
      2 * (Finset.univ.filter fun z : V ↦ G.degree z = 2).card := by
  classical
  let I := Σ v : {w : V // 3 ≤ G.degree w}, G.neighborFinset v.1
  let φ : I → Finset (Sym2 V) := fun x ↦
    (incidentWalk hconn hmin hthree hnocyc x.1.2 x.2).edges.toFinset
  have hmaps : ((Finset.univ : Finset I) : Set I).MapsTo φ (strongThreadEdgeSets G) := by
    intro x _
    exact (incidentWalk_isStrongThread hconn hmin hthree hnocyc x.1.2 x.2).mem_strongThreadEdgeSets
  have hlen_eq : ∀ x : I,
      incidentLen hconn hmin hthree hnocyc x.1.2 x.2 - 1 = (φ x).card - 1 := fun x ↦ by
    rw [incidentLen_def,
      (incidentWalk_isStrongThread hconn hmin hthree hnocyc x.1.2 x.2).card_edges_eq_length]
  have hsig :
      (∑ v : {w : V // 3 ≤ G.degree w}, ∑ u : G.neighborFinset v.1,
          (incidentLen hconn hmin hthree hnocyc v.2 u - 1)) =
        ∑ x : I, (incidentLen hconn hmin hthree hnocyc x.1.2 x.2 - 1) :=
    (Fintype.sum_sigma (f := fun x : I ↦
      incidentLen hconn hmin hthree hnocyc x.1.2 x.2 - 1)).symm
  rw [hsig]
  have hsum_congr :
      ∑ x : I, (incidentLen hconn hmin hthree hnocyc x.1.2 x.2 - 1) =
        ∑ x : I, ((φ x).card - 1) :=
    Finset.sum_congr rfl fun x _ ↦ hlen_eq x
  rw [hsum_congr, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) hmaps]
  have hfib_sum :
      (∑ E ∈ strongThreadEdgeSets G, ∑ x ∈ Finset.univ.filter (fun y : I ↦ φ y = E),
          ((φ x).card - 1)) =
        ∑ E ∈ strongThreadEdgeSets G, 2 * (E.card - 1) := by
    refine Finset.sum_congr rfl fun E hE ↦ ?_
    have hcongr_inner :
        (∑ x ∈ Finset.univ.filter (fun y : I ↦ φ y = E), ((φ x).card - 1)) =
          ∑ _x ∈ Finset.univ.filter (fun y : I ↦ φ y = E), (E.card - 1) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr_inner, Finset.sum_const, smul_eq_mul]
    congr 1
    obtain ⟨a, b, p, hp, hE_eq⟩ := mem_strongThreadEdgeSets.mp hE
    let va : {w : V // 3 ≤ G.degree w} := ⟨a, hp.three_le_degree_fst⟩
    let vb : {w : V // 3 ≤ G.degree w} := ⟨b, hp.three_le_degree_snd⟩
    let ua : G.neighborFinset a := ⟨p.getVert 1, (mem_neighborFinset G a _).mpr (by
      simpa only [Walk.getVert_zero] using
        (walk_adj_getVert_succ_and_mem_edges p (j := 0) hp.length_pos).1)⟩
    let ub : G.neighborFinset b := ⟨p.reverse.getVert 1, (mem_neighborFinset G b _).mpr (by
      simpa only [Walk.getVert_zero] using (walk_adj_getVert_succ_and_mem_edges p.reverse
        (j := 0) (by rw [Walk.length_reverse]; exact hp.length_pos)).1)⟩
    let xa : I := ⟨va, ua⟩
    let xb : I := ⟨vb, ub⟩
    have hne_ab : xa ≠ xb := fun h ↦ hp.ne (congrArg (fun z : I ↦ z.1.1) h)
    have hpair : Finset.univ.filter (fun y : I ↦ φ y = E) = {xa, xb} := by
      ext y
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and]
      constructor
      · intro hy
        rcases y with ⟨⟨v, hv⟩, u⟩
        have hy_set : ((incidentWalk hconn hmin hthree hnocyc hv u).edges.toFinset : Set (Sym2 V)) =
            p.edgeSet := by
          change (φ ⟨⟨v, hv⟩, u⟩ : Set (Sym2 V)) = p.edgeSet
          rw [hy, hE_eq]
        have he_inc : s(v, u.1) ∈ (incidentWalk hconn hmin hthree hnocyc hv u).edgeSet := by
          have hm := (walk_adj_getVert_succ_and_mem_edges
            (incidentWalk hconn hmin hthree hnocyc hv u) (j := 0)
            (one_le_incidentLen hconn hmin hthree hnocyc hv u)).2
          rw [Walk.getVert_zero, zero_add,
            incidentWalk_getVert_one hconn hmin hthree hnocyc hv u] at hm
          exact hm
        have he_p : s(v, u.1) ∈ p.edgeSet := by
          have h1 : s(v, u.1) ∈
              ((incidentWalk hconn hmin hthree hnocyc hv u).edges.toFinset : Set (Sym2 V)) := by
            simpa [List.mem_toFinset] using he_inc
          rwa [hy_set] at h1
        have hv_supp : v ∈ p.support := Walk.fst_mem_support_of_mem_edges p he_p
        have hv_not_int : v ∉ walkInternalVerts p := by
          intro h
          obtain ⟨i, hi0, hil, hget⟩ := mem_walkInternalVerts.mp h
          have := hp.degree_getVert_eq_two hi0 hil
          rw [hget] at this
          omega
        have hva_or_b : v = a ∨ v = b := by
          by_contra hne
          push Not at hne
          exact hv_not_int ((mem_walkInternalVerts_iff_of_isPath hp.isPath).mpr
            ⟨hv_supp, hne.1, hne.2⟩)
        rcases hva_or_b with rfl | rfl
        · left
          have hu_eq := mem_edgeSet_start_adj_eq_of_isPath hp.isPath he_p
          have hua_eq : u = ua := Subtype.ext hu_eq
          subst hua_eq
          rfl
        · right
          have he_rev : s(v, u.1) ∈ p.reverse.edgeSet := by rwa [Walk.edgeSet_reverse]
          have hu_eq := mem_edgeSet_start_adj_eq_of_isPath hp.reverse.isPath he_rev
          have hub_eq : u = ub := Subtype.ext hu_eq
          subst hub_eq
          rfl
      · rintro (rfl | rfl)
        · have heq := strongThread_eq_incidentWalk hconn hmin hthree hnocyc
            hp.three_le_degree_fst ua hp rfl
          have hwalks : p.edgeSet =
              (incidentWalk hconn hmin hthree hnocyc hp.three_le_degree_fst ua).edgeSet :=
            congrArg (fun z : Σ y, G.Walk a y ↦ z.2.edgeSet) heq
          change (φ xa : Finset (Sym2 V)) = E
          rw [← Finset.coe_inj, hE_eq, hwalks]
          change (((incidentWalk hconn hmin hthree hnocyc
            hp.three_le_degree_fst ua).edges.toFinset : Finset (Sym2 V)) : Set (Sym2 V)) = _
          rw [List.coe_toFinset]
          rfl
        · have heq := strongThread_eq_incidentWalk hconn hmin hthree hnocyc
            hp.three_le_degree_snd ub hp.reverse rfl
          have hwalks : p.reverse.edgeSet =
              (incidentWalk hconn hmin hthree hnocyc hp.three_le_degree_snd ub).edgeSet :=
            congrArg (fun z : Σ y, G.Walk b y ↦ z.2.edgeSet) heq
          change (φ xb : Finset (Sym2 V)) = E
          rw [← Finset.coe_inj, hE_eq, ← Walk.edgeSet_reverse p, hwalks]
          change (((incidentWalk hconn hmin hthree hnocyc
            hp.three_le_degree_snd ub).edges.toFinset : Finset (Sym2 V)) : Set (Sym2 V)) = _
          rw [List.coe_toFinset]
          rfl
    rw [hpair, Finset.card_pair hne_ab]
  rw [hfib_sum, ← Finset.mul_sum,
    card_degree_eq_two_eq_sum_strongThreadEdgeSets hconn hmin hthree hnocyc]

end DischargingDoubleCounting

end Papers.arxiv_2608_15257
