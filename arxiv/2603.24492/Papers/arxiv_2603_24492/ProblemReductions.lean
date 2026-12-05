module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kratsch, "A faster polynomial-space
   algorithm for Hamiltonian cycle parameterized by treedepth", arXiv:2603.24492v1,
   https://arxiv.org/abs/2603.24492v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2603_24492.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Combinatorial Reductions to Partial Cycle Cover

This module formalizes the combinatorial reductions underlying Corollary
`\label{corollary:main:applications}` (`main.tex:167-170`) of Stefan Kratsch, *"A faster
polynomial-space algorithm for Hamiltonian cycle parameterized by treedepth"* (`arXiv:2603.24492`):

* Exact equivalence between simple cycles of length `ℓ ≥ 3` and 1-component partial cycle covers on
  `ℓ` vertices (`mem_partialCycleCovers_one_of_isCycle`,
  `exists_cycle_of_mem_partialCycleCovers_one`,
  `exists_isCycle_length_eq_iff_hasPartialCycleCover_one`).
* Reductions to Partial Cycle Cover (preserving or increasing elimination-forest depth by at most
  `1`) for all five problems in Corollary `corollary:main:applications`:
  Hamiltonian Cycle (`hasHamiltonianCycle_iff_hasPartialCycleCover`),
  Min Cycle Cover (`hasMinCycleCover_iff_hasPartialCycleCover`),
  Long Cycle (`hasLongCycle_iff_exists_hasPartialCycleCover`),
  Hamiltonian Path (unrooted `hasHamiltonianPath_iff_hasPartialCycleCover` and `s`-`t`
  `hasSTHamiltonianPath_iff_hasPartialCycleCover`), and
  Long Path (`hasLongPath_iff_hasPartialCycleCover`).
-/

public section

namespace Papers.arxiv_2603_24492

open Finset

/-! ### Part 3: Cycle ↔ 1-component cover and Corollary `corollary:main:applications` reductions -/

section ProblemReductions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Decision predicate for **Hamiltonian Cycle** (Mathlib `SimpleGraph.Walk.IsHamiltonianCycle`). -/
@[expose]
def HasHamiltonianCycle (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle

/-- Decision predicate for **Hamiltonian Path** (unrooted, `SimpleGraph.Walk.IsHamiltonian`). -/
@[expose]
def HasHamiltonianPath (G : SimpleGraph V) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian

/-- Decision predicate for **`s`-`t` Hamiltonian Path**. -/
@[expose]
def HasSTHamiltonianPath (G : SimpleGraph V) (s t : V) : Prop :=
  ∃ p : G.Walk s t, p.IsHamiltonian

/-- Decision predicate for **Long Cycle**: whether `G` has a simple cycle of length at least `ℓ`. -/
@[expose]
def HasLongCycle (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ℓ ≤ p.length

/-- Decision predicate for **Long Path**: whether `G` has a simple path on `ℓ` vertices
(equivalently, on at least `ℓ` vertices; for `ℓ = 0`, trivially true as in
`Cslib.Complexity.LongPath`). -/
@[expose]
def HasLongPath (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  ℓ = 0 ∨ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length + 1 = ℓ

/-- Decision predicate for **Min Cycle Cover**: whether all vertices of `G` can be covered by at
most `k` vertex-disjoint cycles. -/
@[expose]
def HasMinCycleCover (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  HasPartialCycleCover G k (Fintype.card V)

omit [Fintype V] [DecidableEq V] in
/-- Every simple path of length `≥ ℓ - 1` has a prefix path on exactly `ℓ` vertices. -/
theorem hasLongPath_iff_exists_ge (G : SimpleGraph V) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    HasLongPath G ℓ ↔ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ ℓ ≤ p.length + 1 := by
  constructor
  · rintro (rfl | ⟨u, v, p, hp, hlen⟩)
    · omega
    · exact ⟨u, v, p, hp, by omega⟩
  · rintro ⟨u, v, p, hp, hlen⟩
    right
    refine ⟨u, p.getVert (ℓ - 1), p.take (ℓ - 1), hp.take (ℓ - 1), ?_⟩
    rw [SimpleGraph.Walk.take_length]
    omega

omit [Fintype V] in
private theorem edges_rotate_perm {G : SimpleGraph V} {u v : V}
    (p : G.Walk u u) (hv : v ∈ p.support) : (p.rotate v hv).edges.Perm p.edges := by
  have h1 : (p.rotate v hv).edges = (p.dropUntil v hv).edges ++ (p.takeUntil v hv).edges := by
    unfold SimpleGraph.Walk.rotate
    exact SimpleGraph.Walk.edges_append _ _
  have h2 : p.edges = (p.takeUntil v hv).edges ++ (p.dropUntil v hv).edges := by
    conv_lhs => rw [← SimpleGraph.Walk.take_spec p hv]
    exact SimpleGraph.Walk.edges_append _ _
  rw [h1, h2]
  exact List.perm_append_comm

omit [Fintype V] [DecidableEq V] in
private theorem edges_getElem_eq_mk_getVert {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (i : ℕ) (hi : i < p.edges.length) :
    p.edges[i] = s(p.getVert i, p.getVert (i + 1)) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons hadj w ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [SimpleGraph.Walk.edges_cons, List.getElem_cons_succ,
        SimpleGraph.Walk.getVert_cons_succ]
      exact ih k (by simpa using hi)

/-- **Cycle to 1-component partial cycle cover**: the edge set of a simple cycle `p` is a
1-component partial cycle cover covering `p.length` vertices (`p.support.toFinset`). -/
theorem mem_partialCycleCovers_one_of_isCycle {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    p.edges.toFinset ∈ partialCycleCovers G 1 p.length := by
  let C := p.edges.toFinset
  have hCsub : C ⊆ G.edgeFinset := by
    intro e he
    exact SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hverts : edgeVerts C = p.support.toFinset := by
    ext x
    simp only [mem_edgeVerts, List.mem_toFinset, C]
    constructor
    · rintro ⟨e, he, hxe⟩
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact SimpleGraph.Walk.fst_mem_support_of_mem_edges p he
        · exact SimpleGraph.Walk.snd_mem_support_of_mem_edges p he
    · intro hx
      let q := p.rotate x hx
      have hq : q.IsCycle := hp.rotate hx
      cases hqf : q with
      | nil => exact False.elim (hq.ne_nil hqf)
      | cons hadj w =>
        rename_i y
        have heq_mem : s(x, y) ∈ q.edges := by simp [hqf]
        have hep_mem : s(x, y) ∈ p.edges := (edges_rotate_perm p hx).mem_iff.mp heq_mem
        exact ⟨s(x, y), hep_mem, Sym2.mem_mk_left x y⟩
  have hdeg : ∀ x : V, edgeDeg C x = 0 ∨ edgeDeg C x = 2 := by
    intro x
    by_cases hx : x ∈ p.support
    · right
      let q := p.rotate x hx
      have hq : q.IsCycle := hp.rotate hx
      have hlen : 3 ≤ q.length := hq.three_le_length
      have hC_eq : C = q.edges.toFinset := by
        ext e
        simp only [C, List.mem_toFinset]
        exact (edges_rotate_perm p hx).mem_iff.symm
      cases hqf : q with
      | nil => exact False.elim (hq.ne_nil hqf)
      | cons hadj1 w1 =>
        rename_i u₁
        cases hqr : q.reverse with
        | nil =>
          have := SimpleGraph.Walk.length_reverse q
          simp [hqr] at this; omega
        | cons hadj2 w2 =>
          rename_i u₂
          have hqnd : q.edges.Nodup := hq.edges_nodup
          have hedg_len : q.edges.length = q.length := SimpleGraph.Walk.length_edges q
          have hfirst : q.edges[0]'(by omega) = s(x, u₁) := by simp [hqf]
          have hlast : q.edges[q.edges.length - 1]'(by omega) = s(x, u₂) := by
            have hrev_eq : q.reverse.edges = q.edges.reverse := SimpleGraph.Walk.edges_reverse q
            have hrev0 : q.reverse.edges[0]'(by rw [hrev_eq, List.length_reverse]; omega) =
                s(x, u₂) := by simp [hqr]
            rw [← hrev0]
            simp [hrev_eq, List.getElem_reverse]
          have hne_edge : s(x, u₁) ≠ s(x, u₂) := by
            rw [← hfirst, ← hlast]
            intro h
            have := (List.Nodup.getElem_inj_iff hqnd).mp h
            omega
          have hfilt : (C.filter fun e => x ∈ e) = {s(x, u₁), s(x, u₂)} := by
            ext e
            simp only [mem_filter, hC_eq, List.mem_toFinset, mem_insert, mem_singleton]
            constructor
            · rintro ⟨he, hxe⟩
              -- `e` appears in `q.edges = s(x, u₁) :: w1.edges`
              rw [hqf, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
              rcases he with rfl | hew1
              · exact Or.inl rfl
              · -- `w1 : G.Walk u₁ x` is a path (`hq.support_nodup : (x :: w1.support).tail.Nodup`)
                -- so `x` only appears at the very end of `w1`, hence `e` must be the last edge!
                have hw1_nd : w1.support.Nodup := by
                  have := hq.support_nodup
                  simpa [hqf] using this
                have hw1_path : w1.IsPath := SimpleGraph.Walk.IsPath.mk' hw1_nd
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hew1
                have hlen_w1 : w1.edges.length = w1.length := SimpleGraph.Walk.length_edges w1
                have hi_lt : i < w1.length := hlen_w1 ▸ hi
                have hedge_i : w1.edges[i] = s(w1.getVert i, w1.getVert (i + 1)) :=
                  edges_getElem_eq_mk_getVert w1 i hi
                rw [hedge_i] at hxe ⊢
                have hx_last : w1.getVert w1.length = x := w1.getVert_length
                have hidx_eq : ∀ j ≤ w1.length, w1.getVert j = x → j = w1.length := by
                  intro j hj hjx
                  have h1 : w1.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) = x := by
                    rw [SimpleGraph.Walk.support_getElem_eq_getVert]; exact hjx
                  have h2 : w1.support[w1.length]'(by rw [SimpleGraph.Walk.length_support]; omega) =
                      x := by rw [SimpleGraph.Walk.support_getElem_eq_getVert]; exact hx_last
                  exact (List.Nodup.getElem_inj_iff hw1_nd).mp (h1.trans h2.symm)
                rcases Sym2.mem_iff.mp hxe with h | h
                · have := hidx_eq i (by omega) h.symm
                  omega
                · have hi_last : i + 1 = w1.length := hidx_eq (i + 1) (by omega) h.symm
                  have hq_last : q.edges[q.edges.length - 1]'(by omega) =
                      s(w1.getVert i, w1.getVert (i + 1)) := by
                    have hq_len : q.length = w1.length + 1 := by simp [hqf]
                    have : q.edges[q.edges.length - 1]'(by omega) = w1.edges[i]'hi := by
                      have h1 : q.edges.length - 1 = i + 1 := by omega
                      have h2 : q.edges[q.edges.length - 1]'(by omega) =
                          q.edges[i + 1]'(by omega) := by congr 1
                      rw [h2]
                      simp [hqf]
                    rw [this, hedge_i]
                  rw [← hq_last, hlast]
                  exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨by rw [← hfirst]; exact List.getElem_mem _, Sym2.mem_mk_left _ _⟩
              · exact ⟨by rw [← hlast]; exact List.getElem_mem _, Sym2.mem_mk_left _ _⟩
          rw [edgeDeg_eq_card_filter, hfilt, card_pair hne_edge]
    · left
      rw [edgeDeg_eq_zero_iff, hverts]
      simpa using hx
  have hcov : IsPartialCycleCover G C := ⟨hCsub, hdeg⟩
  have hcard : (edgeVerts C).card = p.length := by
    rw [hverts]
    have htail_eq : p.support.toFinset = p.support.tail.toFinset := by
      ext x
      simp only [List.mem_toFinset]
      cases hpf : p with
      | nil => exact False.elim (hp.ne_nil hpf)
      | cons hadj w =>
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_cons,
          or_iff_right_iff_imp]
        rintro rfl
        exact w.end_mem_support
    rw [htail_eq, List.toFinset_card_of_nodup hp.support_nodup, List.length_tail,
      SimpleGraph.Walk.length_support]
    omega
  have hconn : (coverGraph C).Connected := by
    have hv_mem : v ∈ edgeVerts C := by rw [hverts]; exact List.mem_toFinset.mpr p.start_mem_support
    refine { preconnected := fun a b => ?_, nonempty := ⟨⟨v, hv_mem⟩⟩ }
    -- Every vertex of `p.support` is reachable from `v` in `coverGraph C`.
    have hreach_v : ∀ x : edgeVerts C, (coverGraph C).Reachable ⟨v, hv_mem⟩ x := by
      intro x
      have hx_supp : x.1 ∈ p.support := List.mem_toFinset.mp (hverts ▸ x.2)
      let p' := p.takeUntil x.1 hx_supp
      have hwalk : ∀ {a b : V} (q : G.Walk a b),
          (∀ e ∈ q.edges, e ∈ C) → ∀ (ha : a ∈ edgeVerts C) (hb : b ∈ edgeVerts C),
            (coverGraph C).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b q hq
        induction q with
        | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
        | @cons a₁ a₂ a₃ hadj q ih =>
          intro ha₁ ha₃
          have heC : s(a₁, a₂) ∈ C := hq _ (by simp)
          have ha₂ : a₂ ∈ edgeVerts C := mem_edgeVerts.mpr ⟨s(a₁, a₂), heC, Sym2.mem_mk_right _ _⟩
          have hstep : (coverGraph C).Adj ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ :=
            coverGraph_adj.mpr ⟨heC, hadj.ne⟩
          exact hstep.reachable.trans (ih (fun e he => hq e (by simp [he])) ha₂ ha₃)
      exact hwalk p'
        (fun e he => List.mem_toFinset.mpr (p.edges_takeUntil_subset_edges hx_supp he))
        hv_mem x.2
    exact (hreach_v a).symm.trans (hreach_v b)
  have hnum : partialCycleCoverNumCycles C = 1 := by
    rw [partialCycleCoverNumCycles_eq]
    have hv_mem : v ∈ edgeVerts C := by rw [hverts]; exact List.mem_toFinset.mpr p.start_mem_support
    have hne : Nonempty (coverGraph C).ConnectedComponent :=
      ⟨(coverGraph C).connectedComponentMk ⟨v, hv_mem⟩⟩
    have hsub : Subsingleton (coverGraph C).ConnectedComponent :=
      ⟨fun a b => by
        obtain ⟨x, rfl⟩ := a.exists_rep
        obtain ⟨y, rfl⟩ := b.exists_rep
        exact SimpleGraph.ConnectedComponent.eq.mpr (hconn x y)⟩
    exact @Nat.card_unique _ hne hsub
  exact mem_partialCycleCovers.mpr ⟨hcov, hnum.le, hcard⟩

/-- **1-component partial cycle cover to simple cycle**: any partial cycle cover `C` with at most
`1` cycle covering `ℓ ≥ 3` vertices is the edge set of a simple cycle of length `ℓ` visiting
exactly `edgeVerts C`. -/
theorem exists_cycle_of_mem_partialCycleCovers_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {C : Finset (Sym2 V)} (hC : C ∈ partialCycleCovers G 1 ℓ) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = ℓ ∧ p.support.toFinset = edgeVerts C := by
  classical
  obtain ⟨hcov, hnum, hcard⟩ := mem_partialCycleCovers.mp hC
  have hVne : (edgeVerts C).Nonempty := by rw [← card_pos, hcard]; omega
  have hconn : (coverGraph C).Connected := by
    rw [partialCycleCoverNumCycles_eq] at hnum
    let _instFin : Fintype (coverGraph C).ConnectedComponent := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hnum
    have hsub : Subsingleton (coverGraph C).ConnectedComponent :=
      Fintype.card_le_one_iff_subsingleton.mp hnum
    refine { preconnected := fun a b => ?_, nonempty := ⟨⟨hVne.choose, hVne.choose_spec⟩⟩ }
    exact SimpleGraph.ConnectedComponent.eq.mp (Subsingleton.elim _ _)
  let H := coverGraph C
  -- Every vertex of `H` has exactly two neighbors in `H`.
  have hdegH : ∀ x : edgeVerts C, (Finset.univ.filter fun y => H.Adj x y).card = 2 := by
    intro x
    have hdeg2 : edgeDeg C x.1 = 2 := by
      rcases hcov.2 x.1 with h0 | h2
      · exact False.elim (edgeDeg_eq_zero_iff.mp h0 x.2)
      · exact h2
    have hbij : (C.filter fun e => x.1 ∈ e) =
        (Finset.univ.filter fun y : edgeVerts C => H.Adj x y).image fun y => s(x.1, y.1) := by
      ext e
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨heC, hxe⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hne : a ≠ b := (SimpleGraph.mem_edgeFinset.mp (hcov.1 heC)).ne
          rcases Sym2.mem_iff.mp hxe with rfl | rfl
          · exact ⟨⟨b, mem_edgeVerts.mpr ⟨s(x.1, b), heC, Sym2.mem_mk_right _ _⟩⟩,
              coverGraph_adj.mpr ⟨heC, hne⟩, rfl⟩
          · exact ⟨⟨a, mem_edgeVerts.mpr ⟨s(a, x.1), heC, Sym2.mem_mk_left _ _⟩⟩,
              coverGraph_adj.mpr ⟨Sym2.eq_swap ▸ heC, hne.symm⟩, Sym2.eq_swap⟩
      · rintro ⟨y, hadj, rfl⟩
        exact ⟨(coverGraph_adj.mp hadj).1, Sym2.mem_mk_left _ _⟩
    have hinj : Set.InjOn (fun y : edgeVerts C => s(x.1, y.1))
        (Finset.univ.filter fun y => H.Adj x y) := by
      intro y₁ _ y₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h
      · exact Subtype.ext (h2.trans h1)
    rw [edgeDeg_eq_card_filter, hbij, card_image_of_injOn hinj] at hdeg2
    exact hdeg2
  -- Pick a longest simple path `q : H.Walk a b` in `H`!
  let pathLengths : Finset ℕ := (Finset.range (ℓ + 1)).filter fun len =>
    ∃ (a b : edgeVerts C) (q : H.Walk a b), q.IsPath ∧ q.length = len
  have hplen_ne : pathLengths.Nonempty := by
    let x : edgeVerts C := ⟨hVne.choose, hVne.choose_spec⟩
    exact ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), x, x, .nil, .nil, rfl⟩⟩
  let maxLen := pathLengths.max' hplen_ne
  have hmax_mem := pathLengths.max'_mem hplen_ne
  obtain ⟨_, a, b, q, hq_path, hq_len⟩ := mem_filter.mp hmax_mem
  have hmax_ge : ∀ (x y : edgeVerts C) (r : H.Walk x y), r.IsPath → r.length ≤ maxLen := by
    intro x y r hr
    have hlt : r.length < ℓ := by
      have := hr.length_lt_natCard
      simpa [Nat.card_eq_fintype_card, hcard] using this
    exact pathLengths.le_max' r.length
      (mem_filter.mpr ⟨mem_range.mpr (by omega), x, y, r, hr, rfl⟩)
  -- `maxLen ≥ 2` since any vertex has 2 distinct neighbors giving a length-2 path.
  have hlen_ge2 : 2 ≤ q.length := by
    let x : edgeVerts C := ⟨hVne.choose, hVne.choose_spec⟩
    have h2 := hdegH x
    obtain ⟨y, hy, z, hz, hyz⟩ :=
      Finset.one_lt_card.mp (show 1 < (Finset.univ.filter fun y => H.Adj x y).card by omega)
    have hxy : H.Adj x y := (mem_filter.mp hy).2
    have hxz : H.Adj x z := (mem_filter.mp hz).2
    let p2 : H.Walk y z := SimpleGraph.Walk.cons hxy.symm (SimpleGraph.Walk.cons hxz .nil)
    have hp2 : p2.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simp [p2, hxy.ne.symm, hxz.ne, hyz]
    have := hmax_ge y z p2 hp2
    simp only [p2, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
    omega
  -- Look at the last vertex `b` of `q`: its predecessor is `bprev = q.getVert (q.length - 1)`.
  let bprev := q.getVert (q.length - 1)
  have hprev_adj : H.Adj b bprev := by
    have h := q.adj_getVert_succ (i := q.length - 1) (by omega)
    have heq : q.length - 1 + 1 = q.length := by omega
    rw [heq, q.getVert_length] at h
    exact h.symm
  -- Since `b` has 2 neighbors in `H`, pick its other neighbor `w ≠ bprev`.
  have hex_w : ∃ w : edgeVerts C, H.Adj b w ∧ w ≠ bprev := by
    have h2 := hdegH b
    have hsub : (Finset.univ.filter fun y => H.Adj b y).erase bprev |>.Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hprev_adj⟩), h2]; omega
    obtain ⟨w, hw⟩ := hsub
    exact ⟨w, (mem_filter.mp (mem_erase.mp hw).2).2, (mem_erase.mp hw).1⟩
  obtain ⟨w, hbw, hw_ne_prev⟩ := hex_w
  -- `w` MUST be in `q.support` (otherwise `q.concat hbw` is a strictly longer path!).
  have hw_supp : w ∈ q.support := by
    by_contra hnot
    have hlong : (q.concat hbw).IsPath := hq_path.concat hnot hbw
    have hle := hmax_ge a w (q.concat hbw) hlong
    rw [SimpleGraph.Walk.length_concat] at hle
    omega
  -- `w` MUST equal `a` (any interior vertex of `q` already has 2 distinct neighbors on `q`).
  have hw_eq_a : w = a := by
    by_contra hwa
    have hwb : w ≠ b := hbw.ne.symm
    obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.mp hw_supp
    have hlen_supp : q.support.length = q.length + 1 := SimpleGraph.Walk.length_support q
    have hi_le : i ≤ q.length := by omega
    rw [SimpleGraph.Walk.support_getElem_eq_getVert] at hwi
    have hi_pos : 0 < i := by
      by_contra h0
      have : i = 0 := by omega
      subst this
      simp at hwi
      exact hwa hwi.symm
    have hi_lt : i < q.length := by
      by_contra hge
      have : i = q.length := by omega
      subst this
      rw [q.getVert_length] at hwi
      exact hwb hwi.symm
    have hi_lt_prev : i < q.length - 1 := by
      by_contra hge
      have : i = q.length - 1 := by omega
      subst this
      exact hw_ne_prev hwi.symm
    -- Now `q.getVert (i - 1)`, `q.getVert (i + 1)`, and `b` are 3 distinct neighbors of `w`!
    let n1 := q.getVert (i - 1)
    let n2 := q.getVert (i + 1)
    have hn1 : H.Adj w n1 := by
      have h := q.adj_getVert_succ (i := i - 1) (by omega)
      have heq : i - 1 + 1 = i := by omega
      rw [heq, hwi] at h
      exact h.symm
    have hn2 : H.Adj w n2 := by
      have h := q.adj_getVert_succ (i := i) (by omega)
      rwa [hwi] at h
    have hinj_gv : ∀ j₁ ≤ q.length, ∀ j₂ ≤ q.length, q.getVert j₁ = q.getVert j₂ → j₁ = j₂ := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : q.support[j₁]'(by omega) = q.support[j₂]'(by omega) := by
        simp [SimpleGraph.Walk.support_getElem_eq_getVert, heq]
      exact (List.Nodup.getElem_inj_iff hq_path.support_nodup).mp h1
    have h12 : n1 ≠ n2 := fun h => by have := hinj_gv (i - 1) (by omega) (i + 1) (by omega) h; omega
    have h1b : n1 ≠ b := fun h => by
      rw [← q.getVert_length] at h
      have := hinj_gv (i - 1) (by omega) q.length le_rfl h; omega
    have h2b : n2 ≠ b := fun h => by
      rw [← q.getVert_length] at h
      have := hinj_gv (i + 1) (by omega) q.length le_rfl h; omega
    have h3sub : ({n1, n2, b} : Finset (edgeVerts C)) ⊆ Finset.univ.filter fun y => H.Adj w y := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hn1⟩
      · exact mem_filter.mpr ⟨mem_univ _, hn2⟩
      · exact mem_filter.mpr ⟨mem_univ _, hbw.symm⟩
    have h3card : ({n1, n2, b} : Finset (edgeVerts C)).card = 3 := by
      rw [card_insert_of_notMem (by simp [h12, h1b]), card_pair h2b]
    have hle2 : 3 ≤ 2 := by
      rw [← hdegH w, ← h3card]
      exact card_le_card h3sub
    omega
  subst hw_eq_a
  -- Closing `q` with edge `b ~ w` gives a cycle `cyc : H.Walk w w`!
  let cyc : H.Walk w w := SimpleGraph.Walk.cons hbw.symm q.reverse
  have hcyc : cyc.IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨hq_path.reverse, ?_⟩
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]
    intro hemem
    obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp hemem
    have hlen_e : q.edges.length = q.length := SimpleGraph.Walk.length_edges q
    have hi_lt : i < q.length := hlen_e ▸ hi
    rw [edges_getElem_eq_mk_getVert q i hi] at hei
    have hinj_gv : ∀ j₁ ≤ q.length, ∀ j₂ ≤ q.length, q.getVert j₁ = q.getVert j₂ → j₁ = j₂ := by
      intro j₁ hj₁ j₂ hj₂ heq
      have hlen_s : q.support.length = q.length + 1 := SimpleGraph.Walk.length_support q
      have h1 : q.support[j₁]'(by omega) = q.support[j₂]'(by omega) := by
        simp [SimpleGraph.Walk.support_getElem_eq_getVert, heq]
      exact (List.Nodup.getElem_inj_iff hq_path.support_nodup).mp h1
    rcases Sym2.eq_iff.mp hei with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hil : i = q.length := hinj_gv i (by omega) q.length le_rfl
        (by rw [q.getVert_length]; exact h1)
      omega
    · have hi0 : i = 0 := hinj_gv i (by omega) 0 (by omega) (by simpa using h1)
      have hil : i + 1 = q.length := hinj_gv (i + 1) (by omega) q.length le_rfl
        (by rw [q.getVert_length]; exact h2)
      omega
  -- Every vertex in `cyc.support` has BOTH its neighbors in `cyc.support`, so by connectivity
  -- `cyc.support` covers ALL of `edgeVerts C`!
  have hcyc_closed : ∀ x y : edgeVerts C, x ∈ cyc.support → H.Adj x y → y ∈ cyc.support := by
    intro x y hx hxy
    let cyc' := cyc.rotate x hx
    have hcyc' : cyc'.IsCycle := hcyc.rotate hx
    have hlen' : 3 ≤ cyc'.length := hcyc'.three_le_length
    cases hcf : cyc' with
    | nil => exact False.elim (hcyc'.ne_nil hcf)
    | cons hadj1 w1 =>
      rename_i u₁
      cases hcr : cyc'.reverse with
      | nil =>
        have := SimpleGraph.Walk.length_reverse cyc'
        simp [hcr] at this; omega
      | cons hadj2 w2 =>
        rename_i u₂
        have hu1_supp : u₁ ∈ cyc.support := by
          have : u₁ ∈ cyc'.support := by rw [hcf]; simp
          exact (SimpleGraph.Walk.mem_support_rotate_iff cyc x hx).mp this
        have hu2_supp : u₂ ∈ cyc.support := by
          have h1 : u₂ ∈ cyc'.reverse.support := by rw [hcr]; simp
          have h2 : u₂ ∈ cyc'.support := by simpa using h1
          exact (SimpleGraph.Walk.mem_support_rotate_iff cyc x hx).mp h2
        have hne12 : u₁ ≠ u₂ := by
          intro heq
          have hnd : cyc'.edges.Nodup := hcyc'.edges_nodup
          have hedg_len : cyc'.edges.length = cyc'.length := SimpleGraph.Walk.length_edges cyc'
          have hfirst : cyc'.edges[0]'(by omega) = s(x, u₁) := by simp [hcf]
          have hlast : cyc'.edges[cyc'.edges.length - 1]'(by omega) = s(x, u₂) := by
            have hrev_eq : cyc'.reverse.edges = cyc'.edges.reverse :=
              SimpleGraph.Walk.edges_reverse cyc'
            have hrev0 : cyc'.reverse.edges[0]'(by rw [hrev_eq, List.length_reverse]; omega) =
                s(x, u₂) := by simp [hcr]
            rw [← hrev0]; simp [hrev_eq, List.getElem_reverse]
          have hsame : cyc'.edges[0]'(by omega) = cyc'.edges[cyc'.edges.length - 1]'(by omega) := by
            rw [hfirst, hlast, heq]
          have := (List.Nodup.getElem_inj_iff hnd).mp hsame
          omega
        have hsub : ({u₁, u₂} : Finset (edgeVerts C)) ⊆ Finset.univ.filter fun z => H.Adj x z := by
          intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact mem_filter.mpr ⟨mem_univ _, hadj1⟩
          · rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨mem_univ _, hadj2⟩
        have heq_nbrs : ({u₁, u₂} : Finset (edgeVerts C)) =
            Finset.univ.filter fun z => H.Adj x z :=
          eq_of_subset_of_card_le hsub (by rw [card_pair hne12, hdegH x])
        have hy_in : y ∈ ({u₁, u₂} : Finset (edgeVerts C)) := by
          rw [heq_nbrs]; exact mem_filter.mpr ⟨mem_univ _, hxy⟩
        rcases mem_insert.mp hy_in with rfl | hy2
        · exact hu1_supp
        · rw [mem_singleton.mp hy2]; exact hu2_supp
  have hcyc_all : ∀ x : edgeVerts C, x ∈ cyc.support := by
    intro x
    obtain ⟨walk⟩ := hconn w x
    have haux : ∀ {a b : edgeVerts C} (r : H.Walk a b), a ∈ cyc.support → b ∈ cyc.support := by
      intro a b r
      induction r with
      | nil => exact id
      | @cons a₁ a₂ a₃ hab r ih => intro ha₁; exact ih (hcyc_closed a₁ a₂ ha₁ hab)
    exact haux walk cyc.start_mem_support
  -- Lift `cyc` from `H = coverGraph C` to `G` via `Subtype.val`!
  let hom : H →g G :=
    { toFun := Subtype.val
      map_rel' := fun {x y} hxy =>
        SimpleGraph.mem_edgeFinset.mp (hcov.1 (coverGraph_adj.mp hxy).1) }
  let pG : G.Walk w.1 w.1 := cyc.map hom
  have hpG_cyc : pG.IsCycle := hcyc.map Subtype.val_injective
  have hpG_supp : pG.support.toFinset = edgeVerts C := by
    ext x
    simp only [pG, SimpleGraph.Walk.support_map, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨y, _, rfl⟩; exact y.2
    · intro hx; exact ⟨⟨x, hx⟩, hcyc_all ⟨x, hx⟩, rfl⟩
  have hpG_len : pG.length = ℓ := by
    have htail : cyc.support.toFinset = cyc.support.tail.toFinset := by
      ext x
      simp only [List.mem_toFinset]
      cases hcf : cyc with
      | nil => exact False.elim (hcyc.ne_nil hcf)
      | cons hadj r =>
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_cons,
          or_iff_right_iff_imp]
        rintro rfl
        exact r.end_mem_support
    have hcard_cyc : cyc.support.toFinset.card = ℓ := by
      have : cyc.support.toFinset = Finset.univ := by
        ext x; simp [hcyc_all x]
      rw [this, card_univ, Fintype.card_coe, hcard]
    rw [htail, List.toFinset_card_of_nodup hcyc.support_nodup, List.length_tail,
      SimpleGraph.Walk.length_support] at hcard_cyc
    have : pG.length = cyc.length := SimpleGraph.Walk.length_map hom cyc
    omega
  exact ⟨w.1, pG, hpG_cyc, hpG_len, hpG_supp⟩

/-- A graph `G` has a simple cycle of length `ℓ ≥ 3` if and only if `HasPartialCycleCover G 1 ℓ`. -/
theorem exists_isCycle_length_eq_iff_hasPartialCycleCover_one (G : SimpleGraph V)
    [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = ℓ) ↔ HasPartialCycleCover G 1 ℓ := by
  constructor
  · rintro ⟨v, p, hp, rfl⟩
    exact ⟨p.edges.toFinset, mem_partialCycleCovers_one_of_isCycle hp⟩
  · rintro ⟨C, hC⟩
    obtain ⟨v, p, hp, hlen, _⟩ := exists_cycle_of_mem_partialCycleCovers_one hℓ hC
    exact ⟨v, p, hp, hlen⟩

/-- **Hamiltonian Cycle reduction**: `G` has a Hamiltonian cycle iff `|V| ≥ 3` and `G` has a
partial cycle cover with at most `1` cycle on all `|V|` vertices. -/
theorem hasHamiltonianCycle_iff_hasPartialCycleCover (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasHamiltonianCycle G ↔ 3 ≤ Fintype.card V ∧ HasPartialCycleCover G 1 (Fintype.card V) := by
  constructor
  · rintro ⟨v, p, hp⟩
    have hlen : p.length = Fintype.card V := hp.length_eq
    have h3 : 3 ≤ Fintype.card V := hlen ▸ hp.isCycle.three_le_length
    exact ⟨h3, (exists_isCycle_length_eq_iff_hasPartialCycleCover_one G h3).mp
      ⟨v, p, hp.isCycle, hlen⟩⟩
  · rintro ⟨h3, hcov⟩
    obtain ⟨v, p, hp, hlen⟩ := (exists_isCycle_length_eq_iff_hasPartialCycleCover_one G h3).mpr hcov
    refine ⟨v, p, hp, ?_⟩
    rw [SimpleGraph.Walk.isHamiltonian_iff_finite_and_isPath_and_length_eq]
    refine ⟨inferInstance, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil _ hp.not_nil]
      exact hp.support_nodup
    · rw [SimpleGraph.Walk.length_tail, hlen, Nat.card_eq_fintype_card]

/-- **Min Cycle Cover reduction**: by definition, `HasMinCycleCover G k` is
`HasPartialCycleCover G k |V|`. -/
theorem hasMinCycleCover_iff_hasPartialCycleCover (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : HasMinCycleCover G k ↔ HasPartialCycleCover G k (Fintype.card V) := by
  rfl

/-- **Long Cycle reduction**: `G` has a simple cycle of length at least `ℓ` iff there exists
`ℓ' ∈ [max 3 ℓ, |V|]` such that `HasPartialCycleCover G 1 ℓ'`. -/
theorem hasLongCycle_iff_exists_hasPartialCycleCover (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : ℕ) :
    HasLongCycle G ℓ ↔
      ∃ ℓ' : ℕ, max 3 ℓ ≤ ℓ' ∧ ℓ' ≤ Fintype.card V ∧ HasPartialCycleCover G 1 ℓ' := by
  constructor
  · rintro ⟨v, p, hp, hlen⟩
    have h3 := hp.three_le_length
    have hle : p.length ≤ Fintype.card V := by
      simpa [Nat.card_eq_fintype_card] using hp.length_le_natCard
    exact ⟨p.length, max_le h3 hlen, hle,
      (exists_isCycle_length_eq_iff_hasPartialCycleCover_one G h3).mp ⟨v, p, hp, rfl⟩⟩
  · rintro ⟨ℓ', hge, _, hcov⟩
    have h3 : 3 ≤ ℓ' := (le_max_left 3 ℓ).trans hge
    have hℓ : ℓ ≤ ℓ' := (le_max_right 3 ℓ).trans hge
    obtain ⟨v, p, hp, hlen⟩ := (exists_isCycle_length_eq_iff_hasPartialCycleCover_one G h3).mpr hcov
    exact ⟨v, p, hp, hlen ▸ hℓ⟩

/-! #### Apex graphs and elimination forests for Hamiltonian Path and Long Path -/

/-- Add a universal apex vertex `none : Option V` adjacent to every original vertex `some v`. -/
@[expose]
def apexGraph (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | none, some _ => True
    | some _, none => True
    | some u, some v => G.Adj u v
    | none, none => False
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact h
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x
    · exact h
    · exact G.loopless.irrefl _ h⟩

instance instDecidableRelApexGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (apexGraph G).Adj := fun x y => by
  cases x <;> cases y
  · exact isFalse id
  · exact isTrue trivial
  · exact isTrue trivial
  · exact inferInstanceAs (Decidable (G.Adj _ _))

omit [Fintype V] [DecidableEq V] in
/-- Adjacency among original vertices in `apexGraph G`. -/
theorem apexGraph_adj_some_some (G : SimpleGraph V) (u v : V) :
    (apexGraph G).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl

omit [Fintype V] [DecidableEq V] in
/-- Every original vertex is adjacent to the apex `none` in `apexGraph G`. -/
theorem apexGraph_adj_some_none (G : SimpleGraph V) (u : V) :
    (apexGraph G).Adj (some u) none := trivial

omit [Fintype V] [DecidableEq V] in
/-- The apex `none` is adjacent to every original vertex in `apexGraph G`. -/
theorem apexGraph_adj_none_some (G : SimpleGraph V) (v : V) :
    (apexGraph G).Adj none (some v) := trivial

omit [Fintype V] [DecidableEq V] in
/-- The apex `none` is not adjacent to itself in `apexGraph G`. -/
theorem not_apexGraph_adj_none_none (G : SimpleGraph V) :
    ¬(apexGraph G).Adj none none := id

/-- Add an apex vertex `none : Option V` adjacent only to `some s` and `some t`. -/
@[expose]
def stApexGraph (G : SimpleGraph V) (s t : V) : SimpleGraph (Option V) where
  Adj
    | none, some v => v = s ∨ v = t
    | some v, none => v = s ∨ v = t
    | some u, some v => G.Adj u v
    | none, none => False
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x
    · exact h
    · exact G.loopless.irrefl _ h⟩

instance instDecidableRelSTApexGraph (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V) :
    DecidableRel (stApexGraph G s t).Adj := fun x y => by
  cases x <;> cases y
  · exact isFalse id
  · exact inferInstanceAs (Decidable (_ = s ∨ _ = t))
  · exact inferInstanceAs (Decidable (_ = s ∨ _ = t))
  · exact inferInstanceAs (Decidable (G.Adj _ _))

omit [Fintype V] [DecidableEq V] in
/-- Adjacency among original vertices in `stApexGraph G s t`. -/
theorem stApexGraph_adj_some_some (G : SimpleGraph V) (s t u v : V) :
    (stApexGraph G s t).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl

omit [Fintype V] [DecidableEq V] in
/-- Adjacency between an original vertex and the apex `none` in `stApexGraph G s t`. -/
theorem stApexGraph_adj_some_none (G : SimpleGraph V) (s t u : V) :
    (stApexGraph G s t).Adj (some u) none ↔ u = s ∨ u = t := Iff.rfl

omit [Fintype V] [DecidableEq V] in
/-- Adjacency between the apex `none` and an original vertex in `stApexGraph G s t`. -/
theorem stApexGraph_adj_none_some (G : SimpleGraph V) (s t v : V) :
    (stApexGraph G s t).Adj none (some v) ↔ v = s ∨ v = t := Iff.rfl

omit [Fintype V] [DecidableEq V] in
/-- The apex `none` is not adjacent to itself in `stApexGraph G s t`. -/
theorem not_stApexGraph_adj_none_none (G : SimpleGraph V) (s t : V) :
    ¬(stApexGraph G s t).Adj none none := id

/-- Elimination tree obtained by placing `none` as the new root above all roots of `T`
(works for any graph on `Option V` whose edges among `some _` are edges of `G`). -/
def apexElimForest {G : SimpleGraph V} {H : SimpleGraph (Option V)}
    (hH : ∀ u v : V, H.Adj (some u) (some v) → G.Adj u v)
    (T : EliminationForest G) : EliminationForest H :=
  let par : Option V → Option V
    | none => none
    | some v => if T.parent v = v then none else some (T.parent v)
  have hiter_some : ∀ (k : ℕ) (v : V),
      par^[k] (some v) = none ∨ ∃ j ≤ k, par^[k] (some v) = some (T.parent^[j] v) := by
    intro k v
    induction k with
    | zero => exact Or.inr ⟨0, le_rfl, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hnone | ⟨j, hj, hsome⟩
      · rw [hnone]; exact Or.inl rfl
      · rw [hsome]
        dsimp only [par]
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr ⟨j + 1, Nat.succ_le_succ hj, by rw [Function.iterate_succ_apply']⟩
  have hiter_none : ∀ k : ℕ, par^[k] none = none := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]
  have hanc_none : ∀ x : Option V, ∃ k : ℕ, par^[k] x = none := by
    intro x
    cases x with
    | none => exact ⟨0, rfl⟩
    | some v =>
      have hreach : ∀ k : ℕ, ∀ u : V, T.parent^[k] u = T.parent (T.parent^[k] u) →
          ∃ m ≤ k + 1, par^[m] (some u) = none := by
        intro k
        induction k with
        | zero =>
          intro u hu
          have hrt : T.parent u = u := hu.symm
          exact ⟨1, le_rfl, by simp [par, hrt]⟩
        | succ k ih =>
          intro u hu
          by_cases hr : T.parent u = u
          · exact ⟨1, by omega, by simp [par, hr]⟩
          · have hstep : T.parent^[k] (T.parent u) = T.parent (T.parent^[k] (T.parent u)) := by
              simpa [Function.iterate_succ_apply] using hu
            obtain ⟨m, hm, hmn⟩ := ih (T.parent u) hstep
            refine ⟨m + 1, by omega, ?_⟩
            rw [Function.iterate_succ_apply]
            change par^[m] (if T.parent u = u then none else some (T.parent u)) = none
            simp [hr, hmn]
      obtain ⟨k, hk⟩ := T.reachesRoot v
      obtain ⟨m, _, hm⟩ := hreach k v hk.symm
      exact ⟨m, hm⟩
  have hanc_some : ∀ {u v : V}, T.IsAncestor u v → ∃ k : ℕ, par^[k] (some v) = some u := by
    intro u v h
    have hstep : ∀ (d : ℕ) (x : V), T.distToRoot x - T.distToRoot u = d → T.IsAncestor u x →
        ∃ k : ℕ, par^[k] (some x) = some u := by
      intro d
      induction d with
      | zero =>
        intro x hd hux
        have heq : x = u := by
          have h1 := hux.iterate_dist_sub_eq
          rw [hd] at h1
          exact h1
        exact ⟨0, by subst heq; rfl⟩
      | succ d ih =>
        intro x hd hux
        have hne : x ≠ u := by
          intro heq; subst heq; omega
        have hnotroot : ¬T.IsRoot x := by
          intro hrt
          have h0 := T.distToRoot_eq_zero_iff.mpr hrt
          have hlt := hux.distToRoot_lt_of_ne hne.symm
          omega
        have hdist_par := T.distToRoot_eq_add_one hnotroot
        have hux' : T.IsAncestor u (T.parent x) := by
          have hit := hux.iterate_dist_sub_eq
          have hsub : T.distToRoot x - T.distToRoot u = (T.distToRoot x - T.distToRoot u - 1) + 1 :=
            by omega
          rw [hsub, Function.iterate_succ_apply] at hit
          exact ⟨_, hit⟩
        obtain ⟨k, hk⟩ := ih (T.parent x) (by omega) hux'
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        change par^[k] (if T.parent x = x then none else some (T.parent x)) = some u
        have hpn : T.parent x ≠ x := hnotroot
        simp [hpn, hk]
    exact hstep (T.distToRoot v - T.distToRoot u) v rfl h
  { parent := par
    reachesRoot := fun x => by
      obtain ⟨k, hk⟩ := hanc_none x
      exact ⟨k, by rw [hk]⟩
    adj_comparable := fun {x y} hxy => by
      cases x with
      | none => exact Or.inl (hanc_none y)
      | some u =>
        cases y with
        | none => exact Or.inr (hanc_none (some u))
        | some v =>
          rcases T.adj_comparable (hH u v hxy) with huv | hvu
          · exact Or.inl (hanc_some huv)
          · exact Or.inr (hanc_some hvu) }

theorem apexElimForest_depth_le {G : SimpleGraph V} {H : SimpleGraph (Option V)}
    (hH : ∀ u v : V, H.Adj (some u) (some v) → G.Adj u v)
    (T : EliminationForest G) : (apexElimForest hH T).depth ≤ T.depth + 1 := by
  classical
  rw [RootedForest.depth_le_iff]
  intro x
  rw [RootedForest.depthOf_eq]
  cases x with
  | none =>
    have hrt : (apexElimForest hH T).IsRoot none := rfl
    rw [(apexElimForest hH T).distToRoot_eq_zero_iff.mpr hrt]
    omega
  | some v =>
    have hdist_le : ∀ (d : ℕ) (u : V), T.distToRoot u = d →
        (apexElimForest hH T).distToRoot (some u) ≤ d + 1 := by
      intro d
      induction d with
      | zero =>
        intro u hu
        have hrt : T.parent u = u := T.distToRoot_eq_zero_iff.mp hu
        refine (apexElimForest hH T).distToRoot_le_of_iterate_eq ?_
        change (apexElimForest hH T).parent ((apexElimForest hH T).parent (some u)) =
          (apexElimForest hH T).parent (some u)
        have hpar : (apexElimForest hH T).parent (some u) = none := by
          change (if T.parent u = u then none else some (T.parent u)) = none
          simp [hrt]
        rw [hpar]
        rfl
      | succ d ih =>
        intro u hu
        have hnotroot : ¬T.IsRoot u := by
          intro hrt; have := T.distToRoot_eq_zero_iff.mpr hrt; omega
        have hpar_eq : (apexElimForest hH T).parent (some u) = some (T.parent u) := by
          change (if T.parent u = u then none else some (T.parent u)) = some (T.parent u)
          have hne : T.parent u ≠ u := hnotroot
          simp [hne]
        have hnotroot' : ¬(apexElimForest hH T).IsRoot (some u) := by
          intro hrt
          rw [RootedForest.isRoot_iff, hpar_eq] at hrt
          exact hnotroot (Option.some.inj hrt)
        have hstep := (apexElimForest hH T).distToRoot_eq_add_one hnotroot'
        rw [hpar_eq] at hstep
        have hdpar := T.distToRoot_eq_add_one hnotroot
        have hih := ih (T.parent u) (by omega)
        omega
    have h1 := hdist_le (T.distToRoot v) v rfl
    have h2 := T.depthOf_le_depth v
    rw [RootedForest.depthOf_eq] at h2
    omega

omit [Fintype V] [DecidableEq V] in
/-- Lift a simple path `p : G.Walk u v` on `≥ 2` vertices (`u ≠ v`) to a cycle through `none`
in `H` (either `apexGraph G` or `stApexGraph G u v`). -/
private theorem path_to_apex_cycle {G : SimpleGraph V} {H : SimpleGraph (Option V)}
    (hsub : ∀ {x y : V}, G.Adj x y → H.Adj (some x) (some y))
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (huv : u ≠ v)
    (hu : H.Adj none (some u)) (hv : H.Adj (some v) none) :
    ∃ c : H.Walk none none, c.IsCycle ∧ c.length = p.length + 2 ∧
      c.support.tail = p.support.map some ++ [none] := by
  let hom : G →g H := ⟨some, fun h => hsub h⟩
  let q : H.Walk (some u) (some v) := p.map hom
  have hq_path : q.IsPath := hp.map (Option.some_injective V)
  let q' : H.Walk (some u) none := q.concat hv
  have hq'_path : q'.IsPath := by
    refine hq_path.concat ?_ hv
    simp [q, SimpleGraph.Walk.support_map]
  let c : H.Walk none none := SimpleGraph.Walk.cons hu q'
  have hc : c.IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨hq'_path, ?_⟩
    simp only [q', SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton]
    rintro (hmem | h)
    · simp only [q, SimpleGraph.Walk.edges_map, List.mem_map] at hmem
      obtain ⟨e, _, he⟩ := hmem
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · cases h1
      · exact huv (Option.some.inj h2)
  refine ⟨c, hc, ?_, ?_⟩
  · simp [c, q', q]
  · simp [c, q', q, hom, SimpleGraph.Walk.support_concat, SimpleGraph.Walk.support_map]

omit [Fintype V] [DecidableEq V] in
/-- Extract a simple path in `G` from a cycle `c` in `H` passing through `none`. -/
private theorem apex_cycle_to_path {G : SimpleGraph V} {H : SimpleGraph (Option V)}
    (hback : ∀ {x y : V}, H.Adj (some x) (some y) → G.Adj x y)
    {c : H.Walk none none} (hc : c.IsCycle) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length + 2 = c.length ∧
      H.Adj none (some u) ∧ H.Adj (some v) none ∧
      p.support.map some = c.support.tail.dropLast := by
  have hlen := hc.three_le_length
  cases hcf : c with
  | nil => exact False.elim (hc.ne_nil hcf)
  | cons hu w =>
    rename_i x
    cases x with
    | none => exact False.elim (H.loopless.irrefl none hu)
    | some u =>
      have hw_path : w.IsPath := (SimpleGraph.Walk.cons_isCycle_iff w hu).mp (hcf ▸ hc) |>.1
      have hw_len : 2 ≤ w.length := by simp [hcf] at hlen; omega
      have hne_nil : ¬w.Nil := by
        intro h; rw [h.length_eq_zero] at hw_len; omega
      let w' := w.dropLast
      have hw'_len : w'.length + 1 = w.length := by
        change w.dropLast.length + 1 = w.length
        rw [SimpleGraph.Walk.length_dropLast]
        omega
      have hw'_path : w'.IsPath := hw_path.dropLast
      have hpen_ne : w.penultimate ≠ none := by
        have hpen_adj := w.adj_penultimate hne_nil
        exact hpen_adj.ne
      cases hpen : w.penultimate with
      | none => exact False.elim (hpen_ne hpen)
      | some v =>
        have hv_adj : H.Adj (some v) none := hpen ▸ w.adj_penultimate hne_nil
        -- Every vertex in `w'.support` is `some _` (since `none` only appears at the end of `w`).
        have hno_none : none ∉ w'.support := by
          have hw_supp : w.support = w'.support ++ [none] := by
            have := SimpleGraph.Walk.support_dropLast hne_nil
            have hlast : w.support.getLast (SimpleGraph.Walk.support_ne_nil w) = none :=
              SimpleGraph.Walk.getLast_support w
            have h1 := List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil w)
            rw [← this, hlast] at h1
            exact h1.symm
          have hnd := hw_path.support_nodup
          rw [hw_supp, List.nodup_append] at hnd
          intro hmem
          exact hnd.2.2 none hmem none (List.mem_singleton_self none) rfl
        -- Lift `w' : H.Walk (some u) (some v)` back to `G.Walk u v`.
        have hlift : ∀ {x y : Option V} (r : H.Walk x y), (none ∉ r.support) →
            ∀ (a b : V), x = some a → y = some b →
              ∃ p : G.Walk a b, p.length = r.length ∧ p.support.map some = r.support := by
          intro x y r
          induction r with
          | nil =>
            intro _ a b hxa hyb
            have hab : a = b := Option.some.inj (hxa.symm.trans hyb)
            subst hab
            exact ⟨.nil, rfl, by simp [hxa]⟩
          | @cons x' y' z' hxy r ih =>
            intro hno a b hxa hzb
            subst hxa
            cases y' with
            | none => exact False.elim (hno (by simp))
            | some m =>
              obtain ⟨p, hplen, hpsupp⟩ := ih (fun h => hno (by simp [h])) m b rfl hzb
              exact ⟨SimpleGraph.Walk.cons (hback hxy) p, by simp [hplen], by simp [hpsupp]⟩
        have hw'_copy_no : none ∉ (w'.copy rfl hpen).support := by
          simpa using hno_none
        obtain ⟨p, hplen, hpsupp⟩ := hlift (w'.copy rfl hpen) hw'_copy_no u v rfl rfl
        have hp_path : p.IsPath := by
          rw [SimpleGraph.Walk.isPath_def]
          have hnd : (w'.copy rfl hpen).support.Nodup :=
            (SimpleGraph.Walk.isPath_copy w' rfl hpen).mpr hw'_path |>.support_nodup
          rw [← hpsupp] at hnd
          exact List.Nodup.of_map some hnd
        have hsupp_eq :
            p.support.map some = (SimpleGraph.Walk.cons hu w).support.tail.dropLast := by
          rw [hpsupp, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons,
            List.tail_cons, ← SimpleGraph.Walk.support_dropLast hne_nil]
        refine ⟨u, v, p, hp_path, ?_, hu, hv_adj, hsupp_eq⟩
        rw [hplen, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons]
        omega

/-- **Hamiltonian Path reduction (unrooted)**: for `|V| ≥ 2`, `G` has a Hamiltonian path iff
`apexGraph G` has a partial cycle cover with at most `1` cycle on `|V| + 1` vertices. -/
theorem hasHamiltonianPath_iff_hasPartialCycleCover (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) :
    HasHamiltonianPath G ↔ HasPartialCycleCover (apexGraph G) 1 (Fintype.card V + 1) := by
  have h3 : 3 ≤ Fintype.card V + 1 := by omega
  rw [← exists_isCycle_length_eq_iff_hasPartialCycleCover_one (apexGraph G) h3]
  constructor
  · rintro ⟨u, v, p, hp⟩
    have hplen : p.length + 1 = Fintype.card V := hp.length_add_one_eq
    have huv : u ≠ v := by
      rintro rfl
      have hnil := SimpleGraph.Walk.isPath_iff_nil.mp hp.isPath
      rw [hnil.length_eq_zero] at hplen
      omega
    obtain ⟨c, hc, hclen, _⟩ :=
      path_to_apex_cycle (H := apexGraph G) (fun h => h) p hp.isPath huv trivial trivial
    exact ⟨none, c, hc, by omega⟩
  · rintro ⟨x, c, hc, hclen⟩
    -- Since `c` has length `|V| + 1 = |Option V|`, it visits every vertex of `Option V`,
    -- in particular `none`.
    have hnone_mem : none ∈ c.support := by
      have hcard_opt : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
      have htail_len : c.support.tail.length = Fintype.card (Option V) := by
        rw [List.length_tail, SimpleGraph.Walk.length_support, hclen, hcard_opt]; omega
      have hfin_eq : c.support.tail.toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hc.support_nodup, htail_len])
      have : none ∈ c.support.tail := List.mem_toFinset.mp (by rw [hfin_eq]; exact mem_univ _)
      exact List.mem_of_mem_tail this
    let c' := c.rotate none hnone_mem
    have hc' : c'.IsCycle := hc.rotate hnone_mem
    have hc'_len : c'.length = Fintype.card V + 1 := by
      rw [SimpleGraph.Walk.length_rotate, hclen]
    obtain ⟨u, v, p, hp, hplen, _, _, _⟩ :=
      apex_cycle_to_path (G := G) (H := apexGraph G) (fun h => h) hc'
    refine ⟨u, v, p, ?_⟩
    rw [SimpleGraph.Walk.isHamiltonian_iff_finite_and_isPath_and_length_eq,
      Nat.card_eq_fintype_card]
    exact ⟨inferInstance, hp, by omega⟩

/-- **`s`-`t` Hamiltonian Path reduction**: for `|V| ≥ 2` and `s ≠ t`, `G` has a Hamiltonian path
from `s` to `t` iff `stApexGraph G s t` has a partial cycle cover with at most `1` cycle on
`|V| + 1` vertices. -/
theorem hasSTHamiltonianPath_iff_hasPartialCycleCover (G : SimpleGraph V) [DecidableRel G.Adj]
    {s t : V} (hcard : 2 ≤ Fintype.card V) (hst : s ≠ t) :
    HasSTHamiltonianPath G s t ↔
      HasPartialCycleCover (stApexGraph G s t) 1 (Fintype.card V + 1) := by
  have h3 : 3 ≤ Fintype.card V + 1 := by omega
  rw [← exists_isCycle_length_eq_iff_hasPartialCycleCover_one (stApexGraph G s t) h3]
  constructor
  · rintro ⟨p, hp⟩
    have hplen : p.length + 1 = Fintype.card V := hp.length_add_one_eq
    obtain ⟨c, hc, hclen, _⟩ := path_to_apex_cycle (H := stApexGraph G s t) (fun h => h) p
      hp.isPath hst (Or.inl rfl) (Or.inr rfl)
    exact ⟨none, c, hc, by omega⟩
  · rintro ⟨x, c, hc, hclen⟩
    have hnone_mem : none ∈ c.support := by
      have hcard_opt : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
      have htail_len : c.support.tail.length = Fintype.card (Option V) := by
        rw [List.length_tail, SimpleGraph.Walk.length_support, hclen, hcard_opt]; omega
      have hfin_eq : c.support.tail.toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hc.support_nodup, htail_len])
      exact List.mem_of_mem_tail (List.mem_toFinset.mp (by rw [hfin_eq]; exact mem_univ _))
    let c' := c.rotate none hnone_mem
    have hc' : c'.IsCycle := hc.rotate hnone_mem
    have hc'_len : c'.length = Fintype.card V + 1 := by
      rw [SimpleGraph.Walk.length_rotate, hclen]
    obtain ⟨u, v, p, hp, hplen, hu, hv, _⟩ :=
      apex_cycle_to_path (G := G) (H := stApexGraph G s t) (fun h => h) hc'
    have huv : u ≠ v := by
      rintro rfl
      have hnil := SimpleGraph.Walk.isPath_iff_nil.mp hp
      rw [hnil.length_eq_zero] at hplen
      omega
    have hham : p.IsHamiltonian := by
      rw [SimpleGraph.Walk.isHamiltonian_iff_finite_and_isPath_and_length_eq,
        Nat.card_eq_fintype_card]
      exact ⟨inferInstance, hp, by omega⟩
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact False.elim (huv rfl)
    · exact ⟨p, hham⟩
    · exact ⟨p.reverse, hham.reverse⟩
    · exact False.elim (huv rfl)

/-- **Long Path reduction**: for `ℓ ≥ 2`, `G` has a simple path on `ℓ` vertices iff
`apexGraph G` has a partial cycle cover with at most `1` cycle on `ℓ + 1` vertices. -/
theorem hasLongPath_iff_hasPartialCycleCover (G : SimpleGraph V) [DecidableRel G.Adj]
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    HasLongPath G ℓ ↔ HasPartialCycleCover (apexGraph G) 1 (ℓ + 1) := by
  have h3 : 3 ≤ ℓ + 1 := by omega
  rw [← exists_isCycle_length_eq_iff_hasPartialCycleCover_one (apexGraph G) h3]
  constructor
  · rintro (rfl | ⟨u, v, p, hp, hlen⟩)
    · omega
    · have huv : u ≠ v := by
        rintro rfl
        have hnil := SimpleGraph.Walk.isPath_iff_nil.mp hp
        rw [hnil.length_eq_zero] at hlen
        omega
      obtain ⟨c, hc, hclen, _⟩ :=
        path_to_apex_cycle (H := apexGraph G) (fun h => h) p hp huv trivial trivial
      exact ⟨none, c, hc, by omega⟩
  · rintro ⟨x, c, hc, hclen⟩
    by_cases hnone : none ∈ c.support
    · let c' := c.rotate none hnone
      have hc' : c'.IsCycle := hc.rotate hnone
      have hc'_len : c'.length = ℓ + 1 := by rw [SimpleGraph.Walk.length_rotate, hclen]
      obtain ⟨u, v, p, hp, hplen, _, _, _⟩ :=
        apex_cycle_to_path (G := G) (H := apexGraph G) (fun h => h) hc'
      exact Or.inr ⟨u, v, p, hp, by omega⟩
    · -- `c` avoids `none`, so it is a cycle of length `ℓ + 1` completely inside `G`!
      -- Dropping one edge gives a path on `ℓ + 1` vertices, hence a prefix path on `ℓ` vertices.
      cases hcf : c with
      | nil => exact False.elim (hc.ne_nil hcf)
      | cons hadj w =>
        rename_i y
        cases x with
        | none => exact False.elim (hnone (by simp))
        | some u₀ =>
          cases y with
          | none => exact False.elim (hnone (by rw [hcf]; simp))
          | some v₀ =>
            have hw_path : w.IsPath := (SimpleGraph.Walk.cons_isCycle_iff w hadj).mp (hcf ▸ hc) |>.1
            have hno_w : none ∉ w.support := fun h => hnone (by rw [hcf]; simp [h])
            have hlift : ∀ {x' y' : Option V} (r : (apexGraph G).Walk x' y'),
                (none ∉ r.support) → ∀ (a b : V), x' = some a → y' = some b →
                ∃ p : G.Walk a b, p.length = r.length ∧ p.support.map some = r.support := by
              intro x' y' r
              induction r with
              | nil =>
                intro _ a b hxa hyb
                have hab : a = b := Option.some.inj (hxa.symm.trans hyb)
                subst hab
                exact ⟨.nil, rfl, by simp [hxa]⟩
              | @cons x'' y'' z'' hxy' r ih =>
                intro hno' a b hxa hzb
                subst hxa
                cases y'' with
                | none => exact False.elim (hno' (by simp))
                | some m =>
                  obtain ⟨p, hplen, hpsupp⟩ := ih (fun h => hno' (by simp [h])) m b rfl hzb
                  have hG : G.Adj a m := hxy'
                  refine ⟨SimpleGraph.Walk.cons hG p, ?_, ?_⟩
                  · simp [SimpleGraph.Walk.length_cons, hplen]
                  · simp [SimpleGraph.Walk.support_cons, hpsupp]
            obtain ⟨p, hplen, hpsupp⟩ := hlift w hno_w v₀ u₀ rfl rfl
            have hp_path : p.IsPath := by
              rw [SimpleGraph.Walk.isPath_def]
              have hnd := hw_path.support_nodup
              rw [← hpsupp] at hnd
              exact List.Nodup.of_map some hnd
            have hw_len : w.length = ℓ := by simp [hcf] at hclen; omega
            exact (hasLongPath_iff_exists_ge G (by omega)).mpr ⟨v₀, u₀, p, hp_path, by omega⟩

end ProblemReductions

end Papers.arxiv_2603_24492
