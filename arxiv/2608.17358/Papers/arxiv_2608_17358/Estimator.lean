module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indraveni Chebolu, Arnab Mallick, Ch A S
   Murty, Seema Pangal, B S Rajpurohit, Harmesh Rana, "Adaptive Black-Box Exactness Barriers for
   Nearest-Source Girth Estimation in CONGEST", arXiv:2608.17358,
   https://arxiv.org/abs/2608.17358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card

/-!
# Nearest-Source Retention and the Girth Estimator

This module formalizes the nearest-source retention primitive `U(S, k, v)`, shortest-path tree
parent pointers `p(s, v)`, and the deterministic girth estimator `Estimate(G, S, k)` from
Section 2.1 of arXiv:2608.17358 (originating in Chechik, Lifshitz, and Mukhtar).

## Main definitions

- `nearestSourceLt`: strict tie-broken nearest-source order `(d_G(s, v), s)` at vertex `v`.
- `nearestSourceRank`: 0-based rank of a source `s` within a source set `S` at vertex `v`.
- `nearestSources`: the retained nearest-source table `U(S, k, v)` of cardinality `min k |S|`.
- `BFSParents`: a valid shortest-path tree parent assignment `p(s, v)` for every root `s`.
- `IsWitnessEdge`: non-parent-child edge witness condition for a retained source `s`.
- `estimate`: the scalar estimator `Estimate(G, S, k) ∈ ℕ∞`, returning `⊤` when no witness exists.

## Main results

- `card_nearestSources`: `|U(S, k, v)| = min k |S|` (Equation (2) of arXiv:2608.17358).
- `egirth_le_estimate`: the estimator never returns a value strictly below the true girth.
- `estimate_eq_egirth_of_mem_shortest_cycle`: if a retained source lies on a shortest cycle and is
  retained at every vertex of that cycle, the estimator outputs the exact girth.
-/

public section

namespace Papers.arxiv_2608_17358

open SimpleGraph

section NearestSources

variable {V : Type*} [LinearOrder V]

/-- Strict nearest-source preference relation at vertex `v`: smaller graph distance to `v`,
breaking distance ties by smaller vertex identifier. -/
def nearestSourceLt (G : SimpleGraph V) (v s₁ s₂ : V) : Prop :=
  G.edist s₁ v < G.edist s₂ v ∨ (G.edist s₁ v = G.edist s₂ v ∧ s₁ < s₂)

lemma nearestSourceLt_iff (G : SimpleGraph V) (v s₁ s₂ : V) :
    nearestSourceLt G v s₁ s₂ ↔
      G.edist s₁ v < G.edist s₂ v ∨ (G.edist s₁ v = G.edist s₂ v ∧ s₁ < s₂) := by
  unfold nearestSourceLt; rfl

lemma nearestSourceLt_irrefl (G : SimpleGraph V) (v s : V) :
    ¬ nearestSourceLt G v s s := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h

lemma nearestSourceLt_trans {G : SimpleGraph V} {v s₁ s₂ s₃ : V}
    (h₁₂ : nearestSourceLt G v s₁ s₂) (h₂₃ : nearestSourceLt G v s₂ s₃) :
    nearestSourceLt G v s₁ s₃ := by
  rcases h₁₂ with h₁ | ⟨he₁, hl₁⟩
  · rcases h₂₃ with h₂ | ⟨he₂, _⟩
    · exact Or.inl (lt_trans h₁ h₂)
    · exact Or.inl (he₂ ▸ h₁)
  · rcases h₂₃ with h₂ | ⟨he₂, hl₂⟩
    · exact Or.inl (he₁.symm ▸ h₂)
    · exact Or.inr ⟨he₁.trans he₂, lt_trans hl₁ hl₂⟩

lemma nearestSourceLt_trichotomous (G : SimpleGraph V) (v s₁ s₂ : V) :
    nearestSourceLt G v s₁ s₂ ∨ s₁ = s₂ ∨ nearestSourceLt G v s₂ s₁ := by
  rcases lt_trichotomy (G.edist s₁ v) (G.edist s₂ v) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy s₁ s₂ with hs | rfl | hs
    · exact Or.inl (Or.inr ⟨h, hs⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hs⟩))
  · exact Or.inr (Or.inr (Or.inl h))

lemma nearestSourceLt_of_edist_lt {G : SimpleGraph V} {v s₁ s₂ : V}
    (h : G.edist s₁ v < G.edist s₂ v) : nearestSourceLt G v s₁ s₂ :=
  Or.inl h

lemma edist_le_of_nearestSourceLt {G : SimpleGraph V} {v s₁ s₂ : V}
    (h : nearestSourceLt G v s₁ s₂) : G.edist s₁ v ≤ G.edist s₂ v := by
  rcases h with h | ⟨he, _⟩
  · exact le_of_lt h
  · exact le_of_eq he

/-- The 0-based rank of `s` among sources in `S` at vertex `v` under `nearestSourceLt G v`. -/
noncomputable def nearestSourceRank (G : SimpleGraph V) (S : Finset V) (v s : V) : ℕ := by
  classical
  exact (S.filter (fun u ↦ nearestSourceLt G v u s)).card

lemma nearestSourceRank_eq_card_filter (G : SimpleGraph V) (S : Finset V) (v s : V)
    [DecidablePred fun u ↦ nearestSourceLt G v u s] :
    nearestSourceRank G S v s = (S.filter (fun u ↦ nearestSourceLt G v u s)).card := by
  unfold nearestSourceRank
  congr 1
  ext u
  simp

lemma nearestSourceRank_lt_card {G : SimpleGraph V} {S : Finset V} {v s : V} (hs : s ∈ S) :
    nearestSourceRank G S v s < S.card := by
  classical
  unfold nearestSourceRank
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ S, ?_⟩
  intro hEq
  have hmem : s ∈ S.filter (fun u ↦ nearestSourceLt G v u s) := by rwa [hEq]
  exact nearestSourceLt_irrefl G v s (Finset.mem_filter.mp hmem).2

lemma nearestSourceRank_lt_of_lt {G : SimpleGraph V} {S : Finset V} {v u s : V}
    (hu : u ∈ S) (h : nearestSourceLt G v u s) :
    nearestSourceRank G S v u < nearestSourceRank G S v s := by
  classical
  unfold nearestSourceRank
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwS, hwu⟩
    exact Finset.mem_filter.mpr ⟨hwS, nearestSourceLt_trans hwu h⟩
  · intro hEq
    have hu_in : u ∈ S.filter (fun w ↦ nearestSourceLt G v w s) :=
      Finset.mem_filter.mpr ⟨hu, h⟩
    have hu_self : u ∈ S.filter (fun w ↦ nearestSourceLt G v w u) := by rwa [hEq]
    exact nearestSourceLt_irrefl G v u (Finset.mem_filter.mp hu_self).2

lemma nearestSourceRank_injOn (G : SimpleGraph V) (S : Finset V) (v : V) :
    Set.InjOn (nearestSourceRank G S v) (S : Set V) := by
  intro x hx y hy hEq
  rcases nearestSourceLt_trichotomous G v x y with h | h | h
  · exact absurd hEq (ne_of_lt (nearestSourceRank_lt_of_lt hx h))
  · exact h
  · exact absurd hEq.symm (ne_of_lt (nearestSourceRank_lt_of_lt hy h))

lemma image_nearestSourceRank (G : SimpleGraph V) (S : Finset V) (v : V) :
    S.image (nearestSourceRank G S v) = Finset.range S.card := by
  classical
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨s, hs, rfl⟩
    exact Finset.mem_range.mpr (nearestSourceRank_lt_card hs)
  · rw [Finset.card_range, Finset.card_image_of_injOn (nearestSourceRank_injOn G S v)]

/-- The retained nearest-source table `U(S, k, v)`: the `min k |S|` closest sources in `S` to `v`,
breaking distance ties by source identifier. -/
noncomputable def nearestSources (G : SimpleGraph V) (S : Finset V) (k : ℕ) (v : V) : Finset V :=
  by
    classical
    exact S.filter (fun s ↦ nearestSourceRank G S v s < k)

lemma mem_nearestSources_iff {G : SimpleGraph V} {S : Finset V} {k : ℕ} {v s : V} :
    s ∈ nearestSources G S k v ↔ s ∈ S ∧ nearestSourceRank G S v s < k := by
  classical
  simp [nearestSources]

lemma nearestSources_subset (G : SimpleGraph V) (S : Finset V) (k : ℕ) (v : V) :
    nearestSources G S k v ⊆ S := by
  intro s hs
  exact (mem_nearestSources_iff.mp hs).1

@[simp]
lemma nearestSources_zero (G : SimpleGraph V) (S : Finset V) (v : V) :
    nearestSources G S 0 v = ∅ := by
  ext s
  simp [mem_nearestSources_iff]

@[simp]
lemma nearestSources_empty (G : SimpleGraph V) (k : ℕ) (v : V) :
    nearestSources G ∅ k v = ∅ := by
  ext s
  simp [mem_nearestSources_iff]

lemma nearestSources_eq_self_of_card_le {G : SimpleGraph V} {S : Finset V} {k : ℕ} {v : V}
    (hSk : S.card ≤ k) : nearestSources G S k v = S := by
  ext s
  rw [mem_nearestSources_iff]
  exact ⟨And.left, fun hs ↦ ⟨hs, lt_of_lt_of_le (nearestSourceRank_lt_card hs) hSk⟩⟩

/-- Exact table size `|U(S, k, v)| = min k |S|` (Equation (2) of arXiv:2608.17358). -/
theorem card_nearestSources (G : SimpleGraph V) (S : Finset V) (k : ℕ) (v : V) :
    (nearestSources G S k v).card = min k S.card := by
  classical
  have hInj : Set.InjOn (nearestSourceRank G S v) (nearestSources G S k v : Set V) :=
    (nearestSourceRank_injOn G S v).mono (by exact_mod_cast nearestSources_subset G S k v)
  have hImg : (nearestSources G S k v).image (nearestSourceRank G S v) =
      Finset.range (min k S.card) := by
    ext r
    simp only [Finset.mem_image, mem_nearestSources_iff, Finset.mem_range, lt_min_iff]
    constructor
    · rintro ⟨s, ⟨hs, hlt⟩, rfl⟩
      exact ⟨hlt, nearestSourceRank_lt_card hs⟩
    · rintro ⟨hrk, hrS⟩
      have hrMem : r ∈ S.image (nearestSourceRank G S v) := by
        rw [image_nearestSourceRank]
        exact Finset.mem_range.mpr hrS
      rcases Finset.mem_image.mp hrMem with ⟨s, hs, hsr⟩
      exact ⟨s, ⟨hs, hsr ▸ hrk⟩, hsr⟩
  calc
    (nearestSources G S k v).card
        = ((nearestSources G S k v).image (nearestSourceRank G S v)).card :=
          (Finset.card_image_of_injOn hInj).symm
    _ = (Finset.range (min k S.card)).card := by rw [hImg]
    _ = min k S.card := Finset.card_range _

lemma nearestSources_downward {G : SimpleGraph V} {S : Finset V} {k : ℕ} {v u s : V}
    (hs : s ∈ nearestSources G S k v) (hu : u ∈ S) (h : nearestSourceLt G v u s) :
    u ∈ nearestSources G S k v := by
  rw [mem_nearestSources_iff] at hs ⊢
  exact ⟨hu, lt_trans (nearestSourceRank_lt_of_lt hu h) hs.2⟩

lemma card_filter_edist_lt_of_mem_nearestSources {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    {v s : V} [DecidablePred fun u ↦ G.edist u v < G.edist s v]
    (hs : s ∈ nearestSources G S k v) :
    (S.filter (fun u ↦ G.edist u v < G.edist s v)).card < k := by
  classical
  have hlt : nearestSourceRank G S v s < k := (mem_nearestSources_iff.mp hs).2
  refine lt_of_le_of_lt ?_ hlt
  unfold nearestSourceRank
  refine Finset.card_le_card ?_
  intro u hu
  rcases Finset.mem_filter.mp hu with ⟨huS, hdist⟩
  exact Finset.mem_filter.mpr ⟨huS, Or.inl hdist⟩

lemma card_inter_lt_of_mem_nearestSources {G : SimpleGraph V} {S A : Finset V} {k : ℕ}
    {v s : V} (hs : s ∈ nearestSources G S k v)
    (hA : ∀ a ∈ A, G.edist a v < G.edist s v) :
    (S ∩ A).card < k := by
  classical
  have hlt := card_filter_edist_lt_of_mem_nearestSources (G := G) (S := S) (k := k) (v := v) hs
  refine lt_of_le_of_lt ?_ hlt
  refine Finset.card_le_card ?_
  intro u hu
  rcases Finset.mem_inter.mp hu with ⟨huS, huA⟩
  exact Finset.mem_filter.mpr ⟨huS, hA u huA⟩

end NearestSources

section BFSParents

variable {V : Type*}

/-- A valid shortest-path tree (BFS) parent assignment `p(s, v)` for every root `s : V`:
`parent s s = none`, `parent s v = none` for unreachable `v`, and for reachable `v ≠ s`,
`parent s v = some u` for a neighbor `u` of `v` satisfying `edist s u + 1 = edist s v`. -/
@[ext]
structure BFSParents (G : SimpleGraph V) where
  /-- Parent of `v` in the shortest-path tree rooted at `s`, or `none` if `v = s` or
  unreachable. -/
  parent : V → V → Option V
  /-- Every root has no parent in its own BFS tree. -/
  parent_self : ∀ s, parent s s = none
  /-- Unreachable vertices have no parent. -/
  parent_eq_none_of_not_reachable : ∀ s v, ¬ G.Reachable s v → parent s v = none
  /-- Every reachable non-root vertex has a parent adjacent to it at distance one smaller. -/
  parent_of_reachable_ne : ∀ s v, G.Reachable s v → v ≠ s →
    ∃ u, parent s v = some u ∧ G.Adj u v ∧ G.edist s u + 1 = G.edist s v

namespace BFSParents

variable {G : SimpleGraph V}

lemma spec_of_parent_eq_some (p : BFSParents G) {s v u : V} (h : p.parent s v = some u) :
    G.Reachable s v ∧ v ≠ s ∧ G.Adj u v ∧ G.edist s u + 1 = G.edist s v := by
  have hne : v ≠ s := by
    rintro rfl
    rw [p.parent_self] at h
    cases h
  have hr : G.Reachable s v := by
    by_contra hnr
    rw [p.parent_eq_none_of_not_reachable s v hnr] at h
    cases h
  rcases p.parent_of_reachable_ne s v hr hne with ⟨u', hu', hadj, hdist⟩
  rw [h] at hu'
  have hu : u' = u := Option.some.inj hu'.symm
  subst hu
  exact ⟨hr, hne, hadj, hdist⟩

lemma adj_of_parent_eq_some (p : BFSParents G) {s v u : V} (h : p.parent s v = some u) :
    G.Adj u v :=
  (p.spec_of_parent_eq_some h).2.2.1

lemma reachable_of_parent_eq_some (p : BFSParents G) {s v u : V} (h : p.parent s v = some u) :
    G.Reachable s u := by
  have hs := p.spec_of_parent_eq_some h
  exact hs.1.trans hs.2.2.1.symm.reachable

lemma edist_add_one_of_parent_eq_some (p : BFSParents G) {s v u : V}
    (h : p.parent s v = some u) : G.edist s u + 1 = G.edist s v :=
  (p.spec_of_parent_eq_some h).2.2.2

lemma dist_add_one_of_parent_eq_some (p : BFSParents G) {s v u : V}
    (h : p.parent s v = some u) : G.dist s u + 1 = G.dist s v := by
  have hs := p.spec_of_parent_eq_some h
  have hru : G.Reachable s u := p.reachable_of_parent_eq_some h
  have hEq : ((G.dist s u + 1 : ℕ) : ℕ∞) = (G.dist s v : ℕ∞) := by
    rw [Nat.cast_add, Nat.cast_one, hru.coe_dist_eq_edist, hs.1.coe_dist_eq_edist]
    exact hs.2.2.2
  exact Nat.cast_injective hEq

lemma parent_ne_some_of_edist_le (p : BFSParents G) {s x y : V}
    (hr : G.Reachable s y) (hle : G.edist s y ≤ G.edist s x) :
    p.parent s y ≠ some x := by
  intro hEq
  have hadd := p.edist_add_one_of_parent_eq_some hEq
  have hrx : G.Reachable s x := p.reachable_of_parent_eq_some hEq
  rw [← hrx.coe_dist_eq_edist, ← hr.coe_dist_eq_edist] at hle hadd
  norm_cast at hle hadd
  omega

lemma parent_eq_some_of_unique_pred (p : BFSParents G) {s v u : V}
    (hr : G.Reachable s v) (hne : v ≠ s)
    (huniq : ∀ u', G.Adj u' v → G.edist s u' + 1 = G.edist s v → u' = u) :
    p.parent s v = some u := by
  rcases p.parent_of_reachable_ne s v hr hne with ⟨u', hu', hadj, hdist⟩
  rw [hu', huniq u' hadj hdist]

/-- Every simple graph admits at least one valid shortest-path tree parent assignment. -/
theorem exists_bfsParents (G : SimpleGraph V) : Nonempty (BFSParents G) := by
  classical
  have hex : ∀ s v, G.Reachable s v → v ≠ s →
      ∃ u, G.Adj u v ∧ G.edist s u + 1 = G.edist s v := by
    intro s v hr hne
    obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
    have hpos : 0 < w.length := by
      rw [hw]
      exact hr.pos_dist_of_ne hne.symm
    have hrev : w.reverse.length = w.length := Walk.length_reverse w
    cases hwr : w.reverse with
    | nil =>
      rw [hwr] at hrev
      simp at hrev
      omega
    | @cons _ u _ hadj tail =>
      refine ⟨u, hadj.symm, ?_⟩
      have hru : G.Reachable s u := tail.reverse.reachable
      have hlen : tail.reverse.length + 1 = w.length := by
        have h1 : (Walk.cons hadj tail).length = w.length := hwr ▸ hrev
        simp only [Walk.length_cons, Walk.length_reverse] at h1 ⊢
        exact h1
      have hdu_le : G.dist s u ≤ tail.reverse.length := dist_le tail.reverse
      have hdv_le : G.dist s v ≤ G.dist s u + 1 := by
        have := hru.dist_triangle_left v
        have hadj1 : G.dist u v = 1 := dist_eq_one_iff_adj.mpr hadj.symm
        omega
      have hdu : G.dist s u + 1 = G.dist s v := by omega
      rw [← hru.coe_dist_eq_edist, ← hr.coe_dist_eq_edist]
      exact_mod_cast hdu
  refine ⟨⟨fun s v ↦ if h : G.Reachable s v ∧ v ≠ s then
      some (Classical.choose (hex s v h.1 h.2)) else none, ?_, ?_, ?_⟩⟩
  · intro s
    simp
  · intro s v hnr
    simp [hnr]
  · intro s v hr hne
    have hspec := Classical.choose_spec (hex s v hr hne)
    exact ⟨Classical.choose (hex s v hr hne), by simp [hr, hne], hspec.1, hspec.2⟩

private noncomputable def bfsWalkAux (p : BFSParents G) (s : V) :
    ∀ (n : ℕ) {v : V}, G.Reachable s v → G.dist s v = n → G.Walk s v
  | 0, v, hr, hn =>
    have hvs : v = s := (hr.dist_eq_zero_iff.mp hn).symm
    hvs ▸ Walk.nil
  | n + 1, v, hr, hn =>
    match hpu : p.parent s v with
    | none =>
      False.elim (by
        have hvs : v ≠ s := by
          rintro rfl
          simp at hn
        obtain ⟨u, hu, _, _⟩ := p.parent_of_reachable_ne s v hr hvs
        rw [hpu] at hu
        cases hu)
    | some u =>
      have hru : G.Reachable s u := p.reachable_of_parent_eq_some hpu
      have hadj : G.Adj u v := p.adj_of_parent_eq_some hpu
      have hdu : G.dist s u = n := by
        have := p.dist_add_one_of_parent_eq_some hpu
        omega
      (bfsWalkAux p s n hru hdu).concat hadj

/-- The unique shortest-path tree walk from `s` to `v` obtained by following `p.parent s`
backwards from `v` to `s`. -/
noncomputable def bfsWalk (p : BFSParents G) (s : V) {v : V} (hr : G.Reachable s v) :
    G.Walk s v :=
  bfsWalkAux p s (G.dist s v) hr rfl

private lemma bfsWalkAux_eq (p : BFSParents G) {s v : V} (hr : G.Reachable s v)
    {n : ℕ} (hn : G.dist s v = n) :
    bfsWalkAux p s n hr hn = p.bfsWalk s hr := by
  subst hn
  rfl

lemma bfsWalk_self (p : BFSParents G) (s : V) :
    p.bfsWalk s (Reachable.refl s) = Walk.nil := by
  rw [← bfsWalkAux_eq p (Reachable.refl s) dist_self]
  rfl

lemma bfsWalk_of_parent_eq_some (p : BFSParents G) {s v u : V}
    (hpu : p.parent s v = some u) :
    p.bfsWalk s (p.spec_of_parent_eq_some hpu).1 =
      (p.bfsWalk s (p.reachable_of_parent_eq_some hpu)).concat (p.adj_of_parent_eq_some hpu) := by
  have hspec := p.spec_of_parent_eq_some hpu
  have hdu := p.dist_add_one_of_parent_eq_some hpu
  rw [← bfsWalkAux_eq p hspec.1 hdu.symm]
  dsimp only [bfsWalkAux]
  split
  · rename_i hnone
    rw [hpu] at hnone
    cases hnone
  · rename_i u' hu'
    rw [hpu] at hu'
    have hEq : u = u' := Option.some.inj hu'
    subst hEq
    rw [bfsWalkAux_eq]

lemma bfsWalk_length (p : BFSParents G) {s v : V} (hr : G.Reachable s v) :
    (p.bfsWalk s hr).length = G.dist s v := by
  suffices ∀ n {v : V} (hr : G.Reachable s v), G.dist s v = n → (p.bfsWalk s hr).length = n from
    this (G.dist s v) hr rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hr hn
    by_cases hvs : v = s
    · subst hvs
      rw [p.bfsWalk_self, Walk.length_nil, ← hn, dist_self]
    · obtain ⟨u, hpu, _, _⟩ := p.parent_of_reachable_ne s v hr hvs
      have hru := p.reachable_of_parent_eq_some hpu
      have hdu := p.dist_add_one_of_parent_eq_some hpu
      rw [p.bfsWalk_of_parent_eq_some hpu, Walk.length_concat]
      have hih := ih (G.dist s u) (by omega) hru rfl
      omega

lemma bfsWalk_isPath (p : BFSParents G) {s v : V} (hr : G.Reachable s v) :
    (p.bfsWalk s hr).IsPath :=
  Walk.isPath_of_length_eq_dist _ (p.bfsWalk_length hr)

lemma bfsWalk_mem_support_iff (p : BFSParents G) {s v w : V} (hr : G.Reachable s v)
    (hw : w ∈ (p.bfsWalk s hr).support) :
    ∃ (hrw : G.Reachable s w) (q : G.Walk w v),
      p.bfsWalk s hr = (p.bfsWalk s hrw).append q := by
  suffices ∀ n {v : V} (hr : G.Reachable s v), G.dist s v = n →
      w ∈ (p.bfsWalk s hr).support →
      ∃ (hrw : G.Reachable s w) (q : G.Walk w v),
        p.bfsWalk s hr = (p.bfsWalk s hrw).append q from
    this (G.dist s v) hr rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hr hn hw
    by_cases hvs : v = s
    · subst hvs
      rw [p.bfsWalk_self] at hw ⊢
      simp only [Walk.support_nil, List.mem_singleton] at hw
      subst hw
      exact ⟨Reachable.refl w, Walk.nil, by simp [p.bfsWalk_self]⟩
    · obtain ⟨u, hpu, hadj, _⟩ := p.parent_of_reachable_ne s v hr hvs
      have hru := p.reachable_of_parent_eq_some hpu
      have hdu := p.dist_add_one_of_parent_eq_some hpu
      have hwalk := p.bfsWalk_of_parent_eq_some hpu
      rw [hwalk, Walk.support_concat, List.mem_append, List.mem_singleton] at hw
      rcases hw with hwu | rfl
      · obtain ⟨hrw, q, hq⟩ := ih (G.dist s u) (by omega) hru rfl hwu
        refine ⟨hrw, q.concat hadj, ?_⟩
        rw [hwalk, hq, Walk.concat_eq_append, Walk.concat_eq_append, Walk.append_assoc]
      · exact ⟨hr, Walk.nil, by simp⟩

lemma bfsWalk_dist_lt_of_mem_support_ne (p : BFSParents G) {s v w : V} (hr : G.Reachable s v)
    (hw : w ∈ (p.bfsWalk s hr).support) (hne : w ≠ v) :
    G.dist s w < G.dist s v := by
  obtain ⟨hrw, q, hq⟩ := p.bfsWalk_mem_support_iff hr hw
  have hlen : (p.bfsWalk s hr).length = (p.bfsWalk s hrw).length + q.length := by
    rw [hq, Walk.length_append]
  rw [p.bfsWalk_length hr, p.bfsWalk_length hrw] at hlen
  have hqpos : 0 < q.length := by
    cases q with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  omega

lemma bfsWalk_not_mem_support_of_parent_ne (p : BFSParents G) {s x y : V}
    (hrx : G.Reachable s x) (hry : G.Reachable s y) (hadj : G.Adj x y)
    (hpy : p.parent s y ≠ some x) :
    x ∉ (p.bfsWalk s hry).support := by
  intro hx
  obtain ⟨hrx', q, hq⟩ := p.bfsWalk_mem_support_iff hry hx
  have hlen : G.dist s y = G.dist s x + q.length := by
    have := congrArg Walk.length hq
    rw [p.bfsWalk_length hry, Walk.length_append, p.bfsWalk_length hrx'] at this
    exact this
  have htri : G.dist s y ≤ G.dist s x + 1 := by
    have := hrx.dist_triangle_left y
    have h1 : G.dist x y = 1 := dist_eq_one_iff_adj.mpr hadj
    omega
  have hq1 : q.length = 1 := by
    cases q with
    | nil => exact absurd rfl hadj.ne
    | cons _ _ =>
      simp only [Walk.length_cons] at hlen ⊢
      omega
  have hys : y ≠ s := by
    rintro rfl
    simp at hlen
    omega
  obtain ⟨u, hpu, _, _⟩ := p.parent_of_reachable_ne s y hry hys
  have hwalk := p.bfsWalk_of_parent_eq_some hpu
  have hEq : (p.bfsWalk s (p.reachable_of_parent_eq_some hpu)).concat
      (p.adj_of_parent_eq_some hpu) = (p.bfsWalk s hrx').append q :=
    hwalk.symm.trans hq
  cases q with
  | nil => simp at hq1
  | @cons _ z _ hxz qtail =>
    cases qtail with
    | nil =>
      have hconcat : (p.bfsWalk s hrx').append (Walk.cons hxz Walk.nil) =
          (p.bfsWalk s hrx').concat hxz := rfl
      rw [hconcat] at hEq
      have hpen : ((p.bfsWalk s (p.reachable_of_parent_eq_some hpu)).concat
          (p.adj_of_parent_eq_some hpu)).penultimate = u := by
        rw [Walk.penultimate_concat]
      have hpen' : ((p.bfsWalk s hrx').concat hxz).penultimate = x := by
        rw [Walk.penultimate_concat]
      have hux : u = x := by rw [← hpen, hEq, hpen']
      exact hpy (hux ▸ hpu)
    | cons _ _ =>
      simp at hq1

end BFSParents

end BFSParents

section Estimator

variable {V : Type*} [LinearOrder V]

/-- An edge `{x, y}` is a witness for source `s` at capacity `k` if `s` is retained at both `x`
and `y`, both endpoints are reachable from `s`, and neither endpoint is the other's BFS parent. -/
structure IsWitnessEdge (G : SimpleGraph V) (p : BFSParents G) (S : Finset V) (k : ℕ)
    (s x y : V) : Prop where
  /-- The witness endpoints are adjacent in `G`. -/
  adj : G.Adj x y
  /-- Source `s` is retained in the nearest-source table of `x`. -/
  retLeft : s ∈ nearestSources G S k x
  /-- Source `s` is retained in the nearest-source table of `y`. -/
  retRight : s ∈ nearestSources G S k y
  /-- Endpoint `x` is reachable from `s`. -/
  reachLeft : G.Reachable s x
  /-- Endpoint `y` is reachable from `s`. -/
  reachRight : G.Reachable s y
  /-- Endpoint `y` is not the BFS parent of `x` from `s`. -/
  notParentLeft : p.parent s x ≠ some y
  /-- Endpoint `x` is not the BFS parent of `y` from `s`. -/
  notParentRight : p.parent s y ≠ some x

lemma IsWitnessEdge.symm {G : SimpleGraph V} {p : BFSParents G} {S : Finset V} {k : ℕ}
    {s x y : V} (h : IsWitnessEdge G p S k s x y) :
    IsWitnessEdge G p S k s y x :=
  ⟨h.adj.symm, h.retRight, h.retLeft, h.reachRight, h.reachLeft,
    h.notParentRight, h.notParentLeft⟩

/-- The deterministic nearest-source girth estimator `Estimate(G, S, k) ∈ ℕ∞` of Chechik et al.
(Section 2.1.3 of arXiv:2608.17358). Returns the minimum witness candidate `d(s, x) + d(s, y) + 1`,
or `⊤` (`+∞`) if no witness exists. -/
noncomputable def estimate (G : SimpleGraph V) (p : BFSParents G) (S : Finset V) (k : ℕ) : ℕ∞ :=
  ⨅ (s : V) (x : V) (y : V) (_ : IsWitnessEdge G p S k s x y), G.edist s x + G.edist s y + 1

lemma estimate_le_of_isWitnessEdge {G : SimpleGraph V} {p : BFSParents G} {S : Finset V} {k : ℕ}
    {s x y : V} (h : IsWitnessEdge G p S k s x y) :
    estimate G p S k ≤ G.edist s x + G.edist s y + 1 :=
  iInf_le_of_le s (iInf_le_of_le x (iInf_le_of_le y (iInf_le_of_le h le_rfl)))

lemma le_estimate_iff {G : SimpleGraph V} {p : BFSParents G} {S : Finset V} {k : ℕ} {m : ℕ∞} :
    m ≤ estimate G p S k ↔
      ∀ s x y, IsWitnessEdge G p S k s x y → m ≤ G.edist s x + G.edist s y + 1 := by
  simp [estimate]

lemma estimate_eq_top_of_zero (G : SimpleGraph V) (p : BFSParents G) (S : Finset V) :
    estimate G p S 0 = ⊤ := by
  rw [eq_top_iff, le_estimate_iff]
  intro s x y h
  have := h.retLeft
  simp at this

private lemma exists_eq_iInf_enat {α : Sort*} (f : α → ℕ∞) (h : (⨅ a, f a) ≠ ⊤) :
    ∃ a, f a = ⨅ a, f a := by
  by_contra hno
  push Not at hno
  set m : ℕ := (⨅ a, f a).toNat
  have hm : (m : ℕ∞) = ⨅ a, f a := ENat.natCast_toNat h
  have hge : ∀ a, ((m + 1 : ℕ) : ℕ∞) ≤ f a := by
    intro a
    have hle : (m : ℕ∞) ≤ f a := hm ▸ iInf_le f a
    have hne : f a ≠ (m : ℕ∞) := hm.symm ▸ hno a
    have hlt : (m : ℕ∞) < f a := lt_of_le_of_ne hle hne.symm
    exact Order.add_one_le_of_lt hlt
  have hcontra : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := hm ▸ le_iInf hge
  have : m + 1 ≤ m := Nat.cast_le.mp hcontra
  omega

lemma exists_isWitnessEdge_of_estimate_ne_top {G : SimpleGraph V} {p : BFSParents G}
    {S : Finset V} {k : ℕ} (h : estimate G p S k ≠ ⊤) :
    ∃ s x y, IsWitnessEdge G p S k s x y ∧
      estimate G p S k = G.edist s x + G.edist s y + 1 := by
  obtain ⟨s, hs⟩ := exists_eq_iInf_enat
    (fun s ↦ ⨅ (x : V) (y : V) (_ : IsWitnessEdge G p S k s x y), G.edist s x + G.edist s y + 1) h
  obtain ⟨x, hx⟩ := exists_eq_iInf_enat
    (fun x ↦ ⨅ (y : V) (_ : IsWitnessEdge G p S k s x y), G.edist s x + G.edist s y + 1)
    (hs.symm ▸ h)
  obtain ⟨y, hy⟩ := exists_eq_iInf_enat
    (fun y ↦ ⨅ (_ : IsWitnessEdge G p S k s x y), G.edist s x + G.edist s y + 1)
    (hx.symm ▸ hs.symm ▸ h)
  obtain ⟨hw, hval⟩ := exists_eq_iInf_enat
    (fun (_ : IsWitnessEdge G p S k s x y) ↦ G.edist s x + G.edist s y + 1)
    (hy.symm ▸ hx.symm ▸ hs.symm ▸ h)
  exact ⟨s, x, y, hw, (hval.trans (hy.trans (hx.trans hs))).symm⟩

/-- Soundness of the Chechik–Lifshitz–Mukhtar girth estimator: `Estimate(G, S, k)` is never
strictly below the true extended girth `G.egirth`. -/
theorem egirth_le_estimate (G : SimpleGraph V) (p : BFSParents G) (S : Finset V) (k : ℕ) :
    G.egirth ≤ estimate G p S k := by
  classical
  rw [le_estimate_iff]
  intro s x y hw
  rcases hw with ⟨hxy, _, _, hrx, hry, hpx, hpy⟩
  have hx_not_py : x ∉ (p.bfsWalk s hry).support :=
    p.bfsWalk_not_mem_support_of_parent_ne hrx hry hxy hpy
  have hy_not_px : y ∉ (p.bfsWalk s hrx).support :=
    p.bfsWalk_not_mem_support_of_parent_ne hry hrx hxy.symm hpx
  let common : Finset V := (p.bfsWalk s hrx).support.toFinset ∩ (p.bfsWalk s hry).support.toFinset
  have hcommon_ne : common.Nonempty := by
    refine ⟨s, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact List.mem_toFinset.mpr (Walk.start_mem_support (p.bfsWalk s hrx))
    · exact List.mem_toFinset.mpr (Walk.start_mem_support (p.bfsWalk s hry))
  obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image common (fun z ↦ G.dist s z) hcommon_ne
  have hw_px : w ∈ (p.bfsWalk s hrx).support := List.mem_toFinset.mp (Finset.mem_inter.mp hw_mem).1
  have hw_py : w ∈ (p.bfsWalk s hry).support := List.mem_toFinset.mp (Finset.mem_inter.mp hw_mem).2
  obtain ⟨hrw, qx, hqx⟩ := p.bfsWalk_mem_support_iff hrx hw_px
  obtain ⟨hrw', qy, hqy⟩ := p.bfsWalk_mem_support_iff hry hw_py
  have hqx_path : qx.IsPath := by
    have h := p.bfsWalk_isPath hrx
    rw [hqx] at h
    exact h.of_append_right
  have hqy_path : qy.IsPath := by
    have h := p.bfsWalk_isPath hry
    rw [hqy] at h
    exact h.of_append_right
  have hdist_qx : ∀ z ∈ qx.support, z ≠ w → G.dist s w < G.dist s z := by
    intro z hz hzw
    obtain ⟨r1, r2, _, _, hqr⟩ := hqx_path.mem_support_iff_exists_append.mp hz
    have hpx_eq : p.bfsWalk s hrx = ((p.bfsWalk s hrw).append r1).append r2 := by
      rw [hqx, hqr, Walk.append_assoc]
    have hrz : G.Reachable s z := ((p.bfsWalk s hrw).append r1).reachable
    have hlen_r1 : G.dist s z ≤ (p.bfsWalk s hrw).length + r1.length := by
      have := dist_le ((p.bfsWalk s hrw).append r1)
      rwa [Walk.length_append] at this
    have hlen_r2 : G.dist s x ≤ G.dist s z + r2.length := by
      have := hrz.dist_triangle_left x
      have hr2 : G.dist z x ≤ r2.length := dist_le r2
      omega
    have htotal : (p.bfsWalk s hrw).length + r1.length + r2.length = G.dist s x := by
      have := congrArg Walk.length hpx_eq
      rw [p.bfsWalk_length hrx, Walk.length_append, Walk.length_append] at this
      exact this.symm
    have hr1_pos : 0 < r1.length := by
      cases r1 with
      | nil => exact absurd rfl hzw.symm
      | cons _ _ => simp
    rw [p.bfsWalk_length hrw] at hlen_r1 htotal
    omega
  have mem_support_append_right : ∀ {a b c : V} {p₁ : G.Walk a b} {p₂ : G.Walk b c} {z : V},
      z ∈ p₂.support → z ∈ (p₁.append p₂).support := by
    intro a b c p₁ p₂ z hz
    rw [Walk.support_append, List.mem_append]
    cases p₂ with
    | nil =>
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact Or.inl (hz ▸ Walk.end_mem_support p₁)
    | cons _ _ =>
      simp only [Walk.support_cons, List.mem_cons, List.tail_cons] at hz ⊢
      rcases hz with rfl | hz'
      · exact Or.inl (Walk.end_mem_support p₁)
      · exact Or.inr hz'
  have hdisj : qy.reverse.support.Disjoint qx.support.tail := by
    intro z hzy hzx
    have hzx_full : z ∈ qx.support := List.mem_of_mem_tail hzx
    have hzw : z ≠ w := by
      intro rfl
      have hnd := hqx_path.support_nodup
      cases qx with
      | nil => simp at hzx
      | cons _ tail =>
        simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd hzx
        exact hnd.1 hzx
    have hz_py : z ∈ (p.bfsWalk s hry).support :=
      hqy ▸ mem_support_append_right (List.mem_reverse.mp (Walk.support_reverse qy ▸ hzy))
    have hz_px : z ∈ (p.bfsWalk s hrx).support :=
      hqx ▸ mem_support_append_right hzx_full
    have hz_comm : z ∈ common := Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr hz_px, List.mem_toFinset.mpr hz_py⟩
    exact not_lt_of_ge (hw_max z hz_comm) (hdist_qx z hzx_full hzw)
  have hpath : (qy.reverse.append qx).IsPath := by
    rw [Walk.isPath_append]
    exact ⟨hqy_path.reverse, hqx_path.tail, hdisj⟩
  have hedge : s(x, y) ∉ (qy.reverse.append qx).edges := by
    rw [Walk.edges_append, List.mem_append]
    rintro (he | he)
    · have hx_qy : x ∈ qy.reverse.support := Walk.fst_mem_support_of_mem_edges _ he
      have hx_py' : x ∈ (p.bfsWalk s hry).support :=
        hqy ▸ mem_support_append_right (List.mem_reverse.mp (Walk.support_reverse qy ▸ hx_qy))
      exact hx_not_py hx_py'
    · have hy_qx : y ∈ qx.support := Walk.snd_mem_support_of_mem_edges _ he
      have hy_px' : y ∈ (p.bfsWalk s hrx).support :=
        hqx ▸ mem_support_append_right hy_qx
      exact hy_not_px hy_px'
  let cyc : G.Walk x x := Walk.cons hxy (qy.reverse.append qx)
  have hcyc : cyc.IsCycle := (Walk.cons_isCycle_iff _ hxy).mpr ⟨hpath, hedge⟩
  have hqx_le : qx.length ≤ G.dist s x := by
    have := congrArg Walk.length hqx
    rw [p.bfsWalk_length hrx, Walk.length_append] at this
    omega
  have hqy_le : qy.length ≤ G.dist s y := by
    have := congrArg Walk.length hqy
    rw [p.bfsWalk_length hry, Walk.length_append] at this
    omega
  have hcyc_len : cyc.length ≤ G.dist s x + G.dist s y + 1 := by
    simp only [cyc, Walk.length_cons, Walk.length_append, Walk.length_reverse]
    omega
  calc
    G.egirth ≤ (cyc.length : ℕ∞) := hcyc.egirth_le_length
    _ ≤ ((G.dist s x + G.dist s y + 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr hcyc_len
    _ = G.edist s x + G.edist s y + 1 := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, hrx.coe_dist_eq_edist, hry.coe_dist_eq_edist]

omit [LinearOrder V] in
private lemma dist_getVert_shortest_cycle {G : SimpleGraph V} {s : V} {c : G.Walk s s}
    (hc : c.IsCycle) (hmin : (c.length : ℕ∞) = G.egirth) {j : ℕ} (hj : j ≤ c.length) :
    G.dist s (c.getVert j) = min j (c.length - j) := by
  have hle : G.dist s (c.getVert j) ≤ min j (c.length - j) := by
    refine le_min ?_ ?_
    · calc
        G.dist s (c.getVert j) ≤ (c.take j).length := dist_le (c.take j)
        _ = j := by rw [Walk.take_length, min_eq_left hj]
    · calc
        G.dist s (c.getVert j) = G.dist (c.getVert j) s := dist_comm
        _ ≤ (c.drop j).length := dist_le (c.drop j)
        _ = c.length - j := Walk.drop_length c j
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hreach : G.Reachable s (c.getVert j) := (c.take j).reachable
  obtain ⟨q, hq_path, hq_len⟩ := hreach.exists_path_of_dist
  by_cases hjhalf : 2 * j ≤ c.length
  · have hmin_j : min j (c.length - j) = j := min_eq_left (by omega)
    rw [hmin_j] at hlt
    have hj_lt : j < c.length := by
      have := hc.three_le_length
      omega
    have htake_path : (c.take j).IsPath := hc.isPath_take hj_lt
    have hne : q ≠ c.take j := by
      intro hEq
      have := congrArg Walk.length hEq
      rw [hq_len, Walk.take_length, min_eq_left hj] at this
      omega
    obtain ⟨u, _, _, w, hw_cyc, hw_len⟩ :=
      hq_path.exists_isCycle_length_le_add_of_ne htake_path hne
    have hle_g : (c.length : ℕ∞) ≤ (w.length : ℕ∞) := hmin ▸ hw_cyc.egirth_le_length
    have hle_g' : c.length ≤ w.length := Nat.cast_le.mp hle_g
    rw [hq_len, Walk.take_length, min_eq_left hj] at hw_len
    omega
  · have hmin_j : min j (c.length - j) = c.length - j := min_eq_right (by omega)
    rw [hmin_j] at hlt
    set j' := c.length - j
    have hj'_le : j' ≤ c.length := Nat.sub_le _ _
    have hj'_lt : j' < c.length := by omega
    have hrev_cyc : c.reverse.IsCycle := hc.reverse
    have hrev_len : c.reverse.length = c.length := Walk.length_reverse c
    have hget : c.reverse.getVert j' = c.getVert j := by
      rw [Walk.getVert_reverse c j']
      congr 1
      omega
    have htake_path : (c.reverse.take j').IsPath :=
      hrev_cyc.isPath_take (by rw [hrev_len]; exact hj'_lt)
    let q' : G.Walk s (c.reverse.getVert j') := q.copy rfl hget.symm
    have hq'_path : q'.IsPath := (Walk.isPath_copy q rfl hget.symm).mpr hq_path
    have hq'_len : q'.length = G.dist s (c.getVert j) := by
      simp [q', hq_len]
    have htake_len : (c.reverse.take j').length = j' := by
      rw [Walk.take_length, hrev_len, min_eq_left hj'_le]
    have hne : q' ≠ c.reverse.take j' := by
      intro hEq
      have := congrArg Walk.length hEq
      rw [hq'_len, htake_len] at this
      omega
    obtain ⟨u, _, _, w, hw_cyc, hw_len⟩ :=
      hq'_path.exists_isCycle_length_le_add_of_ne htake_path hne
    have hle_g : (c.length : ℕ∞) ≤ (w.length : ℕ∞) := hmin ▸ hw_cyc.egirth_le_length
    have hle_g' : c.length ≤ w.length := Nat.cast_le.mp hle_g
    rw [hq'_len, htake_len] at hw_len
    omega

/-- Exactness when a retained source lies on a shortest cycle: if `s` belongs to a shortest cycle
`c` and is retained at every vertex of `c`, then `Estimate(G, S, k) = G.egirth`. -/
theorem estimate_eq_egirth_of_mem_shortest_cycle {G : SimpleGraph V} (p : BFSParents G)
    {S : Finset V} {k : ℕ} {s : V} {c : G.Walk s s}
    (hc : c.IsCycle) (hmin : (c.length : ℕ∞) = G.egirth)
    (hret : ∀ v ∈ c.support, s ∈ nearestSources G S k v) :
    estimate G p S k = G.egirth := by
  refine le_antisymm ?_ (egirth_le_estimate G p S k)
  rw [← hmin]
  set g := c.length
  have hg3 : 3 ≤ g := hc.three_le_length
  set r := g / 2
  by_cases hodd : g % 2 = 1
  · -- Odd girth `g = 2r + 1`: the antipodal edge `{c.getVert r, c.getVert (r + 1)}` is a witness.
    have hr_lt : r < g := by omega
    have hhadj : G.Adj (c.getVert r) (c.getVert (r + 1)) := c.adj_getVert_succ hr_lt
    have hrx : G.Reachable s (c.getVert r) := (c.take r).reachable
    have hry : G.Reachable s (c.getVert (r + 1)) := (c.take (r + 1)).reachable
    have hdx : G.dist s (c.getVert r) = r := by
      have := dist_getVert_shortest_cycle hc hmin (show r ≤ g by omega)
      omega
    have hdy : G.dist s (c.getVert (r + 1)) = r := by
      have := dist_getVert_shortest_cycle hc hmin (show r + 1 ≤ g by omega)
      omega
    have heq_edist : G.edist s (c.getVert r) = G.edist s (c.getVert (r + 1)) := by
      rw [← hrx.coe_dist_eq_edist, ← hry.coe_dist_eq_edist, hdx, hdy]
    have hpx : p.parent s (c.getVert r) ≠ some (c.getVert (r + 1)) :=
      p.parent_ne_some_of_edist_le hrx (le_of_eq heq_edist)
    have hpy : p.parent s (c.getVert (r + 1)) ≠ some (c.getVert r) :=
      p.parent_ne_some_of_edist_le hry (le_of_eq heq_edist.symm)
    have hretx : s ∈ nearestSources G S k (c.getVert r) := hret _ (c.getVert_mem_support r)
    have hrety : s ∈ nearestSources G S k (c.getVert (r + 1)) :=
      hret _ (c.getVert_mem_support (r + 1))
    have hw : IsWitnessEdge G p S k s (c.getVert r) (c.getVert (r + 1)) :=
      ⟨hhadj, hretx, hrety, hrx, hry, hpx, hpy⟩
    calc
      estimate G p S k ≤ G.edist s (c.getVert r) + G.edist s (c.getVert (r + 1)) + 1 :=
        estimate_le_of_isWitnessEdge hw
      _ = (g : ℕ∞) := by
        rw [← hrx.coe_dist_eq_edist, ← hry.coe_dist_eq_edist, hdx, hdy]
        norm_cast
        omega
  · -- Even girth `g = 2r` (`r ≥ 2`): `c.getVert r` has two distinct neighbors at distance `r - 1`,
    -- at least one of which is not its BFS parent.
    have hr2 : 2 ≤ r := by omega
    have hu_lt : r - 1 < g := by omega
    have hv_lt : r < g := by omega
    have hadj1 : G.Adj (c.getVert (r - 1)) (c.getVert r) := by
      have h := c.adj_getVert_succ hu_lt
      have hsub : r - 1 + 1 = r := by omega
      rwa [hsub] at h
    have hadj2 : G.Adj (c.getVert r) (c.getVert (r + 1)) := c.adj_getVert_succ hv_lt
    have hru : G.Reachable s (c.getVert (r - 1)) := (c.take (r - 1)).reachable
    have hrv : G.Reachable s (c.getVert r) := (c.take r).reachable
    have hrw : G.Reachable s (c.getVert (r + 1)) := (c.take (r + 1)).reachable
    have hdu : G.dist s (c.getVert (r - 1)) = r - 1 := by
      have := dist_getVert_shortest_cycle hc hmin (show r - 1 ≤ g by omega)
      omega
    have hdv : G.dist s (c.getVert r) = r := by
      have := dist_getVert_shortest_cycle hc hmin (show r ≤ g by omega)
      omega
    have hdw : G.dist s (c.getVert (r + 1)) = r - 1 := by
      have := dist_getVert_shortest_cycle hc hmin (show r + 1 ≤ g by omega)
      omega
    have huw_ne : c.getVert (r - 1) ≠ c.getVert (r + 1) := by
      intro hEq
      have hnd : c.support.tail.Nodup := hc.support_nodup
      have hlen_tail : c.support.tail.length = g := by
        rw [List.length_tail, Walk.length_support]
        omega
      have hget_tail : ∀ i (hi : i < g),
          c.support.tail[i]'(by omega) = c.getVert (i + 1) := by
        intro i hi
        rw [List.getElem_tail, Walk.getVert_eq_support_getElem _ (by omega)]
      have h1 : c.support.tail[r - 2]'(by omega) = c.getVert (r - 1) := by
        rw [hget_tail (r - 2) (by omega)]
        congr 1; omega
      have h2 : c.support.tail[r]'(by omega) = c.getVert (r + 1) := by
        rw [hget_tail r (by omega)]
      have hidx := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨r - 2, by omega⟩)
        (a₂ := ⟨r, by omega⟩) (by simpa [h1, h2] using hEq)
      have : r - 2 = r := congrArg Fin.val hidx
      omega
    have hpu_ne : p.parent s (c.getVert (r - 1)) ≠ some (c.getVert r) := by
      apply p.parent_ne_some_of_edist_le hru
      rw [← hru.coe_dist_eq_edist, ← hrv.coe_dist_eq_edist, hdu, hdv]
      norm_cast; omega
    have hpw_ne : p.parent s (c.getVert (r + 1)) ≠ some (c.getVert r) := by
      apply p.parent_ne_some_of_edist_le hrw
      rw [← hrw.coe_dist_eq_edist, ← hrv.coe_dist_eq_edist, hdw, hdv]
      norm_cast; omega
    by_cases hpv : p.parent s (c.getVert r) = some (c.getVert (r - 1))
    · have hpv' : p.parent s (c.getVert r) ≠ some (c.getVert (r + 1)) := by
        rw [hpv]
        intro hEq
        exact huw_ne (Option.some.inj hEq)
      have hw : IsWitnessEdge G p S k s (c.getVert r) (c.getVert (r + 1)) :=
        ⟨hadj2, hret _ (c.getVert_mem_support r), hret _ (c.getVert_mem_support (r + 1)),
         hrv, hrw, hpv', hpw_ne⟩
      calc
        estimate G p S k ≤ G.edist s (c.getVert r) + G.edist s (c.getVert (r + 1)) + 1 :=
          estimate_le_of_isWitnessEdge hw
        _ = (g : ℕ∞) := by
          rw [← hrv.coe_dist_eq_edist, ← hrw.coe_dist_eq_edist, hdv, hdw]
          norm_cast; omega
    · have hw : IsWitnessEdge G p S k s (c.getVert (r - 1)) (c.getVert r) :=
        ⟨hadj1, hret _ (c.getVert_mem_support (r - 1)), hret _ (c.getVert_mem_support r),
         hru, hrv, hpu_ne, hpv⟩
      calc
        estimate G p S k ≤ G.edist s (c.getVert (r - 1)) + G.edist s (c.getVert r) + 1 :=
          estimate_le_of_isWitnessEdge hw
        _ = (g : ℕ∞) := by
          rw [← hru.coe_dist_eq_edist, ← hrv.coe_dist_eq_edist, hdu, hdv]
          norm_cast; omega

end Estimator

end Papers.arxiv_2608_17358

end
