module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Daniel Tamayo-Castro, Aldo
   Ramirez-Arellano, Juan Bory-Reyes, "Exploring topological features of a complex network of
   prime factors and composite numbers", arXiv:2610.33873 (v1),
   https://arxiv.org/abs/2610.33873v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2610_33873.BoundaryAndReduced

import Mathlib.Tactic.Linarith

/-!
# Classical Disconnection Algorithm and Relevant Nodes of $R(N)$

This module formalizes the classical disconnection algorithm (Algorithm 1) on finite simple
graphs—including both the unpruned induced-subgraph formulation and the isolated-node-pruning
variant—and proves that on the prime-factor network $R(N)$ it outputs precisely the prime vertices
$p \le N / 2$ in strictly increasing order.

## Main declarations

- **Classical Disconnection Algorithm (Algorithm 1)**:
  - `Papers.arxiv_2610_33873.inducedDeg`,
    `Papers.arxiv_2610_33873.inducedDeg_eq_degree_induce`,
    `Papers.arxiv_2610_33873.disconnectionOrder`,
    `Papers.arxiv_2610_33873.disconnectionSortedList`,
    `Papers.arxiv_2610_33873.disconnectionAlgoAux`,
    `Papers.arxiv_2610_33873.disconnectionAlgoPrunedAux`,
    `Papers.arxiv_2610_33873.disconnectionRelevantNodes`,
    `Papers.arxiv_2610_33873.disconnectionAlgoPrunedAux_eq`: induced degrees, degree-descending
    tie-breaking order, sorted degree list, recursive disconnection algorithm, and equivalence with
    isolated-node pruning.
- **Theorem 7 on $R(N)$**:
  - `Papers.arxiv_2610_33873.disconnectionRelevantNodes_primeFactorGraph`,
    `Papers.arxiv_2610_33873.mem_disconnectionRelevantNodes_primeFactorGraph_iff`,
    `Papers.arxiv_2610_33873.mem_disconnectionRelevantNodes_primeFactorGraph_real_iff`: exact
    characterization proving Algorithm 1 on $R(N)$ outputs all primes $\le N / 2$ in order.

## Source correspondence

Corresponds to Carlos Daniel Tamayo-Castro, Aldo Ramirez-Arellano, and Juan Bory-Reyes,
*Exploring topological features of a complex network of prime factors and composite numbers*,
`arXiv:2610.33873v1` (`apssamp.tex`):

- **Section II.A, Algorithm 1 (`\label{TeoAlgRelNodeClass}`, lines 177–183)**:
  `disconnectionSortedList`, `disconnectionRelevantNodes`, `disconnectionAlgoPrunedAux_eq`.
- **Section III.A, Theorem 7 (`\label{TheoRelevantThisNetwork}`, lines 315–336)**:
  `disconnectionRelevantNodes_primeFactorGraph`,
  `mem_disconnectionRelevantNodes_primeFactorGraph_iff`,
  `mem_disconnectionRelevantNodes_primeFactorGraph_real_iff`.

## Formalization Notes

None for the results in this module. (The proof of Theorem 7 here uses an elementary product
lower bound for composites with $k$ remaining prime factors, avoiding both the unproved
$N \ge 6$ threshold and the strict bound $\deg(m) < \lfloor \log_p N \rfloor$, which fails at
tight powers/products such as $N = 6, p = 2, m = 6$ where $\deg(6) = 2 = \lfloor \log_2 6 \rfloor$,
so Theorem 7 holds cleanly for all $N \in \mathbb{N}$.)
-/

@[expose] public section

namespace Papers.arxiv_2610_33873

/-! ### 1. Classical Disconnection Algorithm (Algorithm 1) -/

section Algorithm1

variable {V : Type*}

/-- Degree of vertex `v` inside the induced subgraph on `S : Finset V`. -/
def inducedDeg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  (S.filter (G.Adj v)).card

/-- Unfolding lemma for `inducedDeg`. -/
lemma inducedDeg_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    inducedDeg G S v = (S.filter (G.Adj v)).card :=
  rfl

/-- Bridge between `inducedDeg G S v` and Mathlib's `(G.induce S).degree ⟨v, hv⟩`. -/
theorem inducedDeg_eq_degree_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} (hv : v ∈ S) :
    inducedDeg G S v = (G.induce S).degree ⟨v, hv⟩ := by
  classical
  rw [inducedDeg_def, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw
    rw [SimpleGraph.mem_neighborFinset]
    exact hw.2
  · intro _ _ _ _ h
    exact Subtype.ext_iff.mp h
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact ⟨w.1, Finset.mem_filter.mpr ⟨w.2, hw⟩, Subtype.ext rfl⟩

/-- On `Finset.univ`, `inducedDeg` coincides with `G.degree`. -/
lemma inducedDeg_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    inducedDeg G Finset.univ v = G.degree v := by
  rw [inducedDeg_def, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

/-- Degree-descending tie-breaking order used in Algorithm 1: `u` precedes `v` iff `u` has
strictly higher induced degree in `S`, or equal induced degree with `u ≤ v`. -/
def disconnectionOrder [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u v : V) : Prop :=
  inducedDeg G S v < inducedDeg G S u ∨
    (inducedDeg G S v = inducedDeg G S u ∧ u ≤ v)

/-- Unfolding lemma for `disconnectionOrder`. -/
lemma disconnectionOrder_def [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u v : V) :
    disconnectionOrder G S u v =
      (inducedDeg G S v < inducedDeg G S u ∨
        (inducedDeg G S v = inducedDeg G S u ∧ u ≤ v)) :=
  rfl

/-- Decidability of `disconnectionOrder G S`. -/
instance instDecidableRelDisconnectionOrder [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : DecidableRel (disconnectionOrder G S) :=
  fun u v ↦ inferInstanceAs (Decidable (_ < _ ∨ (_ = _ ∧ u ≤ v)))

private lemma disconnectionOrder_refl [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u : V) : disconnectionOrder G S u u :=
  Or.inr ⟨rfl, le_rfl⟩

private lemma disconnectionOrder_antisymm [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {u v : V} (h1 : disconnectionOrder G S u v)
    (h2 : disconnectionOrder G S v u) : u = v := by
  rw [disconnectionOrder_def] at h1 h2
  rcases h1 with hlt | ⟨heq, huv⟩ <;> rcases h2 with hlt' | ⟨_, hvu⟩
  · exact absurd (hlt.trans hlt') (lt_irrefl _)
  · omega
  · omega
  · exact le_antisymm huv hvu

private lemma disconnectionOrder_total [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Std.Total (disconnectionOrder G S) where
  total u v := by
    rw [disconnectionOrder_def, disconnectionOrder_def]
    rcases lt_trichotomy (inducedDeg G S v) (inducedDeg G S u) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total u v with huv | hvu
      · exact Or.inl (Or.inr ⟨heq, huv⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hvu⟩)
    · exact Or.inr (Or.inl hgt)

private lemma disconnectionOrder_trans [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : IsTrans V (disconnectionOrder G S) where
  trans a b c hab hbc := by
    rw [disconnectionOrder_def] at hab hbc ⊢
    rcases hab with h1 | ⟨heq1, hle1⟩ <;> rcases hbc with h2 | ⟨heq2, hle2⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (heq2 ▸ h1)
    · exact Or.inl (heq1 ▸ h2)
    · exact Or.inr ⟨heq2.trans heq1, hle1.trans hle2⟩

/-- Nodes of `S` sorted from highest to lowest degree in `G.induce S`, breaking ties by node
order `u ≤ v`. -/
def disconnectionSortedList [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : List V :=
  (S.sort (· ≤ ·)).insertionSort (disconnectionOrder G S)

/-- Unfolding lemma for `disconnectionSortedList`. -/
lemma disconnectionSortedList_def [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    disconnectionSortedList G S = (S.sort (· ≤ ·)).insertionSort (disconnectionOrder G S) :=
  rfl

/-- Membership characterization for `disconnectionSortedList G S`. -/
@[simp, grind =]
lemma mem_disconnectionSortedList_iff [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {v : V} : v ∈ disconnectionSortedList G S ↔ v ∈ S := by
  rw [disconnectionSortedList_def, List.mem_insertionSort, Finset.mem_sort]

/-- Every `disconnectionSortedList G S` is pairwise ordered by `disconnectionOrder G S`. -/
lemma pairwise_disconnectionSortedList [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : (disconnectionSortedList G S).Pairwise (disconnectionOrder G S) := by
  rw [disconnectionSortedList_def]
  exact @List.pairwise_insertionSort V (disconnectionOrder G S) _
    (disconnectionOrder_total G S) (disconnectionOrder_trans G S) (S.sort (· ≤ ·))

/-- Every `disconnectionSortedList G S` has no duplicate vertices. -/
lemma nodup_disconnectionSortedList [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : (disconnectionSortedList G S).Nodup := by
  rw [disconnectionSortedList_def]
  exact (List.perm_insertionSort _ _).nodup_iff.mpr (Finset.sort_nodup S (· ≤ ·))

private lemma head?_disconnectionSortedList_eq_some [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {v : V}
    (hv : v ∈ S) (hmin : ∀ w ∈ S, disconnectionOrder G S v w) :
    (disconnectionSortedList G S).head? = some v := by
  cases h : disconnectionSortedList G S with
  | nil =>
    have hmem : v ∈ disconnectionSortedList G S := mem_disconnectionSortedList_iff.mpr hv
    simp [h] at hmem
  | cons a rest =>
    have haS : a ∈ S := mem_disconnectionSortedList_iff.mp (h ▸ List.mem_cons_self)
    have hpw := pairwise_disconnectionSortedList G S
    rw [h, List.pairwise_cons] at hpw
    have hav : disconnectionOrder G S a v := by
      have hv_in : v ∈ a :: rest := h ▸ mem_disconnectionSortedList_iff.mpr hv
      rcases List.mem_cons.mp hv_in with rfl | hv_rest
      · exact disconnectionOrder_refl G S v
      · exact hpw.1 v hv_rest
    have heq : v = a := disconnectionOrder_antisymm G S (hmin a haS) hav
    rw [heq]
    rfl

private lemma head?_disconnectionSortedList_spec [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} (hs : S.Nonempty) :
    ∃ v ∈ S, (disconnectionSortedList G S).head? = some v ∧
      ∀ w ∈ S, disconnectionOrder G S v w := by
  cases h : disconnectionSortedList G S with
  | nil =>
    obtain ⟨u, hu⟩ := hs
    have : u ∈ disconnectionSortedList G S := mem_disconnectionSortedList_iff.mpr hu
    simp [h] at this
  | cons v rest =>
    have hvS : v ∈ S := mem_disconnectionSortedList_iff.mp (h ▸ List.mem_cons_self)
    have hpw := pairwise_disconnectionSortedList G S
    rw [h, List.pairwise_cons] at hpw
    have hmin : ∀ w ∈ S, disconnectionOrder G S v w := by
      intro w hw
      have hw' : w ∈ v :: rest := h ▸ mem_disconnectionSortedList_iff.mpr hw
      rcases List.mem_cons.mp hw' with rfl | hw_rest
      · exact disconnectionOrder_refl G S _
      · exact hpw.1 w hw_rest
    exact ⟨v, hvS, rfl, hmin⟩

/-- Recursive step of Algorithm 1 on vertex set `S : Finset V`: if `S` spans at least one edge,
remove the first vertex in `disconnectionSortedList G S`, record it, and recurse on `S.erase v`.
-/
def disconnectionAlgoAux [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : List V :=
  if _ : ∃ u ∈ S, 0 < inducedDeg G S u then
    match (disconnectionSortedList G S).head? with
    | none => []
    | some v =>
      if _ : v ∈ S then v :: disconnectionAlgoAux G (S.erase v) else []
  else
    []
termination_by S.card
decreasing_by
  exact Finset.card_erase_lt_of_mem ‹_›

/-- Isolated-node pruning variant of Algorithm 1 (dropping degree-0 vertices at each step). -/
def disconnectionAlgoPrunedAux [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : List V :=
  let S' := S.filter fun u ↦ 0 < inducedDeg G S u
  if _ : ∃ u ∈ S', 0 < inducedDeg G S' u then
    match (disconnectionSortedList G S').head? with
    | none => []
    | some v =>
      if _ : v ∈ S' then v :: disconnectionAlgoPrunedAux G (S'.erase v) else []
  else
    []
termination_by S.card
decreasing_by
  exact (Finset.card_erase_lt_of_mem ‹_›).trans_le (Finset.card_filter_le _ _)

/-- The list of relevant nodes produced by Algorithm 1 (classical disconnection algorithm) on a
finite simple graph `G`. -/
def disconnectionRelevantNodes [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : List V :=
  disconnectionAlgoAux G Finset.univ

/-- Unfolding lemma for `disconnectionRelevantNodes`. -/
lemma disconnectionRelevantNodes_def [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    disconnectionRelevantNodes G = disconnectionAlgoAux G Finset.univ :=
  rfl

private lemma disconnectionAlgoAux_eq_nil [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (h : ∀ u ∈ S, inducedDeg G S u = 0) :
    disconnectionAlgoAux G S = [] := by
  rw [disconnectionAlgoAux]
  split_ifs with hpos
  · obtain ⟨u, hu, hgt⟩ := hpos
    exact absurd (h u hu) (Nat.ne_of_gt hgt)
  · rfl

private lemma disconnectionAlgoAux_eq_cons [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {v : V}
    (hedge : ∃ u ∈ S, 0 < inducedDeg G S u)
    (hv : v ∈ S) (hmin : ∀ w ∈ S, disconnectionOrder G S v w) :
    disconnectionAlgoAux G S = v :: disconnectionAlgoAux G (S.erase v) := by
  conv_lhs => rw [disconnectionAlgoAux]
  rw [dite_eq_left hedge, head?_disconnectionSortedList_eq_some G hv hmin]
  dsimp only
  rw [dite_eq_left hv]

private lemma inducedDeg_prune_of_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {u : V} (hu : u ∈ S) :
    inducedDeg G (S.filter fun w ↦ 0 < inducedDeg G S w) u = inducedDeg G S u := by
  rw [inducedDeg_def, inducedDeg_def]
  congr 1
  ext w
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  constructor
  · exact fun ⟨⟨hwS, _⟩, hadj⟩ ↦ ⟨hwS, hadj⟩
  · intro ⟨hwS, hadj⟩
    refine ⟨⟨hwS, ?_⟩, hadj⟩
    rw [inducedDeg_def, Finset.card_pos]
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hadj.symm⟩⟩

private lemma disconnectionAlgoAux_prune [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ n : ℕ, ∀ S : Finset V, S.card ≤ n →
      disconnectionAlgoAux G (S.filter fun w ↦ 0 < inducedDeg G S w) =
        disconnectionAlgoAux G S
  | 0, S, hcard => by
    have hem : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hem
    simp [disconnectionAlgoAux]
  | n + 1, S, hcard => by
    let S' := S.filter fun w ↦ 0 < inducedDeg G S w
    by_cases hedge : ∃ u ∈ S, 0 < inducedDeg G S u
    · obtain ⟨u₀, hu₀, hdeg₀⟩ := hedge
      have hu₀' : u₀ ∈ S' := Finset.mem_filter.mpr ⟨hu₀, hdeg₀⟩
      have hdeg₀' : 0 < inducedDeg G S' u₀ := by rwa [inducedDeg_prune_of_mem G hu₀]
      have hedge' : ∃ u ∈ S', 0 < inducedDeg G S' u := ⟨u₀, hu₀', hdeg₀'⟩
      obtain ⟨v, hvS, _, hvmin⟩ := head?_disconnectionSortedList_spec G ⟨u₀, hu₀⟩
      have hvp : 0 < inducedDeg G S v := by
        rcases hvmin u₀ hu₀ with hlt | ⟨heq, _⟩
        · exact lt_trans hdeg₀ hlt
        · omega
      have hvS' : v ∈ S' := Finset.mem_filter.mpr ⟨hvS, hvp⟩
      have hvmin' : ∀ w ∈ S', disconnectionOrder G S' v w := by
        intro w hw'
        have hwS : w ∈ S := (Finset.mem_filter.mp hw').1
        rw [disconnectionOrder_def, inducedDeg_prune_of_mem G hvS, inducedDeg_prune_of_mem G hwS]
        exact hvmin w hwS
      rw [disconnectionAlgoAux_eq_cons G ⟨u₀, hu₀, hdeg₀⟩ hvS hvmin,
        disconnectionAlgoAux_eq_cons G hedge' hvS' hvmin']
      congr 1
      have hcard_er : (S.erase v).card ≤ n := by
        have := Finset.card_erase_lt_of_mem hvS
        omega
      have hcard_er' : (S'.erase v).card ≤ n := by
        have h1 := Finset.card_erase_lt_of_mem hvS'
        have h2 : S'.card ≤ S.card := Finset.card_filter_le _ _
        omega
      have ih1 := disconnectionAlgoAux_prune G n (S.erase v) hcard_er
      have ih2 := disconnectionAlgoAux_prune G n (S'.erase v) hcard_er'
      have hsub_eq :
          (S'.erase v).filter (fun w ↦ 0 < inducedDeg G (S'.erase v) w) =
            (S.erase v).filter (fun w ↦ 0 < inducedDeg G (S.erase v) w) := by
        ext w
        simp only [S', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hne, hwS, _⟩, hpos⟩
          refine ⟨⟨hne, hwS⟩, lt_of_lt_of_le hpos ?_⟩
          rw [inducedDeg_def, inducedDeg_def]
          exact Finset.card_le_card (Finset.filter_subset_filter _
            (Finset.erase_subset_erase v (Finset.filter_subset _ _)))
        · rintro ⟨⟨hne, hwS⟩, hpos⟩
          have hwS_pos : 0 < inducedDeg G S w := lt_of_lt_of_le hpos (by
            rw [inducedDeg_def, inducedDeg_def]
            exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v S)))
          refine ⟨⟨hne, hwS, hwS_pos⟩, ?_⟩
          rw [inducedDeg_def, Finset.card_pos] at hpos ⊢
          obtain ⟨z, hz⟩ := hpos
          rw [Finset.mem_filter, Finset.mem_erase] at hz
          have hzS_pos : 0 < inducedDeg G S z := by
            rw [inducedDeg_def, Finset.card_pos]
            exact ⟨w, Finset.mem_filter.mpr ⟨hwS, hz.2.symm⟩⟩
          exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hz.1.1,
            Finset.mem_filter.mpr ⟨hz.1.2, hzS_pos⟩⟩, hz.2⟩⟩
      rw [← ih1, ← ih2, hsub_eq]
    · have hem' : S' = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        exact hedge ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
      conv_rhs =>
        rw [disconnectionAlgoAux_eq_nil G (fun u hu ↦ by
          by_contra hnz
          exact hedge ⟨u, hu, Nat.pos_of_ne_zero hnz⟩)]
      change disconnectionAlgoAux G S' = []
      rw [hem']
      exact disconnectionAlgoAux_eq_nil G (fun _ h ↦ by simp at h)

/-- Equivalence between Algorithm 1 (`disconnectionAlgoAux`) and the isolated-node-pruning variant
(`disconnectionAlgoPrunedAux`) on every finite simple graph. -/
theorem disconnectionAlgoPrunedAux_eq [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : disconnectionAlgoPrunedAux G S = disconnectionAlgoAux G S := by
  let S' := S.filter fun u ↦ 0 < inducedDeg G S u
  by_cases hedge : ∃ u ∈ S', 0 < inducedDeg G S' u
  · obtain ⟨v, hvS', hhead, hvmin⟩ :=
      head?_disconnectionSortedList_spec G (by
        obtain ⟨u, hu, _⟩ := hedge
        exact ⟨u, hu⟩)
    have hstep :
        disconnectionAlgoPrunedAux G S = v :: disconnectionAlgoPrunedAux G (S'.erase v) := by
      conv_lhs => rw [disconnectionAlgoPrunedAux]
      change (if _ : ∃ u ∈ S', 0 < inducedDeg G S' u then
          match (disconnectionSortedList G S').head? with
          | none => []
          | some v => if _ : v ∈ S' then v :: disconnectionAlgoPrunedAux G (S'.erase v) else []
        else []) = v :: disconnectionAlgoPrunedAux G (S'.erase v)
      rw [dite_eq_left hedge, hhead]
      dsimp only
      rw [dite_eq_left hvS']
    rw [hstep, disconnectionAlgoPrunedAux_eq G (S'.erase v),
      ← disconnectionAlgoAux_eq_cons G hedge hvS' hvmin]
    exact disconnectionAlgoAux_prune G S.card S le_rfl
  · conv_lhs => rw [disconnectionAlgoPrunedAux]
    change (if _ : ∃ u ∈ S', 0 < inducedDeg G S' u then
        match (disconnectionSortedList G S').head? with
        | none => []
        | some v => if _ : v ∈ S' then v :: disconnectionAlgoPrunedAux G (S'.erase v) else []
      else []) = disconnectionAlgoAux G S
    rw [dite_eq_right hedge]
    conv_rhs => rw [← disconnectionAlgoAux_prune G S.card S le_rfl]
    exact (disconnectionAlgoAux_eq_nil G fun u hu ↦ by
      have huS : u ∈ S := (Finset.mem_filter.mp hu).1
      exact False.elim (hedge ⟨u, hu, by
        rw [inducedDeg_prune_of_mem G huS]
        exact (Finset.mem_filter.mp hu).2⟩)).symm
termination_by S.card
decreasing_by
  exact (Finset.card_erase_lt_of_mem hvS').trans_le (Finset.card_filter_le _ _)

end Algorithm1

/-! ### 2. Theorem 7: Algorithm 1 on $R(N)$ -/

section Theorem7PrimeNetwork

private lemma three_pow_ge_add_two (k : ℕ) : k + 3 ≤ 3 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma coprime_finset_prod_of_forall {a : ℕ} {s : Finset ℕ}
    (h : ∀ b ∈ s, Nat.Coprime a b) : Nat.Coprime a (∏ q ∈ s, q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hbt ih =>
    rw [Finset.prod_insert hbt]
    exact (h b (Finset.mem_insert_self b t)).mul_right
      (ih fun q hq ↦ h q (Finset.mem_insert_of_mem hq))

private lemma prod_primes_dvd_of_subset {Q : Finset ℕ} {m : ℕ}
    (hp : ∀ q ∈ Q, q.Prime) (hdvd : ∀ q ∈ Q, q ∣ m) : (∏ q ∈ Q, q) ∣ m := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha_prime : a.Prime := hp a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
      refine coprime_finset_prod_of_forall fun b hbs ↦ ?_
      have hb_prime : b.Prime := hp b (Finset.mem_insert_of_mem hbs)
      have hne : a ≠ b := fun heq ↦ has (heq ▸ hbs)
      exact ha_prime.coprime_iff_not_dvd.mpr fun hdiv ↦
        hne ((Nat.prime_dvd_prime_iff_eq ha_prime hb_prime).mp hdiv)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun q hq ↦ hp q (Finset.mem_insert_of_mem hq))
        (fun q hq ↦ hdvd q (Finset.mem_insert_of_mem hq)))

private def remainingFrom (N p : ℕ) : Finset (Node N) :=
  Finset.univ.filter fun u ↦ ¬ u.1.Prime ∨ p ≤ u.1

private def primesFrom (N p : ℕ) : List (Node N) :=
  (Finset.univ.filter fun u : Node N ↦ u.1.Prime ∧ p ≤ u.1).sort (· ≤ ·)

private lemma inducedDeg_prime_remainingFrom {N p : ℕ} {p₀ : Node N}
    (hp₀ : p₀.1.Prime) :
    inducedDeg (primeFactorGraph N) (remainingFrom N p) p₀ = N / p₀.1 - 1 := by
  rw [← degree_primeFactorGraph_of_prime hp₀, ← inducedDeg_univ, inducedDeg_def, inducedDeg_def]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, remainingFrom]
  refine ⟨fun h ↦ h.2, fun hadj ↦ ⟨Or.inl ?_, hadj⟩⟩
  rw [primeFactorGraph_adj_iff, primeFactorAdj_iff] at hadj
  rcases hadj with ⟨_, _, hwnp, _⟩ | ⟨_, _, hp₀np, _⟩
  · exact hwnp
  · exact absurd hp₀ hp₀np

private lemma composite_disconnectionOrder_in_remainingFrom {N p : ℕ} {p₀ m : Node N}
    (hp₀ : p₀.1.Prime)
    (hmin_p : ∀ q : Node N, q ∈ remainingFrom N p → q.1.Prime → p₀ ≤ q)
    (hnp : ¬ m.1.Prime) :
    disconnectionOrder (primeFactorGraph N) (remainingFrom N p) p₀ m := by
  rw [disconnectionOrder_def]
  let S := remainingFrom N p
  have hdeg_p₀ : inducedDeg (primeFactorGraph N) S p₀ = N / p₀.1 - 1 :=
    inducedDeg_prime_remainingFrom hp₀
  have h2_div : 2 ≤ N / p₀.1 := two_le_div_of_prime_node hp₀
  let nbrs := S.filter ((primeFactorGraph N).Adj m)
  let Q : Finset ℕ := nbrs.image Subtype.val
  have hk_eq : inducedDeg (primeFactorGraph N) S m = Q.card := by
    rw [inducedDeg_def, Finset.card_image_of_injective _ Subtype.val_injective]
  have hQ_spec : ∀ q ∈ Q, q.Prime ∧ q ∣ m.1 ∧ p₀.1 ≤ q := by
    intro q hq
    rw [Finset.mem_image] at hq
    rcases hq with ⟨w, hw, rfl⟩
    rw [Finset.mem_filter, primeFactorGraph_adj_iff, primeFactorAdj_iff] at hw
    rcases hw.2 with ⟨hmp, _⟩ | ⟨hwp, _, _, hdvd⟩
    · exact absurd hmp hnp
    · exact ⟨hwp, hdvd, hmin_p w hw.1 hwp⟩
  have hprod_le : (∏ q ∈ Q, q) ≤ m.1 :=
    Nat.le_of_dvd (val_node_pos m)
      (prod_primes_dvd_of_subset (fun q hq ↦ (hQ_spec q hq).1) (fun q hq ↦ (hQ_spec q hq).2.1))
  have hmN : m.1 ≤ N := val_node_le m
  rw [hdeg_p₀, hk_eq]
  by_cases hk0 : Q.card = 0
  · refine Or.inl ?_
    omega
  · by_cases hk1 : Q.card = 1
    · obtain ⟨q, hqQ⟩ := Finset.card_eq_one.mp hk1
      have hq_in : q ∈ Q := hqQ ▸ Finset.mem_singleton_self q
      obtain ⟨hq_prime, ⟨t, ht⟩, hq_ge⟩ := hQ_spec q hq_in
      have ht0 : t ≠ 0 := by
        rintro rfl
        have := val_node_ne_zero m
        omega
      have ht1 : t ≠ 1 := by
        rintro rfl
        rw [mul_one] at ht
        exact hnp (ht ▸ hq_prime)
      have ht2 : 2 ≤ t := by omega
      have hp₀_pos : 0 < p₀.1 := hp₀.pos
      have hpm : p₀ < m := by
        change p₀.1 < m.1
        nlinarith
      rcases eq_or_lt_of_le (show Q.card ≤ N / p₀.1 - 1 by omega) with heq | hlt
      · exact Or.inr ⟨heq, hpm.le⟩
      · exact Or.inl hlt
    · have hneQ : Q.Nonempty := Finset.card_pos.mp (by omega)
      let qm := Q.min' hneQ
      have hqm_mem : qm ∈ Q := Finset.min'_mem Q hneQ
      have hqm_ge : p₀.1 ≤ qm := (hQ_spec qm hqm_mem).2.2
      have hprod_split : ∏ q ∈ Q, q = qm * ∏ q ∈ Q.erase qm, q :=
        (Finset.mul_prod_erase Q id hqm_mem).symm
      by_cases hk2 : Q.card = 2
      · obtain ⟨q2, hq2_mem⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hqm_mem, hk2]; decide : 0 < (Q.erase qm).card)
        have hq2_ne : q2 ≠ qm := (Finset.mem_erase.mp hq2_mem).1
        have hqm_lt_q2 : qm < q2 :=
          lt_of_le_of_ne (Finset.min'_le Q q2 (Finset.mem_erase.mp hq2_mem).2) hq2_ne.symm
        have hprod2 : qm * q2 ≤ ∏ q ∈ Q, q := by
          rw [hprod_split]
          exact Nat.mul_le_mul_left qm
            (Finset.single_le_prod (f := id)
              (fun q hq ↦ (hQ_spec q (Finset.mem_of_mem_erase hq)).1.one_lt.le) hq2_mem)
        have h3p₀ : 3 * p₀.1 ≤ m.1 := by
          by_cases hp2 : p₀.1 = 2
          · have hq2_ge3 : 3 ≤ q2 := by omega
            nlinarith
          · have hp3 : 3 ≤ p₀.1 := by
              have := hp₀.two_le
              omega
            have hq2_ge4 : 4 ≤ q2 := by omega
            nlinarith
        have h3div : 3 ≤ N / p₀.1 := (Nat.le_div_iff_mul_le hp₀.pos).mpr (h3p₀.trans hmN)
        have hp₀_pos : 0 < p₀.1 := hp₀.pos
        have hpm : p₀ < m := by
          change p₀.1 < m.1
          omega
        rcases eq_or_lt_of_le (show Q.card ≤ N / p₀.1 - 1 by omega) with heq | hlt
        · exact Or.inr ⟨heq, hpm.le⟩
        · exact Or.inl hlt
      · have hk3 : 3 ≤ Q.card := by omega
        have hge3 : ∀ q ∈ Q.erase qm, 3 ≤ q := by
          intro q hq
          have hne : q ≠ qm := (Finset.mem_erase.mp hq).1
          have hle_q : qm ≤ q := Finset.min'_le Q q (Finset.mem_erase.mp hq).2
          have := hp₀.two_le
          omega
        have hpow_le : 3 ^ (Q.card - 1) ≤ ∏ q ∈ Q.erase qm, q := by
          calc 3 ^ (Q.card - 1)
              = ∏ _q ∈ Q.erase qm, 3 := by
                  rw [Finset.prod_const, Finset.card_erase_of_mem hqm_mem]
            _ ≤ ∏ q ∈ Q.erase qm, q :=
                Finset.prod_le_prod fun q hq ↦ hge3 q hq
        have h3pow : Q.card + 1 ≤ 3 ^ (Q.card - 1) := by
          obtain ⟨t, ht⟩ : ∃ t, Q.card = t + 3 := ⟨Q.card - 3, by omega⟩
          have hle := three_pow_ge_add_two (t + 1)
          calc Q.card + 1 = (t + 1) + 3 := by omega
            _ ≤ 3 ^ ((t + 1) + 1) := hle
            _ = 3 ^ (Q.card - 1) := by congr 1; omega
        have hm_lb : p₀.1 * (Q.card + 1) ≤ m.1 := by
          calc p₀.1 * (Q.card + 1)
              ≤ p₀.1 * 3 ^ (Q.card - 1) := Nat.mul_le_mul_left p₀.1 h3pow
            _ ≤ qm * ∏ q ∈ Q.erase qm, q := Nat.mul_le_mul hqm_ge hpow_le
            _ = ∏ q ∈ Q, q := hprod_split.symm
            _ ≤ m.1 := hprod_le
        have hdiv_lb : Q.card + 1 ≤ N / p₀.1 :=
          (Nat.le_div_iff_mul_le hp₀.pos).mpr (by rw [mul_comm]; exact hm_lb.trans hmN)
        have hp₀_pos : 0 < p₀.1 := hp₀.pos
        have hpm : p₀ < m := by
          change p₀.1 < m.1
          nlinarith
        rcases eq_or_lt_of_le (show Q.card ≤ N / p₀.1 - 1 by omega) with heq | hlt
        · exact Or.inr ⟨heq, hpm.le⟩
        · exact Or.inl hlt

private lemma disconnectionAlgoAux_remainingFrom (N : ℕ) :
    ∀ k : ℕ, ∀ p : ℕ, (remainingFrom N p).card ≤ k →
      disconnectionAlgoAux (primeFactorGraph N) (remainingFrom N p) = primesFrom N p
  | 0, p, hcard => by
    have hem : remainingFrom N p = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hpf : Finset.univ.filter (fun u : Node N ↦ u.1.Prime ∧ p ≤ u.1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      rw [Finset.mem_filter] at hu
      have hmem : u ∈ remainingFrom N p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr hu.2.2⟩
      rw [hem] at hmem
      simp at hmem
    rw [disconnectionAlgoAux_eq_nil _ (fun u hu ↦ by rw [hem] at hu; simp at hu),
      primesFrom, hpf, Finset.sort_empty]
  | k + 1, p, hcard => by
    let P := Finset.univ.filter fun u : Node N ↦ u.1.Prime ∧ p ≤ u.1
    by_cases hP : P.Nonempty
    · let p₀ := P.min' hP
      have hp₀P : p₀ ∈ P := Finset.min'_mem P hP
      have hp₀_prime : p₀.1.Prime := (Finset.mem_filter.mp hp₀P).2.1
      have hp₀_ge : p ≤ p₀.1 := (Finset.mem_filter.mp hp₀P).2.2
      have hp₀_rem : p₀ ∈ remainingFrom N p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, Or.inr hp₀_ge⟩
      have hmin_p : ∀ q : Node N, q ∈ remainingFrom N p → q.1.Prime → p₀ ≤ q := by
        intro q hq hqp
        have hqp_ge : p ≤ q.1 := (Finset.mem_filter.mp hq).2.elim (fun h ↦ absurd hqp h) id
        exact Finset.min'_le P q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqp, hqp_ge⟩)
      have hdeg_p₀ : inducedDeg (primeFactorGraph N) (remainingFrom N p) p₀ = N / p₀.1 - 1 :=
        inducedDeg_prime_remainingFrom hp₀_prime
      have hpos : 0 < inducedDeg (primeFactorGraph N) (remainingFrom N p) p₀ := by
        have h2 := two_le_div_of_prime_node hp₀_prime
        omega
      have hvmin : ∀ w ∈ remainingFrom N p,
          disconnectionOrder (primeFactorGraph N) (remainingFrom N p) p₀ w := by
        intro w hw
        by_cases hwp : w.1.Prime
        · have hdeg_w : inducedDeg (primeFactorGraph N) (remainingFrom N p) w = N / w.1 - 1 :=
            inducedDeg_prime_remainingFrom hwp
          have hle : p₀ ≤ w := hmin_p w hw hwp
          have hdiv_le : N / w.1 ≤ N / p₀.1 := Nat.div_le_div_left hle hp₀_prime.pos
          rw [disconnectionOrder_def, hdeg_p₀, hdeg_w]
          rcases eq_or_lt_of_le (Nat.sub_le_sub_right hdiv_le 1) with heq | hlt
          · exact Or.inr ⟨heq, hle⟩
          · exact Or.inl hlt
        · exact composite_disconnectionOrder_in_remainingFrom hp₀_prime hmin_p hwp
      have her_eq :
          ∀ (d : DecidableEq (Node N)),
            @Finset.erase (Node N) d (remainingFrom N p) p₀ = remainingFrom N (p₀.1 + 1) := by
        intro d
        ext w
        simp only [@Finset.mem_erase (Node N) d, remainingFrom, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨hne, hnp | hge⟩
          · exact Or.inl hnp
          · by_cases hwp : w.1.Prime
            · have hle := hmin_p w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, Or.inr hge⟩) hwp
              have hne' : p₀.1 ≠ w.1 := fun heq ↦ hne (Subtype.ext heq.symm)
              change p₀.1 ≤ w.1 at hle
              exact Or.inr (by omega)
            · exact Or.inl hwp
        · rintro (hnp | hge)
          · exact ⟨fun heq ↦ hnp (heq ▸ hp₀_prime), Or.inl hnp⟩
          · exact ⟨fun heq ↦ by have : w.1 = p₀.1 := congrArg Subtype.val heq; omega,
              Or.inr (by omega)⟩
      have hcard_er : (remainingFrom N (p₀.1 + 1)).card ≤ k := by
        have hlt := Finset.card_erase_lt_of_mem hp₀_rem
        rw [her_eq _] at hlt
        omega
      rw [disconnectionAlgoAux_eq_cons (primeFactorGraph N) ⟨p₀, hp₀_rem, hpos⟩ hp₀_rem hvmin,
        her_eq _, disconnectionAlgoAux_remainingFrom N k (p₀.1 + 1) hcard_er]
      let P' := Finset.univ.filter fun u : Node N ↦ u.1.Prime ∧ p₀.1 + 1 ≤ u.1
      have hP_eq : P = insert p₀ P' := by
        ext w
        simp only [P, P', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hwp, hge⟩
          have hle := hmin_p w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, Or.inr hge⟩) hwp
          change p₀.1 ≤ w.1 at hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact Or.inl (Subtype.ext heq.symm)
          · exact Or.inr ⟨hwp, by omega⟩
        · rintro (rfl | ⟨hwp, hlt⟩)
          · exact ⟨hp₀_prime, hp₀_ge⟩
          · exact ⟨hwp, by omega⟩
      have hp₀_not : p₀ ∉ P' := by
        simp only [P', Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hle_P' : ∀ b ∈ P', p₀ ≤ b := by
        intro b hb
        simp only [P', Finset.mem_filter, Finset.mem_univ, true_and] at hb
        change p₀.1 ≤ b.1
        omega
      conv_rhs => rw [primesFrom]
      change (p₀ :: P'.sort (· ≤ ·)) = P.sort (· ≤ ·)
      rw [hP_eq, Finset.sort_insert (· ≤ ·) hle_P' hp₀_not]
    · have hno_prime : ∀ u ∈ remainingFrom N p, ¬ u.1.Prime := by
        intro u hu hup
        have hge : p ≤ u.1 := (Finset.mem_filter.mp hu).2.elim (fun h ↦ absurd hup h) id
        exact hP ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hup, hge⟩⟩
      have hno_edge : ∀ u ∈ remainingFrom N p,
          inducedDeg (primeFactorGraph N) (remainingFrom N p) u = 0 := by
        intro u hu
        rw [inducedDeg_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [Finset.mem_filter, primeFactorGraph_adj_iff, primeFactorAdj_iff] at hw
        rcases hw.2 with ⟨hup, _⟩ | ⟨hwp, _⟩
        · exact hno_prime u hu hup
        · exact hno_prime w hw.1 hwp
      have hP_empty : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
      rw [disconnectionAlgoAux_eq_nil _ hno_edge, primesFrom,
        show (Finset.univ.filter fun u : Node N ↦ u.1.Prime ∧ p ≤ u.1) = P from rfl, hP_empty,
        Finset.sort_empty]

/-- **Theorem 7** (exact output of Algorithm 1 on $R(N)$): mapping the vertices returned by
`disconnectionRelevantNodes (primeFactorGraph N)` to `ℕ` gives all prime numbers $\le N / 2$ in
strictly increasing order. -/
theorem disconnectionRelevantNodes_primeFactorGraph (N : ℕ) :
    (disconnectionRelevantNodes (primeFactorGraph N)).map Subtype.val =
      (Nat.primesLE (N / 2)).sort (· ≤ ·) := by
  have huniv : remainingFrom N 0 = Finset.univ := by
    ext u
    simp [remainingFrom]
  rw [disconnectionRelevantNodes_def, ← huniv,
    disconnectionAlgoAux_remainingFrom N (remainingFrom N 0).card 0 le_rfl, primesFrom]
  let P0 := Finset.univ.filter fun u : Node N ↦ u.1.Prime ∧ 0 ≤ u.1
  have hmono : StrictMonoOn (Function.Embedding.subtype _ : Node N ↪ ℕ) (P0 : Set (Node N)) :=
    fun _ _ _ _ h ↦ h
  change (P0.sort (· ≤ ·)).map (Function.Embedding.subtype _) = _
  rw [StrictMonoOn.map_finsetSort (Function.Embedding.subtype _) P0 hmono]
  congr 1
  ext p
  simp only [P0, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, Nat.zero_le, and_true,
    true_and, Function.Embedding.coe_subtype, Subtype.exists, Nat.mem_primesLE]
  constructor
  · rintro ⟨n, hn, hnp, rfl⟩
    have h2n := (prime_mem_primeFactorNodes_iff hnp).mp hn
    exact ⟨by omega, hnp⟩
  · rintro ⟨hle, hp⟩
    exact ⟨p, (prime_mem_primeFactorNodes_iff hp).mpr (by omega), hp, rfl⟩

/-- A vertex `u : Node N` is selected by Algorithm 1 on $R(N)$ if and only if `u.1` is prime
(equivalently, prime and $\le N / 2$). -/
theorem mem_disconnectionRelevantNodes_primeFactorGraph_iff {N : ℕ} {u : Node N} :
    u ∈ disconnectionRelevantNodes (primeFactorGraph N) ↔ u.1.Prime := by
  have hmap : u.1 ∈ (disconnectionRelevantNodes (primeFactorGraph N)).map Subtype.val ↔
      u ∈ disconnectionRelevantNodes (primeFactorGraph N) := by
    simp only [List.mem_map]
    exact ⟨fun ⟨v, hv, hvu⟩ ↦ Subtype.ext hvu ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩
  rw [← hmap, disconnectionRelevantNodes_primeFactorGraph, Finset.mem_sort, Nat.mem_primesLE]
  constructor
  · exact And.right
  · intro hp
    have h2u := (prime_mem_primeFactorNodes_iff hp).mp u.2
    exact ⟨by omega, hp⟩

/-- Real-arithmetic version of Theorem 7: `u ∈ disconnectionRelevantNodes (primeFactorGraph N)`
if and only if `u.1` is prime and `(u.1 : ℝ) ≤ (N : ℝ) / 2`. -/
theorem mem_disconnectionRelevantNodes_primeFactorGraph_real_iff {N : ℕ} {u : Node N} :
    u ∈ disconnectionRelevantNodes (primeFactorGraph N) ↔
      u.1.Prime ∧ (u.1 : ℝ) ≤ (N : ℝ) / 2 := by
  rw [mem_disconnectionRelevantNodes_primeFactorGraph_iff]
  refine ⟨fun hp ↦ ⟨hp, ?_⟩, And.left⟩
  have h2u : (2 * (u.1 : ℝ)) ≤ (N : ℝ) := by
    exact_mod_cast (prime_mem_primeFactorNodes_iff hp).mp u.2
  linarith

end Theorem7PrimeNetwork

end Papers.arxiv_2610_33873
