module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sichen Wang, "A Tight Fractional Version of Generalized Tuza's Conjecture", arXiv:2609.35836,
https://arxiv.org/abs/2609.35836. Original paper copyright (c) 2026 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2609_35836/README.md. -/

public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity

/-!
# Codimension-One Matchings, Transversals, and Integral Bounds

Foundational definitions and integral packing/covering inequalities for $(r - 1)$-matchings and
$(r - 1)$-transversals on finite $r$-uniform hypergraphs (`TauCeti.UniformHypergraph r V`).

## Main declarations

- `Papers.arxiv_2609_35836.IsCodimOneMatching`,
  `Papers.arxiv_2609_35836.codimOneMatchingNum`: $(r - 1)$-matchings (edge sets no two of
  which share $r - 1$ vertices) and the matching number $\nu(H)$.
- `Papers.arxiv_2609_35836.IsCodimOneTransversal`,
  `Papers.arxiv_2609_35836.codimOneTransversalNum`: $(r - 1)$-transversals (families of
  $(r - 1)$-sets hitting every edge) and the transversal number $\tau(H)$.
- `Papers.arxiv_2609_35836.exists_subset_of_isMaximalCodimOneMatching`: every edge of $H$
  contains an $(r - 1)$-subset of some edge of a maximal $(r - 1)$-matching.
- `Papers.arxiv_2609_35836.codimOneMatchingNum_le_codimOneTransversalNum`,
  `Papers.arxiv_2609_35836.codimOneTransversalNum_le_mul_codimOneMatchingNum`: the integral
  bounds $\nu(H) \le \tau(H) \le r\,\nu(H)$.

## Source correspondence

- `fractional-tuza.tex` (`arXiv:2609.35836`):
  - Paragraph 1 (lines 29–33): `IsCodimOneMatching`, `IsCodimOneMatching.card_filter_le_one`,
    `codimOneMatchingNum`, `IsCodimOneTransversal`, `codimOneTransversalNum`,
    `exists_subset_of_isMaximalCodimOneMatching`,
    `codimOneMatchingNum_le_codimOneTransversalNum`,
    `codimOneTransversalNum_le_mul_codimOneMatchingNum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35836

open Finset
open TauCeti (UniformHypergraph)
open TauCeti.UniformHypergraph

section CodimOneMatchings

variable {r : ℕ} {V : Type*}

/-- A family `M ⊆ H.edges` is an **$(r - 1)$-matching** (codimension-one matching) of `H` if no two
distinct edges of `M` share `r - 1` vertices. -/
def IsCodimOneMatching (H : UniformHypergraph r V) (M : Finset (Finset V)) : Prop :=
  M ⊆ H.edges ∧
    (M : Set (Finset V)).Pairwise fun e₁ e₂ ↦
      ¬ ∃ s : Finset V, s.card = r - 1 ∧ s ⊆ e₁ ∧ s ⊆ e₂

/-- Definitional unfolding of `IsCodimOneMatching`. -/
lemma isCodimOneMatching_def (H : UniformHypergraph r V) (M : Finset (Finset V)) :
    IsCodimOneMatching H M ↔
      M ⊆ H.edges ∧
        (M : Set (Finset V)).Pairwise fun e₁ e₂ ↦
          ¬ ∃ s : Finset V, s.card = r - 1 ∧ s ⊆ e₁ ∧ s ⊆ e₂ := Iff.rfl

/-- Characterization of `IsCodimOneMatching`. -/
@[grind =]
theorem isCodimOneMatching_iff {H : UniformHypergraph r V} {M : Finset (Finset V)} :
    IsCodimOneMatching H M ↔
      M ⊆ H.edges ∧
        (M : Set (Finset V)).Pairwise fun e₁ e₂ ↦
          ¬ ∃ s : Finset V, s.card = r - 1 ∧ s ⊆ e₁ ∧ s ⊆ e₂ := Iff.rfl

/-- Every $(r - 1)$-matching of `H` is a subset of `H.edges`. -/
theorem IsCodimOneMatching.subset_edges {H : UniformHypergraph r V} {M : Finset (Finset V)}
    (hM : IsCodimOneMatching H M) : M ⊆ H.edges :=
  hM.1

/-- Distinct edges in an $(r - 1)$-matching share no `(r - 1)`-element subset. -/
theorem IsCodimOneMatching.pairwise {H : UniformHypergraph r V} {M : Finset (Finset V)}
    (hM : IsCodimOneMatching H M) :
    (M : Set (Finset V)).Pairwise fun e₁ e₂ ↦
      ¬ ∃ s : Finset V, s.card = r - 1 ∧ s ⊆ e₁ ∧ s ⊆ e₂ :=
  hM.2

/-- The empty edge set is an $(r - 1)$-matching of every `r`-uniform hypergraph. -/
@[simp]
theorem isCodimOneMatching_empty (H : UniformHypergraph r V) : IsCodimOneMatching H ∅ := by
  simp [isCodimOneMatching_iff]

/-- Every single edge of `H` forms an $(r - 1)$-matching. -/
@[simp]
theorem isCodimOneMatching_singleton_iff {H : UniformHypergraph r V} {e : Finset V} :
    IsCodimOneMatching H {e} ↔ e ∈ H.edges := by
  simp [isCodimOneMatching_iff, Finset.singleton_subset_iff]

/-- Subsets of an $(r - 1)$-matching are $(r - 1)$-matchings. -/
theorem IsCodimOneMatching.subset {H : UniformHypergraph r V} {M M' : Finset (Finset V)}
    (hM : IsCodimOneMatching H M) (hsub : M' ⊆ M) : IsCodimOneMatching H M' :=
  ⟨hsub.trans hM.1, hM.2.mono hsub⟩

/-- Equivalence between `IsCodimOneMatching` and every `(r - 1)`-set lying in at most one edge of
`M`. -/
theorem isCodimOneMatching_iff_forall_card_filter_le_one [DecidableEq V]
    {H : UniformHypergraph r V} {M : Finset (Finset V)} :
    IsCodimOneMatching H M ↔
      M ⊆ H.edges ∧ ∀ s : Finset V, s.card = r - 1 → (M.filter (s ⊆ ·)).card ≤ 1 := by
  refine and_congr_right fun _ ↦
    ⟨fun hpair s hs ↦ ?_, fun hle e₁ he₁ e₂ he₂ hne ⟨s, hs, h₁, h₂⟩ ↦ ?_⟩
  · rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    rw [Finset.mem_filter] at he₁ he₂
    by_contra hne
    exact hpair he₁.1 he₂.1 hne ⟨s, hs, he₁.2, he₂.2⟩
  · have h1 := hle s hs
    have he₁' : e₁ ∈ M.filter (s ⊆ ·) := Finset.mem_filter.mpr ⟨he₁, h₁⟩
    have he₂' : e₂ ∈ M.filter (s ⊆ ·) := Finset.mem_filter.mpr ⟨he₂, h₂⟩
    exact hne (Finset.card_le_one.mp h1 e₁ he₁' e₂ he₂')

/-- In an $(r - 1)$-matching `M`, every `(r - 1)`-set lies in at most one edge of `M`. -/
theorem IsCodimOneMatching.card_filter_le_one [DecidableEq V] {H : UniformHypergraph r V}
    {M : Finset (Finset V)} (hM : IsCodimOneMatching H M) {s : Finset V} (hs : s.card = r - 1) :
    (M.filter (s ⊆ ·)).card ≤ 1 :=
  (isCodimOneMatching_iff_forall_card_filter_le_one.mp hM).2 s hs

/-- Characterization of `IsCodimOneMatching` via intersection cardinalities
`(e₁ ∩ e₂).card < r - 1`. -/
theorem isCodimOneMatching_iff_pairwise_inter_card_lt [DecidableEq V]
    {H : UniformHypergraph r V} {M : Finset (Finset V)} :
    IsCodimOneMatching H M ↔
      M ⊆ H.edges ∧ (M : Set (Finset V)).Pairwise fun e₁ e₂ ↦ (e₁ ∩ e₂).card < r - 1 := by
  refine and_congr_right fun _ ↦ forall₅_congr fun e₁ _ e₂ _ _ ↦ ?_
  dsimp only
  rw [← not_le]
  refine not_congr ⟨fun ⟨s, hs, h₁, h₂⟩ ↦ ?_, fun hle ↦ ?_⟩
  · rw [← hs]
    exact Finset.card_le_card (Finset.subset_inter h₁ h₂)
  · obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hle
    exact ⟨s, hs_card, hs_sub.trans Finset.inter_subset_left,
      hs_sub.trans Finset.inter_subset_right⟩

/-- For two distinct edges of an `r`-uniform hypergraph, sharing `r - 1` vertices is equivalent to
having intersection cardinality `r - 1`. -/
theorem inter_card_eq_sub_one_iff_exists_sub [DecidableEq V] {H : UniformHypergraph r V}
    {e₁ e₂ : Finset V} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (hne : e₁ ≠ e₂) :
    (e₁ ∩ e₂).card = r - 1 ↔ ∃ s : Finset V, s.card = r - 1 ∧ s ⊆ e₁ ∧ s ⊆ e₂ := by
  constructor
  · intro hcard
    exact ⟨e₁ ∩ e₂, hcard, Finset.inter_subset_left, Finset.inter_subset_right⟩
  · rintro ⟨s, hs, h₁, h₂⟩
    have hge : r - 1 ≤ (e₁ ∩ e₂).card := hs ▸ Finset.card_le_card (Finset.subset_inter h₁ h₂)
    have hlt : (e₁ ∩ e₂).card < r := by
      have hle : (e₁ ∩ e₂).card ≤ e₁.card := Finset.card_le_card Finset.inter_subset_left
      rw [H.edge_card e₁ he₁] at hle
      refine lt_of_le_of_ne hle fun heq ↦ hne ?_
      have he₁_eq : e₁ ∩ e₂ = e₁ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [H.edge_card e₁ he₁, heq])
      have hsub : e₁ ⊆ e₂ := he₁_eq ▸ Finset.inter_subset_right
      exact Finset.eq_of_subset_of_card_le hsub
        (by rw [H.edge_card e₁ he₁, H.edge_card e₂ he₂])
    omega

/-- The **$(r - 1)$-matching number** `ν(H)`: the maximum cardinality of an $(r - 1)$-matching of
`H`. -/
noncomputable def codimOneMatchingNum (H : UniformHypergraph r V) : ℕ :=
  sSup (Finset.card '' {M : Finset (Finset V) | IsCodimOneMatching H M})

/-- Definitional unfolding of `codimOneMatchingNum`. -/
lemma codimOneMatchingNum_def (H : UniformHypergraph r V) :
    codimOneMatchingNum H =
      sSup (Finset.card '' {M : Finset (Finset V) | IsCodimOneMatching H M}) := by rfl

private lemma bddAbove_card_image_isCodimOneMatching (H : UniformHypergraph r V) :
    BddAbove (Finset.card '' {M : Finset (Finset V) | IsCodimOneMatching H M}) := by
  refine ⟨H.edges.card, ?_⟩
  rintro _ ⟨M, hM, rfl⟩
  exact Finset.card_le_card hM.1

private lemma nonempty_card_image_isCodimOneMatching (H : UniformHypergraph r V) :
    (Finset.card '' {M : Finset (Finset V) | IsCodimOneMatching H M}).Nonempty :=
  ⟨0, ∅, isCodimOneMatching_empty H, Finset.card_empty⟩

/-- Every $(r - 1)$-matching of `H` has cardinality at most `codimOneMatchingNum H`. -/
theorem IsCodimOneMatching.card_le_codimOneMatchingNum {H : UniformHypergraph r V}
    {M : Finset (Finset V)} (hM : IsCodimOneMatching H M) :
    M.card ≤ codimOneMatchingNum H :=
  le_csSup (bddAbove_card_image_isCodimOneMatching H) ⟨M, hM, rfl⟩

/-- There exists an $(r - 1)$-matching of `H` attaining `codimOneMatchingNum H`. -/
theorem exists_isCodimOneMatching_card_eq (H : UniformHypergraph r V) :
    ∃ M : Finset (Finset V), IsCodimOneMatching H M ∧ M.card = codimOneMatchingNum H := by
  have hmem : codimOneMatchingNum H ∈
      Finset.card '' {M : Finset (Finset V) | IsCodimOneMatching H M} :=
    Nat.sSup_mem (nonempty_card_image_isCodimOneMatching H)
      (bddAbove_card_image_isCodimOneMatching H)
  rcases hmem with ⟨M, hM, hcard⟩
  exact ⟨M, hM, hcard⟩

/-- If `H.edges` is nonempty, then `1 ≤ codimOneMatchingNum H`. -/
theorem one_le_codimOneMatchingNum_of_nonempty {H : UniformHypergraph r V}
    (hne : H.edges.Nonempty) : 1 ≤ codimOneMatchingNum H := by
  rcases hne with ⟨e, he⟩
  simpa using (isCodimOneMatching_singleton_iff.mpr he).card_le_codimOneMatchingNum

/-- The matching number `ν(H)` is at most `#H.edges`. -/
theorem codimOneMatchingNum_le_card_edges (H : UniformHypergraph r V) :
    codimOneMatchingNum H ≤ H.edges.card := by
  obtain ⟨M, hM, hMcard⟩ := exists_isCodimOneMatching_card_eq H
  rw [← hMcard]
  exact Finset.card_le_card hM.1

/-- The empty hypergraph has `codimOneMatchingNum = 0`. -/
@[simp]
theorem codimOneMatchingNum_empty (r : ℕ) (V : Type*) :
    codimOneMatchingNum (empty r V) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using codimOneMatchingNum_le_card_edges (empty r V))

end CodimOneMatchings

section CodimOneTransversalsAndIntegralBounds

variable {r : ℕ} {V : Type*}

/-- A family `T` of `(r - 1)`-element vertex subsets is an **$(r - 1)$-transversal** of `H` if
every edge of `H` contains at least one member of `T`. -/
def IsCodimOneTransversal (H : UniformHypergraph r V) (T : Finset (Finset V)) : Prop :=
  (∀ s ∈ T, s.card = r - 1) ∧ ∀ e ∈ H.edges, ∃ s ∈ T, s ⊆ e

/-- Definitional unfolding of `IsCodimOneTransversal`. -/
lemma isCodimOneTransversal_def (H : UniformHypergraph r V) (T : Finset (Finset V)) :
    IsCodimOneTransversal H T ↔
      (∀ s ∈ T, s.card = r - 1) ∧ ∀ e ∈ H.edges, ∃ s ∈ T, s ⊆ e := Iff.rfl

/-- Characterization of `IsCodimOneTransversal`. -/
@[grind =]
theorem isCodimOneTransversal_iff {H : UniformHypergraph r V} {T : Finset (Finset V)} :
    IsCodimOneTransversal H T ↔
      (∀ s ∈ T, s.card = r - 1) ∧ ∀ e ∈ H.edges, ∃ s ∈ T, s ⊆ e := Iff.rfl

/-- Every member of an $(r - 1)$-transversal has cardinality `r - 1`. -/
theorem IsCodimOneTransversal.card_eq {H : UniformHypergraph r V} {T : Finset (Finset V)}
    (hT : IsCodimOneTransversal H T) {s : Finset V} (hs : s ∈ T) : s.card = r - 1 :=
  hT.1 s hs

/-- Every edge of `H` contains some member of an $(r - 1)$-transversal. -/
theorem IsCodimOneTransversal.exists_subset {H : UniformHypergraph r V} {T : Finset (Finset V)}
    (hT : IsCodimOneTransversal H T) {e : Finset V} (he : e ∈ H.edges) : ∃ s ∈ T, s ⊆ e :=
  hT.2 e he

/-- On a finite vertex type `V`, all `(r - 1)`-subsets of `V` form an $(r - 1)$-transversal of
`H`. -/
theorem isCodimOneTransversal_powersetCard_univ [Fintype V] (H : UniformHypergraph r V) :
    IsCodimOneTransversal H ((univ : Finset V).powersetCard (r - 1)) := by
  refine ⟨fun s hs ↦ (Finset.mem_powersetCard.mp hs).2, fun e he ↦ ?_⟩
  have hle : r - 1 ≤ e.card := by rw [H.edge_card e he]; exact Nat.sub_le r 1
  obtain ⟨s, hse, hscard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hscard⟩, hse⟩

/-- The **$(r - 1)$-transversal number** `τ(H)`: the minimum cardinality of an
$(r - 1)$-transversal of `H`. -/
noncomputable def codimOneTransversalNum (H : UniformHypergraph r V) : ℕ :=
  sInf (Finset.card '' {T : Finset (Finset V) | IsCodimOneTransversal H T})

/-- Definitional unfolding of `codimOneTransversalNum`. -/
lemma codimOneTransversalNum_def (H : UniformHypergraph r V) :
    codimOneTransversalNum H =
      sInf (Finset.card '' {T : Finset (Finset V) | IsCodimOneTransversal H T}) := by rfl

/-- Every $(r - 1)$-transversal of `H` has cardinality at least `codimOneTransversalNum H`. -/
theorem IsCodimOneTransversal.codimOneTransversalNum_le {H : UniformHypergraph r V}
    {T : Finset (Finset V)} (hT : IsCodimOneTransversal H T) :
    codimOneTransversalNum H ≤ T.card :=
  Nat.sInf_le ⟨T, hT, rfl⟩

/-- There exists an $(r - 1)$-transversal of `H` attaining `codimOneTransversalNum H`. -/
theorem exists_isCodimOneTransversal_card_eq (H : UniformHypergraph r V) :
    ∃ T : Finset (Finset V), IsCodimOneTransversal H T ∧ T.card = codimOneTransversalNum H := by
  classical
  let T₀ : Finset (Finset V) := H.edges.biUnion fun e ↦ e.powersetCard (r - 1)
  have hT₀ : IsCodimOneTransversal H T₀ := by
    refine ⟨fun s hs ↦ ?_, fun e he ↦ ?_⟩
    · rcases Finset.mem_biUnion.mp hs with ⟨_, _, hse⟩
      exact (Finset.mem_powersetCard.mp hse).2
    · have hle : r - 1 ≤ e.card := by rw [H.edge_card e he]; exact Nat.sub_le r 1
      obtain ⟨s, hse, hscard⟩ := Finset.exists_subset_card_eq hle
      exact ⟨s, Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_powersetCard.mpr ⟨hse, hscard⟩⟩, hse⟩
  have hne : (Finset.card '' {T : Finset (Finset V) | IsCodimOneTransversal H T}).Nonempty :=
    ⟨_, _, hT₀, rfl⟩
  have hmem : codimOneTransversalNum H ∈
      Finset.card '' {T : Finset (Finset V) | IsCodimOneTransversal H T} :=
    Nat.sInf_mem hne
  rcases hmem with ⟨T, hT, hcard⟩
  exact ⟨T, hT, hcard⟩

/-- The empty hypergraph has `codimOneTransversalNum = 0`. -/
@[simp]
theorem codimOneTransversalNum_empty (r : ℕ) (V : Type*) :
    codimOneTransversalNum (empty r V) = 0 :=
  Nat.eq_zero_of_le_zero <|
    (show IsCodimOneTransversal (empty r V) ∅ from
      ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ h ↦ by simp at h⟩)
      |>.codimOneTransversalNum_le

/-- By maximality of an $(r - 1)$-matching `M`, every edge of `H` contains an `(r - 1)`-subset
of some edge of `M`. -/
theorem exists_subset_of_isMaximalCodimOneMatching {H : UniformHypergraph r V}
    {M : Finset (Finset V)} (hM : IsCodimOneMatching H M)
    (hmax : ∀ M' : Finset (Finset V), IsCodimOneMatching H M' → M ⊆ M' → M' = M)
    {e : Finset V} (he : e ∈ H.edges) :
    ∃ e' ∈ M, ∃ s : Finset V, s.card = r - 1 ∧ s ⊆ e' ∧ s ⊆ e := by
  classical
  by_cases heM : e ∈ M
  · have hle : r - 1 ≤ e.card := by rw [H.edge_card e he]; exact Nat.sub_le r 1
    obtain ⟨s, hse, hscard⟩ := Finset.exists_subset_card_eq hle
    exact ⟨e, heM, s, hscard, hse, hse⟩
  · have hnot : ¬ IsCodimOneMatching H (insert e M) := by
      intro hins
      have heq := hmax (insert e M) hins (Finset.subset_insert e M)
      exact heM (heq ▸ Finset.mem_insert_self e M)
    simp only [isCodimOneMatching_iff, Set.Pairwise] at hnot
    push Not at hnot
    obtain ⟨e₁, he₁, e₂, he₂, hne, s, hscard, hs₁, hs₂⟩ :=
      hnot (Finset.insert_subset_iff.mpr ⟨he, hM.1⟩)
    rcases Finset.mem_insert.mp he₁ with rfl | he₁M <;>
      rcases Finset.mem_insert.mp he₂ with rfl | he₂M
    · exact absurd rfl hne
    · exact ⟨e₂, he₂M, s, hscard, hs₂, hs₁⟩
    · exact ⟨e₁, he₁M, s, hscard, hs₁, hs₂⟩
    · exact absurd ⟨s, hscard, hs₁, hs₂⟩ (hM.2 he₁M he₂M hne)

/-- **Weak matching–transversal duality (`ν(H) ≤ τ(H)`)**: every $(r - 1)$-matching `M` and every
$(r - 1)$-transversal `T` satisfy `M.card ≤ T.card`. -/
theorem IsCodimOneMatching.card_le_of_isCodimOneTransversal {H : UniformHypergraph r V}
    {M T : Finset (Finset V)} (hM : IsCodimOneMatching H M) (hT : IsCodimOneTransversal H T) :
    M.card ≤ T.card := by
  classical
  have hpick : ∀ e : {e : Finset V // e ∈ M}, ∃ s ∈ T, s ⊆ e.1 :=
    fun e ↦ hT.2 e.1 (hM.1 e.2)
  let f : {e : Finset V // e ∈ M} → {s : Finset V // s ∈ T} :=
    fun e ↦ ⟨(hpick e).choose, (hpick e).choose_spec.1⟩
  have hfinj : Function.Injective f := by
    intro e₁ e₂ heq
    have hs₁ : (f e₁).1 ⊆ e₁.1 := (hpick e₁).choose_spec.2
    have hs₂ : (f e₂).1 ⊆ e₂.1 := (hpick e₂).choose_spec.2
    have hcard : (f e₁).1.card = r - 1 := hT.1 _ (f e₁).2
    have heq' : (f e₁).1 = (f e₂).1 := congrArg Subtype.val heq
    rw [← heq'] at hs₂
    by_contra hne
    exact hM.2 e₁.2 e₂.2 (Subtype.coe_ne_coe.mpr hne) ⟨(f e₁).1, hcard, hs₁, hs₂⟩
  simpa using Fintype.card_le_of_injective f hfinj

/-- **Integral weak duality (`ν(H) ≤ τ(H)`)**: for every `r`-uniform hypergraph `H`,
`codimOneMatchingNum H ≤ codimOneTransversalNum H`. -/
theorem codimOneMatchingNum_le_codimOneTransversalNum (H : UniformHypergraph r V) :
    codimOneMatchingNum H ≤ codimOneTransversalNum H := by
  obtain ⟨M, hM, hMcard⟩ := exists_isCodimOneMatching_card_eq H
  obtain ⟨T, hT, hTcard⟩ := exists_isCodimOneTransversal_card_eq H
  rw [← hMcard, ← hTcard]
  exact hM.card_le_of_isCodimOneTransversal hT

/-- **Greedy `r`-approximation (`τ(H) ≤ r * ν(H)`)**: for `1 ≤ r`, taking all `(r - 1)`-subsets
of edges in a maximum $(r - 1)$-matching yields an $(r - 1)$-transversal of size at most
`r * ν(H)`. -/
theorem codimOneTransversalNum_le_mul_codimOneMatchingNum
    (hr : 1 ≤ r) (H : UniformHypergraph r V) :
    codimOneTransversalNum H ≤ r * codimOneMatchingNum H := by
  classical
  obtain ⟨M, hM, hMcard⟩ := exists_isCodimOneMatching_card_eq H
  let T : Finset (Finset V) := M.biUnion fun e ↦ e.powersetCard (r - 1)
  have hmax : ∀ M' : Finset (Finset V), IsCodimOneMatching H M' → M ⊆ M' → M' = M := by
    intro M' hM' hsub
    have hle := hM'.card_le_codimOneMatchingNum
    rw [← hMcard] at hle
    exact (Finset.eq_of_subset_of_card_le hsub hle).symm
  have hT : IsCodimOneTransversal H T := by
    refine ⟨fun s hs ↦ ?_, fun e he ↦ ?_⟩
    · rcases Finset.mem_biUnion.mp hs with ⟨_, _, hse⟩
      exact (Finset.mem_powersetCard.mp hse).2
    · obtain ⟨e', he'M, s, hscard, hse', hse⟩ :=
        exists_subset_of_isMaximalCodimOneMatching hM hmax he
      exact ⟨s, Finset.mem_biUnion.mpr ⟨e', he'M, Finset.mem_powersetCard.mpr ⟨hse', hscard⟩⟩,
        hse⟩
  calc
    codimOneTransversalNum H ≤ T.card := hT.codimOneTransversalNum_le
    _ ≤ ∑ e ∈ M, (e.powersetCard (r - 1)).card := Finset.card_biUnion_le
    _ = ∑ _e ∈ M, r := by
      refine Finset.sum_congr rfl fun e heM ↦ ?_
      rw [Finset.card_powersetCard, H.edge_card e (hM.1 heM)]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
      simp [Nat.choose_succ_self_right]
    _ = r * codimOneMatchingNum H := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm, hMcard]

end CodimOneTransversalsAndIntegralBounds

end Papers.arxiv_2609_35836
