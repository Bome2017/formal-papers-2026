module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedat Levi Alev, Uriya A. First,
   "Hypergraph Samplers: Typical and Worst Case Behavior", arXiv:2601.20039,
   https://arxiv.org/abs/2601.20039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.SetBernoulli
public import Papers.arxiv_2601_20039.Defs

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Meeting Probabilities, Expected Confined-Edge Fractions, and Hypergraph Rewiring

Formalization of Sections 5.1, 5.2 (expected confined-edge fraction and modified Markov lemma),
1.3.4 (regular showcase proposition, repaired with the `(1 - γ)` factor), and 5.3 (vertex and edge
rewiring / flatification) from Vedat Levi Alev and Uriya A. First, *Hypergraph Samplers: Typical
and Worst Case Behavior* (`arXiv:2601.20039`).

## Main declarations

- `meetingSubsets`, `meetingSubsets_def`, `mem_meetingSubsets`,
  `card_meetingSubsets_le_of_disjoint_last`, `card_meetingSubsets_le_of_pairwiseDisjoint`,
  `uniformOn_meeting_ge_of_pairwiseDisjoint`,
  `sum_bernoulliWeight_meeting_eq_prod_of_pairwiseDisjoint`,
  `bernoulliExpectation_meeting_ge_of_pairwiseDisjoint`,
  `setBernoulli_real_meeting_eq_prod_of_pairwiseDisjoint`,
  `setBernoulli_real_meeting_ge_of_pairwiseDisjoint`
- `bernoulliExpectation_confinedEdges_div_ge`, `integral_setBernoulli_confinedEdges_div_ge`,
  `bernoulliExpectation_confinedEdges_div_ge_grouped`,
  `integral_setBernoulli_confinedEdges_div_ge_grouped`,
  `bernoulliExpectation_confinedEdges_div_ge_regular`,
  `integral_setBernoulli_confinedEdges_div_ge_regular`
- `prob_ge_expectation_sub_two_mul_and_event_pos`, `exists_mem_ge_expectation_sub_two_mul`,
  `exists_bernoulli_ge_expectation_sub_two_mul`
- `card_filter_degree_gt_le`, `card_filter_degree_gt_lt`, `exists_vertex_rewiring`,
  `exists_edge_rewiring`

## Source correspondence

`main.tex` (`arXiv:2601.20039`):
- `\label{LM:meeting-count}` (§5.1): `meetingSubsets`, `card_meetingSubsets_le_of_disjoint_last`.
- `\label{PR:meeting-probability}` (§5.1): `card_meetingSubsets_le_of_pairwiseDisjoint`,
  `uniformOn_meeting_ge_of_pairwiseDisjoint`,
  `sum_bernoulliWeight_meeting_eq_prod_of_pairwiseDisjoint`,
  `bernoulliExpectation_meeting_ge_of_pairwiseDisjoint`,
  `setBernoulli_real_meeting_eq_prod_of_pairwiseDisjoint`,
  `setBernoulli_real_meeting_ge_of_pairwiseDisjoint`.
- `\label{PR:edges-fraction-avg}` (§5.2): `bernoulliExpectation_confinedEdges_div_ge`,
  `integral_setBernoulli_confinedEdges_div_ge`,
  `bernoulliExpectation_confinedEdges_div_ge_grouped`,
  `integral_setBernoulli_confinedEdges_div_ge_grouped`.
- `\label{RM:edges-frac-avg-regular}` (§5.2) & `\label{PR:edge_fraction_show}` (§1.3.4):
  `bernoulliExpectation_confinedEdges_div_ge_regular`,
  `integral_setBernoulli_confinedEdges_div_ge_regular`.
- `\label{LM:Markov-modified}` (§5.2): `prob_ge_expectation_sub_two_mul_and_event_pos`,
  `exists_mem_ge_expectation_sub_two_mul`, `exists_bernoulli_ge_expectation_sub_two_mul`.
- `\label{LM:vertex-flatification}` (§5.3): `card_filter_degree_gt_le`,
  `card_filter_degree_gt_lt`, `exists_vertex_rewiring`.
- `\label{LM:edge-flatification}` (§5.3): `exists_edge_rewiring`.

## Formalization notes

1. In `arXiv:2601.20039`, `\label{PR:edge_fraction_show}` (`\label{EQ:extra_density}`, §1.3.4)
   omits the `(1 - γ)` factor multiplying `(1 - (1 - γ)^(d - 1))^(d / r)` present in
   `\label{PR:edges-fraction-avg}` and `\label{RM:edges-frac-avg-regular}`; without `(1 - γ)`, the
   bound exceeds `1` as `γ → 1⁻`. The regular bounds proved here include `(1 - γ)`.
2. In `\label{LM:Markov-modified}` (§5.2), `0 ≤ b ≤ 1` allows `b = 1` with `P(S) = 0`, where
   `P((X ≥ a - 2 b) ∧ S) = 0`; the sharp domain `0 ≤ b < 1` is enforced here.
3. In the proof of `\label{LM:edge-flatification}` (§5.3), incidences may be added to hyperedges
   `e ∈ E \ E₀` with `|e| < k ≤ K`, so `H.inc e ⊆ H'.inc e` holds rather than equality, which
   still implies `confinedEdges H' A \ E₀ ⊆ confinedEdges H A`.
-/

public section

namespace Papers.arxiv_2601_20039

open MeasureTheory ProbabilityTheory
open scoped Finset ENNReal

noncomputable section

/-! ### Section 1: Meeting count and meeting probability (§5.1) -/

section MeetingProbability

variable {α : Type*}

/-- The collection `M(A₁, ..., Aₜ)` of `m`-element subsets `B ⊆ X` meeting every `A i`. -/
def meetingSubsets [DecidableEq α] (X : Finset α) (m : ℕ) {t : ℕ} (A : Fin t → Finset α) :
    Finset (Finset α) :=
  (X.powersetCard m).filter (fun B ↦ ∀ i, (B ∩ A i).Nonempty)

lemma meetingSubsets_def [DecidableEq α] (X : Finset α) (m : ℕ) {t : ℕ} (A : Fin t → Finset α) :
    meetingSubsets X m A = (X.powersetCard m).filter (fun B ↦ ∀ i, (B ∩ A i).Nonempty) := by rfl

@[simp]
lemma mem_meetingSubsets [DecidableEq α] {X : Finset α} {m t : ℕ} {A : Fin t → Finset α}
    {B : Finset α} :
    B ∈ meetingSubsets X m A ↔ B ⊆ X ∧ #B = m ∧ ∀ i, (B ∩ A i).Nonempty := by
  simp [meetingSubsets, Finset.mem_powersetCard, and_assoc]

private lemma card_sdiff_eq_card_sdiff [DecidableEq α] {S T : Finset α} (h : #S = #T) :
    #(S \ T) = #(T \ S) := by
  have h1 := Finset.card_sdiff_add_card_inter S T
  have h2 := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm] at h2; omega

/-- Involution on `α` exchanging `S \ T` and `T \ S` and fixing all other elements. -/
private def swapDiffPerm [DecidableEq α] {S T : Finset α} (h : #S = #T) : Equiv.Perm α :=
  let σ : (S \ T : Finset α) ≃ (T \ S : Finset α) :=
    Finset.equivOfCardEq (card_sdiff_eq_card_sdiff h)
  let f : α → α := fun x ↦
    if hx₁ : x ∈ S \ T then (σ ⟨x, hx₁⟩ : α)
    else if hx₂ : x ∈ T \ S then (σ.symm ⟨x, hx₂⟩ : α)
    else x
  have hf_inv : Function.Involutive f := fun x ↦ by
    dsimp only [f]
    by_cases hx₁ : x ∈ S \ T
    · have hm : (σ ⟨x, hx₁⟩ : α) ∈ T \ S := (σ ⟨x, hx₁⟩).2
      have hnot : (σ ⟨x, hx₁⟩ : α) ∉ S \ T := fun h' ↦
        (Finset.mem_sdiff.mp hm).2 (Finset.mem_sdiff.mp h').1
      simp [hx₁, hnot, hm]
    · by_cases hx₂ : x ∈ T \ S
      · have hm : (σ.symm ⟨x, hx₂⟩ : α) ∈ S \ T := (σ.symm ⟨x, hx₂⟩).2
        simp [hx₁, hx₂, hm]
      · simp [hx₁, hx₂]
  hf_inv.toPerm f

private lemma swapDiffPerm_mem_right [DecidableEq α] {S T : Finset α} (h : #S = #T) {x : α}
    (hx : x ∈ S \ T) : swapDiffPerm h x ∈ T \ S := by
  change (if hx₁ : x ∈ S \ T then _ else _) ∈ T \ S
  simp [hx]

private lemma swapDiffPerm_eq_self [DecidableEq α] {S T : Finset α} (h : #S = #T) {x : α}
    (hx₁ : x ∉ S \ T) (hx₂ : x ∉ T \ S) : swapDiffPerm h x = x := by
  change (if h1 : x ∈ S \ T then _ else if h2 : x ∈ T \ S then _ else x) = x
  simp [hx₁, hx₂]

private lemma swapDiffPerm_involutive [DecidableEq α] {S T : Finset α} (h : #S = #T) (x : α) :
    swapDiffPerm h (swapDiffPerm h x) = x :=
  (swapDiffPerm h).symm_apply_apply x

private lemma swapDiffPerm_eq_self_of_notMem [DecidableEq α] {X S T : Finset α} (hS : S ⊆ X)
    (hT : T ⊆ X) (h : #S = #T) {x : α} (hx : x ∉ X) : swapDiffPerm h x = x :=
  swapDiffPerm_eq_self h (fun h1 ↦ hx (hS (Finset.mem_sdiff.mp h1).1))
    (fun h2 ↦ hx (hT (Finset.mem_sdiff.mp h2).1))

private lemma perm_mem_iff_of_fix_compl {X : Finset α} {π : Equiv.Perm α}
    (hπ : ∀ x, x ∉ X → π x = x) (x : α) : π x ∈ X ↔ x ∈ X :=
  ⟨fun hpx ↦ by_contra fun hx ↦ hx (hπ x hx ▸ hpx),
   fun hx ↦ by_contra fun hpx ↦ hpx ((π.injective (hπ (π x) hpx)).symm ▸ hx)⟩

private lemma swapDiffPerm_map_eq [DecidableEq α] {S T : Finset α} (h : #S = #T) :
    S.map (swapDiffPerm h).toEmbedding = T := by
  ext y; rw [Finset.mem_map]
  constructor
  · rintro ⟨x, hxS, rfl⟩
    by_cases hxT : x ∈ T
    · rw [Equiv.toEmbedding_apply, swapDiffPerm_eq_self h (fun h1 ↦ (Finset.mem_sdiff.mp h1).2 hxT)
        (fun h2 ↦ (Finset.mem_sdiff.mp h2).2 hxS)]; exact hxT
    · exact (Finset.mem_sdiff.mp (swapDiffPerm_mem_right h (Finset.mem_sdiff.mpr ⟨hxS, hxT⟩))).1
  · intro hyT
    refine ⟨swapDiffPerm h y, ?_, swapDiffPerm_involutive h y⟩
    by_cases hyS : y ∈ S
    · rw [swapDiffPerm_eq_self h (fun h1 ↦ (Finset.mem_sdiff.mp h1).2 hyT)
        (fun h2 ↦ (Finset.mem_sdiff.mp h2).2 hyS)]; exact hyS
    · have hy2 : y ∈ T \ S := Finset.mem_sdiff.mpr ⟨hyT, hyS⟩
      have h1 : y ∉ S \ T := fun hst ↦ hyS (Finset.mem_sdiff.mp hst).1
      change (if h1' : y ∈ S \ T then _ else if h2' : y ∈ T \ S then _ else y) ∈ S
      split_ifs
      exact (Finset.mem_sdiff.mp (Subtype.coe_prop _)).1

/-- **Lemma `LM:meeting-count`**: replacing the last set `A_t` with an equal-size subset `A' ⊆ X`
disjoint from `A₀, ..., A_{t-1}` cannot increase the number of `m`-element meeting subsets. -/
theorem card_meetingSubsets_le_of_disjoint_last [DecidableEq α] {X : Finset α} {m t : ℕ}
    {A : Fin (t + 1) → Finset α} {A' : Finset α}
    (hA : ∀ i, A i ⊆ X) (hA' : A' ⊆ X) (hcard : #A' = #(A (Fin.last t)))
    (hdisj : ∀ i : Fin t, Disjoint A' (A i.castSucc)) :
    #(meetingSubsets X m (Fin.snoc (fun i : Fin t ↦ A i.castSucc) A')) ≤
      #(meetingSubsets X m A) := by
  let Alast : Finset α := A (Fin.last t)
  let τ : Equiv.Perm α := swapDiffPerm (S := A') (T := Alast) hcard
  let Ψ : Finset α → Finset α := fun B ↦
    if (B ∩ Alast).Nonempty then B else B.map τ.toEmbedding
  have hτX : ∀ x, τ x ∈ X ↔ x ∈ X :=
    perm_mem_iff_of_fix_compl fun _ hx ↦
      swapDiffPerm_eq_self_of_notMem hA' (hA (Fin.last t)) hcard hx
  have hmeet_iff : ∀ B ∈ meetingSubsets X m (Fin.snoc (fun i : Fin t ↦ A i.castSucc) A'),
      (Ψ B ∩ A').Nonempty ↔ (B ∩ Alast).Nonempty := by
    intro B hB
    rw [mem_meetingSubsets] at hB
    by_cases hBl : (B ∩ Alast).Nonempty
    · simp only [Ψ, hBl, ↓reduceIte, iff_true]
      simpa [Fin.snoc_last] using hB.2.2 (Fin.last t)
    · simp only [Ψ, hBl, ↓reduceIte, iff_false]
      rintro ⟨y, hy⟩
      rcases Finset.mem_inter.mp hy with ⟨hyMap, hyA'⟩
      rcases Finset.mem_map.mp hyMap with ⟨x, hxB, rfl⟩
      have hxAl : x ∉ Alast := fun hxA ↦ hBl ⟨x, Finset.mem_inter.mpr ⟨hxB, hxA⟩⟩
      by_cases hxA' : x ∈ A'
      · exact (Finset.mem_sdiff.mp (swapDiffPerm_mem_right hcard
          (Finset.mem_sdiff.mpr ⟨hxA', hxAl⟩))).2 hyA'
      · have hfix : τ x = x := swapDiffPerm_eq_self hcard
          (fun h1 ↦ hxA' (Finset.mem_sdiff.mp h1).1) (fun h2 ↦ hxAl (Finset.mem_sdiff.mp h2).1)
        exact hxA' (hfix ▸ hyA')
  refine Finset.card_le_card_of_injOn Ψ ?_ ?_
  · intro B hB
    rw [Finset.mem_coe, mem_meetingSubsets] at hB ⊢
    rcases hB with ⟨hBX, hBm, hBmeet⟩
    by_cases hBl : (B ∩ Alast).Nonempty
    · simp only [Ψ, hBl, ↓reduceIte]
      exact ⟨hBX, hBm, Fin.lastCases hBl fun j ↦ by
        simpa [Fin.snoc_castSucc] using hBmeet j.castSucc⟩
    · simp only [Ψ, hBl, ↓reduceIte]
      refine ⟨fun y hy ↦ ?_, by rw [Finset.card_map, hBm], Fin.lastCases ?_ fun j ↦ ?_⟩
      · rcases Finset.mem_map.mp hy with ⟨x, hxB, rfl⟩; exact (hτX x).mpr (hBX hxB)
      · obtain ⟨x, hx⟩ := by simpa [Fin.snoc_last] using hBmeet (Fin.last t)
        rcases Finset.mem_inter.mp hx with ⟨hxB, hxA'⟩
        have hxAl : x ∉ Alast := fun hxA ↦ hBl ⟨x, Finset.mem_inter.mpr ⟨hxB, hxA⟩⟩
        have hmem := swapDiffPerm_mem_right hcard (Finset.mem_sdiff.mpr ⟨hxA', hxAl⟩)
        exact ⟨τ x, Finset.mem_inter.mpr
          ⟨Finset.mem_map.mpr ⟨x, hxB, rfl⟩, (Finset.mem_sdiff.mp hmem).1⟩⟩
      · obtain ⟨x, hx⟩ := by simpa [Fin.snoc_castSucc] using hBmeet j.castSucc
        rcases Finset.mem_inter.mp hx with ⟨hxB, hxAj⟩
        have hxA' : x ∉ A' := Finset.disjoint_right.mp (hdisj j) hxAj
        have hxAl : x ∉ Alast := fun hxA ↦ hBl ⟨x, Finset.mem_inter.mpr ⟨hxB, hxA⟩⟩
        have hfix : τ x = x := swapDiffPerm_eq_self hcard
          (fun h1 ↦ hxA' (Finset.mem_sdiff.mp h1).1) (fun h2 ↦ hxAl (Finset.mem_sdiff.mp h2).1)
        exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨x, hxB, hfix⟩, hxAj⟩⟩
  · intro B hB C hC hEq
    rw [Finset.mem_coe] at hB hC
    by_cases hBl : (B ∩ Alast).Nonempty
    · have hCl : (C ∩ Alast).Nonempty := (hmeet_iff C hC).mp (hEq ▸ (hmeet_iff B hB).mpr hBl)
      simpa [Ψ, hBl, hCl] using hEq
    · have hCl : ¬ (C ∩ Alast).Nonempty := fun h ↦
        hBl ((hmeet_iff B hB).mp (hEq.symm ▸ (hmeet_iff C hC).mpr h))
      simp only [Ψ, hBl, hCl, ↓reduceIte] at hEq
      exact Finset.map_injective τ.toEmbedding hEq

private lemma meetingSubsets_comp_equiv [DecidableEq α] (X : Finset α) (m : ℕ) {t : ℕ}
    (A : Fin t → Finset α) (e : Fin t ≃ Fin t) :
    meetingSubsets X m (A ∘ e) = meetingSubsets X m A := by
  ext B; simp only [mem_meetingSubsets, Function.comp_apply]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩

private lemma card_meetingSubsets_map_perm [DecidableEq α] {X : Finset α} {m t : ℕ}
    (A : Fin t → Finset α) {π : Equiv.Perm α} (hπ : ∀ x, x ∉ X → π x = x) :
    #(meetingSubsets X m (fun i ↦ (A i).map π.toEmbedding)) = #(meetingSubsets X m A) := by
  have hπX := perm_mem_iff_of_fix_compl hπ
  symm
  refine Finset.card_nbij' (fun B ↦ B.map π.toEmbedding) (fun B ↦ B.map π.symm.toEmbedding)
    ?_ ?_ (fun _ _ ↦ by ext x; simp) (fun _ _ ↦ by ext x; simp)
  · intro B hB
    rw [Finset.mem_coe, mem_meetingSubsets] at hB ⊢
    refine ⟨fun y hy ↦ ?_, by rw [Finset.card_map, hB.2.1], fun i ↦ ?_⟩
    · rcases Finset.mem_map.mp hy with ⟨x, hxB, rfl⟩; exact (hπX x).mpr (hB.1 hxB)
    · obtain ⟨x, hx⟩ := hB.2.2 i
      rcases Finset.mem_inter.mp hx with ⟨hxB, hxA⟩
      exact ⟨π x, Finset.mem_inter.mpr
        ⟨Finset.mem_map.mpr ⟨x, hxB, rfl⟩, Finset.mem_map.mpr ⟨x, hxA, rfl⟩⟩⟩
  · intro B hB
    rw [Finset.mem_coe, mem_meetingSubsets] at hB ⊢
    refine ⟨fun y hy ↦ ?_, by rw [Finset.card_map, hB.2.1], fun i ↦ ?_⟩
    · rcases Finset.mem_map.mp hy with ⟨x, hxB, rfl⟩
      exact (hπX (π.symm x)).mp (by simpa using hB.1 hxB)
    · obtain ⟨x, hx⟩ := hB.2.2 i
      rcases Finset.mem_inter.mp hx with ⟨hxB, hxA⟩
      rcases Finset.mem_map.mp hxA with ⟨z, hzA, rfl⟩
      exact ⟨z, Finset.mem_inter.mpr
        ⟨Finset.mem_map.mpr ⟨π z, hxB, π.symm_apply_apply z⟩, hzA⟩⟩

private lemma exists_perm_triangular :
    ∀ {t : ℕ} {X : Finset α} {A A' : Fin t → Finset α},
      (∀ i, A i ⊆ X) → (∀ i, A' i ⊆ X) → (∀ i, #(A i) = #(A' i)) →
      Pairwise (fun i j ↦ Disjoint (A' i) (A' j)) →
      ∃ π : Equiv.Perm α, (∀ x, x ∉ X → π x = x) ∧
        ∀ i j : Fin t, i < j → Disjoint ((A' j).map π.toEmbedding) (A i)
  | 0, _, _, _, _, _, _, _ => ⟨Equiv.refl α, fun _ _ ↦ rfl, fun i ↦ Fin.elim0 i⟩
  | t + 1, X, A, A', hA, hA', hcard, hdisj => by
    classical
    let U : Finset α := Finset.univ.biUnion (fun i : Fin t ↦ A i.castSucc)
    have hUX : U ⊆ X := Finset.biUnion_subset.mpr fun i _ ↦ hA i.castSucc
    have hUcard : #U ≤ ∑ i : Fin t, #(A' i.castSucc) :=
      Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun i _ ↦ hcard i.castSucc)
    have hsum_le : (∑ i : Fin t, #(A' i.castSucc)) + #(A' (Fin.last t)) ≤ #X := by
      rw [← Fin.sum_univ_castSucc (f := fun i ↦ #(A' i)),
        ← Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij)]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ ↦ hA' i)
    obtain ⟨S, hSXU, hScard⟩ := Finset.exists_subset_card_eq
      (show #(A' (Fin.last t)) ≤ #(X \ U) by rw [Finset.card_sdiff_of_subset hUX]; omega)
    have hSX : S ⊆ X := hSXU.trans Finset.sdiff_subset
    have hSU : Disjoint S U := Finset.disjoint_of_subset_left hSXU Finset.sdiff_disjoint
    let π₁ : Equiv.Perm α := swapDiffPerm (S := A' (Fin.last t)) (T := S) hScard.symm
    have hπ₁_fix : ∀ x, x ∉ X → π₁ x = x := fun _ hx ↦
      swapDiffPerm_eq_self_of_notMem (hA' (Fin.last t)) hSX hScard.symm hx
    have hπ₁_X := perm_mem_iff_of_fix_compl hπ₁_fix
    have hπ₁_last : (A' (Fin.last t)).map π₁.toEmbedding = S := swapDiffPerm_map_eq hScard.symm
    let A'' : Fin (t + 1) → Finset α := fun i ↦ (A' i).map π₁.toEmbedding
    have hA''_sub : ∀ i : Fin t, A'' i.castSucc ⊆ X \ S := fun i y hy ↦ by
      rcases Finset.mem_map.mp hy with ⟨x, hxA', rfl⟩
      refine Finset.mem_sdiff.mpr ⟨(hπ₁_X x).mpr (hA' i.castSucc hxA'), fun hSmem ↦ ?_⟩
      rw [← hπ₁_last, Finset.mem_map] at hSmem
      rcases hSmem with ⟨z, hz, hzx⟩
      exact Finset.disjoint_left.mp (hdisj (Fin.castSucc_lt_last i).ne) hxA' (π₁.injective hzx ▸ hz)
    have hA_sub : ∀ i : Fin t, A i.castSucc ⊆ X \ S := fun i y hy ↦
      Finset.mem_sdiff.mpr ⟨hA i.castSucc hy,
        Finset.disjoint_right.mp hSU (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hy⟩)⟩
    have hA''_disj : Pairwise (fun i j : Fin t ↦ Disjoint (A'' i.castSucc) (A'' j.castSucc)) := by
      intro i j hij; rw [Finset.disjoint_left]; intro y hyi hyj
      rcases Finset.mem_map.mp hyi with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_map.mp hyj with ⟨x₂, hx₂, hEq⟩
      exact Finset.disjoint_left.mp (hdisj ((Fin.castSucc_injective t).ne hij)) hx₁
        (π₁.injective hEq ▸ hx₂)
    obtain ⟨π₂, hπ₂_fix, hπ₂_tri⟩ :=
      exists_perm_triangular hA_sub hA''_sub (fun i ↦ by simp [A'', hcard i.castSucc]) hA''_disj
    refine ⟨π₁.trans π₂, fun x hx ↦ by
      simp only [Equiv.trans_apply, hπ₁_fix x hx]
      exact hπ₂_fix x (fun h ↦ hx (Finset.mem_sdiff.mp h).1), fun i j hij ↦ ?_⟩
    have hmap : (A' j).map (π₁.trans π₂).toEmbedding = (A'' j).map π₂.toEmbedding := by
      dsimp only [A'']; rw [Finset.map_map]; rfl
    rw [hmap]
    refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j hij
    · intro hi_lt
      obtain ⟨i₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hi_lt.ne
      have hS_map : (A'' (Fin.last t)).map π₂.toEmbedding = S := by
        rw [show A'' (Fin.last t) = S from hπ₁_last]
        ext y; rw [Finset.mem_map]
        exact ⟨fun ⟨x, hxS, hxy⟩ ↦ hxy ▸
          (hπ₂_fix x (fun h ↦ (Finset.mem_sdiff.mp h).2 hxS)).symm ▸ hxS,
          fun hyS ↦ ⟨y, hyS, hπ₂_fix y (fun h ↦ (Finset.mem_sdiff.mp h).2 hyS)⟩⟩
      rw [hS_map]
      exact Finset.disjoint_of_subset_right
        (Finset.subset_biUnion_of_mem (fun k : Fin t ↦ A k.castSucc) (Finset.mem_univ i₀)) hSU
    · intro hi_lt
      obtain ⟨i₀, rfl⟩ := Fin.exists_castSucc_eq.mpr (hi_lt.trans (Fin.castSucc_lt_last j₀)).ne
      exact hπ₂_tri i₀ j₀ (Fin.castSucc_lt_castSucc_iff.mp hi_lt)

/-- **Proposition `PR:meeting-probability` (part (1), counting form)**: replacing `A₀, ..., A_{t-1}`
by pairwise disjoint subsets `A'₀, ..., A'_{t-1} ⊆ X` of the same cardinalities cannot increase
the number of `m`-element meeting subsets. -/
theorem card_meetingSubsets_le_of_pairwiseDisjoint [DecidableEq α] {X : Finset α} {m t : ℕ}
    {A A' : Fin t → Finset α}
    (hA : ∀ i, A i ⊆ X) (hA' : ∀ i, A' i ⊆ X)
    (hcard : ∀ i, #(A i) = #(A' i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (A' i) (A' j))) :
    #(meetingSubsets X m A') ≤ #(meetingSubsets X m A) := by
  obtain ⟨π, hπ_fix, hπ_tri⟩ := exists_perm_triangular hA hA' hcard hdisj
  have hπX := perm_mem_iff_of_fix_compl hπ_fix
  let B' : Fin t → Finset α := fun i ↦ (A' i).map π.toEmbedding
  have hB'_sub : ∀ i, B' i ⊆ X := fun i y hy ↦ by
    rcases Finset.mem_map.mp hy with ⟨x, hxA', rfl⟩; exact (hπX x).mpr (hA' i hxA')
  have hB'_card : ∀ i, #(B' i) = #(A i) := fun i ↦ by simp [B', hcard i]
  have hB'_disj : Pairwise (fun i j ↦ Disjoint (B' i) (B' j)) := by
    intro i j hij; rw [Finset.disjoint_left]; intro y hyi hyj
    rcases Finset.mem_map.mp hyi with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_map.mp hyj with ⟨x₂, hx₂, hEq⟩
    exact Finset.disjoint_left.mp (hdisj hij) hx₁ (π.injective hEq ▸ hx₂)
  rw [← card_meetingSubsets_map_perm A' hπ_fix]
  change #(meetingSubsets X m B') ≤ #(meetingSubsets X m A)
  cases t with
  | zero => rw [show B' = A from funext fun i ↦ Fin.elim0 i]
  | succ t =>
    let C : ℕ → Fin (t + 1) → Finset α := fun k i ↦ if i.1 < k then A i else B' i
    have hstep : ∀ k ≤ t + 1, #(meetingSubsets X m (C 0)) ≤ #(meetingSubsets X m (C k)) := by
      intro k hk
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        refine (ih (Nat.le_of_succ_le hk)).trans ?_
        let j : Fin (t + 1) := ⟨k, hk⟩
        let e : Fin (t + 1) ≃ Fin (t + 1) := Equiv.swap j (Fin.last t)
        have hsnoc_eq : C k ∘ e =
            Fin.snoc (fun i : Fin t ↦ (C (k + 1) ∘ e) i.castSucc) (B' j) := by
          funext i
          refine Fin.lastCases (by simp [Fin.snoc_last, e, C, j]) (fun i₀ ↦ ?_) i
          simp only [Fin.snoc_castSucc, Function.comp_apply, C]
          have hne : e i₀.castSucc ≠ j := fun h ↦
            (Fin.castSucc_lt_last i₀).ne (e.injective (by simpa [e] using h))
          have hval : (e i₀.castSucc).1 ≠ k := fun h ↦ hne (Fin.ext h)
          have hiff : (e i₀.castSucc).1 < k ↔ (e i₀.castSucc).1 < k + 1 := by omega
          simp [hiff]
        rw [← meetingSubsets_comp_equiv X m (C k) e, ← meetingSubsets_comp_equiv X m (C (k + 1)) e,
          hsnoc_eq]
        refine card_meetingSubsets_le_of_disjoint_last ?_ (hB'_sub j)
          (by simp [e, C, j, hB'_card j]) ?_
        · intro i; simp only [Function.comp_apply, C]; split_ifs; exacts [hA _, hB'_sub _]
        · intro i₀; simp only [Function.comp_apply, C]
          have hne : e i₀.castSucc ≠ j := fun h ↦
            (Fin.castSucc_lt_last i₀).ne (e.injective (by simpa [e] using h))
          have hval : (e i₀.castSucc).1 ≠ k := fun h ↦ hne (Fin.ext h)
          split_ifs with hlt
          · exact hπ_tri (e i₀.castSucc) j (by change (e i₀.castSucc).1 < j.1; dsimp [j]; omega)
          · exact hB'_disj hne.symm
    simpa [show C 0 = B' from funext fun _ ↦ by simp [C],
      show C (t + 1) = A from funext fun i ↦ by simp [C, i.2]] using hstep (t + 1) le_rfl

/-- **Proposition `PR:meeting-probability` (part (1), `uniformOn` measure form)**: for a uniformly
random `m`-element subset `B ⊆ X` (`m ≤ #X`), meeting pairwise disjoint `A'` is no more likely
than meeting equal-size `A`. -/
theorem uniformOn_meeting_ge_of_pairwiseDisjoint [DecidableEq α] [MeasurableSpace (Finset α)]
    [MeasurableSingletonClass (Finset α)] {X : Finset α} {m t : ℕ} {A A' : Fin t → Finset α}
    (hm : m ≤ #X) (hA : ∀ i, A i ⊆ X) (hA' : ∀ i, A' i ⊆ X)
    (hcard : ∀ i, #(A i) = #(A' i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (A' i) (A' j))) :
    (ProbabilityTheory.uniformOn (X.powersetCard m : Set (Finset α))).real
        {B | ∀ i, (B ∩ A' i).Nonempty} ≤
      (ProbabilityTheory.uniformOn (X.powersetCard m : Set (Finset α))).real
        {B | ∀ i, (B ∩ A i).Nonempty} := by
  have hreal : ∀ F : Fin t → Finset α,
      (ProbabilityTheory.uniformOn (X.powersetCard m : Set (Finset α))).real
          {B | ∀ i, (B ∩ F i).Nonempty} =
        (#(meetingSubsets X m F) : ℝ) / (#(X.powersetCard m) : ℝ) := fun F ↦ by
    rw [Measure.real, ← ProbabilityTheory.uniformOn_inter_self (X.powersetCard m).finite_toSet]
    have hinter : (X.powersetCard m : Set (Finset α)) ∩ {B | ∀ i, (B ∩ F i).Nonempty} =
        ((meetingSubsets X m F : Finset (Finset α)) : Set (Finset α)) := by
      ext B; simp [meetingSubsets]
    rw [hinter, ProbabilityTheory.uniformOn_apply_finset,
      Finset.inter_eq_right.mpr (show meetingSubsets X m F ⊆ X.powersetCard m from
        Finset.filter_subset _ _), ENNReal.toReal_div]
    simp
  rw [hreal A', hreal A]
  have hpos : (0 : ℝ) < (#(X.powersetCard m) : ℝ) := by
    rw [Finset.card_powersetCard]; exact Nat.cast_pos.mpr (Nat.choose_pos hm)
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_meetingSubsets_le_of_pairwiseDisjoint hA hA' hcard hdisj)) hpos.le

/-- Exact Bernoulli weight sum of subsets of `X` meeting pairwise disjoint subsets `A' i ⊆ X`:
`∑_{B meets all A' i} w(B) = ∏ i, (1 - (1 - γ)^|A' i|)`. -/
theorem sum_bernoulliWeight_meeting_eq_prod_of_pairwiseDisjoint [DecidableEq α] :
    ∀ {t : ℕ} {X : Finset α} {A' : Fin t → Finset α},
      (∀ i, A' i ⊆ X) → Pairwise (fun i j ↦ Disjoint (A' i) (A' j)) → ∀ γ : ℝ,
      ∑ B ∈ X.powerset.filter (fun B ↦ ∀ i, (B ∩ A' i).Nonempty), bernoulliWeight X γ B =
        ∏ i, (1 - (1 - γ) ^ #(A' i))
  | 0, X, _, _, _, γ => by
    simp [sum_bernoulliWeight_eq_one]
  | t + 1, X, A', hA', hdisj, γ => by
    let Alast : Finset α := A' (Fin.last t)
    let X' : Finset α := X \ Alast
    let Ainit : Fin t → Finset α := fun i ↦ A' i.castSucc
    have hAlast_sub : Alast ⊆ X := hA' (Fin.last t)
    have hAinit_sub : ∀ i : Fin t, Ainit i ⊆ X' := fun i x hx ↦
      Finset.mem_sdiff.mpr ⟨hA' i.castSucc hx,
        Finset.disjoint_left.mp (hdisj (Fin.castSucc_lt_last i).ne) hx⟩
    have hAinit_disj : Pairwise (fun i j ↦ Disjoint (Ainit i) (Ainit j)) :=
      fun _ _ hij ↦ hdisj ((Fin.castSucc_injective t).ne hij)
    have hXcard : #X = #Alast + #X' := by
      have := Finset.card_sdiff_add_card_eq_card hAlast_sub; dsimp only [X']; omega
    let S₁ : Finset (Finset α) := Alast.powerset.filter Finset.Nonempty
    let S₂ : Finset (Finset α) := X'.powerset.filter (fun B ↦ ∀ i, (B ∩ Ainit i).Nonempty)
    have hsplit :
        ∑ B ∈ X.powerset.filter (fun B ↦ ∀ i, (B ∩ A' i).Nonempty), bernoulliWeight X γ B =
          ∑ p ∈ S₁ ×ˢ S₂, bernoulliWeight Alast γ p.1 * bernoulliWeight X' γ p.2 := by
      refine Finset.sum_nbij' (fun B ↦ (B ∩ Alast, B ∩ X')) (fun p ↦ p.1 ∪ p.2)
        ?_ ?_ ?_ ?_ ?_
      · intro B hB
        rw [Finset.mem_filter, Finset.mem_powerset] at hB
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset,
          Finset.mem_filter, Finset.mem_powerset]
        refine ⟨⟨Finset.inter_subset_right, hB.2 (Fin.last t)⟩,
          ⟨Finset.inter_subset_right, fun i ↦ ?_⟩⟩
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (hAinit_sub i)]; exact hB.2 i.castSucc
      · intro p hp
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset,
          Finset.mem_filter, Finset.mem_powerset] at hp
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.union_subset (hp.1.1.trans hAlast_sub) (hp.2.1.trans Finset.sdiff_subset),
          Fin.lastCases ?_ fun j ↦ ?_⟩
        · have hinter : (p.1 ∪ p.2) ∩ Alast = p.1 := by
            rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1.1,
              Finset.disjoint_iff_inter_eq_empty.mp
                (Finset.disjoint_of_subset_left hp.2.1 Finset.sdiff_disjoint),
              Finset.union_empty]
          rw [hinter]; exact hp.1.2
        · have hinter : (p.1 ∪ p.2) ∩ Ainit j = p.2 ∩ Ainit j := by
            rw [Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp
                (Finset.disjoint_sdiff.mono hp.1.1 (hAinit_sub j)),
              Finset.empty_union]
          simpa [Ainit, hinter] using hp.2.2 j
      · intro B hB
        rw [Finset.mem_filter, Finset.mem_powerset] at hB
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, X']
        exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
          by_cases (fun h : x ∈ Alast ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, hB.1 hx, h⟩)⟩
      · intro p hp
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset,
          Finset.mem_filter, Finset.mem_powerset] at hp
        ext x
        · simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, hxA⟩ ↦ h.elim id (fun hx2 ↦
            False.elim (Finset.mem_sdiff.mp (hp.2.1 hx2) |>.2 hxA)),
            fun hx1 ↦ ⟨Or.inl hx1, hp.1.1 hx1⟩⟩
        · simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, hxX'⟩ ↦ h.elim (fun hx1 ↦
            False.elim (Finset.mem_sdiff.mp hxX' |>.2 (hp.1.1 hx1))) id,
            fun hx2 ↦ ⟨Or.inr hx2, hp.2.1 hx2⟩⟩
      · intro B hB
        rw [Finset.mem_filter, Finset.mem_powerset] at hB
        have hdisjB : Disjoint (B ∩ Alast) (B ∩ X') :=
          Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right
        have hunionB : B ∩ Alast ∪ B ∩ X' = B := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, X']
          exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
            by_cases (fun h : x ∈ Alast ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, hB.1 hx, h⟩)⟩
        have hBcard : #B = #(B ∩ Alast) + #(B ∩ X') := by
          have := Finset.card_union_of_disjoint hdisjB; rwa [hunionB] at this
        have hle1 : #(B ∩ Alast) ≤ #Alast := Finset.card_le_card Finset.inter_subset_right
        have hle2 : #(B ∩ X') ≤ #X' := Finset.card_le_card Finset.inter_subset_right
        have hsub : #X - (#(B ∩ Alast) + #(B ∩ X')) =
            (#Alast - #(B ∩ Alast)) + (#X' - #(B ∩ X')) := by omega
        dsimp only
        rw [bernoulliWeight_def, bernoulliWeight_def, bernoulliWeight_def, hBcard, hsub,
          pow_add, pow_add]
        ring
    have hS₁ : ∑ B₁ ∈ S₁, bernoulliWeight Alast γ B₁ = 1 - (1 - γ) ^ #Alast := by
      have hS₁_eq : S₁ = Alast.powerset.erase ∅ := by
        ext B₁; simp [S₁, Finset.nonempty_iff_ne_empty, and_comm]
      have hpart := Finset.sum_erase_add Alast.powerset (bernoulliWeight Alast γ)
        (Finset.empty_mem_powerset Alast)
      rw [sum_bernoulliWeight_eq_one, ← hS₁_eq] at hpart
      have hemp : bernoulliWeight Alast γ ∅ = (1 - γ) ^ #Alast := by simp [bernoulliWeight_def]
      linarith
    rw [hsplit, Finset.sum_product, ← Finset.sum_mul_sum, hS₁,
      sum_bernoulliWeight_meeting_eq_prod_of_pairwiseDisjoint hAinit_sub hAinit_disj γ,
      Fin.prod_univ_castSucc, mul_comm]

/-- **Proposition `PR:meeting-probability` (part (2), Bernoulli weight sum form)**: for a
`γ`-Bernoulli random subset of `X`, the probability of meeting `A` is at least the probability of
meeting pairwise disjoint equal-size `A'`. -/
theorem bernoulliExpectation_meeting_ge_of_pairwiseDisjoint [DecidableEq α] {X : Finset α}
    {t : ℕ} {A A' : Fin t → Finset α}
    (hA : ∀ i, A i ⊆ X) (hA' : ∀ i, A' i ⊆ X)
    (hcard : ∀ i, #(A i) = #(A' i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (A' i) (A' j))) (γ : unitInterval) :
    ∑ B ∈ X.powerset.filter (fun B ↦ ∀ i, (B ∩ A' i).Nonempty), bernoulliWeight X (γ : ℝ) B ≤
      ∑ B ∈ X.powerset.filter (fun B ↦ ∀ i, (B ∩ A i).Nonempty), bernoulliWeight X (γ : ℝ) B := by
  have hfiber : ∀ F : Fin t → Finset α,
      ∑ B ∈ X.powerset.filter (fun B ↦ ∀ i, (B ∩ F i).Nonempty), bernoulliWeight X (γ : ℝ) B =
        ∑ m ∈ Finset.range (#X + 1),
          (#(meetingSubsets X m F) : ℝ) * ((γ : ℝ) ^ m * (1 - (γ : ℝ)) ^ (#X - m)) := fun F ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (#X + 1))]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hfilt : (X.powerset.filter (fun B ↦ ∀ i, (B ∩ F i).Nonempty)).filter (fun B ↦ #B = m) =
          meetingSubsets X m F := by ext B; simp [mem_meetingSubsets, and_left_comm, and_comm]
      rw [hfilt, Finset.sum_congr rfl fun B hB ↦ by
        rw [bernoulliWeight_def, (mem_meetingSubsets.mp hB).2.1], Finset.sum_const, nsmul_eq_mul]
    · intro B hB; rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1)
  rw [hfiber A', hfiber A]
  refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_meetingSubsets_le_of_pairwiseDisjoint hA hA' hcard hdisj))
    (mul_nonneg (pow_nonneg γ.2.1 _) (pow_nonneg (sub_nonneg.mpr γ.2.2) _))

private lemma setBernoulli_meeting_event_eq [DecidableEq α] {X : Finset α} {t : ℕ}
    {F : Fin t → Finset α} (hF : ∀ i, F i ⊆ X) :
    {B : Set α | ∀ i, (B ∩ (F i : Set α)).Nonempty} =
      {B : Set α | ∀ i, (restrictFinset X B ∩ F i).Nonempty} := by
  ext B; simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun i ↦ ⟨fun ⟨x, hxB, hxF⟩ ↦
    ⟨x, Finset.mem_inter.mpr ⟨mem_restrictFinset.mpr ⟨hF i hxF, hxB⟩, hxF⟩⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  rcases Finset.mem_inter.mp hx with ⟨hxR, hxF⟩
  exact ⟨x, (mem_restrictFinset.mp hxR).2, hxF⟩

/-- Exact `setBernoulli` probability of meeting pairwise disjoint subsets `A' i ⊆ X`:
`P[∀ i, B ∩ A' i ≠ ∅] = ∏ i, (1 - (1 - γ)^|A' i|)`. -/
theorem setBernoulli_real_meeting_eq_prod_of_pairwiseDisjoint {X : Finset α}
    {t : ℕ} {A' : Fin t → Finset α}
    (hA' : ∀ i, A' i ⊆ X) (hdisj : Pairwise (fun i j ↦ Disjoint (A' i) (A' j)))
    (γ : unitInterval) :
    (ProbabilityTheory.setBernoulli (X : Set α) γ).real
        {B : Set α | ∀ i, (B ∩ (A' i : Set α)).Nonempty} =
      ∏ i, (1 - (1 - (γ : ℝ)) ^ #(A' i)) := by
  classical
  rw [setBernoulli_meeting_event_eq hA',
    setBernoulli_real_eq_sum_bernoulliWeight X γ (fun B ↦ ∀ i, (B ∩ A' i).Nonempty),
    sum_bernoulliWeight_meeting_eq_prod_of_pairwiseDisjoint hA' hdisj]

/-- **Proposition `PR:meeting-probability` (part (2), canonical `setBernoulli` form)**: under
`ProbabilityTheory.setBernoulli (X : Set α) γ`, meeting pairwise disjoint `A'` is no more likely
than meeting equal-size `A`. -/
theorem setBernoulli_real_meeting_ge_of_pairwiseDisjoint {X : Finset α}
    {t : ℕ} {A A' : Fin t → Finset α}
    (hA : ∀ i, A i ⊆ X) (hA' : ∀ i, A' i ⊆ X)
    (hcard : ∀ i, #(A i) = #(A' i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (A' i) (A' j))) (γ : unitInterval) :
    (ProbabilityTheory.setBernoulli (X : Set α) γ).real
        {B : Set α | ∀ i, (B ∩ (A' i : Set α)).Nonempty} ≤
      (ProbabilityTheory.setBernoulli (X : Set α) γ).real
        {B : Set α | ∀ i, (B ∩ (A i : Set α)).Nonempty} := by
  classical
  rw [setBernoulli_meeting_event_eq hA', setBernoulli_meeting_event_eq hA,
    setBernoulli_real_eq_sum_bernoulliWeight X γ (fun B ↦ ∀ i, (B ∩ A' i).Nonempty),
    setBernoulli_real_eq_sum_bernoulliWeight X γ (fun B ↦ ∀ i, (B ∩ A i).Nonempty)]
  exact bernoulliExpectation_meeting_ge_of_pairwiseDisjoint hA hA' hcard hdisj γ

end MeetingProbability

/-! ### Section 2: Expected confined-edge fraction and modified Markov (§5.2, §1.3.4) -/

section EdgesFractionAndMarkov

variable {V E : Type*}

private lemma exists_pairwiseDisjoint_subsets_card_eq {α : Type*} :
    ∀ {t : ℕ} {X : Finset α} {n : Fin t → ℕ},
      ∑ i, n i ≤ #X →
      ∃ A' : Fin t → Finset α, (∀ i, A' i ⊆ X) ∧ (∀ i, #(A' i) = n i) ∧
        Pairwise (fun i j ↦ Disjoint (A' i) (A' j))
  | 0, _, _, _ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | t + 1, X, n, hsum => by
    classical
    rw [Fin.sum_univ_castSucc] at hsum
    obtain ⟨S, hSX, hScard⟩ := Finset.exists_subset_card_eq (Nat.le_of_add_left_le hsum)
    obtain ⟨A₀, hA₀sub, hA₀card, hA₀disj⟩ := exists_pairwiseDisjoint_subsets_card_eq
      (show ∑ i : Fin t, n i.castSucc ≤ #(X \ S) by
        rw [Finset.card_sdiff_of_subset hSX, hScard]; omega)
    refine ⟨Fin.snoc A₀ S, Fin.lastCases (by simpa [Fin.snoc_last] using hSX)
      (fun j ↦ by simpa [Fin.snoc_castSucc] using (hA₀sub j).trans Finset.sdiff_subset),
      Fin.lastCases (by simpa [Fin.snoc_last] using hScard)
      (fun j ↦ by simpa [Fin.snoc_castSucc] using hA₀card j), fun i j hij ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i hij
    · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j₀ _ ↦ ?_) j
      simpa [Fin.snoc_last, Fin.snoc_castSucc] using
        Finset.disjoint_of_subset_right (hA₀sub j₀) Finset.disjoint_sdiff
    · refine Fin.lastCases (fun _ ↦ ?_) (fun j₀ hne ↦ ?_) j
      · simpa [Fin.snoc_last, Fin.snoc_castSucc] using
          Finset.disjoint_of_subset_left (hA₀sub i₀) Finset.sdiff_disjoint
      · simpa [Fin.snoc_castSucc] using hA₀disj (fun h ↦ hne (congrArg Fin.castSucc h))

private lemma sum_edges_sum_inc_eq_sum_verts_degree (H : MultiHypergraph V E) (g : V → ℝ) :
    ∑ e ∈ H.edges, ∑ v ∈ H.inc e, g v = ∑ v ∈ H.verts, (H.degree v : ℝ) * g v := by
  classical
  calc ∑ e ∈ H.edges, ∑ v ∈ H.inc e, g v
      = ∑ e ∈ H.edges, ∑ v ∈ H.verts, (if v ∈ H.inc e then g v else 0) :=
        Finset.sum_congr rfl fun e he ↦ by
          rw [← Finset.sum_filter]
          exact Finset.sum_congr
            (by ext v; simp only [Finset.mem_filter, iff_and_self]; exact fun hv ↦
              H.inc_subset_verts he hv)
            fun _ _ ↦ rfl
    _ = ∑ v ∈ H.verts, ∑ e ∈ H.edges, (if v ∈ H.inc e then g v else 0) := Finset.sum_comm
    _ = ∑ v ∈ H.verts, (H.degree v : ℝ) * g v :=
        Finset.sum_congr rfl fun v _ ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, H.degree_def]
          congr 1; exact_mod_cast congrArg Finset.card (by ext e; simp)

private lemma bernoulliWeight_filter_confined_single [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) (γ : ℝ) {e : E} (he : e ∈ H.edges) :
    ∑ B ∈ H.edges.powerset.filter (fun B ↦ e ∈ confinedEdges H (coveredVerts H B)),
        bernoulliWeight H.edges γ B =
      γ + (1 - γ) *
        ∑ B ∈ (H.edges.erase e).powerset.filter
            (fun B ↦ ∀ v ∈ H.inc e, (B ∩ (H.incEdges v).erase e).Nonempty),
          bernoulliWeight (H.edges.erase e) γ B := by
  let S := H.edges.powerset.filter (fun B ↦ e ∈ confinedEdges H (coveredVerts H B))
  rw [← Finset.sum_filter_add_sum_filter_not S (fun B ↦ e ∈ B)]
  have h1 : S.filter (fun B ↦ e ∈ B) = H.edges.powerset.filter (fun B ↦ ({e} : Finset E) ⊆ B) := by
    ext B; simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
    exact ⟨fun ⟨⟨hB, _⟩, heB⟩ ↦ ⟨hB, heB⟩,
      fun ⟨hB, heB⟩ ↦ ⟨⟨hB, subset_confinedEdges_coveredVerts hB heB⟩, heB⟩⟩
  have h2 : S.filter (fun B ↦ e ∉ B) =
      (H.edges.erase e).powerset.filter
        (fun B ↦ ∀ v ∈ H.inc e, (B ∩ (H.incEdges v).erase e).Nonempty) := by
    ext B
    simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase, mem_confinedEdges]
    constructor
    · rintro ⟨⟨hB, _, hcov⟩, heB⟩
      refine ⟨⟨hB, heB⟩, fun v hv ↦ ?_⟩
      obtain ⟨f, hfB, hvf⟩ := mem_coveredVerts.mp (hcov hv)
      exact ⟨f, Finset.mem_inter.mpr ⟨hfB, Finset.mem_erase.mpr
        ⟨fun h ↦ heB (h ▸ hfB), MultiHypergraph.mem_incEdges_iff.mpr ⟨hB hfB, hvf⟩⟩⟩⟩
    · rintro ⟨⟨hB, heB⟩, hmeet⟩
      refine ⟨⟨hB, he, fun v hv ↦ ?_⟩, heB⟩
      obtain ⟨f, hf⟩ := hmeet v hv
      rcases Finset.mem_inter.mp hf with ⟨hfB, hfe⟩
      exact mem_coveredVerts.mpr
        ⟨f, hfB, (MultiHypergraph.mem_incEdges_iff.mp (Finset.mem_erase.mp hfe).2).2⟩
  rw [h1, sum_bernoulliWeight_filter_subset (Finset.singleton_subset_iff.mpr he),
    Finset.card_singleton, pow_one, h2, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hBle : #B ≤ #(H.edges.erase e) :=
    Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1)
  rw [bernoulliWeight_def, bernoulliWeight_def, ← Finset.card_erase_add_one he,
    Nat.sub_add_comm hBle, pow_succ]
  ring

/-- **Proposition `PR:edges-fraction-avg` (vertex-product form)**: for a `γ`-Bernoulli random
edge subset `B ⊆ H.edges` (`γ ∈ (0, 1)`) of a multi-hypergraph with `deg(v) ≥ 2` for all
`v ∈ H.verts` and `∑_{v ∈ inc e} (deg(v) - 1) < |E|` for all `e ∈ H.edges`,
`E[|E_H(V_H(B))| / |E|] ≥ γ + (1 - γ) ∏_{v ∈ V} (1 - (1 - γ)^(deg(v) - 1))^(deg(v) / |E|)`. -/
theorem bernoulliExpectation_confinedEdges_div_ge [DecidableEq V]
    {H : MultiHypergraph V E} {γ : unitInterval}
    (hE : H.edges.Nonempty) (hdeg : ∀ v ∈ H.verts, 2 ≤ H.degree v)
    (hsum : ∀ e ∈ H.edges, ∑ v ∈ H.inc e, (H.degree v - 1) < #H.edges)
    (hγ : (γ : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    (γ : ℝ) + (1 - (γ : ℝ)) *
        ∏ v ∈ H.verts, (1 - (1 - (γ : ℝ)) ^ (H.degree v - 1)) ^ ((H.degree v : ℝ) / (#H.edges : ℝ))
      ≤ bernoulliExpectation H.edges (γ : ℝ)
          (fun B ↦ (#(confinedEdges H (coveredVerts H B)) : ℝ) / (#H.edges : ℝ)) := by
  classical
  have hEpos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have h1γ0 : 0 < 1 - (γ : ℝ) := sub_pos.mpr hγ.2
  have h1γ1 : 1 - (γ : ℝ) < 1 := by linarith [hγ.1]
  have hfac_pos : ∀ v ∈ H.verts, 0 < 1 - (1 - (γ : ℝ)) ^ (H.degree v - 1) := fun v hv ↦
    sub_pos.mpr (pow_lt_one₀ h1γ0.le h1γ1 (by have := hdeg v hv; omega))
  let p : E → ℝ := fun e ↦
    ∑ B ∈ (H.edges.erase e).powerset.filter
        (fun B ↦ ∀ v ∈ H.inc e, (B ∩ (H.incEdges v).erase e).Nonempty),
      bernoulliWeight (H.edges.erase e) (γ : ℝ) B
  have hexp_eq :
      bernoulliExpectation H.edges (γ : ℝ)
          (fun B ↦ (#(confinedEdges H (coveredVerts H B)) : ℝ) / (#H.edges : ℝ)) =
        (γ : ℝ) + (1 - (γ : ℝ)) * ((#H.edges : ℝ)⁻¹ * ∑ e ∈ H.edges, p e) := by
    have hfun : (fun B ↦ (#(confinedEdges H (coveredVerts H B)) : ℝ) / (#H.edges : ℝ)) =
        fun B ↦ (#H.edges : ℝ)⁻¹ *
          ∑ e ∈ H.edges, if e ∈ confinedEdges H (coveredVerts H B) then (1 : ℝ) else 0 := by
      funext B
      rw [div_eq_inv_mul, Finset.sum_boole]
      have hf : H.edges.filter (fun e ↦ e ∈ confinedEdges H (coveredVerts H B)) =
          confinedEdges H (coveredVerts H B) := by
        ext e; simp only [Finset.mem_filter, mem_confinedEdges]; tauto
      rw [hf]
    rw [hfun, bernoulliExpectation_mul_left, bernoulliExpectation_sum,
      Finset.sum_congr rfl fun e he ↦ by
        rw [bernoulliExpectation_indicator, bernoulliWeight_filter_confined_single H (γ : ℝ) he],
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, mul_add,
      inv_mul_cancel_left₀ hEpos.ne', mul_left_comm]
  have hp_ge : ∀ e ∈ H.edges,
      ∏ v ∈ H.inc e, (1 - (1 - (γ : ℝ)) ^ (H.degree v - 1)) ≤ p e := by
    intro e he
    let t : ℕ := #(H.inc e)
    let φ : Fin t ≃ H.inc e := (Fintype.equivFinOfCardEq (Fintype.card_coe (H.inc e))).symm
    let A : Fin t → Finset E := fun i ↦ (H.incEdges (φ i).1).erase e
    have hA_sub : ∀ i, A i ⊆ H.edges.erase e := fun i ↦
      Finset.erase_subset_erase e (H.incEdges_subset_edges (φ i).1)
    have hA_card : ∀ i, #(A i) = H.degree (φ i).1 - 1 := fun i ↦ by
      rw [Finset.card_erase_of_mem (MultiHypergraph.mem_incEdges_iff.mpr ⟨he, (φ i).2⟩),
        H.degree_def]
    have hsum_A : ∑ i : Fin t, #(A i) ≤ #(H.edges.erase e) := by
      have hbij : ∑ i : Fin t, #(A i) = ∑ v ∈ H.inc e, (H.degree v - 1) := by
        calc ∑ i : Fin t, #(A i)
            = ∑ i : Fin t, (H.degree (φ i).1 - 1) := Finset.sum_congr rfl fun i _ ↦ hA_card i
          _ = ∑ v : H.inc e, (H.degree v.1 - 1) :=
              Equiv.sum_comp φ (fun v : H.inc e ↦ H.degree v.1 - 1)
          _ = ∑ v ∈ H.inc e, (H.degree v - 1) :=
              Finset.sum_coe_sort (H.inc e) (fun v ↦ H.degree v - 1)
      rw [hbij, Finset.card_erase_of_mem he]; have := hsum e he; omega
    obtain ⟨A', hA'sub, hA'card, hA'disj⟩ := exists_pairwiseDisjoint_subsets_card_eq hsum_A
    have hmeet_eq :
        (H.edges.erase e).powerset.filter
            (fun B ↦ ∀ v ∈ H.inc e, (B ∩ (H.incEdges v).erase e).Nonempty) =
          (H.edges.erase e).powerset.filter (fun B ↦ ∀ i : Fin t, (B ∩ A i).Nonempty) := by
      ext B; simp only [Finset.mem_filter]
      exact and_congr_right fun _ ↦ ⟨fun h i ↦ h (φ i).1 (φ i).2,
        fun h v hv ↦ by simpa [A] using h (φ.symm ⟨v, hv⟩)⟩
    have hprod_eq :
        ∏ v ∈ H.inc e, (1 - (1 - (γ : ℝ)) ^ (H.degree v - 1)) =
          ∏ i : Fin t, (1 - (1 - (γ : ℝ)) ^ #(A' i)) := by
      calc ∏ v ∈ H.inc e, (1 - (1 - (γ : ℝ)) ^ (H.degree v - 1))
          = ∏ v : H.inc e, (1 - (1 - (γ : ℝ)) ^ (H.degree v.1 - 1)) :=
            (Finset.prod_coe_sort (H.inc e) (fun v ↦ 1 - (1 - (γ : ℝ)) ^ (H.degree v - 1))).symm
        _ = ∏ i : Fin t, (1 - (1 - (γ : ℝ)) ^ (H.degree (φ i).1 - 1)) :=
            (Equiv.prod_comp φ _).symm
        _ = ∏ i : Fin t, (1 - (1 - (γ : ℝ)) ^ #(A' i)) :=
            Finset.prod_congr rfl fun i _ ↦ by rw [hA'card i, hA_card i]
    rw [hprod_eq, ← sum_bernoulliWeight_meeting_eq_prod_of_pairwiseDisjoint hA'sub hA'disj (γ : ℝ)]
    dsimp only [p]; rw [hmeet_eq]
    exact bernoulliExpectation_meeting_ge_of_pairwiseDisjoint hA_sub hA'sub
      (fun i ↦ (hA'card i).symm) hA'disj γ
  have hp_pos : ∀ e ∈ H.edges, 0 < p e := fun e he ↦
    (Finset.prod_pos fun v hv ↦ hfac_pos v (H.inc_subset_verts he hv)).trans_le (hp_ge e he)
  have havg_pos : 0 < (#H.edges : ℝ)⁻¹ * ∑ e ∈ H.edges, p e :=
    mul_pos (inv_pos.mpr hEpos) (Finset.sum_pos hp_pos hE)
  have hjensen :
      (#H.edges : ℝ)⁻¹ * ∑ e ∈ H.edges, Real.log (p e) ≤
        Real.log ((#H.edges : ℝ)⁻¹ * ∑ e ∈ H.edges, p e) := by
    have hw_sum : ∑ _e ∈ H.edges, (#H.edges : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hEpos.ne']
    simpa only [smul_eq_mul, ← Finset.mul_sum] using strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (t := H.edges) (w := fun _ ↦ (#H.edges : ℝ)⁻¹) (p := p)
      (fun _ _ ↦ inv_nonneg.mpr hEpos.le) hw_sum (fun e he ↦ hp_pos e he)
  have hlog_ge :
      ∑ v ∈ H.verts, ((H.degree v : ℝ) / (#H.edges : ℝ)) *
          Real.log (1 - (1 - (γ : ℝ)) ^ (H.degree v - 1)) ≤
        (#H.edges : ℝ)⁻¹ * ∑ e ∈ H.edges, Real.log (p e) := by
    calc ∑ v ∈ H.verts, ((H.degree v : ℝ) / (#H.edges : ℝ)) *
            Real.log (1 - (1 - (γ : ℝ)) ^ (H.degree v - 1))
        = (#H.edges : ℝ)⁻¹ *
            ∑ v ∈ H.verts, (H.degree v : ℝ) * Real.log (1 - (1 - (γ : ℝ)) ^ (H.degree v - 1)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (#H.edges : ℝ)⁻¹ *
            ∑ e ∈ H.edges, ∑ v ∈ H.inc e, Real.log (1 - (1 - (γ : ℝ)) ^ (H.degree v - 1)) := by
          rw [sum_edges_sum_inc_eq_sum_verts_degree]
      _ = (#H.edges : ℝ)⁻¹ *
            ∑ e ∈ H.edges, Real.log (∏ v ∈ H.inc e, (1 - (1 - (γ : ℝ)) ^ (H.degree v - 1))) := by
          rw [Finset.sum_congr rfl fun e he ↦
            (Real.log_prod fun v hv ↦ (hfac_pos v (H.inc_subset_verts he hv)).ne').symm]
      _ ≤ (#H.edges : ℝ)⁻¹ * ∑ e ∈ H.edges, Real.log (p e) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he ↦ Real.log_le_log
            (Finset.prod_pos fun v hv ↦ hfac_pos v (H.inc_subset_verts he hv)) (hp_ge e he))
            (inv_nonneg.mpr hEpos.le)
  have hexp_le :
      ∏ v ∈ H.verts, (1 - (1 - (γ : ℝ)) ^ (H.degree v - 1)) ^ ((H.degree v : ℝ) / (#H.edges : ℝ))
        ≤ (#H.edges : ℝ)⁻¹ * ∑ e ∈ H.edges, p e := by
    have hprod_exp :
        ∏ v ∈ H.verts, (1 - (1 - (γ : ℝ)) ^ (H.degree v - 1)) ^ ((H.degree v : ℝ) / (#H.edges : ℝ))
          = Real.exp (∑ v ∈ H.verts, ((H.degree v : ℝ) / (#H.edges : ℝ)) *
              Real.log (1 - (1 - (γ : ℝ)) ^ (H.degree v - 1))) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun v hv ↦ by rw [Real.rpow_def_of_pos (hfac_pos v hv), mul_comm]
    rw [hprod_exp, ← Real.exp_log havg_pos]
    exact Real.exp_le_exp.mpr (hlog_ge.trans hjensen)
  rw [hexp_eq]; linarith [mul_le_mul_of_nonneg_left hexp_le h1γ0.le]

/-- **Proposition `PR:edges-fraction-avg` (`setBernoulli` integral form)**: canonical Bochner
integral formulation of `bernoulliExpectation_confinedEdges_div_ge` under
`ProbabilityTheory.setBernoulli (H.edges : Set E) γ`. -/
theorem integral_setBernoulli_confinedEdges_div_ge [DecidableEq V]
    {H : MultiHypergraph V E} {γ : unitInterval}
    (hE : H.edges.Nonempty) (hdeg : ∀ v ∈ H.verts, 2 ≤ H.degree v)
    (hsum : ∀ e ∈ H.edges, ∑ v ∈ H.inc e, (H.degree v - 1) < #H.edges)
    (hγ : (γ : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    (γ : ℝ) + (1 - (γ : ℝ)) *
        ∏ v ∈ H.verts, (1 - (1 - (γ : ℝ)) ^ (H.degree v - 1)) ^ ((H.degree v : ℝ) / (#H.edges : ℝ))
      ≤ ∫ B, (#(confinedEdges H (coveredVerts H (restrictFinset H.edges B))) : ℝ) / (#H.edges : ℝ)
          ∂ProbabilityTheory.setBernoulli (H.edges : Set E) γ := by
  rw [integral_setBernoulli_eq_bernoulliExpectation H.edges γ
    (fun B ↦ (#(confinedEdges H (coveredVerts H B)) : ℝ) / (#H.edges : ℝ))]
  exact bernoulliExpectation_confinedEdges_div_ge hE hdeg hsum hγ

private lemma prod_verts_eq_prod_grouped {H : MultiHypergraph V E}
    {m : ℕ} {d : Fin m → ℕ} {γ : unitInterval}
    (hV : H.verts.Nonempty) (hdeg : ∀ v ∈ H.verts, 2 ≤ H.degree v)
    (hd_inj : Function.Injective d) (hd_cover : ∀ v ∈ H.verts, ∃ i, H.degree v = d i)
    (hγ : (γ : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    ∏ v ∈ H.verts, (1 - (1 - (γ : ℝ)) ^ (H.degree v - 1)) ^ ((H.degree v : ℝ) / (#H.edges : ℝ)) =
      ∏ i : Fin m, (1 - (1 - (γ : ℝ)) ^ (d i - 1)) ^
        (((#(H.verts.filter (fun v ↦ H.degree v = d i)) : ℝ) / (#H.verts : ℝ)) *
          (d i : ℝ) / sparsity H) := by
  classical
  have hVne : (#H.verts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hV)
  let fiber : Fin m → Finset V := fun i ↦ H.verts.filter (fun v ↦ H.degree v = d i)
  have hpart : H.verts = Finset.univ.biUnion fiber := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
    exact ⟨fun hv ↦ let ⟨i, hi⟩ := hd_cover v hv; ⟨i, hv, hi⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) fiber := fun i _ j _ hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    exact hij (hd_inj ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2))
  conv_lhs => rw [hpart, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2], Finset.prod_const]
  rcases Finset.eq_empty_or_nonempty (fiber i) with hemp | ⟨v₀, hv₀⟩
  · simp only [fiber] at hemp; simp [fiber, hemp]
  · have hv₀_deg : 2 ≤ d i := (Finset.mem_filter.mp hv₀).2 ▸ hdeg v₀ (Finset.mem_filter.mp hv₀).1
    have hbase : 0 < 1 - (1 - (γ : ℝ)) ^ (d i - 1) :=
      sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hγ.2.le) (by linarith [hγ.1]) (by omega))
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
    congr 1; rw [sparsity_def]; dsimp only [fiber]; field_simp [hVne]

/-- **Proposition `PR:edges-fraction-avg` (grouped degree-distribution form)**: for an injective
enumeration `d : Fin m → ℕ` covering `{deg_H(v) | v ∈ H.verts}` and
`u i = |{v ∈ V | deg_H(v) = d i}| / |V|`,
`E[|E_H(V_H(B))| / |E|] ≥ γ + (1 - γ) ∏ i, (1 - (1 - γ)^(d i - 1))^(u i * d i / sparsity H)`. -/
theorem bernoulliExpectation_confinedEdges_div_ge_grouped [DecidableEq V]
    {H : MultiHypergraph V E} {m : ℕ} {d : Fin m → ℕ} {γ : unitInterval}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hdeg : ∀ v ∈ H.verts, 2 ≤ H.degree v)
    (hsum : ∀ e ∈ H.edges, ∑ v ∈ H.inc e, (H.degree v - 1) < #H.edges)
    (hd_inj : Function.Injective d) (hd_cover : ∀ v ∈ H.verts, ∃ i, H.degree v = d i)
    (hγ : (γ : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    (γ : ℝ) + (1 - (γ : ℝ)) *
        ∏ i : Fin m, (1 - (1 - (γ : ℝ)) ^ (d i - 1)) ^
          (((#(H.verts.filter (fun v ↦ H.degree v = d i)) : ℝ) / (#H.verts : ℝ)) *
            (d i : ℝ) / sparsity H)
      ≤ bernoulliExpectation H.edges (γ : ℝ)
          (fun B ↦ (#(confinedEdges H (coveredVerts H B)) : ℝ) / (#H.edges : ℝ)) := by
  rw [← prod_verts_eq_prod_grouped hV hdeg hd_inj hd_cover hγ]
  exact bernoulliExpectation_confinedEdges_div_ge hE hdeg hsum hγ

/-- **Proposition `PR:edges-fraction-avg` (grouped `setBernoulli` integral form)**. -/
theorem integral_setBernoulli_confinedEdges_div_ge_grouped [DecidableEq V]
    {H : MultiHypergraph V E} {m : ℕ} {d : Fin m → ℕ} {γ : unitInterval}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hdeg : ∀ v ∈ H.verts, 2 ≤ H.degree v)
    (hsum : ∀ e ∈ H.edges, ∑ v ∈ H.inc e, (H.degree v - 1) < #H.edges)
    (hd_inj : Function.Injective d) (hd_cover : ∀ v ∈ H.verts, ∃ i, H.degree v = d i)
    (hγ : (γ : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    (γ : ℝ) + (1 - (γ : ℝ)) *
        ∏ i : Fin m, (1 - (1 - (γ : ℝ)) ^ (d i - 1)) ^
          (((#(H.verts.filter (fun v ↦ H.degree v = d i)) : ℝ) / (#H.verts : ℝ)) *
            (d i : ℝ) / sparsity H)
      ≤ ∫ B, (#(confinedEdges H (coveredVerts H (restrictFinset H.edges B))) : ℝ) / (#H.edges : ℝ)
          ∂ProbabilityTheory.setBernoulli (H.edges : Set E) γ := by
  rw [integral_setBernoulli_eq_bernoulliExpectation H.edges γ
    (fun B ↦ (#(confinedEdges H (coveredVerts H B)) : ℝ) / (#H.edges : ℝ))]
  exact bernoulliExpectation_confinedEdges_div_ge_grouped hV hE hdeg hsum hd_inj hd_cover hγ

/-- **Remark `RM:edges-frac-avg-regular` & repaired Proposition `PR:edge_fraction_show`**: for a
`d`-regular multi-hypergraph (`d ≥ 2`) with `|e| (d - 1) < |E|` for all `e ∈ H.edges`,
`E[|E_H(V_H(B))| / |E|] ≥ γ + (1 - γ) (1 - (1 - γ)^(d - 1))^(d / sparsity H)`.
(In `arXiv:2601.20039`, §1.3.4 `PR:edge_fraction_show` omits the `(1 - γ)` factor present in
`PR:edges-fraction-avg` and `RM:edges-frac-avg-regular`.) -/
theorem bernoulliExpectation_confinedEdges_div_ge_regular [DecidableEq V]
    {H : MultiHypergraph V E} {d : ℕ} {γ : unitInterval}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hreg : H.IsRegular d) (hd : 2 ≤ d)
    (hsum : ∀ e ∈ H.edges, #(H.inc e) * (d - 1) < #H.edges)
    (hγ : (γ : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    (γ : ℝ) + (1 - (γ : ℝ)) * (1 - (1 - (γ : ℝ)) ^ (d - 1)) ^ ((d : ℝ) / sparsity H) ≤
      bernoulliExpectation H.edges (γ : ℝ)
        (fun B ↦ (#(confinedEdges H (coveredVerts H B)) : ℝ) / (#H.edges : ℝ)) := by
  have hdeg : ∀ v ∈ H.verts, 2 ≤ H.degree v := fun v hv ↦ hreg v hv ▸ hd
  have hsum' : ∀ e ∈ H.edges, ∑ v ∈ H.inc e, (H.degree v - 1) < #H.edges := fun e he ↦ by
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [hreg v (H.inc_subset_verts he hv)],
      Finset.sum_const, smul_eq_mul]
    exact hsum e he
  have hgrp := bernoulliExpectation_confinedEdges_div_ge_grouped (m := 1) (d := fun _ ↦ d)
    hV hE hdeg hsum' (fun _ _ _ ↦ Subsingleton.elim _ _) (fun v hv ↦ ⟨0, hreg v hv⟩) hγ
  have hfilt : H.verts.filter (fun v ↦ H.degree v = d) = H.verts :=
    Finset.filter_true_of_mem fun v hv ↦ hreg v hv
  have hVne : (#H.verts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hV)
  simpa [hfilt, div_self hVne] using hgrp

/-- **Remark `RM:edges-frac-avg-regular` & repaired Proposition `PR:edge_fraction_show`
(`setBernoulli` integral form)**. -/
theorem integral_setBernoulli_confinedEdges_div_ge_regular [DecidableEq V]
    {H : MultiHypergraph V E} {d : ℕ} {γ : unitInterval}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hreg : H.IsRegular d) (hd : 2 ≤ d)
    (hsum : ∀ e ∈ H.edges, #(H.inc e) * (d - 1) < #H.edges)
    (hγ : (γ : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    (γ : ℝ) + (1 - (γ : ℝ)) * (1 - (1 - (γ : ℝ)) ^ (d - 1)) ^ ((d : ℝ) / sparsity H) ≤
      ∫ B, (#(confinedEdges H (coveredVerts H (restrictFinset H.edges B))) : ℝ) / (#H.edges : ℝ)
        ∂ProbabilityTheory.setBernoulli (H.edges : Set E) γ := by
  rw [integral_setBernoulli_eq_bernoulliExpectation H.edges γ
    (fun B ↦ (#(confinedEdges H (coveredVerts H B)) : ℝ) / (#H.edges : ℝ))]
  exact bernoulliExpectation_confinedEdges_div_ge_regular hV hE hreg hd hsum hγ

/-- **Lemma `LM:Markov-modified`**: if `X : Ω → [0, 1]` is measurable on a probability space
`(Ω, μ)`, `S` is measurable with `μ.real S ≥ 1 - b`, and `0 ≤ b < 1`, then
`μ.real ({ω | E[X] - 2 b ≤ X ω} ∩ S) > 0`. -/
theorem prob_ge_expectation_sub_two_mul_and_event_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {S : Set Ω} {b : ℝ}
    (hXm : Measurable X) (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    (hSm : MeasurableSet S) (hb0 : 0 ≤ b) (hb1 : b < 1) (hS : 1 - b ≤ μ.real S) :
    0 < μ.real ({ω | (∫ x, X x ∂μ) - 2 * b ≤ X ω} ∩ S) := by
  set a : ℝ := ∫ x, X x ∂μ
  set A : Set Ω := {ω | a - 2 * b ≤ X ω} ∩ S
  have hXint : Integrable X μ :=
    Integrable.of_bound hXm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hX ω).1]; exact (hX ω).2)
  have ha0 : 0 ≤ a := integral_nonneg fun ω ↦ (hX ω).1
  have ha1 : a ≤ 1 := (integral_mono hXint (integrable_const 1) fun ω ↦ (hX ω).2).trans_eq (by simp)
  have hs1 : μ.real S ≤ 1 :=
    (measureReal_mono (Set.subset_univ S) (measure_ne_top μ _)).trans_eq probReal_univ
  by_cases hb_half : 1 / 2 ≤ b
  · have hAS : A = S := by
      ext ω; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro _; linarith [(hX ω).1]
    rw [hAS]; linarith
  · push Not at hb_half
    by_contra hnot
    have hA0_real : μ.real A = 0 := le_antisymm (not_lt.mp hnot) measureReal_nonneg
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hA0_real
    have hA0 : μ A = 0 := hA0_real.resolve_right (measure_ne_top _ _)
    rcases eq_or_lt_of_le hb0 with rfl | hb_pos
    · have hS1 : μ.real S = 1 := le_antisymm hs1 (by linarith)
      have hSc_real : μ.real Sᶜ = 0 := by rw [probReal_compl_eq_one_sub hSm, hS1, sub_self]
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hSc_real
      have hSc0 : μ Sᶜ = 0 := hSc_real.resolve_right (measure_ne_top _ _)
      have hge0 : μ {ω | a ≤ X ω} = 0 := measure_mono_null (fun ω hω ↦ by
        by_cases hωS : ω ∈ S
        · exact Or.inl ⟨by simpa using hω, hωS⟩
        · exact Or.inr hωS) (measure_union_null hA0 hSc0)
      have hae_pos : ∀ᵐ ω ∂μ, 0 < a - X ω := by
        rw [ae_iff]
        convert hge0 using 2; ext ω; simp
      have hdiff_int : Integrable (fun ω ↦ a - X ω) μ := (integrable_const a).sub hXint
      have hsupp : μ (Function.support (fun ω ↦ a - X ω)) = 1 := by
        have hcompl : μ (Function.support (fun ω ↦ a - X ω))ᶜ = 0 := by
          rw [ae_iff] at hae_pos
          exact measure_mono_null (fun ω hω ↦ by
            simp only [Set.mem_compl_iff, Function.mem_support, not_not] at hω
            simp only [Set.mem_ofPred_eq, not_lt]; linarith) hae_pos
        have hadd := measure_add_measure_compl (μ := μ)
          (measurableSet_support (show Measurable (fun ω ↦ a - X ω) from measurable_const.sub hXm))
        rwa [hcompl, add_zero, measure_univ] at hadd
      have hpos_int : 0 < ∫ ω, (a - X ω) ∂μ :=
        (integral_pos_iff_support_of_nonneg_ae (hae_pos.mono fun _ h ↦ h.le) hdiff_int).mpr
          (by rw [hsupp]; exact zero_lt_one)
      have hzero_int : ∫ ω, (a - X ω) ∂μ = 0 := by
        rw [integral_sub (integrable_const a) hXint, integral_const, probReal_univ, one_smul]
        exact sub_self a
      linarith
    · have hae_S : ∀ᵐ ω ∂(μ.restrict S), X ω ≤ a - 2 * b := by
        rw [ae_restrict_iff' hSm, ae_iff]
        refine measure_mono_null (fun ω hω ↦ ?_) hA0
        simp only [Set.mem_ofPred_eq, not_imp, not_le] at hω
        exact ⟨hω.2.le, hω.1⟩
      have hint_S : ∫ ω in S, X ω ∂μ ≤ (a - 2 * b) * μ.real S :=
        (integral_mono_ae hXint.integrableOn
          (integrableOn_const (measure_ne_top _ _)) hae_S).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, mul_comm])
      have hint_Sc : ∫ ω in Sᶜ, X ω ∂μ ≤ 1 - μ.real S :=
        (integral_mono hXint.integrableOn (integrableOn_const (measure_ne_top _ _))
          fun ω ↦ (hX ω).2).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, mul_one, probReal_compl_eq_one_sub hSm])
      have htot : a ≤ (a - 2 * b) * μ.real S + (1 - μ.real S) := by
        linarith [integral_add_compl hSm hXint]
      have hprod1 : (1 - a) * (1 - μ.real S) ≤ 1 - μ.real S :=
        mul_le_of_le_one_left (by linarith) (by linarith)
      have hprod2 : 2 * b * (1 - b) ≤ 2 * b * μ.real S := by nlinarith
      have hquad : b * (2 * b - 1) < 0 := mul_neg_of_pos_of_neg hb_pos (by linarith)
      nlinarith

/-- Existential corollary of `LM:Markov-modified`: there exists `ω ∈ S` with
`E[X] - 2 b ≤ X ω`. -/
theorem exists_mem_ge_expectation_sub_two_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {S : Set Ω} {b : ℝ}
    (hXm : Measurable X) (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    (hSm : MeasurableSet S) (hb0 : 0 ≤ b) (hb1 : b < 1) (hS : 1 - b ≤ μ.real S) :
    ∃ ω ∈ S, (∫ x, X x ∂μ) - 2 * b ≤ X ω := by
  have hpos := prob_ge_expectation_sub_two_mul_and_event_pos hXm hX hSm hb0 hb1 hS
  have hne : ({ω | (∫ x, X x ∂μ) - 2 * b ≤ X ω} ∩ S).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨ω, hωX, hωS⟩ := hne
  exact ⟨ω, hωS, hωX⟩

/-- Finite Bernoulli-weight version of `LM:Markov-modified` directly on `U.powerset`. -/
theorem exists_bernoulli_ge_expectation_sub_two_mul {α : Type*} {U : Finset α}
    {γ : unitInterval} {X : Finset α → ℝ} {P : Finset α → Prop} [DecidablePred P] {b : ℝ}
    (hX : ∀ B ∈ U.powerset, X B ∈ Set.Icc (0 : ℝ) 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hP : 1 - b ≤ ∑ B ∈ U.powerset.filter P, bernoulliWeight U (γ : ℝ) B) :
    ∃ B ∈ U.powerset, P B ∧ bernoulliExpectation U (γ : ℝ) X - 2 * b ≤ X B := by
  set a : ℝ := bernoulliExpectation U (γ : ℝ) X
  set s : ℝ := ∑ B ∈ U.powerset.filter P, bernoulliWeight U (γ : ℝ) B
  have hw_nn : ∀ B, 0 ≤ bernoulliWeight U (γ : ℝ) B := fun _ ↦ bernoulliWeight_nonneg γ.2
  have ha0 : 0 ≤ a := bernoulliExpectation_nonneg γ.2 fun B hB ↦ (hX B hB).1
  have ha1 : a ≤ 1 := (bernoulliExpectation_mono γ.2 fun B hB ↦ (hX B hB).2).trans_eq
    (bernoulliExpectation_const U (γ : ℝ) 1)
  have hs1 : s ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun B _ _ ↦ hw_nn B).trans_eq (sum_bernoulliWeight_eq_one U (γ : ℝ))
  have hex_pos : ∃ B₀ ∈ U.powerset.filter P, 0 < bernoulliWeight U (γ : ℝ) B₀ := by
    by_contra hall; push Not at hall
    have : s = 0 := Finset.sum_eq_zero fun B hB ↦ le_antisymm (hall B hB) (hw_nn B)
    linarith
  obtain ⟨B₀, hB₀, hB₀_pos⟩ := hex_pos
  by_contra hnone; push Not at hnone
  by_cases hb_half : 1 / 2 ≤ b
  · linarith [hnone B₀ (Finset.mem_filter.mp hB₀).1 (Finset.mem_filter.mp hB₀).2,
      (hX B₀ (Finset.mem_filter.mp hB₀).1).1]
  · push Not at hb_half
    have hsplit : a =
        (∑ B ∈ U.powerset.filter P, bernoulliWeight U (γ : ℝ) B * X B) +
          (∑ B ∈ U.powerset.filter (fun B ↦ ¬ P B), bernoulliWeight U (γ : ℝ) B * X B) := by
      change bernoulliExpectation U (γ : ℝ) X = _
      rw [bernoulliExpectation_def, Finset.sum_filter_add_sum_filter_not]
    have hpart1 :
        ∑ B ∈ U.powerset.filter P, bernoulliWeight U (γ : ℝ) B * X B < (a - 2 * b) * s := by
      have hlt := Finset.sum_lt_sum (s := U.powerset.filter P)
        (f := fun B ↦ bernoulliWeight U (γ : ℝ) B * X B)
        (g := fun B ↦ bernoulliWeight U (γ : ℝ) B * (a - 2 * b))
        (fun B hB ↦ mul_le_mul_of_nonneg_left
          (hnone B (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hB).2).le (hw_nn B))
        ⟨B₀, hB₀, mul_lt_mul_of_pos_left
          (hnone B₀ (Finset.mem_filter.mp hB₀).1 (Finset.mem_filter.mp hB₀).2) hB₀_pos⟩
      rw [← Finset.sum_mul, mul_comm] at hlt
      exact hlt
    have hpart2 :
        ∑ B ∈ U.powerset.filter (fun B ↦ ¬ P B), bernoulliWeight U (γ : ℝ) B * X B ≤ 1 - s := by
      have hsum_not : ∑ B ∈ U.powerset.filter (fun B ↦ ¬ P B), bernoulliWeight U (γ : ℝ) B =
          1 - s := by
        have htot := Finset.sum_filter_add_sum_filter_not U.powerset P
          (f := bernoulliWeight U (γ : ℝ))
        rw [sum_bernoulliWeight_eq_one] at htot; linarith
      calc ∑ B ∈ U.powerset.filter (fun B ↦ ¬ P B), bernoulliWeight U (γ : ℝ) B * X B
          ≤ ∑ B ∈ U.powerset.filter (fun B ↦ ¬ P B), bernoulliWeight U (γ : ℝ) B * 1 :=
            Finset.sum_le_sum fun B hB ↦ mul_le_mul_of_nonneg_left
              (hX B (Finset.mem_filter.mp hB).1).2 (hw_nn B)
        _ = 1 - s := by simpa only [mul_one] using hsum_not
    have hlt_a : a < (a - 2 * b) * s + (1 - s) := by linarith
    have hprod1 : (1 - a) * (1 - s) ≤ 1 - s := mul_le_of_le_one_left (by linarith) (by linarith)
    rcases eq_or_lt_of_le hb0 with rfl | hb_pos
    · have hs_eq : s = 1 := le_antisymm hs1 (by linarith)
      rw [hs_eq] at hlt_a; linarith
    · have hprod2 : 2 * b * (1 - b) ≤ 2 * b * s := by nlinarith
      have hquad : b * (2 * b - 1) < 0 := mul_neg_of_pos_of_neg hb_pos (by linarith)
      nlinarith

end EdgesFractionAndMarkov

/-! ### Section 3: Vertex and edge rewiring / flatification (§5.3) -/

section Rewiring

variable {V E : Type*}

/-- Markov upper bound on the set of high-degree vertices: for `D > 0`,
`|{v ∈ V | deg(v) > D}| ≤ (avgDegree H / D) * |V|`. -/
theorem card_filter_degree_gt_le (H : MultiHypergraph V E) {D : ℕ}
    (hV : H.verts.Nonempty) (hD : 0 < D) :
    (#(H.verts.filter (fun v ↦ D < H.degree v)) : ℝ) ≤
      (avgDegree H / (D : ℝ)) * (#H.verts : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hVne : (#H.verts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hV)
  rw [div_mul_eq_mul_div, le_div_iff₀ hDpos, avgDegree_def, div_mul_cancel₀ _ hVne]
  calc (#(H.verts.filter (fun v ↦ D < H.degree v)) : ℝ) * (D : ℝ)
      = ∑ _v ∈ H.verts.filter (fun v ↦ D < H.degree v), (D : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ H.verts.filter (fun v ↦ D < H.degree v), (H.degree v : ℝ) :=
        Finset.sum_le_sum fun v hv ↦ Nat.cast_le.mpr (Finset.mem_filter.mp hv).2.le
    _ ≤ ∑ v ∈ H.verts, (H.degree v : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ Nat.cast_nonneg _

/-- Strict Markov upper bound on high-degree vertices when `avgDegree H > 0` and `D > 0`:
`|{v ∈ V | deg(v) > D}| < (avgDegree H / D) * |V|`. -/
theorem card_filter_degree_gt_lt (H : MultiHypergraph V E) {D : ℕ}
    (hV : H.verts.Nonempty) (hd : 0 < avgDegree H) (hD : 0 < D) :
    (#(H.verts.filter (fun v ↦ D < H.degree v)) : ℝ) <
      (avgDegree H / (D : ℝ)) * (#H.verts : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hVpos : (0 : ℝ) < (#H.verts : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hV)
  rcases Finset.eq_empty_or_nonempty (H.verts.filter (fun v ↦ D < H.degree v)) with hemp | hne
  · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hDpos, avgDegree_def, div_mul_cancel₀ _ hVpos.ne']
    calc (#(H.verts.filter (fun v ↦ D < H.degree v)) : ℝ) * (D : ℝ)
        = ∑ _v ∈ H.verts.filter (fun v ↦ D < H.degree v), (D : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ v ∈ H.verts.filter (fun v ↦ D < H.degree v), (H.degree v : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hne fun v hv ↦
            Nat.cast_lt.mpr (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v ∈ H.verts, (H.degree v : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Nat.cast_nonneg _

/-- Single-step vertex rewiring: replace the incidence `(v, e)` by `(u, e)`. -/
private def rewireInc [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E) (e : E)
    (v u : V) (he : e ∈ H.edges) (hu : u ∈ H.verts) : MultiHypergraph V E where
  verts := H.verts
  edges := H.edges
  inc f := if f = e then insert u ((H.inc e).erase v) else H.inc f
  inc_subset_verts f hf := by
    split_ifs with hfe
    · exact Finset.insert_subset hu
        ((Finset.erase_subset v (H.inc e)).trans (H.inc_subset_verts he))
    · exact H.inc_subset_verts hf
  inc_eq_empty_of_notMem f hf := by
    have hfe : f ≠ e := fun h ↦ hf (h ▸ he)
    simp [hfe, H.inc_eq_empty_of_notMem hf]

private lemma rewireInc_card_inc [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E) {e : E}
    {v u : V} (he : e ∈ H.edges) (hv : v ∈ H.inc e) (hu_verts : u ∈ H.verts) (hu_not : u ∉ H.inc e)
    (f : E) : #((rewireInc H e v u he hu_verts).inc f) = #(H.inc f) := by
  dsimp only [rewireInc]; split_ifs with hfe
  · subst hfe
    rw [Finset.card_insert_of_notMem (fun h ↦ hu_not (Finset.mem_of_mem_erase h)),
      Finset.card_erase_add_one hv]
  · rfl

private lemma rewireInc_incEdges_self_left [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    {e : E} {v u : V} (he : e ∈ H.edges) (hv : v ∈ H.inc e) (hu_verts : u ∈ H.verts)
    (hu_not : u ∉ H.inc e) :
    (rewireInc H e v u he hu_verts).incEdges v = (H.incEdges v).erase e := by
  have huv : v ≠ u := fun h ↦ hu_not (h ▸ hv)
  ext f; simp only [MultiHypergraph.mem_incEdges_iff, Finset.mem_erase, rewireInc]
  by_cases hfe : f = e <;> simp [hfe, huv]

private lemma rewireInc_incEdges_self_right [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) {e : E} {v u : V} (he : e ∈ H.edges) (hu_verts : u ∈ H.verts) :
    (rewireInc H e v u he hu_verts).incEdges u = insert e (H.incEdges u) := by
  ext f; simp only [MultiHypergraph.mem_incEdges_iff, Finset.mem_insert, rewireInc]
  by_cases hfe : f = e <;> simp [hfe, he]

private lemma rewireInc_incEdges_other [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    {e : E} {v u w : V} (he : e ∈ H.edges) (hu_verts : u ∈ H.verts) (hwv : w ≠ v) (hwu : w ≠ u) :
    (rewireInc H e v u he hu_verts).incEdges w = H.incEdges w := by
  ext f; simp only [MultiHypergraph.mem_incEdges_iff, rewireInc]
  by_cases hfe : f = e <;> simp [hfe, hwv, hwu]

private lemma exists_vertex_rewiring_strong [DecidableEq V]
    (H : MultiHypergraph V E) (D : ℕ) (hV : H.verts.Nonempty)
    (hD : Nat.ceil (avgDegree H) ≤ D) :
    let V₀ : Finset V := H.verts.filter (fun v ↦ D < H.degree v)
    ∃ H' : MultiHypergraph V E,
      H'.verts = H.verts ∧ H'.edges = H.edges ∧
      (∀ e ∈ H.edges, #(H'.inc e) = #(H.inc e)) ∧
      (∀ v ∈ H.verts, H'.degree v ≤ D) ∧
      (∀ v ∈ H.verts \ V₀, H.incEdges v ⊆ H'.incEdges v) ∧
      (∀ v ∈ H.verts, min (H.degree v) D ≤ H'.degree v) := by
  classical
  intro V₀
  have hstep :
      ∀ n : ℕ, ∀ G : MultiHypergraph V E,
        ∑ w ∈ G.verts, (G.degree w - D) = n →
        G.verts = H.verts → G.edges = H.edges →
        (∀ e ∈ H.edges, #(G.inc e) = #(H.inc e)) →
        (∀ v ∈ H.verts \ V₀, H.incEdges v ⊆ G.incEdges v) →
        (∀ v ∈ H.verts, min (H.degree v) D ≤ G.degree v) →
        (∀ v ∈ H.verts, D < G.degree v → v ∈ V₀) →
        ∃ H' : MultiHypergraph V E,
          H'.verts = H.verts ∧ H'.edges = H.edges ∧
          (∀ e ∈ H.edges, #(H'.inc e) = #(H.inc e)) ∧
          (∀ v ∈ H.verts, H'.degree v ≤ D) ∧
          (∀ v ∈ H.verts \ V₀, H.incEdges v ⊆ H'.incEdges v) ∧
          (∀ v ∈ H.verts, min (H.degree v) D ≤ H'.degree v) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro G hpot hGv hGe hGinc hGsub hGmin hGhi
      by_cases hall : ∀ v ∈ H.verts, G.degree v ≤ D
      · exact ⟨G, hGv, hGe, hGinc, hall, hGsub, hGmin⟩
      · push Not at hall
        obtain ⟨v, hvH, hvD⟩ := hall
        have hvG : v ∈ G.verts := hGv ▸ hvH
        have hvV₀ : v ∈ V₀ := hGhi v hvH hvD
        have havgG : avgDegree G = avgDegree H := by
          have h1 : (∑ w ∈ G.verts, (G.degree w : ℝ)) = ∑ e ∈ G.edges, (#(G.inc e) : ℝ) := by
            exact_mod_cast G.sum_degree_eq_sum_card_inc
          have h2 : (∑ w ∈ H.verts, (H.degree w : ℝ)) = ∑ e ∈ H.edges, (#(H.inc e) : ℝ) := by
            exact_mod_cast H.sum_degree_eq_sum_card_inc
          have hsum_eq : (∑ w ∈ G.verts, (G.degree w : ℝ)) = ∑ w ∈ H.verts, (H.degree w : ℝ) := by
            rw [h1, h2, hGe]
            exact Finset.sum_congr rfl fun e he ↦ by rw [hGinc e he]
          rw [avgDegree_def, avgDegree_def, hsum_eq, hGv]
        have havg_le_D : avgDegree G ≤ (D : ℝ) :=
          havgG ▸ (Nat.le_ceil (avgDegree H)).trans (Nat.cast_le.mpr hD)
        have hex_u : ∃ u ∈ G.verts, (G.degree u : ℝ) < avgDegree G := by
          by_contra hno; push Not at hno
          have hVne : (#G.verts : ℝ) ≠ 0 := by
            rw [hGv]; exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hV)
          have hlt := Finset.sum_lt_sum (s := G.verts) (f := fun _ ↦ avgDegree G)
            (g := fun w ↦ (G.degree w : ℝ)) hno
            ⟨v, hvG, havg_le_D.trans_lt (Nat.cast_lt.mpr hvD)⟩
          rw [Finset.sum_const, nsmul_eq_mul, avgDegree_def, mul_div_cancel₀ _ hVne] at hlt
          exact lt_irrefl _ hlt
        obtain ⟨u, huG, hu_avg⟩ := hex_u
        have huD : G.degree u < D := by exact_mod_cast hu_avg.trans_le havg_le_D
        have hcard_lt : #(G.incEdges u) < #(G.incEdges v) := by
          rw [← G.degree_def, ← G.degree_def]; omega
        obtain ⟨e, hev, heu⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
        have heG : e ∈ G.edges := (MultiHypergraph.mem_incEdges_iff.mp hev).1
        have hve : v ∈ G.inc e := (MultiHypergraph.mem_incEdges_iff.mp hev).2
        have hue : u ∉ G.inc e := fun h ↦ heu (MultiHypergraph.mem_incEdges_iff.mpr ⟨heG, h⟩)
        let G₁ : MultiHypergraph V E := rewireInc G e v u heG huG
        have hG₁_deg_v : G₁.degree v = G.degree v - 1 := by
          rw [MultiHypergraph.degree_def, rewireInc_incEdges_self_left G heG hve huG hue,
            Finset.card_erase_of_mem hev, MultiHypergraph.degree_def]
        have hG₁_deg_u : G₁.degree u = G.degree u + 1 := by
          rw [MultiHypergraph.degree_def, rewireInc_incEdges_self_right G heG huG,
            Finset.card_insert_of_notMem heu, MultiHypergraph.degree_def]
        have hG₁_deg_other : ∀ w, w ≠ v → w ≠ u → G₁.degree w = G.degree w := fun w hwv hwu ↦ by
          rw [MultiHypergraph.degree_def, rewireInc_incEdges_other G heG huG hwv hwu,
            MultiHypergraph.degree_def]
        have hpot_lt : ∑ w ∈ G₁.verts, (G₁.degree w - D) < n := by
          rw [← hpot]
          change ∑ w ∈ G.verts, (G₁.degree w - D) < ∑ w ∈ G.verts, (G.degree w - D)
          refine Finset.sum_lt_sum (fun w _ ↦ ?_) ⟨v, hvG, by rw [hG₁_deg_v]; omega⟩
          by_cases hwv : w = v
          · subst hwv; rw [hG₁_deg_v]; omega
          · by_cases hwu : w = u
            · subst hwu; rw [hG₁_deg_u]; omega
            · rw [hG₁_deg_other w hwv hwu]
        refine ih _ hpot_lt G₁ rfl hGv hGe
          (fun f hf ↦ (rewireInc_card_inc G heG hve huG hue f).trans (hGinc f hf)) ?_ ?_ ?_
        · intro w hw
          have hwv : w ≠ v := fun h ↦ (Finset.mem_sdiff.mp hw).2 (h ▸ hvV₀)
          refine (hGsub w hw).trans ?_
          by_cases hwu : w = u
          · subst hwu; rw [rewireInc_incEdges_self_right G heG huG]; exact Finset.subset_insert e _
          · rw [rewireInc_incEdges_other G heG huG hwv hwu]
        · intro w hw
          by_cases hwv : w = v
          · subst hwv; rw [hG₁_deg_v]; exact (min_le_right _ _).trans (by omega)
          · by_cases hwu : w = u
            · subst hwu; rw [hG₁_deg_u]; exact (hGmin w hw).trans (Nat.le_succ _)
            · rw [hG₁_deg_other w hwv hwu]; exact hGmin w hw
        · intro w hw hgt
          by_cases hwv : w = v
          · exact hwv ▸ hvV₀
          · by_cases hwu : w = u
            · subst hwu; rw [hG₁_deg_u] at hgt; omega
            · rw [hG₁_deg_other w hwv hwu] at hgt; exact hGhi w hw hgt
  exact hstep _ H rfl rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ Finset.Subset.refl _)
    (fun _ _ ↦ min_le_left _ _) (fun v hv hgt ↦ Finset.mem_filter.mpr ⟨hv, hgt⟩)

/-- **Lemma `LM:vertex-flatification`**: for `D ≥ ⌈avgDegree H⌉`, there exists a vertex
`D`-rewiring `H'` on the same vertex and edge sets preserving every edge cardinality, achieving
`maxDegree H' ≤ D`, keeping `min (H.degree v) D ≤ H'.degree v` for every `v ∈ H.verts` (and in
particular `H.degree v ≤ H'.degree v` outside `V₀ = {v ∈ V | deg_H(v) > D}`), and satisfying
`confinedEdges H' A ⊆ confinedEdges H (A ∪ V₀)` for every `A` along with the Markov bound on
`|V₀|`. -/
theorem exists_vertex_rewiring [DecidableEq V]
    (H : MultiHypergraph V E) {D : ℕ} (hV : H.verts.Nonempty)
    (hD : Nat.ceil (avgDegree H) ≤ D) :
    let V₀ : Finset V := H.verts.filter (fun v ↦ D < H.degree v)
    ∃ H' : MultiHypergraph V E,
      H'.verts = H.verts ∧ H'.edges = H.edges ∧
      (∀ e ∈ H.edges, #(H'.inc e) = #(H.inc e)) ∧
      (∀ v ∈ H.verts, H'.degree v ≤ D) ∧
      (∀ v ∈ H.verts \ V₀, H.degree v ≤ H'.degree v) ∧
      (∀ v ∈ H.verts, min (H.degree v) D ≤ H'.degree v) ∧
      (∀ A : Finset V, confinedEdges H' A ⊆ confinedEdges H (A ∪ V₀)) ∧
      (0 < D → (#V₀ : ℝ) ≤ (avgDegree H / (D : ℝ)) * (#H.verts : ℝ)) ∧
      (0 < avgDegree H → (#V₀ : ℝ) < (avgDegree H / (D : ℝ)) * (#H.verts : ℝ)) := by
  intro V₀
  obtain ⟨H', hV', hE', hinc, hdeg_le, hinc_sub, hmin⟩ := exists_vertex_rewiring_strong H D hV hD
  refine ⟨H', hV', hE', hinc, hdeg_le, fun v hv ↦ Finset.card_le_card (hinc_sub v hv), hmin, ?_,
    fun hDpos ↦ card_filter_degree_gt_le H hV hDpos,
    fun hdpos ↦ card_filter_degree_gt_lt H hV hdpos (lt_of_lt_of_le (Nat.ceil_pos.mpr hdpos) hD)⟩
  intro A e he
  rw [mem_confinedEdges] at he ⊢
  refine ⟨hE' ▸ he.1, fun v hv ↦ ?_⟩
  by_cases hvV₀ : v ∈ V₀
  · exact Finset.mem_union_right A hvV₀
  · have he_inc : e ∈ H'.incEdges v := hinc_sub v
      (Finset.mem_sdiff.mpr ⟨H.inc_subset_verts (hE' ▸ he.1) hv, hvV₀⟩)
      (MultiHypergraph.mem_incEdges_iff.mpr ⟨hE' ▸ he.1, hv⟩)
    exact Finset.mem_union_left V₀ (he.2 (MultiHypergraph.mem_incEdges_iff.mp he_inc).2)

/-- **Lemma `LM:edge-flatification`**: for `K ≥ ⌈avgUniformity H⌉`, applying vertex rewiring to
`H.dual` yields an edge `K`-rewiring `H'` on the same vertex and edge sets preserving every vertex
degree, achieving `#(H'.inc e) ≤ K` for all `e ∈ H.edges`, preserving `H.inc e ⊆ H'.inc e` outside
`E₀ = {e ∈ E | |e| > K}` (hence `confinedEdges H' A \ E₀ ⊆ confinedEdges H A` for every `A`), and
satisfying the Markov bound on `|E₀|`. -/
theorem exists_edge_rewiring [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) {K : ℕ} (hE : H.edges.Nonempty)
    (hK : Nat.ceil (avgUniformity H) ≤ K) :
    let E₀ : Finset E := H.edges.filter (fun e ↦ K < #(H.inc e))
    ∃ H' : MultiHypergraph V E,
      H'.verts = H.verts ∧ H'.edges = H.edges ∧
      (∀ v ∈ H.verts, H'.degree v = H.degree v) ∧
      (∀ e ∈ H.edges, #(H'.inc e) ≤ K) ∧
      (∀ e ∈ H.edges \ E₀, H.inc e ⊆ H'.inc e) ∧
      (∀ A : Finset V, confinedEdges H' A \ E₀ ⊆ confinedEdges H A) ∧
      (0 < K → (#E₀ : ℝ) ≤ (avgUniformity H / (K : ℝ)) * (#H.edges : ℝ)) ∧
      (0 < avgUniformity H → (#E₀ : ℝ) < (avgUniformity H / (K : ℝ)) * (#H.edges : ℝ)) := by
  intro E₀
  have hK' : Nat.ceil (avgDegree H.dual) ≤ K := by simpa [avgDegree_dual] using hK
  obtain ⟨G', hGV, hGE, hGinc, hGdeg_le, hGinc_sub, _⟩ :=
    exists_vertex_rewiring_strong H.dual K hE hK'
  rw [MultiHypergraph.dual_verts] at hGV
  rw [MultiHypergraph.dual_edges] at hGE
  have hE₀_eq : H.dual.verts.filter (fun e ↦ K < H.dual.degree e) = E₀ := by ext e; simp [E₀]
  rw [hE₀_eq] at hGinc_sub
  refine ⟨G'.dual, hGE, hGV, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [G'.degree_dual, hGinc v hv, MultiHypergraph.dual_inc, MultiHypergraph.degree_def]
  · intro e he; simpa [MultiHypergraph.degree_def] using hGdeg_le e he
  · intro e he; simpa [MultiHypergraph.dual_inc, MultiHypergraph.incEdges_dual] using hGinc_sub e he
  · intro A e he
    rcases Finset.mem_sdiff.mp he with ⟨heConf, heE₀⟩
    rcases mem_confinedEdges.mp heConf with ⟨heEdges, hincA⟩
    have heH : e ∈ H.edges := hGV ▸ (show e ∈ G'.verts from heEdges)
    have hsub : H.inc e ⊆ G'.dual.inc e := by
      simpa [MultiHypergraph.dual_inc, MultiHypergraph.incEdges_dual] using
        hGinc_sub e (Finset.mem_sdiff.mpr ⟨heH, heE₀⟩)
    exact mem_confinedEdges.mpr ⟨heH, hsub.trans hincA⟩
  · intro hKpos; simpa [hE₀_eq, avgDegree_dual] using card_filter_degree_gt_le H.dual hE hKpos
  · intro hkpos
    simpa [hE₀_eq, avgDegree_dual] using
      card_filter_degree_gt_lt H.dual hE (by simpa [avgDegree_dual] using hkpos)
        (lt_of_lt_of_le (Nat.ceil_pos.mpr hkpos) hK)

end Rewiring

end

end Papers.arxiv_2601_20039
