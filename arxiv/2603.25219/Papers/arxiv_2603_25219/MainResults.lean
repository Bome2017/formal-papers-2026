module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, "The 27-qubit
   Counterexample to the LU-LC Conjecture is Minimal", arXiv:2603.25219,
   https://arxiv.org/abs/2603.25219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25219.Defs
import Papers.arxiv_2603_25219.CliffordEquiv
import Papers.arxiv_2603_25219.GraphReduction
import Papers.arxiv_2603_25219.PivotPreservation
import Papers.arxiv_2603_25219.TriorthogonalBijection
import Papers.arxiv_2603_25219.TwoLCOps
import Papers.arxiv_2603_25219.UnitalTriorthogonal

/-!
# Main Results: Minimality of the 27-Qubit LU-LC Counterexample

This module verifies the concrete bipartite graphs of Figures 1–4 and Examples 1–2 of
`arXiv:2603.25219`, proves that no bipartite graph on at most 27 vertices satisfies Properties 2–5,
and concludes the headline results of the paper:

## Main results

- `Papers.arxiv_2603_25219.candidate16_props2to4`, `candidate16_twoLocalComp_eq_self`,
  `candidate16_not_prop5`: verification of Figure 3 (`fig:candidate16`).
- `Papers.arxiv_2603_25219.candidate24_props2to4`, `candidate24_twoLocalComp_eq_localComp`,
  `candidate24_not_prop5`: verification of Figure 4 (`fig:candidate24`).
- `Papers.arxiv_2603_25219.ce27_isTwoIncident`, `ce27_luEquiv_twoLocalComp`,
  `ce27_not_props2to4`, `ce28_props2to4`, `ce28_luEquiv_twoLocalComp`: verification of Figures 1–2
  and Examples 1–2 (`fig:ce27`, `fig:ce28`).
- `Papers.arxiv_2603_25219.no_bipartite_props2to5_le_27`: no bipartite graph on `≤ 27` vertices
  satisfies Properties 2–5.
- `Papers.arxiv_2603_25219.thm_lulc26`: **Theorem 1 (`thm:lulc26`)** — LU=LC holds for graph
  states on up to 26 qubits.
- `Papers.arxiv_2603_25219.cor_lulc26_stabilizer`: **Corollary 1** — LU=LC holds for stabilizer
  states on up to 26 qubits.
-/

public section

open InformationTheory.Coding

namespace Papers.arxiv_2603_25219

/-! ### 1. Generic helpers for `bipartiteOfTopList` -/

private lemma bipartiteOfTopList_isBipartite {k m : ℕ} (nbrs : Fin m → Finset (Fin k)) :
    IsBipartiteOn (bipartiteOfTopList nbrs) (Set.range Sum.inr) := by
  rw [isBipartiteOn_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ _ h; exact bipartiteOfTopList_adj_inr_inr nbrs t₁ t₂ h
  · intro u hu v hv _ h
    cases u with
    | inr t => exact (hu ⟨t, rfl⟩).elim
    | inl b₁ =>
      cases v with
      | inr t => exact (hv ⟨t, rfl⟩).elim
      | inl b₂ => exact bipartiteOfTopList_adj_inl_inl nbrs b₁ b₂ h

private lemma bipartiteOfTopList_neighborSet_inl_ncard {k m : ℕ} (nbrs : Fin m → Finset (Fin k))
    (b : Fin k) :
    Set.ncard ((bipartiteOfTopList nbrs).neighborSet (Sum.inl b)) =
      (Finset.univ.filter fun t : Fin m ↦ b ∈ nbrs t).card := by
  have hEq : (bipartiteOfTopList nbrs).neighborSet (Sum.inl b) =
      Sum.inr '' ((Finset.univ.filter fun t : Fin m ↦ b ∈ nbrs t) : Set (Fin m)) := by
    ext x
    cases x with
    | inl b' => simp [SimpleGraph.mem_neighborSet]
    | inr t => simp [SimpleGraph.mem_neighborSet]
  rw [hEq, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset]

private lemma bipartiteOfTopList_neighborSet_inr_ncard {k m : ℕ} (nbrs : Fin m → Finset (Fin k))
    (t : Fin m) :
    Set.ncard ((bipartiteOfTopList nbrs).neighborSet (Sum.inr t)) = (nbrs t).card := by
  have hEq : (bipartiteOfTopList nbrs).neighborSet (Sum.inr t) =
      Sum.inl '' ((nbrs t : Set (Fin k))) := by
    ext x
    cases x with
    | inl b => simp [SimpleGraph.mem_neighborSet]
    | inr t' => simp [SimpleGraph.mem_neighborSet]
  rw [hEq, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset]

private lemma bipartiteOfTopList_commonPair_ncard {k m : ℕ} (nbrs : Fin m → Finset (Fin k))
    (A : Finset (Fin m)) (b₁ b₂ : Fin k) :
    Set.ncard {a ∈ (Sum.inr '' (A : Set (Fin m)) : Set (Fin k ⊕ Fin m)) |
        (bipartiteOfTopList nbrs).Adj a (Sum.inl b₁) ∧
        (bipartiteOfTopList nbrs).Adj a (Sum.inl b₂)} =
      (A.filter fun t : Fin m ↦ b₁ ∈ nbrs t ∧ b₂ ∈ nbrs t).card := by
  have hEq : {a ∈ (Sum.inr '' (A : Set (Fin m)) : Set (Fin k ⊕ Fin m)) |
      (bipartiteOfTopList nbrs).Adj a (Sum.inl b₁) ∧
      (bipartiteOfTopList nbrs).Adj a (Sum.inl b₂)} =
      Sum.inr '' ((A.filter fun t : Fin m ↦ b₁ ∈ nbrs t ∧ b₂ ∈ nbrs t) : Set (Fin m)) := by
    ext x
    cases x with
    | inl b => simp
    | inr t => simp
  rw [hEq, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset]

private lemma bipartiteOfTopList_commonTriple_ncard {k m : ℕ} (nbrs : Fin m → Finset (Fin k))
    (b₁ b₂ b₃ : Fin k) :
    Set.ncard {a ∈ (Set.range Sum.inr : Set (Fin k ⊕ Fin m)) |
        (bipartiteOfTopList nbrs).Adj a (Sum.inl b₁) ∧
        (bipartiteOfTopList nbrs).Adj a (Sum.inl b₂) ∧
        (bipartiteOfTopList nbrs).Adj a (Sum.inl b₃)} =
      (Finset.univ.filter fun t : Fin m ↦ b₁ ∈ nbrs t ∧ b₂ ∈ nbrs t ∧ b₃ ∈ nbrs t).card := by
  have hEq : {a ∈ (Set.range Sum.inr : Set (Fin k ⊕ Fin m)) |
      (bipartiteOfTopList nbrs).Adj a (Sum.inl b₁) ∧
      (bipartiteOfTopList nbrs).Adj a (Sum.inl b₂) ∧
      (bipartiteOfTopList nbrs).Adj a (Sum.inl b₃)} =
      Sum.inr '' ((Finset.univ.filter fun t : Fin m ↦
        b₁ ∈ nbrs t ∧ b₂ ∈ nbrs t ∧ b₃ ∈ nbrs t) : Set (Fin m)) := by
    ext x
    cases x with
    | inl b => simp
    | inr t => simp
  rw [hEq, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset]

private lemma range_inr_eq_image_univ {k m : ℕ} :
    (Set.range (Sum.inr : Fin m → Fin k ⊕ Fin m)) =
      Sum.inr '' ((Finset.univ : Finset (Fin m)) : Set (Fin m)) := by
  ext x; simp

private lemma bipartiteOfTopList_isTwoIncident_of_finset {k m : ℕ}
    (nbrs : Fin m → Finset (Fin k))
    (hpair : ∀ b₁ b₂ : Fin k, b₁ < b₂ →
      (Finset.univ.filter fun t : Fin m ↦ b₁ ∈ nbrs t ∧ b₂ ∈ nbrs t).card % 2 = 0)
    (htrip : ∀ b₁ b₂ b₃ : Fin k, b₁ < b₂ → b₂ < b₃ →
      (Finset.univ.filter fun t : Fin m ↦ b₁ ∈ nbrs t ∧ b₂ ∈ nbrs t ∧ b₃ ∈ nbrs t).card % 2 = 0) :
    IsTwoIncident (bipartiteOfTopList nbrs) (Set.range Sum.inr) := by
  rw [isTwoIncident_iff]
  refine ⟨((isBipartiteOn_iff _ _).mp (bipartiteOfTopList_isBipartite nbrs)).1, ?_, ?_⟩
  · intro u hu v hv huv
    cases u with
    | inr t => exact (hu ⟨t, rfl⟩).elim
    | inl b₁ =>
      cases v with
      | inr t => exact (hv ⟨t, rfl⟩).elim
      | inl b₂ =>
        have hne : b₁ ≠ b₂ := fun h ↦ huv (h ▸ rfl)
        rw [range_inr_eq_image_univ, bipartiteOfTopList_commonPair_ncard, Nat.even_iff]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hpair b₁ b₂ hlt
        · have hcomm : (Finset.univ.filter fun t : Fin m ↦ b₁ ∈ nbrs t ∧ b₂ ∈ nbrs t) =
              Finset.univ.filter fun t : Fin m ↦ b₂ ∈ nbrs t ∧ b₁ ∈ nbrs t := by
            ext t; simp [and_comm]
          rw [hcomm]
          exact hpair b₂ b₁ hgt
  · intro u hu v hv w hw huv huw hvw
    cases u with
    | inr t => exact (hu ⟨t, rfl⟩).elim
    | inl b₁ =>
      cases v with
      | inr t => exact (hv ⟨t, rfl⟩).elim
      | inl b₂ =>
        cases w with
        | inr t => exact (hw ⟨t, rfl⟩).elim
        | inl b₃ =>
          have h12 : b₁ ≠ b₂ := fun h ↦ huv (h ▸ rfl)
          have h13 : b₁ ≠ b₃ := fun h ↦ huw (h ▸ rfl)
          have h23 : b₂ ≠ b₃ := fun h ↦ hvw (h ▸ rfl)
          rw [bipartiteOfTopList_commonTriple_ncard, Nat.even_iff]
          have hord : ∀ x y z : Fin k, x < y → y < z →
              (∀ t : Fin m, (b₁ ∈ nbrs t ∧ b₂ ∈ nbrs t ∧ b₃ ∈ nbrs t) ↔
                (x ∈ nbrs t ∧ y ∈ nbrs t ∧ z ∈ nbrs t)) →
              (Finset.univ.filter fun t : Fin m ↦
                b₁ ∈ nbrs t ∧ b₂ ∈ nbrs t ∧ b₃ ∈ nbrs t).card % 2 = 0 := by
            intro x y z hxy hyz hiff
            have hEq : (Finset.univ.filter fun t : Fin m ↦
                b₁ ∈ nbrs t ∧ b₂ ∈ nbrs t ∧ b₃ ∈ nbrs t) =
                Finset.univ.filter fun t : Fin m ↦ x ∈ nbrs t ∧ y ∈ nbrs t ∧ z ∈ nbrs t := by
              ext t; simp [hiff t]
            rw [hEq]; exact htrip x y z hxy hyz
          rcases lt_or_gt_of_ne h12 with h12' | h21'
          · rcases lt_or_gt_of_ne h23 with h23' | h32'
            · exact hord b₁ b₂ b₃ h12' h23' (fun _ ↦ Iff.rfl)
            · rcases lt_or_gt_of_ne h13 with h13' | h31'
              · exact hord b₁ b₃ b₂ h13' h32' (fun _ ↦ by tauto)
              · exact hord b₃ b₁ b₂ h31' h12' (fun _ ↦ by tauto)
          · rcases lt_or_gt_of_ne h13 with h13' | h31'
            · exact hord b₂ b₁ b₃ h21' h13' (fun _ ↦ by tauto)
            · rcases lt_or_gt_of_ne h23 with h23' | h32'
              · exact hord b₂ b₃ b₁ h23' h31' (fun _ ↦ by tauto)
              · exact hord b₃ b₂ b₁ h32' h21' (fun _ ↦ by tauto)

private lemma bipartiteOfTopList_props2to4_of_finset {k m : ℕ}
    (nbrs : Fin m → Finset (Fin k))
    (hbot : ∀ b : Fin k,
      (Finset.univ.filter fun t : Fin m ↦ b ∈ nbrs t).card % 2 = 1 ∧
      3 ≤ (Finset.univ.filter fun t : Fin m ↦ b ∈ nbrs t).card)
    (htop : ∀ t : Fin m, (nbrs t).card % 2 = 1 ∧ 3 ≤ (nbrs t).card)
    (hbot_sep : ∀ b₁ b₂ : Fin k, b₁ < b₂ → ∃ t : Fin m, (b₁ ∈ nbrs t) ≠ (b₂ ∈ nbrs t))
    (htop_sep : ∀ t₁ t₂ : Fin m, t₁ < t₂ → nbrs t₁ ≠ nbrs t₂)
    (h2inc : IsTwoIncident (bipartiteOfTopList nbrs) (Set.range Sum.inr)) :
    Props2to4 (bipartiteOfTopList nbrs) (Set.range Sum.inr) := by
  rw [props2to4_iff]
  refine ⟨?_, ?_, h2inc⟩
  · intro v
    cases v with
    | inl b =>
      rw [bipartiteOfTopList_neighborSet_inl_ncard, Nat.odd_iff]
      exact hbot b
    | inr t =>
      rw [bipartiteOfTopList_neighborSet_inr_ncard, Nat.odd_iff]
      exact htop t
  · intro u v huv htwin
    rw [isTwin_iff] at htwin
    cases u with
    | inl b₁ =>
      cases v with
      | inl b₂ =>
        have hne : b₁ ≠ b₂ := fun h ↦ huv (h ▸ rfl)
        have hex : ∃ t : Fin m, (b₁ ∈ nbrs t) ≠ (b₂ ∈ nbrs t) := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hbot_sep b₁ b₂ hlt
          · obtain ⟨t, ht⟩ := hbot_sep b₂ b₁ hgt; exact ⟨t, ht.symm⟩
        obtain ⟨t, ht⟩ := hex
        have hmem : Sum.inr t ∈ (bipartiteOfTopList nbrs).neighborSet (Sum.inl b₁) \ {Sum.inl b₂} ↔
            Sum.inr t ∈ (bipartiteOfTopList nbrs).neighborSet (Sum.inl b₂) \ {Sum.inl b₁} := by
          rw [htwin]
        simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, bipartiteOfTopList_adj_inl_inr,
          Set.mem_singleton_iff, reduceCtorEq, not_false_eq_true, and_true] at hmem
        exact ht (propext hmem)
      | inr t =>
        have hemp : (bipartiteOfTopList nbrs).neighborSet (Sum.inl b₁) \ {Sum.inr t} = ∅ := by
          ext x
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hx
          have hx2 : x ∈ (bipartiteOfTopList nbrs).neighborSet (Sum.inr t) \ {Sum.inl b₁} :=
            htwin ▸ hx
          cases x with
          | inl b => exact bipartiteOfTopList_adj_inl_inl nbrs b₁ b hx.1
          | inr t' => exact bipartiteOfTopList_adj_inr_inr nbrs t t' hx2.1
        have hsub : (bipartiteOfTopList nbrs).neighborSet (Sum.inl b₁) ⊆ {Sum.inr t} :=
          Set.sdiff_eq_empty.mp hemp
        have hle : Set.ncard ((bipartiteOfTopList nbrs).neighborSet (Sum.inl b₁)) ≤ 1 := by
          calc Set.ncard ((bipartiteOfTopList nbrs).neighborSet (Sum.inl b₁))
              ≤ Set.ncard ({Sum.inr t} : Set (Fin k ⊕ Fin m)) :=
                Set.ncard_le_ncard hsub (Set.toFinite _)
            _ = 1 := Set.ncard_singleton _
        rw [bipartiteOfTopList_neighborSet_inl_ncard] at hle
        exact absurd hle (by have := (hbot b₁).2; omega)
    | inr t₁ =>
      cases v with
      | inl b =>
        have hemp : (bipartiteOfTopList nbrs).neighborSet (Sum.inr t₁) \ {Sum.inl b} = ∅ := by
          ext x
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hx
          have hx2 : x ∈ (bipartiteOfTopList nbrs).neighborSet (Sum.inl b) \ {Sum.inr t₁} :=
            htwin ▸ hx
          cases x with
          | inl b' => exact bipartiteOfTopList_adj_inl_inl nbrs b b' hx2.1
          | inr t' => exact bipartiteOfTopList_adj_inr_inr nbrs t₁ t' hx.1
        have hsub : (bipartiteOfTopList nbrs).neighborSet (Sum.inr t₁) ⊆ {Sum.inl b} :=
          Set.sdiff_eq_empty.mp hemp
        have hle : Set.ncard ((bipartiteOfTopList nbrs).neighborSet (Sum.inr t₁)) ≤ 1 := by
          calc Set.ncard ((bipartiteOfTopList nbrs).neighborSet (Sum.inr t₁))
              ≤ Set.ncard ({Sum.inl b} : Set (Fin k ⊕ Fin m)) :=
                Set.ncard_le_ncard hsub (Set.toFinite _)
            _ = 1 := Set.ncard_singleton _
        rw [bipartiteOfTopList_neighborSet_inr_ncard] at hle
        exact absurd hle (by have := (htop t₁).2; omega)
      | inr t₂ =>
        have hne : t₁ ≠ t₂ := fun h ↦ huv (h ▸ rfl)
        have hneq : nbrs t₁ ≠ nbrs t₂ := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact htop_sep t₁ t₂ hlt
          · exact (htop_sep t₂ t₁ hgt).symm
        apply hneq
        ext b
        have hmem : Sum.inl b ∈ (bipartiteOfTopList nbrs).neighborSet (Sum.inr t₁) \ {Sum.inr t₂} ↔
            Sum.inl b ∈ (bipartiteOfTopList nbrs).neighborSet (Sum.inr t₂) \ {Sum.inr t₁} := by
          rw [htwin]
        simpa [SimpleGraph.mem_neighborSet] using hmem

private lemma bipartiteOfTopList_twoLocalComp_eq_localCompSet {k m : ℕ}
    (nbrs : Fin m → Finset (Fin k)) (A : Finset (Fin m))
    (hpair : ∀ b₁ b₂ : Fin k, b₁ < b₂ →
      ((Finset.univ.filter fun t : Fin m ↦ b₁ ∈ nbrs t ∧ b₂ ∈ nbrs t).card % 4 = 2 ↔
       (A.filter fun t : Fin m ↦ b₁ ∈ nbrs t ∧ b₂ ∈ nbrs t).card % 2 = 1)) :
    twoLocalComp (bipartiteOfTopList nbrs) (Set.range Sum.inr) =
      localCompSet (bipartiteOfTopList nbrs) (Sum.inr '' (A : Set (Fin m))) := by
  have hInd : (bipartiteOfTopList nbrs).IsIndepSet (Set.range Sum.inr) :=
    ((isBipartiteOn_iff _ _).mp (bipartiteOfTopList_isBipartite nbrs)).1
  have hAsub : (Sum.inr '' (A : Set (Fin m)) : Set (Fin k ⊕ Fin m)) ⊆ Set.range Sum.inr := by
    rintro _ ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
  ext u v
  cases u with
  | inr t =>
    rw [twoLocalComp_adj_of_mem_indep _ _ _ hInd subset_rfl ⟨t, rfl⟩ v,
      localCompSet_adj_of_mem_indep _ _ _ hInd hAsub ⟨t, rfl⟩ v]
  | inl b₁ =>
    cases v with
    | inr t =>
      rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (localCompSet _ _),
        twoLocalComp_adj_of_mem_indep _ _ _ hInd subset_rfl ⟨t, rfl⟩ (Sum.inl b₁),
        localCompSet_adj_of_mem_indep _ _ _ hInd hAsub ⟨t, rfl⟩ (Sum.inl b₁)]
    | inl b₂ =>
      simp only [twoLocalComp_adj, localCompSet_adj, bipartiteOfTopList_adj_inl_inl, false_iff,
        not_not]
      by_cases hne : b₁ = b₂
      · subst hne; simp
      · have hne' : (Sum.inl b₁ : Fin k ⊕ Fin m) ≠ Sum.inl b₂ := fun h ↦ hne (Sum.inl.inj h)
        simp only [hne', ne_eq, not_false_eq_true, true_and]
        rw [range_inr_eq_image_univ, bipartiteOfTopList_commonPair_ncard,
          bipartiteOfTopList_commonPair_ncard, Nat.odd_iff]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hpair b₁ b₂ hlt
        · have h1 : (Finset.univ.filter fun t : Fin m ↦ b₁ ∈ nbrs t ∧ b₂ ∈ nbrs t) =
              Finset.univ.filter fun t : Fin m ↦ b₂ ∈ nbrs t ∧ b₁ ∈ nbrs t := by
            ext t; simp [and_comm]
          have h2 : (A.filter fun t : Fin m ↦ b₁ ∈ nbrs t ∧ b₂ ∈ nbrs t) =
              A.filter fun t : Fin m ↦ b₂ ∈ nbrs t ∧ b₁ ∈ nbrs t := by
            ext t; simp [and_comm]
          rw [h1, h2]
          exact hpair b₂ b₁ hgt

/-! ### 2. Concrete verification of Figures 3–4 (`candidate16Graph`, `candidate24Graph`) -/

/-- `candidate16Graph` is bipartite with respect to `candidate16Part`. -/
theorem candidate16_isBipartite : IsBipartiteOn candidate16Graph candidate16Part :=
  bipartiteOfTopList_isBipartite candidate16TopNbrs

/-- `candidate16Graph` (Figure 3, `fig:candidate16`) satisfies Properties 2–4. -/
theorem candidate16_props2to4 : Props2to4 candidate16Graph candidate16Part := by
  refine bipartiteOfTopList_props2to4_of_finset candidate16TopNbrs ?_ ?_ ?_ ?_ ?_
  · decide
  · decide
  · decide
  · decide
  · exact bipartiteOfTopList_isTwoIncident_of_finset candidate16TopNbrs (by decide) (by decide)

/-- Applying 2-local complementation on the top vertices of `candidate16Graph` (Figure 3)
leaves the graph invariant: `G ⋆² S = G`. -/
theorem candidate16_twoLocalComp_eq_self :
    twoLocalComp candidate16Graph candidate16Part = candidate16Graph := by
  change twoLocalComp (bipartiteOfTopList candidate16TopNbrs) (Set.range Sum.inr) =
    bipartiteOfTopList candidate16TopNbrs
  have h := bipartiteOfTopList_twoLocalComp_eq_localCompSet candidate16TopNbrs ∅ (by decide)
  simpa [localCompSet_empty] using h

/-- `candidate16Graph` (Figure 3) fails Property 5 (`G ⋆² S = G ⋆¹ ∅`). -/
theorem candidate16_not_prop5 : ¬ Prop5 candidate16Graph candidate16Part := by
  rw [prop5_iff, not_not]
  exact ⟨∅, Set.empty_subset _, by rw [candidate16_twoLocalComp_eq_self, localCompSet_empty]⟩

/-- `candidate24Graph` is bipartite with respect to `candidate24Part`. -/
theorem candidate24_isBipartite : IsBipartiteOn candidate24Graph candidate24Part :=
  bipartiteOfTopList_isBipartite candidate24TopNbrs

/-- `candidate24Graph` (Figure 4, `fig:candidate24`) satisfies Properties 2–4. -/
theorem candidate24_props2to4 : Props2to4 candidate24Graph candidate24Part := by
  refine bipartiteOfTopList_props2to4_of_finset candidate24TopNbrs ?_ ?_ ?_ ?_ ?_
  · decide
  · decide
  · decide
  · decide
  · exact bipartiteOfTopList_isTwoIncident_of_finset candidate24TopNbrs (by decide) (by decide)

/-- Applying 2-local complementation on the top vertices of `candidate24Graph` (Figure 4) equals
the 1-local complementation on the single top vertex `{5, 6, 7}` (0-based `{4, 5, 6}`, index 16). -/
theorem candidate24_twoLocalComp_eq_localComp :
    twoLocalComp candidate24Graph candidate24Part =
      localCompSet candidate24Graph {Sum.inr ⟨16, by decide⟩} := by
  let t16 : Fin 17 := ⟨16, by decide⟩
  change twoLocalComp (bipartiteOfTopList candidate24TopNbrs) (Set.range Sum.inr) =
    localCompSet (bipartiteOfTopList candidate24TopNbrs) {Sum.inr t16}
  have h := bipartiteOfTopList_twoLocalComp_eq_localCompSet candidate24TopNbrs
    ({t16} : Finset (Fin 17)) (by decide)
  simpa [t16] using h

/-- `candidate24Graph` (Figure 4) fails Property 5 (`G ⋆² S = G ⋆¹ {v_{567}}`). -/
theorem candidate24_not_prop5 : ¬ Prop5 candidate24Graph candidate24Part := by
  rw [prop5_iff, not_not]
  refine ⟨{Sum.inr ⟨16, by decide⟩}, ?_, candidate24_twoLocalComp_eq_localComp⟩
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  exact ⟨⟨16, by decide⟩, rfl⟩

/-! ### 3. Concrete verification of Figures 1–2 and Examples 1–2 (`ce27Graph`, `ce28Graph`) -/

/-- `ce27Graph` is bipartite with respect to `ce27Part`. -/
theorem ce27_isBipartite : IsBipartiteOn ce27Graph ce27Part :=
  bipartiteOfTopList_isBipartite ce27TopNbrs

/-- **Example 1 (`main.tex:353-355`, Figure 1 `fig:ce27`)**:
the 21 top vertices of the 27-qubit counterexample form a 2-incident independent set. -/
theorem ce27_isTwoIncident : IsTwoIncident ce27Graph ce27Part :=
  bipartiteOfTopList_isTwoIncident_of_finset ce27TopNbrs (by decide) (by decide)

/-- In `twoLocalComp ce27Graph ce27Part` (Figure 1, right), the 6 bottom vertices form a clique. -/
theorem ce27_twoLocalComp_bottom_clique (b₁ b₂ : Fin 6) (hne : b₁ ≠ b₂) :
    (twoLocalComp ce27Graph ce27Part).Adj (Sum.inl b₁) (Sum.inl b₂) := by
  change (twoLocalComp (bipartiteOfTopList ce27TopNbrs) (Set.range Sum.inr)).Adj
    (Sum.inl b₁) (Sum.inl b₂)
  simp only [twoLocalComp_adj, bipartiteOfTopList_adj_inl_inl, false_iff, not_not]
  refine ⟨fun h ↦ hne (Sum.inl.inj h), ?_⟩
  rw [range_inr_eq_image_univ, bipartiteOfTopList_commonPair_ncard]
  have hmod : ∀ x y : Fin 6, x < y →
      (Finset.univ.filter fun t : Fin 21 ↦ x ∈ ce27TopNbrs t ∧ y ∈ ce27TopNbrs t).card % 4 = 2 :=
    by decide
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmod b₁ b₂ hlt
  · have hcomm : (Finset.univ.filter fun t : Fin 21 ↦ b₁ ∈ ce27TopNbrs t ∧ b₂ ∈ ce27TopNbrs t) =
        Finset.univ.filter fun t : Fin 21 ↦ b₂ ∈ ce27TopNbrs t ∧ b₁ ∈ ce27TopNbrs t := by
      ext t; simp [and_comm]
    rw [hcomm]; exact hmod b₂ b₁ hgt

/-- The two 27-qubit graph states of Figure 1 (`fig:ce27`) are LU-equivalent via 2-local
complementation on `ce27Part`. -/
theorem ce27_luEquiv_twoLocalComp :
    LUEquiv (graphState ce27Graph) (graphState (twoLocalComp ce27Graph ce27Part)) :=
  luEquiv_of_twoLocalComp ce27Graph ce27Part ce27_isTwoIncident

/-- **Example 2 (part 1, `main.tex:387-389`)**: the 27-qubit bipartite graph `ce27Graph` does not
satisfy Property 2 (e.g., top vertex `6` has degree `4`, which is even). -/
theorem ce27_not_props2to4 : ¬ Props2to4 ce27Graph ce27Part := by
  intro hP
  have hodd : Odd (Set.ncard ((bipartiteOfTopList ce27TopNbrs).neighborSet
      (Sum.inr ⟨6, by decide⟩))) :=
    ((props2to4_iff _ _).mp hP).1 (Sum.inr ⟨6, by decide⟩) |>.1
  rw [bipartiteOfTopList_neighborSet_inr_ncard] at hodd
  have h4 : (ce27TopNbrs ⟨6, by decide⟩).card = 4 := by decide
  rw [h4] at hodd
  exact (by decide : ¬ Odd (4 : ℕ)) hodd

/-- Handshaking remark from Example 2 (`main.tex:388`): any finite graph in which every vertex has
odd degree has an even number of vertices. -/
theorem even_card_of_all_odd_deg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hodd : ∀ v : V, Odd (Set.ncard (G.neighborSet v))) :
    Even (Fintype.card V) := by
  classical
  let e := Fintype.equivFin V
  let f : Fin (Fintype.card V) → Fin (Fintype.card V) → ZMod 2 :=
    fun i j ↦ if G.Adj (e.symm i) (e.symm j) then 1 else 0
  have hf_symm : ∀ i j, f i j = f j i := fun i j ↦ by simp [f, G.adj_comm]
  have hf_diag : ∀ i, f i i = 0 := fun i ↦ by simp [f]
  have hrow : ∀ i, ∑ j, f i j = (1 : ZMod 2) := fun i ↦ by
    have hEq : G.neighborSet (e.symm i) =
        e.symm '' ((Finset.univ.filter fun j ↦ G.Adj (e.symm i) (e.symm j)) : Set _) := by
      ext v
      simp only [SimpleGraph.mem_neighborSet, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨e v, by simpa using h, by simp⟩, by rintro ⟨j, hj, rfl⟩; exact hj⟩
    have ho : Odd (Finset.univ.filter fun j ↦ G.Adj (e.symm i) (e.symm j)).card := by
      have h1 := hodd (e.symm i)
      rwa [hEq, Set.ncard_image_of_injective _ e.symm.injective, Set.ncard_coe_finset] at h1
    rcases ho with ⟨m, hm⟩
    have hsum : ∑ j, f i j = ((Finset.univ.filter fun j ↦ G.Adj (e.symm i) (e.symm j)).card :
        ZMod 2) := by
      simp [f, Finset.sum_boole]
    rw [hsum, hm]
    simp [show (2 : ZMod 2) = 0 by decide]
  have hsum_eq_card : (∑ i, ∑ j, f i j) = (Fintype.card V : ZMod 2) := by
    simp [hrow]
  have hsum_zero : (∑ i, ∑ j, f i j) = 0 := by
    have hsplit : ∀ i, (∑ j, f i j) =
        (∑ j ∈ Finset.univ.filter (i < ·), f i j) +
        (∑ j ∈ Finset.univ.filter (· < i), f i j) := fun i ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·)]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (¬ i < ·)) (· < i)]
      have hdiag : (∑ j ∈ (Finset.univ.filter (¬ i < ·)).filter (¬ · < i), f i j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have h1 : ¬ i < j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have h2 : ¬ j < i := (Finset.mem_filter.mp hj).2
        have hij : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        subst hij; exact hf_diag i
      rw [hdiag, add_zero]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      exact fun h ↦ not_lt.mpr (le_of_lt h)
    have hswap : (∑ i, ∑ j ∈ Finset.univ.filter (· < i), f i j) =
        ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hf_symm]
    calc (∑ i, ∑ j, f i j)
        = (∑ i, ∑ j ∈ Finset.univ.filter (i < ·), f i j) +
          (∑ i, ∑ j ∈ Finset.univ.filter (· < i), f i j) := by
          simp_rw [hsplit]; rw [Finset.sum_add_distrib]
      _ = (∑ i, ∑ j ∈ Finset.univ.filter (i < ·), f i j) +
          (∑ i, ∑ j ∈ Finset.univ.filter (i < ·), f i j) := by rw [hswap]
      _ = 0 := (by decide : ∀ s : ZMod 2, s + s = 0) _
  rw [hsum_eq_card] at hsum_zero
  exact ZMod.natCast_eq_zero_iff_even.mp hsum_zero

/-- `ce28Graph` is bipartite with respect to `ce28Part`. -/
theorem ce28_isBipartite : IsBipartiteOn ce28Graph ce28Part :=
  bipartiteOfTopList_isBipartite ce28TopNbrs

/-- **Example 2 (part 2, `main.tex:387-389`, Figure 2 `fig:ce28`)**:
the 28-qubit bipartite graph `ce28Graph` satisfies Properties 2–4. -/
theorem ce28_props2to4 : Props2to4 ce28Graph ce28Part := by
  refine bipartiteOfTopList_props2to4_of_finset ce28TopNbrs ?_ ?_ ?_ ?_ ?_
  · decide
  · decide
  · decide
  · decide
  · exact bipartiteOfTopList_isTwoIncident_of_finset ce28TopNbrs (by decide) (by decide)

/-- In `twoLocalComp ce28Graph ce28Part` (Figure 2, right), the 7 bottom vertices form a clique. -/
theorem ce28_twoLocalComp_bottom_clique (b₁ b₂ : Fin 7) (hne : b₁ ≠ b₂) :
    (twoLocalComp ce28Graph ce28Part).Adj (Sum.inl b₁) (Sum.inl b₂) := by
  change (twoLocalComp (bipartiteOfTopList ce28TopNbrs) (Set.range Sum.inr)).Adj
    (Sum.inl b₁) (Sum.inl b₂)
  simp only [twoLocalComp_adj, bipartiteOfTopList_adj_inl_inl, false_iff, not_not]
  refine ⟨fun h ↦ hne (Sum.inl.inj h), ?_⟩
  rw [range_inr_eq_image_univ, bipartiteOfTopList_commonPair_ncard]
  have hmod : ∀ x y : Fin 7, x < y →
      (Finset.univ.filter fun t : Fin 21 ↦ x ∈ ce28TopNbrs t ∧ y ∈ ce28TopNbrs t).card % 4 = 2 :=
    by decide
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmod b₁ b₂ hlt
  · have hcomm : (Finset.univ.filter fun t : Fin 21 ↦ b₁ ∈ ce28TopNbrs t ∧ b₂ ∈ ce28TopNbrs t) =
        Finset.univ.filter fun t : Fin 21 ↦ b₂ ∈ ce28TopNbrs t ∧ b₁ ∈ ce28TopNbrs t := by
      ext t; simp [and_comm]
    rw [hcomm]; exact hmod b₂ b₁ hgt

/-- The two 28-qubit graph states of Figure 2 (`fig:ce28`) are LU-equivalent via 2-local
complementation on `ce28Part`. -/
theorem ce28_luEquiv_twoLocalComp :
    LUEquiv (graphState ce28Graph) (graphState (twoLocalComp ce28Graph ce28Part)) :=
  luEquiv_of_twoLocalComp ce28Graph ce28Part ((props2to4_iff _ _).mp ce28_props2to4).2.2

/-- Figure 2 caption (`main.tex:544`): deleting one bottom vertex (`Sum.inl 6`) from `ce28Graph`
recovers a graph isomorphic to `ce27Graph` preserving the top-vertex bipartition. -/
theorem ce27_recovered_from_ce28 :
    ∃ e : (Fin 6 ⊕ Fin 21) ≃ {v : Fin 7 ⊕ Fin 21 // v ≠ Sum.inl 6},
      (∀ u v : Fin 6 ⊕ Fin 21,
        (ce28Graph.induce {v | v ≠ Sum.inl 6}).Adj (e u) (e v) ↔ ce27Graph.Adj u v) ∧
      e '' ce27Part = {v : {v : Fin 7 ⊕ Fin 21 // v ≠ Sum.inl 6} | v.1 ∈ ce28Part} := by
  let topPerm : Equiv.Perm (Fin 21) :=
    { toFun := ![0, 1, 3, 6, 10, 15, 2, 4, 5, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20]
      invFun := ![0, 1, 6, 2, 7, 8, 3, 9, 10, 11, 4, 12, 13, 14, 15, 5, 16, 17, 18, 19, 20]
      left_inv := by decide
      right_inv := by decide }
  let e : (Fin 6 ⊕ Fin 21) ≃ {v : Fin 7 ⊕ Fin 21 // v ≠ Sum.inl 6} :=
    { toFun := fun x ↦
        match x with
        | Sum.inl b => ⟨Sum.inl ⟨b.1, by omega⟩, fun h ↦ by
            have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega⟩
        | Sum.inr t => ⟨Sum.inr (topPerm t), by simp⟩
      invFun := fun ⟨x, hx⟩ ↦
        match x with
        | Sum.inl b =>
          Sum.inl ⟨b.1, by
            have hne : b ≠ 6 := fun h ↦ hx (h ▸ rfl)
            have hval : b.1 ≠ 6 := fun h ↦ hne (Fin.ext h)
            omega⟩
        | Sum.inr t => Sum.inr (topPerm.symm t)
      left_inv := fun x ↦ by
        cases x with
        | inl b => rfl
        | inr t => simp
      right_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | inl b => rfl
        | inr t => simp }
  refine ⟨e, ?_, ?_⟩
  · have hmem : ∀ (b : Fin 6) (t : Fin 21),
        (⟨b.1, by omega⟩ : Fin 7) ∈ ce28TopNbrs (topPerm t) ↔ b ∈ ce27TopNbrs t := by decide
    intro u v
    change ((bipartiteOfTopList ce28TopNbrs).induce {v | v ≠ Sum.inl 6}).Adj (e u) (e v) ↔
      (bipartiteOfTopList ce27TopNbrs).Adj u v
    cases u with
    | inl b₁ =>
      cases v with
      | inl b₂ => simp [e]
      | inr t => simpa [e] using hmem b₁ t
    | inr t₁ =>
      cases v with
      | inl b₂ => simpa [e] using hmem b₂ t₁
      | inr t₂ => simp [e]
  · change e '' Set.range Sum.inr =
      {v : {v : Fin 7 ⊕ Fin 21 // v ≠ Sum.inl 6} | v.1 ∈ Set.range Sum.inr}
    ext ⟨x, hx⟩
    cases x with
    | inl b =>
      simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq,
        reduceCtorEq, exists_false, iff_false]
      rintro ⟨_, ⟨t, rfl⟩, h⟩
      exact Sum.inr_ne_inl (congrArg Subtype.val h)
    | inr t =>
      simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq]
      exact ⟨fun _ ↦ ⟨t, rfl⟩,
        fun _ ↦ ⟨Sum.inr (topPerm.symm t), ⟨topPerm.symm t, rfl⟩, by simp [e]⟩⟩

/-! ### 4. Main theorem and corollary (`thm:lulc26`) -/

/-- No bipartite graph on at most 27 vertices satisfies Properties 2–5 (`main.tex:548`). -/
theorem no_bipartite_props2to5_le_27 {V : Type*} [Fintype V]
    (hcard : Fintype.card V ≤ 27) (G : SimpleGraph V) (S : Set V)
    (hBip : IsBipartiteOn G S) (hP24 : Props2to4 G S) :
    ¬ Prop5 G S := by
  classical
  by_cases h0 : Fintype.card V = 0
  · rw [prop5_iff, not_not]
    refine ⟨∅, Set.empty_subset _, ?_⟩
    ext u v
    exact (Fintype.card_eq_zero_iff.mp h0).elim u
  · have hpos : 1 ≤ Fintype.card V := by omega
    have hUT : IsUnitalTriorthogonal (graphMatrixCode G S) :=
      isUnitalTriorthogonal_graphMatrixCode G S hBip hP24
    have htransfer : ∀ {W : Type} [Fintype W] (H : SimpleGraph W) (T : Set W),
        IsBipartiteOn H T → Props2to4 H T → ¬ Prop5 H T →
        TauCeti.IsPermutationEquivalent (graphMatrixCode G S) (graphMatrixCode H T) →
        ¬ Prop5 G S := by
      intro W _ H T hBH hP24H hNotP5H hEquiv hP5G
      obtain ⟨e, he⟩ := TauCeti.isPermutationEquivalent_iff.mp hEquiv
      let Ge : SimpleGraph W :=
        { Adj := fun u v ↦ G.Adj (e.symm u) (e.symm v)
          symm := ⟨fun _ _ h ↦ h.symm⟩
          loopless := ⟨fun u h ↦ G.loopless.irrefl (e.symm u) h⟩ }
      let Se : Set W := e '' S
      have hAdj : ∀ u v : V, Ge.Adj (e u) (e v) ↔ G.Adj u v := fun u v ↦ by simp [Ge]
      have hCode_eq : graphMatrixCode Ge Se = graphMatrixCode H T := by
        rw [← graphMatrixCode_map_equiv G S Ge Se e hAdj rfl]
        exact he
      have hBip_e : IsBipartiteOn Ge Se := by
        have hB := (isBipartiteOn_iff G S).mp hBip
        rw [isBipartiteOn_iff]
        refine ⟨?_, ?_⟩
        · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hadj
          exact hB.1 hu hv (fun h ↦ hne (congrArg e h)) ((hAdj u v).mp hadj)
        · intro u hu v hv hne hadj
          obtain ⟨u', rfl⟩ := e.surjective u
          obtain ⟨v', rfl⟩ := e.surjective v
          exact hB.2 (fun h ↦ hu ⟨u', h, rfl⟩) (fun h ↦ hv ⟨v', h, rfl⟩)
            (fun h ↦ hne (congrArg e h)) ((hAdj u' v').mp hadj)
      have hP24_e : Props2to4 Ge Se := by
        have hP := (props2to4_iff G S).mp hP24
        have h2 := (isTwoIncident_iff G S).mp hP.2.2
        rw [props2to4_iff]
        refine ⟨fun w ↦ ?_, fun u v huv htw ↦ ?_, (isTwoIncident_iff Ge Se).mpr ⟨?_, ?_, ?_⟩⟩
        · obtain ⟨u, rfl⟩ := e.surjective w
          have hEq : e '' G.neighborSet u = Ge.neighborSet (e u) := by
            ext x; obtain ⟨v, rfl⟩ := e.surjective x
            simp only [Set.mem_image, SimpleGraph.mem_neighborSet, hAdj]
            exact ⟨by rintro ⟨y, hy, hy2⟩; exact e.injective hy2 ▸ hy, fun hv ↦ ⟨v, hv, rfl⟩⟩
          rw [← hEq, Set.ncard_image_of_injective _ e.injective]
          exact hP.1 u
        · obtain ⟨u', rfl⟩ := e.surjective u
          obtain ⟨v', rfl⟩ := e.surjective v
          apply hP.2.1 u' v' (fun h ↦ huv (congrArg e h))
          rw [isTwin_iff] at htw ⊢
          ext x
          have hmem : e x ∈ Ge.neighborSet (e u') \ {e v'} ↔
              e x ∈ Ge.neighborSet (e v') \ {e u'} := by rw [htw]
          simpa [hAdj, e.injective.eq_iff] using hmem
        · exact ((isBipartiteOn_iff Ge Se).mp hBip_e).1
        · intro u hu v hv huv
          obtain ⟨u', rfl⟩ := e.surjective u
          obtain ⟨v', rfl⟩ := e.surjective v
          have hEq : e '' {a ∈ S | G.Adj a u' ∧ G.Adj a v'} =
              {a ∈ Se | Ge.Adj a (e u') ∧ Ge.Adj a (e v')} := by
            ext x; obtain ⟨a, rfl⟩ := e.surjective x
            simp only [Set.mem_image, Set.mem_ofPred_eq, Se, hAdj, e.injective.eq_iff,
              exists_eq_right]
          rw [← hEq, Set.ncard_image_of_injective _ e.injective]
          exact h2.2.1 u' (fun h ↦ hu ⟨u', h, rfl⟩) v' (fun h ↦ hv ⟨v', h, rfl⟩)
            (fun h ↦ huv (congrArg e h))
        · intro u hu v hv w hw huv huw hvw
          obtain ⟨u', rfl⟩ := e.surjective u
          obtain ⟨v', rfl⟩ := e.surjective v
          obtain ⟨w', rfl⟩ := e.surjective w
          have hEq : e '' {a ∈ S | G.Adj a u' ∧ G.Adj a v' ∧ G.Adj a w'} =
              {a ∈ Se | Ge.Adj a (e u') ∧ Ge.Adj a (e v') ∧ Ge.Adj a (e w')} := by
            ext x; obtain ⟨a, rfl⟩ := e.surjective x
            simp only [Set.mem_image, Set.mem_ofPred_eq, Se, hAdj, e.injective.eq_iff,
              exists_eq_right]
          rw [← hEq, Set.ncard_image_of_injective _ e.injective]
          exact h2.2.2 u' (fun h ↦ hu ⟨u', h, rfl⟩) v' (fun h ↦ hv ⟨v', h, rfl⟩)
            w' (fun h ↦ hw ⟨w', h, rfl⟩) (fun h ↦ huv (congrArg e h))
            (fun h ↦ huw (congrArg e h)) (fun h ↦ hvw (congrArg e h))
      let Xe : BipartiteTriGraph W := ⟨Ge, Se, hBip_e, hP24_e⟩
      let XH : BipartiteTriGraph W := ⟨H, T, hBH, hP24H⟩
      have hEquiv_W : TauCeti.IsPermutationEquivalent
          (graphMatrixCode Xe.graph Xe.part) (graphMatrixCode XH.graph XH.part) := by
        change TauCeti.IsPermutationEquivalent (graphMatrixCode Ge Se) (graphMatrixCode H T)
        rw [hCode_eq]
      have hRel : PivotPermRel Xe XH :=
        pivotPermRel_of_isPermutationEquivalent_graphMatrixCode Xe XH hEquiv_W
      have hP5_e : Prop5 Ge Se := (prop5_congr e G S Ge Se hAdj rfl).mp hP5G
      exact hNotP5H ((prop5_of_pivotPermRel hRel).mp hP5_e)
    rcases unitalTriorthogonal_classification_le_27 hpos hcard hUT with
      ⟨_, hEquiv16⟩ | ⟨_, hEquiv24⟩
    · exact htransfer candidate16Graph candidate16Part
        candidate16_isBipartite candidate16_props2to4 candidate16_not_prop5 hEquiv16
    · exact htransfer candidate24Graph candidate24Part
        candidate24_isBipartite candidate24_props2to4 candidate24_not_prop5 hEquiv24

/-- **Theorem 1 (`thm:lulc26`, `main.tex:305-307`)**:
LU=LC holds for graph states on up to 26 qubits. -/
theorem thm_lulc26 {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V ≤ 26) (G : SimpleGraph V) :
    LULCHolds G := by
  by_contra hCE
  obtain ⟨m, G', S', hm, hBip, hP24, hP5⟩ := lemma_reduction (by omega) G hCE
  exact no_bipartite_props2to5_le_27 (by simpa using (by omega : m ≤ 27)) G' S' hBip hP24 hP5

/-- **Corollary 1 (`main.tex:311-313`)**:
LU=LC holds for stabilizer states on up to 26 qubits. -/
theorem cor_lulc26_stabilizer {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V ≤ 26) (ψ : QubitHilbert V) :
    LULCHoldsStabilizer ψ := by
  rw [lulcHoldsStabilizer_iff]
  intro hψ φ hφ hLU
  obtain ⟨G₁, hLC₁⟩ := exists_lcEquiv_graphState hψ
  obtain ⟨G₂, hLC₂⟩ := exists_lcEquiv_graphState hφ
  have hLU_G : LUEquiv (graphState G₁) (graphState G₂) :=
    (hLC₁.symm.toLUEquiv.trans hLU).trans hLC₂.toLUEquiv
  have hLC_G : LCEquiv (graphState G₁) (graphState G₂) :=
    (lulcHolds_iff G₁).mp (thm_lulc26 hcard G₁) G₂ hLU_G
  exact (hLC₁.trans hLC_G).trans hLC₂.symm

end Papers.arxiv_2603_25219

end
