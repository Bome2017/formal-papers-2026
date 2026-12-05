module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Enrique Lincovil Curivil, Alexandre
   Galvão Patriota, "Birnbaum's principles in Venn diagrams: Extended version with Lean
   verification", arXiv:2609.26776, https://arxiv.org/abs/2609.26776. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26776.Separations

/-!
# Procedure-Level Birnbaum Theorems and Corollaries

Formalizes the procedure-level formulation of Birnbaum's theorem (`Theorem BT1`) and its
pointwise propagation corollaries (`Corollary BT2` and `Corollary BT3`) over finite effective
coded statistical models (`arXiv:2609.26776`, Section 3 and Appendix A).

## Main declarations

- `Papers.arxiv_2609_26776.bt1_preservesClass_relL_eq_relC`: `G_L^(α) = G_C^(α)`.
- `Papers.arxiv_2609_26776.bt1_preservesClass_relL_subset_relS`: `G_L^(α) ⊆ G_S^(α)`.
- `Papers.arxiv_2609_26776.bt1_preservesClass_relL_ssubset_relS_iff`: strict inclusion
  `G_L^(α) ⊂ G_S^(α)` iff `Nontrivial Θ ∧ Nonempty α`.
- `Papers.arxiv_2609_26776.bt1_preservesClass_relL_eq_inter`: `G_L^(α) = G_C^(α) ∩ G_S^(α)`.
- `Papers.arxiv_2609_26776.birnbaum_BT1`: combined statement of parts (a), (b), and (c).
- `Papers.arxiv_2609_26776.corollary_BT2`: any `C`-preserving procedure agrees on every
  pair in `L \ C`.
- `Papers.arxiv_2609_26776.corollary_BT3`: any procedure jointly preserving `S` and `C`
  agrees on every pair in `L \ (S ∪ C)`.

## Source correspondence

- `\label{BT1}`: `bt1_preservesClass_relL_eq_relC`, `bt1_preservesClass_relL_subset_relS`,
  `bt1_preservesClass_relL_ssubset_relS_iff`, `bt1_preservesClass_relL_eq_inter`,
  `birnbaum_BT1`.
- `\label{BT2}`: `corollary_BT2`.
- `\label{BT3}`: `corollary_BT3`.
-/

@[expose] public section

namespace Papers.arxiv_2609_26776

universe u v w

section MainTheorems

variable {Θ : Type w} [Fintype Θ] [Nonempty Θ]

/-- Theorem `BT1`(a): The class of likelihood-preserving procedures coincides with the class of
conditionality-preserving procedures: `G_L^(α) = G_C^(α)`. -/
theorem bt1_preservesClass_relL_eq_relC (α : Type v) :
    preservesClass (relL.{u, w} (Θ := Θ)) α =
      preservesClass (relC.{u, w} (Θ := Θ)) α := by
  rw [← preservesClass_eqvGen_eq (relC.{u, w} (Θ := Θ)) α, eqvGen_relC_eq_relL]

/-- Theorem `BT1`(b), inclusion: Every likelihood-preserving procedure preserves sufficiency:
`G_L^(α) ⊆ G_S^(α)`. -/
theorem bt1_preservesClass_relL_subset_relS (α : Type v) :
    preservesClass (relL.{u, w} (Θ := Θ)) α ⊆
      preservesClass (relS.{u, w} (Θ := Θ)) α :=
  preservesClass_antitone (fun _ _ ↦ relS_subset_relL) α

/-- Theorem `BT1`(b), strictness criterion: `G_L^(α) ⊂ G_S^(α)` holds strictly iff `|Θ| ≥ 2`
(`Nontrivial Θ`) and `α` is nonempty (`Nonempty α`). -/
theorem bt1_preservesClass_relL_ssubset_relS_iff (α : Type v) :
    (preservesClass (relL.{u, w} (Θ := Θ)) α ⊂
      preservesClass (relS.{u, w} (Θ := Θ)) α) ↔
      (Nontrivial Θ ∧ Nonempty α) := by
  constructor
  · intro hss
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hsub : Subsingleton Θ := not_nontrivial_iff_subsingleton.mp hnot
      have hEq : (relS.{u, w} (Θ := Θ)) = (relL.{u, w} (Θ := Θ)) :=
        @relS_eq_relL_of_subsingleton.{u, w} Θ _ _ hsub
      exact hss.ne (congrArg (fun D ↦ preservesClass D α) hEq.symm)
    · by_contra hnot
      have hemp : IsEmpty α := not_nonempty_iff.mp hnot
      have huniq : ∀ Ev : Procedure (InferenceBase.{u, w} Θ) α, Ev = ∅ := fun Ev ↦ by
        ext ⟨_, a⟩
        exact hemp.elim a
      have hEq : preservesClass (relL.{u, w} (Θ := Θ)) α =
          preservesClass (relS.{u, w} (Θ := Θ)) α := by
        ext Ev
        rw [huniq Ev]
        simp only [mem_preservesClass_iff, preservesRel_iff]
        exact ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
      exact hss.ne hEq
  · rintro ⟨hnt, ⟨a₀⟩⟩
    obtain ⟨I₁, I₂, hL, hnotS, _⟩ :=
      @exists_relL_not_relS_not_relC_of_nontrivial.{u, w} Θ _ _ hnt
    exact @preservesClass_ssubset_of_ssubset (InferenceBase.{u, w} Θ) α ⟨a₀⟩
      (relS.{u, w} (Θ := Θ)) (relL.{u, w} (Θ := Θ))
      equivalence_relS (fun _ _ ↦ relS_subset_relL) ⟨I₁, I₂, hL, hnotS⟩

/-- Theorem `BT1`(c): Likelihood preservation coincides with the joint preservation of
conditionality and sufficiency: `G_L^(α) = G_C^(α) ∩ G_S^(α)`. -/
theorem bt1_preservesClass_relL_eq_inter (α : Type v) :
    preservesClass (relL.{u, w} (Θ := Θ)) α =
      preservesClass (relC.{u, w} (Θ := Θ)) α ∩
        preservesClass (relS.{u, w} (Θ := Θ)) α := by
  rw [← preservesClass_union, ← preservesClass_eqvGen_eq
    (fun I₁ I₂ : InferenceBase.{u, w} Θ ↦ relC I₁ I₂ ∨ relS I₁ I₂) α,
    eqvGen_relC_or_relS_eq_relL]

/-- Combined statement of Theorem `BT1` (parts (a), (b), and (c)). -/
theorem birnbaum_BT1 (α : Type v) :
    preservesClass (relL.{u, w} (Θ := Θ)) α =
        preservesClass (relC.{u, w} (Θ := Θ)) α ∧
      preservesClass (relL.{u, w} (Θ := Θ)) α ⊆
        preservesClass (relS.{u, w} (Θ := Θ)) α ∧
      ((preservesClass (relL.{u, w} (Θ := Θ)) α ⊂
          preservesClass (relS.{u, w} (Θ := Θ)) α) ↔
        (Nontrivial Θ ∧ Nonempty α)) ∧
      preservesClass (relL.{u, w} (Θ := Θ)) α =
        preservesClass (relC.{u, w} (Θ := Θ)) α ∩
          preservesClass (relS.{u, w} (Θ := Θ)) α :=
  ⟨bt1_preservesClass_relL_eq_relC α,
   bt1_preservesClass_relL_subset_relS α,
   bt1_preservesClass_relL_ssubset_relS_iff α,
   bt1_preservesClass_relL_eq_inter α⟩

/-- Corollary `BT2`: Any conditionality-preserving procedure `Ev ∈ G_C^(α)` assigns equal
output sets `Ev(I₁) = Ev(I₂)` for every pair `(I₁, I₂) ∈ L \ C`. -/
theorem corollary_BT2 {α : Type v} {Ev : Procedure (InferenceBase.{u, w} Θ) α}
    (hC : Ev ∈ preservesClass (relC.{u, w} (Θ := Θ)) α)
    {I₁ I₂ : InferenceBase.{u, w} Θ} (hLC : relL I₁ I₂ ∧ ¬ relC I₁ I₂) :
    outputSet Ev I₁ = outputSet Ev I₂ := by
  have hLmem : Ev ∈ preservesClass (relL.{u, w} (Θ := Θ)) α := by
    rw [bt1_preservesClass_relL_eq_relC]
    exact hC
  exact ((mem_preservesClass_iff _ _).mp hLmem) hLC.1

/-- Corollary `BT3`: Any procedure jointly preserving sufficiency and conditionality,
`Ev ∈ G_S^(α) ∩ G_C^(α)`, assigns equal output sets `Ev(I₁) = Ev(I₂)` for every pair
`(I₁, I₂) ∈ L \ (S ∪ C)`. -/
theorem corollary_BT3 {α : Type v} {Ev : Procedure (InferenceBase.{u, w} Θ) α}
    (hSC : Ev ∈ preservesClass (relS.{u, w} (Θ := Θ)) α ∩
      preservesClass (relC.{u, w} (Θ := Θ)) α)
    {I₁ I₂ : InferenceBase.{u, w} Θ}
    (hLSC : relL I₁ I₂ ∧ ¬ (relS I₁ I₂ ∨ relC I₁ I₂)) :
    outputSet Ev I₁ = outputSet Ev I₂ := by
  have hLmem : Ev ∈ preservesClass (relL.{u, w} (Θ := Θ)) α := by
    rw [bt1_preservesClass_relL_eq_inter]
    exact ⟨hSC.2, hSC.1⟩
  exact ((mem_preservesClass_iff _ _).mp hLmem) hLSC.1

end MainTheorems

end Papers.arxiv_2609_26776
