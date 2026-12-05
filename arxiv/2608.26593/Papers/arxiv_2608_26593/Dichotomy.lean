module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soura Sena Das, Sagnik Sen, "On identifying
   codes on oriented graphs", arXiv:2608.26593 (v1), https://arxiv.org/abs/2608.26593v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26593.ConsequenceFamilies
public import Papers.arxiv_2608_26593.PolyTimeDeciders

/-!
# Complete Complexity Dichotomy for $\mathcal{F}_d$-\textsc{Id-Code}

This module formalizes the complete computational complexity dichotomy (Theorem 1.2 of Soura Sena
Das and Sagnik Sen, *"On identifying codes on oriented graphs"*, `arXiv:2608.26593v1`, Section 1,
lines 213--215; proof in Section 2, line 684) under standard Lean axioms: for every integer
$d \ge 0$, the $\mathcal{F}_d$-\textsc{Id-Code} problem (`regularIdCodeLanguage d`) belongs to
$\mathrm{P}$ (`Computability.InP encodeIdCodeInstance`) if $d \le 1$, and is $\mathrm{NP}$-complete
(`Computability.IsNPComplete encodeIdCodeInstance`) if $d \ge 2$.

## Main declarations

- `regularIdCodeLanguage_inP_of_le_one`: polynomial-time solvability for $d \le 1$ ($d = 0$ and
  Theorem 2.1 for $d = 1$).
- `regularIdCodeLanguage_dichotomy`: complete complexity dichotomy (`d ≤ 1 → InP` and
  `2 ≤ d → IsNPComplete`) for `regularIdCodeLanguage d`.
- `exists_mem_and_not_mem_regularIdCodeLanguage`: non-vacuity for every $d \ge 0$ (both a
  yes-instance and a no-instance with $d$-regular code-induced subgraph $G[C]$ exist).

## Source correspondence

- `IsIDCode_v5__1_.tex`:
  - Section 1 (`\label{thm main}`, lines 213--215) and Section 2 (line 684): Theorem 1.2 complete
    complexity dichotomy for $\mathcal{F}_d$-\textsc{Id-Code} ($d \ge 0$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_26593

open Computability

/-- **Tractable regime ($d \le 1$)**: For every integer $d \le 1$, $\mathcal{F}_d$-\textsc{Id-Code}
(`regularIdCodeLanguage d`) is solvable in deterministic polynomial time
(`InP encodeIdCodeInstance`). -/
theorem regularIdCodeLanguage_inP_of_le_one {d : ℕ} (hd : d ≤ 1) :
    InP encodeIdCodeInstance (regularIdCodeLanguage d) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · exact regularIdCodeLanguage_zero_inP
  · exact regularIdCodeLanguage_one_inP

/-- **Complete Complexity Dichotomy for $\mathcal{F}_d$-\textsc{Id-Code}**:
Let $\mathcal{F}_d$ be the family of all $d$-regular simple graphs, for $d \ge 0$. Then
$\mathcal{F}_d$-\textsc{Id-Code} (`regularIdCodeLanguage d`) is polynomial-time solvable
(`InP encodeIdCodeInstance`) if $d \le 1$ and is $\mathrm{NP}$-complete
(`IsNPComplete encodeIdCodeInstance`) if $d \ge 2$. -/
theorem regularIdCodeLanguage_dichotomy (d : ℕ) :
    (d ≤ 1 → InP encodeIdCodeInstance (regularIdCodeLanguage d)) ∧
      (2 ≤ d → IsNPComplete encodeIdCodeInstance (regularIdCodeLanguage d)) :=
  ⟨regularIdCodeLanguage_inP_of_le_one, regularIdCodeLanguage_isNPComplete_of_two_le⟩

/-- Non-vacuity of `regularIdCodeLanguage d` for every $d \ge 0$: there exist both a yes-instance
`I₁` and a no-instance `I₂` whose code-induced subgraphs are $d$-regular. -/
theorem exists_mem_and_not_mem_regularIdCodeLanguage (d : ℕ) :
    ∃ I₁ I₂ : IdCodeInstance,
      IsCode I₁.codeSet ∧ IsCode I₂.codeSet ∧
        I₁.IsCodeRegularOfDegree d ∧ I₂.IsCodeRegularOfDegree d ∧
        I₁ ∈ regularIdCodeLanguage d ∧ I₂ ∉ regularIdCodeLanguage d := by
  classical
  by_cases hd : d ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
    · exact exists_mem_and_not_mem_regularIdCodeLanguage_zero
    · let I₁ : IdCodeInstance := ⟨2, ⊤, {0, 1}⟩
      let I₂ : IdCodeInstance := ⟨4, ⊤, {0, 1}⟩
      have hreg₁ : I₁.IsCodeRegularOfDegree 1 := by
        rw [isCodeRegularOfDegree_iff_forall_codeDegree]
        intro u _; rw [IdCodeInstance.codeDegree_def]
        fin_cases u <;> simp only [I₁, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          decide_eq_true_eq] <;> decide
      have hreg₂ : I₂.IsCodeRegularOfDegree 1 := by
        rw [isCodeRegularOfDegree_iff_forall_codeDegree]
        intro u hu; simp only [I₂, Finset.mem_insert, Finset.mem_singleton] at hu
        rw [IdCodeInstance.codeDegree_def]
        rcases hu with rfl | rfl <;> simp only [I₂, Fin.isValue, decide_eq_true_eq] <;> decide
      have hc₁ : IsCode I₁.codeSet := by
        rw [IdCodeInstance.isCode_codeSet_iff]; dsimp only [I₁]; exact ⟨0, by simp⟩
      have hc₂ : IsCode I₂.codeSet := by
        rw [IdCodeInstance.isCode_codeSet_iff]; dsimp only [I₂]; exact ⟨0, by simp⟩
      refine ⟨I₁, I₂, hc₁, hc₂, hreg₁, hreg₂, ⟨hc₁, hreg₁, ?_⟩, fun h ↦ ?_⟩
      · rw [IdCodeInstance.isOrientedIdCode_iff]
        let D₁ : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
        have hOr₁ : D₁.IsOrientationOf I₁.graph :=
          Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse.mpr
            ⟨by ext u v; fin_cases u <;> fin_cases v <;> simp [D₁],
             by ext u v; fin_cases u <;> fin_cases v <;> simp [D₁, I₁]⟩
        refine ⟨D₁, hOr₁, fun u ↦ ?_, fun u₁ u₂ hdiff ↦ ?_⟩
        · fin_cases u
          · exact ⟨0, by simp [D₁, I₁, IdCodeInstance.codeSet_def]⟩
          · exact ⟨1, by simp [D₁, I₁, IdCodeInstance.codeSet_def]⟩
        · fin_cases u₁ <;> fin_cases u₂
          · rfl
          · exfalso
            dsimp only at hdiff
            have hmem : (0 : Fin 2) ∈ orientedIdentifier D₁ I₁.codeSet ⟨1, by decide⟩ := by
              rw [← hdiff]; simp [D₁, I₁, IdCodeInstance.codeSet_def]
            simp [D₁] at hmem
          · exfalso
            dsimp only at hdiff
            have hmem : (0 : Fin 2) ∈ orientedIdentifier D₁ I₁.codeSet ⟨1, by decide⟩ := by
              rw [hdiff]; simp [D₁, I₁, IdCodeInstance.codeSet_def]
            simp [D₁] at hmem
          · rfl
      · obtain ⟨D, _, hne, hinj⟩ := (IdCodeInstance.isOrientedIdCode_iff).mp h.2.2
        let f : Fin 4 → Finset (Fin 4) := fun u ↦ (orientedIdentifier D I₂.codeSet u).toFinset
        have hmaps : Set.MapsTo f (Finset.univ : Finset (Fin 4))
            (({0, 1} : Finset (Fin 4)).powerset.erase ∅) := by
          intro u _
          rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_powerset]
          refine ⟨Finset.nonempty_iff_ne_empty.mp ?_, fun c hc ↦ ?_⟩
          · obtain ⟨c, hc⟩ := hne u
            exact ⟨c, Set.mem_toFinset.mpr hc⟩
          · exact orientedIdentifier_subset_code D I₂.codeSet u (Set.mem_toFinset.mp hc)
        have hle := Finset.card_le_card_of_injOn f hmaps fun a _ b _ hab ↦
          hinj (Set.toFinset_inj.mp hab)
        simp at hle
  · exact exists_mem_and_not_mem_regularIdCodeLanguage_of_two_le (by omega)

end Papers.arxiv_2608_26593
