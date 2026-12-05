module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Eugenio Orlandelli, "Nested
   Sequents for Horn-Characterizable Quantified Modal Logics with Equality via Reachability
   Rules", arXiv:2604.18403 (v1), https://arxiv.org/abs/2604.18403v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18403.CutEliminationCases

/-!
# Syntactic Cut-Elimination for `NQ°.K(C)`

Formalization of the syntactic cut-elimination theorem (`thm:cut-elim`,
`body-proof-prop2.tex:417-721`) for `NQ°.K(C)` under `DpMode.repaired` (`arXiv:2604.18403v1`,
Section 4.2), proved by lexicographic induction on `(φ.length, h₁ + h₂)` combining Case 1 (`ax`),
Case 2 (non-principal permutation via height-preserving invertibility), and Case 3
(principal-principal reductions using `lem_ps_admiss`, `lem_tc_admiss_of_mem`, `lem_wk_admiss`, and
`lem_shift_admiss_box_child`).

## Main declarations

- `Papers.arxiv_2604_18403.thm_cut_elim_derivable`: height-indexed formulation of cut
  admissibility in `DpMode.repaired`.
- `Papers.arxiv_2604_18403.thm_cut_elim`: syntactic cut-elimination (`thm:cut-elim`) for
  `Provable C .repaired`.
- `Papers.arxiv_2604_18403.cut_admiss_nodeEqv`: `NodeEqv`-indexed wrapper for cut
  admissibility.

## Source correspondence

- `body-proof-prop2.tex:417-721`: `thm_cut_elim_derivable`,
  `thm_cut_elim`, `cut_admiss_nodeEqv`.

## Formalization Notes

None in syntactic cut-elimination itself; Case 3 modal reduction uses the repaired
`lem_shift_admiss_box_child` from `ShiftAndEBR.lean` (Erratum 3a).
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄

section CutEliminationProof

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem cut_aux [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} (len sum : ℕ)
    {h₁ h₂ : ℕ} {G : NestedSequent Name Var Con Rel} {w : Name}
    {φ : Formula Var Con Rel 0}
    (hlen : φ.length ≤ len) (hsum : h₁ + h₂ ≤ sum)
    (hwn : G.WellNamed) (hw : w ∈ G.names)
    (d₁ : Derivable C .repaired h₁ (G.addForm w φ))
    (d₂ : Derivable C .repaired h₂ (G.addForm w φ.neg)) :
    Provable C .repaired G := by
  cases h₁ with
  | zero =>
    cases d₁ with
    | ax _ sg fs ξ _ hv hξ hlit hneg => exact cut_ax_left hwn hv hξ hlit hneg d₂
  | succ h₁' =>
    rcases cut_classify_step hwn hw
      (fun hwn' hw' d'₁ d'₂ ↦
        cut_aux len (h₁' + h₂) hlen (by omega) hwn' hw' d'₁ d'₂) d₁ d₂ with
      p | hp₁
    · exact p
    · cases h₂ with
      | zero =>
        cases d₂ with
        | ax _ sg fs ξ _ hv hξ hlit hneg => exact cut_ax_right hwn hv hξ hlit hneg d₁
      | succ h₂' =>
        have d₁_neg : Derivable C .repaired (h₁' + 1) (G.addForm w φ.neg.neg) := by
          rwa [Formula.neg_neg]
        rcases cut_classify_step hwn hw
          (fun hwn' hw' d'₁ d'₂ ↦
            cut_aux len (h₂' + (h₁' + 1)) (by simpa using hlen) (by omega) hwn' hw' d'₁ d'₂)
          d₂ d₁_neg with
          p | hp₂
        · exact p
        · cases hp₁ with
          | or φ₁ φ₂ d₁_prem =>
            rw [Formula.neg_or] at hp₂
            cases hp₂ with
            | and _ _ d₂L d₂R =>
              refine cut_principal_or_and hwn hw ?_ d₁_prem d₂L d₂R
              intro χ hlt G' w' k₁ k₂ hwn' hw' d'₁ d'₂
              exact cut_aux χ.length (k₁ + k₂) (le_refl _) (le_refl _) hwn' hw' d'₁ d'₂
            | negLit _ hneg => exact absurd hneg (by simp)
          | and φ₁ φ₂ d₁L d₁R =>
            rw [Formula.neg_and] at hp₂
            cases hp₂ with
            | or _ _ d₂_prem =>
              refine cut_principal_and_or hwn hw ?_ d₁L d₁R d₂_prem
              intro χ hlt G' w' k₁ k₂ hwn' hw' d'₁ d'₂
              exact cut_aux χ.length (k₁ + k₂) (le_refl _) (le_refl _) hwn' hw' d'₁ d'₂
            | negLit _ hneg => exact absurd hneg (by simp)
          | ex sg fs t ψ hv ht d₁_prem =>
            rw [Formula.neg_ex] at hp₂
            cases hp₂ with
            | all y _ hy d₂_prem =>
              refine cut_principal_ex_all hwn hw hv ht hy ?_ ?_ d₁_prem
                (by rwa [← Formula.neg_ex]) d₂_prem
              · intro G' w' k₁ k₂ hlt hwn' hw' d'₁ d'₂
                exact cut_aux len (k₁ + k₂) hlen (by omega) hwn' hw' d'₁ d'₂
              · intro χ hlt G' w' k₁ k₂ hwn' hw' d'₁ d'₂
                exact cut_aux χ.length (k₁ + k₂) (le_refl _) (le_refl _) hwn' hw' d'₁ d'₂
            | negLit _ hneg => exact absurd hneg (by simp)
          | all y ψ hy d₁_prem =>
            rw [Formula.neg_all] at hp₂
            cases hp₂ with
            | ex sg fs t _ hv ht d₂_prem =>
              refine cut_principal_all_ex hwn hw hv ht hy ?_ ?_ d₁ d₁_prem d₂_prem
              · intro G' w' k₁ k₂ hlt hwn' hw' d'₁ d'₂
                exact cut_aux len (k₁ + k₂) hlen (by omega) hwn' hw' d'₁ d'₂
              · intro χ hlt G' w' k₁ k₂ hwn' hw' d'₁ d'₂
                exact cut_aux χ.length (k₁ + k₂) (le_refl _) (le_refl _) hwn' hw' d'₁ d'₂
            | negLit _ hneg => exact absurd hneg (by simp)
          | dia u ψ hu hpath d₁_prem =>
            rw [Formula.neg_dia] at hp₂
            cases hp₂ with
            | box u' _ hu' d₂_prem =>
              refine cut_principal_dia_box hwn hw hu hu' hpath ?_ ?_ d₁_prem
                (by rwa [← Formula.neg_dia]) d₂_prem
              · intro G' w' k₁ k₂ hlt hwn' hw' d'₁ d'₂
                exact cut_aux len (k₁ + k₂) hlen (by omega) hwn' hw' d'₁ d'₂
              · intro χ hlt G' w' k₁ k₂ hwn' hw' d'₁ d'₂
                exact cut_aux χ.length (k₁ + k₂) (le_refl _) (le_refl _) hwn' hw' d'₁ d'₂
            | negLit _ hneg => exact absurd hneg (by simp)
          | box u ψ hu d₁_prem =>
            rw [Formula.neg_box] at hp₂
            cases hp₂ with
            | dia u' _ hu' hpath d₂_prem =>
              refine cut_principal_box_dia hwn hw hu' hu hpath ?_ ?_ d₁ d₁_prem d₂_prem
              · intro G' w' k₁ k₂ hlt hwn' hw' d'₁ d'₂
                exact cut_aux len (k₁ + k₂) hlen (by omega) hwn' hw' d'₁ d'₂
              · intro χ hlt G' w' k₁ k₂ hwn' hw' d'₁ d'₂
                exact cut_aux χ.length (k₁ + k₂) (le_refl _) (le_refl _) hwn' hw' d'₁ d'₂
            | negLit _ hneg => exact absurd hneg (by simp)
          | negLit _ hlit =>
            exact False.elim (not_principalForm_neg_of_isNegLiteral hlit hp₂)
termination_by (len, sum)
decreasing_by
  all_goals first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by omega)

public section

/-- **Theorem (`thm:cut-elim`, height-indexed)**: syntactic cut-elimination for `NQ°.K(C)` under
`DpMode.repaired`. -/
theorem thm_cut_elim_derivable [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {h₁ h₂ : ℕ} {G : NestedSequent Name Var Con Rel} {w : Name}
    {φ : Formula Var Con Rel 0}
    (hwn : G.WellNamed) (hw : w ∈ G.names)
    (d₁ : Derivable C .repaired h₁ (G.addForm w φ))
    (d₂ : Derivable C .repaired h₂ (G.addForm w φ.neg)) :
    Provable C .repaired G :=
  cut_aux φ.length (h₁ + h₂) (le_refl _) (le_refl _) hwn hw d₁ d₂

/-- **Theorem (`thm:cut-elim`, `body-proof-prop2.tex:417-721`)**: admissibility of the cut rule in
`NQ°.K(C)` under `DpMode.repaired`. -/
theorem thm_cut_elim [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {G : NestedSequent Name Var Con Rel} {w : Name}
    {φ : Formula Var Con Rel 0}
    (hwn : G.WellNamed) (hw : w ∈ G.names)
    (hp₁ : Provable C .repaired (G.addForm w φ))
    (hp₂ : Provable C .repaired (G.addForm w φ.neg)) :
    Provable C .repaired G := by
  obtain ⟨h₁, d₁⟩ := hp₁
  obtain ⟨h₂, d₂⟩ := hp₂
  exact thm_cut_elim_derivable hwn hw d₁ d₂

/-- `NodeEqv`-indexed wrapper for cut admissibility (`thm:cut-elim`), useful when premises are
presented up to multiset equivalence. -/
theorem cut_admiss_nodeEqv [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {G G₁ G₂ : NestedSequent Name Var Con Rel} {w : Name}
    {φ : Formula Var Con Rel 0}
    (hwn : G.WellNamed) (hw : w ∈ G.names)
    (heqv₁ : NodeEqv G₁ (G.addForm w φ)) (heqv₂ : NodeEqv G₂ (G.addForm w φ.neg))
    (hp₁ : Provable C .repaired G₁) (hp₂ : Provable C .repaired G₂) :
    Provable C .repaired G := by
  obtain ⟨h₁, d₁⟩ := hp₁
  obtain ⟨h₂, d₂⟩ := hp₂
  exact thm_cut_elim_derivable hwn hw (d₁.nodeEqv heqv₁) (d₂.nodeEqv heqv₂)

end

end CutEliminationProof

end Papers.arxiv_2604_18403
