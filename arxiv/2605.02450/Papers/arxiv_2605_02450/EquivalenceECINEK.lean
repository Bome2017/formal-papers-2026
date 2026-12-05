module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Carlos Pereira, Victor
   Barroso-Nascimento, Elaine Pimentel, "Glivenko's theorems from an ecumenical perspective",
   arXiv:2605.02450 (v1), https://arxiv.org/abs/2605.02450v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02450.SystemECI
public import Papers.arxiv_2605_02450.SystemNEK

/-!
# Deductive Equivalence Between ECI and NEK and Classical Universal Quantification

Formalization of Section 5 and Section 6 (Theorem 8, item 2) of
`arXiv:2605.02450v1` ("Glivenko's theorems from an ecumenical perspective"):

- Explicit proof-tree reductions between Barroso-Nascimento's $\mathsf{ECI}$ and Krauss-style
  $\mathsf{NE}_{\mathsf{K}}$ for classical implication elimination
  (`nek_imp_class_elim_via_imp_int`) and classical conjunction introduction/elimination
  (`nek_and_class_int_of_neg_and_int`, `nek_and_class_elim_of_neg_and_int`,
  `eci_and_classical_int_of_neg_bot`, `eci_and_classical_elim_left_of_neg`,
  `eci_and_classical_elim_right_of_neg`).
- Classical universal quantifier elimination into double negation in $\mathsf{ECI}$
  (Theorem 8, item 2: `eci_classical_all_elim_double_neg` and
  `eci_classical_all_elim_double_neg_singleton`).
- Soundness of the reverse translation `NEKFormula.sECI` from $\mathsf{NE}_{\mathsf{K}}$ to
  $\mathsf{ECI}$ (`nekDerives_imp_eciDerives_sECI`).
- Interderivability on $\forall$-free $\mathsf{ECI}$ formulas between `tNEK` and `tECI.toNEKInt` in
  $\mathsf{NE}_{\mathsf{K}}$ and between `φ` and `φ.tNEK.sECI` in $\mathsf{ECI}$.
- Theorem 7 (`eciDerives_iff_nekDerives_tNEK_of_isAllFree`) and its propositional specialization
  (`eciDerives_iff_nekDerives_tNEK_prop`), together with conservative extension of $\mathsf{NI}$ by
  $\forall$-free $\mathsf{NE}_{\mathsf{K}}$ (`nekDerives_toNEKInt_iff_niDerives_of_isAllFree`).

## Main declarations

- `Papers.arxiv_2605_02450.nek_imp_class_elim_via_imp_int`,
  `Papers.arxiv_2605_02450.nek_and_class_int_of_neg_and_int`,
  `Papers.arxiv_2605_02450.nek_and_class_elim_of_neg_and_int`,
  `Papers.arxiv_2605_02450.eci_and_classical_int_of_neg_bot`,
  `Papers.arxiv_2605_02450.eci_and_classical_elim_left_of_neg`,
  `Papers.arxiv_2605_02450.eci_and_classical_elim_right_of_neg`: Section 5 proof-tree reductions.
- `Papers.arxiv_2605_02450.eci_classical_all_elim_double_neg`,
  `Papers.arxiv_2605_02450.eci_classical_all_elim_double_neg_singleton`: Theorem 8, item 2.
- `Papers.arxiv_2605_02450.nekDerives_imp_eciDerives_sECI`: soundness of `NEKFormula.sECI`.
- `Papers.arxiv_2605_02450.eciDerives_iff_nekDerives_tNEK_of_isAllFree`,
  `Papers.arxiv_2605_02450.eciDerives_iff_nekDerives_tNEK_prop`: Theorem 7.
- `Papers.arxiv_2605_02450.nekDerives_toNEKInt_iff_niDerives_of_isAllFree`: conservative
  extension of $\mathsf{NI}$ by $\forall$-free $\mathsf{NE}_{\mathsf{K}}$.

## Source correspondence

- `arXiv:2605.02450v1` Section 5: proof-tree reductions for $\to_c$ and $\land_c$ and Theorem 7.
- `arXiv:2605.02450v1` Section 6: Theorem 8, item 2 (`eci_classical_all_elim_double_neg`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_02450

open FirstOrder Language

universe u v w

/-! ### Structural Context Substitution for `NEKDerives` and `NI` Embedding -/

section StructuralNEK

variable {L : FirstOrder.Language.{u, v}} {α : Type w}

private theorem nekDerives_subst_ctx {n : ℕ} {Γ Δ : Set (NEKFormula L α n)}
    {χ : NEKFormula L α n} (h : NEKDerives Δ χ) (hΓ : ∀ ψ ∈ Δ, NEKDerives Γ ψ) :
    NEKDerives Γ χ := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | imp_int_int _ ih =>
    refine .imp_int_int (ih fun θ hθ ↦ ?_)
    rcases Set.mem_insert_iff.mp hθ with rfl | hm
    exacts [.hyp (Set.mem_insert _ _), (hΓ _ hm).mono (Set.subset_insert _ _)]
  | imp_elim_int _ _ ih₁ ih₂ => exact .imp_elim_int (ih₁ hΓ) (ih₂ hΓ)
  | or_int_left_int φ ψ _ ih => exact .or_int_left_int φ ψ (ih hΓ)
  | or_int_right_int φ ψ _ ih => exact .or_int_right_int φ ψ (ih hΓ)
  | or_elim_int _ _ _ ih₁ ih₂ ih₃ =>
    refine .or_elim_int (ih₁ hΓ) (ih₂ fun θ hθ ↦ ?_) (ih₃ fun θ hθ ↦ ?_) <;>
      · rcases Set.mem_insert_iff.mp hθ with rfl | hm
        exacts [.hyp (Set.mem_insert _ _), (hΓ _ hm).mono (Set.subset_insert _ _)]
  | ex_int_int φ t _ ih => exact .ex_int_int φ t (ih hΓ)
  | ex_elim_int _ _ ih₁ ih₂ =>
    refine .ex_elim_int (ih₁ hΓ) (ih₂ fun θ hθ ↦ ?_)
    rcases Set.mem_insert_iff.mp hθ with rfl | ⟨ψ, hψ, rfl⟩
    exacts [.hyp (Set.mem_insert _ _), (hΓ _ hψ).weakenDerives.mono (Set.subset_insert _ _)]
  | imp_int_class _ ih =>
    refine .imp_int_class (ih fun θ hθ ↦ ?_)
    rcases Set.mem_insert_iff.mp hθ with rfl | hm
    · exact .hyp (Set.mem_insert _ _)
    · rcases Set.mem_insert_iff.mp hm with rfl | hm'
      exacts [.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
        (hΓ _ hm').mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _))]
  | imp_elim_class _ _ _ ih₁ ih₂ ih₃ => exact .imp_elim_class (ih₁ hΓ) (ih₂ hΓ) (ih₃ hΓ)
  | or_int_class _ ih =>
    refine .or_int_class (ih fun θ hθ ↦ ?_)
    rcases Set.mem_insert_iff.mp hθ with rfl | hm
    · exact .hyp (Set.mem_insert _ _)
    · rcases Set.mem_insert_iff.mp hm with rfl | hm'
      exacts [.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
        (hΓ _ hm').mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _))]
  | or_elim_class _ _ _ ih₁ ih₂ ih₃ => exact .or_elim_class (ih₁ hΓ) (ih₂ hΓ) (ih₃ hΓ)
  | ex_int_class _ ih =>
    refine .ex_int_class (ih fun θ hθ ↦ ?_)
    rcases Set.mem_insert_iff.mp hθ with rfl | hm
    exacts [.hyp (Set.mem_insert _ _), (hΓ _ hm).mono (Set.subset_insert _ _)]
  | ex_elim_class _ _ ih₁ ih₂ => exact .ex_elim_class (ih₁ hΓ) (ih₂ hΓ)
  | atom_int_class R ts _ ih =>
    refine .atom_int_class R ts (ih fun θ hθ ↦ ?_)
    rcases Set.mem_insert_iff.mp hθ with rfl | hm
    exacts [.hyp (Set.mem_insert _ _), (hΓ _ hm).mono (Set.subset_insert _ _)]
  | atom_elim_class R ts _ _ ih₁ ih₂ => exact .atom_elim_class R ts (ih₁ hΓ) (ih₂ hΓ)
  | and_int_int _ _ ih₁ ih₂ => exact .and_int_int (ih₁ hΓ) (ih₂ hΓ)
  | and_elim_left_int _ ih => exact .and_elim_left_int (ih hΓ)
  | and_elim_right_int _ ih => exact .and_elim_right_int (ih hΓ)
  | bot_elim φ _ ih => exact .bot_elim φ (ih hΓ)
  | all_int_int _ ih =>
    refine .all_int_int (ih fun θ ⟨ψ, hψ, hEq⟩ ↦ hEq ▸ (hΓ _ hψ).weakenDerives)
  | all_elim_int φ t _ ih => exact .all_elim_int φ t (ih hΓ)
  | and_elim_class_left _ _ ih₁ ih₂ => exact .and_elim_class_left (ih₁ hΓ) (ih₂ hΓ)
  | and_elim_class_right _ _ ih₁ ih₂ => exact .and_elim_class_right (ih₁ hΓ) (ih₂ hΓ)
  | and_int_class _ _ ih₁ ih₂ =>
    refine .and_int_class (ih₁ fun θ hθ ↦ ?_) (ih₂ fun θ hθ ↦ ?_) <;>
      · rcases Set.mem_insert_iff.mp hθ with rfl | hm
        exacts [.hyp (Set.mem_insert _ _), (hΓ _ hm).mono (Set.subset_insert _ _)]
  | all_elim_class φ t _ ih => exact .all_elim_class φ t (ih hΓ)
  | all_int_class _ ih =>
    refine .all_int_class (ih fun θ hθ ↦ ?_)
    rcases Set.mem_insert_iff.mp hθ with rfl | hm
    exacts [.hyp (Set.mem_insert _ _), (hΓ _ hm).mono (Set.subset_insert _ _)]

private theorem image_toNEKInt_weakenLast {n : ℕ} (Γ : Set (NIFormula L α n)) :
    NEKFormula.weakenLast '' (NIFormula.toNEKInt '' Γ) =
      NIFormula.toNEKInt '' (NIFormula.weakenLast '' Γ) := by
  ext χ; simp only [Set.mem_image, exists_exists_and_eq_and]
  exact exists_congr fun ψ ↦ and_congr_right fun _ ↦ by rw [NIFormula.toNEKInt_weakenLast]

/-- Every intuitionistic natural deduction derivation embeds into `NEKDerives` via
`NIFormula.toNEKInt`. -/
theorem niDerives_imp_nekDerives_toNEKInt {n : ℕ} {Γ : Set (NIFormula L α n)}
    {φ : NIFormula L α n} (h : NIDerives Γ φ) :
    NEKDerives (NIFormula.toNEKInt '' Γ) φ.toNEKInt := by
  induction h with
  | hyp hmem => exact .hyp (Set.mem_image_of_mem _ hmem)
  | bot_elim _ ih => exact .bot_elim _ ih
  | and_int _ _ ih₁ ih₂ => exact .and_int_int ih₁ ih₂
  | and_elim_left _ ih => exact .and_elim_left_int ih
  | and_elim_right _ ih => exact .and_elim_right_int ih
  | or_int_left _ ih => exact .or_int_left_int _ _ ih
  | or_int_right _ ih => exact .or_int_right_int _ _ ih
  | or_elim _ _ _ ih₁ ih₂ ih₃ =>
    rw [Set.image_insert_eq] at ih₂ ih₃; exact .or_elim_int ih₁ ih₂ ih₃
  | imp_int _ ih => rw [Set.image_insert_eq] at ih; exact .imp_int_int ih
  | imp_elim _ _ ih₁ ih₂ => exact .imp_elim_int ih₁ ih₂
  | all_int _ ih => rw [← image_toNEKInt_weakenLast] at ih; exact .all_int_int ih
  | all_elim t _ ih => rw [NIFormula.toNEKInt_substLast]; exact .all_elim_int _ t ih
  | ex_int t _ ih => rw [NIFormula.toNEKInt_substLast] at ih; exact .ex_int_int _ t ih
  | ex_elim _ _ ih₁ ih₂ =>
    rw [Set.image_insert_eq, ← image_toNEKInt_weakenLast, NIFormula.toNEKInt_weakenLast] at ih₂
    exact .ex_elim_int ih₁ ih₂

end StructuralNEK

/-! ### Explicit Section 5 Proof-Tree Reductions -/

section Section5Reductions

variable {L : FirstOrder.Language.{u, v}} {α : Type w}

/-- Section 5 (`arXiv:2605.02450v1`, item 3 of `==>`): from `Γ ⊢_NEK φ →_c ψ` and
`Γ ⊢_NEK ¬(φ →_i ψ)`, derive `Γ ⊢_NEK ⊥`. -/
theorem nek_imp_class_elim_via_imp_int {n : ℕ} {Γ : Set (NEKFormula L α n)}
    {φ ψ : NEKFormula L α n}
    (hImpC : NEKDerives Γ (φ.imp .class ψ)) (hNotImpI : NEKDerives Γ (φ.imp .int ψ).neg) :
    NEKDerives Γ .bot := by
  have hImpI : NEKDerives Γ (φ.imp .int ψ) := by
    refine .imp_int_int (.bot_elim ψ ?_)
    have hNegPsi : NEKDerives (insert φ Γ) ψ.neg :=
      .neg_int (.neg_elim
        (hNotImpI.mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
        (.imp_int_int (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
    exact .imp_elim_class (hImpC.mono (Set.subset_insert _ _))
      (.hyp (Set.mem_insert _ _)) hNegPsi
  exact .neg_elim hNotImpI hImpI

/-- Section 5 (`arXiv:2605.02450v1`, item 1 of `==>`): from `Γ, ¬(φ ∧_i ψ) ⊢_NEK ⊥`, derive
`Γ ⊢_NEK φ ∧_c ψ`. -/
theorem nek_and_class_int_of_neg_and_int {n : ℕ} {Γ : Set (NEKFormula L α n)}
    {φ ψ : NEKFormula L α n}
    (h : NEKDerives (insert (φ.and .int ψ).neg Γ) .bot) :
    NEKDerives Γ (φ.and .class ψ) := by
  refine .and_int_class ?_ ?_
  · have hNotAnd : NEKDerives (insert φ.neg Γ) (φ.and .int ψ).neg :=
      .neg_int (.neg_elim
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.and_elim_left_int (.hyp (Set.mem_insert _ _))))
    exact .cut hNotAnd (h.mono (Set.insert_subset_insert (Set.subset_insert _ _)))
  · have hNotAnd : NEKDerives (insert ψ.neg Γ) (φ.and .int ψ).neg :=
      .neg_int (.neg_elim
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.and_elim_right_int (.hyp (Set.mem_insert _ _))))
    exact .cut hNotAnd (h.mono (Set.insert_subset_insert (Set.subset_insert _ _)))

/-- Section 5 (`arXiv:2605.02450v1`, item 2 of `==>`): from `Γ ⊢_NEK φ ∧_c ψ` and
`Γ ⊢_NEK ¬(φ ∧_i ψ)`, derive `Γ ⊢_NEK ⊥`. -/
theorem nek_and_class_elim_of_neg_and_int {n : ℕ} {Γ : Set (NEKFormula L α n)}
    {φ ψ : NEKFormula L α n}
    (hAndC : NEKDerives Γ (φ.and .class ψ)) (hNotAndI : NEKDerives Γ (φ.and .int ψ).neg) :
    NEKDerives Γ .bot := by
  have hNegPsi : NEKDerives Γ ψ.neg := by
    refine .neg_int ?_
    have hNegPhi : NEKDerives (insert ψ Γ) φ.neg :=
      .neg_int (.neg_elim
        (hNotAndI.mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
        (.and_int_int (.hyp (Set.mem_insert _ _))
          (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
    exact .and_elim_class_left (hAndC.mono (Set.subset_insert _ _)) hNegPhi
  exact .and_elim_class_right hAndC hNegPsi

/-- Section 5 (`arXiv:2605.02450v1`, item 1 of `<==`): from `Γ, ¬φ ⊢_ECI ⊥` and
`Γ, ¬ψ ⊢_ECI ⊥`, derive `Γ ⊢_ECI (φ ∧ ψ)^c`. -/
theorem eci_and_classical_int_of_neg_bot {n : ℕ} {Γ : Set (ECIFormula L α n)}
    {φ ψ : ECIFormula L α n}
    (hPhi : ECIDerives (insert φ.neg Γ) .bot) (hPsi : ECIDerives (insert ψ.neg Γ) .bot) :
    ECIDerives Γ (φ.and ψ).classical := by
  refine .class_int ?_
  have hNegPsi : ECIDerives (insert (φ.and ψ).neg Γ) ψ.neg := by
    refine .neg_int ?_
    have hNegPhi : ECIDerives (insert ψ (insert (φ.and ψ).neg Γ)) φ.neg :=
      .neg_int (.neg_elim
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
        (.and_int (.hyp (Set.mem_insert _ _))
          (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
    exact .cut hNegPhi
      (hPhi.mono (Set.insert_subset_insert
        ((Set.subset_insert _ _).trans (Set.subset_insert _ _))))
  exact .cut hNegPsi (hPsi.mono (Set.insert_subset_insert (Set.subset_insert _ _)))

/-- Section 5 (`arXiv:2605.02450v1`, item 2 of `<==`, left projection): from
`Γ ⊢_ECI (φ ∧ ψ)^c` and `Γ ⊢_ECI ¬φ`, derive `Γ ⊢_ECI ⊥`. -/
theorem eci_and_classical_elim_left_of_neg {n : ℕ} {Γ : Set (ECIFormula L α n)}
    {φ ψ : ECIFormula L α n}
    (hAndC : ECIDerives Γ (φ.and ψ).classical) (hNegPhi : ECIDerives Γ φ.neg) :
    ECIDerives Γ .bot :=
  .class_elim hAndC
    (.neg_int (.neg_elim (hNegPhi.mono (Set.subset_insert _ _))
      (.and_elim_left (.hyp (Set.mem_insert _ _)))))

/-- Section 5 (`arXiv:2605.02450v1`, item 2 of `<==`, right projection): from
`Γ ⊢_ECI (φ ∧ ψ)^c` and `Γ ⊢_ECI ¬ψ`, derive `Γ ⊢_ECI ⊥`. -/
theorem eci_and_classical_elim_right_of_neg {n : ℕ} {Γ : Set (ECIFormula L α n)}
    {φ ψ : ECIFormula L α n}
    (hAndC : ECIDerives Γ (φ.and ψ).classical) (hNegPsi : ECIDerives Γ ψ.neg) :
    ECIDerives Γ .bot :=
  .class_elim hAndC
    (.neg_int (.neg_elim (hNegPsi.mono (Set.subset_insert _ _))
      (.and_elim_right (.hyp (Set.mem_insert _ _)))))

end Section5Reductions

/-! ### Classical Universal Quantifier Elimination in `ECI` (Theorem 8, Item 2) -/

section ClassicalAllECI

variable {L : FirstOrder.Language.{u, v}} {α : Type w}

/-- **Theorem 8, item 2** (`arXiv:2605.02450v1` Section 6): if `Γ ⊢_ECI (∀x φ(x))^c`, then
`Γ ⊢_ECI ¬¬φ(t/x)` for every term `t`. -/
theorem eci_classical_all_elim_double_neg {n : ℕ} {Γ : Set (ECIFormula L α n)}
    {φ : ECIFormula L α (n + 1)} (h : ECIDerives Γ (ECIFormula.all φ).classical)
    (t : L.Term (α ⊕ Fin n)) :
    ECIDerives Γ (φ.substLast t).neg.neg :=
  .neg_int (.class_elim (h.mono (Set.subset_insert _ _))
    (.neg_int (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (.all_elim t (.hyp (Set.mem_insert _ _))))))

/-- Singleton-context form of Theorem 8, item 2: `{(∀x φ(x))^c} ⊢_ECI ¬¬φ(t/x)`. -/
theorem eci_classical_all_elim_double_neg_singleton {n : ℕ} (φ : ECIFormula L α (n + 1))
    (t : L.Term (α ⊕ Fin n)) :
    ECIDerives ({(ECIFormula.all φ).classical} : Set (ECIFormula L α n))
      (φ.substLast t).neg.neg :=
  eci_classical_all_elim_double_neg (.hyp (Set.mem_singleton _)) t

end ClassicalAllECI

/-! ### Reverse Translation Soundness `sECI` from `NEK` to `ECI` -/

section ReverseTranslationSECI

variable {L : FirstOrder.Language.{u, v}} {α : Type w}

private theorem image_sECI_weakenLast {n : ℕ} (Δ : Set (NEKFormula L α n)) :
    ECIFormula.weakenLast '' (NEKFormula.sECI '' Δ) =
      NEKFormula.sECI '' (NEKFormula.weakenLast '' Δ) := by
  ext χ; simp only [Set.mem_image, exists_exists_and_eq_and]
  exact exists_congr fun ψ ↦ and_congr_right fun _ ↦ by rw [NEKFormula.sECI_weakenLast]

/-- Soundness of the reverse translation `NEKFormula.sECI` from $\mathsf{NE}_{\mathsf{K}}$ to
$\mathsf{ECI}$ across the full first-order language (mapping `∀_c x φ` to `¬∃x ¬φ`). -/
theorem nekDerives_imp_eciDerives_sECI {n : ℕ} {Δ : Set (NEKFormula L α n)}
    {ψ : NEKFormula L α n} (h : NEKDerives Δ ψ) :
    ECIDerives (NEKFormula.sECI '' Δ) ψ.sECI := by
  induction h with
  | hyp hmem => exact .hyp (Set.mem_image_of_mem _ hmem)
  | imp_int_int _ ih =>
    rw [Set.image_insert_eq] at ih; exact .imp_int ih
  | imp_elim_int _ _ ih₁ ih₂ => exact .imp_elim ih₁ ih₂
  | or_int_left_int _ _ _ ih => exact .or_int_left ih
  | or_int_right_int _ _ _ ih => exact .or_int_right ih
  | or_elim_int _ _ _ ih₁ ih₂ ih₃ =>
    rw [Set.image_insert_eq] at ih₂ ih₃; exact .or_elim ih₁ ih₂ ih₃
  | ex_int_int _ t _ ih =>
    rw [NEKFormula.sECI_substLast] at ih; exact .ex_int t ih
  | ex_elim_int _ _ ih₁ ih₂ =>
    rw [Set.image_insert_eq, ← image_sECI_weakenLast, NEKFormula.sECI_weakenLast] at ih₂
    exact .ex_elim ih₁ ih₂
  | @imp_int_class _ Γ' φ ψ' _ ih =>
    rw [Set.image_insert_eq, Set.image_insert_eq, NEKFormula.sECI_neg, NEKFormula.sECI_bot,
      Set.insert_comm] at ih
    refine .class_int ?_
    have hNegPsi : ECIDerives (insert (φ.sECI.imp ψ'.sECI).neg (NEKFormula.sECI '' Γ'))
        ψ'.sECI.neg :=
      .neg_int (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.imp_int (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
    have hNegPhi : ECIDerives (insert (φ.sECI.imp ψ'.sECI).neg (NEKFormula.sECI '' Γ'))
        φ.sECI.neg :=
      .neg_int (.cut (hNegPsi.mono (Set.subset_insert _ _))
        (ih.mono (Set.insert_subset_insert (Set.insert_subset_insert (Set.subset_insert _ _)))))
    exact .neg_elim (.hyp (Set.mem_insert _ _))
      (.imp_int (.bot_elim (.neg_elim (hNegPhi.mono (Set.subset_insert _ _))
        (.hyp (Set.mem_insert _ _)))))
  | imp_elim_class _ _ _ ih₁ ih₂ ih₃ =>
    rw [NEKFormula.sECI_neg] at ih₃
    refine .class_elim ih₁ (.neg_int ?_)
    exact .neg_elim (ih₃.mono (Set.subset_insert _ _))
      (.imp_elim (.hyp (Set.mem_insert _ _)) (ih₂.mono (Set.subset_insert _ _)))
  | @or_int_class _ Γ' φ ψ' _ ih =>
    rw [Set.image_insert_eq, Set.image_insert_eq, NEKFormula.sECI_neg, NEKFormula.sECI_neg,
      NEKFormula.sECI_bot, Set.insert_comm] at ih
    refine .class_int ?_
    have hNegPhi : ECIDerives (insert (φ.sECI.or ψ'.sECI).neg (NEKFormula.sECI '' Γ'))
        φ.sECI.neg :=
      .neg_int (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.or_int_left (.hyp (Set.mem_insert _ _))))
    have hNegPsi : ECIDerives (insert (φ.sECI.or ψ'.sECI).neg (NEKFormula.sECI '' Γ'))
        ψ'.sECI.neg :=
      .neg_int (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.or_int_right (.hyp (Set.mem_insert _ _))))
    exact .cut hNegPhi (.cut (hNegPsi.mono (Set.subset_insert _ _))
      (ih.mono (Set.insert_subset_insert (Set.insert_subset_insert (Set.subset_insert _ _)))))
  | or_elim_class _ _ _ ih₁ ih₂ ih₃ =>
    rw [NEKFormula.sECI_neg] at ih₂ ih₃
    refine .class_elim ih₁ (.neg_int ?_)
    exact .or_elim (.hyp (Set.mem_insert _ _))
      (.neg_elim (ih₂.mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
        (.hyp (Set.mem_insert _ _)))
      (.neg_elim (ih₃.mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
        (.hyp (Set.mem_insert _ _)))
  | @ex_int_class _ Γ' φ _ ih =>
    rw [Set.image_insert_eq, NEKFormula.sECI_all_int, NEKFormula.sECI_neg,
      NEKFormula.sECI_bot] at ih
    refine .class_int ?_
    have hAllNeg : ECIDerives (insert (ECIFormula.ex φ.sECI).neg (NEKFormula.sECI '' Γ'))
        (.all φ.sECI.neg) := by
      refine .all_int (.neg_int ?_)
      have hExWeak : ECIDerives
          (insert φ.sECI (ECIFormula.weakenLast ''
            insert (ECIFormula.ex φ.sECI).neg (NEKFormula.sECI '' Γ')))
          (ECIFormula.ex φ.sECI.liftLast) := by
        refine .ex_int (&(Fin.last _)) ?_
        rw [ECIFormula.substLast_liftLast_last]
        exact .hyp (Set.mem_insert _ _)
      have hNegExWeak : ECIDerives
          (insert φ.sECI (ECIFormula.weakenLast ''
            insert (ECIFormula.ex φ.sECI).neg (NEKFormula.sECI '' Γ')))
          (ECIFormula.ex φ.sECI.liftLast).neg := by
        rw [← ECIFormula.weakenLast_ex, ← ECIFormula.weakenLast_neg]
        exact .hyp (Set.mem_insert_of_mem _
          (Set.mem_image_of_mem _ (Set.mem_insert _ _)))
      exact .neg_elim hNegExWeak hExWeak
    exact .cut hAllNeg (ih.mono (Set.insert_subset_insert (Set.subset_insert _ _)))
  | @ex_elim_class _ Γ' φ _ _ ih₁ ih₂ =>
    rw [NEKFormula.sECI_all_int, NEKFormula.sECI_neg] at ih₂
    refine .class_elim ih₁ (.neg_int ?_)
    refine .ex_elim (.hyp (Set.mem_insert _ _)) ?_
    rw [ECIFormula.weakenLast_bot]
    have hAllWeak : ECIDerives
        (insert φ.sECI (ECIFormula.weakenLast ''
          insert (ECIFormula.ex φ.sECI) (NEKFormula.sECI '' Γ')))
        (.all φ.sECI.neg.liftLast) := by
      rw [← ECIFormula.weakenLast_all]
      exact (ih₂.weakenDerives.mono
        (Set.image_mono (Set.subset_insert _ _))).mono (Set.subset_insert _ _)
    have hInst := ECIDerives.all_elim (&(Fin.last _)) hAllWeak
    rw [ECIFormula.liftLast_def, ECIFormula.substBound_neg, ← ECIFormula.liftLast_def,
      ECIFormula.substLast_neg, ECIFormula.substLast_liftLast_last] at hInst
    exact .neg_elim hInst (.hyp (Set.mem_insert _ _))
  | atom_int_class _ _ _ ih =>
    rw [Set.image_insert_eq, NEKFormula.sECI_neg, NEKFormula.sECI_atom_int,
      NEKFormula.sECI_bot] at ih
    exact .class_int ih
  | atom_elim_class _ _ _ _ ih₁ ih₂ =>
    rw [NEKFormula.sECI_neg, NEKFormula.sECI_atom_int] at ih₂
    exact .class_elim ih₁ ih₂
  | and_int_int _ _ ih₁ ih₂ => exact .and_int ih₁ ih₂
  | and_elim_left_int _ ih => exact .and_elim_left ih
  | and_elim_right_int _ ih => exact .and_elim_right ih
  | bot_elim _ _ ih => exact .bot_elim ih
  | all_int_int _ ih =>
    rw [← image_sECI_weakenLast] at ih; exact .all_int ih
  | all_elim_int _ t _ ih =>
    rw [NEKFormula.sECI_substLast]; exact .all_elim t ih
  | and_elim_class_left _ _ ih₁ ih₂ =>
    rw [NEKFormula.sECI_neg] at ih₂
    exact eci_and_classical_elim_left_of_neg ih₁ ih₂
  | and_elim_class_right _ _ ih₁ ih₂ =>
    rw [NEKFormula.sECI_neg] at ih₂
    exact eci_and_classical_elim_right_of_neg ih₁ ih₂
  | and_int_class _ _ ih₁ ih₂ =>
    rw [Set.image_insert_eq, NEKFormula.sECI_neg, NEKFormula.sECI_bot] at ih₁ ih₂
    exact eci_and_classical_int_of_neg_bot ih₁ ih₂
  | all_elim_class _ t _ ih =>
    rw [NEKFormula.sECI_neg, NEKFormula.sECI_neg, NEKFormula.sECI_substLast]
    refine .neg_int (.neg_elim (ih.mono (Set.subset_insert _ _)) (.ex_int t ?_))
    rw [ECIFormula.substLast_neg]
    exact .hyp (Set.mem_insert _ _)
  | all_int_class _ ih =>
    rw [Set.image_insert_eq, NEKFormula.sECI_ex_int, NEKFormula.sECI_neg,
      NEKFormula.sECI_bot] at ih
    exact .neg_int ih

end ReverseTranslationSECI

/-! ### Translation Equivalences on `∀`-Free `ECI` Formulas -/

section AllFreeEquivalences

variable {L : FirstOrder.Language.{u, v}} {α : Type w}

private theorem nek_equiv_trans {n : ℕ} {A B C : NEKFormula L α n}
    (h₁ : ∀ Γ, NEKDerives (insert A Γ) B ∧ NEKDerives (insert B Γ) A)
    (h₂ : ∀ Γ, NEKDerives (insert B Γ) C ∧ NEKDerives (insert C Γ) B) :
    ∀ Γ, NEKDerives (insert A Γ) C ∧ NEKDerives (insert C Γ) A := fun Γ ↦
  ⟨.cut (h₁ Γ).1 (h₂ _).1, .cut (h₂ Γ).2 (h₁ _).2⟩

private theorem nek_neg_congr {n : ℕ} {A B : NEKFormula L α n}
    (h : ∀ Γ, NEKDerives (insert A Γ) B ∧ NEKDerives (insert B Γ) A) :
    ∀ Γ, NEKDerives (insert A.neg Γ) B.neg ∧ NEKDerives (insert B.neg Γ) A.neg := fun _ ↦
  ⟨.neg_int (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (h _).2),
   .neg_int (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (h _).1)⟩

private theorem nek_and_int_congr {n : ℕ} {A₁ A₂ B₁ B₂ : NEKFormula L α n}
    (hA : ∀ Γ, NEKDerives (insert A₁ Γ) A₂ ∧ NEKDerives (insert A₂ Γ) A₁)
    (hB : ∀ Γ, NEKDerives (insert B₁ Γ) B₂ ∧ NEKDerives (insert B₂ Γ) B₁) :
    ∀ Γ, NEKDerives (insert (A₁.and .int B₁) Γ) (A₂.and .int B₂) ∧
      NEKDerives (insert (A₂.and .int B₂) Γ) (A₁.and .int B₁) := fun _ ↦
  ⟨.and_int_int (.cut (.and_elim_left_int (.hyp (Set.mem_insert _ _))) (hA _).1)
      (.cut (.and_elim_right_int (.hyp (Set.mem_insert _ _))) (hB _).1),
   .and_int_int (.cut (.and_elim_left_int (.hyp (Set.mem_insert _ _))) (hA _).2)
      (.cut (.and_elim_right_int (.hyp (Set.mem_insert _ _))) (hB _).2)⟩

private theorem nek_or_int_congr {n : ℕ} {A₁ A₂ B₁ B₂ : NEKFormula L α n}
    (hA : ∀ Γ, NEKDerives (insert A₁ Γ) A₂ ∧ NEKDerives (insert A₂ Γ) A₁)
    (hB : ∀ Γ, NEKDerives (insert B₁ Γ) B₂ ∧ NEKDerives (insert B₂ Γ) B₁) :
    ∀ Γ, NEKDerives (insert (A₁.or .int B₁) Γ) (A₂.or .int B₂) ∧
      NEKDerives (insert (A₂.or .int B₂) Γ) (A₁.or .int B₁) := fun _ ↦
  ⟨.or_elim_int (.hyp (Set.mem_insert _ _)) (.or_int_left_int _ _ (hA _).1)
      (.or_int_right_int _ _ (hB _).1),
   .or_elim_int (.hyp (Set.mem_insert _ _)) (.or_int_left_int _ _ (hA _).2)
      (.or_int_right_int _ _ (hB _).2)⟩

private theorem nek_imp_int_congr {n : ℕ} {A₁ A₂ B₁ B₂ : NEKFormula L α n}
    (hA : ∀ Γ, NEKDerives (insert A₁ Γ) A₂ ∧ NEKDerives (insert A₂ Γ) A₁)
    (hB : ∀ Γ, NEKDerives (insert B₁ Γ) B₂ ∧ NEKDerives (insert B₂ Γ) B₁) :
    ∀ Γ, NEKDerives (insert (A₁.imp .int B₁) Γ) (A₂.imp .int B₂) ∧
      NEKDerives (insert (A₂.imp .int B₂) Γ) (A₁.imp .int B₁) := fun _ ↦
  ⟨.imp_int_int (.cut (.imp_elim_int
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (hA _).2) (hB _).1),
   .imp_int_int (.cut (.imp_elim_int
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (hA _).1) (hB _).2)⟩

private theorem nek_ex_int_congr {n : ℕ} {A B : NEKFormula L α (n + 1)}
    (h : ∀ Γ, NEKDerives (insert A Γ) B ∧ NEKDerives (insert B Γ) A) :
    ∀ Γ, NEKDerives (insert (.ex .int A) Γ) (.ex .int B) ∧
      NEKDerives (insert (.ex .int B) Γ) (.ex .int A) := fun _ ↦ by
  refine ⟨.ex_elim_int (.hyp (Set.mem_insert _ _)) ?_,
    .ex_elim_int (.hyp (Set.mem_insert _ _)) ?_⟩
  · rw [NEKFormula.weakenLast_ex]
    refine .ex_int_int _ (&(Fin.last _)) ?_
    rw [NEKFormula.substLast_liftLast_last]; exact (h _).1
  · rw [NEKFormula.weakenLast_ex]
    refine .ex_int_int _ (&(Fin.last _)) ?_
    rw [NEKFormula.substLast_liftLast_last]; exact (h _).2

private theorem nek_atom_class_equiv_double_neg {n l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    ∀ Γ, NEKDerives (insert (NEKFormula.atom .class R ts) Γ)
        (NEKFormula.atom .int R ts).neg.neg ∧
      NEKDerives (insert (NEKFormula.atom .int R ts).neg.neg Γ)
        (NEKFormula.atom .class R ts) := fun _ ↦
  ⟨.neg_int (.atom_elim_class R ts (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (.hyp (Set.mem_insert _ _))),
   .atom_int_class R ts (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (.hyp (Set.mem_insert _ _)))⟩

private theorem nek_and_class_equiv_double_neg {n : ℕ} (X Y : NEKFormula L α n) :
    ∀ Γ, NEKDerives (insert (X.and .class Y) Γ) (X.and .int Y).neg.neg ∧
      NEKDerives (insert (X.and .int Y).neg.neg Γ) (X.and .class Y) := fun _ ↦
  ⟨nek_and_class_double_neg_and_int,
   nek_and_class_int_of_neg_and_int
     (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
       (.hyp (Set.mem_insert _ _)))⟩

private theorem nek_or_class_equiv_double_neg {n : ℕ} (X Y : NEKFormula L α n) :
    ∀ Γ, NEKDerives (insert (X.or .class Y) Γ) (X.or .int Y).neg.neg ∧
      NEKDerives (insert (X.or .int Y).neg.neg Γ) (X.or .class Y) := fun Γ ↦ by
  refine ⟨.neg_int ?_, .or_int_class ?_⟩
  · have hNegX : NEKDerives (insert (X.or .int Y).neg (insert (X.or .class Y) Γ)) X.neg :=
      .neg_int (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.or_int_left_int _ _ (.hyp (Set.mem_insert _ _))))
    have hNegY : NEKDerives (insert (X.or .int Y).neg (insert (X.or .class Y) Γ)) Y.neg :=
      .neg_int (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.or_int_right_int _ _ (.hyp (Set.mem_insert _ _))))
    exact .or_elim_class (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) hNegX hNegY
  · have hNegOr : NEKDerives (insert X.neg (insert Y.neg (insert (X.or .int Y).neg.neg Γ)))
        (X.or .int Y).neg :=
      .neg_int (.or_elim_int (.hyp (Set.mem_insert _ _))
        (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
          (.hyp (Set.mem_insert _ _)))
        (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
          (.hyp (Set.mem_insert _ _))))
    exact .neg_elim (.hyp (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))) hNegOr

private theorem nek_imp_class_equiv_double_neg {n : ℕ} (X Y : NEKFormula L α n) :
    ∀ Γ, NEKDerives (insert (X.imp .class Y) Γ) (X.imp .int Y).neg.neg ∧
      NEKDerives (insert (X.imp .int Y).neg.neg Γ) (X.imp .class Y) := fun Γ ↦ by
  refine ⟨.neg_int (nek_imp_class_elim_via_imp_int
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (.hyp (Set.mem_insert _ _))),
    .imp_int_class ?_⟩
  have hNegImp : NEKDerives (insert X (insert Y.neg (insert (X.imp .int Y).neg.neg Γ)))
      (X.imp .int Y).neg :=
    .neg_int (.neg_elim (.hyp (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      (.imp_elim_int (.hyp (Set.mem_insert _ _))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
  exact .neg_elim (.hyp (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))) hNegImp

private theorem nek_ex_class_equiv_double_neg {n : ℕ} (X : NEKFormula L α (n + 1)) :
    ∀ Γ, NEKDerives (insert (NEKFormula.ex .class X) Γ) (NEKFormula.ex .int X).neg.neg ∧
      NEKDerives (insert (NEKFormula.ex .int X).neg.neg Γ) (NEKFormula.ex .class X) :=
  fun Γ ↦ by
  refine ⟨.neg_int ?_, .ex_int_class ?_⟩
  · have hAllNeg : NEKDerives (insert (NEKFormula.ex .int X).neg
        (insert (NEKFormula.ex .class X) Γ)) (.all .int X.neg) := by
      refine .all_int_int (.neg_int ?_)
      have hExWeak : NEKDerives
          (insert X (NEKFormula.weakenLast ''
            insert (NEKFormula.ex .int X).neg (insert (NEKFormula.ex .class X) Γ)))
          (NEKFormula.ex .int X.liftLast) := by
        refine .ex_int_int _ (&(Fin.last _)) ?_
        rw [NEKFormula.substLast_liftLast_last]; exact .hyp (Set.mem_insert _ _)
      have hNegExWeak : NEKDerives
          (insert X (NEKFormula.weakenLast ''
            insert (NEKFormula.ex .int X).neg (insert (NEKFormula.ex .class X) Γ)))
          (NEKFormula.ex .int X.liftLast).neg := by
        rw [← NEKFormula.weakenLast_ex, ← NEKFormula.weakenLast_neg]
        exact .hyp (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (Set.mem_insert _ _)))
      exact .neg_elim hNegExWeak hExWeak
    exact .ex_elim_class (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) hAllNeg
  · have hNegEx : NEKDerives (insert (.all .int X.neg) (insert (NEKFormula.ex .int X).neg.neg Γ))
        (NEKFormula.ex .int X).neg := by
      refine .neg_int (.ex_elim_int (.hyp (Set.mem_insert _ _)) ?_)
      rw [NEKFormula.weakenLast_bot]
      have hAllWeak : NEKDerives
          (insert X (NEKFormula.weakenLast ''
            insert (NEKFormula.ex .int X)
              (insert (.all .int X.neg) (insert (NEKFormula.ex .int X).neg.neg Γ))))
          (.all .int X.neg.liftLast) := by
        rw [← NEKFormula.weakenLast_all]
        exact .hyp (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      have hInst := NEKDerives.all_elim_int _ (&(Fin.last _)) hAllWeak
      rw [NEKFormula.liftLast_def, NEKFormula.substBound_neg, ← NEKFormula.liftLast_def,
        NEKFormula.substLast_neg, NEKFormula.substLast_liftLast_last] at hInst
      exact .neg_elim hInst (.hyp (Set.mem_insert _ _))
    exact .neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) hNegEx

private theorem nek_tNEK_equiv_toNEKInt_tECI_aux :
    ∀ {n : ℕ} (φ : ECIFormula L α n) (_ : φ.IsAllFree) (Γ : Set (NEKFormula L α n)),
      NEKDerives (insert φ.tNEK Γ) φ.tECI.toNEKInt ∧
        NEKDerives (insert φ.tECI.toNEKInt Γ) φ.tNEK
  | _, .atom _ _, _ => fun _ ↦ ⟨.hyp (Set.mem_insert _ _), .hyp (Set.mem_insert _ _)⟩
  | _, .bot, _ => fun _ ↦ ⟨.hyp (Set.mem_insert _ _), .hyp (Set.mem_insert _ _)⟩
  | _, .and φ ψ, h =>
    nek_and_int_congr (nek_tNEK_equiv_toNEKInt_tECI_aux φ h.1)
      (nek_tNEK_equiv_toNEKInt_tECI_aux ψ h.2)
  | _, .or φ ψ, h =>
    nek_or_int_congr (nek_tNEK_equiv_toNEKInt_tECI_aux φ h.1)
      (nek_tNEK_equiv_toNEKInt_tECI_aux ψ h.2)
  | _, .imp φ ψ, h =>
    nek_imp_int_congr (nek_tNEK_equiv_toNEKInt_tECI_aux φ h.1)
      (nek_tNEK_equiv_toNEKInt_tECI_aux ψ h.2)
  | _, .all _, h => False.elim h
  | _, .ex φ, h =>
    nek_ex_int_congr (nek_tNEK_equiv_toNEKInt_tECI_aux φ h)
  | _, .classical (.atom R ts), _ =>
    nek_atom_class_equiv_double_neg R ts
  | _, .classical .bot, _ => fun _ ↦
    ⟨.bot_elim _ (.hyp (Set.mem_insert _ _)),
     .neg_elim (.hyp (Set.mem_insert _ _)) (.neg_int (.hyp (Set.mem_insert _ _)))⟩
  | _, .classical (.and φ ψ), h =>
    nek_equiv_trans (nek_and_class_equiv_double_neg φ.tNEK ψ.tNEK)
      (nek_neg_congr (nek_neg_congr (nek_and_int_congr
        (nek_tNEK_equiv_toNEKInt_tECI_aux φ h.1)
        (nek_tNEK_equiv_toNEKInt_tECI_aux ψ h.2))))
  | _, .classical (.or φ ψ), h =>
    nek_equiv_trans (nek_or_class_equiv_double_neg φ.tNEK ψ.tNEK)
      (nek_neg_congr (nek_neg_congr (nek_or_int_congr
        (nek_tNEK_equiv_toNEKInt_tECI_aux φ h.1)
        (nek_tNEK_equiv_toNEKInt_tECI_aux ψ h.2))))
  | _, .classical (.imp φ ψ), h =>
    nek_equiv_trans (nek_imp_class_equiv_double_neg φ.tNEK ψ.tNEK)
      (nek_neg_congr (nek_neg_congr (nek_imp_int_congr
        (nek_tNEK_equiv_toNEKInt_tECI_aux φ h.1)
        (nek_tNEK_equiv_toNEKInt_tECI_aux ψ h.2))))
  | _, .classical (.all _), h => False.elim h
  | _, .classical (.ex φ), h =>
    nek_equiv_trans (nek_ex_class_equiv_double_neg φ.tNEK)
      (nek_neg_congr (nek_neg_congr (nek_ex_int_congr
        (nek_tNEK_equiv_toNEKInt_tECI_aux φ h))))
  | _, .classical (.classical φ), h =>
    nek_equiv_trans (nek_tNEK_equiv_toNEKInt_tECI_aux φ.classical h)
      (fun _ ↦ ⟨.double_neg_intro (.hyp (Set.mem_insert _ _)),
        .triple_neg_elim (.hyp (Set.mem_insert _ _))⟩)

/-- For a $\forall$-free `ECIFormula`, `φ.tNEK` derives `φ.tECI.toNEKInt` in
$\mathsf{NE}_{\mathsf{K}}$. -/
theorem nek_tNEK_imp_toNEKInt_tECI_of_isAllFree {n : ℕ} (Γ : Set (NEKFormula L α n))
    {φ : ECIFormula L α n} (h : φ.IsAllFree) :
    NEKDerives (insert φ.tNEK Γ) φ.tECI.toNEKInt :=
  (nek_tNEK_equiv_toNEKInt_tECI_aux φ h Γ).1

/-- For a $\forall$-free `ECIFormula`, `φ.tECI.toNEKInt` derives `φ.tNEK` in
$\mathsf{NE}_{\mathsf{K}}$. -/
theorem nek_toNEKInt_tECI_imp_tNEK_of_isAllFree {n : ℕ} (Γ : Set (NEKFormula L α n))
    {φ : ECIFormula L α n} (h : φ.IsAllFree) :
    NEKDerives (insert φ.tECI.toNEKInt Γ) φ.tNEK :=
  (nek_tNEK_equiv_toNEKInt_tECI_aux φ h Γ).2

/-- Interderivability in $\mathsf{NE}_{\mathsf{K}}$ between `φ.tNEK` and `φ.tECI.toNEKInt` on
$\forall$-free `ECIFormula`s. -/
theorem nekDerives_tNEK_iff_toNEKInt_tECI_of_isAllFree {n : ℕ} {Γ : Set (ECIFormula L α n)}
    {φ : ECIFormula L α n} (hΓ : ∀ ψ ∈ Γ, ψ.IsAllFree) (hφ : φ.IsAllFree) :
    NEKDerives (ECIFormula.tNEK '' Γ) φ.tNEK ↔
      NEKDerives ((fun ψ : ECIFormula L α n ↦ ψ.tECI.toNEKInt) '' Γ) φ.tECI.toNEKInt := by
  constructor
  · intro h
    refine .cut ?_ (nek_tNEK_imp_toNEKInt_tECI_of_isAllFree _ hφ)
    exact nekDerives_subst_ctx h fun θ ⟨ψ, hψ, hEq⟩ ↦
      hEq ▸ .cut (.hyp (Set.mem_image_of_mem _ hψ))
        (nek_toNEKInt_tECI_imp_tNEK_of_isAllFree _ (hΓ ψ hψ))
  · intro h
    refine .cut ?_ (nek_toNEKInt_tECI_imp_tNEK_of_isAllFree _ hφ)
    exact nekDerives_subst_ctx h fun θ ⟨ψ, hψ, hEq⟩ ↦
      hEq ▸ .cut (.hyp (Set.mem_image_of_mem _ hψ))
        (nek_tNEK_imp_toNEKInt_tECI_of_isAllFree _ (hΓ ψ hψ))

private theorem eci_equiv_trans {n : ℕ} {A B C : ECIFormula L α n}
    (h₁ : ∀ Γ, ECIDerives (insert A Γ) B ∧ ECIDerives (insert B Γ) A)
    (h₂ : ∀ Γ, ECIDerives (insert B Γ) C ∧ ECIDerives (insert C Γ) B) :
    ∀ Γ, ECIDerives (insert A Γ) C ∧ ECIDerives (insert C Γ) A := fun Γ ↦
  ⟨.cut (h₁ Γ).1 (h₂ _).1, .cut (h₂ Γ).2 (h₁ _).2⟩

private theorem eci_and_congr {n : ℕ} {A₁ A₂ B₁ B₂ : ECIFormula L α n}
    (hA : ∀ Γ, ECIDerives (insert A₁ Γ) A₂ ∧ ECIDerives (insert A₂ Γ) A₁)
    (hB : ∀ Γ, ECIDerives (insert B₁ Γ) B₂ ∧ ECIDerives (insert B₂ Γ) B₁) :
    ∀ Γ, ECIDerives (insert (A₁.and B₁) Γ) (A₂.and B₂) ∧
      ECIDerives (insert (A₂.and B₂) Γ) (A₁.and B₁) := fun _ ↦
  ⟨.and_int (.cut (.and_elim_left (.hyp (Set.mem_insert _ _))) (hA _).1)
      (.cut (.and_elim_right (.hyp (Set.mem_insert _ _))) (hB _).1),
   .and_int (.cut (.and_elim_left (.hyp (Set.mem_insert _ _))) (hA _).2)
      (.cut (.and_elim_right (.hyp (Set.mem_insert _ _))) (hB _).2)⟩

private theorem eci_or_congr {n : ℕ} {A₁ A₂ B₁ B₂ : ECIFormula L α n}
    (hA : ∀ Γ, ECIDerives (insert A₁ Γ) A₂ ∧ ECIDerives (insert A₂ Γ) A₁)
    (hB : ∀ Γ, ECIDerives (insert B₁ Γ) B₂ ∧ ECIDerives (insert B₂ Γ) B₁) :
    ∀ Γ, ECIDerives (insert (A₁.or B₁) Γ) (A₂.or B₂) ∧
      ECIDerives (insert (A₂.or B₂) Γ) (A₁.or B₁) := fun _ ↦
  ⟨.or_elim (.hyp (Set.mem_insert _ _)) (.or_int_left (hA _).1) (.or_int_right (hB _).1),
   .or_elim (.hyp (Set.mem_insert _ _)) (.or_int_left (hA _).2) (.or_int_right (hB _).2)⟩

private theorem eci_imp_congr {n : ℕ} {A₁ A₂ B₁ B₂ : ECIFormula L α n}
    (hA : ∀ Γ, ECIDerives (insert A₁ Γ) A₂ ∧ ECIDerives (insert A₂ Γ) A₁)
    (hB : ∀ Γ, ECIDerives (insert B₁ Γ) B₂ ∧ ECIDerives (insert B₂ Γ) B₁) :
    ∀ Γ, ECIDerives (insert (A₁.imp B₁) Γ) (A₂.imp B₂) ∧
      ECIDerives (insert (A₂.imp B₂) Γ) (A₁.imp B₁) := fun _ ↦
  ⟨.imp_int (.cut (.imp_elim
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (hA _).2) (hB _).1),
   .imp_int (.cut (.imp_elim
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (hA _).1) (hB _).2)⟩

private theorem eci_ex_congr {n : ℕ} {A B : ECIFormula L α (n + 1)}
    (h : ∀ Γ, ECIDerives (insert A Γ) B ∧ ECIDerives (insert B Γ) A) :
    ∀ Γ, ECIDerives (insert (.ex A) Γ) (.ex B) ∧
      ECIDerives (insert (.ex B) Γ) (.ex A) := fun _ ↦ by
  refine ⟨.ex_elim (.hyp (Set.mem_insert _ _)) ?_, .ex_elim (.hyp (Set.mem_insert _ _)) ?_⟩
  · rw [ECIFormula.weakenLast_ex]
    refine .ex_int (&(Fin.last _)) ?_
    rw [ECIFormula.substLast_liftLast_last]; exact (h _).1
  · rw [ECIFormula.weakenLast_ex]
    refine .ex_int (&(Fin.last _)) ?_
    rw [ECIFormula.substLast_liftLast_last]; exact (h _).2

private theorem eci_classical_congr {n : ℕ} {A B : ECIFormula L α n}
    (h : ∀ Γ, ECIDerives (insert A Γ) B ∧ ECIDerives (insert B Γ) A) :
    ∀ Γ, ECIDerives (insert A.classical Γ) B.classical ∧
      ECIDerives (insert B.classical Γ) A.classical := fun _ ↦
  ⟨.class_int (.class_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (.neg_int (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (h _).1))),
   .class_int (.class_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (.neg_int (.neg_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (h _).2)))⟩

private theorem eci_classical_classical_equiv {n : ℕ} (A : ECIFormula L α n) :
    ∀ Γ, ECIDerives (insert A.classical.classical Γ) A.classical ∧
      ECIDerives (insert A.classical Γ) A.classical.classical := fun _ ↦
  ⟨.class_int (.class_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (.neg_int (.class_elim (.hyp (Set.mem_insert _ _))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))),
   .class_intro_of_derives (.hyp (Set.mem_insert _ _))⟩

private theorem eci_sECI_tNEK_equiv_aux :
    ∀ {n : ℕ} (φ : ECIFormula L α n) (_ : φ.IsAllFree) (Γ : Set (ECIFormula L α n)),
      ECIDerives (insert φ Γ) φ.tNEK.sECI ∧ ECIDerives (insert φ.tNEK.sECI Γ) φ
  | _, .atom _ _, _ => fun _ ↦ ⟨.hyp (Set.mem_insert _ _), .hyp (Set.mem_insert _ _)⟩
  | _, .bot, _ => fun _ ↦ ⟨.hyp (Set.mem_insert _ _), .hyp (Set.mem_insert _ _)⟩
  | _, .and φ ψ, h =>
    eci_and_congr (eci_sECI_tNEK_equiv_aux φ h.1) (eci_sECI_tNEK_equiv_aux ψ h.2)
  | _, .or φ ψ, h =>
    eci_or_congr (eci_sECI_tNEK_equiv_aux φ h.1) (eci_sECI_tNEK_equiv_aux ψ h.2)
  | _, .imp φ ψ, h =>
    eci_imp_congr (eci_sECI_tNEK_equiv_aux φ h.1) (eci_sECI_tNEK_equiv_aux ψ h.2)
  | _, .all _, h => False.elim h
  | _, .ex φ, h =>
    eci_ex_congr (eci_sECI_tNEK_equiv_aux φ h)
  | _, .classical (.atom _ _), _ => fun _ ↦
    ⟨.hyp (Set.mem_insert _ _), .hyp (Set.mem_insert _ _)⟩
  | _, .classical .bot, _ => fun Γ ↦
    ⟨eci_bot_classical_imp_bot Γ, eci_bot_imp_bot_classical Γ⟩
  | _, .classical (.and φ ψ), h =>
    eci_classical_congr
      (eci_and_congr (eci_sECI_tNEK_equiv_aux φ h.1) (eci_sECI_tNEK_equiv_aux ψ h.2))
  | _, .classical (.or φ ψ), h =>
    eci_classical_congr
      (eci_or_congr (eci_sECI_tNEK_equiv_aux φ h.1) (eci_sECI_tNEK_equiv_aux ψ h.2))
  | _, .classical (.imp φ ψ), h =>
    eci_classical_congr
      (eci_imp_congr (eci_sECI_tNEK_equiv_aux φ h.1) (eci_sECI_tNEK_equiv_aux ψ h.2))
  | _, .classical (.all _), h => False.elim h
  | _, .classical (.ex φ), h =>
    eci_classical_congr (eci_ex_congr (eci_sECI_tNEK_equiv_aux φ h))
  | _, .classical (.classical φ), h =>
    eci_equiv_trans (eci_classical_classical_equiv φ) (eci_sECI_tNEK_equiv_aux φ.classical h)

/-- For a $\forall$-free `ECIFormula`, `φ` derives `φ.tNEK.sECI` in $\mathsf{ECI}$. -/
theorem eci_imp_sECI_tNEK_of_isAllFree {n : ℕ} (Γ : Set (ECIFormula L α n))
    {φ : ECIFormula L α n} (h : φ.IsAllFree) :
    ECIDerives (insert φ Γ) φ.tNEK.sECI :=
  (eci_sECI_tNEK_equiv_aux φ h Γ).1

/-- For a $\forall$-free `ECIFormula`, `φ.tNEK.sECI` derives `φ` in $\mathsf{ECI}$. -/
theorem eci_sECI_tNEK_imp_of_isAllFree {n : ℕ} (Γ : Set (ECIFormula L α n))
    {φ : ECIFormula L α n} (h : φ.IsAllFree) :
    ECIDerives (insert φ.tNEK.sECI Γ) φ :=
  (eci_sECI_tNEK_equiv_aux φ h Γ).2

/-- Interderivability in $\mathsf{ECI}$ between `φ` and `φ.tNEK.sECI` on $\forall$-free
`ECIFormula`s. -/
theorem eciDerives_iff_eciDerives_sECI_tNEK_of_isAllFree {n : ℕ} {Γ : Set (ECIFormula L α n)}
    {φ : ECIFormula L α n} (hΓ : ∀ ψ ∈ Γ, ψ.IsAllFree) (hφ : φ.IsAllFree) :
    ECIDerives Γ φ ↔
      ECIDerives ((fun ψ : ECIFormula L α n ↦ ψ.tNEK.sECI) '' Γ) φ.tNEK.sECI := by
  constructor
  · intro h
    refine .cut ?_ (eci_imp_sECI_tNEK_of_isAllFree _ hφ)
    exact h.subst_ctx fun ψ hψ ↦
      .cut (.hyp (Set.mem_image_of_mem _ hψ)) (eci_sECI_tNEK_imp_of_isAllFree _ (hΓ ψ hψ))
  · intro h
    refine .cut ?_ (eci_sECI_tNEK_imp_of_isAllFree Γ hφ)
    exact h.subst_ctx fun θ ⟨ψ, hψ, hEq⟩ ↦
      hEq ▸ .cut (.hyp hψ) (eci_imp_sECI_tNEK_of_isAllFree Γ (hΓ ψ hψ))

end AllFreeEquivalences

/-! ### Deductive Equivalence Between `ECI` and `NEK` (Theorem 7) and Conservative Extension -/

section Theorem7AndConservativeExtension

variable {L : FirstOrder.Language.{u, v}} {α : Type w}

/-- Forward direction of **Theorem 7** (`arXiv:2605.02450v1` Section 5): if `Γ ⊢_ECI φ` with
`Γ, φ` universal-free, then `tNEK[Γ] ⊢_NEK tNEK[φ]`. -/
theorem eciDerives_imp_nekDerives_tNEK_of_isAllFree {n : ℕ} {Γ : Set (ECIFormula L α n)}
    {φ : ECIFormula L α n} (hΓ : ∀ ψ ∈ Γ, ψ.IsAllFree) (hφ : φ.IsAllFree)
    (h : ECIDerives Γ φ) :
    NEKDerives (ECIFormula.tNEK '' Γ) φ.tNEK := by
  have hni : NIDerives (ECIFormula.tECI '' Γ) φ.tECI := eciDerives_imp_niDerives_tECI h
  have hnek : NEKDerives (NIFormula.toNEKInt '' (ECIFormula.tECI '' Γ)) φ.tECI.toNEKInt :=
    niDerives_imp_nekDerives_toNEKInt hni
  have himg : NIFormula.toNEKInt '' (ECIFormula.tECI '' Γ) =
      (fun ψ : ECIFormula L α n ↦ ψ.tECI.toNEKInt) '' Γ := by
    ext χ; simp only [Set.mem_image, exists_exists_and_eq_and]
  rw [himg] at hnek
  exact (nekDerives_tNEK_iff_toNEKInt_tECI_of_isAllFree hΓ hφ).mpr hnek

/-- Backward direction of **Theorem 7** (`arXiv:2605.02450v1` Section 5): if
`tNEK[Γ] ⊢_NEK tNEK[φ]` with `Γ, φ` universal-free, then `Γ ⊢_ECI φ`. -/
theorem nekDerives_tNEK_imp_eciDerives_of_isAllFree {n : ℕ} {Γ : Set (ECIFormula L α n)}
    {φ : ECIFormula L α n} (hΓ : ∀ ψ ∈ Γ, ψ.IsAllFree) (hφ : φ.IsAllFree)
    (h : NEKDerives (ECIFormula.tNEK '' Γ) φ.tNEK) :
    ECIDerives Γ φ := by
  have heci : ECIDerives (NEKFormula.sECI '' (ECIFormula.tNEK '' Γ)) φ.tNEK.sECI :=
    nekDerives_imp_eciDerives_sECI h
  have himg : NEKFormula.sECI '' (ECIFormula.tNEK '' Γ) =
      (fun ψ : ECIFormula L α n ↦ ψ.tNEK.sECI) '' Γ := by
    ext χ; simp only [Set.mem_image, exists_exists_and_eq_and]
  rw [himg] at heci
  exact (eciDerives_iff_eciDerives_sECI_tNEK_of_isAllFree hΓ hφ).mpr heci

/-- **Theorem 7** (`arXiv:2605.02450v1` Section 5): on the $\forall$-free fragment, derivability in
$\mathsf{ECI}$ is equivalent to derivability in $\mathsf{NE}_{\mathsf{K}}$ under
`ECIFormula.tNEK`. -/
theorem eciDerives_iff_nekDerives_tNEK_of_isAllFree {n : ℕ} {Γ : Set (ECIFormula L α n)}
    {φ : ECIFormula L α n} (hΓ : ∀ ψ ∈ Γ, ψ.IsAllFree) (hφ : φ.IsAllFree) :
    ECIDerives Γ φ ↔ NEKDerives (ECIFormula.tNEK '' Γ) φ.tNEK :=
  ⟨eciDerives_imp_nekDerives_tNEK_of_isAllFree hΓ hφ,
   nekDerives_tNEK_imp_eciDerives_of_isAllFree hΓ hφ⟩

/-- Propositional specialization (`Language.empty` at `n = 0`) of **Theorem 7**
(`arXiv:2605.02450v1` Section 5). -/
theorem eciDerives_iff_nekDerives_tNEK_prop
    {Γ : Set (ECIFormula FirstOrder.Language.empty α 0)}
    {φ : ECIFormula FirstOrder.Language.empty α 0}
    (hΓ : ∀ ψ ∈ Γ, ψ.IsAllFree) (hφ : φ.IsAllFree) :
    ECIDerives Γ φ ↔ NEKDerives (ECIFormula.tNEK '' Γ) φ.tNEK :=
  eciDerives_iff_nekDerives_tNEK_of_isAllFree hΓ hφ

private theorem tNEK_toECI_eq_toNEKInt {n : ℕ} (φ : NIFormula L α n) :
    φ.toECI.tNEK = φ.toNEKInt := by
  induction φ with
  | atom | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]

private theorem isAllFree_toECI {n : ℕ} (φ : NIFormula L α n) :
    φ.toECI.IsAllFree ↔ φ.IsAllFree := by
  induction φ with
  | atom | bot | all => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ex _ ih => simp [ih]

/-- Conservative extension of $\mathsf{NI}$ by $\forall$-free $\mathsf{NE}_{\mathsf{K}}$: on
$\forall$-free first-order formulas, `NEKDerives` over intuitionistic operators coincides with
`NIDerives`. -/
theorem nekDerives_toNEKInt_iff_niDerives_of_isAllFree {n : ℕ} {Γ : Set (NIFormula L α n)}
    {φ : NIFormula L α n} (hΓ : ∀ ψ ∈ Γ, ψ.IsAllFree) (hφ : φ.IsAllFree) :
    NEKDerives (NIFormula.toNEKInt '' Γ) φ.toNEKInt ↔ NIDerives Γ φ := by
  have hΓ' : ∀ χ ∈ NIFormula.toECI '' Γ, χ.IsAllFree := by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact (isAllFree_toECI ψ).mpr (hΓ ψ hψ)
  have hφ' : φ.toECI.IsAllFree := (isAllFree_toECI φ).mpr hφ
  have himg : NIFormula.toNEKInt '' Γ = ECIFormula.tNEK '' (NIFormula.toECI '' Γ) := by
    ext χ
    simp only [Set.mem_image, exists_exists_and_eq_and]
    exact exists_congr fun ψ ↦ and_congr_right fun _ ↦ by rw [tNEK_toECI_eq_toNEKInt]
  rw [himg, ← tNEK_toECI_eq_toNEKInt, ← eciDerives_iff_nekDerives_tNEK_of_isAllFree hΓ' hφ',
    eciDerives_toECI_iff_niDerives]

end Theorem7AndConservativeExtension

end Papers.arxiv_2605_02450
