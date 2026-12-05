module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Gorbunov, Mikhail Rybakov, "Semantics
   for the minimal well-determined logic", arXiv:2607.15664, https://arxiv.org/abs/2607.15664v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_15664/README.md.
-/

public import Papers.arxiv_2607_15664.Axiomatization

/-!
# Recursive Decision Procedure and Decidability of $\mathbf{W}$

Formalization of the first half of Section 8 (`sec:7`, Algorithm `alg:W`, Equation `eq:W:IsWT`,
and Theorem `th:W:decidability`) of Gorbunov and Rybakov, *Semantics for the minimal
well-determined logic* (`arXiv:2607.15664`, CC0 1.0):

- Computable elementary-conjunct enumeration `WFormula.elemConjList` and syntactic size bounds
  `WFormula.size_le_of_mem_elemConjList` and `WFormula.size_le_of_mem_elemConj`.
- Recursive decision procedure `isWTautology` (`alg:W`) testing membership in `logicW`.
- Soundness and completeness `mem_logicW_iff_isWTautology` (`eq:W:IsWT`) and the computable
  `Decidable` instance `instDecidableMemLogicW` (`th:W:decidability`).

## Main declarations

- `Papers.arxiv_2607_15664.WFormula.elemConjList`,
  `Papers.arxiv_2607_15664.WFormula.size_le_of_mem_elemConj`
- `Papers.arxiv_2607_15664.isWTautology`,
  `Papers.arxiv_2607_15664.mem_logicW_iff_isWTautology`,
  `Papers.arxiv_2607_15664.instDecidableMemLogicW`

## Source correspondence

- `main-v9-eng-arXiv.tex` (`sec:7`, `alg:W`, `eq:W:IsWT`,
  `th:W:decidability`): `WFormula.elemConjList`, `WFormula.size_le_of_mem_elemConj`,
  `isWTautology`, `mem_logicW_iff_isWTautology`, `instDecidableMemLogicW`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_15664

universe u

section ElemConjList

variable {α : Type u}

/-- Computable list of elementary (non-conjunctive) conjunct occurrences of a formula. -/
def WFormula.elemConjList : WFormula α → List (WFormula α)
  | .var a => [.var a]
  | .and φ ψ => φ.elemConjList ++ ψ.elemConjList
  | .imp α₀ β₀ => [α₀.imp β₀]

lemma WFormula.elemConjList_def (φ : WFormula α) :
    φ.elemConjList = match φ with
      | .var a => [.var a]
      | .and ψ χ => ψ.elemConjList ++ χ.elemConjList
      | .imp α₀ β₀ => [α₀.imp β₀] := by
  cases φ <;> rfl

@[simp, grind =]
lemma WFormula.elemConjList_var (a : α) :
    (WFormula.var a).elemConjList = [.var a] := rfl

@[simp, grind =]
lemma WFormula.elemConjList_and (φ ψ : WFormula α) :
    (φ.and ψ).elemConjList = φ.elemConjList ++ ψ.elemConjList := rfl

@[simp, grind =]
lemma WFormula.elemConjList_imp (α₀ β₀ : WFormula α) :
    (α₀.imp β₀).elemConjList = [α₀.imp β₀] := rfl

/-- Every formula occurrence in `φ.elemConjList` has syntactic size at most `φ.size`. -/
theorem WFormula.size_le_of_mem_elemConjList {φ γ : WFormula α} (h : γ ∈ φ.elemConjList) :
    γ.size ≤ φ.size := by
  induction φ with
  | var a =>
    simp only [WFormula.elemConjList_var, List.mem_singleton] at h
    rw [h]
  | and ψ χ ihψ ihχ =>
    simp only [WFormula.elemConjList_and, List.mem_append, WFormula.size_and] at h ⊢
    rcases h with hψ | hχ <;> [have hle := ihψ hψ; have hle := ihχ hχ] <;> omega
  | imp α₀ β₀ =>
    simp only [WFormula.elemConjList_imp, List.mem_singleton] at h
    rw [h]

end ElemConjList

section RecursiveDecidability

variable {α : Type u} [DecidableEq α]

@[simp, grind =]
lemma WFormula.mem_elemConjList_iff {φ γ : WFormula α} :
    γ ∈ φ.elemConjList ↔ γ ∈ φ.elemConj := by
  induction φ <;> simp [*]

/-- Every elementary conjunct of a formula has syntactic size at most that of the formula. -/
theorem WFormula.size_le_of_mem_elemConj {φ γ : WFormula α} (h : γ ∈ φ.elemConj) :
    γ.size ≤ φ.size :=
  WFormula.size_le_of_mem_elemConjList (WFormula.mem_elemConjList_iff.mpr h)

/-- Recursive decision procedure (`alg:W`) testing whether a formula belongs to `logicW`. -/
def isWTautology (φ : WFormula α) : Bool :=
  match φ with
  | .var _ => false
  | .and ψ χ => isWTautology ψ && isWTautology χ
  | .imp α₀ β₀ =>
    β₀.elemConjList.attach.all fun ⟨γ, _hγ⟩ ↦ isWTautology γ || decide (γ ∈ α₀.elemConjList)
termination_by φ.size
decreasing_by
  · simp only [WFormula.size_and]; omega
  · simp only [WFormula.size_and]; omega
  · have hle := WFormula.size_le_of_mem_elemConjList _hγ
    simp only [WFormula.size_imp]; omega

lemma isWTautology_def (φ : WFormula α) :
    isWTautology φ = match φ with
      | .var _ => false
      | .and ψ χ => isWTautology ψ && isWTautology χ
      | .imp α₀ β₀ =>
        β₀.elemConjList.attach.all fun ⟨γ, _⟩ ↦
          isWTautology γ || decide (γ ∈ α₀.elemConjList) := by
  cases φ <;> (conv_lhs => rw [isWTautology])

@[simp, grind =]
lemma isWTautology_var (a : α) : isWTautology (WFormula.var a) = false := by
  rw [isWTautology]

@[simp, grind =]
lemma isWTautology_and (φ ψ : WFormula α) :
    isWTautology (φ.and ψ) = (isWTautology φ && isWTautology ψ) := by
  rw [isWTautology]

@[simp, grind =]
lemma isWTautology_imp_eq_true (α₀ β₀ : WFormula α) :
    isWTautology (α₀.imp β₀) = true ↔
      ∀ γ ∈ β₀.elemConj, isWTautology γ = true ∨ γ ∈ α₀.elemConj := by
  rw [isWTautology_def]
  simp only [List.all_eq_true, List.mem_attach, forall_true_left, Subtype.forall,
    Bool.or_eq_true, decide_eq_true_eq, WFormula.mem_elemConjList_iff]

/-- Soundness and completeness of `isWTautology` (`eq:W:IsWT`):
`φ ∈ logicW ↔ isWTautology φ = true`. -/
theorem mem_logicW_iff_isWTautology (φ : WFormula α) :
    φ ∈ (logicW : Set (WFormula α)) ↔ isWTautology φ = true := by
  induction hn : φ.size using Nat.strongRecOn generalizing φ with
  | ind n ih =>
    subst hn
    cases φ with
    | var a =>
      simp only [isWTautology_var, Bool.false_eq_true, iff_false]
      exact var_notMem_logicW a
    | and ψ χ =>
      have ihψ := ih ψ.size (by simp only [WFormula.size_and]; omega) ψ rfl
      have ihχ := ih χ.size (by simp only [WFormula.size_and]; omega) χ rfl
      rw [← logicW_isAdequate.2.1]
      change ψ ∈ (logicW : Set (WFormula α)) ∧ χ ∈ (logicW : Set (WFormula α)) ↔ _
      rw [isWTautology_and, Bool.and_eq_true, ihψ, ihχ]
    | imp α₀ β₀ =>
      rw [imp_mem_logicW_iff, isWTautology_imp_eq_true]
      constructor
      · intro hSub γ hγ
        have hlt : γ.size < (α₀.imp β₀).size := by
          have hle := WFormula.size_le_of_mem_elemConj hγ
          simp only [WFormula.size_imp]; omega
        rw [← ih γ.size hlt γ rfl]
        by_cases hW : γ ∈ (logicW : Set (WFormula α))
        · exact Or.inl hW
        · exact Or.inr (Finset.mem_coe.mp (hSub ⟨Finset.mem_coe.mpr hγ, hW⟩).1)
      · rintro hAll γ ⟨hγβ, hNotW⟩
        have hγmem := Finset.mem_coe.mp hγβ
        have hlt : γ.size < (α₀.imp β₀).size := by
          have hle := WFormula.size_le_of_mem_elemConj hγmem
          simp only [WFormula.size_imp]; omega
        rcases hAll γ hγmem with hT | hα
        · exact False.elim (hNotW ((ih γ.size hlt γ rfl).mpr hT))
        · exact ⟨Finset.mem_coe.mpr hα, hNotW⟩

/-- Computable decidability of membership in `logicW` (`th:W:decidability`). -/
instance instDecidableMemLogicW (φ : WFormula α) :
    Decidable (φ ∈ (logicW : Set (WFormula α))) :=
  decidable_of_iff (isWTautology φ = true) (mem_logicW_iff_isWTautology φ).symm

end RecursiveDecidability

end Papers.arxiv_2607_15664
