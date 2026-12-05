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

public import Papers.arxiv_2607_15664.DeductiveCriterion

/-!
# Minimal Well-Determined Logic: Modus Ponens Elimination, Consistency, and Theories

This module proves elimination of modus ponens $(\mathit{MP})$ from the axiomatization of
$\mathbf{W}$ via elementary conjuncts and adequate sets (`logicW' = logicW`), establishes
consistency of $W$, describes finite-premise theories $W(\Gamma)$, and characterizes theories of
$W$ as sets containing $\mathbf{W}$ and closed under
$\mathcal{R}'' = \{(\mathit{AD}), (\mathit{SL}), (\mathit{SR})\}$.

## Main declarations

- `Papers.arxiv_2607_15664.set_sdiff_subset_of_sdiff_subset`,
  `Papers.arxiv_2607_15664.mem_logicW'_elemConj`,
  `Papers.arxiv_2607_15664.IsDeductive.pr_rule`,
  `Papers.arxiv_2607_15664.imp_mem_logicW'_iff`,
  `Papers.arxiv_2607_15664.var_notMem_logicW'`,
  `Papers.arxiv_2607_15664.mem_logicW'_iff_buildsConj_imp_ast`,
  `Papers.arxiv_2607_15664.logicW'_isAdequate`,
  `Papers.arxiv_2607_15664.IsAdequate.mp_closed`,
  `Papers.arxiv_2607_15664.logicW'_eq_logicW`,
  `Papers.arxiv_2607_15664.isConsistentLogic_minimalWD`: $(\mathit{MP})$-elimination and
  consistency of $W$.
- `Papers.arxiv_2607_15664.extConsequence_logicW_eq`,
  `Papers.arxiv_2607_15664.minimalWDOp_finset_eq`,
  `Papers.arxiv_2607_15664.isTheory_minimalWD_iff`,
  `Papers.arxiv_2607_15664.minimalWDOp_eq_sInter_closedUnderR''`,
  `Papers.arxiv_2607_15664.minimalWD_calculus_characterization`: structure of theories and
  calculus characterization of $W$.

## Source correspondence

- `main-v9-eng-arXiv.tex`, `sec:4` (`l3`, `l4a`, `l2`, `l4`,
  `eq:ast`, `lem:V:consistent`, `cor:lem4`, `l5`, `c1`, `t1`):
  `set_sdiff_subset_of_sdiff_subset`, `mem_logicW'_elemConj`, `IsDeductive.pr_rule`,
  `imp_mem_logicW'_iff`, `var_notMem_logicW'`, `mem_logicW'_iff_buildsConj_imp_ast`,
  `IsAdequate.mp_closed`, `logicW'_eq_logicW`, `isConsistentLogic_minimalWD`.
- `sec:before:5` (`t2`, `t2:IG`, `t3:IG`): `extConsequence_logicW_eq`, `minimalWDOp_finset_eq`,
  `isTheory_minimalWD_iff`, `minimalWDOp_eq_sInter_closedUnderR''`,
  `minimalWD_calculus_characterization`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_15664

universe u

/-! ### 1. Elimination of `(MP)` and consistency of $W$ -/

section MPElimination

variable {α : Type u}

/-- If `X \ Z ⊆ Y \ Z`, then `X \ Y ⊆ Z` and `X ⊆ Y ∪ Z`. -/
theorem set_sdiff_subset_of_sdiff_subset {β : Type*} {X Y Z : Set β} (h : X \ Z ⊆ Y \ Z) :
    X \ Y ⊆ Z ∧ X ⊆ Y ∪ Z := by
  constructor
  · rintro x ⟨hxX, hxNotY⟩
    by_contra hxNotZ
    exact hxNotY (h ⟨hxX, hxNotZ⟩).1
  · intro x hxX
    by_cases hxZ : x ∈ Z
    · exact Or.inr hxZ
    · exact Or.inl (h ⟨hxX, hxZ⟩).1

/-- Closure under the paradox of implication `(PR)` for any set closed under `Ax1`, `Ax2`, `TR`,
`CM`, `EA`, and `CV`: if `ψ ∈ L`, then `φ → ψ ∈ L`. -/
theorem pr_rule_of_closed_cv {L : Set (WFormula α)} (hCl : IsClosedAxTRCMAndEA L)
    (hCV : ∀ {φ ψ χ : WFormula α}, φ ∈ L → (φ.and ψ).imp χ ∈ L → ψ.imp χ ∈ L)
    {φ ψ : WFormula α} (hψ : ψ ∈ L) : φ.imp ψ ∈ L :=
  hCV hψ (hCl.2.2.2.2 (derives_varphi1 hCl ψ))

/-- Any set satisfying `(C1)`–`(C3)` is closed under `(PR)`. -/
theorem IsC1C2C3.pr_rule {L : Set (WFormula α)} (hL : IsC1C2C3 L) {φ ψ : WFormula α}
    (hψ : ψ ∈ L) : φ.imp ψ ∈ L :=
  pr_rule_of_closed_cv hL.isClosedAxTRCMAndEA hL.2.2.2.2.2.2.1 hψ

/-- Every deductive set is closed under `(PR)`. -/
theorem IsDeductive.pr_rule {L : Set (WFormula α)} (hL : IsDeductive L) {φ ψ : WFormula α}
    (hψ : ψ ∈ L) : φ.imp ψ ∈ L :=
  hL.isC1C2C3.pr_rule hψ

/-- `DerivesW'` is closed under `(PR)`. -/
theorem DerivesW'.pr_rule {X : Set (WFormula α)} {φ ψ : WFormula α} (hψ : DerivesW' X ψ) :
    DerivesW' X (φ.imp ψ) :=
  pr_rule_of_closed_cv (derivesW'_isClosedAxTRCMAndEA X) (fun h₁ h₂ ↦ DerivesW'.cv h₁ h₂) hψ

/-- `logicW'` contains no atomic propositional variables. -/
theorem var_notMem_logicW' (a : α) : WFormula.var a ∉ (logicW' : Set (WFormula α)) :=
  fun h ↦ var_notMem_classicalTautologies a (logicW'_subset_classicalTautologies h)

section DecidableMPElim

variable [DecidableEq α]

/-- If `φ ∈ logicW'`, then every elementary conjunct of `φ` belongs to `logicW'`. -/
theorem mem_logicW'_elemConj {φ : WFormula α} (hφ : φ ∈ (logicW' : Set (WFormula α))) :
    ∀ ψ ∈ φ.elemConj, ψ ∈ (logicW' : Set (WFormula α)) := by
  induction hφ with
  | ax1 χ =>
    intro ψ hψ; simp only [WFormula.elemConj_imp, Finset.mem_singleton] at hψ
    exact hψ ▸ DerivesW'.ax1 χ
  | ax2 χ δ =>
    intro ψ hψ; simp only [WFormula.elemConj_imp, Finset.mem_singleton] at hψ
    exact hψ ▸ DerivesW'.ax2 χ δ
  | hyp hMem => exact False.elim hMem
  | tr h₁ h₂ _ _ =>
    intro ψ hψ; simp only [WFormula.elemConj_imp, Finset.mem_singleton] at hψ
    exact hψ ▸ DerivesW'.tr h₁ h₂
  | cm h₁ h₂ _ _ =>
    intro ψ hψ; simp only [WFormula.elemConj_imp, Finset.mem_singleton] at hψ
    exact hψ ▸ DerivesW'.cm h₁ h₂
  | ad _ _ ih₁ ih₂ =>
    intro ψ hψ; simp only [WFormula.elemConj_and, Finset.mem_union] at hψ
    exact hψ.elim (ih₁ ψ) (ih₂ ψ)
  | cv h₁ h₂ _ _ =>
    intro ψ hψ; simp only [WFormula.elemConj_imp, Finset.mem_singleton] at hψ
    exact hψ ▸ DerivesW'.cv h₁ h₂
  | ea h₁ _ =>
    intro ψ hψ; simp only [WFormula.elemConj_imp, Finset.mem_singleton] at hψ
    exact hψ ▸ DerivesW'.ea h₁

private theorem imp_mem_logicW'_mp_aux {φ : WFormula α} (hφ : DerivesW' ∅ φ) :
    ∀ α₀ β₀ : WFormula α, φ = α₀.imp β₀ →
      (β₀.elemConj : Set (WFormula α)) \ logicW' ⊆ (α₀.elemConj : Set (WFormula α)) \ logicW' := by
  induction hφ with
  | ax1 γ =>
    intro α₀ β₀ hEq; injection hEq with hα hβ; subst hα; subst hβ; simp
  | ax2 γ δ =>
    intro α₀ β₀ hEq; injection hEq with hα hβ; subst hα; subst hβ
    intro ψ hψ
    exact ⟨by simp only [WFormula.elemConj_and, Finset.coe_union, Set.mem_union]; exact Or.inr hψ.1,
      hψ.2⟩
  | hyp hMem => exact False.elim hMem
  | tr _ _ ih₁ ih₂ =>
    intro α₀ β₀ hEq; injection hEq with hα hβ; subst hα; subst hβ
    exact (ih₂ _ _ rfl).trans (ih₁ _ _ rfl)
  | cm _ _ ih₁ ih₂ =>
    intro α₀ β₀ hEq; injection hEq with hα hβ; subst hα; subst hβ
    intro ψ hψ
    simp only [WFormula.elemConj_and, Finset.coe_union, Set.mem_sdiff, Set.mem_union] at hψ ⊢
    rcases hψ with ⟨hψ₁ | hψ₂, hNot⟩
    · have hMem := ih₁ _ _ rfl ⟨hψ₁, hNot⟩
      exact ⟨Or.inl hMem.1, hMem.2⟩
    · have hMem := ih₂ _ _ rfl ⟨hψ₂, hNot⟩
      exact ⟨Or.inr hMem.1, hMem.2⟩
  | ad _ _ _ _ => intro _ _ hEq; nomatch hEq
  | @cv γ δ ε hγ _ _ ih₂ =>
    intro α₀ β₀ hEq; injection hEq with hα hβ; subst hα; subst hβ
    intro ψ hψ
    have hIn := ih₂ _ _ rfl hψ
    simp only [WFormula.elemConj_and, Finset.coe_union, Set.mem_sdiff, Set.mem_union] at hIn
    rcases hIn with ⟨hInγ | hInα, hNot⟩
    · exact False.elim (hNot (mem_logicW'_elemConj hγ ψ (Finset.mem_coe.mp hInγ)))
    · exact ⟨hInα, hNot⟩
  | ea _ ih =>
    intro α₀ β₀ hEq; injection hEq with hα hβ; subst hα; subst hβ
    intro ψ hψ
    have hIn := ih _ _ rfl hψ
    simp only [WFormula.elemConj_and, Finset.coe_union, Set.mem_sdiff, Set.mem_union]
    exact ⟨Or.inl hIn.1, hIn.2⟩

/-- Elementary-conjunct characterization of implications in `logicW'`: for any formulas `α₀` and
`β₀`, `α₀ → β₀ ∈ logicW' ↔ K(β₀) \ logicW' ⊆ K(α₀) \ logicW'`. -/
theorem imp_mem_logicW'_iff (α₀ β₀ : WFormula α) :
    α₀.imp β₀ ∈ (logicW' : Set (WFormula α)) ↔
      (β₀.elemConj : Set (WFormula α)) \ logicW' ⊆
        (α₀.elemConj : Set (WFormula α)) \ logicW' := by
  constructor
  · exact fun hImp ↦ imp_mem_logicW'_mp_aux hImp α₀ β₀ rfl
  · intro hSub
    have hCl := logicW'_isClosedAxTRCMAndEA (α := α)
    let Λ := β₀.elemConj \ α₀.elemConj
    have hΛW' : (Λ : Set (WFormula α)) ⊆ logicW' := fun ψ hψ ↦
      let hMem := Finset.mem_sdiff.mp (Finset.mem_coe.mp hψ)
      (set_sdiff_subset_of_sdiff_subset hSub).1
        ⟨Finset.mem_coe.mpr hMem.1, fun hIn ↦ hMem.2 (Finset.mem_coe.mp hIn)⟩
    by_cases hΛ : Λ.Nonempty
    · have hBigΛ : bigConj Λ hΛ ∈ (logicW' : Set (WFormula α)) :=
        mem_of_buildsConj_of_ad (fun h₁ h₂ ↦ DerivesW'.ad h₁ h₂) (buildsConj_bigConj Λ hΛ) hΛW'
      have hBuild : BuildsConj (Λ ∪ α₀.elemConj) ((bigConj Λ hΛ).and α₀) :=
        BuildsConj.and (buildsConj_bigConj Λ hΛ) (buildsConj_elemConj α₀)
      have hβSub : β₀.elemConj ⊆ Λ ∪ α₀.elemConj := fun ψ hψ ↦ by
        by_cases hInα : ψ ∈ α₀.elemConj
        · exact Finset.mem_union_right Λ hInα
        · exact Finset.mem_union_left α₀.elemConj (Finset.mem_sdiff.mpr ⟨hψ, hInα⟩)
      exact DerivesW'.cv hBigΛ
        (derives_buildsConj_imp_buildsConj hCl hBuild (buildsConj_elemConj β₀) hβSub)
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hΛ
      exact derives_imp_of_elemConj_subset hCl hΛ

/-- A formula `φ` belongs to `logicW'` iff every elementary conjunct of `φ` is an implication
`α₀ → β₀` satisfying `K(β₀) \ logicW' ⊆ K(α₀) \ logicW'`. -/
theorem mem_logicW'_iff_buildsConj_imp_ast (φ : WFormula α) :
    φ ∈ (logicW' : Set (WFormula α)) ↔
      ∀ ψ ∈ φ.elemConj, ∃ α₀ β₀ : WFormula α, ψ = α₀.imp β₀ ∧
        (β₀.elemConj : Set (WFormula α)) \ logicW' ⊆
          (α₀.elemConj : Set (WFormula α)) \ logicW' := by
  constructor
  · intro hφ ψ hψ
    have hψW' : ψ ∈ (logicW' : Set (WFormula α)) := mem_logicW'_elemConj hφ ψ hψ
    cases ψ with
    | var a => exact False.elim (var_notMem_logicW' a hψW')
    | and γ δ => exact False.elim (WFormula.mem_elemConj_not_and hψ γ δ rfl)
    | imp α₀ β₀ => exact ⟨α₀, β₀, rfl, (imp_mem_logicW'_iff α₀ β₀).mp hψW'⟩
  · intro hAll
    refine mem_of_buildsConj_of_ad (fun h₁ h₂ ↦ DerivesW'.ad h₁ h₂) (buildsConj_elemConj φ) ?_
    intro ψ hψ
    rcases hAll ψ (Finset.mem_coe.mp hψ) with ⟨α₀, β₀, rfl, hSub⟩
    exact (imp_mem_logicW'_iff α₀ β₀).mpr hSub

/-- `logicW'` is an adequate (well-structured) set of formulas. -/
theorem logicW'_isAdequate : IsAdequate (logicW' : Set (WFormula α)) := by
  rw [isAdequate_iff]
  refine ⟨fun hImp ↦ (imp_mem_logicW'_iff _ _).mp hImp, fun {α₀ β₀} ↦ ?_, logicW'_isInvariant⟩
  refine ⟨fun ⟨h₁, h₂⟩ ↦ DerivesW'.ad h₁ h₂, fun hAnd ↦ ?_⟩
  have hElem := mem_logicW'_elemConj hAnd
  exact ⟨mem_of_buildsConj_of_ad (fun h₁ h₂ ↦ DerivesW'.ad h₁ h₂) (buildsConj_elemConj α₀)
      (fun ψ hψ ↦ hElem ψ (Finset.mem_union_left β₀.elemConj (Finset.mem_coe.mp hψ))),
    mem_of_buildsConj_of_ad (fun h₁ h₂ ↦ DerivesW'.ad h₁ h₂) (buildsConj_elemConj β₀)
      (fun ψ hψ ↦ hElem ψ (Finset.mem_union_right α₀.elemConj (Finset.mem_coe.mp hψ)))⟩

/-- For any adequate set `U`, `φ ∈ U ↔ K(φ) ⊆ U`. -/
theorem IsAdequate.mem_iff_elemConj_subset {U : Set (WFormula α)} (hU : IsAdequate U)
    (φ : WFormula α) : φ ∈ U ↔ (φ.elemConj : Set (WFormula α)) ⊆ U := by
  induction φ with
  | var a => simp
  | imp α₀ β₀ => simp
  | and α₀ β₀ ih₁ ih₂ =>
    rw [← hU.2.1, ih₁, ih₂]
    simp [Set.union_subset_iff]

/-- Every adequate set of formulas is closed under modus ponens `(MP)`. -/
theorem IsAdequate.mp_closed {U : Set (WFormula α)} (hU : IsAdequate U)
    {α₀ β₀ : WFormula α} (hα : α₀ ∈ U) (hImp : α₀.imp β₀ ∈ U) : β₀ ∈ U := by
  have hKα := (hU.mem_iff_elemConj_subset α₀).mp hα
  have hKβ : (β₀.elemConj : Set (WFormula α)) ⊆ U :=
    (set_sdiff_subset_of_sdiff_subset (hU.1 hImp)).2.trans
      (Set.union_subset hKα (Set.Subset.refl U))
  exact (hU.mem_iff_elemConj_subset β₀).mpr hKβ

end DecidableMPElim

/-- Modus ponens is eliminable from the axiomatization of $\mathbf{W}$: `logicW' = logicW`. -/
theorem logicW'_eq_logicW : (logicW' : Set (WFormula α)) = logicW := by
  classical
  apply Set.Subset.antisymm logicW'_subset_logicW
  exact logicW_subset_of_isC1C2C3
    ⟨logicW'_isInvariant,
      fun φ ↦ DerivesW'.ax1 φ,
      fun φ ψ ↦ DerivesW'.ax2 φ ψ,
      fun h₁ h₂ ↦ DerivesW'.tr h₁ h₂,
      fun h₁ h₂ ↦ DerivesW'.cm h₁ h₂,
      fun h₁ h₂ ↦ DerivesW'.ad h₁ h₂,
      fun h₁ h₂ ↦ DerivesW'.cv h₁ h₂,
      fun h₁ h₂ ↦ logicW'_isAdequate.mp_closed h₁ h₂,
      fun h ↦ DerivesW'.ea h⟩

/-- `logicW` contains no atomic propositional variables. -/
theorem var_notMem_logicW (a : α) : WFormula.var a ∉ (logicW : Set (WFormula α)) := by
  rw [← logicW'_eq_logicW]
  exact var_notMem_logicW' a

section DecidableLogicW

variable [DecidableEq α]

/-- Elementary-conjunct characterization directly for `logicW`:
`α₀ → β₀ ∈ logicW ↔ K(β₀) \ logicW ⊆ K(α₀) \ logicW`. -/
theorem imp_mem_logicW_iff (α₀ β₀ : WFormula α) :
    α₀.imp β₀ ∈ (logicW : Set (WFormula α)) ↔
      (β₀.elemConj : Set (WFormula α)) \ logicW ⊆
        (α₀.elemConj : Set (WFormula α)) \ logicW := by
  rw [← logicW'_eq_logicW]
  exact imp_mem_logicW'_iff α₀ β₀

/-- `logicW` is adequate. -/
theorem logicW_isAdequate : IsAdequate (logicW : Set (WFormula α)) := by
  rw [← logicW'_eq_logicW]
  exact logicW'_isAdequate

/-- The minimal well-determined logic $W$ is consistent for any nonempty variable type. -/
theorem isConsistentLogic_minimalWD [Nonempty α] :
    IsConsistentLogic (minimalWDOp : ClosureOperator (Set (WFormula α))) := by
  rw [isConsistentLogic_iff, minimalWDOp_empty]
  intro hUniv
  obtain ⟨a⟩ := ‹Nonempty α›
  have hMem : WFormula.var a ∈ (logicW : Set (WFormula α)) := by rw [hUniv]; trivial
  exact var_notMem_logicW a hMem

end DecidableLogicW

end MPElimination

/-! ### 2. Theories of $W$ and calculus characterization -/

section TheoriesOfW

variable {α : Type u} [DecidableEq α]

/-- Elementary conjuncts of `Γ` generate the same `minimalWDOp`-theory as `Γ`:
`W(K(Γ)) = W(Γ)`. -/
theorem extConsequence_logicW_elemConjSet (Γ : Finset (WFormula α)) :
    extConsequence logicW (elemConjSet Γ : Set (WFormula α)) =
      extConsequence logicW (Γ : Set (WFormula α)) := by
  have hCl := logicW_isC1C2C3 (α := α).isClosedAxTRCMAndEA
  have hL := logicW_isC1C2C3 (α := α)
  have hLeft : (elemConjSet Γ : Set (WFormula α)) ⊆
      extConsequence logicW (Γ : Set (WFormula α)) := by
    intro ψ hψ
    rcases mem_elemConjSet_iff.mp (Finset.mem_coe.mp hψ) with ⟨φ, hφΓ, hψφ⟩
    rw [mem_extConsequence_iff_bigConj hCl]
    refine ⟨{φ}, Finset.singleton_nonempty φ, ?_, ?_⟩
    · intro χ hχ
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hχ
      exact Or.inl (hχ ▸ Finset.mem_coe.mpr hφΓ)
    · exact buildsConj_imp_mem_of_closed hCl (BuildsConj.single φ)
        (buildsConj_bigConj {φ} (Finset.singleton_nonempty φ))
        (derives_buildsConj_imp_mem hCl (buildsConj_elemConj φ) hψφ)
  have hRight : (Γ : Set (WFormula α)) ⊆
      extConsequence logicW (elemConjSet Γ : Set (WFormula α)) := by
    intro φ hφ
    rw [mem_extConsequence_iff_bigConj hCl]
    refine ⟨φ.elemConj, WFormula.elemConj_nonempty φ, fun ψ hψ ↦ ?_,
      (derives_iff_bigConj_elemConj hCl φ).2⟩
    exact Or.inl (Finset.mem_coe.mpr (mem_elemConjSet_iff.mpr ⟨φ, Finset.mem_coe.mp hφ,
      Finset.mem_coe.mp hψ⟩))
  exact Set.Subset.antisymm (hL.extConsequence_cut hLeft) (hL.extConsequence_cut hRight)

/-- For every finite set `Γ` (with or without assuming disjointness from `logicW`),
`W(Γ) = ⋃ {Δ*_∧ | Δ ∈ P_fin^+(logicW ∪ K(Γ))}`. -/
theorem extConsequence_logicW_eq (Γ : Finset (WFormula α)) :
    extConsequence logicW (Γ : Set (WFormula α)) =
      {φ | ∃ Δ : Finset (WFormula α),
        Δ.Nonempty ∧
        (Δ : Set (WFormula α)) ⊆ logicW ∪ (elemConjSet Γ : Set (WFormula α)) ∧
        BuildsConj Δ φ} := by
  have hCl := logicW_isC1C2C3 (α := α).isClosedAxTRCMAndEA
  ext φ
  constructor
  · intro hφ
    rw [mem_extConsequence_iff_bigConj hCl] at hφ
    rcases hφ with ⟨Θ, hΘ, hΘSub, hΘImp⟩
    have hDiff := (imp_mem_logicW_iff (bigConj Θ hΘ) φ).mp hΘImp
    have hKSub : (φ.elemConj : Set (WFormula α)) ⊆
        logicW ∪ (elemConjSet Γ : Set (WFormula α)) := by
      intro ψ hψ
      rcases (set_sdiff_subset_of_sdiff_subset hDiff).2 hψ with hInΘ | hInW
      · rw [elemConj_bigConj] at hInΘ
        rcases mem_elemConjSet_iff.mp (Finset.mem_coe.mp hInΘ) with ⟨χ, hχΘ, hψχ⟩
        rcases hΘSub (Finset.mem_coe.mpr hχΘ) with hχΓ | hχW
        · exact Or.inr (Finset.mem_coe.mpr (mem_elemConjSet_iff.mpr
            ⟨χ, Finset.mem_coe.mp hχΓ, hψχ⟩))
        · exact Or.inl ((logicW_isAdequate.mem_iff_elemConj_subset χ).mp hχW
            (Finset.mem_coe.mpr hψχ))
      · exact Or.inl hInW
    exact ⟨φ.elemConj, WFormula.elemConj_nonempty φ, hKSub, buildsConj_elemConj φ⟩
  · rintro ⟨Δ, hΔ, hΔSub, hBuild⟩
    rw [← extConsequence_logicW_elemConjSet Γ, mem_extConsequence_iff_bigConj hCl]
    exact ⟨Δ, hΔ, hΔSub.trans (by rw [Set.union_comm]),
      derives_buildsConj_imp_buildsConj hCl (buildsConj_bigConj Δ hΔ) hBuild (Finset.Subset.refl Δ)⟩

/-- Explicit description of `minimalWDOp Γ` for every finite premise set `Γ`:
`minimalWDOp Γ = ⋃ {Δ*_∧ | Δ ∈ P_fin^+(logicW ∪ K(Γ))}`. -/
theorem minimalWDOp_finset_eq (Γ : Finset (WFormula α)) :
    minimalWDOp (Γ : Set (WFormula α)) =
      {φ | ∃ Δ : Finset (WFormula α),
        Δ.Nonempty ∧
        (Δ : Set (WFormula α)) ⊆ logicW ∪ (elemConjSet Γ : Set (WFormula α)) ∧
        BuildsConj Δ φ} :=
  extConsequence_logicW_eq Γ

/-- `IsClosedUnderR'' T` implies `φ ∈ T ↔ K(φ) ⊆ T`. -/
theorem IsClosedUnderR''.mem_iff_elemConj_subset {T : Set (WFormula α)} (hT : IsClosedUnderR'' T)
    (φ : WFormula α) : φ ∈ T ↔ (φ.elemConj : Set (WFormula α)) ⊆ T := by
  induction φ with
  | var a => simp
  | imp α₀ β₀ => simp
  | and α₀ β₀ ih₁ ih₂ =>
    rw [WFormula.elemConj_and, Finset.coe_union, Set.union_subset_iff, ← ih₁, ← ih₂]
    exact ⟨fun h ↦ ⟨hT.2.2 h, hT.2.1 h⟩, fun ⟨h₁, h₂⟩ ↦ hT.1 h₁ h₂⟩

/-- A set of formulas `T` is a theory of $W$ (`∃ X, T = minimalWDOp X`) if and only if
`logicW ⊆ T` and `T` is closed under `R'' = {AD, SL, SR}`. -/
theorem isTheory_minimalWD_iff (T : Set (WFormula α)) :
    (∃ X : Set (WFormula α), T = minimalWDOp X) ↔
      (logicW : Set (WFormula α)) ⊆ T ∧ IsClosedUnderR'' T := by
  have hCl := logicW_isC1C2C3 (α := α).isClosedAxTRCMAndEA
  constructor
  · rintro ⟨X, rfl⟩
    refine ⟨logicW_isC1C2C3.self_subset_extConsequence X, ?_, ?_, ?_⟩
    · intro φ ψ hφ hψ
      rw [mem_minimalWDOp_iff, mem_extConsequence_iff_bigConj hCl] at hφ hψ ⊢
      rcases hφ with ⟨Γ₁, hΓ₁, hSub₁, hImp₁⟩
      rcases hψ with ⟨Γ₂, hΓ₂, hSub₂, hImp₂⟩
      have hU : (Γ₁ ∪ Γ₂).Nonempty := hΓ₁.mono Finset.subset_union_left
      refine ⟨Γ₁ ∪ Γ₂, hU, by rw [Finset.coe_union]; exact Set.union_subset hSub₁ hSub₂, ?_⟩
      exact derives_imp_and hCl
        (hCl.2.2.1 (derives_buildsConj_imp_buildsConj hCl (buildsConj_bigConj (Γ₁ ∪ Γ₂) hU)
          (buildsConj_bigConj Γ₁ hΓ₁) Finset.subset_union_left) hImp₁)
        (hCl.2.2.1 (derives_buildsConj_imp_buildsConj hCl (buildsConj_bigConj (Γ₁ ∪ Γ₂) hU)
          (buildsConj_bigConj Γ₂ hΓ₂) Finset.subset_union_right) hImp₂)
    · intro φ ψ hAnd
      rw [mem_minimalWDOp_iff, mem_extConsequence_iff_bigConj hCl] at hAnd ⊢
      rcases hAnd with ⟨Γ, hΓ, hSub, hImp⟩
      exact ⟨Γ, hΓ, hSub, hCl.2.2.1 hImp (DerivesW.ax2 φ ψ)⟩
    · intro φ ψ hAnd
      rw [mem_minimalWDOp_iff, mem_extConsequence_iff_bigConj hCl] at hAnd ⊢
      rcases hAnd with ⟨Γ, hΓ, hSub, hImp⟩
      exact ⟨Γ, hΓ, hSub, hCl.2.2.1 hImp (derives_varphi2 hCl φ ψ)⟩
  · rintro ⟨hWSub, hR''⟩
    refine ⟨T, Set.Subset.antisymm (minimalWDOp.le_closure T) ?_⟩
    intro α₀ hα₀
    rw [mem_minimalWDOp_iff, mem_extConsequence_iff_bigConj hCl] at hα₀
    rcases hα₀ with ⟨Γ, hΓ, hΓSub, hΓImp⟩
    have hDiff := (imp_mem_logicW_iff (bigConj Γ hΓ) α₀).mp hΓImp
    refine (hR''.mem_iff_elemConj_subset α₀).mpr fun ψ hψ ↦ ?_
    rcases (set_sdiff_subset_of_sdiff_subset hDiff).2 hψ with hInΓ | hInW
    · rw [elemConj_bigConj] at hInΓ
      rcases mem_elemConjSet_iff.mp (Finset.mem_coe.mp hInΓ) with ⟨χ, hχΓ, hψχ⟩
      have hχT : χ ∈ T := (hΓSub (Finset.mem_coe.mpr hχΓ)).elim id (fun hW ↦ hWSub hW)
      exact (hR''.mem_iff_elemConj_subset χ).mp hχT (Finset.mem_coe.mpr hψχ)
    · exact hWSub hInW

/-- `logicW'` axiomatizes the logic `minimalWDOp` over `R''`: for every set `X`, `minimalWDOp X`
is the smallest set of formulas containing `X ∪ logicW'` and closed under `R''`. -/
theorem minimalWDOp_eq_sInter_closedUnderR'' (X : Set (WFormula α)) :
    minimalWDOp X = ⋂₀ {T : Set (WFormula α) | X ∪ logicW' ⊆ T ∧ IsClosedUnderR'' T} := by
  apply Set.Subset.antisymm
  · intro φ hφ T ⟨hSub, hR''⟩
    have hWL : (logicW : Set (WFormula α)) ⊆ T := by
      rw [← logicW'_eq_logicW]
      exact Set.subset_union_right.trans hSub
    rcases (isTheory_minimalWD_iff T).mpr ⟨hWL, hR''⟩ with ⟨Y, rfl⟩
    exact minimalWDOp.closure_min (Set.subset_union_left.trans hSub)
      (minimalWDOp.isClosed_closure Y) hφ
  · intro φ hφ
    have hTheory := (isTheory_minimalWD_iff (minimalWDOp X)).mp ⟨X, rfl⟩
    refine hφ (minimalWDOp X) ⟨Set.union_subset (minimalWDOp.le_closure X) ?_, hTheory.2⟩
    rw [logicW'_eq_logicW]
    exact hTheory.1

/-- Calculus characterization of the minimal well-determined logic $W$:
1. the tautologies of $W$ are precisely the formulas derivable from `Ax1`, `Ax2` over `R'`;
2. the theories of $W$ are precisely the sets containing `logicW` and closed under `R''`. -/
theorem minimalWD_calculus_characterization :
    minimalWDOp (∅ : Set (WFormula α)) = logicW' ∧
    ∀ T : Set (WFormula α),
      (∃ X : Set (WFormula α), T = minimalWDOp X) ↔
        (logicW : Set (WFormula α)) ⊆ T ∧ IsClosedUnderR'' T :=
  ⟨by rw [minimalWDOp_empty, logicW'_eq_logicW], isTheory_minimalWD_iff⟩

end TheoriesOfW

end Papers.arxiv_2607_15664
