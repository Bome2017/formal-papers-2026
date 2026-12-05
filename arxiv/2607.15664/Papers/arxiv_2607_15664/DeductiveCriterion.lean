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

public import Papers.arxiv_2607_15664.Calculi

/-!
# Minimal Well-Determined Logic: Deductiveness Criterion, Uniqueness, and $\vec{\mathbf{W}}$

This module proves conjunction-tree invariance in deductive sets, the single-conjunction
characterization of $\vec{L}$, the equivalence of deductiveness and conditions `(C1)`–`(C3)`,
uniqueness of the well-determined consequence operation $C = \vec{L}$, and the construction and
minimality of the minimal well-determined logic `minimalWDOp = extConsequenceOp logicW`.

## Main declarations

- `Papers.arxiv_2607_15664.buildsConj_imp_mem_of_isDeductive`,
  `Papers.arxiv_2607_15664.impConjSet_subset_iff_bigConj`,
  `Papers.arxiv_2607_15664.mem_extConsequence_iff_bigConj`,
  `Papers.arxiv_2607_15664.mem_extConsequence_iff_bigConj_of_isDeductive`: conjunction-tree
  invariance and single-conjunction characterizations of $[\Gamma \to \alpha_0]^\wedge \subseteq L$
  and $\vec{L}(X)$.
- `Papers.arxiv_2607_15664.IsC1C2C3.extConsequenceOp`,
  `Papers.arxiv_2607_15664.IsC1C2C3.isDeductive`,
  `Papers.arxiv_2607_15664.isDeductive_iff_isC1C2C3`,
  `Papers.arxiv_2607_15664.extConsequence_eq_of_isWellDeterminedB12`,
  `Papers.arxiv_2607_15664.extConsequenceOp_eq_of_isWellDeterminedB12`: deductiveness criterion
  and uniqueness of well-determined consequence operations.
- `Papers.arxiv_2607_15664.minimalWDOp`, `Papers.arxiv_2607_15664.logicW_isDeductive`,
  `Papers.arxiv_2607_15664.logicW_le_of_isDeductive`,
  `Papers.arxiv_2607_15664.minimalWDOp_le_of_isWellDetermined`: the minimal well-determined
  logic $W = \vec{\mathbf{W}}$ and its minimality.

## Source correspondence

- `main-v9-eng-arXiv.tex`, `sec:3` (`prop:dedset:C1-C3`, `l1`,
  `eq2:lem:l1:IG`, `eq:8a`): `isDeductive_iff_isC1C2C3`, `buildsConj_imp_mem_of_isDeductive`,
  `impConjSet_subset_iff_bigConj`, `mem_extConsequence_iff_bigConj`,
  `mem_extConsequence_iff_bigConj_of_isDeductive`, `minimalWDOp`,
  `minimalWDOp_le_of_isWellDetermined`.
- `sec:4` (`eq:mr:1`): `derives_iff_bigConj_elemConj`, `derives_bigConj_iff_elemConjSet`.
- `sec:A` (`3:IG`, `4:IG`): `IsC1C2C3.isDeductive`, `extConsequence_eq_of_isWellDeterminedB12`,
  `extConsequenceOp_eq_of_isWellDeterminedB12`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_15664

universe u

section ConjEquivAndDeductive

variable {α : Type u} [DecidableEq α]

/-- Every member of `Γ` is implied by any conjunction `φ ∈ Γ*_∧` in any `IsClosedAxTRCMAndEA`
set. -/
theorem derives_buildsConj_imp_mem {L : Set (WFormula α)} (hL : IsClosedAxTRCMAndEA L)
    {Γ : Finset (WFormula α)} {φ : WFormula α} (hBuild : BuildsConj Γ φ) :
    ∀ {ψ : WFormula α}, ψ ∈ Γ → φ.imp ψ ∈ L := by
  induction hBuild with
  | single χ =>
    intro ψ hψ
    simp only [Finset.mem_singleton] at hψ
    exact hψ ▸ derives_varphi1 hL χ
  | and _ _ ih₁ ih₂ =>
    intro ψ hψ
    simp only [Finset.mem_union] at hψ
    exact hψ.elim (fun h₁ ↦ hL.2.2.2.2 (ih₁ h₁)) (fun h₂ ↦ derives_ea_left hL (ih₂ h₂))

/-- If `φ → χ ∈ L` for every `χ ∈ Γ`, then `φ → ψ ∈ L` for every `ψ ∈ Γ*_∧`. -/
theorem derives_imp_buildsConj {L : Set (WFormula α)} (hL : IsClosedAxTRCMAndEA L)
    {Γ : Finset (WFormula α)} {φ ψ : WFormula α} (hBuild : BuildsConj Γ ψ)
    (hMem : ∀ χ ∈ Γ, φ.imp χ ∈ L) : φ.imp ψ ∈ L := by
  induction hBuild with
  | single χ => exact hMem χ (Finset.mem_singleton_self χ)
  | and _ _ ih₁ ih₂ =>
    exact derives_imp_and hL
      (ih₁ (fun χ hχ ↦ hMem χ (Finset.mem_union_left _ hχ)))
      (ih₂ (fun χ hχ ↦ hMem χ (Finset.mem_union_right _ hχ)))

/-- If `BuildsConj Γ₁ φ₁`, `BuildsConj Γ₂ φ₂`, and `Γ₂ ⊆ Γ₁`, then `φ₁ → φ₂ ∈ L` for any
`IsClosedAxTRCMAndEA` set `L`. -/
theorem derives_buildsConj_imp_buildsConj {L : Set (WFormula α)} (hL : IsClosedAxTRCMAndEA L)
    {Γ₁ Γ₂ : Finset (WFormula α)} {φ₁ φ₂ : WFormula α}
    (h₁ : BuildsConj Γ₁ φ₁) (h₂ : BuildsConj Γ₂ φ₂) (hSub : Γ₂ ⊆ Γ₁) :
    φ₁.imp φ₂ ∈ L :=
  derives_imp_buildsConj hL h₂ (fun _ hχ ↦ derives_buildsConj_imp_mem hL h₁ (hSub hχ))

/-- Elementary-conjunct weakening: if `K(β₀) ⊆ K(α₀)`, then `α₀ → β₀ ∈ L` for any
`IsClosedAxTRCMAndEA` set `L`. -/
theorem derives_imp_of_elemConj_subset {L : Set (WFormula α)} (hL : IsClosedAxTRCMAndEA L)
    {α₀ β₀ : WFormula α} (hSub : β₀.elemConj ⊆ α₀.elemConj) : α₀.imp β₀ ∈ L :=
  derives_buildsConj_imp_buildsConj hL (buildsConj_elemConj α₀) (buildsConj_elemConj β₀) hSub

/-- Every formula is provably equivalent in `L` to
`bigConj φ.elemConj (WFormula.elemConj_nonempty φ)`. -/
theorem derives_iff_bigConj_elemConj {L : Set (WFormula α)} (hL : IsClosedAxTRCMAndEA L)
    (φ : WFormula α) :
    φ.imp (bigConj φ.elemConj (WFormula.elemConj_nonempty φ)) ∈ L ∧
    (bigConj φ.elemConj (WFormula.elemConj_nonempty φ)).imp φ ∈ L :=
  ⟨derives_buildsConj_imp_buildsConj hL (buildsConj_elemConj φ)
      (buildsConj_bigConj φ.elemConj (WFormula.elemConj_nonempty φ)) (Finset.Subset.refl _),
    derives_buildsConj_imp_buildsConj hL
      (buildsConj_bigConj φ.elemConj (WFormula.elemConj_nonempty φ)) (buildsConj_elemConj φ)
      (Finset.Subset.refl _)⟩

/-- `bigConj Γ hΓ` and `bigConj (elemConjSet Γ) _` imply each other in any
`IsClosedAxTRCMAndEA` set `L`. -/
theorem derives_bigConj_iff_elemConjSet {L : Set (WFormula α)} (hL : IsClosedAxTRCMAndEA L)
    (Γ : Finset (WFormula α)) (hΓ : Γ.Nonempty) :
    let hK : (elemConjSet Γ).Nonempty := by
      rcases hΓ with ⟨φ, hφ⟩
      rcases WFormula.elemConj_nonempty φ with ⟨ψ, hψ⟩
      exact ⟨ψ, mem_elemConjSet_iff.mpr ⟨φ, hφ, hψ⟩⟩
    (bigConj Γ hΓ).imp (bigConj (elemConjSet Γ) hK) ∈ L ∧
    (bigConj (elemConjSet Γ) hK).imp (bigConj Γ hΓ) ∈ L := by
  intro hK
  have hEq : (bigConj (elemConjSet Γ) hK).elemConj = (bigConj Γ hΓ).elemConj := by
    rw [elemConj_bigConj, elemConj_bigConj]
    ext ψ
    simp only [mem_elemConjSet_iff]
    constructor
    · rintro ⟨χ, ⟨φ, hφ, hχ⟩, hψ⟩
      cases χ with
      | var a =>
        simp only [WFormula.elemConj_var, Finset.mem_singleton] at hψ
        exact ⟨φ, hφ, hψ ▸ hχ⟩
      | imp γ δ =>
        simp only [WFormula.elemConj_imp, Finset.mem_singleton] at hψ
        exact ⟨φ, hφ, hψ ▸ hχ⟩
      | and γ δ => exact False.elim (WFormula.mem_elemConj_not_and hχ γ δ rfl)
    · rintro ⟨φ, hφ, hψ⟩
      refine ⟨ψ, ⟨φ, hφ, hψ⟩, ?_⟩
      cases ψ with
      | var a => simp
      | imp γ δ => simp
      | and γ δ => exact False.elim (WFormula.mem_elemConj_not_and hψ γ δ rfl)
  exact ⟨derives_imp_of_elemConj_subset hL (by rw [hEq]),
    derives_imp_of_elemConj_subset hL (by rw [hEq])⟩

/-- Conjunction-tree invariance in any `IsClosedAxTRCMAndEA` set `L`: if `β, γ ∈ Γ*_∧` and
`β → α₀ ∈ L`, then `γ → α₀ ∈ L`. -/
theorem buildsConj_imp_mem_of_closed {L : Set (WFormula α)} (hL : IsClosedAxTRCMAndEA L)
    {Γ : Finset (WFormula α)} {β γ α₀ : WFormula α}
    (hβ : BuildsConj Γ β) (hγ : BuildsConj Γ γ) (hImp : β.imp α₀ ∈ L) : γ.imp α₀ ∈ L :=
  hL.2.2.1 (derives_buildsConj_imp_buildsConj hL hγ hβ (Finset.Subset.refl Γ)) hImp

/-- Conjunction-tree invariance in any deductive set `L`: if `β, γ ∈ Γ*_∧` and `β → α₀ ∈ L`,
then `γ → α₀ ∈ L`. -/
theorem buildsConj_imp_mem_of_isDeductive {L : Set (WFormula α)} (hL : IsDeductive L)
    {Γ : Finset (WFormula α)} {β γ α₀ : WFormula α}
    (hβ : BuildsConj Γ β) (hγ : BuildsConj Γ γ) (hImp : β.imp α₀ ∈ L) : γ.imp α₀ ∈ L :=
  buildsConj_imp_mem_of_closed hL.isC1C2C3.isClosedAxTRCMAndEA hβ hγ hImp

/-- Equivalence `[Γ → α₀]^∧ ⊆ L ↔ bigConj Γ hΓ → α₀ ∈ L` for any `IsClosedAxTRCMAndEA` set
`L`. -/
theorem impConjSet_subset_iff_bigConj_of_closed {L : Set (WFormula α)} (hL : IsClosedAxTRCMAndEA L)
    {Γ : Finset (WFormula α)} (hΓ : Γ.Nonempty) (α₀ : WFormula α) :
    impConjSet Γ α₀ ⊆ L ↔ (bigConj Γ hΓ).imp α₀ ∈ L :=
  ⟨fun hSub ↦ hSub (imp_mem_impConjSet (buildsConj_bigConj Γ hΓ) α₀),
    fun hBig _ ⟨_, hBuild, hEq⟩ ↦
      hEq ▸ buildsConj_imp_mem_of_closed hL (buildsConj_bigConj Γ hΓ) hBuild hBig⟩

/-- Equivalence `[Γ → α₀]^∧ ⊆ L ↔ bigConj Γ hΓ → α₀ ∈ L` for any deductive set `L`. -/
theorem impConjSet_subset_iff_bigConj {L : Set (WFormula α)} (hL : IsDeductive L)
    {Γ : Finset (WFormula α)} (hΓ : Γ.Nonempty) (α₀ : WFormula α) :
    impConjSet Γ α₀ ⊆ L ↔ (bigConj Γ hΓ).imp α₀ ∈ L :=
  impConjSet_subset_iff_bigConj_of_closed hL.isC1C2C3.isClosedAxTRCMAndEA hΓ α₀

/-- Single-conjunction characterization of `extConsequence L X` for any `IsClosedAxTRCMAndEA` set
`L`: `α₀ ∈ extConsequence L X ↔ ∃ Γ, Γ.Nonempty ∧ (Γ : Set _) ⊆ X ∪ L ∧ bigConj Γ hΓ → α₀ ∈ L`. -/
theorem mem_extConsequence_iff_bigConj {L : Set (WFormula α)} (hL : IsClosedAxTRCMAndEA L)
    {X : Set (WFormula α)} {α₀ : WFormula α} :
    α₀ ∈ extConsequence L X ↔
      ∃ (Γ : Finset (WFormula α)) (hΓ : Γ.Nonempty),
        (Γ : Set (WFormula α)) ⊆ X ∪ L ∧ (bigConj Γ hΓ).imp α₀ ∈ L := by
  rw [mem_extConsequence_iff]
  constructor
  · rintro ⟨Γ, hΓ, hSub, hImp⟩
    exact ⟨Γ, hΓ, hSub, (impConjSet_subset_iff_bigConj_of_closed hL hΓ α₀).mp hImp⟩
  · rintro ⟨Γ, hΓ, hSub, hBig⟩
    exact ⟨Γ, hΓ, hSub, (impConjSet_subset_iff_bigConj_of_closed hL hΓ α₀).mpr hBig⟩

/-- Single-conjunction characterization of `extConsequence L X` for any deductive set `L`. -/
theorem mem_extConsequence_iff_bigConj_of_isDeductive {L : Set (WFormula α)} (hL : IsDeductive L)
    {X : Set (WFormula α)} {α₀ : WFormula α} :
    α₀ ∈ extConsequence L X ↔
      ∃ (Γ : Finset (WFormula α)) (hΓ : Γ.Nonempty),
        (Γ : Set (WFormula α)) ⊆ X ∪ L ∧ (bigConj Γ hΓ).imp α₀ ∈ L :=
  mem_extConsequence_iff_bigConj hL.isC1C2C3.isClosedAxTRCMAndEA

/-- If `L` is closed under `AD` and `Γ ⊆ L`, then every conjunction `φ ∈ Γ*_∧` belongs to `L`. -/
theorem mem_of_buildsConj_of_ad {L : Set (WFormula α)}
    (hAD : ∀ {φ ψ : WFormula α}, φ ∈ L → ψ ∈ L → φ.and ψ ∈ L)
    {Γ : Finset (WFormula α)} {φ : WFormula α} (hBuild : BuildsConj Γ φ)
    (hSub : (Γ : Set (WFormula α)) ⊆ L) : φ ∈ L := by
  induction hBuild with
  | single ψ => exact hSub (Finset.mem_coe.mpr (Finset.mem_singleton_self ψ))
  | and _ _ ih₁ ih₂ =>
    exact hAD
      (ih₁ (fun χ hχ ↦ hSub (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hχ)))))
      (ih₂ (fun χ hχ ↦ hSub (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hχ)))))

omit [DecidableEq α] in
private theorem bigConj_filter_notMem_imp {L : Set (WFormula α)}
    (hCl : IsClosedAxTRCMAndEA L)
    (hAD : ∀ {φ ψ : WFormula α}, φ ∈ L → ψ ∈ L → φ.and ψ ∈ L)
    (hCV : ∀ {φ ψ χ : WFormula α}, φ ∈ L → (φ.and ψ).imp χ ∈ L → ψ.imp χ ∈ L)
    {Γ Δ : Finset (WFormula α)} (hΓ : Γ.Nonempty) (hΔ : Δ.Nonempty)
    (hSub : Δ ⊆ Γ) (hDiff : ∀ ψ ∈ Γ, ψ ∉ Δ → ψ ∈ L) {α₀ : WFormula α}
    (hImp : (bigConj Γ hΓ).imp α₀ ∈ L) : (bigConj Δ hΔ).imp α₀ ∈ L := by
  classical
  by_cases hEmpty : (Γ \ Δ).Nonempty
  · have hBuild : BuildsConj ((Γ \ Δ) ∪ Δ) ((bigConj (Γ \ Δ) hEmpty).and (bigConj Δ hΔ)) :=
      BuildsConj.and (buildsConj_bigConj (Γ \ Δ) hEmpty) (buildsConj_bigConj Δ hΔ)
    rw [Finset.sdiff_union_of_subset hSub] at hBuild
    have hPairImp : ((bigConj (Γ \ Δ) hEmpty).and (bigConj Δ hΔ)).imp α₀ ∈ L :=
      buildsConj_imp_mem_of_closed hCl (buildsConj_bigConj Γ hΓ) hBuild hImp
    have hRemMem : bigConj (Γ \ Δ) hEmpty ∈ L :=
      mem_of_buildsConj_of_ad hAD (buildsConj_bigConj (Γ \ Δ) hEmpty) fun ψ hψ ↦
        let hMem := Finset.mem_sdiff.mp (Finset.mem_coe.mp hψ)
        hDiff ψ hMem.1 hMem.2
    exact hCV hRemMem hPairImp
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmpty
    have hEq : Δ = Γ := Finset.Subset.antisymm hSub hEmpty
    subst hEq
    exact hImp

/-- Under `(C1)`–`(C3)`, `extConsequence L` satisfies `(A1)`: `X ⊆ extConsequence L X`. -/
theorem IsC1C2C3.subset_extConsequence {L : Set (WFormula α)} (hL : IsC1C2C3 L)
    (X : Set (WFormula α)) : X ⊆ extConsequence L X := by
  intro φ hφ
  rw [mem_extConsequence_iff_bigConj hL.isClosedAxTRCMAndEA]
  refine ⟨{φ}, Finset.singleton_nonempty φ, ?_, ?_⟩
  · intro ψ hψ
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hψ
    exact Or.inl (hψ ▸ hφ)
  · exact buildsConj_imp_mem_of_closed hL.isClosedAxTRCMAndEA (BuildsConj.single φ)
      (buildsConj_bigConj {φ} (Finset.singleton_nonempty φ))
      (derives_varphi1 hL.isClosedAxTRCMAndEA φ)

/-- Under `(C1)`–`(C3)`, `L ⊆ extConsequence L X` for every `X`. -/
theorem IsC1C2C3.self_subset_extConsequence {L : Set (WFormula α)} (hL : IsC1C2C3 L)
    (X : Set (WFormula α)) : L ⊆ extConsequence L X := by
  intro φ hφ
  rw [mem_extConsequence_iff_bigConj hL.isClosedAxTRCMAndEA]
  refine ⟨{φ}, Finset.singleton_nonempty φ, ?_, ?_⟩
  · intro ψ hψ
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hψ
    exact Or.inr (hψ ▸ hφ)
  · exact buildsConj_imp_mem_of_closed hL.isClosedAxTRCMAndEA (BuildsConj.single φ)
      (buildsConj_bigConj {φ} (Finset.singleton_nonempty φ))
      (derives_varphi1 hL.isClosedAxTRCMAndEA φ)

/-- Under `(C1)`–`(C3)`, `extConsequence L` is monotone (`(A2)`). -/
theorem IsC1C2C3.extConsequence_mono {L : Set (WFormula α)} {X Y : Set (WFormula α)}
    (hXY : X ⊆ Y) : extConsequence L X ⊆ extConsequence L Y := by
  intro φ hφ
  rw [mem_extConsequence_iff] at hφ ⊢
  rcases hφ with ⟨Γ, hΓ, hSub, hImp⟩
  exact ⟨Γ, hΓ, hSub.trans (Set.union_subset_union_left L hXY), hImp⟩

/-- Under `(C1)`–`(C3)`, `extConsequence L` is closed under cuts: if `X ⊆ extConsequence L Y`,
then `extConsequence L X ⊆ extConsequence L Y` (giving `(A3)`). -/
theorem IsC1C2C3.extConsequence_cut {L : Set (WFormula α)} (hL : IsC1C2C3 L)
    {X Y : Set (WFormula α)} (hXY : X ⊆ extConsequence L Y) :
    extConsequence L X ⊆ extConsequence L Y := by
  classical
  have hCl := hL.isClosedAxTRCMAndEA
  intro α₀ hα₀
  rw [mem_extConsequence_iff_bigConj hCl] at hα₀ ⊢
  rcases hα₀ with ⟨Γ, hΓ, hΓSub, hΓImp⟩
  have hAllY : ∀ ψ ∈ Γ, ψ ∈ extConsequence L Y := fun ψ hψ ↦
    (hΓSub (Finset.mem_coe.mpr hψ)).elim (fun hX ↦ hXY hX)
      (fun hMemL ↦ hL.self_subset_extConsequence Y hMemL)
  have hStep : ∀ Δ : Finset (WFormula α), Δ.Nonempty → (∀ ψ ∈ Δ, ψ ∈ extConsequence L Y) →
      ∃ (Θ : Finset (WFormula α)) (hΘ : Θ.Nonempty),
        (Θ : Set (WFormula α)) ⊆ Y ∪ L ∧
        ∀ (hΔ : Δ.Nonempty), (bigConj Θ hΘ).imp (bigConj Δ hΔ) ∈ L := by
    intro Δ
    induction Δ using Finset.induction_on with
    | empty => intro hNe; exact False.elim (Finset.not_nonempty_empty hNe)
    | @insert ψ Δ' _ ih =>
      intro _ hMem
      rcases (mem_extConsequence_iff_bigConj hCl).mp (hMem ψ (Finset.mem_insert_self ψ Δ')) with
        ⟨Θ₁, hΘ₁, hΘ₁Sub, hΘ₁Imp⟩
      by_cases hΔ' : Δ'.Nonempty
      · rcases ih hΔ' (fun χ hχ ↦ hMem χ (Finset.mem_insert_of_mem hχ)) with
          ⟨Θ₂, hΘ₂, hΘ₂Sub, hΘ₂Imp⟩
        refine ⟨Θ₁ ∪ Θ₂, hΘ₁.mono Finset.subset_union_left,
          by rw [Finset.coe_union]; exact Set.union_subset hΘ₁Sub hΘ₂Sub, fun hIns ↦ ?_⟩
        have hCM := hCl.2.2.2.1 hΘ₁Imp (hΘ₂Imp hΔ')
        have hLeft := derives_buildsConj_imp_buildsConj hCl
          (buildsConj_bigConj (Θ₁ ∪ Θ₂) (hΘ₁.mono Finset.subset_union_left))
          (BuildsConj.and (buildsConj_bigConj Θ₁ hΘ₁) (buildsConj_bigConj Θ₂ hΘ₂))
          (Finset.Subset.refl _)
        have hBuildIns : BuildsConj ({ψ} ∪ Δ') (ψ.and (bigConj Δ' hΔ')) :=
          BuildsConj.and (BuildsConj.single ψ) (buildsConj_bigConj Δ' hΔ')
        have hEq : ({ψ} ∪ Δ' : Finset (WFormula α)) = insert ψ Δ' := by ext; simp
        rw [hEq] at hBuildIns
        have hRight := derives_buildsConj_imp_buildsConj hCl hBuildIns
          (buildsConj_bigConj (insert ψ Δ') hIns) (Finset.Subset.refl _)
        exact hCl.2.2.1 (hCl.2.2.1 hLeft hCM) hRight
      · rw [Finset.not_nonempty_iff_eq_empty] at hΔ'
        subst hΔ'
        refine ⟨Θ₁, hΘ₁, hΘ₁Sub, fun hIns ↦ ?_⟩
        exact hCl.2.2.1 hΘ₁Imp (derives_buildsConj_imp_buildsConj hCl (BuildsConj.single ψ)
          (buildsConj_bigConj {ψ} hIns) (Finset.Subset.refl _))
  rcases hStep Γ hΓ hAllY with ⟨Θ, hΘ, hΘSub, hΘImp⟩
  exact ⟨Θ, hΘ, hΘSub, hCl.2.2.1 (hΘImp hΓ) hΓImp⟩

/-- The `ClosureOperator` $\vec{L}$ associated to any set `L` satisfying `(C1)`–`(C3)`. -/
def IsC1C2C3.extConsequenceOp {L : Set (WFormula α)} (hL : IsC1C2C3 L) :
    ClosureOperator (Set (WFormula α)) :=
  ClosureOperator.mk₂
    (extConsequence L)
    hL.subset_extConsequence
    (fun _ _ hXY ↦ hL.extConsequence_cut hXY)

lemma IsC1C2C3.extConsequenceOp_def {L : Set (WFormula α)} (hL : IsC1C2C3 L)
    (X : Set (WFormula α)) : hL.extConsequenceOp X = extConsequence L X := rfl

@[simp, grind =]
lemma IsC1C2C3.mem_extConsequenceOp_iff {L : Set (WFormula α)} (hL : IsC1C2C3 L)
    {X : Set (WFormula α)} {φ : WFormula α} :
    φ ∈ hL.extConsequenceOp X ↔ φ ∈ extConsequence L X := Iff.rfl

/-- Under `(C1)`–`(C3)`, $\vec{L}(\varnothing) = L$. -/
theorem IsC1C2C3.extConsequence_empty {L : Set (WFormula α)} (hL : IsC1C2C3 L) :
    extConsequence L ∅ = L := by
  ext α₀
  constructor
  · intro hMem
    rw [mem_extConsequence_iff_bigConj hL.isClosedAxTRCMAndEA] at hMem
    rcases hMem with ⟨Γ, hΓ, hSub, hImp⟩
    rw [Set.empty_union] at hSub
    exact hL.2.2.2.2.2.2.2.1
      (mem_of_buildsConj_of_ad hL.2.2.2.2.2.1 (buildsConj_bigConj Γ hΓ) hSub) hImp
  · exact fun h ↦ hL.self_subset_extConsequence ∅ h

/-- Under `(C1)`–`(C3)`, `extConsequenceOp` is a standard consequence operation
(`(A4)` structurality and `(A5)` finitariness). -/
theorem IsC1C2C3.extConsequenceOp_isStandard {L : Set (WFormula α)} (hL : IsC1C2C3 L) :
    IsStandardConsequence hL.extConsequenceOp := by
  have hCl := hL.isClosedAxTRCMAndEA
  rw [isStandardConsequence_iff]
  constructor
  · rintro ε X _ ⟨α₀, hα₀, rfl⟩
    rw [IsC1C2C3.mem_extConsequenceOp_iff, mem_extConsequence_iff_bigConj hCl] at hα₀ ⊢
    rcases hα₀ with ⟨Γ, hΓ, hSub, hImp⟩
    refine ⟨Γ.image (WFormula.subst ε), hΓ.image _, ?_, ?_⟩
    · intro ψ hψ
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hψ) with ⟨χ, hχ, rfl⟩
      exact (hSub (Finset.mem_coe.mpr hχ)).elim
        (fun hχX ↦ Or.inl ⟨χ, hχX, rfl⟩)
        (fun hχL ↦ Or.inr (isInvariant_iff.mp hL.1 ε hχL))
    · exact buildsConj_imp_mem_of_closed hCl
        (buildsConj_subst ε (buildsConj_bigConj Γ hΓ))
        (buildsConj_bigConj (Γ.image (WFormula.subst ε)) (hΓ.image _))
        (isInvariant_iff.mp hL.1 ε hImp)
  · intro X α₀ hα₀
    classical
    rw [IsC1C2C3.mem_extConsequenceOp_iff, mem_extConsequence_iff_bigConj hCl] at hα₀
    rcases hα₀ with ⟨Γ, hΓ, hSub, hImp⟩
    refine ⟨Γ.filter (fun ψ ↦ ψ ∈ X),
      fun ψ hψ ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hψ)).2, ?_⟩
    rw [IsC1C2C3.mem_extConsequenceOp_iff, mem_extConsequence_iff_bigConj hCl]
    refine ⟨Γ, hΓ, fun ψ hψ ↦ ?_, hImp⟩
    exact (hSub hψ).elim
      (fun hψX ↦ Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hψ, hψX⟩)))
      Or.inr

/-- Under `(C1)`–`(C3)`, `extConsequenceOp` satisfies `(WD)`. -/
theorem IsC1C2C3.extConsequenceOp_satisfiesWD {L : Set (WFormula α)} (hL : IsC1C2C3 L) :
    SatisfiesWD hL.extConsequenceOp := by
  classical
  have hCl := hL.isClosedAxTRCMAndEA
  rw [satisfiesWD_iff]
  intro Γ hΓ α₀
  rw [IsC1C2C3.extConsequenceOp_def, hL.extConsequence_empty,
    IsC1C2C3.mem_extConsequenceOp_iff, impConjSet_subset_iff_bigConj_of_closed hCl hΓ α₀,
    mem_extConsequence_iff_bigConj hCl]
  constructor
  · exact fun hBig ↦ ⟨Γ, hΓ, Set.subset_union_left, hBig⟩
  · rintro ⟨Δ, hΔ, hΔSub, hΔImp⟩
    have hUnion : (Γ ∪ Δ).Nonempty := hΓ.mono Finset.subset_union_left
    have hUnionImp : (bigConj (Γ ∪ Δ) hUnion).imp α₀ ∈ L :=
      hCl.2.2.1
        (derives_buildsConj_imp_buildsConj hCl
          (buildsConj_bigConj (Γ ∪ Δ) hUnion) (buildsConj_bigConj Δ hΔ)
          Finset.subset_union_right)
        hΔImp
    refine bigConj_filter_notMem_imp hCl hL.2.2.2.2.2.1 hL.2.2.2.2.2.2.1 hUnion hΓ
      Finset.subset_union_left ?_ hUnionImp
    intro ψ hψ hNotΓ
    rcases Finset.mem_union.mp hψ with hψΓ | hψΔ
    · exact False.elim (hNotΓ hψΓ)
    · exact (hΔSub (Finset.mem_coe.mpr hψΔ)).elim
        (fun hψΓ' ↦ False.elim (hNotΓ (Finset.mem_coe.mp hψΓ'))) id

/-- Under `(C1)`–`(C3)`, `extConsequenceOp` satisfies Wójcicki's well-determinedness conditions
`(B1)` and `(B2)`. -/
theorem IsC1C2C3.extConsequenceOp_isWellDeterminedB12 {L : Set (WFormula α)} (hL : IsC1C2C3 L) :
    IsWellDeterminedB12 hL.extConsequenceOp := by
  have hCl := hL.isClosedAxTRCMAndEA
  have hWD := hL.extConsequenceOp_satisfiesWD
  rw [isWellDeterminedB12_iff]
  constructor
  · intro α₀ β₀
    have hInst := hWD {β₀} (Finset.singleton_nonempty β₀) α₀
    simp only [Finset.coe_singleton] at hInst
    rw [IsC1C2C3.extConsequenceOp_def, hL.extConsequence_empty,
      impConjSet_subset_iff_bigConj_of_closed hCl (Finset.singleton_nonempty β₀) α₀] at hInst
    rw [IsC1C2C3.extConsequenceOp_def, hL.extConsequence_empty]
    have hEq : (bigConj {β₀} (Finset.singleton_nonempty β₀)).imp α₀ ∈ L ↔ β₀.imp α₀ ∈ L :=
      ⟨buildsConj_imp_mem_of_closed hCl (buildsConj_bigConj {β₀} _) (BuildsConj.single β₀),
        buildsConj_imp_mem_of_closed hCl (BuildsConj.single β₀) (buildsConj_bigConj {β₀} _)⟩
    exact hEq.symm.trans hInst
  · intro α₀ β₀
    ext γ
    have h1 := hWD {α₀.and β₀} (Finset.singleton_nonempty _) γ
    have h2 := hWD {α₀, β₀} (Finset.insert_nonempty α₀ {β₀}) γ
    simp only [Finset.coe_singleton, Finset.coe_insert] at h1 h2
    rw [IsC1C2C3.extConsequenceOp_def, hL.extConsequence_empty] at h1 h2
    rw [← h1, ← h2,
      impConjSet_subset_iff_bigConj_of_closed hCl (Finset.singleton_nonempty _) γ,
      impConjSet_subset_iff_bigConj_of_closed hCl (Finset.insert_nonempty α₀ {β₀}) γ]
    have hPair : BuildsConj ({α₀} ∪ {β₀}) (α₀.and β₀) :=
      BuildsConj.and (BuildsConj.single α₀) (BuildsConj.single β₀)
    have hEqPair : ({α₀} ∪ {β₀} : Finset (WFormula α)) = {α₀, β₀} := by ext; simp
    rw [hEqPair] at hPair
    exact ⟨fun hBig ↦ buildsConj_imp_mem_of_closed hCl hPair (buildsConj_bigConj {α₀, β₀} _)
        (buildsConj_imp_mem_of_closed hCl (buildsConj_bigConj {α₀.and β₀} _)
          (BuildsConj.single (α₀.and β₀)) hBig),
      fun hBig ↦ buildsConj_imp_mem_of_closed hCl (BuildsConj.single (α₀.and β₀))
        (buildsConj_bigConj {α₀.and β₀} _)
        (buildsConj_imp_mem_of_closed hCl (buildsConj_bigConj {α₀, β₀} _) hPair hBig)⟩

omit [DecidableEq α] in
/-- Every set of formulas satisfying `(C1)`–`(C3)` is deductive. -/
theorem IsC1C2C3.isDeductive {L : Set (WFormula α)} (hL : IsC1C2C3 L) : IsDeductive L := by
  classical
  exact ⟨hL.extConsequenceOp, hL.extConsequenceOp_isStandard,
    hL.extConsequenceOp_isWellDeterminedB12, hL.extConsequence_empty⟩

omit [DecidableEq α] in
/-- A set of formulas `L` is deductive if and only if it satisfies conditions `(C1)`, `(C2)`, and
`(C3)`. -/
theorem isDeductive_iff_isC1C2C3 {L : Set (WFormula α)} : IsDeductive L ↔ IsC1C2C3 L :=
  ⟨IsDeductive.isC1C2C3, IsC1C2C3.isDeductive⟩

/-- If `C` is a standard well-determined consequence operation with `C ∅ = L`, then
`C X = extConsequence L X` for every set `X`. -/
theorem extConsequence_eq_of_isWellDeterminedB12 {L : Set (WFormula α)}
    {C : ClosureOperator (Set (WFormula α))}
    (hStd : IsStandardConsequence C) (hB : IsWellDeterminedB12 C) (hEmpty : C ∅ = L) :
    ∀ X : Set (WFormula α), C X = extConsequence L X := by
  classical
  have hDed : IsDeductive L := ⟨C, hStd, hB, hEmpty⟩
  have hC13 : IsC1C2C3 L := hDed.isC1C2C3
  have hCl := hC13.isClosedAxTRCMAndEA
  have hWD := hB.satisfiesWD
  intro X
  ext α₀
  constructor
  · intro hα₀
    rcases hStd.2 X α₀ hα₀ with ⟨Γ, hΓSub, hαΓ⟩
    by_cases hΓ : Γ.Nonempty
    · have hImp : impConjSet Γ α₀ ⊆ L := by
        rw [← hEmpty]
        exact (hWD Γ hΓ α₀).mpr hαΓ
      exact mem_extConsequence_iff.mpr ⟨Γ, hΓ, hΓSub.trans Set.subset_union_left, hImp⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hΓ
      subst hΓ
      simp only [Finset.coe_empty] at hαΓ
      rw [hEmpty] at hαΓ
      exact hC13.self_subset_extConsequence X hαΓ
  · intro hα₀
    rw [mem_extConsequence_iff_bigConj hCl] at hα₀
    rcases hα₀ with ⟨Γ, hΓ, hΓSub, hΓImp⟩
    let Δ := Γ.filter (fun ψ ↦ ψ ∉ L)
    by_cases hΔ : Δ.Nonempty
    · have hΔImp : (bigConj Δ hΔ).imp α₀ ∈ L := by
        refine bigConj_filter_notMem_imp hCl hC13.2.2.2.2.2.1 hC13.2.2.2.2.2.2.1 hΓ hΔ
          (Finset.filter_subset _ Γ) ?_ hΓImp
        intro ψ hψ hNotΔ
        by_contra hNotL
        exact hNotΔ (Finset.mem_filter.mpr ⟨hψ, hNotL⟩)
      have hΔSubX : (Δ : Set (WFormula α)) ⊆ X := fun ψ hψ ↦
        let hMem := Finset.mem_filter.mp (Finset.mem_coe.mp hψ)
        (hΓSub (Finset.mem_coe.mpr hMem.1)).elim id (fun hL ↦ False.elim (hMem.2 hL))
      have hImpSet : impConjSet Δ α₀ ⊆ C ∅ := by
        rw [hEmpty]
        exact (impConjSet_subset_iff_bigConj_of_closed hCl hΔ α₀).mpr hΔImp
      exact C.monotone hΔSubX ((hWD Δ hΔ α₀).mp hImpSet)
    · rw [Finset.not_nonempty_iff_eq_empty] at hΔ
      have hΓL : (Γ : Set (WFormula α)) ⊆ L := fun ψ hψ ↦ by
        by_contra hNotL
        have hMem : ψ ∈ Δ := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hψ, hNotL⟩
        rw [hΔ] at hMem
        exact Finset.notMem_empty ψ hMem
      have hαL : α₀ ∈ L :=
        hC13.2.2.2.2.2.2.2.1
          (mem_of_buildsConj_of_ad hC13.2.2.2.2.2.1 (buildsConj_bigConj Γ hΓ) hΓL) hΓImp
      rw [← hEmpty] at hαL
      exact C.monotone (Set.empty_subset X) hαL

/-- Uniqueness of well-determined consequence operations as equality of `ClosureOperator`s. -/
theorem extConsequenceOp_eq_of_isWellDeterminedB12 {L : Set (WFormula α)} (hL : IsC1C2C3 L)
    {C : ClosureOperator (Set (WFormula α))}
    (hStd : IsStandardConsequence C) (hB : IsWellDeterminedB12 C) (hEmpty : C ∅ = L) :
    C = hL.extConsequenceOp := by
  ext X φ
  exact Set.ext_iff.mp (extConsequence_eq_of_isWellDeterminedB12 hStd hB hEmpty X) φ

omit [DecidableEq α] in
/-- `logicW` is a deductive set. -/
theorem logicW_isDeductive : IsDeductive (logicW : Set (WFormula α)) :=
  logicW_isC1C2C3.isDeductive

omit [DecidableEq α] in
/-- `logicW` is the least deductive set of formulas. -/
theorem logicW_le_of_isDeductive {L : Set (WFormula α)} (hL : IsDeductive L) :
    (logicW : Set (WFormula α)) ⊆ L :=
  logicW_subset_of_isC1C2C3 hL.isC1C2C3

/-- The minimal well-determined logic $W = \vec{\mathbf{W}}$ as a `ClosureOperator`. -/
def minimalWDOp : ClosureOperator (Set (WFormula α)) :=
  logicW_isC1C2C3.extConsequenceOp

lemma minimalWDOp_def (X : Set (WFormula α)) :
    minimalWDOp X = extConsequence logicW X := rfl

@[simp, grind =]
lemma mem_minimalWDOp_iff {X : Set (WFormula α)} {φ : WFormula α} :
    φ ∈ minimalWDOp X ↔ φ ∈ extConsequence logicW X := Iff.rfl

@[simp, grind =]
lemma minimalWDOp_empty : minimalWDOp (∅ : Set (WFormula α)) = logicW :=
  logicW_isC1C2C3.extConsequence_empty

/-- `minimalWDOp` is a standard consequence operation. -/
theorem minimalWDOp_isStandard :
    IsStandardConsequence (minimalWDOp : ClosureOperator (Set (WFormula α))) :=
  logicW_isC1C2C3.extConsequenceOp_isStandard

/-- `minimalWDOp` satisfies `(B1)` and `(B2)`. -/
theorem minimalWDOp_isWellDeterminedB12 :
    IsWellDeterminedB12 (minimalWDOp : ClosureOperator (Set (WFormula α))) :=
  logicW_isC1C2C3.extConsequenceOp_isWellDeterminedB12

/-- `minimalWDOp` is the least standard well-determined consequence operation under pointwise
inclusion (`C₁ ⩽ C₂` iff `∀ X, C₁ X ⊆ C₂ X`). -/
theorem minimalWDOp_le_of_isWellDetermined {C : ClosureOperator (Set (WFormula α))}
    (hStd : IsStandardConsequence C) (hB : IsWellDeterminedB12 C) :
    ∀ X : Set (WFormula α), minimalWDOp X ⊆ C X := by
  intro X φ hφ
  have hSubL : (logicW : Set (WFormula α)) ⊆ C ∅ :=
    logicW_le_of_isDeductive ⟨C, hStd, hB, rfl⟩
  rw [extConsequence_eq_of_isWellDeterminedB12 hStd hB rfl X, mem_extConsequence_iff]
  rw [mem_minimalWDOp_iff, mem_extConsequence_iff] at hφ
  rcases hφ with ⟨Γ, hΓ, hSub, hImp⟩
  exact ⟨Γ, hΓ, hSub.trans (Set.union_subset_union_right X hSubL), hImp.trans hSubL⟩

end ConjEquivAndDeductive

end Papers.arxiv_2607_15664
