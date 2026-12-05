module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Rosella, Yale Weiss, "Post
   Completeness in Conditional Logic", arXiv:2607.21320, https://arxiv.org/abs/2607.21320v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2607_21320.Semantics
public import Papers.arxiv_2607_21320.PostAndLattices

/-!
# Uncountable Families of Post Complete Conditional Logics

This module formalizes Section 3.3 ("Further results on Post completeness") of Giuliano Rosella
and Yale Weiss, *Post Completeness in Conditional Logic* (`arXiv:2607.21320v1`), together with
the exact `2 ^ ℵ₀` coatom cardinalities of `NExt(CK)` and `RExt(CR)`.

## Main definitions and results

* **Recursive closed formulas and single-world formula selection frames**:
  `iterTopConj`, `ckFormulaX`, `ckGamma`, `ckRecFrameClass`, `ckRecPUnitFrames`, and
  `ckRecWitnessFrame`, establishing pullback closure and showing that for every `Δ ⊆ ckGamma`,
  `formulaClassLogic (ckRecFrameClass Δ)` is a consistent seminormal conditional logic whose
  conditional-logic extensions are all seminormal and pairwise mutually inconsistent across
  distinct subsets `Δ`, yielding `2 ^ ℵ₀` seminormal Post complete extensions of `logicCk` and
  `2 ^ ℵ₀` coatoms of `nExt logicCk`.
* **`I`-nest proposition selection frames and the Post number of `CK`**:
  `NestWorld`, `nestFrame`, `nestRel`, `nestRelIter`, `nestSuccs`, `nestIterSuccs`, `iterDiaTop`,
  and `ckIndepSet`, proving root evaluation of iterated possibility-necessity formulas on
  `I`-nest models, `CK`-independence of `ckIndepSet`, and `postNumber logicCK = 2 ^ ℵ₀` (along
  with the immediate corollaries for `logicCR`, `logicCk`, `logicCr`, and `logicPL`).
* **Coatom cardinalities of `NExt(CK)` and `RExt(CR)`**:
  `atomChainFormula` and `natCoatomFrame`, constructing `2 ^ ℵ₀` pairwise mutually inconsistent
  consistent normal logics over `ℕ` and deducing that both `NExt logicCK` and `RExt logicCR`
  have `2 ^ ℵ₀` coatoms.

## Source correspondence

* Recursive closed formulas `X_i` and `Γ`:
  `iterTopConj`, `ckFormulaX`, `ckGamma`, `ckGamma_subset_fmBot`, `cardinal_mk_ckGamma`.
* Frame classes `C^Δ`:
  `ckRecFrameClass`, `ckRecPUnitFrames`, `formulaClassLogic_ckRecFrameClass_eq_punit`.
* Consistency and seminormality of `L(C^Δ)`:
  `pullbackSubst_mem_ckRecFrameClass`, `isSeminormal_and_consistent_ckDeltaLogic`.
* Separation and RCEC-implication properties of `L(C^Δ)`:
  `delta_subset_ckDeltaLogic`, `neg_diff_subset_ckDeltaLogic`, `rcec_imp_mem_ckDeltaLogic`,
  `ckDeltaLogic_spec`.
* Continuum-many seminormal Post complete extensions of `Ck`:
  `cardinal_seminormal_postComplete_extensions_logicCk`, `cardinal_coatoms_nExt_logicCk`.
* `I`-nest frames and the `∅`-nest frame:
  `NestWorld`, `nestFrame`, `nestRel`, `nestRelIter`, `nestSuccs`, `nestIterSuccs`,
  `nestIterSuccs_empty_root`.
* Structural properties of `I`-nest frames:
  `nestFrame_select_eq_nestSuccs`, `nestSuccs_node`, `nestIterSuccs_root`.
* Root truth condition and `CK`-independence:
  `satisfies_iterDiaTop_iff`, `satisfies_root_iterDiaTop_box_bot_iff`,
  `isIndependent_logicCK_ckIndepSet`.
* Continuum-many Post complete extensions of `CK`:
  `postNumber_logicCK`.

## Formalization Notes

Section 3.1 (line 300 of `main.tex`) remarks in passing that knowing the number of normal or
regular Post complete extensions of a logic settles the number of coatoms of `NExt(CK)` or
`RExt(CR)`. Because a coatom of `NExt(CK)` (respectively `RExt(CR)`) is maximal only among
consistent *normal* (respectively *regular*) conditional logics and need not be Post complete in
`Ext(CK)` (`Ext(CR)`), the two notions diverge: `NExt logicCK` and `RExt logicCR` each possess
`2 ^ ℵ₀` coatoms (`cardinal_coatoms_nExt_logicCK`, `cardinal_coatoms_rExt_logicCR`). See
`README.md#formalization-notes`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2607_21320

/-! ### Shared logical consistency and cardinality helpers -/

private theorem not_isConsistentLogic_of_mem_and_neg_mem {K : Set Fm} (hK : IsCondLogic K)
    {φ : Fm} (hφ : φ ∈ K) (hneg : φ.neg ∈ K) : ¬ IsConsistentLogic K := by
  rw [isConsistentLogic_iff, not_not]
  refine hK.mem_of_tautology_imp₂ (CondFormula.isTautology_iff.mpr (fun v c ↦ ?_)) hφ hneg
  simp only [CondFormula.boolEval_imp, CondFormula.boolEval_neg, CondFormula.boolEval_bot]
  cases φ.boolEval v c <;> rfl

private theorem set_eq_of_consistent_common_ext {α : Type} {S₁ S₂ : Set α} {f : α → Fm}
    {K : Set Fm} (hK : IsCondLogic K) (hCons : IsConsistentLogic K)
    (hmem₁ : ∀ x ∈ S₁, f x ∈ K) (hnmem₁ : ∀ x, x ∉ S₁ → (f x).neg ∈ K)
    (hmem₂ : ∀ x ∈ S₂, f x ∈ K) (hnmem₂ : ∀ x, x ∉ S₂ → (f x).neg ∈ K) :
    S₁ = S₂ := by
  ext x
  constructor
  · intro hx₁
    by_contra hx₂
    exact not_isConsistentLogic_of_mem_and_neg_mem hK (hmem₁ x hx₁) (hnmem₂ x hx₂) hCons
  · intro hx₂
    by_contra hx₁
    exact not_isConsistentLogic_of_mem_and_neg_mem hK (hmem₂ x hx₂) (hnmem₁ x hx₁) hCons

private theorem cardinal_mk_pnat_eq_aleph0 : Cardinal.mk ℕ+ = Cardinal.aleph0 := by
  rw [Cardinal.mk_congr Equiv.pnatEquivNat, Cardinal.mk_nat]

private theorem cardinal_mk_set_pnat : Cardinal.mk (Set ℕ+) = 2 ^ Cardinal.aleph0 := by
  rw [Cardinal.mk_set, cardinal_mk_pnat_eq_aleph0]

/-! ### Recursive closed formulas and seminormal extensions of `Ck`
(`\label{Definition:CkRecursiveFormulae}`–`\label{Theorem:CkSeminormalExtensions}`) -/

/-- Iterated conjunction of `⊤` with `n` binary conjunction steps: `iterTopConj 0 = ⊤` and
`iterTopConj (n + 1) = iterTopConj n ∧ ⊤`. -/
def iterTopConj : ℕ → Fm
  | 0 => .top
  | n + 1 => (iterTopConj n).and .top

@[simp] theorem iterTopConj_zero : iterTopConj 0 = .top := by rfl

@[simp] theorem iterTopConj_succ (n : ℕ) :
    iterTopConj (n + 1) = (iterTopConj n).and .top := by rfl

/-- Every iterated conjunction `iterTopConj n` is variable-free. -/
@[simp] theorem isClosed_iterTopConj (n : ℕ) : (iterTopConj n).IsClosed := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Syntactic size of `iterTopConj` is strictly increasing. -/
theorem size_iterTopConj_strictMono : StrictMono (fun n ↦ (iterTopConj n).size) := by
  refine strictMono_nat_of_lt_succ (fun n ↦ ?_)
  simp [CondFormula.and_def, CondFormula.top_def]
  omega

/-- The `i`-fold conjunction `X_i = ⋀_{k ≤ i} ⊤` indexed by `i : ℕ+`. -/
def ckFormulaX (i : ℕ+) : Fm :=
  iterTopConj (i.val - 1)

theorem ckFormulaX_def (i : ℕ+) : ckFormulaX i = iterTopConj (i.val - 1) := by rfl

/-- Every formula `ckFormulaX i` is closed (variable-free). -/
@[simp] theorem isClosed_ckFormulaX (i : ℕ+) : (ckFormulaX i).IsClosed :=
  isClosed_iterTopConj (i.val - 1)

/-- Strict monotonicity of the syntactic size of `ckFormulaX`. -/
theorem size_ckFormulaX_lt_of_lt {i j : ℕ+} (hij : i < j) :
    (ckFormulaX i).size < (ckFormulaX j).size := by
  have hsub : i.val - 1 < j.val - 1 := by
    have hi : 1 ≤ i.val := i.pos
    have hj : i.val < j.val := hij
    omega
  exact size_iterTopConj_strictMono hsub

/-- The indexed family `ckFormulaX : ℕ+ → Fm` is injective. -/
theorem ckFormulaX_injective : Function.Injective ckFormulaX := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd (congrArg CondFormula.size hij) (ne_of_lt (size_ckFormulaX_lt_of_lt hlt))
  · rfl
  · exact absurd (congrArg CondFormula.size hij) (ne_of_gt (size_ckFormulaX_lt_of_lt hgt))

/-- Injectivity of the closed conditional family `j ↦ ckFormulaX j ⊞ ⊥`. -/
theorem ckFormulaX_boxright_bot_injective :
    Function.Injective (fun j : ℕ+ ↦ (ckFormulaX j).boxright .bot) := by
  intro i j hij
  injection hij with hX _
  exact ckFormulaX_injective hX

/-- The countably infinite set `Γ = {X_j ⊞ ⊥ : j ∈ ℕ+}` of closed conditional formulas. -/
def ckGamma : Set Fm :=
  {φ : Fm | ∃ j : ℕ+, φ = (ckFormulaX j).boxright .bot}

theorem ckGamma_def : ckGamma = {φ : Fm | ∃ j : ℕ+, φ = (ckFormulaX j).boxright .bot} := by rfl

@[simp] theorem mem_ckGamma_iff {φ : Fm} :
    φ ∈ ckGamma ↔ ∃ j : ℕ+, φ = (ckFormulaX j).boxright .bot := Iff.rfl

/-- Every formula `ckFormulaX j ⊞ ⊥` belongs to `ckGamma`. -/
theorem ckFormulaX_boxright_bot_mem_ckGamma (j : ℕ+) :
    (ckFormulaX j).boxright .bot ∈ ckGamma :=
  ⟨j, rfl⟩

/-- Every formula in `ckGamma` belongs to the closed fragment `fmBot`. -/
theorem ckGamma_subset_fmBot : ckGamma ⊆ fmBot := by
  rintro φ ⟨j, rfl⟩
  simp

/-- Canonical bijection between `ℕ+` and `ckGamma`. -/
noncomputable def pnatEquivCkGamma : ℕ+ ≃ ckGamma :=
  Equiv.ofBijective
    (fun j ↦ ⟨(ckFormulaX j).boxright .bot, ckFormulaX_boxright_bot_mem_ckGamma j⟩)
    ⟨fun i j h ↦ ckFormulaX_boxright_bot_injective (congrArg Subtype.val h),
      by rintro ⟨_, j, rfl⟩; exact ⟨j, rfl⟩⟩

/-- The cardinality of `ckGamma` is `ℵ₀`. -/
theorem cardinal_mk_ckGamma : Cardinal.mk ckGamma = Cardinal.aleph0 := by
  rw [← Cardinal.mk_congr pnatEquivCkGamma, cardinal_mk_pnat_eq_aleph0]

/-- There are `2 ^ ℵ₀` subsets `Δ ⊆ ckGamma`. -/
theorem cardinal_mk_subsets_ckGamma :
    Cardinal.mk {Δ : Set Fm // Δ ⊆ ckGamma} = 2 ^ Cardinal.aleph0 := by
  let e : {Δ : Set Fm // Δ ⊆ ckGamma} ≃ Set ckGamma :=
    { toFun := fun d ↦ {x : ckGamma | (x : Fm) ∈ d.1}
      invFun := fun S ↦ ⟨Subtype.val '' S, by rintro _ ⟨x, _, rfl⟩; exact x.2⟩
      left_inv := fun d ↦ Subtype.ext (by
        ext φ
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hx
        · intro hφ
          exact ⟨⟨φ, d.2 hφ⟩, hφ, rfl⟩)
      right_inv := fun S ↦ by
        ext x
        constructor
        · rintro ⟨y, hy, hyx⟩
          exact Subtype.ext hyx ▸ hy
        · intro hx
          exact ⟨x, hx, rfl⟩ }
  rw [Cardinal.mk_congr e, Cardinal.mk_set, cardinal_mk_ckGamma]

/-- Class `C^Δ` of single-world formula selection frames selecting `{a}` on `X_k` when
`X_k ⊞ ⊥ ∈ Γ \ Δ` and `∅` on `X_k` when `X_k ⊞ ⊥ ∈ Δ`. -/
def ckRecFrameClass (Δ : Set Fm) : Set FormulaSelectionFrame.{0} :=
  {F : FormulaSelectionFrame.{0} |
    Subsingleton F.World ∧
    (∀ k : ℕ+, (ckFormulaX k).boxright .bot ∈ ckGamma \ Δ →
      ∀ a : F.World, F.select a (ckFormulaX k) = {a}) ∧
    (∀ k : ℕ+, (ckFormulaX k).boxright .bot ∈ Δ →
      ∀ a : F.World, F.select a (ckFormulaX k) = ∅)}

theorem ckRecFrameClass_def (Δ : Set Fm) :
    ckRecFrameClass Δ =
      {F : FormulaSelectionFrame.{0} |
        Subsingleton F.World ∧
        (∀ k : ℕ+, (ckFormulaX k).boxright .bot ∈ ckGamma \ Δ →
          ∀ a : F.World, F.select a (ckFormulaX k) = {a}) ∧
        (∀ k : ℕ+, (ckFormulaX k).boxright .bot ∈ Δ →
          ∀ a : F.World, F.select a (ckFormulaX k) = ∅)} := by rfl

/-- Subclass of `ckRecFrameClass Δ` whose carrier world type is `PUnit`. -/
def ckRecPUnitFrames (Δ : Set Fm) : Set FormulaSelectionFrame.{0} :=
  {F : FormulaSelectionFrame.{0} | F.World = PUnit ∧ F ∈ ckRecFrameClass Δ}

theorem ckRecPUnitFrames_def (Δ : Set Fm) :
    ckRecPUnitFrames Δ =
      {F : FormulaSelectionFrame.{0} | F.World = PUnit ∧ F ∈ ckRecFrameClass Δ} := by rfl

theorem ckRecPUnitFrames_subset (Δ : Set Fm) :
    ckRecPUnitFrames Δ ⊆ ckRecFrameClass Δ :=
  fun _ hF ↦ hF.2

/-- Explicit witness frame in `ckRecFrameClass Δ` on `PUnit`, selecting `∅` when `ψ ⊞ ⊥ ∈ Δ`
and `{PUnit.unit}` otherwise. -/
abbrev ckRecWitnessFrame (Δ : Set Fm) : FormulaSelectionFrame.{0} where
  World := PUnit
  nonempty_world := ⟨PUnit.unit⟩
  select _ ψ := Set.ofPred (fun _ : PUnit ↦ ψ.boxright .bot ∉ Δ)

/-- The witness frame `ckRecWitnessFrame Δ` belongs to `ckRecPUnitFrames Δ`. -/
theorem ckRecWitnessFrame_mem_ckRecPUnitFrames (Δ : Set Fm) :
    ckRecWitnessFrame Δ ∈ ckRecPUnitFrames Δ := by
  refine ⟨rfl, inferInstance, ?_, ?_⟩
  · intro k hk a
    ext u
    cases a
    cases u
    simp [ckRecWitnessFrame, hk.2]
  · intro k hk a
    ext u
    simp [ckRecWitnessFrame, hk]

/-- The witness frame `ckRecWitnessFrame Δ` belongs to `ckRecFrameClass Δ`. -/
theorem ckRecWitnessFrame_mem_ckRecFrameClass (Δ : Set Fm) :
    ckRecWitnessFrame Δ ∈ ckRecFrameClass Δ :=
  (ckRecWitnessFrame_mem_ckRecPUnitFrames Δ).2

/-- The frame class `ckRecFrameClass Δ` is nonempty for every `Δ`. -/
theorem nonempty_ckRecFrameClass (Δ : Set Fm) : (ckRecFrameClass Δ).Nonempty :=
  ⟨ckRecWitnessFrame Δ, ckRecWitnessFrame_mem_ckRecFrameClass Δ⟩

/-- Restricting `ckRecFrameClass Δ` to frames with carrier `PUnit` does not alter the
validated conditional logic. -/
theorem formulaClassLogic_ckRecFrameClass_eq_punit (Δ : Set Fm) :
    formulaClassLogic (ckRecFrameClass Δ) = formulaClassLogic (ckRecPUnitFrames Δ) := by
  ext φ
  simp only [mem_formulaClassLogic_iff, formulaClassValidates_iff,
    FormulaSelectionFrame.validates_iff, FormulaSelectionModel.validates_iff]
  constructor
  · intro h F hF M w
    exact h F hF.2 M w
  · intro h F hF M w
    rcases hF with ⟨hSub, hDiff, hMem⟩
    let F₀ : FormulaSelectionFrame.{0} :=
      { World := PUnit
        nonempty_world := ⟨PUnit.unit⟩
        select := fun _ ψ ↦ Set.ofPred (fun _ : PUnit ↦ w ∈ F.select w ψ) }
    have hF₀ : F₀ ∈ ckRecPUnitFrames Δ := by
      refine ⟨rfl, inferInstance, ?_, ?_⟩
      · intro k hk a
        ext u
        cases a
        cases u
        simp [F₀, hDiff k hk w]
      · intro k hk a
        ext u
        simp [F₀, hMem k hk w]
    let M₀ : FormulaSelectionModel F₀ :=
      ⟨fun p ↦ Set.ofPred (fun _ : PUnit ↦ w ∈ M.val p)⟩
    have hEquiv : ∀ θ : Fm, M₀.satisfies PUnit.unit θ ↔ M.satisfies w θ := by
      intro θ
      induction θ with
      | var p =>
        rw [FormulaSelectionModel.satisfies_var, FormulaSelectionModel.satisfies_var]
        exact Iff.rfl
      | bot => simp
      | neg α ih => simp [ih]
      | or α β ihα ihβ => simp [ihα, ihβ]
      | boxright α β ihα ihβ =>
        simp only [FormulaSelectionModel.satisfies_boxright,
          FormulaSelectionModel.mem_truthSet_iff, Set.subset_def]
        constructor
        · intro hsub x hx
          have hxw : x = w := hSub.elim x w
          subst hxw
          exact ihβ.mp (hsub PUnit.unit hx)
        · intro hsub u hu
          cases u
          exact ihβ.mpr (hsub w hu)
    exact (hEquiv φ).mp (h F₀ hF₀ M₀ PUnit.unit)

/-- Substitution pullback preserves membership in `ckRecFrameClass Δ` because every
`ckFormulaX k` is closed. -/
theorem pullbackSubst_mem_ckRecFrameClass {Δ : Set Fm} {F : FormulaSelectionFrame.{0}}
    (hF : F ∈ ckRecFrameClass Δ) (σ : PropVar → Fm) :
    F.pullbackSubst σ ∈ ckRecFrameClass Δ := by
  rcases hF with ⟨hSub, hDiff, hMem⟩
  refine ⟨hSub, ?_, ?_⟩
  · intro k hk a
    change F.select a ((ckFormulaX k).subst σ) = {a}
    rw [CondFormula.subst_eq_self_of_isClosed (isClosed_ckFormulaX k)]
    exact hDiff k hk a
  · intro k hk a
    change F.select a ((ckFormulaX k).subst σ) = ∅
    rw [CondFormula.subst_eq_self_of_isClosed (isClosed_ckFormulaX k)]
    exact hMem k hk a

/-- For every `Δ : Set Fm`, the logic of `ckRecFrameClass Δ` is a consistent seminormal
conditional logic. -/
theorem isSeminormal_and_consistent_ckDeltaLogic (Δ : Set Fm) :
    IsSeminormal (formulaClassLogic (ckRecFrameClass Δ)) ∧
    IsConsistentLogic (formulaClassLogic (ckRecFrameClass Δ)) :=
  ⟨isSeminormal_formulaClassLogic_of_pullbackClosed
      (fun _ hF σ ↦ pullbackSubst_mem_ckRecFrameClass hF σ),
    isConsistentLogic_formulaClassLogic_of_nonempty (nonempty_ckRecFrameClass Δ)⟩

/-- Every subset `Δ ⊆ ckGamma` is contained in `formulaClassLogic (ckRecFrameClass Δ)`. -/
theorem delta_subset_ckDeltaLogic {Δ : Set Fm} (hΔ : Δ ⊆ ckGamma) :
    Δ ⊆ formulaClassLogic (ckRecFrameClass Δ) := by
  intro φ hφ
  obtain ⟨k, rfl⟩ := hΔ hφ
  rw [mem_formulaClassLogic_iff, formulaClassValidates_iff]
  intro F hF
  rw [FormulaSelectionFrame.validates_iff]
  intro M
  rw [FormulaSelectionModel.validates_iff]
  intro a
  simp [hF.2.2 k hφ a]

/-- For every `X_k ⊞ ⊥ ∈ ckGamma \ Δ`, its negation `¬(X_k ⊞ ⊥)` belongs to
`formulaClassLogic (ckRecFrameClass Δ)`. -/
theorem neg_diff_subset_ckDeltaLogic (Δ : Set Fm) :
    {ψ : Fm | ∃ k : ℕ+, (ckFormulaX k).boxright .bot ∈ ckGamma \ Δ ∧
      ψ = ((ckFormulaX k).boxright .bot).neg} ⊆
      formulaClassLogic (ckRecFrameClass Δ) := by
  rintro _ ⟨k, hk, rfl⟩
  rw [mem_formulaClassLogic_iff, formulaClassValidates_iff]
  intro F hF
  rw [FormulaSelectionFrame.validates_iff]
  intro M
  rw [FormulaSelectionModel.validates_iff]
  intro a
  simp [hF.2.1 k hk a]

/-- The object-language RCEC implication `(φ ↔ ψ) → ((θ ⊞ φ) ↔ (θ ⊞ ψ))` is valid on every
single-world frame in `ckRecFrameClass Δ`. -/
theorem rcec_imp_mem_ckDeltaLogic (Δ : Set Fm) (φ ψ θ : Fm) :
    (φ.iff ψ).imp ((θ.boxright φ).iff (θ.boxright ψ)) ∈
      formulaClassLogic (ckRecFrameClass Δ) := by
  rw [mem_formulaClassLogic_iff, formulaClassValidates_iff]
  intro F hF
  rcases hF with ⟨hSub, _, _⟩
  rw [FormulaSelectionFrame.validates_iff]
  intro M
  rw [FormulaSelectionModel.validates_iff]
  intro a
  rw [FormulaSelectionModel.satisfies_imp, FormulaSelectionModel.satisfies_iff,
    FormulaSelectionModel.satisfies_iff]
  intro hiff
  have hTruth : M.truthSet φ = M.truthSet ψ := by
    ext x
    rw [hSub.elim x a]
    simpa using hiff
  simp [hTruth]

/-- Combined containment properties of `formulaClassLogic (ckRecFrameClass Δ)` for `Δ ⊆ ckGamma`:
containment of `Δ`, containment of negated formulas outside `Δ`, and object-language RCEC
implications. -/
theorem ckDeltaLogic_spec {Δ : Set Fm} (hΔ : Δ ⊆ ckGamma) :
    Δ ⊆ formulaClassLogic (ckRecFrameClass Δ) ∧
    {ψ : Fm | ∃ k : ℕ+, (ckFormulaX k).boxright .bot ∈ ckGamma \ Δ ∧
      ψ = ((ckFormulaX k).boxright .bot).neg} ⊆
      formulaClassLogic (ckRecFrameClass Δ) ∧
    (∀ φ ψ θ : Fm,
      (φ.iff ψ).imp ((θ.boxright φ).iff (θ.boxright ψ)) ∈
        formulaClassLogic (ckRecFrameClass Δ)) :=
  ⟨delta_subset_ckDeltaLogic hΔ, neg_diff_subset_ckDeltaLogic Δ, rcec_imp_mem_ckDeltaLogic Δ⟩

/-- Every conditional-logic extension of `formulaClassLogic (ckRecFrameClass Δ)` is seminormal. -/
theorem isSeminormal_of_ckDeltaLogic_subset {Δ K : Set Fm} (hK : IsCondLogic K)
    (hSub : formulaClassLogic (ckRecFrameClass Δ) ⊆ K) : IsSeminormal K := by
  have hBase : IsSeminormal (formulaClassLogic (ckRecFrameClass Δ)) :=
    (isSeminormal_and_consistent_ckDeltaLogic Δ).1
  refine isSeminormal_iff.mpr ⟨isSemiregular_iff.mpr ⟨hK, ?_, ?_, ?_⟩, ?_⟩
  · exact fun φ ψ θ ↦ hSub (hBase.isSemiregular.cm φ ψ θ)
  · exact fun φ ψ θ ↦ hSub (hBase.isSemiregular.cc φ ψ θ)
  · rw [closedRCEC_iff]
    intro φ ψ θ hiff
    exact hK.mp hiff (hSub (rcec_imp_mem_ckDeltaLogic Δ φ ψ θ))
  · exact fun φ ↦ hSub (hBase.cn φ)

/-- For distinct subsets `Δ₁, Δ₂ ⊆ ckGamma`, `formulaClassLogic (ckRecFrameClass Δ₁)` and
`formulaClassLogic (ckRecFrameClass Δ₂)` have no consistent common conditional-logic extension. -/
theorem not_consistent_common_ext_ckDeltaLogic {Δ₁ Δ₂ K : Set Fm}
    (hΔ₁ : Δ₁ ⊆ ckGamma) (hΔ₂ : Δ₂ ⊆ ckGamma) (hne : Δ₁ ≠ Δ₂) (hK : IsCondLogic K)
    (hSub₁ : formulaClassLogic (ckRecFrameClass Δ₁) ⊆ K)
    (hSub₂ : formulaClassLogic (ckRecFrameClass Δ₂) ⊆ K) :
    ¬ IsConsistentLogic K := by
  intro hCons
  let S₁ : Set ckGamma := {x : ckGamma | (x : Fm) ∈ Δ₁}
  let S₂ : Set ckGamma := {x : ckGamma | (x : Fm) ∈ Δ₂}
  have hS : S₁ = S₂ := by
    refine set_eq_of_consistent_common_ext (f := Subtype.val) hK hCons ?_ ?_ ?_ ?_
    · intro x hx
      exact hSub₁ (delta_subset_ckDeltaLogic hΔ₁ hx)
    · rintro ⟨_, k, rfl⟩ hx
      exact hSub₁ (neg_diff_subset_ckDeltaLogic Δ₁
        ⟨k, ⟨ckFormulaX_boxright_bot_mem_ckGamma k, hx⟩, rfl⟩)
    · intro x hx
      exact hSub₂ (delta_subset_ckDeltaLogic hΔ₂ hx)
    · rintro ⟨_, k, rfl⟩ hx
      exact hSub₂ (neg_diff_subset_ckDeltaLogic Δ₂
        ⟨k, ⟨ckFormulaX_boxright_bot_mem_ckGamma k, hx⟩, rfl⟩)
  apply hne
  ext φ
  constructor
  · intro hφ
    have hmem : (⟨φ, hΔ₁ hφ⟩ : ckGamma) ∈ S₁ := hφ
    rw [hS] at hmem
    exact hmem
  · intro hφ
    have hmem : (⟨φ, hΔ₂ hφ⟩ : ckGamma) ∈ S₂ := hφ
    rw [← hS] at hmem
    exact hmem

/-- The seminormal conditional logic `logicCk` has exactly `2 ^ ℵ₀` seminormal Post complete
extensions. -/
theorem cardinal_seminormal_postComplete_extensions_logicCk :
    Cardinal.mk {K : Set Fm // IsSeminormal K ∧ logicCk ⊆ K ∧ IsPostComplete K} =
      2 ^ Cardinal.aleph0 := by
  apply le_antisymm
  · calc
      Cardinal.mk {K : Set Fm // IsSeminormal K ∧ logicCk ⊆ K ∧ IsPostComplete K}
          ≤ Cardinal.mk (Set Fm) := Cardinal.mk_subtype_le _
      _ = 2 ^ Cardinal.aleph0 := cardinal_mk_set_fm
  · rw [← cardinal_mk_subsets_ckGamma]
    have hex : ∀ d : {Δ : Set Fm // Δ ⊆ ckGamma},
        ∃ K : Set Fm, formulaClassLogic (ckRecFrameClass d.1) ⊆ K ∧ IsPostComplete K := by
      intro d
      have hBase := isSeminormal_and_consistent_ckDeltaLogic d.1
      exact exists_postComplete_extension hBase.1.isCondLogic hBase.2
    choose K hSub hPost using hex
    refine Cardinal.mk_le_of_injective (f := fun d ↦
      ⟨K d, isSeminormal_of_ckDeltaLogic_subset (hPost d).isCondLogic (hSub d),
        logicCk_subset (isSeminormal_of_ckDeltaLogic_subset (hPost d).isCondLogic (hSub d)),
        hPost d⟩) ?_
    intro d₁ d₂ hEq
    have hKeq : K d₁ = K d₂ := congrArg Subtype.val hEq
    apply Subtype.ext
    by_contra hne
    exact not_consistent_common_ext_ckDeltaLogic d₁.2 d₂.2 hne
      (hPost d₁).isCondLogic (hSub d₁) (hKeq ▸ hSub d₂) (hPost d₁).isConsistentLogic

/-- The lattice `nExt logicCk` of seminormal extensions of `logicCk` has `2 ^ ℵ₀` coatoms. -/
theorem cardinal_coatoms_nExt_logicCk :
    Cardinal.mk {K : nExt logicCk // IsCoatom K} = 2 ^ Cardinal.aleph0 := by
  apply le_antisymm
  · calc
      Cardinal.mk {K : nExt logicCk // IsCoatom K}
          ≤ Cardinal.mk (Set Fm) := by
            refine Cardinal.mk_le_of_injective (f := fun K ↦ K.1.carrier) ?_
            rintro ⟨K₁, _⟩ ⟨K₂, _⟩ h
            exact Subtype.ext (nExt.ext h)
      _ = 2 ^ Cardinal.aleph0 := cardinal_mk_set_fm
  · rw [← cardinal_seminormal_postComplete_extensions_logicCk]
    refine Cardinal.mk_le_of_injective
      (f := fun K : {K : Set Fm // IsSeminormal K ∧ logicCk ⊆ K ∧ IsPostComplete K} ↦
        ⟨⟨K.1, K.2.1, K.2.2.1⟩,
          (nExt.isCoatom_iff _).mpr ⟨K.2.2.2.isConsistentLogic,
            fun K' hK' hlt ↦ (isPostComplete_iff.mp K.2.2.2).2.2 K' hK'.isCondLogic hlt⟩⟩) ?_
    rintro ⟨K₁, _⟩ ⟨K₂, _⟩ h
    exact Subtype.ext (congrArg (fun x : {K : nExt logicCk // IsCoatom K} ↦ x.1.carrier) h)

/-! ### `I`-nest frames and the Post number of `CK`
(`\label{def:broom}`–`\label{theorem:CKextensions}`) -/

/-- World type `Ω^I` of the `I`-nest frame: a root `0` together with pairs `(n, k)` for
`n ∈ ℕ+ \ I` and `1 ≤ k ≤ n`. -/
inductive NestWorld (I : Set ℕ+) : Type
  | root : NestWorld I
  | node (n : ℕ+) (hn : n ∉ I) (k : ℕ+) (hk : k ≤ n) : NestWorld I
  deriving DecidableEq

/-- Successor inequality `j + 1 ≤ i` from `j < i` in `ℕ+`. -/
theorem pnat_add_one_le_of_lt {j i : ℕ+} (hlt : j < i) : j + 1 ≤ i := by
  change j.val + 1 ≤ i.val
  exact hlt

/-- The `I`-nest proposition selection frame `⟨Ω^I, π^I⟩`. -/
abbrev nestFrame (I : Set ℕ+) : PropSelectionFrame.{0} where
  World := NestWorld I
  nonempty_world := ⟨.root⟩
  select w _ :=
    match w with
    | .root => {y | ∃ (n : ℕ+) (hn : n ∉ I), y = .node n hn 1 one_le}
    | .node i hi j _ =>
        if hlt : j < i then {.node i hi (j + 1) (pnat_add_one_le_of_lt hlt)} else ∅

@[simp] theorem nestFrame_select_root (I : Set ℕ+) (X : Set (NestWorld I)) :
    (nestFrame I).select .root X =
      {y | ∃ (n : ℕ+) (hn : n ∉ I), y = .node n hn 1 one_le} := by rfl

@[simp] theorem nestFrame_select_node (I : Set ℕ+) (i : ℕ+) (hi : i ∉ I) (j : ℕ+) (hj : j ≤ i)
    (X : Set (NestWorld I)) :
    (nestFrame I).select (.node i hi j hj) X =
      if hlt : j < i then {.node i hi (j + 1) (pnat_add_one_le_of_lt hlt)} else ∅ := by rfl

/-- Accessibility relation `R^I` induced by the selection function of `nestFrame I`. -/
def nestRel (I : Set ℕ+) (w y : NestWorld I) : Prop :=
  ∃ X : Set (NestWorld I), y ∈ (nestFrame I).select w X

theorem nestRel_def (I : Set ℕ+) (w y : NestWorld I) :
    nestRel I w y = ∃ X : Set (NestWorld I), y ∈ (nestFrame I).select w X := by rfl

/-- `n`-step iterated accessibility relation `R^I_n` on `NestWorld I`. -/
def nestRelIter (I : Set ℕ+) : ℕ → NestWorld I → NestWorld I → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z : NestWorld I, nestRelIter I n x z ∧ nestRel I z y

@[simp] theorem nestRelIter_zero (I : Set ℕ+) (x y : NestWorld I) :
    nestRelIter I 0 x y ↔ x = y := Iff.rfl

@[simp] theorem nestRelIter_succ (I : Set ℕ+) (n : ℕ) (x y : NestWorld I) :
    nestRelIter I (n + 1) x y ↔ ∃ z : NestWorld I, nestRelIter I n x z ∧ nestRel I z y := Iff.rfl

/-- Successor set `R^I[w]` of a world `w` in `nestFrame I`. -/
def nestSuccs (I : Set ℕ+) (w : NestWorld I) : Set (NestWorld I) :=
  {x | nestRel I w x}

theorem nestSuccs_def (I : Set ℕ+) (w : NestWorld I) :
    nestSuccs I w = {x | nestRel I w x} := by rfl

@[simp] theorem mem_nestSuccs_iff {I : Set ℕ+} {w x : NestWorld I} :
    x ∈ nestSuccs I w ↔ nestRel I w x := Iff.rfl

/-- `n`-step successor set `R^I_n[w]` of a world `w` in `nestFrame I`. -/
def nestIterSuccs (I : Set ℕ+) (n : ℕ) (w : NestWorld I) : Set (NestWorld I) :=
  {x | nestRelIter I n w x}

theorem nestIterSuccs_def (I : Set ℕ+) (n : ℕ) (w : NestWorld I) :
    nestIterSuccs I n w = {x | nestRelIter I n w x} := by rfl

@[simp] theorem mem_nestIterSuccs_iff {I : Set ℕ+} {n : ℕ} {w x : NestWorld I} :
    x ∈ nestIterSuccs I n w ↔ nestRelIter I n w x := Iff.rfl

/-- In `nestFrame I`, `select w X` is independent of `X` and coincides with `nestSuccs I w`. -/
theorem nestFrame_select_eq_nestSuccs (I : Set ℕ+) (w : NestWorld I)
    (X Y : Set (NestWorld I)) :
    (nestFrame I).select w X = (nestFrame I).select w Y ∧
    (nestFrame I).select w X = nestSuccs I w := by
  have hXY : ∀ A B : Set (NestWorld I), (nestFrame I).select w A = (nestFrame I).select w B := by
    intro A B
    cases w <;> rfl
  refine ⟨hXY X Y, ?_⟩
  ext y
  change y ∈ (nestFrame I).select w X ↔ ∃ Z, y ∈ (nestFrame I).select w Z
  exact ⟨fun hy ↦ ⟨X, hy⟩, fun ⟨Z, hy⟩ ↦ hXY Z X ▸ hy⟩

/-- Successors of a non-root node `(i, j)` in `nestFrame I`: `{(i, j + 1)}` if `j < i`,
and `∅` otherwise. -/
theorem nestSuccs_node (I : Set ℕ+) (i : ℕ+) (hi : i ∉ I) (j : ℕ+) (hj : j ≤ i) :
    nestSuccs I (.node i hi j hj) =
      if hlt : j < i then {.node i hi (j + 1) (pnat_add_one_le_of_lt hlt)} else ∅ := by
  rw [← (nestFrame_select_eq_nestSuccs I (.node i hi j hj) ∅ ∅).2, nestFrame_select_node]

private theorem nestIterSuccs_root_aux (I : Set ℕ+) :
    ∀ (m : ℕ) (k : ℕ+), k.val = m + 1 →
      nestIterSuccs I k.val .root =
        {w | ∃ (i : ℕ+) (hi : i ∉ I) (hki : k ≤ i), w = .node i hi k hki} := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have hk1 : k = 1 := PNat.eq hk
    subst hk1
    rw [PNat.one_coe]
    ext w
    change (∃ z, .root = z ∧ nestRel I z w) ↔ _
    constructor
    · rintro ⟨_, rfl, _, i, hi, rfl⟩
      exact ⟨i, hi, one_le, rfl⟩
    · rintro ⟨i, hi, _, rfl⟩
      exact ⟨.root, rfl, ∅, i, hi, rfl⟩
  | succ m ih =>
    intro k hk
    let k₀ : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
    have hk₀ : k₀.val = m + 1 := rfl
    have hk_eq : k = k₀ + (1 : ℕ+) := PNat.eq hk
    subst hk_eq
    have ih₀ := ih k₀ hk₀
    have hval : (k₀ + (1 : ℕ+)).val = k₀.val + 1 := rfl
    rw [hval]
    ext w
    change (∃ z, z ∈ nestIterSuccs I k₀.val .root ∧ w ∈ nestSuccs I z) ↔ _
    rw [ih₀]
    constructor
    · rintro ⟨_, ⟨i, hi, _, rfl⟩, hw⟩
      rw [nestSuccs_node] at hw
      split_ifs at hw with hlt
      · rw [Set.mem_singleton_iff] at hw
        exact ⟨i, hi, pnat_add_one_le_of_lt hlt, hw⟩
      · exact False.elim hw
    · rintro ⟨i, hi, hk1i, rfl⟩
      have hlt : k₀ < i := hk1i
      have hle : k₀ ≤ i := le_of_lt hlt
      refine ⟨.node i hi k₀ hle, ⟨i, hi, hle, rfl⟩, ?_⟩
      rw [nestSuccs_node]
      split_ifs
      exact Set.mem_singleton _

/-- Exact characterization of `nestIterSuccs I k.val .root` for every `k : ℕ+`. -/
theorem nestIterSuccs_root_eq (I : Set ℕ+) (k : ℕ+) :
    nestIterSuccs I k.val .root =
      {w | ∃ (i : ℕ+) (hi : i ∉ I) (hki : k ≤ i), w = .node i hi k hki} :=
  nestIterSuccs_root_aux I (k.val - 1) k (Nat.sub_add_cancel k.pos).symm

/-- For every `n ∈ ℕ+ \ I`, `R^I_n[0]` consists of all nodes `(i, n)` in `Ω^I` and is nonempty. -/
theorem nestIterSuccs_root (I : Set ℕ+) (n : ℕ+) (hn : n ∉ I) :
    nestIterSuccs I n.val .root =
      {w | ∃ (i : ℕ+) (hi : i ∉ I) (hni : n ≤ i), w = .node i hi n hni} ∧
    (nestIterSuccs I n.val .root).Nonempty := by
  refine ⟨nestIterSuccs_root_eq I n, ⟨.node n hn n le_rfl, ?_⟩⟩
  rw [nestIterSuccs_root_eq]
  exact ⟨n, hn, le_rfl, rfl⟩

/-- In the `∅`-nest frame, `R^∅_n[0]` contains `(i, n)` for every `i ≥ n` and is nonempty for
every `n : ℕ+`. -/
theorem nestIterSuccs_empty_root (n : ℕ+) :
    nestIterSuccs ∅ n.val .root =
      {w | ∃ (i : ℕ+) (hni : n ≤ i), w = .node i (Set.notMem_empty i) n hni} ∧
    (nestIterSuccs ∅ n.val .root).Nonempty := by
  have h := nestIterSuccs_root ∅ n (Set.notMem_empty n)
  refine ⟨?_, h.2⟩
  rw [h.1]
  ext w
  exact ⟨fun ⟨i, _, hni, hw⟩ ↦ ⟨i, hni, hw⟩,
    fun ⟨i, hni, hw⟩ ↦ ⟨i, Set.notMem_empty i, hni, hw⟩⟩

/-- Iterated `⊤`-possibility modality `◇^n_⊤ φ`. -/
def iterDiaTop : ℕ → Fm → Fm
  | 0, φ => φ
  | n + 1, φ => CondFormula.top.dia (iterDiaTop n φ)

@[simp] theorem iterDiaTop_zero (φ : Fm) : iterDiaTop 0 φ = φ := by rfl

@[simp] theorem iterDiaTop_succ (n : ℕ) (φ : Fm) :
    iterDiaTop (n + 1) φ = CondFormula.top.dia (iterDiaTop n φ) := by rfl

@[simp] theorem isClosed_iterDiaTop {n : ℕ} {φ : Fm} :
    (iterDiaTop n φ).IsClosed ↔ φ.IsClosed := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Strict monotonicity of the syntactic size of `iterDiaTop n φ` in `n`. -/
theorem size_iterDiaTop_strictMono (φ : Fm) : StrictMono (fun n ↦ (iterDiaTop n φ).size) := by
  refine strictMono_nat_of_lt_succ (fun n ↦ ?_)
  simp [CondFormula.dia_def, CondFormula.top_def]
  omega

private theorem nestRel_step_comm {I : Set ℕ+} :
    ∀ k : ℕ, ∀ a c : NestWorld I,
      (∃ b : NestWorld I, nestRel I a b ∧ nestRelIter I k b c) ↔
      nestRelIter I (k + 1) a c := by
  intro k
  induction k with
  | zero =>
    intro a c
    simp
  | succ k ih =>
    intro a c
    rw [nestRelIter_succ]
    constructor
    · rintro ⟨b, hab, d, hbd, hdc⟩
      exact ⟨d, (ih a d).mp ⟨b, hab, hbd⟩, hdc⟩
    · rintro ⟨d, had, hdc⟩
      obtain ⟨b, hab, hbd⟩ := (ih a d).mpr had
      exact ⟨b, hab, d, hbd, hdc⟩

/-- Truth of `◇^n_⊤ φ` at a world `w` in any model over `nestFrame I` is equivalent to the
existence of an `n`-step successor `x ∈ R^I_n[w]` satisfying `φ`. -/
theorem satisfies_iterDiaTop_iff {I : Set ℕ+} (M : PropSelectionModel (nestFrame I))
    (n : ℕ) (w : NestWorld I) (φ : Fm) :
    M.satisfies w (iterDiaTop n φ) ↔ ∃ x ∈ nestIterSuccs I n w, M.satisfies x φ := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [iterDiaTop_succ, PropSelectionModel.satisfies_dia,
      (nestFrame_select_eq_nestSuccs I w (M.truthSet .top) ∅).2]
    constructor
    · rintro ⟨z, hwz, hz⟩
      obtain ⟨x, hzx, hx⟩ := (ih z).mp hz
      exact ⟨x, (nestRel_step_comm n w x).mp ⟨z, hwz, hzx⟩, hx⟩
    · rintro ⟨x, hwx, hx⟩
      obtain ⟨z, hwz, hzx⟩ := (nestRel_step_comm n w x).mpr hwx
      exact ⟨z, hwz, (ih z).mpr ⟨x, hzx, hx⟩⟩

/-- In any model over `nestFrame I`, the root satisfies `◇^n_⊤ □_⊤ ⊥` if and only if `n ∉ I`
(equivalently, the terminal chain node `(n, n)` belongs to `Ω^I`). -/
theorem satisfies_root_iterDiaTop_box_bot_iff {I : Set ℕ+}
    (M : PropSelectionModel (nestFrame I)) (n : ℕ+) :
    M.satisfies .root (iterDiaTop n.val (CondFormula.top.box .bot)) ↔ n ∉ I := by
  rw [satisfies_iterDiaTop_iff, nestIterSuccs_root_eq]
  constructor
  · rintro ⟨x, ⟨i, hi, hni, rfl⟩, hbox⟩
    rw [PropSelectionModel.satisfies_box, PropSelectionModel.truthSet_bot,
      (nestFrame_select_eq_nestSuccs I (.node i hi n hni) (M.truthSet .top) ∅).2,
      nestSuccs_node, Set.subset_empty_iff] at hbox
    split_ifs at hbox with hlt
    · exact absurd hbox (Set.singleton_ne_empty _)
    · have hin : i = n := le_antisymm (not_lt.mp hlt) hni
      exact hin ▸ hi
  · intro hn
    refine ⟨.node n hn n le_rfl, ⟨n, hn, le_rfl, rfl⟩, ?_⟩
    rw [PropSelectionModel.satisfies_box, PropSelectionModel.truthSet_bot,
      (nestFrame_select_eq_nestSuccs I (.node n hn n le_rfl) (M.truthSet .top) ∅).2,
      nestSuccs_node]
    split_ifs with hlt
    · exact absurd hlt (lt_irrefl n)
    · exact Set.Subset.rfl

/-- Formulation of the root evaluation theorem directly in terms of membership of the node
`(n, n)` in `Ω^I`. -/
theorem satisfies_root_iterDiaTop_box_bot_iff_mem_univ {I : Set ℕ+}
    (M : PropSelectionModel (nestFrame I)) (n : ℕ+) :
    M.satisfies .root (iterDiaTop n.val (CondFormula.top.box .bot)) ↔
      ∃ hn : n ∉ I, (.node n hn n le_rfl : NestWorld I) ∈ (Set.univ : Set (NestWorld I)) := by
  rw [satisfies_root_iterDiaTop_box_bot_iff]
  exact ⟨fun hn ↦ ⟨hn, Set.mem_univ _⟩, fun ⟨hn, _⟩ ↦ hn⟩

/-- The countably infinite set `Π = {◇^n_⊤ □_⊤ ⊥ : n ∈ ℕ+}` of closed formulas. -/
def ckIndepSet : Set Fm :=
  {φ : Fm | ∃ n : ℕ+, φ = iterDiaTop n.val (CondFormula.top.box .bot)}

theorem ckIndepSet_def :
    ckIndepSet = {φ : Fm | ∃ n : ℕ+, φ = iterDiaTop n.val (CondFormula.top.box .bot)} := by rfl

@[simp] theorem mem_ckIndepSet_iff {φ : Fm} :
    φ ∈ ckIndepSet ↔ ∃ n : ℕ+, φ = iterDiaTop n.val (CondFormula.top.box .bot) := Iff.rfl

/-- Every formula in `ckIndepSet` is closed (`ckIndepSet ⊆ fmBot`). -/
theorem ckIndepSet_subset_fmBot : ckIndepSet ⊆ fmBot := by
  rintro _ ⟨n, rfl⟩
  simp

/-- The formula set `ckIndepSet` is countable. -/
theorem countable_ckIndepSet : ckIndepSet.Countable :=
  Set.to_countable ckIndepSet

/-- The formula set `ckIndepSet` is infinite. -/
theorem infinite_ckIndepSet : ckIndepSet.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ+ ↦ iterDiaTop n.val (CondFormula.top.box .bot)) ?_ (fun n ↦ ⟨n, rfl⟩)
  intro i j hij
  apply PNat.eq
  exact (size_iterDiaTop_strictMono (CondFormula.top.box .bot)).injective
    (congrArg CondFormula.size hij)

/-- The closed formula set `ckIndepSet` is `logicCK`-independent. -/
theorem isIndependent_logicCK_ckIndepSet : IsIndependent logicCK ckIndepSet := by
  rw [isIndependent_iff]
  intro l₁ l₂ _ _ hl₁ hl₂ himp
  by_contra hdisj
  let I : Set ℕ+ := {n : ℕ+ | iterDiaTop n.val (CondFormula.top.box .bot) ∈ l₂}
  let M : PropSelectionModel (nestFrame I) := ⟨fun _ ↦ ∅⟩
  have hValid : M.satisfies .root ((CondFormula.conjList l₁).imp (CondFormula.disjList l₂)) := by
    have hMem := PropSelectionFrame.logicCK_subset_logic (nestFrame I) himp
    rw [PropSelectionFrame.mem_logic_iff, PropSelectionFrame.validates_iff] at hMem
    exact (PropSelectionModel.validates_iff.mp (hMem M)) .root
  rw [PropSelectionModel.satisfies_imp, PropSelectionModel.satisfies_conjList,
    PropSelectionModel.satisfies_disjList] at hValid
  have hAll₁ : ∀ φ ∈ l₁, M.satisfies .root φ := by
    intro φ hφ
    obtain ⟨n, rfl⟩ := hl₁ φ hφ
    rw [satisfies_root_iterDiaTop_box_bot_iff]
    intro hnI
    exact hdisj ⟨iterDiaTop n.val (CondFormula.top.box .bot), hφ, hnI⟩
  obtain ⟨ψ, hψ, hSat⟩ := hValid hAll₁
  obtain ⟨m, rfl⟩ := hl₂ ψ hψ
  exact (satisfies_root_iterDiaTop_box_bot_iff M m).mp hSat hψ

/-- Antitonicity of `IsIndependent L Γ` in the logic `L`. -/
theorem IsIndependent.mono_logic {L₁ L₂ Γ : Set Fm} (hSub : L₁ ⊆ L₂)
    (hInd : IsIndependent L₂ Γ) : IsIndependent L₁ Γ := by
  rw [isIndependent_iff] at hInd ⊢
  intro l₁ l₂ hne₁ hne₂ hl₁ hl₂ himp
  exact hInd l₁ l₂ hne₁ hne₂ hl₁ hl₂ (hSub himp)

/-- The basic normal conditional logic `logicCK` has `2 ^ ℵ₀` Post complete extensions. -/
theorem postNumber_logicCK : postNumber logicCK = 2 ^ Cardinal.aleph0 :=
  postNumber_eq_two_pow_aleph0_of_independent isCondLogic_logicCK isConsistentLogic_logicCK
    ckIndepSet_subset_fmBot countable_ckIndepSet infinite_ckIndepSet
    isIndependent_logicCK_ckIndepSet

/-- The basic regular conditional logic `logicCR` has `2 ^ ℵ₀` Post complete extensions. -/
theorem postNumber_logicCR : postNumber logicCR = 2 ^ Cardinal.aleph0 :=
  postNumber_eq_two_pow_aleph0_of_independent isCondLogic_logicCR isConsistentLogic_logicCR
    ckIndepSet_subset_fmBot countable_ckIndepSet infinite_ckIndepSet
    (isIndependent_logicCK_ckIndepSet.mono_logic (logicCR_subset isRegular_logicCK))

/-- The basic seminormal conditional logic `logicCk` has `2 ^ ℵ₀` Post complete extensions. -/
theorem postNumber_logicCk : postNumber logicCk = 2 ^ Cardinal.aleph0 :=
  postNumber_eq_two_pow_aleph0_of_independent isCondLogic_logicCk isConsistentLogic_logicCk
    ckIndepSet_subset_fmBot countable_ckIndepSet infinite_ckIndepSet
    (isIndependent_logicCK_ckIndepSet.mono_logic (logicCk_subset isSeminormal_logicCK))

/-- The basic semiregular conditional logic `logicCr` has `2 ^ ℵ₀` Post complete extensions. -/
theorem postNumber_logicCr : postNumber logicCr = 2 ^ Cardinal.aleph0 :=
  postNumber_eq_two_pow_aleph0_of_independent isCondLogic_logicCr isConsistentLogic_logicCr
    ckIndepSet_subset_fmBot countable_ckIndepSet infinite_ckIndepSet
    (isIndependent_logicCK_ckIndepSet.mono_logic (logicCr_subset isSemiregular_logicCK))

/-- Propositional conditional logic `logicPL` has `2 ^ ℵ₀` Post complete extensions. -/
theorem postNumber_logicPL : postNumber logicPL = 2 ^ Cardinal.aleph0 :=
  postNumber_eq_two_pow_aleph0_of_independent isCondLogic_logicPL isConsistentLogic_logicPL
    ckIndepSet_subset_fmBot countable_ckIndepSet infinite_ckIndepSet
    (isIndependent_logicCK_ckIndepSet.mono_logic (logicPL_subset isCondLogic_logicCK))

/-! ### Continuum-many coatoms of `NExt(CK)` and `RExt(CR)` -/

/-- Closed formula chain isolating singletons `{n}` in `natCoatomFrame S`:
`atomChainFormula 0 = ⊤ ⊞ ⊥` and `atomChainFormula (n + 1) = atomChainFormula n ⊞ ⊥`. -/
def atomChainFormula : ℕ → Fm
  | 0 => CondFormula.top.boxright .bot
  | n + 1 => (atomChainFormula n).boxright .bot

@[simp] theorem atomChainFormula_zero : atomChainFormula 0 = CondFormula.top.boxright .bot := by
  rfl

@[simp] theorem atomChainFormula_succ (n : ℕ) :
    atomChainFormula (n + 1) = (atomChainFormula n).boxright .bot := by rfl

/-- Every formula `atomChainFormula n` is closed. -/
@[simp] theorem isClosed_atomChainFormula (n : ℕ) : (atomChainFormula n).IsClosed := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Predicate characterizing when `natCoatomFrame S` selects `∅` (as opposed to `Set.univ`)
at world `w : ℕ` and proposition `X : Set ℕ`. -/
def natCoatomEmpty (S : Set ℕ+) (w : ℕ) (X : Set ℕ) : Prop :=
  (X = Set.univ ∧ w = 0) ∨
  (X ≠ Set.univ ∧ X.Nonempty ∧ X.Subsingleton ∧ 1 ≤ w ∧ X = {w - 1}) ∨
  (X ≠ Set.univ ∧ ¬ (X.Nonempty ∧ X.Subsingleton) ∧ ∃ k ∈ S, X = {(k : ℕ)}ᶜ)

theorem natCoatomEmpty_def (S : Set ℕ+) (w : ℕ) (X : Set ℕ) :
    natCoatomEmpty S w X =
      ((X = Set.univ ∧ w = 0) ∨
       (X ≠ Set.univ ∧ X.Nonempty ∧ X.Subsingleton ∧ 1 ≤ w ∧ X = {w - 1}) ∨
       (X ≠ Set.univ ∧ ¬ (X.Nonempty ∧ X.Subsingleton) ∧ ∃ k ∈ S, X = {(k : ℕ)}ᶜ)) := by rfl

/-- Proposition selection frame over `ℕ` separating subsets `S : Set ℕ+` inside `NExt(CK)`
and `RExt(CR)`. -/
abbrev natCoatomFrame (S : Set ℕ+) : PropSelectionFrame.{0} where
  World := ℕ
  nonempty_world := ⟨0⟩
  select w X := Set.ofPred (fun _ : ℕ ↦ ¬ natCoatomEmpty S w X)

/-- Selection in `natCoatomFrame S` is `∅` when `natCoatomEmpty S w X` holds. -/
theorem natCoatomFrame_select_eq_empty_of_empty {S : Set ℕ+} {w : ℕ} {X : Set ℕ}
    (h : natCoatomEmpty S w X) : (natCoatomFrame S).select w X = ∅ := by
  ext u
  simp [natCoatomFrame, h]

/-- Selection in `natCoatomFrame S` is `Set.univ` when `¬ natCoatomEmpty S w X` holds. -/
theorem natCoatomFrame_select_eq_univ_of_not_empty {S : Set ℕ+} {w : ℕ} {X : Set ℕ}
    (h : ¬ natCoatomEmpty S w X) : (natCoatomFrame S).select w X = Set.univ := by
  ext u
  simp [natCoatomFrame, h]

/-- Selection in `natCoatomFrame S` equals `∅` if and only if `natCoatomEmpty S w X` holds. -/
theorem natCoatomFrame_select_eq_empty_iff (S : Set ℕ+) (w : ℕ) (X : Set ℕ) :
    (natCoatomFrame S).select w X = ∅ ↔ natCoatomEmpty S w X := by
  constructor
  · intro hEq
    by_contra hne
    have h0 : (0 : ℕ) ∈ (natCoatomFrame S).select w X := by
      simp [natCoatomFrame, hne]
    rw [hEq] at h0
    exact h0
  · intro h
    exact natCoatomFrame_select_eq_empty_of_empty h

private theorem satisfies_boxright_bot_natCoatomFrame {S : Set ℕ+}
    (M : PropSelectionModel (natCoatomFrame S)) (w : ℕ) (φ : Fm) :
    M.satisfies w (φ.boxright .bot) ↔ natCoatomEmpty S w (M.truthSet φ) := by
  rw [PropSelectionModel.satisfies_boxright, PropSelectionModel.truthSet_bot,
    Set.subset_empty_iff, natCoatomFrame_select_eq_empty_iff]

/-- In any model over `natCoatomFrame S`, the truth set of `atomChainFormula n` is `{n}`. -/
theorem truthSet_atomChainFormula (S : Set ℕ+) (M : PropSelectionModel (natCoatomFrame S))
    (n : ℕ) : M.truthSet (atomChainFormula n) = {n} := by
  induction n with
  | zero =>
    apply Set.ext
    intro (w : ℕ)
    rw [PropSelectionModel.mem_truthSet_iff, atomChainFormula_zero,
      satisfies_boxright_bot_natCoatomFrame, PropSelectionModel.truthSet_top,
      natCoatomEmpty_def, Set.mem_singleton_iff]
    simp
  | succ n ih =>
    have hneUniv : ({n} : Set ℕ) ≠ Set.univ := by
      intro hEq
      have hmem : n + 1 ∈ ({n} : Set ℕ) := by
        rw [hEq]
        exact Set.mem_univ (n + 1)
      simp at hmem
    have hNonempty : ({n} : Set ℕ).Nonempty := Set.singleton_nonempty n
    have hSub : ({n} : Set ℕ).Subsingleton := Set.subsingleton_singleton
    apply Set.ext
    intro (w : ℕ)
    rw [PropSelectionModel.mem_truthSet_iff, atomChainFormula_succ,
      satisfies_boxright_bot_natCoatomFrame, ih, natCoatomEmpty_def, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, _, _, hw1, hEq⟩ | ⟨_, hNot, _⟩)
      · exact absurd h hneUniv
      · have hnw : n = (w : ℕ) - 1 := Set.singleton_eq_singleton_iff.mp hEq
        exact (Nat.sub_eq_iff_eq_add hw1).mp hnw.symm
      · exact absurd ⟨hNonempty, hSub⟩ hNot
    · rintro rfl
      exact Or.inr (Or.inl ⟨hneUniv, hNonempty, hSub, Nat.le_add_left 1 n, rfl⟩)

private theorem compl_singleton_pnat_props (k : ℕ+) :
    ({(k : ℕ)}ᶜ : Set ℕ) ≠ Set.univ ∧ ¬ ({(k : ℕ)}ᶜ : Set ℕ).Subsingleton := by
  refine ⟨?_, ?_⟩
  · intro hEq
    have hmem : (k : ℕ) ∈ ({(k : ℕ)}ᶜ : Set ℕ) := by
      rw [hEq]
      exact Set.mem_univ (k : ℕ)
    simp at hmem
  · intro hSub
    have h0 : (0 : ℕ) ∈ ({(k : ℕ)}ᶜ : Set ℕ) := by
      simp [ne_of_lt k.pos]
    have h1 : (k : ℕ) + 1 ∈ ({(k : ℕ)}ᶜ : Set ℕ) := by
      simp
    have heq : (0 : ℕ) = (k : ℕ) + 1 := hSub h0 h1
    omega

/-- In any model over `natCoatomFrame S`, `¬(atomChainFormula k) ⊞ ⊥` holds at `w` iff `k ∈ S`. -/
theorem satisfies_natCoatomFrame_sep_iff (S : Set ℕ+)
    (M : PropSelectionModel (natCoatomFrame S)) (w : ℕ) (k : ℕ+) :
    M.satisfies w ((atomChainFormula k.val).neg.boxright .bot) ↔ k ∈ S := by
  obtain ⟨hneUniv, hNotSub⟩ := compl_singleton_pnat_props k
  rw [satisfies_boxright_bot_natCoatomFrame, PropSelectionModel.truthSet_neg,
    truthSet_atomChainFormula, natCoatomEmpty_def]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, _, hSub, _⟩ | ⟨_, _, m, hm, hEq⟩)
    · exact absurd h hneUniv
    · exact absurd hSub hNotSub
    · have hkm : (k : ℕ) = (m : ℕ) :=
        Set.singleton_eq_singleton_iff.mp (compl_inj_iff.mp hEq)
      exact PNat.eq hkm ▸ hm
  · intro hk
    exact Or.inr (Or.inr ⟨hneUniv, fun h ↦ hNotSub h.2, k, hk, rfl⟩)

/-- If `k ∈ S`, then `¬(atomChainFormula k) ⊞ ⊥` belongs to `(natCoatomFrame S).logic`. -/
theorem sep_mem_natCoatomFrame_logic_of_mem {S : Set ℕ+} {k : ℕ+} (hk : k ∈ S) :
    (atomChainFormula k.val).neg.boxright .bot ∈ (natCoatomFrame S).logic := by
  rw [PropSelectionFrame.mem_logic_iff, PropSelectionFrame.validates_iff]
  intro M
  rw [PropSelectionModel.validates_iff]
  intro w
  exact (satisfies_natCoatomFrame_sep_iff S M w k).mpr hk

/-- If `k ∉ S`, then `¬(¬(atomChainFormula k) ⊞ ⊥)` belongs to `(natCoatomFrame S).logic`. -/
theorem neg_sep_mem_natCoatomFrame_logic_of_not_mem {S : Set ℕ+} {k : ℕ+} (hk : k ∉ S) :
    ((atomChainFormula k.val).neg.boxright .bot).neg ∈ (natCoatomFrame S).logic := by
  rw [PropSelectionFrame.mem_logic_iff, PropSelectionFrame.validates_iff]
  intro M
  rw [PropSelectionModel.validates_iff]
  intro w
  rw [PropSelectionModel.satisfies_neg]
  exact mt (satisfies_natCoatomFrame_sep_iff S M w k).mp hk

private theorem eq_of_consistent_common_ext_natCoatomFrame {S₁ S₂ : Set ℕ+} {K : Set Fm}
    (hK : IsCondLogic K) (hCons : IsConsistentLogic K)
    (hSub₁ : (natCoatomFrame S₁).logic ⊆ K)
    (hSub₂ : (natCoatomFrame S₂).logic ⊆ K) : S₁ = S₂ :=
  set_eq_of_consistent_common_ext
    (f := fun k : ℕ+ ↦ (atomChainFormula k.val).neg.boxright .bot)
    hK hCons
    (fun _ hk ↦ hSub₁ (sep_mem_natCoatomFrame_logic_of_mem hk))
    (fun _ hk ↦ hSub₁ (neg_sep_mem_natCoatomFrame_logic_of_not_mem hk))
    (fun _ hk ↦ hSub₂ (sep_mem_natCoatomFrame_logic_of_mem hk))
    (fun _ hk ↦ hSub₂ (neg_sep_mem_natCoatomFrame_logic_of_not_mem hk))

/-- The lattice `NExt logicCK` of normal extensions of `logicCK` has `2 ^ ℵ₀` coatoms. -/
theorem cardinal_coatoms_nExt_logicCK :
    Cardinal.mk {K : NExt logicCK // IsCoatom K} = 2 ^ Cardinal.aleph0 := by
  apply le_antisymm
  · calc
      Cardinal.mk {K : NExt logicCK // IsCoatom K}
          ≤ Cardinal.mk (Set Fm) := by
            refine Cardinal.mk_le_of_injective (f := fun K ↦ K.1.carrier) ?_
            rintro ⟨K₁, _⟩ ⟨K₂, _⟩ h
            exact Subtype.ext (NExt.ext h)
      _ = 2 ^ Cardinal.aleph0 := cardinal_mk_set_fm
  · rw [← cardinal_mk_set_pnat]
    have hex : ∀ S : Set ℕ+, ∃ K : Set Fm,
        (natCoatomFrame S).logic ⊆ K ∧ IsNormal K ∧ IsConsistentLogic K ∧
        ∀ K' : Set Fm, IsNormal K' → K ⊂ K' → ¬ IsConsistentLogic K' :=
      fun S ↦ exists_maximal_normal (PropSelectionFrame.isNormal_logic (natCoatomFrame S))
        (PropSelectionFrame.isConsistentLogic_logic (natCoatomFrame S))
    choose K hSub hNorm hCons hMax using hex
    refine Cardinal.mk_le_of_injective (f := fun S : Set ℕ+ ↦
      ⟨⟨K S, hNorm S, logicCK_subset (hNorm S)⟩,
        (NExt.isCoatom_iff _).mpr ⟨hCons S, hMax S⟩⟩) ?_
    intro S₁ S₂ hEq
    have hKeq : K S₁ = K S₂ :=
      congrArg (fun x : {K : NExt logicCK // IsCoatom K} ↦ x.1.carrier) hEq
    exact eq_of_consistent_common_ext_natCoatomFrame (hNorm S₁).isCondLogic (hCons S₁)
      (hSub S₁) (hKeq ▸ hSub S₂)

/-- The lattice `RExt logicCR` of regular extensions of `logicCR` has `2 ^ ℵ₀` coatoms. -/
theorem cardinal_coatoms_rExt_logicCR :
    Cardinal.mk {K : RExt logicCR // IsCoatom K} = 2 ^ Cardinal.aleph0 := by
  apply le_antisymm
  · calc
      Cardinal.mk {K : RExt logicCR // IsCoatom K}
          ≤ Cardinal.mk (Set Fm) := by
            refine Cardinal.mk_le_of_injective (f := fun K ↦ K.1.carrier) ?_
            rintro ⟨K₁, _⟩ ⟨K₂, _⟩ h
            exact Subtype.ext (RExt.ext h)
      _ = 2 ^ Cardinal.aleph0 := cardinal_mk_set_fm
  · rw [← cardinal_mk_set_pnat]
    have hex : ∀ S : Set ℕ+, ∃ K : Set Fm,
        (natCoatomFrame S).logic ⊆ K ∧ IsRegular K ∧ IsConsistentLogic K ∧
        ∀ K' : Set Fm, IsRegular K' → K ⊂ K' → ¬ IsConsistentLogic K' :=
      fun S ↦ exists_maximal_regular
        (PropSelectionFrame.isNormal_logic (natCoatomFrame S)).isRegular
        (PropSelectionFrame.isConsistentLogic_logic (natCoatomFrame S))
    choose K hSub hReg hCons hMax using hex
    refine Cardinal.mk_le_of_injective (f := fun S : Set ℕ+ ↦
      ⟨⟨K S, hReg S, logicCR_subset (hReg S)⟩,
        (RExt.isCoatom_iff _).mpr ⟨hCons S, hMax S⟩⟩) ?_
    intro S₁ S₂ hEq
    have hKeq : K S₁ = K S₂ :=
      congrArg (fun x : {K : RExt logicCR // IsCoatom K} ↦ x.1.carrier) hEq
    exact eq_of_consistent_common_ext_natCoatomFrame (hReg S₁).isCondLogic (hCons S₁)
      (hSub S₁) (hKeq ▸ hSub S₂)

end Papers.arxiv_2607_21320
