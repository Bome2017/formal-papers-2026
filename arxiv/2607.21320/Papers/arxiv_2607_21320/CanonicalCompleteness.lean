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

public import Papers.arxiv_2607_21320.Semantics
import Mathlib.Order.Zorn

/-!
# Canonical Models and Completeness of `CR`, `Ck`, and `CK`

This module formalizes maximal consistent sets of conditional formulas, canonical neighborhood,
formula selection, and proposition selection models, the Chellas and Weiss completeness theorems
cited in Section 2.2 of Giuliano Rosella and Yale Weiss, *Post Completeness in Conditional Logic*
(`arXiv:2607.21320v1`), and unconditional canonical model existence theorems serving as the
model-level counterparts to Corollaries 4 and 5 (`\label{Corollary:RegularFrames}` and
`\label{Corollary:NormalFrames}`).

## Source correspondence

* Section 2.2 (`main.tex` line 237): Chellas's soundness and completeness theorem for `CR` with
  respect to the class `NR` of regular neighborhood frames
  (`logicCR_eq_nbhdClassLogic_regularNeighborhoodClass`), proved via the canonical regular
  neighborhood frame and model (`canonicalRegNbhdFrame`, `canonicalRegNbhdModel`).
* Section 2.2 (`main.tex` line 258): Weiss's soundness and completeness theorem for `Ck` with
  respect to the class of formula selection frames
  (`logicCk_eq_formulaClassLogic_formulaSelectionClass`), proved via the canonical formula
  selection frame and model (`canonicalFormulaFrame`, `canonicalFormulaModel`).
* Section 2.2 (`main.tex` line 257): Chellas's soundness and completeness theorem for `CK` with
  respect to the class `PS` of proposition selection frames
  (`logicCK_eq_propClassLogic_propSelectionClass`), proved via the canonical proposition
  selection frame and model (`canonicalPropFrame`, `canonicalPropModel`).
* Section 3.2 (`\label{Corollary:RegularFrames}` and `\label{Corollary:NormalFrames}`, `main.tex`
  lines 532–587): unconditional canonical model-level repairs
  `exists_regular_neighborhoodModel_exact` and `exists_propSelectionModel_exact`, establishing
  that every consistent regular (respectively, normal) conditional logic is the exact set of
  formulas validated by a regular neighborhood model (respectively, proposition selection model).

## Axioms and errata

All declarations in this module rely solely on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Source discrepancy note: Corollaries 4 and 5 in `arXiv:2607.21320v1` assert frame existence for
every
consistent regular (respectively, normal) conditional logic by appealing to Theorem 2 and
Corollary 3, which fail at the frame level (see `SeminormalIncompleteness.lean` for the
frame-incomplete consistent normal counterexample and `RegularAndNormal.lean` for the sharp
frame-level repair). At the model level, however, every consistent regular (respectively,
seminormal, normal) conditional logic unconditionally admits an exact characterizing regular
neighborhood (respectively, formula selection, proposition selection) model, proved here via the
canonical model construction.
-/

public section

namespace Papers.arxiv_2607_21320

/-! ### Maximal `L`-consistent sets and canonical proof sets -/

/-- A set of formulas `Γ` is maximal `L`-consistent if it is `L`-consistent and admits no
`L`-consistent proper superset. -/
def IsMaxConsistentSet (L Γ : Set Fm) : Prop :=
  IsConsistentSet L Γ ∧ ∀ Δ : Set Fm, Γ ⊂ Δ → ¬ IsConsistentSet L Δ

/-- Unfolding equation for `IsMaxConsistentSet`. -/
theorem isMaxConsistentSet_def (L Γ : Set Fm) :
    IsMaxConsistentSet L Γ =
      (IsConsistentSet L Γ ∧ ∀ Δ : Set Fm, Γ ⊂ Δ → ¬ IsConsistentSet L Δ) := by rfl

/-- Equivalence characterization of `IsMaxConsistentSet`. -/
theorem isMaxConsistentSet_iff {L Γ : Set Fm} :
    IsMaxConsistentSet L Γ ↔
      IsConsistentSet L Γ ∧ ∀ Δ : Set Fm, Γ ⊂ Δ → ¬ IsConsistentSet L Δ := Iff.rfl

/-- The subtype of maximal `L`-consistent sets of conditional formulas. -/
abbrev MaxConsistentSet (L : Set Fm) : Type :=
  {Γ : Set Fm // IsMaxConsistentSet L Γ}

/-- The empty set of premises is `L`-consistent if and only if the conditional logic `L` is
consistent. -/
theorem isConsistentSet_empty_iff {L : Set Fm} (hL : IsCondLogic L) :
    IsConsistentSet L ∅ ↔ IsConsistentLogic L := by
  rw [isConsistentSet_iff, isConsistentLogic_iff, derives_empty_iff hL]

private theorem exists_mem_chain_of_list {c : Set (Set Fm)}
    (hChain : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    ∀ l : List Fm, (∀ γ ∈ l, γ ∈ ⋃₀ c) → ∃ Δ ∈ c, ∀ γ ∈ l, γ ∈ Δ
  | [], _ =>
      let ⟨Δ₀, hΔ₀⟩ := hne
      ⟨Δ₀, hΔ₀, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | γ :: l, hl => by
      obtain ⟨Δ₁, hΔ₁, hγ⟩ := hl γ List.mem_cons_self
      obtain ⟨Δ₂, hΔ₂, hl'⟩ :=
        exists_mem_chain_of_list hChain hne l (fun δ hδ ↦ hl δ (List.mem_cons_of_mem _ hδ))
      rcases hChain.total hΔ₁ hΔ₂ with h₁₂ | h₂₁
      · exact ⟨Δ₂, hΔ₂, fun δ hδ ↦
          (List.mem_cons.mp hδ).elim (fun h ↦ h ▸ h₁₂ hγ) (hl' δ)⟩
      · exact ⟨Δ₁, hΔ₁, fun δ hδ ↦
          (List.mem_cons.mp hδ).elim (fun h ↦ h ▸ hγ) (fun h ↦ h₂₁ (hl' δ h))⟩

/-- Lindenbaum extension lemma for sets of formulas: every `L`-consistent set extends to a maximal
`L`-consistent set. -/
theorem exists_isMaxConsistentSet {L Γ : Set Fm} (hCons : IsConsistentSet L Γ) :
    ∃ Δ : Set Fm, Γ ⊆ Δ ∧ IsMaxConsistentSet L Δ := by
  let S : Set (Set Fm) := {Δ : Set Fm | IsConsistentSet L Δ}
  have hZorn : ∃ Δ, Γ ⊆ Δ ∧ Maximal (· ∈ S) Δ := by
    refine zorn_subset_nonempty S ?_ Γ hCons
    intro c hcS hcChain hne
    refine ⟨⋃₀ c, ?_, fun _ ↦ Set.subset_sUnion_of_mem⟩
    change IsConsistentSet L (⋃₀ c)
    rw [isConsistentSet_iff, derives_iff]
    rintro ⟨l, hl, himp⟩
    obtain ⟨Δ, hΔc, hlΔ⟩ := exists_mem_chain_of_list hcChain hne l hl
    exact isConsistentSet_iff.mp (hcS hΔc) (derives_iff.mpr ⟨l, hlΔ, himp⟩)
  obtain ⟨Δ, hΓΔ, hMax⟩ := hZorn
  refine ⟨Δ, hΓΔ, isMaxConsistentSet_iff.mpr ⟨hMax.prop, fun Ε hΔΕ hΕCons ↦ hΔΕ.ne ?_⟩⟩
  exact Set.Subset.antisymm hΔΕ.le (hMax.2 hΕCons hΔΕ.le)

/-- For any consistent conditional logic `L`, the type `MaxConsistentSet L` of maximal
`L`-consistent sets is nonempty. -/
theorem nonempty_maxConsistentSet {L : Set Fm} (hL : IsCondLogic L)
    (hCons : IsConsistentLogic L) : Nonempty (MaxConsistentSet L) := by
  obtain ⟨Δ, -, hΔ⟩ := exists_isMaxConsistentSet ((isConsistentSet_empty_iff hL).mpr hCons)
  exact ⟨⟨Δ, hΔ⟩⟩

/-- Adjoining `φ` to `Γ` is `L`-consistent if and only if `Γ` does not `L`-derive `¬φ`. -/
theorem isConsistentSet_insert_iff {L Γ : Set Fm} (hL : IsCondLogic L) {φ : Fm} :
    IsConsistentSet L (insert φ Γ) ↔ ¬ Derives L Γ φ.neg := by
  rw [isConsistentSet_iff, derives_insert_iff hL]
  refine not_congr
    ⟨fun h ↦ h.mp hL (derives_of_mem_logic hL
      (hL.tautology (CondFormula.isTautology_iff.mpr fun v c ↦ ?_))),
     fun h ↦ h.mp hL (derives_of_mem_logic hL
      (hL.tautology (CondFormula.isTautology_iff.mpr fun v c ↦ ?_)))⟩
  · simp only [CondFormula.boolEval_imp, CondFormula.boolEval_bot, CondFormula.boolEval_neg]
    cases φ.boolEval v c <;> rfl
  · simp only [CondFormula.boolEval_imp, CondFormula.boolEval_bot, CondFormula.boolEval_neg]
    cases φ.boolEval v c <;> rfl

/-- Adjoining `¬φ` to `Γ` is `L`-consistent if and only if `Γ` does not `L`-derive `φ`. -/
theorem isConsistentSet_insert_neg_iff {L Γ : Set Fm} (hL : IsCondLogic L) {φ : Fm} :
    IsConsistentSet L (insert φ.neg Γ) ↔ ¬ Derives L Γ φ := by
  rw [isConsistentSet_iff, derives_insert_iff hL]
  refine not_congr
    ⟨fun h ↦ h.mp hL (derives_of_mem_logic hL
      (hL.tautology (CondFormula.isTautology_iff.mpr fun v c ↦ ?_))),
     fun h ↦ h.mp hL (derives_of_mem_logic hL
      (hL.tautology (CondFormula.isTautology_iff.mpr fun v c ↦ ?_)))⟩
  · simp only [CondFormula.boolEval_imp, CondFormula.boolEval_bot, CondFormula.boolEval_neg]
    cases φ.boolEval v c <;> rfl
  · simp only [CondFormula.boolEval_imp, CondFormula.boolEval_bot, CondFormula.boolEval_neg]
    cases φ.boolEval v c <;> rfl

namespace MaxConsistentSet

/-- Membership in a maximal `L`-consistent set coincides with `L`-derivability from it. -/
theorem mem_iff_derives {L : Set Fm} (hL : IsCondLogic L) (Γ : MaxConsistentSet L) {φ : Fm} :
    φ ∈ Γ.1 ↔ Derives L Γ.1 φ := by
  constructor
  · exact derives_of_mem hL
  · intro hDer
    by_contra hnot
    have hInc := (isMaxConsistentSet_iff.mp Γ.2).2 (insert φ Γ.1) (Set.ssubset_insert hnot)
    have hDerNeg : Derives L Γ.1 φ.neg := not_not.mp ((isConsistentSet_insert_iff hL).not.mp hInc)
    have hImpBot : Derives L Γ.1 (φ.neg.imp .bot) :=
      hDer.mp hL (derives_of_mem_logic hL
        (hL.tautology (CondFormula.isTautology_iff.mpr fun v c ↦ by
          simp only [CondFormula.boolEval_imp, CondFormula.boolEval_neg, CondFormula.boolEval_bot]
          cases φ.boolEval v c <;> rfl)))
    exact isConsistentSet_iff.mp (isMaxConsistentSet_iff.mp Γ.2).1 (hDerNeg.mp hL hImpBot)

/-- Every theorem of `L` belongs to every maximal `L`-consistent set. -/
theorem mem_of_mem_logic {L : Set Fm} (hL : IsCondLogic L) (Γ : MaxConsistentSet L) {φ : Fm}
    (hφ : φ ∈ L) : φ ∈ Γ.1 :=
  (Γ.mem_iff_derives hL).mpr (derives_of_mem_logic hL hφ)

/-- Inclusion `L ⊆ Γ.1` for every maximal `L`-consistent set `Γ`. -/
theorem logic_subset {L : Set Fm} (hL : IsCondLogic L) (Γ : MaxConsistentSet L) : L ⊆ Γ.1 :=
  fun _ hφ ↦ Γ.mem_of_mem_logic hL hφ

/-- Closure of a maximal `L`-consistent set under modus ponens. -/
theorem mp {L : Set Fm} (hL : IsCondLogic L) (Γ : MaxConsistentSet L) {φ ψ : Fm}
    (hφ : φ ∈ Γ.1) (himp : φ.imp ψ ∈ Γ.1) : ψ ∈ Γ.1 :=
  (Γ.mem_iff_derives hL).mpr
    (((Γ.mem_iff_derives hL).mp hφ).mp hL ((Γ.mem_iff_derives hL).mp himp))

/-- Falsity `bot` never belongs to a maximal `L`-consistent set. -/
theorem bot_notMem {L : Set Fm} (hL : IsCondLogic L) (Γ : MaxConsistentSet L) :
    CondFormula.bot ∉ Γ.1 :=
  fun hbot ↦ isConsistentSet_iff.mp (isMaxConsistentSet_iff.mp Γ.2).1 (derives_of_mem hL hbot)

/-- Verum `top` belongs to every maximal `L`-consistent set. -/
theorem top_mem {L : Set Fm} (hL : IsCondLogic L) (Γ : MaxConsistentSet L) :
    CondFormula.top ∈ Γ.1 :=
  Γ.mem_of_mem_logic hL hL.top_mem

/-- Negation-completeness of a maximal `L`-consistent set: `¬φ ∈ Γ` iff `φ ∉ Γ`. -/
theorem neg_mem_iff {L : Set Fm} (hL : IsCondLogic L) (Γ : MaxConsistentSet L) {φ : Fm} :
    φ.neg ∈ Γ.1 ↔ φ ∉ Γ.1 := by
  constructor
  · intro hneg hφ
    have htaut : (φ.imp (φ.neg.imp .bot)).IsTautology :=
      CondFormula.isTautology_iff.mpr fun v c ↦ by
        simp only [CondFormula.boolEval_imp, CondFormula.boolEval_neg, CondFormula.boolEval_bot]
        cases φ.boolEval v c <;> rfl
    exact Γ.bot_notMem hL (Γ.mp hL hneg (Γ.mp hL hφ (Γ.mem_of_mem_logic hL (hL.tautology htaut))))
  · intro hnot
    have hInc := (isMaxConsistentSet_iff.mp Γ.2).2 (insert φ Γ.1) (Set.ssubset_insert hnot)
    exact (Γ.mem_iff_derives hL).mpr (not_not.mp ((isConsistentSet_insert_iff hL).not.mp hInc))

/-- Disjunction property (primality) of a maximal `L`-consistent set. -/
theorem or_mem_iff {L : Set Fm} (hL : IsCondLogic L) (Γ : MaxConsistentSet L) {φ ψ : Fm} :
    φ.or ψ ∈ Γ.1 ↔ φ ∈ Γ.1 ∨ ψ ∈ Γ.1 := by
  constructor
  · intro hor
    by_cases hφ : φ ∈ Γ.1
    · exact Or.inl hφ
    · right
      have hneg : φ.neg ∈ Γ.1 := (Γ.neg_mem_iff hL).mpr hφ
      have htaut : ((φ.or ψ).imp (φ.neg.imp ψ)).IsTautology :=
        CondFormula.isTautology_iff.mpr fun v c ↦ by
          simp only [CondFormula.boolEval_imp, CondFormula.boolEval_or, CondFormula.boolEval_neg]
          cases φ.boolEval v c <;> cases ψ.boolEval v c <;> rfl
      exact Γ.mp hL hneg (Γ.mp hL hor (Γ.mem_of_mem_logic hL (hL.tautology htaut)))
  · rintro (hφ | hψ)
    · refine Γ.mp hL hφ (Γ.mem_of_mem_logic hL
        (hL.tautology (CondFormula.isTautology_iff.mpr fun v c ↦ ?_)))
      simp only [CondFormula.boolEval_imp, CondFormula.boolEval_or]
      cases φ.boolEval v c <;> cases ψ.boolEval v c <;> rfl
    · refine Γ.mp hL hψ (Γ.mem_of_mem_logic hL
        (hL.tautology (CondFormula.isTautology_iff.mpr fun v c ↦ ?_)))
      simp only [CondFormula.boolEval_imp, CondFormula.boolEval_or]
      cases φ.boolEval v c <;> cases ψ.boolEval v c <;> rfl

/-- Implication membership in a maximal `L`-consistent set. -/
theorem imp_mem_iff {L : Set Fm} (hL : IsCondLogic L) (Γ : MaxConsistentSet L) {φ ψ : Fm} :
    φ.imp ψ ∈ Γ.1 ↔ (φ ∈ Γ.1 → ψ ∈ Γ.1) := by
  rw [CondFormula.imp_def, Γ.or_mem_iff hL, Γ.neg_mem_iff hL]
  by_cases h : φ ∈ Γ.1 <;> simp [h]

/-- Conjunction membership in a maximal `L`-consistent set. -/
theorem and_mem_iff {L : Set Fm} (hL : IsCondLogic L) (Γ : MaxConsistentSet L) {φ ψ : Fm} :
    φ.and ψ ∈ Γ.1 ↔ φ ∈ Γ.1 ∧ ψ ∈ Γ.1 := by
  rw [CondFormula.and_def, Γ.neg_mem_iff hL, Γ.or_mem_iff hL,
    Γ.neg_mem_iff hL, Γ.neg_mem_iff hL]
  by_cases h₁ : φ ∈ Γ.1 <;> by_cases h₂ : ψ ∈ Γ.1 <;> simp [h₁, h₂]

/-- Biconditional membership in a maximal `L`-consistent set. -/
theorem iff_mem_iff {L : Set Fm} (hL : IsCondLogic L) (Γ : MaxConsistentSet L) {φ ψ : Fm} :
    φ.iff ψ ∈ Γ.1 ↔ (φ ∈ Γ.1 ↔ ψ ∈ Γ.1) := by
  rw [CondFormula.iff_def, Γ.and_mem_iff hL, Γ.imp_mem_iff hL, Γ.imp_mem_iff hL]
  by_cases h₁ : φ ∈ Γ.1 <;> by_cases h₂ : ψ ∈ Γ.1 <;> simp [h₁, h₂]

end MaxConsistentSet

/-- Characterization of theoremhood in `L` as membership in all maximal `L`-consistent sets. -/
theorem mem_iff_forall_maxConsistentSet {L : Set Fm} (hL : IsCondLogic L) {φ : Fm} :
    φ ∈ L ↔ ∀ Γ : MaxConsistentSet L, φ ∈ Γ.1 := by
  constructor
  · exact fun hφ Γ ↦ Γ.mem_of_mem_logic hL hφ
  · intro hall
    by_contra hnot
    have hNotDer : ¬ Derives L ∅ φ := mt (derives_empty_iff hL).mp hnot
    have hCons : IsConsistentSet L (insert φ.neg ∅) :=
      (isConsistentSet_insert_neg_iff hL).mpr hNotDer
    obtain ⟨Δ, hSub, hMax⟩ := exists_isMaxConsistentSet hCons
    let Γ : MaxConsistentSet L := ⟨Δ, hMax⟩
    have hneg : φ.neg ∈ Γ.1 := hSub (Set.mem_insert φ.neg ∅)
    exact ((Γ.neg_mem_iff hL).mp hneg) (hall Γ)

/-- The canonical proof set `|φ|_L = {Γ : MaxConsistentSet L | φ ∈ Γ.1}` of a formula `φ`. -/
def proofSet (L : Set Fm) (φ : Fm) : Set (MaxConsistentSet L) :=
  {Γ : MaxConsistentSet L | φ ∈ Γ.1}

/-- Unfolding equation for `proofSet`. -/
theorem proofSet_def (L : Set Fm) (φ : Fm) :
    proofSet L φ = {Γ : MaxConsistentSet L | φ ∈ Γ.1} := by rfl

/-- Membership in `proofSet L φ` reduces to `φ ∈ Γ.1`. -/
@[simp] theorem mem_proofSet_iff {L : Set Fm} {φ : Fm} {Γ : MaxConsistentSet L} :
    Γ ∈ proofSet L φ ↔ φ ∈ Γ.1 := Iff.rfl

/-- The proof set of `bot` is empty. -/
theorem proofSet_bot {L : Set Fm} (hL : IsCondLogic L) :
    proofSet L .bot = ∅ :=
  Set.eq_empty_of_forall_notMem fun Γ ↦ Γ.bot_notMem hL

/-- The proof set of `top` is `Set.univ`. -/
theorem proofSet_top {L : Set Fm} (hL : IsCondLogic L) :
    proofSet L .top = Set.univ :=
  Set.eq_univ_of_forall fun Γ ↦ Γ.top_mem hL

/-- Proof set of a negation equals the complement of the proof set. -/
theorem proofSet_neg {L : Set Fm} (hL : IsCondLogic L) (φ : Fm) :
    proofSet L φ.neg = (proofSet L φ)ᶜ := by
  ext Γ; exact Γ.neg_mem_iff hL

/-- Proof set of a disjunction equals the union of proof sets. -/
theorem proofSet_or {L : Set Fm} (hL : IsCondLogic L) (φ ψ : Fm) :
    proofSet L (φ.or ψ) = proofSet L φ ∪ proofSet L ψ := by
  ext Γ; exact Γ.or_mem_iff hL

/-- Proof set of a conjunction equals the intersection of proof sets. -/
theorem proofSet_and {L : Set Fm} (hL : IsCondLogic L) (φ ψ : Fm) :
    proofSet L (φ.and ψ) = proofSet L φ ∩ proofSet L ψ := by
  ext Γ; exact Γ.and_mem_iff hL

/-- `proofSet L φ = Set.univ` if and only if `φ ∈ L`. -/
theorem proofSet_eq_univ_iff {L : Set Fm} (hL : IsCondLogic L) {φ : Fm} :
    proofSet L φ = Set.univ ↔ φ ∈ L := by
  rw [Set.eq_univ_iff_forall, mem_iff_forall_maxConsistentSet hL]
  rfl

/-- Inclusion of proof sets characterizes provable implication in `L`. -/
theorem proofSet_subset_iff {L : Set Fm} (hL : IsCondLogic L) {α β : Fm} :
    proofSet L α ⊆ proofSet L β ↔ α.imp β ∈ L := by
  rw [Set.subset_def, mem_iff_forall_maxConsistentSet hL]
  exact forall_congr' fun Γ ↦ (Γ.imp_mem_iff hL).symm

/-- Equality of proof sets characterizes provable equivalence in `L`. -/
theorem proofSet_eq_iff {L : Set Fm} (hL : IsCondLogic L) {α β : Fm} :
    proofSet L α = proofSet L β ↔ α.iff β ∈ L := by
  rw [Set.ext_iff, mem_iff_forall_maxConsistentSet hL]
  exact forall_congr' fun Γ ↦ (Γ.iff_mem_iff hL).symm

/-! ### Canonical regular neighborhood model and Chellas completeness of `CR` -/

/-- The canonical neighborhood frame of a consistent regular conditional logic `L`, whose worlds
are maximal `L`-consistent sets and whose neighborhoods at `(Γ, Z)` are supersets of `proofSet L β`
for witnesses `Z = proofSet L α` with `α ⊞ β ∈ Γ`. -/
abbrev canonicalRegNbhdFrame {L : Set Fm} (hL : IsRegular L) (hCons : IsConsistentLogic L) :
    CondNeighborhoodFrame.{0} where
  World := MaxConsistentSet L
  nonempty_world := nonempty_maxConsistentSet hL.isCondLogic hCons
  nbhd Γ Z :=
    {X : Set (MaxConsistentSet L) |
      ∃ α β : Fm, Z = proofSet L α ∧ α.boxright β ∈ Γ.1 ∧ proofSet L β ⊆ X}

/-- Membership in `(canonicalRegNbhdFrame hL hCons).nbhd Γ Z`. -/
theorem mem_canonicalRegNbhdFrame_nbhd {L : Set Fm} (hL : IsRegular L)
    (hCons : IsConsistentLogic L) (Γ : MaxConsistentSet L)
    (Z X : Set (MaxConsistentSet L)) :
    X ∈ (canonicalRegNbhdFrame hL hCons).nbhd Γ Z ↔
      ∃ α β : Fm, Z = proofSet L α ∧ α.boxright β ∈ Γ.1 ∧ proofSet L β ⊆ X := Iff.rfl

/-- The canonical valuation model on `canonicalRegNbhdFrame hL hCons` assigning `proofSet L (var p)`
to each variable `p`. -/
def canonicalRegNbhdModel {L : Set Fm} (hL : IsRegular L) (hCons : IsConsistentLogic L) :
    CondNeighborhoodModel (canonicalRegNbhdFrame hL hCons) where
  val p := proofSet L (.var p)

/-- Valuation of a propositional variable in `canonicalRegNbhdModel`. -/
@[simp] theorem canonicalRegNbhdModel_val {L : Set Fm} (hL : IsRegular L)
    (hCons : IsConsistentLogic L) (p : PropVar) :
    (canonicalRegNbhdModel hL hCons).val p = proofSet L (.var p) := by rfl

/-- For every consistent regular conditional logic `L`, `canonicalRegNbhdFrame hL hCons` is a
regular neighborhood frame. -/
theorem isRegular_canonicalRegNbhdFrame {L : Set Fm} (hL : IsRegular L)
    (hCons : IsConsistentLogic L) :
    (canonicalRegNbhdFrame hL hCons).IsRegular := by
  have hCond := hL.isCondLogic
  rw [CondNeighborhoodFrame.isRegular_iff, CondNeighborhoodFrame.satisfiesCM_iff,
    CondNeighborhoodFrame.satisfiesCC_iff]
  refine ⟨?_, ?_⟩
  · rintro Γ X Y Z ⟨α, β, rfl, hbox, hSub⟩
    exact ⟨⟨α, β, rfl, hbox, hSub.trans Set.inter_subset_left⟩,
      ⟨α, β, rfl, hbox, hSub.trans Set.inter_subset_right⟩⟩
  · rintro Γ X Y Z ⟨α₁, β₁, rfl, hbox₁, hSub₁⟩ ⟨α₂, β₂, hZ₂, hbox₂, hSub₂⟩
    have hiff : α₂.iff α₁ ∈ L := (proofSet_eq_iff hCond).mp hZ₂.symm
    have hbox₂' : α₁.boxright β₂ ∈ Γ.1 :=
      Γ.mp hCond hbox₂ (Γ.mem_of_mem_logic hCond (hCond.iff_mp (hL.rcea β₂ hiff)))
    have hboth : (α₁.boxright β₁).and (α₁.boxright β₂) ∈ Γ.1 :=
      (Γ.and_mem_iff hCond).mpr ⟨hbox₁, hbox₂'⟩
    have hcc : ((α₁.boxright β₁).and (α₁.boxright β₂)).imp (α₁.boxright (β₁.and β₂)) ∈ L := by
      rw [← axiomCC_def]
      exact hL.isSemiregular.cc α₁ β₁ β₂
    refine ⟨α₁, β₁.and β₂, rfl, Γ.mp hCond hboth (Γ.mem_of_mem_logic hCond hcc), ?_⟩
    rw [proofSet_and hCond]
    exact Set.inter_subset_inter hSub₁ hSub₂

/-- Truth lemma for the canonical regular neighborhood model: `[φ]^M = proofSet L φ`. -/
theorem canonicalRegNbhdModel_truthSet {L : Set Fm} (hL : IsRegular L)
    (hCons : IsConsistentLogic L) (φ : Fm) :
    (canonicalRegNbhdModel hL hCons).truthSet φ = proofSet L φ := by
  have hCond := hL.isCondLogic
  induction φ with
  | var p => rw [CondNeighborhoodModel.truthSet_var, canonicalRegNbhdModel_val]
  | bot => rw [CondNeighborhoodModel.truthSet_bot, proofSet_bot hCond]
  | neg ψ ih => rw [CondNeighborhoodModel.truthSet_neg, ih, proofSet_neg hCond]
  | or ψ₁ ψ₂ ih₁ ih₂ => rw [CondNeighborhoodModel.truthSet_or, ih₁, ih₂, proofSet_or hCond]
  | boxright ψ₁ ψ₂ ih₁ ih₂ =>
      ext Γ
      rw [CondNeighborhoodModel.mem_truthSet_iff, CondNeighborhoodModel.satisfies_boxright,
        ih₁, ih₂, mem_canonicalRegNbhdFrame_nbhd, mem_proofSet_iff]
      constructor
      · rintro ⟨α, β, hZ, hbox, hSub⟩
        have hiff : α.iff ψ₁ ∈ L := (proofSet_eq_iff hCond).mp hZ.symm
        have hbox₁ : ψ₁.boxright β ∈ Γ.1 :=
          Γ.mp hCond hbox (Γ.mem_of_mem_logic hCond (hCond.iff_mp (hL.rcea β hiff)))
        have himp : β.imp ψ₂ ∈ L := (proofSet_subset_iff hCond).mp hSub
        have hrcm : (ψ₁.boxright β).imp (ψ₁.boxright ψ₂) ∈ L :=
          hL.isSemiregular.boxright_imp_of_imp himp
        exact Γ.mp hCond hbox₁ (Γ.mem_of_mem_logic hCond hrcm)
      · intro hbox
        exact ⟨ψ₁, ψ₂, rfl, hbox, Set.Subset.rfl⟩

/-- The canonical regular neighborhood model validates `φ` if and only if `φ ∈ L`. -/
theorem canonicalRegNbhdModel_validates_iff {L : Set Fm} (hL : IsRegular L)
    (hCons : IsConsistentLogic L) {φ : Fm} :
    (canonicalRegNbhdModel hL hCons).Validates φ ↔ φ ∈ L := by
  rw [CondNeighborhoodModel.validates_iff_truthSet_eq_univ,
    canonicalRegNbhdModel_truthSet hL hCons φ, proofSet_eq_univ_iff hL.isCondLogic]

/-- Every consistent regular conditional logic is the exact set of formulas validated by a model
over a regular neighborhood frame. -/
theorem exists_regular_neighborhoodModel_exact {L : Set Fm} (hL : IsRegular L)
    (hCons : IsConsistentLogic L) :
    ∃ (F : CondNeighborhoodFrame.{0}) (M : CondNeighborhoodModel F),
      F.IsRegular ∧ {φ : Fm | M.Validates φ} = L := by
  refine ⟨canonicalRegNbhdFrame hL hCons, canonicalRegNbhdModel hL hCons,
    isRegular_canonicalRegNbhdFrame hL hCons, ?_⟩
  ext φ
  exact canonicalRegNbhdModel_validates_iff hL hCons

/-- Chellas's soundness and completeness theorem for `CR` with respect to the class of all regular
neighborhood frames. -/
theorem logicCR_eq_nbhdClassLogic_regularNeighborhoodClass :
    logicCR = nbhdClassLogic regularNeighborhoodClass.{0} := by
  apply Set.Subset.antisymm logicCR_subset_nbhdClassLogic_regularNeighborhoodClass
  intro φ hφ
  have hF : canonicalRegNbhdFrame isRegular_logicCR isConsistentLogic_logicCR ∈
      regularNeighborhoodClass.{0} :=
    mem_regularNeighborhoodClass_iff.mpr
      (isRegular_canonicalRegNbhdFrame isRegular_logicCR isConsistentLogic_logicCR)
  have hFrameVal :
      (canonicalRegNbhdFrame isRegular_logicCR isConsistentLogic_logicCR).Validates φ :=
    (nbhdClassValidates_iff.mp (mem_nbhdClassLogic_iff.mp hφ)) _ hF
  exact (canonicalRegNbhdModel_validates_iff isRegular_logicCR isConsistentLogic_logicCR).mp
    (CondNeighborhoodFrame.validates_iff.mp hFrameVal
      (canonicalRegNbhdModel isRegular_logicCR isConsistentLogic_logicCR))

/-! ### Canonical formula selection model and Weiss completeness of `Ck` -/

/-- The canonical formula selection frame of a consistent seminormal conditional logic `L`. -/
abbrev canonicalFormulaFrame {L : Set Fm} (hL : IsSeminormal L) (hCons : IsConsistentLogic L) :
    FormulaSelectionFrame.{0} where
  World := MaxConsistentSet L
  nonempty_world := nonempty_maxConsistentSet hL.isCondLogic hCons
  select Γ φ := {Δ : MaxConsistentSet L | ∀ ψ : Fm, φ.boxright ψ ∈ Γ.1 → ψ ∈ Δ.1}

/-- Membership in `(canonicalFormulaFrame hL hCons).select Γ φ`. -/
theorem mem_canonicalFormulaFrame_select {L : Set Fm} (hL : IsSeminormal L)
    (hCons : IsConsistentLogic L) (Γ Δ : MaxConsistentSet L) (φ : Fm) :
    Δ ∈ (canonicalFormulaFrame hL hCons).select Γ φ ↔
      ∀ ψ : Fm, φ.boxright ψ ∈ Γ.1 → ψ ∈ Δ.1 := Iff.rfl

/-- The canonical formula selection model on `canonicalFormulaFrame hL hCons`. -/
def canonicalFormulaModel {L : Set Fm} (hL : IsSeminormal L) (hCons : IsConsistentLogic L) :
    FormulaSelectionModel (canonicalFormulaFrame hL hCons) where
  val p := proofSet L (.var p)

/-- Valuation of a propositional variable in `canonicalFormulaModel`. -/
@[simp] theorem canonicalFormulaModel_val {L : Set Fm} (hL : IsSeminormal L)
    (hCons : IsConsistentLogic L) (p : PropVar) :
    (canonicalFormulaModel hL hCons).val p = proofSet L (.var p) := by rfl

private theorem boxright_conjList_mem {L : Set Fm} (hL : IsSeminormal L)
    (Γ : MaxConsistentSet L) (φ : Fm) :
    ∀ {l : List Fm}, (∀ θ ∈ l, φ.boxright θ ∈ Γ.1) → φ.boxright (CondFormula.conjList l) ∈ Γ.1
  | [], _ => by
      rw [CondFormula.conjList_nil, ← axiomCN_def]
      exact Γ.mem_of_mem_logic hL.isCondLogic (hL.cn φ)
  | θ :: l, hl => by
      have hCond := hL.isCondLogic
      have h₁ : φ.boxright θ ∈ Γ.1 := hl θ List.mem_cons_self
      have h₂ : φ.boxright (CondFormula.conjList l) ∈ Γ.1 :=
        boxright_conjList_mem hL Γ φ (fun δ hδ ↦ hl δ (List.mem_cons_of_mem _ hδ))
      have hboth : (φ.boxright θ).and (φ.boxright (CondFormula.conjList l)) ∈ Γ.1 :=
        (Γ.and_mem_iff hCond).mpr ⟨h₁, h₂⟩
      have hcc : ((φ.boxright θ).and (φ.boxright (CondFormula.conjList l))).imp
          (φ.boxright (θ.and (CondFormula.conjList l))) ∈ L := by
        rw [← axiomCC_def]
        exact hL.isSemiregular.cc φ θ (CondFormula.conjList l)
      rw [CondFormula.conjList_cons]
      exact Γ.mp hCond hboth (Γ.mem_of_mem_logic hCond hcc)

private theorem canonicalFormulaFrame_select_subset_proofSet_iff {L : Set Fm}
    (hL : IsSeminormal L) (hCons : IsConsistentLogic L) (Γ : MaxConsistentSet L) (φ ψ : Fm) :
    (canonicalFormulaFrame hL hCons).select Γ φ ⊆ proofSet L ψ ↔ φ.boxright ψ ∈ Γ.1 := by
  have hCond := hL.isCondLogic
  constructor
  · intro hSub
    by_contra hnot
    let S : Set Fm := {θ : Fm | φ.boxright θ ∈ Γ.1}
    have hNotDer : ¬ Derives L S ψ := by
      rw [derives_iff]
      rintro ⟨l, hl, himp⟩
      have hboxConj : φ.boxright (CondFormula.conjList l) ∈ Γ.1 :=
        boxright_conjList_mem hL Γ φ hl
      have hrcm : (φ.boxright (CondFormula.conjList l)).imp (φ.boxright ψ) ∈ L :=
        hL.isSemiregular.boxright_imp_of_imp himp
      exact hnot (Γ.mp hCond hboxConj (Γ.mem_of_mem_logic hCond hrcm))
    have hConsExt : IsConsistentSet L (insert ψ.neg S) :=
      (isConsistentSet_insert_neg_iff hCond).mpr hNotDer
    obtain ⟨Δ₀, hSubΔ₀, hMaxΔ₀⟩ := exists_isMaxConsistentSet hConsExt
    let Δ : MaxConsistentSet L := ⟨Δ₀, hMaxΔ₀⟩
    have hΔSel : Δ ∈ (canonicalFormulaFrame hL hCons).select Γ φ :=
      fun θ hθ ↦ hSubΔ₀ (Set.mem_insert_of_mem ψ.neg hθ)
    have hψMem : ψ ∈ Δ.1 := mem_proofSet_iff.mp (hSub hΔSel)
    have hψNeg : ψ.neg ∈ Δ.1 := hSubΔ₀ (Set.mem_insert ψ.neg S)
    exact ((Δ.neg_mem_iff hCond).mp hψNeg) hψMem
  · intro hbox Δ hΔ
    exact hΔ ψ hbox

/-- Truth lemma for the canonical formula selection model: `[φ]^M = proofSet L φ`. -/
theorem canonicalFormulaModel_truthSet {L : Set Fm} (hL : IsSeminormal L)
    (hCons : IsConsistentLogic L) (φ : Fm) :
    (canonicalFormulaModel hL hCons).truthSet φ = proofSet L φ := by
  have hCond := hL.isCondLogic
  induction φ with
  | var p => rw [FormulaSelectionModel.truthSet_var, canonicalFormulaModel_val]
  | bot => rw [FormulaSelectionModel.truthSet_bot, proofSet_bot hCond]
  | neg ψ ih => rw [FormulaSelectionModel.truthSet_neg, ih, proofSet_neg hCond]
  | or ψ₁ ψ₂ ih₁ ih₂ => rw [FormulaSelectionModel.truthSet_or, ih₁, ih₂, proofSet_or hCond]
  | boxright ψ₁ ψ₂ _ ih₂ =>
      ext Γ
      rw [FormulaSelectionModel.mem_truthSet_iff, FormulaSelectionModel.satisfies_boxright,
        ih₂, canonicalFormulaFrame_select_subset_proofSet_iff hL hCons, mem_proofSet_iff]

/-- The canonical formula selection model validates `φ` if and only if `φ ∈ L`. -/
theorem canonicalFormulaModel_validates_iff {L : Set Fm} (hL : IsSeminormal L)
    (hCons : IsConsistentLogic L) {φ : Fm} :
    (canonicalFormulaModel hL hCons).Validates φ ↔ φ ∈ L := by
  rw [FormulaSelectionModel.validates_iff_truthSet_eq_univ,
    canonicalFormulaModel_truthSet hL hCons φ, proofSet_eq_univ_iff hL.isCondLogic]

/-- Every consistent seminormal conditional logic is the exact set of formulas validated by a
formula selection model. -/
theorem exists_formulaSelectionModel_exact {L : Set Fm} (hL : IsSeminormal L)
    (hCons : IsConsistentLogic L) :
    ∃ (F : FormulaSelectionFrame.{0}) (M : FormulaSelectionModel F),
      {φ : Fm | M.Validates φ} = L := by
  refine ⟨canonicalFormulaFrame hL hCons, canonicalFormulaModel hL hCons, ?_⟩
  ext φ
  exact canonicalFormulaModel_validates_iff hL hCons

/-- Weiss's soundness and completeness theorem for `Ck` with respect to the class of all formula
selection frames. -/
theorem logicCk_eq_formulaClassLogic_formulaSelectionClass :
    logicCk = formulaClassLogic formulaSelectionClass.{0} := by
  apply Set.Subset.antisymm logicCk_subset_formulaClassLogic_formulaSelectionClass
  intro φ hφ
  have hFrameVal :
      (canonicalFormulaFrame isSeminormal_logicCk isConsistentLogic_logicCk).Validates φ :=
    (formulaClassValidates_iff.mp (mem_formulaClassLogic_iff.mp hφ)) _
      mem_formulaSelectionClass_iff
  exact (canonicalFormulaModel_validates_iff isSeminormal_logicCk isConsistentLogic_logicCk).mp
    (FormulaSelectionFrame.validates_iff.mp hFrameVal
      (canonicalFormulaModel isSeminormal_logicCk isConsistentLogic_logicCk))

/-! ### Canonical proposition selection model and Chellas completeness of `CK` -/

/-- The canonical proposition selection frame of a consistent normal conditional logic `L`,
defined without choice over all formula representatives `Z = proofSet L α`. -/
abbrev canonicalPropFrame {L : Set Fm} (hL : IsNormal L) (hCons : IsConsistentLogic L) :
    PropSelectionFrame.{0} where
  World := MaxConsistentSet L
  nonempty_world := nonempty_maxConsistentSet hL.isCondLogic hCons
  select Γ Z :=
    {Δ : MaxConsistentSet L | ∀ α ψ : Fm, Z = proofSet L α → α.boxright ψ ∈ Γ.1 → ψ ∈ Δ.1}

/-- Membership in `(canonicalPropFrame hL hCons).select Γ Z`. -/
theorem mem_canonicalPropFrame_select {L : Set Fm} (hL : IsNormal L)
    (hCons : IsConsistentLogic L) (Γ Δ : MaxConsistentSet L)
    (Z : Set (MaxConsistentSet L)) :
    Δ ∈ (canonicalPropFrame hL hCons).select Γ Z ↔
      ∀ α ψ : Fm, Z = proofSet L α → α.boxright ψ ∈ Γ.1 → ψ ∈ Δ.1 := Iff.rfl

/-- The canonical proposition selection model on `canonicalPropFrame hL hCons`. -/
def canonicalPropModel {L : Set Fm} (hL : IsNormal L) (hCons : IsConsistentLogic L) :
    PropSelectionModel (canonicalPropFrame hL hCons) where
  val p := proofSet L (.var p)

/-- Valuation of a propositional variable in `canonicalPropModel`. -/
@[simp] theorem canonicalPropModel_val {L : Set Fm} (hL : IsNormal L)
    (hCons : IsConsistentLogic L) (p : PropVar) :
    (canonicalPropModel hL hCons).val p = proofSet L (.var p) := by rfl

/-- On canonical proof sets, the proposition selection function of `canonicalPropFrame` agrees
with the formula selection function of `canonicalFormulaFrame`. -/
theorem canonicalPropFrame_select_proofSet {L : Set Fm} (hL : IsNormal L)
    (hCons : IsConsistentLogic L) (Γ : MaxConsistentSet L) (φ : Fm) :
    (canonicalPropFrame hL hCons).select Γ (proofSet L φ) =
      (canonicalFormulaFrame hL.isSeminormal hCons).select Γ φ := by
  have hCond := hL.isCondLogic
  ext Δ
  rw [mem_canonicalPropFrame_select, mem_canonicalFormulaFrame_select]
  constructor
  · exact fun h ψ hbox ↦ h φ ψ rfl hbox
  · intro h α ψ hZ hbox
    have hiff : α.iff φ ∈ L := (proofSet_eq_iff hCond).mp hZ.symm
    have hbox' : φ.boxright ψ ∈ Γ.1 :=
      Γ.mp hCond hbox (Γ.mem_of_mem_logic hCond (hCond.iff_mp (hL.isRegular.rcea ψ hiff)))
    exact h ψ hbox'

/-- Truth lemma for the canonical proposition selection model: `[φ]^M = proofSet L φ`. -/
theorem canonicalPropModel_truthSet {L : Set Fm} (hL : IsNormal L)
    (hCons : IsConsistentLogic L) (φ : Fm) :
    (canonicalPropModel hL hCons).truthSet φ = proofSet L φ := by
  have hCond := hL.isCondLogic
  induction φ with
  | var p => rw [PropSelectionModel.truthSet_var, canonicalPropModel_val]
  | bot => rw [PropSelectionModel.truthSet_bot, proofSet_bot hCond]
  | neg ψ ih => rw [PropSelectionModel.truthSet_neg, ih, proofSet_neg hCond]
  | or ψ₁ ψ₂ ih₁ ih₂ => rw [PropSelectionModel.truthSet_or, ih₁, ih₂, proofSet_or hCond]
  | boxright ψ₁ ψ₂ ih₁ ih₂ =>
      ext Γ
      rw [PropSelectionModel.mem_truthSet_iff, PropSelectionModel.satisfies_boxright,
        ih₁, ih₂, canonicalPropFrame_select_proofSet hL hCons,
        canonicalFormulaFrame_select_subset_proofSet_iff hL.isSeminormal hCons, mem_proofSet_iff]

/-- The canonical proposition selection model validates `φ` if and only if `φ ∈ L`. -/
theorem canonicalPropModel_validates_iff {L : Set Fm} (hL : IsNormal L)
    (hCons : IsConsistentLogic L) {φ : Fm} :
    (canonicalPropModel hL hCons).Validates φ ↔ φ ∈ L := by
  rw [PropSelectionModel.validates_iff_truthSet_eq_univ,
    canonicalPropModel_truthSet hL hCons φ, proofSet_eq_univ_iff hL.isCondLogic]

/-- Every consistent normal conditional logic is the exact set of formulas validated by a
proposition selection model. -/
theorem exists_propSelectionModel_exact {L : Set Fm} (hL : IsNormal L)
    (hCons : IsConsistentLogic L) :
    ∃ (F : PropSelectionFrame.{0}) (M : PropSelectionModel F),
      {φ : Fm | M.Validates φ} = L := by
  refine ⟨canonicalPropFrame hL hCons, canonicalPropModel hL hCons, ?_⟩
  ext φ
  exact canonicalPropModel_validates_iff hL hCons

/-- Chellas's soundness and completeness theorem for `CK` with respect to the class of all
proposition selection frames. -/
theorem logicCK_eq_propClassLogic_propSelectionClass :
    logicCK = propClassLogic propSelectionClass.{0} := by
  apply Set.Subset.antisymm logicCK_subset_propClassLogic_propSelectionClass
  intro φ hφ
  have hFrameVal :
      (canonicalPropFrame isNormal_logicCK isConsistentLogic_logicCK).Validates φ :=
    (propClassValidates_iff.mp (mem_propClassLogic_iff.mp hφ)) _
      mem_propSelectionClass_iff
  exact (canonicalPropModel_validates_iff isNormal_logicCK isConsistentLogic_logicCK).mp
    (PropSelectionFrame.validates_iff.mp hFrameVal
      (canonicalPropModel isNormal_logicCK isConsistentLogic_logicCK))

end Papers.arxiv_2607_21320
