module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Harding and Ilya Shapirovsky, "On Modal Logics of Connectedness in Metric Spaces",
arXiv:2606.31880, https://arxiv.org/abs/2606.31880, EPTCS 447 (2026), pp. 484-499,
doi:10.4204/EPTCS.447.27. Original paper copyright (c) 2026 John Harding and Ilya Shapirovsky,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_31880.MetricLogics
public import Papers.arxiv_2606_31880.Syntax

import Mathlib.Order.Zorn

/-!
# Canonical Models, Lindenbaum's Lemma, and Sahlqvist Canonicity (`arXiv:2606.31880`)

Canonical Kripke models, Lindenbaum's lemma, the canonical truth lemma, point-generated canonical
submodels, and canonical frame properties for $\mathrm{Metr}(\mathrm{A})$ and
$\mathrm{Metr}(\mathrm{A}, \Diamond)$, supporting Section 3 of John Harding and Ilya Shapirovsky,
*On Modal Logics of Connectedness in Metric Spaces* (`arXiv:2606.31880`).

## Main declarations

- `conjList`, `SetConsistent`, `IsMCS`, `exists_mcs_of_setConsistent`, `exists_mcs_of_consistent`.
- `MCS`, `canonRel`, `canonVal`, `canon_exists_dia`, `canon_truth_lemma`.
- `GenWorld`, `genRel`, `genVal`, `genRel_satisfies_iff`.
- `canonRel_refl_of_ax`, `canonRel_symm_of_ax`, `canonRel_le_of_ax`, `canonRel_comp_le_of_ax`,
  `canonRel_metrAx_props`.

## Source correspondence

- `sections/3-FMP.tex`: Step (A) of
  `\label{thm:poly:fmp-top-manyD}` (lines 325–332).

## Formalization Notes

None.
-/

@[expose] public section

namespace MetricModalLogic

section CanonicalModel

variable {ι P : Type*}

/-- Conjunction of a list of formulas (`top` on the empty list). -/
def conjList : List (PolyFormula ι P) → PolyFormula ι P
  | [] => .top | φ :: l => φ.and (conjList l)
lemma conjList_def (l : List (PolyFormula ι P)) :
    conjList l = match l with | [] => .top | φ :: tl => φ.and (conjList tl) := by
  cases l <;> rfl
@[simp, grind =] theorem conjList_nil : conjList ([] : List (PolyFormula ι P)) = .top := rfl
@[simp, grind =] theorem conjList_cons (φ : PolyFormula ι P) (l : List (PolyFormula ι P)) :
    conjList (φ :: l) = φ.and (conjList l) := rfl

private lemma derives_taut_and {Ax : Set (PolyFormula ι P)} {φ ψ : PolyFormula ι P} :
    Derives Ax (.imp (φ.and ψ) φ) ∧ Derives Ax (.imp (φ.and ψ) ψ) :=
  ⟨Derives.taut (fun v hbot himp ↦ by
      simp only [PolyFormula.and_def, PolyFormula.neg_def, himp, hbot]
      cases v φ <;> cases v ψ <;> simp),
   Derives.taut (fun v hbot himp ↦ by
      simp only [PolyFormula.and_def, PolyFormula.neg_def, himp, hbot]
      cases v φ <;> cases v ψ <;> simp)⟩

private lemma derives_imp_and {Ax : Set (PolyFormula ι P)} {χ φ ψ : PolyFormula ι P}
    (h1 : Derives Ax (.imp χ φ)) (h2 : Derives Ax (.imp χ ψ)) : Derives Ax (.imp χ (φ.and ψ)) :=
  Derives.mp (Derives.mp (Derives.taut (fun v hbot himp ↦ by
    simp only [PolyFormula.and_def, PolyFormula.neg_def, himp, hbot]
    cases v χ <;> cases v φ <;> cases v ψ <;> simp)) h1) h2

private lemma derives_conjList_subset (Ax : Set (PolyFormula ι P))
    {l₁ l₂ : List (PolyFormula ι P)} (h : ∀ φ ∈ l₁, φ ∈ l₂) :
    Derives Ax (.imp (conjList l₂) (conjList l₁)) := by
  have hmem : ∀ (l : List (PolyFormula ι P)) {φ}, φ ∈ l → Derives Ax (.imp (conjList l) φ) := by
    intro l; induction l with
    | nil => intro _ hφ; cases hφ
    | cons ψ tl ih =>
      intro φ hφ; rcases List.mem_cons.mp hφ with rfl | htl
      · exact derives_taut_and.1
      · exact imp_trans derives_taut_and.2 (ih htl)
  induction l₁ with
  | nil => exact Derives.taut (fun v hbot himp ↦ by
      simp only [conjList_nil, PolyFormula.top_def, himp, hbot]; cases v (conjList l₂) <;> simp)
  | cons φ tl ih =>
    exact derives_imp_and (hmem l₂ (h φ List.mem_cons_self))
      (ih (fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ)))

private lemma derives_imp_conjList_singleton {Ax : Set (PolyFormula ι P)}
    {φ : PolyFormula ι P} (l : List (PolyFormula ι P)) (hl : ∀ ψ ∈ l, ψ = φ) :
    Derives Ax (.imp φ (conjList l)) := by
  induction l with
  | nil => exact Derives.taut (fun v hbot himp ↦ by
      simp only [conjList_nil, PolyFormula.top_def, himp, hbot]; cases v φ <;> simp)
  | cons ψ tl ih =>
    have hψ : ψ = φ := hl ψ List.mem_cons_self; subst hψ
    exact derives_imp_and (Derives.taut (fun v _ himp ↦ by simp [himp]))
      (ih (fun χ hχ ↦ hl χ (List.mem_cons_of_mem ψ hχ)))

private lemma exists_list_subset_and_derives_conjList_insert (Ax : Set (PolyFormula ι P))
    {ψ : PolyFormula ι P} {M : Set (PolyFormula ι P)} (l : List (PolyFormula ι P))
    (hl : ∀ χ ∈ l, χ ∈ insert ψ M) :
    ∃ l' : List (PolyFormula ι P), (∀ χ ∈ l', χ ∈ M) ∧
      Derives Ax (.imp (ψ.and (conjList l')) (conjList l)) := by
  induction l with
  | nil => exact ⟨[], by simp, Derives.taut (fun v hbot himp ↦ by
      simp only [conjList_nil, PolyFormula.top_def, himp, hbot]; cases v ψ <;> simp)⟩
  | cons χ tl ih =>
    obtain ⟨tl', htl', hder⟩ := ih (fun η hη ↦ hl η (List.mem_cons_of_mem χ hη))
    rcases hl χ List.mem_cons_self with rfl | hχM
    · exact ⟨tl', htl', derives_imp_and derives_taut_and.1 hder⟩
    · refine ⟨χ :: tl', fun η hη ↦ (List.mem_cons.mp hη).elim (fun h ↦ h ▸ hχM) (htl' η), ?_⟩
      exact derives_imp_and (imp_trans derives_taut_and.2 derives_taut_and.1)
        (imp_trans (derives_imp_and derives_taut_and.1
          (imp_trans derives_taut_and.2 derives_taut_and.2)) hder)

private lemma derives_box_conjList_map {Ax : Set (PolyFormula ι P)} (i : ι)
    (l : List (PolyFormula ι P)) {ψ : PolyFormula ι P} (h : Derives Ax (.imp (conjList l) ψ)) :
    Derives Ax (.imp (conjList (l.map (PolyFormula.box i))) (.box i ψ)) := by
  induction l generalizing ψ with
  | nil =>
    have hψ := Derives.mp h (Derives.taut (fun v hbot himp ↦ by
      simp only [conjList_nil, PolyFormula.top_def, himp, hbot]; simp))
    have ht : Derives Ax (.imp (.box i ψ) (.imp (conjList (List.map (PolyFormula.box i) []))
        (.box i ψ))) := Derives.taut (fun v hbot himp ↦ by
      simp only [List.map_nil, conjList_nil, PolyFormula.top_def, himp, hbot]
      cases v (.box i ψ) <;> simp)
    exact Derives.mp ht (Derives.nec i hψ)
  | cons χ tl ih =>
    have hcur : Derives Ax (.imp (.imp (conjList (χ :: tl)) ψ)
        (.imp (conjList tl) (.imp χ ψ))) := Derives.taut (fun v hbot himp ↦ by
      simp only [conjList_cons, PolyFormula.and_def, PolyFormula.neg_def, himp, hbot]
      cases v χ <;> cases v (conjList tl) <;> cases v ψ <;> simp)
    have ht : Derives Ax (.imp (.imp (conjList (tl.map (PolyFormula.box i)))
        ((PolyFormula.box i χ).imp (.box i ψ)))
        (.imp (conjList ((χ :: tl).map (PolyFormula.box i))) (.box i ψ))) :=
      Derives.taut (fun v hbot himp ↦ by
        simp only [List.map_cons, conjList_cons, PolyFormula.and_def, PolyFormula.neg_def, himp,
          hbot]
        cases v (conjList (tl.map (PolyFormula.box i))) <;> cases v (.box i χ) <;>
          cases v (.box i ψ) <;> simp)
    exact Derives.mp ht (imp_trans (ih (Derives.mp hcur h)) (Derives.modalK i χ ψ))

/-- Consistency of a set of formulas `S` with respect to axiom set `Ax`: no finite conjunction
from `S` is refutable in `Ax`. -/
def SetConsistent (Ax S : Set (PolyFormula ι P)) : Prop :=
  ∀ l : List (PolyFormula ι P), (∀ ψ ∈ l, ψ ∈ S) → ¬ Derives Ax (conjList l).neg
lemma setConsistent_def (Ax S : Set (PolyFormula ι P)) : SetConsistent Ax S =
    (∀ l : List (PolyFormula ι P), (∀ ψ ∈ l, ψ ∈ S) → ¬ Derives Ax (conjList l).neg) := rfl
@[simp, grind =] theorem setConsistent_iff {Ax S : Set (PolyFormula ι P)} : SetConsistent Ax S ↔
    ∀ l : List (PolyFormula ι P), (∀ ψ ∈ l, ψ ∈ S) → ¬ Derives Ax (conjList l).neg := Iff.rfl

/-- A singleton `{φ}` is `Ax`-consistent whenever `Consistent Ax φ`. -/
theorem setConsistent_singleton_of_consistent {Ax : Set (PolyFormula ι P)} {φ : PolyFormula ι P}
    (hφ : Consistent Ax φ) : SetConsistent Ax {φ} := fun l hl hneg ↦
  hφ (imp_trans (derives_imp_conjList_singleton l
    (fun ψ hψ ↦ Set.mem_singleton_iff.mp (hl ψ hψ))) hneg)

/-- Maximal `Ax`-consistent set predicate: `S` is `SetConsistent Ax` and contains either `ψ` or
`ψ.neg` for every formula `ψ`. -/
def IsMCS (Ax M : Set (PolyFormula ι P)) : Prop :=
  SetConsistent Ax M ∧ ∀ ψ : PolyFormula ι P, ψ ∈ M ∨ ψ.neg ∈ M
lemma isMCS_def (Ax M : Set (PolyFormula ι P)) :
    IsMCS Ax M = (SetConsistent Ax M ∧ ∀ ψ : PolyFormula ι P, ψ ∈ M ∨ ψ.neg ∈ M) := rfl
@[simp, grind =] theorem isMCS_iff {Ax M : Set (PolyFormula ι P)} :
    IsMCS Ax M ↔ SetConsistent Ax M ∧ ∀ ψ : PolyFormula ι P, ψ ∈ M ∨ ψ.neg ∈ M := Iff.rfl

/-- A maximal consistent set cannot contain both a formula and its negation. -/
theorem IsMCS.not_mem_neg {Ax M : Set (PolyFormula ι P)} (hM : IsMCS Ax M)
    {ψ : PolyFormula ι P} (hψ : ψ ∈ M) : ψ.neg ∉ M := fun hneg ↦
  hM.1 [ψ, ψ.neg] (by simp [hψ, hneg]) (Derives.taut (fun v hbot himp ↦ by
    simp only [conjList_cons, conjList_nil, PolyFormula.and_def, PolyFormula.neg_def,
      PolyFormula.top_def, himp, hbot]; cases v ψ <;> simp))

/-- In a maximal consistent set, `ψ.neg ∈ M` iff `ψ ∉ M`. -/
theorem IsMCS.neg_mem_iff {Ax M : Set (PolyFormula ι P)} (hM : IsMCS Ax M)
    (ψ : PolyFormula ι P) : ψ.neg ∈ M ↔ ψ ∉ M :=
  ⟨fun hneg h ↦ hM.not_mem_neg h hneg, fun h ↦ (hM.2 ψ).resolve_left h⟩

/-- Maximal consistent sets are closed under finite `Ax`-deduction. -/
theorem IsMCS.deductive_closed {Ax M : Set (PolyFormula ι P)} (hM : IsMCS Ax M)
    {l : List (PolyFormula ι P)} (hl : ∀ χ ∈ l, χ ∈ M) {ψ : PolyFormula ι P}
    (hder : Derives Ax (.imp (conjList l) ψ)) : ψ ∈ M := by
  by_contra hψ
  have ht : Derives Ax (.imp (.imp (conjList l) ψ) (conjList (ψ.neg :: l)).neg) :=
    Derives.taut (fun v hbot himp ↦ by
      simp only [conjList_cons, PolyFormula.and_def, PolyFormula.neg_def, himp, hbot]
      cases v ψ <;> cases v (conjList l) <;> simp)
  exact hM.1 (ψ.neg :: l) (fun χ hχ ↦ (List.mem_cons.mp hχ).elim
    (fun h ↦ h ▸ (hM.neg_mem_iff ψ).mpr hψ) (hl χ)) (Derives.mp ht hder)

/-- Maximal consistent sets are closed under derivable implications. -/
theorem IsMCS.mem_of_imp {Ax M : Set (PolyFormula ι P)} (hM : IsMCS Ax M)
    {φ ψ : PolyFormula ι P} (hder : Derives Ax (.imp φ ψ)) (hφ : φ ∈ M) : ψ ∈ M :=
  hM.deductive_closed (l := [φ]) (by simp [hφ]) (imp_trans derives_taut_and.1 hder)

/-- Every theorem of `Ax` belongs to every `Ax`-maximal consistent set. -/
theorem IsMCS.mem_of_derives {Ax M : Set (PolyFormula ι P)} (hM : IsMCS Ax M)
    {ψ : PolyFormula ι P} (hder : Derives Ax ψ) : ψ ∈ M := by
  have ht : Derives Ax (.imp ψ (.imp (conjList []) ψ)) := Derives.taut (fun v hbot himp ↦ by
    simp only [conjList_nil, PolyFormula.top_def, himp, hbot]; cases v ψ <;> simp)
  exact hM.deductive_closed (l := []) (by simp) (Derives.mp ht hder)

/-- Falsum never belongs to a maximal consistent set. -/
theorem IsMCS.bot_not_mem {Ax M : Set (PolyFormula ι P)} (hM : IsMCS Ax M) :
    (.bot : PolyFormula ι P) ∉ M := fun hbot ↦
  hM.1 [.bot] (by simp [hbot]) (Derives.taut (fun v hbot' himp ↦ by
    simp only [conjList_cons, conjList_nil, PolyFormula.and_def, PolyFormula.neg_def,
      PolyFormula.top_def, himp, hbot']; simp))

/-- Material implication membership in a maximal consistent set. -/
theorem IsMCS.imp_iff {Ax M : Set (PolyFormula ι P)} (hM : IsMCS Ax M)
    (φ ψ : PolyFormula ι P) : .imp φ ψ ∈ M ↔ (φ ∈ M → ψ ∈ M) := by
  constructor
  · intro himp hφ
    exact hM.deductive_closed (l := [.imp φ ψ, φ]) (by simp [himp, hφ])
      (Derives.taut (fun v hbot himp' ↦ by
        simp only [conjList_cons, conjList_nil, PolyFormula.and_def, PolyFormula.neg_def,
          PolyFormula.top_def, himp', hbot]; cases v φ <;> cases v ψ <;> simp))
  · intro h; by_cases hφ : φ ∈ M
    · exact hM.mem_of_imp (Derives.taut (fun v _ himp' ↦ by
        simp only [himp']; cases v φ <;> cases v ψ <;> simp)) (h hφ)
    · exact hM.mem_of_imp (Derives.taut (fun v hbot himp' ↦ by
        simp only [PolyFormula.neg_def, himp', hbot]; cases v φ <;> cases v ψ <;> simp))
        ((hM.neg_mem_iff φ).mpr hφ)

/-- Lindenbaum's lemma: every `SetConsistent Ax` set extends to a maximal consistent set. -/
theorem exists_mcs_of_setConsistent {Ax S : Set (PolyFormula ι P)}
    (hS : SetConsistent Ax S) : ∃ M : Set (PolyFormula ι P), S ⊆ M ∧ IsMCS Ax M := by
  let F : Set (Set (PolyFormula ι P)) := {T | SetConsistent Ax T}
  have hchain : ∀ C ⊆ F, IsChain (· ⊆ ·) C → C.Nonempty → ∃ ub ∈ F, ∀ T ∈ C, T ⊆ ub := by
    intro C hCF hC hne; refine ⟨⋃₀ C, fun l hl hder ↦ ?_, fun T hT ↦ Set.subset_sUnion_of_mem hT⟩
    have hfin : ∀ l' : List (PolyFormula ι P), (∀ ψ ∈ l', ψ ∈ ⋃₀ C) →
        ∃ T ∈ C, ∀ ψ ∈ l', ψ ∈ T := by
      intro l'; induction l' with
      | nil => intro _; obtain ⟨T, hT⟩ := hne; exact ⟨T, hT, by simp⟩
      | cons ψ tl ih =>
        intro hl'
        obtain ⟨T₁, hT₁, hψ⟩ := Set.mem_sUnion.mp (hl' ψ List.mem_cons_self)
        obtain ⟨T₂, hT₂, htl⟩ := ih (fun χ hχ ↦ hl' χ (List.mem_cons_of_mem ψ hχ))
        rcases hC.total hT₁ hT₂ with h12 | h21
        · exact ⟨T₂, hT₂, fun χ hχ ↦ (List.mem_cons.mp hχ).elim (fun h ↦ h ▸ h12 hψ) (htl χ)⟩
        · exact ⟨T₁, hT₁, fun χ hχ ↦
            (List.mem_cons.mp hχ).elim (fun h ↦ h ▸ hψ) (fun h ↦ h21 (htl χ h))⟩
    obtain ⟨T, hTC, hTsub⟩ := hfin l hl; exact hCF hTC l hTsub hder
  obtain ⟨M, hSM, hMmax⟩ := zorn_subset_nonempty F hchain S hS
  refine ⟨M, hSM, hMmax.prop, fun ψ ↦ ?_⟩
  by_contra hneither; push Not at hneither
  have hcon1 : ¬ SetConsistent Ax (insert ψ M) := fun hc ↦
    hneither.1 (hMmax.le_of_ge hc (Set.subset_insert ψ M) (Set.mem_insert ψ M))
  have hcon2 : ¬ SetConsistent Ax (insert ψ.neg M) := fun hc ↦
    hneither.2 (hMmax.le_of_ge hc (Set.subset_insert ψ.neg M) (Set.mem_insert ψ.neg M))
  simp only [setConsistent_iff, not_forall, not_not] at hcon1 hcon2
  obtain ⟨l₁, hl₁, hder₁⟩ := hcon1; obtain ⟨l₂, hl₂, hder₂⟩ := hcon2
  obtain ⟨l₁', hl₁', himp₁⟩ := exists_list_subset_and_derives_conjList_insert Ax l₁ hl₁
  obtain ⟨l₂', hl₂', himp₂⟩ := exists_list_subset_and_derives_conjList_insert Ax l₂ hl₂
  have ht1 : Derives Ax (.imp ((ψ.and (conjList l₁')).neg) (.imp (conjList l₁') ψ.neg)) :=
    Derives.taut (fun v hbot himp ↦ by
      simp only [PolyFormula.and_def, PolyFormula.neg_def, himp, hbot]
      cases v ψ <;> cases v (conjList l₁') <;> simp)
  have ht2 : Derives Ax (.imp ((ψ.neg.and (conjList l₂')).neg) (.imp (conjList l₂') ψ)) :=
    Derives.taut (fun v hbot himp ↦ by
      simp only [PolyFormula.and_def, PolyFormula.neg_def, himp, hbot]
      cases v ψ <;> cases v (conjList l₂') <;> simp)
  have happ1 := imp_trans (derives_conjList_subset Ax fun χ hχ ↦
    List.mem_append_left l₂' hχ) (Derives.mp ht1 (imp_trans himp₁ hder₁))
  have happ2 := imp_trans (derives_conjList_subset Ax fun χ hχ ↦
    List.mem_append_right l₁' hχ) (Derives.mp ht2 (imp_trans himp₂ hder₂))
  have ht3 : Derives Ax (.imp (.imp (conjList (l₁' ++ l₂')) ψ.neg)
      (.imp (.imp (conjList (l₁' ++ l₂')) ψ) (conjList (l₁' ++ l₂')).neg)) :=
    Derives.taut (fun v hbot himp ↦ by
      simp only [PolyFormula.neg_def, himp, hbot]
      cases v (conjList (l₁' ++ l₂')) <;> cases v ψ <;> simp)
  exact hMmax.prop (l₁' ++ l₂') (fun χ hχ ↦ (List.mem_append.mp hχ).elim (hl₁' χ) (hl₂' χ))
    (Derives.mp (Derives.mp ht3 happ1) happ2)

/-- Lindenbaum's lemma for single formulas: every `Ax`-consistent formula belongs to a maximal
`Ax`-consistent set. -/
theorem exists_mcs_of_consistent {Ax : Set (PolyFormula ι P)} {φ : PolyFormula ι P}
    (hφ : Consistent Ax φ) : ∃ M : Set (PolyFormula ι P), IsMCS Ax M ∧ φ ∈ M := by
  obtain ⟨M, hsub, hM⟩ := exists_mcs_of_setConsistent (setConsistent_singleton_of_consistent hφ)
  exact ⟨M, hM, hsub rfl⟩

/-- Type of maximal `Ax`-consistent sets of formulas. -/
def MCS (Ax : Set (PolyFormula ι P)) : Type _ := {M : Set (PolyFormula ι P) // IsMCS Ax M}

/-- Canonical accessibility relation on `MCS Ax`: `canonRel Ax i x y` holds iff every formula in
`y` has its `◇_i`-prefix in `x`. -/
def canonRel (Ax : Set (PolyFormula ι P)) (i : ι) (x y : MCS Ax) : Prop :=
  ∀ φ : PolyFormula ι P, φ ∈ y.1 → .dia i φ ∈ x.1
lemma canonRel_def (Ax : Set (PolyFormula ι P)) (i : ι) (x y : MCS Ax) :
    canonRel Ax i x y = ∀ φ : PolyFormula ι P, φ ∈ y.1 → .dia i φ ∈ x.1 := rfl
@[simp, grind =] theorem canonRel_iff {Ax : Set (PolyFormula ι P)} {i : ι} {x y : MCS Ax} :
    canonRel Ax i x y ↔ ∀ φ : PolyFormula ι P, φ ∈ y.1 → .dia i φ ∈ x.1 := Iff.rfl

/-- Canonical valuation on `MCS Ax`. -/
def canonVal (Ax : Set (PolyFormula ι P)) (p : P) : Set (MCS Ax) := {x : MCS Ax | .var p ∈ x.1}
lemma canonVal_def (Ax : Set (PolyFormula ι P)) (p : P) :
    canonVal Ax p = {x : MCS Ax | .var p ∈ x.1} := rfl
@[simp, grind =] theorem mem_canonVal_iff {Ax : Set (PolyFormula ι P)} {p : P} {x : MCS Ax} :
    x ∈ canonVal Ax p ↔ .var p ∈ x.1 := Iff.rfl

/-- Canonical existence lemma: if `.dia i φ ∈ x.1`, then there is a `canonRel Ax i`-successor `y`
containing `φ`. -/
theorem canon_exists_dia {Ax : Set (PolyFormula ι P)} {i : ι} {x : MCS Ax}
    {φ : PolyFormula ι P} (h : .dia i φ ∈ x.1) : ∃ y : MCS Ax, canonRel Ax i x y ∧ φ ∈ y.1 := by
  let S : Set (PolyFormula ι P) := insert φ {ψ | .box i ψ ∈ x.1}
  have hS : SetConsistent Ax S := by
    intro l hl hneg
    obtain ⟨l', hl', himp⟩ := exists_list_subset_and_derives_conjList_insert Ax l hl
    have ht1 : Derives Ax (.imp ((φ.and (conjList l')).neg) (.imp (conjList l') φ.neg)) :=
      Derives.taut (fun v hbot himp₀ ↦ by
        simp only [PolyFormula.and_def, PolyFormula.neg_def, himp₀, hbot]
        cases v φ <;> cases v (conjList l') <;> simp)
    have hbox_mem : .box i φ.neg ∈ x.1 := x.2.deductive_closed (fun χ hχ ↦ by
      obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hχ; exact hl' η hη)
      (derives_box_conjList_map i l' (Derives.mp ht1 (imp_trans himp hneg)))
    have hdnn : .dia i φ.neg.neg ∈ x.1 := x.2.mem_of_imp (and_left (Derives.dia_neg_neg i φ)) h
    rw [PolyFormula.box_def] at hbox_mem; exact x.2.not_mem_neg hdnn hbox_mem
  obtain ⟨M, hSM, hM⟩ := exists_mcs_of_setConsistent hS
  refine ⟨⟨M, hM⟩, fun ψ hψ ↦ ?_, hSM (Set.mem_insert φ _)⟩
  by_contra hdia
  have hbox : .box i ψ.neg ∈ x.1 := by
    rw [PolyFormula.box_def]
    exact x.2.mem_of_imp (modus_tollens (and_right (Derives.dia_neg_neg i ψ)))
      ((x.2.neg_mem_iff (.dia i ψ)).mpr hdia)
  exact hM.not_mem_neg hψ (hSM (Set.mem_insert_of_mem φ hbox))

/-- Canonical truth lemma: a formula is satisfied at `x : MCS Ax` in the canonical model iff it
belongs to `x.1`. -/
theorem canon_truth_lemma {Ax : Set (PolyFormula ι P)} (x : MCS Ax) (φ : PolyFormula ι P) :
    Satisfies (canonRel Ax) (canonVal Ax) x φ ↔ φ ∈ x.1 := by
  induction φ generalizing x with
  | var p => rfl
  | bot => simp [x.2.bot_not_mem]
  | imp ψ χ ih₁ ih₂ => simp [ih₁, ih₂, x.2.imp_iff]
  | dia i ψ ih =>
    simp only [satisfies_dia]
    exact ⟨fun ⟨y, hxy, hy⟩ ↦ hxy ψ ((ih y).mp hy),
      fun hdia ↦ let ⟨y, hxy, hy⟩ := canon_exists_dia hdia; ⟨y, hxy, (ih y).mpr hy⟩⟩

/-- Point-generated submodel of the canonical model `MCS Ax` generated from `x₀` along
accessibility relation `u`. -/
def GenWorld (Ax : Set (PolyFormula ι P)) (u : ι) (x₀ : MCS Ax) : Type _ :=
  {x : MCS Ax // canonRel Ax u x₀ x}

/-- Accessibility relation restricted to `GenWorld Ax u x₀`. -/
def genRel (Ax : Set (PolyFormula ι P)) (u : ι) (x₀ : MCS Ax) (i : ι)
    (x y : GenWorld Ax u x₀) : Prop := canonRel Ax i x.1 y.1
lemma genRel_def (Ax : Set (PolyFormula ι P)) (u : ι) (x₀ : MCS Ax) (i : ι)
    (x y : GenWorld Ax u x₀) : genRel Ax u x₀ i x y = canonRel Ax i x.1 y.1 := rfl
@[simp, grind =] theorem genRel_iff {Ax : Set (PolyFormula ι P)} {u : ι} {x₀ : MCS Ax} {i : ι}
    {x y : GenWorld Ax u x₀} : genRel Ax u x₀ i x y ↔ canonRel Ax i x.1 y.1 := Iff.rfl

/-- Valuation restricted to `GenWorld Ax u x₀`. -/
def genVal (Ax : Set (PolyFormula ι P)) (u : ι) (x₀ : MCS Ax) (p : P) :
    Set (GenWorld Ax u x₀) := {x | x.1 ∈ canonVal Ax p}
lemma genVal_def (Ax : Set (PolyFormula ι P)) (u : ι) (x₀ : MCS Ax) (p : P) :
    genVal Ax u x₀ p = {x | x.1 ∈ canonVal Ax p} := rfl
@[simp, grind =] theorem mem_genVal_iff {Ax : Set (PolyFormula ι P)} {u : ι} {x₀ : MCS Ax}
    {p : P} {x : GenWorld Ax u x₀} : x ∈ genVal Ax u x₀ p ↔ x.1 ∈ canonVal Ax p := Iff.rfl

/-- Satisfaction in a closed `GenWorld Ax u x₀` submodel agrees with satisfaction in `MCS Ax`. -/
theorem genRel_satisfies_iff {Ax : Set (PolyFormula ι P)} {u : ι} {x₀ : MCS Ax}
    (hclosed : ∀ i x y, canonRel Ax u x₀ x → canonRel Ax i x y → canonRel Ax u x₀ y)
    (x : GenWorld Ax u x₀) (ψ : PolyFormula ι P) :
    Satisfies (genRel Ax u x₀) (genVal Ax u x₀) x ψ ↔
      Satisfies (canonRel Ax) (canonVal Ax) x.1 ψ := by
  induction ψ generalizing x with
  | var p => rfl
  | bot => rfl
  | imp φ χ ih₁ ih₂ => simp [ih₁, ih₂]
  | dia i φ ih =>
    simp only [satisfies_dia, genRel_iff]
    exact ⟨fun ⟨y, hxy, hy⟩ ↦ ⟨y.1, hxy, (ih y).mp hy⟩,
      fun ⟨y, hxy, hy⟩ ↦ ⟨⟨y, hclosed i x.1 y x.2 hxy⟩, hxy,
        (ih ⟨y, hclosed i x.1 y x.2 hxy⟩).mpr hy⟩⟩

section CanonicalFrameProperties

private lemma mapMod_p0 {ι₁ ι₂ : Type*} (f : ι₁ → ι₂) :
    (p0 : PolyFormula ι₁ ℕ).mapMod f = p0 := rfl

/-- Reflexivity of `canonRel Ax i` from the axiom $p_0 \to \Diamond_i p_0 \in \mathrm{Ax}$. -/
theorem canonRel_refl_of_ax {Ax : Set (PolyFormula ι ℕ)} {i : ι}
    (hax : p0.imp (.dia i p0) ∈ Ax) (x : MCS Ax) : canonRel Ax i x x := fun ψ hψ ↦ by
  have hmem := x.2.mem_of_derives (Derives.subst_rule (fun _ ↦ ψ) (Derives.ax hax))
  simp only [p0_def, PolyFormula.subst_imp, PolyFormula.subst_var, PolyFormula.subst_dia] at hmem
  exact (x.2.imp_iff ψ (.dia i ψ)).mp hmem hψ

/-- Symmetry of `canonRel Ax i` from the axiom $p_0 \to \Box_i \Diamond_i p_0 \in \mathrm{Ax}$. -/
theorem canonRel_symm_of_ax {Ax : Set (PolyFormula ι ℕ)} {i : ι}
    (hax : p0.imp (.box i (.dia i p0)) ∈ Ax)
    {x y : MCS Ax} (hxy : canonRel Ax i x y) : canonRel Ax i y x := fun ψ hψ ↦ by
  by_contra hny
  have hmem := x.2.mem_of_derives (Derives.subst_rule (fun _ ↦ ψ) (Derives.ax hax))
  simp only [p0_def, PolyFormula.subst_imp, PolyFormula.subst_var, PolyFormula.subst_box,
    PolyFormula.subst_dia] at hmem
  have hbox : PolyFormula.box i (PolyFormula.dia i ψ) ∈ x.1 := (x.2.imp_iff ψ _).mp hmem hψ
  rw [PolyFormula.box_def] at hbox; exact x.2.not_mem_neg (hxy _ ((y.2.neg_mem_iff _).mpr hny)) hbox

/-- Inclusion `canonRel Ax i ≤ canonRel Ax j` from $\Diamond_i p_0 \to \Diamond_j p_0$. -/
theorem canonRel_le_of_ax {Ax : Set (PolyFormula ι ℕ)} {i j : ι}
    (hax : PolyFormula.imp (.dia i p0) (.dia j p0) ∈ Ax)
    {x y : MCS Ax} (hxy : canonRel Ax i x y) : canonRel Ax j x y := fun ψ hψ ↦ by
  have hmem := x.2.mem_of_derives (Derives.subst_rule (fun _ ↦ ψ) (Derives.ax hax))
  simp only [p0_def, PolyFormula.subst_imp, PolyFormula.subst_dia, PolyFormula.subst_var] at hmem
  exact (x.2.imp_iff (.dia i ψ) (.dia j ψ)).mp hmem (hxy ψ hψ)

/-- Composition inclusion `canonRel Ax i ∘ canonRel Ax j ⊆ canonRel Ax i` from
$\Diamond_i \Diamond_j p_0 \to \Diamond_i p_0$. -/
theorem canonRel_comp_le_of_ax {Ax : Set (PolyFormula ι ℕ)} {i j : ι}
    (hax : PolyFormula.imp (.dia i (.dia j p0)) (.dia i p0) ∈ Ax)
    {x y z : MCS Ax} (hxy : canonRel Ax i x y) (hyz : canonRel Ax j y z) :
    canonRel Ax i x z := fun ψ hψ ↦ by
  have hmem := x.2.mem_of_derives (Derives.subst_rule (fun _ ↦ ψ) (Derives.ax hax))
  simp only [p0_def, PolyFormula.subst_imp, PolyFormula.subst_dia, PolyFormula.subst_var] at hmem
  exact (x.2.imp_iff (.dia i (.dia j ψ)) (.dia i ψ)).mp hmem (hxy _ (hyz ψ hψ))

/-- Canonical frame properties inherited from an embedded copy of `MetrAx A`. -/
theorem canonRel_metrAx_props {A : Set ℝ} {Ax : Set (PolyFormula ι ℕ)}
    (f : AMod A → ι) (hf : (MetrAx A).image (PolyFormula.mapMod f) ⊆ Ax)
    (hApos : ∀ r ∈ A, 0 < r) :
    (∀ x : MCS Ax, canonRel Ax (f .univ) x x) ∧
    (∀ x y z : MCS Ax, canonRel Ax (f .univ) x y → canonRel Ax (f .univ) y z →
      canonRel Ax (f .univ) x z) ∧
    (∀ x y : MCS Ax, canonRel Ax (f .univ) x y → canonRel Ax (f .univ) y x) ∧
    (∀ (r : A) (x : MCS Ax), canonRel Ax (f (.dist r)) x x) ∧
    (∀ (r : A) (x y : MCS Ax), canonRel Ax (f (.dist r)) x y → canonRel Ax (f (.dist r)) y x) ∧
    (∀ (r : A) (x y : MCS Ax), canonRel Ax (f (.dist r)) x y → canonRel Ax (f .univ) x y) := by
  have hmem : ∀ {ψ}, ψ ∈ MetrAx A → ψ.mapMod f ∈ Ax := fun hψ ↦ hf (Set.mem_image_of_mem _ hψ)
  refine ⟨canonRel_refl_of_ax (by
      simpa only [PolyFormula.mapMod_imp, PolyFormula.mapMod_dia, mapMod_p0] using
        hmem (by rw [metrAx_def]; simp : p0.imp (.dia .univ p0) ∈ MetrAx A)),
    fun _ _ _ h1 h2 ↦ canonRel_comp_le_of_ax (by
      simpa only [PolyFormula.mapMod_imp, PolyFormula.mapMod_dia, mapMod_p0] using
        hmem (by rw [metrAx_def]; simp :
          PolyFormula.imp (.dia .univ (.dia .univ p0)) (.dia .univ p0) ∈ MetrAx A)) h1 h2,
    fun _ _ h ↦ canonRel_symm_of_ax (by
      simpa only [PolyFormula.mapMod_imp, PolyFormula.mapMod_box, PolyFormula.mapMod_dia,
        mapMod_p0] using
        hmem (by rw [metrAx_def]; simp : p0.imp (.box .univ (.dia .univ p0)) ∈ MetrAx A)) h,
    fun r ↦ canonRel_refl_of_ax (by
      simpa only [PolyFormula.diaList_nil, PolyFormula.mapMod_imp, PolyFormula.mapMod_dia,
        mapMod_p0] using hmem (show (PolyFormula.diaList ([] : List (AMod A)) p0).imp
          (.dia (.dist r) p0) ∈ MetrAx A by
          rw [metrAx_def]
          exact Or.inr ⟨r, Or.inr (Or.inr ⟨[], by simpa using (hApos r.1 r.2).le, rfl⟩)⟩)),
    fun r _ _ h ↦ canonRel_symm_of_ax (by
      simpa only [PolyFormula.mapMod_imp, PolyFormula.mapMod_box, PolyFormula.mapMod_dia,
        mapMod_p0] using hmem (show p0.imp (.box (.dist r) (.dia (.dist r) p0)) ∈ MetrAx A by
          rw [metrAx_def]; exact Or.inr ⟨r, Or.inr (Or.inl rfl)⟩)) h,
    fun r _ _ h ↦ canonRel_le_of_ax (by
      simpa only [PolyFormula.mapMod_imp, PolyFormula.mapMod_dia, mapMod_p0] using
        hmem (show PolyFormula.imp (.dia (.dist r) p0) (.dia .univ p0) ∈ MetrAx A by
          rw [metrAx_def]; exact Or.inr ⟨r, Or.inl rfl⟩)) h⟩

end CanonicalFrameProperties

end CanonicalModel

end MetricModalLogic
