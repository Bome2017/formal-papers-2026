module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams",
   arXiv:2603.09580v1, https://arxiv.org/abs/2603.09580v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09580.RewritesSpider

import Mathlib.Tactic.Ring

/-!
# Extended Clifford Rewrites, Spider Fusion, and Preservation of ZX-Flow

This module formalizes Section 4.1 (`sec:flow-preservation`) and Appendix D (`app:clifford-pres`)
of Aleks Kissinger and John van de Wetering, *"ZX-Flow: A Flexible Criterion for Deterministic
Computation with ZX-Diagrams"* (`arXiv:2603.09580`):

- **Figure 2 (`fig:Clifford-rules`)**: `ExtCliffordRule` (the eight extended Clifford ZX-calculus
  rules `(sp)`, `(cc)`, `(π)`, `(sc)`, `(h)`, `(id)`, `(s1)`, `(s2)` in arbitrary `PlugData`
  contexts), `CliffordStep`, and `CliffordEquiv`, together with exact semantic soundness
  (`ExtCliffordRule.eval_eq`, `CliffordEquiv.eval_eq`).
- **Theorem 4.8 (`thm:ext-clifford-zx-pres`)**: every rule of the extended Clifford ZX-calculus
  (and hence every `CliffordEquiv`) preserves `HasZXFlow` in both directions
  (`ZXDiagram.extCliffordRule_preserves_hasZXFlow`, `ZXDiagram.cliffordEquiv_preserves_hasZXFlow`).
  Full spider fusion (Theorem 4.9) is proved in `RewritesFusion.lean`.

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Section 4.1 (Figure 2, Theorems 4.8
  and 4.9) and Appendix D.
-/

public section

namespace Papers.arxiv_2603_09580

open InformationTheory.Coding Finset

universe u

namespace ZXDiagram

variable {n m p q : ℕ}

/-! ### 1. Phase arithmetic, `uliftN`, and abstract single-non-Clifford preservation -/

/-- Lift a node `ν : A.Node` to `(A.ulift).Node` with explicit target type. -/
@[expose] def uliftN {A : ZXDiagram.{0} p q} (ν : A.Node) : (A.ulift.{0, u}).Node := ⟨ν⟩

private theorem isCliffordPhase_add_iff_left {α β : ℝ} (hβ : IsCliffordPhase β) :
    IsCliffordPhase (α + β) ↔ IsCliffordPhase α := by
  rcases (isCliffordPhase_iff_exists β).mp hβ with ⟨b, rfl⟩
  constructor
  · intro h
    rcases (isCliffordPhase_iff_exists _).mp h with ⟨c, hc⟩
    refine (isCliffordPhase_iff_exists _).mpr ⟨c - b, ?_⟩
    push_cast
    linarith
  · intro h
    rcases (isCliffordPhase_iff_exists _).mp h with ⟨a, rfl⟩
    refine (isCliffordPhase_iff_exists _).mpr ⟨a + b, ?_⟩
    push_cast; ring

private theorem isCliffordPhase_add_iff_right {α β : ℝ} (hα : IsCliffordPhase α) :
    IsCliffordPhase (α + β) ↔ IsCliffordPhase β := by
  rw [add_comm]
  exact isCliffordPhase_add_iff_left hα

private theorem not_isOddHalfPiMultiple_of_not_clifford {φ : ℝ} (h : ¬ IsCliffordPhase φ) :
    ¬ IsOddHalfPiMultiple φ :=
  fun hodd ↦ h ((isCliffordPhase_iff φ).mpr (.inr hodd))

/-- Abstract `HasZXFlow` preservation across a `PlugData` replacement where `A` and `B` each have
a single non-Clifford spider (`a₀` and `b₀`) and a boundary-preserving semiweb transfer matching
`HasDefect` and `HasPiDefect` between `a₀` and `b₀` with zero defects on all other nodes of `B`. -/
private theorem PlugData.singleNonClifford_hasZXFlow_mp {D₁ D₂ : ZXDiagram.{u} n m}
    {C : ZXDiagram.{u} (n + q) (m + p)} {A B : ZXDiagram.{u} p q}
    (P₁ : PlugData D₁ C A) (P₂ : PlugData D₂ C B)
    (a₀ : A.Node) (hspA : A.IsSpider a₀) (hncA : ¬ IsCliffordPhase (A.phase a₀))
    (b₀ : B.Node) (hspB : B.IsSpider b₀) (hncB : ¬ IsCliffordPhase (B.phase b₀))
    (hotherA : ∀ ν : A.Node, ν ≠ a₀ → A.IsSpider ν → IsCliffordPhase (A.phase ν))
    (hotherB : ∀ ν : B.Node, ν ≠ b₀ → B.IsSpider ν → IsCliffordPhase (B.phase ν))
    (htrans : ∀ wA : PauliOp A.Wire, A.IsPauliSemiweb wA →
      (∀ ν : A.Node, ν ≠ a₀ → ¬ A.HasDefect wA ν) →
      ∃ wB : PauliOp B.Wire, B.IsPauliSemiweb wB ∧
        B.boundarySymplectic wB = A.boundarySymplectic wA ∧
        (B.HasDefect wB b₀ ↔ A.HasDefect wA a₀) ∧
        (B.HasPiDefect wB b₀ ↔ A.HasPiDefect wA a₀) ∧
        (∀ ν : B.Node, ν ≠ b₀ → ¬ B.HasDefect wB ν))
    (hflow : D₁.HasZXFlow) : D₂.HasZXFlow := by
  classical
  obtain ⟨F⟩ := (D₁.hasZXFlow_iff).mp hflow
  have hnc_inl_iff : ∀ νC : C.Node,
      D₁.IsNonCliffordSpider (P₁.nodeEquiv (.inl νC)) ↔
        D₂.IsNonCliffordSpider (P₂.nodeEquiv (.inl νC)) := fun νC ↦ by
    simp only [isNonCliffordSpider_iff, isSpider_iff, P₁.nodeType_inl, P₂.nodeType_inl,
      P₁.phase_inl, P₂.phase_inl]
  have hnc_a0 : D₁.IsNonCliffordSpider (P₁.nodeEquiv (.inr a₀)) := by
    rw [D₁.isNonCliffordSpider_iff, D₁.isSpider_iff, P₁.nodeType_inr, P₁.phase_inr]
    exact ⟨(A.isSpider_iff a₀).mp hspA, hncA⟩
  have hnc_b0 : D₂.IsNonCliffordSpider (P₂.nodeEquiv (.inr b₀)) := by
    rw [D₂.isNonCliffordSpider_iff, D₂.isSpider_iff, P₂.nodeType_inr, P₂.phase_inr]
    exact ⟨(B.isSpider_iff b₀).mp hspB, hncB⟩
  have hnc1_inr : ∀ νA : A.Node, D₁.IsNonCliffordSpider (P₁.nodeEquiv (.inr νA)) → νA = a₀ := by
    intro νA hnc
    by_contra hne
    rw [D₁.isNonCliffordSpider_iff, D₁.isSpider_iff, P₁.nodeType_inr, P₁.phase_inr] at hnc
    exact hnc.2 (hotherA νA hne ((A.isSpider_iff νA).mpr hnc.1))
  have hnc2_inr : ∀ νB : B.Node, D₂.IsNonCliffordSpider (P₂.nodeEquiv (.inr νB)) → νB = b₀ := by
    intro νB hnc
    by_contra hne
    rw [D₂.isNonCliffordSpider_iff, D₂.isSpider_iff, P₂.nodeType_inr, P₂.phase_inr] at hnc
    exact hnc.2 (hotherB νB hne ((B.isSpider_iff νB).mpr hnc.1))
  let mapBack : D₂.Node → D₁.Node := fun ν ↦
    match P₂.nodeEquiv.symm ν with
    | .inl νC => P₁.nodeEquiv (.inl νC)
    | .inr _ => P₁.nodeEquiv (.inr a₀)
  have hmapBack_inl : ∀ νC : C.Node,
      mapBack (P₂.nodeEquiv (.inl νC)) = P₁.nodeEquiv (.inl νC) := fun νC ↦ by
    simp [mapBack]
  have hmapBack_b0 : mapBack (P₂.nodeEquiv (.inr b₀)) = P₁.nodeEquiv (.inr a₀) := by
    simp [mapBack]
  have hmapBack_nc : ∀ ν : D₂.Node, D₂.IsNonCliffordSpider ν →
      D₁.IsNonCliffordSpider (mapBack ν) := by
    intro ν hnc
    rw [← P₂.nodeEquiv.apply_symm_apply ν] at hnc ⊢
    cases hz : P₂.nodeEquiv.symm ν with
    | inl νC =>
      rw [hz] at hnc
      rw [hmapBack_inl]
      exact (hnc_inl_iff νC).mpr hnc
    | inr νB =>
      rw [hz] at hnc
      have := hnc2_inr νB hnc; subst this
      rw [hmapBack_b0]; exact hnc_a0
  have hmapBack_inj : ∀ ν₁ ν₂ : D₂.Node,
      D₂.IsNonCliffordSpider ν₁ → D₂.IsNonCliffordSpider ν₂ →
      mapBack ν₁ = mapBack ν₂ → ν₁ = ν₂ := by
    intro ν₁ ν₂ h1 h2 heq
    rw [← P₂.nodeEquiv.apply_symm_apply ν₁] at h1 heq ⊢
    rw [← P₂.nodeEquiv.apply_symm_apply ν₂] at h2 heq ⊢
    cases hz1 : P₂.nodeEquiv.symm ν₁ with
    | inl νC1 =>
      rw [hz1] at heq
      cases hz2 : P₂.nodeEquiv.symm ν₂ with
      | inl νC2 =>
        rw [hz2, hmapBack_inl, hmapBack_inl] at heq
        have hEq := Sum.inl.inj (P₁.nodeEquiv.injective heq); subst hEq; rfl
      | inr νB2 =>
        rw [hz2] at h2 heq
        have hEq := hnc2_inr νB2 h2; subst hEq
        rw [hmapBack_inl, hmapBack_b0] at heq
        nomatch P₁.nodeEquiv.injective heq
    | inr νB1 =>
      rw [hz1] at h1 heq
      have hEq1 := hnc2_inr νB1 h1; subst hEq1
      cases hz2 : P₂.nodeEquiv.symm ν₂ with
      | inl νC2 =>
        rw [hz2, hmapBack_b0, hmapBack_inl] at heq
        nomatch P₁.nodeEquiv.injective heq
      | inr νB2 =>
        rw [hz2] at h2
        have hEq2 := hnc2_inr νB2 h2; subst hEq2; rfl
  have hlift : ∀ {w₁ : PauliOp D₁.Wire}, D₁.IsPauliSemiweb w₁ →
      (∀ ν, D₁.HasDefect w₁ ν → D₁.IsNonCliffordSpider ν) →
      ∃ w₂ : PauliOp D₂.Wire,
        D₂.IsPauliSemiweb w₂ ∧
        (∀ i, w₂.symplecticVec (D₂.inputs i) = w₁.symplecticVec (D₁.inputs i)) ∧
        (∀ ν : D₂.Node, D₂.HasDefect w₂ ν →
          D₂.IsNonCliffordSpider ν ∧ D₁.HasDefect w₁ (mapBack ν)) ∧
        (∀ ν : D₂.Node, D₂.IsNonCliffordSpider ν →
          (D₂.HasPiDefect w₂ ν ↔ D₁.HasPiDefect w₁ (mapBack ν))) := by
    intro w₁ hsw₁ hdef₁
    have hswA : A.IsPauliSemiweb (P₁.pullbackA w₁) := ((P₁.isPauliSemiweb_iff w₁).mp hsw₁).2
    have hnoOtherA : ∀ νA : A.Node, νA ≠ a₀ → ¬ A.HasDefect (P₁.pullbackA w₁) νA := by
      intro νA hne hd
      have hd1 := (P₁.hasDefect_inr_iff hsw₁ νA).mpr hd
      exact hne (hnc1_inr νA (hdef₁ _ hd1))
    obtain ⟨wB, hswB, hbd, hdefB, hpiB, hnoOtherB⟩ := htrans (P₁.pullbackA w₁) hswA hnoOtherA
    obtain ⟨w₂, hsw₂, _, hI, _, hDC, hPiC, hDB, hPiB⟩ :=
      P₁.transfer_semiweb_of_sub P₂ hsw₁ hswB hbd
    refine ⟨w₂, hsw₂, hI, fun ν hd2 ↦ ?_, fun ν hnc2 ↦ ?_⟩
    · rw [← P₂.nodeEquiv.apply_symm_apply ν] at hd2 ⊢
      cases hz : P₂.nodeEquiv.symm ν with
      | inl νC =>
        rw [hz] at hd2
        have hd1 := (hDC νC).mp hd2
        rw [hmapBack_inl]
        exact ⟨(hnc_inl_iff νC).mp (hdef₁ _ hd1), hd1⟩
      | inr νB =>
        rw [hz] at hd2
        have hdB := (hDB νB).mp hd2
        have hEq : νB = b₀ := by
          by_contra hne; exact hnoOtherB νB hne hdB
        subst hEq
        rw [hmapBack_b0]
        exact ⟨hnc_b0, (P₁.hasDefect_inr_iff hsw₁ a₀).mpr (hdefB.mp hdB)⟩
    · rw [← P₂.nodeEquiv.apply_symm_apply ν] at hnc2 ⊢
      cases hz : P₂.nodeEquiv.symm ν with
      | inl νC =>
        rw [hz] at hnc2
        have hspC : C.IsSpider νC := by
          rw [C.isSpider_iff]
          have := ((D₂.isNonCliffordSpider_iff _).mp hnc2).1
          rwa [D₂.isSpider_iff, P₂.nodeType_inl] at this
        rw [hmapBack_inl]
        exact hPiC νC hspC
      | inr νB =>
        rw [hz] at hnc2
        have hEq := hnc2_inr νB hnc2; subst νB
        rw [hmapBack_b0, hPiB b₀ hspB, hpiB, P₁.hasPiDefect_inr_iff hsw₁ hspA]
  choose lZ' hlZ' using fun i ↦ hlift (F.lZ_semiweb i) (F.lZ_defects i)
  choose lX' hlX' using fun i ↦ hlift (F.lX_semiweb i) (F.lX_defects i)
  have hflow_ex : ∀ ν : D₂.Node, ∃ w₂ : PauliOp D₂.Wire,
      D₂.IsNonCliffordSpider ν →
        D₂.IsPauliSemiweb w₂ ∧
        D₂.noInputSupport w₂ ∧
        D₂.HasPiDefect w₂ ν ∧
        ∀ ν', D₂.HasDefect w₂ ν' → D₂.IsNonCliffordSpider ν' ∧ F.le (mapBack ν) (mapBack ν') := by
    intro ν
    by_cases hnc : D₂.IsNonCliffordSpider ν
    · have hnc1 := hmapBack_nc ν hnc
      obtain ⟨w₂, hsw₂, hI, hD, hPi⟩ :=
        hlift (F.flow_semiweb _ hnc1) (fun ν' hd ↦ (F.flow_defects _ hnc1 ν' hd).1)
      refine ⟨w₂, fun _ ↦ ⟨hsw₂, ?_, (hPi ν hnc).mpr (F.flow_piDefect _ hnc1), fun ν' hd2 ↦ ?_⟩⟩
      · rw [D₂.noInputSupport_iff]; intro i
        rw [hI i]; exact (D₁.noInputSupport_iff _).mp (F.flow_noInput _ hnc1) i
      · obtain ⟨hnc', hd1⟩ := hD ν' hd2
        exact ⟨hnc', (F.flow_defects _ hnc1 _ hd1).2⟩
    · exact ⟨1, fun h ↦ (hnc h).elim⟩
  choose flow' hflow' using hflow_ex
  rw [D₂.hasZXFlow_iff]
  exact ⟨{
    le := fun a b ↦ F.le (mapBack a) (mapBack b)
    le_refl := fun ν hnc ↦ F.le_refl _ (hmapBack_nc ν hnc)
    le_trans := fun a b c ha hb hc ↦
      F.le_trans _ _ _ (hmapBack_nc a ha) (hmapBack_nc b hb) (hmapBack_nc c hc)
    le_antisymm := fun a b ha hb h1 h2 ↦
      hmapBack_inj a b ha hb (F.le_antisymm _ _ (hmapBack_nc a ha) (hmapBack_nc b hb) h1 h2)
    lZ := lZ'
    lX := lX'
    flow := flow'
    lZ_semiweb := fun i ↦ (hlZ' i).1
    lZ_input := fun i ↦ (D₂.isInputZ_iff i _).mpr fun i' ↦ by
      rw [(hlZ' i).2.1 i']; exact (D₁.isInputZ_iff i _).mp (F.lZ_input i) i'
    lZ_defects := fun i ν hd ↦ ((hlZ' i).2.2.1 ν hd).1
    lX_semiweb := fun i ↦ (hlX' i).1
    lX_input := fun i ↦ (D₂.isInputX_iff i _).mpr fun i' ↦ by
      rw [(hlX' i).2.1 i']; exact (D₁.isInputX_iff i _).mp (F.lX_input i) i'
    lX_defects := fun i ν hd ↦ ((hlX' i).2.2.1 ν hd).1
    flow_semiweb := fun ν hnc ↦ (hflow' ν hnc).1
    flow_noInput := fun ν hnc ↦ (hflow' ν hnc).2.1
    flow_piDefect := fun ν hnc ↦ (hflow' ν hnc).2.2.1
    flow_defects := fun ν hnc ν' hd ↦ (hflow' ν hnc).2.2.2 ν' hd
  }⟩

/-! ### 2. Local preservation proofs for `(cc)`, `(π)`, `(s2)`, and `(sp)` (Theorem 4.8) -/

private theorem cc_preserves_hasZXFlow {D₁ D₂ : ZXDiagram.{u} n m}
    {C : ZXDiagram.{u} (n + q) (m + p)} (col : SpiderColor) (α : ℝ)
    (P₁ : PlugData D₁ C (hSurroundedSpiderDiagram col p q α).ulift)
    (P₂ : PlugData D₂ C (spiderDiagram col.flip p q α).ulift) :
    D₁.HasZXFlow ↔ D₂.HasZXFlow := by
  let A := hSurroundedSpiderDiagram col p q α
  let B := spiderDiagram col.flip p q α
  by_cases hcl : IsCliffordPhase α
  · have hCA : A.IsClifford := by
      rw [A.isClifford_iff]; intro ν hsp
      cases ν with
      | inl _ => exact hcl
      | inr _ => rcases (A.isSpider_iff _).mp hsp with h | h <;> cases h
    have hCB : B.IsClifford := (isClifford_spiderDiagram_iff col.flip p q α).mpr hcl
    have hbdEq : A.boundaryWebSubspace = B.boundaryWebSubspace := by
      ext v
      simp only [mem_boundaryWebSubspace_iff]
      constructor
      · rintro ⟨w₁, hweb₁, rfl⟩
        obtain ⟨w₂, hsw₂, hbd, hdef, _⟩ := cc_semiweb_lr col p q α hweb₁.isPauliSemiweb
        refine ⟨w₂, (B.isPauliWeb_iff_semiweb_and_no_defects w₂).mpr ⟨hsw₂, fun ν ↦ ?_⟩, hbd⟩
        have hν : ν = (() : B.Node) := Subsingleton.elim (α := Unit) ν ()
        subst hν
        rw [hdef]
        exact ((A.isPauliWeb_iff_semiweb_and_no_defects w₁).mp hweb₁).2 (.inl ())
      · rintro ⟨w₂, hweb₂, rfl⟩
        obtain ⟨w₁, hsw₁, hbd, hdef, _, hnoH⟩ := cc_semiweb_rl col p q α hweb₂.isPauliSemiweb
        refine ⟨w₁, (A.isPauliWeb_iff_semiweb_and_no_defects w₁).mpr ⟨hsw₁, fun ν ↦ ?_⟩, hbd⟩
        cases ν with
        | inl u =>
          have hu : u = () := Subsingleton.elim u (); subst hu
          rw [hdef]
          exact ((B.isPauliWeb_iff_semiweb_and_no_defects w₂).mp hweb₂).2 ()
        | inr b => exact hnoH b
    have hCAu : (A.ulift.{0, u}).IsClifford := (isClifford_ulift_iff A).mpr hCA
    have hCBu : (B.ulift.{0, u}).IsClifford := (isClifford_ulift_iff B).mpr hCB
    have hbdU : (A.ulift.{0, u}).boundaryWebSubspace = (B.ulift.{0, u}).boundaryWebSubspace := by
      rw [boundaryWebSubspace_ulift, boundaryWebSubspace_ulift, hbdEq]
    exact ⟨P₁.cliffordReplace_hasZXFlow_mp P₂ hCAu hCBu hbdU.le,
      P₂.cliffordReplace_hasZXFlow_mp P₁ hCBu hCAu hbdU.symm.le⟩
  · let a₀ : A.Node := .inl ()
    let b₀ : B.Node := ()
    have hspA : A.IsSpider a₀ :=
      (A.isSpider_iff a₀).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
    have hspB : B.IsSpider b₀ :=
      (B.isSpider_iff b₀).mpr (by cases col <;> [exact .inr rfl; exact .inl rfl])
    have hspAu : (A.ulift.{0, u}).IsSpider (uliftN a₀) :=
      ((A.ulift.{0, u}).isSpider_iff _).mpr ((A.isSpider_iff a₀).mp hspA)
    have hspBu : (B.ulift.{0, u}).IsSpider (uliftN b₀) :=
      ((B.ulift.{0, u}).isSpider_iff _).mpr ((B.isSpider_iff b₀).mp hspB)
    have hotherAu : ∀ ν : (A.ulift.{0, u}).Node, ν ≠ uliftN a₀ → (A.ulift.{0, u}).IsSpider ν →
        IsCliffordPhase ((A.ulift.{0, u}).phase ν) := by
      rintro ⟨ν⟩ hne hsp
      cases ν with
      | inl u =>
        have hu : u = () := Subsingleton.elim (α := Unit) u (); subst hu; exact (hne rfl).elim
      | inr _ =>
        rcases ((A.ulift.{0, u}).isSpider_iff _).mp hsp with h | h <;> cases h
    have hotherBu : ∀ ν : (B.ulift.{0, u}).Node, ν ≠ uliftN b₀ → (B.ulift.{0, u}).IsSpider ν →
        IsCliffordPhase ((B.ulift.{0, u}).phase ν) := by
      rintro ⟨u⟩ hne _
      have hu : u = b₀ := Subsingleton.elim (α := Unit) u b₀; subst hu; exact (hne rfl).elim
    constructor
    · refine P₁.singleNonClifford_hasZXFlow_mp P₂ (uliftN a₀) hspAu hcl (uliftN b₀) hspBu hcl
        hotherAu hotherBu fun wAu hswAu _ ↦ ?_
      have hswA := ulift_isPauliSemiweb_pullback.{u} hswAu
      obtain ⟨wB, hswB, hbd, hdef, hpi⟩ := cc_semiweb_lr col p q α hswA
      refine ⟨pushforwardUlift.{u} wB, ulift_isPauliSemiweb_pushforward.{u} hswB, ?_, ?_, ?_,
        fun ⟨u⟩ hne ↦ ?_⟩
      · rw [boundarySymplectic_pushforwardUlift, hbd, boundarySymplectic_pullbackUlift]
      · exact (ulift_hasDefect_pushforward.{u} hswB b₀).trans
          (hdef.trans (ulift_hasDefect_pullback.{u} hswAu a₀))
      · exact (ulift_hasPiDefect_pushforward.{u} hswB hspB).trans
          (hpi.trans (ulift_hasPiDefect_pullback.{u} hswAu hspA))
      · have hu : u = b₀ := Subsingleton.elim (α := Unit) u b₀; subst hu; exact (hne rfl).elim
    · refine P₂.singleNonClifford_hasZXFlow_mp P₁ (uliftN b₀) hspBu hcl (uliftN a₀) hspAu hcl
        hotherBu hotherAu fun wBu hswBu _ ↦ ?_
      have hswB := ulift_isPauliSemiweb_pullback.{u} hswBu
      obtain ⟨wA, hswA, hbd, hdef, hpi, hnoH⟩ := cc_semiweb_rl col p q α hswB
      refine ⟨pushforwardUlift.{u} wA, ulift_isPauliSemiweb_pushforward.{u} hswA, ?_, ?_, ?_,
        fun ⟨ν⟩ hne ↦ ?_⟩
      · rw [boundarySymplectic_pushforwardUlift, hbd, boundarySymplectic_pullbackUlift]
      · exact (ulift_hasDefect_pushforward.{u} hswA a₀).trans
          (hdef.trans (ulift_hasDefect_pullback.{u} hswBu b₀))
      · exact (ulift_hasPiDefect_pushforward.{u} hswA hspA).trans
          (hpi.trans (ulift_hasPiDefect_pullback.{u} hswBu hspB))
      · cases ν with
        | inl u =>
          have hu : u = () := Subsingleton.elim (α := Unit) u (); subst hu; exact (hne rfl).elim
        | inr b =>
          exact fun hd ↦ hnoH b ((ulift_hasDefect_pushforward.{u} hswA (.inr b : A.Node)).mp hd)

private theorem piComm_preserves_hasZXFlow {D₁ D₂ : ZXDiagram.{u} n m}
    {C : ZXDiagram.{u} (n + q) (m + p)} (col : SpiderColor) (b₀ : Fin p ⊕ Fin q) (α : ℝ)
    (P₁ : PlugData D₁ C (piCommLhs col p q b₀ α).ulift)
    (P₂ : PlugData D₂ C (piCommRhs col p q b₀ α).ulift) :
    D₁.HasZXFlow ↔ D₂.HasZXFlow := by
  let A := piCommLhs col p q b₀ α
  let B := piCommRhs col p q b₀ α
  have hpiCl : IsCliffordPhase Real.pi := (isCliffordPhase_iff _).mpr (.inl isPiMultiple_pi)
  by_cases hcl : IsCliffordPhase α
  · have hCA : A.IsClifford := by
      rw [A.isClifford_iff]; intro ν _; cases ν with | false => exact hcl | true => exact hpiCl
    have hCB : B.IsClifford := by
      rw [B.isClifford_iff]; intro ν _
      cases ν with
      | inl _ => exact (isCliffordPhase_neg_iff α).mpr hcl
      | inr _ => exact hpiCl
    have hbdEq : A.boundaryWebSubspace = B.boundaryWebSubspace := by
      ext v
      simp only [mem_boundaryWebSubspace_iff]
      constructor
      · rintro ⟨w₁, hweb₁, rfl⟩
        have hnoT := ((A.isPauliWeb_iff_semiweb_and_no_defects w₁).mp hweb₁).2 true
        obtain ⟨w₂, hsw₂, hbd, hdef, _, hnoR⟩ :=
          piComm_semiweb_lr col p q b₀ α hweb₁.isPauliSemiweb hnoT
        refine ⟨w₂, (B.isPauliWeb_iff_semiweb_and_no_defects w₂).mpr ⟨hsw₂, fun ν ↦ ?_⟩, hbd⟩
        cases ν with
        | inl u =>
          have hu : u = () := Subsingleton.elim u (); subst hu
          rw [hdef]
          exact ((A.isPauliWeb_iff_semiweb_and_no_defects w₁).mp hweb₁).2 false
        | inr b => exact hnoR b
      · rintro ⟨w₂, hweb₂, rfl⟩
        have hnoR : ∀ b : {b : Fin p ⊕ Fin q // b ≠ b₀}, ¬ B.HasDefect w₂ (.inr b) := fun b ↦
          ((B.isPauliWeb_iff_semiweb_and_no_defects w₂).mp hweb₂).2 (.inr b)
        obtain ⟨w₁, hsw₁, hbd, hdef, _, hnoT⟩ :=
          piComm_semiweb_rl col p q b₀ α hweb₂.isPauliSemiweb hnoR
        refine ⟨w₁, (A.isPauliWeb_iff_semiweb_and_no_defects w₁).mpr ⟨hsw₁, fun ν ↦ ?_⟩, hbd⟩
        cases ν with
        | false =>
          rw [hdef]
          exact ((B.isPauliWeb_iff_semiweb_and_no_defects w₂).mp hweb₂).2 (.inl ())
        | true => exact hnoT
    have hCAu : (A.ulift.{0, u}).IsClifford := (isClifford_ulift_iff A).mpr hCA
    have hCBu : (B.ulift.{0, u}).IsClifford := (isClifford_ulift_iff B).mpr hCB
    have hbdU : (A.ulift.{0, u}).boundaryWebSubspace = (B.ulift.{0, u}).boundaryWebSubspace := by
      rw [boundaryWebSubspace_ulift, boundaryWebSubspace_ulift, hbdEq]
    exact ⟨P₁.cliffordReplace_hasZXFlow_mp P₂ hCAu hCBu hbdU.le,
      P₂.cliffordReplace_hasZXFlow_mp P₁ hCBu hCAu hbdU.symm.le⟩
  · let a₀ : A.Node := false
    let b₀N : B.Node := .inl ()
    have hncNeg : ¬ IsCliffordPhase (-α) := fun h ↦ hcl ((isCliffordPhase_neg_iff α).mp h)
    have hspA : A.IsSpider a₀ :=
      (A.isSpider_iff a₀).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
    have hspB : B.IsSpider b₀N :=
      (B.isSpider_iff b₀N).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
    have hspAu : (A.ulift.{0, u}).IsSpider (uliftN a₀) :=
      ((A.ulift.{0, u}).isSpider_iff _).mpr ((A.isSpider_iff a₀).mp hspA)
    have hspBu : (B.ulift.{0, u}).IsSpider (uliftN b₀N) :=
      ((B.ulift.{0, u}).isSpider_iff _).mpr ((B.isSpider_iff b₀N).mp hspB)
    have hotherAu : ∀ ν : (A.ulift.{0, u}).Node, ν ≠ uliftN a₀ → (A.ulift.{0, u}).IsSpider ν →
        IsCliffordPhase ((A.ulift.{0, u}).phase ν) := by
      rintro ⟨ν⟩ hne _
      cases ν with
      | false => exact (hne rfl).elim
      | true => exact hpiCl
    have hotherBu : ∀ ν : (B.ulift.{0, u}).Node, ν ≠ uliftN b₀N → (B.ulift.{0, u}).IsSpider ν →
        IsCliffordPhase ((B.ulift.{0, u}).phase ν) := by
      rintro ⟨ν⟩ hne _
      cases ν with
      | inl u =>
        have hu : u = () := Subsingleton.elim (α := Unit) u (); subst hu; exact (hne rfl).elim
      | inr _ => exact hpiCl
    constructor
    · refine P₁.singleNonClifford_hasZXFlow_mp P₂ (uliftN a₀) hspAu hcl (uliftN b₀N) hspBu hncNeg
        hotherAu hotherBu fun wAu hswAu hnoA ↦ ?_
      have hswA := ulift_isPauliSemiweb_pullback.{u} hswAu
      have hnoT : ¬ A.HasDefect (pullbackUlift.{u} wAu) true := fun hd ↦
        hnoA (uliftN (true : A.Node)) (fun h ↦ Bool.false_ne_true (congrArg ULift.down h).symm)
          ((ulift_hasDefect_pullback.{u} hswAu (true : A.Node)).mp hd)
      obtain ⟨wB, hswB, hbd, hdef, hpi, hnoR⟩ := piComm_semiweb_lr col p q b₀ α hswA hnoT
      refine ⟨pushforwardUlift.{u} wB, ulift_isPauliSemiweb_pushforward.{u} hswB, ?_, ?_, ?_,
        fun ⟨ν⟩ hne ↦ ?_⟩
      · rw [boundarySymplectic_pushforwardUlift, hbd, boundarySymplectic_pullbackUlift]
      · exact (ulift_hasDefect_pushforward.{u} hswB b₀N).trans
          (hdef.trans (ulift_hasDefect_pullback.{u} hswAu a₀))
      · exact (ulift_hasPiDefect_pushforward.{u} hswB hspB).trans
          (hpi.trans (ulift_hasPiDefect_pullback.{u} hswAu hspA))
      · cases ν with
        | inl u =>
          have hu : u = () := Subsingleton.elim (α := Unit) u (); subst hu; exact (hne rfl).elim
        | inr b =>
          exact fun hd ↦ hnoR b ((ulift_hasDefect_pushforward.{u} hswB (.inr b : B.Node)).mp hd)
    · refine P₂.singleNonClifford_hasZXFlow_mp P₁ (uliftN b₀N) hspBu hncNeg (uliftN a₀) hspAu hcl
        hotherBu hotherAu fun wBu hswBu hnoB ↦ ?_
      have hswB := ulift_isPauliSemiweb_pullback.{u} hswBu
      have hnoR : ∀ b : {b : Fin p ⊕ Fin q // b ≠ b₀},
          ¬ B.HasDefect (pullbackUlift.{u} wBu) (.inr b) := fun b hd ↦
        hnoB (uliftN (.inr b : B.Node)) (fun h ↦ Sum.inr_ne_inl (congrArg ULift.down h))
          ((ulift_hasDefect_pullback.{u} hswBu (.inr b : B.Node)).mp hd)
      obtain ⟨wA, hswA, hbd, hdef, hpi, hnoT⟩ := piComm_semiweb_rl col p q b₀ α hswB hnoR
      refine ⟨pushforwardUlift.{u} wA, ulift_isPauliSemiweb_pushforward.{u} hswA, ?_, ?_, ?_,
        fun ⟨ν⟩ hne ↦ ?_⟩
      · rw [boundarySymplectic_pushforwardUlift, hbd, boundarySymplectic_pullbackUlift]
      · exact (ulift_hasDefect_pushforward.{u} hswA a₀).trans
          (hdef.trans (ulift_hasDefect_pullback.{u} hswBu b₀N))
      · exact (ulift_hasPiDefect_pushforward.{u} hswA hspA).trans
          (hpi.trans (ulift_hasPiDefect_pullback.{u} hswBu hspB))
      · cases ν with
        | false => exact (hne rfl).elim
        | true =>
          exact fun hd ↦ hnoT ((ulift_hasDefect_pushforward.{u} hswA (true : A.Node)).mp hd)

private theorem s2_preserves_hasZXFlow {D₁ D₂ : ZXDiagram.{u} n m}
    {C : ZXDiagram.{u} (n + 0) (m + 0)} (col : SpiderColor) (α : ℝ)
    (P₁ : PlugData D₁ C (s2Lhs col α).ulift)
    (P₂ : PlugData D₂ C (emptyDiagram (Real.sqrt 2 : ℂ)).ulift) :
    D₁.HasZXFlow ↔ D₂.HasZXFlow := by
  let A := s2Lhs col α
  let B := emptyDiagram (Real.sqrt 2 : ℂ)
  have hCB : B.IsClifford := isClifford_emptyDiagram _
  have hCBu : (B.ulift.{0, u}).IsClifford := (isClifford_ulift_iff B).mpr hCB
  by_cases hcl : IsCliffordPhase α
  · have hCA : A.IsClifford := by
      rw [A.isClifford_iff]; intro ν _
      cases ν with | false => exact hcl | true => exact isCliffordPhase_zero
    have hCAu : (A.ulift.{0, u}).IsClifford := (isClifford_ulift_iff A).mpr hCA
    have hev : (A.ulift.{0, u}).eval = (B.ulift.{0, u}).eval := by
      rw [eval_ulift, eval_ulift]; exact eval_s2Lhs col α
    have hne : (A.ulift.{0, u}).eval ≠ 0 := by
      rw [hev, eval_ulift]; exact eval_emptyDiagram_ne_zero sqrt_two_ne_zero
    exact P₁.cliffordReplace_hasZXFlow_of_eval_ne_zero P₂ hCAu hCBu hev hne
  · have hnc_inl_iff : ∀ νC : C.Node,
        D₁.IsNonCliffordSpider (P₁.nodeEquiv (.inl νC)) ↔
          D₂.IsNonCliffordSpider (P₂.nodeEquiv (.inl νC)) := fun νC ↦ by
      simp only [isNonCliffordSpider_iff, isSpider_iff, P₁.nodeType_inl, P₂.nodeType_inl,
        P₁.phase_inl, P₂.phase_inl]
    have hbdEmpty : ∀ (X Y : ZXDiagram.{u} 0 0) (wX : PauliOp X.Wire) (wY : PauliOp Y.Wire),
        Y.boundarySymplectic wY = X.boundarySymplectic wX := by
      intro X Y wX wY; funext s; cases s with | inl i => exact i.elim0 | inr j => exact j.elim0
    constructor
    · intro hflow
      obtain ⟨F⟩ := (D₁.hasZXFlow_iff).mp hflow
      have hlift : ∀ {w₁ : PauliOp D₁.Wire}, D₁.IsPauliSemiweb w₁ →
          ∃ w₂ : PauliOp D₂.Wire,
            D₂.IsPauliSemiweb w₂ ∧
            (∀ i, w₂.symplecticVec (D₂.inputs i) = w₁.symplecticVec (D₁.inputs i)) ∧
            (∀ νC : C.Node, D₂.HasDefect w₂ (P₂.nodeEquiv (.inl νC)) ↔
              D₁.HasDefect w₁ (P₁.nodeEquiv (.inl νC))) ∧
            (∀ νC : C.Node, C.IsSpider νC →
              (D₂.HasPiDefect w₂ (P₂.nodeEquiv (.inl νC)) ↔
                D₁.HasPiDefect w₁ (P₁.nodeEquiv (.inl νC)))) := by
        intro w₁ hsw₁
        obtain ⟨w₂, hsw₂, _, hI, _, hDC, hPiC, _, _⟩ :=
          P₁.transfer_semiweb_of_sub P₂ hsw₁ (B.ulift.{0, u}).isPauliSemiweb_one
            (hbdEmpty _ _ _ _)
        exact ⟨w₂, hsw₂, hI, hDC, hPiC⟩
      have hnc2 : ∀ ν : D₂.Node, D₂.IsNonCliffordSpider ν →
          ∃ νC : C.Node, P₂.nodeEquiv (.inl νC) = ν ∧ C.IsSpider νC := by
        intro ν hnc
        rw [← P₂.nodeEquiv.apply_symm_apply ν] at hnc ⊢
        cases hz : P₂.nodeEquiv.symm ν with
        | inr νB => exact νB.down.elim
        | inl νC =>
          rw [hz] at hnc
          refine ⟨νC, rfl, ?_⟩
          rw [C.isSpider_iff]
          have := ((D₂.isNonCliffordSpider_iff _).mp hnc).1
          rwa [D₂.isSpider_iff, P₂.nodeType_inl] at this
      choose lZ' hlZ' using fun i ↦ hlift (F.lZ_semiweb i)
      choose lX' hlX' using fun i ↦ hlift (F.lX_semiweb i)
      have hflow_ex : ∀ ν : D₂.Node, ∃ w₂ : PauliOp D₂.Wire,
          D₂.IsNonCliffordSpider ν →
            D₂.IsPauliSemiweb w₂ ∧
            D₂.noInputSupport w₂ ∧
            D₂.HasPiDefect w₂ ν ∧
            ∀ ν', D₂.HasDefect w₂ ν' →
              D₂.IsNonCliffordSpider ν' ∧
                ∃ νC νC', P₂.nodeEquiv (.inl νC) = ν ∧ P₂.nodeEquiv (.inl νC') = ν' ∧
                  F.le (P₁.nodeEquiv (.inl νC)) (P₁.nodeEquiv (.inl νC')) := by
        intro ν
        by_cases hnc : D₂.IsNonCliffordSpider ν
        · obtain ⟨νC, hEq, hspC⟩ := hnc2 ν hnc
          have hnc1 : D₁.IsNonCliffordSpider (P₁.nodeEquiv (.inl νC)) :=
            (hnc_inl_iff νC).mpr (hEq.symm ▸ hnc)
          obtain ⟨w₂, hsw₂, hI, hDC, hPiC⟩ := hlift (F.flow_semiweb _ hnc1)
          refine ⟨w₂, fun _ ↦ ⟨hsw₂, ?_, ?_, ?_⟩⟩
          · rw [D₂.noInputSupport_iff]; intro i
            rw [hI i]; exact (D₁.noInputSupport_iff _).mp (F.flow_noInput _ hnc1) i
          · rw [← hEq, hPiC νC hspC]; exact F.flow_piDefect _ hnc1
          · intro ν' hd'
            rw [← P₂.nodeEquiv.apply_symm_apply ν'] at hd' ⊢
            cases hz : P₂.nodeEquiv.symm ν' with
            | inr νB => exact νB.down.elim
            | inl νC' =>
              rw [hz] at hd'
              obtain ⟨hnc1', hle⟩ := F.flow_defects _ hnc1 _ ((hDC νC').mp hd')
              exact ⟨(hnc_inl_iff νC').mp hnc1', νC, νC', hEq, rfl, hle⟩
        · exact ⟨1, fun h ↦ (hnc h).elim⟩
      choose flow' hflow' using hflow_ex
      rw [D₂.hasZXFlow_iff]
      refine ⟨{
        le := fun a b ↦ ∃ νa νb : C.Node, P₂.nodeEquiv (.inl νa) = a ∧ P₂.nodeEquiv (.inl νb) = b ∧
          F.le (P₁.nodeEquiv (.inl νa)) (P₁.nodeEquiv (.inl νb))
        le_refl := fun ν hnc ↦ by
          obtain ⟨νC, hEq, _⟩ := hnc2 ν hnc
          exact ⟨νC, νC, hEq, hEq, F.le_refl _ ((hnc_inl_iff νC).mpr (hEq.symm ▸ hnc))⟩
        le_trans := fun a b d ha hb hd ⟨νa, νb, ha', hb', h1⟩ ⟨νb', νd, hb'', hd', h2⟩ ↦ by
          have hbb : νb = νb' := Sum.inl.inj (P₂.nodeEquiv.injective (hb'.trans hb''.symm))
          subst hbb
          exact ⟨νa, νd, ha', hd', F.le_trans _ _ _
            ((hnc_inl_iff νa).mpr (ha'.symm ▸ ha))
            ((hnc_inl_iff νb).mpr (hb'.symm ▸ hb))
            ((hnc_inl_iff νd).mpr (hd'.symm ▸ hd)) h1 h2⟩
        le_antisymm := fun a b ha hb ⟨νa, νb, ha', hb', h1⟩ ⟨νb', νa', hb'', ha'', h2⟩ ↦ by
          have hbb : νb = νb' := Sum.inl.inj (P₂.nodeEquiv.injective (hb'.trans hb''.symm))
          have haa : νa = νa' := Sum.inl.inj (P₂.nodeEquiv.injective (ha'.trans ha''.symm))
          subst hbb; subst haa
          have hEq := F.le_antisymm _ _
            ((hnc_inl_iff νa).mpr (ha'.symm ▸ ha))
            ((hnc_inl_iff νb).mpr (hb'.symm ▸ hb)) h1 h2
          have hνEq : νa = νb := Sum.inl.inj (P₁.nodeEquiv.injective hEq)
          rw [← ha', ← hb', hνEq]
        lZ := lZ'
        lX := lX'
        flow := flow'
        lZ_semiweb := fun i ↦ (hlZ' i).1
        lZ_input := fun i ↦ (D₂.isInputZ_iff i _).mpr fun i' ↦ by
          rw [(hlZ' i).2.1 i']; exact (D₁.isInputZ_iff i _).mp (F.lZ_input i) i'
        lZ_defects := fun i ν hd ↦ by
          rw [← P₂.nodeEquiv.apply_symm_apply ν] at hd ⊢
          cases hz : P₂.nodeEquiv.symm ν with
          | inr νB => exact νB.down.elim
          | inl νC =>
            rw [hz] at hd
            exact (hnc_inl_iff νC).mp (F.lZ_defects i _ (((hlZ' i).2.2.1 νC).mp hd))
        lX_semiweb := fun i ↦ (hlX' i).1
        lX_input := fun i ↦ (D₂.isInputX_iff i _).mpr fun i' ↦ by
          rw [(hlX' i).2.1 i']; exact (D₁.isInputX_iff i _).mp (F.lX_input i) i'
        lX_defects := fun i ν hd ↦ by
          rw [← P₂.nodeEquiv.apply_symm_apply ν] at hd ⊢
          cases hz : P₂.nodeEquiv.symm ν with
          | inr νB => exact νB.down.elim
          | inl νC =>
            rw [hz] at hd
            exact (hnc_inl_iff νC).mp (F.lX_defects i _ (((hlX' i).2.2.1 νC).mp hd))
        flow_semiweb := fun ν hnc ↦ (hflow' ν hnc).1
        flow_noInput := fun ν hnc ↦ (hflow' ν hnc).2.1
        flow_piDefect := fun ν hnc ↦ (hflow' ν hnc).2.2.1
        flow_defects := fun ν hnc ν' hd ↦ (hflow' ν hnc).2.2.2 ν' hd
      }⟩
    · intro hflow
      obtain ⟨F⟩ := (D₂.hasZXFlow_iff).mp hflow
      have hlift : ∀ {w₂ : PauliOp D₂.Wire}, D₂.IsPauliSemiweb w₂ →
          ∃ w₁ : PauliOp D₁.Wire,
            D₁.IsPauliSemiweb w₁ ∧
            (∀ i, w₁.symplecticVec (D₁.inputs i) = w₂.symplecticVec (D₂.inputs i)) ∧
            (∀ νC : C.Node, D₁.HasDefect w₁ (P₁.nodeEquiv (.inl νC)) ↔
              D₂.HasDefect w₂ (P₂.nodeEquiv (.inl νC))) ∧
            (∀ νC : C.Node, C.IsSpider νC →
              (D₁.HasPiDefect w₁ (P₁.nodeEquiv (.inl νC)) ↔
                D₂.HasPiDefect w₂ (P₂.nodeEquiv (.inl νC)))) ∧
            (∀ νA : (A.ulift.{0, u}).Node, ¬ D₁.HasDefect w₁ (P₁.nodeEquiv (.inr νA))) := by
        intro w₂ hsw₂
        obtain ⟨w₁, hsw₁, _, hI, _, hDC, hPiC, hDA, _⟩ :=
          P₂.transfer_semiweb_of_sub P₁ hsw₂ (A.ulift.{0, u}).isPauliSemiweb_one
            (hbdEmpty _ _ _ _)
        refine ⟨w₁, hsw₁, hI, hDC, hPiC, fun νA ↦ ?_⟩
        rw [hDA νA]
        exact ((A.ulift.{0, u}).isPauliWeb_iff_semiweb_and_no_defects 1).mp
          (A.ulift.{0, u}).isPauliWeb_one |>.2 νA
      obtain ⟨ws2, hsw_s2, hpi_s2, hnoT_s2⟩ := s2Lhs_flow_semiweb col α
      let wA_s2 := pushforwardUlift.{u} ws2
      have hswA_s2 := ulift_isPauliSemiweb_pushforward.{u} hsw_s2
      let wF_s2 : PauliOp D₁.Wire :=
        P₁.gluePauli 1 wA_s2 (fun i ↦ i.elim0) (fun j ↦ j.elim0)
      have hC_1 : ∀ e : C.Wire, (P₁.pullbackC wF_s2).symplecticVec e =
          (1 : PauliOp C.Wire).symplecticVec e := fun e ↦ by
        rw [P₁.symplecticVec_pullbackC, P₁.symplecticVec_gluePauli_wireC]
      have hA_s2 : ∀ e : (A.ulift.{0, u}).Wire, (P₁.pullbackA wF_s2).symplecticVec e =
          wA_s2.symplecticVec e := fun e ↦ by
        rw [P₁.symplecticVec_pullbackA, P₁.symplecticVec_gluePauli_wireA]
      have hC_congr := semiweb_defect_piDefect_congr hC_1
      have hA_congr := semiweb_defect_piDefect_congr hA_s2
      have hswF_s2 : D₁.IsPauliSemiweb wF_s2 :=
        (P₁.isPauliSemiweb_iff wF_s2).mpr ⟨hC_congr.1.mpr C.isPauliSemiweb_one,
          hA_congr.1.mpr hswA_s2⟩
      have hnoInF_s2 : D₁.noInputSupport wF_s2 := by
        rw [D₁.noInputSupport_iff]; intro i
        rw [← P₁.ext_in i, P₁.symplecticVec_gluePauli_wireC]
        simp [PauliOp.symplecticVec_apply]
      let νF_A : A.Node := false
      let νT_A : A.Node := true
      let νF_D1 : D₁.Node := P₁.nodeEquiv (.inr (uliftN νF_A))
      have hspF_A : A.IsSpider νF_A :=
        (A.isSpider_iff νF_A).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
      have hspF_Au : (A.ulift.{0, u}).IsSpider (uliftN νF_A) :=
        ((A.ulift.{0, u}).isSpider_iff _).mpr ((A.isSpider_iff νF_A).mp hspF_A)
      have hncF_D1 : D₁.IsNonCliffordSpider νF_D1 := by
        rw [D₁.isNonCliffordSpider_iff, D₁.isSpider_iff, P₁.nodeType_inr, P₁.phase_inr]
        exact ⟨((A.ulift.{0, u}).isSpider_iff _).mp hspF_Au, hcl⟩
      have hpiF_s2 : D₁.HasPiDefect wF_s2 νF_D1 := by
        rw [P₁.hasPiDefect_inr_iff hswF_s2 hspF_Au, hA_congr.2.2.2 (uliftN νF_A) hspF_Au]
        exact (ulift_hasPiDefect_pushforward.{u} hsw_s2 hspF_A).mpr hpi_s2
      have hdefF_s2 : ∀ ν', D₁.HasDefect wF_s2 ν' → ν' = νF_D1 := by
        intro ν' hd
        rw [← P₁.nodeEquiv.apply_symm_apply ν'] at hd ⊢
        cases hz : P₁.nodeEquiv.symm ν' with
        | inl νC =>
          rw [hz, P₁.hasDefect_inl_iff hswF_s2 νC, hC_congr.2.2.1 νC] at hd
          exact (((C.isPauliWeb_iff_semiweb_and_no_defects 1).mp C.isPauliWeb_one).2 νC hd).elim
        | inr νAu =>
          rw [hz, P₁.hasDefect_inr_iff hswF_s2 νAu, hA_congr.2.2.1 νAu] at hd
          rcases νAu with ⟨νA⟩
          cases νA with
          | false => rfl
          | true =>
            exact (hnoT_s2 ((ulift_hasDefect_pushforward.{u} hsw_s2 νT_A).mp hd)).elim
      choose lZ' hlZ' using fun i ↦ hlift (F.lZ_semiweb i)
      choose lX' hlX' using fun i ↦ hlift (F.lX_semiweb i)
      let le' : D₁.Node → D₁.Node → Prop := fun a b ↦
        (a = νF_D1 ∧ b = νF_D1) ∨
        ∃ νa νb : C.Node, P₁.nodeEquiv (.inl νa) = a ∧ P₁.nodeEquiv (.inl νb) = b ∧
          F.le (P₂.nodeEquiv (.inl νa)) (P₂.nodeEquiv (.inl νb))
      have hflow_ex : ∀ ν : D₁.Node, ∃ w₁ : PauliOp D₁.Wire,
          D₁.IsNonCliffordSpider ν →
            D₁.IsPauliSemiweb w₁ ∧
            D₁.noInputSupport w₁ ∧
            D₁.HasPiDefect w₁ ν ∧
            ∀ ν', D₁.HasDefect w₁ ν' → D₁.IsNonCliffordSpider ν' ∧ le' ν ν' := by
        intro ν
        by_cases hnc : D₁.IsNonCliffordSpider ν
        · rw [← P₁.nodeEquiv.apply_symm_apply ν] at hnc
          cases hz : P₁.nodeEquiv.symm ν with
          | inr νAu =>
            rw [hz] at hnc
            rcases νAu with ⟨νA⟩
            cases νA with
            | false =>
              have hEq : ν = νF_D1 := by
                rw [← P₁.nodeEquiv.apply_symm_apply ν, hz]; rfl
              subst hEq
              exact ⟨wF_s2, fun _ ↦ ⟨hswF_s2, hnoInF_s2, hpiF_s2, fun ν' hd ↦ by
                have h' := hdefF_s2 ν' hd; subst h'; exact ⟨hncF_D1, .inl ⟨rfl, rfl⟩⟩⟩⟩
            | true =>
              have hcl0 : ¬ D₁.IsNonCliffordSpider (P₁.nodeEquiv (.inr (uliftN νT_A))) := by
                rw [D₁.isNonCliffordSpider_iff, P₁.phase_inr]
                exact fun h ↦ h.2 isCliffordPhase_zero
              exact (hcl0 hnc).elim
          | inl νC =>
            rw [hz] at hnc
            have hEq : P₁.nodeEquiv (.inl νC) = ν := by
              rw [← hz, P₁.nodeEquiv.apply_symm_apply]
            have hnc2 : D₂.IsNonCliffordSpider (P₂.nodeEquiv (.inl νC)) :=
              (hnc_inl_iff νC).mp hnc
            have hspC : C.IsSpider νC := by
              rw [C.isSpider_iff]
              have := ((D₁.isNonCliffordSpider_iff _).mp hnc).1
              rwa [D₁.isSpider_iff, P₁.nodeType_inl] at this
            obtain ⟨w₁, hsw₁, hI, hDC, hPiC, hnoA⟩ := hlift (F.flow_semiweb _ hnc2)
            refine ⟨w₁, fun _ ↦ ⟨hsw₁, ?_, ?_, ?_⟩⟩
            · rw [D₁.noInputSupport_iff]; intro i
              rw [hI i]; exact (D₂.noInputSupport_iff _).mp (F.flow_noInput _ hnc2) i
            · rw [← hEq, hPiC νC hspC]; exact F.flow_piDefect _ hnc2
            · intro ν' hd'
              rw [← P₁.nodeEquiv.apply_symm_apply ν'] at hd' ⊢
              cases hz' : P₁.nodeEquiv.symm ν' with
              | inr νAu => rw [hz'] at hd'; exact (hnoA νAu hd').elim
              | inl νC' =>
                rw [hz'] at hd'
                obtain ⟨hnc2', hle⟩ := F.flow_defects _ hnc2 _ ((hDC νC').mp hd')
                exact ⟨(hnc_inl_iff νC').mpr hnc2', .inr ⟨νC, νC', hEq, rfl, hle⟩⟩
        · exact ⟨1, fun h ↦ (hnc h).elim⟩
      choose flow' hflow' using hflow_ex
      rw [D₁.hasZXFlow_iff]
      refine ⟨{
        le := le'
        le_refl := fun ν hnc ↦ by
          rw [← P₁.nodeEquiv.apply_symm_apply ν] at hnc ⊢
          cases hz : P₁.nodeEquiv.symm ν with
          | inl νC =>
            rw [hz] at hnc
            exact .inr ⟨νC, νC, rfl, rfl, F.le_refl _ ((hnc_inl_iff νC).mp hnc)⟩
          | inr νAu =>
            rw [hz] at hnc
            rcases νAu with ⟨νA⟩
            cases νA with
            | false => exact .inl ⟨rfl, rfl⟩
            | true =>
              have hcl0 : ¬ D₁.IsNonCliffordSpider (P₁.nodeEquiv (.inr (uliftN νT_A))) := by
                rw [D₁.isNonCliffordSpider_iff, P₁.phase_inr]
                exact fun h ↦ h.2 isCliffordPhase_zero
              exact (hcl0 hnc).elim
        le_trans := fun a b d ha hb hd h1 h2 ↦ by
          rcases h1 with ⟨rfl, rfl⟩ | ⟨νa, νb, ha', hb', h1⟩
          · rcases h2 with ⟨_, rfl⟩ | ⟨νb', _, hb'', _, _⟩
            · exact .inl ⟨rfl, rfl⟩
            · nomatch P₁.nodeEquiv.injective hb''
          · rcases h2 with ⟨hb'', _⟩ | ⟨νb', νd, hb'', hd', h2⟩
            · nomatch P₁.nodeEquiv.injective (hb'.trans hb'')
            · have hbb : νb = νb' := Sum.inl.inj (P₁.nodeEquiv.injective (hb'.trans hb''.symm))
              subst hbb
              exact .inr ⟨νa, νd, ha', hd', F.le_trans _ _ _
                ((hnc_inl_iff νa).mp (ha'.symm ▸ ha))
                ((hnc_inl_iff νb).mp (hb'.symm ▸ hb))
                ((hnc_inl_iff νd).mp (hd'.symm ▸ hd)) h1 h2⟩
        le_antisymm := fun a b ha hb h1 h2 ↦ by
          rcases h1 with ⟨rfl, rfl⟩ | ⟨νa, νb, ha', hb', h1⟩
          · rfl
          · rcases h2 with ⟨hb'', _⟩ | ⟨νb', νa', hb'', ha'', h2⟩
            · nomatch P₁.nodeEquiv.injective (hb'.trans hb'')
            · have hbb : νb = νb' := Sum.inl.inj (P₁.nodeEquiv.injective (hb'.trans hb''.symm))
              have haa : νa = νa' := Sum.inl.inj (P₁.nodeEquiv.injective (ha'.trans ha''.symm))
              subst hbb; subst haa
              have hEq := F.le_antisymm _ _
                ((hnc_inl_iff νa).mp (ha'.symm ▸ ha))
                ((hnc_inl_iff νb).mp (hb'.symm ▸ hb)) h1 h2
              have hνEq : νa = νb := Sum.inl.inj (P₂.nodeEquiv.injective hEq)
              rw [← ha', ← hb', hνEq]
        lZ := lZ'
        lX := lX'
        flow := flow'
        lZ_semiweb := fun i ↦ (hlZ' i).1
        lZ_input := fun i ↦ (D₁.isInputZ_iff i _).mpr fun i' ↦ by
          rw [(hlZ' i).2.1 i']; exact (D₂.isInputZ_iff i _).mp (F.lZ_input i) i'
        lZ_defects := fun i ν hd ↦ by
          rw [← P₁.nodeEquiv.apply_symm_apply ν] at hd ⊢
          cases hz : P₁.nodeEquiv.symm ν with
          | inr νAu => rw [hz] at hd; exact ((hlZ' i).2.2.2.2 νAu hd).elim
          | inl νC =>
            rw [hz] at hd
            exact (hnc_inl_iff νC).mpr (F.lZ_defects i _ (((hlZ' i).2.2.1 νC).mp hd))
        lX_semiweb := fun i ↦ (hlX' i).1
        lX_input := fun i ↦ (D₁.isInputX_iff i _).mpr fun i' ↦ by
          rw [(hlX' i).2.1 i']; exact (D₂.isInputX_iff i _).mp (F.lX_input i) i'
        lX_defects := fun i ν hd ↦ by
          rw [← P₁.nodeEquiv.apply_symm_apply ν] at hd ⊢
          cases hz : P₁.nodeEquiv.symm ν with
          | inr νAu => rw [hz] at hd; exact ((hlX' i).2.2.2.2 νAu hd).elim
          | inl νC =>
            rw [hz] at hd
            exact (hnc_inl_iff νC).mpr (F.lX_defects i _ (((hlX' i).2.2.1 νC).mp hd))
        flow_semiweb := fun ν hnc ↦ (hflow' ν hnc).1
        flow_noInput := fun ν hnc ↦ (hflow' ν hnc).2.1
        flow_piDefect := fun ν hnc ↦ (hflow' ν hnc).2.2.1
        flow_defects := fun ν hnc ν' hd ↦ (hflow' ν hnc).2.2.2 ν' hd
      }⟩

/-- Characterize `HasDefect` and `HasPiDefect` of a non-Clifford `col`-spider with nonempty
adjacent wires and constant opposite bit `o`. -/
theorem nonClifford_spider_defects_of_const_opp {D : ZXDiagram.{u} n m}
    (col : SpiderColor) {ν : D.Node} (ht : D.nodeType ν = col.toNodeType)
    (hnc : ¬ IsCliffordPhase (D.phase ν)) {w : PauliOp D.Wire} (hsw : D.IsPauliSemiweb w)
    {o : ZMod 2} (hne : (D.adjWires ν).Nonempty)
    (ho : ∀ e ∈ D.adjWires ν, col.oppBit w e = o) :
    (D.HasDefect w ν ↔ (∑ e ∈ D.adjWires ν, col.sameBit w e) ≠ 0 ∨ o = 1) ∧
    (D.HasPiDefect w ν ↔ (∑ e ∈ D.adjWires ν, col.sameBit w e) = 1 ∧ o = 0) := by
  have hsp : D.IsSpider ν :=
    (D.isSpider_iff ν).mpr (by cases col <;> [exact .inl ht; exact .inr ht])
  have hnotOdd : ¬ IsOddHalfPiMultiple (D.phase ν) := not_isOddHalfPiMultiple_of_not_clifford hnc
  have hp := parityBit_spider_eq_of_const_opp col ht hsw hne ho
  rw [oddHalfPiBit_of_not_isOddHalfPiMultiple hnotOdd, mul_zero, add_zero] at hp
  have ⟨e₀, he₀⟩ := hne
  have hopp : ∀ e ∈ D.adjWires ν, D.hasOppSupport ν w e ↔ o = 1 := fun e he ↦ by
    cases col with
    | Z => rw [D.hasOppSupport_Z ht, hasXSupport_iff_eq_one]; exact (ho e he) ▸ Iff.rfl
    | X => rw [D.hasOppSupport_X ht, hasZSupport_iff_eq_one]; exact (ho e he) ▸ Iff.rfl
  have hfull : (∀ e ∈ D.adjWires ν, D.hasOppSupport ν w e) ↔ o = 1 :=
    ⟨fun h ↦ (hopp e₀ he₀).mp (h e₀ he₀), fun h1 e he ↦ (hopp e he).mpr h1⟩
  have hno : (∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e) ↔ o = 0 := by
    constructor
    · intro h
      have h1 := h e₀ he₀; rw [hopp e₀ he₀] at h1
      rcases zmod2_eq_zero_or_one o with rfl | rfl <;> simp_all
    · intro h0 e he h1; rw [hopp e he, h0] at h1; exact (by decide : (0 : ZMod 2) ≠ 1) h1
  have hne01 : ∀ s : ZMod 2, ¬ s = 0 ↔ s = 1 := fun s ↦ by
    rcases zmod2_eq_zero_or_one s with rfl | rfl <;> decide
  constructor
  · rw [D.hasDefect_iff_of_semiweb hsw hsp, D.condParityAt_iff_parityBit_eq_zero hsw hsp,
      hp, hfull]
    simp [hne, hnc]
  · rw [D.hasPiDefect_iff_of_semiweb hsw hsp, D.condParityAt_iff_parityBit_eq_zero hsw hsp,
      hp, hno, hne01]
    simp [hne, hnc]

/-- When `p₁ + p₂ + q₁ + q₂ = 0`, `spiderPairDiagram` has identical adjacent wires for both
spiders, so a diagram containing such a `spiderPairDiagram` with at least one non-Clifford spider
cannot admit ZX-flow. -/
theorem spiderPair_not_hasZXFlow_of_empty_bd {D : ZXDiagram.{u} n m}
    {p₁ q₁ p₂ q₂ k : ℕ} (hk : 0 < k) (col : SpiderColor) (α β : ℝ)
    {C : ZXDiagram.{u} (n + (q₁ + q₂)) (m + (p₁ + p₂))}
    (P : PlugData D C (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).ulift)
    (hempty : ¬ ((spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)).adjWires ()).Nonempty)
    (hnc : ¬ IsCliffordPhase α ∨ ¬ IsCliffordPhase β) : ¬ D.HasZXFlow := by
  let A := spiderPairDiagram col p₁ q₁ p₂ q₂ k α β
  let B := spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)
  let νF : A.Node := false; let νT : A.Node := true; let νB : B.Node := ()
  have hspF : A.IsSpider νF :=
    (A.isSpider_iff νF).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
  have hspT : A.IsSpider νT :=
    (A.isSpider_iff νT).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
  have hneF : (A.adjWires νF).Nonempty :=
    ⟨.inr (.inr ⟨0, hk⟩), (A.mem_adjWires_iff _ _).mpr trivial⟩
  have hneT : (A.adjWires νT).Nonempty :=
    ⟨.inr (.inr ⟨0, hk⟩), (A.mem_adjWires_iff _ _).mpr trivial⟩
  have hsumEq : ∀ wA : PauliOp A.Wire, A.IsPauliSemiweb wA →
      (∑ e ∈ A.adjWires νF, col.sameBit wA e) = ∑ e ∈ A.adjWires νT, col.sameBit wA e := by
    intro wA hswA
    obtain ⟨wB, _, _, _, _, _, hsum⟩ := spiderPair_restrict col p₁ q₁ p₂ q₂ k hk α β hswA
    have hB0 : (∑ e ∈ B.adjWires νB, col.sameBit wB e) = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty]
    have hsum' : (∑ e ∈ A.adjWires νF, col.sameBit wA e) +
        (∑ e ∈ A.adjWires νT, col.sameBit wA e) = 0 := hsum.symm.trans hB0
    have hadd0 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact hadd0 _ _ hsum'
  intro hflow
  obtain ⟨F⟩ := (D.hasZXFlow_iff).mp hflow
  have hpi_imp_def : ∀ (b₁ b₂ : A.Node) (w : PauliOp D.Wire), D.IsPauliSemiweb w →
      D.HasPiDefect w (P.nodeEquiv (.inr (uliftN b₁))) → ¬ IsCliffordPhase (A.phase b₁) →
      D.HasDefect w (P.nodeEquiv (.inr (uliftN b₂))) := by
    intro b₁ b₂ w hsw hpi hnc1
    have hswAu : (A.ulift.{0, u}).IsPauliSemiweb (P.pullbackA w) :=
      ((P.isPauliSemiweb_iff w).mp hsw).2
    have hswA := ulift_isPauliSemiweb_pullback.{u} hswAu
    have hsp1 : A.IsSpider b₁ := by cases b₁ <;> [exact hspF; exact hspT]
    have hsp2 : A.IsSpider b₂ := by cases b₂ <;> [exact hspF; exact hspT]
    have hne1 : (A.adjWires b₁).Nonempty := by cases b₁ <;> [exact hneF; exact hneT]
    have hne2 : (A.adjWires b₂).Nonempty := by cases b₂ <;> [exact hneF; exact hneT]
    have hsp1u : (A.ulift.{0, u}).IsSpider (uliftN b₁) :=
      ((A.ulift.{0, u}).isSpider_iff _).mpr ((A.isSpider_iff b₁).mp hsp1)
    have hpiA : A.HasPiDefect (pullbackUlift.{u} (P.pullbackA w)) b₁ :=
      (ulift_hasPiDefect_pullback.{u} hswAu hsp1).mpr ((P.hasPiDefect_inr_iff hsw hsp1u).mp hpi)
    obtain ⟨_, o, _, _, hoA, _, _⟩ := spiderPair_restrict col p₁ q₁ p₂ q₂ k hk α β hswA
    obtain ⟨hs1, ho0⟩ := (nonClifford_spider_defects_of_const_opp col (ν := b₁) rfl hnc1
      hswA hne1 (fun e _ ↦ hoA e)).2.mp hpiA
    have hs2 : (∑ e ∈ A.adjWires b₂, col.sameBit (pullbackUlift.{u} (P.pullbackA w)) e) = 1 := by
      have heq := hsumEq _ hswA
      cases b₁ <;> cases b₂
      · exact hs1
      · exact heq.symm.trans hs1
      · exact heq.trans hs1
      · exact hs1
    have hp2 : A.parityBit b₂ (pullbackUlift.{u} (P.pullbackA w)) = 1 := by
      rw [parityBit_spider_eq_of_const_opp col (ν := b₂) rfl hswA hne2 (fun e _ ↦ hoA e),
        hs2, ho0, zero_mul, add_zero]
    have hdA : A.HasDefect (pullbackUlift.{u} (P.pullbackA w)) b₂ := by
      rw [A.hasDefect_iff_of_semiweb hswA hsp2, A.condParityAt_iff_parityBit_eq_zero hswA hsp2, hp2]
      exact ⟨hne2, .inl (by decide)⟩
    exact (P.hasDefect_inr_iff hsw (uliftN b₂)).mpr
      ((ulift_hasDefect_pullback.{u} hswAu b₂).mp hdA)
  by_cases hncα : ¬ IsCliffordPhase α
  · have hncF : D.IsNonCliffordSpider (P.nodeEquiv (.inr (uliftN νF))) := by
      rw [D.isNonCliffordSpider_iff, D.isSpider_iff, P.nodeType_inr, P.phase_inr]
      exact ⟨(A.isSpider_iff νF).mp hspF, hncα⟩
    have hdT := hpi_imp_def νF νT (F.flow (P.nodeEquiv (.inr (uliftN νF))))
      (F.flow_semiweb _ hncF) (F.flow_piDefect _ hncF) hncα
    obtain ⟨hncT, hleFT⟩ := F.flow_defects _ hncF _ hdT
    have hncβ : ¬ IsCliffordPhase β := by
      rw [D.isNonCliffordSpider_iff, P.phase_inr] at hncT; exact hncT.2
    have hdF := hpi_imp_def νT νF (F.flow (P.nodeEquiv (.inr (uliftN νT))))
      (F.flow_semiweb _ hncT) (F.flow_piDefect _ hncT) hncβ
    obtain ⟨_, hleTF⟩ := F.flow_defects _ hncT _ hdF
    have hEq := F.le_antisymm _ _ hncF hncT hleFT hleTF
    have hFT : (false : Bool) = true :=
      congrArg ULift.down (Sum.inr.inj (P.nodeEquiv.injective hEq))
    exact Bool.false_ne_true hFT
  · have hncβ : ¬ IsCliffordPhase β := hnc.resolve_left hncα
    have hncT : D.IsNonCliffordSpider (P.nodeEquiv (.inr (uliftN νT))) := by
      rw [D.isNonCliffordSpider_iff, D.isSpider_iff, P.nodeType_inr, P.phase_inr]
      exact ⟨(A.isSpider_iff νT).mp hspT, hncβ⟩
    have hdF := hpi_imp_def νT νF (F.flow (P.nodeEquiv (.inr (uliftN νT))))
      (F.flow_semiweb _ hncT) (F.flow_piDefect _ hncT) hncβ
    obtain ⟨hncF, _⟩ := F.flow_defects _ hncT _ hdF
    rw [D.isNonCliffordSpider_iff, P.phase_inr] at hncF
    exact hncα hncF.2

/-- A diagram containing an isolated (`0`-legged) non-Clifford spider cannot admit ZX-flow. -/
theorem spiderDiagram_not_hasZXFlow_of_empty_bd {D : ZXDiagram.{u} n m}
    {p q : ℕ} (col : SpiderColor) (γ : ℝ)
    {C : ZXDiagram.{u} (n + q) (m + p)}
    (P : PlugData D C (spiderDiagram col p q γ).ulift)
    (hempty : ¬ ((spiderDiagram col p q γ).adjWires ()).Nonempty)
    (hnc : ¬ IsCliffordPhase γ) : ¬ D.HasZXFlow := by
  let B := spiderDiagram col p q γ
  let νB : B.Node := ()
  have hspB : B.IsSpider νB :=
    (B.isSpider_iff νB).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
  have hspBu : (B.ulift.{0, u}).IsSpider (uliftN νB) :=
    ((B.ulift.{0, u}).isSpider_iff _).mpr ((B.isSpider_iff νB).mp hspB)
  have hncD : D.IsNonCliffordSpider (P.nodeEquiv (.inr (uliftN νB))) := by
    rw [D.isNonCliffordSpider_iff, D.isSpider_iff, P.nodeType_inr, P.phase_inr]
    exact ⟨(B.isSpider_iff νB).mp hspB, hnc⟩
  intro hflow
  obtain ⟨F⟩ := (D.hasZXFlow_iff).mp hflow
  have hsw := F.flow_semiweb _ hncD
  have hpi := F.flow_piDefect _ hncD
  rw [P.hasPiDefect_inr_iff hsw hspBu] at hpi
  have hswBu := ((P.isPauliSemiweb_iff _).mp hsw).2
  have hpiB := (ulift_hasPiDefect_pullback.{u} hswBu hspB).mpr hpi
  have hswB := ulift_isPauliSemiweb_pullback.{u} hswBu
  exact hempty ((B.hasPiDefect_iff_of_semiweb hswB hspB).mp hpiB).1

/-- Extended-Clifford spider fusion `(sp)` (at least one Clifford spider) preserves `HasZXFlow` in
both directions. -/
theorem sp_ext_preserves_hasZXFlow {D₁ D₂ : ZXDiagram.{u} n m}
    {p₁ q₁ p₂ q₂ k : ℕ} (hk : 0 < k) (col : SpiderColor) (α β : ℝ)
    (hcl : IsCliffordPhase α ∨ IsCliffordPhase β)
    {C : ZXDiagram.{u} (n + (q₁ + q₂)) (m + (p₁ + p₂))}
    (P₁ : PlugData D₁ C (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).ulift)
    (P₂ : PlugData D₂ C (spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)).ulift) :
    D₁.HasZXFlow ↔ D₂.HasZXFlow := by
  let A := spiderPairDiagram col p₁ q₁ p₂ q₂ k α β
  let B := spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)
  let νF : A.Node := false; let νT : A.Node := true; let νB : B.Node := ()
  by_cases hαβ : IsCliffordPhase α ∧ IsCliffordPhase β
  · have hclSum : IsCliffordPhase (α + β) := (isCliffordPhase_add_iff_left hαβ.2).mpr hαβ.1
    have hCA : A.IsClifford := by
      rw [A.isClifford_iff]; intro ν _; cases ν with | false => exact hαβ.1 | true => exact hαβ.2
    have hCB : B.IsClifford := (isClifford_spiderDiagram_iff col _ _ _).mpr hclSum
    have hCAu : (A.ulift.{0, u}).IsClifford := (isClifford_ulift_iff A).mpr hCA
    have hCBu : (B.ulift.{0, u}).IsClifford := (isClifford_ulift_iff B).mpr hCB
    have hbdU : (A.ulift.{0, u}).boundaryWebSubspace = (B.ulift.{0, u}).boundaryWebSubspace := by
      rw [boundaryWebSubspace_ulift, boundaryWebSubspace_ulift]
      exact spiderPair_boundaryWebSubspace_eq col p₁ q₁ p₂ q₂ k hk hαβ.1 hαβ.2
    exact ⟨P₁.cliffordReplace_hasZXFlow_mp P₂ hCAu hCBu hbdU.le,
      P₂.cliffordReplace_hasZXFlow_mp P₁ hCBu hCAu hbdU.symm.le⟩
  · have hspF : A.IsSpider νF :=
      (A.isSpider_iff νF).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
    have hspT : A.IsSpider νT :=
      (A.isSpider_iff νT).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
    have hspB : B.IsSpider νB :=
      (B.isSpider_iff νB).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
    have hspFu : (A.ulift.{0, u}).IsSpider (uliftN νF) :=
      ((A.ulift.{0, u}).isSpider_iff _).mpr ((A.isSpider_iff νF).mp hspF)
    have hspTu : (A.ulift.{0, u}).IsSpider (uliftN νT) :=
      ((A.ulift.{0, u}).isSpider_iff _).mpr ((A.isSpider_iff νT).mp hspT)
    have hspBu : (B.ulift.{0, u}).IsSpider (uliftN νB) :=
      ((B.ulift.{0, u}).isSpider_iff _).mpr ((B.isSpider_iff νB).mp hspB)
    have hneF : (A.adjWires νF).Nonempty :=
      ⟨.inr (.inr ⟨0, hk⟩), (A.mem_adjWires_iff _ _).mpr trivial⟩
    have hneT : (A.adjWires νT).Nonempty :=
      ⟨.inr (.inr ⟨0, hk⟩), (A.mem_adjWires_iff _ _).mpr trivial⟩
    have hotherBu : ∀ ν : (B.ulift.{0, u}).Node, ν ≠ uliftN νB → (B.ulift.{0, u}).IsSpider ν →
        IsCliffordPhase ((B.ulift.{0, u}).phase ν) := by
      rintro ⟨u⟩ hne _
      have hu : u = νB := Subsingleton.elim (α := Unit) u νB; subst hu; exact (hne rfl).elim
    by_cases hneB : (B.adjWires νB).Nonempty
    · by_cases hα : IsCliffordPhase α
      · have hncβ : ¬ IsCliffordPhase β := fun hβ ↦ hαβ ⟨hα, hβ⟩
        have hncSum : ¬ IsCliffordPhase (α + β) := fun h ↦
          hncβ ((isCliffordPhase_add_iff_right hα).mp h)
        have hotherAu : ∀ ν : (A.ulift.{0, u}).Node, ν ≠ uliftN νT → (A.ulift.{0, u}).IsSpider ν →
            IsCliffordPhase ((A.ulift.{0, u}).phase ν) := by
          rintro ⟨ν⟩ hne _
          cases ν with | false => exact hα | true => exact (hne rfl).elim
        constructor
        · refine P₁.singleNonClifford_hasZXFlow_mp P₂ (uliftN νT) hspTu hncβ (uliftN νB) hspBu
            hncSum hotherAu hotherBu fun wAu hswAu hnoA ↦ ?_
          have hswA := ulift_isPauliSemiweb_pullback.{u} hswAu
          have hnoF : ¬ A.HasDefect (pullbackUlift.{u} wAu) νF := fun hd ↦
            hnoA (uliftN νF) (fun h ↦ Bool.false_ne_true (congrArg ULift.down h))
              ((ulift_hasDefect_pullback.{u} hswAu νF).mp hd)
          obtain ⟨wB, o, hswB, hbd, hoA, hoB, hsum⟩ :=
            spiderPair_restrict col p₁ q₁ p₂ q₂ k hk α β hswA
          have hparF : A.parityBit νF (pullbackUlift.{u} wAu) = 0 := by
            rw [A.hasDefect_iff_of_semiweb hswA hspF,
              A.condParityAt_iff_parityBit_eq_zero hswA hspF] at hnoF
            by_contra hne0; exact hnoF ⟨hneF, .inl hne0⟩
          have hpF := parityBit_spider_eq_of_const_opp col (ν := νF) rfl hswA hneF (fun e _ ↦ hoA e)
          have hdefT := nonClifford_spider_defects_of_const_opp col (ν := νT) rfl hncβ hswA hneT
            (fun e _ ↦ hoA e)
          have hdefB := nonClifford_spider_defects_of_const_opp col (ν := νB) rfl hncSum hswB hneB
            (fun e _ ↦ hoB e)
          refine ⟨pushforwardUlift.{u} wB, ulift_isPauliSemiweb_pushforward.{u} hswB, ?_, ?_, ?_,
            fun ⟨u⟩ hne ↦ ?_⟩
          · rw [boundarySymplectic_pushforwardUlift, hbd, boundarySymplectic_pullbackUlift]
          · refine (ulift_hasDefect_pushforward.{u} hswB νB).trans
              (Iff.trans ?_ (ulift_hasDefect_pullback.{u} hswAu νT))
            rw [hdefB.1, hdefT.1]
            rcases zmod2_eq_zero_or_one o with rfl | rfl
            · have hsF0 : (∑ e ∈ A.adjWires νF, col.sameBit (pullbackUlift.{u} wAu) e) = 0 := by
                simpa [hparF] using hpF.symm
              rw [hsum, hsF0, zero_add]
            · simp
          · refine (ulift_hasPiDefect_pushforward.{u} hswB hspB).trans
              (Iff.trans ?_ (ulift_hasPiDefect_pullback.{u} hswAu hspT))
            rw [hdefB.2, hdefT.2]
            rcases zmod2_eq_zero_or_one o with rfl | rfl
            · have hsF0 : (∑ e ∈ A.adjWires νF, col.sameBit (pullbackUlift.{u} wAu) e) = 0 := by
                simpa [hparF] using hpF.symm
              rw [hsum, hsF0, zero_add]
            · simp
          · have hu : u = νB := Subsingleton.elim (α := Unit) u νB; subst hu; exact (hne rfl).elim
        · refine P₂.singleNonClifford_hasZXFlow_mp P₁ (uliftN νB) hspBu hncSum (uliftN νT) hspTu
            hncβ hotherBu hotherAu fun wBu hswBu _ ↦ ?_
          have hswB := ulift_isPauliSemiweb_pullback.{u} hswBu
          let wB := pullbackUlift.{u} wBu
          let oBit : ZMod 2 := if ∃ e : B.Wire, col.oppBit wB e = 1 then 1 else 0
          let flipVal : ZMod 2 := (∑ e ∈ B.adjWires νB, col.sameBit wB e) + oBit * oddHalfPiBit α
          obtain ⟨wA, o, hswA, hbd, hoB, hoA, hsumT, hsumF⟩ :=
            spiderPair_extend col p₁ q₁ p₂ q₂ k hk α β hswB flipVal
          have hoEq : oBit = o := by
            obtain ⟨e₀, _⟩ := hneB
            have hex : (∃ e : B.Wire, col.oppBit wB e = 1) ↔ o = 1 :=
              ⟨fun ⟨e, h1⟩ ↦ (hoB e).symm.trans h1, fun h1 ↦ ⟨e₀, (hoB e₀).trans h1⟩⟩
            dsimp only [oBit]; simp only [hex]
            rcases zmod2_eq_zero_or_one o with rfl | rfl <;> simp
          have hsumT' : (∑ e ∈ A.adjWires νT, col.sameBit wA e) =
              (∑ e ∈ B.adjWires νB, col.sameBit wB e) + o * oddHalfPiBit α := by
            rw [hsumT]; dsimp only [flipVal]; rw [hoEq]
          have hsumF' : (∑ e ∈ A.adjWires νF, col.sameBit wA e) = o * oddHalfPiBit α := by
            rw [hsumF]; dsimp only [flipVal]; rw [hoEq]
            have hss := zmod2_add_self (∑ e ∈ B.adjWires νB, col.sameBit wB e)
            calc _ = ((∑ e ∈ B.adjWires νB, col.sameBit wB e) +
                  (∑ e ∈ B.adjWires νB, col.sameBit wB e)) + o * oddHalfPiBit α := by ring
              _ = o * oddHalfPiBit α := by rw [hss, zero_add]
          have hdefT := nonClifford_spider_defects_of_const_opp col (ν := νT) rfl hncβ hswA hneT
            (fun e _ ↦ hoA e)
          have hdefB := nonClifford_spider_defects_of_const_opp col (ν := νB) rfl hncSum hswB hneB
            (fun e _ ↦ hoB e)
          refine ⟨pushforwardUlift.{u} wA, ulift_isPauliSemiweb_pushforward.{u} hswA, ?_, ?_, ?_,
            fun ⟨ν⟩ hne ↦ ?_⟩
          · rw [boundarySymplectic_pushforwardUlift, hbd, boundarySymplectic_pullbackUlift]
          · refine (ulift_hasDefect_pushforward.{u} hswA νT).trans
              (Iff.trans ?_ (ulift_hasDefect_pullback.{u} hswBu νB))
            rw [hdefT.1, hdefB.1]
            rcases zmod2_eq_zero_or_one o with rfl | rfl
            · rw [hsumT', zero_mul, add_zero]
            · simp
          · refine (ulift_hasPiDefect_pushforward.{u} hswA hspT).trans
              (Iff.trans ?_ (ulift_hasPiDefect_pullback.{u} hswBu hspB))
            rw [hdefT.2, hdefB.2]
            rcases zmod2_eq_zero_or_one o with rfl | rfl
            · rw [hsumT', zero_mul, add_zero]
            · simp
          · cases ν with
            | true => exact (hne rfl).elim
            | false =>
              intro hd
              have hdA : A.HasDefect wA νF := (ulift_hasDefect_pushforward.{u} hswA νF).mp hd
              rw [A.hasDefect_iff_of_semiweb hswA hspF,
                A.condParityAt_iff_parityBit_eq_zero hswA hspF] at hdA
              have hpF := parityBit_spider_eq_of_const_opp col (ν := νF) rfl hswA hneF
                (fun e _ ↦ hoA e)
              have hphF : A.phase νF = α := rfl
              have hzero : A.parityBit νF wA = 0 := by
                rw [hpF, hphF, hsumF']; exact zmod2_add_self _
              simp [hphF, hα, hzero] at hdA
      · have hβ : IsCliffordPhase β := hcl.resolve_left hα
        have hncSum : ¬ IsCliffordPhase (α + β) := fun h ↦
          hα ((isCliffordPhase_add_iff_left hβ).mp h)
        have hotherAu : ∀ ν : (A.ulift.{0, u}).Node, ν ≠ uliftN νF → (A.ulift.{0, u}).IsSpider ν →
            IsCliffordPhase ((A.ulift.{0, u}).phase ν) := by
          rintro ⟨ν⟩ hne _
          cases ν with | false => exact (hne rfl).elim | true => exact hβ
        constructor
        · refine P₁.singleNonClifford_hasZXFlow_mp P₂ (uliftN νF) hspFu hα (uliftN νB) hspBu
            hncSum hotherAu hotherBu fun wAu hswAu hnoA ↦ ?_
          have hswA := ulift_isPauliSemiweb_pullback.{u} hswAu
          have hnoT : ¬ A.HasDefect (pullbackUlift.{u} wAu) νT := fun hd ↦
            hnoA (uliftN νT) (fun h ↦ Bool.false_ne_true (congrArg ULift.down h).symm)
              ((ulift_hasDefect_pullback.{u} hswAu νT).mp hd)
          obtain ⟨wB, o, hswB, hbd, hoA, hoB, hsum⟩ :=
            spiderPair_restrict col p₁ q₁ p₂ q₂ k hk α β hswA
          have hparT : A.parityBit νT (pullbackUlift.{u} wAu) = 0 := by
            rw [A.hasDefect_iff_of_semiweb hswA hspT,
              A.condParityAt_iff_parityBit_eq_zero hswA hspT] at hnoT
            by_contra hne0; exact hnoT ⟨hneT, .inl hne0⟩
          have hpT := parityBit_spider_eq_of_const_opp col (ν := νT) rfl hswA hneT (fun e _ ↦ hoA e)
          have hdefF := nonClifford_spider_defects_of_const_opp col (ν := νF) rfl hα hswA hneF
            (fun e _ ↦ hoA e)
          have hdefB := nonClifford_spider_defects_of_const_opp col (ν := νB) rfl hncSum hswB hneB
            (fun e _ ↦ hoB e)
          refine ⟨pushforwardUlift.{u} wB, ulift_isPauliSemiweb_pushforward.{u} hswB, ?_, ?_, ?_,
            fun ⟨u⟩ hne ↦ ?_⟩
          · rw [boundarySymplectic_pushforwardUlift, hbd, boundarySymplectic_pullbackUlift]
          · refine (ulift_hasDefect_pushforward.{u} hswB νB).trans
              (Iff.trans ?_ (ulift_hasDefect_pullback.{u} hswAu νF))
            rw [hdefB.1, hdefF.1]
            rcases zmod2_eq_zero_or_one o with rfl | rfl
            · have hsT0 : (∑ e ∈ A.adjWires νT, col.sameBit (pullbackUlift.{u} wAu) e) = 0 := by
                simpa [hparT] using hpT.symm
              rw [hsum, hsT0, add_zero]
            · simp
          · refine (ulift_hasPiDefect_pushforward.{u} hswB hspB).trans
              (Iff.trans ?_ (ulift_hasPiDefect_pullback.{u} hswAu hspF))
            rw [hdefB.2, hdefF.2]
            rcases zmod2_eq_zero_or_one o with rfl | rfl
            · have hsT0 : (∑ e ∈ A.adjWires νT, col.sameBit (pullbackUlift.{u} wAu) e) = 0 := by
                simpa [hparT] using hpT.symm
              rw [hsum, hsT0, add_zero]
            · simp
          · have hu : u = νB := Subsingleton.elim (α := Unit) u νB; subst hu; exact (hne rfl).elim
        · refine P₂.singleNonClifford_hasZXFlow_mp P₁ (uliftN νB) hspBu hncSum (uliftN νF) hspFu
            hα hotherBu hotherAu fun wBu hswBu _ ↦ ?_
          have hswB := ulift_isPauliSemiweb_pullback.{u} hswBu
          let wB := pullbackUlift.{u} wBu
          let oBit : ZMod 2 := if ∃ e : B.Wire, col.oppBit wB e = 1 then 1 else 0
          let flipVal : ZMod 2 := oBit * oddHalfPiBit β
          obtain ⟨wA, o, hswA, hbd, hoB, hoA, hsumT, hsumF⟩ :=
            spiderPair_extend col p₁ q₁ p₂ q₂ k hk α β hswB flipVal
          have hoEq : oBit = o := by
            obtain ⟨e₀, _⟩ := hneB
            have hex : (∃ e : B.Wire, col.oppBit wB e = 1) ↔ o = 1 :=
              ⟨fun ⟨e, h1⟩ ↦ (hoB e).symm.trans h1, fun h1 ↦ ⟨e₀, (hoB e₀).trans h1⟩⟩
            dsimp only [oBit]; simp only [hex]
            rcases zmod2_eq_zero_or_one o with rfl | rfl <;> simp
          have hsumT' : (∑ e ∈ A.adjWires νT, col.sameBit wA e) = o * oddHalfPiBit β := by
            rw [hsumT]; dsimp only [flipVal]; rw [hoEq]
          have hsumF' : (∑ e ∈ A.adjWires νF, col.sameBit wA e) =
              (∑ e ∈ B.adjWires νB, col.sameBit wB e) + o * oddHalfPiBit β := by
            rw [hsumF]; dsimp only [flipVal]; rw [hoEq]
          have hdefF := nonClifford_spider_defects_of_const_opp col (ν := νF) rfl hα hswA hneF
            (fun e _ ↦ hoA e)
          have hdefB := nonClifford_spider_defects_of_const_opp col (ν := νB) rfl hncSum hswB hneB
            (fun e _ ↦ hoB e)
          refine ⟨pushforwardUlift.{u} wA, ulift_isPauliSemiweb_pushforward.{u} hswA, ?_, ?_, ?_,
            fun ⟨ν⟩ hne ↦ ?_⟩
          · rw [boundarySymplectic_pushforwardUlift, hbd, boundarySymplectic_pullbackUlift]
          · refine (ulift_hasDefect_pushforward.{u} hswA νF).trans
              (Iff.trans ?_ (ulift_hasDefect_pullback.{u} hswBu νB))
            rw [hdefF.1, hdefB.1]
            rcases zmod2_eq_zero_or_one o with rfl | rfl
            · rw [hsumF', zero_mul, add_zero]
            · simp
          · refine (ulift_hasPiDefect_pushforward.{u} hswA hspF).trans
              (Iff.trans ?_ (ulift_hasPiDefect_pullback.{u} hswBu hspB))
            rw [hdefF.2, hdefB.2]
            rcases zmod2_eq_zero_or_one o with rfl | rfl
            · rw [hsumF', zero_mul, add_zero]
            · simp
          · cases ν with
            | false => exact (hne rfl).elim
            | true =>
              intro hd
              have hdA : A.HasDefect wA νT := (ulift_hasDefect_pushforward.{u} hswA νT).mp hd
              rw [A.hasDefect_iff_of_semiweb hswA hspT,
                A.condParityAt_iff_parityBit_eq_zero hswA hspT] at hdA
              have hpT := parityBit_spider_eq_of_const_opp col (ν := νT) rfl hswA hneT
                (fun e _ ↦ hoA e)
              have hphT : A.phase νT = β := rfl
              have hzero : A.parityBit νT wA = 0 := by
                rw [hpT, hphT, hsumT']; exact zmod2_add_self _
              simp [hphT, hβ, hzero] at hdA
    · have hncOne : ¬ IsCliffordPhase α ∨ ¬ IsCliffordPhase β := by
        by_cases hα : IsCliffordPhase α
        · exact .inr fun hβ ↦ hαβ ⟨hα, hβ⟩
        · exact .inl hα
      have hncSum : ¬ IsCliffordPhase (α + β) := by
        rcases hcl with hα | hβ
        · have hncβ : ¬ IsCliffordPhase β := fun hβ ↦ hαβ ⟨hα, hβ⟩
          exact fun h ↦ hncβ ((isCliffordPhase_add_iff_right hα).mp h)
        · have hncα : ¬ IsCliffordPhase α := fun hα ↦ hαβ ⟨hα, hβ⟩
          exact fun h ↦ hncα ((isCliffordPhase_add_iff_left hβ).mp h)
      exact ⟨fun h ↦ (spiderPair_not_hasZXFlow_of_empty_bd hk col α β P₁ hneB hncOne h).elim,
        fun h ↦ (spiderDiagram_not_hasZXFlow_of_empty_bd col (α + β) P₂ hneB hncSum h).elim⟩

/-! ### 3. Figure 2 (`ExtCliffordRule`), `CliffordStep`, `CliffordEquiv`, and Theorem 4.8 -/

/-- One application of an extended Clifford ZX-calculus rewrite rule (Figure 2, Section 4.1) in an
arbitrary `PlugData` context: `(sp)` (with at least one Clifford spider), `(cc)`, `(π)`, `(sc)`,
`(h)` (cancellation and Euler decomposition), `(id)`, `(s1)`, `(s2)`, and their reverses. -/
inductive ExtCliffordRule : ZXDiagram.{u} n m → ZXDiagram.{u} n m → Prop
  | sp {p₁ q₁ p₂ q₂ k : ℕ} (hk : 0 < k) (col : SpiderColor) (α β : ℝ)
      (hcl : IsCliffordPhase α ∨ IsCliffordPhase β)
      (C : ZXDiagram.{u} (n + (q₁ + q₂)) (m + (p₁ + p₂))) {D₁ D₂ : ZXDiagram.{u} n m}
      (P₁ : PlugData D₁ C (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).ulift)
      (P₂ : PlugData D₂ C (spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)).ulift) :
      ExtCliffordRule D₁ D₂
  | cc {p q : ℕ} (col : SpiderColor) (α : ℝ)
      (C : ZXDiagram.{u} (n + q) (m + p)) {D₁ D₂ : ZXDiagram.{u} n m}
      (P₁ : PlugData D₁ C (hSurroundedSpiderDiagram col p q α).ulift)
      (P₂ : PlugData D₂ C (spiderDiagram col.flip p q α).ulift) :
      ExtCliffordRule D₁ D₂
  | pi {p q : ℕ} (col : SpiderColor) (b₀ : Fin p ⊕ Fin q) (α : ℝ)
      (C : ZXDiagram.{u} (n + q) (m + p)) {D₁ D₂ : ZXDiagram.{u} n m}
      (P₁ : PlugData D₁ C (piCommLhs col p q b₀ α).ulift)
      (P₂ : PlugData D₂ C (piCommRhs col p q b₀ α).ulift) :
      ExtCliffordRule D₁ D₂
  | sc {p q : ℕ} (col : SpiderColor)
      (C : ZXDiagram.{u} (n + q) (m + p)) {D₁ D₂ : ZXDiagram.{u} n m}
      (P₁ : PlugData D₁ C (bialgebraSmall col p q).ulift)
      (P₂ : PlugData D₂ C (bialgebraBig col p q).ulift) :
      ExtCliffordRule D₁ D₂
  | h1 (C : ZXDiagram.{u} (n + 1) (m + 1)) {D₁ D₂ : ZXDiagram.{u} n m}
      (P₁ : PlugData D₁ C hCancelDiagram.ulift)
      (P₂ : PlugData D₂ C (idDiagram 1).ulift) :
      ExtCliffordRule D₁ D₂
  | h2 (col : SpiderColor)
      (C : ZXDiagram.{u} (n + 1) (m + 1)) {D₁ D₂ : ZXDiagram.{u} n m}
      (P₁ : PlugData D₁ C (hEulerDiagram col).ulift)
      (P₂ : PlugData D₂ C hGateDiagram.ulift) :
      ExtCliffordRule D₁ D₂
  | id (col : SpiderColor)
      (C : ZXDiagram.{u} (n + 1) (m + 1)) {D₁ D₂ : ZXDiagram.{u} n m}
      (P₁ : PlugData D₁ C (spiderDiagram col 1 1 0).ulift)
      (P₂ : PlugData D₂ C (idDiagram 1).ulift) :
      ExtCliffordRule D₁ D₂
  | s1 (col : SpiderColor)
      (C : ZXDiagram.{u} (n + 0) (m + 0)) {D₁ D₂ : ZXDiagram.{u} n m}
      (P₁ : PlugData D₁ C (spiderDiagram col 0 0 0).ulift)
      (P₂ : PlugData D₂ C (emptyDiagram 2).ulift) :
      ExtCliffordRule D₁ D₂
  | s2 (col : SpiderColor) (α : ℝ)
      (C : ZXDiagram.{u} (n + 0) (m + 0)) {D₁ D₂ : ZXDiagram.{u} n m}
      (P₁ : PlugData D₁ C (s2Lhs col α).ulift)
      (P₂ : PlugData D₂ C (emptyDiagram (Real.sqrt 2 : ℂ)).ulift) :
      ExtCliffordRule D₁ D₂
  | symm {D₁ D₂ : ZXDiagram.{u} n m} (h : ExtCliffordRule D₁ D₂) :
      ExtCliffordRule D₂ D₁

/-- Every extended Clifford rewrite rule preserves exact linear-map semantics `eval`. -/
theorem ExtCliffordRule.eval_eq {D₁ D₂ : ZXDiagram.{u} n m} (h : ExtCliffordRule D₁ D₂) :
    D₁.eval = D₂.eval := by
  induction h with
  | sp hk col α β _ _ P₁ P₂ =>
    exact P₁.eval_eq_of_sub_eval_eq P₂ (by
      rw [eval_ulift, eval_ulift]; exact eval_spiderPairDiagram col _ _ _ _ _ hk α β)
  | cc col α _ P₁ P₂ =>
    exact P₁.eval_eq_of_sub_eval_eq P₂ (by
      rw [eval_ulift, eval_ulift]; exact eval_hSurroundedSpiderDiagram col _ _ α)
  | pi col b₀ α _ P₁ P₂ =>
    exact P₁.eval_eq_of_sub_eval_eq P₂ (by
      rw [eval_ulift, eval_ulift]; exact eval_piCommLhs_eq_rhs col _ _ b₀ α)
  | sc col _ P₁ P₂ =>
    exact P₁.eval_eq_of_sub_eval_eq P₂ (by
      rw [eval_ulift, eval_ulift]; exact eval_bialgebraSmall_eq_big col _ _)
  | h1 _ P₁ P₂ =>
    exact P₁.eval_eq_of_sub_eval_eq P₂ (by
      rw [eval_ulift, eval_ulift]; exact eval_hCancelDiagram)
  | h2 col _ P₁ P₂ =>
    exact P₁.eval_eq_of_sub_eval_eq P₂ (by
      rw [eval_ulift, eval_ulift]; exact eval_hEulerDiagram col)
  | id col _ P₁ P₂ =>
    exact P₁.eval_eq_of_sub_eval_eq P₂ (by
      rw [eval_ulift, eval_ulift]; exact eval_spider_id col)
  | s1 col _ P₁ P₂ =>
    exact P₁.eval_eq_of_sub_eval_eq P₂ (by
      rw [eval_ulift, eval_ulift]; exact eval_spider_s1 col)
  | s2 col α _ P₁ P₂ =>
    exact P₁.eval_eq_of_sub_eval_eq P₂ (by
      rw [eval_ulift, eval_ulift]; exact eval_s2Lhs col α)
  | symm _ ih => exact ih.symm

/-- **Theorem 4.8 (`thm:ext-clifford-zx-pres`)**: every rule of the extended Clifford ZX-calculus
(Figure 2) preserves `HasZXFlow` in both directions. -/
theorem extCliffordRule_preserves_hasZXFlow {D₁ D₂ : ZXDiagram.{u} n m}
    (h : ExtCliffordRule D₁ D₂) : D₁.HasZXFlow ↔ D₂.HasZXFlow := by
  induction h with
  | sp hk col α β hcl _ P₁ P₂ =>
    exact sp_ext_preserves_hasZXFlow hk col α β hcl P₁ P₂
  | cc col α _ P₁ P₂ =>
    exact cc_preserves_hasZXFlow col α P₁ P₂
  | pi col b₀ α _ P₁ P₂ =>
    exact piComm_preserves_hasZXFlow col b₀ α P₁ P₂
  | sc col _ P₁ P₂ =>
    refine P₁.cliffordReplace_hasZXFlow_of_eval_ne_zero P₂
      ((isClifford_ulift_iff _).mpr (isClifford_bialgebraSmall col _ _))
      ((isClifford_ulift_iff _).mpr (isClifford_bialgebraBig col _ _)) ?_ ?_
    · rw [eval_ulift, eval_ulift]; exact eval_bialgebraSmall_eq_big col _ _
    · rw [eval_ulift]; exact eval_bialgebraSmall_ne_zero col _ _
  | h1 _ P₁ P₂ =>
    refine P₁.cliffordReplace_hasZXFlow_of_eval_ne_zero P₂
      ((isClifford_ulift_iff _).mpr isClifford_hCancelDiagram)
      ((isClifford_ulift_iff _).mpr (isClifford_idDiagram 1)) ?_ ?_
    · rw [eval_ulift, eval_ulift]; exact eval_hCancelDiagram
    · rw [eval_ulift, eval_hCancelDiagram]; exact eval_idDiagram_ne_zero 1
  | h2 col _ P₁ P₂ =>
    refine P₁.cliffordReplace_hasZXFlow_of_eval_ne_zero P₂
      ((isClifford_ulift_iff _).mpr (isClifford_hEulerDiagram col))
      ((isClifford_ulift_iff _).mpr isClifford_hGateDiagram) ?_ ?_
    · rw [eval_ulift, eval_ulift]; exact eval_hEulerDiagram col
    · rw [eval_ulift, eval_hEulerDiagram col]; exact eval_hGateDiagram_ne_zero
  | id col _ P₁ P₂ =>
    refine P₁.cliffordReplace_hasZXFlow_of_eval_ne_zero P₂
      ((isClifford_ulift_iff _).mpr ((isClifford_spiderDiagram_iff col 1 1 0).mpr
        isCliffordPhase_zero))
      ((isClifford_ulift_iff _).mpr (isClifford_idDiagram 1)) ?_ ?_
    · rw [eval_ulift, eval_ulift]; exact eval_spider_id col
    · rw [eval_ulift, eval_spider_id col]; exact eval_idDiagram_ne_zero 1
  | s1 col _ P₁ P₂ =>
    refine P₁.cliffordReplace_hasZXFlow_of_eval_ne_zero P₂
      ((isClifford_ulift_iff _).mpr ((isClifford_spiderDiagram_iff col 0 0 0).mpr
        isCliffordPhase_zero))
      ((isClifford_ulift_iff _).mpr (isClifford_emptyDiagram 2)) ?_ ?_
    · rw [eval_ulift, eval_ulift]; exact eval_spider_s1 col
    · rw [eval_ulift, eval_spider_s1 col]; exact eval_emptyDiagram_ne_zero two_ne_zero
  | s2 col α _ P₁ P₂ =>
    exact s2_preserves_hasZXFlow col α P₁ P₂
  | symm _ ih => exact ih.symm

/-- One Clifford-equivalence step: a diagram isomorphism, an extended Clifford rule (Figure 2), or
replacing a Clifford subdiagram by another Clifford subdiagram with identical linear map `eval` and
identical boundary Pauli web subspace. -/
inductive CliffordStep : ZXDiagram.{u} n m → ZXDiagram.{u} n m → Prop
  | iso {D₁ D₂ : ZXDiagram.{u} n m} (e : DiagramIso D₁ D₂) : CliffordStep D₁ D₂
  | extRule {D₁ D₂ : ZXDiagram.{u} n m} (h : ExtCliffordRule D₁ D₂) : CliffordStep D₁ D₂
  | cliffordSub {p q : ℕ} {C : ZXDiagram.{u} (n + q) (m + p)} {A B : ZXDiagram.{u} p q}
      {D₁ D₂ : ZXDiagram.{u} n m} (P₁ : PlugData D₁ C A) (P₂ : PlugData D₂ C B)
      (hCA : A.IsClifford) (hCB : B.IsClifford) (heval : A.eval = B.eval)
      (hbd : A.boundaryWebSubspace = B.boundaryWebSubspace) : CliffordStep D₁ D₂

/-- Clifford equivalence of ZX-diagrams: the equivalence relation generated by `CliffordStep`. -/
def CliffordEquiv (D₁ D₂ : ZXDiagram.{u} n m) : Prop :=
  Relation.EqvGen CliffordStep D₁ D₂

/-- Reflexivity of `CliffordEquiv`. -/
theorem CliffordEquiv.refl (D : ZXDiagram.{u} n m) : CliffordEquiv D D :=
  Relation.EqvGen.refl D

/-- Symmetry of `CliffordEquiv`. -/
theorem CliffordEquiv.symm {D₁ D₂ : ZXDiagram.{u} n m} (h : CliffordEquiv D₁ D₂) :
    CliffordEquiv D₂ D₁ :=
  Relation.EqvGen.symm _ _ h

/-- Transitivity of `CliffordEquiv`. -/
theorem CliffordEquiv.trans {D₁ D₂ D₃ : ZXDiagram.{u} n m}
    (h₁ : CliffordEquiv D₁ D₂) (h₂ : CliffordEquiv D₂ D₃) : CliffordEquiv D₁ D₃ :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Lift a single `CliffordStep` to `CliffordEquiv`. -/
theorem CliffordEquiv.of_step {D₁ D₂ : ZXDiagram.{u} n m} (h : CliffordStep D₁ D₂) :
    CliffordEquiv D₁ D₂ :=
  Relation.EqvGen.rel _ _ h

/-- Lift an `ExtCliffordRule` to `CliffordEquiv`. -/
theorem CliffordEquiv.of_extRule {D₁ D₂ : ZXDiagram.{u} n m} (h : ExtCliffordRule D₁ D₂) :
    CliffordEquiv D₁ D₂ :=
  CliffordEquiv.of_step (CliffordStep.extRule h)

/-- Lift a `DiagramIso` to `CliffordEquiv`. -/
theorem CliffordEquiv.of_iso {D₁ D₂ : ZXDiagram.{u} n m} (e : DiagramIso D₁ D₂) :
    CliffordEquiv D₁ D₂ :=
  CliffordEquiv.of_step (CliffordStep.iso e)

/-- `CliffordStep` preserves exact linear-map semantics `eval`. -/
theorem CliffordStep.eval_eq {D₁ D₂ : ZXDiagram.{u} n m} (h : CliffordStep D₁ D₂) :
    D₁.eval = D₂.eval := by
  cases h with
  | iso e => exact e.eval_eq
  | extRule hr => exact hr.eval_eq
  | cliffordSub P₁ P₂ _ _ heval _ => exact P₁.eval_eq_of_sub_eval_eq P₂ heval

/-- `CliffordEquiv` preserves exact linear-map semantics `eval`. -/
theorem CliffordEquiv.eval_eq {D₁ D₂ : ZXDiagram.{u} n m} (h : CliffordEquiv D₁ D₂) :
    D₁.eval = D₂.eval := by
  induction h with
  | rel _ _ hs => exact hs.eval_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Theorem 4.8 (equivalence closure)**: Clifford equivalence preserves `HasZXFlow` in both
directions. -/
theorem cliffordEquiv_preserves_hasZXFlow {D₁ D₂ : ZXDiagram.{u} n m}
    (h : CliffordEquiv D₁ D₂) : D₁.HasZXFlow ↔ D₂.HasZXFlow := by
  induction h with
  | rel _ _ hs =>
    cases hs with
    | iso e => exact e.hasZXFlow_iff
    | extRule hr => exact extCliffordRule_preserves_hasZXFlow hr
    | cliffordSub P₁ P₂ hCA hCB _ hbd =>
      exact ⟨P₁.cliffordReplace_hasZXFlow_mp P₂ hCA hCB hbd.le,
        P₂.cliffordReplace_hasZXFlow_mp P₁ hCB hCA hbd.symm.le⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end ZXDiagram

end Papers.arxiv_2603_09580
