module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Skvortsov, Yilin Xia, Ojaswa Garg,
   Shawn Bowers, Bertram Ludäscher, "Diamonds Are Forever: Stabilization Semantics for
   Unrestricted Aggregation and Recursion in Logica", arXiv:2606.02926,
   https://arxiv.org/abs/2606.02926. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Modal.Unimodal.Basic
public import Papers.arxiv_2606_02926.FormalSystems

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Modal Characterization of DO Truth, S4 Modalities, Monotonic Systems, and Positive Datalog

This module formalizes Section 3.6 of Skvortsov et al., *Diamonds Are Forever: Stabilization
Semantics for Unrestricted Aggregation and Recursion in Logica* (`arXiv:2606.02926`), under
standard Lean axioms, reusing `Cslib.Logics.Modal.Unimodal.Basic` for unimodal Kripke frames.

## Main definitions

- `ModalStatement`, `NMFS.ModalSat`: modal language and satisfaction `T ⊩ φ` over a nonmonotonic
  formal system (Definitions `def:modal-statement`, `def:modal-satisfaction`).
- `NMFS.kripkeFrame`, `NMFS.kripkeModel`, `ModalStatement.toCslib`: canonical bridge to
  `Cslib.Logic.Modal.Unimodal` validating S4 axioms K, T, and 4.
- `S4Modality`, `ModalOp`: the seven distinct S4 modalities (Figure 1, `fig:modalities`).
- `NMFS.IsInflationary`, `NMFS.IsOrderMonotone`, `NMFS.IsConfluent`: inflationary systems
  (Definition `def:monotonic-nmfs`) and the order-monotonicity/confluence conditions.
- `PositiveDatalogRule`, `PositiveDatalogProgram`: positive Datalog programs, their immediate
  consequence operator, and their Logica per-predicate NMFS.

## Main results

- `NMFS.obs_bdb`: `t` is a DO theorem iff `A ⊩ □◇□ t` (Observation `obs:bdb`).
- `s4_modality_collapse` and `s4_modality_hasse`: collapse of arbitrary S4 modality chains to
  seven modalities and all eight implications of Figure 1 (`fig:modalities`).
- `obs_monotonic_counterexample`: finite 2-atom inflationary system disproving literal
  `A ⊩ ◇t ↔ A ⊩ □◇□ t` under inflationarity alone (`main.tex:469-478`).
- `NMFS.obs_inflationary_diamond_iff_diamond_box`: under inflationarity alone,
  `A ⊩ ◇t ↔ A ⊩ ◇□ t`.
- `NMFS.obs_monotonic_iff` and `NMFS.obs_monotonic_iff_of_isConfluent`: sharp repairs of
  `A ⊩ ◇t ↔ A ⊩ □◇□ t` under inflationarity + order-monotonicity (or confluence).
- `PositiveDatalogProgram.cor_datalog`: DO semantics coincides with classical least-fixpoint
  semantics for positive Datalog programs (Corollary `cor:datalog`).
-/

public section

namespace Papers.arxiv_2606_02926

universe u v

/-! ### 1. Modal Statements and Kripke Satisfaction (Section 3.6) -/

/-- Modal statements over a formula type `H` (Definition `def:modal-statement`,
`main.tex:436-444`). -/
inductive ModalStatement (H : Type u) where
  /-- Positive atomic formula `h`. -/
  | atom (h : H)
  /-- Negated atomic formula `¬h`. -/
  | negAtom (h : H)
  /-- Necessity modality `□φ`. -/
  | box (φ : ModalStatement H)
  /-- Possibility modality `◇φ`. -/
  | diamond (φ : ModalStatement H)

/-- Embedding of `ModalStatement H` into `Cslib.Logic.Modal.Unimodal.Proposition H`. -/
def ModalStatement.toCslib {H : Type u} :
    ModalStatement H → Cslib.Logic.Modal.Unimodal.Proposition H
  | .atom h => .atom h
  | .negAtom h => .not (.atom h)
  | .box φ => Cslib.Logic.HasBox.box φ.toCslib
  | .diamond φ => Cslib.Logic.HasDiamond.diamond φ.toCslib

namespace NMFS

variable {H : Type u} (S : NMFS H)

/-- Modal satisfaction `T ⊩ φ` at a set of formulas `T` in a nonmonotonic formal system `S`
(Definition `def:modal-satisfaction`, `main.tex:446-456`). -/
def ModalSat (T : Set H) : ModalStatement H → Prop
  | .atom h => h ∈ T
  | .negAtom h => h ∉ T
  | .box φ => ∀ T', S.Reachable T T' → ModalSat T' φ
  | .diamond φ => ∃ T', S.Reachable T T' ∧ ModalSat T' φ

/-- Satisfaction of an atomic modal statement `h`. -/
@[simp]
theorem modalSat_atom (T : Set H) (h : H) : S.ModalSat T (.atom h) ↔ h ∈ T :=
  Iff.rfl

/-- Satisfaction of a negated atomic modal statement `¬h`. -/
@[simp]
theorem modalSat_negAtom (T : Set H) (h : H) : S.ModalSat T (.negAtom h) ↔ h ∉ T :=
  Iff.rfl

/-- Satisfaction of a box modal statement `□φ`. -/
theorem modalSat_box (T : Set H) (φ : ModalStatement H) :
    S.ModalSat T (.box φ) ↔ ∀ T', S.Reachable T T' → S.ModalSat T' φ :=
  Iff.rfl

/-- Satisfaction of a diamond modal statement `◇φ`. -/
theorem modalSat_diamond (T : Set H) (φ : ModalStatement H) :
    S.ModalSat T (.diamond φ) ↔ ∃ T', S.Reachable T T' ∧ S.ModalSat T' φ :=
  Iff.rfl

/-- The unimodal Kripke frame `(2^H, Reachable)` associated with `S`, using `Cslib`'s unimodal
frame construction (`Cslib.Frame.ofRelation`). -/
@[expose]
def kripkeFrame : Cslib.Frame (Set H) (Cslib.Logic.Modal.τUnimodal H) :=
  Cslib.Frame.ofRelation S.Reachable

/-- The unimodal Kripke model on `S.kripkeFrame` with valuation `v(T, h) ↔ h ∈ T`. -/
@[expose]
def kripkeModel : Cslib.Logic.Modal.Unimodal.Model (Set H) H where
  toFrame := S.kripkeFrame
  v T h := h ∈ T

/-- Accessibility in `S.kripkeFrame` is reflexive (S4 frame condition). -/
theorem kripkeFrame_refl : Std.Refl S.kripkeFrame.rel :=
  ⟨S.reachable_refl⟩

/-- Accessibility in `S.kripkeFrame` is transitive (S4 frame condition). -/
theorem kripkeFrame_trans : IsTrans (Set H) S.kripkeFrame.rel :=
  ⟨fun _ _ _ h₁ h₂ ↦ S.reachable_trans h₁ h₂⟩

open scoped Cslib.Logic Cslib.Logic.Modal Cslib.Logic.InferenceSystem in
/-- The derivation Kripke frame validates the modal S4 axioms K, T, and 4
(`main.tex:486-487`), derived directly from `Cslib.Logic.Modal.Satisfies`. -/
theorem kripkeFrame_s4_axioms (φ₁ φ₂ : Cslib.Logic.Modal.Unimodal.Proposition H) :
    Cslib.Logic.Modal.Axiom S.kripkeFrame⇓(□(φ₁ → φ₂) → (□φ₁ → □φ₂)) ∧
    Cslib.Logic.Modal.Axiom S.kripkeFrame⇓(φ₁ → ◇φ₁) ∧
    Cslib.Logic.Modal.Axiom S.kripkeFrame⇓(◇◇φ₁ → ◇φ₁) := by
  let _ : Std.Refl S.kripkeFrame.rel := S.kripkeFrame_refl
  let _ : IsTrans (Set H) S.kripkeFrame.rel := S.kripkeFrame_trans
  exact ⟨Cslib.Logic.Modal.Satisfies.unimodal_k S.kripkeFrame φ₁ φ₂,
    Cslib.Logic.Modal.Satisfies.unimodal_t S.kripkeFrame φ₁,
    Cslib.Logic.Modal.Satisfies.unimodal_four S.kripkeFrame φ₁⟩

/-- Satisfaction of `ModalStatement` agrees 1:1 with `Cslib.Logic.Modal.Satisfies` on
`S.kripkeModel`. -/
theorem modalSat_iff_cslib (T : Set H) (φ : ModalStatement H) :
    S.ModalSat T φ ↔ Cslib.Logic.Modal.Satisfies S.kripkeModel T φ.toCslib := by
  induction φ generalizing T with
  | atom h =>
    exact Iff.rfl
  | negAtom h =>
    exact Iff.rfl
  | box φ ih =>
    simp only [modalSat_box, ModalStatement.toCslib]
    rw [Cslib.Logic.Modal.derivation_def, Cslib.Logic.Modal.Satisfies.box_iff_forall]
    refine forall₂_congr fun T' _ ↦ ?_
    rw [← Cslib.Logic.Modal.derivation_def]
    exact ih T'
  | diamond φ ih =>
    simp only [modalSat_diamond, ModalStatement.toCslib]
    rw [Cslib.Logic.Modal.derivation_def, Cslib.Logic.Modal.Satisfies.diamond_iff_exists]
    refine exists_congr fun T' ↦ and_congr Iff.rfl ?_
    rw [← Cslib.Logic.Modal.derivation_def]
    exact ih T'

/-- **Observation `obs:bdb`** (`main.tex:460-464`): a formula `t ∈ H` is a theorem of `S`
if and only if `A ⊩ □◇□ t`. -/
theorem obs_bdb (t : H) :
    t ∈ S.theorems ↔ S.ModalSat S.axioms (.box (.diamond (.box (.atom t)))) := by
  rw [S.mem_theorems_iff, S.holds_iff]
  simp only [modalSat_box, modalSat_diamond, modalSat_atom, Set.mem_ofPred_eq,
    S.isState_iff_reachable]

/-- Dual of Observation `obs:bdb` (`main.tex:1185`): `t ∈ H` is an anti-theorem of `S`
if and only if `A ⊩ □◇□ (¬t)`. -/
theorem mem_antiTheorems_iff_bdb_neg (t : H) :
    t ∈ S.antiTheorems ↔ S.ModalSat S.axioms (.box (.diamond (.box (.negAtom t)))) := by
  rw [S.mem_antiTheorems_iff, S.holds_iff]
  simp only [modalSat_box, modalSat_diamond, modalSat_negAtom, Set.mem_ofPred_eq,
    S.isState_iff_reachable]

/-- Characterization of "not an anti-theorem" as the dual modality `◇□◇ t`
(Figure 1 & Glossary, `main.tex:530, 1185-1187`). -/
theorem not_mem_antiTheorems_iff_dbd (t : H) :
    t ∉ S.antiTheorems ↔ S.ModalSat S.axioms (.diamond (.box (.diamond (.atom t)))) := by
  rw [S.mem_antiTheorems_iff_bdb_neg]
  simp only [modalSat_box, modalSat_diamond, modalSat_negAtom, modalSat_atom]
  push Not
  rfl

end NMFS

/-! ### 2. The Seven Distinct S4 Modalities (Figure 1, `main.tex:486-543`) -/

/-- A single unary modal operator (`□` or `◇`). -/
inductive ModalOp where
  /-- Necessity `□`. -/
  | box
  /-- Possibility `◇`. -/
  | diamond
  deriving DecidableEq, Repr

/-- Apply a list of modal operators (leftmost outermost) to a modal statement. -/
def applyModalWord {H : Type u} : List ModalOp → ModalStatement H → ModalStatement H
  | [], φ => φ
  | .box :: w, φ => .box (applyModalWord w φ)
  | .diamond :: w, φ => .diamond (applyModalWord w φ)

/-- The seven distinct modalities of S4 (Figure 1, `fig:modalities`, `main.tex:512-518`). -/
inductive S4Modality where
  /-- Identity modality `t`. -/
  | id
  /-- Necessity `□ t`. -/
  | box
  /-- Possibility `◇ t`. -/
  | diamond
  /-- `□◇ t`. -/
  | boxDiamond
  /-- `◇□ t`. -/
  | diamondBox
  /-- `□◇□ t` (DO theorem). -/
  | bdb
  /-- `◇□◇ t` (not anti-theorem). -/
  | dbd
  deriving DecidableEq, Repr

/-- Apply one of the seven canonical S4 modalities to a modal statement. -/
def S4Modality.apply {H : Type u} : S4Modality → ModalStatement H → ModalStatement H
  | .id, φ => φ
  | .box, φ => .box φ
  | .diamond, φ => .diamond φ
  | .boxDiamond, φ => .box (.diamond φ)
  | .diamondBox, φ => .diamond (.box φ)
  | .bdb, φ => .box (.diamond (.box φ))
  | .dbd, φ => .diamond (.box (.diamond φ))

/-- Composition of a single modal operator with one of the seven canonical S4 modalities. -/
def S4Modality.prepend : ModalOp → S4Modality → S4Modality
  | .box, .id => .box
  | .box, .box => .box
  | .box, .diamond => .boxDiamond
  | .box, .boxDiamond => .boxDiamond
  | .box, .diamondBox => .bdb
  | .box, .bdb => .bdb
  | .box, .dbd => .boxDiamond
  | .diamond, .id => .diamond
  | .diamond, .box => .diamondBox
  | .diamond, .diamond => .diamond
  | .diamond, .boxDiamond => .dbd
  | .diamond, .diamondBox => .diamondBox
  | .diamond, .bdb => .diamondBox
  | .diamond, .dbd => .dbd

/-- Reduction of an arbitrary modal prefix word to one of the seven S4 modalities. -/
def reduceModalWord : List ModalOp → S4Modality
  | [] => .id
  | op :: w => S4Modality.prepend op (reduceModalWord w)

section S4Collapse

variable {H : Type u} (S : NMFS H)

private lemma modalSat_box_box_iff (T : Set H) (φ : ModalStatement H) :
    S.ModalSat T (.box (.box φ)) ↔ S.ModalSat T (.box φ) := by
  simp only [NMFS.modalSat_box]
  constructor
  · intro h T' hT'
    exact h T' hT' T' (S.reachable_refl T')
  · intro h T' hT' T'' hT''
    exact h T'' (S.reachable_trans hT' hT'')

private lemma modalSat_diamond_diamond_iff (T : Set H) (φ : ModalStatement H) :
    S.ModalSat T (.diamond (.diamond φ)) ↔ S.ModalSat T (.diamond φ) := by
  simp only [NMFS.modalSat_diamond]
  constructor
  · rintro ⟨T', h1, T'', h2, hφ⟩
    exact ⟨T'', S.reachable_trans h1 h2, hφ⟩
  · rintro ⟨T', h1, hφ⟩
    exact ⟨T', h1, T', S.reachable_refl T', hφ⟩

private lemma modalSat_box_dbd_iff (T : Set H) (φ : ModalStatement H) :
    S.ModalSat T (.box (.diamond (.box (.diamond φ)))) ↔ S.ModalSat T (.box (.diamond φ)) := by
  simp only [NMFS.modalSat_box, NMFS.modalSat_diamond]
  constructor
  · intro h T₁ h1
    obtain ⟨T₂, h2, hbox⟩ := h T₁ h1
    obtain ⟨T₃, h3, hφ⟩ := hbox T₂ (S.reachable_refl T₂)
    exact ⟨T₃, S.reachable_trans h2 h3, hφ⟩
  · intro h T₁ h1
    exact ⟨T₁, S.reachable_refl T₁, fun T₂ h2 ↦ h T₂ (S.reachable_trans h1 h2)⟩

private lemma modalSat_diamond_bdb_iff (T : Set H) (φ : ModalStatement H) :
    S.ModalSat T (.diamond (.box (.diamond (.box φ)))) ↔ S.ModalSat T (.diamond (.box φ)) := by
  simp only [NMFS.modalSat_box, NMFS.modalSat_diamond]
  constructor
  · rintro ⟨T₁, h1, hbox⟩
    obtain ⟨T₂, h2, hbox2⟩ := hbox T₁ (S.reachable_refl T₁)
    exact ⟨T₂, S.reachable_trans h1 h2, hbox2⟩
  · rintro ⟨T₁, h1, hbox⟩
    exact ⟨T₁, h1, fun T₂ h2 ↦ ⟨T₂, S.reachable_refl T₂,
      fun T₃ h3 ↦ hbox T₃ (S.reachable_trans h2 h3)⟩⟩

private lemma modalSat_prepend_iff (op : ModalOp) (m : S4Modality)
    (T : Set H) (φ : ModalStatement H) :
    S.ModalSat T (applyModalWord [op] (m.apply φ)) ↔
      S.ModalSat T ((S4Modality.prepend op m).apply φ) := by
  cases op <;> cases m
  · exact Iff.rfl
  · exact modalSat_box_box_iff S T φ
  · exact Iff.rfl
  · exact modalSat_box_box_iff S T (.diamond φ)
  · exact Iff.rfl
  · exact modalSat_box_box_iff S T (.diamond (.box φ))
  · exact modalSat_box_dbd_iff S T φ
  · exact Iff.rfl
  · exact Iff.rfl
  · exact modalSat_diamond_diamond_iff S T φ
  · exact Iff.rfl
  · exact modalSat_diamond_diamond_iff S T (.box φ)
  · exact modalSat_diamond_bdb_iff S T φ
  · exact modalSat_diamond_diamond_iff S T (.box (.diamond φ))

/-- **S4 Seven-Modality Collapse** (`main.tex:486-487`, Figure 1): every finite sequence of `□`
and `◇` operators applied to a modal statement is semantically equivalent on every nonmonotonic
formal system to `reduceModalWord w`, one of the seven canonical S4 modalities. -/
theorem s4_modality_collapse (w : List ModalOp) (T : Set H) (φ : ModalStatement H) :
    S.ModalSat T (applyModalWord w φ) ↔ S.ModalSat T ((reduceModalWord w).apply φ) := by
  induction w generalizing T with
  | nil => rfl
  | cons op w ih =>
    have hstep : S.ModalSat T (applyModalWord (op :: w) φ) ↔
        S.ModalSat T (applyModalWord [op] ((reduceModalWord w).apply φ)) := by
      cases op with
      | box =>
        simp only [applyModalWord, NMFS.modalSat_box]
        exact forall₂_congr fun T' _ ↦ ih T'
      | diamond =>
        simp only [applyModalWord, NMFS.modalSat_diamond]
        exact exists_congr fun T' ↦ and_congr Iff.rfl (ih T')
    exact hstep.trans (modalSat_prepend_iff S op (reduceModalWord w) T φ)

/-- **Figure 1 Hasse Lattice of S4 Modalities** (`fig:modalities`, `main.tex:512-522`): all eight
directed implication edges among the seven S4 modalities hold at every state `T`. -/
theorem s4_modality_hasse (T : Set H) (φ : ModalStatement H) :
    (S.ModalSat T (S4Modality.box.apply φ) → S.ModalSat T (S4Modality.bdb.apply φ)) ∧
    (S.ModalSat T (S4Modality.box.apply φ) → S.ModalSat T (S4Modality.id.apply φ)) ∧
    (S.ModalSat T (S4Modality.bdb.apply φ) → S.ModalSat T (S4Modality.diamondBox.apply φ)) ∧
    (S.ModalSat T (S4Modality.bdb.apply φ) → S.ModalSat T (S4Modality.boxDiamond.apply φ)) ∧
    (S.ModalSat T (S4Modality.diamondBox.apply φ) → S.ModalSat T (S4Modality.dbd.apply φ)) ∧
    (S.ModalSat T (S4Modality.boxDiamond.apply φ) → S.ModalSat T (S4Modality.dbd.apply φ)) ∧
    (S.ModalSat T (S4Modality.dbd.apply φ) → S.ModalSat T (S4Modality.diamond.apply φ)) ∧
    (S.ModalSat T (S4Modality.id.apply φ) → S.ModalSat T (S4Modality.diamond.apply φ)) := by
  simp only [S4Modality.apply, NMFS.modalSat_box, NMFS.modalSat_diamond]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h T₁ h1
    exact ⟨T₁, S.reachable_refl T₁, fun T₂ h2 ↦ h T₂ (S.reachable_trans h1 h2)⟩
  · intro h
    exact h T (S.reachable_refl T)
  · intro h
    exact h T (S.reachable_refl T)
  · intro h T₁ h1
    obtain ⟨T₂, h2, hbox⟩ := h T₁ h1
    exact ⟨T₂, h2, hbox T₂ (S.reachable_refl T₂)⟩
  · rintro ⟨T₁, h1, hbox⟩
    exact ⟨T₁, h1, fun T₂ h2 ↦ ⟨T₂, S.reachable_refl T₂, hbox T₂ h2⟩⟩
  · intro h
    exact ⟨T, S.reachable_refl T, h⟩
  · rintro ⟨T₁, h1, hbox⟩
    obtain ⟨T₂, h2, hφ⟩ := hbox T₁ (S.reachable_refl T₁)
    exact ⟨T₂, S.reachable_trans h1 h2, hφ⟩
  · intro h
    exact ⟨T, S.reachable_refl T, h⟩

end S4Collapse

/-! ### 3. Monotonic (Inflationary) Systems, Counterexample, and Sharp Repair -/

namespace NMFS

variable {H : Type u} (S : NMFS H)

/-- A nonmonotonic formal system is inflationary (called *monotonic* in Definition
`def:monotonic-nmfs`, `main.tex:469-472`) if `T ⊆ w(T)` for all `w ∈ W` and all states `T`. -/
def IsInflationary : Prop :=
  ∀ w ∈ S.rules, ∀ T, S.IsState T → T ⊆ w T

/-- Order-monotonicity of rewrite rules on derivation states: `T₁ ⊆ T₂ → w(T₁) ⊆ w(T₂)` for all
`w ∈ W` and derivation states `T₁, T₂`. -/
def IsOrderMonotone : Prop :=
  ∀ w ∈ S.rules, ∀ T₁ T₂, S.IsState T₁ → S.IsState T₂ → T₁ ⊆ T₂ → w T₁ ⊆ w T₂

/-- Directedness (confluence) of derivation states: any two derivation states have a common
reachable extension. -/
def IsConfluent : Prop :=
  ∀ T₁ T₂, S.IsState T₁ → S.IsState T₂ → ∃ T₃, S.Reachable T₁ T₃ ∧ S.Reachable T₂ T₃

/-- In an inflationary system, reachability from any derivation state preserves inclusion. -/
theorem subset_of_reachable_of_isInflationary (hinf : S.IsInflationary)
    {T₁ T₂ : Set H} (hT₁ : S.IsState T₁) (h : S.Reachable T₁ T₂) : T₁ ⊆ T₂ := by
  refine S.reachable_induction (motive := fun U _ ↦ T₁ ⊆ U) Set.Subset.rfl ?_ h
  intro b c hab hbc ih
  rcases S.step_iff.mp hbc with ⟨w, hw, rfl⟩
  exact ih.trans (hinf w hw b (S.isState_of_reachable hT₁ hab))

/-- **Inflationary Equivalence**: under inflationarity (`def:monotonic-nmfs`) alone, derivability
`A ⊩ ◇t` is equivalent to provability `A ⊩ ◇□ t` (though not in general to `A ⊩ □◇□ t`; see
`obs_monotonic_counterexample`). -/
theorem obs_inflationary_diamond_iff_diamond_box (hinf : S.IsInflationary) (t : H) :
    S.ModalSat S.axioms (.diamond (.atom t)) ↔
      S.ModalSat S.axioms (.diamond (.box (.atom t))) := by
  simp only [modalSat_diamond, modalSat_box, modalSat_atom]
  constructor
  · rintro ⟨T, hT, ht⟩
    refine ⟨T, hT, fun T' hTT' ↦ ?_⟩
    exact S.subset_of_reachable_of_isInflationary hinf (S.isState_iff_reachable.mpr hT) hTT' ht
  · rintro ⟨T, hT, hbox⟩
    exact ⟨T, hT, hbox T (S.reachable_refl T)⟩

/-- In a system that is both inflationary and order-monotone on derivation states, any derivation
from `A` to `U` can be replayed from any derivation state `T₁` to reach a superset `V ⊇ U`. -/
theorem exists_reachable_superset_of_isInflationary_isOrderMonotone
    (hinf : S.IsInflationary) (hmono : S.IsOrderMonotone)
    {T₁ U : Set H} (hT₁ : S.IsState T₁) (hU : S.IsState U) :
    ∃ V, S.Reachable T₁ V ∧ U ⊆ V := by
  have hreachU : S.Reachable S.axioms U := S.isState_iff_reachable.mp hU
  refine S.reachable_induction (motive := fun X _ ↦ ∃ V, S.Reachable T₁ V ∧ X ⊆ V) ?_ ?_ hreachU
  · exact ⟨T₁, S.reachable_refl T₁,
      S.subset_of_reachable_of_isInflationary hinf S.isState_axioms
        (S.isState_iff_reachable.mp hT₁)⟩
  · intro b c hab hbc ih
    obtain ⟨V, hT₁V, hbV⟩ := ih
    rcases S.step_iff.mp hbc with ⟨w, hw, rfl⟩
    have hbState : S.IsState b := S.isState_iff_reachable.mpr hab
    have hVState : S.IsState V := S.isState_of_reachable hT₁ hT₁V
    exact ⟨w V, S.reachable_tail hT₁V (S.step_iff.mpr ⟨w, hw, rfl⟩),
      hmono w hw b V hbState hVState hbV⟩

/-- **Observation (Section 3.6, `main.tex:474-478`, repaired with order-monotonicity)**:
in a nonmonotonic formal system that is both inflationary (`def:monotonic-nmfs`) and
order-monotone on derivation states, `A ⊩ ◇t` iff `A ⊩ □◇□ t` for every `t ∈ H`. -/
theorem obs_monotonic_iff (hinf : S.IsInflationary) (hmono : S.IsOrderMonotone) (t : H) :
    S.ModalSat S.axioms (.diamond (.atom t)) ↔
      S.ModalSat S.axioms (.box (.diamond (.box (.atom t)))) := by
  simp only [modalSat_diamond, modalSat_box, modalSat_atom]
  constructor
  · rintro ⟨U, hAU, htU⟩ T₁ hAT₁
    have hT₁ : S.IsState T₁ := S.isState_iff_reachable.mpr hAT₁
    have hU : S.IsState U := S.isState_iff_reachable.mpr hAU
    obtain ⟨V, hT₁V, hUV⟩ :=
      S.exists_reachable_superset_of_isInflationary_isOrderMonotone hinf hmono hT₁ hU
    refine ⟨V, hT₁V, fun W hVW ↦ ?_⟩
    exact S.subset_of_reachable_of_isInflationary hinf
      (S.isState_of_reachable hT₁ hT₁V) hVW (hUV htU)
  · intro h
    obtain ⟨T₂, hAT₂, hbox⟩ := h S.axioms (S.reachable_refl S.axioms)
    exact ⟨T₂, hAT₂, hbox T₂ (S.reachable_refl T₂)⟩

/-- Alternative repair of the Observation at `main.tex:474-478`: inflationarity together with
confluence of derivation states also implies `A ⊩ ◇t ↔ A ⊩ □◇□ t`. -/
theorem obs_monotonic_iff_of_isConfluent (hinf : S.IsInflationary) (hconf : S.IsConfluent) (t : H) :
    S.ModalSat S.axioms (.diamond (.atom t)) ↔
      S.ModalSat S.axioms (.box (.diamond (.box (.atom t)))) := by
  simp only [modalSat_diamond, modalSat_box, modalSat_atom]
  constructor
  · rintro ⟨U, hAU, htU⟩ T₁ hAT₁
    have hT₁ : S.IsState T₁ := S.isState_iff_reachable.mpr hAT₁
    have hU : S.IsState U := S.isState_iff_reachable.mpr hAU
    obtain ⟨V, hT₁V, hUV⟩ := hconf T₁ U hT₁ hU
    have htV : t ∈ V := S.subset_of_reachable_of_isInflationary hinf hU hUV htU
    refine ⟨V, hT₁V, fun W hVW ↦ ?_⟩
    exact S.subset_of_reachable_of_isInflationary hinf (S.isState_of_reachable hT₁ hT₁V) hVW htV
  · intro h
    obtain ⟨T₂, hAT₂, hbox⟩ := h S.axioms (S.reachable_refl S.axioms)
    exact ⟨T₂, hAT₂, hbox T₂ (S.reachable_refl T₂)⟩

end NMFS

/-- **Counterexample to the literal Observation (`main.tex:474-478`) under Definition
`def:monotonic-nmfs` (`main.tex:469-472`) alone**: there exists a finite 2-atom nonmonotonic formal
system whose every rewrite rule is globally inflationary (`∀ w ∈ W, ∀ T, T ⊆ w T`, hence
`IsInflationary`), yet an atom `t` satisfies `A ⊩ ◇t` without satisfying `A ⊩ □◇□ t`. -/
theorem obs_monotonic_counterexample :
    ∃ (S : NMFS (Fin 2)) (t : Fin 2),
      (∀ w ∈ S.rules, ∀ T, T ⊆ w T) ∧
      S.IsInflationary ∧
      S.ModalSat S.axioms (.diamond (.atom t)) ∧
      ¬ S.ModalSat S.axioms (.box (.diamond (.box (.atom t)))) := by
  classical
  let w₀ : Set (Fin 2) → Set (Fin 2) := fun T ↦ if (1 : Fin 2) ∈ T then T else insert 0 T
  let w₁ : Set (Fin 2) → Set (Fin 2) := fun T ↦ if (0 : Fin 2) ∈ T then T else insert 1 T
  let S : NMFS (Fin 2) := ⟨∅, {w₀, w₁}⟩
  have hglob : ∀ w ∈ S.rules, ∀ T, T ⊆ w T := by
    intro w hw T
    rcases hw with rfl | rfl
    · dsimp only [w₀]
      split_ifs
      · exact Set.Subset.rfl
      · exact Set.subset_insert _ _
    · dsimp only [w₁]
      split_ifs
      · exact Set.Subset.rfl
      · exact Set.subset_insert _ _
  have hw₀ : w₀ ∈ S.rules := Or.inl rfl
  have hw₁ : w₁ ∈ S.rules := Or.inr rfl
  have hdiam : S.ModalSat S.axioms (.diamond (.atom (0 : Fin 2))) := by
    rw [NMFS.modalSat_diamond]
    refine ⟨w₀ ∅, S.reachable_rule hw₀, ?_⟩
    simp [w₀]
  have hnbdb : ¬ S.ModalSat S.axioms (.box (.diamond (.box (.atom (0 : Fin 2))))) := by
    intro h
    rw [NMFS.modalSat_box] at h
    have hreach₁ : S.Reachable S.axioms ({(1 : Fin 2)} : Set (Fin 2)) := by
      have hr := S.reachable_rule (T := (∅ : Set (Fin 2))) hw₁
      have heq : w₁ (∅ : Set (Fin 2)) = {(1 : Fin 2)} := by simp [w₁]
      rwa [heq] at hr
    obtain ⟨T₂, h12, hbox⟩ := h {(1 : Fin 2)} hreach₁
    have hfix : ∀ U, S.Reachable ({(1 : Fin 2)} : Set (Fin 2)) U → U = {(1 : Fin 2)} := by
      intro U hU
      refine S.reachable_induction (motive := fun X _ ↦ X = {(1 : Fin 2)}) rfl ?_ hU
      intro b c _ hstep ih
      subst ih
      rcases S.step_iff.mp hstep with ⟨w, hw, rfl⟩
      rcases hw with rfl | rfl
      · simp [w₀]
      · simp [w₁]
    have hT₂eq : T₂ = {(1 : Fin 2)} := hfix T₂ h12
    have h0mem : (0 : Fin 2) ∈ T₂ := hbox T₂ (S.reachable_refl T₂)
    rw [hT₂eq] at h0mem
    simp at h0mem
  exact ⟨S, 0, hglob, fun w hw T _ ↦ hglob w hw T, hdiam, hnbdb⟩

/-! ### 4. Embedding Monotonic Formal Systems into NMFS (`main.tex:471`) -/

namespace FormalSystem

variable {H : Type u} (F : FormalSystem H)

/-- Rewrite rule associated with an inference rule `r ∈ R` and premise tuple `premises`
(`main.tex:471`): `w_{r, t}(T) = T ∪ {r(t)}` when all `t_j ∈ T`, else `T`. -/
noncomputable def ruleRewrite (r : InferenceRule H) (premises : Fin r.arity → H)
    (T : Set H) : Set H :=
  by
    classical
    exact if ∀ j, premises j ∈ T then insert (r.apply premises) T else T

/-- Embedding of a monotonic formal system `(H, A, R)` into a nonmonotonic formal system
`(H, A, W)` (`main.tex:471`). -/
noncomputable def toNMFS : NMFS H where
  axioms := F.axioms
  rules := {w | ∃ r ∈ F.rules, ∃ premises : Fin r.arity → H, w = ruleRewrite r premises}

/-- Every rewrite rule of `F.toNMFS` is inflationary. -/
theorem toNMFS_isInflationary : F.toNMFS.IsInflationary := by
  rintro w ⟨r, _, p, rfl⟩ T _
  dsimp only [ruleRewrite]
  split_ifs
  · exact Set.subset_insert _ _
  · exact Set.Subset.rfl

/-- Every rewrite rule of `F.toNMFS` is order-monotone. -/
theorem toNMFS_isOrderMonotone : F.toNMFS.IsOrderMonotone := by
  rintro w ⟨r, _, p, rfl⟩ T₁ T₂ _ _ hsub
  dsimp only [ruleRewrite]
  split_ifs with h1 h2
  · exact Set.insert_subset_insert hsub
  · exfalso; exact h2 fun j ↦ hsub (h1 j)
  · exact hsub.trans (Set.subset_insert _ _)
  · exact hsub

/-- Reachability in `F.toNMFS` from `F.axioms` coincides with reachability in `F`. -/
theorem toNMFS_reachable_iff {T : Set H} :
    F.toNMFS.Reachable F.axioms T ↔ Relation.ReflTransGen F.Step F.axioms T := by
  constructor
  · intro h
    refine F.toNMFS.reachable_induction
      (motive := fun U _ ↦ Relation.ReflTransGen F.Step F.axioms U) .refl ?_ h
    intro b c _ hstep ih
    rcases F.toNMFS.step_iff.mp hstep with ⟨w, ⟨r, hr, p, rfl⟩, rfl⟩
    dsimp only [ruleRewrite]
    split_ifs with hp
    · exact ih.tail (F.step_iff.mpr ⟨r, hr, p, hp, rfl⟩)
    · exact ih
  · intro h
    induction h with
    | refl => exact F.toNMFS.reachable_refl F.axioms
    | @tail b c _ hstep ih =>
      rcases F.step_iff.mp hstep with ⟨r, hr, p, hp, rfl⟩
      refine F.toNMFS.reachable_tail ih
        (F.toNMFS.step_iff.mpr ⟨ruleRewrite r p, ⟨r, hr, p, rfl⟩, ?_⟩)
      dsimp only [ruleRewrite]
      split_ifs
      rfl

/-- DO theorems of `F.toNMFS` coincide with the monotonic theorems `F.theorems` and the least
fixpoint `F.immediateConsequence.lfp`. -/
theorem toNMFS_mem_theorems_iff (t : H) :
    t ∈ F.toNMFS.theorems ↔ t ∈ F.theorems := by
  rw [F.toNMFS.obs_bdb, ← F.toNMFS.obs_monotonic_iff F.toNMFS_isInflationary
    F.toNMFS_isOrderMonotone]
  simp only [NMFS.modalSat_diamond, NMFS.modalSat_atom]
  change (∃ T', F.toNMFS.Reachable F.axioms T' ∧ t ∈ T') ↔ t ∈ F.theorems
  simp only [F.toNMFS_reachable_iff, F.mem_theorems_iff]
  constructor
  · rintro ⟨T, hT, ht⟩
    obtain ⟨m, seq, hder, hlast⟩ := F.reflTransGen_step_iff_exists_derivation.mp hT
    exact ⟨m, seq, hder, ⟨m, Nat.lt_succ_self m⟩, hlast.symm ▸ ht⟩
  · rintro ⟨m, seq, hder, i, hi⟩
    obtain ⟨h0, hsteps⟩ := F.isDerivation_iff.mp hder
    have hreach : ∀ (k : ℕ) (hk : k ≤ m),
        Relation.ReflTransGen F.Step F.axioms (seq ⟨k, Nat.lt_succ_of_le hk⟩) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [show (⟨0, _⟩ : Fin (m + 1)) = 0 from rfl, h0]
      | succ k ih =>
        intro hk
        exact (ih (Nat.le_of_lt hk)).tail (hsteps k hk)
    exact ⟨seq i, hreach i.1 (Nat.lt_succ_iff.mp i.2), hi⟩

end FormalSystem

/-! ### 5. Positive Datalog Programs and Corollary `cor:datalog` (`main.tex:482-484`) -/

/-- A ground positive Datalog rule `head :- body` (no negation or nonmonotonic aggregation). -/
@[ext]
structure PositiveDatalogRule (H : Type u) where
  /-- Head ground atom of the rule. -/
  head : H
  /-- Finite set of positive body ground atoms. -/
  body : Finset H

/-- A positive Datalog program over predicate symbols `Pred` and Herbrand base `H`, with finitely
many intensional predicates `idbPreds`, an extensional database `edb` disjoint from `idbPreds`,
and a set of positive rules whose heads belong to `idbPreds`. -/
structure PositiveDatalogProgram (Pred : Type u) (H : Type v) where
  /-- Predicate symbol of each ground atom. -/
  predOf : H → Pred
  /-- Extensional database facts. -/
  edb : Set H
  /-- Finite set of intensional predicates defined by the program. -/
  idbPreds : Finset Pred
  /-- Ground positive Datalog rules of the program. -/
  rules : Set (PositiveDatalogRule H)
  /-- EDB facts have extensional (non-IDB) predicates. -/
  edb_disjoint : ∀ h ∈ edb, predOf h ∉ idbPreds
  /-- Every rule head is an intensional predicate. -/
  rule_head_idb : ∀ r ∈ rules, predOf r.head ∈ idbPreds

namespace PositiveDatalogProgram

variable {Pred : Type u} {H : Type v} (P : PositiveDatalogProgram Pred H)

/-- Immediate consequence operator `T_P(S) = EDB ∪ {head | ∃ r ∈ P, body(r) ⊆ S}`. -/
def immediateConsequence : Set H →o Set H where
  toFun S := P.edb ∪ {h | ∃ r ∈ P.rules, r.head = h ∧ ∀ b ∈ r.body, b ∈ S}
  monotone' _ _ hsub h hh := by
    rcases hh with hedb | ⟨r, hr, rfl, hbody⟩
    · exact Or.inl hedb
    · exact Or.inr ⟨r, hr, rfl, fun b hb ↦ hsub (hbody b hb)⟩

/-- Snapshot evaluation of all rules defining intensional predicate `Q`. -/
def evalPred (Q : Pred) (T : Set H) : Set H :=
  {h | P.predOf h = Q ∧ ∃ r ∈ P.rules, r.head = h ∧ ∀ b ∈ r.body, b ∈ T}

/-- The Logica per-predicate rewrite specification (`def:logica-system`) of a positive Datalog
program. -/
def toLogicaSpec : LogicaProgramSpec Pred H where
  predOf := P.predOf
  edb := P.edb
  idbPreds := (P.idbPreds : Set Pred)
  evalPred := P.evalPred
  evalPred_pred _ _ _ h := h.1

/-- The nonmonotonic formal system of a positive Datalog program under Logica's per-predicate
rewrite semantics (`def:logica-system`). -/
def toNMFS : NMFS H :=
  P.toLogicaSpec.toNMFS

private lemma evalPred_mono (Q : Pred) {T₁ T₂ : Set H} (hsub : T₁ ⊆ T₂) :
    P.evalPred Q T₁ ⊆ P.evalPred Q T₂ := by
  rintro h ⟨hQ, r, hr, rfl, hbody⟩
  exact ⟨hQ, r, hr, rfl, fun b hb ↦ hsub (hbody b hb)⟩

private lemma rewritePred_mono (Q : Pred) {T₁ T₂ : Set H} (hsub : T₁ ⊆ T₂) :
    P.toLogicaSpec.rewritePred Q T₁ ⊆ P.toLogicaSpec.rewritePred Q T₂ := by
  intro h hh
  rw [P.toLogicaSpec.mem_rewritePred_iff] at hh ⊢
  rcases hh with ⟨hT, hne⟩ | heval
  · exact Or.inl ⟨hsub hT, hne⟩
  · exact Or.inr (P.evalPred_mono Q hsub heval)

/-- Every per-predicate rewrite rule of a positive Datalog program is order-monotone. -/
theorem toNMFS_isOrderMonotone : P.toNMFS.IsOrderMonotone := by
  intro w hw T₁ T₂ _ _ hsub
  rcases P.toLogicaSpec.mem_toNMFS_rules_iff.mp hw with ⟨Q, _, rfl⟩
  exact P.rewritePred_mono Q hsub

/-- State invariant: in every derivation state `T` of a positive Datalog program, every derived
IDB atom of predicate `Q` is already derivable by `evalPred Q T`. -/
private lemma state_idb_subset_evalPred {T : Set H} (hT : P.toNMFS.IsState T) :
    ∀ Q ∈ P.idbPreds, ∀ h ∈ T, P.predOf h = Q → h ∈ P.evalPred Q T := by
  have hreach := P.toNMFS.isState_iff_reachable.mp hT
  refine P.toNMFS.reachable_induction
    (motive := fun U _ ↦ ∀ Q ∈ P.idbPreds, ∀ h ∈ U, P.predOf h = Q → h ∈ P.evalPred Q U)
    ?_ ?_ hreach
  · intro Q hQ h hh hpred
    have hh' : h ∈ P.edb := by
      change h ∈ P.toLogicaSpec.toNMFS.axioms at hh
      rwa [LogicaProgramSpec.toNMFS_axioms] at hh
    exact absurd (hpred ▸ hQ) (P.edb_disjoint h hh')
  · intro b c _ hstep ih
    rcases P.toNMFS.step_iff.mp hstep with ⟨w, hw, rfl⟩
    rcases P.toLogicaSpec.mem_toNMFS_rules_iff.mp hw with ⟨R, hR, rfl⟩
    have hbc : b ⊆ P.toLogicaSpec.rewritePred R b := by
      intro x hx
      rw [P.toLogicaSpec.mem_rewritePred_iff]
      by_cases hxR : P.predOf x = R
      · exact Or.inr (ih R hR x hx hxR)
      · exact Or.inl ⟨hx, hxR⟩
    intro Q hQ h hh hpred
    rw [P.toLogicaSpec.mem_rewritePred_iff] at hh
    rcases hh with ⟨hb, _⟩ | heval
    · exact P.evalPred_mono Q hbc (ih Q hQ h hb hpred)
    · have hRQ : R = Q := (P.toLogicaSpec.evalPred_pred R b h heval).symm.trans hpred
      subst hRQ
      exact P.evalPred_mono R hbc heval

/-- Every per-predicate rewrite rule of a positive Datalog program is inflationary on all
derivation states (`main.tex:480`). -/
theorem toNMFS_isInflationary : P.toNMFS.IsInflationary := by
  intro w hw T hT h hh
  rcases P.toLogicaSpec.mem_toNMFS_rules_iff.mp hw with ⟨R, hR, rfl⟩
  rw [P.toLogicaSpec.mem_rewritePred_iff]
  by_cases hpred : P.predOf h = R
  · exact Or.inr (P.state_idb_subset_evalPred hT R hR h hh hpred)
  · exact Or.inl ⟨hh, hpred⟩

/-- Every derivation state of a positive Datalog program is contained in `lfp(T_P)`. -/
theorem state_subset_lfp {T : Set H} (hT : P.toNMFS.IsState T) :
    T ⊆ P.immediateConsequence.lfp := by
  have hreach := P.toNMFS.isState_iff_reachable.mp hT
  refine P.toNMFS.reachable_induction (motive := fun U _ ↦ U ⊆ P.immediateConsequence.lfp)
    ?_ ?_ hreach
  · intro h hh
    have hh' : h ∈ P.edb := by
      change h ∈ P.toLogicaSpec.toNMFS.axioms at hh
      rwa [LogicaProgramSpec.toNMFS_axioms] at hh
    rw [← P.immediateConsequence.map_lfp]
    exact Or.inl hh'
  · intro b c _ hstep ih
    rcases P.toNMFS.step_iff.mp hstep with ⟨w, hw, rfl⟩
    rcases P.toLogicaSpec.mem_toNMFS_rules_iff.mp hw with ⟨R, _, rfl⟩
    intro h hh
    rw [P.toLogicaSpec.mem_rewritePred_iff] at hh
    rcases hh with ⟨hb, _⟩ | ⟨_, r, hr, rfl, hbody⟩
    · exact ih hb
    · rw [← P.immediateConsequence.map_lfp]
      exact Or.inr ⟨r, hr, rfl, fun x hx ↦ ih (hbody x hx)⟩

/-- Applying all IDB predicate rewrites in a finite list reaches a state containing
`evalPred Q T` for every `Q` in the list, while preserving `T`. -/
private lemma exists_reachable_cover_list (preds : List Pred) (hpreds : ∀ Q ∈ preds, Q ∈ P.idbPreds)
    {T : Set H} (hT : P.toNMFS.IsState T) :
    ∃ T', P.toNMFS.Reachable T T' ∧ T ⊆ T' ∧ ∀ Q ∈ preds, P.evalPred Q T ⊆ T' := by
  induction preds generalizing T with
  | nil =>
    exact ⟨T, P.toNMFS.reachable_refl T, Set.Subset.rfl, fun _ h ↦ nomatch h⟩
  | cons Q rest ih =>
    have hQ : Q ∈ P.idbPreds := hpreds Q List.mem_cons_self
    have hwQ : P.toLogicaSpec.rewritePred Q ∈ P.toNMFS.rules :=
      P.toLogicaSpec.mem_toNMFS_rules_iff.mpr ⟨Q, hQ, rfl⟩
    have hstep : P.toNMFS.Reachable T (P.toLogicaSpec.rewritePred Q T) :=
      P.toNMFS.reachable_rule hwQ
    have hT₁ : P.toNMFS.IsState (P.toLogicaSpec.rewritePred Q T) :=
      P.toNMFS.isState_of_reachable hT hstep
    have hTT₁ : T ⊆ P.toLogicaSpec.rewritePred Q T :=
      P.toNMFS_isInflationary _ hwQ T hT
    obtain ⟨T', hT₁T', hT₁sub, hrest⟩ :=
      ih (fun R hR ↦ hpreds R (List.mem_cons_of_mem Q hR)) hT₁
    refine ⟨T', P.toNMFS.reachable_trans hstep hT₁T', hTT₁.trans hT₁sub, fun R hR ↦ ?_⟩
    rcases List.mem_cons.mp hR with rfl | hRrest
    · intro x hx
      exact hT₁sub (P.toLogicaSpec.mem_rewritePred_iff.mpr (Or.inr hx))
    · exact (P.evalPred_mono R hTT₁).trans (hrest R hRrest)

/-- For every `k : ℕ`, the `k`-th iterate `T_P^[k](∅)` is contained in some reachable state. -/
private lemma exists_state_superset_iterate (k : ℕ) :
    ∃ T, P.toNMFS.IsState T ∧ P.immediateConsequence^[k] ∅ ⊆ T := by
  induction k with
  | zero =>
    refine ⟨P.toNMFS.axioms, P.toNMFS.isState_axioms, Set.empty_subset _⟩
  | succ k ih =>
    obtain ⟨T, hT, hsub⟩ := ih
    obtain ⟨T', hTT', _, hcov⟩ :=
      P.exists_reachable_cover_list P.idbPreds.toList
        (fun Q hQ ↦ Finset.mem_toList.mp hQ) hT
    refine ⟨T', P.toNMFS.isState_of_reachable hT hTT', ?_⟩
    rw [Function.iterate_succ_apply']
    intro h hh
    rcases hh with hedb | ⟨r, hr, rfl, hbody⟩
    · exact P.toLogicaSpec.edb_mem_of_isState P.edb_disjoint
        (P.toNMFS.isState_of_reachable hT hTT') hedb
    · have hQ : P.predOf r.head ∈ P.idbPreds := P.rule_head_idb r hr
      exact hcov (P.predOf r.head) (Finset.mem_toList.mpr hQ)
        ⟨rfl, r, hr, rfl, fun b hb ↦ hsub (hbody b hb)⟩

/-- Scott continuity of `P.immediateConsequence`: `lfp(T_P) = ⋃ k, T_P^[k](∅)`. -/
theorem lfp_eq_iUnion_iterate :
    P.immediateConsequence.lfp = ⋃ k : ℕ, P.immediateConsequence^[k] ∅ := by
  apply Set.Subset.antisymm
  · refine OrderHom.lfp_le _ ?_
    rintro h (hedb | ⟨r, hr, rfl, hbody⟩)
    · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      exact Or.inl hedb
    · classical
      have hidx : ∀ b ∈ r.body, ∃ k : ℕ, b ∈ P.immediateConsequence^[k] ∅ := fun b hb ↦
        Set.mem_iUnion.mp (hbody b hb)
      let f : H → ℕ := fun b ↦ if hb : b ∈ r.body then (hidx b hb).choose else 0
      let K : ℕ := r.body.sup f
      have hmono_iter : ∀ {m n : ℕ}, m ≤ n →
          P.immediateConsequence^[m] ∅ ⊆ P.immediateConsequence^[n] ∅ := by
        intro m n hmn
        have hstep : ∀ j, P.immediateConsequence^[j] ∅ ⊆ P.immediateConsequence^[j + 1] ∅ := by
          intro j
          induction j with
          | zero => exact Set.empty_subset _
          | succ j ihj =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            exact P.immediateConsequence.monotone ihj
        induction hmn with
        | refl => exact Set.Subset.rfl
        | step _ ihmn => exact ihmn.trans (hstep _)
      refine Set.mem_iUnion.mpr ⟨K + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      refine Or.inr ⟨r, hr, rfl, fun b hb ↦ ?_⟩
      have hle : f b ≤ K := Finset.le_sup hb
      have hmem : b ∈ P.immediateConsequence^[f b] ∅ := by
        dsimp only [f]
        split_ifs
        exact (hidx b hb).choose_spec
      exact hmono_iter hle hmem
  · refine Set.iUnion_subset fun k ↦ ?_
    induction k with
    | zero => exact Set.empty_subset _
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← P.immediateConsequence.map_lfp]
      exact P.immediateConsequence.monotone ih

/-- **Corollary `cor:datalog`** (`main.tex:482-484`): for positive Datalog programs (without
negation or nonmonotonic aggregation), DO semantics coincides with classical least-fixpoint
semantics: a ground atom `t` is a DO theorem iff `t ∈ lfp(T_P)`. -/
theorem cor_datalog (t : H) :
    t ∈ P.toNMFS.theorems ↔ t ∈ P.immediateConsequence.lfp := by
  rw [P.toNMFS.obs_bdb, ← P.toNMFS.obs_monotonic_iff P.toNMFS_isInflationary
    P.toNMFS_isOrderMonotone]
  simp only [NMFS.modalSat_diamond, NMFS.modalSat_atom]
  constructor
  · rintro ⟨T, hreach, ht⟩
    exact P.state_subset_lfp (P.toNMFS.isState_iff_reachable.mpr hreach) ht
  · intro ht
    rw [P.lfp_eq_iUnion_iterate] at ht
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ht
    obtain ⟨T, hT, hsub⟩ := P.exists_state_superset_iterate k
    exact ⟨T, P.toNMFS.isState_iff_reachable.mp hT, hsub hk⟩

end PositiveDatalogProgram

/-- Non-degenerate intended-domain witness for `PositiveDatalogProgram.cor_datalog`: a 3-node
directed path `0 → 1 → 2` with EDB predicate `edge` (`false`) and recursive IDB predicate `path`
(`true`), verifying that `path(0, 2)` lies in `lfp(T_P)` and is a DO theorem. -/
theorem cor_datalog_witness :
    ∃ P : PositiveDatalogProgram Bool (Bool × Fin 3 × Fin 3),
      P.edb.Nonempty ∧ P.rules.Nonempty ∧
      (true, (0 : Fin 3), (2 : Fin 3)) ∈ P.immediateConsequence.lfp ∧
      (true, (0 : Fin 3), (2 : Fin 3)) ∈ P.toNMFS.theorems := by
  let P : PositiveDatalogProgram Bool (Bool × Fin 3 × Fin 3) :=
    { predOf := Prod.fst
      edb := {(false, 0, 1), (false, 1, 2)}
      idbPreds := {true}
      rules :=
        { ⟨(true, 0, 1), {(false, 0, 1)}⟩,
          ⟨(true, 1, 2), {(false, 1, 2)}⟩,
          ⟨(true, 0, 2), {(true, 0, 1), (false, 1, 2)}⟩ }
      edb_disjoint := by
        rintro h (rfl | rfl) <;> simp
      rule_head_idb := by
        rintro r (rfl | rfl | rfl) <;> simp }
  have h01 : (true, (0 : Fin 3), (1 : Fin 3)) ∈ P.immediateConsequence.lfp := by
    rw [← P.immediateConsequence.map_lfp]
    refine Or.inr ⟨⟨(true, 0, 1), {(false, 0, 1)}⟩, Or.inl rfl, rfl, fun b hb ↦ ?_⟩
    simp only [Finset.mem_singleton] at hb
    subst hb
    rw [← P.immediateConsequence.map_lfp]
    exact Or.inl (Or.inl rfl)
  have h02 : (true, (0 : Fin 3), (2 : Fin 3)) ∈ P.immediateConsequence.lfp := by
    rw [← P.immediateConsequence.map_lfp]
    refine Or.inr ⟨⟨(true, 0, 2), {(true, 0, 1), (false, 1, 2)}⟩,
      Or.inr (Or.inr rfl), rfl, fun b hb ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact h01
    · rw [← P.immediateConsequence.map_lfp]
      exact Or.inl (Or.inr rfl)
  exact ⟨P, ⟨(false, 0, 1), Or.inl rfl⟩,
    ⟨⟨(true, 0, 1), {(false, 0, 1)}⟩, Or.inl rfl⟩, h02, (P.cor_datalog _).mpr h02⟩

end Papers.arxiv_2606_02926
