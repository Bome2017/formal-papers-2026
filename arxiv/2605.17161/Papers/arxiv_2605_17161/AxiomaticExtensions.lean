module

/- Source paper attribution (adapted work):
Andrea De Domenico, Giuseppe Greco, Alessandra Palmigiano, Apostolos Tzimoulis,
"Modular constructive Lyndon interpolation for nondistributive logics",
arXiv:2605.17161v1 (https://arxiv.org/abs/2605.17161).
Copyright © 2026 Andrea De Domenico, Giuseppe Greco, Alessandra Palmigiano,
Apostolos Tzimoulis.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided as-is without warranty (CC BY 4.0 §5).
Adapted into Lean 4 formalization and documentation via AI-assisted authoring;
no endorsement by the authors is implied. -/

public import PaperLib.Logic.ProofTheory.DisplayCalculus.CutElimination
public import PaperLib.Logic.ProofTheory.DisplayCalculus.AlgebraicSemantics
public import Papers.arxiv_2605_17161.BasicInterpolation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Axiomatic Extensions and Interpolation-Safe Structural Rules

Formalization of Corollary 3.9 and Section 4 of De Domenico–Greco–Palmigiano–Tzimoulis:
constructive Lyndon interpolation for basic normal lattice-expansion logics
($\mathbf{L}_{\mathrm{LE}}$), special and interpolation-safe analytic structural rules
(including the two modal reduction examples), constructive Maehara–Lyndon interpolation
preservation for interpolation-safe rules under both sharp repairs (`AllPrimConcl` in
$\mathcal{L}_{\mathrm{LE}}$, and unconditionally in the residuated expansion
$\mathcal{L}_{\mathrm{LE}}^*$), and the main Maehara–Lyndon interpolation theorem for
analytic extensions of $\mathbf{D.LE}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`.

## Main declarations

- `corollary_3_9_lyndon_interpolation_LLE_constructive`,
  `corollary_3_9_lyndon_interpolation_LLE`, `corollary_3_9_lyndon_interpolation_LLE_semantic`.
- `totalMVarOccs`, `IsLeftSpecialRule`, `IsRightSpecialRule`, `IsSpecialRule`,
  `IsInterpolationSafeRule`, `modalSig`, `modalReductionRule`,
  `isInterpolationSafe_modalReductionRule`, `modalReductionRule_equiv_axiom`, `modalNegSig`,
  `modalNegRule`, `isInterpolationSafe_modalNegRule`, `modalNegRule_equiv_axiom`.
- `mstructToStar`, `msequentToStar`, `ruleToStar`, `ruleToStar_allPrimConcl`,
  `isInterpolationSafeRule_ruleToStar`, `cutFreeDerivToStar`, `provableToStar`.
- `proposition_4_2_interpolationSafe_prim`, `proposition_4_2_interpolationSafe_star`,
  `theorem_4_3_maehara_interpolation_prim_constructive`, `theorem_4_3_maehara_interpolation_prim`,
  `theorem_4_3_maehara_interpolation_fullyResiduated`, `theorem_4_3_maehara_interpolation_star`,
  `theorem_4_3_maehara_interpolation_star_of_provable`.

## Source correspondence

- `main.tex` (Section 3.2, Corollary 3.9):
  `corollary_3_9_lyndon_interpolation_LLE{,_constructive,_semantic}`.
- `main.tex` (Section 4, Definition 4.1,
  `def:InterpolationSafeRules`, and modal examples): `totalMVarOccs`, `IsLeftSpecialRule`,
  `IsRightSpecialRule`, `IsSpecialRule`, `IsInterpolationSafeRule`, `modalReductionRule`,
  `modalNegRule`.
- `main.tex` (Section 4, Proposition 4.2, `lem:localmaeeasyr`,
  and Theorem 4.3): `proposition_4_2_interpolationSafe_{prim,star}`,
  `theorem_4_3_maehara_interpolation_{prim_constructive,prim,fullyResiduated}`,
  `theorem_4_3_maehara_interpolation_{star,star_of_provable}`.
-/

public section

universe u v w

namespace Papers.arxiv_2605_17161

open DisplayCalculus

/-! ### Corollary 3.9: Constructive Lyndon Interpolation for $\mathbf{L}_{\mathrm{LE}}$ -/

section LyndonLLE

/-- Effective Lyndon interpolant extracted from a cut-free $\mathbf{D.LE}$-derivation of a formula
sequent `φ ⊢ ψ`, returning a formula `γ` in $\mathcal{L}_{\mathrm{LE}}$ with both derivations in
$\mathbf{L}_{\mathrm{LE}}$ and polarized variable inclusions. -/
noncomputable def corollary_3_9_lyndon_interpolation_LLE_constructive {sig : LESig.{u}}
    {α : Type w} {φ ψ : Formula sig α}
    (d : CutFreeDeriv sig ∅ α (.form .fSort φ, .form .gSort ψ)) :
    { γ : Formula sig α //
      LELogicDeriv sig ∅ φ γ ∧ LELogicDeriv sig ∅ γ ψ ∧
      γ.posVars ⊆ φ.posVars ∩ ψ.posVars ∧ γ.negVars ⊆ φ.negVars ∩ ψ.negVars } :=
  let w := corollary_3_8_local_interpolation_constructive d
  ⟨w.lyndonFormula, by
    obtain ⟨h₁, h₂, hpos, hneg⟩ := (isLyndonInterpolant_iff ..).mp w.isLyndonInterpolant
    simp only [Struct.vars_form] at hpos hneg
    exact ⟨provable_iff_leLogicDeriv_empty.mp h₁, provable_iff_leLogicDeriv_empty.mp h₂,
      hpos, hneg⟩⟩

/-- Constructive Lyndon interpolation for basic normal lattice-expansion logics
($\mathbf{L}_{\mathrm{LE}}$, syntactic form): every derivable sequent `φ ⊢ ψ` admits a Lyndon
interpolant `γ` in $\mathcal{L}_{\mathrm{LE}}$. -/
theorem corollary_3_9_lyndon_interpolation_LLE {sig : LESig.{u}} {α : Type w}
    {φ ψ : Formula sig α} (h : LELogicDeriv sig ∅ φ ψ) :
    ∃ γ : Formula sig α,
      LELogicDeriv sig ∅ φ γ ∧ LELogicDeriv sig ∅ γ ψ ∧
      γ.posVars ⊆ φ.posVars ∩ ψ.posVars ∧ γ.negVars ⊆ φ.negVars ∩ ψ.negVars := by
  obtain ⟨d⟩ := provable_iff_leLogicDeriv_empty.mpr h
  obtain ⟨dcf⟩ := d.cut_elimination
  let res := corollary_3_9_lyndon_interpolation_LLE_constructive dcf
  exact ⟨res.1, res.2⟩

/-- Lyndon interpolation for basic normal lattice-expansion logics ($\mathbf{L}_{\mathrm{LE}}$,
semantic form): every formula sequent valid on all LE-algebras admits a Lyndon interpolant valid on
every LE-algebra. -/
theorem corollary_3_9_lyndon_interpolation_LLE_semantic {sig : LESig.{u}} {α : Type w}
    {φ ψ : Formula sig α}
    (h : ∀ A : LEAlgebra.{u, max u w} sig, ValidFormula A φ ψ) :
    ∃ γ : Formula sig α,
      (∀ A : LEAlgebra.{u, v} sig, ValidFormula A φ γ) ∧
      (∀ A : LEAlgebra.{u, v} sig, ValidFormula A γ ψ) ∧
      γ.posVars ⊆ φ.posVars ∩ ψ.posVars ∧ γ.negVars ⊆ φ.negVars ∩ ψ.negVars := by
  have hd : LELogicDeriv sig ∅ φ ψ := leLogicDeriv_iff_validFormula.mpr fun A _ => h A
  obtain ⟨γ, h₁, h₂, hpos, hneg⟩ := corollary_3_9_lyndon_interpolation_LLE hd
  refine ⟨γ, fun A => leLogicDeriv_sound h₁ A (validAxioms_iff.mpr fun _ hp => False.elim hp),
    fun A => leLogicDeriv_sound h₂ A (validAxioms_iff.mpr fun _ hp => False.elim hp), hpos, hneg⟩

end LyndonLLE

/-! ### Definition 4.1: Special and Interpolation-Safe Analytic Structural Rules -/

section SpecialRules

/-- Total number of structural metavariable occurrences in a metastructure. -/
def totalMVarOccs {sig : LESig.{u}} : {s : SortTag} → MStruct sig s → ℕ
  | _, .mvar _ _ => 1
  | _, .op _ args => ∑ i, totalMVarOccs (args i)

@[simp] theorem totalMVarOccs_mvar {sig : LESig.{u}} (s : SortTag) (id : ℕ) :
    totalMVarOccs (MStruct.mvar (sig := sig) s id) = 1 := by rfl

@[simp] theorem totalMVarOccs_op {sig : LESig.{u}} {s : SortTag} (o : StructOp sig s)
    (args : (i : Fin o.arity) → MStruct sig (s.act (o.ot i))) :
    totalMVarOccs (MStruct.op o args) = ∑ i, totalMVarOccs (args i) := by rfl

/-- Occurrence count of a single metavariable never exceeds `totalMVarOccs`. -/
theorem occCount_le_totalMVarOccs {sig : LESig.{u}} (t : SortTag) (id : ℕ) {s : SortTag}
    (M : MStruct sig s) : M.occCount t id ≤ totalMVarOccs M := by
  induction M with
  | mvar _ _ => simp only [MStruct.occCount_mvar, totalMVarOccs_mvar]; split_ifs <;> omega
  | op _ _ ih =>
    simp only [MStruct.occCount_op, totalMVarOccs_op]
    exact Finset.sum_le_sum fun i _ => ih i

/-- Sum of occurrence counts of two distinct metavariables never exceeds `totalMVarOccs`. -/
theorem occCount_add_le_totalMVarOccs {sig : LESig.{u}} {t₁ t₂ : SortTag} {id₁ id₂ : ℕ}
    (hne : t₁ ≠ t₂ ∨ id₁ ≠ id₂) {s : SortTag} (M : MStruct sig s) :
    M.occCount t₁ id₁ + M.occCount t₂ id₂ ≤ totalMVarOccs M := by
  induction M with
  | mvar _ _ =>
    simp only [MStruct.occCount_mvar, totalMVarOccs_mvar]
    split_ifs with h1 h2 <;> try omega
    exact False.elim (hne.elim (fun ht => ht (h1.1.symm.trans h2.1))
      (fun hi => hi (h1.2.symm.trans h2.2)))
  | op _ _ ih =>
    simp only [MStruct.occCount_op, totalMVarOccs_op, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => ih i

/-- A left-special analytic structural rule has the form
`Π ⊢ Ψ₁, …, Π ⊢ Ψₙ / Π ⊢ Ψ₀` where `Π` is a single $\mathcal{F}$-metavariable not occurring in
any `Ψᵢ` (`0 ≤ i ≤ n`). -/
def IsLeftSpecialRule {sig : LESig.{u}} (r : AnalyticStructuralRule sig) : Prop :=
  ∃ id : ℕ, r.concl.1 = .mvar .fSort id ∧
    (∀ i : Fin r.numPrem, (r.premises i).1 = .mvar .fSort id) ∧
    r.concl.2.occCount .fSort id = 0 ∧
    ∀ i : Fin r.numPrem, (r.premises i).2.occCount .fSort id = 0

@[simp] theorem isLeftSpecialRule_iff {sig : LESig.{u}} (r : AnalyticStructuralRule sig) :
    IsLeftSpecialRule r ↔ ∃ id : ℕ, r.concl.1 = .mvar .fSort id ∧
      (∀ i : Fin r.numPrem, (r.premises i).1 = .mvar .fSort id) ∧
      r.concl.2.occCount .fSort id = 0 ∧
      ∀ i : Fin r.numPrem, (r.premises i).2.occCount .fSort id = 0 := by rfl

/-- A right-special analytic structural rule has the form
`Φ₁ ⊢ Σ, …, Φₙ ⊢ Σ / Φ₀ ⊢ Σ` where `Σ` is a single $\mathcal{G}$-metavariable not occurring in
any `Φᵢ` (`0 ≤ i ≤ n`). -/
def IsRightSpecialRule {sig : LESig.{u}} (r : AnalyticStructuralRule sig) : Prop :=
  ∃ id : ℕ, r.concl.2 = .mvar .gSort id ∧
    (∀ i : Fin r.numPrem, (r.premises i).2 = .mvar .gSort id) ∧
    r.concl.1.occCount .gSort id = 0 ∧
    ∀ i : Fin r.numPrem, (r.premises i).1.occCount .gSort id = 0

@[simp] theorem isRightSpecialRule_iff {sig : LESig.{u}} (r : AnalyticStructuralRule sig) :
    IsRightSpecialRule r ↔ ∃ id : ℕ, r.concl.2 = .mvar .gSort id ∧
      (∀ i : Fin r.numPrem, (r.premises i).2 = .mvar .gSort id) ∧
      r.concl.1.occCount .gSort id = 0 ∧
      ∀ i : Fin r.numPrem, (r.premises i).1.occCount .gSort id = 0 := by rfl

/-- A special analytic structural rule is either left-special or right-special. -/
def IsSpecialRule {sig : LESig.{u}} (r : AnalyticStructuralRule sig) : Prop :=
  IsLeftSpecialRule r ∨ IsRightSpecialRule r

@[simp] theorem isSpecialRule_iff {sig : LESig.{u}} (r : AnalyticStructuralRule sig) :
    IsSpecialRule r ↔ IsLeftSpecialRule r ∨ IsRightSpecialRule r := by rfl

/-- An interpolation-safe analytic structural rule is a special rule in which every non-shared
premise side contains at most one structural metavariable occurrence (and arbitrary zeroary or
unary structural connectives). -/
def IsInterpolationSafeRule {sig : LESig.{u}} (r : AnalyticStructuralRule sig) : Prop :=
  (IsLeftSpecialRule r ∧ ∀ i : Fin r.numPrem, totalMVarOccs (r.premises i).2 ≤ 1) ∨
  (IsRightSpecialRule r ∧ ∀ i : Fin r.numPrem, totalMVarOccs (r.premises i).1 ≤ 1)

@[simp] theorem isInterpolationSafeRule_iff {sig : LESig.{u}} (r : AnalyticStructuralRule sig) :
    IsInterpolationSafeRule r ↔
      (IsLeftSpecialRule r ∧ ∀ i : Fin r.numPrem, totalMVarOccs (r.premises i).2 ≤ 1) ∨
      (IsRightSpecialRule r ∧ ∀ i : Fin r.numPrem, totalMVarOccs (r.premises i).1 ≤ 1) := by rfl

/-- Every interpolation-safe rule is special. -/
theorem IsInterpolationSafeRule.isSpecial {sig : LESig.{u}} {r : AnalyticStructuralRule sig}
    (h : IsInterpolationSafeRule r) : IsSpecialRule r :=
  h.elim (fun hL => Or.inl hL.1) (fun hR => Or.inr hR.1)

end SpecialRules

/-! ### Modal Examples of Interpolation-Safe Rules -/

section ModalExamples

private theorem unary_interp_mono {sig : LESig.{0}} (C : CompleteLEAlgebra.{0, v} sig)
    {s : SortTag} (o : sig.Op s) (har : sig.arity o = 1) {x y : C.Carrier}
    (hxy : orientedLe (SortTag.fSort.act (sig.ot o ⟨0, har ▸ Nat.zero_lt_one⟩)) x y) :
    C.interp o (fun _ => x) ≤ C.interp o (fun _ => y) := by
  have hm := C.interp_mono_coord o ⟨0, har ▸ Nat.zero_lt_one⟩ (fun _ => x) hxy
  have hupd_x : Function.update (fun _ : Fin (sig.arity o) => x)
      ⟨0, har ▸ Nat.zero_lt_one⟩ x = fun _ => x := Function.update_eq_self _ _
  have hupd_y : Function.update (fun _ : Fin (sig.arity o) => x)
      ⟨0, har ▸ Nat.zero_lt_one⟩ y = fun _ => y := funext fun i => by
    rw [show i = ⟨0, har ▸ Nat.zero_lt_one⟩ from Fin.ext (by omega), Function.update_self]
  rwa [hupd_x, hupd_y] at hm

private theorem unary_res_adj {sig : LESig.{0}} (C : CompleteLEAlgebra.{0, v} sig)
    {s : SortTag} (o : sig.Op s) (har : sig.arity o = 1) (hnone : sig.primRes o
      ⟨0, har ▸ Nat.zero_lt_one⟩ = none) (x y : C.Carrier) :
    orientedLe s (C.interp o (fun _ => x)) y ↔
      orientedLe (s.act (sig.ot o ⟨0, har ▸ Nat.zero_lt_one⟩)) x
        (C.interpStructOp (.res o ⟨0, har ▸ Nat.zero_lt_one⟩ hnone) (fun _ => y)) := by
  have h := C.orientedLe_interp_iff_resOp o ⟨0, har ▸ Nat.zero_lt_one⟩ (fun _ => x) y
  have hres : C.interpStructOp (.res o ⟨0, har ▸ Nat.zero_lt_one⟩ hnone) (fun _ => y) =
      C.resOp o ⟨0, har ▸ Nat.zero_lt_one⟩ (fun _ => x) y :=
    (CompleteLEAlgebra.interpStructOp_res C o ⟨0, har ▸ Nat.zero_lt_one⟩ hnone
      (fun _ => y)).trans
      (C.resOp_congr o ⟨0, har ▸ Nat.zero_lt_one⟩
        (fun i hi => absurd (Fin.ext (by omega)) hi) y)
  rwa [hres]

private theorem sum_fin_eq_one {n : ℕ} (h : n = 1) (f : Fin n → ℕ) :
    ∑ i : Fin n, f i = f ⟨0, h ▸ Nat.zero_lt_one⟩ := by subst h; exact Fin.sum_univ_one f

private structure UnarySO {sig : LESig.{0}} (s t : SortTag) where
  op : StructOp sig s
  arity : op.arity = 1
  argSort : s.act (op.ot ⟨0, arity ▸ Nat.zero_lt_one⟩) = t

private def unaryMOp {sig : LESig.{0}} {s t : SortTag} (u : UnarySO (sig := sig) s t)
    (x : MStruct sig t) : MStruct sig s :=
  .op u.op fun i =>
    have hi : i = ⟨0, u.arity ▸ Nat.zero_lt_one⟩ :=
      Fin.ext (by have := i.isLt; have := u.arity; omega)
    hi.symm ▸ u.argSort.symm ▸ x

private theorem occCount_unaryMOp {sig : LESig.{0}} {s t : SortTag} (u : UnarySO (sig := sig) s t)
    (x : MStruct sig t) (v : SortTag) (id : ℕ) :
    (unaryMOp u x).occCount v id = x.occCount v id := by
  rcases u with ⟨so, h, rfl⟩; dsimp only [unaryMOp]; rw [MStruct.occCount_op, sum_fin_eq_one h]

private theorem totalMVarOccs_unaryMOp {sig : LESig.{0}} {s t : SortTag}
    (u : UnarySO (sig := sig) s t) (x : MStruct sig t) :
    totalMVarOccs (unaryMOp u x) = totalMVarOccs x := by
  rcases u with ⟨so, h, rfl⟩; dsimp only [unaryMOp]; rw [totalMVarOccs_op, sum_fin_eq_one h]

private theorem evalMStruct_unaryMOp {sig : LESig.{0}} (C : CompleteLEAlgebra.{0, v} sig)
    (ρ : (v : SortTag) → ℕ → C.Carrier) {s t : SortTag} (u : UnarySO (sig := sig) s t)
    (x : MStruct sig t) :
    evalMStruct C ρ (unaryMOp u x) = C.interpStructOp u.op (fun _ => evalMStruct C ρ x) := by
  rcases u with ⟨so, h, rfl⟩; dsimp only [unaryMOp]; rw [evalMStruct_op]; congr 1; funext i
  have hi : i = ⟨0, h ▸ Nat.zero_lt_one⟩ := Fin.ext (by have := i.isLt; omega)
  subst hi; rfl

private theorem evalFormula_unary_comp {sig : LESig.{0}} (A : LEAlgebra.{0, v} sig)
    (val : Unit → A.Carrier) {s₁ s₂ : SortTag} (o₁ : sig.Op s₁) (o₂ : sig.Op s₂) :
    evalFormula A val (.app o₁ fun _ => .app o₂ fun _ => .atom ()) =
      A.interp o₁ (fun _ => A.interp o₂ (fun _ => val ())) := by
  rw [evalFormula_app]; congr 1; funext _; rw [evalFormula_app]; congr 1; funext _
  exact evalFormula_atom A val ()

/-- Primitive $\mathcal{F}$-connective for basic modal signature `modalSig`: $\Diamond$. -/
inductive ModalFOp : Type 0 | dia deriving DecidableEq
/-- Primitive $\mathcal{G}$-connective for basic modal signature `modalSig`: $\Box$. -/
inductive ModalGOp : Type 0 | box deriving DecidableEq

/-- Basic modal LE-signature with unary monotone `◇` (`fSort`) and unary monotone `□` (`gSort`). -/
@[expose] def modalSig : LESig.{0} where
  Op | .fSort => ModalFOp | .gSort => ModalGOp
  arity := fun {_} _ => 1
  ot := fun {_} _ _ => .pos
  primRes := fun {_} _ _ => none

private abbrev modalDiaOp : modalSig.Op .fSort := .dia
private abbrev modalBoxOp : modalSig.Op .gSort := .box
private abbrev modalDiaResSO : StructOp modalSig .gSort :=
  .res (s := .fSort) modalDiaOp ⟨0, Nat.zero_lt_one⟩ rfl
private def modalBoxU : UnarySO (sig := modalSig) .gSort .gSort := ⟨.prim modalBoxOp, rfl, rfl⟩
private def modalDiaResU : UnarySO (sig := modalSig) .gSort .gSort := ⟨modalDiaResSO, rfl, rfl⟩

/-- The interpolation-safe structural rule `X ⊢ □̌ ■̌ Y / X ⊢ ■̌ □̌ Y` corresponding to the modal
reduction principle `◇ □ p ⊢ □ ◇ p`. -/
def modalReductionRule : AnalyticStructuralRule modalSig where
  numPrem := 1
  premises _ := (.mvar .fSort 0, unaryMOp modalBoxU (unaryMOp modalDiaResU (.mvar .gSort 0)))
  concl := (.mvar .fSort 0, unaryMOp modalDiaResU (unaryMOp modalBoxU (.mvar .gSort 0)))
  concl_linear s id := by
    simp only [MSequent.occCount_mk, occCount_unaryMOp, MStruct.occCount_mvar]
    cases s <;> simp only [reduceCtorEq, false_and, ↓reduceIte] <;> split_ifs <;> omega
  prem_subset_concl i s id h := by
    simpa only [MSequent.occCount_mk, occCount_unaryMOp, MStruct.occCount_mvar] using h

/-- The modal reduction rule `X ⊢ □̌ ■̌ Y / X ⊢ ■̌ □̌ Y` is interpolation-safe. -/
theorem isInterpolationSafe_modalReductionRule :
    IsInterpolationSafeRule modalReductionRule := by
  refine Or.inl ⟨⟨0, rfl, fun _ => rfl, ?_, fun _ => ?_⟩, fun _ => ?_⟩
  · simp [modalReductionRule, occCount_unaryMOp]
  · simp [modalReductionRule, occCount_unaryMOp]
  · simp [modalReductionRule, totalMVarOccs_unaryMOp]

/-- Algebraic correspondence for `modalReductionRule`: on any complete modal LE-algebra,
`modalReductionRule` is valid iff the modal reduction axiom `◇ □ p ⊢ □ ◇ p` is valid. -/
theorem modalReductionRule_equiv_axiom (C : CompleteLEAlgebra.{0, v} modalSig) :
    ValidRule C modalReductionRule ↔
      ValidFormula C.toLEAlgebra
        (.app (s := .fSort) ModalFOp.dia fun _ =>
          .app (s := .gSort) ModalGOp.box fun _ => .atom ())
        (.app (s := .gSort) ModalGOp.box fun _ =>
          .app (s := .fSort) ModalFOp.dia fun _ => .atom ()) := by
  have hadj : ∀ x y : C.Carrier,
      C.interp modalDiaOp (fun _ => x) ≤ y ↔ x ≤ C.interpStructOp modalDiaResSO (fun _ => y) :=
    fun x y => (orientedLe_fSort _ _).symm.trans <|
      (unary_res_adj C modalDiaOp rfl rfl x y).trans (orientedLe_fSort _ _)
  have hpremEval : ∀ (ρ : (s : SortTag) → ℕ → C.Carrier) (i : Fin modalReductionRule.numPrem),
      evalMStruct C ρ (modalReductionRule.premises i).1 = ρ .fSort 0 ∧
      evalMStruct C ρ (modalReductionRule.premises i).2 =
        C.interp modalBoxOp (fun _ => C.interpStructOp modalDiaResSO (fun _ => ρ .gSort 0)) :=
    fun ρ _ => ⟨evalMStruct_mvar C ρ .fSort 0, by
      change evalMStruct C ρ (unaryMOp modalBoxU (unaryMOp modalDiaResU (.mvar .gSort 0))) = _
      rw [evalMStruct_unaryMOp, evalMStruct_unaryMOp, evalMStruct_mvar]
      exact CompleteLEAlgebra.interpStructOp_prim C modalBoxOp _⟩
  have hconcEval : ∀ (ρ : (s : SortTag) → ℕ → C.Carrier),
      evalMStruct C ρ modalReductionRule.concl.1 = ρ .fSort 0 ∧
      evalMStruct C ρ modalReductionRule.concl.2 =
        C.interpStructOp modalDiaResSO (fun _ => C.interp modalBoxOp (fun _ => ρ .gSort 0)) :=
    fun ρ => ⟨evalMStruct_mvar C ρ .fSort 0, by
      change evalMStruct C ρ (unaryMOp modalDiaResU (unaryMOp modalBoxU (.mvar .gSort 0))) = _
      rw [evalMStruct_unaryMOp, evalMStruct_unaryMOp, evalMStruct_mvar]
      exact congrArg (C.interpStructOp modalDiaResSO)
        (funext fun _ => CompleteLEAlgebra.interpStructOp_prim C modalBoxOp _)⟩
  rw [validRule_iff, validFormula_iff]; constructor
  · intro hr val
    let ρ : (s : SortTag) → ℕ → C.Carrier
      | .fSort, _ => C.interp modalBoxOp (fun _ => val ())
      | .gSort, _ => C.interp modalDiaOp (fun _ => val ())
    have hconc := hr ρ fun i => by
      rw [(hpremEval ρ i).1, (hpremEval ρ i).2]
      exact unary_interp_mono C modalBoxOp rfl
        ((orientedLe_fSort _ _).mpr ((hadj (val ()) _).mp le_rfl))
    rw [(hconcEval ρ).1, (hconcEval ρ).2] at hconc
    exact le_of_eq_of_le (evalFormula_unary_comp C.toLEAlgebra val modalDiaOp modalBoxOp) <|
      le_of_le_of_eq ((hadj _ _).mpr hconc)
        (evalFormula_unary_comp C.toLEAlgebra val modalBoxOp modalDiaOp).symm
  · intro hax ρ hprem
    have hp0 := hprem ⟨0, Nat.zero_lt_one⟩
    rw [(hpremEval ρ ⟨0, Nat.zero_lt_one⟩).1, (hpremEval ρ ⟨0, Nat.zero_lt_one⟩).2] at hp0
    rw [(hconcEval ρ).1, (hconcEval ρ).2]
    let by_ := C.interpStructOp modalDiaResSO (fun _ => ρ .gSort 0)
    have h1 := unary_interp_mono C modalDiaOp rfl ((orientedLe_fSort _ _).mpr hp0)
    have h2 := le_of_eq_of_le
      (evalFormula_unary_comp C.toLEAlgebra (fun _ => by_) modalDiaOp modalBoxOp).symm <|
      le_of_le_of_eq (hax (fun _ => by_))
        (evalFormula_unary_comp C.toLEAlgebra (fun _ => by_) modalBoxOp modalDiaOp)
    have h3 := unary_interp_mono C modalBoxOp rfl
      ((orientedLe_fSort _ _).mpr ((hadj by_ (ρ .gSort 0)).mpr le_rfl))
    exact (hadj (ρ .fSort 0) _).mp (h1.trans (h2.trans h3))

/-- Primitive $\mathcal{F}$-connective for `modalNegSig`: $\Diamond$. -/
inductive ModalNegFOp : Type 0 | dia deriving DecidableEq
/-- Primitive $\mathcal{G}$-connectives for `modalNegSig`: $\Box$ and $\neg$. -/
inductive ModalNegGOp : Type 0 | box | neg deriving DecidableEq

/-- LE-signature for modal fundamental logic with unary monotone `◇` (`fSort`), unary monotone
`□` (`gSort`), and unary antitone `¬` (`gSort`). -/
@[expose] def modalNegSig : LESig.{0} where
  Op | .fSort => ModalNegFOp | .gSort => ModalNegGOp
  arity := fun {_} _ => 1
  ot := fun {s} o _ => match s, o with
    | .fSort, .dia => .pos | .gSort, .box => .pos | .gSort, .neg => .dual
  primRes := fun {_} _ _ => none

private abbrev modalNegDia : modalNegSig.Op .fSort := .dia
private abbrev modalNegBox : modalNegSig.Op .gSort := .box
private abbrev modalNegNot : modalNegSig.Op .gSort := .neg
private abbrev modalNegBoxResSO : StructOp modalNegSig .fSort :=
  .res (s := .gSort) modalNegBox ⟨0, Nat.zero_lt_one⟩ rfl
private abbrev modalNegDiaResSO : StructOp modalNegSig .gSort :=
  .res (s := .fSort) modalNegDia ⟨0, Nat.zero_lt_one⟩ rfl
private def modalNegNotU : UnarySO (sig := modalNegSig) .gSort .fSort :=
  ⟨.prim modalNegNot, rfl, rfl⟩
private def modalNegBoxResU : UnarySO (sig := modalNegSig) .fSort .fSort :=
  ⟨modalNegBoxResSO, rfl, rfl⟩
private def modalNegDiaResU : UnarySO (sig := modalNegSig) .gSort .gSort :=
  ⟨modalNegDiaResSO, rfl, rfl⟩

/-- The interpolation-safe structural rule `X ⊢ ¬̌ ◆̂ Y / X ⊢ ■̌ ¬̌ Y` corresponding to the modal
fundamental logic axiom `◇ ¬ p ⊢ ¬ □ p`. -/
def modalNegRule : AnalyticStructuralRule modalNegSig where
  numPrem := 1
  premises _ := (.mvar .fSort 0, unaryMOp modalNegNotU (unaryMOp modalNegBoxResU (.mvar .fSort 1)))
  concl := (.mvar .fSort 0, unaryMOp modalNegDiaResU (unaryMOp modalNegNotU (.mvar .fSort 1)))
  concl_linear s id := by
    simp only [MSequent.occCount_mk, occCount_unaryMOp, MStruct.occCount_mvar]
    cases s <;> split_ifs <;> omega
  prem_subset_concl i s id h := by
    simpa only [MSequent.occCount_mk, occCount_unaryMOp, MStruct.occCount_mvar] using h

/-- The modal fundamental logic rule `X ⊢ ¬̌ ◆̂ Y / X ⊢ ■̌ ¬̌ Y` is interpolation-safe. -/
theorem isInterpolationSafe_modalNegRule : IsInterpolationSafeRule modalNegRule :=
  Or.inl ⟨⟨0, rfl, fun _ => rfl, by simp [modalNegRule, occCount_unaryMOp],
    fun _ => by simp [modalNegRule, occCount_unaryMOp]⟩,
    fun _ => by simp [modalNegRule, totalMVarOccs_unaryMOp]⟩

/-- Algebraic correspondence for `modalNegRule`: on any complete `modalNegSig`-algebra,
`modalNegRule` is valid iff the modal fundamental logic axiom `◇ ¬ p ⊢ ¬ □ p` is valid. -/
theorem modalNegRule_equiv_axiom (C : CompleteLEAlgebra.{0, v} modalNegSig) :
    ValidRule C modalNegRule ↔
      ValidFormula C.toLEAlgebra
        (.app (s := .fSort) ModalNegFOp.dia fun _ =>
          .app (s := .gSort) ModalNegGOp.neg fun _ => .atom ())
        (.app (s := .gSort) ModalNegGOp.neg fun _ =>
          .app (s := .gSort) ModalNegGOp.box fun _ => .atom ()) := by
  have hadjDia : ∀ x y : C.Carrier,
      C.interp modalNegDia (fun _ => x) ≤ y ↔
        x ≤ C.interpStructOp modalNegDiaResSO (fun _ => y) :=
    fun x y => (orientedLe_fSort _ _).symm.trans <|
      (unary_res_adj C modalNegDia rfl rfl x y).trans (orientedLe_fSort _ _)
  have hadjBox : ∀ x y : C.Carrier,
      C.interpStructOp modalNegBoxResSO (fun _ => x) ≤ y ↔
        x ≤ C.interp modalNegBox (fun _ => y) :=
    fun x y => (orientedLe_gSort _ _).symm.trans <|
      (unary_res_adj C modalNegBox rfl rfl y x).symm.trans (orientedLe_gSort _ _)
  have hpremEval : ∀ (ρ : (s : SortTag) → ℕ → C.Carrier) (i : Fin modalNegRule.numPrem),
      evalMStruct C ρ (modalNegRule.premises i).1 = ρ .fSort 0 ∧
      evalMStruct C ρ (modalNegRule.premises i).2 =
        C.interp modalNegNot (fun _ => C.interpStructOp modalNegBoxResSO (fun _ => ρ .fSort 1)) :=
    fun ρ _ => ⟨evalMStruct_mvar C ρ .fSort 0, by
      change evalMStruct C ρ (unaryMOp modalNegNotU (unaryMOp modalNegBoxResU (.mvar .fSort 1))) = _
      rw [evalMStruct_unaryMOp, evalMStruct_unaryMOp, evalMStruct_mvar]
      exact CompleteLEAlgebra.interpStructOp_prim C modalNegNot _⟩
  have hconcEval : ∀ (ρ : (s : SortTag) → ℕ → C.Carrier),
      evalMStruct C ρ modalNegRule.concl.1 = ρ .fSort 0 ∧
      evalMStruct C ρ modalNegRule.concl.2 =
        C.interpStructOp modalNegDiaResSO (fun _ => C.interp modalNegNot (fun _ => ρ .fSort 1)) :=
    fun ρ => ⟨evalMStruct_mvar C ρ .fSort 0, by
      change evalMStruct C ρ (unaryMOp modalNegDiaResU (unaryMOp modalNegNotU (.mvar .fSort 1))) = _
      rw [evalMStruct_unaryMOp, evalMStruct_unaryMOp, evalMStruct_mvar]
      exact congrArg (C.interpStructOp modalNegDiaResSO)
        (funext fun _ => CompleteLEAlgebra.interpStructOp_prim C modalNegNot _)⟩
  rw [validRule_iff, validFormula_iff]; constructor
  · intro hr val
    let ρ : (s : SortTag) → ℕ → C.Carrier
      | .fSort, 0 => C.interp modalNegNot (fun _ => val ())
      | .fSort, _ => C.interp modalNegBox (fun _ => val ())
      | .gSort, _ => ⊥
    have hconc := hr ρ fun i => by
      rw [(hpremEval ρ i).1, (hpremEval ρ i).2]
      exact unary_interp_mono C modalNegNot rfl
        ((orientedLe_gSort _ _).mpr ((hadjBox _ (val ())).mpr le_rfl))
    rw [(hconcEval ρ).1, (hconcEval ρ).2] at hconc
    exact le_of_eq_of_le (evalFormula_unary_comp C.toLEAlgebra val modalNegDia modalNegNot) <|
      le_of_le_of_eq ((hadjDia _ _).mpr hconc)
        (evalFormula_unary_comp C.toLEAlgebra val modalNegNot modalNegBox).symm
  · intro hax ρ hprem
    have hp0 := hprem ⟨0, Nat.zero_lt_one⟩
    rw [(hpremEval ρ ⟨0, Nat.zero_lt_one⟩).1, (hpremEval ρ ⟨0, Nat.zero_lt_one⟩).2] at hp0
    rw [(hconcEval ρ).1, (hconcEval ρ).2]
    let dy := C.interpStructOp modalNegBoxResSO (fun _ => ρ .fSort 1)
    have h1 := unary_interp_mono C modalNegDia rfl ((orientedLe_fSort _ _).mpr hp0)
    have h2 := le_of_eq_of_le
      (evalFormula_unary_comp C.toLEAlgebra (fun _ => dy) modalNegDia modalNegNot).symm <|
      le_of_le_of_eq (hax (fun _ => dy))
        (evalFormula_unary_comp C.toLEAlgebra (fun _ => dy) modalNegNot modalNegBox)
    have h3 := unary_interp_mono C modalNegNot rfl
      ((orientedLe_gSort _ _).mpr ((hadjBox (ρ .fSort 1) dy).mp le_rfl))
    exact (hadjDia (ρ .fSort 0) _).mp (h1.trans (h2.trans h3))

end ModalExamples

/-! ### Lifting Rules and Cut-Free Derivations to $\mathcal{L}_{\mathrm{LE}}^*$ (`sig.star`) -/

section StarLifting

/-- Lift a `sig`-metastructure to a `sig.star`-metastructure by promoting every structural
connective to a primitive proxy. -/
def mstructToStar {sig : LESig.{u}} : {s : SortTag} → MStruct sig s → MStruct sig.star s
  | _, .mvar s id => .mvar s id
  | _, .op o args => .op (.prim o) (fun i => mstructToStar (args i))

@[simp] theorem mstructToStar_mvar {sig : LESig.{u}} (s : SortTag) (id : ℕ) :
    mstructToStar (MStruct.mvar (sig := sig) s id) = .mvar s id := by rfl
@[simp] theorem mstructToStar_op {sig : LESig.{u}} {s : SortTag} (o : StructOp sig s)
    (args : (i : Fin o.arity) → MStruct sig (s.act (o.ot i))) :
    mstructToStar (MStruct.op o args) = .op (.prim o) (fun i => mstructToStar (args i)) := by rfl

/-- Every metastructure lifted to `sig.star` uses only primitive structural proxies. -/
theorem mstructToStar_allPrim {sig : LESig.{u}} {s : SortTag} (M : MStruct sig s) :
    (mstructToStar M).AllPrim := by
  induction M with
  | mvar s id => simp only [mstructToStar_mvar]; exact MStruct.allPrim_mvar s id
  | op o args ih =>
    rw [mstructToStar_op, MStruct.allPrim_op]
    exact ⟨StructOp.isPrim_prim (sig := sig.star) o, ih⟩

@[simp] theorem mstructToStar_occCount {sig : LESig.{u}} (t : SortTag) (id : ℕ) {s : SortTag}
    (M : MStruct sig s) : (mstructToStar M).occCount t id = M.occCount t id := by
  induction M with
  | mvar _ _ => simp [mstructToStar_mvar]
  | op _ _ ih =>
    simp only [mstructToStar_op, MStruct.occCount_op]; exact Finset.sum_congr rfl fun i _ => ih i

@[simp] theorem mstructToStar_totalMVarOccs {sig : LESig.{u}} {s : SortTag} (M : MStruct sig s) :
    totalMVarOccs (mstructToStar M) = totalMVarOccs M := by
  induction M with
  | mvar _ _ => simp [mstructToStar_mvar]
  | op _ _ ih =>
    simp only [mstructToStar_op, totalMVarOccs_op]; exact Finset.sum_congr rfl fun i _ => ih i

/-- Instantiation commutes with `mstructToStar` and `Struct.toStar`. -/
theorem mstructToStar_inst {sig : LESig.{u}} {α : Type w}
    (ρ : (t : SortTag) → ℕ → Struct sig α t) {s : SortTag} (M : MStruct sig s) :
    (mstructToStar M).inst (fun t id => (ρ t id).toStar) = (M.inst ρ).toStar := by
  induction M with
  | mvar _ _ => simp [mstructToStar_mvar]
  | op _ _ ih =>
    simp only [mstructToStar_op, MStruct.inst_op, Struct.toStar_op]
    congr 1; funext i; exact ih i

/-- Lift a `sig`-metasequent to a `sig.star`-metasequent. -/
def msequentToStar {sig : LESig.{u}} (M : MSequent sig) : MSequent sig.star :=
  (mstructToStar M.1, mstructToStar M.2)

@[simp] theorem msequentToStar_mk {sig : LESig.{u}} (Φ : MStruct sig .fSort)
    (Ψ : MStruct sig .gSort) : msequentToStar (Φ, Ψ) = (mstructToStar Φ, mstructToStar Ψ) := by rfl
@[simp] theorem msequentToStar_occCount {sig : LESig.{u}} (t : SortTag) (id : ℕ)
    (M : MSequent sig) : (msequentToStar M).occCount t id = M.occCount t id := by
  rcases M with ⟨Φ, Ψ⟩; simp [msequentToStar]

/-- Lift an analytic structural rule over `sig` to an analytic structural rule over `sig.star`. -/
@[expose] def ruleToStar {sig : LESig.{u}} (r : AnalyticStructuralRule sig) :
    AnalyticStructuralRule sig.star where
  numPrem := r.numPrem
  premises i := msequentToStar (r.premises i)
  concl := msequentToStar r.concl
  concl_linear s id := by simpa using r.concl_linear s id
  prem_subset_concl i s id h := by
    simp only [msequentToStar_occCount] at h ⊢; exact r.prem_subset_concl i s id h

@[simp] theorem ruleToStar_numPrem {sig : LESig.{u}} (r : AnalyticStructuralRule sig) :
    (ruleToStar r).numPrem = r.numPrem := by rfl
@[simp] theorem ruleToStar_premises {sig : LESig.{u}} (r : AnalyticStructuralRule sig)
    (i : Fin r.numPrem) : (ruleToStar r).premises i = msequentToStar (r.premises i) := by rfl
@[simp] theorem ruleToStar_concl {sig : LESig.{u}} (r : AnalyticStructuralRule sig) :
    (ruleToStar r).concl = msequentToStar r.concl := by rfl

/-- Every lifted rule `ruleToStar r` in `sig.star` satisfies `AllPrimConcl` unconditionally. -/
theorem ruleToStar_allPrimConcl {sig : LESig.{u}} (r : AnalyticStructuralRule sig) :
    (ruleToStar r).AllPrimConcl := by
  rw [AnalyticStructuralRule.allPrimConcl_iff]
  exact (MSequent.allPrim_mk _ _).mpr
    ⟨mstructToStar_allPrim r.concl.1, mstructToStar_allPrim r.concl.2⟩

/-- Lifting to `sig.star` preserves `IsLeftSpecialRule`. -/
theorem isLeftSpecialRule_ruleToStar {sig : LESig.{u}} {r : AnalyticStructuralRule sig}
    (h : IsLeftSpecialRule r) : IsLeftSpecialRule (ruleToStar r) := by
  rcases h with ⟨id, h1, h2, h3, h4⟩
  refine ⟨id, ?_, fun i => ?_, ?_, fun i => ?_⟩
  · change mstructToStar r.concl.1 = .mvar .fSort id; rw [h1, mstructToStar_mvar]
  · change mstructToStar (r.premises i).1 = .mvar .fSort id; rw [h2 i, mstructToStar_mvar]
  · change (mstructToStar r.concl.2).occCount .fSort id = 0; simpa using h3
  · change (mstructToStar (r.premises i).2).occCount .fSort id = 0; simpa using h4 i

/-- Lifting to `sig.star` preserves `IsRightSpecialRule`. -/
theorem isRightSpecialRule_ruleToStar {sig : LESig.{u}} {r : AnalyticStructuralRule sig}
    (h : IsRightSpecialRule r) : IsRightSpecialRule (ruleToStar r) := by
  rcases h with ⟨id, h1, h2, h3, h4⟩
  refine ⟨id, ?_, fun i => ?_, ?_, fun i => ?_⟩
  · change mstructToStar r.concl.2 = .mvar .gSort id; rw [h1, mstructToStar_mvar]
  · change mstructToStar (r.premises i).2 = .mvar .gSort id; rw [h2 i, mstructToStar_mvar]
  · change (mstructToStar r.concl.1).occCount .gSort id = 0; simpa using h3
  · change (mstructToStar (r.premises i).1).occCount .gSort id = 0; simpa using h4 i

/-- Lifting to `sig.star` preserves `IsInterpolationSafeRule`. -/
theorem isInterpolationSafeRule_ruleToStar {sig : LESig.{u}} {r : AnalyticStructuralRule sig}
    (h : IsInterpolationSafeRule r) : IsInterpolationSafeRule (ruleToStar r) := by
  rcases h with ⟨hL, hocc⟩ | ⟨hR, hocc⟩
  · exact Or.inl ⟨isLeftSpecialRule_ruleToStar hL, fun i => by
      change totalMVarOccs (mstructToStar (r.premises i).2) ≤ 1; simpa using hocc i⟩
  · exact Or.inr ⟨isRightSpecialRule_ruleToStar hR, fun i => by
      change totalMVarOccs (mstructToStar (r.premises i).1) ≤ 1; simpa using hocc i⟩

private theorem toStar_mkOrientedSeq {sig : LESig.{u}} {α : Type w} {h : SortTag}
    (X : Struct sig α h) (Y : Struct sig α h.flip) :
    ((mkOrientedSeq X Y).1.toStar, (mkOrientedSeq X Y).2.toStar) =
      mkOrientedSeq X.toStar Y.toStar := by cases h <;> rfl

private theorem toStar_mkFormulaSeq {sig : LESig.{u}} {α : Type w} {h : SortTag}
    (X : Struct sig α h) (A : Formula sig α) :
    ((mkFormulaSeq X A).1.toStar, (mkFormulaSeq X A).2.toStar) =
      mkFormulaSeq X.toStar A.toStar :=
  (toStar_mkOrientedSeq X (.form h.flip A)).trans
    (congrArg (mkOrientedSeq X.toStar ·) (Struct.toStar_form h.flip A))

private theorem toStar_heq {sig : LESig.{u}} {α : Type w} {s₁ s₂ : SortTag} (hs : s₁ = s₂)
    {X : Struct sig α s₁} {Y : Struct sig α s₂} (h : HEq X Y) : HEq X.toStar Y.toStar := by
  subst hs; cases eq_of_heq h; rfl

private theorem toStar_resOp_eq {sig : LESig.{u}} {α : Type w} {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o)) (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (Y : Struct sig α s.flip) :
    (Struct.op (sig.resStructOp o k) (resArgs o k args Y)).toStar =
      Struct.op (sig.star.resStructOp (StructOp.prim o) k)
        (resArgs (sig := sig.star) (StructOp.prim o) k (fun i => (args i).toStar) Y.toStar) := by
  have hres : sig.star.resStructOp (StructOp.prim o) k = .prim (sig.resStructOp o k) :=
    sig.star.resStructOp_of_some (StructOp.prim o) k rfl
  rw [Struct.toStar_op]; refine Struct.op_congr hres.symm fun i j hij => ?_
  have hcast : (i.cast (sig.resStructOp_arity o k)).cast (sig.resStructOp_arity o k).symm = i :=
    Fin.ext rfl
  have hot := sig.resStructOp_ot o k (i.cast (sig.resStructOp_arity o k))
  rw [hcast] at hot
  by_cases hik : i.val = k.val
  · have hsort : (OrderType.resSort s (sig.ot o k)).act ((sig.resStructOp o k).ot i) = s.flip := by
      rw [hot, show i.cast (sig.resStructOp_arity o k) = k from Fin.ext hik,
        OrderType.act_resOT_self]
    exact (toStar_heq hsort (resArgs_heq_self o k args Y i hik)).trans
      (resArgs_heq_self (sig := sig.star) (StructOp.prim o) k
        (fun l => (args l).toStar) Y.toStar j (hij.symm.trans hik)).symm
  · have hne : i.cast (sig.resStructOp_arity o k) ≠ k := fun h => hik (congrArg Fin.val h)
    have hsort : (OrderType.resSort s (sig.ot o k)).act ((sig.resStructOp o k).ot i) =
        s.act (sig.ot o (i.cast (sig.resStructOp_arity o k))) := by
      rw [hot, OrderType.act_resOT_ne s (sig.ot o) hne]
    have h1' := toStar_heq hsort (resArgs_heq_ne o k args Y i hik)
    rw [show i.cast (sig.resStructOp_arity o k) =
      j.cast (sig.star.resStructOp_arity (StructOp.prim o) k) from Fin.ext hij] at h1'
    exact h1'.trans (resArgs_heq_ne (sig := sig.star) (StructOp.prim o) k
      (fun l => (args l).toStar) Y.toStar j (fun hjk => hik (hij.trans hjk))).symm

private theorem displayStepToStar {sig : LESig.{u}} {α : Type w} {S₁ S₂ : Sequent sig α}
    (h : DisplayStep sig α S₁ S₂) :
    DisplayStep sig.star α (S₁.1.toStar, S₁.2.toStar) (S₂.1.toStar, S₂.2.toStar) := by
  cases h with
  | fwd o k args Y =>
    have hl := (toStar_mkOrientedSeq (Struct.op (.prim o) args) Y).trans
      (congrArg (mkOrientedSeq · Y.toStar) (Struct.toStar_op (.prim o) args))
    have hr := (toStar_mkOrientedSeq (args k) _).trans
      (congrArg (mkOrientedSeq (args k).toStar ·) (toStar_resOp_eq o k args Y))
    exact hl.symm ▸ hr.symm ▸
      DisplayStep.fwd (sig := sig.star) (StructOp.prim o) k (fun i => (args i).toStar) Y.toStar
  | bwd o k args Y =>
    have hl := (toStar_mkOrientedSeq (Struct.op (.prim o) args) Y).trans
      (congrArg (mkOrientedSeq · Y.toStar) (Struct.toStar_op (.prim o) args))
    have hr := (toStar_mkOrientedSeq (args k) _).trans
      (congrArg (mkOrientedSeq (args k).toStar ·) (toStar_resOp_eq o k args Y))
    exact hl.symm ▸ hr.symm ▸
      DisplayStep.bwd (sig := sig.star) (StructOp.prim o) k (fun i => (args i).toStar) Y.toStar

private theorem msequentToStar_inst {sig : LESig.{u}} {α : Type w}
    (ρ : (t : SortTag) → ℕ → Struct sig α t) (M : MSequent sig) :
    ((M.inst ρ).1.toStar, (M.inst ρ).2.toStar) =
      (msequentToStar M).inst (fun t id => (ρ t id).toStar) := by
  rcases M with ⟨Φ, Ψ⟩; simp [MSequent.inst_mk, mstructToStar_inst]

private theorem toStar_form_app {sig : LESig.{u}} {α : Type w} {s t : SortTag} (o : sig.Op t)
    (A : Fin (sig.arity o) → Formula sig α) :
    (Struct.form s (.app o A)).toStar =
      .form s (.app (sig := sig.star) (StructOp.prim o) fun i => (A i).toStar) :=
  (Struct.toStar_form _ _).trans (congrArg _ (Formula.toStar_app o A))

private theorem toStar_op_form {sig : LESig.{u}} {α : Type w} {s : SortTag} (o : sig.Op s)
    (A : Fin (sig.arity o) → Formula sig α) :
    (Struct.op (.prim o) fun i => .form _ (A i)).toStar =
      .op (sig := sig.star) (.prim (StructOp.prim o)) (fun i => .form _ (A i).toStar) :=
  (Struct.toStar_op (.prim o) _).trans
    (congrArg (Struct.op (.prim (StructOp.prim o))) (funext fun _ => Struct.toStar_form _ _))

/-- Every cut-free derivation in `D.LE + RSet` lifts to a cut-free derivation in
`D.LE* + (ruleToStar '' RSet)`. -/
def cutFreeDerivToStar {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)} {α : Type w} :
    {S : Sequent sig α} → CutFreeDeriv sig RSet α S →
    CutFreeDeriv sig.star (ruleToStar '' RSet) α (S.1.toStar, S.2.toStar)
  | _, .idAtom a => by simp only [Struct.toStar_form, Formula.toStar_atom]; exact .idAtom a
  | _, .display h d => .display (displayStepToStar h) (cutFreeDerivToStar d)
  | _, .topHatW Γ d =>
    .topHatW Γ.toStar (by simpa [Struct.toStar_topHat] using cutFreeDerivToStar d)
  | _, .botCheckW Δ d =>
    .botCheckW Δ.toStar (by simpa [Struct.toStar_botCheck] using cutFreeDerivToStar d)
  | _, .topL d => by
    simpa [Struct.toStar_form, Formula.toStar_top] using
      CutFreeDeriv.topL (by simpa [Struct.toStar_topHat] using cutFreeDerivToStar d)
  | _, .topR Γ => by simp only [Struct.toStar_form, Formula.toStar_top]; exact .topR Γ.toStar
  | _, .botL Δ => by simp only [Struct.toStar_form, Formula.toStar_bot]; exact .botL Δ.toStar
  | _, .botR d => by
    simpa [Struct.toStar_form, Formula.toStar_bot] using
      CutFreeDeriv.botR (by simpa [Struct.toStar_botCheck] using cutFreeDerivToStar d)
  | _, .andL₁ B d => by
    simpa [Struct.toStar_form, Formula.toStar_and] using
      CutFreeDeriv.andL₁ B.toStar (by simpa [Struct.toStar_form] using cutFreeDerivToStar d)
  | _, .andL₂ A d => by
    simpa [Struct.toStar_form, Formula.toStar_and] using
      CutFreeDeriv.andL₂ A.toStar (by simpa [Struct.toStar_form] using cutFreeDerivToStar d)
  | _, .andR d₁ d₂ => by
    simpa [Struct.toStar_form, Formula.toStar_and] using
      CutFreeDeriv.andR (by simpa [Struct.toStar_form] using cutFreeDerivToStar d₁)
        (by simpa [Struct.toStar_form] using cutFreeDerivToStar d₂)
  | _, .orL d₁ d₂ => by
    simpa [Struct.toStar_form, Formula.toStar_or] using
      CutFreeDeriv.orL (by simpa [Struct.toStar_form] using cutFreeDerivToStar d₁)
        (by simpa [Struct.toStar_form] using cutFreeDerivToStar d₂)
  | _, .orR₁ B d => by
    simpa [Struct.toStar_form, Formula.toStar_or] using
      CutFreeDeriv.orR₁ B.toStar (by simpa [Struct.toStar_form] using cutFreeDerivToStar d)
  | _, .orR₂ A d => by
    simpa [Struct.toStar_form, Formula.toStar_or] using
      CutFreeDeriv.orR₂ A.toStar (by simpa [Struct.toStar_form] using cutFreeDerivToStar d)
  | (_, Δ), .fL f A d =>
    (congrArg₂ Prod.mk (toStar_form_app (s := .fSort) f A) rfl).symm ▸
      CutFreeDeriv.fL (sig := sig.star) (StructOp.prim f) (fun i => (A i).toStar)
        (congrArg₂ Prod.mk (toStar_op_form f A) rfl ▸ cutFreeDerivToStar d)
  | _, .fR f A Ξ ds =>
    (congrArg₂ Prod.mk (Struct.toStar_op (.prim f) Ξ) (toStar_form_app (s := .gSort) f A)).symm ▸
      CutFreeDeriv.fR (sig := sig.star) (StructOp.prim f) (fun i => (A i).toStar)
        (fun i => (Ξ i).toStar) fun i => toStar_mkFormulaSeq (Ξ i) (A i) ▸ cutFreeDerivToStar (ds i)
  | _, .gL g A Ξ ds =>
    (congrArg₂ Prod.mk (toStar_form_app (s := .fSort) g A) (Struct.toStar_op (.prim g) Ξ)).symm ▸
      CutFreeDeriv.gL (sig := sig.star) (StructOp.prim g) (fun i => (A i).toStar)
        (fun i => (Ξ i).toStar) fun i => toStar_mkFormulaSeq (Ξ i) (A i) ▸ cutFreeDerivToStar (ds i)
  | (Γ, _), .gR g A d =>
    (congrArg₂ Prod.mk rfl (toStar_form_app (s := .gSort) g A)).symm ▸
      CutFreeDeriv.gR (sig := sig.star) (StructOp.prim g) (fun i => (A i).toStar)
        (congrArg₂ Prod.mk rfl (toStar_op_form g A) ▸ cutFreeDerivToStar d)
  | _, .rule r hr ρ ds =>
    (msequentToStar_inst ρ r.concl).symm ▸
      CutFreeDeriv.rule (ruleToStar r) (Set.mem_image_of_mem ruleToStar hr)
        (fun t id => (ρ t id).toStar) fun i =>
          msequentToStar_inst ρ (r.premises i) ▸ cutFreeDerivToStar (ds i)

/-- Every provable sequent in `D.LE + RSet` lifts to a provable sequent in
`D.LE* + (ruleToStar '' RSet)`. -/
theorem provableToStar {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}
    {S : Sequent sig α} (hp : Provable sig RSet α S) :
    Provable sig.star (ruleToStar '' RSet) α (S.1.toStar, S.2.toStar) := by
  obtain ⟨dcf⟩ := provable_iff_cutFreeProvable.mp hp
  exact ⟨(cutFreeDerivToStar dcf).toDisplayDeriv⟩

end StarLifting

/-! ### Proposition 4.2: Constructive Maehara Preservation for Interpolation-Safe Rules -/

section Prop42

variable {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}

private theorem mseq_inst_eq (ρ : (t : SortTag) → ℕ → Struct sig α t) (M : MSequent sig) :
    M.inst ρ = (M.1.inst ρ, M.2.inst ρ) := by rcases M with ⟨Φ, Ψ⟩; exact MSequent.inst_mk ρ Φ Ψ

private theorem mseq_occCount_eq (t : SortTag) (id : ℕ) (M : MSequent sig) :
    M.occCount t id = M.1.occCount t id + M.2.occCount t id := by
  rcases M with ⟨Φ, Ψ⟩; exact MSequent.occCount_mk t id Φ Ψ

private def mseqSide (M : MSequent sig) : (s : SortTag) → MStruct sig s
  | .fSort => M.1
  | .gSort => M.2

private theorem mseq_inst_oriented (ρ : (t : SortTag) → ℕ → Struct sig α t) (M : MSequent sig)
    (side : SortTag) :
    M.inst ρ = mkOrientedSeq (h := side) ((mseqSide M side).inst ρ)
      ((mseqSide M side.flip).inst ρ) := by cases side <;> exact mseq_inst_eq ρ M

private theorem mseq_occCount_oriented (t : SortTag) (id : ℕ) (M : MSequent sig)
    (side : SortTag) :
    M.occCount t id = (mseqSide M side).occCount t id + (mseqSide M side.flip).occCount t id := by
  cases side
  · exact mseq_occCount_eq t id M
  · exact (mseq_occCount_eq t id M).trans (Nat.add_comm _ _)

private theorem mseq_allPrim_side {M : MSequent sig} (h : M.AllPrim) (side : SortTag) :
    (mseqSide M side).AllPrim := by
  rcases M with ⟨Φ, Ψ⟩; rcases (MSequent.allPrim_mk Φ Ψ).mp h with ⟨h1, h2⟩
  cases side <;> assumption

private theorem occCount_op_pos {s : SortTag} {o : StructOp sig s}
    {args : (i : Fin o.arity) → MStruct sig (s.act (o.ot i))} {t : SortTag} {id : ℕ}
    (i : Fin o.arity) (h : 0 < (args i).occCount t id) :
    0 < (MStruct.op o args).occCount t id := by
  rw [MStruct.occCount_op]
  exact lt_of_lt_of_le h (Finset.single_le_sum (f := fun k => (args k).occCount t id)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

private theorem exists_pos_of_sum_pos {n : ℕ} {f : Fin n → ℕ} (h : 0 < ∑ i, f i) :
    ∃ i, 0 < f i := by
  by_contra hall; push Not at hall
  have := Finset.sum_eq_zero (s := Finset.univ) fun i _ => Nat.eq_zero_of_le_zero (hall i)
  omega

private theorem mstruct_inst_congr {s : SortTag} (M : MStruct sig s)
    {ρ₁ ρ₂ : (t : SortTag) → ℕ → Struct sig α t}
    (h : ∀ t id, 0 < M.occCount t id → ρ₁ t id = ρ₂ t id) : M.inst ρ₁ = M.inst ρ₂ := by
  induction M with
  | mvar u j => rw [MStruct.inst_mvar, MStruct.inst_mvar]; exact h u j (by simp)
  | op o args ih =>
    simp only [MStruct.inst_op]; congr 1; funext i
    exact ih i fun t id hpos => h t id (occCount_op_pos i hpos)

private theorem updVal_self_eq (ρ : (t : SortTag) → ℕ → Struct sig α t) (s : SortTag) (id : ℕ) :
    updVal ρ s id (ρ s id) = ρ := by
  funext t j; by_cases h : t = s ∧ j = id
  · rcases h with ⟨rfl, rfl⟩; simp
  · exact updVal_ne ρ (by by_contra h'; push Not at h'; exact h h') (ρ s id)

private theorem toFormula_op_prim' {s : SortTag} (o : sig.Op s)
    (args : (i : Fin (StructOp.prim o).arity) → MStruct sig (s.act ((StructOp.prim o).ot i)))
    (h : (MStruct.op (.prim o) args).AllPrim) (ρ : (t : SortTag) → ℕ → Formula sig α) :
    (MStruct.op (.prim o) args).toFormula h ρ =
      .app o (fun i => (args i).toFormula (((MStruct.allPrim_op (.prim o) args).mp h).2 i) ρ) :=
  MStruct.toFormula_op_prim o args h ρ

private theorem mstruct_toFormula_vars (pol : OrderType) {s : SortTag} (U : MStruct sig s)
    (hU : U.AllPrim) (γVal : (t : SortTag) → ℕ → Formula sig α) {a : α} :
    a ∈ (U.toFormula hU γVal).vars pol ↔
      ∃ (t : SortTag) (id : ℕ),
        0 < U.occCount t id ∧ a ∈ (γVal t id).vars (pol.mul (SortTag.diff t s)) := by
  induction U generalizing pol with
  | mvar u j =>
    constructor
    · intro ha; exact ⟨u, j, by simp, by simpa using ha⟩
    · rintro ⟨t, k, hpos, ha⟩; simp only [MStruct.occCount_mvar] at hpos
      have ⟨rfl, rfl⟩ : u = t ∧ j = k := by by_contra hne; simp [hne] at hpos
      simpa using ha
  | @op s' o args ih =>
    cases o with
    | res f k hnone =>
      exact False.elim (StructOp.isPrim_res f k hnone ((MStruct.allPrim_op _ _).mp hU).1)
    | prim o =>
      have hpol : ∀ (ε : OrderType) (t : SortTag),
          (pol.mul ε).mul (SortTag.diff t (s'.act ε)) = pol.mul (SortTag.diff t s') := fun ε t => by
        cases pol <;> cases ε <;> cases t <;> cases s' <;> rfl
      simp only [toFormula_op_prim', Formula.vars_app, Set.mem_iUnion]
      constructor
      · rintro ⟨i, ha⟩
        rcases (ih i (pol.mul (sig.ot o i))
          (((MStruct.allPrim_op (.prim o) args).mp hU).2 i)).mp ha with ⟨t, id, hpos, ha'⟩
        have ha'' : a ∈ (γVal t id).vars
            ((pol.mul (sig.ot o i)).mul (SortTag.diff t (s'.act (sig.ot o i)))) := ha'
        rw [hpol (sig.ot o i) t] at ha''
        exact ⟨t, id, occCount_op_pos i hpos, ha''⟩
      · rintro ⟨t, id, hpos, ha⟩
        rw [MStruct.occCount_op] at hpos
        rcases exists_pos_of_sum_pos hpos with ⟨i, hi⟩
        refine ⟨i, (ih i (pol.mul (sig.ot o i))
          (((MStruct.allPrim_op (.prim o) args).mp hU).2 i)).mpr ⟨t, id, hi, ?_⟩⟩
        change a ∈ (γVal t id).vars
          ((pol.mul (sig.ot o i)).mul (SortTag.diff t (s'.act (sig.ot o i))))
        rwa [hpol (sig.ot o i) t]

private theorem mstruct_inst_vars (pol : OrderType)
    (ρ : (t : SortTag) → ℕ → Struct sig α t) {s : SortTag} (U : MStruct sig s) {a : α} :
    a ∈ (U.inst ρ).vars pol ↔
      ∃ (t : SortTag) (id : ℕ),
        0 < U.occCount t id ∧ a ∈ (ρ t id).vars (pol.mul (SortTag.diff t s)) := by
  induction U generalizing pol with
  | mvar u j =>
    constructor
    · intro ha; exact ⟨u, j, by simp, by simpa using ha⟩
    · rintro ⟨t, k, hpos, ha⟩; simp only [MStruct.occCount_mvar] at hpos
      have ⟨rfl, rfl⟩ : u = t ∧ j = k := by by_contra hne; simp [hne] at hpos
      simpa using ha
  | @op s' o args ih =>
    have hpol : ∀ (i : Fin o.arity) (t : SortTag),
        (pol.mul (o.ot i)).mul (SortTag.diff t (s'.act (o.ot i))) =
          pol.mul (SortTag.diff t s') := fun i t => by
      cases pol <;> cases o.ot i <;> cases t <;> cases s' <;> rfl
    simp only [MStruct.inst_op, Struct.vars_op, Set.mem_iUnion]
    constructor
    · rintro ⟨i, ha⟩
      rcases (ih i (pol.mul (o.ot i))).mp ha with ⟨t, id, hpos, ha'⟩
      rw [hpol i t] at ha'; exact ⟨t, id, occCount_op_pos i hpos, ha'⟩
    · rintro ⟨t, id, hpos, ha⟩
      rw [MStruct.occCount_op] at hpos
      rcases exists_pos_of_sum_pos hpos with ⟨i, hi⟩
      exact ⟨i, (ih i (pol.mul (o.ot i))).mpr ⟨t, id, hi, by rwa [hpol i t]⟩⟩

private def cutFree_mstruct_toFormula_left (ρ : (t : SortTag) → ℕ → Struct sig α t)
    (γVal : (t : SortTag) → ℕ → Formula sig α) :
    {s : SortTag} → (U : MStruct sig s) → (hU : U.AllPrim) →
    (∀ (t : SortTag) (id : ℕ), 0 < U.occCount t id →
      CutFreeDeriv sig RSet α (mkFormulaSeq (ρ t id) (γVal t id))) →
    CutFreeDeriv sig RSet α (mkFormulaSeq (U.inst ρ) (U.toFormula hU γVal))
  | s, .mvar _ id, _, hbase => by
    rw [MStruct.inst_mvar, MStruct.toFormula_mvar]; exact hbase s id (by simp)
  | _, .op (.res f k hnone) args, hU, _ =>
    False.elim (StructOp.isPrim_res f k hnone ((MStruct.allPrim_op _ _).mp hU).1)
  | .fSort, .op (.prim f) args, hU, hbase => by
    rw [MStruct.inst_op, toFormula_op_prim']
    exact .fR f
      (fun i => (args i).toFormula (((MStruct.allPrim_op (.prim f) args).mp hU).2 i) γVal)
      (fun i => (args i).inst ρ) fun i =>
        cutFree_mstruct_toFormula_left ρ γVal (args i)
          (((MStruct.allPrim_op (.prim f) args).mp hU).2 i) fun t id hpos =>
            hbase t id (occCount_op_pos i hpos)
  | .gSort, .op (.prim g) args, hU, hbase => by
    rw [MStruct.inst_op, toFormula_op_prim']
    exact .gL g
      (fun i => (args i).toFormula (((MStruct.allPrim_op (.prim g) args).mp hU).2 i) γVal)
      (fun i => (args i).inst ρ) fun i =>
        cutFree_mstruct_toFormula_left ρ γVal (args i)
          (((MStruct.allPrim_op (.prim g) args).mp hU).2 i) fun t id hpos =>
            hbase t id (occCount_op_pos i hpos)

private noncomputable def cutFree_prim_args_step {s : SortTag} (o : sig.Op s)
    (C : SeqCtx sig α s)
    (A B : (i : Fin (StructOp.prim o).arity) → Struct sig α (s.act ((StructOp.prim o).ot i)))
    (hstep : ∀ (k : Fin (StructOp.prim o).arity)
      (C' : SeqCtx sig α (s.act ((StructOp.prim o).ot k))),
      CutFreeDeriv sig RSet α (C'.plug (A k)) → CutFreeDeriv sig RSet α (C'.plug (B k))) :
    (m : ℕ) → (hm : m ≤ (StructOp.prim o).arity) →
    CutFreeDeriv sig RSet α (C.plug (.op (.prim o) A)) →
    CutFreeDeriv sig RSet α (C.plug (.op (.prim o) fun i => if i.val < m then B i else A i))
  | 0, _, d => by simpa using d
  | m + 1, hm, d => by
    let prev := cutFree_prim_args_step o C A B hstep m (Nat.le_of_succ_le hm) d
    let k : Fin (StructOp.prim o).arity := ⟨m, hm⟩
    let rest : (i : Fin (StructOp.prim o).arity) → i ≠ k →
        Struct sig α (s.act ((StructOp.prim o).ot i)) := fun i _ => if i.val < m then B i else A i
    let C' := seqCtxComp C (.op (.prim o) k rest .hole)
    have hplugA : C'.plug (A k) =
        C.plug (.op (.prim o) fun i => if i.val < m then B i else A i) := by
      dsimp only [C']; rw [seqCtxComp_plug, Ctx.plug_op, Ctx.plug_hole]
      congr 1; refine Struct.op_congr rfl fun i j hij => ?_; obtain rfl : i = j := Fin.ext hij
      by_cases hik : i = k
      · subst hik; simp only [↓reduceDIte, k, lt_self_iff_false, ↓reduceIte]; exact HEq.rfl
      · simp only [dite_eq_right_iff.mpr fun h => absurd h hik, rest, heq_eq_eq]
    have hplugB : C'.plug (B k) =
        C.plug (.op (.prim o) fun i => if i.val < m + 1 then B i else A i) := by
      dsimp only [C']; rw [seqCtxComp_plug, Ctx.plug_op, Ctx.plug_hole]
      congr 1; refine Struct.op_congr rfl fun i j hij => ?_; obtain rfl : i = j := Fin.ext hij
      by_cases hik : i = k
      · subst hik; simp only [↓reduceDIte, k, Nat.lt_add_one, ↓reduceIte]; exact HEq.rfl
      · have hne : i.val ≠ m := fun hv => hik (Fin.ext hv)
        have hlt : (i.val < m + 1) ↔ (i.val < m) := by omega
        simp only [dite_eq_right_iff.mpr fun h => absurd h hik, rest, hlt, heq_eq_eq]
    exact hplugB ▸ hstep k C' (hplugA ▸ prev)

private noncomputable def cutFree_prim_args_all {s : SortTag} (o : sig.Op s)
    (C : SeqCtx sig α s)
    (A B : (i : Fin (StructOp.prim o).arity) → Struct sig α (s.act ((StructOp.prim o).ot i)))
    (hstep : ∀ (k : Fin (StructOp.prim o).arity)
      (C' : SeqCtx sig α (s.act ((StructOp.prim o).ot k))),
      CutFreeDeriv sig RSet α (C'.plug (A k)) → CutFreeDeriv sig RSet α (C'.plug (B k)))
    (d : CutFreeDeriv sig RSet α (C.plug (.op (.prim o) A))) :
    CutFreeDeriv sig RSet α (C.plug (.op (.prim o) B)) := by
  have hd := cutFree_prim_args_step o C A B hstep (StructOp.prim o).arity le_rfl d
  have heq : C.plug (.op (.prim o) fun i => if i.val < (StructOp.prim o).arity then B i else A i) =
      C.plug (.op (.prim o) B) := by
    congr 2; funext i; exact ite_eq_left_iff.mpr fun h => absurd i.isLt h
  exact heq ▸ hd

private noncomputable def cutFree_mstruct_toFormula_ctx
    (γVal : (t : SortTag) → ℕ → Formula sig α) :
    {s : SortTag} → (U : MStruct sig s) → (hU : U.AllPrim) → (C : SeqCtx sig α s) →
    CutFreeDeriv sig RSet α (C.plug (U.inst fun t id => .form t (γVal t id))) →
    CutFreeDeriv sig RSet α (C.plug (.form s (U.toFormula hU γVal)))
  | _, .mvar _ _, _, _, d => by rw [MStruct.inst_mvar] at d; rw [MStruct.toFormula_mvar]; exact d
  | _, .op (.res f k hnone) args, hU, _, _ =>
    False.elim (StructOp.isPrim_res f k hnone ((MStruct.allPrim_op _ _).mp hU).1)
  | .fSort, .op (.prim f) args, hU, C, d => by
    rw [MStruct.inst_op] at d; rw [toFormula_op_prim']
    let F : Fin (sig.arity f) → Formula sig α :=
      fun i => (args i).toFormula (((MStruct.allPrim_op (.prim f) args).mp hU).2 i) γVal
    have hconv := cutFree_prim_args_all f C _ (fun i => .form _ (F i))
      (fun k C' => cutFree_mstruct_toFormula_ctx γVal (args k)
        (((MStruct.allPrim_op (.prim f) args).mp hU).2 k) C') d
    exact (CutFreeDeriv.fL f F (hconv.ofDisplayEquiv (display_property C _))).ofDisplayEquiv
      (display_property C _).symm
  | .gSort, .op (.prim g) args, hU, C, d => by
    rw [MStruct.inst_op] at d; rw [toFormula_op_prim']
    let F : Fin (sig.arity g) → Formula sig α :=
      fun i => (args i).toFormula (((MStruct.allPrim_op (.prim g) args).mp hU).2 i) γVal
    have hconv := cutFree_prim_args_all g C _ (fun i => .form _ (F i))
      (fun k C' => cutFree_mstruct_toFormula_ctx γVal (args k)
        (((MStruct.allPrim_op (.prim g) args).mp hU).2 k) C') d
    exact (CutFreeDeriv.gR g F (hconv.ofDisplayEquiv (display_property C _))).ofDisplayEquiv
      (display_property C _).symm

private theorem fin_pair_le_sum {n : ℕ} (f : Fin n → ℕ) {k i : Fin n} (hik : i ≠ k) :
    f k + f i ≤ ∑ l : Fin n, f l := by
  have hle : ∑ l ∈ ({k, i} : Finset (Fin n)), f l ≤ ∑ l : Fin n, f l :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rwa [Finset.sum_pair (Ne.symm hik)] at hle

private def decomposeCtxMStruct (ρ : (t : SortTag) → ℕ → Struct sig α t) :
    {h s : SortTag} → (M : MStruct sig s) → (∀ t j, M.occCount t j ≤ 1) → M.AllPrim →
    (c : Ctx sig α h s) → (X : Struct sig α h) → c.plug X = M.inst ρ →
    PSum
      { p : Σ t : SortTag, ℕ × Ctx sig α h t //
        M.occCount p.1 p.2.1 = 1 ∧
        p.2.2.plug X = ρ p.1 p.2.1 ∧
        ∀ Z : Struct sig α h, M.inst (updVal ρ p.1 p.2.1 (p.2.2.plug Z)) = c.plug Z }
      { U : MStruct sig h //
        U.AllPrim ∧
        X = U.inst ρ ∧
        (∀ t j, U.occCount t j ≤ M.occCount t j) ∧
        ∀ ρ' : (t : SortTag) → ℕ → Struct sig α t,
          (∀ t j, U.occCount t j = 0 → ρ' t j = ρ t j) →
          M.inst ρ' = c.plug (U.inst ρ') }
  | _, _, M, _, hprim, .hole, X, hc =>
    .inr ⟨M, hprim, by simpa only [Ctx.plug_hole] using hc, fun _ _ => le_rfl,
      fun _ _ => (Ctx.plug_hole _).symm⟩
  | _, s, .mvar _ id, _, _, .op o k rest sub, X, hc =>
    .inl ⟨⟨s, id, .op o k rest sub⟩, by simp, by simpa only [MStruct.inst_mvar] using hc,
      fun Z => by simp⟩
  | h, s, .op o' args, hlin, hprim, .op o k rest sub, X, hc => by
    simp only [Ctx.plug_op, MStruct.inst_op] at hc
    have ho : o = o' := (Struct.op.inj hc).1
    subst ho
    have hfun : (fun i => if hi : i = k then hi ▸ sub.plug X else rest i hi) =
        fun i => (args i).inst ρ := eq_of_heq (Struct.op.inj hc).2
    have hsubX : sub.plug X = (args k).inst ρ := by simpa using congrFun hfun k
    have hrest : ∀ i (hi : i ≠ k), rest i hi = (args i).inst ρ := fun i hi => by
      simpa [hi] using congrFun hfun i
    have hlin_k : ∀ t j, (args k).occCount t j ≤ 1 := fun t j =>
      (Finset.single_le_sum (f := fun i => (args i).occCount t j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans (by simpa using hlin t j)
    have hzero_other : ∀ t j, 0 < (args k).occCount t j →
        ∀ i, i ≠ k → (args i).occCount t j = 0 := fun t j hpos i hik => by
      have hsum : ∑ l, (args l).occCount t j ≤ 1 := by simpa using hlin t j
      have htwo := fin_pair_le_sum (fun l => (args l).occCount t j) hik
      omega
    have hprim_k : (args k).AllPrim := ((MStruct.allPrim_op o args).mp hprim).2 k
    exact match decomposeCtxMStruct ρ (args k) hlin_k hprim_k sub X hsubX with
      | .inl ⟨⟨t, id, D⟩, h1_k, hDX, hplugZ_k⟩ =>
        .inl ⟨⟨t, id, D⟩, by
          rw [MStruct.occCount_op, Finset.sum_eq_single k
            (fun i _ hik => hzero_other t id (by rw [h1_k]; omega) i hik)
            (fun hk => absurd (Finset.mem_univ k) hk)]
          exact h1_k, hDX, fun Z => by
          simp only [MStruct.inst_op, Ctx.plug_op]
          refine Struct.op_congr rfl fun i j hij => ?_
          obtain rfl : i = j := Fin.ext hij
          split_ifs with hik
          · subst hik; exact heq_of_eq (hplugZ_k Z)
          · rw [hrest i hik]
            exact heq_of_eq (mstruct_inst_updVal_of_occCount_zero ρ id (D.plug Z) (args i)
              (hzero_other t id (by rw [h1_k]; omega) i hik))⟩
      | .inr ⟨U, hU_prim, hX, hU_occ, hplug'_k⟩ =>
        .inr ⟨U, hU_prim, hX, fun t j => (hU_occ t j).trans (by
          rw [MStruct.occCount_op]
          exact Finset.single_le_sum (f := fun i => (args i).occCount t j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)), fun ρ' hρ' => by
          simp only [MStruct.inst_op, Ctx.plug_op]
          refine Struct.op_congr rfl fun i j hij => ?_
          obtain rfl : i = j := Fin.ext hij
          split_ifs with hik
          · subst hik; exact heq_of_eq (hplug'_k ρ' hρ')
          · rw [hrest i hik]
            refine heq_of_eq (mstruct_inst_congr (args i) fun t j hpos => hρ' t j ?_)
            have hk0 : (args k).occCount t j = 0 := by
              by_contra hne
              exact absurd (hzero_other t j (Nat.pos_of_ne_zero hne) i hik) (Nat.ne_of_gt hpos)
            have := hU_occ t j
            omega⟩

private theorem mem_vars_msequent_inst_aux {pol : OrderType}
    {ρ : (t : SortTag) → ℕ → Struct sig α t} (M : MSequent sig) {a : α} :
    a ∈ Sequent.vars pol (M.inst ρ) ↔
      ∃ (t : SortTag) (j : ℕ),
        0 < M.occCount t j ∧ a ∈ (ρ t j).vars (pol.mul (SortTag.diff t .gSort)) := by
  rcases M with ⟨Φ, Ψ⟩
  have hpol : ∀ t : SortTag,
      pol.opp.mul (SortTag.diff t .fSort) = pol.mul (SortTag.diff t .gSort) := fun t => by
    cases pol <;> cases t <;> rfl
  simp only [MSequent.inst_mk, Sequent.vars_mk, Set.mem_union, mstruct_inst_vars,
    MSequent.occCount_mk, hpol]
  constructor
  · rintro (⟨t, j, hpos, ha⟩ | ⟨t, j, hpos, ha⟩)
    · exact ⟨t, j, by omega, ha⟩
    · exact ⟨t, j, by omega, ha⟩
  · rintro ⟨t, j, hpos, ha⟩
    by_cases h1 : 0 < Φ.occCount t j
    · exact Or.inl ⟨t, j, h1, ha⟩
    · exact Or.inr ⟨t, j, by omega, ha⟩

private theorem extractMSequentCtx_vars_special {pol : OrderType}
    (ρ : (t : SortTag) → ℕ → Struct sig α t) (side : SortTag) {pid : ℕ} (M : MSequent sig)
    {s : SortTag} (id : ℕ)
    (hside : mseqSide M side = .mvar side pid)
    (h1 : M.occCount s id = 1)
    (hflip0 : (mseqSide M side.flip).occCount side pid = 0)
    (hflip1 : (mseqSide M side.flip).occCount s id = 1)
    (hsafe : totalMVarOccs (mseqSide M side.flip) ≤ 1)
    {a : α} (ha : a ∈ (extractMSequentCtx ρ id M h1).vars pol) :
    a ∈ (ρ side pid).vars (pol.mul (SortTag.diff s side.flip)) := by
  have hne : s ≠ side ∨ id ≠ pid := by
    by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; omega
  have hcore : ∀ (Z : Struct sig α s) (q : OrderType),
      (∀ p, Z.vars p = ∅) →
      a ∈ Sequent.vars q (M.inst (updVal ρ s id Z)) →
      a ∈ (ρ side pid).vars (q.mul (SortTag.diff side .gSort)) := by
    intro Z q hZ haq
    rw [mem_vars_msequent_inst_aux] at haq
    rcases haq with ⟨t, j, hpos, ha'⟩
    have hne_tid : t ≠ s ∨ j ≠ id := by
      by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; simp [hZ] at ha'
    have hflip_tj : (mseqSide M side.flip).occCount t j = 0 := by
      have hadd := occCount_add_le_totalMVarOccs hne_tid (mseqSide M side.flip)
      omega
    have hside_pos : 0 < (mseqSide M side).occCount t j := by
      rw [mseq_occCount_oriented t j M side] at hpos; omega
    rw [hside, MStruct.occCount_mvar] at hside_pos
    have htp : side = t ∧ pid = j := by by_contra h; simp [h] at hside_pos
    rcases htp with ⟨ht, hj⟩; subst ht; subst hj
    have hupd : updVal ρ s id Z side pid = ρ side pid :=
      updVal_ne ρ (hne.imp Ne.symm Ne.symm) Z
    rwa [hupd] at ha'
  cases s with
  | fSort =>
    have hvars : ∀ C : SeqCtx sig α .fSort, C.vars pol = Sequent.vars pol (C.plug .topHat) := by
      intro C; cases C <;> simp [SeqCtx.vars_left_fSort, SeqCtx.vars_right_fSort, Ctx.vars_plug]
    rw [hvars, extractMSequentCtx_plug] at ha
    have hres := hcore .topHat pol (fun _ => Struct.vars_topHat _) ha
    cases side <;> simpa using hres
  | gSort =>
    have hvars : ∀ C : SeqCtx sig α .gSort,
        C.vars pol = Sequent.vars pol.opp (C.plug .botCheck) := by
      intro C; cases C <;> simp [SeqCtx.vars_left_gSort, SeqCtx.vars_right_gSort, Ctx.vars_plug]
    rw [hvars, extractMSequentCtx_plug] at ha
    have hres := hcore .botCheck pol.opp (fun _ => Struct.vars_botCheck _) ha
    cases side <;> simpa using hres

private def splitOrientedSeqCtx {h side : SortTag} (C : SeqCtx sig α h) (X : Struct sig α h)
    (A : Struct sig α side) (B : Struct sig α side.flip)
    (hplug : C.plug X = mkOrientedSeq A B) :
    PSum { c : Ctx sig α h side // C = mkOrientedCtxLeft c B ∧ c.plug X = A }
         { c : Ctx sig α h side.flip // C = mkOrientedCtxRight A c ∧ c.plug X = B } :=
  match side, C, A, B, hplug with
  | .fSort, .left c _, _, _, h => .inl ⟨c, by
      simp only [SeqCtx.plug_left] at h; obtain ⟨h1, rfl⟩ := Prod.mk.inj h
      exact ⟨(mkOrientedCtxLeft_fSort c _).symm, h1⟩⟩
  | .fSort, .right _ c, _, _, h => .inr ⟨c, by
      simp only [SeqCtx.plug_right] at h; obtain ⟨rfl, h2⟩ := Prod.mk.inj h
      exact ⟨(mkOrientedCtxRight_fSort _ c).symm, h2⟩⟩
  | .gSort, .right _ c, _, _, h => .inl ⟨c, by
      simp only [SeqCtx.plug_right] at h; obtain ⟨rfl, h2⟩ := Prod.mk.inj h
      exact ⟨(mkOrientedCtxLeft_gSort c _).symm, h2⟩⟩
  | .gSort, .left c _, _, _, h => .inr ⟨c, by
      simp only [SeqCtx.plug_left] at h; obtain ⟨h1, rfl⟩ := Prod.mk.inj h
      exact ⟨(mkOrientedCtxRight_gSort _ c).symm, h1⟩⟩

private theorem mem_vars_mkOrientedCtxRight_of_struct {pol : OrderType} :
    {h side : SortTag} → (A : Struct sig α side) → (c : Ctx sig α h side.flip) → {a : α} →
    a ∈ A.vars (pol.mul (SortTag.diff h side.flip)) → a ∈ (mkOrientedCtxRight A c).vars pol
  | .fSort, .fSort, A, c, a, ha =>
    let c' : Ctx sig α .fSort .gSort := c
    (congrArg (a ∈ ·.vars pol) (mkOrientedCtxRight_fSort A c')).mpr <|
      (congrArg (a ∈ ·) (SeqCtx.vars_right_fSort pol A c')).mpr
        (Set.mem_union_left _ (by simpa using ha))
  | .gSort, .fSort, A, c, a, ha =>
    let c' : Ctx sig α .gSort .gSort := c
    (congrArg (a ∈ ·.vars pol) (mkOrientedCtxRight_fSort A c')).mpr <|
      (congrArg (a ∈ ·) (SeqCtx.vars_right_gSort pol A c')).mpr
        (Set.mem_union_left _ (by simpa using ha))
  | .fSort, .gSort, A, c, a, ha =>
    let c' : Ctx sig α .fSort .fSort := c
    (congrArg (a ∈ ·.vars pol) (mkOrientedCtxRight_gSort A c')).mpr <|
      (congrArg (a ∈ ·) (SeqCtx.vars_left_fSort pol c' A)).mpr
        (Set.mem_union_right _ (by simpa using ha))
  | .gSort, .gSort, A, c, a, ha =>
    let c' : Ctx sig α .gSort .fSort := c
    (congrArg (a ∈ ·.vars pol) (mkOrientedCtxRight_gSort A c')).mpr <|
      (congrArg (a ∈ ·) (SeqCtx.vars_left_gSort pol c' A)).mpr
        (Set.mem_union_right _ (by simpa using ha))

private noncomputable def maehara_special_prim (r : AnalyticStructuralRule sig)
    (hr_mem : r ∈ RSet) (side : SortTag) (pid : ℕ)
    (hconcl_S : mseqSide r.concl side = .mvar side pid)
    (hprem_S : ∀ i : Fin r.numPrem, mseqSide (r.premises i) side = .mvar side pid)
    (hconcl_F0 : (mseqSide r.concl side.flip).occCount side pid = 0)
    (hprem_F0 : ∀ i : Fin r.numPrem, (mseqSide (r.premises i) side.flip).occCount side pid = 0)
    (hprem_safe : ∀ i : Fin r.numPrem, totalMVarOccs (mseqSide (r.premises i) side.flip) ≤ 1)
    (hr_prim : r.AllPrimConcl)
    (ρ : (t : SortTag) → ℕ → Struct sig α t)
    (dPrems : (i : Fin r.numPrem) → CutFreeDeriv sig RSet α ((r.premises i).inst ρ))
    (wPrems : (i : Fin r.numPrem) → MaeharaWitness sig RSet ((r.premises i).inst ρ)) :
    MaeharaWitness sig RSet (r.concl.inst ρ) := fun h C X hplug => by
  have hconcl_inst : r.concl.inst ρ =
      mkOrientedSeq (h := side) (ρ side pid) ((mseqSide r.concl side.flip).inst ρ) := by
    rw [mseq_inst_oriented ρ r.concl side, hconcl_S, MStruct.inst_mvar]
  match splitOrientedSeqCtx C X (ρ side pid) ((mseqSide r.concl side.flip).inst ρ)
      (hplug.trans hconcl_inst) with
  | .inl ⟨c, hC, hc⟩ =>
    subst hC
    have hprem_lin : ∀ i : Fin r.numPrem, (r.premises i).occCount side pid ≤ 1 := fun i => by
      rw [mseq_occCount_oriented side pid (r.premises i) side, hprem_S i, hprem_F0 i]; simp
    have hconcl_one : r.concl.occCount side pid = 1 := by
      rw [mseq_occCount_oriented side pid r.concl side, hconcl_S, hconcl_F0]; simp
    let d := lemma_3_6_substructures_of_variables r.premises r.concl pid hprem_lin hconcl_one
      r.prem_subset_concl (fun ρ' ds => .rule r hr_mem ρ' ds) ρ c X hc dPrems wPrems
    refine maeharaInterpData_of_ctx_displayEquiv (fun Z => ?_) d
    rw [seqCtxComp_plug, extractMSequentCtx_plug, mkOrientedCtxLeft_plug,
      mseq_inst_oriented _ r.concl side, hconcl_S, MStruct.inst_mvar, updVal_self,
      mstruct_inst_updVal_of_occCount_zero ρ pid (c.plug Z) (mseqSide r.concl side.flip) hconcl_F0]
    exact DisplayEquiv.refl _
  | .inr ⟨c, hC, hc⟩ =>
    subst hC
    have hlin_F : ∀ t j, (mseqSide r.concl side.flip).occCount t j ≤ 1 := fun t j => by
      have hlin := r.concl_linear t j
      rw [mseq_occCount_oriented t j r.concl side] at hlin; omega
    have hprim_F : (mseqSide r.concl side.flip).AllPrim :=
      mseq_allPrim_side ((AnalyticStructuralRule.allPrimConcl_iff r).mp hr_prim) side.flip
    match decomposeCtxMStruct ρ (mseqSide r.concl side.flip) hlin_F hprim_F c X hc with
    | .inl ⟨⟨t, id, D⟩, h1_F, hDX, hplugZ⟩ =>
      have hne_pid : t ≠ side ∨ id ≠ pid := by
        by_contra h'; push Not at h'; rcases h' with ⟨rfl, rfl⟩
        rw [hconcl_F0] at h1_F; exact Nat.zero_ne_one h1_F
      have hS0 : (MStruct.mvar (sig := sig) side pid).occCount t id = 0 := by
        simp only [MStruct.occCount_mvar]
        have h' : ¬ (side = t ∧ pid = id) := fun ⟨h1, h2⟩ =>
          hne_pid.elim (· h1.symm) (· h2.symm)
        simp [h']
      have hprem_lin : ∀ i : Fin r.numPrem, (r.premises i).occCount t id ≤ 1 := fun i => by
        rw [mseq_occCount_oriented t id (r.premises i) side, hprem_S i, hS0]
        have := occCount_le_totalMVarOccs t id (mseqSide (r.premises i) side.flip)
        have := hprem_safe i; omega
      have hconcl_one : r.concl.occCount t id = 1 := by
        rw [mseq_occCount_oriented t id r.concl side, hconcl_S, hS0, h1_F]
      let d := lemma_3_6_substructures_of_variables r.premises r.concl id hprem_lin hconcl_one
        r.prem_subset_concl (fun ρ' ds => .rule r hr_mem ρ' ds) ρ D X hDX dPrems wPrems
      refine maeharaInterpData_of_ctx_displayEquiv (fun Z => ?_) d
      rw [seqCtxComp_plug, extractMSequentCtx_plug, mkOrientedCtxRight_plug,
        mseq_inst_oriented _ r.concl side, hconcl_S, MStruct.inst_mvar,
        updVal_ne ρ (hne_pid.imp Ne.symm Ne.symm) (D.plug Z), hplugZ Z]
      exact DisplayEquiv.refl _
    | .inr ⟨U, hU_prim, hX, hU_occ, hplug'⟩ =>
      subst hX
      let active : (t : SortTag) → ℕ → List (Fin r.numPrem) := fun t id =>
        (List.finRange r.numPrem).filter fun i =>
          decide ((mseqSide (r.premises i) side.flip).occCount t id = 1 ∧ (t ≠ side ∨ id ≠ pid))
      have hprem_one : ∀ (t : SortTag) (id : ℕ) (i : Fin r.numPrem),
          (mseqSide (r.premises i) side.flip).occCount t id = 1 → (t ≠ side ∨ id ≠ pid) →
          (r.premises i).occCount t id = 1 := fun t id i hF1 hne => by
        rw [mseq_occCount_oriented t id (r.premises i) side, hprem_S i, MStruct.occCount_mvar]
        have h' : ¬ (side = t ∧ pid = id) := fun ⟨h1, h2⟩ => hne.elim (· h1.symm) (· h2.symm)
        simp [h', hF1]
      let dataAt : (t : SortTag) → (id : ℕ) → (i : Fin r.numPrem) →
          (hi : (r.premises i).occCount t id = 1) →
          MaeharaInterpData sig RSet (extractMSequentCtx ρ id (r.premises i) hi) (ρ t id) :=
        fun t id i hi =>
          wPrems i t (extractMSequentCtx ρ id (r.premises i) hi) (ρ t id)
            (by rw [extractMSequentCtx_plug, updVal_self_eq])
      let σ : (t : SortTag) → ℕ → Fin r.numPrem → Formula sig α := fun t id i =>
        if hi : (r.premises i).occCount t id = 1 then (dataAt t id i hi).formula else sortUnit t
      let γVal : (t : SortTag) → ℕ → Formula sig α := fun t id =>
        bigJoinList t ((active t id).map (σ t id))
      let γ : Formula sig α := U.toFormula hU_prim γVal
      have hmem_act : ∀ {t : SortTag} {id : ℕ} {i : Fin r.numPrem}, i ∈ active t id →
          (mseqSide (r.premises i) side.flip).occCount t id = 1 ∧ (t ≠ side ∨ id ≠ pid) :=
        fun hi => by simpa [decide_eq_true_eq] using (List.mem_filter.mp hi).2
      have hact_mem : ∀ {t : SortTag} {id : ℕ} {i : Fin r.numPrem},
          (mseqSide (r.premises i) side.flip).occCount t id = 1 → (t ≠ side ∨ id ≠ pid) →
          i ∈ active t id :=
        fun h1 hne => List.mem_filter.mpr ⟨List.mem_finRange _, by simp [h1, hne]⟩
      have hdLeft : CutFreeDeriv sig RSet α (mkFormulaSeq (U.inst ρ) γ) :=
        cutFree_mstruct_toFormula_left ρ γVal U hU_prim fun t id _ =>
          cutFree_bigJoin_left (ρ t id) (σ t id) (active t id) fun i hi => by
            obtain ⟨hF1, hne⟩ := hmem_act hi; have h1 := hprem_one t id i hF1 hne
            exact (show σ t id i = (dataAt t id i h1).formula by simp [σ, h1]) ▸
              (dataAt t id i h1).derivLeft
      let ρ' : (t : SortTag) → ℕ → Struct sig α t := fun t id =>
        if 0 < U.occCount t id then .form t (γVal t id) else ρ t id
      have hU_pid0 : U.occCount side pid = 0 :=
        Nat.eq_zero_of_le_zero ((hU_occ side pid).trans hconcl_F0.le)
      have hdPrems' : (i : Fin r.numPrem) → CutFreeDeriv sig RSet α ((r.premises i).inst ρ') :=
        fun i => by
          classical
          by_cases hex : ∃ (t : SortTag) (id : ℕ),
              0 < U.occCount t id ∧ 0 < (mseqSide (r.premises i) side.flip).occCount t id
          · let t := Classical.choose hex; let id := Classical.choose (Classical.choose_spec hex)
            have hU_pos : 0 < U.occCount t id :=
              (Classical.choose_spec (Classical.choose_spec hex)).1
            have hF_pos : 0 < (mseqSide (r.premises i) side.flip).occCount t id :=
              (Classical.choose_spec (Classical.choose_spec hex)).2
            have hF1 : (mseqSide (r.premises i) side.flip).occCount t id = 1 := by
              have := occCount_le_totalMVarOccs t id (mseqSide (r.premises i) side.flip)
              have := hprem_safe i; omega
            have hne : t ≠ side ∨ id ≠ pid := by
              by_contra h'; push Not at h'; rcases h' with ⟨ht, hid⟩
              rw [ht, hid, hU_pid0] at hU_pos; exact Nat.lt_irrefl 0 hU_pos
            have h1 := hprem_one t id i hF1 hne
            have hinst_eq : (r.premises i).inst ρ' =
                (extractMSequentCtx ρ id (r.premises i) h1).plug (.form t (γVal t id)) := by
              rw [extractMSequentCtx_plug, mseq_inst_oriented ρ' (r.premises i) side,
                mseq_inst_oriented _ (r.premises i) side, hprem_S i, MStruct.inst_mvar,
                MStruct.inst_mvar]
              congr 1
              · simp only [ρ', hU_pid0, lt_self_iff_false, ↓reduceIte]
                exact (updVal_ne ρ (hne.imp Ne.symm Ne.symm) (.form t (γVal t id))).symm
              · refine mstruct_inst_congr (mseqSide (r.premises i) side.flip) fun u j huj => ?_
                have ⟨rfl, rfl⟩ : u = t ∧ j = id := by
                  by_contra hdiff
                  have hne' : u ≠ t ∨ j ≠ id :=
                    if hu : u = t then Or.inr fun hj => hdiff ⟨hu, hj⟩ else Or.inl hu
                  have := occCount_add_le_totalMVarOccs hne' (mseqSide (r.premises i) side.flip)
                  have := hprem_safe i; omega
                simp [ρ', hU_pos]
            rw [hinst_eq]
            exact cutFree_bigJoin_ctx _ (σ t id) (active t id) (hact_mem hF1 hne)
              ((show σ t id i = (dataAt t id i h1).formula by simp [σ, h1]) ▸
                (dataAt t id i h1).derivCtx)
          · push Not at hex
            have hinst_eq : (r.premises i).inst ρ' = (r.premises i).inst ρ := by
              rw [mseq_inst_oriented ρ' (r.premises i) side,
                mseq_inst_oriented ρ (r.premises i) side, hprem_S i, MStruct.inst_mvar,
                MStruct.inst_mvar]
              congr 1
              · simp [ρ', hU_pid0]
              · refine mstruct_inst_congr (mseqSide (r.premises i) side.flip) fun u j huj => ?_
                have h0 : U.occCount u j = 0 := by
                  by_contra hne
                  exact absurd (hex u j (Nat.pos_of_ne_zero hne)) (Nat.not_le.mpr huj)
                simp [ρ', h0]
            rw [hinst_eq]; exact dPrems i
      have hdConcl' : CutFreeDeriv sig RSet α
          ((mkOrientedCtxRight (ρ side pid) c).plug (U.inst fun t id => .form t (γVal t id))) := by
        have hconcl_eq : r.concl.inst ρ' =
            (mkOrientedCtxRight (ρ side pid) c).plug (U.inst fun t id => .form t (γVal t id)) := by
          rw [mkOrientedCtxRight_plug, mseq_inst_oriented ρ' r.concl side, hconcl_S,
            MStruct.inst_mvar]
          congr 1
          · simp [ρ', hU_pid0]
          · rw [hplug' ρ' (fun t j h0 => by simp [ρ', h0])]
            exact congrArg c.plug (mstruct_inst_congr U fun t j hpos => by simp [ρ', hpos])
        exact hconcl_eq ▸ .rule r hr_mem ρ' hdPrems'
      refine MaeharaInterpData.mkOfVars γ hdLeft
        (cutFree_mstruct_toFormula_ctx γVal U hU_prim (mkOrientedCtxRight (ρ side pid) c) hdConcl')
        fun pol a ha => ?_
      rcases (mstruct_toFormula_vars pol U hU_prim γVal).mp ha with ⟨t, id, hU_pos, haγ⟩
      rcases bigJoinList_vars_sub _ t _ haγ with ⟨A, hA, haA⟩
      rcases List.mem_map.mp hA with ⟨i, hi, rfl⟩
      obtain ⟨hF1, hne⟩ := hmem_act hi; have h1 := hprem_one t id i hF1 hne
      rw [show σ t id i = (dataAt t id i h1).formula by simp [σ, h1]] at haA
      obtain ⟨hX_a, hC_a⟩ := (dataAt t id i h1).vars_sub (pol.mul (SortTag.diff t h)) haA
      refine ⟨(mstruct_inst_vars pol ρ U).mpr ⟨t, id, hU_pos, hX_a⟩, ?_⟩
      have hpid_a := extractMSequentCtx_vars_special ρ side (r.premises i) id (hprem_S i) h1
        (hprem_F0 i) hF1 (hprem_safe i) hC_a
      have hpol_eq : (pol.mul (SortTag.diff t h)).mul (SortTag.diff t side.flip) =
          pol.mul (SortTag.diff h side.flip) := by
        cases pol <;> cases t <;> cases h <;> cases side <;> rfl
      rw [hpol_eq] at hpid_a
      exact mem_vars_mkOrientedCtxRight_of_struct _ c hpid_a

/-- Constructive Maehara witness preservation for interpolation-safe rules with primitive-only
conclusion (`AllPrimConcl`) in $\mathcal{L}_{\mathrm{LE}}$ (Repair A of Proposition 4.2). -/
noncomputable def proposition_4_2_interpolationSafe_prim (r : AnalyticStructuralRule sig)
    (hr_mem : r ∈ RSet) (hr_safe : IsInterpolationSafeRule r) (hr_prim : r.AllPrimConcl)
    (ρ : (t : SortTag) → ℕ → Struct sig α t)
    (dPrems : (i : Fin r.numPrem) → CutFreeDeriv sig RSet α ((r.premises i).inst ρ))
    (wPrems : (i : Fin r.numPrem) → MaeharaWitness sig RSet ((r.premises i).inst ρ)) :
    MaeharaWitness sig RSet (r.concl.inst ρ) :=
  Classical.choice (by
    rcases hr_safe with ⟨⟨pid, h1, h2, h3, h4⟩, hsafe⟩ | ⟨⟨sid, h1, h2, h3, h4⟩, hsafe⟩
    · exact ⟨maehara_special_prim r hr_mem .fSort pid h1 h2 h3 h4 hsafe hr_prim ρ dPrems wPrems⟩
    · exact ⟨maehara_special_prim r hr_mem .gSort sid h1 h2 h3 h4 hsafe hr_prim ρ dPrems wPrems⟩)

/-- Unconditional constructive Maehara witness preservation for arbitrary interpolation-safe rules
lifted to the residuated expansion $\mathcal{L}_{\mathrm{LE}}^*$ (`sig.star`, Repair B of
Proposition 4.2). -/
noncomputable def proposition_4_2_interpolationSafe_star
    {RStar : Set (AnalyticStructuralRule sig.star)} (r : AnalyticStructuralRule sig)
    (hr_mem : ruleToStar r ∈ RStar) (hr_safe : IsInterpolationSafeRule r)
    (ρ : (t : SortTag) → ℕ → Struct sig.star α t)
    (dPrems : (i : Fin (ruleToStar r).numPrem) →
      CutFreeDeriv sig.star RStar α (((ruleToStar r).premises i).inst ρ))
    (wPrems : (i : Fin (ruleToStar r).numPrem) →
      MaeharaWitness sig.star RStar (((ruleToStar r).premises i).inst ρ)) :
    MaeharaWitness sig.star RStar ((ruleToStar r).concl.inst ρ) :=
  proposition_4_2_interpolationSafe_prim (ruleToStar r) hr_mem
    (isInterpolationSafeRule_ruleToStar hr_safe) (ruleToStar_allPrimConcl r) ρ dPrems wPrems

end Prop42

/-! ### Theorem 4.3: Maehara–Lyndon Interpolation for Interpolation-Safe Extensions -/

section Thm43

/-- Every metastructure over a fully residuated signature satisfies `AllPrim`. -/
theorem mstruct_allPrim_of_isFullyResiduated {sig : LESig.{u}} (hfull : sig.IsFullyResiduated)
    {s : SortTag} (M : MStruct sig s) : M.AllPrim := by
  induction M with
  | mvar s id => exact MStruct.allPrim_mvar s id
  | op o args ih =>
    exact (MStruct.allPrim_op o args).mpr ⟨StructOp.isPrim_of_isFullyResiduated hfull o, ih⟩

/-- Every analytic structural rule over a fully residuated signature satisfies `AllPrimConcl`. -/
theorem allPrimConcl_of_isFullyResiduated {sig : LESig.{u}} (hfull : sig.IsFullyResiduated)
    (r : AnalyticStructuralRule sig) : r.AllPrimConcl := by
  rw [AnalyticStructuralRule.allPrimConcl_iff]
  exact (MSequent.allPrim_mk _ _).mpr
    ⟨mstruct_allPrim_of_isFullyResiduated hfull r.concl.1,
     mstruct_allPrim_of_isFullyResiduated hfull r.concl.2⟩

/-- Constructive Maehara interpolation for cut-free derivations in `D.LE + RSet` when every rule in
`RSet` is interpolation-safe and satisfies `AllPrimConcl` (Repair A of Theorem 4.3). -/
noncomputable def theorem_4_3_maehara_interpolation_prim_constructive {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}
    (hR : ∀ r ∈ RSet, IsInterpolationSafeRule r ∧ r.AllPrimConcl)
    {S : Sequent sig α} (d : CutFreeDeriv sig RSet α S) : MaeharaWitness sig RSet S :=
  computeMaehara_of_rules
    (fun r hr ρ ds ws =>
      proposition_4_2_interpolationSafe_prim r hr (hR r hr).1 (hR r hr).2 ρ ds ws) d

/-- Maehara–Lyndon interpolation (both local and sequent-level) for any extension `D.LE + RSet`
of interpolation-safe rules with primitive-only conclusions (`AllPrimConcl`, Repair A of
Theorem 4.3). -/
theorem theorem_4_3_maehara_interpolation_prim {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}
    (hR : ∀ r ∈ RSet, IsInterpolationSafeRule r ∧ r.AllPrimConcl) :
    (∀ S : Sequent sig α, Provable sig RSet α S →
      HasMaeharaInterpolant sig RSet S ∧ HasLyndonInterpolant sig RSet S) ∧
    HasLocalMaeharaProp sig RSet α ∧ HasLocalLyndonProp sig RSet α := by
  have hloc := local_maehara_lyndon_of_constructive_rules (sig := sig) (RSet := RSet) (α := α)
    (fun r hr ρ ds ws =>
      proposition_4_2_interpolationSafe_prim r hr (hR r hr).1 (hR r hr).2 ρ ds ws)
  refine ⟨fun S hp => ?_, hloc.1, hloc.2⟩
  obtain ⟨d⟩ := hp
  obtain ⟨dcf⟩ := d.cut_elimination
  let w := theorem_4_3_maehara_interpolation_prim_constructive hR dcf
  exact ⟨w.hasMaeharaInterpolant, w.hasMaeharaInterpolant.hasLyndonInterpolant⟩

/-- Specialization of Theorem 4.3 to any fully residuated LE-signature: `AllPrimConcl` holds
automatically, so every extension by interpolation-safe rules has Maehara–Lyndon interpolation in
$\mathcal{L}_{\mathrm{LE}}$. -/
theorem theorem_4_3_maehara_interpolation_fullyResiduated {sig : LESig.{u}}
    (hfull : sig.IsFullyResiduated) {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}
    (hR : ∀ r ∈ RSet, IsInterpolationSafeRule r) :
    (∀ S : Sequent sig α, Provable sig RSet α S →
      HasMaeharaInterpolant sig RSet S ∧ HasLyndonInterpolant sig RSet S) ∧
    HasLocalMaeharaProp sig RSet α ∧ HasLocalLyndonProp sig RSet α :=
  theorem_4_3_maehara_interpolation_prim fun r hr =>
    ⟨hR r hr, allPrimConcl_of_isFullyResiduated hfull r⟩

/-- Unconditional Maehara–Lyndon interpolation in the residuated expansion
$\mathcal{L}_{\mathrm{LE}}^*$ (`sig.star`) for any LE-signature and any set of interpolation-safe
rules (Repair B of Theorem 4.3). -/
theorem theorem_4_3_maehara_interpolation_star {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}
    (hR : ∀ r ∈ RSet, IsInterpolationSafeRule r) :
    (∀ S : Sequent sig.star α, Provable sig.star (ruleToStar '' RSet) α S →
      HasMaeharaInterpolant sig.star (ruleToStar '' RSet) S ∧
      HasLyndonInterpolant sig.star (ruleToStar '' RSet) S) ∧
    HasLocalMaeharaProp sig.star (ruleToStar '' RSet) α ∧
    HasLocalLyndonProp sig.star (ruleToStar '' RSet) α :=
  theorem_4_3_maehara_interpolation_prim fun rStar hrStar => by
    rcases hrStar with ⟨r, hr, rfl⟩
    exact ⟨isInterpolationSafeRule_ruleToStar (hR r hr), ruleToStar_allPrimConcl r⟩

/-- Every `D.LE + RSet`-provable sequent over any signature and any set of interpolation-safe rules
admits both a Maehara and a Lyndon interpolant in $\mathcal{L}_{\mathrm{LE}}^*$ (`sig.star`). -/
theorem theorem_4_3_maehara_interpolation_star_of_provable {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}
    (hR : ∀ r ∈ RSet, IsInterpolationSafeRule r) {S : Sequent sig α}
    (hp : Provable sig RSet α S) :
    HasMaeharaInterpolant sig.star (ruleToStar '' RSet) (S.1.toStar, S.2.toStar) ∧
    HasLyndonInterpolant sig.star (ruleToStar '' RSet) (S.1.toStar, S.2.toStar) :=
  (theorem_4_3_maehara_interpolation_star hR).1 _ (provableToStar hp)

end Thm43

end Papers.arxiv_2605_17161

end
