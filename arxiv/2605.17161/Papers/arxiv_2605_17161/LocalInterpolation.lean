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

public import PaperLib.Logic.ProofTheory.DisplayCalculus.Rules
public import Papers.arxiv_2605_17161.DisplayEquiv

import PaperLib.Logic.ProofTheory.DisplayCalculus.CutElimination
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Local Lyndon and Maehara Interpolation in Display Calculi

Formalization of Section 3.1 and the general lemmas of Section 3.2 of
De Domenico–Greco–Palmigiano–Tzimoulis: Lyndon and Maehara interpolation in display calculi,
constructive cut-free Maehara interpolant witnesses, equivalence of display-closed Lyndon and
Maehara interpolation, equivalence of local Lyndon and local Maehara interpolation, context
composition and metavariable extraction utilities, and the substructure-of-metavariable lifting
lemma.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`.

## Main declarations

- `IsLyndonInterpolant`, `HasLyndonInterpolant`, `IsMaeharaInterpolantAt`,
  `HasMaeharaInterpolant`, `MaeharaInterpData`, `MaeharaWitness`.
- `PreservesAnalyticRule`, `PreservesRules`, `HasLocalLyndonProp`, `HasLocalMaeharaProp`.
- `hasMaehara_of_forall_displayEquiv_lyndon`.
- `lemma_3_5_local_maehara_of_local_lyndon`,
  `lemma_3_5_local_lyndon_of_local_maehara_of_cutElim`,
  `lemma_3_5_local_lyndon_iff_local_maehara`.
- `ctxComp`, `seqCtxComp`, `mkHoleCtx`, `mkOrientedCtxLeft`, `mkOrientedCtxRight`,
  `maeharaInterpData_of_ctx_displayEquiv`, `maeharaInterpData_swap_of_displayEquiv`,
  `updVal`, `extractMStructCtx`, `extractMSequentCtx`.
- `sortUnit`, `sortJoin`, `bigAndList`, `bigOrList`, `bigJoinList`,
  `lemma_3_6_substructures_of_variables`.

## Source correspondence

- `main.tex` (Section 3.1, Definitions 3.1–3.3,
  `def:local_interpolant_cl`, `def:local_interpolant_ml`, `def:local_interpolation_property`):
  `IsLyndonInterpolant`, `IsMaeharaInterpolantAt`, `MaeharaInterpData`, `PreservesRules`,
  `HasLocalLyndonProp`, `HasLocalMaeharaProp`.
- `main.tex` (Section 3.1, Lemma 3.4,
  `lem:displaycraigtomaehara`, reverse direction): `hasMaehara_of_forall_displayEquiv_lyndon`
  (completed unconditionally in `BasicInterpolation.lean` as
  `lemma_3_4_display_lyndon_iff_maehara`).
- `main.tex` (Section 3.2, Lemma 3.5):
  `lemma_3_5_local_lyndon_iff_local_maehara`.
- `main.tex` (Section 3.2, Lemma 3.6,
  `lem:substructures of variables`): `lemma_3_6_substructures_of_variables`.
-/

public section

universe u w

namespace Papers.arxiv_2605_17161

open DisplayCalculus

/-! ### Definitions 3.1, 3.2, and 3.3: Lyndon, Maehara, and Local Interpolation -/

/-- A formula `γ` is a Lyndon interpolant for a sequent `S = (Π, Σ)` in `D.LE + RSet`. -/
def IsLyndonInterpolant (sig : LESig.{u}) (RSet : Set (AnalyticStructuralRule sig))
    {α : Type w} (S : Sequent sig α) (γ : Formula sig α) : Prop :=
  Provable sig RSet α (S.1, .form .gSort γ) ∧
  Provable sig RSet α (.form .fSort γ, S.2) ∧
  γ.posVars ⊆ S.1.posVars ∩ S.2.posVars ∧
  γ.negVars ⊆ S.1.negVars ∩ S.2.negVars

@[simp] theorem isLyndonInterpolant_iff (sig : LESig.{u})
    (RSet : Set (AnalyticStructuralRule sig)) {α : Type w} (S : Sequent sig α)
    (γ : Formula sig α) :
    IsLyndonInterpolant sig RSet S γ ↔
      Provable sig RSet α (S.1, .form .gSort γ) ∧
      Provable sig RSet α (.form .fSort γ, S.2) ∧
      γ.posVars ⊆ S.1.posVars ∩ S.2.posVars ∧
      γ.negVars ⊆ S.1.negVars ∩ S.2.negVars := by rfl

/-- Existence of a Lyndon interpolant for a sequent `S` in `D.LE + RSet`. -/
def HasLyndonInterpolant (sig : LESig.{u}) (RSet : Set (AnalyticStructuralRule sig))
    {α : Type w} (S : Sequent sig α) : Prop :=
  ∃ γ : Formula sig α, IsLyndonInterpolant sig RSet S γ

@[simp] theorem hasLyndonInterpolant_iff (sig : LESig.{u})
    (RSet : Set (AnalyticStructuralRule sig)) {α : Type w} (S : Sequent sig α) :
    HasLyndonInterpolant sig RSet S ↔ ∃ γ, IsLyndonInterpolant sig RSet S γ := by rfl

/-- Any sequent admitting a Lyndon interpolant is provable (by a single cut). -/
theorem IsLyndonInterpolant.provable {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w} {S : Sequent sig α}
    {γ : Formula sig α} (h : IsLyndonInterpolant sig RSet S γ) :
    Provable sig RSet α S := by
  rcases h with ⟨⟨d₁⟩, ⟨d₂⟩, _, _⟩
  exact ⟨DisplayDeriv.cut γ d₁ d₂⟩

/-- Any sequent with `HasLyndonInterpolant` is provable in `D.LE + RSet`. -/
theorem HasLyndonInterpolant.provable {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w} {S : Sequent sig α}
    (h : HasLyndonInterpolant sig RSet S) : Provable sig RSet α S :=
  let ⟨_, hγ⟩ := h; hγ.provable

/-- A formula `γ` is a Maehara interpolant for substructure `X` inside context `C`. -/
def IsMaeharaInterpolantAt (sig : LESig.{u}) (RSet : Set (AnalyticStructuralRule sig))
    {α : Type w} {h : SortTag} (C : SeqCtx sig α h) (X : Struct sig α h)
    (γ : Formula sig α) : Prop :=
  Provable sig RSet α (mkFormulaSeq X γ) ∧
  Provable sig RSet α (C.plug (.form h γ)) ∧
  γ.posVars ⊆ X.posVars ∩ C.posVars ∧
  γ.negVars ⊆ X.negVars ∩ C.negVars

@[simp] theorem isMaeharaInterpolantAt_iff (sig : LESig.{u})
    (RSet : Set (AnalyticStructuralRule sig)) {α : Type w} {h : SortTag}
    (C : SeqCtx sig α h) (X : Struct sig α h) (γ : Formula sig α) :
    IsMaeharaInterpolantAt sig RSet C X γ ↔
      Provable sig RSet α (mkFormulaSeq X γ) ∧
      Provable sig RSet α (C.plug (.form h γ)) ∧
      γ.posVars ⊆ X.posVars ∩ C.posVars ∧
      γ.negVars ⊆ X.negVars ∩ C.negVars := by rfl

/-- Unified polarized variable inclusion for `IsMaeharaInterpolantAt`. -/
theorem IsMaeharaInterpolantAt.vars_sub {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w} {h : SortTag}
    {C : SeqCtx sig α h} {X : Struct sig α h} {γ : Formula sig α}
    (hM : IsMaeharaInterpolantAt sig RSet C X γ) (pol : OrderType) :
    γ.vars pol ⊆ X.vars pol ∩ C.vars pol := by
  cases pol
  · exact hM.2.2.1
  · exact hM.2.2.2

/-- A sequent `S` has the Maehara interpolation property when every substructure occurrence `X`
in `S` admits a Maehara interpolant. -/
def HasMaeharaInterpolant (sig : LESig.{u}) (RSet : Set (AnalyticStructuralRule sig))
    {α : Type w} (S : Sequent sig α) : Prop :=
  ∀ (h : SortTag) (C : SeqCtx sig α h) (X : Struct sig α h),
    C.plug X = S → ∃ γ : Formula sig α, IsMaeharaInterpolantAt sig RSet C X γ

@[simp] theorem hasMaeharaInterpolant_iff (sig : LESig.{u})
    (RSet : Set (AnalyticStructuralRule sig)) {α : Type w} (S : Sequent sig α) :
    HasMaeharaInterpolant sig RSet S ↔
      ∀ (h : SortTag) (C : SeqCtx sig α h) (X : Struct sig α h),
        C.plug X = S → ∃ γ : Formula sig α, IsMaeharaInterpolantAt sig RSet C X γ := by rfl

/-- Constructive cut-free Maehara interpolant data for a substructure `X` inside context `C`. -/
structure MaeharaInterpData (sig : LESig.{u}) (RSet : Set (AnalyticStructuralRule sig))
    {α : Type w} {h : SortTag} (C : SeqCtx sig α h) (X : Struct sig α h) : Type (max u w) where
  /-- The computed interpolant formula. -/
  formula : Formula sig α
  /-- Cut-free derivation of `X ⊢^{ε_X} formula`. -/
  derivLeft : CutFreeDeriv sig RSet α (mkFormulaSeq X formula)
  /-- Cut-free derivation of `C[formula]`. -/
  derivCtx : CutFreeDeriv sig RSet α (C.plug (.form h formula))
  /-- Positive Lyndon variable inclusion. -/
  posVars_sub : formula.posVars ⊆ X.posVars ∩ C.posVars
  /-- Negative Lyndon variable inclusion. -/
  negVars_sub : formula.negVars ⊆ X.negVars ∩ C.negVars

/-- Unified polarized variable inclusion for `MaeharaInterpData`. -/
theorem MaeharaInterpData.vars_sub {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w} {h : SortTag}
    {C : SeqCtx sig α h} {X : Struct sig α h}
    (d : MaeharaInterpData sig RSet C X) (pol : OrderType) :
    d.formula.vars pol ⊆ X.vars pol ∩ C.vars pol := by
  cases pol
  · exact d.posVars_sub
  · exact d.negVars_sub

/-- Construct `MaeharaInterpData` from unified polarized variable inclusion. -/
def MaeharaInterpData.mkOfVars {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w} {h : SortTag}
    {C : SeqCtx sig α h} {X : Struct sig α h}
    (formula : Formula sig α)
    (derivLeft : CutFreeDeriv sig RSet α (mkFormulaSeq X formula))
    (derivCtx : CutFreeDeriv sig RSet α (C.plug (.form h formula)))
    (hvars : ∀ pol, formula.vars pol ⊆ X.vars pol ∩ C.vars pol) :
    MaeharaInterpData sig RSet C X :=
  ⟨formula, derivLeft, derivCtx, hvars .pos, hvars .dual⟩

/-- Constructive Maehara interpolation witness for a sequent `S`. -/
abbrev MaeharaWitness (sig : LESig.{u}) (RSet : Set (AnalyticStructuralRule sig))
    {α : Type w} (S : Sequent sig α) : Type (max u w) :=
  ∀ (h : SortTag) (C : SeqCtx sig α h) (X : Struct sig α h),
    C.plug X = S → MaeharaInterpData sig RSet C X

/-- Constructive `MaeharaInterpData` yields propositional `IsMaeharaInterpolantAt`. -/
theorem MaeharaInterpData.isMaeharaInterpolantAt {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w} {h : SortTag}
    {C : SeqCtx sig α h} {X : Struct sig α h}
    (d : MaeharaInterpData sig RSet C X) :
    IsMaeharaInterpolantAt sig RSet C X d.formula :=
  ⟨⟨d.derivLeft.toDisplayDeriv⟩, ⟨d.derivCtx.toDisplayDeriv⟩, d.posVars_sub, d.negVars_sub⟩

/-- A constructive `MaeharaWitness` implies `HasMaeharaInterpolant`. -/
theorem MaeharaWitness.hasMaeharaInterpolant {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w} {S : Sequent sig α}
    (w : MaeharaWitness sig RSet S) : HasMaeharaInterpolant sig RSet S :=
  fun h C X hplug => ⟨(w h C X hplug).formula, (w h C X hplug).isMaeharaInterpolantAt⟩

/-- Extract a constructive Lyndon interpolant formula from a `MaeharaWitness`. -/
def MaeharaWitness.lyndonFormula {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w} {S : Sequent sig α}
    (w : MaeharaWitness sig RSet S) : Formula sig α :=
  (w .fSort (.left .hole S.2) S.1 (by simp)).formula

/-- The formula extracted by `MaeharaWitness.lyndonFormula` is a Lyndon interpolant for `S`. -/
theorem MaeharaWitness.isLyndonInterpolant {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w} {S : Sequent sig α}
    (w : MaeharaWitness sig RSet S) :
    IsLyndonInterpolant sig RSet S w.lyndonFormula := by
  dsimp only [MaeharaWitness.lyndonFormula]
  let d := w .fSort (.left .hole S.2) S.1 (by simp)
  refine ⟨⟨d.derivLeft.toDisplayDeriv⟩, ⟨by simpa using d.derivCtx.toDisplayDeriv⟩, ?_, ?_⟩
  · simpa [SeqCtx.vars_left_fSort, Ctx.vars_hole] using d.posVars_sub
  · simpa [SeqCtx.vars_left_fSort, Ctx.vars_hole] using d.negVars_sub

/-- Maehara interpolation for a sequent implies Lyndon interpolation for the same sequent. -/
theorem HasMaeharaInterpolant.hasLyndonInterpolant {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w} {S : Sequent sig α}
    (hM : HasMaeharaInterpolant sig RSet S) : HasLyndonInterpolant sig RSet S := by
  obtain ⟨γ, h₁, h₂, hp, hn⟩ := hM .fSort (.left .hole S.2) S.1 (by simp)
  refine ⟨γ, h₁, by simpa using h₂, ?_, ?_⟩
  · simpa [SeqCtx.vars_left_fSort, Ctx.vars_hole] using hp
  · simpa [SeqCtx.vars_left_fSort, Ctx.vars_hole] using hn

/-- Any sequent with `HasMaeharaInterpolant` is provable in `D.LE + RSet`. -/
theorem HasMaeharaInterpolant.provable {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w} {S : Sequent sig α}
    (hM : HasMaeharaInterpolant sig RSet S) : Provable sig RSet α S :=
  hM.hasLyndonInterpolant.provable

/-- Predicate expressing that an analytic structural rule `r` preserves a sequent property `P`. -/
def PreservesAnalyticRule {sig : LESig.{u}} (r : AnalyticStructuralRule sig) {α : Type w}
    (P : Sequent sig α → Prop) : Prop :=
  ∀ ρ : (s : SortTag) → ℕ → Struct sig α s,
    (∀ i : Fin r.numPrem, P ((r.premises i).inst ρ)) → P (r.concl.inst ρ)

@[simp] theorem preservesAnalyticRule_iff {sig : LESig.{u}} (r : AnalyticStructuralRule sig)
    {α : Type w} (P : Sequent sig α → Prop) :
    PreservesAnalyticRule r P ↔
      ∀ ρ : (s : SortTag) → ℕ → Struct sig α s,
        (∀ i : Fin r.numPrem, P ((r.premises i).inst ρ)) → P (r.concl.inst ρ) := by rfl

/-- Closure of a sequent property `P` under every cut-free rule of `D.LE + RSet`. -/
structure PreservesRules (sig : LESig.{u}) (RSet : Set (AnalyticStructuralRule sig)) (α : Type w)
    (P : Sequent sig α → Prop) : Prop where
  /-- Closure under `idAtom`. -/
  idAtom : ∀ a : α, P (.form .fSort (.atom a), .form .gSort (.atom a))
  /-- Closure under `display`. -/
  display : ∀ {S₁ S₂ : Sequent sig α}, DisplayStep sig α S₁ S₂ → P S₁ → P S₂
  /-- Closure under `topHatW`. -/
  topHatW : ∀ (Γ : Struct sig α .fSort) {Δ : Struct sig α .gSort}, P (.topHat, Δ) → P (Γ, Δ)
  /-- Closure under `botCheckW`. -/
  botCheckW : ∀ {Γ : Struct sig α .fSort} (Δ : Struct sig α .gSort), P (Γ, .botCheck) → P (Γ, Δ)
  /-- Closure under `topL`. -/
  topL : ∀ {Δ : Struct sig α .gSort}, P (.topHat, Δ) → P (.form .fSort .top, Δ)
  /-- Closure under `topR`. -/
  topR : ∀ Γ : Struct sig α .fSort, P (Γ, .form .gSort .top)
  /-- Closure under `botL`. -/
  botL : ∀ Δ : Struct sig α .gSort, P (.form .fSort .bot, Δ)
  /-- Closure under `botR`. -/
  botR : ∀ {Γ : Struct sig α .fSort}, P (Γ, .botCheck) → P (Γ, .form .gSort .bot)
  /-- Closure under `andL₁`. -/
  andL₁ : ∀ {A : Formula sig α} (B : Formula sig α) {Δ : Struct sig α .gSort},
    P (.form .fSort A, Δ) → P (.form .fSort (.and A B), Δ)
  /-- Closure under `andL₂`. -/
  andL₂ : ∀ (A : Formula sig α) {B : Formula sig α} {Δ : Struct sig α .gSort},
    P (.form .fSort B, Δ) → P (.form .fSort (.and A B), Δ)
  /-- Closure under `andR`. -/
  andR : ∀ {Γ : Struct sig α .fSort} {A B : Formula sig α},
    P (Γ, .form .gSort A) → P (Γ, .form .gSort B) → P (Γ, .form .gSort (.and A B))
  /-- Closure under `orL`. -/
  orL : ∀ {A B : Formula sig α} {Δ : Struct sig α .gSort},
    P (.form .fSort A, Δ) → P (.form .fSort B, Δ) → P (.form .fSort (.or A B), Δ)
  /-- Closure under `orR₁`. -/
  orR₁ : ∀ {Γ : Struct sig α .fSort} {A : Formula sig α} (B : Formula sig α),
    P (Γ, .form .gSort A) → P (Γ, .form .gSort (.or A B))
  /-- Closure under `orR₂`. -/
  orR₂ : ∀ {Γ : Struct sig α .fSort} (A : Formula sig α) {B : Formula sig α},
    P (Γ, .form .gSort B) → P (Γ, .form .gSort (.or A B))
  /-- Closure under `fL`. -/
  fL : ∀ (f : sig.Op .fSort) (A : Fin (sig.arity f) → Formula sig α) {Δ : Struct sig α .gSort},
    P (.op (.prim f) (fun i => .form (SortTag.fSort.act (sig.ot f i)) (A i)), Δ) →
    P (.form .fSort (.app f A), Δ)
  /-- Closure under `fR`. -/
  fR : ∀ (f : sig.Op .fSort) (A : Fin (sig.arity f) → Formula sig α)
      (Ξ : (i : Fin (sig.arity f)) → Struct sig α (SortTag.fSort.act (sig.ot f i))),
    (∀ i, P (mkFormulaSeq (Ξ i) (A i))) →
    P (.op (.prim f) Ξ, .form .gSort (.app f A))
  /-- Closure under `gL`. -/
  gL : ∀ (g : sig.Op .gSort) (A : Fin (sig.arity g) → Formula sig α)
      (Ξ : (i : Fin (sig.arity g)) → Struct sig α (SortTag.gSort.act (sig.ot g i))),
    (∀ i, P (mkFormulaSeq (Ξ i) (A i))) →
    P (.form .fSort (.app g A), .op (.prim g) Ξ)
  /-- Closure under `gR`. -/
  gR : ∀ (g : sig.Op .gSort) (A : Fin (sig.arity g) → Formula sig α) {Γ : Struct sig α .fSort},
    P (Γ, .op (.prim g) (fun i => .form (SortTag.gSort.act (sig.ot g i)) (A i))) →
    P (Γ, .form .gSort (.app g A))
  /-- Closure under every analytic structural rule `r ∈ RSet`. -/
  rule : ∀ r ∈ RSet, PreservesAnalyticRule r P

/-- Any sequent property preserved by all rules of `D.LE + RSet` holds for every cut-free
derivable sequent. -/
theorem PreservesRules.of_cutFreeDeriv {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w} {P : Sequent sig α → Prop}
    (hP : PreservesRules sig RSet α P) {S : Sequent sig α}
    (d : CutFreeDeriv sig RSet α S) : P S := by
  induction d with
  | idAtom a => exact hP.idAtom a
  | display h _ ih => exact hP.display h ih
  | topHatW Γ _ ih => exact hP.topHatW Γ ih
  | botCheckW Δ _ ih => exact hP.botCheckW Δ ih
  | topL _ ih => exact hP.topL ih
  | topR Γ => exact hP.topR Γ
  | botL Δ => exact hP.botL Δ
  | botR _ ih => exact hP.botR ih
  | andL₁ B _ ih => exact hP.andL₁ B ih
  | andL₂ A _ ih => exact hP.andL₂ A ih
  | andR _ _ ih₁ ih₂ => exact hP.andR ih₁ ih₂
  | orL _ _ ih₁ ih₂ => exact hP.orL ih₁ ih₂
  | orR₁ B _ ih => exact hP.orR₁ B ih
  | orR₂ A _ ih => exact hP.orR₂ A ih
  | fL f A _ ih => exact hP.fL f A ih
  | fR f A Ξ _ ih => exact hP.fR f A Ξ ih
  | gL g A Ξ _ ih => exact hP.gL g A Ξ ih
  | gR g A _ ih => exact hP.gR g A ih
  | rule r hr ρ _ ih => exact hP.rule r hr ρ ih

/-- Any sequent property `P` that is coextensive with `Provable` is preserved by all cut-free
rules of `D.LE + RSet`. -/
theorem preservesRules_of_forall_provable {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w} {P : Sequent sig α → Prop}
    (hP_prov : ∀ {S}, P S → Provable sig RSet α S)
    (hprov_P : ∀ {S}, Provable sig RSet α S → P S) :
    PreservesRules sig RSet α P where
  idAtom a := hprov_P ⟨.idAtom a⟩
  display h hp := let ⟨d⟩ := hP_prov hp; hprov_P ⟨.display h d⟩
  topHatW Γ {_} hp := let ⟨d⟩ := hP_prov hp; hprov_P ⟨.topHatW Γ d⟩
  botCheckW {_} Δ hp := let ⟨d⟩ := hP_prov hp; hprov_P ⟨.botCheckW Δ d⟩
  topL {_} hp := let ⟨d⟩ := hP_prov hp; hprov_P ⟨.topL d⟩
  topR Γ := hprov_P ⟨.topR Γ⟩
  botL Δ := hprov_P ⟨.botL Δ⟩
  botR {_} hp := let ⟨d⟩ := hP_prov hp; hprov_P ⟨.botR d⟩
  andL₁ {_} B {_} hp := let ⟨d⟩ := hP_prov hp; hprov_P ⟨.andL₁ B d⟩
  andL₂ A {_ _} hp := let ⟨d⟩ := hP_prov hp; hprov_P ⟨.andL₂ A d⟩
  andR {_ _ _} h₁ h₂ := let ⟨d₁⟩ := hP_prov h₁; let ⟨d₂⟩ := hP_prov h₂; hprov_P ⟨.andR d₁ d₂⟩
  orL {_ _ _} h₁ h₂ := let ⟨d₁⟩ := hP_prov h₁; let ⟨d₂⟩ := hP_prov h₂; hprov_P ⟨.orL d₁ d₂⟩
  orR₁ {_ _} B hp := let ⟨d⟩ := hP_prov hp; hprov_P ⟨.orR₁ B d⟩
  orR₂ {_} A {_} hp := let ⟨d⟩ := hP_prov hp; hprov_P ⟨.orR₂ A d⟩
  fL f A {_} hp := let ⟨d⟩ := hP_prov hp; hprov_P ⟨.fL f A d⟩
  fR f A Ξ hp := hprov_P ⟨.fR f A Ξ fun i => Classical.choice (hP_prov (hp i))⟩
  gL g A Ξ hp := hprov_P ⟨.gL g A Ξ fun i => Classical.choice (hP_prov (hp i))⟩
  gR g A {_} hp := let ⟨d⟩ := hP_prov hp; hprov_P ⟨.gR g A d⟩
  rule r hr ρ hp := hprov_P ⟨.rule r hr ρ fun i => Classical.choice (hP_prov (hp i))⟩

/-- The local Lyndon interpolation property for `D.LE + RSet`. -/
def HasLocalLyndonProp (sig : LESig.{u}) (RSet : Set (AnalyticStructuralRule sig))
    (α : Type w) : Prop :=
  PreservesRules sig RSet α (HasLyndonInterpolant sig RSet)

@[simp] theorem hasLocalLyndonProp_iff (sig : LESig.{u})
    (RSet : Set (AnalyticStructuralRule sig)) (α : Type w) :
    HasLocalLyndonProp sig RSet α ↔
      PreservesRules sig RSet α (HasLyndonInterpolant sig RSet) := by rfl

/-- The local Maehara interpolation property for `D.LE + RSet`. -/
def HasLocalMaeharaProp (sig : LESig.{u}) (RSet : Set (AnalyticStructuralRule sig))
    (α : Type w) : Prop :=
  PreservesRules sig RSet α (HasMaeharaInterpolant sig RSet)

@[simp] theorem hasLocalMaeharaProp_iff (sig : LESig.{u})
    (RSet : Set (AnalyticStructuralRule sig)) (α : Type w) :
    HasLocalMaeharaProp sig RSet α ↔
      PreservesRules sig RSet α (HasMaeharaInterpolant sig RSet) := by rfl

/-! ### Lemma 3.4: Equivalence of Maehara and Display-Closed Lyndon Interpolation -/

private theorem provable_ofDisplayEquiv {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w} {S₁ S₂ : Sequent sig α}
    (h : DisplayEquiv sig α S₁ S₂) (hp : Provable sig RSet α S₁) :
    Provable sig RSet α S₂ :=
  hp.map (DisplayDeriv.ofDisplayEquiv h)

/-- If every sequent display-equivalent to `S` admits a Lyndon interpolant, then `S` admits a
Maehara interpolant (unconditionally for every LE-signature). -/
theorem hasMaehara_of_forall_displayEquiv_lyndon {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w} {S : Sequent sig α}
    (hL : ∀ S', DisplayEquiv sig α S S' → HasLyndonInterpolant sig RSet S') :
    HasMaeharaInterpolant sig RSet S := by
  intro h C X hplug
  have hdisp : DisplayEquiv sig α S (mkOrientedSeq X C.displayPartner) :=
    hplug ▸ display_property C X
  cases h with
  | fSort =>
    change DisplayEquiv sig α S (X, C.displayPartner) at hdisp
    obtain ⟨γ, h₁, h₂, hp, hn⟩ := hL _ hdisp
    refine ⟨γ, h₁, provable_ofDisplayEquiv (display_property C (.form .fSort γ)).symm h₂, ?_, ?_⟩
    · simpa [SeqCtx.vars_eq_displayPartner_vars] using hp
    · simpa [SeqCtx.vars_eq_displayPartner_vars] using hn
  | gSort =>
    change DisplayEquiv sig α S (C.displayPartner, X) at hdisp
    obtain ⟨γ, h₁, h₂, hp, hn⟩ := hL _ hdisp
    refine ⟨γ, h₂, provable_ofDisplayEquiv (display_property C (.form .gSort γ)).symm h₁, ?_, ?_⟩
    · simpa [SeqCtx.vars_eq_displayPartner_vars, Set.inter_comm] using hp
    · simpa [SeqCtx.vars_eq_displayPartner_vars, Set.inter_comm] using hn

/-! ### Lemma 3.5: Equivalence of Local Lyndon and Local Maehara Interpolation -/

private theorem preserves_displayEquiv_of_display {sig : LESig.{u}} {α : Type w}
    {P : Sequent sig α → Prop}
    (hd : ∀ {S₁ S₂ : Sequent sig α}, DisplayStep sig α S₁ S₂ → P S₁ → P S₂)
    {S₁ S₂ : Sequent sig α} (h : DisplayEquiv sig α S₁ S₂) (hP : P S₁) : P S₂ := by
  rw [displayEquiv_def] at h
  induction h with
  | refl => exact hP
  | tail _ hstep ih => exact hd hstep ih

/-- If the local Lyndon interpolation property holds for `D.LE + RSet`, then the local Maehara
interpolation property also holds (unconditionally for every LE-signature). -/
theorem lemma_3_5_local_maehara_of_local_lyndon {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}
    (hL : HasLocalLyndonProp sig RSet α) : HasLocalMaeharaProp sig RSet α := by
  have toM : ∀ {S}, HasLyndonInterpolant sig RSet S → HasMaeharaInterpolant sig RSet S :=
    fun h => hasMaehara_of_forall_displayEquiv_lyndon fun _ heq =>
      preserves_displayEquiv_of_display hL.display heq h
  exact
    { idAtom := fun a => toM (hL.idAtom a)
      display := fun h hp => toM (hL.display h hp.hasLyndonInterpolant)
      topHatW := fun Γ {_} hp => toM (hL.topHatW Γ hp.hasLyndonInterpolant)
      botCheckW := fun {_} Δ hp => toM (hL.botCheckW Δ hp.hasLyndonInterpolant)
      topL := fun {_} hp => toM (hL.topL hp.hasLyndonInterpolant)
      topR := fun Γ => toM (hL.topR Γ)
      botL := fun Δ => toM (hL.botL Δ)
      botR := fun {_} hp => toM (hL.botR hp.hasLyndonInterpolant)
      andL₁ := fun {_} B {_} hp => toM (hL.andL₁ B hp.hasLyndonInterpolant)
      andL₂ := fun A {_ _} hp => toM (hL.andL₂ A hp.hasLyndonInterpolant)
      andR := fun {_ _ _} h₁ h₂ => toM (hL.andR h₁.hasLyndonInterpolant h₂.hasLyndonInterpolant)
      orL := fun {_ _ _} h₁ h₂ => toM (hL.orL h₁.hasLyndonInterpolant h₂.hasLyndonInterpolant)
      orR₁ := fun {_ _} B hp => toM (hL.orR₁ B hp.hasLyndonInterpolant)
      orR₂ := fun {_} A {_} hp => toM (hL.orR₂ A hp.hasLyndonInterpolant)
      fL := fun f A {_} hp => toM (hL.fL f A hp.hasLyndonInterpolant)
      fR := fun f A Ξ hp => toM (hL.fR f A Ξ fun i => (hp i).hasLyndonInterpolant)
      gL := fun g A Ξ hp => toM (hL.gL g A Ξ fun i => (hp i).hasLyndonInterpolant)
      gR := fun g A {_} hp => toM (hL.gR g A hp.hasLyndonInterpolant)
      rule := fun r hr ρ hp => toM (hL.rule r hr ρ fun i => (hp i).hasLyndonInterpolant) }

/-- Given cut elimination for `D.LE + RSet`, the local Maehara interpolation property implies the
local Lyndon interpolation property. -/
theorem lemma_3_5_local_lyndon_of_local_maehara_of_cutElim {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}
    (hcut : ∀ S, Provable sig RSet α S → CutFreeProvable sig RSet α S)
    (hM : HasLocalMaeharaProp sig RSet α) : HasLocalLyndonProp sig RSet α := by
  refine preservesRules_of_forall_provable HasLyndonInterpolant.provable fun hp => ?_
  rcases hcut _ hp with ⟨d⟩
  exact (hM.of_cutFreeDeriv d).hasLyndonInterpolant

/-- The local Lyndon interpolation property holds for `D.LE + RSet` iff the local Maehara
interpolation property holds (unconditionally for every LE-signature and extension). -/
theorem lemma_3_5_local_lyndon_iff_local_maehara (sig : LESig.{u})
    (RSet : Set (AnalyticStructuralRule sig)) (α : Type w) :
    HasLocalLyndonProp sig RSet α ↔ HasLocalMaeharaProp sig RSet α :=
  ⟨lemma_3_5_local_maehara_of_local_lyndon,
   lemma_3_5_local_lyndon_of_local_maehara_of_cutElim fun _ => provable_iff_cutFreeProvable.mp⟩

/-! ### Context Composition, Oriented Contexts, and Valuation Extraction -/

section ContextHelpers

variable {sig : LESig.{u}} {α : Type w}

private theorem ot_cancel (a b c : OrderType) : (a.mul b).mul (c.mul b) = a.mul c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Compose an outer structure context `C` with an inner structure context `D`. -/
def ctxComp {h m : SortTag} : {s : SortTag} → Ctx sig α m s → Ctx sig α h m → Ctx sig α h s
  | _, .hole, D => D
  | _, .op o k rest sub, D => .op o k rest (ctxComp sub D)

@[simp] theorem ctxComp_hole {h m : SortTag} (D : Ctx sig α h m) :
    ctxComp (.hole : Ctx sig α m m) D = D := by rfl

@[simp] theorem ctxComp_op {h m s : SortTag} (o : StructOp sig s) (k : Fin o.arity)
    (rest : (i : Fin o.arity) → i ≠ k → Struct sig α (s.act (o.ot i)))
    (sub : Ctx sig α m (s.act (o.ot k))) (D : Ctx sig α h m) :
    ctxComp (.op o k rest sub) D = .op o k rest (ctxComp sub D) := by rfl

/-- Plugging into `ctxComp C D` is plugging into `D` followed by plugging into `C`. -/
@[simp] theorem ctxComp_plug {h m s : SortTag} (C : Ctx sig α m s) (D : Ctx sig α h m)
    (X : Struct sig α h) : (ctxComp C D).plug X = C.plug (D.plug X) := by
  induction C with
  | hole => simp
  | op o k rest sub ih =>
    simp only [ctxComp_op, Ctx.plug_op]
    refine Struct.op_congr rfl fun i j hij => ?_
    obtain rfl : i = j := Fin.ext hij
    split_ifs with h'
    · subst h'; simp [ih]
    · rfl

/-- Polarized variables of a composed structure context `ctxComp C D`. -/
theorem ctxComp_vars (pol : OrderType) {h m s : SortTag} (C : Ctx sig α m s)
    (D : Ctx sig α h m) :
    (ctxComp C D).vars pol = C.vars pol ∪ D.vars (pol.mul (SortTag.diff m s)) := by
  induction C generalizing pol with
  | hole => simp
  | op o k rest sub ih =>
    simp only [ctxComp_op, Ctx.vars_op, ih, SortTag.diff_act_right, ot_cancel, Set.union_assoc]

/-- Compose a sequent context `SC` with an inner structure context `D`. -/
def seqCtxComp {h m : SortTag} : SeqCtx sig α m → Ctx sig α h m → SeqCtx sig α h
  | .left C Δ, D => .left (ctxComp C D) Δ
  | .right Γ C, D => .right Γ (ctxComp C D)

@[simp] theorem seqCtxComp_left {h m : SortTag} (C : Ctx sig α m .fSort)
    (Δ : Struct sig α .gSort) (D : Ctx sig α h m) :
    seqCtxComp (.left C Δ) D = .left (ctxComp C D) Δ := by rfl

@[simp] theorem seqCtxComp_right {h m : SortTag} (Γ : Struct sig α .fSort)
    (C : Ctx sig α m .gSort) (D : Ctx sig α h m) :
    seqCtxComp (.right Γ C) D = .right Γ (ctxComp C D) := by rfl

/-- Plugging into `seqCtxComp SC D` is plugging into `D` followed by `SC`. -/
@[simp] theorem seqCtxComp_plug {h m : SortTag} (SC : SeqCtx sig α m) (D : Ctx sig α h m)
    (X : Struct sig α h) : (seqCtxComp SC D).plug X = SC.plug (D.plug X) := by
  cases SC <;> simp

/-- Polarized variables of a composed sequent context `seqCtxComp SC D`. -/
theorem seqCtxComp_vars (pol : OrderType) {h m : SortTag} (SC : SeqCtx sig α m)
    (D : Ctx sig α h m) :
    (seqCtxComp SC D).vars pol =
      SC.vars (pol.mul (SortTag.diff h m)) ∪ D.vars (pol.mul (SortTag.diff h m).opp) := by
  cases SC with
  | left C Δ =>
    cases h <;> cases m <;>
      simp [SeqCtx.vars_left_fSort, SeqCtx.vars_left_gSort, ctxComp_vars,
        Set.union_assoc, Set.union_left_comm, Set.union_comm]
  | right Γ C =>
    cases h <;> cases m <;>
      simp [SeqCtx.vars_right_fSort, SeqCtx.vars_right_gSort, ctxComp_vars,
        Set.union_assoc, Set.union_left_comm, Set.union_comm]

/-- Sequent context placing a hole directly opposite a partner structure `Y`. -/
def mkHoleCtx {h : SortTag} (Y : Struct sig α h.flip) : SeqCtx sig α h :=
  match h with
  | .fSort => .left .hole Y
  | .gSort => .right Y .hole

@[simp] theorem mkHoleCtx_plug {h : SortTag} (Y : Struct sig α h.flip) (X : Struct sig α h) :
    (mkHoleCtx Y).plug X = mkOrientedSeq X Y := by
  cases h with
  | fSort => exact (SeqCtx.plug_left .hole Y X).trans (by rw [Ctx.plug_hole]; rfl)
  | gSort => exact (SeqCtx.plug_right Y .hole X).trans (by rw [Ctx.plug_hole]; rfl)

@[simp] theorem mkHoleCtx_vars (pol : OrderType) {h : SortTag} (Y : Struct sig α h.flip) :
    (mkHoleCtx Y).vars pol = Y.vars pol := by
  cases h with
  | fSort =>
    exact (SeqCtx.vars_left_fSort pol .hole Y).trans (by simp)
  | gSort =>
    exact (SeqCtx.vars_right_gSort pol Y .hole).trans (by simp)

/-- Sequent context placing a structure context `c` on the `t`-side of `mkOrientedSeq _ B`. -/
def mkOrientedCtxLeft {h t : SortTag} (c : Ctx sig α h t) (B : Struct sig α t.flip) :
    SeqCtx sig α h :=
  match t with
  | .fSort => .left c B
  | .gSort => .right B c

/-- Sequent context placing a structure context `c` on the `t.flip`-side of `mkOrientedSeq A _`. -/
def mkOrientedCtxRight {h t : SortTag} (A : Struct sig α t) (c : Ctx sig α h t.flip) :
    SeqCtx sig α h :=
  match t with
  | .fSort => .right A c
  | .gSort => .left c A

@[simp] theorem mkOrientedCtxLeft_fSort {h : SortTag} (c : Ctx sig α h .fSort)
    (B : Struct sig α .gSort) : mkOrientedCtxLeft c B = .left c B := by rfl

@[simp] theorem mkOrientedCtxLeft_gSort {h : SortTag} (c : Ctx sig α h .gSort)
    (B : Struct sig α .fSort) : mkOrientedCtxLeft c B = .right B c := by rfl

@[simp] theorem mkOrientedCtxRight_fSort {h : SortTag} (A : Struct sig α .fSort)
    (c : Ctx sig α h .gSort) : mkOrientedCtxRight A c = .right A c := by rfl

@[simp] theorem mkOrientedCtxRight_gSort {h : SortTag} (A : Struct sig α .gSort)
    (c : Ctx sig α h .fSort) : mkOrientedCtxRight A c = .left c A := by rfl

@[simp] theorem mkOrientedCtxLeft_plug {h t : SortTag} (c : Ctx sig α h t)
    (B : Struct sig α t.flip) (X : Struct sig α h) :
    (mkOrientedCtxLeft c B).plug X = mkOrientedSeq (c.plug X) B := by
  cases t with
  | fSort => exact SeqCtx.plug_left c B X
  | gSort => exact SeqCtx.plug_right B c X

@[simp] theorem mkOrientedCtxRight_plug {h t : SortTag} (A : Struct sig α t)
    (c : Ctx sig α h t.flip) (X : Struct sig α h) :
    (mkOrientedCtxRight A c).plug X = mkOrientedSeq A (c.plug X) := by
  cases t with
  | fSort => exact SeqCtx.plug_right A c X
  | gSort => exact SeqCtx.plug_left c A X

private theorem seqCtx_vars_eq_of_ctx_displayEquiv {h : SortTag}
    (pol : OrderType) (C₁ C₂ : SeqCtx sig α h)
    (hdisp : ∀ Z : Struct sig α h, DisplayEquiv sig α (C₁.plug Z) (C₂.plug Z)) :
    C₁.vars pol = C₂.vars pol := by
  rw [seqCtx_vars_eq_of_uniform_display pol C₁ C₂.displayPartner
    (fun Z => (hdisp Z).trans (display_property C₂ Z)), ← SeqCtx.vars_eq_displayPartner_vars]

/-- Transport Maehara interpolant data between uniformly display-equivalent sequent contexts. -/
noncomputable def maeharaInterpData_of_ctx_displayEquiv {RSet : Set (AnalyticStructuralRule sig)}
    {h : SortTag} {C₁ C₂ : SeqCtx sig α h} {X : Struct sig α h}
    (hdisp : ∀ Z : Struct sig α h, DisplayEquiv sig α (C₁.plug Z) (C₂.plug Z))
    (d : MaeharaInterpData sig RSet C₁ X) :
    MaeharaInterpData sig RSet C₂ X :=
  MaeharaInterpData.mkOfVars d.formula d.derivLeft
    (d.derivCtx.ofDisplayEquiv (hdisp (.form h d.formula))) fun pol => by
    rw [← seqCtx_vars_eq_of_ctx_displayEquiv pol C₁ C₂ hdisp]; exact d.vars_sub pol

/-- Transport Maehara interpolant data across a complementary display swap. -/
noncomputable def maeharaInterpData_swap_of_displayEquiv {RSet : Set (AnalyticStructuralRule sig)}
    {h : SortTag} {C₁ : SeqCtx sig α h.flip} {C₂ : SeqCtx sig α h}
    {Y : Struct sig α h.flip} {X : Struct sig α h}
    (hdisp₁ : ∀ Z : Struct sig α h.flip,
      DisplayEquiv sig α (C₁.plug Z) (mkOrientedSeq (h := h) X Z))
    (hdisp₂ : ∀ Z : Struct sig α h,
      DisplayEquiv sig α (mkOrientedSeq (h := h) Z Y) (C₂.plug Z))
    (d : MaeharaInterpData sig RSet C₁ Y) :
    MaeharaInterpData sig RSet C₂ X :=
  MaeharaInterpData.mkOfVars d.formula
    (d.derivCtx.ofDisplayEquiv (hdisp₁ (.form h.flip d.formula)))
    ((show mkFormulaSeq Y d.formula = mkOrientedSeq (h := h) (.form h d.formula) Y by
        cases h <;> rfl) ▸ d.derivLeft |>.ofDisplayEquiv (hdisp₂ (.form h d.formula)))
    fun pol => by
      have hX : C₁.vars pol = X.vars pol := by
        simpa [Struct.vars_cast] using seqCtx_vars_eq_of_uniform_display pol C₁
          (cast (congrArg (Struct sig α) (SortTag.flip_flip h).symm) X)
          (fun Z => by rw [mkOrientedSeq_symm]; exact hdisp₁ Z)
      have hY : C₂.vars pol = Y.vars pol :=
        seqCtx_vars_eq_of_uniform_display pol C₂ Y fun Z => (hdisp₂ Z).symm
      rw [hY, Set.inter_comm, ← hX]; exact d.vars_sub pol

/-- Update a structural valuation `ρ` at a single metavariable `(s, id)`. -/
def updVal (ρ : (t : SortTag) → ℕ → Struct sig α t) (s : SortTag) (id : ℕ)
    (Z : Struct sig α s) : (t : SortTag) → ℕ → Struct sig α t :=
  fun t j => if h : t = s ∧ j = id then h.1 ▸ Z else ρ t j

@[simp] theorem updVal_self (ρ : (t : SortTag) → ℕ → Struct sig α t) (s : SortTag) (id : ℕ)
    (Z : Struct sig α s) : updVal ρ s id Z s id = Z := by simp [updVal]

theorem updVal_ne (ρ : (t : SortTag) → ℕ → Struct sig α t) {s t : SortTag} {id j : ℕ}
    (h : t ≠ s ∨ j ≠ id) (Z : Struct sig α s) : updVal ρ s id Z t j = ρ t j := by
  have hne : ¬ (t = s ∧ j = id) := fun ⟨h1, h2⟩ => h.elim (· h1) (· h2)
  simp [updVal, hne]

/-- Updating `ρ` at a metavariable not occurring in `M` leaves `M.inst ρ` unchanged. -/
theorem mstruct_inst_updVal_of_occCount_zero (ρ : (t : SortTag) → ℕ → Struct sig α t)
    {s : SortTag} (id : ℕ) (Z : Struct sig α s) {t : SortTag} (M : MStruct sig t)
    (h0 : M.occCount s id = 0) : M.inst (updVal ρ s id Z) = M.inst ρ := by
  induction M with
  | mvar u j =>
    simp only [MStruct.occCount_mvar] at h0
    have hne : ¬ (u = s ∧ j = id) := fun h => by simp [h] at h0
    simp only [MStruct.inst_mvar, updVal, hne, ↓reduceDIte]
  | op o args ih =>
    simp only [MStruct.occCount_op] at h0; simp only [MStruct.inst_op]
    congr 1; funext i
    exact ih i (Nat.eq_zero_of_le_zero ((Finset.single_le_sum
      (f := fun k => (args k).occCount s id) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans h0.le))

/-- Updating `ρ` at a metavariable not occurring in a metasequent leaves `M.inst ρ` unchanged. -/
theorem msequent_inst_updVal_of_occCount_zero (ρ : (t : SortTag) → ℕ → Struct sig α t)
    {s : SortTag} (id : ℕ) (Z : Struct sig α s) (M : MSequent sig)
    (h0 : M.occCount s id = 0) : M.inst (updVal ρ s id Z) = M.inst ρ := by
  rcases M with ⟨Φ, Ψ⟩
  simp only [MSequent.occCount_mk, Nat.add_eq_zero_iff] at h0; simp only [MSequent.inst_mk]
  rw [mstruct_inst_updVal_of_occCount_zero ρ id Z Φ h0.1,
    mstruct_inst_updVal_of_occCount_zero ρ id Z Ψ h0.2]

private def findUniqueFin : {n : ℕ} → (f : Fin n → ℕ) → ∑ i, f i = 1 →
    { k : Fin n // f k = 1 ∧ ∀ j, j ≠ k → f j = 0 }
  | 0, _, hsum => by simp at hsum
  | n + 1, f, hsum =>
    if h0 : f 0 = 1 then
      ⟨0, h0, fun j hj => by
        rw [Fin.sum_univ_succ] at hsum
        have hrest : ∑ i : Fin n, f i.succ = 0 := by omega
        obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun k : Fin n => f k.succ)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hrest.le)⟩
    else
      have h0' : f 0 = 0 := by
        have hle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
        omega
      let r := findUniqueFin (fun i : Fin n => f i.succ) (by rw [Fin.sum_univ_succ] at hsum; omega)
      ⟨r.1.succ, r.2.1, fun j hj => by
        by_cases hj0 : j = 0
        · subst hj0; exact h0'
        · obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
          exact r.2.2 i fun h => hj (congrArg Fin.succ h)⟩

/-- Constructively extract the unique structure context for a linear occurrence of `(s, id)`. -/
def extractMStructCtx (ρ : (t : SortTag) → ℕ → Struct sig α t) {s : SortTag} (id : ℕ) :
    {t : SortTag} → (M : MStruct sig t) → M.occCount s id = 1 → Ctx sig α s t
  | _, .mvar t j, h1 => by
    simp only [MStruct.occCount_mvar] at h1
    have h : t = s ∧ j = id := by by_contra hne; simp [hne] at h1
    exact h.1 ▸ .hole
  | _, .op o args, h1 =>
    let hk := findUniqueFin (fun i => (args i).occCount s id)
      (by simpa [MStruct.occCount_op] using h1)
    .op o hk.1 (fun i _ => (args i).inst ρ) (extractMStructCtx ρ id (args hk.1) hk.2.1)

/-- Plugging `Z` into `extractMStructCtx ρ id M h1` equals `M.inst (updVal ρ s id Z)`. -/
theorem extractMStructCtx_plug (ρ : (t : SortTag) → ℕ → Struct sig α t) {s : SortTag} (id : ℕ)
    {t : SortTag} (M : MStruct sig t) (h1 : M.occCount s id = 1) (Z : Struct sig α s) :
    (extractMStructCtx ρ id M h1).plug Z = M.inst (updVal ρ s id Z) := by
  induction M with
  | mvar u j =>
    have h : u = s ∧ j = id := by
      simp only [MStruct.occCount_mvar] at h1; by_contra hne; simp [hne] at h1
    rcases h with ⟨rfl, rfl⟩; simp [extractMStructCtx]
  | op o args ih =>
    simp only [extractMStructCtx, Ctx.plug_op, MStruct.inst_op]
    let hk := findUniqueFin (fun i => (args i).occCount s id)
      (by simpa [MStruct.occCount_op] using h1)
    refine Struct.op_congr rfl fun i j hij => ?_
    obtain rfl : i = j := Fin.ext hij
    split_ifs with heq
    · subst heq; exact heq_of_eq (ih hk.1 hk.2.1)
    · exact heq_of_eq (mstruct_inst_updVal_of_occCount_zero ρ id Z (args i) (hk.2.2 i heq)).symm

/-- Constructively extract the unique sequent context for a linear occurrence of `(s, id)`. -/
def extractMSequentCtx (ρ : (t : SortTag) → ℕ → Struct sig α t) {s : SortTag} (id : ℕ) :
    (M : MSequent sig) → M.occCount s id = 1 → SeqCtx sig α s
  | (Φ, Ψ), h1 =>
    if hL : Φ.occCount s id = 1 then .left (extractMStructCtx ρ id Φ hL) (Ψ.inst ρ)
    else .right (Φ.inst ρ) (extractMStructCtx ρ id Ψ (by
      have hsum : Φ.occCount s id + Ψ.occCount s id = 1 := by
        simpa [MSequent.occCount_mk] using h1
      omega))

/-- Plugging `Z` into `extractMSequentCtx ρ id M h1` equals `M.inst (updVal ρ s id Z)`. -/
theorem extractMSequentCtx_plug (ρ : (t : SortTag) → ℕ → Struct sig α t) {s : SortTag} (id : ℕ)
    (M : MSequent sig) (h1 : M.occCount s id = 1) (Z : Struct sig α s) :
    (extractMSequentCtx ρ id M h1).plug Z = M.inst (updVal ρ s id Z) := by
  rcases M with ⟨Φ, Ψ⟩
  have hsum : Φ.occCount s id + Ψ.occCount s id = 1 := by simpa [MSequent.occCount_mk] using h1
  dsimp only [extractMSequentCtx]; split_ifs with hL
  · simp only [SeqCtx.plug_left, MSequent.inst_mk]
    rw [extractMStructCtx_plug ρ id Φ hL Z,
      mstruct_inst_updVal_of_occCount_zero ρ id Z Ψ (by omega)]
  · simp only [SeqCtx.plug_right, MSequent.inst_mk]
    rw [mstruct_inst_updVal_of_occCount_zero ρ id Z Φ (by omega),
      extractMStructCtx_plug ρ id Ψ (by omega) Z]

private theorem mem_vars_mstruct_inst {pol : OrderType}
    {ρ : (t : SortTag) → ℕ → Struct sig α t} {s : SortTag} (M : MStruct sig s) {a : α} :
    a ∈ (M.inst ρ).vars pol ↔
      ∃ (t : SortTag) (j : ℕ),
        0 < M.occCount t j ∧ a ∈ (ρ t j).vars (pol.mul (SortTag.diff t s)) := by
  induction M generalizing pol with
  | mvar u j =>
    constructor
    · intro ha; exact ⟨u, j, by simp [MStruct.occCount_mvar], by simpa using ha⟩
    · rintro ⟨t, k, hpos, ha⟩
      simp only [MStruct.occCount_mvar] at hpos
      have h : u = t ∧ j = k := by by_contra hne; simp [hne] at hpos
      rcases h with ⟨rfl, rfl⟩; simpa using ha
  | op o args ih =>
    simp only [MStruct.inst_op, Struct.vars_op, Set.mem_iUnion, ih, MStruct.occCount_op,
      SortTag.diff_act_right, ot_cancel]
    constructor
    · rintro ⟨i, t, j, hpos, ha⟩
      exact ⟨t, j, lt_of_lt_of_le hpos (Finset.single_le_sum
        (f := fun k => (args k).occCount t j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)), ha⟩
    · rintro ⟨t, j, hpos, ha⟩
      have hex : ∃ i, 0 < (args i).occCount t j := by
        by_contra hall; push Not at hall
        have h0 : ∑ i, (args i).occCount t j = 0 :=
          Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
        omega
      rcases hex with ⟨i, hi⟩; exact ⟨i, t, j, hi, ha⟩

private theorem mem_vars_msequent_inst {pol : OrderType}
    {ρ : (t : SortTag) → ℕ → Struct sig α t} (M : MSequent sig) {a : α} :
    a ∈ Sequent.vars pol (M.inst ρ) ↔
      ∃ (t : SortTag) (j : ℕ),
        0 < M.occCount t j ∧ a ∈ (ρ t j).vars (pol.mul (SortTag.diff t .gSort)) := by
  rcases M with ⟨Φ, Ψ⟩
  have hpol : ∀ t : SortTag,
      pol.opp.mul (SortTag.diff t .fSort) = pol.mul (SortTag.diff t .gSort) := fun t => by
    cases pol <;> cases t <;> rfl
  simp only [MSequent.inst_mk, Sequent.vars_mk, Set.mem_union, mem_vars_mstruct_inst,
    MSequent.occCount_mk, hpol]
  constructor
  · rintro (⟨t, j, hpos, ha⟩ | ⟨t, j, hpos, ha⟩)
    · exact ⟨t, j, by omega, ha⟩
    · exact ⟨t, j, by omega, ha⟩
  · rintro ⟨t, j, hpos, ha⟩
    by_cases h1 : 0 < Φ.occCount t j
    · exact Or.inl ⟨t, j, h1, ha⟩
    · exact Or.inr ⟨t, j, by omega, ha⟩

/-- Monotonicity of polarized variables for extracted sequent contexts. -/
theorem extractMSequentCtx_vars_sub (pol : OrderType) (ρ : (t : SortTag) → ℕ → Struct sig α t)
    {s : SortTag} (id : ℕ) (M₁ M₂ : MSequent sig)
    (h1 : M₁.occCount s id = 1) (h2 : M₂.occCount s id = 1)
    (hsub : ∀ (t : SortTag) (j : ℕ), 0 < M₁.occCount t j → 0 < M₂.occCount t j) :
    (extractMSequentCtx ρ id M₁ h1).vars pol ⊆ (extractMSequentCtx ρ id M₂ h2).vars pol := by
  intro a ha
  cases s with
  | fSort =>
    have hvars : ∀ C : SeqCtx sig α .fSort, C.vars pol = Sequent.vars pol (C.plug .topHat) := by
      intro C; cases C <;> simp [SeqCtx.vars_left_fSort, SeqCtx.vars_right_fSort, Ctx.vars_plug]
    rw [hvars, extractMSequentCtx_plug, mem_vars_msequent_inst] at ha ⊢
    rcases ha with ⟨t, j, hpos, ha⟩; exact ⟨t, j, hsub t j hpos, ha⟩
  | gSort =>
    have hvars : ∀ C : SeqCtx sig α .gSort,
        C.vars pol = Sequent.vars pol.opp (C.plug .botCheck) := by
      intro C; cases C <;> simp [SeqCtx.vars_left_gSort, SeqCtx.vars_right_gSort, Ctx.vars_plug]
    rw [hvars, extractMSequentCtx_plug, mem_vars_msequent_inst] at ha ⊢
    rcases ha with ⟨t, j, hpos, ha⟩; exact ⟨t, j, hsub t j hpos, ha⟩

end ContextHelpers

/-! ### Lemma 3.6: Substructures of Metavariables and Conjunction/Disjunction Combinators -/

section SubstructuresOfVariables

variable {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}

/-- Sort-indexed neutral formula: `⊤` for `fSort` and `⊥` for `gSort`. -/
def sortUnit : SortTag → Formula sig α
  | .fSort => .top
  | .gSort => .bot

@[simp] theorem sortUnit_fSort : sortUnit (sig := sig) (α := α) .fSort = .top := by rfl
@[simp] theorem sortUnit_gSort : sortUnit (sig := sig) (α := α) .gSort = .bot := by rfl
@[simp] theorem sortUnit_vars (pol : OrderType) (h : SortTag) :
    (sortUnit (sig := sig) (α := α) h).vars pol = ∅ := by cases h <;> simp [sortUnit]

/-- Cut-free derivation of `X ⊢^{ε_X} sortUnit h`. -/
def cutFree_sortUnit {h : SortTag} (X : Struct sig α h) :
    CutFreeDeriv sig RSet α (mkFormulaSeq X (sortUnit h)) :=
  match h with
  | .fSort => .topR X
  | .gSort => .botL X

/-- Sort-indexed binary connective: `∧` for `fSort` and `∨` for `gSort`. -/
def sortJoin : SortTag → Formula sig α → Formula sig α → Formula sig α
  | .fSort, A, B => .and A B
  | .gSort, A, B => .or A B

@[simp] theorem sortJoin_fSort (A B : Formula sig α) : sortJoin .fSort A B = .and A B := by rfl
@[simp] theorem sortJoin_gSort (A B : Formula sig α) : sortJoin .gSort A B = .or A B := by rfl
@[simp] theorem sortJoin_vars (pol : OrderType) (h : SortTag) (A B : Formula sig α) :
    (sortJoin h A B).vars pol = A.vars pol ∪ B.vars pol := by cases h <;> simp [sortJoin]

/-- Cut-free left-weakening inside a sequent context (`∧_{L1}`). -/
noncomputable def cutFree_andL₁_ctx (C : SeqCtx sig α .fSort) {A : Formula sig α}
    (B : Formula sig α) (d : CutFreeDeriv sig RSet α (C.plug (.form .fSort A))) :
    CutFreeDeriv sig RSet α (C.plug (.form .fSort (.and A B))) :=
  (CutFreeDeriv.andL₁ B (d.ofDisplayEquiv (display_property C (.form .fSort A)))).ofDisplayEquiv
    (display_property C (.form .fSort (.and A B))).symm

/-- Cut-free left-weakening inside a sequent context (`∧_{L2}`). -/
noncomputable def cutFree_andL₂_ctx (C : SeqCtx sig α .fSort) (A : Formula sig α)
    {B : Formula sig α} (d : CutFreeDeriv sig RSet α (C.plug (.form .fSort B))) :
    CutFreeDeriv sig RSet α (C.plug (.form .fSort (.and A B))) :=
  (CutFreeDeriv.andL₂ A (d.ofDisplayEquiv (display_property C (.form .fSort B)))).ofDisplayEquiv
    (display_property C (.form .fSort (.and A B))).symm

/-- Cut-free right-weakening inside a sequent context (`∨_{R1}`). -/
noncomputable def cutFree_orR₁_ctx (C : SeqCtx sig α .gSort) {A : Formula sig α}
    (B : Formula sig α) (d : CutFreeDeriv sig RSet α (C.plug (.form .gSort A))) :
    CutFreeDeriv sig RSet α (C.plug (.form .gSort (.or A B))) :=
  (CutFreeDeriv.orR₁ B (d.ofDisplayEquiv (display_property C (.form .gSort A)))).ofDisplayEquiv
    (display_property C (.form .gSort (.or A B))).symm

/-- Cut-free right-weakening inside a sequent context (`∨_{R2}`). -/
noncomputable def cutFree_orR₂_ctx (C : SeqCtx sig α .gSort) (A : Formula sig α)
    {B : Formula sig α} (d : CutFreeDeriv sig RSet α (C.plug (.form .gSort B))) :
    CutFreeDeriv sig RSet α (C.plug (.form .gSort (.or A B))) :=
  (CutFreeDeriv.orR₂ A (d.ofDisplayEquiv (display_property C (.form .gSort B)))).ofDisplayEquiv
    (display_property C (.form .gSort (.or A B))).symm

/-- Cut-free introduction of `sortJoin` on the formula side of `mkFormulaSeq`. -/
def cutFree_sortJoin_left {h : SortTag} {X : Struct sig α h} {A B : Formula sig α}
    (d₁ : CutFreeDeriv sig RSet α (mkFormulaSeq X A))
    (d₂ : CutFreeDeriv sig RSet α (mkFormulaSeq X B)) :
    CutFreeDeriv sig RSet α (mkFormulaSeq X (sortJoin h A B)) :=
  match h with
  | .fSort => .andR d₁ d₂
  | .gSort => .orL d₁ d₂

/-- Cut-free weakening of the first component inside an arbitrary sequent context `C`. -/
noncomputable def cutFree_sortJoin_ctx₁ {h : SortTag} (C : SeqCtx sig α h) {A : Formula sig α}
    (B : Formula sig α) (d : CutFreeDeriv sig RSet α (C.plug (.form h A))) :
    CutFreeDeriv sig RSet α (C.plug (.form h (sortJoin h A B))) :=
  match h with
  | .fSort => cutFree_andL₁_ctx C B d
  | .gSort => cutFree_orR₁_ctx C B d

/-- Cut-free weakening of the second component inside an arbitrary sequent context `C`. -/
noncomputable def cutFree_sortJoin_ctx₂ {h : SortTag} (C : SeqCtx sig α h) (A : Formula sig α)
    {B : Formula sig α} (d : CutFreeDeriv sig RSet α (C.plug (.form h B))) :
    CutFreeDeriv sig RSet α (C.plug (.form h (sortJoin h A B))) :=
  match h with
  | .fSort => cutFree_andL₂_ctx C A d
  | .gSort => cutFree_orR₂_ctx C A d

/-- Finite list conjunction (`⊤` for the empty list). -/
def bigAndList : List (Formula sig α) → Formula sig α
  | [] => .top
  | A :: rest => .and A (bigAndList rest)

/-- Finite list disjunction (`⊥` for the empty list). -/
def bigOrList : List (Formula sig α) → Formula sig α
  | [] => .bot
  | A :: rest => .or A (bigOrList rest)

/-- Sort-indexed finite list join: `bigAndList` for `fSort` and `bigOrList` for `gSort`. -/
def bigJoinList (h : SortTag) : List (Formula sig α) → Formula sig α
  | [] => sortUnit h
  | A :: rest => sortJoin h A (bigJoinList h rest)

@[simp] theorem bigJoinList_nil (h : SortTag) :
    bigJoinList (sig := sig) (α := α) h [] = sortUnit h := by rfl

@[simp] theorem bigJoinList_cons (h : SortTag) (A : Formula sig α) (rest : List (Formula sig α)) :
    bigJoinList h (A :: rest) = sortJoin h A (bigJoinList h rest) := by rfl

theorem bigJoinList_fSort (L : List (Formula sig α)) :
    bigJoinList .fSort L = bigAndList L := by
  induction L with
  | nil => rfl
  | cons A rest ih => simp [bigAndList, ih]

theorem bigJoinList_gSort (L : List (Formula sig α)) :
    bigJoinList .gSort L = bigOrList L := by
  induction L with
  | nil => rfl
  | cons A rest ih => simp [bigOrList, ih]

/-- Polarized variables of `bigJoinList h L` come from formulas in `L`. -/
theorem bigJoinList_vars_sub (pol : OrderType) (h : SortTag) (L : List (Formula sig α))
    {a : α} (ha : a ∈ (bigJoinList h L).vars pol) : ∃ A ∈ L, a ∈ A.vars pol := by
  induction L with
  | nil => simp at ha
  | cons A rest ih =>
    simp only [bigJoinList_cons, sortJoin_vars, Set.mem_union] at ha
    rcases ha with ha | ha
    · exact ⟨A, List.mem_cons_self .., ha⟩
    · rcases ih ha with ⟨B, hB, haB⟩; exact ⟨B, List.mem_cons_of_mem _ hB, haB⟩

/-- Cut-free derivation of `X ⊢^{ε_X} bigJoinList h (idxs.map γ)`. -/
def cutFree_bigJoin_left {ι : Type*} {h : SortTag} (X : Struct sig α h)
    (γ : ι → Formula sig α) :
    (idxs : List ι) →
    (∀ i ∈ idxs, CutFreeDeriv sig RSet α (mkFormulaSeq X (γ i))) →
    CutFreeDeriv sig RSet α (mkFormulaSeq X (bigJoinList h (idxs.map γ)))
  | [], _ => cutFree_sortUnit X
  | i :: rest, ds =>
    cutFree_sortJoin_left (ds i (List.mem_cons_self ..))
      (cutFree_bigJoin_left X γ rest fun j hj => ds j (List.mem_cons_of_mem _ hj))

/-- Cut-free weakening from `C[γ i]` (with `i ∈ idxs`) to `C[bigJoinList h (idxs.map γ)]`. -/
noncomputable def cutFree_bigJoin_ctx {ι : Type*} {h : SortTag} (C : SeqCtx sig α h)
    (γ : ι → Formula sig α) :
    (idxs : List ι) → {i : ι} → i ∈ idxs →
    CutFreeDeriv sig RSet α (C.plug (.form h (γ i))) →
    CutFreeDeriv sig RSet α (C.plug (.form h (bigJoinList h (idxs.map γ))))
  | [], _, hi, _ => nomatch hi
  | j :: rest, i, hi, d => by
    classical
    exact if heq : i = j then cutFree_sortJoin_ctx₁ C _ (heq ▸ d)
    else cutFree_sortJoin_ctx₂ C (γ j)
      (cutFree_bigJoin_ctx C γ rest ((List.mem_cons.mp hi).resolve_left heq) d)

/-- Constructive substructure-of-metavariable lifting (Lemma 3.6). -/
noncomputable def lemma_3_6_substructures_of_variables {n : ℕ}
    (premises : Fin n → MSequent sig) (concl : MSequent sig)
    {s : SortTag} (id : ℕ)
    (hprem_lin : ∀ i : Fin n, (premises i).occCount s id ≤ 1)
    (hconcl_one : concl.occCount s id = 1)
    (hsub : ∀ (i : Fin n) (t : SortTag) (j : ℕ),
      0 < (premises i).occCount t j → 0 < concl.occCount t j)
    (hrule : ∀ ρ' : (t : SortTag) → ℕ → Struct sig α t,
      ((i : Fin n) → CutFreeDeriv sig RSet α ((premises i).inst ρ')) →
      CutFreeDeriv sig RSet α (concl.inst ρ'))
    (ρ : (t : SortTag) → ℕ → Struct sig α t)
    {h : SortTag} (D : Ctx sig α h s) (X : Struct sig α h) (hX : D.plug X = ρ s id)
    (dPrems : (i : Fin n) → CutFreeDeriv sig RSet α ((premises i).inst ρ))
    (wPrems : (i : Fin n) → MaeharaWitness sig RSet ((premises i).inst ρ)) :
    MaeharaInterpData sig RSet (seqCtxComp (extractMSequentCtx ρ id concl hconcl_one) D) X := by
  let active : List (Fin n) :=
    (List.finRange n).filter fun i => decide ((premises i).occCount s id = 1)
  let dataAt : (i : Fin n) → (hi : (premises i).occCount s id = 1) →
      MaeharaInterpData sig RSet (seqCtxComp (extractMSequentCtx ρ id (premises i) hi) D) X :=
    fun i hi =>
      wPrems i h (seqCtxComp (extractMSequentCtx ρ id (premises i) hi) D) X (by
        rw [seqCtxComp_plug, hX, extractMSequentCtx_plug]
        have hupd : updVal ρ s id (ρ s id) = ρ := by
          funext t j; dsimp only [updVal]; split_ifs with h'
          · rcases h' with ⟨rfl, rfl⟩; rfl
          · rfl
        rw [hupd])
  let γ : Fin n → Formula sig α := fun i =>
    if hi : (premises i).occCount s id = 1 then (dataAt i hi).formula else sortUnit h
  let γ₀ : Formula sig α := bigJoinList h (active.map γ)
  have hmem_act : ∀ {i : Fin n}, i ∈ active → (premises i).occCount s id = 1 := fun {_} hi => by
    have := (List.mem_filter.mp hi).2; simpa using this
  have hact_mem : ∀ {i : Fin n}, (premises i).occCount s id = 1 → i ∈ active := fun {i} hi =>
    List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hi]⟩
  refine MaeharaInterpData.mkOfVars γ₀
    (cutFree_bigJoin_left X γ active fun i hi => by
      have h1 := hmem_act hi
      exact (show γ i = (dataAt i h1).formula by simp [γ, h1]) ▸ (dataAt i h1).derivLeft)
    ?_ fun pol a ha => ?_
  · let ρ' := updVal ρ s id (D.plug (.form h γ₀))
    rw [show (seqCtxComp (extractMSequentCtx ρ id concl hconcl_one) D).plug (.form h γ₀) =
        concl.inst ρ' by rw [seqCtxComp_plug, extractMSequentCtx_plug]]
    refine hrule ρ' fun i => ?_
    by_cases h1 : (premises i).occCount s id = 1
    · rw [show (premises i).inst ρ' =
          (seqCtxComp (extractMSequentCtx ρ id (premises i) h1) D).plug (.form h γ₀) by
        rw [seqCtxComp_plug, extractMSequentCtx_plug]]
      exact cutFree_bigJoin_ctx _ γ active (hact_mem h1)
        ((show γ i = (dataAt i h1).formula by simp [γ, h1]) ▸ (dataAt i h1).derivCtx)
    · rw [msequent_inst_updVal_of_occCount_zero ρ id _ (premises i) (by have := hprem_lin i; omega)]
      exact dPrems i
  · rcases bigJoinList_vars_sub pol h (active.map γ) ha with ⟨A, hA, haA⟩
    rcases List.mem_map.mp hA with ⟨i, hi, rfl⟩
    have h1 := hmem_act hi
    rw [show γ i = (dataAt i h1).formula by simp [γ, h1]] at haA
    have ⟨hX_a, hC_a⟩ := (dataAt i h1).vars_sub pol haA
    refine ⟨hX_a, ?_⟩
    rw [seqCtxComp_vars] at hC_a ⊢
    exact hC_a.elim (fun hc => Or.inl (extractMSequentCtx_vars_sub _ ρ id (premises i) concl h1
      hconcl_one (hsub i) hc)) Or.inr

end SubstructuresOfVariables

end Papers.arxiv_2605_17161

end
