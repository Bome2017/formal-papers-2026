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
public import Papers.arxiv_2605_17161.AxiomaticExtensions

/-!
# Fundamental Logic Signatures, Analytic Rules, Canonicity, and Completeness

Formalization of Example 2.1 (Fundamental Logic, Fundamental Modal Logic, and Tense Fundamental
Modal Logic), the analytic structural rules for $p \wedge \neg p \vdash \bot$ and
$\Diamond \neg p \vdash \neg \Box p$, their algebraic correspondence and canonical-extension
canonicity (without distributivity), and soundness and completeness of the proper display calculi
$\mathbf{D.FL}$ and $\mathbf{D.TFML}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsUnarySig`, `isUnarySig_star`, `isFullyResiduated_star_of_unary`.
- `sigFund`, `fundNeg`, `sigFund_isFullyResiduated`, `sigFund_isUnary`, `FundModalFOp`,
  `FundModalGOp`, `sigFundModal`, `sigFundModal_isUnary`, `TenseFundFOp`, `TenseFundGOp`,
  `sigTenseFundModal`, `sigTenseFundModal_isFullyResiduated`, `sigTenseFundModal_isUnary`.
- `axFundNeg`, `axFundModal`, `axFund`, `axTenseFundModal`, `ruleFundNeg`, `ruleFundModal`,
  `rulesFund`, `rulesTenseFundModal`, `ruleFundNeg_toStar`.
- `validFormula_fundNeg_canonicalExt`, `validFormula_fundModal_canonicalExt`,
  `validRule_ruleFundNeg_iff`, `validRule_ruleFundModal_iff`,
  `provable_iff_leLogicDeriv_fund`, `provable_iff_leLogicDeriv_tenseFundModal`.

## Source correspondence

- `main.tex` (Section 2.1, Example 2.1, `ex:1`):
  `sigFund`, `sigFundModal`, `sigTenseFundModal`, `axFund`, `axTenseFundModal`.
- `main.tex` (Section 4.1–4.2):
  `ruleFundNeg`, `ruleFundModal`, `validFormula_fundNeg_canonicalExt`,
  `validFormula_fundModal_canonicalExt`, `validRule_ruleFundNeg_iff`,
  `validRule_ruleFundModal_iff`, `provable_iff_leLogicDeriv_fund`,
  `provable_iff_leLogicDeriv_tenseFundModal`.

## Formalization notes

None.
-/

public section

universe u v w

namespace Papers.arxiv_2605_17161

open DisplayCalculus Order.CanonicalExtension

/-! ### Unary Signatures and Helper Operations -/

/-- A lattice-expansion signature is *unary* (at most unary) if every primitive connective has
arity at most `1`. -/
def IsUnarySig (sig : LESig.{u}) : Prop :=
  ∀ {s : SortTag} (o : sig.Op s), sig.arity o ≤ 1

@[simp] theorem isUnarySig_iff (sig : LESig.{u}) :
    IsUnarySig sig ↔ ∀ {s : SortTag} (o : sig.Op s), sig.arity o ≤ 1 := by rfl

private theorem unaryFinEq {n : ℕ} (hn : n ≤ 1) (i j : Fin n) : i = j :=
  Fin.ext (by omega)

/-- Every structural connective of a unary signature has arity at most `1`. -/
theorem isUnarySig_structOp {sig : LESig.{u}} (hU : IsUnarySig sig) {s : SortTag}
    (so : StructOp sig s) : so.arity ≤ 1 := by
  cases so with | prim o => exact hU o | res o _ _ => exact hU o

/-- The residuated expansion `sig.star` of a unary signature is again unary. -/
theorem isUnarySig_star {sig : LESig.{u}} (hU : IsUnarySig sig) : IsUnarySig sig.star :=
  fun so => isUnarySig_structOp hU so

/-- The residuated expansion `sig.star` of any unary signature is fully residuated. -/
theorem isFullyResiduated_star_of_unary {sig : LESig.{u}} (hU : IsUnarySig sig) :
    sig.star.IsFullyResiduated := by
  rw [LESig.isFullyResiduated_def]
  intro s so k
  cases so with
  | prim o => change (sig.starPrimRes (.prim o) k).isSome = true; rfl
  | res o k₀ hnone =>
    have har : sig.arity o ≤ 1 := hU o
    have hklt : k.val < sig.arity o := k.isLt
    have hk₀ : k₀.val < sig.arity o := k₀.isLt
    let k' : Fin (sig.arity o) := k
    have hk : k' = k₀ := Fin.ext (by omega)
    change (if h : k' = k₀ then some _ else none).isSome = true
    simp [hk]; rfl

/-- Apply a unary primitive connective `o` to a single formula `φ`. -/
@[expose] def fUnary {sig : LESig.{u}} {α : Type w} {s : SortTag} (o : sig.Op s)
    (φ : Formula sig α) : Formula sig α :=
  .app o (fun _ => φ)

@[simp] theorem fUnary_subst {sig : LESig.{u}} {α β : Type w} {s : SortTag} (o : sig.Op s)
    (σ : α → Formula sig β) (φ : Formula sig α) :
    (fUnary o φ).subst σ = fUnary o (φ.subst σ) := by
  simp [fUnary]

theorem fUnary_vars {sig : LESig.{u}} {α : Type w} {s : SortTag} (o : sig.Op s)
    (har : sig.arity o = 1) (ε : OrderType) (hot : ∀ i, sig.ot o i = ε)
    (pol : OrderType) (φ : Formula sig α) :
    (fUnary o φ).vars pol = φ.vars (pol.mul ε) := by
  simp only [fUnary, Formula.vars_app]; ext a; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨i, hi⟩ => by rwa [hot i] at hi, fun ha => ⟨⟨0, by omega⟩, by rwa [hot]⟩⟩

/-- Apply a structural connective `so` whose arguments all have sort `t` to a single structure. -/
@[expose] def sUnary {sig : LESig.{u}} {α : Type w} {s : SortTag} (so : StructOp sig s)
    (t : SortTag) (ht : ∀ i : Fin so.arity, s.act (so.ot i) = t)
    (X : Struct sig α t) : Struct sig α s :=
  .op so (fun i => cast (congrArg (Struct sig α) (ht i).symm) X)

/-- Definitional equation for `sUnary`. -/
theorem sUnary_def {sig : LESig.{u}} {α : Type w} {s : SortTag} (so : StructOp sig s)
    (t : SortTag) (ht : ∀ i : Fin so.arity, s.act (so.ot i) = t) (X : Struct sig α t) :
    sUnary so t ht X = .op so (fun i => cast (congrArg (Struct sig α) (ht i).symm) X) := by
  rfl

theorem sUnary_vars {sig : LESig.{u}} {α : Type w} {s : SortTag} (so : StructOp sig s)
    (har : so.arity = 1) (ε : OrderType) (hot : ∀ i, so.ot i = ε) (t : SortTag)
    (ht : ∀ i : Fin so.arity, s.act (so.ot i) = t) (pol : OrderType) (X : Struct sig α t) :
    (sUnary so t ht X).vars pol = X.vars (pol.mul ε) := by
  simp only [sUnary, Struct.vars_op]; ext a; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨i, hi⟩ => by rwa [Struct.vars_cast _ (ht i).symm, hot i] at hi,
    fun ha => ⟨⟨0, by omega⟩, by rwa [Struct.vars_cast _ (ht ⟨0, by omega⟩).symm, hot]⟩⟩

/-- Apply a structural connective `so` whose arguments all have sort `t` to a metastructure. -/
@[expose] def mUnary {sig : LESig.{u}} {s : SortTag} (so : StructOp sig s) (t : SortTag)
    (ht : ∀ i : Fin so.arity, s.act (so.ot i) = t) (M : MStruct sig t) : MStruct sig s :=
  .op so (fun i => cast (congrArg (MStruct sig) (ht i).symm) M)

theorem mUnary_inst {sig : LESig.{u}} {α : Type w} {s : SortTag} (so : StructOp sig s)
    (t : SortTag) (ht : ∀ i : Fin so.arity, s.act (so.ot i) = t)
    (M : MStruct sig t) (ρ : (u : SortTag) → ℕ → Struct sig α u) :
    (mUnary so t ht M).inst ρ = sUnary so t ht (M.inst ρ) := by
  simp only [mUnary, sUnary, MStruct.inst_op]; congr 1; funext i; cases ht i; rfl

theorem mUnary_occCount {sig : LESig.{u}} {s : SortTag} (so : StructOp sig s)
    (har : so.arity = 1) (t : SortTag) (ht : ∀ i : Fin so.arity, s.act (so.ot i) = t)
    (M : MStruct sig t) (u : SortTag) (id : ℕ) :
    (mUnary so t ht M).occCount u id = M.occCount u id := by
  simp only [mUnary, MStruct.occCount_op]
  have h1 : ∀ i : Fin so.arity,
      (cast (congrArg (MStruct sig) (ht i).symm) M).occCount u id = M.occCount u id := fun i => by
    cases ht i; rfl
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, har, one_smul]

theorem mUnary_allPrim {sig : LESig.{u}} {s : SortTag} (so : StructOp sig s)
    (har : so.arity = 1) (t : SortTag) (ht : ∀ i : Fin so.arity, s.act (so.ot i) = t)
    (M : MStruct sig t) :
    (mUnary so t ht M).AllPrim ↔ so.isPrim ∧ M.AllPrim := by
  simp only [mUnary, MStruct.allPrim_op]
  exact ⟨fun ⟨hp, ha⟩ => ⟨hp, by have h0 := ha ⟨0, by omega⟩; cases ht ⟨0, by omega⟩; exact h0⟩,
    fun ⟨hp, hM⟩ => ⟨hp, fun i => by cases ht i; exact hM⟩⟩

private theorem mstructToStar_cast {sig : LESig.{u}} {s₁ s₂ : SortTag} (h : s₁ = s₂)
    (M : MStruct sig s₁) :
    mstructToStar (cast (congrArg (MStruct sig) h) M) =
      cast (congrArg (MStruct sig.star) h) (mstructToStar M) := by
  subst h; rfl

private theorem analyticStructuralRule_ext {sig : LESig.{u}}
    {r₁ r₂ : AnalyticStructuralRule sig} (hnum : r₁.numPrem = r₂.numPrem)
    (hprem : HEq r₁.premises r₂.premises) (hconcl : r₁.concl = r₂.concl) : r₁ = r₂ := by
  cases r₁; cases r₂; simp only at hnum hprem hconcl; subst hnum hprem hconcl; rfl

/-! ### Example 2.1: Fundamental Logic and Tense Fundamental Modal Logic -/

/-- Primitive $\mathcal{G}$-connective of Fundamental Logic: $\{\neg\}$. -/
inductive FundGOp : Type 0
  | neg : FundGOp
  deriving DecidableEq

/-- The LE-signature of **Fundamental Logic**: $\mathcal{F} = \emptyset$,
$\mathcal{G} = \{\neg\}$ with unary antitone self-Galois negation $\neg \dashv \neg$. -/
@[expose] def sigFund : LESig.{0} where
  Op | .fSort => PEmpty | .gSort => FundGOp
  arity := fun {s} o => match s, o with | .fSort, o => nomatch o | .gSort, .neg => 1
  ot := fun {s} o _ => match s, o with | .fSort, o => nomatch o | .gSort, .neg => .dual
  primRes := fun {s} o _ => match s, o with | .fSort, o => nomatch o | .gSort, .neg => some .neg
  primRes_arity := by
    intro s o k o' h; cases s with | fSort => exact nomatch o | gSort => cases o; cases o'; rfl
  primRes_ot := by
    intro s o k o' h j; cases s with
    | fSort => exact nomatch o
    | gSort =>
      cases o; cases o'
      obtain rfl : j = k := Subsingleton.elim j k
      rw [OrderType.resOT_self]; rfl
  primRes_symm := by
    intro s o k o' h; cases s with | fSort => exact nomatch o | gSort => cases o; cases o'; rfl

/-- The negation connective $\neg$ of `sigFund`. -/
@[expose] def fundNeg : sigFund.Op .gSort := .neg

/-- `sigFund` is fully residuated (`¬ ⊣ ¬`). -/
theorem sigFund_isFullyResiduated : sigFund.IsFullyResiduated := by
  rw [LESig.isFullyResiduated_def]
  intro s o k; cases s with | fSort => exact nomatch o | gSort => cases o; rfl

/-- `sigFund` is a unary signature. -/
theorem sigFund_isUnary : IsUnarySig sigFund := by
  intro s o; cases s with | fSort => exact nomatch o | gSort => cases o; exact le_rfl

/-- Primitive $\mathcal{F}$-connectives of Fundamental Modal Logic (Example 2.1): $\{\Diamond\}$. -/
inductive FundModalFOp : Type 0
  | dia : FundModalFOp
  deriving DecidableEq

/-- Primitive $\mathcal{G}$-connectives of Fundamental Modal Logic (Example 2.1):
$\{\neg, \Box\}$. -/
inductive FundModalGOp : Type 0
  | neg : FundModalGOp
  | box : FundModalGOp
  deriving DecidableEq

/-- The LE-signature of **Fundamental Modal Logic** (Example 2.1):
$\mathcal{F} = \{\Diamond\}$, $\mathcal{G} = \{\neg, \Box\}$, with $\neg \dashv \neg$ and
unresiduated unary monotone modalities $\Diamond, \Box$. -/
@[expose] def sigFundModal : LESig.{0} where
  Op | .fSort => FundModalFOp | .gSort => FundModalGOp
  arity := fun {s} o => match s, o with | .fSort, .dia => 1 | .gSort, .neg => 1 | .gSort, .box => 1
  ot := fun {s} o _ => match s, o with
    | .fSort, .dia => .pos | .gSort, .neg => .dual | .gSort, .box => .pos
  primRes := fun {s} o _ => match s, o with
    | .fSort, .dia => none | .gSort, .neg => some .neg | .gSort, .box => none
  primRes_arity := by intro s o k o' h; cases s <;> cases o <;> cases h; rfl
  primRes_ot := by
    intro s o k o' h j; cases s <;> cases o <;> cases h
    obtain rfl : j = k := Subsingleton.elim j k
    rw [OrderType.resOT_self]; rfl
  primRes_symm := by intro s o k o' h; cases s <;> cases o <;> cases h; rfl

/-- `sigFundModal` is a unary signature. -/
theorem sigFundModal_isUnary : IsUnarySig sigFundModal := by
  intro s o; cases s <;> cases o <;> exact le_rfl

/-- Primitive $\mathcal{F}$-connectives of Tense Fundamental Modal Logic (Example 2.1):
$\{\Diamond, \blacklozenge\}$. -/
inductive TenseFundFOp : Type 0
  | dia : TenseFundFOp
  | bdia : TenseFundFOp
  deriving DecidableEq

/-- Primitive $\mathcal{G}$-connectives of Tense Fundamental Modal Logic (Example 2.1):
$\{\neg, \Box, \blacksquare\}$. -/
inductive TenseFundGOp : Type 0
  | neg : TenseFundGOp
  | box : TenseFundGOp
  | bbox : TenseFundGOp
  deriving DecidableEq

/-- The LE-signature of **Tense Fundamental Modal Logic** (Example 2.1):
$\mathcal{F}^* = \{\Diamond, \blacklozenge\}$, $\mathcal{G}^* = \{\neg, \Box, \blacksquare\}$,
with $\Diamond \dashv \blacksquare$, $\blacklozenge \dashv \Box$, and $\neg \dashv \neg$. -/
@[expose] def sigTenseFundModal : LESig.{0} where
  Op | .fSort => TenseFundFOp | .gSort => TenseFundGOp
  arity := fun {s} o => match s, o with
    | .fSort, .dia => 1 | .fSort, .bdia => 1
    | .gSort, .neg => 1 | .gSort, .box => 1 | .gSort, .bbox => 1
  ot := fun {s} o _ => match s, o with
    | .fSort, .dia => .pos | .fSort, .bdia => .pos
    | .gSort, .neg => .dual | .gSort, .box => .pos | .gSort, .bbox => .pos
  primRes := fun {s} o _ => match s, o with
    | .fSort, .dia => some .bbox | .fSort, .bdia => some .box
    | .gSort, .neg => some .neg | .gSort, .box => some .bdia | .gSort, .bbox => some .dia
  primRes_arity := by intro s o k o' h; cases s <;> cases o <;> cases h <;> rfl
  primRes_ot := by
    intro s o k o' h j; cases s <;> cases o <;> cases h <;>
      (obtain rfl : j = k := Subsingleton.elim j k; rw [OrderType.resOT_self]; rfl)
  primRes_symm := by intro s o k o' h; cases s <;> cases o <;> cases h <;> rfl

/-- `sigTenseFundModal` is fully residuated. -/
theorem sigTenseFundModal_isFullyResiduated : sigTenseFundModal.IsFullyResiduated := by
  rw [LESig.isFullyResiduated_def]; intro s o k; cases s <;> cases o <;> rfl

/-- `sigTenseFundModal` is a unary signature. -/
theorem sigTenseFundModal_isUnary : IsUnarySig sigTenseFundModal := by
  intro s o; cases s <;> cases o <;> exact le_rfl

/-- The primitive $\Diamond$ connective of `sigTenseFundModal`. -/
abbrev tfDia : sigTenseFundModal.Op .fSort := TenseFundFOp.dia
/-- The primitive $\blacklozenge$ connective of `sigTenseFundModal`. -/
abbrev tfBdia : sigTenseFundModal.Op .fSort := TenseFundFOp.bdia
/-- The primitive $\neg$ connective of `sigTenseFundModal`. -/
abbrev tfNeg : sigTenseFundModal.Op .gSort := TenseFundGOp.neg
/-- The primitive $\Box$ connective of `sigTenseFundModal`. -/
abbrev tfBox : sigTenseFundModal.Op .gSort := TenseFundGOp.box
/-- The primitive $\blacksquare$ connective of `sigTenseFundModal`. -/
abbrev tfBbox : sigTenseFundModal.Op .gSort := TenseFundGOp.bbox

/-! ### Axioms and Analytic Structural Rules -/

/-- Schematic axiom set for $p \wedge \neg p \vdash \bot$ over any signature with negation
`negOp`. -/
def axFundNeg {sig : LESig.{u}} (negOp : sig.Op .gSort) (α : Type w) :
    Set (Formula sig α × Formula sig α) :=
  { p | ∃ φ : Formula sig α, p = (.and φ (fUnary negOp φ), .bot) }

/-- Schematic axiom set for $\Diamond \neg p \vdash \neg \Box p$. -/
def axFundModal {sig : LESig.{u}} (negOp : sig.Op .gSort) (diaOp : sig.Op .fSort)
    (boxOp : sig.Op .gSort) (α : Type w) :
    Set (Formula sig α × Formula sig α) :=
  { p | ∃ φ : Formula sig α,
      p = (fUnary diaOp (fUnary negOp φ), fUnary negOp (fUnary boxOp φ)) }

/-- Axioms of Fundamental Logic ($p \wedge \neg p \vdash \bot$). -/
def axFund (α : Type w) : Set (Formula sigFund α × Formula sigFund α) :=
  axFundNeg fundNeg α

/-- Axioms of Tense Fundamental Modal Logic ($p \wedge \neg p \vdash \bot$ and
$\Diamond \neg p \vdash \neg \Box p$). -/
def axTenseFundModal (α : Type w) :
    Set (Formula sigTenseFundModal α × Formula sigTenseFundModal α) :=
  axFundNeg tfNeg α ∪ axFundModal tfNeg tfDia tfBox α

private theorem formula_subst_comp {sig : LESig.{u}} {α β γ : Type w}
    (τ : β → Formula sig γ) (σ : α → Formula sig β) (φ : Formula sig α) :
    (φ.subst σ).subst τ = φ.subst (fun a => (σ a).subst τ) := by
  induction φ with
  | atom _ | bot | top => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | app _ _ ih => simp [ih]

private theorem formula_subst_id {sig : LESig.{u}} {α : Type w} (φ : Formula sig α) :
    φ.subst Formula.atom = φ := by
  induction φ with
  | atom _ | bot | top => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | app _ _ ih => simp [ih]

private theorem leLogicDeriv_subst_map {sig : LESig.{u}} {α β : Type w}
    {ax₁ : Set (Formula sig α × Formula sig α)} {ax₂ : Set (Formula sig β × Formula sig β)}
    (τ : α → Formula sig β)
    (hax : ∀ p ∈ ax₁, ∀ σ : α → Formula sig β, LELogicDeriv sig ax₂ (p.1.subst σ) (p.2.subst σ))
    {φ ψ : Formula sig α} (hd : LELogicDeriv sig ax₁ φ ψ) :
    LELogicDeriv sig ax₂ (φ.subst τ) (ψ.subst τ) := by
  induction hd generalizing τ with
  | axMem h => exact hax _ h τ
  | subst σ _ ih => rw [formula_subst_comp, formula_subst_comp]; exact ih (fun a => (σ a).subst τ)
  | refl _ => exact .refl _
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ τ) (ih₂ τ)
  | botL _ => rw [Formula.subst_bot]; exact .botL _
  | topR _ => rw [Formula.subst_top]; exact .topR _
  | andL₁ _ _ => rw [Formula.subst_and]; exact .andL₁ _ _
  | andL₂ _ _ => rw [Formula.subst_and]; exact .andL₂ _ _
  | andR _ _ ih₁ ih₂ => rw [Formula.subst_and]; exact .andR (ih₁ τ) (ih₂ τ)
  | orR₁ _ _ => rw [Formula.subst_or]; exact .orR₁ _ _
  | orR₂ _ _ => rw [Formula.subst_or]; exact .orR₂ _ _
  | orL _ _ ih₁ ih₂ => rw [Formula.subst_or]; exact .orL (ih₁ τ) (ih₂ τ)
  | appBot f k args =>
    have h := LELogicDeriv.appBot (ax := ax₂) f k (fun i => (args i).subst τ)
    simpa [Formula.subst_app, apply_ite (Formula.subst τ),
      show (Formula.botOT (sig.ot f k)).subst τ = Formula.botOT (sig.ot f k) by
        cases sig.ot f k with
        | pos => exact Formula.subst_bot τ
        | dual => exact Formula.subst_top τ] using h
  | appOr f k args φ ψ =>
    have h := LELogicDeriv.appOr (ax := ax₂) f k (fun i => (args i).subst τ)
      (φ.subst τ) (ψ.subst τ)
    simpa [Formula.subst_app, apply_ite (Formula.subst τ),
      show (Formula.orOT (sig.ot f k) φ ψ).subst τ =
        Formula.orOT (sig.ot f k) (φ.subst τ) (ψ.subst τ) by
        cases sig.ot f k with
        | pos => exact Formula.subst_or τ φ ψ
        | dual => exact Formula.subst_and τ φ ψ] using h
  | appTop g k args =>
    have h := LELogicDeriv.appTop (ax := ax₂) g k (fun i => (args i).subst τ)
    simpa [Formula.subst_app, apply_ite (Formula.subst τ),
      show (Formula.topOT (sig.ot g k)).subst τ = Formula.topOT (sig.ot g k) by
        cases sig.ot g k with
        | pos => exact Formula.subst_top τ
        | dual => exact Formula.subst_bot τ] using h
  | appAnd g k args φ ψ =>
    have h := LELogicDeriv.appAnd (ax := ax₂) g k (fun i => (args i).subst τ)
      (φ.subst τ) (ψ.subst τ)
    simpa [Formula.subst_app, apply_ite (Formula.subst τ),
      show (Formula.andOT (sig.ot g k) φ ψ).subst τ =
        Formula.andOT (sig.ot g k) (φ.subst τ) (ψ.subst τ) by
        cases sig.ot g k with
        | pos => exact Formula.subst_and τ φ ψ
        | dual => exact Formula.subst_or τ φ ψ] using h
  | @appMono s o k args φ ψ _ ih =>
    have h := LELogicDeriv.appMono (ax := ax₂) o k (fun i => (args i).subst τ)
      (by cases hst : SortTag.fSort.act (sig.ot o k) <;> simpa [hst] using ih τ)
    simpa [Formula.subst_app, apply_ite (Formula.subst τ)] using h
  | @resFwd s o k o' hres args ψ _ ih =>
    have h := LELogicDeriv.resFwd (ax := ax₂) o k hres (fun i => (args i).subst τ) (ψ.subst τ)
      (by cases s <;> simpa [Formula.subst_app] using ih τ)
    cases hst : s.act (sig.ot o k) <;>
      simpa [hst, Formula.subst_app, apply_ite (Formula.subst τ)] using h
  | @resBwd s o k o' hres args ψ _ ih =>
    have h := LELogicDeriv.resBwd (ax := ax₂) o k hres (fun i => (args i).subst τ) (ψ.subst τ)
      (by cases hst : s.act (sig.ot o k) <;>
            simpa [hst, Formula.subst_app, apply_ite (Formula.subst τ)] using ih τ)
    cases s <;> simpa [Formula.subst_app] using h

/-- Whenever `α` contains an atomic variable `a₀`, `axFundNeg` generates the exact same
`LELogicDeriv` relation as the single-variable axiom `{ p ∧ ¬ p ⊢ ⊥ }`. -/
theorem leLogicDeriv_axFundNeg_iff_single {sig : LESig.{u}} {α : Type w}
    (negOp : sig.Op .gSort) (a₀ : α) {φ ψ : Formula sig α} :
    LELogicDeriv sig (axFundNeg negOp α) φ ψ ↔
      LELogicDeriv sig {(.and (.atom a₀) (fUnary negOp (.atom a₀)), .bot)} φ ψ := by
  constructor <;> intro hd
  · simpa [formula_subst_id] using leLogicDeriv_subst_map Formula.atom (fun p hp σ => by
      rcases hp with ⟨χ, rfl⟩
      have h0 := LELogicDeriv.axMem (sig := sig)
        (ax := {(.and (.atom a₀) (fUnary negOp (.atom a₀)), .bot)}) (Set.mem_singleton _)
      simpa [fUnary] using LELogicDeriv.subst (fun _ => χ.subst σ) h0) hd
  · simpa [formula_subst_id] using leLogicDeriv_subst_map Formula.atom (fun p hp σ => by
      rcases Set.mem_singleton_iff.mp hp with rfl
      have hmem : ((Formula.and (.atom a₀) (fUnary negOp (.atom a₀))).subst σ,
          Formula.bot.subst σ) ∈ axFundNeg negOp α := ⟨σ a₀, by simp [fUnary]⟩
      exact .axMem hmem) hd

/-- Whenever `α` contains an atomic variable `a₀`, `axTenseFundModal` generates the exact same
`LELogicDeriv` relation as `{ p ∧ ¬ p ⊢ ⊥, ◇ ¬ p ⊢ ¬ □ p }`. -/
theorem leLogicDeriv_axTenseFundModal_iff_pair {α : Type w} (a₀ : α)
    {φ ψ : Formula sigTenseFundModal α} :
    LELogicDeriv sigTenseFundModal (axTenseFundModal α) φ ψ ↔
      LELogicDeriv sigTenseFundModal
        { (.and (.atom a₀) (fUnary tfNeg (.atom a₀)), .bot),
          (fUnary tfDia (fUnary tfNeg (.atom a₀)),
           fUnary tfNeg (fUnary tfBox (.atom a₀))) } φ ψ := by
  set ax₀ : Set (Formula sigTenseFundModal α × Formula sigTenseFundModal α) :=
    { (.and (.atom a₀) (fUnary tfNeg (.atom a₀)), .bot),
      (fUnary tfDia (fUnary tfNeg (.atom a₀)), fUnary tfNeg (fUnary tfBox (.atom a₀))) }
  constructor <;> intro hd
  · simpa [formula_subst_id] using leLogicDeriv_subst_map Formula.atom (fun p hp σ => by
      rcases hp with ⟨χ, rfl⟩ | ⟨χ, rfl⟩
      · simpa [fUnary] using LELogicDeriv.subst (fun _ => χ.subst σ)
          (LELogicDeriv.axMem (ax := ax₀) (Or.inl rfl))
      · simpa [fUnary] using LELogicDeriv.subst (fun _ => χ.subst σ)
          (LELogicDeriv.axMem (ax := ax₀) (Or.inr rfl))) hd
  · simpa [formula_subst_id] using leLogicDeriv_subst_map Formula.atom (fun p hp σ => by
      rcases hp with rfl | rfl
      · exact .axMem (Or.inl ⟨σ a₀, by simp [fUnary]⟩)
      · exact .axMem (Or.inr ⟨σ a₀, by simp [fUnary]⟩)) hd

/-- Every argument of an antitone $\mathcal{G}$-connective has sort `.fSort`. -/
theorem negArgSort {sig : LESig.{u}} (negOp : sig.Op .gSort)
    (hot : ∀ i, sig.ot negOp i = .dual) (i : Fin (StructOp.prim negOp).arity) :
    SortTag.gSort.act ((StructOp.prim negOp).ot i) = .fSort := by
  have hi : (StructOp.prim negOp).ot i = sig.ot negOp i := StructOp.ot_prim negOp i
  rw [hi, hot i]; rfl

/-- Every argument of a monotone $\mathcal{F}$-connective has sort `.fSort`. -/
theorem fPosArgSort {sig : LESig.{u}} (fOp : sig.Op .fSort)
    (hot : ∀ i, sig.ot fOp i = .pos) (i : Fin (StructOp.prim fOp).arity) :
    SortTag.fSort.act ((StructOp.prim fOp).ot i) = .fSort := by
  have hi : (StructOp.prim fOp).ot i = sig.ot fOp i := StructOp.ot_prim fOp i
  rw [hi, hot i]; rfl

/-- Every argument of a monotone $\mathcal{G}$-connective has sort `.gSort`. -/
theorem gPosArgSort {sig : LESig.{u}} (gOp : sig.Op .gSort)
    (hot : ∀ i, sig.ot gOp i = .pos) (i : Fin (StructOp.prim gOp).arity) :
    SortTag.gSort.act ((StructOp.prim gOp).ot i) = .gSort := by
  have hi : (StructOp.prim gOp).ot i = sig.ot gOp i := StructOp.ot_prim gOp i
  rw [hi, hot i]; rfl

/-- The analytic structural rule $(X \vdash \check{\neg} X) / (X \vdash Y)$ corresponding to
the fundamental negation axiom $p \wedge \neg p \vdash \bot$. -/
def ruleFundNeg {sig : LESig.{u}} (negOp : sig.Op .gSort)
    (har : sig.arity negOp = 1) (hot : ∀ i, sig.ot negOp i = .dual) :
    AnalyticStructuralRule sig where
  numPrem := 1
  premises := fun _ =>
    (.mvar .fSort 0, mUnary (.prim negOp) .fSort (negArgSort negOp hot) (.mvar .fSort 0))
  concl := (.mvar .fSort 0, .mvar .gSort 0)
  concl_linear := fun s id => by
    simp only [MSequent.occCount_mk, MStruct.occCount_mvar]
    cases s <;> simp only [reduceCtorEq, false_and, ↓reduceIte, true_and] <;> split_ifs <;> omega
  prem_subset_concl := fun _ s id h => by
    simp only [MSequent.occCount_mk, MStruct.occCount_mvar,
      mUnary_occCount (.prim negOp) har .fSort (negArgSort negOp hot)] at h ⊢
    cases s <;> simp only [reduceCtorEq, false_and, ↓reduceIte, true_and] at h ⊢ <;>
      split_ifs at h ⊢ <;> omega

@[simp] theorem ruleFundNeg_numPrem {sig : LESig.{u}} (negOp : sig.Op .gSort)
    (har : sig.arity negOp = 1) (hot : ∀ i, sig.ot negOp i = .dual) :
    (ruleFundNeg negOp har hot).numPrem = 1 := by rfl

@[simp] theorem ruleFundNeg_premises {sig : LESig.{u}} (negOp : sig.Op .gSort)
    (har : sig.arity negOp = 1) (hot : ∀ i, sig.ot negOp i = .dual)
    (i : Fin (ruleFundNeg negOp har hot).numPrem) :
    (ruleFundNeg negOp har hot).premises i =
      (.mvar .fSort 0, mUnary (.prim negOp) .fSort (negArgSort negOp hot) (.mvar .fSort 0)) := by
  rfl

@[simp] theorem ruleFundNeg_concl {sig : LESig.{u}} (negOp : sig.Op .gSort)
    (har : sig.arity negOp = 1) (hot : ∀ i, sig.ot negOp i = .dual) :
    (ruleFundNeg negOp har hot).concl = (.mvar .fSort 0, .mvar .gSort 0) := by rfl

/-- Lifting `ruleFundNeg` to `sig.star` produces `ruleFundNeg` for `.prim negOp` in `sig.star`. -/
theorem ruleFundNeg_toStar {sig : LESig.{u}} (negOp : sig.Op .gSort)
    (har : sig.arity negOp = 1) (hot : ∀ i, sig.ot negOp i = .dual) :
    ruleToStar (ruleFundNeg negOp har hot) =
      ruleFundNeg (sig := sig.star) (.prim negOp) har hot := by
  have h1 : mstructToStar (mUnary (.prim negOp) .fSort (negArgSort negOp hot) (.mvar .fSort 0)) =
      mUnary (sig := sig.star) (.prim (.prim negOp)) .fSort
        (negArgSort (sig := sig.star) (.prim negOp) hot) (.mvar .fSort 0) := by
    simp only [mUnary, mstructToStar_op]; congr 1; funext i
    have hi : SortTag.gSort.act ((StructOp.prim negOp).ot i) = .fSort := negArgSort negOp hot i
    exact (mstructToStar_cast hi.symm (.mvar .fSort 0)).trans (by simp [mstructToStar_mvar]; rfl)
  refine analyticStructuralRule_ext rfl ?_ ?_
  · refine heq_of_eq (funext fun i => ?_)
    have hL : (ruleToStar (ruleFundNeg negOp har hot)).premises i =
        msequentToStar (.mvar .fSort 0,
          mUnary (.prim negOp) .fSort (negArgSort negOp hot) (.mvar .fSort 0)) :=
      ruleToStar_premises (ruleFundNeg negOp har hot) i
    have hR : (ruleFundNeg (sig := sig.star) (.prim negOp) har hot).premises i =
        (.mvar .fSort 0, mUnary (sig := sig.star) (.prim (.prim negOp)) .fSort
          (negArgSort (sig := sig.star) (.prim negOp) hot) (.mvar .fSort 0)) := rfl
    rw [hL, hR, msequentToStar_mk, mstructToStar_mvar, h1]
  · have hL : (ruleToStar (ruleFundNeg negOp har hot)).concl =
        msequentToStar (.mvar .fSort 0, .mvar .gSort 0) :=
      ruleToStar_concl (ruleFundNeg negOp har hot)
    have hR : (ruleFundNeg (sig := sig.star) (.prim negOp) har hot).concl =
        (.mvar .fSort 0, .mvar .gSort 0) := rfl
    rw [hL, hR, msequentToStar_mk, mstructToStar_mvar, mstructToStar_mvar]

/-- The interpolation-safe analytic structural rule
$(X \vdash \check{\neg} \hat{\blacklozenge} Y) / (X \vdash \check{\blacksquare} \check{\neg} Y)$
corresponding to the fundamental modal axiom $\Diamond \neg p \vdash \neg \Box p$. -/
def ruleFundModal {sig : LESig.{u}} (negOp : sig.Op .gSort) (bdiaOp : sig.Op .fSort)
    (bboxOp : sig.Op .gSort)
    (harNeg : sig.arity negOp = 1) (hotNeg : ∀ i, sig.ot negOp i = .dual)
    (harBdia : sig.arity bdiaOp = 1) (hotBdia : ∀ i, sig.ot bdiaOp i = .pos)
    (harBbox : sig.arity bboxOp = 1) (hotBbox : ∀ i, sig.ot bboxOp i = .pos) :
    AnalyticStructuralRule sig where
  numPrem := 1
  premises := fun _ =>
    (.mvar .fSort 0,
     mUnary (.prim negOp) .fSort (negArgSort negOp hotNeg)
       (mUnary (.prim bdiaOp) .fSort (fPosArgSort bdiaOp hotBdia) (.mvar .fSort 1)))
  concl :=
    (.mvar .fSort 0,
     mUnary (.prim bboxOp) .gSort (gPosArgSort bboxOp hotBbox)
       (mUnary (.prim negOp) .fSort (negArgSort negOp hotNeg) (.mvar .fSort 1)))
  concl_linear := fun s id => by
    simp only [MSequent.occCount_mk, MStruct.occCount_mvar,
      mUnary_occCount (.prim bboxOp) harBbox .gSort (gPosArgSort bboxOp hotBbox),
      mUnary_occCount (.prim negOp) harNeg .fSort (negArgSort negOp hotNeg)]
    cases s with
    | fSort => simp only [true_and]; split_ifs <;> omega
    | gSort => simp only [reduceCtorEq, false_and, ↓reduceIte]; omega
  prem_subset_concl := fun _ s id h => by
    simp only [MSequent.occCount_mk, MStruct.occCount_mvar,
      mUnary_occCount (.prim bboxOp) harBbox .gSort (gPosArgSort bboxOp hotBbox),
      mUnary_occCount (.prim negOp) harNeg .fSort (negArgSort negOp hotNeg),
      mUnary_occCount (.prim bdiaOp) harBdia .fSort (fPosArgSort bdiaOp hotBdia)] at h ⊢
    cases s with
    | fSort =>
      simp only [true_and] at h ⊢
      split_ifs at h ⊢ <;> omega
    | gSort =>
      simp only [reduceCtorEq, false_and, ↓reduceIte] at h ⊢
      omega

@[simp] theorem ruleFundModal_numPrem {sig : LESig.{u}} (negOp : sig.Op .gSort)
    (bdiaOp : sig.Op .fSort) (bboxOp : sig.Op .gSort)
    (harNeg : sig.arity negOp = 1) (hotNeg : ∀ i, sig.ot negOp i = .dual)
    (harBdia : sig.arity bdiaOp = 1) (hotBdia : ∀ i, sig.ot bdiaOp i = .pos)
    (harBbox : sig.arity bboxOp = 1) (hotBbox : ∀ i, sig.ot bboxOp i = .pos) :
    (ruleFundModal negOp bdiaOp bboxOp harNeg hotNeg harBdia hotBdia harBbox
      hotBbox).numPrem = 1 := by rfl

@[simp] theorem ruleFundModal_premises {sig : LESig.{u}} (negOp : sig.Op .gSort)
    (bdiaOp : sig.Op .fSort) (bboxOp : sig.Op .gSort)
    (harNeg : sig.arity negOp = 1) (hotNeg : ∀ i, sig.ot negOp i = .dual)
    (harBdia : sig.arity bdiaOp = 1) (hotBdia : ∀ i, sig.ot bdiaOp i = .pos)
    (harBbox : sig.arity bboxOp = 1) (hotBbox : ∀ i, sig.ot bboxOp i = .pos)
    (i : Fin (ruleFundModal negOp bdiaOp bboxOp harNeg hotNeg harBdia hotBdia harBbox
      hotBbox).numPrem) :
    (ruleFundModal negOp bdiaOp bboxOp harNeg hotNeg harBdia hotBdia harBbox hotBbox).premises i =
      (.mvar .fSort 0,
       mUnary (.prim negOp) .fSort (negArgSort negOp hotNeg)
         (mUnary (.prim bdiaOp) .fSort (fPosArgSort bdiaOp hotBdia) (.mvar .fSort 1))) := by rfl

@[simp] theorem ruleFundModal_concl {sig : LESig.{u}} (negOp : sig.Op .gSort)
    (bdiaOp : sig.Op .fSort) (bboxOp : sig.Op .gSort)
    (harNeg : sig.arity negOp = 1) (hotNeg : ∀ i, sig.ot negOp i = .dual)
    (harBdia : sig.arity bdiaOp = 1) (hotBdia : ∀ i, sig.ot bdiaOp i = .pos)
    (harBbox : sig.arity bboxOp = 1) (hotBbox : ∀ i, sig.ot bboxOp i = .pos) :
    (ruleFundModal negOp bdiaOp bboxOp harNeg hotNeg harBdia hotBdia harBbox hotBbox).concl =
      (.mvar .fSort 0,
       mUnary (.prim bboxOp) .gSort (gPosArgSort bboxOp hotBbox)
         (mUnary (.prim negOp) .fSort (negArgSort negOp hotNeg) (.mvar .fSort 1))) := by rfl

/-- Every structural connective in the conclusion of `ruleFundModal` is primitive. -/
theorem ruleFundModal_allPrimConcl {sig : LESig.{u}} (negOp : sig.Op .gSort)
    (bdiaOp : sig.Op .fSort) (bboxOp : sig.Op .gSort)
    (harNeg : sig.arity negOp = 1) (hotNeg : ∀ i, sig.ot negOp i = .dual)
    (harBdia : sig.arity bdiaOp = 1) (hotBdia : ∀ i, sig.ot bdiaOp i = .pos)
    (harBbox : sig.arity bboxOp = 1) (hotBbox : ∀ i, sig.ot bboxOp i = .pos) :
    (ruleFundModal negOp bdiaOp bboxOp harNeg hotNeg harBdia hotBdia harBbox
      hotBbox).AllPrimConcl := by
  simp [AnalyticStructuralRule.allPrimConcl_iff, ruleFundModal_concl,
    mUnary_allPrim (.prim bboxOp) harBbox, mUnary_allPrim (.prim negOp) harNeg,
    StructOp.isPrim_prim]

/-- Structural rule set of the display calculus $\mathbf{D.FL}$ for Fundamental Logic. -/
def rulesFund : Set (AnalyticStructuralRule sigFund) :=
  { ruleFundNeg fundNeg rfl (fun _ => rfl) }

@[simp] theorem mem_rulesFund_iff (r : AnalyticStructuralRule sigFund) :
    r ∈ rulesFund ↔ r = ruleFundNeg fundNeg rfl (fun _ => rfl) := by
  simp [rulesFund]

/-- Structural rule set of the display calculus $\mathbf{D.TFML}$ for Tense Fundamental Modal
Logic. -/
def rulesTenseFundModal : Set (AnalyticStructuralRule sigTenseFundModal) :=
  { ruleFundNeg tfNeg rfl (fun _ => rfl),
    ruleFundModal tfNeg tfBdia tfBbox rfl (fun _ => rfl) rfl (fun _ => rfl) rfl (fun _ => rfl) }

@[simp] theorem mem_rulesTenseFundModal_iff (r : AnalyticStructuralRule sigTenseFundModal) :
    r ∈ rulesTenseFundModal ↔
      r = ruleFundNeg tfNeg rfl (fun _ => rfl) ∨
      r = ruleFundModal tfNeg tfBdia tfBbox rfl (fun _ => rfl) rfl (fun _ => rfl)
        rfl (fun _ => rfl) := by
  simp [rulesTenseFundModal]

/-! ### Cut-Free Application Helpers -/

/-- Transport a cut-free derivation of `mkFormulaSeq Y A` across a sort equality. -/
def cutFree_mkFormulaSeq_cast {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)}
    {α : Type w} {s₁ s₂ : SortTag} (hs : s₁ = s₂) (Y : Struct sig α s₁) (A : Formula sig α)
    (d : CutFreeDeriv sig RSet α (mkFormulaSeq Y A)) :
    CutFreeDeriv sig RSet α (mkFormulaSeq (cast (congrArg (Struct sig α) hs) Y) A) := by
  subst hs; exact d

/-- Direct cut-free application of `ruleFundNeg` to a sequent `(Γ, ¬̌ Γ)`. -/
def cutFree_ruleFundNeg_apply {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)}
    {α : Type w} (negOp : sig.Op .gSort)
    (har : sig.arity negOp = 1) (hot : ∀ i, sig.ot negOp i = .dual)
    (hmem : ruleFundNeg negOp har hot ∈ RSet)
    {Γ : Struct sig α .fSort} (Δ : Struct sig α .gSort)
    (dPrem : CutFreeDeriv sig RSet α
      (Γ, sUnary (.prim negOp) .fSort (negArgSort negOp hot) Γ)) :
    CutFreeDeriv sig RSet α (Γ, Δ) := by
  let ρ : (s : SortTag) → ℕ → Struct sig α s | .fSort, _ => Γ | .gSort, _ => Δ
  have hconcl : (ruleFundNeg negOp har hot).concl.inst ρ = (Γ, Δ) := by
    simp only [ruleFundNeg_concl, MSequent.inst_mk, MStruct.inst_mvar]; rfl
  have hprem : ∀ i : Fin (ruleFundNeg negOp har hot).numPrem,
      ((ruleFundNeg negOp har hot).premises i).inst ρ =
        (Γ, sUnary (.prim negOp) .fSort (negArgSort negOp hot) Γ) := fun _ => by
    simp only [ruleFundNeg_premises, MSequent.inst_mk, MStruct.inst_mvar,
      mUnary_inst (.prim negOp) .fSort (negArgSort negOp hot)]; rfl
  rw [← hconcl]
  exact CutFreeDeriv.rule (ruleFundNeg negOp har hot) hmem ρ fun i => (hprem i).symm ▸ dPrem

/-- Direct cut-free application of `ruleFundModal` to `(Γ, ¬̌ ♦̂ Υ)`. -/
def cutFree_ruleFundModal_apply {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)}
    {α : Type w} (negOp : sig.Op .gSort) (bdiaOp : sig.Op .fSort) (bboxOp : sig.Op .gSort)
    (harNeg : sig.arity negOp = 1) (hotNeg : ∀ i, sig.ot negOp i = .dual)
    (harBdia : sig.arity bdiaOp = 1) (hotBdia : ∀ i, sig.ot bdiaOp i = .pos)
    (harBbox : sig.arity bboxOp = 1) (hotBbox : ∀ i, sig.ot bboxOp i = .pos)
    (hmem : ruleFundModal negOp bdiaOp bboxOp harNeg hotNeg harBdia hotBdia harBbox
      hotBbox ∈ RSet)
    {Γ Υ : Struct sig α .fSort}
    (dPrem : CutFreeDeriv sig RSet α
      (Γ, sUnary (.prim negOp) .fSort (negArgSort negOp hotNeg)
        (sUnary (.prim bdiaOp) .fSort (fPosArgSort bdiaOp hotBdia) Υ))) :
    CutFreeDeriv sig RSet α
      (Γ, sUnary (.prim bboxOp) .gSort (gPosArgSort bboxOp hotBbox)
        (sUnary (.prim negOp) .fSort (negArgSort negOp hotNeg) Υ)) := by
  let ρ : (s : SortTag) → ℕ → Struct sig α s
    | .fSort, 0 => Γ | .fSort, _ + 1 => Υ | .gSort, _ => .botCheck
  let r := ruleFundModal negOp bdiaOp bboxOp harNeg hotNeg harBdia hotBdia harBbox hotBbox
  have hconcl : r.concl.inst ρ =
      (Γ, sUnary (.prim bboxOp) .gSort (gPosArgSort bboxOp hotBbox)
        (sUnary (.prim negOp) .fSort (negArgSort negOp hotNeg) Υ)) := by
    simp only [r, ruleFundModal_concl, MSequent.inst_mk, MStruct.inst_mvar,
      mUnary_inst (.prim bboxOp) .gSort (gPosArgSort bboxOp hotBbox),
      mUnary_inst (.prim negOp) .fSort (negArgSort negOp hotNeg)]; rfl
  have hprem : ∀ i : Fin r.numPrem, (r.premises i).inst ρ =
      (Γ, sUnary (.prim negOp) .fSort (negArgSort negOp hotNeg)
        (sUnary (.prim bdiaOp) .fSort (fPosArgSort bdiaOp hotBdia) Υ)) := fun _ => by
    simp only [r, ruleFundModal_premises, MSequent.inst_mk, MStruct.inst_mvar,
      mUnary_inst (.prim negOp) .fSort (negArgSort negOp hotNeg),
      mUnary_inst (.prim bdiaOp) .fSort (fPosArgSort bdiaOp hotBdia)]; rfl
  rw [← hconcl]; exact CutFreeDeriv.rule r hmem ρ fun i => (hprem i).symm ▸ dPrem

/-! ### Canonical-Extension Canonicity and Completeness of `D.FL` and `D.TFML` -/

section CanonicityAndCompleteness

private theorem piExt_cast_unary {L : Type v} [Lattice L] {n : ℕ} (hn : n = 1)
    {ε : Fin n → Bool} {g : (Fin n → L) → L} (v : Fin n → Order.CanonicalExtension L) :
    piExt ε g v = piExt (fun i : Fin 1 => ε (i.cast hn.symm))
      (fun w => g (fun i => w (i.cast hn))) (fun i : Fin 1 => v (i.cast hn.symm)) := by
  subst hn; rfl

private theorem piExt_neg_closedOfFilter_unary {sig : LESig.{u}} (A : LEAlgebra.{u, v} sig)
    (negOp : sig.Op .gSort) (har : sig.arity negOp = 1) (hot : ∀ i, sig.ot negOp i = .dual)
    (F : Order.PFilter A.Carrier) :
    A.canonicalExt.interp negOp (fun _ => closedOfFilter F) =
      ⨆ a ∈ (F : Set A.Carrier), toCE (A.interp negOp (fun _ => a)) := by
  change piExt (fun i => (sig.ot negOp i).toBool) (A.interp negOp) (fun _ => closedOfFilter F) = _
  rw [piExt_cast_unary har]; exact piExt_unary_neg_closedOfFilter (by simp [hot]) _ F

private theorem piExt_pos_openOfIdeal_unary {sig : LESig.{u}} (A : LEAlgebra.{u, v} sig)
    (boxOp : sig.Op .gSort) (har : sig.arity boxOp = 1) (hot : ∀ i, sig.ot boxOp i = .pos)
    (I : Order.Ideal A.Carrier) :
    A.canonicalExt.interp boxOp (fun _ => openOfIdeal I) =
      ⨆ a ∈ (I : Set A.Carrier), toCE (A.interp boxOp (fun _ => a)) := by
  change piExt (fun i => (sig.ot boxOp i).toBool) (A.interp boxOp) (fun _ => openOfIdeal I) = _
  rw [piExt_cast_unary har]; exact piExt_unary_pos_openOfIdeal (by simp [hot]) _ I

private theorem isOpen_neg_of_isClosed {sig : LESig.{u}} (A : LEAlgebra.{u, v} sig)
    (negOp : sig.Op .gSort) (hot : ∀ i, sig.ot negOp i = .dual)
    {k : Order.CanonicalExtension A.Carrier} (hk : IsClosed k) :
    IsOpen (A.canonicalExt.interp negOp (fun _ => k)) := by
  change IsOpen (piExt (fun i => (sig.ot negOp i).toBool) (A.interp negOp) (fun _ => k))
  exact isOpen_piExt_of_isOpen_isClosed (A.interp_isOrderType negOp) fun i => by simp [hot i, hk]

private theorem neg_anti_alg {sig : LESig.{u}} (A : LEAlgebra.{u, v} sig)
    (negOp : sig.Op .gSort) (har : sig.arity negOp = 1) (hot : ∀ i, sig.ot negOp i = .dual)
    {x y : A.Carrier} (hxy : x ≤ y) :
    A.interp negOp (fun _ => y) ≤ A.interp negOp (fun _ => x) := by
  have hm := A.interp_mono_coord negOp ⟨0, by omega⟩ (fun _ => x) (by simpa [hot] using hxy)
  have h1 : Function.update (fun _ : Fin (sig.arity negOp) => x) ⟨0, by omega⟩ y = fun _ => y :=
    funext fun i => by cases unaryFinEq (by omega) i ⟨0, by omega⟩; simp
  rwa [h1, Function.update_eq_self] at hm

private theorem pos_mono_ce {sig : LESig.{u}} (C : CompleteLEAlgebra.{u, v} sig)
    {s : SortTag} (o : sig.Op s) (har : sig.arity o = 1) (hot : ∀ i, sig.ot o i = .pos)
    {x y : C.Carrier} (hxy : x ≤ y) :
    C.interp o (fun _ => x) ≤ C.interp o (fun _ => y) := by
  have hm := C.interp_mono_coord o ⟨0, by omega⟩ (fun _ => x) (by simpa [hot] using hxy)
  have h1 : Function.update (fun _ : Fin (sig.arity o) => x) ⟨0, by omega⟩ y = fun _ => y :=
    funext fun i => by cases unaryFinEq (by omega) i ⟨0, by omega⟩; simp
  rwa [h1, Function.update_eq_self] at hm

/-- **Canonicity of $p \wedge \neg p \vdash \bot$** (without distributivity): if an LE-algebra `A`
with unary antitone negation `negOp` validates `a ⊓ ¬ a ≤ ⊥`, then its canonical extension
`A.canonicalExt` also validates `u ⊓ ¬^π u ≤ ⊥`. -/
theorem validFormula_fundNeg_canonicalExt {sig : LESig.{u}} (A : LEAlgebra.{u, v} sig)
    (negOp : sig.Op .gSort) (har : sig.arity negOp = 1) (hot : ∀ i, sig.ot negOp i = .dual)
    (hax : ∀ a : A.Carrier, a ⊓ A.interp negOp (fun _ => a) ≤ ⊥) :
    ∀ u : Order.CanonicalExtension A.Carrier,
      u ⊓ A.canonicalExt.interp negOp (fun _ => u) ≤ ⊥ := by
  intro u; rw [le_iff_forall_isClosed_le]; intro k hk hku
  have hkk : k ≤ A.canonicalExt.interp negOp (fun _ => k) :=
    le_trans (le_trans hku inf_le_right)
      (neg_anti_alg A.canonicalExt.toLEAlgebra negOp har hot (le_trans hku inf_le_left))
  rcases (isClosed_def k).mp hk with ⟨F, rfl⟩
  rw [piExt_neg_closedOfFilter_unary A negOp har hot F] at hkk
  let U : Set A.Carrier := (fun a => A.interp negOp (fun _ => a)) '' (F : Set A.Carrier)
  have hUne : U.Nonempty := F.nonempty.image _
  have hUdir : DirectedOn (· ≤ ·) U := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨A.interp negOp (fun _ => a ⊓ b), ⟨a ⊓ b, F.inf_mem ha hb, rfl⟩,
      neg_anti_alg A negOp har hot inf_le_left, neg_anti_alg A negOp har hot inf_le_right⟩
  have hsup : (⨆ a ∈ (F : Set A.Carrier), toCE (A.interp negOp (fun _ => a))) =
      ⨆ b ∈ U, toCE b :=
    le_antisymm
      (iSup₂_le fun a ha => le_iSup₂_of_le (A.interp negOp (fun _ => a)) ⟨a, ha, rfl⟩ le_rfl)
      (iSup₂_le (by rintro _ ⟨a, ha, rfl⟩; exact le_iSup₂_of_le a ha le_rfl))
  rw [hsup] at hkk
  rcases ((isClosed_closedOfFilter F).le_iSup_of_directed hUne hUdir).mp hkk with
    ⟨_, ⟨a, ha, rfl⟩, hle⟩
  have hbot : (⊥ : A.Carrier) ∈ F :=
    F.mem_of_le (hax a) (F.inf_mem ha (closedOfFilter_le_toCE_iff.mp hle))
  exact (closedOfFilter_le_toCE_iff.mpr hbot).trans_eq toCE_bot

/-- **Canonicity of $\Diamond \neg p \vdash \neg \Box p$** (without distributivity): if an
LE-algebra `A` with self-Galois unary antitone `negOp`, unary monotone `diaOp`, and unary monotone
`boxOp` validates `◇ (¬ a) ≤ ¬ (□ a)`, then `A.canonicalExt` validates
`◇^σ (¬^π u) ≤ ¬^π (□^π u)`. -/
theorem validFormula_fundModal_canonicalExt {sig : LESig.{u}} (A : LEAlgebra.{u, v} sig)
    (negOp : sig.Op .gSort) (diaOp : sig.Op .fSort) (boxOp : sig.Op .gSort)
    (harNeg : sig.arity negOp = 1) (hotNeg : ∀ i, sig.ot negOp i = .dual)
    (harDia : sig.arity diaOp = 1) (hotDia : ∀ i, sig.ot diaOp i = .pos)
    (harBox : sig.arity boxOp = 1) (hotBox : ∀ i, sig.ot boxOp i = .pos)
    (hgalCE : ∀ x y : Order.CanonicalExtension A.Carrier,
      x ≤ A.canonicalExt.interp negOp (fun _ => y) ↔
      y ≤ A.canonicalExt.interp negOp (fun _ => x))
    (hax : ∀ a : A.Carrier,
      A.interp diaOp (fun _ => A.interp negOp (fun _ => a)) ≤
        A.interp negOp (fun _ => A.interp boxOp (fun _ => a))) :
    ∀ u : Order.CanonicalExtension A.Carrier,
      A.canonicalExt.interp diaOp (fun _ => A.canonicalExt.interp negOp (fun _ => u)) ≤
        A.canonicalExt.interp negOp (fun _ => A.canonicalExt.interp boxOp (fun _ => u)) := by
  intro u
  let S : Set A.canonicalExt.Carrier :=
    { k | IsClosed (A := A.Carrier) k ∧ k ≤ A.canonicalExt.interp negOp (fun _ => u) }
  have hnu : A.canonicalExt.interp negOp (fun _ => u) = sSup S :=
    eq_sSup_isClosed (A.canonicalExt.interp negOp (fun _ => u))
  have hdiaS : A.canonicalExt.interp diaOp (fun _ => sSup S) =
      ⨆ k ∈ S, A.canonicalExt.interp diaOp (fun _ => k) := by
    have hcomp := A.canonicalExt.completeF diaOp ⟨0, by omega⟩
      (fun _ => (⊥ : A.canonicalExt.Carrier)) S
    simp only [hotDia] at hcomp
    have hupd : ∀ z : A.canonicalExt.Carrier,
        Function.update (fun _ : Fin (sig.arity diaOp) =>
          (⊥ : A.canonicalExt.Carrier)) ⟨0, by omega⟩ z = fun _ => z := fun z =>
      funext fun i => by cases unaryFinEq (by omega) i ⟨0, by omega⟩; simp
    simpa [hupd] using hcomp
  rw [hnu, hdiaS]; refine iSup₂_le fun k ⟨hk, hku⟩ => ?_
  have hbox := pos_mono_ce A.canonicalExt boxOp harBox hotBox ((hgalCE k u).mp hku)
  have hneg : A.canonicalExt.interp negOp
      (fun _ => A.canonicalExt.interp boxOp (fun _ => A.canonicalExt.interp negOp (fun _ => k))) ≤
      A.canonicalExt.interp negOp (fun _ => A.canonicalExt.interp boxOp (fun _ => u)) :=
    neg_anti_alg A.canonicalExt.toLEAlgebra negOp harNeg hotNeg hbox
  refine le_trans ?_ hneg
  refine (hgalCE _ _).mpr ?_
  rcases (isOpen_def _).mp (isOpen_neg_of_isClosed A negOp hotNeg hk) with ⟨I, hI⟩
  rw [hI, piExt_pos_openOfIdeal_unary A boxOp harBox hotBox I]
  refine iSup₂_le fun b hb => ?_
  have hk_le : k ≤ toCE (A.interp negOp (fun _ => b)) := by
    have h1 := (hgalCE (toCE b) k).mp (hI ▸ toCE_le_openOfIdeal_iff.mpr hb)
    have h2 : A.canonicalExt.interp negOp (fun _ => toCE b) =
        toCE (A.interp negOp (fun _ => b)) :=
      (A.toCEHom.map_interp negOp (fun _ => b)).symm
    rwa [h2] at h1
  have hstep1 : A.canonicalExt.interp diaOp (fun _ => k) ≤
      A.canonicalExt.interp diaOp (fun _ => toCE (A.interp negOp (fun _ => b))) :=
    pos_mono_ce A.canonicalExt diaOp harDia hotDia hk_le
  have hstep2 : A.canonicalExt.interp diaOp (fun _ => toCE (A.interp negOp (fun _ => b))) =
      toCE (A.interp diaOp (fun _ => A.interp negOp (fun _ => b))) :=
    (A.toCEHom.map_interp diaOp (fun _ => A.interp negOp (fun _ => b))).symm
  have hstep3 : toCE (A.interp diaOp (fun _ => A.interp negOp (fun _ => b))) ≤
      toCE (A.interp negOp (fun _ => A.interp boxOp (fun _ => b))) := toCE_mono (hax b)
  have hstep4 : toCE (A.interp negOp (fun _ => A.interp boxOp (fun _ => b))) =
      A.canonicalExt.interp negOp (fun _ => toCE (A.interp boxOp (fun _ => b))) :=
    A.toCEHom.map_interp negOp (fun _ => A.interp boxOp (fun _ => b))
  have hdia_k : A.canonicalExt.interp diaOp (fun _ => k) ≤
      A.canonicalExt.interp negOp (fun _ => toCE (A.interp boxOp (fun _ => b))) :=
    (hstep1.trans_eq hstep2).trans (hstep3.trans_eq hstep4)
  exact (hgalCE _ _).mp hdia_k

private theorem evalMStruct_mUnary_prim {sig : LESig.{u}} (C : CompleteLEAlgebra.{u, v} sig)
    {s t : SortTag} (o : sig.Op s) (ht : ∀ i : Fin (StructOp.prim o).arity,
      s.act ((StructOp.prim o).ot i) = t) (M : MStruct sig t) (ρ : (u : SortTag) → ℕ → C.Carrier) :
    evalMStruct C ρ (mUnary (.prim o) t ht M) = C.interp o (fun _ => evalMStruct C ρ M) := by
  simp only [mUnary, evalMStruct_op]
  exact (CompleteLEAlgebra.interpStructOp_prim C o (fun i =>
    evalMStruct C ρ (cast (congrArg (MStruct sig) (ht i).symm) M))).trans (by
      congr 1; funext i; generalize ht i = heq; cases heq; rfl)

/-- Algebraic equivalence of `ruleFundNeg` and $p \wedge \neg p \vdash \bot$ on any complete
LE-algebra with antitone unary `negOp`. -/
theorem validRule_ruleFundNeg_iff {sig : LESig.{u}} (C : CompleteLEAlgebra.{u, v} sig)
    (negOp : sig.Op .gSort) (har : sig.arity negOp = 1) (hot : ∀ i, sig.ot negOp i = .dual) :
    ValidRule C (ruleFundNeg negOp har hot) ↔
      ∀ x : C.Carrier, x ⊓ C.interp negOp (fun _ => x) ≤ ⊥ := by
  rw [validRule_iff]; constructor
  · intro h x
    let ρ : (t : SortTag) → ℕ → C.Carrier
      | .fSort, _ => x ⊓ C.interp negOp (fun _ => x) | .gSort, _ => ⊥
    have hprem : ∀ i : Fin (ruleFundNeg negOp har hot).numPrem,
        evalMStruct C ρ ((ruleFundNeg negOp har hot).premises i).1 ≤
        evalMStruct C ρ ((ruleFundNeg negOp har hot).premises i).2 := fun _ => by
      simp only [ruleFundNeg_premises, evalMStruct_mvar, evalMStruct_mUnary_prim]
      exact le_trans inf_le_right (neg_anti_alg C.toLEAlgebra negOp har hot inf_le_left)
    simpa [ruleFundNeg_concl, ρ] using h ρ hprem
  · intro hax ρ hprem
    have h0 := hprem ⟨0, Nat.zero_lt_one⟩
    simp only [ruleFundNeg_premises, ruleFundNeg_concl, evalMStruct_mvar,
      evalMStruct_mUnary_prim] at h0 ⊢
    exact le_trans (by rw [← inf_eq_left.mpr h0]; exact hax (ρ .fSort 0)) bot_le

/-- Algebraic equivalence of `ruleFundModal` and $\Diamond \neg p \vdash \neg \Box p$ on any
complete LE-algebra with unary adjunctions $\Diamond \dashv \blacksquare$,
$\blacklozenge \dashv \Box$, and $\neg \dashv \neg$. -/
theorem validRule_ruleFundModal_iff {sig : LESig.{u}} (C : CompleteLEAlgebra.{u, v} sig)
    (negOp : sig.Op .gSort) (diaOp bdiaOp : sig.Op .fSort) (boxOp bboxOp : sig.Op .gSort)
    (harNeg : sig.arity negOp = 1) (hotNeg : ∀ i, sig.ot negOp i = .dual)
    (harDia : sig.arity diaOp = 1) (hotDia : ∀ i, sig.ot diaOp i = .pos)
    (harBdia : sig.arity bdiaOp = 1) (hotBdia : ∀ i, sig.ot bdiaOp i = .pos)
    (harBbox : sig.arity bboxOp = 1) (hotBbox : ∀ i, sig.ot bboxOp i = .pos)
    (hgalNeg : ∀ x y : C.Carrier,
      x ≤ C.interp negOp (fun _ => y) ↔ y ≤ C.interp negOp (fun _ => x))
    (hadjDia : ∀ x y : C.Carrier,
      C.interp diaOp (fun _ => x) ≤ y ↔ x ≤ C.interp bboxOp (fun _ => y))
    (hadjBox : ∀ x y : C.Carrier,
      C.interp bdiaOp (fun _ => x) ≤ y ↔ x ≤ C.interp boxOp (fun _ => y)) :
    ValidRule C (ruleFundModal negOp bdiaOp bboxOp harNeg hotNeg harBdia hotBdia harBbox hotBbox) ↔
      ∀ x : C.Carrier,
        C.interp diaOp (fun _ => C.interp negOp (fun _ => x)) ≤
          C.interp negOp (fun _ => C.interp boxOp (fun _ => x)) := by
  rw [validRule_iff]; constructor
  · intro h x
    let ρ : (t : SortTag) → ℕ → C.Carrier
      | .fSort, 0 => C.interp negOp (fun _ => x)
      | .fSort, _ + 1 => C.interp boxOp (fun _ => x) | .gSort, _ => ⊥
    have hprem : ∀ i : Fin (ruleFundModal negOp bdiaOp bboxOp harNeg hotNeg harBdia hotBdia
        harBbox hotBbox).numPrem,
        evalMStruct C ρ ((ruleFundModal negOp bdiaOp bboxOp harNeg hotNeg harBdia hotBdia
          harBbox hotBbox).premises i).1 ≤
        evalMStruct C ρ ((ruleFundModal negOp bdiaOp bboxOp harNeg hotNeg harBdia hotBdia
          harBbox hotBbox).premises i).2 := fun _ => by
      simp only [ruleFundModal_premises, evalMStruct_mvar, evalMStruct_mUnary_prim]
      exact neg_anti_alg C.toLEAlgebra negOp harNeg hotNeg ((hadjBox _ _).mpr le_rfl)
    have hconcl := h ρ hprem
    simp only [ruleFundModal_concl, evalMStruct_mvar, evalMStruct_mUnary_prim] at hconcl
    exact (hadjDia _ _).mpr hconcl
  · intro hax ρ hprem
    have h0 := hprem ⟨0, Nat.zero_lt_one⟩
    simp only [ruleFundModal_premises, ruleFundModal_concl, evalMStruct_mvar,
      evalMStruct_mUnary_prim] at h0 ⊢
    have h2 : ρ .fSort 1 ≤ C.interp boxOp (fun _ => C.interp negOp (fun _ => ρ .fSort 0)) :=
      (hadjBox _ _).mp ((hgalNeg _ _).mp h0)
    exact (hadjDia _ _).mp (calc
      C.interp diaOp (fun _ => ρ .fSort 0)
        ≤ C.interp diaOp (fun _ =>
            C.interp negOp (fun _ => C.interp negOp (fun _ => ρ .fSort 0))) :=
          pos_mono_ce C diaOp harDia hotDia ((hgalNeg _ _).mpr le_rfl)
      _ ≤ C.interp negOp (fun _ =>
            C.interp boxOp (fun _ => C.interp negOp (fun _ => ρ .fSort 0))) :=
          hax _
      _ ≤ C.interp negOp (fun _ => ρ .fSort 1) :=
          neg_anti_alg C.toLEAlgebra negOp harNeg hotNeg h2)

/-- Provability of every instance of $p \wedge \neg p \vdash \bot$ in `DisplayDeriv` using
`ruleFundNeg`. -/
theorem provable_fundNeg_axiom {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)}
    {α : Type w} (negOp : sig.Op .gSort) (har : sig.arity negOp = 1)
    (hot : ∀ i, sig.ot negOp i = .dual) (hmem : ruleFundNeg negOp har hot ∈ RSet)
    (φ : Formula sig α) :
    Provable sig RSet α (.form .fSort (.and φ (fUnary negOp φ)), .form .gSort .bot) := by
  have d1 : CutFreeDeriv sig RSet α
      (.form .fSort (.and φ (fUnary negOp φ)),
       sUnary (.prim negOp) .fSort (negArgSort negOp hot)
         (.form .fSort (.and φ (fUnary negOp φ)))) :=
    .andL₂ φ (.gL negOp (fun _ => φ) _ fun i =>
      cutFree_mkFormulaSeq_cast (negArgSort negOp hot i).symm
        (.form .fSort (.and φ (fUnary negOp φ))) φ
        (.andL₁ (fUnary negOp φ) (CutFreeDeriv.idFormula φ)))
  exact ⟨(CutFreeDeriv.botR
    (cutFree_ruleFundNeg_apply negOp har hot hmem .botCheck d1)).toDisplayDeriv⟩

/-- Provability of every instance of $\Diamond \neg p \vdash \neg \Box p$ in `DisplayDeriv` using
`ruleFundModal` over `sigTenseFundModal`. -/
theorem provable_fundModal_axiom_tense {α : Type w}
    {RSet : Set (AnalyticStructuralRule sigTenseFundModal)}
    (hmem : ruleFundModal tfNeg tfBdia tfBbox rfl (fun _ => rfl) rfl (fun _ => rfl)
      rfl (fun _ => rfl) ∈ RSet)
    (φ : Formula sigTenseFundModal α) :
    Provable sigTenseFundModal RSet α
      (.form .fSort (fUnary tfDia (fUnary tfNeg φ)),
       .form .gSort (fUnary tfNeg (fUnary tfBox φ))) := by
  have dBox : CutFreeDeriv sigTenseFundModal RSet α
      (.form .fSort (fUnary tfBox φ), .op (.prim tfBox) (fun _ => .form .gSort φ)) :=
    .gL tfBox (fun _ => φ) _ (fun _ => CutFreeDeriv.idFormula φ)
  have dBdia : CutFreeDeriv sigTenseFundModal RSet α
      (.op (.prim tfBdia) (fun _ => .form .fSort (fUnary tfBox φ)), .form .gSort φ) := by
    have hstep := DisplayStep.fwd tfBox ⟨0, Nat.zero_lt_one⟩ (fun _ => .form .gSort φ)
      (.form .fSort (fUnary tfBox φ))
    have hres : Struct.op (sigTenseFundModal.resStructOp tfBox ⟨0, Nat.zero_lt_one⟩)
        (resArgs tfBox ⟨0, Nat.zero_lt_one⟩ (fun _ => .form .gSort φ)
          (.form .fSort (fUnary tfBox φ))) =
        Struct.op (.prim tfBdia) (fun _ => .form .fSort (fUnary tfBox φ)) := by
      refine Struct.op_congr
        (sigTenseFundModal.resStructOp_of_some tfBox ⟨0, Nat.zero_lt_one⟩ rfl) fun i _ _ => ?_
      have hi : i.val = 0 := by
        have hlt := i.isLt
        have har : (sigTenseFundModal.resStructOp tfBox ⟨0, Nat.zero_lt_one⟩).arity = 1 :=
          sigTenseFundModal.resStructOp_arity tfBox ⟨0, Nat.zero_lt_one⟩
        omega
      exact resArgs_heq_self tfBox ⟨0, Nat.zero_lt_one⟩ _ _ i hi
    have hseq : mkOrientedSeq (.form .gSort φ)
        (Struct.op (sigTenseFundModal.resStructOp tfBox ⟨0, Nat.zero_lt_one⟩)
          (resArgs tfBox ⟨0, Nat.zero_lt_one⟩ (fun _ => .form .gSort φ)
            (.form .fSort (fUnary tfBox φ)))) =
        (.op (.prim tfBdia) (fun _ => .form .fSort (fUnary tfBox φ)), .form .gSort φ) :=
      Prod.ext hres rfl
    exact hseq ▸ CutFreeDeriv.display hstep dBox
  have dNeg : CutFreeDeriv sigTenseFundModal RSet α
      (.form .fSort (fUnary tfNeg φ),
       sUnary (.prim tfNeg) .fSort (fun _ => rfl)
         (sUnary (.prim tfBdia) .fSort (fun _ => rfl) (.form .fSort (fUnary tfBox φ)))) :=
    .gL tfNeg (fun _ => φ) _ (fun _ => dBdia)
  have dMod := cutFree_ruleFundModal_apply tfNeg tfBdia tfBbox
    rfl (fun _ => rfl) rfl (fun _ => rfl) rfl (fun _ => rfl) hmem dNeg
  have dDia : CutFreeDeriv sigTenseFundModal RSet α
      (.op (.prim tfDia) (fun _ => .form .fSort (fUnary tfNeg φ)),
       .op (.prim tfNeg) (fun _ => .form .fSort (fUnary tfBox φ))) := by
    have hstep := DisplayStep.bwd tfDia ⟨0, Nat.zero_lt_one⟩
      (fun _ => .form .fSort (fUnary tfNeg φ))
      (.op (.prim tfNeg) (fun _ => .form .fSort (fUnary tfBox φ)))
    have hres : Struct.op (sigTenseFundModal.resStructOp tfDia ⟨0, Nat.zero_lt_one⟩)
        (resArgs tfDia ⟨0, Nat.zero_lt_one⟩ (fun _ => .form .fSort (fUnary tfNeg φ))
          (.op (.prim tfNeg) (fun _ => .form .fSort (fUnary tfBox φ)))) =
        Struct.op (.prim tfBbox)
          (fun _ => .op (.prim tfNeg) (fun _ => .form .fSort (fUnary tfBox φ))) := by
      refine Struct.op_congr
        (sigTenseFundModal.resStructOp_of_some tfDia ⟨0, Nat.zero_lt_one⟩ rfl) fun i _ _ => ?_
      have hi : i.val = 0 := by
        have hlt := i.isLt
        have har : (sigTenseFundModal.resStructOp tfDia ⟨0, Nat.zero_lt_one⟩).arity = 1 :=
          sigTenseFundModal.resStructOp_arity tfDia ⟨0, Nat.zero_lt_one⟩
        omega
      exact resArgs_heq_self tfDia ⟨0, Nat.zero_lt_one⟩ _ _ i hi
    have hseq : mkOrientedSeq (.form .fSort (fUnary tfNeg φ))
        (Struct.op (sigTenseFundModal.resStructOp tfDia ⟨0, Nat.zero_lt_one⟩)
          (resArgs tfDia ⟨0, Nat.zero_lt_one⟩ (fun _ => .form .fSort (fUnary tfNeg φ))
            (.op (.prim tfNeg) (fun _ => .form .fSort (fUnary tfBox φ))))) =
        (.form .fSort (fUnary tfNeg φ),
         sUnary (.prim tfBbox) .gSort (gPosArgSort tfBbox (fun _ => rfl))
           (sUnary (.prim tfNeg) .fSort (negArgSort tfNeg (fun _ => rfl))
             (.form .fSort (fUnary tfBox φ)))) :=
      Prod.ext rfl hres
    exact CutFreeDeriv.display hstep (hseq.symm ▸ dMod)
  exact ⟨(CutFreeDeriv.fL tfDia _ (CutFreeDeriv.gR tfNeg _ dDia)).toDisplayDeriv⟩

private theorem ineq_of_validAxioms_fundNeg {sig : LESig.{u}} {α : Type w} [Nonempty α]
    (A : LEAlgebra.{u, v} sig) (negOp : sig.Op .gSort)
    (hax : ValidAxioms A (axFundNeg negOp α)) (a : A.Carrier) :
    a ⊓ A.interp negOp (fun _ => a) ≤ ⊥ := by
  rcases ‹Nonempty α› with ⟨a₀⟩
  have h := (validAxioms_iff.mp hax)
    (.and (.atom a₀) (fUnary negOp (.atom a₀)), .bot) ⟨.atom a₀, rfl⟩
  simpa [fUnary, evalFormula_and, evalFormula_app, evalFormula_atom, evalFormula_bot] using
    (validFormula_iff.mp h) (fun _ => a)

private theorem ineq_of_validAxioms_fundModal {sig : LESig.{u}} {α : Type w} [Nonempty α]
    (A : LEAlgebra.{u, v} sig) (negOp : sig.Op .gSort) (diaOp : sig.Op .fSort)
    (boxOp : sig.Op .gSort) (hax : ValidAxioms A (axFundModal negOp diaOp boxOp α))
    (a : A.Carrier) :
    A.interp diaOp (fun _ => A.interp negOp (fun _ => a)) ≤
      A.interp negOp (fun _ => A.interp boxOp (fun _ => a)) := by
  rcases ‹Nonempty α› with ⟨a₀⟩
  have h := (validAxioms_iff.mp hax)
    (fUnary diaOp (fUnary negOp (.atom a₀)), fUnary negOp (fUnary boxOp (.atom a₀)))
    ⟨.atom a₀, rfl⟩
  simpa [fUnary, evalFormula_app, evalFormula_atom] using (validFormula_iff.mp h) (fun _ => a)

private theorem validAxioms_fundNeg_of_ineq {sig : LESig.{u}} {α : Type w}
    (A : LEAlgebra.{u, v} sig) (negOp : sig.Op .gSort)
    (h : ∀ x : A.Carrier, x ⊓ A.interp negOp (fun _ => x) ≤ ⊥) :
    ValidAxioms A (axFundNeg negOp α) := by
  rw [validAxioms_iff]; rintro p ⟨φ, rfl⟩; rw [validFormula_iff]; intro val
  simpa [fUnary, evalFormula_and, evalFormula_app, evalFormula_bot] using h (evalFormula A val φ)

private theorem validAxioms_fundModal_of_ineq {sig : LESig.{u}} {α : Type w}
    (A : LEAlgebra.{u, v} sig) (negOp : sig.Op .gSort) (diaOp : sig.Op .fSort)
    (boxOp : sig.Op .gSort)
    (h : ∀ x : A.Carrier,
      A.interp diaOp (fun _ => A.interp negOp (fun _ => x)) ≤
        A.interp negOp (fun _ => A.interp boxOp (fun _ => x))) :
    ValidAxioms A (axFundModal negOp diaOp boxOp α) := by
  rw [validAxioms_iff]; rintro p ⟨φ, rfl⟩; rw [validFormula_iff]; intro val
  simpa [fUnary, evalFormula_app] using h (evalFormula A val φ)

private theorem provable_iff_leLogicDeriv_of_nonempty_lift {sig : LESig.{u}}
    (ax : (β : Type w) → Set (Formula sig β × Formula sig β))
    (RSet : Set (AnalyticStructuralRule sig)) {α : Type w} {φ ψ : Formula sig α}
    (hnonempty : ∀ {φ' ψ' : Formula sig (Option α)},
      Provable sig RSet (Option α) (.form .fSort φ', .form .gSort ψ') ↔
        LELogicDeriv sig (ax (Option α)) φ' ψ')
    (hax_prov : ∀ p ∈ ax α, Provable sig RSet α (.form .fSort p.1, .form .gSort p.2))
    (hax_subst : ∀ p ∈ ax (Option α), ∀ σ : Option α → Formula sig α,
      LELogicDeriv sig (ax α) (p.1.subst σ) (p.2.subst σ)) :
    Provable sig RSet α (.form .fSort φ, .form .gSort ψ) ↔ LELogicDeriv sig (ax α) φ ψ := by
  refine ⟨fun ⟨d⟩ => ?_, fun hd => LELogicDeriv.toDisplayDeriv_of_axioms hax_prov hd⟩
  have hp' : Provable sig RSet (Option α)
      (.form .fSort (φ.subst (fun a => .atom (some a))),
       .form .gSort (ψ.subst (fun a => .atom (some a)))) :=
    ⟨by simpa only [Sequent.subst_mk, Struct.subst_form] using d.subst (fun a => .atom (some a))⟩
  let proj : Option α → Formula sig α | some a => .atom a | none => .bot
  simpa [formula_subst_comp, proj, formula_subst_id] using
    leLogicDeriv_subst_map proj hax_subst (hnonempty.mp hp')

/-- Exact soundness and completeness of $\mathbf{D.FL}$ over Fundamental Logic
(`LELogicDeriv sigFund (axFund α)`), for every atomic proposition type `α`. -/
theorem provable_iff_leLogicDeriv_fund {α : Type w} {φ ψ : Formula sigFund α} :
    Provable sigFund rulesFund α (.form .fSort φ, .form .gSort ψ) ↔
      LELogicDeriv sigFund (axFund α) φ ψ := by
  refine provable_iff_leLogicDeriv_of_nonempty_lift axFund rulesFund
    (provable_iff_leLogicDeriv_of_canonical (axFund (Option α)) rulesFund
      (fun p ⟨χ, hp⟩ => by
        subst hp; exact provable_fundNeg_axiom fundNeg rfl (fun _ => rfl) (Set.mem_singleton _) χ)
      (fun D hax => by
        rw [validRuleSet_iff]; rintro r hr; rcases Set.mem_singleton_iff.mp hr with rfl
        exact (validRule_ruleFundNeg_iff D fundNeg rfl (fun _ => rfl)).mpr
          (ineq_of_validAxioms_fundNeg D.toLEAlgebra fundNeg hax))
      (validAxioms_fundNeg_of_ineq _ fundNeg
        (validFormula_fundNeg_canonicalExt (LindenbaumAlg sigFund (axFund (Option α))) fundNeg
          rfl (fun _ => rfl)
          (ineq_of_validAxioms_fundNeg _ fundNeg
            (validAxioms_lindenbaumAlg sigFund (axFund (Option α)))))))
    (fun p ⟨χ, hp⟩ => by
      subst hp; exact provable_fundNeg_axiom fundNeg rfl (fun _ => rfl) (Set.mem_singleton _) χ)
    (fun p ⟨χ, hp⟩ σ => by subst hp; exact .axMem ⟨χ.subst σ, by simp [fUnary]⟩)

private theorem tenseFund_primRes_neg (C : CompleteLEAlgebra.{0, v} sigTenseFundModal)
    (x y : C.Carrier) :
    x ≤ C.interp tfNeg (fun _ => y) ↔ y ≤ C.interp tfNeg (fun _ => x) := by
  have h := C.primRes_adj tfNeg ⟨0, Nat.zero_lt_one⟩ rfl (fun _ => y) x
  have hfn : (fun i : Fin (sigTenseFundModal.arity tfNeg) =>
      if i.cast (sigTenseFundModal.primRes_arity tfNeg ⟨0, Nat.zero_lt_one⟩ tfNeg rfl) =
          ⟨0, Nat.zero_lt_one⟩ then x else y) = fun _ => x := by
    funext i
    have hi : i.cast (sigTenseFundModal.primRes_arity tfNeg ⟨0, Nat.zero_lt_one⟩ tfNeg rfl) =
        ⟨0, Nat.zero_lt_one⟩ := unaryFinEq le_rfl _ _
    simp [hi]
  rw [orientedLe_gSort,
    show SortTag.gSort.act (sigTenseFundModal.ot tfNeg ⟨0, Nat.zero_lt_one⟩) = .fSort from rfl,
    orientedLe_fSort] at h
  exact h.trans (Iff.of_eq (congrArg (fun f => y ≤ C.interp tfNeg f) hfn))

private theorem tenseFund_primRes_dia (C : CompleteLEAlgebra.{0, v} sigTenseFundModal)
    (x y : C.Carrier) :
    C.interp tfDia (fun _ => x) ≤ y ↔ x ≤ C.interp tfBbox (fun _ => y) := by
  have h := C.primRes_adj tfDia ⟨0, Nat.zero_lt_one⟩ rfl (fun _ => x) y
  have hfn : (fun i : Fin (sigTenseFundModal.arity tfBbox) =>
      if i.cast (sigTenseFundModal.primRes_arity tfDia ⟨0, Nat.zero_lt_one⟩ tfBbox rfl) =
          ⟨0, Nat.zero_lt_one⟩ then y else x) = fun _ => y := by
    funext i
    have hi : i.cast (sigTenseFundModal.primRes_arity tfDia ⟨0, Nat.zero_lt_one⟩ tfBbox rfl) =
        ⟨0, Nat.zero_lt_one⟩ := unaryFinEq le_rfl _ _
    simp [hi]
  rw [orientedLe_fSort,
    show SortTag.fSort.act (sigTenseFundModal.ot tfDia ⟨0, Nat.zero_lt_one⟩) = .fSort from rfl,
    orientedLe_fSort] at h
  exact h.trans (Iff.of_eq (congrArg (fun f => x ≤ C.interp tfBbox f) hfn))

private theorem tenseFund_primRes_bdia (C : CompleteLEAlgebra.{0, v} sigTenseFundModal)
    (x y : C.Carrier) :
    C.interp tfBdia (fun _ => x) ≤ y ↔ x ≤ C.interp tfBox (fun _ => y) := by
  have h := C.primRes_adj tfBdia ⟨0, Nat.zero_lt_one⟩ rfl (fun _ => x) y
  have hfn : (fun i : Fin (sigTenseFundModal.arity tfBox) =>
      if i.cast (sigTenseFundModal.primRes_arity tfBdia ⟨0, Nat.zero_lt_one⟩ tfBox rfl) =
          ⟨0, Nat.zero_lt_one⟩ then y else x) = fun _ => y := by
    funext i
    have hi : i.cast (sigTenseFundModal.primRes_arity tfBdia ⟨0, Nat.zero_lt_one⟩ tfBox rfl) =
        ⟨0, Nat.zero_lt_one⟩ := unaryFinEq le_rfl _ _
    simp [hi]
  rw [orientedLe_fSort,
    show SortTag.fSort.act (sigTenseFundModal.ot tfBdia ⟨0, Nat.zero_lt_one⟩) = .fSort from rfl,
    orientedLe_fSort] at h
  exact h.trans (Iff.of_eq (congrArg (fun f => x ≤ C.interp tfBox f) hfn))

/-- Exact soundness and completeness of $\mathbf{D.TFML}$ over Tense Fundamental Modal Logic
(`LELogicDeriv sigTenseFundModal (axTenseFundModal α)`), for every atomic proposition type `α`. -/
theorem provable_iff_leLogicDeriv_tenseFundModal {α : Type w}
    {φ ψ : Formula sigTenseFundModal α} :
    Provable sigTenseFundModal rulesTenseFundModal α (.form .fSort φ, .form .gSort ψ) ↔
      LELogicDeriv sigTenseFundModal (axTenseFundModal α) φ ψ := by
  have hprov : ∀ {β : Type w} p, p ∈ axTenseFundModal β →
      Provable sigTenseFundModal rulesTenseFundModal β (.form .fSort p.1, .form .gSort p.2) := by
    rintro β p (⟨χ, rfl⟩ | ⟨χ, rfl⟩)
    · exact provable_fundNeg_axiom tfNeg rfl (fun _ => rfl) (Or.inl rfl) χ
    · exact provable_fundModal_axiom_tense (Or.inr rfl) χ
  refine provable_iff_leLogicDeriv_of_nonempty_lift axTenseFundModal rulesTenseFundModal
    (provable_iff_leLogicDeriv_of_canonical (axTenseFundModal (Option α)) rulesTenseFundModal
      (fun p hp => hprov p hp)
      (fun D hax => by
        rw [validRuleSet_iff]; rintro r (rfl | rfl)
        · exact (validRule_ruleFundNeg_iff D tfNeg rfl (fun _ => rfl)).mpr
            (ineq_of_validAxioms_fundNeg D.toLEAlgebra tfNeg
              (validAxioms_iff.mpr fun p hp => (validAxioms_iff.mp hax) p (Or.inl hp)))
        · exact (validRule_ruleFundModal_iff D tfNeg tfDia tfBdia tfBox tfBbox
            rfl (fun _ => rfl) rfl (fun _ => rfl) rfl (fun _ => rfl) rfl (fun _ => rfl)
            (tenseFund_primRes_neg D) (tenseFund_primRes_dia D) (tenseFund_primRes_bdia D)).mpr
            (ineq_of_validAxioms_fundModal D.toLEAlgebra tfNeg tfDia tfBox
              (validAxioms_iff.mpr fun p hp => (validAxioms_iff.mp hax) p (Or.inr hp))))
      (by
        let L := LindenbaumAlg sigTenseFundModal (axTenseFundModal (Option α))
        have hL := validAxioms_lindenbaumAlg sigTenseFundModal (axTenseFundModal (Option α))
        have h1 := validAxioms_fundNeg_of_ineq (α := Option α) L.canonicalExt.toLEAlgebra tfNeg
          (validFormula_fundNeg_canonicalExt L tfNeg rfl (fun _ => rfl)
            (ineq_of_validAxioms_fundNeg L tfNeg
              (validAxioms_iff.mpr fun p hp => (validAxioms_iff.mp hL) p (Or.inl hp))))
        have h2 := validAxioms_fundModal_of_ineq (α := Option α) L.canonicalExt.toLEAlgebra
          tfNeg tfDia tfBox
          (validFormula_fundModal_canonicalExt L tfNeg tfDia tfBox
            rfl (fun _ => rfl) rfl (fun _ => rfl) rfl (fun _ => rfl)
            (tenseFund_primRes_neg L.canonicalExt)
            (ineq_of_validAxioms_fundModal L tfNeg tfDia tfBox
              (validAxioms_iff.mpr fun p hp => (validAxioms_iff.mp hL) p (Or.inr hp))))
        rw [validAxioms_iff] at h1 h2 ⊢
        rintro p (hp | hp); exacts [h1 p hp, h2 p hp]))
    (fun p hp => hprov p hp)
    (fun p hp σ => by
      rcases hp with ⟨χ, rfl⟩ | ⟨χ, rfl⟩
      · exact .axMem (Or.inl ⟨χ.subst σ, by simp [fUnary]⟩)
      · exact .axMem (Or.inr ⟨χ.subst σ, by simp [fUnary]⟩))

end CanonicityAndCompleteness

end Papers.arxiv_2605_17161

end
