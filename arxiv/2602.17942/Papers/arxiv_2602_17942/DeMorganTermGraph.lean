module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ngu Dang, Tim Jackman,
   "Convergent Gate Elimination and Constructive Circuit Lower Bounds", arXiv:2602.17942,
   https://arxiv.org/abs/2602.17942. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Papers.arxiv_2602_17942.DeMorganTRS
public import Papers.arxiv_2602_17942.TermGraphRewrite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# De Morgan Term Graph Rewriting System and Non-Confluence Without Collapse

This module instantiates Plump's term graph rewriting framework
(`Papers/arxiv_2602_17942/TermGraph.lean` and `TermGraphRewrite.lean`) on the De Morgan basis
`{∧, ∨, ¬, 0, 1}` (`R_B`), formalizing Section 3.4 of Carmosino, Dang, and Jackman
(`arXiv:2602.17942`):

- Ranked signature `deMorganTermSig n`, canonical bijection with `DeMorganFormula (Fin n)`,
  the 16-rule TRS `rbTRS n` (`R_B`), and the 10-rule left-linear subsystem `rbLinTRS n`.
- Semantics-preserving compilation `circuitToTermGraph` from canonical
  `Cslib.Circuits.Circuit Boolean.signature n 1` into `TermGraph (deMorganTermSig n)`.
- **`system_S_convergent_up_to_iso`** (`\label{thm:GE-confluent}` (1), `03-DeMorgan-Simp.tex:184`):
  the collapse-plus-proper simplification system `S` for `R_B` is convergent up to hypergraph
  isomorphism.
- **Refutation of literal `\label{thm:ckt-simp-systems}` (2) and `\label{thm:GE-confluent}` (2)**
  (`03-DeMorgan-Simp.tex:163-170, 178-185`): `plain_rewriting_RB_not_confluent_up_to_bisim` and
  `plump_plain_confluent_false_without_leftLinear` exhibit an explicit 5-vertex fully-collapsed
  circuit `counterexG0` representing `(¬x₀) ∧ (¬¬¬x₀)` that reduces under plain `R_B` rewriting
  (without collapse) to two non-bisimilar normal forms `counterexH1` (`¬x₀`) and `counterexH2`
  (`(¬x₀) ∧ (¬x₀)` with two distinct `¬x₀` vertices).
- **Sharp repairs**: `plain_rewriting_RBLin_convergent_up_to_bisim` (the 10-rule left-linear
  subsystem `R_B^{lin}` IS convergent up to bisimilarity without collapse) and
  `plain_rewriting_RB_terminating_and_normal_bisim` (full plain `R_B` rewriting terminates and is
  confluent up to bisimilarity whenever derivations reach `R_B`-normal unrollings).
-/

public section

namespace Papers.arxiv_2602_17942

open Cslib.Circuits Relation

/-! ## 1. De Morgan Ranked Signature and Term Rewriting Systems `rbTRS` / `rbLinTRS` -/

/-- Operation symbols of the `n`-input De Morgan term-graph signature: `n` nullary input symbols
`var i`, nullary constants `zero`/`one`, unary `not`, and binary `and`/`or`. -/
inductive DeMorganTermOp (n : ℕ) : Type
  /-- Input variable `x_i`. -/
  | var (i : Fin n) : DeMorganTermOp n
  /-- Boolean constant `0`. -/
  | zero : DeMorganTermOp n
  /-- Boolean constant `1`. -/
  | one : DeMorganTermOp n
  /-- Unary negation `¬`. -/
  | not : DeMorganTermOp n
  /-- Binary conjunction `∧`. -/
  | and : DeMorganTermOp n
  /-- Binary disjunction `∨`. -/
  | or : DeMorganTermOp n
  deriving DecidableEq

/-- Ranked signature for `n`-input De Morgan term graphs. -/
abbrev deMorganTermSig (n : ℕ) : Signature.{0} where
  Op := DeMorganTermOp n
  Arity
    | .var _ => 0
    | .zero => 0
    | .one => 0
    | .not => 1
    | .and => 2
    | .or => 2

/-- Embed a `DeMorganFormula (Fin n)` into a closed `SigTerm (deMorganTermSig n) Empty`. -/
@[expose] def dmToSigTerm {n : ℕ} : DeMorganFormula (Fin n) → SigTerm (deMorganTermSig n) Empty
  | .var i => .app (.var i) []
  | .zero => .app .zero []
  | .one => .app .one []
  | .not φ => .app .not [dmToSigTerm φ]
  | .and φ ψ => .app .and [dmToSigTerm φ, dmToSigTerm ψ]
  | .or φ ψ => .app .or [dmToSigTerm φ, dmToSigTerm ψ]

/-- Every `dmToSigTerm φ` is arity well-formed. -/
theorem dmToSigTerm_wellArity {n : ℕ} (φ : DeMorganFormula (Fin n)) :
    (dmToSigTerm φ).WellArity := by
  induction φ with
  | var i => exact .app (σ := deMorganTermSig n) (DeMorganTermOp.var i) [] rfl (by simp)
  | zero => exact .app (σ := deMorganTermSig n) DeMorganTermOp.zero [] rfl (by simp)
  | one => exact .app (σ := deMorganTermSig n) DeMorganTermOp.one [] rfl (by simp)
  | not φ ih =>
    refine .app DeMorganTermOp.not [dmToSigTerm φ] (by rfl) fun t ht ↦ ?_
    simp only [List.mem_singleton] at ht; exact ht ▸ ih
  | and φ ψ ihφ ihψ =>
    refine .app DeMorganTermOp.and [dmToSigTerm φ, dmToSigTerm ψ] (by rfl) fun t ht ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> assumption
  | or φ ψ ihφ ihψ =>
    refine .app DeMorganTermOp.or [dmToSigTerm φ, dmToSigTerm ψ] (by rfl) fun t ht ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> assumption

/-- Convert a closed De Morgan `SigTerm` back to a `DeMorganFormula (Fin n)` (exact inverse of
`dmToSigTerm` on arity-well-formed terms). -/
@[expose] def sigTermToDM {n : ℕ} : SigTerm (deMorganTermSig n) Empty → DeMorganFormula (Fin n)
  | .var z => z.elim
  | .app (.var i) [] => .var i
  | .app .zero [] => .zero
  | .app .one [] => .one
  | .app .not [a] => .not (sigTermToDM a)
  | .app .and [a, b] => .and (sigTermToDM a) (sigTermToDM b)
  | .app .or [a, b] => .or (sigTermToDM a) (sigTermToDM b)
  | .app _ _ => .zero

private theorem sigTermToDM_dmToSigTerm {n : ℕ} (φ : DeMorganFormula (Fin n)) :
    sigTermToDM (dmToSigTerm φ) = φ := by
  induction φ with
  | var _ | zero | one => rfl
  | not φ ih => exact congrArg DeMorganFormula.not ih
  | and φ ψ ihφ ihψ => exact congrArg₂ DeMorganFormula.and ihφ ihψ
  | or φ ψ ihφ ihψ => exact congrArg₂ DeMorganFormula.or ihφ ihψ

private theorem dmToSigTerm_sigTermToDM {n : ℕ} (t : SigTerm (deMorganTermSig n) Empty)
    (ht : t.WellArity) : dmToSigTerm (sigTermToDM t) = t := by
  match t with
  | .var z => exact z.elim
  | .app f args =>
    cases ht with
    | app _ _ hlen hall =>
      cases f with
      | var i =>
        cases args with
        | nil => rfl
        | cons _ _ => cases hlen
      | zero =>
        cases args with
        | nil => rfl
        | cons _ _ => cases hlen
      | one =>
        cases args with
        | nil => rfl
        | cons _ _ => cases hlen
      | not =>
        match args, hlen, hall with
        | [a], _, hall =>
          simp only [sigTermToDM, dmToSigTerm]
          congr 1; simp [dmToSigTerm_sigTermToDM a (hall a (by simp))]
      | and =>
        match args, hlen, hall with
        | [a, b], _, hall =>
          simp only [sigTermToDM, dmToSigTerm]
          congr 1
          simp [dmToSigTerm_sigTermToDM a (hall a (by simp)),
            dmToSigTerm_sigTermToDM b (hall b (by simp))]
      | or =>
        match args, hlen, hall with
        | [a, b], _, hall =>
          simp only [sigTermToDM, dmToSigTerm]
          congr 1
          simp [dmToSigTerm_sigTermToDM a (hall a (by simp)),
            dmToSigTerm_sigTermToDM b (hall b (by simp))]

/-- Canonical bijection between well-arity ground De Morgan terms and `DeMorganFormula (Fin n)`. -/
def dmEquivWellArityTerm (n : ℕ) :
    TRS.WellArityTerm (deMorganTermSig n) ≃ DeMorganFormula (Fin n) where
  toFun t := sigTermToDM t.val
  invFun φ := ⟨dmToSigTerm φ, dmToSigTerm_wellArity φ⟩
  left_inv t := Subtype.ext (dmToSigTerm_sigTermToDM t.val t.property)
  right_inv φ := sigTermToDM_dmToSigTerm φ

section RBRules

variable (n : ℕ)

private abbrev dmG : SigTerm (deMorganTermSig n) Unit := .var ()
private abbrev dmZero : SigTerm (deMorganTermSig n) Unit := .app DeMorganTermOp.zero []
private abbrev dmOne : SigTerm (deMorganTermSig n) Unit := .app DeMorganTermOp.one []
private abbrev dmNot (t : SigTerm (deMorganTermSig n) Unit) : SigTerm (deMorganTermSig n) Unit :=
  .app DeMorganTermOp.not [t]
private abbrev dmAnd (a b : SigTerm (deMorganTermSig n) Unit) : SigTerm (deMorganTermSig n) Unit :=
  .app DeMorganTermOp.and [a, b]
private abbrev dmOr (a b : SigTerm (deMorganTermSig n) Unit) : SigTerm (deMorganTermSig n) Unit :=
  .app DeMorganTermOp.or [a, b]

private theorem dmWA_var : (dmG n).WellArity := .var ()
private theorem dmWA_zero : (dmZero n).WellArity :=
  .app (σ := deMorganTermSig n) DeMorganTermOp.zero [] rfl (by simp)
private theorem dmWA_one : (dmOne n).WellArity :=
  .app (σ := deMorganTermSig n) DeMorganTermOp.one [] rfl (by simp)
private theorem dmWA_not {t : SigTerm (deMorganTermSig n) Unit} (ht : t.WellArity) :
    (dmNot n t).WellArity := by
  refine .app DeMorganTermOp.not [t] (by rfl) fun u hu ↦ ?_
  simp only [List.mem_singleton] at hu; exact hu ▸ ht
private theorem dmWA_and {a b : SigTerm (deMorganTermSig n) Unit}
    (ha : a.WellArity) (hb : b.WellArity) : (dmAnd n a b).WellArity := by
  refine .app DeMorganTermOp.and [a, b] (by rfl) fun u hu ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl <;> assumption
private theorem dmWA_or {a b : SigTerm (deMorganTermSig n) Unit}
    (ha : a.WellArity) (hb : b.WellArity) : (dmOr n a b).WellArity := by
  refine .app DeMorganTermOp.or [a, b] (by rfl) fun u hu ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl <;> assumption

/-- Rule `0 → ¬1`. -/
def rbRuleZero : TermRule (deMorganTermSig n) Unit :=
  ⟨dmZero n, dmNot n (dmOne n), fun _ h ↦ (by cases h), fun _ h ↦ (by simp at h),
    dmWA_zero n, dmWA_not n (dmWA_one n)⟩

/-- Rule `¬¬g → g`. -/
def rbRuleNotNot : TermRule (deMorganTermSig n) Unit :=
  ⟨dmNot n (dmNot n (dmG n)), dmG n, fun _ h ↦ (by cases h),
    fun _ _ ↦ (by simp), dmWA_not n (dmWA_not n (dmWA_var n)), dmWA_var n⟩

/-- Rule `g ∧ g → g` (non-left-linear). -/
def rbRuleAndIdem : TermRule (deMorganTermSig n) Unit :=
  ⟨dmAnd n (dmG n) (dmG n), dmG n, fun _ h ↦ (by cases h),
    fun _ _ ↦ (by simp), dmWA_and n (dmWA_var n) (dmWA_var n), dmWA_var n⟩

/-- Rule `g ∨ g → g` (non-left-linear). -/
def rbRuleOrIdem : TermRule (deMorganTermSig n) Unit :=
  ⟨dmOr n (dmG n) (dmG n), dmG n, fun _ h ↦ (by cases h),
    fun _ _ ↦ (by simp), dmWA_or n (dmWA_var n) (dmWA_var n), dmWA_var n⟩

/-- Rule `g ∧ ¬1 → ¬1`. -/
def rbRuleFixAndRight : TermRule (deMorganTermSig n) Unit :=
  ⟨dmAnd n (dmG n) (dmNot n (dmOne n)), dmNot n (dmOne n), fun _ h ↦ (by cases h),
    fun _ h ↦ (by simp at h),
    dmWA_and n (dmWA_var n) (dmWA_not n (dmWA_one n)), dmWA_not n (dmWA_one n)⟩

/-- Rule `¬1 ∧ g → ¬1`. -/
def rbRuleFixAndLeft : TermRule (deMorganTermSig n) Unit :=
  ⟨dmAnd n (dmNot n (dmOne n)) (dmG n), dmNot n (dmOne n), fun _ h ↦ (by cases h),
    fun _ h ↦ (by simp at h),
    dmWA_and n (dmWA_not n (dmWA_one n)) (dmWA_var n), dmWA_not n (dmWA_one n)⟩

/-- Rule `g ∨ 1 → 1`. -/
def rbRuleFixOrRight : TermRule (deMorganTermSig n) Unit :=
  ⟨dmOr n (dmG n) (dmOne n), dmOne n, fun _ h ↦ (by cases h),
    fun _ h ↦ (by simp at h),
    dmWA_or n (dmWA_var n) (dmWA_one n), dmWA_one n⟩

/-- Rule `1 ∨ g → 1`. -/
def rbRuleFixOrLeft : TermRule (deMorganTermSig n) Unit :=
  ⟨dmOr n (dmOne n) (dmG n), dmOne n, fun _ h ↦ (by cases h),
    fun _ h ↦ (by simp at h),
    dmWA_or n (dmWA_one n) (dmWA_var n), dmWA_one n⟩

/-- Rule `g ∧ 1 → g`. -/
def rbRulePassAndRight : TermRule (deMorganTermSig n) Unit :=
  ⟨dmAnd n (dmG n) (dmOne n), dmG n, fun _ h ↦ (by cases h),
    fun _ _ ↦ (by simp), dmWA_and n (dmWA_var n) (dmWA_one n), dmWA_var n⟩

/-- Rule `1 ∧ g → g`. -/
def rbRulePassAndLeft : TermRule (deMorganTermSig n) Unit :=
  ⟨dmAnd n (dmOne n) (dmG n), dmG n, fun _ h ↦ (by cases h),
    fun _ _ ↦ (by simp), dmWA_and n (dmWA_one n) (dmWA_var n), dmWA_var n⟩

/-- Rule `g ∨ ¬1 → g`. -/
def rbRulePassOrRight : TermRule (deMorganTermSig n) Unit :=
  ⟨dmOr n (dmG n) (dmNot n (dmOne n)), dmG n, fun _ h ↦ (by cases h),
    fun _ _ ↦ (by simp),
    dmWA_or n (dmWA_var n) (dmWA_not n (dmWA_one n)), dmWA_var n⟩

/-- Rule `¬1 ∨ g → g`. -/
def rbRulePassOrLeft : TermRule (deMorganTermSig n) Unit :=
  ⟨dmOr n (dmNot n (dmOne n)) (dmG n), dmG n, fun _ h ↦ (by cases h),
    fun _ _ ↦ (by simp),
    dmWA_or n (dmWA_not n (dmWA_one n)) (dmWA_var n), dmWA_var n⟩

/-- Rule `g ∧ ¬g → ¬1` (non-left-linear). -/
def rbRuleTautAndRight : TermRule (deMorganTermSig n) Unit :=
  ⟨dmAnd n (dmG n) (dmNot n (dmG n)), dmNot n (dmOne n), fun _ h ↦ (by cases h),
    fun _ h ↦ (by simp at h),
    dmWA_and n (dmWA_var n) (dmWA_not n (dmWA_var n)), dmWA_not n (dmWA_one n)⟩

/-- Rule `¬g ∧ g → ¬1` (non-left-linear). -/
def rbRuleTautAndLeft : TermRule (deMorganTermSig n) Unit :=
  ⟨dmAnd n (dmNot n (dmG n)) (dmG n), dmNot n (dmOne n), fun _ h ↦ (by cases h),
    fun _ h ↦ (by simp at h),
    dmWA_and n (dmWA_not n (dmWA_var n)) (dmWA_var n), dmWA_not n (dmWA_one n)⟩

/-- Rule `g ∨ ¬g → 1` (non-left-linear). -/
def rbRuleTautOrRight : TermRule (deMorganTermSig n) Unit :=
  ⟨dmOr n (dmG n) (dmNot n (dmG n)), dmOne n, fun _ h ↦ (by cases h),
    fun _ h ↦ (by simp at h),
    dmWA_or n (dmWA_var n) (dmWA_not n (dmWA_var n)), dmWA_one n⟩

/-- Rule `¬g ∨ g → 1` (non-left-linear). -/
def rbRuleTautOrLeft : TermRule (deMorganTermSig n) Unit :=
  ⟨dmOr n (dmNot n (dmG n)) (dmG n), dmOne n, fun _ h ↦ (by cases h),
    fun _ h ↦ (by simp at h),
    dmWA_or n (dmWA_not n (dmWA_var n)) (dmWA_var n), dmWA_one n⟩

/-- The 16 rules of the convergent De Morgan TRS `R_B`. -/
def rbRuleList : List (TermRule (deMorganTermSig n) Unit) :=
  [ rbRuleZero n, rbRuleNotNot n, rbRuleAndIdem n, rbRuleOrIdem n,
    rbRuleFixAndRight n, rbRuleFixAndLeft n, rbRuleFixOrRight n, rbRuleFixOrLeft n,
    rbRulePassAndRight n, rbRulePassAndLeft n, rbRulePassOrRight n, rbRulePassOrLeft n,
    rbRuleTautAndRight n, rbRuleTautAndLeft n, rbRuleTautOrRight n, rbRuleTautOrLeft n ]

/-- The 16-rule TRS `R_B` over `deMorganTermSig n`. -/
def rbTRS : TRS (deMorganTermSig n) Unit := fun r ↦ r ∈ rbRuleList n

/-- The 10 left-linear rules of `R_B^{lin}`. -/
def rbLinRuleList : List (TermRule (deMorganTermSig n) Unit) :=
  [ rbRuleZero n, rbRuleNotNot n,
    rbRuleFixAndRight n, rbRuleFixAndLeft n, rbRuleFixOrRight n, rbRuleFixOrLeft n,
    rbRulePassAndRight n, rbRulePassAndLeft n, rbRulePassOrRight n, rbRulePassOrLeft n ]

/-- The 10-rule left-linear subsystem `R_B^{lin}` over `deMorganTermSig n`. -/
def rbLinTRS : TRS (deMorganTermSig n) Unit := fun r ↦ r ∈ rbLinRuleList n

/-- `rbLinTRS n` is left-linear. -/
theorem rbLinTRS_isLeftLinear : (rbLinTRS n).IsLeftLinear := by
  rw [TRS.isLeftLinear_iff]
  intro r hr
  simp only [rbLinTRS, rbLinRuleList, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact (SigTerm.isLinear_iff _).mpr (by
      simp [rbRuleZero, rbRuleNotNot, rbRuleFixAndRight, rbRuleFixAndLeft,
        rbRuleFixOrRight, rbRuleFixOrLeft, rbRulePassAndRight, rbRulePassAndLeft,
        rbRulePassOrRight, rbRulePassOrLeft])

end RBRules

private theorem dm_step_of_rbStep {n : ℕ} {φ ψ : DeMorganFormula (Fin n)}
    (h : DeMorganFormula.RBStep φ ψ) :
    TRS.Step (rbTRS n) (dmToSigTerm φ) (dmToSigTerm ψ) := by
  induction h with
  | @root _ ψ hr =>
    cases hr with
    | normZero =>
      simpa only [dmToSigTerm, rbRuleZero, SigTerm.subst_app, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbTRS n) (rule := rbRuleZero n) (by simp [rbTRS, rbRuleList])
          (fun _ ↦ .app DeMorganTermOp.one [])
    | normNotNot =>
      simpa only [dmToSigTerm, rbRuleNotNot, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbTRS n) (rule := rbRuleNotNot n) (by simp [rbTRS, rbRuleList])
          (fun _ ↦ dmToSigTerm ψ)
    | normAndIdem =>
      simpa only [dmToSigTerm, rbRuleAndIdem, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbTRS n) (rule := rbRuleAndIdem n) (by simp [rbTRS, rbRuleList])
          (fun _ ↦ dmToSigTerm ψ)
    | normOrIdem =>
      simpa only [dmToSigTerm, rbRuleOrIdem, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbTRS n) (rule := rbRuleOrIdem n) (by simp [rbTRS, rbRuleList])
          (fun _ ↦ dmToSigTerm ψ)
    | fixAndRight g =>
      simpa only [dmToSigTerm, rbRuleFixAndRight, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbTRS n) (rule := rbRuleFixAndRight n) (by simp [rbTRS, rbRuleList])
          (fun _ ↦ dmToSigTerm g)
    | fixAndLeft g =>
      simpa only [dmToSigTerm, rbRuleFixAndLeft, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbTRS n) (rule := rbRuleFixAndLeft n) (by simp [rbTRS, rbRuleList])
          (fun _ ↦ dmToSigTerm g)
    | fixOrRight g =>
      simpa only [dmToSigTerm, rbRuleFixOrRight, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbTRS n) (rule := rbRuleFixOrRight n) (by simp [rbTRS, rbRuleList])
          (fun _ ↦ dmToSigTerm g)
    | fixOrLeft g =>
      simpa only [dmToSigTerm, rbRuleFixOrLeft, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbTRS n) (rule := rbRuleFixOrLeft n) (by simp [rbTRS, rbRuleList])
          (fun _ ↦ dmToSigTerm g)
    | passAndRight =>
      simpa only [dmToSigTerm, rbRulePassAndRight, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbTRS n) (rule := rbRulePassAndRight n) (by simp [rbTRS, rbRuleList])
          (fun _ ↦ dmToSigTerm ψ)
    | passAndLeft =>
      simpa only [dmToSigTerm, rbRulePassAndLeft, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbTRS n) (rule := rbRulePassAndLeft n) (by simp [rbTRS, rbRuleList])
          (fun _ ↦ dmToSigTerm ψ)
    | passOrRight =>
      simpa only [dmToSigTerm, rbRulePassOrRight, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbTRS n) (rule := rbRulePassOrRight n) (by simp [rbTRS, rbRuleList])
          (fun _ ↦ dmToSigTerm ψ)
    | passOrLeft =>
      simpa only [dmToSigTerm, rbRulePassOrLeft, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbTRS n) (rule := rbRulePassOrLeft n) (by simp [rbTRS, rbRuleList])
          (fun _ ↦ dmToSigTerm ψ)
    | tautAndRight g =>
      simpa only [dmToSigTerm, rbRuleTautAndRight, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbTRS n) (rule := rbRuleTautAndRight n) (by simp [rbTRS, rbRuleList])
          (fun _ ↦ dmToSigTerm g)
    | tautAndLeft g =>
      simpa only [dmToSigTerm, rbRuleTautAndLeft, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbTRS n) (rule := rbRuleTautAndLeft n) (by simp [rbTRS, rbRuleList])
          (fun _ ↦ dmToSigTerm g)
    | tautOrRight g =>
      simpa only [dmToSigTerm, rbRuleTautOrRight, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbTRS n) (rule := rbRuleTautOrRight n) (by simp [rbTRS, rbRuleList])
          (fun _ ↦ dmToSigTerm g)
    | tautOrLeft g =>
      simpa only [dmToSigTerm, rbRuleTautOrLeft, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbTRS n) (rule := rbRuleTautOrLeft n) (by simp [rbTRS, rbRuleList])
          (fun _ ↦ dmToSigTerm g)
  | congrNot _ ih => exact TRS.Step.arg DeMorganTermOp.not [] [] ih
  | congrAndLeft ψ _ ih => exact TRS.Step.arg DeMorganTermOp.and [] [dmToSigTerm ψ] ih
  | congrAndRight φ _ ih => exact TRS.Step.arg DeMorganTermOp.and [dmToSigTerm φ] [] ih
  | congrOrLeft ψ _ ih => exact TRS.Step.arg DeMorganTermOp.or [] [dmToSigTerm ψ] ih
  | congrOrRight φ _ ih => exact TRS.Step.arg DeMorganTermOp.or [dmToSigTerm φ] [] ih

private theorem dm_rbStep_of_step {n : ℕ} {t₁ t₂ : SigTerm (deMorganTermSig n) Empty}
    (h : TRS.Step (rbTRS n) t₁ t₂) (h₁ : t₁.WellArity) :
    DeMorganFormula.RBStep (sigTermToDM t₁) (sigTermToDM t₂) := by
  induction h with
  | @root rule hrule τ =>
    simp only [rbTRS, rbRuleList, List.mem_cons, List.not_mem_nil, or_false] at hrule
    rcases hrule with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [rbRuleZero, SigTerm.subst_app, List.map_cons, List.map_nil, sigTermToDM]
      exact .root .normZero
    · simp only [rbRuleNotNot, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.normNotNot _)
    · simp only [rbRuleAndIdem, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.normAndIdem _)
    · simp only [rbRuleOrIdem, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.normOrIdem _)
    · simp only [rbRuleFixAndRight, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.fixAndRight _)
    · simp only [rbRuleFixAndLeft, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.fixAndLeft _)
    · simp only [rbRuleFixOrRight, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.fixOrRight _)
    · simp only [rbRuleFixOrLeft, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.fixOrLeft _)
    · simp only [rbRulePassAndRight, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.passAndRight _)
    · simp only [rbRulePassAndLeft, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.passAndLeft _)
    · simp only [rbRulePassOrRight, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.passOrRight _)
    · simp only [rbRulePassOrLeft, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.passOrLeft _)
    · simp only [rbRuleTautAndRight, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.tautAndRight _)
    · simp only [rbRuleTautAndLeft, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.tautAndLeft _)
    · simp only [rbRuleTautOrRight, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.tautOrRight _)
    · simp only [rbRuleTautOrLeft, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.tautOrLeft _)
  | @arg f pre post a a' hsub ih =>
    cases h₁ with
    | app _ _ hlen hall =>
      cases f with
      | var _ | zero | one => simp [deMorganTermSig] at hlen
      | not =>
        cases pre with
        | nil =>
          cases post with
          | nil => exact .congrNot (ih (hall a (by simp)))
          | cons _ _ => simp [deMorganTermSig] at hlen
        | cons _ _ => simp [deMorganTermSig] at hlen
      | and =>
        cases pre with
        | nil =>
          cases post with
          | nil => simp [deMorganTermSig] at hlen
          | cons b post' =>
            cases post' with
            | nil => exact .congrAndLeft _ (ih (hall a (by simp)))
            | cons _ _ => simp [deMorganTermSig] at hlen
        | cons b pre' =>
          cases pre' with
          | nil =>
            cases post with
            | nil => exact .congrAndRight _ (ih (hall a (by simp)))
            | cons _ _ => simp [deMorganTermSig] at hlen
          | cons _ _ => simp [deMorganTermSig] at hlen
      | or =>
        cases pre with
        | nil =>
          cases post with
          | nil => simp [deMorganTermSig] at hlen
          | cons b post' =>
            cases post' with
            | nil => exact .congrOrLeft _ (ih (hall a (by simp)))
            | cons _ _ => simp [deMorganTermSig] at hlen
        | cons b pre' =>
          cases pre' with
          | nil =>
            cases post with
            | nil => exact .congrOrRight _ (ih (hall a (by simp)))
            | cons _ _ => simp [deMorganTermSig] at hlen
          | cons _ _ => simp [deMorganTermSig] at hlen

/-- `TRS.WellArityStep (rbTRS n)` corresponds 1:1 to `DeMorganFormula.RBStep`. -/
theorem rbTRS_wellArityStep_iff {n : ℕ} (t₁ t₂ : TRS.WellArityTerm (deMorganTermSig n)) :
    TRS.WellArityStep (rbTRS n) t₁ t₂ ↔
      DeMorganFormula.RBStep (dmEquivWellArityTerm n t₁) (dmEquivWellArityTerm n t₂) := by
  constructor
  · intro h
    exact dm_rbStep_of_step ((TRS.wellArityStep_iff _ _ _).mp h) t₁.property
  · intro h
    have h' := dm_step_of_rbStep h
    simp only [dmEquivWellArityTerm, Equiv.coe_fn_mk,
      dmToSigTerm_sigTermToDM _ t₁.property, dmToSigTerm_sigTermToDM _ t₂.property] at h'
    exact (TRS.wellArityStep_iff _ _ _).mpr h'

/-- `TRS.WellArityStep (rbTRS n)` is convergent. -/
theorem rbTRS_wellArity_convergent (n : ℕ) :
    Convergent (TRS.WellArityStep (rbTRS n)) :=
  TermGraph.convergent_of_equiv (dmEquivWellArityTerm n) rbTRS_wellArityStep_iff
    DeMorganFormula.rbStep_convergent

private theorem dm_step_of_rbLinStep {n : ℕ} {φ ψ : DeMorganFormula (Fin n)}
    (h : DeMorganFormula.RBLinStep φ ψ) :
    TRS.Step (rbLinTRS n) (dmToSigTerm φ) (dmToSigTerm ψ) := by
  induction h with
  | @root _ ψ hr =>
    cases hr with
    | normZero =>
      simpa only [dmToSigTerm, rbRuleZero, SigTerm.subst_app, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbLinTRS n) (rule := rbRuleZero n) (by simp [rbLinTRS, rbLinRuleList])
          (fun _ ↦ .app DeMorganTermOp.one [])
    | normNotNot =>
      simpa only [dmToSigTerm, rbRuleNotNot, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbLinTRS n) (rule := rbRuleNotNot n) (by simp [rbLinTRS, rbLinRuleList])
          (fun _ ↦ dmToSigTerm ψ)
    | fixAndRight g =>
      simpa only [dmToSigTerm, rbRuleFixAndRight, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbLinTRS n) (rule := rbRuleFixAndRight n)
          (by simp [rbLinTRS, rbLinRuleList]) (fun _ ↦ dmToSigTerm g)
    | fixAndLeft g =>
      simpa only [dmToSigTerm, rbRuleFixAndLeft, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbLinTRS n) (rule := rbRuleFixAndLeft n)
          (by simp [rbLinTRS, rbLinRuleList]) (fun _ ↦ dmToSigTerm g)
    | fixOrRight g =>
      simpa only [dmToSigTerm, rbRuleFixOrRight, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbLinTRS n) (rule := rbRuleFixOrRight n)
          (by simp [rbLinTRS, rbLinRuleList]) (fun _ ↦ dmToSigTerm g)
    | fixOrLeft g =>
      simpa only [dmToSigTerm, rbRuleFixOrLeft, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbLinTRS n) (rule := rbRuleFixOrLeft n)
          (by simp [rbLinTRS, rbLinRuleList]) (fun _ ↦ dmToSigTerm g)
    | passAndRight =>
      simpa only [dmToSigTerm, rbRulePassAndRight, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbLinTRS n) (rule := rbRulePassAndRight n)
          (by simp [rbLinTRS, rbLinRuleList]) (fun _ ↦ dmToSigTerm ψ)
    | passAndLeft =>
      simpa only [dmToSigTerm, rbRulePassAndLeft, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbLinTRS n) (rule := rbRulePassAndLeft n)
          (by simp [rbLinTRS, rbLinRuleList]) (fun _ ↦ dmToSigTerm ψ)
    | passOrRight =>
      simpa only [dmToSigTerm, rbRulePassOrRight, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbLinTRS n) (rule := rbRulePassOrRight n)
          (by simp [rbLinTRS, rbLinRuleList]) (fun _ ↦ dmToSigTerm ψ)
    | passOrLeft =>
      simpa only [dmToSigTerm, rbRulePassOrLeft, SigTerm.subst_app,
          SigTerm.subst_var, List.map_cons, List.map_nil] using
        TRS.Step.root (R := rbLinTRS n) (rule := rbRulePassOrLeft n)
          (by simp [rbLinTRS, rbLinRuleList]) (fun _ ↦ dmToSigTerm ψ)
  | congrNot _ ih => exact TRS.Step.arg DeMorganTermOp.not [] [] ih
  | congrAndLeft ψ _ ih => exact TRS.Step.arg DeMorganTermOp.and [] [dmToSigTerm ψ] ih
  | congrAndRight φ _ ih => exact TRS.Step.arg DeMorganTermOp.and [dmToSigTerm φ] [] ih
  | congrOrLeft ψ _ ih => exact TRS.Step.arg DeMorganTermOp.or [] [dmToSigTerm ψ] ih
  | congrOrRight φ _ ih => exact TRS.Step.arg DeMorganTermOp.or [dmToSigTerm φ] [] ih

private theorem dm_rbLinStep_of_step {n : ℕ} {t₁ t₂ : SigTerm (deMorganTermSig n) Empty}
    (h : TRS.Step (rbLinTRS n) t₁ t₂) (h₁ : t₁.WellArity) :
    DeMorganFormula.RBLinStep (sigTermToDM t₁) (sigTermToDM t₂) := by
  induction h with
  | @root rule hrule τ =>
    simp only [rbLinTRS, rbLinRuleList, List.mem_cons, List.not_mem_nil, or_false] at hrule
    rcases hrule with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [rbRuleZero, SigTerm.subst_app, List.map_cons, List.map_nil, sigTermToDM]
      exact .root .normZero
    · simp only [rbRuleNotNot, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.normNotNot _)
    · simp only [rbRuleFixAndRight, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.fixAndRight _)
    · simp only [rbRuleFixAndLeft, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.fixAndLeft _)
    · simp only [rbRuleFixOrRight, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.fixOrRight _)
    · simp only [rbRuleFixOrLeft, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.fixOrLeft _)
    · simp only [rbRulePassAndRight, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.passAndRight _)
    · simp only [rbRulePassAndLeft, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.passAndLeft _)
    · simp only [rbRulePassOrRight, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.passOrRight _)
    · simp only [rbRulePassOrLeft, SigTerm.subst_app,
        SigTerm.subst_var, List.map_cons, List.map_nil, sigTermToDM]
      exact .root (.passOrLeft _)
  | @arg f pre post a a' hsub ih =>
    cases h₁ with
    | app _ _ hlen hall =>
      cases f with
      | var _ | zero | one => simp [deMorganTermSig] at hlen
      | not =>
        cases pre with
        | nil =>
          cases post with
          | nil => exact .congrNot (ih (hall a (by simp)))
          | cons _ _ => simp [deMorganTermSig] at hlen
        | cons _ _ => simp [deMorganTermSig] at hlen
      | and =>
        cases pre with
        | nil =>
          cases post with
          | nil => simp [deMorganTermSig] at hlen
          | cons b post' =>
            cases post' with
            | nil => exact .congrAndLeft _ (ih (hall a (by simp)))
            | cons _ _ => simp [deMorganTermSig] at hlen
        | cons b pre' =>
          cases pre' with
          | nil =>
            cases post with
            | nil => exact .congrAndRight _ (ih (hall a (by simp)))
            | cons _ _ => simp [deMorganTermSig] at hlen
          | cons _ _ => simp [deMorganTermSig] at hlen
      | or =>
        cases pre with
        | nil =>
          cases post with
          | nil => simp [deMorganTermSig] at hlen
          | cons b post' =>
            cases post' with
            | nil => exact .congrOrLeft _ (ih (hall a (by simp)))
            | cons _ _ => simp [deMorganTermSig] at hlen
        | cons b pre' =>
          cases pre' with
          | nil =>
            cases post with
            | nil => exact .congrOrRight _ (ih (hall a (by simp)))
            | cons _ _ => simp [deMorganTermSig] at hlen
          | cons _ _ => simp [deMorganTermSig] at hlen

/-- `TRS.WellArityStep (rbLinTRS n)` corresponds 1:1 to `DeMorganFormula.RBLinStep`. -/
theorem rbLinTRS_wellArityStep_iff {n : ℕ} (t₁ t₂ : TRS.WellArityTerm (deMorganTermSig n)) :
    TRS.WellArityStep (rbLinTRS n) t₁ t₂ ↔
      DeMorganFormula.RBLinStep (dmEquivWellArityTerm n t₁) (dmEquivWellArityTerm n t₂) := by
  constructor
  · intro h
    exact dm_rbLinStep_of_step ((TRS.wellArityStep_iff _ _ _).mp h) t₁.property
  · intro h
    have h' := dm_step_of_rbLinStep h
    simp only [dmEquivWellArityTerm, Equiv.coe_fn_mk,
      dmToSigTerm_sigTermToDM _ t₁.property, dmToSigTerm_sigTermToDM _ t₂.property] at h'
    exact (TRS.wellArityStep_iff _ _ _).mpr h'

/-- `TRS.WellArityStep (rbLinTRS n)` is convergent. -/
theorem rbLinTRS_wellArity_convergent (n : ℕ) :
    Convergent (TRS.WellArityStep (rbLinTRS n)) :=
  TermGraph.convergent_of_equiv (dmEquivWellArityTerm n) rbLinTRS_wellArityStep_iff
    DeMorganFormula.rbLinStep_convergent

/-! ## 2. Headline Convergence Results for Circuit Term Graph Simplification (`thm:GE-confluent`) -/

/-- **Theorem (`thm:GE-confluent` (1), `03-DeMorgan-Simp.tex:178-184`)**:
The De Morgan circuit simplification system `S = CollapseTRS (rbTRS n)` (proper `R_B` term graph
rewriting plus the collapse rule) is **convergent up to hypergraph isomorphism**. -/
theorem system_S_convergent_up_to_iso (n : ℕ) :
    TermGraph.ConvergentUpTo (TermGraph.CollapseTRS (rbTRS n)) TermGraph.Iso :=
  TermGraph.plump_collapse_convergent_wellArity (rbTRS_wellArity_convergent n)

/-- **Sharp left-linear repair of `thm:GE-confluent` (2)**:
Plain term graph rewriting (without collapse) for the 10-rule left-linear subsystem `rbLinTRS n`
(`R_B^{lin}`) is **convergent up to bisimilarity**. -/
theorem plain_rewriting_RBLin_convergent_up_to_bisim (n : ℕ) :
    TermGraph.ConvergentUpTo (TermGraph.ProperStep (rbLinTRS n)) TermGraph.Bisimilar :=
  TermGraph.plump_plain_convergent_of_leftLinear_wellArity
    (rbLinTRS_wellArity_convergent n) (rbLinTRS_isLeftLinear n)

/-- Plain `R_B` term graph rewriting is always terminating, and any two derivations reaching
graphs whose unrollings are `R_B`-normal end at bisimilar graphs. -/
theorem plain_rewriting_RB_terminating_and_normal_bisim (n : ℕ) :
    Terminating (TermGraph.ProperStep (rbTRS n)) ∧
    ∀ {G H₁ H₂ : TermGraph (deMorganTermSig n)},
      ReflTransGen (TermGraph.ProperStep (rbTRS n)) G H₁ →
      ReflTransGen (TermGraph.ProperStep (rbTRS n)) G H₂ →
      Normal (TRS.Step (rbTRS n)) H₁.term → Normal (TRS.Step (rbTRS n)) H₂.term →
      TermGraph.Bisimilar H₁ H₂ :=
  TermGraph.plump_plain_terminating_and_normal_bisim_wellArity (rbTRS_wellArity_convergent n)

/-! ## 5. Semantics-Preserving Compilation of `Cslib` De Morgan Circuits to Term Graphs -/

/-- Evaluate a `TermGraph (deMorganTermSig n)` on a Boolean assignment `x : Fin n → Bool` via its
unrolled `DeMorganFormula (Fin n)`. -/
noncomputable def dmTermGraphEval {n : ℕ} (G : TermGraph (deMorganTermSig n))
    (x : Fin n → Bool) : Bool :=
  (sigTermToDM G.term).eval x

/-- Multi-step `CollapseTRS (rbTRS n)` simplification preserves Boolean circuit semantics. -/
theorem collapseTRS_rb_eval_eq {n : ℕ} {G H : TermGraph (deMorganTermSig n)}
    (h : ReflTransGen (TermGraph.CollapseTRS (rbTRS n)) G H) (x : Fin n → Bool) :
    dmTermGraphEval G x = dmTermGraphEval H x := by
  have hterm : ReflTransGen (TRS.Step (rbTRS n)) G.term H.term :=
    TermGraph.collapseTRS_star_term h
  have hform : ReflTransGen DeMorganFormula.RBStep
      (sigTermToDM G.term) (sigTermToDM H.term) := by
    have haux : ∀ {a b : SigTerm (deMorganTermSig n) Empty},
        ReflTransGen (TRS.Step (rbTRS n)) a b → a.WellArity →
          ReflTransGen DeMorganFormula.RBStep (sigTermToDM a) (sigTermToDM b) := by
      intro a b hab ha
      induction hab with
      | refl => exact .refl
      | @tail c d hac hcd ih =>
        have hc : c.WellArity := by
          clear hcd ih
          induction hac with
          | refl => exact ha
          | tail _ h2 ih2 => exact h2.wellArity_of ih2
        exact ih.tail (dm_rbStep_of_step hcd hc)
    exact haux hterm G.term_wellArity
  exact DeMorganFormula.rbStar_eval_eq hform x

private def boolOpToTermOp (n : ℕ) : Boolean.Op → DeMorganTermOp n
  | .const false => .zero
  | .const true => .one
  | .not => .not
  | .and => .and
  | .or => .or

private def wireToSum {n g : ℕ} : Wire n g → Fin n ⊕ Fin g
  | .input i => Sum.inl i
  | .gate j => Sum.inr j

private theorem program_lines_gate_lt {σ : Signature} {n g : ℕ}
    (p : Program σ n g) (j : Fin g) :
    ∀ (k : Fin (σ.Arity (p.lines j).op)) {j' : Fin g},
      (p.lines j).wires k = .gate j' → j'.val < j.val := by
  induction p with
  | empty => exact Fin.elim0 j
  | @gate g₀ p₀ line ih =>
    refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · rw [Program.lines_gate_last]
      intro k j' hw
      change Wire.Renaming.castSucc (line.wires k) = .gate j' at hw
      cases hlw : line.wires k with
      | input i => rw [hlw] at hw; cases hw
      | gate m =>
        rw [hlw] at hw
        change Wire.gate m.castSucc = Wire.gate j' at hw
        cases hw
        exact m.isLt
    · rw [Program.lines_gate_castSucc]
      intro k j' hw
      change Wire.Renaming.castSucc ((p₀.lines j₀).wires k) = .gate j' at hw
      cases hlw : (p₀.lines j₀).wires k with
      | input i => rw [hlw] at hw; cases hw
      | gate m =>
        rw [hlw] at hw
        change Wire.gate m.castSucc = Wire.gate j' at hw
        cases hw
        exact ih j₀ k hlw

private def lineArgs {n g : ℕ} : Line Boolean.signature n g → List (Fin n ⊕ Fin g)
  | ⟨.const _, _⟩ => []
  | ⟨.not, w⟩ => [wireToSum (w 0)]
  | ⟨.and, w⟩ => [wireToSum (w 0), wireToSum (w 1)]
  | ⟨.or, w⟩ => [wireToSum (w 0), wireToSum (w 1)]

private theorem lineArgs_length {n g : ℕ} (l : Line Boolean.signature n g) :
    (lineArgs l).length = (deMorganTermSig n).Arity (boolOpToTermOp n l.op) := by
  rcases l with ⟨op, w⟩
  cases op with
  | const b => cases b <;> rfl
  | not | and | or => rfl

private theorem lineArgs_mem_exists {n g : ℕ} (l : Line Boolean.signature n g)
    {y : Fin n ⊕ Fin g} (hy : y ∈ lineArgs l) :
    ∃ k : Fin (Boolean.signature.Arity l.op), wireToSum (l.wires k) = y := by
  rcases l with ⟨op, w⟩
  cases op with
  | const _ => cases hy
  | not =>
    simp only [lineArgs, List.mem_singleton] at hy
    exact ⟨0, hy.symm⟩
  | and =>
    simp only [lineArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  | or =>
    simp only [lineArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private def circuitToPreGraph {n : ℕ} (C : Circuit Boolean.signature n 1) :
    TermGraph.PreGraph (deMorganTermSig n) (Fin n ⊕ Fin C.size) where
  root := wireToSum (C.outputs 0)
  lab
    | Sum.inl i => .var i
    | Sum.inr j => boolOpToTermOp n (C.program.lines j).op
  args
    | Sum.inl _ => []
    | Sum.inr j => lineArgs (C.program.lines j)
  args_length v := by
    cases v with
    | inl i => rfl
    | inr j => exact lineArgs_length (C.program.lines j)
  acyclic := by
    let rank : Fin n ⊕ Fin C.size → ℕ
      | Sum.inl _ => 0
      | Sum.inr j => j.val + 1
    refine Subrelation.wf (r := InvImage (· < ·) rank) ?_ (InvImage.wf rank Nat.lt_wfRel.wf)
    intro c p hcp
    cases p with
    | inl i => cases hcp
    | inr j =>
      rcases lineArgs_mem_exists (C.program.lines j) hcp with ⟨k, hk⟩
      cases hw : (C.program.lines j).wires k with
      | input i =>
        rw [hw] at hk; subst hk
        change rank (Sum.inl i) < rank (Sum.inr j)
        simp [rank]
      | gate j' =>
        have hlt := program_lines_gate_lt C.program j k hw
        rw [hw] at hk; subst hk
        change rank (Sum.inr j') < rank (Sum.inr j)
        simp only [rank]; omega

/-- Canonical compilation of a single-output `Cslib` De Morgan circuit into a `TermGraph`. -/
noncomputable def circuitToTermGraph {n : ℕ} (C : Circuit Boolean.signature n 1) :
    TermGraph (deMorganTermSig n) :=
  (circuitToPreGraph C).gc

private theorem boolInterp_not (v : Fin 1 → Bool) :
    Boolean.interpretation .not v = !(v 0) := rfl

private theorem boolInterp_and (v : Fin 2 → Bool) :
    Boolean.interpretation .and v = (v 0 && v 1) := rfl

private theorem boolInterp_or (v : Fin 2 → Bool) :
    Boolean.interpretation .or v = (v 0 || v 1) := rfl

private theorem circuitToPreGraph_eval {n : ℕ} (C : Circuit Boolean.signature n 1)
    (x : Fin n → Bool) (v : Fin n ⊕ Fin C.size) :
    (sigTermToDM ((circuitToPreGraph C).termAt v)).eval x =
      match v with
      | Sum.inl i => x i
      | Sum.inr j => C.program.eval Boolean.interpretation x j := by
  induction v using (circuitToPreGraph C).acyclic.induction with
  | h v ih =>
    have heq := (circuitToPreGraph C).termAt_eq v
    cases v with
    | inl i =>
      rw [heq]; rfl
    | inr j =>
      dsimp only
      have hline := C.program.lines_eval Boolean.interpretation x j
      rw [← hline]
      have hih : ∀ y ∈ lineArgs (C.program.lines j),
          (sigTermToDM ((circuitToPreGraph C).termAt y)).eval x =
            match y with
            | Sum.inl i => x i
            | Sum.inr k => C.program.eval Boolean.interpretation x k := ih
      rcases hl : C.program.lines j with ⟨op, w⟩
      rw [hl] at hih
      have hlab : (circuitToPreGraph C).lab (Sum.inr j) = boolOpToTermOp n op := by
        simp [circuitToPreGraph, hl]
      have hargs : (circuitToPreGraph C).args (Sum.inr j) = lineArgs ⟨op, w⟩ := by
        simp [circuitToPreGraph, hl]
      rw [heq, hlab, hargs]
      cases op with
      | const b =>
        cases b <;> rfl
      | not =>
        have h0 := hih (wireToSum (w 0)) (by simp [lineArgs])
        simp only [boolOpToTermOp, lineArgs, List.map_cons, List.map_nil, sigTermToDM,
          DeMorganFormula.eval_not, Line.eval, boolInterp_not, Function.comp_apply]
        rw [h0]; cases w 0 <;> rfl
      | and =>
        have h0 := hih (wireToSum (w 0)) (by simp [lineArgs])
        have h1 := hih (wireToSum (w 1)) (by simp [lineArgs])
        simp only [boolOpToTermOp, lineArgs, List.map_cons, List.map_nil, sigTermToDM,
          DeMorganFormula.eval_and, Line.eval, boolInterp_and, Function.comp_apply]
        rw [h0, h1]; cases w 0 <;> cases w 1 <;> rfl
      | or =>
        have h0 := hih (wireToSum (w 0)) (by simp [lineArgs])
        have h1 := hih (wireToSum (w 1)) (by simp [lineArgs])
        simp only [boolOpToTermOp, lineArgs, List.map_cons, List.map_nil, sigTermToDM,
          DeMorganFormula.eval_or, Line.eval, boolInterp_or, Function.comp_apply]
        rw [h0, h1]; cases w 0 <;> cases w 1 <;> rfl

/-- `circuitToTermGraph C` computes the exact same Boolean function as `C`. -/
theorem circuitToTermGraph_eval {n : ℕ} (C : Circuit Boolean.signature n 1) (x : Fin n → Bool) :
    dmTermGraphEval (circuitToTermGraph C) x = C.eval Boolean.interpretation x 0 := by
  unfold dmTermGraphEval circuitToTermGraph
  rw [TermGraph.PreGraph.gc_term (circuitToPreGraph C), circuitToPreGraph_eval]
  simp only [Circuit.eval, Function.comp_apply, Program.trace, circuitToPreGraph]
  cases C.outputs 0 <;> rfl

/-! ## 6. Counterexample Refuting Literal `thm:ckt-simp-systems` (2) and `thm:GE-confluent` (2)

The 5-vertex fully-collapsed term graph `counterexG0` representing `(¬x₀) ∧ (¬¬¬x₀)` demonstrates
that plain term graph rewriting without collapse (`ProperStep (rbTRS 1)`) is NOT confluent up to
bisimilarity because `R_B` is not left-linear (`g ∧ g → g` requires two identical child vertices).
-/

private def cxG0Lab : Fin 5 → DeMorganTermOp 1
  | 0 => .var 0
  | 1 => .not
  | 2 => .not
  | 3 => .not
  | 4 => .and

private def cxG0Args : Fin 5 → List (Fin 5)
  | 0 => []
  | 1 => [0]
  | 2 => [1]
  | 3 => [2]
  | 4 => [1, 3]

/-- Concrete 5-vertex fully-collapsed term graph `G₀` representing `(¬x₀) ∧ (¬¬¬x₀)`. -/
def counterexG0 : TermGraph (deMorganTermSig 1) where
  numNodes := 5
  root := 4
  lab := cxG0Lab
  args := cxG0Args
  args_length v := by fin_cases v <;> rfl
  reachable v := by
    fin_cases v
    · exact ((((ReflTransGen.refl.tail (by decide : (3 : Fin 5) ∈ cxG0Args 4)).tail
        (by decide : (2 : Fin 5) ∈ cxG0Args 3)).tail
        (by decide : (1 : Fin 5) ∈ cxG0Args 2)).tail
        (by decide : (0 : Fin 5) ∈ cxG0Args 1))
    · exact ReflTransGen.single (by decide : (1 : Fin 5) ∈ cxG0Args 4)
    · exact (ReflTransGen.single (by decide : (3 : Fin 5) ∈ cxG0Args 4)).tail
        (by decide : (2 : Fin 5) ∈ cxG0Args 3)
    · exact ReflTransGen.single (by decide : (3 : Fin 5) ∈ cxG0Args 4)
    · exact .refl
  acyclic := by
    refine Subrelation.wf (r := InvImage (· < ·) Fin.val) ?_ (InvImage.wf Fin.val Nat.lt_wfRel.wf)
    intro c p hcp
    fin_cases p <;> fin_cases c <;> simp [cxG0Args, InvImage] at hcp ⊢

private def cxG1Lab : Fin 3 → DeMorganTermOp 1
  | 0 => .var 0
  | 1 => .not
  | 2 => .and

private def cxG1Args : Fin 3 → List (Fin 3)
  | 0 => []
  | 1 => [0]
  | 2 => [1, 1]

/-- Intermediate 3-vertex term graph `G₁` (`(¬x₀) ∧ (¬x₀)` with a single shared `¬x₀` vertex). -/
def counterexG1 : TermGraph (deMorganTermSig 1) where
  numNodes := 3
  root := 2
  lab := cxG1Lab
  args := cxG1Args
  args_length v := by fin_cases v <;> rfl
  reachable v := by
    fin_cases v
    · exact (ReflTransGen.single (by decide : (1 : Fin 3) ∈ cxG1Args 2)).tail
        (by decide : (0 : Fin 3) ∈ cxG1Args 1)
    · exact ReflTransGen.single (by decide : (1 : Fin 3) ∈ cxG1Args 2)
    · exact .refl
  acyclic := by
    refine Subrelation.wf (r := InvImage (· < ·) Fin.val) ?_ (InvImage.wf Fin.val Nat.lt_wfRel.wf)
    intro c p hcp
    fin_cases p <;> fin_cases c <;> simp [cxG1Args, InvImage] at hcp ⊢

private def cxH1Lab : Fin 2 → DeMorganTermOp 1
  | 0 => .var 0
  | 1 => .not

private def cxH1Args : Fin 2 → List (Fin 2)
  | 0 => []
  | 1 => [0]

/-- Normal form `H₁` on branch 1: `¬x₀` (`0` binary gates). -/
def counterexH1 : TermGraph (deMorganTermSig 1) where
  numNodes := 2
  root := 1
  lab := cxH1Lab
  args := cxH1Args
  args_length v := by fin_cases v <;> rfl
  reachable v := by
    fin_cases v
    · exact ReflTransGen.single (by decide : (0 : Fin 2) ∈ cxH1Args 1)
    · exact .refl
  acyclic := by
    refine Subrelation.wf (r := InvImage (· < ·) Fin.val) ?_ (InvImage.wf Fin.val Nat.lt_wfRel.wf)
    intro c p hcp
    fin_cases p <;> fin_cases c <;> simp [cxH1Args, InvImage] at hcp ⊢

private def cxH2Lab : Fin 4 → DeMorganTermOp 1
  | 0 => .var 0
  | 1 => .not
  | 2 => .not
  | 3 => .and

private def cxH2Args : Fin 4 → List (Fin 4)
  | 0 => []
  | 1 => [0]
  | 2 => [0]
  | 3 => [1, 2]

/-- Normal form `H₂` on branch 2: `(¬x₀) ∧ (¬x₀)` with two DISTINCT `¬x₀` vertices (`1 ≠ 2`), so
`g ∧ g → g` cannot match without a prior collapse step. -/
def counterexH2 : TermGraph (deMorganTermSig 1) where
  numNodes := 4
  root := 3
  lab := cxH2Lab
  args := cxH2Args
  args_length v := by fin_cases v <;> rfl
  reachable v := by
    fin_cases v
    · exact (ReflTransGen.single (by decide : (1 : Fin 4) ∈ cxH2Args 3)).tail
        (by decide : (0 : Fin 4) ∈ cxH2Args 1)
    · exact ReflTransGen.single (by decide : (1 : Fin 4) ∈ cxH2Args 3)
    · exact ReflTransGen.single (by decide : (2 : Fin 4) ∈ cxH2Args 3)
    · exact .refl
  acyclic := by
    refine Subrelation.wf (r := InvImage (· < ·) Fin.val) ?_ (InvImage.wf Fin.val Nat.lt_wfRel.wf)
    intro c p hcp
    fin_cases p <;> fin_cases c <;> simp [cxH2Args, InvImage] at hcp ⊢

private def g0v (k : Fin 5) : Fin counterexG0.numNodes := k
private def g1v (k : Fin 3) : Fin counterexG1.numNodes := k
private def h2v (k : Fin 4) : Fin counterexH2.numNodes := k

private theorem counterexG0_termAt_vals :
    counterexG0.termAt (g0v 0) = .app (.var 0) [] ∧
    counterexG0.termAt (g0v 1) = .app .not [.app (.var 0) []] ∧
    counterexG0.termAt (g0v 2) = .app .not [.app .not [.app (.var 0) []]] ∧
    counterexG0.termAt (g0v 3) = .app .not [.app .not [.app .not [.app (.var 0) []]]] ∧
    counterexG0.termAt (g0v 4) = .app .and [.app .not [.app (.var 0) []],
      .app .not [.app .not [.app .not [.app (.var 0) []]]]] := by
  have h0 : counterexG0.termAt (g0v 0) = .app (.var 0) [] := by
    rw [counterexG0.termAt_eq]; rfl
  have h1 : counterexG0.termAt (g0v 1) = .app .not [.app (.var 0) []] := by
    rw [counterexG0.termAt_eq]; simpa [counterexG0, g0v, cxG0Lab, cxG0Args] using congrArg
      (fun t ↦ SigTerm.app DeMorganTermOp.not [t]) h0
  have h2 : counterexG0.termAt (g0v 2) = .app .not [.app .not [.app (.var 0) []]] := by
    rw [counterexG0.termAt_eq]; simpa [counterexG0, g0v, cxG0Lab, cxG0Args] using congrArg
      (fun t ↦ SigTerm.app DeMorganTermOp.not [t]) h1
  have h3 : counterexG0.termAt (g0v 3) = .app .not [.app .not [.app .not [.app (.var 0) []]]] := by
    rw [counterexG0.termAt_eq]; simpa [counterexG0, g0v, cxG0Lab, cxG0Args] using congrArg
      (fun t ↦ SigTerm.app DeMorganTermOp.not [t]) h2
  have h4 : counterexG0.termAt (g0v 4) = .app .and [.app .not [.app (.var 0) []],
      .app .not [.app .not [.app .not [.app (.var 0) []]]]] := by
    rw [counterexG0.termAt_eq]
    simpa [counterexG0, g0v, cxG0Lab, cxG0Args] using congrArg₂
      (fun a b ↦ SigTerm.app DeMorganTermOp.and [a, b]) h1 h3
  exact ⟨h0, h1, h2, h3, h4⟩

/-- The starting counterexample `counterexG0` is already in collapse-normal form (no two vertices
represent the same subterm). -/
theorem counterexG0_collapseNormal : Normal TermGraph.CollapseStep counterexG0 := by
  rw [TermGraph.normal_collapseStep_iff_termAt_injective]
  rcases counterexG0_termAt_vals with ⟨h0, h1, h2, h3, h4⟩
  have hval : ∀ u : Fin counterexG0.numNodes,
      (counterexG0.termAt u).size = ![1, 2, 3, 4, 7] u := by
    intro u
    fin_cases u
    · change (counterexG0.termAt (g0v 0)).size = 1; rw [h0]; simp
    · change (counterexG0.termAt (g0v 1)).size = 2; rw [h1]; simp
    · change (counterexG0.termAt (g0v 2)).size = 3; rw [h2]; simp
    · change (counterexG0.termAt (g0v 3)).size = 4; rw [h3]; simp
    · change (counterexG0.termAt (g0v 4)).size = 7; rw [h4]; simp
  intro u v huv
  have hsz : (![1, 2, 3, 4, 7] : Fin 5 → ℕ) u = (![1, 2, 3, 4, 7] : Fin 5 → ℕ) v := by
    rw [← hval u, ← hval v]; exact congrArg SigTerm.size huv
  fin_cases u <;> fin_cases v <;> first | rfl | exact absurd hsz (by decide)

/-- Branch 1, step 1: `counterexG0 ⇒ counterexG1` via `¬¬g → g` at vertex `3` (`g ↦ 1`). -/
theorem counterexG0_step_G1 : TermGraph.ProperStep (rbTRS 1) counterexG0 counterexG1 := by
  have hm : TermGraph.MatchesAt counterexG0 (fun _ ↦ g0v 1) (rbRuleNotNot 1).lhs (g0v 3) := by
    refine .app DeMorganTermOp.not [_] (g0v 3) rfl rfl fun k hk ↦ ?_
    simp only [List.length_cons, List.length_nil] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    refine .app DeMorganTermOp.not [_] (g0v 2) rfl rfl fun j hj ↦ ?_
    simp only [List.length_cons, List.length_nil] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact .var () (g0v 1) rfl
  refine TermGraph.properStep_of_var_rhs_inj (v := g0v 3) (rule := rbRuleNotNot 1)
    (by simp [rbTRS, rbRuleList]) () rfl (fun _ ↦ g0v 1) hm ![g0v 0, g0v 1, g0v 4] ?_ rfl ?_ ?_
  · intro a b hab
    have hval := congrArg Fin.val hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hval (by decide)
  · intro u; fin_cases u <;> rfl
  · intro u; fin_cases u <;> rfl

/-- Branch 1, step 2: `counterexG1 ⇒ counterexH1` via `g ∧ g → g` at vertex `2` (`g ↦ 1`). -/
theorem counterexG1_step_H1 : TermGraph.ProperStep (rbTRS 1) counterexG1 counterexH1 := by
  have hm : TermGraph.MatchesAt counterexG1 (fun _ ↦ g1v 1) (rbRuleAndIdem 1).lhs (g1v 2) := by
    refine .app DeMorganTermOp.and [_, _] (g1v 2) rfl rfl fun k hk ↦ ?_
    simp only [List.length_cons, List.length_nil] at hk
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl <;> exact .var () (g1v 1) rfl
  refine TermGraph.properStep_of_var_rhs_inj (v := g1v 2) (rule := rbRuleAndIdem 1)
    (by simp [rbTRS, rbRuleList]) () rfl (fun _ ↦ g1v 1) hm ![g1v 0, g1v 1] ?_ rfl ?_ ?_
  · intro a b hab
    have hval := congrArg Fin.val hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hval (by decide)
  · intro u; fin_cases u <;> rfl
  · intro u; fin_cases u <;> rfl

/-- Branch 1 complete derivation: `counterexG0 ⇒* counterexH1`. -/
theorem counterex_path1 :
    ReflTransGen (TermGraph.ProperStep (rbTRS 1)) counterexG0 counterexH1 :=
  (ReflTransGen.single counterexG0_step_G1).tail counterexG1_step_H1

/-- Branch 2 derivation: `counterexG0 ⇒ counterexH2` via `¬¬g → g` at vertex `2` (`g ↦ 0`). -/
theorem counterex_path2 : TermGraph.ProperStep (rbTRS 1) counterexG0 counterexH2 := by
  have hm : TermGraph.MatchesAt counterexG0 (fun _ ↦ g0v 0) (rbRuleNotNot 1).lhs (g0v 2) := by
    refine .app DeMorganTermOp.not [_] (g0v 2) rfl rfl fun k hk ↦ ?_
    simp only [List.length_cons, List.length_nil] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    refine .app DeMorganTermOp.not [_] (g0v 1) rfl rfl fun j hj ↦ ?_
    simp only [List.length_cons, List.length_nil] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact .var () (g0v 0) rfl
  refine TermGraph.properStep_of_var_rhs_inj (v := g0v 2) (rule := rbRuleNotNot 1)
    (by simp [rbTRS, rbRuleList]) () rfl (fun _ ↦ g0v 0) hm
    ![g0v 0, g0v 1, g0v 3, g0v 4] ?_ rfl ?_ ?_
  · intro a b hab
    have hval := congrArg Fin.val hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hval (by decide)
  · intro u; fin_cases u <;> rfl
  · intro u; fin_cases u <;> rfl

/-- Non-vacuity witness for `CollapseStep`: collapsing the duplicated `¬x₀` vertices (`1, 2 ↦ 1`)
in `counterexH2` yields `counterexG1`, restoring joinability with `counterexH1`. -/
theorem counterexH2_collapse_to_G1 : TermGraph.CollapseStep counterexH2 counterexG1 := by
  rw [TermGraph.collapseStep_iff]
  let f : TermGraph.Morphism counterexH2 counterexG1 :=
    { toFun := ![g1v 0, g1v 1, g1v 1, g1v 2]
      map_root := rfl
      map_lab := fun v ↦ by fin_cases v <;> rfl
      map_args := fun v ↦ by fin_cases v <;> rfl }
  refine ⟨f, fun hinj ↦ ?_⟩
  have h12 : h2v 1 = h2v 2 := hinj rfl
  exact absurd (congrArg Fin.val h12) (by decide)

private theorem matchesAt_app_lab {σ : Signature.{0}} {Z : Type} {G : TermGraph σ}
    {p : Z → Fin G.numNodes} {f : σ.Op} {args : List (SigTerm σ Z)} {v : Fin G.numNodes}
    (h : TermGraph.MatchesAt G p (.app f args) v) : G.lab v = f := by
  cases h; assumption

private theorem matchesAt_app_child {σ : Signature.{0}} {Z : Type} {G : TermGraph σ}
    {p : Z → Fin G.numNodes} {f : σ.Op} {args : List (SigTerm σ Z)} {v : Fin G.numNodes}
    (h : TermGraph.MatchesAt G p (.app f args) v) (k : ℕ) (hk : k < args.length)
    (hk' : k < (G.args v).length) :
    TermGraph.MatchesAt G p (args[k]'hk) ((G.args v)[k]'hk') := by
  cases h with
  | app _ _ _ _ hlen hkids => exact hkids k hk

private theorem matchesAt_var_eq {σ : Signature.{0}} {Z : Type} {G : TermGraph σ}
    {p : Z → Fin G.numNodes} {z : Z} {v : Fin G.numNodes}
    (h : TermGraph.MatchesAt G p (.var z) v) : p z = v := by
  cases h; assumption

/-- `counterexH1` (`¬x₀`) is a normal form of `ProperStep (rbTRS 1)`. -/
theorem counterexH1_normal : Normal (TermGraph.ProperStep (rbTRS 1)) counterexH1 := by
  rintro ⟨_, hstep⟩
  rcases (TermGraph.properStep_iff _ _ _).mp hstep with ⟨v, rule, p, hmatch, hrule, _⟩
  simp only [rbTRS, rbRuleList, List.mem_cons, List.not_mem_nil, or_false] at hrule
  rcases hrule with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hlab := matchesAt_app_lab hmatch
    fin_cases v
    all_goals
      simp [counterexH1, cxH1Lab] at hlab
  -- Only remaining case: `rbRuleNotNot` at `v = 1`, whose child is `0` labeled `var 0 ≠ not`.
  have hc := matchesAt_app_lab (matchesAt_app_child hmatch 0 (by decide) (by decide))
  simp [counterexH1, cxH1Lab, cxH1Args] at hc

/-- `counterexH2` (`(¬x₀) ∧ (¬x₀)` with two distinct `¬x₀` vertices) is a **normal form** of plain
`ProperStep (rbTRS 1)` rewriting (without collapse). -/
theorem counterexH2_normal : Normal (TermGraph.ProperStep (rbTRS 1)) counterexH2 := by
  rintro ⟨_, hstep⟩
  rcases (TermGraph.properStep_iff _ _ _).mp hstep with ⟨v, rule, p, hmatch, hrule, _⟩
  simp only [rbTRS, rbRuleList, List.mem_cons, List.not_mem_nil, or_false] at hrule
  rcases hrule with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hlab := matchesAt_app_lab hmatch
    fin_cases v <;> simp [counterexH2, cxH2Lab] at hlab
  · have hlab := matchesAt_app_lab hmatch
    fin_cases v
    · simp [counterexH2, cxH2Lab] at hlab
    · have hc := matchesAt_app_lab (matchesAt_app_child hmatch 0 (by decide) (by decide))
      simp [counterexH2, cxH2Lab, cxH2Args] at hc
    · have hc := matchesAt_app_lab (matchesAt_app_child hmatch 0 (by decide) (by decide))
      simp [counterexH2, cxH2Lab, cxH2Args] at hc
    · simp [counterexH2, cxH2Lab] at hlab
  · -- `rbRuleAndIdem` (`g ∧ g → g`): at `v = 3`, forces `p () = 1` AND `p () = 2`!
    have hlab := matchesAt_app_lab hmatch
    fin_cases v
    · simp [counterexH2, cxH2Lab] at hlab
    · simp [counterexH2, cxH2Lab] at hlab
    · simp [counterexH2, cxH2Lab] at hlab
    · have hp1 : p () = h2v 1 :=
        matchesAt_var_eq (matchesAt_app_child hmatch 0 (by decide) (by decide))
      have hp2 : p () = h2v 2 :=
        matchesAt_var_eq (matchesAt_app_child hmatch 1 (by decide) (by decide))
      have h12 : h2v 1 = h2v 2 := hp1.symm.trans hp2
      exact absurd (congrArg Fin.val h12) (by decide)
  · have hlab := matchesAt_app_lab hmatch
    fin_cases v <;> simp [counterexH2, cxH2Lab] at hlab
  · have hlab := matchesAt_app_lab hmatch
    fin_cases v
    · simp [counterexH2, cxH2Lab] at hlab
    · simp [counterexH2, cxH2Lab] at hlab
    · simp [counterexH2, cxH2Lab] at hlab
    · have hc1 := matchesAt_app_child hmatch 1 (by decide) (by decide)
      have hc2 := matchesAt_app_lab (matchesAt_app_child hc1 0 (by decide) (by decide))
      simp [counterexH2, cxH2Lab, cxH2Args] at hc2
  · have hlab := matchesAt_app_lab hmatch
    fin_cases v
    · simp [counterexH2, cxH2Lab] at hlab
    · simp [counterexH2, cxH2Lab] at hlab
    · simp [counterexH2, cxH2Lab] at hlab
    · have hc1 := matchesAt_app_child hmatch 0 (by decide) (by decide)
      have hc2 := matchesAt_app_lab (matchesAt_app_child hc1 0 (by decide) (by decide))
      simp [counterexH2, cxH2Lab, cxH2Args] at hc2
  · have hlab := matchesAt_app_lab hmatch
    fin_cases v <;> simp [counterexH2, cxH2Lab] at hlab
  · have hlab := matchesAt_app_lab hmatch
    fin_cases v <;> simp [counterexH2, cxH2Lab] at hlab
  · have hlab := matchesAt_app_lab hmatch
    fin_cases v
    · simp [counterexH2, cxH2Lab] at hlab
    · simp [counterexH2, cxH2Lab] at hlab
    · simp [counterexH2, cxH2Lab] at hlab
    · have hc := matchesAt_app_lab (matchesAt_app_child hmatch 1 (by decide) (by decide))
      simp [counterexH2, cxH2Lab, cxH2Args] at hc
  · have hlab := matchesAt_app_lab hmatch
    fin_cases v
    · simp [counterexH2, cxH2Lab] at hlab
    · simp [counterexH2, cxH2Lab] at hlab
    · simp [counterexH2, cxH2Lab] at hlab
    · have hc := matchesAt_app_lab (matchesAt_app_child hmatch 0 (by decide) (by decide))
      simp [counterexH2, cxH2Lab, cxH2Args] at hc
  · have hlab := matchesAt_app_lab hmatch
    fin_cases v <;> simp [counterexH2, cxH2Lab] at hlab
  · have hlab := matchesAt_app_lab hmatch
    fin_cases v <;> simp [counterexH2, cxH2Lab] at hlab
  · -- `rbRuleTautAndRight` (`g ∧ ¬g → ¬1`): at `v = 3`, forces `p () = 1` AND `p () = 0`!
    have hlab := matchesAt_app_lab hmatch
    fin_cases v
    · simp [counterexH2, cxH2Lab] at hlab
    · simp [counterexH2, cxH2Lab] at hlab
    · simp [counterexH2, cxH2Lab] at hlab
    · have hp1 : p () = h2v 1 :=
        matchesAt_var_eq (matchesAt_app_child hmatch 0 (by decide) (by decide))
      have hc1 := matchesAt_app_child hmatch 1 (by decide) (by decide)
      have hp0 : p () = h2v 0 :=
        matchesAt_var_eq (matchesAt_app_child hc1 0 (by decide) (by decide))
      have h10 : h2v 1 = h2v 0 := hp1.symm.trans hp0
      exact absurd (congrArg Fin.val h10) (by decide)
  · -- `rbRuleTautAndLeft` (`¬g ∧ g → ¬1`): at `v = 3`, forces `p () = 0` AND `p () = 2`!
    have hlab := matchesAt_app_lab hmatch
    fin_cases v
    · simp [counterexH2, cxH2Lab] at hlab
    · simp [counterexH2, cxH2Lab] at hlab
    · simp [counterexH2, cxH2Lab] at hlab
    · have hc0 := matchesAt_app_child hmatch 0 (by decide) (by decide)
      have hp0 : p () = h2v 0 :=
        matchesAt_var_eq (matchesAt_app_child hc0 0 (by decide) (by decide))
      have hp2 : p () = h2v 2 :=
        matchesAt_var_eq (matchesAt_app_child hmatch 1 (by decide) (by decide))
      have h02 : h2v 0 = h2v 2 := hp0.symm.trans hp2
      exact absurd (congrArg Fin.val h02) (by decide)
  · have hlab := matchesAt_app_lab hmatch
    fin_cases v <;> simp [counterexH2, cxH2Lab] at hlab
  · have hlab := matchesAt_app_lab hmatch
    fin_cases v <;> simp [counterexH2, cxH2Lab] at hlab

/-- `counterexH1` (`¬x₀`) and `counterexH2` (`(¬x₀) ∧ (¬x₀)`) are NOT bisimilar. -/
theorem counterex_not_bisimilar : ¬ TermGraph.Bisimilar counterexH1 counterexH2 := by
  rw [TermGraph.bisimilar_iff, TermGraph.term_eq_termAt_root, TermGraph.term_eq_termAt_root]
  rw [counterexH1.termAt_eq, counterexH2.termAt_eq]
  intro h
  simp only [counterexH1, cxH1Lab, counterexH2, cxH2Lab, SigTerm.app.injEq] at h
  cases h.1

/-- **Refutation of literal `\label{thm:GE-confluent}` (2)** (`03-DeMorgan-Simp.tex:178-185`):
plain term graph rewriting `S' = ProperStep (rbTRS 1)` without collapse is **not** confluent up
to bisimilarity. -/
theorem plain_rewriting_RB_not_confluent_up_to_bisim :
    ¬ TermGraph.ConfluentUpTo (TermGraph.ProperStep (rbTRS 1)) TermGraph.Bisimilar := by
  intro hconf
  rw [TermGraph.confluentUpTo_iff] at hconf
  rcases hconf counterexG0 counterexH1 counterexH2 counterex_path1
      (ReflTransGen.single counterex_path2) with ⟨K₁, K₂, hK₁, hK₂, hbis⟩
  have h1 : K₁ = counterexH1 := by
    cases ReflTransGen.cases_head hK₁ with
    | inl heq => exact heq.symm
    | inr hstep => rcases hstep with ⟨M, hM, _⟩; exact False.elim (counterexH1_normal ⟨M, hM⟩)
  have h2 : K₂ = counterexH2 := by
    cases ReflTransGen.cases_head hK₂ with
    | inl heq => exact heq.symm
    | inr hstep => rcases hstep with ⟨M, hM, _⟩; exact False.elim (counterexH2_normal ⟨M, hM⟩)
  subst h1; subst h2
  exact counterex_not_bisimilar hbis

/-- **Refutation of literal `\label{thm:ckt-simp-systems}` (2)** (`03-DeMorgan-Simp.tex:163-170`):
there exists a convergent TRS `R` whose plain term graph rewriting system (without collapse) is
not confluent up to bisimilarity when left-linearity is omitted. -/
theorem plump_plain_confluent_false_without_leftLinear :
    ∃ (σ : Signature.{0}) (Z : Type) (R : TRS σ Z),
      Convergent (TRS.WellArityStep R) ∧
      ¬ TermGraph.ConfluentUpTo (TermGraph.ProperStep R) TermGraph.Bisimilar :=
  ⟨deMorganTermSig 1, Unit, rbTRS 1, rbTRS_wellArity_convergent 1,
    plain_rewriting_RB_not_confluent_up_to_bisim⟩

end Papers.arxiv_2602_17942
