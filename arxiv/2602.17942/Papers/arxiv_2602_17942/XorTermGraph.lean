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

public import Papers.arxiv_2602_17942.TermGraphRewrite
public import Papers.arxiv_2602_17942.XorBasisTRS
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# XOR-Basis `{∧, ⊕, ¬, 0, 1}` Term Graph Simplification System

This module instantiates Plump's term graph rewriting framework on the `{∧, ⊕, ¬, 0, 1}` basis
(`01-intro.tex:25-27`, `02-prelims.tex:4`, `03-DeMorgan-Simp.tex:31`), lifting `XorFormula.RXorStep`
to `TermGraph (xorTermSig n)` and proving **`xor_system_S_convergent_up_to_iso`**: the
collapse-plus-proper simplification system for `R_⊕` is convergent up to hypergraph isomorphism.
-/

public section

namespace Papers.arxiv_2602_17942

open Cslib.Circuits Relation

/-- Operation symbols of the `n`-input `{∧, ⊕, ¬, 0, 1}` term-graph signature. -/
inductive XorTermOp (n : ℕ) : Type
  /-- Input variable `x_i`. -/
  | var (i : Fin n) : XorTermOp n
  /-- Boolean constant `0`. -/
  | zero : XorTermOp n
  /-- Boolean constant `1`. -/
  | one : XorTermOp n
  /-- Unary negation `¬`. -/
  | not : XorTermOp n
  /-- Binary conjunction `∧`. -/
  | and : XorTermOp n
  /-- Binary exclusive-or `⊕`. -/
  | xor : XorTermOp n
  deriving DecidableEq

/-- Ranked signature for `n`-input `{∧, ⊕, ¬, 0, 1}` term graphs. -/
abbrev xorTermSig (n : ℕ) : Signature.{0} where
  Op := XorTermOp n
  Arity
    | .var _ => 0
    | .zero => 0
    | .one => 0
    | .not => 1
    | .and => 2
    | .xor => 2

/-- Embed a `XorFormula (Fin n)` into a closed `SigTerm (xorTermSig n) Empty`. -/
@[expose] def xorToSigTerm {n : ℕ} : XorFormula (Fin n) → SigTerm (xorTermSig n) Empty
  | .var i => .app (.var i) []
  | .zero => .app .zero []
  | .one => .app .one []
  | .not φ => .app .not [xorToSigTerm φ]
  | .and φ ψ => .app .and [xorToSigTerm φ, xorToSigTerm ψ]
  | .xor φ ψ => .app .xor [xorToSigTerm φ, xorToSigTerm ψ]

/-- Every `xorToSigTerm φ` is arity well-formed. -/
theorem xorToSigTerm_wellArity {n : ℕ} (φ : XorFormula (Fin n)) : (xorToSigTerm φ).WellArity := by
  induction φ with
  | var i => exact .app (σ := xorTermSig n) (XorTermOp.var i) [] rfl (by simp)
  | zero => exact .app (σ := xorTermSig n) XorTermOp.zero [] rfl (by simp)
  | one => exact .app (σ := xorTermSig n) XorTermOp.one [] rfl (by simp)
  | not φ ih =>
    refine .app XorTermOp.not [xorToSigTerm φ] (by rfl) fun t ht ↦ ?_
    simp only [List.mem_singleton] at ht; exact ht ▸ ih
  | and φ ψ ihφ ihψ =>
    refine .app XorTermOp.and [xorToSigTerm φ, xorToSigTerm ψ] (by rfl) fun t ht ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> assumption
  | xor φ ψ ihφ ihψ =>
    refine .app XorTermOp.xor [xorToSigTerm φ, xorToSigTerm ψ] (by rfl) fun t ht ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> assumption

/-- Convert a closed `{∧, ⊕, ¬, 0, 1}` `SigTerm` back to `XorFormula (Fin n)` (exact inverse of
`xorToSigTerm` on arity-well-formed terms). -/
@[expose] def sigTermToXor {n : ℕ} : SigTerm (xorTermSig n) Empty → XorFormula (Fin n)
  | .var z => z.elim
  | .app (.var i) [] => .var i
  | .app .zero [] => .zero
  | .app .one [] => .one
  | .app .not [a] => .not (sigTermToXor a)
  | .app .and [a, b] => .and (sigTermToXor a) (sigTermToXor b)
  | .app .xor [a, b] => .xor (sigTermToXor a) (sigTermToXor b)
  | .app _ _ => .zero

private theorem sigTermToXor_xorToSigTerm {n : ℕ} (φ : XorFormula (Fin n)) :
    sigTermToXor (xorToSigTerm φ) = φ := by
  induction φ with
  | var _ | zero | one => rfl
  | not _ ih => exact congrArg XorFormula.not ih
  | and _ _ ihφ ihψ => exact congrArg₂ XorFormula.and ihφ ihψ
  | xor _ _ ihφ ihψ => exact congrArg₂ XorFormula.xor ihφ ihψ

private theorem xorToSigTerm_sigTermToXor {n : ℕ} (t : SigTerm (xorTermSig n) Empty)
    (ht : t.WellArity) : xorToSigTerm (sigTermToXor t) = t := by
  match t with
  | .var z => exact z.elim
  | .app f args =>
    cases ht with
    | app _ _ hlen hall =>
      cases f with
      | var _ => cases args with | nil => rfl | cons _ _ => cases hlen
      | zero => cases args with | nil => rfl | cons _ _ => cases hlen
      | one => cases args with | nil => rfl | cons _ _ => cases hlen
      | not =>
        match args, hlen, hall with
        | [a], _, hall =>
          simp only [sigTermToXor, xorToSigTerm]
          congr 1; simp [xorToSigTerm_sigTermToXor a (hall a (by simp))]
      | and =>
        match args, hlen, hall with
        | [a, b], _, hall =>
          simp only [sigTermToXor, xorToSigTerm]
          congr 1
          simp [xorToSigTerm_sigTermToXor a (hall a (by simp)),
            xorToSigTerm_sigTermToXor b (hall b (by simp))]
      | xor =>
        match args, hlen, hall with
        | [a, b], _, hall =>
          simp only [sigTermToXor, xorToSigTerm]
          congr 1
          simp [xorToSigTerm_sigTermToXor a (hall a (by simp)),
            xorToSigTerm_sigTermToXor b (hall b (by simp))]

/-- Canonical bijection between well-arity ground `{∧, ⊕, ¬, 0, 1}` terms and `XorFormula (Fin n)`.
-/
def xorEquivWellArityTerm (n : ℕ) :
    TRS.WellArityTerm (xorTermSig n) ≃ XorFormula (Fin n) where
  toFun t := sigTermToXor t.val
  invFun φ := ⟨xorToSigTerm φ, xorToSigTerm_wellArity φ⟩
  left_inv t := Subtype.ext (xorToSigTerm_sigTermToXor t.val t.property)
  right_inv φ := sigTermToXor_xorToSigTerm φ

section RXorRules

variable (n : ℕ)

private abbrev xG : SigTerm (xorTermSig n) Unit := .var ()
private abbrev xZero : SigTerm (xorTermSig n) Unit := .app XorTermOp.zero []
private abbrev xOne : SigTerm (xorTermSig n) Unit := .app XorTermOp.one []
private abbrev xNot (t : SigTerm (xorTermSig n) Unit) : SigTerm (xorTermSig n) Unit :=
  .app XorTermOp.not [t]
private abbrev xAnd (a b : SigTerm (xorTermSig n) Unit) : SigTerm (xorTermSig n) Unit :=
  .app XorTermOp.and [a, b]
private abbrev xXor (a b : SigTerm (xorTermSig n) Unit) : SigTerm (xorTermSig n) Unit :=
  .app XorTermOp.xor [a, b]

private theorem xWA_var : (xG n).WellArity := .var ()
private theorem xWA_zero : (xZero n).WellArity :=
  .app (σ := xorTermSig n) XorTermOp.zero [] rfl (by simp)
private theorem xWA_one : (xOne n).WellArity :=
  .app (σ := xorTermSig n) XorTermOp.one [] rfl (by simp)
private theorem xWA_not {t : SigTerm (xorTermSig n) Unit} (ht : t.WellArity) :
    (xNot n t).WellArity := by
  refine .app XorTermOp.not [t] (by rfl) fun u hu ↦ ?_
  simp only [List.mem_singleton] at hu; exact hu ▸ ht
private theorem xWA_and {a b : SigTerm (xorTermSig n) Unit}
    (ha : a.WellArity) (hb : b.WellArity) : (xAnd n a b).WellArity := by
  refine .app XorTermOp.and [a, b] (by rfl) fun u hu ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl <;> assumption
private theorem xWA_xor {a b : SigTerm (xorTermSig n) Unit}
    (ha : a.WellArity) (hb : b.WellArity) : (xXor n a b).WellArity := by
  refine .app XorTermOp.xor [a, b] (by rfl) fun u hu ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl <;> assumption

/-- The 16 indexed rules of the convergent `{∧, ⊕, ¬, 0, 1}` TRS `R_⊕`. -/
def rxorRule : Fin 16 → TermRule (xorTermSig n) Unit
  | ⟨0, _⟩ => ⟨xZero n, xNot n (xOne n), fun _ h ↦ (by cases h),
      fun _ h ↦ (by simp at h), xWA_zero n, xWA_not n (xWA_one n)⟩
  | ⟨1, _⟩ => ⟨xNot n (xNot n (xG n)), xG n, fun _ h ↦ (by cases h),
      fun _ _ ↦ (by simp), xWA_not n (xWA_not n (xWA_var n)), xWA_var n⟩
  | ⟨2, _⟩ => ⟨xAnd n (xG n) (xG n), xG n, fun _ h ↦ (by cases h),
      fun _ _ ↦ (by simp), xWA_and n (xWA_var n) (xWA_var n), xWA_var n⟩
  | ⟨3, _⟩ => ⟨xAnd n (xG n) (xNot n (xOne n)), xNot n (xOne n), fun _ h ↦ (by cases h),
      fun _ h ↦ (by simp at h),
      xWA_and n (xWA_var n) (xWA_not n (xWA_one n)), xWA_not n (xWA_one n)⟩
  | ⟨4, _⟩ => ⟨xAnd n (xNot n (xOne n)) (xG n), xNot n (xOne n), fun _ h ↦ (by cases h),
      fun _ h ↦ (by simp at h),
      xWA_and n (xWA_not n (xWA_one n)) (xWA_var n), xWA_not n (xWA_one n)⟩
  | ⟨5, _⟩ => ⟨xAnd n (xG n) (xOne n), xG n, fun _ h ↦ (by cases h),
      fun _ _ ↦ (by simp), xWA_and n (xWA_var n) (xWA_one n), xWA_var n⟩
  | ⟨6, _⟩ => ⟨xAnd n (xOne n) (xG n), xG n, fun _ h ↦ (by cases h),
      fun _ _ ↦ (by simp), xWA_and n (xWA_one n) (xWA_var n), xWA_var n⟩
  | ⟨7, _⟩ => ⟨xAnd n (xG n) (xNot n (xG n)), xNot n (xOne n), fun _ h ↦ (by cases h),
      fun _ h ↦ (by simp at h),
      xWA_and n (xWA_var n) (xWA_not n (xWA_var n)), xWA_not n (xWA_one n)⟩
  | ⟨8, _⟩ => ⟨xAnd n (xNot n (xG n)) (xG n), xNot n (xOne n), fun _ h ↦ (by cases h),
      fun _ h ↦ (by simp at h),
      xWA_and n (xWA_not n (xWA_var n)) (xWA_var n), xWA_not n (xWA_one n)⟩
  | ⟨9, _⟩ => ⟨xXor n (xG n) (xOne n), xNot n (xG n), fun _ h ↦ (by cases h),
      fun _ _ ↦ (by simp),
      xWA_xor n (xWA_var n) (xWA_one n), xWA_not n (xWA_var n)⟩
  | ⟨10, _⟩ => ⟨xXor n (xOne n) (xG n), xNot n (xG n), fun _ h ↦ (by cases h),
      fun _ _ ↦ (by simp),
      xWA_xor n (xWA_one n) (xWA_var n), xWA_not n (xWA_var n)⟩
  | ⟨11, _⟩ => ⟨xXor n (xG n) (xNot n (xOne n)), xG n, fun _ h ↦ (by cases h),
      fun _ _ ↦ (by simp),
      xWA_xor n (xWA_var n) (xWA_not n (xWA_one n)), xWA_var n⟩
  | ⟨12, _⟩ => ⟨xXor n (xNot n (xOne n)) (xG n), xG n, fun _ h ↦ (by cases h),
      fun _ _ ↦ (by simp),
      xWA_xor n (xWA_not n (xWA_one n)) (xWA_var n), xWA_var n⟩
  | ⟨13, _⟩ => ⟨xXor n (xG n) (xG n), xNot n (xOne n), fun _ h ↦ (by cases h),
      fun _ h ↦ (by simp at h),
      xWA_xor n (xWA_var n) (xWA_var n), xWA_not n (xWA_one n)⟩
  | ⟨14, _⟩ => ⟨xXor n (xG n) (xNot n (xG n)), xOne n, fun _ h ↦ (by cases h),
      fun _ h ↦ (by simp at h),
      xWA_xor n (xWA_var n) (xWA_not n (xWA_var n)), xWA_one n⟩
  | ⟨15, _⟩ => ⟨xXor n (xNot n (xG n)) (xG n), xOne n, fun _ h ↦ (by cases h),
      fun _ h ↦ (by simp at h),
      xWA_xor n (xWA_not n (xWA_var n)) (xWA_var n), xWA_one n⟩
  | ⟨_ + 16, h⟩ => absurd h (by omega)

/-- The 16-rule TRS `R_⊕` over `xorTermSig n`. -/
def rxorTRS : TRS (xorTermSig n) Unit := fun r ↦ ∃ i : Fin 16, r = rxorRule n i

end RXorRules

private theorem xor_step_of_rxorStep {n : ℕ} {φ ψ : XorFormula (Fin n)}
    (h : XorFormula.RXorStep φ ψ) :
    TRS.Step (rxorTRS n) (xorToSigTerm φ) (xorToSigTerm ψ) := by
  induction h with
  | @root _ ψ hr =>
    cases hr with
    | normZero =>
      simpa [xorToSigTerm, rxorRule] using
        TRS.Step.root (R := rxorTRS n) (rule := rxorRule n 0) ⟨0, rfl⟩
          (fun _ ↦ .app XorTermOp.one [])
    | normNotNot =>
      simpa [xorToSigTerm, rxorRule] using
        TRS.Step.root (R := rxorTRS n) (rule := rxorRule n 1) ⟨1, rfl⟩ (fun _ ↦ xorToSigTerm ψ)
    | normAndIdem =>
      simpa [xorToSigTerm, rxorRule] using
        TRS.Step.root (R := rxorTRS n) (rule := rxorRule n 2) ⟨2, rfl⟩ (fun _ ↦ xorToSigTerm ψ)
    | fixAndRight g =>
      simpa [xorToSigTerm, rxorRule] using
        TRS.Step.root (R := rxorTRS n) (rule := rxorRule n 3) ⟨3, rfl⟩ (fun _ ↦ xorToSigTerm g)
    | fixAndLeft g =>
      simpa [xorToSigTerm, rxorRule] using
        TRS.Step.root (R := rxorTRS n) (rule := rxorRule n 4) ⟨4, rfl⟩ (fun _ ↦ xorToSigTerm g)
    | passAndRight =>
      simpa [xorToSigTerm, rxorRule] using
        TRS.Step.root (R := rxorTRS n) (rule := rxorRule n 5) ⟨5, rfl⟩ (fun _ ↦ xorToSigTerm ψ)
    | passAndLeft =>
      simpa [xorToSigTerm, rxorRule] using
        TRS.Step.root (R := rxorTRS n) (rule := rxorRule n 6) ⟨6, rfl⟩ (fun _ ↦ xorToSigTerm ψ)
    | tautAndRight g =>
      simpa [xorToSigTerm, rxorRule] using
        TRS.Step.root (R := rxorTRS n) (rule := rxorRule n 7) ⟨7, rfl⟩ (fun _ ↦ xorToSigTerm g)
    | tautAndLeft g =>
      simpa [xorToSigTerm, rxorRule] using
        TRS.Step.root (R := rxorTRS n) (rule := rxorRule n 8) ⟨8, rfl⟩ (fun _ ↦ xorToSigTerm g)
    | xorOneRight g =>
      simpa [xorToSigTerm, rxorRule] using
        TRS.Step.root (R := rxorTRS n) (rule := rxorRule n 9) ⟨9, rfl⟩ (fun _ ↦ xorToSigTerm g)
    | xorOneLeft g =>
      simpa [xorToSigTerm, rxorRule] using
        TRS.Step.root (R := rxorTRS n) (rule := rxorRule n 10) ⟨10, rfl⟩ (fun _ ↦ xorToSigTerm g)
    | xorZeroRight =>
      simpa [xorToSigTerm, rxorRule] using
        TRS.Step.root (R := rxorTRS n) (rule := rxorRule n 11) ⟨11, rfl⟩ (fun _ ↦ xorToSigTerm ψ)
    | xorZeroLeft =>
      simpa [xorToSigTerm, rxorRule] using
        TRS.Step.root (R := rxorTRS n) (rule := rxorRule n 12) ⟨12, rfl⟩ (fun _ ↦ xorToSigTerm ψ)
    | xorSelf g =>
      simpa [xorToSigTerm, rxorRule] using
        TRS.Step.root (R := rxorTRS n) (rule := rxorRule n 13) ⟨13, rfl⟩ (fun _ ↦ xorToSigTerm g)
    | xorNotRight g =>
      simpa [xorToSigTerm, rxorRule] using
        TRS.Step.root (R := rxorTRS n) (rule := rxorRule n 14) ⟨14, rfl⟩ (fun _ ↦ xorToSigTerm g)
    | xorNotLeft g =>
      simpa [xorToSigTerm, rxorRule] using
        TRS.Step.root (R := rxorTRS n) (rule := rxorRule n 15) ⟨15, rfl⟩ (fun _ ↦ xorToSigTerm g)
  | congrNot _ ih => exact TRS.Step.arg XorTermOp.not [] [] ih
  | congrAndLeft ψ _ ih => exact TRS.Step.arg XorTermOp.and [] [xorToSigTerm ψ] ih
  | congrAndRight φ _ ih => exact TRS.Step.arg XorTermOp.and [xorToSigTerm φ] [] ih
  | congrXorLeft ψ _ ih => exact TRS.Step.arg XorTermOp.xor [] [xorToSigTerm ψ] ih
  | congrXorRight φ _ ih => exact TRS.Step.arg XorTermOp.xor [xorToSigTerm φ] [] ih

private theorem xor_rxorStep_of_step {n : ℕ} {t₁ t₂ : SigTerm (xorTermSig n) Empty}
    (h : TRS.Step (rxorTRS n) t₁ t₂) (h₁ : t₁.WellArity) :
    XorFormula.RXorStep (sigTermToXor t₁) (sigTermToXor t₂) := by
  induction h with
  | @root rule hrule τ =>
    rcases hrule with ⟨i, rfl⟩
    fin_cases i
    · simpa [rxorRule, sigTermToXor] using XorFormula.RXorStep.root .normZero
    · simpa [rxorRule, sigTermToXor] using XorFormula.RXorStep.root (.normNotNot _)
    · simpa [rxorRule, sigTermToXor] using XorFormula.RXorStep.root (.normAndIdem _)
    · simpa [rxorRule, sigTermToXor] using XorFormula.RXorStep.root (.fixAndRight _)
    · simpa [rxorRule, sigTermToXor] using XorFormula.RXorStep.root (.fixAndLeft _)
    · simpa [rxorRule, sigTermToXor] using XorFormula.RXorStep.root (.passAndRight _)
    · simpa [rxorRule, sigTermToXor] using XorFormula.RXorStep.root (.passAndLeft _)
    · simpa [rxorRule, sigTermToXor] using XorFormula.RXorStep.root (.tautAndRight _)
    · simpa [rxorRule, sigTermToXor] using XorFormula.RXorStep.root (.tautAndLeft _)
    · simpa [rxorRule, sigTermToXor] using XorFormula.RXorStep.root (.xorOneRight _)
    · simpa [rxorRule, sigTermToXor] using XorFormula.RXorStep.root (.xorOneLeft _)
    · simpa [rxorRule, sigTermToXor] using XorFormula.RXorStep.root (.xorZeroRight _)
    · simpa [rxorRule, sigTermToXor] using XorFormula.RXorStep.root (.xorZeroLeft _)
    · simpa [rxorRule, sigTermToXor] using XorFormula.RXorStep.root (.xorSelf _)
    · simpa [rxorRule, sigTermToXor] using XorFormula.RXorStep.root (.xorNotRight _)
    · simpa [rxorRule, sigTermToXor] using XorFormula.RXorStep.root (.xorNotLeft _)
  | @arg f pre post a a' hsub ih =>
    cases h₁ with
    | app _ _ hlen hall =>
      cases f with
      | var _ | zero | one => simp [xorTermSig] at hlen
      | not =>
        cases pre with
        | nil =>
          cases post with
          | nil => exact .congrNot (ih (hall a (by simp)))
          | cons _ _ => simp [xorTermSig] at hlen
        | cons _ _ => simp [xorTermSig] at hlen
      | and =>
        cases pre with
        | nil =>
          cases post with
          | nil => simp [xorTermSig] at hlen
          | cons b post' =>
            cases post' with
            | nil => exact .congrAndLeft _ (ih (hall a (by simp)))
            | cons _ _ => simp [xorTermSig] at hlen
        | cons b pre' =>
          cases pre' with
          | nil =>
            cases post with
            | nil => exact .congrAndRight _ (ih (hall a (by simp)))
            | cons _ _ => simp [xorTermSig] at hlen
          | cons _ _ => simp [xorTermSig] at hlen
      | xor =>
        cases pre with
        | nil =>
          cases post with
          | nil => simp [xorTermSig] at hlen
          | cons b post' =>
            cases post' with
            | nil => exact .congrXorLeft _ (ih (hall a (by simp)))
            | cons _ _ => simp [xorTermSig] at hlen
        | cons b pre' =>
          cases pre' with
          | nil =>
            cases post with
            | nil => exact .congrXorRight _ (ih (hall a (by simp)))
            | cons _ _ => simp [xorTermSig] at hlen
          | cons _ _ => simp [xorTermSig] at hlen

/-- `TRS.WellArityStep (rxorTRS n)` corresponds 1:1 to `XorFormula.RXorStep`. -/
theorem rxorTRS_wellArityStep_iff {n : ℕ} (t₁ t₂ : TRS.WellArityTerm (xorTermSig n)) :
    TRS.WellArityStep (rxorTRS n) t₁ t₂ ↔
      XorFormula.RXorStep (xorEquivWellArityTerm n t₁) (xorEquivWellArityTerm n t₂) := by
  constructor
  · intro h
    exact xor_rxorStep_of_step ((TRS.wellArityStep_iff _ _ _).mp h) t₁.property
  · intro h
    have h' := xor_step_of_rxorStep h
    simp only [xorEquivWellArityTerm, Equiv.coe_fn_mk,
      xorToSigTerm_sigTermToXor _ t₁.property, xorToSigTerm_sigTermToXor _ t₂.property] at h'
    exact (TRS.wellArityStep_iff _ _ _).mpr h'

/-- `TRS.WellArityStep (rxorTRS n)` is convergent. -/
theorem rxorTRS_wellArity_convergent (n : ℕ) :
    Convergent (TRS.WellArityStep (rxorTRS n)) :=
  TermGraph.convergent_of_equiv (xorEquivWellArityTerm n) rxorTRS_wellArityStep_iff
    XorFormula.rxorStep_convergent

/-- **XOR-basis analog (`01-intro.tex:25-27`, `03-DeMorgan-Simp.tex:31`)**:
The `{∧, ⊕, ¬, 0, 1}` circuit simplification system `CollapseTRS (rxorTRS n)` (proper `R_⊕` term
graph rewriting plus the collapse rule) is **convergent up to hypergraph isomorphism**. -/
theorem xor_system_S_convergent_up_to_iso (n : ℕ) :
    TermGraph.ConvergentUpTo (TermGraph.CollapseTRS (rxorTRS n)) TermGraph.Iso :=
  TermGraph.plump_collapse_convergent_wellArity (rxorTRS_wellArity_convergent n)

end Papers.arxiv_2602_17942
