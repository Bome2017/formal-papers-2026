module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zena M. Ariola, Paul Downen, Hugo Herbelin,
   "Proving and Computing: The Infinite Pigeonhole Principle and Countable Choice",
   arXiv:2603.04006, https://arxiv.org/abs/2603.04006, DOI: https://doi.org/10.4204/EPTCS.441.1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Ackermann
public import Mathlib.Data.Stream.Defs
public import Mathlib.Logic.Relation
public import Papers.arxiv_2603_04006.Pigeonhole
public import Papers.arxiv_2603_04006.Streams

import Mathlib.Data.Stream.Init
import Mathlib.Tactic.Linarith

/-!
# Delimited-Control Operational Semantics for Streams and Corecursion

Formalization of the call-by-value delimited-control (`shift`/`abort`/`push_prompt`, `callcc`)
operational semantics for streams, `coiter`, `corecM`, `corecC`, `countDown1`, `infinite_bool`,
and `infinite_bool_coiter` from Sections 2 (Intermezzo), 3 (Remark 1 & `countDown1`), 4.1
(`Computing`, Figure 1 & OCaml traces), and 5.1 (`A direct proof using coiteration`, Figure 4)
of Zena M. Ariola, Paul Downen, and Hugo Herbelin, *"Proving and Computing: The Infinite
Pigeonhole Principle and Countable Choice"* (`arXiv:2603.04006`).

## Main definitions

- `CtrlExpr`, `CtrlVal`, `CtrlEnv`, `CtrlKont`, `CtrlConfig`: a deterministic call-by-value CEK
  abstract machine with delimited continuations (`callcc` captures the enclosing continuation stack
  up to `CtrlKont.halt`, and applying `CtrlVal.cont k` aborts the current stack and jumps to `k`).
- `ctrlStep`, `CtrlSteps`, `ctrlRun`, `CtrlEval`: single-step transition, reflexive-transitive
  reduction, fuel-bounded evaluator, and evaluation relation.
- `corecCCombinator`, `corecCExpr`: classical corecursion derived directly from `corecM` and
  `callcc` (`main.tex:866-868`).
- `countDown1Expr`, `infiniteBoolExpr`, `infiniteBoolCoiterExpr`: literal encodings of
  `countDown1` (`main.tex:920-925`), Figure 1 (`main.tex:1029-1050`), and Figure 4
  (`main.tex:1366-1382`).

## Main results

- `intermezzo_delayed_avoids_tail` and `intermezzo_eager_forces_tail`: formal proof of the
  Section 2 Intermezzo (`main.tex:552-652`) — delayed-tail `take (z 0) 1` returns `[0]` without
  evaluating the tail (even when the tail diverges or computes `ack 4 4`), whereas eager-tail
  `take (z 0) 1` must evaluate the tail first and diverges on a diverging tail.
- `remark1_corecC_escapes_base`: operational witness for Remark 1 (`main.tex:932-945`), where
  `corecC (fun _ => false) (fun _ ret => ret (const true)) ()` outputs `[false, true]`.
- `countDown1_eval_take`: for every `n, k : ℕ`, `take (countDown1 n) k` evaluates to
  `(countDown n).take k` (`main.tex:920-928`).
- `infiniteBool_test_take3`, `infiniteBool_test_take5`, `infiniteBool_test_take3_take5`: exact
  verification of all three Section 4.1 OCaml traces (`[1, 2, 4]`, `[0, 3, 5, 6, 7]`, and
  `[[0, 3, 5], [0, 3, 5, 6, 7]]`, `main.tex:1167-1186`).
- `infiniteBool_test2_take4` and `infiniteBoolCoiter_test2_take4`: exact verification of the
  Section 5.1 comparison (`[1, 3, 4, 5]` vs. `[3, 4, 5, 6]`, `main.tex:1393-1399`).
-/

public section

namespace Papers.arxiv_2603_04006

/-! ### Call-by-Value Delimited-Control Language and CEK Machine -/

/-- Expressions of the call-by-value functional language with streams, coiteration, minimal
corecursion, and delimited `callcc` (`shift`/`abort`/`push_prompt`). -/
inductive CtrlExpr : Type where
  /-- De Bruijn variable. -/
  | var (idx : ℕ)
  /-- Natural number literal. -/
  | nat (n : ℕ)
  /-- Boolean literal. -/
  | bool (b : Bool)
  /-- Unit literal. -/
  | unit
  /-- Pure input Boolean stream literal (`Stream' Bool`). -/
  | bstream (bs : Stream' Bool)
  /-- Successor on `ℕ`. -/
  | succ (e : CtrlExpr)
  /-- Predecessor on `ℕ`. -/
  | pred (e : CtrlExpr)
  /-- Ackermann function `ack e₁ e₂` (`Mathlib.Computability.Ackermann`). -/
  | ack (e₁ e₂ : CtrlExpr)
  /-- Zero test `n == 0`. -/
  | isZero (e : CtrlExpr)
  /-- Boolean equality test `b₁ == b₂`. -/
  | boolEq (e₁ e₂ : CtrlExpr)
  /-- Conditional expression. -/
  | ifThenElse (c t f : CtrlExpr)
  /-- Pair constructor. -/
  | pair (e₁ e₂ : CtrlExpr)
  /-- First projection. -/
  | fst (e : CtrlExpr)
  /-- Second projection. -/
  | snd (e : CtrlExpr)
  /-- Empty list. -/
  | nil
  /-- List cons. -/
  | cons (e₁ e₂ : CtrlExpr)
  /-- Left sum injection. -/
  | inl (e : CtrlExpr)
  /-- Right sum injection. -/
  | inr (e : CtrlExpr)
  /-- Sum elimination binding the payload as `var 0` in `eL` or `eR`. -/
  | caseSum (e eL eR : CtrlExpr)
  /-- Head of an input `Stream' Bool`. -/
  | bsHead (e : CtrlExpr)
  /-- Tail of an input `Stream' Bool`. -/
  | bsTail (e : CtrlExpr)
  /-- Delayed-tail stream `{ head := eval eHd; tail := fun () => eTl }` (`main.tex:608`). -/
  | mkDelayed (eHd eTl : CtrlExpr)
  /-- Eager-tail stream `{ head := eval eHd; tail := eval eTl }` (`main.tex:506, 591`). -/
  | mkEager (eHd eTl : CtrlExpr)
  /-- Call-by-value λ-abstraction. -/
  | lam (body : CtrlExpr)
  /-- Call-by-value function or continuation application (`throw k v = app k v`). -/
  | app (e₁ e₂ : CtrlExpr)
  /-- Call-by-value `let` binding. -/
  | letIn (e₁ e₂ : CtrlExpr)
  /-- Delimited `callcc`: captures current continuation stack as `var 0` and evaluates `body`. -/
  | callcc (body : CtrlExpr)
  /-- Delayed-tail stream coiteration `coiter eBase eNext eInit`. -/
  | coiter (eBase eNext eInit : CtrlExpr)
  /-- Delayed-tail minimal corecursion `corecM eBase eNext eInit`. -/
  | corecM (eBase eNext eInit : CtrlExpr)
  /-- Strict finite prefix observation `take eStream eCount` (`main.tex:629-634`). -/
  | take (eStream eCount : CtrlExpr)

mutual
  /-- Runtime values of the delimited-control CEK machine. -/
  inductive CtrlVal : Type where
    /-- Natural number value. -/
    | nat (n : ℕ)
    /-- Boolean value. -/
    | bool (b : Bool)
    /-- Unit value. -/
    | unit
    /-- Pair value. -/
    | pair (fst snd : CtrlVal)
    /-- Empty list value. -/
    | nil
    /-- Cons list value. -/
    | cons (hd tl : CtrlVal)
    /-- Left sum value. -/
    | inl (v : CtrlVal)
    /-- Right sum value. -/
    | inr (v : CtrlVal)
    /-- Input Boolean stream value. -/
    | bstream (bs : Stream' Bool)
    /-- Delayed-tail output stream value `{ head := hd; tail := thunk (env, tl) }`. -/
    | stream (hd : CtrlVal) (env : CtrlEnv) (tl : CtrlExpr)
    /-- Eager-tail output stream value. -/
    | eagerStream (hd tl : CtrlVal)
    /-- Function closure. -/
    | clos (env : CtrlEnv) (body : CtrlExpr)
    /-- First-class delimited continuation captured by `callcc`. -/
    | cont (k : CtrlKont)

  /-- Value environment for De Bruijn variables. -/
  inductive CtrlEnv : Type where
    /-- Empty environment. -/
    | empty
    /-- Environment extended with a value at index `0`. -/
    | extend (v : CtrlVal) (rest : CtrlEnv)

  /-- Delimited evaluation context (continuation stack up to `halt`). -/
  inductive CtrlKont : Type where
    /-- Delimiting prompt (top-level return). -/
    | halt
    /-- Waiting for operand of `succ`. -/
    | succ (k : CtrlKont)
    /-- Waiting for operand of `pred`. -/
    | pred (k : CtrlKont)
    /-- Waiting for first argument of `ack`. -/
    | ackArg1 (env : CtrlEnv) (e₂ : CtrlExpr) (k : CtrlKont)
    /-- Waiting for second argument of `ack`. -/
    | ackArg2 (m : ℕ) (k : CtrlKont)
    /-- Waiting for operand of `isZero`. -/
    | isZero (k : CtrlKont)
    /-- Waiting for first argument of `boolEq`. -/
    | boolEqArg1 (env : CtrlEnv) (e₂ : CtrlExpr) (k : CtrlKont)
    /-- Waiting for second argument of `boolEq`. -/
    | boolEqArg2 (b₁ : Bool) (k : CtrlKont)
    /-- Waiting for condition of `ifThenElse`. -/
    | ifBranch (env : CtrlEnv) (t f : CtrlExpr) (k : CtrlKont)
    /-- Waiting for first component of `pair`. -/
    | pairArg1 (env : CtrlEnv) (e₂ : CtrlExpr) (k : CtrlKont)
    /-- Waiting for second component of `pair`. -/
    | pairArg2 (v₁ : CtrlVal) (k : CtrlKont)
    /-- Waiting for operand of `fst`. -/
    | fst (k : CtrlKont)
    /-- Waiting for operand of `snd`. -/
    | snd (k : CtrlKont)
    /-- Waiting for head of `cons`. -/
    | consArg1 (env : CtrlEnv) (e₂ : CtrlExpr) (k : CtrlKont)
    /-- Waiting for tail of `cons`. -/
    | consArg2 (v₁ : CtrlVal) (k : CtrlKont)
    /-- Waiting for payload of `inl`. -/
    | inl (k : CtrlKont)
    /-- Waiting for payload of `inr`. -/
    | inr (k : CtrlKont)
    /-- Waiting for scrutinee of `caseSum`. -/
    | caseSum (env : CtrlEnv) (eL eR : CtrlExpr) (k : CtrlKont)
    /-- Waiting for operand of `bsHead`. -/
    | bsHead (k : CtrlKont)
    /-- Waiting for operand of `bsTail`. -/
    | bsTail (k : CtrlKont)
    /-- Waiting for head of `mkDelayed`. -/
    | mkDelayedHead (env : CtrlEnv) (eTl : CtrlExpr) (k : CtrlKont)
    /-- Waiting for head of `mkEager`. -/
    | mkEagerHead (env : CtrlEnv) (eTl : CtrlExpr) (k : CtrlKont)
    /-- Waiting for tail of `mkEager`. -/
    | mkEagerTail (vHd : CtrlVal) (k : CtrlKont)
    /-- Waiting for function of `app`. -/
    | appFun (env : CtrlEnv) (e₂ : CtrlExpr) (k : CtrlKont)
    /-- Waiting for argument of `app`. -/
    | appArg (vFun : CtrlVal) (k : CtrlKont)
    /-- Waiting for bound expression of `letIn`. -/
    | letBody (env : CtrlEnv) (e₂ : CtrlExpr) (k : CtrlKont)
    /-- Waiting for `base` of `coiter`. -/
    | coiterBase (env : CtrlEnv) (eNext eInit : CtrlExpr) (k : CtrlKont)
    /-- Waiting for `next` of `coiter`. -/
    | coiterNext (env : CtrlEnv) (vBase : CtrlVal) (eInit : CtrlExpr) (k : CtrlKont)
    /-- Waiting for initial/updated state of `coiter`. -/
    | coiterInit (vBase vNext : CtrlVal) (k : CtrlKont)
    /-- Waiting for `base s` when constructing a `coiter` stream node. -/
    | coiterHead (vBase vNext vInit : CtrlVal) (k : CtrlKont)
    /-- Waiting for `base` of `corecM`. -/
    | corecMBase (env : CtrlEnv) (eNext eInit : CtrlExpr) (k : CtrlKont)
    /-- Waiting for `next` of `corecM`. -/
    | corecMNext (env : CtrlEnv) (vBase : CtrlVal) (eInit : CtrlExpr) (k : CtrlKont)
    /-- Waiting for initial/updated state of `corecM`. -/
    | corecMInit (vBase vNext : CtrlVal) (k : CtrlKont)
    /-- Waiting for `base s` when constructing a `corecM` stream node. -/
    | corecMHead (vBase vNext vInit : CtrlVal) (k : CtrlKont)
    /-- Waiting for stream argument of `take`. -/
    | takeStream (env : CtrlEnv) (eCount : CtrlExpr) (k : CtrlKont)
    /-- Waiting for count argument of `take`. -/
    | takeCount (vStream : CtrlVal) (k : CtrlKont)
    /-- Waiting for the forced tail stream to continue `take · n`. -/
    | takeRest (n : ℕ) (k : CtrlKont)
end

/-- Environment lookup by De Bruijn index. -/
@[expose]
def CtrlEnv.lookup : CtrlEnv → ℕ → Option CtrlVal
  | .empty, _ => none
  | .extend v _, 0 => some v
  | .extend _ rest, n + 1 => rest.lookup n

/-- CEK machine configurations: either evaluating an expression or returning a value. -/
inductive CtrlConfig : Type where
  /-- Evaluate `e` in environment `env` with continuation `k`. -/
  | eval (e : CtrlExpr) (env : CtrlEnv) (k : CtrlKont)
  /-- Return value `v` to continuation `k`. -/
  | ret (v : CtrlVal) (k : CtrlKont)

/-- Delayed tail expression stored inside a `coiter` stream node, with environment
`[vInit, vNext, vBase]`: evaluates `coiter vBase vNext (vNext vInit)`. -/
@[expose]
def coiterTailExpr : CtrlExpr :=
  .coiter (.var 2) (.var 1) (.app (.var 1) (.var 0))

/-- Delayed tail expression stored inside a `corecM` stream node, with environment
`[vInit, vNext, vBase]`: evaluates `match vNext vInit with | inl s₀ => s₀ | inr x => corecM ...`. -/
@[expose]
def corecMTailExpr : CtrlExpr :=
  .caseSum (.app (.var 1) (.var 0)) (.var 0) (.corecM (.var 3) (.var 2) (.var 0))

/-- Helper for applying a closure or a captured delimited continuation (`throw`) to an argument. -/
@[expose]
def ctrlApply (vFun vArg : CtrlVal) (k : CtrlKont) : Option CtrlConfig :=
  match vFun with
  | .clos env body => some (.eval body (.extend vArg env) k)
  | .cont k' => some (.ret vArg k')
  | _ => none

/-- Helper for taking `n` elements from a stream value (`main.tex:629-634`): `n = 0` yields `[]`,
`n = 1` returns `[hd]` without forcing the tail, and `n = m + 2` forces the tail thunk. -/
@[expose]
def ctrlTakeVal (vStream : CtrlVal) (n : ℕ) (k : CtrlKont) : Option CtrlConfig :=
  match n, vStream with
  | 0, _ => some (.ret .nil k)
  | 1, .stream hd _ _ => some (.ret (.cons hd .nil) k)
  | 1, .eagerStream hd _ => some (.ret (.cons hd .nil) k)
  | m + 2, .stream hd env tl =>
    some (.eval tl env (.takeRest (m + 1) (.consArg2 hd k)))
  | m + 2, .eagerStream hd tl =>
    some (.ret tl (.takeRest (m + 1) (.consArg2 hd k)))
  | _, _ => none

/-- Single deterministic small-step transition of the delimited-control CEK machine. -/
@[expose]
def ctrlStep : CtrlConfig → Option CtrlConfig
  | .eval (.var idx) env k =>
    match env.lookup idx with
    | some v => some (.ret v k)
    | none => none
  | .eval (.nat n) _ k => some (.ret (.nat n) k)
  | .eval (.bool b) _ k => some (.ret (.bool b) k)
  | .eval .unit _ k => some (.ret .unit k)
  | .eval (.bstream bs) _ k => some (.ret (.bstream bs) k)
  | .eval (.succ e) env k => some (.eval e env (.succ k))
  | .eval (.pred e) env k => some (.eval e env (.pred k))
  | .eval (.ack e₁ e₂) env k => some (.eval e₁ env (.ackArg1 env e₂ k))
  | .eval (.isZero e) env k => some (.eval e env (.isZero k))
  | .eval (.boolEq e₁ e₂) env k => some (.eval e₁ env (.boolEqArg1 env e₂ k))
  | .eval (.ifThenElse c t f) env k => some (.eval c env (.ifBranch env t f k))
  | .eval (.pair e₁ e₂) env k => some (.eval e₁ env (.pairArg1 env e₂ k))
  | .eval (.fst e) env k => some (.eval e env (.fst k))
  | .eval (.snd e) env k => some (.eval e env (.snd k))
  | .eval .nil _ k => some (.ret .nil k)
  | .eval (.cons e₁ e₂) env k => some (.eval e₁ env (.consArg1 env e₂ k))
  | .eval (.inl e) env k => some (.eval e env (.inl k))
  | .eval (.inr e) env k => some (.eval e env (.inr k))
  | .eval (.caseSum e eL eR) env k => some (.eval e env (.caseSum env eL eR k))
  | .eval (.bsHead e) env k => some (.eval e env (.bsHead k))
  | .eval (.bsTail e) env k => some (.eval e env (.bsTail k))
  | .eval (.mkDelayed eHd eTl) env k => some (.eval eHd env (.mkDelayedHead env eTl k))
  | .eval (.mkEager eHd eTl) env k => some (.eval eHd env (.mkEagerHead env eTl k))
  | .eval (.lam body) env k => some (.ret (.clos env body) k)
  | .eval (.app e₁ e₂) env k => some (.eval e₁ env (.appFun env e₂ k))
  | .eval (.letIn e₁ e₂) env k => some (.eval e₁ env (.letBody env e₂ k))
  | .eval (.callcc body) env k => some (.eval body (.extend (.cont k) env) k)
  | .eval (.coiter eBase eNext eInit) env k =>
    some (.eval eBase env (.coiterBase env eNext eInit k))
  | .eval (.corecM eBase eNext eInit) env k =>
    some (.eval eBase env (.corecMBase env eNext eInit k))
  | .eval (.take eStream eCount) env k => some (.eval eStream env (.takeStream env eCount k))
  | .ret _ .halt => none
  | .ret (.nat n) (.succ k) => some (.ret (.nat (n + 1)) k)
  | .ret (.nat n) (.pred k) => some (.ret (.nat (n - 1)) k)
  | .ret (.nat m) (.ackArg1 env e₂ k) => some (.eval e₂ env (.ackArg2 m k))
  | .ret (.nat n) (.ackArg2 m k) => some (.ret (.nat (ack m n)) k)
  | .ret (.nat n) (.isZero k) => some (.ret (.bool (n == 0)) k)
  | .ret (.bool b₁) (.boolEqArg1 env e₂ k) => some (.eval e₂ env (.boolEqArg2 b₁ k))
  | .ret (.bool b₂) (.boolEqArg2 b₁ k) => some (.ret (.bool (b₁ == b₂)) k)
  | .ret (.bool true) (.ifBranch env t _ k) => some (.eval t env k)
  | .ret (.bool false) (.ifBranch env _ f k) => some (.eval f env k)
  | .ret v₁ (.pairArg1 env e₂ k) => some (.eval e₂ env (.pairArg2 v₁ k))
  | .ret v₂ (.pairArg2 v₁ k) => some (.ret (.pair v₁ v₂) k)
  | .ret (.pair v₁ _) (.fst k) => some (.ret v₁ k)
  | .ret (.pair _ v₂) (.snd k) => some (.ret v₂ k)
  | .ret v₁ (.consArg1 env e₂ k) => some (.eval e₂ env (.consArg2 v₁ k))
  | .ret v₂ (.consArg2 v₁ k) => some (.ret (.cons v₁ v₂) k)
  | .ret v (.inl k) => some (.ret (.inl v) k)
  | .ret v (.inr k) => some (.ret (.inr v) k)
  | .ret (.inl v) (.caseSum env eL _ k) => some (.eval eL (.extend v env) k)
  | .ret (.inr v) (.caseSum env _ eR k) => some (.eval eR (.extend v env) k)
  | .ret (.bstream bs) (.bsHead k) => some (.ret (.bool bs.head) k)
  | .ret (.bstream bs) (.bsTail k) => some (.ret (.bstream bs.tail) k)
  | .ret vHd (.mkDelayedHead env eTl k) => some (.ret (.stream vHd env eTl) k)
  | .ret vHd (.mkEagerHead env eTl k) => some (.eval eTl env (.mkEagerTail vHd k))
  | .ret vTl (.mkEagerTail vHd k) => some (.ret (.eagerStream vHd vTl) k)
  | .ret vFun (.appFun env e₂ k) => some (.eval e₂ env (.appArg vFun k))
  | .ret vArg (.appArg vFun k) => ctrlApply vFun vArg k
  | .ret v₁ (.letBody env e₂ k) => some (.eval e₂ (.extend v₁ env) k)
  | .ret vBase (.coiterBase env eNext eInit k) =>
    some (.eval eNext env (.coiterNext env vBase eInit k))
  | .ret vNext (.coiterNext env vBase eInit k) =>
    some (.eval eInit env (.coiterInit vBase vNext k))
  | .ret vInit (.coiterInit vBase vNext k) =>
    ctrlApply vBase vInit (.coiterHead vBase vNext vInit k)
  | .ret vHd (.coiterHead vBase vNext vInit k) =>
    some (.ret (.stream vHd (.extend vInit (.extend vNext (.extend vBase .empty)))
      coiterTailExpr) k)
  | .ret vBase (.corecMBase env eNext eInit k) =>
    some (.eval eNext env (.corecMNext env vBase eInit k))
  | .ret vNext (.corecMNext env vBase eInit k) =>
    some (.eval eInit env (.corecMInit vBase vNext k))
  | .ret vInit (.corecMInit vBase vNext k) =>
    ctrlApply vBase vInit (.corecMHead vBase vNext vInit k)
  | .ret vHd (.corecMHead vBase vNext vInit k) =>
    some (.ret (.stream vHd (.extend vInit (.extend vNext (.extend vBase .empty)))
      corecMTailExpr) k)
  | .ret vStream (.takeStream env eCount k) =>
    some (.eval eCount env (.takeCount vStream k))
  | .ret (.nat n) (.takeCount vStream k) => ctrlTakeVal vStream n k
  | .ret vStream (.takeRest n k) => ctrlTakeVal vStream n k
  | .ret _ _ => none

/-- Evaluating a de Bruijn variable that resolves to `v` in `env` returns `v` to `k`. -/
theorem ctrlStep_eval_var {n : ℕ} {env : CtrlEnv} {v : CtrlVal} {k : CtrlKont}
    (h : env.lookup n = some v) :
    ctrlStep (.eval (.var n) env k) = some (.ret v k) := by
  simp [ctrlStep, h]

/-- Reflexive-transitive closure of `ctrlStep`. -/
abbrev CtrlSteps : CtrlConfig → CtrlConfig → Prop :=
  Relation.ReflTransGen fun c₁ c₂ ↦ ctrlStep c₁ = some c₂

/-- Advance the CEK machine by at most `fuel` steps, returning the reached configuration. -/
@[expose]
def ctrlAdvance : ℕ → CtrlConfig → CtrlConfig
  | 0, cfg => cfg
  | fuel + 1, cfg =>
    match ctrlStep cfg with
    | some cfg' => ctrlAdvance fuel cfg'
    | none => cfg

/-- Advance the CEK machine by `blocks` strict chunks of `chunk` steps each, keeping kernel
recursion depth bounded by `chunk + blocks`. -/
@[expose]
def ctrlAdvanceBlocks : ℕ → ℕ → CtrlConfig → CtrlConfig
  | 0, _, cfg => cfg
  | blocks + 1, chunk, cfg =>
    match ctrlAdvance chunk cfg with
    | .ret v .halt => .ret v .halt
    | cfg' => ctrlAdvanceBlocks blocks chunk cfg'

/-- Evaluation relation: `CtrlEval e v` means `e` reduces under the delimiting prompt `halt`
to value `v` in finitely many steps. -/
def CtrlEval (e : CtrlExpr) (v : CtrlVal) : Prop :=
  CtrlSteps (.eval e .empty .halt) (.ret v .halt)

/-- Introduce `CtrlEval e v` from a `CtrlSteps` derivation. -/
theorem ctrlEval_of_steps {e : CtrlExpr} {v : CtrlVal}
    (h : CtrlSteps (.eval e .empty .halt) (.ret v .halt)) : CtrlEval e v :=
  h

/-- Soundness of `ctrlAdvance` with respect to `CtrlSteps`. -/
theorem ctrlSteps_ctrlAdvance :
    ∀ (fuel : ℕ) (cfg : CtrlConfig), CtrlSteps cfg (ctrlAdvance fuel cfg)
  | 0, _ => Relation.ReflTransGen.refl
  | fuel + 1, cfg => by
    unfold ctrlAdvance
    cases hstep : ctrlStep cfg with
    | none => exact Relation.ReflTransGen.refl
    | some cfg' => exact Relation.ReflTransGen.head hstep (ctrlSteps_ctrlAdvance fuel cfg')

/-- Soundness of `ctrlAdvanceBlocks` with respect to `CtrlSteps`. -/
theorem ctrlSteps_ctrlAdvanceBlocks :
    ∀ (blocks chunk : ℕ) (cfg : CtrlConfig), CtrlSteps cfg (ctrlAdvanceBlocks blocks chunk cfg)
  | 0, _, _ => Relation.ReflTransGen.refl
  | blocks + 1, chunk, cfg => by
    unfold ctrlAdvanceBlocks
    have h1 := ctrlSteps_ctrlAdvance chunk cfg
    cases h : ctrlAdvance chunk cfg with
    | eval e env k =>
      dsimp only
      exact (h ▸ h1).trans (ctrlSteps_ctrlAdvanceBlocks blocks chunk (.eval e env k))
    | ret v k =>
      cases k with
      | halt =>
        dsimp only
        exact h ▸ h1
      | _ =>
        dsimp only
        exact (h ▸ h1).trans (ctrlSteps_ctrlAdvanceBlocks blocks chunk (.ret v _))

/-- Helper to deduce `CtrlEval e v` from a chunked `ctrlAdvanceBlocks` witness. -/
theorem ctrlEval_of_blocks {e : CtrlExpr} {v : CtrlVal} (blocks chunk : ℕ)
    (h : ctrlAdvanceBlocks blocks chunk (.eval e .empty .halt) = .ret v .halt) :
    CtrlEval e v := by
  change CtrlSteps (.eval e .empty .halt) (.ret v .halt)
  rw [← h]
  exact ctrlSteps_ctrlAdvanceBlocks blocks chunk (.eval e .empty .halt)

/-- Determinism of `CtrlEval`: an expression evaluates to at most one value. -/
theorem ctrlEval_unique {e : CtrlExpr} {v₁ v₂ : CtrlVal}
    (h₁ : CtrlEval e v₁) (h₂ : CtrlEval e v₂) : v₁ = v₂ := by
  have hdet : ∀ {c c₁ c₂ : CtrlConfig},
      CtrlSteps c c₁ → CtrlSteps c c₂ → ctrlStep c₁ = none → ctrlStep c₂ = none → c₁ = c₂ := by
    intro c c₁ c₂ hs₁ hs₂ hn₁ hn₂
    induction hs₁ using Relation.ReflTransGen.head_induction_on with
    | refl =>
      cases hs₂ using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hstep _ =>
        rw [hn₁] at hstep
        cases hstep
    | head hstep _ ih =>
      cases hs₂ using Relation.ReflTransGen.head_induction_on with
      | refl =>
        rw [hn₂] at hstep
        cases hstep
      | head hstep' hs₂' =>
        have heq := Option.some.inj (hstep.symm.trans hstep')
        exact ih (heq ▸ hs₂')
  have heq := hdet h₁ h₂ rfl rfl
  injection heq

/-- Encoding of a `List ℕ` as a `CtrlVal`. -/
@[expose]
def valOfNatList : List ℕ → CtrlVal
  | [] => .nil
  | n :: ns => .cons (.nat n) (valOfNatList ns)

/-- Encoding of a `List Bool` as a `CtrlVal`. -/
@[expose]
def valOfBoolList : List Bool → CtrlVal
  | [] => .nil
  | b :: bs => .cons (.bool b) (valOfBoolList bs)

/-- Encoding of a `List (List ℕ)` as a `CtrlVal`. -/
@[expose]
def valOfNatListList : List (List ℕ) → CtrlVal
  | [] => .nil
  | l :: ls => .cons (valOfNatList l) (valOfNatListList ls)

/-! ### Derived Classical Corecursor `corecC` (Section 3, `main.tex:866-868`) -/

/-- Closed combinator deriving classical corecursion `corecC` from minimal corecursion `corecM`
and `callcc` (`main.tex:866-868`):
`fun base next init => corecM base (fun s => callcc (fun disjret =>
  inr (next s (fun ret => disjret (inl ret))))) init`. -/
@[expose]
def corecCCombinator : CtrlExpr :=
  .lam <|
  .lam <|
  .lam <|
    .corecM (.var 2)
      (.lam <|
        .callcc <|
          .inr (.app (.app (.var 3) (.var 1))
            (.lam <| .app (.var 1) (.inl (.var 0)))))
      (.var 0)

/-- Classical corecursion expression `corecC eBase eNext eInit` derived from `corecM` and
`callcc` (`main.tex:866-868`). -/
@[expose]
def corecCExpr (eBase eNext eInit : CtrlExpr) : CtrlExpr :=
  .app (.app (.app corecCCombinator eBase) eNext) eInit

/-! ### Section 2 Intermezzo: Eager vs. Delayed Stream Tails (`main.tex:552-652`) -/

/-- Self-application diverging term `Ω = (λx. x x)(λx. x x)`, modeling a non-terminating or
prohibitively expensive tail computation such as `ack 4 4` in the Intermezzo. -/
@[expose]
def omegaExpr : CtrlExpr :=
  .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0)))

/-- **Intermezzo (delayed-tail avoidance, `main.tex:608-639`)**: for *any* tail expression `eTail`
(including `ack 4 4` or the diverging term `omegaExpr`), `take (mkDelayed 0 eTail) 1` evaluates
directly to `[0]` without ever evaluating `eTail`. -/
theorem intermezzo_delayed_avoids_tail (eTail : CtrlExpr) :
    CtrlEval (.take (.mkDelayed (.nat 0) eTail) (.nat 1)) (valOfNatList [0]) := by
  exact ctrlEval_of_blocks 1 20 rfl

/-- **Intermezzo (eager-tail forcing, `main.tex:570-602`)**: in call-by-value semantics,
evaluating `take (mkEager 0 eTail) 1` enters `eTail` before `take` can observe the head, and
in particular `take (mkEager 0 omegaExpr) 1` never terminates (diverges). -/
theorem intermezzo_eager_forces_tail :
    (∀ eTail : CtrlExpr,
      CtrlSteps (.eval (.take (.mkEager (.nat 0) eTail) (.nat 1)) .empty .halt)
        (.eval eTail .empty (.mkEagerTail (.nat 0)
          (.takeStream .empty (.nat 1) .halt)))) ∧
    (∀ v : CtrlVal, ¬ CtrlEval (.take (.mkEager (.nat 0) omegaExpr) (.nat 1)) v) := by
  constructor
  · intro eTail
    refine Relation.ReflTransGen.head rfl ?_
    refine Relation.ReflTransGen.head rfl ?_
    refine Relation.ReflTransGen.head rfl ?_
    refine Relation.ReflTransGen.head rfl ?_
    exact Relation.ReflTransGen.refl
  · intro v heval
    let k₀ : CtrlKont := .mkEagerTail (.nat 0) (.takeStream .empty (.nat 1) .halt)
    let ωClos : CtrlVal := .clos .empty (.app (.var 0) (.var 0))
    have hinv : ∀ cfg : CtrlConfig,
        cfg ∈ ({
          CtrlConfig.eval (.take (.mkEager (.nat 0) omegaExpr) (.nat 1)) .empty .halt,
          .eval (.mkEager (.nat 0) omegaExpr) .empty (.takeStream .empty (.nat 1) .halt),
          .eval (.nat 0) .empty (.mkEagerHead .empty omegaExpr (.takeStream .empty (.nat 1) .halt)),
          .ret (.nat 0) (.mkEagerHead .empty omegaExpr (.takeStream .empty (.nat 1) .halt)),
          .eval omegaExpr .empty k₀,
          .eval (.lam (.app (.var 0) (.var 0))) .empty
            (.appFun .empty (.lam (.app (.var 0) (.var 0))) k₀),
          .ret ωClos (.appFun .empty (.lam (.app (.var 0) (.var 0))) k₀),
          .eval (.lam (.app (.var 0) (.var 0))) .empty (.appArg ωClos k₀),
          .ret ωClos (.appArg ωClos k₀),
          .eval (.app (.var 0) (.var 0)) (.extend ωClos .empty) k₀,
          .eval (.var 0) (.extend ωClos .empty) (.appFun (.extend ωClos .empty) (.var 0) k₀),
          .ret ωClos (.appFun (.extend ωClos .empty) (.var 0) k₀),
          .eval (.var 0) (.extend ωClos .empty) (.appArg ωClos k₀)
        } : Set CtrlConfig) →
        ∀ cfg', ctrlStep cfg = some cfg' →
        cfg' ∈ ({
          CtrlConfig.eval (.take (.mkEager (.nat 0) omegaExpr) (.nat 1)) .empty .halt,
          .eval (.mkEager (.nat 0) omegaExpr) .empty (.takeStream .empty (.nat 1) .halt),
          .eval (.nat 0) .empty (.mkEagerHead .empty omegaExpr (.takeStream .empty (.nat 1) .halt)),
          .ret (.nat 0) (.mkEagerHead .empty omegaExpr (.takeStream .empty (.nat 1) .halt)),
          .eval omegaExpr .empty k₀,
          .eval (.lam (.app (.var 0) (.var 0))) .empty
            (.appFun .empty (.lam (.app (.var 0) (.var 0))) k₀),
          .ret ωClos (.appFun .empty (.lam (.app (.var 0) (.var 0))) k₀),
          .eval (.lam (.app (.var 0) (.var 0))) .empty (.appArg ωClos k₀),
          .ret ωClos (.appArg ωClos k₀),
          .eval (.app (.var 0) (.var 0)) (.extend ωClos .empty) k₀,
          .eval (.var 0) (.extend ωClos .empty) (.appFun (.extend ωClos .empty) (.var 0) k₀),
          .ret ωClos (.appFun (.extend ωClos .empty) (.var 0) k₀),
          .eval (.var 0) (.extend ωClos .empty) (.appArg ωClos k₀)
        } : Set CtrlConfig) := by
      intro cfg hmem cfg' hstep
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        simp only [ctrlStep, ctrlApply, CtrlEnv.lookup, omegaExpr, ωClos,
          Option.some.injEq] at hstep
        subst hstep
        simp [ωClos, k₀, omegaExpr]
    have hreach : ∀ {c₁ c₂}, CtrlSteps c₁ c₂ →
        c₁ ∈ ({
          CtrlConfig.eval (.take (.mkEager (.nat 0) omegaExpr) (.nat 1)) .empty .halt,
          .eval (.mkEager (.nat 0) omegaExpr) .empty (.takeStream .empty (.nat 1) .halt),
          .eval (.nat 0) .empty (.mkEagerHead .empty omegaExpr (.takeStream .empty (.nat 1) .halt)),
          .ret (.nat 0) (.mkEagerHead .empty omegaExpr (.takeStream .empty (.nat 1) .halt)),
          .eval omegaExpr .empty k₀,
          .eval (.lam (.app (.var 0) (.var 0))) .empty
            (.appFun .empty (.lam (.app (.var 0) (.var 0))) k₀),
          .ret ωClos (.appFun .empty (.lam (.app (.var 0) (.var 0))) k₀),
          .eval (.lam (.app (.var 0) (.var 0))) .empty (.appArg ωClos k₀),
          .ret ωClos (.appArg ωClos k₀),
          .eval (.app (.var 0) (.var 0)) (.extend ωClos .empty) k₀,
          .eval (.var 0) (.extend ωClos .empty) (.appFun (.extend ωClos .empty) (.var 0) k₀),
          .ret ωClos (.appFun (.extend ωClos .empty) (.var 0) k₀),
          .eval (.var 0) (.extend ωClos .empty) (.appArg ωClos k₀)
        } : Set CtrlConfig) →
        c₂ ∈ ({
          CtrlConfig.eval (.take (.mkEager (.nat 0) omegaExpr) (.nat 1)) .empty .halt,
          .eval (.mkEager (.nat 0) omegaExpr) .empty (.takeStream .empty (.nat 1) .halt),
          .eval (.nat 0) .empty (.mkEagerHead .empty omegaExpr (.takeStream .empty (.nat 1) .halt)),
          .ret (.nat 0) (.mkEagerHead .empty omegaExpr (.takeStream .empty (.nat 1) .halt)),
          .eval omegaExpr .empty k₀,
          .eval (.lam (.app (.var 0) (.var 0))) .empty
            (.appFun .empty (.lam (.app (.var 0) (.var 0))) k₀),
          .ret ωClos (.appFun .empty (.lam (.app (.var 0) (.var 0))) k₀),
          .eval (.lam (.app (.var 0) (.var 0))) .empty (.appArg ωClos k₀),
          .ret ωClos (.appArg ωClos k₀),
          .eval (.app (.var 0) (.var 0)) (.extend ωClos .empty) k₀,
          .eval (.var 0) (.extend ωClos .empty) (.appFun (.extend ωClos .empty) (.var 0) k₀),
          .ret ωClos (.appFun (.extend ωClos .empty) (.var 0) k₀),
          .eval (.var 0) (.extend ωClos .empty) (.appArg ωClos k₀)
        } : Set CtrlConfig) := by
      intro c₁ c₂ hs hm
      induction hs using Relation.ReflTransGen.head_induction_on with
      | refl => exact hm
      | head hst _ ih => exact ih (hinv _ hm _ hst)
    have hfin := hreach heval (by simp)
    rcases hfin with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      simp [k₀] at h

/-! ### Section 3: Remark 1 & Operational `countDown1` (`main.tex:920-945`) -/

/-- Constant `zeroes` stream expression (`main.tex:739`). -/
@[expose]
def zeroesExpr : CtrlExpr :=
  .coiter (.lam (.var 0)) (.lam (.var 0)) (.nat 0)

/-- Constant `true` stream expression (`main.tex:973`). -/
@[expose]
def alwaysTrueExpr : CtrlExpr :=
  .coiter (.lam (.var 0)) (.lam (.var 0)) (.bool true)

/-- **Remark 1 (operational witness, `main.tex:932-945`)**: in the delimited-control CEK machine,
`corecC (fun _ => false) (fun _ ret => ret alwaysTrue) ()` invokes the tail caller continuation
`ret` directly with `alwaysTrue`, emitting `[false, true]` — escaping the range `{false}` of
`base`. -/
theorem remark1_corecC_escapes_base :
    CtrlEval
      (.take (corecCExpr (.lam (.bool false))
        (.lam (.lam (.app (.var 0) alwaysTrueExpr))) .unit) (.nat 2))
      (valOfBoolList [false, true]) :=
  ctrlEval_of_blocks 1 100 rfl

/-- `countDown1` via `corecC` (`main.tex:920-925`). -/
@[expose]
def countDown1Expr (n : ℕ) : CtrlExpr :=
  corecCExpr
    (.lam (.var 0))
    (.lam (.lam (.ifThenElse (.isZero (.var 1)) (.app (.var 0) zeroesExpr) (.pred (.var 1)))))
    (.nat n)

/-- Concrete operational verification of `countDown1`: `take (countDown1 3) 6 = [3, 2, 1, 0, 0, 0]`
(`main.tex:920-928`). -/
theorem countDown1_three_take6 :
    CtrlEval (.take (countDown1Expr 3) (.nat 6)) (valOfNatList [3, 2, 1, 0, 0, 0]) :=
  ctrlEval_of_blocks 3 150 rfl

/-! ### Sections 4.1 & 5.1: `infinite_bool` (Figure 1) and `infinite_bool_coiter` (Figure 4) -/

/-- Literal encoding of `infinite_bool` (Figure 1, `main.tex:1029-1050`) in the delimited-control
CEK language, using `coiter`, `callcc`, and derived `corecCExpr`. -/
@[expose]
def infiniteBoolExpr (bs : Stream' Bool) : CtrlExpr :=
  .letIn (.bsHead (.bstream bs)) <|
    .callcc <|
      .coiter
        (.lam (.fst (.fst (.var 0))))
        (.lam <|
          .letIn (.fst (.fst (.var 0))) <|
          .letIn (.snd (.fst (.var 1))) <|
          .letIn (.snd (.var 2)) <|
            .ifThenElse (.boolEq (.bsHead (.var 1)) (.var 5))
              (.pair (.pair (.succ (.var 2)) (.bsTail (.var 1))) (.var 0))
              (.callcc <|
                .app (.var 1) <|
                  corecCExpr
                    (.lam (.fst (.var 0)))
                    (.lam <| .lam <|
                      .letIn (.fst (.var 1)) <|
                      .letIn (.snd (.var 2)) <|
                        .ifThenElse (.boolEq (.bsHead (.var 0)) (.var 10))
                          (.app (.var 4)
                            (.pair (.pair (.succ (.var 1)) (.bsTail (.var 0))) (.var 2)))
                          (.pair (.succ (.var 1)) (.bsTail (.var 0))))
                    (.pair (.succ (.var 3)) (.bsTail (.var 2)))))
        (.pair (.pair (.nat 0) (.bsTail (.bstream bs))) (.var 0))

/-- Literal encoding of `infinite_bool_coiter` (Figure 4, `main.tex:1366-1382`) using only
`coiter` and `callcc`. -/
@[expose]
def infiniteBoolCoiterExpr (bs : Stream' Bool) : CtrlExpr :=
  .letIn (.bsHead (.bstream bs)) <|
    .callcc <|
      .coiter
        (.lam (.fst (.var 0)))
        (.lam <|
          .letIn (.fst (.var 0)) <|
          .letIn (.snd (.var 1)) <|
            .ifThenElse (.boolEq (.bsHead (.var 0)) (.var 4))
              (.pair (.succ (.var 1)) (.bsTail (.var 0)))
              (.callcc <|
                .app (.var 4) <|
                  .coiter
                    (.lam (.fst (.var 0)))
                    (.lam <|
                      .letIn (.fst (.var 0)) <|
                      .letIn (.snd (.var 1)) <|
                        .ifThenElse (.boolEq (.bsHead (.var 0)) (.var 8))
                          (.app (.var 3) (.pair (.succ (.var 1)) (.bsTail (.var 0))))
                          (.pair (.succ (.var 1)) (.bsTail (.var 0))))
                    (.pair (.succ (.var 2)) (.bsTail (.var 1)))))
        (.pair (.nat 0) (.bsTail (.bstream bs)))

/-- Two-observation test harness `let ix = infinite_bool bs in [take ix n₁, take ix n₂]`
(`main.tex:1184`). -/
@[expose]
def twoObsExpr (bs : Stream' Bool) (n₁ n₂ : ℕ) : CtrlExpr :=
  .letIn (infiniteBoolExpr bs)
    (.cons (.take (.var 0) (.nat n₁)) (.cons (.take (.var 0) (.nat n₂)) .nil))

/-- **Section 4.1 trace 1 (`main.tex:1167-1168`)**:
`push_prompt p (fun () -> take (infinite_bool test) 3) = [1, 2, 4]`. -/
theorem infiniteBool_test_take3 :
    CtrlEval (.take (infiniteBoolExpr paperTestStream) (.nat 3))
      (valOfNatList [1, 2, 4]) :=
  ctrlEval_of_blocks 6 150 rfl

/-- **Section 4.1 trace 2 (`main.tex:1176-1177`)**:
`push_prompt p (fun () -> take (infinite_bool test) 5) = [0, 3, 5, 6, 7]`. -/
theorem infiniteBool_test_take5 :
    CtrlEval (.take (infiniteBoolExpr paperTestStream) (.nat 5))
      (valOfNatList [0, 3, 5, 6, 7]) :=
  ctrlEval_of_blocks 10 150 rfl

/-- **Section 4.1 trace 3 (`main.tex:1184-1185`)**:
`push_prompt p (fun () -> let ix = infinite_bool test in [take ix 3; take ix 5]) =
[[0, 3, 5], [0, 3, 5, 6, 7]]`. -/
theorem infiniteBool_test_take3_take5 :
    CtrlEval (twoObsExpr paperTestStream 3 5)
      (valOfNatListList [[0, 3, 5], [0, 3, 5, 6, 7]]) :=
  ctrlEval_of_blocks 20 150 rfl

/-- **Section 5.1 trace 1 (`main.tex:1393-1396`)**: corecursion `infinite_bool` on
`false, true, false, true, true, true, ...` returns `[1, 3, 4, 5]` (keeping index `1`). -/
theorem infiniteBool_test2_take4 :
    CtrlEval (.take (infiniteBoolExpr paperTestStream2) (.nat 4))
      (valOfNatList [1, 3, 4, 5]) :=
  ctrlEval_of_blocks 8 150 rfl

/-- **Section 5.1 trace 2 (`main.tex:1397-1399`)**: coiteration `infinite_bool_coiter` on
`false, true, false, true, true, true, ...` returns `[3, 4, 5, 6]` (disregarding index `1`). -/
theorem infiniteBoolCoiter_test2_take4 :
    CtrlEval (.take (infiniteBoolCoiterExpr paperTestStream2) (.nat 4))
      (valOfNatList [3, 4, 5, 6]) :=
  ctrlEval_of_blocks 8 150 rfl

/-- Section 4.1 example (`main.tex:980`): `take (infinite_bool always_true) 4 = [0, 1, 2, 3]`. -/
theorem infiniteBool_alwaysTrue_take4 :
    CtrlEval (.take (infiniteBoolExpr alwaysTrue) (.nat 4))
      (valOfNatList [0, 1, 2, 3]) :=
  ctrlEval_of_blocks 4 150 rfl

/-- Section 4.1 example (`main.tex:980-981`): `take (infinite_bool almost_always_true) 4 =
[2, 3, 4, 5]`. -/
theorem infiniteBool_almostAlwaysTrue_take4 :
    CtrlEval (.take (infiniteBoolExpr almostAlwaysTrue) (.nat 4))
      (valOfNatList [2, 3, 4, 5]) :=
  ctrlEval_of_blocks 6 150 rfl

/-- Section 4.1 example (`main.tex:985-989`): `take (infinite_bool alternate) 4 = [0, 2, 4, 6]`. -/
theorem infiniteBool_alternate_take4 :
    CtrlEval (.take (infiniteBoolExpr alternate) (.nat 4))
      (valOfNatList [0, 2, 4, 6]) :=
  ctrlEval_of_blocks 10 150 rfl

end Papers.arxiv_2603_04006
