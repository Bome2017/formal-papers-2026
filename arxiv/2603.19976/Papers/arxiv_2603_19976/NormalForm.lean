module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshul Majumdar, "Constrained Nonnegative
   Gram Feasibility is $\exists\mathbb{R}$-Complete", arXiv:2603.19976,
   https://arxiv.org/abs/2603.19976v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19976.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Normal-Form Compilation from $\exists\mathbb{R}$ to $\textsc{ETR-AMI}$

Formalization of the standard normal-form reduction from general existential real polynomial
systems (`ETRInstance`) to arithmetic normal form (`ETRAMIInstance`) cited in
Subsection 2.2 of *Constrained Nonnegative Gram Feasibility is $\exists\mathbb{R}$-Complete*
(`arXiv:2603.19976`):

1. **Signed-difference representation**: every unconstrained real variable $x_v \in \mathbb{R}$ is
   represented as $x_v = x_v^+ - x_v^-$ with $x_v^+, x_v^- \ge 0$, and every intermediate
   polynomial value is represented by a pair `(pos, neg)` of nonnegative variables with value
   `y pos - y neg`.
2. **Linear-size arithmetic compilation** (`reduceETRToETRAMI`):
   - `y_0 = 1` (`one 0`) and `y_0 = y_0 + y_1` (`add 0 0 1`, forcing `y_1 = 0`),
   - pair addition `(a₁, b₁) + (a₂, b₂) = (a₁ + a₂, b₁ + b₂)`,
   - pair multiplication `(a₁, b₁) * (a₂, b₂) = (a₁ a₂ + b₁ b₂, a₁ b₂ + b₁ a₂)`,
   - integer scaling via `O(log(|c| + 1))` binary Horner doubling and unit-addition gates,
   - polynomial equations `p(x) = 0` via `add pos neg 1` and inequalities `q(x) ≥ 0` via
     `add pos neg slack`.
3. **Soundness, completeness, and linear size bounds** (`reduceETRToETRAMI_isSatisfiable_iff`,
   `numVars_reduceETRToETRAMI_le`, `constraints_length_reduceETRToETRAMI_le`).

## Main declarations

- `RawAMIConstraint`, `RawBuilder`, `reduceETRToETRAMI`
- `reduceETRToETRAMI_isSatisfiable_iff`
- `numVars_reduceETRToETRAMI_le`, `constraints_length_reduceETRToETRAMI_le`

## Source correspondence

- `02_background.tex` (Subsection 2.2).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_19976

open Computability

/-- Raw $\textsc{ETR-AMI}$ constraint over natural-number variable indices prior to bounding. -/
inductive RawAMIConstraint where
  | one (i : ℕ)
  | add (i j k : ℕ)
  | mul (i j k : ℕ)
  deriving DecidableEq

namespace RawAMIConstraint

/-- Real satisfaction of a `RawAMIConstraint` under `y : ℕ → ℝ`. -/
def Satisfies (c : RawAMIConstraint) (y : ℕ → ℝ) : Prop :=
  match c with
  | .one i => y i = 1
  | .add i j k => y i = y j + y k
  | .mul i j k => y i = y j * y k

lemma satisfies_def (c : RawAMIConstraint) (y : ℕ → ℝ) :
    c.Satisfies y =
      match c with
      | .one i => y i = 1
      | .add i j k => y i = y j + y k
      | .mul i j k => y i = y j * y k := rfl

/-- All variable indices referenced by `c` lie strictly below `n`. -/
def BoundedBy (n : ℕ) (c : RawAMIConstraint) : Prop :=
  match c with
  | .one i => i < n
  | .add i j k => i < n ∧ j < n ∧ k < n
  | .mul i j k => i < n ∧ j < n ∧ k < n

lemma boundedBy_def (n : ℕ) (c : RawAMIConstraint) :
    c.BoundedBy n =
      match c with
      | .one i => i < n
      | .add i j k => i < n ∧ j < n ∧ k < n
      | .mul i j k => i < n ∧ j < n ∧ k < n := rfl

lemma boundedBy_mono {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) {c : RawAMIConstraint}
    (hc : c.BoundedBy n₁) : c.BoundedBy n₂ := by
  cases c with
  | one i => exact Nat.lt_of_lt_of_le hc hle
  | add i j k =>
    exact ⟨Nat.lt_of_lt_of_le hc.1 hle, Nat.lt_of_lt_of_le hc.2.1 hle,
      Nat.lt_of_lt_of_le hc.2.2 hle⟩
  | mul i j k =>
    exact ⟨Nat.lt_of_lt_of_le hc.1 hle, Nat.lt_of_lt_of_le hc.2.1 hle,
      Nat.lt_of_lt_of_le hc.2.2 hle⟩

/-- Convert a `RawAMIConstraint` into `ETRAMIConstraint n` using modular indices. -/
def toETRAMI (n : ℕ) (hn : 0 < n) : RawAMIConstraint → ETRAMIConstraint n
  | .one i => .one ⟨i % n, Nat.mod_lt _ hn⟩
  | .add i j k =>
      .add ⟨i % n, Nat.mod_lt _ hn⟩ ⟨j % n, Nat.mod_lt _ hn⟩ ⟨k % n, Nat.mod_lt _ hn⟩
  | .mul i j k =>
      .mul ⟨i % n, Nat.mod_lt _ hn⟩ ⟨j % n, Nat.mod_lt _ hn⟩ ⟨k % n, Nat.mod_lt _ hn⟩

lemma toETRAMI_def (n : ℕ) (hn : 0 < n) (c : RawAMIConstraint) :
    c.toETRAMI n hn =
      match c with
      | .one i => .one ⟨i % n, Nat.mod_lt _ hn⟩
      | .add i j k =>
          .add ⟨i % n, Nat.mod_lt _ hn⟩ ⟨j % n, Nat.mod_lt _ hn⟩ ⟨k % n, Nat.mod_lt _ hn⟩
      | .mul i j k =>
          .mul ⟨i % n, Nat.mod_lt _ hn⟩ ⟨j % n, Nat.mod_lt _ hn⟩ ⟨k % n, Nat.mod_lt _ hn⟩ :=
  rfl

lemma satisfies_toETRAMI {n : ℕ} (hn : 0 < n) {c : RawAMIConstraint} (hb : c.BoundedBy n)
    (y : Fin n → ℝ) :
    (c.toETRAMI n hn).Satisfies y ↔
      c.Satisfies (fun k ↦ if hk : k < n then y ⟨k, hk⟩ else 0) := by
  cases c with
  | one i =>
    simp only [BoundedBy] at hb
    simp only [toETRAMI, ETRAMIConstraint.satisfies_one, Satisfies, hb, ↓reduceDIte,
      Nat.mod_eq_of_lt]
  | add i j k =>
    simp only [BoundedBy] at hb
    rcases hb with ⟨hi, hj, hk⟩
    simp only [toETRAMI, ETRAMIConstraint.satisfies_add, Satisfies, hi, hj, hk, ↓reduceDIte,
      Nat.mod_eq_of_lt]
  | mul i j k =>
    simp only [BoundedBy] at hb
    rcases hb with ⟨hi, hj, hk⟩
    simp only [toETRAMI, ETRAMIConstraint.satisfies_mul, Satisfies, hi, hj, hk, ↓reduceDIte,
      Nat.mod_eq_of_lt]

private lemma satisfies_update_nextVar {n : ℕ} {c : RawAMIConstraint}
    (hcb : c.BoundedBy n) {y : ℕ → ℝ} (hcs : c.Satisfies y) (v : ℝ) :
    c.Satisfies (fun k ↦ if k = n then v else y k) := by
  cases c with
  | one a =>
    simp only [BoundedBy] at hcb
    simpa [Satisfies, hcb.ne] using hcs
  | add a d e =>
    simp only [BoundedBy] at hcb
    simpa [Satisfies, hcb.1.ne, hcb.2.1.ne, hcb.2.2.ne] using hcs
  | mul a d e =>
    simp only [BoundedBy] at hcb
    simpa [Satisfies, hcb.1.ne, hcb.2.1.ne, hcb.2.2.ne] using hcs

end RawAMIConstraint

/-- Computable compiler state tracking `nextVar : ℕ` and `constraints : List RawAMIConstraint`. -/
structure RawBuilder where
  /-- Next fresh variable index (`2 + 2 * m` initially). -/
  nextVar : ℕ
  /-- Accumulated raw $\textsc{ETR-AMI}$ constraints (in reverse emission order). -/
  constraints : List RawAMIConstraint
  deriving DecidableEq

namespace RawBuilder

/-- Initial builder for `m` real variables:
- `0` encodes constant `1` (`one 0`),
- `1` encodes constant `0` (`add 0 0 1`),
- `2 + v` encodes `x⁺_v` and `2 + m + v` encodes `x⁻_v` for `v < m`. -/
def init (m : ℕ) : RawBuilder where
  nextVar := 2 + 2 * m
  constraints := [.add 0 0 1, .one 0]

lemma init_def (m : ℕ) :
    init m = { nextVar := 2 + 2 * m, constraints := [.add 0 0 1, .one 0] } := rfl

/-- Push a constraint without allocating a new variable. -/
def push (b : RawBuilder) (c : RawAMIConstraint) : RawBuilder where
  nextVar := b.nextVar
  constraints := c :: b.constraints

lemma push_def (b : RawBuilder) (c : RawAMIConstraint) :
    b.push c = { nextVar := b.nextVar, constraints := c :: b.constraints } := rfl

/-- Allocate a fresh variable `v = b.nextVar` with `y_v = y_i + y_j`. -/
def freshAdd (b : RawBuilder) (i j : ℕ) : ℕ × RawBuilder :=
  (b.nextVar, { nextVar := b.nextVar + 1, constraints := .add b.nextVar i j :: b.constraints })

lemma freshAdd_def (b : RawBuilder) (i j : ℕ) :
    b.freshAdd i j =
      (b.nextVar, { nextVar := b.nextVar + 1,
                    constraints := .add b.nextVar i j :: b.constraints }) := rfl

/-- Allocate a fresh variable `v = b.nextVar` with `y_v = y_i * y_j`. -/
def freshMul (b : RawBuilder) (i j : ℕ) : ℕ × RawBuilder :=
  (b.nextVar, { nextVar := b.nextVar + 1, constraints := .mul b.nextVar i j :: b.constraints })

lemma freshMul_def (b : RawBuilder) (i j : ℕ) :
    b.freshMul i j =
      (b.nextVar, { nextVar := b.nextVar + 1,
                    constraints := .mul b.nextVar i j :: b.constraints }) := rfl

/-- Allocate a fresh slack variable `s = b.nextVar` with no defining equation. -/
def freshSlack (b : RawBuilder) : ℕ × RawBuilder :=
  (b.nextVar, { nextVar := b.nextVar + 1, constraints := b.constraints })

lemma freshSlack_def (b : RawBuilder) :
    b.freshSlack = (b.nextVar, { nextVar := b.nextVar + 1, constraints := b.constraints }) := rfl

/-- Build a variable holding `natOfBits bs` via MSB-to-LSB Horner doubling and unit addition:
`[]` returns variable `1` (`0`), while `b :: bs` doubles `r = bitsConst bs` via
`d = freshAdd r.1 r.1` and adds `1` (`freshAdd d.1 0`) when `b = true`. -/
def bitsConst : List Bool → RawBuilder → ℕ × RawBuilder
  | [], rb => (1, rb)
  | b :: bs, rb =>
    let r := bitsConst bs rb
    let d := r.2.freshAdd r.1 r.1
    if b then d.2.freshAdd d.1 0 else d

lemma bitsConst_nil (rb : RawBuilder) : bitsConst [] rb = (1, rb) := rfl

lemma bitsConst_cons (b : Bool) (bs : List Bool) (rb : RawBuilder) :
    bitsConst (b :: bs) rb =
      let r := bitsConst bs rb
      let d := r.2.freshAdd r.1 r.1
      if b then d.2.freshAdd d.1 0 else d := rfl

/-- Build a variable holding the natural number constant `k : ℕ` in `O(log(k + 1))` gates via
`bitsConst (encodeBinaryNat k)`. -/
def natConst (k : ℕ) (rb : RawBuilder) : ℕ × RawBuilder :=
  bitsConst (encodeBinaryNat k) rb

lemma natConst_def (k : ℕ) (rb : RawBuilder) :
    natConst k rb = bitsConst (encodeBinaryNat k) rb := rfl

/-- Add two signed-difference pairs `(a₁, b₁)` and `(a₂, b₂)`. -/
def addPair (b : RawBuilder) (p₁ p₂ : ℕ × ℕ) : (ℕ × ℕ) × RawBuilder :=
  let r₁ := b.freshAdd p₁.1 p₂.1
  let r₂ := r₁.2.freshAdd p₁.2 p₂.2
  ((r₁.1, r₂.1), r₂.2)

lemma addPair_def (b : RawBuilder) (p₁ p₂ : ℕ × ℕ) :
    b.addPair p₁ p₂ =
      let r₁ := b.freshAdd p₁.1 p₂.1
      let r₂ := r₁.2.freshAdd p₁.2 p₂.2
      ((r₁.1, r₂.1), r₂.2) := rfl

/-- Multiply two signed-difference pairs `(a₁, b₁)` and `(a₂, b₂)`:
`(a₁ - b₁)(a₂ - b₂) = (a₁ a₂ + b₁ b₂) - (a₁ b₂ + b₁ a₂)`. -/
def mulPair (b : RawBuilder) (p₁ p₂ : ℕ × ℕ) : (ℕ × ℕ) × RawBuilder :=
  let r₁ := b.freshMul p₁.1 p₂.1
  let r₂ := r₁.2.freshMul p₁.2 p₂.2
  let r₃ := r₂.2.freshAdd r₁.1 r₂.1
  let r₄ := r₃.2.freshMul p₁.1 p₂.2
  let r₅ := r₄.2.freshMul p₁.2 p₂.1
  let r₆ := r₅.2.freshAdd r₄.1 r₅.1
  ((r₃.1, r₆.1), r₆.2)

lemma mulPair_def (b : RawBuilder) (p₁ p₂ : ℕ × ℕ) :
    b.mulPair p₁ p₂ =
      let r₁ := b.freshMul p₁.1 p₂.1
      let r₂ := r₁.2.freshMul p₁.2 p₂.2
      let r₃ := r₂.2.freshAdd r₁.1 r₂.1
      let r₄ := r₃.2.freshMul p₁.1 p₂.2
      let r₅ := r₄.2.freshMul p₁.2 p₂.1
      let r₆ := r₅.2.freshAdd r₄.1 r₅.1
      ((r₃.1, r₆.1), r₆.2) := rfl

/-- Scale a signed-difference pair `p` by an integer `c : ℤ`. -/
def scalePair (b : RawBuilder) (c : ℤ) (p : ℕ × ℕ) : (ℕ × ℕ) × RawBuilder :=
  let rc := natConst c.natAbs b
  let ra := rc.2.freshMul p.1 rc.1
  let rb := ra.2.freshMul p.2 rc.1
  if c < 0 then ((rb.1, ra.1), rb.2) else ((ra.1, rb.1), rb.2)

lemma scalePair_def (b : RawBuilder) (c : ℤ) (p : ℕ × ℕ) :
    b.scalePair c p =
      let rc := natConst c.natAbs b
      let ra := rc.2.freshMul p.1 rc.1
      let rb := ra.2.freshMul p.2 rc.1
      if c < 0 then ((rb.1, ra.1), rb.2) else ((ra.1, rb.1), rb.2) := rfl

/-- Compile a monomial `t : PolyMonomial m` into a signed-difference variable pair. -/
def compileMonomial {m : ℕ} (b : RawBuilder) (t : PolyMonomial m) : (ℕ × ℕ) × RawBuilder :=
  let rprod := t.vars.foldl
    (fun (acc : (ℕ × ℕ) × RawBuilder) (v : Fin m) ↦
      mulPair acc.2 acc.1 (2 + v.val, 2 + m + v.val))
    ((0, 1), b)
  scalePair rprod.2 t.coeff rprod.1

lemma compileMonomial_def {m : ℕ} (b : RawBuilder) (t : PolyMonomial m) :
    b.compileMonomial t =
      let rprod := t.vars.foldl
        (fun (acc : (ℕ × ℕ) × RawBuilder) (v : Fin m) ↦
          mulPair acc.2 acc.1 (2 + v.val, 2 + m + v.val))
        ((0, 1), b)
      scalePair rprod.2 t.coeff rprod.1 := rfl

/-- Compile a polynomial expression `p : PolyExpr m` into a signed-difference variable pair. -/
def compilePolyExpr {m : ℕ} (b : RawBuilder) (p : PolyExpr m) : (ℕ × ℕ) × RawBuilder :=
  p.foldl
    (fun (acc : (ℕ × ℕ) × RawBuilder) (t : PolyMonomial m) ↦
      let rt := compileMonomial acc.2 t
      addPair rt.2 acc.1 rt.1)
    ((1, 1), b)

lemma compilePolyExpr_def {m : ℕ} (b : RawBuilder) (p : PolyExpr m) :
    b.compilePolyExpr p =
      p.foldl
        (fun (acc : (ℕ × ℕ) × RawBuilder) (t : PolyMonomial m) ↦
          let rt := compileMonomial acc.2 t
          addPair rt.2 acc.1 rt.1)
        ((1, 1), b) := rfl

/-- Compile an equality constraint `p(x) = 0` via `y_pos = y_neg + y_1` (`y_1 = 0`). -/
def compileEq {m : ℕ} (b : RawBuilder) (p : PolyExpr m) : RawBuilder :=
  let rp := compilePolyExpr b p
  rp.2.push (.add rp.1.1 rp.1.2 1)

lemma compileEq_def {m : ℕ} (b : RawBuilder) (p : PolyExpr m) :
    b.compileEq p =
      let rp := compilePolyExpr b p
      rp.2.push (.add rp.1.1 rp.1.2 1) := rfl

/-- Compile an inequality constraint `q(x) ≥ 0` via `y_pos = y_neg + y_slack`. -/
def compileGe {m : ℕ} (b : RawBuilder) (q : PolyExpr m) : RawBuilder :=
  let rq := compilePolyExpr b q
  let rs := rq.2.freshSlack
  rs.2.push (.add rq.1.1 rq.1.2 rs.1)

lemma compileGe_def {m : ℕ} (b : RawBuilder) (q : PolyExpr m) :
    b.compileGe q =
      let rq := compilePolyExpr b q
      let rs := rq.2.freshSlack
      rs.2.push (.add rq.1.1 rq.1.2 rs.1) := rfl

/-- Compile an entire `ETRInstance` into a `RawBuilder`. -/
def compileETR (E : ETRInstance) : RawBuilder :=
  let b₁ := E.eqPolys.foldl compileEq (init E.numVars)
  E.gePolys.foldl compileGe b₁

lemma compileETR_def (E : ETRInstance) :
    compileETR E =
      let b₁ := E.eqPolys.foldl compileEq (init E.numVars)
      E.gePolys.foldl compileGe b₁ := rfl

/-- Convert a `RawBuilder` into an `ETRAMIInstance`. -/
def toETRAMIInstance (b : RawBuilder) : ETRAMIInstance :=
  if hb : 0 < b.nextVar then
    { numVars := b.nextVar
      constraints := b.constraints.reverse.map (RawAMIConstraint.toETRAMI b.nextVar hb) }
  else
    { numVars := 1, constraints := [] }

lemma toETRAMIInstance_def (b : RawBuilder) :
    b.toETRAMIInstance =
      if hb : 0 < b.nextVar then
        { numVars := b.nextVar
          constraints := b.constraints.reverse.map (RawAMIConstraint.toETRAMI b.nextVar hb) }
      else
        { numVars := 1, constraints := [] } := rfl

end RawBuilder

/-- Polynomial-time normal-form reduction mapping an `ETRInstance` to an
equisatisfiable `ETRAMIInstance`. -/
def reduceETRToETRAMI (E : ETRInstance) : ETRAMIInstance :=
  (RawBuilder.compileETR E).toETRAMIInstance

lemma reduceETRToETRAMI_def (E : ETRInstance) :
    reduceETRToETRAMI E = (RawBuilder.compileETR E).toETRAMIInstance := rfl

/-- Forward/backward soundness invariant for `RawBuilder` evaluation:
`y : ℕ → ℝ` is nonnegative on `< b.nextVar` and satisfies all `c ∈ b.constraints`. -/
def RawBuilder.IsValidModel (b : RawBuilder) (y : ℕ → ℝ) : Prop :=
  (∀ k < b.nextVar, 0 ≤ y k) ∧ (∀ c ∈ b.constraints, c.Satisfies y)

/-- Structural invariant: `2 ≤ b.nextVar` and every `c ∈ b.constraints` has
`c.BoundedBy b.nextVar`. -/
def RawBuilder.IsBounded (b : RawBuilder) : Prop :=
  2 ≤ b.nextVar ∧ (∀ c ∈ b.constraints, c.BoundedBy b.nextVar)

namespace RawBuilder

lemma init_isBounded (m : ℕ) : (init m).IsBounded := by
  refine ⟨by simp [init], ?_⟩
  intro c hc
  simp only [init, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> simp [RawAMIConstraint.BoundedBy, init]; omega

lemma push_isBounded {b : RawBuilder} (hb : b.IsBounded) {c : RawAMIConstraint}
    (hc : c.BoundedBy b.nextVar) : (b.push c).IsBounded := by
  refine ⟨hb.1, ?_⟩
  intro c' hc'
  simp only [push, List.mem_cons] at hc'
  rcases hc' with rfl | hmem
  · exact hc
  · exact hb.2 c' hmem

lemma freshAdd_isBounded {b : RawBuilder} (hb : b.IsBounded) {i j : ℕ}
    (hi : i < b.nextVar) (hj : j < b.nextVar) : (b.freshAdd i j).2.IsBounded := by
  have := hb.1
  refine ⟨by simp [freshAdd]; omega, ?_⟩
  intro c hc
  simp only [freshAdd, List.mem_cons] at hc
  rcases hc with rfl | hmem
  · simp [RawAMIConstraint.BoundedBy, freshAdd]; omega
  · exact RawAMIConstraint.boundedBy_mono (Nat.le_succ _) (hb.2 c hmem)

lemma freshMul_isBounded {b : RawBuilder} (hb : b.IsBounded) {i j : ℕ}
    (hi : i < b.nextVar) (hj : j < b.nextVar) : (b.freshMul i j).2.IsBounded := by
  have := hb.1
  refine ⟨by simp [freshMul]; omega, ?_⟩
  intro c hc
  simp only [freshMul, List.mem_cons] at hc
  rcases hc with rfl | hmem
  · simp [RawAMIConstraint.BoundedBy, freshMul]; omega
  · exact RawAMIConstraint.boundedBy_mono (Nat.le_succ _) (hb.2 c hmem)

lemma freshSlack_isBounded {b : RawBuilder} (hb : b.IsBounded) : b.freshSlack.2.IsBounded := by
  have := hb.1
  refine ⟨by simp [freshSlack]; omega, ?_⟩
  intro c hc
  exact RawAMIConstraint.boundedBy_mono (Nat.le_succ _) (hb.2 c hc)

lemma freshAdd_extends {b : RawBuilder} (hb : b.IsBounded) {i j : ℕ}
    (hi : i < b.nextVar) (hj : j < b.nextVar) {y : ℕ → ℝ} (hy : b.IsValidModel y) :
    let r := b.freshAdd i j
    ∃ y' : ℕ → ℝ, r.2.IsValidModel y' ∧ (∀ k < b.nextVar, y' k = y k) ∧
      y' r.1 = y i + y j ∧ r.1 < r.2.nextVar ∧ b.nextVar ≤ r.2.nextVar := by
  refine ⟨fun k ↦ if k = b.nextVar then y i + y j else y k, ⟨?_, ?_⟩, ?_, ?_,
    by simp [freshAdd], by simp [freshAdd]⟩
  · intro k hk
    dsimp only
    split_ifs
    · exact add_nonneg (hy.1 i hi) (hy.1 j hj)
    · exact hy.1 k (by simp [freshAdd] at hk; omega)
  · intro c hc
    simp only [freshAdd, List.mem_cons] at hc
    rcases hc with rfl | hmem
    · simp [RawAMIConstraint.Satisfies, hi.ne, hj.ne]
    · exact RawAMIConstraint.satisfies_update_nextVar (hb.2 c hmem) (hy.2 c hmem) _
  · intro k hk
    simp [hk.ne]
  · simp [freshAdd]

lemma freshMul_extends {b : RawBuilder} (hb : b.IsBounded) {i j : ℕ}
    (hi : i < b.nextVar) (hj : j < b.nextVar) {y : ℕ → ℝ} (hy : b.IsValidModel y) :
    let r := b.freshMul i j
    ∃ y' : ℕ → ℝ, r.2.IsValidModel y' ∧ (∀ k < b.nextVar, y' k = y k) ∧
      y' r.1 = y i * y j ∧ r.1 < r.2.nextVar ∧ b.nextVar ≤ r.2.nextVar := by
  refine ⟨fun k ↦ if k = b.nextVar then y i * y j else y k, ⟨?_, ?_⟩, ?_, ?_,
    by simp [freshMul], by simp [freshMul]⟩
  · intro k hk
    dsimp only
    split_ifs
    · exact mul_nonneg (hy.1 i hi) (hy.1 j hj)
    · exact hy.1 k (by simp [freshMul] at hk; omega)
  · intro c hc
    simp only [freshMul, List.mem_cons] at hc
    rcases hc with rfl | hmem
    · simp [RawAMIConstraint.Satisfies, hi.ne, hj.ne]
    · exact RawAMIConstraint.satisfies_update_nextVar (hb.2 c hmem) (hy.2 c hmem) _
  · intro k hk
    simp [hk.ne]
  · simp [freshMul]

lemma freshSlack_extends {b : RawBuilder} (hb : b.IsBounded) {y : ℕ → ℝ} (hy : b.IsValidModel y)
    {s : ℝ} (hs : 0 ≤ s) :
    let r := b.freshSlack
    ∃ y' : ℕ → ℝ, r.2.IsValidModel y' ∧ (∀ k < b.nextVar, y' k = y k) ∧
      y' r.1 = s ∧ r.1 < r.2.nextVar ∧ b.nextVar ≤ r.2.nextVar := by
  refine ⟨fun k ↦ if k = b.nextVar then s else y k, ⟨?_, ?_⟩, ?_, ?_,
    by simp [freshSlack], by simp [freshSlack]⟩
  · intro k hk
    dsimp only
    split_ifs
    · exact hs
    · exact hy.1 k (by simp [freshSlack] at hk; omega)
  · intro c hc
    exact RawAMIConstraint.satisfies_update_nextVar (hb.2 c hc) (hy.2 c hc) _
  · intro k hk
    simp [hk.ne]
  · simp [freshSlack]

lemma bitsConst_spec (bs : List Bool) {b : RawBuilder} (hb : b.IsBounded) {y : ℕ → ℝ}
    (hy : b.IsValidModel y) (hy0 : y 0 = 1) (hy1 : y 1 = 0) :
    let r := bitsConst bs b
    ∃ y' : ℕ → ℝ, r.2.IsBounded ∧ r.2.IsValidModel y' ∧
      (∀ u < b.nextVar, y' u = y u) ∧ y' r.1 = (natOfBits bs : ℝ) ∧
      r.1 < r.2.nextVar ∧ b.nextVar ≤ r.2.nextVar := by
  induction bs generalizing b y with
  | nil =>
    refine ⟨y, hb, hy, fun _ _ ↦ rfl, by dsimp [bitsConst]; simpa using hy1,
      by dsimp [bitsConst]; have := hb.1; omega, le_rfl⟩
  | cons bit bs ih =>
    rcases ih hb hy hy0 hy1 with ⟨y₁, hb₁, hy₁, hframe₁, hval₁, hlt₁, hle₁⟩
    rcases freshAdd_extends hb₁ hlt₁ hlt₁ hy₁ with ⟨y₂, hy₂, hframe₂, hval₂, hlt₂, hle₂⟩
    have hb₂ := freshAdd_isBounded hb₁ hlt₁ hlt₁
    cases bit
    · refine ⟨y₂, hb₂, hy₂, ?_, ?_, hlt₂, le_trans hle₁ hle₂⟩
      · intro u hu
        rw [hframe₂ u (lt_of_lt_of_le hu hle₁), hframe₁ u hu]
      · simp only [bitsConst_cons, Bool.false_eq_true, ↓reduceIte]
        rw [hval₂, hval₁, natOfBits_cons]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
    · have h0lt :
          0 < ((bitsConst bs b).2.freshAdd (bitsConst bs b).1 (bitsConst bs b).1).2.nextVar := by
        have := hb₂.1; omega
      rcases freshAdd_extends hb₂ hlt₂ h0lt hy₂ with ⟨y₃, hy₃, hframe₃, hval₃, hlt₃, hle₃⟩
      have hb₃ := freshAdd_isBounded hb₂ hlt₂ h0lt
      refine ⟨y₃, hb₃, hy₃, ?_, ?_, hlt₃, le_trans hle₁ (le_trans hle₂ hle₃)⟩
      · intro u hu
        rw [hframe₃ u (lt_of_lt_of_le hu (le_trans hle₁ hle₂)),
          hframe₂ u (lt_of_lt_of_le hu hle₁), hframe₁ u hu]
      · simp only [bitsConst_cons, ↓reduceIte]
        have hy₂0 : y₂ 0 = 1 := by
          rw [hframe₂ 0 (by have := hb₁.1; omega), hframe₁ 0 (by have := hb.1; omega), hy0]
        rw [hval₃, hval₂, hy₂0, hval₁, natOfBits_cons]
        simp only [↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
        ring

lemma natConst_spec (k : ℕ) {b : RawBuilder} (hb : b.IsBounded) {y : ℕ → ℝ}
    (hy : b.IsValidModel y) (hy0 : y 0 = 1) (hy1 : y 1 = 0) :
    let r := natConst k b
    ∃ y' : ℕ → ℝ, r.2.IsBounded ∧ r.2.IsValidModel y' ∧
      (∀ u < b.nextVar, y' u = y u) ∧ y' r.1 = (k : ℝ) ∧
      r.1 < r.2.nextVar ∧ b.nextVar ≤ r.2.nextVar := by
  simpa [natConst_def] using bitsConst_spec (encodeBinaryNat k) hb hy hy0 hy1

lemma addPair_spec {b : RawBuilder} (hb : b.IsBounded) {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁.1 < b.nextVar ∧ p₁.2 < b.nextVar) (hp₂ : p₂.1 < b.nextVar ∧ p₂.2 < b.nextVar)
    {y : ℕ → ℝ} (hy : b.IsValidModel y) :
    let r := b.addPair p₁ p₂
    ∃ y' : ℕ → ℝ, r.2.IsBounded ∧ r.2.IsValidModel y' ∧
      (∀ u < b.nextVar, y' u = y u) ∧
      y' r.1.1 - y' r.1.2 = (y p₁.1 - y p₁.2) + (y p₂.1 - y p₂.2) ∧
      r.1.1 < r.2.nextVar ∧ r.1.2 < r.2.nextVar ∧ b.nextVar ≤ r.2.nextVar := by
  rcases freshAdd_extends hb hp₁.1 hp₂.1 hy with ⟨y₁, hy₁, hframe₁, hval₁, hlt₁, hle₁⟩
  have hb₁ := freshAdd_isBounded hb hp₁.1 hp₂.1
  have hp₁₂ : p₁.2 < (b.freshAdd p₁.1 p₂.1).2.nextVar := lt_of_lt_of_le hp₁.2 hle₁
  have hp₂₂ : p₂.2 < (b.freshAdd p₁.1 p₂.1).2.nextVar := lt_of_lt_of_le hp₂.2 hle₁
  rcases freshAdd_extends hb₁ hp₁₂ hp₂₂ hy₁ with ⟨y₂, hy₂, hframe₂, hval₂, hlt₂, hle₂⟩
  have hb₂ := freshAdd_isBounded hb₁ hp₁₂ hp₂₂
  refine ⟨y₂, hb₂, hy₂, ?_, ?_, lt_of_lt_of_le hlt₁ hle₂, hlt₂, le_trans hle₁ hle₂⟩
  · intro u hu
    rw [hframe₂ u (lt_of_lt_of_le hu hle₁), hframe₁ u hu]
  · dsimp only [addPair]
    rw [hframe₂ _ hlt₁, hval₁, hval₂, hframe₁ _ hp₁.2, hframe₁ _ hp₂.2]
    ring

lemma mulPair_spec {b : RawBuilder} (hb : b.IsBounded) {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁.1 < b.nextVar ∧ p₁.2 < b.nextVar) (hp₂ : p₂.1 < b.nextVar ∧ p₂.2 < b.nextVar)
    {y : ℕ → ℝ} (hy : b.IsValidModel y) :
    let r := b.mulPair p₁ p₂
    ∃ y' : ℕ → ℝ, r.2.IsBounded ∧ r.2.IsValidModel y' ∧
      (∀ u < b.nextVar, y' u = y u) ∧
      y' r.1.1 - y' r.1.2 = (y p₁.1 - y p₁.2) * (y p₂.1 - y p₂.2) ∧
      r.1.1 < r.2.nextVar ∧ r.1.2 < r.2.nextVar ∧ b.nextVar ≤ r.2.nextVar := by
  rcases freshMul_extends hb hp₁.1 hp₂.1 hy with ⟨y₁, hy₁, hframe₁, hval₁, hlt₁, hle₁⟩
  have hb₁ := freshMul_isBounded hb hp₁.1 hp₂.1
  rcases freshMul_extends hb₁ (lt_of_lt_of_le hp₁.2 hle₁) (lt_of_lt_of_le hp₂.2 hle₁) hy₁ with
    ⟨y₂, hy₂, hframe₂, hval₂, hlt₂, hle₂⟩
  have hb₂ := freshMul_isBounded hb₁ (lt_of_lt_of_le hp₁.2 hle₁) (lt_of_lt_of_le hp₂.2 hle₁)
  rcases freshAdd_extends hb₂ (lt_of_lt_of_le hlt₁ hle₂) hlt₂ hy₂ with
    ⟨y₃, hy₃, hframe₃, hval₃, hlt₃, hle₃⟩
  have hb₃ := freshAdd_isBounded hb₂ (lt_of_lt_of_le hlt₁ hle₂) hlt₂
  have hle13 : b.nextVar ≤ _ := le_trans hle₁ (le_trans hle₂ hle₃)
  rcases freshMul_extends hb₃ (lt_of_lt_of_le hp₁.1 hle13) (lt_of_lt_of_le hp₂.2 hle13) hy₃ with
    ⟨y₄, hy₄, hframe₄, hval₄, hlt₄, hle₄⟩
  have hb₄ := freshMul_isBounded hb₃ (lt_of_lt_of_le hp₁.1 hle13) (lt_of_lt_of_le hp₂.2 hle13)
  have hle14 : b.nextVar ≤ _ := le_trans hle13 hle₄
  rcases freshMul_extends hb₄ (lt_of_lt_of_le hp₁.2 hle14) (lt_of_lt_of_le hp₂.1 hle14) hy₄ with
    ⟨y₅, hy₅, hframe₅, hval₅, hlt₅, hle₅⟩
  have hb₅ := freshMul_isBounded hb₄ (lt_of_lt_of_le hp₁.2 hle14) (lt_of_lt_of_le hp₂.1 hle14)
  rcases freshAdd_extends hb₅ (lt_of_lt_of_le hlt₄ hle₅) hlt₅ hy₅ with
    ⟨y₆, hy₆, hframe₆, hval₆, hlt₆, hle₆⟩
  have hb₆ := freshAdd_isBounded hb₅ (lt_of_lt_of_le hlt₄ hle₅) hlt₅
  have hframe : ∀ u < b.nextVar, y₆ u = y u := by
    intro u hu
    rw [hframe₆ u (lt_of_lt_of_le hu (le_trans hle14 hle₅)),
      hframe₅ u (lt_of_lt_of_le hu hle14),
      hframe₄ u (lt_of_lt_of_le hu hle13),
      hframe₃ u (lt_of_lt_of_le hu (le_trans hle₁ hle₂)),
      hframe₂ u (lt_of_lt_of_le hu hle₁),
      hframe₁ u hu]
  have hy3_eq : y₆ (b.mulPair p₁ p₂).1.1 = y p₁.1 * y p₂.1 + y p₁.2 * y p₂.2 := by
    dsimp only [mulPair]
    rw [hframe₆ _ (lt_of_lt_of_le hlt₃ (le_trans hle₄ hle₅)),
      hframe₅ _ (lt_of_lt_of_le hlt₃ hle₄),
      hframe₄ _ hlt₃,
      hval₃,
      hframe₂ _ hlt₁, hval₁, hval₂,
      hframe₁ _ hp₁.2, hframe₁ _ hp₂.2]
  have hy6_eq : y₆ (b.mulPair p₁ p₂).1.2 = y p₁.1 * y p₂.2 + y p₁.2 * y p₂.1 := by
    dsimp only [mulPair]
    rw [hval₆, hframe₅ _ hlt₄, hval₄, hval₅,
      hframe₄ _ (lt_of_lt_of_le hp₁.2 hle13),
      hframe₄ _ (lt_of_lt_of_le hp₂.1 hle13),
      hframe₃ _ (lt_of_lt_of_le hp₁.1 (le_trans hle₁ hle₂)),
      hframe₃ _ (lt_of_lt_of_le hp₂.2 (le_trans hle₁ hle₂)),
      hframe₃ _ (lt_of_lt_of_le hp₁.2 (le_trans hle₁ hle₂)),
      hframe₃ _ (lt_of_lt_of_le hp₂.1 (le_trans hle₁ hle₂)),
      hframe₂ _ (lt_of_lt_of_le hp₁.1 hle₁),
      hframe₂ _ (lt_of_lt_of_le hp₂.2 hle₁),
      hframe₂ _ (lt_of_lt_of_le hp₁.2 hle₁),
      hframe₂ _ (lt_of_lt_of_le hp₂.1 hle₁),
      hframe₁ _ hp₁.1, hframe₁ _ hp₂.2, hframe₁ _ hp₁.2, hframe₁ _ hp₂.1]
  refine ⟨y₆, hb₆, hy₆, hframe, ?_,
    lt_of_lt_of_le hlt₃ (le_trans hle₄ (le_trans hle₅ hle₆)), hlt₆,
    le_trans hle14 (le_trans hle₅ hle₆)⟩
  rw [hy3_eq, hy6_eq]
  ring

lemma scalePair_spec (c : ℤ) {b : RawBuilder} (hb : b.IsBounded) {p : ℕ × ℕ}
    (hp : p.1 < b.nextVar ∧ p.2 < b.nextVar) {y : ℕ → ℝ} (hy : b.IsValidModel y)
    (hy0 : y 0 = 1) (hy1 : y 1 = 0) :
    let r := b.scalePair c p
    ∃ y' : ℕ → ℝ, r.2.IsBounded ∧ r.2.IsValidModel y' ∧
      (∀ u < b.nextVar, y' u = y u) ∧
      y' r.1.1 - y' r.1.2 = (c : ℝ) * (y p.1 - y p.2) ∧
      r.1.1 < r.2.nextVar ∧ r.1.2 < r.2.nextVar ∧ b.nextVar ≤ r.2.nextVar := by
  rcases natConst_spec c.natAbs hb hy hy0 hy1 with ⟨yc, hbc, hyc, hframec, hvalc, hltc, hlec⟩
  rcases freshMul_extends hbc (lt_of_lt_of_le hp.1 hlec) hltc hyc with
    ⟨y₁, hy₁, hframe₁, hval₁, hlt₁, hle₁⟩
  have hb₁ := freshMul_isBounded hbc (lt_of_lt_of_le hp.1 hlec) hltc
  rcases freshMul_extends hb₁ (lt_of_lt_of_le hp.2 (le_trans hlec hle₁))
    (lt_of_lt_of_le hltc hle₁) hy₁ with ⟨y₂, hy₂, hframe₂, hval₂, hlt₂, hle₂⟩
  have hb₂ := freshMul_isBounded hb₁ (lt_of_lt_of_le hp.2 (le_trans hlec hle₁))
    (lt_of_lt_of_le hltc hle₁)
  have hframe : ∀ u < b.nextVar, y₂ u = y u := by
    intro u hu
    rw [hframe₂ u (lt_of_lt_of_le hu (le_trans hlec hle₁)),
      hframe₁ u (lt_of_lt_of_le hu hlec), hframec u hu]
  have hva : y₂ ((natConst c.natAbs b).2.freshMul p.1 (natConst c.natAbs b).1).1 =
      y p.1 * (c.natAbs : ℝ) := by
    rw [hframe₂ _ hlt₁, hval₁, hframec _ hp.1, hvalc]
  have hvb : y₂ (((natConst c.natAbs b).2.freshMul p.1 (natConst c.natAbs b).1).2.freshMul
      p.2 (natConst c.natAbs b).1).1 = y p.2 * (c.natAbs : ℝ) := by
    rw [hval₂, hframe₁ _ (lt_of_lt_of_le hp.2 hlec), hframec _ hp.2,
      hframe₁ _ hltc, hvalc]
  dsimp only [scalePair]
  split_ifs with hc
  · refine ⟨y₂, hb₂, hy₂, hframe, ?_, hlt₂, lt_of_lt_of_le hlt₁ hle₂,
      le_trans hlec (le_trans hle₁ hle₂)⟩
    have habs : ((c.natAbs : ℕ) : ℝ) = -(c : ℝ) := by
      have hZ : ((c.natAbs : ℕ) : ℤ) = -c := Int.ofNat_natAbs_of_nonpos (le_of_lt hc)
      rw [← Int.cast_natCast, hZ, Int.cast_neg]
    rw [hvb, hva, habs]
    ring
  · refine ⟨y₂, hb₂, hy₂, hframe, ?_, lt_of_lt_of_le hlt₁ hle₂, hlt₂,
      le_trans hlec (le_trans hle₁ hle₂)⟩
    have habs : ((c.natAbs : ℕ) : ℝ) = (c : ℝ) := by
      have hZ : ((c.natAbs : ℕ) : ℤ) = c := Int.natAbs_of_nonneg (not_lt.mp hc)
      rw [← Int.cast_natCast, hZ]
    rw [hva, hvb, habs]
    ring

end RawBuilder

end Papers.arxiv_2603_19976
