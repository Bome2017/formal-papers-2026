module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Arnal, F. Casas, J. L. Ruiz-Benito,
   "Error bounds for the truncated Baker--Campbell--Hausdorff and Zassenhaus formulas in unitary
   problems", arXiv:2607.07692 (v1), https://arxiv.org/abs/2607.07692. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Ring.Basic

import Mathlib.Tactic.NoncommRing

/-!
# Iterated Adjoint Actions and Formal Lie Bracket Expressions

This module provides iterated adjoint operators `ad_X^k Y` and constructive syntactic Lie
bracket trees in two or `N` generators (`BinaryLieExpr` and `MultiLieExpr`), together with
homogeneous degree tracking, Jacobi-identity reduction to right-nested commutators, and
nonnegative rational linear combinations of commutator norms used in `arXiv:2607.07692v1`.

## Main declarations

* `Papers.arxiv_2607_07692.adPow`: iterated commutator `ad_X^k Y`.
* `Papers.arxiv_2607_07692.BinaryLieExpr`: formal Lie bracket trees in two generators `A, B`,
  with `deg`, `eval`, `adPowExpr`, and `toRightNested`.
* `Papers.arxiv_2607_07692.evalBinaryLieList`, `Papers.arxiv_2607_07692.evalBinaryNormComb`,
  `Papers.arxiv_2607_07692.evalBinaryPolyNormComb`,
  `Papers.arxiv_2607_07692.flattenPolyNormComb`: evaluation and triangle-inequality flattening of
  homogeneous degree-`j` commutator norm combinations.
* `Papers.arxiv_2607_07692.MultiLieExpr`, `Papers.arxiv_2607_07692.evalMultiLieList`,
  `Papers.arxiv_2607_07692.evalMultiNormComb`: formal Lie bracket trees in `N` generators.

## Source correspondence

* Formalizes the nested commutator and homogeneous Lie polynomial structures appearing in
  `BBCHZ.tex` Section 1, Section 2.3 (Corollary 1),
  Section 4, Section 5 (Corollary 2), and Section 6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07692

section SkewHelpers

/-- Commutators of skew-adjoint elements remain skew-adjoint. -/
theorem commutator_mem_skewAdjoint {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] {x y : 𝒜}
    (hx : x ∈ skewAdjoint 𝒜) (hy : y ∈ skewAdjoint 𝒜) :
    x * y - y * x ∈ skewAdjoint 𝒜 := by
  rw [skewAdjoint.mem_iff] at hx hy ⊢
  simp only [star_sub, star_mul, hx, hy, neg_mul, mul_neg, sub_neg_eq_add]
  abel

end SkewHelpers

section AdjointPower

/-- Iterated adjoint action `ad_X^k Y` in an associative ring, defined by `ad_X^0 Y = Y` and
`ad_X^(k+1) Y = X * ad_X^k Y - ad_X^k Y * X`. -/
def adPow {𝒜 : Type*} [Ring 𝒜] (X : 𝒜) : ℕ → 𝒜 → 𝒜
  | 0, Y => Y
  | k + 1, Y => X * adPow X k Y - adPow X k Y * X

/-- Definitional equation for `adPow`. -/
theorem adPow_def {𝒜 : Type*} [Ring 𝒜] (X : 𝒜) (k : ℕ) (Y : 𝒜) :
    adPow X k Y = Nat.rec Y (fun _ acc => X * acc - acc * X) k := by
  induction k with
  | zero => rw [adPow] ; rfl
  | succ k ih => rw [adPow, ih]

@[simp]
theorem adPow_zero {𝒜 : Type*} [Ring 𝒜] (X Y : 𝒜) : adPow X 0 Y = Y := by
  rw [adPow]

@[simp]
theorem adPow_succ {𝒜 : Type*} [Ring 𝒜] (X : 𝒜) (k : ℕ) (Y : 𝒜) :
    adPow X (k + 1) Y = X * adPow X k Y - adPow X k Y * X := by
  rw [adPow]

/-- Applying `ad_X^(k+1) Y` equals applying `ad_X^k` to `[X, Y]`. -/
theorem adPow_succ_right {𝒜 : Type*} [Ring 𝒜] (X : 𝒜) (k : ℕ) (Y : 𝒜) :
    adPow X (k + 1) Y = adPow X k (X * Y - Y * X) := by
  induction k with
  | zero => simp
  | succ k ih => rw [adPow_succ, ih, ← adPow_succ]

/-- Additive index law `ad_X^(m + n) Y = ad_X^m (ad_X^n Y)`. -/
theorem adPow_add {𝒜 : Type*} [Ring 𝒜] (X : 𝒜) (m n : ℕ) (Y : 𝒜) :
    adPow X (m + n) Y = adPow X m (adPow X n Y) := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, adPow_succ, ih]

/-- Self-commutator vanishes for all `k ≥ 1`: `ad_X^k X = 0`. -/
theorem adPow_self {𝒜 : Type*} [Ring 𝒜] (X : 𝒜) (k : ℕ) :
    adPow X (k + 1) X = 0 := by
  rw [adPow_succ_right, sub_self]
  induction k with
  | zero => simp
  | succ k ih => simp [adPow_succ, ih]

@[simp]
theorem adPow_zero_right {𝒜 : Type*} [Ring 𝒜] (X : 𝒜) (k : ℕ) :
    adPow X k 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [adPow_succ, ih]

@[simp]
theorem adPow_add_right {𝒜 : Type*} [Ring 𝒜] (X : 𝒜) (k : ℕ) (Y Z : 𝒜) :
    adPow X k (Y + Z) = adPow X k Y + adPow X k Z := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [adPow_succ, ih, mul_add, add_mul]
    abel

@[simp]
theorem adPow_sub_right {𝒜 : Type*} [Ring 𝒜] (X : 𝒜) (k : ℕ) (Y Z : 𝒜) :
    adPow X k (Y - Z) = adPow X k Y - adPow X k Z := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [adPow_succ, ih, mul_sub, sub_mul]
    abel

@[simp]
theorem adPow_neg_right {𝒜 : Type*} [Ring 𝒜] (X : 𝒜) (k : ℕ) (Y : 𝒜) :
    adPow X k (-Y) = -adPow X k Y := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [adPow_succ, ih, mul_neg, neg_mul]
    abel

@[simp]
theorem adPow_smul_right {R 𝒜 : Type*} [CommRing R] [Ring 𝒜] [Algebra R 𝒜]
    (r : R) (X : 𝒜) (k : ℕ) (Y : 𝒜) :
    adPow X k (r • Y) = r • adPow X k Y := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [adPow_succ, ih, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

@[simp]
theorem adPow_smul_left {R 𝒜 : Type*} [CommRing R] [Ring 𝒜] [Algebra R 𝒜]
    (r : R) (X : 𝒜) (k : ℕ) (Y : 𝒜) :
    adPow (r • X) k Y = r ^ k • adPow X k Y := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [adPow_succ, ih, pow_succ, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, ← smul_sub, mul_comm r (r ^ k)]

theorem adPow_mem_skewAdjoint {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] {X Y : 𝒜}
    (hX : X ∈ skewAdjoint 𝒜) (hY : Y ∈ skewAdjoint 𝒜) (k : ℕ) :
    adPow X k Y ∈ skewAdjoint 𝒜 := by
  induction k with
  | zero => exact hY
  | succ k ih => exact commutator_mem_skewAdjoint hX ih

end AdjointPower

section BinaryLie

/-- Formal Lie bracket tree in two generators `A` and `B`. -/
inductive BinaryLieExpr : Type
  | genA : BinaryLieExpr
  | genB : BinaryLieExpr
  | bracket : BinaryLieExpr → BinaryLieExpr → BinaryLieExpr
  deriving DecidableEq, Repr

namespace BinaryLieExpr

/-- Homogeneous degree (number of generator occurrences `A` and `B`) of a Lie bracket tree. -/
def deg : BinaryLieExpr → ℕ
  | genA => 1
  | genB => 1
  | bracket e₁ e₂ => e₁.deg + e₂.deg

@[simp] theorem deg_genA : deg genA = 1 := by rw [deg]
@[simp] theorem deg_genB : deg genB = 1 := by rw [deg]
@[simp] theorem deg_bracket (e₁ e₂ : BinaryLieExpr) :
    deg (bracket e₁ e₂) = e₁.deg + e₂.deg := by rw [deg]

/-- Evaluates a formal Lie bracket tree at elements `A, B` of an associative ring. -/
def eval {𝒜 : Type*} [Ring 𝒜] (A B : 𝒜) : BinaryLieExpr → 𝒜
  | genA => A
  | genB => B
  | bracket e₁ e₂ => e₁.eval A B * e₂.eval A B - e₂.eval A B * e₁.eval A B

@[simp] theorem eval_genA {𝒜 : Type*} [Ring 𝒜] (A B : 𝒜) : eval A B genA = A := by rw [eval]
@[simp] theorem eval_genB {𝒜 : Type*} [Ring 𝒜] (A B : 𝒜) : eval A B genB = B := by rw [eval]
@[simp] theorem eval_bracket {𝒜 : Type*} [Ring 𝒜] (A B : 𝒜) (e₁ e₂ : BinaryLieExpr) :
    eval A B (bracket e₁ e₂) = e₁.eval A B * e₂.eval A B - e₂.eval A B * e₁.eval A B := by
  rw [eval]

/-- Evaluating a Lie bracket tree on skew-adjoint elements produces a skew-adjoint element. -/
theorem eval_mem_skewAdjoint {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) (e : BinaryLieExpr) :
    e.eval A B ∈ skewAdjoint 𝒜 := by
  induction e with
  | genA => exact hA
  | genB => exact hB
  | bracket e₁ e₂ ih₁ ih₂ => exact commutator_mem_skewAdjoint ih₁ ih₂

/-- Syntactic iterated bracket `ad_{e₁}^k e₂`. -/
def adPowExpr : ℕ → BinaryLieExpr → BinaryLieExpr → BinaryLieExpr
  | 0, _, e₂ => e₂
  | k + 1, e₁, e₂ => bracket e₁ (adPowExpr k e₁ e₂)

@[simp] theorem adPowExpr_zero (e₁ e₂ : BinaryLieExpr) : adPowExpr 0 e₁ e₂ = e₂ := by
  rw [adPowExpr]

@[simp] theorem adPowExpr_succ (k : ℕ) (e₁ e₂ : BinaryLieExpr) :
    adPowExpr (k + 1) e₁ e₂ = bracket e₁ (adPowExpr k e₁ e₂) := by
  rw [adPowExpr]

@[simp]
theorem deg_adPowExpr (k : ℕ) (e₁ e₂ : BinaryLieExpr) :
    (adPowExpr k e₁ e₂).deg = k * e₁.deg + e₂.deg := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [adPowExpr_succ, deg_bracket, ih, Nat.succ_mul]
    omega

@[simp]
theorem eval_adPowExpr {𝒜 : Type*} [Ring 𝒜] (A B : 𝒜) (k : ℕ) (e₁ e₂ : BinaryLieExpr) :
    (adPowExpr k e₁ e₂).eval A B = adPow (e₁.eval A B) k (e₂.eval A B) := by
  induction k with
  | zero => simp
  | succ k ih => simp [adPowExpr_succ, ih]

/-- Non-empty generator word representing a right-nested commutator
`[V₁, [V₂, ..., [V_{n-1}, V_n]...]]`, where `true` denotes `A` and `false` denotes `B`. -/
structure RightNestedWord : Type where
  /-- Leading generator (`true` for `A`, `false` for `B`). -/
  head : Bool
  /-- Remaining generators in right-nested order. -/
  tail : List Bool
  deriving DecidableEq, Repr

/-- Length (number of generators) of a right-nested commutator word. -/
def RightNestedWord.len (w : RightNestedWord) : ℕ := 1 + w.tail.length

theorem RightNestedWord.len_def (w : RightNestedWord) :
    w.len = 1 + w.tail.length := by
  rw [RightNestedWord.len]

/-- Evaluates a non-empty generator list as a right-nested commutator. -/
def evalRightNestedTail {𝒜 : Type*} [Ring 𝒜] (A B : 𝒜) (b : Bool) : List Bool → 𝒜
  | [] => if b then A else B
  | b' :: rest =>
    let x := if b then A else B
    let y := evalRightNestedTail A B b' rest
    x * y - y * x

@[simp]
theorem evalRightNestedTail_nil {𝒜 : Type*} [Ring 𝒜] (A B : 𝒜) (b : Bool) :
    evalRightNestedTail A B b [] = if b then A else B := by
  rw [evalRightNestedTail]

@[simp]
theorem evalRightNestedTail_cons {𝒜 : Type*} [Ring 𝒜] (A B : 𝒜) (b b' : Bool)
    (rest : List Bool) :
    evalRightNestedTail A B b (b' :: rest) =
      (if b then A else B) * evalRightNestedTail A B b' rest -
        evalRightNestedTail A B b' rest * (if b then A else B) := by
  rw [evalRightNestedTail]

/-- Evaluates a right-nested commutator `[V₁, [V₂, ..., [V_{n-1}, V_n]...]]`. -/
def RightNestedWord.eval {𝒜 : Type*} [Ring 𝒜] (A B : 𝒜) (w : RightNestedWord) : 𝒜 :=
  evalRightNestedTail A B w.head w.tail

@[simp]
theorem RightNestedWord.eval_mk {𝒜 : Type*} [Ring 𝒜] (A B : 𝒜) (b : Bool) (t : List Bool) :
    RightNestedWord.eval A B ⟨b, t⟩ = evalRightNestedTail A B b t := by
  rw [RightNestedWord.eval]

private def bracketRightNestedAux (b : Bool) (rest : List Bool) (Z : RightNestedWord) :
    List (ℤ × RightNestedWord) :=
  match rest with
  | [] => [(1, ⟨b, Z.head :: Z.tail⟩)]
  | b' :: rest' =>
    let t₁ := (bracketRightNestedAux b' rest' Z).map fun (c, w) => (c, ⟨b, w.head :: w.tail⟩)
    let t₂ := (bracketRightNestedAux b' rest' ⟨b, Z.head :: Z.tail⟩).map fun (c, w) => (-c, w)
    t₁ ++ t₂

private theorem bracketRightNestedAux_len (b : Bool) (rest : List Bool) (Z : RightNestedWord) :
    ∀ p ∈ bracketRightNestedAux b rest Z, p.2.len = 1 + rest.length + Z.len := by
  induction rest generalizing b Z with
  | nil =>
    intro p hp
    rw [bracketRightNestedAux] at hp
    simp only [List.mem_singleton] at hp
    rcases hp with rfl
    simp [RightNestedWord.len_def]
    omega
  | cons b' rest' ih =>
    intro p hp
    rw [bracketRightNestedAux] at hp
    simp only [List.mem_append, List.mem_map] at hp
    rcases hp with ⟨⟨c, w⟩, hw, rfl⟩ | ⟨⟨c, w⟩, hw, rfl⟩
    · have hwlen := ih b' Z (c, w) hw
      simp only [RightNestedWord.len_def, List.length_cons] at hwlen ⊢
      omega
    · have hwlen := ih b' ⟨b, Z.head :: Z.tail⟩ (c, w) hw
      simp only [RightNestedWord.len_def, List.length_cons] at hwlen ⊢
      omega

private theorem zsmul_list_sum {𝒜 : Type*} [Ring 𝒜]
    (l : List (ℤ × RightNestedWord)) (f : RightNestedWord → 𝒜) (z : ℤ) :
    (l.map fun x => (z * x.1) • f x.2).sum = z • (l.map fun x => x.1 • f x.2).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, smul_add]
    rw [ih, mul_smul]

private theorem bracketRightNestedAux_eval_cons_head {𝒜 : Type*} [Ring 𝒜] (A B : 𝒜)
    (b : Bool) (l : List (ℤ × RightNestedWord)) :
    (l.map fun x => x.1 • RightNestedWord.eval A B ⟨b, x.2.head :: x.2.tail⟩).sum =
      (if b then A else B) * (l.map fun p => p.1 • p.2.eval A B).sum -
        (l.map fun p => p.1 • p.2.eval A B).sum * (if b then A else B) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, RightNestedWord.eval_mk, evalRightNestedTail_cons, RightNestedWord.eval]
    simp only [zsmul_eq_mul, Int.cast_comm, mul_add, add_mul, mul_assoc, sub_eq_add_neg, mul_neg]
    abel

private theorem bracketRightNestedAux_eval {𝒜 : Type*} [Ring 𝒜] (A B : 𝒜)
    (b : Bool) (rest : List Bool) (Z : RightNestedWord) :
    ((bracketRightNestedAux b rest Z).map fun p => p.1 • p.2.eval A B).sum =
      evalRightNestedTail A B b rest * Z.eval A B -
        Z.eval A B * evalRightNestedTail A B b rest := by
  induction rest generalizing b Z with
  | nil =>
    rw [bracketRightNestedAux]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul,
      RightNestedWord.eval_mk, evalRightNestedTail_cons, evalRightNestedTail_nil]
    rw [RightNestedWord.eval]
  | cons b' rest' ih =>
    rw [bracketRightNestedAux]
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
    have ih1 := ih b' Z
    have ih2 := ih b' ⟨b, Z.head :: Z.tail⟩
    have hneg : ((bracketRightNestedAux b' rest' ⟨b, Z.head :: Z.tail⟩).map
        fun x => (-x.1) • x.2.eval A B).sum =
        -((bracketRightNestedAux b' rest' ⟨b, Z.head :: Z.tail⟩).map
          fun p => p.1 • p.2.eval A B).sum := by
      have h1 := zsmul_list_sum (bracketRightNestedAux b' rest' ⟨b, Z.head :: Z.tail⟩)
        (RightNestedWord.eval A B) (-1)
      simpa using h1
    rw [bracketRightNestedAux_eval_cons_head, hneg, ih1, ih2]
    simp only [evalRightNestedTail_cons, RightNestedWord.eval_mk]
    rw [RightNestedWord.eval]
    noncomm_ring

/-- Rewrites any `BinaryLieExpr` as a `ℤ`-linear combination of right-nested commutators of the
same degree via the Jacobi identity. -/
def toRightNested : BinaryLieExpr → List (ℤ × RightNestedWord)
  | genA => [(1, ⟨true, []⟩)]
  | genB => [(1, ⟨false, []⟩)]
  | bracket e₁ e₂ =>
    (e₁.toRightNested).flatMap fun (c₁, w₁) =>
      (e₂.toRightNested).flatMap fun (c₂, w₂) =>
        (bracketRightNestedAux w₁.head w₁.tail w₂).map fun (c₃, w₃) => (c₁ * c₂ * c₃, w₃)

/-- Every right-nested commutator in `e.toRightNested` has exact length `e.deg`. -/
theorem toRightNested_len (e : BinaryLieExpr) :
    ∀ p ∈ e.toRightNested, p.2.len = e.deg := by
  induction e with
  | genA =>
    intro p hp
    rw [toRightNested] at hp
    simp only [List.mem_singleton] at hp
    rcases hp with rfl
    simp [RightNestedWord.len_def]
  | genB =>
    intro p hp
    rw [toRightNested] at hp
    simp only [List.mem_singleton] at hp
    rcases hp with rfl
    simp [RightNestedWord.len_def]
  | bracket e₁ e₂ ih₁ ih₂ =>
    intro p hp
    rw [toRightNested] at hp
    simp only [List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨⟨c₁, w₁⟩, hw₁, ⟨c₂, w₂⟩, hw₂, ⟨c₃, w₃⟩, hw₃, rfl⟩
    have h1 := ih₁ (c₁, w₁) hw₁
    have h2 := ih₂ (c₂, w₂) hw₂
    have h3 := bracketRightNestedAux_len w₁.head w₁.tail w₂ (c₃, w₃) hw₃
    simp only [RightNestedWord.len_def] at h1 h2 h3
    simp only [deg_bracket, RightNestedWord.len_def]
    omega

private theorem toRightNested_flatMap_right {𝒜 : Type*} [Ring 𝒜] (A B : 𝒜)
    (c₁ : ℤ) (w₁ : RightNestedWord) (l₂ : List (ℤ × RightNestedWord)) :
    ((l₂.flatMap fun (c₂, w₂) =>
        (bracketRightNestedAux w₁.head w₁.tail w₂).map fun (c₃, w₃) => (c₁ * c₂ * c₃, w₃)).map
      fun p => p.1 • p.2.eval A B).sum =
      (c₁ • w₁.eval A B) * (l₂.map fun p => p.1 • p.2.eval A B).sum -
        (l₂.map fun p => p.1 • p.2.eval A B).sum * (c₁ • w₁.eval A B) := by
  induction l₂ with
  | nil => simp
  | cons hd₂ tl₂ ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, List.map_map, Function.comp_def]
    rw [ih]
    have h1 : (List.map (fun x => (c₁ * hd₂.1 * x.1) • x.2.eval A B)
        (bracketRightNestedAux w₁.head w₁.tail hd₂.2)).sum =
        (c₁ * hd₂.1) •
          ((bracketRightNestedAux w₁.head w₁.tail hd₂.2).map fun x => x.1 • x.2.eval A B).sum :=
      zsmul_list_sum (bracketRightNestedAux w₁.head w₁.tail hd₂.2)
        (RightNestedWord.eval A B) (c₁ * hd₂.1)
    rw [h1, bracketRightNestedAux_eval]
    simp only [RightNestedWord.eval, mul_smul, smul_sub, smul_mul_assoc, mul_smul_comm,
      mul_add, add_mul, smul_add]
    rw [smul_comm c₁ hd₂.1]
    abel

private theorem toRightNested_flatMap_both {𝒜 : Type*} [Ring 𝒜] (A B : 𝒜)
    (l₁ l₂ : List (ℤ × RightNestedWord)) :
    ((l₁.flatMap fun (c₁, w₁) =>
        l₂.flatMap fun (c₂, w₂) =>
          (bracketRightNestedAux w₁.head w₁.tail w₂).map fun (c₃, w₃) => (c₁ * c₂ * c₃, w₃)).map
      fun p => p.1 • p.2.eval A B).sum =
      (l₁.map fun p => p.1 • p.2.eval A B).sum * (l₂.map fun p => p.1 • p.2.eval A B).sum -
        (l₂.map fun p => p.1 • p.2.eval A B).sum * (l₁.map fun p => p.1 • p.2.eval A B).sum := by
  induction l₁ with
  | nil => simp
  | cons hd₁ tl₁ ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons]
    rw [toRightNested_flatMap_right, ih]
    noncomm_ring

/-- Evaluating the Jacobi right-nested expansion equals `e.eval A B`. -/
theorem toRightNested_eval {𝒜 : Type*} [Ring 𝒜] (A B : 𝒜) (e : BinaryLieExpr) :
    ((e.toRightNested).map fun p => p.1 • p.2.eval A B).sum = e.eval A B := by
  induction e with
  | genA =>
    rw [toRightNested]
    simp [RightNestedWord.eval]
  | genB =>
    rw [toRightNested]
    simp [RightNestedWord.eval]
  | bracket e₁ e₂ ih₁ ih₂ =>
    rw [toRightNested, eval_bracket, toRightNested_flatMap_both, ih₁, ih₂]

end BinaryLieExpr

/-- Evaluates a `ℚ`-linear combination of formal Lie bracket trees at `(A, B)`. -/
noncomputable def evalBinaryLieList {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (L : List (ℚ × BinaryLieExpr)) (A B : 𝒜) : 𝒜 :=
  (L.map fun p => (p.1 : ℝ) • p.2.eval A B).sum

/-- Definitional equation for `evalBinaryLieList`. -/
theorem evalBinaryLieList_def {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (L : List (ℚ × BinaryLieExpr)) (A B : 𝒜) :
    evalBinaryLieList L A B = (L.map fun p => (p.1 : ℝ) • p.2.eval A B).sum := by
  rw [evalBinaryLieList]

/-- Evaluates a nonnegative rational linear combination of norms of nested commutators. -/
noncomputable def evalBinaryNormComb {𝒜 : Type*} [NormedRing 𝒜]
    (T : List (ℚ × BinaryLieExpr)) (A B : 𝒜) : ℝ :=
  (T.map fun p => (p.1 : ℝ) * ‖p.2.eval A B‖).sum

/-- Definitional equation for `evalBinaryNormComb`. -/
theorem evalBinaryNormComb_def {𝒜 : Type*} [NormedRing 𝒜]
    (T : List (ℚ × BinaryLieExpr)) (A B : 𝒜) :
    evalBinaryNormComb T A B = (T.map fun p => (p.1 : ℝ) * ‖p.2.eval A B‖).sum := by
  rw [evalBinaryNormComb]

/-- Evaluates a nonnegative rational linear combination of norms of Lie polynomials. -/
noncomputable def evalBinaryPolyNormComb {𝒜 : Type*} [NormedRing 𝒜] [Algebra ℝ 𝒜]
    (B : List (ℚ × List (ℚ × BinaryLieExpr))) (A Bop : 𝒜) : ℝ :=
  (B.map fun b => (b.1 : ℝ) * ‖evalBinaryLieList b.2 A Bop‖).sum

/-- Definitional equation for `evalBinaryPolyNormComb`. -/
theorem evalBinaryPolyNormComb_def {𝒜 : Type*} [NormedRing 𝒜] [Algebra ℝ 𝒜]
    (B : List (ℚ × List (ℚ × BinaryLieExpr))) (A Bop : 𝒜) :
    evalBinaryPolyNormComb B A Bop =
      (B.map fun b => (b.1 : ℝ) * ‖evalBinaryLieList b.2 A Bop‖).sum := by
  rw [evalBinaryPolyNormComb]

/-- Flattens a linear combination of Lie-polynomial norms into a linear combination of individual
nested-commutator norms via the triangle inequality. -/
def flattenPolyNormComb
    (B : List (ℚ × List (ℚ × BinaryLieExpr))) : List (ℚ × BinaryLieExpr) :=
  B.flatMap fun b => b.2.map fun p => (b.1 * |p.1|, p.2)

private theorem norm_sum_list_le {E : Type*} [SeminormedAddCommGroup E] (l : List E) :
    ‖l.sum‖ ≤ (l.map norm).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le hd tl.sum).trans (add_le_add le_rfl ih)

/-- Triangle-inequality bound comparing `evalBinaryPolyNormComb` and its flattened commutator-norm
expansion `flattenPolyNormComb`. -/
theorem evalBinaryPolyNormComb_le_flatten {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (B : List (ℚ × List (ℚ × BinaryLieExpr))) (hB : ∀ b ∈ B, 0 ≤ b.1) (A Bop : 𝒜) :
    evalBinaryPolyNormComb B A Bop ≤ evalBinaryNormComb (flattenPolyNormComb B) A Bop := by
  induction B with
  | nil => simp [evalBinaryPolyNormComb_def, flattenPolyNormComb, evalBinaryNormComb_def]
  | cons hd tl ih =>
    have hhd : 0 ≤ hd.1 := hB hd List.mem_cons_self
    have htl : ∀ b ∈ tl, 0 ≤ b.1 := fun b hb => hB b (List.mem_cons_of_mem hd hb)
    simp only [evalBinaryPolyNormComb_def, evalBinaryNormComb_def, flattenPolyNormComb,
      List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    refine add_le_add ?_ (by simpa [evalBinaryPolyNormComb_def, flattenPolyNormComb,
      evalBinaryNormComb_def] using ih htl)
    have hinner : ‖evalBinaryLieList hd.2 A Bop‖ ≤
        (hd.2.map fun p => (|p.1| : ℝ) * ‖p.2.eval A Bop‖).sum := by
      rw [evalBinaryLieList_def]
      refine (norm_sum_list_le _).trans_eq ?_
      simp only [List.map_map, Function.comp_def, norm_smul, Real.norm_eq_abs]
    have hmul := mul_le_mul_of_nonneg_left hinner (Rat.cast_nonneg.mpr hhd)
    refine hmul.trans_eq ?_
    clear hinner hmul
    induction hd.2 with
    | nil => simp
    | cons p ps ihp =>
      simp only [List.map_cons, List.sum_cons, mul_add, ihp, Rat.cast_mul, Rat.cast_abs,
        mul_assoc]

/-- `flattenPolyNormComb` preserves nonnegativity of scalar coefficients and homogeneous degree. -/
theorem flattenPolyNormComb_mem {d : ℕ}
    (B : List (ℚ × List (ℚ × BinaryLieExpr)))
    (hB : ∀ b ∈ B, 0 ≤ b.1 ∧ ∀ p ∈ b.2, p.2.deg = d) :
    ∀ p ∈ flattenPolyNormComb B, 0 ≤ p.1 ∧ p.2.deg = d := by
  intro p hp
  rw [flattenPolyNormComb] at hp
  simp only [List.mem_flatMap, List.mem_map] at hp
  rcases hp with ⟨b, hb, q, hq, rfl⟩
  have hb' := hB b hb
  exact ⟨mul_nonneg hb'.1 (abs_nonneg q.1), hb'.2 q hq⟩

end BinaryLie

section MultiLie

/-- Formal Lie bracket tree in `N` generators `A₁, ..., A_N`. -/
inductive MultiLieExpr (N : ℕ) : Type
  | gen : Fin N → MultiLieExpr N
  | bracket : MultiLieExpr N → MultiLieExpr N → MultiLieExpr N
  deriving DecidableEq, Repr

namespace MultiLieExpr

/-- Homogeneous degree (number of generator occurrences) of an `N`-generator Lie bracket tree. -/
def deg {N : ℕ} : MultiLieExpr N → ℕ
  | gen _ => 1
  | bracket e₁ e₂ => e₁.deg + e₂.deg

@[simp] theorem deg_gen {N : ℕ} (i : Fin N) : deg (gen i) = 1 := by rw [deg]
@[simp] theorem deg_bracket {N : ℕ} (e₁ e₂ : MultiLieExpr N) :
    deg (bracket e₁ e₂) = e₁.deg + e₂.deg := by rw [deg]

/-- Evaluates an `N`-generator Lie bracket tree at an `N`-tuple of ring elements. -/
def eval {N : ℕ} {𝒜 : Type*} [Ring 𝒜] (A : Fin N → 𝒜) : MultiLieExpr N → 𝒜
  | gen i => A i
  | bracket e₁ e₂ => e₁.eval A * e₂.eval A - e₂.eval A * e₁.eval A

@[simp] theorem eval_gen {N : ℕ} {𝒜 : Type*} [Ring 𝒜] (A : Fin N → 𝒜) (i : Fin N) :
    eval A (gen i) = A i := by rw [eval]

@[simp] theorem eval_bracket {N : ℕ} {𝒜 : Type*} [Ring 𝒜] (A : Fin N → 𝒜)
    (e₁ e₂ : MultiLieExpr N) :
    eval A (bracket e₁ e₂) = e₁.eval A * e₂.eval A - e₂.eval A * e₁.eval A := by
  rw [eval]

/-- Evaluating an `N`-generator Lie bracket tree on skew-adjoint elements yields a skew-adjoint
element. -/
theorem eval_mem_skewAdjoint {N : ℕ} {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] {A : Fin N → 𝒜}
    (hA : ∀ i, A i ∈ skewAdjoint 𝒜) (e : MultiLieExpr N) :
    e.eval A ∈ skewAdjoint 𝒜 := by
  induction e with
  | gen i => exact hA i
  | bracket e₁ e₂ ih₁ ih₂ => exact commutator_mem_skewAdjoint ih₁ ih₂

/-- Syntactic iterated bracket `ad_{e₁}^k e₂` in `N` generators. -/
def adPowExpr {N : ℕ} : ℕ → MultiLieExpr N → MultiLieExpr N → MultiLieExpr N
  | 0, _, e₂ => e₂
  | k + 1, e₁, e₂ => bracket e₁ (adPowExpr k e₁ e₂)

@[simp] theorem adPowExpr_zero {N : ℕ} (e₁ e₂ : MultiLieExpr N) :
    adPowExpr 0 e₁ e₂ = e₂ := by rw [adPowExpr]

@[simp] theorem adPowExpr_succ {N : ℕ} (k : ℕ) (e₁ e₂ : MultiLieExpr N) :
    adPowExpr (k + 1) e₁ e₂ = bracket e₁ (adPowExpr k e₁ e₂) := by rw [adPowExpr]

@[simp]
theorem deg_adPowExpr {N : ℕ} (k : ℕ) (e₁ e₂ : MultiLieExpr N) :
    (adPowExpr k e₁ e₂).deg = k * e₁.deg + e₂.deg := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [adPowExpr_succ, deg_bracket, ih, Nat.succ_mul]
    omega

@[simp]
theorem eval_adPowExpr {N : ℕ} {𝒜 : Type*} [Ring 𝒜] (A : Fin N → 𝒜)
    (k : ℕ) (e₁ e₂ : MultiLieExpr N) :
    (adPowExpr k e₁ e₂).eval A = adPow (e₁.eval A) k (e₂.eval A) := by
  induction k with
  | zero => simp
  | succ k ih => simp [adPowExpr_succ, ih]

end MultiLieExpr

/-- Evaluates a `ℚ`-linear combination of `N`-generator Lie bracket trees. -/
noncomputable def evalMultiLieList {N : ℕ} {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (L : List (ℚ × MultiLieExpr N)) (A : Fin N → 𝒜) : 𝒜 :=
  (L.map fun p => (p.1 : ℝ) • p.2.eval A).sum

/-- Definitional equation for `evalMultiLieList`. -/
theorem evalMultiLieList_def {N : ℕ} {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (L : List (ℚ × MultiLieExpr N)) (A : Fin N → 𝒜) :
    evalMultiLieList L A = (L.map fun p => (p.1 : ℝ) • p.2.eval A).sum := by
  rw [evalMultiLieList]

/-- Evaluates a nonnegative rational linear combination of norms of `N`-generator nested
commutators. -/
noncomputable def evalMultiNormComb {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜]
    (T : List (ℚ × MultiLieExpr N)) (A : Fin N → 𝒜) : ℝ :=
  (T.map fun p => (p.1 : ℝ) * ‖p.2.eval A‖).sum

/-- Definitional equation for `evalMultiNormComb`. -/
theorem evalMultiNormComb_def {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜]
    (T : List (ℚ × MultiLieExpr N)) (A : Fin N → 𝒜) :
    evalMultiNormComb T A = (T.map fun p => (p.1 : ℝ) * ‖p.2.eval A‖).sum := by
  rw [evalMultiNormComb]

end MultiLie

end Papers.arxiv_2607_07692
