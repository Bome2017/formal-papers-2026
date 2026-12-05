module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kratsch, "A faster polynomial-space
   algorithm for Hamiltonian cycle parameterized by treedepth", arXiv:2603.24492v1,
   https://arxiv.org/abs/2603.24492v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24492.TreePolynomials
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncated 4-variate integer polynomial arithmetic in polynomial time

This file implements truncated dense arithmetic for 4-variate integer polynomials
`ℤ[x, y, z, ω]` bounded by degree limits `D = ((dX, dY), (dZ, dW))`, encoded as flat lists of
binary sign-magnitude integers (`encList encIntBin`) indexed in lexicographic order. It provides:

* Exact semantic agreement (`PolyAgrees`) between dense truncated operations and `MvPolynomial`
  arithmetic (`TreePolynomials.lean`) on all monomials `x^a y^b z^c ω^d` with
  `(a, b, c, d) ≤ (dX, dY, dZ, dW)`.
* Explicit bit-length bounds (`PolyBoundedBits` and `length_encList_of_polyBoundedBits`) ensuring
  polynomial encoded state sizes inside Algorithm 1 (`ComputeP`).
* Multi-tape Turing machine polynomial-time certificates (`ComputableInPolyTime`) for every
  polynomial operation.

## Main definitions

* `Papers.«arxiv-2603.24492».PolyDims`, `encPolyDims`, `dimsSize`, `polyIdx`, `polyOfFn`,
  `polyCoeff`: truncated 4-variate grid dimensions, encoding, indexing, and constructor.
* `Papers.«arxiv-2603.24492».polyZero`, `polyOne`, `polyNeg`, `polyAdd`, `polyMulOneAddZ`,
  `polyMulBackEdge`, `polyMul`: truncated polynomial operations.
* `Papers.«arxiv-2603.24492».PolyAgrees`, `PolyBoundedBits`: semantic and bit-size invariants.

## Main results

* `Papers.«arxiv-2603.24492».polyAgrees_zero`, `polyAgrees_one`, `polyAgrees_neg`,
  `polyAgrees_add`, `polyAgrees_mulOneAddZ`, `polyAgrees_mulBackEdge_of_cap`, `polyAgrees_mul`:
  exact algebraic correspondence with `MvPolynomial (Fin 4) ℤ`.
* `Papers.«arxiv-2603.24492».polyCoeff_polyTime`, `polyZero_polyTime`, `polyOne_polyTime`,
  `polyNeg_polyTime`, `polyAdd_polyTime`, `polyMulOneAddZ_polyTime`, `polyMulBackEdge_polyTime`,
  `polyMul_polyTime`: polynomial-time Turing machine certificates.
* `Papers.«arxiv-2603.24492».length_encList_of_polyBoundedBits`: encoded length bound from a
  per-coefficient bit-length bound.
-/

public section

namespace Papers.arxiv_2603_24492

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Grid dimensions, indexing, and flat dense representation -/

/-- Truncation degree bounds `((dX, dY), (dZ, dW))` for polynomials in `ℤ[x, y, z, ω]`. -/
abbrev PolyDims := (ℕ × ℕ) × (ℕ × ℕ)

/-- Unary encoding of `PolyDims`, so polynomial sizes are polynomial in the encoded dimensions. -/
abbrev encPolyDims : PolyDims ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encUnary encUnary)

/-- Total number of monomial entries `(dX + 1)(dY + 1)(dZ + 1)(dW + 1)` in the truncated grid. -/
@[expose]
def dimsSize (D : PolyDims) : ℕ :=
  (D.1.1 + 1) * (D.1.2 + 1) * (D.2.1 + 1) * (D.2.2 + 1)

/-- Polynomial upper bound on `dimsSize D` in terms of `(encPolyDims D).length`. -/
theorem dimsSize_le_pow_enc (D : PolyDims) :
    dimsSize D ≤ ((encPolyDims D).length + 1) ^ 4 := by
  have hlen : (encPolyDims D).length =
      2 * (2 * D.1.1 + 1 + D.1.2) + 1 + (2 * D.2.1 + 1 + D.2.2) := by
    simp [encPolyDims, encUnary_apply]
  have h1 : D.1.1 + 1 ≤ (encPolyDims D).length + 1 := by omega
  have h2 : D.1.2 + 1 ≤ (encPolyDims D).length + 1 := by omega
  have h3 : D.2.1 + 1 ≤ (encPolyDims D).length + 1 := by omega
  have h4 : D.2.2 + 1 ≤ (encPolyDims D).length + 1 := by omega
  unfold dimsSize
  calc (D.1.1 + 1) * (D.1.2 + 1) * (D.2.1 + 1) * (D.2.2 + 1)
      ≤ ((encPolyDims D).length + 1) * ((encPolyDims D).length + 1) *
          ((encPolyDims D).length + 1) * ((encPolyDims D).length + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
    _ = ((encPolyDims D).length + 1) ^ 4 := by ring

/-- Lexicographic flat index of monomial `(a, b, c, d)` inside the grid of dimensions `D`. -/
@[expose]
def polyIdx (D : PolyDims) (a b c d : ℕ) : ℕ :=
  ((a * (D.1.2 + 1) + b) * (D.2.1 + 1) + c) * (D.2.2 + 1) + d

/-- Build a dense truncated polynomial table of dimensions `D` from a coefficient function. -/
@[expose]
def polyOfFn (D : PolyDims) (f : ℕ → ℕ → ℕ → ℕ → ℤ) : List ℤ :=
  (List.range (D.1.1 + 1)).flatMap fun a =>
    (List.range (D.1.2 + 1)).flatMap fun b =>
      (List.range (D.2.1 + 1)).flatMap fun c =>
        (List.range (D.2.2 + 1)).map fun d => f a b c d

/-- Read the `(a, b, c, d)` coefficient from a dense table `p`, returning `0` out of range. -/
@[expose]
def polyCoeff (D : PolyDims) (p : List ℤ) (a b c d : ℕ) : ℤ :=
  if decide (a ≤ D.1.1) && decide (b ≤ D.1.2) && decide (c ≤ D.2.1) && decide (d ≤ D.2.2) then
    p.getD (polyIdx D a b c d) 0
  else 0

/-- Helper: length of a `flatMap` over `List.range n` with constant inner list length `m`. -/
private theorem length_flatMap_range {α : Type*} (n m : ℕ) (g : ℕ → List α)
    (hg : ∀ k < n, (g k).length = m) :
    ((List.range n).flatMap g).length = n * m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih (fun k hk => hg k (Nat.lt_succ_of_lt hk)),
      hg n (Nat.lt_succ_self n), Nat.succ_mul]

/-- Helper: indexed lookup in a `flatMap` over `List.range n` with constant inner length `m`. -/
private theorem getD_flatMap_range {α : Type*} (d₀ : α) (n m : ℕ) (g : ℕ → List α)
    (hg : ∀ k < n, (g k).length = m) {i j : ℕ} (hi : i < n) (hj : j < m) :
    ((List.range n).flatMap g).getD (i * m + j) d₀ = (g i).getD j d₀ := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have hlen : ((List.range n).flatMap g).length = n * m :=
      length_flatMap_range n m g (fun k hk => hg k (Nat.lt_succ_of_lt hk))
    have hgi : (g i).length = m := hg i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · have hlt : i * m + j < n * m := by
        calc i * m + j < i * m + m := Nat.add_lt_add_left hj _
          _ = (i + 1) * m := by ring
          _ ≤ n * m := Nat.mul_le_mul_right m hi'
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen]; exact hlt),
        ← List.getD_eq_getElem?_getD]
      exact ih (fun k hk => hg k (Nat.lt_succ_of_lt hk)) hi'
    · rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_right _ _),
        hlen, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

/-- Helper: every element of `flatMap` over `List.range n` comes from some `k < n`. -/
private theorem mem_polyOfFn_iff {D : PolyDims} {f : ℕ → ℕ → ℕ → ℕ → ℤ} {z : ℤ} :
    z ∈ polyOfFn D f ↔
      ∃ a ≤ D.1.1, ∃ b ≤ D.1.2, ∃ c ≤ D.2.1, ∃ d ≤ D.2.2, f a b c d = z := by
  simp only [polyOfFn, List.mem_flatMap, List.mem_map, List.mem_range, Nat.lt_succ_iff]

theorem length_polyOfFn (D : PolyDims) (f : ℕ → ℕ → ℕ → ℕ → ℤ) :
    (polyOfFn D f).length = dimsSize D := by
  unfold polyOfFn dimsSize
  rw [length_flatMap_range (D.1.1 + 1) ((D.1.2 + 1) * ((D.2.1 + 1) * (D.2.2 + 1)))]
  · ring
  · intro a _
    rw [length_flatMap_range (D.1.2 + 1) ((D.2.1 + 1) * (D.2.2 + 1))]
    intro b _
    rw [length_flatMap_range (D.2.1 + 1) (D.2.2 + 1)]
    intro c _
    simp

theorem polyIdx_lt_dimsSize {D : PolyDims} {a b c d : ℕ}
    (ha : a ≤ D.1.1) (hb : b ≤ D.1.2) (hc : c ≤ D.2.1) (hd : d ≤ D.2.2) :
    polyIdx D a b c d < dimsSize D := by
  unfold polyIdx dimsSize
  have h1 : a * (D.1.2 + 1) + b < (D.1.1 + 1) * (D.1.2 + 1) := by
    nlinarith
  have h2 : (a * (D.1.2 + 1) + b) * (D.2.1 + 1) + c <
      (D.1.1 + 1) * (D.1.2 + 1) * (D.2.1 + 1) := by
    nlinarith
  nlinarith

theorem exists_polyIdx_of_lt_dimsSize {D : PolyDims} {idx : ℕ} (hidx : idx < dimsSize D) :
    ∃ a ≤ D.1.1, ∃ b ≤ D.1.2, ∃ c ≤ D.2.1, ∃ d ≤ D.2.2, polyIdx D a b c d = idx := by
  let d := idx % (D.2.2 + 1)
  let q1 := idx / (D.2.2 + 1)
  let c := q1 % (D.2.1 + 1)
  let q2 := q1 / (D.2.1 + 1)
  let b := q2 % (D.1.2 + 1)
  let a := q2 / (D.1.2 + 1)
  have hd : d ≤ D.2.2 := Nat.lt_succ_iff.mp (Nat.mod_lt idx (Nat.succ_pos _))
  have hc : c ≤ D.2.1 := Nat.lt_succ_iff.mp (Nat.mod_lt q1 (Nat.succ_pos _))
  have hb : b ≤ D.1.2 := Nat.lt_succ_iff.mp (Nat.mod_lt q2 (Nat.succ_pos _))
  have hq1 : q1 < (D.1.1 + 1) * (D.1.2 + 1) * (D.2.1 + 1) :=
    Nat.div_lt_of_lt_mul (by simpa [dimsSize, Nat.mul_comm] using hidx)
  have hq2 : q2 < (D.1.1 + 1) * (D.1.2 + 1) :=
    Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hq1)
  have ha : a ≤ D.1.1 :=
    Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hq2))
  refine ⟨a, ha, b, hb, c, hc, d, hd, ?_⟩
  unfold polyIdx
  have h1 : a * (D.1.2 + 1) + b = q2 := by
    simpa [a, b, Nat.mul_comm] using Nat.div_add_mod q2 (D.1.2 + 1)
  have h2 : q2 * (D.2.1 + 1) + c = q1 := by
    simpa [q2, c, Nat.mul_comm] using Nat.div_add_mod q1 (D.2.1 + 1)
  have h3 : q1 * (D.2.2 + 1) + d = idx := by
    simpa [q1, d, Nat.mul_comm] using Nat.div_add_mod idx (D.2.2 + 1)
  rw [h1, h2, h3]

theorem polyCoeff_polyOfFn {D : PolyDims} (f : ℕ → ℕ → ℕ → ℕ → ℤ) {a b c d : ℕ}
    (ha : a ≤ D.1.1) (hb : b ≤ D.1.2) (hc : c ≤ D.2.1) (hd : d ≤ D.2.2) :
    polyCoeff D (polyOfFn D f) a b c d = f a b c d := by
  have hcond : (decide (a ≤ D.1.1) && decide (b ≤ D.1.2) && decide (c ≤ D.2.1) &&
      decide (d ≤ D.2.2)) = true := by
    simp [ha, hb, hc, hd]
  unfold polyCoeff polyOfFn
  rw [hcond, ite_eq_left rfl]
  have hidx_eq : polyIdx D a b c d =
      a * ((D.1.2 + 1) * ((D.2.1 + 1) * (D.2.2 + 1))) +
        (b * ((D.2.1 + 1) * (D.2.2 + 1)) + (c * (D.2.2 + 1) + d)) := by
    unfold polyIdx; ring
  have hinner_d : d < D.2.2 + 1 := Nat.lt_succ_of_le hd
  have hinner_cd : c * (D.2.2 + 1) + d < (D.2.1 + 1) * (D.2.2 + 1) := by nlinarith
  have hinner_bcd : b * ((D.2.1 + 1) * (D.2.2 + 1)) + (c * (D.2.2 + 1) + d) <
      (D.1.2 + 1) * ((D.2.1 + 1) * (D.2.2 + 1)) := by
    calc b * ((D.2.1 + 1) * (D.2.2 + 1)) + (c * (D.2.2 + 1) + d)
        < b * ((D.2.1 + 1) * (D.2.2 + 1)) + (D.2.1 + 1) * (D.2.2 + 1) :=
          Nat.add_lt_add_left hinner_cd _
      _ = (b + 1) * ((D.2.1 + 1) * (D.2.2 + 1)) := by ring
      _ ≤ (D.1.2 + 1) * ((D.2.1 + 1) * (D.2.2 + 1)) :=
          Nat.mul_le_mul_right _ (Nat.succ_le_succ hb)
  rw [hidx_eq]
  rw [getD_flatMap_range 0 (D.1.1 + 1) ((D.1.2 + 1) * ((D.2.1 + 1) * (D.2.2 + 1))) _
    (fun _ _ => by
      rw [length_flatMap_range (D.1.2 + 1) ((D.2.1 + 1) * (D.2.2 + 1))]
      intro _ _
      rw [length_flatMap_range (D.2.1 + 1) (D.2.2 + 1)]
      intro _ _
      simp) (Nat.lt_succ_of_le ha) hinner_bcd]
  rw [getD_flatMap_range 0 (D.1.2 + 1) ((D.2.1 + 1) * (D.2.2 + 1)) _
    (fun _ _ => by
      rw [length_flatMap_range (D.2.1 + 1) (D.2.2 + 1)]
      intro _ _
      simp) (Nat.lt_succ_of_le hb) hinner_cd]
  rw [getD_flatMap_range 0 (D.2.1 + 1) (D.2.2 + 1) _
    (fun _ _ => by simp) (Nat.lt_succ_of_le hc) hinner_d]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
  simp

/-! ### Truncated polynomial operations -/

/-- Zero truncated polynomial of dimensions `D`. -/
@[expose]
def polyZero (D : PolyDims) : List ℤ :=
  polyOfFn D fun _ _ _ _ => 0

/-- Constant `1` truncated polynomial of dimensions `D`. -/
@[expose]
def polyOne (D : PolyDims) : List ℤ :=
  polyOfFn D fun a b c d =>
    if (a == 0) && (b == 0) && (c == 0) && (d == 0) then 1 else 0

/-- Negation of a truncated polynomial. -/
@[expose]
def polyNeg (D : PolyDims) (p : List ℤ) : List ℤ :=
  polyOfFn D fun a b c d => -polyCoeff D p a b c d

/-- Addition of two truncated polynomials. -/
@[expose]
def polyAdd (D : PolyDims) (p q : List ℤ) : List ℤ :=
  polyOfFn D fun a b c d => polyCoeff D p a b c d + polyCoeff D q a b c d

/-- Multiply a truncated polynomial by `1 + z`. -/
@[expose]
def polyMulOneAddZ (D : PolyDims) (p : List ℤ) : List ℤ :=
  polyOfFn D fun a b c d =>
    polyCoeff D p a b c d + if decide (0 < c) then polyCoeff D p a b (c - 1) d else 0

/-- Multiply a truncated polynomial by the back-edge factor
`1 + (if cX then x ω^we else 0) + (if cY then y ω^we else 0)`. -/
@[expose]
def polyMulBackEdge (D : PolyDims) (cX cY : Bool) (we : ℕ) (p : List ℤ) : List ℤ :=
  polyOfFn D fun a b c d =>
    polyCoeff D p a b c d +
      (if cX && decide (0 < a) && decide (we ≤ d) then
        polyCoeff D p (a - 1) b c (d - we)
      else 0) +
      (if cY && decide (0 < b) && decide (we ≤ d) then
        polyCoeff D p a (b - 1) c (d - we)
      else 0)

/-- Convolution formula for the `(a, b, c, d)` coefficient of `p * q`. -/
@[expose]
def polyMulCoeff (D : PolyDims) (p q : List ℤ) (a b c d : ℕ) : ℤ :=
  ((List.range (a + 1)).flatMap fun a₁ =>
    (List.range (b + 1)).flatMap fun b₁ =>
      (List.range (c + 1)).flatMap fun c₁ =>
        (List.range (d + 1)).map fun d₁ =>
          polyCoeff D p a₁ b₁ c₁ d₁ *
            polyCoeff D q (a - a₁) (b - b₁) (c - c₁) (d - d₁)).sum

/-- Truncated multiplication of two dense 4-variate polynomials. -/
@[expose]
def polyMul (D : PolyDims) (p q : List ℤ) : List ℤ :=
  polyOfFn D (polyMulCoeff D p q)

/-! ### Semantic agreement with `MvPolynomial (Fin 4) ℤ` -/

/-- Dense table `p` agrees with `P : MvPolynomial (Fin 4) ℤ` on all degrees up to `D`. -/
@[expose]
def PolyAgrees (D : PolyDims) (p : List ℤ) (P : MvPolynomial (Fin 4) ℤ) : Prop :=
  p.length = dimsSize D ∧
    ∀ a ≤ D.1.1, ∀ b ≤ D.1.2, ∀ c ≤ D.2.1, ∀ d ≤ D.2.2,
      polyCoeff D p a b c d = P.coeff (monomialExp a b c d)

theorem polyAgrees_zero (D : PolyDims) : PolyAgrees D (polyZero D) 0 := by
  refine ⟨length_polyOfFn D _, fun a ha b hb c hc d hd => ?_⟩
  rw [polyZero, polyCoeff_polyOfFn _ ha hb hc hd]
  simp

theorem polyAgrees_one (D : PolyDims) : PolyAgrees D (polyOne D) 1 := by
  refine ⟨length_polyOfFn D _, fun a ha b hb c hc d hd => ?_⟩
  rw [polyOne, polyCoeff_polyOfFn _ ha hb hc hd]
  rw [show (1 : MvPolynomial (Fin 4) ℤ) = MvPolynomial.monomial (monomialExp 0 0 0 0) 1 by
    simp [monomialExp_zero]]
  rw [MvPolynomial.coeff_monomial]
  by_cases h : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    simp
  · have hne : monomialExp 0 0 0 0 ≠ monomialExp a b c d := fun heq => by
      obtain ⟨h1, h2, h3, h4⟩ := monomialExp_inj heq
      exact h ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
    have hbool : ((a == 0) && (b == 0) && (c == 0) && (d == 0)) = false := by
      by_contra htrue
      simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at htrue
      exact h ⟨htrue.1.1.1, htrue.1.1.2, htrue.1.2, htrue.2⟩
    simp [hne, hbool]

theorem polyAgrees_neg {D : PolyDims} {p : List ℤ} {P : MvPolynomial (Fin 4) ℤ}
    (hp : PolyAgrees D p P) : PolyAgrees D (polyNeg D p) (-P) := by
  refine ⟨length_polyOfFn D _, fun a ha b hb c hc d hd => ?_⟩
  rw [polyNeg, polyCoeff_polyOfFn _ ha hb hc hd, hp.2 a ha b hb c hc d hd]
  simp

theorem polyAgrees_add {D : PolyDims} {p q : List ℤ} {P Q : MvPolynomial (Fin 4) ℤ}
    (hp : PolyAgrees D p P) (hq : PolyAgrees D q Q) :
    PolyAgrees D (polyAdd D p q) (P + Q) := by
  refine ⟨length_polyOfFn D _, fun a ha b hb c hc d hd => ?_⟩
  rw [polyAdd, polyCoeff_polyOfFn _ ha hb hc hd, hp.2 a ha b hb c hc d hd,
    hq.2 a ha b hb c hc d hd]
  simp

/-- Helper: coefficient of `P * monomial (monomialExp da db dc dd) 1` at `monomialExp a b c d`. -/
private theorem coeff_mul_monomial_exp (P : MvPolynomial (Fin 4) ℤ)
    (a b c d da db dc dd : ℕ) :
    (P * MvPolynomial.monomial (monomialExp da db dc dd) 1).coeff (monomialExp a b c d) =
      if da ≤ a ∧ db ≤ b ∧ dc ≤ c ∧ dd ≤ d then
        P.coeff (monomialExp (a - da) (b - db) (c - dc) (d - dd))
      else 0 := by
  classical
  rw [MvPolynomial.coeff_mul]
  by_cases hle : da ≤ a ∧ db ≤ b ∧ dc ≤ c ∧ dd ≤ d
  · rcases hle with ⟨ha, hb, hc, hd⟩
    rw [ite_eq_left ⟨ha, hb, hc, hd⟩]
    let x₀ : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) :=
      (monomialExp (a - da) (b - db) (c - dc) (d - dd), monomialExp da db dc dd)
    have hx₀ : x₀ ∈ Finset.antidiagonal (monomialExp a b c d) := by
      rw [Finset.mem_antidiagonal]
      change monomialExp (a - da) (b - db) (c - dc) (d - dd) + monomialExp da db dc dd =
        monomialExp a b c d
      rw [monomialExp_add, Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, Nat.sub_add_cancel hc,
        Nat.sub_add_cancel hd]
    rw [Finset.sum_eq_single x₀]
    · simp [x₀]
    · intro x hx hne
      rw [MvPolynomial.coeff_monomial]
      split_ifs with h2
      · exfalso
        apply hne
        rw [Finset.mem_antidiagonal] at hx
        have h1 : x.1 = monomialExp (a - da) (b - db) (c - dc) (d - dd) := by
          ext i
          have hxi := DFunLike.congr_fun hx i
          have hx2 := DFunLike.congr_fun h2 i
          simp only [Finsupp.coe_add, Pi.add_apply] at hxi
          fin_cases i <;> simp at hxi hx2 ⊢ <;> omega
        exact Prod.ext h1 h2.symm
      · simp
    · intro hnot; exact absurd hx₀ hnot
  · rw [ite_eq_right hle]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h2
    · exfalso
      apply hle
      rw [Finset.mem_antidiagonal] at hx
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h0 := DFunLike.congr_fun hx 0
        have h20 := DFunLike.congr_fun h2 0
        simp at h0 h20
        omega
      · have h1 := DFunLike.congr_fun hx 1
        have h21 := DFunLike.congr_fun h2 1
        simp at h1 h21
        omega
      · have h2' := DFunLike.congr_fun hx 2
        have h22 := DFunLike.congr_fun h2 2
        simp at h2' h22
        omega
      · have h3 := DFunLike.congr_fun hx 3
        have h23 := DFunLike.congr_fun h2 3
        simp at h3 h23
        omega
    · simp

theorem polyAgrees_mulOneAddZ {D : PolyDims} {p : List ℤ} {P : MvPolynomial (Fin 4) ℤ}
    (hp : PolyAgrees D p P) : PolyAgrees D (polyMulOneAddZ D p) (P * (1 + polyZ)) := by
  refine ⟨length_polyOfFn D _, fun a ha b hb c hc d hd => ?_⟩
  rw [polyMulOneAddZ, polyCoeff_polyOfFn _ ha hb hc hd, mul_add, mul_one,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp.2 a ha b hb c hc d hd]
  congr 1
  have hZ : polyZ = MvPolynomial.monomial (monomialExp 0 0 1 0) 1 := by
    rw [monomial_monomialExp_eq_pow]; simp
  rw [hZ, coeff_mul_monomial_exp]
  by_cases hc0 : 0 < c
  · have hle : 0 ≤ a ∧ 0 ≤ b ∧ 1 ≤ c ∧ 0 ≤ d := ⟨Nat.zero_le _, Nat.zero_le _, hc0, Nat.zero_le _⟩
    rw [ite_eq_left hle, show decide (0 < c) = true by simp [hc0], ite_eq_left rfl]
    simpa only [Nat.sub_zero] using hp.2 a ha b hb (c - 1) (by omega) d hd
  · have hnot : ¬(0 ≤ a ∧ 0 ≤ b ∧ 1 ≤ c ∧ 0 ≤ d) := by omega
    rw [ite_eq_right hnot, show decide (0 < c) = false by simp [hc0],
      ite_eq_right Bool.false_ne_true]

theorem polyAgrees_mulBackEdge {D : PolyDims} {p : List ℤ} {P : MvPolynomial (Fin 4) ℤ}
    (cX cY : Bool) (we : ℕ) (hp : PolyAgrees D p P) :
    PolyAgrees D (polyMulBackEdge D cX cY we p)
      (P * (1 + (if cX then polyX * polyW ^ we else 0) +
        (if cY then polyY * polyW ^ we else 0))) := by
  refine ⟨length_polyOfFn D _, fun a ha b hb c hc d hd => ?_⟩
  rw [polyMulBackEdge, polyCoeff_polyOfFn _ ha hb hc hd]
  rw [mul_add, mul_add, mul_one, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, Finsupp.add_apply, hp.2 a ha b hb c hc d hd]
  have hX : polyX * polyW ^ we = MvPolynomial.monomial (monomialExp 1 0 0 we) 1 := by
    rw [monomial_monomialExp_eq_pow]; simp
  have hY : polyY * polyW ^ we = MvPolynomial.monomial (monomialExp 0 1 0 we) 1 := by
    rw [monomial_monomialExp_eq_pow]; simp
  congr 1
  · congr 1
    cases cX
    · simp
    · simp only [Bool.true_and, ite_true, hX, coeff_mul_monomial_exp]
      by_cases h : 0 < a ∧ we ≤ d
      · have hle : 1 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ we ≤ d := ⟨h.1, Nat.zero_le _, Nat.zero_le _, h.2⟩
        rw [ite_eq_left hle, show (decide (0 < a) && decide (we ≤ d)) = true by simp [h.1, h.2],
          ite_eq_left rfl]
        simpa only [Nat.sub_zero] using hp.2 (a - 1) (by omega) b hb c hc (d - we) (by omega)
      · have hnot : ¬(1 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ we ≤ d) := by omega
        have hbf : (decide (0 < a) && decide (we ≤ d)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [ite_eq_right hnot, hbf, ite_eq_right Bool.false_ne_true]
  · cases cY
    · simp
    · simp only [Bool.true_and, ite_true, hY, coeff_mul_monomial_exp]
      by_cases h : 0 < b ∧ we ≤ d
      · have hle : 0 ≤ a ∧ 1 ≤ b ∧ 0 ≤ c ∧ we ≤ d := ⟨Nat.zero_le _, h.1, Nat.zero_le _, h.2⟩
        rw [ite_eq_left hle, show (decide (0 < b) && decide (we ≤ d)) = true by simp [h.1, h.2],
          ite_eq_left rfl]
        simpa only [Nat.sub_zero] using hp.2 a ha (b - 1) (by omega) c hc (d - we) (by omega)
      · have hnot : ¬(0 ≤ a ∧ 1 ≤ b ∧ 0 ≤ c ∧ we ≤ d) := by omega
        have hbf : (decide (0 < b) && decide (we ≤ d)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [ite_eq_right hnot, hbf, ite_eq_right Bool.false_ne_true]

/-- Capping an edge weight at `D.2.2 + 1` leaves `polyMulBackEdge` semantically identical. -/
theorem polyAgrees_mulBackEdge_of_cap {D : PolyDims} {p : List ℤ} {P : MvPolynomial (Fin 4) ℤ}
    (cX cY : Bool) (we : ℕ) (hp : PolyAgrees D p P) :
    PolyAgrees D (polyMulBackEdge D cX cY (min we (D.2.2 + 1)) p)
      (P * (1 + (if cX then polyX * polyW ^ we else 0) +
        (if cY then polyY * polyW ^ we else 0))) := by
  have hraw := polyAgrees_mulBackEdge cX cY we hp
  refine ⟨length_polyOfFn D _, fun a ha b hb c hc d hd => ?_⟩
  rw [← hraw.2 a ha b hb c hc d hd, polyMulBackEdge, polyMulBackEdge,
    polyCoeff_polyOfFn _ ha hb hc hd, polyCoeff_polyOfFn _ ha hb hc hd]
  have hle_iff : min we (D.2.2 + 1) ≤ d ↔ we ≤ d := by omega
  have hsub : we ≤ d → d - min we (D.2.2 + 1) = d - we := fun h => by
    rw [Nat.min_eq_left (by omega)]
  have hdec : decide (min we (D.2.2 + 1) ≤ d) = decide (we ≤ d) := by
    simp [hle_iff]
  rw [hdec]
  by_cases hwd : we ≤ d
  · rw [hsub hwd]
  · simp [hwd]

/-- Helper: sum of a `flatMap` over `List.range` equals a `Finset.sum` over `Finset.range`. -/
private theorem sum_flatMap_range (n : ℕ) (g : ℕ → List ℤ) :
    ((List.range n).flatMap g).sum = ∑ i ∈ Finset.range n, (g i).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.sum_append, ih, Finset.sum_range_succ]

private theorem sum_map_range (n : ℕ) (g : ℕ → ℤ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, ih, Finset.sum_range_succ]

theorem polyAgrees_mul {D : PolyDims} {p q : List ℤ} {P Q : MvPolynomial (Fin 4) ℤ}
    (hp : PolyAgrees D p P) (hq : PolyAgrees D q Q) :
    PolyAgrees D (polyMul D p q) (P * Q) := by
  classical
  refine ⟨length_polyOfFn D _, fun a ha b hb c hc d hd => ?_⟩
  rw [polyMul, polyCoeff_polyOfFn _ ha hb hc hd, polyMulCoeff, MvPolynomial.coeff_mul]
  rw [sum_flatMap_range]
  simp_rw [sum_flatMap_range, sum_map_range]
  rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
  let S := ((Finset.range (a + 1) ×ˢ Finset.range (b + 1)) ×ˢ Finset.range (c + 1)) ×ˢ
    Finset.range (d + 1)
  refine Finset.sum_bij
    (fun (t : ((ℕ × ℕ) × ℕ) × ℕ) _ =>
      (monomialExp t.1.1.1 t.1.1.2 t.1.2 t.2,
       monomialExp (a - t.1.1.1) (b - t.1.1.2) (c - t.1.2) (d - t.2)))
    ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at ht
    rw [Finset.mem_antidiagonal, monomialExp_add, Nat.add_sub_of_le ht.1.1.1,
      Nat.add_sub_of_le ht.1.1.2, Nat.add_sub_of_le ht.1.2, Nat.add_sub_of_le ht.2]
  · intro t₁ _ t₂ _ heq
    have h1 := monomialExp_inj (congrArg Prod.fst heq)
    rcases t₁ with ⟨⟨⟨a₁, b₁⟩, c₁⟩, d₁⟩
    rcases t₂ with ⟨⟨⟨a₂, b₂⟩, c₂⟩, d₂⟩
    simp only [Prod.mk.injEq] at h1 ⊢
    exact ⟨⟨⟨h1.1, h1.2.1⟩, h1.2.2.1⟩, h1.2.2.2⟩
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx
    let a₁ := x.1 0
    let b₁ := x.1 1
    let c₁ := x.1 2
    let d₁ := x.1 3
    have h0 : x.1 0 + x.2 0 = a := by
      simpa using DFunLike.congr_fun hx 0
    have h1 : x.1 1 + x.2 1 = b := by
      simpa using DFunLike.congr_fun hx 1
    have h2 : x.1 2 + x.2 2 = c := by
      simpa using DFunLike.congr_fun hx 2
    have h3 : x.1 3 + x.2 3 = d := by
      simpa using DFunLike.congr_fun hx 3
    refine ⟨(((a₁, b₁), c₁), d₁), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · apply Prod.ext
      · ext i
        fin_cases i <;> simp [a₁, b₁, c₁, d₁]
      · ext i
        fin_cases i <;> simp [a₁, b₁, c₁, d₁] <;> omega
  · intro t ht
    simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at ht
    rw [hp.2 t.1.1.1 (by omega) t.1.1.2 (by omega) t.1.2 (by omega) t.2 (by omega),
      hq.2 (a - t.1.1.1) (by omega) (b - t.1.1.2) (by omega)
        (c - t.1.2) (by omega) (d - t.2) (by omega)]

/-! ### Per-coefficient bit-length bounds and encoded list size -/

/-- Every integer entry of `p` has magnitude bit-length at most `B`. -/
@[expose]
def PolyBoundedBits (p : List ℤ) (B : ℕ) : Prop :=
  ∀ z ∈ p, z.natAbs.size ≤ B

theorem polyBoundedBits_mono {p : List ℤ} {B₁ B₂ : ℕ} (h : PolyBoundedBits p B₁) (hle : B₁ ≤ B₂) :
    PolyBoundedBits p B₂ :=
  fun z hz => (h z hz).trans hle

theorem polyCoeff_natAbs_size_le (D : PolyDims) {p : List ℤ} {B : ℕ}
    (hp : PolyBoundedBits p B) (a b c d : ℕ) :
    (polyCoeff D p a b c d).natAbs.size ≤ B := by
  unfold polyCoeff
  split_ifs
  · by_cases hlt : polyIdx D a b c d < p.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact hp _ (List.getElem_mem hlt)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
      simp
  · simp

theorem polyBoundedBits_of_polyAgrees {D : PolyDims} {p : List ℤ} {P : MvPolynomial (Fin 4) ℤ}
    {B : ℕ} (h : PolyAgrees D p P)
    (hB : ∀ a ≤ D.1.1, ∀ b ≤ D.1.2, ∀ c ≤ D.2.1, ∀ d ≤ D.2.2,
      (P.coeff (monomialExp a b c d)).natAbs.size ≤ B) :
    PolyBoundedBits p B := by
  intro z hz
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hz
  have hlt : idx < dimsSize D := h.1 ▸ hidx
  obtain ⟨a, ha, b, hb, c, hc, d, hd, heq⟩ := exists_polyIdx_of_lt_dimsSize hlt
  have hget : p[idx]'hidx = polyCoeff D p a b c d := by
    have hcond : (decide (a ≤ D.1.1) && decide (b ≤ D.1.2) && decide (c ≤ D.2.1) &&
        decide (d ≤ D.2.2)) = true := by
      simp [ha, hb, hc, hd]
    unfold polyCoeff
    rw [hcond, ite_eq_left rfl, heq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    rfl
  rw [hget, h.2 a ha b hb c hc d hd]
  exact hB a ha b hb c hc d hd

theorem length_encList_of_polyBoundedBits {D : PolyDims} {p : List ℤ} {B : ℕ}
    (hlen : p.length = dimsSize D) (hp : PolyBoundedBits p B) :
    (encList encIntBin p).length ≤ dimsSize D * (2 * B + 3) := by
  rw [length_encList]
  calc (p.map fun z => 2 * (encIntBin z).length + 1).sum
      ≤ (p.map fun z => 2 * (encIntBin z).length + 1).length • (2 * B + 3) :=
        List.sum_le_length_nsmul _ _ fun n hn => by
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hn
          rw [length_encIntBin]
          have := hp z hz
          omega
    _ = dimsSize D * (2 * B + 3) := by simp [hlen, smul_eq_mul]

theorem polyBoundedBits_zero (D : PolyDims) : PolyBoundedBits (polyZero D) 0 := by
  intro z hz
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := mem_polyOfFn_iff.mp hz
  simp

theorem polyBoundedBits_one (D : PolyDims) : PolyBoundedBits (polyOne D) 1 := by
  intro z hz
  obtain ⟨a, _, b, _, c, _, d, _, rfl⟩ := mem_polyOfFn_iff.mp hz
  split_ifs <;> simp

theorem polyBoundedBits_neg {D : PolyDims} {p : List ℤ} {B : ℕ} (hp : PolyBoundedBits p B) :
    PolyBoundedBits (polyNeg D p) B := by
  intro z hz
  obtain ⟨a, _, b, _, c, _, d, _, rfl⟩ := mem_polyOfFn_iff.mp hz
  simpa only [Int.natAbs_neg] using polyCoeff_natAbs_size_le D hp a b c d

theorem polyBoundedBits_add {D : PolyDims} {p q : List ℤ} {B₁ B₂ : ℕ}
    (hp : PolyBoundedBits p B₁) (hq : PolyBoundedBits q B₂) :
    PolyBoundedBits (polyAdd D p q) (max B₁ B₂ + 1) := by
  intro z hz
  obtain ⟨a, _, b, _, c, _, d, _, rfl⟩ := mem_polyOfFn_iff.mp hz
  have h1 := polyCoeff_natAbs_size_le D hp a b c d
  have h2 := polyCoeff_natAbs_size_le D hq a b c d
  have := Int.size_natAbs_add_le (polyCoeff D p a b c d) (polyCoeff D q a b c d)
  omega

theorem polyBoundedBits_mulOneAddZ {D : PolyDims} {p : List ℤ} {B : ℕ}
    (hp : PolyBoundedBits p B) :
    PolyBoundedBits (polyMulOneAddZ D p) (B + 1) := by
  intro z hz
  obtain ⟨a, _, b, _, c, _, d, _, rfl⟩ := mem_polyOfFn_iff.mp hz
  have h1 := polyCoeff_natAbs_size_le D hp a b c d
  have h2 : (if decide (0 < c) then polyCoeff D p a b (c - 1) d else 0).natAbs.size ≤ B := by
    split_ifs
    · exact polyCoeff_natAbs_size_le D hp a b (c - 1) d
    · simp
  have := Int.size_natAbs_add_le (polyCoeff D p a b c d)
    (if decide (0 < c) then polyCoeff D p a b (c - 1) d else 0)
  omega

theorem polyBoundedBits_mulBackEdge {D : PolyDims} {p : List ℤ} {B : ℕ}
    (cX cY : Bool) (we : ℕ) (hp : PolyBoundedBits p B) :
    PolyBoundedBits (polyMulBackEdge D cX cY we p) (B + 2) := by
  intro z hz
  obtain ⟨a, _, b, _, c, _, d, _, rfl⟩ := mem_polyOfFn_iff.mp hz
  have h0 := polyCoeff_natAbs_size_le D hp a b c d
  have h1 : (if cX && decide (0 < a) && decide (we ≤ d) then
      polyCoeff D p (a - 1) b c (d - we) else 0).natAbs.size ≤ B := by
    split_ifs
    · exact polyCoeff_natAbs_size_le D hp (a - 1) b c (d - we)
    · simp
  have h2 : (if cY && decide (0 < b) && decide (we ≤ d) then
      polyCoeff D p a (b - 1) c (d - we) else 0).natAbs.size ≤ B := by
    split_ifs
    · exact polyCoeff_natAbs_size_le D hp a (b - 1) c (d - we)
    · simp
  have hs1 := Int.size_natAbs_add_le (polyCoeff D p a b c d)
    (if cX && decide (0 < a) && decide (we ≤ d) then polyCoeff D p (a - 1) b c (d - we) else 0)
  have hs2 := Int.size_natAbs_add_le
    (polyCoeff D p a b c d +
      if cX && decide (0 < a) && decide (we ≤ d) then polyCoeff D p (a - 1) b c (d - we) else 0)
    (if cY && decide (0 < b) && decide (we ≤ d) then polyCoeff D p a (b - 1) c (d - we) else 0)
  omega

theorem polyBoundedBits_mul {D : PolyDims} {p q : List ℤ} {B₁ B₂ : ℕ}
    (hp : PolyBoundedBits p B₁) (hq : PolyBoundedBits q B₂) :
    PolyBoundedBits (polyMul D p q) (B₁ + B₂ + (dimsSize D).size) := by
  intro z hz
  obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ := mem_polyOfFn_iff.mp hz
  unfold polyMulCoeff
  have hlen : ((List.range (a + 1)).flatMap fun a₁ =>
      (List.range (b + 1)).flatMap fun b₁ =>
        (List.range (c + 1)).flatMap fun c₁ =>
          (List.range (d + 1)).map fun d₁ =>
            polyCoeff D p a₁ b₁ c₁ d₁ *
              polyCoeff D q (a - a₁) (b - b₁) (c - c₁) (d - d₁)).length ≤ dimsSize D := by
    have h : ((List.range (a + 1)).flatMap fun a₁ =>
        (List.range (b + 1)).flatMap fun b₁ =>
          (List.range (c + 1)).flatMap fun c₁ =>
            (List.range (d + 1)).map fun d₁ =>
              polyCoeff D p a₁ b₁ c₁ d₁ *
                polyCoeff D q (a - a₁) (b - b₁) (c - c₁) (d - d₁)).length =
        (a + 1) * (b + 1) * (c + 1) * (d + 1) := by
      rw [length_flatMap_range (a + 1) ((b + 1) * ((c + 1) * (d + 1)))]
      · ring
      · intro _ _
        rw [length_flatMap_range (b + 1) ((c + 1) * (d + 1))]
        intro _ _
        rw [length_flatMap_range (c + 1) (d + 1)]
        intro _ _
        simp
    rw [h, dimsSize]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
      (by omega)
  have hmem : ∀ w ∈ (List.range (a + 1)).flatMap (fun a₁ =>
      (List.range (b + 1)).flatMap fun b₁ =>
        (List.range (c + 1)).flatMap fun c₁ =>
          (List.range (d + 1)).map fun d₁ =>
            polyCoeff D p a₁ b₁ c₁ d₁ *
              polyCoeff D q (a - a₁) (b - b₁) (c - c₁) (d - d₁)),
      w.natAbs.size ≤ B₁ + B₂ := by
    intro w hw
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hw
    obtain ⟨a₁, _, b₁, _, c₁, _, d₁, _, rfl⟩ := hw
    have h1 := polyCoeff_natAbs_size_le D hp a₁ b₁ c₁ d₁
    have h2 := polyCoeff_natAbs_size_le D hq (a - a₁) (b - b₁) (c - c₁) (d - d₁)
    have hm := Int.size_natAbs_mul_le (polyCoeff D p a₁ b₁ c₁ d₁)
      (polyCoeff D q (a - a₁) (b - b₁) (c - c₁) (d - d₁))
    omega
  exact (Int.size_natAbs_sum_le hmem).trans (Nat.add_le_add_left (Nat.size_le_size hlen) _)

/-! ### Polynomial-time Turing machine certificates -/

/-- Convenience encoding for a 4-tuple of unary exponents `((a, b), (c, d))`. -/
abbrev encExp4 : ((ℕ × ℕ) × (ℕ × ℕ)) ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encUnary encUnary)

/-- General polynomial-time constructor for `polyOfFn` parameterized by context `γ`. -/
theorem polyOfFn_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {dims : γ → PolyDims} {f : γ → ℕ → ℕ → ℕ → ℕ → ℤ}
    (hdims : ComputableInPolyTime dims encIn encPolyDims)
    (hf : ComputableInPolyTime
      (fun q : ((((γ × ℕ) × ℕ) × ℕ) × ℕ) => f q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encIn encUnary) encUnary) encUnary) encUnary)
      encIntBin) :
    ComputableInPolyTime (fun x => polyOfFn (dims x) (f x)) encIn (encList encIntBin) := by
  unfold polyOfFn
  have hdX : ComputableInPolyTime (fun x => (dims x).1.1 + 1) encIn encUnary := by fun_prop
  have hdY : ComputableInPolyTime (fun x => (dims x).1.2 + 1) encIn encUnary := by fun_prop
  have hdZ : ComputableInPolyTime (fun x => (dims x).2.1 + 1) encIn encUnary := by fun_prop
  have hdW : ComputableInPolyTime (fun x => (dims x).2.2 + 1) encIn encUnary := by fun_prop
  apply flatMapWithInput (range.comp hdX)
  apply flatMapWithInput (range.comp (hdY.comp (fst encIn encUnary)))
  apply flatMapWithInput
    (range.comp (hdZ.comp ((fst encIn encUnary).comp (fst (encPair encIn encUnary) encUnary))))
  apply mapWithInput
    (range.comp (hdW.comp ((fst encIn encUnary).comp
      ((fst (encPair encIn encUnary) encUnary).comp
        (fst (encPair (encPair encIn encUnary) encUnary) encUnary)))))
  exact hf

/-- `polyIdx` is polynomial-time in unary. -/
theorem polyIdx_polyTime :
    ComputableInPolyTime (fun q : PolyDims × ((ℕ × ℕ) × (ℕ × ℕ)) =>
      polyIdx q.1 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2)
      (encPair encPolyDims encExp4) encUnary := by
  unfold polyIdx
  fun_prop

/-- `polyCoeff` is polynomial-time on dense tables and unary exponents. -/
theorem polyCoeff_polyTime :
    ComputableInPolyTime (fun q : (PolyDims × List ℤ) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
      polyCoeff q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2)
      (encPair (encPair encPolyDims (encList encIntBin)) encExp4) encIntBin := by
  let enc := encPair (encPair encPolyDims (encList encIntBin)) encExp4
  have h12 : ComputableInPolyTime (fun q : (PolyDims × List ℤ) × ((ℕ × ℕ) × (ℕ × ℕ)) => q.1)
      enc (encPair encPolyDims (encList encIntBin)) := fst _ _
  have hD : ComputableInPolyTime (fun q : (PolyDims × List ℤ) × ((ℕ × ℕ) × (ℕ × ℕ)) => q.1.1)
      enc encPolyDims := h12.fst'
  have hp : ComputableInPolyTime (fun q : (PolyDims × List ℤ) × ((ℕ × ℕ) × (ℕ × ℕ)) => q.1.2)
      enc (encList encIntBin) := h12.snd'
  have he : ComputableInPolyTime (fun q : (PolyDims × List ℤ) × ((ℕ × ℕ) × (ℕ × ℕ)) => q.2)
      enc encExp4 := snd _ _
  have h1 := unary_le' he.fst'.fst' hD.fst'.fst'
  have h2 := unary_le' he.fst'.snd' hD.fst'.snd'
  have h3 := unary_le' he.snd'.fst' hD.snd'.fst'
  have h4 := unary_le' he.snd'.snd' hD.snd'.snd'
  have hcond := bool_and' (bool_and' (bool_and' h1 h2) h3) h4
  have hidx := polyIdx_polyTime.comp (hD.prod he)
  have hget := listGetDWithInput hp hidx 0
  unfold polyCoeff
  exact hcond.ite' hget (const 0)

/-- Composition helper for `polyCoeff` with computed arguments. -/
theorem polyCoeff_polyTime' {γ : Type} {encIn : γ ↪ List Bool}
    {dims : γ → PolyDims} {p : γ → List ℤ} {a b c d : γ → ℕ}
    (hdims : ComputableInPolyTime dims encIn encPolyDims)
    (hp : ComputableInPolyTime p encIn (encList encIntBin))
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => polyCoeff (dims x) (p x) (a x) (b x) (c x) (d x))
      encIn encIntBin :=
  polyCoeff_polyTime.comp ((hdims.prod hp).prod ((ha.prod hb).prod (hc.prod hd)))

theorem polyZero_polyTime :
    ComputableInPolyTime polyZero encPolyDims (encList encIntBin) := by
  unfold polyZero
  exact polyOfFn_polyTime id' (const 0)

theorem polyOne_polyTime :
    ComputableInPolyTime polyOne encPolyDims (encList encIntBin) := by
  unfold polyOne
  refine polyOfFn_polyTime id' ?_
  let enc := encPair (encPair (encPair (encPair encPolyDims encUnary) encUnary) encUnary) encUnary
  have ha : ComputableInPolyTime (fun q : ((((PolyDims × ℕ) × ℕ) × ℕ) × ℕ) => q.1.1.1.2)
      enc encUnary := by fun_prop
  have hb : ComputableInPolyTime (fun q : ((((PolyDims × ℕ) × ℕ) × ℕ) × ℕ) => q.1.1.2)
      enc encUnary := by fun_prop
  have hc : ComputableInPolyTime (fun q : ((((PolyDims × ℕ) × ℕ) × ℕ) × ℕ) => q.1.2)
      enc encUnary := by fun_prop
  have hd : ComputableInPolyTime (fun q : ((((PolyDims × ℕ) × ℕ) × ℕ) × ℕ) => q.2)
      enc encUnary := by fun_prop
  have hcond := bool_and' (bool_and' (bool_and' (unary_beq ha (const 0)) (unary_beq hb (const 0)))
    (unary_beq hc (const 0))) (unary_beq hd (const 0))
  exact hcond.ite' (const 1) (const 0)

theorem polyNeg_polyTime :
    ComputableInPolyTime (fun q : PolyDims × List ℤ => polyNeg q.1 q.2)
      (encPair encPolyDims (encList encIntBin)) (encList encIntBin) := by
  unfold polyNeg
  refine polyOfFn_polyTime (by fun_prop) ?_
  exact intBin_neg.comp
    (polyCoeff_polyTime' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop))

theorem polyAdd_polyTime :
    ComputableInPolyTime (fun q : PolyDims × (List ℤ × List ℤ) => polyAdd q.1 q.2.1 q.2.2)
      (encPair encPolyDims (encPair (encList encIntBin) (encList encIntBin)))
      (encList encIntBin) := by
  unfold polyAdd
  refine polyOfFn_polyTime (by fun_prop) ?_
  exact intBin_add'
    (polyCoeff_polyTime' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop))
    (polyCoeff_polyTime' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop))

theorem polyMulOneAddZ_polyTime :
    ComputableInPolyTime (fun q : PolyDims × List ℤ => polyMulOneAddZ q.1 q.2)
      (encPair encPolyDims (encList encIntBin)) (encList encIntBin) := by
  unfold polyMulOneAddZ
  refine polyOfFn_polyTime (by fun_prop) ?_
  let enc := encPair (encPair (encPair (encPair
    (encPair encPolyDims (encList encIntBin)) encUnary) encUnary) encUnary) encUnary
  have hc : ComputableInPolyTime
      (fun q : ((((PolyDims × List ℤ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.2) enc encUnary := by fun_prop
  have hc0 := unary_lt' (const 0) hc
  exact intBin_add'
    (polyCoeff_polyTime' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop))
    (hc0.ite'
      (polyCoeff_polyTime' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop))
      (const 0))

theorem polyMulBackEdge_polyTime :
    ComputableInPolyTime
      (fun q : ((PolyDims × (Bool × Bool)) × ℕ) × List ℤ =>
        polyMulBackEdge q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair (encPair (encPair encPolyDims (encPair encBool encBool)) encUnary)
        (encList encIntBin))
      (encList encIntBin) := by
  unfold polyMulBackEdge
  refine polyOfFn_polyTime (by fun_prop) ?_
  let enc0 := encPair (encPair (encPair encPolyDims (encPair encBool encBool)) encUnary)
    (encList encIntBin)
  let enc := encPair (encPair (encPair (encPair enc0 encUnary) encUnary) encUnary) encUnary
  have hctx : ComputableInPolyTime
      (fun q : ((((((PolyDims × (Bool × Bool)) × ℕ) × List ℤ) × ℕ) × ℕ) × ℕ) × ℕ =>
        q.1.1.1.1) enc enc0 :=
    (fst _ _).fst'.fst'.fst'
  have hcX := hctx.fst'.fst'.snd'.fst'
  have hcY := hctx.fst'.fst'.snd'.snd'
  have hwe := hctx.fst'.snd'
  have ha : ComputableInPolyTime
      (fun q : ((((((PolyDims × (Bool × Bool)) × ℕ) × List ℤ) × ℕ) × ℕ) × ℕ) × ℕ =>
        q.1.1.1.2) enc encUnary :=
    (fst _ _).fst'.fst'.snd'
  have hb : ComputableInPolyTime
      (fun q : ((((((PolyDims × (Bool × Bool)) × ℕ) × List ℤ) × ℕ) × ℕ) × ℕ) × ℕ =>
        q.1.1.2) enc encUnary :=
    (fst _ _).fst'.snd'
  have hd : ComputableInPolyTime
      (fun q : ((((((PolyDims × (Bool × Bool)) × ℕ) × List ℤ) × ℕ) × ℕ) × ℕ) × ℕ =>
        q.2) enc encUnary :=
    snd _ _
  have h1 := bool_and' (bool_and' hcX (unary_lt' (const 0) ha)) (unary_le' hwe hd)
  have h2 := bool_and' (bool_and' hcY (unary_lt' (const 0) hb)) (unary_le' hwe hd)
  exact intBin_add'
    (intBin_add'
      (polyCoeff_polyTime' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop))
      (h1.ite'
        (polyCoeff_polyTime' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
          (by fun_prop) (by fun_prop))
        (const 0)))
    (h2.ite'
      (polyCoeff_polyTime' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop))
      (const 0))

theorem polyMul_polyTime :
    ComputableInPolyTime (fun q : PolyDims × (List ℤ × List ℤ) => polyMul q.1 q.2.1 q.2.2)
      (encPair encPolyDims (encPair (encList encIntBin) (encList encIntBin)))
      (encList encIntBin) := by
  unfold polyMul
  refine polyOfFn_polyTime (by fun_prop) ?_
  unfold polyMulCoeff
  apply intBin_sum.comp
  apply flatMapWithInput (range.comp (by fun_prop))
  apply flatMapWithInput (range.comp (by fun_prop))
  apply flatMapWithInput (range.comp (by fun_prop))
  apply mapWithInput (range.comp (by fun_prop))
  exact intBin_mul'
    (polyCoeff_polyTime' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop))
    (polyCoeff_polyTime' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop))

end Papers.arxiv_2603_24492
