module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balagopal Komarath, Harshil Mittal, and
   Jayalal Sarma, "VP, VNP and Algebraic Branching Programs over Min-Plus Semirings",
   lipics-icalp-2026-132, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.132. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Basic.NNReal.Basic

/-!
# Foundations for Min-Plus Semirings, Circuits, Formulas, and ABPs

This module defines the min-plus semirings `MinPlusReal` (`R = (ℝ ∪ {∞}, min, +)`) and
`MinPlusNNReal` (`R⁺ = (ℝ≥0 ∪ {∞}, min, +)`), functional equivalence of multivariate polynomials,
functional Valiant classes `VPFun`, `VNPComp`, and `VNPFull`, functional projections, weakest and
general algebraic branching programs (ABPs), and depth-`2p` alternating formulas.

## Main definitions

* `MinPlusReal`, `MinPlusNNReal`: the min-plus semirings `R` and `R⁺`.
* `boolToSemiring`: maps `false ↦ 0` (`∞`) and `true ↦ 1` (`0`).
* `PolyFunEq`, `ComputesPolyFun`: functional equality and functional computation.
* `VPFun`, `VNPComp`, `VNPFull`: functional `VP`, `VNP^{[r(n)]}`, and `VNP`.
* `IsFunProjection`, `IsFunPProjection`: functional projections and `p`-projections.
* `WeakestLabel`, `WeakestABP`, `GeneralABP`: weakest and general layered ABPs.
* `AltFormula`: depth-`2p` alternating `⊕ ⊗ ... ⊕ ⊗` formulas.

## Main results

* `boolToSemiring_or`, `boolToSemiring_and`: Boolean subsemiring isomorphism (`§7`).
* `absorption_nnreal`: `f = f ⊕ (f ⊗ g)` functionally over `R⁺` (`§2`).
* `sum_pow_eq_sum_pow`: `(f₁ ⊕ ... ⊕ fₖ)^ℓ = f₁^ℓ ⊕ ... ⊕ fₖ^ℓ` over `R` and `R⁺` (`§2`).
* `circuit_eval_mono`: monotonicity of arithmetic circuits over min-plus semirings.
* `WeakestABP.eval_eq_sum_paths`: path-sum expansion of weakest ABPs.
-/

public section

namespace Papers.lipics_icalp_2026_132

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Min-plus semirings `R` and `R⁺` -/

/-- The min-plus semiring `R = (ℝ ∪ {∞}, min, +)` with additive identity `∞` (`0`) and
multiplicative identity `0` (`1`). -/
abbrev MinPlusReal : Type := MinTropical (WithTop ℝ)

/-- The non-negative min-plus semiring `R⁺ = (ℝ≥0 ∪ {∞}, min, +)` with additive identity `∞` (`0`)
and multiplicative identity `0` (`1`). -/
abbrev MinPlusNNReal : Type := MinTropical (WithTop NNReal)

/-- Embedding of `ℝ` into `MinPlusReal`. -/
@[expose] def ofReal (r : ℝ) : MinPlusReal := MinTropical.trop (r : WithTop ℝ)

/-- Embedding of `NNReal` into `MinPlusNNReal`. -/
@[expose] def ofNNReal (r : NNReal) : MinPlusNNReal := MinTropical.trop (r : WithTop NNReal)

theorem ofNNReal_eq (r : NNReal) :
    ofNNReal r = MinTropical.trop (r : WithTop NNReal) := rfl

/-- Embedding of `MinPlusNNReal` into `MinPlusReal` as a semiring homomorphism. -/
def nnrealToRealHom : MinPlusNNReal →+* MinPlusReal where
  toFun x := MinTropical.trop (WithTop.map (fun r : NNReal => (r : ℝ)) x.untrop)
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by
    apply MinTropical.untrop_injective
    simp only [MinTropical.untrop_add, MinTropical.untrop_trop]
    induction hx : x.untrop using WithTop.recTopCoe with
    | top =>
      induction hy : y.untrop using WithTop.recTopCoe with
      | top => rfl
      | coe b =>
        simp only [min_eq_right (le_top : (b : WithTop NNReal) ≤ ⊤),
          WithTop.map_top, WithTop.map_coe, min_eq_right (le_top : (b : WithTop ℝ) ≤ ⊤)]
    | coe a =>
      induction hy : y.untrop using WithTop.recTopCoe with
      | top =>
        simp only [min_eq_left (le_top : (a : WithTop NNReal) ≤ ⊤),
          WithTop.map_top, WithTop.map_coe, min_eq_left (le_top : (a : WithTop ℝ) ≤ ⊤)]
      | coe b =>
        simp only [WithTop.map_coe, ← WithTop.coe_min]
        rfl
  map_mul' x y := by
    apply MinTropical.untrop_injective
    simp only [MinTropical.untrop_mul, MinTropical.untrop_trop]
    induction hx : x.untrop using WithTop.recTopCoe with
    | top =>
      simp only [WithTop.top_add, WithTop.map_top]
    | coe a =>
      induction hy : y.untrop using WithTop.recTopCoe with
      | top =>
        simp only [WithTop.add_top, WithTop.map_top]
      | coe b =>
        simp only [← WithTop.coe_add, WithTop.map_coe]
        rfl

/-- Map a Boolean value to the `{0, 1}` (i.e., `{∞, 0}`) subsemiring of a semiring:
`false ↦ 0` (`∞`) and `true ↦ 1` (`0`). -/
@[expose] def boolToSemiring {K : Type*} [Semiring K] (b : Bool) : K :=
  bif b then 1 else 0

@[simp] theorem boolToSemiring_false {K : Type*} [Semiring K] :
    boolToSemiring (K := K) false = 0 := rfl

@[simp] theorem boolToSemiring_true {K : Type*} [Semiring K] :
    boolToSemiring (K := K) true = 1 := rfl

/-- In `MinPlusNNReal`, `1 ≤ x` holds for every `x` since every weight is `≥ 0` or `∞`. -/
theorem one_le_of_nnreal (x : MinPlusNNReal) : (1 : MinPlusNNReal) ≤ x := by
  change (0 : WithTop NNReal) ≤ x.untrop
  cases x.untrop with
  | top => exact le_top
  | coe a => exact WithTop.coe_le_coe.mpr a.2

/-- For any `b : Bool`, `1 ≤ boolToSemiring b` in `MinTropical R`. -/
theorem one_le_boolToSemiring {R : Type*} [LinearOrderedAddCommMonoidWithTop R] (b : Bool) :
    (1 : MinTropical R) ≤ boolToSemiring b := by
  cases b
  · exact MinTropical.le_zero 1
  · exact le_rfl

/-- Boolean disjunction corresponds to tropical addition (`min`) on `{∞, 0}` (`§7`). -/
theorem boolToSemiring_or {R : Type*} [LinearOrderedAddCommMonoidWithTop R] (a b : Bool) :
    boolToSemiring (K := MinTropical R) (a || b) =
      boolToSemiring a + boolToSemiring b := by
  cases a <;> cases b <;> simp

/-- Boolean conjunction corresponds to tropical multiplication (`+`) on `{∞, 0}` (`§7`). -/
theorem boolToSemiring_and {R : Type*} [LinearOrderedAddCommMonoidWithTop R] (a b : Bool) :
    boolToSemiring (K := MinTropical R) (a && b) =
      boolToSemiring a * boolToSemiring b := by
  cases a <;> cases b <;> simp

/-! ### Section 2 absorption and power identities -/

/-- Functional equality of multivariate polynomials over a commutative semiring `K`. -/
@[expose] def PolyFunEq {σ : Type*} {K : Type*} [CommSemiring K]
    (P Q : MvPolynomial σ K) : Prop :=
  ∀ x : σ → K, MvPolynomial.eval x P = MvPolynomial.eval x Q

theorem PolyFunEq.refl {σ : Type*} {K : Type*} [CommSemiring K] (P : MvPolynomial σ K) :
    PolyFunEq P P := fun _ => rfl

theorem PolyFunEq.symm {σ : Type*} {K : Type*} [CommSemiring K] {P Q : MvPolynomial σ K}
    (h : PolyFunEq P Q) : PolyFunEq Q P := fun x => (h x).symm

theorem PolyFunEq.trans {σ : Type*} {K : Type*} [CommSemiring K] {P Q R : MvPolynomial σ K}
    (h1 : PolyFunEq P Q) (h2 : PolyFunEq Q R) : PolyFunEq P R := fun x => (h1 x).trans (h2 x)

/-- Absorption in `MinPlusNNReal`: `a ⊕ (a ⊗ b) = a` for all `a, b ∈ R⁺`. -/
theorem minPlusNNReal_add_mul_self (a b : MinPlusNNReal) : a + a * b = a := by
  apply MinTropical.add_eq_left
  calc a = a * 1 := (mul_one a).symm
    _ ≤ a * b := mul_le_mul_right (one_le_of_nnreal b) a

/-- Section 2 identity (i): over `R⁺`, `f ⊕ (f ⊗ g)` defines the same function as `f`. -/
theorem absorption_nnreal {σ : Type*} (f g : MvPolynomial σ MinPlusNNReal) :
    PolyFunEq (f + f * g) f := by
  intro x
  simp only [map_add, map_mul]
  exact minPlusNNReal_add_mul_self _ _

/-- Power distributes over non-empty finite sums (or positive powers of any finite sum) in any
`MinTropical R`. -/
theorem minTropical_sum_pow {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {ι : Type*}
    (s : Finset ι) (f : ι → MinTropical R) (ℓ : ℕ) (h : s.Nonempty ∨ ℓ ≠ 0) :
    (∑ i ∈ s, f i) ^ ℓ = ∑ i ∈ s, f i ^ ℓ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rcases h with ⟨_, hx⟩ | hℓ
    · exact absurd hx (Finset.notMem_empty _)
    · simp [zero_pow hℓ]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MinTropical.add_pow]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rcases eq_or_ne ℓ 0 with rfl | hℓ
      · simp [MinTropical.add_eq_left (MinTropical.le_zero 1)]
      · simp [zero_pow hℓ]
    · rw [ih (Or.inl hs)]

/-- Section 2 identity (ii): over `R` or `R⁺`, `(f₁ ⊕ ... ⊕ fₖ)^ℓ = f₁^ℓ ⊕ ... ⊕ fₖ^ℓ`
functionally whenever `s` is nonempty or `ℓ ≠ 0`. -/
theorem sum_pow_eq_sum_pow {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ (MinTropical R)) (ℓ : ℕ) (h : s.Nonempty ∨ ℓ ≠ 0) :
    PolyFunEq ((∑ i ∈ s, f i) ^ ℓ) (∑ i ∈ s, f i ^ ℓ) := by
  intro x
  simp only [map_pow, map_sum]
  exact minTropical_sum_pow s (fun i => MvPolynomial.eval x (f i)) ℓ h

/-! ### Monotonicity of arithmetic circuits and polynomials over min-plus semirings -/

/-- The arithmetic interpretation over `MinTropical R` is monotone in its arguments. -/
theorem arithInterpretation_mono {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    (op : ArithOp (MinTropical R)) :
    Monotone (arithInterpretation (MinTropical R) op) := by
  intro x y hxy
  cases op with
  | add =>
    change x 0 + x 1 ≤ y 0 + y 1
    exact add_le_add (hxy 0) (hxy 1)
  | mul =>
    change x 0 * x 1 ≤ y 0 * y 1
    exact mul_le_mul' (hxy 0) (hxy 1)
  | const c => exact le_rfl

/-- Every arithmetic circuit over `MinTropical R` computes a monotone function. -/
theorem circuit_eval_mono {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n m : ℕ}
    (c : Circuit (arithSignature (MinTropical R)) n m) (j : Fin m) :
    Monotone (fun x => c.eval (arithInterpretation (MinTropical R)) x j) := by
  intro x y hxy
  have hgate : ∀ k : ℕ, (hk : k < c.size) →
      c.program.trace (arithInterpretation (MinTropical R)) x (.gate ⟨k, hk⟩) ≤
        c.program.trace (arithInterpretation (MinTropical R)) y (.gate ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rw [Program.trace_gate, Program.trace_gate]
      apply arithInterpretation_mono
      intro a
      cases hw : (c.program.lines ⟨k, hk⟩).wires a with
      | input i => simpa [hw] using hxy i
      | gate k' =>
        have hlt := c.program.lt_of_lines_wires_eq_gate ⟨k, hk⟩ a k' hw
        simpa [hw] using ih k'.val hlt k'.isLt
  cases ho : c.outputs j with
  | input i => simpa [Circuit.eval, ho] using hxy i
  | gate k =>
    simpa [Circuit.eval, ho] using hgate k.val k.isLt

/-- Evaluating any multivariate polynomial over `MinTropical R` is monotone in the variables. -/
theorem mvPolynomial_eval_mono {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {σ : Type*}
    (P : MvPolynomial σ (MinTropical R)) :
    Monotone (fun x : σ → MinTropical R => MvPolynomial.eval x P) := by
  intro x y hxy
  induction P using MvPolynomial.induction_on' with
  | monomial d a =>
    simp only [MvPolynomial.eval_monomial]
    apply mul_le_mul_right
    exact Finset.prod_le_prod fun i _ => pow_le_pow_left' (hxy i) (d i)
  | add p q hp hq =>
    simp only [map_add]
    exact add_le_add hp hq

/-! ### Functional Valiant classes `VPFun`, `VNPComp`, and `VNPFull` -/

/-- A single-output arithmetic circuit functionally computes `P` when its evaluation agrees with
`MvPolynomial.eval` at every point of `K^n`. -/
@[expose] def ComputesPolyFun {K : Type*} [CommSemiring K] {n : ℕ}
    (c : Circuit (arithSignature K) n 1) (P : MvPolynomial (Fin n) K) : Prop :=
  ∀ x : Fin n → K, c.eval (arithInterpretation K) x 0 = MvPolynomial.eval x P

/-- Functional `VP` over a commutative semiring `K`: `p`-families functionally computed by
polynomially bounded arithmetic circuits. -/
@[expose] def VPFun (K : Type*) [CommSemiring K] : Set (PolynomialFamily K) :=
  {f | f.IsPFamily ∧ ∃ c : ∀ n, Circuit (arithSignature K) (f.vars n) 1,
    PolynomiallyBounded (fun n => (c n).size) ∧ ∀ n, ComputesPolyFun (c n) (f.poly n)}

/-- Every family in formal `VP K` is in functional `VPFun K`. -/
theorem VP_subset_VPFun {K : Type*} [CommSemiring K] : VP K ⊆ VPFun K := by
  rintro f ⟨hpf, c, hsz, hpoly⟩
  refine ⟨hpf, c, hsz, fun n x => ?_⟩
  rw [← Circuit.eval_polynomial, hpoly n]

/-- Input vector `(x, y₁, ..., y_q, ¬y₁, ..., ¬y_r)` with `r ≤ q` complemented hypercube bits. -/
@[expose] def hypercubeInput {K : Type*} [Semiring K] {n q : ℕ} (r : ℕ) (hr : r ≤ q)
    (x : Fin n → K) (e : Fin q → Bool) : Fin (n + q + r) → K :=
  Fin.append (Fin.append x (fun j => boolToSemiring (e j)))
    (fun k => boolToSemiring (!(e ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩)))

theorem hypercubeInput_eq {K : Type*} [Semiring K] {n q : ℕ} (r : ℕ) (hr : r ≤ q)
    (x : Fin n → K) (e : Fin q → Bool) :
    hypercubeInput r hr x e =
      Fin.append (Fin.append x (fun j => boolToSemiring (e j)))
        (fun k => boolToSemiring (!(e ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩))) := rfl

/-- Hypercube sum (minimum in min-plus semirings) over `q` Boolean variables with the first `r`
complemented. -/
@[expose] noncomputable def hypercubeFunSum {K : Type*} [CommSemiring K] {n : ℕ}
    (q r : ℕ) (hr : r ≤ q) (g : MvPolynomial (Fin (n + q + r)) K) (x : Fin n → K) : K :=
  ∑ e : Fin q → Bool, MvPolynomial.eval (hypercubeInput r hr x e) g

theorem hypercubeFunSum_eq {K : Type*} [CommSemiring K] {n : ℕ}
    (q r : ℕ) (hr : r ≤ q) (g : MvPolynomial (Fin (n + q + r)) K) (x : Fin n → K) :
    hypercubeFunSum q r hr g x =
      ∑ e : Fin q → Bool, MvPolynomial.eval (hypercubeInput r hr x e) g := rfl

/-- Functional `VNP^{[r(n)]}` over `K`: `p`-families expressible as a hypercube sum over a
`VPFun K` family using polynomially many hypercube variables and at most `r n` complemented
hypercube variables. -/
@[expose] def VNPComp (K : Type*) [CommSemiring K] (r : ℕ → ℕ) : Set (PolynomialFamily K) :=
  {f | f.IsPFamily ∧
    ∃ (q r' : ℕ → ℕ) (hr'q : ∀ n, r' n ≤ q n) (_ : ∀ n, r' n ≤ r n)
      (g : ∀ n, MvPolynomial (Fin (f.vars n + q n + r' n)) K),
      (⟨fun n => f.vars n + q n + r' n, g⟩ : PolynomialFamily K) ∈ VPFun K ∧
        ∀ n x, MvPolynomial.eval x (f.poly n) = hypercubeFunSum (q n) (r' n) (hr'q n) (g n) x}

/-- Full functional `VNP` over `K`: all polynomially many hypercube variables may be
complemented. -/
@[expose] def VNPFull (K : Type*) [CommSemiring K] : Set (PolynomialFamily K) :=
  {f | f.IsPFamily ∧
    ∃ (q : ℕ → ℕ) (g : ∀ n, MvPolynomial (Fin (f.vars n + q n + q n)) K),
      (⟨fun n => f.vars n + q n + q n, g⟩ : PolynomialFamily K) ∈ VPFun K ∧
        ∀ n x, MvPolynomial.eval x (f.poly n) =
          hypercubeFunSum (q n) (q n) (le_refl (q n)) (g n) x}

/-- `VPFun K ⊆ VNPComp K r` for every complement budget `r`. -/
theorem VPFun_subset_VNPComp {K : Type*} [CommSemiring K] (r : ℕ → ℕ) :
    VPFun K ⊆ VNPComp K r := by
  intro f hf
  refine ⟨hf.1, fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => Nat.zero_le _, f.poly, hf,
    fun n x => ?_⟩
  rw [hypercubeFunSum, Fintype.sum_unique]
  refine congrArg (fun v => MvPolynomial.eval v (f.poly n)) (funext fun i => ?_)
  have hi : i = Fin.castAdd 0 (Fin.castAdd 0 i) := by ext; rfl
  conv_rhs => rw [hi, hypercubeInput, Fin.append_left, Fin.append_left]

/-- `VNPComp K r ⊆ VNPFull K` for every complement budget `r`. -/
theorem VNPComp_subset_VNPFull {K : Type*} [CommSemiring K] (r : ℕ → ℕ) :
    VNPComp K r ⊆ VNPFull K := by
  rintro f ⟨hpf, q, r', hr'q, _, g, hgVP, hfg⟩
  let emb : ∀ n, Fin (f.vars n + q n + r' n) → Fin (f.vars n + q n + q n) := fun n i =>
    Fin.castLE (by have := hr'q n; omega) i
  refine ⟨hpf, q, fun n => MvPolynomial.rename (emb n) (g n), ?_, ?_⟩
  · obtain ⟨⟨hgvars, hgdeg⟩, c, hcsz, hceval⟩ := hgVP
    have hvars : PolynomiallyBounded f.vars := hpf.1
    have hq : PolynomiallyBounded q := PolynomiallyBounded.mono_of_le hgvars fun n => by
      dsimp only
      omega
    have htot : PolynomiallyBounded (fun n => f.vars n + q n + q n) :=
      (hvars.add hq).add hq
    refine ⟨⟨htot, PolynomiallyBounded.mono_of_le hgdeg fun n =>
      MvPolynomial.totalDegree_rename_le _ _⟩,
      fun n => (c n).mapInputs (emb n), hcsz, fun n x => ?_⟩
    simp only [Circuit.eval_mapInputs, MvPolynomial.eval_rename]
    exact hceval n (x ∘ emb n)
  · intro n x
    rw [hfg n x, hypercubeFunSum, hypercubeFunSum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.eval_rename]
    refine congrArg (fun v => MvPolynomial.eval v (g n)) (funext fun i => ?_)
    simp only [Function.comp_apply]
    rcases Nat.lt_or_ge i.val (f.vars n + q n) with h1 | h1
    · have hi1 : i = Fin.castAdd (r' n) ⟨i.val, h1⟩ := by ext; rfl
      have hi2 : emb n i = Fin.castAdd (q n) ⟨i.val, h1⟩ := by ext; rfl
      conv_lhs => rw [hi1, hypercubeInput, Fin.append_left]
      conv_rhs => rw [hi2, hypercubeInput, Fin.append_left]
    · have hk1 : i = Fin.natAdd (f.vars n + q n) ⟨i.val - (f.vars n + q n), by omega⟩ := by
        ext; simp; omega
      have hk2 : emb n i = Fin.natAdd (f.vars n + q n)
          ⟨i.val - (f.vars n + q n), by have := hr'q n; omega⟩ := by
        ext; simp [emb]; omega
      conv_lhs => rw [hk1, hypercubeInput, Fin.append_right]
      conv_rhs => rw [hk2, hypercubeInput, Fin.append_right]

/-- Functional projection: `P` agrees functionally with a variable/constant substitution of `Q`. -/
@[expose] def IsFunProjection {σ τ : Type*} {K : Type*} [CommSemiring K]
    (P : MvPolynomial σ K) (Q : MvPolynomial τ K) : Prop :=
  ∃ ρ : τ → σ ⊕ K, PolyFunEq (projection ρ Q) P

/-- Functional `p`-projection between polynomial families. -/
@[expose] def IsFunPProjection {K : Type*} [CommSemiring K]
    (f g : PolynomialFamily K) : Prop :=
  ∃ t : ℕ → ℕ, PolynomiallyBounded t ∧ ∀ n, IsFunProjection (f.poly n) (g.poly (t n))

/-- Functional `VNP`-hardness under functional `p`-projections. -/
@[expose] def IsVNPFunHard {K : Type*} [CommSemiring K] (g : PolynomialFamily K) : Prop :=
  ∀ f ∈ VNPFull K, IsFunPProjection f g

/-! ### Algebraic Branching Programs (Weakest and General) -/

/-- Edge label in a weakest ABP: either an input variable `X i` or a constant `c ∈ K`
(with `c = 0`, i.e., `∞` in min-plus semirings, denoting an absent edge). -/
inductive WeakestLabel (K : Type*) (n : ℕ) : Type _
  /-- A variable edge label `X i`. -/
  | var (i : Fin n)
  /-- A constant edge label `c` (`0` = `∞` denotes an absent edge). -/
  | const (c : K)
deriving DecidableEq

namespace WeakestLabel

/-- Evaluate a weakest edge label at `x : Fin n → K`. -/
@[expose] def eval {K : Type*} {n : ℕ} (x : Fin n → K) : WeakestLabel K n → K
  | .var i => x i
  | .const c => c

@[simp] theorem eval_var {K : Type*} {n : ℕ} (x : Fin n → K) (i : Fin n) :
    (WeakestLabel.var i : WeakestLabel K n).eval x = x i := rfl

@[simp] theorem eval_const {K : Type*} {n : ℕ} (x : Fin n → K) (c : K) :
    (WeakestLabel.const c : WeakestLabel K n).eval x = c := rfl

/-- The formal polynomial corresponding to a weakest edge label. -/
@[expose] noncomputable def toPoly {K : Type*} [CommSemiring K] {n : ℕ} :
    WeakestLabel K n → MvPolynomial (Fin n) K
  | .var i => X i
  | .const c => C c

@[simp] theorem toPoly_var {K : Type*} [CommSemiring K] {n : ℕ} (i : Fin n) :
    (WeakestLabel.var i : WeakestLabel K n).toPoly = X i := rfl

@[simp] theorem toPoly_const {K : Type*} [CommSemiring K] {n : ℕ} (c : K) :
    (WeakestLabel.const c : WeakestLabel K n).toPoly = C c := rfl

@[simp] theorem eval_toPoly {K : Type*} [CommSemiring K] {n : ℕ}
    (l : WeakestLabel K n) (x : Fin n → K) :
    MvPolynomial.eval x l.toPoly = l.eval x := by
  cases l <;> simp [toPoly, eval]

end WeakestLabel

/-- A layered weakest algebraic branching program of width `w` over `K` in `n` variables.
Each layer `k < layers` is a `w × w` matrix of weakest edge labels (`var i` or `const c`). -/
structure WeakestABP (K : Type*) (n w : ℕ) where
  /-- Number of edge layers (`layers + 1` vertex layers). -/
  layers : ℕ
  /-- Edge labels from layer `k` to layer `k + 1`. -/
  edge : Fin layers → Matrix (Fin w) (Fin w) (WeakestLabel K n)
  /-- Start vertex in layer `0`. -/
  src : Fin w
  /-- End vertex in layer `layers`. -/
  snk : Fin w

namespace WeakestABP

variable {K : Type*} [CommSemiring K] {n w : ℕ}

/-- The `k`-th layer matrix of polynomials. -/
@[expose] noncomputable def layerPolyMatrix (Γ : WeakestABP K n w) (k : Fin Γ.layers) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K) :=
  Matrix.of fun u v => (Γ.edge k u v).toPoly

@[simp] theorem layerPolyMatrix_apply (Γ : WeakestABP K n w) (k : Fin Γ.layers) (u v : Fin w) :
    Γ.layerPolyMatrix k u v = (Γ.edge k u v).toPoly := rfl

theorem layerPolyMatrix_eq (Γ : WeakestABP K n w) (k : Fin Γ.layers) :
    Γ.layerPolyMatrix k = Matrix.of fun u v => (Γ.edge k u v).toPoly := rfl

/-- The product of all layer polynomial matrices. -/
@[expose] noncomputable def prodPolyMatrix (Γ : WeakestABP K n w) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K) :=
  (List.ofFn Γ.layerPolyMatrix).prod

theorem prodPolyMatrix_eq (Γ : WeakestABP K n w) :
    Γ.prodPolyMatrix = (List.ofFn Γ.layerPolyMatrix).prod := rfl

/-- The formal polynomial computed by `Γ`. -/
@[expose] noncomputable def poly (Γ : WeakestABP K n w) : MvPolynomial (Fin n) K :=
  Γ.prodPolyMatrix Γ.src Γ.snk

theorem poly_eq (Γ : WeakestABP K n w) :
    Γ.poly = Γ.prodPolyMatrix Γ.src Γ.snk := rfl

/-- The `k`-th layer matrix evaluated at `x`. -/
@[expose] def layerEvalMatrix (Γ : WeakestABP K n w) (x : Fin n → K) (k : Fin Γ.layers) :
    Matrix (Fin w) (Fin w) K :=
  Matrix.of fun u v => (Γ.edge k u v).eval x

omit [CommSemiring K] in
@[simp] theorem layerEvalMatrix_apply (Γ : WeakestABP K n w) (x : Fin n → K)
    (k : Fin Γ.layers) (u v : Fin w) :
    Γ.layerEvalMatrix x k u v = (Γ.edge k u v).eval x := rfl

omit [CommSemiring K] in
theorem layerEvalMatrix_eq (Γ : WeakestABP K n w) (x : Fin n → K) (k : Fin Γ.layers) :
    Γ.layerEvalMatrix x k = Matrix.of fun u v => (Γ.edge k u v).eval x := rfl

/-- Evaluate `Γ` at `x : Fin n → K`. -/
@[expose] def eval (Γ : WeakestABP K n w) (x : Fin n → K) : K :=
  (List.ofFn (Γ.layerEvalMatrix x)).prod Γ.src Γ.snk

theorem eval_eq (Γ : WeakestABP K n w) (x : Fin n → K) :
    Γ.eval x = (List.ofFn (Γ.layerEvalMatrix x)).prod Γ.src Γ.snk := rfl

/-- Number of non-zero (`≠ ∞`) edges in `Γ`. -/
noncomputable def edgeCount (Γ : WeakestABP K n w) : ℕ := by
  classical
  exact ∑ k : Fin Γ.layers, ∑ u : Fin w, ∑ v : Fin w,
    if Γ.edge k u v = .const 0 then 0 else 1

theorem edgeCount_eq [DecidableEq K] (Γ : WeakestABP K n w) :
    Γ.edgeCount = ∑ k : Fin Γ.layers, ∑ u : Fin w, ∑ v : Fin w,
      if Γ.edge k u v = .const 0 then 0 else 1 := by
  classical
  unfold edgeCount
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => ?_
  by_cases h : Γ.edge k u v = .const 0 <;> simp [h]

/-- Number of vertices in `Γ` (all `layers + 1` layers of width `w`). -/
@[expose] def vertexCount (Γ : WeakestABP K n w) : ℕ :=
  (Γ.layers + 1) * w

/-- Evaluating the formal polynomial of a weakest ABP equals evaluating the ABP directly. -/
theorem eval_poly (Γ : WeakestABP K n w) (x : Fin n → K) :
    MvPolynomial.eval x Γ.poly = Γ.eval x := by
  have hmat : (MvPolynomial.eval x).mapMatrix Γ.prodPolyMatrix =
      (List.ofFn (Γ.layerEvalMatrix x)).prod := by
    rw [prodPolyMatrix, map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun k => ?_))
    ext u v
    simp [layerPolyMatrix, layerEvalMatrix]
  exact congrFun (congrFun hmat Γ.src) Γ.snk

/-- A weakest ABP functionally computes `P` when `Γ.eval x = MvPolynomial.eval x P` for all `x`. -/
@[expose] def ComputesFun (Γ : WeakestABP K n w) (P : MvPolynomial (Fin n) K) : Prop :=
  ∀ x : Fin n → K, Γ.eval x = MvPolynomial.eval x P

/-- Product of layer matrices equals the sum over all paths of length `L`. -/
theorem list_prod_ofFn_apply {L : ℕ} (M : Fin L → Matrix (Fin w) (Fin w) K) (u v : Fin w) :
    (List.ofFn M).prod u v =
      ∑ p : {p : Fin (L + 1) → Fin w // p 0 = u ∧ p (Fin.last L) = v},
        ∏ k : Fin L, M k (p.1 k.castSucc) (p.1 k.succ) := by
  classical
  induction L generalizing u with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, Matrix.one_apply, Finset.univ_eq_empty,
      Finset.prod_empty, Finset.sum_const]
    by_cases huv : u = v
    · subst huv
      have hcard : Fintype.card {p : Fin 1 → Fin w // p 0 = u ∧ p (Fin.last 0) = u} = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨fun _ => u, rfl, rfl⟩, fun ⟨p, hp0, _⟩ => Subtype.ext (funext fun i => ?_)⟩
        rw [Fin.eq_zero i]
        exact hp0
      simp only [ite_true, Finset.card_univ, hcard, one_smul]
    · have hempty : IsEmpty {p : Fin 1 → Fin w // p 0 = u ∧ p (Fin.last 0) = v} :=
        ⟨fun ⟨p, hp0, hpl⟩ => huv (hp0.symm.trans hpl)⟩
      rw [ite_eq_right_iff.mpr (fun h => absurd h huv), Finset.card_univ, Fintype.card_eq_zero]
      simp
  | succ L ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [ih]
    simp_rw [Finset.mul_sum]
    let e : (Σ t : Fin w, {p : Fin (L + 1) → Fin w // p 0 = t ∧ p (Fin.last L) = v}) ≃
        {p : Fin (L + 2) → Fin w // p 0 = u ∧ p (Fin.last (L + 1)) = v} :=
      { toFun := fun ⟨t, ⟨p, hp0, hpl⟩⟩ =>
          ⟨Fin.cons u p, rfl, hpl⟩
        invFun := fun ⟨q, hq0, hql⟩ =>
          ⟨q 1, ⟨fun i => q i.succ, rfl, hql⟩⟩
        left_inv := fun ⟨t, ⟨p, hp0, hpl⟩⟩ => by
          cases hp0
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
          funext i
          simp
        right_inv := fun ⟨q, hq0, hql⟩ => by
          apply Subtype.ext
          funext i
          refine Fin.cases ?_ (fun j => by simp) i
          simpa using hq0.symm }
    rw [← Fintype.sum_sigma' (ι := Fin w)
      (α := fun t => {p : Fin (L + 1) → Fin w // p 0 = t ∧ p (Fin.last L) = v})
      (f := fun t x => M 0 u t * ∏ k : Fin L, M k.succ (x.1 k.castSucc) (x.1 k.succ))]
    refine Fintype.sum_equiv e _ _ fun ⟨t, ⟨p, hp0, hpl⟩⟩ => ?_
    rw [Fin.prod_univ_succ]
    simp only [e, Equiv.coe_fn_mk, Fin.castSucc_zero, Fin.cons_zero]
    have hcons1 : (Fin.cons u p : Fin (L + 2) → Fin w) (0 : Fin (L + 1)).succ = t := by
      rw [Fin.cons_succ]
      exact hp0
    rw [hcons1]
    refine congrArg (M 0 u t * ·) (Finset.prod_congr rfl fun k _ => ?_)
    rw [Fin.cons_succ]
    rfl

/-- Path-sum expansion of `WeakestABP.eval`. -/
theorem eval_eq_sum_paths (Γ : WeakestABP K n w) (x : Fin n → K) :
    Γ.eval x =
      ∑ p : {p : Fin (Γ.layers + 1) → Fin w // p 0 = Γ.src ∧ p (Fin.last Γ.layers) = Γ.snk},
        ∏ k : Fin Γ.layers, (Γ.edge k (p.1 k.castSucc) (p.1 k.succ)).eval x := by
  exact list_prod_ofFn_apply (Γ.layerEvalMatrix x) Γ.src Γ.snk

end WeakestABP

/-- An affine linear form `c₀ + ∑ i, c i * X i` over `K` in `n` variables, used as edge labels
in general ABPs (`§3.4`). -/
structure LinearForm (K : Type*) (n : ℕ) where
  /-- Constant term. -/
  const : K
  /-- Linear coefficients. -/
  coeff : Fin n → K

namespace LinearForm

/-- Evaluate a linear form at `x : Fin n → K`. -/
@[expose] def eval {K : Type*} [CommSemiring K] {n : ℕ} (L : LinearForm K n) (x : Fin n → K) : K :=
  L.const + ∑ i : Fin n, L.coeff i * x i

theorem eval_eq {K : Type*} [CommSemiring K] {n : ℕ} (L : LinearForm K n) (x : Fin n → K) :
    L.eval x = L.const + ∑ i : Fin n, L.coeff i * x i := rfl

/-- The formal polynomial of a linear form. -/
@[expose] noncomputable def toPoly {K : Type*} [CommSemiring K] {n : ℕ} (L : LinearForm K n) :
    MvPolynomial (Fin n) K :=
  C L.const + ∑ i : Fin n, C (L.coeff i) * X i

theorem toPoly_eq {K : Type*} [CommSemiring K] {n : ℕ} (L : LinearForm K n) :
    L.toPoly = C L.const + ∑ i : Fin n, C (L.coeff i) * X i := rfl

@[simp] theorem eval_toPoly {K : Type*} [CommSemiring K] {n : ℕ}
    (L : LinearForm K n) (x : Fin n → K) :
    MvPolynomial.eval x L.toPoly = L.eval x := by
  simp [toPoly, eval]

end LinearForm

/-- A layered general ABP of width `w` whose edge labels are linear forms (`§3.4`). -/
structure GeneralABP (K : Type*) (n w : ℕ) where
  /-- Number of edge layers. -/
  layers : ℕ
  /-- Linear-form edge labels between consecutive layers. -/
  edge : Fin layers → Matrix (Fin w) (Fin w) (LinearForm K n)
  /-- Start vertex in layer `0`. -/
  src : Fin w
  /-- End vertex in layer `layers`. -/
  snk : Fin w

namespace GeneralABP

/-- Evaluate a general ABP at `x : Fin n → K`. -/
@[expose] def eval {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : GeneralABP K n w) (x : Fin n → K) : K :=
  (List.ofFn fun k => Matrix.of fun u v => (Γ.edge k u v).eval x).prod Γ.src Γ.snk

theorem eval_eq {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : GeneralABP K n w) (x : Fin n → K) :
    Γ.eval x = (List.ofFn fun k => Matrix.of fun u v => (Γ.edge k u v).eval x).prod Γ.src Γ.snk :=
      rfl

/-- A general ABP functionally computes `P`. -/
@[expose] def ComputesFun {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : GeneralABP K n w) (P : MvPolynomial (Fin n) K) : Prop :=
  ∀ x : Fin n → K, Γ.eval x = MvPolynomial.eval x P

end GeneralABP

/-! ### Alternating depth-`2p` `⊕ ⊗ ... ⊕ ⊗` formulas (`§5`) -/

/-- An un-indexed alternating formula tree over `K` in `n` variables (`§5`):
- `leaf l`: level-0 input or constant
- `prod cs`: odd-level product gate (`⊗`)
- `sum cs`: even-level sum gate (`⊕`)
The depth predicate `IsAltLevel d F` characterizes strict alternation of depth `d`. -/
inductive AltFormula (K : Type*) (n : ℕ) : Type _
  /-- Level `0`: a leaf (variable or constant). -/
  | leaf (l : WeakestLabel K n)
  /-- Product (`⊗`) gate over a list of child subformulas. -/
  | prod (children : List (AltFormula K n))
  /-- Sum (`⊕`) gate over a list of child subformulas. -/
  | sum (children : List (AltFormula K n))

namespace AltFormula

/-- Predicate stating that `F` is a strictly alternating formula of level `d`:
level `0` is a leaf; odd levels `2k + 1` are `prod` gates whose children are at level `2k`;
even positive levels `2k + 2` are `sum` gates whose children are at level `2k + 1`. -/
inductive IsAltLevel {K : Type*} {n : ℕ} : ℕ → AltFormula K n → Prop
  /-- A leaf is at level `0`. -/
  | leaf (l : WeakestLabel K n) : IsAltLevel 0 (.leaf l)
  /-- A `prod` gate with all children at level `2k` is at level `2k + 1`. -/
  | prod {k : ℕ} (cs : List (AltFormula K n)) (h : ∀ c ∈ cs, IsAltLevel (2 * k) c) :
      IsAltLevel (2 * k + 1) (.prod cs)
  /-- A `sum` gate with all children at level `2k + 1` is at level `2k + 2`. -/
  | sum {k : ℕ} (cs : List (AltFormula K n)) (h : ∀ c ∈ cs, IsAltLevel (2 * k + 1) c) :
      IsAltLevel (2 * k + 2) (.sum cs)

/-- Evaluate an alternating formula at `x : Fin n → K`. -/
@[expose] def eval {K : Type*} [CommSemiring K] {n : ℕ} : AltFormula K n → (Fin n → K) → K
  | .leaf l, x => l.eval x
  | .prod cs, x => (cs.map (fun c => eval c x)).prod
  | .sum cs, x => (cs.map (fun c => eval c x)).sum

/-- Evaluating a leaf `AltFormula` evaluates its label. -/
@[simp] theorem eval_leaf {K : Type*} [CommSemiring K] {n : ℕ}
    (l : WeakestLabel K n) (x : Fin n → K) :
    (AltFormula.leaf l : AltFormula K n).eval x = l.eval x := by
  simp only [eval]

/-- Evaluating a product `AltFormula` multiplies child evaluations. -/
@[simp] theorem eval_prod {K : Type*} [CommSemiring K] {n : ℕ}
    (cs : List (AltFormula K n)) (x : Fin n → K) :
    (AltFormula.prod cs : AltFormula K n).eval x = (cs.map (fun c => eval c x)).prod := by
  simp only [eval]

/-- Evaluating a sum `AltFormula` sums child evaluations. -/
@[simp] theorem eval_sum {K : Type*} [CommSemiring K] {n : ℕ}
    (cs : List (AltFormula K n)) (x : Fin n → K) :
    (AltFormula.sum cs : AltFormula K n).eval x = (cs.map (fun c => eval c x)).sum := by
  simp only [eval]

/-- Formal polynomial computed by an alternating formula. -/
noncomputable def poly {K : Type*} [CommSemiring K] {n : ℕ} :
    AltFormula K n → MvPolynomial (Fin n) K
  | .leaf l => l.toPoly
  | .prod cs => (cs.map poly).prod
  | .sum cs => (cs.map poly).sum

/-- Evaluating the formal polynomial of an `AltFormula` agrees with `AltFormula.eval`. -/
theorem eval_poly {K : Type*} [CommSemiring K] {n : ℕ}
    (F : AltFormula K n) (x : Fin n → K) :
    MvPolynomial.eval x F.poly = F.eval x := by
  match F with
  | .leaf l => simp [poly]
  | .prod cs =>
    simp only [poly, eval_prod, map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun c _ => eval_poly c x
  | .sum cs =>
    simp only [poly, eval_sum, map_list_sum, List.map_map]
    congr 1
    exact List.map_congr_left fun c _ => eval_poly c x

/-- Size (total number of nodes: gates plus leaves) of an alternating formula. -/
@[expose] def size {K : Type*} {n : ℕ} : AltFormula K n → ℕ
  | .leaf _ => 1
  | .prod cs => 1 + (cs.map size).sum
  | .sum cs => 1 + (cs.map size).sum

/-- Size of a leaf `AltFormula` is `1`. -/
@[simp] theorem size_leaf {K : Type*} {n : ℕ} (l : WeakestLabel K n) :
    (AltFormula.leaf l : AltFormula K n).size = 1 := by
  simp only [size]

/-- Size of a product `AltFormula` is `1` plus the sum of child sizes. -/
@[simp] theorem size_prod {K : Type*} {n : ℕ} (cs : List (AltFormula K n)) :
    (AltFormula.prod cs : AltFormula K n).size = 1 + (cs.map size).sum := by
  simp only [size]

/-- Size of a sum `AltFormula` is `1` plus the sum of child sizes. -/
@[simp] theorem size_sum {K : Type*} {n : ℕ} (cs : List (AltFormula K n)) :
    (AltFormula.sum cs : AltFormula K n).size = 1 + (cs.map size).sum := by
  simp only [size]

/-- Every alternating formula has strictly positive size. -/
theorem size_pos {K : Type*} {n : ℕ} (F : AltFormula K n) : 0 < F.size := by
  cases F <;> simp

end AltFormula

end Papers.lipics_icalp_2026_132
