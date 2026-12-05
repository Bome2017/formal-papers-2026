module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "On Factoring
   Quantum-Plane Skew Polynomials over $\mathbb{Q}(ω)(t)$", arXiv:2607.02751,
   https://arxiv.org/abs/2607.02751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02751.EffectiveCentral
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Zero-Inversion Exact Algebraic Arithmetic over Explicit Extensions `ℚ[Y] / (P)`

Concrete non-dependent code types and computable ring/polynomial arithmetic for explicit finite
extensions `E = ℚ[Y] / (P)` (`P ∈ ℚ[Y]` monic irreducible), parameterized uniformly by `P` as a
runtime input (supporting **Theorem 12.2** in the standard exact algebraic model over `ℚ̄`).

## Main definitions

- `RawAlgElem`, `RawAlgPoly`: non-dependent code types for elements of `ℚ[Y]/(P)` and univariate
  polynomials `(ℚ[Y]/(P))[u]`.
- `rawAlgMod`, `rawAlgAdd`, `rawAlgNeg`, `rawAlgSub`, `rawAlgMul`, `rawAlgPow`, `rawAlgEqb`,
  `rawAlgScaleRat`, `rawAlgEvalRatPoly`: computable ring operations in `ℚ[Y]/(P)`.
- `rawPolyAdd`, `rawPolySub`, `rawPolyScale`, `rawPolyMul`, `rawPolyPow`, `rawPolyIsZero`,
  `rawPolyEqb`, `rawPolyEvalNat`, `rawPolyLinear`, `rawPolyProdLinear`, `rawPolyDilate`:
  computable polynomial operations over `ℚ[Y]/(P)`.

## Main results

- Semantic evaluation lemmas (`rawAlgVal_*`, `rawAlgEqb_iff`, `rawPolyVal_*`, `rawPolyEqb_iff`)
  for every `ℚ`-embedding `ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k`.
- Uniform Turing computability (`comp_rawAlg*`, `comp_rawPoly*`) in `(P, …)`.
-/

namespace Papers.arxiv_2607_02751

public section

section RawAlgebraicArithmetic

open Polynomial

/-- Element of an explicit finite extension `ℚ[Y]/(P)` coded as a polynomial in `ℚ[Y]`. -/
abbrev RawAlgElem := List effectiveRat.Code

/-- Univariate polynomial over `ℚ[Y]/(P)` (used for `E[t]`, `E[T]`, and `E[χ]`). -/
abbrev RawAlgPoly := List RawAlgElem

/-! ### Part 1: Computable Ring Arithmetic in `ℚ[Y]/(P)` Parameterized by `P` -/

/-- Zero element of `ℚ[Y]/(P)`. -/
def rawAlgZero : RawAlgElem := []

/-- Multiplicative identity of `ℚ[Y]/(P)`. -/
noncomputable def rawAlgOne : RawAlgElem := polyOne effectiveRat

/-- Reduction modulo `P` in `ℚ[Y]`. -/
noncomputable def rawAlgMod (P a : RawAlgElem) : RawAlgElem :=
  (polyDivMod effectiveRat a P).2

/-- Addition in `ℚ[Y]/(P)`. -/
noncomputable def rawAlgAdd (P a b : RawAlgElem) : RawAlgElem :=
  rawAlgMod P (polyAdd effectiveRat a b)

/-- Negation in `ℚ[Y]/(P)`. -/
noncomputable def rawAlgNeg (P a : RawAlgElem) : RawAlgElem :=
  rawAlgMod P (polyNeg effectiveRat a)

/-- Subtraction in `ℚ[Y]/(P)`. -/
noncomputable def rawAlgSub (P a b : RawAlgElem) : RawAlgElem :=
  rawAlgMod P (polySub effectiveRat a b)

/-- Multiplication in `ℚ[Y]/(P)`. -/
noncomputable def rawAlgMul (P a b : RawAlgElem) : RawAlgElem :=
  rawAlgMod P (polyMul effectiveRat a b)

/-- Natural-number power in `ℚ[Y]/(P)` via `foldl` over `List.range n`. -/
noncomputable def rawAlgPow (P a : RawAlgElem) (n : ℕ) : RawAlgElem :=
  (List.range n).foldl (fun acc _ => rawAlgMul P acc a) rawAlgOne

/-- Equality test in `ℚ[Y]/(P)` (exact whenever `polyVal effectiveRat P` is irreducible). -/
noncomputable def rawAlgEqb (P a b : RawAlgElem) : Bool :=
  polyIsZero effectiveRat (rawAlgSub P a b)

/-- Scalar multiplication by `q ∈ ℚ` in `ℚ[Y]/(P)`. -/
noncomputable def rawAlgScaleRat (P : RawAlgElem) (q : effectiveRat.Code) (a : RawAlgElem) :
    RawAlgElem :=
  rawAlgMod P (polyScale effectiveRat q a)

/-- Evaluate a rational polynomial `f ∈ ℚ[Y]` at `x ∈ ℚ[Y]/(P)` via Horner's rule. -/
noncomputable def rawAlgEvalRatPoly (P f x : RawAlgElem) : RawAlgElem :=
  f.foldr (fun c acc => rawAlgAdd P [c] (rawAlgMul P x acc)) rawAlgZero

/-- Evaluation of `a : RawAlgElem` into a `ℚ`-field `k` via `ι : AdjoinRoot (polyVal P) →ₐ[ℚ] k`. -/
noncomputable def rawAlgVal {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (a : RawAlgElem) : k :=
  ι (AdjoinRoot.mk (polyVal effectiveRat P) (polyVal effectiveRat a))

theorem rawAlgVal_eq {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (a : RawAlgElem) :
    rawAlgVal ι a = ι (AdjoinRoot.mk (polyVal effectiveRat P) (polyVal effectiveRat a)) := by
  rfl

theorem rawAlgVal_zero {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) :
    rawAlgVal ι rawAlgZero = 0 := by
  simp [rawAlgVal, rawAlgZero, polyVal_nil]

theorem rawAlgVal_one {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) :
    rawAlgVal ι rawAlgOne = 1 := by
  simp [rawAlgVal, rawAlgOne, polyVal_one]

theorem rawAlgVal_mod {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (a : RawAlgElem) :
    rawAlgVal ι (rawAlgMod P a) = rawAlgVal ι a := by
  have hdm := (polyDivMod_eq_div_mod effectiveRat (a := a) hP).2
  have hmod : polyVal effectiveRat a =
      polyVal effectiveRat P * (polyVal effectiveRat a / polyVal effectiveRat P) +
      polyVal effectiveRat a % polyVal effectiveRat P :=
    (EuclideanDomain.div_add_mod (polyVal effectiveRat a) (polyVal effectiveRat P)).symm
  rw [rawAlgVal, rawAlgVal, rawAlgMod, hdm]
  congr 1
  have hmkP : AdjoinRoot.mk (polyVal effectiveRat P) (polyVal effectiveRat P) = 0 :=
    AdjoinRoot.mk_self
  have h1 := congrArg (AdjoinRoot.mk (polyVal effectiveRat P)) hmod
  simp only [map_add, map_mul, hmkP, zero_mul, zero_add] at h1
  exact h1.symm

theorem rawAlgVal_add {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (a b : RawAlgElem) :
    rawAlgVal ι (rawAlgAdd P a b) = rawAlgVal ι a + rawAlgVal ι b := by
  rw [rawAlgAdd, rawAlgVal_mod hP, rawAlgVal, polyVal_add, map_add, map_add]
  rfl

theorem rawAlgVal_neg {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (a : RawAlgElem) :
    rawAlgVal ι (rawAlgNeg P a) = -rawAlgVal ι a := by
  rw [rawAlgNeg, rawAlgVal_mod hP, rawAlgVal, polyVal_neg, map_neg, map_neg]
  rfl

theorem rawAlgVal_sub {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (a b : RawAlgElem) :
    rawAlgVal ι (rawAlgSub P a b) = rawAlgVal ι a - rawAlgVal ι b := by
  rw [rawAlgSub, rawAlgVal_mod hP, rawAlgVal, polyVal_sub, map_sub, map_sub]
  rfl

theorem rawAlgVal_mul {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (a b : RawAlgElem) :
    rawAlgVal ι (rawAlgMul P a b) = rawAlgVal ι a * rawAlgVal ι b := by
  rw [rawAlgMul, rawAlgVal_mod hP, rawAlgVal, polyVal_mul, map_mul, map_mul]
  rfl

theorem rawAlgVal_pow {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (a : RawAlgElem) (n : ℕ) :
    rawAlgVal ι (rawAlgPow P a n) = rawAlgVal ι a ^ n := by
  rw [rawAlgPow]
  induction n with
  | zero => simp [rawAlgVal_one]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      rawAlgVal_mul hP, ih, pow_succ]

theorem rawAlgVal_scaleRat {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (q : effectiveRat.Code) (a : RawAlgElem) :
    rawAlgVal ι (rawAlgScaleRat P q a) = algebraMap ℚ k (effectiveRat.val q) * rawAlgVal ι a := by
  rw [rawAlgScaleRat, rawAlgVal_mod hP, rawAlgVal, polyVal_scale, map_mul, map_mul,
    AdjoinRoot.mk_C]
  exact congrArg (· * rawAlgVal ι a) (ι.commutes (effectiveRat.val q))

theorem rawAlgVal_evalRatPoly {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (f x : RawAlgElem) :
    rawAlgVal ι (rawAlgEvalRatPoly P f x) =
      Polynomial.aeval (rawAlgVal ι x) (polyVal effectiveRat f) := by
  induction f with
  | nil => simp [rawAlgEvalRatPoly, rawAlgVal_zero, polyVal_nil]
  | cons c t ih =>
    rw [rawAlgEvalRatPoly, List.foldr_cons, rawAlgVal_add hP, rawAlgVal_mul hP,
      ← rawAlgEvalRatPoly, ih, polyVal_cons, map_add, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X]
    have hc : rawAlgVal ι [c] = algebraMap ℚ k (effectiveRat.val c) := by
      rw [rawAlgVal, polyVal_cons, polyVal_nil, mul_zero, add_zero, AdjoinRoot.mk_C]
      exact ι.commutes (effectiveRat.val c)
    rw [hc]

theorem rawAlgEqb_iff {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (a b : RawAlgElem) :
    rawAlgEqb P a b = true ↔ rawAlgVal ι a = rawAlgVal ι b := by
  have : Fact (Irreducible (polyVal effectiveRat P)) := ⟨hP⟩
  have hP0 : polyVal effectiveRat P ≠ 0 := hP.ne_zero
  rw [rawAlgEqb, polyIsZero_iff, rawAlgSub, rawAlgMod,
    (polyDivMod_eq_div_mod effectiveRat (a := polySub effectiveRat a b) hP0).2, polyVal_sub,
    EuclideanDomain.mod_eq_zero]
  have hker : polyVal effectiveRat P ∣ polyVal effectiveRat a - polyVal effectiveRat b ↔
      AdjoinRoot.mk (polyVal effectiveRat P) (polyVal effectiveRat a - polyVal effectiveRat b) =
        0 := by
    rw [AdjoinRoot.mk_eq_zero]
  rw [hker, map_sub, sub_eq_zero]
  constructor
  · intro h; simp only [rawAlgVal, h]
  · intro h; exact ι.toRingHom.injective h

/-! #### Computability of `ℚ[Y]/(P)` Operations -/

theorem comp_rawAlgMod :
    @Computable₂ RawAlgElem RawAlgElem RawAlgElem
      (@Primcodable.list _ effectiveRat.prim) (@Primcodable.list _ effectiveRat.prim)
      (@Primcodable.list _ effectiveRat.prim) rawAlgMod := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact Computable.snd.comp ((comp_polyDivMod effectiveRat).comp Computable.snd Computable.fst)

theorem comp_rawAlgAdd :
    @Computable (RawAlgElem × RawAlgElem × RawAlgElem) RawAlgElem
      (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
        (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
          (@Primcodable.list _ effectiveRat.prim)))
      (@Primcodable.list _ effectiveRat.prim)
      (fun t => rawAlgAdd t.1 t.2.1 t.2.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact comp_rawAlgMod.comp Computable.fst
    ((comp_polyAdd effectiveRat).comp
      (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))

theorem comp_rawAlgNeg :
    @Computable₂ RawAlgElem RawAlgElem RawAlgElem
      (@Primcodable.list _ effectiveRat.prim) (@Primcodable.list _ effectiveRat.prim)
      (@Primcodable.list _ effectiveRat.prim) rawAlgNeg := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact comp_rawAlgMod.comp Computable.fst ((comp_polyNeg effectiveRat).comp Computable.snd)

theorem comp_rawAlgSub :
    @Computable (RawAlgElem × RawAlgElem × RawAlgElem) RawAlgElem
      (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
        (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
          (@Primcodable.list _ effectiveRat.prim)))
      (@Primcodable.list _ effectiveRat.prim)
      (fun t => rawAlgSub t.1 t.2.1 t.2.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact comp_rawAlgMod.comp Computable.fst
    ((comp_polySub effectiveRat).comp
      (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))

theorem comp_rawAlgMul :
    @Computable (RawAlgElem × RawAlgElem × RawAlgElem) RawAlgElem
      (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
        (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
          (@Primcodable.list _ effectiveRat.prim)))
      (@Primcodable.list _ effectiveRat.prim)
      (fun t => rawAlgMul t.1 t.2.1 t.2.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact comp_rawAlgMod.comp Computable.fst
    ((comp_polyMul effectiveRat).comp
      (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))

private theorem comp_rawAlgPow_aux {E : Type} [Primcodable E]
    (oneE : E) (mulE : E → E → E → E)
    (hmul : Computable fun t : E × E × E => mulE t.1 t.2.1 t.2.2) :
    Computable fun t : (E × E) × ℕ =>
      (List.range t.2).foldl (fun acc _ => mulE t.1.1 acc t.1.2) oneE :=
  computable_list_foldl
    (Primrec.list_range.to_comp.comp Computable.snd)
    (Computable.const oneE)
    (hmul.comp (Computable.pair
      (Computable.fst.comp (Computable.fst.comp Computable.fst))
      (Computable.pair (Computable.fst.comp Computable.snd)
        (Computable.snd.comp (Computable.fst.comp Computable.fst))))).to₂

theorem comp_rawAlgPow :
    @Computable ((RawAlgElem × RawAlgElem) × ℕ) RawAlgElem
      (@Primcodable.prod _ _
        (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
          (@Primcodable.list _ effectiveRat.prim)) _)
      (@Primcodable.list _ effectiveRat.prim)
      (fun t => rawAlgPow t.1.1 t.1.2 t.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact @comp_rawAlgPow_aux RawAlgElem _ rawAlgOne rawAlgMul comp_rawAlgMul

theorem comp_rawAlgEqb :
    @Computable (RawAlgElem × RawAlgElem × RawAlgElem) Bool
      (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
        (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
          (@Primcodable.list _ effectiveRat.prim)))
      _ (fun t => rawAlgEqb t.1 t.2.1 t.2.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact (comp_polyIsZero effectiveRat).comp comp_rawAlgSub

theorem comp_rawAlgScaleRat :
    @Computable (RawAlgElem × effectiveRat.Code × RawAlgElem) RawAlgElem
      (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
        (@Primcodable.prod _ _ effectiveRat.prim (@Primcodable.list _ effectiveRat.prim)))
      (@Primcodable.list _ effectiveRat.prim)
      (fun t => rawAlgScaleRat t.1 t.2.1 t.2.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact comp_rawAlgMod.comp Computable.fst
    ((comp_polyScale effectiveRat).comp
      (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))

private theorem comp_rawAlgEvalRatPoly_aux {C : Type} [Primcodable C]
    (addE mulE : List C → List C → List C → List C)
    (hadd : Computable fun t : List C × List C × List C => addE t.1 t.2.1 t.2.2)
    (hmul : Computable fun t : List C × List C × List C => mulE t.1 t.2.1 t.2.2) :
    Computable fun t : List C × List C × List C =>
      t.2.1.foldr (fun c acc => addE t.1 [c] (mulE t.1 t.2.2 acc)) [] := by
  have hstep : Computable fun p : (List C × List C × List C) × (C × List C) =>
      addE p.1.1 [p.2.1] (mulE p.1.1 p.1.2.2 p.2.2) :=
    hadd.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair
        (Primrec.list_cons.to_comp.comp (Computable.fst.comp Computable.snd)
          (Computable.const ([] : List C)))
        (hmul.comp (Computable.pair (Computable.fst.comp Computable.fst)
          (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst))
            (Computable.snd.comp Computable.snd))))))
  exact computable_list_foldr (Computable.fst.comp Computable.snd)
    (Computable.const ([] : List C)) hstep.to₂

theorem comp_rawAlgEvalRatPoly :
    @Computable (RawAlgElem × RawAlgElem × RawAlgElem) RawAlgElem
      (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
        (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
          (@Primcodable.list _ effectiveRat.prim)))
      (@Primcodable.list _ effectiveRat.prim)
      (fun t => rawAlgEvalRatPoly t.1 t.2.1 t.2.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact @comp_rawAlgEvalRatPoly_aux effectiveRat.Code effectiveRat.prim
    rawAlgAdd rawAlgMul comp_rawAlgAdd comp_rawAlgMul

/-! ### Part 2: Computable Univariate Polynomial Arithmetic over `ℚ[Y]/(P)` -/

/-- Zero polynomial in `(ℚ[Y]/(P))[u]`. -/
def rawPolyZero : RawAlgPoly := []

/-- Constant `1` polynomial in `(ℚ[Y]/(P))[u]`. -/
noncomputable def rawPolyOne : RawAlgPoly := [rawAlgOne]

/-- Polynomial addition in `(ℚ[Y]/(P))[u]`. -/
noncomputable def rawPolyAdd (P : RawAlgElem) (p q : RawAlgPoly) : RawAlgPoly :=
  (List.range (max p.length q.length)).map fun i =>
    rawAlgAdd P (p.getD i rawAlgZero) (q.getD i rawAlgZero)

/-- Polynomial subtraction in `(ℚ[Y]/(P))[u]`. -/
noncomputable def rawPolySub (P : RawAlgElem) (p q : RawAlgPoly) : RawAlgPoly :=
  (List.range (max p.length q.length)).map fun i =>
    rawAlgSub P (p.getD i rawAlgZero) (q.getD i rawAlgZero)

/-- Scalar multiplication in `(ℚ[Y]/(P))[u]`. -/
noncomputable def rawPolyScale (P c : RawAlgElem) (p : RawAlgPoly) : RawAlgPoly :=
  p.map (rawAlgMul P c)

/-- Rational scalar multiplication in `(ℚ[Y]/(P))[u]`. -/
noncomputable def rawPolyScaleRat (P : RawAlgElem) (q : effectiveRat.Code) (p : RawAlgPoly) :
    RawAlgPoly :=
  p.map (rawAlgScaleRat P q)

/-- Polynomial multiplication in `(ℚ[Y]/(P))[u]`. -/
noncomputable def rawPolyMul (P : RawAlgElem) (p q : RawAlgPoly) : RawAlgPoly :=
  p.foldr (fun c acc => rawPolyAdd P (rawPolyScale P c q) (rawAlgZero :: acc)) rawPolyZero

/-- Natural-number power of a polynomial in `(ℚ[Y]/(P))[u]` via `foldl`. -/
noncomputable def rawPolyPow (P : RawAlgElem) (p : RawAlgPoly) (n : ℕ) : RawAlgPoly :=
  (List.range n).foldl (fun acc _ => rawPolyMul P acc p) rawPolyOne

/-- Zero test in `(ℚ[Y]/(P))[u]`. -/
noncomputable def rawPolyIsZero (P : RawAlgElem) (p : RawAlgPoly) : Bool :=
  p.all fun c => rawAlgEqb P c rawAlgZero

/-- Equality test in `(ℚ[Y]/(P))[u]`. -/
noncomputable def rawPolyEqb (P : RawAlgElem) (p q : RawAlgPoly) : Bool :=
  rawPolyIsZero P (rawPolySub P p q)

/-- Evaluate `p ∈ (ℚ[Y]/(P))[T]` at natural number `n : ℕ`. -/
noncomputable def rawPolyEvalNat (P : RawAlgElem) (p : RawAlgPoly) (n : ℕ) : RawAlgElem :=
  p.foldr (fun c acc => rawAlgAdd P c (rawAlgScaleRat P (natCode effectiveRat n) acc)) rawAlgZero

/-- Linear factor `χ - α ∈ (ℚ[Y]/(P))[χ]`. -/
noncomputable def rawPolyLinear (P α : RawAlgElem) : RawAlgPoly :=
  [rawAlgNeg P α, rawAlgOne]

/-- Product of linear factors `∏_{α ∈ rs} (χ - α)` in `(ℚ[Y]/(P))[χ]`. -/
noncomputable def rawPolyProdLinear (P : RawAlgElem) (rs : List RawAlgElem) : RawAlgPoly :=
  rs.foldl (fun acc α => rawPolyMul P acc (rawPolyLinear P α)) rawPolyOne

/-- Dilation `p(ω t)` in `(ℚ[Y]/(P))[t]`. -/
noncomputable def rawPolyDilate (P ω : RawAlgElem) (p : RawAlgPoly) : RawAlgPoly :=
  (List.range p.length).map fun i => rawAlgMul P (rawAlgPow P ω i) (p.getD i rawAlgZero)

/-- Evaluation of `p : RawAlgPoly` into `k[X]` via `ι : AdjoinRoot (polyVal P) →ₐ[ℚ] k`. -/
noncomputable def rawPolyVal {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (p : RawAlgPoly) : k[X] :=
  p.foldr (fun c acc => Polynomial.C (rawAlgVal ι c) + acc * Polynomial.X) 0

theorem rawPolyVal_nil {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) :
    rawPolyVal ι [] = 0 := by rfl

theorem rawPolyVal_zero {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) :
    rawPolyVal ι rawPolyZero = 0 := by rfl

theorem rawPolyVal_cons {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (c : RawAlgElem) (t : RawAlgPoly) :
    rawPolyVal ι (c :: t) = Polynomial.C (rawAlgVal ι c) + rawPolyVal ι t * Polynomial.X := by rfl

theorem rawPolyVal_one {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) :
    rawPolyVal ι rawPolyOne = 1 := by
  simp [rawPolyOne, rawPolyVal_cons, rawPolyVal_nil, rawAlgVal_one]

theorem rawPolyVal_coeff {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (p : RawAlgPoly) (i : ℕ) :
    (rawPolyVal ι p).coeff i = rawAlgVal ι (p.getD i rawAlgZero) := by
  induction p generalizing i with
  | nil => simp [rawPolyVal_nil, rawAlgVal_zero]
  | cons c t ih =>
    cases i with
    | zero => simp [rawPolyVal_cons]
    | succ i => simp [rawPolyVal_cons, ih]

theorem rawPolyVal_natDegree_le_length {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (p : RawAlgPoly) :
    (rawPolyVal ι p).natDegree ≤ p.length := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [rawPolyVal_coeff, list_getD_of_le _ _ (le_of_lt hn), rawAlgVal_zero]

theorem rawPolyVal_add {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (p q : RawAlgPoly) :
    rawPolyVal ι (rawPolyAdd P p q) = rawPolyVal ι p + rawPolyVal ι q := by
  ext i
  rw [rawPolyVal_coeff, Polynomial.coeff_add, rawPolyVal_coeff, rawPolyVal_coeff, rawPolyAdd]
  by_cases hi : i < max p.length q.length
  · rw [list_getD_of_lt _ _ (by simp [hi]), List.getElem_map, List.getElem_range,
      rawAlgVal_add hP]
  · rw [list_getD_of_le _ _ (by simp; omega), rawAlgVal_zero,
      list_getD_of_le _ _ (by omega), list_getD_of_le _ _ (by omega), rawAlgVal_zero, add_zero]

theorem rawPolyVal_sub {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (p q : RawAlgPoly) :
    rawPolyVal ι (rawPolySub P p q) = rawPolyVal ι p - rawPolyVal ι q := by
  ext i
  rw [rawPolyVal_coeff, Polynomial.coeff_sub, rawPolyVal_coeff, rawPolyVal_coeff, rawPolySub]
  by_cases hi : i < max p.length q.length
  · rw [list_getD_of_lt _ _ (by simp [hi]), List.getElem_map, List.getElem_range,
      rawAlgVal_sub hP]
  · rw [list_getD_of_le _ _ (by simp; omega), rawAlgVal_zero,
      list_getD_of_le _ _ (by omega), list_getD_of_le _ _ (by omega), rawAlgVal_zero, sub_zero]

theorem rawPolyVal_scale {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (c : RawAlgElem) (p : RawAlgPoly) :
    rawPolyVal ι (rawPolyScale P c p) = Polynomial.C (rawAlgVal ι c) * rawPolyVal ι p := by
  induction p with
  | nil => simp [rawPolyScale, rawPolyVal_nil]
  | cons a t ih =>
    rw [rawPolyScale, List.map_cons, rawPolyVal_cons, rawPolyVal_cons, ← rawPolyScale, ih,
      rawAlgVal_mul hP, map_mul, mul_add, mul_assoc]

theorem rawPolyVal_mul {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (p q : RawAlgPoly) :
    rawPolyVal ι (rawPolyMul P p q) = rawPolyVal ι p * rawPolyVal ι q := by
  induction p with
  | nil => simp [rawPolyMul, rawPolyZero, rawPolyVal_nil]
  | cons a t ih =>
    rw [rawPolyMul, List.foldr_cons, ← rawPolyMul, rawPolyVal_add hP, rawPolyVal_scale hP,
      rawPolyVal_cons, rawPolyVal_cons, rawAlgVal_zero, map_zero, zero_add, ih]
    ring

theorem rawPolyVal_pow {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (p : RawAlgPoly) (n : ℕ) :
    rawPolyVal ι (rawPolyPow P p n) = rawPolyVal ι p ^ n := by
  rw [rawPolyPow]
  induction n with
  | zero => simp [rawPolyVal_one]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      rawPolyVal_mul hP, ih, pow_succ]

theorem rawPolyIsZero_iff {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (p : RawAlgPoly) :
    rawPolyIsZero P p = true ↔ rawPolyVal ι p = 0 := by
  rw [rawPolyIsZero, List.all_eq_true]
  constructor
  · intro hall
    ext i
    rw [rawPolyVal_coeff, Polynomial.coeff_zero]
    by_cases hi : i < p.length
    · rw [list_getD_of_lt _ _ hi]
      exact ((rawAlgEqb_iff hP ι _ _).mp (hall p[i] (List.getElem_mem hi))).trans
        (rawAlgVal_zero ι)
    · rw [list_getD_of_le _ _ (not_lt.mp hi), rawAlgVal_zero]
  · intro h0 c hc
    rw [List.mem_iff_getElem] at hc
    rcases hc with ⟨i, hi, rfl⟩
    rw [rawAlgEqb_iff hP ι, rawAlgVal_zero]
    have hcoeff := congrArg (fun f : k[X] => f.coeff i) h0
    rwa [rawPolyVal_coeff, list_getD_of_lt _ _ hi, Polynomial.coeff_zero] at hcoeff

theorem rawPolyEqb_iff {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (p q : RawAlgPoly) :
    rawPolyEqb P p q = true ↔ rawPolyVal ι p = rawPolyVal ι q := by
  rw [rawPolyEqb, rawPolyIsZero_iff hP ι, rawPolyVal_sub hP.ne_zero, sub_eq_zero]

theorem rawPolyVal_evalNat {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (p : RawAlgPoly) (n : ℕ) :
    rawAlgVal ι (rawPolyEvalNat P p n) = (rawPolyVal ι p).eval (n : k) := by
  induction p with
  | nil => simp [rawPolyEvalNat, rawAlgVal_zero, rawPolyVal_nil]
  | cons c t ih =>
    rw [rawPolyEvalNat, List.foldr_cons, ← rawPolyEvalNat, rawAlgVal_add hP, rawAlgVal_scaleRat hP,
      val_natCode, map_natCast, ih, rawPolyVal_cons, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, mul_comm]

theorem rawPolyVal_linear {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (α : RawAlgElem) :
    rawPolyVal ι (rawPolyLinear P α) = Polynomial.X - Polynomial.C (rawAlgVal ι α) := by
  simp only [rawPolyLinear, rawPolyVal_cons, rawPolyVal_nil, zero_mul, add_zero,
    rawAlgVal_neg hP, rawAlgVal_one, map_one, one_mul, map_neg]
  ring

theorem rawPolyVal_prodLinear {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (rs : List RawAlgElem) :
    rawPolyVal ι (rawPolyProdLinear P rs) =
      (rs.map fun α => Polynomial.X - Polynomial.C (rawAlgVal ι α)).prod := by
  suffices ∀ (acc : RawAlgPoly) (l : List RawAlgElem),
      rawPolyVal ι (l.foldl (fun a α => rawPolyMul P a (rawPolyLinear P α)) acc) =
        rawPolyVal ι acc * (l.map fun α => Polynomial.X - Polynomial.C (rawAlgVal ι α)).prod by
    simpa [rawPolyProdLinear, rawPolyVal_one] using this rawPolyOne rs
  intro acc l
  induction l generalizing acc with
  | nil => simp
  | cons α t ih =>
    rw [List.foldl_cons, ih, rawPolyVal_mul hP, rawPolyVal_linear hP, List.map_cons,
      List.prod_cons, mul_assoc]

theorem rawPolyVal_dilate {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (ω : RawAlgElem) (p : RawAlgPoly) :
    rawPolyVal ι (rawPolyDilate P ω p) =
      (rawPolyVal ι p).comp (Polynomial.C (rawAlgVal ι ω) * Polynomial.X) := by
  have hcomp_coeff : ∀ (Q : k[X]) (c : k) (i : ℕ),
      (Q.comp (Polynomial.C c * Polynomial.X)).coeff i = Q.coeff i * c ^ i := by
    intro Q c i
    induction Q using Polynomial.induction_on' with
    | add a b ha hb => simp [Polynomial.add_comp, ha, hb, add_mul]
    | monomial j a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
        ← map_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
  ext i
  rw [hcomp_coeff, rawPolyVal_coeff, rawPolyVal_coeff, rawPolyDilate]
  by_cases hi : i < p.length
  · rw [list_getD_of_lt _ _ (by simp [hi]), List.getElem_map, List.getElem_range,
      rawAlgVal_mul hP, rawAlgVal_pow hP, mul_comm]
  · rw [list_getD_of_le _ _ (by simp; omega), list_getD_of_le _ _ (not_lt.mp hi),
      rawAlgVal_zero, zero_mul]

/-! #### Computability of Univariate Polynomial Operations over `ℚ[Y]/(P)` -/

private theorem comp_rawPolyZip_aux {E : Type} [Primcodable E]
    (zeroE : E) (opE : E → E → E → E)
    (hop : Computable fun t : E × E × E => opE t.1 t.2.1 t.2.2) :
    Computable fun t : E × List E × List E =>
      (List.range (max t.2.1.length t.2.2.length)).map fun i =>
        opE t.1 (t.2.1.getD i zeroE) (t.2.2.getD i zeroE) := by
  have hlen : Computable fun t : E × List E × List E => max t.2.1.length t.2.2.length :=
    Primrec.nat_max.to_comp.comp
      (Primrec.list_length.to_comp.comp (Computable.fst.comp Computable.snd))
      (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd))
  have helem : Computable₂ fun (t : E × List E × List E) (i : ℕ) =>
      opE t.1 (t.2.1.getD i zeroE) (t.2.2.getD i zeroE) :=
    hop.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair
        ((Primrec.list_getD zeroE).to_comp.comp
          (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd)
        ((Primrec.list_getD zeroE).to_comp.comp
          (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd)))
  exact computable_list_map (Primrec.list_range.to_comp.comp hlen) helem

theorem comp_rawPolyAdd :
    @Computable (RawAlgElem × RawAlgPoly × RawAlgPoly) RawAlgPoly
      (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
        (@Primcodable.prod _ _ (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))))
      (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
      (fun t => rawPolyAdd t.1 t.2.1 t.2.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact @comp_rawPolyZip_aux RawAlgElem _ rawAlgZero rawAlgAdd comp_rawAlgAdd

theorem comp_rawPolySub :
    @Computable (RawAlgElem × RawAlgPoly × RawAlgPoly) RawAlgPoly
      (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
        (@Primcodable.prod _ _ (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))))
      (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
      (fun t => rawPolySub t.1 t.2.1 t.2.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact @comp_rawPolyZip_aux RawAlgElem _ rawAlgZero rawAlgSub comp_rawAlgSub

private theorem comp_rawPolyScale_aux {E : Type} [Primcodable E]
    (mulE : E → E → E → E)
    (hmul : Computable fun t : E × E × E => mulE t.1 t.2.1 t.2.2) :
    Computable fun t : E × E × List E => t.2.2.map (mulE t.1 t.2.1) :=
  computable_list_map (Computable.snd.comp Computable.snd)
    (hmul.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
        Computable.snd))).to₂

theorem comp_rawPolyScale :
    @Computable (RawAlgElem × RawAlgElem × RawAlgPoly) RawAlgPoly
      (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
        (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))))
      (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
      (fun t => rawPolyScale t.1 t.2.1 t.2.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact @comp_rawPolyScale_aux RawAlgElem _ rawAlgMul comp_rawAlgMul

private theorem comp_rawPolyMul_aux {E : Type} [Primcodable E]
    (zeroE : E)
    (pAdd : E → List E → List E → List E) (pScale : E → E → List E → List E)
    (hAdd : Computable fun t : E × List E × List E => pAdd t.1 t.2.1 t.2.2)
    (hScale : Computable fun t : E × E × List E => pScale t.1 t.2.1 t.2.2) :
    Computable fun t : E × List E × List E =>
      t.2.1.foldr (fun c acc => pAdd t.1 (pScale t.1 c t.2.2) (zeroE :: acc)) [] := by
  have hstep : Computable fun p : (E × List E × List E) × (E × List E) =>
      pAdd p.1.1 (pScale p.1.1 p.2.1 p.1.2.2) (zeroE :: p.2.2) :=
    hAdd.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair
        (hScale.comp (Computable.pair (Computable.fst.comp Computable.fst)
          (Computable.pair (Computable.fst.comp Computable.snd)
            (Computable.snd.comp (Computable.snd.comp Computable.fst)))))
        (Primrec.list_cons.to_comp.comp (Computable.const zeroE)
          (Computable.snd.comp Computable.snd))))
  exact computable_list_foldr (Computable.fst.comp Computable.snd)
    (Computable.const ([] : List E)) hstep.to₂

theorem comp_rawPolyMul :
    @Computable (RawAlgElem × RawAlgPoly × RawAlgPoly) RawAlgPoly
      (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
        (@Primcodable.prod _ _ (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))))
      (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
      (fun t => rawPolyMul t.1 t.2.1 t.2.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact @comp_rawPolyMul_aux RawAlgElem _ rawAlgZero rawPolyAdd rawPolyScale
    comp_rawPolyAdd comp_rawPolyScale

private theorem comp_rawPolyPow_aux {E : Type} [Primcodable E]
    (oneP : List E) (pMul : E → List E → List E → List E)
    (hMul : Computable fun t : E × List E × List E => pMul t.1 t.2.1 t.2.2) :
    Computable fun t : (E × List E) × ℕ =>
      (List.range t.2).foldl (fun acc _ => pMul t.1.1 acc t.1.2) oneP :=
  computable_list_foldl
    (Primrec.list_range.to_comp.comp Computable.snd)
    (Computable.const oneP)
    (hMul.comp (Computable.pair
      (Computable.fst.comp (Computable.fst.comp Computable.fst))
      (Computable.pair (Computable.fst.comp Computable.snd)
        (Computable.snd.comp (Computable.fst.comp Computable.fst))))).to₂

theorem comp_rawPolyPow :
    @Computable ((RawAlgElem × RawAlgPoly) × ℕ) RawAlgPoly
      (@Primcodable.prod _ _
        (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))) _)
      (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
      (fun t => rawPolyPow t.1.1 t.1.2 t.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact @comp_rawPolyPow_aux RawAlgElem _ rawPolyOne rawPolyMul comp_rawPolyMul

private theorem comp_rawPolyIsZero_aux {E : Type} [Primcodable E]
    (zeroE : E) (eqbE : E → E → E → Bool)
    (heqb : Computable fun t : E × E × E => eqbE t.1 t.2.1 t.2.2) :
    Computable₂ fun (P : E) (p : List E) => p.all fun c => eqbE P c zeroE :=
  computable_list_all Computable.snd
    (heqb.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair Computable.snd (Computable.const zeroE)))).to₂

theorem comp_rawPolyIsZero :
    @Computable₂ RawAlgElem RawAlgPoly Bool
      (@Primcodable.list _ effectiveRat.prim)
      (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim)) _
      rawPolyIsZero := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact @comp_rawPolyIsZero_aux RawAlgElem _ rawAlgZero rawAlgEqb comp_rawAlgEqb

theorem comp_rawPolyEqb :
    @Computable (RawAlgElem × RawAlgPoly × RawAlgPoly) Bool
      (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
        (@Primcodable.prod _ _ (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim)))) _
      (fun t => rawPolyEqb t.1 t.2.1 t.2.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact comp_rawPolyIsZero.comp Computable.fst comp_rawPolySub

private theorem comp_rawPolyEvalNat_aux {C E : Type} [Primcodable C] [Primcodable E]
    (zeroE : E) (nCode : ℕ → C) (addE : E → E → E → E) (scE : E → C → E → E)
    (hnCode : Computable nCode)
    (hadd : Computable fun t : E × E × E => addE t.1 t.2.1 t.2.2)
    (hsc : Computable fun t : E × C × E => scE t.1 t.2.1 t.2.2) :
    Computable fun t : E × List E × ℕ =>
      t.2.1.foldr (fun c acc => addE t.1 c (scE t.1 (nCode t.2.2) acc)) zeroE := by
  have hstep : Computable fun p : (E × List E × ℕ) × (E × E) =>
      addE p.1.1 p.2.1 (scE p.1.1 (nCode p.1.2.2) p.2.2) :=
    hadd.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.fst.comp Computable.snd)
        (hsc.comp (Computable.pair (Computable.fst.comp Computable.fst)
          (Computable.pair (hnCode.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
            (Computable.snd.comp Computable.snd))))))
  exact computable_list_foldr (Computable.fst.comp Computable.snd)
    (Computable.const zeroE) hstep.to₂

theorem comp_rawPolyEvalNat :
    @Computable (RawAlgElem × RawAlgPoly × ℕ) RawAlgElem
      (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
        (@Primcodable.prod _ _ (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim)) _))
      (@Primcodable.list _ effectiveRat.prim)
      (fun t => rawPolyEvalNat t.1 t.2.1 t.2.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact @comp_rawPolyEvalNat_aux effectiveRat.Code RawAlgElem _ _ rawAlgZero
    (natCode effectiveRat) rawAlgAdd rawAlgScaleRat (comp_natCode effectiveRat)
    comp_rawAlgAdd comp_rawAlgScaleRat

private theorem comp_rawPolyProdLinear_aux {E : Type} [Primcodable E]
    (oneE : E) (negE : E → E → E) (pMul : E → List E → List E → List E)
    (hneg : Computable₂ negE)
    (hMul : Computable fun t : E × List E × List E => pMul t.1 t.2.1 t.2.2) :
    Computable₂ fun (P : E) (rs : List E) =>
      rs.foldl (fun acc α => pMul P acc [negE P α, oneE]) [oneE] := by
  have hlin : Computable fun p : (E × List E) × (List E × E) => [negE p.1.1 p.2.2, oneE] :=
    Primrec.list_cons.to_comp.comp
      (hneg.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.snd))
      (Computable.const [oneE])
  have hstep : Computable fun p : (E × List E) × (List E × E) =>
      pMul p.1.1 p.2.1 [negE p.1.1 p.2.2, oneE] :=
    hMul.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.fst.comp Computable.snd) hlin))
  exact computable_list_foldl Computable.snd (Computable.const [oneE]) hstep.to₂

theorem comp_rawPolyProdLinear :
    @Computable₂ RawAlgElem (List RawAlgElem) RawAlgPoly
      (@Primcodable.list _ effectiveRat.prim)
      (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
      (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
      rawPolyProdLinear := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact @comp_rawPolyProdLinear_aux RawAlgElem _ rawAlgOne rawAlgNeg rawPolyMul
    comp_rawAlgNeg comp_rawPolyMul

private theorem comp_rawPolyDilate_aux {E : Type} [Primcodable E]
    (zeroE : E) (mulE : E → E → E → E) (powE : E → E → ℕ → E)
    (hmul : Computable fun t : E × E × E => mulE t.1 t.2.1 t.2.2)
    (hpow : Computable fun t : (E × E) × ℕ => powE t.1.1 t.1.2 t.2) :
    Computable fun t : E × E × List E =>
      (List.range t.2.2.length).map fun i => mulE t.1 (powE t.1 t.2.1 i) (t.2.2.getD i zeroE) := by
  have hr : Computable fun t : E × E × List E => List.range t.2.2.length :=
    Primrec.list_range.to_comp.comp
      (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd))
  have helem : Computable₂ fun (t : E × E × List E) (i : ℕ) =>
      mulE t.1 (powE t.1 t.2.1 i) (t.2.2.getD i zeroE) :=
    hmul.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair
        (hpow.comp (Computable.pair
          (Computable.pair (Computable.fst.comp Computable.fst)
            (Computable.fst.comp (Computable.snd.comp Computable.fst)))
          Computable.snd))
        ((Primrec.list_getD zeroE).to_comp.comp
          (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd)))
  exact computable_list_map hr helem

theorem comp_rawPolyDilate :
    @Computable (RawAlgElem × RawAlgElem × RawAlgPoly) RawAlgPoly
      (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
        (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))))
      (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
      (fun t => rawPolyDilate t.1 t.2.1 t.2.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact @comp_rawPolyDilate_aux RawAlgElem _ rawAlgZero rawAlgMul rawAlgPow
    comp_rawAlgMul comp_rawAlgPow

end RawAlgebraicArithmetic

end

end Papers.arxiv_2607_02751
