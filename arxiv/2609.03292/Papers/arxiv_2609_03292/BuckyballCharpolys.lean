module

/- Source paper attribution (adapted work):
   Adapted from: George Henderson-Walshe (G. Henderson-Walshe), "The Buckyball Spectrum",
   arXiv:2609.03292v1 (2026-09-03), https://arxiv.org/abs/2609.03292v1.
   Copyright (c) 2026 George Henderson-Walshe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2609_03292.A5Characters
public import Papers.arxiv_2609_03292.Defs
public import Papers.arxiv_2609_03292.NewtonTraces
public import Papers.arxiv_2609_03292.RegularEnd
public import Papers.arxiv_2609_03292.WedderburnTraces

/-!
# Buckminsterfullerene Trace Powers, Newton Characteristic Polynomials, and Section 6 Notes

This module formalizes the explicit group-algebra expansions, conjugacy-class sums, irreducible
representation power-sum traces, Newton characteristic polynomials, general-`r` Wedderburn
factorization, and compiled-source counterexamples and repairs for Buckminsterfullerene (`C₆₀`)
from George Henderson-Walshe, *The Buckyball Spectrum* (`arXiv:2609.03292`,
`buckyball_collated.tex`, Section 6, lines 302–339).
All proofs use only standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2609_03292`:

- **Explicit `A₅` cycle constructors and `M^0, M^1, M^2, M^3` expansions**: `a5Cyc3`, `a5DTrans`,
  `a5Cyc5`, `buckyHuckelElement_neg`, `buckyAdj_pow_zero`, `buckyAdj_pow_one`,
  `buckyAdj_pow_two`, `buckyAdj_pow_three`, `paperPrintedM3`, `erratum_buckyHuckel_sign_mismatch`,
  `erratum_buckyCube_coeffs_mismatch`.
- **Conjugacy-class sums of `H(r)^k` (`1 ≤ k ≤ 5`)**: `buckyClassSum`, `buckyClassSum_one`,
  `buckyClassSum_two`, `buckyClassSum_three`, `buckyClassSum_four`, `buckyClassSum_five`.
- **Irreducible representations and power-sum traces**: `buckyRep`, `buckyRepEnd`,
  `trace_buckyRepEnd_pow`, `trace_buckyRepEnd_Y_sq_one`, `trace_buckyRepEnd_Y_sq_neg_one`,
  and exact trace formulas `trace_buckyRepEnd_U_1` through `trace_buckyRepEnd_W_5`.
- **Characteristic polynomials via Newton's formula and Section 6 `f_Y`/`f_Z` swap**:
  `buckySignedPolyU`, `buckySignedPolyY`, `buckySignedPolyZ`, `buckySignedPolyV`,
  `buckySignedPolyW`, `signedCharpoly_buckyRepEnd_{U,Y,Z,V,W}`,
  `charpoly_buckyRepEnd_{U,Y,Z,V,W}`, `buckySignedPolyY_factor`, `buckySignedPolyZ_factor`,
  `paperPrintedPolyY`, `paperPrintedPolyZ`, `paperPrintedPolyY_eq_signedCharpoly_Z`,
  `paperPrintedPolyZ_eq_signedCharpoly_Y`, `erratum_buckyPolyY_ne_paperPrinted`,
  `erratum_buckyPolyZ_ne_paperPrinted`.
- **Full 60-vertex Wedderburn characteristic-polynomial factorization**:
  `charpoly_twoBondHuckelMatrix_bucky`, `charpoly_twoBondHuckelMatrix_bucky_param`,
  `charpoly_twoBondHuckelMatrix_bucky_eq_signedProd`.

## Source correspondence

Corresponds to `buckyball_collated.tex`, Section 6 (`lines 302–339`):
- Lines 304–314, Equation (26): `buckyAdj_pow_{zero,one,two,three}`,
  `trace_buckyRepEnd_Y_sq_one`, `trace_buckyRepEnd_Y_sq_neg_one`,
  `erratum_buckyHuckel_sign_mismatch`, `erratum_buckyCube_coeffs_mismatch`.
- Lines 330–338 (characteristic polynomials `f_U, f_Y, f_Z, f_V, f_W`):
  `signedCharpoly_buckyRepEnd_{U,Y,Z,V,W}`, `charpoly_buckyRepEnd_{U,Y,Z,V,W}`,
  `buckySignedPolyY_factor`, `buckySignedPolyZ_factor`, `erratum_buckyPolyY_ne_paperPrinted`,
  `erratum_buckyPolyZ_ne_paperPrinted`, `charpoly_twoBondHuckelMatrix_bucky_param`.

## Formalization Notes

- Section 6 (`lines 304–309`): the text states `α = 0, β = -1, γ = -1` while displaying the
  positive adjacency element `H^1 = (12)(34) + (12345) + (15432)`, and the printed expansion of
  `H^3` has coefficient `1` instead of `2` on `(14352)` and `1` instead of `5` on `(15432)`
  (total coefficient sum `22 ≠ 27`); disproved in `erratum_buckyHuckel_sign_mismatch` and
  `erratum_buckyCube_coeffs_mismatch`.
- Section 6 (`lines 334–335`): the printed formulas for `f_Y(t)` and `f_Z(t)` are swapped
  relative to the `Y` and `Z` rows of Table 2 (`lines 323–324`); disproved in
  `paperPrintedPolyY_eq_signedCharpoly_Z`, `paperPrintedPolyZ_eq_signedCharpoly_Y`,
  `erratum_buckyPolyY_ne_paperPrinted`, and `erratum_buckyPolyZ_ne_paperPrinted`.
-/

public section

namespace Papers.arxiv_2609_03292

open MonoidAlgebra Polynomial
open scoped BigOperators Polynomial

/-! ### 1. Explicit `A₅` Cycle Constructors and Fast Word-Tuple Engine -/

section WordEngine

/-- Explicit `3`-cycle `(a b c)` in `A₅` (in 0-based `Fin 5` indices). -/
@[expose] def a5Cyc3 (a b c : Fin 5)
    (hab : a ≠ b := by decide) (hbc : b ≠ c := by decide) :
    alternatingGroup (Fin 5) :=
  ⟨Equiv.swap a b * Equiv.swap b c,
    Equiv.Perm.mem_alternatingGroup.mpr (by
      rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc]; rfl)⟩

/-- Explicit double transposition `(a b)(c d)` in `A₅` (in 0-based `Fin 5` indices). -/
@[expose] def a5DTrans (a b c d : Fin 5)
    (hab : a ≠ b := by decide) (hcd : c ≠ d := by decide) :
    alternatingGroup (Fin 5) :=
  ⟨Equiv.swap a b * Equiv.swap c d,
    Equiv.Perm.mem_alternatingGroup.mpr (by
      rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]; rfl)⟩

/-- Explicit `5`-cycle `(a b c d e)` in `A₅` (in 0-based `Fin 5` indices). -/
@[expose] def a5Cyc5 (a b c d e : Fin 5)
    (hab : a ≠ b := by decide) (hbc : b ≠ c := by decide)
    (hcd : c ≠ d := by decide) (hde : d ≠ e := by decide) :
    alternatingGroup (Fin 5) :=
  ⟨Equiv.swap a b * Equiv.swap b c * Equiv.swap c d * Equiv.swap d e,
    Equiv.Perm.mem_alternatingGroup.mpr (by
      simp only [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc,
        Equiv.Perm.sign_swap hcd, Equiv.Perm.sign_swap hde]; rfl)⟩

private abbrev Fin5Tuple := Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5

private def tupleOf (g : alternatingGroup (Fin 5)) : Fin5Tuple :=
  let p : Equiv.Perm (Fin 5) := g
  (p 0, p 1, p 2, p 3, p 4)

private def evalTuple (t : Fin5Tuple) : Fin 5 → Fin 5
  | ⟨0, _⟩ => t.1
  | ⟨1, _⟩ => t.2.1
  | ⟨2, _⟩ => t.2.2.1
  | ⟨3, _⟩ => t.2.2.2.1
  | ⟨4, _⟩ => t.2.2.2.2

private lemma evalTuple_tupleOf (g : alternatingGroup (Fin 5)) (i : Fin 5) :
    evalTuple (tupleOf g) i = (g : Equiv.Perm (Fin 5)) i := by
  fin_cases i <;> rfl

private def shiftL (t : Fin5Tuple) : Fin5Tuple := (t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2, t.1)
private def shiftR (t : Fin5Tuple) : Fin5Tuple := (t.2.2.2.2, t.1, t.2.1, t.2.2.1, t.2.2.2.1)
private def swapPair (t : Fin5Tuple) : Fin5Tuple := (t.2.1, t.1, t.2.2.2.1, t.2.2.1, t.2.2.2.2)

private lemma tupleOf_mul_z (g : alternatingGroup (Fin 5)) :
    tupleOf (g * a5FiveCycle) = shiftL (tupleOf g) := by
  have h := a5FiveCycle_apply
  simp only [tupleOf, shiftL, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

private lemma tupleOf_mul_zInv (g : alternatingGroup (Fin 5)) :
    tupleOf (g * a5FiveCycleInv) = shiftR (tupleOf g) := by
  have h := a5FiveCycleInv_apply
  simp only [tupleOf, shiftR, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

private lemma tupleOf_mul_y (g : alternatingGroup (Fin 5)) :
    tupleOf (g * a5DoubleTrans) = swapPair (tupleOf g) := by
  have h := a5DoubleTrans_apply
  simp only [tupleOf, swapPair, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

private def classOfTuple (t : Fin5Tuple) : A5Class :=
  let f := evalTuple t
  if t = (0, 1, 2, 3, 4) then .id
  else if f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2.1 = 2 ∧ f t.2.2.2.1 = 3 ∧ f t.2.2.2.2 = 4 then
    .doubleTrans
  else if f (f t.1) = 0 ∧ f (f t.2.1) = 1 ∧ f (f t.2.2.1) = 2 ∧
      f (f t.2.2.2.1) = 3 ∧ f (f t.2.2.2.2) = 4 then
    .threeCycle
  else
    let a := t.1
    let b := f a
    let c := f b
    let d := f c
    if !(decide (b < a) ^^ decide (c < a) ^^ decide (d < a) ^^
        decide (c < b) ^^ decide (d < b) ^^ decide (d < c)) then
      .fiveCycleZ
    else
      .fiveCycleZ2

private lemma eq_one_iff_tupleOf (g : alternatingGroup (Fin 5)) :
    g = 1 ↔ tupleOf g = (0, 1, 2, 3, 4) := by
  constructor
  · rintro rfl; rfl
  · intro h
    apply Subtype.ext; apply Equiv.ext; intro i
    have h' := congrArg (fun t ↦ evalTuple t i) h
    rw [evalTuple_tupleOf] at h'
    fin_cases i <;> exact h'

private lemma mul_self_eq_one_iff_tupleOf (g : alternatingGroup (Fin 5)) :
    g * g = 1 ↔
      let f := evalTuple (tupleOf g)
      let t := tupleOf g
      f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2.1 = 2 ∧ f t.2.2.2.1 = 3 ∧ f t.2.2.2.2 = 4 := by
  dsimp only
  simp only [evalTuple_tupleOf]
  simp only [tupleOf]
  constructor
  · intro h
    have hi : ∀ i : Fin 5, (g : Equiv.Perm (Fin 5)) ((g : Equiv.Perm (Fin 5)) i) = i := fun i ↦ by
      simpa using congrArg (fun x : alternatingGroup (Fin 5) ↦ (x : Equiv.Perm (Fin 5)) i) h
    exact ⟨hi 0, hi 1, hi 2, hi 3, hi 4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    apply Subtype.ext; apply Equiv.ext; intro i
    fin_cases i <;> simpa using ‹_›

private lemma mul_cube_eq_one_iff_tupleOf (g : alternatingGroup (Fin 5)) :
    g * g * g = 1 ↔
      let f := evalTuple (tupleOf g)
      let t := tupleOf g
      f (f t.1) = 0 ∧ f (f t.2.1) = 1 ∧ f (f t.2.2.1) = 2 ∧
        f (f t.2.2.2.1) = 3 ∧ f (f t.2.2.2.2) = 4 := by
  dsimp only
  simp only [evalTuple_tupleOf]
  simp only [tupleOf]
  constructor
  · intro h
    have hi : ∀ i : Fin 5,
        (g : Equiv.Perm (Fin 5)) ((g : Equiv.Perm (Fin 5)) ((g : Equiv.Perm (Fin 5)) i)) = i :=
      fun i ↦ by
        simpa using congrArg (fun x : alternatingGroup (Fin 5) ↦ (x : Equiv.Perm (Fin 5)) i) h
    exact ⟨hi 0, hi 1, hi 2, hi 3, hi 4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    apply Subtype.ext; apply Equiv.ext; intro i
    fin_cases i <;> simpa using ‹_›

private lemma classOfTuple_tupleOf (g : alternatingGroup (Fin 5)) :
    classOfTuple (tupleOf g) = a5ClassOf g := by
  change classOfTuple (tupleOf g) =
    if g = 1 then .id
    else if g * g = 1 then .doubleTrans
    else if g * g * g = 1 then .threeCycle
    else
      let a := (g : Equiv.Perm (Fin 5)) 0
      let b := (g : Equiv.Perm (Fin 5)) a
      let c := (g : Equiv.Perm (Fin 5)) b
      let d := (g : Equiv.Perm (Fin 5)) c
      if !(decide (b < a) ^^ decide (c < a) ^^ decide (d < a) ^^
          decide (c < b) ^^ decide (d < b) ^^ decide (d < c)) then
        .fiveCycleZ
      else
        .fiveCycleZ2
  rw [classOfTuple]
  have h1 : (tupleOf g = (0, 1, 2, 3, 4)) = (g = 1) := propext (eq_one_iff_tupleOf g).symm
  have h2 := propext (mul_self_eq_one_iff_tupleOf g).symm
  have h3 := propext (mul_cube_eq_one_iff_tupleOf g).symm
  dsimp only at h2 h3 ⊢
  simp only [h1, h2, h3]
  simp only [evalTuple_tupleOf]
  rfl

private def buckyWords : ℕ → List (alternatingGroup (Fin 5) × ℕ)
  | 0 => [(1, 0)]
  | k + 1 =>
    (buckyWords k).flatMap fun p ↦
      [(p.1 * a5FiveCycle, p.2), (p.1 * a5FiveCycleInv, p.2), (p.1 * a5DoubleTrans, p.2 + 1)]

private def buckyTupleWords : ℕ → List (Fin5Tuple × ℕ)
  | 0 => [((0, 1, 2, 3, 4), 0)]
  | k + 1 =>
    (buckyTupleWords k).flatMap fun p ↦
      [(shiftL p.1, p.2), (shiftR p.1, p.2), (swapPair p.1, p.2 + 1)]

private lemma map_tupleOf_buckyWords (k : ℕ) :
    (buckyWords k).map (fun p ↦ (tupleOf p.1, p.2)) = buckyTupleWords k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [buckyWords, buckyTupleWords, List.map_flatMap, ← ih, List.flatMap_map]
    refine List.flatMap_congr fun p _ ↦ ?_
    simp [tupleOf_mul_z, tupleOf_mul_zInv, tupleOf_mul_y]

private lemma buckyWords_snd_le (k : ℕ) : ∀ p ∈ buckyWords k, p.2 ≤ k := by
  induction k with
  | zero =>
    intro p hp; simp only [buckyWords, List.mem_singleton] at hp; rw [hp]
  | succ k ih =>
    intro p hp
    simp only [buckyWords, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨q, hq, rfl | rfl | rfl⟩
    · exact Nat.le_succ_of_le (ih q hq)
    · exact Nat.le_succ_of_le (ih q hq)
    · exact Nat.succ_le_succ (ih q hq)

private lemma buckyHuckelElement_zero_one (r : ℂ) :
    buckyHuckelElement 0 1 r =
      MonoidAlgebra.single a5FiveCycle 1 + MonoidAlgebra.single a5FiveCycleInv 1 +
        r • MonoidAlgebra.single a5DoubleTrans 1 := by
  simp [buckyHuckelElement_def]

private lemma buckyHuckelElement_pow_eq_list_sum (r : ℂ) (k : ℕ) :
    (buckyHuckelElement 0 1 r) ^ k =
      ((buckyWords k).map fun p ↦ r ^ p.2 • MonoidAlgebra.single p.1 (1 : ℂ)).sum := by
  induction k with
  | zero => simp [buckyWords, MonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, buckyHuckelElement_zero_one]
    simp only [buckyWords, List.map_flatMap]
    generalize buckyWords k = l
    induction l with
    | nil => simp
    | cons p ps ihp =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append,
        List.map_nil, List.sum_nil, add_zero, add_mul, ihp]
      congr 1
      simp only [mul_add, smul_mul_assoc, mul_smul_comm, MonoidAlgebra.single_mul_single,
        mul_one, smul_smul, ← pow_succ']
      abel

private def buckyClassCount (k : ℕ) (c : A5Class) (j : ℕ) : ℕ :=
  ((buckyTupleWords k).filter fun p ↦ classOfTuple p.1 = c ∧ p.2 = j).length

/-- The sum of coefficients of `(buckyHuckelElement 0 1 r) ^ k` over all elements of `A₅` lying
in conjugacy class `c`. -/
noncomputable def buckyClassSum (k : ℕ) (c : A5Class) (r : ℂ) : ℂ :=
  ∑ g : alternatingGroup (Fin 5),
    if a5ClassOf g = c then ((buckyHuckelElement 0 1 r) ^ k).coeff g else 0

/-- Definitional expansion of `buckyClassSum`. -/
theorem buckyClassSum_def (k : ℕ) (c : A5Class) (r : ℂ) :
    buckyClassSum k c r =
      ∑ g : alternatingGroup (Fin 5),
        if a5ClassOf g = c then ((buckyHuckelElement 0 1 r) ^ k).coeff g else 0 := by rfl

private lemma list_sum_coeff_class (l : List (alternatingGroup (Fin 5) × ℕ))
    (c : A5Class) (r : ℂ) :
    (∑ g : alternatingGroup (Fin 5),
        if a5ClassOf g = c then
          ((l.map fun p ↦ r ^ p.2 • MonoidAlgebra.single p.1 (1 : ℂ)).sum).coeff g
        else 0) =
      (l.map fun p ↦ if a5ClassOf p.1 = c then r ^ p.2 else 0).sum := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      ite_add_zero, Finset.sum_add_distrib, ih]
    congr 1
    simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      MonoidAlgebra.coeff_single]
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro g _ hgp; simp [hgp]
    · intro h; exact absurd (Finset.mem_univ p.1) h

private lemma list_sum_class_eq_sum_range (l : List (Fin5Tuple × ℕ)) (k : ℕ)
    (hle : ∀ p ∈ l, p.2 ≤ k) (c : A5Class) (r : ℂ) :
    (l.map fun p ↦ if classOfTuple p.1 = c then r ^ p.2 else 0).sum =
      ∑ j ∈ Finset.range (k + 1),
        (((l.filter fun p ↦ classOfTuple p.1 = c ∧ p.2 = j).length : ℕ) : ℂ) * r ^ j := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    have hp : p.2 ≤ k := hle p List.mem_cons_self
    have hps : ∀ q ∈ ps, q.2 ≤ k := fun q hq ↦ hle q (List.mem_cons_of_mem p hq)
    simp only [List.map_cons, List.sum_cons, ih hps]
    by_cases hc : classOfTuple p.1 = c
    · simp only [hc, ↓reduceIte]
      have hterm :
          ∑ j ∈ Finset.range (k + 1),
              ((((p :: ps).filter fun q ↦ classOfTuple q.1 = c ∧ q.2 = j).length : ℕ) : ℂ) *
                r ^ j =
            ∑ j ∈ Finset.range (k + 1),
              ((if p.2 = j then (1 : ℂ) else 0) * r ^ j +
                (((ps.filter fun q ↦ classOfTuple q.1 = c ∧ q.2 = j).length : ℕ) : ℂ) *
                  r ^ j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : p.2 = j <;> simp [hc, hj, add_mul, add_comm]
      rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single p.2]
      · simp
      · intro j _ hjp; simp [hjp.symm]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)) h
    · simp only [hc, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [hc]

private lemma buckyClassSum_eq_sum_count (k : ℕ) (c : A5Class) (r : ℂ) :
    buckyClassSum k c r =
      ∑ j ∈ Finset.range (k + 1), (buckyClassCount k c j : ℂ) * r ^ j := by
  rw [buckyClassSum_def, buckyHuckelElement_pow_eq_list_sum, list_sum_coeff_class]
  have hmap :
      ((buckyWords k).map fun p ↦ if a5ClassOf p.1 = c then r ^ p.2 else 0) =
        ((buckyTupleWords k).map fun p ↦ if classOfTuple p.1 = c then r ^ p.2 else 0) := by
    rw [← map_tupleOf_buckyWords, List.map_map]
    refine List.map_congr_left fun p _ ↦ ?_
    simp [classOfTuple_tupleOf]
  rw [hmap]
  refine list_sum_class_eq_sum_range (buckyTupleWords k) k ?_ c r
  intro p hp
  rw [← map_tupleOf_buckyWords, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩
  exact buckyWords_snd_le k q hq

/-- Conjugacy-class sums of `H(r)^1`. -/
theorem buckyClassSum_one (r : ℂ) :
    buckyClassSum 1 .id r = 0 ∧ buckyClassSum 1 .threeCycle r = 0 ∧
      buckyClassSum 1 .doubleTrans r = r ∧ buckyClassSum 1 .fiveCycleZ r = 2 ∧
      buckyClassSum 1 .fiveCycleZ2 r = 0 := by
  simp only [buckyClassSum_eq_sum_count, Finset.sum_range_succ, Finset.sum_range_zero]
  have h :
      buckyClassCount 1 .id 0 = 0 ∧ buckyClassCount 1 .id 1 = 0 ∧
      buckyClassCount 1 .threeCycle 0 = 0 ∧ buckyClassCount 1 .threeCycle 1 = 0 ∧
      buckyClassCount 1 .doubleTrans 0 = 0 ∧ buckyClassCount 1 .doubleTrans 1 = 1 ∧
      buckyClassCount 1 .fiveCycleZ 0 = 2 ∧ buckyClassCount 1 .fiveCycleZ 1 = 0 ∧
      buckyClassCount 1 .fiveCycleZ2 0 = 0 ∧ buckyClassCount 1 .fiveCycleZ2 1 = 0 := by decide
  simp [h]

/-- Conjugacy-class sums of `H(r)^2`. -/
theorem buckyClassSum_two (r : ℂ) :
    buckyClassSum 2 .id r = r ^ 2 + 2 ∧ buckyClassSum 2 .threeCycle r = 4 * r ∧
      buckyClassSum 2 .doubleTrans r = 0 ∧ buckyClassSum 2 .fiveCycleZ r = 0 ∧
      buckyClassSum 2 .fiveCycleZ2 r = 2 := by
  simp only [buckyClassSum_eq_sum_count, Finset.sum_range_succ, Finset.sum_range_zero]
  have h :
      buckyClassCount 2 .id 0 = 2 ∧ buckyClassCount 2 .id 1 = 0 ∧ buckyClassCount 2 .id 2 = 1 ∧
      buckyClassCount 2 .threeCycle 0 = 0 ∧ buckyClassCount 2 .threeCycle 1 = 4 ∧
        buckyClassCount 2 .threeCycle 2 = 0 ∧
      buckyClassCount 2 .doubleTrans 0 = 0 ∧ buckyClassCount 2 .doubleTrans 1 = 0 ∧
        buckyClassCount 2 .doubleTrans 2 = 0 ∧
      buckyClassCount 2 .fiveCycleZ 0 = 0 ∧ buckyClassCount 2 .fiveCycleZ 1 = 0 ∧
        buckyClassCount 2 .fiveCycleZ 2 = 0 ∧
      buckyClassCount 2 .fiveCycleZ2 0 = 2 ∧ buckyClassCount 2 .fiveCycleZ2 1 = 0 ∧
        buckyClassCount 2 .fiveCycleZ2 2 = 0 := by decide
  simp only [h, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Conjugacy-class sums of `H(r)^3`. -/
theorem buckyClassSum_three (r : ℂ) :
    buckyClassSum 3 .id r = 0 ∧ buckyClassSum 3 .threeCycle r = 0 ∧
      buckyClassSum 3 .doubleTrans r = r ^ 3 + 6 * r ∧
      buckyClassSum 3 .fiveCycleZ r = 6 * r ^ 2 + 6 * r + 6 ∧
      buckyClassSum 3 .fiveCycleZ2 r = 2 := by
  simp only [buckyClassSum_eq_sum_count, Finset.sum_range_succ, Finset.sum_range_zero]
  have h :
      buckyClassCount 3 .id 0 = 0 ∧ buckyClassCount 3 .id 1 = 0 ∧
        buckyClassCount 3 .id 2 = 0 ∧ buckyClassCount 3 .id 3 = 0 ∧
      buckyClassCount 3 .threeCycle 0 = 0 ∧ buckyClassCount 3 .threeCycle 1 = 0 ∧
        buckyClassCount 3 .threeCycle 2 = 0 ∧ buckyClassCount 3 .threeCycle 3 = 0 ∧
      buckyClassCount 3 .doubleTrans 0 = 0 ∧ buckyClassCount 3 .doubleTrans 1 = 6 ∧
        buckyClassCount 3 .doubleTrans 2 = 0 ∧ buckyClassCount 3 .doubleTrans 3 = 1 ∧
      buckyClassCount 3 .fiveCycleZ 0 = 6 ∧ buckyClassCount 3 .fiveCycleZ 1 = 6 ∧
        buckyClassCount 3 .fiveCycleZ 2 = 6 ∧ buckyClassCount 3 .fiveCycleZ 3 = 0 ∧
      buckyClassCount 3 .fiveCycleZ2 0 = 2 ∧ buckyClassCount 3 .fiveCycleZ2 1 = 0 ∧
        buckyClassCount 3 .fiveCycleZ2 2 = 0 ∧ buckyClassCount 3 .fiveCycleZ2 3 = 0 := by
    decide
  simp only [h, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Conjugacy-class sums of `H(r)^4`. -/
theorem buckyClassSum_four (r : ℂ) :
    buckyClassSum 4 .id r = r ^ 4 + 8 * r ^ 2 + 6 ∧
      buckyClassSum 4 .threeCycle r = 8 * r ^ 3 + 4 * r ^ 2 + 24 * r ∧
      buckyClassSum 4 .doubleTrans r = 0 ∧
      buckyClassSum 4 .fiveCycleZ r = 4 * r ^ 2 + 8 * r + 2 ∧
      buckyClassSum 4 .fiveCycleZ2 r = 8 * r ^ 2 + 8 := by
  simp only [buckyClassSum_eq_sum_count, Finset.sum_range_succ, Finset.sum_range_zero]
  have h :
      buckyClassCount 4 .id 0 = 6 ∧ buckyClassCount 4 .id 1 = 0 ∧ buckyClassCount 4 .id 2 = 8 ∧
        buckyClassCount 4 .id 3 = 0 ∧ buckyClassCount 4 .id 4 = 1 ∧
      buckyClassCount 4 .threeCycle 0 = 0 ∧ buckyClassCount 4 .threeCycle 1 = 24 ∧
        buckyClassCount 4 .threeCycle 2 = 4 ∧ buckyClassCount 4 .threeCycle 3 = 8 ∧
        buckyClassCount 4 .threeCycle 4 = 0 ∧
      buckyClassCount 4 .doubleTrans 0 = 0 ∧ buckyClassCount 4 .doubleTrans 1 = 0 ∧
        buckyClassCount 4 .doubleTrans 2 = 0 ∧ buckyClassCount 4 .doubleTrans 3 = 0 ∧
        buckyClassCount 4 .doubleTrans 4 = 0 ∧
      buckyClassCount 4 .fiveCycleZ 0 = 2 ∧ buckyClassCount 4 .fiveCycleZ 1 = 8 ∧
        buckyClassCount 4 .fiveCycleZ 2 = 4 ∧ buckyClassCount 4 .fiveCycleZ 3 = 0 ∧
        buckyClassCount 4 .fiveCycleZ 4 = 0 ∧
      buckyClassCount 4 .fiveCycleZ2 0 = 8 ∧ buckyClassCount 4 .fiveCycleZ2 1 = 0 ∧
        buckyClassCount 4 .fiveCycleZ2 2 = 8 ∧ buckyClassCount 4 .fiveCycleZ2 3 = 0 ∧
        buckyClassCount 4 .fiveCycleZ2 4 = 0 := by decide
  simp only [h, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Conjugacy-class sums of `H(r)^5`. -/
theorem buckyClassSum_five (r : ℂ) :
    buckyClassSum 5 .id r = 2 ∧ buckyClassSum 5 .threeCycle r = 10 * r ^ 2 + 10 * r ∧
      buckyClassSum 5 .doubleTrans r = r ^ 5 + 20 * r ^ 3 + 10 * r ^ 2 + 30 * r ∧
      buckyClassSum 5 .fiveCycleZ r = 10 * r ^ 4 + 20 * r ^ 3 + 50 * r ^ 2 + 40 * r + 20 ∧
      buckyClassSum 5 .fiveCycleZ2 r = 10 * r ^ 2 + 10 := by
  simp only [buckyClassSum_eq_sum_count, Finset.sum_range_succ, Finset.sum_range_zero]
  have h :
      buckyClassCount 5 .id 0 = 2 ∧ buckyClassCount 5 .id 1 = 0 ∧ buckyClassCount 5 .id 2 = 0 ∧
        buckyClassCount 5 .id 3 = 0 ∧ buckyClassCount 5 .id 4 = 0 ∧ buckyClassCount 5 .id 5 = 0 ∧
      buckyClassCount 5 .threeCycle 0 = 0 ∧ buckyClassCount 5 .threeCycle 1 = 10 ∧
        buckyClassCount 5 .threeCycle 2 = 10 ∧ buckyClassCount 5 .threeCycle 3 = 0 ∧
        buckyClassCount 5 .threeCycle 4 = 0 ∧ buckyClassCount 5 .threeCycle 5 = 0 ∧
      buckyClassCount 5 .doubleTrans 0 = 0 ∧ buckyClassCount 5 .doubleTrans 1 = 30 ∧
        buckyClassCount 5 .doubleTrans 2 = 10 ∧ buckyClassCount 5 .doubleTrans 3 = 20 ∧
        buckyClassCount 5 .doubleTrans 4 = 0 ∧ buckyClassCount 5 .doubleTrans 5 = 1 ∧
      buckyClassCount 5 .fiveCycleZ 0 = 20 ∧ buckyClassCount 5 .fiveCycleZ 1 = 40 ∧
        buckyClassCount 5 .fiveCycleZ 2 = 50 ∧ buckyClassCount 5 .fiveCycleZ 3 = 20 ∧
        buckyClassCount 5 .fiveCycleZ 4 = 10 ∧ buckyClassCount 5 .fiveCycleZ 5 = 0 ∧
      buckyClassCount 5 .fiveCycleZ2 0 = 10 ∧ buckyClassCount 5 .fiveCycleZ2 1 = 0 ∧
        buckyClassCount 5 .fiveCycleZ2 2 = 10 ∧ buckyClassCount 5 .fiveCycleZ2 3 = 0 ∧
        buckyClassCount 5 .fiveCycleZ2 4 = 0 ∧ buckyClassCount 5 .fiveCycleZ2 5 = 0 := by
    decide
  simp only [h, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

end WordEngine

/-! ### 2. Explicit Expansions `M^0, M^1, M^2, M^3` and Section 6 Sign/Coefficient Notes -/

section ExplicitPowers

/-- Negating `(β, γ)` negates `buckyHuckelElement 0 β γ`. -/
theorem buckyHuckelElement_neg (r : ℂ) :
    buckyHuckelElement 0 (-1) (-r) = -buckyHuckelElement 0 1 r := by
  simp [buckyHuckelElement_def]; abel

/-- `M^0 = 1` for the Buckminsterfullerene adjacency element `M = buckyHuckelElement 0 1 1`. -/
theorem buckyAdj_pow_zero : (buckyHuckelElement 0 1 1) ^ 0 = 1 := pow_zero _

/-- `M^1 = (1 2)(3 4) + (1 2 3 4 5) + (1 5 4 3 2)`. -/
theorem buckyAdj_pow_one :
    (buckyHuckelElement 0 1 1) ^ 1 =
      MonoidAlgebra.single a5DoubleTrans 1 + MonoidAlgebra.single a5FiveCycle 1 +
        MonoidAlgebra.single a5FiveCycleInv 1 := by
  rw [pow_one, buckyHuckelElement_zero_one, one_smul]; abel

/-- Exact 7-term expansion of `M^2` in `ℂ[A₅]`:
`3·id + (245) + (254) + (135) + (13524) + (14253) + (153)`. -/
theorem buckyAdj_pow_two :
    (buckyHuckelElement 0 1 1) ^ 2 =
      (3 : ℂ) • (1 : MonoidAlgebra ℂ (alternatingGroup (Fin 5))) +
        MonoidAlgebra.single (a5Cyc3 1 3 4) 1 + MonoidAlgebra.single (a5Cyc3 1 4 3) 1 +
        MonoidAlgebra.single (a5Cyc3 0 2 4) 1 + MonoidAlgebra.single a5FiveCycleSq 1 +
        MonoidAlgebra.single (a5Cyc5 0 3 1 4 2) 1 + MonoidAlgebra.single (a5Cyc3 0 4 2) 1 := by
  rw [buckyHuckelElement_pow_eq_list_sum]
  simp only [buckyWords, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_pow, one_smul,
    add_zero, one_mul]
  have h : a5FiveCycle * a5FiveCycle = a5FiveCycleSq ∧ a5FiveCycle * a5FiveCycleInv = 1 ∧
      a5FiveCycle * a5DoubleTrans = a5Cyc3 0 2 4 ∧ a5FiveCycleInv * a5FiveCycle = 1 ∧
      a5FiveCycleInv * a5FiveCycleInv = a5Cyc5 0 3 1 4 2 ∧
      a5FiveCycleInv * a5DoubleTrans = a5Cyc3 1 4 3 ∧
      a5DoubleTrans * a5FiveCycle = a5Cyc3 1 3 4 ∧
      a5DoubleTrans * a5FiveCycleInv = a5Cyc3 0 4 2 ∧
      a5DoubleTrans * a5DoubleTrans = 1 := by decide
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2, ← MonoidAlgebra.one_def,
    show (3 : ℂ) • (1 : MonoidAlgebra ℂ (alternatingGroup (Fin 5))) = 1 + 1 + 1 by
      rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]]
  abel

/-- Exact 13-term expansion of `M^3` in `ℂ[A₅]` (with total coefficient sum `27`):
`(23)(45) + 5(12)(34) + 5(12345) + 2(12534) + (13524) + (13254) + 2(14352) + (14523) + (14235) +`
`(14253) + 5(15432) + (15)(23) + (15324)`. -/
theorem buckyAdj_pow_three :
    (buckyHuckelElement 0 1 1) ^ 3 =
      MonoidAlgebra.single (a5DTrans 1 2 3 4) 1 +
        (5 : ℂ) • MonoidAlgebra.single a5DoubleTrans 1 +
        (5 : ℂ) • MonoidAlgebra.single a5FiveCycle 1 +
        (2 : ℂ) • MonoidAlgebra.single (a5Cyc5 0 1 4 2 3) 1 +
        MonoidAlgebra.single a5FiveCycleSq 1 +
        MonoidAlgebra.single (a5Cyc5 0 2 1 4 3) 1 +
        (2 : ℂ) • MonoidAlgebra.single (a5Cyc5 0 3 2 4 1) 1 +
        MonoidAlgebra.single (a5Cyc5 0 3 4 1 2) 1 +
        MonoidAlgebra.single (a5Cyc5 0 3 1 2 4) 1 +
        MonoidAlgebra.single (a5Cyc5 0 3 1 4 2) 1 +
        (5 : ℂ) • MonoidAlgebra.single a5FiveCycleInv 1 +
        MonoidAlgebra.single (a5DTrans 0 4 1 2) 1 +
        MonoidAlgebra.single (a5Cyc5 0 4 2 1 3) 1 := by
  rw [pow_succ, buckyAdj_pow_two, buckyHuckelElement_zero_one, one_smul]
  simp only [add_mul, mul_add, smul_mul_assoc, one_mul, MonoidAlgebra.single_mul_single, mul_one]
  have h1 : a5Cyc3 1 3 4 * a5FiveCycle = a5Cyc5 0 3 1 2 4 := by decide
  have h2 : a5Cyc3 1 3 4 * a5FiveCycleInv = a5DoubleTrans := by decide
  have h3 : a5Cyc3 1 3 4 * a5DoubleTrans = a5Cyc5 0 3 2 4 1 := by decide
  have h4 : a5Cyc3 1 4 3 * a5FiveCycle = a5DTrans 0 4 1 2 := by decide
  have h5 : a5Cyc3 1 4 3 * a5FiveCycleInv = a5Cyc5 0 3 2 4 1 := by decide
  have h6 : a5Cyc3 1 4 3 * a5DoubleTrans = a5FiveCycleInv := by decide
  have h7 : a5Cyc3 0 2 4 * a5FiveCycle = a5Cyc5 0 1 4 2 3 := by decide
  have h8 : a5Cyc3 0 2 4 * a5FiveCycleInv = a5DTrans 1 2 3 4 := by decide
  have h9 : a5Cyc3 0 2 4 * a5DoubleTrans = a5FiveCycle := by decide
  have h10 : a5FiveCycleSq * a5FiveCycle = a5Cyc5 0 3 1 4 2 := by decide
  have h11 : a5FiveCycleSq * a5FiveCycleInv = a5FiveCycle := by decide
  have h12 : a5FiveCycleSq * a5DoubleTrans = a5Cyc5 0 3 4 1 2 := by decide
  have h13 : a5Cyc5 0 3 1 4 2 * a5FiveCycle = a5FiveCycleInv := by decide
  have h14 : a5Cyc5 0 3 1 4 2 * a5FiveCycleInv = a5FiveCycleSq := by decide
  have h15 : a5Cyc5 0 3 1 4 2 * a5DoubleTrans = a5Cyc5 0 4 2 1 3 := by decide
  have h16 : a5Cyc3 0 4 2 * a5FiveCycle = a5DoubleTrans := by decide
  have h17 : a5Cyc3 0 4 2 * a5FiveCycleInv = a5Cyc5 0 2 1 4 3 := by decide
  have h18 : a5Cyc3 0 4 2 * a5DoubleTrans = a5Cyc5 0 1 4 2 3 := by decide
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
  have h2s : ∀ g : alternatingGroup (Fin 5), (2 : ℂ) • MonoidAlgebra.single g (1 : ℂ) =
      MonoidAlgebra.single g 1 + MonoidAlgebra.single g 1 := fun g ↦ by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  have h5s : ∀ g : alternatingGroup (Fin 5), (5 : ℂ) • MonoidAlgebra.single g (1 : ℂ) =
      (3 : ℂ) • MonoidAlgebra.single g 1 + MonoidAlgebra.single g 1 +
        MonoidAlgebra.single g 1 := fun g ↦ by
    rw [show (5 : ℂ) = 3 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  rw [h5s a5DoubleTrans, h5s a5FiveCycle, h5s a5FiveCycleInv,
    h2s (a5Cyc5 0 1 4 2 3), h2s (a5Cyc5 0 3 2 4 1)]
  abel

/-- The printed `13`-term formula for `H^3` in the source paper, which has coefficient `1` on
`(14352)` and `1` on `(15432)` rather than `2` and `5`. -/
noncomputable def paperPrintedM3 : MonoidAlgebra ℂ (alternatingGroup (Fin 5)) :=
  MonoidAlgebra.single (a5DTrans 1 2 3 4) 1 +
    (5 : ℂ) • MonoidAlgebra.single a5DoubleTrans 1 +
    (5 : ℂ) • MonoidAlgebra.single a5FiveCycle 1 +
    (2 : ℂ) • MonoidAlgebra.single (a5Cyc5 0 1 4 2 3) 1 +
    MonoidAlgebra.single a5FiveCycleSq 1 +
    MonoidAlgebra.single (a5Cyc5 0 2 1 4 3) 1 +
    MonoidAlgebra.single (a5Cyc5 0 3 2 4 1) 1 +
    MonoidAlgebra.single (a5Cyc5 0 3 4 1 2) 1 +
    MonoidAlgebra.single (a5Cyc5 0 3 1 2 4) 1 +
    MonoidAlgebra.single (a5Cyc5 0 3 1 4 2) 1 +
    MonoidAlgebra.single a5FiveCycleInv 1 +
    MonoidAlgebra.single (a5DTrans 0 4 1 2) 1 +
    MonoidAlgebra.single (a5Cyc5 0 4 2 1 3) 1

/-- Definitional expansion of `paperPrintedM3`. -/
theorem paperPrintedM3_def :
    paperPrintedM3 =
      MonoidAlgebra.single (a5DTrans 1 2 3 4) 1 +
        (5 : ℂ) • MonoidAlgebra.single a5DoubleTrans 1 +
        (5 : ℂ) • MonoidAlgebra.single a5FiveCycle 1 +
        (2 : ℂ) • MonoidAlgebra.single (a5Cyc5 0 1 4 2 3) 1 +
        MonoidAlgebra.single a5FiveCycleSq 1 +
        MonoidAlgebra.single (a5Cyc5 0 2 1 4 3) 1 +
        MonoidAlgebra.single (a5Cyc5 0 3 2 4 1) 1 +
        MonoidAlgebra.single (a5Cyc5 0 3 4 1 2) 1 +
        MonoidAlgebra.single (a5Cyc5 0 3 1 2 4) 1 +
        MonoidAlgebra.single (a5Cyc5 0 3 1 4 2) 1 +
        MonoidAlgebra.single a5FiveCycleInv 1 +
        MonoidAlgebra.single (a5DTrans 0 4 1 2) 1 +
        MonoidAlgebra.single (a5Cyc5 0 4 2 1 3) 1 := by rfl

/-- **Section 6 sign convention**: the parameter choice `α = 0, β = -1, γ = -1` gives
coefficient `-1` on `(1 2)(3 4)`, disagreeing with the positive adjacency element
`buckyHuckelElement 0 1 1` (coefficient `+1`). -/
theorem erratum_buckyHuckel_sign_mismatch :
    (buckyHuckelElement 0 (-1) (-1)).coeff a5DoubleTrans ≠
      (buckyHuckelElement 0 1 1).coeff a5DoubleTrans := by
  have h1 : (buckyHuckelElement 0 (-1) (-1)).coeff a5DoubleTrans = -1 := by
    simp [buckyHuckelElement_def, MonoidAlgebra.coeff_single,
      a5FiveCycle_ne_a5DoubleTrans, a5FiveCycleInv_ne_a5DoubleTrans]
  have h2 : (buckyHuckelElement 0 1 1).coeff a5DoubleTrans = 1 := by
    simp [buckyHuckelElement_def, MonoidAlgebra.coeff_single,
      a5FiveCycle_ne_a5DoubleTrans, a5FiveCycleInv_ne_a5DoubleTrans]
  rw [h1, h2]; norm_num

/-- **Section 6 `H^3` coefficients**: for `M = buckyHuckelElement 0 1 1`, `M ^ 3` has
coefficient `5` on `(1 5 4 3 2)` and `2` on `(1 4 3 5 2)`, with total coefficient sum `27`,
whereas the printed formula `paperPrintedM3` has coefficient sum `22 ≠ 27` and differs from
`M ^ 3`. -/
theorem erratum_buckyCube_coeffs_mismatch :
    ((buckyHuckelElement 0 1 1) ^ 3).coeff a5FiveCycleInv = 5 ∧
      ((buckyHuckelElement 0 1 1) ^ 3).coeff (a5Cyc5 0 3 2 4 1) = 2 ∧
      (∑ g : alternatingGroup (Fin 5), ((buckyHuckelElement 0 1 1) ^ 3).coeff g) = 27 ∧
      (∑ g : alternatingGroup (Fin 5), paperPrintedM3.coeff g) = 22 ∧
      (buckyHuckelElement 0 1 1) ^ 3 ≠ paperPrintedM3 := by
  have h5 : ((buckyHuckelElement 0 1 1) ^ 3).coeff a5FiveCycleInv = 5 := by
    rw [buckyAdj_pow_three]
    have hne :
        a5DTrans 1 2 3 4 ≠ a5FiveCycleInv ∧ a5DoubleTrans ≠ a5FiveCycleInv ∧
        a5FiveCycle ≠ a5FiveCycleInv ∧ a5Cyc5 0 1 4 2 3 ≠ a5FiveCycleInv ∧
        a5FiveCycleSq ≠ a5FiveCycleInv ∧ a5Cyc5 0 2 1 4 3 ≠ a5FiveCycleInv ∧
        a5Cyc5 0 3 2 4 1 ≠ a5FiveCycleInv ∧ a5Cyc5 0 3 4 1 2 ≠ a5FiveCycleInv ∧
        a5Cyc5 0 3 1 2 4 ≠ a5FiveCycleInv ∧ a5Cyc5 0 3 1 4 2 ≠ a5FiveCycleInv ∧
        a5DTrans 0 4 1 2 ≠ a5FiveCycleInv ∧ a5Cyc5 0 4 2 1 3 ≠ a5FiveCycleInv := by decide
    simp [MonoidAlgebra.coeff_single, hne]
  have h2 : ((buckyHuckelElement 0 1 1) ^ 3).coeff (a5Cyc5 0 3 2 4 1) = 2 := by
    rw [buckyAdj_pow_three]
    have hne :
        a5DTrans 1 2 3 4 ≠ a5Cyc5 0 3 2 4 1 ∧ a5DoubleTrans ≠ a5Cyc5 0 3 2 4 1 ∧
        a5FiveCycle ≠ a5Cyc5 0 3 2 4 1 ∧ a5Cyc5 0 1 4 2 3 ≠ a5Cyc5 0 3 2 4 1 ∧
        a5FiveCycleSq ≠ a5Cyc5 0 3 2 4 1 ∧ a5Cyc5 0 2 1 4 3 ≠ a5Cyc5 0 3 2 4 1 ∧
        a5Cyc5 0 3 4 1 2 ≠ a5Cyc5 0 3 2 4 1 ∧ a5Cyc5 0 3 1 2 4 ≠ a5Cyc5 0 3 2 4 1 ∧
        a5Cyc5 0 3 1 4 2 ≠ a5Cyc5 0 3 2 4 1 ∧ a5FiveCycleInv ≠ a5Cyc5 0 3 2 4 1 ∧
        a5DTrans 0 4 1 2 ≠ a5Cyc5 0 3 2 4 1 ∧ a5Cyc5 0 4 2 1 3 ≠ a5Cyc5 0 3 2 4 1 := by decide
    simp [MonoidAlgebra.coeff_single, hne]
  have hsum_single : ∀ x : alternatingGroup (Fin 5),
      ∑ g : alternatingGroup (Fin 5), (MonoidAlgebra.single x (1 : ℂ)).coeff g = 1 := fun x ↦ by
    rw [Finset.sum_eq_single x]
    · simp [MonoidAlgebra.coeff_single]
    · intro g _ hgx; simp [MonoidAlgebra.coeff_single, Ne.symm hgx]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hsum27 :
      (∑ g : alternatingGroup (Fin 5), ((buckyHuckelElement 0 1 1) ^ 3).coeff g) = 27 := by
    rw [buckyAdj_pow_three]
    simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_single]
    norm_num
  have hsum22 :
      (∑ g : alternatingGroup (Fin 5), paperPrintedM3.coeff g) = 22 := by
    rw [paperPrintedM3_def]
    simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_single]
    norm_num
  refine ⟨h5, h2, hsum27, hsum22, fun heq ↦ ?_⟩
  rw [heq, hsum22] at hsum27
  norm_num at hsum27

end ExplicitPowers

/-! ### 3. Irreducible Representations and Power-Sum Traces -/

section IrrepTraces

/-- The `TauCeti` irreducible complex representation of `A₅` indexed by label `ρ : A5Irrep`. -/
noncomputable def buckyRep (ρ : A5Irrep) :
    Representation ℂ (alternatingGroup (Fin 5))
      (Fin (TauCeti.characterDegree ℂ (a5IrrepEquiv ρ)) → ℂ) :=
  TauCeti.irreducibleRepresentation ℂ (a5IrrepEquiv ρ)

/-- Definitional expansion of `buckyRep`. -/
theorem buckyRep_def (ρ : A5Irrep) :
    buckyRep ρ = TauCeti.irreducibleRepresentation ℂ (a5IrrepEquiv ρ) := by rfl

/-- The endomorphism `(buckyRep ρ).asAlgebraHom (buckyHuckelElement α β γ)` on the `d_ρ`-dimensional
representation space of `ρ : A5Irrep`. -/
noncomputable def buckyRepEnd (ρ : A5Irrep) (α β γ : ℂ) :
    Module.End ℂ (Fin (TauCeti.characterDegree ℂ (a5IrrepEquiv ρ)) → ℂ) :=
  (buckyRep ρ).asAlgebraHom (buckyHuckelElement α β γ)

/-- Definitional expansion of `buckyRepEnd`. -/
theorem buckyRepEnd_def (ρ : A5Irrep) (α β γ : ℂ) :
    buckyRepEnd ρ α β γ = (buckyRep ρ).asAlgebraHom (buckyHuckelElement α β γ) := by rfl

private lemma finrank_buckyRepSpace (ρ : A5Irrep) :
    Module.finrank ℂ (Fin (TauCeti.characterDegree ℂ (a5IrrepEquiv ρ)) → ℂ) = a5IrrepDeg ρ := by
  rw [Module.finrank_fin_fun, characterDegree_a5IrrepEquiv]

/-- Master trace formula: `tr ((buckyRepEnd ρ 0 1 r) ^ k)` equals the inner product of the
conjugacy-class sums `buckyClassSum k c r` with the character values `a5Table2Value ρ c`. -/
theorem trace_buckyRepEnd_pow (ρ : A5Irrep) (r : ℂ) (k : ℕ) :
    LinearMap.trace ℂ _ ((buckyRepEnd ρ 0 1 r) ^ k) =
      ∑ c : A5Class, buckyClassSum k c r * a5Table2Value ρ c := by
  rw [buckyRepEnd_def, trace_asAlgebraHom_pow_eq_sum_univ_character]
  have hchar : ∀ g : alternatingGroup (Fin 5),
      (buckyRep ρ).character g = a5Table2Value ρ (a5ClassOf g) := fun g ↦ by
    rw [buckyRep_def, TauCeti.character_irreducibleRepresentation,
      irreducibleCharacter_a5IrrepEquiv]
  simp_rw [hchar, buckyClassSum_def, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_eq_single (a5ClassOf g)]
  · simp
  · intro c _ hcg; simp [Ne.symm hcg]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_A5Class (f : A5Class → ℂ) :
    ∑ c : A5Class, f c =
      f .id + f .threeCycle + f .doubleTrans + f .fiveCycleZ + f .fiveCycleZ2 := by
  change (Finset.univ : Finset A5Class).sum f = _
  have huniv : (Finset.univ : Finset A5Class) =
      {.id, .threeCycle, .doubleTrans, .fiveCycleZ, .fiveCycleZ2} := rfl
  rw [huniv]
  simp [Finset.sum_insert, add_assoc]

/-- Trace `χ_Y(M^2) = 10 - √5` for `M = buckyHuckelElement 0 1 1`. -/
theorem trace_buckyRepEnd_Y_sq_one :
    LinearMap.trace ℂ _ ((buckyRepEnd .Y 0 1 1) ^ 2) = 10 - (Real.sqrt 5 : ℂ) := by
  rcases buckyClassSum_two 1 with ⟨h1, h2, h3, h4, h5⟩
  simp [trace_buckyRepEnd_pow, sum_A5Class, h1, h2, h3, h4, h5]; ring

/-- Since `(-M)^2 = M^2`, the negated parameter choice `α = 0, β = -1, γ = -1` also yields
`χ_Y(H^2) = 10 - √5`. -/
theorem trace_buckyRepEnd_Y_sq_neg_one :
    LinearMap.trace ℂ _ ((buckyRepEnd .Y 0 (-1) (-1)) ^ 2) = 10 - (Real.sqrt 5 : ℂ) := by
  have hsq : (buckyRepEnd .Y 0 (-1) (-1)) ^ 2 = (buckyRepEnd .Y 0 1 1) ^ 2 := by
    rw [buckyRepEnd_def, buckyRepEnd_def, buckyHuckelElement_neg 1, map_neg, neg_sq]
  rw [hsq, trace_buckyRepEnd_Y_sq_one]

/-- Power-sum trace `p₁` for `U` (`d_U = 1`). -/
theorem trace_buckyRepEnd_U_1 (r : ℂ) :
    LinearMap.trace ℂ _ ((buckyRepEnd .U 0 1 r) ^ 1) = r + 2 := by
  rw [trace_buckyRepEnd_pow, sum_A5Class]
  rcases buckyClassSum_one r with ⟨h1, h2, h3, h4, h5⟩
  simp [h1, h2, h3, h4, h5]

/-- Power-sum trace `p₁` for `Y` (`d_Y = 3`). -/
theorem trace_buckyRepEnd_Y_1 (r : ℂ) :
    LinearMap.trace ℂ _ ((buckyRepEnd .Y 0 1 r) ^ 1) = -r + 1 + (Real.sqrt 5 : ℂ) := by
  rw [trace_buckyRepEnd_pow, sum_A5Class]
  rcases buckyClassSum_one r with ⟨h1, h2, h3, h4, h5⟩
  simp [h1, h2, h3, h4, h5]; ring

/-- Power-sum trace `p₂` for `Y` (`d_Y = 3`). -/
theorem trace_buckyRepEnd_Y_2 (r : ℂ) :
    LinearMap.trace ℂ _ ((buckyRepEnd .Y 0 1 r) ^ 2) = 3 * r ^ 2 + 7 - (Real.sqrt 5 : ℂ) := by
  rcases buckyClassSum_two r with ⟨h1, h2, h3, h4, h5⟩
  simp [trace_buckyRepEnd_pow, sum_A5Class, h1, h2, h3, h4, h5]; ring

/-- Power-sum trace `p₃` for `Y` (`d_Y = 3`). -/
theorem trace_buckyRepEnd_Y_3 (r : ℂ) :
    LinearMap.trace ℂ _ ((buckyRepEnd .Y 0 1 r) ^ 3) =
      -r ^ 3 + 3 * (1 + (Real.sqrt 5 : ℂ)) * r ^ 2 + 3 * ((Real.sqrt 5 : ℂ) - 1) * r +
        4 + 2 * (Real.sqrt 5 : ℂ) := by
  rcases buckyClassSum_three r with ⟨h1, h2, h3, h4, h5⟩
  simp [trace_buckyRepEnd_pow, sum_A5Class, h1, h2, h3, h4, h5]; ring

/-- Power-sum trace `p₁` for `Z` (`d_Z = 3`). -/
theorem trace_buckyRepEnd_Z_1 (r : ℂ) :
    LinearMap.trace ℂ _ ((buckyRepEnd .Z 0 1 r) ^ 1) = -r + 1 - (Real.sqrt 5 : ℂ) := by
  rw [trace_buckyRepEnd_pow, sum_A5Class]
  rcases buckyClassSum_one r with ⟨h1, h2, h3, h4, h5⟩
  simp [h1, h2, h3, h4, h5]; ring

/-- Power-sum trace `p₂` for `Z` (`d_Z = 3`). -/
theorem trace_buckyRepEnd_Z_2 (r : ℂ) :
    LinearMap.trace ℂ _ ((buckyRepEnd .Z 0 1 r) ^ 2) = 3 * r ^ 2 + 7 + (Real.sqrt 5 : ℂ) := by
  rcases buckyClassSum_two r with ⟨h1, h2, h3, h4, h5⟩
  simp [trace_buckyRepEnd_pow, sum_A5Class, h1, h2, h3, h4, h5]; ring

/-- Power-sum trace `p₃` for `Z` (`d_Z = 3`). -/
theorem trace_buckyRepEnd_Z_3 (r : ℂ) :
    LinearMap.trace ℂ _ ((buckyRepEnd .Z 0 1 r) ^ 3) =
      -r ^ 3 + 3 * (1 - (Real.sqrt 5 : ℂ)) * r ^ 2 - 3 * ((Real.sqrt 5 : ℂ) + 1) * r +
        4 - 2 * (Real.sqrt 5 : ℂ) := by
  rcases buckyClassSum_three r with ⟨h1, h2, h3, h4, h5⟩
  simp [trace_buckyRepEnd_pow, sum_A5Class, h1, h2, h3, h4, h5]; ring

/-- Power-sum trace `p₁` for `V` (`d_V = 4`). -/
theorem trace_buckyRepEnd_V_1 (r : ℂ) :
    LinearMap.trace ℂ _ ((buckyRepEnd .V 0 1 r) ^ 1) = -2 := by
  rw [trace_buckyRepEnd_pow, sum_A5Class]
  rcases buckyClassSum_one r with ⟨h1, h2, h3, h4, h5⟩
  simp [h1, h2, h3, h4, h5]

/-- Power-sum trace `p₂` for `V` (`d_V = 4`). -/
theorem trace_buckyRepEnd_V_2 (r : ℂ) :
    LinearMap.trace ℂ _ ((buckyRepEnd .V 0 1 r) ^ 2) = 4 * r ^ 2 + 4 * r + 6 := by
  rcases buckyClassSum_two r with ⟨h1, h2, h3, h4, h5⟩
  simp [trace_buckyRepEnd_pow, sum_A5Class, h1, h2, h3, h4, h5]; ring

/-- Power-sum trace `p₃` for `V` (`d_V = 4`). -/
theorem trace_buckyRepEnd_V_3 (r : ℂ) :
    LinearMap.trace ℂ _ ((buckyRepEnd .V 0 1 r) ^ 3) = -6 * r ^ 2 - 6 * r - 8 := by
  rcases buckyClassSum_three r with ⟨h1, h2, h3, h4, h5⟩
  simp [trace_buckyRepEnd_pow, sum_A5Class, h1, h2, h3, h4, h5]; ring

/-- Power-sum trace `p₄` for `V` (`d_V = 4`). -/
theorem trace_buckyRepEnd_V_4 (r : ℂ) :
    LinearMap.trace ℂ _ ((buckyRepEnd .V 0 1 r) ^ 4) =
      4 * r ^ 4 + 8 * r ^ 3 + 24 * r ^ 2 + 16 * r + 14 := by
  rcases buckyClassSum_four r with ⟨h1, h2, h3, h4, h5⟩
  simp [trace_buckyRepEnd_pow, sum_A5Class, h1, h2, h3, h4, h5]; ring

/-- Power-sum trace `p₁` for `W` (`d_W = 5`). -/
theorem trace_buckyRepEnd_W_1 (r : ℂ) :
    LinearMap.trace ℂ _ ((buckyRepEnd .W 0 1 r) ^ 1) = r := by
  rw [trace_buckyRepEnd_pow, sum_A5Class]
  rcases buckyClassSum_one r with ⟨h1, h2, h3, h4, h5⟩
  simp [h1, h2, h3, h4, h5]

/-- Power-sum trace `p₂` for `W` (`d_W = 5`). -/
theorem trace_buckyRepEnd_W_2 (r : ℂ) :
    LinearMap.trace ℂ _ ((buckyRepEnd .W 0 1 r) ^ 2) = 5 * r ^ 2 - 4 * r + 10 := by
  rcases buckyClassSum_two r with ⟨h1, h2, h3, h4, h5⟩
  simp [trace_buckyRepEnd_pow, sum_A5Class, h1, h2, h3, h4, h5]; ring

/-- Power-sum trace `p₃` for `W` (`d_W = 5`). -/
theorem trace_buckyRepEnd_W_3 (r : ℂ) :
    LinearMap.trace ℂ _ ((buckyRepEnd .W 0 1 r) ^ 3) = r ^ 3 + 6 * r := by
  rcases buckyClassSum_three r with ⟨h1, h2, h3, h4, h5⟩
  simp [trace_buckyRepEnd_pow, sum_A5Class, h1, h2, h3, h4, h5]

/-- Power-sum trace `p₄` for `W` (`d_W = 5`). -/
theorem trace_buckyRepEnd_W_4 (r : ℂ) :
    LinearMap.trace ℂ _ ((buckyRepEnd .W 0 1 r) ^ 4) =
      5 * r ^ 4 - 8 * r ^ 3 + 36 * r ^ 2 - 24 * r + 30 := by
  rcases buckyClassSum_four r with ⟨h1, h2, h3, h4, h5⟩
  simp [trace_buckyRepEnd_pow, sum_A5Class, h1, h2, h3, h4, h5]; ring

/-- Power-sum trace `p₅` for `W` (`d_W = 5`). -/
theorem trace_buckyRepEnd_W_5 (r : ℂ) :
    LinearMap.trace ℂ _ ((buckyRepEnd .W 0 1 r) ^ 5) =
      r ^ 5 + 20 * r ^ 3 + 20 * r + 10 := by
  rcases buckyClassSum_five r with ⟨h1, h2, h3, h4, h5⟩
  simp [trace_buckyRepEnd_pow, sum_A5Class, h1, h2, h3, h4, h5]; ring

end IrrepTraces

/-! ### 4. Characteristic Polynomials via Newton's Formula and Section 6 `f_Y`/`f_Z` Swap -/

section CharacteristicPolynomials

private lemma sqrt5_sq_complex : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)

private lemma sqrt5_ne_zero_complex : (Real.sqrt 5 : ℂ) ≠ 0 := by
  intro h; have hsq := sqrt5_sq_complex; rw [h] at hsq; norm_num at hsq

private lemma newtonEsymm_1 (p : ℕ → ℂ) : newtonEsymm p 1 = p 1 := by
  rw [newtonEsymm_succ]; simp

private lemma newtonEsymm_2 (p : ℕ → ℂ) :
    newtonEsymm p 2 = (2 : ℂ)⁻¹ * (p 1 * newtonEsymm p 1 - p 2) := by
  rw [newtonEsymm_succ]; simp [Finset.sum_Icc_succ_top]; ring

private lemma newtonEsymm_3 (p : ℕ → ℂ) :
    newtonEsymm p 3 = (3 : ℂ)⁻¹ * (p 1 * newtonEsymm p 2 - p 2 * newtonEsymm p 1 + p 3) := by
  rw [newtonEsymm_succ]; simp [Finset.sum_Icc_succ_top]; ring

private lemma newtonEsymm_4 (p : ℕ → ℂ) :
    newtonEsymm p 4 = (4 : ℂ)⁻¹ *
      (p 1 * newtonEsymm p 3 - p 2 * newtonEsymm p 2 + p 3 * newtonEsymm p 1 - p 4) := by
  rw [newtonEsymm_succ]; simp [Finset.sum_Icc_succ_top]; ring

private lemma newtonEsymm_5 (p : ℕ → ℂ) :
    newtonEsymm p 5 = (5 : ℂ)⁻¹ *
      (p 1 * newtonEsymm p 4 - p 2 * newtonEsymm p 3 + p 3 * newtonEsymm p 2 -
        p 4 * newtonEsymm p 1 + p 5) := by
  rw [newtonEsymm_succ]; simp [Finset.sum_Icc_succ_top]; ring

private lemma eval_newtonSignedCharpoly_1 (p : ℕ → ℂ) (t : ℂ) :
    (newtonSignedCharpoly 1 p).eval t = p 1 - t := by
  rw [eval_newtonSignedCharpoly, eval_newtonCharpoly]
  simp [Finset.sum_range_succ, newtonEsymm_1]; ring

private lemma eval_newtonSignedCharpoly_3 (p : ℕ → ℂ) (t : ℂ) :
    (newtonSignedCharpoly 3 p).eval t =
      newtonEsymm p 3 - newtonEsymm p 2 * t + newtonEsymm p 1 * t ^ 2 - t ^ 3 := by
  rw [eval_newtonSignedCharpoly, eval_newtonCharpoly]
  simp [Finset.sum_range_succ]; ring

private lemma eval_newtonSignedCharpoly_4 (p : ℕ → ℂ) (t : ℂ) :
    (newtonSignedCharpoly 4 p).eval t =
      newtonEsymm p 4 - newtonEsymm p 3 * t + newtonEsymm p 2 * t ^ 2 -
        newtonEsymm p 1 * t ^ 3 + t ^ 4 := by
  rw [eval_newtonSignedCharpoly, eval_newtonCharpoly]
  simp [Finset.sum_range_succ]; ring

private lemma eval_newtonSignedCharpoly_5 (p : ℕ → ℂ) (t : ℂ) :
    (newtonSignedCharpoly 5 p).eval t =
      newtonEsymm p 5 - newtonEsymm p 4 * t + newtonEsymm p 3 * t ^ 2 -
        newtonEsymm p 2 * t ^ 3 + newtonEsymm p 1 * t ^ 4 - t ^ 5 := by
  rw [eval_newtonSignedCharpoly, eval_newtonCharpoly]
  simp [Finset.sum_range_succ]; ring

/-- Signed characteristic polynomial `f_U(t) = r - t + 2` for the trivial representation `U`. -/
noncomputable def buckySignedPolyU (r : ℂ) : ℂ[X] := C r - X + C 2

/-- Definitional expansion of `buckySignedPolyU`. -/
theorem buckySignedPolyU_def (r : ℂ) : buckySignedPolyU r = C r - X + C 2 := by rfl

/-- Evaluation of `buckySignedPolyU`. -/
@[simp]
theorem eval_buckySignedPolyU (r t : ℂ) : (buckySignedPolyU r).eval t = r - t + 2 := by
  simp [buckySignedPolyU_def]

/-- Signed characteristic polynomial `f_Y(t)` for the `3`-dimensional representation `Y`. -/
noncomputable def buckySignedPolyY (r : ℂ) : ℂ[X] :=
  C (r ^ 3 - (1 / 2 : ℂ) * (Real.sqrt 5 : ℂ) * r - (1 / 2 : ℂ) * r - (Real.sqrt 5 : ℂ) + 3) +
    C (r ^ 2 + (Real.sqrt 5 : ℂ) * r + r - (3 / 2 : ℂ) * (Real.sqrt 5 : ℂ) + (1 / 2 : ℂ)) * X +
    C (-r + (Real.sqrt 5 : ℂ) + 1) * X ^ 2 - X ^ 3

/-- Definitional expansion of `buckySignedPolyY`. -/
theorem buckySignedPolyY_def (r : ℂ) :
    buckySignedPolyY r =
      C (r ^ 3 - (1 / 2 : ℂ) * (Real.sqrt 5 : ℂ) * r - (1 / 2 : ℂ) * r - (Real.sqrt 5 : ℂ) + 3) +
        C (r ^ 2 + (Real.sqrt 5 : ℂ) * r + r - (3 / 2 : ℂ) * (Real.sqrt 5 : ℂ) + (1 / 2 : ℂ)) *
          X +
        C (-r + (Real.sqrt 5 : ℂ) + 1) * X ^ 2 - X ^ 3 := by rfl

/-- Evaluation of `buckySignedPolyY`. -/
@[simp]
theorem eval_buckySignedPolyY (r t : ℂ) :
    (buckySignedPolyY r).eval t =
      r ^ 3 + r ^ 2 * t - r * t ^ 2 - t ^ 3 + (Real.sqrt 5 : ℂ) * r * t +
        (Real.sqrt 5 : ℂ) * t ^ 2 + r * t + t ^ 2 - (1 / 2 : ℂ) * (Real.sqrt 5 : ℂ) * r -
        (3 / 2 : ℂ) * (Real.sqrt 5 : ℂ) * t - (1 / 2 : ℂ) * r + (1 / 2 : ℂ) * t -
        (Real.sqrt 5 : ℂ) + 3 := by
  simp only [buckySignedPolyY_def, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring

/-- Signed characteristic polynomial `f_Z(t)` for the `3`-dimensional representation `Z`. -/
noncomputable def buckySignedPolyZ (r : ℂ) : ℂ[X] :=
  C (r ^ 3 + (1 / 2 : ℂ) * (Real.sqrt 5 : ℂ) * r - (1 / 2 : ℂ) * r + (Real.sqrt 5 : ℂ) + 3) +
    C (r ^ 2 - (Real.sqrt 5 : ℂ) * r + r + (3 / 2 : ℂ) * (Real.sqrt 5 : ℂ) + (1 / 2 : ℂ)) * X +
    C (-r - (Real.sqrt 5 : ℂ) + 1) * X ^ 2 - X ^ 3

/-- Definitional expansion of `buckySignedPolyZ`. -/
theorem buckySignedPolyZ_def (r : ℂ) :
    buckySignedPolyZ r =
      C (r ^ 3 + (1 / 2 : ℂ) * (Real.sqrt 5 : ℂ) * r - (1 / 2 : ℂ) * r + (Real.sqrt 5 : ℂ) + 3) +
        C (r ^ 2 - (Real.sqrt 5 : ℂ) * r + r + (3 / 2 : ℂ) * (Real.sqrt 5 : ℂ) + (1 / 2 : ℂ)) *
          X +
        C (-r - (Real.sqrt 5 : ℂ) + 1) * X ^ 2 - X ^ 3 := by rfl

/-- Evaluation of `buckySignedPolyZ`. -/
@[simp]
theorem eval_buckySignedPolyZ (r t : ℂ) :
    (buckySignedPolyZ r).eval t =
      r ^ 3 + r ^ 2 * t - r * t ^ 2 - t ^ 3 - (Real.sqrt 5 : ℂ) * r * t -
        (Real.sqrt 5 : ℂ) * t ^ 2 + r * t + t ^ 2 + (1 / 2 : ℂ) * (Real.sqrt 5 : ℂ) * r +
        (3 / 2 : ℂ) * (Real.sqrt 5 : ℂ) * t - (1 / 2 : ℂ) * r + (1 / 2 : ℂ) * t +
        (Real.sqrt 5 : ℂ) + 3 := by
  simp only [buckySignedPolyZ_def, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring

/-- Signed characteristic polynomial `f_V(t)` for the `4`-dimensional representation `V`. -/
noncomputable def buckySignedPolyV (r : ℂ) : ℂ[X] :=
  (C (r ^ 2 + 2 * r + 1) - X - X ^ 2) * (C (r ^ 2 + 1) - X - X ^ 2)

/-- Definitional expansion of `buckySignedPolyV`. -/
theorem buckySignedPolyV_def (r : ℂ) :
    buckySignedPolyV r = (C (r ^ 2 + 2 * r + 1) - X - X ^ 2) * (C (r ^ 2 + 1) - X - X ^ 2) := by
  rfl

/-- Evaluation of `buckySignedPolyV`. -/
@[simp]
theorem eval_buckySignedPolyV (r t : ℂ) :
    (buckySignedPolyV r).eval t =
      (r ^ 2 - t ^ 2 + 2 * r - t + 1) * (r ^ 2 - t ^ 2 - t + 1) := by
  simp only [buckySignedPolyV_def, eval_mul, eval_sub, eval_pow, eval_C, eval_X]; ring

/-- Signed characteristic polynomial `f_W(t)` for the `5`-dimensional representation `W`. -/
noncomputable def buckySignedPolyW (r : ℂ) : ℂ[X] :=
  (C (r ^ 3 - r ^ 2 + r + 2) + C (-r ^ 2 + 2 * r - 3) * X + C (-r - 1) * X ^ 2 + X ^ 3) *
    (C (r ^ 2 - r + 1) - X - X ^ 2)

/-- Definitional expansion of `buckySignedPolyW`. -/
theorem buckySignedPolyW_def (r : ℂ) :
    buckySignedPolyW r =
      (C (r ^ 3 - r ^ 2 + r + 2) + C (-r ^ 2 + 2 * r - 3) * X + C (-r - 1) * X ^ 2 + X ^ 3) *
        (C (r ^ 2 - r + 1) - X - X ^ 2) := by rfl

/-- Evaluation of `buckySignedPolyW`. -/
@[simp]
theorem eval_buckySignedPolyW (r t : ℂ) :
    (buckySignedPolyW r).eval t =
      (r ^ 3 - r ^ 2 * t - r * t ^ 2 + t ^ 3 - r ^ 2 + 2 * r * t - t ^ 2 + r - 3 * t + 2) *
        (r ^ 2 - t ^ 2 - r - t + 1) := by
  simp only [buckySignedPolyW_def, eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X]; ring

/-- Signed characteristic polynomial of `ρ_U(H(r))` via Newton's formula. -/
theorem signedCharpoly_buckyRepEnd_U (r : ℂ) :
    (-1 : ℂ[X]) ^ 1 * (buckyRepEnd .U 0 1 r).charpoly = buckySignedPolyU r := by
  rw [← linearMap_newtonSignedCharpoly_trace_pow_eq (buckyRepEnd .U 0 1 r)
      (by rw [finrank_buckyRepSpace, a5IrrepDeg_U])]
  apply Polynomial.funext; intro t
  rw [eval_newtonSignedCharpoly_1, trace_buckyRepEnd_U_1, eval_buckySignedPolyU]; ring

/-- Monic characteristic polynomial of `ρ_U(H(r))`. -/
theorem charpoly_buckyRepEnd_U (r : ℂ) :
    (buckyRepEnd .U 0 1 r).charpoly = -buckySignedPolyU r := by
  have h := signedCharpoly_buckyRepEnd_U r; linear_combination -h

/-- Signed characteristic polynomial of `ρ_Y(H(r))` via Newton's formula. -/
theorem signedCharpoly_buckyRepEnd_Y (r : ℂ) :
    (-1 : ℂ[X]) ^ 3 * (buckyRepEnd .Y 0 1 r).charpoly = buckySignedPolyY r := by
  set p : ℕ → ℂ := fun k ↦ LinearMap.trace ℂ _ ((buckyRepEnd .Y 0 1 r) ^ k)
  have hp1 : p 1 = -r + 1 + (Real.sqrt 5 : ℂ) := trace_buckyRepEnd_Y_1 r
  have hp2 : p 2 = 3 * r ^ 2 + 7 - (Real.sqrt 5 : ℂ) := trace_buckyRepEnd_Y_2 r
  have hp3 : p 3 = -r ^ 3 + 3 * (1 + (Real.sqrt 5 : ℂ)) * r ^ 2 +
      3 * ((Real.sqrt 5 : ℂ) - 1) * r + 4 + 2 * (Real.sqrt 5 : ℂ) := trace_buckyRepEnd_Y_3 r
  have he1 : newtonEsymm p 1 = -r + (Real.sqrt 5 : ℂ) + 1 := by
    rw [newtonEsymm_1, hp1]; ring
  have he2 : newtonEsymm p 2 =
      -r ^ 2 - (Real.sqrt 5 : ℂ) * r - r + (3 / 2 : ℂ) * (Real.sqrt 5 : ℂ) - (1 / 2 : ℂ) := by
    rw [newtonEsymm_2, he1, hp1, hp2]; linear_combination (1 / 2 : ℂ) * sqrt5_sq_complex
  have he3 : newtonEsymm p 3 =
      r ^ 3 - (1 / 2 : ℂ) * (Real.sqrt 5 : ℂ) * r - (1 / 2 : ℂ) * r - (Real.sqrt 5 : ℂ) + 3 := by
    rw [newtonEsymm_3, he1, he2, hp1, hp2, hp3]
    linear_combination ((5 / 6 : ℂ) - (1 / 3 : ℂ) * r) * sqrt5_sq_complex
  rw [← linearMap_newtonSignedCharpoly_trace_pow_eq (buckyRepEnd .Y 0 1 r)
      (by rw [finrank_buckyRepSpace, a5IrrepDeg_Y])]
  apply Polynomial.funext; intro t
  change (newtonSignedCharpoly 3 p).eval t = _
  rw [eval_newtonSignedCharpoly_3, he1, he2, he3, eval_buckySignedPolyY]; ring

/-- Monic characteristic polynomial of `ρ_Y(H(r))`. -/
theorem charpoly_buckyRepEnd_Y (r : ℂ) :
    (buckyRepEnd .Y 0 1 r).charpoly = -buckySignedPolyY r := by
  have h := signedCharpoly_buckyRepEnd_Y r; linear_combination -h

/-- Signed characteristic polynomial of `ρ_Z(H(r))` via Newton's formula. -/
theorem signedCharpoly_buckyRepEnd_Z (r : ℂ) :
    (-1 : ℂ[X]) ^ 3 * (buckyRepEnd .Z 0 1 r).charpoly = buckySignedPolyZ r := by
  set p : ℕ → ℂ := fun k ↦ LinearMap.trace ℂ _ ((buckyRepEnd .Z 0 1 r) ^ k)
  have hp1 : p 1 = -r + 1 - (Real.sqrt 5 : ℂ) := trace_buckyRepEnd_Z_1 r
  have hp2 : p 2 = 3 * r ^ 2 + 7 + (Real.sqrt 5 : ℂ) := trace_buckyRepEnd_Z_2 r
  have hp3 : p 3 = -r ^ 3 + 3 * (1 - (Real.sqrt 5 : ℂ)) * r ^ 2 -
      3 * ((Real.sqrt 5 : ℂ) + 1) * r + 4 - 2 * (Real.sqrt 5 : ℂ) := trace_buckyRepEnd_Z_3 r
  have he1 : newtonEsymm p 1 = -r - (Real.sqrt 5 : ℂ) + 1 := by
    rw [newtonEsymm_1, hp1]; ring
  have he2 : newtonEsymm p 2 =
      -r ^ 2 + (Real.sqrt 5 : ℂ) * r - r - (3 / 2 : ℂ) * (Real.sqrt 5 : ℂ) - (1 / 2 : ℂ) := by
    rw [newtonEsymm_2, he1, hp1, hp2]; linear_combination (1 / 2 : ℂ) * sqrt5_sq_complex
  have he3 : newtonEsymm p 3 =
      r ^ 3 + (1 / 2 : ℂ) * (Real.sqrt 5 : ℂ) * r - (1 / 2 : ℂ) * r + (Real.sqrt 5 : ℂ) + 3 := by
    rw [newtonEsymm_3, he1, he2, hp1, hp2, hp3]
    linear_combination ((5 / 6 : ℂ) - (1 / 3 : ℂ) * r) * sqrt5_sq_complex
  rw [← linearMap_newtonSignedCharpoly_trace_pow_eq (buckyRepEnd .Z 0 1 r)
      (by rw [finrank_buckyRepSpace, a5IrrepDeg_Z])]
  apply Polynomial.funext; intro t
  change (newtonSignedCharpoly 3 p).eval t = _
  rw [eval_newtonSignedCharpoly_3, he1, he2, he3, eval_buckySignedPolyZ]; ring

/-- Monic characteristic polynomial of `ρ_Z(H(r))`. -/
theorem charpoly_buckyRepEnd_Z (r : ℂ) :
    (buckyRepEnd .Z 0 1 r).charpoly = -buckySignedPolyZ r := by
  have h := signedCharpoly_buckyRepEnd_Z r; linear_combination -h

/-- Signed characteristic polynomial of `ρ_V(H(r))` via Newton's formula. -/
theorem signedCharpoly_buckyRepEnd_V (r : ℂ) :
    (-1 : ℂ[X]) ^ 4 * (buckyRepEnd .V 0 1 r).charpoly = buckySignedPolyV r := by
  set p : ℕ → ℂ := fun k ↦ LinearMap.trace ℂ _ ((buckyRepEnd .V 0 1 r) ^ k)
  have hp1 : p 1 = -2 := trace_buckyRepEnd_V_1 r
  have hp2 : p 2 = 4 * r ^ 2 + 4 * r + 6 := trace_buckyRepEnd_V_2 r
  have hp3 : p 3 = -6 * r ^ 2 - 6 * r - 8 := trace_buckyRepEnd_V_3 r
  have hp4 : p 4 = 4 * r ^ 4 + 8 * r ^ 3 + 24 * r ^ 2 + 16 * r + 14 := trace_buckyRepEnd_V_4 r
  have he1 : newtonEsymm p 1 = -2 := by rw [newtonEsymm_1, hp1]
  have he2 : newtonEsymm p 2 = -2 * r ^ 2 - 2 * r - 1 := by
    rw [newtonEsymm_2, he1, hp1, hp2]; ring
  have he3 : newtonEsymm p 3 = 2 * r ^ 2 + 2 * r + 2 := by
    rw [newtonEsymm_3, he1, he2, hp1, hp2, hp3]; ring
  have he4 : newtonEsymm p 4 = r ^ 4 + 2 * r ^ 3 + 2 * r ^ 2 + 2 * r + 1 := by
    rw [newtonEsymm_4, he1, he2, he3, hp1, hp2, hp3, hp4]; ring
  rw [← linearMap_newtonSignedCharpoly_trace_pow_eq (buckyRepEnd .V 0 1 r)
      (by rw [finrank_buckyRepSpace, a5IrrepDeg_V])]
  apply Polynomial.funext; intro t
  change (newtonSignedCharpoly 4 p).eval t = _
  rw [eval_newtonSignedCharpoly_4, he1, he2, he3, he4, eval_buckySignedPolyV]; ring

/-- Monic characteristic polynomial of `ρ_V(H(r))`. -/
theorem charpoly_buckyRepEnd_V (r : ℂ) :
    (buckyRepEnd .V 0 1 r).charpoly = buckySignedPolyV r := by
  have h := signedCharpoly_buckyRepEnd_V r; linear_combination h

/-- Signed characteristic polynomial of `ρ_W(H(r))` via Newton's formula. -/
theorem signedCharpoly_buckyRepEnd_W (r : ℂ) :
    (-1 : ℂ[X]) ^ 5 * (buckyRepEnd .W 0 1 r).charpoly = buckySignedPolyW r := by
  set p : ℕ → ℂ := fun k ↦ LinearMap.trace ℂ _ ((buckyRepEnd .W 0 1 r) ^ k)
  have hp1 : p 1 = r := trace_buckyRepEnd_W_1 r
  have hp2 : p 2 = 5 * r ^ 2 - 4 * r + 10 := trace_buckyRepEnd_W_2 r
  have hp3 : p 3 = r ^ 3 + 6 * r := trace_buckyRepEnd_W_3 r
  have hp4 : p 4 = 5 * r ^ 4 - 8 * r ^ 3 + 36 * r ^ 2 - 24 * r + 30 := trace_buckyRepEnd_W_4 r
  have hp5 : p 5 = r ^ 5 + 20 * r ^ 3 + 20 * r + 10 := trace_buckyRepEnd_W_5 r
  have he1 : newtonEsymm p 1 = r := by rw [newtonEsymm_1, hp1]
  have he2 : newtonEsymm p 2 = -2 * r ^ 2 + 2 * r - 5 := by
    rw [newtonEsymm_2, he1, hp1, hp2]; ring
  have he3 : newtonEsymm p 3 = -2 * r ^ 3 + 2 * r ^ 2 - 3 * r := by
    rw [newtonEsymm_3, he1, he2, hp1, hp2, hp3]; ring
  have he4 : newtonEsymm p 4 = r ^ 4 - 2 * r ^ 3 + 5 * r ^ 2 - 4 * r + 5 := by
    rw [newtonEsymm_4, he1, he2, he3, hp1, hp2, hp3, hp4]; ring
  have he5 : newtonEsymm p 5 = r ^ 5 - 2 * r ^ 4 + 3 * r ^ 3 - r + 2 := by
    rw [newtonEsymm_5, he1, he2, he3, he4, hp1, hp2, hp3, hp4, hp5]; ring
  rw [← linearMap_newtonSignedCharpoly_trace_pow_eq (buckyRepEnd .W 0 1 r)
      (by rw [finrank_buckyRepSpace, a5IrrepDeg_W])]
  apply Polynomial.funext; intro t
  change (newtonSignedCharpoly 5 p).eval t = _
  rw [eval_newtonSignedCharpoly_5, he1, he2, he3, he4, he5, eval_buckySignedPolyW]; ring

/-- Monic characteristic polynomial of `ρ_W(H(r))`. -/
theorem charpoly_buckyRepEnd_W (r : ℂ) :
    (buckyRepEnd .W 0 1 r).charpoly = -buckySignedPolyW r := by
  have h := signedCharpoly_buckyRepEnd_W r; linear_combination -h

/-- Exact linear-times-quadratic factorization of `buckySignedPolyY r` for general `r`. -/
theorem buckySignedPolyY_factor (r : ℂ) :
    buckySignedPolyY r =
      (C r + X - C (((Real.sqrt 5 : ℂ) - 1) / 2)) *
        (C (r ^ 2 + r * (((Real.sqrt 5 : ℂ) - 1) / 2) + 1 - (Real.sqrt 5 : ℂ)) +
          C (((Real.sqrt 5 : ℂ) + 3) / 2) * X - X ^ 2) := by
  apply Polynomial.funext; intro t
  simp only [eval_buckySignedPolyY, eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X]
  linear_combination ((r + t - 2) / 4 : ℂ) * sqrt5_sq_complex

/-- Exact linear-times-quadratic factorization of `buckySignedPolyZ r` for general `r`. -/
theorem buckySignedPolyZ_factor (r : ℂ) :
    buckySignedPolyZ r =
      (C r + X + C (((Real.sqrt 5 : ℂ) + 1) / 2)) *
        (C (r ^ 2 - r * (((Real.sqrt 5 : ℂ) + 1) / 2) + 1 + (Real.sqrt 5 : ℂ)) +
          C ((3 - (Real.sqrt 5 : ℂ)) / 2) * X - X ^ 2) := by
  apply Polynomial.funext; intro t
  simp only [eval_buckySignedPolyZ, eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X]
  linear_combination ((r + t - 2) / 4 : ℂ) * sqrt5_sq_complex

/-- The polynomial printed for `f_Y(t)` in the source paper. -/
noncomputable def paperPrintedPolyY (r : ℂ) : ℂ[X] :=
  C (r ^ 3 + (1 / 2 : ℂ) * (Real.sqrt 5 : ℂ) * r - (1 / 2 : ℂ) * r + (Real.sqrt 5 : ℂ) + 3) +
    C (r ^ 2 - (Real.sqrt 5 : ℂ) * r + r + (3 / 2 : ℂ) * (Real.sqrt 5 : ℂ) + (1 / 2 : ℂ)) * X +
    C (-r - (Real.sqrt 5 : ℂ) + 1) * X ^ 2 - X ^ 3

/-- Definitional expansion of `paperPrintedPolyY`. -/
theorem paperPrintedPolyY_def (r : ℂ) :
    paperPrintedPolyY r =
      C (r ^ 3 + (1 / 2 : ℂ) * (Real.sqrt 5 : ℂ) * r - (1 / 2 : ℂ) * r + (Real.sqrt 5 : ℂ) + 3) +
        C (r ^ 2 - (Real.sqrt 5 : ℂ) * r + r + (3 / 2 : ℂ) * (Real.sqrt 5 : ℂ) + (1 / 2 : ℂ)) *
          X +
        C (-r - (Real.sqrt 5 : ℂ) + 1) * X ^ 2 - X ^ 3 := by rfl

/-- The polynomial printed for `f_Z(t)` in the source paper. -/
noncomputable def paperPrintedPolyZ (r : ℂ) : ℂ[X] :=
  C (r ^ 3 - (1 / 2 : ℂ) * (Real.sqrt 5 : ℂ) * r - (1 / 2 : ℂ) * r - (Real.sqrt 5 : ℂ) + 3) +
    C (r ^ 2 + (Real.sqrt 5 : ℂ) * r + r - (3 / 2 : ℂ) * (Real.sqrt 5 : ℂ) + (1 / 2 : ℂ)) * X +
    C (-r + (Real.sqrt 5 : ℂ) + 1) * X ^ 2 - X ^ 3

/-- Definitional expansion of `paperPrintedPolyZ`. -/
theorem paperPrintedPolyZ_def (r : ℂ) :
    paperPrintedPolyZ r =
      C (r ^ 3 - (1 / 2 : ℂ) * (Real.sqrt 5 : ℂ) * r - (1 / 2 : ℂ) * r - (Real.sqrt 5 : ℂ) + 3) +
        C (r ^ 2 + (Real.sqrt 5 : ℂ) * r + r - (3 / 2 : ℂ) * (Real.sqrt 5 : ℂ) + (1 / 2 : ℂ)) *
          X +
        C (-r + (Real.sqrt 5 : ℂ) + 1) * X ^ 2 - X ^ 3 := by rfl

/-- **Section 6 `f_Y`/`f_Z` swap**: the printed `f_Y(t)` equals the signed characteristic
polynomial of `ρ_Z(H(r))`. -/
theorem paperPrintedPolyY_eq_signedCharpoly_Z (r : ℂ) :
    paperPrintedPolyY r = (-1 : ℂ[X]) ^ 3 * (buckyRepEnd .Z 0 1 r).charpoly := by
  rw [signedCharpoly_buckyRepEnd_Z, paperPrintedPolyY_def, buckySignedPolyZ_def]

/-- **Section 6 `f_Y`/`f_Z` swap**: the printed `f_Z(t)` equals the signed characteristic
polynomial of `ρ_Y(H(r))`. -/
theorem paperPrintedPolyZ_eq_signedCharpoly_Y (r : ℂ) :
    paperPrintedPolyZ r = (-1 : ℂ[X]) ^ 3 * (buckyRepEnd .Y 0 1 r).charpoly := by
  rw [signedCharpoly_buckyRepEnd_Y, paperPrintedPolyZ_def, buckySignedPolyY_def]

/-- **Section 6 `f_Y` counterexample at `r = 1`**: the true signed characteristic polynomial of
`ρ_Y(H(1))` disagrees with the printed formula `paperPrintedPolyY 1`. -/
theorem erratum_buckyPolyY_ne_paperPrinted :
    (-1 : ℂ[X]) ^ 3 * (buckyRepEnd .Y 0 1 1).charpoly ≠ paperPrintedPolyY 1 := by
  intro h
  rw [signedCharpoly_buckyRepEnd_Y, paperPrintedPolyY_eq_signedCharpoly_Z,
    signedCharpoly_buckyRepEnd_Z] at h
  have hev := congrArg (Polynomial.eval 0) h
  simp only [eval_buckySignedPolyY, eval_buckySignedPolyZ] at hev
  exact sqrt5_ne_zero_complex (by linear_combination (-1 / 3 : ℂ) * hev)

/-- **Section 6 `f_Z` counterexample at `r = 1`**: the true signed characteristic polynomial of
`ρ_Z(H(1))` disagrees with the printed formula `paperPrintedPolyZ 1`. -/
theorem erratum_buckyPolyZ_ne_paperPrinted :
    (-1 : ℂ[X]) ^ 3 * (buckyRepEnd .Z 0 1 1).charpoly ≠ paperPrintedPolyZ 1 := by
  intro h
  rw [signedCharpoly_buckyRepEnd_Z, paperPrintedPolyZ_eq_signedCharpoly_Y,
    signedCharpoly_buckyRepEnd_Y] at h
  have hev := congrArg (Polynomial.eval 0) h
  simp only [eval_buckySignedPolyY, eval_buckySignedPolyZ] at hev
  exact sqrt5_ne_zero_complex (by linear_combination (1 / 3 : ℂ) * hev)

end CharacteristicPolynomials

/-! ### 5. Full 60-Vertex Two-Bond Hückel Characteristic Polynomial Factorization -/

section FullFactorization

private lemma prod_A5Irrep (f : A5Irrep → ℂ[X]) :
    ∏ ρ : A5Irrep, f ρ = f .U * f .V * f .W * f .Y * f .Z := by
  change (Finset.univ : Finset A5Irrep).prod f = _
  have huniv : (Finset.univ : Finset A5Irrep) = {.U, .V, .W, .Y, .Z} := rfl
  rw [huniv]
  simp [Finset.prod_insert, mul_assoc]

/-- Wedderburn factorization of the `60 × 60` two-bond Hückel characteristic polynomial of
Buckminsterfullerene for arbitrary parameters `(α, β, γ : ℂ)`. -/
theorem charpoly_twoBondHuckelMatrix_bucky (α β γ : ℂ) :
    (twoBondHuckelMatrix α β γ buckySingleGraph buckyDoubleGraph).charpoly =
      (buckyRepEnd .U α β γ).charpoly ^ 1 * (buckyRepEnd .V α β γ).charpoly ^ 4 *
        (buckyRepEnd .W α β γ).charpoly ^ 5 * (buckyRepEnd .Y α β γ).charpoly ^ 3 *
        (buckyRepEnd .Z α β γ).charpoly ^ 3 := by
  rw [charpoly_twoBondHuckelMatrix_eq_prod_tauCeti ℂ (alternatingGroup (Fin 5)) α β γ
      buckySingleGraph buckyDoubleGraph (1 : alternatingGroup (Fin 5)),
    leftRegularEvalOne_ftaTwoBondHuckelEnd, buckyHuckelElement_eq_ftaGenSet_sum,
    ← Equiv.prod_comp a5IrrepEquiv]
  have hprod :
      ∏ ρ : A5Irrep,
          ((TauCeti.irreducibleRepresentation ℂ (a5IrrepEquiv ρ)).asAlgebraHom
            (buckyHuckelElement α β γ)).charpoly ^
              TauCeti.characterDegree ℂ (a5IrrepEquiv ρ) =
        ∏ ρ : A5Irrep, (buckyRepEnd ρ α β γ).charpoly ^ a5IrrepDeg ρ := by
    refine Finset.prod_congr rfl fun ρ _ ↦ ?_
    rw [buckyRepEnd_def, buckyRep_def]
    exact congrArg (fun n : ℕ ↦
      ((TauCeti.irreducibleRepresentation ℂ (a5IrrepEquiv ρ)).asAlgebraHom
        (buckyHuckelElement α β γ)).charpoly ^ n) (characterDegree_a5IrrepEquiv ρ)
  rw [hprod, prod_A5Irrep]
  simp only [a5IrrepDeg_U, a5IrrepDeg_V, a5IrrepDeg_W, a5IrrepDeg_Y, a5IrrepDeg_Z]

/-- Parameterized `α = 0, β = 1, γ = r` Wedderburn factorization of the `60 × 60` two-bond Hückel
characteristic polynomial of Buckminsterfullerene. -/
theorem charpoly_twoBondHuckelMatrix_bucky_param (r : ℂ) :
    (twoBondHuckelMatrix (0 : ℂ) 1 r buckySingleGraph buckyDoubleGraph).charpoly =
      (buckyRepEnd .U 0 1 r).charpoly ^ 1 * (buckyRepEnd .V 0 1 r).charpoly ^ 4 *
        (buckyRepEnd .W 0 1 r).charpoly ^ 5 * (buckyRepEnd .Y 0 1 r).charpoly ^ 3 *
        (buckyRepEnd .Z 0 1 r).charpoly ^ 3 :=
  charpoly_twoBondHuckelMatrix_bucky 0 1 r

/-- Explicit polynomial factorization of the `60 × 60` two-bond Hückel characteristic polynomial
of Buckminsterfullerene in terms of `buckySignedPoly{U,V,W,Y,Z}`. -/
theorem charpoly_twoBondHuckelMatrix_bucky_eq_signedProd (r : ℂ) :
    (twoBondHuckelMatrix (0 : ℂ) 1 r buckySingleGraph buckyDoubleGraph).charpoly =
      buckySignedPolyU r ^ 1 * buckySignedPolyV r ^ 4 * buckySignedPolyW r ^ 5 *
        buckySignedPolyY r ^ 3 * buckySignedPolyZ r ^ 3 := by
  rw [charpoly_twoBondHuckelMatrix_bucky_param, charpoly_buckyRepEnd_U, charpoly_buckyRepEnd_V,
    charpoly_buckyRepEnd_W, charpoly_buckyRepEnd_Y, charpoly_buckyRepEnd_Z]
  ring

end FullFactorization

end Papers.arxiv_2609_03292
