module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev ®, "A Lower Bound for
   Polynomial Calculus with Extension Rule", toc-v022a004, DOI:
   https://doi.org/10.4086/toc.2026.v022a004. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
public import CslibFrontier.Logics.Propositional.Algebraic.SubsetSum
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.VecNotation

/-!
# Core Definitions for Extended Polynomial Calculus with Square Root and Res-Lin

This module defines the proof systems, bit-size measures, and polynomial encodings used in the
formalization of Yaroslav Alekseev, *"A Lower Bound for Polynomial Calculus with Extension Rule"*,
Theory of Computing, Vol. 22, Article 4 (2026), `doi:10.4086/toc.2026.v022a004`.

## Main definitions

* `Papers.toc_v022a004.intBinSize`, `intUnarySize`, `ratSize`: bit-size measures for integers
  (binary and unary) and rationals (Definition 2.1).
* `Papers.toc_v022a004.intPolySize`, `ratPolySize`: coefficient bit-size measures for
  multivariate polynomials (Definition 2.2).
* `Papers.toc_v022a004.IsPCDerivation`, `IsPCRefutation`: Polynomial Calculus (`withSqrt = false`)
  and Polynomial Calculus with square root (`withSqrt = true`) (Definitions 2.3 and 2.6).
* `Papers.toc_v022a004.ExtSystem`, `IsExtPCDerivation`, `IsExtPCRefutation`,
  `IsSigmaPiSigmaExt`: extended polynomial calculus and `ΣΠΣ-PC` variants (Definitions 2.4, 2.5,
  2.8).
* `Papers.toc_v022a004.PCDerivation`: step-witnessed PC / PC√ derivation carrying explicit
  linear-combination scalars, used in Theorem 3.4 and explicit-scalar size bounds.
* `Papers.toc_v022a004.bvpPoly`, `bvpSystem`: the Binary Value Principle `BVP_n`
  (Definition 3.1).
* `Papers.toc_v022a004.LinearEq`, `LinearDisj`, `IsResLinProof`, `IsResLinRefutation`:
  the Res-Lin proof system and its binary/unary size measures (Definitions 4.1–4.4).
* `Papers.toc_v022a004.clauseProd`: polynomial translation of a linear disjunction
  (Definition 4.6).

## Main results

* `Papers.toc_v022a004.isPCDerivation_false_iff_cslib`: equivalence between `IsPCDerivation false`
  and `Cslib.Logic.PL.PC.IsProof`.
* `Papers.toc_v022a004.IsPCDerivation.eval_eq_zero`, `IsExtPCRefutation.not_exists_common_zero`:
  soundness of `PC√` and `Ext-PC√` over integral domains (Remark 2.7).
* `Papers.toc_v022a004.bvpSystem_no_bool_solution`: unsatisfiability of `BVP_n` over `{0, 1}^n`.
-/

public section

namespace Papers.toc_v022a004

open MvPolynomial

/-! ### Bit-size measures (Definitions 2.1 and 2.2) -/

/-- Binary bit size of an integer `z`: `1 + ⌈log₂(|z| + 1)⌉` (Definition 2.1). -/
@[expose] def intBinSize (z : ℤ) : ℕ :=
  1 + Nat.clog 2 (z.natAbs + 1)

/-- Unary size of an integer `z`: `1 + |z|` (Definition 2.1). -/
@[expose] def intUnarySize (z : ℤ) : ℕ :=
  1 + z.natAbs

/-- Binary bit size of a reduced rational `r = p / q`: `Size(p) + Size(q) - 1` (Definition 2.1). -/
@[expose] def ratSize (r : ℚ) : ℕ :=
  1 + Nat.clog 2 (r.num.natAbs + 1) + Nat.clog 2 (r.den + 1)

@[simp] theorem intBinSize_zero : intBinSize 0 = 1 := by
  simp [intBinSize]

@[simp] theorem intBinSize_neg (z : ℤ) : intBinSize (-z) = intBinSize z := by
  simp [intBinSize]

@[simp] theorem intUnarySize_zero : intUnarySize 0 = 1 := by
  simp [intUnarySize]

@[simp] theorem intUnarySize_neg (z : ℤ) : intUnarySize (-z) = intUnarySize z := by
  simp [intUnarySize]

@[simp] theorem ratSize_neg (r : ℚ) : ratSize (-r) = ratSize r := by
  simp [ratSize]

theorem one_le_intBinSize (z : ℤ) : 1 ≤ intBinSize z :=
  Nat.le_add_right 1 _

theorem one_le_intUnarySize (z : ℤ) : 1 ≤ intUnarySize z :=
  Nat.le_add_right 1 _

theorem intUnarySize_eq_one_add_natAbs (z : ℤ) : intUnarySize z = 1 + z.natAbs := by rfl

theorem ratSize_le_of_clog_le {r : ℚ} {a b : ℕ}
    (ha : Nat.clog 2 (r.num.natAbs + 1) ≤ a) (hb : Nat.clog 2 (r.den + 1) ≤ b) :
    ratSize r ≤ 1 + a + b := by
  unfold ratSize; omega

theorem one_le_ratSize (r : ℚ) : 1 ≤ ratSize r := by
  unfold ratSize; omega

theorem two_le_ratSize (r : ℚ) : 2 ≤ ratSize r := by
  have hden : 2 ≤ r.den + 1 := by have := r.den_pos; omega
  have hclog : 1 ≤ Nat.clog 2 (r.den + 1) := by
    rw [← Nat.clog_pow 2 1 (by decide)]
    exact Nat.clog_mono_right 2 hden
  unfold ratSize; omega

theorem intBinSize_le_intUnarySize (z : ℤ) : intBinSize z ≤ intUnarySize z := by
  unfold intBinSize intUnarySize
  have h : Nat.clog 2 (z.natAbs + 1) ≤ z.natAbs := by
    refine Nat.clog_le_of_le_pow ?_
    induction z.natAbs with
    | zero => simp
    | succ k ih =>
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega
  omega

theorem ratSize_intCast (z : ℤ) : ratSize (z : ℚ) = intBinSize z + 1 := by
  have h2 : Nat.clog 2 2 = 1 := by decide
  simp [ratSize, intBinSize, h2]

theorem ratSize_natCast (n : ℕ) : ratSize (n : ℚ) = intBinSize (n : ℤ) + 1 := by
  simpa using ratSize_intCast (n : ℤ)

theorem natAbs_add_one_le_two_pow_intBinSize (z : ℤ) :
    z.natAbs + 1 ≤ 2 ^ (intBinSize z - 1) := by
  simpa [intBinSize] using Nat.le_pow_clog (by decide : 1 < 2) (z.natAbs + 1)

theorem num_add_one_mul_den_add_one_le_two_pow_ratSize (r : ℚ) :
    (r.num.natAbs + 1) * (r.den + 1) ≤ 2 ^ (ratSize r - 1) := by
  have h1 := Nat.le_pow_clog (by decide : 1 < 2) (r.num.natAbs + 1)
  have h2 := Nat.le_pow_clog (by decide : 1 < 2) (r.den + 1)
  calc (r.num.natAbs + 1) * (r.den + 1)
      ≤ 2 ^ Nat.clog 2 (r.num.natAbs + 1) * 2 ^ Nat.clog 2 (r.den + 1) :=
        Nat.mul_le_mul h1 h2
    _ = 2 ^ (Nat.clog 2 (r.num.natAbs + 1) + Nat.clog 2 (r.den + 1)) := (pow_add _ _ _).symm
    _ = 2 ^ (ratSize r - 1) := by congr 1; unfold ratSize; omega

theorem den_le_two_pow_ratSize (r : ℚ) : r.den ≤ 2 ^ ratSize r := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (r.den + 1)
  have hle : Nat.clog 2 (r.den + 1) ≤ ratSize r := by unfold ratSize; omega
  exact (Nat.le_succ r.den).trans (h.trans (Nat.pow_le_pow_right (by decide) hle))

theorem num_natAbs_le_two_pow_ratSize (r : ℚ) : r.num.natAbs ≤ 2 ^ ratSize r := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (r.num.natAbs + 1)
  have hle : Nat.clog 2 (r.num.natAbs + 1) ≤ ratSize r := by unfold ratSize; omega
  exact (Nat.le_succ _).trans (h.trans (Nat.pow_le_pow_right (by decide) hle))

/-- Bit size of an integer polynomial: sum of binary sizes of nonzero coefficients, with `0`
having size `1` (Definition 2.2). -/
noncomputable def intPolySize {V : Type*} (p : MvPolynomial V ℤ) : ℕ :=
  if p.support.card = 0 then 1 else ∑ m ∈ p.support, intBinSize (p.coeff m)

/-- Bit size of a rational polynomial: sum of rational sizes of nonzero coefficients, with `0`
having size `1` (Definition 2.2). -/
noncomputable def ratPolySize {V : Type*} (p : MvPolynomial V ℚ) : ℕ :=
  if p.support.card = 0 then 1 else ∑ m ∈ p.support, ratSize (p.coeff m)

@[simp] theorem intPolySize_zero {V : Type*} : intPolySize (0 : MvPolynomial V ℤ) = 1 := by
  simp [intPolySize]

@[simp] theorem ratPolySize_zero {V : Type*} : ratPolySize (0 : MvPolynomial V ℚ) = 1 := by
  simp [ratPolySize]

theorem intPolySize_eq_sum {V : Type*} {p : MvPolynomial V ℤ} (hp : p ≠ 0) :
    intPolySize p = ∑ m ∈ p.support, intBinSize (p.coeff m) := by
  have hne : p.support.card ≠ 0 := by
    rwa [ne_eq, Finset.card_eq_zero, MvPolynomial.support_eq_empty]
  simp [intPolySize, hne]

theorem ratPolySize_eq_sum {V : Type*} {p : MvPolynomial V ℚ} (hp : p ≠ 0) :
    ratPolySize p = ∑ m ∈ p.support, ratSize (p.coeff m) := by
  have hne : p.support.card ≠ 0 := by
    rwa [ne_eq, Finset.card_eq_zero, MvPolynomial.support_eq_empty]
  simp [ratPolySize, hne]

theorem one_le_intPolySize {V : Type*} (p : MvPolynomial V ℤ) : 1 ≤ intPolySize p := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [intPolySize_eq_sum hp]
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hp
    exact (one_le_intBinSize (p.coeff m)).trans
      (Finset.single_le_sum (f := fun m => intBinSize (p.coeff m)) (fun _ _ => Nat.zero_le _) hm)

theorem one_le_ratPolySize {V : Type*} (p : MvPolynomial V ℚ) : 1 ≤ ratPolySize p := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [ratPolySize_eq_sum hp]
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hp
    exact (one_le_ratSize (p.coeff m)).trans
      (Finset.single_le_sum (f := fun m => ratSize (p.coeff m)) (fun _ _ => Nat.zero_le _) hm)

theorem intPolySize_C {V : Type*} (z : ℤ) :
    intPolySize (C z : MvPolynomial V ℤ) = intBinSize z := by
  classical
  by_cases hz : z = 0
  · simp [hz]
  · have hne : (C z : MvPolynomial V ℤ) ≠ 0 := by simp [hz]
    rw [intPolySize_eq_sum hne, MvPolynomial.support_C, ite_eq_right_iff.mpr (fun h => absurd h hz),
      Finset.sum_singleton, MvPolynomial.coeff_C]
    simp

theorem ratPolySize_C {V : Type*} {r : ℚ} (hr : r ≠ 0) :
    ratPolySize (C r : MvPolynomial V ℚ) = ratSize r := by
  classical
  have hne : (C r : MvPolynomial V ℚ) ≠ 0 := by simp [hr]
  rw [ratPolySize_eq_sum hne, MvPolynomial.support_C, ite_eq_right_iff.mpr (fun h => absurd h hr),
    Finset.sum_singleton, MvPolynomial.coeff_C]
  simp

theorem ratPolySize_C_le {V : Type*} (r : ℚ) :
    ratPolySize (C r : MvPolynomial V ℚ) ≤ ratSize r := by
  by_cases hr : r = 0
  · rw [hr, map_zero, ratPolySize_zero]
    exact one_le_ratSize 0
  · exact le_of_eq (ratPolySize_C hr)

theorem ratSize_le_ratPolySize {V : Type*} (p : MvPolynomial V ℚ) (m : V →₀ ℕ)
    (hm : m ∈ p.support) : ratSize (p.coeff m) ≤ ratPolySize p := by
  have hp : p ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m, hm⟩
  rw [ratPolySize_eq_sum hp]
  exact Finset.single_le_sum (f := fun m => ratSize (p.coeff m)) (fun _ _ => Nat.zero_le _) hm

private theorem coeff_X_mul_eq {V R : Type*} [CommSemiring R] (v : V)
    (p : MvPolynomial V R) (m : V →₀ ℕ) :
    (X v * p).coeff m = if Finsupp.single v 1 ≤ m then p.coeff (m - Finsupp.single v 1) else 0 := by
  classical
  rw [X, MvPolynomial.coeff_monomial_mul']
  simp

theorem ratPolySize_mul_X {V : Type*} (v : V) (p : MvPolynomial V ℚ) :
    ratPolySize (X v * p) = ratPolySize p := by
  classical
  by_cases hp : p = 0
  · simp [hp]
  · have hXp : X v * p ≠ 0 := mul_ne_zero (X_ne_zero v) hp
    rw [ratPolySize_eq_sum hXp, ratPolySize_eq_sum hp]
    refine Finset.sum_bij (fun m _ => m - Finsupp.single v 1) ?_ ?_ ?_ ?_
    · intro m hm
      rw [mem_support_iff, coeff_X_mul_eq] at hm
      split_ifs at hm with hle
      · exact mem_support_iff.mpr hm
      · exact absurd rfl hm
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [mem_support_iff, coeff_X_mul_eq] at hm₁ hm₂
      have h1 : Finsupp.single v 1 ≤ m₁ := by
        by_contra hc; simp [hc] at hm₁
      have h2 : Finsupp.single v 1 ≤ m₂ := by
        by_contra hc; simp [hc] at hm₂
      have := congrArg (· + Finsupp.single v 1) heq
      simpa [tsub_add_cancel_of_le h1, tsub_add_cancel_of_le h2] using this
    · intro m hm
      refine ⟨m + Finsupp.single v 1, ?_, by simp⟩
      rw [mem_support_iff, coeff_X_mul_eq, ite_eq_left_iff.mpr (fun h => absurd le_add_self h),
        add_tsub_cancel_right]
      exact mem_support_iff.mp hm
    · intro m hm
      rw [mem_support_iff, coeff_X_mul_eq] at hm
      have h1 : Finsupp.single v 1 ≤ m := by
        by_contra hc; simp [hc] at hm
      rw [coeff_X_mul_eq, ite_eq_left_iff.mpr (fun h => absurd h1 h)]

/-- Total bit size of a list of integer polynomials. -/
noncomputable def intProofSize {V : Type*} (ls : List (MvPolynomial V ℤ)) : ℕ :=
  (ls.map intPolySize).sum

/-- Total bit size of a list of rational polynomials. -/
noncomputable def ratProofSize {V : Type*} (ls : List (MvPolynomial V ℚ)) : ℕ :=
  (ls.map ratPolySize).sum

@[simp] theorem intProofSize_nil {V : Type*} :
    intProofSize ([] : List (MvPolynomial V ℤ)) = 0 := by simp [intProofSize]

@[simp] theorem intProofSize_cons {V : Type*} (p : MvPolynomial V ℤ)
    (ls : List (MvPolynomial V ℤ)) :
    intProofSize (p :: ls) = intPolySize p + intProofSize ls := by simp [intProofSize]

@[simp] theorem intProofSize_append {V : Type*} (ls₁ ls₂ : List (MvPolynomial V ℤ)) :
    intProofSize (ls₁ ++ ls₂) = intProofSize ls₁ + intProofSize ls₂ := by
  simp [intProofSize]

@[simp] theorem ratProofSize_nil {V : Type*} :
    ratProofSize ([] : List (MvPolynomial V ℚ)) = 0 := by simp [ratProofSize]

@[simp] theorem ratProofSize_cons {V : Type*} (p : MvPolynomial V ℚ)
    (ls : List (MvPolynomial V ℚ)) :
    ratProofSize (p :: ls) = ratPolySize p + ratProofSize ls := by simp [ratProofSize]

@[simp] theorem ratProofSize_append {V : Type*} (ls₁ ls₂ : List (MvPolynomial V ℚ)) :
    ratProofSize (ls₁ ++ ls₂) = ratProofSize ls₁ + ratProofSize ls₂ := by
  simp [ratProofSize]

theorem length_le_ratProofSize {V : Type*} (ls : List (MvPolynomial V ℚ)) :
    ls.length ≤ ratProofSize ls := by
  induction ls with
  | nil => simp
  | cons p ls ih =>
    simp only [List.length_cons, ratProofSize_cons]
    have := one_le_ratPolySize p
    omega

theorem ratPolySize_le_ratProofSize {V : Type*} {p : MvPolynomial V ℚ}
    {ls : List (MvPolynomial V ℚ)} (hp : p ∈ ls) : ratPolySize p ≤ ratProofSize ls := by
  induction ls with
  | nil => simp at hp
  | cons q ls ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · simp only [ratProofSize_cons]; omega
    · simp only [ratProofSize_cons]; have := ih h; omega

theorem intPolySize_le_intProofSize {V : Type*} {p : MvPolynomial V ℤ}
    {ls : List (MvPolynomial V ℤ)} (hp : p ∈ ls) : intPolySize p ≤ intProofSize ls := by
  induction ls with
  | nil => simp at hp
  | cons q ls ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · simp only [intProofSize_cons]; omega
    · simp only [intProofSize_cons]; have := ih h; omega

/-! ### Polynomial Calculus and Polynomial Calculus with Square Root (Defs 2.3–2.8) -/

/-- A Polynomial Calculus (`withSqrt = false`) or Polynomial Calculus with square root
(`withSqrt = true`) derivation from `Γ`, stored last line first (Definitions 2.3 and 2.6). -/
inductive IsPCDerivation {V R : Type*} [CommRing R] (withSqrt : Bool)
    (Γ : List (MvPolynomial V R)) : List (MvPolynomial V R) → Prop
  /-- The empty derivation. -/
  | nil : IsPCDerivation withSqrt Γ []
  /-- An initial axiom from `Γ`. -/
  | mem {ls p} (h : IsPCDerivation withSqrt Γ ls) (hp : p ∈ Γ) :
      IsPCDerivation withSqrt Γ (p :: ls)
  /-- A scalar linear combination `α * p + β * q` of two earlier lines. -/
  | linear {ls p q} (a b : R) (h : IsPCDerivation withSqrt Γ ls) (hp : p ∈ ls) (hq : q ∈ ls) :
      IsPCDerivation withSqrt Γ ((C a * p + C b * q) :: ls)
  /-- Multiplication of an earlier line by a variable `X v`. -/
  | mulVar {ls p} (v : V) (h : IsPCDerivation withSqrt Γ ls) (hp : p ∈ ls) :
      IsPCDerivation withSqrt Γ ((X v * p) :: ls)
  /-- Square root rule: derive `q` from an earlier line `p = q ^ 2` when `withSqrt = true`. -/
  | sqrt {ls p q} (h : IsPCDerivation withSqrt Γ ls) (hp : p ∈ ls)
      (hsq : q ^ 2 = p) (hw : withSqrt = true) :
      IsPCDerivation withSqrt Γ (q :: ls)

/-- `IsPCDerivation false` coincides exactly with `Cslib.Logic.PL.PC.IsProof`. -/
theorem isPCDerivation_false_iff_cslib {V R : Type*} [CommRing R]
    {Γ ls : List (MvPolynomial V R)} :
    IsPCDerivation false Γ ls ↔ Cslib.Logic.PL.PC.IsProof Γ ls := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | mem _ hp ih => exact ih.mem hp
    | linear a b _ hp hq ih => exact ih.linear a b hp hq
    | mulVar v _ hp ih => exact ih.mulVar v hp
    | sqrt _ _ _ hw => simp at hw
  · intro h
    induction h with
    | nil => exact .nil
    | mem _ hp ih => exact ih.mem hp
    | linear a b _ hp hq ih => exact ih.linear a b hp hq
    | mulVar v _ hp ih => exact ih.mulVar v hp

namespace IsPCDerivation

variable {V R : Type*} [CommRing R]

/-- A `PC` derivation is also a `PC√` derivation. -/
theorem to_withSqrt {Γ ls : List (MvPolynomial V R)} {w : Bool}
    (h : IsPCDerivation false Γ ls) : IsPCDerivation w Γ ls := by
  induction h with
  | nil => exact .nil
  | mem _ hp ih => exact ih.mem hp
  | linear a b _ hp hq ih => exact ih.linear a b hp hq
  | mulVar v _ hp ih => exact ih.mulVar v hp
  | sqrt _ _ _ hw => simp at hw

/-- Derivations are monotone in the axiom list. -/
theorem mono {w : Bool} {Γ Δ ls : List (MvPolynomial V R)}
    (h : IsPCDerivation w Γ ls) (hsub : Γ ⊆ Δ) : IsPCDerivation w Δ ls := by
  induction h with
  | nil => exact .nil
  | mem _ hp ih => exact ih.mem (hsub hp)
  | linear a b _ hp hq ih => exact ih.linear a b hp hq
  | mulVar v _ hp ih => exact ih.mulVar v hp
  | sqrt _ hp hsq hw ih => exact ih.sqrt hp hsq hw

/-- Concatenating two derivations from the same axioms yields a derivation. -/
theorem append {w : Bool} {Γ ls₁ ls₂ : List (MvPolynomial V R)}
    (h₁ : IsPCDerivation w Γ ls₁) (h₂ : IsPCDerivation w Γ ls₂) :
    IsPCDerivation w Γ (ls₁ ++ ls₂) := by
  induction h₁ with
  | nil => exact h₂
  | mem _ hp ih => exact ih.mem hp
  | linear a b _ hp hq ih =>
    exact ih.linear a b (List.mem_append_left _ hp) (List.mem_append_left _ hq)
  | mulVar v _ hp ih => exact ih.mulVar v (List.mem_append_left _ hp)
  | sqrt _ hp hsq hw ih => exact ih.sqrt (List.mem_append_left _ hp) hsq hw

/-- **Soundness (Remark 2.7).** Over an integral domain, every line of a `PC` or `PC√` derivation
vanishes at every common zero of the axioms. -/
theorem eval_eq_zero [IsDomain R] {w : Bool} {Γ ls : List (MvPolynomial V R)}
    (h : IsPCDerivation w Γ ls) {x : V → R} (hx : ∀ f ∈ Γ, eval x f = 0) :
    ∀ p ∈ ls, eval x p = 0 := by
  induction h with
  | nil => simp
  | mem _ hp ih => exact List.forall_mem_cons.mpr ⟨hx _ hp, ih⟩
  | linear a b _ hp hq ih =>
    exact List.forall_mem_cons.mpr ⟨by simp [ih _ hp, ih _ hq], ih⟩
  | mulVar v _ hp ih =>
    exact List.forall_mem_cons.mpr ⟨by simp [ih _ hp], ih⟩
  | @sqrt _ _ q _ hp hsq _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    have h0 : (eval x q) * (eval x q) = 0 := by
      rw [← sq, ← map_pow, hsq]
      exact ih _ hp
    exact mul_self_eq_zero.mp h0

/-- A derivation ending with a nonzero constant leaves no common zero of the axioms. -/
theorem exists_eval_ne_zero [IsDomain R] {w : Bool} {Γ ls : List (MvPolynomial V R)}
    (h : IsPCDerivation w Γ ls) {M : R} (hM : M ≠ 0) (hmem : C M ∈ ls) (x : V → R) :
    ∃ f ∈ Γ, eval x f ≠ 0 := by
  by_contra! hx
  have := h.eval_eq_zero hx (C M) hmem
  rw [eval_C] at this
  exact hM this

end IsPCDerivation

/-- A `PC` / `PC√` refutation of `Γ` is a derivation ending with a nonzero constant `C M`
(Definitions 2.3 and 2.6). -/
def IsPCRefutation {V R : Type*} [CommRing R] (withSqrt : Bool)
    (Γ : List (MvPolynomial V R)) (ls : List (MvPolynomial V R)) : Prop :=
  IsPCDerivation withSqrt Γ ls ∧ ∃ M : R, M ≠ 0 ∧ ls.head? = some (C M)

theorem isPCRefutation_iff {V R : Type*} [CommRing R] {withSqrt : Bool}
    {Γ ls : List (MvPolynomial V R)} :
    IsPCRefutation withSqrt Γ ls ↔
      IsPCDerivation withSqrt Γ ls ∧ ∃ M : R, M ≠ 0 ∧ ls.head? = some (C M) := by rfl

/-- An acyclic system of `m` extension definitions over `n` original variables: the `j`-th
extension polynomial `Q_j` depends only on the original variables `Fin n` and earlier extension
variables `Fin j.val` (Definition 2.4). -/
abbrev ExtSystem (n m : ℕ) (R : Type*) [CommRing R] :=
  (j : Fin m) → MvPolynomial (Fin n ⊕ Fin j.val) R

/-- Embed a polynomial in `Fin n ⊕ Fin j.val` into `Fin n ⊕ Fin m`. -/
noncomputable def liftExtPoly {n m : ℕ} {R : Type*} [CommRing R] (j : Fin m)
    (q : MvPolynomial (Fin n ⊕ Fin j.val) R) : MvPolynomial (Fin n ⊕ Fin m) R :=
  rename (Sum.map id (Fin.castLE j.isLt.le)) q

theorem liftExtPoly_eq_rename {n m : ℕ} {R : Type*} [CommRing R] (j : Fin m)
    (q : MvPolynomial (Fin n ⊕ Fin j.val) R) :
    liftExtPoly j q = rename (Sum.map id (Fin.castLE j.isLt.le)) q := by rfl

/-- Embed original-variable polynomials `Fin n` into `Fin n ⊕ Fin m`. -/
noncomputable def liftOrig {n m : ℕ} {R : Type*} [CommRing R]
    (Γ : List (MvPolynomial (Fin n) R)) : List (MvPolynomial (Fin n ⊕ Fin m) R) :=
  Γ.map (rename Sum.inl)

theorem mem_liftOrig {n m : ℕ} {R : Type*} [CommRing R]
    {Γ : List (MvPolynomial (Fin n) R)} {p : MvPolynomial (Fin n ⊕ Fin m) R} :
    p ∈ liftOrig Γ ↔ ∃ g ∈ Γ, rename Sum.inl g = p := by
  simp [liftOrig]

theorem rename_inl_mem_liftOrig {n m : ℕ} {R : Type*} [CommRing R]
    {Γ : List (MvPolynomial (Fin n) R)} {g : MvPolynomial (Fin n) R} (hg : g ∈ Γ) :
    rename (Sum.inl : Fin n → Fin n ⊕ Fin m) g ∈ liftOrig Γ :=
  mem_liftOrig.mpr ⟨g, hg, rfl⟩

/-- The `j`-th extension axiom `y_j - Q_j(x, y_0, ..., y_{j-1})`. -/
noncomputable def extAxiom {n m : ℕ} {R : Type*} [CommRing R]
    (ext : ExtSystem n m R) (j : Fin m) : MvPolynomial (Fin n ⊕ Fin m) R :=
  X (Sum.inr j) - liftExtPoly j (ext j)

theorem extAxiom_eq_sub {n m : ℕ} {R : Type*} [CommRing R]
    (ext : ExtSystem n m R) (j : Fin m) :
    extAxiom ext j = X (Sum.inr j) - liftExtPoly j (ext j) := by rfl

/-- The list of all extension axioms `y_j - Q_j` for `j : Fin m`. -/
noncomputable def extAxioms {n m : ℕ} {R : Type*} [CommRing R]
    (ext : ExtSystem n m R) : List (MvPolynomial (Fin n ⊕ Fin m) R) :=
  (List.finRange m).map (extAxiom ext)

theorem mem_extAxioms {n m : ℕ} {R : Type*} [CommRing R] {ext : ExtSystem n m R}
    {p : MvPolynomial (Fin n ⊕ Fin m) R} :
    p ∈ extAxioms ext ↔ ∃ j : Fin m, extAxiom ext j = p := by
  simp [extAxioms]

theorem extAxiom_mem_extAxioms {n m : ℕ} {R : Type*} [CommRing R]
    (ext : ExtSystem n m R) (j : Fin m) : extAxiom ext j ∈ extAxioms ext :=
  mem_extAxioms.mpr ⟨j, rfl⟩

/-- An `Ext-PC` (`withSqrt = false`) or `Ext-PC√` (`withSqrt = true`) derivation from `Γ` using
extension system `ext` (Definitions 2.4 and 2.8). -/
def IsExtPCDerivation {n m : ℕ} {R : Type*} [CommRing R] (withSqrt : Bool)
    (Γ : List (MvPolynomial (Fin n) R)) (ext : ExtSystem n m R)
    (ls : List (MvPolynomial (Fin n ⊕ Fin m) R)) : Prop :=
  IsPCDerivation withSqrt (liftOrig Γ ++ extAxioms ext) ls

theorem isExtPCDerivation_iff {n m : ℕ} {R : Type*} [CommRing R] {withSqrt : Bool}
    {Γ : List (MvPolynomial (Fin n) R)} {ext : ExtSystem n m R}
    {ls : List (MvPolynomial (Fin n ⊕ Fin m) R)} :
    IsExtPCDerivation withSqrt Γ ext ls ↔
      IsPCDerivation withSqrt (liftOrig Γ ++ extAxioms ext) ls := by rfl

/-- An `Ext-PC` (`withSqrt = false`) or `Ext-PC√` (`withSqrt = true`) refutation of `Γ`
(Definitions 2.4 and 2.8). -/
def IsExtPCRefutation {n m : ℕ} {R : Type*} [CommRing R] (withSqrt : Bool)
    (Γ : List (MvPolynomial (Fin n) R)) (ext : ExtSystem n m R)
    (ls : List (MvPolynomial (Fin n ⊕ Fin m) R)) : Prop :=
  IsPCRefutation withSqrt (liftOrig Γ ++ extAxioms ext) ls

theorem isExtPCRefutation_iff {n m : ℕ} {R : Type*} [CommRing R] {withSqrt : Bool}
    {Γ : List (MvPolynomial (Fin n) R)} {ext : ExtSystem n m R}
    {ls : List (MvPolynomial (Fin n ⊕ Fin m) R)} :
    IsExtPCRefutation withSqrt Γ ext ls ↔
      IsExtPCDerivation withSqrt Γ ext ls ∧ ∃ M : R, M ≠ 0 ∧ ls.head? = some (C M) := by rfl

/-- An affine form `a₀ + ∑ i, aᵢ xᵢ` over `n` variables (used in `ΣΠΣ-PC`, Definition 2.5). -/
@[ext]
structure AffineForm (n : ℕ) (R : Type*) where
  /-- Constant term `a₀`. -/
  const : R
  /-- Linear coefficients `a₁, ..., aₙ`. -/
  coeffs : Fin n → R

/-- Convert an affine form to a multivariate polynomial in `Fin n`. -/
noncomputable def AffineForm.toPoly {n : ℕ} {R : Type*} [CommRing R]
    (a : AffineForm n R) : MvPolynomial (Fin n) R :=
  C a.const + ∑ i : Fin n, C (a.coeffs i) * X i

/-- Build an `ExtSystem` from a family of `ΣΠΣ` affine forms (Definition 2.5). -/
noncomputable def sigmaPiSigmaExt {n m : ℕ} {R : Type*} [CommRing R]
    (forms : Fin m → AffineForm n R) : ExtSystem n m R :=
  fun j => rename Sum.inl (forms j).toPoly

/-- Predicate asserting that an `ExtSystem` is a `ΣΠΣ` affine extension (Definition 2.5). -/
def IsSigmaPiSigmaExt {n m : ℕ} {R : Type*} [CommRing R] (ext : ExtSystem n m R) : Prop :=
  ∃ forms : Fin m → AffineForm n R, ext = sigmaPiSigmaExt forms

/-- A `ΣΠΣ-PC` (`withSqrt = false`) or `ΣΠΣ-PC√` (`withSqrt = true`) derivation from `Γ`
(Definitions 2.5 and 2.8). -/
def IsSigmaPiSigmaPCDerivation {n m : ℕ} {R : Type*} [CommRing R] (withSqrt : Bool)
    (Γ : List (MvPolynomial (Fin n) R)) (forms : Fin m → AffineForm n R)
    (ls : List (MvPolynomial (Fin n ⊕ Fin m) R)) : Prop :=
  IsExtPCDerivation withSqrt Γ (sigmaPiSigmaExt forms) ls

/-- A `ΣΠΣ-PC` / `ΣΠΣ-PC√` refutation of `Γ` (Definitions 2.5 and 2.8). -/
def IsSigmaPiSigmaPCRefutation {n m : ℕ} {R : Type*} [CommRing R] (withSqrt : Bool)
    (Γ : List (MvPolynomial (Fin n) R)) (forms : Fin m → AffineForm n R)
    (ls : List (MvPolynomial (Fin n ⊕ Fin m) R)) : Prop :=
  IsExtPCRefutation withSqrt Γ (sigmaPiSigmaExt forms) ls

/-- Every `ΣΠΣ-PC` (resp. `ΣΠΣ-PC√`) derivation is directly an `Ext-PC` (resp. `Ext-PC√`)
derivation of identical size (exact simulation, Section 2). -/
theorem IsSigmaPiSigmaPCDerivation.toExt {n m : ℕ} {R : Type*} [CommRing R] {w : Bool}
    {Γ : List (MvPolynomial (Fin n) R)} {forms : Fin m → AffineForm n R}
    {ls : List (MvPolynomial (Fin n ⊕ Fin m) R)}
    (h : IsSigmaPiSigmaPCDerivation w Γ forms ls) :
    IsExtPCDerivation w Γ (sigmaPiSigmaExt forms) ls := h

/-- Every `ΣΠΣ-PC` (resp. `ΣΠΣ-PC√`) refutation is directly an `Ext-PC` (resp. `Ext-PC√`)
refutation of identical size (Section 2). -/
theorem IsSigmaPiSigmaPCRefutation.toExt {n m : ℕ} {R : Type*} [CommRing R] {w : Bool}
    {Γ : List (MvPolynomial (Fin n) R)} {forms : Fin m → AffineForm n R}
    {ls : List (MvPolynomial (Fin n ⊕ Fin m) R)}
    (h : IsSigmaPiSigmaPCRefutation w Γ forms ls) :
    IsExtPCRefutation w Γ (sigmaPiSigmaExt forms) ls := h

/-! ### Step-witnessed derivations (for Theorem 3.4 and explicit-scalar size) -/

/-- A single witnessed derivation step in `PC` / `PC√` recording explicit scalars for linear
combinations. -/
inductive PCStep (V R : Type*) [CommRing R] (withSqrt : Bool) (Γ : List (MvPolynomial V R))
    (prev : List (MvPolynomial V R)) : MvPolynomial V R → Type _
  /-- Axiom from `Γ`. -/
  | mem (p : MvPolynomial V R) (hp : p ∈ Γ) : PCStep V R withSqrt Γ prev p
  /-- Linear combination `a * p + b * q` with explicit scalars `a, b : R`. -/
  | linear (a b : R) (p q : MvPolynomial V R) (hp : p ∈ prev) (hq : q ∈ prev) :
      PCStep V R withSqrt Γ prev (C a * p + C b * q)
  /-- Multiplication of `p ∈ prev` by variable `X v`. -/
  | mulVar (v : V) (p : MvPolynomial V R) (hp : p ∈ prev) :
      PCStep V R withSqrt Γ prev (X v * p)
  /-- Square root: `q` derived from `p ∈ prev` with `q ^ 2 = p`. -/
  | sqrt (p q : MvPolynomial V R) (hp : p ∈ prev) (hsq : q ^ 2 = p) (hw : withSqrt = true) :
      PCStep V R withSqrt Γ prev q

/-- A step-witnessed `PC` / `PC√` derivation carrying explicit linear-combination scalars. -/
inductive PCDerivation (V R : Type*) [CommRing R] (withSqrt : Bool)
    (Γ : List (MvPolynomial V R)) : List (MvPolynomial V R) → Type _
  /-- Empty derivation. -/
  | nil : PCDerivation V R withSqrt Γ []
  /-- Append one witnessed step to an earlier derivation. -/
  | cons {ls : List (MvPolynomial V R)} {p : MvPolynomial V R}
      (d : PCDerivation V R withSqrt Γ ls)
      (s : PCStep V R withSqrt Γ ls p) :
      PCDerivation V R withSqrt Γ (p :: ls)

/-- Forget step witnesses to obtain `IsPCDerivation`. -/
theorem PCDerivation.toIsPCDerivation {V R : Type*} [CommRing R] {w : Bool}
    {Γ ls : List (MvPolynomial V R)} (d : PCDerivation V R w Γ ls) :
    IsPCDerivation w Γ ls := by
  induction d with
  | nil => exact .nil
  | cons _ s ih =>
    cases s with
    | mem _ hp => exact ih.mem hp
    | linear a b _ _ hp hq => exact ih.linear a b hp hq
    | mulVar v _ hp => exact ih.mulVar v hp
    | sqrt _ _ hp hsq hw => exact ih.sqrt hp hsq hw

/-- List of all scalars `α, β` used in linear-combination steps of a witnessed derivation. -/
def PCDerivation.linScalars {V R : Type*} [CommRing R] {w : Bool}
    {Γ ls : List (MvPolynomial V R)} : PCDerivation V R w Γ ls → List R
  | .nil => []
  | .cons d s =>
    match s with
    | .linear a b _ _ _ _ => a :: b :: d.linScalars
    | _ => d.linScalars

@[simp] theorem PCDerivation.linScalars_nil {V R : Type*} [CommRing R] {w : Bool}
    {Γ : List (MvPolynomial V R)} :
    (PCDerivation.nil (withSqrt := w) (Γ := Γ)).linScalars = [] := by
  simp [PCDerivation.linScalars]

@[simp] theorem PCDerivation.linScalars_cons_mem {V R : Type*} [CommRing R] {w : Bool}
    {Γ ls : List (MvPolynomial V R)} (d : PCDerivation V R w Γ ls) (p : MvPolynomial V R)
    (hp : p ∈ Γ) : (d.cons (.mem p hp)).linScalars = d.linScalars := by
  simp [PCDerivation.linScalars]

@[simp] theorem PCDerivation.linScalars_cons_linear {V R : Type*} [CommRing R] {w : Bool}
    {Γ ls : List (MvPolynomial V R)} (d : PCDerivation V R w Γ ls) (a b : R)
    (p q : MvPolynomial V R) (hp : p ∈ ls) (hq : q ∈ ls) :
    (d.cons (.linear a b p q hp hq)).linScalars = a :: b :: d.linScalars := by
  simp [PCDerivation.linScalars]

@[simp] theorem PCDerivation.linScalars_cons_mulVar {V R : Type*} [CommRing R] {w : Bool}
    {Γ ls : List (MvPolynomial V R)} (d : PCDerivation V R w Γ ls) (v : V)
    (p : MvPolynomial V R) (hp : p ∈ ls) :
    (d.cons (.mulVar v p hp)).linScalars = d.linScalars := by
  simp [PCDerivation.linScalars]

@[simp] theorem PCDerivation.linScalars_cons_sqrt {V R : Type*} [CommRing R] {w : Bool}
    {Γ ls : List (MvPolynomial V R)} (d : PCDerivation V R w Γ ls)
    (p q : MvPolynomial V R) (hp : p ∈ ls) (hsq : q ^ 2 = p) (hw : w = true) :
    (d.cons (.sqrt p q hp hsq hw)).linScalars = d.linScalars := by
  simp [PCDerivation.linScalars]

/-- Explicit-scalar size of a witnessed rational `PC` / `PC√` derivation: sum of line bit sizes
plus bit sizes of all linear-combination scalars `α, β`. -/
noncomputable def PCDerivation.fullRatSize {V : Type*} {w : Bool}
    {Γ ls : List (MvPolynomial V ℚ)} (d : PCDerivation V ℚ w Γ ls) : ℕ :=
  ratProofSize ls + (d.linScalars.map ratSize).sum

theorem PCDerivation.fullRatSize_eq {V : Type*} {w : Bool}
    {Γ ls : List (MvPolynomial V ℚ)} (d : PCDerivation V ℚ w Γ ls) :
    d.fullRatSize = ratProofSize ls + (d.linScalars.map ratSize).sum := by rfl

/-! ### Evaluating acyclic extensions and soundness of `Ext-PC√` (Remark 2.7) -/

/-- Recursive evaluation of the first `k` extension variables at base assignment `b : Fin n → R`. -/
noncomputable def evalExtAux {n m : ℕ} {R : Type*} [CommRing R]
    (ext : ExtSystem n m R) (b : Fin n → R) : (k : ℕ) → (hk : k ≤ m) → Fin k → R
  | 0, _, i => Fin.elim0 i
  | k + 1, hk, i =>
    if h : i.val < k then
      evalExtAux ext b k (Nat.le_of_succ_le hk) ⟨i.val, h⟩
    else
      eval (Sum.elim b (evalExtAux ext b k (Nat.le_of_succ_le hk))) (ext ⟨k, hk⟩)

theorem evalExtAux_of_lt {n m : ℕ} {R : Type*} [CommRing R]
    (ext : ExtSystem n m R) (b : Fin n → R) {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ m)
    (i : Fin k₁) :
    evalExtAux ext b k₂ hk₂ (Fin.castLE hk₁ i) =
      evalExtAux ext b k₁ (hk₁.trans hk₂) i := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := Nat.le_zero.mp hk₁
    subst this; exact Fin.elim0 i
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk₁ with rfl | hlt
    · rfl
    · have hk₁' : k₁ ≤ k := Nat.le_of_lt_succ hlt
      have hilt : i.val < k := lt_of_lt_of_le i.isLt hk₁'
      simp only [evalExtAux, Fin.val_castLE, hilt, ↓reduceDIte]
      exact ih hk₁' (Nat.le_of_succ_le hk₂)

/-- Complete assignment `Fin n ⊕ Fin m → R` extending `b : Fin n → R` by evaluating each `Q_j`. -/
noncomputable def evalExt {n m : ℕ} {R : Type*} [CommRing R]
    (ext : ExtSystem n m R) (b : Fin n → R) : Fin n ⊕ Fin m → R :=
  Sum.elim b (evalExtAux ext b m le_rfl)

@[simp] theorem evalExt_inl {n m : ℕ} {R : Type*} [CommRing R]
    (ext : ExtSystem n m R) (b : Fin n → R) (i : Fin n) :
    evalExt ext b (Sum.inl i) = b i := by simp [evalExt]

theorem evalExt_extAxiom {n m : ℕ} {R : Type*} [CommRing R]
    (ext : ExtSystem n m R) (b : Fin n → R) (j : Fin m) :
    eval (evalExt ext b) (extAxiom ext j) = 0 := by
  unfold extAxiom liftExtPoly
  rw [map_sub, eval_X, eval_rename]
  have hj_eval : evalExt ext b (Sum.inr j) =
      eval (Sum.elim b (evalExtAux ext b j.val j.isLt.le)) (ext j) := by
    have h1 := evalExtAux_of_lt ext b (Nat.succ_le_of_lt j.isLt) le_rfl ⟨j.val, Nat.lt_succ_self _⟩
    simp only [evalExt, Sum.elim_inr]
    change evalExtAux ext b m le_rfl (Fin.castLE (Nat.succ_le_of_lt j.isLt)
      ⟨j.val, Nat.lt_succ_self _⟩) = _
    rw [h1]
    simp [evalExtAux]
  rw [hj_eval, sub_eq_zero]
  congr 2
  funext v
  cases v with
  | inl i => rfl
  | inr k =>
    simp only [Function.comp_apply, Sum.map_inr, evalExt, Sum.elim_inr]
    exact (evalExtAux_of_lt ext b j.isLt.le le_rfl k).symm

/-- **Soundness of `Ext-PC√` (Remark 2.7).** Over an integral domain `R`, if `Γ` has an
`Ext-PC√` refutation then `Γ` has no common zero in `R^n`. -/
theorem IsExtPCRefutation.not_exists_common_zero {n m : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    {w : Bool} {Γ : List (MvPolynomial (Fin n) R)} {ext : ExtSystem n m R}
    {ls : List (MvPolynomial (Fin n ⊕ Fin m) R)}
    (h : IsExtPCRefutation w Γ ext ls) (b : Fin n → R) :
    ∃ f ∈ Γ, eval b f ≠ 0 := by
  rcases h with ⟨hderiv, M, hM, hhead⟩
  have hmem : C M ∈ ls := List.mem_of_head? hhead
  obtain ⟨g, hg, hne⟩ := hderiv.exists_eval_ne_zero hM hmem (evalExt ext b)
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_map.mp hg with ⟨f, hf, rfl⟩
    refine ⟨f, hf, ?_⟩
    simpa [eval_rename, Function.comp_def] using hne
  · rcases mem_extAxioms.mp hg with ⟨j, rfl⟩
    exact absurd (evalExt_extAxiom ext b j) hne

/-! ### Binary Value Principle `BVP_n` (Definition 3.1) -/

/-- The Binary Value Principle polynomial `1 + x_0 + 2 x_1 + ... + 2^{n-1} x_{n-1}`
(Definition 3.1). -/
noncomputable def bvpPoly (n : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Fin n) R :=
  1 + ∑ i : Fin n, C ((2 : R) ^ i.val) * X i

theorem eval_bvpPoly {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    eval x (bvpPoly n R) = 1 + ∑ i : Fin n, (2 : R) ^ i.val * x i := by
  simp [bvpPoly]

theorem bvpPoly_map_intCast (n : ℕ) :
    (bvpPoly n ℤ).map (Int.castRingHom ℚ) = bvpPoly n ℚ := by
  simp only [bvpPoly, map_add, map_one, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
    Int.coe_castRingHom, Int.cast_pow, Int.cast_ofNat]

/-- `bvpPoly` agrees up to sign with `Cslib.Logic.PL.Algebraic.subsetSumPoly` over a field. -/
theorem bvpPoly_eq_neg_subsetSumPoly (n : ℕ) (F : Type*) [Field F] :
    bvpPoly n F =
      -Cslib.Logic.PL.Algebraic.subsetSumPoly (fun i : Fin n => (2 : F) ^ i.val) (-1) := by
  simp [bvpPoly, Cslib.Logic.PL.Algebraic.subsetSumPoly]
  ring

/-- The Binary Value Principle polynomial system `BVP_n`:
`{1 + ∑ 2^i x_i = 0, x_0^2 - x_0 = 0, ..., x_{n-1}^2 - x_{n-1} = 0}` (Definition 3.1). -/
noncomputable def bvpSystem (n : ℕ) (R : Type*) [CommRing R] : List (MvPolynomial (Fin n) R) :=
  bvpPoly n R :: Cslib.Logic.PL.Algebraic.boolAxioms (Fin n) R

theorem mem_bvpSystem_iff {n : ℕ} {R : Type*} [CommRing R] {p : MvPolynomial (Fin n) R} :
    p ∈ bvpSystem n R ↔
      p = bvpPoly n R ∨ ∃ i : Fin n, Cslib.Logic.PL.Algebraic.boolAxiom i = p := by
  simp [bvpSystem, Cslib.Logic.PL.Algebraic.mem_boolAxioms]

theorem bvpSystem_map_intCast (n : ℕ) :
    (bvpSystem n ℤ).map (MvPolynomial.map (Int.castRingHom ℚ)) = bvpSystem n ℚ := by
  simp only [bvpSystem, List.map_cons, bvpPoly_map_intCast]
  congr 1
  simp only [Cslib.Logic.PL.Algebraic.boolAxioms, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp [Cslib.Logic.PL.Algebraic.boolAxiom]

/-- `BVP_n` has no Boolean solution over `ℤ` (and hence none over `ℚ`). -/
theorem bvpSystem_no_bool_solution_int (n : ℕ) (x : Fin n → Bool) :
    ¬ Cslib.Logic.PL.Algebraic.IsBoolSolution [bvpPoly n ℤ] x := by
  intro h
  have h0 := h (bvpPoly n ℤ) (List.mem_singleton_self _)
  simp only [bvpPoly, map_add, map_one, map_sum, map_mul, eval_C, eval_X] at h0
  have hnonneg : 0 ≤ ∑ i : Fin n, (2 : ℤ) ^ i.val * Cslib.BitString.bitPoint x i := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hpow : (0 : ℤ) ≤ (2 : ℤ) ^ i.val := by positivity
    cases hxi : x i <;> simp [Cslib.BitString.bitPoint, Cslib.BitString.bitVal, hxi, hpow]
  omega

/-- `BVP_n` has no common zero over `ℤ` (every Boolean point evaluates `bvpPoly` to `≥ 1`). -/
theorem bvpSystem_unsat_int (n : ℕ) (x : Fin n → ℤ) :
    ∃ f ∈ bvpSystem n ℤ, eval x f ≠ 0 := by
  by_cases hbool : ∀ i : Fin n, x i = 0 ∨ x i = 1
  · refine ⟨bvpPoly n ℤ, List.mem_cons_self, ?_⟩
    simp only [bvpPoly, map_add, map_one, map_sum, map_mul, eval_C, eval_X]
    have hnonneg : 0 ≤ ∑ i : Fin n, (2 : ℤ) ^ i.val * x i := by
      refine Finset.sum_nonneg fun i _ => ?_
      have hpow : (0 : ℤ) ≤ (2 : ℤ) ^ i.val := by positivity
      rcases hbool i with hi | hi <;> simp [hi, hpow]
    omega
  · push Not at hbool
    obtain ⟨i, hi0, hi1⟩ := hbool
    refine ⟨Cslib.Logic.PL.Algebraic.boolAxiom i,
      List.mem_cons_of_mem _ (Cslib.Logic.PL.Algebraic.boolAxiom_mem_boolAxioms i), ?_⟩
    simp only [Cslib.Logic.PL.Algebraic.boolAxiom, map_sub, map_pow, eval_X]
    intro hsq
    have hfac : x i * (x i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact hi0 h0
    · exact hi1 (sub_eq_zero.mp h1)

/-! ### Res-Lin proof system (Definitions 4.1–4.6) -/

/-- A linear equation `a₁ x₁ + ... + aₙ xₙ = a₀` over `R` in `n` variables (Definitions 4.1–4.2). -/
@[ext]
structure LinearEq (n : ℕ) (R : Type*) where
  /-- Coefficients `(a₁, ..., aₙ)`. -/
  coeffs : Fin n → R
  /-- Right-hand side constant `a₀`. -/
  rhs : R

/-- Inner product polynomial `⟨a, x⟩ = ∑ i, aᵢ xᵢ` (Definition 4.1). -/
noncomputable def innerProdPoly {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) :
    MvPolynomial (Fin n) R :=
  ∑ i : Fin n, C (a i) * X i

/-- The affine polynomial `⟨a, x⟩ - a₀` corresponding to a linear equation (Definition 4.6). -/
noncomputable def LinearEq.toPoly {n : ℕ} {R : Type*} [CommRing R] (L : LinearEq n R) :
    MvPolynomial (Fin n) R :=
  innerProdPoly L.coeffs - C L.rhs

/-- Convert a linear equation into its `ΣΠΣ` affine form `⟨a, x⟩ - a₀`. -/
def LinearEq.toAffineForm {n : ℕ} {R : Type*} [Neg R] (L : LinearEq n R) : AffineForm n R where
  const := -L.rhs
  coeffs := L.coeffs

theorem LinearEq.toAffineForm_toPoly {n : ℕ} {R : Type*} [CommRing R] (L : LinearEq n R) :
    L.toAffineForm.toPoly = L.toPoly := by
  simp [LinearEq.toAffineForm, AffineForm.toPoly, LinearEq.toPoly, innerProdPoly, sub_eq_add_neg,
    add_comm]

/-- Whether an assignment `x : Fin n → R` satisfies a linear equation `⟨a, x⟩ = a₀`. -/
def LinearEq.Satisfies {n : ℕ} {R : Type*} [CommRing R] (L : LinearEq n R) (x : Fin n → R) :
    Prop :=
  ∑ i : Fin n, L.coeffs i * x i = L.rhs

theorem LinearEq.satisfies_iff_eval_toPoly {n : ℕ} {R : Type*} [CommRing R]
    (L : LinearEq n R) (x : Fin n → R) :
    L.Satisfies x ↔ eval x L.toPoly = 0 := by
  simp [LinearEq.Satisfies, LinearEq.toPoly, innerProdPoly, sub_eq_zero]

/-- Linear combination `α L₁ + β L₂` of two linear equations (Definition 4.4). -/
def LinearEq.linComb {n : ℕ} {R : Type*} [CommRing R] (α β : R)
    (L₁ L₂ : LinearEq n R) : LinearEq n R where
  coeffs := fun i => α * L₁.coeffs i + β * L₂.coeffs i
  rhs := α * L₁.rhs + β * L₂.rhs

theorem LinearEq.toPoly_linComb {n : ℕ} {R : Type*} [CommRing R] (α β : R)
    (L₁ L₂ : LinearEq n R) :
    (L₁.linComb α β L₂).toPoly = C α * L₁.toPoly + C β * L₂.toPoly := by
  simp only [LinearEq.linComb, LinearEq.toPoly, innerProdPoly, map_add, map_mul, add_mul,
    Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, C α * C (L₁.coeffs i) * X i =
      C α * ∑ i : Fin n, C (L₁.coeffs i) * X i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i : Fin n, C β * C (L₂.coeffs i) * X i =
      C β * ∑ i : Fin n, C (L₂.coeffs i) * X i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]
  ring

/-- The linear equation `x_h = c`. -/
def LinearEq.varEq {n : ℕ} {R : Type*} [CommRing R] (h : Fin n) (c : R) : LinearEq n R where
  coeffs := fun i => if i = h then 1 else 0
  rhs := c

theorem LinearEq.toPoly_varEq {n : ℕ} {R : Type*} [CommRing R] (h : Fin n) (c : R) :
    (LinearEq.varEq h c).toPoly = X h - C c := by
  simp [LinearEq.varEq, LinearEq.toPoly, innerProdPoly]

/-- Cast an integer linear equation to a rational linear equation. -/
def LinearEq.toRat {n : ℕ} (L : LinearEq n ℤ) : LinearEq n ℚ where
  coeffs := fun i => (L.coeffs i : ℚ)
  rhs := (L.rhs : ℚ)

/-- A disjunction of linear equations (Definition 4.2). -/
abbrev LinearDisj (n : ℕ) (R : Type*) := List (LinearEq n R)

/-- Semantics of a disjunction of linear equations: satisfied iff at least one equation holds
(Definition 4.2). -/
def LinearDisj.Satisfies {n : ℕ} {R : Type*} [CommRing R]
    (D : LinearDisj n R) (x : Fin n → R) : Prop :=
  ∃ L ∈ D, L.Satisfies x

theorem LinearDisj.satisfies_iff {n : ℕ} {R : Type*} [CommRing R]
    (D : LinearDisj n R) (x : Fin n → R) :
    D.Satisfies x ↔ ∃ L ∈ D, L.Satisfies x := by rfl

theorem LinearDisj.not_satisfies_nil {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    ¬ LinearDisj.Satisfies ([] : LinearDisj n R) x := by
  simp [LinearDisj.Satisfies]

/-- The Boolean axiom `(x_h = 0) ∨ (x_h = 1)` in Res-Lin (Definition 4.4). -/
def resLinBoolAxiom {n : ℕ} {R : Type*} [CommRing R] (h : Fin n) : LinearDisj n R :=
  [LinearEq.varEq h 0, LinearEq.varEq h 1]

/-- Binary size of an integer linear equation (Definition 4.3). -/
def LinearEq.intBinSize {n : ℕ} (L : LinearEq n ℤ) : ℕ :=
  Papers.toc_v022a004.intBinSize L.rhs +
    ∑ i : Fin n, Papers.toc_v022a004.intBinSize (L.coeffs i)

/-- Unary size of an integer linear equation (Definition 4.3). -/
def LinearEq.intUnarySize {n : ℕ} (L : LinearEq n ℤ) : ℕ :=
  Papers.toc_v022a004.intUnarySize L.rhs +
    ∑ i : Fin n, Papers.toc_v022a004.intUnarySize (L.coeffs i)

/-- Binary size of a rational linear equation (Definition 4.3). -/
def LinearEq.ratSize {n : ℕ} (L : LinearEq n ℚ) : ℕ :=
  Papers.toc_v022a004.ratSize L.rhs +
    ∑ i : Fin n, Papers.toc_v022a004.ratSize (L.coeffs i)

theorem LinearEq.n_add_one_le_intBinSize {n : ℕ} (L : LinearEq n ℤ) : n + 1 ≤ L.intBinSize := by
  unfold LinearEq.intBinSize
  have h1 := one_le_intBinSize L.rhs
  have h2 : n ≤ ∑ i : Fin n, Papers.toc_v022a004.intBinSize (L.coeffs i) := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, Papers.toc_v022a004.intBinSize (L.coeffs i) :=
          Finset.sum_le_sum fun i _ => one_le_intBinSize _
  omega

theorem LinearEq.n_add_one_le_intUnarySize {n : ℕ} (L : LinearEq n ℤ) :
    n + 1 ≤ L.intUnarySize := by
  unfold LinearEq.intUnarySize
  have h1 := one_le_intUnarySize L.rhs
  have h2 : n ≤ ∑ i : Fin n, Papers.toc_v022a004.intUnarySize (L.coeffs i) := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, Papers.toc_v022a004.intUnarySize (L.coeffs i) :=
          Finset.sum_le_sum fun i _ => one_le_intUnarySize _
  omega

theorem LinearEq.n_add_one_le_ratSize {n : ℕ} (L : LinearEq n ℚ) : n + 1 ≤ L.ratSize := by
  unfold LinearEq.ratSize
  have h1 := one_le_ratSize L.rhs
  have h2 : n ≤ ∑ i : Fin n, Papers.toc_v022a004.ratSize (L.coeffs i) := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, Papers.toc_v022a004.ratSize (L.coeffs i) :=
          Finset.sum_le_sum fun i _ => one_le_ratSize _
  omega

theorem LinearEq.ratSize_toRat {n : ℕ} (L : LinearEq n ℤ) :
    L.toRat.ratSize = L.intBinSize + (n + 1) := by
  simp only [LinearEq.ratSize, LinearEq.toRat, LinearEq.intBinSize, ratSize_intCast,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]
  omega

theorem LinearEq.intBinSize_le_intUnarySize {n : ℕ} (L : LinearEq n ℤ) :
    L.intBinSize ≤ L.intUnarySize := by
  unfold LinearEq.intBinSize LinearEq.intUnarySize
  exact Nat.add_le_add (Papers.toc_v022a004.intBinSize_le_intUnarySize _)
    (Finset.sum_le_sum fun i _ => Papers.toc_v022a004.intBinSize_le_intUnarySize _)

/-- Binary size of an integer linear disjunction (Definition 4.3). -/
def LinearDisj.intBinSize {n : ℕ} (D : LinearDisj n ℤ) : ℕ :=
  (D.map LinearEq.intBinSize).sum

/-- Unary size of an integer linear disjunction (Definition 4.3). -/
def LinearDisj.intUnarySize {n : ℕ} (D : LinearDisj n ℤ) : ℕ :=
  (D.map LinearEq.intUnarySize).sum

/-- Binary size of a rational linear disjunction (Definition 4.3). -/
def LinearDisj.ratSize {n : ℕ} (D : LinearDisj n ℚ) : ℕ :=
  (D.map LinearEq.ratSize).sum

/-- Total binary size of an integer `Res-Lin` proof (Definition 4.4). -/
def resLinIntBinSize {n : ℕ} (π : List (LinearDisj n ℤ)) : ℕ :=
  (π.map LinearDisj.intBinSize).sum

/-- Total unary size of an integer Unary `Res-Lin` proof (Definition 4.4). -/
def resLinIntUnarySize {n : ℕ} (π : List (LinearDisj n ℤ)) : ℕ :=
  (π.map LinearDisj.intUnarySize).sum

/-- Total binary size of a rational `Res-Lin` proof (Definition 4.4). -/
def resLinRatSize {n : ℕ} (π : List (LinearDisj n ℚ)) : ℕ :=
  (π.map LinearDisj.ratSize).sum

/-- A `Res-Lin_R` derivation from initial disjunctions `K`, stored last line first
(Definition 4.4). Order insensitivity is captured by the `perm` rule. -/
inductive IsResLinProof {n : ℕ} {R : Type*} [CommRing R]
    (K : List (LinearDisj n R)) : List (LinearDisj n R) → Prop
  /-- Empty derivation. -/
  | nil : IsResLinProof K []
  /-- Initial axiom `D ∈ K`. -/
  | mem {π D} (h : IsResLinProof K π) (hD : D ∈ K) :
      IsResLinProof K (D :: π)
  /-- Boolean axiom `(x_h = 0) ∨ (x_h = 1)`. -/
  | boolAxiom {π} (h : IsResLinProof K π) (i : Fin n) :
      IsResLinProof K (resLinBoolAxiom i :: π)
  /-- Permutation of equations within a disjunction (order insensitivity). -/
  | perm {π D D'} (h : IsResLinProof K π) (hD : D ∈ π) (hp : D.Perm D') :
      IsResLinProof K (D' :: π)
  /-- Resolution: from `L₁ :: A` and `L₂ :: B` derive `(α L₁ + β L₂) :: (A ++ B)`. -/
  | resolution {π A B L₁ L₂} (α β : R) (h : IsResLinProof K π)
      (h1 : (L₁ :: A) ∈ π) (h2 : (L₂ :: B) ∈ π) :
      IsResLinProof K ((L₁.linComb α β L₂ :: (A ++ B)) :: π)
  /-- Weakening: from `A` derive `L :: A`. -/
  | weakening {π A} (L : LinearEq n R) (h : IsResLinProof K π) (hA : A ∈ π) :
      IsResLinProof K ((L :: A) :: π)
  /-- Simplification: from `(0 = k) :: A` with `k ≠ 0` derive `A`. -/
  | simplification {π A L} (h : IsResLinProof K π) (hLA : (L :: A) ∈ π)
      (hzero : L.coeffs = 0) (hrhs : L.rhs ≠ 0) :
      IsResLinProof K (A :: π)
  /-- Idempotency: from `L :: L :: A` derive `L :: A`. -/
  | idempotency {π A L} (h : IsResLinProof K π) (hLLA : (L :: L :: A) ∈ π) :
      IsResLinProof K ((L :: A) :: π)

/-- Soundness of `Res-Lin` over any commutative ring with Boolean assignments. -/
theorem IsResLinProof.satisfies {n : ℕ} {R : Type*} [CommRing R]
    {K π : List (LinearDisj n R)} (h : IsResLinProof K π)
    {x : Fin n → R} (hbool : ∀ i, x i = 0 ∨ x i = 1)
    (hK : ∀ D ∈ K, D.Satisfies x) : ∀ D ∈ π, D.Satisfies x := by
  induction h with
  | nil => simp
  | mem _ hD ih => exact List.forall_mem_cons.mpr ⟨hK _ hD, ih⟩
  | boolAxiom _ i ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    rcases hbool i with hi | hi
    · exact ⟨LinearEq.varEq i 0, List.mem_cons_self,
        by simp [LinearEq.Satisfies, LinearEq.varEq, hi]⟩
    · exact ⟨LinearEq.varEq i 1, List.mem_cons_of_mem _ List.mem_cons_self,
        by simp [LinearEq.Satisfies, LinearEq.varEq, hi]⟩
  | perm _ hD hp ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    obtain ⟨L, hL, hsat⟩ := ih _ hD
    exact ⟨L, hp.mem_iff.mp hL, hsat⟩
  | @resolution π A B L₁ L₂ α β _ h1 h2 ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    obtain ⟨M₁, hM₁, hs₁⟩ := ih _ h1
    obtain ⟨M₂, hM₂, hs₂⟩ := ih _ h2
    rcases List.mem_cons.mp hM₁ with rfl | hM₁
    · rcases List.mem_cons.mp hM₂ with rfl | hM₂
      · refine ⟨LinearEq.linComb α β M₁ M₂, List.mem_cons_self, ?_⟩
        simp only [LinearEq.Satisfies, LinearEq.linComb] at hs₁ hs₂ ⊢
        calc ∑ i : Fin n, (α * M₁.coeffs i + β * M₂.coeffs i) * x i
            = α * (∑ i : Fin n, M₁.coeffs i * x i) + β * (∑ i : Fin n, M₂.coeffs i * x i) := by
                simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
          _ = α * M₁.rhs + β * M₂.rhs := by rw [hs₁, hs₂]
      · exact ⟨M₂, List.mem_cons_of_mem _ (List.mem_append_right _ hM₂), hs₂⟩
    · exact ⟨M₁, List.mem_cons_of_mem _ (List.mem_append_left _ hM₁), hs₁⟩
  | weakening L _ hA ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    obtain ⟨M, hM, hs⟩ := ih _ hA
    exact ⟨M, List.mem_cons_of_mem _ hM, hs⟩
  | @simplification _ _ L _ hLA hzero hrhs ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    obtain ⟨M, hM, hs⟩ := ih _ hLA
    rcases List.mem_cons.mp hM with rfl | hM
    · simp only [LinearEq.Satisfies, hzero, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hs
      exact absurd hs.symm hrhs
    · exact ⟨M, hM, hs⟩
  | idempotency _ hLLA ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    obtain ⟨M, hM, hs⟩ := ih _ hLLA
    rcases List.mem_cons.mp hM with rfl | hM
    · exact ⟨M, List.mem_cons_self, hs⟩
    · exact ⟨M, hM, hs⟩

/-- A `Res-Lin` refutation is a derivation ending with the empty disjunction `[]`
(Definition 4.4). -/
def IsResLinRefutation {n : ℕ} {R : Type*} [CommRing R]
    (K π : List (LinearDisj n R)) : Prop :=
  IsResLinProof K π ∧ π.head? = some []

theorem isResLinRefutation_iff {n : ℕ} {R : Type*} [CommRing R]
    {K π : List (LinearDisj n R)} :
    IsResLinRefutation K π ↔ IsResLinProof K π ∧ π.head? = some [] := by rfl

theorem LinearEq.ratSize_eq {n : ℕ} (L : LinearEq n ℚ) :
    L.ratSize = Papers.toc_v022a004.ratSize L.rhs +
      ∑ i : Fin n, Papers.toc_v022a004.ratSize (L.coeffs i) := by rfl

theorem LinearEq.intUnarySize_eq {n : ℕ} (L : LinearEq n ℤ) :
    L.intUnarySize = Papers.toc_v022a004.intUnarySize L.rhs +
      ∑ i : Fin n, Papers.toc_v022a004.intUnarySize (L.coeffs i) := by rfl

@[simp] theorem LinearEq.linComb_coeffs {n : ℕ} {R : Type*} [CommRing R] (α β : R)
    (L₁ L₂ : LinearEq n R) (i : Fin n) :
    (LinearEq.linComb α β L₁ L₂).coeffs i = α * L₁.coeffs i + β * L₂.coeffs i := by rfl

@[simp] theorem LinearEq.linComb_rhs {n : ℕ} {R : Type*} [CommRing R] (α β : R)
    (L₁ L₂ : LinearEq n R) :
    (LinearEq.linComb α β L₁ L₂).rhs = α * L₁.rhs + β * L₂.rhs := by rfl

theorem IsSigmaPiSigmaPCDerivation_iff {n m : ℕ} {R : Type*} [CommRing R] {w : Bool}
    {Γ : List (MvPolynomial (Fin n) R)} {forms : Fin m → AffineForm n R}
    {ls : List (MvPolynomial (Fin n ⊕ Fin m) R)} :
    IsSigmaPiSigmaPCDerivation w Γ forms ls ↔
      IsExtPCDerivation w Γ (sigmaPiSigmaExt forms) ls := by rfl

theorem IsSigmaPiSigmaPCRefutation_iff {n m : ℕ} {R : Type*} [CommRing R] {w : Bool}
    {Γ : List (MvPolynomial (Fin n) R)} {forms : Fin m → AffineForm n R}
    {ls : List (MvPolynomial (Fin n ⊕ Fin m) R)} :
    IsSigmaPiSigmaPCRefutation w Γ forms ls ↔
      IsExtPCRefutation w Γ (sigmaPiSigmaExt forms) ls := by rfl

theorem extAxiom_sigmaPiSigmaExt {n m : ℕ} {R : Type*} [CommRing R]
    (forms : Fin m → AffineForm n R) (j : Fin m) :
    extAxiom (sigmaPiSigmaExt forms) j = X (Sum.inr j) - rename Sum.inl (forms j).toPoly := by
  simp [extAxiom, liftExtPoly, sigmaPiSigmaExt, MvPolynomial.rename_rename, Function.comp_def]

/-- Lift a `Res-Lin_ℤ` proof to a `Res-Lin_ℚ` proof by casting every coefficient to `ℚ`. -/
def LinearDisj.toRat {n : ℕ} (D : LinearDisj n ℤ) : LinearDisj n ℚ :=
  D.map LinearEq.toRat

theorem IsResLinProof.toRat {n : ℕ} {K π : List (LinearDisj n ℤ)}
    (h : IsResLinProof K π) :
    IsResLinProof (K.map LinearDisj.toRat) (π.map LinearDisj.toRat) := by
  induction h with
  | nil => exact .nil
  | mem _ hD ih => exact ih.mem (List.mem_map_of_mem hD)
  | boolAxiom _ i ih =>
    have hba : (resLinBoolAxiom (R := ℤ) i).toRat = resLinBoolAxiom (R := ℚ) i := by
      simp only [LinearDisj.toRat, resLinBoolAxiom, List.map_cons, List.map_nil]
      congr 1 <;> ext j <;> simp [LinearEq.toRat, LinearEq.varEq]
    simpa [List.map_cons, hba] using ih.boolAxiom i
  | perm _ hD hp ih =>
    exact ih.perm (List.mem_map_of_mem hD) (hp.map LinearEq.toRat)
  | @resolution π A B L₁ L₂ α β _ h1 h2 ih =>
    have hcomb : (LinearEq.linComb α β L₁ L₂).toRat =
        LinearEq.linComb (α : ℚ) (β : ℚ) L₁.toRat L₂.toRat := by
      ext j <;> simp [LinearEq.toRat, LinearEq.linComb]
    simpa [List.map_cons, LinearDisj.toRat, List.map_append, hcomb] using
      ih.resolution (α : ℚ) (β : ℚ) (List.mem_map_of_mem h1) (List.mem_map_of_mem h2)
  | weakening L _ hA ih =>
    simpa [List.map_cons, LinearDisj.toRat] using ih.weakening L.toRat (List.mem_map_of_mem hA)
  | @simplification _ _ L _ hLA hzero hrhs ih =>
    have hz : L.toRat.coeffs = 0 := by ext j; simp [LinearEq.toRat, hzero]
    have hr : L.toRat.rhs ≠ 0 := by simpa [LinearEq.toRat] using hrhs
    simpa [List.map_cons, LinearDisj.toRat] using
      ih.simplification (List.mem_map_of_mem hLA) hz hr
  | idempotency _ hLLA ih =>
    simpa [List.map_cons, LinearDisj.toRat] using ih.idempotency (List.mem_map_of_mem hLLA)

/-- The Binary Value Principle equation `1 + x_0 + 2 x_1 + ... + 2^{n-1} x_{n-1} = 0` as a
`LinearEq` (`∑ 2^i x_i = -1`). -/
def bvpLinearEq (n : ℕ) (R : Type*) [CommRing R] : LinearEq n R where
  coeffs := fun i => (2 : R) ^ i.val
  rhs := -1

theorem bvpLinearEq_toPoly (n : ℕ) (R : Type*) [CommRing R] :
    (bvpLinearEq n R).toPoly = bvpPoly n R := by
  simp [bvpLinearEq, LinearEq.toPoly, innerProdPoly, bvpPoly, add_comm]

theorem bvpLinearEq_toRat (n : ℕ) : (bvpLinearEq n ℤ).toRat = bvpLinearEq n ℚ := by
  ext i <;> simp [bvpLinearEq, LinearEq.toRat]

/-- The `BVP_n` initial system in `Res-Lin`: the single unit disjunction `[bvpLinearEq n R]`. -/
def bvpResLin (n : ℕ) (R : Type*) [CommRing R] : List (LinearDisj n R) :=
  [[bvpLinearEq n R]]

/-- Given an index function `idx : LinearEq n R → Fin m` assigning an extension variable to each
affine form, translate a disjunction `D` into the monomial product `∏ L ∈ D, y_{idx L}`
(with `1` for the empty disjunction, Definition 4.6). -/
noncomputable def clauseProd {n m : ℕ} {R : Type*} [CommRing R]
    (idx : LinearEq n R → Fin m) (D : LinearDisj n R) : MvPolynomial (Fin n ⊕ Fin m) R :=
  (D.map fun L => X (Sum.inr (idx L))).prod

@[simp] theorem clauseProd_nil {n m : ℕ} {R : Type*} [CommRing R]
    (idx : LinearEq n R → Fin m) : clauseProd idx ([] : LinearDisj n R) = 1 := by
  simp [clauseProd]

@[simp] theorem clauseProd_cons {n m : ℕ} {R : Type*} [CommRing R]
    (idx : LinearEq n R → Fin m) (L : LinearEq n R) (D : LinearDisj n R) :
    clauseProd idx (L :: D) = X (Sum.inr (idx L)) * clauseProd idx D := by
  simp [clauseProd]

@[simp] theorem clauseProd_append {n m : ℕ} {R : Type*} [CommRing R]
    (idx : LinearEq n R → Fin m) (A B : LinearDisj n R) :
    clauseProd idx (A ++ B) = clauseProd idx A * clauseProd idx B := by
  simp [clauseProd]

theorem clauseProd_perm {n m : ℕ} {R : Type*} [CommRing R]
    (idx : LinearEq n R → Fin m) {A B : LinearDisj n R} (hp : A.Perm B) :
    clauseProd idx A = clauseProd idx B :=
  (hp.map _).prod_eq

@[simp] theorem LinearDisj.ratSize_nil {n : ℕ} :
    LinearDisj.ratSize ([] : LinearDisj n ℚ) = 0 := by simp [LinearDisj.ratSize]

@[simp] theorem LinearDisj.ratSize_cons {n : ℕ} (L : LinearEq n ℚ) (D : LinearDisj n ℚ) :
    LinearDisj.ratSize (L :: D) = L.ratSize + D.ratSize := by simp [LinearDisj.ratSize]

@[simp] theorem LinearDisj.ratSize_append {n : ℕ} (A B : LinearDisj n ℚ) :
    LinearDisj.ratSize (A ++ B) = A.ratSize + B.ratSize := by simp [LinearDisj.ratSize]

@[simp] theorem LinearDisj.intBinSize_nil {n : ℕ} :
    LinearDisj.intBinSize ([] : LinearDisj n ℤ) = 0 := by simp [LinearDisj.intBinSize]

@[simp] theorem LinearDisj.intBinSize_cons {n : ℕ} (L : LinearEq n ℤ) (D : LinearDisj n ℤ) :
    LinearDisj.intBinSize (L :: D) = L.intBinSize + D.intBinSize := by
  simp [LinearDisj.intBinSize]

@[simp] theorem LinearDisj.intUnarySize_nil {n : ℕ} :
    LinearDisj.intUnarySize ([] : LinearDisj n ℤ) = 0 := by simp [LinearDisj.intUnarySize]

@[simp] theorem LinearDisj.intUnarySize_cons {n : ℕ} (L : LinearEq n ℤ) (D : LinearDisj n ℤ) :
    LinearDisj.intUnarySize (L :: D) = L.intUnarySize + D.intUnarySize := by
  simp [LinearDisj.intUnarySize]

@[simp] theorem resLinRatSize_nil {n : ℕ} :
    resLinRatSize ([] : List (LinearDisj n ℚ)) = 0 := by simp [resLinRatSize]

@[simp] theorem resLinRatSize_cons {n : ℕ} (D : LinearDisj n ℚ) (π : List (LinearDisj n ℚ)) :
    resLinRatSize (D :: π) = D.ratSize + resLinRatSize π := by simp [resLinRatSize]

@[simp] theorem resLinIntBinSize_nil {n : ℕ} :
    resLinIntBinSize ([] : List (LinearDisj n ℤ)) = 0 := by simp [resLinIntBinSize]

@[simp] theorem resLinIntBinSize_cons {n : ℕ} (D : LinearDisj n ℤ) (π : List (LinearDisj n ℤ)) :
    resLinIntBinSize (D :: π) = D.intBinSize + resLinIntBinSize π := by simp [resLinIntBinSize]

@[simp] theorem resLinIntUnarySize_nil {n : ℕ} :
    resLinIntUnarySize ([] : List (LinearDisj n ℤ)) = 0 := by simp [resLinIntUnarySize]

@[simp] theorem resLinIntUnarySize_cons {n : ℕ} (D : LinearDisj n ℤ) (π : List (LinearDisj n ℤ)) :
    resLinIntUnarySize (D :: π) = D.intUnarySize + resLinIntUnarySize π := by
  simp [resLinIntUnarySize]

theorem LinearDisj.length_le_ratSize {n : ℕ} (D : LinearDisj n ℚ) : D.length ≤ D.ratSize := by
  induction D with
  | nil => simp
  | cons L D ih =>
    simp only [List.length_cons, LinearDisj.ratSize_cons]
    have := L.n_add_one_le_ratSize
    omega

theorem LinearDisj.length_le_intUnarySize {n : ℕ} (D : LinearDisj n ℤ) :
    D.length ≤ D.intUnarySize := by
  induction D with
  | nil => simp
  | cons L D ih =>
    simp only [List.length_cons, LinearDisj.intUnarySize_cons]
    have := L.n_add_one_le_intUnarySize
    omega

theorem LinearEq.ratSize_le_disj {n : ℕ} {L : LinearEq n ℚ} {D : LinearDisj n ℚ} (h : L ∈ D) :
    L.ratSize ≤ D.ratSize := by
  induction D with
  | nil => simp at h
  | cons L' D ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [LinearDisj.ratSize_cons]; omega
    · simp only [LinearDisj.ratSize_cons]; have := ih h; omega

theorem LinearDisj.ratSize_le_resLin {n : ℕ} {D : LinearDisj n ℚ} {π : List (LinearDisj n ℚ)}
    (h : D ∈ π) : D.ratSize ≤ resLinRatSize π := by
  induction π with
  | nil => simp at h
  | cons D' π ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [resLinRatSize_cons]; omega
    · simp only [resLinRatSize_cons]; have := ih h; omega

theorem LinearEq.intUnarySize_le_disj {n : ℕ} {L : LinearEq n ℤ} {D : LinearDisj n ℤ}
    (h : L ∈ D) : L.intUnarySize ≤ D.intUnarySize := by
  induction D with
  | nil => simp at h
  | cons L' D ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [LinearDisj.intUnarySize_cons]; omega
    · simp only [LinearDisj.intUnarySize_cons]; have := ih h; omega

theorem LinearDisj.intUnarySize_le_resLin {n : ℕ} {D : LinearDisj n ℤ}
    {π : List (LinearDisj n ℤ)} (h : D ∈ π) : D.intUnarySize ≤ resLinIntUnarySize π := by
  induction π with
  | nil => simp at h
  | cons D' π ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [resLinIntUnarySize_cons]; omega
    · simp only [resLinIntUnarySize_cons]; have := ih h; omega

@[simp] theorem LinearDisj.toRat_nil {n : ℕ} :
    LinearDisj.toRat ([] : LinearDisj n ℤ) = [] := by simp [LinearDisj.toRat]

@[simp] theorem LinearDisj.toRat_cons {n : ℕ} (L : LinearEq n ℤ) (D : LinearDisj n ℤ) :
    LinearDisj.toRat (L :: D) = L.toRat :: LinearDisj.toRat D := by simp [LinearDisj.toRat]

theorem LinearDisj.toRat_eq_map {n : ℕ} (D : LinearDisj n ℤ) :
    LinearDisj.toRat D = D.map LinearEq.toRat := by rfl

theorem resLinRatSize_map_toRat_le {n : ℕ} (π : List (LinearDisj n ℤ)) :
    resLinRatSize (π.map LinearDisj.toRat) ≤ 2 * resLinIntBinSize π := by
  induction π with
  | nil => simp
  | cons D π ih =>
    simp only [List.map_cons, resLinRatSize_cons, resLinIntBinSize_cons]
    have hD : LinearDisj.ratSize (LinearDisj.toRat D) ≤ 2 * LinearDisj.intBinSize D := by
      induction D with
      | nil => simp
      | cons L D ihD =>
        simp only [LinearDisj.toRat_cons, LinearDisj.ratSize_cons, LinearDisj.intBinSize_cons]
        have hL := L.ratSize_toRat
        have hLb := L.n_add_one_le_intBinSize
        omega
    omega

theorem LinearEq.toPoly_eq {n : ℕ} {R : Type*} [CommRing R] (L : LinearEq n R) :
    L.toPoly = (∑ i : Fin n, C (L.coeffs i) * X i) - C L.rhs := by rfl

theorem AffineForm.toPoly_eq {n : ℕ} {R : Type*} [CommRing R] (a : AffineForm n R) :
    a.toPoly = C a.const + ∑ i : Fin n, C (a.coeffs i) * X i := by rfl

theorem resLinBoolAxiom_eq {n : ℕ} {R : Type*} [CommRing R] (h : Fin n) :
    resLinBoolAxiom (R := R) h = [LinearEq.varEq h 0, LinearEq.varEq h 1] := by rfl

theorem bvpResLin_eq (n : ℕ) (R : Type*) [CommRing R] :
    bvpResLin n R = [[bvpLinearEq n R]] := by rfl

@[simp] theorem LinearEq.toRat_coeffs {n : ℕ} (L : LinearEq n ℤ) (i : Fin n) :
    L.toRat.coeffs i = (L.coeffs i : ℚ) := by rfl

@[simp] theorem LinearEq.toRat_rhs {n : ℕ} (L : LinearEq n ℤ) :
    L.toRat.rhs = (L.rhs : ℚ) := by rfl

end Papers.toc_v022a004
