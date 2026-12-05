module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Ding, "Several classes of
   permutation pentanomials", arXiv:2606.31262, https://arxiv.org/abs/2606.31262. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.Polynomial.Reverse
public import TauCeti.FieldTheory.RatFunc.Mobius
public import TauCeti.FieldTheory.RatFunc.NumDenom

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.RootsOfUnity

/-!
# Background Results for Permutation Pentanomials over Quadratic Finite Field Extensions

This module formalizes Section 2 and shared definitions from Zhiguo Ding's *"Several classes of
permutation pentanomials"* (`arXiv:2606.31262`), proved under standard Lean axioms:
- `muSet`, `P1Range`, `muP1Set`, `evalP1`: $(q+1)$-st roots of unity and $\mathbb{P}^1(K)$.
- `pentanomialB1`, `pentanomialB2`, `pentanomialB3`, `rootUnityCoeff`, `modEqPM`, `tripleModEqPM`.
- `perm_X_pow_mul_comp_X_pow_sub_one_iff`, `perm_reciprocal_of_modEq`: Zieve & reciprocal lemmas.
- `mobius_perm_muSet`, `mobius_perm_muSet_elem`, `mobius_bijOn_mu_to_P1`,
  `mobius_rho_eta_inverse_and_bijections`, `mobius_rho_eta_bijections_fq2`,
  `conj_X_pow_maps_and_perm_iff`: Möbius bijections on $\mu_{q+1}$ and $\mathbb{P}^1(F_q)$.

## Source correspondence

- `powermapcoeffs1_followup.tex` (`\label{fact}`):
  `\label{old}` (`perm_X_pow_mul_comp_X_pow_sub_one_iff`), Remark 116 (`perm_reciprocal_of_modEq`),
  `\label{deg1mu}` (`mobius_perm_muSet`, `mobius_perm_muSet_elem`), `\label{mu}`
  (`mobius_bijOn_mu_to_P1`), `\label{inverse}` (`mobius_rho_eta_inverse_and_bijections`,
  `mobius_rho_eta_bijections_fq2`), `\label{geo-cyc}` (`conj_X_pow_maps_and_perm_iff`).
-/

public section

namespace Papers.arxiv_2606_31262

open Polynomial

/-! ### 1. Roots of Unity, Projective Line, and Projective Rational Evaluation -/

section ProjectiveAndRoots

/-- The set $\mu_{q+1} = \{x \in L \mid x^{q+1} = 1\}$ of $(q+1)$-st roots of unity in $L$
relative to a base field $F_q$ of cardinality $q = |F_q|$. -/
def muSet (Fq L : Type*) [Monoid L] : Set L := {x : L | x ^ (Nat.card Fq + 1) = 1}

/-- Definitional unfolding of `muSet`. -/
theorem muSet_def (Fq L : Type*) [Monoid L] :
    muSet Fq L = {x : L | x ^ (Nat.card Fq + 1) = 1} := by rfl

/-- Membership in `muSet Fq L` is the condition $x^{|F_q|+1} = 1$. -/
@[simp, grind =]
theorem mem_muSet {Fq L : Type*} [Monoid L] {x : L} :
    x ∈ muSet Fq L ↔ x ^ (Nat.card Fq + 1) = 1 := by rfl

/-- `1` always belongs to `muSet Fq L`. -/
theorem one_mem_muSet (Fq L : Type*) [Monoid L] : (1 : L) ∈ muSet Fq L := by simp

/-- Every element of `muSet Fq L` in a field is nonzero. -/
theorem ne_zero_of_mem_muSet {Fq L : Type*} [Field L] {x : L} (hx : x ∈ muSet Fq L) : x ≠ 0 := by
  rintro rfl; rw [mem_muSet, zero_pow (Nat.succ_ne_zero _)] at hx; exact zero_ne_one hx

/-- In a field, `0` does not belong to `muSet Fq L`. -/
theorem zero_notMem_muSet (Fq L : Type*) [Field L] : (0 : L) ∉ muSet Fq L :=
  fun h ↦ ne_zero_of_mem_muSet h rfl

/-- In a field, $x \in \mu_{q+1}$ implies $x^q = x^{-1}$. -/
theorem pow_natCard_eq_inv_of_mem_muSet {Fq L : Type*} [Field L] {x : L}
    (hx : x ∈ muSet Fq L) : x ^ Nat.card Fq = x⁻¹ :=
  mul_left_cancel₀ (ne_zero_of_mem_muSet hx)
    (by rw [← pow_succ', mul_inv_cancel₀ (ne_zero_of_mem_muSet hx)]; exact hx)

/-- In a field, $x^{-1} \in \mu_{q+1}$ if and only if $x \in \mu_{q+1}$. -/
theorem inv_mem_muSet_iff {Fq L : Type*} [Field L] {x : L} :
    x⁻¹ ∈ muSet Fq L ↔ x ∈ muSet Fq L := by simp only [mem_muSet, inv_pow, inv_eq_one]

/-- Over a finite field $F_q$, $(-1)^{|F_q|+1} = 1$ in any $F_q$-algebra ring. -/
theorem neg_one_pow_natCard_add_one (Fq L : Type*) [Field Fq] [Finite Fq] [Ring L]
    [Algebra Fq L] : (-1 : L) ^ (Nat.card Fq + 1) = 1 := by
  by_cases hchar2 : ringChar Fq = 2
  · have : CharP Fq 2 := ringChar.of_eq hchar2
    rw [show (-1 : L) = 1 by
      simpa only [map_neg, map_one] using congrArg (algebraMap Fq L) (CharTwo.neg_eq (1 : Fq)),
      one_pow]
  · let _ : Fintype Fq := Fintype.ofFinite Fq
    have hodd : Odd (Fintype.card Fq) :=
      Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hchar2)
    exact (by rw [Nat.card_eq_fintype_card]; exact hodd.add_one :
      Even (Nat.card Fq + 1)).neg_one_pow

/-- Over a finite field $F_q$, $-x \in \mu_{q+1}$ if and only if $x \in \mu_{q+1}$. -/
theorem neg_mem_muSet_iff {Fq L : Type*} [Field Fq] [Finite Fq] [Field L] [Algebra Fq L]
    {x : L} : -x ∈ muSet Fq L ↔ x ∈ muSet Fq L := by
  rw [mem_muSet, mem_muSet, neg_eq_neg_one_mul, mul_pow,
    neg_one_pow_natCard_add_one Fq L, one_mul]

/-- `muSet Fq L` is closed under natural powers in a commutative monoid. -/
theorem pow_mem_muSet {Fq L : Type*} [CommMonoid L] {x : L}
    (hx : x ∈ muSet Fq L) (n : ℕ) : x ^ n ∈ muSet Fq L := by
  rw [mem_muSet] at hx ⊢; rw [pow_right_comm, hx, one_pow]

/-- Over a finite field $F_q$, no element with $v^2 \neq 1$ lies in both $F_q$ and $\mu_{q+1}$. -/
theorem not_mem_muSet_of_mem_range {Fq L : Type*} [Field Fq] [Finite Fq] [Field L]
    [Algebra Fq L] {v : L} (hv_range : v ∈ Set.range (algebraMap Fq L)) (hv2 : v ^ 2 ≠ 1) :
    v ∉ muSet Fq L := fun hv_mu ↦ hv2 (by
  have hvq : v ^ Nat.card Fq = v :=
    (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap v).mpr hv_range
  calc v ^ 2 = v ^ Nat.card Fq * v := by rw [hvq, sq]
    _ = 1 := by rw [← pow_succ]; exact hv_mu)

/-- Over a finite field $F_q$, an element $v \in \mu_{q+1}$ with $v^2 \neq 1$ does not lie in
$F_q$. -/
theorem notMem_range_of_mem_muSet {Fq L : Type*} [Field Fq] [Finite Fq] [Field L]
    [Algebra Fq L] {v : L} (hv_mu : v ∈ muSet Fq L) (hv2 : v ^ 2 ≠ 1) :
    v ∉ Set.range (algebraMap Fq L) := fun h ↦ not_mem_muSet_of_mem_range h hv2 hv_mu

/-- The projective line $\mathbb{P}^1(F_q) = F_q \cup \{\infty\}$ embedded inside
$\mathbb{P}^1(L) = \mathrm{Option}\, L$, where `none` represents $\infty$ and `some x` represents
$x \in L$ in the range of `algebraMap Fq L`. -/
def P1Range (Fq L : Type*) [CommSemiring Fq] [Semiring L] [Algebra Fq L] : Set (Option L) :=
  insert none (some '' Set.range (algebraMap Fq L))

/-- Definitional unfolding of `P1Range`. -/
theorem P1Range_def (Fq L : Type*) [CommSemiring Fq] [Semiring L] [Algebra Fq L] :
    P1Range Fq L = insert none (some '' Set.range (algebraMap Fq L)) := by rfl

/-- Membership in `P1Range Fq L`: either $\infty$ (`none`) or `some x` with $x$ in the image of
$F_q$. -/
@[simp, grind =]
theorem mem_P1Range {Fq L : Type*} [CommSemiring Fq] [Semiring L] [Algebra Fq L] (z : Option L) :
    z ∈ P1Range Fq L ↔ z = none ∨ ∃ x : Fq, z = some (algebraMap Fq L x) := by
  simp only [P1Range, Set.mem_insert_iff, Set.mem_image, Set.mem_range]
  exact ⟨by rintro (rfl | ⟨_, ⟨x, rfl⟩, rfl⟩); exacts [Or.inl rfl, Or.inr ⟨x, rfl⟩],
    by rintro (rfl | ⟨x, rfl⟩); exacts [Or.inl rfl, Or.inr ⟨_, ⟨x, rfl⟩, rfl⟩]⟩

/-- $\infty$ (`none`) belongs to `P1Range Fq L`. -/
theorem none_mem_P1Range (Fq L : Type*) [CommSemiring Fq] [Semiring L] [Algebra Fq L] :
    (none : Option L) ∈ P1Range Fq L := by simp

/-- `some y` belongs to `P1Range Fq L` if and only if $y \in \mathrm{range}(\mathrm{algebraMap}\,
F_q\, L)$. -/
theorem some_mem_P1Range_iff {Fq L : Type*} [CommSemiring Fq] [Semiring L] [Algebra Fq L] (y : L) :
    some y ∈ P1Range Fq L ↔ y ∈ Set.range (algebraMap Fq L) := by
  rw [mem_P1Range]; simp [Set.mem_range, eq_comm]

/-- Every `some (algebraMap Fq L x)` belongs to `P1Range Fq L`. -/
theorem some_algebraMap_mem_P1Range {Fq L : Type*} [CommSemiring Fq] [Semiring L] [Algebra Fq L]
    (x : Fq) : some (algebraMap Fq L x) ∈ P1Range Fq L := by simp

/-- The image of $\mu_{q+1} \subseteq L$ inside $\mathbb{P}^1(L) = \mathrm{Option}\, L$ via
`some`. -/
def muP1Set (Fq L : Type*) [Monoid L] : Set (Option L) := some '' muSet Fq L

/-- Definitional unfolding of `muP1Set`. -/
theorem muP1Set_def (Fq L : Type*) [Monoid L] : muP1Set Fq L = some '' muSet Fq L := by rfl

/-- Membership in `muP1Set Fq L`: `z = some x` for some $x \in L$ with $x^{|F_q|+1} = 1$. -/
@[simp, grind =]
theorem mem_muP1Set {Fq L : Type*} [Monoid L] (z : Option L) :
    z ∈ muP1Set Fq L ↔ ∃ x : L, x ^ (Nat.card Fq + 1) = 1 ∧ z = some x := by
  simp [muP1Set, eq_comm]

/-- `some x` belongs to `muP1Set Fq L` if and only if $x \in \mu_{q+1}$. -/
theorem some_mem_muP1Set_iff {Fq L : Type*} [Monoid L] (x : L) :
    some x ∈ muP1Set Fq L ↔ x ∈ muSet Fq L := by simp

/-- If $x \in \mu_{q+1}$, then `some x` belongs to `muP1Set Fq L`. -/
theorem some_mem_muP1Set {Fq L : Type*} [Monoid L] {x : L} (hx : x ∈ muSet Fq L) :
    some x ∈ muP1Set Fq L := (some_mem_muP1Set_iff x).mpr hx

/-- Evaluation of a rational function $f \in K(X)$ on the projective line $\mathbb{P}^1(K) =
\mathrm{Option}\, K$, sending $\infty$ (`none`) to the limit at infinity and $x \in K$ (`some x`)
to $f(x)$ (or $\infty$ at a pole of the reduced fraction). -/
noncomputable def evalP1 {K : Type*} [Field K] (f : RatFunc K) : Option K → Option K
  | none =>
    let _dec := Classical.decEq K; let d := max f.num.natDegree f.denom.natDegree
    if f.denom.coeff d = 0 then none else some (f.num.coeff d / f.denom.coeff d)
  | some x =>
    let _dec := Classical.decEq K
    if f.denom.eval x = 0 then none else some (f.num.eval x / f.denom.eval x)

/-- Definitional unfolding of `evalP1`. -/
theorem evalP1_def {K : Type*} [Field K] (f : RatFunc K) (z : Option K) :
    evalP1 f z =
      let _dec := Classical.decEq K
      match z with
      | none =>
        let d := max f.num.natDegree f.denom.natDegree
        if f.denom.coeff d = 0 then none else some (f.num.coeff d / f.denom.coeff d)
      | some x => if f.denom.eval x = 0 then none else some (f.num.eval x / f.denom.eval x) := by
  cases z <;> rfl

/-- Evaluating a coprime polynomial quotient $p / q \in K(X)$ ($q \neq 0$) on $\mathbb{P}^1(K)$. -/
@[simp]
theorem evalP1_div_of_isCoprime {K : Type*} [Field K] {p q : K[X]}
    (hpq : IsCoprime p q) (hq : q ≠ 0) (z : Option K) :
    evalP1 (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) z =
      let _dec := Classical.decEq K
      match z with
      | none =>
        let d := max p.natDegree q.natDegree
        if q.coeff d = 0 then none else some (p.coeff d / q.coeff d)
      | some x => if q.eval x = 0 then none else some (p.eval x / q.eval x) := by
  classical
  set u : K := q.leadingCoeff; have hu : u ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have hu_inv : u⁻¹ ≠ 0 := inv_ne_zero hu
  have hq'_monic : (Polynomial.C u⁻¹ * q).Monic := by
    rw [mul_comm]; exact monic_mul_leadingCoeff_inv hq
  have hpq' : IsCoprime (Polynomial.C u⁻¹ * p) (Polynomial.C u⁻¹ * q) := by
    obtain ⟨a, b, hab⟩ := hpq
    exact ⟨Polynomial.C u * a, Polynomial.C u * b, by
      rw [show Polynomial.C u * a * (Polynomial.C u⁻¹ * p) +
          Polynomial.C u * b * (Polynomial.C u⁻¹ * q) =
          Polynomial.C (u * u⁻¹) * (a * p + b * q) by rw [map_mul]; ring,
        hab, mul_inv_cancel₀ hu, map_one, mul_one]⟩
  obtain ⟨hnum, hdenom⟩ := (RatFunc.num_eq_and_denom_eq_iff_eq_div hpq' hq'_monic).mpr (by
    simp only [map_mul, RatFunc.algebraMap_C]
    exact (mul_div_mul_left _ _ ((_root_.map_ne_zero RatFunc.C).mpr hu_inv)).symm)
  cases z <;> simp [evalP1, hnum, hdenom, natDegree_C_mul hu_inv,
    mul_eq_zero_iff_left hu_inv, mul_div_mul_left _ _ hu_inv]

/-- Evaluating `0 : RatFunc K` on $\mathbb{P}^1(K)$ yields `some 0`. -/
@[simp, grind =]
theorem evalP1_zero {K : Type*} [Field K] (z : Option K) :
    evalP1 (0 : RatFunc K) z = some 0 := by cases z <;> simp [evalP1]

/-- Evaluating a constant rational function `RatFunc.C c` on $\mathbb{P}^1(K)$ yields `some c`. -/
@[simp, grind =]
theorem evalP1_C {K : Type*} [Field K] (c : K) (z : Option K) :
    evalP1 (RatFunc.C c) z = some c := by cases z <;> simp [evalP1]

/-- Evaluating `1 : RatFunc K` on $\mathbb{P}^1(K)$ yields `some 1`. -/
@[simp, grind =]
theorem evalP1_one {K : Type*} [Field K] (z : Option K) :
    evalP1 (1 : RatFunc K) z = some 1 := by rw [← map_one RatFunc.C, evalP1_C]

/-- Evaluating `RatFunc.X` on $\mathbb{P}^1(K)$ is the identity map. -/
@[simp, grind =]
theorem evalP1_X {K : Type*} [Field K] (z : Option K) :
    evalP1 (RatFunc.X : RatFunc K) z = z := by cases z <;> simp [evalP1, Polynomial.coeff_one]

/-- Evaluating `RatFunc.X ^ n` on $\mathbb{P}^1(K)$. -/
@[simp, grind =]
theorem evalP1_X_pow {K : Type*} [Field K] (n : ℕ) (z : Option K) :
    evalP1 ((RatFunc.X : RatFunc K) ^ n) z = if n = 0 then some 1 else z.map (· ^ n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [show (RatFunc.X : RatFunc K) ^ n = algebraMap K[X] (RatFunc K) (Polynomial.X ^ n) /
        algebraMap K[X] (RatFunc K) 1 by simp,
      evalP1_div_of_isCoprime isCoprime_one_right one_ne_zero z]
    cases z <;> simp [hn, Polynomial.coeff_one]

private lemma natDegree_C_mul_X_add_C_aux {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 :=
  (natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C_mul_X a ha, natDegree_C]; omega)).trans
    (natDegree_C_mul_X a ha)

/-- Evaluating a linear fractional transformation `(a X + b) / (c X + d)` with
`a * d - b * c ≠ 0` on $\mathbb{P}^1(K)$. -/
@[simp]
theorem evalP1_mobiusOf {K : Type*} [Field K] {a b c d : K} (hdet : a * d - b * c ≠ 0)
    (z : Option K) :
    evalP1 (RatFunc.mobiusOf a b c d) z =
      let _dec := Classical.decEq K
      match z with
      | none => if c = 0 then none else some (a / c)
      | some x => if c * x + d = 0 then none else some ((a * x + b) / (c * x + d)) := by
  classical
  let p : K[X] := Polynomial.C a * Polynomial.X + Polynomial.C b
  let q : K[X] := Polynomial.C c * Polynomial.X + Polynomial.C d
  have hq0 : q ≠ 0 := fun hq ↦ hdet (by
    rw [show c = 0 by simpa [q] using congrArg (fun f : K[X] ↦ f.coeff 1) hq,
      show d = 0 by simpa [q] using congrArg (fun f : K[X] ↦ f.coeff 0) hq]; ring)
  have hpq : IsCoprime p q := ⟨Polynomial.C (-c * (a * d - b * c)⁻¹),
    Polynomial.C (a * (a * d - b * c)⁻¹), by
      rw [show Polynomial.C (-c * (a * d - b * c)⁻¹) * p +
          Polynomial.C (a * (a * d - b * c)⁻¹) * q =
          Polynomial.C ((a * d - b * c) * (a * d - b * c)⁻¹) by
          simp only [p, q, C_neg, C_mul, C_sub]; ring,
        mul_inv_cancel₀ hdet, map_one]⟩
  rw [show RatFunc.mobiusOf a b c d = algebraMap K[X] (RatFunc K) p /
      algebraMap K[X] (RatFunc K) q by simp [RatFunc.mobiusOf_def, p, q],
    evalP1_div_of_isCoprime hpq hq0 z]
  cases z with
  | none =>
    by_cases hc : c = 0
    · have ha : a ≠ 0 := by rintro rfl; exact hdet (by rw [hc]; ring)
      rw [natDegree_C_mul_X_add_C_aux ha, show q.natDegree = 0 by simp [q, hc]]; simp [hc, q]
    · have hq_deg : q.natDegree = 1 := natDegree_C_mul_X_add_C_aux hc
      have hp_deg : p.natDegree ≤ 1 := (natDegree_add_le _ _).trans
        (max_le ((natDegree_C_mul_le a _).trans (by simp)) (by simp))
      rw [show max p.natDegree q.natDegree = 1 by omega]; simp [hc, p, q]
  | some x => simp [p, q]

/-- Evaluating the multiplicative inverse `f⁻¹` of a nonzero rational function on $\mathbb{P}^1(K)$.
-/
@[simp]
theorem evalP1_inv {K : Type*} [Field K] {f : RatFunc K} (hf : f ≠ 0) (z : Option K) :
    evalP1 f⁻¹ z =
      let _dec := Classical.decEq K
      match evalP1 f z with
      | none => some 0
      | some y => if y = 0 then none else some y⁻¹ := by
  classical
  have hnum : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hdenom : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  rw [show f⁻¹ = algebraMap K[X] (RatFunc K) f.denom / algebraMap K[X] (RatFunc K) f.num by
      conv_lhs => rw [← RatFunc.num_div_denom f, inv_div],
    evalP1_div_of_isCoprime (RatFunc.isCoprime_num_denom f).symm hnum z]
  cases z with
  | none =>
    simp only [evalP1]; rw [max_comm f.denom.natDegree f.num.natDegree]
    set d := max f.num.natDegree f.denom.natDegree
    have hnot_both : ¬ (f.num.coeff d = 0 ∧ f.denom.coeff d = 0) := by
      rintro ⟨hn0, hd0⟩; rcases le_total f.num.natDegree f.denom.natDegree with hle | hle
      · rw [show d = f.denom.natDegree from max_eq_right hle] at hd0
        exact leadingCoeff_ne_zero.mpr hdenom hd0
      · rw [show d = f.num.natDegree from max_eq_left hle] at hn0
        exact leadingCoeff_ne_zero.mpr hnum hn0
    by_cases hd0 : f.denom.coeff d = 0
    · have hn0 : f.num.coeff d ≠ 0 := fun h ↦ hnot_both ⟨h, hd0⟩; simp [hd0, hn0]
    · by_cases hn0 : f.num.coeff d = 0 <;> simp [hd0, hn0, div_eq_zero_iff]
  | some x =>
    simp only [evalP1]
    have hnot_both : ¬ (f.num.eval x = 0 ∧ f.denom.eval x = 0) := by
      rintro ⟨hn0, hd0⟩; obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom f
      have h1 := congrArg (eval x) hab; simp [hn0, hd0] at h1
    by_cases hd0 : f.denom.eval x = 0
    · have hn0 : f.num.eval x ≠ 0 := fun h ↦ hnot_both ⟨h, hd0⟩; simp [hd0, hn0]
    · by_cases hn0 : f.num.eval x = 0 <;> simp [hd0, hn0, div_eq_zero_iff]

/-- Projective rational evaluation commutes with coefficient-field embeddings. -/
@[simp]
theorem evalP1_map {F K : Type*} [Field F] [Field K] (φ : F →+* K)
    (hφ : nonZeroDivisors F[X] ≤ (nonZeroDivisors K[X]).comap (Polynomial.mapRingHom φ))
    (f : RatFunc F) (z : Option F) :
    evalP1 (RatFunc.mapRingHom (Polynomial.mapRingHom φ) hφ f) (Option.map φ z) =
      Option.map φ (evalP1 f z) := by
  classical
  set g := RatFunc.mapRingHom (Polynomial.mapRingHom φ) hφ f
  have hnum : g.num = f.num.map φ := RatFunc.num_mapRingHom φ hφ f
  have hdenom : g.denom = f.denom.map φ := RatFunc.denom_mapRingHom φ hφ f
  cases z with
  | none =>
    simp only [evalP1, Option.map_none, hnum, hdenom,
      natDegree_map_eq_of_injective φ.injective, coeff_map]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (φ.injective (h1.trans (map_zero φ).symm)) h2
    · exact absurd (by rw [h2, map_zero]) h1
    · simp [map_div₀]
  | some x =>
    simp only [evalP1, Option.map_some, hnum, hdenom, eval_map]
    split_ifs with h1 h2 h2
    · rfl
    · rw [eval₂_hom] at h1; exact absurd (φ.injective (h1.trans (map_zero φ).symm)) h2
    · rw [eval₂_hom] at h1; exact absurd (by rw [h2, map_zero]) h1
    · simp [map_div₀]

/-- Composing a linear fractional transformation `(a X + b) / (c X + d)` with its adjugate
`(d X - b) / (-c X + a)` on $\mathbb{P}^1(K)$ yields the identity. -/
theorem evalP1_mobiusOf_comp_inv {K : Type*} [Field K] {a b c d : K}
    (hdet : a * d - b * c ≠ 0) (z : Option K) :
    evalP1 (RatFunc.mobiusOf d (-b) (-c) a) (evalP1 (RatFunc.mobiusOf a b c d) z) = z := by
  classical
  have hdet' : d * a - (-b) * (-c) ≠ 0 := by
    rw [show d * a - (-b) * (-c) = a * d - b * c by ring]; exact hdet
  cases z with
  | none =>
    simp only [evalP1_mobiusOf hdet]; split_ifs with hc
    · subst hc; rw [neg_zero, evalP1_mobiusOf (by simpa using hdet')]; simp
    · simp only [evalP1_mobiusOf hdet']; split_ifs with hzero
      · rfl
      · exact absurd (by field_simp [hc]; ring) hzero
  | some x =>
    simp only [evalP1_mobiusOf hdet]; split_ifs with hden
    · have hc : c ≠ 0 := fun h ↦ hdet (by rw [h, zero_mul, zero_add] at hden; rw [h, hden]; ring)
      have hnc : (-c : K) ≠ 0 := neg_ne_zero.mpr hc
      simp only [evalP1_mobiusOf hdet', hnc, ↓reduceIte, Option.some.injEq]
      symm; exact eq_div_of_mul_eq hnc (by linear_combination -hden : x * (-c) = d)
    · have hden_comm : x * c + d ≠ 0 := by rwa [mul_comm]
      have hnum : d * ((a * x + b) / (c * x + d)) + -b = (a * d - b * c) * x / (c * x + d) := by
        field_simp [hden, hden_comm]; ring
      have hden2 : (-c) * ((a * x + b) / (c * x + d)) + a = (a * d - b * c) / (c * x + d) := by
        field_simp [hden, hden_comm]; ring
      have hden' : (-c) * ((a * x + b) / (c * x + d)) + a ≠ 0 :=
        hden2 ▸ div_ne_zero hdet hden
      simp only [evalP1_mobiusOf hdet', hden', ↓reduceIte, Option.some.injEq]
      rw [hnum, hden2, div_div_div_cancel_right₀ hden, mul_div_cancel_left₀ x hdet]

/-- Every nondegenerate linear fractional transformation induces a bijection on $\mathbb{P}^1(K)$.
-/
theorem evalP1_mobiusOf_bijective {K : Type*} [Field K] {a b c d : K}
    (hdet : a * d - b * c ≠ 0) : Function.Bijective (evalP1 (RatFunc.mobiusOf a b c d)) :=
  Function.bijective_iff_has_inverse.mpr ⟨evalP1 (RatFunc.mobiusOf d (-b) (-c) a),
    fun z ↦ evalP1_mobiusOf_comp_inv hdet z, fun z ↦ by
      have h1 := evalP1_mobiusOf_comp_inv
        (by rw [show d * a - (-b) * (-c) = a * d - b * c by ring]; exact hdet) z
      rwa [neg_neg, neg_neg] at h1⟩

end ProjectiveAndRoots

/-! ### 2. Pentanomial Factors, Root-of-Unity Coefficients, and Signed Congruences -/

section PentanomialDefinitions

/-- First pentanomial factor $B_1(X) = X^{Q+R+S} - X^Q - X^R - X^S + b \in K[X]$. -/
noncomputable def pentanomialB1 {K : Type*} [Ring K] (Q R S : ℕ) (b : K) : K[X] :=
  X ^ (Q + R + S) - X ^ Q - X ^ R - X ^ S + C b

/-- Definitional unfolding of `pentanomialB1`. -/
theorem pentanomialB1_def {K : Type*} [Ring K] (Q R S : ℕ) (b : K) :
    pentanomialB1 Q R S b = X ^ (Q + R + S) - X ^ Q - X ^ R - X ^ S + C b := by rfl

/-- Evaluation of `pentanomialB1` at a point $x \in K$. -/
@[simp, grind =]
theorem eval_pentanomialB1 {K : Type*} [Ring K] (Q R S : ℕ) (b x : K) :
    (pentanomialB1 Q R S b).eval x = x ^ (Q + R + S) - x ^ Q - x ^ R - x ^ S + b := by
  simp only [pentanomialB1, eval_add, eval_sub, eval_X_pow, eval_C]

/-- Coefficient-ring map of `pentanomialB1`. -/
@[simp, grind =]
theorem map_pentanomialB1 {F K : Type*} [Ring F] [Ring K] (φ : F →+* K) (Q R S : ℕ) (b : F) :
    (pentanomialB1 Q R S b).map φ = pentanomialB1 Q R S (φ b) := by simp [pentanomialB1]

/-- Degree bound `(pentanomialB1 Q R S b).natDegree ≤ Q + R + S`. -/
theorem natDegree_pentanomialB1_le {K : Type*} [Ring K] (Q R S : ℕ) (b : K) :
    (pentanomialB1 Q R S b).natDegree ≤ Q + R + S := by
  rw [pentanomialB1_def]
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
      (natDegree_X_pow_le _) ((natDegree_X_pow_le _).trans (by omega))))
      ((natDegree_X_pow_le _).trans (by omega))))
    ((natDegree_X_pow_le _).trans (by omega)))) (by simp))

/-- Second pentanomial factor $B_2(X) = X^{Q+R} - X^{Q+S} - X^{R+S} + b X^S - 1 \in K[X]$. -/
noncomputable def pentanomialB2 {K : Type*} [Ring K] (Q R S : ℕ) (b : K) : K[X] :=
  X ^ (Q + R) - X ^ (Q + S) - X ^ (R + S) + C b * X ^ S - 1

/-- Definitional unfolding of `pentanomialB2`. -/
theorem pentanomialB2_def {K : Type*} [Ring K] (Q R S : ℕ) (b : K) :
    pentanomialB2 Q R S b = X ^ (Q + R) - X ^ (Q + S) - X ^ (R + S) + C b * X ^ S - 1 := by rfl

/-- Evaluation of `pentanomialB2` at a point $x \in K$. -/
@[simp, grind =]
theorem eval_pentanomialB2 {K : Type*} [Ring K] (Q R S : ℕ) (b x : K) :
    (pentanomialB2 Q R S b).eval x =
      x ^ (Q + R) - x ^ (Q + S) - x ^ (R + S) + b * x ^ S - 1 := by
  simp only [pentanomialB2, eval_add, eval_sub, eval_C_mul, eval_X_pow, eval_one]

/-- Coefficient-ring map of `pentanomialB2`. -/
@[simp, grind =]
theorem map_pentanomialB2 {F K : Type*} [Ring F] [Ring K] (φ : F →+* K) (Q R S : ℕ) (b : F) :
    (pentanomialB2 Q R S b).map φ = pentanomialB2 Q R S (φ b) := by simp [pentanomialB2]

/-- Degree bound `(pentanomialB2 Q R S b).natDegree ≤ Q + R + S`. -/
theorem natDegree_pentanomialB2_le {K : Type*} [Ring K] (Q R S : ℕ) (b : K) :
    (pentanomialB2 Q R S b).natDegree ≤ Q + R + S := by
  rw [pentanomialB2_def]
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
      ((natDegree_X_pow_le _).trans (by omega)) ((natDegree_X_pow_le _).trans (by omega))))
      ((natDegree_X_pow_le _).trans (by omega))))
    ((natDegree_C_mul_le b (X ^ S)).trans ((natDegree_X_pow_le _).trans (by omega))))) (by simp))

/-- Third pentanomial factor $B_3(X) = X^{R+S} - X^{Q+R} - X^{Q+S} + b X^Q - 1 \in K[X]$. -/
noncomputable def pentanomialB3 {K : Type*} [Ring K] (Q R S : ℕ) (b : K) : K[X] :=
  X ^ (R + S) - X ^ (Q + R) - X ^ (Q + S) + C b * X ^ Q - 1

/-- Definitional unfolding of `pentanomialB3`. -/
theorem pentanomialB3_def {K : Type*} [Ring K] (Q R S : ℕ) (b : K) :
    pentanomialB3 Q R S b = X ^ (R + S) - X ^ (Q + R) - X ^ (Q + S) + C b * X ^ Q - 1 := by rfl

/-- Evaluation of `pentanomialB3` at a point $x \in K$. -/
@[simp, grind =]
theorem eval_pentanomialB3 {K : Type*} [Ring K] (Q R S : ℕ) (b x : K) :
    (pentanomialB3 Q R S b).eval x =
      x ^ (R + S) - x ^ (Q + R) - x ^ (Q + S) + b * x ^ Q - 1 := by
  simp only [pentanomialB3, eval_add, eval_sub, eval_C_mul, eval_X_pow, eval_one]

/-- Coefficient-ring map of `pentanomialB3`. -/
@[simp, grind =]
theorem map_pentanomialB3 {F K : Type*} [Ring F] [Ring K] (φ : F →+* K) (Q R S : ℕ) (b : F) :
    (pentanomialB3 Q R S b).map φ = pentanomialB3 Q R S (φ b) := by simp [pentanomialB3]

/-- `pentanomialB3 Q R S b` is `pentanomialB2 R S Q b`. -/
theorem pentanomialB3_eq_pentanomialB2 {K : Type*} [Ring K] (Q R S : ℕ) (b : K) :
    pentanomialB3 Q R S b = pentanomialB2 R S Q b := by
  simp only [pentanomialB3, pentanomialB2, add_comm R S, add_comm Q S, add_comm Q R]

/-- Degree bound `(pentanomialB3 Q R S b).natDegree ≤ Q + R + S`. -/
theorem natDegree_pentanomialB3_le {K : Type*} [Ring K] (Q R S : ℕ) (b : K) :
    (pentanomialB3 Q R S b).natDegree ≤ Q + R + S := by
  rw [pentanomialB3_eq_pentanomialB2]; exact (natDegree_pentanomialB2_le R S Q b).trans (by omega)

/-- The coefficient $b(v) = (1 - v^4) / (v^3 - v)$ associated with a root of unity $v$. -/
noncomputable def rootUnityCoeff {K : Type*} [Field K] (v : K) : K := (1 - v ^ 4) / (v ^ 3 - v)

/-- Definitional unfolding of `rootUnityCoeff`. -/
@[grind =]
theorem rootUnityCoeff_def {K : Type*} [Field K] (v : K) :
    rootUnityCoeff v = (1 - v ^ 4) / (v ^ 3 - v) := by rfl

/-- Mapping `rootUnityCoeff` under a field homomorphism. -/
@[simp, grind =]
theorem map_rootUnityCoeff {F K : Type*} [Field F] [Field K] (φ : F →+* K) (v : F) :
    φ (rootUnityCoeff v) = rootUnityCoeff (φ v) := by simp [rootUnityCoeff]

/-- Negating the argument negates `rootUnityCoeff`. -/
@[simp, grind =]
theorem rootUnityCoeff_neg {K : Type*} [Field K] (v : K) :
    rootUnityCoeff (-v) = -rootUnityCoeff v := by
  rw [rootUnityCoeff, rootUnityCoeff, show (1 - (-v) ^ 4 : K) = 1 - v ^ 4 by ring,
    show ((-v) ^ 3 - (-v) : K) = -(v ^ 3 - v) by ring, div_neg]

/-- For a primitive $m$-th root of unity $v$ with $m \ge 3$, $b(v) \in \{0, 1, -1\}$ if and only
if $m \in \{3, 4, 6\}$. -/
theorem rootUnityCoeff_mem_zero_one_neg_one_iff {K : Type*} [Field K] {v : K} {m : ℕ}
    (hv : IsPrimitiveRoot v m) (hm : 3 ≤ m) :
    (rootUnityCoeff v = 0 ∨ rootUnityCoeff v = 1 ∨ rootUnityCoeff v = -1) ↔
      (m = 3 ∨ m = 4 ∨ m = 6) := by
  have hv0 : v ≠ 0 := hv.ne_zero (by omega)
  have hv2 : v ^ 2 ≠ 1 := fun h ↦ by
    have := Nat.le_of_dvd (by omega) (hv.dvd_of_pow_eq_one 2 h); omega
  have hden : v ^ 3 - v ≠ 0 := by
    rw [show v ^ 3 - v = v * (v ^ 2 - 1) by ring]; exact mul_ne_zero hv0 (sub_ne_zero.mpr hv2)
  constructor
  · rintro (h0 | h1 | hn1)
    · rw [rootUnityCoeff, div_eq_zero_iff] at h0
      have hv4 : v ^ 4 = 1 := (sub_eq_zero.mp (h0.resolve_right hden)).symm
      have := Nat.le_of_dvd (by omega) (hv.dvd_of_pow_eq_one 4 hv4); interval_cases m <;> simp_all
    · rw [rootUnityCoeff, div_eq_one_iff_eq hden] at h1
      have hv3 : v ^ 3 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
        (by linear_combination -h1 : (v ^ 3 - 1) * (v + 1) = 0)).resolve_right
        fun h ↦ hv2 (by linear_combination (v - 1) * h))
      have := Nat.le_of_dvd (by omega) (hv.dvd_of_pow_eq_one 3 hv3); omega
    · rw [rootUnityCoeff, div_eq_iff hden] at hn1
      have hv3 : v ^ 3 = -1 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
        (by linear_combination -hn1 : (v ^ 3 + 1) * (v - 1) = 0)).resolve_right
        (sub_ne_zero.mpr (hv.ne_one (by omega))))
      have hv6 : v ^ 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hv3]; ring
      have := Nat.le_of_dvd (by omega) (hv.dvd_of_pow_eq_one 6 hv6); interval_cases m
      · exact Or.inl rfl
      · exact absurd (by rw [show v = -1 by linear_combination -hv.pow_eq_one + v * hv3]; ring)
          hv2
      · exact absurd (hv.dvd_of_pow_eq_one 6 hv6) (by norm_num)
      · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inl (by rw [rootUnityCoeff, div_eq_one_iff_eq hden,
        show (4 : ℕ) = 3 + 1 by rfl, pow_add, hv.pow_eq_one, pow_one, one_mul]))
    · exact Or.inl (by rw [rootUnityCoeff, hv.pow_eq_one, sub_self, zero_div])
    · refine Or.inr (Or.inr ?_); rw [rootUnityCoeff, div_eq_iff hden]
      have hv3 : v ^ 3 = -1 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
        (by linear_combination hv.pow_eq_one : (v ^ 3 - 1) * (v ^ 3 + 1) = 0)).resolve_left
        (sub_ne_zero.mpr fun h ↦
          by have := Nat.le_of_dvd (by omega) (hv.dvd_of_pow_eq_one 3 h); omega))
      rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, hv3, pow_one]; ring

/-- Signed congruence $a \equiv \pm b \pmod m$: either $a \equiv b \pmod m$ or
$a \equiv -b \pmod m$. -/
def modEqPM (m : ℕ) (a b : ℤ) : Prop := a ≡ b [ZMOD m] ∨ a ≡ -b [ZMOD m]

/-- Definitional unfolding of `modEqPM`. -/
theorem modEqPM_def (m : ℕ) (a b : ℤ) :
    modEqPM m a b = (a ≡ b [ZMOD m] ∨ a ≡ -b [ZMOD m]) := by rfl

/-- Equivalence characterization of `modEqPM`. -/
@[simp, grind =]
theorem modEqPM_iff (m : ℕ) (a b : ℤ) :
    modEqPM m a b ↔ a ≡ b [ZMOD m] ∨ a ≡ -b [ZMOD m] := by rfl

/-- Signed congruence $a \equiv \pm b \pmod m$ expressed in `ZMod m`. -/
theorem modEqPM_iff_zmod (m : ℕ) (a b : ℤ) :
    modEqPM m a b ↔ (a : ZMod m) = (b : ZMod m) ∨ (a : ZMod m) = -(b : ZMod m) := by
  simp only [modEqPM_iff, ZMod.intCast_eq_intCast_iff, ← Int.cast_neg]

/-- Simultaneous signed congruence $(Q, R, S) \equiv \pm (a, b, c) \pmod m$ with a single shared
sign choice across all three coordinates. -/
def tripleModEqPM (m : ℕ) (Q R S a b c : ℤ) : Prop :=
  (Q ≡ a [ZMOD m] ∧ R ≡ b [ZMOD m] ∧ S ≡ c [ZMOD m]) ∨
    (Q ≡ -a [ZMOD m] ∧ R ≡ -b [ZMOD m] ∧ S ≡ -c [ZMOD m])

/-- Definitional unfolding of `tripleModEqPM`. -/
theorem tripleModEqPM_def (m : ℕ) (Q R S a b c : ℤ) :
    tripleModEqPM m Q R S a b c =
      ((Q ≡ a [ZMOD m] ∧ R ≡ b [ZMOD m] ∧ S ≡ c [ZMOD m]) ∨
        (Q ≡ -a [ZMOD m] ∧ R ≡ -b [ZMOD m] ∧ S ≡ -c [ZMOD m])) := by rfl

/-- Equivalence characterization of `tripleModEqPM`. -/
@[simp, grind =]
theorem tripleModEqPM_iff (m : ℕ) (Q R S a b c : ℤ) :
    tripleModEqPM m Q R S a b c ↔
      (Q ≡ a [ZMOD m] ∧ R ≡ b [ZMOD m] ∧ S ≡ c [ZMOD m]) ∨
        (Q ≡ -a [ZMOD m] ∧ R ≡ -b [ZMOD m] ∧ S ≡ -c [ZMOD m]) := by rfl

/-- Simultaneous signed congruence $(Q, R, S) \equiv \pm (a, b, c) \pmod m$ expressed in
`ZMod m`. -/
theorem tripleModEqPM_iff_zmod (m : ℕ) (Q R S a b c : ℤ) :
    tripleModEqPM m Q R S a b c ↔
      ((Q : ZMod m) = (a : ZMod m) ∧ (R : ZMod m) = (b : ZMod m) ∧
        (S : ZMod m) = (c : ZMod m)) ∨
      ((Q : ZMod m) = -(a : ZMod m) ∧ (R : ZMod m) = -(b : ZMod m) ∧
        (S : ZMod m) = -(c : ZMod m)) := by
  simp only [tripleModEqPM_iff, ZMod.intCast_eq_intCast_iff, ← Int.cast_neg]

/-- If $x^m = 1$ in a monoid and $r \equiv n \pmod m$, then $x^r = x^n$. -/
theorem pow_eq_pow_of_pow_eq_one_of_modEq {M : Type*} [Monoid M] {x : M} {m r n : ℕ}
    (hx : x ^ m = 1) (hmod : r ≡ n [MOD m]) : x ^ r = x ^ n := by
  have hpow (k : ℕ) : x ^ k = x ^ (k % m) := by
    conv_lhs => rw [← Nat.div_add_mod k m]; rw [pow_add, pow_mul, hx, one_pow, one_mul]
  rw [hpow r, hpow n, hmod]

end PentanomialDefinitions

/-! ### 3. Power Permutations, Zieve's Criterion (`\label{old}`), and Reciprocal Lemma -/

section ZieveAndReciprocal

private lemma bijOn_of_mapsTo_of_injOn_of_finite {α : Type*} {f : α → α} {s : Set α}
    [Finite s] (hmap : Set.MapsTo f s s) (hinj : Set.InjOn f s) : Set.BijOn f s s := by
  refine ⟨hmap, hinj, fun y hy ↦ ?_⟩
  let g : s → s := fun x ↦ ⟨f x.1, hmap x.2⟩
  obtain ⟨x, hx⟩ := (Finite.injective_iff_bijective.mp (fun x₁ x₂ h ↦
    Subtype.ext (hinj x₁.2 x₂.2 (Subtype.ext_iff.mp h)) : Function.Injective g)).2 ⟨y, hy⟩
  exact ⟨x.1, x.2, Subtype.ext_iff.mp hx⟩

/-- Raising to the $n$-th power permutes a finite cyclic commutative group $G$ if and only if
$\gcd(n, |G|) = 1$. -/
theorem perm_pow_iff_coprime {G : Type*} [CommGroup G] [IsCyclic G] [Finite G] (n : ℕ) :
    Function.Bijective (fun u : G ↦ u ^ n) ↔ Nat.Coprime n (Nat.card G) := by
  change Function.Bijective (powMonoidHom n : G →* G) ↔ Nat.Coprime n (Nat.card G)
  rw [← Finite.injective_iff_bijective, ← MonoidHom.ker_eq_bot_iff,
    ← Subgroup.card_eq_one, IsCyclic.card_powMonoidHom_ker, Nat.gcd_comm]

/-- Over a quadratic extension $F_{q^2} / F_q$, the group of $(q+1)$-st roots of unity in
$F_{q^2}$ has cardinality $q + 1$. -/
theorem natCard_rootsOfUnity_add_one {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2]
    [Algebra Fq Fq2] (hdeg : Module.finrank Fq Fq2 = 2) :
    Nat.card (rootsOfUnity (Nat.card Fq + 1) Fq2) = Nat.card Fq + 1 := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Finite Fq2 := Module.finite_of_finite Fq
  set q := Nat.card Fq; have hq : 1 < q := Finite.one_lt_card
  have hcard_units : Nat.card Fq2ˣ = (q - 1) * (q + 1) := by
    rw [Nat.card_units, Module.natCard_eq_pow_finrank (K := Fq) (V := Fq2), hdeg,
      show Nat.card Fq = q from rfl]
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
  have hker : (rootsOfUnity (q + 1) Fq2 : Subgroup Fq2ˣ) =
      (powMonoidHom (q + 1) : Fq2ˣ →* Fq2ˣ).ker := by ext u; simp [mem_rootsOfUnity]
  rw [congrArg (fun S : Subgroup Fq2ˣ ↦ Nat.card S) hker,
    IsCyclic.card_powMonoidHom_ker, hcard_units, Nat.gcd_comm]
  exact Nat.gcd_mul_left_right (q - 1) (q + 1)

/-- Over a quadratic extension $F_{q^2} / F_q$, the power map $x \mapsto x^n$ permutes $\mu_{q+1}$
if and only if $\gcd(n, q + 1) = 1$. -/
theorem bijOn_pow_muSet_iff {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2]
    [Algebra Fq Fq2] (hdeg : Module.finrank Fq Fq2 = 2) (n : ℕ) :
    Set.BijOn (fun x : Fq2 ↦ x ^ n) (muSet Fq Fq2) (muSet Fq Fq2) ↔
      Nat.Coprime n (Nat.card Fq + 1) := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Finite Fq2 := Module.finite_of_finite Fq; set q := Nat.card Fq
  rw [← natCard_rootsOfUnity_add_one hdeg, ← perm_pow_iff_coprime (G := rootsOfUnity (q + 1) Fq2) n]
  constructor
  · intro hbij
    exact Finite.injective_iff_bijective.mp fun u₁ u₂ hu ↦ Subtype.ext (Units.ext (hbij.injOn
      (by rw [mem_muSet, ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp u₁.2, Units.val_one])
      (by rw [mem_muSet, ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp u₂.2, Units.val_one])
      (by simpa only [Subtype.ext_iff, Units.ext_iff, Subgroup.coe_pow,
        Units.val_pow_eq_pow_val] using hu)))
  · intro hbij
    refine bijOn_of_mapsTo_of_injOn_of_finite (fun x hx ↦ pow_mem_muSet hx n)
      fun x₁ hx₁ x₂ hx₂ hx ↦ ?_
    let u₁ : rootsOfUnity (q + 1) Fq2 := ⟨Units.mk0 x₁ (ne_zero_of_mem_muSet hx₁), by
      simpa [mem_rootsOfUnity, Units.ext_iff] using hx₁⟩
    let u₂ : rootsOfUnity (q + 1) Fq2 := ⟨Units.mk0 x₂ (ne_zero_of_mem_muSet hx₂), by
      simpa [mem_rootsOfUnity, Units.ext_iff] using hx₂⟩
    simpa [u₁, u₂, Subtype.ext_iff, Units.ext_iff] using hbij.1 (by
      ext; simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val]; exact hx : u₁ ^ n = u₂ ^ n)

/-- Over a quadratic extension $F_{q^2} / F_q$, for $n > 0$, `evalP1 (X ^ n)` permutes
`P1Range Fq Fq2` if and only if $\gcd(n, q - 1) = 1$. -/
theorem bijOn_evalP1_X_pow_P1Range_iff {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2]
    [Algebra Fq Fq2] {n : ℕ} (hn : 0 < n) :
    Set.BijOn (evalP1 ((RatFunc.X : RatFunc Fq2) ^ n)) (P1Range Fq Fq2) (P1Range Fq Fq2) ↔
      Nat.Coprime n (Nat.card Fq - 1) := by
  rw [← FiniteField.isPermutation_X_pow_iff (K := Fq) hn, Polynomial.isPermutation_iff]
  simp only [eval_pow, eval_X]
  refine ⟨fun hbij ↦ Finite.injective_iff_bijective.mp fun x₁ x₂ hx ↦
    (algebraMap Fq Fq2).injective (Option.some.inj (hbij.injOn (some_algebraMap_mem_P1Range x₁)
      (some_algebraMap_mem_P1Range x₂) (by simp [hn.ne', ← map_pow, hx]))), fun hbij ↦ ⟨?_, ?_, ?_⟩⟩
  · rintro (none | y) hy
    · simp [hn.ne']
    · obtain ⟨x, rfl⟩ := (some_mem_P1Range_iff y).mp hy
      simp only [evalP1_X_pow, hn.ne', ↓reduceIte, Option.map_some, ← map_pow]
      exact some_algebraMap_mem_P1Range (x ^ n)
  · rintro (none | y₁) hy₁ (none | y₂) hy₂ h
    · rfl
    · simp [hn.ne'] at h
    · simp [hn.ne'] at h
    · obtain ⟨x₁, rfl⟩ := (some_mem_P1Range_iff y₁).mp hy₁
      obtain ⟨x₂, rfl⟩ := (some_mem_P1Range_iff y₂).mp hy₂
      simp only [evalP1_X_pow, hn.ne', ↓reduceIte, Option.map_some, Option.some.injEq,
        ← map_pow] at h
      rw [hbij.1 ((algebraMap Fq Fq2).injective h)]
  · rintro (none | y) hy
    · exact ⟨none, none_mem_P1Range Fq Fq2, by simp [hn.ne']⟩
    · obtain ⟨y₀, rfl⟩ := (some_mem_P1Range_iff y).mp hy; obtain ⟨x₀, rfl⟩ := hbij.2 y₀
      exact ⟨some (algebraMap Fq Fq2 x₀), some_algebraMap_mem_P1Range x₀,
        by simp [hn.ne', ← map_pow]⟩

/-- Over a quadratic extension $F_{q^2} / F_q$, for $n > 0$, `evalP1 (X ^ n)` permutes
`muP1Set Fq Fq2` if and only if $\gcd(n, q + 1) = 1$. -/
theorem bijOn_evalP1_X_pow_muP1Set_iff {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2]
    [Algebra Fq Fq2] (hdeg : Module.finrank Fq Fq2 = 2) {n : ℕ} (hn : 0 < n) :
    Set.BijOn (evalP1 ((RatFunc.X : RatFunc Fq2) ^ n)) (muP1Set Fq Fq2) (muP1Set Fq Fq2) ↔
      Nat.Coprime n (Nat.card Fq + 1) := by
  rw [← bijOn_pow_muSet_iff hdeg n]
  refine ⟨fun hbij ↦ ⟨fun x hx ↦ pow_mem_muSet hx n, fun x₁ hx₁ x₂ hx₂ hx ↦ Option.some.inj
    (hbij.injOn (some_mem_muP1Set hx₁) (some_mem_muP1Set hx₂) (by simp [hn.ne', hx])),
    fun y hy ↦ ?_⟩, fun hbij ↦ ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨none | x, hx, hfx⟩ := hbij.surjOn (some_mem_muP1Set hy)
    · simp at hx
    · rw [some_mem_muP1Set_iff] at hx
      simp only [evalP1_X_pow, hn.ne', ↓reduceIte, Option.map_some, Option.some.injEq] at hfx
      exact ⟨x, hx, hfx⟩
  · rintro (none | x) hx
    · simp at hx
    · rw [some_mem_muP1Set_iff] at hx
      simp only [evalP1_X_pow, hn.ne', ↓reduceIte, Option.map_some, some_mem_muP1Set_iff]
      exact pow_mem_muSet hx n
  · rintro (none | x₁) hx₁ (none | x₂) hx₂ h
    · exact absurd hx₁ (by simp)
    · exact absurd hx₁ (by simp)
    · exact absurd hx₂ (by simp)
    · rw [some_mem_muP1Set_iff] at hx₁ hx₂
      simp only [evalP1_X_pow, hn.ne', ↓reduceIte, Option.map_some, Option.some.injEq] at h
      rw [hbij.injOn hx₁ hx₂ h]
  · rintro (none | y) hy
    · simp at hy
    · rw [some_mem_muP1Set_iff] at hy; obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
      exact ⟨some x, some_mem_muP1Set hx, by simp [hn.ne']⟩

/-- **Zieve's criterion**: over a quadratic extension $F_{q^2} / F_q$, for $r > 0$ and
$B(X) \in F_{q^2}[X]$, the polynomial $X^r B(X^{q-1})$ permutes $F_{q^2}$ if and only if
$\gcd(r, q - 1) = 1$ and $X^r B(X)^{q-1}$ permutes $\mu_{q+1}$. -/
theorem perm_X_pow_mul_comp_X_pow_sub_one_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {r : ℕ} (hr : 0 < r) (B : Fq2[X]) :
    (X ^ r * B.comp (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      Nat.Coprime r (Nat.card Fq - 1) ∧
        Set.BijOn (fun x : Fq2 ↦ (X ^ r * B ^ (Nat.card Fq - 1)).eval x)
          (muSet Fq Fq2) (muSet Fq Fq2) := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Finite Fq2 := Module.finite_of_finite Fq
  have _ : Algebra.IsQuadraticExtension Fq Fq2 := ⟨hdeg⟩
  let _ : Fintype Fq := Fintype.ofFinite Fq
  let _ : Fintype Fq2 := Fintype.ofFinite Fq2
  let _ : Fintype Fq2ˣ := Fintype.ofFinite Fq2ˣ
  set q := Nat.card Fq; have hq_gt : 1 < q := Finite.one_lt_card
  have hqm1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq_gt
  have hcard2 : Nat.card Fq2 = q ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := Fq) (V := Fq2), hdeg]
  have hpow_qm1_mem_mu : ∀ x : Fq2, x ≠ 0 → x ^ (q - 1) ∈ muSet Fq Fq2 := fun x hx ↦ by
    rw [mem_muSet, ← pow_mul, show (q - 1) * (q + 1) = Fintype.card Fq2ˣ by
      rw [← Nat.card_eq_fintype_card, Nat.card_units, hcard2]
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring]
    simpa only [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
      (pow_card_eq_one : Units.mk0 x hx ^ Fintype.card Fq2ˣ = 1)
  have hexists_pow_qm1 : ∀ y ∈ muSet Fq Fq2, ∃ u : Fq2, u ≠ 0 ∧ u ^ (q - 1) = y := fun y hy ↦ by
    have hnorm_eq : algebraMap Fq Fq2 (Algebra.norm Fq y) = 1 := by
      rw [FiniteField.algebraMap_norm_eq_pow,
        show (Nat.card Fq2 - 1) / (Nat.card Fq - 1) = q + 1 by
          rw [hcard2, show q ^ 2 - 1 = (q + 1) * (q - 1) by
            zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring,
            Nat.mul_div_cancel _ hqm1_pos]]
      exact hy
    obtain ⟨u, hu⟩ := (FiniteField.norm_eq_one_iff_exists_units_pow_natCard_sub_one y).mp
      ((algebraMap Fq Fq2).injective (hnorm_eq.trans (map_one _).symm))
    exact ⟨u, u.ne_zero, hu⟩
  have hc_qm1 : ∀ c : Fqˣ, (algebraMap Fq Fq2 (c : Fq)) ^ (q - 1) = 1 := fun c ↦ by
    rw [← map_pow, show (c : Fq) ^ (q - 1) = 1 by
      rw [show q = Fintype.card Fq from Nat.card_eq_fintype_card]
      exact FiniteField.pow_card_sub_one_eq_one (c : Fq) c.ne_zero, map_one]
  have hpow_qm1_eq_iff : ∀ u₁ u₂ : Fq2, u₁ ≠ 0 → u₂ ≠ 0 →
      (u₁ ^ (q - 1) = u₂ ^ (q - 1) ↔ ∃ c : Fqˣ, u₁ = algebraMap Fq Fq2 (c : Fq) * u₂) :=
    fun u₁ u₂ hu₁ hu₂ ↦ ⟨fun heq ↦ by
      set w := u₁ * u₂⁻¹; have hw0 : w ≠ 0 := mul_ne_zero hu₁ (inv_ne_zero hu₂)
      have hw_q : w ^ q = w := by
        rw [show q = (q - 1) + 1 by omega, pow_add, mul_pow, inv_pow, heq,
          mul_inv_cancel₀ (pow_ne_zero _ hu₂), pow_one, one_mul]
      obtain ⟨c₀, hc₀⟩ :=
        (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap w).mp hw_q
      have hc₀_ne : c₀ ≠ 0 := by rintro rfl; rw [map_zero] at hc₀; exact hw0 hc₀.symm
      exact ⟨Units.mk0 c₀ hc₀_ne, by rw [Units.val_mk0, hc₀]; simp only [w]; field_simp [hu₂]⟩,
      by rintro ⟨c, rfl⟩; rw [mul_pow, hc_qm1 c, one_mul]⟩
  let f : Fq2[X] := X ^ r * B.comp (X ^ (q - 1))
  let g : Fq2 → Fq2 := fun y ↦ (X ^ r * B ^ (q - 1)).eval y
  have hf_eval (x : Fq2) : f.eval x = x ^ r * B.eval (x ^ (q - 1)) := by simp [f, eval_comp]
  have hf_zero : f.eval 0 = 0 := by rw [hf_eval, zero_pow hr.ne', zero_mul]
  have hf_scale (c : Fqˣ) (u : Fq2) :
      f.eval (algebraMap Fq Fq2 (c : Fq) * u) = (algebraMap Fq Fq2 (c : Fq)) ^ r * f.eval u := by
    rw [hf_eval, hf_eval, mul_pow, mul_pow, hc_qm1 c, one_mul]; ring
  have hf_pow_qm1 (x : Fq2) : (f.eval x) ^ (q - 1) = g (x ^ (q - 1)) := by
    simp only [g, hf_eval, eval_mul, eval_pow, eval_X, mul_pow]
    rw [← pow_mul, mul_comm r (q - 1), pow_mul]
  rw [Polynomial.isPermutation_iff_injective, ← (by rw [perm_pow_iff_coprime r, Nat.card_units] :
    Function.Bijective (fun c : Fqˣ ↦ c ^ r) ↔ Nat.Coprime r (q - 1))]
  constructor
  · intro hinj_f
    have hf_ne_zero : ∀ x : Fq2, x ≠ 0 → f.eval x ≠ 0 := fun x hx heq ↦
      hx (hinj_f (heq.trans hf_zero.symm))
    have hunit_bij : Function.Bijective (fun c : Fqˣ ↦ c ^ r) :=
      Finite.injective_iff_bijective.mp fun c₁ c₂ hcr ↦ Units.ext
        ((algebraMap Fq Fq2).injective (hinj_f (by
          change f.eval (algebraMap Fq Fq2 (c₁ : Fq)) = f.eval (algebraMap Fq Fq2 (c₂ : Fq))
          have hs₁ := hf_scale c₁ 1; have hs₂ := hf_scale c₂ 1; rw [mul_one] at hs₁ hs₂
          rw [hs₁, hs₂, ← map_pow, ← map_pow, show (c₁ : Fq) ^ r = (c₂ : Fq) ^ r by
            simpa only [Units.ext_iff, Units.val_pow_eq_pow_val] using hcr])))
    refine ⟨hunit_bij, bijOn_of_mapsTo_of_injOn_of_finite (fun y hy ↦ by
      obtain ⟨u, hu0, rfl⟩ := hexists_pow_qm1 y hy
      change g (u ^ (q - 1)) ∈ muSet Fq Fq2; rw [← hf_pow_qm1 u]
      exact hpow_qm1_mem_mu (f.eval u) (hf_ne_zero u hu0)) (fun y₁ hy₁ y₂ hy₂ hgy ↦ by
      obtain ⟨u₁, hu₁, rfl⟩ := hexists_pow_qm1 y₁ hy₁
      obtain ⟨u₂, hu₂, rfl⟩ := hexists_pow_qm1 y₂ hy₂
      change g (u₁ ^ (q - 1)) = g (u₂ ^ (q - 1)) at hgy
      rw [← hf_pow_qm1 u₁, ← hf_pow_qm1 u₂] at hgy
      obtain ⟨c, hfc⟩ := (hpow_qm1_eq_iff (f.eval u₁) (f.eval u₂)
        (hf_ne_zero u₁ hu₁) (hf_ne_zero u₂ hu₂)).mp hgy
      obtain ⟨c', rfl⟩ := hunit_bij.2 c
      have hfc' : f.eval u₁ = (algebraMap Fq Fq2 (c' : Fq)) ^ r * f.eval u₂ := by
        simpa only [Units.val_pow_eq_pow_val, map_pow] using hfc
      exact (hpow_qm1_eq_iff u₁ u₂ hu₁ hu₂).mpr ⟨c', hinj_f (show f.eval u₁ =
        f.eval (algebraMap Fq Fq2 (c' : Fq) * u₂) by rw [hf_scale, hfc'])⟩)⟩
  · rintro ⟨hunit_bij, hbij_g⟩
    have hf_ne_zero : ∀ x : Fq2, x ≠ 0 → f.eval x ≠ 0 := fun x hx hfx0 ↦ by
      have hmem : g (x ^ (q - 1)) ∈ muSet Fq Fq2 := hbij_g.mapsTo (hpow_qm1_mem_mu x hx)
      rw [← hf_pow_qm1 x, hfx0, zero_pow hqm1_pos.ne'] at hmem; exact zero_notMem_muSet Fq Fq2 hmem
    intro x₁ x₂ hx_eq; change f.eval x₁ = f.eval x₂ at hx_eq
    by_cases hx₁ : x₁ = 0
    · subst hx₁; by_contra hx₂; exact hf_ne_zero x₂ (Ne.symm hx₂) (hx_eq.symm.trans hf_zero)
    · have hx₂ : x₂ ≠ 0 := by rintro rfl; exact hf_ne_zero x₁ hx₁ (hx_eq.trans hf_zero)
      have hy_eq : x₁ ^ (q - 1) = x₂ ^ (q - 1) :=
        hbij_g.injOn (hpow_qm1_mem_mu x₁ hx₁) (hpow_qm1_mem_mu x₂ hx₂) (by
          change g (x₁ ^ (q - 1)) = g (x₂ ^ (q - 1)); rw [← hf_pow_qm1 x₁, ← hf_pow_qm1 x₂, hx_eq])
      obtain ⟨c, rfl⟩ := (hpow_qm1_eq_iff x₁ x₂ hx₁ hx₂).mp hy_eq; rw [hf_scale] at hx_eq
      have hcr1 : (algebraMap Fq Fq2 (c : Fq)) ^ r = 1 :=
        mul_right_cancel₀ (hf_ne_zero x₂ hx₂) (by rw [one_mul]; exact hx_eq)
      have hc_eq_1 : c = 1 := hunit_bij.1 (Units.ext ((algebraMap Fq Fq2).injective (by
        have h1r : (1 : Fq) ^ r = 1 := one_pow r
        simpa only [Units.val_pow_eq_pow_val, Units.val_one, map_pow, h1r, map_one] using hcr1)))
      rw [hc_eq_1, Units.val_one, map_one, one_mul]

/-- **Reciprocal polynomial replacement lemma**: if $r > 0$, $r \equiv n \pmod{q + 1}$,
$\deg B \le n$, and $\varepsilon \in \{1, -1\}$, then $X^r B(X^{q-1})$ permutes $F_{q^2}$ if
and only if $X^r (\varepsilon X^n B(1/X))^{q-1}$ permutes $F_{q^2}$. -/
theorem perm_reciprocal_of_modEq
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {r n : ℕ} (hr : 0 < r)
    (hmod : r ≡ n [MOD Nat.card Fq + 1]) {B : Fq2[X]} (hB : B.natDegree ≤ n)
    {ε : Fq2} (hε : ε = 1 ∨ ε = -1) :
    (X ^ r * B.comp (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      (X ^ r * (C ε * B.reflect n).comp (X ^ (Nat.card Fq - 1))).IsPermutation := by
  rw [perm_X_pow_mul_comp_X_pow_sub_one_iff hdeg hr B,
    perm_X_pow_mul_comp_X_pow_sub_one_iff hdeg hr (C ε * B.reflect n)]
  refine and_congr_right fun _ ↦ ?_
  let _ : Fintype Fq := Fintype.ofFinite Fq
  set q := Nat.card Fq; have hq_gt : 1 < q := Finite.one_lt_card
  have hε_qm1 : ε ^ (q - 1) = 1 := by
    rcases hε with rfl | rfl
    · exact one_pow _
    · have h1 : (-1 : Fq) ^ (q - 1) = 1 := by
        rw [show q = Fintype.card Fq from Nat.card_eq_fintype_card]
        exact FiniteField.pow_card_sub_one_eq_one (-1 : Fq) (neg_ne_zero.mpr one_ne_zero)
      simpa only [map_neg, map_one, map_pow] using congrArg (algebraMap Fq Fq2) h1
  let g₁ : Fq2 → Fq2 := fun x ↦ (X ^ r * B ^ (q - 1)).eval x
  let g₂ : Fq2 → Fq2 := fun x ↦ (X ^ r * (C ε * B.reflect n) ^ (q - 1)).eval x
  have hinv_bij : Set.BijOn (fun x : Fq2 ↦ x⁻¹) (muSet Fq Fq2) (muSet Fq Fq2) :=
    ⟨fun _ hx ↦ inv_mem_muSet_iff.mpr hx, fun _ _ _ _ h ↦ inv_injective h,
      fun x hx ↦ ⟨x⁻¹, inv_mem_muSet_iff.mpr hx, inv_inv x⟩⟩
  have hcomp_eq : ∀ x ∈ muSet Fq Fq2, g₂ x = g₁ x⁻¹ := fun x hx ↦ by
    have hx0 : x ≠ 0 := ne_zero_of_mem_muSet hx
    have hxq : x ^ q = x⁻¹ := pow_natCard_eq_inv_of_mem_muSet hx
    have hrefl : (B.reflect n).eval x = x ^ n * B.eval x⁻¹ := by
      have h1 := Polynomial.eval₂_inv_reflect_mul_pow B (RingHom.id Fq2) (inv_ne_zero hx0) hB
      simp only [eval₂_id, inv_inv] at h1
      rwa [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero n hx0), mul_comm] at h1
    simp only [g₂, g₁, eval_mul, eval_pow, eval_C, eval_X, mul_pow]
    rw [hε_qm1, one_mul, hrefl, mul_pow, pow_eq_pow_of_pow_eq_one_of_modEq hx hmod,
      pow_eq_pow_of_pow_eq_one_of_modEq (inv_mem_muSet_iff.mpr hx) hmod]
    have hpow_q : x ^ n * (x ^ n) ^ (q - 1) = (x ^ n) ^ q := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    calc x ^ n * ((x ^ n) ^ (q - 1) * (B.eval x⁻¹) ^ (q - 1))
        = (x ^ n * (x ^ n) ^ (q - 1)) * (B.eval x⁻¹) ^ (q - 1) := by ring
      _ = (x ^ n) ^ q * (B.eval x⁻¹) ^ (q - 1) := by rw [hpow_q]
      _ = (x ^ q) ^ n * (B.eval x⁻¹) ^ (q - 1) := by rw [pow_right_comm]
      _ = (x⁻¹) ^ n * (B.eval x⁻¹) ^ (q - 1) := by rw [hxq]
  exact ⟨fun h ↦ (h.comp hinv_bij).congr fun x hx ↦ (hcomp_eq x hx).symm,
    fun h ↦ (h.comp hinv_bij).congr fun x hx ↦ by
      change g₂ x⁻¹ = g₁ x; rw [hcomp_eq x⁻¹ (inv_mem_muSet_iff.mpr hx), inv_inv]⟩

end ZieveAndReciprocal

/-! ### 4. Möbius Bijections on $\mu_{q+1}$ and $\mathbb{P}^1(\mathbb{F}_q)$ -/

section MobiusBijections

private lemma bijOn_of_mapsTo_of_comp_eq_id {α β : Type*} {f : α → β} {g : β → α}
    {A : Set α} {B : Set β} (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B A)
    (hgf : g ∘ f = id) (hfg : f ∘ g = id) : Set.BijOn f A B :=
  ⟨hf, fun _ _ _ _ h ↦ by
    simpa only [← Function.comp_apply (f := g), hgf, id_eq] using congrArg g h,
   fun y hy ↦ ⟨g y, hg hy, congrFun hfg y⟩⟩

private lemma bijOn_symm_of_comp_eq_id {α β : Type*} {f : α → β} {g : β → α}
    {A : Set α} {B : Set β} (hf : Set.BijOn f A B)
    (hgf : g ∘ f = id) (hfg : f ∘ g = id) : Set.BijOn g B A :=
  bijOn_of_mapsTo_of_comp_eq_id (fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
    simpa only [← Function.comp_apply (f := g), hgf, id_eq] using hx) hf.mapsTo hfg hgf

private lemma frobenius_apply_eq_pow {Fq K : Type*} [Field Fq] [Fintype Fq] [Field K]
    [Algebra Fq K] (u : K) : FiniteField.frobeniusAlgHom Fq K u = u ^ Nat.card Fq := by
  rw [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]

private lemma frobenius_add_pow {Fq K : Type*} [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] (a b : K) : (a + b) ^ Nat.card Fq = a ^ Nat.card Fq + b ^ Nat.card Fq := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  simpa only [frobenius_apply_eq_pow] using map_add (FiniteField.frobeniusAlgHom Fq K) a b

private lemma frobenius_sub_pow {Fq K : Type*} [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] (a b : K) : (a - b) ^ Nat.card Fq = a ^ Nat.card Fq - b ^ Nat.card Fq := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  simpa only [frobenius_apply_eq_pow] using map_sub (FiniteField.frobeniusAlgHom Fq K) a b

private lemma mobius_rho_pow_eq_inv_of_conj {Fq K : Type*} [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] {v x v' x' : K} (hvq : v ^ Nat.card Fq = v')
    (hxq : x ^ Nat.card Fq = x') (hden : 1 * x + v ≠ 0) (hnum : v * x + 1 ≠ 0)
    (hden' : x' + v' ≠ 0)
    (hid : (v' * x' + 1) * (v * x + 1) = (x' + v') * (1 * x + v)) :
    ((v * x + 1) / (1 * x + v)) ^ (Nat.card Fq + 1) = 1 := by
  set y := (v * x + 1) / (1 * x + v); have hy0 : y ≠ 0 := div_ne_zero hnum hden
  have hyq : y ^ Nat.card Fq = y⁻¹ := by
    dsimp only [y]; rw [one_mul] at hid ⊢
    rw [div_pow, frobenius_add_pow, frobenius_add_pow, mul_pow, one_pow, hvq, hxq,
      inv_div, div_eq_div_iff hden' hnum, mul_comm (x + v) (x' + v')]; exact hid
  rw [pow_succ, hyq, inv_mul_cancel₀ hy0]

private lemma mobius_muSet_den_ne_zero {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2]
    [Algebra Fq Fq2] {α β : Fq2} (hne : α ^ (Nat.card Fq + 1) ≠ β ^ (Nat.card Fq + 1))
    {x : Fq2} (hx : x ∈ muSet Fq Fq2) : α * x + β ≠ 0 := fun h0 ↦ hne (by
  rw [show β = -α * x by linear_combination h0, mul_pow, neg_eq_neg_one_mul, mul_pow,
    neg_one_pow_natCard_add_one Fq Fq2, one_mul, hx, mul_one])

private lemma mobius_muSet_mapsTo {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2]
    [Algebra Fq Fq2] (hdeg : Module.finrank Fq Fq2 = 2) {α β : Fq2}
    (hne : α ^ (Nat.card Fq + 1) ≠ β ^ (Nat.card Fq + 1)) :
    Set.MapsTo (fun x : Fq2 ↦ (β ^ Nat.card Fq * x + α ^ Nat.card Fq) / (α * x + β))
      (muSet Fq Fq2) (muSet Fq Fq2) := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Finite Fq2 := Module.finite_of_finite Fq
  have _ : Algebra.IsQuadraticExtension Fq Fq2 := ⟨hdeg⟩
  have hα_qq : (α ^ Nat.card Fq) ^ Nat.card Fq = α := TauCeti.FiniteField.pow_natCard_pow_natCard α
  have hβ_qq : (β ^ Nat.card Fq) ^ Nat.card Fq = β := TauCeti.FiniteField.pow_natCard_pow_natCard β
  intro x hx; have hx0 : x ≠ 0 := ne_zero_of_mem_muSet hx
  have hxq : x ^ Nat.card Fq = x⁻¹ := pow_natCard_eq_inv_of_mem_muSet hx
  have hden : α * x + β ≠ 0 := mobius_muSet_den_ne_zero hne hx
  have hpow_num : (β ^ Nat.card Fq * x + α ^ Nat.card Fq) ^ Nat.card Fq = x⁻¹ * (α * x + β) := by
    rw [frobenius_add_pow, mul_pow, hβ_qq, hα_qq, hxq]; field_simp [hx0]; ring
  have hpow_den : (α * x + β) ^ Nat.card Fq = x⁻¹ * (β ^ Nat.card Fq * x + α ^ Nat.card Fq) := by
    rw [frobenius_add_pow, mul_pow, hxq]; field_simp [hx0]; ring
  have hnum : β ^ Nat.card Fq * x + α ^ Nat.card Fq ≠ 0 := fun h0 ↦
    mul_ne_zero (inv_ne_zero hx0) hden (by rw [← hpow_num, h0, zero_pow Nat.card_pos.ne'])
  set y := (β ^ Nat.card Fq * x + α ^ Nat.card Fq) / (α * x + β)
  have hyq : y ^ Nat.card Fq = y⁻¹ := by
    rw [div_pow, hpow_num, hpow_den, inv_div]; field_simp [hx0, hnum, hden]
  rw [mem_muSet, pow_succ, hyq, inv_mul_cancel₀ (div_ne_zero hnum hden)]

/-- Projective Möbius permutation on $\mu_{q+1}$: if $\alpha, \beta \in F_{q^2}$ satisfy
$\alpha^{q+1} \neq \beta^{q+1}$, then $(\beta^q X + \alpha^q) / (\alpha X + \beta)$ permutes
`muP1Set Fq Fq2`. -/
theorem mobius_perm_muSet
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {α β : Fq2}
    (hne : α ^ (Nat.card Fq + 1) ≠ β ^ (Nat.card Fq + 1)) :
    Set.BijOn (evalP1 (RatFunc.mobiusOf (β ^ Nat.card Fq) (α ^ Nat.card Fq) α β))
      (muP1Set Fq Fq2) (muP1Set Fq Fq2) := by
  classical
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Finite Fq2 := Module.finite_of_finite Fq
  have hdet : β ^ Nat.card Fq * β - α ^ Nat.card Fq * α ≠ 0 := by
    rw [← pow_succ, ← pow_succ]; exact sub_ne_zero.mpr hne.symm
  refine bijOn_of_mapsTo_of_injOn_of_finite ?_ (evalP1_mobiusOf_bijective hdet).1.injOn
  rintro (none | x) hx
  · simp at hx
  · rw [some_mem_muP1Set_iff] at hx
    simp only [evalP1_mobiusOf hdet, mobius_muSet_den_ne_zero hne hx, ↓reduceIte,
      some_mem_muP1Set_iff]
    exact mobius_muSet_mapsTo hdeg hne hx

/-- Elementwise Möbius permutation on $\mu_{q+1}$: if $\alpha, \beta \in F_{q^2}$ satisfy
$\alpha^{q+1} \neq \beta^{q+1}$, then $x \mapsto (\beta^q x + \alpha^q) / (\alpha x + \beta)$
permutes $\mu_{q+1}$. -/
theorem mobius_perm_muSet_elem
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {α β : Fq2}
    (hne : α ^ (Nat.card Fq + 1) ≠ β ^ (Nat.card Fq + 1)) :
    Set.BijOn (fun x : Fq2 ↦ (β ^ Nat.card Fq * x + α ^ Nat.card Fq) / (α * x + β))
      (muSet Fq Fq2) (muSet Fq Fq2) := by
  classical
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Finite Fq2 := Module.finite_of_finite Fq
  have hdet : β ^ Nat.card Fq * β - α ^ Nat.card Fq * α ≠ 0 := by
    rw [← pow_succ, ← pow_succ]; exact sub_ne_zero.mpr hne.symm
  refine bijOn_of_mapsTo_of_injOn_of_finite (mobius_muSet_mapsTo hdeg hne) fun x₁ hx₁ x₂ hx₂ heq ↦
    Option.some.inj ((evalP1_mobiusOf_bijective hdet).1 (by
      simp only [evalP1_mobiusOf hdet, mobius_muSet_den_ne_zero hne hx₁,
        mobius_muSet_den_ne_zero hne hx₂, ↓reduceIte, heq]))

/-- Möbius bijection from $\mu_{q+1}$ onto $\mathbb{P}^1(F_q)$: if $\alpha \in F_{q^2} \setminus
F_q$ and $\beta \in \mu_{q+1}$, then $(\alpha X + \beta \alpha^q) / (X + \beta)$ maps
`muP1Set Fq Fq2` bijectively onto `P1Range Fq Fq2`. -/
theorem mobius_bijOn_mu_to_P1
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {α β : Fq2}
    (hα : α ∉ Set.range (algebraMap Fq Fq2)) (hβ : β ∈ muSet Fq Fq2) :
    Set.BijOn (evalP1 (RatFunc.mobiusOf α (β * α ^ Nat.card Fq) 1 β))
      (muP1Set Fq Fq2) (P1Range Fq Fq2) := by
  classical
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Finite Fq2 := Module.finite_of_finite Fq
  have _ : Algebra.IsQuadraticExtension Fq Fq2 := ⟨hdeg⟩
  have hα_qq : (α ^ Nat.card Fq) ^ Nat.card Fq = α := TauCeti.FiniteField.pow_natCard_pow_natCard α
  have hβ0 : β ≠ 0 := ne_zero_of_mem_muSet hβ
  have hβq : β ^ Nat.card Fq = β⁻¹ := pow_natCard_eq_inv_of_mem_muSet hβ
  have hαq_ne : α ^ Nat.card Fq ≠ α :=
    mt (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap α).mp hα
  have hdet : α * β - β * α ^ Nat.card Fq * 1 ≠ 0 := by
    rw [show α * β - β * α ^ Nat.card Fq * 1 = β * (α - α ^ Nat.card Fq) by ring]
    exact mul_ne_zero hβ0 (sub_ne_zero.mpr hαq_ne.symm)
  refine ⟨?_, (evalP1_mobiusOf_bijective hdet).1.injOn, ?_⟩
  · rintro (none | x) hx
    · simp at hx
    · rw [some_mem_muP1Set_iff] at hx; have hx0 : x ≠ 0 := ne_zero_of_mem_muSet hx
      have hxq : x ^ Nat.card Fq = x⁻¹ := pow_natCard_eq_inv_of_mem_muSet hx
      simp only [evalP1_mobiusOf hdet]; split_ifs with hden
      · exact none_mem_P1Range Fq Fq2
      · rw [some_mem_P1Range_iff,
          ← TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap]
        rw [one_mul] at hden ⊢; have hden' : β + x ≠ 0 := by rwa [add_comm]
        rw [div_pow, frobenius_add_pow, frobenius_add_pow, mul_pow, mul_pow, hα_qq, hxq, hβq]
        field_simp [hx0, hβ0, hden, hden']; ring
  · rintro (none | y) hy
    · refine ⟨some (-β), some_mem_muP1Set (neg_mem_muSet_iff.mpr hβ), ?_⟩
      simp only [evalP1_mobiusOf hdet]; split_ifs with h0
      · rfl
      · exact absurd (by ring : (1 : Fq2) * (-β) + β = 0) h0
    · rw [some_mem_P1Range_iff] at hy
      have hyq : y ^ Nat.card Fq = y :=
        (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap y).mpr hy
      have hα_sub_y : α - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hα (h ▸ hy)
      have hy_sub_αq : y - α ^ Nat.card Fq ≠ 0 := sub_ne_zero.mpr fun h ↦
        TauCeti.FiniteField.pow_natCard_notMem_range_algebraMap hα (h ▸ hy)
      set x := β * (y - α ^ Nat.card Fq) / (α - y)
      have hx_mem : x ∈ muSet Fq Fq2 := by
        have hx0 : x ≠ 0 := div_ne_zero (mul_ne_zero hβ0 hy_sub_αq) hα_sub_y
        have hden1 : α ^ Nat.card Fq - y ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hy_sub_αq
        have hxq : x ^ Nat.card Fq = x⁻¹ := by
          dsimp only [x]
          rw [div_pow, mul_pow, frobenius_sub_pow, frobenius_sub_pow, hβq, hyq, hα_qq, inv_div,
            div_eq_div_iff hden1 (mul_ne_zero hβ0 hy_sub_αq)]; field_simp [hβ0]; ring
        rw [mem_muSet, pow_succ, hxq, inv_mul_cancel₀ hx0]
      refine ⟨some x, some_mem_muP1Set hx_mem, ?_⟩
      have hden' : (1 : Fq2) * x + β = β * (α - α ^ Nat.card Fq) / (α - y) := by
        dsimp only [x]; rw [one_mul, div_add' _ _ _ hα_sub_y]; congr 1; ring
      have hnum' : α * x + β * α ^ Nat.card Fq = y * (β * (α - α ^ Nat.card Fq)) / (α - y) := by
        dsimp only [x]; rw [mul_div_assoc', div_add' _ _ _ hα_sub_y]; congr 1; ring
      have hden : (1 : Fq2) * x + β ≠ 0 :=
        hden' ▸ div_ne_zero (mul_ne_zero hβ0 (sub_ne_zero.mpr hαq_ne.symm)) hα_sub_y
      simp only [evalP1_mobiusOf hdet, hden, ↓reduceIte]
      rw [hnum', hden', div_div_div_cancel_right₀ hα_sub_y,
        mul_div_cancel_right₀ y (mul_ne_zero hβ0 (sub_ne_zero.mpr hαq_ne.symm))]

private lemma mobius_rho_natDegree {K : Type*} [Field K] {v : K} (hv : v ^ 2 ≠ 1) :
    max (RatFunc.mobiusOf v 1 1 v).num.natDegree (RatFunc.mobiusOf v 1 1 v).denom.natDegree =
      1 := by
  let p : K[X] := Polynomial.C v * Polynomial.X + 1; let q : K[X] := Polynomial.X + Polynomial.C v
  have h1v : (1 - v ^ 2 : K) ≠ 0 := sub_ne_zero.mpr hv.symm
  have hpq : IsCoprime p q := ⟨Polynomial.C (1 - v ^ 2)⁻¹, Polynomial.C (-v * (1 - v ^ 2)⁻¹), by
    rw [show Polynomial.C (1 - v ^ 2)⁻¹ * p + Polynomial.C (-v * (1 - v ^ 2)⁻¹) * q =
        Polynomial.C (1 - v ^ 2)⁻¹ * (1 - Polynomial.C v ^ 2) by
        simp only [p, q, C_neg, C_mul]; ring,
      ← C_pow, ← C_1, ← C_sub, ← C_mul, inv_mul_cancel₀ h1v, C_1]⟩
  obtain ⟨hnum, hdenom⟩ := (RatFunc.num_eq_and_denom_eq_iff_eq_div hpq (monic_X_add_C v)).mpr
    (by simp [RatFunc.mobiusOf_def, p, q] :
      RatFunc.mobiusOf v 1 1 v = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)
  have hdeg_p : p.natDegree ≤ 1 := (natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le v _).trans (by simp)) (by simp))
  rw [hnum, hdenom, natDegree_X_add_C]; omega

private lemma mobiusAutOf_rho_eta_eq_X {K : Type*} [Field K] {v : K} (hv : v ^ 2 ≠ 1)
    (hρ : v * v - 1 * 1 ≠ 0) :
    RatFunc.mobiusAutOf hρ (RatFunc.mobiusOf (-v) 1 1 (-v)) = RatFunc.X := by
  rw [RatFunc.mobiusAutOf_mobiusOf, show (-v) * v + 1 * 1 = 1 - v ^ 2 by ring,
    show (-v) * 1 + 1 * v = (0 : K) by ring, show (1 : K) * v + (-v) * 1 = 0 by ring,
    show (1 : K) * 1 + (-v) * v = 1 - v ^ 2 by ring]
  have h1v : (1 - v ^ 2 : K) ≠ 0 := sub_ne_zero.mpr hv.symm
  exact (RatFunc.mobiusOf_eq_X_iff (by simpa using mul_ne_zero h1v h1v)).mpr ⟨rfl, rfl, rfl⟩

private lemma mobius_eta_eq_adjugate {K : Type*} [Field K] (v : K) :
    RatFunc.mobiusOf (-v) 1 1 (-v) = RatFunc.mobiusOf v (-1) (-1) v := by
  simp only [RatFunc.mobiusOf_def]
  rw [show RatFunc.C (-v) * RatFunc.X + RatFunc.C (1 : K) = (-1 : RatFunc K) *
      (RatFunc.C v * RatFunc.X + RatFunc.C (-1)) by simp only [map_neg, map_one]; ring,
    show RatFunc.C (1 : K) * RatFunc.X + RatFunc.C (-v) = (-1 : RatFunc K) *
      (RatFunc.C (-1) * RatFunc.X + RatFunc.C v) by simp only [map_neg, map_one]; ring,
    mul_div_mul_left _ _ (neg_ne_zero.mpr one_ne_zero)]

private lemma mobius_rho_mapsTo_of_mem_range {Fq K : Type*} [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] {v : K} (hv_range : v ∈ Set.range (algebraMap Fq K)) (hv2 : v ^ 2 ≠ 1) :
    Set.MapsTo (evalP1 (RatFunc.mobiusOf v 1 1 v)) (P1Range Fq K) (P1Range Fq K) ∧
      Set.MapsTo (evalP1 (RatFunc.mobiusOf v 1 1 v)) (muP1Set Fq K) (muP1Set Fq K) := by
  classical
  have hρ : v * v - 1 * 1 ≠ 0 := sub_ne_zero.mpr (by simpa [sq] using hv2); refine ⟨?_, ?_⟩
  · obtain ⟨v₀, rfl⟩ := hv_range; rintro (none | x) hx
    · simp [evalP1_mobiusOf hρ]
    · obtain ⟨x₀, rfl⟩ := (some_mem_P1Range_iff x).mp hx
      simp only [evalP1_mobiusOf hρ]; split_ifs with hden
      · exact none_mem_P1Range Fq K
      · rw [show (algebraMap Fq K v₀ * algebraMap Fq K x₀ + 1) / (1 * algebraMap Fq K x₀ +
            algebraMap Fq K v₀) = algebraMap Fq K ((v₀ * x₀ + 1) / (x₀ + v₀)) by
          simp only [map_div₀, map_add, map_mul, map_one, one_mul]]
        exact some_algebraMap_mem_P1Range _
  · have hvq : v ^ Nat.card Fq = v :=
      (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap v).mpr hv_range
    rintro (none | x) hx
    · simp at hx
    · rw [some_mem_muP1Set_iff] at hx; have hx0 : x ≠ 0 := ne_zero_of_mem_muSet hx
      have hxq : x ^ Nat.card Fq = x⁻¹ := pow_natCard_eq_inv_of_mem_muSet hx
      have hden : (1 : K) * x + v ≠ 0 := fun h0 ↦ hv2 (by
        have h1 : (-v) ^ (Nat.card Fq + 1) = 1 :=
          (show x = -v by linear_combination h0) ▸ hx
        calc v ^ 2 = v ^ Nat.card Fq * v := by rw [hvq, sq]
          _ = v ^ (Nat.card Fq + 1) := (pow_succ v _).symm
          _ = (-1 : K) ^ (Nat.card Fq + 1) * v ^ (Nat.card Fq + 1) := by
            rw [neg_one_pow_natCard_add_one Fq K, one_mul]
          _ = 1 := by rw [← mul_pow, neg_one_mul]; exact h1)
      have hnum : v * x + 1 ≠ 0 := fun h0 ↦ hv2 (by
        calc v ^ 2 = v ^ Nat.card Fq * v := by rw [hvq, sq]
          _ = (v * x) ^ (Nat.card Fq + 1) := by
            rw [← pow_succ, mul_pow, (hx : x ^ (Nat.card Fq + 1) = 1), mul_one]
          _ = 1 := by rw [show v * x = -1 by linear_combination h0,
            neg_one_pow_natCard_add_one Fq K])
      have hden' : x⁻¹ + v ≠ 0 := fun h0 ↦ hnum (by
        rw [show v * x + 1 = x * (x⁻¹ + v) by rw [mul_add, mul_inv_cancel₀ hx0, mul_comm, add_comm],
          h0, mul_zero])
      simp only [evalP1_mobiusOf hρ, hden, ↓reduceIte, some_mem_muP1Set_iff]
      exact mobius_rho_pow_eq_inv_of_conj hvq hxq hden hnum hden' (by field_simp [hx0]; ring)

private lemma mobius_rho_mapsTo_of_mem_muSet {Fq K : Type*} [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] {v : K} (hv_mu : v ∈ muSet Fq K) (hv2 : v ^ 2 ≠ 1) :
    Set.MapsTo (evalP1 (RatFunc.mobiusOf v 1 1 v)) (P1Range Fq K) (muP1Set Fq K) ∧
      Set.MapsTo (evalP1 (RatFunc.mobiusOf v 1 1 v)) (muP1Set Fq K) (P1Range Fq K) := by
  classical
  have hρ : v * v - 1 * 1 ≠ 0 := sub_ne_zero.mpr (by simpa [sq] using hv2)
  have hv0 : v ≠ 0 := ne_zero_of_mem_muSet hv_mu
  have hvq : v ^ Nat.card Fq = v⁻¹ := pow_natCard_eq_inv_of_mem_muSet hv_mu
  have hv_not_mem : v ∉ Set.range (algebraMap Fq K) := notMem_range_of_mem_muSet hv_mu hv2
  refine ⟨?_, ?_⟩
  · rintro (none | x) hx
    · simp only [evalP1_mobiusOf hρ, one_ne_zero, ↓reduceIte, div_one, some_mem_muP1Set_iff]
      exact hv_mu
    · rw [some_mem_P1Range_iff] at hx; obtain ⟨x₀, rfl⟩ := hx
      have hxq : (algebraMap Fq K x₀) ^ Nat.card Fq = algebraMap Fq K x₀ :=
        (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap _).mpr ⟨x₀, rfl⟩
      have hden : (1 : K) * algebraMap Fq K x₀ + v ≠ 0 := fun h0 ↦
        hv_not_mem ⟨-x₀, by simp [show v = -algebraMap Fq K x₀ by linear_combination h0]⟩
      have hnum : v * algebraMap Fq K x₀ + 1 ≠ 0 := fun h0 ↦ by
        by_cases hx0 : (algebraMap Fq K x₀) = 0
        · rw [hx0, mul_zero, zero_add] at h0; exact one_ne_zero h0
        · refine hv_not_mem ⟨-x₀⁻¹, ?_⟩; simp only [map_neg, map_inv₀]
          exact (mul_right_cancel₀ hx0
            (by rw [neg_mul, inv_mul_cancel₀ hx0]; linear_combination h0)).symm
      have hden' : algebraMap Fq K x₀ + v⁻¹ ≠ 0 := fun h0 ↦ hnum (by
        rw [show v * algebraMap Fq K x₀ + 1 = v * (algebraMap Fq K x₀ + v⁻¹) by
          rw [mul_add, mul_inv_cancel₀ hv0], h0, mul_zero])
      simp only [evalP1_mobiusOf hρ, hden, ↓reduceIte, some_mem_muP1Set_iff]
      exact mobius_rho_pow_eq_inv_of_conj hvq hxq hden hnum hden' (by field_simp [hv0])
  · rintro (none | x) hx
    · simp at hx
    · rw [some_mem_muP1Set_iff] at hx; have hx0 : x ≠ 0 := ne_zero_of_mem_muSet hx
      have hxq : x ^ Nat.card Fq = x⁻¹ := pow_natCard_eq_inv_of_mem_muSet hx
      simp only [evalP1_mobiusOf hρ]; split_ifs with hden
      · exact none_mem_P1Range Fq K
      · rw [some_mem_P1Range_iff,
          ← TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap]
        rw [one_mul] at hden ⊢; have hden' : v + x ≠ 0 := by rwa [add_comm]
        rw [div_pow, frobenius_add_pow, frobenius_add_pow, mul_pow, one_pow, hvq, hxq]
        field_simp [hv0, hx0, hden, hden']; ring

private lemma mobius_rho_eta_general {Fq K : Type*} [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] {v : K} (hv : v ^ 2 ≠ 1) :
    let ρ : RatFunc K := RatFunc.mobiusOf v 1 1 v
    let η : RatFunc K := RatFunc.mobiusOf (-v) 1 1 (-v)
    have hρ : v * v - 1 * 1 ≠ 0 := sub_ne_zero.mpr (by simpa [sq] using hv)
    have hη : (-v) * (-v) - 1 * 1 ≠ 0 := sub_ne_zero.mpr (by simpa [sq] using hv)
    (max ρ.num.natDegree ρ.denom.natDegree = 1 ∧
      max η.num.natDegree η.denom.natDegree = 1) ∧
    (RatFunc.mobiusAutOf hρ η = RatFunc.X ∧ RatFunc.mobiusAutOf hη ρ = RatFunc.X ∧
      evalP1 η ∘ evalP1 ρ = id ∧ evalP1 ρ ∘ evalP1 η = id) ∧
    (v ∈ Set.range (algebraMap Fq K) →
      Set.BijOn (evalP1 ρ) (P1Range Fq K) (P1Range Fq K) ∧
      Set.BijOn (evalP1 ρ) (muP1Set Fq K) (muP1Set Fq K)) ∧
    (v ^ (Nat.card Fq + 1) = 1 →
      Set.BijOn (evalP1 ρ) (P1Range Fq K) (muP1Set Fq K) ∧
      Set.BijOn (evalP1 ρ) (muP1Set Fq K) (P1Range Fq K)) := by
  intro ρ η hρ hη; have hnv : (-v) ^ 2 ≠ 1 := by simpa using hv
  have heta_comp_rho : evalP1 η ∘ evalP1 ρ = id := funext fun z ↦ by
    simpa only [Function.comp_apply, id_eq, η, ρ, mobius_eta_eq_adjugate] using
      evalP1_mobiusOf_comp_inv hρ z
  have hrho_comp_eta : evalP1 ρ ∘ evalP1 η = id := funext fun z ↦ by
    dsimp only [Function.comp_apply, id_eq, η, ρ]
    rw [show RatFunc.mobiusOf v 1 1 v = RatFunc.mobiusOf (-v) (-1) (-1) (-v) by
      rw [← mobius_eta_eq_adjugate (-v), neg_neg]]
    exact evalP1_mobiusOf_comp_inv hη z
  refine ⟨⟨mobius_rho_natDegree hv, mobius_rho_natDegree hnv⟩,
    ⟨mobiusAutOf_rho_eta_eq_X hv hρ, ?_, heta_comp_rho, hrho_comp_eta⟩, ?_, ?_⟩
  · simpa using mobiusAutOf_rho_eta_eq_X hnv hη
  · rintro ⟨v₀, rfl⟩
    have h1 := mobius_rho_mapsTo_of_mem_range ⟨v₀, rfl⟩ hv
    have h2 := mobius_rho_mapsTo_of_mem_range ⟨-v₀, map_neg (algebraMap Fq K) v₀⟩ hnv
    exact ⟨bijOn_of_mapsTo_of_comp_eq_id h1.1 h2.1 heta_comp_rho hrho_comp_eta,
      bijOn_of_mapsTo_of_comp_eq_id h1.2 h2.2 heta_comp_rho hrho_comp_eta⟩
  · intro hv_mu; have h1 := mobius_rho_mapsTo_of_mem_muSet (hv_mu : v ∈ muSet Fq K) hv
    have h2 := mobius_rho_mapsTo_of_mem_muSet (neg_mem_muSet_iff.mpr hv_mu) hnv
    exact ⟨bijOn_of_mapsTo_of_comp_eq_id h1.1 h2.2 heta_comp_rho hrho_comp_eta,
      bijOn_of_mapsTo_of_comp_eq_id h1.2 h2.1 heta_comp_rho hrho_comp_eta⟩

/-- **Möbius involution pair and bijections**: for $v \in \overline{\mathbb{F}}_q$ with
$v^2 \neq 1$, $\rho(X) = (v X + 1) / (X + v)$ and $\eta(X) = (-v X + 1) / (X - v)$ are
degree-$1$ rational functions inverse under substitution and on $\mathbb{P}^1$, permuting both
$\mathbb{P}^1(\mathbb{F}_q)$ and $\mu_{q+1}$ when $v \in \mathbb{F}_q$, and exchanging
$\mathbb{P}^1(\mathbb{F}_q)$ and $\mu_{q+1}$ when $v \in \mu_{q+1}$. -/
theorem mobius_rho_eta_inverse_and_bijections
    {Fq : Type*} [Field Fq] [Finite Fq] {v : AlgebraicClosure Fq} (hv : v ^ 2 ≠ 1) :
    let ρ : RatFunc (AlgebraicClosure Fq) := RatFunc.mobiusOf v 1 1 v
    let η : RatFunc (AlgebraicClosure Fq) := RatFunc.mobiusOf (-v) 1 1 (-v)
    have hρ : v * v - 1 * 1 ≠ 0 := sub_ne_zero.mpr (by simpa [sq] using hv)
    have hη : (-v) * (-v) - 1 * 1 ≠ 0 := sub_ne_zero.mpr (by simpa [sq] using hv)
    (max ρ.num.natDegree ρ.denom.natDegree = 1 ∧
      max η.num.natDegree η.denom.natDegree = 1) ∧
    (RatFunc.mobiusAutOf hρ η = RatFunc.X ∧ RatFunc.mobiusAutOf hη ρ = RatFunc.X ∧
      evalP1 η ∘ evalP1 ρ = id ∧ evalP1 ρ ∘ evalP1 η = id) ∧
    (v ∈ Set.range (algebraMap Fq (AlgebraicClosure Fq)) →
      Set.BijOn (evalP1 ρ) (P1Range Fq (AlgebraicClosure Fq))
        (P1Range Fq (AlgebraicClosure Fq)) ∧
      Set.BijOn (evalP1 ρ) (muP1Set Fq (AlgebraicClosure Fq))
        (muP1Set Fq (AlgebraicClosure Fq))) ∧
    (v ^ (Nat.card Fq + 1) = 1 →
      Set.BijOn (evalP1 ρ) (P1Range Fq (AlgebraicClosure Fq))
        (muP1Set Fq (AlgebraicClosure Fq)) ∧
      Set.BijOn (evalP1 ρ) (muP1Set Fq (AlgebraicClosure Fq))
        (P1Range Fq (AlgebraicClosure Fq))) :=
  mobius_rho_eta_general (Fq := Fq) hv

/-- Transport of the Möbius involution pair and bijections to any quadratic extension
$F_{q^2} / F_q$. -/
theorem mobius_rho_eta_bijections_fq2
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {v : Fq2} (hv : v ^ 2 ≠ 1) :
    let ρ : RatFunc Fq2 := RatFunc.mobiusOf v 1 1 v
    let η : RatFunc Fq2 := RatFunc.mobiusOf (-v) 1 1 (-v)
    (evalP1 η ∘ evalP1 ρ = id ∧ evalP1 ρ ∘ evalP1 η = id) ∧
    (v ∈ Set.range (algebraMap Fq Fq2) →
      Set.BijOn (evalP1 ρ) (P1Range Fq Fq2) (P1Range Fq Fq2) ∧
      Set.BijOn (evalP1 ρ) (muP1Set Fq Fq2) (muP1Set Fq Fq2)) ∧
    (v ^ (Nat.card Fq + 1) = 1 →
      Set.BijOn (evalP1 ρ) (P1Range Fq Fq2) (muP1Set Fq Fq2) ∧
      Set.BijOn (evalP1 ρ) (muP1Set Fq Fq2) (P1Range Fq Fq2)) := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  obtain ⟨_, ⟨_, _, h1, h2⟩, h3, h4⟩ := mobius_rho_eta_general (Fq := Fq) (K := Fq2) hv
  exact ⟨⟨h1, h2⟩, h3, h4⟩

private lemma pow_natDegree_le_and_coeff_of_natDegree_le_one {K : Type*} [CommRing K]
    (p : K[X]) (hp : p.natDegree ≤ 1) (n : ℕ) :
    (p ^ n).natDegree ≤ n ∧ (p ^ n).coeff n = (p.coeff 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨(by rw [pow_succ]; exact (natDegree_mul_le).trans (by omega)), ?_⟩
    rw [pow_succ, coeff_mul]
    have hsum : ∑ x ∈ Finset.antidiagonal (n + 1), (p ^ n).coeff x.1 * p.coeff x.2 =
        (p ^ n).coeff n * p.coeff 1 := by
      refine Finset.sum_eq_single (n, 1) (fun ⟨i, j⟩ hij hne ↦ ?_)
        (fun h ↦ absurd (Finset.mem_antidiagonal.mpr rfl : (n, 1) ∈ Finset.antidiagonal (n + 1)) h)
      rw [Finset.mem_antidiagonal] at hij; dsimp only at hij ⊢
      by_cases hi : n < i
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ih.1 hi), zero_mul]
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp
          (by by_contra hj'; exact hne (Prod.ext (by omega) (by omega)) : 1 < j)), mul_zero]
    rw [hsum, ih.2, pow_succ]

private lemma evalP1_conj_X_pow {K : Type*} [Field K] {v : K} (hv2 : v ^ 2 ≠ 1)
    {n : ℕ} (hn : 0 < n) :
    let ρ : RatFunc K := RatFunc.mobiusOf v 1 1 v
    let g : RatFunc K := (-RatFunc.C v * ρ ^ n + 1) / (ρ ^ n - RatFunc.C v)
    evalP1 g =
      evalP1 (RatFunc.mobiusOf (-v) 1 1 (-v)) ∘
        evalP1 ((RatFunc.X : RatFunc K) ^ n) ∘ evalP1 ρ := by
  classical
  intro ρ g; let η : RatFunc K := RatFunc.mobiusOf (-v) 1 1 (-v)
  have hρ : v * v - 1 * 1 ≠ 0 := sub_ne_zero.mpr (by simpa [sq] using hv2)
  have hη : (-v) * (-v) - 1 * 1 ≠ 0 := sub_ne_zero.mpr (by simpa [sq] using hv2)
  have hv2_sub : (v ^ 2 - 1 : K) ≠ 0 := sub_ne_zero.mpr hv2
  have h1_sub_v2 : (1 - v ^ 2 : K) ≠ 0 := sub_ne_zero.mpr hv2.symm
  let A : K[X] := Polynomial.C v * Polynomial.X + 1; let B : K[X] := Polynomial.X + Polynomial.C v
  let Ng : K[X] := -Polynomial.C v * A ^ n + B ^ n; let Dg : K[X] := A ^ n - Polynomial.C v * B ^ n
  have hAnBn : IsCoprime (A ^ n) (B ^ n) := IsCoprime.pow ⟨Polynomial.C (1 - v ^ 2)⁻¹,
    Polynomial.C (-v * (1 - v ^ 2)⁻¹), by
      rw [show Polynomial.C (1 - v ^ 2)⁻¹ * A + Polynomial.C (-v * (1 - v ^ 2)⁻¹) * B =
          Polynomial.C (1 - v ^ 2)⁻¹ * (1 - Polynomial.C v ^ 2) by
          simp only [A, B, C_neg, C_mul]; ring,
        ← C_pow, ← C_1, ← C_sub, ← C_mul, inv_mul_cancel₀ h1_sub_v2, C_1]⟩
  have hNgDg : IsCoprime Ng Dg := by
    obtain ⟨u₁, u₂, hu⟩ := hAnBn
    exact ⟨Polynomial.C (v ^ 2 - 1)⁻¹ * (-Polynomial.C v * u₁ - u₂),
      Polynomial.C (v ^ 2 - 1)⁻¹ * (-u₁ - Polynomial.C v * u₂), by
      rw [show Polynomial.C (v ^ 2 - 1)⁻¹ * (-Polynomial.C v * u₁ - u₂) * Ng +
          Polynomial.C (v ^ 2 - 1)⁻¹ * (-u₁ - Polynomial.C v * u₂) * Dg =
          Polynomial.C (v ^ 2 - 1)⁻¹ * (Polynomial.C v ^ 2 - 1) * (u₁ * A ^ n + u₂ * B ^ n) by
          simp only [Ng, Dg]; ring,
        ← C_pow, ← C_1, ← C_sub, ← C_mul, inv_mul_cancel₀ hv2_sub, C_1, one_mul, hu]⟩
  have hB_monic : B.Monic := monic_X_add_C v
  have hDg_ne : Dg ≠ 0 := fun h0 ↦ by
    obtain ⟨u₁, u₂, hu⟩ := hAnBn
    have hdeg_le := natDegree_le_of_dvd ⟨u₁ * Polynomial.C v + u₂, by
      calc 1 = u₁ * A ^ n + u₂ * B ^ n := hu.symm
        _ = B ^ n * (u₁ * Polynomial.C v + u₂) := by rw [sub_eq_zero.mp h0]; ring⟩ one_ne_zero
    rw [hB_monic.natDegree_pow, natDegree_X_add_C, mul_one, natDegree_one] at hdeg_le; omega
  have hg_eq : g = algebraMap K[X] (RatFunc K) Ng / algebraMap K[X] (RatFunc K) Dg := by
    let aR := algebraMap K[X] (RatFunc K) A; let bR := algebraMap K[X] (RatFunc K) B
    have hbRn_ne : bR ^ n ≠ 0 := pow_ne_zero n (RatFunc.algebraMap_ne_zero hB_monic.ne_zero)
    change (-RatFunc.C v * ρ ^ n + 1) / (ρ ^ n - RatFunc.C v) = _
    rw [show ρ = aR / bR by simp [ρ, RatFunc.mobiusOf_def, aR, bR, A, B],
      show algebraMap K[X] (RatFunc K) Ng = -RatFunc.C v * aR ^ n + bR ^ n by simp [Ng, aR, bR],
      show algebraMap K[X] (RatFunc K) Dg = aR ^ n - RatFunc.C v * bR ^ n by simp [Dg, aR, bR],
      div_pow]; field_simp [hbRn_ne]
  have hAn_prop := pow_natDegree_le_and_coeff_of_natDegree_le_one A
    ((natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le v _).trans (by simp)) (by simp))) n
  have hBn_prop := pow_natDegree_le_and_coeff_of_natDegree_le_one B (natDegree_X_add_C v).le n
  have hA_c1 : A.coeff 1 = v := by simp [A, Polynomial.coeff_one]
  have hB_c1 : B.coeff 1 = 1 := (natDegree_X_add_C v) ▸ hB_monic.coeff_natDegree
  have hNg_deg : Ng.natDegree ≤ n := by
    rw [show Ng = Polynomial.C (-v) * A ^ n + B ^ n by dsimp only [Ng]; rw [map_neg, neg_mul]]
    exact (natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le (-v) _).trans hAn_prop.1) hBn_prop.1)
  have hDg_deg : Dg.natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le hAn_prop.1 ((natDegree_C_mul_le v _).trans hBn_prop.1))
  have hNg_cn : Ng.coeff n = -v * v ^ n + 1 := by
    simp [Ng, hAn_prop.2, hA_c1, hBn_prop.2, hB_c1]
  have hDg_cn : Dg.coeff n = v ^ n - v := by
    simp [Dg, hAn_prop.2, hA_c1, hBn_prop.2, hB_c1]
  have hmax_deg : max Ng.natDegree Dg.natDegree = n := by
    refine le_antisymm (max_le hNg_deg hDg_deg) ?_; by_cases hvn : v ^ n - v = 0
    · exact le_trans (le_natDegree_of_ne_zero (by
        rw [hNg_cn, sub_eq_zero.mp hvn, show -v * v + 1 = 1 - v ^ 2 by ring]; exact h1_sub_v2))
        (le_max_left _ _)
    · exact le_trans (le_natDegree_of_ne_zero (hDg_cn ▸ hvn)) (le_max_right _ _)
  funext z; rw [hg_eq, evalP1_div_of_isCoprime hNgDg hDg_ne z]; cases z with
  | none =>
    simp only [ρ, hmax_deg, hNg_cn, hDg_cn, Function.comp_apply, evalP1_mobiusOf hρ, one_ne_zero,
      ↓reduceIte, div_one, evalP1_X_pow, hn.ne', Option.map_some, evalP1_mobiusOf hη, one_mul]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (by linear_combination h1 : v ^ n + -v = 0) h2
    · exact absurd (by linear_combination h2 : v ^ n - v = 0) h1
    · congr 2; ring
  | some x =>
    simp only [ρ, Function.comp_apply, evalP1_mobiusOf hρ]; set a := v * x + 1; set b := 1 * x + v
    rw [show Ng.eval x = -v * a ^ n + b ^ n by simp [Ng, A, B, a, b],
      show Dg.eval x = a ^ n - v * b ^ n by simp [Dg, A, B, a, b]]
    by_cases hb : b = 0
    · have han0 : a ^ n ≠ 0 := pow_ne_zero n (by
        rw [show a = 1 - v ^ 2 by simp only [a, show x = -v by linear_combination hb]; ring]
        exact h1_sub_v2)
      simp only [hb, zero_pow hn.ne', mul_zero, sub_zero, add_zero, han0, ↓reduceIte,
        evalP1_X_pow, hn.ne', Option.map_none, evalP1_mobiusOf hη, one_ne_zero, div_one]
      congr 1; field_simp [han0]
    · have hbn0 : b ^ n ≠ 0 := pow_ne_zero n hb; set u := a / b
      have hDg_iff : a ^ n - v * b ^ n = 0 ↔ 1 * u ^ n + -v = 0 := by
        rw [show a ^ n - v * b ^ n = b ^ n * (1 * u ^ n + -v) by
            dsimp only [u]; rw [one_mul, div_pow, mul_add, mul_div_cancel₀ _ hbn0]; ring,
          mul_eq_zero_iff_left hbn0]
      simp only [hb, ↓reduceIte, evalP1_X_pow, hn.ne', Option.map_some, evalP1_mobiusOf hη]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hDg_iff.mp h1) h2
      · exact absurd (hDg_iff.mpr h2) h1
      · congr 1; have h2' : 1 * (a ^ n / b ^ n) + -v ≠ 0 := by simpa [u, div_pow] using h2
        exact (by dsimp only [u]; rw [div_pow, div_eq_div_iff h2' h1]; field_simp [hbn0]; ring :
          (-v * u ^ n + 1) / (1 * u ^ n + -v) = (-v * a ^ n + b ^ n) / (a ^ n - v * b ^ n)).symm

/-- **Conjugated power map on $\mathbb{P}^1(F_q)$ and $\mu_{q+1}$**: for $v \in F_q \cup
\mu_{q+1}$ with $v^2 \neq 1$, $n > 0$, $\rho(X) = (v X + 1)/(X + v)$, and
$g(X) = (-v \rho(X)^n + 1) / (\rho(X)^n - v)$, `evalP1 g` agrees with
`evalP1 η ∘ evalP1 (X ^ n) ∘ evalP1 ρ`, maps both `P1Range` and `muP1Set` into themselves, and
permutes them according to $\gcd(n, q \mp 1) = 1$. -/
theorem conj_X_pow_maps_and_perm_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {v : Fq2}
    (hv_mem : v ∈ Set.range (algebraMap Fq Fq2) ∨ v ∈ muSet Fq Fq2)
    (hv2 : v ^ 2 ≠ 1) {n : ℕ} (hn : 0 < n) :
    let ρ : RatFunc Fq2 := RatFunc.mobiusOf v 1 1 v
    let g : RatFunc Fq2 := (-RatFunc.C v * ρ ^ n + 1) / (ρ ^ n - RatFunc.C v)
    evalP1 g =
        evalP1 (RatFunc.mobiusOf (-v) 1 1 (-v)) ∘
          evalP1 ((RatFunc.X : RatFunc Fq2) ^ n) ∘ evalP1 ρ ∧
      Set.MapsTo (evalP1 g) (P1Range Fq Fq2) (P1Range Fq Fq2) ∧
      Set.MapsTo (evalP1 g) (muP1Set Fq Fq2) (muP1Set Fq Fq2) ∧
      (Set.BijOn (evalP1 g) (P1Range Fq Fq2) (P1Range Fq Fq2) ↔
        (v ∈ Set.range (algebraMap Fq Fq2) ∧ Nat.Coprime n (Nat.card Fq - 1)) ∨
        (v ∈ muSet Fq Fq2 ∧ Nat.Coprime n (Nat.card Fq + 1))) ∧
      (Set.BijOn (evalP1 g) (muP1Set Fq Fq2) (muP1Set Fq Fq2) ↔
        (v ∈ Set.range (algebraMap Fq Fq2) ∧ Nat.Coprime n (Nat.card Fq + 1)) ∨
        (v ∈ muSet Fq Fq2 ∧ Nat.Coprime n (Nat.card Fq - 1))) := by
  intro ρ g; let η : RatFunc Fq2 := RatFunc.mobiusOf (-v) 1 1 (-v)
  have heval_eq : evalP1 g = evalP1 η ∘ evalP1 ((RatFunc.X : RatFunc Fq2) ^ n) ∘ evalP1 ρ :=
    evalP1_conj_X_pow hv2 hn
  obtain ⟨⟨hinv1, hinv2⟩, hcase1, hcase2⟩ := mobius_rho_eta_bijections_fq2 hdeg hv2
  have hP1_pow_map :
      Set.MapsTo (evalP1 ((RatFunc.X : RatFunc Fq2) ^ n)) (P1Range Fq Fq2) (P1Range Fq Fq2) := by
    rintro (none | x) hx
    · simp [evalP1_X_pow, hn.ne']
    · obtain ⟨x₀, rfl⟩ := (some_mem_P1Range_iff x).mp hx
      simp [evalP1_X_pow, hn.ne', ← map_pow]
  have hmu_pow_map :
      Set.MapsTo (evalP1 ((RatFunc.X : RatFunc Fq2) ^ n)) (muP1Set Fq Fq2) (muP1Set Fq Fq2) := by
    rintro (none | x) hx
    · simp at hx
    · rw [some_mem_muP1Set_iff] at hx
      simpa [evalP1_X_pow, hn.ne'] using pow_mem_muSet hx n
  have hconj_bij : ∀ {S T : Set (Option Fq2)} {f₁ : Option Fq2 → Option Fq2},
      Set.BijOn (evalP1 ρ) S T → Set.BijOn (evalP1 η) T S →
      (Set.BijOn (evalP1 η ∘ f₁ ∘ evalP1 ρ) S S ↔ Set.BijOn f₁ T T) := fun hρ_bij hη_bij ↦
    ⟨fun hbij ↦ (hρ_bij.comp (hbij.comp hη_bij)).congr fun z _ ↦ by
      have hR : ∀ w, evalP1 ρ (evalP1 η w) = w := congrFun hinv2
      simp only [Function.comp_apply, hR], fun hbij ↦ hη_bij.comp (hbij.comp hρ_bij)⟩
  rcases hv_mem with hv_r | hv_m
  · have hv_not_m : v ∉ muSet Fq Fq2 := not_mem_muSet_of_mem_range hv_r hv2
    obtain ⟨hρ_P1, hρ_mu⟩ := hcase1 hv_r
    have hη_P1 := bijOn_symm_of_comp_eq_id hρ_P1 hinv1 hinv2
    have hη_mu := bijOn_symm_of_comp_eq_id hρ_mu hinv1 hinv2
    refine ⟨heval_eq, by rw [heval_eq]; exact hη_P1.mapsTo.comp (hP1_pow_map.comp hρ_P1.mapsTo),
      by rw [heval_eq]; exact hη_mu.mapsTo.comp (hmu_pow_map.comp hρ_mu.mapsTo), ?_, ?_⟩
    · rw [heval_eq, hconj_bij hρ_P1 hη_P1, bijOn_evalP1_X_pow_P1Range_iff hn]; simp [hv_r, hv_not_m]
    · rw [heval_eq, hconj_bij hρ_mu hη_mu, bijOn_evalP1_X_pow_muP1Set_iff hdeg hn]
      simp [hv_r, hv_not_m]
  · have hv_not_r : v ∉ Set.range (algebraMap Fq Fq2) := notMem_range_of_mem_muSet hv_m hv2
    obtain ⟨hρ_P1_mu, hρ_mu_P1⟩ := hcase2 hv_m
    have hη_mu_P1 := bijOn_symm_of_comp_eq_id hρ_P1_mu hinv1 hinv2
    have hη_P1_mu := bijOn_symm_of_comp_eq_id hρ_mu_P1 hinv1 hinv2
    refine ⟨heval_eq,
      by rw [heval_eq]; exact hη_mu_P1.mapsTo.comp (hmu_pow_map.comp hρ_P1_mu.mapsTo),
      by rw [heval_eq]; exact hη_P1_mu.mapsTo.comp (hP1_pow_map.comp hρ_mu_P1.mapsTo), ?_, ?_⟩
    · rw [heval_eq, hconj_bij hρ_P1_mu hη_mu_P1, bijOn_evalP1_X_pow_muP1Set_iff hdeg hn]
      simp [hv_m, hv_not_r]
    · rw [heval_eq, hconj_bij hρ_mu_P1 hη_P1_mu, bijOn_evalP1_X_pow_P1Range_iff hn]
      simp [hv_m, hv_not_r]

end MobiusBijections

end Papers.arxiv_2606_31262
