module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhou, "On number of cyclic $n$-roots
   and disjointness of Fourier supports", arXiv:2608.06335, https://arxiv.org/abs/2608.06335.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06335.CyclicRootsCAZAC

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Papers.arxiv_2608_06335.CompositeDisjointness

/-!
# Haagerup's Reduction and Prime-Order Finiteness of Cyclic $p$-Roots

This module formalizes Haagerup's time-frequency reciprocal system for cyclic $n$-roots,
finiteness of bounded affine polynomial zero loci over $\mathbb{C}$ via Hilbert's Nullstellensatz
and minimal primes, Haagerup's compactness reduction from infinitely many cyclic $n$-roots to
non-zero vectors with bi-disjoint time-frequency supports, and Haagerup's theorem that the set of
cyclic $p$-roots is finite for every prime $p$ from Weiqi Zhou, *On number of cyclic $n$-roots and
disjointness of Fourier supports* (`arXiv:2608.06335`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_06335.IsCyclicRootCoordPair`,
  `Papers.arxiv_2608_06335.IsHaagerupPair`,
  `Papers.arxiv_2608_06335.isCyclicRootCoordPair_iff_isHaagerupPair`,
  `Papers.arxiv_2608_06335.cyclicRootVecEquivHaagerupPair`.
* `Papers.arxiv_2608_06335.haagerup_norm_sq_mul_ge`,
  `Papers.arxiv_2608_06335.exists_biDisjointSupport_of_infinite_cyclicRoots`,
  `Papers.arxiv_2608_06335.finite_cyclicRootVec_of_prime`,
  `Papers.arxiv_2608_06335.finite_cazac_leadingEntryOne_of_prime`,
  `Papers.arxiv_2608_06335.bjorckSaffariConjectureAt_of_prime`.

## Source correspondence

* Section 1 (`bspqr.tex`, lines 42–69):
  - `\label{PropCRR}`: `exists_biDisjointSupport_of_infinite_cyclicRoots`.
* Section 3.3 (`bspqr.tex`, lines 357–392):
  - `\label{EqCR2}`, `\label{EqCR3}`: `IsCyclicRootCoordPair`, `IsHaagerupPair`,
    `isCyclicRootCoordPair_iff_isHaagerupPair`, `cyclicRootVecEquivHaagerupPair`.
  - `\label{EqXYInf}`: `haagerup_norm_sq_mul_ge`.
  - Prime-order finiteness: `finite_cyclicRootVec_of_prime`,
    `finite_cazac_leadingEntryOne_of_prime`, `bjorckSaffariConjectureAt_of_prime`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Cardinal ComplexConjugate Matrix Polynomial Topology ZMod

namespace Papers.arxiv_2608_06335

/-! ### Section 4: Haagerup's Reduction, Bounded Affine Varieties, and Prime Finiteness -/

section HaagerupReduction

private lemma sqrt_natCast_ne_zero (n : ℕ) [NeZero n] : (Real.sqrt n : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'

private lemma star_stdAddChar {n : ℕ} [NeZero n] (x : ZMod n) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, RCLike.star_def]

private lemma sum_stdAddChar_mul {n : ℕ} [NeZero n] (t : ZMod n) :
    ∑ s : ZMod n, ZMod.stdAddChar (t * s) = if t = 0 then (n : ℂ) else 0 := by
  split_ifs with ht
  · simp [ht]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n ht)

private lemma natCast_zmod_ne_zero_of_lt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (k : ZMod n) ≠ 0 := by
  intro h0
  have hdvd : n ∣ k := (ZMod.natCast_eq_zero_iff k n).mp h0
  exact Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) hdvd) hkn

/-- Time-domain coordinate-pair system for cyclic $n$-roots: $x_0 = y_0 = 1$, $x_i y_i = 1$ for
$i \neq 0$, and $\sum_{i \in \mathbb{Z}_n} x_{i+k} y_i = 0$ for $1 \le k < n$. -/
def IsCyclicRootCoordPair {n : ℕ} [NeZero n] (x y : ZMod n → ℂ) : Prop :=
  x 0 = 1 ∧ y 0 = 1 ∧
    (∀ i : ZMod n, i ≠ 0 → x i * y i = 1) ∧
    ∀ k : ℕ, 1 ≤ k → k < n → ∑ i : ZMod n, x (i + (k : ZMod n)) * y i = 0

/-- Definitional expansion of `IsCyclicRootCoordPair`. -/
theorem isCyclicRootCoordPair_def {n : ℕ} [NeZero n] (x y : ZMod n → ℂ) :
    IsCyclicRootCoordPair x y =
      (x 0 = 1 ∧ y 0 = 1 ∧
        (∀ i : ZMod n, i ≠ 0 → x i * y i = 1) ∧
        ∀ k : ℕ, 1 ≤ k → k < n → ∑ i : ZMod n, x (i + (k : ZMod n)) * y i = 0) := by rfl

/-- Characterization of `IsCyclicRootCoordPair`. -/
@[simp, grind =] theorem isCyclicRootCoordPair_iff {n : ℕ} [NeZero n] {x y : ZMod n → ℂ} :
    IsCyclicRootCoordPair x y ↔
      x 0 = 1 ∧ y 0 = 1 ∧
        (∀ i : ZMod n, i ≠ 0 → x i * y i = 1) ∧
        ∀ k : ℕ, 1 ≤ k → k < n → ∑ i : ZMod n, x (i + (k : ZMod n)) * y i = 0 := by rfl

/-- Haagerup's time-frequency reciprocal polynomial system for cyclic $n$-roots: $x_0 = y_0 = 1$,
$x_i y_i = 1$ for $i \neq 0$, and $\hat x_i \check y_i = 1$ for $i \neq 0$. -/
def IsHaagerupPair {n : ℕ} [NeZero n] (x y : ZMod n → ℂ) : Prop :=
  x 0 = 1 ∧ y 0 = 1 ∧
    (∀ i : ZMod n, i ≠ 0 → x i * y i = 1) ∧
    ∀ i : ZMod n, i ≠ 0 → fourierTransform x i * invFourierTransform y i = 1

/-- Definitional expansion of `IsHaagerupPair`. -/
theorem isHaagerupPair_def {n : ℕ} [NeZero n] (x y : ZMod n → ℂ) :
    IsHaagerupPair x y =
      (x 0 = 1 ∧ y 0 = 1 ∧
        (∀ i : ZMod n, i ≠ 0 → x i * y i = 1) ∧
        ∀ i : ZMod n, i ≠ 0 → fourierTransform x i * invFourierTransform y i = 1) := by rfl

/-- Characterization of `IsHaagerupPair`. -/
@[simp, grind =] theorem isHaagerupPair_iff {n : ℕ} [NeZero n] {x y : ZMod n → ℂ} :
    IsHaagerupPair x y ↔
      x 0 = 1 ∧ y 0 = 1 ∧
        (∀ i : ZMod n, i ≠ 0 → x i * y i = 1) ∧
        ∀ i : ZMod n, i ≠ 0 → fourierTransform x i * invFourierTransform y i = 1 := by rfl

private lemma mul_eq_one_all_of_zero_and_ne_zero {n : ℕ} {x y : ZMod n → ℂ}
    (hx0 : x 0 = 1) (hy0 : y 0 = 1) (hmul : ∀ i : ZMod n, i ≠ 0 → x i * y i = 1)
    (i : ZMod n) : x i * y i = 1 := by
  by_cases hi : i = 0
  · subst hi; rw [hx0, hy0, mul_one]
  · exact hmul i hi

/-- For any `IsCyclicRootCoordPair x y`, `x i * y i = 1` for every `i : ZMod n`. -/
theorem IsCyclicRootCoordPair.mul_eq_one {n : ℕ} [NeZero n] {x y : ZMod n → ℂ}
    (h : IsCyclicRootCoordPair x y) (i : ZMod n) : x i * y i = 1 :=
  mul_eq_one_all_of_zero_and_ne_zero h.1 h.2.1 h.2.2.1 i

/-- For any `IsHaagerupPair x y`, `x i * y i = 1` for every `i : ZMod n`. -/
theorem IsHaagerupPair.mul_eq_one {n : ℕ} [NeZero n] {x y : ZMod n → ℂ}
    (h : IsHaagerupPair x y) (i : ZMod n) : x i * y i = 1 :=
  mul_eq_one_all_of_zero_and_ne_zero h.1 h.2.1 h.2.2.1 i

private lemma invFourierTransform_eq_star_fourierTransform_star {n : ℕ} [NeZero n]
    (y : ZMod n → ℂ) (i : ZMod n) :
    invFourierTransform y i = star (fourierTransform (fun s ↦ star (y s)) i) := by
  rw [fourierTransform_apply, invFourierTransform_apply, star_mul, star_inv₀, RCLike.star_def,
    Complex.conj_ofReal, ← RCLike.star_def, star_sum, mul_comm _ ((Real.sqrt n : ℂ)⁻¹)]
  refine congrArg (fun z : ℂ ↦ (Real.sqrt n : ℂ)⁻¹ * z) (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [star_mul, star_star, star_stdAddChar, mul_comm]

private lemma sum_fourierTransform_mul_invFourierTransform {n : ℕ} [NeZero n]
    (x y : ZMod n → ℂ) :
    ∑ i : ZMod n, fourierTransform x i * invFourierTransform y i =
      ∑ s : ZMod n, x s * y s := by
  have hterm : ∀ i : ZMod n,
      fourierTransform x i * invFourierTransform y i =
        star (fourierTransform (fun s ↦ star (y s)) i) * fourierTransform x i := fun i ↦ by
    rw [invFourierTransform_eq_star_fourierTransform_star, mul_comm]
  simp_rw [hterm]
  rw [sum_star_mul_fourierTransform]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [star_star, mul_comm]

private lemma sum_shift_mul_eq_sqrt_mul_invFourierTransform {n : ℕ} [NeZero n]
    (x y : ZMod n → ℂ) (k : ℕ) :
    ∑ s : ZMod n, x (s + (k : ZMod n)) * y s =
      (Real.sqrt n : ℂ) *
        invFourierTransform (fun i ↦ fourierTransform x i * invFourierTransform y i)
          (k : ZMod n) := by
  let yc : ZMod n → ℂ := fun s ↦ star (y s)
  have htime : ∑ s : ZMod n, x (s + (k : ZMod n)) * y s =
      ∑ r : ZMod n, star (circulantShift^[k] yc r) * x r := by
    refine Fintype.sum_equiv (Equiv.addRight (k : ZMod n)) _ _ fun s ↦ ?_
    simp only [Equiv.coe_addRight, circulantShift_iterate_apply, yc, add_sub_cancel_right,
      star_star, mul_comm]
  rw [htime, ← sum_star_mul_fourierTransform, invFourierTransform_apply, ← mul_assoc,
    mul_inv_cancel₀ (sqrt_natCast_ne_zero n), one_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fourierTransform_circulantShift_iterate, modulationPow_apply, star_mul,
    ← invFourierTransform_eq_star_fourierTransform_star, star_stdAddChar, Int.cast_natCast,
    mul_comm (k : ZMod n) i]
  ring

/-- For any `IsHaagerupPair x y`, the frequency product
`fourierTransform x i * invFourierTransform y i = 1` holds for all `i : ZMod n` (including `i = 0`).
-/
theorem IsHaagerupPair.fourierTransform_mul_invFourierTransform_eq_one {n : ℕ} [NeZero n]
    {x y : ZMod n → ℂ} (h : IsHaagerupPair x y) (i : ZMod n) :
    fourierTransform x i * invFourierTransform y i = 1 := by
  by_cases hi : i = 0
  · subst hi
    let c : ZMod n → ℂ := fun j ↦ fourierTransform x j * invFourierTransform y j
    have hsum_c : ∑ j : ZMod n, c j = (n : ℂ) := by
      dsimp [c]
      rw [sum_fourierTransform_mul_invFourierTransform]
      simp [h.mul_eq_one]
    have herase : ∑ j ∈ Finset.univ.erase (0 : ZMod n), c j =
        ∑ j ∈ Finset.univ.erase (0 : ZMod n), (1 : ℂ) :=
      Finset.sum_congr rfl fun j hj ↦ h.2.2.2 j (Finset.ne_of_mem_erase hj)
    have hsplit_c := Finset.add_sum_erase Finset.univ c (Finset.mem_univ (0 : ZMod n))
    have hsplit_1 := Finset.add_sum_erase Finset.univ (fun _ : ZMod n ↦ (1 : ℂ))
      (Finset.mem_univ (0 : ZMod n))
    have hsum_1 : ∑ _ : ZMod n, (1 : ℂ) = (n : ℂ) := by simp
    rw [hsum_c, herase] at hsplit_c
    rw [hsum_1] at hsplit_1
    exact add_right_cancel (hsplit_c.trans hsplit_1.symm)
  · exact h.2.2.2 i hi

/-- Equivalence between the time-domain coordinate-pair system `IsCyclicRootCoordPair` and
Haagerup's time-frequency reciprocal system `IsHaagerupPair`. -/
theorem isCyclicRootCoordPair_iff_isHaagerupPair {n : ℕ} [NeZero n] (x y : ZMod n → ℂ) :
    IsCyclicRootCoordPair x y ↔ IsHaagerupPair x y := by
  rw [isCyclicRootCoordPair_iff, isHaagerupPair_iff]
  refine and_congr_right fun hx0 ↦ and_congr_right fun hy0 ↦ and_congr_right fun hxy ↦ ?_
  let c : ZMod n → ℂ := fun i ↦ fourierTransform x i * invFourierTransform y i
  have hmul_all : ∀ s : ZMod n, x s * y s = 1 :=
    mul_eq_one_all_of_zero_and_ne_zero hx0 hy0 hxy
  have hsum_c : ∑ i : ZMod n, c i = (n : ℂ) := by
    dsimp [c]; rw [sum_fourierTransform_mul_invFourierTransform]; simp [hmul_all]
  constructor
  · intro hortho i _
    have hinv_zero : ∀ t : ZMod n, t ≠ 0 → invFourierTransform c t = 0 := by
      intro t ht
      have hk1 : 1 ≤ t.val := by
        rcases Nat.eq_zero_or_pos t.val with h0 | hpos
        · exact absurd ((ZMod.val_eq_zero t).mp h0) ht
        · exact hpos
      have h0 := hortho t.val hk1 (ZMod.val_lt t)
      rw [sum_shift_mul_eq_sqrt_mul_invFourierTransform, ZMod.natCast_zmod_val] at h0
      exact (mul_eq_zero.mp h0).resolve_left (sqrt_natCast_ne_zero n)
    have hc_const : ∀ j : ZMod n,
        c j = (Real.sqrt n : ℂ)⁻¹ * invFourierTransform c 0 := fun j ↦ by
      conv_lhs => rw [← fourierTransform_invFourierTransform c]
      rw [fourierTransform_apply, Finset.sum_eq_single (0 : ZMod n)]
      · simp
      · intro t _ ht; rw [hinv_zero t ht, zero_mul]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    have hsum_const : ∑ j : ZMod n, c j = (n : ℂ) * c i := by
      have hterm : ∀ j : ZMod n, c j = c i := fun j ↦ by rw [hc_const j, hc_const i]
      simp [hterm]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    exact mul_left_cancel₀ hn_ne (by rw [← hsum_const, hsum_c, mul_one])
  · intro hfreq k hk1 hkn
    have hh : IsHaagerupPair x y := ⟨hx0, hy0, hxy, hfreq⟩
    have hc1 : c = fun _ ↦ 1 := funext fun i ↦ hh.fourierTransform_mul_invFourierTransform_eq_one i
    rw [sum_shift_mul_eq_sqrt_mul_invFourierTransform]
    change (Real.sqrt n : ℂ) * invFourierTransform c (k : ZMod n) = 0
    rw [hc1, invFourierTransform_apply]
    have hk_ne : -(k : ZMod n) ≠ 0 := neg_ne_zero.mpr (natCast_zmod_ne_zero_of_lt hk1 hkn)
    have hsum_char : ∑ s : ZMod n, (1 : ℂ) * ZMod.stdAddChar (-(s * (k : ZMod n))) = 0 := by
      have heq : (∑ s : ZMod n, (1 : ℂ) * ZMod.stdAddChar (-(s * (k : ZMod n)))) =
          ∑ s : ZMod n, ZMod.stdAddChar ((-(k : ZMod n)) * s) :=
        Finset.sum_congr rfl fun s _ ↦ by rw [one_mul]; congr 1; ring
      rw [heq, sum_stdAddChar_mul]
      split_ifs with h
      · exact absurd h hk_ne
      · simp
    rw [hsum_char, mul_zero, mul_zero]

/-- Explicit bijection between cyclic $n$-roots `z : ZMod n → ℂ` and Haagerup pairs `(x, y)` on
`ZMod n`. -/
noncomputable def cyclicRootVecEquivHaagerupPair (n : ℕ) [NeZero n] :
    {z : ZMod n → ℂ // IsCyclicRootVec z} ≃
      {p : (ZMod n → ℂ) × (ZMod n → ℂ) // IsHaagerupPair p.1 p.2} where
  toFun z :=
    let x := cyclicRootToCAZAC z.1
    let y := fun i : ZMod n ↦ (x i)⁻¹
    ⟨(x, y), by
      rw [← isCyclicRootCoordPair_iff_isHaagerupPair]
      have hx_ne : ∀ i : ZMod n, x i ≠ 0 := fun i ↦ by
        dsimp [x]; rw [cyclicRootToCAZAC_apply]
        exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ z.2.apply_ne_zero (r : ZMod n)
      refine ⟨cyclicRootToCAZAC_zero z.1, by dsimp [y, x]; rw [cyclicRootToCAZAC_zero, inv_one],
        fun i _ ↦ mul_inv_cancel₀ (hx_ne i), fun k hk1 hkn ↦ ?_⟩
      have hratio : cazacToCyclicRoot x = z.1 :=
        cazacToCyclicRoot_cyclicRootToCAZAC z.2.prod_eq_one
      have hterm : ∀ i : ZMod n,
          x (i + (k : ZMod n)) * y i = ∏ r ∈ Finset.range k, z.1 (i + (r : ZMod n)) := fun i ↦ by
        rw [← hratio, prod_range_cazacToCyclicRoot hx_ne, div_eq_mul_inv]
      simp_rw [hterm]
      exact z.2.sum_prod_eq_zero hk1 hkn⟩
  invFun p :=
    ⟨cazacToCyclicRoot p.1.1, by
      have hcoord : IsCyclicRootCoordPair p.1.1 p.1.2 :=
        (isCyclicRootCoordPair_iff_isHaagerupPair p.1.1 p.1.2).mpr p.2
      have hmul : ∀ i : ZMod n, p.1.1 i * p.1.2 i = 1 := hcoord.mul_eq_one
      have hx_ne : ∀ i : ZMod n, p.1.1 i ≠ 0 :=
        fun i h0 ↦ zero_ne_one (by rw [← hmul i, h0, zero_mul])
      have hy_eq : ∀ i : ZMod n, p.1.2 i = (p.1.1 i)⁻¹ :=
        fun i ↦ inv_eq_of_mul_eq_one_right (hmul i) |>.symm
      rw [isCyclicRootVec_iff]
      refine ⟨fun k hk1 hkn ↦ ?_, prod_cazacToCyclicRoot_eq_one hx_ne⟩
      simp_rw [prod_range_cazacToCyclicRoot hx_ne, div_eq_mul_inv, ← hy_eq]
      exact hcoord.2.2.2 k hk1 hkn⟩
  left_inv z :=
    Subtype.ext (cazacToCyclicRoot_cyclicRootToCAZAC z.2.prod_eq_one)
  right_inv p := by
    have hmul : ∀ i : ZMod n, p.1.1 i * p.1.2 i = 1 := p.2.mul_eq_one
    have hx_ne : ∀ i : ZMod n, p.1.1 i ≠ 0 :=
      fun i h0 ↦ zero_ne_one (by rw [← hmul i, h0, zero_mul])
    have hx_rec : cyclicRootToCAZAC (cazacToCyclicRoot p.1.1) = p.1.1 :=
      cyclicRootToCAZAC_cazacToCyclicRoot hx_ne p.2.1
    apply Subtype.ext
    apply Prod.ext
    · exact hx_rec
    · ext i
      dsimp
      rw [hx_rec]
      exact inv_eq_of_mul_eq_one_right (hmul i)

@[simp] theorem cyclicRootVecEquivHaagerupPair_apply_fst {n : ℕ} [NeZero n]
    (z : {z : ZMod n → ℂ // IsCyclicRootVec z}) :
    (cyclicRootVecEquivHaagerupPair n z).1.1 = cyclicRootToCAZAC z.1 := by rfl

@[simp] theorem cyclicRootVecEquivHaagerupPair_symm_apply {n : ℕ} [NeZero n]
    (p : {p : (ZMod n → ℂ) × (ZMod n → ℂ) // IsHaagerupPair p.1 p.2}) :
    ((cyclicRootVecEquivHaagerupPair n).symm p).1 = cazacToCyclicRoot p.1.1 := by rfl

/-! #### Bounded Affine Varieties over $\mathbb{C}$ Are Finite -/

private lemma exists_scalar_quotient_mk_X_of_bounded {m : ℕ}
    {I : Ideal (MvPolynomial (Fin m) ℂ)} {R' : ℝ} (hR' : 0 ≤ R')
    (hbd : ∀ w ∈ MvPolynomial.zeroLocus ℂ I, ∀ i : Fin m, ‖w i‖ ≤ R')
    {P : Ideal (MvPolynomial (Fin m) ℂ)} (hP : P ∈ I.minimalPrimes) (i : Fin m) :
    ∃ α : ℂ,
      Ideal.Quotient.mk P (MvPolynomial.X i) =
        algebraMap ℂ (MvPolynomial (Fin m) ℂ ⧸ P) α := by
  classical
  have hP_prime : P.IsPrime := hP.isPrime
  let A := MvPolynomial (Fin m) ℂ ⧸ P
  let t : A := Ideal.Quotient.mk P (MvPolynomial.X i)
  have hunit : ∀ r : ℝ, R' < r → IsUnit (t - algebraMap ℂ A (r : ℂ)) := by
    intro r hr
    let J : Ideal (MvPolynomial (Fin m) ℂ) :=
      P ⊔ Ideal.span {MvPolynomial.X i - MvPolynomial.C (r : ℂ)}
    have hzl_empty : MvPolynomial.zeroLocus ℂ J = ∅ := by
      ext w
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hw
      have hwI : w ∈ MvPolynomial.zeroLocus ℂ I :=
        MvPolynomial.zeroLocus_anti_mono (hP.le.trans le_sup_left) hw
      have hwi_le : ‖w i‖ ≤ R' := hbd w hwI i
      have hmemJ : MvPolynomial.X i - MvPolynomial.C (r : ℂ) ∈ J :=
         Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
      have heval := hw _ hmemJ
      simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at heval
      have hwi_eq : w i = (r : ℂ) := sub_eq_zero.mp heval
      have hr_pos : 0 < r := lt_of_le_of_lt hR' hr
      have hwi_norm : ‖w i‖ = r := by
        rw [hwi_eq, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      linarith
    have hrad : J.radical = ⊤ := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) J, hzl_empty,
        MvPolynomial.vanishingIdeal_empty]
    have h1_rad : (1 : MvPolynomial (Fin m) ℂ) ∈ J.radical := by rw [hrad]; trivial
    rcases h1_rad with ⟨k, hk⟩
    rw [one_pow] at hk
    rcases Submodule.mem_sup.mp hk with ⟨p, hp, q, hq, hpq⟩
    rcases Ideal.mem_span_singleton.mp hq with ⟨g, rfl⟩
    have hmk := congrArg (Ideal.Quotient.mk P) hpq
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hp, zero_add, map_mul, map_sub, map_one] at hmk
    exact isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk P g, hmk⟩
  have hrank_le : Module.rank ℂ A ≤ Cardinal.aleph0 := by
    let μ : (Fin m →₀ ℕ) → A := fun d ↦ Ideal.Quotient.mk P (MvPolynomial.monomial d 1)
    have hspan_top : Submodule.span ℂ (Set.range μ) = ⊤ := by
      have hmem_span : ∀ f : MvPolynomial (Fin m) ℂ,
          Ideal.Quotient.mk P f ∈ Submodule.span ℂ (Set.range μ) := by
        intro f
        induction f using MvPolynomial.induction_on' with
        | monomial d a =>
          have hmon : Ideal.Quotient.mk P (MvPolynomial.monomial d a) = a • μ d := by
            dsimp [μ]
            rw [← mul_one a, ← MvPolynomial.C_mul_monomial, map_mul, Algebra.smul_def, mul_one]
            rfl
          rw [hmon]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)
        | add p q hp hq =>
          rw [map_add]
          exact Submodule.add_mem _ hp hq
      rw [eq_top_iff]
      intro x _
      rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
      exact hmem_span f
    have hcnt : Countable (Fin m →₀ ℕ) := DFunLike.coe_injective.countable
    calc Module.rank ℂ A = Module.rank ℂ (⊤ : Submodule ℂ A) := (rank_top ℂ A).symm
      _ = Module.rank ℂ (Submodule.span ℂ (Set.range μ)) := by rw [hspan_top]
      _ ≤ #(Set.range μ) := rank_span_le (Set.range μ)
      _ ≤ #(Fin m →₀ ℕ) := Cardinal.mk_range_le
      _ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  let S := Set.Ioi R'
  let v : S → A := fun s ↦ ↑(hunit s.1 s.2).unit⁻¹
  have hnot_li : ¬ LinearIndependent ℂ v := by
    intro hli
    have hcard_le : #S ≤ Cardinal.aleph0 := hli.cardinal_le_rank.trans hrank_le
    rw [Cardinal.mk_Ioi_real R'] at hcard_le
    exact not_lt_of_ge hcard_le Cardinal.aleph0_lt_continuum
  rw [linearIndependent_iff'] at hnot_li
  push Not at hnot_li
  rcases hnot_li with ⟨F, g, hsum, s₀, hs₀F, hgs₀⟩
  let Q : ℂ[X] :=
    ∑ s ∈ F, Polynomial.C (g s) * ∏ u ∈ F.erase s, (Polynomial.X - Polynomial.C (u.1 : ℂ))
  have hQ_eval : Q.eval (s₀.1 : ℂ) ≠ 0 := by
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    rw [Finset.sum_eq_single s₀]
    · refine mul_ne_zero hgs₀ (Finset.prod_ne_zero_iff.mpr fun u hu ↦ ?_)
      have hus₀ : u ≠ s₀ := Finset.ne_of_mem_erase hu
      intro hsub
      apply hus₀
      apply Subtype.ext
      exact Complex.ofReal_injective (sub_eq_zero.mp hsub).symm
    · intro s hsF hss₀
      have hs₀_mem : s₀ ∈ F.erase s := Finset.mem_erase.mpr ⟨hss₀.symm, hs₀F⟩
      rw [Finset.prod_eq_zero hs₀_mem (sub_self _), mul_zero]
    · intro hnot; exact absurd hs₀F hnot
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hQ_eval (by simp [h0])
  have hQ_aeval : Polynomial.aeval t Q = 0 := by
    simp only [Q, map_sum, map_mul, Polynomial.aeval_C, map_prod, map_sub, Polynomial.aeval_X]
    have hterm : ∀ s ∈ F,
        algebraMap ℂ A (g s) * ∏ u ∈ F.erase s, (t - algebraMap ℂ A (u.1 : ℂ)) =
          (∏ u ∈ F, (t - algebraMap ℂ A (u.1 : ℂ))) * (g s • v s) := fun s hsF ↦ by
      have hinv : (t - algebraMap ℂ A (s.1 : ℂ)) * v s = 1 := (hunit s.1 s.2).mul_val_inv
      have hprod_split := (Finset.mul_prod_erase F
        (fun u : S ↦ t - algebraMap ℂ A (u.1 : ℂ)) hsF).symm
      rw [Algebra.smul_def, hprod_split]
      calc algebraMap ℂ A (g s) * ∏ u ∈ F.erase s, (t - algebraMap ℂ A (u.1 : ℂ))
          = algebraMap ℂ A (g s) * (((t - algebraMap ℂ A (s.1 : ℂ)) * v s) *
              ∏ u ∈ F.erase s, (t - algebraMap ℂ A (u.1 : ℂ))) := by rw [hinv, one_mul]
        _ = ((t - algebraMap ℂ A (s.1 : ℂ)) * ∏ u ∈ F.erase s, (t - algebraMap ℂ A (u.1 : ℂ))) *
              (algebraMap ℂ A (g s) * v s) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum, mul_zero]
  have hsplit := (IsAlgClosed.splits Q).eq_prod_roots
  rw [hsplit, map_mul, Polynomial.aeval_C, map_multiset_prod] at hQ_aeval
  have hlead_ne : algebraMap ℂ A Q.leadingCoeff ≠ 0 := by
    simpa using (RingHom.injective (algebraMap ℂ A)).ne (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
  have hprod_zero := (mul_eq_zero.mp hQ_aeval).resolve_left hlead_ne
  rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod_zero
  rcases hprod_zero with ⟨z, hz, hz0⟩
  rcases Multiset.mem_map.mp hz with ⟨α, _, hαz⟩
  rw [← hαz, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hz0
  exact ⟨α, sub_eq_zero.mp hz0⟩

private lemma finite_zeroLocus_fin_of_bounded {m : ℕ} (I : Ideal (MvPolynomial (Fin m) ℂ))
    (hbd : ∃ R : ℝ, ∀ w ∈ MvPolynomial.zeroLocus ℂ I, ∀ i : Fin m, ‖w i‖ ≤ R) :
    (MvPolynomial.zeroLocus ℂ I).Finite := by
  classical
  rcases hbd with ⟨R, hR⟩
  let R' : ℝ := max R 0
  have hR'0 : 0 ≤ R' := le_max_right R 0
  have hbd' : ∀ w ∈ MvPolynomial.zeroLocus ℂ I, ∀ i : Fin m, ‖w i‖ ≤ R' :=
    fun w hw i ↦ (hR w hw i).trans (le_max_left R 0)
  have hmin_eq : ∀ P ∈ I.minimalPrimes,
      ∃ p : Fin m → ℂ, P = MvPolynomial.vanishingIdeal ℂ {p} := by
    intro P hP
    have hP_prime : P.IsPrime := hP.isPrime
    let p : Fin m → ℂ := fun i ↦
      Classical.choose (exists_scalar_quotient_mk_X_of_bounded hR'0 hbd' hP i)
    have hp : ∀ i : Fin m,
        Ideal.Quotient.mk P (MvPolynomial.X i) =
          algebraMap ℂ (MvPolynomial (Fin m) ℂ ⧸ P) (p i) :=
      fun i ↦ Classical.choose_spec (exists_scalar_quotient_mk_X_of_bounded hR'0 hbd' hP i)
    have halg : Ideal.Quotient.mkₐ ℂ P =
        (Algebra.ofId ℂ (MvPolynomial (Fin m) ℂ ⧸ P)).comp (MvPolynomial.aeval p) := by
      apply MvPolynomial.algHom_ext
      intro i
      simpa using hp i
    have hvan_le : MvPolynomial.vanishingIdeal ℂ {p} ≤ P := by
      intro f hf
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff] at hf
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change (Ideal.Quotient.mkₐ ℂ P) f = 0
      rw [halg, AlgHom.comp_apply, hf, map_zero]
    have hmax : (MvPolynomial.vanishingIdeal ℂ {p}).IsMaximal := inferInstance
    exact ⟨p, (hmax.eq_of_le hP_prime.ne_top hvan_le).symm⟩
  let pt : I.minimalPrimes → (Fin m → ℂ) := fun P ↦ Classical.choose (hmin_eq P.1 P.2)
  have hpt : ∀ P : I.minimalPrimes, P.1 = MvPolynomial.vanishingIdeal ℂ {pt P} :=
    fun P ↦ Classical.choose_spec (hmin_eq P.1 P.2)
  have hsub : MvPolynomial.zeroLocus ℂ I ⊆ Set.range pt := by
    intro w hw
    have hIw : I ≤ MvPolynomial.vanishingIdeal ℂ {w} := by
      intro f hf
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
      exact hw f hf
    rcases Ideal.exists_minimalPrimes_le hIw with ⟨P, hP, hPw⟩
    let Psub : I.minimalPrimes := ⟨P, hP⟩
    have hmax_pt : (MvPolynomial.vanishingIdeal ℂ {pt Psub}).IsMaximal := inferInstance
    have hmax_w : (MvPolynomial.vanishingIdeal ℂ {w}).IsMaximal := inferInstance
    have hPw' : Psub.1 ≤ MvPolynomial.vanishingIdeal ℂ {w} := hPw
    rw [hpt Psub] at hPw'
    have heq_id : MvPolynomial.vanishingIdeal ℂ {pt Psub} =
        MvPolynomial.vanishingIdeal ℂ {w} :=
      hmax_pt.eq_of_le hmax_w.ne_top hPw'
    refine ⟨Psub, funext fun i ↦ ?_⟩
    have hmem : MvPolynomial.X i - MvPolynomial.C (pt Psub i) ∈
        MvPolynomial.vanishingIdeal ℂ {pt Psub} := by
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simp
    rw [heq_id, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hmem
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at hmem
    exact (sub_eq_zero.mp hmem).symm
  have hfin_min : I.minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin m) ℂ) I
  have : Finite I.minimalPrimes := hfin_min.to_subtype
  exact (Set.finite_range pt).subset hsub

private lemma finite_zeroLocus_of_bounded {σ : Type*} [Finite σ]
    (I : Ideal (MvPolynomial σ ℂ))
    (hbd : ∃ R : ℝ, ∀ w ∈ MvPolynomial.zeroLocus ℂ I, ∀ i : σ, ‖w i‖ ≤ R) :
    (MvPolynomial.zeroLocus ℂ I).Finite := by
  let _ := Fintype.ofFinite σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let φ : MvPolynomial σ ℂ ≃ₐ[ℂ] MvPolynomial (Fin (Fintype.card σ)) ℂ :=
    MvPolynomial.renameEquiv ℂ e
  let I' : Ideal (MvPolynomial (Fin (Fintype.card σ)) ℂ) := I.map φ.toRingHom
  have hmem_iff : ∀ v : Fin (Fintype.card σ) → ℂ,
      v ∈ MvPolynomial.zeroLocus ℂ I' ↔ (v ∘ e) ∈ MvPolynomial.zeroLocus ℂ I := by
    intro v
    simp only [MvPolynomial.mem_zeroLocus_iff]
    constructor
    · intro hv p hp
      have hφp : φ p ∈ I' := Ideal.mem_map_of_mem φ.toRingHom hp
      have heval := hv (φ p) hφp
      simpa [φ, MvPolynomial.renameEquiv_apply, MvPolynomial.aeval_rename] using heval
    · intro hv q hq
      rcases (Ideal.mem_map_iff_of_surjective φ.toRingHom φ.surjective).mp hq with ⟨p, hp, rfl⟩
      simpa [φ, MvPolynomial.renameEquiv_apply, MvPolynomial.aeval_rename] using hv p hp
  rcases hbd with ⟨R, hR⟩
  have hbd' : ∃ R : ℝ, ∀ v ∈ MvPolynomial.zeroLocus ℂ I', ∀ j : Fin (Fintype.card σ), ‖v j‖ ≤ R :=
    ⟨R, fun v hv j ↦ by
      have hve := (hmem_iff v).mp hv
      simpa using hR (v ∘ e) hve (e.symm j)⟩
  have hfin' := finite_zeroLocus_fin_of_bounded I' hbd'
  let tr : (Fin (Fintype.card σ) → ℂ) → (σ → ℂ) := fun v ↦ v ∘ e
  have hsub : MvPolynomial.zeroLocus ℂ I ⊆ tr '' MvPolynomial.zeroLocus ℂ I' := by
    intro w hw
    refine ⟨w ∘ e.symm, ?_, funext fun i ↦ by simp [tr]⟩
    rw [hmem_iff]
    have hwe : (w ∘ e.symm) ∘ e = w := funext fun i ↦ by simp
    rwa [hwe]
  exact (hfin'.image tr).subset hsub

/-! #### Polynomial Zero-Locus Realization, Norm Product Bound, and Haagerup's Reduction -/

private noncomputable def haagerupPolySet (n : ℕ) [NeZero n] :
    Set (MvPolynomial (ZMod n ⊕ ZMod n) ℂ) :=
  {MvPolynomial.X (Sum.inl 0) - 1, MvPolynomial.X (Sum.inr 0) - 1} ∪
    (Set.range fun i : {i : ZMod n // i ≠ 0} ↦
      MvPolynomial.X (Sum.inl i.1) * MvPolynomial.X (Sum.inr i.1) - 1) ∪
    (Set.range fun i : {i : ZMod n // i ≠ 0} ↦
      (∑ r : ZMod n, MvPolynomial.C (fourierMatrix n i.1 r) * MvPolynomial.X (Sum.inl r)) *
        (∑ s : ZMod n, MvPolynomial.C ((fourierMatrix n)⁻¹ i.1 s) * MvPolynomial.X (Sum.inr s)) - 1)

private lemma mem_zeroLocus_haagerupPolySet_iff {n : ℕ} [NeZero n] (x y : ZMod n → ℂ) :
    Sum.elim x y ∈ MvPolynomial.zeroLocus ℂ (Ideal.span (haagerupPolySet n)) ↔
      IsHaagerupPair x y := by
  rw [MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq, isHaagerupPair_iff]
  have hft : ∀ i : ZMod n,
      MvPolynomial.aeval (Sum.elim x y)
        (∑ r : ZMod n, MvPolynomial.C (fourierMatrix n i r) * MvPolynomial.X (Sum.inl r)) =
        fourierTransform x i := fun i ↦ by
    rw [map_sum, fourierTransform_def, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ by simp
  have hift : ∀ i : ZMod n,
      MvPolynomial.aeval (Sum.elim x y)
        (∑ s : ZMod n, MvPolynomial.C ((fourierMatrix n)⁻¹ i s) * MvPolynomial.X (Sum.inr s)) =
        invFourierTransform y i := fun i ↦ by
    rw [map_sum, invFourierTransform_eq_inv_mulVec, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun s _ ↦ by simp
  constructor
  · intro hall
    refine ⟨?_, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have h := hall (MvPolynomial.X (Sum.inl 0) - 1) (Or.inl (Or.inl (Or.inl rfl)))
      simp only [map_sub, MvPolynomial.aeval_X, Sum.elim_inl, map_one] at h
      exact sub_eq_zero.mp h
    · have h := hall (MvPolynomial.X (Sum.inr 0) - 1) (Or.inl (Or.inl (Or.inr rfl)))
      simp only [map_sub, MvPolynomial.aeval_X, Sum.elim_inr, map_one] at h
      exact sub_eq_zero.mp h
    · have h := hall _ (Or.inl (Or.inr ⟨⟨i, hi⟩, rfl⟩))
      simp only [map_sub, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, map_one] at h
      exact sub_eq_zero.mp h
    · have h := hall _ (Or.inr ⟨⟨i, hi⟩, rfl⟩)
      rw [map_sub, map_mul, hft i, hift i, map_one] at h
      exact sub_eq_zero.mp h
  · rintro ⟨hx0, hy0, hxy, hfreq⟩ p hp
    rcases hp with ((rfl | rfl) | ⟨⟨i, hi⟩, rfl⟩) | ⟨⟨i, hi⟩, rfl⟩
    · simp [hx0]
    · simp [hy0]
    · simp [hxy i hi]
    · rw [map_sub, map_mul, hft i, hift i, map_one, hfreq i hi, sub_self]

private lemma exists_unbounded_haagerupPair_of_infinite {n : ℕ} [NeZero n]
    (hinf : {z : ZMod n → ℂ | IsCyclicRootVec z}.Infinite) (m : ℕ) :
    ∃ x y : ZMod n → ℂ,
      IsHaagerupPair x y ∧
        (m : ℝ) + 2 ≤ (∑ i : ZMod n, ‖x i‖ ^ 2) + ∑ i : ZMod n, ‖y i‖ ^ 2 := by
  let I := Ideal.span (haagerupPolySet n)
  have hzl_inf : (MvPolynomial.zeroLocus ℂ I).Infinite := by
    intro hfin
    apply hinf
    rw [← Set.finite_coe_iff]
    refine (Equiv.finite_iff (cyclicRootVecEquivHaagerupPair n)).mpr ?_
    let emb : {p : (ZMod n → ℂ) × (ZMod n → ℂ) // IsHaagerupPair p.1 p.2} →
        MvPolynomial.zeroLocus ℂ I :=
      fun p ↦ ⟨Sum.elim p.1.1 p.1.2, (mem_zeroLocus_haagerupPolySet_iff p.1.1 p.1.2).mpr p.2⟩
    have hinj : Function.Injective emb := by
      intro p₁ p₂ h
      have hval := congrArg Subtype.val h
      apply Subtype.ext
      apply Prod.ext
      · ext i; exact congrFun hval (Sum.inl i)
      · ext i; exact congrFun hval (Sum.inr i)
    have : Finite (MvPolynomial.zeroLocus ℂ I) := hfin.to_subtype
    exact Finite.of_injective emb hinj
  have hnot_bd : ¬ ∀ w ∈ MvPolynomial.zeroLocus ℂ I,
      ∀ s : ZMod n ⊕ ZMod n, ‖w s‖ ≤ (m : ℝ) + 2 :=
    fun hbd ↦ hzl_inf (finite_zeroLocus_of_bounded I ⟨(m : ℝ) + 2, hbd⟩)
  push Not at hnot_bd
  rcases hnot_bd with ⟨w, hw, s, hws⟩
  let x : ZMod n → ℂ := fun i ↦ w (Sum.inl i)
  let y : ZMod n → ℂ := fun i ↦ w (Sum.inr i)
  have hw_eq : Sum.elim x y = w := by ext (i | i) <;> rfl
  rw [← hw_eq, mem_zeroLocus_haagerupPolySet_iff] at hw
  refine ⟨x, y, hw, ?_⟩
  have hx_nonneg : 0 ≤ ∑ j : ZMod n, ‖x j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hy_nonneg : 0 ≤ ∑ j : ZMod n, ‖y j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rcases s with i | i
  · have hle : ‖x i‖ ^ 2 ≤ ∑ j : ZMod n, ‖x j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : ZMod n ↦ ‖x j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hm_pos : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hsq : (m : ℝ) + 2 ≤ ‖x i‖ ^ 2 := by
      change (m : ℝ) + 2 < ‖x i‖ at hws
      nlinarith
    linarith
  · have hle : ‖y i‖ ^ 2 ≤ ∑ j : ZMod n, ‖y j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : ZMod n ↦ ‖y j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hm_pos : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hsq : (m : ℝ) + 2 ≤ ‖y i‖ ^ 2 := by
      change (m : ℝ) + 2 < ‖y i‖ at hws
      nlinarith
    linarith

/-- Norm-product inequality for Haagerup pairs: because $x_0 = y_0 = 1$,
$\|x\|_2^2 + \|y\|_2^2 - 1 \le \|x\|_2^2 \cdot \|y\|_2^2$. -/
theorem haagerup_norm_sq_mul_ge {n : ℕ} [NeZero n] {x y : ZMod n → ℂ} (h : IsHaagerupPair x y) :
    (∑ i : ZMod n, ‖x i‖ ^ 2) + (∑ i : ZMod n, ‖y i‖ ^ 2) - 1 ≤
      (∑ i : ZMod n, ‖x i‖ ^ 2) * (∑ i : ZMod n, ‖y i‖ ^ 2) := by
  have hx_split := (Finset.add_sum_erase Finset.univ (fun i : ZMod n ↦ ‖x i‖ ^ 2)
    (Finset.mem_univ 0)).symm
  have hy_split := (Finset.add_sum_erase Finset.univ (fun i : ZMod n ↦ ‖y i‖ ^ 2)
    (Finset.mem_univ 0)).symm
  rw [h.1, norm_one, one_pow] at hx_split
  rw [h.2.1, norm_one, one_pow] at hy_split
  have hc : 0 ≤ ∑ i ∈ Finset.univ.erase (0 : ZMod n), ‖x i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd : 0 ≤ ∑ i ∈ Finset.univ.erase (0 : ZMod n), ‖y i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hx_split, hy_split]
  nlinarith [mul_nonneg hc hd]

private lemma one_le_sum_norm_sq_of_zero_eq_one {n : ℕ} [NeZero n] {x : ZMod n → ℂ}
    (hx0 : x 0 = 1) : 1 ≤ ∑ i : ZMod n, ‖x i‖ ^ 2 := by
  have hle := Finset.single_le_sum (f := fun i : ZMod n ↦ ‖x i‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : ZMod n))
  rwa [hx0, norm_one, one_pow] at hle

private lemma continuous_finset_sum' {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {ι : Type*} (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Haagerup's compactness reduction: if the set of cyclic $n$-roots in `ZMod n → ℂ` is infinite,
then there exist non-zero vectors `u, v : ZMod n → ℂ` with bi-disjoint time and frequency supports
(`HasBiDisjointSupport u v`). -/
theorem exists_biDisjointSupport_of_infinite_cyclicRoots {n : ℕ} [NeZero n]
    (hinf : {z : ZMod n → ℂ | IsCyclicRootVec z}.Infinite) :
    ∃ u v : ZMod n → ℂ, u ≠ 0 ∧ v ≠ 0 ∧ HasBiDisjointSupport u v := by
  choose xSeq ySeq hpair hnorm_sum using exists_unbounded_haagerupPair_of_infinite hinf
  let nx : ℕ → ℝ := fun m ↦ Real.sqrt (∑ i : ZMod n, ‖xSeq m i‖ ^ 2)
  let ny : ℕ → ℝ := fun m ↦ Real.sqrt (∑ i : ZMod n, ‖ySeq m i‖ ^ 2)
  have hnx_pos : ∀ m : ℕ, 0 < nx m := fun m ↦
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_sum_norm_sq_of_zero_eq_one (hpair m).1))
  have hny_pos : ∀ m : ℕ, 0 < ny m := fun m ↦
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_sum_norm_sq_of_zero_eq_one (hpair m).2.1))
  let uSeq : ℕ → (ZMod n → ℂ) := fun m ↦ ((nx m : ℂ)⁻¹) • xSeq m
  let vSeq : ℕ → (ZMod n → ℂ) := fun m ↦ ((ny m : ℂ)⁻¹) • ySeq m
  have hu_norm_sq : ∀ m : ℕ, ∑ i : ZMod n, ‖uSeq m i‖ ^ 2 = 1 := fun m ↦ by
    have hsq : ∑ i : ZMod n, ‖uSeq m i‖ ^ 2 =
        (nx m) ^ (-2 : ℤ) * ∑ i : ZMod n, ‖xSeq m i‖ ^ 2 := by
      dsimp [uSeq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (hnx_pos m).le, mul_pow, inv_pow, zpow_neg, zpow_ofNat]
    have hsum_ne : ∑ i : ZMod n, ‖xSeq m i‖ ^ 2 ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (one_le_sum_norm_sq_of_zero_eq_one (hpair m).1)).ne'
    rw [hsq, zpow_neg, zpow_ofNat, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      inv_mul_cancel₀ hsum_ne]
  have hv_norm_sq : ∀ m : ℕ, ∑ i : ZMod n, ‖vSeq m i‖ ^ 2 = 1 := fun m ↦ by
    have hsq : ∑ i : ZMod n, ‖vSeq m i‖ ^ 2 =
        (ny m) ^ (-2 : ℤ) * ∑ i : ZMod n, ‖ySeq m i‖ ^ 2 := by
      dsimp [vSeq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (hny_pos m).le, mul_pow, inv_pow, zpow_neg, zpow_ofNat]
    have hsum_ne : ∑ i : ZMod n, ‖ySeq m i‖ ^ 2 ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (one_le_sum_norm_sq_of_zero_eq_one (hpair m).2.1)).ne'
    rw [hsq, zpow_neg, zpow_ofNat, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      inv_mul_cancel₀ hsum_ne]
  have hmem_ball : ∀ m : ℕ,
      (uSeq m, vSeq m) ∈ Metric.closedBall (0 : (ZMod n → ℂ) × (ZMod n → ℂ)) 1 := by
    intro m
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_,
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_⟩
    · have hle : ‖uSeq m i‖ ^ 2 ≤ 1 := by
        rw [← hu_norm_sq m]
        exact Finset.single_le_sum (f := fun j : ZMod n ↦ ‖uSeq m j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      nlinarith [norm_nonneg (uSeq m i)]
    · have hle : ‖vSeq m i‖ ^ 2 ≤ 1 := by
        rw [← hv_norm_sq m]
        exact Finset.single_le_sum (f := fun j : ZMod n ↦ ‖vSeq m j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      nlinarith [norm_nonneg (vSeq m i)]
  obtain ⟨⟨u, v⟩, _, φ, hφ_mono, hφ_lim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hmem_ball
  have hu_lim : Filter.Tendsto (uSeq ∘ φ) Filter.atTop (𝓝 u) :=
    (Filter.Tendsto.fst_nhds hφ_lim)
  have hv_lim : Filter.Tendsto (vSeq ∘ φ) Filter.atTop (𝓝 v) :=
    (Filter.Tendsto.snd_nhds hφ_lim)
  have hcont_norm_sq : Continuous (fun w : ZMod n → ℂ ↦ ∑ i : ZMod n, ‖w i‖ ^ 2) :=
    continuous_finset_sum' _ _ fun i _ ↦ ((continuous_apply i).norm).pow 2
  have hu_sum_one : ∑ i : ZMod n, ‖u i‖ ^ 2 = 1 := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ ∑ i : ZMod n, ‖uSeq (φ k) i‖ ^ 2)
        Filter.atTop (𝓝 (∑ i : ZMod n, ‖u i‖ ^ 2)) :=
      (hcont_norm_sq.tendsto u).comp hu_lim
    have h2 : (fun k ↦ ∑ i : ZMod n, ‖uSeq (φ k) i‖ ^ 2) = fun _ ↦ (1 : ℝ) :=
      funext fun k ↦ hu_norm_sq (φ k)
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hv_sum_one : ∑ i : ZMod n, ‖v i‖ ^ 2 = 1 := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ ∑ i : ZMod n, ‖vSeq (φ k) i‖ ^ 2)
        Filter.atTop (𝓝 (∑ i : ZMod n, ‖v i‖ ^ 2)) :=
      (hcont_norm_sq.tendsto v).comp hv_lim
    have h2 : (fun k ↦ ∑ i : ZMod n, ‖vSeq (φ k) i‖ ^ 2) = fun _ ↦ (1 : ℝ) :=
      funext fun k ↦ hv_norm_sq (φ k)
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0] at hu_sum_one; simp at hu_sum_one
  have hv_ne : v ≠ 0 := by
    intro h0; rw [h0] at hv_sum_one; simp at hv_sum_one
  have hprod_inv_lim :
      Filter.Tendsto (fun k : ℕ ↦ (((nx (φ k) * ny (φ k) : ℝ) : ℂ))⁻¹)
        Filter.atTop (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_le : ∀ k : ℕ,
        ‖(((nx (φ k) * ny (φ k) : ℝ) : ℂ))⁻¹‖ ≤ (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
      intro k
      have hk_le : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
      have hprod_sq : (k : ℝ) + 1 ≤ (nx (φ k) * ny (φ k)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        have hmul_ge := haagerup_norm_sq_mul_ge (hpair (φ k))
        have hsum_ge := hnorm_sum (φ k)
        linarith
      have hsqrt_le : Real.sqrt ((k : ℝ) + 1) ≤ nx (φ k) * ny (φ k) := by
        rw [← Real.sqrt_sq (mul_nonneg (hnx_pos _).le (hny_pos _).le)]
        exact Real.sqrt_le_sqrt hprod_sq
      rw [norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (hnx_pos _).le (hny_pos _).le)]
      exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le ?_
    have hsqrt_top : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 1))
        Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    exact tendsto_inv_atTop_zero.comp hsqrt_top
  refine ⟨u, v, hu_ne, hv_ne, hasBiDisjointSupport_iff.mpr fun i ↦ ⟨?_, ?_⟩⟩
  · have hcoord_lim :
        Filter.Tendsto (fun k : ℕ ↦ uSeq (φ k) i * vSeq (φ k) i)
          Filter.atTop (𝓝 (u i * v i)) :=
      ((tendsto_pi_nhds.mp hu_lim i).mul (tendsto_pi_nhds.mp hv_lim i))
    have hcoord_eq : (fun k : ℕ ↦ uSeq (φ k) i * vSeq (φ k) i) =
        fun k : ℕ ↦ (((nx (φ k) * ny (φ k) : ℝ) : ℂ))⁻¹ := by
      ext k
      simp only [uSeq, vSeq, Pi.smul_apply, smul_eq_mul]
      calc (nx (φ k) : ℂ)⁻¹ * xSeq (φ k) i * ((ny (φ k) : ℂ)⁻¹ * ySeq (φ k) i)
          = ((nx (φ k) : ℂ)⁻¹ * (ny (φ k) : ℂ)⁻¹) * (xSeq (φ k) i * ySeq (φ k) i) := by ring
        _ = (((nx (φ k) * ny (φ k) : ℝ) : ℂ))⁻¹ := by
              rw [(hpair (φ k)).mul_eq_one i, mul_one, Complex.ofReal_mul, mul_inv]
    rw [hcoord_eq] at hcoord_lim
    exact tendsto_nhds_unique hcoord_lim hprod_inv_lim
  · have hcont_ft : Continuous (fun w : ZMod n → ℂ ↦ fourierTransform w i) := by
      simp only [fourierTransform_apply]
      exact continuous_const.mul (continuous_finset_sum' _ _ fun s _ ↦
        (continuous_apply s).mul continuous_const)
    have hcont_ift : Continuous (fun w : ZMod n → ℂ ↦ invFourierTransform w i) := by
      simp only [invFourierTransform_apply]
      exact continuous_const.mul (continuous_finset_sum' _ _ fun s _ ↦
        (continuous_apply s).mul continuous_const)
    have hfreq_lim :
        Filter.Tendsto
          (fun k : ℕ ↦ fourierTransform (uSeq (φ k)) i * invFourierTransform (vSeq (φ k)) i)
          Filter.atTop (𝓝 (fourierTransform u i * invFourierTransform v i)) :=
      ((hcont_ft.tendsto u).comp hu_lim).mul ((hcont_ift.tendsto v).comp hv_lim)
    have hfreq_eq :
        (fun k : ℕ ↦ fourierTransform (uSeq (φ k)) i * invFourierTransform (vSeq (φ k)) i) =
          fun k : ℕ ↦ (((nx (φ k) * ny (φ k) : ℝ) : ℂ))⁻¹ := by
      ext k
      dsimp [uSeq, vSeq]
      rw [fourierTransform_smul, invFourierTransform_smul, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
      calc (nx (φ k) : ℂ)⁻¹ * fourierTransform (xSeq (φ k)) i *
            ((ny (φ k) : ℂ)⁻¹ * invFourierTransform (ySeq (φ k)) i)
          = ((nx (φ k) : ℂ)⁻¹ * (ny (φ k) : ℂ)⁻¹) *
              (fourierTransform (xSeq (φ k)) i * invFourierTransform (ySeq (φ k)) i) := by ring
        _ = (((nx (φ k) * ny (φ k) : ℝ) : ℂ))⁻¹ := by
              rw [(hpair (φ k)).fourierTransform_mul_invFourierTransform_eq_one i, mul_one,
                Complex.ofReal_mul, mul_inv]
    rw [hfreq_eq] at hfreq_lim
    exact tendsto_nhds_unique hfreq_lim hprod_inv_lim

/-! #### Haagerup's Prime Finiteness Theorem -/

/-- Haagerup's prime finiteness theorem: for every prime $p$, the set of cyclic $p$-roots in
`ZMod p → ℂ` is finite. -/
theorem finite_cyclicRootVec_of_prime {p : ℕ} [Fact p.Prime] :
    {z : ZMod p → ℂ | IsCyclicRootVec z}.Finite := by
  by_contra hinf
  exact not_exists_biDisjointSupport_of_prime
    (exists_biDisjointSupport_of_infinite_cyclicRoots hinf)

/-- For every prime $p$, there are only finitely many CAZAC sequences on `ZMod p` with leading
entry `1`. -/
theorem finite_cazac_leadingEntryOne_of_prime {p : ℕ} [Fact p.Prime] :
    {x : ZMod p → ℂ | IsCAZAC x ∧ HasLeadingEntryOne x}.Finite := by
  have hunimod_fin : {z : ZMod p → ℂ | IsCyclicRootVec z ∧ IsUnimodular z}.Finite :=
    finite_cyclicRootVec_of_prime.subset fun _ h ↦ h.1
  rw [← Set.finite_coe_iff] at hunimod_fin ⊢
  exact (Equiv.finite_iff (cazacLeadingOneEquivUnimodularCyclicRoot p)).mpr hunimod_fin

/-- Unconditional validity of the Björck–Saffari cyclic $n$-roots conjecture at every prime order
$p$, under standard Lean axioms. -/
theorem bjorckSaffariConjectureAt_of_prime {p : ℕ} [Fact p.Prime] :
    Matrix.BjorckSaffariConjectureAt p := by
  rw [bjorckSaffariConjectureAt_iff_finite_cyclicRootVec]
  exact ⟨fun _ ↦ (Fact.out : p.Prime).squarefree, fun _ ↦ finite_cyclicRootVec_of_prime⟩

end HaagerupReduction

end Papers.arxiv_2608_06335
