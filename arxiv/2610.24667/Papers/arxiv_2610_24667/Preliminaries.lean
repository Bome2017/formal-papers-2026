module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hacène Belbachir, "Inverse trigonometric
   and hyperbolic identities,series and products for Lucas sequences", arXiv:2610.24667,
   https://arxiv.org/abs/2610.24667. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_24667/README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.MetallicPell
public import PaperLib.Algebra.LinearRecurrence.TwoSidedLucas
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Unified Inverse Tangent Operators, Generalized Binet Sequences, and Telescoping Preliminaries

This module develops the foundational infrastructure of Sections 1 and 2 of Belbachir
(`arXiv:2610.24667`), unifying circular and hyperbolic inverse tangent identities, generalized
Fibonacci and companion Lucas sequences in Binet normalization, parameter scalings and Chebyshev
evaluations, positivity and monotonicity properties, and general signed telescoping summation and
infinite-product machinery under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_24667.invTrig`, `artanh_neg`, `AdmissibleAdd`, `invTrig_sub_mul_eq`,
  `two_mul_invTrig`, `arctan_add_eq_two_mul_arctan_of_pos`, `exp_two_mul_artanh`,
  `exp_zpow_two_mul_artanh`: unified circular/hyperbolic inverse tangent identities.
* `Papers.arxiv_2610_24667.disc`, `sqrtDisc`, `domRoot`, `genFib`, `genLucas`, `binetW`:
  discriminant $\Delta = x^2 + 4$, $\delta = \sqrt{\Delta}$, dominant root $\alpha = (x+\delta)/2$,
  two-sided sequences $U_n(x)$, $V_n(x)$, and $W_{i,n}(x) = \alpha^n + (-1)^{i+n}\alpha^{-n}$.
* `Papers.arxiv_2610_24667.binetW_add_sub_sign`, `binetW_add_mul_sub`,
  `binetW_two_sq_sub_one_sq`, `binetW_one_mul_two`, `binetW_two_add_one`, `binetW_two_sub_one`:
  addition/subtraction, Catalan, and Simson/duplication identities, plus Fibonacci/Lucas ($x = 1$),
  Pell/Pell–Lucas ($x = 2$), hyperbolic ($x = 2\sinh\tau$), scaling, and Chebyshev reductions.
* `Papers.arxiv_2610_24667.binetW_pos`, `binetW_lt_binetW_of_same_parity`,
  `binetW_mono_of_one_le`, `binetW_lt_binetW_of_one_le`, `summable_invTrig_const_div_binetW`,
  `sum_range_sign_sub`, `sum_range_sign_sub_one`, `hasSum_sign_sub`, `hasSum_sign_sub_one`,
  `prod_zpow_one_add_div_one_sub_eq_exp`, `hasProd_zpow_one_add_div_one_sub_of_hasSum_artanh`.

## Source correspondence

* `Trig1_arxiv_final.tex`, Section 1: `\label{addition}`
  (`invTrig`, `AdmissibleAdd`, `invTrig_sub_mul_eq`).
* `Trig1_arxiv_final.tex`, Section 2: `\label{binet}`, Lemma 2.1
  `\label{ids}`, `\label{dup}`
  (`two_mul_invTrig`, `arctan_add_eq_two_mul_arctan_of_pos`), $x = 2\sinh\tau$
  (`two_mul_sinh_pos`, `domRoot_two_mul_sinh`, `log_domRoot_two_mul_sinh`, `binetW_two_mul_sinh`),
  two-parameter scaling, and Chebyshev evaluations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_24667

/-! ### Part 1: Unified Inverse Tangent / Hyperbolic Tangent and Addition/Duplication Laws -/

private lemma exp_int_mul_real (k : ℤ) (y : ℝ) : Real.exp ((k : ℝ) * y) = Real.exp y ^ k := by
  rw [mul_comm, Real.exp_mul, Real.rpow_intCast]

/-- Oddness $\mathrm{artanh}(-t) = -\mathrm{artanh}(t)$ for every $t \in \mathbb{R}$. -/
theorem artanh_neg (t : ℝ) : Real.artanh (-t) = -Real.artanh t := by
  rw [Real.artanh, Real.artanh]
  have hdiv : (1 + -t) / (1 - -t) = ((1 + t) / (1 - t))⁻¹ := by rw [inv_div]; ring_nf
  rw [hdiv, Real.sqrt_inv, Real.log_inv]

/-- Unified inverse circular/hyperbolic tangent operator $T_\theta(t)$, equal to $\arctan(t)$
when $\theta = 1$ and $\mathrm{artanh}(t)$ otherwise (in particular when $\theta = -1$). -/
noncomputable def invTrig (θ : ℤ) (t : ℝ) : ℝ := if θ = 1 then Real.arctan t else Real.artanh t

/-- Definitional unfolding of `invTrig`. -/
theorem invTrig_def (θ : ℤ) (t : ℝ) :
    invTrig θ t = if θ = 1 then Real.arctan t else Real.artanh t := by rfl
/-- At sign $\theta = 1$, `invTrig` evaluates to `Real.arctan`. -/
@[simp, grind =] theorem invTrig_one (t : ℝ) : invTrig 1 t = Real.arctan t := by rfl
/-- At sign $\theta = -1$, `invTrig` evaluates to `Real.artanh`. -/
@[simp, grind =] theorem invTrig_neg_one (t : ℝ) : invTrig (-1) t = Real.artanh t := by
  simp [invTrig_def]
/-- Evaluation `invTrig θ 0 = 0` for every $\theta \in \mathbb{Z}$. -/
@[simp] theorem invTrig_zero (θ : ℤ) : invTrig θ 0 = 0 := by rw [invTrig_def]; split_ifs <;> simp
/-- Oddness `invTrig θ (-t) = -invTrig θ t` for all $\theta \in \mathbb{Z}$, $t \in \mathbb{R}$. -/
@[simp] theorem invTrig_neg (θ : ℤ) (t : ℝ) : invTrig θ (-t) = -invTrig θ t := by
  rw [invTrig_def, invTrig_def]; split_ifs <;> simp [artanh_neg]

/-- Domain admissibility predicate for the unified two-term addition/subtraction formula of
$T_\theta$: requires $-1 < ab$ ($\theta = 1, \eta = 1$) or $ab < 1$ ($\theta = 1, \eta = -1$),
and $|a| < 1 \wedge |b| < 1$ on the hyperbolic branch $\theta = -1$. -/
def AdmissibleAdd (θ η : ℤ) (a b : ℝ) : Prop :=
  (θ = 1 → (η = 1 → -1 < a * b) ∧ (η = -1 → a * b < 1)) ∧ (θ = -1 → |a| < 1 ∧ |b| < 1)

/-- Definitional unfolding of `AdmissibleAdd`. -/
theorem admissibleAdd_def (θ η : ℤ) (a b : ℝ) :
    AdmissibleAdd θ η a b = ((θ = 1 → (η = 1 → -1 < a * b) ∧ (η = -1 → a * b < 1)) ∧
      (θ = -1 → |a| < 1 ∧ |b| < 1)) := by rfl
/-- Equivalence characterization of `AdmissibleAdd θ η a b`. -/
@[grind =] theorem admissibleAdd_iff {θ η : ℤ} {a b : ℝ} :
    AdmissibleAdd θ η a b ↔ (θ = 1 → (η = 1 → -1 < a * b) ∧ (η = -1 → a * b < 1)) ∧
      (θ = -1 → |a| < 1 ∧ |b| < 1) := by rfl
/-- Circular specialization of `AdmissibleAdd` at $\theta = 1$. -/
@[simp, grind =] theorem admissibleAdd_one_iff {η : ℤ} {a b : ℝ} :
    AdmissibleAdd 1 η a b ↔ (η = 1 → -1 < a * b) ∧ (η = -1 → a * b < 1) := by simp [AdmissibleAdd]
/-- Hyperbolic specialization of `AdmissibleAdd` at $\theta = -1$. -/
@[simp, grind =] theorem admissibleAdd_neg_one_iff {η : ℤ} {a b : ℝ} :
    AdmissibleAdd (-1) η a b ↔ |a| < 1 ∧ |b| < 1 := by simp [AdmissibleAdd]

private lemma cast_sign_sq {η : ℤ} (hη : η = 1 ∨ η = -1) : (η : ℝ) ^ 2 = 1 := by
  rcases hη with rfl | rfl <;> norm_num

/-- Algebraic identity $1 - \left(\frac{a - \eta b}{1 - \eta a b}\right)^2 =
\frac{(1 - a^2)(1 - b^2)}{(1 - \eta a b)^2}$ when $\eta \in \{1, -1\}$ and $1 - \eta a b \neq 0$. -/
theorem one_sub_sq_add_arg {η : ℤ} (hη : η = 1 ∨ η = -1) {a b : ℝ}
    (hden : 1 - (η : ℝ) * a * b ≠ 0) :
    1 - ((a - (η : ℝ) * b) / (1 - (η : ℝ) * a * b)) ^ 2 =
      (1 - a ^ 2) * (1 - b ^ 2) / (1 - (η : ℝ) * a * b) ^ 2 := by
  rw [div_pow, one_sub_div (pow_ne_zero 2 hden)]
  congr 1; linear_combination (a ^ 2 * b ^ 2 - b ^ 2) * cast_sign_sq hη

/-- For $\eta \in \{1, -1\}$ and $|a| < 1$, $|b| < 1$, one has $0 < 1 - \eta a b$. -/
theorem one_sub_sign_mul_pos {η : ℤ} (hη : η = 1 ∨ η = -1) {a b : ℝ}
    (ha : |a| < 1) (hb : |b| < 1) : 0 < 1 - (η : ℝ) * a * b := by
  have hab : |a * b| < 1 := by
    rw [abs_mul]; exact (show |a| * |b| ≤ |a| * 1 by gcongr).trans_lt (by simpa using ha)
  rcases hη with rfl | rfl
  · simp only [Int.cast_one, one_mul]; linarith [le_abs_self (a * b)]
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]; linarith [neg_le_abs (a * b)]

/-- Open unit interval closure: for $\eta \in \{1, -1\}$, $|a| < 1$, and $|b| < 1$,
$\left|\frac{a - \eta b}{1 - \eta a b}\right| < 1$. -/
theorem abs_sub_sign_div_lt_one {η : ℤ} (hη : η = 1 ∨ η = -1) {a b : ℝ}
    (ha : |a| < 1) (hb : |b| < 1) : |(a - (η : ℝ) * b) / (1 - (η : ℝ) * a * b)| < 1 := by
  have hden := one_sub_sign_mul_pos hη ha hb
  have ha2 : 0 < 1 - a ^ 2 := by linarith [sq_lt_sq.mpr (show |a| < |1| by simpa using ha)]
  have hb2 : 0 < 1 - b ^ 2 := by linarith [sq_lt_sq.mpr (show |b| < |1| by simpa using hb)]
  have hpos : 0 < 1 - ((a - (η : ℝ) * b) / (1 - (η : ℝ) * a * b)) ^ 2 := by
    rw [one_sub_sq_add_arg hη hden.ne']; positivity
  simpa using sq_lt_sq.mp (show ((a - (η : ℝ) * b) / (1 - (η : ℝ) * a * b)) ^ 2 < 1 ^ 2 by
    linarith)

/-- Exponential identity $\exp(2\,\mathrm{artanh}(a)) = \frac{1 + a}{1 - a}$ for $|a| < 1$. -/
theorem exp_two_mul_artanh {a : ℝ} (ha : |a| < 1) :
    Real.exp (2 * Real.artanh a) = (1 + a) / (1 - a) := by
  have hmem : a ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp ha
  have hpos : 0 ≤ (1 + a) / (1 - a) := div_nonneg (by linarith [hmem.1]) (by linarith [hmem.2])
  rw [two_mul, Real.exp_add, Real.exp_artanh hmem, ← sq, Real.sq_sqrt hpos]

/-- Integer-power exponential identity $\exp(k \cdot 2\,\mathrm{artanh}(a)) =
\left(\frac{1 + a}{1 - a}\right)^k$ for all $k \in \mathbb{Z}$ and $|a| < 1$. -/
theorem exp_zpow_two_mul_artanh (k : ℤ) {a : ℝ} (ha : |a| < 1) :
    Real.exp ((k : ℝ) * (2 * Real.artanh a)) = ((1 + a) / (1 - a)) ^ k := by
  rw [exp_int_mul_real, exp_two_mul_artanh ha]

/-- **Unified inverse tangent and inverse hyperbolic tangent addition/subtraction formula.**
For signs $\theta, \eta \in \{1, -1\}$ and real arguments $a, b$ satisfying `AdmissibleAdd θ η a b`,
$T_\theta(a) - \eta\,T_\theta(b) = T_\theta((a - \eta b) / (1 + \eta\theta a b))$. -/
theorem invTrig_sub_mul_eq {θ η : ℤ} (hθ : θ = 1 ∨ θ = -1) (hη : η = 1 ∨ η = -1)
    {a b : ℝ} (hab : AdmissibleAdd θ η a b) :
    invTrig θ a - (η : ℝ) * invTrig θ b =
      invTrig θ ((a - (η : ℝ) * b) / (1 + (η : ℝ) * (θ : ℝ) * a * b)) := by
  rcases hθ with rfl | rfl
  · rw [admissibleAdd_one_iff] at hab
    rcases hη with rfl | rfl
    · have hab' : a * (-b) < 1 := by linarith [hab.1 rfl]
      simp only [invTrig_one, Int.cast_one, one_mul, sub_eq_add_neg]
      rw [← Real.arctan_neg b, Real.arctan_add hab']; congr 1; ring
    · simp only [invTrig_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add]
      rw [Real.arctan_add (hab.2 rfl)]; congr 2
  · rw [admissibleAdd_neg_one_iff] at hab; rcases hab with ⟨ha, hb⟩
    simp only [invTrig_neg_one, Int.cast_neg, Int.cast_one, mul_neg, mul_one]
    rw [show 1 + -(η : ℝ) * a * b = 1 - (η : ℝ) * a * b by ring]
    let u : ℝ := (a - (η : ℝ) * b) / (1 - (η : ℝ) * a * b)
    have hu := abs_sub_sign_div_lt_one hη ha hb
    have hden := (one_sub_sign_mul_pos hη ha hb).ne'
    have hpu : 1 + u = (1 + a) * (1 - (η : ℝ) * b) / (1 - (η : ℝ) * a * b) := by
      dsimp only [u]; rw [one_add_div hden]; congr 1; ring
    have hmu : 1 - u = (1 - a) * (1 + (η : ℝ) * b) / (1 - (η : ℝ) * a * b) := by
      dsimp only [u]; rw [one_sub_div hden]; congr 1; ring
    have hquot : (1 + u) / (1 - u) =
        ((1 + a) / (1 - a)) * ((1 - (η : ℝ) * b) / (1 + (η : ℝ) * b)) := by
      rw [hpu, hmu, div_div_div_cancel_right₀ hden, mul_div_mul_comm]
    suffices hexp : Real.exp (2 * (Real.artanh a - (η : ℝ) * Real.artanh b)) =
        Real.exp (2 * Real.artanh u) from by linarith [Real.exp_injective hexp]
    rw [exp_two_mul_artanh hu, hquot]
    rcases hη with rfl | rfl
    · simp only [Int.cast_one, one_mul, mul_sub, Real.exp_sub, exp_two_mul_artanh ha,
        exp_two_mul_artanh hb, div_div_eq_mul_div]; ring
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add, mul_add,
        Real.exp_add, exp_two_mul_artanh ha, exp_two_mul_artanh hb]; ring

/-- **Unified duplication formula for $T_\theta$.** For $\theta \in \{1, -1\}$ and $|t| < 1$,
$2\,T_\theta(t) = T_\theta(2t / (1 - \theta t^2))$. -/
theorem two_mul_invTrig {θ : ℤ} (hθ : θ = 1 ∨ θ = -1) {t : ℝ} (ht : |t| < 1) :
    2 * invTrig θ t = invTrig θ (2 * t / (1 - (θ : ℝ) * t ^ 2)) := by
  have ht2 : t * t < 1 := by linarith [sq_lt_sq.mpr (show |t| < |1| by simpa using ht)]
  have hab : AdmissibleAdd θ (-1) t t :=
    admissibleAdd_iff.mpr ⟨fun _ ↦ ⟨fun h ↦ by omega, fun _ ↦ ht2⟩, fun _ ↦ ⟨ht, ht⟩⟩
  have h := invTrig_sub_mul_eq hθ (Or.inr rfl) hab
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add, ← two_mul] at h
  convert h using 2; ring

/-- Quadratic-bound variant of `two_mul_invTrig` for $t^2 < 1$. -/
theorem two_mul_invTrig_of_sq_lt_one {θ : ℤ} (hθ : θ = 1 ∨ θ = -1) {t : ℝ} (ht : t ^ 2 < 1) :
    2 * invTrig θ t = invTrig θ (2 * t / (1 - (θ : ℝ) * t ^ 2)) :=
  two_mul_invTrig hθ (by simpa using sq_lt_sq.mp (show t ^ 2 < 1 ^ 2 by linarith))

/-- **Global positive-argument arctangent sum-to-duplication identity.** For arbitrary positive
real numbers $a, b, t > 0$ (including $t = 1$ and $t > 1$) satisfying
$(a + b)(1 - t^2) = 2t(1 - ab)$, one has $\arctan(a) + \arctan(b) = 2\arctan(t)$. -/
theorem arctan_add_eq_two_mul_arctan_of_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (heq : (a + b) * (1 - t ^ 2) = 2 * t * (1 - a * b)) :
    Real.arctan a + Real.arctan b = 2 * Real.arctan t := by
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have ht2 : 0 < 1 - t ^ 2 := by nlinarith
    have hab : 0 < 1 - a * b := by
      have hpos : 0 < 2 * t * (1 - a * b) := by rw [← heq]; positivity
      nlinarith
    have hdiv : (a + b) / (1 - a * b) = 2 * t / (1 - t ^ 2) :=
      (div_eq_div_iff hab.ne' ht2.ne').mpr (by linarith)
    rw [Real.arctan_add (by linarith), hdiv, Real.two_mul_arctan (by linarith) hlt]
  · simp only [one_pow, sub_self, mul_zero] at heq
    have hb_eq : b = a⁻¹ := by field_simp [ha.ne']; nlinarith
    rw [hb_eq, Real.arctan_inv_of_pos ha, Real.arctan_one]; ring
  · have ht2 : 1 - t ^ 2 < 0 := by nlinarith
    have hab : 1 - a * b < 0 := by
      have hneg : 2 * t * (1 - a * b) < 0 := by
        rw [← heq]; exact mul_neg_of_pos_of_neg (by positivity) ht2
      nlinarith
    have hdiv : (a + b) / (1 - a * b) = 2 * t / (1 - t ^ 2) :=
      (div_eq_div_iff hab.ne ht2.ne).mpr (by linarith)
    rw [Real.arctan_add_eq_add_pi (by linarith) ha, hdiv, Real.two_mul_arctan_add_pi hgt]

/-- Quotient-equality corollary of `arctan_add_eq_two_mul_arctan_of_pos` when $1 - t^2$ and
$1 - ab$ have the same strict sign. -/
theorem arctan_add_eq_two_mul_arctan_of_div_eq {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (hdiv : 2 * t / (1 - t ^ 2) = (a + b) / (1 - a * b))
    (hsign : 0 < (1 - t ^ 2) * (1 - a * b)) :
    Real.arctan a + Real.arctan b = 2 * Real.arctan t := by
  have ht2 : 1 - t ^ 2 ≠ 0 := fun h0 ↦ by simp [h0] at hsign
  have hab : 1 - a * b ≠ 0 := fun h0 ↦ by simp [h0] at hsign
  exact arctan_add_eq_two_mul_arctan_of_pos ha hb ht ((div_eq_div_iff ht2 hab).mp hdiv).symm

/-! ### Part 2: Generalized Fibonacci/Lucas Parameters and Normalized Binet Sequence -/

/-- Discriminant $\Delta(x) = x^2 + 4$ of the characteristic polynomial $z^2 - xz - 1$. -/
def disc (x : ℝ) : ℝ := x ^ 2 + 4
/-- Definitional unfolding of `disc`. -/
theorem disc_def (x : ℝ) : disc x = x ^ 2 + 4 := by rfl
/-- Strict positivity $\Delta(x) > 0$ for every $x \in \mathbb{R}$. -/
theorem disc_pos (x : ℝ) : 0 < disc x := by rw [disc_def]; positivity
/-- Strict lower bound $4 < \Delta(x)$ whenever $x \neq 0$. -/
theorem four_lt_disc {x : ℝ} (hx : x ≠ 0) : 4 < disc x := by
  rw [disc_def]; linarith [sq_pos_of_ne_zero hx]
private lemma disc_neg (x : ℝ) : disc (-x) = disc x := by rw [disc_def, disc_def, neg_sq]

/-- Square root $\delta(x) = \sqrt{x^2 + 4}$ of the discriminant. -/
noncomputable def sqrtDisc (x : ℝ) : ℝ := √(disc x)
/-- Definitional unfolding of `sqrtDisc`. -/
theorem sqrtDisc_def (x : ℝ) : sqrtDisc x = √(disc x) := by rfl
/-- Strict positivity $\delta(x) > 0$ for every $x \in \mathbb{R}$. -/
theorem sqrtDisc_pos (x : ℝ) : 0 < sqrtDisc x := Real.sqrt_pos_of_pos (disc_pos x)
/-- Nonvanishing $\delta(x) \neq 0$ for every $x \in \mathbb{R}$. -/
theorem sqrtDisc_ne_zero (x : ℝ) : sqrtDisc x ≠ 0 := (sqrtDisc_pos x).ne'
/-- Identity $\delta(x)^2 = x^2 + 4$ for every $x \in \mathbb{R}$. -/
@[simp] theorem sq_sqrtDisc (x : ℝ) : sqrtDisc x ^ 2 = x ^ 2 + 4 := by
  rw [sqrtDisc_def, Real.sq_sqrt (disc_pos x).le, disc_def]
private lemma sqrtDisc_neg (x : ℝ) : sqrtDisc (-x) = sqrtDisc x := by
  rw [sqrtDisc_def, sqrtDisc_def, disc_neg]
/-- Strict lower bound $2 < \delta(x)$ for $0 < x$. -/
theorem two_lt_sqrtDisc {x : ℝ} (hx : 0 < x) : 2 < sqrtDisc x := by
  rw [sqrtDisc_def, ← Real.sqrt_sq zero_le_two]
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith [four_lt_disc hx.ne'])

/-- Dominant root $\alpha(x) = (x + \sqrt{x^2 + 4}) / 2$ of $z^2 = xz + 1$. -/
noncomputable def domRoot (x : ℝ) : ℝ := (x + sqrtDisc x) / 2
/-- Definitional unfolding of `domRoot`. -/
theorem domRoot_def (x : ℝ) : domRoot x = (x + sqrtDisc x) / 2 := by rfl
/-- Strict positivity $\alpha(x) > 0$ for every real parameter $x \in \mathbb{R}$. -/
theorem domRoot_pos (x : ℝ) : 0 < domRoot x := by
  have hlt : |x| < sqrtDisc x :=
    lt_of_pow_lt_pow_left₀ 2 (sqrtDisc_pos x).le (by rw [sq_abs, sq_sqrtDisc]; linarith)
  rw [domRoot_def]; linarith [neg_le_abs x]
/-- Nonvanishing $\alpha(x) \neq 0$ for every $x \in \mathbb{R}$. -/
theorem domRoot_ne_zero (x : ℝ) : domRoot x ≠ 0 := (domRoot_pos x).ne'
/-- For $0 < x$, the dominant root satisfies $1 < \alpha(x)$. -/
theorem one_lt_domRoot {x : ℝ} (hx : 0 < x) : 1 < domRoot x := by
  rw [domRoot_def]; linarith [two_lt_sqrtDisc hx]
/-- Characteristic quadratic equation $\alpha(x)^2 = x\alpha(x) + 1$. -/
theorem domRoot_sq (x : ℝ) : domRoot x ^ 2 = x * domRoot x + 1 := by
  rw [domRoot_def]; linear_combination (1 / 4 : ℝ) * sq_sqrtDisc x
/-- Conjugate root identity $(x - \delta(x)) / 2 = -\alpha(x)^{-1}$. -/
theorem conjRoot_eq_neg_inv_domRoot (x : ℝ) : (x - sqrtDisc x) / 2 = -(domRoot x)⁻¹ := by
  have hprod : ((x - sqrtDisc x) / 2) * domRoot x = -1 := by
    rw [domRoot_def]; linear_combination -(1 / 4 : ℝ) * sq_sqrtDisc x
  rw [eq_neg_iff_add_eq_zero]; field_simp [domRoot_ne_zero x]; linarith

private lemma domRoot_sub_inv (x : ℝ) : domRoot x - (domRoot x)⁻¹ = x := by
  have h := conjRoot_eq_neg_inv_domRoot x; nth_rw 1 [domRoot_def]; linarith
private lemma domRoot_add_inv (x : ℝ) : domRoot x + (domRoot x)⁻¹ = sqrtDisc x := by
  have h := conjRoot_eq_neg_inv_domRoot x; nth_rw 1 [domRoot_def]; linarith
private lemma domRoot_neg_param (x : ℝ) : domRoot (-x) = (domRoot x)⁻¹ := by
  have h := conjRoot_eq_neg_inv_domRoot x; rw [domRoot_def, sqrtDisc_neg]; linarith

/-- Two-sided generalized Fibonacci sequence $U_n(x) = U_n(x, -1)$ indexed by $n \in \mathbb{Z}$. -/
noncomputable def genFib (x : ℝ) (n : ℤ) : ℝ := LinearRecurrence.lucasUZ x (-1) n
/-- Definitional unfolding of `genFib`. -/
theorem genFib_def (x : ℝ) (n : ℤ) : genFib x n = LinearRecurrence.lucasUZ x (-1) n := by rfl
/-- Compatibility of `genFib` on natural indices with `LinearRecurrence.kFib`. -/
@[simp, grind =] theorem genFib_natCast (x : ℝ) (n : ℕ) :
    genFib x n = LinearRecurrence.kFib x n := by rfl
/-- Initial value $U_0(x) = 0$. -/
@[simp, grind =] theorem genFib_zero (x : ℝ) : genFib x 0 = 0 := by rfl
/-- Initial value $U_1(x) = 1$. -/
@[simp, grind =] theorem genFib_one (x : ℝ) : genFib x 1 = 1 := by rfl
/-- Two-sided two-step recurrence $U_{n+2}(x) = x U_{n+1}(x) + U_n(x)$. -/
theorem genFib_add_two (x : ℝ) (n : ℤ) :
    genFib x (n + 2) = x * genFib x (n + 1) + genFib x n := by
  have h := LinearRecurrence.lucasUZ_add_two (p := x) (q := (-1 : ℝ)) (by norm_num) n
  simp only [← genFib_def] at h; linarith
/-- Shifted two-sided recurrence $U_{n+1}(x) = x U_n(x) + U_{n-1}(x)$. -/
theorem genFib_add_one (x : ℝ) (n : ℤ) : genFib x (n + 1) = x * genFib x n + genFib x (n - 1) := by
  simpa only [sub_add_cancel, show n - 1 + 2 = n + 1 by ring] using genFib_add_two x (n - 1)
/-- Negative-index reflection $U_{-n}(x) = (-1)^{n+1} U_n(x)$ for all $n \in \mathbb{Z}$. -/
theorem genFib_neg (x : ℝ) (n : ℤ) : genFib x (-n) = (-1 : ℝ) ^ (n + 1) * genFib x n := by
  rw [genFib_def, genFib_def, LinearRecurrence.lucasUZ_neg (by norm_num),
    zpow_add_one₀ (by norm_num), div_eq_mul_inv, ← zpow_neg]
  have hpar : (-1 : ℝ) ^ (-n) = (-1 : ℝ) ^ n := by
    rw [show -n = n - 2 * n by ring, zpow_sub₀ (by norm_num), zpow_mul]; norm_num
  rw [hpar]; ring

/-- Two-sided companion Lucas sequence $V_n(x) = V_n(x, -1)$ indexed by $n \in \mathbb{Z}$. -/
noncomputable def genLucas (x : ℝ) (n : ℤ) : ℝ := LinearRecurrence.lucasVZ x (-1) n
/-- Definitional unfolding of `genLucas`. -/
theorem genLucas_def (x : ℝ) (n : ℤ) : genLucas x n = LinearRecurrence.lucasVZ x (-1) n := by rfl
/-- Compatibility of `genLucas` on natural indices with `LinearRecurrence.kLucas`. -/
@[simp, grind =] theorem genLucas_natCast (x : ℝ) (n : ℕ) :
    genLucas x n = LinearRecurrence.kLucas x n := by rfl
/-- Initial value $V_0(x) = 2$. -/
@[simp, grind =] theorem genLucas_zero (x : ℝ) : genLucas x 0 = 2 := by rfl
/-- Initial value $V_1(x) = x$. -/
@[simp, grind =] theorem genLucas_one (x : ℝ) : genLucas x 1 = x := by rfl
/-- Two-sided two-step recurrence $V_{n+2}(x) = x V_{n+1}(x) + V_n(x)$. -/
theorem genLucas_add_two (x : ℝ) (n : ℤ) :
    genLucas x (n + 2) = x * genLucas x (n + 1) + genLucas x n := by
  have h := LinearRecurrence.lucasVZ_add_two (p := x) (q := (-1 : ℝ)) (by norm_num) n
  simp only [← genLucas_def] at h; linarith
/-- Shifted two-sided recurrence $V_{n+1}(x) = x V_n(x) + V_{n-1}(x)$. -/
theorem genLucas_add_one (x : ℝ) (n : ℤ) :
    genLucas x (n + 1) = x * genLucas x n + genLucas x (n - 1) := by
  simpa only [sub_add_cancel, show n - 1 + 2 = n + 1 by ring] using genLucas_add_two x (n - 1)
/-- Negative-index reflection $V_{-n}(x) = (-1)^n V_n(x)$ for all $n \in \mathbb{Z}$. -/
theorem genLucas_neg (x : ℝ) (n : ℤ) : genLucas x (-n) = (-1 : ℝ) ^ n * genLucas x n := by
  rw [genLucas_def, genLucas_def, LinearRecurrence.lucasVZ_neg (by norm_num),
    div_eq_mul_inv, ← zpow_neg]
  have hpar : (-1 : ℝ) ^ (-n) = (-1 : ℝ) ^ n := by
    rw [show -n = n - 2 * n by ring, zpow_sub₀ (by norm_num), zpow_mul]; norm_num
  rw [hpar, mul_comm]

/-- Normalized Binet sequence $W_{i, n}(x) = \alpha(x)^n + (-1)^{i + n} \alpha(x)^{-n}$. -/
noncomputable def binetW (x : ℝ) (i : ℕ) (n : ℤ) : ℝ :=
  domRoot x ^ n + (-1 : ℝ) ^ ((i : ℤ) + n) * domRoot x ^ (-n)
/-- Definitional unfolding of `binetW`. -/
theorem binetW_def (x : ℝ) (i : ℕ) (n : ℤ) :
    binetW x i n = domRoot x ^ n + (-1 : ℝ) ^ ((i : ℤ) + n) * domRoot x ^ (-n) := by rfl

private lemma neg_inv_domRoot_zpow (x : ℝ) (n : ℤ) :
    (-(domRoot x)⁻¹) ^ n = (-1 : ℝ) ^ n * domRoot x ^ (-n) := by
  rw [show -(domRoot x)⁻¹ = (-1 : ℝ) * (domRoot x)⁻¹ by ring, mul_zpow, inv_zpow', zpow_neg]

/-- Binet normalization $W_{1,n}(x) = \delta(x) U_n(x)$ for all $x \in \mathbb{R}$,
$n \in \mathbb{Z}$. -/
theorem binetW_one_eq_sqrtDisc_mul_genFib (x : ℝ) (n : ℤ) :
    binetW x 1 n = sqrtDisc x * genFib x n := by
  have hα := domRoot_ne_zero x
  have h := LinearRecurrence.sub_mul_lucasUZ_eq_sub_zpow hα (neg_ne_zero.mpr (inv_ne_zero hα)) n
  have hsum : domRoot x + -(domRoot x)⁻¹ = x := by linear_combination domRoot_sub_inv x
  have hprod : domRoot x * -(domRoot x)⁻¹ = -1 := by field_simp [hα]
  have hdiff : domRoot x - -(domRoot x)⁻¹ = sqrtDisc x := by linear_combination domRoot_add_inv x
  rw [hsum, hprod, hdiff, ← genFib_def, neg_inv_domRoot_zpow] at h
  rw [binetW_def, Nat.cast_one, zpow_add₀ (by norm_num), zpow_one]; linarith

/-- Binet representation $W_{2,n}(x) = V_n(x)$ for all $x \in \mathbb{R}$ and $n \in \mathbb{Z}$. -/
theorem binetW_two_eq_genLucas (x : ℝ) (n : ℤ) : binetW x 2 n = genLucas x n := by
  have hα := domRoot_ne_zero x
  have h := LinearRecurrence.lucasVZ_eq_add_zpow hα (neg_ne_zero.mpr (inv_ne_zero hα)) n
  have hsum : domRoot x + -(domRoot x)⁻¹ = x := by linear_combination domRoot_sub_inv x
  have hprod : domRoot x * -(domRoot x)⁻¹ = -1 := by field_simp [hα]
  rw [hsum, hprod, ← genLucas_def, neg_inv_domRoot_zpow] at h
  rw [binetW_def, show ((2 : ℕ) : ℤ) = 2 from rfl, zpow_add₀ (by norm_num),
    show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_mul]; linarith

/-- Initial value $W_{1,0}(x) = 0$. -/
@[simp] theorem binetW_one_zero (x : ℝ) : binetW x 1 0 = 0 := by
  rw [binetW_one_eq_sqrtDisc_mul_genFib, genFib_zero, mul_zero]
/-- Initial value $W_{1,1}(x) = \delta(x)$. -/
@[simp] theorem binetW_one_one (x : ℝ) : binetW x 1 1 = sqrtDisc x := by
  rw [binetW_one_eq_sqrtDisc_mul_genFib, genFib_one, mul_one]
/-- Initial value $W_{2,0}(x) = 2$. -/
@[simp] theorem binetW_two_zero (x : ℝ) : binetW x 2 0 = 2 := by
  rw [binetW_two_eq_genLucas, genLucas_zero]
/-- Initial value $W_{2,1}(x) = x$. -/
@[simp] theorem binetW_two_one (x : ℝ) : binetW x 2 1 = x := by
  rw [binetW_two_eq_genLucas, genLucas_one]
private lemma binetW_one_two (x : ℝ) : binetW x 1 2 = x * sqrtDisc x := by
  rw [binetW_one_eq_sqrtDisc_mul_genFib, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, genFib_natCast,
    LinearRecurrence.kFib_two, mul_comm]
private lemma binetW_two_two (x : ℝ) : binetW x 2 2 = x ^ 2 + 2 := by
  rw [binetW_two_eq_genLucas, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, genLucas_natCast,
    LinearRecurrence.kLucas_two]

/-- Three-term recurrence $W_{i,n+1}(x) = x W_{i,n}(x) + W_{i,n-1}(x)$. -/
theorem binetW_add_one (x : ℝ) (i : ℕ) (n : ℤ) :
    binetW x i (n + 1) = x * binetW x i n + binetW x i (n - 1) := by
  have hα := domRoot_ne_zero x
  simp only [binetW_def]
  have h1 : domRoot x ^ (n + 1) = domRoot x ^ (n - 1) * domRoot x ^ 2 := by
    rw [show n + 1 = n - 1 + 2 by ring, zpow_add₀ hα, zpow_two, sq]
  have h2 : domRoot x ^ n = domRoot x ^ (n - 1) * domRoot x := by
    rw [← zpow_add_one₀ hα]; congr 1; ring
  have h3 : domRoot x ^ (-(n - 1)) = domRoot x ^ (-(n + 1)) * domRoot x ^ 2 := by
    rw [show -(n - 1) = -(n + 1) + 2 by ring, zpow_add₀ hα, zpow_two, sq]
  have h4 : domRoot x ^ (-n) = domRoot x ^ (-(n + 1)) * domRoot x := by
    rw [← zpow_add_one₀ hα]; congr 1; ring
  have hs1 : (-1 : ℝ) ^ ((i : ℤ) + (n + 1)) = (-1 : ℝ) ^ ((i : ℤ) + (n - 1)) := by
    rw [show (i : ℤ) + (n + 1) = (i : ℤ) + (n - 1) + 2 by ring, zpow_add₀ (by norm_num)]; norm_num
  have hs2 : (-1 : ℝ) ^ ((i : ℤ) + n) = -((-1 : ℝ) ^ ((i : ℤ) + (n - 1))) := by
    rw [show (i : ℤ) + n = (i : ℤ) + (n - 1) + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
  rw [h1, h2, h3, h4, hs1, hs2, domRoot_sq x]; ring

private lemma neg_one_zpow_sq (k : ℤ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rw [sq, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
private lemma neg_one_zpow_inv (k : ℤ) : ((-1 : ℝ) ^ k)⁻¹ = (-1 : ℝ) ^ k :=
  inv_eq_of_mul_eq_one_right (by simpa only [sq] using neg_one_zpow_sq k)

/-- Negative-index reflection $W_{i,-n}(x) = (-1)^{i+n} W_{i,n}(x)$. -/
theorem binetW_neg_index (x : ℝ) (i : ℕ) (n : ℤ) :
    binetW x i (-n) = (-1 : ℝ) ^ ((i : ℤ) + n) * binetW x i n := by
  simp only [binetW_def, neg_neg]
  have hs : (-1 : ℝ) ^ ((i : ℤ) + -n) = (-1 : ℝ) ^ ((i : ℤ) + n) := by
    rw [show (i : ℤ) + -n = ((i : ℤ) + n) - 2 * n by ring, zpow_sub₀ (by norm_num), zpow_mul]
    norm_num
  rw [hs]; linear_combination -(domRoot x ^ (-n)) * neg_one_zpow_sq ((i : ℤ) + n)

/-- Parameter negation law $U_n(-x) = (-1)^{n+1} U_n(x)$. -/
theorem genFib_neg_param (x : ℝ) (n : ℤ) : genFib (-x) n = (-1 : ℝ) ^ (n + 1) * genFib x n := by
  have h1 := binetW_one_eq_sqrtDisc_mul_genFib (-x) n
  have h2 := binetW_one_eq_sqrtDisc_mul_genFib x (-n)
  rw [sqrtDisc_neg] at h1; rw [genFib_neg] at h2
  have hW : binetW (-x) 1 n = binetW x 1 (-n) := by
    simp only [binetW_def, domRoot_neg_param, inv_zpow, ← zpow_neg, neg_neg, Nat.cast_one]
    have hs : (-1 : ℝ) ^ ((1 : ℤ) + -n) = (-1 : ℝ) ^ ((1 : ℤ) + n) := by
      rw [show (1 : ℤ) + -n = (1 + n) - 2 * n by ring, zpow_sub₀ (by norm_num), zpow_mul]; norm_num
    rw [hs]
  rw [hW, h2] at h1
  exact mul_left_cancel₀ (sqrtDisc_ne_zero x) (by linear_combination -h1)

/-- Parameter negation law $V_n(-x) = (-1)^n V_n(x)$. -/
theorem genLucas_neg_param (x : ℝ) (n : ℤ) : genLucas (-x) n = (-1 : ℝ) ^ n * genLucas x n := by
  rw [← binetW_two_eq_genLucas (-x), ← genLucas_neg, ← binetW_two_eq_genLucas x]
  simp only [binetW_def, domRoot_neg_param, inv_zpow, ← zpow_neg, neg_neg]
  have hs : (-1 : ℝ) ^ (((2 : ℕ) : ℤ) + -n) = (-1 : ℝ) ^ (((2 : ℕ) : ℤ) + n) := by
    rw [show ((2 : ℕ) : ℤ) + -n = (((2 : ℕ) : ℤ) + n) - 2 * n by ring,
      zpow_sub₀ (by norm_num), zpow_mul]; norm_num
  rw [hs]

private lemma eq_of_twoStep_int_real (c : ℝ) {d : ℝ} (hd : d ≠ 0) (u v : ℤ → ℝ)
    (hu : ∀ n : ℤ, u (n + 2) = c * u (n + 1) + d * u n)
    (hv : ∀ n : ℤ, v (n + 2) = c * v (n + 1) + d * v n)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (n : ℤ) : u n = v n := by
  suffices hdiff : ∀ m : ℤ, u m - v m = 0 ∧ u (m + 1) - v (m + 1) = 0 from
    sub_eq_zero.mp (hdiff n).1
  intro m; induction m using Int.induction_on with
  | zero => simp [h0, h1]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [show (k : ℤ) + 1 + 1 = k + 2 by ring, hu k, hv k]
    linear_combination c * ih.2 + d * ih.1
  | pred k ih =>
    refine ⟨?_, by simpa only [sub_add_cancel] using ih.1⟩
    have hk := hu (-(k : ℤ) - 1); have hvk := hv (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 2 = -(k : ℤ) + 1 by ring,
      show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at hk hvk
    exact (mul_eq_zero.mp (show d * (u (-(k : ℤ) - 1) - v (-(k : ℤ) - 1)) = 0 by
      linear_combination -hk + hvk + ih.2 - c * ih.1)).resolve_left hd

/-- At $x = 1$, the dominant root equals the golden ratio $\varphi = (1 + \sqrt{5}) / 2$. -/
theorem domRoot_one_eq_goldenRatio : domRoot 1 = Real.goldenRatio := by
  rw [domRoot_def, sqrtDisc_def, disc_def, Real.goldenRatio]; norm_num
/-- At $x = 1$, `genFib 1 n` coincides with the two-sided integer Fibonacci number `Int.fib n`. -/
theorem genFib_one_param (n : ℤ) : genFib 1 n = (Int.fib n : ℝ) :=
  eq_of_twoStep_int_real 1 one_ne_zero (genFib 1) (fun m ↦ (Int.fib m : ℝ))
    (fun m ↦ by simpa using genFib_add_two 1 m)
    (fun m ↦ by rw [Int.fib_add_two]; push_cast; ring) (by simp) (by simp) n
/-- At $x = 1$, `genLucas 1 n` coincides with the two-sided integer Lucas number `Int.lucas n`. -/
theorem genLucas_one_param (n : ℤ) : genLucas 1 n = (Int.lucas n : ℝ) :=
  eq_of_twoStep_int_real 1 one_ne_zero (genLucas 1) (fun m ↦ (Int.lucas m : ℝ))
    (fun m ↦ by simpa using genLucas_add_two 1 m)
    (fun m ↦ by rw [Int.lucas_add_two]; push_cast; ring) (by simp) (by simp) n
/-- At $x = 1$, $W_{1,n}(1) = \sqrt{5}\,F_n$ for all $n \in \mathbb{Z}$. -/
theorem binetW_one_one_param (n : ℤ) : binetW 1 1 n = √5 * (Int.fib n : ℝ) := by
  rw [binetW_one_eq_sqrtDisc_mul_genFib, genFib_one_param, sqrtDisc_def, disc_def]; norm_num
/-- At $x = 1$, $W_{2,n}(1) = L_n$ for all $n \in \mathbb{Z}$. -/
theorem binetW_one_two_param (n : ℤ) : binetW 1 2 n = (Int.lucas n : ℝ) := by
  rw [binetW_two_eq_genLucas, genLucas_one_param]

private lemma sqrt_eight : (√8 : ℝ) = 2 * √2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- At $x = 2$, the dominant root equals the silver ratio $1 + \sqrt{2}$. -/
theorem domRoot_two : domRoot 2 = 1 + √2 := by
  rw [domRoot_def, sqrtDisc_def, disc_def]; norm_num [sqrt_eight]; ring
/-- At $x = 2$, `genFib 2 n` coincides with the two-sided Pell number `Int.pell n`. -/
theorem genFib_two_param (n : ℤ) : genFib 2 n = (Int.pell n : ℝ) :=
  eq_of_twoStep_int_real 2 one_ne_zero (genFib 2) (fun m ↦ (Int.pell m : ℝ))
    (fun m ↦ by simpa using genFib_add_two 2 m)
    (fun m ↦ by rw [Int.pell_add_two]; push_cast; ring) (by simp) (by simp) n
/-- At $x = 2$, `genLucas 2 n` coincides with the two-sided Pell–Lucas number `Int.pellLucas n`. -/
theorem genLucas_two_param (n : ℤ) : genLucas 2 n = (Int.pellLucas n : ℝ) :=
  eq_of_twoStep_int_real 2 one_ne_zero (genLucas 2) (fun m ↦ (Int.pellLucas m : ℝ))
    (fun m ↦ by simpa using genLucas_add_two 2 m)
    (fun m ↦ by rw [Int.pellLucas_add_two]; push_cast; ring) (by simp) (by simp) n
/-- At $x = 2$, $W_{1,n}(2) = 2\sqrt{2}\,P_n$ for all $n \in \mathbb{Z}$. -/
theorem binetW_two_one_param (n : ℤ) : binetW 2 1 n = 2 * √2 * (Int.pell n : ℝ) := by
  rw [binetW_one_eq_sqrtDisc_mul_genFib, genFib_two_param, sqrtDisc_def, disc_def]
  norm_num [sqrt_eight]
/-- At $x = 2$, $W_{2,n}(2) = Q_n$ for all $n \in \mathbb{Z}$. -/
theorem binetW_two_two_param (n : ℤ) : binetW 2 2 n = (Int.pellLucas n : ℝ) := by
  rw [binetW_two_eq_genLucas, genLucas_two_param]

/-- Under the hyperbolic parametrization $x = 2\sinh\tau$, positivity $\tau > 0$ gives $x > 0$. -/
theorem two_mul_sinh_pos {τ : ℝ} (hτ : 0 < τ) : 0 < 2 * Real.sinh τ := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -τ < τ by linarith)]
/-- Under $x = 2\sinh\tau$, the square-root discriminant equals $2\cosh\tau$. -/
theorem sqrtDisc_two_mul_sinh (τ : ℝ) : sqrtDisc (2 * Real.sinh τ) = 2 * Real.cosh τ := by
  rw [sqrtDisc_def, disc_def]
  have hsq : (2 * Real.sinh τ) ^ 2 + 4 = (2 * Real.cosh τ) ^ 2 := by
    linear_combination -4 * Real.cosh_sq_sub_sinh_sq τ
  rw [hsq, Real.sqrt_sq (by positivity)]
/-- Under $x = 2\sinh\tau$, the dominant root equals $e^\tau$. -/
theorem domRoot_two_mul_sinh (τ : ℝ) : domRoot (2 * Real.sinh τ) = Real.exp τ := by
  rw [domRoot_def, sqrtDisc_two_mul_sinh]; linarith [Real.cosh_add_sinh τ]
/-- Under $x = 2\sinh\tau$, the logarithm of the dominant root recovers $\tau$. -/
theorem log_domRoot_two_mul_sinh (τ : ℝ) : Real.log (domRoot (2 * Real.sinh τ)) = τ := by
  rw [domRoot_two_mul_sinh, Real.log_exp]

/-- Hyperbolic evaluation of $W_{i,n}(2\sinh\tau)$: equal to $2\cosh(n\tau)$ when $i + n$ is even
and $2\sinh(n\tau)$ when $i + n$ is odd. -/
theorem binetW_two_mul_sinh (τ : ℝ) (i : ℕ) (n : ℤ) :
    binetW (2 * Real.sinh τ) i n =
      if Even ((i : ℤ) + n) then 2 * Real.cosh ((n : ℝ) * τ) else 2 * Real.sinh ((n : ℝ) * τ) := by
  rw [binetW_def, domRoot_two_mul_sinh, ← exp_int_mul_real, ← exp_int_mul_real, Int.cast_neg,
    neg_mul]
  split_ifs with heven
  · rw [heven.neg_one_zpow, one_mul, Real.cosh_eq]; ring
  · rw [(Int.not_even_iff_odd.mp heven).neg_one_zpow, neg_one_mul, Real.sinh_eq]; ring

private lemma lucasUZ_neg_param_eq_genFib (x : ℝ) {y : ℝ} (hy : 0 < y) (n : ℤ) :
    LinearRecurrence.lucasUZ x (-y) n = (√y) ^ (n - 1) * genFib (x / √y) n := by
  have hs := (Real.sqrt_pos_of_pos hy).ne'
  refine eq_of_twoStep_int_real x hy.ne' (LinearRecurrence.lucasUZ x (-y))
    (fun m ↦ (√y) ^ (m - 1) * genFib (x / √y) m)
    (fun m ↦ by
      have h := LinearRecurrence.lucasUZ_add_two (p := x) (q := -y) (neg_ne_zero.mpr hy.ne') m
      linarith)
    (fun m ↦ ?_) (by simp) (by simp) n
  have hp1 : (√y) ^ (m + 2 - 1) = (√y) ^ (m - 1) * √y * √y := by
    rw [show m + 2 - 1 = m - 1 + 2 by ring, zpow_add₀ hs, zpow_two]; ring
  have hp2 : (√y) ^ (m + 1 - 1) = (√y) ^ (m - 1) * √y := by
    rw [show m + 1 - 1 = m - 1 + 1 by ring, zpow_add_one₀ hs]
  rw [hp1, hp2, genFib_add_two]
  linear_combination (√y) ^ (m - 1) * genFib (x / √y) m * Real.mul_self_sqrt hy.le +
    (√y) ^ (m - 1) * √y * genFib (x / √y) (m + 1) * mul_div_cancel₀ x hs

private lemma lucasVZ_neg_param_eq_genLucas (x : ℝ) {y : ℝ} (hy : 0 < y) (n : ℤ) :
    LinearRecurrence.lucasVZ x (-y) n = (√y) ^ n * genLucas (x / √y) n := by
  have hs := (Real.sqrt_pos_of_pos hy).ne'
  refine eq_of_twoStep_int_real x hy.ne' (LinearRecurrence.lucasVZ x (-y))
    (fun m ↦ (√y) ^ m * genLucas (x / √y) m)
    (fun m ↦ by
      have h := LinearRecurrence.lucasVZ_add_two (p := x) (q := -y) (neg_ne_zero.mpr hy.ne') m
      linarith)
    (fun m ↦ ?_) (by simp)
    (by simp [div_eq_mul_inv, mul_comm x, ← mul_assoc, mul_inv_cancel₀ hs]) n
  have hp1 : (√y) ^ (m + 2) = (√y) ^ m * √y * √y := by rw [zpow_add₀ hs, zpow_two]; ring
  rw [hp1, zpow_add_one₀ hs m, genLucas_add_two]
  linear_combination (√y) ^ m * genLucas (x / √y) m * Real.mul_self_sqrt hy.le +
    (√y) ^ m * √y * genLucas (x / √y) (m + 1) * mul_div_cancel₀ x hs

/-- Natural-index polynomial-power scaling law $U_{n+1}(x, -y) = (\sqrt{y})^n U_{n+1}(x/\sqrt{y})$
for $y > 0$. -/
theorem lucasU_succ_neg_eq_sqrt_pow_mul_genFib (x : ℝ) {y : ℝ} (hy : 0 < y) (n : ℕ) :
    LinearRecurrence.lucasU x (-y) (n + 1) = (√y) ^ n * genFib (x / √y) (n + 1) := by
  have h := lucasUZ_neg_param_eq_genFib x hy ((n + 1 : ℕ) : ℤ)
  rwa [LinearRecurrence.lucasUZ_natCast, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring,
    zpow_natCast] at h

/-- Natural-index polynomial-power scaling law $V_n(x, -y) = (\sqrt{y})^n V_n(x/\sqrt{y})$
for $y > 0$. -/
theorem lucasV_neg_eq_sqrt_pow_mul_genLucas (x : ℝ) {y : ℝ} (hy : 0 < y) (n : ℕ) :
    LinearRecurrence.lucasV x (-y) n = (√y) ^ n * genLucas (x / √y) n := by
  simpa only [LinearRecurrence.lucasVZ_natCast, zpow_natCast] using
    lucasVZ_neg_param_eq_genLucas x hy n

/-- Real-power scaling identity $y^{-(n - 1)/2} U_n(x, -y) = U_n(x / \sqrt{y})$ for $y > 0$. -/
theorem rpow_mul_lucasU_neg_eq_genFib (x : ℝ) {y : ℝ} (hy : 0 < y) (n : ℕ) :
    y ^ (-(((n : ℝ) - 1) / 2)) * LinearRecurrence.lucasU x (-y) n = genFib (x / √y) n := by
  have h := lucasUZ_neg_param_eq_genFib x hy n
  rw [LinearRecurrence.lucasUZ_natCast] at h; rw [h, ← mul_assoc]
  have hrpow : y ^ (-(((n : ℝ) - 1) / 2)) * (√y) ^ ((n : ℤ) - 1) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hy.le, ← Real.rpow_add hy]
    push_cast; rw [show -(((n : ℝ) - 1) / 2) + 1 / 2 * ((n : ℝ) - 1) = 0 by ring, Real.rpow_zero]
  rw [hrpow, one_mul]

/-- Real-power scaling identity $y^{-n/2} V_n(x, -y) = V_n(x / \sqrt{y})$ for $y > 0$. -/
theorem rpow_mul_lucasV_neg_eq_genLucas (x : ℝ) {y : ℝ} (hy : 0 < y) (n : ℕ) :
    y ^ (-((n : ℝ) / 2)) * LinearRecurrence.lucasV x (-y) n = genLucas (x / √y) n := by
  rw [lucasV_neg_eq_sqrt_pow_mul_genLucas x hy n, ← mul_assoc]
  have hrpow : y ^ (-((n : ℝ) / 2)) * (√y) ^ n = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy.le, ← Real.rpow_add hy,
      show -((n : ℝ) / 2) + 1 / 2 * (n : ℝ) = 0 by ring, Real.rpow_zero]
  rw [hrpow, one_mul]

/-- Natural-index bisection identity $V_n(x, 1) = V_{2n}(\sqrt{x - 2}, -1)$ for $x \ge 2$. -/
theorem lucasV_one_eq_genLucas_two_mul {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    LinearRecurrence.lucasV x 1 n = genLucas (√(x - 2)) (2 * (n : ℤ)) := by
  have h := LinearRecurrence.lucasVZ_mul_eq (p := √(x - 2)) (q := (-1 : ℝ)) (by norm_num) 2 n
  have hV2 : LinearRecurrence.lucasVZ (√(x - 2)) (-1) 2 = x := by
    rw [← genLucas_def, ← binetW_two_eq_genLucas, binetW_two_two, Real.sq_sqrt (by linarith)]; ring
  simpa only [hV2, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, ← genLucas_def,
    LinearRecurrence.lucasVZ_natCast] using h

/-- Natural-index bisection identity $\sqrt{x - 2}\,U_n(x, 1) = U_{2n}(\sqrt{x - 2}, -1)$ for
$x \ge 2$. -/
theorem sqrt_mul_lucasU_one_eq_genFib_two_mul {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    √(x - 2) * LinearRecurrence.lucasU x 1 n = genFib (√(x - 2)) (2 * (n : ℤ)) := by
  have h := LinearRecurrence.lucasUZ_mul_eq (p := √(x - 2)) (q := (-1 : ℝ)) (by norm_num) 2 n
  have hV2 : LinearRecurrence.lucasVZ (√(x - 2)) (-1) 2 = x := by
    rw [← genLucas_def, ← binetW_two_eq_genLucas, binetW_two_two, Real.sq_sqrt (by linarith)]; ring
  have hU2 : LinearRecurrence.lucasUZ (√(x - 2)) (-1) 2 = √(x - 2) := by
    rw [← genFib_def, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, genFib_natCast,
      LinearRecurrence.kFib_two]
  simpa only [hV2, hU2, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, ← genFib_def,
    LinearRecurrence.lucasUZ_natCast] using h

/-- Evaluation $T_n(x) = \frac{1}{2} V_n(2x, 1)$ of the Chebyshev polynomial of the first kind. -/
theorem eval_chebyshev_T_eq_lucasV (x : ℝ) (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ n).eval x = (1 / 2 : ℝ) * LinearRecurrence.lucasV (2 * x) 1 n := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more k ih0 ih1 =>
    rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
      Polynomial.Chebyshev.T_add_two, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, ih0, ih1, LinearRecurrence.lucasV_add_two (2 * x) 1 k]
    ring

/-- Evaluation $U_n(x) = U_{n+1}(2x, 1)$ of the Chebyshev polynomial of the second kind. -/
theorem eval_chebyshev_U_eq_lucasU (x : ℝ) (n : ℕ) :
    (Polynomial.Chebyshev.U ℝ n).eval x = LinearRecurrence.lucasU (2 * x) 1 (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, show (1 + 1 : ℕ) = 0 + 2 from rfl,
      LinearRecurrence.lucasU_add_two (2 * x) 1 0]; simp
  | more k ih0 ih1 =>
    rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
      Polynomial.Chebyshev.U_add_two, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, ih0, ih1, show k + 2 + 1 = (k + 1) + 2 from rfl,
      LinearRecurrence.lucasU_add_two (2 * x) 1 (k + 1)]; ring

/-! ### Part 3: Addition, Catalan, Simson, and Cross-Product Identities for `binetW` -/

private lemma neg_one_zpow_three_sub {i : ℕ} (hi : i = 1 ∨ i = 2) :
    (-1 : ℝ) ^ ((3 - i : ℕ) : ℤ) = -((-1 : ℝ) ^ (i : ℤ)) := by
  rcases hi with rfl | rfl <;> norm_num

private lemma binetW_expand (x : ℝ) (i : ℕ) (n : ℤ) :
    binetW x i n = domRoot x ^ n + (-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ n * (domRoot x ^ n)⁻¹ := by
  rw [binetW_def, zpow_add₀ (by norm_num), zpow_neg, mul_assoc]

/-- First branch of the addition/subtraction law for $W_{i,n}$: when $i \in \{1, 2\}$ and
$\eta = (-1)^k$, $W_{i,n+k}(x) - \eta W_{i,n-k}(x) = W_{3-i,n}(x) W_{1,k}(x)$. -/
theorem binetW_add_sub_of_eq_neg_one_pow (x : ℝ) {i : ℕ} (hi : i = 1 ∨ i = 2) {η : ℤ}
    (n k : ℤ) (hη : (η : ℝ) = (-1 : ℝ) ^ k) :
    binetW x i (n + k) - (η : ℝ) * binetW x i (n - k) = binetW x (3 - i) n * binetW x 1 k := by
  rw [binetW_expand x i (n + k), binetW_expand x i (n - k), binetW_expand x (3 - i) n,
    binetW_expand x 1 k, hη, neg_one_zpow_three_sub hi, Nat.cast_one, zpow_one,
    zpow_add₀ (domRoot_ne_zero x), zpow_sub₀ (domRoot_ne_zero x), zpow_add₀ (by norm_num),
    zpow_sub₀ (by norm_num), div_eq_mul_inv, div_eq_mul_inv, neg_one_zpow_inv k, mul_inv,
    mul_inv, inv_inv]
  linear_combination
    -((-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ n * (domRoot x ^ n)⁻¹ * domRoot x ^ k) * neg_one_zpow_sq k

/-- Second branch of the addition/subtraction law for $W_{i,n}$: when $\eta = -(-1)^k$,
$W_{i,n+k}(x) - \eta W_{i,n-k}(x) = W_{i,n}(x) W_{2,k}(x)$. -/
theorem binetW_add_sub_of_eq_neg_neg_one_pow (x : ℝ) (i : ℕ) {η : ℤ}
    (n k : ℤ) (hη : (η : ℝ) = -((-1 : ℝ) ^ k)) :
    binetW x i (n + k) - (η : ℝ) * binetW x i (n - k) = binetW x i n * binetW x 2 k := by
  rw [binetW_expand x i (n + k), binetW_expand x i (n - k), binetW_expand x i n,
    binetW_expand x 2 k, hη, show ((2 : ℕ) : ℤ) = 2 from rfl,
    show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, zpow_add₀ (domRoot_ne_zero x),
    zpow_sub₀ (domRoot_ne_zero x), zpow_add₀ (by norm_num), zpow_sub₀ (by norm_num),
    div_eq_mul_inv, div_eq_mul_inv, neg_one_zpow_inv k, mul_inv, mul_inv, inv_inv]
  linear_combination
    ((-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ n * (domRoot x ^ n)⁻¹ * domRoot x ^ k) * neg_one_zpow_sq k

/-- Unified addition/subtraction identity for $W_{i,n}$ with $i \in \{1, 2\}$ and
$\eta \in \{1, -1\}$: equals $W_{3-i,n}(x) W_{1,k}(x)$ when $\eta = (-1)^k$ and
$W_{i,n}(x) W_{2,k}(x)$ otherwise. -/
theorem binetW_add_sub_sign (x : ℝ) {i : ℕ} (hi : i = 1 ∨ i = 2) {η : ℤ}
    (hη : η = 1 ∨ η = -1) (n k : ℤ) :
    binetW x i (n + k) - (η : ℝ) * binetW x i (n - k) =
      if (η : ℝ) = (-1 : ℝ) ^ k then binetW x (3 - i) n * binetW x 1 k
      else binetW x i n * binetW x 2 k := by
  split_ifs with heq
  · exact binetW_add_sub_of_eq_neg_one_pow x hi n k heq
  · refine binetW_add_sub_of_eq_neg_neg_one_pow x i n k ?_
    have hk : (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 := sq_eq_one_iff.mp (neg_one_zpow_sq k)
    rcases hη with rfl | rfl <;> rcases hk with hk | hk <;> simp_all

/-- **Catalan identity for $W_{i,n}$.** For $x \in \mathbb{R}$, $i \in \mathbb{N}$, and
$n, k \in \mathbb{Z}$, $W_{i,n+k} W_{i,n-k} = W_{i,n}^2 + (-1)^i (-1)^{n-k} W_{1,k}^2$. -/
theorem binetW_add_mul_sub (x : ℝ) (i : ℕ) (n k : ℤ) :
    binetW x i (n + k) * binetW x i (n - k) =
      binetW x i n ^ 2 + (-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ (n - k) * binetW x 1 k ^ 2 := by
  have hαn := mul_inv_cancel₀ (zpow_ne_zero n (domRoot_ne_zero x))
  have hαk := mul_inv_cancel₀ (zpow_ne_zero k (domRoot_ne_zero x))
  have hi2 := neg_one_zpow_sq (i : ℤ); have hn2 := neg_one_zpow_sq n; have hk2 := neg_one_zpow_sq k
  rw [binetW_expand x i (n + k), binetW_expand x i (n - k), binetW_expand x i n,
    binetW_expand x 1 k, Nat.cast_one, zpow_one, zpow_add₀ (domRoot_ne_zero x),
    zpow_sub₀ (domRoot_ne_zero x), zpow_add₀ (by norm_num), zpow_sub₀ (by norm_num),
    div_eq_mul_inv, div_eq_mul_inv, neg_one_zpow_inv k, mul_inv, mul_inv, inv_inv]
  calc
    (domRoot x ^ n * domRoot x ^ k + (-1 : ℝ) ^ (i : ℤ) * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ k) *
        ((domRoot x ^ n)⁻¹ * (domRoot x ^ k)⁻¹)) *
      (domRoot x ^ n * (domRoot x ^ k)⁻¹ + (-1 : ℝ) ^ (i : ℤ) * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ k) *
        ((domRoot x ^ n)⁻¹ * domRoot x ^ k))
      = (domRoot x ^ n) ^ 2 * (domRoot x ^ k * (domRoot x ^ k)⁻¹) +
          ((-1 : ℝ) ^ (i : ℤ)) ^ 2 * ((-1 : ℝ) ^ n) ^ 2 * ((-1 : ℝ) ^ k) ^ 2 *
            ((domRoot x ^ n)⁻¹) ^ 2 * (domRoot x ^ k * (domRoot x ^ k)⁻¹) +
          (-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ n * (-1 : ℝ) ^ k * (domRoot x ^ n * (domRoot x ^ n)⁻¹) *
            ((domRoot x ^ k) ^ 2 + ((domRoot x ^ k)⁻¹) ^ 2) := by ring
    _ = (domRoot x ^ n) ^ 2 + ((-1 : ℝ) ^ (i : ℤ)) ^ 2 * ((-1 : ℝ) ^ n) ^ 2 *
            ((domRoot x ^ n)⁻¹) ^ 2 +
          2 * (-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ n * (domRoot x ^ n * (domRoot x ^ n)⁻¹) -
          2 * (-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ n * ((-1 : ℝ) ^ k) ^ 2 *
            (domRoot x ^ k * (domRoot x ^ k)⁻¹) +
          (-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ n * (-1 : ℝ) ^ k *
            ((domRoot x ^ k) ^ 2 + ((-1 : ℝ) ^ k) ^ 2 * ((domRoot x ^ k)⁻¹) ^ 2) := by
          rw [hαk, hαn, hi2, hn2, hk2]; ring
    _ = (domRoot x ^ n + (-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ n * (domRoot x ^ n)⁻¹) ^ 2 +
          (-1 : ℝ) ^ (i : ℤ) * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ k) *
            (domRoot x ^ k + -1 * (-1 : ℝ) ^ k * (domRoot x ^ k)⁻¹) ^ 2 := by ring

/-- Simson/discriminant relation $W_{2,n}(x)^2 - W_{1,n}(x)^2 = 4(-1)^n$. -/
theorem binetW_two_sq_sub_one_sq (x : ℝ) (n : ℤ) :
    binetW x 2 n ^ 2 - binetW x 1 n ^ 2 = 4 * (-1 : ℝ) ^ n := by
  have hαn := mul_inv_cancel₀ (zpow_ne_zero n (domRoot_ne_zero x))
  rw [binetW_expand x 2 n, binetW_expand x 1 n]; norm_num; linear_combination 4 * (-1 : ℝ) ^ n * hαn
/-- Duplication product $W_{1,n}(x) W_{2,n}(x) = W_{1,2n}(x)$. -/
theorem binetW_one_mul_two (x : ℝ) (n : ℤ) : binetW x 1 n * binetW x 2 n = binetW x 1 (2 * n) := by
  rw [binetW_expand x 1 n, binetW_expand x 2 n, binetW_expand x 1 (2 * n),
    show 2 * n = n + n by ring, zpow_add₀ (domRoot_ne_zero x), zpow_add₀ (by norm_num), mul_inv,
    Nat.cast_one, zpow_one, show ((2 : ℕ) : ℤ) = 2 from rfl,
    show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num]; ring
/-- Positive power combination $W_{2,n}(x) + W_{1,n}(x) = 2\alpha(x)^n$. -/
theorem binetW_two_add_one (x : ℝ) (n : ℤ) : binetW x 2 n + binetW x 1 n = 2 * domRoot x ^ n := by
  rw [binetW_expand x 2 n, binetW_expand x 1 n]; norm_num; ring
/-- Negative power combination $W_{2,n}(x) - W_{1,n}(x) = 2(-1)^n \alpha(x)^{-n}$. -/
theorem binetW_two_sub_one (x : ℝ) (n : ℤ) :
    binetW x 2 n - binetW x 1 n = 2 * (-1 : ℝ) ^ n * domRoot x ^ (-n) := by
  rw [binetW_expand x 2 n, binetW_expand x 1 n, zpow_neg]; norm_num; ring
/-- Square duplication formula $W_{2,n}(x)^2 = W_{2,2n}(x) + 2(-1)^n$. -/
theorem binetW_two_sq (x : ℝ) (n : ℤ) :
    binetW x 2 n ^ 2 = binetW x 2 (2 * n) + 2 * (-1 : ℝ) ^ n := by
  have hαn := mul_inv_cancel₀ (zpow_ne_zero n (domRoot_ne_zero x))
  rw [binetW_expand x 2 n, binetW_expand x 2 (2 * n), show 2 * n = n + n by ring,
    zpow_add₀ (domRoot_ne_zero x), zpow_add₀ (by norm_num), mul_inv,
    show ((2 : ℕ) : ℤ) = 2 from rfl, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num]
  linear_combination 2 * (-1 : ℝ) ^ n * hαn
/-- Square duplication formula $W_{1,n}(x)^2 = W_{2,2n}(x) - 2(-1)^n$. -/
theorem binetW_one_sq (x : ℝ) (n : ℤ) :
    binetW x 1 n ^ 2 = binetW x 2 (2 * n) - 2 * (-1 : ℝ) ^ n := by
  linear_combination binetW_two_sq x n - binetW_two_sq_sub_one_sq x n
/-- Square-shift relation $W_{i,n}^2 - 4(-1)^i(-1)^n = W_{3-i,n}^2$ for $i \in \{1, 2\}$. -/
theorem binetW_sq_sub_four_mul {i : ℕ} (hi : i = 1 ∨ i = 2) (x : ℝ) (n : ℤ) :
    binetW x i n ^ 2 - 4 * (-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ n = binetW x (3 - i) n ^ 2 := by
  rcases hi with rfl | rfl <;> norm_num
  · linear_combination -binetW_two_sq_sub_one_sq x n
  · linear_combination binetW_two_sq_sub_one_sq x n
/-- Cross-product sum identity $W_{1,m}(x) W_{2,n}(x) + W_{2,m}(x) W_{1,n}(x) = 2 W_{1,m+n}(x)$. -/
theorem binetW_one_mul_two_add (x : ℝ) (m n : ℤ) :
    binetW x 1 m * binetW x 2 n + binetW x 2 m * binetW x 1 n = 2 * binetW x 1 (m + n) := by
  rw [binetW_expand x 1 m, binetW_expand x 2 n, binetW_expand x 2 m, binetW_expand x 1 n,
    binetW_expand x 1 (m + n), zpow_add₀ (domRoot_ne_zero x), zpow_add₀ (by norm_num), mul_inv]
  norm_num; ring
/-- Cross-product difference $W_{1,m} W_{2,n} - W_{2,m} W_{1,n} = 2(-1)^n W_{1,m-n}$. -/
theorem binetW_one_mul_two_sub (x : ℝ) (m n : ℤ) :
    binetW x 1 m * binetW x 2 n - binetW x 2 m * binetW x 1 n =
      2 * (-1 : ℝ) ^ n * binetW x 1 (m - n) := by
  rw [binetW_expand x 1 m, binetW_expand x 2 n, binetW_expand x 2 m, binetW_expand x 1 n,
    binetW_expand x 1 (m - n), zpow_sub₀ (domRoot_ne_zero x), zpow_sub₀ (by norm_num),
    div_eq_mul_inv, div_eq_mul_inv, neg_one_zpow_inv n, mul_inv, inv_inv]; norm_num
  linear_combination 2 * (-1 : ℝ) ^ m * (domRoot x ^ m)⁻¹ * domRoot x ^ n * neg_one_zpow_sq n

/-! ### Part 4: Positivity, Monotonicity, Asymptotics, and Telescoping `HasSum` / `HasProd` -/

private lemma abs_neg_one_zpow (k : ℤ) : |(-1 : ℝ) ^ k| = 1 := by
  rw [abs_zpow, abs_neg, abs_one, one_zpow]
/-- Strict positivity $W_{i,n}(x) > 0$ for all $x > 0$, $i \in \mathbb{N}$, and $n \ge 1$. -/
theorem binetW_pos {x : ℝ} (hx : 0 < x) {i : ℕ} {n : ℤ} (hn : 1 ≤ n) : 0 < binetW x i n := by
  have hα := one_lt_domRoot hx
  have hgt : 1 < domRoot x ^ n := one_lt_zpow₀ hα (by omega)
  have habs : |(-1 : ℝ) ^ ((i : ℤ) + n) * domRoot x ^ (-n)| < 1 := by
    rw [abs_mul, abs_neg_one_zpow, one_mul, abs_of_pos (zpow_pos (domRoot_pos x) (-n))]
    exact zpow_lt_one_of_neg₀ hα (by omega)
  rw [binetW_def]; linarith [(abs_lt.mp habs).1]
/-- Strict positivity $U_n(x) > 0$ for $x > 0$ and $n \ge 1$. -/
theorem genFib_pos {x : ℝ} (hx : 0 < x) {n : ℤ} (hn : 1 ≤ n) : 0 < genFib x n := by
  refine pos_of_mul_pos_right ?_ (sqrtDisc_pos x).le
  rw [← binetW_one_eq_sqrtDisc_mul_genFib]; exact binetW_pos hx hn
/-- Strict positivity $V_n(x) > 0$ for $x > 0$ and $n \ge 0$. -/
theorem genLucas_pos {x : ℝ} (hx : 0 < x) {n : ℤ} (hn : 0 ≤ n) : 0 < genLucas x n := by
  rw [← binetW_two_eq_genLucas]
  rcases eq_or_lt_of_le hn with rfl | hpos
  · simp
  · exact binetW_pos hx hpos

/-- **Same-parity strict monotonicity.** For $x > 0$, $i \in \mathbb{N}$, and integers
$0 \le l < m$ with $m - l$ even, one has $W_{i,l}(x) < W_{i,m}(x)$. -/
theorem binetW_lt_binetW_of_same_parity {x : ℝ} (hx : 0 < x) {i : ℕ} {l m : ℤ}
    (hl : 0 ≤ l) (hlm : l < m) (hpar : Even (m - l)) : binetW x i l < binetW x i m := by
  have hα := one_lt_domRoot hx; have hα0 := domRoot_pos x
  have hs : (-1 : ℝ) ^ ((i : ℤ) + m) = (-1 : ℝ) ^ ((i : ℤ) + l) := by
    rcases hpar with ⟨d, hd⟩
    rw [show (i : ℤ) + m = ((i : ℤ) + l) + 2 * d by omega, zpow_add₀ (by norm_num), zpow_mul]
    norm_num
  have hprod_gt : 1 < domRoot x ^ (l + m) := one_lt_zpow₀ hα (by omega)
  have hprod_pos : 0 < domRoot x ^ (l + m) := zpow_pos hα0 (l + m)
  let s : ℝ := (-1 : ℝ) ^ ((i : ℤ) + l)
  have hs_le : s ≤ 1 := by linarith [le_abs_self s, abs_neg_one_zpow ((i : ℤ) + l)]
  have hfac_pos : 0 < 1 - s / domRoot x ^ (l + m) := by
    linarith [(div_lt_one hprod_pos).mpr (show s < domRoot x ^ (l + m) by linarith)]
  have hdiff : binetW x i m - binetW x i l =
      (domRoot x ^ m - domRoot x ^ l) * (1 - s / domRoot x ^ (l + m)) := by
    rw [binetW_def, binetW_def, hs]
    change (domRoot x ^ m + s * domRoot x ^ (-m)) - (domRoot x ^ l + s * domRoot x ^ (-l)) = _
    rw [zpow_add₀ hα0.ne', zpow_neg, zpow_neg]
    have hl0 := zpow_ne_zero l hα0.ne'; have hm0 := zpow_ne_zero m hα0.ne'
    field_simp; ring
  linarith [mul_pos (sub_pos.mpr (zpow_lt_zpow_right₀ hα hlm)) hfac_pos]

/-- For $x > 0$ and any nonzero integer $n \neq 0$ with $i + n$ even, $2 < W_{i,n}(x)$. -/
theorem two_lt_binetW_of_even {x : ℝ} (hx : 0 < x) {i : ℕ} {n : ℤ} (hn : n ≠ 0)
    (heven : Even ((i : ℤ) + n)) : 2 < binetW x i n := by
  have hα := one_lt_domRoot hx; have hpos := zpow_pos (domRoot_pos x) n
  have hne1 : domRoot x ^ n ≠ 1 := by
    rcases lt_trichotomy n 0 with hlt | rfl | hgt
    · exact (zpow_lt_one_of_neg₀ hα hlt).ne
    · exact absurd rfl hn
    · exact (one_lt_zpow₀ hα hgt).ne'
  rw [binetW_def, heven.neg_one_zpow, one_mul, zpow_neg]
  have hid : domRoot x ^ n + (domRoot x ^ n)⁻¹ - 2 = (domRoot x ^ n - 1) ^ 2 / domRoot x ^ n := by
    field_simp [hpos.ne']; ring
  linarith [div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne1)) hpos]

/-- For even $s \in \mathbb{Z}$, $(W_{2,s}(x) + W_{1,s}(x)) / (W_{2,s}(x) - W_{1,s}(x)) =
\alpha(x)^{2s}$. -/
theorem binetW_two_add_div_sub_of_even (x : ℝ) {s : ℤ} (hs : Even s) :
    (binetW x 2 s + binetW x 1 s) / (binetW x 2 s - binetW x 1 s) = domRoot x ^ (2 * s) := by
  have hα := domRoot_ne_zero x
  rw [binetW_two_add_one, binetW_two_sub_one, hs.neg_one_zpow, mul_one,
    show 2 * s = s + s by ring, zpow_add₀ hα, zpow_neg]
  field_simp [zpow_ne_zero s hα]

/-- For even $s \in \mathbb{Z}$, $\mathrm{artanh}(W_{1,s}(x) / W_{2,s}(x)) = s \log \alpha(x)$. -/
theorem artanh_binetW_one_div_two_of_even (x : ℝ) {s : ℤ} (hs : Even s) :
    Real.artanh (binetW x 1 s / binetW x 2 s) = (s : ℝ) * Real.log (domRoot x) := by
  have hW2_pos : 0 < binetW x 2 s := by
    rw [binetW_def, zpow_add₀ (by norm_num), show ((2 : ℕ) : ℤ) = 2 from rfl,
      show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_mul, hs.neg_one_zpow, one_mul]
    exact add_pos (zpow_pos (domRoot_pos x) s) (zpow_pos (domRoot_pos x) (-s))
  have hsq : binetW x 1 s ^ 2 < binetW x 2 s ^ 2 := by
    have h := binetW_two_sq_sub_one_sq x s; rw [hs.neg_one_zpow] at h; linarith
  have hlt_abs : |binetW x 1 s| < binetW x 2 s := by
    simpa only [abs_of_pos hW2_pos] using sq_lt_sq.mp hsq
  have habs : |binetW x 1 s / binetW x 2 s| < 1 := by
    rw [abs_div, abs_of_pos hW2_pos, div_lt_one hW2_pos]; exact hlt_abs
  have hexp := exp_two_mul_artanh habs
  have hsub : binetW x 2 s - binetW x 1 s ≠ 0 := by linarith [(abs_lt.mp hlt_abs).2]
  have hquot : (1 + binetW x 1 s / binetW x 2 s) / (1 - binetW x 1 s / binetW x 2 s) =
      (binetW x 2 s + binetW x 1 s) / (binetW x 2 s - binetW x 1 s) := by
    field_simp [hW2_pos.ne', hsub]
  rw [hquot, binetW_two_add_div_sub_of_even x hs] at hexp
  have hrhs : domRoot x ^ (2 * s) = Real.exp (2 * ((s : ℝ) * Real.log (domRoot x))) := by
    rw [show 2 * ((s : ℝ) * Real.log (domRoot x)) = ((2 * s : ℤ) : ℝ) * Real.log (domRoot x) by
      push_cast; ring, exp_int_mul_real, Real.exp_log (domRoot_pos x)]
  rw [hrhs] at hexp; linarith [Real.exp_injective hexp]

private lemma binetW_lt_succ_of_two_le {x : ℝ} (hx : 1 ≤ x) {i : ℕ} {k : ℤ} (hk : 2 ≤ k) :
    binetW x i k < binetW x i (k + 1) := by
  have hx0 : 0 < x := by linarith
  have hk0 : 0 < binetW x i k := binetW_pos hx0 (by omega)
  have hkm1 : 0 < binetW x i (k - 1) := binetW_pos hx0 (by omega)
  rw [binetW_add_one]; nlinarith

private lemma binetW_one_le_two_step {x : ℝ} (hx : 1 ≤ x) {i : ℕ} (hi : i = 1 ∨ i = 2) :
    binetW x i 1 ≤ binetW x i 2 := by
  rcases hi with rfl | rfl
  · rw [binetW_one_one, binetW_one_two]; nlinarith [sqrtDisc_pos x]
  · rw [binetW_two_one, binetW_two_two]; nlinarith

/-- **Non-decreasing monotonicity for $x \ge 1$.** For $x \ge 1$, $i \in \{1, 2\}$, and
$1 \le m \le n$, one has $W_{i,m}(x) \le W_{i,n}(x)$. -/
theorem binetW_mono_of_one_le {x : ℝ} (hx : 1 ≤ x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {m n : ℤ} (hm : 1 ≤ m) (hmn : m ≤ n) : binetW x i m ≤ binetW x i n := by
  induction n, hmn using Int.leInduction with
  | base => exact le_rfl
  | succ k hmk ih =>
    refine ih.trans ?_
    rcases eq_or_lt_of_le (hm.trans hmk) with h1 | hgt
    · subst h1; simpa using binetW_one_le_two_step hx hi
    · exact (binetW_lt_succ_of_two_le hx (by omega)).le

/-- **Strict monotonicity for $x \ge 1$ outside $(x, i, m, n) = (1, 1, 1, 2)$.** For $x \ge 1$,
$i \in \{1, 2\}$, and $1 \le m < n$, $W_{i,m}(x) < W_{i,n}(x)$ provided
$\neg(x = 1 \wedge i = 1 \wedge m = 1 \wedge n = 2)$. -/
theorem binetW_lt_binetW_of_one_le {x : ℝ} (hx : 1 ≤ x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {m n : ℤ} (hm : 1 ≤ m) (hmn : m < n) (hne : ¬(x = 1 ∧ i = 1 ∧ m = 1 ∧ n = 2)) :
    binetW x i m < binetW x i n := by
  rcases eq_or_lt_of_le hm with h1 | hm2
  · subst h1
    rcases eq_or_lt_of_le (show (2 : ℤ) ≤ n by omega) with h2 | hn3
    · subst h2; rcases hi with rfl | rfl
      · have hx1 : 1 < x := lt_of_le_of_ne hx fun h ↦ hne ⟨h.symm, rfl, rfl, rfl⟩
        rw [binetW_one_one, binetW_one_two]; nlinarith [sqrtDisc_pos x]
      · rw [binetW_two_one, binetW_two_two]; nlinarith
    · calc
        binetW x i 1 ≤ binetW x i 2 := binetW_one_le_two_step hx hi
        _ < binetW x i 3 := by simpa using binetW_lt_succ_of_two_le hx (k := 2) le_rfl
        _ ≤ binetW x i n := binetW_mono_of_one_le hx hi (by omega) (by omega)
  · exact (binetW_lt_succ_of_two_le hx (by omega)).trans_le
      (binetW_mono_of_one_le hx hi (by omega) (by omega))

private lemma binetW_ge_const_mul_zpow {x : ℝ} (hx : 0 < x) (i : ℕ) {n : ℤ} (hn : 1 ≤ n) :
    (1 - (domRoot x ^ 2)⁻¹) * domRoot x ^ n ≤ binetW x i n := by
  have hα := one_lt_domRoot hx; have hα0 := domRoot_pos x
  have hle : domRoot x ^ (-n) ≤ (domRoot x ^ 2)⁻¹ * domRoot x ^ n := by
    rw [← zpow_natCast (domRoot x) 2, ← zpow_neg, ← zpow_add₀ hα0.ne']
    exact zpow_le_zpow_right₀ hα.le (by omega)
  have hge : -(domRoot x ^ (-n)) ≤ (-1 : ℝ) ^ ((i : ℤ) + n) * domRoot x ^ (-n) := by
    have : |(-1 : ℝ) ^ ((i : ℤ) + n) * domRoot x ^ (-n)| = domRoot x ^ (-n) := by
      rw [abs_mul, abs_neg_one_zpow, one_mul, abs_of_pos (zpow_pos hα0 (-n))]
    linarith [neg_le_abs ((-1 : ℝ) ^ ((i : ℤ) + n) * domRoot x ^ (-n))]
  rw [binetW_def]; linarith

private lemma tendsto_binetW_atTop {x : ℝ} (hx : 0 < x) {i : ℕ} {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ binetW x i ((a * m + b : ℕ) : ℤ)) Filter.atTop Filter.atTop := by
  have hα := one_lt_domRoot hx; have hα0 := domRoot_pos x
  have hc : 0 < (1 - (domRoot x ^ 2)⁻¹) * domRoot x ^ b :=
    mul_pos (by linarith [inv_lt_one_of_one_lt₀ (show 1 < domRoot x ^ 2 by nlinarith)])
      (pow_pos hα0 b)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hα (n := a) (by omega))).const_mul_atTop hc)
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hn : (1 : ℤ) ≤ ((a * m + b : ℕ) : ℤ) := by exact_mod_cast (show 1 ≤ a * m + b by nlinarith)
  have hbound := binetW_ge_const_mul_zpow hx i hn
  have hpow : (1 - (domRoot x ^ 2)⁻¹) * domRoot x ^ ((a * m + b : ℕ) : ℤ) =
      (1 - (domRoot x ^ 2)⁻¹) * domRoot x ^ b * (domRoot x ^ a) ^ m := by
    rw [zpow_natCast, pow_add, pow_mul]; ring
  rwa [hpow] at hbound

/-- For $x > 0$, $c \in \mathbb{R}$, and $a \ge 1$, $c / W_{i,am+b}(x) \to 0$ as $m \to \infty$. -/
theorem tendsto_const_div_binetW_atTop {x : ℝ} (hx : 0 < x) {i : ℕ} (c : ℝ)
    {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ c / binetW x i ((a * m + b : ℕ) : ℤ)) Filter.atTop (nhds 0) := by
  have h := (tendsto_inv_atTop_zero.comp (tendsto_binetW_atTop (i := i) hx ha b)).const_mul c
  rw [mul_zero] at h; exact h.congr fun m ↦ (div_eq_mul_inv c _).symm

private lemma tendsto_binetW_div_zpow_of_tendsto {x : ℝ} (hx : 0 < x) (i : ℕ) {g : ℕ → ℤ}
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun m : ℕ ↦ binetW x i (g m) / domRoot x ^ (g m)) Filter.atTop (nhds 1) := by
  have hα := one_lt_domRoot hx; have hα0 := domRoot_pos x
  have hr0 : 0 ≤ (domRoot x ^ 2)⁻¹ := by positivity
  have hr1 : (domRoot x ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have hrem : Filter.Tendsto
      (fun m : ℕ ↦ binetW x i (g m) / domRoot x ^ (g m) - 1) Filter.atTop (nhds 0) := by
    have hcomp : Filter.Tendsto (fun m : ℕ ↦ ((domRoot x ^ 2)⁻¹) ^ (g m).toNat)
        Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp <|
        Filter.tendsto_atTop.mpr fun N ↦ by
          filter_upwards [hg.eventually_ge_atTop (N : ℤ)] with m hm; omega
    refine squeeze_zero_norm' ?_ hcomp
    filter_upwards [hg.eventually_ge_atTop 0] with m hm
    have hgn : ((g m).toNat : ℤ) = g m := Int.toNat_of_nonneg hm
    have hsub : binetW x i (g m) / domRoot x ^ (g m) - 1 =
        (-1 : ℝ) ^ ((i : ℤ) + g m) * ((domRoot x ^ 2)⁻¹) ^ (g m).toNat := by
      rw [← zpow_natCast ((domRoot x ^ 2)⁻¹), hgn, inv_zpow, ← zpow_neg,
        ← zpow_natCast (domRoot x) 2, ← zpow_mul, binetW_def, add_div,
        div_self (zpow_ne_zero _ hα0.ne'), add_sub_cancel_left, mul_div_assoc, ← zpow_sub₀ hα0.ne']
      congr 2; ring
    rw [hsub, Real.norm_eq_abs, abs_mul, abs_neg_one_zpow, one_mul,
      abs_of_nonneg (pow_nonneg hr0 _)]
  have hsum := (tendsto_const_nhds (x := (1 : ℝ))).add hrem
  rw [add_zero] at hsum; exact hsum.congr fun m ↦ by ring

/-- Ratio asymptotic $W_{i,am+b}(x) / W_{i,am+b+d}(x) \to \alpha(x)^{-d}$ along $am + b$ ($a \ge 1$)
for $x > 0$ and $d \in \mathbb{Z}$. -/
theorem tendsto_binetW_div_binetW_add_atTop {x : ℝ} (hx : 0 < x) {i : ℕ}
    {a : ℕ} (ha : 1 ≤ a) (b : ℕ) (d : ℤ) :
    Filter.Tendsto
      (fun m : ℕ ↦ binetW x i ((a * m + b : ℕ) : ℤ) / binetW x i (((a * m + b : ℕ) : ℤ) + d))
      Filter.atTop (nhds (domRoot x ^ (-d))) := by
  have hα0 := domRoot_pos x
  have hg1 : Filter.Tendsto (fun m : ℕ ↦ ((a * m + b : ℕ) : ℤ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun N ↦ by
      filter_upwards [Filter.eventually_ge_atTop N.toNat] with m hm
      have : N.toNat ≤ a * m + b := by nlinarith
      omega
  have hg2 : Filter.Tendsto (fun m : ℕ ↦ ((a * m + b : ℕ) : ℤ) + d) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun N ↦ by
      filter_upwards [hg1.eventually_ge_atTop (N - d)] with m hm; omega
  have h1 := tendsto_binetW_div_zpow_of_tendsto hx i hg1
  have h2 := (tendsto_binetW_div_zpow_of_tendsto hx i hg2).mul_const (domRoot x ^ d)
  rw [one_mul] at h2
  have hquot := h1.div h2 (zpow_ne_zero d hα0.ne'); rw [one_div, ← zpow_neg] at hquot
  refine hquot.congr fun m ↦ ?_
  simp only [Pi.div_apply]
  rw [zpow_add₀ hα0.ne', ← div_div (binetW x i _), div_mul_cancel₀ _ (zpow_ne_zero _ hα0.ne'),
    div_div_div_cancel_right₀ (zpow_ne_zero _ hα0.ne')]

private lemma summable_const_div_binetW {x : ℝ} (hx : 0 < x) {i : ℕ} (c : ℝ)
    {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    Summable (fun m : ℕ ↦ c / binetW x i ((a * m + b : ℕ) : ℤ)) := by
  have hα := one_lt_domRoot hx; have hα0 := domRoot_pos x
  have hc0 : 0 < (1 - (domRoot x ^ 2)⁻¹) * domRoot x ^ b :=
    mul_pos (by linarith [inv_lt_one_of_one_lt₀ (show 1 < domRoot x ^ 2 by nlinarith)])
      (pow_pos hα0 b)
  have hr : (domRoot x ^ a)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hα (by omega))
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (by positivity) hr).mul_left
      (|c| / ((1 - (domRoot x ^ 2)⁻¹) * domRoot x ^ b))) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hn : (1 : ℤ) ≤ ((a * m + b : ℕ) : ℤ) := by exact_mod_cast (show 1 ≤ a * m + b by nlinarith)
  have hbound := binetW_ge_const_mul_zpow hx i hn
  have hpow : (1 - (domRoot x ^ 2)⁻¹) * domRoot x ^ ((a * m + b : ℕ) : ℤ) =
      ((1 - (domRoot x ^ 2)⁻¹) * domRoot x ^ b) * (domRoot x ^ a) ^ m := by
    rw [zpow_natCast, pow_add, pow_mul]; ring
  rw [hpow] at hbound; rw [Real.norm_eq_abs, abs_div, abs_of_pos (binetW_pos hx hn)]
  refine (div_le_div_of_nonneg_left (abs_nonneg c)
    (mul_pos hc0 (pow_pos (pow_pos hα0 a) m)) hbound).trans_eq ?_
  rw [div_mul_eq_div_div, div_eq_mul_inv, inv_pow]

private lemma abs_artanh_le_two_mul {t : ℝ} (ht : |t| ≤ 1 / 2) : |Real.artanh t| ≤ 2 * |t| := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → Real.artanh u ≤ 2 * u := fun u hu0 huhalf ↦ by
    have h1mu : 0 < 1 - u := by linarith
    rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩]
    have hlog := Real.log_le_sub_one_of_pos (div_pos (show 0 < 1 + u by linarith) h1mu)
    have hsub : (1 + u) / (1 - u) - 1 = 2 * u / (1 - u) := by field_simp [h1mu.ne']; ring
    linarith [(div_le_iff₀ h1mu).mpr (show 2 * u ≤ 4 * u * (1 - u) by nlinarith)]
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg (Real.artanh_nonneg ht0), abs_of_nonneg ht0]
    exact hnonneg t ht0 (by linarith [(abs_le.mp ht).2])
  · have hnt : 0 ≤ -t := by linarith
    rw [← abs_neg (Real.artanh t), ← artanh_neg, abs_of_nonneg (Real.artanh_nonneg hnt),
      ← abs_neg t, abs_of_nonneg hnt]
    exact hnonneg (-t) hnt (by linarith [(abs_le.mp ht).1])

private lemma abs_invTrig_le_two_mul (θ : ℤ) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |invTrig θ t| ≤ 2 * |t| := by
  rw [invTrig_def]; split_ifs
  · linarith [Real.abs_arctan_le_abs (x := t), abs_nonneg t]
  · exact abs_artanh_le_two_mul ht

/-- **Exponential summability of `invTrig` along Lucas progressions.** For $x > 0$,
$i \in \mathbb{N}$, $\theta \in \mathbb{Z}$, $c \in \mathbb{R}$, $a \ge 1$, and $b \in \mathbb{N}$,
the sequence $m \mapsto T_\theta(c / W_{i,am+b}(x))$ is summable on $\mathbb{N}$. -/
theorem summable_invTrig_const_div_binetW {x : ℝ} (hx : 0 < x) {i : ℕ} (θ : ℤ) (c : ℝ)
    {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    Summable (fun m : ℕ ↦ invTrig θ (c / binetW x i ((a * m + b : ℕ) : ℤ))) := by
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_const_div_binetW hx (i := i) c ha b).abs.mul_left 2) ?_
  filter_upwards [(tendsto_const_div_binetW_atTop hx (i := i) c ha b)
    (Metric.closedBall_mem_nhds 0 (show (0 : ℝ) < 1 / 2 by norm_num))] with m hm
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
  rw [Real.norm_eq_abs]; exact abs_invTrig_le_two_mul θ hm

/-- Along any progression $am + b$ ($a \ge 1$), $T_\theta(c / W_{i,am+b}(x)) \to 0$ when $x > 0$. -/
theorem tendsto_invTrig_const_div_binetW_atTop {x : ℝ} (hx : 0 < x) {i : ℕ} (θ : ℤ) (c : ℝ)
    {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ invTrig θ (c / binetW x i ((a * m + b : ℕ) : ℤ)))
      Filter.atTop (nhds 0) :=
  (summable_invTrig_const_div_binetW hx θ c ha b).tendsto_atTop_zero

/-- **Finite signed telescoping sum.** For $\eta \in \mathbb{Z}$, $f : \mathbb{N} \to \mathbb{R}$,
starting index $m_0 \ge 1$, and length $N \in \mathbb{N}$,
$\sum_{k=0}^{N-1} \eta^{k+m_0-1} (f(k+m_0) - \eta f(k+m_0+1)) =
\eta^{m_0-1} f(m_0) - \eta^{N+m_0-1} f(N+m_0)$. -/
theorem sum_range_sign_sub (η : ℤ) (f : ℕ → ℝ) (m₀ N : ℕ) (hm₀ : 1 ≤ m₀) :
    ∑ k ∈ Finset.range N, (η : ℝ) ^ (k + m₀ - 1) * (f (k + m₀) - (η : ℝ) * f (k + m₀ + 1)) =
      (η : ℝ) ^ (m₀ - 1) * f m₀ - (η : ℝ) ^ (N + m₀ - 1) * f (N + m₀) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show N + 1 + m₀ - 1 = (N + m₀ - 1) + 1 by omega, pow_succ,
      show N + 1 + m₀ = N + m₀ + 1 by omega]; ring

/-- Specialization of `sum_range_sign_sub` at $m_0 = 1$. -/
theorem sum_range_sign_sub_one (η : ℤ) (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (η : ℝ) ^ k * (f (k + 1) - (η : ℝ) * f (k + 2)) =
      f 1 - (η : ℝ) ^ N * f (N + 1) := by simpa using sum_range_sign_sub η f 1 N le_rfl

private lemma summable_sign_pow_mul {η : ℤ} (hη : η = 1 ∨ η = -1) {g : ℕ → ℝ} (hg : Summable g)
    (c : ℕ) : Summable (fun k : ℕ ↦ (η : ℝ) ^ (k + c) * g k) := by
  rcases hη with rfl | rfl
  · simpa using hg
  · simp only [Int.cast_neg, Int.cast_one]
    have heven : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + c) * g (2 * k)) := by
      have hpow : ∀ k : ℕ, (-1 : ℝ) ^ (2 * k + c) = (-1 : ℝ) ^ c := fun k ↦ by
        rw [pow_add, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
      simp_rw [hpow]; exact (hg.comp_injective (mul_right_injective₀ two_ne_zero)).mul_left _
    have hodd : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1 + c) * g (2 * k + 1)) := by
      have hpow : ∀ k : ℕ, (-1 : ℝ) ^ (2 * k + 1 + c) = -((-1 : ℝ) ^ c) := fun k ↦ by
        rw [show 2 * k + 1 + c = 2 * k + (c + 1) by omega, pow_add, pow_mul,
          show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul, pow_succ]; ring
      simp_rw [hpow]
      exact (hg.comp_injective ((add_left_injective 1).comp
        (mul_right_injective₀ two_ne_zero))).mul_left _
    exact Summable.even_add_odd heven hodd

/-- **Infinite signed telescoping series (`HasSum`).** For $\eta \in \{1, -1\}$, summable
$f : \mathbb{N} \to \mathbb{R}$, and $m_0 \ge 1$,
$\sum_{k=0}^\infty \eta^{k+m_0-1} (f(k+m_0) - \eta f(k+m_0+1)) = \eta^{m_0-1} f(m_0)$. -/
theorem hasSum_sign_sub {η : ℤ} (hη : η = 1 ∨ η = -1) {f : ℕ → ℝ} (hf : Summable f)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) :
    HasSum (fun k : ℕ ↦ (η : ℝ) ^ (k + m₀ - 1) * (f (k + m₀) - (η : ℝ) * f (k + m₀ + 1)))
      ((η : ℝ) ^ (m₀ - 1) * f m₀) := by
  have hg := ((summable_nat_add_iff m₀).mpr hf).sub
    (((summable_nat_add_iff (m₀ + 1)).mpr hf).mul_left (η : ℝ))
  have hsum : Summable (fun k : ℕ ↦ (η : ℝ) ^ (k + m₀ - 1) *
      (f (k + m₀) - (η : ℝ) * f (k + m₀ + 1))) := by
    have hterm_eq : (fun k : ℕ ↦ (η : ℝ) ^ (k + m₀ - 1) *
        (f (k + m₀) - (η : ℝ) * f (k + m₀ + 1))) =
        fun k : ℕ ↦ (η : ℝ) ^ (k + (m₀ - 1)) * (f (k + m₀) - (η : ℝ) * f (k + m₀ + 1)) := by
      ext k; rw [show k + m₀ - 1 = k + (m₀ - 1) by omega]
    rw [hterm_eq]; exact summable_sign_pow_mul hη hg (m₀ - 1)
  rw [hsum.hasSum_iff_tendsto_nat]; simp_rw [sum_range_sign_sub η f m₀ _ hm₀]
  have hf_zero := ((summable_nat_add_iff m₀).mpr hf).tendsto_atTop_zero
  have hrem : Filter.Tendsto (fun N : ℕ ↦ (η : ℝ) ^ (N + m₀ - 1) * f (N + m₀))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_) (by simpa using hf_zero.norm)
    have habs : |(η : ℝ)| = 1 := by rcases hη with rfl | rfl <;> norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_pow, habs, one_pow, one_mul]
  simpa using tendsto_const_nhds.sub hrem

/-- Specialization of `hasSum_sign_sub` at starting index $m_0 = 1$. -/
theorem hasSum_sign_sub_one {η : ℤ} (hη : η = 1 ∨ η = -1) {f : ℕ → ℝ} (hf : Summable f) :
    HasSum (fun k : ℕ ↦ (η : ℝ) ^ k * (f (k + 1) - (η : ℝ) * f (k + 2))) (f 1) := by
  simpa using hasSum_sign_sub hη hf (m₀ := 1) le_rfl

/-- Finite-product exponentiation of weighted $\mathrm{artanh}$ sums: for $|u_k| < 1$ on $s$,
$\prod_{k \in s} \left(\frac{1 + u_k}{1 - u_k}\right)^{e_k} =
\exp\bigl(2 \sum_{k \in s} e_k\,\mathrm{artanh}(u_k)\bigr)$. -/
theorem prod_zpow_one_add_div_one_sub_eq_exp {ι : Type*} (s : Finset ι) (e : ι → ℤ)
    {u : ι → ℝ} (hu : ∀ k ∈ s, |u k| < 1) :
    ∏ k ∈ s, ((1 + u k) / (1 - u k)) ^ (e k) =
      Real.exp (2 * ∑ k ∈ s, (e k : ℝ) * Real.artanh (u k)) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [show 2 * ((e k : ℝ) * Real.artanh (u k)) = (e k : ℝ) * (2 * Real.artanh (u k)) by ring,
    exp_zpow_two_mul_artanh (e k) (hu k hk)]

/-- **Infinite-product exponentiation of `HasSum` for `artanh` (`HasProd`).** If $|u_k| < 1$ for
every $k \in \mathbb{N}$ and $\sum_{k=0}^\infty e_k\,\mathrm{artanh}(u_k) = S$ (`HasSum`), then
$\prod_{k=0}^\infty \left(\frac{1 + u_k}{1 - u_k}\right)^{e_k} = e^{2S}$ (`HasProd`). -/
theorem hasProd_zpow_one_add_div_one_sub_of_hasSum_artanh {e : ℕ → ℤ} {u : ℕ → ℝ}
    (hu : ∀ k, |u k| < 1) {S : ℝ}
    (hS : HasSum (fun k : ℕ ↦ (e k : ℝ) * Real.artanh (u k)) S) :
    HasProd (fun k : ℕ ↦ ((1 + u k) / (1 - u k)) ^ (e k)) (Real.exp (2 * S)) :=
  ((hS.const_mul 2).rexp).congr fun s ↦
    (prod_zpow_one_add_div_one_sub_eq_exp s e fun k _ ↦ hu k).symm

end Papers.arxiv_2610_24667
