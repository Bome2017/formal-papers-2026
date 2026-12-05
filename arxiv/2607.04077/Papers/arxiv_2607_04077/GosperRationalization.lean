module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Victor Feldman, "Anomalous Partial
   Quotients in the Continued Fraction of $\sqrt{\zeta(3)-S_N}$", arXiv:2607.04077,
   https://arxiv.org/abs/2607.04077v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Papers.arxiv_2607_04077.ContinuedFractionChain

import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gosper's Bihomographic Algorithm, Quasi-Polynomial Quotients, and Rationalization

This module formalizes under standard Lean axioms Gosper's $2 \times 2 \times 2$ bihomographic
continued-fraction state machine, the unconditional initial continued-fraction partial quotients of
$g(N) = \sqrt{(\zeta(3) - S_N) / 2}$ for all $N \ge 2$ and at every Pell index $N_k$ ($k \ge 1$),
the quotient ring $\mathcal{R} = \mathbb{Z}[M, Q, Y] / (Q^2 - 2 M^2 + 1,\, Y^2 - 2 Y - 1)$ and
Gosper-state identities, and the rationalization proof localizing $z_{Q/M}(N_k) \in (M_k - 1, M_k)$
for `arXiv:2607.04077`.

## Main declarations

* `Papers.arxiv_2607_04077.GosperTensor`, `GosperTensor.ingestX`, `GosperTensor.ingestY`,
  `gosperInit`: bihomographic $2 \times 2 \times 2$ tensor, ingestion soundness
  (`GosperTensor.ingestX_eval`, `GosperTensor.ingestY_eval`), and reciprocal-product initial state.
* `Papers.arxiv_2607_04077.two_mul_invSqrtTwoTail_bounds_deg7`,
  `halfTailSqrt_continuedFraction_prefix`, `halfTailSqrt_pellIndex_partDens`,
  `IsEventuallyQuasiPolynomialPartDen`, `HalfTailQuasiPolynomialConjecture`: degree-$7$ enclosure of
  $1 / g(N)$, continued-fraction prefix of $g(N)$ ($N \ge 2$) and $g(N_k)$ ($k \ge 1$), sharpness
  at $N = 1$ and $k = 0$, and the quasi-polynomial conjecture proved at depths $0, 1, 2$.
* `Papers.arxiv_2607_04077.pellSilverRatio`, `GosperRing`, `gosperEvalHom`, `gosperState`,
  `halfTailRem`, `gosperLeadingRatio`: silver ratio $Y = 1 + \sqrt{2}$, continued fraction of
  $\sqrt{2}$, per-step growth rates, quotient ring $\mathcal{R}$, exact Gosper state, and
  leading-tail shift (`gosperLeadingRatio_sq`, `not_gosperLeadingRatio_mem_Ioo_sub_one`).
* `Papers.arxiv_2607_04077.ratSeriesApprox`, `pellRatApprox`,
  `pellRatApprox_bounds_from_leading`, `pellRatApprox_mem_Ioo`, `pellRatApprox_mem_Ioo_of_one_le`:
  rationalized series $z_{Q/M}(N)$ and both derivations of $z_{Q/M}(N_k) \in (M_k - 1, M_k)$.

## Source correspondence

* Section 1.1: `tendsto_pellM_succ_div_pellM`, `tendsto_pellIndex_succ_div_pellIndex`.
* Section 4.1: `GosperTensor`, `GosperTensor.ingestX`, `GosperTensor.ingestY`, `gosperInit`,
  `GosperTensor.ingestX_eval`, `GosperTensor.ingestY_eval`, `gosperInit_eval_halfTailSqrt`.
* Section 4.2 (`\ref{prop:gcf}`, `\eqref{eq:gcf}`, `\eqref{eq:gcf-pell}`) & Section 6, Open
  Problem 1 (`\ref{op:gcf}`): `two_mul_invSqrtTwoTail_bounds_deg7`,
  `halfTailSqrt_continuedFraction_prefix`, `halfTailSqrt_one_partDen_two_ne_formula`,
  `halfTailSqrt_pellIndex_partDens`, `halfTailSqrt_pellIndex_zero_partDen_one_ne`,
  `IsEventuallyQuasiPolynomialPartDen`, `HalfTailQuasiPolynomialConjecture`,
  `isEventuallyQuasiPolynomialPartDen_zero`, `isEventuallyQuasiPolynomialPartDen_one`,
  `isEventuallyQuasiPolynomialPartDen_two`.
* Section 4.3 (`\ref{prop:gosper-state}`, `\eqref{eq:state}`, Remark on lines 503–510):
  `pellSilverRatio`, `sqrt_two_cf_h`, `sqrt_two_partDens`, `gosperIdeal`, `GosperRing`,
  `gosperEvalHom`, `gosperState`, `halfTailRem`, `inv_sqrt_zeta3Tail_pellIndex_eq_gosperState`,
  `gosperLeadingRatio`, `gosperLeadingRatio_sq`, `not_gosperLeadingRatio_mem_Ioo_sub_one`,
  `tendsto_gosperLeadingRatio_div_pellM`.
* Section 5 (`\eqref{eq:fdef}`–`\eqref{eq:gap}`, `\ref{prop:rat-value}`): `ratSeriesApprox`,
  `pellRatApprox`, `ratSeriesApprox_eq_div_sqrt_two_mul`, `pellRatApprox_eq_div_sqrt_two_mul`,
  `pell_convergent_ratio_sq`, `pell_convergent_ratio_mem_Ioo`, `abs_sqrt_two_sub_pell_ratio`,
  `abs_sqrt_two_sub_pell_ratio_le`, `pellRatApprox_bounds_from_leading`,
  `pellRatApprox_eq_sqrt_mul_sub_pellRemainder`, `pellRatApprox_mem_Ioo`, `floor_pellRatApprox`,
  `pellRatApprox_cf_h`, `pellRatApprox_mem_Ioo_of_one_le`, `floor_pellRatApprox_of_one_le`,
  `pellRatApprox_cf_h_of_one_le`, `pell_leading_rat_identity`.

## Formalization Notes

None.
-/

public section

open scoped Topology

namespace Papers.arxiv_2607_04077

/-! ### Part 1: Gosper's $2 \times 2 \times 2$ bihomographic continued-fraction tensor -/

/-- Gosper's $2 \times 2 \times 2$ bihomographic tensor over `R`, representing the formal rational
expression $(x, y) \mapsto (a x y + b x + c y + d) / (e x y + f x + g y + h)$. -/
@[ext]
structure GosperTensor (R : Type*) where
  /-- Numerator coefficient of $x y$. -/
  a : R
  /-- Numerator coefficient of $x$. -/
  b : R
  /-- Numerator coefficient of $y$. -/
  c : R
  /-- Numerator constant term. -/
  d : R
  /-- Denominator coefficient of $x y$. -/
  e : R
  /-- Denominator coefficient of $x$. -/
  f : R
  /-- Denominator coefficient of $y$. -/
  g : R
  /-- Denominator constant term. -/
  h : R

section TensorSemiring
variable {R S W : Type*} [Semiring R] [Semiring S] [Semiring W]

/-- Bilinear numerator $a x y + b x + c y + d$ of a bihomographic tensor `T` at $(x, y)$. -/
def GosperTensor.num (T : GosperTensor R) (x y : R) : R := T.a * x * y + T.b * x + T.c * y + T.d
/-- Definitional unfolding of `GosperTensor.num`. -/
theorem GosperTensor.num_def (T : GosperTensor R) (x y : R) :
    T.num x y = T.a * x * y + T.b * x + T.c * y + T.d := by rfl

/-- Bilinear denominator $e x y + f x + g y + h$ of a bihomographic tensor `T` at $(x, y)$. -/
def GosperTensor.den (T : GosperTensor R) (x y : R) : R := T.e * x * y + T.f * x + T.g * y + T.h
/-- Definitional unfolding of `GosperTensor.den`. -/
theorem GosperTensor.den_def (T : GosperTensor R) (x y : R) :
    T.den x y = T.e * x * y + T.f * x + T.g * y + T.h := by rfl

/-- Pushforward of a `GosperTensor` along a semiring homomorphism $\varphi : R \to+* S$. -/
def GosperTensor.map (φ : R →+* S) (T : GosperTensor R) : GosperTensor S :=
  ⟨φ T.a, φ T.b, φ T.c, φ T.d, φ T.e, φ T.f, φ T.g, φ T.h⟩
/-- Definitional unfolding of `GosperTensor.map`. -/
theorem GosperTensor.map_def (φ : R →+* S) (T : GosperTensor R) :
    T.map φ = ⟨φ T.a, φ T.b, φ T.c, φ T.d, φ T.e, φ T.f, φ T.g, φ T.h⟩ := by rfl

/-- Gosper's $x$-ingestion operator, substituting $x \mapsto p + 1 / x'$ and clearing $x'$. -/
def GosperTensor.ingestX (T : GosperTensor R) (p : R) : GosperTensor R :=
  ⟨T.a * p + T.c, T.b * p + T.d, T.a, T.b, T.e * p + T.g, T.f * p + T.h, T.e, T.f⟩
/-- Definitional unfolding of `GosperTensor.ingestX`. -/
theorem GosperTensor.ingestX_def (T : GosperTensor R) (p : R) :
    T.ingestX p =
      ⟨T.a * p + T.c, T.b * p + T.d, T.a, T.b, T.e * p + T.g, T.f * p + T.h, T.e, T.f⟩ := by rfl

/-- Gosper's $y$-ingestion operator, substituting $y \mapsto q + 1 / y'$ and clearing $y'$. -/
def GosperTensor.ingestY (T : GosperTensor R) (q : R) : GosperTensor R :=
  ⟨T.a * q + T.b, T.a, T.c * q + T.d, T.c, T.e * q + T.f, T.e, T.g * q + T.h, T.g⟩
/-- Definitional unfolding of `GosperTensor.ingestY`. -/
theorem GosperTensor.ingestY_def (T : GosperTensor R) (q : R) :
    T.ingestY q =
      ⟨T.a * q + T.b, T.a, T.c * q + T.d, T.c, T.e * q + T.f, T.e, T.g * q + T.h, T.g⟩ := by rfl

/-- Initial Gosper tensor $(0, 0, 0, 1;\, 1, 0, 0, 0)$ representing $(x, y) \mapsto 1 / (x y)$. -/
def gosperInit : GosperTensor R := ⟨0, 0, 0, 1, 1, 0, 0, 0⟩
/-- Definitional unfolding of `gosperInit`. -/
theorem gosperInit_def : (gosperInit : GosperTensor R) = ⟨0, 0, 0, 1, 1, 0, 0, 0⟩ := by rfl

section TensorProjections
variable (φ : R →+* S) (T : GosperTensor R) (p q : R)
@[simp, grind =] theorem GosperTensor.map_a : (T.map φ).a = φ T.a := by rfl
@[simp, grind =] theorem GosperTensor.map_b : (T.map φ).b = φ T.b := by rfl
@[simp, grind =] theorem GosperTensor.map_c : (T.map φ).c = φ T.c := by rfl
@[simp, grind =] theorem GosperTensor.map_d : (T.map φ).d = φ T.d := by rfl
@[simp, grind =] theorem GosperTensor.map_e : (T.map φ).e = φ T.e := by rfl
@[simp, grind =] theorem GosperTensor.map_f : (T.map φ).f = φ T.f := by rfl
@[simp, grind =] theorem GosperTensor.map_g : (T.map φ).g = φ T.g := by rfl
@[simp, grind =] theorem GosperTensor.map_h : (T.map φ).h = φ T.h := by rfl
@[simp, grind =] theorem GosperTensor.ingestX_a : (T.ingestX p).a = T.a * p + T.c := by rfl
@[simp, grind =] theorem GosperTensor.ingestX_b : (T.ingestX p).b = T.b * p + T.d := by rfl
@[simp, grind =] theorem GosperTensor.ingestX_c : (T.ingestX p).c = T.a := by rfl
@[simp, grind =] theorem GosperTensor.ingestX_d : (T.ingestX p).d = T.b := by rfl
@[simp, grind =] theorem GosperTensor.ingestX_e : (T.ingestX p).e = T.e * p + T.g := by rfl
@[simp, grind =] theorem GosperTensor.ingestX_f : (T.ingestX p).f = T.f * p + T.h := by rfl
@[simp, grind =] theorem GosperTensor.ingestX_g : (T.ingestX p).g = T.e := by rfl
@[simp, grind =] theorem GosperTensor.ingestX_h : (T.ingestX p).h = T.f := by rfl
@[simp, grind =] theorem GosperTensor.ingestY_a : (T.ingestY q).a = T.a * q + T.b := by rfl
@[simp, grind =] theorem GosperTensor.ingestY_b : (T.ingestY q).b = T.a := by rfl
@[simp, grind =] theorem GosperTensor.ingestY_c : (T.ingestY q).c = T.c * q + T.d := by rfl
@[simp, grind =] theorem GosperTensor.ingestY_d : (T.ingestY q).d = T.c := by rfl
@[simp, grind =] theorem GosperTensor.ingestY_e : (T.ingestY q).e = T.e * q + T.f := by rfl
@[simp, grind =] theorem GosperTensor.ingestY_f : (T.ingestY q).f = T.e := by rfl
@[simp, grind =] theorem GosperTensor.ingestY_g : (T.ingestY q).g = T.g * q + T.h := by rfl
@[simp, grind =] theorem GosperTensor.ingestY_h : (T.ingestY q).h = T.g := by rfl
@[simp, grind =] theorem gosperInit_a : (gosperInit : GosperTensor R).a = 0 := by rfl
@[simp, grind =] theorem gosperInit_b : (gosperInit : GosperTensor R).b = 0 := by rfl
@[simp, grind =] theorem gosperInit_c : (gosperInit : GosperTensor R).c = 0 := by rfl
@[simp, grind =] theorem gosperInit_d : (gosperInit : GosperTensor R).d = 1 := by rfl
@[simp, grind =] theorem gosperInit_e : (gosperInit : GosperTensor R).e = 1 := by rfl
@[simp, grind =] theorem gosperInit_f : (gosperInit : GosperTensor R).f = 0 := by rfl
@[simp, grind =] theorem gosperInit_g : (gosperInit : GosperTensor R).g = 0 := by rfl
@[simp, grind =] theorem gosperInit_h : (gosperInit : GosperTensor R).h = 0 := by rfl
end TensorProjections

@[simp, grind =]
theorem GosperTensor.map_id (T : GosperTensor R) : T.map (RingHom.id R) = T := by ext <;> rfl

/-- Functorial composition law for `GosperTensor.map`. -/
theorem GosperTensor.map_comp (ψ : S →+* W) (φ : R →+* S) (T : GosperTensor R) :
    (T.map φ).map ψ = T.map (ψ.comp φ) := by ext <;> rfl

/-- Homomorphic compatibility of `GosperTensor.num` with `GosperTensor.map`. -/
theorem GosperTensor.map_num (φ : R →+* S) (T : GosperTensor R) (x y : R) :
    (T.map φ).num (φ x) (φ y) = φ (T.num x y) := by simp [GosperTensor.num_def]

/-- Homomorphic compatibility of `GosperTensor.den` with `GosperTensor.map`. -/
theorem GosperTensor.map_den (φ : R →+* S) (T : GosperTensor R) (x y : R) :
    (T.map φ).den (φ x) (φ y) = φ (T.den x y) := by simp [GosperTensor.den_def]

@[simp, grind =]
theorem GosperTensor.map_ingestX (φ : R →+* S) (T : GosperTensor R) (p : R) :
    (T.ingestX p).map φ = (T.map φ).ingestX (φ p) := by ext <;> simp

@[simp, grind =]
theorem GosperTensor.map_ingestY (φ : R →+* S) (T : GosperTensor R) (q : R) :
    (T.ingestY q).map φ = (T.map φ).ingestY (φ q) := by ext <;> simp

@[simp, grind =]
theorem map_gosperInit (φ : R →+* S) : (gosperInit : GosperTensor R).map φ = gosperInit := by
  ext <;> simp

@[simp, grind =] theorem gosperInit_num (x y : R) : (gosperInit : GosperTensor R).num x y = 1 := by
  simp [GosperTensor.num_def]
@[simp, grind =] theorem gosperInit_den (x y : R) :
    (gosperInit : GosperTensor R).den x y = x * y := by simp [GosperTensor.den_def]

end TensorSemiring

section TensorField
variable {K : Type*} [Field K]

/-- Rational evaluation `T.num x y / T.den x y` of a `GosperTensor` over a field `K`. -/
def GosperTensor.eval (T : GosperTensor K) (x y : K) : K := T.num x y / T.den x y
/-- Definitional unfolding of `GosperTensor.eval`. -/
theorem GosperTensor.eval_def (T : GosperTensor K) (x y : K) :
    T.eval x y = T.num x y / T.den x y := by rfl

/-- Evaluation of `gosperInit` at $(x, y)$ over a field equals $1 / (x y)$. -/
@[simp, grind =]
theorem gosperInit_eval (x y : K) : (gosperInit : GosperTensor K).eval x y = 1 / (x * y) := by
  rw [GosperTensor.eval_def, gosperInit_num, gosperInit_den]

/-- Numerator scaling identity for `GosperTensor.ingestX` at any nonzero tail $x'$. -/
theorem GosperTensor.ingestX_num (T : GosperTensor K) (p : K) {x' : K} (hx' : x' ≠ 0) (y : K) :
    (T.ingestX p).num x' y = x' * T.num (p + 1 / x') y := by
  simp only [GosperTensor.num_def, GosperTensor.ingestX_a, GosperTensor.ingestX_b,
    GosperTensor.ingestX_c, GosperTensor.ingestX_d]; field_simp [hx']; ring
/-- Denominator scaling identity for `GosperTensor.ingestX` at any nonzero tail $x'$. -/
theorem GosperTensor.ingestX_den (T : GosperTensor K) (p : K) {x' : K} (hx' : x' ≠ 0) (y : K) :
    (T.ingestX p).den x' y = x' * T.den (p + 1 / x') y := by
  simp only [GosperTensor.den_def, GosperTensor.ingestX_e, GosperTensor.ingestX_f,
    GosperTensor.ingestX_g, GosperTensor.ingestX_h]; field_simp [hx']; ring
/-- Non-vanishing equivalence for `(T.ingestX p).den` at $(x', y)$ when $x' \neq 0$. -/
theorem GosperTensor.ingestX_den_ne_zero_iff (T : GosperTensor K) (p : K) {x' : K} (hx' : x' ≠ 0)
    (y : K) : (T.ingestX p).den x' y ≠ 0 ↔ T.den (p + 1 / x') y ≠ 0 := by
  rw [T.ingestX_den p hx' y, mul_ne_zero_iff, and_iff_right hx']
/-- Rational evaluation soundness of `GosperTensor.ingestX` at any nonzero tail $x'$. -/
theorem GosperTensor.ingestX_eval (T : GosperTensor K) (p : K) {x' : K} (hx' : x' ≠ 0) (y : K) :
    (T.ingestX p).eval x' y = T.eval (p + 1 / x') y := by
  rw [GosperTensor.eval_def, GosperTensor.eval_def, T.ingestX_num p hx' y, T.ingestX_den p hx' y,
    mul_div_mul_left _ _ hx']

/-- Numerator scaling identity for `GosperTensor.ingestY` at any nonzero tail $y'$. -/
theorem GosperTensor.ingestY_num (T : GosperTensor K) (q x : K) {y' : K} (hy' : y' ≠ 0) :
    (T.ingestY q).num x y' = y' * T.num x (q + 1 / y') := by
  simp only [GosperTensor.num_def, GosperTensor.ingestY_a, GosperTensor.ingestY_b,
    GosperTensor.ingestY_c, GosperTensor.ingestY_d]; field_simp [hy']; ring
/-- Denominator scaling identity for `GosperTensor.ingestY` at any nonzero tail $y'$. -/
theorem GosperTensor.ingestY_den (T : GosperTensor K) (q x : K) {y' : K} (hy' : y' ≠ 0) :
    (T.ingestY q).den x y' = y' * T.den x (q + 1 / y') := by
  simp only [GosperTensor.den_def, GosperTensor.ingestY_e, GosperTensor.ingestY_f,
    GosperTensor.ingestY_g, GosperTensor.ingestY_h]; field_simp [hy']; ring
/-- Non-vanishing equivalence for `(T.ingestY q).den` at $(x, y')$ when $y' \neq 0$. -/
theorem GosperTensor.ingestY_den_ne_zero_iff (T : GosperTensor K) (q x : K) {y' : K}
    (hy' : y' ≠ 0) : (T.ingestY q).den x y' ≠ 0 ↔ T.den x (q + 1 / y') ≠ 0 := by
  rw [T.ingestY_den q x hy', mul_ne_zero_iff, and_iff_right hy']
/-- Rational evaluation soundness of `GosperTensor.ingestY` at any nonzero tail $y'$. -/
theorem GosperTensor.ingestY_eval (T : GosperTensor K) (q x : K) {y' : K} (hy' : y' ≠ 0) :
    (T.ingestY q).eval x y' = T.eval x (q + 1 / y') := by
  rw [GosperTensor.eval_def, GosperTensor.eval_def, T.ingestY_num q x hy', T.ingestY_den q x hy',
    mul_div_mul_left _ _ hy']
end TensorField

/-- Non-vanishing of `(gosperInit : GosperTensor ℝ).den` at $(g(N), \sqrt{2})$. -/
theorem gosperInit_den_halfTailSqrt_ne_zero (N : ℕ) :
    (gosperInit : GosperTensor ℝ).den (halfTailSqrt N) (Real.sqrt 2) ≠ 0 := by
  rw [gosperInit_den]
  exact mul_ne_zero (halfTailSqrt_pos N).ne' (Real.sqrt_pos.mpr zero_lt_two).ne'
/-- Exact evaluation of `gosperInit` at $(g(N), \sqrt{2})$ yielding $1 / \sqrt{R_N}$. -/
theorem gosperInit_eval_halfTailSqrt (N : ℕ) :
    (gosperInit : GosperTensor ℝ).eval (halfTailSqrt N) (Real.sqrt 2) =
      1 / Real.sqrt (zeta3Tail N) := by
  rw [gosperInit_eval, halfTailSqrt_def, ← Real.sqrt_mul (half_pos (zeta3Tail_pos N)).le 2,
    div_mul_cancel₀ _ two_ne_zero]

/-! ### Part 2: Unconditional continued fraction of $g(N) = \sqrt{R_N / 2}$ -/

private lemma cf_of_partDens_get?_zero {w : ℝ} (hw : Int.fract w ≠ 0) :
    (GenContFract.of w).partDens.get? 0 = some (⌊(Int.fract w)⁻¹⌋ : ℝ) :=
  GenContFract.partDen_eq_s_b (GenContFract.of_s_head hw)
private lemma cf_of_partDens_get?_succ (w : ℝ) (n : ℕ) :
    (GenContFract.of w).partDens.get? (n + 1) =
      (GenContFract.of (Int.fract w)⁻¹).partDens.get? n := by
  rcases h : (GenContFract.of (Int.fract w)⁻¹).s.get? n with _ | gp
  · have h1 : (GenContFract.of w).s.get? (n + 1) = none := by rw [GenContFract.of_s_succ, h]
    rw [GenContFract.partDen_none_iff_s_none.mpr h1, GenContFract.partDen_none_iff_s_none.mpr h]
  · have h1 : (GenContFract.of w).s.get? (n + 1) = some gp := by rw [GenContFract.of_s_succ, h]
    rw [GenContFract.partDen_eq_s_b h1, GenContFract.partDen_eq_s_b h]

private lemma cf_step_partDens {x : ℝ} {b : ℤ} (hlo : (b : ℝ) < x) (hhi : x < (b : ℝ) + 1) :
    ⌊x⌋ = b ∧ (GenContFract.of x).partDens.get? 0 = some (⌊1 / (x - (b : ℝ))⌋ : ℝ) ∧
      ∀ m : ℕ, (GenContFract.of x).partDens.get? (m + 1) =
        (GenContFract.of (1 / (x - (b : ℝ)))).partDens.get? m := by
  have hfl : ⌊x⌋ = b := Int.floor_eq_iff.mpr ⟨hlo.le, hhi⟩
  have hfr : Int.fract x = x - (b : ℝ) := by rw [Int.fract, hfl]
  have hinv : (Int.fract x)⁻¹ = 1 / (x - (b : ℝ)) := by rw [hfr, one_div]
  exact ⟨hfl, by rw [cf_of_partDens_get?_zero (by rw [hfr]; linarith), hinv],
    fun m ↦ by rw [cf_of_partDens_get?_succ, hinv]⟩

private lemma lt_inv_sqrt_of_sq_lt {a r : ℝ} (hr : 0 < r) (h : r * a ^ 2 < 1) :
    a < 1 / Real.sqrt r := by
  have hinv : 0 < 1 / Real.sqrt r := by have := Real.sqrt_pos.mpr hr; positivity
  rcases le_or_gt a 0 with ha | ha
  · exact ha.trans_lt hinv
  · exact lt_of_pow_lt_pow_left₀ 2 hinv.le
      (by rw [div_pow, one_pow, Real.sq_sqrt hr.le, lt_div_iff₀ hr]; linarith)
private lemma inv_sqrt_lt_of_lt_sq {b r : ℝ} (hr : 0 < r) (hb : 0 ≤ b) (h : 1 < r * b ^ 2) :
    1 / Real.sqrt r < b :=
  lt_of_pow_lt_pow_left₀ 2 hb
    (by rw [div_pow, one_pow, Real.sq_sqrt hr.le, div_lt_iff₀ hr]; linarith)

private lemma zeta3Tail_le_emAntidiff_add_one_step (N : ℕ) :
    zeta3Tail N ≤ emAntidiff (N + 1) + 10445 / ((N : ℝ) + 1) ^ 21 + 523 / ((N : ℝ) + 1) ^ 20 := by
  have hsucc := zeta3Tail_succ N; have henc := (zeta3Tail_enclosure_tight (N := N + 1) (by omega)).2
  have hdef := emDefect_def ((N : ℝ) + 1)
  have habs : -emDefect ((N : ℝ) + 1) ≤ 10445 / ((N : ℝ) + 1) ^ 21 := (le_abs_self _).trans
    (by simpa [abs_neg] using abs_emDefect_le_tight (by linarith [Nat.cast_nonneg (α := ℝ) N]))
  have hc1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  rw [hc1] at hsucc henc; linarith

private lemma zeta3Tail_gt_trunc14 {N : ℕ} (hN : 2 ≤ N) :
    let j : ℝ := (N : ℝ) + 1
    1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) - 1 / (12 * j ^ 6) +
        1 / (12 * j ^ 8) - 3 / (20 * j ^ 10) + 5 / (12 * j ^ 12) - 691 / (420 * j ^ 14) <
      zeta3Tail N := by
  intro j
  have hj3 : (3 : ℝ) ≤ j := by dsimp [j]; linarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  have hj0 : (0 : ℝ) < j := by linarith
  let t : ℝ := j - 3; have ht : 0 ≤ t := by dsimp [t]; linarith
  have hsub : emAntidiff j -
      (1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) - 1 / (12 * j ^ 6) +
        1 / (12 * j ^ 8) - 3 / (20 * j ^ 10) + 5 / (12 * j ^ 12) - 691 / (420 * j ^ 14)) =
      (7756 + 22050 * t + 3675 * t ^ 2) / (420 * j ^ 18) := by
    rw [emAntidiff_def]; field_simp [hj0.ne']; rw [show j = 3 + t by dsimp [t]; ring]; ring
  linarith [(zeta3Tail_enclosure_tight (N := N) (by omega)).1,
    show 0 < (7756 + 22050 * t + 3675 * t ^ 2) / (420 * j ^ 18) by positivity]

private lemma zeta3Tail_lt_trunc12 {N : ℕ} (hN : 2 ≤ N) :
    let j : ℝ := (N : ℝ) + 1
    zeta3Tail N < 1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) - 1 / (12 * j ^ 6) +
        1 / (12 * j ^ 8) - 3 / (20 * j ^ 10) + 5 / (12 * j ^ 12) := by
  intro j
  rcases eq_or_lt_of_le hN with rfl | hN3
  · have h2 := zeta3Tail_succ 2; have h3 := (zeta3Tail_enclosure_tight (N := 3) (by decide)).2
    rw [emAntidiff_def] at h3; dsimp [j]; norm_num at h2 h3 ⊢; linarith
  · have hj4 : (4 : ℝ) ≤ j := by dsimp [j]; linarith [show (3 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN3]
    have hj0 : (0 : ℝ) < j := by linarith
    let t : ℝ := j - 4; have ht : 0 ≤ t := by dsimp [t]; linarith
    have hstep := zeta3Tail_le_emAntidiff_add_one_step N
    have hdiff : (1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) - 1 / (12 * j ^ 6) +
          1 / (12 * j ^ 8) - 3 / (20 * j ^ 10) + 5 / (12 * j ^ 12)) -
        (emAntidiff j + 10445 / j ^ 21 + 523 / j ^ 20) =
        (3913020 + 16104004 * t + 12811092 * t ^ 2 + 5628679 * t ^ 3 + 1474340 * t ^ 4 +
          228501 * t ^ 5 + 19348 * t ^ 6 + 691 * t ^ 7) / (420 * j ^ 21) := by
      rw [emAntidiff_def]; field_simp [hj0.ne']; rw [show j = 4 + t by dsimp [t]; ring]; ring
    have hpos : 0 < (3913020 + 16104004 * t + 12811092 * t ^ 2 + 5628679 * t ^ 3 +
        1474340 * t ^ 4 + 228501 * t ^ 5 + 19348 * t ^ 6 + 691 * t ^ 7) / (420 * j ^ 21) := by
      positivity
    dsimp [j] at hdiff hpos ⊢; linarith

/-- Degree-$7$ two-sided Laurent expansion of $1 / g(N) = 2\,f(1 / N)$ in $w = 2 N + 1$ for
$N \ge 2$. -/
theorem two_mul_invSqrtTwoTail_bounds_deg7 {N : ℕ} (hN : 2 ≤ N) :
    let w : ℝ := 2 * (N : ℝ) + 1
    w + 1 / (2 * w) - 19 / (24 * w ^ 3) + 179 / (48 * w ^ 5) - 31 / w ^ 7 <
        2 * invSqrtTwoTail N ∧
      2 * invSqrtTwoTail N < w + 1 / (2 * w) - 19 / (24 * w ^ 3) + 179 / (48 * w ^ 5) := by
  intro w; rw [← inv_halfTailSqrt_eq_two_mul, halfTailSqrt_def]
  have hr : 0 < zeta3Tail N / 2 := half_pos (zeta3Tail_pos N)
  let j : ℝ := (N : ℝ) + 1; let t : ℝ := (N : ℝ) - 2
  have ht : 0 ≤ t := by dsimp [t]; linarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  have hj0 : (0 : ℝ) < j := by dsimp [j]; positivity
  have hw0 : (0 : ℝ) < w := by dsimp [w]; positivity
  have hj_eq : j = 3 + t := by dsimp [j, t]; ring
  have hw_eq : w = 5 + 2 * t := by dsimp [w, t]; ring
  constructor
  · refine lt_inv_sqrt_of_sq_lt hr ?_
    have hhi := zeta3Tail_lt_trunc12 hN; dsimp at hhi
    set T12 : ℝ := 1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) - 1 / (12 * j ^ 6) +
      1 / (12 * j ^ 8) - 3 / (20 * j ^ 10) + 5 / (12 * j ^ 12)
    set L7 : ℝ := w + 1 / (2 * w) - 19 / (24 * w ^ 3) + 179 / (48 * w ^ 5) - 31 / w ^ 7
    have hcert : 1 - (T12 / 2) * L7 ^ 2 =
        (41966809883945649 + 249058427295870306 * t + 692887994317015100 * t ^ 2 +
          1199767074334528576 * t ^ 3 + 1447714699748391340 * t ^ 4 +
          1291497304928203606 * t ^ 5 + 881784147368234069 * t ^ 6 +
          470569233124375032 * t ^ 7 + 198722170068735105 * t ^ 8 +
          66819778062650502 * t ^ 9 + 17912096237790522 * t ^ 10 +
          3816809726518080 * t ^ 11 + 642196379142368 * t ^ 12 + 84460981596832 * t ^ 13 +
          8566489309088 * t ^ 14 + 657742869504 * t ^ 15 + 36995332608 * t ^ 16 +
          1403467776 * t ^ 17 + 27518976 * t ^ 18) / (120 * j ^ 12 * (48 * w ^ 7) ^ 2) := by
      dsimp [T12, L7]; field_simp [hj0.ne', hw0.ne']; rw [hj_eq, hw_eq]; ring
    have hcert_pos : 0 < 1 - (T12 / 2) * L7 ^ 2 := by rw [hcert]; positivity
    have hmul : (zeta3Tail N / 2) * L7 ^ 2 ≤ (T12 / 2) * L7 ^ 2 := by
      have hT : zeta3Tail N ≤ T12 := by dsimp [T12, j]; linarith
      gcongr
    linarith
  · set U5 : ℝ := w + 1 / (2 * w) - 19 / (24 * w ^ 3) + 179 / (48 * w ^ 5)
    have hU_nonneg : 0 ≤ U5 := by
      have h19 : 19 / (24 * w ^ 3) ≤ 1 / (2 * w) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [mul_nonneg hw0.le (by positivity : 0 ≤ 96 * t ^ 2 + 480 * t + 562),
          show 1 * (24 * w ^ 3) - 19 * (2 * w) = w * (96 * t ^ 2 + 480 * t + 562) by
            rw [hw_eq]; ring]
      dsimp [U5]; linarith [show 0 ≤ 179 / (48 * w ^ 5) by positivity]
    refine inv_sqrt_lt_of_lt_sq hr hU_nonneg ?_
    have hlo := zeta3Tail_gt_trunc14 hN; dsimp at hlo
    set T14 : ℝ := 1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) - 1 / (12 * j ^ 6) +
      1 / (12 * j ^ 8) - 3 / (20 * j ^ 10) + 5 / (12 * j ^ 12) - 691 / (420 * j ^ 14)
    have hcert : (T14 / 2) * U5 ^ 2 - 1 =
        (9448002790425126 + 54096390292765056 * t + 144832292133171257 * t ^ 2 +
          240636211468245458 * t ^ 3 + 277658199614396880 * t ^ 4 +
          235879164644864302 * t ^ 5 + 152589957439676341 * t ^ 6 +
          76661656559513844 * t ^ 7 + 30225240510870470 * t ^ 8 +
          9381810344139908 * t ^ 9 + 2284747016544135 * t ^ 10 +
          431921144876218 * t ^ 11 + 62136600902098 * t ^ 12 + 6576333599808 * t ^ 13 +
          482960356704 * t ^ 14 + 21992697216 * t ^ 15 + 467929728 * t ^ 16) /
          (840 * j ^ 14 * (48 * w ^ 5) ^ 2) := by
      dsimp [T14, U5]; field_simp [hj0.ne', hw0.ne']; rw [hj_eq, hw_eq]; ring
    have hcert_pos : 0 < (T14 / 2) * U5 ^ 2 - 1 := by rw [hcert]; positivity
    have hmul : (T14 / 2) * U5 ^ 2 ≤ (zeta3Tail N / 2) * U5 ^ 2 := by
      have hT : T14 ≤ zeta3Tail N := by dsimp [T14, j]; linarith
      gcongr
    linarith

private lemma floor_twelve_mul_add_six_div_nineteen (N : ℕ) :
    ⌊(12 * (N : ℝ) + 6) / 19⌋ = ((12 * N + 6) / 19 : ℕ) := by
  set q : ℕ := (12 * N + 6) / 19; set r : ℕ := (12 * N + 6) % 19
  have hc : (12 * (N : ℝ) + 6) = 19 * (q : ℝ) + (r : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (12 * N + 6) 19).symm
  have hr_lt : (r : ℝ) < 19 := by exact_mod_cast Nat.mod_lt (12 * N + 6) (by decide)
  rw [show (12 * (N : ℝ) + 6) / 19 = (q : ℝ) + (r : ℝ) / 19 by rw [hc]; ring]
  exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith [show (0 : ℝ) ≤ (r : ℝ) / 19 by positivity],
    by push_cast; linarith⟩

/-- Unconditional determination of
$g(N) = [0;\, 2 N + 1,\, 4 N + 2,\, \lfloor (12 N + 6) / 19 \rfloor,\, \ldots]$ ($N \ge 2$). -/
theorem halfTailSqrt_continuedFraction_prefix {N : ℕ} (hN : 2 ≤ N) :
    let g := GenContFract.of (halfTailSqrt N)
    g.h = 0 ∧ g.partDens.get? 0 = some (2 * (N : ℝ) + 1) ∧
      g.partDens.get? 1 = some (4 * (N : ℝ) + 2) ∧
      g.partDens.get? 2 = some (⌊(12 * (N : ℝ) + 6) / 19⌋ : ℝ) := by
  intro g; obtain ⟨hlo7, hhi5⟩ := two_mul_invSqrtTwoTail_bounds_deg7 hN
  set w : ℝ := 2 * (N : ℝ) + 1; let t : ℝ := (N : ℝ) - 2
  have ht : 0 ≤ t := by dsimp [t]; linarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  have hw0 : (0 : ℝ) < w := by dsimp [w]; positivity
  have hw_eq : w = 5 + 2 * t := by dsimp [w, t]; ring
  set d1 : ℝ := 1 / halfTailSqrt N - w
  have hd1_eq : d1 = 2 * invSqrtTwoTail N - w := by dsimp [d1]; rw [inv_halfTailSqrt_eq_two_mul]
  set d1_lo : ℝ := 1 / (2 * w) - 19 / (24 * w ^ 3) + 179 / (48 * w ^ 5) - 31 / w ^ 7
  set d1_hi : ℝ := 1 / (2 * w) - 19 / (24 * w ^ 3) + 179 / (48 * w ^ 5)
  have hd1_gt : d1_lo < d1 := by rw [hd1_eq]; dsimp [d1_lo, w]; linarith
  have hd1_lt : d1 < d1_hi := by rw [hd1_eq]; dsimp [d1_hi, w]; linarith
  have hd1_lo_pos : 0 < d1_lo := by
    rw [show d1_lo = (354237 + 865580 * t + 877916 * t ^ 2 + 473920 * t ^ 3 + 143392 * t ^ 4 +
      23040 * t ^ 5 + 1536 * t ^ 6) / (48 * w ^ 7) by
        dsimp [d1_lo]; field_simp [hw0.ne']; rw [hw_eq]; ring]; positivity
  have hd1_pos : 0 < d1 := hd1_lo_pos.trans hd1_gt
  have h1_sub_hi_pos : 0 < 1 - 2 * w * d1_hi := by
    rw [show 1 - 2 * w * d1_hi = (771 + 760 * t + 152 * t ^ 2) / (24 * w ^ 4) by
      dsimp [d1_hi]; field_simp [hw0.ne']; rw [hw_eq]; ring]; positivity
  have h1_sub_pos : 0 < 1 - 2 * w * d1 := by
    linarith [mul_lt_mul_of_pos_left hd1_lt (by positivity : 0 < 2 * w)]
  have h1_sub_lo_pos : 0 < 1 - 2 * w * d1_lo := by
    linarith [mul_lt_mul_of_pos_left hd1_gt (by positivity : 0 < 2 * w)]
  have hd1_lt_one : d1 < 1 := by nlinarith [show (5 : ℝ) ≤ w by linarith]
  obtain ⟨hfl0, hp0, hps0⟩ := cf_step_partDens (x := halfTailSqrt N) (b := 0)
    (by simpa using halfTailSqrt_pos N) (by simpa using halfTailSqrt_lt_one N)
  rw [show 1 / (halfTailSqrt N - ((0 : ℤ) : ℝ)) = 1 / halfTailSqrt N by simp] at hp0 hps0
  have hb1_cast : ((2 * (N : ℤ) + 1 : ℤ) : ℝ) = w := by dsimp [w]; push_cast; ring
  obtain ⟨hfl1, hp1, hps1⟩ := cf_step_partDens (x := 1 / halfTailSqrt N) (b := 2 * (N : ℤ) + 1)
    (by rw [hb1_cast]; dsimp [d1] at hd1_pos; linarith)
    (by rw [hb1_cast]; dsimp [d1] at hd1_lt_one; linarith)
  rw [hb1_cast] at hp1 hps1
  have hx1_lt : 1 / d1 < 2 * w + 1 := by
    rw [div_lt_iff₀ hd1_pos]
    have hid : (2 * w + 1) * d1_lo - 1 = (146607 + 438328 * t + 519396 * t ^ 2 +
        324784 * t ^ 3 + 112992 * t ^ 4 + 20608 * t ^ 5 + 1536 * t ^ 6) / (48 * w ^ 7) := by
      dsimp [d1_lo]; field_simp [hw0.ne']; rw [hw_eq]; ring
    linarith [show 0 < (2 * w + 1) * d1_lo - 1 by rw [hid]; positivity,
      mul_lt_mul_of_pos_left hd1_gt (by positivity : 0 < 2 * w + 1)]
  have hb2_cast : ((4 * (N : ℤ) + 2 : ℤ) : ℝ) = 2 * w := by dsimp [w]; push_cast; ring
  obtain ⟨hfl2, hp2, _⟩ := cf_step_partDens (x := 1 / d1) (b := 4 * (N : ℤ) + 2)
    (by rw [hb2_cast]; exact (lt_div_iff₀ hd1_pos).mpr (by linarith))
    (by rw [hb2_cast]; exact hx1_lt)
  set x2 : ℝ := 1 / (1 / d1 - ((4 * (N : ℤ) + 2 : ℤ) : ℝ))
  have hx2_eq : x2 = d1 / (1 - 2 * w * d1) := by
    dsimp [x2]; rw [hb2_cast]; field_simp [hd1_pos.ne', h1_sub_pos.ne']
  have hx2_gt_lo : d1_lo / (1 - 2 * w * d1_lo) < x2 := by
    rw [hx2_eq, div_lt_div_iff₀ h1_sub_lo_pos h1_sub_pos]
    linarith [show d1_lo * (1 - 2 * w * d1) - d1 * (1 - 2 * w * d1_lo) = d1_lo - d1 by ring]
  have hx2_lt_hi : x2 < d1_hi / (1 - 2 * w * d1_hi) := by
    rw [hx2_eq, div_lt_div_iff₀ h1_sub_pos h1_sub_hi_pos]
    linarith [show d1_hi * (1 - 2 * w * d1) - d1 * (1 - 2 * w * d1_hi) = d1_hi - d1 by ring]
  have hx2_gt_frac : (12 * (N : ℝ) + 6) / 19 < x2 := by
    refine lt_trans ?_ hx2_gt_lo
    rw [show (12 * (N : ℝ) + 6) / 19 = 6 * w / 19 by dsimp [w]; ring,
      div_lt_div_iff₀ (by positivity) h1_sub_lo_pos]
    have hid : d1_lo * 19 - 6 * w * (1 - 2 * w * d1_lo) = (501603 + 1136900 * t +
        797780 * t ^ 2 + 228160 * t ^ 3 + 22816 * t ^ 4) / (48 * w ^ 7) := by
      dsimp [d1_lo]; field_simp [hw0.ne']; rw [hw_eq]; ring
    linarith [show 0 < d1_lo * 19 - 6 * w * (1 - 2 * w * d1_lo) by rw [hid]; positivity]
  have hden_pos : 0 < 76 * w ^ 3 - 358 * w := by
    rw [show 76 * w ^ 3 - 358 * w = 2 * w * (771 + 760 * t + 152 * t ^ 2) by rw [hw_eq]; ring]
    positivity
  have hrat_hi : d1_hi / (1 - 2 * w * d1_hi) =
      (24 * w ^ 4 - 38 * w ^ 2 + 179) / (76 * w ^ 3 - 358 * w) := by
    rw [div_eq_div_iff h1_sub_hi_pos.ne' hden_pos.ne']; dsimp [d1_hi]; field_simp [hw0.ne']; ring
  have hx2_lt_succ : x2 < (⌊(12 * (N : ℝ) + 6) / 19⌋ : ℝ) + 1 := by
    refine lt_of_lt_of_le hx2_lt_hi ?_
    rw [hrat_hi, floor_twelve_mul_add_six_div_nineteen]
    (rcases (by omega : N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 ∨ N = 9 ∨ 10 ≤ N)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hN10) <;>
      try (dsimp [w]; norm_num; done)
    let u : ℝ := (N : ℝ) - 10
    have hu : 0 ≤ u := by dsimp [u]; linarith [show (10 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN10]
    have hw21 : w = 21 + 2 * u := by dsimp [w, u]; ring
    have hstep_u : (24 * w ^ 4 - 38 * w ^ 2 + 179) / (76 * w ^ 3 - 358 * w) ≤
        (6 * w + 1) / 19 := by
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      have hid : (6 * w + 1) * (76 * w ^ 3 - 358 * w) - (24 * w ^ 4 - 38 * w ^ 2 + 179) * 19 =
          64051 + 80596 * u + 13448 * u ^ 2 + 608 * u ^ 3 := by rw [hw21]; ring
      linarith [show 0 ≤ 64051 + 80596 * u + 13448 * u ^ 2 + 608 * u ^ 3 by positivity]
    refine hstep_u.trans ?_
    set q : ℕ := (12 * N + 6) / 19; set r : ℕ := (12 * N + 6) % 19
    have hr18 : (r : ℝ) ≤ 18 := by
      exact_mod_cast (show r ≤ 18 by have := Nat.mod_lt (12 * N + 6) (by decide : 0 < 19); omega)
    have hc : (12 * (N : ℝ) + 6) = 19 * (q : ℝ) + (r : ℝ) := by
      exact_mod_cast (Nat.div_add_mod (12 * N + 6) 19).symm
    rw [show 6 * w + 1 = 19 * (q : ℝ) + (r : ℝ) + 1 by dsimp [w]; linarith, Int.cast_natCast]
    linarith
  have hfl3 : ⌊x2⌋ = ⌊(12 * (N : ℝ) + 6) / 19⌋ :=
    Int.floor_eq_iff.mpr ⟨(Int.floor_le _).trans hx2_gt_frac.le, hx2_lt_succ⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (GenContFract.of (halfTailSqrt N)).h = 0
    rw [GenContFract.of_h_eq_floor, hfl0]; norm_num
  · dsimp [g]; rw [hp0, hfl1]; push_cast; rfl
  · dsimp [g]; rw [hps0 0, hp1, hfl2]; push_cast; rfl
  · dsimp [g]; rw [show (2 : ℕ) = 1 + 1 by rfl, hps0 1, hps1 0, hp2, hfl3]

/-- Threshold sharpness of $N \ge 2$ for the third partial denominator of $g(N) = \sqrt{R_N / 2}$:
at $N = 1$, $\lfloor (12 \cdot 1 + 6) / 19 \rfloor = 0$, whereas every partial denominator of
`GenContFract.of` is at least $1$. -/
theorem halfTailSqrt_one_partDen_two_ne_formula :
    (GenContFract.of (halfTailSqrt 1)).partDens.get? 2 ≠
      some (⌊(12 * (1 : ℝ) + 6) / 19⌋ : ℝ) := by
  intro h; have hone := GenContFract.of_one_le_get?_partDen h
  rw [show ⌊(12 * (1 : ℝ) + 6) / 19⌋ = 0 from Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩]
    at hone; norm_num at hone

/-- Unconditional determination of the initial continued-fraction quotients of $g(N_k)$ at every
Pell index $N_k = (Q_{2k+1} - 1) / 2$ for $k \ge 1$ (including $k = 1$, where $N_1 = 3$). -/
theorem halfTailSqrt_pellIndex_partDens {k : ℕ} (hk : 1 ≤ k) :
    let g := GenContFract.of (halfTailSqrt (pellIndex k))
    g.h = 0 ∧ g.partDens.get? 0 = some (pellQ (2 * k + 1) : ℝ) ∧
      g.partDens.get? 1 = some (2 * (pellQ (2 * k + 1) : ℝ)) ∧
      g.partDens.get? 2 = some (⌊(12 * (pellIndex k : ℝ) + 6) / 19⌋ : ℝ) := by
  obtain ⟨hh, h0, h1, h2⟩ :=
    halfTailSqrt_continuedFraction_prefix (le_trans (by decide : 2 ≤ 3) (three_le_pellIndex hk))
  have hQ : 2 * (pellIndex k : ℝ) + 1 = (pellQ (2 * k + 1) : ℝ) := by
    exact_mod_cast two_mul_pellIndex_add_one k
  rw [hQ] at h0; rw [show 4 * (pellIndex k : ℝ) + 2 = 2 * (pellQ (2 * k + 1) : ℝ) by linarith] at h1
  exact ⟨hh, h0, h1, h2⟩

/-- Exact evaluation at $k = 0$ ($N_0 = 0$): the partial denominator at index $1$ of $g(N_0)$
equals $3$. -/
theorem halfTailSqrt_pellIndex_zero_partDen_one :
    (GenContFract.of (halfTailSqrt (pellIndex 0))).partDens.get? 1 = some 3 := by
  rw [pellIndex_zero]
  have h01 := zeta3Tail_succ 0; have h12 := zeta3Tail_succ 1; have h23 := zeta3Tail_succ 2
  obtain ⟨h3_lo, h3_hi⟩ := zeta3Tail_enclosure_tight (N := 3) (by decide)
  rw [emAntidiff_def] at h3_lo h3_hi
  have hR0_lo : (1201 : ℝ) / 1000 < zeta3Tail 0 := by
    rw [zeta3Tail_zero] at h01 ⊢; norm_num at h01 h12 h23 h3_lo ⊢; linarith
  have hR0_hi : zeta3Tail 0 < (1203 : ℝ) / 1000 := by
    rw [zeta3Tail_zero] at h01 ⊢; norm_num at h01 h12 h23 h3_hi ⊢; linarith
  have hr : 0 < zeta3Tail 0 / 2 := half_pos (zeta3Tail_pos 0)
  have hg_lo : (32 : ℝ) / 25 < 1 / halfTailSqrt 0 := by
    rw [halfTailSqrt_def]; refine lt_inv_sqrt_of_sq_lt hr ?_; nlinarith
  have hg_hi : 1 / halfTailSqrt 0 < (13 : ℝ) / 10 := by
    rw [halfTailSqrt_def]; refine inv_sqrt_lt_of_lt_sq hr (by norm_num) ?_; nlinarith
  obtain ⟨_, _, hps0⟩ := cf_step_partDens (x := halfTailSqrt 0) (b := 0)
    (by simpa using halfTailSqrt_pos 0) (by simpa using halfTailSqrt_lt_one 0)
  obtain ⟨_, hp1, _⟩ := cf_step_partDens (x := 1 / halfTailSqrt 0) (b := 1)
    (by push_cast; linarith) (by push_cast; linarith)
  rw [show 1 / (halfTailSqrt 0 - ((0 : ℤ) : ℝ)) = 1 / halfTailSqrt 0 by simp] at hps0
  rw [hps0 0, hp1]
  have hd_pos : 0 < 1 / halfTailSqrt 0 - ((1 : ℤ) : ℝ) := by push_cast; linarith
  rw [show ⌊1 / (1 / halfTailSqrt 0 - ((1 : ℤ) : ℝ))⌋ = 3 from Int.floor_eq_iff.mpr
    ⟨le_of_lt ((lt_div_iff₀ hd_pos).mpr (by push_cast; linarith)),
      (div_lt_iff₀ hd_pos).mpr (by push_cast; linarith)⟩]; norm_num
/-- Threshold sharpness of $k \ge 1$ in `halfTailSqrt_pellIndex_partDens`: at $k = 0$ ($N_0 = 0$,
$Q_1 = 1$), the partial denominator at index $1$ of $g(N_0)$ equals $3 \neq 2 Q_1 = 2$. -/
theorem halfTailSqrt_pellIndex_zero_partDen_one_ne :
    (GenContFract.of (halfTailSqrt (pellIndex 0))).partDens.get? 1 ≠
      some (2 * (pellQ 1 : ℝ)) := by
  rw [halfTailSqrt_pellIndex_zero_partDen_one, pellQ_one]; norm_num

/-- Predicate stating that the $m$-th partial denominator of $g(N) = \sqrt{R_N / 2}$ is eventually
given by a family of $p$ rational polynomials on the residue classes of $N$ modulo $p \ge 1$. -/
def IsEventuallyQuasiPolynomialPartDen (m p : ℕ) : Prop :=
  ∃ (hp : 1 ≤ p) (N₀ : ℕ) (P : Fin p → Polynomial ℚ),
    ∀ N : ℕ, N₀ ≤ N →
      (GenContFract.of (halfTailSqrt N)).partDens.get? m =
        some (((P ⟨N % p, Nat.mod_lt N hp⟩).eval (N : ℚ) : ℚ) : ℝ)
/-- Definitional unfolding of `IsEventuallyQuasiPolynomialPartDen`. -/
theorem isEventuallyQuasiPolynomialPartDen_def (m p : ℕ) :
    IsEventuallyQuasiPolynomialPartDen m p ↔
      ∃ (hp : 1 ≤ p) (N₀ : ℕ) (P : Fin p → Polynomial ℚ),
        ∀ N : ℕ, N₀ ≤ N →
          (GenContFract.of (halfTailSqrt N)).partDens.get? m =
            some (((P ⟨N % p, Nat.mod_lt N hp⟩).eval (N : ℚ) : ℚ) : ℝ) := by rfl

/-- All-depths conjecture asserting that every partial denominator of $g(N) = \sqrt{R_N / 2}$ is
eventually quasi-polynomial in $N$. -/
def HalfTailQuasiPolynomialConjecture : Prop :=
  ∀ m : ℕ, ∃ p : ℕ, IsEventuallyQuasiPolynomialPartDen m p
/-- Definitional unfolding of `HalfTailQuasiPolynomialConjecture`. -/
theorem halfTailQuasiPolynomialConjecture_def :
    HalfTailQuasiPolynomialConjecture ↔
      ∀ m : ℕ, ∃ p : ℕ, IsEventuallyQuasiPolynomialPartDen m p := by rfl

/-- Unconditional proof of `IsEventuallyQuasiPolynomialPartDen` at depth $m = 0$ ($p = 1$). -/
theorem isEventuallyQuasiPolynomialPartDen_zero : IsEventuallyQuasiPolynomialPartDen 0 1 := by
  refine ⟨by decide, 2, fun _ ↦ Polynomial.C 2 * Polynomial.X + Polynomial.C 1, fun N hN ↦ ?_⟩
  rw [(halfTailSqrt_continuedFraction_prefix hN).2.1]
  congr 1; simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
/-- Unconditional proof of `IsEventuallyQuasiPolynomialPartDen` at depth $m = 1$ ($p = 1$). -/
theorem isEventuallyQuasiPolynomialPartDen_one : IsEventuallyQuasiPolynomialPartDen 1 1 := by
  refine ⟨by decide, 2, fun _ ↦ Polynomial.C 4 * Polynomial.X + Polynomial.C 2, fun N hN ↦ ?_⟩
  rw [(halfTailSqrt_continuedFraction_prefix hN).2.2.1]
  congr 1; simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
/-- Unconditional proof of `IsEventuallyQuasiPolynomialPartDen` at depth $m = 2$ ($p = 19$) via
$P_r(X) = \frac{12}{19} X + \bigl(\lfloor (12 r + 6) / 19 \rfloor - \frac{12 r}{19}\bigr) \in
\mathbb{Q}[X]$. -/
theorem isEventuallyQuasiPolynomialPartDen_two : IsEventuallyQuasiPolynomialPartDen 2 19 := by
  refine ⟨by decide, 2,
    fun r ↦ Polynomial.C ((12 : ℚ) / 19) * Polynomial.X +
      Polynomial.C ((((12 * r.1 + 6) / 19 : ℕ) : ℚ) - (12 * (r.1 : ℚ)) / 19), fun N hN ↦ ?_⟩
  rw [(halfTailSqrt_continuedFraction_prefix hN).2.2.2, floor_twelve_mul_add_six_div_nineteen]
  congr 1
  set q : ℕ := N / 19; set r : ℕ := N % 19
  have hdiv : (12 * N + 6) / 19 = 12 * q + (12 * r + 6) / 19 := by
    have := Nat.div_add_mod N 19; omega
  have hN_rat : (N : ℚ) = 19 * (q : ℚ) + (r : ℚ) := by exact_mod_cast (Nat.div_add_mod N 19).symm
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  change ((12 * N + 6) / 19 : ℕ) =
    (((12 : ℚ) / 19 * (N : ℚ) + ((((12 * r + 6) / 19 : ℕ) : ℚ) - 12 * (r : ℚ) / 19) : ℚ) : ℝ)
  rw [hdiv, show (12 : ℚ) / 19 * (N : ℚ) + ((((12 * r + 6) / 19 : ℕ) : ℚ) - 12 * (r : ℚ) / 19) =
    12 * (q : ℚ) + (((12 * r + 6) / 19 : ℕ) : ℚ) by rw [hN_rat]; ring]
  push_cast; ring

/-! ### Part 3: Silver ratio $Y = 1 + \sqrt{2}$, algebraic ring $\mathcal{R}$, and Gosper state -/

/-- The silver ratio $Y = 1 + \sqrt{2}$, equal to the periodic continued-fraction tail of
$\sqrt{2} = [1;\, 2, 2, 2, \ldots]$. -/
noncomputable def pellSilverRatio : ℝ := 1 + Real.sqrt 2
/-- Definitional unfolding of `pellSilverRatio`. -/
theorem pellSilverRatio_def : pellSilverRatio = 1 + Real.sqrt 2 := by rfl
/-- Strict positivity of `pellSilverRatio`. -/
theorem pellSilverRatio_pos : 0 < pellSilverRatio := by
  rw [pellSilverRatio_def]; linarith [Real.sqrt_pos.mpr zero_lt_two]

private lemma one_lt_sqrt_two_and_lt_two : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 :=
  ⟨by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two,
    by rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
       exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)⟩

/-- Quadratic defining equation $Y^2 = 2 Y + 1$ of `pellSilverRatio`. -/
theorem pellSilverRatio_sq_eq : pellSilverRatio ^ 2 = 2 * pellSilverRatio + 1 := by
  rw [pellSilverRatio_def]; linear_combination Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)
/-- Fixed-point continued-fraction equation $Y = 2 + 1 / Y$ of `pellSilverRatio`. -/
theorem pellSilverRatio_eq_two_add_inv : pellSilverRatio = 2 + 1 / pellSilverRatio := by
  field_simp [pellSilverRatio_pos.ne']; linarith [pellSilverRatio_sq_eq]
/-- Continued-fraction decomposition $\sqrt{2} = 1 + 1 / Y$ in terms of `pellSilverRatio`. -/
theorem sqrt_two_eq_one_add_inv_pellSilverRatio : Real.sqrt 2 = 1 + 1 / pellSilverRatio := by
  linarith [pellSilverRatio_def, pellSilverRatio_eq_two_add_inv]

/-- The head integer part of the simple continued fraction of `pellSilverRatio` equals $2$. -/
theorem pellSilverRatio_cf_h : (GenContFract.of pellSilverRatio).h = 2 := by
  obtain ⟨h1, h2⟩ := one_lt_sqrt_two_and_lt_two
  rw [GenContFract.of_h_eq_floor, show ⌊pellSilverRatio⌋ = 2 from Int.floor_eq_iff.mpr
    ⟨by rw [pellSilverRatio_def]; push_cast; linarith,
      by rw [pellSilverRatio_def]; push_cast; linarith⟩]; norm_num
/-- Every partial denominator of `pellSilverRatio` equals $2$. -/
theorem pellSilverRatio_partDens (n : ℕ) :
    (GenContFract.of pellSilverRatio).partDens.get? n = some 2 := by
  obtain ⟨h1, h2⟩ := one_lt_sqrt_two_and_lt_two
  obtain ⟨hfl, hp0, hps⟩ := cf_step_partDens (x := pellSilverRatio) (b := 2)
    (by rw [pellSilverRatio_def]; push_cast; linarith)
    (by rw [pellSilverRatio_def]; push_cast; linarith)
  have hself : 1 / (pellSilverRatio - ((2 : ℤ) : ℝ)) = pellSilverRatio := by
    rw [show pellSilverRatio - ((2 : ℤ) : ℝ) = 1 / pellSilverRatio by
      push_cast; linarith [pellSilverRatio_eq_two_add_inv], one_div_one_div]
  rw [hself] at hp0 hps; rw [hfl] at hp0
  induction n with
  | zero => simpa using hp0
  | succ m ih => rw [hps m, ih]

/-- The head integer part of the simple continued fraction of $\sqrt{2}$ equals $1$. -/
theorem sqrt_two_cf_h : (GenContFract.of (Real.sqrt 2)).h = 1 := by
  obtain ⟨h1, h2⟩ := one_lt_sqrt_two_and_lt_two
  rw [GenContFract.of_h_eq_floor, show ⌊Real.sqrt 2⌋ = 1 from Int.floor_eq_iff.mpr
    ⟨by push_cast; linarith, by push_cast; linarith⟩]; norm_num
/-- Every partial denominator of $\sqrt{2} = [1;\, 2, 2, 2, \ldots]$ equals $2$. -/
theorem sqrt_two_partDens (n : ℕ) :
    (GenContFract.of (Real.sqrt 2)).partDens.get? n = some 2 := by
  obtain ⟨h1, h2⟩ := one_lt_sqrt_two_and_lt_two
  obtain ⟨_, hp0, hps⟩ := cf_step_partDens (x := Real.sqrt 2) (b := 1)
    (by push_cast; exact h1) (by push_cast; linarith)
  have htail : 1 / (Real.sqrt 2 - ((1 : ℤ) : ℝ)) = pellSilverRatio := by
    rw [show Real.sqrt 2 - ((1 : ℤ) : ℝ) = 1 / pellSilverRatio by
      push_cast; linarith [sqrt_two_eq_one_add_inv_pellSilverRatio], one_div_one_div]
  rw [htail] at hp0 hps
  cases n with
  | zero =>
    have h := pellSilverRatio_cf_h; rw [GenContFract.of_h_eq_floor] at h
    rw [hp0, show ⌊pellSilverRatio⌋ = 2 by exact_mod_cast h]; norm_num
  | succ m => rw [hps m]; exact pellSilverRatio_partDens m

private lemma pellM_succ_eq (k : ℕ) : pellM (k + 1) = 3 * pellM k + 2 * pellQ (2 * k + 1) := by
  rw [pellM_def, pellM_def, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
    pellP_add_two (2 * k + 1), show 2 * k + 1 + 1 = (2 * k) + 2 by omega,
    pellP_add_two (2 * k), pellQ_succ (2 * k)]; omega
private lemma pellQ_odd_succ_eq (k : ℕ) :
    pellQ (2 * (k + 1) + 1) = 4 * pellM k + 3 * pellQ (2 * k + 1) := by
  rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, pellQ_succ (2 * k + 2),
    show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega, ← pellM_def (k + 1), pellM_succ_eq k,
    pellP_add_two (2 * k), pellQ_succ (2 * k), ← pellM_def k]; omega
private lemma pellM_le_pellQ_odd (k : ℕ) : pellM k ≤ pellQ (2 * k + 1) := by
  rw [pellM_def, pellQ_succ (2 * k)]; omega

private lemma sqrt_two_sub_pell_ratio_eq (k : ℕ) :
    Real.sqrt 2 - (pellQ (2 * k + 1) : ℝ) / (pellM k : ℝ) =
      1 / ((pellM k : ℝ) * ((pellQ (2 * k + 1) : ℝ) + (pellM k : ℝ) * Real.sqrt 2)) := by
  have hM0 : (0 : ℝ) < (pellM k : ℝ) := by exact_mod_cast pellM_pos k
  have hQ0 : (0 : ℝ) < (pellQ (2 * k + 1) : ℝ) := by exact_mod_cast pellQ_pos _
  have hsum_pos : 0 < (pellQ (2 * k + 1) : ℝ) + (pellM k : ℝ) * Real.sqrt 2 := by positivity
  have hQ_sq : (pellQ (2 * k + 1) : ℝ) ^ 2 = 2 * (pellM k : ℝ) ^ 2 - 1 := by
    exact_mod_cast pellQ_odd_sq_eq_two_mul_pellM_sq_sub_one k
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  field_simp [hM0.ne', hsum_pos.ne']; nlinarith

private lemma sqrt_two_sub_pell_ratio_le (k : ℕ) :
    Real.sqrt 2 - (pellQ (2 * k + 1) : ℝ) / (pellM k : ℝ) ≤ 1 / (2 * (pellM k : ℝ) ^ 2) := by
  rw [sqrt_two_sub_pell_ratio_eq]
  have hM0 : (0 : ℝ) < (pellM k : ℝ) := by exact_mod_cast pellM_pos k
  have hMQ : (pellM k : ℝ) ≤ (pellQ (2 * k + 1) : ℝ) := by exact_mod_cast pellM_le_pellQ_odd k
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := one_lt_sqrt_two_and_lt_two.1.le
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

private lemma tendsto_pellQ_div_pellM :
    Filter.Tendsto (fun k : ℕ ↦ (pellQ (2 * k + 1) : ℝ) / (pellM k : ℝ))
      Filter.atTop (𝓝 (Real.sqrt 2)) := by
  have hinv : Filter.Tendsto (fun k : ℕ ↦ 1 / (2 * (pellM k : ℝ) ^ 2)) Filter.atTop (𝓝 0) := by
    have hM := tendsto_inv_atTop_zero.comp tendsto_pellM_atTop
    have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * ((pellM k : ℝ)⁻¹ ^ 2))
        Filter.atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hM.pow 2)
    exact h0.congr fun _ ↦ by rw [inv_pow]; ring
  have hlo : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt 2 - 1 / (2 * (pellM k : ℝ) ^ 2))
      Filter.atTop (𝓝 (Real.sqrt 2)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := Real.sqrt 2)).sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun k ↦ by linarith [sqrt_two_sub_pell_ratio_le k]) (fun k ↦ ?_)
  have hM0 : (0 : ℝ) < (pellM k : ℝ) := by exact_mod_cast pellM_pos k
  have hQ0 : (0 : ℝ) < (pellQ (2 * k + 1) : ℝ) := by exact_mod_cast pellQ_pos _
  have hpos : 0 < 1 / ((pellM k : ℝ) *
      ((pellQ (2 * k + 1) : ℝ) + (pellM k : ℝ) * Real.sqrt 2)) := by positivity
  linarith [sqrt_two_sub_pell_ratio_eq k]

/-- Per-step asymptotic growth rate $M_{k+1} / M_k \to (1 + \sqrt{2})^2$ as $k \to \infty$. -/
theorem tendsto_pellM_succ_div_pellM :
    Filter.Tendsto (fun k : ℕ ↦ (pellM (k + 1) : ℝ) / (pellM k : ℝ))
      Filter.atTop (𝓝 (pellSilverRatio ^ 2)) := by
  rw [show pellSilverRatio ^ 2 = 3 + 2 * Real.sqrt 2 by
    rw [pellSilverRatio_sq_eq, pellSilverRatio_def]; ring]
  refine (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_pellQ_div_pellM)).congr fun k ↦ ?_
  have hM0 : (pellM k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pellM_pos k)).ne'
  rw [show (pellM (k + 1) : ℝ) = 3 * (pellM k : ℝ) + 2 * (pellQ (2 * k + 1) : ℝ) by
    exact_mod_cast pellM_succ_eq k]; field_simp [hM0]

/-- Per-step asymptotic growth rate $N_{k+1} / N_k \to (1 + \sqrt{2})^2$ as $k \to \infty$. -/
theorem tendsto_pellIndex_succ_div_pellIndex :
    Filter.Tendsto (fun k : ℕ ↦ (pellIndex (k + 1) : ℝ) / (pellIndex k : ℝ))
      Filter.atTop (𝓝 (pellSilverRatio ^ 2)) := by
  have hY2 : pellSilverRatio ^ 2 = (4 * (Real.sqrt 2)⁻¹ + 3 - 0) / (1 - 0) := by
    rw [pellSilverRatio_sq_eq, pellSilverRatio_def]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    field_simp [hs2]; linarith
  rw [hY2]
  have hQ_atTop : Filter.Tendsto (fun k : ℕ ↦ (pellQ (2 * k + 1) : ℝ))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ by exact_mod_cast pellM_le_pellQ_odd k) tendsto_pellM_atTop
  have hinvQ : Filter.Tendsto (fun k : ℕ ↦ 1 / (pellQ (2 * k + 1) : ℝ)) Filter.atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hQ_atTop).congr fun _ ↦ (one_div _).symm
  have hMQ : Filter.Tendsto (fun k : ℕ ↦ (pellM k : ℝ) / (pellQ (2 * k + 1) : ℝ))
      Filter.atTop (𝓝 (Real.sqrt 2)⁻¹) :=
    (tendsto_pellQ_div_pellM.inv₀ (Real.sqrt_pos.mpr zero_lt_two).ne').congr fun _ ↦ inv_div _ _
  have hlim : Filter.Tendsto
      (fun k : ℕ ↦ (4 * ((pellM k : ℝ) / (pellQ (2 * k + 1) : ℝ)) + 3 -
        1 / (pellQ (2 * k + 1) : ℝ)) / (1 - 1 / (pellQ (2 * k + 1) : ℝ)))
      Filter.atTop (𝓝 ((4 * (Real.sqrt 2)⁻¹ + 3 - 0) / (1 - 0))) :=
    (((tendsto_const_nhds.mul hMQ).add tendsto_const_nhds).sub hinvQ).div
      (tendsto_const_nhds.sub hinvQ) (by norm_num)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hQ0 : (pellQ (2 * k + 1) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pellQ_pos _)).ne'
  have hN0 : (pellIndex k : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) (three_le_pellIndex hk))).ne'
  have hN_eq : 2 * (pellIndex k : ℝ) = (pellQ (2 * k + 1) : ℝ) - 1 := by
    linarith [show 2 * (pellIndex k : ℝ) + 1 = (pellQ (2 * k + 1) : ℝ) by
      exact_mod_cast two_mul_pellIndex_add_one k]
  have hQ_sub : (pellQ (2 * k + 1) : ℝ) - 1 ≠ 0 := by
    rw [← hN_eq]; exact mul_ne_zero two_ne_zero hN0
  have hN1_eq : 2 * (pellIndex (k + 1) : ℝ) =
      4 * (pellM k : ℝ) + 3 * (pellQ (2 * k + 1) : ℝ) - 1 := by
    have h1 : 2 * (pellIndex (k + 1) : ℝ) + 1 = (pellQ (2 * (k + 1) + 1) : ℝ) := by
      exact_mod_cast two_mul_pellIndex_add_one (k + 1)
    have h2 : (pellQ (2 * (k + 1) + 1) : ℝ) =
        4 * (pellM k : ℝ) + 3 * (pellQ (2 * k + 1) : ℝ) := by exact_mod_cast pellQ_odd_succ_eq k
    linarith
  rw [show (pellIndex (k + 1) : ℝ) / (pellIndex k : ℝ) =
    (2 * (pellIndex (k + 1) : ℝ)) / (2 * (pellIndex k : ℝ)) by
      rw [mul_div_mul_left _ _ two_ne_zero], hN1_eq, hN_eq]
  field_simp [hQ0, hQ_sub]

/-- Defining ideal $(Q^2 - 2 M^2 + 1,\, Y^2 - 2 Y - 1)$ inside $\mathbb{Z}[M, Q, Y]$ (with
variables indexed as $0 \mapsto M$, $1 \mapsto Q$, $2 \mapsto Y$). -/
noncomputable def gosperIdeal : Ideal (MvPolynomial (Fin 3) ℤ) :=
  Ideal.span {MvPolynomial.X 1 ^ 2 - 2 * MvPolynomial.X 0 ^ 2 + 1,
    MvPolynomial.X 2 ^ 2 - 2 * MvPolynomial.X 2 - 1}
/-- Definitional unfolding of `gosperIdeal`. -/
theorem gosperIdeal_def : gosperIdeal = Ideal.span
    {MvPolynomial.X 1 ^ 2 - 2 * MvPolynomial.X 0 ^ 2 + 1,
      MvPolynomial.X 2 ^ 2 - 2 * MvPolynomial.X 2 - 1} := by rfl

/-- The commutative quotient ring
$\mathcal{R} = \mathbb{Z}[M, Q, Y] / (Q^2 - 2 M^2 + 1,\, Y^2 - 2 Y - 1)$. -/
abbrev GosperRing : Type := MvPolynomial (Fin 3) ℤ ⧸ gosperIdeal

/-- Generator $M \in \mathcal{R}$ corresponding to the odd-index Pell parameter $M_k$. -/
noncomputable def gosperM : GosperRing := Ideal.Quotient.mk gosperIdeal (MvPolynomial.X 0)
/-- Definitional unfolding of `gosperM`. -/
theorem gosperM_def : gosperM = Ideal.Quotient.mk gosperIdeal (MvPolynomial.X 0) := by rfl
/-- Generator $Q \in \mathcal{R}$ corresponding to the companion Pell parameter $Q_{2k+1}$. -/
noncomputable def gosperQ : GosperRing := Ideal.Quotient.mk gosperIdeal (MvPolynomial.X 1)
/-- Definitional unfolding of `gosperQ`. -/
theorem gosperQ_def : gosperQ = Ideal.Quotient.mk gosperIdeal (MvPolynomial.X 1) := by rfl
/-- Generator $Y \in \mathcal{R}$ corresponding to the silver ratio $1 + \sqrt{2}$. -/
noncomputable def gosperY : GosperRing := Ideal.Quotient.mk gosperIdeal (MvPolynomial.X 2)
/-- Definitional unfolding of `gosperY`. -/
theorem gosperY_def : gosperY = Ideal.Quotient.mk gosperIdeal (MvPolynomial.X 2) := by rfl

/-- Defining Pell relation $Q^2 = 2 M^2 - 1$ inside `GosperRing`. -/
theorem gosperQ_sq_eq : gosperQ ^ 2 = 2 * gosperM ^ 2 - 1 := by
  apply sub_eq_zero.mp
  rw [show gosperQ ^ 2 - (2 * gosperM ^ 2 - 1) =
    Ideal.Quotient.mk gosperIdeal (MvPolynomial.X 1 ^ 2 - 2 * MvPolynomial.X 0 ^ 2 + 1) by
      rw [gosperQ_def, gosperM_def, map_add, map_sub, map_mul, map_pow, map_pow, map_one, map_ofNat]
      ring, Ideal.Quotient.eq_zero_iff_mem, gosperIdeal_def]
  exact Ideal.subset_span (by simp)

/-- Defining silver-ratio relation $Y^2 = 2 Y + 1$ inside `GosperRing`. -/
theorem gosperY_sq_eq : gosperY ^ 2 = 2 * gosperY + 1 := by
  apply sub_eq_zero.mp
  rw [show gosperY ^ 2 - (2 * gosperY + 1) =
    Ideal.Quotient.mk gosperIdeal (MvPolynomial.X 2 ^ 2 - 2 * MvPolynomial.X 2 - 1) by
      rw [gosperY_def, map_sub, map_sub, map_mul, map_pow, map_one, map_ofNat]; ring,
    Ideal.Quotient.eq_zero_iff_mem, gosperIdeal_def]
  exact Ideal.subset_span (by simp)

private noncomputable def gosperPolyEvalHom (k : ℕ) : MvPolynomial (Fin 3) ℤ →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ)
    ![(pellM k : ℝ), (pellQ (2 * k + 1) : ℝ), pellSilverRatio]

private lemma gosperIdeal_le_ker_polyEvalHom (k : ℕ) :
    gosperIdeal ≤ RingHom.ker (gosperPolyEvalHom k) := by
  rw [gosperIdeal_def, Ideal.span_le]; intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rw [SetLike.mem_coe, RingHom.mem_ker]
  rcases hp with rfl | rfl
  · simp only [gosperPolyEvalHom, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [show (pellQ (2 * k + 1) : ℝ) ^ 2 - 2 * (pellM k : ℝ) ^ 2 = -1 by
      exact_mod_cast pellQ_odd_sq_sub_two_mul_pellM_sq k]
  · simp only [gosperPolyEvalHom, map_sub, map_mul, map_pow, map_one, map_ofNat,
      MvPolynomial.eval₂Hom_X']
    change pellSilverRatio ^ 2 - 2 * pellSilverRatio - 1 = 0; linarith [pellSilverRatio_sq_eq]

/-- Ring homomorphism $\mathcal{R} \to \mathbb{R}$ specializing $(M, Q, Y)$ to
$(M_k, Q_{2k+1}, 1 + \sqrt{2})$ at Pell index $k$. -/
noncomputable def gosperEvalHom (k : ℕ) : GosperRing →+* ℝ :=
  Ideal.Quotient.lift gosperIdeal (gosperPolyEvalHom k)
    (fun _ ha ↦ gosperIdeal_le_ker_polyEvalHom k ha)

@[simp, grind =] theorem gosperEvalHom_gosperM (k : ℕ) : gosperEvalHom k gosperM = (pellM k : ℝ) :=
  by simp [gosperEvalHom, gosperM_def, gosperPolyEvalHom]
@[simp, grind =] theorem gosperEvalHom_gosperQ (k : ℕ) :
    gosperEvalHom k gosperQ = (pellQ (2 * k + 1) : ℝ) := by
  simp [gosperEvalHom, gosperQ_def, gosperPolyEvalHom]
@[simp, grind =] theorem gosperEvalHom_gosperY (k : ℕ) :
    gosperEvalHom k gosperY = pellSilverRatio := by
  simp [gosperEvalHom, gosperY_def, gosperPolyEvalHom]

/-- Non-degeneracy of `GosperRing`, certified by `gosperEvalHom 0 : GosperRing →+* ℝ`. -/
theorem nontrivial_gosperRing : Nontrivial GosperRing :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℝ) (by simpa using congrArg (gosperEvalHom 0) h)⟩⟩
/-- Non-triviality instance on `GosperRing`. -/
instance instNontrivialGosperRing : Nontrivial GosperRing := nontrivial_gosperRing

/-- Intermediate Gosper tensor $(0, 1, 0, 0;\, 0, 0, 1, 0)$ after ingesting $0$ from $x$. -/
theorem gosperInit_ingestX_zero {R : Type*} [CommRing R] :
    (gosperInit : GosperTensor R).ingestX 0 = ⟨0, 1, 0, 0, 0, 0, 1, 0⟩ := by ext <;> simp

/-- Intermediate Gosper tensor $(1, 0, 0, 0;\, 0, 0, 1, 1)$ after ingesting $0$ from $x$ and $1$
from $y$. -/
theorem gosperInit_ingestX_zero_ingestY_one {R : Type*} [CommRing R] :
    ((gosperInit : GosperTensor R).ingestX 0).ingestY 1 = ⟨1, 0, 0, 0, 0, 0, 1, 1⟩ := by
  ext <;> simp

/-- Three-step Gosper tensor obtained from `gosperInit` by ingesting $0$ from $x$, $1$ from $y$,
and $Q$ from $x$. -/
def gosperState {R : Type*} [CommRing R] (Q : R) : GosperTensor R :=
  (((gosperInit : GosperTensor R).ingestX 0).ingestY 1).ingestX Q
/-- Definitional unfolding of `gosperState`. -/
theorem gosperState_def {R : Type*} [CommRing R] (Q : R) :
    gosperState Q = (((gosperInit : GosperTensor R).ingestX 0).ingestY 1).ingestX Q := by rfl

/-- Explicit component tuple $(Q, 0, 1, 0;\, 1, 1, 0, 0)$ of `gosperState Q`. -/
theorem gosperState_eq_mk {R : Type*} [CommRing R] (Q : R) :
    gosperState Q = ⟨Q, 0, 1, 0, 1, 1, 0, 0⟩ := by ext <;> simp [gosperState_def]

@[simp, grind =]
theorem map_gosperState {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (Q : R) :
    (gosperState Q).map φ = gosperState (φ Q) := by simp [gosperState_def]

/-- Factored numerator $Y (Q x_r + 1)$ of `gosperState Q` at $(x_r, Y)$. -/
theorem gosperState_num {R : Type*} [CommRing R] (Q xr Y : R) :
    (gosperState Q).num xr Y = Y * (Q * xr + 1) := by
  rw [gosperState_eq_mk, GosperTensor.num_def]; ring

/-- Factored denominator $x_r (Y + 1)$ of `gosperState Q` at $(x_r, Y)$. -/
theorem gosperState_den {R : Type*} [CommRing R] (Q xr Y : R) :
    (gosperState Q).den xr Y = xr * (Y + 1) := by
  rw [gosperState_eq_mk, GosperTensor.den_def]; ring

/-- Non-vanishing of `(gosperState Q).den xr Y` over a field when $x_r \neq 0$ and $Y + 1 \neq 0$.
-/
theorem gosperState_den_ne_zero {K : Type*} [Field K] (Q : K) {xr Y : K} (hxr : xr ≠ 0)
    (hY1 : Y + 1 ≠ 0) : (gosperState Q).den xr Y ≠ 0 := by
  rw [gosperState_den]; exact mul_ne_zero hxr hY1

/-- Closed-form evaluation `(gosperState Q).eval xr Y = (Y * (Q * xr + 1)) / (xr * (Y + 1))` over
any field. -/
theorem gosperState_eval {K : Type*} [Field K] (Q xr Y : K) :
    (gosperState Q).eval xr Y = (Y * (Q * xr + 1)) / (xr * (Y + 1)) := by
  rw [GosperTensor.eval_def, gosperState_num, gosperState_den]

/-- Exact reciprocal-product identity for `gosperState Q` over a field under explicit non-vanishing
guards on $x_r$, $Y$, and $Q + 1 / x_r$. -/
theorem gosperState_eval_eq_inv_mul {K : Type*} [Field K] {Q xr Y : K} (hxr : xr ≠ 0)
    (hY : Y ≠ 0) (hQ : Q + 1 / xr ≠ 0) :
    (gosperState Q).eval xr Y = 1 / ((1 / (Q + 1 / xr)) * (1 + 1 / Y)) := by
  rw [gosperState_def, GosperTensor.ingestX_eval _ Q hxr Y,
    GosperTensor.ingestY_eval _ 1 (Q + 1 / xr) hY,
    GosperTensor.ingestX_eval _ 0 hQ (1 + 1 / Y), zero_add, gosperInit_eval]

/-- The exact continued-fraction tail $x_r = 1 / (1 / g(N_k) - Q_{2k+1})$ of $g(N_k)$ remaining
after its head $0$ and first partial denominator $Q_{2k+1}$. -/
noncomputable def halfTailRem (k : ℕ) : ℝ :=
  1 / (1 / halfTailSqrt (pellIndex k) - (pellQ (2 * k + 1) : ℝ))
/-- Definitional unfolding of `halfTailRem`. -/
theorem halfTailRem_def (k : ℕ) :
    halfTailRem k = 1 / (1 / halfTailSqrt (pellIndex k) - (pellQ (2 * k + 1) : ℝ)) := by rfl

/-- For every $k \ge 1$, the head integer part of `halfTailRem k` equals $2 Q_{2k+1}$. -/
theorem halfTailRem_cf_h {k : ℕ} (hk : 1 ≤ k) :
    (GenContFract.of (halfTailRem k)).h = 2 * (pellQ (2 * k + 1) : ℤ) := by
  have hQ : 2 * (pellIndex k : ℝ) + 1 = (pellQ (2 * k + 1) : ℝ) := by
    exact_mod_cast two_mul_pellIndex_add_one k
  have h2Q : (4 * (pellIndex k : ℤ) + 2 : ℤ) = 2 * (pellQ (2 * k + 1) : ℤ) := by
    have : 2 * (pellIndex k : ℤ) + 1 = (pellQ (2 * k + 1) : ℤ) := by
      exact_mod_cast two_mul_pellIndex_add_one k
    omega
  rw [GenContFract.of_h_eq_floor, halfTailRem_def, ← hQ,
    floor_inv_sub_inv_halfTailSqrt (three_le_pellIndex hk), h2Q]; push_cast; rfl

/-- Strict positivity of `halfTailRem k` for all $k \ge 1$. -/
theorem halfTailRem_pos {k : ℕ} (hk : 1 ≤ k) : 0 < halfTailRem k := by
  have h := halfTailRem_cf_h hk; rw [GenContFract.of_h_eq_floor] at h
  have hle : (⌊halfTailRem k⌋ : ℝ) ≤ halfTailRem k := Int.floor_le _
  rw [h] at hle
  have hQ : (0 : ℝ) < (pellQ (2 * k + 1) : ℝ) := by exact_mod_cast pellQ_pos _
  push_cast at hle; linarith

/-- For all $k \ge 1$, the partial denominators of `halfTailRem k` agree with the shifted partial
denominators of `halfTailSqrt (pellIndex k)` from index $2$ onward. -/
theorem halfTailSqrt_pellIndex_partDens_add_two {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (GenContFract.of (halfTailSqrt (pellIndex k))).partDens.get? (m + 2) =
      (GenContFract.of (halfTailRem k)).partDens.get? m := by
  obtain ⟨_, _, hps0⟩ := cf_step_partDens (x := halfTailSqrt (pellIndex k)) (b := 0)
    (by simpa using halfTailSqrt_pos _) (by simpa using halfTailSqrt_lt_one _)
  rw [show 1 / (halfTailSqrt (pellIndex k) - ((0 : ℤ) : ℝ)) =
    1 / halfTailSqrt (pellIndex k) by simp] at hps0
  have hfl1 := floor_inv_halfTailSqrt (three_le_pellIndex hk)
  rw [show (2 * (pellIndex k : ℤ) + 1 : ℤ) = (pellQ (2 * k + 1) : ℤ) by
    exact_mod_cast two_mul_pellIndex_add_one k] at hfl1
  have hpos_sub : 0 < 1 / halfTailSqrt (pellIndex k) - (pellQ (2 * k + 1) : ℝ) := by
    have hr := halfTailRem_pos hk; rw [halfTailRem_def, one_div] at hr; exact inv_pos.mp hr
  obtain ⟨_, _, hps1⟩ := cf_step_partDens (x := 1 / halfTailSqrt (pellIndex k))
    (b := (pellQ (2 * k + 1) : ℤ)) (by push_cast; linarith) (Int.floor_eq_iff.mp hfl1).2
  rw [show 1 / (1 / halfTailSqrt (pellIndex k) - ((pellQ (2 * k + 1) : ℤ) : ℝ)) =
    halfTailRem k by rw [halfTailRem_def]; push_cast; rfl] at hps1
  rw [show m + 2 = (m + 1) + 1 by omega, hps0 (m + 1), hps1 m]

/-- Exact Gosper-state representation of $1 / \sqrt{R_{N_k}}$ at every Pell index $k \ge 1$. -/
theorem inv_sqrt_zeta3Tail_pellIndex_eq_gosperState {k : ℕ} (hk : 1 ≤ k) :
    1 / Real.sqrt (zeta3Tail (pellIndex k)) =
      (gosperState (pellQ (2 * k + 1) : ℝ)).eval (halfTailRem k) pellSilverRatio := by
  have hQ_add : (pellQ (2 * k + 1) : ℝ) + 1 / halfTailRem k =
      1 / halfTailSqrt (pellIndex k) := by rw [halfTailRem_def, one_div_one_div]; ring
  have hQ_ne : (pellQ (2 * k + 1) : ℝ) + 1 / halfTailRem k ≠ 0 := by
    rw [hQ_add]; have := halfTailSqrt_pos (pellIndex k); positivity
  rw [gosperState_eval_eq_inv_mul (halfTailRem_pos hk).ne' pellSilverRatio_pos.ne' hQ_ne, hQ_add,
    one_div_one_div, ← sqrt_two_eq_one_add_inv_pellSilverRatio, ← gosperInit_eval,
    gosperInit_eval_halfTailSqrt]

/-- Closed-form ratio $1 / \sqrt{R_{N_k}} = Y (Q_{2k+1} x_r + 1) / (x_r (Y + 1))$ ($k \ge 1$). -/
theorem inv_sqrt_zeta3Tail_pellIndex_eq_gosperState_ratio {k : ℕ} (hk : 1 ≤ k) :
    1 / Real.sqrt (zeta3Tail (pellIndex k)) =
      (pellSilverRatio * ((pellQ (2 * k + 1) : ℝ) * halfTailRem k + 1)) /
        (halfTailRem k * (pellSilverRatio + 1)) := by
  rw [inv_sqrt_zeta3Tail_pellIndex_eq_gosperState hk, gosperState_eval]

/-- Algebraic numerator reduction $(4 M^2 - 1) Y$ in `GosperRing` upon substituting $x_r = 2 Q$. -/
theorem gosperState_gosperQ_num_two_mul :
    (gosperState gosperQ).num (2 * gosperQ) gosperY = (4 * gosperM ^ 2 - 1) * gosperY := by
  rw [gosperState_num, show gosperY * (gosperQ * (2 * gosperQ) + 1) =
    (2 * gosperQ ^ 2 + 1) * gosperY by ring, gosperQ_sq_eq]; ring

/-- Algebraic denominator $2 Q (Y + 1)$ in `GosperRing` upon substituting $x_r = 2 Q$. -/
theorem gosperState_gosperQ_den_two_mul :
    (gosperState gosperQ).den (2 * gosperQ) gosperY = 2 * gosperQ * (gosperY + 1) := by
  rw [gosperState_den]

/-- Leading-tail Gosper ratio $(4 M_k^2 - 1) Y / (2 Q_{2k+1} (Y + 1))$ at $x_r = 2 Q_{2k+1}$. -/
noncomputable def gosperLeadingRatio (k : ℕ) : ℝ :=
  ((4 * (pellM k : ℝ) ^ 2 - 1) * pellSilverRatio) /
    (2 * (pellQ (2 * k + 1) : ℝ) * (pellSilverRatio + 1))
/-- Definitional unfolding of `gosperLeadingRatio`. -/
theorem gosperLeadingRatio_def (k : ℕ) : gosperLeadingRatio k =
    ((4 * (pellM k : ℝ) ^ 2 - 1) * pellSilverRatio) /
      (2 * (pellQ (2 * k + 1) : ℝ) * (pellSilverRatio + 1)) := by rfl

/-- Agreement between `gosperLeadingRatio k` and `(gosperState Q_{2k+1}).eval (2 Q_{2k+1}) Y`. -/
theorem gosperLeadingRatio_eq_gosperState_eval (k : ℕ) :
    gosperLeadingRatio k =
      (gosperState (pellQ (2 * k + 1) : ℝ)).eval (2 * (pellQ (2 * k + 1) : ℝ))
        pellSilverRatio := by
  have hnum := congrArg (gosperEvalHom k) gosperState_gosperQ_num_two_mul
  have hden := congrArg (gosperEvalHom k) gosperState_gosperQ_den_two_mul
  rw [← GosperTensor.map_num, map_gosperState] at hnum
  rw [← GosperTensor.map_den, map_gosperState] at hden
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, gosperEvalHom_gosperM,
    gosperEvalHom_gosperQ, gosperEvalHom_gosperY] at hnum hden
  rw [GosperTensor.eval_def, hnum, hden, gosperLeadingRatio_def]

/-- Exact quadratic identity $(\mathrm{gosperLeadingRatio}\ k)^2 = M_k^2 + 1 / (8 Q_{2k+1}^2)$. -/
theorem gosperLeadingRatio_sq (k : ℕ) :
    (gosperLeadingRatio k) ^ 2 =
      (pellM k : ℝ) ^ 2 + 1 / (8 * (pellQ (2 * k + 1) : ℝ) ^ 2) := by
  rw [gosperLeadingRatio_def]
  have hY1_eq : pellSilverRatio + 1 = Real.sqrt 2 * pellSilverRatio := by
    rw [pellSilverRatio_def]; linarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  have hQ_ne : (pellQ (2 * k + 1) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pellQ_pos _)).ne'
  have hY_ratio : pellSilverRatio / (pellSilverRatio + 1) = 1 / Real.sqrt 2 := by
    rw [hY1_eq, mul_comm (Real.sqrt 2) pellSilverRatio, ← div_div,
      div_self pellSilverRatio_pos.ne']
  have hQ_sq : (pellQ (2 * k + 1) : ℝ) ^ 2 = 2 * (pellM k : ℝ) ^ 2 - 1 := by
    exact_mod_cast pellQ_odd_sq_eq_two_mul_pellM_sq_sub_one k
  rw [mul_div_mul_comm, hY_ratio, mul_pow]
  calc
    ((4 * (pellM k : ℝ) ^ 2 - 1) / (2 * (pellQ (2 * k + 1) : ℝ))) ^ 2 * (1 / Real.sqrt 2) ^ 2
        = (8 * (pellM k : ℝ) ^ 2 * (2 * (pellM k : ℝ) ^ 2 - 1) + 1) /
            (8 * (pellQ (2 * k + 1) : ℝ) ^ 2) := by
          rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)]; ring
    _ = (8 * (pellM k : ℝ) ^ 2 * (pellQ (2 * k + 1) : ℝ) ^ 2 + 1) /
          (8 * (pellQ (2 * k + 1) : ℝ) ^ 2) := by rw [hQ_sq]
    _ = (pellM k : ℝ) ^ 2 + 1 / (8 * (pellQ (2 * k + 1) : ℝ) ^ 2) := by field_simp [hQ_ne]

private lemma gosperLeadingRatio_pos (k : ℕ) : 0 < gosperLeadingRatio k := by
  rw [gosperLeadingRatio_def]
  have hM1 : (1 : ℝ) ≤ (pellM k : ℝ) := by exact_mod_cast one_le_pellM k
  have h4M : 0 < 4 * (pellM k : ℝ) ^ 2 - 1 := by nlinarith
  have hY : 0 < pellSilverRatio := pellSilverRatio_pos
  have hQ : (0 : ℝ) < (pellQ (2 * k + 1) : ℝ) := by exact_mod_cast pellQ_pos _
  positivity

/-- For every $k \in \mathbb{N}$, the leading-tail Gosper ratio strictly exceeds $M_k$. -/
theorem pellM_lt_gosperLeadingRatio (k : ℕ) : (pellM k : ℝ) < gosperLeadingRatio k := by
  refine lt_of_pow_lt_pow_left₀ 2 (gosperLeadingRatio_pos k).le ?_; rw [gosperLeadingRatio_sq]
  have hQ : (0 : ℝ) < (pellQ (2 * k + 1) : ℝ) := by exact_mod_cast pellQ_pos _
  linarith [show 0 < 1 / (8 * (pellQ (2 * k + 1) : ℝ) ^ 2) by positivity]

/-- For every $k \in \mathbb{N}$, the leading-tail Gosper ratio is strictly less than $M_k + 1$. -/
theorem gosperLeadingRatio_lt_pellM_add_one (k : ℕ) :
    gosperLeadingRatio k < (pellM k : ℝ) + 1 := by
  have hM1 : (1 : ℝ) ≤ (pellM k : ℝ) := by exact_mod_cast one_le_pellM k
  have hQ1 : (1 : ℝ) ≤ (pellQ (2 * k + 1) : ℝ) := by exact_mod_cast one_le_pellQ _
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_; rw [gosperLeadingRatio_sq]
  have hle : 1 / (8 * (pellQ (2 * k + 1) : ℝ) ^ 2) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  nlinarith

/-- For every $k \in \mathbb{N}$, $\lfloor \mathrm{gosperLeadingRatio}\ k \rfloor = M_k$. -/
theorem floor_gosperLeadingRatio (k : ℕ) : ⌊gosperLeadingRatio k⌋ = (pellM k : ℤ) :=
  Int.floor_eq_iff.mpr ⟨by push_cast; exact (pellM_lt_gosperLeadingRatio k).le,
    by push_cast; exact gosperLeadingRatio_lt_pellM_add_one k⟩

/-- Substituting $x_r = 2 Q_{2k+1}$ into the Gosper state never lands in $(M_k - 1, M_k)$, because
the dropped $O(1)$ tail shifts the ratio above $M_k$. -/
theorem not_gosperLeadingRatio_mem_Ioo_sub_one (k : ℕ) :
    ¬ ((pellM k : ℝ) - 1 < gosperLeadingRatio k ∧ gosperLeadingRatio k < (pellM k : ℝ)) := by
  rintro ⟨_, hlt⟩; exact lt_irrefl _ ((pellM_lt_gosperLeadingRatio k).trans hlt)

/-- Asymptotic scale equivalence $\mathrm{gosperLeadingRatio}\ k / M_k \to 1$ as $k \to \infty$. -/
theorem tendsto_gosperLeadingRatio_div_pellM :
    Filter.Tendsto (fun k : ℕ ↦ gosperLeadingRatio k / (pellM k : ℝ)) Filter.atTop (𝓝 1) := by
  have hhi : Filter.Tendsto (fun k : ℕ ↦ 1 + ((pellM k : ℝ))⁻¹) Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_pellM_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi (fun k ↦ ?_) (fun k ↦ ?_)
  · have hM0 : (0 : ℝ) < (pellM k : ℝ) := by exact_mod_cast pellM_pos k
    exact (le_div_iff₀ hM0).mpr (by linarith [pellM_lt_gosperLeadingRatio k])
  · have hM0 : (0 : ℝ) < (pellM k : ℝ) := by exact_mod_cast pellM_pos k
    rw [div_le_iff₀ hM0]
    linarith [gosperLeadingRatio_lt_pellM_add_one k,
      show (1 + ((pellM k : ℝ))⁻¹) * (pellM k : ℝ) = (pellM k : ℝ) + 1 by field_simp [hM0.ne']]

/-! ### Part 4: Rationalization series and unit-interval localization -/

/-- The rationalized Euler–Maclaurin approximation $z_{Q/M}(N) = (Q / M)\,f(1 / N)$. -/
noncomputable def ratSeriesApprox (Q M N : ℕ) : ℝ := ((Q : ℝ) / (M : ℝ)) * invSqrtTwoTail N
/-- Definitional unfolding of `ratSeriesApprox`. -/
theorem ratSeriesApprox_def (Q M N : ℕ) :
    ratSeriesApprox Q M N = ((Q : ℝ) / (M : ℝ)) * invSqrtTwoTail N := by rfl

/-- The Pell-index rationalized value $z_{Q_{2k+1} / M_k}(N_k)$. -/
noncomputable def pellRatApprox (k : ℕ) : ℝ :=
  ratSeriesApprox (pellQ (2 * k + 1)) (pellM k) (pellIndex k)
/-- Definitional unfolding of `pellRatApprox`. -/
theorem pellRatApprox_def (k : ℕ) :
    pellRatApprox k = ratSeriesApprox (pellQ (2 * k + 1)) (pellM k) (pellIndex k) := by rfl

/-- Exact scalar factorization $z_{Q/M}(N) = \frac{Q}{M \sqrt{2}} \cdot \frac{1}{\sqrt{R_N}}$ for
any nonzero denominator $M \neq 0$. -/
theorem ratSeriesApprox_eq_div_sqrt_two_mul (Q : ℕ) {M : ℕ} (hM : M ≠ 0) (N : ℕ) :
    ratSeriesApprox Q M N =
      ((Q : ℝ) / ((M : ℝ) * Real.sqrt 2)) * (1 / Real.sqrt (zeta3Tail N)) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [ratSeriesApprox_def, inv_sqrt_zeta3Tail_eq_sqrt_two_mul]; field_simp [hM0, hs2]

/-- Exact scalar factorization
$z_{Q_{2k+1} / M_k}(N_k) = \frac{Q_{2k+1}}{M_k \sqrt{2}} \cdot \frac{1}{\sqrt{R_{N_k}}}$. -/
theorem pellRatApprox_eq_div_sqrt_two_mul (k : ℕ) :
    pellRatApprox k =
      ((pellQ (2 * k + 1) : ℝ) / ((pellM k : ℝ) * Real.sqrt 2)) *
        (1 / Real.sqrt (zeta3Tail (pellIndex k))) := by
  rw [pellRatApprox_def]; exact ratSeriesApprox_eq_div_sqrt_two_mul _ (pellM_pos k).ne' _

/-- Pell-convergent square identity $(Q_{2k+1} / (M_k \sqrt{2}))^2 = 1 - 1 / (2 M_k^2)$. -/
theorem pell_convergent_ratio_sq (k : ℕ) :
    ((pellQ (2 * k + 1) : ℝ) / ((pellM k : ℝ) * Real.sqrt 2)) ^ 2 =
      1 - 1 / (2 * (pellM k : ℝ) ^ 2) := by
  have hM0 : (pellM k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pellM_pos k)).ne'
  have hQ_sq : (pellQ (2 * k + 1) : ℝ) ^ 2 = 2 * (pellM k : ℝ) ^ 2 - 1 := by
    exact_mod_cast pellQ_odd_sq_eq_two_mul_pellM_sq_sub_one k
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), hQ_sq]; field_simp [hM0]

/-- Square-root representation $Q_{2k+1} / (M_k \sqrt{2}) = \sqrt{1 - 1 / (2 M_k^2)}$. -/
theorem pell_convergent_ratio_eq_sqrt (k : ℕ) :
    (pellQ (2 * k + 1) : ℝ) / ((pellM k : ℝ) * Real.sqrt 2) =
      Real.sqrt (1 - 1 / (2 * (pellM k : ℝ) ^ 2)) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ (pellQ (2 * k + 1) : ℝ) / ((pellM k : ℝ) * Real.sqrt 2)),
    pell_convergent_ratio_sq]

/-- Sharp two-sided bounds $1 - 1 / (2 M_k^2) < Q_{2k+1} / (M_k \sqrt{2}) < 1$ for all
$k \in \mathbb{N}$. -/
theorem pell_convergent_ratio_mem_Ioo (k : ℕ) :
    1 - 1 / (2 * (pellM k : ℝ) ^ 2) <
        (pellQ (2 * k + 1) : ℝ) / ((pellM k : ℝ) * Real.sqrt 2) ∧
      (pellQ (2 * k + 1) : ℝ) / ((pellM k : ℝ) * Real.sqrt 2) < 1 := by
  rw [pell_convergent_ratio_eq_sqrt]
  set u : ℝ := 1 - 1 / (2 * (pellM k : ℝ) ^ 2)
  have hM1 : (1 : ℝ) ≤ (pellM k : ℝ) := by exact_mod_cast one_le_pellM k
  have hdiv_pos : 0 < 1 / (2 * (pellM k : ℝ) ^ 2) := by positivity
  have hdiv_le : 1 / (2 * (pellM k : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hu_pos : 0 < u := by dsimp [u]; linarith
  refine ⟨lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg u) (by rw [Real.sq_sqrt hu_pos.le]; nlinarith),
    by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu_pos.le (by dsimp [u]; linarith)⟩

/-- Exact Diophantine error formula
$|\sqrt{2} - Q_{2k+1} / M_k| = 1 / (M_k (Q_{2k+1} + M_k \sqrt{2}))$. -/
theorem abs_sqrt_two_sub_pell_ratio (k : ℕ) :
    |Real.sqrt 2 - (pellQ (2 * k + 1) : ℝ) / (pellM k : ℝ)| =
      1 / ((pellM k : ℝ) * ((pellQ (2 * k + 1) : ℝ) + (pellM k : ℝ) * Real.sqrt 2)) := by
  have hM0 : (0 : ℝ) < (pellM k : ℝ) := by exact_mod_cast pellM_pos k
  have hQ0 : (0 : ℝ) < (pellQ (2 * k + 1) : ℝ) := by exact_mod_cast pellQ_pos _
  rw [sqrt_two_sub_pell_ratio_eq, abs_of_pos (by positivity)]

/-- Quadratic Diophantine error bound $|\sqrt{2} - Q_{2k+1} / M_k| \le 1 / (2 M_k^2)$. -/
theorem abs_sqrt_two_sub_pell_ratio_le (k : ℕ) :
    |Real.sqrt 2 - (pellQ (2 * k + 1) : ℝ) / (pellM k : ℝ)| ≤ 1 / (2 * (pellM k : ℝ) ^ 2) := by
  have hM0 : (0 : ℝ) < (pellM k : ℝ) := by exact_mod_cast pellM_pos k
  have hQ0 : (0 : ℝ) < (pellQ (2 * k + 1) : ℝ) := by exact_mod_cast pellQ_pos _
  rw [abs_of_pos (by rw [sqrt_two_sub_pell_ratio_eq]; positivity)]
  exact sqrt_two_sub_pell_ratio_le k

/-- Direct low-order rationalization enclosure of `pellRatApprox k` for all $k \ge 1$, proved solely
from `two_mul_invSqrtTwoTail_bounds` and $Q_{2k+1}^2 = 2 M_k^2 - 1$. -/
theorem pellRatApprox_bounds_from_leading {k : ℕ} (hk : 1 ≤ k) :
    (pellM k : ℝ) - 1 / (4 * (pellM k : ℝ)) -
        19 / (48 * (pellM k : ℝ) * (pellQ (2 * k + 1) : ℝ) ^ 2) < pellRatApprox k ∧
      pellRatApprox k < (pellM k : ℝ) - 1 / (4 * (pellM k : ℝ)) := by
  have hN3 : 3 ≤ pellIndex k := three_le_pellIndex hk
  obtain ⟨hlo, hhi⟩ := two_mul_invSqrtTwoTail_bounds hN3
  set M : ℝ := (pellM k : ℝ); set Q : ℝ := (pellQ (2 * k + 1) : ℝ)
  have hM0 : 0 < M := by dsimp [M]; exact_mod_cast pellM_pos k
  have hw_eq : 2 * (pellIndex k : ℝ) + 1 = Q := by
    dsimp [Q]; exact_mod_cast two_mul_pellIndex_add_one k
  have hQ7 : 7 ≤ Q := by linarith [hw_eq, show (3 : ℝ) ≤ (pellIndex k : ℝ) by exact_mod_cast hN3]
  have hQ0 : 0 < Q := by linarith
  rw [hw_eq] at hlo hhi
  have hQ_sq : Q ^ 2 = 2 * M ^ 2 - 1 := by
    dsimp [Q, M]; exact_mod_cast pellQ_odd_sq_eq_two_mul_pellM_sq_sub_one k
  rw [show pellRatApprox k = (Q / (2 * M)) * (2 * invSqrtTwoTail (pellIndex k)) by
    rw [pellRatApprox_def, ratSeriesApprox_def]; dsimp [Q, M]; ring]
  have hscale : 0 < Q / (2 * M) := by positivity
  constructor
  · have hmul := mul_lt_mul_of_pos_left hlo hscale
    have hid : (Q / (2 * M)) * (Q + 1 / (2 * Q) - 19 / (24 * Q ^ 3)) =
        M - 1 / (4 * M) - 19 / (48 * M * Q ^ 2) := by
      rw [show (Q / (2 * M)) * (Q + 1 / (2 * Q) - 19 / (24 * Q ^ 3)) =
        Q ^ 2 / (2 * M) + 1 / (4 * M) - 19 / (48 * M * Q ^ 2) by
          field_simp [hM0.ne', hQ0.ne']; ring, hQ_sq]
      field_simp [hM0.ne', hQ0.ne']; ring
    linarith
  · have hmul := mul_lt_mul_of_pos_left hhi hscale
    have hid : (Q / (2 * M)) * (Q + 1 / (2 * Q) - 19 / (24 * Q ^ 3) + 4 / Q ^ 5) =
        M - 1 / (4 * M) - (19 * Q ^ 2 - 96) / (48 * M * Q ^ 4) := by
      rw [show (Q / (2 * M)) * (Q + 1 / (2 * Q) - 19 / (24 * Q ^ 3) + 4 / Q ^ 5) =
        Q ^ 2 / (2 * M) + 1 / (4 * M) - (19 * Q ^ 2 - 96) / (48 * M * Q ^ 4) by
          field_simp [hM0.ne', hQ0.ne']; ring, hQ_sq]
      field_simp [hM0.ne', hQ0.ne']; ring
    linarith [div_pos (by nlinarith : 0 < 19 * Q ^ 2 - 96) (by positivity : 0 < 48 * M * Q ^ 4)]

/-- Exact relation expressing `pellRatApprox k` in terms of $\sqrt{1 - 1 / (2 M_k^2)}$ and the
remainder $\varepsilon_k = M_k - 1 / \sqrt{R_{N_k}}$. -/
theorem pellRatApprox_eq_sqrt_mul_sub_pellRemainder (k : ℕ) :
    pellRatApprox k =
      Real.sqrt (1 - 1 / (2 * (pellM k : ℝ) ^ 2)) * ((pellM k : ℝ) - pellRemainder k) := by
  rw [pellRatApprox_eq_div_sqrt_two_mul, pell_convergent_ratio_eq_sqrt,
    inv_sqrt_zeta3Tail_pellIndex_eq_sub_pellRemainder]

/-- For every $k \ge 1$ (including $k = 1, 2$), the rationalized approximation
$z_{Q_{2k+1}/M_k}(N_k)$ lies strictly in the unit interval $(M_k - 1, M_k)$. -/
theorem pellRatApprox_mem_Ioo_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    (pellM k : ℝ) - 1 < pellRatApprox k ∧ pellRatApprox k < (pellM k : ℝ) := by
  rw [pellRatApprox_eq_sqrt_mul_sub_pellRemainder]
  obtain ⟨hr_lo, hr_hi⟩ := pell_convergent_ratio_mem_Ioo k
  rw [pell_convergent_ratio_eq_sqrt] at hr_lo hr_hi
  set M : ℝ := (pellM k : ℝ); set eps : ℝ := pellRemainder k
  have hM1 : (1 : ℝ) ≤ M := by dsimp [M]; exact_mod_cast one_le_pellM k
  have he_pos : 0 < eps := pellRemainder_pos hk
  have he_lt : eps < 1 / 6 := pellRemainder_lt_one_sixth hk
  have hsub_pos : 0 < M - eps := by linarith
  refine ⟨?_, by linarith [mul_lt_mul_of_pos_right hr_hi hsub_pos]⟩
  have hmul := mul_lt_mul_of_pos_right hr_lo hsub_pos
  have hexp : (1 - 1 / (2 * M ^ 2)) * (M - eps) = M - eps - 1 / (2 * M) + eps / (2 * M ^ 2) := by
    field_simp [(by positivity : M ≠ 0)]; ring
  have hhalf : 1 / (2 * M) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith [show 0 < eps / (2 * M ^ 2) by positivity]

/-- For every $k \ge 1$, the floor $\lfloor z_{Q_{2k+1}/M_k}(N_k) \rfloor$ equals $M_k - 1$. -/
theorem floor_pellRatApprox_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    ⌊pellRatApprox k⌋ = (pellM k : ℤ) - 1 := by
  obtain ⟨hlo, hhi⟩ := pellRatApprox_mem_Ioo_of_one_le hk
  exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
/-- For every $k \ge 1$, `(GenContFract.of (pellRatApprox k)).h = M_k - 1`. -/
theorem pellRatApprox_cf_h_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    (GenContFract.of (pellRatApprox k)).h = (pellM k : ℤ) - 1 := by
  rw [GenContFract.of_h_eq_floor, floor_pellRatApprox_of_one_le hk]; push_cast; rfl

/-- For all $k \ge 3$, $z_{Q_{2k+1}/M_k}(N_k)$ lies strictly in $(M_k - 1, M_k)$. -/
theorem pellRatApprox_mem_Ioo {k : ℕ} (hk : 3 ≤ k) :
    (pellM k : ℝ) - 1 < pellRatApprox k ∧ pellRatApprox k < (pellM k : ℝ) :=
  pellRatApprox_mem_Ioo_of_one_le (by omega)
/-- For all $k \ge 3$, $\lfloor z_{Q_{2k+1}/M_k}(N_k) \rfloor = M_k - 1$. -/
theorem floor_pellRatApprox {k : ℕ} (hk : 3 ≤ k) : ⌊pellRatApprox k⌋ = (pellM k : ℤ) - 1 :=
  floor_pellRatApprox_of_one_le (by omega)
/-- For all $k \ge 3$, `(GenContFract.of (pellRatApprox k)).h = M_k - 1`. -/
theorem pellRatApprox_cf_h {k : ℕ} (hk : 3 ≤ k) :
    (GenContFract.of (pellRatApprox k)).h = (pellM k : ℤ) - 1 :=
  pellRatApprox_cf_h_of_one_le (by omega)

/-- Leading rationalized Pell identity
$\frac{Q_{2k+1}}{M_k} \cdot \frac{2 N_k + 1}{2} = M_k - \frac{1}{2 M_k}$. -/
theorem pell_leading_rat_identity (k : ℕ) :
    ((pellQ (2 * k + 1) : ℝ) / (pellM k : ℝ)) * ((2 * (pellIndex k : ℝ) + 1) / 2) =
      (pellM k : ℝ) - 1 / (2 * (pellM k : ℝ)) := by
  have hM0 : (pellM k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pellM_pos k)).ne'
  rw [show 2 * (pellIndex k : ℝ) + 1 = (pellQ (2 * k + 1) : ℝ) by
    exact_mod_cast two_mul_pellIndex_add_one k]; field_simp [hM0]
  linarith [show (pellQ (2 * k + 1) : ℝ) ^ 2 = 2 * (pellM k : ℝ) ^ 2 - 1 by
    exact_mod_cast pellQ_odd_sq_eq_two_mul_pellM_sq_sub_one k]

end Papers.arxiv_2607_04077
end
