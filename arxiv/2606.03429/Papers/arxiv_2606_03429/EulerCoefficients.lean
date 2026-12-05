module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron De Clercq, Merijn Moody, Clélia de
   Mulatier, "Modeling Discrete Data with High-Order Vector Potts Models", arXiv:2606.03429
   (v1), https://arxiv.org/abs/2606.03429. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Papers.arxiv_2606_03429.SpinModels

/-!
# Generalized Euler Formulas and Operator Coefficients for $q$-State Spin Models

This module formalizes the generalized Euler formula, generalized hyperbolic coefficients
$c_r(x)$, self-conjugate and conjugate-pair coefficients $A_r(x)$ and $B_r(x)$, additive
operator orders $\eta_{\boldsymbol{\mu}}$, and self-loop-grouped coefficients $C^\eta_{r'}(x)$
from Sections 3.2–3.3 and Appendices B.1–B.3 of Aaron De Clercq, Merijn Moody, and Clélia de
Mulatier, *"Modeling Discrete Data with High-Order Vector Potts Models"* (`arXiv:2606.03429v1`).

## Main declarations

* `eulerCoeff`, `summable_eulerCoeffTerm`, `generalized_euler_formula`,
  `exp_mul_spinOp_eq_sum_eulerCoeff`, `eulerCoeff_two_zero`, `eulerCoeff_two_one`,
  `eulerCoeff_eq_sum_spinVar`, `eulerCoeff_three_zero`, `eulerCoeff_three_one`,
  `eulerCoeff_three_two`, `eulerCoeff_three_one_zero_discrepancy`: generalized Euler coefficients
  $c_r(x)$, generalized Euler formula, and closed forms for $q = 2$ and $q = 3$.
* `coeffA`, `sum_eulerCoeff_even`, `sum_eulerCoeff_odd`, `exp_selfConj_spinOp_eq_sum_coeffA`,
  `coeffB`, `coeffB_zero_eq_sum_normSq`, `exp_conjPair_spinOp_eq_sum_coeffB`: self-conjugate and
  conjugate-pair exponential expansions.
* `opOrder`, `opOrder_dvd_q`, `opOrder_pos`, `spinOp_pow_opOrder`, `coeffC`, `coeffC_self`,
  `exp_conjPair_spinOp_eq_sum_coeffC`, `exp_conjPair_spinOp_eq_sum_coeffC_zmod`: operator order
  $\eta_{\boldsymbol{\mu}} \mid q$ and self-loop-grouped conjugate-pair expansion coefficients.

## Source correspondence

* Appendix B.1 (`app:EulerFormula`, `eq:Euler:general`, `eq:Euler:coeff:q=3`): `eulerCoeff`,
  `generalized_euler_formula`, `eulerCoeff_two_zero`, `eulerCoeff_two_one`, `eulerCoeff_three_zero`,
  `eulerCoeff_three_one`, `eulerCoeff_three_two`.
* Section 3.2 & Appendices B.2–B.3 (`app:Euler:M0`, `app:Euler:M1`,
  `eq:Euler:general:M0:A:maintext`, `eq:Euler:general:M1:B`): `coeffA`, `sum_eulerCoeff_even`,
  `sum_eulerCoeff_odd`, `coeffB`, `exp_selfConj_spinOp_eq_sum_coeffA`,
  `exp_conjPair_spinOp_eq_sum_coeffB`.
* Section 3.3.3 (`eq:Euler:general:M1:self-loop`, `eq:Euler:general:M1:C`): `opOrder`, `coeffC`,
  `exp_conjPair_spinOp_eq_sum_coeffC`.

## Formalization Notes

* In Appendix B.1, Eq. (`eq:Euler:coeff:q=3`), the closed forms for $c_1(x)$ and $c_2(x)$ at
  $q = 3$ are printed with $+2e^{-x/2}\cos(\frac{\sqrt{3}}{2}x \pm \frac{\pi}{3})$, which
  evaluates to $2/3 \neq 0$ at $x = 0$ (`eulerCoeff_three_one_zero_discrepancy`). The actual
  series satisfies $c_1(x) = \frac{1}{3}[e^x - 2e^{-x/2}\cos(\frac{\sqrt{3}}{2}x + \frac{\pi}{3})]$
  and $c_2(x) = \frac{1}{3}[e^x - 2e^{-x/2}\cos(\frac{\sqrt{3}}{2}x - \frac{\pi}{3})]$
  (`eulerCoeff_three_one`, `eulerCoeff_three_two`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_03429

/-! ### Appendix B.1: Generalized Euler formula and generalized hyperbolic coefficients -/

/-- The generalized Euler (order-$q$ hyperbolic) coefficient
$c_r(x) = \sum_{k=0}^\infty \frac{x^{kq+r}}{(kq+r)!}$ for $q, r \in \mathbb{N}$ and
$x \in \mathbb{C}$. -/
noncomputable def eulerCoeff (q r : ℕ) (x : ℂ) : ℂ :=
  ∑' k : ℕ, x ^ (k * q + r) / ((k * q + r).factorial : ℂ)

theorem eulerCoeff_def (q r : ℕ) (x : ℂ) :
    eulerCoeff q r x = ∑' k : ℕ, x ^ (k * q + r) / ((k * q + r).factorial : ℂ) := by rfl

private theorem summable_expTerm (x : ℂ) :
    Summable (fun n : ℕ ↦ x ^ n / (n.factorial : ℂ)) := by
  refine Summable.of_norm ?_
  have hEq : (fun n : ℕ ↦ ‖x ^ n / (n.factorial : ℂ)‖) =
      (fun n : ℕ ↦ ‖x‖ ^ n / (n.factorial : ℝ)) := by
    ext n; rw [norm_div, norm_pow, Complex.norm_natCast]
  rw [hEq]; exact Real.summable_pow_div_factorial ‖x‖

/-- The power series defining the generalized Euler coefficient $c_r(x)$ is summable for all
$q \ge 1$, $r \in \mathbb{N}$, and $x \in \mathbb{C}$. -/
theorem summable_eulerCoeffTerm {q : ℕ} [NeZero q] (r : ℕ) (x : ℂ) :
    Summable (fun k : ℕ ↦ x ^ (k * q + r) / ((k * q + r).factorial : ℂ)) :=
  (summable_expTerm x).comp_injective fun _ _ h ↦
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne q)) (Nat.add_right_cancel h)

/-- Value of the generalized Euler coefficient at $x = 0$: $c_r(0) = \delta_{r, 0}$. -/
@[simp] theorem eulerCoeff_zero_arg {q : ℕ} [NeZero q] (r : ℕ) :
    eulerCoeff q r 0 = if r = 0 then 1 else 0 := by
  unfold eulerCoeff; split_ifs with hr
  · subst hr; rw [tsum_eq_single 0]; · simp
    intro k hk; rw [zero_pow (by simp [hk, NeZero.ne q]), zero_div]
  · have h0 : ∀ k : ℕ, (0 : ℂ) ^ (k * q + r) / ((k * q + r).factorial : ℂ) = 0 := fun k ↦ by
      rw [zero_pow (by omega), zero_div]
    simp_rw [h0]; exact tsum_zero

/-- The generalized Euler coefficients commute with complex conjugation:
$c_r(x^*) = [c_r(x)]^*$. -/
theorem eulerCoeff_conj (q r : ℕ) (x : ℂ) :
    eulerCoeff q r (starRingEnd ℂ x) = starRingEnd ℂ (eulerCoeff q r x) := by
  unfold eulerCoeff; rw [Complex.conj_tsum]
  exact tsum_congr fun _ ↦ by simp only [map_div₀, map_pow, map_natCast]

private def zmodProdNatEquiv (q : ℕ) [NeZero q] : ZMod q × ℕ ≃ ℕ where
  toFun p := p.2 * q + p.1.val
  invFun n := ((n : ZMod q), n / q)
  left_inv := by
    rintro ⟨r, k⟩
    have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    ext
    · dsimp; push_cast; rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
    · dsimp; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq,
        Nat.div_eq_zero_iff.mpr (Or.inr (ZMod.val_lt r)), zero_add]
  right_inv n := by dsimp; rw [ZMod.val_natCast, mul_comm, Nat.div_add_mod]

/-- Generalized Euler formula: for any $q \ge 1$, $x \in \mathbb{C}$, and $q$-th root of unity
$\zeta \in \mathbb{C}$ satisfying $\zeta^q = 1$,
$\exp(x\zeta) = \sum_{r=0}^{q-1} c_r(x)\,\zeta^r$. -/
theorem generalized_euler_formula {q : ℕ} [NeZero q] (x : ℂ) {ζ : ℂ} (hζ : ζ ^ q = 1) :
    Complex.exp (x * ζ) = ∑ r : ZMod q, eulerCoeff q r.val x * ζ ^ r.val := by
  have hexp : Complex.exp (x * ζ) = ∑' n : ℕ, (x * ζ) ^ n / (n.factorial : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [hexp, ← Equiv.tsum_eq (zmodProdNatEquiv q)]
  have hsum_prod : Summable (fun p : ZMod q × ℕ ↦
      (x * ζ) ^ (zmodProdNatEquiv q p) / ((zmodProdNatEquiv q p).factorial : ℂ)) :=
    (summable_expTerm (x * ζ)).comp_injective (zmodProdNatEquiv q).injective
  rw [hsum_prod.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  unfold eulerCoeff; rw [← tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  dsimp [zmodProdNatEquiv]
  have hζ_pow : ζ ^ (k * q + r.val) = ζ ^ r.val := by rw [pow_add, pow_mul', hζ, one_pow, one_mul]
  rw [mul_pow, hζ_pow, div_mul_eq_mul_div]

/-- Generalized Euler expansion of $\exp(g\,\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha}))$ into
spin operators $\phi^{r\boldsymbol{\mu}}(\boldsymbol{\alpha}) =
[\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})]^r$. -/
theorem exp_mul_spinOp_eq_sum_eulerCoeff {q n : ℕ} [NeZero q] (g : ℂ)
    (μ : InteractionVec q n) (α : ColorState q n) :
    Complex.exp (g * spinOp μ α) =
      ∑ r : ZMod q, eulerCoeff q r.val g * spinOp (r • μ) α := by
  rw [generalized_euler_formula g (spinOp_pow_q μ α)]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [spinOp_zmod_smul]

private theorem sum_zmod_two {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    (∑ r : ZMod 2, f r) = f 0 + f 1 := Fin.sum_univ_two f

private theorem sum_zmod_three {α : Type*} [AddCommMonoid α] (f : ZMod 3 → α) :
    (∑ r : ZMod 3, f r) = f 0 + f 1 + f 2 := Fin.sum_univ_three f

/-- For $q = 2$, the generalized Euler coefficient $c_0(x)$ is $\cosh(x)$. -/
@[simp] theorem eulerCoeff_two_zero (x : ℂ) : eulerCoeff 2 0 x = Complex.cosh x := by
  have h1 := generalized_euler_formula (q := 2) x (ζ := 1) (by norm_num)
  have h2 := generalized_euler_formula (q := 2) x (ζ := -1) (by norm_num)
  rw [sum_zmod_two] at h1 h2
  change Complex.exp (x * 1) = eulerCoeff 2 0 x * 1 ^ 0 + eulerCoeff 2 1 x * 1 ^ 1 at h1
  change Complex.exp (x * (-1)) = eulerCoeff 2 0 x * (-1) ^ 0 + eulerCoeff 2 1 x * (-1) ^ 1 at h2
  simp only [mul_one, mul_neg, pow_zero, pow_one] at h1 h2
  rw [Complex.cosh]; linear_combination -(h1 + h2) / 2

/-- For $q = 2$, the generalized Euler coefficient $c_1(x)$ is $\sinh(x)$. -/
@[simp] theorem eulerCoeff_two_one (x : ℂ) : eulerCoeff 2 1 x = Complex.sinh x := by
  have h1 := generalized_euler_formula (q := 2) x (ζ := 1) (by norm_num)
  have h2 := generalized_euler_formula (q := 2) x (ζ := -1) (by norm_num)
  rw [sum_zmod_two] at h1 h2
  change Complex.exp (x * 1) = eulerCoeff 2 0 x * 1 ^ 0 + eulerCoeff 2 1 x * 1 ^ 1 at h1
  change Complex.exp (x * (-1)) = eulerCoeff 2 0 x * (-1) ^ 0 + eulerCoeff 2 1 x * (-1) ^ 1 at h2
  simp only [mul_one, mul_neg, pow_zero, pow_one] at h1 h2
  rw [Complex.sinh]; linear_combination -(h1 - h2) / 2

/-- Classical binary Euler formula for $q = 2$ spin operators:
$\exp(g\,\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})) =
\cosh(g) + \phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})\,\sinh(g)$. -/
theorem exp_mul_spinOp_q_two {n : ℕ} (g : ℂ) (μ : InteractionVec 2 n) (α : ColorState 2 n) :
    Complex.exp (g * spinOp μ α) = Complex.cosh g + spinOp μ α * Complex.sinh g := by
  rw [generalized_euler_formula (q := 2) g (spinOp_pow_q μ α), sum_zmod_two]
  change eulerCoeff 2 0 g * (spinOp μ α) ^ 0 + eulerCoeff 2 1 g * (spinOp μ α) ^ 1 = _
  rw [eulerCoeff_two_zero, eulerCoeff_two_one]; ring

/-- Discrete Fourier inversion formula for the generalized Euler coefficients:
$c_r(x) = \frac{1}{q} \sum_{j \in \mathbb{Z}/q\mathbb{Z}} z_q^{-jr} \exp(x z_q^j)$. -/
theorem eulerCoeff_eq_sum_spinVar {q : ℕ} [NeZero q] (r : ZMod q) (x : ℂ) :
    eulerCoeff q r.val x =
      (∑ j : ZMod q, spinVar (-(j * r)) * Complex.exp (x * spinVar j)) / q := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hsum : (∑ j : ZMod q, spinVar (-(j * r)) * Complex.exp (x * spinVar j)) =
      eulerCoeff q r.val x * q := by
    have hstep : (∑ j : ZMod q, spinVar (-(j * r)) * Complex.exp (x * spinVar j)) =
        ∑ j : ZMod q, ∑ s : ZMod q, eulerCoeff q s.val x * spinVar (j * (s - r)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [generalized_euler_formula x (spinVar_pow_q j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← spinVar_mul_val, ← mul_left_comm (eulerCoeff q s.val x), ← spinVar_add]
      congr 2; ring
    rw [hstep, Finset.sum_comm]
    have hinner : (∑ s : ZMod q, ∑ j : ZMod q, eulerCoeff q s.val x * spinVar (j * (s - r))) =
        ∑ s : ZMod q, eulerCoeff q s.val x * (if s - r = 0 then (q : ℂ) else 0) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.mul_sum, sum_spinVar_mul]
    rw [hinner, Finset.sum_eq_single r]
    · simp
    · intro s _ hsr; simp [sub_eq_zero.not.mpr hsr]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  rw [hsum, mul_div_cancel_right₀ _ hq]

private theorem exp_pi_div_three_mul_I :
    Complex.exp ((Real.pi / 3 : ℂ) * Complex.I) =
      (1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I ∧
    Complex.exp (-((Real.pi / 3 : ℂ) * Complex.I)) =
      (1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  have hc1 : (Real.pi / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) := by push_cast; rfl
  have hc2 : -((Real.pi / 3 : ℂ) * Complex.I) = ((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  constructor
  · rw [hc1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring
  · rw [hc2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring

private theorem spinVar_one_q_three :
    spinVar (1 : ZMod 3) = -(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  have h := spinVar_natCast_eq_exp (q := 3) 1
  simp only [Nat.cast_one, mul_one, Nat.cast_ofNat] at h
  have harg : (2 * Real.pi * Complex.I / 3 : ℂ) =
      Real.pi * Complex.I + (-((Real.pi / 3 : ℂ) * Complex.I)) := by ring
  rw [h, harg, Complex.exp_add, Complex.exp_pi_mul_I, exp_pi_div_three_mul_I.2]; ring

private theorem spinVar_two_q_three :
    spinVar (2 : ZMod 3) = -(1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  have hneg : (2 : ZMod 3) = -(1 : ZMod 3) := by decide
  rw [hneg, spinVar_neg_eq_conj, spinVar_one_q_three]
  simp only [map_add, map_neg, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_ofReal,
    Complex.conj_I]; ring

private theorem spinVar_q_three_eq_neg_exp :
    spinVar (1 : ZMod 3) = -Complex.exp (-((Real.pi / 3 : ℂ) * Complex.I)) ∧
    spinVar (2 : ZMod 3) = -Complex.exp ((Real.pi / 3 : ℂ) * Complex.I) :=
  ⟨by rw [spinVar_one_q_three, exp_pi_div_three_mul_I.2]; ring,
    by rw [spinVar_two_q_three, exp_pi_div_three_mul_I.1]; ring⟩

private theorem mul_spinVar_q_three (x : ℂ) :
    x * spinVar (1 : ZMod 3) = -x / 2 + (Real.sqrt 3 / 2 * x) * Complex.I ∧
    x * spinVar (2 : ZMod 3) = -x / 2 + (-(Real.sqrt 3 / 2 * x)) * Complex.I :=
  ⟨by rw [spinVar_one_q_three]; ring, by rw [spinVar_two_q_three]; ring⟩

/-- Closed-form expression for the $q = 3$ generalized Euler coefficient $c_0(x)$:
$c_0(x) = \frac{1}{3}\left[e^x + 2e^{-x/2}\cos\left(\frac{\sqrt{3}}{2}x\right)\right]$. -/
theorem eulerCoeff_three_zero (x : ℂ) :
    eulerCoeff 3 0 x =
      (Complex.exp x + 2 * Complex.exp (-x / 2) * Complex.cos (Real.sqrt 3 / 2 * x)) / 3 := by
  have h := eulerCoeff_eq_sum_spinVar (0 : ZMod 3) x
  change eulerCoeff 3 0 x = _ at h
  rw [h, sum_zmod_three]
  simp only [mul_zero, neg_zero, spinVar_zero, one_mul, mul_one]
  rw [(mul_spinVar_q_three x).1, (mul_spinVar_q_three x).2, Complex.exp_add, Complex.exp_add,
    Complex.cos]
  ring

/-- Closed-form expression for the $q = 3$ generalized Euler coefficient $c_1(x)$:
$c_1(x) = \frac{1}{3}\left[e^x -
2e^{-x/2}\cos\left(\frac{\sqrt{3}}{2}x + \frac{\pi}{3}\right)\right]$. -/
theorem eulerCoeff_three_one (x : ℂ) :
    eulerCoeff 3 1 x =
      (Complex.exp x -
        2 * Complex.exp (-x / 2) * Complex.cos (Real.sqrt 3 / 2 * x + Real.pi / 3)) / 3 := by
  have h := eulerCoeff_eq_sum_spinVar (1 : ZMod 3) x
  change eulerCoeff 3 1 x = _ at h
  rw [h, sum_zmod_three]
  have hm0 : -((0 : ZMod 3) * 1) = 0 := by decide
  have hm1 : -((1 : ZMod 3) * 1) = 2 := by decide
  have hm2 : -((2 : ZMod 3) * 1) = 1 := by decide
  rw [hm0, hm1, hm2, spinVar_zero, one_mul, mul_one, (mul_spinVar_q_three x).1,
    (mul_spinVar_q_three x).2, spinVar_q_three_eq_neg_exp.2, spinVar_q_three_eq_neg_exp.1]
  have hexp1 : -Complex.exp ((Real.pi / 3 : ℂ) * Complex.I) *
      Complex.exp (-x / 2 + (Real.sqrt 3 / 2 * x) * Complex.I) =
      -Complex.exp (-x / 2) *
        Complex.exp ((Real.sqrt 3 / 2 * x + Real.pi / 3) * Complex.I) := by
    simp only [neg_mul, ← Complex.exp_add]; congr 2; ring
  have hexp2 : -Complex.exp (-((Real.pi / 3 : ℂ) * Complex.I)) *
      Complex.exp (-x / 2 + (-(Real.sqrt 3 / 2 * x)) * Complex.I) =
      -Complex.exp (-x / 2) *
        Complex.exp (-(Real.sqrt 3 / 2 * x + Real.pi / 3) * Complex.I) := by
    simp only [neg_mul, ← Complex.exp_add]; congr 2; ring
  rw [hexp1, hexp2, Complex.cos]; ring

/-- Closed-form expression for the $q = 3$ generalized Euler coefficient $c_2(x)$:
$c_2(x) = \frac{1}{3}\left[e^x -
2e^{-x/2}\cos\left(\frac{\sqrt{3}}{2}x - \frac{\pi}{3}\right)\right]$. -/
theorem eulerCoeff_three_two (x : ℂ) :
    eulerCoeff 3 2 x =
      (Complex.exp x -
        2 * Complex.exp (-x / 2) * Complex.cos (Real.sqrt 3 / 2 * x - Real.pi / 3)) / 3 := by
  have h := eulerCoeff_eq_sum_spinVar (2 : ZMod 3) x
  change eulerCoeff 3 2 x = _ at h
  rw [h, sum_zmod_three]
  have hm0 : -((0 : ZMod 3) * 2) = 0 := by decide
  have hm1 : -((1 : ZMod 3) * 2) = 1 := by decide
  have hm2 : -((2 : ZMod 3) * 2) = 2 := by decide
  rw [hm0, hm1, hm2, spinVar_zero, one_mul, mul_one, (mul_spinVar_q_three x).1,
    (mul_spinVar_q_three x).2, spinVar_q_three_eq_neg_exp.1, spinVar_q_three_eq_neg_exp.2]
  have hexp1 : -Complex.exp (-((Real.pi / 3 : ℂ) * Complex.I)) *
      Complex.exp (-x / 2 + (Real.sqrt 3 / 2 * x) * Complex.I) =
      -Complex.exp (-x / 2) *
        Complex.exp ((Real.sqrt 3 / 2 * x - Real.pi / 3) * Complex.I) := by
    simp only [neg_mul, ← Complex.exp_add]; congr 2; ring
  have hexp2 : -Complex.exp ((Real.pi / 3 : ℂ) * Complex.I) *
      Complex.exp (-x / 2 + (-(Real.sqrt 3 / 2 * x)) * Complex.I) =
      -Complex.exp (-x / 2) *
        Complex.exp (-(Real.sqrt 3 / 2 * x - Real.pi / 3) * Complex.I) := by
    simp only [neg_mul, ← Complex.exp_add]; congr 2; ring
  rw [hexp1, hexp2, Complex.cos]; ring

/-- At $x = 0$, $c_1(0) = 0$ for $q = 3$, whereas the sign-uncorrected expression with
$+2e^{-x/2}\cos(\frac{\sqrt{3}}{2}x + \frac{\pi}{3})$ evaluates to $2/3 \neq 0$. -/
theorem eulerCoeff_three_one_zero_discrepancy :
    eulerCoeff 3 1 0 = 0 ∧
      (Complex.exp (0 : ℂ) + 2 * Complex.exp (-(0 : ℂ) / 2) *
        Complex.cos (Real.sqrt 3 / 2 * (0 : ℂ) + Real.pi / 3)) / 3 = (2 : ℂ) / 3 := by
  refine ⟨by simp, ?_⟩
  have hcast : (Real.pi / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) := by push_cast; rfl
  simp only [mul_zero, zero_add, neg_zero, zero_div, Complex.exp_zero, mul_one]
  rw [hcast, ← Complex.ofReal_cos, Real.cos_pi_div_three]; push_cast; ring

/-! ### Section 3.2 & Appendices B.2–B.3: Self-conjugate and conjugate-pair coefficients -/

/-- The self-conjugate operator coefficient $A_r(x)$ for $r \in \mathbb{Z}/2\mathbb{Z}$, equal to
$\cosh(x)$ for $r = 0$ and $\sinh(x)$ for $r = 1$. -/
noncomputable def coeffA (_q : ℕ) (r : ZMod 2) (x : ℂ) : ℂ :=
  if r = 0 then Complex.cosh x else Complex.sinh x

theorem coeffA_def (q : ℕ) (r : ZMod 2) (x : ℂ) :
    coeffA q r x = if r = 0 then Complex.cosh x else Complex.sinh x := by rfl

@[simp] theorem coeffA_zero (q : ℕ) (x : ℂ) : coeffA q 0 x = Complex.cosh x := by simp [coeffA]

@[simp] theorem coeffA_one (q : ℕ) (x : ℂ) : coeffA q 1 x = Complex.sinh x := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [coeffA, h10]

private theorem sum_zmod_val {q : ℕ} [NeZero q] (f : ℕ → ℂ) :
    (∑ r : ZMod q, f r.val) = ∑ r ∈ Finset.range q, f r :=
  Finset.sum_bij (fun (r : ZMod q) _ ↦ r.val) (fun r _ ↦ Finset.mem_range.mpr (ZMod.val_lt r))
    (fun _ _ _ _ h ↦ ZMod.val_injective q h)
    (fun b hb ↦ ⟨(b : ZMod q), Finset.mem_univ _,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩) (fun _ _ ↦ rfl)

private theorem sum_range_two_mul (m : ℕ) (f : ℕ → ℂ) :
    (∑ r ∈ Finset.range (2 * m), f r) =
      (∑ k ∈ Finset.range m, f (2 * k)) + (∑ k ∈ Finset.range m, f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]; ring

private theorem sum_eulerCoeff_even_and_odd {q : ℕ} [NeZero q] (hq : Even q) (x : ℂ) :
    (∑ k ∈ Finset.range (q / 2), eulerCoeff q (2 * k) x) = Complex.cosh x ∧
      (∑ k ∈ Finset.range (q / 2), eulerCoeff q (2 * k + 1) x) = Complex.sinh x := by
  have hrange : Finset.range q = Finset.range (2 * (q / 2)) :=
    congrArg Finset.range (Nat.mul_div_cancel' (even_iff_two_dvd.mp hq)).symm
  have h1 := generalized_euler_formula (q := q) x (ζ := 1) (one_pow q)
  have h2 := generalized_euler_formula (q := q) x (ζ := -1) (hq.neg_one_pow)
  simp only [mul_one, one_pow, mul_neg] at h1 h2
  rw [sum_zmod_val (fun r ↦ eulerCoeff q r x), hrange, sum_range_two_mul] at h1
  rw [sum_zmod_val (fun r ↦ eulerCoeff q r x * (-1 : ℂ) ^ r), hrange, sum_range_two_mul] at h2
  have heven : (∑ k ∈ Finset.range (q / 2), eulerCoeff q (2 * k) x * (-1 : ℂ) ^ (2 * k)) =
      ∑ k ∈ Finset.range (q / 2), eulerCoeff q (2 * k) x :=
    Finset.sum_congr rfl fun k _ ↦ by rw [pow_mul, neg_one_sq, one_pow, mul_one]
  have hodd : (∑ k ∈ Finset.range (q / 2), eulerCoeff q (2 * k + 1) x * (-1 : ℂ) ^ (2 * k + 1)) =
      -∑ k ∈ Finset.range (q / 2), eulerCoeff q (2 * k + 1) x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, mul_neg_one]
  rw [heven, hodd] at h2; rw [Complex.cosh, Complex.sinh]
  exact ⟨by linear_combination -(h1 + h2) / 2, by linear_combination -(h1 - h2) / 2⟩

/-- For even $q \ge 2$, $\sum_{k=0}^{q/2 - 1} c_{2k}(x) = \cosh(x)$. -/
theorem sum_eulerCoeff_even {q : ℕ} [NeZero q] (hq : Even q) (x : ℂ) :
    (∑ k ∈ Finset.range (q / 2), eulerCoeff q (2 * k) x) = Complex.cosh x :=
  (sum_eulerCoeff_even_and_odd hq x).1

/-- For even $q \ge 2$, $\sum_{k=0}^{q/2 - 1} c_{2k+1}(x) = \sinh(x)$. -/
theorem sum_eulerCoeff_odd {q : ℕ} [NeZero q] (hq : Even q) (x : ℂ) :
    (∑ k ∈ Finset.range (q / 2), eulerCoeff q (2 * k + 1) x) = Complex.sinh x :=
  (sum_eulerCoeff_even_and_odd hq x).2

/-- For any self-conjugate interaction vector $-\boldsymbol{\mu} = \boldsymbol{\mu}$,
$\exp(x\,\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})) =
\sum_{r \in \mathbb{Z}/2\mathbb{Z}} A_r(x)\,\phi^{r\boldsymbol{\mu}}(\boldsymbol{\alpha})$. -/
theorem exp_selfConj_spinOp_eq_sum_coeffA {q n : ℕ} [NeZero q] (x : ℂ)
    {μ : InteractionVec q n} (hμ : -μ = μ) (α : ColorState q n) :
    Complex.exp (x * spinOp μ α) =
      ∑ r : ZMod 2, coeffA q r x * spinOp (r.val • μ) α := by
  have hsq : (spinOp μ α) ^ 2 = 1 := by
    rw [← spinOp_nsmul, two_nsmul, ← sub_neg_eq_add, hμ, sub_self, spinOp_zero]
  rw [generalized_euler_formula (q := 2) x hsq, sum_zmod_two, sum_zmod_two]
  change eulerCoeff 2 0 x * (spinOp μ α) ^ 0 + eulerCoeff 2 1 x * (spinOp μ α) ^ 1 =
    coeffA q 0 x * spinOp ((0 : ℕ) • μ) α + coeffA q 1 x * spinOp ((1 : ℕ) • μ) α
  simp

/-- The conjugate-pair expansion coefficient
$B_r(x) = \sum_{m \in \mathbb{Z}/q\mathbb{Z}} c_m(x)\,c_{(m - r) \bmod q}(x^*)$. -/
noncomputable def coeffB (q : ℕ) [NeZero q] (r : ZMod q) (x : ℂ) : ℂ :=
  ∑ m : ZMod q, eulerCoeff q m.val x * eulerCoeff q (m - r).val (starRingEnd ℂ x)

theorem coeffB_def (q : ℕ) [NeZero q] (r : ZMod q) (x : ℂ) :
    coeffB q r x =
      ∑ m : ZMod q, eulerCoeff q m.val x * eulerCoeff q (m - r).val (starRingEnd ℂ x) := by rfl

/-- At $r = 0$, $B_0(x) = \sum_{m=0}^{q-1} \|c_m(x)\|^2$. -/
theorem coeffB_zero_eq_sum_normSq {q : ℕ} [NeZero q] (x : ℂ) :
    coeffB q 0 x = ∑ m : ZMod q, ((‖eulerCoeff q m.val x‖ ^ 2 : ℝ) : ℂ) :=
  Finset.sum_congr rfl fun _ _ ↦ by
    rw [sub_zero, eulerCoeff_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Generalized Euler-like formula for a conjugate pair of spin operators
$(\boldsymbol{\mu}, -\boldsymbol{\mu})$. -/
theorem exp_conjPair_spinOp_eq_sum_coeffB {q n : ℕ} [NeZero q] (x : ℂ)
    (μ : InteractionVec q n) (α : ColorState q n) :
    Complex.exp (x * spinOp μ α + starRingEnd ℂ x * spinOp (-μ) α) =
      ∑ r : ZMod q, coeffB q r x * spinOp (r • μ) α := by
  rw [Complex.exp_add, exp_mul_spinOp_eq_sum_eulerCoeff, exp_mul_spinOp_eq_sum_eulerCoeff,
    Finset.sum_mul]
  have hstep : (∑ m : ZMod q, eulerCoeff q m.val x * spinOp (m • μ) α *
      ∑ k : ZMod q, eulerCoeff q k.val (starRingEnd ℂ x) * spinOp (k • -μ) α) =
      ∑ m : ZMod q, ∑ r : ZMod q, eulerCoeff q m.val x *
        eulerCoeff q (m - r).val (starRingEnd ℂ x) * spinOp (r • μ) α := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.subLeft m)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp [Equiv.subLeft]
    have hspin : spinOp (m • μ) α * spinOp ((m - r) • -μ) α = spinOp (r • μ) α := by
      rw [← spinOp_add, smul_neg, ← sub_eq_add_neg, ← sub_smul, sub_sub_cancel]
    rw [← hspin]; ring
  rw [hstep, Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_mul]; rfl

/-! ### Section 3.3.3: Operator additive order and self-loop-grouped coefficients -/

/-- The additive order $\eta_{\boldsymbol{\mu}} \in \{1, \dots, q\}$ of an interaction vector
$\boldsymbol{\mu} \in (\mathbb{Z}/q\mathbb{Z})^n$. -/
noncomputable def opOrder {q n : ℕ} (μ : InteractionVec q n) : ℕ := addOrderOf μ

theorem opOrder_def {q n : ℕ} (μ : InteractionVec q n) : opOrder μ = addOrderOf μ := by rfl

/-- Scalar multiplication of $\boldsymbol{\mu}$ by its additive order $\eta_{\boldsymbol{\mu}}$
yields $\boldsymbol{0}$. -/
theorem opOrder_nsmul_eq_zero {q n : ℕ} (μ : InteractionVec q n) :
    opOrder μ • μ = 0 := addOrderOf_nsmul_eq_zero μ

/-- The additive order $\eta_{\boldsymbol{\mu}}$ of any interaction vector divides $q$. -/
theorem opOrder_dvd_q {q n : ℕ} (μ : InteractionVec q n) : opOrder μ ∣ q :=
  addOrderOf_dvd_of_nsmul_eq_zero (by ext j; simp [nsmul_eq_mul])

/-- For $q \ge 1$, the additive order $\eta_{\boldsymbol{\mu}}$ is strictly positive. -/
theorem opOrder_pos {q n : ℕ} [NeZero q] (μ : InteractionVec q n) : 0 < opOrder μ :=
  Nat.pos_of_dvd_of_pos (opOrder_dvd_q μ) (Nat.pos_of_ne_zero (NeZero.ne q))

instance instNeZeroOpOrder {q n : ℕ} [NeZero q] (μ : InteractionVec q n) :
    NeZero (opOrder μ) := ⟨ne_of_gt (opOrder_pos μ)⟩

/-- For $q \ge 1$, $1 \le \eta_{\boldsymbol{\mu}} \le q$. -/
theorem opOrder_le_q {q n : ℕ} [NeZero q] (μ : InteractionVec q n) : opOrder μ ≤ q :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (opOrder_dvd_q μ)

/-- Raising the spin operator $\phi^{\boldsymbol{\mu}}(\boldsymbol{\alpha})$ to the power
$\eta_{\boldsymbol{\mu}} = \mathrm{opOrder}(\boldsymbol{\mu})$ yields $1$. -/
@[simp] theorem spinOp_pow_opOrder {q n : ℕ} [NeZero q] (μ : InteractionVec q n)
    (α : ColorState q n) : (spinOp μ α) ^ opOrder μ = 1 := by
  rw [← spinOp_nsmul, opOrder_nsmul_eq_zero, spinOp_zero]

/-- The self-loop-grouped conjugate-pair coefficient
$C^\eta_{r'}(x) = \sum_{k=0}^{(q/\eta)-1} B_{k\eta + r'}(x)$. -/
noncomputable def coeffC (q : ℕ) [NeZero q] (η r' : ℕ) (x : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (q / η), coeffB q ((k * η + r' : ℕ) : ZMod q) x

theorem coeffC_def (q : ℕ) [NeZero q] (η r' : ℕ) (x : ℂ) :
    coeffC q η r' x =
      ∑ k ∈ Finset.range (q / η), coeffB q ((k * η + r' : ℕ) : ZMod q) x := by rfl

/-- When $\eta = q$, $C^q_{r'}(x) = B_{r'}(x)$. -/
@[simp] theorem coeffC_self {q : ℕ} [NeZero q] (r' : ℕ) (x : ℂ) :
    coeffC q q r' x = coeffB q (r' : ZMod q) x := by
  unfold coeffC; rw [Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne q)), Finset.sum_range_one]; simp

private theorem sum_range_mul_add (m η : ℕ) (f : ℕ → ℂ) :
    (∑ r ∈ Finset.range (m * η), f r) =
      ∑ r' ∈ Finset.range η, ∑ k ∈ Finset.range m, f (k * η + r') := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r' _ ↦ by rw [Finset.sum_range_succ]

/-- Self-loop reduction of the conjugate-pair Euler formula when $\eta \mid q$ and
$\eta\boldsymbol{\mu} = \boldsymbol{0}$. -/
theorem exp_conjPair_spinOp_eq_sum_coeffC {q n : ℕ} [NeZero q] (x : ℂ)
    (μ : InteractionVec q n) (α : ColorState q n) {η : ℕ}
    (hη_dvd : η ∣ q) (hη_mu : η • μ = 0) :
    Complex.exp (x * spinOp μ α + starRingEnd ℂ x * spinOp (-μ) α) =
      ∑ r' ∈ Finset.range η, coeffC q η r' x * spinOp (r' • μ) α := by
  rw [exp_conjPair_spinOp_eq_sum_coeffB]
  have hval : (∑ r : ZMod q, coeffB q r x * spinOp (r • μ) α) =
      ∑ r ∈ Finset.range q, coeffB q (r : ZMod q) x * spinOp (r • μ) α := by
    rw [← sum_zmod_val (fun r ↦ coeffB q (r : ZMod q) x * spinOp (r • μ) α)]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [ZMod.natCast_zmod_val, spinOp_zmod_smul, spinOp_nsmul]
  have hrange : Finset.range q = Finset.range ((q / η) * η) :=
    congrArg Finset.range (Nat.div_mul_cancel hη_dvd).symm
  rw [hval, hrange, sum_range_mul_add]
  refine Finset.sum_congr rfl fun r' _ ↦ ?_
  unfold coeffC; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; rw [add_nsmul, mul_nsmul', hη_mu, smul_zero, zero_add]

/-- Self-loop reduction of the conjugate-pair Euler formula indexed over
$r' \in \mathbb{Z}/\eta_{\boldsymbol{\mu}}\mathbb{Z}$. -/
theorem exp_conjPair_spinOp_eq_sum_coeffC_zmod {q n : ℕ} [NeZero q] (x : ℂ)
    (μ : InteractionVec q n) (α : ColorState q n) :
    Complex.exp (x * spinOp μ α + starRingEnd ℂ x * spinOp (-μ) α) =
      ∑ r' : ZMod (opOrder μ), coeffC q (opOrder μ) r'.val x * spinOp (r'.val • μ) α := by
  rw [exp_conjPair_spinOp_eq_sum_coeffC x μ α (opOrder_dvd_q μ) (opOrder_nsmul_eq_zero μ)]
  exact (sum_zmod_val (fun r' ↦ coeffC q (opOrder μ) r' x * spinOp (r' • μ) α)).symm

end Papers.arxiv_2606_03429
