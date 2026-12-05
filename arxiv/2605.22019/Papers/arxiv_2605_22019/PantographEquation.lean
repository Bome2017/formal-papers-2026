module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Bhalekar, "Stability Analysis of
   Pantograph Delay Differential Equations", arXiv:2605.22019, https://arxiv.org/abs/2605.22019.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Scalar Pantograph Equation, Power-Series Solution, Uniqueness, and Stability Predicates

Formalization of the scalar pantograph delay differential equation $\dot{x}(t) = a x(t) + b x(qt)$,
its explicit power-series solution, uniqueness on $[0, \infty)$ for $0 \le q \le 1$, the
exponential ansatz obstruction, and canonical Lyapunov/asymptotic stability and instability
predicates.

## Main declarations

- **Pantograph solution predicates**: `Pantograph.IsPantographSol`,
  `Pantograph.isPantographSol_def`, `Pantograph.isPantographSol_iff`,
  `Pantograph.IsPantographSol.hasDerivWithinAt`, `Pantograph.IsPantographSol.continuousOn_Ici`,
  `Pantograph.isPantographSol_zero`, `Pantograph.IsPantographSol.add`,
  `Pantograph.IsPantographSol.smul`, `Pantograph.IsPantographSol.sub`,
  `Pantograph.IsGlobalPantographSol`, `Pantograph.isGlobalPantographSol_def`,
  `Pantograph.isGlobalPantographSol_iff`, `Pantograph.IsGlobalPantographSol.isPantographSol`.
- **Power-series representation and uniqueness**: `Pantograph.pantographProd`,
  `Pantograph.pantographCoeff`, `Pantograph.pantographSeries`,
  `Pantograph.abs_pantographProd_le`, `Pantograph.summable_pantographSeries`,
  `Pantograph.continuous_pantographSeries`, `Pantograph.hasDerivAt_pantographSeries`,
  `Pantograph.isGlobalPantographSol_smul_pantographSeries`,
  `Pantograph.isPantographSol_smul_pantographSeries`,
  `Pantograph.eqOn_pantographSeries_of_isPantographSol`,
  `Pantograph.isPantographSol_iff_eqOn_pantographSeries`.
- **Exponential ansatz obstruction**: `Pantograph.isPantographSol_exp_iff`.
- **Stability predicates and characterizations**: `Pantograph.IsLyapunovStable`,
  `Pantograph.IsAsympStable`, `Pantograph.IsUnstable`, `Pantograph.isLyapunovStable_iff_bddAbove`,
  `Pantograph.isUnstable_of_unbounded_series`, `Pantograph.isUnstable_of_tendsto_atTop`,
  `Pantograph.isAsympStable_iff_tendsto_zero`,
  `Pantograph.IsAsympStable.tendsto_zero_of_isPantographSol`,
  `Pantograph.isAsympStable_neg_one_zero`, `Pantograph.isUnstable_one_zero`.

## Source correspondence

- `main.tex` (`arXiv:2605.22019`):
  - Section 1, `\label{peq}` (lines 72–75): `Pantograph.IsPantographSol`,
    `Pantograph.IsGlobalPantographSol`.
  - Section 1, `\label{ssol}` (lines 76–79): `Pantograph.pantographProd`,
    `Pantograph.pantographCoeff`, `Pantograph.pantographSeries`,
    `Pantograph.isPantographSol_smul_pantographSeries`,
    `Pantograph.eqOn_pantographSeries_of_isPantographSol`.
  - Section 2.1 (lines 97–103): `Pantograph.isPantographSol_exp_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Pantograph

/-! ### 1. Pantograph Equation and Solution Predicates -/

section SolutionPredicates

/-- A function `x : ℝ → ℝ` solves the scalar pantograph equation
$\dot{x}(t) = a x(t) + b x(qt)$ on $[0, \infty)$ if it has the prescribed right/interior
derivative within $[0, \infty)$ at every $t \ge 0$. -/
def IsPantographSol (a b q : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, HasDerivWithinAt x (a * x t + b * x (q * t)) (Set.Ici 0) t

lemma isPantographSol_def (a b q : ℝ) (x : ℝ → ℝ) :
    IsPantographSol a b q x =
      ∀ t ≥ 0, HasDerivWithinAt x (a * x t + b * x (q * t)) (Set.Ici 0) t :=
  rfl

@[simp, grind =]
lemma isPantographSol_iff (a b q : ℝ) (x : ℝ → ℝ) :
    IsPantographSol a b q x ↔
      ∀ t ≥ 0, HasDerivWithinAt x (a * x t + b * x (q * t)) (Set.Ici 0) t :=
  Iff.rfl

/-- Unpack the derivative within $[0, \infty)$ for a solution of the pantograph equation at
$t \ge 0$. -/
lemma IsPantographSol.hasDerivWithinAt {a b q : ℝ} {x : ℝ → ℝ} (hx : IsPantographSol a b q x)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt x (a * x t + b * x (q * t)) (Set.Ici 0) t :=
  hx t ht

/-- Any solution of the pantograph equation on $[0, \infty)$ is continuous on $[0, \infty)$. -/
lemma IsPantographSol.continuousOn_Ici {a b q : ℝ} {x : ℝ → ℝ} (hx : IsPantographSol a b q x) :
    ContinuousOn x (Set.Ici 0) :=
  fun t ht ↦ (hx t ht).continuousWithinAt

/-- The zero function solves every homogeneous scalar pantograph equation on $[0, \infty)$. -/
lemma isPantographSol_zero (a b q : ℝ) : IsPantographSol a b q 0 := fun t _ ↦ by
  simpa only [Pi.zero_apply, mul_zero, add_zero] using
    (hasDerivWithinAt_zero (𝕜 := ℝ) (F := ℝ) (s := Set.Ici 0) (x := t))

/-- Sum of two solutions to the same pantograph equation on $[0, \infty)$. -/
lemma IsPantographSol.add {a b q : ℝ} {x y : ℝ → ℝ} (hx : IsPantographSol a b q x)
    (hy : IsPantographSol a b q y) : IsPantographSol a b q (x + y) := fun t ht ↦ by
  simpa only [Pi.add_apply, mul_add, add_add_add_comm] using (hx t ht).add (hy t ht)

/-- Scalar multiple of a solution to the pantograph equation on $[0, \infty)$. -/
lemma IsPantographSol.smul {a b q : ℝ} {x : ℝ → ℝ} (hx : IsPantographSol a b q x) (c : ℝ) :
    IsPantographSol a b q (c • x) := fun t ht ↦ by
  have h := (hx t ht).const_smul c
  simpa only [Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm] using h

/-- Difference of two solutions to the same pantograph equation on $[0, \infty)$. -/
lemma IsPantographSol.sub {a b q : ℝ} {x y : ℝ → ℝ} (hx : IsPantographSol a b q x)
    (hy : IsPantographSol a b q y) : IsPantographSol a b q (x - y) := fun t ht ↦ by
  have h := (hx t ht).sub (hy t ht)
  simpa only [Pi.sub_apply, mul_sub, add_sub_add_comm] using h

/-- A function `x : ℝ → ℝ` is a global solution of the scalar pantograph equation
$\dot{x}(t) = a x(t) + b x(qt)$ if it is differentiable everywhere on $\mathbb{R}$ with the
prescribed derivative. -/
def IsGlobalPantographSol (a b q : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (a * x t + b * x (q * t)) t

lemma isGlobalPantographSol_def (a b q : ℝ) (x : ℝ → ℝ) :
    IsGlobalPantographSol a b q x = ∀ t : ℝ, HasDerivAt x (a * x t + b * x (q * t)) t :=
  rfl

@[simp, grind =]
lemma isGlobalPantographSol_iff (a b q : ℝ) (x : ℝ → ℝ) :
    IsGlobalPantographSol a b q x ↔ ∀ t : ℝ, HasDerivAt x (a * x t + b * x (q * t)) t :=
  Iff.rfl

/-- Restrict a global pantograph solution on $\mathbb{R}$ to a solution on $[0, \infty)$. -/
lemma IsGlobalPantographSol.isPantographSol {a b q : ℝ} {x : ℝ → ℝ}
    (hx : IsGlobalPantographSol a b q x) : IsPantographSol a b q x :=
  fun t _ ↦ (hx t).hasDerivWithinAt

end SolutionPredicates

/-! ### 2. Power-Series Representation and Uniqueness on `[0, ∞)` -/

section PowerSeries

/-- Product factor $\prod_{j=0}^{n-1} (a + b q^j)$ in the pantograph power-series coefficients. -/
noncomputable def pantographProd (a b q : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (a + b * q ^ j)

lemma pantographProd_def (a b q : ℝ) (n : ℕ) :
    pantographProd a b q n = ∏ j ∈ Finset.range n, (a + b * q ^ j) :=
  rfl

@[simp, grind =]
lemma pantographProd_zero (a b q : ℝ) : pantographProd a b q 0 = 1 := by
  simp [pantographProd]

@[simp, grind =]
lemma pantographProd_succ (a b q : ℝ) (n : ℕ) :
    pantographProd a b q (n + 1) = pantographProd a b q n * (a + b * q ^ n) := by
  simp [pantographProd, Finset.prod_range_succ]

/-- For $|q| \le 1$, each product factor satisfies
$\left|\prod_{j=0}^{n-1} (a + b q^j)\right| \le (|a| + |b|)^n$. -/
theorem abs_pantographProd_le {a b q : ℝ} (hq : |q| ≤ 1) (n : ℕ) :
    |pantographProd a b q n| ≤ (|a| + |b|) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pantographProd_succ, abs_mul, pow_succ]
    have hqpow : |q ^ n| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg q) hq
    have hfac : |a + b * q ^ n| ≤ |a| + |b| := by
      calc |a + b * q ^ n|
          ≤ |a| + |b * q ^ n| := abs_add_le a (b * q ^ n)
        _ = |a| + |b| * |q ^ n| := by rw [abs_mul]
        _ ≤ |a| + |b| * 1 := by gcongr
        _ = |a| + |b| := by rw [mul_one]
    exact mul_le_mul ih hfac (abs_nonneg _) (pow_nonneg (by positivity) n)

/-- Power-series coefficient $\frac{1}{n!} \prod_{j=0}^{n-1} (a + b q^j)$ of the pantograph
solution. -/
noncomputable def pantographCoeff (a b q : ℝ) (n : ℕ) : ℝ :=
  pantographProd a b q n / (n.factorial : ℝ)

lemma pantographCoeff_def (a b q : ℝ) (n : ℕ) :
    pantographCoeff a b q n = pantographProd a b q n / (n.factorial : ℝ) :=
  rfl

@[simp, grind =]
lemma pantographCoeff_zero (a b q : ℝ) : pantographCoeff a b q 0 = 1 := by
  simp [pantographCoeff]

@[simp, grind =]
lemma pantographCoeff_succ (a b q : ℝ) (n : ℕ) :
    pantographCoeff a b q (n + 1) =
      pantographCoeff a b q n * (a + b * q ^ n) / ((n : ℝ) + 1) := by
  rw [pantographCoeff_def, pantographCoeff_def, pantographProd_succ, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ]
  have h1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h1, h2]

private lemma abs_pantographCoeff_le {a b q : ℝ} (hq : |q| ≤ 1) (n : ℕ) :
    |pantographCoeff a b q n| ≤ (|a| + |b|) ^ n / (n.factorial : ℝ) := by
  rw [pantographCoeff_def, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_pantographProd_le hq n) (Nat.cast_nonneg _)

/-- Canonical power-series solution
$\sum_{n=0}^{\infty} \frac{t^n}{n!} \prod_{j=0}^{n-1} (a + b q^j)$ of the scalar pantograph
equation with initial value $1$ at $t = 0$. -/
noncomputable def pantographSeries (a b q t : ℝ) : ℝ :=
  ∑' n : ℕ, pantographCoeff a b q n * t ^ n

lemma pantographSeries_def (a b q : ℝ) :
    pantographSeries a b q = fun t ↦ ∑' n : ℕ, pantographCoeff a b q n * t ^ n :=
  rfl

lemma pantographSeries_apply (a b q t : ℝ) :
    pantographSeries a b q t = ∑' n : ℕ, pantographCoeff a b q n * t ^ n :=
  rfl

@[simp, grind =]
lemma pantographSeries_zero (a b q : ℝ) : pantographSeries a b q 0 = 1 := by
  have hterm : (fun n : ℕ ↦ pantographCoeff a b q n * (0 : ℝ) ^ n) =
      fun n ↦ if n = 0 then (1 : ℝ) else 0 := by
    ext n
    cases n with
    | zero => simp
    | succ k => simp
  rw [pantographSeries_apply, hterm, tsum_ite_eq]

/-- For $|q| \le 1$, the pantograph series converges absolutely at every $t \in \mathbb{R}$. -/
theorem summable_pantographSeries {a b q : ℝ} (hq : |q| ≤ 1) (t : ℝ) :
    Summable fun n : ℕ ↦ pantographCoeff a b q n * t ^ n := by
  refine .of_norm_bounded (Real.summable_pow_div_factorial ((|a| + |b|) * |t|)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
  calc |pantographCoeff a b q n| * |t| ^ n
      ≤ ((|a| + |b|) ^ n / (n.factorial : ℝ)) * |t| ^ n :=
        mul_le_mul_of_nonneg_right (abs_pantographCoeff_le hq n) (pow_nonneg (abs_nonneg t) n)
    _ = (|a| + |b|) ^ n * |t| ^ n / (n.factorial : ℝ) := div_mul_eq_mul_div _ _ _

private noncomputable def pantographTermDeriv (a b q : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  Nat.casesOn n 0 fun k ↦ pantographCoeff a b q k * (a + b * q ^ k) * y ^ k

private lemma hasDerivAt_pantographTerm (a b q : ℝ) (n : ℕ) (y : ℝ) :
    HasDerivAt (fun z ↦ pantographCoeff a b q n * z ^ n) (pantographTermDeriv a b q n y) y := by
  cases n with
  | zero => simpa [pantographTermDeriv] using hasDerivAt_const y (1 : ℝ)
  | succ k =>
    have hp := (hasDerivAt_pow (k + 1) y).const_mul (pantographCoeff a b q (k + 1))
    convert hp using 1
    rw [pantographTermDeriv, pantographCoeff_succ]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
    field_simp [hk1]

private lemma norm_pantographTermDeriv_le {a b q R : ℝ} (hq : |q| ≤ 1)
    {y : ℝ} (hy : |y| ≤ R) (n : ℕ) :
    ‖pantographTermDeriv a b q n y‖ ≤
      Nat.casesOn n 0 fun k ↦
        (|a| + |b|) * (((|a| + |b|) * R) ^ k / (k.factorial : ℝ)) := by
  cases n with
  | zero => simp [pantographTermDeriv]
  | succ k =>
    dsimp only [pantographTermDeriv]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    have hqpow : |q ^ k| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg q) hq
    have hfac : |a + b * q ^ k| ≤ |a| + |b| := by
      calc |a + b * q ^ k|
          ≤ |a| + |b * q ^ k| := abs_add_le a (b * q ^ k)
        _ = |a| + |b| * |q ^ k| := by rw [abs_mul]
        _ ≤ |a| + |b| * 1 := by gcongr
        _ = |a| + |b| := by rw [mul_one]
    have hc := abs_pantographCoeff_le (a := a) (b := b) hq k
    have hyk : |y| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg y) hy k
    have h1 : |pantographCoeff a b q k| * |a + b * q ^ k| * |y| ^ k ≤
        ((|a| + |b|) ^ k / (k.factorial : ℝ)) * (|a| + |b|) * R ^ k :=
      mul_le_mul (mul_le_mul hc hfac (abs_nonneg _) (by positivity)) hyk
        (pow_nonneg (abs_nonneg y) k) (by positivity)
    exact h1.trans_eq (by rw [mul_pow]; ring)

/-- For $|q| \le 1$, `pantographSeries a b q` is differentiable everywhere on $\mathbb{R}$ and
solves the scalar pantograph equation $\dot{x}(t) = a x(t) + b x(qt)$. -/
theorem hasDerivAt_pantographSeries {a b q : ℝ} (hq : |q| ≤ 1) (t : ℝ) :
    HasDerivAt (pantographSeries a b q)
      (a * pantographSeries a b q t + b * pantographSeries a b q (q * t)) t := by
  let R : ℝ := |t| + 1
  let u : ℕ → ℝ := fun n ↦
    Nat.casesOn n 0 fun k ↦ (|a| + |b|) * (((|a| + |b|) * R) ^ k / (k.factorial : ℝ))
  have hu_succ : Summable fun k : ℕ ↦ u (k + 1) :=
    (Real.summable_pow_div_factorial ((|a| + |b|) * R)).mul_left (|a| + |b|)
  have hu : Summable u := (summable_nat_add_iff 1).mp hu_succ
  have ht_mem : t ∈ Set.Ioo (-R) R := by
    dsimp only [R]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le t]
    · linarith [le_abs_self t]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := by
    dsimp only [R]
    exact ⟨by linarith [abs_nonneg t], by positivity⟩
  have hbound : ∀ n y, y ∈ Set.Ioo (-R) R → ‖pantographTermDeriv a b q n y‖ ≤ u n := by
    intro n y hy
    have hyR : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    exact norm_pantographTermDeriv_le hq hyR n
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun n y _ ↦ hasDerivAt_pantographTerm a b q n y) hbound h0_mem
    (summable_pantographSeries hq 0) ht_mem
  have hsum_deriv : Summable fun n : ℕ ↦ pantographTermDeriv a b q n t :=
    .of_norm_bounded hu fun n ↦ hbound n t ht_mem
  have htsum_eq : (∑' n : ℕ, pantographTermDeriv a b q n t) =
      a * pantographSeries a b q t + b * pantographSeries a b q (q * t) := by
    rw [hsum_deriv.tsum_eq_zero_add]
    have h0 : pantographTermDeriv a b q 0 t = 0 := rfl
    have hsplit : (fun k : ℕ ↦ pantographTermDeriv a b q (k + 1) t) =
        fun k : ℕ ↦
          a * (pantographCoeff a b q k * t ^ k) + b * (pantographCoeff a b q k * (q * t) ^ k) := by
      ext k
      dsimp only [pantographTermDeriv]
      rw [mul_pow]
      ring
    have ha_sum : Summable fun k : ℕ ↦ a * (pantographCoeff a b q k * t ^ k) :=
      (summable_pantographSeries hq t).mul_left a
    have hb_sum : Summable fun k : ℕ ↦ b * (pantographCoeff a b q k * (q * t) ^ k) :=
      (summable_pantographSeries hq (q * t)).mul_left b
    rw [h0, zero_add, hsplit, ha_sum.tsum_add hb_sum, tsum_mul_left, tsum_mul_left]
    rfl
  simpa only [pantographSeries_def, htsum_eq] using hderiv

/-- For $|q| \le 1$, `pantographSeries a b q` is continuous on $\mathbb{R}$. -/
theorem continuous_pantographSeries {a b q : ℝ} (hq : |q| ≤ 1) :
    Continuous (pantographSeries a b q) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_pantographSeries hq t).continuousAt

/-- Every scalar multiple of `pantographSeries a b q` is a global solution of the pantograph
equation when $|q| \le 1$. -/
theorem isGlobalPantographSol_smul_pantographSeries {a b q : ℝ} (hq : |q| ≤ 1) (c : ℝ) :
    IsGlobalPantographSol a b q (fun t ↦ c * pantographSeries a b q t) := fun t ↦ by
  have hd := (hasDerivAt_pantographSeries (a := a) (b := b) hq t).const_mul c
  convert hd using 1
  ring

/-- Every scalar multiple of `pantographSeries a b q` is a solution on $[0, \infty)$ of the
pantograph equation when $|q| \le 1$. -/
theorem isPantographSol_smul_pantographSeries {a b q : ℝ} (hq : |q| ≤ 1) (c : ℝ) :
    IsPantographSol a b q (fun t ↦ c * pantographSeries a b q t) :=
  (isGlobalPantographSol_smul_pantographSeries hq c).isPantographSol

/-- **Uniqueness on $[0, \infty)$**: when $0 \le q \le 1$, every solution of the scalar pantograph
equation on $[0, \infty)$ coincides on $[0, \infty)$ with `x 0 * pantographSeries a b q t`. -/
theorem eqOn_pantographSeries_of_isPantographSol {a b q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {x : ℝ → ℝ} (hx : IsPantographSol a b q x) :
    ∀ t ≥ 0, x t = x 0 * pantographSeries a b q t := by
  have hq_abs : |q| ≤ 1 := abs_le.mpr ⟨by linarith, hq1⟩
  let y : ℝ → ℝ := fun s ↦ x s - x 0 * pantographSeries a b q s
  have hy_sol : IsPantographSol a b q y :=
    hx.sub (isPantographSol_smul_pantographSeries hq_abs (x 0))
  have hy0 : y 0 = 0 := by simp [y]
  intro t ht
  have hy_cont : ContinuousOn y (Set.Icc 0 t) :=
    hy_sol.continuousOn_Ici.mono Set.Icc_subset_Ici_self
  have hbdd : BddAbove ((fun s ↦ |y s|) '' Set.Icc 0 t) :=
    isCompact_Icc.bddAbove_image hy_cont.abs
  obtain ⟨K, hK⟩ := hbdd
  have hK_bound : ∀ s ∈ Set.Icc 0 t, |y s| ≤ K := fun s hs ↦ hK ⟨s, hs, rfl⟩
  have hK_nonneg : 0 ≤ K := (abs_nonneg (y 0)).trans (hK_bound 0 ⟨le_rfl, ht⟩)
  let L : ℝ := |a| + |b|
  have hL_nonneg : 0 ≤ L := by positivity
  have hint_deriv : ContinuousOn (fun s ↦ a * y s + b * y (q * s)) (Set.Icc 0 t) := by
    have hq_maps : MapsTo (fun s ↦ q * s) (Set.Icc 0 t) (Set.Icc 0 t) := fun s hs ↦
      ⟨mul_nonneg hq0 hs.1, (mul_le_of_le_one_left hs.1 hq1).trans hs.2⟩
    have hcomp := hy_cont.comp (continuous_const.mul continuous_id).continuousOn hq_maps
    exact (continuousOn_const.mul hy_cont).add (continuousOn_const.mul hcomp)
  have hftc : ∀ u ∈ Set.Icc 0 t, y u = ∫ s in (0 : ℝ)..u, (a * y s + b * y (q * s)) := by
    intro u hu
    have hsub : Set.Icc 0 u ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right hu.2
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 (hy_cont.mono hsub)
      (fun s hs ↦ (hy_sol.hasDerivWithinAt hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
      ((hint_deriv.mono hsub).intervalIntegrable_of_Icc hu.1)
    linarith [hres, hy0]
  have hind : ∀ n : ℕ, ∀ u ∈ Set.Icc 0 t, |y u| ≤ K * (L * u) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro u hu
      simpa using hK_bound u hu
    | succ n ih =>
      intro u hu
      have hsub : Set.Icc 0 u ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right hu.2
      rw [hftc u hu]
      have hnorm : |∫ s in (0 : ℝ)..u, (a * y s + b * y (q * s))| ≤
          ∫ s in (0 : ℝ)..u, |a * y s + b * y (q * s)| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm
            (f := fun s ↦ a * y s + b * y (q * s)) hu.1
      have hrhs_int : IntervalIntegrable
          (fun s ↦ (K * L ^ (n + 1) / (n.factorial : ℝ)) * s ^ n) volume 0 u :=
        ((continuous_const.mul (continuous_pow n)).continuousOn).intervalIntegrable_of_Icc hu.1
      have hlhs_int : IntervalIntegrable (fun s ↦ |a * y s + b * y (q * s)|) volume 0 u :=
        ((hint_deriv.mono hsub).abs).intervalIntegrable_of_Icc hu.1
      have hmono := intervalIntegral.integral_mono_on hu.1 hlhs_int hrhs_int fun s hs ↦ by
        have hs_mem : s ∈ Set.Icc 0 t := hsub hs
        have hqs_mem : q * s ∈ Set.Icc 0 t :=
          ⟨mul_nonneg hq0 hs.1, (mul_le_of_le_one_left hs.1 hq1).trans hs_mem.2⟩
        have hqs_le : q * s ≤ s := mul_le_of_le_one_left hs.1 hq1
        have h1 : |y s| ≤ K * (L * s) ^ n / (n.factorial : ℝ) := ih s hs_mem
        have h2 : |y (q * s)| ≤ K * (L * (q * s)) ^ n / (n.factorial : ℝ) := ih (q * s) hqs_mem
        have hLqs : 0 ≤ L * (q * s) := mul_nonneg hL_nonneg (mul_nonneg hq0 hs.1)
        have h2' : K * (L * (q * s)) ^ n / (n.factorial : ℝ) ≤
            K * (L * s) ^ n / (n.factorial : ℝ) := by
          gcongr
        calc |a * y s + b * y (q * s)|
            ≤ |a| * |y s| + |b| * |y (q * s)| :=
              (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ |a| * (K * (L * s) ^ n / (n.factorial : ℝ)) +
                |b| * (K * (L * s) ^ n / (n.factorial : ℝ)) := by
              gcongr
              exact h2.trans h2'
          _ = (K * L ^ (n + 1) / (n.factorial : ℝ)) * s ^ n := by
              rw [mul_pow, pow_succ]
              simp only [L]
              ring
      have hpow_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) u,
          HasDerivAt (fun z : ℝ ↦ z ^ (n + 1) / ((n : ℝ) + 1)) (s ^ n) s := by
        intro s _
        have hd := (hasDerivAt_pow (n + 1) s).div_const ((n : ℝ) + 1)
        convert hd using 1
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
        field_simp [hn1]
      have hint_s : ∫ s in (0 : ℝ)..u, s ^ n = u ^ (n + 1) / ((n : ℝ) + 1) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hpow_deriv
          ((continuous_pow n).intervalIntegrable 0 u)
        simpa only [zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero] using h
      have hint_pow : (∫ s in (0 : ℝ)..u, (K * L ^ (n + 1) / (n.factorial : ℝ)) * s ^ n) =
          K * (L * u) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [intervalIntegral.integral_const_mul, hint_s, mul_pow, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_succ]
        have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hfac_ne, hn1_ne]
      exact (hnorm.trans hmono).trans_eq hint_pow
  have htend : Tendsto (fun n : ℕ ↦ K * ((L * t) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (Real.summable_pow_div_factorial (L * t)).tendsto_atTop_zero.const_mul K
  have hle0 : |y t| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Eventually.of_forall fun n ↦ by
      simpa only [mul_div_assoc] using hind n t ⟨ht, le_rfl⟩)
  have hy_t : y t = 0 := abs_nonpos_iff.mp hle0
  exact sub_eq_zero.mp hy_t

/-- Characterization of pantograph solutions on $[0, \infty)$ for $0 \le q \le 1$ via the
power-series representation. -/
theorem isPantographSol_iff_eqOn_pantographSeries {a b q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {x : ℝ → ℝ} :
    IsPantographSol a b q x ↔ ∀ t ≥ 0, x t = x 0 * pantographSeries a b q t := by
  constructor
  · exact eqOn_pantographSeries_of_isPantographSol hq0 hq1
  · intro heq
    have hq_abs : |q| ≤ 1 := abs_le.mpr ⟨by linarith, hq1⟩
    have hsol := isPantographSol_smul_pantographSeries (a := a) (b := b) hq_abs (x 0)
    intro t ht
    have hqt : 0 ≤ q * t := mul_nonneg hq0 ht
    have hcongr : EqOn x (fun s ↦ x 0 * pantographSeries a b q s) (Set.Ici 0) :=
      fun s hs ↦ heq s hs
    have hd := (hsol.hasDerivWithinAt ht).congr hcongr (heq t ht)
    simpa only [← heq t ht, ← heq (q * t) hqt] using hd

end PowerSeries

/-! ### 3. Section 2.1 Exponential Ansatz Obstruction -/

section ExponentialAnsatz

/-- **Exponential ansatz obstruction**: for $0 < q < 1$, an exponential trial function
$t \mapsto e^{\lambda t}$ solves $\dot{x}(t) = a x(t) + b x(qt)$ on $[0, \infty)$ if and only if
either $b = 0$ and $\lambda = a$ (the undelayed ODE) or $a + b = 0$ and $\lambda = 0$
(constant solutions). -/
theorem isPantographSol_exp_iff {a b q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsPantographSol a b q (fun t ↦ Real.exp (lam * t)) ↔
      (b = 0 ∧ lam = a) ∨ (a + b = 0 ∧ lam = 0) := by
  constructor
  · intro hsol
    have hd_exp : ∀ t : ℝ,
        HasDerivWithinAt (fun s ↦ Real.exp (lam * s)) (lam * Real.exp (lam * t))
          (Set.Ici 0) t := by
      intro t
      have h := ((hasDerivAt_id t).const_mul lam).exp.hasDerivWithinAt (s := Set.Ici 0)
      simpa only [id_eq, mul_one, mul_comm (Real.exp (lam * t)) lam] using h
    have heq0 : lam = a + b := by
      have h0 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
        (hd_exp 0) (hsol.hasDerivWithinAt le_rfl)
      simpa only [mul_zero, Real.exp_zero, mul_one] using h0
    by_cases hlam : lam = 0
    · right
      exact ⟨by linarith, hlam⟩
    · left
      have hqinv_nonneg : 0 ≤ q⁻¹ := inv_nonneg.mpr hq0.le
      have hqinv : lam * Real.exp (lam * q⁻¹) =
          a * Real.exp (lam * q⁻¹) + b * Real.exp (lam * (q * q⁻¹)) :=
        (uniqueDiffOn_Ici (0 : ℝ) q⁻¹ hqinv_nonneg).eq_deriv _
          (hd_exp q⁻¹) (hsol.hasDerivWithinAt hqinv_nonneg)
      rw [mul_inv_cancel₀ hq0.ne', mul_one] at hqinv
      have hb_eq : b * Real.exp (lam * q⁻¹) = b * Real.exp lam := by
        have hdiff : (lam - a) * Real.exp (lam * q⁻¹) = b * Real.exp lam := by linarith
        rwa [show lam - a = b by linarith] at hdiff
      have hb0 : b = 0 := by
        by_contra hb
        have hexp : Real.exp (lam * q⁻¹) = Real.exp lam := mul_left_cancel₀ hb hb_eq
        have harg : lam * q⁻¹ = lam := Real.exp_injective hexp
        have hqi : q⁻¹ = 1 := by
          have : lam * q⁻¹ = lam * 1 := by simpa only [mul_one] using harg
          exact mul_left_cancel₀ hlam this
        have hq_eq : q = 1 := inv_eq_one.mp hqi
        linarith
      exact ⟨hb0, by linarith⟩
  · rintro (⟨hb0, hlam⟩ | ⟨hab, hlam⟩)
    · intro t _
      have h := ((hasDerivAt_id t).const_mul lam).exp.hasDerivWithinAt (s := Set.Ici 0)
      refine h.congr_deriv ?_
      rw [hb0, hlam]
      simp only [id_eq, mul_one, zero_mul, add_zero]
      ring
    · intro t _
      simp only [hlam, zero_mul, Real.exp_zero]
      have hconst := hasDerivWithinAt_const t (Set.Ici 0) (1 : ℝ)
      simpa only [mul_one, hab] using hconst

end ExponentialAnsatz

/-! ### 4. Stability and Instability Predicates -/

section Stability

/-- **Lyapunov stability** of the zero solution of the scalar pantograph equation
$\dot{x}(t) = a x(t) + b x(qt)$ on $[0, \infty)$: for every $\varepsilon > 0$, there exists
$\delta > 0$ such that $|x(0)| < \delta$ implies $|x(t)| < \varepsilon$ for all $t \ge 0$. -/
def IsLyapunovStable (a b q : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ℝ, IsPantographSol a b q x → |x 0| < δ → ∀ t ≥ 0, |x t| < ε

lemma isLyapunovStable_def (a b q : ℝ) :
    IsLyapunovStable a b q =
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ℝ, IsPantographSol a b q x → |x 0| < δ → ∀ t ≥ 0, |x t| < ε :=
  rfl

@[simp, grind =]
lemma isLyapunovStable_iff (a b q : ℝ) :
    IsLyapunovStable a b q ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ℝ, IsPantographSol a b q x → |x 0| < δ → ∀ t ≥ 0, |x t| < ε :=
  Iff.rfl

/-- **Asymptotic stability** of the zero solution of the scalar pantograph equation on
$[0, \infty)$: the zero solution is Lyapunov stable and attracts all solutions starting in some
neighborhood of $0$. -/
def IsAsympStable (a b q : ℝ) : Prop :=
  IsLyapunovStable a b q ∧
    ∃ δ > 0, ∀ x : ℝ → ℝ, IsPantographSol a b q x → |x 0| < δ → Tendsto x atTop (𝓝 0)

lemma isAsympStable_def (a b q : ℝ) :
    IsAsympStable a b q =
      (IsLyapunovStable a b q ∧
        ∃ δ > 0, ∀ x : ℝ → ℝ, IsPantographSol a b q x → |x 0| < δ → Tendsto x atTop (𝓝 0)) :=
  rfl

@[simp, grind =]
lemma isAsympStable_iff (a b q : ℝ) :
    IsAsympStable a b q ↔
      IsLyapunovStable a b q ∧
        ∃ δ > 0, ∀ x : ℝ → ℝ, IsPantographSol a b q x → |x 0| < δ → Tendsto x atTop (𝓝 0) :=
  Iff.rfl

/-- **Instability** of the zero solution of the scalar pantograph equation on $[0, \infty)$:
negation of Lyapunov stability. -/
def IsUnstable (a b q : ℝ) : Prop :=
  ¬ IsLyapunovStable a b q

lemma isUnstable_def (a b q : ℝ) :
    IsUnstable a b q = ¬ IsLyapunovStable a b q :=
  rfl

@[simp, grind =]
lemma isUnstable_iff (a b q : ℝ) :
    IsUnstable a b q ↔ ¬ IsLyapunovStable a b q :=
  Iff.rfl

/-- For $0 \le q \le 1$, the scalar pantograph equation is Lyapunov stable if and only if the
fundamental power-series solution is bounded on $[0, \infty)$. -/
theorem isLyapunovStable_iff_bddAbove {a b q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsLyapunovStable a b q ↔ BddAbove ((fun t ↦ |pantographSeries a b q t|) '' Set.Ici 0) := by
  have hq_abs : |q| ≤ 1 := abs_le.mpr ⟨by linarith, hq1⟩
  constructor
  · intro hstab
    obtain ⟨δ, hδ, hx⟩ := hstab 1 zero_lt_one
    have hsol := isPantographSol_smul_pantographSeries (a := a) (b := b) hq_abs (δ / 2)
    have hx0 : |(δ / 2) * pantographSeries a b q 0| < δ := by
      simp only [pantographSeries_zero, mul_one, abs_of_pos (half_pos hδ)]
      linarith
    have hbound := hx _ hsol hx0
    refine ⟨2 / δ, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hlt := hbound t ht
    rw [abs_mul, abs_of_pos (half_pos hδ)] at hlt
    have hdiv : |pantographSeries a b q t| < 1 / (δ / 2) := (lt_div_iff₀' (half_pos hδ)).mpr hlt
    linarith [show 1 / (δ / 2) = 2 / δ by ring]
  · rintro ⟨M, hM⟩ ε hε
    have hM1 : 1 ≤ M := by
      simpa only [pantographSeries_zero, abs_one] using hM ⟨0, le_rfl, rfl⟩
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    refine ⟨ε / M, div_pos hε hM_pos, fun x hx hx0 t ht ↦ ?_⟩
    rw [eqOn_pantographSeries_of_isPantographSol hq0 hq1 hx t ht, abs_mul]
    have hSt : |pantographSeries a b q t| ≤ M := hM ⟨t, ht, rfl⟩
    calc |x 0| * |pantographSeries a b q t|
        ≤ |x 0| * M := mul_le_mul_of_nonneg_left hSt (abs_nonneg _)
      _ < (ε / M) * M := mul_lt_mul_of_pos_right hx0 hM_pos
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'

/-- For $0 \le q \le 1$, unboundedness of `|pantographSeries a b q|` on $[0, \infty)$ implies
instability. -/
theorem isUnstable_of_unbounded_series {a b q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hunbdd : ∀ M : ℝ, ∃ t ≥ 0, M < |pantographSeries a b q t|) : IsUnstable a b q := by
  rw [isUnstable_iff, isLyapunovStable_iff_bddAbove hq0 hq1]
  rintro ⟨M, hM⟩
  obtain ⟨t, ht, hlt⟩ := hunbdd M
  exact not_le_of_gt hlt (hM ⟨t, ht, rfl⟩)

/-- For $0 \le q \le 1$, divergence of `pantographSeries a b q t` to $+\infty$ as $t \to \infty$
implies instability. -/
theorem isUnstable_of_tendsto_atTop {a b q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (htend : Tendsto (pantographSeries a b q) atTop atTop) : IsUnstable a b q := by
  refine isUnstable_of_unbounded_series hq0 hq1 fun M ↦ ?_
  obtain ⟨B, hB⟩ := tendsto_atTop_atTop.mp htend (M + 1)
  refine ⟨max B 0, le_max_right B 0, ?_⟩
  exact lt_of_lt_of_le (lt_add_one M) ((hB _ (le_max_left B 0)).trans (le_abs_self _))

private lemma tendsto_zero_of_tendsto_series {a b q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (htend : Tendsto (pantographSeries a b q) atTop (𝓝 0)) {x : ℝ → ℝ}
    (hx : IsPantographSol a b q x) : Tendsto x atTop (𝓝 0) := by
  have hev : (fun t ↦ x 0 * pantographSeries a b q t) =ᶠ[atTop] x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (eqOn_pantographSeries_of_isPantographSol hq0 hq1 hx t ht).symm
  have hlim : Tendsto (fun t ↦ x 0 * pantographSeries a b q t) atTop (𝓝 0) := by
    simpa only [mul_zero] using htend.const_mul (x 0)
  exact hlim.congr' hev

/-- For $0 \le q \le 1$, the scalar pantograph equation is asymptotically stable if and only if
`pantographSeries a b q t → 0` as $t \to \infty$. -/
theorem isAsympStable_iff_tendsto_zero {a b q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsAsympStable a b q ↔ Tendsto (pantographSeries a b q) atTop (𝓝 0) := by
  have hq_abs : |q| ≤ 1 := abs_le.mpr ⟨by linarith, hq1⟩
  constructor
  · rintro ⟨_, δ, hδ, hconv⟩
    have hsol := isPantographSol_smul_pantographSeries (a := a) (b := b) hq_abs (δ / 2)
    have hx0 : |(δ / 2) * pantographSeries a b q 0| < δ := by
      simp only [pantographSeries_zero, mul_one, abs_of_pos (half_pos hδ)]
      linarith
    have hlim := (hconv _ hsol hx0).const_mul (2 / δ)
    have heq : (fun t ↦ (2 / δ) * ((δ / 2) * pantographSeries a b q t)) =
        pantographSeries a b q := by
      ext t
      field_simp [hδ.ne']
    simpa only [heq, mul_zero] using hlim
  · intro htend
    refine ⟨(isLyapunovStable_iff_bddAbove hq0 hq1).mpr ?_, 1, zero_lt_one,
      fun x hx _ ↦ tendsto_zero_of_tendsto_series hq0 hq1 htend hx⟩
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
    let T' : ℝ := max T 0
    have hcont : ContinuousOn (fun t ↦ |pantographSeries a b q t|) (Set.Icc 0 T') :=
      (continuous_pantographSeries hq_abs).abs.continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
    refine ⟨max M 1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    by_cases htT : t ≤ T'
    · exact (hM ⟨t, ⟨ht, htT⟩, rfl⟩).trans (le_max_left _ _)
    · have hgt : T ≤ t := (le_max_left T 0).trans (le_of_not_ge htT)
      have hlt : |pantographSeries a b q t| < 1 := by
        simpa only [Real.dist_eq, sub_zero] using hT t hgt
      exact hlt.le.trans (le_max_right _ _)

/-- Under asymptotic stability with $0 \le q \le 1$, every solution of the scalar pantograph
equation on $[0, \infty)$ converges to $0$ as $t \to \infty$ (globally in initial data). -/
theorem IsAsympStable.tendsto_zero_of_isPantographSol {a b q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hstab : IsAsympStable a b q) {x : ℝ → ℝ} (hx : IsPantographSol a b q x) :
    Tendsto x atTop (𝓝 0) :=
  tendsto_zero_of_tendsto_series hq0 hq1 ((isAsympStable_iff_tendsto_zero hq0 hq1).mp hstab) hx

private lemma eqOn_exp_of_isPantographSol_zero {a q : ℝ} {x : ℝ → ℝ}
    (hx : IsPantographSol a 0 q x) : ∀ t ≥ 0, x t = x 0 * Real.exp (a * t) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-a * s) * x s
  have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := by
    intro s hs
    have he : HasDerivWithinAt (fun u ↦ Real.exp (-a * u)) (-a * Real.exp (-a * s))
        (Set.Ici 0) s := by
      have h := ((hasDerivAt_id s).const_mul (-a)).exp.hasDerivWithinAt (s := Set.Ici 0)
      simpa only [id_eq, mul_one, mul_comm (Real.exp (-a * s)) (-a)] using h
    have hx' : HasDerivWithinAt x (a * x s) (Set.Ici 0) s := by
      simpa only [zero_mul, add_zero] using hx.hasDerivWithinAt hs
    have hmul := he.mul hx'
    convert hmul using 1
    ring
  intro t ht
  have hlip := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hg_deriv
    (fun s _ ↦ by simp) (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht
  have hg_eq : g t = g 0 := by
    rw [zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at hlip
    exact hlip
  have h0 : g 0 = x 0 := by simp [g]
  calc x t = Real.exp (a * t) * g t := by
        dsimp only [g]
        rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    _ = x 0 * Real.exp (a * t) := by rw [hg_eq, h0, mul_comm]

/-- Concrete witness for asymptotic stability when $b = 0$ and $a = -1$. -/
theorem isAsympStable_neg_one_zero (q : ℝ) : IsAsympStable (-1) 0 q := by
  refine ⟨fun ε hε ↦ ⟨ε, hε, fun x hx hx0 t ht ↦ ?_⟩, 1, zero_lt_one, fun x hx _ ↦ ?_⟩
  · rw [eqOn_exp_of_isPantographSol_zero hx t ht, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-1 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact (mul_le_of_le_one_right (abs_nonneg _) hexp_le).trans_lt hx0
  · have hev : (fun t ↦ x 0 * Real.exp (-t)) =ᶠ[atTop] x := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simpa only [neg_one_mul] using (eqOn_exp_of_isPantographSol_zero hx t ht).symm
    have hlim : Tendsto (fun t ↦ x 0 * Real.exp (-t)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (x 0)
    exact hlim.congr' hev

/-- Concrete witness for instability when $b = 0$ and $a = 1$. -/
theorem isUnstable_one_zero (q : ℝ) : IsUnstable 1 0 q := by
  intro hstab
  obtain ⟨δ, hδ, hx⟩ := hstab 1 zero_lt_one
  let x : ℝ → ℝ := fun t ↦ (δ / 2) * Real.exp t
  have hx_sol : IsPantographSol 1 0 q x := fun t _ ↦ by
    have hd := (Real.hasDerivAt_exp t).const_mul (δ / 2)
    simpa only [x, one_mul, zero_mul, add_zero] using hd.hasDerivWithinAt (s := Set.Ici 0)
  have hx0 : |x 0| < δ := by
    simp only [x, Real.exp_zero, mul_one, abs_of_pos (half_pos hδ)]
    linarith
  have hlt := hx x hx_sol hx0 (2 / δ) (div_nonneg zero_le_two hδ.le)
  have hge : 1 + δ / 2 ≤ x (2 / δ) := by
    have hlin := Real.add_one_le_exp (2 / δ)
    have hmul := mul_le_mul_of_nonneg_left hlin (half_pos hδ).le
    have hid : (δ / 2) * (2 / δ + 1) = 1 + δ / 2 := by
      field_simp [hδ.ne']
    exact hid ▸ hmul
  have hle_abs : x (2 / δ) ≤ |x (2 / δ)| := le_abs_self _
  linarith

end Stability

end Pantograph
