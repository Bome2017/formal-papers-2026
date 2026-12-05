module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Luc Baril, José L. Ramírez, Samuel
   Ramírez, "Fibonacci Polyominoes: Refined Enumeration and Dyck-Path Bijections",
   arXiv:2609.30097, https://arxiv.org/abs/2609.30097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30097.GeneratingFunctions
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Area Specializations, Path Bijections, and Semiperimeter Asymptotics

This module formalizes Corollary 2.3 and Subsection 2.1 (Theorem 2.4, the north-east lattice-path
and `{1, 2}`-composition bijections, and Corollary 2.5) of Jean-Luc Baril, José L. Ramírez, and
Samuel Ramírez, *Fibonacci Polyominoes: Refined Enumeration and Dyck-Path Bijections*
(`arXiv:2609.30097`), under standard Lean axioms. Building on
`Papers.arxiv_2609_30097.GeneratingFunctions`, it proves:
- first-column height totals and limiting mean $(5 + \sqrt{5}) / 2$;
- area-horizontal-semiperimeter generating function $F(x, q) = q x / (1 - q - q^2 x)$, binomial
  count $a(n, m) = \binom{n - m}{m - 1}$, and explicit north-east path and $\{1, 2\}$-composition
  bijections;
- total semiperimeter generating function, Fibonacci closed form, and asymptotic mean
  $((5 + \sqrt{5}) / 10) n$.

## Main declarations
- `Papers.arxiv_2609_30097.totalFirstColHeight`, `Papers.arxiv_2609_30097.avgFirstColHeight`,
  `Papers.arxiv_2609_30097.totalFirstColHeight_eq`,
  `Papers.arxiv_2609_30097.tendsto_avgFirstColHeight`: sum and mean of first-column heights.
- `Papers.arxiv_2609_30097.fibPolysOfAreaXper`, `Papers.arxiv_2609_30097.fibAreaXperGF`,
  `Papers.arxiv_2609_30097.fibAreaXperGF_eq`, `Papers.arxiv_2609_30097.fibPolysOfAreaXper_card`,
  `Papers.arxiv_2609_30097.fibPolysOfAreaXperEquivNEPath`,
  `Papers.arxiv_2609_30097.fibPolysOfAreaEquivComposition`: area-column GF and bijections.
- `Papers.arxiv_2609_30097.totalSemiperimeter`, `Papers.arxiv_2609_30097.totalSemiperimeterGF`,
  `Papers.arxiv_2609_30097.totalSemiperimeterGF_eq`,
  `Papers.arxiv_2609_30097.five_mul_totalSemiperimeter_add_five`,
  `Papers.arxiv_2609_30097.totalSemiperimeter_eq_real`,
  `Papers.arxiv_2609_30097.tendsto_avgSemiperimeter_div_nat`: total and mean semiperimeter.

## Source correspondence
- `main-2.tex`:
  - Corollary 2.3: `totalFirstColHeight_eq`, `tendsto_avgFirstColHeight`,
    `isEquivalent_avgFirstColHeight`.
  - Theorem 2.4 & `{1, 2}`-compositions: `fibAreaXperGF_eq`,
    `fibPolysOfAreaXper_card`, `fibPolysOfAreaXperEquivNEPath`, `fibPolysOfAreaEquivComposition`.
  - Corollary 2.5: `totalSemiperimeterGF_eq`,
    `five_mul_totalSemiperimeter_add_five`, `totalSemiperimeter_eq_real`,
    `tendsto_avgSemiperimeter_div_nat`, `isEquivalent_avgSemiperimeter`.

## Formalization Notes
None.
-/

@[expose] public section

open Combinatorics.Grid

namespace Papers.arxiv_2609_30097

open scoped PowerSeries

private lemma cancel_unit_left {R : Type*} [CommRing R] {U G : R⟦X⟧}
    (hU : PowerSeries.constantCoeff U = 1) (h : U * G = 0) : G = 0 := by
  rw [← one_mul G, ← PowerSeries.invOfUnit_mul U 1 (by simpa using hU), mul_assoc, h, mul_zero]

private lemma poly_coeff_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (m : ℕ) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]

section FirstColumnAsymptotics

private noncomputable abbrev evalOnePS : (Polynomial ℤ)⟦X⟧ →+* ℤ⟦X⟧ :=
  PowerSeries.map (Polynomial.evalRingHom 1)

private noncomputable def derivEvalOnePS (G : (Polynomial ℤ)⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ Polynomial.evalRingHom 1 (Polynomial.derivative (PowerSeries.coeff n G))

@[simp] private lemma derivEvalOnePS_add (A B : (Polynomial ℤ)⟦X⟧) :
    derivEvalOnePS (A + B) = derivEvalOnePS A + derivEvalOnePS B := by
  ext n; simp [derivEvalOnePS]

@[simp] private lemma derivEvalOnePS_sub (A B : (Polynomial ℤ)⟦X⟧) :
    derivEvalOnePS (A - B) = derivEvalOnePS A - derivEvalOnePS B := by
  ext n; simp [derivEvalOnePS]

@[simp] private lemma derivEvalOnePS_mul (A B : (Polynomial ℤ)⟦X⟧) :
    derivEvalOnePS (A * B) = derivEvalOnePS A * evalOnePS B + evalOnePS A * derivEvalOnePS B := by
  ext n; simp only [derivEvalOnePS, evalOnePS, PowerSeries.coeff_mk, map_add,
    PowerSeries.coeff_mul, PowerSeries.coeff_map, map_sum, Polynomial.derivative_mul, map_mul,
    Finset.sum_add_distrib]

@[simp] private lemma derivEvalOnePS_C (p : Polynomial ℤ) : derivEvalOnePS (PowerSeries.C p) =
    PowerSeries.C (Polynomial.evalRingHom 1 (Polynomial.derivative p)) := by
  ext n; rw [derivEvalOnePS, PowerSeries.coeff_mk, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp

@[simp] private lemma derivEvalOnePS_one : derivEvalOnePS 1 = 0 := by simpa using derivEvalOnePS_C 1

@[simp] private lemma derivEvalOnePS_X : derivEvalOnePS PowerSeries.X = 0 := by
  ext n; rw [derivEvalOnePS, PowerSeries.coeff_mk, PowerSeries.coeff_X]; split_ifs <;> simp

/-- Sum of first-column heights over all Fibonacci polyominoes of area $n$. -/
def totalFirstColHeight (n : ℕ) : ℕ := ∑ P ∈ fibPolysOfArea n, P.colHeight 0

lemma totalFirstColHeight_def (n : ℕ) :
    totalFirstColHeight n = ∑ P ∈ fibPolysOfArea n, P.colHeight 0 := rfl

/-- Generating function $\sum_{n \ge 1} (\sum_{P \in \mathcal{F}_n} h_0(P)) q^n$. -/
noncomputable def totalFirstColHeightGF : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (totalFirstColHeight n : ℤ)

lemma totalFirstColHeightGF_def :
    totalFirstColHeightGF = PowerSeries.mk fun n ↦ (totalFirstColHeight n : ℤ) := rfl

@[simp, grind =] lemma coeff_totalFirstColHeightGF (n : ℕ) :
    PowerSeries.coeff n totalFirstColHeightGF = (totalFirstColHeight n : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Average height of the first column among all Fibonacci polyominoes of area $n$. -/
noncomputable def avgFirstColHeight (n : ℕ) : ℝ :=
  (totalFirstColHeight n : ℝ) / ((fibPolysOfArea n).card : ℝ)

lemma avgFirstColHeight_def (n : ℕ) :
    avgFirstColHeight n = (totalFirstColHeight n : ℝ) / ((fibPolysOfArea n).card : ℝ) := rfl

/-- Rational identity $(1 - q)(1 - q - q^2) \sum_{n \ge 1} T_n q^n = q + q^3$. -/
theorem totalFirstColHeightGF_cleared_eq :
    (1 - PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) * totalFirstColHeightGF =
      PowerSeries.X + PowerSeries.X ^ 3 := by
  have hdH : derivEvalOnePS fibAreaFirstColGF = totalFirstColHeightGF := by
    ext n; rw [derivEvalOnePS, PowerSeries.coeff_mk, coeff_fibAreaFirstColGF, map_sum, map_sum,
      coeff_totalFirstColHeightGF, totalFirstColHeight_def, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Polynomial.derivative_X_pow]
  have heH : evalOnePS fibAreaFirstColGF = fibAreaGF := by ext n; simp [evalOnePS, map_sum]
  have hdF : derivEvalOnePS (PowerSeries.map Polynomial.C fibAreaGF) = 0 := by
    ext n; simp [derivEvalOnePS]
  have heF : evalOnePS (PowerSeries.map Polynomial.C fibAreaGF) = fibAreaGF := by
    ext n; simp [evalOnePS]
  have hdSX : derivEvalOnePS (PowerSeries.C Polynomial.X * PowerSeries.X) = PowerSeries.X := by
    rw [derivEvalOnePS_mul, derivEvalOnePS_C, derivEvalOnePS_X]; simp [evalOnePS]
  have heSX : evalOnePS (PowerSeries.C Polynomial.X * PowerSeries.X) = PowerSeries.X := by
    simp [evalOnePS]
  have hd_eq := congrArg derivEvalOnePS one_sub_s_q_mul_fibAreaFirstColGF
  rw [derivEvalOnePS_mul, derivEvalOnePS_sub, derivEvalOnePS_one, hdSX, zero_sub, map_sub,
    map_one, heSX, hdH, heH, derivEvalOnePS_add, hdSX, derivEvalOnePS_mul, sq,
    derivEvalOnePS_mul, hdSX, heSX, hdF, heF] at hd_eq
  have hlin : (1 - PowerSeries.X) * totalFirstColHeightGF =
      PowerSeries.X + (PowerSeries.X + 2 * PowerSeries.X ^ 2) * fibAreaGF := by
    linear_combination hd_eq
  linear_combination (1 - PowerSeries.X - PowerSeries.X ^ 2) * hlin +
    (PowerSeries.X + 2 * PowerSeries.X ^ 2) * fibAreaGF_cleared_eq

/-- Quotient form of `totalFirstColHeightGF` in $\mathbb{Z}⟦q⟧$. -/
theorem totalFirstColHeightGF_eq :
    totalFirstColHeightGF = (PowerSeries.X + PowerSeries.X ^ 3) *
      PowerSeries.invOfUnit ((1 - PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2)) 1 := by
  rw [← totalFirstColHeightGF_cleared_eq, mul_comm _ (PowerSeries.invOfUnit _ 1), ← mul_assoc,
    PowerSeries.invOfUnit_mul _ 1 (by simp), one_mul]

/-- Closed form `totalFirstColHeight n = 2 * Nat.fib n + Nat.fib (n + 1) - 2` for $n \ge 1$. -/
theorem totalFirstColHeight_eq {n : ℕ} (hn : 1 ≤ n) :
    totalFirstColHeight n = 2 * Nat.fib n + Nat.fib (n + 1) - 2 := by
  let r : ℕ → ℤ := fun m ↦ if m = 0 then 0 else 2 * (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ) - 2
  let R : ℤ⟦X⟧ := PowerSeries.mk r
  have hR : (1 - PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) * R =
      PowerSeries.X + PowerSeries.X ^ 3 := by
    have hexp' : (1 - PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) * R =
        R - PowerSeries.C 2 * (R * PowerSeries.X) + R * PowerSeries.X ^ 3 := by
      rw [map_ofNat]; ring
    have hfibs : Nat.fib 0 = 0 ∧ Nat.fib 1 = 1 ∧ Nat.fib 2 = 1 ∧ Nat.fib 3 = 2 ∧ Nat.fib 4 = 3 :=
      by decide
    apply PowerSeries.ext; intro m; rw [hexp']
    rcases m with _ | _ | _ | _ | k
    · simp [R, r]
    · rw [map_add, map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X,
        PowerSeries.coeff_mul_X_pow', ite_eq_right_iff.mpr (by decide), PowerSeries.coeff_one_X,
        PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (by decide)]
      simp [R, r, hfibs]
    · rw [map_add, map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X,
        PowerSeries.coeff_mul_X_pow', ite_eq_right_iff.mpr (by decide), PowerSeries.coeff_X,
        PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (by decide),
        ite_eq_right_iff.mpr (by decide)]
      simp [R, r, hfibs]
    · rw [map_add, map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X,
        PowerSeries.coeff_mul_X_pow', ite_eq_left_iff.mpr (by decide), PowerSeries.coeff_X,
        PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (by decide),
        ite_eq_left_iff.mpr (by decide)]
      simp [R, r, hfibs]
    · rw [map_add, map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X,
        PowerSeries.coeff_mul_X_pow', ite_eq_left_iff.mpr fun _ ↦ by omega,
        PowerSeries.coeff_X, ite_eq_right_iff.mpr fun _ ↦ by omega,
        PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun _ ↦ by omega,
        show k + 4 - 3 = k + 1 by omega]
      simp only [R, r, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
        one_ne_zero, and_false, ↓reduceIte, add_zero]
      have hf3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have hf4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
      have hf5 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
      push_cast [hf5, hf4, hf3]; ring
  have hzero : (1 - PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) *
      (totalFirstColHeightGF - R) = 0 := by
    rw [mul_sub, totalFirstColHeightGF_cleared_eq, hR, sub_self]
  have hcoeff := congrArg (PowerSeries.coeff n) (sub_eq_zero.mp (cancel_unit_left (by simp) hzero))
  rw [coeff_totalFirstColHeightGF] at hcoeff; dsimp only [R, r] at hcoeff
  rw [PowerSeries.coeff_mk, ite_eq_right_iff.mpr fun _ ↦ by omega] at hcoeff
  have := Nat.fib_pos.mpr hn; have := Nat.fib_pos.mpr (by omega : 0 < n + 1); omega

private lemma tendsto_inv_fib :
    Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (Nat.fib n : ℝ)) Filter.atTop (nhds 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [Filter.eventually_ge_atTop 5] with n hn
  exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < n))
    (by exact_mod_cast Nat.le_fib_self hn)

private lemma tendsto_fib_succ_div_fib :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.fib (n + 1) : ℝ) / (Nat.fib n : ℝ))
      Filter.atTop (nhds Real.goldenRatio) := by
  have habs : |Real.goldenConj| < 1 :=
    abs_lt.mpr ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans zero_lt_one⟩
  have hadd : Filter.Tendsto
      (fun n : ℕ ↦ Real.goldenRatio + Real.goldenConj ^ n * ((1 : ℝ) / (Nat.fib n : ℝ)))
      Filter.atTop (nhds Real.goldenRatio) := by
    simpa using tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).mul
      tendsto_inv_fib)
  refine hadd.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hfn_ne : (Nat.fib n : ℝ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr hn).ne'
  have hrel : (Nat.fib (n + 1) : ℝ) = Real.goldenConj ^ n + Real.goldenRatio * (Nat.fib n : ℝ) :=
    by linear_combination Real.fib_succ_sub_goldenRatio_mul_fib n
  rw [hrel]; field_simp [hfn_ne]; ring

/-- The average first-column height among all Fibonacci polyominoes of area $n$ converges to
$(5 + \sqrt{5}) / 2$ as $n \to \infty$. -/
theorem tendsto_avgFirstColHeight :
    Filter.Tendsto avgFirstColHeight Filter.atTop (nhds ((5 + Real.sqrt 5) / 2)) := by
  have hlim : (2 : ℝ) + Real.goldenRatio - 2 * 0 = (5 + Real.sqrt 5) / 2 := by
    rw [Real.goldenRatio]; ring
  rw [← hlim]
  have hbase : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) + (Nat.fib (n + 1) : ℝ) / (Nat.fib n : ℝ) -
      (2 : ℝ) * ((1 : ℝ) / (Nat.fib n : ℝ))) Filter.atTop
      (nhds ((2 : ℝ) + Real.goldenRatio - 2 * 0)) :=
    (tendsto_const_nhds.add tendsto_fib_succ_div_fib).sub (tendsto_const_nhds.mul tendsto_inv_fib)
  refine hbase.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hfn_pos := Nat.fib_pos.mpr hn
  have hfn1_pos := Nat.fib_pos.mpr (by omega : 0 < n + 1)
  have hfn_ne : (Nat.fib n : ℝ) ≠ 0 := by exact_mod_cast hfn_pos.ne'
  rw [avgFirstColHeight_def, fibPolysOfArea_card, totalFirstColHeight_eq hn,
    Nat.cast_sub (by omega : 2 ≤ 2 * Nat.fib n + Nat.fib (n + 1))]
  push_cast; field_simp [hfn_ne]

/-- Asymptotic equivalence `avgFirstColHeight ~ (5 + √5) / 2` as $n \to \infty$. -/
theorem isEquivalent_avgFirstColHeight :
    Asymptotics.IsEquivalent Filter.atTop avgFirstColHeight
      (fun _ : ℕ ↦ (5 + Real.sqrt 5) / 2) :=
  (Asymptotics.isEquivalent_const_iff_tendsto (by positivity)).mpr tendsto_avgFirstColHeight

end FirstColumnAsymptotics

section AreaAndBijections

/-- Finite set of normalized Fibonacci polyominoes of area $n$ and horizontal semiperimeter $m$. -/
def fibPolysOfAreaXper (n m : ℕ) : Finset FibonacciPolyomino :=
  (fibPolysOfArea n).filter fun P ↦ P.xper = m

lemma fibPolysOfAreaXper_def (n m : ℕ) :
    fibPolysOfAreaXper n m = (fibPolysOfArea n).filter fun P ↦ P.xper = m := rfl

@[simp, grind =] lemma mem_fibPolysOfAreaXper {n m : ℕ} {P : FibonacciPolyomino} :
    P ∈ fibPolysOfAreaXper n m ↔ P.area = n ∧ P.xper = m := by
  simp [fibPolysOfAreaXper, mem_fibPolysOfArea]

/-- Generating function $F(x, q) = F(x, 1, q) \in (\mathbb{Z}[x])⟦q⟧$ by area and columns. -/
noncomputable def fibAreaXperGF : (Polynomial ℤ)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ P ∈ fibPolysOfArea n, (Polynomial.X : Polynomial ℤ) ^ P.xper

lemma fibAreaXperGF_def : fibAreaXperGF =
    PowerSeries.mk fun n ↦ ∑ P ∈ fibPolysOfArea n, (Polynomial.X : Polynomial ℤ) ^ P.xper := rfl

@[simp, grind =] lemma coeff_fibAreaXperGF (n : ℕ) : PowerSeries.coeff n fibAreaXperGF =
    ∑ P ∈ fibPolysOfArea n, (Polynomial.X : Polynomial ℤ) ^ P.xper := PowerSeries.coeff_mk n _

/-- Extracting $[q^n x^m] F(x, q)$ recovers `(fibPolysOfAreaXper n m).card`. -/
@[grind =] theorem coeff_x_coeff_q_fibAreaXperGF (n m : ℕ) :
    (PowerSeries.coeff n fibAreaXperGF).coeff m = ((fibPolysOfAreaXper n m).card : ℤ) := by
  rw [coeff_fibAreaXperGF, poly_coeff_sum]; simp_rw [Polynomial.coeff_X_pow]
  rw [show (∑ P ∈ fibPolysOfArea n, if m = P.xper then (1 : ℤ) else 0) =
      ∑ P ∈ fibPolysOfArea n, if P.xper = m then (1 : ℤ) else 0 from
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> omega,
    Finset.sum_boole, ← fibPolysOfAreaXper_def]

private noncomputable def mvEvalXOneOne : MvPolynomial (Fin 3) ℤ →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 1, 1]

/-- Cleared-denominator identity $(1 - q - q^2 x) F(x, q) = q x$ in $(\mathbb{Z}[x])⟦q⟧$. -/
theorem fibAreaXperGF_cleared_eq :
    (1 - PowerSeries.X - PowerSeries.C Polynomial.X * PowerSeries.X ^ 2) * fibAreaXperGF =
      PowerSeries.C Polynomial.X * PowerSeries.X := by
  have hcat : PowerSeries.map mvEvalXOneOne fibCatalyticGF = fibAreaXperGF := by
    ext n; simp [mvEvalXOneOne, map_sum]
  have hemb : PowerSeries.map mvEvalXOneOne (PowerSeries.map mvEmbedXY fibAreaPerimGF) =
      fibAreaXperGF := by ext n; simp [mvEvalXOneOne, map_sum]
  have hfe := congrArg (PowerSeries.map mvEvalXOneOne) fibCatalyticGF_cleared_functional_eq
  simp only [map_mul, map_add, map_sub, map_one, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    hcat, hemb] at hfe
  simp only [mvEvalXOneOne, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_one] at hfe
  exact sub_eq_zero.mp (cancel_unit_left (U := 1 - PowerSeries.X) (by simp)
    (by linear_combination hfe))

/-- Rational generating function formula $F(x, q) = q x (1 - q - q^2 x)^{-1}$. -/
theorem fibAreaXperGF_eq :
    fibAreaXperGF = PowerSeries.C Polynomial.X * PowerSeries.X *
      PowerSeries.invOfUnit
        (1 - PowerSeries.X - PowerSeries.C Polynomial.X * PowerSeries.X ^ 2) 1 := by
  rw [← fibAreaXperGF_cleared_eq, mul_comm _ (PowerSeries.invOfUnit _ 1), ← mul_assoc,
    PowerSeries.invOfUnit_mul _ 1 (by simp), one_mul]

private lemma fibPolysOfAreaXper_zero_right (n : ℕ) : (fibPolysOfAreaXper n 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP; have := P.one_le_xper; have := (mem_fibPolysOfAreaXper.mp hP).2; omega

private lemma fibPolysOfAreaXper_zero_left (m : ℕ) : (fibPolysOfAreaXper 0 m).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP; have := P.area_pos; have := (mem_fibPolysOfAreaXper.mp hP).1; omega

/-- For $n, m \ge 1$, $a(n, m) = \binom{n - m}{m - 1}$. -/
theorem fibPolysOfAreaXper_card (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (fibPolysOfAreaXper n m).card = (n - m).choose (m - 1) := by
  have hstep : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      ((fibPolysOfAreaXper a b).card : ℤ) - ((fibPolysOfAreaXper (a - 1) b).card : ℤ) -
        ((fibPolysOfAreaXper (a - 2) (b - 1)).card : ℤ) = if a = 1 ∧ b = 1 then 1 else 0 := by
    intro a b ha hb
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    have hmul : (1 - PowerSeries.X - PowerSeries.C Polynomial.X * PowerSeries.X ^ 2) *
        fibAreaXperGF = fibAreaXperGF - fibAreaXperGF * PowerSeries.X -
          (PowerSeries.C Polynomial.X * fibAreaXperGF) * PowerSeries.X ^ 2 := by ring
    have hc := congrArg (fun G ↦ (PowerSeries.coeff (a' + 1) G).coeff (b' + 1))
      fibAreaXperGF_cleared_eq
    rw [hmul, map_sub, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow',
      Polynomial.coeff_sub, Polynomial.coeff_sub, coeff_x_coeff_q_fibAreaXperGF,
      coeff_x_coeff_q_fibAreaXperGF, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      show PowerSeries.coeff (a' + 1) (PowerSeries.X : (Polynomial ℤ)⟦X⟧) =
        if a' + 1 = 1 then 1 else 0 by rw [PowerSeries.coeff_X]] at hc
    have h2 : (if 2 ≤ a' + 1 then Polynomial.X * PowerSeries.coeff (a' + 1 - 2) fibAreaXperGF
        else 0).coeff (b' + 1) = ((fibPolysOfAreaXper (a' + 1 - 2) b').card : ℤ) := by
      rcases a' with _ | a''
      · simp [fibPolysOfAreaXper_zero_left]
      · rw [ite_eq_left_iff.mpr fun _ ↦ by omega, Polynomial.coeff_X_mul,
          coeff_x_coeff_q_fibAreaXperGF]
    have hrhs : (Polynomial.X * if a' + 1 = 1 then (1 : Polynomial ℤ) else 0).coeff (b' + 1) =
        if a' + 1 = 1 ∧ b' + 1 = 1 then 1 else 0 := by
      rcases a' with _ | a'' <;> rcases b' with _ | b'' <;> simp [Polynomial.coeff_X]
    change ((fibPolysOfAreaXper (a' + 1) (b' + 1)).card : ℤ) -
        ((fibPolysOfAreaXper a' (b' + 1)).card : ℤ) -
        ((fibPolysOfAreaXper (a' + 1 - 2) b').card : ℤ) = _
    rw [h2, hrhs] at hc; exact hc
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · omega
    · rcases m with _ | _ | r
      · omega
      · have h := hstep 1 1 (le_refl 1) (le_refl 1)
        rw [fibPolysOfAreaXper_zero_left, fibPolysOfAreaXper_zero_left] at h
        change (fibPolysOfAreaXper 1 1).card = 1; norm_num at h; omega
      · have h := hstep 1 (r + 2) (le_refl 1) (by omega)
        rw [fibPolysOfAreaXper_zero_left, fibPolysOfAreaXper_zero_left,
          ite_eq_right_iff.mpr fun _ ↦ by omega] at h
        rw [Nat.choose_eq_zero_of_lt (by omega : 1 - (r + 2) < r + 2 - 1)]
        change (fibPolysOfAreaXper 1 (r + 2)).card = 0; omega
    · rcases m with _ | _ | r
      · omega
      · have h := hstep 2 1 (by omega) (le_refl 1)
        rw [fibPolysOfAreaXper_zero_right, ih 1 (by omega) 1 (le_refl 1) (le_refl 1),
          ite_eq_right_iff.mpr fun _ ↦ by omega] at h
        change (fibPolysOfAreaXper 2 1).card = 1; norm_num at h; omega
      · have h := hstep 2 (r + 2) (by omega) (by omega)
        rw [ih 1 (by omega) (r + 2) (le_refl 1) (by omega),
          show 2 - 2 = 0 from rfl, show r + 2 - 1 = r + 1 by omega,
          fibPolysOfAreaXper_zero_left,
          Nat.choose_eq_zero_of_lt (by omega : 1 - (r + 2) < r + 1),
          ite_eq_right_iff.mpr fun _ ↦ by omega] at h
        simp only [Nat.cast_zero, sub_zero] at h
        rw [Nat.choose_eq_zero_of_lt (by omega : 2 - (r + 2) < r + 2 - 1)]
        change (fibPolysOfAreaXper 2 (r + 2)).card = 0; omega
    · rcases m with _ | _ | r
      · omega
      · have h := hstep (k + 3) 1 (by omega) (le_refl 1)
        rw [show k + 3 - 1 = k + 2 by omega, show (1 : ℕ) - 1 = 0 from rfl,
          fibPolysOfAreaXper_zero_right, ih (k + 2) (by omega) 1 (by omega) (le_refl 1),
          ite_eq_right_iff.mpr fun _ ↦ by omega] at h
        change (fibPolysOfAreaXper (k + 3) 1).card = (k + 3 - 1).choose 0
        simp only [Nat.cast_zero, sub_zero, Nat.sub_self, Nat.choose_zero_right,
          Nat.cast_one] at h ⊢
        omega
      · have hc := hstep (k + 3) (r + 2) (by omega) (by omega)
        rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
          show r + 2 - 1 = r + 1 by omega, ih (k + 2) (by omega) (r + 2) (by omega) (by omega),
          ih (k + 1) (by omega) (r + 1) (by omega) (by omega),
          ite_eq_right_iff.mpr fun _ ↦ by omega] at hc
        change (fibPolysOfAreaXper (k + 3) (r + 2)).card = (k + 3 - (r + 2)).choose (r + 2 - 1)
        by_cases hrk : r ≤ k
        · rw [show k + 2 - (r + 2) = k - r by omega, show k + 1 - (r + 1) = k - r by omega,
            show r + 2 - 1 = r + 1 by omega, show r + 1 - 1 = r by omega] at hc
          rw [show k + 3 - (r + 2) = (k - r) + 1 by omega, show r + 2 - 1 = r + 1 by omega,
            Nat.choose_succ_succ, Nat.succ_eq_add_one]; omega
        · rw [Nat.choose_eq_zero_of_lt (by omega : k + 2 - (r + 2) < r + 2 - 1),
            Nat.choose_eq_zero_of_lt (by omega : k + 1 - (r + 1) < r + 1 - 1)] at hc
          rw [Nat.choose_eq_zero_of_lt (by omega : k + 3 - (r + 2) < r + 2 - 1)]; omega

/-- Encode a column-height list `(h₁, …, hₘ)` as the north-east step word
`N^{h₁ - 2} E ⋯ N^{hₘ₋₁ - 2} E N^{hₘ - 1}` (`false` = north, `true` = east). -/
def heightsToNEPath : List ℕ → List Bool
  | [] => []
  | [h] => List.replicate (h - 1) false
  | h :: h' :: rest => List.replicate (h - 2) false ++ (true :: heightsToNEPath (h' :: rest))

/-- Reconstruct a column-height list from a north-east step word (`false` = north,
`true` = east). -/
def nePathToHeights : List Bool → List ℕ
  | [] => [1]
  | false :: w =>
    match nePathToHeights w with
    | [] => [2]
    | h :: rest => (h + 1) :: rest
  | true :: w => 2 :: nePathToHeights w

private lemma nePathToHeights_ne_nil (w : List Bool) : nePathToHeights w ≠ [] := by
  cases w with
  | nil => simp [nePathToHeights]
  | cons b w =>
    cases b <;> simp only [nePathToHeights]
    · cases nePathToHeights w <;> simp
    · simp

private lemma isFibHeights_cons_list {h : ℕ} {rest : List ℕ} (hh : 2 ≤ h)
    (hr : IsFibHeights rest) : IsFibHeights (h :: rest) := by
  rw [isFibHeights_iff] at hr ⊢
  refine ⟨by simp, fun i hi ↦ ?_, fun a ha ↦ ?_⟩
  · cases i with
    | zero => simpa using hh
    | succ j => exact hr.2.1 j (by simpa using hi)
  · rcases List.mem_cons.mp ha with rfl | ha' <;> [omega; exact hr.2.2 a ha']

private lemma isFibHeights_cons_inv {h : ℕ} {rest : List ℕ} (hh : IsFibHeights (h :: rest)) :
    1 ≤ h ∧ (rest ≠ [] → 2 ≤ h ∧ IsFibHeights rest) := by
  rw [isFibHeights_iff] at hh
  refine ⟨hh.2.2 h List.mem_cons_self, fun hne ↦ ⟨?_, ?_⟩⟩
  · have hpos := List.length_pos_of_ne_nil hne; exact hh.2.1 0 (by simp [hpos])
  · rw [isFibHeights_iff]
    exact ⟨hne, fun j hj ↦ hh.2.1 (j + 1) (by simpa using hj),
      fun a ha ↦ hh.2.2 a (List.mem_cons_of_mem h ha)⟩

/-- Every step word reconstructs a valid Fibonacci polyomino height list. -/
lemma isFibHeights_nePathToHeights (w : List Bool) : IsFibHeights (nePathToHeights w) := by
  induction w with
  | nil => exact isFibHeights_iff.mpr ⟨by simp [nePathToHeights], by simp [nePathToHeights],
      by simp [nePathToHeights]⟩
  | cons b w ih =>
    cases b
    · simp only [nePathToHeights]
      rcases h : nePathToHeights w with _ | ⟨a, rest⟩
      · exact absurd h (nePathToHeights_ne_nil w)
      · rw [h] at ih; obtain ⟨ha1, hrest⟩ := isFibHeights_cons_inv ih
        cases rest with
        | nil => exact isFibHeights_iff.mpr ⟨by simp, by simp, fun x hx ↦ by simp at hx; omega⟩
        | cons a' r => obtain ⟨_, hr⟩ := hrest (by simp); exact isFibHeights_cons_list (by omega) hr
    · exact isFibHeights_cons_list (le_refl 2) ih

/-- Round-trip identity `heightsToNEPath (nePathToHeights w) = w`. -/
lemma heightsToNEPath_nePathToHeights (w : List Bool) :
    heightsToNEPath (nePathToHeights w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have hfib := isFibHeights_nePathToHeights w
    rcases h : nePathToHeights w with _ | ⟨a, _ | ⟨a', rest⟩⟩
    · exact absurd h (nePathToHeights_ne_nil w)
    · rw [h] at hfib ih; obtain ⟨ha1, _⟩ := isFibHeights_cons_inv hfib
      cases b
      · simp only [nePathToHeights, h, heightsToNEPath, Nat.add_sub_cancel]
        simp only [heightsToNEPath] at ih
        rw [show a = (a - 1) + 1 by omega, List.replicate_succ, ih]
      · rw [nePathToHeights, h, heightsToNEPath, Nat.sub_self, List.replicate_zero,
          List.nil_append, ih]
    · rw [h] at hfib ih; obtain ⟨ha2, _⟩ := (isFibHeights_cons_inv hfib).2 (by simp)
      cases b
      · simp only [nePathToHeights, h, heightsToNEPath]
        simp only [heightsToNEPath] at ih
        rw [show a + 1 - 2 = (a - 2) + 1 by omega, List.replicate_succ, List.cons_append, ih]
      · rw [nePathToHeights, h, heightsToNEPath, Nat.sub_self, List.replicate_zero,
          List.nil_append, ih]

private lemma nePathToHeights_replicate_false_append (k : ℕ) (w : List Bool) :
    nePathToHeights (List.replicate k false ++ w) =
      match nePathToHeights w with | [] => [] | a :: rest => (a + k) :: rest := by
  induction k with
  | zero => simp only [List.replicate_zero, List.nil_append]; cases nePathToHeights w <;> rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, nePathToHeights, ih]
    rcases h : nePathToHeights w with _ | ⟨a, rest⟩
    · exact absurd h (nePathToHeights_ne_nil w)
    · rfl

/-- Round-trip identity `nePathToHeights (heightsToNEPath l) = l` on `IsFibHeights l`. -/
lemma nePathToHeights_heightsToNEPath :
    ∀ (l : List ℕ), IsFibHeights l → nePathToHeights (heightsToNEPath l) = l
  | [], hl => absurd rfl (isFibHeights_iff.mp hl).1
  | [h], hl => by
    obtain ⟨hh1, _⟩ := isFibHeights_cons_inv hl
    have hrep := nePathToHeights_replicate_false_append (h - 1) []
    simp only [List.append_nil, nePathToHeights] at hrep
    rw [heightsToNEPath, hrep, show 1 + (h - 1) = h by omega]
  | h :: h' :: rest, hl => by
    obtain ⟨hh2, hfib'⟩ := (isFibHeights_cons_inv hl).2 (by simp)
    rw [heightsToNEPath, nePathToHeights_replicate_false_append, nePathToHeights,
      nePathToHeights_heightsToNEPath (h' :: rest) hfib']
    dsimp only; rw [show 2 + (h - 2) = h by omega]

/-- Column count of `nePathToHeights w` is `w.count true + 1`. -/
lemma length_nePathToHeights (w : List Bool) :
    (nePathToHeights w).length = w.count true + 1 := by
  induction w with
  | nil => simp [nePathToHeights]
  | cons b w ih =>
    cases b
    · simp only [nePathToHeights]
      rcases h : nePathToHeights w with _ | ⟨a, rest⟩
      · exact absurd h (nePathToHeights_ne_nil w)
      · rw [h] at ih; simp only [List.length_cons] at ih ⊢
        rw [List.count_cons_of_ne (by decide)]; exact ih
    · simp only [nePathToHeights, List.length_cons, ih, List.count_cons_self]

/-- Area sum of `nePathToHeights w` is `w.length + w.count true + 1`. -/
lemma sum_nePathToHeights (w : List Bool) :
    (nePathToHeights w).sum = w.length + w.count true + 1 := by
  induction w with
  | nil => simp [nePathToHeights]
  | cons b w ih =>
    cases b
    · simp only [nePathToHeights]
      rcases h : nePathToHeights w with _ | ⟨a, rest⟩
      · exact absurd h (nePathToHeights_ne_nil w)
      · rw [h] at ih; simp only [List.sum_cons, List.length_cons] at ih ⊢
        rw [List.count_cons_of_ne (by decide)]; omega
    · simp only [nePathToHeights, List.sum_cons, List.length_cons, List.count_cons_self]; omega

/-- Explicit bijection between `fibPolysOfAreaXper n m` and north-east step words of length
$n - m$ with $m - 1$ east steps (`true`). -/
def fibPolysOfAreaXperEquivNEPath (n m : ℕ) (hm : 1 ≤ m) (hmn : 2 * m - 1 ≤ n) :
    fibPolysOfAreaXper n m ≃ { w : List Bool // w.length = n - m ∧ w.count true = m - 1 } where
  toFun P := ⟨heightsToNEPath P.1.heights, by
    have hmem := mem_fibPolysOfAreaXper.mp P.2
    have hrt := nePathToHeights_heightsToNEPath P.1.heights P.1.isFibHeights_heights
    have hlen := length_nePathToHeights (heightsToNEPath P.1.heights)
    have hsum := sum_nePathToHeights (heightsToNEPath P.1.heights)
    rw [hrt, P.1.length_heights, ← P.1.xper_eq_numCols, hmem.2] at hlen
    rw [hrt, ← P.1.area_eq_sum_heights, hmem.1] at hsum; exact ⟨by omega, by omega⟩⟩
  invFun w := ⟨FibonacciPolyomino.ofHeights (nePathToHeights w.1)
      (isFibHeights_nePathToHeights w.1), by
    rw [mem_fibPolysOfAreaXper, FibonacciPolyomino.area_ofHeights,
      FibonacciPolyomino.xper_eq_numCols, FibonacciPolyomino.numCols_ofHeights,
      sum_nePathToHeights, length_nePathToHeights, w.2.1, w.2.2]; exact ⟨by omega, by omega⟩⟩
  left_inv P := Subtype.ext <| FibonacciPolyomino.heights_injective <| by
    dsimp only; rw [FibonacciPolyomino.heights_ofHeights,
      nePathToHeights_heightsToNEPath _ P.1.isFibHeights_heights]
  right_inv w := Subtype.ext <| by
    dsimp only; rw [FibonacciPolyomino.heights_ofHeights, heightsToNEPath_nePathToHeights]

private lemma sum_map_boolPart (w : List Bool) :
    (w.map fun b : Bool ↦ if b then 2 else 1).sum = w.length + w.count true := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    · rw [List.count_cons_of_ne (by decide)]; simp; omega
    · rw [List.count_cons_self]; simp; omega

private lemma map_decide_two_map_boolPart (w : List Bool) :
    ((w.map fun b : Bool ↦ if b then 2 else 1).map fun p ↦ decide (p = 2)) = w := by
  induction w with | nil => rfl | cons b w ih => cases b <;> simp [ih]

private lemma map_boolPart_map_decide_two {l : List ℕ} (hl : ∀ p ∈ l, p = 1 ∨ p = 2) :
    ((l.map fun p ↦ decide (p = 2)).map fun b : Bool ↦ if b then 2 else 1) = l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases hl p List.mem_cons_self with rfl | rfl <;>
      simp [ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)]

/-- Explicit bijection between `fibPolysOfArea n` ($n \ge 1$) and $\{1, 2\}$-compositions of
$n - 1$. -/
def fibPolysOfAreaEquivComposition (n : ℕ) (hn : 1 ≤ n) :
    fibPolysOfArea n ≃ { c : Composition (n - 1) // ∀ p ∈ c.blocks, p = 1 ∨ p = 2 } where
  toFun P := ⟨⟨(heightsToNEPath P.1.heights).map fun b : Bool ↦ if b then 2 else 1,
    fun hp ↦ by obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp; cases b <;> decide,
    by
      rw [sum_map_boolPart]
      have hrt := nePathToHeights_heightsToNEPath P.1.heights P.1.isFibHeights_heights
      have hsum := sum_nePathToHeights (heightsToNEPath P.1.heights)
      rw [hrt, ← P.1.area_eq_sum_heights, mem_fibPolysOfArea.mp P.2] at hsum; omega⟩,
    fun _ hp ↦ by obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp; cases b <;> simp⟩
  invFun c := ⟨FibonacciPolyomino.ofHeights
      (nePathToHeights (c.1.blocks.map fun p ↦ decide (p = 2)))
      (isFibHeights_nePathToHeights _), by
    rw [mem_fibPolysOfArea, FibonacciPolyomino.area_ofHeights, sum_nePathToHeights]
    have hsum := sum_map_boolPart (c.1.blocks.map fun p ↦ decide (p = 2))
    rw [map_boolPart_map_decide_two c.2, c.1.blocks_sum] at hsum; omega⟩
  left_inv P := Subtype.ext <| FibonacciPolyomino.heights_injective <| by
    dsimp only; rw [FibonacciPolyomino.heights_ofHeights, map_decide_two_map_boolPart,
      nePathToHeights_heightsToNEPath _ P.1.isFibHeights_heights]
  right_inv c := Subtype.ext <| by
    rcases c with ⟨⟨blocks, hpos, hsum⟩, hc⟩; dsimp only; congr 1
    rw [FibonacciPolyomino.heights_ofHeights, heightsToNEPath_nePathToHeights,
      map_boolPart_map_decide_two hc]

@[simp] lemma blocks_fibPolysOfAreaEquivComposition (n : ℕ) (hn : 1 ≤ n) (P : fibPolysOfArea n) :
    (fibPolysOfAreaEquivComposition n hn P).1.blocks =
      (heightsToNEPath P.1.heights).map fun b ↦ if b then 2 else 1 := rfl

end AreaAndBijections

section TotalSemiperimeter

/-- Total semiperimeter $S_n = \sum_{P \in \mathcal{F}_n} \mathrm{sper}(P)$ over area-$n$
Fibonacci polyominoes. -/
def totalSemiperimeter (n : ℕ) : ℕ := ∑ P ∈ fibPolysOfArea n, P.sper

lemma totalSemiperimeter_def (n : ℕ) :
    totalSemiperimeter n = ∑ P ∈ fibPolysOfArea n, P.sper := rfl

/-- Generating function $B(q) = \sum_{n \ge 1} S_n q^n \in \mathbb{Z}⟦q⟧$. -/
noncomputable def totalSemiperimeterGF : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (totalSemiperimeter n : ℤ)

lemma totalSemiperimeterGF_def :
    totalSemiperimeterGF = PowerSeries.mk fun n ↦ (totalSemiperimeter n : ℤ) := rfl

@[simp, grind =] lemma coeff_totalSemiperimeterGF (n : ℕ) :
    PowerSeries.coeff n totalSemiperimeterGF = (totalSemiperimeter n : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Average semiperimeter among all Fibonacci polyominoes of area $n$. -/
noncomputable def avgSemiperimeter (n : ℕ) : ℝ :=
  (totalSemiperimeter n : ℝ) / ((fibPolysOfArea n).card : ℝ)

lemma avgSemiperimeter_def (n : ℕ) :
    avgSemiperimeter n = (totalSemiperimeter n : ℝ) / ((fibPolysOfArea n).card : ℝ) := rfl

private noncomputable def mvEvalXXOne : MvPolynomial (Fin 3) ℤ →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.X, 1]

private noncomputable def fibAreaSperGF : (Polynomial ℤ)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ P ∈ fibPolysOfArea n, (Polynomial.X : Polynomial ℤ) ^ P.sper

private noncomputable def diagFirstColGF : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n + 1), (PowerSeries.coeff k fibAreaFirstColGF).coeff (n - k)

private lemma diagFirstColGF_cleared_eq :
    (1 - PowerSeries.X - PowerSeries.X ^ 2) * diagFirstColGF =
      PowerSeries.X ^ 2 * (1 - PowerSeries.X) := by
  have hz0 : ∀ b, (fibPolysOfAreaFirstCol 0 b).card = 0 := fun b ↦ by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro P hP; have := P.area_pos; have := (mem_fibPolysOfAreaFirstCol.mp hP).1; omega
  have hcol0 : ∀ a, (fibPolysOfAreaFirstCol a 0).card = 0 := fun a ↦ by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro P hP; have := P.one_le_colHeight P.numCols_pos
    have := (mem_fibPolysOfAreaFirstCol.mp hP).2; omega
  have h1 : (1 - PowerSeries.X ^ 2) * diagFirstColGF =
      PowerSeries.X ^ 2 + PowerSeries.X ^ 4 * fibAreaGF := by
    apply PowerSeries.ext; intro m
    rw [show (1 - PowerSeries.X ^ 2) * diagFirstColGF =
        diagFirstColGF - diagFirstColGF * PowerSeries.X ^ 2 by ring,
      map_sub, PowerSeries.coeff_mul_X_pow', map_add, PowerSeries.coeff_X_pow,
      mul_comm (PowerSeries.X ^ 4) fibAreaGF, PowerSeries.coeff_mul_X_pow']
    rcases m with _ | _ | n
    · simp [diagFirstColGF]
    · simp only [diagFirstColGF, PowerSeries.coeff_mk, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, Nat.sub_self, Nat.sub_zero, coeff_s_coeff_q_fibAreaFirstColGF,
        hz0, hcol0, Nat.cast_zero, add_zero, zero_sub]
      decide
    · rw [ite_eq_left_iff.mpr fun _ ↦ by omega, show n + 2 - 2 = n by omega,
        diagFirstColGF, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Finset.sum_range_succ,
        Nat.sub_self, coeff_s_coeff_q_fibAreaFirstColGF, hcol0, Nat.cast_zero, add_zero,
        Finset.sum_range_succ', Nat.sub_zero, coeff_s_coeff_q_fibAreaFirstColGF, hz0,
        Nat.cast_zero, add_zero, ← Finset.sum_sub_distrib]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          (PowerSeries.coeff (k + 1) fibAreaFirstColGF).coeff (n + 2 - (k + 1)) -
            (PowerSeries.coeff k fibAreaFirstColGF).coeff (n - k) =
          (if k = 0 ∧ n = 0 then 1 else 0) +
            (if 1 ≤ k ∧ n - k = 1 then PowerSeries.coeff (k - 1) fibAreaGF else 0) := by
        intro k hk; rw [Finset.mem_range] at hk; rw [show n + 2 - (k + 1) = (n - k) + 1 by omega]
        have hid := congrArg (fun G ↦ (PowerSeries.coeff (k + 1) G).coeff (n - k + 1))
          one_sub_s_q_mul_fibAreaFirstColGF
        rw [show (1 - PowerSeries.C Polynomial.X * PowerSeries.X) * fibAreaFirstColGF =
            fibAreaFirstColGF - (PowerSeries.C Polynomial.X * fibAreaFirstColGF) * PowerSeries.X
            by ring, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul,
          Polynomial.coeff_sub, Polynomial.coeff_X_mul] at hid
        rw [hid, show PowerSeries.C Polynomial.X * PowerSeries.X +
              (PowerSeries.C Polynomial.X * PowerSeries.X) ^ 2 *
                PowerSeries.map Polynomial.C fibAreaGF =
            PowerSeries.C Polynomial.X * PowerSeries.X +
              (PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.map Polynomial.C fibAreaGF) *
                PowerSeries.X ^ 2 by simp only [map_pow]; ring,
          (PowerSeries.coeff (k + 1)).map_add, Polynomial.coeff_add]
        congr 1
        · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, mul_ite, mul_one, mul_zero]
          split_ifs <;> simp [Polynomial.coeff_X] <;> omega
        · rw [PowerSeries.coeff_mul_X_pow']
          by_cases hk1 : 1 ≤ k
          · rw [ite_eq_left_iff.mpr fun _ ↦ by omega, PowerSeries.coeff_C_mul,
              PowerSeries.coeff_map, show k + 1 - 2 = k - 1 by omega, Polynomial.X_pow_mul,
              Polynomial.coeff_C_mul_X_pow]; split_ifs <;> omega
          · rw [ite_eq_right_iff.mpr fun _ ↦ by omega, Polynomial.coeff_zero]; split_ifs <;> omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      rcases n with _ | _ | r
      · simp
      · simp [Finset.sum_range_succ]
      · rw [ite_eq_right_iff.mpr fun _ ↦ by omega, zero_add,
          ite_eq_left_iff.mpr fun _ ↦ by omega, show r + 2 + 2 - 4 = r by omega,
          Finset.sum_eq_zero (fun _ _ ↦ by simp : ∀ x ∈ Finset.range (r + 2 + 1),
            (if x = 0 ∧ r + 2 = 0 then (1 : ℤ) else 0) = 0),
          zero_add, Finset.sum_eq_single (r + 1)]
        · simp
        · intro k hk hne; rw [Finset.mem_range] at hk
          exact ite_eq_right_iff.mpr fun ⟨_, hnk⟩ ↦ absurd (by omega) hne
        · simp
  exact sub_eq_zero.mp <| cancel_unit_left (U := 1 - PowerSeries.X ^ 2) (by simp) <| by
    linear_combination (1 - PowerSeries.X - PowerSeries.X ^ 2) * h1 +
      PowerSeries.X ^ 4 * fibAreaGF_cleared_eq

/-- Cleared-denominator rational identity for `totalSemiperimeterGF` in $\mathbb{Z}⟦q⟧$. -/
theorem totalSemiperimeterGF_cleared_eq :
    (1 - PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 * totalSemiperimeterGF =
      PowerSeries.X * (2 - 3 * PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.X ^ 4) := by
  have hcat : PowerSeries.map mvEvalXXOne fibCatalyticGF = fibAreaSperGF := by
    apply PowerSeries.ext; intro n
    rw [PowerSeries.coeff_map, coeff_fibCatalyticGF, fibAreaSperGF, PowerSeries.coeff_mk, map_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    simp only [mvEvalXXOne, map_mul, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_pow,
      mul_one, ← pow_add, P.sper_eq_xper_add_yper]
  have hemb : PowerSeries.map mvEvalXXOne (PowerSeries.map mvEmbedXY fibAreaPerimGF) =
      fibAreaSperGF := by
    apply PowerSeries.ext; intro n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_fibAreaPerimGF, fibAreaSperGF,
      PowerSeries.coeff_mk, map_sum, map_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    simp only [mvEvalXXOne, mvEmbedXY_X_zero, mvEmbedXY_X_one, map_mul, map_pow,
      MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_add,
      P.sper_eq_xper_add_yper]
  let Gsh : (Polynomial ℤ)⟦X⟧ := PowerSeries.map mvEvalXXOne (shiftCatalytic fibCatalyticGF)
  have hfe := congrArg (PowerSeries.map mvEvalXXOne) fibCatalyticGF_cleared_functional_eq
  simp only [map_mul, map_add, map_sub, map_one, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    hcat, hemb] at hfe
  rw [show PowerSeries.map mvEvalXXOne (shiftCatalytic fibCatalyticGF) = Gsh from rfl] at hfe
  simp only [mvEvalXXOne, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_one] at hfe
  let xq : (Polynomial ℤ)⟦X⟧ := PowerSeries.C Polynomial.X
  let qq : (Polynomial ℤ)⟦X⟧ := PowerSeries.X
  have hsimp : ((1 - xq * qq) * (1 - qq) - xq ^ 2 * qq ^ 2 * (1 - xq * qq)) * fibAreaSperGF =
      xq ^ 2 * qq * (1 - qq) + xq ^ 2 * (xq - 1) * qq ^ 2 * Gsh := by
    dsimp only [xq, qq]; linear_combination hfe
  have hdB : derivEvalOnePS fibAreaSperGF = totalSemiperimeterGF := by
    ext n; rw [derivEvalOnePS, fibAreaSperGF, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_sum,
      map_sum, coeff_totalSemiperimeterGF, totalSemiperimeter_def, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Polynomial.derivative_X_pow]
  have heB : evalOnePS fibAreaSperGF = fibAreaGF := by
    ext n; simp [evalOnePS, fibAreaSperGF, map_sum]
  have heGsh : evalOnePS Gsh = diagFirstColGF := by
    ext n; dsimp only [Gsh]; rw [evalOnePS, PowerSeries.coeff_map, PowerSeries.coeff_map,
      coeff_shiftCatalytic_fibCatalyticGF, diagFirstColGF, PowerSeries.coeff_mk, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_s_coeff_q_fibAreaFirstColGF, map_sum, map_sum]; simp [mvEvalXXOne]
  have hd_eq := congrArg derivEvalOnePS hsimp
  have hdL : derivEvalOnePS ((1 - xq * qq) * (1 - qq) - xq ^ 2 * qq ^ 2 * (1 - xq * qq)) =
      -PowerSeries.X - PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 3 := by
    dsimp only [xq, qq]; simp only [derivEvalOnePS_sub, derivEvalOnePS_mul, derivEvalOnePS_one,
      derivEvalOnePS_C, derivEvalOnePS_X, sq, Polynomial.derivative_X, evalOnePS, map_mul, map_sub,
      map_one, PowerSeries.map_C, PowerSeries.map_X, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    ring
  have heL : evalOnePS ((1 - xq * qq) * (1 - qq) - xq ^ 2 * qq ^ 2 * (1 - xq * qq)) =
      (1 - PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) := by
    dsimp only [xq, qq]; simp only [evalOnePS, map_sub, map_mul, map_one, map_pow,
      PowerSeries.map_C, PowerSeries.map_X, Polynomial.coe_evalRingHom, Polynomial.eval_X]; ring
  have hdR1 : derivEvalOnePS (xq ^ 2 * qq * (1 - qq)) =
      2 * PowerSeries.X * (1 - PowerSeries.X) := by
    dsimp only [xq, qq]; simp only [derivEvalOnePS_mul, derivEvalOnePS_sub, derivEvalOnePS_one,
      derivEvalOnePS_C, derivEvalOnePS_X, sq, Polynomial.derivative_X, evalOnePS, map_mul, map_sub,
      map_one, PowerSeries.map_C, PowerSeries.map_X, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    ring
  have hdR2_coef : derivEvalOnePS (xq ^ 2 * (xq - 1) * qq ^ 2) = PowerSeries.X ^ 2 := by
    dsimp only [xq, qq]; simp only [derivEvalOnePS_mul, derivEvalOnePS_sub, derivEvalOnePS_one,
      derivEvalOnePS_C, derivEvalOnePS_X, sq, Polynomial.derivative_X, evalOnePS, map_mul, map_sub,
      map_one, PowerSeries.map_C, PowerSeries.map_X, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    ring
  have heR2_coef : evalOnePS (xq ^ 2 * (xq - 1) * qq ^ 2) = 0 := by
    dsimp only [xq, qq]; simp only [evalOnePS, map_mul, map_sub, map_one, map_pow,
      PowerSeries.map_C, PowerSeries.map_X, Polynomial.coe_evalRingHom, Polynomial.eval_X]; ring
  rw [derivEvalOnePS_mul, hdL, heL, hdB, heB, derivEvalOnePS_add, hdR1, derivEvalOnePS_mul,
    hdR2_coef, heR2_coef, zero_mul, add_zero, heGsh] at hd_eq
  linear_combination (1 - PowerSeries.X - PowerSeries.X ^ 2) * hd_eq +
    (PowerSeries.X + PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3) * fibAreaGF_cleared_eq +
    PowerSeries.X ^ 2 * diagFirstColGF_cleared_eq

/-- Rational generating function formula for `totalSemiperimeterGF` in $\mathbb{Z}⟦q⟧$. -/
theorem totalSemiperimeterGF_eq :
    totalSemiperimeterGF =
      PowerSeries.X * (2 - 3 * PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.X ^ 4) *
        PowerSeries.invOfUnit
          ((1 - PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1 := by
  rw [← totalSemiperimeterGF_cleared_eq, mul_comm _ (PowerSeries.invOfUnit _ 1), ← mul_assoc,
    PowerSeries.invOfUnit_mul _ 1 (by simp), one_mul]

/-- Exact integer closed form $5 S_n + 5 = 2 (n + 6) F_n + n F_{n+1}$ for $n \ge 1$. -/
theorem five_mul_totalSemiperimeter_add_five {n : ℕ} (hn : 1 ≤ n) :
    5 * totalSemiperimeter n + 5 = 2 * (n + 6) * Nat.fib n + n * Nat.fib (n + 1) := by
  let r : ℕ → ℤ := fun m ↦
    if m = 0 then 0 else 2 * ((m : ℤ) + 6) * (Nat.fib m : ℤ) + (m : ℤ) * (Nat.fib (m + 1) : ℤ) - 5
  let R : ℤ⟦X⟧ := PowerSeries.mk r
  have hR : (1 - PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 * R =
      5 * PowerSeries.X * (2 - 3 * PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.X ^ 4) := by
    have hexp : (1 - PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 * R =
        R - PowerSeries.C 3 * (R * PowerSeries.X) + R * PowerSeries.X ^ 2 +
          PowerSeries.C 3 * (R * PowerSeries.X ^ 3) - R * PowerSeries.X ^ 4 -
          R * PowerSeries.X ^ 5 := by rw [map_ofNat PowerSeries.C 3]; ring
    have hrhs : (5 : ℤ⟦X⟧) * PowerSeries.X *
        (2 - 3 * PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.X ^ 4) =
        PowerSeries.monomial 1 10 - PowerSeries.monomial 2 15 +
          PowerSeries.monomial 3 5 - PowerSeries.monomial 5 5 := by
      simp only [PowerSeries.monomial_eq_C_mul_X_pow, map_ofNat]; ring
    have hfibs : Nat.fib 0 = 0 ∧ Nat.fib 1 = 1 ∧ Nat.fib 2 = 1 ∧ Nat.fib 3 = 2 ∧
        Nat.fib 4 = 3 ∧ Nat.fib 5 = 5 ∧ Nat.fib 6 = 8 := by decide
    apply PowerSeries.ext; intro m; rw [hexp, hrhs]
    simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_monomial]
    rcases m with _ | _ | _ | _ | _ | _ | k
    · simp [R, r]
    · simp [R, r, hfibs]
    · simp [R, r, hfibs]
    · simp [R, r, hfibs]
    · simp [R, r, hfibs]
    · simp [R, r, hfibs]
    · rw [PowerSeries.coeff_succ_mul_X,
        ite_eq_left_iff.mpr fun _ ↦ by omega, ite_eq_left_iff.mpr fun _ ↦ by omega,
        ite_eq_left_iff.mpr fun _ ↦ by omega, ite_eq_left_iff.mpr fun _ ↦ by omega,
        ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega,
        ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega,
        show k + 6 - 2 = k + 4 by omega, show k + 6 - 3 = k + 3 by omega,
        show k + 6 - 4 = k + 2 by omega, show k + 6 - 5 = k + 1 by omega]
      simp only [R, r, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
        one_ne_zero, and_false, ↓reduceIte]
      have hf3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have hf4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
      have hf5 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
      have hf6 : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
      have hf7 : Nat.fib (k + 7) = Nat.fib (k + 5) + Nat.fib (k + 6) := Nat.fib_add_two
      push_cast [hf7, hf6, hf5, hf4, hf3]; ring
  have hzero : (1 - PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 *
      (5 * totalSemiperimeterGF - R) = 0 := by
    linear_combination 5 * totalSemiperimeterGF_cleared_eq - hR
  have hcoeff := congrArg (PowerSeries.coeff n) (sub_eq_zero.mp (cancel_unit_left (by simp) hzero))
  rw [show (5 : ℤ⟦X⟧) * totalSemiperimeterGF = PowerSeries.C 5 * totalSemiperimeterGF by
      rw [map_ofNat], PowerSeries.coeff_C_mul, coeff_totalSemiperimeterGF] at hcoeff
  dsimp only [R, r] at hcoeff
  rw [PowerSeries.coeff_mk, ite_eq_right_iff.mpr fun _ ↦ by omega] at hcoeff
  zify; linarith

/-- Real-valued closed form $S_n = \frac{2}{5}(n + 6) F_n + \frac{n}{5} F_{n+1} - 1$ ($n \ge 1$). -/
theorem totalSemiperimeter_eq_real {n : ℕ} (hn : 1 ≤ n) :
    (totalSemiperimeter n : ℝ) =
      (2 / 5 : ℝ) * ((n : ℝ) + 6) * (Nat.fib n : ℝ) +
        ((n : ℝ) / 5) * (Nat.fib (n + 1) : ℝ) - 1 := by
  have h5 : (5 : ℝ) * (totalSemiperimeter n : ℝ) + 5 =
      2 * ((n : ℝ) + 6) * (Nat.fib n : ℝ) + (n : ℝ) * (Nat.fib (n + 1) : ℝ) := by
    exact_mod_cast five_mul_totalSemiperimeter_add_five hn
  linarith

/-- Normalized average semiperimeter `avgSemiperimeter n / n` converges to $(5 + \sqrt{5}) / 10$. -/
theorem tendsto_avgSemiperimeter_div_nat :
    Filter.Tendsto (fun n : ℕ ↦ avgSemiperimeter n / (n : ℝ))
      Filter.atTop (nhds ((5 + Real.sqrt 5) / 10)) := by
  have hlim : (2 / 5 : ℝ) + (12 / 5 : ℝ) * 0 + (1 / 5 : ℝ) * Real.goldenRatio - 0 * 0 =
      (5 + Real.sqrt 5) / 10 := by rw [Real.goldenRatio]; ring
  rw [← hlim]
  have hbase : Filter.Tendsto
      (fun n : ℕ ↦ (2 / 5 : ℝ) + (12 / 5 : ℝ) * ((1 : ℝ) / (n : ℝ)) +
        (1 / 5 : ℝ) * ((Nat.fib (n + 1) : ℝ) / (Nat.fib n : ℝ)) -
        ((1 : ℝ) / (n : ℝ)) * ((1 : ℝ) / (Nat.fib n : ℝ)))
      Filter.atTop
      (nhds ((2 / 5 : ℝ) + (12 / 5 : ℝ) * 0 + (1 / 5 : ℝ) * Real.goldenRatio - 0 * 0)) :=
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat)).add
      (tendsto_const_nhds.mul tendsto_fib_succ_div_fib)).sub
      (tendsto_one_div_atTop_nhds_zero_nat.mul tendsto_inv_fib)
  refine hbase.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hfn_ne : (Nat.fib n : ℝ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr hn).ne'
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [avgSemiperimeter_def, fibPolysOfArea_card, totalSemiperimeter_eq_real hn]
  field_simp [hfn_ne, hn_ne]; ring

/-- Asymptotic equivalence `avgSemiperimeter ~ ((5 + √5) / 10) * n` as $n \to \infty$. -/
theorem isEquivalent_avgSemiperimeter :
    Asymptotics.IsEquivalent Filter.atTop avgSemiperimeter
      (fun n : ℕ ↦ ((5 + Real.sqrt 5) / 10) * (n : ℝ)) := by
  have hc_ne : ((5 + Real.sqrt 5) / 10 : ℝ) ≠ 0 := by positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv := tendsto_avgSemiperimeter_div_nat.mul_const (((5 + Real.sqrt 5) / 10 : ℝ))⁻¹
    rw [mul_inv_cancel₀ hc_ne] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Pi.div_apply]; field_simp [hc_ne, hn_ne]
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    exact mul_ne_zero hc_ne hn_ne

end TotalSemiperimeter


end Papers.arxiv_2609_30097
