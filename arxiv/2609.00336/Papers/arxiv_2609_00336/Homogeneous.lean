module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Goncalo Oliveira, "Critical points of point charge potentials along lines", arXiv:2609.00336,
https://arxiv.org/abs/2609.00336. Original paper copyright (c) 2026 Goncalo Oliveira, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Topology.Circle.MapDegree
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Homogeneous Weinstein Polynomials on the Plane

Self-contained local model for on-axis critical points of planar generalized axially symmetric
potentials (`U_{aa} + U_{bb} + (p / b) U_b = 0`), establishing one-dimensionality of the
homogeneous Weinstein subspace, non-vanishing of gradients away from the origin, and homotopy of
the normalized unit-circle gradient map to `p = 0`.

## Main declarations

* `Papers.arxiv_2609_00336.weinsteinCoeff`, `Papers.arxiv_2609_00336.weinsteinPoly`:
  normalized homogeneous polynomials `P_{k,p}(a, b)` of degree `k` solving the Weinstein equation.
* `Papers.arxiv_2609_00336.weinsteinHomogSubmodule`,
  `Papers.arxiv_2609_00336.eq_eval_smul_weinsteinPoly_of_mem`,
  `Papers.arxiv_2609_00336.finrank_weinsteinHomogSubmodule`: one-dimensionality of the
  homogeneous even-in-`b` Weinstein solution space (`p ≥ 0`).
* `Papers.arxiv_2609_00336.eval_weinsteinPoly_zero`: identification
  `P_{k,0}(a, b) = \mathrm{Re}((a + ib)^k)` at `p = 0`.
* `Papers.arxiv_2609_00336.mvPolyGrad`, `Papers.arxiv_2609_00336.mvPolyUnitGrad`,
  `Papers.arxiv_2609_00336.weinsteinUnitGrad`: polynomial gradients on
  `EuclideanSpace ℝ (Fin 2)` and normalized unit-circle gradient maps `C(Circle, Circle)`.
* `Papers.arxiv_2609_00336.mvPolyGrad_weinsteinPoly_ne_zero`,
  `Papers.arxiv_2609_00336.homotopic_weinsteinUnitGrad_zero`: non-vanishing gradient off the
  origin and homotopy to `p = 0` for `1 ≤ k` and `0 ≤ p`.

## Source correspondence

* `line_restriction.tex`:
  - `\label{lem:homogeneous}`, `\label{eq:Pexpansion}`:
    `Papers.arxiv_2609_00336.weinsteinCoeff`, `Papers.arxiv_2609_00336.weinsteinPoly`,
    `Papers.arxiv_2609_00336.weinsteinHomogSubmodule`,
    `Papers.arxiv_2609_00336.eq_eval_smul_weinsteinPoly_of_mem`,
    `Papers.arxiv_2609_00336.finrank_weinsteinHomogSubmodule`,
    `Papers.arxiv_2609_00336.eval_weinsteinPoly_zero`,
    `Papers.arxiv_2609_00336.mvPolyGrad_weinsteinPoly_ne_zero`,
    `Papers.arxiv_2609_00336.weinsteinUnitGrad`,
    `Papers.arxiv_2609_00336.homotopic_weinsteinUnitGrad_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Real
open scoped BigOperators

namespace Papers.arxiv_2609_00336

private lemma fin2_eta (v : Fin 2 → ℝ) : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
private lemma euc2_eta (z : EuclideanSpace ℝ (Fin 2)) : z = !₂[z 0, z 1] := by
  ext i; fin_cases i <;> rfl

/-! ### 1. Normalized Weinstein coefficients and homogeneous polynomials -/

/-- Recursive coefficients `c_j` of the normalized degree-`k` Weinstein homogeneous polynomial
`∑ j, c_j a^{k - 2j} b^{2j}` solving `P_{aa} + P_{bb} + (p / b) P_b = 0`. -/
def weinsteinCoeff (k : ℕ) (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 =>
    -(((k : ℝ) - 2 * (j : ℝ)) * ((k : ℝ) - 2 * (j : ℝ) - 1) /
        ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1 + p))) *
      weinsteinCoeff k p j

@[simp, grind =] theorem weinsteinCoeff_zero (k : ℕ) (p : ℝ) : weinsteinCoeff k p 0 = 1 := rfl
@[simp, grind =] theorem weinsteinCoeff_succ (k : ℕ) (p : ℝ) (j : ℕ) :
    weinsteinCoeff k p (j + 1) =
      -(((k : ℝ) - 2 * (j : ℝ)) * ((k : ℝ) - 2 * (j : ℝ) - 1) /
          ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1 + p))) *
        weinsteinCoeff k p j := rfl

/-- For `j > k / 2`, the normalized Weinstein coefficient vanishes. -/
theorem weinsteinCoeff_eq_zero_of_lt {k j : ℕ} (p : ℝ) (hj : k / 2 < j) :
    weinsteinCoeff k p j = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | heq
    · rw [weinsteinCoeff_succ, ih hlt, mul_zero]
    · rw [weinsteinCoeff_succ]
      have hnum : ((k : ℝ) - 2 * (j : ℝ)) * ((k : ℝ) - 2 * (j : ℝ) - 1) = 0 := by
        rcases show k = 2 * j ∨ k = 2 * j + 1 by omega with rfl | rfl <;> push_cast <;> ring
      rw [hnum, zero_div, neg_zero, zero_mul]

/-- Each Weinstein coefficient depends continuously on `p ≥ 0`. -/
theorem continuousOn_weinsteinCoeff (k j : ℕ) :
    ContinuousOn (fun p : ℝ ↦ weinsteinCoeff k p j) (Set.Ici 0) := by
  induction j with
  | zero => simpa only [weinsteinCoeff_zero] using continuousOn_const
  | succ j ih =>
    simp only [weinsteinCoeff_succ]
    refine (ContinuousOn.neg (ContinuousOn.div continuousOn_const (by fun_prop) ?_)).mul ih
    intro p (hp : 0 ≤ p); positivity

/-- At `p = 0`, `weinsteinCoeff k 0 j = (-1) ^ j * (k.choose (2 * j))`. -/
theorem weinsteinCoeff_zero_eq_choose (k j : ℕ) :
    weinsteinCoeff k 0 j = (-1 : ℝ) ^ j * (k.choose (2 * j) : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [weinsteinCoeff_succ, ih]
    have hbin : (k.choose (2 * (j + 1)) : ℝ) * ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1)) =
        ((k : ℝ) - 2 * (j : ℝ)) * ((k : ℝ) - 2 * (j : ℝ) - 1) * (k.choose (2 * j) : ℝ) := by
      by_cases hk : 2 * j + 2 ≤ k
      · have h1n : (k.choose (2 * j + 1) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) =
            (k.choose (2 * j) : ℝ) * ((k - 2 * j : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq k (2 * j)
        have h2n : (k.choose (2 * j + 2) : ℝ) * ((2 * j + 2 : ℕ) : ℝ) =
            (k.choose (2 * j + 1) : ℝ) * ((k - (2 * j + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq k (2 * j + 1)
        rw [Nat.cast_sub (by omega)] at h1n h2n; push_cast at h1n h2n
        rw [show 2 * (j + 1) = 2 * j + 2 by omega]
        linear_combination (2 * (j : ℝ) + 1) * h2n + ((k : ℝ) - 2 * (j : ℝ) - 1) * h1n
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
        rcases show k = 2 * j ∨ k = 2 * j + 1 ∨ k < 2 * j by omega with rfl | rfl | hk0
        · push_cast; ring
        · push_cast; ring
        · rw [Nat.choose_eq_zero_of_lt hk0, Nat.cast_zero, mul_zero]
    rw [pow_succ]; field_simp [(by positivity : (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1 + 0) ≠ 0)]
    linarith [hbin]

/-- The normalized homogeneous Weinstein polynomial `P_{k,p} ∈ ℝ[X₀, X₁]` of degree `k`,
even in `X₁` and having coefficient `1` at `X₀^k`. -/
def weinsteinPoly (k : ℕ) (p : ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ j ∈ Finset.range (k / 2 + 1),
    MvPolynomial.C (weinsteinCoeff k p j) * MvPolynomial.X 0 ^ (k - 2 * j) *
      MvPolynomial.X 1 ^ (2 * j)

/-- Definitional unfolding of `weinsteinPoly`. -/
theorem weinsteinPoly_def (k : ℕ) (p : ℝ) :
    weinsteinPoly k p = ∑ j ∈ Finset.range (k / 2 + 1),
      MvPolynomial.C (weinsteinCoeff k p j) * MvPolynomial.X 0 ^ (k - 2 * j) *
        MvPolynomial.X 1 ^ (2 * j) := rfl

private def weinsteinSum (k : ℕ) (c : ℕ → ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ j ∈ Finset.range (k / 2 + 1),
    MvPolynomial.C (c j) * MvPolynomial.X 0 ^ (k - 2 * j) * MvPolynomial.X 1 ^ (2 * j)

private lemma weinsteinPoly_eq_sum (k : ℕ) (p : ℝ) :
    weinsteinPoly k p = weinsteinSum k (weinsteinCoeff k p) := rfl

/-- `weinsteinPoly k p` is homogeneous of degree `k`. -/
theorem isHomogeneous_weinsteinPoly (k : ℕ) (p : ℝ) : (weinsteinPoly k p).IsHomogeneous k := by
  rw [weinsteinPoly_def]; refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have h := (MvPolynomial.isHomogeneous_C_mul_X_pow (weinsteinCoeff k p j) (0 : Fin 2)
    (k - 2 * j)).mul (MvPolynomial.isHomogeneous_X_pow (R := ℝ) (1 : Fin 2) (2 * j))
  rwa [show (k - 2 * j) + 2 * j = k by omega] at h

/-- Evaluating `P` after substituting `X₁ ↦ -X₁` equals evaluating `P` at `(a, -b)`. -/
theorem eval_aeval_neg_X1 (a b : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.eval ![a, b] (MvPolynomial.aeval ![MvPolynomial.X (R := ℝ) 0,
      -MvPolynomial.X 1] P) = MvPolynomial.eval ![a, -b] P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => fin_cases i <;> simp [hP]

/-- `weinsteinPoly k p` is invariant under substituting `X₁ ↦ -X₁`. -/
theorem aeval_neg_weinsteinPoly (k : ℕ) (p : ℝ) :
    MvPolynomial.aeval ![MvPolynomial.X (R := ℝ) 0, -MvPolynomial.X 1] (weinsteinPoly k p) =
      weinsteinPoly k p := by
  rw [weinsteinPoly_def, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Even.neg_pow (even_two_mul j)]; rfl

/-- Evaluating `weinsteinPoly k p` is even in the second coordinate. -/
theorem eval_neg_weinsteinPoly (k : ℕ) (p a b : ℝ) :
    MvPolynomial.eval ![a, -b] (weinsteinPoly k p) =
      MvPolynomial.eval ![a, b] (weinsteinPoly k p) := by
  rw [← eval_aeval_neg_X1, aeval_neg_weinsteinPoly]

/-- On the `a`-axis (`b = 0`), `weinsteinPoly k p` evaluates to `a ^ k`. -/
@[simp] theorem eval_axis_weinsteinPoly (k : ℕ) (p a : ℝ) :
    MvPolynomial.eval ![a, 0] (weinsteinPoly k p) = a ^ k := by
  rw [weinsteinPoly_def, map_sum, Finset.sum_eq_single 0] <;> simp +contextual [zero_pow]

/-- At `(1, 0)`, `weinsteinPoly k p` evaluates to `1`. -/
@[simp] theorem eval_one_zero_weinsteinPoly (k : ℕ) (p : ℝ) :
    MvPolynomial.eval ![1, 0] (weinsteinPoly k p) = 1 := by simp

/-- `weinsteinPoly k p` is nonzero for every `k` and `p`. -/
theorem weinsteinPoly_ne_zero (k : ℕ) (p : ℝ) : weinsteinPoly k p ≠ 0 := fun h ↦ by
  have h1 := congrArg (MvPolynomial.eval ![1, 0]) h; simp at h1

/-- The coefficient of `X₀^k` in `weinsteinPoly k p` is `1`. -/
theorem coeff_weinsteinPoly_X0_pow (k : ℕ) (p : ℝ) :
    (weinsteinPoly k p).coeff (Finsupp.single 0 k) = 1 := by
  rw [weinsteinPoly_def, MvPolynomial.coeff_sum, Finset.sum_eq_single 0]
  · simp [MvPolynomial.X_pow_eq_monomial]
  · intro j _ hj
    have hj0 : Finsupp.single (0 : Fin 2) (k - 2 * j) + Finsupp.single 1 (2 * j) ≠
        Finsupp.single 0 k := fun h ↦ by
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at h1; omega
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.coeff_monomial, ite_eq_right (fun h ↦ absurd h hj0)]
  · simp

private lemma C_mul_X_pow_mul_X_pow_eq_monomial (c : ℝ) (a b : ℕ) :
    MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) c := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial]; simp

private lemma pderiv0_term (c : ℝ) (a b : ℕ) : MvPolynomial.pderiv (0 : Fin 2)
    (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) =
    MvPolynomial.C (c * (a : ℝ)) * MvPolynomial.X 0 ^ (a - 1) * MvPolynomial.X 1 ^ b := by
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_pow]
  simp only [MvPolynomial.pderiv_X, Pi.single_apply]; norm_num
  rw [← map_natCast MvPolynomial.C]; ring

private lemma pderiv1_term (c : ℝ) (a b : ℕ) : MvPolynomial.pderiv (1 : Fin 2)
    (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) =
    MvPolynomial.C (c * (b : ℝ)) * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b - 1) := by
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_pow]
  simp only [MvPolynomial.pderiv_X, Pi.single_apply]; norm_num
  rw [← map_natCast MvPolynomial.C]; ring

private lemma pderiv0_sq_monomial_term (c : ℝ) (a b : ℕ) :
    MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.pderiv 0
        (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b)) =
      MvPolynomial.C (c * (a : ℝ) * ((a : ℝ) - 1)) *
        MvPolynomial.X 0 ^ (a - 2) * MvPolynomial.X 1 ^ b := by
  rw [pderiv0_term, pderiv0_term]
  rcases Nat.lt_or_ge a 2 with ha | ha
  · interval_cases a <;> simp
  · rw [Nat.cast_sub (by omega), Nat.cast_one, show a - 1 - 1 = a - 2 by omega, mul_assoc]

private lemma pderiv1_weinstein_term (c p : ℝ) (a b : ℕ) :
    MvPolynomial.X (1 : Fin 2) * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1
        (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b)) +
      MvPolynomial.C p * MvPolynomial.pderiv 1
        (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) =
      MvPolynomial.C (c * (b : ℝ) * ((b : ℝ) - 1 + p)) *
        MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b - 1) := by
  rw [pderiv1_term, pderiv1_term]
  rcases Nat.lt_or_ge b 2 with hb | hb
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hb) with hb0 | rfl
    · simp [Nat.lt_one_iff.1 hb0]
    · simp; ring
  · have hxp : MvPolynomial.X (R := ℝ) (1 : Fin 2) ^ (b - 1) =
        MvPolynomial.X 1 * MvPolynomial.X 1 ^ (b - 2) := by
      rw [← pow_succ', show b - 2 + 1 = b - 1 by omega]
    rw [Nat.cast_sub (by omega), Nat.cast_one, show b - 1 - 1 = b - 2 by omega, hxp]
    simp only [MvPolynomial.C_add, MvPolynomial.C_mul]; ring

private lemma weinstein_sum_split (k : ℕ) (p : ℝ) (c : ℕ → ℝ) :
    MvPolynomial.X 1 * (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (weinsteinSum k c)) +
        MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (weinsteinSum k c))) +
      MvPolynomial.C p * MvPolynomial.pderiv 1 (weinsteinSum k c) =
      ∑ j ∈ Finset.range (k / 2),
        MvPolynomial.C (c j * ((k : ℝ) - 2 * (j : ℝ)) * ((k : ℝ) - 2 * (j : ℝ) - 1) +
              c (j + 1) * (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1 + p)) *
          MvPolynomial.X 0 ^ (k - 2 * j - 2) * MvPolynomial.X 1 ^ (2 * j + 1) := by
  let t0 (j : ℕ) : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 * MvPolynomial.pderiv 0
    (MvPolynomial.pderiv 0 (MvPolynomial.C (c j) * MvPolynomial.X 0 ^ (k - 2 * j) *
      MvPolynomial.X 1 ^ (2 * j)))
  let t1 (j : ℕ) : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 * MvPolynomial.pderiv 1
    (MvPolynomial.pderiv 1 (MvPolynomial.C (c j) * MvPolynomial.X 0 ^ (k - 2 * j) *
      MvPolynomial.X 1 ^ (2 * j))) +
    MvPolynomial.C p * MvPolynomial.pderiv 1
      (MvPolynomial.C (c j) * MvPolynomial.X 0 ^ (k - 2 * j) * MvPolynomial.X 1 ^ (2 * j))
  have h0 : ∑ j ∈ Finset.range (k / 2 + 1), t0 j = ∑ j ∈ Finset.range (k / 2),
      MvPolynomial.C (c j * ((k : ℝ) - 2 * (j : ℝ)) * ((k : ℝ) - 2 * (j : ℝ) - 1)) *
        MvPolynomial.X 0 ^ (k - 2 * j - 2) * MvPolynomial.X 1 ^ (2 * j + 1) := by
    rw [Finset.sum_range_succ]
    have hlast : t0 (k / 2) = 0 := by
      dsimp only [t0]; rw [pderiv0_sq_monomial_term]
      rcases show k - 2 * (k / 2) = 0 ∨ k - 2 * (k / 2) = 1 by omega with h | h <;> simp [h]
    rw [hlast, add_zero]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; dsimp only [t0]
    rw [pderiv0_sq_monomial_term, Nat.cast_sub (by omega : 2 * j ≤ k), pow_succ]; push_cast; ring
  have h1 : ∑ j ∈ Finset.range (k / 2 + 1), t1 j = ∑ j ∈ Finset.range (k / 2),
      MvPolynomial.C (c (j + 1) * (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1 + p)) *
        MvPolynomial.X 0 ^ (k - 2 * j - 2) * MvPolynomial.X 1 ^ (2 * j + 1) := by
    rw [Finset.sum_range_succ']
    have hz : t1 0 = 0 := by dsimp only [t1]; rw [pderiv1_weinstein_term]; simp
    rw [hz, add_zero]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [t1]
    rw [pderiv1_weinstein_term, show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
      show k - 2 * (j + 1) = k - 2 * j - 2 by omega]
    push_cast; congr 2; congr 1; ring
  have hsplit : MvPolynomial.X 1 * (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (weinsteinSum k c))
        + MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (weinsteinSum k c))) +
      MvPolynomial.C p * MvPolynomial.pderiv 1 (weinsteinSum k c) =
      (∑ j ∈ Finset.range (k / 2 + 1), t0 j) + ∑ j ∈ Finset.range (k / 2 + 1), t1 j := by
    simp only [weinsteinSum, t0, t1, map_sum, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
      add_assoc]
  rw [hsplit, h0, h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [MvPolynomial.C_add]; ring

/-- `weinsteinPoly k p` satisfies the polynomial Weinstein equation
`X₁ (∂₀² P + ∂₁² P) + p ∂₁ P = 0` for `0 ≤ p`. -/
theorem weinsteinPoly_pde (k : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    MvPolynomial.X 1 * (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (weinsteinPoly k p)) +
          MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (weinsteinPoly k p))) +
      MvPolynomial.C p * MvPolynomial.pderiv 1 (weinsteinPoly k p) = 0 := by
  rw [weinsteinPoly_eq_sum, weinstein_sum_split]
  refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [weinsteinCoeff_succ]
  have hden : (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1 + p) ≠ 0 := by positivity
  have hc : weinsteinCoeff k p j * ((k : ℝ) - 2 * (j : ℝ)) * ((k : ℝ) - 2 * (j : ℝ) - 1) +
      -(((k : ℝ) - 2 * (j : ℝ)) * ((k : ℝ) - 2 * (j : ℝ) - 1) /
          ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1 + p))) *
        weinsteinCoeff k p j * (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1 + p) = 0 := by
    field_simp [hden]; ring
  rw [hc, map_zero, zero_mul, zero_mul]

/-! ### 2. One-dimensionality of the Weinstein homogeneous subspace -/

private lemma neg_X1_pow (n : ℕ) :
    (-MvPolynomial.X (R := ℝ) (1 : Fin 2)) ^ n = (-1 : ℝ) ^ n • MvPolynomial.X 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, smul_mul_assoc, mul_neg, smul_neg, mul_neg_one, neg_smul, pow_succ]

/-- Coefficient formula for substituting `X₁ ↦ -X₁` in a bivariate polynomial. -/
theorem coeff_aeval_neg_X1 (P : MvPolynomial (Fin 2) ℝ) (d : Fin 2 →₀ ℕ) :
    (MvPolynomial.aeval ![MvPolynomial.X (R := ℝ) 0, -MvPolynomial.X 1] P).coeff d =
      (-1 : ℝ) ^ (d 1) * P.coeff d := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [map_add, hP, hQ, mul_add]
  | monomial m c =>
    have hmon : MvPolynomial.aeval ![MvPolynomial.X (R := ℝ) 0, -MvPolynomial.X 1]
        (MvPolynomial.monomial m c) = ((-1 : ℝ) ^ (m 1)) • MvPolynomial.monomial m c := by
      rw [MvPolynomial.aeval_monomial, ← MvPolynomial.C_eq_algebraMap,
        Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_X1_pow,
        mul_smul_comm, mul_smul_comm, ← mul_assoc, C_mul_X_pow_mul_X_pow_eq_monomial,
        show Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 (m 1) = m by
          ext i; fin_cases i <;> simp]
    rw [hmon, MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hmd : m = d
    · subst hmd; rfl
    · simp [MvPolynomial.coeff_monomial, hmd]

/-- A polynomial in `MvPolynomial (Fin 2) ℝ` is invariant under `X₁ ↦ -X₁` if and only if its
evaluation is even in the second coordinate. -/
theorem aeval_neg_X1_eq_self_iff_eval (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.aeval ![MvPolynomial.X (R := ℝ) 0, -MvPolynomial.X 1] P = P ↔
      ∀ a b : ℝ, MvPolynomial.eval ![a, -b] P = MvPolynomial.eval ![a, b] P :=
  ⟨fun h a b ↦ by rw [← eval_aeval_neg_X1, h],
   fun h ↦ MvPolynomial.funext fun v ↦ by rw [fin2_eta v, eval_aeval_neg_X1]; exact h (v 0) (v 1)⟩

/-- A polynomial in `MvPolynomial (Fin 2) ℝ` is invariant under `X₁ ↦ -X₁` if and only if all
monomials with odd `X₁`-degree vanish. -/
theorem aeval_neg_X1_eq_self_iff_coeff (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.aeval ![MvPolynomial.X (R := ℝ) 0, -MvPolynomial.X 1] P = P ↔
      ∀ d : Fin 2 →₀ ℕ, Odd (d 1) → P.coeff d = 0 := by
  refine ⟨fun h d hd ↦ ?_, fun h ↦ ?_⟩
  · have hc := congrArg (fun Q : MvPolynomial (Fin 2) ℝ ↦ Q.coeff d) h
    rw [coeff_aeval_neg_X1, hd.neg_one_pow] at hc; linarith
  · ext d; rw [coeff_aeval_neg_X1]
    rcases Nat.even_or_odd (d 1) with he | ho
    · rw [he.neg_one_pow, one_mul]
    · rw [ho.neg_one_pow, h d ho, mul_zero]

/-- The `ℝ`-submodule of degree-`k` homogeneous polynomials in `ℝ[X₀, X₁]`, even in `X₁`, that
solve the Weinstein equation `P_{aa} + P_{bb} + (p / b) P_b = 0` away from `b = 0`. -/
def weinsteinHomogSubmodule (k : ℕ) (p : ℝ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) where
  carrier :=
    { P |
      P.IsHomogeneous k ∧
      (∀ a b : ℝ, MvPolynomial.eval ![a, -b] P = MvPolynomial.eval ![a, b] P) ∧
      ∀ a b : ℝ, b ≠ 0 →
        MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
            MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P)) +
          (p / b) * MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 1 P) = 0 }
  zero_mem' := by simp [MvPolynomial.isHomogeneous_zero]
  add_mem' {P Q} hP hQ := by
    refine ⟨hP.1.add hQ.1, fun a b ↦ by simp [hP.2.1 a b, hQ.2.1 a b], fun a b hb ↦ ?_⟩
    have h1 := hP.2.2 a b hb; have h2 := hQ.2.2 a b hb
    simp only [map_add] at h1 h2 ⊢; linarith
  smul_mem' r {P} hP := by
    refine ⟨(MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k).smul_mem r hP.1,
      fun a b ↦ by simp [Algebra.smul_def, hP.2.1 a b], fun a b hb ↦ ?_⟩
    have h1 := hP.2.2 a b hb
    simp only [Derivation.map_smul, ← smul_add]
    rw [Algebra.smul_def, Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap,
      map_mul, map_mul, MvPolynomial.eval_C]
    linear_combination r * h1

/-- Definitional unfolding of `weinsteinHomogSubmodule`. -/
theorem weinsteinHomogSubmodule_def (k : ℕ) (p : ℝ) :
    (weinsteinHomogSubmodule k p : Set (MvPolynomial (Fin 2) ℝ)) =
      { P |
        P.IsHomogeneous k ∧
        (∀ a b : ℝ, MvPolynomial.eval ![a, -b] P = MvPolynomial.eval ![a, b] P) ∧
        ∀ a b : ℝ, b ≠ 0 →
          MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
              MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P)) +
            (p / b) * MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 1 P) = 0 } := rfl

@[simp, grind =]
theorem mem_weinsteinHomogSubmodule {k : ℕ} {p : ℝ} {P : MvPolynomial (Fin 2) ℝ} :
    P ∈ weinsteinHomogSubmodule k p ↔
      P.IsHomogeneous k ∧
      (∀ a b : ℝ, MvPolynomial.eval ![a, -b] P = MvPolynomial.eval ![a, b] P) ∧
      ∀ a b : ℝ, b ≠ 0 →
        MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
            MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P)) +
          (p / b) * MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 1 P) = 0 := Iff.rfl

/-- Characterization of `weinsteinHomogSubmodule` using the polynomial Weinstein PDE. -/
theorem mem_weinsteinHomogSubmodule_iff_pde {k : ℕ} {p : ℝ} {P : MvPolynomial (Fin 2) ℝ} :
    P ∈ weinsteinHomogSubmodule k p ↔
      P.IsHomogeneous k ∧
      (∀ a b : ℝ, MvPolynomial.eval ![a, -b] P = MvPolynomial.eval ![a, b] P) ∧
      MvPolynomial.X 1 * (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
            MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P)) +
        MvPolynomial.C p * MvPolynomial.pderiv 1 P = 0 := by
  rw [mem_weinsteinHomogSubmodule]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun hpde a b hb ↦ ?_⟩
  · have hs (i : Fin 2) : ((![Set.univ, { b : ℝ | b ≠ 0 }] : Fin 2 → Set ℝ) i).Infinite := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact Set.infinite_univ
      · exact (Set.infinite_univ.sdiff (Set.finite_singleton 0)).mono
          (fun _ hy ↦ hy.2 : Set.univ \ {(0 : ℝ)} ⊆ { b : ℝ | b ≠ 0 })
    refine MvPolynomial.funext_set _ hs fun x hx ↦ ?_
    have hx1 : x 1 ≠ 0 := hx 1 trivial; rw [fin2_eta x]
    simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero]
    have hmul : x 1 * (MvPolynomial.eval ![x 0, x 1] (MvPolynomial.pderiv 0
          (MvPolynomial.pderiv 0 P) + MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P)) +
        (p / x 1) * MvPolynomial.eval ![x 0, x 1] (MvPolynomial.pderiv 1 P)) = 0 := by
      rw [h (x 0) (x 1) hx1, mul_zero]
    have hval1 : (![x 0, x 1] : Fin 2 → ℝ) 1 = x 1 := rfl
    rw [hval1]; rw [map_add] at hmul; field_simp [hx1] at hmul; exact hmul
  · have hev := congrArg (MvPolynomial.eval ![a, b]) hpde
    simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero] at hev
    have hval1 : (![a, b] : Fin 2 → ℝ) 1 = b := rfl; rw [hval1] at hev
    have hmul : b * (MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
          MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P)) +
        (p / b) * MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 1 P)) = 0 := by
      rw [map_add]; field_simp [hb]; exact hev
    exact (mul_eq_zero.1 hmul).resolve_left hb

/-- For `0 ≤ p`, `weinsteinPoly k p` belongs to `weinsteinHomogSubmodule k p`. -/
theorem weinsteinPoly_mem_weinsteinHomogSubmodule (k : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    weinsteinPoly k p ∈ weinsteinHomogSubmodule k p :=
  mem_weinsteinHomogSubmodule_iff_pde.2
    ⟨isHomogeneous_weinsteinPoly k p, eval_neg_weinsteinPoly k p, weinsteinPoly_pde k hp⟩

private lemma deg_eq_of_coeff_ne_zero {k : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP : P.IsHomogeneous k) {d : Fin 2 →₀ ℕ} (hd : P.coeff d ≠ 0) : d 0 + d 1 = k := by
  have h := hP hd
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two] at h
  simpa using h

private lemma isHomogeneous_even_expansion {k : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hdeg : P.IsHomogeneous k)
    (heven : ∀ a b : ℝ, MvPolynomial.eval ![a, -b] P = MvPolynomial.eval ![a, b] P) :
    ∃ c : ℕ → ℝ, P = weinsteinSum k c := by
  have hev' := (aeval_neg_X1_eq_self_iff_coeff P).1 ((aeval_neg_X1_eq_self_iff_eval P).2 heven)
  let m (j : ℕ) : Fin 2 →₀ ℕ :=
    Finsupp.single (0 : Fin 2) (k - 2 * j) + Finsupp.single 1 (2 * j)
  refine ⟨fun j ↦ P.coeff (m j), ?_⟩
  ext d; rw [weinsteinSum, MvPolynomial.coeff_sum]
  by_cases hcd : P.coeff d = 0
  · rw [hcd]; symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [C_mul_X_pow_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs with hm
    · change m i = d at hm; rw [hm]; exact hcd
    · rfl
  · have hdsum := deg_eq_of_coeff_ne_zero hdeg hcd
    obtain ⟨j, hj⟩ := (Nat.even_or_odd (d 1)).resolve_right fun ho ↦ hcd (hev' d ho)
    have hj' : d 1 = 2 * j := by omega
    have hdeq : d = m j := by ext i; fin_cases i <;> simp [m, hj']; omega
    rw [Finset.sum_eq_single j]
    · simp [C_mul_X_pow_mul_X_pow_eq_monomial, hdeq, m]
    · intro i _ hij
      have hne : m i ≠ d := fun h ↦ hij (by
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp [m, hj'] at h1; omega)
      rw [C_mul_X_pow_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial,
        ite_eq_right (fun h ↦ absurd h hne)]
    · intro hjmem; exact absurd (Finset.mem_range.2 (by omega)) hjmem

/-- Every polynomial in `weinsteinHomogSubmodule k p` (`0 ≤ p`) is the scalar multiple of
`weinsteinPoly k p` by its value at `(1, 0)`. -/
theorem eq_eval_smul_weinsteinPoly_of_mem {k : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {P : MvPolynomial (Fin 2) ℝ} (hP : P ∈ weinsteinHomogSubmodule k p) :
    P = MvPolynomial.eval ![1, 0] P • weinsteinPoly k p := by
  rw [mem_weinsteinHomogSubmodule_iff_pde] at hP; rcases hP with ⟨hdeg, heven, hpde⟩
  obtain ⟨c, rfl⟩ := isHomogeneous_even_expansion hdeg heven
  have hev0 : MvPolynomial.eval ![1, 0] (weinsteinSum k c) = c 0 := by
    rw [weinsteinSum, map_sum, Finset.sum_eq_single 0] <;> simp +contextual [zero_pow]
  rw [hev0]; rw [weinstein_sum_split] at hpde
  have hrec : ∀ j < k / 2, c (j + 1) = -(((k : ℝ) - 2 * (j : ℝ)) *
      ((k : ℝ) - 2 * (j : ℝ) - 1) / ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1 + p))) * c j := by
    intro j hj
    let d : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) (k - 2 * j - 2) + Finsupp.single 1 (2 * j + 1)
    have hc0 := congrArg (fun Q : MvPolynomial (Fin 2) ℝ ↦ Q.coeff d) hpde
    rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum, Finset.sum_eq_single j] at hc0
    · rw [C_mul_X_pow_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hc0
      simp only [d, ↓reduceIte, Finsupp.coe_zero, Pi.zero_apply] at hc0
      field_simp [(by positivity : (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1 + p) ≠ 0)]; linarith
    · intro i _ hij
      have hne : Finsupp.single (0 : Fin 2) (k - 2 * i - 2) + Finsupp.single 1 (2 * i + 1) ≠ d :=
        fun h ↦ hij (by
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp [d] at h1; omega)
      rw [C_mul_X_pow_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial,
        ite_eq_right (fun h ↦ absurd h hne)]
    · intro hjmem; exact absurd (Finset.mem_range.2 hj) hjmem
  have hcoeff_eq : ∀ j ≤ k / 2, c j = c 0 * weinsteinCoeff k p j := fun j hj ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [hrec j (by omega), weinsteinCoeff_succ, ih (by omega)]; ring
  rw [weinsteinPoly_eq_sum, weinsteinSum, weinsteinSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
  rw [hcoeff_eq j (by omega), Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap,
    ← mul_assoc, ← mul_assoc, ← MvPolynomial.C_mul]

/-- For `0 ≤ p`, `weinsteinHomogSubmodule k p` is spanned by `weinsteinPoly k p`. -/
theorem weinsteinHomogSubmodule_eq_span (k : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    weinsteinHomogSubmodule k p = Submodule.span ℝ {weinsteinPoly k p} :=
  le_antisymm (fun _ hP ↦ by
      rw [eq_eval_smul_weinsteinPoly_of_mem hp hP]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
    (Submodule.span_le.2 (Set.singleton_subset_iff.2
      (weinsteinPoly_mem_weinsteinHomogSubmodule k hp)))

/-- For `0 ≤ p`, the subspace `weinsteinHomogSubmodule k p` of homogeneous degree-`k`
even-in-`b` Weinstein polynomials is one-dimensional over `ℝ`. -/
theorem finrank_weinsteinHomogSubmodule (k : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    Module.finrank ℝ (weinsteinHomogSubmodule k p) = 1 := by
  rw [weinsteinHomogSubmodule_eq_span k hp]
  exact finrank_span_singleton (weinsteinPoly_ne_zero k p)

/-- Any polynomial `P ∈ weinsteinHomogSubmodule k p` (`0 ≤ p`) whose `a^k` coefficient equals `1`
coincides with `weinsteinPoly k p`. -/
theorem eq_weinsteinPoly_of_mem_of_coeff_eq_one {k : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {P : MvPolynomial (Fin 2) ℝ} (hP : P ∈ weinsteinHomogSubmodule k p)
    (hcoeff : P.coeff (Finsupp.single 0 k) = 1) :
    P = weinsteinPoly k p := by
  have h1 : P.coeff (Finsupp.single 0 k) =
      MvPolynomial.eval ![1, 0] P * (weinsteinPoly k p).coeff (Finsupp.single 0 k) := by
    conv_lhs => rw [eq_eval_smul_weinsteinPoly_of_mem hp hP]
    simp
  rw [hcoeff, coeff_weinsteinPoly_X0_pow, mul_one] at h1
  rw [eq_eval_smul_weinsteinPoly_of_mem hp hP, ← h1, one_smul]

/-- At `p = 0`, `weinsteinPoly k 0` evaluates at `(a, b)` to `Re((a + ib)^k)`. -/
theorem eval_weinsteinPoly_zero (k : ℕ) (a b : ℝ) :
    MvPolynomial.eval ![a, b] (weinsteinPoly k 0) = ((a + b * Complex.I) ^ k).re := by
  rw [weinsteinPoly_def, map_sum, add_comm (a : ℂ) ((b : ℂ) * Complex.I), add_pow, Complex.re_sum]
  have hre : (∑ m ∈ Finset.range (k + 1),
        (((b : ℂ) * Complex.I) ^ m * (a : ℂ) ^ (k - m) * (k.choose m : ℂ)).re) =
      ∑ m ∈ Finset.range (k + 1), if Even m then
        ((-1 : ℝ) ^ (m / 2) * (k.choose m : ℝ)) * a ^ (k - m) * b ^ m else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_pow, show ((b : ℂ) ^ m * Complex.I ^ m) * (a : ℂ) ^ (k - m) * (k.choose m : ℂ) =
        ((a ^ (k - m) * b ^ m * (k.choose m : ℝ) : ℝ) : ℂ) * Complex.I ^ m by push_cast; ring,
      Complex.re_ofReal_mul]
    rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hj : Even (j + j) := ⟨j, rfl⟩
      have hI2 : (Complex.I ^ (2 * j)).re = (-1 : ℝ) ^ j := by rw [pow_mul, Complex.I_sq]; norm_cast
      simp only [hj, ↓reduceIte]
      rw [show j + j = 2 * j by omega, show (2 * j) / 2 = j by omega, hI2]; ring
    · have hj : ¬ Even (2 * j + 1) := by rintro ⟨t, ht⟩; omega
      have hI : Complex.I ^ (2 * j + 1) = (((-1 : ℝ) ^ j : ℝ) : ℂ) * Complex.I := by
        rw [pow_add, pow_mul, Complex.I_sq, pow_one]; push_cast; rfl
      simp only [hj, ↓reduceIte]; rw [hI, Complex.re_ofReal_mul, Complex.I_re, mul_zero, mul_zero]
  rw [hre, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun j ↦ 2 * j) (fun m ↦ m / 2)
    (fun j hj ↦ Finset.mem_filter.2
      ⟨Finset.mem_range.2 (by rw [Finset.mem_range] at hj; omega), ⟨j, by omega⟩⟩)
    (fun m hm ↦ by rw [Finset.mem_filter, Finset.mem_range] at hm; rw [Finset.mem_range]; omega)
    (fun j _ ↦ by omega)
    (fun m hm ↦ by rw [Finset.mem_filter] at hm; rcases hm.2 with ⟨t, rfl⟩; omega)
    (fun j _ ↦ by simp [weinsteinCoeff_zero_eq_choose, show (2 * j) / 2 = j by omega])

/-! ### 3. Polynomial gradients, polar ODE, non-vanishing, and circle degree -/

/-- The gradient `(∂₀ P(z), ∂₁ P(z))` of a polynomial `P ∈ ℝ[X₀, X₁]` at
`z : EuclideanSpace ℝ (Fin 2)`, viewed in `ℂ`. -/
def mvPolyGrad (P : MvPolynomial (Fin 2) ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ⟨MvPolynomial.eval ![z 0, z 1] (MvPolynomial.pderiv 0 P),
   MvPolynomial.eval ![z 0, z 1] (MvPolynomial.pderiv 1 P)⟩

/-- Definitional unfolding of `mvPolyGrad`. -/
theorem mvPolyGrad_def (P : MvPolynomial (Fin 2) ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    mvPolyGrad P z = ⟨MvPolynomial.eval ![z 0, z 1] (MvPolynomial.pderiv 0 P),
      MvPolynomial.eval ![z 0, z 1] (MvPolynomial.pderiv 1 P)⟩ := rfl

@[simp, grind =] theorem mvPolyGrad_re (P : MvPolynomial (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    (mvPolyGrad P z).re = MvPolynomial.eval ![z 0, z 1] (MvPolynomial.pderiv 0 P) := rfl
@[simp, grind =] theorem mvPolyGrad_im (P : MvPolynomial (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    (mvPolyGrad P z).im = MvPolynomial.eval ![z 0, z 1] (MvPolynomial.pderiv 1 P) := rfl
@[simp] theorem mvPolyGrad_zero (z : EuclideanSpace ℝ (Fin 2)) : mvPolyGrad 0 z = 0 := by
  apply Complex.ext <;> simp
@[simp] theorem mvPolyGrad_add (P Q : MvPolynomial (Fin 2) ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    mvPolyGrad (P + Q) z = mvPolyGrad P z + mvPolyGrad Q z := by apply Complex.ext <;> simp
@[simp] theorem mvPolyGrad_neg (P : MvPolynomial (Fin 2) ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    mvPolyGrad (-P) z = -mvPolyGrad P z := by apply Complex.ext <;> simp
@[simp] theorem mvPolyGrad_sub (P Q : MvPolynomial (Fin 2) ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    mvPolyGrad (P - Q) z = mvPolyGrad P z - mvPolyGrad Q z := by apply Complex.ext <;> simp
@[simp] theorem mvPolyGrad_smul (r : ℝ) (P : MvPolynomial (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : mvPolyGrad (r • P) z = (r : ℂ) * mvPolyGrad P z := by
  apply Complex.ext <;> simp [Algebra.smul_def]

private lemma mvPolyGrad_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : mvPolyGrad (∑ i ∈ s, f i) z = ∑ i ∈ s, mvPolyGrad (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [Finset.sum_insert h, ih]

/-- Evaluating `mvPolyGrad` at `!₂[a, b]`. -/
theorem mvPolyGrad_vec2 (P : MvPolynomial (Fin 2) ℝ) (a b : ℝ) :
    mvPolyGrad P !₂[a, b] = ⟨MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 0 P),
      MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 1 P)⟩ := rfl

private lemma continuous_mvPolyEval (P : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun v : Fin 2 → ℝ ↦ MvPolynomial.eval v P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.eval_C] using continuous_const
  | add P Q _ _ => simp only [map_add]; fun_prop
  | mul_X P i _ => simp only [map_mul, MvPolynomial.eval_X]; fun_prop

/-- The gradient map `mvPolyGrad P : EuclideanSpace ℝ (Fin 2) → ℂ` is continuous. -/
theorem continuous_mvPolyGrad (P : MvPolynomial (Fin 2) ℝ) : Continuous (mvPolyGrad P) := by
  have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ (mvPolyGrad P z).re) :=
    (continuous_mvPolyEval _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ (mvPolyGrad P z).im) :=
    (continuous_mvPolyEval _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  rw [show mvPolyGrad P = fun z ↦ ((mvPolyGrad P z).re : ℂ) + (mvPolyGrad P z).im * Complex.I from
    funext fun z ↦ (Complex.re_add_im _).symm]
  exact (Complex.continuous_ofReal.comp h0).add
    ((Complex.continuous_ofReal.comp h1).mul continuous_const)

/-- Partial derivative of a degree-`k` homogeneous polynomial is homogeneous of degree `k - 1`. -/
theorem isHomogeneous_pderiv {k : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP : P.IsHomogeneous k) (i : Fin 2) : (MvPolynomial.pderiv i P).IsHomogeneous (k - 1) := by
  intro d hd; rw [MvPolynomial.coeff_pderiv] at hd
  have hdeg := hP (left_ne_zero_of_mul hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg ⊢
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [Fin.sum_univ_two] at hdeg ⊢ <;> omega

/-- Evaluating a degree-`k` homogeneous polynomial scales by `r ^ k`. -/
theorem eval_smul_of_isHomogeneous {k : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP : P.IsHomogeneous k) (r a b : ℝ) :
    MvPolynomial.eval ![r * a, r * b] P = r ^ k * MvPolynomial.eval ![a, b] P := by
  conv_lhs => rw [← P.support_sum_monomial_coeff]
  conv_rhs => rw [← P.support_sum_monomial_coeff]
  simp only [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg := deg_eq_of_coeff_ne_zero hP (MvPolynomial.mem_support_iff.1 hd)
  have hmon (x y : ℝ) : MvPolynomial.eval ![x, y] (MvPolynomial.monomial d (P.coeff d)) =
      P.coeff d * x ^ d 0 * y ^ d 1 := by
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]
    simp [mul_assoc]
  rw [hmon, hmon, mul_pow, mul_pow, ← hdeg, pow_add]; ring

/-- Scaling homogeneity of `mvPolyGrad P` for a degree-`k` homogeneous polynomial `P`. -/
theorem mvPolyGrad_smul_vec_of_isHomogeneous {k : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP : P.IsHomogeneous k) (r : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    mvPolyGrad P (r • z) = ((r ^ (k - 1) : ℝ) : ℂ) * mvPolyGrad P z := by
  apply Complex.ext
  · simp only [mvPolyGrad_re, PiLp.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
    exact eval_smul_of_isHomogeneous (isHomogeneous_pderiv hP 0) r (z 0) (z 1)
  · simp only [mvPolyGrad_im, PiLp.smul_apply, smul_eq_mul, Complex.im_ofReal_mul]
    exact eval_smul_of_isHomogeneous (isHomogeneous_pderiv hP 1) r (z 0) (z 1)

/-- Chain rule for differentiating bivariate polynomial evaluation along two curves. -/
theorem hasDerivAt_eval_mvPoly (P : MvPolynomial (Fin 2) ℝ)
    {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ MvPolynomial.eval ![x s, y s] P)
      (x' * MvPolynomial.eval ![x t, y t] (MvPolynomial.pderiv 0 P) +
        y' * MvPolynomial.eval ![x t, y t] (MvPolynomial.pderiv 1 P)) t := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using hasDerivAt_const t r
  | add P Q hP hQ => simp only [map_add]; convert hP.add hQ using 1; ring
  | mul_X P i hP =>
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [Fin.isValue, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, mul_one,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero, map_add]
      convert hP.mul hx using 1; ring
    · simp only [Fin.isValue, map_mul, MvPolynomial.eval_X, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero,
        MvPolynomial.pderiv_X_self, mul_one, map_add]
      convert hP.mul hy using 1; ring

private lemma hasDerivAt_eval_fst (P : MvPolynomial (Fin 2) ℝ) (a b : ℝ) :
    HasDerivAt (fun s ↦ MvPolynomial.eval ![s, b] P)
      (MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 0 P)) a := by
  simpa using hasDerivAt_eval_mvPoly P (hasDerivAt_id a) (hasDerivAt_const a b)

private lemma hasDerivAt_eval_snd (P : MvPolynomial (Fin 2) ℝ) (a b : ℝ) :
    HasDerivAt (fun s ↦ MvPolynomial.eval ![a, s] P)
      (MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 1 P)) b := by
  simpa using hasDerivAt_eval_mvPoly P (hasDerivAt_const b a) (hasDerivAt_id b)

/-- On the `a`-axis, `mvPolyGrad (weinsteinPoly k p) !₂[a, 0]` equals `k * a ^ (k - 1)`. -/
theorem mvPolyGrad_weinsteinPoly_axis (k : ℕ) (p a : ℝ) :
    mvPolyGrad (weinsteinPoly k p) !₂[a, 0] = (((k : ℝ) * a ^ (k - 1) : ℝ) : ℂ) := by
  have hdx : HasDerivAt (fun s : ℝ ↦ s ^ k) ((k : ℝ) * a ^ (k - 1)) a := by
    simpa using (hasDerivAt_id a).fun_pow k
  have hdx' := hdx.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ eval_axis_weinsteinPoly k p s)
  have hdy_neg : HasDerivAt (fun s ↦ MvPolynomial.eval ![a, -s] (weinsteinPoly k p))
      (-MvPolynomial.eval ![a, 0] (MvPolynomial.pderiv 1 (weinsteinPoly k p))) (0 : ℝ) := by
    have h0 := (hasDerivAt_eval_snd (weinsteinPoly k p) a (-(0 : ℝ))).comp (0 : ℝ)
      (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def, neg_zero] using h0
  have hdy_neg' : HasDerivAt (fun s ↦ MvPolynomial.eval ![a, -s] (weinsteinPoly k p))
      (MvPolynomial.eval ![a, 0] (MvPolynomial.pderiv 1 (weinsteinPoly k p))) (0 : ℝ) :=
    (hasDerivAt_eval_snd (weinsteinPoly k p) a 0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ eval_neg_weinsteinPoly k p a s)
  apply Complex.ext
  · rw [mvPolyGrad_vec2, Complex.ofReal_re]
    exact (hasDerivAt_eval_fst (weinsteinPoly k p) a 0).unique hdx'
  · rw [mvPolyGrad_vec2, Complex.ofReal_im]; linarith [hdy_neg.unique hdy_neg']

private lemma euler_isHomogeneous {k : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP : P.IsHomogeneous k) :
    MvPolynomial.X 0 * MvPolynomial.pderiv 0 P +
      MvPolynomial.X 1 * MvPolynomial.pderiv 1 P = (k : ℝ) • P := by
  conv_lhs => rw [← P.support_sum_monomial_coeff]
  conv_rhs => rw [← P.support_sum_monomial_coeff]
  simp only [map_sum, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg := deg_eq_of_coeff_ne_zero hP (MvPolynomial.mem_support_iff.1 hd)
  rw [MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.X_mul_pderiv_monomial, ← add_smul, hdeg,
    ← Nat.cast_smul_eq_nsmul ℝ]

private lemma polar_second_deriv_identity {k : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP : P.IsHomogeneous k) :
    (-MvPolynomial.X 1 * MvPolynomial.pderiv 0
        (MvPolynomial.X 0 * MvPolynomial.pderiv 1 P -
          MvPolynomial.X 1 * MvPolynomial.pderiv 0 P) +
      MvPolynomial.X 0 * MvPolynomial.pderiv 1
        (MvPolynomial.X 0 * MvPolynomial.pderiv 1 P -
          MvPolynomial.X 1 * MvPolynomial.pderiv 0 P)) + ((k : ℝ) ^ 2) • P =
    (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) *
      (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
        MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P)) := by
  have heul := euler_isHomogeneous hP
  have hd0 := congrArg (MvPolynomial.pderiv 0) heul
  have hd1 := congrArg (MvPolynomial.pderiv 1) heul
  have hcomm := MvPolynomial.pderiv_comm 1 0 P
  simp only [map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
    one_mul, zero_mul, zero_add, Derivation.map_smul, hcomm, add_assoc] at hd0 hd1
  let X0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  let P0 := MvPolynomial.pderiv 0 P; let P1 := MvPolynomial.pderiv 1 P
  let P00 := MvPolynomial.pderiv 0 P0; let P01 := MvPolynomial.pderiv 0 P1
  let P11 := MvPolynomial.pderiv 1 P1
  let DP := X0 * P1 - X1 * P0
  have hDP0 : MvPolynomial.pderiv 0 DP = P1 + X0 * P01 - X1 * P00 := by
    simp only [DP, X0, X1, P0, P1, P00, P01, map_sub, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      one_mul, zero_mul, zero_add]
  have hDP1 : MvPolynomial.pderiv 1 DP = X0 * P11 - (P0 + X1 * P01) := by
    simp only [DP, X0, X1, P0, P1, P01, P11, map_sub, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      zero_mul, zero_add, one_mul, hcomm]
  have hrhs : X0 * ((k : ℝ) • P0) + X1 * ((k : ℝ) • P1) = ((k : ℝ) ^ 2) • P := by
    rw [mul_smul_comm, mul_smul_comm, ← smul_add, heul, smul_smul, sq]
  linear_combination -X0 * hd0 - X1 * hd1 - hrhs - X1 * hDP0 + X0 * hDP1

private lemma polar_ode_unique_zero_Ioo {F F' F'' : ℝ → ℝ} {p : ℝ} (hp : 0 ≤ p) {k : ℕ}
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 π)
    (hF : ∀ θ, HasDerivAt F (F' θ) θ) (hF' : ∀ θ, HasDerivAt F' (F'' θ) θ)
    (hode : ∀ θ, Real.sin θ * F'' θ + p * Real.cos θ * F' θ +
      (k : ℝ) * ((k : ℝ) + p) * Real.sin θ * F θ = 0)
    (h0 : F θ₀ = 0) (h'0 : F' θ₀ = 0) : ∀ θ ∈ Set.Ioo 0 π, F θ = 0 := by
  intro θ₁ hθ₁
  set a := min θ₀ θ₁; set b := max θ₀ θ₁
  have hsin_ne : ∀ θ ∈ Set.Icc a b, Real.sin θ ≠ 0 := fun θ hθ ↦
    (Real.sin_pos_of_mem_Ioo ⟨lt_of_lt_of_le (lt_min hθ₀.1 hθ₁.1) hθ.1,
      lt_of_le_of_lt hθ.2 (max_lt hθ₀.2 hθ₁.2)⟩).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ContinuousOn.abs (ContinuousOn.div Real.continuous_cos.continuousOn
      Real.continuous_sin.continuousOn hsin_ne))
  have hM_bound (θ : ℝ) (hθ : θ ∈ Set.Icc a b) : |Real.cos θ / Real.sin θ| ≤ M := by
    simpa [Real.norm_eq_abs, abs_abs] using hM θ hθ
  have hθ₀_mem : θ₀ ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have hθ₁_mem : θ₁ ∈ Set.Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM_bound θ₀ hθ₀_mem)
  set C : ℝ := |1 - (k : ℝ) * ((k : ℝ) + p)| + 2 * p * M
  let E : ℝ → ℝ := fun θ ↦ F θ ^ 2 + F' θ ^ 2
  let E' : ℝ → ℝ := fun θ ↦ 2 * F θ * F' θ + 2 * F' θ * F'' θ
  have hE (θ : ℝ) : HasDerivAt E (E' θ) θ := by
    convert ((hF θ).fun_pow 2).add ((hF' θ).fun_pow 2) using 1; simp [E']
  have hE_bound : ∀ θ ∈ Set.Icc a b, |E' θ| ≤ C * E θ := fun θ hθ ↦ by
    have hs := hsin_ne θ hθ
    have hF''eq : F'' θ = -p * (Real.cos θ / Real.sin θ) * F' θ -
        (k : ℝ) * ((k : ℝ) + p) * F θ := by have ho := hode θ; field_simp [hs]; linarith
    have hE'eq : E' θ = 2 * (1 - (k : ℝ) * ((k : ℝ) + p)) * (F θ * F' θ) -
        2 * p * (Real.cos θ / Real.sin θ) * F' θ ^ 2 := by simp only [E']; rw [hF''eq]; ring
    have h2ab : 2 * |F θ * F' θ| ≤ E θ := by
      have hsq := sq_nonneg (|F θ| - |F' θ|)
      rw [sub_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul] at hsq; simp only [E]; linarith
    have hF'sq : F' θ ^ 2 ≤ E θ := le_add_of_nonneg_left (sq_nonneg _)
    calc |E' θ| ≤ |2 * (1 - (k : ℝ) * ((k : ℝ) + p)) * (F θ * F' θ)| +
            |2 * p * (Real.cos θ / Real.sin θ) * F' θ ^ 2| := by rw [hE'eq]; exact abs_sub _ _
      _ = |1 - (k : ℝ) * ((k : ℝ) + p)| * (2 * |F θ * F' θ|) +
            (2 * p) * |Real.cos θ / Real.sin θ| * F' θ ^ 2 := by
          simp only [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
            abs_of_nonneg hp, abs_of_nonneg (sq_nonneg (F' θ))]; ring
      _ ≤ |1 - (k : ℝ) * ((k : ℝ) + p)| * E θ + (2 * p) * M * E θ := by gcongr; exact hM_bound θ hθ
      _ = C * E θ := by simp only [C]; ring
  have hE_cont : Continuous E :=
    ((continuous_iff_continuousAt.2 fun θ ↦ (hF θ).continuousAt).pow 2).add
      ((continuous_iff_continuousAt.2 fun θ ↦ (hF' θ).continuousAt).pow 2)
  have hE0 : E θ₀ = 0 := by simp [E, h0, h'0]
  have hEθ₁ : E θ₁ = 0 := by
    have hderiv (s θ : ℝ) : HasDerivAt (fun t ↦ Real.exp (s * t) * E t)
        (Real.exp (s * θ) * (E' θ + s * E θ)) θ := by
      have hexp : HasDerivAt (fun t ↦ Real.exp (s * t)) (Real.exp (s * θ) * s) θ := by
        simpa using ((hasDerivAt_id θ).const_mul s).exp
      convert hexp.fun_mul (hE θ) using 1; ring
    have hcont (s : ℝ) : Continuous (fun t ↦ Real.exp (s * t) * E t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hE_cont
    have hfin (s : ℝ) (h1 : Real.exp (s * θ₁) * E θ₁ ≤ Real.exp (s * θ₀) * E θ₀) : E θ₁ = 0 := by
      simp only [hE0, mul_zero] at h1
      exact (mul_eq_zero.1 (le_antisymm h1 (mul_nonneg (Real.exp_pos _).le
        (by positivity : 0 ≤ E θ₁)))).resolve_left (Real.exp_pos _).ne'
    rcases le_total θ₀ θ₁ with hle | hle
    · exact hfin (-C) <| antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
        (hcont (-C)).continuousOn (fun θ _ ↦ (hderiv (-C) θ).hasDerivWithinAt)
        (fun θ hθ ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (by linarith [(abs_le.1 (hE_bound θ (interior_subset hθ))).2]))
        hθ₀_mem hθ₁_mem hle
    · exact hfin C <| monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
        (hcont C).continuousOn (fun θ _ ↦ (hderiv C θ).hasDerivWithinAt)
        (fun θ hθ ↦ mul_nonneg (Real.exp_pos _).le
          (by linarith [(abs_le.1 (hE_bound θ (interior_subset hθ))).1]))
        hθ₁_mem hθ₀_mem hle
  have : 0 ≤ F θ₁ ^ 2 := sq_nonneg _; have : 0 ≤ F' θ₁ ^ 2 := sq_nonneg _
  exact sq_eq_zero_iff.1 (by simp only [E] at hEθ₁; linarith)

private lemma mvPolyGrad_neg_y_weinsteinPoly (k : ℕ) (p a b : ℝ) :
    mvPolyGrad (weinsteinPoly k p) !₂[a, -b] =
      starRingEnd ℂ (mvPolyGrad (weinsteinPoly k p) !₂[a, b]) := by
  have h2 := (hasDerivAt_eval_fst (weinsteinPoly k p) a b).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ eval_neg_weinsteinPoly k p s b)
  have h3 := (hasDerivAt_eval_snd (weinsteinPoly k p) a (-b)).comp b (hasDerivAt_id b).neg
  have h4 := (hasDerivAt_eval_snd (weinsteinPoly k p) a b).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ eval_neg_weinsteinPoly k p a s)
  apply Complex.ext
  · simpa [mvPolyGrad_vec2] using (hasDerivAt_eval_fst (weinsteinPoly k p) a (-b)).unique h2
  · have hu := h3.unique h4; simp only [mul_neg] at hu
    simp only [mvPolyGrad_vec2, Complex.conj_im]; linarith

/-- For `1 ≤ k` and `0 ≤ p`, the gradient of `weinsteinPoly k p` does not vanish anywhere away
from the origin in `EuclideanSpace ℝ (Fin 2)`. -/
theorem mvPolyGrad_weinsteinPoly_ne_zero (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp : 0 ≤ p)
    (z : EuclideanSpace ℝ (Fin 2)) (hz : z ≠ 0) : mvPolyGrad (weinsteinPoly k p) z ≠ 0 := by
  intro hgrad
  by_cases hz1 : z 1 = 0
  · have hzeq : z = !₂[z 0, 0] := by ext i; fin_cases i <;> simp [hz1]
    have hz0 : z 0 ≠ 0 := fun h0 ↦ hz (by rw [hzeq, h0]; ext i; fin_cases i <;> rfl)
    rw [hzeq, mvPolyGrad_weinsteinPoly_axis k p (z 0), Complex.ofReal_eq_zero] at hgrad
    rcases mul_eq_zero.1 hgrad with hk0 | hp0
    · exact Nat.cast_ne_zero.2 (by omega) hk0
    · by_cases hk1 : k = 1
      · subst hk1; simp at hp0
      · exact hz0 ((pow_eq_zero_iff (by omega)).1 hp0)
  · wlog hz1_pos : 0 < z 1 generalizing z
    · let z' : EuclideanSpace ℝ (Fin 2) := !₂[z 0, -z 1]
      have hz'_ne : z' ≠ 0 := fun h0 ↦ hz1 (by
        simpa [z'] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0)
      have hz'_grad : mvPolyGrad (weinsteinPoly k p) z' = 0 := by
        rw [euc2_eta z] at hgrad; simp [z', mvPolyGrad_neg_y_weinsteinPoly, hgrad]
      exact this z' hz'_ne hz'_grad (by change -z 1 ≠ 0; simp [hz1])
        (by change 0 < -z 1; linarith [lt_of_le_of_ne (not_lt.1 hz1_pos) hz1])
    set r : ℝ := ‖z‖; have hr : 0 < r := norm_pos_iff.2 hz
    have hnormsq : z 0 ^ 2 + z 1 ^ 2 = r ^ 2 := by
      simpa [r, Fin.sum_univ_two] using (EuclideanSpace.real_norm_sq_eq z).symm
    set a₀ := z 0 / r; set b₀ := z 1 / r
    have hb₀ : 0 < b₀ := div_pos hz1_pos hr
    have hab : a₀ ^ 2 + b₀ ^ 2 = 1 := by simp only [a₀, b₀]; field_simp [hr.ne']; exact hnormsq
    have ha₀_bnd : -1 < a₀ ∧ a₀ < 1 :=
      abs_lt.1 (by rw [← sq_lt_one_iff_abs_lt_one]; linarith [hab, sq_pos_of_pos hb₀])
    set θ₀ := Real.arccos a₀
    have hθ₀ : θ₀ ∈ Set.Ioo 0 π := ⟨Real.arccos_pos.2 ha₀_bnd.2, Real.arccos_lt_pi.2 ha₀_bnd.1⟩
    have hcos : Real.cos θ₀ = a₀ := Real.cos_arccos ha₀_bnd.1.le ha₀_bnd.2.le
    have hsin : Real.sin θ₀ = b₀ := by
      rw [Real.sin_arccos, show 1 - a₀ ^ 2 = b₀ ^ 2 by linarith, Real.sqrt_sq hb₀.le]
    have hz_polar : z = r • !₂[Real.cos θ₀, Real.sin θ₀] := by
      ext i; fin_cases i <;> simp [hcos, hsin, a₀, b₀, mul_div_cancel₀ _ hr.ne']
    rw [hz_polar, mvPolyGrad_smul_vec_of_isHomogeneous (isHomogeneous_weinsteinPoly k p)]
      at hgrad
    have hu_grad := (mul_eq_zero.1 hgrad).resolve_left
      (Complex.ofReal_ne_zero.2 (pow_ne_zero _ hr.ne'))
    have hu0 : MvPolynomial.eval ![Real.cos θ₀, Real.sin θ₀]
        (MvPolynomial.pderiv 0 (weinsteinPoly k p)) = 0 := by
      simpa [mvPolyGrad_vec2] using congrArg Complex.re hu_grad
    have hu1 : MvPolynomial.eval ![Real.cos θ₀, Real.sin θ₀]
        (MvPolynomial.pderiv 1 (weinsteinPoly k p)) = 0 := by
      simpa [mvPolyGrad_vec2] using congrArg Complex.im hu_grad
    set P := weinsteinPoly k p
    set DP := MvPolynomial.X 0 * MvPolynomial.pderiv 1 P -
      MvPolynomial.X 1 * MvPolynomial.pderiv 0 P
    let F : ℝ → ℝ := fun θ ↦ MvPolynomial.eval ![Real.cos θ, Real.sin θ] P
    let F' : ℝ → ℝ := fun θ ↦ MvPolynomial.eval ![Real.cos θ, Real.sin θ] DP
    let F'' : ℝ → ℝ := fun θ ↦
      -Real.sin θ * MvPolynomial.eval ![Real.cos θ, Real.sin θ] (MvPolynomial.pderiv 0 DP) +
        Real.cos θ * MvPolynomial.eval ![Real.cos θ, Real.sin θ] (MvPolynomial.pderiv 1 DP)
    have ev_sub (A B : MvPolynomial (Fin 2) ℝ) v := map_sub (MvPolynomial.eval v) A B
    have ev_add (A B : MvPolynomial (Fin 2) ℝ) v := map_add (MvPolynomial.eval v) A B
    have ev_mul (A B : MvPolynomial (Fin 2) ℝ) v := map_mul (MvPolynomial.eval v) A B
    have ev_neg (A : MvPolynomial (Fin 2) ℝ) v := map_neg (MvPolynomial.eval v) A
    have hF_deriv (θ : ℝ) : HasDerivAt F (F' θ) θ := by
      convert hasDerivAt_eval_mvPoly P (Real.hasDerivAt_cos θ) (Real.hasDerivAt_sin θ) using 1
      simp only [F', DP, ev_sub, ev_mul, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    have hF'_deriv (θ : ℝ) : HasDerivAt F' (F'' θ) θ :=
      hasDerivAt_eval_mvPoly DP (Real.hasDerivAt_cos θ) (Real.hasDerivAt_sin θ)
    have hode (θ : ℝ) : Real.sin θ * F'' θ + p * Real.cos θ * F' θ +
        (k : ℝ) * ((k : ℝ) + p) * Real.sin θ * F θ = 0 := by
      have hid := congrArg (MvPolynomial.eval ![Real.cos θ, Real.sin θ])
        (polar_second_deriv_identity (isHomogeneous_weinsteinPoly k p))
      have heul := congrArg (MvPolynomial.eval ![Real.cos θ, Real.sin θ])
        (euler_isHomogeneous (isHomogeneous_weinsteinPoly k p))
      have hpde := congrArg (MvPolynomial.eval ![Real.cos θ, Real.sin θ]) (weinsteinPoly_pde k hp)
      have hc2s2 := Real.cos_sq_add_sin_sq θ
      simp only [ev_add, ev_mul, ev_neg, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_zero] at hid heul hpde
      set L := MvPolynomial.eval ![Real.cos θ, Real.sin θ]
          (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P)) +
        MvPolynomial.eval ![Real.cos θ, Real.sin θ]
          (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P))
      set P1v := MvPolynomial.eval ![Real.cos θ, Real.sin θ] (MvPolynomial.pderiv 1 P)
      have hid' : F'' θ + (k : ℝ) ^ 2 * F θ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * L := hid
      have hF''_eq : F'' θ + (k : ℝ) ^ 2 * F θ = L := by linear_combination hid' + L * hc2s2
      have hP1_eq : P1v = (k : ℝ) * Real.sin θ * F θ + Real.cos θ * F' θ := by
        have heul' : Real.cos θ * MvPolynomial.eval ![Real.cos θ, Real.sin θ]
              (MvPolynomial.pderiv 0 P) + Real.sin θ * P1v = (k : ℝ) * F θ := heul
        have hF'_eq : F' θ = Real.cos θ * P1v - Real.sin θ *
            MvPolynomial.eval ![Real.cos θ, Real.sin θ] (MvPolynomial.pderiv 0 P) := by
          dsimp only [F', DP, P1v]
          rw [ev_sub, ev_mul, ev_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]; rfl
        linear_combination Real.sin θ * heul' - Real.cos θ * hF'_eq - P1v * hc2s2
      have hpde' : Real.sin θ * L + p * P1v = 0 := hpde
      linear_combination hpde' + Real.sin θ * hF''_eq - p * hP1_eq
    have hF0 : F θ₀ = 0 := by
      have heul0 := congrArg (MvPolynomial.eval ![Real.cos θ₀, Real.sin θ₀])
        (euler_isHomogeneous (isHomogeneous_weinsteinPoly k p))
      simp only [ev_add, ev_mul, MvPolynomial.eval_X, Algebra.smul_def,
        ← MvPolynomial.C_eq_algebraMap, MvPolynomial.eval_C, Matrix.cons_val_zero,
        Matrix.cons_val_one] at heul0
      rw [hu0, hu1, mul_zero, mul_zero, add_zero] at heul0
      exact (mul_eq_zero.1 heul0.symm).resolve_left (Nat.cast_ne_zero.2 (by omega))
    have hF'0 : F' θ₀ = 0 := by
      simp only [F', DP, ev_sub, ev_mul, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]; rw [hu0, hu1]; ring
    have hF_cont : Continuous F :=
      (continuous_mvPolyEval P).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
    have hzero : F 0 = 0 := (isClosed_eq hF_cont continuous_const).closure_subset_iff.2
      (polar_ode_unique_zero_Ioo hp hθ₀ hF_deriv hF'_deriv hode hF0 hF'0)
      (by rw [closure_Ioo Real.pi_pos.ne]; exact Set.left_mem_Icc.2 Real.pi_pos.le)
    have hval : F 0 = 1 := by simp [F, P]
    linarith

/-- Nonzero real multiples of `weinsteinPoly k p` (`1 ≤ k`, `0 ≤ p`) also have nonvanishing
gradient off the origin. -/
theorem mvPolyGrad_smul_weinsteinPoly_ne_zero {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 ≤ p)
    {c : ℝ} (hc : c ≠ 0) (z : EuclideanSpace ℝ (Fin 2)) (hz : z ≠ 0) :
    mvPolyGrad (c • weinsteinPoly k p) z ≠ 0 := by
  rw [mvPolyGrad_smul]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hc) (mvPolyGrad_weinsteinPoly_ne_zero k hk p hp z hz)

/-- Any nonzero element of `weinsteinHomogSubmodule k p` (`1 ≤ k`, `0 ≤ p`) has nonvanishing
gradient off the origin. -/
theorem mvPolyGrad_ne_zero_of_mem_weinsteinHomogSubmodule {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 ≤ p)
    {P : MvPolynomial (Fin 2) ℝ} (hP : P ∈ weinsteinHomogSubmodule k p) (hP0 : P ≠ 0)
    (z : EuclideanSpace ℝ (Fin 2)) (hz : z ≠ 0) : mvPolyGrad P z ≠ 0 := by
  have hPeq := eq_eval_smul_weinsteinPoly_of_mem hp hP
  have hc : MvPolynomial.eval ![1, 0] P ≠ 0 := fun h0 ↦ hP0 (by rw [hPeq, h0, zero_smul])
  rw [hPeq]; exact mvPolyGrad_smul_weinsteinPoly_ne_zero hk hp hc z hz

private lemma circle_vec_ne_zero (w : Circle) :
    (!₂[(w : ℂ).re, (w : ℂ).im] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦ by
  have hnorm : ‖(!₂[(w : ℂ).re, (w : ℂ).im] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simpa [Complex.normSq_apply, ← sq] using Circle.normSq_coe w
  rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm; norm_num at hnorm

/-- The normalized gradient map `Circle → Circle` induced by a polynomial `P` whose gradient
does not vanish off the origin. -/
def mvPolyUnitGrad (P : MvPolynomial (Fin 2) ℝ)
    (hP : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 → mvPolyGrad P z ≠ 0) : C(Circle, Circle) where
  toFun w := ⟨mvPolyGrad P !₂[(w : ℂ).re, (w : ℂ).im] /
      ‖mvPolyGrad P !₂[(w : ℂ).re, (w : ℂ).im]‖,
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.2 (hP _ (circle_vec_ne_zero w)))])⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hg : Continuous (fun w : Circle ↦ mvPolyGrad P !₂[(w : ℂ).re, (w : ℂ).im]) :=
      (continuous_mvPolyGrad P).comp (by fun_prop)
    exact hg.div (Complex.continuous_ofReal.comp hg.norm) fun w ↦
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hP _ (circle_vec_ne_zero w)))

/-- Definitional unfolding of `mvPolyUnitGrad`. -/
theorem mvPolyUnitGrad_def (P : MvPolynomial (Fin 2) ℝ)
    (hP : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 → mvPolyGrad P z ≠ 0) (w : Circle) :
    mvPolyUnitGrad P hP w = ⟨mvPolyGrad P !₂[(w : ℂ).re, (w : ℂ).im] /
        ‖mvPolyGrad P !₂[(w : ℂ).re, (w : ℂ).im]‖,
      mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.2 (hP _ (circle_vec_ne_zero w)))])⟩ := rfl

@[simp, grind =] theorem coe_mvPolyUnitGrad_apply (P : MvPolynomial (Fin 2) ℝ)
    (hP : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 → mvPolyGrad P z ≠ 0) (w : Circle) :
    (mvPolyUnitGrad P hP w : ℂ) =
      mvPolyGrad P !₂[(w : ℂ).re, (w : ℂ).im] / ‖mvPolyGrad P !₂[(w : ℂ).re, (w : ℂ).im]‖ := rfl

/-- Scaling a polynomial by a nonzero real constant preserves the circle degree of its normalized
gradient map. -/
theorem circleDegree_mvPolyUnitGrad_smul {P : MvPolynomial (Fin 2) ℝ} {c : ℝ} (hc : c ≠ 0)
    (hP : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 → mvPolyGrad P z ≠ 0)
    (hcP : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 → mvPolyGrad (c • P) z ≠ 0) :
    (mvPolyUnitGrad (c • P) hcP).circleDegree = (mvPolyUnitGrad P hP).circleDegree := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have heq : mvPolyUnitGrad (c • P) hcP = -mvPolyUnitGrad P hP := by
      ext w; simp only [ContinuousMap.neg_apply, Circle.coe_neg, coe_mvPolyUnitGrad_apply,
        mvPolyGrad_smul, norm_mul, Complex.norm_real, Real.norm_of_nonpos hneg.le]
      push_cast; field_simp [hc0]
    rw [heq, ContinuousMap.circleDegree_neg]
  · have heq : mvPolyUnitGrad (c • P) hcP = mvPolyUnitGrad P hP := by
      ext w; simp only [coe_mvPolyUnitGrad_apply, mvPolyGrad_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hpos.le]
      push_cast; field_simp [hc0]
    rw [heq]

/-- The normalized unit-circle gradient map `Circle → Circle` of `weinsteinPoly k p` for
`1 ≤ k` and `0 ≤ p`. -/
def weinsteinUnitGrad (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp : 0 ≤ p) : C(Circle, Circle) :=
  mvPolyUnitGrad (weinsteinPoly k p) (mvPolyGrad_weinsteinPoly_ne_zero k hk p hp)

/-- Definitional unfolding of `weinsteinUnitGrad`. -/
theorem weinsteinUnitGrad_def (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp : 0 ≤ p) :
    weinsteinUnitGrad k hk p hp =
      mvPolyUnitGrad (weinsteinPoly k p) (mvPolyGrad_weinsteinPoly_ne_zero k hk p hp) := rfl

@[simp, grind =] theorem coe_weinsteinUnitGrad_apply (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp : 0 ≤ p)
    (w : Circle) :
    (weinsteinUnitGrad k hk p hp w : ℂ) =
      mvPolyGrad (weinsteinPoly k p) !₂[(w : ℂ).re, (w : ℂ).im] /
        ‖mvPolyGrad (weinsteinPoly k p) !₂[(w : ℂ).re, (w : ℂ).im]‖ := rfl

/-- For `1 ≤ k` and `0 ≤ p`, the normalized Weinstein unit-circle gradient at parameter `p` is
homotopic to the normalized gradient at `p = 0`. -/
theorem homotopic_weinsteinUnitGrad_zero (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp : 0 ≤ p) :
    (weinsteinUnitGrad k hk 0 le_rfl).Homotopic (weinsteinUnitGrad k hk p hp) := by
  let G : unitInterval × Circle → ℂ := fun q ↦ ∑ j ∈ Finset.range (k / 2 + 1),
    (weinsteinCoeff k ((q.1 : ℝ) * p) j : ℂ) *
      mvPolyGrad (MvPolynomial.X 0 ^ (k - 2 * j) * MvPolynomial.X 1 ^ (2 * j))
        !₂[(q.2 : ℂ).re, (q.2 : ℂ).im]
  have hG_eq (t : unitInterval) (w : Circle) :
      G (t, w) = mvPolyGrad (weinsteinPoly k ((t : ℝ) * p)) !₂[(w : ℂ).re, (w : ℂ).im] := by
    simp only [G, weinsteinPoly_def, mvPolyGrad_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, MvPolynomial.C_eq_algebraMap, ← Algebra.smul_def, mvPolyGrad_smul]
  have hG_ne (q : unitInterval × Circle) : G q ≠ 0 := by
    rcases q with ⟨t, w⟩; rw [hG_eq t w]
    exact mvPolyGrad_weinsteinPoly_ne_zero k hk ((t : ℝ) * p) (mul_nonneg t.2.1 hp) _
      (circle_vec_ne_zero w)
  have hG_cont : Continuous G := by
    suffices hsum : ∀ n : ℕ, Continuous (fun q : unitInterval × Circle ↦ ∑ j ∈ Finset.range n,
        (weinsteinCoeff k ((q.1 : ℝ) * p) j : ℂ) *
          mvPolyGrad (MvPolynomial.X 0 ^ (k - 2 * j) * MvPolynomial.X 1 ^ (2 * j))
            !₂[(q.2 : ℂ).re, (q.2 : ℂ).im]) from hsum (k / 2 + 1)
    intro n; induction n with
    | zero => simpa using continuous_const
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      refine ih.add (Continuous.mul ?_ ((continuous_mvPolyGrad _).comp (by fun_prop)))
      exact Complex.continuous_ofReal.comp ((continuousOn_weinsteinCoeff k n).comp_continuous
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
        (fun q ↦ mul_nonneg q.1.2.1 hp))
  let H : C(unitInterval × Circle, Circle) :=
    { toFun q := ⟨G q / ‖G q‖, mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.2 (hG_ne q))])⟩
      continuous_toFun := Continuous.subtype_mk
        (hG_cont.div (Complex.continuous_ofReal.comp hG_cont.norm) fun q ↦
          Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hG_ne q))) _ }
  refine ⟨⟨H, fun w ↦ Circle.ext ?_, fun w ↦ Circle.ext ?_⟩⟩ <;> simp [H, hG_eq]

end Papers.arxiv_2609_00336

end
