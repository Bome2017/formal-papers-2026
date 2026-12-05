module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Bachmann, "A Weighted Sum Formula
   for Double Eisenstein Series", arXiv:2607.21358, https://arxiv.org/abs/2607.21358. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.MultipleEisenstein.DoubleShuffle
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2607_21358.Weights

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Double-Shuffle Weighted Sum Criterion and Multiple Zeta Corollary

This module formalizes the restricted double-shuffle argument for the weighted sum formula of
double Eisenstein series and multiple zeta values.

## Main declarations

- `Papers.«arxiv-2607.21358».coeffPoly`: the coefficient polynomial $A_\rho(X, Y)$.
- `Papers.«arxiv-2607.21358».pkMap`: the depth-two Hoffman word evaluation $P_k$.
- `Papers.«arxiv-2607.21358».qPoly`, `Papers.«arxiv-2607.21358».cCoeff`: symmetric basis
  polynomials $Q_a(X, Y)$ and binomial weights $C_a$.
- `Papers.«arxiv-2607.21358».pkMap_descZ_shuffle`,
  `Papers.«arxiv-2607.21358».pkMap_descZ_stuffle_pair`: actions of $P_k$ on depth-one shuffle
  and stuffle combinations.
- `Papers.«arxiv-2607.21358».integral_pow_mul_one_sub_pow`,
  `Papers.«arxiv-2607.21358».integral_qPoly`: Beta integral evaluation on $[0, 1]$.
- `Papers.«arxiv-2607.21358».coefficient_criterion`: Gangl–Kaneko–Zagier coefficient criterion
  restricted to indices at least $2$.
- `Papers.«arxiv-2607.21358».weighted_ds_mem_span`: membership of the weighted double-shuffle
  combination in the span of depth-one double-shuffle defects.
- `Papers.«arxiv-2607.21358».weighted_sum_multipleZeta`: weighted sum formula for descending
  double zeta values.
-/

@[expose] public section

namespace Papers.arxiv_2607_21358

open PaperLib
open MultipleEisenstein MultipleZeta

/-! ### Coefficient Polynomials and Depth-Two Word Map -/

/-- The coefficient polynomial $A_\rho(X, Y) = \sum_{r+s=k,\, r,s\ge 2} \binom{k-2}{r-1}
\rho_{r,s} X^{r-1} Y^{s-1}$. -/
noncomputable def coeffPoly (ρ : ℕ → ℕ → ℚ) (k : ℕ) : MvPolynomial (Fin 2) ℚ :=
  ∑ r ∈ Finset.Icc 2 (k - 2),
    ((Nat.choose (k - 2) (r - 1) : ℚ) * ρ r (k - r)) •
      (MvPolynomial.X 0 ^ (r - 1) * MvPolynomial.X 1 ^ (k - r - 1))

/-- Equational characterization of `coeffPoly` as a function. -/
theorem coeffPoly_def :
    coeffPoly = fun (ρ : ℕ → ℕ → ℚ) (k : ℕ) ↦
      ∑ r ∈ Finset.Icc 2 (k - 2),
        ((Nat.choose (k - 2) (r - 1) : ℚ) * ρ r (k - r)) •
          (MvPolynomial.X 0 ^ (r - 1) * MvPolynomial.X 1 ^ (k - r - 1)) := rfl

/-- Applied equational lemma for `coeffPoly`. -/
@[simp, grind =]
theorem coeffPoly_apply (ρ : ℕ → ℕ → ℚ) (k : ℕ) :
    coeffPoly ρ k =
      ∑ r ∈ Finset.Icc 2 (k - 2),
        ((Nat.choose (k - 2) (r - 1) : ℚ) * ρ r (k - r)) •
          (MvPolynomial.X 0 ^ (r - 1) * MvPolynomial.X 1 ^ (k - r - 1)) := rfl

/-- Linear map $P_k : \mathfrak{H} \to \mathbb{Q}[X, Y]$ sending weight-$k$ depth-two words
$z_r z_s$ ($r, s \ge 1$, $r + s = k$) to $\binom{k-2}{r-1} X^{r-1} Y^{s-1}$ and all other words to
zero. -/
noncomputable def pkMap (k : ℕ) : HoffmanAlgebra →ₗ[ℚ] MvPolynomial (Fin 2) ℚ :=
  hoffmanDescEval fun
    | [r, s] =>
      if r + s = k then
        (Nat.choose (k - 2) (r - 1) : ℚ) •
          (MvPolynomial.X 0 ^ (r - 1) * MvPolynomial.X 1 ^ (s - 1))
      else 0
    | _ => 0

/-- Equational characterization of `pkMap`. -/
theorem pkMap_def :
    pkMap = fun k ↦ hoffmanDescEval fun
      | [r, s] =>
        if r + s = k then
          (Nat.choose (k - 2) (r - 1) : ℚ) •
            (MvPolynomial.X 0 ^ (r - 1) * MvPolynomial.X 1 ^ (s - 1))
        else 0
      | _ => 0 := rfl

/-- Evaluation of `pkMap k` on a depth-two generator product $z_r z_s$ with $r, s \ge 1$ and
$r + s = k$. -/
@[simp]
theorem pkMap_descZ_mul {k r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r + s = k) :
    pkMap k (hoffmanDescZ r * hoffmanDescZ s) =
      (Nat.choose (k - 2) (r - 1) : ℚ) •
        (MvPolynomial.X 0 ^ (r - 1) * MvPolynomial.X 1 ^ (s - 1)) := by
  rw [pkMap, hoffmanDescEval_hoffmanDescZ_mul _ hr hs]
  simp [hrs]

/-- Evaluation of `pkMap k` on a basis word $z_r z_s$ ($r, s \ge 1$, $r + s = k$). -/
theorem pkMap_single_descWord {k r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r + s = k) :
    pkMap k (MonoidAlgebra.single (hoffmanDescWordOfIndex [r, s]) 1) =
      (Nat.choose (k - 2) (r - 1) : ℚ) •
        (MvPolynomial.X 0 ^ (r - 1) * MvPolynomial.X 1 ^ (s - 1)) := by
  have heq : MonoidAlgebra.single (hoffmanDescWordOfIndex [r, s]) (1 : ℚ) =
      hoffmanDescZ r * hoffmanDescZ s := by
    rw [hoffmanDescZ_eq_single, hoffmanDescZ_eq_single, MonoidAlgebra.single_mul_single, one_mul,
      ← hoffmanDescWordOfIndex_append]
    rfl
  rw [heq, pkMap_descZ_mul hr hs hrs]

/-- `pkMap k` vanishes on words not of the form $z_r z_s$ ($r, s \ge 1$, $r + s = k$). -/
theorem pkMap_single_of_not_descWord {k : ℕ} {w : HoffmanWord}
    (hw : ¬ ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ r + s = k ∧ w = hoffmanDescWordOfIndex [r, s]) :
    pkMap k (MonoidAlgebra.single w 1) = 0 := by
  rw [pkMap, hoffmanDescEval_single, one_smul]
  split_ifs with h1
  · rcases hks : hoffmanDescPosIndexEquiv.symm ⟨w, h1⟩ with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
      simp only [List.map_nil, List.map_cons]
    split_ifs with hrs
    · exfalso; apply hw
      have happ := congrArg Subtype.val (hoffmanDescPosIndexEquiv.apply_symm_apply ⟨w, h1⟩)
      rw [hoffmanDescPosIndexEquiv_apply, hks, List.map_cons, List.map_cons, List.map_nil] at happ
      exact ⟨a.val, b.val, a.2, b.2, hrs, happ.symm⟩
    · rfl
  · rfl

/-- `pkMap k` vanishes on every depth-one generator $z_m$. -/
@[simp]
theorem pkMap_descZ (k m : ℕ) : pkMap k (hoffmanDescZ m) = 0 := by
  by_cases hm : 1 ≤ m
  · rw [pkMap, hoffmanDescEval_hoffmanDescZ _ hm]
  · have hm0 : m = 0 := by omega
    subst hm0
    rw [show hoffmanDescZ 0 = hoffmanDescZ 1 by simp [hoffmanDescZ_def],
      pkMap, hoffmanDescEval_hoffmanDescZ _ le_rfl]

/-- Symmetric basis polynomial $Q_a(X, Y) = X^{a-1} Y^{k-a-1} + X^{k-a-1} Y^{a-1}$. -/
noncomputable def qPoly (k a : ℕ) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 ^ (a - 1) * MvPolynomial.X 1 ^ (k - a - 1) +
    MvPolynomial.X 0 ^ (k - a - 1) * MvPolynomial.X 1 ^ (a - 1)

/-- Equational characterization of `qPoly`. -/
theorem qPoly_def :
    qPoly = fun k a ↦
      MvPolynomial.X 0 ^ (a - 1) * MvPolynomial.X 1 ^ (k - a - 1) +
        MvPolynomial.X 0 ^ (k - a - 1) * MvPolynomial.X 1 ^ (a - 1) := rfl

/-- Applied equational lemma for `qPoly`. -/
@[simp, grind =]
theorem qPoly_apply (k a : ℕ) :
    qPoly k a =
      MvPolynomial.X 0 ^ (a - 1) * MvPolynomial.X 1 ^ (k - a - 1) +
        MvPolynomial.X 0 ^ (k - a - 1) * MvPolynomial.X 1 ^ (a - 1) := rfl

/-- Symmetry $Q_{k-a} = Q_a$ for $a \le k$. -/
theorem qPoly_symm {k a : ℕ} (ha : a ≤ k) : qPoly k (k - a) = qPoly k a := by
  simp only [qPoly_apply, Nat.sub_sub_self ha]
  rw [add_comm]

/-- Binomial normalization coefficient $C_a = \binom{k-2}{a-1}$. -/
def cCoeff (k a : ℕ) : ℚ := (Nat.choose (k - 2) (a - 1) : ℚ)

/-- Equational characterization of `cCoeff`. -/
theorem cCoeff_def : cCoeff = fun k a ↦ (Nat.choose (k - 2) (a - 1) : ℚ) := rfl

/-- Applied equational lemma for `cCoeff`. -/
@[simp, grind =]
theorem cCoeff_apply (k a : ℕ) : cCoeff k a = (Nat.choose (k - 2) (a - 1) : ℚ) := rfl

/-- Positivity/nonvanishing of `cCoeff k a` for $2 \le a \le k - 2$. -/
theorem cCoeff_ne_zero {k a : ℕ} (ha : 2 ≤ a) (hak : a ≤ k - 2) : cCoeff k a ≠ 0 := by
  rw [cCoeff_apply]
  exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega : a - 1 ≤ k - 2))

/-! ### Action of `pkMap` on Depth-One Stuffle and Shuffle -/

private lemma choose_mul_choose_shift {k a b j : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a + b = k) :
    Nat.choose (b - 1 + j) j * Nat.choose (k - 2) (b + j - 1) =
      Nat.choose (k - 2) (a - 1) * Nat.choose (a - 1) j := by
  have h1 : b - 1 + j = b + j - 1 := by omega
  have hsym1 : Nat.choose (b + j - 1) j = Nat.choose (b + j - 1) (b - 1) := by
    rw [← Nat.choose_symm (by omega : b - 1 ≤ b + j - 1), show b + j - 1 - (b - 1) = j by omega]
  have hmul : Nat.choose (k - 2) (b + j - 1) * Nat.choose (b + j - 1) (b - 1) =
      Nat.choose (k - 2) (b - 1) * Nat.choose (k - 2 - (b - 1)) (b + j - 1 - (b - 1)) :=
    Nat.choose_mul (by omega : b - 1 ≤ b + j - 1)
  have hsym2 : Nat.choose (k - 2) (b - 1) = Nat.choose (k - 2) (a - 1) := by
    rw [← Nat.choose_symm (by omega : a - 1 ≤ k - 2), show k - 2 - (a - 1) = b - 1 by omega]
  rw [h1, hsym1, mul_comm (Nat.choose (b + j - 1) (b - 1)), hmul, hsym2,
    show k - 2 - (b - 1) = a - 1 by omega, show b + j - 1 - (b - 1) = j by omega]

/-- Action of `pkMap k` on the depth-one stuffle sum $z_a z_{k-a} + z_{k-a} z_a$. -/
theorem pkMap_descZ_stuffle_pair {k a : ℕ} (ha : 2 ≤ a) (hak : a ≤ k - 2) :
    pkMap k (hoffmanDescZ a * hoffmanDescZ (k - a) + hoffmanDescZ (k - a) * hoffmanDescZ a) =
      cCoeff k a • qPoly k a := by
  rw [map_add, pkMap_descZ_mul (by omega : 1 ≤ a) (by omega : 1 ≤ k - a) (by omega),
    pkMap_descZ_mul (by omega : 1 ≤ k - a) (by omega : 1 ≤ a) (by omega)]
  have hsym : Nat.choose (k - 2) (k - a - 1) = Nat.choose (k - 2) (a - 1) := by
    rw [← Nat.choose_symm (by omega : a - 1 ≤ k - 2), show k - 2 - (a - 1) = k - a - 1 by omega]
  rw [hsym, ← smul_add, cCoeff_apply, qPoly_apply]

/-- Action of `pkMap k` on the depth-one stuffle product $z_a * z_{k-a}$. -/
theorem pkMap_descZ_stuffle {k a : ℕ} (ha : 2 ≤ a) (hak : a ≤ k - 2) :
    pkMap k (hoffmanDescStuffle (hoffmanDescZ a) (hoffmanDescZ (k - a))) =
      cCoeff k a • qPoly k a := by
  rw [hoffmanDescStuffle_hoffmanDescZ_pair (by omega : 1 ≤ a) (by omega : 1 ≤ k - a),
    show a + (k - a) = k by omega, map_add, pkMap_descZ, add_zero]
  exact pkMap_descZ_stuffle_pair ha hak

private lemma pkMap_shuffle_half {k x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y = k) :
    (∑ j ∈ Finset.range x,
        pkMap k ((Nat.choose (y - 1 + j) j : ℚ) •
          (hoffmanDescZ (y + j) * hoffmanDescZ (x - j)))) =
      (Nat.choose (k - 2) (x - 1) : ℚ) •
        (MvPolynomial.X 0 ^ (y - 1) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (x - 1)) := by
  have hterm : ∀ j ∈ Finset.range x,
      pkMap k ((Nat.choose (y - 1 + j) j : ℚ) • (hoffmanDescZ (y + j) * hoffmanDescZ (x - j))) =
        (Nat.choose (k - 2) (x - 1) : ℚ) • (MvPolynomial.X 0 ^ (y - 1) *
          (MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (x - 1 - j) *
            (Nat.choose (x - 1) j : MvPolynomial (Fin 2) ℚ))) := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    rw [map_smul, pkMap_descZ_mul (by omega : 1 ≤ y + j) (by omega : 1 ≤ x - j) (by omega),
      smul_smul]
    have hchQ : (Nat.choose (y - 1 + j) j : ℚ) * (Nat.choose (k - 2) (y + j - 1) : ℚ) =
        (Nat.choose (k - 2) (x - 1) : ℚ) * (Nat.choose (x - 1) j : ℚ) := by
      exact_mod_cast choose_mul_choose_shift hx hy hxy
    rw [hchQ, show y + j - 1 = (y - 1) + j by omega, show x - j - 1 = x - 1 - j by omega,
      pow_add, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
      ← MvPolynomial.C_eq_natCast, map_mul, map_natCast]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← Finset.mul_sum]
  have hpow := add_pow (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (MvPolynomial.X 1) (x - 1)
  rw [show x - 1 + 1 = x by omega] at hpow
  rw [← hpow]

/-- Action of `pkMap k` on the depth-one shuffle product $z_a \mathbin{\mathrm{sh}} z_{k-a}$. -/
theorem pkMap_descZ_shuffle {k a : ℕ} (ha : 2 ≤ a) (hak : a ≤ k - 2) :
    pkMap k (hoffmanShuffle (hoffmanDescZ a) (hoffmanDescZ (k - a))) =
      cCoeff k a •
        MvPolynomial.bind₁
          ![MvPolynomial.X 0, MvPolynomial.X 0 + MvPolynomial.X 1] (qPoly k a) := by
  set b := k - a
  rw [hoffmanShuffle_hoffmanDescZ_pair (by omega : 1 ≤ a) (by omega : 1 ≤ b), map_add, map_sum,
    map_sum, pkMap_shuffle_half (by omega) (by omega) (by omega),
    pkMap_shuffle_half (by omega) (by omega) (by omega)]
  have hsym : Nat.choose (k - 2) (b - 1) = Nat.choose (k - 2) (a - 1) := by
    rw [← Nat.choose_symm (by omega : a - 1 ≤ k - 2), show k - 2 - (a - 1) = b - 1 by omega]
  rw [hsym, ← cCoeff_apply, ← smul_add, add_comm]
  congr 1
  simp only [qPoly_apply, map_add, map_mul, map_pow, MvPolynomial.bind₁_X_right,
    Matrix.cons_val_zero, Matrix.cons_val_one, b]

/-! ### Beta Integral and `Q_a` Integral Evaluation -/

/-- Beta-type polynomial integral:
$\int_0^1 t^m (1 - t)^n\,dt = \frac{m!\,n!}{(m + n + 1)!}$. -/
theorem integral_pow_mul_one_sub_pow (m n : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ n =
      ((m.factorial : ℝ) * (n.factorial : ℝ)) / ((m + n + 1).factorial : ℝ) := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Nat.add_zero]
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, Nat.factorial_succ]
    have hm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp
  | succ n ih =>
    let u : ℝ → ℝ := fun t ↦ (1 - t) ^ (n + 1)
    let u' : ℝ → ℝ := fun t ↦ -((n + 1 : ℝ) * (1 - t) ^ n)
    let v : ℝ → ℝ := fun t ↦ t ^ (m + 1) / (m + 1 : ℝ)
    let v' : ℝ → ℝ := fun t ↦ t ^ m
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      convert h1.pow (n + 1) using 1; dsimp only [u']; push_cast; ring
    have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := fun t _ ↦ by
      convert (hasDerivAt_pow (m + 1) t).div_const (m + 1 : ℝ) using 1
      dsimp only [v']; have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have huv_eq :
        (∫ t in (0 : ℝ)..1, u t * v' t) = ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (n + 1) :=
      intervalIntegral.integral_congr fun t _ ↦ by dsimp only [u, v']; ring
    have hvu'_eq :
        (∫ t in (0 : ℝ)..1, u' t * v t) =
          -((n + 1 : ℝ) / (m + 1 : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ (m + 1) * (1 - t) ^ n := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [u', v]; ring
    have hbnd : u 1 * v 1 - u 0 * v 0 = 0 := by
      dsimp only [u, v]
      rw [sub_self, zero_pow (Nat.succ_ne_zero n), zero_mul, zero_pow (Nat.succ_ne_zero m),
        zero_div, mul_zero, sub_self]
    rw [← huv_eq, hibp, hbnd, hvu'_eq, zero_sub, neg_mul, neg_neg, ih (m + 1),
      Nat.factorial_succ m, Nat.factorial_succ n, show m + 1 + n + 1 = m + (n + 1) + 1 by omega]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hfk : ((m + (n + 1) + 1).factorial : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (m + (n + 1) + 1)
    push_cast; field_simp

/-- Integral normalization of $Q_a(t, 1 - t)$ on $[0, 1]$:
$\frac{k-1}{2}\int_0^1 Q_a(t, 1-t)\,dt = C_a^{-1}$. -/
theorem integral_qPoly {k a : ℕ} (hk : 4 ≤ k) (ha : 2 ≤ a) (hak : a ≤ k - 2) :
    ((k - 1 : ℝ) / 2) *
        ∫ t in (0 : ℝ)..1,
          MvPolynomial.eval ![t, 1 - t] (MvPolynomial.map (algebraMap ℚ ℝ) (qPoly k a)) =
      1 / (cCoeff k a : ℝ) := by
  have heval : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      MvPolynomial.eval ![t, 1 - t] (MvPolynomial.map (algebraMap ℚ ℝ) (qPoly k a)) =
        t ^ (a - 1) * (1 - t) ^ (k - a - 1) + t ^ (k - a - 1) * (1 - t) ^ (a - 1) :=
    fun t _ ↦ by simp [qPoly_apply]
  have hint :
      (∫ t in (0 : ℝ)..1,
          MvPolynomial.eval ![t, 1 - t] (MvPolynomial.map (algebraMap ℚ ℝ) (qPoly k a))) =
        (∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (k - a - 1)) +
          (∫ t in (0 : ℝ)..1, t ^ (k - a - 1) * (1 - t) ^ (a - 1)) := by
    rw [intervalIntegral.integral_congr heval]
    exact intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [hint, integral_pow_mul_one_sub_pow, integral_pow_mul_one_sub_pow,
    show a - 1 + (k - a - 1) + 1 = k - 1 by omega,
    show k - a - 1 + (a - 1) + 1 = k - 1 by omega]
  have hfac_k : ((k - 1).factorial : ℝ) = ((k : ℝ) - 1) * ((k - 2).factorial : ℝ) := by
    rw [show k - 1 = (k - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ k)]
    push_cast; ring
  have hch_real :
      (cCoeff k a : ℝ) * ((a - 1).factorial : ℝ) * ((k - a - 1).factorial : ℝ) =
        ((k - 2).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : a - 1 ≤ k - 2)
    rw [show k - 2 - (a - 1) = k - a - 1 by omega] at h
    rw [cCoeff_apply]; exact_mod_cast h
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hc_ne : (cCoeff k a : ℝ) ≠ 0 := by exact_mod_cast cCoeff_ne_zero ha hak
  have hf_k2 : ((k - 2).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - 2)
  rw [hfac_k, ← hch_real]; field_simp; ring

/-! ### Symmetric Basis Decomposition and Coefficient Criterion -/

/-- Coefficient of $Q_a$ in the expansion of a symmetric homogeneous polynomial $H$ divisible by
$XY$. -/
noncomputable def symBasisCoeff (H : MvPolynomial (Fin 2) ℚ) (k a : ℕ) : ℚ :=
  if 2 * a = k then
    (1 / 2 : ℚ) * H.coeff (Finsupp.single 0 (a - 1) + Finsupp.single 1 (k - a - 1))
  else H.coeff (Finsupp.single 0 (a - 1) + Finsupp.single 1 (k - a - 1))

/-- Equational characterization of `symBasisCoeff`. -/
theorem symBasisCoeff_def :
    symBasisCoeff = fun H k a ↦
      if 2 * a = k then
        (1 / 2 : ℚ) * H.coeff (Finsupp.single 0 (a - 1) + Finsupp.single 1 (k - a - 1))
      else H.coeff (Finsupp.single 0 (a - 1) + Finsupp.single 1 (k - a - 1)) :=
  rfl

/-- Applied equational lemma for `symBasisCoeff`. -/
@[simp, grind =]
theorem symBasisCoeff_apply (H : MvPolynomial (Fin 2) ℚ) (k a : ℕ) :
    symBasisCoeff H k a =
      if 2 * a = k then
        (1 / 2 : ℚ) * H.coeff (Finsupp.single 0 (a - 1) + Finsupp.single 1 (k - a - 1))
      else H.coeff (Finsupp.single 0 (a - 1) + Finsupp.single 1 (k - a - 1)) :=
  rfl

private lemma finsupp_fin2_eq (d : Fin 2 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
  ext i
  fin_cases i <;> simp

private lemma finsupp_fin2_eq_iff (a b i j : ℕ) :
    Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
        Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j ↔ a = i ∧ b = j := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
  exact ⟨h0, h1⟩

private lemma finsupp_fin2_degree (a b : ℕ) :
    (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b).degree = a + b := by
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single]

private lemma coeff_eq_zero_of_X_mul_X_dvd {H : MvPolynomial (Fin 2) ℚ}
    (hdiv : MvPolynomial.X 0 * MvPolynomial.X 1 ∣ H) {d : Fin 2 →₀ ℕ}
    (hd : d 0 = 0 ∨ d 1 = 0) : H.coeff d = 0 := by
  rcases hdiv with ⟨G, rfl⟩
  rcases hd with h0 | h1
  · rw [mul_assoc, MvPolynomial.coeff_X_mul']
    simp [show (0 : Fin 2) ∉ d.support by simp [Finsupp.mem_support_iff, h0]]
  · rw [mul_comm (MvPolynomial.X 0) (MvPolynomial.X 1), mul_assoc, MvPolynomial.coeff_X_mul']
    simp [show (1 : Fin 2) ∉ d.support by simp [Finsupp.mem_support_iff, h1]]

private lemma coeff_swap_eq_of_rename {H : MvPolynomial (Fin 2) ℚ}
    (hsym : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) H = H) (a b : ℕ) :
    H.coeff (Finsupp.single 0 b + Finsupp.single 1 a) =
      H.coeff (Finsupp.single 0 a + Finsupp.single 1 b) := by
  have hmap :
      (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b).mapDomain (Equiv.swap (0 : Fin 2) 1) =
        Finsupp.single 0 b + Finsupp.single 1 a := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
  have h1 := MvPolynomial.coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1)
    (Equiv.injective _) H (Finsupp.single 0 a + Finsupp.single 1 b)
  rwa [hsym, hmap] at h1

private lemma coeff_X0_pow_mul_X1_pow (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) ℚ).coeff d =
      if Finsupp.single 0 a + Finsupp.single 1 b = d then 1 else 0 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.monomial_pow,
    one_pow, one_pow, MvPolynomial.monomial_mul_monomial, one_mul, Finsupp.smul_single,
    Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    MvPolynomial.coeff_monomial]

private lemma mvp_coeff_add (p q : MvPolynomial (Fin 2) ℚ) (d : Fin 2 →₀ ℕ) :
    (p + q).coeff d = p.coeff d + q.coeff d := rfl

private lemma coeff_qPoly (k a i j : ℕ) :
    (qPoly k a).coeff (Finsupp.single 0 i + Finsupp.single 1 j) =
      (if a - 1 = i ∧ k - a - 1 = j then 1 else 0) +
        (if k - a - 1 = i ∧ a - 1 = j then 1 else 0) := by
  rw [qPoly_apply, mvp_coeff_add, coeff_X0_pow_mul_X1_pow, coeff_X0_pow_mul_X1_pow]
  simp only [finsupp_fin2_eq_iff]

/-- Basis expansion of any symmetric homogeneous polynomial of degree $k - 2$ divisible by
$XY$ in terms of $Q_a$ ($2 \le a \le \lfloor k/2 \rfloor$). -/
theorem eq_sum_qPoly {k : ℕ} (hk : 4 ≤ k) {H : MvPolynomial (Fin 2) ℚ}
    (hdeg : H.IsHomogeneous (k - 2))
    (hsym : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) H = H)
    (hdiv : MvPolynomial.X 0 * MvPolynomial.X 1 ∣ H) :
    H = ∑ a ∈ Finset.Icc 2 (k / 2), symBasisCoeff H k a • qPoly k a := by
  ext d; rw [finsupp_fin2_eq d]
  set i := d 0; set j := d 1
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
  by_cases hij : i = 0 ∨ j = 0 ∨ i + j ≠ k - 2
  · have hL : H.coeff (Finsupp.single 0 i + Finsupp.single 1 j) = 0 := by
      rcases hij with hi | hj | hdeg_ne
      · exact coeff_eq_zero_of_X_mul_X_dvd hdiv (Or.inl (by simp [hi]))
      · exact coeff_eq_zero_of_X_mul_X_dvd hdiv (Or.inr (by simp [hj]))
      · exact hdeg.coeff_eq_zero (by rw [finsupp_fin2_degree]; exact hdeg_ne)
    rw [hL]; symm
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Finset.mem_Icc] at ha; rw [coeff_qPoly]
    have hne1 : ¬ (a - 1 = i ∧ k - a - 1 = j) := fun ⟨h1, h2⟩ ↦ by omega
    have hne2 : ¬ (k - a - 1 = i ∧ a - 1 = j) := fun ⟨h1, h2⟩ ↦ by omega
    simp [hne1, hne2]
  · push Not at hij; rcases hij with ⟨hi, hj, hsum⟩
    set r := i + 1; rw [show i = r - 1 by omega, show j = k - r - 1 by omega]
    by_cases hr_half : r ≤ k / 2
    · symm; rw [Finset.sum_eq_single r]
      · rw [coeff_qPoly, symBasisCoeff_apply]
        by_cases h2r : 2 * r = k
        · have hkr : k - r - 1 = r - 1 := by omega
          simp [h2r, hkr]; ring
        · have hkr : k - r - 1 ≠ r - 1 := by omega
          simp [h2r, hkr]
      · intro a ha har; rw [Finset.mem_Icc] at ha; rw [coeff_qPoly]
        have hne1 : ¬ (a - 1 = r - 1 ∧ k - a - 1 = k - r - 1) := fun ⟨h1, _⟩ ↦ har (by omega)
        have hne2 : ¬ (k - a - 1 = r - 1 ∧ a - 1 = k - r - 1) := fun ⟨h1, h2⟩ ↦ by omega
        simp [hne1, hne2]
      · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, hr_half⟩) hnot
    · symm; rw [Finset.sum_eq_single (k - r)]
      · rw [coeff_qPoly, symBasisCoeff_apply]
        have h2kr : 2 * (k - r) ≠ k := by omega
        have hne1 : k - r - 1 ≠ r - 1 := by omega
        have heq2 : k - (k - r) - 1 = r - 1 := by omega
        simp only [h2kr, ↓reduceIte, hne1, false_and, heq2, and_self, ↓reduceIte, zero_add,
          mul_one]
        exact coeff_swap_eq_of_rename hsym (r - 1) (k - r - 1)
      · intro a ha hak; rw [Finset.mem_Icc] at ha; rw [coeff_qPoly]
        have hne1 : ¬ (a - 1 = r - 1 ∧ k - a - 1 = k - r - 1) := fun ⟨h1, _⟩ ↦ by omega
        have hne2 : ¬ (k - a - 1 = r - 1 ∧ a - 1 = k - r - 1) := fun ⟨_, h2⟩ ↦ hak (by omega)
        simp [hne1, hne2]
      · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot

private noncomputable def depthTwoSubmodule (k : ℕ) : Submodule ℚ HoffmanAlgebra :=
  MonoidAlgebra.supported ℚ ℚ
    ↑((Finset.Icc 1 (k - 1)).image fun r ↦ hoffmanDescWordOfIndex [r, k - r])

private lemma hoffmanDescZ_mul_mem_depthTwoSubmodule {k r : ℕ} (hr1 : 1 ≤ r)
    (hrk : r ≤ k - 1) :
    hoffmanDescZ r * hoffmanDescZ (k - r) ∈ depthTwoSubmodule k := by
  rw [hoffmanDescZ_eq_single, hoffmanDescZ_eq_single, MonoidAlgebra.single_mul_single, one_mul,
    ← hoffmanDescWordOfIndex_append]
  change MonoidAlgebra.single (hoffmanDescWordOfIndex [r, k - r]) 1 ∈ depthTwoSubmodule k
  rw [depthTwoSubmodule, MonoidAlgebra.mem_supported']
  intro w hw
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · exact absurd (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨r, Finset.mem_Icc.mpr ⟨hr1, hrk⟩, h⟩)) hw
  · rfl

private lemma hoffmanDescDs_sub_mem_depthTwoSubmodule {k a : ℕ} (hk : 4 ≤ k)
    (ha : 2 ≤ a) (hak : a ≤ k / 2) :
    hoffmanDescDs (hoffmanDescZ a) (hoffmanDescZ (k - a)) - hoffmanDescZ k ∈
      depthTwoSubmodule k := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ k - a := by omega
  rw [hoffmanDescDs_def, hoffmanDescStuffle_hoffmanDescZ_pair ha1 hb1,
    show a + (k - a) = k by omega]
  have h1 :
      hoffmanDescZ a * hoffmanDescZ (k - a) + hoffmanDescZ (k - a) * hoffmanDescZ a +
          hoffmanDescZ k -
        hoffmanShuffle (hoffmanDescZ a) (hoffmanDescZ (k - a)) - hoffmanDescZ k =
      (hoffmanDescZ a * hoffmanDescZ (k - a) + hoffmanDescZ (k - a) * hoffmanDescZ a) -
        hoffmanShuffle (hoffmanDescZ a) (hoffmanDescZ (k - a)) := by abel
  rw [h1, hoffmanShuffle_hoffmanDescZ_pair ha1 hb1]
  refine Submodule.sub_mem _ (Submodule.add_mem _
    (hoffmanDescZ_mul_mem_depthTwoSubmodule ha1 (by omega))
    (by simpa [show k - (k - a) = a by omega] using
      hoffmanDescZ_mul_mem_depthTwoSubmodule (k := k) (r := k - a) hb1 (by omega)))
    (Submodule.add_mem _
      (Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (by
        rw [Finset.mem_range] at hj
        simpa [show k - (k - a + j) = a - j by omega] using
          hoffmanDescZ_mul_mem_depthTwoSubmodule (k := k) (r := k - a + j)
            (by omega) (by omega)))
      (Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (by
        rw [Finset.mem_range] at hj
        simpa [show k - (a + j) = k - a - j by omega] using
          hoffmanDescZ_mul_mem_depthTwoSubmodule (k := k) (r := a + j)
            (by omega) (by omega))))

private lemma eq_zero_of_mem_depthTwoSubmodule_of_pkMap_eq_zero {k : ℕ}
    {f : HoffmanAlgebra} (hf : f ∈ depthTwoSubmodule k) (hpk : pkMap k f = 0) :
    f = 0 := by
  ext w
  rw [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hw : w ∈ (Finset.Icc 1 (k - 1)).image fun r ↦ hoffmanDescWordOfIndex [r, k - r]
  · rw [Finset.mem_image] at hw; rcases hw with ⟨r, hr, rfl⟩; rw [Finset.mem_Icc] at hr
    have hsingle_smul : ∀ s : ℕ,
        MonoidAlgebra.single (hoffmanDescWordOfIndex [s, k - s])
          (f.coeff (hoffmanDescWordOfIndex [s, k - s])) =
          f.coeff (hoffmanDescWordOfIndex [s, k - s]) •
            MonoidAlgebra.single (hoffmanDescWordOfIndex [s, k - s]) 1 := fun s ↦ by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have hcoeff :
        (pkMap k f).coeff (Finsupp.single 0 (r - 1) + Finsupp.single 1 (k - r - 1)) =
          f.coeff (hoffmanDescWordOfIndex [r, k - r]) * (Nat.choose (k - 2) (r - 1) : ℚ) := by
      conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum]
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single (hoffmanDescWordOfIndex [r, k - r])]
      · rw [hsingle_smul r, map_smul,
          pkMap_single_descWord hr.1 (by omega : 1 ≤ k - r) (by omega),
          MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul,
          coeff_X0_pow_mul_X1_pow]
        simp
      · intro u _ hu_ne
        by_cases hu_coeff : f.coeff u = 0
        · simp [hu_coeff]
        · have hu_mem : u ∈ (Finset.Icc 1 (k - 1)).image
              fun s ↦ hoffmanDescWordOfIndex [s, k - s] := by
            rw [depthTwoSubmodule, MonoidAlgebra.mem_supported'] at hf
            by_contra hnot; exact hu_coeff (hf u hnot)
          rw [Finset.mem_image] at hu_mem
          rcases hu_mem with ⟨s, hs, rfl⟩
          rw [Finset.mem_Icc] at hs
          rw [hsingle_smul s, map_smul,
            pkMap_single_descWord hs.1 (by omega : 1 ≤ k - s) (by omega),
            MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul,
            coeff_X0_pow_mul_X1_pow]
          have hne : Finsupp.single (0 : Fin 2) (s - 1) + Finsupp.single 1 (k - s - 1) ≠
              Finsupp.single (0 : Fin 2) (r - 1) + Finsupp.single 1 (k - r - 1) := by
            intro h; rw [finsupp_fin2_eq_iff] at h; exact hu_ne (by rw [show s = r by omega])
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero, mul_zero]
      · intro hu_not
        have h0 : f.coeff (hoffmanDescWordOfIndex [r, k - r]) = 0 :=
          Classical.byContradiction fun hne ↦ hu_not (Finsupp.mem_support_iff.mpr hne)
        rw [h0]; simp
    rw [hpk] at hcoeff
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
    have hch_ne : (Nat.choose (k - 2) (r - 1) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega : r - 1 ≤ k - 2))
    exact mul_eq_zero.mp hcoeff.symm |>.resolve_right hch_ne
  · rw [depthTwoSubmodule, MonoidAlgebra.mem_supported'] at hf
    exact hf w (by simpa using hw)

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b ∧
      (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegral.integral_zero]
  | insert i s hi ih =>
    have hi_int := hf i (Finset.mem_insert_self i s)
    have ih' := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hi_int.add ih'.1, (intervalIntegral.integral_add hi_int ih'.1).trans (by rw [ih'.2])⟩

/-- Explicit rational-coefficient form of the Gangl–Kaneko–Zagier coefficient criterion. -/
theorem coefficient_criterion_explicit {k : ℕ} (hk : 4 ≤ k) (ρ : ℕ → ℕ → ℚ)
    {H : MvPolynomial (Fin 2) ℚ} (hdeg : H.IsHomogeneous (k - 2))
    (hsym : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) H = H)
    (hdiv : MvPolynomial.X 0 * MvPolynomial.X 1 ∣ H)
    (hA : coeffPoly ρ k =
      MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.X 0 + MvPolynomial.X 1] H - H) :
    let lam : ℚ := ∑ a ∈ Finset.Icc 2 (k / 2), symBasisCoeff H k a / cCoeff k a
    (lam : ℝ) = ((k - 1 : ℝ) / 2) *
        ∫ t in (0 : ℝ)..1,
          MvPolynomial.eval ![t, 1 - t] (MvPolynomial.map (algebraMap ℚ ℝ) H) ∧
      (∑ r ∈ Finset.Icc 2 (k - 2), ρ r (k - r) • (hoffmanDescZ r * hoffmanDescZ (k - r))) -
          lam • hoffmanDescZ k =
        - ∑ a ∈ Finset.Icc 2 (k / 2),
            (symBasisCoeff H k a / cCoeff k a) •
              hoffmanDescDs (hoffmanDescZ a) (hoffmanDescZ (k - a)) := by
  intro lam
  have hH_exp := eq_sum_qPoly hk hdeg hsym hdiv
  constructor
  · have hmap_H :
        (fun t : ℝ ↦ MvPolynomial.eval ![t, 1 - t] (MvPolynomial.map (algebraMap ℚ ℝ) H)) =
          fun t : ℝ ↦ ∑ a ∈ Finset.Icc 2 (k / 2), (symBasisCoeff H k a : ℝ) *
            MvPolynomial.eval ![t, 1 - t] (MvPolynomial.map (algebraMap ℚ ℝ) (qPoly k a)) := by
      ext t; conv_lhs => rw [hH_exp]
      simp only [MvPolynomial.smul_eq_C_mul, map_sum, map_mul, MvPolynomial.map_C,
        MvPolynomial.eval_C, eq_ratCast]
    have hint_sum := (intervalIntegral_finset_sum (Finset.Icc 2 (k / 2))
      (fun a t ↦ (symBasisCoeff H k a : ℝ) *
        MvPolynomial.eval ![t, 1 - t] (MvPolynomial.map (algebraMap ℚ ℝ) (qPoly k a))) 0 1
      fun a _ ↦ Continuous.intervalIntegrable (by
        have hc : Continuous (fun t : ℝ ↦ (symBasisCoeff H k a : ℝ) *
            (t ^ (a - 1) * (1 - t) ^ (k - a - 1) + t ^ (k - a - 1) * (1 - t) ^ (a - 1))) := by
          fun_prop
        convert hc using 1; ext t; simp [qPoly_apply]) 0 1).2
    rw [hmap_H, hint_sum, Finset.mul_sum]
    have hterm : ∀ a ∈ Finset.Icc 2 (k / 2), ((k - 1 : ℝ) / 2) *
        ∫ t in (0 : ℝ)..1, (symBasisCoeff H k a : ℝ) *
          MvPolynomial.eval ![t, 1 - t] (MvPolynomial.map (algebraMap ℚ ℝ) (qPoly k a)) =
        ((symBasisCoeff H k a / cCoeff k a : ℚ) : ℝ) := fun a ha ↦ by
      rw [Finset.mem_Icc] at ha
      rw [intervalIntegral.integral_const_mul, mul_left_comm, integral_qPoly hk ha.1 (by omega)]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm]; push_cast [lam]; rfl
  · set L : HoffmanAlgebra :=
      ∑ r ∈ Finset.Icc 2 (k - 2), ρ r (k - r) • (hoffmanDescZ r * hoffmanDescZ (k - r))
    set D : HoffmanAlgebra := - ∑ a ∈ Finset.Icc 2 (k / 2),
      (symBasisCoeff H k a / cCoeff k a) • hoffmanDescDs (hoffmanDescZ a) (hoffmanDescZ (k - a))
    have hD_mem : D + lam • hoffmanDescZ k ∈ depthTwoSubmodule k := by
      have hrew : D + lam • hoffmanDescZ k = - ∑ a ∈ Finset.Icc 2 (k / 2),
          (symBasisCoeff H k a / cCoeff k a) •
            (hoffmanDescDs (hoffmanDescZ a) (hoffmanDescZ (k - a)) - hoffmanDescZ k) := by
        simp only [D, lam, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, neg_sub]; abel
      rw [hrew]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ ?_)
      rw [Finset.mem_Icc] at ha
      exact hoffmanDescDs_sub_mem_depthTwoSubmodule hk ha.1 ha.2
    have hL_mem : L ∈ depthTwoSubmodule k := Submodule.sum_mem _ fun r hr ↦
      Submodule.smul_mem _ _ (by
        rw [Finset.mem_Icc] at hr
        exact hoffmanDescZ_mul_mem_depthTwoSubmodule (by omega) (by omega))
    have hpk_L : pkMap k L = coeffPoly ρ k := by
      rw [coeffPoly_apply, map_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      rw [map_smul, pkMap_descZ_mul (by omega : 1 ≤ r) (by omega : 1 ≤ k - r) (by omega),
        smul_smul, mul_comm (ρ r (k - r))]
    have hpk_D : pkMap k (D + lam • hoffmanDescZ k) = coeffPoly ρ k := by
      rw [map_add, map_smul, pkMap_descZ, smul_zero, add_zero]
      dsimp only [D]; rw [map_neg, map_sum, hA]
      have hterm : ∀ a ∈ Finset.Icc 2 (k / 2),
          pkMap k ((symBasisCoeff H k a / cCoeff k a) •
              hoffmanDescDs (hoffmanDescZ a) (hoffmanDescZ (k - a))) =
            -(symBasisCoeff H k a • (MvPolynomial.bind₁
                ![MvPolynomial.X 0, MvPolynomial.X 0 + MvPolynomial.X 1] (qPoly k a) -
              qPoly k a)) := fun a ha ↦ by
        rw [Finset.mem_Icc] at ha
        rw [map_smul, hoffmanDescDs_def, map_sub, pkMap_descZ_stuffle ha.1 (by omega),
          pkMap_descZ_shuffle ha.1 (by omega), ← smul_sub, smul_smul,
          div_mul_cancel₀ _ (cCoeff_ne_zero ha.1 (by omega)), ← smul_neg, neg_sub]
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, neg_neg]
      conv_rhs => rw [hH_exp]
      simp only [map_sum, map_smul, Finset.sum_sub_distrib, smul_sub]
    have hdiff : L - (D + lam • hoffmanDescZ k) = 0 :=
      eq_zero_of_mem_depthTwoSubmodule_of_pkMap_eq_zero (Submodule.sub_mem _ hL_mem hD_mem)
        (by rw [map_sub, hpk_L, hpk_D, sub_self])
    rw [sub_eq_zero.mp hdiff]; abel

/-- **Coefficient criterion** (Gangl–Kaneko–Zagier restricted to indices $\ge 2$): if
$A_\rho(X, Y) = H(X, X + Y) - H(X, Y)$ for a symmetric homogeneous polynomial $H$ of degree
$k - 2$ divisible by $XY$, then $\sum_{r+s=k,\, r,s\ge 2}\rho_{r,s} z_r z_s - \lambda z_k$ lies
in the $\mathbb{Q}$-span of $\{\mathrm{ds}(z_a, z_{k-a}) : 2 \le a \le k - 2\}$ for
$\lambda = \frac{k-1}{2}\int_0^1 H(t, 1 - t)\,dt$. -/
theorem coefficient_criterion {k : ℕ} (hk : 4 ≤ k) (ρ : ℕ → ℕ → ℚ)
    {H : MvPolynomial (Fin 2) ℚ} (hdeg : H.IsHomogeneous (k - 2))
    (hsym : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) H = H)
    (hdiv : MvPolynomial.X 0 * MvPolynomial.X 1 ∣ H)
    (hA : coeffPoly ρ k =
      MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.X 0 + MvPolynomial.X 1] H - H) :
    ∃ lam : ℚ,
      (lam : ℝ) = ((k - 1 : ℝ) / 2) *
          ∫ t in (0 : ℝ)..1,
            MvPolynomial.eval ![t, 1 - t] (MvPolynomial.map (algebraMap ℚ ℝ) H) ∧
        (∑ r ∈ Finset.Icc 2 (k - 2), ρ r (k - r) • (hoffmanDescZ r * hoffmanDescZ (k - r))) -
            lam • hoffmanDescZ k ∈
          Submodule.span ℚ
            {f : HoffmanAlgebra | ∃ a ∈ Finset.Icc 2 (k - 2),
              f = hoffmanDescDs (hoffmanDescZ a) (hoffmanDescZ (k - a))} := by
  rcases coefficient_criterion_explicit hk ρ hdeg hsym hdiv hA with ⟨hlam, heq⟩
  refine ⟨_, hlam, ?_⟩
  rw [heq]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ (by
    rw [Finset.mem_Icc] at ha
    exact Submodule.subset_span ⟨a, Finset.mem_Icc.mpr ⟨ha.1, by omega⟩, rfl⟩))

/-! ### Main Double-Shuffle Lemma and Weighted Sum Formula for MZVs -/

/-- Main double-shuffle lemma: for every $k \ge 6$,
$\sum_{r=3}^{k-2} \alpha_{r,k-r} z_r z_{k-r} - z_k$ lies in the $\mathbb{Q}$-span of
$\{\mathrm{ds}(z_a, z_{k-a}) : 2 \le a \le k - 2\}$. -/
theorem weighted_ds_mem_span (k : ℕ) (hk : 6 ≤ k) :
    (∑ r ∈ Finset.Icc 3 (k - 2),
        alpha r (k - r) • (hoffmanDescZ r * hoffmanDescZ (k - r))) -
      hoffmanDescZ k ∈
      Submodule.span ℚ
        {f : HoffmanAlgebra | ∃ a ∈ Finset.Icc 2 (k - 2),
          f = hoffmanDescDs (hoffmanDescZ a) (hoffmanDescZ (k - a))} := by
  let ρ : ℕ → ℕ → ℚ := fun r s ↦ if 3 ≤ r then alpha r s else 0
  let H : MvPolynomial (Fin 2) ℚ := (60 / ((k - 1 : ℕ) : ℚ)) •
    (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 *
      (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (k - 6))
  have hdeg : H.IsHomogeneous (k - 2) := by
    have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℚ 0
    have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℚ 1
    have hprod := ((hx0.mul hx1).mul (by simpa using (hx0.sub hx1).pow 2)).mul
      (by simpa using (hx0.add hx1).pow (k - 6))
    rw [show 1 + 1 + 2 + (k - 6) = k - 2 by omega] at hprod
    have hC : (MvPolynomial.C (60 / ((k - 1 : ℕ) : ℚ)) :
        MvPolynomial (Fin 2) ℚ).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C _ _
    dsimp only [H]; rw [MvPolynomial.smul_eq_C_mul]; simpa using hC.mul hprod
  have hsym : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) H = H := by
    dsimp only [H]
    simp only [map_smul, map_mul, map_sub, map_add, map_pow, MvPolynomial.rename_X,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    congr 1; ring
  have hdiv : MvPolynomial.X 0 * MvPolynomial.X 1 ∣ H := by
    refine ⟨(60 / ((k - 1 : ℕ) : ℚ)) • ((MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 *
        (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (k - 6)), ?_⟩
    dsimp only [H]; rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]; ring
  have hsplit_Icc : ∀ {M : Type} [AddCommMonoid M] (g : ℕ → M),
      g 2 = 0 → ∑ r ∈ Finset.Icc 2 (k - 2), g r = ∑ r ∈ Finset.Icc 3 (k - 2), g r := by
    intro M _ g hg2
    rw [show Finset.Icc 2 (k - 2) = insert 2 (Finset.Icc 3 (k - 2)) by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), hg2, zero_add]
  have hcoeffPoly : coeffPoly ρ k = (60 / ((k - 1 : ℕ) : ℚ)) •
      ∑ i ∈ Finset.Icc 2 (k - 3),
        (mu i k : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 0 ^ i *
          MvPolynomial.X 1 ^ (k - 2 - i) := by
    have hsplit_c := hsplit_Icc (fun r ↦ ((Nat.choose (k - 2) (r - 1) : ℚ) * ρ r (k - r)) •
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ (r - 1) * MvPolynomial.X 1 ^ (k - r - 1)))
      (by dsimp only [ρ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), mul_zero,
        zero_smul])
    rw [coeffPoly_apply, hsplit_c]
    have hterm : ∀ r ∈ Finset.Icc 3 (k - 2),
        ((Nat.choose (k - 2) (r - 1) : ℚ) * ρ r (k - r)) •
            (MvPolynomial.X 0 ^ (r - 1) * MvPolynomial.X 1 ^ (k - r - 1)) =
          (60 / ((k - 1 : ℕ) : ℚ)) • ((mu (r - 1) k : MvPolynomial (Fin 2) ℚ) *
            MvPolynomial.X 0 ^ (r - 1) * MvPolynomial.X 1 ^ (k - 2 - (r - 1))) := fun r hr ↦ by
      rw [Finset.mem_Icc] at hr
      rw [show ρ r (k - r) = alpha r (k - r) by simp [ρ, hr.1],
        alpha_eq_factorial_mul_mu hr.1 (by omega : 2 ≤ k - r), show r + (k - r) = k by omega]
      have hch_Q : (Nat.choose (k - 2) (r - 1) : ℚ) * ((r - 1).factorial : ℚ) *
          ((k - r - 1).factorial : ℚ) = ((k - 2).factorial : ℚ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : r - 1 ≤ k - 2)
        rw [show k - 2 - (r - 1) = k - r - 1 by omega] at h; exact_mod_cast h
      have hfac_k : ((k - 1).factorial : ℚ) = ((k - 1 : ℕ) : ℚ) * ((k - 2).factorial : ℚ) := by
        rw [show k - 1 = (k - 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      have hfk2 : ((k - 2).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - 2)
      have hk1_ne : ((k - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : k - 1 ≠ 0)
      have hch_ne : (Nat.choose (k - 2) (r - 1) : ℚ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega : r - 1 ≤ k - 2))
      have hcoeff_eq : (Nat.choose (k - 2) (r - 1) : ℚ) * (60 * ((r - 1).factorial : ℚ) *
            ((k - r - 1).factorial : ℚ) / ((k - 1).factorial : ℚ) * (mu (r - 1) k : ℚ)) =
          (60 / ((k - 1 : ℕ) : ℚ)) * (mu (r - 1) k : ℚ) := by
        rw [hfac_k, ← hch_Q]; field_simp
      rw [hcoeff_eq, show k - r - 1 = k - 2 - (r - 1) by omega, ← smul_smul]
      congr 1; rw [MvPolynomial.smul_eq_C_mul, map_intCast, mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]
    congr 1
    refine Finset.sum_bij (fun r _ ↦ r - 1) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
      (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_Icc] at hr ⊢; omega
    · rw [Finset.mem_Icc] at hr₁ hr₂; omega
    · rw [Finset.mem_Icc] at hi; exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hA : coeffPoly ρ k =
      MvPolynomial.bind₁ ![MvPolynomial.X 0, MvPolynomial.X 0 + MvPolynomial.X 1] H - H := by
    rw [hcoeffPoly, mu_generating_poly hk (MvPolynomial.X 0) (MvPolynomial.X 1)]
    dsimp only [H]
    simp only [map_smul, map_mul, map_sub, map_add, map_pow, MvPolynomial.bind₁_X_right,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← smul_sub]
    congr 1
    rw [show (MvPolynomial.X 0 - (MvPolynomial.X 0 + MvPolynomial.X 1) :
        MvPolynomial (Fin 2) ℚ) ^ 2 = MvPolynomial.X 1 ^ 2 by ring,
      show (MvPolynomial.X 0 + (MvPolynomial.X 0 + MvPolynomial.X 1) :
        MvPolynomial (Fin 2) ℚ) = 2 * MvPolynomial.X 0 + MvPolynomial.X 1 by ring]
    ring
  rcases coefficient_criterion (by omega : 4 ≤ k) ρ hdeg hsym hdiv hA with ⟨lam, hlam_int, hmem⟩
  have hlam_eq : lam = 1 := by
    have hfn : (fun t : ℝ ↦ MvPolynomial.eval ![t, 1 - t] (MvPolynomial.map (algebraMap ℚ ℝ) H)) =
        fun t : ℝ ↦ (60 / ((k - 1 : ℝ))) * (t * (1 - t) * (2 * t - 1) ^ 2) := by
      ext t; dsimp only [H]
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, MvPolynomial.eval_mul,
        MvPolynomial.eval_C, eq_ratCast]
      simp only [map_mul, map_sub, map_add, map_pow, MvPolynomial.map_X,
        MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
      rw [show (t + (1 - t) : ℝ) = 1 by ring, one_pow, mul_one,
        show t - (1 - t) = 2 * t - 1 by ring]
      push_cast; rw [hk1_cast]
    have hpoly_int : ∫ t in (0 : ℝ)..1, t * (1 - t) * (2 * t - 1) ^ 2 = 1 / 30 := by
      let F : ℝ → ℝ := fun t ↦
        (-4 / 5 : ℝ) * t ^ 5 + 2 * t ^ 4 - (5 / 3 : ℝ) * t ^ 3 + (1 / 2 : ℝ) * t ^ 2
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt F (t * (1 - t) * (2 * t - 1) ^ 2) t := fun t _ ↦ by
        convert (((hasDerivAt_pow 5 t).const_mul (-4 / 5 : ℝ)).add
          ((hasDerivAt_pow 4 t).const_mul (2 : ℝ))).sub
          ((hasDerivAt_pow 3 t).const_mul (5 / 3 : ℝ)) |>.add
          ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      dsimp only [F]; norm_num
    rw [intervalIntegral.integral_congr (fun t _ ↦ congrFun hfn t),
      intervalIntegral.integral_const_mul, hpoly_int] at hlam_int
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
      have hk6 : (6 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    exact_mod_cast (by rw [hlam_int]; field_simp; norm_num : (lam : ℝ) = ((1 : ℚ) : ℝ))
  have hmem_split := hsplit_Icc (fun r ↦ ρ r (k - r) • (hoffmanDescZ r * hoffmanDescZ (k - r)))
    (by dsimp only [ρ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), zero_smul])
  rw [hlam_eq, one_smul, hmem_split] at hmem
  rwa [show (∑ r ∈ Finset.Icc 3 (k - 2), ρ r (k - r) • (hoffmanDescZ r * hoffmanDescZ (k - r))) =
      ∑ r ∈ Finset.Icc 3 (k - 2), alpha r (k - r) • (hoffmanDescZ r * hoffmanDescZ (k - r)) from
    Finset.sum_congr rfl fun r hr ↦ by rw [Finset.mem_Icc] at hr; simp [ρ, hr.1]] at hmem

/-- **MZV weighted sum formula**: for every integer $k \ge 6$,
$\zeta(k) = \sum_{a=3}^{k-2} \alpha_{a, k-a} \zeta(a, k - a)$. -/
theorem weighted_sum_multipleZeta (k : ℕ) (hk : 6 ≤ k) :
    MultipleZeta.multipleZeta [k] =
      ∑ a ∈ Finset.Icc 3 (k - 2),
        (alpha a (k - a) : ℝ) * MultipleZeta.multipleZeta [a, k - a] := by
  have hker :
      Submodule.span ℚ
          {f : HoffmanAlgebra | ∃ a ∈ Finset.Icc 2 (k - 2),
            f = hoffmanDescDs (hoffmanDescZ a) (hoffmanDescZ (k - a))} ≤
        LinearMap.ker (hoffmanDescEval MultipleZeta.multipleZeta) :=
    Submodule.span_le.mpr fun f ⟨a, ha, hfa⟩ ↦ by
      rw [Finset.mem_Icc] at ha; subst hfa
      exact hoffmanDescEval_multipleZeta_ds
        (hoffmanDescZ_mem_hoffmanDescZero (by omega : 2 ≤ a))
        (hoffmanDescZ_mem_hoffmanDescZero (by omega : 2 ≤ k - a))
  have heval0 : hoffmanDescEval MultipleZeta.multipleZeta
      ((∑ r ∈ Finset.Icc 3 (k - 2),
          alpha r (k - r) • (hoffmanDescZ r * hoffmanDescZ (k - r))) -
        hoffmanDescZ k) = 0 := LinearMap.mem_ker.mp (hker (weighted_ds_mem_span k hk))
  rw [map_sub, map_sum, hoffmanDescEval_hoffmanDescZ _ (by omega : 1 ≤ k),
    show (∑ r ∈ Finset.Icc 3 (k - 2), hoffmanDescEval MultipleZeta.multipleZeta
        (alpha r (k - r) • (hoffmanDescZ r * hoffmanDescZ (k - r)))) =
      ∑ a ∈ Finset.Icc 3 (k - 2),
        (alpha a (k - a) : ℝ) * MultipleZeta.multipleZeta [a, k - a] from
      Finset.sum_congr rfl fun a ha ↦ by
        rw [Finset.mem_Icc] at ha
        rw [map_smul, hoffmanDescEval_hoffmanDescZ_mul _ (by omega : 1 ≤ a)
          (by omega : 1 ≤ k - a), Rat.smul_def],
    sub_eq_zero] at heval0
  exact heval0.symm

end Papers.arxiv_2607_21358
