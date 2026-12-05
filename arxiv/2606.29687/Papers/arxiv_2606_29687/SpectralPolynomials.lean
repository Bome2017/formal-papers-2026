module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Kol, Maor Ben-Shahar, Kfir Sulimany,
   Dirk Englund, "A Machine-Verified Proof of a Quantum-Optimization Conjecture",
   arXiv:2606.29687 (v1), https://arxiv.org/abs/2606.29687. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29687.ClassLPair
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Forced Node Polynomial and Palindromic Fejér–Riesz Factorization

This module defines the forced antipalindromic node polynomial
$$T_p(w) = \frac{1}{2p + 2} \sum_{m = 0}^{2p + 1} (-1)^{2p + 1 - m} w^m \in \mathbb{C}[X],$$
verifies its antipalindromy, unit-circle normalization $T_p(-1) = -1$, vanishing at the $p$
critical momenta $w_\ell = e^{i (\ell + 1)\pi / (p + 1)}$, and unit-circle bound
$\|T_p(w)\| \le 1$ (with strict inequality for $w \ne -1$), and proves directly under standard
Lean axioms via complex root factorization that there exists a palindromic partner
$R_p \in \mathbb{C}[X]$ completing $(R_p, T_p)$ to a class-$(2p + 1)$ $\mathrm{SU}(2)$ pair.

## Main declarations

- `Papers.«arxiv-2606.29687».targetT`: forced antipalindromic node polynomial
  $T_p \in \mathbb{C}[X]$.
- `Papers.«arxiv-2606.29687».targetTReal`: real-coefficient counterpart of $T_p$ in
  $\mathbb{R}[X]$.
- `Papers.«arxiv-2606.29687».isAntipalindromic_targetT`: $T_p$ is antipalindromic of degree
  $2p + 1$.
- `Papers.«arxiv-2606.29687».eval_targetT_criticalNode`: $T_p$ vanishes at all $p$ critical modes.
- `Papers.«arxiv-2606.29687».eval_targetT_neg_one`: $T_p(-1) = -1$.
- `Papers.«arxiv-2606.29687».norm_eval_targetT_le_one`,
  `Papers.«arxiv-2606.29687».norm_eval_targetT_lt_one`: unit-circle bound $\|T_p(w)\| \le 1$ and
  strict bound $\|T_p(w)\| < 1$ for $w \ne -1$.
- `Papers.«arxiv-2606.29687».spectralGapPolyReal`: real spectral gap polynomial
  $X^{2p + 1} + (T_p^{\mathbb{R}})^2 \in \mathbb{R}[X]$.
- `Papers.«arxiv-2606.29687».exists_isClassLPair_targetT`: existence of a degree-$(2p + 1)$
  palindromic partner $R$ making $(R, T_p)$ an `IsClassLPair (2 * p + 1) R (targetT p)`.

## Source correspondence

- `FGGring.tex` (`arXiv:2606.29687v1`):
  - `\label{sec:forced}`, `\label{eq:Tforced}`, `\label{eq:cval}`: `targetT`,
    `isAntipalindromic_targetT`, `mul_targetT_eq`, `eval_targetT_neg_one`,
    `eval_targetT_criticalNode`, `norm_eval_targetT_le_one`, `norm_eval_targetT_lt_one`.
  - `\label{sec:fejer}`: `spectralGapPolyReal`, `exists_isClassLPair_targetT`.

-/

public section

namespace Papers.arxiv_2606_29687

open Polynomial
open scoped BigOperators ComplexConjugate

section TargetPolynomial

/-- The forced node polynomial
$T_p(w) = \frac{1}{2p + 2} \sum_{m=0}^{2p+1} (-1)^{2p+1-m} w^m \in \mathbb{C}[X]$. -/
noncomputable def targetT (p : ℕ) : ℂ[X] :=
  C (1 / (2 * (p : ℂ) + 2)) *
    ∑ m ∈ Finset.range (2 * p + 2), C ((-1 : ℂ) ^ (2 * p + 1 - m)) * X ^ m

lemma targetT_def (p : ℕ) :
    targetT p = C (1 / (2 * (p : ℂ) + 2)) *
      ∑ m ∈ Finset.range (2 * p + 2), C ((-1 : ℂ) ^ (2 * p + 1 - m)) * X ^ m := by rfl

/-- Real-coefficient counterpart of `targetT p` in $\mathbb{R}[X]$. -/
noncomputable def targetTReal (p : ℕ) : ℝ[X] :=
  C (1 / (2 * (p : ℝ) + 2)) *
    ∑ m ∈ Finset.range (2 * p + 2), C ((-1 : ℝ) ^ (2 * p + 1 - m)) * X ^ m

lemma targetTReal_def (p : ℕ) :
    targetTReal p = C (1 / (2 * (p : ℝ) + 2)) *
      ∑ m ∈ Finset.range (2 * p + 2), C ((-1 : ℝ) ^ (2 * p + 1 - m)) * X ^ m := by rfl

/-- `targetT p` is obtained by mapping `targetTReal p` along `Complex.ofRealHom`. -/
lemma targetT_eq_map (p : ℕ) : targetT p = (targetTReal p).map Complex.ofRealHom := by
  rw [targetT_def, targetTReal_def]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_pow,
    Polynomial.map_X, Complex.ofRealHom_eq_coe]
  push_cast; rfl

private lemma coeff_target_aux {R : Type*} [Field R] (p k : ℕ) :
    (C (1 / (2 * (p : R) + 2)) *
        ∑ m ∈ Finset.range (2 * p + 2), C ((-1 : R) ^ (2 * p + 1 - m)) * X ^ m).coeff k =
      if k ≤ 2 * p + 1 then (1 / (2 * (p : R) + 2)) * (-1 : R) ^ (2 * p + 1 - k) else 0 := by
  rw [coeff_C_mul]
  change (1 / (2 * (p : R) + 2)) *
      (lcoeff R k) (∑ m ∈ Finset.range (2 * p + 2), C ((-1 : R) ^ (2 * p + 1 - m)) * X ^ m) = _
  rw [map_sum]; simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne; simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [Finset.sum_eq_zero, mul_zero]
    intro m hm
    have hm_le : m ≤ 2 * p + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp [show k ≠ m by omega]

@[simp]
lemma coeff_targetT (p k : ℕ) :
    (targetT p).coeff k =
      if k ≤ 2 * p + 1 then (1 / (2 * (p : ℂ) + 2)) * (-1 : ℂ) ^ (2 * p + 1 - k) else 0 := by
  rw [targetT_def]; exact coeff_target_aux p k

@[simp]
lemma coeff_targetTReal (p k : ℕ) :
    (targetTReal p).coeff k =
      if k ≤ 2 * p + 1 then (1 / (2 * (p : ℝ) + 2)) * (-1 : ℝ) ^ (2 * p + 1 - k) else 0 := by
  rw [targetTReal_def]; exact coeff_target_aux p k

lemma natDegree_targetTReal (p : ℕ) : (targetTReal p).natDegree = 2 * p + 1 := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn; simp [coeff_targetTReal, show ¬ n ≤ 2 * p + 1 by omega]
  · rw [coeff_targetTReal, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), Nat.sub_self, pow_zero,
      mul_one]
    positivity

lemma leadingCoeff_targetTReal (p : ℕ) :
    (targetTReal p).leadingCoeff = 1 / (2 * (p : ℝ) + 2) := by
  rw [leadingCoeff, natDegree_targetTReal, coeff_targetTReal,
    ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), Nat.sub_self, pow_zero, mul_one]

lemma natDegree_targetT (p : ℕ) : (targetT p).natDegree = 2 * p + 1 := by
  rw [targetT_eq_map, natDegree_map_eq_of_injective Complex.ofReal_injective, natDegree_targetTReal]

private lemma neg_one_pow_sub_eq {R : Type*} [Ring R] {p m : ℕ} (hm : m ≤ 2 * p + 1) :
    (-1 : R) ^ (2 * p + 1 - m) = -((-1 : R) ^ m) := by
  have h1 : (-1 : R) ^ (2 * p + 1 - m) * (-1 : R) ^ m = -1 := by
    rw [← pow_add, Nat.sub_add_cancel hm, pow_add, pow_mul]; norm_num
  have h2 : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc
    (-1 : R) ^ (2 * p + 1 - m)
        = ((-1 : R) ^ (2 * p + 1 - m) * (-1 : R) ^ m) * (-1 : R) ^ m := by
          rw [mul_assoc, h2, mul_one]
    _ = -((-1 : R) ^ m) := by rw [h1, neg_one_mul]

/-- The forced node polynomial `targetT p` is $(2p + 1, -1)$-sign-reciprocal
(antipalindromic). -/
theorem isAntipalindromic_targetT (p : ℕ) : (targetT p).IsSignReciprocal (2 * p + 1) (-1) := by
  refine isSignReciprocal_iff_coeff.mpr ⟨fun k hk ↦ ?_, fun m hm ↦ ?_⟩
  · simp [coeff_targetT, show ¬ k ≤ 2 * p + 1 by omega]
  · have hsub_le : 2 * p + 1 - m ≤ 2 * p + 1 := Nat.sub_le _ _
    rw [coeff_targetT, ite_eq_left_iff.mpr (fun h ↦ absurd hsub_le h), coeff_targetT,
      ite_eq_left_iff.mpr (fun h ↦ absurd hm h), Nat.sub_sub_self hm, neg_one_pow_sub_eq hm]
    ring

private lemma mul_target_aux {R : Type*} [Field R] (p : ℕ) :
    (X + 1) * (C (1 / (2 * (p : R) + 2)) *
        ∑ m ∈ Finset.range (2 * p + 2), C ((-1 : R) ^ (2 * p + 1 - m)) * X ^ m) =
      C (1 / (2 * (p : R) + 2)) * (X ^ (2 * p + 2) - 1) := by
  have hsum : (∑ m ∈ Finset.range (2 * p + 2), C ((-1 : R) ^ (2 * p + 1 - m)) * X ^ m) =
      -(∑ m ∈ Finset.range (2 * p + 2), (-X) ^ m) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ 2 * p + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hC : C ((-1 : R) ^ m) = (-1 : R[X]) ^ m := by rw [map_pow, map_neg, map_one]
    rw [neg_one_pow_sub_eq hm_le, map_neg, neg_mul, neg_inj, neg_eq_neg_one_mul (X : R[X]),
      mul_pow, hC]
  have heven : (-X : R[X]) ^ (2 * p + 2) = X ^ (2 * p + 2) := by
    rw [show 2 * p + 2 = 2 * (p + 1) by ring, pow_mul, neg_sq, ← pow_mul]
  have hmul : (X + 1 : R[X]) * (-(∑ m ∈ Finset.range (2 * p + 2), (-X) ^ m)) =
      X ^ (2 * p + 2) - 1 := by
    calc
      (X + 1 : R[X]) * (-(∑ m ∈ Finset.range (2 * p + 2), (-X) ^ m))
          = (∑ m ∈ Finset.range (2 * p + 2), (-X) ^ m) * ((-X) - 1) := by ring
      _ = (-X) ^ (2 * p + 2) - 1 := geom_sum_mul (-X : R[X]) (2 * p + 2)
      _ = X ^ (2 * p + 2) - 1 := by rw [heven]
  calc
    (X + 1) * (C (1 / (2 * (p : R) + 2)) *
        ∑ m ∈ Finset.range (2 * p + 2), C ((-1 : R) ^ (2 * p + 1 - m)) * X ^ m)
        = C (1 / (2 * (p : R) + 2)) *
            ((X + 1) * ∑ m ∈ Finset.range (2 * p + 2),
              C ((-1 : R) ^ (2 * p + 1 - m)) * X ^ m) := by ring
    _ = C (1 / (2 * (p : R) + 2)) * (X ^ (2 * p + 2) - 1) := by rw [hsum, hmul]

lemma mul_targetTReal_eq (p : ℕ) :
    (X + 1) * targetTReal p = C (1 / (2 * (p : ℝ) + 2)) * (X ^ (2 * p + 2) - 1) := by
  rw [targetTReal_def]; exact mul_target_aux p

/-- Polynomial identity $(w + 1) T_p(w) = \frac{1}{2p + 2} (w^{2p + 2} - 1)$. -/
theorem mul_targetT_eq (p : ℕ) :
    (X + 1) * targetT p = C (1 / (2 * (p : ℂ) + 2)) * (X ^ (2 * p + 2) - 1) := by
  rw [targetT_def]; exact mul_target_aux p

private lemma eval_target_neg_one_aux {R : Type*} [Field R] [CharZero R] (p : ℕ) :
    (C (1 / (2 * (p : R) + 2)) *
        ∑ m ∈ Finset.range (2 * p + 2), C ((-1 : R) ^ (2 * p + 1 - m)) * X ^ m).eval (-1) =
      -1 := by
  rw [eval_mul, eval_C, ← coe_evalRingHom, map_sum, coe_evalRingHom]
  have hsum : (∑ m ∈ Finset.range (2 * p + 2),
      (C ((-1 : R) ^ (2 * p + 1 - m)) * X ^ m).eval (-1)) = -(2 * (p : R) + 2) := by
    calc
      (∑ m ∈ Finset.range (2 * p + 2), (C ((-1 : R) ^ (2 * p + 1 - m)) * X ^ m).eval (-1))
          = ∑ m ∈ Finset.range (2 * p + 2), (-1 : R) := Finset.sum_congr rfl fun m hm ↦ by
              have hm_le : m ≤ 2 * p + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
              simp only [eval_mul, eval_C, eval_pow, eval_X]
              rw [← pow_add, Nat.sub_add_cancel hm_le, pow_add, pow_mul]; norm_num
      _ = -(2 * (p : R) + 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hne : (2 * (p : R) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * p + 2 ≠ 0)
  rw [hsum, one_div, mul_neg, inv_mul_cancel₀ hne]

lemma eval_targetTReal_neg_one (p : ℕ) : (targetTReal p).eval (-1) = -1 := by
  rw [targetTReal_def]; exact eval_target_neg_one_aux p

/-- Unit-circle normalization at the unsteerable mode $w = -1$: $T_p(-1) = -1$. -/
theorem eval_targetT_neg_one (p : ℕ) : (targetT p).eval (-1) = -1 := by
  rw [targetT_def]; exact eval_target_neg_one_aux p

/-- Vanishing of `targetT p` at $w = 1$. -/
theorem eval_targetT_one (p : ℕ) : (targetT p).eval 1 = 0 := by
  have h := congrArg (eval 1) (mul_targetT_eq p)
  simp only [eval_mul, eval_add, eval_X, eval_one, eval_C, eval_sub, eval_pow, one_pow,
    sub_self, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- Vanishing of `targetT p` at all $p$ critical momenta
$w_\ell = \exp(i (\ell + 1) \pi / (p + 1))$ for $\ell \in \{0, \dots, p - 1\}$. -/
theorem eval_targetT_criticalNode (p : ℕ) (ℓ : Fin p) :
    (targetT p).eval
      (Complex.exp (Complex.I * (((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ)))) = 0 := by
  let θ : ℝ := ((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ)
  let w : ℂ := Complex.exp (Complex.I * (((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ)))
  have hw_eq : w = Complex.exp (Complex.I * (θ : ℂ)) := by dsimp [w, θ]; push_cast; rfl
  have hp0 : (p + 1 : ℝ) ≠ 0 := by positivity
  have hpow : w ^ (2 * p + 2) = 1 := by
    rw [hw_eq, ← Complex.exp_nat_mul]
    have hexp : ((2 * p + 2 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) =
        (((ℓ : ℤ) + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hp_c : ((p : ℂ) + 1) ≠ 0 := by exact_mod_cast hp0
      dsimp [θ]; push_cast; field_simp [hp_c]
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  have hmul : (w + 1) * (targetT p).eval w = 0 := by
    have h := congrArg (eval w) (mul_targetT_eq p)
    simp only [eval_mul, eval_add, eval_X, eval_one, eval_C, eval_sub, eval_pow] at h
    rw [h, hpow, sub_self, mul_zero]
  have hne : w + 1 ≠ 0 := fun heq ↦ by
    have him : w.im = 0 := by rw [eq_neg_of_add_eq_zero_left heq]; simp
    have hsin : w.im = Real.sin θ := by
      rw [hw_eq, mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I_im]
    have hθ_lt : θ < Real.pi := by
      dsimp [θ]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < p + 1)]
      have hℓ : (ℓ : ℝ) + 1 < p + 1 := by exact_mod_cast Nat.succ_lt_succ ℓ.isLt
      nlinarith [Real.pi_pos]
    linarith [Real.sin_pos_of_pos_of_lt_pi (by dsimp [θ]; positivity) hθ_lt]
  exact (mul_eq_zero.mp hmul).resolve_left hne

private lemma sum_range_two_mul_succ (u : ℂ) (p : ℕ) :
    (∑ m ∈ Finset.range (2 * p + 2), u ^ m) =
      (1 + u) * ∑ j ∈ Finset.range (p + 1), u ^ (2 * j) := by
  induction p with
  | zero => simp; ring
  | succ p ih =>
    rw [show 2 * (p + 1) + 2 = (2 * p + 2) + 2 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [show 2 * p + 2 = 2 * (p + 1) by ring, show 2 * p + 3 = 2 * (p + 1) + 1 by ring, pow_succ]
    ring

private lemma eval_targetT_factor (p : ℕ) (w : ℂ) :
    (targetT p).eval w =
      -(1 / (2 * (p : ℂ) + 2)) * (1 + (-w)) *
        ∑ j ∈ Finset.range (p + 1), (-w) ^ (2 * j) := by
  rw [targetT_def, eval_mul, eval_C, ← coe_evalRingHom, map_sum, coe_evalRingHom]
  have hsum : (∑ m ∈ Finset.range (2 * p + 2),
      (C ((-1 : ℂ) ^ (2 * p + 1 - m)) * X ^ m).eval w) =
      -(∑ m ∈ Finset.range (2 * p + 2), (-w) ^ m) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ 2 * p + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [neg_one_pow_sub_eq hm_le, neg_mul, ← mul_pow, neg_one_mul]
  rw [hsum, sum_range_two_mul_succ (-w) p]; ring

private lemma norm_eval_targetT_formula (p : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖(targetT p).eval w‖ =
      (1 / (2 * (p : ℝ) + 2)) * ‖1 + (-w)‖ * ‖∑ j ∈ Finset.range (p + 1), (-w) ^ (2 * j)‖ ∧
    ‖∑ j ∈ Finset.range (p + 1), (-w) ^ (2 * j)‖ ≤ (p : ℝ) + 1 ∧
    ‖1 + (-w)‖ ^ 2 = 2 + 2 * (-w).re := by
  have hu : ‖-w‖ = 1 := by simp [hw]
  have hscale : ‖-(1 / (2 * (p : ℂ) + 2))‖ = 1 / (2 * (p : ℝ) + 2) := by
    rw [norm_neg, one_div, norm_inv]
    have hpos : (0 : ℝ) < 2 * (p : ℝ) + 2 := by positivity
    have hcast : (2 * (p : ℂ) + 2) = ((2 * (p : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hpos.le, one_div]
  have hsum : ‖∑ j ∈ Finset.range (p + 1), (-w) ^ (2 * j)‖ ≤ (p : ℝ) + 1 :=
    (norm_sum_le _ _).trans_eq (by
      trans ∑ _ ∈ Finset.range (p + 1), (1 : ℝ)
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_pow, hu, one_pow]
      · simp)
  have hsq : ‖1 + (-w)‖ ^ 2 = 2 + 2 * (-w).re := by
    have hns : (-w).re ^ 2 + (-w).im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (-w)
      rw [hu, one_pow, Complex.normSq_apply] at h; linarith
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]; linarith
  exact ⟨by rw [eval_targetT_factor, norm_mul, norm_mul, hscale], hsum, hsq⟩

/-- On the unit circle $\|w\| = 1$, the forced polynomial satisfies $\|T_p(w)\| \le 1$. -/
theorem norm_eval_targetT_le_one (p : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖(targetT p).eval w‖ ≤ 1 := by
  obtain ⟨hform, hsum, hsq⟩ := norm_eval_targetT_formula p hw
  have h1u : ‖1 + (-w)‖ ≤ 2 := by
    have hre : (-w).re ≤ 1 := (Complex.re_le_norm (-w)).trans_eq (by simp [hw])
    nlinarith [norm_nonneg (1 + (-w))]
  rw [hform]
  have hmul_le := mul_le_mul (mul_le_mul_of_nonneg_left h1u (by positivity :
    0 ≤ 1 / (2 * (p : ℝ) + 2))) hsum (norm_nonneg _) (by positivity)
  have hne : (2 * (p : ℝ) + 2) ≠ 0 := by positivity
  exact hmul_le.trans_eq (by field_simp [hne])

/-- Away from $w = -1$ on the unit circle, the forced polynomial satisfies $\|T_p(w)\| < 1$. -/
theorem norm_eval_targetT_lt_one (p : ℕ) {w : ℂ} (hw : ‖w‖ = 1) (hne : w ≠ -1) :
    ‖(targetT p).eval w‖ < 1 := by
  obtain ⟨hform, hsum, hsq⟩ := norm_eval_targetT_formula p hw
  have hu : ‖-w‖ = 1 := by simp [hw]
  have hune : -w ≠ 1 := fun heq ↦ hne (by linear_combination -heq)
  have hre_lt : (-w).re < 1 := by
    rcases lt_or_eq_of_le ((Complex.re_le_norm (-w)).trans_eq hu) with hlt | heq
    · exact hlt
    · exfalso
      have hns : (-w).re ^ 2 + (-w).im ^ 2 = 1 := by
        have h := Complex.normSq_eq_norm_sq (-w)
        rw [hu, one_pow, Complex.normSq_apply] at h; linarith
      have him : (-w).im = 0 := by nlinarith
      exact hune (Complex.ext heq him)
  have h1u : ‖1 + (-w)‖ < 2 := by nlinarith [norm_nonneg (1 + (-w))]
  rw [hform]
  have hmul1 := mul_le_mul_of_nonneg_left hsum (by positivity :
    0 ≤ (1 / (2 * (p : ℝ) + 2)) * ‖1 + (-w)‖)
  have hmul2 : (1 / (2 * (p : ℝ) + 2)) * ‖1 + (-w)‖ * ((p : ℝ) + 1) <
      (1 / (2 * (p : ℝ) + 2)) * 2 * ((p : ℝ) + 1) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1u (by positivity)) (by positivity)
  have hne' : (2 * (p : ℝ) + 2) ≠ 0 := by positivity
  exact hmul1.trans_lt (hmul2.trans_eq (by field_simp [hne']))

end TargetPolynomial

section FejerRieszFactorization

/-- The real spectral gap polynomial $X^{2p + 1} + (T_p^{\mathbb{R}})^2 \in \mathbb{R}[X]$,
corresponding to $w^{2p + 1}(1 - \|T_p(w)\|^2)$ on the unit circle $\|w\| = 1$. -/
noncomputable def spectralGapPolyReal (p : ℕ) : ℝ[X] :=
  X ^ (2 * p + 1) + targetTReal p ^ 2

lemma spectralGapPolyReal_def (p : ℕ) :
    spectralGapPolyReal p = X ^ (2 * p + 1) + targetTReal p ^ 2 := by rfl

private lemma eval_map_ofReal (P : ℝ[X]) (x : ℝ) :
    (P.map Complex.ofRealHom).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  rw [eval_eq_sum_range, eval_eq_sum_range,
    natDegree_map_eq_of_injective Complex.ofReal_injective]
  push_cast
  exact Finset.sum_congr rfl fun k _ ↦ by simp [coeff_map]

private lemma eval_map_star (P : ℂ[X]) (z : ℂ) :
    (P.map (starRingEnd ℂ)).eval (star z) = star (P.eval z) := by
  rw [eval_eq_sum_range, eval_eq_sum_range,
    natDegree_map_eq_of_injective (starRingEnd ℂ).injective, star_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [coeff_map]

private lemma targetTReal_sq_deg_lead (p : ℕ) :
    (targetTReal p ^ 2).natDegree = 4 * p + 2 ∧
    (targetTReal p ^ 2).leadingCoeff = (1 / (2 * (p : ℝ) + 2)) ^ 2 := by
  have hT0 : targetTReal p ≠ 0 := fun h0 ↦ by
    have hl := leadingCoeff_targetTReal p; rw [h0, leadingCoeff_zero] at hl
    linarith [show (0 : ℝ) < 1 / (2 * (p : ℝ) + 2) by positivity]
  exact ⟨by rw [sq, natDegree_mul hT0 hT0, natDegree_targetTReal]; ring,
    by rw [sq, leadingCoeff_mul, ← sq, leadingCoeff_targetTReal]⟩

private lemma natDegree_spectralGapPolyReal (p : ℕ) :
    (spectralGapPolyReal p).natDegree = 4 * p + 2 := by
  have ⟨hT2, _⟩ := targetTReal_sq_deg_lead p
  have hlt : (X ^ (2 * p + 1) : ℝ[X]).natDegree < (targetTReal p ^ 2).natDegree := by
    rw [natDegree_X_pow, hT2]; omega
  rw [spectralGapPolyReal_def, natDegree_add_eq_right_of_natDegree_lt hlt, hT2]

private lemma leadingCoeff_spectralGapPolyReal (p : ℕ) :
    (spectralGapPolyReal p).leadingCoeff = (1 / (2 * (p : ℝ) + 2)) ^ 2 := by
  have ⟨hT2, hL2⟩ := targetTReal_sq_deg_lead p
  rw [leadingCoeff, natDegree_spectralGapPolyReal, spectralGapPolyReal_def, coeff_add,
    coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_add, ← hT2,
    ← leadingCoeff, hL2]

private lemma isSignReciprocal_spectralGapPolyReal (p : ℕ) :
    (spectralGapPolyReal p).IsSignReciprocal (4 * p + 2) 1 := by
  refine isSignReciprocal_of_cofinite_eval_inv (natDegree_spectralGapPolyReal p).le ∅
    fun w _ hw ↦ ?_
  have hTw : w ^ (2 * p + 1) * (targetTReal p).eval w⁻¹ = -(targetTReal p).eval w := by
    have hc := isSignReciprocal_mul_eval_inv (isAntipalindromic_targetT p)
      (Complex.ofReal_ne_zero.mpr hw)
    rw [targetT_eq_map, ← Complex.ofReal_inv, eval_map_ofReal, eval_map_ofReal] at hc
    exact Complex.ofReal_inj.mp (by simpa using hc)
  simp only [spectralGapPolyReal_def, eval_add, eval_pow, eval_X, one_mul]
  have h1 : w ^ (4 * p + 2) * (w⁻¹) ^ (2 * p + 1) = w ^ (2 * p + 1) := by
    rw [show 4 * p + 2 = (2 * p + 1) + (2 * p + 1) by ring, pow_add, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hw, one_pow, mul_one]
  have h2 : w ^ (4 * p + 2) * (targetTReal p).eval w⁻¹ ^ 2 = (targetTReal p).eval w ^ 2 := by
    rw [show 4 * p + 2 = (2 * p + 1) * 2 by ring, pow_mul, ← mul_pow, hTw, neg_sq]
  rw [mul_add, h1, h2]

private lemma deriv_targetTReal_relation (p : ℕ) :
    targetTReal p + (X + 1) * (targetTReal p).derivative = X ^ (2 * p + 1) := by
  have h := congrArg derivative (mul_targetTReal_eq p)
  simp only [derivative_mul, derivative_add, derivative_X, derivative_one, add_zero, one_mul,
    derivative_C, zero_mul, zero_add, derivative_sub, derivative_X_pow, sub_zero] at h
  have hne : (2 * (p : ℝ) + 2) ≠ 0 := by positivity
  have hrhs : C (1 / (2 * (p : ℝ) + 2)) * (C ((2 * p + 2 : ℕ) : ℝ) * X ^ (2 * p + 2 - 1)) =
      X ^ (2 * p + 1) := by
    rw [← mul_assoc, ← C_mul, show 2 * p + 2 - 1 = 2 * p + 1 by omega]
    have hcoeff : 1 / (2 * (p : ℝ) + 2) * ((2 * p + 2 : ℕ) : ℝ) = 1 := by
      push_cast; field_simp [hne]
    rw [hcoeff, C_1, one_mul]
  rwa [hrhs] at h

private lemma deriv_eval_targetTReal_neg_one (p : ℕ) :
    (targetTReal p).derivative.eval (-1) = (2 * (p : ℝ) + 1) / 2 := by
  have h := congrArg (fun q ↦ q.derivative.eval (-1)) (deriv_targetTReal_relation p)
  simp only [derivative_add, derivative_mul, derivative_X, derivative_one, add_zero, one_mul,
    derivative_X_pow, eval_add, eval_mul, eval_C, eval_one, eval_X, eval_pow] at h
  rw [show 2 * p + 1 - 1 = 2 * p by omega, show (-1 : ℝ) ^ (2 * p) = 1 by rw [pow_mul]; norm_num,
    show (-1 : ℝ) + 1 = 0 by ring, zero_mul, add_zero, mul_one] at h
  push_cast at h; linarith

private lemma deriv_X_pow_two_mul_eval_neg_one (p : ℕ) :
    ((X ^ (2 * p) : ℝ[X]).derivative).eval (-1) = -(2 * (p : ℝ)) := by
  rw [derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]
  rcases p with _ | p
  · simp
  · rw [show (-1 : ℝ) ^ (2 * (p + 1) - 1) = -1 by
      rw [show 2 * (p + 1) - 1 = 2 * p + 1 by omega, pow_add, pow_mul]; norm_num]
    push_cast; ring

private lemma deriv2_eval_targetTReal_neg_one (p : ℕ) :
    (targetTReal p).derivative.derivative.eval (-1) =
      -(2 * (p : ℝ) + 1) * (2 * (p : ℝ)) / 3 := by
  have h1 : (2 : ℝ[X]) * (targetTReal p).derivative +
      (X + 1) * (targetTReal p).derivative.derivative =
      C ((2 * p + 1 : ℕ) : ℝ) * X ^ (2 * p) := by
    have h := congrArg derivative (deriv_targetTReal_relation p)
    simp only [derivative_add, derivative_mul, derivative_X, derivative_one, add_zero, one_mul,
      derivative_X_pow, show 2 * p + 1 - 1 = 2 * p by omega] at h
    linear_combination h
  have h2 := congrArg (fun q ↦ q.derivative.eval (-1)) h1
  simp only [derivative_add, derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_X,
    derivative_one, add_zero, one_mul, derivative_C, eval_add, eval_mul, eval_ofNat, eval_X,
    eval_one, eval_C] at h2
  rw [deriv_X_pow_two_mul_eval_neg_one, show (-1 : ℝ) + 1 = 0 by ring, zero_mul, add_zero] at h2
  push_cast at h2; linarith

private lemma spectralGapPolyReal_factor (p : ℕ) :
    ∃ P : ℝ[X],
      spectralGapPolyReal p = (X + 1) ^ 2 * P ∧ P.natDegree = 4 * p ∧ 0 < P.leadingCoeff ∧
      P.IsSignReciprocal (4 * p) 1 ∧
      P.eval (-1) = (2 * (p : ℝ) + 1) * (2 * (p : ℝ) + 3) / 12 := by
  have hev0 : (spectralGapPolyReal p).eval (-1) = 0 := by
    rw [spectralGapPolyReal_def, eval_add, eval_pow, eval_X, eval_pow, eval_targetTReal_neg_one,
      show (-1 : ℝ) ^ (2 * p + 1) = -1 by rw [pow_add, pow_mul]; norm_num]
    norm_num
  have hev1 : (spectralGapPolyReal p).derivative.eval (-1) = 0 := by
    rw [spectralGapPolyReal_def, derivative_add, derivative_X_pow, sq, derivative_mul]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_targetTReal_neg_one,
      deriv_eval_targetTReal_neg_one, show 2 * p + 1 - 1 = 2 * p by omega,
      show (-1 : ℝ) ^ (2 * p) = 1 by rw [pow_mul]; norm_num]
    push_cast; ring
  obtain ⟨Q₁, hQ₁⟩ : X + 1 ∣ spectralGapPolyReal p := by
    have hroot : (spectralGapPolyReal p).IsRoot (-1) := hev0
    rwa [← dvd_iff_isRoot, C_neg, C_1, sub_neg_eq_add] at hroot
  have hQ₁_eval : Q₁.eval (-1) = 0 := by
    have hderiv := congrArg (fun q ↦ q.derivative.eval (-1)) hQ₁
    simp only [derivative_mul, derivative_add, derivative_X, derivative_one, add_zero, one_mul,
      eval_add, eval_mul, eval_X, eval_one] at hderiv
    rw [hev1, show (-1 : ℝ) + 1 = 0 by ring, zero_mul, add_zero] at hderiv
    exact hderiv.symm
  obtain ⟨P, hP⟩ : X + 1 ∣ Q₁ := by
    have hroot : Q₁.IsRoot (-1) := hQ₁_eval
    rwa [← dvd_iff_isRoot, C_neg, C_1, sub_neg_eq_add] at hroot
  have hfac : spectralGapPolyReal p = (X + 1) ^ 2 * P := by rw [hQ₁, hP, sq, mul_assoc]
  have hmonic : ((X + 1 : ℝ[X]) ^ 2).Monic := (monic_X_add_C 1).pow 2
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hl := leadingCoeff_spectralGapPolyReal p
    rw [hfac, h0, mul_zero, leadingCoeff_zero] at hl
    linarith [show (0 : ℝ) < (1 / (2 * (p : ℝ) + 2)) ^ 2 by positivity]
  have hdegX2 : ((X + 1 : ℝ[X]) ^ 2).natDegree = 2 := by compute_degree!
  have hP_deg : P.natDegree = 4 * p := by
    have hd := natDegree_spectralGapPolyReal p
    rw [hfac, natDegree_mul hmonic.ne_zero hP_ne, hdegX2] at hd; omega
  have hP_lead : 0 < P.leadingCoeff := by
    have hl := leadingCoeff_spectralGapPolyReal p
    rw [hfac, leadingCoeff_mul, hmonic.leadingCoeff, one_mul] at hl; rw [hl]; positivity
  have hP_symm : P.IsSignReciprocal (4 * p) 1 := by
    refine isSignReciprocal_of_cofinite_eval_inv hP_deg.le {-1} fun w hw_mem hw0 ↦ ?_
    have hw1sq : (w + 1) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (fun heq ↦ hw_mem (Finset.mem_singleton.mpr (eq_neg_of_add_eq_zero_left heq)))
    have hX2_eval : w ^ 2 * (w⁻¹ + 1) ^ 2 = (w + 1) ^ 2 := by
      simpa using isSignReciprocal_mul_eval_inv (isSignReciprocal_X_add_one_pow (R := ℝ) 2) hw0
    have hmul_eq : (w + 1) ^ 2 * (w ^ (4 * p) * P.eval w⁻¹) = (w + 1) ^ 2 * (1 * P.eval w) := by
      calc
        (w + 1) ^ 2 * (w ^ (4 * p) * P.eval w⁻¹)
            = (w ^ 2 * (w⁻¹ + 1) ^ 2) * (w ^ (4 * p) * P.eval w⁻¹) := by rw [hX2_eval]
        _ = w ^ (4 * p + 2) * (((X + 1) ^ 2 * P).eval w⁻¹) := by
              simp only [eval_mul, eval_pow, eval_add, eval_X, eval_one]
              rw [show 4 * p + 2 = 2 + 4 * p by ring, pow_add]; ring
        _ = w ^ (4 * p + 2) * (spectralGapPolyReal p).eval w⁻¹ := by rw [← hfac]
        _ = 1 * (spectralGapPolyReal p).eval w :=
              isSignReciprocal_mul_eval_inv (isSignReciprocal_spectralGapPolyReal p) hw0
        _ = (w + 1) ^ 2 * (1 * P.eval w) := by
              rw [one_mul, hfac, eval_mul, eval_pow, eval_add, eval_X, eval_one, one_mul]
    exact mul_left_cancel₀ hw1sq hmul_eq
  have hP_neg1 : P.eval (-1) = (2 * (p : ℝ) + 1) * (2 * (p : ℝ) + 3) / 12 := by
    have hdX1sq : ((X + 1 : ℝ[X]) ^ 2).derivative = 2 * (X + 1) := by
      rw [sq, derivative_mul, derivative_add, derivative_X, derivative_one, add_zero, one_mul]; ring
    have hLHS : (spectralGapPolyReal p).derivative.derivative.eval (-1) = 2 * P.eval (-1) := by
      have hd1 : ((X + 1 : ℝ[X]) ^ 2 * P).derivative =
          2 * (X + 1) * P + (X + 1) ^ 2 * P.derivative := by rw [derivative_mul, hdX1sq]
      have hdA : (2 * (X + 1) * P).derivative = 2 * P + 2 * (X + 1) * P.derivative := by
        rw [derivative_mul, derivative_mul]
        simp only [derivative_ofNat, zero_mul, zero_add, derivative_add, derivative_X,
          derivative_one, add_zero, mul_one]
      have hdB : ((X + 1 : ℝ[X]) ^ 2 * P.derivative).derivative =
          2 * (X + 1) * P.derivative + (X + 1) ^ 2 * P.derivative.derivative := by
        rw [derivative_mul, hdX1sq]
      rw [hfac, hd1, derivative_add, hdA, hdB]
      simp only [eval_add, eval_mul, eval_ofNat, eval_X, eval_one, eval_pow]; ring
    have hRHS : (spectralGapPolyReal p).derivative.derivative.eval (-1) =
        (2 * (p : ℝ) + 1) * (2 * (p : ℝ) + 3) / 6 := by
      have hd1 : (spectralGapPolyReal p).derivative =
          C ((2 * p + 1 : ℕ) : ℝ) * X ^ (2 * p) +
            2 * targetTReal p * (targetTReal p).derivative := by
        rw [spectralGapPolyReal_def, derivative_add, derivative_X_pow,
          show 2 * p + 1 - 1 = 2 * p by omega, sq, derivative_mul]; ring
      have hd2 : (spectralGapPolyReal p).derivative.derivative =
          C ((2 * p + 1 : ℕ) : ℝ) * (X ^ (2 * p) : ℝ[X]).derivative +
            2 * ((targetTReal p).derivative ^ 2 +
              targetTReal p * (targetTReal p).derivative.derivative) := by
        rw [hd1, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
          derivative_mul, derivative_mul]
        simp only [derivative_ofNat, zero_mul, zero_add]; ring
      rw [hd2, eval_add, eval_mul, eval_C, eval_mul, eval_ofNat, eval_add, eval_pow, eval_mul,
        deriv_X_pow_two_mul_eval_neg_one, eval_targetTReal_neg_one,
        deriv_eval_targetTReal_neg_one, deriv2_eval_targetTReal_neg_one]
      push_cast; ring
    linarith
  exact ⟨P, hfac, hP_deg, hP_lead, hP_symm, hP_neg1⟩

private lemma spectralGapPolyReal_pos_of_neg {p : ℕ} {x : ℝ} (hx : x < 0) (hne : x ≠ -1) :
    0 < (spectralGapPolyReal p).eval x := by
  set y : ℝ := -x
  have hy_pos : 0 < y := by dsimp [y]; linarith
  have hy_ne : y ≠ 1 := fun h ↦ hne (by dsimp [y] at h; linarith)
  set s : ℝ := Real.sqrt y
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy_pos
  have hs_sq : s ^ 2 = y := Real.sq_sqrt hy_pos.le
  have hS : (2 * (p : ℝ) + 2) * s ^ (2 * p + 1) < ∑ m ∈ Finset.range (2 * p + 2), y ^ m := by
    have hrefl : ∑ m ∈ Finset.range (2 * p + 2), y ^ (2 * p + 1 - m) =
        ∑ m ∈ Finset.range (2 * p + 2), y ^ m := by
      simpa using Finset.sum_range_reflect (fun m ↦ y ^ m) (2 * p + 2)
    have hdouble : 2 * ∑ m ∈ Finset.range (2 * p + 2), y ^ m =
        ∑ m ∈ Finset.range (2 * p + 2), (y ^ m + y ^ (2 * p + 1 - m)) := by
      rw [Finset.sum_add_distrib, hrefl, two_mul]
    have hterm : ∀ m ∈ Finset.range (2 * p + 2),
        2 * s ^ (2 * p + 1) < y ^ m + y ^ (2 * p + 1 - m) := fun m hm ↦ by
      have hm_le : m ≤ 2 * p + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hne_exp : m ≠ 2 * p + 1 - m := by omega
      have hne_pow : y ^ m ≠ y ^ (2 * p + 1 - m) := by
        rcases lt_or_gt_of_ne hy_ne with hy_lt | hy_gt
        · rcases lt_or_gt_of_ne hne_exp with hm_lt | hm_gt
          · exact ne_of_gt (pow_lt_pow_right_of_lt_one₀ hy_pos hy_lt hm_lt)
          · exact ne_of_lt (pow_lt_pow_right_of_lt_one₀ hy_pos hy_lt hm_gt)
        · rcases lt_or_gt_of_ne hne_exp with hm_lt | hm_gt
          · exact ne_of_lt (pow_lt_pow_right₀ hy_gt hm_lt)
          · exact ne_of_gt (pow_lt_pow_right₀ hy_gt hm_gt)
      have hdiff_pos : 0 < (y ^ m - y ^ (2 * p + 1 - m)) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr hne_pow)
      have hprod : y ^ m * y ^ (2 * p + 1 - m) = (s ^ (2 * p + 1)) ^ 2 := by
        rw [← pow_add, Nat.add_sub_cancel' hm_le, ← hs_sq, ← pow_mul, mul_comm 2, pow_mul]
      have hsq_lt : (2 * s ^ (2 * p + 1)) ^ 2 < (y ^ m + y ^ (2 * p + 1 - m)) ^ 2 := by
        nlinarith [hdiff_pos, hprod]
      nlinarith [show 0 < 2 * s ^ (2 * p + 1) by positivity,
        show 0 < y ^ m + y ^ (2 * p + 1 - m) by positivity]
    have hsum_lt := Finset.sum_lt_sum (fun m hm ↦ (hterm m hm).le)
      ⟨0, Finset.mem_range.mpr (by omega), hterm 0 (Finset.mem_range.mpr (by omega))⟩
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hdouble] at hsum_lt
    push_cast at hsum_lt; linarith
  have hS_sq : (2 * (p : ℝ) + 2) ^ 2 * y ^ (2 * p + 1) <
      (∑ m ∈ Finset.range (2 * p + 2), y ^ m) ^ 2 := by
    have hS_nonneg : 0 ≤ ∑ m ∈ Finset.range (2 * p + 2), y ^ m :=
      Finset.sum_nonneg fun m _ ↦ pow_nonneg hy_pos.le m
    have hpos : 0 < (2 * (p : ℝ) + 2) * s ^ (2 * p + 1) := by positivity
    have hsq := sq_lt_sq' (by linarith) hS
    have hpow_eq : ((2 * (p : ℝ) + 2) * s ^ (2 * p + 1)) ^ 2 =
        (2 * (p : ℝ) + 2) ^ 2 * y ^ (2 * p + 1) := by
      rw [mul_pow, ← pow_mul, mul_comm (2 * p + 1) 2, pow_mul, hs_sq]
    linarith
  have hT_eval : (targetTReal p).eval x =
      -(1 / (2 * (p : ℝ) + 2)) * ∑ m ∈ Finset.range (2 * p + 2), y ^ m := by
    rw [targetTReal_def, eval_mul, eval_C, ← coe_evalRingHom, map_sum, coe_evalRingHom, neg_mul,
      ← mul_neg]
    congr 1; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ 2 * p + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [show x = -y by dsimp [y]; ring, neg_eq_neg_one_mul y, mul_pow, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel hm_le, pow_add, pow_mul]; norm_num
  have hx_pow : x ^ (2 * p + 1) = -(y ^ (2 * p + 1)) := by
    rw [show x = -y by dsimp [y]; ring, neg_eq_neg_one_mul y, mul_pow, pow_add, pow_mul]; norm_num
  rw [spectralGapPolyReal_def, eval_add, eval_pow, eval_X, eval_pow, hT_eval, hx_pow, neg_mul,
    neg_sq, mul_pow, one_div, inv_pow]
  have hden : 0 < (2 * (p : ℝ) + 2) ^ 2 := by positivity
  have hmul : (2 * (p : ℝ) + 2) ^ 2 *
      (-(y ^ (2 * p + 1)) + ((2 * (p : ℝ) + 2) ^ 2)⁻¹ *
        (∑ m ∈ Finset.range (2 * p + 2), y ^ m) ^ 2) =
      (∑ m ∈ Finset.range (2 * p + 2), y ^ m) ^ 2 -
        (2 * (p : ℝ) + 2) ^ 2 * y ^ (2 * p + 1) := by field_simp [hden.ne']; ring
  nlinarith

private lemma spectralGapPolyReal_eval_unitCircle (p : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    ((spectralGapPolyReal p).map Complex.ofRealHom).eval w =
      w ^ (2 * p + 1) * (1 - (‖(targetT p).eval w‖ ^ 2 : ℝ) : ℂ) := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  have hstar_w : star w = w⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp)
  have hT_map : (targetT p).map (starRingEnd ℂ) = targetT p := by
    rw [targetT_eq_map, Polynomial.map_map]; congr 1; ext r; simp
  have hstar_T : star ((targetT p).eval w) = (targetT p).eval w⁻¹ := by
    rw [← hstar_w, ← eval_map_star, hT_map]
  have hT_sq : w ^ (2 * p + 1) * ((‖(targetT p).eval w‖ ^ 2 : ℝ) : ℂ) =
      -((targetT p).eval w) ^ 2 := by
    have hns : ((‖(targetT p).eval w‖ ^ 2 : ℝ) : ℂ) =
        (targetT p).eval w * star ((targetT p).eval w) := by
      rw [← Complex.normSq_eq_norm_sq, RCLike.star_def, Complex.mul_conj]
    rw [hns, hstar_T, mul_left_comm (w ^ (2 * p + 1)),
      isSignReciprocal_mul_eval_inv (isAntipalindromic_targetT p) hw0]
    ring
  rw [spectralGapPolyReal_def, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_pow, ← targetT_eq_map, eval_add, eval_pow, eval_X, eval_pow, mul_sub, mul_one,
    hT_sq]
  ring

private lemma dvd_four_linear_of_roots {P : ℂ[X]} {a b c d : ℂ}
    (hab : b ≠ a) (hac : c ≠ a) (hbc : c ≠ b) (had : d ≠ a) (hbd : d ≠ b) (hcd : d ≠ c)
    (ha : P.eval a = 0) (hb : P.eval b = 0) (hc : P.eval c = 0) (hd : P.eval d = 0) :
    ((X - C a) * (X - C b)) * ((X - C c) * (X - C d)) ∣ P := by
  obtain ⟨P₁, hP₁⟩ := dvd_iff_isRoot.mpr ha
  have hP₁b : P₁.eval b = 0 := by
    have h := congrArg (eval b) hP₁; rw [hb, eval_mul, eval_sub, eval_X, eval_C] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr hab)
  obtain ⟨P₂, hP₂⟩ := dvd_iff_isRoot.mpr hP₁b
  have hP₂c : P₂.eval c = 0 := by
    have h := congrArg (eval c) (by rw [hP₁, hP₂] : P = (X - C a) * ((X - C b) * P₂))
    rw [hc, eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
      (sub_ne_zero.mpr hac))).resolve_left (sub_ne_zero.mpr hbc)
  obtain ⟨P₃, hP₃⟩ := dvd_iff_isRoot.mpr hP₂c
  have hP₃d : P₃.eval d = 0 := by
    have h := congrArg (eval d)
      (by rw [hP₁, hP₂, hP₃] : P = (X - C a) * ((X - C b) * ((X - C c) * P₃)))
    rw [hd, eval_mul, eval_mul, eval_mul, eval_sub, eval_sub, eval_sub, eval_X, eval_C, eval_C,
      eval_C] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
      (sub_ne_zero.mpr had))).resolve_left (sub_ne_zero.mpr hbd))).resolve_left
      (sub_ne_zero.mpr hcd)
  obtain ⟨P₄, hP₄⟩ := dvd_iff_isRoot.mpr hP₃d
  exact ⟨P₄, by rw [hP₁, hP₂, hP₃, hP₄]; ring⟩

private lemma eval_quad_inv {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0) :
    z ^ 2 * ((z⁻¹ - a) * (z⁻¹ - a⁻¹)) = (z - a) * (z - a⁻¹) := by
  have hz1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have ha1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  calc
    z ^ 2 * ((z⁻¹ - a) * (z⁻¹ - a⁻¹))
        = (z * z⁻¹ - z * a) * (z * z⁻¹ - z * a⁻¹) := by ring
    _ = (1 - z * a) * (1 - z * a⁻¹) := by rw [hz1]
    _ = 1 - z * a - z * a⁻¹ + z ^ 2 * (a * a⁻¹) := by ring
    _ = a * a⁻¹ - z * a - z * a⁻¹ + z ^ 2 * 1 := by rw [ha1]
    _ = (z - a) * (z - a⁻¹) := by ring

private lemma palindromic_real_factorization :
    ∀ m : ℕ, Even m → ∀ P : ℝ[X], P.natDegree = 2 * m → P.IsSignReciprocal (2 * m) 1 →
      0 < P.leadingCoeff → (∀ x : ℝ, P.eval x ≠ 0) →
      (∀ w : ℂ, ‖w‖ = 1 → (P.map Complex.ofRealHom).eval w ≠ 0) →
      ∃ Q : ℂ[X], Q.IsSignReciprocal m 1 ∧ Q.natDegree = m ∧
        P.map Complex.ofRealHom = Q * Q.map (starRingEnd ℂ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm_even P hdeg hsym hlead hreal hcirc
    rcases hm_even with ⟨k, rfl⟩
    rcases k with _ | k
    · have hdeg0 : P.natDegree = 0 := by simpa using hdeg
      have hP_eq : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
      have hc_pos : 0 < P.coeff 0 := by simpa [leadingCoeff, hdeg0] using hlead
      let Q : ℂ[X] := C (Real.sqrt (P.coeff 0) : ℂ)
      refine ⟨Q, isSignReciprocal_of_cofinite_eval_inv (by simp [Q]) ∅
        fun _ _ _ ↦ by simp [Q], by simp [Q], ?_⟩
      have hQ_star : Q.map (starRingEnd ℂ) = Q := by simp [Q]
      rw [hQ_star, hP_eq, map_C, Complex.ofRealHom_eq_coe]
      dsimp [Q]; rw [← map_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hc_pos.le]
    · have hm_sub : ((k + 1) + (k + 1)) - 2 < (k + 1) + (k + 1) := by omega
      have heven_sub : Even (((k + 1) + (k + 1)) - 2) := ⟨k, by omega⟩
      let PC : ℂ[X] := P.map Complex.ofRealHom
      have hPC_deg : PC.natDegree = 2 * ((k + 1) + (k + 1)) := by
        dsimp [PC]; rw [natDegree_map_eq_of_injective Complex.ofReal_injective, hdeg]
      have hPC_deg_pos : 0 < PC.natDegree := by omega
      obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root PC (by
        rw [Polynomial.degree_eq_natDegree (ne_zero_of_natDegree_gt hPC_deg_pos)]
        exact_mod_cast hPC_deg_pos.ne')
      have hα_eval : PC.eval α = 0 := hα_root
      have hα_im : α.im ≠ 0 := fun him ↦ by
        have hα_real : α = (α.re : ℂ) := Complex.ext rfl him
        have hev : (P.map Complex.ofRealHom).eval (α.re : ℂ) = 0 := by
          simpa [PC, ← hα_real] using hα_eval
        rw [eval_map_ofReal] at hev
        exact hreal α.re (Complex.ofReal_eq_zero.mp hev)
      have hα_ne0 : α ≠ 0 := fun h0 ↦ hα_im (by simp [h0])
      have hα_norm : ‖α‖ ≠ 1 := fun h1 ↦ hcirc α h1 hα_eval
      have hstar_ne : star α ≠ α := fun h ↦ by
        have him := congrArg Complex.im h
        simp only [RCLike.star_def, Complex.conj_im] at him; exact hα_im (by linarith)
      have hα_inv_ne : α⁻¹ ≠ α := fun h ↦ by
        have h1 : α ^ 2 = 1 := by rw [sq]; nth_rw 2 [← h]; exact mul_inv_cancel₀ hα_ne0
        have hn := congrArg (‖·‖) h1; rw [norm_pow, norm_one] at hn
        exact hα_norm (by nlinarith [norm_nonneg α])
      have hstar_inv_ne : (star α)⁻¹ ≠ α := fun h ↦ by
        have h1 : α * star α = 1 := by
          nth_rw 1 [← h]; exact inv_mul_cancel₀ (star_ne_zero.mpr hα_ne0)
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
        have hn' : ‖α‖ ^ 2 = 1 := Complex.ofReal_eq_one.mp h1
        exact hα_norm (by nlinarith [norm_nonneg α])
      have hstar_inv_ne_inv : (star α)⁻¹ ≠ α⁻¹ := fun h ↦ hstar_ne (inv_inj.mp h)
      have hstar_ne_inv : star α ≠ α⁻¹ := fun h ↦ hstar_inv_ne (by rw [h, inv_inv])
      have hstar_inv_ne_star : (star α)⁻¹ ≠ star α := fun h ↦ by
        have h1 : (star α) ^ 2 = 1 := by
          rw [sq]; nth_rw 2 [← h]; exact mul_inv_cancel₀ (star_ne_zero.mpr hα_ne0)
        have hn := congrArg (‖·‖) h1; rw [norm_pow, norm_one, norm_star] at hn
        exact hα_norm (by nlinarith [norm_nonneg α])
      have hPC_symm : PC.IsSignReciprocal (2 * ((k + 1) + (k + 1))) 1 := by
        simpa [PC] using hsym.map Complex.ofRealHom
      have hstar_eval : PC.eval (star α) = 0 := by
        have hmap : PC.map (starRingEnd ℂ) = PC := by
          dsimp [PC]; rw [Polynomial.map_map]; congr 1; ext r; simp
        rw [← hmap, eval_map_star, hα_eval, star_zero]
      have hinv_eval : PC.eval α⁻¹ = 0 := by
        have h := isSignReciprocal_mul_eval_inv hPC_symm hα_ne0
        rw [hα_eval, one_mul] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hα_ne0)
      have hstar_inv_eval : PC.eval (star α)⁻¹ = 0 := by
        have hne_s : star α ≠ 0 := star_ne_zero.mpr hα_ne0
        have h := isSignReciprocal_mul_eval_inv hPC_symm hne_s
        rw [hstar_eval, one_mul] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hne_s)
      let F₀ : ℂ[X] := (X - C α) * (X - C α⁻¹)
      have hF₀_star : F₀.map (starRingEnd ℂ) = (X - C (star α)) * (X - C (star α)⁻¹) := by
        dsimp [F₀]; simp [map_inv₀]
      let s : ℂ := α + α⁻¹
      let F : ℝ[X] := X ^ 4 - C (2 * s.re) * X ^ 3 + C (2 + Complex.normSq s) * X ^ 2 -
        C (2 * s.re) * X + 1
      have hF_map : F.map Complex.ofRealHom = F₀ * F₀.map (starRingEnd ℂ) := by
        have hF₀_eq : F₀ = X ^ 2 - C s * X + 1 := by
          dsimp [F₀, s]; rw [map_add]; ring_nf; rw [← C_mul, mul_inv_cancel₀ hα_ne0, C_1]; ring
        have hF₀s_eq : F₀.map (starRingEnd ℂ) = X ^ 2 - C (star s) * X + 1 := by
          rw [hF₀_eq]; simp
        have hs1 : (2 * s.re : ℂ) = s + star s := by
          rw [RCLike.star_def, Complex.add_conj]; push_cast; ring
        have hs2 : (2 + Complex.normSq s : ℂ) = 2 + s * star s := by
          rw [RCLike.star_def, Complex.mul_conj]
        dsimp [F]
        simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, Complex.ofRealHom_eq_coe]
        push_cast; rw [hs1, hs2, hF₀s_eq, hF₀_eq]; simp only [map_add, map_mul, map_ofNat]; ring
      have hdvd_C : F.map Complex.ofRealHom ∣ PC := by
        rw [hF_map, hF₀_star]
        exact dvd_four_linear_of_roots hα_inv_ne hstar_ne hstar_ne_inv hstar_inv_ne
          hstar_inv_ne_inv hstar_inv_ne_star hα_eval hinv_eval hstar_eval hstar_inv_eval
      have hF_deg : F.natDegree = 4 := by dsimp [F]; compute_degree!
      have hF_monic : F.Monic := by dsimp [F]; monicity!
      have hdvd_R : F ∣ P := by
        let P' : ℝ[X] := P / F
        let rem : ℝ[X] := P % F
        have hdiv : F * P' + rem = P := EuclideanDomain.div_add_mod P F
        have hrem0 : rem = 0 := by
          by_contra hrem_ne
          have hrem_deg : rem.natDegree < F.natDegree :=
            natDegree_mod_lt P (by rw [hF_deg]; norm_num)
          have hrem_map_ne : rem.map Complex.ofRealHom ≠ 0 := fun h0 ↦
            hrem_ne (map_injective Complex.ofRealHom Complex.ofReal_injective (by simpa using h0))
          have hrem_dvd : F.map Complex.ofRealHom ∣ rem.map Complex.ofRealHom := by
            have hrem_eq : rem.map Complex.ofRealHom =
                PC - F.map Complex.ofRealHom * P'.map Complex.ofRealHom := by
              have hdivC := congrArg (Polynomial.map Complex.ofRealHom) hdiv
              simp only [Polynomial.map_add, Polynomial.map_mul] at hdivC
              exact eq_sub_of_add_eq' hdivC
            rw [hrem_eq]; exact dvd_sub hdvd_C (dvd_mul_right _ _)
          have hle := natDegree_le_of_dvd hrem_dvd hrem_map_ne
          rw [natDegree_map_eq_of_injective Complex.ofReal_injective,
            natDegree_map_eq_of_injective Complex.ofReal_injective, hF_deg] at hle
          omega
        rw [hrem0, add_zero] at hdiv; exact ⟨P', hdiv.symm⟩
      rcases hdvd_R with ⟨P', hP'⟩
      have hP'_ne : P' ≠ 0 := fun h0 ↦ by
        have hl := hlead; rw [hP', h0, mul_zero, leadingCoeff_zero] at hl; exact lt_irrefl 0 hl
      have hF_ne : F ≠ 0 := hF_monic.ne_zero
      have hP'_deg : P'.natDegree = 2 * (((k + 1) + (k + 1)) - 2) := by
        have hd := hdeg; rw [hP', natDegree_mul hF_ne hP'_ne, hF_deg] at hd; omega
      have hP'_lead : 0 < P'.leadingCoeff := by
        have hl := hlead; rw [hP', leadingCoeff_mul, hF_monic.leadingCoeff, one_mul] at hl; exact hl
      have hP'_real : ∀ x : ℝ, P'.eval x ≠ 0 := fun x hx ↦
        hreal x (by rw [hP', eval_mul, hx, mul_zero])
      have hP'_circ : ∀ w : ℂ, ‖w‖ = 1 → (P'.map Complex.ofRealHom).eval w ≠ 0 := fun w hw1 hw0 ↦
        hcirc w hw1 (by rw [hP', Polynomial.map_mul, eval_mul, hw0, mul_zero])
      have hF_symm : F.IsSignReciprocal 4 1 := by
        refine isSignReciprocal_of_cofinite_eval_inv hF_deg.le ∅ fun w _ hw0 ↦ ?_
        have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0
        have h1 : (w : ℂ) ^ 2 * F₀.eval (w : ℂ)⁻¹ = F₀.eval (w : ℂ) := by
          dsimp [F₀]; simp only [eval_mul, eval_sub, eval_X, eval_C]; exact eval_quad_inv hα_ne0 hwC
        have h2 : (w : ℂ) ^ 2 * (F₀.map (starRingEnd ℂ)).eval (w : ℂ)⁻¹ =
            (F₀.map (starRingEnd ℂ)).eval (w : ℂ) := by
          rw [hF₀_star]; simp only [eval_mul, eval_sub, eval_X, eval_C]
          exact eval_quad_inv (star_ne_zero.mpr hα_ne0) hwC
        have hev₁ : (F₀ * F₀.map (starRingEnd ℂ)).eval (w : ℂ)⁻¹ =
            F₀.eval (w : ℂ)⁻¹ * (F₀.map (starRingEnd ℂ)).eval (w : ℂ)⁻¹ := eval_mul
        have hev₂ : (F₀ * F₀.map (starRingEnd ℂ)).eval (w : ℂ) =
            F₀.eval (w : ℂ) * (F₀.map (starRingEnd ℂ)).eval (w : ℂ) := eval_mul
        have hF_C_inv : (w : ℂ) ^ 4 * (F.map Complex.ofRealHom).eval (w : ℂ)⁻¹ =
            (F.map Complex.ofRealHom).eval (w : ℂ) := by
          rw [hF_map, hev₁, hev₂]
          calc
            (w : ℂ) ^ 4 * (F₀.eval (w : ℂ)⁻¹ * (F₀.map (starRingEnd ℂ)).eval (w : ℂ)⁻¹)
                = ((w : ℂ) ^ 2 * F₀.eval (w : ℂ)⁻¹) *
                    ((w : ℂ) ^ 2 * (F₀.map (starRingEnd ℂ)).eval (w : ℂ)⁻¹) := by ring
            _ = F₀.eval (w : ℂ) * (F₀.map (starRingEnd ℂ)).eval (w : ℂ) := by rw [h1, h2]
        rw [← Complex.ofReal_inv, eval_map_ofReal, eval_map_ofReal] at hF_C_inv
        simpa using Complex.ofReal_inj.mp (by simpa using hF_C_inv)
      have hP'_symm : P'.IsSignReciprocal (2 * (((k + 1) + (k + 1)) - 2)) 1 := by
        refine isSignReciprocal_of_cofinite_eval_inv hP'_deg.le F.roots.toFinset
          fun w hw_mem hw0 ↦ ?_
        have hwF : F.eval w ≠ 0 := by simpa [Multiset.mem_toFinset, mem_roots', hF_ne] using hw_mem
        have hexp : 2 * ((k + 1) + (k + 1)) = 4 + 2 * (((k + 1) + (k + 1)) - 2) := by omega
        have hF_inv := isSignReciprocal_mul_eval_inv hF_symm hw0
        have hP_inv := isSignReciprocal_mul_eval_inv hsym hw0
        rw [one_mul] at hF_inv hP_inv
        have hmul_eq : F.eval w * (w ^ (2 * (((k + 1) + (k + 1)) - 2)) * P'.eval w⁻¹) =
            F.eval w * (1 * P'.eval w) := by
          calc
            F.eval w * (w ^ (2 * (((k + 1) + (k + 1)) - 2)) * P'.eval w⁻¹)
                = (w ^ 4 * F.eval w⁻¹) * (w ^ (2 * (((k + 1) + (k + 1)) - 2)) * P'.eval w⁻¹) := by
                    rw [hF_inv]
            _ = w ^ (2 * ((k + 1) + (k + 1))) * (F * P').eval w⁻¹ := by
                  rw [eval_mul, hexp, pow_add]; ring
            _ = w ^ (2 * ((k + 1) + (k + 1))) * P.eval w⁻¹ := by rw [← hP']
            _ = P.eval w := hP_inv
            _ = F.eval w * (1 * P'.eval w) := by rw [one_mul, hP', eval_mul]
        exact mul_left_cancel₀ hwF hmul_eq
      obtain ⟨Q', hQ'_symm, hQ'_deg, hQ'_fac⟩ :=
        ih (((k + 1) + (k + 1)) - 2) hm_sub heven_sub P' hP'_deg hP'_symm hP'_lead hP'_real hP'_circ
      have hF₀_monic : F₀.Monic := (monic_X_sub_C α).mul (monic_X_sub_C α⁻¹)
      have hF₀_deg : F₀.natDegree = 2 := by dsimp [F₀]; compute_degree!
      have hF₀_symm : F₀.IsSignReciprocal 2 1 := by
        refine isSignReciprocal_of_cofinite_eval_inv hF₀_deg.le ∅ fun w _ hw0 ↦ ?_
        dsimp [F₀]; simp only [eval_mul, eval_sub, eval_X, eval_C, one_mul]
        exact eval_quad_inv hα_ne0 hw0
      have hQ'_ne : Q' ≠ 0 := fun h0 ↦ hP'_ne (map_injective Complex.ofRealHom
        Complex.ofReal_injective (by rw [Polynomial.map_zero, hQ'_fac, h0, zero_mul]))
      have hmap_mul : (F₀ * Q').map (starRingEnd ℂ) =
          F₀.map (starRingEnd ℂ) * Q'.map (starRingEnd ℂ) := Polynomial.map_mul (starRingEnd ℂ)
      refine ⟨F₀ * Q', ?_, ?_, ?_⟩
      · have hsymQ := hF₀_symm.mul hQ'_symm
        rw [one_mul] at hsymQ
        rwa [show 2 + (((k + 1) + (k + 1)) - 2) = (k + 1) + (k + 1) by omega] at hsymQ
      · rw [natDegree_mul hF₀_monic.ne_zero hQ'_ne, hF₀_deg, hQ'_deg]; omega
      · rw [hP', Polynomial.map_mul, hF_map, hQ'_fac, hmap_mul]; ring

/-- Every forced node polynomial `targetT p` admits a degree-$(2p + 1)$ palindromic partner $R$
forming an `IsClassLPair (2 * p + 1) R (targetT p)`. -/
theorem exists_isClassLPair_targetT (p : ℕ) :
    ∃ R : ℂ[X], IsClassLPair (2 * p + 1) R (targetT p) := by
  obtain ⟨P, hfac, hP_deg, hP_lead, hP_symm, hP_neg1⟩ := spectralGapPolyReal_factor p
  have hP_real : ∀ x : ℝ, P.eval x ≠ 0 := fun x ↦ by
    by_cases hneg1 : x = -1
    · rw [hneg1, hP_neg1]; positivity
    · have hS_pos : 0 < (spectralGapPolyReal p).eval x := by
        rcases lt_or_ge x 0 with hx_neg | hx_nonneg
        · exact spectralGapPolyReal_pos_of_neg hx_neg hneg1
        · rcases eq_or_lt_of_le hx_nonneg with rfl | hx_pos
          · rw [spectralGapPolyReal_def, eval_add, eval_pow, eval_X, eval_pow,
              show (0 : ℝ) ^ (2 * p + 1) = 0 by simp, zero_add]
            have hT0 : (targetTReal p).eval 0 ≠ 0 := by
              rw [targetTReal_def, eval_mul, eval_C, ← coe_evalRingHom, map_sum, coe_evalRingHom]
              have hsum0 : (∑ m ∈ Finset.range (2 * p + 2),
                  (C ((-1 : ℝ) ^ (2 * p + 1 - m)) * X ^ m).eval 0) = (-1 : ℝ) ^ (2 * p + 1) := by
                rw [Finset.sum_eq_single 0]
                · simp only [eval_C, pow_zero, mul_one, tsub_zero]
                · intro m _ hm0
                  simp only [eval_mul, eval_C, eval_pow, eval_X, zero_pow hm0, mul_zero]
                · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
              rw [hsum0]
              exact mul_ne_zero (by positivity) (pow_ne_zero _ (by norm_num))
            exact sq_pos_of_ne_zero hT0
          · rw [spectralGapPolyReal_def, eval_add, eval_pow, eval_X, eval_pow]
            linarith [pow_pos hx_pos (2 * p + 1), sq_nonneg ((targetTReal p).eval x)]
      intro hP0
      have hS0 : (spectralGapPolyReal p).eval x = 0 := by rw [hfac, eval_mul, hP0, mul_zero]
      linarith
  have hP_circ : ∀ w : ℂ, ‖w‖ = 1 → (P.map Complex.ofRealHom).eval w ≠ 0 := fun w hw hwP0 ↦ by
    by_cases hneg1 : w = -1
    · rw [hneg1, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, eval_map_ofReal, hP_neg1] at hwP0
      have hpos : (0 : ℝ) < (2 * (p : ℝ) + 1) * (2 * (p : ℝ) + 3) / 12 := by positivity
      exact hpos.ne' (Complex.ofReal_eq_zero.mp hwP0)
    · have hS0 : ((spectralGapPolyReal p).map Complex.ofRealHom).eval w = 0 := by
        rw [hfac, Polynomial.map_mul, eval_mul, hwP0, mul_zero]
      rw [spectralGapPolyReal_eval_unitCircle p hw] at hS0
      have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
      have hnorm_lt : ‖(targetT p).eval w‖ < 1 := norm_eval_targetT_lt_one p hw hneg1
      have hdiff0 : (1 - (‖(targetT p).eval w‖ ^ 2 : ℝ) : ℂ) = 0 :=
        (mul_eq_zero.mp hS0).resolve_left (pow_ne_zero _ hw0)
      have hdiff_r := congrArg Complex.re hdiff0
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hdiff_r
      nlinarith [norm_nonneg ((targetT p).eval w)]
  have hdeg_m : P.natDegree = 2 * (2 * p) := by rw [hP_deg]; ring
  have hsym_m : P.IsSignReciprocal (2 * (2 * p)) 1 := by
    rw [show 2 * (2 * p) = 4 * p by ring]; exact hP_symm
  obtain ⟨Q, hQ_symm, _, hQ_fac⟩ :=
    palindromic_real_factorization (2 * p) ⟨p, by ring⟩ P hdeg_m hsym_m hP_lead hP_real hP_circ
  let R : ℂ[X] := (X + 1) * Q
  have hR_pal : R.IsSignReciprocal (2 * p + 1) 1 := by
    have hX1 : ((X + 1 : ℂ[X])).IsSignReciprocal 1 1 := by
      simpa using isSignReciprocal_X_add_one_pow (R := ℂ) 1
    have h := hX1.mul hQ_symm
    rw [one_mul] at h
    rwa [show 1 + 2 * p = 2 * p + 1 by ring] at h
  refine ⟨R, ⟨hR_pal, isAntipalindromic_targetT p, fun w hw ↦ ?_⟩⟩
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  have hstar_w : star w = w⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp)
  have hR_star_pal : (R.map (starRingEnd ℂ)).IsSignReciprocal (2 * p + 1) 1 := by
    simpa using hR_pal.map (starRingEnd ℂ)
  have hstar_R : star (R.eval w) = (R.map (starRingEnd ℂ)).eval w⁻¹ := by
    rw [← hstar_w, eval_map_star]
  have hR_sq : w ^ (2 * p + 1) * ((‖R.eval w‖ ^ 2 : ℝ) : ℂ) =
      (R * R.map (starRingEnd ℂ)).eval w := by
    have hns : ((‖R.eval w‖ ^ 2 : ℝ) : ℂ) = R.eval w * star (R.eval w) := by
      rw [← Complex.normSq_eq_norm_sq, RCLike.star_def, Complex.mul_conj]
    rw [hns, hstar_R, mul_left_comm (w ^ (2 * p + 1)),
      isSignReciprocal_mul_eval_inv hR_star_pal hw0, one_mul, ← eval_mul]
  have hRR_eq : R * R.map (starRingEnd ℂ) = (spectralGapPolyReal p).map Complex.ofRealHom := by
    dsimp [R]
    have hX1 : ((X + 1 : ℂ[X]).map (starRingEnd ℂ)) = X + 1 := by simp
    rw [Polynomial.map_mul, hX1, hfac, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_one, hQ_fac]; ring
  rw [hRR_eq, spectralGapPolyReal_eval_unitCircle p hw] at hR_sq
  have hcancel := congrArg Complex.re (mul_left_cancel₀ (pow_ne_zero _ hw0) hR_sq)
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.one_re] at hcancel
  linarith

end FejerRieszFactorization

end Papers.arxiv_2606_29687
