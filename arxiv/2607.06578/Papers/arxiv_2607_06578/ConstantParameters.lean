module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Durán, Mario Pérez, Juan L.
   Varona, "Zeros of GKP sequences of polynomials", arXiv:2607.06578 (v1),
   https://arxiv.org/abs/2607.06578. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2607_06578.Defs
public import Papers.arxiv_2607_06578.ZerosAndInterlacing
public import Papers.arxiv_2607_06578.LogConcaveAsymptotics
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Binomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
/-!
# Constant-Parameter GKP Polynomials and Zero Asymptotics
Formalizes Section 5 and Theorem 1.2 (`\label{thchi}`) of Durán, Pérez, and Varona on the
constant-parameter GKP polynomial sequence `s_n^{v, u}(x)` and its shifted counterpart
`f_n^{v, u}(x) = s_n^{v, u}(2x + 1)`. Generating function and PDE results from Section 5 are in
`Papers.«arxiv-2607.06578».GeneratingFunction`.
## Main declarations
* `Papers.«arxiv-2607.06578».shiftedGkpSeq`, `Papers.«arxiv-2607.06578».shiftedGkpSeq_succ`,
  `Papers.«arxiv-2607.06578».coeff_shiftedGkpSeq_succ`,
  `Papers.«arxiv-2607.06578».coeff_shiftedGkpSeq_succ_zero`: shifted polynomial sequence
  `f_n^{v, u}(x) = s_n^{v, u}(2x + 1)` and its differential and coefficient recurrences.
* `Papers.«arxiv-2607.06578».nat_pow_eq_sum_stirlingSecond`,
  `Papers.«arxiv-2607.06578».factorial_mul_stirlingSecond_le_pow`,
  `Papers.«arxiv-2607.06578».pow_mul_sub_le_factorial_mul_stirlingSecond`: Stirling identity
  and two-sided bounds (`\cite[p.~303]{Mez}`).
* `Papers.«arxiv-2607.06578».coeff_shiftedGkpSeq_eq_sum_stirlingSecond`,
  `Papers.«arxiv-2607.06578».coeff_shiftedGkpSeq_signed_pos`,
  `Papers.«arxiv-2607.06578».coeff_shiftedGkpSeq_ratio_bounds`,
  `Papers.«arxiv-2607.06578».tendsto_coeff_shiftedGkpSeq_div`: explicit Stirling representation
  and Lemma 5.1 (`\label{l5.8}`, `\eqref{cotsv}`).
* `Papers.«arxiv-2607.06578».shiftedGkpSeq_reflection`,
  `Papers.«arxiv-2607.06578».eval_shiftedGkpSeq_reflection`: reflection symmetry `\eqref{cosxb}`.
* `Papers.«arxiv-2607.06578».shiftedGkpSeq_allRealSimpleZeros_Ioo`,
  `Papers.«arxiv-2607.06578».tendsto_rightmostZero_shiftedGkpSeq`,
  `Papers.«arxiv-2607.06578».tendsto_leftmostZero_shiftedGkpSeq`: Theorem 1.2 (`\label{thchi}`,
  `\eqref{rmzi}`, `\eqref{lmzi}`).
## Source correspondence
* `GKP-pol-para-arxiv.tex`: Theorem 1.2 (`\label{thchi}`,
  lines 188–203) and Section 5 (`\label{sec5}`, lines 869–984, including Lemma 5.1 `\label{l5.8}`
  and `\eqref{cosxb}`).
-/
@[expose] public section
noncomputable section
open Polynomial Finset Filter Topology
namespace Papers.arxiv_2607_06578
section ShiftedConstantGKP

/-- The shifted constant-parameter GKP polynomial sequence `f_n^{v, u}(x) = s_n^{v, u}(2x + 1)`. -/
def shiftedGkpSeq (v u : ℝ) (n : ℕ) : ℝ[X] :=
  (gkpSeq (fun _ ↦ v) (fun _ ↦ u) n).comp (C 2 * X + 1)
/-- Definitional unfolding of `shiftedGkpSeq`. -/
theorem shiftedGkpSeq_def (v u : ℝ) (n : ℕ) :
    shiftedGkpSeq v u n = (gkpSeq (fun _ ↦ v) (fun _ ↦ u) n).comp (C 2 * X + 1) := rfl
/-- Base value `shiftedGkpSeq v u 0 = 1`. -/
@[simp] theorem shiftedGkpSeq_zero (v u : ℝ) :
    shiftedGkpSeq v u 0 = 1 := by simp [shiftedGkpSeq_def]
/-- Pointwise evaluation `(shiftedGkpSeq v u n).eval x = (gkpSeq (fun _ ↦ v) (fun _ ↦ u) n).eval
(2 * x + 1)`. -/
theorem eval_shiftedGkpSeq (v u : ℝ) (n : ℕ) (x : ℝ) :
    (shiftedGkpSeq v u n).eval x = (gkpSeq (fun _ ↦ v) (fun _ ↦ u) n).eval (2 * x + 1) := by
  simp [shiftedGkpSeq_def, eval_comp]
/-- Differential recurrence for `shiftedGkpSeq`:
`f_{n+1}^{v, u}(x) = -2 x (1 + x) (f_n^{v, u})'(x) + (u + v + 2 u x) f_n^{v, u}(x)`. -/
theorem shiftedGkpSeq_succ (v u : ℝ) (n : ℕ) :
    shiftedGkpSeq v u (n + 1) =
      -2 * X * (1 + X) * (shiftedGkpSeq v u n).derivative +
        (C (u + v) + C (2 * u) * X) * shiftedGkpSeq v u n := by
  rw [shiftedGkpSeq_def, gkpSeq_succ, add_comp, mul_comp, mul_comp, sub_comp, one_comp,
    pow_comp, add_comp, C_comp, mul_comp, C_comp, X_comp]
  have hder : (shiftedGkpSeq v u n).derivative =
      (gkpSeq (fun _ ↦ v) (fun _ ↦ u) n).derivative.comp (C 2 * X + 1) * C 2 := by
    rw [shiftedGkpSeq_def, derivative_comp]
    simp only [derivative_add, derivative_C_mul, derivative_X, mul_one, derivative_one, add_zero]
    ring
  rw [hder, ← shiftedGkpSeq_def]; simp only [map_add, map_mul, map_ofNat]; ring

/-- `shiftedGkpSeq v u` coincides with `gkpPoly (-2) (-2) 0 (fun _ ↦ u + v) (fun _ ↦ 2 * u)`. -/
theorem shiftedGkpSeq_eq_gkpPoly (v u : ℝ) (n : ℕ) :
    shiftedGkpSeq v u n = gkpPoly (-2) (-2) 0 (fun _ ↦ u + v) (fun _ ↦ 2 * u) n := by
  induction n with | zero => simp | succ n ih =>
    rw [shiftedGkpSeq_succ, gkpPoly_succ, ih]; simp only [map_neg, map_ofNat, map_zero]; ring

/-- Coefficient recurrence for `shiftedGkpSeq` (`j ≥ 1` index shifted to `j + 1`):
`a_{n+1, j+1}^{v, u} = (u + v - 2(j + 1)) a_{n, j+1}^{v, u} + 2(u - j) a_{n, j}^{v, u}`. -/
theorem coeff_shiftedGkpSeq_succ (v u : ℝ) (n j : ℕ) :
    (shiftedGkpSeq v u (n + 1)).coeff (j + 1) =
      (u + v - 2 * ((j : ℝ) + 1)) * (shiftedGkpSeq v u n).coeff (j + 1) +
        2 * (u - (j : ℝ)) * (shiftedGkpSeq v u n).coeff j := by
  rw [shiftedGkpSeq_eq_gkpPoly, shiftedGkpSeq_eq_gkpPoly, coeff_gkpPoly_succ]; ring

/-- Constant-term recurrence for `shiftedGkpSeq`: `a_{n+1, 0}^{v, u} = (u + v) a_{n, 0}^{v, u}`. -/
theorem coeff_shiftedGkpSeq_succ_zero (v u : ℝ) (n : ℕ) :
    (shiftedGkpSeq v u (n + 1)).coeff 0 = (u + v) * (shiftedGkpSeq v u n).coeff 0 := by
  rw [shiftedGkpSeq_eq_gkpPoly, shiftedGkpSeq_eq_gkpPoly, coeff_gkpPoly_succ_zero]; ring

/-- Degree bound `(shiftedGkpSeq v u n).natDegree ≤ n`. -/
theorem natDegree_shiftedGkpSeq_le (v u : ℝ) (n : ℕ) : (shiftedGkpSeq v u n).natDegree ≤ n := by
  rw [shiftedGkpSeq_eq_gkpPoly]
  exact natDegree_gkpPoly_le (-2) (-2) 0 (fun _ ↦ u + v) (fun _ ↦ 2 * u) n

/-- Under `|v| + u < 0`, `(shiftedGkpSeq v u n).natDegree = n`. -/
theorem natDegree_shiftedGkpSeq_of_abs_add_lt {v u : ℝ} (h : |v| + u < 0) (n : ℕ) :
    (shiftedGkpSeq v u n).natDegree = n := by
  rw [shiftedGkpSeq_def, natDegree_comp, natDegree_gkpSeq_of_abs_add_lt (fun _ _ ↦ h) n,
    natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X 2 (by norm_num), mul_one]
  rw [natDegree_one, natDegree_C_mul_X 2 (by norm_num)]; exact zero_lt_one

/-- Under `|v| + u < 0`, `shiftedGkpSeq v u n ≠ 0`. -/
theorem shiftedGkpSeq_ne_zero_of_abs_add_lt {v u : ℝ} (h : |v| + u < 0) (n : ℕ) :
    shiftedGkpSeq v u n ≠ 0 := by
  intro hz; rcases n with _ | m; · simp at hz
  · have hd := natDegree_shiftedGkpSeq_of_abs_add_lt h (m + 1); rw [hz, natDegree_zero] at hd; omega

end ShiftedConstantGKP

section StirlingBounds

/-- Expansion of `x ^ l` in terms of falling factorials and Stirling numbers of the second kind:
`x ^ l = ∑_{k=0}^x \binom{x}{k} k! S(l, k)`. -/
theorem nat_pow_eq_sum_stirlingSecond (x l : ℕ) :
    x ^ l = ∑ k ∈ range (x + 1), x.choose k * (k.factorial * Nat.stirlingSecond l k) := by
  induction l with
  | zero => rw [pow_zero, sum_range_succ']; simp [Nat.stirlingSecond_zero_succ]
  | succ l ih =>
    rw [pow_succ', ih, Finset.mul_sum]; have hsplit : ∀ k ∈ range (x + 1),
        x * (x.choose k * (k.factorial * Nat.stirlingSecond l k)) =
          x.choose k * (k.factorial * (k * Nat.stirlingSecond l k)) +
            x.choose (k + 1) * ((k + 1).factorial * Nat.stirlingSecond l k) := fun k hk ↦ by
      have hkx : k ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc _ = ((k + (x - k)) * x.choose k) * (k.factorial * Nat.stirlingSecond l k) := by
              rw [Nat.add_sub_of_le hkx]; ring
        _ = x.choose k * (k.factorial * (k * Nat.stirlingSecond l k)) +
              (x.choose k * (x - k)) * (k.factorial * Nat.stirlingSecond l k) := by ring
        _ = _ := by rw [← Nat.choose_succ_right_eq x k, Nat.factorial_succ]; ring
    have hshift :
        ∑ k ∈ range (x + 1), x.choose (k + 1) * ((k + 1).factorial * Nat.stirlingSecond l k) =
          ∑ k ∈ range (x + 1), x.choose k * (k.factorial *
            (if k = 0 then 0 else Nat.stirlingSecond l (k - 1))) := by
      rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self x), zero_mul,
        add_zero, sum_range_succ']; simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rcases k with _ | k
    · simp [Nat.stirlingSecond_succ_zero]
    · simp [Nat.stirlingSecond_succ_succ]; ring

/-- Upper Stirling bound (`\cite[p.~303]{Mez}`): `j! S(l, j) ≤ j ^ l` for `l, j : ℕ`. -/
theorem factorial_mul_stirlingSecond_le_pow (l j : ℕ) :
    (j.factorial : ℝ) * (Nat.stirlingSecond l j : ℝ) ≤ (j : ℝ) ^ l := by
  exact_mod_cast (by
    rw [nat_pow_eq_sum_stirlingSecond]; simpa only [Nat.choose_self, one_mul] using
      Finset.single_le_sum (f := fun k ↦ j.choose k * (k.factorial * Nat.stirlingSecond l k))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self j))
    : j.factorial * Nat.stirlingSecond l j ≤ j ^ l)

/-- Lower Stirling bound (`\cite[p.~303]{Mez}`):
`j ^ l (1 - j ((j - 1) / j) ^ l) ≤ j! S(l, j)` for `l : ℕ` and `j ≥ 1`. -/
theorem pow_mul_sub_le_factorial_mul_stirlingSecond (l : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (j : ℝ) ^ l * (1 - (j : ℝ) * (((j : ℝ) - 1) / (j : ℝ)) ^ l) ≤
      (j.factorial : ℝ) * (Nat.stirlingSecond l j : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hnat : (m + 1) ^ l ≤ (m + 1) * m ^ l + (m + 1).factorial * Nat.stirlingSecond l (m + 1) := by
    rw [nat_pow_eq_sum_stirlingSecond (m + 1) l, sum_range_succ, Nat.choose_self, one_mul]
    refine Nat.add_le_add_right ?_ _; rw [nat_pow_eq_sum_stirlingSecond m l, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hle : (m + 1).choose k ≤ (m + 1) * m.choose k := by
      rcases k with _ | k; · simp
      · by_cases hkm1 : k + 1 = m; · subst hkm1; simp [Nat.choose_succ_self_right]
        · have hstep : m.choose k ≤ m * m.choose (k + 1) := by
            have hc := Nat.choose_succ_right_eq m k; have hmul_le : k + 1 ≤ (m - k) * m := by
              simpa using Nat.mul_le_mul (by omega : 1 ≤ m - k) hkm
            have h1 : m.choose k * (k + 1) ≤ (m * m.choose (k + 1)) * (k + 1) :=
              (Nat.mul_le_mul_left _ hmul_le).trans_eq
                (by rw [mul_comm (m - k) m, mul_left_comm (m.choose k) m (m - k), ← hc]; ring)
            exact Nat.le_of_mul_le_mul_right h1 (by omega)
          calc (m + 1).choose (k + 1) = m.choose k + m.choose (k + 1) := Nat.choose_succ_succ m k
            _ ≤ m * m.choose (k + 1) + m.choose (k + 1) := Nat.add_le_add_right hstep _
            _ = (m + 1) * m.choose (k + 1) := by ring
    exact (Nat.mul_le_mul_right _ hle).trans_eq (by ring)
  have hreal : ((m + 1 : ℕ) : ℝ) ^ l ≤ ((m + 1 : ℕ) : ℝ) * (m : ℝ) ^ l +
      ((m + 1).factorial : ℝ) * (Nat.stirlingSecond l (m + 1) : ℝ) := by exact_mod_cast hnat
  push_cast at hreal ⊢; have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hid : ((m : ℝ) + 1) * (m : ℝ) ^ l =
      ((m : ℝ) + 1) ^ l * (((m : ℝ) + 1) * (((m : ℝ) + 1 - 1) / ((m : ℝ) + 1)) ^ l) := by
    rw [div_pow]; field_simp [hm_ne]; ring
  linarith

end StirlingBounds

section ExplicitStirlingAndLemma51

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma choose_neg_sub_one_succ (u : ℝ) (j : ℕ) :
    ((j : ℝ) + 1) * Ring.choose (-u + ((j + 1 : ℕ) : ℝ) - 1) (j + 1) =
      (-u + (j : ℝ)) * Ring.choose (-u + (j : ℝ) - 1) j := by
  have h := Ring.choose_add_smul_choose (-u + (j : ℝ) - 1) j 1
  simp only [Nat.choose_one_right, Nat.cast_one, nsmul_eq_mul, Ring.choose_one_right] at h
  rw [show -u + (j : ℝ) - 1 + 1 = -u + ((j + 1 : ℕ) : ℝ) - 1 by push_cast; ring] at h
  push_cast at h ⊢; linarith

private def stirlTerm (v u : ℝ) (n j l : ℕ) : ℝ :=
  2 ^ l * (-u - v) ^ (n - l) * (n.choose l : ℝ) * (j.factorial : ℝ) * (Nat.stirlingSecond l j : ℝ)

/-- Explicit Stirling representation of the coefficients of `f_n^{v, u}(x)` (`\eqref{coxv}`):
`a_{n, j}^{v, u} = (-1)^n \binom{-u + j - 1}{j} \sum_{l=0}^n 2^l (-u - v)^{n - l} \binom{n}{l}
j! S(l, j)`. -/
theorem coeff_shiftedGkpSeq_eq_sum_stirlingSecond (v u : ℝ) (n j : ℕ) :
    (shiftedGkpSeq v u n).coeff j =
      (-1 : ℝ) ^ n * Ring.choose (-u + (j : ℝ) - 1) j *
        ∑ l ∈ range (n + 1),
          2 ^ l * (-u - v) ^ (n - l) * (n.choose l : ℝ) *
            (j.factorial : ℝ) * (Nat.stirlingSecond l j : ℝ) := by
  change (shiftedGkpSeq v u n).coeff j =
    (-1 : ℝ) ^ n * Ring.choose (-u + (j : ℝ) - 1) j * ∑ l ∈ range (n + 1), stirlTerm v u n j l
  induction n generalizing j with
  | zero =>
    rcases j with _ | j
    · simp [stirlTerm, Nat.stirlingSecond_zero]
    · simp [stirlTerm, Nat.stirlingSecond_zero_succ, coeff_one]
  | succ n ih =>
    rcases j with _ | j
    · rw [coeff_shiftedGkpSeq_succ_zero, ih 0]
      have hsum : ∀ m, ∑ l ∈ range (m + 1), stirlTerm v u m 0 l = (-u - v) ^ m := fun m ↦ by
        rw [sum_range_succ']
        simp [stirlTerm, Nat.stirlingSecond_zero, Nat.stirlingSecond_succ_zero]
      rw [hsum n, hsum (n + 1)]
      simp only [Nat.cast_zero, Ring.choose_zero_right, mul_one, pow_succ']; ring
    · rw [coeff_shiftedGkpSeq_succ, ih (j + 1), ih j]
      have hF : -(u - (j : ℝ)) * Ring.choose (-u + (j : ℝ) - 1) j =
          ((j : ℝ) + 1) * Ring.choose (-u + ((j : ℝ) + 1) - 1) (j + 1) := by
        calc -(u - (j : ℝ)) * Ring.choose (-u + (j : ℝ) - 1) j =
              (-u + (j : ℝ)) * Ring.choose (-u + (j : ℝ) - 1) j := by ring
          _ = ((j : ℝ) + 1) * Ring.choose (-u + ((j + 1 : ℕ) : ℝ) - 1) (j + 1) :=
              (choose_neg_sub_one_succ u j).symm
          _ = _ := by push_cast; rfl
      have hS_rec : ∑ l ∈ range (n + 2), stirlTerm v u (n + 1) (j + 1) l =
          (-u - v + 2 * ((j : ℝ) + 1)) * (∑ l ∈ range (n + 1), stirlTerm v u n (j + 1) l) +
            2 * ((j : ℝ) + 1) * (∑ l ∈ range (n + 1), stirlTerm v u n j l) := by
        rw [sum_range_succ']
        simp only [stirlTerm, Nat.stirlingSecond_zero_succ, Nat.cast_zero, mul_zero, add_zero]
        have hterm : ∀ l ∈ range (n + 1),
            2 ^ (l + 1) * (-u - v) ^ (n + 1 - (l + 1)) * ((n + 1).choose (l + 1) : ℝ) *
              ((j + 1).factorial : ℝ) * (Nat.stirlingSecond (l + 1) (j + 1) : ℝ) =
            2 ^ (l + 1) * (-u - v) ^ (n - l) * (n.choose (l + 1) : ℝ) *
              ((j + 1).factorial : ℝ) * (Nat.stirlingSecond (l + 1) (j + 1) : ℝ) +
            2 * ((j : ℝ) + 1) * stirlTerm v u n (j + 1) l +
            2 * ((j : ℝ) + 1) * stirlTerm v u n j l := fun l _ ↦ by
          dsimp only [stirlTerm]
          rw [Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.stirlingSecond_succ_succ,
            Nat.factorial_succ]; push_cast; ring
        have hpart1 :
            (∑ l ∈ range (n + 1), 2 ^ (l + 1) * (-u - v) ^ (n - l) * (n.choose (l + 1) : ℝ) *
              ((j + 1).factorial : ℝ) * (Nat.stirlingSecond (l + 1) (j + 1) : ℝ)) =
            (-u - v) * ∑ l ∈ range (n + 1), stirlTerm v u n (j + 1) l := by
          rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero,
            mul_zero, zero_mul, zero_mul, add_zero, Finset.mul_sum, sum_range_succ']
          simp only [stirlTerm, Nat.stirlingSecond_zero_succ, Nat.cast_zero, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun l hl ↦ ?_; have hln : l + 1 ≤ n := Finset.mem_range.mp hl
          rw [show (-u - v) ^ (n - l) = (-u - v) * (-u - v) ^ (n - (l + 1)) by
            rw [← pow_succ', show n - (l + 1) + 1 = n - l by omega]]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hpart1]
        dsimp only [stirlTerm]; ring
      rw [hS_rec, pow_succ', ← sub_eq_zero]; push_cast
      have hsub_id : ∀ S₁ S₀ : ℝ,
          ((u + v - 2 * ((j : ℝ) + 1)) *
              ((-1) ^ n * Ring.choose (-u + ((j : ℝ) + 1) - 1) (j + 1) * S₁) +
            2 * (u - (j : ℝ)) * ((-1) ^ n * Ring.choose (-u + (j : ℝ) - 1) j * S₀)) -
          -1 * (-1) ^ n * Ring.choose (-u + ((j : ℝ) + 1) - 1) (j + 1) *
            ((-u - v + 2 * ((j : ℝ) + 1)) * S₁ + 2 * ((j : ℝ) + 1) * S₀) =
          (-1) ^ n * 2 * S₀ * ((u - (j : ℝ)) * Ring.choose (-u + (j : ℝ) - 1) j +
            ((j : ℝ) + 1) * Ring.choose (-u + ((j : ℝ) + 1) - 1) (j + 1)) := fun _ _ ↦ by ring
      have hF' : (u - (j : ℝ)) * Ring.choose (-u + (j : ℝ) - 1) j +
          ((j : ℝ) + 1) * Ring.choose (-u + ((j : ℝ) + 1) - 1) (j + 1) = 0 := by linarith [hF]
      rw [hsub_id, hF', mul_zero]

/-- Positivity of `Ring.choose (-u + j - 1) j` whenever `u < 0`. -/
lemma ringChoose_neg_sub_one_pos {u : ℝ} (hu : u < 0) (j : ℕ) :
    0 < Ring.choose (-u + (j : ℝ) - 1) j := by
  induction j with | zero => simp | succ j ih =>
    have hc := choose_neg_sub_one_succ u j; have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hnum_pos : 0 < (-u + (j : ℝ)) * Ring.choose (-u + (j : ℝ) - 1) j :=
      mul_pos (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith) ih
    nlinarith

/-- **Lemma 5.1** (`\label{l5.8}`, positivity): if `u < 0` and `v + u < 0`, then
`(-1)^n a_{n, j}^{v, u} > 0` for all `0 ≤ j ≤ n`. -/
theorem coeff_shiftedGkpSeq_signed_pos {v u : ℝ} (hu : u < 0) (hvu : v + u < 0)
    {n j : ℕ} (hj : j ≤ n) : 0 < (-1 : ℝ) ^ n * (shiftedGkpSeq v u n).coeff j := by
  rw [coeff_shiftedGkpSeq_eq_sum_stirlingSecond, ← mul_assoc, ← mul_assoc,
    neg_one_pow_mul_self, one_mul]
  refine mul_pos (ringChoose_neg_sub_one_pos hu j) ?_; have huv : 0 < -u - v := by linarith
  refine Finset.sum_pos' (fun _ _ ↦ by positivity)
    ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩
  have hch : (0 : ℝ) < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  rw [Nat.stirlingSecond_self]; norm_num; positivity

/-- **Lemma 5.1** (`\label{l5.8}`, `\eqref{cotsv}`): if `u < 0` and `v + u < 0`, then for all
`n : ℕ` and `j ≤ n`,
`1 - j ((-u - v + 2j - 2) / (-u - v + 2j))^n ≤ (-1)^n a_{n, j}^{v, u} /
(\binom{-u + j - 1}{j} (-u - v + 2j)^n) ≤ 1`. -/
theorem coeff_shiftedGkpSeq_ratio_bounds {v u : ℝ} (hu : u < 0) (hvu : v + u < 0)
    {n j : ℕ} (hj : j ≤ n) :
    1 - (j : ℝ) * ((-u - v + 2 * (j : ℝ) - 2) / (-u - v + 2 * (j : ℝ))) ^ n ≤
      (-1 : ℝ) ^ n * (shiftedGkpSeq v u n).coeff j /
        (Ring.choose (-u + (j : ℝ) - 1) j * (-u - v + 2 * (j : ℝ)) ^ n) ∧
    (-1 : ℝ) ^ n * (shiftedGkpSeq v u n).coeff j /
      (Ring.choose (-u + (j : ℝ) - 1) j * (-u - v + 2 * (j : ℝ)) ^ n) ≤ 1 := by
  have huv : 0 < -u - v := by linarith
  have hF : 0 < Ring.choose (-u + (j : ℝ) - 1) j := ringChoose_neg_sub_one_pos hu j
  have hG : 0 < -u - v + 2 * (j : ℝ) := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  have hdenom : 0 < Ring.choose (-u + (j : ℝ) - 1) j * (-u - v + 2 * (j : ℝ)) ^ n :=
    mul_pos hF (pow_pos hG n)
  rw [le_div_iff₀ hdenom, div_le_iff₀ hdenom, one_mul, coeff_shiftedGkpSeq_eq_sum_stirlingSecond]
  change _ ≤ (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * Ring.choose (-u + (j : ℝ) - 1) j *
      ∑ l ∈ range (n + 1), stirlTerm v u n j l) ∧
    (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * Ring.choose (-u + (j : ℝ) - 1) j *
      ∑ l ∈ range (n + 1), stirlTerm v u n j l) ≤ _
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, neg_one_pow_mul_self, one_mul]
  have hbin : ∀ a : ℝ, (-u - v + 2 * a) ^ n =
      ∑ l ∈ range (n + 1), 2 ^ l * (-u - v) ^ (n - l) * (n.choose l : ℝ) * a ^ l := fun a ↦ by
    rw [show -u - v + 2 * a = 2 * a + (-u - v) by ring, add_pow]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_pow]; ring
  rcases j with _ | j
  · have hsum0 : (∑ l ∈ range (n + 1), stirlTerm v u n 0 l) = (-u - v) ^ n := by
      rw [sum_range_succ']; simp [stirlTerm, Nat.stirlingSecond_zero, Nat.stirlingSecond_succ_zero]
    rw [hsum0]; simp only [Nat.cast_zero, zero_mul, sub_zero, one_mul, mul_zero, add_zero]
    exact ⟨le_rfl, le_rfl⟩
  · have hm1 : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j); let m : ℝ := (j + 1 : ℕ)
    have hupper_sum : ∑ l ∈ range (n + 1), stirlTerm v u n (j + 1) l ≤ (-u - v + 2 * m) ^ n := by
      rw [hbin m]; refine Finset.sum_le_sum fun l _ ↦ ?_; rcases l with _ | l
      · dsimp only [stirlTerm]
        simp only [pow_zero, tsub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
          Nat.stirlingSecond_zero_succ, Nat.cast_zero, mul_zero]
        positivity
      · dsimp only [stirlTerm]; rw [mul_assoc _ ((j + 1).factorial : ℝ)]
        exact mul_le_mul_of_nonneg_left
          (factorial_mul_stirlingSecond_le_pow (l + 1) (j + 1))
          (by positivity)
    have hlower_sum : (-u - v + 2 * m) ^ n - m * (-u - v + 2 * m - 2) ^ n ≤
        ∑ l ∈ range (n + 1), stirlTerm v u n (j + 1) l := by
      rw [hbin m, show -u - v + 2 * m - 2 = -u - v + 2 * (m - 1) by ring,
        hbin (m - 1), Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun l _ ↦ ?_; rcases l with _ | l
      · simp only [stirlTerm, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one,
          Nat.stirlingSecond_zero_succ, Nat.cast_zero, mul_zero, Nat.sub_zero]
        have h1 : 0 ≤ (-u - v) ^ n := pow_nonneg huv.le n
        have h2 : 1 ≤ m := by dsimp [m]; exact_mod_cast hm1
        nlinarith
      · have hst :=
          pow_mul_sub_le_factorial_mul_stirlingSecond (l + 1) hm1
        have hm_ne : m ≠ 0 := by dsimp [m]; positivity
        change m ^ (l + 1) * (1 - m * ((m - 1) / m) ^ (l + 1)) ≤ _ at hst
        rw [show m ^ (l + 1) * (1 - m * ((m - 1) / m) ^ (l + 1)) =
            m ^ (l + 1) - m * (m - 1) ^ (l + 1) by rw [div_pow]; field_simp [hm_ne]] at hst
        let c : ℝ := 2 ^ (l + 1) * (-u - v) ^ (n - (l + 1)) * (n.choose (l + 1) : ℝ)
        have hle' := mul_le_mul_of_nonneg_left hst (show 0 ≤ c by dsimp [c]; positivity)
        change c * (m ^ (l + 1) - m * (m - 1) ^ (l + 1)) ≤
          c * (((j + 1).factorial : ℝ) * (Nat.stirlingSecond (l + 1) (j + 1) : ℝ)) at hle'
        dsimp only [stirlTerm, c, m] at hle' ⊢; linarith
    refine ⟨?_, mul_le_mul_of_nonneg_left hupper_sum hF.le⟩
    rw [mul_assoc, show (1 - ((j + 1 : ℕ) : ℝ) *
            ((-u - v + 2 * ((j + 1 : ℕ) : ℝ) - 2) / (-u - v + 2 * ((j + 1 : ℕ) : ℝ))) ^ n) *
          (Ring.choose (-u + ((j + 1 : ℕ) : ℝ) - 1) (j + 1) *
            (-u - v + 2 * ((j + 1 : ℕ) : ℝ)) ^ n) =
        Ring.choose (-u + ((j + 1 : ℕ) : ℝ) - 1) (j + 1) *
          ((-u - v + 2 * ((j + 1 : ℕ) : ℝ)) ^ n -
            ((j + 1 : ℕ) : ℝ) * (-u - v + 2 * ((j + 1 : ℕ) : ℝ) - 2) ^ n) by
      rw [div_pow]; field_simp [hG.ne']]
    exact mul_le_mul_of_nonneg_left hlower_sum hF.le

private lemma coeff_shiftedGkpSeq_div_eq_signed (v u : ℝ) (n j : ℕ) :
    (shiftedGkpSeq v u n).coeff j /
      (Ring.choose (-u + (j : ℝ) - 1) j * (u + v - 2 * (j : ℝ)) ^ n) =
    (-1 : ℝ) ^ n * (shiftedGkpSeq v u n).coeff j /
      (Ring.choose (-u + (j : ℝ) - 1) j * (-u - v + 2 * (j : ℝ)) ^ n) := by
  have hpow : (u + v - 2 * (j : ℝ)) ^ n = (-1 : ℝ) ^ n * (-u - v + 2 * (j : ℝ)) ^ n := by
    rw [← mul_pow]; congr 1; ring
  have hne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [hpow, show Ring.choose (-u + (j : ℝ) - 1) j * ((-1 : ℝ) ^ n * (-u - v + 2 * (j : ℝ)) ^ n) =
      (-1 : ℝ) ^ n * (Ring.choose (-u + (j : ℝ) - 1) j * (-u - v + 2 * (j : ℝ)) ^ n) by ring,
    ← mul_div_mul_left _ _ hne, ← mul_assoc, neg_one_pow_mul_self, one_mul]

/-- **Lemma 5.1** (`\label{l5.8}`, coefficient limit): if `u < 0` and `v + u < 0`, then for
every `j : ℕ`,
`lim_{n → ∞} a_{n, j}^{v, u} / (\binom{-u + j - 1}{j} (u + v - 2j)^n) = 1`. -/
theorem tendsto_coeff_shiftedGkpSeq_div {v u : ℝ} (hu : u < 0) (hvu : v + u < 0) (j : ℕ) :
    Filter.Tendsto
      (fun n ↦ (shiftedGkpSeq v u n).coeff j /
        (Ring.choose (-u + (j : ℝ) - 1) j * (u + v - 2 * (j : ℝ)) ^ n))
      Filter.atTop (nhds 1) := by
  simp_rw [coeff_shiftedGkpSeq_div_eq_signed]
  have hG : 0 < -u - v + 2 * (j : ℝ) := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  have hlow_lim : Filter.Tendsto
      (fun n : ℕ ↦ 1 - (j : ℝ) * ((-u - v + 2 * (j : ℝ) - 2) / (-u - v + 2 * (j : ℝ))) ^ n)
      Filter.atTop (nhds 1) := by
    rcases j with _ | j; · simp
    · have hnum : 0 ≤ -u - v + 2 * ((j + 1 : ℕ) : ℝ) - 2 := by
        have : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
        linarith
      simpa using tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg hnum hG.le) ((div_lt_one hG).mpr (by linarith))).const_mul ((j + 1 : ℕ) : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
    ((Filter.eventually_ge_atTop j).mono fun _ hn ↦ (coeff_shiftedGkpSeq_ratio_bounds hu hvu hn).1)
    ((Filter.eventually_ge_atTop j).mono fun _ hn ↦ (coeff_shiftedGkpSeq_ratio_bounds hu hvu hn).2)

end ExplicitStirlingAndLemma51

section ReflectionSymmetry

/-- Reflection symmetry (`\eqref{cosxb}`): `f_n^{v, u}(x) = (-1)^n f_n^{-v, u}(-1 - x)`. -/
theorem shiftedGkpSeq_reflection (v u : ℝ) (n : ℕ) :
    shiftedGkpSeq v u n = (-1 : ℝ) ^ n • (shiftedGkpSeq (-v) u n).comp (-1 - X) := by
  induction n with | zero => simp | succ n ih =>
    rw [shiftedGkpSeq_succ, ih, shiftedGkpSeq_succ]
    let Q : ℝ[X] := shiftedGkpSeq (-v) u n; let Y : ℝ[X] := -1 - X
    have hder : ((-1 : ℝ) ^ n • Q.comp Y).derivative = -((-1 : ℝ) ^ n • Q.derivative.comp Y) := by
      rw [derivative_smul, derivative_comp, show Y.derivative = -1 by simp [Y]]; simp
    have hC2 : (C (2 : ℝ) : ℝ[X]) = 2 := map_ofNat C 2
    rw [hder]; simp only [Q, Y, add_comp, mul_comp, neg_comp, one_comp, ofNat_comp, C_comp, X_comp,
      Algebra.smul_def, ← C_eq_algebraMap, pow_succ, map_mul, map_add, map_neg, map_one, hC2]
    ring

/-- Pointwise reflection symmetry (`\eqref{cosxb}`):
`f_n^{v, u}(x) = (-1)^n f_n^{-v, u}(-1 - x)`. -/
theorem eval_shiftedGkpSeq_reflection (v u : ℝ) (n : ℕ) (x : ℝ) :
    (shiftedGkpSeq v u n).eval x = (-1 : ℝ) ^ n * (shiftedGkpSeq (-v) u n).eval (-1 - x) := by
  rw [shiftedGkpSeq_reflection]; simp [eval_comp, sub_eq_add_neg]

end ReflectionSymmetry

section Theorem12ZeroAsymptotics

/-- Under `|v| + u < 0`, for every `n ≥ 1`, `shiftedGkpSeq v u n` has `n` simple real zeros, all
lying in the open interval `(-1, 0)`. -/
theorem shiftedGkpSeq_allRealSimpleZeros_Ioo {v u : ℝ} (h : |v| + u < 0) {n : ℕ} (hn : 1 ≤ n) :
    AllRealSimpleZeros (shiftedGkpSeq v u n) ∧ (realZeroSet (shiftedGkpSeq v u n)).card = n ∧
      ∀ x ∈ realZeroSet (shiftedGkpSeq v u n), x ∈ Set.Ioo (-1) 0 := by
  obtain ⟨hsimple_s, hIoo_s⟩ :=
    (gkpSeq_allRealSimpleZeros_Ioo_interlaces (φ := fun _ ↦ v) (ψ := fun _ ↦ u)
      (fun _ _ ↦ h)).1 n hn
  have hf_ne := shiftedGkpSeq_ne_zero_of_abs_add_lt h n
  have hs_ne := gkpSeq_ne_zero_of_abs_add_lt (fun _ _ ↦ h) n
  have hcard_s : (realZeroSet (gkpSeq (fun _ ↦ v) (fun _ ↦ u) n)).card = n := by
    rw [(allRealSimpleZeros_iff_card_eq_natDegree.mp hsimple_s).2,
      natDegree_gkpSeq_of_abs_add_lt (fun _ _ ↦ h) n]
  have himg : realZeroSet (shiftedGkpSeq v u n) =
      (realZeroSet (gkpSeq (fun _ ↦ v) (fun _ ↦ u) n)).image (fun y ↦ (y - 1) / 2) := by
    ext x; rw [mem_realZeroSet_iff hf_ne, eval_shiftedGkpSeq, Finset.mem_image]
    exact ⟨fun hx ↦ ⟨2 * x + 1, (mem_realZeroSet_iff hs_ne).mpr hx, by ring⟩, fun ⟨y, hy, hyx⟩ ↦ by
      rw [mem_realZeroSet_iff hs_ne] at hy
      rw [← hyx, show 2 * ((y - 1) / 2) + 1 = y by ring]; exact hy⟩
  have hcard_f : (realZeroSet (shiftedGkpSeq v u n)).card = n := by
    rw [himg, Finset.card_image_of_injective _ fun a b hab ↦ by linarith, hcard_s]
  refine ⟨allRealSimpleZeros_iff_card_eq_natDegree.mpr
    ⟨hf_ne, hcard_f.trans (natDegree_shiftedGkpSeq_of_abs_add_lt h n).symm⟩, hcard_f, fun x hx ↦ ?_⟩
  rw [himg, Finset.mem_image] at hx; obtain ⟨y, hy, hyx⟩ := hx; obtain ⟨hy1, hy2⟩ := hIoo_s y hy
  rw [← hyx]; exact ⟨by linarith, by linarith⟩
/-- Decidable instance for `absOrderRel`. -/
local instance instCPDecidableRelAbsOrderRel : DecidableRel absOrderRel :=
  fun x y ↦ inferInstanceAs (Decidable (|x| < |y| ∨ (|x| = |y| ∧ x ≤ y)))
local instance instCPIsTransAbsOrderRel : IsTrans ℝ absOrderRel where
  trans _ _ _ hab hbc := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    exacts [Or.inl (lt_trans h1 h3), Or.inl (h3 ▸ h1), Or.inl (h1 ▸ h3),
      Or.inr ⟨h1.trans h3, le_trans h2 h4⟩]
local instance instCPStdAntisymmAbsOrderRel : Std.Antisymm absOrderRel where
  antisymm a b hab hba := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩
    exacts [absurd (lt_trans h1 h3) (lt_irrefl _), absurd (h3 ▸ h1) (lt_irrefl _),
      absurd (h1 ▸ h3) (lt_irrefl _), le_antisymm h2 h4]
local instance instCPStdTotalAbsOrderRel : Std.Total absOrderRel where
  total a b := by
    rcases lt_trichotomy |a| |b| with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a b with hle | hge
      exacts [Or.inl (Or.inr ⟨heq, hle⟩), Or.inr (Or.inr ⟨heq.symm, hge⟩)]
    · exact Or.inr (Or.inl hgt)

private lemma eq_of_nodup_perm_pairwise_absOrderRel {L₁ L₂ : List ℝ} (hnd₁ : L₁.Nodup)
    (hperm : L₁.Perm L₂) (hp₁ : L₁.Pairwise absOrderRel) (hp₂ : L₂.Pairwise absOrderRel) :
    L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil => exact (List.perm_nil.mp hperm.symm).symm
  | cons a s ih =>
    rcases L₂ with _ | ⟨b, t⟩; · exact absurd hperm.symm (by simp)
    · rw [List.nodup_cons] at hnd₁; rw [List.pairwise_cons] at hp₁ hp₂
      have hab : a = b := Std.Antisymm.antisymm a b
        ((List.mem_cons.mp (hperm.symm.mem_iff.mp List.mem_cons_self)).elim
          (fun h ↦ h ▸ Or.inr ⟨rfl, le_rfl⟩) (hp₁.1 b))
        ((List.mem_cons.mp (hperm.mem_iff.mp List.mem_cons_self)).elim
          (fun h ↦ h ▸ Or.inr ⟨rfl, le_rfl⟩) (hp₂.1 a))
      subst hab; congr 1; exact ih hnd₁.2 ((List.perm_cons a).mp hperm) hp₁.2 hp₂.2

/-- For `|v| + u < 0` and `1 ≤ j ≤ n`, the `j`-th rightmost real zero of `shiftedGkpSeq v u n`
coincides with the `j`-th smallest-modulus real zero `zetaAbsAsc`. -/
private lemma rightmostZero_shiftedGkpSeq_eq_zetaAbsAsc {v u : ℝ} (h : |v| + u < 0)
    {j n : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    rightmostZero (shiftedGkpSeq v u n) j = zetaAbsAsc (shiftedGkpSeq v u n) j := by
  let P : ℝ[X] := shiftedGkpSeq v u n
  obtain ⟨⟨_, _, hnodup⟩, hcard, hIoo⟩ := shiftedGkpSeq_allRealSimpleZeros_Ioo h (le_trans hj hjn)
  let E : Fin n ↪o ℝ := (realZeroSet P).orderEmbOfFin hcard
  let L' : List ℝ := List.ofFn fun i : Fin n ↦ E ⟨n - 1 - i.1, by omega⟩
  have hL_nd : (absAscZeros P).Nodup := by
    rw [absAscZeros_def]
    exact Multiset.coe_nodup.mp (by rw [Multiset.sort_eq P.roots absOrderRel]; exact hnodup)
  have hL'_perm : L'.Perm (absAscZeros P) := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr fun i₁ i₂ heq ↦ by
      have := congrArg Fin.val (E.injective heq); ext; dsimp at this; omega) hL_nd]
    intro x; rw [absAscZeros_def]
    rw [Multiset.mem_sort absOrderRel, ← Multiset.mem_toFinset, ← realZeroSet_def]
    simp only [List.mem_ofFn]; refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ orderEmbOfFin_mem _ _ _, fun hx ↦ ?_⟩
    obtain ⟨k, rfl⟩ := (range_orderEmbOfFin (realZeroSet P) hcard ▸ hx : x ∈ Set.range E)
    exact ⟨⟨n - 1 - k.1, by omega⟩, by congr 1; ext; dsimp; omega⟩
  have hL'_pair : L'.Pairwise absOrderRel := by
    rw [List.pairwise_iff_getElem]; intro i₁ i₂ hi₁ hi₂ hlt
    dsimp only [L'] at hi₁ hi₂ ⊢; rw [List.length_ofFn] at hi₁ hi₂
    dsimp only [E]; rw [absOrderRel_def]
    rw [List.getElem_ofFn, List.getElem_ofFn, abs_of_neg (hIoo _ (orderEmbOfFin_mem _ _ _)).2,
      abs_of_neg (hIoo _ (orderEmbOfFin_mem _ _ _)).2]
    exact Or.inl (neg_lt_neg (E.strictMono
      (Fin.mk_lt_mk.mpr (show n - 1 - i₂ < n - 1 - i₁ by omega))))
  have hL_eq : absAscZeros P = L' := by
    rw [absAscZeros_def]; exact eq_of_nodup_perm_pairwise_absOrderRel hL_nd hL'_perm.symm
      (Multiset.pairwise_sort P.roots absOrderRel) hL'_pair
  rw [rightmostZero_def, zetaAbsAsc_def]; split_ifs with h1 h2 h3
  · have hget : (absAscZeros (shiftedGkpSeq v u n))[j - 1]'(by omega) =
        L'[j - 1]'(by dsimp only [L']; rw [List.length_ofFn]; omega) :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hL_eq])
    rw [hget]; dsimp only [L', E]; rw [List.getElem_ofFn]; dsimp only [P]
    simp only [Finset.orderEmbOfFin_apply, Fin.getElem_fin]; congr 1; omega
  · exact False.elim
      (h2 ⟨hj, by rw [hL_eq]; change j ≤ (List.ofFn _).length; rw [List.length_ofFn]; omega⟩)
  · exact False.elim (h1 ⟨hj, by omega⟩)
  · exact False.elim (h1 ⟨hj, by omega⟩)

private lemma nat_add_one_le_two_pow (j : ℕ) : j + 1 ≤ 2 ^ j := by
  induction j with | zero => simp | succ j ih => rw [pow_succ]; omega

/-- Tail-bound localization for `asympPoly H G_H 0 τ_H n` when `|H j| ≤ B_H * q^j * G_H j`. -/
private lemma asympPoly_tail_localization {H G_H : ℕ → ℝ} {τ_H : ℕ → ℕ → ℝ} {B_H q : ℝ}
    (hH : ∀ j, H j ≠ 0) (hBH0 : 0 < B_H) (hq1 : 1 ≤ q)
    (hH_exp : ∀ j, |H j| ≤ B_H * q ^ j * G_H j)
    (hGH : ∀ j, 0 < G_H j) (hGH_lc : ∀ j ≥ 1, G_H (j - 1) * G_H (j + 1) < G_H j ^ 2)
    (hτH_b : ∀ n j, j ≤ n → |τ_H j n| ≤ 1)
    (hτH_l : ∀ j, Filter.Tendsto (fun n ↦ τ_H j n) Filter.atTop (nhds 1))
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / (2 * (m : ℝ) + 1)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let R := (1 + ε) * |H (m - 1) / H m| * (G_H (m - 1) / G_H m) ^ ((n : ℝ) - 0)
      (∀ x ∈ Set.Ioo (-R) R \ ⋃ k ∈ Finset.Icc 1 m, asympIntervalJ H G_H 0 k n ε,
        (asympPoly H G_H 0 τ_H n).eval x ≠ 0) ∧
      (∀ k ∈ Finset.Icc 1 m,
        ∃ x ∈ asympIntervalJ H G_H 0 k n ε, (asympPoly H G_H 0 τ_H n).eval x = 0) := by
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hε_lt1 : ε < 1 := lt_trans hε1 (by rw [div_lt_one (by positivity)]; linarith)
  let r : ℝ := G_H (m - 1) / G_H m; have hr_pos : 0 < r := div_pos (hGH (m - 1)) (hGH m)
  let Mr : ℝ := max 1 r⁻¹; have hMr1 : 1 ≤ Mr := le_max_left _ _
  let A₀ : ℝ := q * (1 + ε) * max 1 |H (m - 1) / H m|
  have hA₀1 : 1 ≤ A₀ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hq1 (by linarith)) (le_max_left _ _)
  let A : ℝ := A₀ * Mr; have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le hA₀1 hMr1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (((tendsto_logConcave_unimodal_zero hGH hGH_lc hm).const_mul A).eventually
      (Iio_mem_nhds (by linarith [hGH 0] : A * 0 < (1 / 2) * G_H 0)))
  let N : ℕ := max m (N₀ + 1); have hmN : m ≤ N := le_max_left _ _
  have hsmall : A * (G_H (N + 1) * r ^ (N + 1)) < (1 / 2) * G_H 0 := hN₀ (N + 1) (by omega)
  have hG_N1_le : G_H (N + 1) * r ^ (N + 1) ≤ G_H 0 := by have := hGH 0; nlinarith
  obtain ⟨n₀, δ, hδ0, hQ⟩ := exists_truncAsympPoly_allRealSimpleZeros_and_lower_bound
    (K := 0) hH hGH hGH_lc hτH_l hε0 hε_lt1 (le_trans hm hmN)
  have hdecay : Filter.Tendsto (fun n : ℕ ↦ (B_H * G_H 0) * ((n : ℝ) * (1 / 2 : ℝ) ^ n))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (B_H * G_H 0)
  have hratio_ev : ∀ a b, 1 ≤ a → a < b → ∀ᶠ n : ℕ in Filter.atTop,
      (1 + ε) * |H (a - 1) / H a| * (G_H (a - 1) / G_H a) ^ n <
        (1 - ε) * |H (b - 1) / H b| * (G_H (b - 1) / G_H b) ^ n := by
    intro a b ha hab; have hq_lt : G_H (a - 1) / G_H a < G_H (b - 1) / G_H b := by
      simpa only [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega] using
        strictMono_div_succ hGH hGH_lc (show a - 1 < b - 1 by omega)
    have hGa := div_pos (hGH (a - 1)) (hGH a); have h1mε : 0 < 1 - ε := by linarith
    have hHb := abs_pos.mpr (div_ne_zero (hH (b - 1)) (hH b))
    let B : ℝ := ((1 + ε) / (1 - ε)) * (|H (a - 1) / H a| / |H (b - 1) / H b|)
    refine ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hGa).mpr hq_lt)).eventually_gt_atTop
      B).mono fun n hn ↦ ?_
    rw [div_pow, lt_div_iff₀ (pow_pos hGa n)] at hn
    have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hn h1mε) hHb
    have hB_eq : B * (G_H (a - 1) / G_H a) ^ n * (1 - ε) * |H (b - 1) / H b| =
        (1 + ε) * |H (a - 1) / H a| * (G_H (a - 1) / G_H a) ^ n := by
      dsimp only [B]; field_simp [h1mε.ne', hHb.ne']
    linarith
  have hfar_ev : ∀ᶠ n : ℕ in Filter.atTop, ∀ j ∈ Finset.Icc (m + 1) N,
      ∀ y ∈ asympIntervalJ H G_H 0 j n ε, (1 + ε) * |H (m - 1) / H m| * r ^ n < |y| := by
    rw [Finset.eventually_all]; intro j hj; have hj_b := Finset.mem_Icc.mp hj
    refine (hratio_ev m j hm (by omega)).mono fun n hn y hyJ ↦ ?_
    have hI_j := neg_abs_mem_asympIntervalI_of_mem_asympIntervalJ
      (hH (j - 1)) (hH j) (hGH (j - 1)) (hGH j) hyJ
    rw [asympIntervalI_eq_Ioo (K := 0) (n := n) (hH (j - 1)) (hH j) (hGH (j - 1)) (hGH j),
      Set.mem_Ioo, sub_zero, Real.rpow_natCast] at hI_j; linarith [hI_j.2]
  have hnear_ev : ∀ᶠ n : ℕ in Filter.atTop, ∀ k ∈ Finset.Icc 1 (m - 1),
      (1 + ε) * |H (k - 1) / H k| * (G_H (k - 1) / G_H k) ^ n ≤
        (1 + ε) * |H (m - 1) / H m| * r ^ n := by
    rw [Finset.eventually_all]; intro k hk; have hk_b := Finset.mem_Icc.mp hk
    refine (hratio_ev k m hk_b.1 (by omega)).mono fun n hn ↦ ?_
    have hHm : 0 ≤ |H (m - 1) / H m| * r ^ n := by positivity
    nlinarith
  refine ((hdecay.eventually (Iio_mem_nhds (div_pos hδ0 two_pos))).and
    ((Filter.eventually_ge_atTop (max (N + 1) n₀)).and
      ((eventually_asympIntervalJ_pairwiseDisjoint (K := 0) hH hGH hGH_lc hε0 hε_lt1 (N := N)).and
        (hfar_ev.and hnear_ev)))).mono fun n ⟨hB_lt, hn_ge, hdisjJ_n, hfar_n, hnear_n⟩ ↦ ?_
  obtain ⟨_, hQ_uniq, hQ_low⟩ := hQ n (le_trans (le_max_right _ _) hn_ge)
  have hnN : N + 1 ≤ n := le_trans (le_max_left _ _) hn_ge
  let u (i : ℕ) : ℝ := -(H (i - 1) / H i) * (G_H (i - 1) / G_H i) ^ ((n : ℝ) - 0)
  have hu_abs : ∀ i, |u i| = |H (i - 1) / H i| * (G_H (i - 1) / G_H i) ^ n := fun i ↦ by
    simp only [u, abs_mul, abs_neg, sub_zero, Real.rpow_natCast,
      abs_of_pos (pow_pos (div_pos (hGH (i - 1)) (hGH i)) n)]
  let R : ℝ := (1 + ε) * |H (m - 1) / H m| * r ^ ((n : ℝ) - 0)
  have hR_eq : R = (1 + ε) * |u m| := by simp only [R, hu_abs, sub_zero, Real.rpow_natCast]; ring
  let Q := truncAsympPoly H G_H 0 τ_H n N; let P := asympPoly H G_H 0 τ_H n
  have htail_le : ∀ x : ℝ, |x| ≤ R → |(P - Q).eval x| ≤ (δ / 2) * G_H 0 ^ ((n : ℝ) - 0) := by
    intro x hx; dsimp only [P, Q]
    rw [eval_sub, asympPoly_def, truncAsympPoly_def, ← coe_evalRingHom, map_sum, map_sum]
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, sub_zero, Real.rpow_natCast]
    rw [← Finset.sum_Ico_eq_sub _ (by omega : N + 1 ≤ n + 1)]
    have hterm : ∀ j ∈ Finset.Ico (N + 1) (n + 1),
        |H j * G_H j ^ n * τ_H j n * x ^ j| ≤ (B_H * G_H 0) * (1 / 2 : ℝ) ^ n * G_H 0 ^ n := by
      intro j hj; obtain ⟨hj_lo, hj_hi'⟩ := Finset.mem_Ico.mp hj
      have hj_hi : j ≤ n := Nat.lt_succ_iff.mp hj_hi'
      have hGj_unim : G_H j * r ^ j ≤ G_H (N + 1) * r ^ (N + 1) :=
        (logConcave_unimodal_strictAntiOn hGH hGH_lc hm).antitoneOn
          (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hj_lo
      have hGj_le : G_H j ≤ G_H 0 * Mr ^ j := by
        have h1 : 1 ≤ r * Mr := (mul_inv_cancel₀ hr_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hr_pos.le)
        calc G_H j ≤ G_H j * (r * Mr) ^ j := le_mul_of_one_le_right (hGH j).le (one_le_pow₀ h1)
          _ = (G_H j * r ^ j) * Mr ^ j := by rw [mul_pow]; ring
          _ ≤ G_H 0 * Mr ^ j :=
              mul_le_mul_of_nonneg_right (le_trans hGj_unim hG_N1_le) (by positivity)
      have hx_le : |x| ≤ (1 + ε) * max 1 |H (m - 1) / H m| * r ^ n := by
        rw [hR_eq, hu_abs, ← mul_assoc] at hx
        exact hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_max_right (1 : ℝ) _) (by positivity)) (pow_pos hr_pos n).le)
      have hBH0' : 0 ≤ B_H := hBH0.le; have hGHj := hGH j; have hGH0 := hGH 0
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hGHj]
      calc |H j| * G_H j ^ n * |τ_H j n| * |x| ^ j
          ≤ (B_H * q ^ j * G_H j) * G_H j ^ n * 1 *
              ((1 + ε) * max 1 |H (m - 1) / H m| * r ^ n) ^ j :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (hH_exp j) (pow_pos hGHj n).le)
              (hτH_b n j hj_hi) (abs_nonneg _) (by positivity))
              (pow_le_pow_left₀ (abs_nonneg _) hx_le j) (by positivity) (by positivity)
        _ = B_H * G_H j * A₀ ^ j * (G_H j ^ n * (r ^ n) ^ j) := by
            dsimp only [A₀]; rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
        _ ≤ B_H * (G_H 0 * Mr ^ j) * A₀ ^ j * (G_H j ^ n * (r ^ j) ^ n) := by
            rw [← pow_mul, mul_comm n j, pow_mul]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hGj_le hBH0') (by positivity)) (by positivity)
        _ = B_H * G_H 0 * A ^ j * (G_H j * r ^ j) ^ n := by
            dsimp only [A, A₀]; rw [mul_pow _ Mr j, mul_pow _ (max 1 _) j, mul_pow q _ j]; ring
        _ ≤ B_H * G_H 0 * (A * (G_H j * r ^ j)) ^ n := by
            rw [mul_pow A (G_H j * r ^ j) n]
            exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hA1 hj_hi) (mul_nonneg hBH0' hGH0.le))
              (pow_nonneg (mul_nonneg hGHj.le (pow_nonneg hr_pos.le j)) n)).trans_eq (by ring)
        _ ≤ (B_H * G_H 0) * (1 / 2 : ℝ) ^ n * G_H 0 ^ n := by
            have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
              (le_trans (mul_le_mul_of_nonneg_left hGj_unim (by linarith)) hsmall.le) n)
              (mul_nonneg hBH0' hGH0.le)
            dsimp only [A, A₀] at h1 ⊢
            rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow] at h1 ⊢
            exact h1.trans_eq (by ring)
    have hsum_le : |∑ j ∈ Finset.Ico (N + 1) (n + 1), H j * G_H j ^ n * τ_H j n * x ^ j| ≤
        (n : ℝ) * ((B_H * G_H 0) * (1 / 2 : ℝ) ^ n * G_H 0 ^ n) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans (by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]; have hBH0' := hBH0.le; have hGH0 := hGH 0
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n + 1 - (N + 1) ≤ n by omega))
          (by positivity)))
    calc _ ≤ ((B_H * G_H 0) * ((n : ℝ) * (1 / 2 : ℝ) ^ n)) * G_H 0 ^ n := by linarith
      _ ≤ (δ / 2) * G_H 0 ^ n := mul_le_mul_of_nonneg_right hB_lt.le (pow_pos (hGH 0) n).le
  have hP_nz : ∀ x ∈ Set.Ioo (-R) R \ ⋃ k ∈ Finset.Icc 1 m, asympIntervalJ H G_H 0 k n ε,
      P.eval x ≠ 0 := fun x ⟨hx_Ioo, hx_not_m⟩ hz ↦ by
    have hnot_N : x ∉ ⋃ j ∈ Finset.Icc 1 N, asympIntervalJ H G_H 0 j n ε := by
      rw [Set.mem_iUnion₂]; rintro ⟨j, hj, hxj⟩; have hj_b := Finset.mem_Icc.mp hj
      by_cases hjm : j ≤ m
      · exact hx_not_m (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj_b.1, hjm⟩, hxj⟩)
      · have := hfar_n j (Finset.mem_Icc.mpr ⟨by omega, hj_b.2⟩) x hxj
        rw [hR_eq, hu_abs] at hx_Ioo; linarith [abs_lt.mpr hx_Ioo]
    have hQ_ge := hQ_low x hnot_N; have hR_le := htail_le x (abs_lt.mpr hx_Ioo).le
    have hdiff_eq : P.eval x = Q.eval x + (P - Q).eval x := by simp
    rw [hz] at hdiff_eq; have := congrArg abs (eq_neg_of_add_eq_zero_left hdiff_eq.symm)
    rw [abs_neg] at this; linarith [mul_pos hδ0 (Real.rpow_pos_of_pos (hGH 0) ((n : ℝ) - 0))]
  refine ⟨hP_nz, fun k hk ↦ ?_⟩; have hk_b := Finset.mem_Icc.mp hk
  have hkN : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hk_b.1, le_trans hk_b.2 hmN⟩
  have hJ_ep : ∀ i, ∃ a b, a < b ∧ ({a, b} : Set ℝ) = {(1 - ε) * u i, (1 + ε) * u i} ∧
      asympIntervalJ H G_H 0 i n ε = Set.Ioo a b := fun i ↦ by
    have hu_ne : u i ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (hH (i - 1)) (hH i)))
      (Real.rpow_pos_of_pos (div_pos (hGH (i - 1)) (hGH i)) _).ne'
    have hne : (1 - ε) * u i ≠ (1 + ε) * u i := fun h ↦
      mul_ne_zero (mul_ne_zero two_ne_zero hε0.ne') hu_ne (by linarith : 2 * ε * u i = 0)
    refine ⟨min ((1 - ε) * u i) ((1 + ε) * u i), max ((1 - ε) * u i) ((1 + ε) * u i),
      min_lt_max.mpr hne, ?_, ?_⟩
    · rcases le_total ((1 - ε) * u i) ((1 + ε) * u i) with h | h
      · simp [min_eq_left h, max_eq_right h]
      · simp [min_eq_right h, max_eq_left h, Set.pair_comm]
    · convert asympIntervalJ_eq_Ioo_endpoints (K := 0) (n := n)
        (hH (i - 1)) (hH i) (hGH (i - 1)) (hGH i) hε0 using 3 <;> (dsimp only [u]; ring)
  obtain ⟨a, b, hab, hab_set, hJ_ab⟩ := hJ_ep k; have hab_not_in_N : ∀ x ∈ ({a, b} : Set ℝ),
      x ∉ ⋃ j ∈ Finset.Icc 1 N, asympIntervalJ H G_H 0 j n ε := fun x hx hin ↦ by
    rw [Set.mem_iUnion₂] at hin; obtain ⟨j, hj, hxj⟩ := hin; by_cases hjk : j = k
    · subst hjk; rw [hJ_ab, Set.mem_Ioo] at hxj; rcases hx with rfl | rfl <;> linarith
    · obtain ⟨aj, bj, habj, _, hJ_j⟩ := hJ_ep j
      have hdisj : Disjoint (Set.Ioo a b) (Set.Ioo aj bj) :=
        hJ_ab ▸ hJ_j ▸ hdisjJ_n hkN hj (Ne.symm hjk)
      rcases disjoint_Ioo_le_or_le hab habj hdisj with hord | hord <;>
        rw [hJ_j, Set.mem_Ioo] at hxj <;> rcases hx with rfl | rfl <;> linarith
  have hab_le_R : ∀ x ∈ ({a, b} : Set ℝ), |x| ≤ R := fun x hx ↦ by
    rw [hab_set] at hx; have hbk : |x| ≤ (1 + ε) * |u k| := by
      rcases hx with rfl | rfl <;> rw [abs_mul]
      · exact mul_le_mul_of_nonneg_right (by rw [abs_of_pos (by linarith)]; linarith) (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_right (by rw [abs_of_pos (by linarith)]) (abs_nonneg _)
    rw [hR_eq]; rcases eq_or_lt_of_le hk_b.2 with rfl | hkm; · exact hbk
    · rw [hu_abs] at hbk ⊢; have := hnear_n k (Finset.mem_Icc.mpr ⟨hk_b.1, by omega⟩); linarith
  have hsame_ab : ∀ x ∈ ({a, b} : Set ℝ), 0 < Q.eval x * P.eval x := fun x hx ↦ by
    have hQ_ge := hQ_low x (hab_not_in_N x hx); have hR_le := htail_le x (hab_le_R x hx)
    have hG0r : 0 < G_H 0 ^ ((n : ℝ) - 0) := Real.rpow_pos_of_pos (hGH 0) _
    have hP_eq : P.eval x = Q.eval x + (P - Q).eval x := by simp
    have hR_lt_Q : |(P - Q).eval x| < |Q.eval x| := by linarith [mul_pos hδ0 hG0r]
    rw [abs_lt] at hR_lt_Q
    rcases lt_or_gt_of_ne (abs_pos.mp (lt_of_lt_of_le (mul_pos hδ0 hG0r) hQ_ge)) with hQn | hQp
    · have := abs_of_neg hQn; exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · have := abs_of_pos hQp; exact mul_pos (by linarith) (by linarith)
  obtain ⟨z₀, ⟨hz₀_mem, hz₀_eval⟩, hz₀_uniq⟩ := hQ_uniq k hkN; rw [hJ_ab, Set.mem_Ioo] at hz₀_mem
  have hQ0 : Q ≠ 0 := (hQ n (le_trans (le_max_right _ _) hn_ge)).1.1
  have hQnd : Q.roots.Nodup := (hQ n (le_trans (le_max_right _ _) hn_ge)).1.2.2
  have hQ_ne_ab : ∀ x ∈ ({a, b} : Set ℝ), Q.eval x ≠ 0 := fun x hx h ↦ by
    have h1 := hsame_ab x hx; simp [h] at h1
  obtain ⟨Q₁, hQ₁⟩ := dvd_iff_isRoot.mpr hz₀_eval; have hQ₁' : Q = (X - C z₀) * Q₁ := hQ₁
  have hQ₁_ne : Q₁ ≠ 0 := right_ne_zero_of_mul (hQ₁' ▸ hQ0)
  have hQ₁_no : ∀ x ∈ Set.Icc a b, Q₁.eval x ≠ 0 := fun x hx hQ₁x ↦ by
    have hQx : Q.eval x = 0 := by rw [hQ₁']; simp [hQ₁x]
    have hxz₀ : x = z₀ := hz₀_uniq x ⟨hJ_ab ▸ ⟨lt_of_le_of_ne hx.1
      (fun h ↦ hQ_ne_ab a (by simp) (h.symm ▸ hQx)),
      lt_of_le_of_ne hx.2 (fun h ↦ hQ_ne_ab b (by simp) (h ▸ hQx))⟩, hQx⟩
    subst hxz₀; have hroots : Q.roots = x ::ₘ Q₁.roots := by
      rw [hQ₁', roots_mul (hQ₁' ▸ hQ0), roots_X_sub_C, Multiset.singleton_add]
    rw [hroots, Multiset.nodup_cons] at hQnd; exact hQnd.1 ((mem_roots hQ₁_ne).mpr hQ₁x)
  have hQ₁_same : 0 < Q₁.eval a * Q₁.eval b := by
    by_contra hle; push Not at hle
    obtain ⟨w, hw_mem, hw_eq⟩ := exists_root_Ioo_of_eval_mul_lt_zero Q₁ hab (lt_of_le_of_ne hle
      (mul_ne_zero (hQ₁_no a ⟨le_rfl, hab.le⟩) (hQ₁_no b ⟨hab.le, le_rfl⟩)))
    exact hQ₁_no w ⟨hw_mem.1.le, hw_mem.2.le⟩ hw_eq
  have hQ_opp : Q.eval a * Q.eval b < 0 := by
    rw [hQ₁']; simp only [eval_mul, eval_sub, eval_X, eval_C]
    have h1 : (a - z₀) * (b - z₀) < 0 := by nlinarith [hz₀_mem.1, hz₀_mem.2]
    nlinarith [mul_neg_of_neg_of_pos h1 hQ₁_same]
  have hP_opp : P.eval a * P.eval b < 0 := by
    have hprod := mul_pos (hsame_ab a (by simp)) (hsame_ab b (by simp)); nlinarith [hQ_opp]
  rw [hJ_ab]; exact exists_root_Ioo_of_eval_mul_lt_zero P hab hP_opp

/-- Exponential-bound variant of Theorem `\ref{sip}` when `|F j| ≤ C_F * 2^j` and `G 0 ≤ G j`. -/
private lemma tendsto_asympPoly_zero_ratio_of_exp_bound {F G : ℕ → ℝ} {τ : ℕ → ℕ → ℝ}
    (hF : ∀ j, F j ≠ 0) {C_F : ℝ} (hCF0 : 0 < C_F) (hF_bd : ∀ j, |F j| ≤ C_F * (2 : ℝ) ^ j)
    (hG : ∀ j, 0 < G j) (hG0_le : ∀ j, G 0 ≤ G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    (hτ_bound : ∀ n j, j ≤ n → |τ j n| ≤ 1)
    (hτ_lim : ∀ j, Filter.Tendsto (fun n ↦ τ j n) Filter.atTop (nhds 1)) {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun n : ℕ ↦ zetaAbsAsc (asympPoly F G 0 τ n) m /
        (-(F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - 0))) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_nhds]; intro δ_m hδ_m; have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let ε : ℝ := min (δ_m / 2) (1 / (2 * (m : ℝ) + 2))
  have hε0 : 0 < ε := lt_min (half_pos hδ_m) (by positivity)
  have hε1 : ε < 1 / (2 * (m : ℝ) + 1) := lt_of_le_of_lt (min_le_right _ _)
    (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith)
  have hε_lt1 : ε < 1 := lt_trans hε1 (by rw [div_lt_one (by positivity)]; linarith)
  let F' : ℕ → ℝ := fun j ↦ F (j + 1) * ((j : ℝ) + 1) * G (j + 1)
  let G' : ℕ → ℝ := fun j ↦ G (j + 1)
  have hF' : ∀ j, F' j ≠ 0 := fun j ↦ mul_ne_zero (mul_ne_zero (hF _) (by positivity)) (hG _).ne'
  have hG' : ∀ j, 0 < G' j := fun j ↦ hG (j + 1)
  have hG'_lc : ∀ j ≥ 1, G' (j - 1) * G' (j + 1) < G' j ^ 2 := fun j hj ↦ by
    simpa only [G', Nat.add_sub_cancel, show j - 1 + 1 = j by omega] using hG_lc (j + 1) (by omega)
  have hF_exp : ∀ j, |F j| ≤ (C_F * (G 0)⁻¹) * (2 : ℝ) ^ j * G j := fun j ↦ by
    have hG0 := hG 0; calc |F j| ≤ C_F * (2 : ℝ) ^ j := hF_bd j
      _ = (C_F * (G 0)⁻¹) * (2 : ℝ) ^ j * G 0 := by field_simp [hG0.ne']
      _ ≤ (C_F * (G 0)⁻¹) * (2 : ℝ) ^ j * G j :=
          mul_le_mul_of_nonneg_left (hG0_le j) (by positivity)
  have hF'_exp : ∀ j, |F' j| ≤ (2 * C_F) * (4 : ℝ) ^ j * G' j := fun j ↦ by
    dsimp only [F', G']
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (j : ℝ) + 1), abs_of_pos (hG _)]
    have hj_le : (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by exact_mod_cast nat_add_one_le_two_pow j
    calc |F (j + 1)| * ((j : ℝ) + 1) * G (j + 1)
          ≤ (C_F * (2 : ℝ) ^ (j + 1)) * (2 : ℝ) ^ j * G (j + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hF_bd (j + 1)) hj_le (by positivity) (by positivity)) (hG _).le
      _ = (2 * C_F) * (4 : ℝ) ^ j * G (j + 1) := by
            rw [pow_succ, show (4 : ℝ) ^ j = ((2 : ℝ) * 2) ^ j by norm_num, mul_pow]; ring
  have hP := asympPoly_tail_localization hF (mul_pos hCF0 (inv_pos.mpr (hG 0)))
    (by norm_num : (1 : ℝ) ≤ 2) hF_exp hG hG_lc hτ_bound hτ_lim hm hε0 hε1
  have hP' := (tendsto_sub_atTop_nat 1).eventually
    (asympPoly_tail_localization hF' (by positivity) (by norm_num : (1 : ℝ) ≤ 4) hF'_exp hG' hG'_lc
      (fun n' j hj ↦ hτ_bound (n' + 1) (j + 1) (by omega))
      (fun j ↦ (hτ_lim (j + 1)).comp (tendsto_add_atTop_nat 1)) hm hε0 hε1)
  have hI'_lt_I : ∀ᶠ n : ℕ in Filter.atTop, ∀ k ∈ Finset.Icc 1 m,
      ∀ x ∈ asympIntervalI' F G 0 k n ε, ∀ y ∈ asympIntervalI F G 0 k n ε, x < y := by
    have hε_half : ε < 1 / 2 := lt_of_lt_of_le hε1
      (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
    rw [Finset.eventually_all]; intro k hk
    obtain ⟨n₀, hn₀⟩ := eventually_asympIntervalI'_lt_asympIntervalI (K := 0) hF hG hG_lc
      (Finset.mem_Icc.mp hk).1 (by norm_num : (1 / 2 : ℝ) < 1)
    exact (Filter.eventually_gt_atTop n₀).mono fun n hn x hx y hy ↦
      (hn₀ n hn ε hε0 hε_half).2 x hx y hy
  have hI_lt_of_lt : ∀ᶠ n : ℕ in Filter.atTop, ∀ a ∈ Finset.Icc 1 m, ∀ b ∈ Finset.Icc 1 m,
      a < b → ∀ x ∈ asympIntervalI F G 0 b n ε, ∀ y ∈ asympIntervalI F G 0 a n ε, x < y := by
    rw [Finset.eventually_all]; intro a ha; rw [Finset.eventually_all]; intro b _
    by_cases hab : a < b
    · exact (eventually_asympIntervalI_lt_of_lt (K := 0) hF hG hG_lc (Finset.mem_Icc.mp ha).1 hab
        hε0 hε_lt1).mono fun n hn _ x hx y hy ↦ hn x hx y hy
    · exact Filter.Eventually.of_forall fun _ hlt ↦ absurd hlt hab
  have hI_nonempty : ∀ k ∈ Finset.Icc 1 m, ∀ n, (asympIntervalI F G 0 k n ε).Nonempty :=
    fun k _ n ↦ by
    refine ⟨-(|F (k - 1) / F k| * (G (k - 1) / G k) ^ ((n : ℝ) - 0)), ?_⟩
    rw [asympIntervalI_eq_Ioo (K := 0) (n := n) (hF (k - 1)) (hF k) (hG (k - 1)) (hG k),
      Set.mem_Ioo]
    have hscale := mul_pos (abs_pos.mpr (div_ne_zero (hF (k - 1)) (hF k)))
      (Real.rpow_pos_of_pos (div_pos (hG (k - 1)) (hG k)) ((n : ℝ) - 0))
    constructor <;> nlinarith
  have hI_chain : ∀ᶠ n : ℕ in Filter.atTop, ∀ k ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m,
      (k < j → ∀ x ∈ asympIntervalI F G 0 j n ε, ∀ y ∈ asympIntervalI' F G 0 k n ε, x < y) ∧
      (j ≤ k → ∀ x ∈ asympIntervalI' F G 0 k n ε, ∀ y ∈ asympIntervalI F G 0 j n ε, x < y) :=
    (hI'_lt_I.and hI_lt_of_lt).mono fun n ⟨h_same, h_lt⟩ k hk j hj ↦ by
      have hk_b := Finset.mem_Icc.mp hk; have hj_b := Finset.mem_Icc.mp hj
      have hε'_k : ε < 1 / (2 * (k : ℝ) + 1) :=
        lt_of_lt_of_le hε1 (by gcongr; exact_mod_cast hk_b.2)
      refine ⟨fun hkj x hx y hy ↦ ?_, fun hjk x hx y hy ↦ ?_⟩
      · rcases eq_or_lt_of_le (show k + 1 ≤ j by omega) with rfl | hlt
        · exact (asympIntervalI_succ_lt_asympIntervalI' hF hG hk_b.1 hε0 hε'_k).2 x hx y hy
        · obtain ⟨w, hw⟩ := hI_nonempty (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) n
          exact lt_trans (h_lt (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) j hj hlt x hx w hw)
            ((asympIntervalI_succ_lt_asympIntervalI' hF hG hk_b.1 hε0 hε'_k).2 w hw y hy)
      · rcases eq_or_lt_of_le hjk with hjk_eq | hlt
        · rw [hjk_eq] at hy; exact h_same k hk x hx y hy
        · obtain ⟨w, hw⟩ := hI_nonempty k hk n
          exact lt_trans (h_same k hk x hx w hw) (h_lt j hj k hk hlt w hw y hy)
  refine (hP.and (hP'.and (hI_chain.and (hI_lt_of_lt.and (Filter.eventually_ge_atTop 1))))).mono
    fun n ⟨⟨hP_nz, hP_ex⟩, ⟨hP'_nz, _⟩, hchain, hI_lt_n, hn1⟩ ↦ ?_
  let P : ℝ[X] := asympPoly F G 0 τ n; have hscale_eq : ∀ {k : ℕ} (hk : 1 ≤ k),
      |F' (k - 1) / F' k| * (G' (k - 1) / G' k) ^ (((n - 1 : ℕ) : ℝ) - 0) =
        |F k / F (k + 1)| * ((k : ℝ) / ((k : ℝ) + 1)) * (G k / G (k + 1)) ^ ((n : ℝ) - 0) :=
    fun {k} hk ↦ by
      dsimp only [F', G']; have hsub : k - 1 + 1 = k := by omega
      have hnat : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hsub
      have hexp : (((n - 1 : ℕ) : ℝ) - 0) + 1 = (n : ℝ) - 0 := by rw [Nat.cast_sub hn1]; simp
      have hG_pos := div_pos (hG k) (hG (k + 1)); have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      simp only [hsub, hnat]
      rw [show F k * (k : ℝ) * G k / (F (k + 1) * ((k : ℝ) + 1) * G (k + 1)) =
          (F k / F (k + 1)) * ((k : ℝ) / ((k : ℝ) + 1)) * (G k / G (k + 1)) by field_simp,
        abs_mul, abs_mul, abs_of_pos (div_pos hk_pos (by linarith)), abs_of_pos hG_pos,
        ← hexp, Real.rpow_add_one hG_pos.ne']; ring
  have hP0 : P ≠ 0 := fun hz ↦ by
    have hR0 : 0 < (1 + ε) * |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - 0) :=
      mul_pos (mul_pos (by linarith) (abs_pos.mpr (div_ne_zero (hF (m - 1)) (hF m))))
        (Real.rpow_pos_of_pos (div_pos (hG (m - 1)) (hG m)) _)
    refine hP_nz 0 ⟨⟨by linarith, by linarith⟩, ?_⟩ (by simp [P, hz])
    rw [Set.mem_iUnion₂]; rintro ⟨k, _, h0J⟩
    rw [asympIntervalJ_def, Set.mem_ofPred_eq, zero_div, zero_sub, abs_neg, abs_one] at h0J
    linarith
  have hP'_not_in_J : ∀ j ∈ Finset.Icc 1 m, ∀ x ∈ asympIntervalJ F G 0 j n ε,
      P.derivative.eval x ≠ 0 := by
    intro j hj x hxJ; have hj_b := Finset.mem_Icc.mp hj; have hx_in_R' : x ∈ Set.Ioo
        (-((1 + ε) * |F' (m - 1) / F' m| * (G' (m - 1) / G' m) ^ (((n - 1 : ℕ) : ℝ) - 0)))
        ((1 + ε) * |F' (m - 1) / F' m| * (G' (m - 1) / G' m) ^ (((n - 1 : ℕ) : ℝ) - 0)) := by
      let S' : ℝ :=
        |F m / F (m + 1)| * ((m : ℝ) / ((m : ℝ) + 1)) * (G m / G (m + 1)) ^ ((n : ℝ) - 0)
      have hS'_pos : 0 < S' := mul_pos (mul_pos (abs_pos.mpr (div_ne_zero (hF m) (hF (m + 1))))
        (div_pos (by positivity) (by positivity)))
        (Real.rpow_pos_of_pos (div_pos (hG m) (hG (m + 1))) _)
      have hR'_eq : (1 + ε) * |F' (m - 1) / F' m| *
          (G' (m - 1) / G' m) ^ (((n - 1 : ℕ) : ℝ) - 0) = (1 + ε) * S' := by
        dsimp only [S']; rw [mul_assoc, hscale_eq hm]
      have hlt_I' := (hchain m (Finset.mem_Icc.mpr ⟨hm, le_refl m⟩) j hj).2 hj_b.2 (-S') (by
        rw [asympIntervalI'_eq_Ioo hm (hF m) (hF (m + 1)) (hG m) (hG (m + 1)), Set.mem_Ioo]
        exact ⟨by linarith [mul_pos hε0 hS'_pos], by linarith [mul_pos hε0 hS'_pos]⟩)
        (-|x|) (neg_abs_mem_asympIntervalI_of_mem_asympIntervalJ
          (hF (j - 1)) (hF j) (hG (j - 1)) (hG j) hxJ)
      rw [Set.mem_Ioo, hR'_eq]; exact ⟨by linarith [neg_le_abs x, mul_pos hε0 hS'_pos],
        by linarith [le_abs_self x, mul_pos hε0 hS'_pos]⟩
    have hx_not_J' : x ∉ ⋃ k ∈ Finset.Icc 1 m, asympIntervalJ F' G' 0 k (n - 1) ε := by
      rw [Set.mem_iUnion₂]; rintro ⟨k, hk, hxkJ'⟩; have hk_b := Finset.mem_Icc.mp hk
      have hxI' : -|x| ∈ asympIntervalI' F G 0 k n ε := by
        rw [asympIntervalJ_def, Set.mem_ofPred_eq] at hxkJ'
        rw [asympIntervalI'_eq_Ioo hk_b.1 (hF k) (hF (k + 1)) (hG k) (hG (k + 1)), Set.mem_Ioo]
        let z' : ℝ := -(F' (k - 1) / F' k) * (G' (k - 1) / G' k) ^ (((n - 1 : ℕ) : ℝ) - 0)
        have h1 : |x - z'| < ε * |z'| := by
          have hz'_ne : z' ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (hF' _) (hF' _)))
            (Real.rpow_pos_of_pos (div_pos (hG' _) (hG' _)) _).ne'
          rwa [show x / z' - 1 = (x - z') / z' by field_simp [hz'_ne],
            abs_div, div_lt_iff₀ (abs_pos.mpr hz'_ne)] at hxkJ'
        have hz'_abs : |z'| = |F k / F (k + 1)| * ((k : ℝ) / ((k : ℝ) + 1)) *
            (G k / G (k + 1)) ^ ((n : ℝ) - 0) := by
          rw [show |z'| = |F' (k - 1) / F' k| * (G' (k - 1) / G' k) ^ (((n - 1 : ℕ) : ℝ) - 0) by
            dsimp only [z']; rw [abs_mul, abs_neg,
              abs_of_pos (Real.rpow_pos_of_pos (div_pos (hG' (k - 1)) (hG' k)) _)]]
          exact hscale_eq hk_b.1
        have h2 := abs_sub_abs_le_abs_sub z' x; rw [abs_sub_comm] at h2
        have h3 := abs_sub_abs_le_abs_sub x z'
        simp only [mul_assoc, ← hz'_abs]; exact ⟨by linarith, by linarith⟩
      have hxI_j := neg_abs_mem_asympIntervalI_of_mem_asympIntervalJ
        (hF (j - 1)) (hF j) (hG (j - 1)) (hG j) hxJ
      by_cases hkj : k < j
      · exact lt_irrefl _ ((hchain k hk j hj).1 hkj (-|x|) hxI_j (-|x|) hxI')
      · exact lt_irrefl _ ((hchain k hk j hj).2 (by omega) (-|x|) hxI' (-|x|) hxI_j)
    rw [derivative_asympPoly F G hG 0 τ hn1]; exact hP'_nz x ⟨hx_in_R', hx_not_J'⟩
  have hmult_one : ∀ j ∈ Finset.Icc 1 m, ∀ y ∈ asympIntervalJ F G 0 j n ε,
      P.eval y = 0 → P.rootMultiplicity y = 1 := fun j hj y hyJ hy_eval ↦ by
    refine le_antisymm ?_ (Nat.succ_le_of_lt ((rootMultiplicity_pos hP0).mpr hy_eval))
    by_contra hge2; push Not at hge2
    obtain ⟨q, hq⟩ := dvd_trans (pow_dvd_pow _ hge2) (pow_rootMultiplicity_dvd P y)
    exact hP'_not_in_J j hj y hyJ
      (by rw [hq, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C]; simp)
  have huniq_m : ∀ j ∈ Finset.Icc 1 m,
      ∃! z ∈ asympIntervalJ F G 0 j n ε, P.eval z = 0 ∧ P.rootMultiplicity z = 1 := fun j hj ↦ by
    obtain ⟨z₀, hz₀J, hz₀_eval⟩ := hP_ex j hj
    refine ⟨z₀, ⟨hz₀J, hz₀_eval, hmult_one j hj z₀ hz₀J hz₀_eval⟩, fun y ⟨hyJ, hy_eval, _⟩ ↦ ?_⟩
    by_contra hne; have hJ_eq := asympIntervalJ_eq_Ioo_endpoints (K := 0) (n := n)
      (hF (j - 1)) (hF j) (hG (j - 1)) (hG j) hε0
    dsimp only at hJ_eq; rw [hJ_eq, Set.mem_Ioo] at hz₀J hyJ
    have hroll : ∀ {a b : ℝ}, a < b → P.eval a = P.eval b →
        (∃ l u, l < a ∧ b < u ∧ Set.Ioo l u = asympIntervalJ F G 0 j n ε) → False := by
      rintro a b hab heq ⟨l, u, hla, hbu, hlu⟩
      obtain ⟨c, hcIoo, hc_der⟩ :=
        exists_hasDerivAt_eq_zero hab P.continuous.continuousOn heq fun x _ ↦ P.hasDerivAt x
      exact hP'_not_in_J j hj c (hlu ▸ ⟨by linarith [hcIoo.1], by linarith [hcIoo.2]⟩) hc_der
    exact (lt_or_gt_of_ne hne).elim
      (fun h ↦ hroll h (hy_eval.trans hz₀_eval.symm) ⟨_, _, hyJ.1, hz₀J.2, hJ_eq.symm⟩)
      (fun h ↦ hroll h (hz₀_eval.trans hy_eval.symm) ⟨_, _, hz₀J.1, hyJ.2, hJ_eq.symm⟩)
  choose z_dep hz_prop hz_uniq using fun j (hj : j ∈ Finset.Icc 1 m) ↦ huniq_m j hj
  let z (k : ℕ) : ℝ := if hk : k ∈ Finset.Icc 1 m then z_dep k hk else 0
  have hz_mem : ∀ k (hk : k ∈ Finset.Icc 1 m), z k ∈ asympIntervalJ F G 0 k n ε :=
    fun k hk ↦ by simp only [z, hk, ↓reduceDIte]; exact (hz_prop k hk).1
  have hz_mult : ∀ k (hk : k ∈ Finset.Icc 1 m), P.rootMultiplicity (z k) = 1 :=
    fun k hk ↦ by simp only [z, hk, ↓reduceDIte]; exact (hz_prop k hk).2.2
  have hz_uniq' : ∀ k (hk : k ∈ Finset.Icc 1 m) y,
      y ∈ asympIntervalJ F G 0 k n ε → P.eval y = 0 → y = z k := fun k hk y hyJ hy0 ↦ by
    simp only [z, hk, ↓reduceDIte]; exact hz_uniq k hk y ⟨hyJ, hy0, hmult_one k hk y hyJ hy0⟩
  have hz_mono : ∀ k ∈ Finset.Icc 1 (m - 1), |z k| < |z (k + 1)| := fun k hk ↦ by
    have hk_b := Finset.mem_Icc.mp hk
    have hlt := hI_lt_n k (Finset.mem_Icc.mpr ⟨hk_b.1, by omega⟩)
      (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
      (-|z (k + 1)|) (neg_abs_mem_asympIntervalI_of_mem_asympIntervalJ (hF k) (hF (k + 1))
        (hG k) (hG (k + 1)) (hz_mem (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
      (-|z k|) (neg_abs_mem_asympIntervalI_of_mem_asympIntervalJ (hF (k - 1)) (hF k)
        (hG (k - 1)) (hG k) (hz_mem k (Finset.mem_Icc.mpr ⟨hk_b.1, by omega⟩)))
    linarith
  have hz_lt_of_lt : ∀ {i j : ℕ},
      i ∈ Finset.Icc 1 m → j ∈ Finset.Icc 1 m → i < j → |z i| < |z j| := fun {i j} hi hj hij ↦ by
    have hi1 := (Finset.mem_Icc.mp hi).1; have hjm := (Finset.mem_Icc.mp hj).2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j by omega)
    induction d with
    | zero => exact hz_mono i (Finset.mem_Icc.mpr ⟨hi1, by omega⟩)
    | succ d ih =>
      exact lt_trans (ih (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) (by omega))
        (hz_mono (i + 1 + d) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  let L := absAscZeros P
  have hL_pair : L.Pairwise absOrderRel := by
    dsimp only [L]; rw [absAscZeros_def]; exact Multiset.pairwise_sort P.roots absOrderRel
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ P.roots := fun _ ↦ by
    dsimp only [L]; rw [absAscZeros_def]; exact Multiset.mem_sort absOrderRel
  have hL_count : ∀ x, L.count x = P.roots.count x := fun x ↦ by
    dsimp only [L]; rw [absAscZeros_def, ← Multiset.coe_count, Multiset.sort_eq P.roots absOrderRel]
  have hget_mono : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i ≤ j → |L[i]| ≤ |L[j]| :=
    fun hi hj hij ↦ (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_refl _) fun hlt ↦
      (List.pairwise_iff_getElem.mp hL_pair _ _ hi hj hlt).elim le_of_lt fun h ↦ h.1.le
  have hidx_ex : ∀ k ∈ Finset.Icc 1 m, ∃ (idx : ℕ) (hidx : idx < L.length), L[idx] = z k :=
    fun k hk ↦ List.mem_iff_getElem.mp ((hL_mem _).mpr (Multiset.count_pos.mp
      (by rw [count_roots]; exact (hz_mult k hk) ▸ zero_lt_one)))
  choose idx hidx_lt hidx_val using hidx_ex
  let idxFn (k : ℕ) : ℕ := if hk : k ∈ Finset.Icc 1 m then idx k hk else 0
  have hidxFn_lt : ∀ k (hk : k ∈ Finset.Icc 1 m), idxFn k < L.length := fun k hk ↦ by
    simp only [idxFn, hk, ↓reduceDIte]; exact hidx_lt k hk
  have hidxFn_val : ∀ k (hk : k ∈ Finset.Icc 1 m), L[idxFn k]'(hidxFn_lt k hk) = z k :=
    fun k hk ↦ by simp only [idxFn, hk, ↓reduceDIte]; exact hidx_val k hk
  have hidxFn_inj : Set.InjOn idxFn (Finset.Icc 1 m) := fun i hi j hj heq ↦ by_contra fun hne ↦
    (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ (hz_lt_of_lt hi hj hlt).ne
        (by rw [← hidxFn_val i hi, ← hidxFn_val j hj]; simp [heq]))
      (fun hgt ↦ (hz_lt_of_lt hj hi hgt).ne'
        (by rw [← hidxFn_val i hi, ← hidxFn_val j hj]; simp [heq]))
  have hm_mem : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hm, le_refl m⟩
  have hlen : m ≤ L.length := by
    have hcard := Finset.card_le_card_of_injOn (s := Finset.Icc 1 m) (t := Finset.range L.length)
      (f := idxFn) (fun k hk ↦ Finset.mem_range.mpr (hidxFn_lt k hk)) hidxFn_inj
    simpa using hcard
  have hidx_uniq : ∀ {i : ℕ} (hi : i < L.length) {r : ℕ} (hr : r ∈ Finset.Icc 1 m),
      L[i] = z r → i = idxFn r := fun {i} hi {r} hr hval ↦ by_contra fun hne ↦ by
    have hcnt1 : L.count (z r) = 1 := by rw [hL_count, count_roots]; exact hz_mult r hr
    have h2 : ∀ (p q : ℕ) (hp : p < L.length) (hq : q < L.length),
        p < q → L[p] = z r → L[q] = z r → 2 ≤ L.count (z r) := fun p q hp hq hpq hp_eq hq_eq ↦ by
      have h1 : 1 ≤ (L.take q).count (z r) :=
        List.count_pos_iff.mpr (List.mem_iff_getElem.mpr ⟨p, by simp; omega, by simp [hp_eq]⟩)
      have h2' : 1 ≤ (L.drop q).count (z r) :=
        List.count_pos_iff.mpr (List.mem_iff_getElem.mpr ⟨0, by simp; omega, by simp [hq_eq]⟩)
      rw [← List.take_append_drop q L, List.count_append] at hcnt1; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := h2 _ _ hi (hidxFn_lt r hr) hlt hval (hidxFn_val r hr); omega
    · have := h2 _ _ (hidxFn_lt r hr) hi hgt (hidxFn_val r hr) hval; omega
  have hidxm_eq : idxFn m = m - 1 := by
    have h_ge : m - 1 ≤ idxFn m := by
      have hsub : (Finset.Ico 1 m).image idxFn ⊆ Finset.range (idxFn m) := fun i hi ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨hk1, hkm⟩ := Finset.mem_Ico.mp hk
        have hk_mem : k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hk1, by omega⟩
        rw [Finset.mem_range]; by_contra hge; push Not at hge
        have h1 := hget_mono (hidxFn_lt m hm_mem) (hidxFn_lt k hk_mem) (by omega)
        rw [hidxFn_val m hm_mem, hidxFn_val k hk_mem] at h1
        linarith [hz_lt_of_lt hk_mem hm_mem hkm]
      have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
      rw [Finset.card_image_of_injOn (hidxFn_inj.mono fun k hk ↦ Finset.mem_Icc.mpr
        ⟨(Finset.mem_Ico.mp hk).1, Nat.le_of_lt (Finset.mem_Ico.mp hk).2⟩)] at hcard
      have hico : (Finset.Ico 1 m).card = m - 1 := Nat.card_Ico 1 m
      omega
    have h_le : idxFn m ≤ m - 1 := by
      by_contra hgt; push Not at hgt
      have hsub : insert (idxFn m) (Finset.range m) ⊆ (Finset.Icc 1 m).image idxFn := by
        intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi_lt
        · exact Finset.mem_image.mpr ⟨m, hm_mem, rfl⟩
        · have him : i < m := Finset.mem_range.mp hi_lt
          have hiL : i < L.length := by omega
          have hle_m : |L[i]| ≤ |z m| :=
            (hget_mono hiL (hidxFn_lt m hm_mem) (by omega)).trans_eq (by rw [hidxFn_val m hm_mem])
          have hLi_eval : P.eval L[i] = 0 :=
            (mem_roots hP0).mp ((hL_mem _).mp (List.getElem_mem _))
          have hI_m := neg_abs_mem_asympIntervalI_of_mem_asympIntervalJ
            (hF (m - 1)) (hF m) (hG (m - 1)) (hG m) (hz_mem m hm_mem)
          rw [asympIntervalI_eq_Ioo (hF (m - 1)) (hF m) (hG (m - 1)) (hG m), Set.mem_Ioo] at hI_m
          have h_ex : ∃ r ∈ Finset.Icc 1 m, L[i] ∈ asympIntervalJ F G 0 r n ε := by
            by_contra hno; push Not at hno; exact hP_nz L[i] ⟨abs_lt.mp (by linarith [hI_m.1]),
              by rw [Set.mem_iUnion₂]; rintro ⟨r, hr, h⟩; exact hno r hr h⟩ hLi_eval
          obtain ⟨r, hr, hir⟩ := h_ex
          exact Finset.mem_image.mpr
            ⟨r, hr, (hidx_uniq hiL hr (hz_uniq' r hr L[i] hir hLi_eval)).symm⟩
      have hnot_mem : idxFn m ∉ Finset.range m := by simp; omega
      have hcard1 : (insert (idxFn m) (Finset.range m)).card = m + 1 := by
        rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_range]
      have hIcc_sub : Finset.Icc 1 m ⊆ (Finset.range m).image (· + 1) := fun k hk ↦ by
        obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      have hcard2 : ((Finset.Icc 1 m).image idxFn).card ≤ m := Finset.card_image_le.trans
        ((Finset.card_le_card hIcc_sub).trans (Finset.card_image_le.trans_eq (Finset.card_range m)))
      have hcard := Finset.card_le_card hsub
      omega
    omega
  have hzeta_eq : zetaAbsAsc P m = z m := by
    rw [zetaAbsAsc_def]; split_ifs with hcond
    · exact (by congr 1; exact hidxm_eq.symm
        : L[m - 1]'(by omega) = L[idxFn m]'(hidxFn_lt m hm_mem)).trans (hidxFn_val m hm_mem)
    · exfalso; exact hcond ⟨hm, hlen⟩
  have hmem_m := hz_mem m hm_mem; rw [← hzeta_eq, asympIntervalJ_def, Set.mem_ofPred_eq] at hmem_m
  rw [Real.dist_eq]; simpa only [sub_zero, Int.ofNat_zero, Real.rpow_natCast] using
    lt_of_lt_of_le hmem_m (le_trans (min_le_left _ _) (half_lt_self hδ_m).le)

/-- **Theorem 1.2** (`\label{thchi}`, rightmost zeros `\eqref{rmzi}`): assume `|v| + u < 0`. Then
for every `j ≥ 1`,
`lim_{n → ∞} ζ_{n, j} / ((j / (u - j + 1)) ((u + v - 2j + 2) / (u + v - 2j))^n) = 1`. -/
theorem tendsto_rightmostZero_shiftedGkpSeq {v u : ℝ} (h : |v| + u < 0) {j : ℕ} (hj : 1 ≤ j) :
    Filter.Tendsto
      (fun n ↦ rightmostZero (shiftedGkpSeq v u n) j /
        (((j : ℝ) / (u - (j : ℝ) + 1)) *
          ((u + v - 2 * (j : ℝ) + 2) / (u + v - 2 * (j : ℝ))) ^ n))
      Filter.atTop (nhds 1) := by
  have hu : u < 0 := by have := abs_nonneg v; linarith
  have hvu : v + u < 0 := by have := le_abs_self v; linarith
  let F : ℕ → ℝ := fun k ↦ Ring.choose (-u + (k : ℝ) - 1) k
  let G : ℕ → ℝ := fun k ↦ -u - v + 2 * (k : ℝ)
  let τ : ℕ → ℕ → ℝ := fun k n ↦ (-1 : ℝ) ^ n * (shiftedGkpSeq v u n).coeff k / (F k * G k ^ n)
  have hF_pos : ∀ k, 0 < F k := fun k ↦ ringChoose_neg_sub_one_pos hu k
  have hF_ne : ∀ k, F k ≠ 0 := fun k ↦ (hF_pos k).ne'; have hG_pos : ∀ k, 0 < G k := fun k ↦ by
    dsimp only [G]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hG_lc : ∀ k ≥ 1, G (k - 1) * G (k + 1) < G k ^ 2 := fun k hk ↦ by
    dsimp only [G]; rw [Nat.cast_sub hk]; push_cast; nlinarith
  have hτ_bound : ∀ n k, k ≤ n → |τ k n| ≤ 1 := fun n k hk ↦ by
    have hb := (coeff_shiftedGkpSeq_ratio_bounds hu hvu hk).2
    have hpos := coeff_shiftedGkpSeq_signed_pos hu hvu hk
    rwa [abs_of_nonneg (div_nonneg hpos.le (mul_nonneg (hF_pos k).le (pow_nonneg (hG_pos k).le n)))]
  have hτ_lim : ∀ k, Filter.Tendsto (fun n ↦ τ k n) Filter.atTop (nhds 1) := fun k ↦ by
    simpa only [τ, F, G, coeff_shiftedGkpSeq_div_eq_signed] using
      tendsto_coeff_shiftedGkpSeq_div hu hvu k
  have hasymp_eq : ∀ n : ℕ, (-1 : ℝ) ^ n • shiftedGkpSeq v u n = asympPoly F G 0 τ n := fun n ↦ by
    rw [asympPoly_def]; ext k; rw [← Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Algebra.smul_def, ← C_eq_algebraMap, coeff_C_mul,
      coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range,
      Nat.lt_succ_iff, sub_zero, Real.rpow_natCast]
    split_ifs with hkn
    · dsimp only [τ]
      have hd : F k * G k ^ n ≠ 0 := mul_ne_zero (hF_ne k) (pow_ne_zero n (hG_pos k).ne')
      rw [mul_div_cancel₀ _ hd]
    · rw [coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_shiftedGkpSeq_le v u n) (Nat.not_le.mp hkn)), mul_zero]
  have hscale : ∀ n : ℕ, -(F (j - 1) / F j) * (G (j - 1) / G j) ^ ((n : ℝ) - 0) =
      ((j : ℝ) / (u - (j : ℝ) + 1)) * ((u + v - 2 * (j : ℝ) + 2) / (u + v - 2 * (j : ℝ))) ^ n := by
    intro n; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp only [Nat.succ_sub_one, sub_zero, Real.rpow_natCast]
    have hc := choose_neg_sub_one_succ u m; have hF1_ne : F (m + 1) ≠ 0 := hF_ne (m + 1)
    have hF_ratio : -(F m / F (m + 1)) = ((m + 1 : ℕ) : ℝ) / (u - ((m + 1 : ℕ) : ℝ) + 1) := by
      have hum_ne' : u - ((m : ℝ) + 1) + 1 ≠ 0 := by linarith
      dsimp only [F] at hc hF1_ne ⊢; push_cast at hc hF1_ne ⊢
      field_simp [hF1_ne, hum_ne']; linarith
    have hG_ratio : G m / G (m + 1) =
        (u + v - 2 * ((m + 1 : ℕ) : ℝ) + 2) / (u + v - 2 * ((m + 1 : ℕ) : ℝ)) := by
      dsimp only [G]; have hm1 : (0 : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_nonneg _
      have hGm1_ne : -u - v + 2 * ((m + 1 : ℕ) : ℝ) ≠ 0 := by linarith
      have huv_ne : u + v - 2 * ((m + 1 : ℕ) : ℝ) ≠ 0 := by linarith
      push_cast at hGm1_ne huv_ne ⊢; field_simp [hGm1_ne, huv_ne]; ring
    rw [hF_ratio, hG_ratio]
  obtain ⟨M, hM⟩ := exists_nat_ge (-u)
  have hF_bd : ∀ k, |F k| ≤ (2 : ℝ) ^ M * (2 : ℝ) ^ k := fun k ↦ by
    rw [abs_of_pos (hF_pos k)]; have hchoose : F k ≤ ((M + k).choose k : ℝ) := by
      rw [← Ring.choose_natCast (R := ℝ)]; induction k with
      | zero => simp [F]
      | succ k ih =>
        have hc := choose_neg_sub_one_succ u k
        have hcM := Ring.choose_add_smul_choose (((M + k : ℕ) : ℝ)) k 1
        simp only [Nat.choose_one_right, Nat.cast_one, nsmul_eq_mul, Ring.choose_one_right] at hcM
        rw [show (((M + k : ℕ) : ℝ)) + 1 = (((M + (k + 1) : ℕ) : ℝ)) by push_cast; ring] at hcM
        dsimp only [F] at hc ih ⊢; have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hF0 : 0 < Ring.choose (-u + (k : ℝ) - 1) k := hF_pos k
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        push_cast at hc hcM ih ⊢; nlinarith
    calc F k ≤ ((M + k).choose k : ℝ) := hchoose
      _ ≤ ((2 ^ (M + k) : ℕ) : ℝ) := by exact_mod_cast Nat.choose_le_two_pow (M + k) k
      _ = (2 : ℝ) ^ M * (2 : ℝ) ^ k := by push_cast; rw [pow_add]
  have hzeta_lim := tendsto_asympPoly_zero_ratio_of_exp_bound hF_ne (by positivity) hF_bd hG_pos
    (fun k ↦ by simp only [G, Nat.cast_zero, mul_zero, add_zero]; linarith)
    hG_lc hτ_bound hτ_lim hj
  have hzeta_smul : ∀ n : ℕ, zetaAbsAsc (asympPoly F G 0 τ n) j =
      zetaAbsAsc (shiftedGkpSeq v u n) j := fun n ↦ by
    rw [← hasymp_eq n]; simp only [zetaAbsAsc_def, absAscZeros_def, Algebra.smul_def,
      ← C_eq_algebraMap, roots_C_mul _ (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0))]; rfl
  refine hzeta_lim.congr' ((Filter.eventually_ge_atTop j).mono fun n hjn ↦ ?_)
  dsimp only; rw [hzeta_smul n, hscale n, rightmostZero_shiftedGkpSeq_eq_zetaAbsAsc h hj hjn]

/-- **Theorem 1.2** (`\label{thchi}`, leftmost zeros `\eqref{lmzi}`): assume `|v| + u < 0`. Then
for every `j ≥ 1`, the `j`-th smallest real zero `ζ_{n, n - j + 1}` satisfies
`lim_{n → ∞} ζ_{n, n - j + 1} / (-1 - (j / (u - j + 1)) ((u - v - 2j + 2) / (u - v - 2j))^n) = 1`.
-/
theorem tendsto_leftmostZero_shiftedGkpSeq {v u : ℝ} (h : |v| + u < 0) {j : ℕ} (hj : 1 ≤ j) :
    Filter.Tendsto
      (fun n ↦ nthAscZero (shiftedGkpSeq v u n) (j - 1) /
        (-1 - ((j : ℝ) / (u - (j : ℝ) + 1)) *
          ((u - v - 2 * (j : ℝ) + 2) / (u - v - 2 * (j : ℝ))) ^ n))
      Filter.atTop (nhds 1) := by
  have hneg : |-v| + u < 0 := by rwa [abs_neg]
  have hu : u < 0 := by have := abs_nonneg v; linarith
  have huv_neg : u - v < 0 := by have := neg_le_abs v; linarith
  have hrm := tendsto_rightmostZero_shiftedGkpSeq hneg hj
  have hsymm_zero : ∀ n ≥ j, nthAscZero (shiftedGkpSeq v u n) (j - 1) =
      -1 - rightmostZero (shiftedGkpSeq (-v) u n) j := by
    intro n hjn; let P : ℝ[X] := shiftedGkpSeq v u n; let Q : ℝ[X] := shiftedGkpSeq (-v) u n
    obtain ⟨_, hcardP, _⟩ := shiftedGkpSeq_allRealSimpleZeros_Ioo h (le_trans hj hjn)
    obtain ⟨_, hcardQ, _⟩ := shiftedGkpSeq_allRealSimpleZeros_Ioo hneg (le_trans hj hjn)
    have hP_ne := shiftedGkpSeq_ne_zero_of_abs_add_lt h n
    have hQ_ne := shiftedGkpSeq_ne_zero_of_abs_add_lt hneg n
    have hsetQ : realZeroSet Q = (realZeroSet P).image (fun x ↦ -1 - x) := by
      ext y; rw [mem_realZeroSet_iff hQ_ne, Finset.mem_image]
      refine ⟨fun hy ↦ ⟨-1 - y, (mem_realZeroSet_iff hP_ne).mpr (by
        rw [eval_shiftedGkpSeq_reflection, show -1 - (-1 - y) = y by ring, hy, mul_zero]),
        by ring⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
      rw [← hxy]; rw [mem_realZeroSet_iff hP_ne, eval_shiftedGkpSeq_reflection] at hx
      exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero n (by norm_num))
    let E_P : Fin n ↪o ℝ := (realZeroSet P).orderEmbOfFin hcardP
    let E_Q : Fin n ↪o ℝ := (realZeroSet Q).orderEmbOfFin hcardQ
    let f_rev : Fin n → ℝ := fun i ↦ -1 - E_P ⟨n - 1 - i.1, by omega⟩
    have hf_rev_sm : StrictMono f_rev := fun i₁ i₂ hij ↦ sub_lt_sub_left
      (E_P.strictMono (Fin.mk_lt_mk.mpr (show n - 1 - i₂.1 < n - 1 - i₁.1 by omega))) (-1)
    have hrange_eq : Set.range E_Q = Set.range f_rev := by
      rw [range_orderEmbOfFin (realZeroSet Q) hcardQ, hsetQ, Finset.coe_image,
        ← range_orderEmbOfFin (realZeroSet P) hcardP]
      refine Set.ext fun y ↦ ?_; simp only [Set.mem_image, Set.mem_range, f_rev]; refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨⟨n - 1 - k.1, by omega⟩,
          by congr 1; exact DFunLike.congr_arg E_P (Fin.ext (by dsimp; omega))⟩
      · rintro ⟨i, rfl⟩; exact ⟨E_P ⟨n - 1 - i.1, by omega⟩, ⟨⟨n - 1 - i.1, by omega⟩, rfl⟩, rfl⟩
    have hEQ_fun : (E_Q : Fin n → ℝ) = f_rev :=
      (E_Q.strictMono.range_inj_of_wellFoundedLT hf_rev_sm).mp hrange_eq
    have hcn : (realZeroSet Q).card = n := hcardQ; have hcp : (realZeroSet P).card = n := hcardP
    rw [nthAscZero_def, rightmostZero_def]; split_ifs with h1 h2 h3
    · have hEQ : E_Q ⟨(realZeroSet Q).card - j, by omega⟩ =
          -1 - E_P ⟨n - 1 - ((realZeroSet Q).card - j), by omega⟩ := congrFun hEQ_fun _
      dsimp only [E_P, E_Q] at hEQ
      have hidx_eq : ((realZeroSet P).orderEmbOfFin hcardP)
            ⟨n - 1 - ((realZeroSet Q).card - j), by omega⟩ =
          ((realZeroSet P).orderEmbOfFin hcardP) ⟨j - 1, by omega⟩ :=
        DFunLike.congr_arg _ (Fin.ext (by dsimp; omega))
      dsimp only [P, Q] at hEQ hidx_eq
      change ((realZeroSet (shiftedGkpSeq v u n)).orderEmbOfFin hcardP) ⟨j - 1, by omega⟩ =
        -1 - ((realZeroSet (shiftedGkpSeq (-v) u n)).orderEmbOfFin hcardQ)
          ⟨(realZeroSet (shiftedGkpSeq (-v) u n)).card - j, by omega⟩
      rw [hEQ, hidx_eq, sub_sub_cancel]
    · exact absurd ⟨hj, by omega⟩ h2
    · exact absurd (by omega) h1
    · exact absurd (by omega) h1
  let b : ℕ → ℝ := fun n ↦
    ((j : ℝ) / (u - (j : ℝ) + 1)) * ((u - v - 2 * (j : ℝ) + 2) / (u - v - 2 * (j : ℝ))) ^ n
  have hj_ge1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hden_neg : u - v - 2 * (j : ℝ) < 0 := by linarith
  have hb_zero : Filter.Tendsto b Filter.atTop (nhds 0) := by
    simpa [b] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos_of_neg_of_neg (by linarith) hden_neg).le
        ((div_lt_one_of_neg hden_neg).mpr (by linarith))).const_mul ((j : ℝ) / (u - (j : ℝ) + 1))
  have hb_ne : ∀ n : ℕ, b n ≠ 0 := fun n ↦ by
    dsimp only [b]; exact mul_ne_zero (div_ne_zero (by positivity) (by linarith))
      (pow_ne_zero n (div_ne_zero (by linarith) (by linarith)))
  have hb_ne_neg_one : ∀ᶠ n : ℕ in Filter.atTop, 1 + b n ≠ 0 :=
    (hb_zero.eventually (eventually_ne_nhds (by norm_num : (0 : ℝ) ≠ -1))).mono fun _ hn h0 ↦
      hn (by linarith)
  have hcomb : Filter.Tendsto
      (fun n ↦ (1 + (rightmostZero (shiftedGkpSeq (-v) u n) j / b n) * b n) / (1 + b n))
      Filter.atTop (nhds ((1 + 1 * 0) / (1 + 0))) :=
    (tendsto_const_nhds.add (hrm.mul hb_zero)).div (tendsto_const_nhds.add hb_zero) (by norm_num)
  rw [show ((1 + 1 * 0) / (1 + 0) : ℝ) = 1 by norm_num] at hcomb
  refine hcomb.congr'
    (((Filter.eventually_ge_atTop j).and hb_ne_neg_one).mono fun n ⟨hjn, h1b⟩ ↦ ?_)
  dsimp only; rw [hsymm_zero n hjn]
  change (1 + (rightmostZero (shiftedGkpSeq (-v) u n) j / b n) * b n) / (1 + b n) =
    (-1 - rightmostZero (shiftedGkpSeq (-v) u n) j) / (-1 - b n)
  rw [div_mul_cancel₀ _ (hb_ne n), show -1 - b n = -(1 + b n) by ring]; field_simp [h1b]; ring

end Theorem12ZeroAsymptotics

end Papers.arxiv_2607_06578
