module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Peralta, "Rational arrival processes
   with strictly positive densities need not be Markovian", arXiv:2603.28047 (v1),
   https://arxiv.org/abs/2603.28047. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28047.Defs
public import Papers.arxiv_2603_28047.DensityAndNormalisation

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Strict Positivity of Joint Densities and Dominant Spectrum of the Counterexample

Formalizes the Abel-summation positivity estimate, the resulting RAP
validity and strict positivity corollaries, and the dominant real eigenvalue analysis for
`G₀ = diag(-1, -2, -2)` from Oscar Peralta,
*"Rational arrival processes with strictly positive densities need not be Markovian"*,
`arXiv:2603.28047v1` (Section 3). All results use only standard Lean axioms.
-/

namespace Papers.arxiv_2603_28047

open scoped Matrix Topology
open Filter

public section

/-! ### 1. Strict positivity of joint densities -/

/-- The explicit positivity threshold `M(φ) = √2 (2 + 1 / sin(φ / 2))` is strictly positive for
`φ ∈ (0, π)`. -/
theorem positivityBound_pos {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi) :
    0 < positivityBound φ := by
  have hsin : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [positivityBound_def]
  positivity

/-- Identification `(x, y) ↦ x + i y` of `ℝ²` with `ℂ`. -/
private noncomputable def toComplexVec (v : Fin 2 → ℝ) : ℂ :=
  (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

private theorem toComplexVec_rotMat (φ : ℝ) (v : Fin 2 → ℝ) :
    toComplexVec (rotMat φ *ᵥ v) = Complex.exp ((φ : ℂ) * Complex.I) * toComplexVec v := by
  simp only [toComplexVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotMat_apply_zero_zero,
    rotMat_apply_zero_one, rotMat_apply_one_zero, rotMat_apply_one_one, Complex.exp_ofReal_mul_I]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem toComplexVec_rotMat_pow (φ : ℝ) (n : ℕ) (v : Fin 2 → ℝ) :
    toComplexVec ((rotMat φ ^ n) *ᵥ v) =
      Complex.exp ((φ : ℂ) * Complex.I) ^ n * toComplexVec v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, toComplexVec_rotMat, ih, pow_succ']
    ring

private theorem abs_apply_zero_le_norm_toComplexVec (v : Fin 2 → ℝ) :
    |v 0| ≤ ‖toComplexVec v‖ := by
  have hre : (toComplexVec v).re = v 0 := by simp [toComplexVec]
  rw [← hre]
  exact Complex.abs_re_le_norm (toComplexVec v)

private theorem norm_one_add_I : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  norm_num

private theorem norm_one_sub_exp_mul_I {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi) :
    ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖ = 2 * Real.sin (φ / 2) := by
  have hhalf :
      (φ : ℂ) * Complex.I = ((φ / 2 : ℝ) : ℂ) * Complex.I + ((φ / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hfactor :
      1 - Complex.exp ((φ : ℂ) * Complex.I) =
        Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (-(((φ / 2 : ℝ) : ℂ) * Complex.I)) -
            Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, ← Complex.exp_add, ← hhalf]
  have hdiff :
      Complex.exp (-(((φ / 2 : ℝ) : ℂ) * Complex.I)) -
          Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) =
        ((-2 * Real.sin (φ / 2) : ℝ) : ℂ) * Complex.I := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hsin : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [hfactor, hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
    Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hsin]

private theorem abs_rotMat_pow_onesVec_zero_le (φ : ℝ) (n : ℕ) :
    |((rotMat φ ^ n) *ᵥ onesVec (Fin 2)) 0| ≤ Real.sqrt 2 := by
  calc |((rotMat φ ^ n) *ᵥ onesVec (Fin 2)) 0|
      ≤ ‖toComplexVec ((rotMat φ ^ n) *ᵥ onesVec (Fin 2))‖ :=
        abs_apply_zero_le_norm_toComplexVec _
    _ = ‖Complex.exp ((φ : ℂ) * Complex.I) ^ n * toComplexVec (onesVec (Fin 2))‖ := by
        rw [toComplexVec_rotMat_pow]
    _ = ‖Complex.exp ((φ : ℂ) * Complex.I)‖ ^ n * ‖(1 : ℂ) + Complex.I‖ := by
        rw [norm_mul, norm_pow]
        congr 2
        simp [toComplexVec]
    _ = Real.sqrt 2 := by
        rw [Complex.norm_exp_ofReal_mul_I, one_pow, one_mul, norm_one_add_I]

private theorem abs_geom_sum_rotMat_onesVec_zero_le {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi)
    (m : ℕ) :
    |((∑ l ∈ Finset.range m, rotMat φ ^ l) *ᵥ onesVec (Fin 2)) 0| ≤
      Real.sqrt 2 / Real.sin (φ / 2) := by
  have hsin : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsum_vec :
      toComplexVec ((∑ l ∈ Finset.range m, rotMat φ ^ l) *ᵥ onesVec (Fin 2)) =
        (∑ l ∈ Finset.range m, Complex.exp ((φ : ℂ) * Complex.I) ^ l) *
          toComplexVec (onesVec (Fin 2)) := by
    rw [Matrix.sum_mulVec]
    simp only [toComplexVec, Finset.sum_apply, Complex.ofReal_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simpa [toComplexVec] using toComplexVec_rotMat_pow φ l (onesVec (Fin 2))
  set z : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have h1z : ‖1 - z‖ = 2 * Real.sin (φ / 2) := norm_one_sub_exp_mul_I hφ0 hφπ
  have hgeom : (∑ l ∈ Finset.range m, z ^ l) * (1 - z) = 1 - z ^ m := by
    calc (∑ l ∈ Finset.range m, z ^ l) * (1 - z)
        = -((∑ l ∈ Finset.range m, z ^ l) * (z - 1)) := by ring
      _ = -(z ^ m - 1) := by rw [geom_sum_mul]
      _ = 1 - z ^ m := by ring
  have hgeom_norm : ‖∑ l ∈ Finset.range m, z ^ l‖ ≤ 1 / Real.sin (φ / 2) := by
    have hmul : ‖∑ l ∈ Finset.range m, z ^ l‖ * (2 * Real.sin (φ / 2)) ≤ 2 := by
      rw [← h1z, ← norm_mul, hgeom]
      calc ‖1 - z ^ m‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ m‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, norm_pow, hz_norm, one_pow]; norm_num
    rw [le_div_iff₀ hsin]
    linarith
  have h1I : ‖toComplexVec (onesVec (Fin 2))‖ = Real.sqrt 2 := by
    simpa [toComplexVec] using norm_one_add_I
  calc |((∑ l ∈ Finset.range m, rotMat φ ^ l) *ᵥ onesVec (Fin 2)) 0|
      ≤ ‖toComplexVec ((∑ l ∈ Finset.range m, rotMat φ ^ l) *ᵥ onesVec (Fin 2))‖ :=
        abs_apply_zero_le_norm_toComplexVec _
    _ = ‖∑ l ∈ Finset.range m, z ^ l‖ * Real.sqrt 2 := by
        rw [hsum_vec, norm_mul, h1I]
    _ ≤ (1 / Real.sin (φ / 2)) * Real.sqrt 2 :=
        mul_le_mul_of_nonneg_right hgeom_norm (Real.sqrt_nonneg _)
    _ = Real.sqrt 2 / Real.sin (φ / 2) := by ring

/-- Oscillatory coefficient `w_j` in the Abel-summation estimate. -/
private noncomputable def oscCoeff (φ : ℝ) (k j : ℕ) : ℝ :=
  if j = k then
    2 * (rotMat φ ^ (k - 1) *ᵥ onesVec (Fin 2)) 0
  else
    (((2 : ℝ) • (rotMat φ ^ (j - 1)) - rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0

/-- Partial sum `W_m = ∑_{j=1}^m w_j` in the Abel-summation estimate. -/
private noncomputable def oscPartialSum (φ : ℝ) (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, oscCoeff φ k j

private theorem oscPartialSum_lt_formula (φ : ℝ) {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) :
    oscPartialSum φ k m =
      (((1 : Matrix (Fin 2) (Fin 2) ℝ) - rotMat φ ^ m +
          ∑ l ∈ Finset.range m, rotMat φ ^ l) *ᵥ onesVec (Fin 2)) 0 := by
  induction m, hm1 using Nat.le_induction with
  | base =>
    simp only [oscPartialSum, Finset.Icc_self, Finset.sum_singleton, oscCoeff,
      show (1 : ℕ) ≠ k by omega, ↓reduceIte, Nat.sub_self, pow_zero, pow_one,
      Finset.range_one]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · ring
    · ring
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    simp only [oscPartialSum] at ih ⊢
    rw [hIcc, Finset.sum_insert hnotmem, add_comm, ih (by omega)]
    simp only [oscCoeff, show m + 1 ≠ k by omega, ↓reduceIte, Nat.add_sub_cancel,
      Finset.sum_range_succ]
    rw [← Pi.add_apply, ← Matrix.add_mulVec]
    congr 1
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

private theorem oscPartialSum_eq_formula (φ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    oscPartialSum φ k k =
      (((1 : Matrix (Fin 2) (Fin 2) ℝ) +
          ∑ l ∈ Finset.range k, rotMat φ ^ l) *ᵥ onesVec (Fin 2)) 0 := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · simp [oscPartialSum, oscCoeff, Matrix.add_mulVec]
    ring
  · have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
    have hprev := oscPartialSum_lt_formula φ (k := k) (m := k - 1) (by omega) (by omega)
    simp only [oscPartialSum] at hprev ⊢
    rw [hIcc, Finset.sum_insert hnotmem, add_comm, hprev]
    simp only [oscCoeff, ↓reduceIte]
    have hrange : Finset.range k = insert (k - 1) (Finset.range (k - 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
    have hnotmem_r : k - 1 ∉ Finset.range (k - 1) := by simp
    rw [hrange, Finset.sum_insert hnotmem_r, ← smul_eq_mul, ← Pi.smul_apply,
      ← Matrix.smul_mulVec, ← Pi.add_apply, ← Matrix.add_mulVec]
    congr 1
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

private theorem abs_oscPartialSum_le {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi)
    {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    |oscPartialSum φ k m| ≤ positivityBound φ := by
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h1 : |((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ onesVec (Fin 2)) 0| = 1 := by
    simp
  have hdiv : Real.sqrt 2 / Real.sin (φ / 2) = Real.sqrt 2 * (1 / Real.sin (φ / 2)) := by ring
  rcases Nat.lt_or_eq_of_le hmk with hlt | rfl
  · rw [oscPartialSum_lt_formula φ hm1 hlt, Matrix.add_mulVec, Matrix.sub_mulVec,
      Pi.add_apply, Pi.sub_apply]
    calc |((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ onesVec (Fin 2)) 0 -
            ((rotMat φ ^ m) *ᵥ onesVec (Fin 2)) 0 +
            ((∑ l ∈ Finset.range m, rotMat φ ^ l) *ᵥ onesVec (Fin 2)) 0|
        ≤ |((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ onesVec (Fin 2)) 0 -
            ((rotMat φ ^ m) *ᵥ onesVec (Fin 2)) 0| +
            |((∑ l ∈ Finset.range m, rotMat φ ^ l) *ᵥ onesVec (Fin 2)) 0| := abs_add_le _ _
      _ ≤ (|((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ onesVec (Fin 2)) 0| +
            |((rotMat φ ^ m) *ᵥ onesVec (Fin 2)) 0|) +
            |((∑ l ∈ Finset.range m, rotMat φ ^ l) *ᵥ onesVec (Fin 2)) 0| := by
          gcongr
          exact abs_sub _ _
      _ ≤ (1 + Real.sqrt 2) + Real.sqrt 2 / Real.sin (φ / 2) := by
          rw [h1]
          gcongr
          · exact abs_rotMat_pow_onesVec_zero_le φ m
          · exact abs_geom_sum_rotMat_onesVec_zero_le hφ0 hφπ m
      _ ≤ positivityBound φ := by
          rw [positivityBound_def]
          linarith [hdiv]
  · rw [oscPartialSum_eq_formula φ hm1, Matrix.add_mulVec, Pi.add_apply]
    calc |((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ onesVec (Fin 2)) 0 +
            ((∑ l ∈ Finset.range m, rotMat φ ^ l) *ᵥ onesVec (Fin 2)) 0|
        ≤ |((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ onesVec (Fin 2)) 0| +
            |((∑ l ∈ Finset.range m, rotMat φ ^ l) *ᵥ onesVec (Fin 2)) 0| := abs_add_le _ _
      _ ≤ 1 + Real.sqrt 2 / Real.sin (φ / 2) := by
          rw [h1]
          gcongr
          exact abs_geom_sum_rotMat_onesVec_zero_le hφ0 hφπ m
      _ ≤ positivityBound φ := by
          rw [positivityBound_def]
          linarith [hdiv]

private theorem abel_summation_Icc (a w : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ j ∈ Finset.Icc 1 k, a j * w j) =
      (∑ j ∈ Finset.Ico 1 k, (∑ r ∈ Finset.Icc 1 j, w r) * (a j - a (j + 1))) +
        (∑ r ∈ Finset.Icc 1 k, w r) * a k := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [mul_comm]
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    nth_rw 1 [hIcc]
    rw [Finset.sum_insert (by simp), add_comm, ih, hIco, Finset.sum_insert (by simp),
      hIcc, Finset.sum_insert (by simp)]
    ring

private theorem telescope_Ico (a : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ j ∈ Finset.Ico 1 k, (a j - a (j + 1))) + a k = a 1 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    linarith

/-- Strict positivity of `k`-fold joint densities: whenever
`φ ∈ (0, π)` and `0 < ε < (M(φ) + 1)⁻¹`, all joint densities `f_k(t₁, …, t_k)` are strictly
positive on `[0, ∞)^k`. -/
theorem jointDensity_counterexample_pos {φ ε : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi)
    (hε0 : 0 < ε) (hε_hi : ε < 1 / (positivityBound φ + 1))
    {k : ℕ} (hk : 1 ≤ k) {t : Fin k → ℝ} (ht : ∀ i, 0 ≤ t i) :
    0 < jointDensity (counterexampleRep φ ε) t := by
  rw [jointDensity_counterexample φ ε hk t]
  let a : ℕ → ℝ := fun j ↦ Real.exp (-prefixTime t j)
  have hsum_eq :
      (∑ j ∈ Finset.Ico 1 k,
          Real.exp (-prefixTime t j) *
            (((2 : ℝ) • (rotMat φ ^ (j - 1)) - rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0) +
        2 * Real.exp (-prefixTime t k) * (rotMat φ ^ (k - 1) *ᵥ onesVec (Fin 2)) 0 =
      ∑ j ∈ Finset.Icc 1 k, a j * oscCoeff φ k j := by
    have hIcc : Finset.Icc 1 k = insert k (Finset.Ico 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]
    have hpart1 :
        (∑ j ∈ Finset.Ico 1 k,
            Real.exp (-prefixTime t j) *
              (((2 : ℝ) • (rotMat φ ^ (j - 1)) - rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0) =
          ∑ j ∈ Finset.Ico 1 k, a j * oscCoeff φ k j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Ico] at hj
      simp [a, oscCoeff, show j ≠ k by omega]
    have hpart2 :
        2 * Real.exp (-prefixTime t k) * (rotMat φ ^ (k - 1) *ᵥ onesVec (Fin 2)) 0 =
          a k * oscCoeff φ k k := by
      simp [a, oscCoeff]
      ring
    rw [hpart1, hpart2]
  have habs_sum : |∑ j ∈ Finset.Icc 1 k, a j * oscCoeff φ k j| ≤ positivityBound φ := by
    rw [abel_summation_Icc a (oscCoeff φ k) hk]
    have hM : 0 < positivityBound φ := positivityBound_pos hφ0 hφπ
    have hdiff_nonneg (j : ℕ) : 0 ≤ a j - a (j + 1) := by
      simp only [a, sub_nonneg, Real.exp_le_exp, neg_le_neg_iff]
      exact prefixTime_monotone t ht (Nat.le_succ j)
    have hak_nonneg : 0 ≤ a k := Real.exp_nonneg _
    have ha1_le : a 1 ≤ 1 := by
      simp only [a, Real.exp_le_one_iff, Right.neg_nonpos_iff]
      exact prefixTime_nonneg t ht 1
    calc |(∑ j ∈ Finset.Ico 1 k, oscPartialSum φ k j * (a j - a (j + 1))) +
            oscPartialSum φ k k * a k|
        ≤ |∑ j ∈ Finset.Ico 1 k, oscPartialSum φ k j * (a j - a (j + 1))| +
            |oscPartialSum φ k k * a k| := abs_add_le _ _
      _ ≤ (∑ j ∈ Finset.Ico 1 k, |oscPartialSum φ k j * (a j - a (j + 1))|) +
            |oscPartialSum φ k k * a k| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (∑ j ∈ Finset.Ico 1 k, positivityBound φ * (a j - a (j + 1))) +
            positivityBound φ * a k := by
          gcongr with j hj
          · simp only [Finset.mem_Ico] at hj
            rw [abs_mul, abs_of_nonneg (hdiff_nonneg j)]
            exact mul_le_mul_of_nonneg_right (abs_oscPartialSum_le hφ0 hφπ hj.1 (by omega))
              (hdiff_nonneg j)
          · rw [abs_mul, abs_of_nonneg hak_nonneg]
            exact mul_le_mul_of_nonneg_right (abs_oscPartialSum_le hφ0 hφπ hk le_rfl) hak_nonneg
      _ = positivityBound φ * ((∑ j ∈ Finset.Ico 1 k, (a j - a (j + 1))) + a k) := by
          rw [← Finset.mul_sum, ← mul_add]
      _ = positivityBound φ * a 1 := by rw [telescope_Ico a hk]
      _ ≤ positivityBound φ * 1 := mul_le_mul_of_nonneg_left ha1_le hM.le
      _ = positivityBound φ := mul_one _
  rw [hsum_eq]
  have hlower : -positivityBound φ ≤ ∑ j ∈ Finset.Icc 1 k, a j * oscCoeff φ k j :=
    (abs_le.mp habs_sum).1
  have hMpos : 0 < positivityBound φ + 1 := by linarith [positivityBound_pos hφ0 hφπ]
  have hε_bound : ε * (positivityBound φ + 1) < 1 := (lt_div_iff₀ hMpos).mp hε_hi
  have hbracket : 0 < 1 - ε + ε * ∑ j ∈ Finset.Icc 1 k, a j * oscCoeff φ k j := by
    nlinarith
  exact mul_pos (Real.exp_pos _) hbracket

/-- Existential form of the positivity threshold: for every
`φ ∈ (0, π)`, there exists `M > 0` such that all `k`-fold joint densities are strictly positive
on `[0, ∞)^k` whenever `0 < ε < (M + 1)⁻¹`. -/
theorem exists_positivity_bound {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / (M + 1) →
        ∀ {k : ℕ}, 1 ≤ k → ∀ {t : Fin k → ℝ}, (∀ i, 0 ≤ t i) →
          0 < jointDensity (counterexampleRep φ ε) t :=
  ⟨positivityBound φ, positivityBound_pos hφ0 hφπ, fun {_} hε0 hε_hi {_} hk {_} ht ↦
    jointDensity_counterexample_pos hφ0 hφπ hε0 hε_hi hk ht⟩

/-- Corollary of `\label{prop:positivity}`: `counterexampleRep φ ε` is a valid RAP. -/
theorem counterexampleRep_isRationalArrival {φ ε : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi)
    (hε0 : 0 < ε) (hε_hi : ε < 1 / (positivityBound φ + 1)) :
    IsRationalArrival (counterexampleRep φ ε) :=
  (ProbabilityTheory.isRationalArrival_def _).mpr fun _ hk _ ht ↦
    (jointDensity_counterexample_pos hφ0 hφπ hε0 hε_hi hk ht).le

/-- Corollary of `\label{prop:positivity}`: `counterexampleRep φ ε` has strictly positive joint
densities on `(0, ∞)^k` for every `k ≥ 1`. -/
theorem counterexampleRep_hasStrictlyPositiveDensities {φ ε : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi)
    (hε0 : 0 < ε) (hε_hi : ε < 1 / (positivityBound φ + 1)) :
    HasStrictlyPositiveDensities (counterexampleRep φ ε) :=
  (ProbabilityTheory.hasStrictlyPositiveDensities_def _).mpr fun _ hk _ ht ↦
    jointDensity_counterexample_pos hφ0 hφπ hε0 hε_hi hk (fun i ↦ (ht i).le)

/-! ### 2. Dominant-eigenvalue implications and spectrum of `G₀` -/

/-- Characteristic polynomial of `G₀ = diag(-1, -2, -2)`. -/
theorem counterexampleG0_charpoly :
    counterexampleG0.charpoly =
      (Polynomial.X - Polynomial.C (-1)) * (Polynomial.X - Polynomial.C (-2)) ^ 2 := by
  rw [counterexampleG0_def, Matrix.charpoly_diagonal, Fin.prod_univ_three]
  simp [pow_two, mul_assoc]

private theorem counterexampleG0_map_complex_charpoly :
    (counterexampleG0.map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (-1)) * (Polynomial.X - Polynomial.C (-2)) ^ 2 := by
  have hdiag : counterexampleG0.map Complex.ofReal = Matrix.diagonal ![(-1 : ℂ), -2, -2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, Matrix.charpoly_diagonal, Fin.prod_univ_three]
  simp [pow_two, mul_assoc]

/-- A simple strictly dominant real eigenvalue is in particular a unique strictly dominant real
eigenvalue. -/
theorem HasSimpleDominantRealEigenvalue.to_hasUniqueDominantRealEigenvalue
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G₀ : Matrix ι ι ℝ}
    (h : HasSimpleDominantRealEigenvalue G₀) :
    HasUniqueDominantRealEigenvalue G₀ := by
  rw [hasSimpleDominantRealEigenvalue_def] at h
  rw [hasUniqueDominantRealEigenvalue_def]
  rcases h with ⟨r, hr, _, hlt⟩
  exact ⟨r, hr, hlt⟩

/-- A unique strictly dominant real eigenvalue is in particular a unique real eigenvalue of maximal
real part. -/
theorem HasUniqueDominantRealEigenvalue.to_hasUniqueRealMaxEigenvalue
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G₀ : Matrix ι ι ℝ}
    (h : HasUniqueDominantRealEigenvalue G₀) :
    HasUniqueRealMaxEigenvalue G₀ := by
  rw [hasUniqueDominantRealEigenvalue_def] at h
  rw [hasUniqueRealMaxEigenvalue_def]
  rcases h with ⟨r, hr, hlt⟩
  refine ⟨r, hr, ?_, ?_⟩
  · intro μ hμ
    by_cases hμr : μ = (r : ℂ)
    · simp [hμr]
    · exact (hlt μ hμ hμr).le
  · intro s hs hmax
    by_contra hsr
    have hsc : (s : ℂ) ≠ (r : ℂ) := fun hEq ↦ hsr (Complex.ofReal_injective hEq)
    have hlt_sr : s < r := by simpa using hlt (s : ℂ) hs hsc
    have hle_rs : r ≤ s := by simpa using hmax (r : ℂ) hr
    linarith

/-- `-1` is a simple eigenvalue of `G₀ = diag(-1, -2, -2)` strictly dominating every other
complex eigenvalue in real part. -/
theorem counterexampleG0_neg_one_dominant :
    ((-1 : ℝ) : ℂ) ∈ spectrum ℂ (counterexampleG0.map Complex.ofReal) ∧
      counterexampleG0.charpoly.rootMultiplicity (-1 : ℝ) = 1 ∧
      ∀ μ ∈ spectrum ℂ (counterexampleG0.map Complex.ofReal), μ ≠ ((-1 : ℝ) : ℂ) → μ.re < -1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, counterexampleG0_map_complex_charpoly]
    simp [Polynomial.IsRoot]
  · rw [counterexampleG0_charpoly, Polynomial.rootMultiplicity_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)))]
    have hm1 : Polynomial.rootMultiplicity (-1 : ℝ) (Polynomial.X - Polynomial.C (-1 : ℝ)) = 1 := by
      rw [Polynomial.rootMultiplicity_X_sub_C]
      simp
    have hm2 :
        Polynomial.rootMultiplicity (-1 : ℝ) ((Polynomial.X - Polynomial.C (-2 : ℝ)) ^ 2) = 0 := by
      rw [pow_two, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)), Polynomial.rootMultiplicity_X_sub_C]
      norm_num
    omega
  · intro μ hμ hne
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, counterexampleG0_map_complex_charpoly] at hμ
    simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, mul_eq_zero,
      sq_eq_zero_iff] at hμ
    rcases hμ with h1 | h2
    · exfalso
      apply hne
      push_cast
      linear_combination h1
    · have hμ2 : μ = (-2 : ℂ) := by
        linear_combination h2
      rw [hμ2]
      norm_num

/-- `G₀ = diag(-1, -2, -2)` has `-1` as a simple strictly dominant real eigenvalue. -/
theorem counterexampleG0_hasSimpleDominantRealEigenvalue :
    HasSimpleDominantRealEigenvalue counterexampleG0 :=
  (hasSimpleDominantRealEigenvalue_def counterexampleG0).mpr ⟨-1, counterexampleG0_neg_one_dominant⟩

/-- `G₀ = diag(-1, -2, -2)` has a unique strictly dominant real eigenvalue. -/
theorem counterexampleG0_hasUniqueDominantRealEigenvalue :
    HasUniqueDominantRealEigenvalue counterexampleG0 :=
  counterexampleG0_hasSimpleDominantRealEigenvalue.to_hasUniqueDominantRealEigenvalue

/-- `G₀ = diag(-1, -2, -2)` has a unique real eigenvalue of maximal real part. -/
theorem counterexampleG0_hasUniqueRealMaxEigenvalue :
    HasUniqueRealMaxEigenvalue counterexampleG0 :=
  counterexampleG0_hasUniqueDominantRealEigenvalue.to_hasUniqueRealMaxEigenvalue

end

end Papers.arxiv_2603_28047
