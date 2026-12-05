module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rondelli, "Z-Sigil: A Public-Key
   Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys",
   arXiv:2609.38668 (v1), https://arxiv.org/abs/2609.38668. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38668.StreamCorrectness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exceptional Key-Family Tail Bound (`arXiv:2609.38668v1`)

Formalizes the sharp Fourier-saddle exceptional key-family tail bound
`16 * Pr(S ≥ 2400) < 2 ^ (-194)` at default Z-Sigil parameters (`n = 256, k = 3, η = 2, T = 16`,
`S₀ = 2400`) used in Theorem 6.3 (`\label{thm:stream}`, line 651) and Section 13.4 (line 1092) of
Andrea Rondelli, *"Z-Sigil: A Public-Key Cryptosystem with Chained Selection over a Fiber Bundle of
Module-Lattice Keys"* (`arXiv:2609.38668v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2609_38668`.

* `default_exceptional_family_bound`: analytic proof via complex contour orthogonality and Gaussian
  saddle estimation that `16 * Pr(S ≥ 2400) < 2 ^ (-194)` at `n = 256, k = 3, η = 2`.

## Source correspondence

* Section 6.3 (`\label{thm:stream}`, line 651) & Section 13.4 (line 1092):
  `default_exceptional_family_bound`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2609_38668

section ExceptionalFamilyTail

private lemma one_sub_cos_ge_quad_quartic (u : ℝ) :
    u ^ 2 / 2 - u ^ 4 / 24 ≤ 1 - Real.cos u := by
  suffices hnn : ∀ x : ℝ, 0 ≤ x → x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - Real.cos x by
    rcases le_total 0 u with hu | hu
    · exact hnn u hu
    · have h2 : (-u) ^ 2 = u ^ 2 := by ring
      have h4 : (-u) ^ 4 = u ^ 4 := by ring
      have hcos : Real.cos (-u) = Real.cos u := Real.cos_neg u
      linarith [hnn (-u) (by linarith)]
  intro x hx
  have hmem0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hg2 : ∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ Real.cos y - 1 + y ^ 2 / 2 := by
    have hmono : MonotoneOn (fun y : ℝ ↦ Real.cos y - 1 + y ^ 2 / 2) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (by fun_prop) fun y hy ↦ ?_
      have hd : HasDerivAt (fun y : ℝ ↦ Real.cos y - 1 + y ^ 2 / 2) (-Real.sin y + y) y := by
        have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) y y := by
          convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
        exact ((Real.hasDerivAt_cos y).sub_const 1).add hp
      rw [hd.deriv]; linarith [Real.sin_le (interior_subset hy)]
    intro y hy; simpa using hmono hmem0 hy hy
  have hg1 : ∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ Real.sin y - y + y ^ 3 / 6 := by
    have hmono : MonotoneOn (fun y : ℝ ↦ Real.sin y - y + y ^ 3 / 6) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (by fun_prop) fun y hy ↦ ?_
      have hd : HasDerivAt (fun y : ℝ ↦ Real.sin y - y + y ^ 3 / 6)
          (Real.cos y - 1 + y ^ 2 / 2) y := by
        have hp : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (y ^ 2 / 2) y := by
          convert (hasDerivAt_pow 3 y).div_const 6 using 1; ring
        exact ((Real.hasDerivAt_sin y).sub (hasDerivAt_id y)).add hp
      rw [hd.deriv]; exact hg2 y (interior_subset hy)
    intro y hy; simpa using hmono hmem0 hy hy
  have hg3 : MonotoneOn (fun y : ℝ ↦ 1 - Real.cos y - (y ^ 2 / 2 - y ^ 4 / 24)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (by fun_prop) fun y hy ↦ ?_
    have hd : HasDerivAt (fun y : ℝ ↦ 1 - Real.cos y - (y ^ 2 / 2 - y ^ 4 / 24))
        (Real.sin y - y + y ^ 3 / 6) y := by
      have hp2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) y y := by
        convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
      have hp4 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 24) (y ^ 3 / 6) y := by
        convert (hasDerivAt_pow 4 y).div_const 24 using 1; ring
      have hcos : HasDerivAt (fun y : ℝ ↦ 1 - Real.cos y) (Real.sin y) y := by
        convert (hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y) using 1; ring
      convert hcos.sub (hp2.sub hp4) using 1; ring
    rw [hd.deriv]; exact hg1 y (interior_subset hy)
  have h0 := hg3 hmem0 hx hx
  simp only [Real.cos_zero, sub_self] at h0; linarith

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s' hj ih =>
    have hj_int := hf j (Finset.mem_insert_self j s')
    have hs_int : ∀ i ∈ s', IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : IntervalIntegrable (fun t ↦ ∑ i ∈ s', f i t) volume a b := by
      clear hj_int hf hj ih
      induction s' using Finset.induction_on with
      | empty => simp [intervalIntegrable_const]
      | @insert k r hk ihr =>
        simp_rw [Finset.sum_insert hk]
        exact (hs_int k (Finset.mem_insert_self k r)).add
          (ihr fun i hi ↦ hs_int i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add hj_int hsum_int, ih hs_int]

private lemma fourier_orthogonality_int (m : ℤ) :
    ∫ t in -Real.pi..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp; ring
  · have hc_ne : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) /
          (Complex.I * (m : ℂ))) (Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (m : ℂ) * (x : ℂ))
          (Complex.I * (m : ℂ)) t := by
        have hid : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
        convert hid.const_mul (Complex.I * (m : ℂ)) using 1; ring
      simpa [mul_div_cancel_right₀ _ hc_ne] using (h1.cexp).div_const (Complex.I * (m : ℂ))
    rw [ite_eq_right hm,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have heq : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : Complex.I * (m : ℂ) * (Real.pi : ℂ) =
          Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
    rw [heq, sub_self]

private def cbdTwoBaseGen (z : ℂ) : ℂ := (6 + 8 * z + 2 * z ^ 4) / 16

private lemma keyNormPoly_coeff_le_fourier (h s : ℕ) {r : ℝ} (hr : 0 < r) :
    ((keyNormPoly h).coeff s : ℝ) / (16 : ℝ) ^ h * r ^ s ≤
      (1 / (2 * Real.pi)) *
        ∫ t in -Real.pi..Real.pi, ‖cbdTwoBaseGen ((r : ℂ) * Complex.exp (Complex.I * t))‖ ^ h := by
  by_cases hs : s ≤ 4 * h
  · let Q : Polynomial ℂ := (keyNormPoly h).map (Nat.castRingHom ℂ)
    have hQdeg : Q.natDegree < 4 * h + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans (natDegree_keyNormPoly_le h))
    have hQeval : ∀ z : ℂ, Q.eval z = (16 : ℂ) ^ h * cbdTwoBaseGen z ^ h := fun z ↦ by
      dsimp [Q, cbdTwoBaseGen]; rw [keyNormPoly_def]
      simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat,
        Polynomial.map_X, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X, div_pow]
      have h16 : (16 : ℂ) ^ h ≠ 0 := pow_ne_zero h (by norm_num)
      exact (mul_div_cancel₀ _ h16).symm
    have hint_eq : (∫ t in -Real.pi..Real.pi,
        cbdTwoBaseGen ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ h *
          Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ))) =
        (2 * Real.pi : ℂ) * (((keyNormPoly h).coeff s : ℂ) / (16 : ℂ) ^ h * (r : ℂ) ^ s) := by
      have hpt : ∀ t : ℝ, cbdTwoBaseGen ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ h *
          Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) =
          ∑ k ∈ Finset.range (4 * h + 1),
            (Q.coeff k / (16 : ℂ) ^ h * (r : ℂ) ^ k) *
              Complex.exp (Complex.I * (((k : ℤ) - (s : ℤ) : ℤ) : ℂ) * (t : ℂ)) := fun t ↦ by
        have hev := Polynomial.eval_eq_sum_range' hQdeg
          ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
        rw [hQeval] at hev
        have hdiv : cbdTwoBaseGen ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ h =
            (∑ k ∈ Finset.range (4 * h + 1),
              Q.coeff k * ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ k) / (16 : ℂ) ^ h := by
          rw [← hev, mul_div_cancel_left₀ _ (pow_ne_zero h (by norm_num))]
        rw [hdiv, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, ← Complex.exp_nat_mul]
        have hexp : Complex.exp ((k : ℂ) * (Complex.I * (t : ℂ))) *
            Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) =
            Complex.exp (Complex.I * (((k : ℤ) - (s : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc Q.coeff k * ((r : ℂ) ^ k * Complex.exp (↑k * (Complex.I * ↑t))) *
              Complex.exp (-Complex.I * ↑s * ↑t) / 16 ^ h
            = (Q.coeff k / 16 ^ h * (r : ℂ) ^ k) *
                (Complex.exp (↑k * (Complex.I * ↑t)) * Complex.exp (-Complex.I * ↑s * ↑t)) := by
              ring
          _ = _ := by rw [hexp]
      simp_rw [hpt]
      rw [intervalIntegral_finset_sum _ fun k _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
      have hterm : ∀ k ∈ Finset.range (4 * h + 1),
          (∫ t in -Real.pi..Real.pi, (Q.coeff k / (16 : ℂ) ^ h * (r : ℂ) ^ k) *
            Complex.exp (Complex.I * (((k : ℤ) - (s : ℤ) : ℤ) : ℂ) * (t : ℂ))) =
          if k = s then (2 * Real.pi : ℂ) * (Q.coeff s / (16 : ℂ) ^ h * (r : ℂ) ^ s) else 0 := by
        intro k _
        rw [intervalIntegral.integral_const_mul, fourier_orthogonality_int]
        by_cases hks : k = s
        · subst hks; simp [mul_comm]
        · have hne : (k : ℤ) - (s : ℤ) ≠ 0 := by omega
          rw [ite_eq_right hne, mul_zero, ite_eq_right hks]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_range.mpr (by omega))]
      simp [Q]
    have hre : ((keyNormPoly h).coeff s : ℝ) / (16 : ℝ) ^ h * r ^ s =
        (1 / (2 * Real.pi)) * Complex.re (∫ t in -Real.pi..Real.pi,
          cbdTwoBaseGen ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ h *
            Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ))) := by
      rw [hint_eq]
      have hcast : (2 * Real.pi : ℂ) *
            (((keyNormPoly h).coeff s : ℂ) / (16 : ℂ) ^ h * (r : ℂ) ^ s) =
          (((2 * Real.pi) * (((keyNormPoly h).coeff s : ℝ) / (16 : ℝ) ^ h * r ^ s) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_re]
      field_simp [Real.pi_ne_zero]
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Complex.re_le_norm _).trans ?_
    refine (intervalIntegral.norm_integral_le_integral_norm
      (neg_le_self Real.pi_pos.le)).trans_eq ?_
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [norm_mul, norm_pow]
    have hunit : ‖Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ))‖ = 1 := by
      have harg : -Complex.I * (s : ℂ) * (t : ℂ) = ((-(s : ℝ) * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, mul_one]
  · have hzero : (keyNormPoly h).coeff s = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_keyNormPoly_le h).trans_lt (by omega))
    rw [hzero, Nat.cast_zero, zero_div, zero_mul]
    refine mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (neg_le_self Real.pi_pos.le) fun t _ ↦ by positivity)

private lemma norm_sq_cbdTwoBaseGen_four_thirds (t : ℝ) :
    ‖cbdTwoBaseGen ((4 / 3 : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ^ 2 =
      (866761 : ℝ) / 419904 -
        ((1 / 2 : ℝ) * (1 - Real.cos t) + (128 / 243 : ℝ) * (1 - Real.cos (3 * t)) +
          (8 / 27 : ℝ) * (1 - Real.cos (4 * t))) := by
  have he1 : Complex.exp (Complex.I * (t : ℂ)) = Real.cos t + Real.sin t * Complex.I := by
    simpa [mul_comm] using Complex.exp_mul_I (t : ℂ)
  have he4 : ((4 / 3 : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ 4 =
      (256 / 81 : ℂ) * (Real.cos (4 * t) + Real.sin (4 * t) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    have h4 : (4 : ℕ) * (Complex.I * (t : ℂ)) = ((4 * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h4, Complex.exp_ofReal_mul_I]; norm_num
  have hp : cbdTwoBaseGen ((4 / 3 : ℂ) * Complex.exp (Complex.I * (t : ℂ))) =
      (((6 + 32 / 3 * Real.cos t + 512 / 81 * Real.cos (4 * t)) / 16 : ℝ) : ℂ) +
        (((32 / 3 * Real.sin t + 512 / 81 * Real.sin (4 * t)) / 16 : ℝ) : ℂ) * Complex.I := by
    dsimp [cbdTwoBaseGen]; rw [he4, he1]; push_cast; ring
  rw [← Complex.normSq_eq_norm_sq, hp, Complex.normSq_add_mul_I]
  have hsc1 := Real.sin_sq_add_cos_sq t
  have hsc4 := Real.sin_sq_add_cos_sq (4 * t)
  have hcos3 : Real.cos (3 * t) =
      Real.cos (4 * t) * Real.cos t + Real.sin (4 * t) * Real.sin t := by
    rw [show 3 * t = 4 * t - t by ring, Real.cos_sub]
  nlinarith

private noncomputable def cbdTwoFourThirdsNormSq (t : ℝ) : ℝ :=
  ‖cbdTwoBaseGen ((4 / 3 : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ^ 2

private lemma cbdTwoFourThirdsNormSq_nonneg (t : ℝ) : 0 ≤ cbdTwoFourThirdsNormSq t :=
  sq_nonneg _

private lemma cbdTwoFourThirdsNormSq_continuous : Continuous cbdTwoFourThirdsNormSq := by
  unfold cbdTwoFourThirdsNormSq cbdTwoBaseGen; fun_prop

private lemma cbdTwoFourThirdsNormSq_eq (t : ℝ) :
    cbdTwoFourThirdsNormSq t = (866761 : ℝ) / 419904 -
      ((1 / 2 : ℝ) * (1 - Real.cos t) + (128 / 243 : ℝ) * (1 - Real.cos (3 * t)) +
        (8 / 27 : ℝ) * (1 - Real.cos (4 * t))) :=
  norm_sq_cbdTwoBaseGen_four_thirds t

private noncomputable def rFourThirdsInv2400 : ℝ := (3 / 4 : ℝ) ^ 2400

private lemma rFourThirdsInv2400_nonneg : 0 ≤ rFourThirdsInv2400 := by
  rw [rFourThirdsInv2400]; positivity

private lemma coeff_tail_le_fourier_integral (s : ℕ)
    (I : ℝ)
    (hI : I = (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi, cbdTwoFourThirdsNormSq t ^ 768) :
    ((keyNormPoly 1536).coeff s : ℝ) / (16 : ℝ) ^ 1536 ≤ I * (3 / 4 : ℝ) ^ s := by
  have hf := keyNormPoly_coeff_le_fourier 1536 s (r := 4 / 3) (by norm_num)
  have h1536 : ∫ t in -Real.pi..Real.pi,
      ‖cbdTwoBaseGen ((4 / 3 : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ^ 1536 =
      ∫ t in -Real.pi..Real.pi, cbdTwoFourThirdsNormSq t ^ 768 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [cbdTwoFourThirdsNormSq, show (1536 : ℕ) = 2 * 768 from by decide, pow_mul]
  have hf' : ((keyNormPoly 1536).coeff s : ℝ) / (16 : ℝ) ^ 1536 * (4 / 3 : ℝ) ^ s ≤ I := by
    have hmul : (1 / (2 * Real.pi)) *
        ∫ t in -Real.pi..Real.pi,
          ‖cbdTwoBaseGen ((4 / 3 : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ^ 1536 = I := by
      rw [hI, h1536]
    have hnorm : ((4 / 3 : ℝ) : ℂ) = (4 / 3 : ℂ) := by push_cast; rfl
    rw [← hmul]
    simpa only [hnorm] using hf
  have hr : ((4 / 3 : ℝ) ^ s)⁻¹ = (3 / 4 : ℝ) ^ s := by rw [← inv_pow]; norm_num
  calc ((keyNormPoly 1536).coeff s : ℝ) / (16 : ℝ) ^ 1536
      = (((keyNormPoly 1536).coeff s : ℝ) / (16 : ℝ) ^ 1536 * (4 / 3 : ℝ) ^ s) *
          ((4 / 3 : ℝ) ^ s)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    _ ≤ I * (3 / 4 : ℝ) ^ s := by rw [← hr]; exact mul_le_mul_of_nonneg_right hf' (by positivity)

private lemma geom_tail_sum_2400 :
    ∑ s ∈ Finset.Ico 2400 (4 * 1536 + 1), (3 / 4 : ℝ) ^ s ≤ 4 * rFourThirdsInv2400 := by
  have hreindex : ∑ s ∈ Finset.Ico 2400 (4 * 1536 + 1), (3 / 4 : ℝ) ^ s =
      rFourThirdsInv2400 * ∑ j ∈ Finset.range (4 * 1536 + 1 - 2400), (3 / 4 : ℝ) ^ j := by
    rw [rFourThirdsInv2400, Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]
  have hgeom_gen : ∀ m : ℕ, ∑ j ∈ Finset.range m, (3 / 4 : ℝ) ^ j ≤ 4 := fun m ↦ by
    rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
    have hpos : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ m := pow_nonneg (by norm_num) m
    have heq : ((3 / 4 : ℝ) ^ m - 1) / (3 / 4 - 1) = 4 * (1 - (3 / 4 : ℝ) ^ m) := by ring
    rw [heq]; linarith
  calc ∑ s ∈ Finset.Ico 2400 (4 * 1536 + 1), (3 / 4 : ℝ) ^ s
      = rFourThirdsInv2400 * ∑ j ∈ Finset.range (4 * 1536 + 1 - 2400), (3 / 4 : ℝ) ^ j := hreindex
    _ ≤ rFourThirdsInv2400 * 4 := mul_le_mul_of_nonneg_left (hgeom_gen _) rFourThirdsInv2400_nonneg
    _ = 4 * rFourThirdsInv2400 := mul_comm _ _

private lemma interval_bound_outer_left {g : ℝ → ℝ} (hg_cont : Continuous g) (N : ℕ) (B : ℝ)
    (hg_outer : ∀ t : ℝ, 1 / 3 ≤ |t| → |t| ≤ Real.pi → g t ^ N ≤ B) :
    (∫ t in -Real.pi..(-1 / 3 : ℝ), g t ^ N) ≤ (Real.pi - 1 / 3) * B := by
  have hpi : -Real.pi ≤ (-1 / 3 : ℝ) := by linarith [Real.pi_gt_three]
  have hle := intervalIntegral.integral_mono_on (a := -Real.pi) (b := (-1 / 3 : ℝ))
    (μ := volume) hpi ((hg_cont.pow N).intervalIntegrable _ _) intervalIntegrable_const
    (fun t ⟨ht1, ht2⟩ ↦ hg_outer t (by rw [abs_of_neg (by linarith)]; linarith)
      (by rw [abs_of_neg (by linarith)]; linarith))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  exact hle.trans_eq (by ring)

private lemma interval_bound_outer_right {g : ℝ → ℝ} (hg_cont : Continuous g) (N : ℕ) (B : ℝ)
    (hg_outer : ∀ t : ℝ, 1 / 3 ≤ |t| → |t| ≤ Real.pi → g t ^ N ≤ B) :
    (∫ t in (1 / 3 : ℝ)..Real.pi, g t ^ N) ≤ (Real.pi - 1 / 3) * B := by
  have hpi : (1 / 3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hle := intervalIntegral.integral_mono_on (a := (1 / 3 : ℝ)) (b := Real.pi)
    (μ := volume) hpi ((hg_cont.pow N).intervalIntegrable _ _) intervalIntegrable_const
    (fun t ⟨ht1, ht2⟩ ↦ hg_outer t (by rw [abs_of_pos (by linarith)]; linarith)
      (by rw [abs_of_pos (by linarith)]; linarith))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  exact hle

private noncomputable def cbdM2 : ℝ := 866761 / 419904

private noncomputable def cbdB : ℝ := 768 * (44 / 10) / cbdM2

private lemma cbdM2_pos : 0 < cbdM2 := by rw [cbdM2]; norm_num

private lemma cbdB_pos : 0 < cbdB := by rw [cbdB, cbdM2]; positivity

private lemma inner_cbdFourThirds_le {t : ℝ} (ht : t ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3)) :
    cbdTwoFourThirdsNormSq t ^ 768 ≤ cbdM2 ^ 768 * Real.exp (-cbdB * t ^ 2) := by
  have ht_sq : t ^ 2 ≤ 1 / 9 := by
    have ht1 : -1 / 3 ≤ t := ht.1
    have ht2 : t ≤ 1 / 3 := ht.2
    nlinarith
  have hq1 := one_sub_cos_ge_quad_quartic t
  have hq3 := one_sub_cos_ge_quad_quartic (3 * t)
  have hq4 := one_sub_cos_ge_quad_quartic (4 * t)
  have hdrop : (44 / 10 : ℝ) * t ^ 2 ≤
      (1 / 2 : ℝ) * (1 - Real.cos t) + (128 / 243 : ℝ) * (1 - Real.cos (3 * t)) +
        (8 / 27 : ℝ) * (1 - Real.cos (4 * t)) := by
    have h4t : t ^ 4 = t ^ 2 * t ^ 2 := by ring
    have h3_2 : (3 * t) ^ 2 = 9 * t ^ 2 := by ring
    have h3_4 : (3 * t) ^ 4 = 81 * (t ^ 2 * t ^ 2) := by ring
    have h4_2 : (4 * t) ^ 2 = 16 * t ^ 2 := by ring
    have h4_4 : (4 * t) ^ 4 = 256 * (t ^ 2 * t ^ 2) := by ring
    rw [h4t] at hq1; rw [h3_2, h3_4] at hq3; rw [h4_2, h4_4] at hq4
    have hpoly : (44 / 10 : ℝ) * t ^ 2 ≤
        (539 / 108 : ℝ) * t ^ 2 - (6427 / 1296 : ℝ) * (t ^ 2 * t ^ 2) := by
      nlinarith [sq_nonneg t]
    linarith
  have hg_le : cbdTwoFourThirdsNormSq t ≤
      cbdM2 * Real.exp (-((44 / 10 : ℝ) / cbdM2) * t ^ 2) := by
    have hgt : cbdTwoFourThirdsNormSq t ≤ cbdM2 - (44 / 10 : ℝ) * t ^ 2 := by
      rw [cbdTwoFourThirdsNormSq_eq, cbdM2]; linarith
    have hexp := Real.add_one_le_exp (-((44 / 10 : ℝ) / cbdM2) * t ^ 2)
    have hmul := mul_le_mul_of_nonneg_left hexp cbdM2_pos.le
    have hlin : cbdM2 * (-((44 / 10 : ℝ) / cbdM2) * t ^ 2 + 1) =
        cbdM2 - (44 / 10 : ℝ) * t ^ 2 := by
      rw [cbdM2]; ring
    linarith
  calc cbdTwoFourThirdsNormSq t ^ 768
      ≤ (cbdM2 * Real.exp (-((44 / 10 : ℝ) / cbdM2) * t ^ 2)) ^ 768 :=
        pow_le_pow_left₀ (cbdTwoFourThirdsNormSq_nonneg t) hg_le 768
    _ = cbdM2 ^ 768 * Real.exp (-cbdB * t ^ 2) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; rw [cbdB]; ring

private lemma outer_cbdFourThirds_le {t : ℝ} (hlow : 1 / 3 ≤ |t|) (hhigh : |t| ≤ Real.pi) :
    cbdTwoFourThirdsNormSq t ^ 768 ≤ (cbdM2 - 25 / 1296) ^ 768 := by
  have hcos_le : Real.cos t ≤ Real.cos (1 / 3) := by
    rw [← Real.cos_abs t]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ ⟨by positivity, hhigh⟩ hlow
  have hcos13 := one_sub_cos_ge_quad_quartic (1 / 3)
  have hc3 : 0 ≤ 1 - Real.cos (3 * t) := by linarith [Real.cos_le_one (3 * t)]
  have hc4 : 0 ≤ 1 - Real.cos (4 * t) := by linarith [Real.cos_le_one (4 * t)]
  have hgt : cbdTwoFourThirdsNormSq t ≤ cbdM2 - 25 / 1296 := by
    rw [cbdTwoFourThirdsNormSq_eq, cbdM2]; linarith
  exact pow_le_pow_left₀ (cbdTwoFourThirdsNormSq_nonneg t) hgt 768

private lemma innerGauss_frac_le : Real.sqrt (Real.pi / cbdB) / (2 * Real.pi) ≤ 1 / 140 := by
  have h4b : (19600 : ℝ) / 3 ≤ 4 * cbdB := by rw [cbdB, cbdM2]; norm_num
  have hden : (140 : ℝ) ^ 2 ≤ 4 * Real.pi * cbdB := by
    have hpi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    calc (140 : ℝ) ^ 2 = 3 * ((19600 : ℝ) / 3) := by norm_num
      _ ≤ Real.pi * (4 * cbdB) := mul_le_mul hpi3 h4b (by norm_num) (by linarith only [hpi3])
      _ = 4 * Real.pi * cbdB := by ring
  have hsq : (Real.sqrt (Real.pi / cbdB) / (2 * Real.pi)) ^ 2 ≤ (1 / 140 : ℝ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (div_nonneg Real.pi_pos.le cbdB_pos.le)]
    have hsimpl : Real.pi / cbdB / (2 * Real.pi) ^ 2 = 1 / (4 * Real.pi * cbdB) := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hsimpl, one_div_pow]
    exact one_div_le_one_div_of_le (by norm_num) hden
  exact le_of_sq_le_sq hsq (by norm_num)

private lemma outerRatio_768_le : ((cbdM2 - 25 / 1296) / cbdM2) ^ 768 ≤ 8 / 10000 := by
  have h1 : (cbdM2 - 25 / 1296) / cbdM2 ≤ 9907 / 10000 := by rw [cbdM2]; norm_num
  have h2 : (9907 / 10000 : ℝ) ^ 2 ≤ 9815 / 10000 := by norm_num
  have h4 : (9815 / 10000 : ℝ) ^ 2 ≤ 9634 / 10000 := by norm_num
  have h8 : (9634 / 10000 : ℝ) ^ 2 ≤ 9282 / 10000 := by norm_num
  have h16 : (9282 / 10000 : ℝ) ^ 2 ≤ 8616 / 10000 := by norm_num
  have h32 : (8616 / 10000 : ℝ) ^ 2 ≤ 7424 / 10000 := by norm_num
  have h64 : (7424 / 10000 : ℝ) ^ 2 ≤ 5512 / 10000 := by norm_num
  have h128 : (5512 / 10000 : ℝ) ^ 2 ≤ 3039 / 10000 := by norm_num
  have h256 : (3039 / 10000 : ℝ) ^ 2 ≤ 924 / 10000 := by norm_num
  have h768 : (924 / 10000 : ℝ) ^ 3 ≤ 8 / 10000 := by norm_num
  have hnn : 0 ≤ (cbdM2 - 25 / 1296) / cbdM2 := by rw [cbdM2]; norm_num
  have p2 : ((cbdM2 - 25 / 1296) / cbdM2) ^ 2 ≤ 9815 / 10000 :=
    (pow_le_pow_left₀ hnn h1 2).trans h2
  have p4 : ((cbdM2 - 25 / 1296) / cbdM2) ^ 4 ≤ 9634 / 10000 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) p2 2).trans h4
  have p8 : ((cbdM2 - 25 / 1296) / cbdM2) ^ 8 ≤ 9282 / 10000 := by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) p4 2).trans h8
  have p16 : ((cbdM2 - 25 / 1296) / cbdM2) ^ 16 ≤ 8616 / 10000 := by
    rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) p8 2).trans h16
  have p32 : ((cbdM2 - 25 / 1296) / cbdM2) ^ 32 ≤ 7424 / 10000 := by
    rw [show (32 : ℕ) = 16 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) p16 2).trans h32
  have p64 : ((cbdM2 - 25 / 1296) / cbdM2) ^ 64 ≤ 5512 / 10000 := by
    rw [show (64 : ℕ) = 32 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) p32 2).trans h64
  have p128 : ((cbdM2 - 25 / 1296) / cbdM2) ^ 128 ≤ 3039 / 10000 := by
    rw [show (128 : ℕ) = 64 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) p64 2).trans h128
  have p256 : ((cbdM2 - 25 / 1296) / cbdM2) ^ 256 ≤ 924 / 10000 := by
    rw [show (256 : ℕ) = 128 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) p128 2).trans h256
  rw [show (768 : ℕ) = 256 * 3 by decide, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) p256 3).trans h768

private lemma base96_le :
    cbdM2 ^ 768 * rFourThirdsInv2400 ≤ (481 / 1000 : ℝ) * (2 : ℝ) ^ (-192 : ℤ) := by
  let base : ℝ := cbdM2 ^ 8 * (3 / 4 : ℝ) ^ 25
  have hfact : cbdM2 ^ 768 * rFourThirdsInv2400 = base ^ 96 := by
    rw [rFourThirdsInv2400]
    dsimp [base]
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have hb1 : base ≤ (4962 / 5000 : ℝ) * (1 / 4 : ℝ) := by
    have hm1 : cbdM2 ≤ (206419 / 100000 : ℝ) := by rw [cbdM2]; norm_num
    have hm2 : cbdM2 ^ 2 ≤ (426089 / 100000 : ℝ) := by
      calc cbdM2 ^ 2 ≤ (206419 / 100000 : ℝ) ^ 2 := pow_le_pow_left₀ cbdM2_pos.le hm1 2
        _ ≤ 426089 / 100000 := by norm_num
    have hm4 : cbdM2 ^ 4 ≤ (181552 / 10000 : ℝ) := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      calc (cbdM2 ^ 2) ^ 2 ≤ (426089 / 100000 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hm2 2
        _ ≤ 181552 / 10000 := by norm_num
    have hm8 : cbdM2 ^ 8 ≤ (329612 / 1000 : ℝ) := by
      rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul]
      calc (cbdM2 ^ 4) ^ 2 ≤ (181552 / 10000 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hm4 2
        _ ≤ 329612 / 1000 := by norm_num
    have h34_5 : (3 / 4 : ℝ) ^ 5 = 243 / 1024 := by norm_num
    have h34_10 : (3 / 4 : ℝ) ^ 10 ≤ 56314 / 1000000 := by
      rw [show (10 : ℕ) = 5 * 2 by decide, pow_mul, h34_5]; norm_num
    have h34_20 : (3 / 4 : ℝ) ^ 20 ≤ 31713 / 10000000 := by
      rw [show (20 : ℕ) = 10 * 2 by decide, pow_mul]
      calc ((3 / 4 : ℝ) ^ 10) ^ 2 ≤ (56314 / 1000000 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h34_10 2
        _ ≤ 31713 / 10000000 := by norm_num
    have h34_25 : (3 / 4 : ℝ) ^ 25 ≤ 75257 / 100000000 := by
      rw [show (25 : ℕ) = 20 + 5 by decide, pow_add, h34_5]
      calc (3 / 4 : ℝ) ^ 20 * (243 / 1024 : ℝ)
          ≤ (31713 / 10000000 : ℝ) * (243 / 1024 : ℝ) :=
            mul_le_mul_of_nonneg_right h34_20 (by norm_num)
        _ ≤ 75257 / 100000000 := by norm_num
    calc base = cbdM2 ^ 8 * (3 / 4 : ℝ) ^ 25 := rfl
      _ ≤ (329612 / 1000 : ℝ) * (75257 / 100000000 : ℝ) :=
          mul_le_mul hm8 h34_25 (by positivity) (by norm_num)
      _ ≤ (4962 / 5000 : ℝ) * (1 / 4 : ℝ) := by norm_num
  have hp2 : (4962 / 5000 : ℝ) ^ 2 ≤ 98486 / 100000 := by norm_num
  have hp4 : (98486 / 100000 : ℝ) ^ 2 ≤ 96995 / 100000 := by norm_num
  have hp8 : (96995 / 100000 : ℝ) ^ 2 ≤ 94081 / 100000 := by norm_num
  have hp16 : (94081 / 100000 : ℝ) ^ 2 ≤ 88513 / 100000 := by norm_num
  have hp32 : (88513 / 100000 : ℝ) ^ 2 ≤ 78346 / 100000 := by norm_num
  have hp96 : (78346 / 100000 : ℝ) ^ 3 ≤ 481 / 1000 := by norm_num
  have hb96 : (4962 / 5000 : ℝ) ^ 96 ≤ 481 / 1000 := by
    have q4 : (4962 / 5000 : ℝ) ^ 4 ≤ 96995 / 100000 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      exact (pow_le_pow_left₀ (by norm_num) hp2 2).trans hp4
    have q8 : (4962 / 5000 : ℝ) ^ 8 ≤ 94081 / 100000 := by
      rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul]
      exact (pow_le_pow_left₀ (by norm_num) q4 2).trans hp8
    have q16 : (4962 / 5000 : ℝ) ^ 16 ≤ 88513 / 100000 := by
      rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul]
      exact (pow_le_pow_left₀ (by norm_num) q8 2).trans hp16
    have q32 : (4962 / 5000 : ℝ) ^ 32 ≤ 78346 / 100000 := by
      rw [show (32 : ℕ) = 16 * 2 by decide, pow_mul]
      exact (pow_le_pow_left₀ (by norm_num) q16 2).trans hp32
    rw [show (96 : ℕ) = 32 * 3 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) q32 3).trans hp96
  have h4_96 : (1 / 4 : ℝ) ^ 96 = (2 : ℝ) ^ (-192 : ℤ) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, ← zpow_natCast, ← zpow_mul]
    norm_num
  rw [hfact]
  calc base ^ 96
      ≤ ((4962 / 5000 : ℝ) * (1 / 4 : ℝ)) ^ 96 :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg cbdM2_pos.le 8) (by positivity)) hb1 96
    _ = (4962 / 5000 : ℝ) ^ 96 * (1 / 4 : ℝ) ^ 96 := mul_pow _ _ 96
    _ ≤ (481 / 1000 : ℝ) * (2 : ℝ) ^ (-192 : ℤ) := by
        rw [h4_96]; exact mul_le_mul_of_nonneg_right hb96 (by positivity)

private lemma linear_comb_three_aux (pi M N S : ℝ) :
    (1 / (2 * pi)) * ((pi - 1 / 3) * N + M * S + (pi - 1 / 3) * N) =
      M * (S / (2 * pi)) + 2 * (pi - 1 / 3) / (2 * pi) * N := by
  ring

private lemma mul4_reassoc_aux (r M c : ℝ) :
    16 * (4 * r * (M * c)) = 64 * c * (M * r) := by
  ring

private lemma fourierIntegral_768_le :
    (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi, cbdTwoFourThirdsNormSq t ^ 768 ≤
      cbdM2 ^ 768 * ((1 / 140 : ℝ) + (8 / 10000 : ℝ)) := by
  have hg_cont : Continuous cbdTwoFourThirdsNormSq := cbdTwoFourThirdsNormSq_continuous
  have hint : ∀ a b : ℝ,
      IntervalIntegrable (fun t ↦ cbdTwoFourThirdsNormSq t ^ 768) volume a b :=
    fun a b ↦ (hg_cont.pow 768).intervalIntegrable a b
  have hint_split : (∫ t in -Real.pi..Real.pi, cbdTwoFourThirdsNormSq t ^ 768) =
      (∫ t in -Real.pi..(-1 / 3 : ℝ), cbdTwoFourThirdsNormSq t ^ 768) +
        (∫ t in (-1 / 3 : ℝ)..(1 / 3 : ℝ), cbdTwoFourThirdsNormSq t ^ 768) +
        (∫ t in (1 / 3 : ℝ)..Real.pi, cbdTwoFourThirdsNormSq t ^ 768) := by
    symm
    rw [intervalIntegral.integral_add_adjacent_intervals (hint (-Real.pi) (-1 / 3))
        (hint (-1 / 3) (1 / 3)),
      intervalIntegral.integral_add_adjacent_intervals (hint (-Real.pi) (1 / 3))
        (hint (1 / 3) Real.pi)]
  have hint_left : (∫ t in -Real.pi..(-1 / 3 : ℝ), cbdTwoFourThirdsNormSq t ^ 768) ≤
      (Real.pi - 1 / 3) * (cbdM2 - 25 / 1296) ^ 768 :=
    interval_bound_outer_left hg_cont 768 ((cbdM2 - 25 / 1296) ^ 768)
      (fun _ h1 h2 ↦ outer_cbdFourThirds_le h1 h2)
  have hint_right : (∫ t in (1 / 3 : ℝ)..Real.pi, cbdTwoFourThirdsNormSq t ^ 768) ≤
      (Real.pi - 1 / 3) * (cbdM2 - 25 / 1296) ^ 768 :=
    interval_bound_outer_right hg_cont 768 ((cbdM2 - 25 / 1296) ^ 768)
      (fun _ h1 h2 ↦ outer_cbdFourThirds_le h1 h2)
  have hint_mid : (∫ t in (-1 / 3 : ℝ)..(1 / 3 : ℝ), cbdTwoFourThirdsNormSq t ^ 768) ≤
      cbdM2 ^ 768 * Real.sqrt (Real.pi / cbdB) := by
    have hmono := intervalIntegral.integral_mono_on (a := (-1 / 3 : ℝ)) (b := (1 / 3 : ℝ))
      (by norm_num) (hint (-1 / 3) (1 / 3))
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t ht ↦ inner_cbdFourThirds_le ht)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hle_full : (∫ t in (-1 / 3 : ℝ)..(1 / 3 : ℝ), Real.exp (-cbdB * t ^ 2)) ≤
        Real.sqrt (Real.pi / cbdB) := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      calc (∫ t in Set.Ioc (-1 / 3 : ℝ) (1 / 3), Real.exp (-cbdB * t ^ 2))
          ≤ ∫ t : ℝ, Real.exp (-cbdB * t ^ 2) :=
            MeasureTheory.setIntegral_le_integral (integrable_exp_neg_mul_sq cbdB_pos)
              (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        _ = Real.sqrt (Real.pi / cbdB) := integral_gaussian cbdB
    exact hmono.trans (mul_le_mul_of_nonneg_left hle_full (pow_nonneg cbdM2_pos.le 768))
  have hM_nn : 0 ≤ cbdM2 ^ 768 := pow_nonneg cbdM2_pos.le 768
  have hN_nn : 0 ≤ (cbdM2 - 25 / 1296) ^ 768 := by
    refine pow_nonneg ?_ 768
    rw [cbdM2]; norm_num
  have hcoef : 2 * (Real.pi - 1 / 3) / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith only [Real.pi_pos]
  have hrew : (cbdM2 - 25 / 1296) ^ 768 =
      cbdM2 ^ 768 * ((cbdM2 - 25 / 1296) / cbdM2) ^ 768 := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 768 cbdM2_pos.ne')]
  have hout_bound : 2 * (Real.pi - 1 / 3) / (2 * Real.pi) * (cbdM2 - 25 / 1296) ^ 768 ≤
      cbdM2 ^ 768 * (8 / 10000) := by
    calc 2 * (Real.pi - 1 / 3) / (2 * Real.pi) * (cbdM2 - 25 / 1296) ^ 768
        ≤ 1 * (cbdM2 - 25 / 1296) ^ 768 := mul_le_mul_of_nonneg_right hcoef hN_nn
      _ = cbdM2 ^ 768 * ((cbdM2 - 25 / 1296) / cbdM2) ^ 768 := by rw [one_mul, hrew]
      _ ≤ cbdM2 ^ 768 * (8 / 10000) := mul_le_mul_of_nonneg_left outerRatio_768_le hM_nn
  have hmid_le : cbdM2 ^ 768 * (Real.sqrt (Real.pi / cbdB) / (2 * Real.pi)) ≤
      cbdM2 ^ 768 * (1 / 140) :=
    mul_le_mul_of_nonneg_left innerGauss_frac_le hM_nn
  have hsum_int :
      (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi, cbdTwoFourThirdsNormSq t ^ 768 ≤
        cbdM2 ^ 768 * (Real.sqrt (Real.pi / cbdB) / (2 * Real.pi)) +
          2 * (Real.pi - 1 / 3) / (2 * Real.pi) * (cbdM2 - 25 / 1296) ^ 768 := by
    rw [hint_split]
    have hadd := add_le_add (add_le_add hint_left hint_mid) hint_right
    have hmul := mul_le_mul_of_nonneg_left hadd (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
    exact hmul.trans_eq (linear_comb_three_aux _ _ _ _)
  calc (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi, cbdTwoFourThirdsNormSq t ^ 768
      ≤ cbdM2 ^ 768 * (Real.sqrt (Real.pi / cbdB) / (2 * Real.pi)) +
          2 * (Real.pi - 1 / 3) / (2 * Real.pi) * (cbdM2 - 25 / 1296) ^ 768 := hsum_int
    _ ≤ cbdM2 ^ 768 * (1 / 140) + cbdM2 ^ 768 * (8 / 10000) := add_le_add hmid_le hout_bound
    _ = cbdM2 ^ 768 * ((1 / 140 : ℝ) + (8 / 10000 : ℝ)) := (mul_add _ _ _).symm

/-- Sharp exceptional-family tail bound (Section 13.4, line 1092 & Theorem 6.3, line 651):
at default parameters `n = 256, k = 3, η = 2` and `T = 16`, `16 * Pr(S ≥ 2400) < 2 ^ (-194)`. -/
theorem default_exceptional_family_bound :
    16 * (keyPairPMF defaultN defaultK 2 (by decide)).toMeasure.real
        {se | 2400 ≤ keySqNorm defaultK defaultN (by decide) se.1 se.2} <
      (2 : ℝ) ^ (-194 : ℤ) := by
  rw [tail_prob_keySqNorm_two_eq (n := defaultN) (k := defaultK) (by decide) 2400]
  have hdim : 2 * (defaultK * defaultN) = 1536 := rfl
  rw [hdim]
  let I : ℝ := (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi, cbdTwoFourThirdsNormSq t ^ 768
  have hI_nonneg : 0 ≤ I := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (neg_le_self Real.pi_pos.le) fun t _ ↦
      pow_nonneg (cbdTwoFourThirdsNormSq_nonneg t) 768)
  have hsum_le : (∑ s ∈ Finset.Ico 2400 (4 * 1536 + 1), ((keyNormPoly 1536).coeff s : ℝ)) /
      (16 : ℝ) ^ 1536 ≤ 4 * rFourThirdsInv2400 * I := by
    rw [Finset.sum_div]
    calc ∑ s ∈ Finset.Ico 2400 (4 * 1536 + 1), ((keyNormPoly 1536).coeff s : ℝ) / (16 : ℝ) ^ 1536
        ≤ ∑ s ∈ Finset.Ico 2400 (4 * 1536 + 1), I * (3 / 4 : ℝ) ^ s :=
          Finset.sum_le_sum fun s _ ↦ coeff_tail_le_fourier_integral s I rfl
      _ = I * ∑ s ∈ Finset.Ico 2400 (4 * 1536 + 1), (3 / 4 : ℝ) ^ s := (Finset.mul_sum _ _ _).symm
      _ ≤ I * (4 * rFourThirdsInv2400) := mul_le_mul_of_nonneg_left geom_tail_sum_2400 hI_nonneg
      _ = 4 * rFourThirdsInv2400 * I := mul_comm _ _
  have htwo192_pos : (0 : ℝ) < (2 : ℝ) ^ (-192 : ℤ) := by positivity
  have htwo194 : (2 : ℝ) ^ (-194 : ℤ) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-192 : ℤ) := by
    rw [show (-194 : ℤ) = -2 + (-192 : ℤ) by omega, zpow_add₀ two_ne_zero]; norm_num
  have hconst : (64 : ℝ) * ((1 / 140 : ℝ) + (8 / 10000 : ℝ)) * (481 / 1000 : ℝ) < 1 / 4 := by
    norm_num
  rw [htwo194]
  calc 16 * ((∑ s ∈ Finset.Ico 2400 (4 * 1536 + 1), ((keyNormPoly 1536).coeff s : ℝ)) /
        (16 : ℝ) ^ 1536)
      ≤ 16 * (4 * rFourThirdsInv2400 * I) := mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ ≤ 16 * (4 * rFourThirdsInv2400 * (cbdM2 ^ 768 * ((1 / 140 : ℝ) + (8 / 10000 : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left fourierIntegral_768_le
            (mul_nonneg (by norm_num) rFourThirdsInv2400_nonneg))
          (by norm_num)
    _ = 64 * ((1 / 140 : ℝ) + (8 / 10000 : ℝ)) * (cbdM2 ^ 768 * rFourThirdsInv2400) :=
        mul4_reassoc_aux _ _ _
    _ ≤ 64 * ((1 / 140 : ℝ) + (8 / 10000 : ℝ)) * ((481 / 1000 : ℝ) * (2 : ℝ) ^ (-192 : ℤ)) :=
        mul_le_mul_of_nonneg_left base96_le (by norm_num)
    _ = (64 * ((1 / 140 : ℝ) + (8 / 10000 : ℝ)) * (481 / 1000 : ℝ)) * (2 : ℝ) ^ (-192 : ℤ) :=
        (mul_assoc _ _ _).symm
    _ < (1 / 4 : ℝ) * (2 : ℝ) ^ (-192 : ℤ) := mul_lt_mul_of_pos_right hconst htwo192_pos

end ExceptionalFamilyTail

end Papers.arxiv_2609_38668
