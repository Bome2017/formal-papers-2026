module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Cheng, Baixiang Wu, Jun Xian, "Stable
   phase retrieval from short-time linear canonical transforms of signals in Gaussian
   shift-invariant spaces", arXiv:2605.07842, https://arxiv.org/abs/2605.07842. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07842.EntireMagnitude

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Local Discretization Error for STLCT Phase Retrieval

This module formalizes the local discrete STLCT approximation `𝒢_p` (`localDiscApprox`) and
proves the explicit three-term local discretization error bound (Theorem 5.1) from Section 5.2
and Appendix A.5 of `arXiv:2605.07842`.

## Main declarations

* `localDiscApprox`, `localDiscApprox_def`, `localDiscApprox_apply`
* `local_discrete_error_of_int_offset`, `local_discrete_error`

## Source correspondence

Corresponds to Section 5.2
and Appendix A.5 of
`stlct_pr_arXiv.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform Real InnerProductSpace ComplexConjugate MatrixGroups

namespace Papers.arxiv_2605_07842

/-! ### Subsection 5.2 & Appendix A.5: Local Discretization Error (Theorem 5.1) -/

/-- Local discrete approximation `𝒢_p(ξ)` of `f_ξ(p + ξ)` from finite samples `Y`
(Eq. (5.6)). -/
def localDiscApprox (A : SL(2, ℝ)) (σ β h : ℝ) (N H : ℕ) (Y : ℤ → ℤ → ℝ) (p ξ : ℝ) : ℂ :=
  (h : ℂ) * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    Complex.exp (Real.pi * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * (ξ : ℂ) /
      (A 0 1 : ℂ)) *
    (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
      (Y n k : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (h : ℂ) * (k : ℂ) / (A 0 1 : ℂ))) *
    dualTensorGaussian σ β ξ (p + ξ - (β / 2) * (n : ℝ))

theorem localDiscApprox_def (A : SL(2, ℝ)) (σ β h : ℝ) (N H : ℕ) (Y : ℤ → ℤ → ℝ) (p ξ : ℝ) :
    localDiscApprox A σ β h N H Y p ξ =
      (h : ℂ) * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Complex.exp (Real.pi * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * (ξ : ℂ) /
          (A 0 1 : ℂ)) *
        (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          (Y n k : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (h : ℂ) * (k : ℂ) / (A 0 1 : ℂ))) *
        dualTensorGaussian σ β ξ (p + ξ - (β / 2) * (n : ℝ)) := by rfl

@[simp, grind =]
theorem localDiscApprox_apply (A : SL(2, ℝ)) (σ β h : ℝ) (N H : ℕ) (Y : ℤ → ℤ → ℝ) (p ξ : ℝ) :
    localDiscApprox A σ β h N H Y p ξ =
      (h : ℂ) * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Complex.exp (Real.pi * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * (ξ : ℂ) /
          (A 0 1 : ℂ)) *
        (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          (Y n k : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (h : ℂ) * (k : ℂ) / (A 0 1 : ℂ))) *
        dualTensorGaussian σ β ξ (p + ξ - (β / 2) * (n : ℝ)) := by rfl

private lemma tsum_int_eq_add_negSucc {f : ℤ → ℝ} (hf : Summable f) :
    (∑' n : ℤ, f n) = (∑' m : ℕ, f m) + (∑' m : ℕ, f (Int.negSucc m)) := by
  have h1 : Summable ((fun c ↦ f (Equiv.intEquivNatSumNat.symm c)) ∘ Sum.inl) :=
    (summable_int_iff_summable_nat_and_neg.mp hf).1
  have h2 : Summable ((fun c ↦ f (Equiv.intEquivNatSumNat.symm c)) ∘ Sum.inr) :=
    hf.comp_injective fun _ _ h ↦ Int.negSucc.inj h
  rw [← Equiv.intEquivNatSumNat.symm.tsum_eq, h1.tsum_sum h2]
  rfl

private lemma tsum_gaussian_tail_int_le {p_rate : ℝ} (hp : 0 < p_rate) {H : ℕ} {x₀ h q : ℝ}
    (hh : 0 < h) (hq : 0 ≤ q) (hx₀ : |x₀| ≤ h * ((H : ℝ) - q)) :
    (∑' k : ℤ, if (H : ℝ) < |(k : ℝ)| then Real.exp (-p_rate * (h * (k : ℝ) - x₀) ^ 2) else 0) ≤
      Real.sqrt (Real.pi / p_rate) * Real.exp (-p_rate * (h * q) ^ 2) / h := by
  let p' : ℝ := p_rate * h ^ 2
  have hp' : 0 < p' := by dsimp only [p']; positivity
  obtain ⟨hs_z, hsum_z⟩ := summable_and_tsum_exp_neg_mul_add_sq_le hp' 0
  have hs_nat : Summable fun m : ℕ ↦ Real.exp (-p' * ((m + 1 : ℕ) : ℝ) ^ 2) := by
    have h1 := (summable_int_iff_summable_nat_and_neg.mp hs_z).1
    exact ((summable_nat_add_iff 1).mpr h1).congr fun m ↦ by simp
  have htwo_tail :
      2 * (∑' m : ℕ, Real.exp (-p' * ((m + 1 : ℕ) : ℝ) ^ 2)) ≤ Real.sqrt (Real.pi / p') := by
    have hsplit : (∑' n : ℤ, Real.exp (-p' * ((n : ℝ) + 0) ^ 2)) =
        1 + 2 * ∑' m : ℕ, Real.exp (-p' * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      rw [tsum_int_eq_add_negSucc hs_z]
      have hpos_sum : (∑' m : ℕ, Real.exp (-p' * (((m : ℤ) : ℝ) + 0) ^ 2)) =
          1 + ∑' m : ℕ, Real.exp (-p' * ((m + 1 : ℕ) : ℝ) ^ 2) := by
        have h := (summable_int_iff_summable_nat_and_neg.mp hs_z).1.sum_add_tsum_nat_add 1
        rw [← h, Finset.sum_range_one]
        simp only [Nat.cast_zero, Int.cast_zero, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
          Real.exp_zero]
        congr 1
      have hneg_sum : (∑' m : ℕ, Real.exp (-p' * ((Int.negSucc m : ℝ) + 0) ^ 2)) =
          ∑' m : ℕ, Real.exp (-p' * ((m + 1 : ℕ) : ℝ) ^ 2) := by
        refine tsum_congr fun m ↦ ?_
        congr 1
        have hc : (Int.negSucc m : ℝ) = -((m + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hc]; ring
      rw [hpos_sum, hneg_sum]; ring
    linarith [hsum_z]
  let f : ℤ → ℝ := fun k ↦
    if (H : ℝ) < |(k : ℝ)| then Real.exp (-p_rate * (h * (k : ℝ) - x₀) ^ 2) else 0
  have hf_term_pos (m : ℕ) :
      f ((m + (H + 1) : ℕ) : ℤ) ≤
        Real.exp (-p_rate * (h * q) ^ 2) * Real.exp (-p' * ((m + 1 : ℕ) : ℝ) ^ 2) := by
    dsimp only [f]
    have hgt : (H : ℝ) < |(((m + (H + 1) : ℕ) : ℤ) : ℝ)| := by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : H < m + (H + 1))
    rw [ite_eq_left hgt, ← Real.exp_add, Real.exp_le_exp]
    have hcast : (((m + (H + 1) : ℕ) : ℤ) : ℝ) = (H : ℝ) + ((m + 1 : ℕ) : ℝ) := by
      push_cast; ring
    have hdiff : h * (q + ((m + 1 : ℕ) : ℝ)) ≤ h * (((m + (H + 1) : ℕ) : ℤ) : ℝ) - x₀ := by
      rw [hcast]; linarith [(abs_le.mp hx₀).2]
    have hsq1 : (h * (q + ((m + 1 : ℕ) : ℝ))) ^ 2 ≤
        (h * (((m + (H + 1) : ℕ) : ℤ) : ℝ) - x₀) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiff 2
    have hsq2 : (h * q) ^ 2 + h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 ≤
        (h * (q + ((m + 1 : ℕ) : ℝ))) ^ 2 := by
      have : 0 ≤ 2 * h ^ 2 * q * ((m + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    dsimp only [p']; nlinarith
  have hf_term_neg (m : ℕ) :
      f (Int.negSucc (m + H)) ≤
        Real.exp (-p_rate * (h * q) ^ 2) * Real.exp (-p' * ((m + 1 : ℕ) : ℝ) ^ 2) := by
    dsimp only [f]
    have hc : (Int.negSucc (m + H) : ℝ) = -((H : ℝ) + ((m + 1 : ℕ) : ℝ)) := by push_cast; ring
    have hgt : (H : ℝ) < |(Int.negSucc (m + H) : ℝ)| := by
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [hc, abs_neg, abs_of_pos (by positivity)]; linarith
    rw [ite_eq_left hgt, ← Real.exp_add, Real.exp_le_exp]
    have hdiff : h * (q + ((m + 1 : ℕ) : ℝ)) ≤ -(h * (Int.negSucc (m + H) : ℝ) - x₀) := by
      rw [hc]; linarith [(abs_le.mp hx₀).1]
    have hsq1 : (h * (q + ((m + 1 : ℕ) : ℝ))) ^ 2 ≤
        (h * (Int.negSucc (m + H) : ℝ) - x₀) ^ 2 := by
      rw [← neg_sq (h * (Int.negSucc (m + H) : ℝ) - x₀)]
      exact pow_le_pow_left₀ (by positivity) hdiff 2
    have hsq2 : (h * q) ^ 2 + h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 ≤
        (h * (q + ((m + 1 : ℕ) : ℝ))) ^ 2 := by
      have : 0 ≤ 2 * h ^ 2 * q * ((m + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    dsimp only [p']; nlinarith
  have hf_nat : Summable fun j : ℕ ↦ f (j : ℤ) := by
    refine (summable_nat_add_iff (H + 1)).mp <|
      Summable.of_nonneg_of_le (fun m ↦ by dsimp only [f]; split_ifs <;> positivity)
        hf_term_pos (hs_nat.mul_left _)
  have hf_neg : Summable fun j : ℕ ↦ f (Int.negSucc j) := by
    refine (summable_nat_add_iff H).mp <|
      Summable.of_nonneg_of_le (fun m ↦ by dsimp only [f]; split_ifs <;> positivity)
        hf_term_neg (hs_nat.mul_left _)
  have hf_sum : Summable f := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hf_nat, ?_⟩
    refine (summable_nat_add_iff 1).mp (hf_neg.congr fun j ↦ ?_)
    congr 1
  change (∑' k : ℤ, f k) ≤ _
  rw [tsum_int_eq_add_negSucc hf_sum, ← hf_nat.sum_add_tsum_nat_add (H + 1),
    ← hf_neg.sum_add_tsum_nat_add H]
  have hz1 : (∑ j ∈ Finset.range (H + 1), f j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
    rw [Finset.mem_range] at hj
    have hle : |((j : ℤ) : ℝ)| ≤ (H : ℝ) := by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : j ≤ H)
    dsimp only [f]; rw [ite_eq_right (not_lt.mpr hle)]
  have hz2 : (∑ j ∈ Finset.range H, f (Int.negSucc j)) = 0 := Finset.sum_eq_zero fun j hj ↦ by
    rw [Finset.mem_range] at hj
    have hc : (Int.negSucc j : ℝ) = -((j + 1 : ℕ) : ℝ) := by push_cast; ring
    have hle : |(Int.negSucc j : ℝ)| ≤ (H : ℝ) := by
      rw [hc, abs_neg, abs_of_pos (by positivity)]; exact_mod_cast (by omega : j + 1 ≤ H)
    dsimp only [f]; rw [ite_eq_right (not_lt.mpr hle)]
  rw [hz1, hz2, zero_add, zero_add]
  have ht1 : (∑' m : ℕ, f ((m + (H + 1) : ℕ) : ℤ)) ≤
      Real.exp (-p_rate * (h * q) ^ 2) * ∑' m : ℕ, Real.exp (-p' * ((m + 1 : ℕ) : ℝ) ^ 2) := by
    rw [← tsum_mul_left]
    exact ((summable_nat_add_iff (H + 1)).mpr hf_nat).tsum_le_tsum hf_term_pos (hs_nat.mul_left _)
  have ht2 : (∑' m : ℕ, f (Int.negSucc (m + H))) ≤
      Real.exp (-p_rate * (h * q) ^ 2) * ∑' m : ℕ, Real.exp (-p' * ((m + 1 : ℕ) : ℝ) ^ 2) := by
    rw [← tsum_mul_left]
    exact ((summable_nat_add_iff H).mpr hf_neg).tsum_le_tsum hf_term_neg (hs_nat.mul_left _)
  have hsqrt_p' : Real.sqrt (Real.pi / p') = Real.sqrt (Real.pi / p_rate) / h := by
    have hdiv : Real.pi / p' = (Real.pi / p_rate) * (1 / h) ^ 2 := by
      dsimp only [p']; field_simp [hp.ne', hh.ne']
    rw [hdiv, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  calc (∑' m : ℕ, f ((m + (H + 1) : ℕ) : ℤ)) + ∑' m : ℕ, f (Int.negSucc (m + H))
      ≤ Real.exp (-p_rate * (h * q) ^ 2) *
          (2 * ∑' m : ℕ, Real.exp (-p' * ((m + 1 : ℕ) : ℝ) ^ 2)) := by linarith
    _ ≤ Real.exp (-p_rate * (h * q) ^ 2) * Real.sqrt (Real.pi / p') :=
        mul_le_mul_of_nonneg_left htwo_tail (Real.exp_nonneg _)
    _ = Real.sqrt (Real.pi / p_rate) * Real.exp (-p_rate * (h * q) ^ 2) / h := by
        rw [hsqrt_p']; ring

/-- General integer-offset form of **Theorem 5.1**:
holds for every `N : ℕ` (including negative integer offset `m := (N : ℤ) - ⌈(2 / β) (s + r / 2)⌉`)
and every `H : ℕ` with `(⌈|a| β N / (2 h)⌉ : ℤ) + q ≤ H` (`q : ℕ`). -/
theorem local_discrete_error_of_int_offset {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β s r h : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hs : 0 < s) (hr : 0 < r) (hh : 0 < h)
    {c : ℤ → ℂ} (hc : Memℓp c ⊤) (η : ℤ → ℤ → ℝ) (N H q : ℕ)
    (hH : ⌈|A 0 0| * β * (N : ℝ) / (2 * h)⌉ + (q : ℤ) ≤ (H : ℤ))
    {p ξ : ℝ} (hp : p ∈ Set.Icc (-s) s) (hξ : ξ ∈ Set.Icc (-r) r) :
    let f := shiftInvariantSeries (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) β c
    let Y := noisyStlctSamples A σ β h f η
    let K := dualDecayConst σ β
    let ν := dualDecayRate σ β
    let m : ℤ := (N : ℤ) - ⌈(2 / β) * (s + r / 2)⌉
    ‖tensorProd f ξ (p + ξ) - localDiscApprox A σ β h N H Y p ξ‖ ≤
      K * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) *
        ((4 * Real.sqrt Real.pi * σ / (ν * β)) * seqSupNorm c ^ 2 *
            (1 + 2 * Real.sqrt (2 * Real.pi) * σ / β) ^ 2 * Real.exp (-(ν * β / 2) * (m : ℝ)) +
          2 * Real.sqrt 2 * h * (1 + 2 / (ν * β)) * sampleMatrixInfNorm N H η +
          2 * Real.sqrt Real.pi * σ * seqSupNorm c ^ 2 *
            (1 + 2 * Real.sqrt (2 * Real.pi) * σ / β) ^ 2 * (1 + 2 / (ν * β)) *
            (2 * Real.exp (1 + |ξ| / σ) / (Real.exp (A 0 1 / (σ * h)) - 1) +
              Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2))) := by
  intro f Y K ν m
  have hK : 0 < K := dualDecayConst_pos hσ hβ
  have hν : 0 < ν := dualDecayRate_pos hσ hβ
  have hf_mem : MemShiftInvariantInfty σ β f :=
    memShiftInvariantInfty_shiftInvariantSeries hσ hβ hc
  let C_c : ℝ := seqSupNorm c ^ 2 * (1 + 2 * Real.sqrt (2 * Real.pi) * σ / β) ^ 2
  have hCc_nn : 0 ≤ C_c := by dsimp only [C_c]; positivity
  -- Step 1: Strip bound and trapezoidal discretization for `W_{x, ξ}`
  let W : ℝ → ℂ → ℂ := fun x z ↦
    stlctMagComplex A σ β c x z *
      Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z / (A 0 1 : ℂ))
  have hV_bound (x t y : ℝ) :
      ‖trigSeriesComplex A σ β c x ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C_c * Real.exp (2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) := by
    let rate : ℝ := β ^ 2 / (8 * σ ^ 2)
    have hrate : 0 < rate := by dsimp only [rate]; positivity
    let α : ℝ := 4 * Real.pi * σ ^ 2 * y / (A 0 1 * β)
    obtain ⟨hs_v, hsum_v⟩ := summable_and_tsum_exp_neg_mul_add_sq_le hrate α
    let B₁ : ℝ := seqSupNorm c ^ 2 * (1 + σ * Real.sqrt (2 * Real.pi) / β)
    have hterm (ℓ : ℤ) :
        ‖trigCoeff A σ β c x ℓ *
            Complex.exp (Real.pi * Complex.I * ((β * (ℓ : ℝ) / A 0 1 : ℝ) : ℂ) *
              ((t : ℂ) + (y : ℂ) * Complex.I))‖ ≤
          (B₁ * Real.exp (2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2)) *
            Real.exp (-rate * ((ℓ : ℝ) + α) ^ 2) := by
      rw [norm_mul, Complex.norm_exp]
      have hre : (Real.pi * Complex.I * ((β * (ℓ : ℝ) / A 0 1 : ℝ) : ℂ) *
          ((t : ℂ) + (y : ℂ) * Complex.I)).re =
          -(Real.pi * β * (ℓ : ℝ) * y / A 0 1) := by
        simp only [mul_re, mul_im, add_re, add_im, Complex.I_re, Complex.I_im,
          ofReal_re, ofReal_im]
        ring
      have hexp_sq :
          -β ^ 2 * (ℓ : ℝ) ^ 2 / (8 * σ ^ 2) + -(Real.pi * β * (ℓ : ℝ) * y / A 0 1) =
            2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2 + (-rate * ((ℓ : ℝ) + α) ^ 2) := by
        dsimp only [rate, α]; field_simp [hσ.ne', hβ.ne', hb.ne']; ring
      rw [hre]
      calc ‖trigCoeff A σ β c x ℓ‖ * Real.exp (-(Real.pi * β * (ℓ : ℝ) * y / A 0 1))
          ≤ (B₁ * Real.exp (-β ^ 2 * (ℓ : ℝ) ^ 2 / (8 * σ ^ 2))) *
              Real.exp (-(Real.pi * β * (ℓ : ℝ) * y / A 0 1)) :=
            mul_le_mul_of_nonneg_right (norm_trigCoeff_le A hσ hβ hc x ℓ) (Real.exp_nonneg _)
        _ = B₁ * Real.exp (-β ^ 2 * (ℓ : ℝ) ^ 2 / (8 * σ ^ 2) +
              -(Real.pi * β * (ℓ : ℝ) * y / A 0 1)) := by rw [mul_assoc, ← Real.exp_add]
        _ = _ := by rw [hexp_sq, Real.exp_add]; ring
    have hs_norm : Summable fun ℓ : ℤ ↦
        ‖trigCoeff A σ β c x ℓ *
          Complex.exp (Real.pi * Complex.I * ((β * (ℓ : ℝ) / A 0 1 : ℝ) : ℂ) *
            ((t : ℂ) + (y : ℂ) * Complex.I))‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hs_v.mul_left _)
    have hsqrt_v : Real.sqrt (Real.pi / rate) = 2 * Real.sqrt (2 * Real.pi) * σ / β := by
      have hdiv : Real.pi / rate = 8 * Real.pi * (σ / β) ^ 2 := by
        dsimp only [rate]; field_simp [hσ.ne', hβ.ne']
      have h8 : Real.sqrt (8 * Real.pi) = 2 * Real.sqrt (2 * Real.pi) := by
        rw [show (8 * Real.pi : ℝ) = 2 ^ 2 * (2 * Real.pi) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
      rw [hdiv, Real.sqrt_mul (by positivity), h8, Real.sqrt_sq (div_pos hσ hβ).le]; ring
    have hB1_le : B₁ * (1 + Real.sqrt (Real.pi / rate)) ≤ C_c := by
      rw [hsqrt_v]; dsimp only [B₁, C_c]
      have hfac : 1 + σ * Real.sqrt (2 * Real.pi) / β ≤
          1 + 2 * Real.sqrt (2 * Real.pi) * σ / β := by
        have hpos : 0 ≤ Real.sqrt (2 * Real.pi) * σ / β := by positivity
        have hcomm : σ * Real.sqrt (2 * Real.pi) / β = Real.sqrt (2 * Real.pi) * σ / β := by ring
        have h2 : 2 * Real.sqrt (2 * Real.pi) * σ / β =
            2 * (Real.sqrt (2 * Real.pi) * σ / β) := by ring
        rw [hcomm, h2]; linarith
      rw [sq (1 + 2 * Real.sqrt (2 * Real.pi) * σ / β), mul_assoc (seqSupNorm c ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hfac (by positivity)) (by positivity)
    rw [trigSeriesComplex_apply]
    calc ‖∑' ℓ : ℤ, trigCoeff A σ β c x ℓ *
            Complex.exp (Real.pi * Complex.I * ((β * (ℓ : ℝ) / A 0 1 : ℝ) : ℂ) *
              ((t : ℂ) + (y : ℂ) * Complex.I))‖
        ≤ (B₁ * Real.exp (2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2)) *
            ∑' ℓ : ℤ, Real.exp (-rate * ((ℓ : ℝ) + α) ^ 2) := by
          refine (norm_tsum_le_tsum_norm hs_norm).trans ?_
          rw [← tsum_mul_left]
          exact hs_norm.tsum_le_tsum hterm (hs_v.mul_left _)
      _ ≤ (B₁ * Real.exp (2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2)) *
            (1 + Real.sqrt (Real.pi / rate)) :=
          mul_le_mul_of_nonneg_left hsum_v (by positivity)
      _ = (B₁ * (1 + Real.sqrt (Real.pi / rate))) *
            Real.exp (2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) := by ring
      _ ≤ C_c * Real.exp (2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) :=
          mul_le_mul_of_nonneg_right hB1_le (Real.exp_nonneg _)
  have hW_bound (x t y : ℝ) :
      ‖W x ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (Real.pi * σ ^ 2 / A 0 1) * C_c *
          Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 / (A 0 1) ^ 2) * (t - A 0 0 * x) ^ 2) *
          Real.exp (4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) *
          Real.exp (2 * Real.pi * ξ * y / A 0 1) := by
    dsimp only [W]
    rw [stlctMagComplex_apply, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-((2 * Real.pi ^ 2 * σ ^ 2 / (A 0 1) ^ 2 : ℝ) : ℂ) *
        (((t : ℂ) + (y : ℂ) * Complex.I) - ((A 0 0 * x : ℝ) : ℂ)) ^ 2).re =
        -(2 * Real.pi ^ 2 * σ ^ 2 / (A 0 1) ^ 2) * (t - A 0 0 * x) ^ 2 +
          2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2 := by
      simp only [sq, neg_re, neg_im, mul_re, mul_im, add_re, add_im, sub_re, sub_im,
        Complex.I_re, Complex.I_im, ofReal_re, ofReal_im]
      ring
    have hre2 : (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I) /
        (A 0 1 : ℂ)).re = 2 * Real.pi * ξ * y / A 0 1 := by
      have hdiv : -2 * Real.pi * Complex.I * (ξ : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I) /
          (A 0 1 : ℂ) =
          ((-2 * Real.pi * ξ / A 0 1 : ℝ) : ℂ) * Complex.I *
            ((t : ℂ) + (y : ℂ) * Complex.I) := by push_cast; ring
      rw [hdiv]
      simp only [mul_re, mul_im, add_re, add_im, Complex.I_re, Complex.I_im,
        ofReal_re, ofReal_im]
      ring
    rw [hre1, hre2, Real.exp_add]
    calc Real.pi * σ ^ 2 / A 0 1 *
          (Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 / (A 0 1) ^ 2) * (t - A 0 0 * x) ^ 2) *
            Real.exp (2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2)) *
          ‖trigSeriesComplex A σ β c x ((t : ℂ) + (y : ℂ) * Complex.I)‖ *
          Real.exp (2 * Real.pi * ξ * y / A 0 1)
        ≤ Real.pi * σ ^ 2 / A 0 1 *
            (Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 / (A 0 1) ^ 2) * (t - A 0 0 * x) ^ 2) *
              Real.exp (2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2)) *
            (C_c * Real.exp (2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2)) *
            Real.exp (2 * Real.pi * ξ * y / A 0 1) := by
          gcongr; exact hV_bound x t y
      _ = _ := by
          have hex : Real.exp (2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) *
              Real.exp (2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) =
              Real.exp (4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.pi * σ ^ 2 / A 0 1 *
                (Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 / (A 0 1) ^ 2) * (t - A 0 0 * x) ^ 2) *
                  Real.exp (2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2)) *
                (C_c * Real.exp (2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2)) *
                Real.exp (2 * Real.pi * ξ * y / A 0 1)
              = (Real.pi * σ ^ 2 / A 0 1) * C_c *
                  Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 / (A 0 1) ^ 2) * (t - A 0 0 * x) ^ 2) *
                  (Real.exp (2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) *
                    Real.exp (2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2)) *
                  Real.exp (2 * Real.pi * ξ * y / A 0 1) := by ring
            _ = _ := by rw [hex]
  let ζ : ℝ := A 0 1 / (2 * Real.pi * σ)
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  let M_strip : ℝ := Real.sqrt (Real.pi / 2) * σ * C_c * Real.exp (1 + |ξ| / σ)
  have hW_diff (x : ℝ) : Differentiable ℂ (W x) :=
    (differentiable_stlctMagComplex hb hσ hβ hc x).mul
      (Complex.differentiable_exp.comp
        ((differentiable_id.const_mul (-2 * Real.pi * Complex.I * (ξ : ℂ))).div_const _))
  have hW_int (x y : ℝ) : Integrable (fun t : ℝ ↦ W x ((t : ℂ) + (y : ℂ) * Complex.I)) volume := by
    have hcont : Continuous (fun t : ℝ ↦ W x ((t : ℂ) + (y : ℂ) * Complex.I)) :=
      (hW_diff x).continuous.comp (by fun_prop)
    have hdom : Integrable (fun t : ℝ ↦
        (Real.pi * σ ^ 2 / A 0 1) * C_c *
          Real.exp (4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) *
          Real.exp (2 * Real.pi * ξ * y / A 0 1) *
          Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 / (A 0 1) ^ 2) * (t - A 0 0 * x) ^ 2)) volume :=
      (((integrable_exp_neg_mul_sq
        (by positivity : 0 < 2 * Real.pi ^ 2 * σ ^ 2 / (A 0 1) ^ 2)).comp_sub_right
        (A 0 0 * x)).const_mul _)
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    refine (hW_bound x t y).trans_eq (by ring)
  have hW_L1_y (x y : ℝ) :
      (∫ t : ℝ, ‖W x ((t : ℂ) + (y : ℂ) * Complex.I)‖) ≤
        Real.sqrt (Real.pi / 2) * σ * C_c *
          Real.exp (4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) *
          Real.exp (2 * Real.pi * ξ * y / A 0 1) := by
    let p_g : ℝ := 2 * Real.pi ^ 2 * σ ^ 2 / (A 0 1) ^ 2
    have hp_g : 0 < p_g := by dsimp only [p_g]; positivity
    have hdom : Integrable (fun t : ℝ ↦
        (Real.pi * σ ^ 2 / A 0 1) * C_c *
          Real.exp (4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) *
          Real.exp (2 * Real.pi * ξ * y / A 0 1) *
          Real.exp (-p_g * (t - A 0 0 * x) ^ 2)) volume :=
      (((integrable_exp_neg_mul_sq hp_g).comp_sub_right (A 0 0 * x)).const_mul _)
    have hg_eval : (∫ t : ℝ, Real.exp (-p_g * (t - A 0 0 * x) ^ 2)) =
        A 0 1 / (Real.sqrt (2 * Real.pi) * σ) := by
      rw [integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-p_g * t ^ 2)), integral_gaussian p_g]
      have hdiv : Real.pi / p_g = (A 0 1) ^ 2 / (2 * Real.pi * σ ^ 2) := by
        dsimp only [p_g]; field_simp [hb.ne', hσ.ne']
      rw [hdiv, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hb.le,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
    have hpre_simp : (Real.pi * σ ^ 2 / A 0 1) * (A 0 1 / (Real.sqrt (2 * Real.pi) * σ)) =
        Real.sqrt (Real.pi / 2) * σ := by
      have hrt : Real.pi / Real.sqrt (2 * Real.pi) = Real.sqrt (Real.pi / 2) := by
        refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
        rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [Real.pi_pos.ne']
      calc (Real.pi * σ ^ 2 / A 0 1) * (A 0 1 / (Real.sqrt (2 * Real.pi) * σ))
          = (Real.pi / Real.sqrt (2 * Real.pi)) * σ := by field_simp [hb.ne', hσ.ne']
        _ = Real.sqrt (Real.pi / 2) * σ := by rw [hrt]
    calc (∫ t : ℝ, ‖W x ((t : ℂ) + (y : ℂ) * Complex.I)‖)
        ≤ ∫ t : ℝ, (Real.pi * σ ^ 2 / A 0 1) * C_c *
            Real.exp (4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) *
            Real.exp (2 * Real.pi * ξ * y / A 0 1) *
            Real.exp (-p_g * (t - A 0 0 * x) ^ 2) :=
          integral_mono (hW_int x y).norm hdom fun t ↦
            (hW_bound x t y).trans_eq (by dsimp [p_g]; ring)
      _ = (Real.pi * σ ^ 2 / A 0 1) * C_c *
            Real.exp (4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) *
            Real.exp (2 * Real.pi * ξ * y / A 0 1) *
            (A 0 1 / (Real.sqrt (2 * Real.pi) * σ)) := by
          rw [integral_const_mul, hg_eval]
      _ = _ := by
          calc (Real.pi * σ ^ 2 / A 0 1) * C_c *
                Real.exp (4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) *
                Real.exp (2 * Real.pi * ξ * y / A 0 1) *
                (A 0 1 / (Real.sqrt (2 * Real.pi) * σ))
              = ((Real.pi * σ ^ 2 / A 0 1) * (A 0 1 / (Real.sqrt (2 * Real.pi) * σ))) * C_c *
                  Real.exp (4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) *
                  Real.exp (2 * Real.pi * ξ * y / A 0 1) := by ring
            _ = _ := by rw [hpre_simp]
  have hW_strip_L1 (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo (-ζ) ζ) :
      (∫ t : ℝ, ‖W x ((t : ℂ) + (y : ℂ) * Complex.I)‖) ≤ M_strip := by
    have hy_abs : |y| ≤ ζ := le_of_lt (abs_lt.mpr hy)
    have hy1 : 4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2 ≤ 1 := by
      have hysq : y ^ 2 ≤ ζ ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy_abs 2
      calc 4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2
          ≤ 4 * Real.pi ^ 2 * σ ^ 2 * ζ ^ 2 / (A 0 1) ^ 2 := by gcongr
        _ = 1 := by dsimp only [ζ]; field_simp [hb.ne', hσ.ne']; ring
    have hy2 : 2 * Real.pi * ξ * y / A 0 1 ≤ |ξ| / σ := by
      calc 2 * Real.pi * ξ * y / A 0 1
          ≤ |2 * Real.pi * ξ * y / A 0 1| := le_abs_self _
        _ = 2 * Real.pi * |ξ| * |y| / A 0 1 := by
            rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos hb]
        _ ≤ 2 * Real.pi * |ξ| * ζ / A 0 1 := by gcongr
        _ = |ξ| / σ := by dsimp only [ζ]; field_simp [hb.ne', hσ.ne']
    refine (hW_L1_y x y).trans ?_
    have h12 : Real.exp (4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) *
        Real.exp (2 * Real.pi * ξ * y / A 0 1) ≤ Real.exp (1 + |ξ| / σ) := by
      rw [Real.exp_add]
      exact mul_le_mul (Real.exp_le_exp.mpr hy1) (Real.exp_le_exp.mpr hy2)
        (Real.exp_nonneg _) (Real.exp_nonneg _)
    calc Real.sqrt (Real.pi / 2) * σ * C_c *
          Real.exp (4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) *
          Real.exp (2 * Real.pi * ξ * y / A 0 1)
        = (Real.sqrt (Real.pi / 2) * σ * C_c) *
            (Real.exp (4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) *
              Real.exp (2 * Real.pi * ξ * y / A 0 1)) := by ring
      _ ≤ M_strip := mul_le_mul_of_nonneg_left h12 (by positivity)
  have hW_decay (x : ℝ) : ∀ b₀ ∈ Set.Ioo 0 ζ, ∀ ε₀ > 0, ∃ R : ℝ,
      ∀ t : ℝ, R ≤ |t| → ∀ y ∈ Set.Icc (-b₀) b₀,
        ‖W x ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ε₀ := by
    intro b₀ hb₀ ε₀ hε₀
    let K_w : ℝ := (Real.pi * σ ^ 2 / A 0 1) * C_c * Real.exp (1 + |ξ| / σ) + 1
    have hKw_pos : 0 < K_w := by dsimp only [K_w]; positivity
    let p_g : ℝ := 2 * Real.pi ^ 2 * σ ^ 2 / (A 0 1) ^ 2
    have hp_g : 0 < p_g := by dsimp only [p_g]; positivity
    let R_shift : ℝ := Real.sqrt (max 0 (Real.log (K_w / ε₀) / p_g))
    refine ⟨|A 0 0 * x| + R_shift, fun t ht y hy ↦ ?_⟩
    have hy_oo : y ∈ Set.Ioo (-ζ) ζ := ⟨by linarith [hy.1, hb₀.2], by linarith [hy.2, hb₀.2]⟩
    have hy_abs : |y| ≤ ζ := le_of_lt (abs_lt.mpr hy_oo)
    have hy1 : 4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2 ≤ 1 := by
      have hysq : y ^ 2 ≤ ζ ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy_abs 2
      calc 4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2
          ≤ 4 * Real.pi ^ 2 * σ ^ 2 * ζ ^ 2 / (A 0 1) ^ 2 := by gcongr
        _ = 1 := by dsimp only [ζ]; field_simp [hb.ne', hσ.ne']; ring
    have hy2 : 2 * Real.pi * ξ * y / A 0 1 ≤ |ξ| / σ := by
      calc 2 * Real.pi * ξ * y / A 0 1
          ≤ |2 * Real.pi * ξ * y / A 0 1| := le_abs_self _
        _ = 2 * Real.pi * |ξ| * |y| / A 0 1 := by
            rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos hb]
        _ ≤ 2 * Real.pi * |ξ| * ζ / A 0 1 := by gcongr
        _ = |ξ| / σ := by dsimp only [ζ]; field_simp [hb.ne', hσ.ne']
    have hdiff_t : R_shift ≤ |t - A 0 0 * x| := by
      have htri : |t| ≤ |t - A 0 0 * x| + |A 0 0 * x| := by
        simpa using abs_add_le (t - A 0 0 * x) (A 0 0 * x)
      linarith
    have hsq_ge : Real.log (K_w / ε₀) / p_g ≤ (t - A 0 0 * x) ^ 2 := by
      have h1 : R_shift ^ 2 ≤ |t - A 0 0 * x| ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiff_t 2
      rw [sq_abs] at h1
      have h2 : max 0 (Real.log (K_w / ε₀) / p_g) = R_shift ^ 2 :=
        (Real.sq_sqrt (le_max_left 0 _)).symm
      exact (le_max_right 0 _).trans (h2.trans_le h1)
    have hexp_le : Real.exp (-p_g * (t - A 0 0 * x) ^ 2) ≤ ε₀ / K_w := by
      have hmul := (div_le_iff₀ hp_g).mp hsq_ge
      have hlog_inv : Real.log (ε₀ / K_w) = -Real.log (K_w / ε₀) := by
        rw [← inv_div, Real.log_inv]
      have hneg : -p_g * (t - A 0 0 * x) ^ 2 ≤ Real.log (ε₀ / K_w) := by linarith
      exact (Real.exp_le_exp.mpr hneg).trans_eq (Real.exp_log (div_pos hε₀ hKw_pos))
    calc ‖W x ((t : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ (Real.pi * σ ^ 2 / A 0 1) * C_c * Real.exp (1 + |ξ| / σ) *
            Real.exp (-p_g * (t - A 0 0 * x) ^ 2) := by
          refine (hW_bound x t y).trans ?_
          rw [Real.exp_add]
          have h12 : Real.exp (4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) *
              Real.exp (2 * Real.pi * ξ * y / A 0 1) ≤ Real.exp 1 * Real.exp (|ξ| / σ) :=
            mul_le_mul (Real.exp_le_exp.mpr hy1) (Real.exp_le_exp.mpr hy2)
              (Real.exp_nonneg _) (Real.exp_nonneg _)
          calc (Real.pi * σ ^ 2 / A 0 1) * C_c *
                Real.exp (-p_g * (t - A 0 0 * x) ^ 2) *
                Real.exp (4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) *
                Real.exp (2 * Real.pi * ξ * y / A 0 1)
              = (Real.pi * σ ^ 2 / A 0 1) * C_c * Real.exp (-p_g * (t - A 0 0 * x) ^ 2) *
                  (Real.exp (4 * Real.pi ^ 2 * σ ^ 2 * y ^ 2 / (A 0 1) ^ 2) *
                    Real.exp (2 * Real.pi * ξ * y / A 0 1)) := by ring
            _ ≤ (Real.pi * σ ^ 2 / A 0 1) * C_c * Real.exp (-p_g * (t - A 0 0 * x) ^ 2) *
                  (Real.exp 1 * Real.exp (|ξ| / σ)) :=
                mul_le_mul_of_nonneg_left h12 (by positivity)
            _ = _ := by ring
      _ ≤ K_w * (ε₀ / K_w) :=
          mul_le_mul (by dsimp only [K_w]; linarith) hexp_le (Real.exp_nonneg _) hKw_pos.le
      _ = ε₀ := mul_div_cancel₀ ε₀ hKw_pos.ne'
  -- Step 1 + Step 2 combined quadrature + cutoff error for `n ∈ [-N, N]`
  have hquad_cutoff {n : ℤ} (hn : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
      ‖(∫ t : ℝ, W ((β / 2) * (n : ℝ)) (t : ℂ)) -
          trapezoidalTrunc h H (fun t : ℝ ↦ W ((β / 2) * (n : ℝ)) (t : ℂ))‖ ≤
        Real.sqrt (Real.pi / 2) * σ * C_c *
          (2 * Real.exp (1 + |ξ| / σ) / (Real.exp (A 0 1 / (σ * h)) - 1) +
            Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2)) := by
    let x : ℝ := (β / 2) * (n : ℝ)
    have hsum_k : Summable (fun k : ℤ ↦ W x ((((k : ℝ) * h : ℝ) : ℂ))) :=
      Approximation.summable_int_of_strip hζ hh (hW_diff x).differentiableOn
        (fun y _ ↦ hW_int x y) (fun y hy ↦ hW_strip_L1 x hy)
    have hdisc_raw := Approximation.tsum_sub_integral_le_of_strip hζ hh
      (hW_diff x).differentiableOn (fun y _ ↦ hW_int x y) (fun y hy ↦ hW_strip_L1 x hy)
      (hW_decay x)
    have hexp_arg : 2 * Real.pi * ζ / h = A 0 1 / (σ * h) := by
      dsimp only [ζ]; field_simp [hb.ne', hσ.ne', hh.ne']
    have hdisc :
        ‖(∫ t : ℝ, W x (t : ℂ)) - trapezoidalInf h (fun t : ℝ ↦ W x (t : ℂ))‖ ≤
          Real.sqrt (Real.pi / 2) * σ * C_c *
            (2 * Real.exp (1 + |ξ| / σ) / (Real.exp (A 0 1 / (σ * h)) - 1)) := by
      have htrap : trapezoidalInf h (fun t : ℝ ↦ W x (t : ℂ)) =
          (h : ℂ) * ∑' k : ℤ, W x ((((k : ℝ) * h : ℝ) : ℂ)) := by
        rw [trapezoidalInf_apply]; congr 1; refine tsum_congr fun k ↦ by rw [mul_comm]
      rw [norm_sub_rev, htrap]
      refine hdisc_raw.trans_eq ?_
      rw [hexp_arg]; dsimp only [M_strip]; ring
    have hcutoff :
        ‖trapezoidalInf h (fun t : ℝ ↦ W x (t : ℂ)) -
            trapezoidalTrunc h H (fun t : ℝ ↦ W x (t : ℂ))‖ ≤
          Real.sqrt (Real.pi / 2) * σ * C_c *
            Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2) := by
      let g_k : ℤ → ℂ := fun k ↦ W x ((h * (k : ℝ) : ℝ) : ℂ)
      have hgk_sum : Summable g_k := hsum_k.congr fun k ↦ by dsimp only [g_k]; rw [mul_comm]
      have hsplit : (∑' k : ℤ, g_k k) - ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), g_k k =
          ∑' k : ℤ, if k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) then 0 else g_k k := by
        have hs_fin : Summable (fun k : ℤ ↦
            if k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) then g_k k else 0) :=
          summable_of_ne_finset_zero fun k hk ↦ ite_eq_right hk
        have hs_tail : Summable (fun k : ℤ ↦
            if k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) then 0 else g_k k) :=
          hgk_sum.norm.of_norm_bounded fun k ↦ by split_ifs <;> simp
        have hadd : (∑' k : ℤ, g_k k) =
            (∑' k : ℤ, if k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) then g_k k else 0) +
              ∑' k : ℤ, if k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) then 0 else g_k k := by
          rw [← hs_fin.tsum_add hs_tail]
          exact tsum_congr fun k ↦ by split_ifs <;> simp
        rw [hadd, tsum_eq_sum (s := Finset.Icc (-(H : ℤ)) (H : ℤ)) fun k hk ↦ ite_eq_right hk]
        have hsum_fin : (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            if k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) then g_k k else 0) =
            ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), g_k k :=
          Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk
        rw [hsum_fin, add_sub_cancel_left]
      rw [trapezoidalInf_apply, trapezoidalTrunc_apply, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hh.le]
      change h * ‖(∑' k : ℤ, g_k k) - ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), g_k k‖ ≤ _
      rw [hsplit]
      let p_rate : ℝ := 2 * Real.pi ^ 2 * σ ^ 2 / (A 0 1) ^ 2
      have hp_rate : 0 < p_rate := by dsimp only [p_rate]; positivity
      have hx_bound : |A 0 0 * x| ≤ h * ((H : ℝ) - (q : ℝ)) := by
        have hn_abs : |(n : ℝ)| ≤ (N : ℝ) := by
          rw [Finset.mem_Icc] at hn
          exact abs_le.mpr ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩
        have h1 : |A 0 0 * x| ≤ |A 0 0| * β * (N : ℝ) / 2 := by
          dsimp only [x]
          rw [abs_mul, abs_mul, abs_of_pos (half_pos hβ)]
          calc |A 0 0| * (β / 2 * |(n : ℝ)|)
              ≤ |A 0 0| * (β / 2 * (N : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hn_abs (half_pos hβ).le) (abs_nonneg _)
            _ = |A 0 0| * β * (N : ℝ) / 2 := by ring
        have h2 : |A 0 0| * β * (N : ℝ) / (2 * h) ≤ (⌈|A 0 0| * β * (N : ℝ) / (2 * h)⌉ : ℝ) :=
          Int.le_ceil _
        have h3 : (⌈|A 0 0| * β * (N : ℝ) / (2 * h)⌉ : ℝ) + (q : ℝ) ≤ (H : ℝ) := by
          exact_mod_cast hH
        have h4 : |A 0 0| * β * (N : ℝ) / 2 ≤ h * ((H : ℝ) - (q : ℝ)) := by
          have := mul_le_mul_of_nonneg_left (h2.trans (by linarith : _ ≤ (H : ℝ) - (q : ℝ))) hh.le
          rwa [show h * (|A 0 0| * β * (N : ℝ) / (2 * h)) =
            |A 0 0| * β * (N : ℝ) / 2 by field_simp [hh.ne']] at this
        exact h1.trans h4
      have hgk_le (k : ℤ) :
          ‖if k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) then (0 : ℂ) else g_k k‖ ≤
            (Real.pi * σ ^ 2 / A 0 1) * C_c *
              (if (H : ℝ) < |(k : ℝ)| then Real.exp (-p_rate * (h * (k : ℝ) - A 0 0 * x) ^ 2)
                else 0) := by
        by_cases hk : k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ)
        · rw [ite_eq_left hk, norm_zero]
          have hle : |(k : ℝ)| ≤ (H : ℝ) := by
            rw [Finset.mem_Icc] at hk
            exact abs_le.mpr ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
          rw [ite_eq_right (not_lt.mpr hle), mul_zero]
        · rw [ite_eq_right hk]
          have hgt : (H : ℝ) < |(k : ℝ)| := by
            by_contra hle; push Not at hle
            have habs := abs_le.mp hle
            exact hk (Finset.mem_Icc.mpr ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩)
          rw [ite_eq_left hgt]
          have hwb := hW_bound x (h * (k : ℝ)) 0
          simpa [g_k, p_rate] using hwb
      have hs_dom : Summable fun k : ℤ ↦
          (Real.pi * σ ^ 2 / A 0 1) * C_c *
            (if (H : ℝ) < |(k : ℝ)| then Real.exp (-p_rate * (h * (k : ℝ) - A 0 0 * x) ^ 2)
              else 0) := by
        have hs_all : Summable fun k : ℤ ↦ Real.exp (-p_rate * (h * (k : ℝ) - A 0 0 * x) ^ 2) := by
          obtain ⟨hs_u, _⟩ := summable_and_tsum_exp_neg_mul_add_sq_le (c := p_rate * h ^ 2)
            (by positivity) (-A 0 0 * x / h)
          exact hs_u.congr fun k ↦ by congr 1; field_simp [hh.ne']; ring
        exact (Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
          (fun k ↦ by split_ifs; exacts [le_rfl, Real.exp_nonneg _]) hs_all).mul_left _
      have hs_lhs : Summable fun k : ℤ ↦
          ‖if k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) then (0 : ℂ) else g_k k‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hgk_le hs_dom
      have htail_val := tsum_gaussian_tail_int_le hp_rate hh (Nat.cast_nonneg q) hx_bound
      have hsqrt_p : Real.sqrt (Real.pi / p_rate) = A 0 1 / (Real.sqrt (2 * Real.pi) * σ) := by
        have hdiv : Real.pi / p_rate = (A 0 1) ^ 2 / (2 * Real.pi * σ ^ 2) := by
          dsimp only [p_rate]; field_simp [hb.ne', hσ.ne']
        rw [hdiv, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hb.le,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
      have hpre_simp : (Real.pi * σ ^ 2 / A 0 1) * (A 0 1 / (Real.sqrt (2 * Real.pi) * σ)) =
          Real.sqrt (Real.pi / 2) * σ := by
        have hrt : Real.pi / Real.sqrt (2 * Real.pi) = Real.sqrt (Real.pi / 2) := by
          refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
          rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [Real.pi_pos.ne']
        calc (Real.pi * σ ^ 2 / A 0 1) * (A 0 1 / (Real.sqrt (2 * Real.pi) * σ))
            = (Real.pi / Real.sqrt (2 * Real.pi)) * σ := by field_simp [hb.ne', hσ.ne']
          _ = Real.sqrt (Real.pi / 2) * σ := by rw [hrt]
      calc h * ‖∑' k : ℤ, if k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) then (0 : ℂ) else g_k k‖
          ≤ h * ((Real.pi * σ ^ 2 / A 0 1) * C_c *
              ∑' k : ℤ, if (H : ℝ) < |(k : ℝ)| then
                Real.exp (-p_rate * (h * (k : ℝ) - A 0 0 * x) ^ 2) else 0) := by
            gcongr
            refine (norm_tsum_le_tsum_norm hs_lhs).trans ?_
            rw [← tsum_mul_left]
            exact hs_lhs.tsum_le_tsum hgk_le hs_dom
        _ ≤ h * ((Real.pi * σ ^ 2 / A 0 1) * C_c *
              (Real.sqrt (Real.pi / p_rate) * Real.exp (-p_rate * (h * (q : ℝ)) ^ 2) / h)) := by
            gcongr
        _ = Real.sqrt (Real.pi / 2) * σ * C_c *
              Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2) := by
            rw [hsqrt_p]
            have hexp_eq : -p_rate * (h * (q : ℝ)) ^ 2 =
                -2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2 := by
              dsimp only [p_rate]; field_simp [hb.ne']
            rw [hexp_eq]
            calc h * ((Real.pi * σ ^ 2 / A 0 1) * C_c *
                  ((A 0 1 / (Real.sqrt (2 * Real.pi) * σ)) *
                    Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2) / h))
                = ((Real.pi * σ ^ 2 / A 0 1) * (A 0 1 / (Real.sqrt (2 * Real.pi) * σ))) * C_c *
                    Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2) := by
                  field_simp [hh.ne']
              _ = _ := by rw [hpre_simp]
    calc ‖(∫ t : ℝ, W x (t : ℂ)) - trapezoidalTrunc h H (fun t : ℝ ↦ W x (t : ℂ))‖
        ≤ ‖(∫ t : ℝ, W x (t : ℂ)) - trapezoidalInf h (fun t : ℝ ↦ W x (t : ℂ))‖ +
            ‖trapezoidalInf h (fun t : ℝ ↦ W x (t : ℂ)) -
              trapezoidalTrunc h H (fun t : ℝ ↦ W x (t : ℂ))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by linarith [hdisc, hcutoff]
  -- Step 3: Split into spatial truncation error `ε₁` and in-window quadrature + noise error `ε₂`
  let F₁ : ℤ → ℂ := fun n ↦ ∫ u : ℝ, W ((β / 2) * (n : ℝ)) (u : ℂ)
  let F₂ : ℤ → ℂ := fun n ↦
    (h : ℂ) * ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
      (Y n k : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (h : ℂ) * (k : ℂ) / (A 0 1 : ℂ))
  let phase_n : ℤ → ℂ := fun n ↦
    Complex.exp (Real.pi * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * (ξ : ℂ) / (A 0 1 : ℂ))
  have hphase_norm (n : ℤ) : ‖phase_n n‖ = 1 := by
    dsimp only [phase_n]
    have harg : Real.pi * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * (ξ : ℂ) / (A 0 1 : ℂ) =
        ((Real.pi * A 0 0 * β * (n : ℝ) * ξ / A 0 1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hF1_eq (n : ℤ) :
      (∫ u : ℝ,
        (‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f ((β / 2) * (n : ℝ)) u‖ ^ 2 :
          ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ) / (A 0 1 : ℂ))) = F₁ n := by
    dsimp only [F₁, W]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [← stlctMag_eq_stlctMagComplex hb hσ hβ hc ((β / 2) * (n : ℝ)) u, stlctMag_apply]
    norm_cast
  have hF1_bound (n : ℤ) : ‖F₁ n‖ ≤ Real.sqrt (Real.pi / 2) * σ * C_c := by
    dsimp only [F₁]
    have h0 := hW_L1_y ((β / 2) * (n : ℝ)) 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
      zero_div, Real.exp_zero, mul_one] at h0
    exact (norm_integral_le_integral_norm _).trans h0
  obtain ⟨hs_dual, hsum_dual⟩ :=
    summable_and_tsum_norm_translate_dualTensorGaussian_le hσ hβ ξ (p + ξ)
  let term_cont : ℤ → ℂ := fun n ↦
    phase_n n * F₁ n * dualTensorGaussian σ β ξ (p + ξ - (β / 2) * (n : ℝ))
  have hterm_cont_sum : Summable term_cont := by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hs_dual.mul_left (Real.sqrt (Real.pi / 2) * σ * C_c))
    dsimp only [term_cont]
    rw [norm_mul, norm_mul, hphase_norm, one_mul]
    exact mul_le_mul_of_nonneg_right (hF1_bound n) (norm_nonneg _)
  have hcont_exp : tensorProd f ξ (p + ξ) = ∑' n : ℤ, term_cont n := by
    rw [tensorProd_eq_tsum_stlct hb hσ hβ hf_mem ξ (p + ξ)]
    refine tsum_congr fun n ↦ ?_
    rw [hF1_eq n]
  have hdisc_exp : localDiscApprox A σ β h N H Y p ξ =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        phase_n n * F₂ n * dualTensorGaussian σ β ξ (p + ξ - (β / 2) * (n : ℝ)) := by
    rw [localDiscApprox_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [phase_n, F₂]; ring
  have hsplit_sum :
      tensorProd f ξ (p + ξ) - localDiscApprox A σ β h N H Y p ξ =
        (∑' n : ℤ, if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0 else term_cont n) +
          ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            phase_n n * (F₁ n - F₂ n) *
              dualTensorGaussian σ β ξ (p + ξ - (β / 2) * (n : ℝ)) := by
    rw [hcont_exp, hdisc_exp]
    have hs_in : Summable (fun n : ℤ ↦
        if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then term_cont n else 0) :=
      summable_of_ne_finset_zero fun n hn ↦ ite_eq_right hn
    have hs_out : Summable (fun n : ℤ ↦
        if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0 else term_cont n) :=
      hterm_cont_sum.norm.of_norm_bounded fun n ↦ by split_ifs <;> simp
    have hadd : (∑' n : ℤ, term_cont n) =
        (∑' n : ℤ, if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then term_cont n else 0) +
          ∑' n : ℤ, if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0 else term_cont n := by
      rw [← hs_in.tsum_add hs_out]
      exact tsum_congr fun n ↦ by split_ifs <;> simp
    rw [hadd, tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun n hn ↦ ite_eq_right hn]
    have hfin_eq : (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then term_cont n else 0) =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), term_cont n :=
      Finset.sum_congr rfl fun n hn ↦ ite_eq_left hn
    rw [hfin_eq, add_comm (∑ n ∈ _, term_cont n), add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ by dsimp only [term_cont]; ring
  -- Bound `ε₁` (tail `|n| > N`)
  have hε1 :
      ‖∑' n : ℤ, if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℂ) else term_cont n‖ ≤
        K * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) *
          ((4 * Real.sqrt Real.pi * σ / (ν * β)) * C_c * Real.exp (-(ν * β / 2) * (m : ℝ))) := by
    have hx_bound : |p + ξ / 2| ≤ s + r / 2 := by
      have hp_abs : |p| ≤ s := abs_le.mpr hp
      have hξ_abs : |ξ| ≤ r := abs_le.mpr hξ
      calc |p + ξ / 2| ≤ |p| + |ξ / 2| := abs_add_le _ _
        _ = |p| + |ξ| / 2 := by rw [abs_div, show |(2 : ℝ)| = 2 from abs_of_pos zero_lt_two]
        _ ≤ s + r / 2 := by linarith
    have htail_exp := tsum_tail_exp_neg_abs_sub_mul_le hν (half_pos hβ) hx_bound N
    let pre_1 : ℝ := Real.sqrt Real.pi * σ * C_c * K * Real.exp (ξ ^ 2 / (4 * σ ^ 2))
    have hterm_le (n : ℤ) :
        ‖if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℂ) else term_cont n‖ ≤
          pre_1 * (if (N : ℝ) < |(n : ℝ)| then
            Real.exp (-ν * |(p + ξ / 2) - (β / 2) * (n : ℝ)|) else 0) := by
      by_cases hn : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
      · rw [ite_eq_left hn, norm_zero]
        have hle : |(n : ℝ)| ≤ (N : ℝ) := by
          rw [Finset.mem_Icc] at hn
          exact abs_le.mpr ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩
        rw [ite_eq_right (not_lt.mpr hle), mul_zero]
      · rw [ite_eq_right hn]
        have hgt : (N : ℝ) < |(n : ℝ)| := by
          by_contra hle; push Not at hle
          have habs := abs_le.mp hle
          exact hn (Finset.mem_Icc.mpr ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩)
        rw [ite_eq_left hgt]
        dsimp only [term_cont]
        rw [norm_mul, norm_mul, hphase_norm, one_mul]
        have hd_le := norm_dualTensorGaussian_le hσ hβ ξ (p + ξ - (β / 2) * (n : ℝ))
        have harg : p + ξ - (β / 2) * (n : ℝ) - ξ / 2 = (p + ξ / 2) - (β / 2) * (n : ℝ) := by ring
        rw [harg] at hd_le
        have hrt : Real.sqrt (Real.pi / 2) * Real.sqrt 2 = Real.sqrt Real.pi := by
          rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ two_ne_zero]
        calc ‖F₁ n‖ * ‖dualTensorGaussian σ β ξ (p + ξ - (β / 2) * (n : ℝ))‖
            ≤ (Real.sqrt (Real.pi / 2) * σ * C_c) *
                (Real.sqrt 2 * K * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) *
                  Real.exp (-ν * |(p + ξ / 2) - (β / 2) * (n : ℝ)|)) :=
              mul_le_mul (hF1_bound n) hd_le (norm_nonneg _) (by positivity)
          _ = (Real.sqrt (Real.pi / 2) * Real.sqrt 2) * σ * C_c * K *
                Real.exp (ξ ^ 2 / (4 * σ ^ 2)) *
                Real.exp (-ν * |(p + ξ / 2) - (β / 2) * (n : ℝ)|) := by ring
          _ = _ := by rw [hrt]
    have hs_dom : Summable fun n : ℤ ↦
        pre_1 * (if (N : ℝ) < |(n : ℝ)| then
          Real.exp (-ν * |(p + ξ / 2) - (β / 2) * (n : ℝ)|) else 0) := by
      obtain ⟨hs_all, _⟩ := summable_and_tsum_exp_neg_abs_sub_mul_le hν (half_pos hβ) (p + ξ / 2)
      exact (Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
        (fun n ↦ by split_ifs; exacts [le_rfl, Real.exp_nonneg _]) hs_all).mul_left pre_1
    have hs_lhs : Summable fun n : ℤ ↦
        ‖if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℂ) else term_cont n‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hs_dom
    have hceil_arg : (s + r / 2) / (β / 2) = (2 / β) * (s + r / 2) := by
      field_simp [hβ.ne']
    rw [hceil_arg] at htail_exp
    calc ‖∑' n : ℤ, if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℂ) else term_cont n‖
        ≤ pre_1 * ∑' n : ℤ, (if (N : ℝ) < |(n : ℝ)| then
            Real.exp (-ν * |(p + ξ / 2) - (β / 2) * (n : ℝ)|) else 0) := by
          refine (norm_tsum_le_tsum_norm hs_lhs).trans ?_
          rw [← tsum_mul_left]
          exact hs_lhs.tsum_le_tsum hterm_le hs_dom
      _ ≤ pre_1 * ((2 / (ν * (β / 2))) *
            Real.exp (-ν * (β / 2) * ((N : ℤ) - ⌈(2 / β) * (s + r / 2)⌉ : ℝ))) :=
          mul_le_mul_of_nonneg_left htail_exp (by dsimp only [pre_1]; positivity)
      _ = K * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) *
            ((4 * Real.sqrt Real.pi * σ / (ν * β)) * C_c *
              Real.exp (-(ν * β / 2) * (m : ℝ))) := by
          dsimp only [pre_1, m]
          have hexp_eq : -ν * (β / 2) * (((N : ℤ) : ℝ) - (⌈(2 / β) * (s + r / 2)⌉ : ℝ)) =
              -(ν * β / 2) * (((N : ℤ) - ⌈(2 / β) * (s + r / 2)⌉ : ℤ) : ℝ) := by
            push_cast; ring
          rw [hexp_eq]; field_simp [hν.ne', hβ.ne']; ring
  -- Bound `ε₂` (finite window `n ∈ [-N, N]`)
  have hF12_diff {n : ℤ} (hn : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
      ‖F₁ n - F₂ n‖ ≤
        Real.sqrt (Real.pi / 2) * σ * C_c *
            (2 * Real.exp (1 + |ξ| / σ) / (Real.exp (A 0 1 / (σ * h)) - 1) +
              Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2)) +
          h * sampleMatrixInfNorm N H η := by
    have hF2_split :
        F₂ n = trapezoidalTrunc h H (fun t : ℝ ↦ W ((β / 2) * (n : ℝ)) (t : ℂ)) +
          (h : ℂ) * ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            (η n k : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (h : ℂ) * (k : ℂ) /
                (A 0 1 : ℂ)) := by
      dsimp only [F₂, Y]
      rw [trapezoidalTrunc_apply, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [W, f]
      rw [noisyStlctSamples_apply, ← stlctMag_eq_stlctMagComplex hb hσ hβ hc
        ((β / 2) * (n : ℝ)) (h * (k : ℝ))]
      have hexp_eq :
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((h * (k : ℝ) : ℝ) : ℂ) /
              (A 0 1 : ℂ)) =
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (h : ℂ) * (k : ℂ) /
              (A 0 1 : ℂ)) := by
        congr 1; push_cast; ring
      rw [hexp_eq]; push_cast; ring
    have hnoise :
        ‖(h : ℂ) * ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            (η n k : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (h : ℂ) * (k : ℂ) /
                (A 0 1 : ℂ))‖ ≤ h * sampleMatrixInfNorm N H η := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
      refine mul_le_mul_of_nonneg_left ?_ hh.le
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (sum_abs_le_sampleMatrixInfNorm η hn)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexp :
          ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (h : ℂ) * (k : ℂ) /
            (A 0 1 : ℂ))‖ = 1 := by
        have harg : -2 * Real.pi * Complex.I * (ξ : ℂ) * (h : ℂ) * (k : ℂ) / (A 0 1 : ℂ) =
            ((-2 * Real.pi * ξ * h * (k : ℝ) / A 0 1 : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]
    have hsub_eq :
        F₁ n - F₂ n =
          (F₁ n - trapezoidalTrunc h H (fun t : ℝ ↦ W ((β / 2) * (n : ℝ)) (t : ℂ))) -
            (h : ℂ) * ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
              (η n k : ℂ) *
                Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (h : ℂ) * (k : ℂ) /
                  (A 0 1 : ℂ)) := by
      rw [hF2_split]; ring
    rw [hsub_eq]
    exact (norm_sub_le _ _).trans (add_le_add (hquad_cutoff hn) hnoise)
  have hε2 :
      ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          phase_n n * (F₁ n - F₂ n) *
            dualTensorGaussian σ β ξ (p + ξ - (β / 2) * (n : ℝ))‖ ≤
        K * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) *
          (2 * Real.sqrt 2 * h * (1 + 2 / (ν * β)) * sampleMatrixInfNorm N H η +
            2 * Real.sqrt Real.pi * σ * C_c * (1 + 2 / (ν * β)) *
              (2 * Real.exp (1 + |ξ| / σ) / (Real.exp (A 0 1 / (σ * h)) - 1) +
                Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2))) := by
    let Q : ℝ := Real.sqrt (Real.pi / 2) * σ * C_c *
        (2 * Real.exp (1 + |ξ| / σ) / (Real.exp (A 0 1 / (σ * h)) - 1) +
          Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2)) +
      h * sampleMatrixInfNorm N H η
    have hQ_nn : 0 ≤ Q := by
      have hexp_gt : 1 < Real.exp (A 0 1 / (σ * h)) :=
        Real.one_lt_exp_iff.mpr (by positivity)
      have hden_pos : 0 < Real.exp (A 0 1 / (σ * h)) - 1 := sub_pos.mpr hexp_gt
      have hη_nn := sampleMatrixInfNorm_nonneg N H η
      dsimp only [Q]; positivity
    have hfin_dual :
        (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ‖dualTensorGaussian σ β ξ (p + ξ - (β / 2) * (n : ℝ))‖) ≤
          Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) * (2 * K * (1 + 2 / (ν * β))) := by
      refine (hs_dual.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)).trans ?_
      refine hsum_dual.trans_eq ?_
      rw [dualShiftConst_def]
    have hrt : 2 * Real.sqrt 2 * Real.sqrt (Real.pi / 2) = 2 * Real.sqrt Real.pi := by
      rw [mul_assoc, ← Real.sqrt_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero]
    calc ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            phase_n n * (F₁ n - F₂ n) *
              dualTensorGaussian σ β ξ (p + ξ - (β / 2) * (n : ℝ))‖
        ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Q * ‖dualTensorGaussian σ β ξ (p + ξ - (β / 2) * (n : ℝ))‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
          rw [norm_mul, norm_mul, hphase_norm, one_mul]
          exact mul_le_mul_of_nonneg_right (hF12_diff hn) (norm_nonneg _)
      _ = Q * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ‖dualTensorGaussian σ β ξ (p + ξ - (β / 2) * (n : ℝ))‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ Q * (Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) *
            (2 * K * (1 + 2 / (ν * β)))) :=
          mul_le_mul_of_nonneg_left hfin_dual hQ_nn
      _ = _ := by
          dsimp only [Q]
          calc (Real.sqrt (Real.pi / 2) * σ * C_c *
                  (2 * Real.exp (1 + |ξ| / σ) / (Real.exp (A 0 1 / (σ * h)) - 1) +
                    Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2)) +
                h * sampleMatrixInfNorm N H η) *
                (Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) * (2 * K * (1 + 2 / (ν * β))))
              = K * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) *
                  (2 * Real.sqrt 2 * h * (1 + 2 / (ν * β)) * sampleMatrixInfNorm N H η +
                    (2 * Real.sqrt 2 * Real.sqrt (Real.pi / 2)) * σ * C_c *
                      (1 + 2 / (ν * β)) *
                      (2 * Real.exp (1 + |ξ| / σ) / (Real.exp (A 0 1 / (σ * h)) - 1) +
                        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 /
                          (A 0 1) ^ 2))) := by ring
            _ = _ := by rw [hrt]
  rw [hsplit_sum]
  refine (norm_add_le _ _).trans ?_
  dsimp only [C_c] at hε1 hε2
  linarith [hε1, hε2]

/-- **Local Discretization Error Bound (Theorem 5.1)**:
for `f = ∑_{n ∈ ℤ} c_n φ(· - β n) ∈ V_β^∞(φ)` with `c ∈ ℓ^∞(ℤ)`,
`N = ⌈(2 / β) (s + r / 2)⌉ + m`, and `H = ⌈|a| β N / (2 h)⌉ + q` (`m, q : ℕ`, `s, r, h > 0`),
the local discrete approximation `𝒢_p(ξ)` from noisy phaseless STLCT samples `Y_{n,k}` satisfies
Eq. (5.7) for every `p ∈ [-s, s]` and `ξ ∈ [-r, r]`. -/
theorem local_discrete_error {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β s r h : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hs : 0 < s) (hr : 0 < r) (hh : 0 < h)
    {c : ℤ → ℂ} (hc : Memℓp c ⊤) (η : ℤ → ℤ → ℝ) (m q : ℕ)
    {p ξ : ℝ} (hp : p ∈ Set.Icc (-s) s) (hξ : ξ ∈ Set.Icc (-r) r) :
    let N : ℕ := (⌈(2 / β) * (s + r / 2)⌉).toNat + m
    let H : ℕ := (⌈|A 0 0| * β * (N : ℝ) / (2 * h)⌉).toNat + q
    let f := shiftInvariantSeries (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) β c
    let Y := noisyStlctSamples A σ β h f η
    let K := dualDecayConst σ β
    let ν := dualDecayRate σ β
    ‖tensorProd f ξ (p + ξ) - localDiscApprox A σ β h N H Y p ξ‖ ≤
      K * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) *
        ((4 * Real.sqrt Real.pi * σ / (ν * β)) * seqSupNorm c ^ 2 *
            (1 + 2 * Real.sqrt (2 * Real.pi) * σ / β) ^ 2 * Real.exp (-(ν * β / 2) * (m : ℝ)) +
          2 * Real.sqrt 2 * h * (1 + 2 / (ν * β)) * sampleMatrixInfNorm N H η +
          2 * Real.sqrt Real.pi * σ * seqSupNorm c ^ 2 *
            (1 + 2 * Real.sqrt (2 * Real.pi) * σ / β) ^ 2 * (1 + 2 / (ν * β)) *
            (2 * Real.exp (1 + |ξ| / σ) / (Real.exp (A 0 1 / (σ * h)) - 1) +
              Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2))) := by
  intro N H f Y K ν
  have hceil_N : 0 ≤ ⌈(2 / β) * (s + r / 2)⌉ :=
    Int.ceil_nonneg (by positivity)
  have hceil_H : 0 ≤ ⌈|A 0 0| * β * (N : ℝ) / (2 * h)⌉ :=
    Int.ceil_nonneg (by positivity)
  have hH_le : ⌈|A 0 0| * β * (N : ℝ) / (2 * h)⌉ + (q : ℤ) ≤ (H : ℤ) := by
    dsimp only [H]
    push_cast
    linarith [Int.toNat_of_nonneg hceil_H]
  have hm_eq : (((N : ℤ) - ⌈(2 / β) * (s + r / 2)⌉ : ℤ) : ℝ) = (m : ℝ) := by
    have h1 : (N : ℤ) - ⌈(2 / β) * (s + r / 2)⌉ = (m : ℤ) := by
      dsimp only [N]
      omega
    exact_mod_cast h1
  have h := local_discrete_error_of_int_offset hb hσ hβ hs hr hh hc η N H q hH_le hp hξ
  simpa only [hm_eq] using h

end Papers.arxiv_2605_07842
