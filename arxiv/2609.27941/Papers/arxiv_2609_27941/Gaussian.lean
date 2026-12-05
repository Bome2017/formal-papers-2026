module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Simone Costa and Stefano Della Fiore, "A bandwidth refinement of the Erdős distinct subset
sums bound", arXiv:2609.27941, https://arxiv.org/abs/2609.27941. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_27941.Asymptotics
public import PaperLib.Analysis.SpecialFunctions.StirlingExpansion

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Central

/-!
# Stirling-Scale Gaussian Expansion for `H_n` and `f(n)`

This module formalizes Section 5 of *"A bandwidth refinement of the Erdős distinct subset sums
bound"* by Simone Costa and Stefano Della Fiore (`arXiv:2609.27941`), building directly on
Robbins's second-order Stirling expansion (`thm:Stirling`, imported from
`PaperLib.Analysis.SpecialFunctions.StirlingExpansion`):

* `DistinctSubsetSums.gaussianMain`: the Gaussian scaling benchmark
  $\sqrt{2 / \pi} \cdot 2^n / \sqrt{n}$.
* `DistinctSubsetSums.centralBinomHalf_div_gaussianMain_even_isBigO`,
  `DistinctSubsetSums.centralBinomHalf_div_gaussianMain_odd_isBigO` (`lem:Kn-Stirling`):
  $K_n / (\sqrt{2/\pi} 2^n / \sqrt{n}) = 1 - \frac{1}{4n} + O(n^{-2})$ for even $n$ and
  $1 - \frac{3}{4n} + O(n^{-2})$ for odd $n$.
* `DistinctSubsetSums.harperSum_div_gaussianMain_even_isBigO`,
  `DistinctSubsetSums.harperSum_div_gaussianMain_odd_isBigO`,
  `DistinctSubsetSums.erdosF_ge_gaussianMain_mul_even`,
  `DistinctSubsetSums.erdosF_ge_gaussianMain_mul_odd` (`cor:Gaussian`,
  `\eqref{eq:relative-Gaussian}`):
  $f(n) \ge \sqrt{2/\pi}\frac{2^n}{\sqrt n}(1 + \frac{5}{12n} + O(n^{-2}))$ for even $n$ and
  $\sqrt{2/\pi}\frac{2^n}{\sqrt n}(1 + \frac{7}{12n} + O(n^{-2}))$ for odd $n$.

## Source correspondence (`arXiv:2609.27941`)

* `\label{thm:Stirling}`: `Real.factorial_div_stirling_sub_isBigO`,
  `Real.exists_factorial_eq_stirling_mul`
  (`PaperLib.Analysis.SpecialFunctions.StirlingExpansion`).
* `\label{lem:Kn-Stirling}` (`\eqref{eq:Kn-Stirling}`):
  `DistinctSubsetSums.centralBinomHalf_div_gaussianMain_even_isBigO`,
  `DistinctSubsetSums.centralBinomHalf_div_gaussianMain_odd_isBigO`.
* `\label{cor:Gaussian}` (`\eqref{eq:relative-Gaussian}`):
  `DistinctSubsetSums.harperSum_div_gaussianMain_even_isBigO`,
  `DistinctSubsetSums.harperSum_div_gaussianMain_odd_isBigO`,
  `DistinctSubsetSums.erdosF_ge_gaussianMain_mul_even`,
  `DistinctSubsetSums.erdosF_ge_gaussianMain_mul_odd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace DistinctSubsetSums

open Asymptotics Filter Real

section GaussianScale

/-- Gaussian central-binomial normalization $\sqrt{2 / \pi} \cdot 2^n / \sqrt{n}$. -/
noncomputable def gaussianMain (n : ℕ) : ℝ :=
  Real.sqrt (2 / Real.pi) * (2 : ℝ) ^ n / Real.sqrt (n : ℝ)

/-- Definitional unfolding of `DistinctSubsetSums.gaussianMain`. -/
theorem gaussianMain_def (n : ℕ) :
    gaussianMain n = Real.sqrt (2 / Real.pi) * (2 : ℝ) ^ n / Real.sqrt (n : ℝ) := rfl

theorem gaussianMain_pos {n : ℕ} (hn : 1 ≤ n) : 0 < gaussianMain n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [gaussianMain_def]
  positivity

private theorem centralBinomHalf_two_mul_div_gaussianMain_eq {r : ℕ} (hr : 1 ≤ r) :
    (centralBinomHalf (2 * r) : ℝ) / gaussianMain (2 * r) =
      Real.exp (Real.robbinsRem (2 * r) - 2 * Real.robbinsRem r) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h2r_ge : 1 ≤ 2 * r := by omega
  have hfac_eq : ((2 * r).choose r : ℝ) * ((r.factorial : ℝ) ^ 2) = ((2 * r).factorial : ℝ) := by
    exact_mod_cast (by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ 2 * r)
      have hsub : 2 * r - r = r := by omega
      rw [hsub] at h
      linarith [sq (r.factorial)])
  have hst_2r := Real.factorial_eq_stirling_mul_exp_robbinsRem h2r_ge
  have hst_r := Real.factorial_eq_stirling_mul_exp_robbinsRem hr
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hexp1_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hsqrt_lead :
      Real.sqrt (2 * Real.pi * ((2 * r : ℕ) : ℝ)) /
          (Real.sqrt (2 * Real.pi * (r : ℝ)) ^ 2 *
            (Real.sqrt (2 / Real.pi) / Real.sqrt ((2 * r : ℕ) : ℝ))) = 1 := by
    have h1 : Real.sqrt (2 * Real.pi * (r : ℝ)) ^ 2 = 2 * Real.pi * (r : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hid3 : Real.sqrt (2 / Real.pi) = Real.sqrt 2 / Real.sqrt Real.pi :=
      Real.sqrt_div (by norm_num) _
    rw [h1, hid3, div_eq_one_iff_eq (by positivity)]
    push_cast
    rw [mul_div_assoc', mul_div_assoc', div_div,
      eq_div_iff (mul_ne_zero (Real.sqrt_pos.mpr hpi_pos).ne'
        (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * (r : ℝ))).ne')]
    have heq_sq :
        Real.sqrt (2 * Real.pi * (2 * (r : ℝ))) * Real.sqrt (2 * (r : ℝ)) * Real.sqrt Real.pi =
          Real.sqrt 2 * (2 * Real.pi * (r : ℝ)) := by
      rw [show Real.sqrt (2 * Real.pi * (2 * (r : ℝ))) * Real.sqrt (2 * (r : ℝ)) =
            Real.sqrt (2 * Real.pi * (2 * (r : ℝ)) * (2 * (r : ℝ))) from
          (Real.sqrt_mul (by positivity) _).symm,
        show 2 * Real.pi * (2 * (r : ℝ)) * (2 * (r : ℝ)) = 2 * Real.pi * (2 * (r : ℝ)) ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by positivity)]
      calc
        Real.sqrt 2 * Real.sqrt Real.pi * (2 * (r : ℝ)) * Real.sqrt Real.pi
            = Real.sqrt 2 * (2 * (r : ℝ)) * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by ring
        _ = Real.sqrt 2 * (2 * (r : ℝ)) * Real.pi := by
          rw [Real.mul_self_sqrt hpi_pos.le]
        _ = Real.sqrt 2 * (2 * Real.pi * (r : ℝ)) := by ring
    linarith [heq_sq]
  have hpow_lead :
      (((2 * r : ℕ) : ℝ) / Real.exp 1) ^ (2 * r) /
          ((((r : ℝ) / Real.exp 1) ^ r) ^ 2 * (2 : ℝ) ^ (2 * r)) = 1 := by
    push_cast
    rw [← pow_mul, show r * 2 = 2 * r by ring, ← mul_pow, ← div_pow]
    have hin : 2 * (r : ℝ) / Real.exp 1 / ((r : ℝ) / Real.exp 1 * 2) = 1 := by
      field_simp [hr_pos.ne', hexp1_ne]
    rw [hin, one_pow]
  have hr_fac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr r.factorial_pos
  rw [centralBinomHalf_two_mul, gaussianMain_def]
  have hchoose_eq :
      ((2 * r).choose r : ℝ) = ((2 * r).factorial : ℝ) / (r.factorial : ℝ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hr_fac_pos.ne')]
    exact hfac_eq
  rw [hchoose_eq, hst_2r, hst_r]
  have hexp_split :
      Real.exp (Real.robbinsRem (2 * r)) / (Real.exp (Real.robbinsRem r)) ^ 2 =
        Real.exp (Real.robbinsRem (2 * r) - 2 * Real.robbinsRem r) := by
    rw [Real.exp_sub, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
  rw [← hexp_split, mul_pow, mul_pow]
  have hsqrt_r_pos : (0 : ℝ) < Real.sqrt (2 * Real.pi * (r : ℝ)) := by positivity
  have hr_e_pos : (0 : ℝ) < ((r : ℝ) / Real.exp 1) ^ r := by positivity
  have hexp_r_pos : (0 : ℝ) < Real.exp (Real.robbinsRem r) := Real.exp_pos _
  have hmain_id :
      Real.sqrt (2 * Real.pi * ((2 * r : ℕ) : ℝ)) * (((2 * r : ℕ) : ℝ) / Real.exp 1) ^ (2 * r) *
          Real.exp (Real.robbinsRem (2 * r)) /
        (Real.sqrt (2 * Real.pi * (r : ℝ)) ^ 2 * (((r : ℝ) / Real.exp 1) ^ r) ^ 2 *
          Real.exp (Real.robbinsRem r) ^ 2) /
        (Real.sqrt (2 / Real.pi) * (2 : ℝ) ^ (2 * r) / Real.sqrt ((2 * r : ℕ) : ℝ)) =
      (Real.sqrt (2 * Real.pi * ((2 * r : ℕ) : ℝ)) /
          (Real.sqrt (2 * Real.pi * (r : ℝ)) ^ 2 *
            (Real.sqrt (2 / Real.pi) / Real.sqrt ((2 * r : ℕ) : ℝ)))) *
        ((((2 * r : ℕ) : ℝ) / Real.exp 1) ^ (2 * r) /
          ((((r : ℝ) / Real.exp 1) ^ r) ^ 2 * (2 : ℝ) ^ (2 * r))) *
        (Real.exp (Real.robbinsRem (2 * r)) / Real.exp (Real.robbinsRem r) ^ 2) := by
    have hsqrt_2r_n : Real.sqrt ((2 * r : ℕ) : ℝ) ≠ 0 := by positivity
    have hsqrt_pi2 : Real.sqrt (2 / Real.pi) ≠ 0 := by positivity
    field_simp [hsqrt_2r_n, hsqrt_pi2, hsqrt_r_pos.ne', hr_e_pos.ne', hexp_r_pos.ne']
  rw [hmain_id, hsqrt_lead, hpow_lead, one_mul, one_mul]

private theorem centralBinomHalf_two_mul_div_gaussianMain_abs_le {r : ℕ} (hr : 1 ≤ r) :
    |(centralBinomHalf (2 * r) : ℝ) / gaussianMain (2 * r) -
        (1 - 1 / (4 * (2 * (r : ℝ))))| ≤
      1 / (2 * (r : ℝ)) ^ 2 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h2r_ge : 1 ≤ 2 * r := by omega
  have hrem_2r := Real.robbinsRem_sub_inv_twelve_mul_abs_le h2r_ge
  have hrem_r := Real.robbinsRem_sub_inv_twelve_mul_abs_le hr
  push_cast at hrem_2r
  let δ : ℝ := Real.robbinsRem (2 * r) - 2 * Real.robbinsRem r
  have hδ_err : |δ - (-1 / (8 * (r : ℝ)))| ≤ 1 / (64 * (r : ℝ) ^ 2) := by
    have hsplit : δ - (-1 / (8 * (r : ℝ))) =
        (Real.robbinsRem (2 * r) - 1 / (12 * (2 * (r : ℝ)))) -
          2 * (Real.robbinsRem r - 1 / (12 * (r : ℝ))) := by
      dsimp only [δ]
      ring
    rw [hsplit]
    calc
      |(Real.robbinsRem (2 * r) - 1 / (12 * (2 * (r : ℝ)))) -
          2 * (Real.robbinsRem r - 1 / (12 * (r : ℝ)))|
          ≤ |Real.robbinsRem (2 * r) - 1 / (12 * (2 * (r : ℝ)))| +
              |2 * (Real.robbinsRem r - 1 / (12 * (r : ℝ)))| := abs_sub _ _
      _ = |Real.robbinsRem (2 * r) - 1 / (12 * (2 * (r : ℝ)))| +
            2 * |Real.robbinsRem r - 1 / (12 * (r : ℝ))| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 1 / (144 * (2 * (r : ℝ)) ^ 2) + 2 * (1 / (144 * (r : ℝ) ^ 2)) :=
          add_le_add hrem_2r (mul_le_mul_of_nonneg_left hrem_r (by norm_num))
      _ = 1 / (64 * (r : ℝ) ^ 2) := by ring
  have hδ_abs : |δ| ≤ 9 / (64 * (r : ℝ)) := by
    have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
    have hinv_le : 1 / (64 * (r : ℝ) ^ 2) ≤ 1 / (64 * (r : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    calc
      |δ| = |(δ - (-1 / (8 * (r : ℝ)))) + (-1 / (8 * (r : ℝ)))| := by ring_nf
      _ ≤ |δ - (-1 / (8 * (r : ℝ)))| + |-1 / (8 * (r : ℝ))| := abs_add_le _ _
      _ ≤ 1 / (64 * (r : ℝ) ^ 2) + 1 / (8 * (r : ℝ)) := by
        conv_lhs => rhs; rw [neg_div, abs_neg, abs_of_pos (by positivity)]
        exact add_le_add hδ_err le_rfl
      _ ≤ 1 / (64 * (r : ℝ)) + 1 / (8 * (r : ℝ)) := add_le_add hinv_le le_rfl
      _ = 9 / (64 * (r : ℝ)) := by ring
  have hδ_le1 : |δ| ≤ 1 := by
    have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
    calc
      |δ| ≤ 9 / (64 * (r : ℝ)) := hδ_abs
      _ ≤ 9 / 64 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ ≤ 1 := by norm_num
  have hexp := Real.abs_exp_sub_one_sub_id_le hδ_le1
  have hδ_sq : δ ^ 2 ≤ (9 / (64 * (r : ℝ))) ^ 2 := by
    rw [← sq_abs δ]
    exact sq_le_sq' (by linarith [abs_nonneg δ]) hδ_abs
  rw [centralBinomHalf_two_mul_div_gaussianMain_eq hr]
  have hre : 1 - 1 / (4 * (2 * (r : ℝ))) = 1 + (-1 / (8 * (r : ℝ))) := by ring
  rw [hre]
  calc
    |Real.exp δ - (1 + -1 / (8 * (r : ℝ)))|
        = |(Real.exp δ - 1 - δ) + (δ - (-1 / (8 * (r : ℝ))))| := by ring_nf
    _ ≤ |Real.exp δ - 1 - δ| + |δ - (-1 / (8 * (r : ℝ)))| := abs_add_le _ _
    _ ≤ δ ^ 2 + 1 / (64 * (r : ℝ) ^ 2) := add_le_add hexp hδ_err
    _ ≤ (9 / (64 * (r : ℝ))) ^ 2 + 1 / (64 * (r : ℝ) ^ 2) := add_le_add hδ_sq le_rfl
    _ ≤ 1 / (2 * (r : ℝ)) ^ 2 := by
      have hnum : (9 / (64 * (r : ℝ))) ^ 2 + 1 / (64 * (r : ℝ) ^ 2) =
          145 / (4096 * (r : ℝ) ^ 2) := by ring
      rw [hnum]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hr_pos]

private theorem mul_one_add_div_isBigO {F : Filter ℕ} {f g : ℕ → ℝ} {a b : ℝ}
    (hf : (fun n : ℕ ↦ f n - (1 + a / (n : ℝ))) =O[F] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹))
    (hg : (fun n : ℕ ↦ g n - (1 + b / (n : ℝ))) =O[F] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹))
    (hle : F ≤ atTop) :
    (fun n : ℕ ↦ f n * g n - (1 + (a + b) / (n : ℝ))) =O[F] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  let e₁ : ℕ → ℝ := fun n ↦ f n - (1 + a / (n : ℝ))
  let e₂ : ℕ → ℝ := fun n ↦ g n - (1 + b / (n : ℝ))
  have h1a : (fun n : ℕ ↦ 1 + a / (n : ℝ)) =O[F] (fun _ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound (1 + |a|) ?_
    filter_upwards [hle (eventually_ge_atTop 1)] with n hn
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    rw [Real.norm_eq_abs, norm_one, mul_one]
    calc
      |1 + a / (n : ℝ)| ≤ |1| + |a / (n : ℝ)| := abs_add_le _ _
      _ = 1 + |a| / (n : ℝ) := by
          rw [abs_one, abs_div, abs_of_pos (by linarith : (0 : ℝ) < n)]
      _ ≤ 1 + |a| := add_le_add le_rfl (div_le_self (abs_nonneg a) hn1)
  have h1b : (fun n : ℕ ↦ 1 + b / (n : ℝ)) =O[F] (fun _ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound (1 + |b|) ?_
    filter_upwards [hle (eventually_ge_atTop 1)] with n hn
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    rw [Real.norm_eq_abs, norm_one, mul_one]
    calc
      |1 + b / (n : ℝ)| ≤ |1| + |b / (n : ℝ)| := abs_add_le _ _
      _ = 1 + |b| / (n : ℝ) := by
          rw [abs_one, abs_div, abs_of_pos (by linarith : (0 : ℝ) < n)]
      _ ≤ 1 + |b| := add_le_add le_rfl (div_le_self (abs_nonneg b) hn1)
  have h_e1_bd : e₁ =O[F] (fun _ ↦ (1 : ℝ)) := by
    refine hf.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [hle (eventually_ge_atTop 1)] with n hn
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    rw [Real.norm_eq_abs, norm_one, mul_one, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have h1 : (fun n : ℕ ↦ (1 + a / (n : ℝ)) * e₂ n) =O[F] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simpa using h1a.mul hg
  have h2 : (fun n : ℕ ↦ (1 + b / (n : ℝ)) * e₁ n) =O[F] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simpa using h1b.mul hf
  have h3 : (fun n : ℕ ↦ e₁ n * e₂ n) =O[F] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simpa using h_e1_bd.mul hg
  have h4 : (fun n : ℕ ↦ (a * b) * ((n : ℝ) ^ 2)⁻¹) =O[F] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    (isBigO_refl _ _).const_mul_left (a * b)
  have hsum := ((h1.add h2).add h3).add h4
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [hle (eventually_ge_atTop 1)] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  dsimp only [e₁, e₂]
  field_simp [hn_ne]
  ring

/-- Even-dimension central-binomial Stirling expansion:
$K_n / (\sqrt{2/\pi} 2^n / \sqrt{n}) = 1 - \frac{1}{4n} + O(n^{-2})$ as $n \to \infty$ through
even $n$. -/
theorem centralBinomHalf_div_gaussianMain_even_isBigO :
    (fun n : ℕ ↦
      (centralBinomHalf n : ℝ) / gaussianMain n - (1 - 1 / (4 * (n : ℝ)))) =O[
        atTop ⊓ 𝓟 {n : ℕ | Even n}]
      (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  refine IsBigO.of_bound 1 ?_
  rw [Filter.eventually_inf_principal]
  filter_upwards [eventually_ge_atTop 2] with n hn ⟨r, hr⟩
  have hn_eq : n = 2 * r := by omega
  have hr1 : 1 ≤ r := by omega
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  conv_rhs => rw [abs_of_nonneg (by positivity)]
  rw [hn_eq]
  push_cast
  calc
    |(centralBinomHalf (2 * r) : ℝ) / gaussianMain (2 * r) - (1 - 1 / (4 * (2 * (r : ℝ))))|
        ≤ 1 / (2 * (r : ℝ)) ^ 2 := centralBinomHalf_two_mul_div_gaussianMain_abs_le hr1
    _ = 1 * ((2 * (r : ℝ)) ^ 2)⁻¹ := by ring

/-- Odd-dimension central-binomial Stirling expansion:
$K_n / (\sqrt{2/\pi} 2^n / \sqrt{n}) = 1 - \frac{3}{4n} + O(n^{-2})$ as $n \to \infty$ through
odd $n$. -/
theorem centralBinomHalf_div_gaussianMain_odd_isBigO :
    (fun n : ℕ ↦
      (centralBinomHalf n : ℝ) / gaussianMain n - (1 - 3 / (4 * (n : ℝ)))) =O[
        atTop ⊓ 𝓟 {n : ℕ | Odd n}]
      (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  let F : Filter ℕ := atTop ⊓ 𝓟 {n : ℕ | Odd n}
  have hle : F ≤ atTop := inf_le_left
  have hA : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1) - (1 + (-1 : ℝ) / (n : ℝ))) =O[F]
      (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hle (eventually_ge_atTop 1)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    conv_rhs => rw [abs_of_nonneg (by positivity)]
    have hid : (n : ℝ) / ((n : ℝ) + 1) - (1 + (-1 : ℝ) / (n : ℝ)) =
        1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
      rw [eq_div_iff (by positivity)]
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      calc
        ((n : ℝ) / ((n : ℝ) + 1) - (1 + (-1 : ℝ) / (n : ℝ))) * ((n : ℝ) * ((n : ℝ) + 1))
            = ((n : ℝ) / ((n : ℝ) + 1) * ((n : ℝ) + 1)) * (n : ℝ) -
                (n : ℝ) * ((n : ℝ) + 1) + (1 / (n : ℝ) * (n : ℝ)) * ((n : ℝ) + 1) := by ring
        _ = (n : ℝ) * (n : ℝ) - (n : ℝ) * ((n : ℝ) + 1) + 1 * ((n : ℝ) + 1) := by
            rw [div_mul_cancel₀ _ hn1, div_mul_cancel₀ _ hn_pos.ne']
        _ = 1 := by ring
    rw [hid, abs_of_pos (by positivity)]
    have hden : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
    calc
      1 / ((n : ℝ) * ((n : ℝ) + 1)) ≤ 1 / (n : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) hden
      _ = 1 * ((n : ℝ) ^ 2)⁻¹ := by ring
  have hB :
      (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) - (1 + (1 / 2 : ℝ) / (n : ℝ))) =O[F]
        (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hle (eventually_ge_atTop 2)] with n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) :=
      Real.sqrt_pos.mpr (div_pos hn_pos hnm1_pos)
    have hden_ge : 2 ≤ Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) + (1 + (1 / 2 : ℝ) / (n : ℝ)) := by
      have hratio_ge : 1 ≤ (n : ℝ) / ((n : ℝ) - 1) := by
        rw [one_le_div hnm1_pos]
        linarith
      have hsq_ge : 1 ≤ Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) := by
        calc
          (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) := Real.sqrt_le_sqrt hratio_ge
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) / (n : ℝ) by positivity]
    have hrat :
        Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) - (1 + (1 / 2 : ℝ) / (n : ℝ)) =
          (3 * (n : ℝ) + 1) /
            (4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) *
              (Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) + (1 + (1 / 2 : ℝ) / (n : ℝ)))) := by
      have hdiff_sq :
          Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) ^ 2 - (1 + (1 / 2 : ℝ) / (n : ℝ)) ^ 2 =
            (3 * (n : ℝ) + 1) / (4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
        rw [Real.sq_sqrt (div_pos hn_pos hnm1_pos).le,
          eq_div_iff (mul_ne_zero (by positivity) hnm1_pos.ne')]
        calc
          ((n : ℝ) / ((n : ℝ) - 1) - (1 + (1 / 2 : ℝ) / (n : ℝ)) ^ 2) *
              (4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1))
              = ((n : ℝ) / ((n : ℝ) - 1) * ((n : ℝ) - 1)) * (4 * (n : ℝ) ^ 2) -
                  (4 * (n : ℝ) ^ 2 + 8 * ((1 / 2 : ℝ) / (n : ℝ) * (n : ℝ)) * (n : ℝ) +
                    ((1 / 2 : ℝ) / (n : ℝ) * (n : ℝ)) ^ 2 * 4) * ((n : ℝ) - 1) := by ring
          _ = (n : ℝ) * (4 * (n : ℝ) ^ 2) -
                (4 * (n : ℝ) ^ 2 + 8 * (1 / 2 : ℝ) * (n : ℝ) + (1 / 2 : ℝ) ^ 2 * 4) *
                  ((n : ℝ) - 1) := by
              rw [div_mul_cancel₀ _ hnm1_pos.ne', div_mul_cancel₀ _ hn_pos.ne']
          _ = 3 * (n : ℝ) + 1 := by ring
      have hsum_pos :
          Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) + (1 + (1 / 2 : ℝ) / (n : ℝ)) ≠ 0 := by linarith
      calc
        Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) - (1 + (1 / 2 : ℝ) / (n : ℝ))
            = (Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) ^ 2 - (1 + (1 / 2 : ℝ) / (n : ℝ)) ^ 2) /
                (Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) + (1 + (1 / 2 : ℝ) / (n : ℝ))) := by
              rw [eq_div_iff hsum_pos]
              ring
        _ = (3 * (n : ℝ) + 1) /
              (4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) *
                (Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) + (1 + (1 / 2 : ℝ) / (n : ℝ)))) := by
              rw [hdiff_sq, div_div]
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    conv_rhs => rw [abs_of_nonneg (by positivity)]
    rw [hrat, abs_of_pos (div_pos (by positivity)
      (mul_pos (mul_pos (by positivity) hnm1_pos) (by linarith)))]
    have hnum_le : 3 * (n : ℝ) + 1 ≤ 16 * ((n : ℝ) - 1) := by linarith
    have hden_ge2 :
        8 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ≤
          4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) *
            (Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) + (1 + (1 / 2 : ℝ) / (n : ℝ))) := by
      nlinarith [mul_pos (by positivity : (0 : ℝ) < 4 * (n : ℝ) ^ 2) hnm1_pos]
    calc
      (3 * (n : ℝ) + 1) /
          (4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) *
            (Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) + (1 + (1 / 2 : ℝ) / (n : ℝ))))
          ≤ (16 * ((n : ℝ) - 1)) / (8 * (n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
            exact div_le_div₀ (by positivity) hnum_le
              (mul_pos (by positivity) hnm1_pos) hden_ge2
      _ = 2 * ((n : ℝ) ^ 2)⁻¹ := by
        rw [div_eq_iff (mul_ne_zero (by positivity) hnm1_pos.ne')]
        calc
          16 * ((n : ℝ) - 1) = 2 * (((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2) * (8 * ((n : ℝ) - 1)) := by
            rw [inv_mul_cancel₀ (by positivity)]
            ring
          _ = 2 * ((n : ℝ) ^ 2)⁻¹ * (8 * (n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by ring
  have hC :
      (fun n : ℕ ↦
        (centralBinomHalf (n - 1) : ℝ) / gaussianMain (n - 1) -
          (1 + (-1 / 4 : ℝ) / (n : ℝ))) =O[F]
        (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    refine IsBigO.of_bound 5 ?_
    rw [Filter.eventually_inf_principal]
    filter_upwards [eventually_ge_atTop 3] with n hn ⟨r, hr⟩
    have hn_eq : n = 2 * r + 1 := hr
    have hr1 : 1 ≤ r := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnm1_eq : n - 1 = 2 * r := by omega
    have hnm1_pos : (0 : ℝ) < 2 * (r : ℝ) := by exact_mod_cast (by omega : 0 < 2 * r)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    conv_rhs => rw [abs_of_nonneg (by positivity)]
    rw [hnm1_eq]
    have hbd := centralBinomHalf_two_mul_div_gaussianMain_abs_le hr1
    have hid_shift :
        (1 - 1 / (4 * (2 * (r : ℝ)))) - (1 + (-1 / 4 : ℝ) / (n : ℝ)) =
          -1 / (4 * (2 * (r : ℝ)) * (n : ℝ)) := by
      have hid_n : (n : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hn_eq
      rw [hid_n, eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hnm1_pos.ne')
        (by positivity : 2 * (r : ℝ) + 1 ≠ 0))]
      calc
        (1 - 1 / (4 * (2 * (r : ℝ))) - (1 + (-1 / 4 : ℝ) / (2 * (r : ℝ) + 1))) *
            (4 * (2 * (r : ℝ)) * (2 * (r : ℝ) + 1))
            = -(1 / (4 * (2 * (r : ℝ))) * (4 * (2 * (r : ℝ)))) * (2 * (r : ℝ) + 1) +
                (1 / (2 * (r : ℝ) + 1) * (2 * (r : ℝ) + 1)) * (2 * (r : ℝ)) := by ring
        _ = -(2 * (r : ℝ) + 1) + 2 * (r : ℝ) := by
            rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hnm1_pos.ne'),
              div_mul_cancel₀ _ (by positivity)]
            ring
        _ = -1 := by ring
    have hden1 : (n : ℝ) ^ 2 ≤ 4 * (2 * (r : ℝ)) ^ 2 := by
      have hid_n : (n : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hn_eq
      have hr_ge : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      nlinarith
    have hterm1 : 1 / (2 * (r : ℝ)) ^ 2 ≤ 4 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hden2 : (n : ℝ) ^ 2 ≤ 4 * (2 * (r : ℝ)) * (n : ℝ) := by
      have hid_n : (n : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hn_eq
      have hr_ge : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      nlinarith
    have hterm2 : 1 / (4 * (2 * (r : ℝ)) * (n : ℝ)) ≤ 1 / (n : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) hden2
    calc
      |(centralBinomHalf (2 * r) : ℝ) / gaussianMain (2 * r) - (1 + (-1 / 4 : ℝ) / (n : ℝ))|
          = |((centralBinomHalf (2 * r) : ℝ) / gaussianMain (2 * r) -
                (1 - 1 / (4 * (2 * (r : ℝ))))) +
              ((1 - 1 / (4 * (2 * (r : ℝ)))) - (1 + (-1 / 4 : ℝ) / (n : ℝ)))| := by ring_nf
      _ ≤ |(centralBinomHalf (2 * r) : ℝ) / gaussianMain (2 * r) -
              (1 - 1 / (4 * (2 * (r : ℝ))))| +
            |-1 / (4 * (2 * (r : ℝ)) * (n : ℝ))| := by
          rw [hid_shift]
          exact abs_add_le _ _
      _ ≤ 1 / (2 * (r : ℝ)) ^ 2 + 1 / (4 * (2 * (r : ℝ)) * (n : ℝ)) := by
          rw [neg_div, abs_neg,
            abs_of_pos (div_pos one_pos (mul_pos (mul_pos (by norm_num) hnm1_pos) hn_pos))]
          exact add_le_add hbd le_rfl
      _ ≤ 4 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 := add_le_add hterm1 hterm2
      _ = 5 * ((n : ℝ) ^ 2)⁻¹ := by ring
  have hAB :
      (fun n : ℕ ↦
        ((n : ℝ) / ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) / ((n : ℝ) - 1))) -
          (1 + (-1 / 2 : ℝ) / (n : ℝ))) =O[F]
        (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simpa only [show (-1 : ℝ) + (1 / 2 : ℝ) = -1 / 2 by norm_num] using
      mul_one_add_div_isBigO hA hB hle
  have hABC := mul_one_add_div_isBigO hAB hC hle
  refine hABC.congr' ?_ EventuallyEq.rfl
  rw [Filter.EventuallyEq, Filter.eventually_inf_principal]
  filter_upwards [eventually_ge_atTop 3] with n hn ⟨r, hr⟩
  have hn_eq : n = 2 * r + 1 := hr
  have hr1 : 1 ≤ r := by omega
  have hnm1 : n - 1 = 2 * r := by omega
  have hK_nat :
      (r + 1) * centralBinomHalf (2 * r + 1) = (2 * r + 1) * centralBinomHalf (2 * r) := by
    rw [centralBinomHalf_two_mul, centralBinomHalf_two_mul_add_one]
    have h := Nat.add_one_mul_choose_eq (2 * r) r
    rw [← Nat.choose_symm_of_eq_add (by omega : 2 * r + 1 = r + (r + 1))] at h
    linarith
  have hK_real :
      (centralBinomHalf n : ℝ) =
        (2 * (n : ℝ) / ((n : ℝ) + 1)) * (centralBinomHalf (n - 1) : ℝ) := by
    rw [hnm1, hn_eq]
    have hKr : ((r : ℝ) + 1) * (centralBinomHalf (2 * r + 1) : ℝ) =
        (2 * (r : ℝ) + 1) * (centralBinomHalf (2 * r) : ℝ) := by exact_mod_cast hK_nat
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linarith [hKr]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hG_real :
      gaussianMain n =
        (2 / Real.sqrt ((n : ℝ) / ((n : ℝ) - 1))) * gaussianMain (n - 1) := by
    have hid_pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hsqrt_div : Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) =
        Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) - 1) := Real.sqrt_div hn_pos.le _
    rw [gaussianMain_def, gaussianMain_def, hid_pow, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one, hsqrt_div]
    have hsq_n : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsq_nm1 : Real.sqrt ((n : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hnm1_pos).ne'
    field_simp [hsq_n, hsq_nm1]
  have hG_nm1_ne : gaussianMain (n - 1) ≠ 0 := (gaussianMain_pos (by omega)).ne'
  have hsq_ratio : Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hn_pos hnm1_pos)).ne'
  have hnp1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hK_real, hG_real]
  have hid_main :
      2 * (n : ℝ) / ((n : ℝ) + 1) * (centralBinomHalf (n - 1) : ℝ) /
          (2 / Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) * gaussianMain (n - 1)) =
        (n : ℝ) / ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) *
          ((centralBinomHalf (n - 1) : ℝ) / gaussianMain (n - 1)) := by
    field_simp [hG_nm1_ne, hsq_ratio, hnp1]
  rw [hid_main]
  have hid_rhs : 1 - 3 / (4 * (n : ℝ)) = 1 + ((-1 / 2 : ℝ) + (-1 / 4 : ℝ)) / (n : ℝ) := by
    ring
  rw [hid_rhs]

/-- Even-dimension Gaussian expansion of `H_n`:
$H_n / (\sqrt{2/\pi} 2^n / \sqrt{n}) = 1 + \frac{5}{12n} + O(n^{-2})$ as $n \to \infty$ through
even $n$. -/
theorem harperSum_div_gaussianMain_even_isBigO :
    (fun n : ℕ ↦
      (harperSum n : ℝ) / gaussianMain n - (1 + 5 / (12 * (n : ℝ)))) =O[
        atTop ⊓ 𝓟 {n : ℕ | Even n}]
      (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  let F : Filter ℕ := atTop ⊓ 𝓟 {n : ℕ | Even n}
  have h1 : (fun n : ℕ ↦
      (harperSum n : ℝ) / (centralBinomHalf n : ℝ) - (1 + (2 / 3 : ℝ) / (n : ℝ))) =O[F]
      (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simpa only [show ∀ n : ℕ, 2 / (3 * (n : ℝ)) = (2 / 3 : ℝ) / (n : ℝ) from fun _ ↦ by ring] using
      harperSum_div_centralBinomHalf_even_isBigO
  have h2 : (fun n : ℕ ↦
      (centralBinomHalf n : ℝ) / gaussianMain n - (1 + (-1 / 4 : ℝ) / (n : ℝ))) =O[F]
      (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simpa only [show ∀ n : ℕ, 1 - 1 / (4 * (n : ℝ)) = 1 + (-1 / 4 : ℝ) / (n : ℝ) from
      fun _ ↦ by ring] using centralBinomHalf_div_gaussianMain_even_isBigO
  have hmul := mul_one_add_div_isBigO h1 h2 inf_le_left
  refine hmul.congr' ?_ EventuallyEq.rfl
  rw [Filter.EventuallyEq, Filter.eventually_inf_principal]
  filter_upwards [eventually_ge_atTop 1] with n _ _
  have hk_ne : (centralBinomHalf n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (centralBinomHalf_pos n)).ne'
  rw [div_mul_div_cancel₀ hk_ne]
  ring

/-- Odd-dimension Gaussian expansion of `H_n`:
$H_n / (\sqrt{2/\pi} 2^n / \sqrt{n}) = 1 + \frac{7}{12n} + O(n^{-2})$ as $n \to \infty$ through
odd $n$. -/
theorem harperSum_div_gaussianMain_odd_isBigO :
    (fun n : ℕ ↦
      (harperSum n : ℝ) / gaussianMain n - (1 + 7 / (12 * (n : ℝ)))) =O[
        atTop ⊓ 𝓟 {n : ℕ | Odd n}]
      (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  let F : Filter ℕ := atTop ⊓ 𝓟 {n : ℕ | Odd n}
  have h1 : (fun n : ℕ ↦
      (harperSum n : ℝ) / (centralBinomHalf n : ℝ) - (1 + (4 / 3 : ℝ) / (n : ℝ))) =O[F]
      (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simpa only [show ∀ n : ℕ, 4 / (3 * (n : ℝ)) = (4 / 3 : ℝ) / (n : ℝ) from fun _ ↦ by ring] using
      harperSum_div_centralBinomHalf_odd_isBigO
  have h2 : (fun n : ℕ ↦
      (centralBinomHalf n : ℝ) / gaussianMain n - (1 + (-3 / 4 : ℝ) / (n : ℝ))) =O[F]
      (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simpa only [show ∀ n : ℕ, 1 - 3 / (4 * (n : ℝ)) = 1 + (-3 / 4 : ℝ) / (n : ℝ) from
      fun _ ↦ by ring] using centralBinomHalf_div_gaussianMain_odd_isBigO
  have hmul := mul_one_add_div_isBigO h1 h2 inf_le_left
  refine hmul.congr' ?_ EventuallyEq.rfl
  rw [Filter.EventuallyEq, Filter.eventually_inf_principal]
  filter_upwards [eventually_ge_atTop 1] with n _ _
  have hk_ne : (centralBinomHalf n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (centralBinomHalf_pos n)).ne'
  rw [div_mul_div_cancel₀ hk_ne]
  ring

/-- Gaussian lower bound on `f(n)` in even dimensions (`\label{cor:Gaussian}`,
`\eqref{eq:relative-Gaussian}`): there exists $e = O(n^{-2})$ such that
$f(n) \ge \sqrt{2/\pi} \frac{2^n}{\sqrt{n}} (1 + \frac{5}{12n} + e(n))$ for all even $n \ge 2$. -/
theorem erdosF_ge_gaussianMain_mul_even :
    ∃ e : ℕ → ℝ, e =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) ∧
      ∀ n : ℕ, 1 ≤ n → Even n →
        gaussianMain n * (1 + 5 / (12 * (n : ℝ)) + e n) ≤ (erdosF n : ℝ) := by
  let e : ℕ → ℝ := fun n ↦
    if Even n then (harperSum n : ℝ) / gaussianMain n - (1 + 5 / (12 * (n : ℝ))) else 0
  refine ⟨e, ?_, fun n hn heven ↦ ?_⟩
  · obtain ⟨C, hC⟩ := harperSum_div_gaussianMain_even_isBigO.bound
    rw [eventually_inf_principal, eventually_atTop] at hC
    obtain ⟨N, hN⟩ := hC
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hN' : N ≤ n := le_trans (le_max_left _ _) hn
    by_cases he : Even n
    · simpa only [e, he, ↓reduceIte] using hN n hN' he
    · simp only [e, he, ↓reduceIte, norm_zero]
      have h0 : 0 ≤ ‖((n : ℝ) ^ 2)⁻¹‖ := norm_nonneg _
      have hC0 : 0 ≤ C := by
        obtain ⟨k, hk⟩ := show ∃ k : ℕ, max N 1 ≤ 2 * k from ⟨max N 1, by omega⟩
        have hkN : N ≤ 2 * k := le_trans (le_max_left _ _) hk
        have hkpos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) ^ 2 := by
          have : 1 ≤ 2 * k := le_trans (le_max_right _ _) hk
          exact_mod_cast (by positivity : 0 < (2 * k) ^ 2)
        have hb := hN (2 * k) hkN ⟨k, by ring⟩
        have hb_nonneg : 0 ≤ C * ‖(((2 * k : ℕ) : ℝ) ^ 2)⁻¹‖ := le_trans (norm_nonneg _) hb
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hkpos)] at hb_nonneg
        exact nonneg_of_mul_nonneg_left hb_nonneg (inv_pos.mpr hkpos)
      exact mul_nonneg hC0 h0
  · have hg_ne : gaussianMain n ≠ 0 := (gaussianMain_pos hn).ne'
    have hmul : gaussianMain n * (1 + 5 / (12 * (n : ℝ)) + e n) = (harperSum n : ℝ) := by
      simp only [e, heven, ↓reduceIte]
      calc
        gaussianMain n *
            (1 + 5 / (12 * (n : ℝ)) +
              ((harperSum n : ℝ) / gaussianMain n - (1 + 5 / (12 * (n : ℝ)))))
            = gaussianMain n * ((harperSum n : ℝ) / gaussianMain n) := by ring
        _ = (harperSum n : ℝ) := mul_div_cancel₀ _ hg_ne
    rw [hmul]
    exact_mod_cast erdosF_ge_harperSum hn

/-- Gaussian lower bound on `f(n)` in odd dimensions (`\label{cor:Gaussian}`,
`\eqref{eq:relative-Gaussian}`): there exists $e = O(n^{-2})$ such that
$f(n) \ge \sqrt{2/\pi} \frac{2^n}{\sqrt{n}} (1 + \frac{7}{12n} + e(n))$ for all odd $n \ge 1$. -/
theorem erdosF_ge_gaussianMain_mul_odd :
    ∃ e : ℕ → ℝ, e =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) ∧
      ∀ n : ℕ, 1 ≤ n → Odd n →
        gaussianMain n * (1 + 7 / (12 * (n : ℝ)) + e n) ≤ (erdosF n : ℝ) := by
  let e : ℕ → ℝ := fun n ↦
    if Odd n then (harperSum n : ℝ) / gaussianMain n - (1 + 7 / (12 * (n : ℝ))) else 0
  refine ⟨e, ?_, fun n hn hodd ↦ ?_⟩
  · obtain ⟨C, hC⟩ := harperSum_div_gaussianMain_odd_isBigO.bound
    rw [eventually_inf_principal, eventually_atTop] at hC
    obtain ⟨N, hN⟩ := hC
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hN' : N ≤ n := le_trans (le_max_left _ _) hn
    by_cases ho : Odd n
    · simpa only [e, ho, ↓reduceIte] using hN n hN' ho
    · simp only [e, ho, ↓reduceIte, norm_zero]
      have h0 : 0 ≤ ‖((n : ℝ) ^ 2)⁻¹‖ := norm_nonneg _
      have hC0 : 0 ≤ C := by
        obtain ⟨k, hk⟩ := show ∃ k : ℕ, max N 1 ≤ 2 * k + 1 from ⟨max N 1, by omega⟩
        have hkN : N ≤ 2 * k + 1 := le_trans (le_max_left _ _) hk
        have hkpos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by positivity
        have hb := hN (2 * k + 1) hkN ⟨k, rfl⟩
        have hb_nonneg : 0 ≤ C * ‖(((2 * k + 1 : ℕ) : ℝ) ^ 2)⁻¹‖ := le_trans (norm_nonneg _) hb
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hkpos)] at hb_nonneg
        exact nonneg_of_mul_nonneg_left hb_nonneg (inv_pos.mpr hkpos)
      exact mul_nonneg hC0 h0
  · have hg_ne : gaussianMain n ≠ 0 := (gaussianMain_pos hn).ne'
    have hmul : gaussianMain n * (1 + 7 / (12 * (n : ℝ)) + e n) = (harperSum n : ℝ) := by
      simp only [e, hodd, ↓reduceIte]
      calc
        gaussianMain n *
            (1 + 7 / (12 * (n : ℝ)) +
              ((harperSum n : ℝ) / gaussianMain n - (1 + 7 / (12 * (n : ℝ)))))
            = gaussianMain n * ((harperSum n : ℝ) / gaussianMain n) := by ring
        _ = (harperSum n : ℝ) := mul_div_cancel₀ _ hg_ne
    rw [hmul]
    exact_mod_cast erdosF_ge_harperSum hn

end GaussianScale

end DistinctSubsetSums
