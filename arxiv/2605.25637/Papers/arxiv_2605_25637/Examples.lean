module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Hindov, Evgeniy Lokharu, "On a class
   of sharp Sobolev type estimates with weights", arXiv:2605.25637,
   https://arxiv.org/abs/2605.25637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25637.MainTheorem

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Explicit Constant-Weight and Indicator-Weight Estimates

This module formalizes the constant-weight (`ρ ≡ 1`) and normalized indicator-weight
(`ρ = (b - a)⁻¹ χ_{[a,b]}`) weighted Sobolev estimates.

## Main declarations

* `Papers.arxiv_2605_25637.ex1EigenfunctionUnnorm`, `ex1Eigenfunction`, `ex1Eigenvalue`, and
  `Papers.arxiv_2605_25637.example1_constant_weight`: exact eigenpair and optimal Sobolev
  constant `Λ(k, 1) = k! / √((2k)!(2k + 1)!)` for `ρ ≡ 1` and `k ≥ 1`.
* `Papers.arxiv_2605_25637.intervalAvgWeight` and
  `Papers.arxiv_2605_25637.example2_indicator_weight_k1`: exact eigenvalue
  `μ = 12 / (4(2a + b) - 3(a + b)^2)`, optimal constant, and sharp inequality at `k = 1`.

## Source correspondence

* `Final_arxiv_valid.tex` (`arXiv:2605.25637`):
  - Section 1, Example 1 (`ρ ≡ 1`, lines 217–221) and Example 2
    (`ρ = (b - a)⁻¹ χ_{[a,b]}` at `k = 1`, lines 223–226).

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2605_25637

open MeasureTheory Set Filter Topology
open scoped ContDiff

private lemma zero_le_one_ex : (0 : ℝ) ≤ 1 := zero_le_one

private lemma zero_mem_uIcc_ex : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one_ex]
  exact left_mem_Icc.mpr zero_le_one_ex

private lemma mem_uIcc_ex {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : x ∈ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one_ex]
  exact hx

/-! ### Constant weight `ρ ≡ 1` -/

/-- Unnormalized positive eigenfunction `x^k (1 - x)^k` for constant weight `ρ ≡ 1`. -/
def ex1EigenfunctionUnnorm (k : ℕ) (x : ℝ) : ℝ :=
  x ^ k * (1 - x) ^ k

/-- Normalized positive eigenfunction `((2k + 1)! / (k!)^2) x^k (1 - x)^k` for `ρ ≡ 1`. -/
noncomputable def ex1Eigenfunction (k : ℕ) (x : ℝ) : ℝ :=
  (((2 * k + 1).factorial : ℝ) / ((k.factorial : ℝ) ^ 2)) * (x ^ k * (1 - x) ^ k)

/-- Explicit eigenvalue `μ = (2k)! (2k + 1)! / (k!)^2` for constant weight `ρ ≡ 1`. -/
noncomputable def ex1Eigenvalue (k : ℕ) : ℝ :=
  (((2 * k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ)) / ((k.factorial : ℝ) ^ 2)

private lemma iteratedDeriv_one_sub_pow (k i : ℕ) :
    ∀ x : ℝ, iteratedDeriv i (fun t : ℝ => (1 - t) ^ k) x =
      (-1 : ℝ) ^ i * (k.descFactorial i : ℝ) * (1 - x) ^ (k - i) := by
  induction i with
  | zero => intro x; simp
  | succ i ih =>
    intro x
    have hfn : iteratedDeriv i (fun t : ℝ => (1 - t) ^ k) =
        fun t : ℝ => (-1 : ℝ) ^ i * (k.descFactorial i : ℝ) * (1 - t) ^ (k - i) := funext ih
    rw [iteratedDeriv_succ, hfn]
    by_cases hik : k - i = 0
    · have hconst : (fun t : ℝ => (-1 : ℝ) ^ i * (k.descFactorial i : ℝ) * (1 - t) ^ (k - i)) =
          fun _ => (-1 : ℝ) ^ i * (k.descFactorial i : ℝ) := by
        ext t
        simp [hik]
      have hkle : k < i + 1 := by omega
      rw [hconst, deriv_const, Nat.descFactorial_eq_zero_iff_lt.mpr hkle, Nat.cast_zero,
        mul_zero, zero_mul]
    · have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      have hpow := (hasDerivAt_pow (k - i) (1 - x)).comp x hsub
      have hmul : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ i * (k.descFactorial i : ℝ) *
          (1 - t) ^ (k - i)) ((-1 : ℝ) ^ i * (k.descFactorial i : ℝ) *
          (((k - i : ℕ) : ℝ) * (1 - x) ^ (k - i - 1) * (-1))) x :=
        hpow.const_mul ((-1 : ℝ) ^ i * (k.descFactorial i : ℝ))
      rw [hmul.deriv, Nat.descFactorial_succ, pow_succ]
      have hexp : k - i - 1 = k - (i + 1) := by omega
      rw [hexp]
      push_cast
      ring

private lemma dirichletBC_ex1_unnorm (k : ℕ) : dirichletBC k (ex1EigenfunctionUnnorm k) := by
  have hcd : ContDiff ℝ (k : ℕ) (ex1EigenfunctionUnnorm k) := by
    unfold ex1EigenfunctionUnnorm
    fun_prop
  intro j hj
  have hj_le : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj.le
  rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
      (hcd.contDiffAt.of_le hj_le) (left_mem_Icc.mpr zero_le_one_ex),
    iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
      (hcd.contDiffAt.of_le hj_le) (right_mem_Icc.mpr zero_le_one_ex)]
  have heq_fn : ex1EigenfunctionUnnorm k =
      (fun x : ℝ => x ^ k) * fun x : ℝ => (1 - x) ^ k := rfl
  have hcd1 : ContDiffAt ℝ j (fun x : ℝ => x ^ k) 0 := by fun_prop
  have hcd2 : ContDiffAt ℝ j (fun x : ℝ => (1 - x) ^ k) 0 := by fun_prop
  have hcd1' : ContDiffAt ℝ j (fun x : ℝ => x ^ k) 1 := by fun_prop
  have hcd2' : ContDiffAt ℝ j (fun x : ℝ => (1 - x) ^ k) 1 := by fun_prop
  refine ⟨?_, ?_⟩
  · rw [heq_fn, iteratedDeriv_mul hcd1 hcd2]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    rw [iteratedDeriv_pow, zero_pow (by omega : k - i ≠ 0), mul_zero, mul_zero, zero_mul]
  · rw [heq_fn, iteratedDeriv_mul hcd1' hcd2']
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    rw [iteratedDeriv_one_sub_pow, sub_self, zero_pow (by omega : k - (j - i) ≠ 0), mul_zero,
      mul_zero]

private lemma iteratedDeriv_ex1_unnorm_top (k : ℕ) (x : ℝ) :
    iteratedDeriv (2 * k) (ex1EigenfunctionUnnorm k) x =
      (-1 : ℝ) ^ k * ((2 * k).factorial : ℝ) := by
  have heq_fn : ex1EigenfunctionUnnorm k =
      (fun t : ℝ => t ^ k) * fun t : ℝ => (1 - t) ^ k := rfl
  have hcd1 : ContDiffAt ℝ (2 * k) (fun t : ℝ => t ^ k) x := by fun_prop
  have hcd2 : ContDiffAt ℝ (2 * k) (fun t : ℝ => (1 - t) ^ k) x := by fun_prop
  rw [heq_fn, iteratedDeriv_mul hcd1 hcd2]
  have hsingle :
      (∑ i ∈ Finset.range (2 * k + 1),
        ((2 * k).choose i : ℝ) *
          iteratedDeriv i (fun t : ℝ => t ^ k) x *
          iteratedDeriv (2 * k - i) (fun t : ℝ => (1 - t) ^ k) x) =
        ((2 * k).choose k : ℝ) *
          iteratedDeriv k (fun t : ℝ => t ^ k) x *
          iteratedDeriv (2 * k - k) (fun t : ℝ => (1 - t) ^ k) x := by
    refine Finset.sum_eq_single k (fun i _ hik => ?_) (fun hnot => by
      exfalso
      exact hnot (Finset.mem_range.mpr (by omega)))
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · rw [iteratedDeriv_one_sub_pow,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k < 2 * k - i),
        Nat.cast_zero, mul_zero, zero_mul, mul_zero]
    · rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hgt,
        Nat.cast_zero, zero_mul, mul_zero, zero_mul]
  rw [hsingle, iteratedDeriv_pow, iteratedDeriv_one_sub_pow, show 2 * k - k = k by omega]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]
  have hchoose : ((2 * k).choose k : ℝ) * (k.factorial : ℝ) * (k.factorial : ℝ) =
      ((2 * k).factorial : ℝ) := by
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
    rw [show 2 * k - k = k by omega] at hch
    exact_mod_cast hch
  calc
    ((2 * k).choose k : ℝ) * (k.factorial : ℝ) * ((-1 : ℝ) ^ k * (k.factorial : ℝ))
      = (-1 : ℝ) ^ k * (((2 * k).choose k : ℝ) * (k.factorial : ℝ) * (k.factorial : ℝ)) := by
          ring
    _ = (-1 : ℝ) ^ k * ((2 * k).factorial : ℝ) := by rw [hchoose]

/-- For `k ≥ 1` and constant weight `ρ ≡ 1`, `(ex1Eigenfunction k, ex1Eigenvalue k)` is a
positive normalized eigenpair (`IsEigenpair`), `1 / Λ(k, 1) = √((2k)!(2k+1)!) / k!`,
`Λ(k, 1) = k! / √((2k)!(2k+1)!)`, and every `u ∈ H^k_0(0, 1)` satisfies the sharp estimate. -/
theorem example1_constant_weight {k : ℕ} (hk : 1 ≤ k) :
    IsEigenpair k (fun _ => 1) (ex1Eigenfunction k) (ex1Eigenvalue k) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < ex1Eigenfunction k x) ∧
      invOptimalConstant k (fun _ => 1) =
        Real.sqrt (((2 * k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ)) / (k.factorial : ℝ) ∧
      optimalConstant k (fun _ => 1) =
        (k.factorial : ℝ) / Real.sqrt (((2 * k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ)) ∧
      ∀ u : ℝ → ℝ, InH1k0 k u →
        ∫ x in (0 : ℝ)..1, |u x| ≤
          ((k.factorial : ℝ) /
            Real.sqrt (((2 * k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ))) *
            Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2) := by
  let c : ℝ := ((2 * k + 1).factorial : ℝ) / ((k.factorial : ℝ) ^ 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < ex1Eigenfunction k x := fun x hx => by
    unfold ex1Eigenfunction
    exact mul_pos hc_pos (mul_pos (pow_pos hx.1 k) (pow_pos (sub_pos.mpr hx.2) k))
  have hcd : ContDiff ℝ (2 * k : ℕ) (ex1Eigenfunction k) := by
    unfold ex1Eigenfunction
    fun_prop
  have hbc : dirichletBC k (ex1Eigenfunction k) := by
    have heq : ex1Eigenfunction k = c • ex1EigenfunctionUnnorm k := by
      ext x
      simp [ex1Eigenfunction, ex1EigenfunctionUnnorm, c, smul_eq_mul]
    rw [heq]
    exact (dirichletBC_ex1_unnorm k).smul c
  have hf_int : IntervalIntegrable (fun x => ex1Eigenvalue k * 1 *
      Real.sign (ex1Eigenfunction k x)) volume 0 1 := by
    have hcont : ContinuousOn (ex1Eigenfunction k) (Icc (0 : ℝ) 1) := hcd.continuous.continuousOn
    exact intervalIntegrable_mul_sign (intervalIntegrable_const (c := (1 : ℝ))) hcont
      (ex1Eigenvalue k)
  have hode : ∀ x ∈ Ioo (0 : ℝ) 1, (-1 : ℝ) ^ k * iteratedDeriv (2 * k) (ex1Eigenfunction k) x =
      ex1Eigenvalue k * 1 * Real.sign (ex1Eigenfunction k x) := by
    intro x hx
    have hsm : ex1Eigenfunction k = c • ex1EigenfunctionUnnorm k := by
      ext t
      simp [ex1Eigenfunction, ex1EigenfunctionUnnorm, c, smul_eq_mul]
    rw [Real.sign_of_pos (hpos x hx), mul_one, mul_one, hsm, iteratedDeriv_const_smul_field,
      iteratedDeriv_ex1_unnorm_top, smul_eq_mul]
    have hneg : (-1 : ℝ) ^ k * (c * ((-1 : ℝ) ^ k * ((2 * k).factorial : ℝ))) =
        c * (((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((2 * k).factorial : ℝ)) := by ring
    rw [hneg, ← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow, one_mul]
    dsimp only [c, ex1Eigenvalue]
    ring
  have hbvp : IsPolyharmonicBVP k (ex1Eigenfunction k)
      (fun x => ex1Eigenvalue k * 1 * Real.sign (ex1Eigenfunction k x)) :=
    isPolyharmonicBVP_of_contDiffOn hk hf_int hcd.contDiffOn hbc hode
  have hnorm : ∫ x in (0 : ℝ)..1, |ex1Eigenfunction k x| * 1 = 1 := by
    have hcongr : ∫ x in (0 : ℝ)..1, |ex1Eigenfunction k x| * 1 =
        c * ∫ x in (0 : ℝ)..1, x ^ k * (1 - x) ^ k := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one_ex] at hx
      have hnn : 0 ≤ ex1Eigenfunction k x := mul_nonneg hc_pos.le
        (mul_nonneg (pow_nonneg hx.1 k) (pow_nonneg (sub_nonneg.mpr hx.2) k))
      rw [abs_of_nonneg hnn, mul_one]
      rfl
    rw [hcongr, beta_integral_nat k k, show k + k + 1 = 2 * k + 1 by omega]
    push_cast
    have hk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2k_ne : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
    dsimp only [c]
    field_simp [hk_ne, h2k_ne]
  have heig : IsEigenpair k (fun _ => 1) (ex1Eigenfunction k) (ex1Eigenvalue k) := ⟨hbvp, hnorm⟩
  have hopt := invOptimalConstant_eq_sqrt_of_positive_eigenpair hk intervalIntegrable_const
    (Filter.Eventually.of_forall fun _ _ => zero_le_one) (by simp) heig
    fun x hx => (hpos x hx).le
  have hsqrt : Real.sqrt (ex1Eigenvalue k) =
      Real.sqrt (((2 * k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ)) / (k.factorial : ℝ) := by
    unfold ex1Eigenvalue
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  have hinv_c : invOptimalConstant k (fun _ => 1) =
      Real.sqrt (((2 * k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ)) / (k.factorial : ℝ) :=
    hopt.1.trans hsqrt
  have hopt_c : optimalConstant k (fun _ => 1) =
      (k.factorial : ℝ) / Real.sqrt (((2 * k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ)) := by
    rw [hopt.2.1, hsqrt, inv_div]
  refine ⟨heig, hpos, hinv_c, hopt_c, fun u hu => ?_⟩
  have hineq := sobolev_inequality hk intervalIntegrable_const
    (Filter.Eventually.of_forall fun _ _ => zero_le_one) (by simp) hu
  simpa only [mul_one, hopt_c] using hineq

/-! ### Example 2: normalized indicator weight `ρ = (b - a)⁻¹ χ_{[a,b]}` at `k = 1` -/

/-- Normalized indicator weight `(b - a)⁻¹ χ_{[a, b]}` on `[0, 1]`. -/
noncomputable def intervalAvgWeight (a b x : ℝ) : ℝ :=
  if x ∈ Icc a b then (b - a)⁻¹ else 0

private lemma intervalAvgWeight_nonneg {a b : ℝ} (hab : a < b) :
    ∀ x, 0 ≤ intervalAvgWeight a b x := fun x => by
  unfold intervalAvgWeight
  split_ifs
  · exact inv_nonneg.mpr (sub_pos.mpr hab).le
  · exact le_rfl

private lemma intervalAvgWeight_int_zero_left {a b : ℝ} (c d : ℝ) (hc : c ≤ d) (hd : d ≤ a) :
    IntervalIntegrable (intervalAvgWeight a b) volume c d ∧
      ∫ x in c..d, intervalAvgWeight a b x = 0 ∧
      ∫ x in c..d, (1 - x) * intervalAvgWeight a b x = 0 := by
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc c d → (0 : ℝ) = intervalAvgWeight a b x := by
    filter_upwards [volume.ae_ne a] with x hxa hmem
    rw [uIoc_of_le hc] at hmem
    have hlt : x < a := lt_of_le_of_ne (hmem.2.trans hd) hxa
    have hnot : x ∉ Icc a b := fun hx => hlt.not_ge hx.1
    simp [intervalAvgWeight, hnot]
  have hae2 : ∀ᵐ x ∂volume, x ∈ uIoc c d → (0 : ℝ) = (1 - x) * intervalAvgWeight a b x := by
    filter_upwards [hae] with x hx hmem
    rw [← hx hmem, mul_zero]
  refine ⟨intervalIntegrable_const.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae),
    ?_, ?_⟩
  · rw [← intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  · rw [← intervalIntegral.integral_congr_ae hae2, intervalIntegral.integral_zero]

private lemma intervalAvgWeight_int_zero_right {a b : ℝ} (c d : ℝ) (hc : c ≤ d) (hbc : b ≤ c) :
    IntervalIntegrable (intervalAvgWeight a b) volume c d ∧
      ∫ x in c..d, intervalAvgWeight a b x = 0 ∧
      ∫ x in c..d, (1 - x) * intervalAvgWeight a b x = 0 := by
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc c d → (0 : ℝ) = intervalAvgWeight a b x := by
    refine Filter.Eventually.of_forall fun x hmem => ?_
    rw [uIoc_of_le hc] at hmem
    have hgt : b < x := hbc.trans_lt hmem.1
    have hnot : x ∉ Icc a b := fun hx => hgt.not_ge hx.2
    simp [intervalAvgWeight, hnot]
  have hae2 : ∀ᵐ x ∂volume, x ∈ uIoc c d → (0 : ℝ) = (1 - x) * intervalAvgWeight a b x := by
    filter_upwards [hae] with x hx hmem
    rw [← hx hmem, mul_zero]
  refine ⟨intervalIntegrable_const.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae),
    ?_, ?_⟩
  · rw [← intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  · rw [← intervalIntegral.integral_congr_ae hae2, intervalIntegral.integral_zero]

private lemma intervalAvgWeight_int_sub_Icc {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ b) :
    IntervalIntegrable (intervalAvgWeight a b) volume c d ∧
      ∫ x in c..d, intervalAvgWeight a b x = (d - c) * (b - a)⁻¹ := by
  have hcongr : EqOn (intervalAvgWeight a b) (fun _ => (b - a)⁻¹) (uIcc c d) := fun x hx => by
    rw [uIcc_of_le hcd] at hx
    have hxab : x ∈ Icc a b := ⟨hac.trans hx.1, hx.2.trans hdb⟩
    simp [intervalAvgWeight, hxab]
  refine ⟨(intervalIntegrable_const (c := (b - a)⁻¹)).congr
    (fun x hx => (hcongr (uIoc_subset_uIcc hx)).symm), ?_⟩
  rw [intervalIntegral.integral_congr (fun x hx => hcongr hx), intervalIntegral.integral_const,
    smul_eq_mul]

/-- Explicit `k = 1` solution for `ρ = (b - a)⁻¹ χ_{[a,b]}` (`0 ≤ a < b ≤ 1`):
`μ = 12 / (4(2a + b) - 3(a + b)^2)`, `0 < 4(2a + b) - 3(a + b)^2`,
`(invOptimalConstant 1 ρ)^2 = μ`, and the sharp weighted Sobolev inequality holds. -/
theorem example2_indicator_weight_k1 {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < 4 * (2 * a + b) - 3 * (a + b) ^ 2 ∧
      let ρ := intervalAvgWeight a b
      let μ := (12 : ℝ) / (4 * (2 * a + b) - 3 * (a + b) ^ 2)
      invOptimalConstant 1 ρ = Real.sqrt μ ∧
      optimalConstant 1 ρ = (Real.sqrt μ)⁻¹ ∧
      (∃ v : ℝ → ℝ, IsEigenpair 1 ρ v μ ∧ ∀ x ∈ Ioo (0 : ℝ) 1, 0 < v x) ∧
      ∀ u : ℝ → ℝ, InH1k0 1 u →
        ∫ x in (0 : ℝ)..1, |u x| * ρ x ≤
          (Real.sqrt μ)⁻¹ *
            Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin 1 u (Icc (0 : ℝ) 1) x) ^ 2) := by
  let ρ := intervalAvgWeight a b
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have h0a := intervalAvgWeight_int_zero_left (a := a) (b := b) 0 a ha le_rfl
  have hab_piece := intervalAvgWeight_int_sub_Icc (a := a) (b := b) le_rfl hab.le le_rfl
  have hb1 := intervalAvgWeight_int_zero_right (a := a) (b := b) b 1 hb le_rfl
  have hρ_int : IntervalIntegrable ρ volume 0 1 :=
    (h0a.1.trans hab_piece.1).trans hb1.1
  have hρ_nn : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ ρ x :=
    Filter.Eventually.of_forall fun x _ => intervalAvgWeight_nonneg hab x
  have hρ_int_one : ∫ x in (0 : ℝ)..1, ρ x = 1 := by
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals h0a.1 hab_piece.1
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (h0a.1.trans hab_piece.1) hb1.1
    rw [← hsp2, ← hsp1, h0a.2.1, hab_piece.2, hb1.2.1, zero_add, add_zero,
      mul_inv_cancel₀ hba_pos.ne']
  have hρ_pos : 0 < ∫ x in (0 : ℝ)..1, ρ x := by rw [hρ_int_one]; norm_num
  obtain ⟨v, μ_e, hv_eig, hμ_pos, hv_pos, _⟩ :=
    existsUnique_positive_eigenpair (k := 1) le_rfl hρ_int hρ_nn hρ_pos
  have hv_lin : IsPolyharmonicBVP 1 v (fun x => μ_e * ρ x) := by
    refine isPolyharmonicBVP_congr_rhs hv_eig.bvp (hρ_int.const_mul μ_e) ?_
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Real.sign_of_pos (hv_pos x hx), mul_one]
  have hv_norm_raw : ∫ x in (0 : ℝ)..1, v x * ρ x = 1 := by
    have heq : ∫ x in (0 : ℝ)..1, v x * ρ x = ∫ x in (0 : ℝ)..1, |v x| * ρ x := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume.ae_ne 1] with x hx1 hmem
      rw [uIoc_of_le zero_le_one_ex] at hmem
      rw [abs_of_pos (hv_pos x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx1⟩)]
    exact heq.trans hv_eig.norm_eq_one
  have h_inv_formula := inv_mu_k1_eq hμ_pos.ne' hv_lin hv_norm_raw
  let C₀ : ℝ := 1 - (a + b) / 2
  have hC₀_eq : ∫ t in (0 : ℝ)..1, (1 - t) * ρ t = C₀ := by
    have h_ab : ∫ t in a..b, (1 - t) * ρ t = C₀ := by
      have hcongr : ∫ t in a..b, (1 - t) * ρ t = (b - a)⁻¹ * ∫ t in a..b, (1 - t) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hab.le] at ht
        simp [ρ, intervalAvgWeight, ht, mul_comm]
      have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := fun t _ => by
        have h : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - 2 * t ^ (2 - 1) / 2) t := by
          change HasDerivAt ((fun s : ℝ => s) - (fun s : ℝ => s ^ 2 / 2)) _ t
          exact (hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)
        convert h using 1
        ring
      have hint_1t : ∫ t in a..b, (1 - t) = (b - a) * C₀ := by
        have hc : Continuous (fun t : ℝ => 1 - t) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable a b)]
        dsimp only [C₀]
        ring
      rw [hcongr, hint_1t, ← mul_assoc, inv_mul_cancel₀ hba_pos.ne', one_mul]
    have hmul_int : IntervalIntegrable (fun t => (1 - t) * ρ t) volume 0 a :=
      h0a.1.continuousOn_mul (by fun_prop : ContinuousOn (fun t : ℝ => 1 - t) (uIcc 0 a))
    have hmul_ab : IntervalIntegrable (fun t => (1 - t) * ρ t) volume a b :=
      hab_piece.1.continuousOn_mul (by fun_prop : ContinuousOn (fun t : ℝ => 1 - t) (uIcc a b))
    have hmul_b1 : IntervalIntegrable (fun t => (1 - t) * ρ t) volume b 1 :=
      hb1.1.continuousOn_mul (by fun_prop : ContinuousOn (fun t : ℝ => 1 - t) (uIcc b 1))
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals hmul_int hmul_ab
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hmul_int.trans hmul_ab) hmul_b1
    rw [← hsp2, ← hsp1, h0a.2.2, h_ab, hb1.2.2, zero_add, add_zero]
  have hprefix_0a : ∀ x ∈ uIcc (0 : ℝ) a, ∫ t in (0 : ℝ)..x, ρ t = 0 := fun x hx => by
    rw [uIcc_of_le ha] at hx
    exact (intervalAvgWeight_int_zero_left (a := a) (b := b) 0 x hx.1 hx.2).2.1
  have hprefix_ab : ∀ x ∈ uIcc a b, ∫ t in (0 : ℝ)..x, ρ t = (x - a) / (b - a) := fun x hx => by
    rw [uIcc_of_le hab.le] at hx
    have hax := intervalAvgWeight_int_sub_Icc (a := a) (b := b) le_rfl hx.1 hx.2
    rw [← intervalIntegral.integral_add_adjacent_intervals h0a.1 hax.1, h0a.2.1, zero_add, hax.2,
      div_eq_mul_inv]
  have hprefix_b1 : ∀ x ∈ uIcc b 1, ∫ t in (0 : ℝ)..x, ρ t = 1 := fun x hx => by
    rw [uIcc_of_le hb] at hx
    have hbx := intervalAvgWeight_int_zero_right (a := a) (b := b) b x hx.1 le_rfl
    have h1 := intervalIntegral.integral_add_adjacent_intervals h0a.1 hab_piece.1
    have h2 := intervalIntegral.integral_add_adjacent_intervals (h0a.1.trans hab_piece.1) hbx.1
    rw [← h2, ← h1, h0a.2.1, hab_piece.2, hbx.2.1, zero_add, add_zero,
      mul_inv_cancel₀ hba_pos.ne']
  let G : ℝ → ℝ := fun x => C₀ - ∫ t in (0 : ℝ)..x, ρ t
  have hG_cont : ContinuousOn G (Icc (0 : ℝ) 1) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hρ_int zero_mem_uIcc_ex
    rw [uIcc_of_le zero_le_one_ex] at hprim
    exact continuousOn_const.sub hprim
  have hG_sq_int : IntervalIntegrable (fun x => G x ^ 2) volume 0 1 :=
    (hG_cont.pow 2).intervalIntegrable_of_Icc zero_le_one_ex
  have hpiece1 : ∫ x in (0 : ℝ)..a, G x ^ 2 = a * C₀ ^ 2 := by
    have hcongr : ∫ x in (0 : ℝ)..a, G x ^ 2 = ∫ _x in (0 : ℝ)..a, C₀ ^ 2 :=
      intervalIntegral.integral_congr fun x hx => by simp [G, hprefix_0a x hx]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpiece2 : ∫ x in a..b, G x ^ 2 = (b - a) / 3 * (C₀ ^ 3 - (C₀ - 1) ^ 3) := by
    have hcongr : ∫ x in a..b, G x ^ 2 =
        ∫ x in a..b, (C₀ - (x - a) / (b - a)) ^ 2 :=
      intervalIntegral.integral_congr fun x hx => by simp [G, hprefix_ab x hx]
    let F : ℝ → ℝ := fun x => -((b - a) / 3) * (C₀ - (x - a) / (b - a)) ^ 3
    have hderiv : ∀ x ∈ uIcc a b, HasDerivAt F ((C₀ - (x - a) / (b - a)) ^ 2) x := fun x _ => by
      have hd1 : HasDerivAt (fun y : ℝ => C₀ - (y - a) / (b - a)) (-(b - a)⁻¹) x := by
        have hlin : HasDerivAt (fun y : ℝ => (y - a) / (b - a)) (1 / (b - a)) x :=
          ((hasDerivAt_id' x).sub_const a).div_const (b - a)
        have hsub : HasDerivAt (fun y : ℝ => C₀ - (y - a) / (b - a)) (0 - 1 / (b - a)) x := by
          change HasDerivAt ((fun _ => C₀) - fun y : ℝ => (y - a) / (b - a)) _ x
          exact (hasDerivAt_const x C₀).sub hlin
        simpa [div_eq_mul_inv] using hsub
      have hd2 : HasDerivAt F
          (-((b - a) / 3) * ((3 : ℝ) * (C₀ - (x - a) / (b - a)) ^ (3 - 1) * -(b - a)⁻¹)) x :=
        ((hasDerivAt_pow 3 (C₀ - (x - a) / (b - a))).comp x hd1).const_mul (-((b - a) / 3))
      have heq_d : -((b - a) / 3) * ((3 : ℝ) * (C₀ - (x - a) / (b - a)) ^ (3 - 1) * -(b - a)⁻¹) =
          (C₀ - (x - a) / (b - a)) ^ 2 := by
        rw [show (3 - 1 : ℕ) = 2 by decide]
        calc
          -((b - a) / 3) * ((3 : ℝ) * (C₀ - (x - a) / (b - a)) ^ 2 * -(b - a)⁻¹)
            = ((b - a) * (b - a)⁻¹) * (C₀ - (x - a) / (b - a)) ^ 2 := by ring
          _ = (C₀ - (x - a) / (b - a)) ^ 2 := by rw [mul_inv_cancel₀ hba_pos.ne', one_mul]
      rwa [heq_d] at hd2
    have hcont_f : Continuous (fun x : ℝ => (C₀ - (x - a) / (b - a)) ^ 2) := by fun_prop
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_f.intervalIntegrable a b)]
    dsimp only [F]
    have ha_val : C₀ - (a - a) / (b - a) = C₀ := by ring
    have hb_val : C₀ - (b - a) / (b - a) = C₀ - 1 := by
      field_simp [hba_pos.ne']
    rw [ha_val, hb_val]
    ring
  have hpiece3 : ∫ x in b..1, G x ^ 2 = (1 - b) * (C₀ - 1) ^ 2 := by
    have hcongr : ∫ x in b..1, G x ^ 2 = ∫ _x in b..1, (C₀ - 1) ^ 2 :=
      intervalIntegral.integral_congr fun x hx => by simp [G, hprefix_b1 x hx]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  have hG_0a := hG_sq_int.mono_set (uIcc_subset_uIcc zero_mem_uIcc_ex
    (mem_uIcc_ex ⟨ha, hab.le.trans hb⟩))
  have hG_ab := hG_sq_int.mono_set (uIcc_subset_uIcc (mem_uIcc_ex ⟨ha, hab.le.trans hb⟩)
    (mem_uIcc_ex ⟨ha.trans hab.le, hb⟩))
  have hG_b1 := hG_sq_int.mono_set (uIcc_subset_uIcc (mem_uIcc_ex ⟨ha.trans hab.le, hb⟩)
    (mem_uIcc_ex (right_mem_Icc.mpr zero_le_one_ex)))
  have h_inv_val : μ_e⁻¹ = (4 * (2 * a + b) - 3 * (a + b) ^ 2) / 12 := by
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals hG_0a hG_ab
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hG_0a.trans hG_ab) hG_b1
    have heq_G : (∫ x in (0 : ℝ)..1, (C₀ - ∫ t in (0 : ℝ)..x, ρ t) ^ 2) =
        ∫ x in (0 : ℝ)..1, G x ^ 2 := rfl
    rw [h_inv_formula, hC₀_eq, heq_G, ← hsp2, ← hsp1, hpiece1, hpiece2, hpiece3]
    dsimp only [C₀]
    ring
  have hden_pos : 0 < 4 * (2 * a + b) - 3 * (a + b) ^ 2 := by
    have hpos_inv : 0 < μ_e⁻¹ := inv_pos.mpr hμ_pos
    linarith
  have hμ_eq : μ_e = (12 : ℝ) / (4 * (2 * a + b) - 3 * (a + b) ^ 2) := by
    have h1 := congrArg (·⁻¹) h_inv_val
    simpa [inv_inv, inv_div] using h1
  have hopt := invOptimalConstant_eq_sqrt_of_positive_eigenpair (k := 1) le_rfl hρ_int hρ_nn hρ_pos
    hv_eig fun x hx => (hv_pos x hx).le
  rw [hμ_eq] at hopt hv_eig
  refine ⟨hden_pos, hopt.1, hopt.2.1, ⟨v, hv_eig, hv_pos⟩, fun u hu => ?_⟩
  have hineq := sobolev_inequality (k := 1) le_rfl hρ_int hρ_nn hρ_pos hu
  simpa only [hopt.2.1] using hineq

end Papers.arxiv_2605_25637
