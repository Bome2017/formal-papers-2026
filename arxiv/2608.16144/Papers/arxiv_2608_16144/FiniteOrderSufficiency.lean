module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Fu, Jiange Li, "Central limit theorem
   in Rényi divergence for lattice random variables", arXiv:2608.16144,
   https://arxiv.org/abs/2608.16144. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_16144/README.md.
-/

public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2608_16144.Basic
public import Papers.arxiv_2608_16144.DivergenceBridges
public import Papers.arxiv_2608_16144.RenyiExpansionCoeffs

import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_2608_16144.BulkTaylorSetup
import Papers.arxiv_2608_16144.FiniteOrderSummability
import Papers.arxiv_2608_16144.FiniteOrderTailDecay
import Papers.arxiv_2608_16144.GaussianMoments

/-!
# Sufficiency and Rényi Divergence Asymptotic Expansion (`ssec:sufficiency`)

Formalizes the logarithmic Taylor composition for `D_α(S_n ‖ Z_n)` and proves the asymptotic
expansion `renyiDiv_asymptotic_expansion` and convergence
`tendsto_renyiDiv_normalizedSumLaw_zero_of_subGaussian` from Section 8.1 (`ssec:sufficiency`) of
Zhen Fu and Jiange Li, *"Central limit theorem in Rényi divergence for lattice random variables"*
(`arXiv:2608.16144`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_16144.renyiDiv_asymptotic_expansion`: full asymptotic expansion of
  `(D_α(S_n ‖ Z_n)).toReal` in negative powers `n ^ (-j)` with cumulant-polynomial coefficients
  `renyiLogExpansionCoeff`.
* `Papers.arxiv_2608_16144.tendsto_renyiDiv_normalizedSumLaw_zero_of_subGaussian`: sufficiency
  direction `D_α(S_n ‖ Z_n) → 0` of `thm:main`.

## Source correspondence

* Section 1.2 (`thm:main`, lines 229--246) and Section 8.1 (`ssec:sufficiency`, lines 1927--1932)
  of `Renyi_CLT.tex` (`arXiv:2608.16144`).

## Formalization Notes

* Section 8.1 (`Renyi_CLT.tex` line 1930 of `arXiv:2608.16144`): writes the unlogged bulk
  coefficients $b_j$ inside $(\alpha - 1)^{-1} \sum_{j=1}^{\lfloor s/2 - 1 \rfloor} b_j n^{-j}$
  after applying $\log$ to $A_{n,\alpha}$; `renyiDiv_asymptotic_expansion` proves the true
  expansion with `renyiLogExpansionCoeff` (see `RenyiExpansionCoeffs.lean` and
  `ErrataCounterexamples.lean`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal Topology

namespace Papers.arxiv_2608_16144

private lemma abs_log_one_add_sub_sum_le (K : ℕ) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - ∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (m - 1) / (m : ℝ) * u ^ m| ≤
      2 * |u| ^ (K + 1) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t)
  let P : ℝ → ℝ := fun t ↦ ∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (m - 1) / (m : ℝ) * t ^ m
  have hf_diff : ∀ t : ℝ, |t| ≤ 1 / 2 →
      HasDerivAt f (1 / (1 + t)) t := fun t ht ↦ by
    have ht_pos : 0 < 1 + t := by linarith [(abs_le.mp ht).1]
    simpa [f, one_div] using ((hasDerivAt_id t).const_add 1).log ht_pos.ne'
  have hP_deriv : ∀ t : ℝ, HasDerivAt P
      (∑ m ∈ Finset.Icc 1 K, (-t) ^ (m - 1)) t := fun t ↦ by
    have hterm : ∀ m ∈ Finset.Icc 1 K,
        HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) ^ (m - 1) / (m : ℝ) * s ^ m) ((-t) ^ (m - 1)) t := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hderiv := (hasDerivAt_pow m t).const_mul ((-1 : ℝ) ^ (m - 1) / (m : ℝ))
      refine hderiv.congr_deriv ?_
      rw [neg_eq_neg_one_mul t, mul_pow]
      have h1 : ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * ((m : ℝ) * t ^ (m - 1)) =
          ((-1 : ℝ) ^ (m - 1)) * t ^ (m - 1) := by
        field_simp [hm_ne]
      exact h1
    simpa [P] using HasDerivAt.fun_sum hterm
  have hrem_deriv : ∀ t : ℝ, |t| ≤ 1 / 2 →
      HasDerivAt (fun s ↦ f s - P s) ((-t) ^ K / (1 + t)) t := fun t ht ↦ by
    have ht_pos : 0 < 1 + t := by linarith [(abs_le.mp ht).1]
    have hgeom : 1 / (1 + t) - ∑ m ∈ Finset.Icc 1 K, (-t) ^ (m - 1) = (-t) ^ K / (1 + t) := by
      have hshift : ∑ m ∈ Finset.Icc 1 K, (-t) ^ (m - 1) = ∑ i ∈ Finset.range K, (-t) ^ i := by
        refine Finset.sum_bij (fun m _ ↦ m - 1)
          (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
          (fun m₁ hm₁ m₂ hm₂ h ↦ by
            have := Finset.mem_Icc.mp hm₁; have := Finset.mem_Icc.mp hm₂; omega)
          (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hi⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hshift]
      have hgm : (∑ i ∈ Finset.range K, (-t) ^ i) * ((-t) - 1) = (-t) ^ K - 1 :=
        geom_sum_mul (-t) K
      have h1t : 1 + t ≠ 0 := ht_pos.ne'
      have hmul : (1 / (1 + t) - ∑ i ∈ Finset.range K, (-t) ^ i) * (1 + t) = (-t) ^ K := by
        have hgm' : (∑ i ∈ Finset.range K, (-t) ^ i) * (1 + t) = 1 - (-t) ^ K := by
          linear_combination -hgm
        rw [sub_mul, one_div_mul_cancel h1t, hgm']; ring
      exact eq_div_of_mul_eq h1t hmul
    exact ((hf_diff t ht).sub (hP_deriv t)).congr_deriv hgeom
  let s_int : Set ℝ := Set.Icc (-|u|) |u|
  have h_closed : ∀ t ∈ s_int, |t| ≤ 1 / 2 := fun t ht ↦ (abs_le.mpr ht).trans hu
  have h0_mem : (0 : ℝ) ∈ s_int := ⟨neg_nonpos.mpr (abs_nonneg u), abs_nonneg u⟩
  have hu_mem : u ∈ s_int := abs_le.mp le_rfl
  have hbd : ∀ t ∈ s_int, ‖(-t) ^ K / (1 + t)‖ ≤ 2 * |u| ^ K := fun t ht ↦ by
    have ht_abs : |t| ≤ |u| := abs_le.mpr ht
    have ht_half : |t| ≤ 1 / 2 := ht_abs.trans hu
    have ht_pos : 1 / 2 ≤ 1 + t := by linarith [(abs_le.mp ht_half).1]
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos (by linarith : 0 < 1 + t),
      div_le_iff₀ (by linarith)]
    have hpow : |t| ^ K ≤ |u| ^ K := pow_le_pow_left₀ (abs_nonneg t) ht_abs K
    nlinarith [pow_nonneg (abs_nonneg u) K]
  have hmvt := (convex_Icc (-|u|) |u|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hrem_deriv t (h_closed t ht)).hasDerivWithinAt) hbd h0_mem hu_mem
  have hval0 : f 0 - P 0 = 0 := by
    dsimp only [f, P]; simp only [add_zero, Real.log_one, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    simp [zero_pow hm0]
  rw [hval0, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at hmvt
  exact hmvt.trans_eq (by ring)

private lemma coeff_poly_comp_sub_sum_eq_zero (b : ℕ → ℝ) (K j : ℕ) (hj : j ≤ K) :
    ((∑ m ∈ Finset.Icc 1 K, Polynomial.C ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) *
      (∑ r ∈ Finset.Icc 1 K, Polynomial.C (b r) * Polynomial.X ^ r) ^ m).coeff j) =
    ((∑ m ∈ Finset.Icc 1 j, Polynomial.C ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) *
      (∑ r ∈ Finset.Icc 1 j, Polynomial.C (b r) * Polynomial.X ^ r) ^ m).coeff j) := by
  let U_K : Polynomial ℝ := ∑ r ∈ Finset.Icc 1 K, Polynomial.C (b r) * Polynomial.X ^ r
  let U_j : Polynomial ℝ := ∑ r ∈ Finset.Icc 1 j, Polynomial.C (b r) * Polynomial.X ^ r
  have hU_mod : Polynomial.X ^ (j + 1) ∣ U_K - U_j := by
    rw [Polynomial.X_pow_dvd_iff]; intro d hd
    have hIcc : Finset.Icc 1 K = Finset.Icc 1 j ∪ Finset.Icc (j + 1) K := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 j) (Finset.Icc (j + 1) K) := by
      rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hsub : U_K - U_j = ∑ r ∈ Finset.Icc (j + 1) K, Polynomial.C (b r) * Polynomial.X ^ r := by
      dsimp only [U_K, U_j]; rw [hIcc, Finset.sum_union hdisj, add_sub_cancel_left]
    rw [hsub, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_gt : d < r := by have := (Finset.mem_Icc.mp hr).1; omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hr_gt.ne, mul_zero]
  have hpow_mod : ∀ m : ℕ, Polynomial.X ^ (j + 1) ∣ U_K ^ m - U_j ^ m := fun m ↦
    dvd_trans hU_mod (sub_dvd_pow_sub_pow U_K U_j m)
  have hIcc_m : Finset.Icc 1 K = Finset.Icc 1 j ∪ Finset.Icc (j + 1) K := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_m : Disjoint (Finset.Icc 1 j) (Finset.Icc (j + 1) K) := by
    rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  change (∑ m ∈ Finset.Icc 1 K, Polynomial.C ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * U_K ^ m).coeff j =
    (∑ m ∈ Finset.Icc 1 j, Polynomial.C ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * U_j ^ m).coeff j
  rw [hIcc_m, Finset.sum_union hdisj_m, Polynomial.coeff_add]
  have htail0 : (∑ m ∈ Finset.Icc (j + 1) K,
      Polynomial.C ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * U_K ^ m).coeff j = 0 := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_gt : j + 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hX_U_K : Polynomial.X ^ (j + 1) ∣ U_K ^ m := by
      have hX : Polynomial.X ∣ U_K := by
        dsimp only [U_K]; refine Finset.dvd_sum fun r hr ↦ ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        exact dvd_mul_of_dvd_right (dvd_pow_self Polynomial.X (by omega)) _
      exact dvd_trans (pow_dvd_pow Polynomial.X hm_gt) (pow_dvd_pow_of_dvd hX m)
    rcases hX_U_K with ⟨q, hq⟩
    rw [hq, ← mul_assoc, mul_comm (Polynomial.C _), mul_assoc, Polynomial.coeff_X_pow_mul']
    simp
  rw [htail0, add_zero]
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  congr 1
  rcases hpow_mod m with ⟨q, hq⟩
  have hsub : U_K ^ m = U_j ^ m + Polynomial.X ^ (j + 1) * q := by linear_combination hq
  rw [hsub, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
  simp

private lemma polynomial_eval_log_composition_identity (κ : ℕ → ℝ) (α : ℝ) (K : ℕ) (n : ℕ)
    (hn : 1 ≤ n) :
    let U : ℝ := ∑ r ∈ Finset.Icc 1 K,
      cumulantBulkExpansionCoeff κ α r * (n : ℝ) ^ (-(r : ℤ))
    let P_K : Polynomial ℝ := ∑ m ∈ Finset.Icc 1 K, Polynomial.C ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) *
      (∑ r ∈ Finset.Icc 1 K, Polynomial.C (cumulantBulkExpansionCoeff κ α r) * Polynomial.X ^ r) ^ m
    |∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (m - 1) / (m : ℝ) * U ^ m -
        ∑ j ∈ Finset.Icc 1 K, cumulantLogExpansionCoeff κ α j * (n : ℝ) ^ (-(j : ℤ))| ≤
      (∑ d ∈ Finset.Icc (K + 1) (K * K), |P_K.coeff d|) * (n : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) := by
  intro U P_K
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hU_eval : U = Polynomial.eval ((n : ℝ)⁻¹)
      (∑ r ∈ Finset.Icc 1 K,
        Polynomial.C (cumulantBulkExpansionCoeff κ α r) * Polynomial.X ^ r) := by
    dsimp only [U]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, zpow_neg, zpow_natCast, inv_pow]
  have hLHS_eval : (∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (m - 1) / (m : ℝ) * U ^ m) =
      Polynomial.eval ((n : ℝ)⁻¹) P_K := by
    rw [hU_eval]; dsimp only [P_K]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow]
  have hdeg_P_K : P_K.natDegree ≤ K * K := by
    dsimp only [P_K]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
    have hmK : m ≤ K := (Finset.mem_Icc.mp hm).2
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_pow_le).trans ?_
    have hdeg_U : (∑ r ∈ Finset.Icc 1 K,
        Polynomial.C (cumulantBulkExpansionCoeff κ α r) * Polynomial.X ^ r).natDegree ≤ K :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_Icc.mp hr).2
    exact (Nat.mul_le_mul_left m hdeg_U).trans (Nat.mul_le_mul_right K hmK)
  have hP0 : P_K.coeff 0 = 0 := by
    dsimp only [P_K]; rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hX : Polynomial.X ∣ ∑ r ∈ Finset.Icc 1 K,
        Polynomial.C (cumulantBulkExpansionCoeff κ α r) * Polynomial.X ^ r :=
      Finset.dvd_sum fun r hr ↦ dvd_mul_of_dvd_right
        (dvd_pow_self Polynomial.X (by have := (Finset.mem_Icc.mp hr).1; omega)) _
    have hX_dvd : Polynomial.X ∣ (∑ r ∈ Finset.Icc 1 K,
        Polynomial.C (cumulantBulkExpansionCoeff κ α r) * Polynomial.X ^ r) ^ m :=
      dvd_trans hX (dvd_pow_self _ (by omega))
    rcases hX_dvd with ⟨q', hq'⟩
    rw [hq', ← mul_assoc, mul_comm (Polynomial.C _), mul_assoc, Polynomial.coeff_X_mul_zero]
  have hsplit_eval : Polynomial.eval ((n : ℝ)⁻¹) P_K =
      (∑ j ∈ Finset.Icc 1 K, P_K.coeff j * (n : ℝ) ^ (-(j : ℤ))) +
      (∑ d ∈ Finset.Icc (K + 1) (K * K), P_K.coeff d * (n : ℝ) ^ (-(d : ℤ))) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_P_K)]
    have hrange : Finset.range (K * K + 1) =
        insert 0 (Finset.Icc 1 K ∪ Finset.Icc (K + 1) (K * K)) := by
      ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
      by_cases hK : K = 0
      · subst hK; simp
      · have hKK : K ≤ K * K := Nat.le_mul_self K
        omega
    have h0_not : 0 ∉ Finset.Icc 1 K ∪ Finset.Icc (K + 1) (K * K) := by
      simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) (K * K)) := by
      rw [Finset.disjoint_left]; intro d h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hrange, Finset.sum_insert h0_not, hP0, zero_mul, zero_add, Finset.sum_union hdisj]
    congr 1 <;> refine Finset.sum_congr rfl fun d _ ↦ by
      rw [zpow_neg, zpow_natCast, inv_pow]
  have hcoeff_match : (∑ j ∈ Finset.Icc 1 K, P_K.coeff j * (n : ℝ) ^ (-(j : ℤ))) =
      ∑ j ∈ Finset.Icc 1 K, cumulantLogExpansionCoeff κ α j * (n : ℝ) ^ (-(j : ℤ)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    congr 1
    rw [cumulantLogExpansionCoeff_def]
    exact coeff_poly_comp_sub_sum_eq_zero (cumulantBulkExpansionCoeff κ α) K j
      (Finset.mem_Icc.mp hj).2
  rw [hLHS_eval, hsplit_eval, hcoeff_match, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  rw [abs_mul, abs_of_pos (zpow_pos hn_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [zpow_neg, zpow_neg]
  exact inv_anti₀ (zpow_pos hn_pos _) (by
    exact_mod_cast pow_le_pow_right₀ hn1_r (Finset.mem_Icc.mp hd).1)

private lemma pow_sub_pow_eq_mul_sum (x y : ℝ) (m : ℕ) :
    x ^ m - y ^ m = (x - y) * ∑ i ∈ Finset.range m, x ^ i * y ^ (m - 1 - i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · simp
    · have hsum : ∑ i ∈ Finset.range (m + 1 + 1), x ^ i * y ^ (m + 1 + 1 - 1 - i) =
          (∑ i ∈ Finset.range (m + 1), x ^ i * y ^ (m + 1 - 1 - i)) * y + x ^ (m + 1) := by
        rw [Finset.sum_range_succ, show m + 1 + 1 - 1 - (m + 1) = 0 by omega, pow_zero, mul_one,
          Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show m + 1 + 1 - 1 - i = (m + 1 - 1 - i) + 1 by omega, pow_succ]
        ring
      rw [hsum, mul_add, ← mul_assoc, ← ih]
      ring

/-- Nonnegativity `(α - 1)⁻¹ log A_{n,α} + log Q_n ≥ 0` via Hölder's inequality for `1 < α`. -/
theorem log_renyiSumA_add_log_quantizedGaussianMassSum_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α a h : ℝ} (hα : 1 < α) (hh : 0 < h)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ}
    (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h) {n : ℕ} (hn : 1 ≤ n)
    (hs_n : Summable fun k : ℤ ↦
      (sumMass P X a h n k) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1)) :
    0 ≤ (α - 1)⁻¹ * Real.log (renyiSumA P X a h n α) +
      Real.log (quantizedGaussianMassSum a h n) := by
  have : IsProbabilityMeasure (normalizedSumLaw P X n) :=
    isProbabilityMeasure_normalizedSumLaw hX n
  have hlat_n := isLatticeLaw_normalizedSumLaw hX h_law hlat hn
  have hQ_pos : 0 < quantizedGaussianMassSum a h n := quantizedGaussianMassSum_pos hh hn
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
  let β' : ℝ := α / (α - 1)
  have hβ'_pos : 0 < β' := div_pos hα_pos hα1_pos
  have hpq : Real.HolderConjugate α β' := by
    refine Real.holderConjugate_iff.mpr ⟨hα, ?_⟩
    dsimp only [β']; field_simp [hα_pos.ne', hα1_pos.ne']; ring
  let u : ℤ → ℝ := fun k ↦ sumMass P X a h n k / (quantizedGaussianWeight a h n k) ^ (1 / β')
  let v : ℤ → ℝ := fun k ↦ (quantizedGaussianWeight a h n k) ^ (1 / β')
  have hu_pow : ∀ k : ℤ, (u k) ^ α =
      (sumMass P X a h n k) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1) := fun k ↦ by
    have hqk := quantizedGaussianWeight_pos (a := a) hh hn k
    have hpm : 0 ≤ sumMass P X a h n k := measureReal_nonneg
    have hdiv_rpow := Real.div_rpow hpm (Real.rpow_nonneg hqk.le (1 / β')) α
    dsimp only [u]
    rw [hdiv_rpow, ← Real.rpow_mul hqk.le]
    congr 2; dsimp only [β']; field_simp [hα_pos.ne', hα1_pos.ne']
  have hv_pow : ∀ k : ℤ, (v k) ^ β' = quantizedGaussianWeight a h n k := fun k ↦ by
    have hqk := quantizedGaussianWeight_pos (a := a) hh hn k
    dsimp only [v]
    rw [← Real.rpow_mul hqk.le, one_div_mul_cancel hβ'_pos.ne', Real.rpow_one]
  have huv_eq : ∀ k : ℤ, u k * v k = sumMass P X a h n k := fun k ↦
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn k) _).ne'
  have hp_one : ∑' k : ℤ, sumMass P X a h n k = 1 := by
    simpa only [sumMass_def, latticePoint_eq_add] using hlat_n.tsum_measureReal_singleton_eq_one
  have hhold := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg (f := u) (g := v) hpq
    (fun k ↦ div_nonneg measureReal_nonneg
      (Real.rpow_nonneg (quantizedGaussianWeight_pos hh hn k).le _))
    (fun k ↦ Real.rpow_nonneg (quantizedGaussianWeight_pos hh hn k).le _)
    (hs_n.congr fun k ↦ (hu_pow k).symm)
    ((summable_quantizedGaussianWeight (a := a) hh hn).congr fun k ↦ (hv_pow k).symm)
  have huv_sum : ∑' k : ℤ, u k * v k = 1 := by
    rw [tsum_congr huv_eq, hp_one]
  have hu_sum : ∑' k : ℤ, (u k) ^ α = renyiSumA P X a h n α := by
    rw [tsum_congr hu_pow, ← renyiSumA_def]
  have hv_sum : ∑' k : ℤ, (v k) ^ β' = quantizedGaussianMassSum a h n := by
    rw [tsum_congr hv_pow, ← quantizedGaussianMassSum_def]
  rw [huv_sum, hu_sum, hv_sum] at hhold
  have hA_nn : 0 ≤ renyiSumA P X a h n α := by
    rw [renyiSumA_def]
    exact tsum_nonneg fun k ↦ div_nonneg (Real.rpow_nonneg measureReal_nonneg _)
      (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn k) _).le
  have hpow := Real.rpow_le_rpow zero_le_one hhold hα_pos.le
  rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hQ_pos.le _),
    ← Real.rpow_mul hA_nn, one_div_mul_cancel hα_pos.ne', Real.rpow_one,
    ← Real.rpow_mul hQ_pos.le, show (1 / β') * α = α - 1 by
      dsimp only [β']; field_simp [hα_pos.ne', hα1_pos.ne']] at hpow
  have hA_pos : 0 < renyiSumA P X a h n α :=
    pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hpow) (Real.rpow_nonneg hQ_pos.le _)
  have hlog_nn : 0 ≤ Real.log (renyiSumA P X a h n α * quantizedGaussianMassSum a h n ^ (α - 1)) :=
    Real.log_nonneg hpow
  rw [Real.log_mul hA_pos.ne' (Real.rpow_pos_of_pos hQ_pos _).ne', Real.log_rpow hQ_pos] at hlog_nn
  refine (mul_nonneg (inv_nonneg.mpr hα1_pos.le) hlog_nn).trans_eq ?_
  field_simp [hα1_pos.ne']

/-- **Asymptotic expansion of `D_α(S_n ‖ Z_n)` (`thm:main`)**: under the sufficiency conditions,
for every integer `s ≥ 3`,
`(D_α(S_n ‖ Z_n)).toReal = (α - 1)⁻¹ * ∑_{j=1}^{⌊(s-2)/2⌋} c_j n^(-j) + o(n ^ (-(s - 2) / 2))`,
where `c_j = renyiLogExpansionCoeff μ α j` are polynomials in the cumulants of `μ`. -/
theorem renyiDiv_asymptotic_expansion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hmax : IsMaximalLatticeSpan μ a h)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤)
    (h_subG : ∀ t : ℝ, t ≠ 0 → mgf id μ t < Real.exp (β * t ^ 2 / 2))
    {s : ℕ} (hs : 3 ≤ s) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
      |(renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
          (quantizedGaussianMeasure a h n)).toReal -
        (α - 1)⁻¹ * ∑ j ∈ Finset.Icc 1 ((s - 2) / 2),
          renyiLogExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ))|) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hlat : IsLatticeLaw μ a h := hmax.isLatticeLaw
  have hh : 0 < h := hlat.pos_span
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
  let K : ℕ := (s - 2) / 2
  let U : ℕ → ℝ := fun n ↦
    ∑ r ∈ Finset.Icc 1 K, bulkExpansionCoeff μ α r * (n : ℝ) ^ (-(r : ℤ))
  have hU_lim : Tendsto U atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _ ∈ Finset.Icc 1 K, 0 by rw [Finset.sum_const_zero]]
    refine tendsto_finsetSum _ fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    simpa only [mul_zero] using (((tendsto_rpow_neg_atTop hr_pos).comp
      tendsto_natCast_atTop_atTop).const_mul (bulkExpansionCoeff μ α r)).congr
        (fun n ↦ by
          dsimp only [Function.comp_apply]
          rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast])
  have hA_exp := renyiSumA_asymptotic_expansion hα hβ hn₀ h_indep hX h_law hmax
    hmean hvar h_div h_subG hs
  have hA_lim := tendsto_renyiSumA_one hα hβ hn₀ h_indep hX h_law hmax hmean hvar h_div h_subG
  have hA_sub1 : Tendsto (fun n : ℕ ↦ renyiSumA P X a h n α - 1) atTop (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.mpr hA_lim
  let P_K : Polynomial ℝ := ∑ m ∈ Finset.Icc 1 K, Polynomial.C ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) *
    (∑ r ∈ Finset.Icc 1 K, Polynomial.C (cumulantBulkExpansionCoeff (measureMomentCumulant μ) α r) *
      Polynomial.X ^ r) ^ m
  let C_poly : ℝ := ∑ d ∈ Finset.Icc (K + 1) (K * K), |P_K.coeff d|
  have hexp_K_neg : ((s : ℝ) - 2) / 2 - ((K + 1 : ℕ) : ℝ) < 0 := by
    have hK2 : s - 2 < 2 * (K + 1) := by dsimp only [K]; omega
    have hcast : ((s - 2 : ℕ) : ℝ) < 2 * ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hK2
    rw [Nat.cast_sub (by omega : 2 ≤ s)] at hcast
    push_cast at hcast ⊢; linarith
  have hpoly_lim : Tendsto (fun n : ℕ ↦
      C_poly * (n : ℝ) ^ (((s : ℝ) - 2) / 2 - ((K + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have h0 := ((tendsto_rpow_neg_atTop (neg_pos.mpr hexp_K_neg)).comp
      tendsto_natCast_atTop_atTop).const_mul C_poly
    simpa [Function.comp_apply, neg_sub] using h0
  have hU_pow_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (((s : ℝ) - 2) / 2) * |(U n) ^ (K + 1)|) atTop (𝓝 0) := by
    let B_U : ℝ := ∑ r ∈ Finset.Icc 1 K, |bulkExpansionCoeff μ α r|
    have hB_U_nn : 0 ≤ B_U := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hmaj : Tendsto (fun n : ℕ ↦
        B_U ^ (K + 1) * (n : ℝ) ^ (((s : ℝ) - 2) / 2 - ((K + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h0 := ((tendsto_rpow_neg_atTop (neg_pos.mpr hexp_K_neg)).comp
        tendsto_natCast_atTop_atTop).const_mul (B_U ^ (K + 1))
      simpa [Function.comp_apply, neg_sub] using h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hU_bd : |U n| ≤ B_U * (n : ℝ)⁻¹ := by
      dsimp only [U, B_U]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [abs_mul, abs_of_pos (zpow_pos hn_pos _), zpow_neg, zpow_natCast]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ hn_pos ?_) (abs_nonneg _)
      exact le_self_pow₀ hn1_r (by have := (Finset.mem_Icc.mp hr).1; omega)
    rw [abs_pow]
    calc (n : ℝ) ^ (((s : ℝ) - 2) / 2) * |U n| ^ (K + 1)
        ≤ (n : ℝ) ^ (((s : ℝ) - 2) / 2) * (B_U * (n : ℝ)⁻¹) ^ (K + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hU_bd _) (by positivity)
      _ = B_U ^ (K + 1) * ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * (n : ℝ) ^ (-((K + 1 : ℕ) : ℝ))) := by
          rw [mul_pow, inv_pow, ← Real.rpow_natCast (n : ℝ) (K + 1),
            ← Real.rpow_neg hn_pos.le]; ring
      _ = B_U ^ (K + 1) * (n : ℝ) ^ (((s : ℝ) - 2) / 2 - ((K + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; ring_nf
  let L_m : ℝ → ℝ := fun t ↦ ∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (m - 1) / (m : ℝ) * t ^ m
  let M_L : ℝ := ∑ m ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ (m - 1)
  have hQ_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (((s : ℝ) - 2) / 2) * |Real.log (quantizedGaussianMassSum a h n)|) atTop (𝓝 0) := by
    let r : ℝ := Real.exp (-2 * Real.pi ^ 2 / h ^ 2)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by
      rw [show -2 * Real.pi ^ 2 / h ^ 2 = -(2 * Real.pi ^ 2 / h ^ 2) by ring]
      exact neg_lt_zero.mpr (by positivity))
    have hpow_r :
        Tendsto (fun n : ℕ ↦ 8 * ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * r ^ n)) atTop (𝓝 0) := by
      have h0 := tendsto_pow_const_mul_const_pow_of_lt_one (Nat.ceil (((s : ℝ) - 2) / 2))
        hr_pos.le hr_lt1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using h0.const_mul 8) (Eventually.of_forall fun _ ↦ by positivity) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [← Real.rpow_natCast (n : ℝ)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hn1_r (Nat.le_ceil _)) (pow_nonneg hr_pos.le n))
        (by positivity)
    have hQ1 := tendsto_quantizedGaussianMassSum_one a hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_r
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_sub_nhds_zero_iff.mpr hQ1).eventually (Metric.ball_mem_nhds 0
        (by norm_num : (0 : ℝ) < 1 / 2)),
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hQ_ball hrn_lt
    have hQ_sub : |quantizedGaussianMassSum a h n - 1| ≤ 1 / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hQ_ball.le
    have hlog_bd := abs_log_one_add_sub_sum_le 0 hQ_sub
    simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty, sub_zero,
      zero_add, pow_one, add_sub_cancel] at hlog_bd
    have hQ_abs := abs_quantizedGaussianMassSum_sub_one_le a hh hn
    have hrn : Real.exp (-2 * Real.pi ^ 2 * n / h ^ 2) = r ^ n := by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hrn] at hQ_abs
    have hQ_le8 : |Real.log (quantizedGaussianMassSum a h n)| ≤ 8 * r ^ n := by
      refine hlog_bd.trans ((mul_le_mul_of_nonneg_left hQ_abs zero_le_two).trans ?_)
      have hdiv_le : 2 * (2 * r ^ n / (1 - r ^ n)) ≤ 8 * r ^ n := by
        rw [show 2 * (2 * r ^ n / (1 - r ^ n)) = 4 * r ^ n / (1 - r ^ n) by ring]
        refine div_le_of_le_mul₀ (sub_pos.mpr (hrn_lt.trans (by norm_num))).le
          (by positivity) ?_
        have h12 : 1 / 2 ≤ 1 - r ^ n := by linarith
        nlinarith [pow_nonneg hr_pos.le n]
      exact hdiv_le
    calc (n : ℝ) ^ (((s : ℝ) - 2) / 2) * |Real.log (quantizedGaussianMassSum a h n)|
        ≤ (n : ℝ) ^ (((s : ℝ) - 2) / 2) * (8 * r ^ n) :=
          mul_le_mul_of_nonneg_left hQ_le8 (by positivity)
      _ = 8 * ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * r ^ n) := by ring
  have hA_sub_U_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (((s : ℝ) - 2) / 2) * |renyiSumA P X a h n α - (1 + U n)|) atTop (𝓝 0) := by
    refine hA_exp.congr fun n ↦ ?_
    dsimp only [U, K]
  have hA_pow_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (((s : ℝ) - 2) / 2) * |renyiSumA P X a h n α - 1| ^ (K + 1)) atTop (𝓝 0) := by
    have hA_sub_U0 : Tendsto (fun n : ℕ ↦ renyiSumA P X a h n α - (1 + U n)) atTop (𝓝 0) := by
      simpa using hA_lim.sub ((tendsto_const_nhds (x := (1 : ℝ))).add hU_lim)
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
        |renyiSumA P X a h n α - (1 + U n)| ^ (K + 1)) atTop (𝓝 0) := by
      have hterm : Tendsto (fun n : ℕ ↦
          ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * |renyiSumA P X a h n α - (1 + U n)|) *
            |renyiSumA P X a h n α - (1 + U n)| ^ K) atTop (𝓝 0) := by
        simpa using hA_sub_U_lim.mul ((hA_sub_U0.abs).pow K)
      refine hterm.congr fun n ↦ ?_
      rw [pow_succ]; ring
    have hmaj : Tendsto (fun n : ℕ ↦
        (2 : ℝ) ^ (K + 1) * ((n : ℝ) ^ (((s : ℝ) - 2) / 2) *
          |renyiSumA P X a h n α - (1 + U n)| ^ (K + 1) +
          (n : ℝ) ^ (((s : ℝ) - 2) / 2) * |(U n) ^ (K + 1)|)) atTop (𝓝 0) := by
      simpa using (h1.add hU_pow_lim).const_mul ((2 : ℝ) ^ (K + 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun n ↦ ?_)
    have htri : |renyiSumA P X a h n α - 1| ≤
        |renyiSumA P X a h n α - (1 + U n)| + |U n| := by
      simpa [sub_eq_add_neg, add_assoc] using
        abs_add_le (renyiSumA P X a h n α - (1 + U n)) (U n)
    have hmax : |renyiSumA P X a h n α - 1| ≤
        2 * max |renyiSumA P X a h n α - (1 + U n)| |U n| := by
      linarith [le_max_left |renyiSumA P X a h n α - (1 + U n)| |U n|,
        le_max_right |renyiSumA P X a h n α - (1 + U n)| |U n|]
    have hpow : |renyiSumA P X a h n α - 1| ^ (K + 1) ≤
        (2 : ℝ) ^ (K + 1) *
          (|renyiSumA P X a h n α - (1 + U n)| ^ (K + 1) + |U n| ^ (K + 1)) := by
      calc |renyiSumA P X a h n α - 1| ^ (K + 1)
          ≤ (2 * max |renyiSumA P X a h n α - (1 + U n)| |U n|) ^ (K + 1) :=
            pow_le_pow_left₀ (abs_nonneg _) hmax _
        _ = (2 : ℝ) ^ (K + 1) *
              (max |renyiSumA P X a h n α - (1 + U n)| |U n|) ^ (K + 1) := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ (K + 1) *
              (|renyiSumA P X a h n α - (1 + U n)| ^ (K + 1) + |U n| ^ (K + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total |renyiSumA P X a h n α - (1 + U n)| |U n| with hle | hle
            · rw [max_eq_right hle]
              linarith [pow_nonneg (abs_nonneg (renyiSumA P X a h n α - (1 + U n))) (K + 1)]
            · rw [max_eq_left hle]; linarith [pow_nonneg (abs_nonneg (U n)) (K + 1)]
    rw [abs_pow]
    calc (n : ℝ) ^ (((s : ℝ) - 2) / 2) * |renyiSumA P X a h n α - 1| ^ (K + 1)
        ≤ (n : ℝ) ^ (((s : ℝ) - 2) / 2) * ((2 : ℝ) ^ (K + 1) *
            (|renyiSumA P X a h n α - (1 + U n)| ^ (K + 1) + |U n| ^ (K + 1))) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = (2 : ℝ) ^ (K + 1) * ((n : ℝ) ^ (((s : ℝ) - 2) / 2) *
            |renyiSumA P X a h n α - (1 + U n)| ^ (K + 1) +
            (n : ℝ) ^ (((s : ℝ) - 2) / 2) * |U n| ^ (K + 1)) := by ring
  have hmain_lim : Tendsto (fun n : ℕ ↦
      (α - 1)⁻¹ * (2 * ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * |(U n) ^ (K + 1)|) +
        M_L * ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * |renyiSumA P X a h n α - (1 + U n)|) +
        2 * ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * |renyiSumA P X a h n α - 1| ^ (K + 1)) +
        C_poly * (n : ℝ) ^ (((s : ℝ) - 2) / 2 - ((K + 1 : ℕ) : ℝ))) +
      (n : ℝ) ^ (((s : ℝ) - 2) / 2) * |Real.log (quantizedGaussianMassSum a h n)|) atTop
      (𝓝 0) := by
    have h0 := ((((hU_pow_lim.const_mul 2).add (hA_sub_U_lim.const_mul M_L)).add
      (hA_pow_lim.const_mul 2)).add hpoly_lim).const_mul (α - 1)⁻¹ |>.add hQ_lim
    simpa only [mul_zero, add_zero] using h0
  have hev_sum := eventually_summable_and_renyiDiv_lt_top_of_subGaussian
    hα hβ hn₀ h_indep hX h_law hlat h_div h_subG
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmain_lim
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1, hev_sum,
    hA_sub1.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)),
    hU_lim.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with
      n hn ⟨hs_n, _⟩ hA_ball hU_ball
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha_bd : |renyiSumA P X a h n α - 1| ≤ 1 / 2 := by
    simpa [Metric.mem_ball, Real.dist_eq] using hA_ball.le
  have hu_bd : |U n| ≤ 1 / 2 := by
    simpa [Metric.mem_ball, Real.dist_eq] using hU_ball.le
  have hdiv_eq := renyiDiv_normalizedSumLaw_eq hX h_law hlat hn hα hs_n
  have hdiv_toReal :
      (renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
          (quantizedGaussianMeasure a h n)).toReal =
        (α - 1)⁻¹ * Real.log (renyiSumA P X a h n α) +
          Real.log (quantizedGaussianMassSum a h n) := by
    rw [hdiv_eq, ENNReal.toReal_ofReal
      (log_renyiSumA_add_log_quantizedGaussianMassSum_nonneg hα hh hX h_law hlat hn hs_n)]
  have hL_diff : |L_m (renyiSumA P X a h n α - 1) - L_m (U n)| ≤
      M_L * |renyiSumA P X a h n α - (1 + U n)| := by
    dsimp only [L_m, M_L]
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hpow_diff : |(renyiSumA P X a h n α - 1) ^ m - (U n) ^ m| ≤
        (m : ℝ) * (1 / 2 : ℝ) ^ (m - 1) * |renyiSumA P X a h n α - (1 + U n)| := by
      have hsub_eq : (renyiSumA P X a h n α - 1) - U n = renyiSumA P X a h n α - (1 + U n) := by
        ring
      have htel : (renyiSumA P X a h n α - 1) ^ m - (U n) ^ m =
          ((renyiSumA P X a h n α - 1) - U n) *
            ∑ i ∈ Finset.range m, (renyiSumA P X a h n α - 1) ^ i * (U n) ^ (m - 1 - i) :=
        pow_sub_pow_eq_mul_sum _ _ m
      rw [htel, abs_mul, hsub_eq, mul_comm |renyiSumA P X a h n α - (1 + U n)|]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ Finset.range m, |(renyiSumA P X a h n α - 1) ^ i * (U n) ^ (m - 1 - i)|
          ≤ ∑ _ ∈ Finset.range m, (1 / 2 : ℝ) ^ (m - 1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have him : i < m := Finset.mem_range.mp hi
            rw [abs_mul, abs_pow, abs_pow]
            calc |renyiSumA P X a h n α - 1| ^ i * |U n| ^ (m - 1 - i)
                ≤ (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (m - 1 - i) :=
                  mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha_bd i)
                    (pow_le_pow_left₀ (abs_nonneg _) hu_bd _) (by positivity) (by positivity)
              _ = (1 / 2 : ℝ) ^ (m - 1) := by
                  rw [← pow_add, show i + (m - 1 - i) = m - 1 by omega]
        _ = (m : ℝ) * (1 / 2 : ℝ) ^ (m - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← mul_sub, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos hm_pos, one_div, inv_mul_eq_div]
    calc |(renyiSumA P X a h n α - 1) ^ m - (U n) ^ m| / (m : ℝ)
        ≤ ((m : ℝ) * (1 / 2 : ℝ) ^ (m - 1) * |renyiSumA P X a h n α - (1 + U n)|) / (m : ℝ) :=
          div_le_div_of_nonneg_right hpow_diff hm_pos.le
      _ = (1 / 2 : ℝ) ^ (m - 1) * |renyiSumA P X a h n α - (1 + U n)| := by
          field_simp [hm_pos.ne']
  have hlogA_bd := abs_log_one_add_sub_sum_le K ha_bd
  have hlogU_bd := abs_log_one_add_sub_sum_le K hu_bd
  have hpoly_bd := polynomial_eval_log_composition_identity (measureMomentCumulant μ) α K n hn
  have hA_one_add : 1 + (renyiSumA P X a h n α - 1) = renyiSumA P X a h n α := by ring
  rw [hA_one_add] at hlogA_bd
  have hU_eq : (∑ r ∈ Finset.Icc 1 K,
      cumulantBulkExpansionCoeff (measureMomentCumulant μ) α r * (n : ℝ) ^ (-(r : ℤ))) = U n := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [bulkExpansionCoeff_eq_cumulantBulkExpansionCoeff]
  rw [hU_eq] at hpoly_bd
  have hC_eq : C_poly * (n : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) =
      (∑ d ∈ Finset.Icc (K + 1) (K * K), |P_K.coeff d|) * (n : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) := rfl
  have hC_sub_eq : (∑ j ∈ Finset.Icc 1 K, renyiLogExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ))) =
      ∑ j ∈ Finset.Icc 1 K,
        cumulantLogExpansionCoeff (measureMomentCumulant μ) α j * (n : ℝ) ^ (-(j : ℤ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [renyiLogExpansionCoeff_def]
  have hlogA_err : |Real.log (renyiSumA P X a h n α) -
      ∑ j ∈ Finset.Icc 1 K, renyiLogExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ))| ≤
      2 * |(U n) ^ (K + 1)| + M_L * |renyiSumA P X a h n α - (1 + U n)| +
        2 * |renyiSumA P X a h n α - 1| ^ (K + 1) +
        C_poly * (n : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) := by
    let S_c : ℝ := ∑ j ∈ Finset.Icc 1 K, renyiLogExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ))
    calc |Real.log (renyiSumA P X a h n α) - S_c|
        = |(Real.log (renyiSumA P X a h n α) - L_m (renyiSumA P X a h n α - 1)) +
            (L_m (renyiSumA P X a h n α - 1) - L_m (U n)) + (L_m (U n) - S_c)| := by
          congr 1; ring
      _ ≤ |Real.log (renyiSumA P X a h n α) - L_m (renyiSumA P X a h n α - 1)| +
            |L_m (renyiSumA P X a h n α - 1) - L_m (U n)| + |L_m (U n) - S_c| :=
          (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ 2 * |renyiSumA P X a h n α - 1| ^ (K + 1) +
            M_L * |renyiSumA P X a h n α - (1 + U n)| +
            C_poly * (n : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) := by
          refine add_le_add (add_le_add hlogA_bd hL_diff) ?_
          dsimp only [L_m, S_c, C_poly]
          rw [hC_sub_eq]
          exact hpoly_bd
      _ ≤ 2 * |(U n) ^ (K + 1)| + M_L * |renyiSumA P X a h n α - (1 + U n)| +
            2 * |renyiSumA P X a h n α - 1| ^ (K + 1) +
            C_poly * (n : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) := by
          linarith [abs_nonneg ((U n) ^ (K + 1))]
  have hdiv_err :
      |(renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
          (quantizedGaussianMeasure a h n)).toReal -
        (α - 1)⁻¹ * ∑ j ∈ Finset.Icc 1 K, renyiLogExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ))| ≤
      (α - 1)⁻¹ * (2 * |(U n) ^ (K + 1)| + M_L * |renyiSumA P X a h n α - (1 + U n)| +
        2 * |renyiSumA P X a h n α - 1| ^ (K + 1) +
        C_poly * (n : ℝ) ^ (-((K + 1 : ℕ) : ℤ))) +
      |Real.log (quantizedGaussianMassSum a h n)| := by
    rw [hdiv_toReal]
    let S_c : ℝ := ∑ j ∈ Finset.Icc 1 K, renyiLogExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ))
    calc |(α - 1)⁻¹ * Real.log (renyiSumA P X a h n α) + Real.log (quantizedGaussianMassSum a h n) -
            (α - 1)⁻¹ * S_c|
        = |(α - 1)⁻¹ * (Real.log (renyiSumA P X a h n α) - S_c) +
            Real.log (quantizedGaussianMassSum a h n)| := by congr 1; ring
      _ ≤ |(α - 1)⁻¹ * (Real.log (renyiSumA P X a h n α) - S_c)| +
            |Real.log (quantizedGaussianMassSum a h n)| := abs_add_le _ _
      _ = (α - 1)⁻¹ * |Real.log (renyiSumA P X a h n α) - S_c| +
            |Real.log (quantizedGaussianMassSum a h n)| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hα1_pos)]
      _ ≤ (α - 1)⁻¹ * (2 * |(U n) ^ (K + 1)| + M_L * |renyiSumA P X a h n α - (1 + U n)| +
            2 * |renyiSumA P X a h n α - 1| ^ (K + 1) +
            C_poly * (n : ℝ) ^ (-((K + 1 : ℕ) : ℤ))) +
          |Real.log (quantizedGaussianMassSum a h n)| := by gcongr
  calc (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
        |(renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
            (quantizedGaussianMeasure a h n)).toReal -
          (α - 1)⁻¹ * ∑ j ∈ Finset.Icc 1 K, renyiLogExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ))|
      ≤ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
          ((α - 1)⁻¹ * (2 * |(U n) ^ (K + 1)| + M_L * |renyiSumA P X a h n α - (1 + U n)| +
            2 * |renyiSumA P X a h n α - 1| ^ (K + 1) +
            C_poly * (n : ℝ) ^ (-((K + 1 : ℕ) : ℤ))) +
          |Real.log (quantizedGaussianMassSum a h n)|) :=
        mul_le_mul_of_nonneg_left hdiv_err (Real.rpow_nonneg hn_pos.le _)
    _ = _ := by
        have hrpow_mul : (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
            (n : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) =
            (n : ℝ) ^ (((s : ℝ) - 2) / 2 - ((K + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_intCast (n : ℝ) (-((K + 1 : ℕ) : ℤ)), Int.cast_neg,
            Int.cast_natCast, ← Real.rpow_add hn_pos]
          ring_nf
        linear_combination ((α - 1)⁻¹ * C_poly) * hrpow_mul

/-- **Sufficiency for the finite-order Rényi CLT (`thm:main` sufficiency)**: under `1 < α`,
`β = α / (α - 1)`, i.i.d. standardized lattice random variables `X` with maximal span `h > 0`,
`D_α(S_{n₀} ‖ Z_{n₀}) < ∞` for some `1 ≤ n₀`, and strict `β`-sub-Gaussianity
`mgf id μ t < exp(β t^2 / 2)` for all `t ≠ 0`, `D_α(S_n ‖ Z_n) → 0` as `n → ∞`. -/
theorem tendsto_renyiDiv_normalizedSumLaw_zero_of_subGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hmax : IsMaximalLatticeSpan μ a h)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤)
    (h_subG : ∀ t : ℝ, t ≠ 0 → mgf id μ t < Real.exp (β * t ^ 2 / 2)) :
    Tendsto (fun n : ℕ ↦ renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
      (quantizedGaussianMeasure a h n)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun n : ℕ ↦ (renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
      (quantizedGaussianMeasure a h n)).toReal) atTop (𝓝 0) := by
    have hexp3 := renyiDiv_asymptotic_expansion hα hβ hn₀ h_indep hX h_law hmax
      hmean hvar h_div h_subG (s := 3) le_rfl
    simp only [show (3 - 2) / 2 = 0 from rfl, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0),
      Finset.sum_empty, mul_zero, sub_zero] at hexp3
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp3
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((((3 : ℕ) : ℝ) - 2) / 2) := by
      have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact Real.one_le_rpow hn1_r (by norm_num)
    exact le_mul_of_one_le_left (abs_nonneg _) h1
  have hev_lt := eventually_summable_and_renyiDiv_lt_top_of_subGaussian
    hα hβ hn₀ h_indep hX h_law hmax.isLatticeLaw h_div h_subG
  rw [← ENNReal.ofReal_zero]
  refine ((ENNReal.continuous_ofReal.tendsto 0).comp hreal).congr' ?_
  filter_upwards [hev_lt] with n hn
  exact ENNReal.ofReal_toReal hn.2.ne

end Papers.arxiv_2608_16144
