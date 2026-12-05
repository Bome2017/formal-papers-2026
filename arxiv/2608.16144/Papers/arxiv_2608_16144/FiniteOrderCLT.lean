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

import PaperLib.MeasureTheory.Integral.HolderStability
import Papers.arxiv_2608_16144.FiniteOrderSufficiency
import Papers.arxiv_2608_16144.FiniteOrderSummability
import Papers.arxiv_2608_16144.FiniteOrderTailBounds
import Papers.arxiv_2608_16144.FiniteOrderTailDecay
import Papers.arxiv_2608_16144.GaussianMoments
import Papers.arxiv_2608_16144.SubGaussian

/-!
# Finite-Order Rényi Central Limit Theorem and Relative Tsallis Entropy CLT

Formalizes Section 8.2 (`ssec:necessity`, lines 1938--2036), the complete finite-order Rényi CLT
(`thm:main`, lines 229--246), and the relative Tsallis entropy corollary (`Renyi_CLT.tex`
lines 361--363) from Zhen Fu and Jiange Li, *"Central limit theorem in Rényi divergence for lattice
random variables"* (`arXiv:2608.16144`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_16144.tendsto_renyiSumA_one_of_tendsto_renyiDiv_zero`: deduces eventual
  finiteness and `A_{n,α} → 1` from `D_α(S_n ‖ Z_n) → 0`.
* `Papers.arxiv_2608_16144.strict_subGaussian_of_tendsto_renyiDiv_zero`: necessity of
  `D_α(S_{n₀} ‖ Z_{n₀}) < ∞` and strict `β`-sub-Gaussianity `mgf id μ t < exp(β t^2 / 2)` for
  `t ≠ 0` (`ssec:necessity`), proved via discrete Aldaz–Hölder stability
  `MeasureTheory.tendsto_tsum_abs_rpow_div_sub_rpow_div_zero_int`.
* `Papers.arxiv_2608_16144.thm_main`: full iff characterization of `D_α(S_n ‖ Z_n) → 0`
  (`thm:main`).
* `Papers.arxiv_2608_16144.thm_main_expansion`: full iff characterization together with the
  arbitrary-order asymptotic expansion `(D_α(S_n ‖ Z_n)).toReal` in cumulant-polynomial
  coefficients `renyiLogExpansionCoeff μ α j`.
* `Papers.arxiv_2608_16144.thm_main_tsallis`: equivalent characterization for relative Tsallis
  entropy convergence `T_α(S_n ‖ Z_n) → 0` (`Renyi_CLT.tex` lines 361--363).

## Source correspondence

* Section 1.2 (`thm:main`, lines 229--246; Tsallis remark lines 361--363) and Section 8.2
  (`ssec:necessity`, `eq:equality for u`, `eq:B_n`, `eq:C_n`, `eq:F-G`, `eq:F-Q`, `eq:Q-G`, lines
  1938--2036) of `Renyi_CLT.tex` (`arXiv:2608.16144`).

## Formalization Notes

* Section 8.1 (`Renyi_CLT.tex` line 1930 of `arXiv:2608.16144`): `thm_main_expansion` uses the true
  logarithmic cumulant-polynomial coefficients `renyiLogExpansionCoeff` (agreeing with `b₁` at
  `j = 1` and `b₂ - b₁^2 / 2` at `j = 2`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_16144

/-! ### 1. Necessity (`ssec:necessity`) -/

private lemma shifted_quantizedGaussianSum_eq {a h : ℝ} {n : ℕ} (β t₀ : ℝ) :
    (∑' k : ℤ, quantizedGaussianWeight a h n k *
        Real.exp (-β * t₀ * Real.sqrt n * latticePoint a h n k)) =
      Real.exp ((n : ℝ) * β ^ 2 * t₀ ^ 2 / 2) * (latticeSpanN h n *
        ∑' k : ℤ, stdGaussianPDF (latticePoint a h n k + β * t₀ * Real.sqrt n)) := by
  have hterm : ∀ k : ℤ,
      quantizedGaussianWeight a h n k *
          Real.exp (-β * t₀ * Real.sqrt n * latticePoint a h n k) =
        Real.exp ((n : ℝ) * β ^ 2 * t₀ ^ 2 / 2) *
          (latticeSpanN h n * stdGaussianPDF (latticePoint a h n k + β * t₀ * Real.sqrt n)) := by
    intro k
    have hsq_n : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hexp : Real.exp (-(latticePoint a h n k ^ 2 / 2)) *
        Real.exp (-β * t₀ * Real.sqrt n * latticePoint a h n k) =
        Real.exp ((n : ℝ) * β ^ 2 * t₀ ^ 2 / 2) *
          Real.exp (-((latticePoint a h n k + β * t₀ * Real.sqrt n) ^ 2 / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      calc -(latticePoint a h n k ^ 2 / 2) + -β * t₀ * Real.sqrt n * latticePoint a h n k
          = (Real.sqrt n) ^ 2 * β ^ 2 * t₀ ^ 2 / 2 +
              -((latticePoint a h n k + β * t₀ * Real.sqrt n) ^ 2 / 2) := by ring
        _ = (n : ℝ) * β ^ 2 * t₀ ^ 2 / 2 +
              -((latticePoint a h n k + β * t₀ * Real.sqrt n) ^ 2 / 2) := by rw [hsq_n]
    rw [quantizedGaussianWeight_def, stdGaussianPDF_eq, stdGaussianPDF_eq,
      mul_assoc (latticeSpanN h n), mul_assoc (Real.sqrt (2 * Real.pi))⁻¹, hexp]
    ring
  simp_rw [hterm, tsum_mul_left]

private lemma tendsto_shifted_quantizedGaussianSum_div {a h : ℝ} (hh : 0 < h) (β t₀ : ℝ) :
    Tendsto (fun n : ℕ ↦
      (∑' k : ℤ, quantizedGaussianWeight a h n k *
          Real.exp (-β * t₀ * Real.sqrt n * latticePoint a h n k)) /
        Real.exp ((n : ℝ) * β ^ 2 * t₀ ^ 2 / 2)) atTop (𝓝 1) := by
  let r : ℝ := Real.exp (-2 * Real.pi ^ 2 / h ^ 2)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    rw [show -2 * Real.pi ^ 2 / h ^ 2 = -(2 * Real.pi ^ 2 / h ^ 2) by ring]
    exact neg_lt_zero.mpr (by positivity))
  have hpow : Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1
  have hlim : Tendsto (fun n : ℕ ↦ 2 * r ^ n / (1 - r ^ n)) atTop (𝓝 0) := by
    simpa [Pi.div_def] using (hpow.const_mul 2).div (tendsto_const_nhds.sub hpow) (by norm_num)
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hrew := shifted_quantizedGaussianSum_eq (a := a) (h := h) (n := n) β t₀
  rw [hrew, mul_div_cancel_left₀ _ (Real.exp_pos _).ne', Real.norm_eq_abs]
  have h1 := abs_sum_stdGaussianPDF_pow_sub_integral_le a (-β * t₀ * Real.sqrt n) hh hn (ℓ := 1)
    le_rfl
  have hint1 : ∫ x : ℝ, stdGaussianPDF x ^ 1 = 1 := by
    simpa using integral_stdGaussianPDF_pow (ℓ := 1) le_rfl
  rw [hint1] at h1
  simp only [pow_one, Nat.cast_one, Real.one_rpow, mul_one, Nat.sub_self, pow_zero, div_one,
    one_mul] at h1
  have hsub_eq : (fun k : ℤ ↦ stdGaussianPDF (latticePoint a h n k - -β * t₀ * Real.sqrt n)) =
      fun k : ℤ ↦ stdGaussianPDF (latticePoint a h n k + β * t₀ * Real.sqrt n) := by
    ext k; congr 1; ring
  have hrn : Real.exp (-2 * Real.pi ^ 2 * n / h ^ 2) = r ^ n := by
    dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [congrArg tsum hsub_eq, hrn] at h1
  exact h1.trans_eq (by ring)

/-- Convergence `D_α(S_n ‖ Z_n) → 0` (`1 < α`) implies eventual finiteness `D_α(S_n ‖ Z_n) < ⊤`
and convergence `A_{n,α} → 1`. -/
theorem tendsto_renyiSumA_one_of_tendsto_renyiDiv_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α a h : ℝ} (hα : 1 < α) {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ)
    (hlat : IsLatticeLaw μ a h)
    (h_tend : Tendsto (fun n : ℕ ↦ renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
      (quantizedGaussianMeasure a h n)) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop,
      Summable (fun k : ℤ ↦
        (sumMass P X a h n k) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1)) ∧
      renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
        (quantizedGaussianMeasure a h n) < ⊤) ∧
    Tendsto (fun n : ℕ ↦ renyiSumA P X a h n α) atTop (𝓝 1) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hh : 0 < h := hlat.pos_span
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
  have hev_lt : ∀ᶠ n : ℕ in atTop, renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
      (quantizedGaussianMeasure a h n) < ⊤ :=
    h_tend.eventually (Iio_mem_nhds ENNReal.zero_lt_top)
  have hev_pair : ∀ᶠ n : ℕ in atTop,
      Summable (fun k : ℤ ↦
        (sumMass P X a h n k) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1)) ∧
      renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
        (quantizedGaussianMeasure a h n) < ⊤ := by
    filter_upwards [eventually_ge_atTop 1, hev_lt] with n hn hdiv
    have : IsProbabilityMeasure (normalizedSumLaw P X n) :=
      isProbabilityMeasure_normalizedSumLaw hX n
    have hs := (renyiDiv_lt_top_iff_summable hh hn
      (isLatticeLaw_normalizedSumLaw hX h_law hlat hn) hα).mp hdiv
    exact ⟨by simpa only [sumMass_def] using hs, hdiv⟩
  refine ⟨hev_pair, ?_⟩
  have hD_real : Tendsto (fun n : ℕ ↦ (renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
      (quantizedGaussianMeasure a h n)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_tend
  have hQ_lim : Tendsto (fun n : ℕ ↦ Real.log (quantizedGaussianMassSum a h n)) atTop (𝓝 0) := by
    simpa using (tendsto_quantizedGaussianMassSum_one a hh).log one_ne_zero
  have hlogA_lim : Tendsto (fun n : ℕ ↦ Real.log (renyiSumA P X a h n α)) atTop (𝓝 0) := by
    have hdiff := (hD_real.sub hQ_lim).const_mul (α - 1)
    simp only [sub_self, mul_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hev_pair] with n hn ⟨hs_n, hdiv_n⟩
    have : IsProbabilityMeasure (normalizedSumLaw P X n) :=
      isProbabilityMeasure_normalizedSumLaw hX n
    have hlat_n := isLatticeLaw_normalizedSumLaw hX h_law hlat hn
    have hA_pos : 0 < renyiSumA P X a h n α := by
      rw [renyiSumA_def]
      simpa only [latticeRenyiSumA_def, sumMass_def] using
        latticeRenyiSumA_pos_of_summable hh hn hlat_n hα (by simpa only [sumMass_def] using hs_n)
    have hQ_pos : 0 < quantizedGaussianMassSum a h n := quantizedGaussianMassSum_pos hh hn
    have hD_eq := renyiDiv_normalizedSumLaw_eq hX h_law hlat hn hα hs_n
    have hD_toReal : (renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
        (quantizedGaussianMeasure a h n)).toReal =
        (α - 1)⁻¹ * Real.log (renyiSumA P X a h n α) +
          Real.log (quantizedGaussianMassSum a h n) := by
      have hn_top := hdiv_n.ne
      rw [← ENNReal.ofReal_toReal hn_top] at hD_eq
      have hpos_ofReal : 0 ≤ (renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
          (quantizedGaussianMeasure a h n)).toReal := ENNReal.toReal_nonneg
      have harg_nn : 0 ≤ (α - 1)⁻¹ * Real.log (renyiSumA P X a h n α) +
          Real.log (quantizedGaussianMassSum a h n) :=
        log_renyiSumA_add_log_quantizedGaussianMassSum_nonneg hα hh hX h_law hlat hn hs_n
      have h0 := congrArg ENNReal.toReal hD_eq
      rwa [ENNReal.toReal_ofReal hpos_ofReal, ENNReal.toReal_ofReal harg_nn] at h0
    rw [hD_toReal]; field_simp [hα1_pos.ne']; ring
  simpa using (Real.continuous_exp.tendsto 0 |>.comp hlogA_lim).congr' (by
    filter_upwards [eventually_ge_atTop 1, hev_pair] with n hn ⟨hs_n, _⟩
    have : IsProbabilityMeasure (normalizedSumLaw P X n) :=
      isProbabilityMeasure_normalizedSumLaw hX n
    have hA_pos : 0 < renyiSumA P X a h n α := by
      rw [renyiSumA_def]
      simpa only [latticeRenyiSumA_def, sumMass_def] using
        latticeRenyiSumA_pos_of_summable hh hn
          (isLatticeLaw_normalizedSumLaw hX h_law hlat hn) hα
          (by simpa only [sumMass_def] using hs_n)
    exact Real.exp_log hA_pos)

/-- **Necessity (`ssec:necessity`)**: if `D_α(S_n ‖ Z_n) → 0` for `1 < α`, then
`D_α(S_{n₀} ‖ Z_{n₀}) < ∞` for some `1 ≤ n₀` and `mgf id μ t < exp(β t^2 / 2)` for `t ≠ 0`. -/
theorem strict_subGaussian_of_tendsto_renyiDiv_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1))
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (h_tend : Tendsto (fun n : ℕ ↦ renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
      (quantizedGaussianMeasure a h n)) atTop (𝓝 0)) :
    (∃ n₀ : ℕ, 1 ≤ n₀ ∧
      renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
        (quantizedGaussianMeasure a h n₀) < ⊤) ∧
    (∀ t : ℝ, t ≠ 0 → mgf id μ t < Real.exp (β * t ^ 2 / 2)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure μ :=
    h_law 0 ▸ (Measure.isProbabilityMeasure_map_iff (hX 0)).mpr inferInstance
  have hh : 0 < h := hlat.pos_span
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
  have hβ_pos : 0 < β := by rw [hβ]; exact div_pos hα_pos hα1_pos
  have hpq : Real.HolderConjugate α β := by
    refine Real.holderConjugate_iff.mpr ⟨hα, ?_⟩
    rw [hβ]; field_simp [hα_pos.ne', hα1_pos.ne']; ring
  obtain ⟨hev_pair, hA_lim⟩ :=
    tendsto_renyiSumA_one_of_tendsto_renyiDiv_zero hα h_indep hX h_law hlat h_tend
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_pair
  let n₀ : ℕ := max N₀ 1
  have hn₀1 : 1 ≤ n₀ := le_max_right N₀ 1
  have hdiv_n₀ : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤ := (hN₀ n₀ (le_max_left N₀ 1)).2
  refine ⟨⟨n₀, hn₀1, hdiv_n₀⟩, fun t ht_ne ↦ ?_⟩
  obtain ⟨C, hC_pos, hsubG_prop⟩ := prop_subGaussian_b hh
  have hmgf_le : ∀ s : ℝ, mgf id μ s ≤ Real.exp (β * s ^ 2 / 2) := fun s ↦ by
    have hX0_eq : mgf id μ s = mgf (X 0) P s := by rw [← h_law 0, mgf_id_map (hX 0)]
    have h_ub : Tendsto (fun n : ℕ ↦
        (C * (renyiSumA P X a h n α) ^ (1 / α)) ^ (1 / (n : ℝ)) *
          Real.exp (β * s ^ 2 / 2)) atTop (𝓝 (Real.exp (β * s ^ 2 / 2))) := by
      have hbase : Tendsto (fun n : ℕ ↦ C * (renyiSumA P X a h n α) ^ (1 / α))
          atTop (𝓝 C) := by
        simpa using (hA_lim.rpow_const (Or.inr (div_nonneg zero_le_one hα_pos.le))).const_mul C
      have hexp : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by
          simp [one_div]
      have hrpow : Tendsto (fun n : ℕ ↦
          (C * (renyiSumA P X a h n α) ^ (1 / α)) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
        simpa using (hbase.rpow hexp (Or.inl hC_pos.ne'))
      simpa using hrpow.mul_const (Real.exp (β * s ^ 2 / 2))
    rw [hX0_eq]
    refine ge_of_tendsto h_ub ?_
    filter_upwards [eventually_ge_atTop 1, hev_pair] with n hn ⟨_, hdiv_n⟩
    exact (hsubG_prop hα hβ hn h_indep hX h_law hlat hdiv_n s).2.2.2
  by_contra hge
  have ht₀_eq : mgf id μ t = Real.exp (β * t ^ 2 / 2) := le_antisymm (hmgf_le t) (not_lt.mp hge)
  let t₀ : ℝ := -t
  have ht₀_ne : t₀ ≠ 0 := neg_ne_zero.mpr ht_ne
  have hmgf_t₀ : mgf id μ (-t₀) = Real.exp (β * t₀ ^ 2 / 2) := by
    dsimp only [t₀]; rw [neg_neg, neg_sq]; exact ht₀_eq
  have hint_n₀ := (exp_and_pos_of_renyiDiv_lt_top hα hn₀1 h_indep hX h_law hlat hdiv_n₀).1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_pair
  let n_off : ℕ := max N₁ 1
  have h_sub_sum : ∀ m : ℕ, Summable (fun k : ℤ ↦
      (sumMass P X a h (m + n_off) k) ^ α /
        (quantizedGaussianWeight a h (m + n_off) k) ^ (α - 1)) := fun m ↦
    (hN₁ (m + n_off) (le_trans (le_max_left N₁ 1) (Nat.le_add_left n_off m))).1
  have hm_ge1 : ∀ m : ℕ, 1 ≤ m + n_off := fun m ↦
    le_trans (le_max_right N₁ 1) (Nat.le_add_left n_off m)
  let f_seq : ℕ → ℤ → ℝ := fun m k ↦
    (sumMass P X a h (m + n_off) k) /
      (quantizedGaussianWeight a h (m + n_off) k) ^ (1 / β)
  let g_seq : ℕ → ℤ → ℝ := fun m k ↦
    (quantizedGaussianWeight a h (m + n_off) k) ^ (1 / β) *
      Real.exp (-t₀ * Real.sqrt (m + n_off) * latticePoint a h (m + n_off) k)
  let q_seq : ℕ → ℤ → ℝ := fun m k ↦
    (quantizedGaussianWeight a h (m + n_off) k) ^ (1 / β)
  have hf_nn : ∀ m k, 0 ≤ f_seq m k := fun m k ↦
    div_nonneg measureReal_nonneg
      (Real.rpow_nonneg (quantizedGaussianWeight_nonneg hh.le (m + n_off) k) _)
  have hg_nn : ∀ m k, 0 ≤ g_seq m k := fun m k ↦
    mul_nonneg (Real.rpow_nonneg (quantizedGaussianWeight_nonneg hh.le (m + n_off) k) _)
      (Real.exp_pos _).le
  have hq_nn : ∀ m k, 0 ≤ q_seq m k := fun m k ↦
    Real.rpow_nonneg (quantizedGaussianWeight_nonneg hh.le (m + n_off) k) _
  have hf_pow : ∀ m k, |f_seq m k| ^ α =
      (sumMass P X a h (m + n_off) k) ^ α /
        (quantizedGaussianWeight a h (m + n_off) k) ^ (α - 1) := fun m k ↦ by
    have hqk := quantizedGaussianWeight_pos (a := a) hh (hm_ge1 m) k
    have hpm : 0 ≤ sumMass P X a h (m + n_off) k := measureReal_nonneg
    rw [abs_of_nonneg (hf_nn m k)]
    dsimp only [f_seq]
    rw [Real.div_rpow hpm (Real.rpow_nonneg hqk.le _), ← Real.rpow_mul hqk.le]
    congr 2; rw [hβ]; field_simp [hα_pos.ne', hα1_pos.ne']
  have hg_pow : ∀ m k, |g_seq m k| ^ β =
      quantizedGaussianWeight a h (m + n_off) k *
        Real.exp (-β * t₀ * Real.sqrt (m + n_off) * latticePoint a h (m + n_off) k) := fun m k ↦ by
    have hqk := quantizedGaussianWeight_pos (a := a) hh (hm_ge1 m) k
    rw [abs_of_nonneg (hg_nn m k)]
    dsimp only [g_seq]
    rw [Real.mul_rpow (Real.rpow_nonneg hqk.le _) (Real.exp_pos _).le, ← Real.rpow_mul hqk.le,
      one_div_mul_cancel hβ_pos.ne', Real.rpow_one, ← Real.exp_mul]
    congr 2; ring
  have hq_pow : ∀ m k, |q_seq m k| ^ β = quantizedGaussianWeight a h (m + n_off) k := fun m k ↦ by
    have hqk := quantizedGaussianWeight_pos (a := a) hh (hm_ge1 m) k
    rw [abs_of_nonneg (hq_nn m k)]
    dsimp only [q_seq]
    rw [← Real.rpow_mul hqk.le, one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
  have hf_sum : ∀ m, Summable (fun k : ℤ ↦ |f_seq m k| ^ α) := fun m ↦
    (h_sub_sum m).congr fun k ↦ (hf_pow m k).symm
  have hg_sum : ∀ m, Summable (fun k : ℤ ↦ |g_seq m k| ^ β) := fun m ↦ by
    have hs_pdf := summable_stdGaussianPDF_pow_sub a (-β * t₀ * Real.sqrt (m + n_off)) hh
      (hm_ge1 m) (ℓ := 1) le_rfl
    have hs_pdf' : Summable (fun k : ℤ ↦
        stdGaussianPDF (latticePoint a h (m + n_off) k + β * t₀ * Real.sqrt (m + n_off))) := by
      simpa [pow_one, sub_neg_eq_add, add_assoc] using hs_pdf
    have hpt_eq : ∀ k : ℤ,
        |g_seq m k| ^ β =
          Real.exp (((m + n_off : ℕ) : ℝ) * β ^ 2 * t₀ ^ 2 / 2) * latticeSpanN h (m + n_off) *
            stdGaussianPDF (latticePoint a h (m + n_off) k + β * t₀ * Real.sqrt (m + n_off)) := by
      intro k
      rw [hg_pow m k]
      have hsq_n : (Real.sqrt ((m + n_off : ℕ) : ℝ)) ^ 2 = ((m + n_off : ℕ) : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg _)
      push_cast at hsq_n
      have hexp : Real.exp (-(latticePoint a h (m + n_off) k ^ 2 / 2)) *
          Real.exp (-β * t₀ * Real.sqrt (m + n_off) * latticePoint a h (m + n_off) k) =
          Real.exp (((m + n_off : ℕ) : ℝ) * β ^ 2 * t₀ ^ 2 / 2) *
          Real.exp (-((latticePoint a h (m + n_off) k + β * t₀ * Real.sqrt (m + n_off)) ^ 2 /
            2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        calc -(latticePoint a h (m + n_off) k ^ 2 / 2) +
              -β * t₀ * Real.sqrt (m + n_off) * latticePoint a h (m + n_off) k
            = (Real.sqrt (m + n_off)) ^ 2 * β ^ 2 * t₀ ^ 2 / 2 +
                -((latticePoint a h (m + n_off) k + β * t₀ * Real.sqrt (m + n_off)) ^ 2 /
                  2) := by ring
          _ = ((m + n_off : ℕ) : ℝ) * β ^ 2 * t₀ ^ 2 / 2 +
                -((latticePoint a h (m + n_off) k + β * t₀ * Real.sqrt (m + n_off)) ^ 2 /
                  2) := by
            rw [hsq_n]; push_cast; ring
      rw [quantizedGaussianWeight_def, stdGaussianPDF_eq, stdGaussianPDF_eq,
        mul_assoc (latticeSpanN h (m + n_off)), mul_assoc (Real.sqrt (2 * Real.pi))⁻¹, hexp]
      ring
    simp_rw [hpt_eq]
    exact hs_pdf'.mul_left _
  have hq_sum : ∀ m, Summable (fun k : ℤ ↦ |q_seq m k| ^ β) := fun m ↦
    (summable_quantizedGaussianWeight (a := a) hh (hm_ge1 m)).congr fun k ↦ (hq_pow m k).symm
  have hf_norm_eq : ∀ m, ∑' k : ℤ, |f_seq m k| ^ α = renyiSumA P X a h (m + n_off) α := fun m ↦ by
    simp_rw [hf_pow m]; rw [renyiSumA_def]
  have hf_norm_pos : ∀ m, 0 < (∑' k : ℤ, |f_seq m k| ^ α) ^ (1 / α) := fun m ↦ by
    have : IsProbabilityMeasure (normalizedSumLaw P X (m + n_off)) :=
      isProbabilityMeasure_normalizedSumLaw hX (m + n_off)
    have hA_pos : 0 < renyiSumA P X a h (m + n_off) α := by
      rw [renyiSumA_def]
      simpa only [latticeRenyiSumA_def, sumMass_def] using
        latticeRenyiSumA_pos_of_summable hh (hm_ge1 m)
          (isLatticeLaw_normalizedSumLaw hX h_law hlat (hm_ge1 m)) hα
          (by simpa only [sumMass_def] using h_sub_sum m)
    rw [hf_norm_eq m]
    exact Real.rpow_pos_of_pos hA_pos _
  have hg_norm_eq : ∀ m, ∑' k : ℤ, |g_seq m k| ^ β =
      ∑' k : ℤ, quantizedGaussianWeight a h (m + n_off) k *
        Real.exp (-β * t₀ * Real.sqrt (m + n_off) * latticePoint a h (m + n_off) k) := fun m ↦
    tsum_congr (hg_pow m)
  have hg_norm_pos : ∀ m, 0 < (∑' k : ℤ, |g_seq m k| ^ β) ^ (1 / β) := fun m ↦ by
    refine Real.rpow_pos_of_pos ?_ _
    exact (hg_sum m).tsum_pos (fun k ↦ by positivity) 0 (by
      rw [hg_pow m]; exact mul_pos (quantizedGaussianWeight_pos hh (hm_ge1 m) 0) (Real.exp_pos _))
  have hq_norm_eq : ∀ m, ∑' k : ℤ, |q_seq m k| ^ β =
      quantizedGaussianMassSum a h (m + n_off) := fun m ↦ by
    simp_rw [hq_pow m]; rw [quantizedGaussianMassSum_def]
  have hq_norm_pos : ∀ m, 0 < (∑' k : ℤ, |q_seq m k| ^ β) ^ (1 / β) := fun m ↦ by
    rw [hq_norm_eq m]
    exact Real.rpow_pos_of_pos (quantizedGaussianMassSum_pos hh (hm_ge1 m)) _
  have hfg_inner : ∀ m, ∑' k : ℤ, |f_seq m k * g_seq m k| =
      Real.exp (((m + n_off : ℕ) : ℝ) * β * t₀ ^ 2 / 2) := fun m ↦ by
    have : IsProbabilityMeasure (normalizedSumLaw P X (m + n_off)) :=
      isProbabilityMeasure_normalizedSumLaw hX (m + n_off)
    have hlat_m := isLatticeLaw_normalizedSumLaw hX h_law hlat (hm_ge1 m)
    have hS_meas : AEMeasurable (normalizedSum X (m + n_off)) P := by
      have hfn : normalizedSum X (m + n_off) =
          fun ω ↦ (∑ i ∈ Finset.range (m + n_off), X i ω) / Real.sqrt (m + n_off) := by
        ext ω; rw [normalizedSum_def]; push_cast; rfl
      rw [hfn]
      exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i).div_const _
    have hprod_eq : ∀ k : ℤ, |f_seq m k * g_seq m k| =
        sumMass P X a h (m + n_off) k *
          Real.exp (-t₀ * Real.sqrt (m + n_off) * latticePoint a h (m + n_off) k) := fun k ↦ by
      rw [abs_of_nonneg (mul_nonneg (hf_nn m k) (hg_nn m k))]
      dsimp only [f_seq, g_seq]
      have hqk_pos : (quantizedGaussianWeight a h (m + n_off) k) ^ (1 / β) ≠ 0 :=
        (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh (hm_ge1 m) k) _).ne'
      rw [← mul_assoc, div_mul_cancel₀ _ hqk_pos]
    have hint_P : Integrable (fun ω ↦ Real.exp (-t₀ * Real.sqrt (m + n_off) *
        normalizedSum X (m + n_off) ω)) P := by
      let s_t : ℝ := -t₀
      have hXi : ∀ i : ℕ, Integrable (fun ω ↦ Real.exp (s_t * X i ω)) P := fun i ↦ by
        have h_law_i := hint_n₀ s_t
        rw [← h_law i] at h_law_i
        exact (integrable_map_measure (by fun_prop : Continuous fun x : ℝ ↦
          Real.exp (s_t * x)).aestronglyMeasurable (hX i)).mp h_law_i
      have hind' : iIndepFun (fun i ↦ (hX i).mk (X i)) P :=
        (iIndepFun_congr (fun i ↦ (hX i).ae_eq_mk)).mp h_indep
      refine (hind'.integrable_exp_mul_sum (s := Finset.range (m + n_off))
        (fun i ↦ (hX i).measurable_mk) fun i _ ↦
          (hXi i).congr (by filter_upwards [(hX i).ae_eq_mk] with ω hω; rw [hω])).congr ?_
      filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range (m + n_off)))).mpr
        fun i _ ↦ (hX i).ae_eq_mk.symm] with ω hω
      simp only [Finset.sum_apply, normalizedSum_def, s_t]
      congr 1
      have hn_pos : (0 : ℝ) < ((m + n_off : ℕ) : ℝ) := Nat.cast_pos.mpr (hm_ge1 m)
      have hsq_ne : Real.sqrt ((m + n_off : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      push_cast at hsq_ne
      have hsum_ω : ∑ i ∈ Finset.range (m + n_off), ((hX i).mk (X i)) ω =
          ∑ i ∈ Finset.range (m + n_off), X i ω := Finset.sum_congr rfl hω
      rw [hsum_ω]
      push_cast
      field_simp [hsq_ne]
    have hν_int : Integrable (fun x : ℝ ↦ Real.exp (-t₀ * Real.sqrt (m + n_off) * x))
        (normalizedSumLaw P X (m + n_off)) :=
      (integrable_map_measure (by fun_prop : Continuous fun x : ℝ ↦
        Real.exp (-t₀ * Real.sqrt (m + n_off) * x)).aestronglyMeasurable hS_meas).mpr hint_P
    have htsum_mgf : ∑' k : ℤ, sumMass P X a h (m + n_off) k *
          Real.exp (-t₀ * Real.sqrt (m + n_off) * latticePoint a h (m + n_off) k) =
        mgf (normalizedSum X (m + n_off)) P (-t₀ * Real.sqrt (m + n_off)) := by
      have hsum_int :
          ∫ x : ℝ, Real.exp (-t₀ * Real.sqrt (m + n_off) * x) ∂normalizedSumLaw P X (m + n_off) =
          ∑' k : ℤ, sumMass P X a h (m + n_off) k *
            Real.exp (-t₀ * Real.sqrt (m + n_off) * latticePoint a h (m + n_off) k) := by
        let g_lat : ℤ → ℝ := fun k ↦
          ((m + n_off : ℕ) : ℝ) * a / Real.sqrt (m + n_off) +
            (k : ℝ) * latticeSpanN h (m + n_off)
        have hinj : Function.Injective g_lat := fun k₁ k₂ hk ↦
          Int.cast_injective (mul_right_cancel₀ (latticeSpanN_pos hh (hm_ge1 m)).ne'
            (add_left_cancel hk))
        have hdisj : Pairwise fun k₁ k₂ ↦ Disjoint ({g_lat k₁} : Set ℝ) ({g_lat k₂} : Set ℝ) :=
          fun _ _ hne ↦ Set.disjoint_singleton.mpr (hinj.ne hne)
        have hr_meas : MeasurableSet (Set.range g_lat) := (Set.countable_range g_lat).measurableSet
        have hnull : normalizedSumLaw P X (m + n_off) (Set.range g_lat)ᶜ = 0 := by
          simpa [g_lat] using ((isLatticeLaw_iff _ _ _).mp hlat_m).2
        have hcompl : ∫ x in (Set.range g_lat)ᶜ, Real.exp (-t₀ * Real.sqrt (m + n_off) * x)
            ∂normalizedSumLaw P X (m + n_off) = 0 := by
          simp [Measure.restrict_eq_zero.mpr hnull]
        have hadd := MeasureTheory.integral_add_compl hr_meas hν_int
        rw [hcompl, add_zero] at hadd
        have hsum := MeasureTheory.integral_iUnion (fun _ ↦ measurableSet_singleton _) hdisj
          hν_int.integrableOn
        rw [← Set.range_eq_iUnion, hadd] at hsum
        rw [hsum]
        refine tsum_congr fun k ↦ ?_
        have hgl_eq : g_lat k = latticePoint a h (m + n_off) k := by
          dsimp only [g_lat]; rw [latticePoint_eq_add]; push_cast; rfl
        rw [MeasureTheory.integral_singleton, smul_eq_mul, sumMass_def, hgl_eq]
      rw [← hsum_int, normalizedSumLaw_def, integral_map hS_meas
        (by fun_prop : Continuous fun x : ℝ ↦
          Real.exp (-t₀ * Real.sqrt (m + n_off) * x)).aestronglyMeasurable]
      rfl
    have hmgf_pow : mgf (normalizedSum X (m + n_off)) P (-t₀ * Real.sqrt (m + n_off)) =
        (mgf id μ (-t₀)) ^ (m + n_off) := by
      have hprod : ∏ i ∈ Finset.range (m + n_off), mgf (X i) P (-t₀) =
          (mgf (X 0) P (-t₀)) ^ (m + n_off) := by
        rw [Finset.prod_congr rfl fun i _ ↦
            congrFun (mgf_congr_identDistrib ⟨hX i, hX 0, by rw [h_law i, h_law 0]⟩) (-t₀),
          Finset.prod_const, Finset.card_range]
      rw [← mgf_id_map (hX 0), h_law 0] at hprod
      have hmgf_sum := h_indep.mgf_sum₀ hX (Finset.range (m + n_off)) (t := -t₀)
      rw [hprod] at hmgf_sum
      rw [← hmgf_sum]
      simp only [mgf, Finset.sum_apply, normalizedSum_def]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by
        have hn_pos : (0 : ℝ) < ((m + n_off : ℕ) : ℝ) := Nat.cast_pos.mpr (hm_ge1 m)
        have hsq_ne : Real.sqrt ((m + n_off : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        push_cast at hsq_ne
        push_cast
        field_simp [hsq_ne])
    simp_rw [hprod_eq]
    rw [htsum_mgf, hmgf_pow, hmgf_t₀, ← Real.exp_nat_mul]
    congr 1; ring
  have hfq_inner : ∀ m, ∑' k : ℤ, |f_seq m k * q_seq m k| = 1 := fun m ↦ by
    have : IsProbabilityMeasure (normalizedSumLaw P X (m + n_off)) :=
      isProbabilityMeasure_normalizedSumLaw hX (m + n_off)
    have hlat_m := isLatticeLaw_normalizedSumLaw hX h_law hlat (hm_ge1 m)
    have hprod_eq : ∀ k : ℤ, |f_seq m k * q_seq m k| = sumMass P X a h (m + n_off) k := fun k ↦ by
      rw [abs_of_nonneg (mul_nonneg (hf_nn m k) (hq_nn m k))]
      dsimp only [f_seq, q_seq]
      exact div_mul_cancel₀ _
        (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh (hm_ge1 m) k) _).ne'
    simp_rw [hprod_eq]
    simpa only [sumMass_def, latticePoint_eq_add] using hlat_m.tsum_measureReal_singleton_eq_one
  have hfg_ratio_lim : Tendsto (fun m : ℕ ↦ (∑' k : ℤ, |f_seq m k * g_seq m k|) /
      ((∑' k : ℤ, |f_seq m k| ^ α) ^ (1 / α) *
        (∑' k : ℤ, |g_seq m k| ^ β) ^ (1 / β))) atTop (𝓝 1) := by
    have hB_lim := (tendsto_shifted_quantizedGaussianSum_div (a := a) hh β t₀).comp
      (tendsto_add_atTop_nat n_off)
    have hB_rpow : Tendsto (fun m : ℕ ↦
        ((∑' k : ℤ, |g_seq m k| ^ β) /
          Real.exp (((m + n_off : ℕ) : ℝ) * β ^ 2 * t₀ ^ 2 / 2)) ^ (1 / β)) atTop (𝓝 1) := by
      simpa [hg_norm_eq] using hB_lim.rpow_const (Or.inr (div_nonneg zero_le_one hβ_pos.le))
    have hA_rpow : Tendsto (fun m : ℕ ↦ (∑' k : ℤ, |f_seq m k| ^ α) ^ (1 / α)) atTop (𝓝 1) := by
      simpa [hf_norm_eq] using
        ((hA_lim.comp (tendsto_add_atTop_nat n_off)).rpow_const
          (Or.inr (div_nonneg zero_le_one hα_pos.le)))
    have hden_lim : Tendsto (fun m : ℕ ↦
        (∑' k : ℤ, |f_seq m k| ^ α) ^ (1 / α) *
          ((∑' k : ℤ, |g_seq m k| ^ β) /
            Real.exp (((m + n_off : ℕ) : ℝ) * β ^ 2 * t₀ ^ 2 / 2)) ^ (1 / β))
        atTop (𝓝 1) := by
      simpa using hA_rpow.mul hB_rpow
    have hinv_lim := hden_lim.inv₀ one_ne_zero
    rw [inv_one] at hinv_lim
    refine hinv_lim.congr fun m ↦ ?_
    have hexp_rpow : (Real.exp (((m + n_off : ℕ) : ℝ) * β ^ 2 * t₀ ^ 2 / 2)) ^ (1 / β) =
        Real.exp (((m + n_off : ℕ) : ℝ) * β * t₀ ^ 2 / 2) := by
      rw [← Real.exp_mul]; congr 1; field_simp [hβ_pos.ne']
    have hg_div : ((∑' k : ℤ, |g_seq m k| ^ β) /
          Real.exp (((m + n_off : ℕ) : ℝ) * β ^ 2 * t₀ ^ 2 / 2)) ^ (1 / β) =
        (∑' k : ℤ, |g_seq m k| ^ β) ^ (1 / β) /
          Real.exp (((m + n_off : ℕ) : ℝ) * β * t₀ ^ 2 / 2) := by
      rw [Real.div_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Real.exp_pos _).le, hexp_rpow]
    rw [hg_div, hfg_inner m]
    have h1 : (∑' k : ℤ, |f_seq m k| ^ α) ^ (1 / α) ≠ 0 := (hf_norm_pos m).ne'
    have h2 : (∑' k : ℤ, |g_seq m k| ^ β) ^ (1 / β) ≠ 0 := (hg_norm_pos m).ne'
    field_simp [h1, h2]
  have hfq_ratio_lim : Tendsto (fun m : ℕ ↦ (∑' k : ℤ, |f_seq m k * q_seq m k|) /
      ((∑' k : ℤ, |f_seq m k| ^ α) ^ (1 / α) *
        (∑' k : ℤ, |q_seq m k| ^ β) ^ (1 / β))) atTop (𝓝 1) := by
    have hA_rpow : Tendsto (fun m : ℕ ↦ (∑' k : ℤ, |f_seq m k| ^ α) ^ (1 / α)) atTop (𝓝 1) := by
      simpa [hf_norm_eq] using
        ((hA_lim.comp (tendsto_add_atTop_nat n_off)).rpow_const
          (Or.inr (div_nonneg zero_le_one hα_pos.le)))
    have hQ_rpow : Tendsto (fun m : ℕ ↦ (∑' k : ℤ, |q_seq m k| ^ β) ^ (1 / β)) atTop (𝓝 1) := by
      simpa [hq_norm_eq] using
        (((tendsto_quantizedGaussianMassSum_one a hh).comp
          (tendsto_add_atTop_nat n_off)).rpow_const (Or.inr (div_nonneg zero_le_one hβ_pos.le)))
    have hinv_lim : Tendsto (fun m : ℕ ↦
        ((∑' k : ℤ, |f_seq m k| ^ α) ^ (1 / α) *
          (∑' k : ℤ, |q_seq m k| ^ β) ^ (1 / β))⁻¹) atTop (𝓝 1) := by
      have hmul : Tendsto (fun m : ℕ ↦
          (∑' k : ℤ, |f_seq m k| ^ α) ^ (1 / α) *
            (∑' k : ℤ, |q_seq m k| ^ β) ^ (1 / β)) atTop (𝓝 (1 * 1)) :=
        hA_rpow.mul hQ_rpow
      simpa only [mul_one, inv_one] using hmul.inv₀ (by norm_num)
    refine hinv_lim.congr fun m ↦ ?_
    rw [hfq_inner m, one_div, inv_eq_one_div]
  have hFG_tv := tendsto_tsum_abs_rpow_div_sub_rpow_div_zero_int hpq hf_sum hg_sum
    hf_norm_pos hg_norm_pos hfg_ratio_lim
  have hFQ_tv := tendsto_tsum_abs_rpow_div_sub_rpow_div_zero_int hpq hf_sum hq_sum
    hf_norm_pos hq_norm_pos hfq_ratio_lim
  let F_prob : ℕ → ℤ → ℝ := fun m k ↦
    |f_seq m k| ^ α / ((∑' j : ℤ, |f_seq m j| ^ α) ^ (1 / α)) ^ α
  let G_prob : ℕ → ℤ → ℝ := fun m k ↦
    |g_seq m k| ^ β / ((∑' j : ℤ, |g_seq m j| ^ β) ^ (1 / β)) ^ β
  let Q_prob : ℕ → ℤ → ℝ := fun m k ↦
    |q_seq m k| ^ β / ((∑' j : ℤ, |q_seq m j| ^ β) ^ (1 / β)) ^ β
  have hQG_tv : Tendsto (fun m : ℕ ↦ ∑' k : ℤ, |Q_prob m k - G_prob m k|) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun m : ℕ ↦
        (∑' k : ℤ, |F_prob m k - Q_prob m k|) + (∑' k : ℤ, |F_prob m k - G_prob m k|))
        atTop (𝓝 0) := by
      simpa [F_prob, Q_prob, G_prob] using hFQ_tv.add hFG_tv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (Eventually.of_forall fun m ↦ tsum_nonneg fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun m ↦ ?_)
    have hF_sum : Summable (F_prob m) :=
      (hf_sum m).div_const (((∑' j : ℤ, |f_seq m j| ^ α) ^ (1 / α)) ^ α)
    have hG_sum : Summable (G_prob m) :=
      (hg_sum m).div_const (((∑' j : ℤ, |g_seq m j| ^ β) ^ (1 / β)) ^ β)
    have hQ_sum : Summable (Q_prob m) :=
      (hq_sum m).div_const (((∑' j : ℤ, |q_seq m j| ^ β) ^ (1 / β)) ^ β)
    have hFQ_sum : Summable (fun k : ℤ ↦ |F_prob m k - Q_prob m k|) :=
      (hF_sum.sub hQ_sum).abs
    have hFG_sum : Summable (fun k : ℤ ↦ |F_prob m k - G_prob m k|) :=
      (hF_sum.sub hG_sum).abs
    have hQG_sum : Summable (fun k : ℤ ↦ |Q_prob m k - G_prob m k|) :=
      (hQ_sum.sub hG_sum).abs
    rw [← hFQ_sum.tsum_add hFG_sum]
    refine hQG_sum.tsum_le_tsum (fun k ↦ ?_) (hFQ_sum.add hFG_sum)
    have htri : |Q_prob m k - G_prob m k| ≤ |Q_prob m k - F_prob m k| + |F_prob m k - G_prob m k| :=
      abs_sub_le _ _ _
    rwa [abs_sub_comm (Q_prob m k) (F_prob m k)] at htri
  have hQ_prob_eq : ∀ m k, Q_prob m k =
      stdGaussianPDF (latticePoint a h (m + n_off) k) /
        ∑' j : ℤ, stdGaussianPDF (latticePoint a h (m + n_off) j) := fun m k ↦ by
    dsimp only [Q_prob]
    have hden_pos : 0 < ∑' j : ℤ, |q_seq m j| ^ β := by
      rw [hq_norm_eq m]; exact quantizedGaussianMassSum_pos hh (hm_ge1 m)
    have hden_rpow : ((∑' j : ℤ, |q_seq m j| ^ β) ^ (1 / β)) ^ β = ∑' j : ℤ, |q_seq m j| ^ β := by
      rw [← Real.rpow_mul hden_pos.le, one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
    rw [hden_rpow, hq_pow m, hq_norm_eq m, quantizedGaussianMassSum_def]
    simp_rw [quantizedGaussianWeight_def]
    rw [tsum_mul_left, mul_div_mul_left _ _ (latticeSpanN_pos hh (hm_ge1 m)).ne']
  have hG_prob_eq : ∀ m k, G_prob m k =
      stdGaussianPDF (latticePoint a h (m + n_off) k + β * t₀ * Real.sqrt (m + n_off)) /
        ∑' j : ℤ,
          stdGaussianPDF (latticePoint a h (m + n_off) j + β * t₀ * Real.sqrt (m + n_off)) :=
    fun m k ↦ by
      dsimp only [G_prob]
      have hden_pos : 0 < ∑' j : ℤ, |g_seq m j| ^ β := by
        refine (hg_sum m).tsum_pos (fun j ↦ Real.rpow_nonneg (abs_nonneg _) _) 0 ?_
        rw [hg_pow m]
        exact mul_pos (quantizedGaussianWeight_pos hh (hm_ge1 m) 0) (Real.exp_pos _)
      have hden_rpow : ((∑' j : ℤ, |g_seq m j| ^ β) ^ (1 / β)) ^ β =
          ∑' j : ℤ, |g_seq m j| ^ β := by
        rw [← Real.rpow_mul hden_pos.le, one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
      rw [hden_rpow, hg_pow m, hg_norm_eq m]
      have hterm : ∀ j : ℤ,
          quantizedGaussianWeight a h (m + n_off) j *
              Real.exp (-β * t₀ * Real.sqrt (m + n_off) * latticePoint a h (m + n_off) j) =
            (Real.exp (((m + n_off : ℕ) : ℝ) * β ^ 2 * t₀ ^ 2 / 2) *
              latticeSpanN h (m + n_off)) *
              stdGaussianPDF (latticePoint a h (m + n_off) j + β * t₀ * Real.sqrt (m + n_off)) := by
        intro j
        have hsq_n : (Real.sqrt ((m + n_off : ℕ) : ℝ)) ^ 2 = ((m + n_off : ℕ) : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        push_cast at hsq_n
        have hexp : Real.exp (-(latticePoint a h (m + n_off) j ^ 2 / 2)) *
            Real.exp (-β * t₀ * Real.sqrt (m + n_off) * latticePoint a h (m + n_off) j) =
            Real.exp (((m + n_off : ℕ) : ℝ) * β ^ 2 * t₀ ^ 2 / 2) *
              Real.exp (-((latticePoint a h (m + n_off) j +
                β * t₀ * Real.sqrt (m + n_off)) ^ 2 / 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1
          calc -(latticePoint a h (m + n_off) j ^ 2 / 2) +
                -β * t₀ * Real.sqrt (m + n_off) * latticePoint a h (m + n_off) j
              = (Real.sqrt (m + n_off)) ^ 2 * β ^ 2 * t₀ ^ 2 / 2 +
                  -((latticePoint a h (m + n_off) j +
                    β * t₀ * Real.sqrt (m + n_off)) ^ 2 / 2) := by ring
            _ = ((m + n_off : ℕ) : ℝ) * β ^ 2 * t₀ ^ 2 / 2 +
                  -((latticePoint a h (m + n_off) j +
                    β * t₀ * Real.sqrt (m + n_off)) ^ 2 / 2) := by
              rw [hsq_n]; push_cast; ring
        rw [quantizedGaussianWeight_def, stdGaussianPDF_eq, stdGaussianPDF_eq,
          mul_assoc (latticeSpanN h (m + n_off)), mul_assoc (Real.sqrt (2 * Real.pi))⁻¹, hexp]
        ring
      simp_rw [hterm, tsum_mul_left]
      exact mul_div_mul_left _ _ (mul_pos (Real.exp_pos _) (latticeSpanN_pos hh (hm_ge1 m))).ne'
  let M : ℕ → ℝ := fun m ↦ |β * t₀| * Real.sqrt (m + n_off) / 2
  have hM_atTop : Tendsto M atTop atTop := by
    have hc : 0 < |β * t₀| / 2 := div_pos (abs_pos.mpr (mul_ne_zero hβ_pos.ne' ht₀_ne)) two_pos
    have hsq : Tendsto (fun m : ℕ ↦ Real.sqrt (m + n_off)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat n_off)) |>.congr fun m ↦ by
        simp [Real.sqrt_eq_rpow]
    exact (hsq.const_mul_atTop hc).congr fun m ↦ by dsimp only [M]; ring
  have hQ_tail_lim : Tendsto (fun m : ℕ ↦ ∑' k : ℤ,
      Set.indicator {k : ℤ | M m ≤ |latticePoint a h (m + n_off) k|} (Q_prob m) k) atTop (𝓝 0) := by
    have hev_Q : ∀ᶠ m : ℕ in atTop, 1 / 2 ≤ quantizedGaussianMassSum a h (m + n_off) :=
      ((tendsto_quantizedGaussianMassSum_one a hh).comp (tendsto_add_atTop_nat n_off)).eventually
        (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    have hgauss_tail : Tendsto (fun m : ℕ ↦ 2 * ((2 * Real.exp (-(M m ^ 2 / 2))) +
        2 * latticeSpanN h (m + n_off) * stdGaussianPDF (M m))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ Real.exp (-(M m ^ 2 / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp ((Tendsto.const_mul_atTop_of_neg
          (neg_lt_zero.mpr (by norm_num : (0 : ℝ) < 1 / 2))
          (tendsto_pow_atTop two_ne_zero)).comp hM_atTop |>.congr fun m ↦ by dsimp; ring)
      have h2 : Tendsto (fun m : ℕ ↦ latticeSpanN h (m + n_off)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun m : ℕ ↦ h * (Real.sqrt (m + n_off))⁻¹) atTop (𝓝 0) := by
          simpa using ((tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop
            (by norm_num : (0 : ℝ) < 1 / 2)).comp (tendsto_natCast_atTop_atTop.comp
              (tendsto_add_atTop_nat n_off)))).congr fun m ↦ by
            simp [Real.sqrt_eq_rpow]).const_mul h
        exact hinv.congr fun m ↦ by rw [latticeSpanN_def, div_eq_mul_inv]; push_cast; rfl
      have h3 : Tendsto (fun m : ℕ ↦ stdGaussianPDF (M m)) atTop (𝓝 0) := by
        simpa [stdGaussianPDF_eq] using h1.const_mul (Real.sqrt (2 * Real.pi))⁻¹
      simpa using ((h1.const_mul 2).add ((h2.const_mul 2).mul h3)).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgauss_tail
      (Eventually.of_forall fun m ↦ tsum_nonneg fun k ↦ Set.indicator_nonneg (fun j _ ↦ by
        rw [hQ_prob_eq m j]
        exact div_nonneg (stdGaussianPDF_nonneg _)
          (tsum_nonneg fun _ ↦ stdGaussianPDF_nonneg _)) k) ?_
    filter_upwards [hev_Q, hM_atTop.eventually_gt_atTop 0] with m hQ_ge hM_pos
    have hM_sqrt0 : Real.sqrt (0 : ℕ) < M m := by simpa using hM_pos
    have htail := abs_tsum_abs_pow_mul_quantizedGaussianWeight_tail_le a hh (hm_ge1 m)
      (ℓ := 0) hM_sqrt0
    have hint_full : Integrable stdGaussianPDF := by
      rw [show stdGaussianPDF = gaussianPDFReal 0 1 from funext stdGaussianPDF_def]
      exact integrable_gaussianPDFReal 0 1
    have hIic : ∫ x in Set.Iic (-M m), stdGaussianPDF x =
        ∫ x in Set.Ici (M m), stdGaussianPDF x := by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
        ← integral_neg_eq_self]
      congr 1; ext x
      by_cases hx : M m ≤ x
      · have hx' : -x ≤ -M m := by linarith
        simp [Set.indicator_of_mem, Set.mem_Iic.mpr hx', Set.mem_Ici.mpr hx]
      · have hx' : ¬ (-x ≤ -M m) := by linarith
        simp [Set.indicator_of_notMem, hx, hx']
    have hint_sym : ∫ x in {x : ℝ | M m ≤ |x|}, stdGaussianPDF x =
        2 * ∫ x in Set.Ici (M m), stdGaussianPDF x := by
      have hset : {x : ℝ | M m ≤ |x|} = Set.Iic (-M m) ∪ Set.Ici (M m) := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
        exact ⟨fun h ↦ h.elim Or.inr (fun h' ↦ Or.inl (by linarith)),
          fun h ↦ h.elim (fun h' ↦ Or.inr (by linarith)) Or.inl⟩
      have hdisj : Disjoint (Set.Iic (-M m)) (Set.Ici (M m)) := by
        rw [Set.disjoint_left]; intro x hx1 hx2; linarith [Set.mem_Iic.mp hx1, Set.mem_Ici.mp hx2]
      rw [hset, setIntegral_union hdisj measurableSet_Ici hint_full.integrableOn
        hint_full.integrableOn, hIic, two_mul]
    have hIci_le : ∫ x in Set.Ici (M m), stdGaussianPDF x ≤ Real.exp (-(M m ^ 2 / 2)) := by
      rw [← hIic]
      exact setIntegral_Iic_neg_stdGaussianPDF_le hM_pos.le
    have hq_tail_num : ∑' k : ℤ, Set.indicator {k : ℤ | M m ≤ |latticePoint a h (m + n_off) k|}
          (fun k ↦ quantizedGaussianWeight a h (m + n_off) k) k ≤
        2 * Real.exp (-(M m ^ 2 / 2)) + 2 * latticeSpanN h (m + n_off) * stdGaussianPDF (M m) := by
      have h1 := (abs_le.mp htail).2
      simp only [pow_zero, one_mul, mul_one] at h1
      rw [hint_sym] at h1
      linarith [hIci_le]
    have hq_eq_Q : ∑' k : ℤ, Set.indicator {k : ℤ | M m ≤ |latticePoint a h (m + n_off) k|}
          (Q_prob m) k =
        (∑' k : ℤ, Set.indicator {k : ℤ | M m ≤ |latticePoint a h (m + n_off) k|}
          (fun k ↦ quantizedGaussianWeight a h (m + n_off) k) k) /
          quantizedGaussianMassSum a h (m + n_off) := by
      rw [← tsum_div_const]
      refine tsum_congr fun k ↦ ?_
      by_cases hk : M m ≤ |latticePoint a h (m + n_off) k|
      · rw [Set.indicator_of_mem (by simpa using hk), Set.indicator_of_mem (by simpa using hk),
          hQ_prob_eq m k, quantizedGaussianMassSum_def]
        simp_rw [quantizedGaussianWeight_def]
        rw [tsum_mul_left, mul_div_mul_left _ _ (latticeSpanN_pos hh (hm_ge1 m)).ne']
      · rw [Set.indicator_of_notMem (by simpa using hk),
          Set.indicator_of_notMem (by simpa using hk), zero_div]
    rw [hq_eq_Q]
    have hrhs_nn : 0 ≤ 2 * Real.exp (-(M m ^ 2 / 2)) +
        2 * latticeSpanN h (m + n_off) * stdGaussianPDF (M m) :=
      add_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le)
        (mul_nonneg (mul_nonneg zero_le_two (latticeSpanN_pos hh (hm_ge1 m)).le)
          (stdGaussianPDF_nonneg _))
    calc (∑' k : ℤ, Set.indicator {k : ℤ | M m ≤ |latticePoint a h (m + n_off) k|}
            (fun k ↦ quantizedGaussianWeight a h (m + n_off) k) k) /
          quantizedGaussianMassSum a h (m + n_off)
        ≤ (2 * Real.exp (-(M m ^ 2 / 2)) + 2 * latticeSpanN h (m + n_off) * stdGaussianPDF (M m)) /
            (1 / 2) :=
          div_le_div₀ hrhs_nn hq_tail_num (by norm_num) hQ_ge
      _ = 2 * (2 * Real.exp (-(M m ^ 2 / 2)) +
            2 * latticeSpanN h (m + n_off) * stdGaussianPDF (M m)) := by ring
  have hQ_T_lim : Tendsto (fun m : ℕ ↦ ∑' k : ℤ,
      Set.indicator {k : ℤ | |latticePoint a h (m + n_off) k| < M m} (Q_prob m) k) atTop (𝓝 1) := by
    have hsplit_one : ∀ m : ℕ, (∑' k : ℤ,
          Set.indicator {k : ℤ | |latticePoint a h (m + n_off) k| < M m} (Q_prob m) k) =
        1 - ∑' k : ℤ, Set.indicator {k : ℤ | M m ≤ |latticePoint a h (m + n_off) k|}
          (Q_prob m) k := fun m ↦ by
      have hQ_s : Summable (Q_prob m) := (hq_sum m).div_const _
      have hQ_tot : ∑' k : ℤ, Q_prob m k = 1 := by
        dsimp only [Q_prob]
        rw [tsum_div_const, ← Real.rpow_mul (tsum_nonneg fun _ ↦
          Real.rpow_nonneg (abs_nonneg _) _), one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
        exact div_self (Real.rpow_pos_of_pos (hq_norm_pos m) β |>.trans_eq (by
          rw [← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
            one_div_mul_cancel hβ_pos.ne', Real.rpow_one])).ne'
      have hpt : ∀ k : ℤ, Q_prob m k =
          Set.indicator {k : ℤ | |latticePoint a h (m + n_off) k| < M m} (Q_prob m) k +
          Set.indicator {k : ℤ | M m ≤ |latticePoint a h (m + n_off) k|} (Q_prob m) k := fun k ↦ by
        by_cases hk : |latticePoint a h (m + n_off) k| < M m
        · rw [Set.indicator_of_mem hk, Set.indicator_of_notMem (by simp [not_le.mpr hk]), add_zero]
        · rw [Set.indicator_of_notMem hk, Set.indicator_of_mem (by simpa using not_lt.mp hk),
            zero_add]
      have hadd := (hQ_s.indicator {k : ℤ | |latticePoint a h (m + n_off) k| < M m}).tsum_add
        (hQ_s.indicator {k : ℤ | M m ≤ |latticePoint a h (m + n_off) k|})
      rw [← tsum_congr hpt, hQ_tot] at hadd
      linarith
    simpa [hsplit_one] using tendsto_const_nhds.sub hQ_tail_lim
  have hG_T_lim : Tendsto (fun m : ℕ ↦ ∑' k : ℤ,
      Set.indicator {k : ℤ | |latticePoint a h (m + n_off) k| < M m} (G_prob m) k) atTop (𝓝 0) := by
    have hev_Q : ∀ᶠ m : ℕ in atTop,
        1 / 2 ≤ latticeSpanN h (m + n_off) * ∑' j : ℤ,
          stdGaussianPDF (latticePoint a h (m + n_off) j + β * t₀ * Real.sqrt (m + n_off)) := by
      have hlim := ((tendsto_shifted_quantizedGaussianSum_div (a := a) hh β t₀).comp
        (tendsto_add_atTop_nat n_off)).eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
      filter_upwards [hlim] with m hm
      dsimp only [Function.comp_apply] at hm
      push_cast at hm
      have hrew := shifted_quantizedGaussianSum_eq (a := a) (h := h) (n := m + n_off) β t₀
      push_cast at hrew
      rwa [hrew, mul_div_cancel_left₀ _ (Real.exp_pos _).ne'] at hm
    have hgauss_tail : Tendsto (fun m : ℕ ↦ 2 * ((2 * Real.exp (-(M m ^ 2 / 2))) +
        2 * latticeSpanN h (m + n_off) * stdGaussianPDF (M m))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ Real.exp (-(M m ^ 2 / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp ((Tendsto.const_mul_atTop_of_neg
          (neg_lt_zero.mpr (by norm_num : (0 : ℝ) < 1 / 2))
          (tendsto_pow_atTop two_ne_zero)).comp hM_atTop |>.congr fun m ↦ by dsimp; ring)
      have h2 : Tendsto (fun m : ℕ ↦ latticeSpanN h (m + n_off)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun m : ℕ ↦ h * (Real.sqrt (m + n_off))⁻¹) atTop (𝓝 0) := by
          simpa using ((tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop
            (by norm_num : (0 : ℝ) < 1 / 2)).comp (tendsto_natCast_atTop_atTop.comp
              (tendsto_add_atTop_nat n_off)))).congr fun m ↦ by
            simp [Real.sqrt_eq_rpow]).const_mul h
        exact hinv.congr fun m ↦ by rw [latticeSpanN_def, div_eq_mul_inv]; push_cast; rfl
      have h3 : Tendsto (fun m : ℕ ↦ stdGaussianPDF (M m)) atTop (𝓝 0) := by
        simpa [stdGaussianPDF_eq] using h1.const_mul (Real.sqrt (2 * Real.pi))⁻¹
      simpa using ((h1.const_mul 2).add ((h2.const_mul 2).mul h3)).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgauss_tail
      (Eventually.of_forall fun m ↦ tsum_nonneg fun k ↦ Set.indicator_nonneg (fun j _ ↦ by
        rw [hG_prob_eq m j]
        exact div_nonneg (stdGaussianPDF_nonneg _)
          (tsum_nonneg fun _ ↦ stdGaussianPDF_nonneg _)) k) ?_
    filter_upwards [hev_Q, hM_atTop.eventually_gt_atTop 0] with m hQ_ge hM_pos
    have hpt_shift : ∀ k : ℤ,
        latticePoint a h (m + n_off) k + β * t₀ * Real.sqrt (m + n_off) =
          latticePoint (a + β * t₀) h (m + n_off) k := fun k ↦ by
      rw [latticePoint_def, latticePoint_def]
      push_cast
      have hsq_n : (Real.sqrt ((m + n_off : ℕ) : ℝ)) ^ 2 = ((m + n_off : ℕ) : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg _)
      push_cast at hsq_n
      have hn_pos : (0 : ℝ) < ((m + n_off : ℕ) : ℝ) := Nat.cast_pos.mpr (hm_ge1 m)
      push_cast at hn_pos
      field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
      rw [hsq_n]; ring
    have hM_sqrt0 : Real.sqrt (0 : ℕ) < M m := by simpa using hM_pos
    have htail := abs_tsum_abs_pow_mul_quantizedGaussianWeight_tail_le (a + β * t₀) hh (hm_ge1 m)
      (ℓ := 0) hM_sqrt0
    have hint_full : Integrable stdGaussianPDF := by
      rw [show stdGaussianPDF = gaussianPDFReal 0 1 from funext stdGaussianPDF_def]
      exact integrable_gaussianPDFReal 0 1
    have hIic : ∫ x in Set.Iic (-M m), stdGaussianPDF x =
        ∫ x in Set.Ici (M m), stdGaussianPDF x := by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
        ← integral_neg_eq_self]
      congr 1; ext x
      by_cases hx : M m ≤ x
      · have hx' : -x ≤ -M m := by linarith
        simp [Set.indicator_of_mem, Set.mem_Iic.mpr hx', Set.mem_Ici.mpr hx]
      · have hx' : ¬ (-x ≤ -M m) := by linarith
        simp [Set.indicator_of_notMem, hx, hx']
    have hint_sym : ∫ x in {x : ℝ | M m ≤ |x|}, stdGaussianPDF x =
        2 * ∫ x in Set.Ici (M m), stdGaussianPDF x := by
      have hset : {x : ℝ | M m ≤ |x|} = Set.Iic (-M m) ∪ Set.Ici (M m) := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
        exact ⟨fun h ↦ h.elim Or.inr (fun h' ↦ Or.inl (by linarith)),
          fun h ↦ h.elim (fun h' ↦ Or.inr (by linarith)) Or.inl⟩
      have hdisj : Disjoint (Set.Iic (-M m)) (Set.Ici (M m)) := by
        rw [Set.disjoint_left]; intro x hx1 hx2; linarith [Set.mem_Iic.mp hx1, Set.mem_Ici.mp hx2]
      rw [hset, setIntegral_union hdisj measurableSet_Ici hint_full.integrableOn
        hint_full.integrableOn, hIic, two_mul]
    have hIci_le : ∫ x in Set.Ici (M m), stdGaussianPDF x ≤ Real.exp (-(M m ^ 2 / 2)) := by
      rw [← hIic]
      exact setIntegral_Iic_neg_stdGaussianPDF_le hM_pos.le
    have hq_tail_num : ∑' k : ℤ,
          Set.indicator {k : ℤ | M m ≤ |latticePoint (a + β * t₀) h (m + n_off) k|}
            (fun k ↦ quantizedGaussianWeight (a + β * t₀) h (m + n_off) k) k ≤
        2 * Real.exp (-(M m ^ 2 / 2)) + 2 * latticeSpanN h (m + n_off) * stdGaussianPDF (M m) := by
      have h1 := (abs_le.mp htail).2
      simp only [pow_zero, one_mul, mul_one] at h1
      rw [hint_sym] at h1
      linarith [hIci_le]
    have hT_sub : {k : ℤ | |latticePoint a h (m + n_off) k| < M m} ⊆
        {k : ℤ | M m ≤ |latticePoint (a + β * t₀) h (m + n_off) k|} := fun k hk ↦ by
      have hk' : |latticePoint a h (m + n_off) k| < M m := hk
      have htri : |β * t₀ * Real.sqrt (m + n_off)| - |latticePoint a h (m + n_off) k| ≤
          |latticePoint a h (m + n_off) k + β * t₀ * Real.sqrt (m + n_off)| := by
        simpa [sub_neg_eq_add, abs_neg, add_comm] using
          abs_sub_abs_le_abs_sub (β * t₀ * Real.sqrt (m + n_off)) (-latticePoint a h (m + n_off) k)
      have h2M : |β * t₀ * Real.sqrt (m + n_off)| = 2 * M m := by
        dsimp only [M]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; ring
      change M m ≤ |latticePoint (a + β * t₀) h (m + n_off) k|
      rw [← hpt_shift k]
      linarith
    have hG_le_tail : ∑' k : ℤ, Set.indicator {k : ℤ | |latticePoint a h (m + n_off) k| < M m}
          (G_prob m) k ≤
        (∑' k : ℤ, Set.indicator {k : ℤ | M m ≤ |latticePoint (a + β * t₀) h (m + n_off) k|}
          (fun k ↦ quantizedGaussianWeight (a + β * t₀) h (m + n_off) k) k) /
          (latticeSpanN h (m + n_off) * ∑' j : ℤ,
            stdGaussianPDF (latticePoint a h (m + n_off) j + β * t₀ * Real.sqrt (m + n_off))) := by
      have hsum_G : Summable (G_prob m) :=
        (hg_sum m).div_const (((∑' j : ℤ, |g_seq m j| ^ β) ^ (1 / β)) ^ β)
      have hsum_rhs : Summable (fun k : ℤ ↦
          Set.indicator {k : ℤ | M m ≤ |latticePoint (a + β * t₀) h (m + n_off) k|}
            (fun k ↦ quantizedGaussianWeight (a + β * t₀) h (m + n_off) k) k /
            (latticeSpanN h (m + n_off) * ∑' j : ℤ,
              stdGaussianPDF (latticePoint a h (m + n_off) j + β * t₀ * Real.sqrt (m + n_off)))) :=
        ((summable_quantizedGaussianWeight (a := a + β * t₀) hh (hm_ge1 m)).indicator _).div_const _
      rw [← tsum_div_const]
      refine (hsum_G.indicator _).tsum_le_tsum (fun k ↦ ?_) hsum_rhs
      by_cases hk : |latticePoint a h (m + n_off) k| < M m
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem (hT_sub hk), hG_prob_eq m k,
          quantizedGaussianWeight_def, hpt_shift k,
          mul_div_mul_left _ _ (latticeSpanN_pos hh (hm_ge1 m)).ne']
      · rw [Set.indicator_of_notMem hk]
        exact div_nonneg (Set.indicator_nonneg (fun j _ ↦
          quantizedGaussianWeight_nonneg hh.le (m + n_off) j) k) (by positivity)
    have hrhs_nn : 0 ≤ 2 * Real.exp (-(M m ^ 2 / 2)) +
        2 * latticeSpanN h (m + n_off) * stdGaussianPDF (M m) :=
      add_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le)
        (mul_nonneg (mul_nonneg zero_le_two (latticeSpanN_pos hh (hm_ge1 m)).le)
          (stdGaussianPDF_nonneg _))
    exact hG_le_tail.trans (div_le_div₀ hrhs_nn hq_tail_num (by norm_num) hQ_ge |>.trans_eq
      (by ring))
  have hQ_sub_G_ge : Tendsto (fun m : ℕ ↦
      (∑' k : ℤ, Set.indicator {k : ℤ | |latticePoint a h (m + n_off) k| < M m} (Q_prob m) k) -
      (∑' k : ℤ, Set.indicator {k : ℤ | |latticePoint a h (m + n_off) k| < M m} (G_prob m) k))
      atTop (𝓝 1) := by
    simpa using hQ_T_lim.sub hG_T_lim
  have hcontra : Tendsto (fun m : ℕ ↦
      (∑' k : ℤ, Set.indicator {k : ℤ | |latticePoint a h (m + n_off) k| < M m} (Q_prob m) k) -
      (∑' k : ℤ, Set.indicator {k : ℤ | |latticePoint a h (m + n_off) k| < M m} (G_prob m) k))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQG_tv
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun m ↦ ?_))
    rw [Real.norm_eq_abs]
    have hsum_Q : Summable (Q_prob m) := (hq_sum m).div_const _
    have hsum_G : Summable (G_prob m) := (hg_sum m).div_const _
    have hsub : (∑' k : ℤ, Set.indicator {k : ℤ | |latticePoint a h (m + n_off) k| < M m}
          (Q_prob m) k) -
        (∑' k : ℤ, Set.indicator {k : ℤ | |latticePoint a h (m + n_off) k| < M m}
          (G_prob m) k) =
        ∑' k : ℤ, Set.indicator {k : ℤ | |latticePoint a h (m + n_off) k| < M m}
          (fun k ↦ Q_prob m k - G_prob m k) k := by
      rw [← (hsum_Q.indicator _).tsum_sub (hsum_G.indicator _)]
      refine tsum_congr fun k ↦ ?_
      by_cases hk : |latticePoint a h (m + n_off) k| < M m <;> simp [hk]
    rw [hsub]
    have hdiff_sum : Summable fun k : ℤ ↦ |Q_prob m k - G_prob m k| := (hsum_Q.sub hsum_G).abs
    calc |∑' k : ℤ, Set.indicator {k : ℤ | |latticePoint a h (m + n_off) k| < M m}
            (fun k ↦ Q_prob m k - G_prob m k) k|
        ≤ ∑' k : ℤ, |Set.indicator {k : ℤ | |latticePoint a h (m + n_off) k| < M m}
            (fun k ↦ Q_prob m k - G_prob m k) k| := by
          simpa only [Real.norm_eq_abs] using
            norm_tsum_le_tsum_norm (((hsum_Q.sub hsum_G).indicator _).norm)
      _ ≤ ∑' k : ℤ, |Q_prob m k - G_prob m k| :=
          ((hsum_Q.sub hsum_G).indicator _).abs.tsum_le_tsum (fun k ↦ by
            by_cases hk : |latticePoint a h (m + n_off) k| < M m
            · rw [Set.indicator_of_mem hk]
            · rw [Set.indicator_of_notMem hk, abs_zero]; exact abs_nonneg _) hdiff_sum
  exact one_ne_zero (tendsto_nhds_unique hQ_sub_G_ge hcontra)

/-! ### 2. Main Finite-Order Rényi and Relative Tsallis Entropy CLT (`thm:main`) -/

/-- **Finite-order lattice Rényi CLT (`thm:main`)**: for `1 < α`, `β = α / (α - 1)`, and i.i.d.
lattice random variables `X` with zero mean, unit variance, and maximal span `h > 0`,
`D_α(S_n ‖ Z_n) → 0` as `n → ∞` if and only if:
1. `D_α(S_{n₀} ‖ Z_{n₀}) < ∞` for some `n₀ ≥ 1`; and
2. `mgf id μ t < exp(β t^2 / 2)` for all `t ≠ 0`. -/
theorem thm_main {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1))
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hmax : IsMaximalLatticeSpan μ a h)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    Tendsto (fun n : ℕ ↦ renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
      (quantizedGaussianMeasure a h n)) atTop (𝓝 0) ↔
    (∃ n₀ : ℕ, 1 ≤ n₀ ∧
      renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
        (quantizedGaussianMeasure a h n₀) < ⊤) ∧
    (∀ t : ℝ, t ≠ 0 → mgf id μ t < Real.exp (β * t ^ 2 / 2)) := by
  constructor
  · intro h_tend
    exact strict_subGaussian_of_tendsto_renyiDiv_zero hα hβ h_indep hX h_law hmax.isLatticeLaw
      h_tend
  · rintro ⟨⟨n₀, hn₀, hdiv⟩, h_subG⟩
    exact tendsto_renyiDiv_normalizedSumLaw_zero_of_subGaussian hα hβ hn₀ h_indep hX h_law hmax
      hmean hvar hdiv h_subG

/-- **Finite-order lattice Rényi CLT with arbitrary-order expansion (`thm:main`)**: strengthens
`thm_main` with the asymptotic expansion
`(D_α(S_n ‖ Z_n)).toReal = (α - 1)⁻¹ ∑_{j=1}^{⌊s/2 - 1⌋} c_j n^(-j) + o(n^{-(s-2)/2})` for all
integers `s ≥ 3`, where each `c_j = renyiLogExpansionCoeff μ α j` is an explicit multivariate
polynomial in the cumulants of `μ`. -/
theorem thm_main_expansion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1))
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hmax : IsMaximalLatticeSpan μ a h)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    (Tendsto (fun n : ℕ ↦ renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
      (quantizedGaussianMeasure a h n)) atTop (𝓝 0) ↔
    (∃ n₀ : ℕ, 1 ≤ n₀ ∧
      renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
        (quantizedGaussianMeasure a h n₀) < ⊤) ∧
    (∀ t : ℝ, t ≠ 0 → mgf id μ t < Real.exp (β * t ^ 2 / 2))) ∧
    ((∃ n₀ : ℕ, 1 ≤ n₀ ∧
      renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
        (quantizedGaussianMeasure a h n₀) < ⊤) ∧
    (∀ t : ℝ, t ≠ 0 → mgf id μ t < Real.exp (β * t ^ 2 / 2)) →
    ∀ s : ℕ, 3 ≤ s →
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
        |(renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
            (quantizedGaussianMeasure a h n)).toReal -
          (α - 1)⁻¹ * ∑ j ∈ Finset.Icc 1 ((s - 2) / 2),
            renyiLogExpansionCoeff μ α j * (n : ℝ) ^ (-(j : ℤ))|) atTop (𝓝 0)) ∧
    (∀ j : ℕ, ∃ Q : MvPolynomial (Fin (2 * j + 3)) ℝ, ∀ ν : Measure ℝ,
      renyiLogExpansionCoeff ν α j =
        MvPolynomial.eval (fun i : Fin (2 * j + 3) ↦ measureMomentCumulant ν i) Q) := by
  refine ⟨thm_main hα hβ h_indep hX h_law hmax hmean hvar, ?_, fun j ↦ ?_⟩
  · rintro ⟨⟨n₀, hn₀, hdiv⟩, h_subG⟩ s hs
    exact renyiDiv_asymptotic_expansion hα hβ hn₀ h_indep hX h_law hmax hmean hvar hdiv h_subG hs
  · obtain ⟨Q, hQ⟩ := exists_mvPolynomial_cumulantLogExpansionCoeff α j
    exact ⟨Q, fun ν ↦ by rw [renyiLogExpansionCoeff_def, hQ]⟩

/-- **Relative Tsallis entropy finite-order CLT (`Renyi_CLT.tex` lines 361--363)**: under the
standing hypotheses of `thm_main`, `T_α(S_n ‖ Z_n) → 0` as `n → ∞` if and only if
`D_α(S_{n₀} ‖ Z_{n₀}) < ∞` for some `n₀ ≥ 1` and `mgf id μ t < exp(β t^2 / 2)` for all `t ≠ 0`. -/
theorem thm_main_tsallis {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1))
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hmax : IsMaximalLatticeSpan μ a h)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    Tendsto (fun n : ℕ ↦ tsallisRelEntropy (ENNReal.ofReal α) (normalizedSumLaw P X n)
      (quantizedGaussianMeasure a h n)) atTop (𝓝 0) ↔
    (∃ n₀ : ℕ, 1 ≤ n₀ ∧
      renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
        (quantizedGaussianMeasure a h n₀) < ⊤) ∧
    (∀ t : ℝ, t ≠ 0 → mgf id μ t < Real.exp (β * t ^ 2 / 2)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hh : 0 < h := hmax.isLatticeLaw.pos_span
  have : ∀ n : ℕ, IsProbabilityMeasure (normalizedSumLaw P X (n + 1)) := fun n ↦
    isProbabilityMeasure_normalizedSumLaw hX (n + 1)
  have : ∀ n : ℕ, IsProbabilityMeasure (quantizedGaussianMeasure a h (n + 1)) := fun n ↦
    isProbabilityMeasure_quantizedGaussianMeasure hh (Nat.succ_pos n)
  have hts_equiv :
      Tendsto (fun n : ℕ ↦ tsallisRelEntropy (ENNReal.ofReal α) (normalizedSumLaw P X n)
        (quantizedGaussianMeasure a h n)) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ ↦ renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
        (quantizedGaussianMeasure a h n)) atTop (𝓝 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1,
      ← Filter.tendsto_add_atTop_iff_nat (f := fun n ↦
        renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n)) 1]
    exact tendsto_tsallisRelEntropy_zero_iff
      (fun n ↦ normalizedSumLaw P X (n + 1))
      (fun n ↦ quantizedGaussianMeasure a h (n + 1))
      (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hα))
  exact hts_equiv.trans (thm_main hα hβ h_indep hX h_law hmax hmean hvar)

end Papers.arxiv_2608_16144
