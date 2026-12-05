module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, "Can we further improve the
   central limit theorem for stationary $\rho$-mixing sequences $?$", arXiv:2609.04638,
   https://arxiv.org/abs/2609.04638. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04638.PeligradBounds
public import Papers.arxiv_2609_04638.FourthMomentCorollary
public import Papers.arxiv_2609_04638.TruncationMoments
public import PaperLib.Statistics.TimeSeries.RhoMixingCLT
public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
Copyright (c) 2026 Muneya Matsui (original LaTeX source, `arXiv:2609.04638`, CC BY 4.0)
and the Formal Papers contributors (Lean 4 formalization).
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0).
See `SOURCE_LICENSE.txt`.

# Truncation Uniform Integrability and Summable Dyadic $\rho$-Mixing CLT (`arXiv:2609.04638`)

This module proves the $L^2$ truncation-splitting uniform integrability criterion
(`uniformIntegrable_sq_of_trunc_split`) and deduces Ibragimov's central limit theorem under
summable dyadic $\rho$-mixing coefficients $\sum_{i=0}^\infty \rho(2^i) < \infty$
(`tendstoInDistribution_of_summable_dyadic_rho`, part `(ii)` of Theorem 1.1 /
`\label{thm:Ibragimov}`) of Muneya Matsui, *"Can we further improve the central limit theorem for
stationary $\rho$-mixing sequences $?$"*, `arXiv:2609.04638` (`v1`). All results are proved under
the standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2609_04638

section TruncationUniformIntegrability

private lemma indicator_sq_add_le {C x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (if C ≤ (x + y) ^ 2 then (x + y) ^ 2 else 0) ≤
      2 * (if C / 4 ≤ x ^ 2 then x ^ 2 else 0) + 4 * y ^ 2 := by
  split_ifs with h1 h2
  · nlinarith [sq_nonneg (x - y), sq_nonneg y]
  · have hxy : x < y := by
      by_contra hle
      push Not at hle
      have : (x + y) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
      linarith
    nlinarith [sq_nonneg x]
  · positivity
  · positivity

private lemma indicator_sq_le_rpow_of_four_le {C x δ' : ℝ}
    (hC : 4 ≤ C) (hx : 0 ≤ x) (hδ' : 0 < δ') :
    (if C / 4 ≤ x ^ 2 then x ^ 2 else 0) ≤
      (C / 4) ^ (-(δ' / 2)) * x ^ (2 + δ') := by
  split_ifs with h
  · have hC4 : 1 ≤ C / 4 := by linarith
    have hx_pos : 0 < x := by
      rcases eq_or_lt_of_le hx with rfl | hpos
      · exfalso; linarith
      · exact hpos
    have hpow : (C / 4) ^ (δ' / 2) ≤ x ^ δ' := by
      have h1 : (C / 4) ^ (δ' / 2) ≤ (x ^ 2) ^ (δ' / 2) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)
      refine h1.trans_eq ?_
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
      congr 1; ring
    have hinv : (C / 4) ^ (-(δ' / 2)) * (C / 4) ^ (δ' / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
    have hadd : x ^ δ' * x ^ 2 = x ^ (2 + δ') := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx_pos]
      congr 1; ring
    calc
      x ^ 2 = ((C / 4) ^ (-(δ' / 2)) * (C / 4) ^ (δ' / 2)) * x ^ 2 := by rw [hinv, one_mul]
      _ = (C / 4) ^ (-(δ' / 2)) * ((C / 4) ^ (δ' / 2) * x ^ 2) := by ring
      _ ≤ (C / 4) ^ (-(δ' / 2)) * (x ^ δ' * x ^ 2) := by gcongr
      _ = (C / 4) ^ (-(δ' / 2)) * x ^ (2 + δ') := by rw [hadd]
  · exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hx _)

private lemma integral_partialSum_truncProcRight_sq {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) (B : ℝ) (m : ℕ) :
    ∫ ω, partialSum (truncProcRight X μ B) m ω ^ 2 ∂μ =
      sigma (truncProcRight X μ B) μ m ^ 2 := by
  let Z : ℤ → Ω → ℝ := truncProcRight X μ B
  have hZ_meas := truncProcRight_measurable hX B
  have hZ_stat := truncProcRight_stationary hX B
  have hZ_mean := truncProcRight_mean_zero hX B
  have hZ_mem2 := truncProcRight_memLp_two hX B
  have hSm_mem : MemLp (partialSum Z m) 2 μ := memLp_shiftedPartialSum hZ_meas hZ_stat hZ_mem2 0 m
  have hSm_mean : ∫ ω, partialSum Z m ω ∂μ = 0 := by
    simpa [partialSum_apply] using
      integral_shiftedPartialSum_eq_zero hZ_meas hZ_stat hZ_mem2 hZ_mean 0 m
  rw [sq_sigma, variance_eq_sub hSm_mem, hSm_mean]
  simp [Z]

private lemma eLpNorm_indicator_norm_ge_mono {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {C₁ C₂ : ℝ≥0} (hC : C₁ ≤ C₂) :
    eLpNorm ({ω | C₂ ≤ ‖f ω‖₊}.indicator f) 1 μ ≤
      eLpNorm ({ω | C₁ ≤ ‖f ω‖₊}.indicator f) 1 μ := by
  refine eLpNorm_mono_eNorm ?_ fun ω ↦ ?_
  · exact hf.indicator₀ (nullMeasurableSet_le aemeasurable_const hf.nnNorm.aemeasurable)
  · simp only [eNorm_indicator_eq_indicator_eNorm]
    exact Set.indicator_le_indicator_of_subset
      (fun _ hx ↦ hC.trans hx) (fun _ ↦ zero_le) ω

/-- General truncation-splitting uniform integrability criterion: if for every $\varepsilon > 0$
eventually the right-truncated partial sums satisfy $\sigma_{n,2}^2(B_n) \le \varepsilon \sigma_n^2$
while the normalized left-truncated partial sums have uniformly bounded $(2+\delta')$-th moments,
then $\bigl((S_n / \sigma_n)^2\bigr)_{n \ge 1}$ is uniformly integrable in $L^1(\mu)$. -/
theorem uniformIntegrable_sq_of_trunc_split {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {δ' : ℝ} (hδ' : 0 < δ')
    (hsplit : ∀ ε : ℝ, 0 < ε →
      ∃ (N₁ : ℕ) (B : ℕ → ℝ) (K : ℝ), 0 ≤ K ∧
        (∀ n : ℕ, N₁ ≤ n → 1 ≤ n → 0 ≤ B n) ∧
        (∀ n : ℕ, N₁ ≤ n → 1 ≤ n →
          sigma (truncProcRight X μ (B n)) μ n ^ 2 ≤ ε * sigma X μ n ^ 2) ∧
        (∀ n : ℕ, N₁ ≤ n → 1 ≤ n →
          ∫ ω, |partialSum (truncProcLeft X μ (B n)) n ω / sigma X μ n| ^ (2 + δ') ∂μ ≤ K)) :
    UniformIntegrable (fun n : ℕ ↦ fun ω ↦
      (partialSum X (n + 1) ω / partialSumStd X μ (n + 1)) ^ 2) 1 μ := by
  let f : ℕ → Ω → ℝ := fun n ω ↦ (partialSum X (n + 1) ω / partialSumStd X μ (n + 1)) ^ 2
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦
    ((measurable_shiftedPartialSum hX.measurable 0 (n + 1)).div_const _).pow_const 2
  refine MeasureTheory.uniformIntegrable_of (hp := le_rfl) (hp' := ENNReal.one_ne_top)
    (fun n ↦ (hf_meas n).aestronglyMeasurable) fun ε_enn hε_enn ↦ ?_
  have hmin_pos : 0 < min ε_enn 1 := lt_min hε_enn one_pos
  have hmin_ne_top : min ε_enn 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  let ε_r : ℝ := (min ε_enn 1).toReal
  have hε_r_pos : 0 < ε_r := ENNReal.toReal_pos hmin_pos.ne' hmin_ne_top
  have hε_r_le : ENNReal.ofReal ε_r ≤ ε_enn :=
    (ENNReal.ofReal_toReal hmin_ne_top).symm ▸ min_le_left _ _
  obtain ⟨N₁, B, K, hK_nn, hB_nn, hR_var, hL_mom⟩ := hsplit (ε_r / 8) (by positivity)
  let M₀ : ℝ := max 1 (4 * K / ε_r)
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le hM₀_ge1
  let C_tail_r : ℝ := 4 * M₀ ^ (2 / δ')
  have hC_tail_ge4 : 4 ≤ C_tail_r := by
    have : 1 ≤ M₀ ^ (2 / δ') := Real.one_le_rpow hM₀_ge1 (by positivity)
    dsimp only [C_tail_r]; linarith
  let C_tail : ℝ≥0 := ⟨C_tail_r, by linarith⟩
  have hrpow_inv : (C_tail_r / 4) ^ (-(δ' / 2)) = M₀⁻¹ := by
    dsimp only [C_tail_r]
    rw [mul_div_cancel_left₀ _ (by norm_num), ← Real.rpow_mul hM₀_pos.le,
      show (2 / δ') * (-(δ' / 2)) = (-1 : ℝ) by field_simp [hδ'.ne'], Real.rpow_neg_one]
  have hC_tail_K : 2 * (C_tail_r / 4) ^ (-(δ' / 2)) * K ≤ ε_r / 2 := by
    rw [hrpow_inv]
    have hle : 4 * K / ε_r ≤ M₀ := le_max_right _ _
    have h1 : 2 * K ≤ (ε_r / 2) * M₀ := by rw [div_le_iff₀ hε_r_pos] at hle; linarith
    calc
      2 * M₀⁻¹ * K = (2 * K) * M₀⁻¹ := by ring
      _ ≤ ((ε_r / 2) * M₀) * M₀⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hM₀_pos.le)
      _ = ε_r / 2 := by rw [mul_assoc, mul_inv_cancel₀ hM₀_pos.ne', mul_one]
  have hf_mem1 : ∀ n : ℕ, MemLp (f n) 1 μ := fun n ↦ by
    have hg_mem2 :
        MemLp (fun ω ↦ (partialSumStd X μ (n + 1))⁻¹ • partialSum X (n + 1) ω) 2 μ := by
      have hsm : (fun ω ↦ (partialSumStd X μ (n + 1))⁻¹ • partialSum X (n + 1) ω) =
          (partialSumStd X μ (n + 1))⁻¹ • shiftedPartialSum X 0 (n + 1) := by
        ext ω; simp [partialSum_apply]
      rw [hsm]
      exact (memLp_shiftedPartialSum hX.measurable hX.stationary hX.memLp_two 0
        (n + 1)).const_smul _
    have hg_sq : Integrable
        (fun ω ↦ ((partialSumStd X μ (n + 1))⁻¹ • partialSum X (n + 1) ω) ^ 2) μ :=
      (memLp_two_iff_integrable_sq hg_mem2.aestronglyMeasurable).mp hg_mem2
    rw [memLp_one_iff_integrable]
    refine hg_sq.congr (.of_forall fun ω ↦ ?_)
    simp [f, smul_eq_mul, div_eq_inv_mul]
  let c_pref : ℕ → ℝ≥0 := fun n ↦
    ((hf_mem1 n).eLpNorm_indicator_norm_ge_pos_le hε_enn).choose.toNNReal
  have hc_pref_spec : ∀ n : ℕ,
      eLpNorm ({ω | c_pref n ≤ ‖f n ω‖₊}.indicator (f n)) 1 μ ≤ ε_enn := by
    intro n
    have hspec := ((hf_mem1 n).eLpNorm_indicator_norm_ge_pos_le hε_enn).choose_spec
    have hpos : 0 < ((hf_mem1 n).eLpNorm_indicator_norm_ge_pos_le hε_enn).choose := hspec.1
    have hset : {ω | c_pref n ≤ ‖f n ω‖₊} =
        {ω | ((hf_mem1 n).eLpNorm_indicator_norm_ge_pos_le hε_enn).choose ≤ ‖f n ω‖₊} := by
      ext ω
      simp only [Set.mem_ofPred_eq, c_pref, ← NNReal.coe_le_coe,
        Real.coe_toNNReal _ hpos.le]
    rw [hset]
    exact hspec.2
  let C_pref : ℝ≥0 := (Finset.range N₁).sup c_pref
  let C_tot : ℝ≥0 := max C_tail C_pref
  refine ⟨C_tot, fun n ↦ ?_⟩
  by_cases hn : n < N₁
  · have hc_le : c_pref n ≤ C_tot :=
      (Finset.le_sup (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    exact (eLpNorm_indicator_norm_ge_mono (hf_meas n).aestronglyMeasurable hc_le).trans
      (hc_pref_spec n)
  · have hN₁_n : N₁ ≤ n := Nat.le_of_not_lt hn
    let m : ℕ := n + 1
    have hN₁_m : N₁ ≤ m := Nat.le_succ_of_le hN₁_n
    have hm1 : 1 ≤ m := Nat.succ_pos n
    have hBm_nn : 0 ≤ B m := hB_nn m hN₁_m hm1
    have hsig_pos : 0 < sigma X μ m := hX.sigma_pos hm1
    have hCtail_le : C_tail ≤ C_tot := le_max_left _ _
    refine (eLpNorm_indicator_norm_ge_mono (hf_meas n).aestronglyMeasurable hCtail_le).trans ?_
    let a : Ω → ℝ := fun ω ↦ |partialSum (truncProcLeft X μ (B m)) m ω / sigma X μ m|
    let b : Ω → ℝ := fun ω ↦ |partialSum (truncProcRight X μ (B m)) m ω / sigma X μ m|
    let bound : Ω → ℝ := fun ω ↦
      2 * (C_tail_r / 4) ^ (-(δ' / 2)) * a ω ^ (2 + δ') + 4 * b ω ^ 2
    have ha_meas : Measurable a :=
      ((measurable_shiftedPartialSum (truncProcLeft_measurable hX (B m)) 0 m).div_const _).norm
    have hb_meas : Measurable b :=
      ((measurable_shiftedPartialSum (truncProcRight_measurable hX (B m)) 0 m).div_const _).norm
    have hbound_meas : Measurable bound :=
      ((ha_meas.pow_const _).const_mul _).add ((hb_meas.pow_const 2).const_mul 4)
    have hL_mem : MemLp (fun ω ↦ (sigma X μ m)⁻¹ • partialSum (truncProcLeft X μ (B m)) m ω)
        (ENNReal.ofReal (2 + δ')) μ := by
      have hsm : (fun ω ↦ (sigma X μ m)⁻¹ • partialSum (truncProcLeft X μ (B m)) m ω) =
          (sigma X μ m)⁻¹ • shiftedPartialSum (truncProcLeft X μ (B m)) 0 m := by
        ext ω; simp [partialSum_apply]
      rw [hsm]
      exact (memLp_shiftedPartialSum_of_stat (truncProcLeft_measurable hX (B m))
        (truncProcLeft_stationary hX (B m)) (truncProcLeft_memLp hX hBm_nn _) 0 m).const_smul _
    have ha_int : Integrable (fun ω ↦ a ω ^ (2 + δ')) μ := by
      have hint := hL_mem.integrable_norm_rpow'
      rw [ENNReal.toReal_ofReal (by positivity)] at hint
      refine hint.congr (.of_forall fun ω ↦ ?_)
      simp [a, smul_eq_mul, div_eq_inv_mul, Real.norm_eq_abs]
    have hR_mem2 : MemLp (fun ω ↦ (sigma X μ m)⁻¹ • partialSum (truncProcRight X μ (B m)) m ω)
        2 μ := by
      have hsm : (fun ω ↦ (sigma X μ m)⁻¹ • partialSum (truncProcRight X μ (B m)) m ω) =
          (sigma X μ m)⁻¹ • shiftedPartialSum (truncProcRight X μ (B m)) 0 m := by
        ext ω; simp [partialSum_apply]
      rw [hsm]
      exact (memLp_shiftedPartialSum (truncProcRight_measurable hX (B m))
        (truncProcRight_stationary hX (B m)) (truncProcRight_memLp_two hX (B m)) 0 m).const_smul _
    have hb_int : Integrable (fun ω ↦ b ω ^ 2) μ := by
      have hint := (memLp_two_iff_integrable_sq hR_mem2.aestronglyMeasurable).mp hR_mem2
      refine hint.congr (.of_forall fun ω ↦ ?_)
      simp [b, smul_eq_mul, div_eq_inv_mul, mul_pow, sq_abs]
    have hbound_int : Integrable bound μ := (ha_int.const_mul _).add (hb_int.const_mul 4)
    have hpt : ∀ ω, ‖{ω | C_tail ≤ ‖f n ω‖₊}.indicator (f n) ω‖ ≤ ‖bound ω‖ := by
      intro ω
      have hbound_nn : 0 ≤ bound ω := by
        dsimp only [bound]
        exact add_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))
            (Real.rpow_nonneg (abs_nonneg _) _))
          (mul_nonneg (by norm_num) (sq_nonneg _))
      have hfn_nn : 0 ≤ f n ω := sq_nonneg _
      have hind_nn : 0 ≤ {ω | C_tail ≤ ‖f n ω‖₊}.indicator (f n) ω :=
        Set.indicator_nonneg (fun _ _ ↦ hfn_nn) _
      rw [Real.norm_of_nonneg hind_nn, Real.norm_of_nonneg hbound_nn]
      have hsum : partialSum X m ω / sigma X μ m =
          partialSum (truncProcLeft X μ (B m)) m ω / sigma X μ m +
            partialSum (truncProcRight X μ (B m)) m ω / sigma X μ m := by
        rw [← add_div, partialSum_trunc_add hX (B m) m ω]
      have hfn_le_ab : f n ω ≤ (a ω + b ω) ^ 2 := by
        have hfn_eq : f n ω = (partialSum X m ω / sigma X μ m) ^ 2 := by
          dsimp only [f, m]; rw [sigma_def]
        rw [hfn_eq, ← sq_abs (partialSum X m ω / sigma X μ m)]
        have habs : |partialSum X m ω / sigma X μ m| ≤ a ω + b ω := by
          rw [hsum]; exact abs_add_le _ _
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hstep1 : {ω | C_tail ≤ ‖f n ω‖₊}.indicator (f n) ω ≤
          if C_tail_r ≤ (a ω + b ω) ^ 2 then (a ω + b ω) ^ 2 else 0 := by
        by_cases hmem : ω ∈ {ω | C_tail ≤ ‖f n ω‖₊}
        · rw [Set.indicator_of_mem hmem]
          have hCfn : C_tail_r ≤ f n ω := by
            have hC_eq : (C_tail : ℝ) = C_tail_r := rfl
            simpa only [Set.mem_ofPred_eq, ← NNReal.coe_le_coe, coe_nnNorm,
              Real.norm_of_nonneg hfn_nn, hC_eq] using hmem
          split_ifs with hcond
          · exact hfn_le_ab
          · exfalso; exact hcond (hCfn.trans hfn_le_ab)
        · rw [Set.indicator_of_notMem hmem]
          split_ifs <;> positivity
      have hstep2 := indicator_sq_add_le (C := C_tail_r) (abs_nonneg _) (abs_nonneg _)
        (x := partialSum (truncProcLeft X μ (B m)) m ω / sigma X μ m |> abs)
        (y := partialSum (truncProcRight X μ (B m)) m ω / sigma X μ m |> abs)
      have hstep3 := indicator_sq_le_rpow_of_four_le hC_tail_ge4 (abs_nonneg _) hδ'
        (x := partialSum (truncProcLeft X μ (B m)) m ω / sigma X μ m |> abs)
      dsimp only [bound, a, b] at *
      linarith
    have hind_meas : AEStronglyMeasurable ({ω | C_tail ≤ ‖f n ω‖₊}.indicator (f n)) μ :=
      (hf_meas n).aestronglyMeasurable.indicator
        (measurableSet_le measurable_const (hf_meas n).nnNorm)
    have hnorm_le : eLpNorm ({ω | C_tail ≤ ‖f n ω‖₊}.indicator (f n)) 1 μ ≤
        eLpNorm bound 1 μ :=
      eLpNorm_mono hind_meas hpt
    have hbound_eq : eLpNorm bound 1 μ = ENNReal.ofReal (∫ ω, bound ω ∂μ) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hbound_meas.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hbound_int]
      congr 1
      refine integral_congr_ae (.of_forall fun ω ↦ Real.norm_of_nonneg ?_)
      dsimp only [bound]
      exact add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))
          (Real.rpow_nonneg (abs_nonneg _) _))
        (mul_nonneg (by norm_num) (sq_nonneg _))
    have hb_sq_int : ∫ ω, b ω ^ 2 ∂μ ≤ ε_r / 8 := by
      have hrew : (fun ω ↦ b ω ^ 2) =
          fun ω ↦ (sigma X μ m ^ 2)⁻¹ * partialSum (truncProcRight X μ (B m)) m ω ^ 2 := by
        ext ω; simp [b, sq_abs, div_pow, inv_mul_eq_div]
      rw [hrew, integral_const_mul, integral_partialSum_truncProcRight_sq hX (B m) m,
        inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hsig_pos)]
      exact hR_var m hN₁_m hm1
    have hint_le : ∫ ω, bound ω ∂μ ≤ ε_r := by
      dsimp only [bound]
      rw [integral_add (ha_int.const_mul _) (hb_int.const_mul 4), integral_const_mul,
        integral_const_mul]
      have h1 : 2 * (C_tail_r / 4) ^ (-(δ' / 2)) * ∫ ω, a ω ^ (2 + δ') ∂μ ≤
          2 * (C_tail_r / 4) ^ (-(δ' / 2)) * K :=
        mul_le_mul_of_nonneg_left (hL_mom m hN₁_m hm1)
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))
      linarith [h1, hC_tail_K, hb_sq_int]
    exact hnorm_le.trans (hbound_eq ▸ (ENNReal.ofReal_le_ofReal hint_le).trans hε_r_le)

end TruncationUniformIntegrability

section SummableDyadicRhoCLT

private lemma std_add_le_clt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt Var[fun ω ↦ f ω + g ω; μ] ≤ Real.sqrt Var[f; μ] + Real.sqrt Var[g; μ] := by
  change Real.sqrt Var[f + g; μ] ≤ _
  have hcov : cov[f, g; μ] ≤ Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ] := by
    have h1 := (le_abs_self _).trans (abs_cov_le_rhoMixing_mul_sqrt_var (mA := ⊤) (mB := ⊤)
      (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) hf hg)
    have hrho := rhoMixing_le_one (⊤ : MeasurableSpace Ω) ⊤ μ
    calc
      cov[f, g; μ] ≤ rhoMixing (⊤ : MeasurableSpace Ω) ⊤ μ *
          Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ] := h1
      _ ≤ 1 * Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ] := by gcongr
      _ = Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ] := by rw [one_mul]
  have hsq : Var[f + g; μ] ≤ (Real.sqrt Var[f; μ] + Real.sqrt Var[g; μ]) ^ 2 := by
    rw [variance_add hf hg, add_sq, Real.sq_sqrt (variance_nonneg _ μ),
      Real.sq_sqrt (variance_nonneg _ μ)]
    linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma sigma_truncProcLeft_bounds {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) (B : ℝ) (n : ℕ)
    (hZ_le : sigma (truncProcRight X μ B) μ n ≤ (1 / 2) * sigma X μ n) :
    (1 / 2) * sigma X μ n ≤ sigma (truncProcLeft X μ B) μ n ∧
      sigma (truncProcLeft X μ B) μ n ≤ (3 / 2) * sigma X μ n := by
  let Y : ℤ → Ω → ℝ := truncProcLeft X μ B
  let Z : ℤ → Ω → ℝ := truncProcRight X μ B
  have hY_meas := truncProcLeft_measurable hX B
  have hY_stat := truncProcLeft_stationary hX B
  have hZ_meas := truncProcRight_measurable hX B
  have hZ_stat := truncProcRight_stationary hX B
  have hZ_mem2 := truncProcRight_memLp_two hX B
  have hYZ : Y 0 = X 0 - Z 0 := by
    ext ω; simp only [Pi.sub_apply]; linarith [truncProcLeft_add_truncProcRight hX B 0 ω]
  have hY_mem2 : MemLp (Y 0) 2 μ := hYZ ▸ hX.memLp_two.sub hZ_mem2
  have hXm := memLp_shiftedPartialSum hX.measurable hX.stationary hX.memLp_two 0 n
  have hYm := memLp_shiftedPartialSum hY_meas hY_stat hY_mem2 0 n
  have hZm := memLp_shiftedPartialSum hZ_meas hZ_stat hZ_mem2 0 n
  have hsplit1 : partialSum X n = fun ω ↦ partialSum Y n ω + partialSum Z n ω := by
    ext ω; exact (partialSum_trunc_add hX B n ω).symm
  have hsplit2 : partialSum Y n = fun ω ↦ partialSum X n ω + (-partialSum Z n) ω := by
    ext ω; simp only [Pi.neg_apply]; linarith [partialSum_trunc_add hX B n ω]
  have htri1 : sigma X μ n ≤ sigma Y μ n + sigma Z μ n := by
    simp only [sigma_def, partialSumStd_def, hsplit1]
    exact std_add_le_clt hYm hZm
  have htri2 : sigma Y μ n ≤ sigma X μ n + sigma Z μ n := by
    have h1 := std_add_le_clt hXm hZm.neg
    rw [variance_neg] at h1
    have hXeq : shiftedPartialSum X 0 n = partialSum X n := by ext ω; simp [partialSum_apply]
    have hZeq : shiftedPartialSum Z 0 n = partialSum Z n := by ext ω; simp [partialSum_apply]
    rw [hXeq, hZeq, ← hsplit2] at h1
    simpa only [sigma_def, partialSumStd_def] using h1
  exact ⟨by linarith, by linarith⟩

private lemma hDelta_rpow_bound {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX : IbragimovCondition X μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K_r : ℕ, ∀ n : ℕ, 1 ≤ n →
      hDelta X μ δ n ≤ Real.exp (5 * (K_r : ℝ)) * (n : ℝ) ^ (1 / 64 : ℝ) := by
  have h2_top : Tendsto (fun i : ℕ ↦ 2 ^ i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hrho_0 : Tendsto (fun i : ℕ ↦ rhoCoeff X μ (2 ^ i)) atTop (𝓝 0) :=
    hX.rho_tendsto_zero.comp h2_top
  have hexp_pos : 0 < 2 / (2 + δ) := by positivity
  have hrpow_0 : Tendsto (fun i : ℕ ↦ 5 * rhoCoeff X μ (2 ^ i) ^ (2 / (2 + δ))) atTop (𝓝 0) := by
    have h0 : 5 * (0 : ℝ) ^ (2 / (2 + δ)) = 0 := by rw [Real.zero_rpow hexp_pos.ne', mul_zero]
    rw [← h0]
    exact ((Real.continuous_rpow_const hexp_pos.le).continuousAt.tendsto.comp hrho_0).const_mul 5
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K_r, hKr⟩ := eventually_atTop.mp
    ((tendsto_order.mp hrpow_0).2 ((1 / 64 : ℝ) * Real.log 2) (by positivity))
  refine ⟨K_r, fun n hn ↦ ?_⟩
  rw [hDelta_def]
  set r : ℕ := intPart (log2 (n : ℝ))
  have hsub : Finset.Icc 1 r ⊆ Finset.Icc 1 K_r ∪ Finset.Icc (K_r + 1) r := fun i hi ↦ by
    simp only [Finset.mem_Icc, Finset.mem_union] at hi ⊢; omega
  have hdisj : Disjoint (Finset.Icc 1 K_r) (Finset.Icc (K_r + 1) r) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have hsum_split : 5 * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i) ^ (2 / (2 + δ)) ≤
      5 * ∑ i ∈ Finset.Icc 1 K_r, rhoCoeff X μ (2 ^ i) ^ (2 / (2 + δ)) +
        5 * ∑ i ∈ Finset.Icc (K_r + 1) r, rhoCoeff X μ (2 ^ i) ^ (2 / (2 + δ)) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i ↦ rhoCoeff X μ (2 ^ i) ^ (2 / (2 + δ))) hsub
      fun i _ _ ↦ Real.rpow_nonneg (rhoCoeff_nonneg X μ (2 ^ i)) (2 / (2 + δ))
    rw [Finset.sum_union hdisj] at h1
    linarith
  have hhead : 5 * ∑ i ∈ Finset.Icc 1 K_r, rhoCoeff X μ (2 ^ i) ^ (2 / (2 + δ)) ≤
      5 * (K_r : ℝ) := by
    have h1 : ∑ i ∈ Finset.Icc 1 K_r, rhoCoeff X μ (2 ^ i) ^ (2 / (2 + δ)) ≤ (K_r : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_one (rhoCoeff_nonneg X μ _)
        (rhoCoeff_le_one X μ _) hexp_pos.le).trans_eq (by simp)
    linarith
  have htail : 5 * ∑ i ∈ Finset.Icc (K_r + 1) r, rhoCoeff X μ (2 ^ i) ^ (2 / (2 + δ)) ≤
      (1 / 64 : ℝ) * Real.log (n : ℝ) := by
    have hterm : ∀ i ∈ Finset.Icc (K_r + 1) r,
        5 * rhoCoeff X μ (2 ^ i) ^ (2 / (2 + δ)) ≤ (1 / 64 : ℝ) * Real.log 2 := fun i hi ↦
      (hKr i (by have := (Finset.mem_Icc.mp hi).1; omega)).le
    have hcard : ((Finset.Icc (K_r + 1) r).card : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (show (Finset.Icc (K_r + 1) r).card ≤ r by rw [Nat.card_Icc]; omega)
    have hr_le : (r : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
      (Nat.floor_le (log2_nonneg (Nat.one_le_cast.mpr hn))).trans_eq (log2_eq_log_div _)
    calc
      5 * ∑ i ∈ Finset.Icc (K_r + 1) r, rhoCoeff X μ (2 ^ i) ^ (2 / (2 + δ))
          = ∑ i ∈ Finset.Icc (K_r + 1) r, (5 * rhoCoeff X μ (2 ^ i) ^ (2 / (2 + δ))) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ _i ∈ Finset.Icc (K_r + 1) r, ((1 / 64 : ℝ) * Real.log 2) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc (K_r + 1) r).card : ℝ) * ((1 / 64 : ℝ) * Real.log 2) := by simp
      _ ≤ (r : ℝ) * ((1 / 64 : ℝ) * Real.log 2) := by gcongr
      _ ≤ (Real.log (n : ℝ) / Real.log 2) * ((1 / 64 : ℝ) * Real.log 2) := by gcongr
      _ = (1 / 64 : ℝ) * Real.log (n : ℝ) := by field_simp [hlog2_pos.ne']
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc
    Real.exp (5 * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i) ^ (2 / (2 + δ)))
        ≤ Real.exp (5 * (K_r : ℝ) + (1 / 64 : ℝ) * Real.log (n : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (5 * (K_r : ℝ)) * Real.exp (Real.log (n : ℝ) * (1 / 64 : ℝ)) := by
          rw [Real.exp_add]; ring_nf
    _ = Real.exp (5 * (K_r : ℝ)) * (n : ℝ) ^ (1 / 64 : ℝ) := by
          rw [← Real.rpow_def_of_pos hn_pos]

/-- Ibragimov's central limit theorem under summable dyadic $\rho$-mixing (part `(ii)` of
Theorem 1.1 / `\label{thm:Ibragimov}` in `arXiv:2609.04638`): if $X$ satisfies
`IbragimovCondition X μ` and $\sum_{i=0}^\infty \rho(2^i) < \infty$, then
$S_n / \sigma_n \xrightarrow{d} \mathcal{N}(0, 1)$ as $n \to \infty$. -/
theorem tendstoInDistribution_of_summable_dyadic_rho {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) (hsum : Summable (fun i : ℕ ↦ rhoCoeff X μ (2 ^ i)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ partialSum X n ω / partialSumStd X μ n) atTop Z (fun _ ↦ μ) P' := by
  refine tendstoInDistribution_div_partialSumStd_of_uniformIntegrable_sq hX.measurable
    hX.stationary hX.memLp_two hX.mean_zero hX.isRhoMixing hX.variance_tendsto_atTop ?_ hZ
  refine uniformIntegrable_sq_of_trunc_split hX (δ' := 1 / 16) (by norm_num) fun ε hε ↦ ?_
  let S_rho : ℝ := ∑' i : ℕ, rhoCoeff X μ (2 ^ i)
  have hS_rho_nn : 0 ≤ S_rho := tsum_nonneg fun i ↦ rhoCoeff_nonneg X μ (2 ^ i)
  obtain ⟨_, c₂, _, hc₂_pos, hpel⟩ :=
    peligrad_lemma1 hX (ε₁ := 1 / 4) (ε₂ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  let c_low : ℝ := c₂ * Real.exp (-(2 * S_rho))
  have hc_low_pos : 0 < c_low := mul_pos hc₂_pos (Real.exp_pos _)
  have hlow : ∀ n : ℕ, 1 ≤ n → c_low * (n : ℝ) ≤ sigma X μ n ^ 2 := by
    intro n hn
    have hsum_le : ∑ i ∈ Finset.Icc 1 (intPart ((1 - 1 / 4 : ℝ) * log2 (n : ℝ))),
        rhoCoeff X μ (2 ^ i) ≤ S_rho :=
      hsum.sum_le_tsum _ fun i _ ↦ rhoCoeff_nonneg X μ (2 ^ i)
    have hexp_le : Real.exp (-(2 * S_rho)) ≤ Real.exp
        (-((∑ i ∈ Finset.Icc 1 (intPart ((1 - 1 / 4 : ℝ) * log2 (n : ℝ))),
          rhoCoeff X μ (2 ^ i)) / (1 - 1 / 2 : ℝ))) := by
      rw [Real.exp_le_exp]
      have hdiv : (∑ i ∈ Finset.Icc 1 (intPart ((1 - 1 / 4 : ℝ) * log2 (n : ℝ))),
          rhoCoeff X μ (2 ^ i)) / (1 - 1 / 2 : ℝ) ≤ 2 * S_rho := by
        norm_num; linarith
      linarith
    have hlo := (hpel n hn).2
    rw [underlineH_def] at hlo
    calc
      c_low * (n : ℝ) = (n : ℝ) * (c₂ * Real.exp (-(2 * S_rho))) := by dsimp only [c_low]; ring
      _ ≤ (n : ℝ) * (c₂ * Real.exp
            (-((∑ i ∈ Finset.Icc 1 (intPart ((1 - 1 / 4 : ℝ) * log2 (n : ℝ))),
              rhoCoeff X μ (2 ^ i)) / (1 - 1 / 2 : ℝ)))) := by gcongr
      _ ≤ sigma X μ n ^ 2 := hlo
  obtain ⟨c₁_pel, hc₁_pel_pos, hup_pel⟩ :=
    uniform_peligrad_upper_of_rho_le (X := X) (μ := μ) (ε₁ := 1 / 4) (by norm_num) (by norm_num)
  let C_up : ℝ := c₁_pel * Real.exp (S_rho / (3 / 4))
  have hC_up_pos : 0 < C_up := mul_pos hc₁_pel_pos (Real.exp_pos _)
  have hup_R : ∀ (M : ℝ) (n : ℕ), 1 ≤ n →
      sigma (truncProcRight X μ M) μ n ^ 2 ≤
        C_up * (n : ℝ) * ∫ ω, truncProcRight X μ M 0 ω ^ 2 ∂μ := by
    intro M n hn
    have h1 := hup_pel (truncProcRight X μ M) (truncProcRight_measurable hX M)
      (truncProcRight_stationary hX M) (truncProcRight_mean_zero hX M)
      (truncProcRight_memLp_two hX M) (truncProcRight_rhoCoeff_le μ M) n hn
    have hsum_le : ∑ i ∈ Finset.Icc 1 (intPart ((1 - 1 / 4 : ℝ) * log2 (n : ℝ))),
        rhoCoeff X μ (2 ^ i) ≤ S_rho :=
      hsum.sum_le_tsum _ fun i _ ↦ rhoCoeff_nonneg X μ (2 ^ i)
    have hexp_le : Real.exp
        ((∑ i ∈ Finset.Icc 1 (intPart ((1 - 1 / 4 : ℝ) * log2 (n : ℝ))),
          rhoCoeff X μ (2 ^ i)) / (1 - 1 / 4)) ≤
        Real.exp (S_rho / (3 / 4)) := by
      rw [Real.exp_le_exp]
      have hdiv : (∑ i ∈ Finset.Icc 1 (intPart ((1 - 1 / 4 : ℝ) * log2 (n : ℝ))),
          rhoCoeff X μ (2 ^ i)) / (1 - 1 / 4 : ℝ) ≤ S_rho / (3 / 4) := by
        norm_num; linarith
      exact hdiv
    have hint_nn : 0 ≤ ∫ ω, truncProcRight X μ M 0 ω ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    calc
      sigma (truncProcRight X μ M) μ n ^ 2
          ≤ (n : ℝ) * c₁_pel * (∫ ω, truncProcRight X μ M 0 ω ^ 2 ∂μ) *
              Real.exp (S_rho / (3 / 4)) := by
            refine h1.trans (mul_le_mul_of_nonneg_left hexp_le ?_)
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hc₁_pel_pos.le) hint_nn
      _ = C_up * (n : ℝ) * ∫ ω, truncProcRight X μ M 0 ω ^ 2 ∂μ := by dsimp only [C_up]; ring
  have hX2_int : Integrable (fun ω ↦ X 0 ω ^ 2 * (1 : ℝ)) μ := by
    simpa using (memLp_two_iff_integrable_sq (hX.measurable 0).aestronglyMeasurable).mp hX.memLp_two
  have htend := tendsto_tail_weighted_integral_zero hX (g := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one) hX2_int
  let η_tail : ℝ := min ε (1 / 4) * c_low / C_up
  have hη_pos : 0 < η_tail := div_pos (mul_pos (lt_min hε (by norm_num)) hc_low_pos) hC_up_pos
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 η_tail hη_pos)
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hR_0_le : C_up * ∫ ω, truncProcRight X μ M 0 ω ^ 2 ∂μ ≤ min ε (1 / 4) * c_low := by
    have hsq_le := truncProcRight_sq_integral_le hX (g := fun _ ↦ (1 : ℝ))
      (fun _ _ _ _ _ ↦ le_rfl) hX2_int hM_nn (by norm_num)
    have htail_lt := (hM₀ M (le_max_left _ _)).le
    have h1 : ∫ ω, truncProcRight X μ M 0 ω ^ 2 ∂μ ≤ η_tail := by
      simpa using hsq_le.trans (by simpa using htail_lt)
    exact (mul_le_mul_of_nonneg_left h1 hC_up_pos.le).trans_eq
      (mul_div_cancel₀ _ hC_up_pos.ne')
  have hR_var : ∀ n : ℕ, 1 ≤ n →
      sigma (truncProcRight X μ M) μ n ^ 2 ≤ min ε (1 / 4) * sigma X μ n ^ 2 := by
    intro n hn
    calc
      sigma (truncProcRight X μ M) μ n ^ 2
          ≤ C_up * (n : ℝ) * ∫ ω, truncProcRight X μ M 0 ω ^ 2 ∂μ := hup_R M n hn
      _ = (n : ℝ) * (C_up * ∫ ω, truncProcRight X μ M 0 ω ^ 2 ∂μ) := by ring
      _ ≤ (n : ℝ) * (min ε (1 / 4) * c_low) := mul_le_mul_of_nonneg_left hR_0_le (Nat.cast_nonneg n)
      _ = min ε (1 / 4) * (c_low * (n : ℝ)) := by ring
      _ ≤ min ε (1 / 4) * sigma X μ n ^ 2 :=
            mul_le_mul_of_nonneg_left (hlow n hn) (le_min hε.le (by norm_num))
  have hR_half : ∀ n : ℕ, sigma (truncProcRight X μ M) μ n ≤ (1 / 2) * sigma X μ n := by
    intro n
    cases n with
    | zero => simp [sigma_zero]
    | succ n =>
      have hsq : sigma (truncProcRight X μ M) μ (n + 1) ^ 2 ≤ ((1 / 2) * sigma X μ (n + 1)) ^ 2 :=
        (hR_var (n + 1) (Nat.succ_pos n)).trans (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right
            ((min_le_right ε (1 / 4)).trans_eq (by norm_num)) (sq_nonneg _))
      exact (Real.sqrt_le_sqrt hsq).trans_eq' (Real.sqrt_sq (sigma_nonneg _ _ _)) |>.trans_eq
        (Real.sqrt_sq (mul_nonneg (by norm_num) (sigma_nonneg _ _ _)))
  let Y : ℤ → Ω → ℝ := truncProcLeft X μ M
  have hY_sig : ∀ n : ℕ, (1 / 2) * sigma X μ n ≤ sigma Y μ n ∧
      sigma Y μ n ≤ (3 / 2) * sigma X μ n :=
    fun n ↦ sigma_truncProcLeft_bounds hX M n (hR_half n)
  have hY_ibr : IbragimovCondition Y μ :=
    { measurable := truncProcLeft_measurable hX M
      stationary := truncProcLeft_stationary hX M
      mean_zero := truncProcLeft_mean_zero hX M
      memLp_two := truncProcLeft_memLp hX hM_nn 2
      sigma_tendsto_atTop := tendsto_atTop_mono (fun n ↦ (hY_sig n).1)
        (hX.sigma_tendsto_atTop.const_mul_atTop (by norm_num))
      rho_tendsto_zero := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        hX.rho_tendsto_zero (rhoCoeff_nonneg Y μ) (truncProcLeft_rhoCoeff_le μ M) }
  obtain ⟨c_rem, hc_rem_pos, hrem⟩ := rem_for_lem_inq_4th_moment hY_ibr (δ := 1 / 16)
    (by norm_num) (le_refl _) (truncProcLeft_memLp hX hM_nn _)
  obtain ⟨K_r, hKr_bound⟩ := hDelta_rpow_bound hX (δ := 1 / 16) (by norm_num)
  let K : ℝ := c_rem * (Real.exp (5 * (K_r : ℝ)) * c_low ^ (-(33 / 32 : ℝ)) *
    (∫ ω, |Y 0 ω| ^ (2 + 1 / 16 : ℝ) ∂μ) + (3 / 2 : ℝ) ^ (2 + 1 / 16 : ℝ))
  have hK_nn : 0 ≤ K := by
    have hint_nn : 0 ≤ ∫ ω, |Y 0 ω| ^ (2 + 1 / 16 : ℝ) ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    dsimp only [K]; positivity
  refine ⟨1, (fun _ ↦ M), K, hK_nn, (fun _ _ _ ↦ hM_nn), ?_, ?_⟩
  · intro n _ hn
    exact (hR_var n hn).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  · intro n _ hn
    have hsig_pos : 0 < sigma X μ n := hX.sigma_pos hn
    have hsig_p_pos : 0 < sigma X μ n ^ (2 + 1 / 16 : ℝ) := Real.rpow_pos_of_pos hsig_pos _
    have hrew : (fun ω ↦ |partialSum Y n ω / sigma X μ n| ^ (2 + 1 / 16 : ℝ)) =
        fun ω ↦ (sigma X μ n ^ (2 + 1 / 16 : ℝ))⁻¹ * |partialSum Y n ω| ^ (2 + 1 / 16 : ℝ) := by
      ext ω
      rw [abs_div, abs_of_pos hsig_pos, Real.div_rpow (abs_nonneg _) hsig_pos.le,
        inv_mul_eq_div]
    rw [hrew, integral_const_mul, inv_mul_eq_div, div_le_iff₀ hsig_p_pos]
    have hDelta_le : hDelta Y μ (1 / 16) n ≤ hDelta X μ (1 / 16) n := by
      rw [hDelta_def, hDelta_def, Real.exp_le_exp]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
      exact Real.rpow_le_rpow (rhoCoeff_nonneg Y μ _) (truncProcLeft_rhoCoeff_le μ M _)
        (by norm_num)
    have hsig_low : c_low ^ (33 / 32 : ℝ) * (n : ℝ) ^ (33 / 32 : ℝ) ≤
        sigma X μ n ^ (2 + 1 / 16 : ℝ) := by
      have h1 : (c_low * (n : ℝ)) ^ (33 / 32 : ℝ) ≤ (sigma X μ n ^ 2) ^ (33 / 32 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (hlow n hn) (by norm_num)
      have h2 : (sigma X μ n ^ 2) ^ (33 / 32 : ℝ) = sigma X μ n ^ (2 + 1 / 16 : ℝ) := by
        rw [← Real.rpow_natCast (sigma X μ n) 2, ← Real.rpow_mul hsig_pos.le]
        congr 1; norm_num
      rwa [Real.mul_rpow hc_low_pos.le (Nat.cast_nonneg n), h2] at h1
    have hn_rpow_le : (n : ℝ) * (n : ℝ) ^ (1 / 64 : ℝ) ≤ (n : ℝ) ^ (33 / 32 : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      calc
        (n : ℝ) * (n : ℝ) ^ (1 / 64 : ℝ)
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 64 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) + 1 / 64) := (Real.rpow_add hn_pos _ _).symm
        _ ≤ (n : ℝ) ^ (33 / 32 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hinv_c : c_low ^ (-(33 / 32 : ℝ)) * c_low ^ (33 / 32 : ℝ) = 1 := by
      rw [← Real.rpow_add hc_low_pos, neg_add_cancel, Real.rpow_zero]
    have hterm1 : (n : ℝ) * hDelta Y μ (1 / 16) n ≤
        Real.exp (5 * (K_r : ℝ)) * c_low ^ (-(33 / 32 : ℝ)) * sigma X μ n ^ (2 + 1 / 16 : ℝ) := by
      calc
        (n : ℝ) * hDelta Y μ (1 / 16) n
            ≤ (n : ℝ) * (Real.exp (5 * (K_r : ℝ)) * (n : ℝ) ^ (1 / 64 : ℝ)) :=
              mul_le_mul_of_nonneg_left (hDelta_le.trans (hKr_bound n hn)) (Nat.cast_nonneg n)
        _ = Real.exp (5 * (K_r : ℝ)) * ((n : ℝ) * (n : ℝ) ^ (1 / 64 : ℝ)) := by ring
        _ ≤ Real.exp (5 * (K_r : ℝ)) * (n : ℝ) ^ (33 / 32 : ℝ) := by gcongr
        _ = Real.exp (5 * (K_r : ℝ)) * c_low ^ (-(33 / 32 : ℝ)) *
              (c_low ^ (33 / 32 : ℝ) * (n : ℝ) ^ (33 / 32 : ℝ)) := by
              calc
                Real.exp (5 * (K_r : ℝ)) * (n : ℝ) ^ (33 / 32 : ℝ)
                    = Real.exp (5 * (K_r : ℝ)) * (1 * (n : ℝ) ^ (33 / 32 : ℝ)) := by rw [one_mul]
                _ = Real.exp (5 * (K_r : ℝ)) * c_low ^ (-(33 / 32 : ℝ)) *
                      (c_low ^ (33 / 32 : ℝ) * (n : ℝ) ^ (33 / 32 : ℝ)) := by
                      rw [← hinv_c]; ring
        _ ≤ Real.exp (5 * (K_r : ℝ)) * c_low ^ (-(33 / 32 : ℝ)) *
              sigma X μ n ^ (2 + 1 / 16 : ℝ) := by
              gcongr
    have hterm2 : sigma Y μ n ^ (2 + 1 / 16 : ℝ) ≤
        (3 / 2 : ℝ) ^ (2 + 1 / 16 : ℝ) * sigma X μ n ^ (2 + 1 / 16 : ℝ) := by
      have h1 := Real.rpow_le_rpow (sigma_nonneg Y μ n) (hY_sig n).2
        (by norm_num : (0 : ℝ) ≤ 2 + 1 / 16)
      rwa [Real.mul_rpow (by norm_num) hsig_pos.le] at h1
    have hint_nn : 0 ≤ ∫ ω, |Y 0 ω| ^ (2 + 1 / 16 : ℝ) ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    calc
      ∫ ω, |partialSum Y n ω| ^ (2 + 1 / 16 : ℝ) ∂μ
          ≤ c_rem * ((n : ℝ) * hDelta Y μ (1 / 16) n * (∫ ω, |Y 0 ω| ^ (2 + 1 / 16 : ℝ) ∂μ) +
              sigma Y μ n ^ (2 + 1 / 16 : ℝ)) := hrem n hn
      _ ≤ c_rem * ((Real.exp (5 * (K_r : ℝ)) * c_low ^ (-(33 / 32 : ℝ)) *
              sigma X μ n ^ (2 + 1 / 16 : ℝ)) * (∫ ω, |Y 0 ω| ^ (2 + 1 / 16 : ℝ) ∂μ) +
              (3 / 2 : ℝ) ^ (2 + 1 / 16 : ℝ) * sigma X μ n ^ (2 + 1 / 16 : ℝ)) := by gcongr
      _ = K * sigma X μ n ^ (2 + 1 / 16 : ℝ) := by dsimp only [K]; ring

end SummableDyadicRhoCLT

end Papers.arxiv_2609_04638
