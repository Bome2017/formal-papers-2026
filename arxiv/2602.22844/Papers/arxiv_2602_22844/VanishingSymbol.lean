module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruzhansky, Sergo A. Episkoposian,
   Rafik Yeghoyan, "Compactness and Spectral Properties of Multiplier Operators in the Walsh
   System", arXiv:2602.22844, https://arxiv.org/abs/2602.22844. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22844.LinftyErrata

/-!
# Sparse Block-Bent Vanishing Symbol and `L^4[0, 1]` Littlewood–Paley Square Estimate

This module defines the vanishing multiplier symbol `vanishingNonCompactSymbol` supported on the
sparse dyadic blocks `J_m = [2^{4m+1}, 2^{4m+1} + 2^{4m})` with weights `2^{-m} bentSign (2m) s`,
constructs the finite-rank dyadic block operators `blockOp m` on `L^4[0, 1]`, and proves the
orthogonal `L^4` square-function bound
`‖∑_{m ∈ [M, N)} blockOp m f‖_{L^4} ≤ 3 (∑_{m, s} |f̂|^2)^{1/2}`.

## Main declarations

* `Papers.«arxiv-2602.22844».vanishingNonCompactSymbol`,
  `Papers.«arxiv-2602.22844».tendsto_vanishingNonCompactSymbol_zero`: sparse block-bent Walsh symbol
  tending to `0`.
* `Papers.«arxiv-2602.22844».blockOp`, `Papers.«arxiv-2602.22844».blockOp_walshLp`,
  `Papers.«arxiv-2602.22844».l4_norm_pow_four`,
  `Papers.«arxiv-2602.22844».norm_blockOp_sq_le`,
  `Papers.«arxiv-2602.22844».norm_sum_blockOp_Ico_le`: dyadic block projections twisted by bent
  signs and their uniform `L^4` partial-sum estimate.

## Source correspondence

Supports the counterexample to Theorem 3.1 (`\label{thm:compactLp}`, `(ii) ⇒ (i)`) in
`Compactness_Walsh_System.tex` (`arXiv:2602.22844`); see
`README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2602_22844

section VanishingSymbolBlocks

/-- Instance witness `1 ≤ (4 : ℝ≥0∞)` for `L^4[0, 1]`. -/
theorem fact_one_le_four : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

attribute [local instance] fact_one_le_four

/-- Vanishing Walsh multiplier symbol supported on the sparse dyadic blocks
`J_m = [2^{4m+1}, 2^{4m+1} + 2^{4m})` with values `2^{-m} bentSign (2m) (n - 2^{4m+1})`. -/
noncomputable def vanishingNonCompactSymbol (n : ℕ) : ℂ :=
  let d := Nat.log 2 n
  if d % 4 = 1 ∧ n - 2 ^ d < 2 ^ (d - 1) then
    ((((2 : ℝ) ^ ((d - 1) / 4))⁻¹ * bentSign (2 * ((d - 1) / 4)) (n - 2 ^ d) : ℝ) : ℂ)
  else 0

/-- Unfolding lemma for `vanishingNonCompactSymbol`. -/
theorem vanishingNonCompactSymbol_def (n : ℕ) :
    vanishingNonCompactSymbol n =
      let d := Nat.log 2 n
      if d % 4 = 1 ∧ n - 2 ^ d < 2 ^ (d - 1) then
        ((((2 : ℝ) ^ ((d - 1) / 4))⁻¹ * bentSign (2 * ((d - 1) / 4)) (n - 2 ^ d) : ℝ) : ℂ)
      else 0 := by
  rw [vanishingNonCompactSymbol]

@[simp]
theorem vanishingNonCompactSymbol_block {m s : ℕ} (hs : s < 2 ^ (4 * m)) :
    vanishingNonCompactSymbol (2 ^ (4 * m + 1) + s) =
      ((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) s : ℝ) : ℂ) := by
  rw [vanishingNonCompactSymbol_def]; dsimp only
  have hlog : Nat.log 2 (2 ^ (4 * m + 1) + s) = 4 * m + 1 := by
    have h2 : 4 * m = 2 * (2 * m) := by omega
    rw [h2] at hs ⊢
    exact log_two_bentBlock hs
  rw [hlog]
  have hmod : (4 * m + 1) % 4 = 1 := by omega
  have hsub : 2 ^ (4 * m + 1) + s - 2 ^ (4 * m + 1) = s := Nat.add_sub_cancel_left _ _
  simp [hmod, hsub, hs]

/-- `vanishingNonCompactSymbol n → 0` as `n → ∞`. -/
theorem tendsto_vanishingNonCompactSymbol_zero :
    Tendsto vanishingNonCompactSymbol atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨2 ^ (4 * M + 1), fun n hn ↦ ?_⟩
  rw [dist_zero_right, vanishingNonCompactSymbol_def]; dsimp only
  split_ifs with hcond
  · obtain ⟨hd_mod, _⟩ := hcond
    have hn_pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos (4 * M + 1)) hn
    have hlog_ge : 4 * M + 1 ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by omega) hn_pos.ne').mpr hn
    set m := (Nat.log 2 n - 1) / 4
    have hm_ge : M ≤ m := by omega
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_bentSign, mul_one,
      abs_of_nonneg (by positivity)]
    have hpow_ge : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ m := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) hm_ge
    have hM_lt : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
    have h1 : 1 / ε < (2 : ℝ) ^ m := lt_of_lt_of_le (hM.trans hM_lt) hpow_ge
    have h2 : 1 < (2 : ℝ) ^ m * ε := (div_lt_iff₀ hε).mp h1
    rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
    linarith
  · simpa using hε

/-- Finite-rank dyadic block multiplier on `L^4[0, 1]` for block `J_m`. -/
noncomputable def blockOp (m : ℕ) :
    Lp ℂ 4 unitIntervalVolume →L[ℂ] Lp ℂ 4 unitIntervalVolume :=
  ∑ s ∈ Finset.range (2 ^ (4 * m)),
    (((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) s : ℝ) : ℂ) •
      walshCoeffCLM 4 (2 ^ (4 * m + 1) + s)).smulRight (walshLp 4 (2 ^ (4 * m + 1) + s))

theorem blockOp_def (m : ℕ) :
    blockOp m = ∑ s ∈ Finset.range (2 ^ (4 * m)),
      (((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) s : ℝ) : ℂ) •
        walshCoeffCLM 4 (2 ^ (4 * m + 1) + s)).smulRight (walshLp 4 (2 ^ (4 * m + 1) + s)) := by
  rw [blockOp]

theorem blockOp_apply (m : ℕ) (f : Lp ℂ 4 unitIntervalVolume) :
    blockOp m f = ∑ s ∈ Finset.range (2 ^ (4 * m)),
      (((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) s : ℝ) : ℂ) *
        walshCoeff f (2 ^ (4 * m + 1) + s)) • walshLp 4 (2 ^ (4 * m + 1) + s) := by
  rw [blockOp_def, sum_apply]
  exact Finset.sum_congr rfl fun s _ ↦ by
    simp [ContinuousLinearMap.smulRight_apply]

theorem ae_blockOp (m : ℕ) (f : Lp ℂ 4 unitIntervalVolume) :
    (⇑(blockOp m f) : ℝ → ℂ) =ᵐ[unitIntervalVolume] fun x ↦
      ∑ s ∈ Finset.range (2 ^ (4 * m)),
        (((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) s : ℝ) : ℂ) *
          walshCoeff f (2 ^ (4 * m + 1) + s)) * walshC (2 ^ (4 * m + 1) + s) x := by
  rw [blockOp_apply]
  exact coeFn_finsetSum_smul_walshLp 4 (Finset.range (2 ^ (4 * m))) _ _

theorem blockOp_walshLp (m n : ℕ) :
    blockOp m (walshLp 4 n) =
      if 2 ^ (4 * m + 1) ≤ n ∧ n < 2 ^ (4 * m + 1) + 2 ^ (4 * m) then
        vanishingNonCompactSymbol n • walshLp 4 n
      else 0 := by
  rw [blockOp_apply]
  split_ifs with hmem
  · let s0 := n - 2 ^ (4 * m + 1)
    have hs0 : s0 < 2 ^ (4 * m) := by dsimp only [s0]; omega
    have hadd : 2 ^ (4 * m + 1) + s0 = n := Nat.add_sub_of_le hmem.1
    rw [Finset.sum_eq_single s0]
    · rw [hadd, walshCoeff_walshLp, ite_eq_left rfl, mul_one, ← hadd,
        vanishingNonCompactSymbol_block hs0]
    · intro s _ hne
      have hne' : n ≠ 2 ^ (4 * m + 1) + s := by omega
      rw [walshCoeff_walshLp, ite_eq_right_iff.mpr (fun h ↦ (hne' h).elim), mul_zero, zero_smul]
    · intro hnot; exact (hnot (Finset.mem_range.mpr hs0)).elim
  · refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs_lt := Finset.mem_range.mp hs
    have hne : n ≠ 2 ^ (4 * m + 1) + s := fun h ↦ hmem ⟨by omega, by omega⟩
    rw [walshCoeff_walshLp, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), mul_zero, zero_smul]

private theorem xor_ne_zero_of_distinct_sparse_blocks {k₁ k₂ a₁ b₁ a₂ b₂ : ℕ}
    (hk : k₁ < k₂) (ha₁ : a₁ < 2 ^ (4 * k₁ + 1)) (hb₁ : b₁ < 2 ^ (4 * k₁))
    (ha₂ : a₂ < 2 ^ (4 * k₂ + 1)) (hb₂ : b₂ < 2 ^ (4 * k₂)) :
    a₁ ^^^ (2 ^ (4 * k₁ + 1) + b₁) ^^^ a₂ ^^^ (2 ^ (4 * k₂ + 1) + b₂) ≠ 0 := by
  intro h0
  have hbit := congrArg (fun n : ℕ ↦ n.testBit (4 * k₂ + 1)) h0
  simp only [Nat.testBit_xor, Nat.zero_testBit] at hbit
  have hlt1 : a₁ < 2 ^ (4 * k₂ + 1) :=
    lt_trans ha₁ (Nat.pow_lt_pow_right (by omega) (by omega))
  have hlt2 : 2 ^ (4 * k₁ + 1) + b₁ < 2 ^ (4 * k₂ + 1) := by
    have hstep : 2 ^ (4 * k₁ + 1) + 2 ^ (4 * k₁) < 2 ^ (4 * k₁ + 2) := by
      have h1 : 2 ^ (4 * k₁) < 2 ^ (4 * k₁ + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      have h2 : 2 ^ (4 * k₁ + 2) = 2 ^ (4 * k₁ + 1) + 2 ^ (4 * k₁ + 1) := by ring
      omega
    have hpow : 2 ^ (4 * k₁ + 2) ≤ 2 ^ (4 * k₂ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have ht1 : a₁.testBit (4 * k₂ + 1) = false := Nat.testBit_lt_two_pow hlt1
  have ht2 : (2 ^ (4 * k₁ + 1) + b₁).testBit (4 * k₂ + 1) = false := Nat.testBit_lt_two_pow hlt2
  have ht3 : a₂.testBit (4 * k₂ + 1) = false := Nat.testBit_lt_two_pow ha₂
  have ht4 : (2 ^ (4 * k₂ + 1) + b₂).testBit (4 * k₂ + 1) = true := by
    rw [testBit_eq_div_two_pow_mod_two]
    have hb2' : b₂ < 2 ^ (4 * k₂ + 1) :=
      lt_trans hb₂ (Nat.pow_lt_pow_right (by omega) (by omega))
    have hdiv : (2 ^ (4 * k₂ + 1) + b₂) / 2 ^ (4 * k₂ + 1) = 1 := by
      simpa using div_two_pow_add_of_lt (q := 1) (j := 0) hb2'
    rw [hdiv]; rfl
  rw [ht1, ht2, ht3, ht4] at hbit
  simp at hbit

private theorem integral_walshC_four_zero {a₁ b₁ a₂ b₂ : ℕ} (hne : a₁ ^^^ b₁ ^^^ a₂ ^^^ b₂ ≠ 0) :
    ∫ x, walshC a₁ x * walshC b₁ x * (walshC a₂ x * walshC b₂ x) ∂unitIntervalVolume = 0 := by
  have hpt : (fun x ↦ walshC a₁ x * walshC b₁ x * (walshC a₂ x * walshC b₂ x)) =
      fun x ↦ walshC (a₁ ^^^ b₁ ^^^ a₂ ^^^ b₂) x * walshC 0 x := by
    ext x
    rw [walshC_mul_walshC, walshC_mul_walshC, walshC_mul_walshC, walshC_def 0, walshFun_zero,
      Complex.ofReal_one, mul_one]
    simp [Nat.xor_assoc]
  rw [hpt, integral_walshC_mul_walshC]
  exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim

/-- Fourth-power integral identity `‖g‖_{L^4}^4 = ∫ |g|^4` for `g ∈ L^4[0, 1]`. -/
theorem l4_norm_pow_four (g : Lp ℂ 4 unitIntervalVolume) :
    ‖g‖ ^ 4 = ∫ x, ‖(g : ℝ → ℂ) x‖ ^ 4 ∂unitIntervalVolume := by
  have h40 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have h4top : (4 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal h40 h4top (Lp.aestronglyMeasurable g)]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast _ 4,
    ← Real.rpow_mul ENNReal.toReal_nonneg]
  have h4_mul : (1 / (4 : ℝ)) * (4 : ℕ) = 1 := by norm_num
  rw [h4_mul, Real.rpow_one]
  have hint : Integrable (fun x ↦ ‖(g : ℝ → ℂ) x‖ ^ 4) unitIntervalVolume := by
    have hmem := (Lp.memLp g).norm_rpow (p := (4 : ℝ≥0∞)) h40 h4top
    have hdiv : (4 : ℝ≥0∞).toReal / (4 : ℝ≥0∞).toReal = 1 := div_self (by norm_num)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, hdiv] using hmem.integrable le_rfl
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ by positivity)
    hint.aestronglyMeasurable]
  congr 1; refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.rpow_ofNat]
  exact (ENNReal.ofReal_pow (norm_nonneg ((g : ℝ → ℂ) x)) 4).symm

private theorem integrable_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) unitIntervalVolume) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) unitIntervalVolume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha := hf a (Finset.mem_insert_self a s)
    have hs' : ∀ i ∈ s, Integrable (f i) unitIntervalVolume :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert has]
    exact ha.add (ih hs')

/-- Single-block `L^4` bound: `‖blockOp m f‖_{L^4}^2 ≤ ∑_{s < 2^{4m}} |f̂(2^{4m+1} + s)|^2`. -/
theorem norm_blockOp_sq_le (m : ℕ) (f : Lp ℂ 4 unitIntervalVolume) :
    ‖blockOp m f‖ ^ 2 ≤
      ∑ s ∈ Finset.range (2 ^ (4 * m)), ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2 := by
  let S := Finset.range (2 ^ (4 * m))
  let B : ℝ := ∑ s ∈ S, ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let g : ℝ → ℂ := fun x ↦ ∑ s ∈ S,
    (((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) s : ℝ) : ℂ) *
      walshCoeff f (2 ^ (4 * m + 1) + s)) * walshC (2 ^ (4 * m + 1) + s) x
  have hpt_le : ∀ x : ℝ, ‖g x‖ ^ 2 ≤ (2 : ℝ) ^ (2 * m) * B := fun x ↦ by
    have hsum_le : ‖g x‖ ≤ ((2 : ℝ) ^ m)⁻¹ *
        ∑ s ∈ S, ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ := by
      dsimp only [g]
      refine (norm_sum_le S _).trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [norm_mul, norm_mul, norm_walshC, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_bentSign, mul_one, abs_of_nonneg (by positivity)]
    have hcs : (∑ s ∈ S, ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖) ^ 2 ≤
        (2 : ℝ) ^ (4 * m) * B := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ))
        (fun s ↦ ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖)
      simpa [S, B] using h
    have hsq : ‖g x‖ ^ 2 ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2 * ((2 : ℝ) ^ (4 * m) * B) := by
      calc ‖g x‖ ^ 2
          ≤ (((2 : ℝ) ^ m)⁻¹ * ∑ s ∈ S, ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
        _ = (((2 : ℝ) ^ m)⁻¹) ^ 2 * (∑ s ∈ S, ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖) ^ 2 :=
            mul_pow _ _ 2
        _ ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2 * ((2 : ℝ) ^ (4 * m) * B) := by gcongr
    refine hsq.trans_eq ?_
    have hpow : (((2 : ℝ) ^ m)⁻¹) ^ 2 * (2 : ℝ) ^ (4 * m) = (2 : ℝ) ^ (2 * m) := by
      have h4 : (2 : ℝ) ^ (4 * m) = ((2 : ℝ) ^ m) ^ 2 * (2 : ℝ) ^ (2 * m) := by ring
      rw [h4, inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [← mul_assoc, hpow]
  have hL2 : ∫ x, ‖g x‖ ^ 2 ∂unitIntervalVolume = (((2 : ℝ) ^ m)⁻¹) ^ 2 * B := by
    have hmeas_g : Measurable g :=
      Finset.measurable_sum S fun s _ ↦ measurable_const.mul (measurable_walshC _)
    have hint_sq : Integrable (fun x ↦ ‖g x‖ ^ 2) unitIntervalVolume :=
      Integrable.of_mem_Icc 0 ((2 : ℝ) ^ (2 * m) * B)
        (hmeas_g.norm.pow_const 2).aemeasurable
        (Filter.Eventually.of_forall fun x ↦ ⟨sq_nonneg _, hpt_le x⟩)
    have hcomplex : ((∫ x, ‖g x‖ ^ 2 ∂unitIntervalVolume : ℝ) : ℂ) =
        ∫ x, g x * star (g x) ∂unitIntervalVolume := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Complex.ofReal_pow]
      exact (Complex.mul_conj' (g x)).symm
    have hterm_int : ∀ s ∈ S, ∀ t ∈ S, Integrable
        (fun x ↦ (((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) s : ℝ) : ℂ) *
            walshCoeff f (2 ^ (4 * m + 1) + s)) *
          star (((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) t : ℝ) : ℂ) *
            walshCoeff f (2 ^ (4 * m + 1) + t)) *
          (walshC (2 ^ (4 * m + 1) + s) x * walshC (2 ^ (4 * m + 1) + t) x))
        unitIntervalVolume := fun s _ t _ ↦ by
      have hm_w : Measurable (fun x ↦ walshC (2 ^ (4 * m + 1) + s) x *
          walshC (2 ^ (4 * m + 1) + t) x) := (measurable_walshC _).mul (measurable_walshC _)
      exact (Integrable.of_bound hm_w.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x ↦ by rw [norm_mul, norm_walshC, norm_walshC, mul_one])
        ).const_mul _
    have hexpand : ∫ x, g x * star (g x) ∂unitIntervalVolume =
        ((((((2 : ℝ) ^ m)⁻¹) ^ 2 * B : ℝ) : ℂ)) := by
      have hfun : (fun x ↦ g x * star (g x)) = fun x ↦ ∑ s ∈ S, ∑ t ∈ S,
          (((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) s : ℝ) : ℂ) *
            walshCoeff f (2 ^ (4 * m + 1) + s)) *
          star (((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) t : ℝ) : ℂ) *
            walshCoeff f (2 ^ (4 * m + 1) + t)) *
          (walshC (2 ^ (4 * m + 1) + s) x * walshC (2 ^ (4 * m + 1) + t) x) := by
        ext x; dsimp only [g]
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [star_mul', star_walshC]; ring
      rw [hfun, integral_finsetSum S (fun s hs ↦ integrable_finsetSum S fun t ht ↦
        hterm_int s hs t ht)]
      have hinner : ∀ s ∈ S, ∫ x, ∑ t ∈ S,
          (((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) s : ℝ) : ℂ) *
            walshCoeff f (2 ^ (4 * m + 1) + s)) *
          star (((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) t : ℝ) : ℂ) *
            walshCoeff f (2 ^ (4 * m + 1) + t)) *
          (walshC (2 ^ (4 * m + 1) + s) x * walshC (2 ^ (4 * m + 1) + t) x)
          ∂unitIntervalVolume =
          (((((2 : ℝ) ^ m)⁻¹) ^ 2 * ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2 : ℝ) : ℂ) := by
        intro s hs
        rw [integral_finsetSum S (fun t ht ↦ hterm_int s hs t ht)]
        rw [Finset.sum_eq_single s]
        · rw [integral_const_mul, integral_walshC_mul_walshC,
            ite_eq_left rfl,
            mul_one, star_mul, Complex.star_def, Complex.conj_ofReal]
          have hnorm_sq : walshCoeff f (2 ^ (4 * m + 1) + s) *
              (starRingEnd ℂ) (walshCoeff f (2 ^ (4 * m + 1) + s)) =
              ((‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_pow]
            exact Complex.mul_conj' _
          have hreal_sq : (((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) s : ℝ) : ℂ) *
              ((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) s : ℝ) : ℂ)) =
              ((((2 : ℝ) ^ m)⁻¹ ^ 2 : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← sq, mul_pow, bentSign_sq, mul_one]
          calc (((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) s : ℝ) : ℂ) *
                  walshCoeff f (2 ^ (4 * m + 1) + s)) *
                ((starRingEnd ℂ) (walshCoeff f (2 ^ (4 * m + 1) + s)) *
                  ((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) s : ℝ) : ℂ))
              = (((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) s : ℝ) : ℂ) *
                  ((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) s : ℝ) : ℂ)) *
                (walshCoeff f (2 ^ (4 * m + 1) + s) *
                  (starRingEnd ℂ) (walshCoeff f (2 ^ (4 * m + 1) + s))) := by ring
            _ = _ := by rw [hreal_sq, hnorm_sq, Complex.ofReal_mul]
        · intro t _ hts
          have hne : 2 ^ (4 * m + 1) + s ≠ 2 ^ (4 * m + 1) + t := by omega
          rw [integral_const_mul, integral_walshC_mul_walshC,
            ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), mul_zero]
        · intro hns; exact (hns hs).elim
      rw [Finset.sum_congr rfl hinner, ← Complex.ofReal_sum, ← Finset.mul_sum]
    exact Complex.ofReal_injective (hcomplex.trans hexpand)
  have h4 : ‖blockOp m f‖ ^ 4 ≤ B ^ 2 := by
    rw [l4_norm_pow_four]
    have hae := ae_blockOp m f
    have hcongr : ∫ x, ‖(blockOp m f : ℝ → ℂ) x‖ ^ 4 ∂unitIntervalVolume =
        ∫ x, ‖g x‖ ^ 4 ∂unitIntervalVolume :=
      integral_congr_ae (hae.mono fun x hx ↦ by dsimp only [g]; rw [hx])
    rw [hcongr]
    have hmeas_g : Measurable g :=
      Finset.measurable_sum S fun s _ ↦ measurable_const.mul (measurable_walshC _)
    have hint2 : Integrable (fun x ↦ ‖g x‖ ^ 2) unitIntervalVolume :=
      Integrable.of_mem_Icc 0 ((2 : ℝ) ^ (2 * m) * B)
        (hmeas_g.norm.pow_const 2).aemeasurable
        (Filter.Eventually.of_forall fun x ↦ ⟨sq_nonneg _, hpt_le x⟩)
    have hint4 : Integrable (fun x ↦ ‖g x‖ ^ 4) unitIntervalVolume :=
      Integrable.of_mem_Icc 0 (((2 : ℝ) ^ (2 * m) * B) ^ 2)
        (hmeas_g.norm.pow_const 4).aemeasurable
        (Filter.Eventually.of_forall fun x ↦ ⟨by positivity, by
          have : ‖g x‖ ^ 4 = (‖g x‖ ^ 2) ^ 2 := by ring
          rw [this]; exact pow_le_pow_left₀ (sq_nonneg _) (hpt_le x) 2⟩)
    have hmono : ∫ x, ‖g x‖ ^ 4 ∂unitIntervalVolume ≤
        ∫ x, ((2 : ℝ) ^ (2 * m) * B) * ‖g x‖ ^ 2 ∂unitIntervalVolume := by
      refine integral_mono hint4 (hint2.const_mul _) fun x ↦ ?_
      have : ‖g x‖ ^ 4 = ‖g x‖ ^ 2 * ‖g x‖ ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (hpt_le x) (sq_nonneg _)
    refine hmono.trans_eq ?_
    rw [integral_const_mul, hL2]
    have hcancel : (2 : ℝ) ^ (2 * m) * (((2 : ℝ) ^ m)⁻¹) ^ 2 = 1 := by
      rw [inv_pow, show (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 by ring,
        mul_inv_cancel₀ (by positivity)]
    calc ((2 : ℝ) ^ (2 * m) * B) * ((((2 : ℝ) ^ m)⁻¹) ^ 2 * B)
        = ((2 : ℝ) ^ (2 * m) * (((2 : ℝ) ^ m)⁻¹) ^ 2) * B ^ 2 := by ring
      _ = B ^ 2 := by rw [hcancel, one_mul]
  nlinarith [sq_nonneg (‖blockOp m f‖ ^ 2 - B), hB_nn, sq_nonneg ‖blockOp m f‖]

/-- **Dyadic `L^4` square-function bound** for finite sums of `blockOp m f` over `m ∈ [M, N)`. -/
theorem norm_sum_blockOp_Ico_le (f : Lp ℂ 4 unitIntervalVolume) (M N : ℕ) :
    ‖∑ m ∈ Finset.Ico M N, blockOp m f‖ ≤
      3 * Real.sqrt (∑ m ∈ Finset.Ico M N,
        ∑ s ∈ Finset.range (2 ^ (4 * m)), ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2) := by
  let g : ℕ → ℝ → ℂ := fun m x ↦ ∑ s ∈ Finset.range (2 ^ (4 * m)),
    (((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) s : ℝ) : ℂ) *
      walshCoeff f (2 ^ (4 * m + 1) + s)) * walshC (2 ^ (4 * m + 1) + s) x
  let S_lp : ℕ → Lp ℂ 4 unitIntervalVolume := fun n ↦ ∑ m ∈ Finset.Ico M n, blockOp m f
  let S_fn : ℕ → ℝ → ℂ := fun n x ↦ ∑ m ∈ Finset.Ico M n, g m x
  let B : ℝ := ∑ m ∈ Finset.Ico M N,
    ∑ s ∈ Finset.range (2 ^ (4 * m)), ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2
  have hB_nn : 0 ≤ B :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hMN : N ≤ M
  · have hemp : Finset.Ico M N = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity
  push Not at hMN
  let Mstar : ℝ := (Finset.Icc M N).sup' ⟨M, Finset.left_mem_Icc.mpr hMN.le⟩ (fun k ↦ ‖S_lp k‖)
  have hMstar_nn : 0 ≤ Mstar :=
    le_trans (norm_nonneg (S_lp M))
      (Finset.le_sup' (f := fun k ↦ ‖S_lp k‖) (Finset.left_mem_Icc.mpr hMN.le))
  have hle_Mstar : ∀ k ∈ Finset.Icc M N, ‖S_lp k‖ ≤ Mstar :=
    fun k hk ↦ Finset.le_sup' (f := fun j ↦ ‖S_lp j‖) hk
  have hae_S : ∀ k : ℕ, (⇑(S_lp k) : ℝ → ℂ) =ᵐ[unitIntervalVolume] S_fn k := fun k ↦ by
    have h1 := Lp.coeFn_fun_finsetSum (Finset.Ico M k) (fun m ↦ blockOp m f)
    have h2 : ∀ m ∈ Finset.Ico M k,
        (⇑(blockOp m f) : ℝ → ℂ) =ᵐ[unitIntervalVolume] g m := fun m _ ↦ ae_blockOp m f
    filter_upwards [h1, (ae_ball_iff (Finset.countable_toSet _)).mpr h2] with x hx1 hx2
    dsimp only [S_lp, S_fn] at hx1 ⊢
    rw [hx1]; exact Finset.sum_congr rfl fun m hm ↦ hx2 m hm
  have hmeas_g : ∀ m : ℕ, Measurable (g m) := fun m ↦
    Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (measurable_walshC _)
  have hbdd_g : ∀ m : ℕ, ∃ C : ℝ, ∀ x : ℝ, ‖g m x‖ ≤ C := fun m ↦
    ⟨∑ s ∈ Finset.range (2 ^ (4 * m)),
      ‖(((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) s : ℝ) : ℂ) *
        walshCoeff f (2 ^ (4 * m + 1) + s))‖,
      fun x ↦ (norm_sum_le _ _).trans_eq
        (Finset.sum_congr rfl fun _ _ ↦ by rw [norm_mul, norm_walshC, mul_one])⟩
  have hmeas_S : ∀ k : ℕ, Measurable (S_fn k) := fun k ↦
    Finset.measurable_sum _ fun m _ ↦ hmeas_g m
  have hbdd_S : ∀ k : ℕ, ∃ C : ℝ, ∀ x : ℝ, ‖S_fn k x‖ ≤ C := fun k ↦ by
    choose C hC using hbdd_g
    exact ⟨∑ m ∈ Finset.Ico M k, C m, fun x ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ hC m x)⟩
  let R : ℕ → ℝ → ℝ := fun k x ↦ 2 * (S_fn k x * star (g k x)).re
  have hint_R : ∀ k : ℕ, Integrable (R k) unitIntervalVolume := fun k ↦ by
    obtain ⟨C₁, hC₁⟩ := hbdd_S k
    obtain ⟨C₂, hC₂⟩ := hbdd_g k
    have hC₁_nn : 0 ≤ C₁ := le_trans (norm_nonneg _) (hC₁ 0)
    have hC₂_nn : 0 ≤ C₂ := le_trans (norm_nonneg _) (hC₂ 0)
    refine Integrable.of_bound
      (measurable_const.mul (Complex.continuous_re.measurable.comp
        ((hmeas_S k).mul (continuous_star.measurable.comp (hmeas_g k))))).aestronglyMeasurable
      (2 * (C₁ * C₂)) (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [R]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul, norm_star]
      exact mul_le_mul (hC₁ x) (hC₂ x) (norm_nonneg _) hC₁_nn)
  have horth_R : ∀ k₁ k₂ : ℕ, k₁ < k₂ →
      ∫ x, R k₁ x * R k₂ x ∂unitIntervalVolume = 0 := by
    intro k₁ k₂ hk
    have hprod_eq : ∀ x : ℝ, ((R k₁ x * R k₂ x : ℝ) : ℂ) =
        (S_fn k₁ x * star (g k₁ x) + star (S_fn k₁ x) * g k₁ x) *
        (S_fn k₂ x * star (g k₂ x) + star (S_fn k₂ x) * g k₂ x) := fun x ↦ by
      have hre : ∀ z : ℂ, ((2 * z.re : ℝ) : ℂ) = z + star z :=
        fun z ↦ (Complex.add_conj z).symm
      dsimp only [R]
      rw [Complex.ofReal_mul, hre, hre]
      simp only [star_mul', star_star]
    suffices hC0 : ∫ x, ((R k₁ x * R k₂ x : ℝ) : ℂ) ∂unitIntervalVolume = 0 by
      rw [integral_complex_ofReal] at hC0
      exact Complex.ofReal_injective hC0
    simp_rw [hprod_eq]
    have hfour : ∀ (α β γ δ : ℕ → ℂ) (k₁ k₂ : ℕ), k₁ < k₂ →
        ∫ x, (∑ m₁ ∈ Finset.Ico M k₁, ∑ s₁ ∈ Finset.range (2 ^ (4 * m₁)),
                α (2 ^ (4 * m₁ + 1) + s₁) * walshC (2 ^ (4 * m₁ + 1) + s₁) x) *
              (∑ t₁ ∈ Finset.range (2 ^ (4 * k₁)),
                β (2 ^ (4 * k₁ + 1) + t₁) * walshC (2 ^ (4 * k₁ + 1) + t₁) x) *
              ((∑ m₂ ∈ Finset.Ico M k₂, ∑ s₂ ∈ Finset.range (2 ^ (4 * m₂)),
                γ (2 ^ (4 * m₂ + 1) + s₂) * walshC (2 ^ (4 * m₂ + 1) + s₂) x) *
              (∑ t₂ ∈ Finset.range (2 ^ (4 * k₂)),
                δ (2 ^ (4 * k₂ + 1) + t₂) * walshC (2 ^ (4 * k₂ + 1) + t₂) x))
            ∂unitIntervalVolume = 0 := by
      intro α β γ δ k₁ k₂ hk₁₂
      let P₁ : Finset ℕ := (Finset.Ico M k₁).biUnion fun m₁ ↦
        (Finset.range (2 ^ (4 * m₁))).image fun s₁ ↦ 2 ^ (4 * m₁ + 1) + s₁
      let P₂ : Finset ℕ := (Finset.Ico M k₂).biUnion fun m₂ ↦
        (Finset.range (2 ^ (4 * m₂))).image fun s₂ ↦ 2 ^ (4 * m₂ + 1) + s₂
      have hdisj_bi : ∀ k : ℕ, (Finset.Ico M k : Set ℕ).PairwiseDisjoint
          (fun m ↦ (Finset.range (2 ^ (4 * m))).image fun s ↦ 2 ^ (4 * m + 1) + s) := by
        intro k m₁ _ m₂ _ hm
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro n hn₁ hn₂
        rcases Finset.mem_image.mp hn₁ with ⟨s₁, hs₁, rfl⟩
        rcases Finset.mem_image.mp hn₂ with ⟨s₂, hs₂, heq⟩
        have h4m₁ : 2 * (2 * m₁) = 4 * m₁ := by omega
        have h4m₂ : 2 * (2 * m₂) = 4 * m₂ := by omega
        have h1 : 2 ^ (2 * (2 * m₁) + 1) + s₁ ∈
            Set.Ico (2 ^ (2 * (2 * m₁) + 1))
              (2 ^ (2 * (2 * m₁) + 1) + 2 ^ (2 * (2 * m₁))) := by
          rw [h4m₁]
          have := Finset.mem_range.mp hs₁; exact ⟨Nat.le_add_right _ _, by omega⟩
        have h2 : 2 ^ (2 * (2 * m₁) + 1) + s₁ ∈
            Set.Ico (2 ^ (2 * (2 * m₂) + 1))
              (2 ^ (2 * (2 * m₂) + 1) + 2 ^ (2 * (2 * m₂))) := by
          rw [h4m₁, h4m₂]
          rw [← heq]
          have := Finset.mem_range.mp hs₂; exact ⟨Nat.le_add_right _ _, by omega⟩
        exact (Set.disjoint_left.mp (pairwise_disjoint_bentBlock (by omega : 2 * m₁ ≠ 2 * m₂)))
          h1 h2
      have hrewrite : ∀ (k : ℕ) (c : ℕ → ℂ) (x : ℝ),
          ∑ m ∈ Finset.Ico M k, ∑ s ∈ Finset.range (2 ^ (4 * m)),
              c (2 ^ (4 * m + 1) + s) * walshC (2 ^ (4 * m + 1) + s) x =
            ∑ a ∈ (Finset.Ico M k).biUnion (fun m ↦
              (Finset.range (2 ^ (4 * m))).image fun s ↦ 2 ^ (4 * m + 1) + s),
              c a * walshC a x := fun k c x ↦ by
        rw [Finset.sum_biUnion (hdisj_bi k)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        symm
        exact Finset.sum_image (f := fun i ↦ c i * walshC i x)
          (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
      have hP_lt : ∀ k a, a ∈ (Finset.Ico M k).biUnion (fun m ↦
          (Finset.range (2 ^ (4 * m))).image fun s ↦ 2 ^ (4 * m + 1) + s) →
          a < 2 ^ (4 * k + 1) := by
        intro k a ha
        rcases Finset.mem_biUnion.mp ha with ⟨m, hm, ha'⟩
        rcases Finset.mem_image.mp ha' with ⟨s, hs, rfl⟩
        have hm_lt : m < k := (Finset.mem_Ico.mp hm).2
        have hs_lt : s < 2 ^ (4 * m) := Finset.mem_range.mp hs
        have hstep : 2 ^ (4 * m + 1) + 2 ^ (4 * m) < 2 ^ (4 * m + 2) := by
          have h1 : 2 ^ (4 * m) < 2 ^ (4 * m + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
          have h2 : 2 ^ (4 * m + 2) = 2 ^ (4 * m + 1) + 2 ^ (4 * m + 1) := by ring
          omega
        have hpow : 2 ^ (4 * m + 2) ≤ 2 ^ (4 * k + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      let T₁ := Finset.range (2 ^ (4 * k₁))
      let T₂ := Finset.range (2 ^ (4 * k₂))
      have hint_term : ∀ a₁ t₁ a₂ t₂, Integrable
          (fun x ↦ (α a₁ * β (2 ^ (4 * k₁ + 1) + t₁) *
              (γ a₂ * δ (2 ^ (4 * k₂ + 1) + t₂))) *
            (walshC a₁ x * walshC (2 ^ (4 * k₁ + 1) + t₁) x *
              (walshC a₂ x * walshC (2 ^ (4 * k₂ + 1) + t₂) x)))
          unitIntervalVolume := fun a₁ t₁ a₂ t₂ ↦ by
        have hm : Measurable (fun x ↦ walshC a₁ x * walshC (2 ^ (4 * k₁ + 1) + t₁) x *
            (walshC a₂ x * walshC (2 ^ (4 * k₂ + 1) + t₂) x)) :=
          ((measurable_walshC _).mul (measurable_walshC _)).mul
            ((measurable_walshC _).mul (measurable_walshC _))
        exact (Integrable.of_bound hm.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun x ↦ by
            simp [norm_walshC])).const_mul _
      have hexp : (fun x ↦
            (∑ m₁ ∈ Finset.Ico M k₁, ∑ s₁ ∈ Finset.range (2 ^ (4 * m₁)),
              α (2 ^ (4 * m₁ + 1) + s₁) * walshC (2 ^ (4 * m₁ + 1) + s₁) x) *
            (∑ t₁ ∈ T₁, β (2 ^ (4 * k₁ + 1) + t₁) * walshC (2 ^ (4 * k₁ + 1) + t₁) x) *
            ((∑ m₂ ∈ Finset.Ico M k₂, ∑ s₂ ∈ Finset.range (2 ^ (4 * m₂)),
              γ (2 ^ (4 * m₂ + 1) + s₂) * walshC (2 ^ (4 * m₂ + 1) + s₂) x) *
            (∑ t₂ ∈ T₂, δ (2 ^ (4 * k₂ + 1) + t₂) * walshC (2 ^ (4 * k₂ + 1) + t₂) x))) =
          fun x ↦ ∑ a₁ ∈ P₁, ∑ t₁ ∈ T₁, ∑ a₂ ∈ P₂, ∑ t₂ ∈ T₂,
            (α a₁ * β (2 ^ (4 * k₁ + 1) + t₁) * (γ a₂ * δ (2 ^ (4 * k₂ + 1) + t₂))) *
              (walshC a₁ x * walshC (2 ^ (4 * k₁ + 1) + t₁) x *
                (walshC a₂ x * walshC (2 ^ (4 * k₂ + 1) + t₂) x)) := by
        ext x
        rw [hrewrite k₁ α x, hrewrite k₂ γ x]
        have hL : (∑ a₁ ∈ P₁, α a₁ * walshC a₁ x) *
            (∑ t₁ ∈ T₁, β (2 ^ (4 * k₁ + 1) + t₁) * walshC (2 ^ (4 * k₁ + 1) + t₁) x) =
            ∑ a₁ ∈ P₁, ∑ t₁ ∈ T₁,
              (α a₁ * walshC a₁ x) *
                (β (2 ^ (4 * k₁ + 1) + t₁) * walshC (2 ^ (4 * k₁ + 1) + t₁) x) := by
          rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        have hR : (∑ a₂ ∈ P₂, γ a₂ * walshC a₂ x) *
            (∑ t₂ ∈ T₂, δ (2 ^ (4 * k₂ + 1) + t₂) * walshC (2 ^ (4 * k₂ + 1) + t₂) x) =
            ∑ a₂ ∈ P₂, ∑ t₂ ∈ T₂,
              (γ a₂ * walshC a₂ x) *
                (δ (2 ^ (4 * k₂ + 1) + t₂) * walshC (2 ^ (4 * k₂ + 1) + t₂) x) := by
          rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        rw [hL, hR]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun t₁ _ ↦
          Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ by ring
      rw [hexp, integral_finsetSum P₁ (fun a₁ _ ↦ integrable_finsetSum T₁ fun t₁ _ ↦
        integrable_finsetSum P₂ fun a₂ _ ↦ integrable_finsetSum T₂ fun t₂ _ ↦
          hint_term a₁ t₁ a₂ t₂)]
      refine Finset.sum_eq_zero fun a₁ ha₁ ↦ ?_
      rw [integral_finsetSum T₁ (fun t₁ _ ↦ integrable_finsetSum P₂ fun a₂ _ ↦
        integrable_finsetSum T₂ fun t₂ _ ↦ hint_term a₁ t₁ a₂ t₂)]
      refine Finset.sum_eq_zero fun t₁ ht₁ ↦ ?_
      rw [integral_finsetSum P₂ (fun a₂ _ ↦ integrable_finsetSum T₂ fun t₂ _ ↦
        hint_term a₁ t₁ a₂ t₂)]
      refine Finset.sum_eq_zero fun a₂ ha₂ ↦ ?_
      rw [integral_finsetSum T₂ (fun t₂ _ ↦ hint_term a₁ t₁ a₂ t₂)]
      refine Finset.sum_eq_zero fun t₂ ht₂ ↦ ?_
      rw [integral_const_mul, integral_walshC_four_zero (xor_ne_zero_of_distinct_sparse_blocks hk₁₂
        (hP_lt k₁ a₁ ha₁) (Finset.mem_range.mp ht₁) (hP_lt k₂ a₂ ha₂) (Finset.mem_range.mp ht₂)),
        mul_zero]
    let c : ℕ → ℂ := fun n ↦ vanishingNonCompactSymbol n * walshCoeff f n
    have hg_eq : ∀ m x, g m x = ∑ s ∈ Finset.range (2 ^ (4 * m)),
        c (2 ^ (4 * m + 1) + s) * walshC (2 ^ (4 * m + 1) + s) x := fun m x ↦ by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      dsimp only [c]; rw [vanishingNonCompactSymbol_block (Finset.mem_range.mp hs)]
    have hsg_eq : ∀ m x, star (g m x) = ∑ s ∈ Finset.range (2 ^ (4 * m)),
        star (c (2 ^ (4 * m + 1) + s)) * walshC (2 ^ (4 * m + 1) + s) x := fun m x ↦ by
      rw [hg_eq m x, star_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [star_mul', star_walshC, mul_comm]
    have hS_eq : ∀ k x, S_fn k x = ∑ m ∈ Finset.Ico M k, ∑ s ∈ Finset.range (2 ^ (4 * m)),
        c (2 ^ (4 * m + 1) + s) * walshC (2 ^ (4 * m + 1) + s) x := fun k x ↦ by
      dsimp only [S_fn]; exact Finset.sum_congr rfl fun m _ ↦ hg_eq m x
    have hsS_eq : ∀ k x, star (S_fn k x) = ∑ m ∈ Finset.Ico M k, ∑ s ∈ Finset.range (2 ^ (4 * m)),
        star (c (2 ^ (4 * m + 1) + s)) * walshC (2 ^ (4 * m + 1) + s) x := fun k x ↦ by
      dsimp only [S_fn]; rw [star_sum]; exact Finset.sum_congr rfl fun m _ ↦ hsg_eq m x
    have hint_part : ∀ (F₁ F₂ : ℝ → ℂ), (∃ C₁, ∀ x, ‖F₁ x‖ ≤ C₁) → Measurable F₁ →
        (∃ C₂, ∀ x, ‖F₂ x‖ ≤ C₂) → Measurable F₂ → Integrable (fun x ↦ F₁ x * F₂ x)
          unitIntervalVolume := fun F₁ F₂ ⟨C₁, hC₁⟩ hm₁ ⟨C₂, hC₂⟩ hm₂ ↦
      Integrable.of_bound (hm₁.mul hm₂).aestronglyMeasurable (C₁ * C₂)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [norm_mul]
          exact mul_le_mul (hC₁ x) (hC₂ x) (norm_nonneg _) (le_trans (norm_nonneg _) (hC₁ 0)))
    have h1 := hfour c (star ∘ c) c (star ∘ c) k₁ k₂ hk
    have h2 := hfour c (star ∘ c) (star ∘ c) c k₁ k₂ hk
    have h3 := hfour (star ∘ c) c c (star ∘ c) k₁ k₂ hk
    have h4 := hfour (star ∘ c) c (star ∘ c) c k₁ k₂ hk
    have hm1 : Measurable (fun x ↦ S_fn k₁ x * star (g k₁ x)) :=
      (hmeas_S k₁).mul (continuous_star.measurable.comp (hmeas_g k₁))
    have hm2 : Measurable (fun x ↦ star (S_fn k₁ x) * g k₁ x) :=
      (continuous_star.measurable.comp (hmeas_S k₁)).mul (hmeas_g k₁)
    have hm3 : Measurable (fun x ↦ S_fn k₂ x * star (g k₂ x)) :=
      (hmeas_S k₂).mul (continuous_star.measurable.comp (hmeas_g k₂))
    have hm4 : Measurable (fun x ↦ star (S_fn k₂ x) * g k₂ x) :=
      (continuous_star.measurable.comp (hmeas_S k₂)).mul (hmeas_g k₂)
    obtain ⟨C₁, hC₁⟩ := hbdd_S k₁; obtain ⟨D₁, hD₁⟩ := hbdd_g k₁
    obtain ⟨C₂, hC₂⟩ := hbdd_S k₂; obtain ⟨D₂, hD₂⟩ := hbdd_g k₂
    have hC₁_nn : 0 ≤ C₁ := le_trans (norm_nonneg _) (hC₁ 0)
    have hC₂_nn : 0 ≤ C₂ := le_trans (norm_nonneg _) (hC₂ 0)
    have hb1 : ∃ C, ∀ x, ‖S_fn k₁ x * star (g k₁ x)‖ ≤ C :=
      ⟨C₁ * D₁, fun x ↦ by
        rw [norm_mul, norm_star]
        exact mul_le_mul (hC₁ x) (hD₁ x) (norm_nonneg (g k₁ x)) hC₁_nn⟩
    have hb2 : ∃ C, ∀ x, ‖star (S_fn k₁ x) * g k₁ x‖ ≤ C :=
      ⟨C₁ * D₁, fun x ↦ by
        rw [norm_mul, norm_star]
        exact mul_le_mul (hC₁ x) (hD₁ x) (norm_nonneg (g k₁ x)) hC₁_nn⟩
    have hb3 : ∃ C, ∀ x, ‖S_fn k₂ x * star (g k₂ x)‖ ≤ C :=
      ⟨C₂ * D₂, fun x ↦ by
        rw [norm_mul, norm_star]
        exact mul_le_mul (hC₂ x) (hD₂ x) (norm_nonneg (g k₂ x)) hC₂_nn⟩
    have hb4 : ∃ C, ∀ x, ‖star (S_fn k₂ x) * g k₂ x‖ ≤ C :=
      ⟨C₂ * D₂, fun x ↦ by
        rw [norm_mul, norm_star]
        exact mul_le_mul (hC₂ x) (hD₂ x) (norm_nonneg (g k₂ x)) hC₂_nn⟩
    have hint_sum2 : ∀ (F₁ F₂ : ℝ → ℂ), (∃ C₁, ∀ x, ‖F₁ x‖ ≤ C₁) → Measurable F₁ →
        (∃ C₂, ∀ x, ‖F₂ x‖ ≤ C₂) → Measurable F₂ →
        ∫ x, (F₁ x + F₂ x) ∂unitIntervalVolume =
          (∫ x, F₁ x ∂unitIntervalVolume) + ∫ x, F₂ x ∂unitIntervalVolume :=
      fun F₁ F₂ hC₁ hm₁ hC₂ hm₂ ↦
        integral_add
          ((hint_part F₁ (fun _ ↦ 1) hC₁ hm₁ ⟨1, fun _ ↦ by simp⟩ measurable_const).congr
            (Filter.Eventually.of_forall fun _ ↦ mul_one _))
          ((hint_part F₂ (fun _ ↦ 1) hC₂ hm₂ ⟨1, fun _ ↦ by simp⟩ measurable_const).congr
            (Filter.Eventually.of_forall fun _ ↦ mul_one _))
    have hb_prod1 : ∃ C, ∀ x,
        ‖S_fn k₁ x * star (g k₁ x) * (S_fn k₂ x * star (g k₂ x))‖ ≤ C :=
      ⟨(C₁ * D₁) * (C₂ * D₂), fun x ↦ by
        rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star]
        exact mul_le_mul (mul_le_mul (hC₁ x) (hD₁ x) (norm_nonneg _) hC₁_nn)
          (mul_le_mul (hC₂ x) (hD₂ x) (norm_nonneg _) hC₂_nn) (by positivity)
          (mul_nonneg hC₁_nn (le_trans (norm_nonneg _) (hD₁ 0)))⟩
    have hb_prod2 : ∃ C, ∀ x,
        ‖S_fn k₁ x * star (g k₁ x) * (star (S_fn k₂ x) * g k₂ x)‖ ≤ C :=
      ⟨(C₁ * D₁) * (C₂ * D₂), fun x ↦ by
        rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star]
        exact mul_le_mul (mul_le_mul (hC₁ x) (hD₁ x) (norm_nonneg _) hC₁_nn)
          (mul_le_mul (hC₂ x) (hD₂ x) (norm_nonneg _) hC₂_nn) (by positivity)
          (mul_nonneg hC₁_nn (le_trans (norm_nonneg _) (hD₁ 0)))⟩
    have hb_prod3 : ∃ C, ∀ x,
        ‖star (S_fn k₁ x) * g k₁ x * (S_fn k₂ x * star (g k₂ x))‖ ≤ C :=
      ⟨(C₁ * D₁) * (C₂ * D₂), fun x ↦ by
        rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star]
        exact mul_le_mul (mul_le_mul (hC₁ x) (hD₁ x) (norm_nonneg _) hC₁_nn)
          (mul_le_mul (hC₂ x) (hD₂ x) (norm_nonneg _) hC₂_nn) (by positivity)
          (mul_nonneg hC₁_nn (le_trans (norm_nonneg _) (hD₁ 0)))⟩
    have hb_prod4 : ∃ C, ∀ x,
        ‖star (S_fn k₁ x) * g k₁ x * (star (S_fn k₂ x) * g k₂ x)‖ ≤ C :=
      ⟨(C₁ * D₁) * (C₂ * D₂), fun x ↦ by
        rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star]
        exact mul_le_mul (mul_le_mul (hC₁ x) (hD₁ x) (norm_nonneg _) hC₁_nn)
          (mul_le_mul (hC₂ x) (hD₂ x) (norm_nonneg _) hC₂_nn) (by positivity)
          (mul_nonneg hC₁_nn (le_trans (norm_nonneg _) (hD₁ 0)))⟩
    have hb_sum1 : ∃ C, ∀ x,
        ‖S_fn k₁ x * star (g k₁ x) * (S_fn k₂ x * star (g k₂ x)) +
          S_fn k₁ x * star (g k₁ x) * (star (S_fn k₂ x) * g k₂ x)‖ ≤ C := by
      obtain ⟨A₁, hA₁⟩ := hb_prod1
      obtain ⟨A₂, hA₂⟩ := hb_prod2
      exact ⟨A₁ + A₂, fun x ↦ (norm_add_le _ _).trans (add_le_add (hA₁ x) (hA₂ x))⟩
    have hb_sum2 : ∃ C, ∀ x,
        ‖star (S_fn k₁ x) * g k₁ x * (S_fn k₂ x * star (g k₂ x)) +
          star (S_fn k₁ x) * g k₁ x * (star (S_fn k₂ x) * g k₂ x)‖ ≤ C := by
      obtain ⟨A₃, hA₃⟩ := hb_prod3
      obtain ⟨A₄, hA₄⟩ := hb_prod4
      exact ⟨A₃ + A₄, fun x ↦ (norm_add_le _ _).trans (add_le_add (hA₃ x) (hA₄ x))⟩
    have hsplit : (fun x ↦ (S_fn k₁ x * star (g k₁ x) + star (S_fn k₁ x) * g k₁ x) *
          (S_fn k₂ x * star (g k₂ x) + star (S_fn k₂ x) * g k₂ x)) =
        fun x ↦ (S_fn k₁ x * star (g k₁ x) * (S_fn k₂ x * star (g k₂ x)) +
            S_fn k₁ x * star (g k₁ x) * (star (S_fn k₂ x) * g k₂ x)) +
          (star (S_fn k₁ x) * g k₁ x * (S_fn k₂ x * star (g k₂ x)) +
            star (S_fn k₁ x) * g k₁ x * (star (S_fn k₂ x) * g k₂ x)) := by ext x; ring
    rw [hsplit,
      hint_sum2 _ _ hb_sum1
        (show Measurable _ from (hm1.mul hm3).add (hm1.mul hm4))
        hb_sum2
        (show Measurable _ from (hm2.mul hm3).add (hm2.mul hm4)),
      hint_sum2 _ _ hb_prod1 (show Measurable _ from hm1.mul hm3)
        hb_prod2 (show Measurable _ from hm1.mul hm4),
      hint_sum2 _ _ hb_prod3 (show Measurable _ from hm2.mul hm3)
        hb_prod4 (show Measurable _ from hm2.mul hm4)]
    simp_rw [hsS_eq, hsg_eq, hS_eq, hg_eq]
    simp only [Function.comp_apply] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    simp
  have hstep : ∀ k ∈ Finset.Icc M N, ‖S_lp k‖ ^ 2 ≤ B + 2 * Mstar * Real.sqrt B := by
    intro k hk
    have hMk : M ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have htele : ∀ x : ℝ, ‖S_fn k x‖ ^ 2 =
        (∑ m ∈ Finset.Ico M k, ‖g m x‖ ^ 2) + ∑ m ∈ Finset.Ico M k, R m x := by
      intro x
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hMk
      clear hk hMk
      induction j with
      | zero => simp [S_fn]
      | succ j ih =>
        have hstep_S : S_fn (M + (j + 1)) x = S_fn (M + j) x + g (M + j) x := by
          dsimp only [S_fn]
          rw [show M + (j + 1) = (M + j) + 1 by omega,
            Finset.sum_Ico_succ_top (by omega)]
        rw [hstep_S, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
          Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ih (by omega),
          show M + (j + 1) = (M + j) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
        have hinner : 2 * (S_fn (M + j) x * (starRingEnd ℂ) (g (M + j) x)).re =
            R (M + j) x := rfl
        linarith
    have hS_norm_sq : ‖S_lp k‖ ^ 2 = Real.sqrt (∫ x, (‖S_fn k x‖ ^ 2) ^ 2 ∂unitIntervalVolume) := by
      have h4 := l4_norm_pow_four (S_lp k)
      have hcongr : ∫ x, ‖(S_lp k : ℝ → ℂ) x‖ ^ 4 ∂unitIntervalVolume =
          ∫ x, (‖S_fn k x‖ ^ 2) ^ 2 ∂unitIntervalVolume :=
        integral_congr_ae ((hae_S k).mono fun x hx ↦ by dsimp only; rw [hx]; ring)
      rw [hcongr] at h4
      rw [← h4, show ‖S_lp k‖ ^ 4 = (‖S_lp k‖ ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg _)]
    have hint_R2 : ∀ m ∈ Finset.Ico M k, Integrable (fun x ↦ R m x ^ 2)
        unitIntervalVolume := fun m _ ↦ by
      obtain ⟨C₁, hC₁⟩ := hbdd_S m; obtain ⟨C₂, hC₂⟩ := hbdd_g m
      have hC₁_nn : 0 ≤ C₁ := le_trans (norm_nonneg _) (hC₁ 0)
      have hR_le : ∀ x, |R m x| ≤ 2 * (C₁ * C₂) := fun x ↦ by
        dsimp only [R]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact (Complex.abs_re_le_norm _).trans (by
          rw [norm_mul, norm_star]; exact mul_le_mul (hC₁ x) (hC₂ x) (norm_nonneg _) hC₁_nn)
      exact Integrable.of_bound
        ((measurable_const.mul (Complex.continuous_re.measurable.comp
          ((hmeas_S m).mul (continuous_star.measurable.comp (hmeas_g m))))).pow_const 2
        ).aestronglyMeasurable ((2 * (C₁ * C₂)) ^ 2)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hR_le x) 2)
    have hL2_sum : ∀ (u v : ℝ → ℝ), MemLp u 2 unitIntervalVolume → MemLp v 2 unitIntervalVolume →
        Real.sqrt (∫ x, (u x + v x) ^ 2 ∂unitIntervalVolume) ≤
          Real.sqrt (∫ x, u x ^ 2 ∂unitIntervalVolume) +
          Real.sqrt (∫ x, v x ^ 2 ∂unitIntervalVolume) := by
      intro u v hu hv
      have htri := norm_add_le (hu.toLp u) (hv.toLp v)
      have hnorm_eq : ∀ (w : ℝ → ℝ) (hw : MemLp w 2 unitIntervalVolume),
          ‖hw.toLp w‖ = Real.sqrt (∫ x, w x ^ 2 ∂unitIntervalVolume) := fun w hw ↦ by
        rw [Lp.norm_def, eLpNorm_congr_ae hw.coeFn_toLp,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
            hw.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.toReal_rpow, ← one_div, ← Real.sqrt_eq_rpow]
        congr 1
        have hint : Integrable (fun x ↦ w x ^ 2) unitIntervalVolume := by
          have h := hw.integrable_sq; simpa using h
        rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          hint.aestronglyMeasurable]
        congr 1; refine lintegral_congr fun x ↦ ?_
        rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
          (by norm_num)]
        norm_cast; simp [sq_abs]
      have hadd_lp : hu.toLp u + hv.toLp v = (hu.add hv).toLp (u + v) := by
        rw [Lp.ext_iff]
        filter_upwards [Lp.coeFn_add (hu.toLp u) (hv.toLp v), hu.coeFn_toLp, hv.coeFn_toLp,
          (hu.add hv).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, Pi.add_apply, h2, h3]
      rw [hadd_lp, hnorm_eq (u + v) (hu.add hv), hnorm_eq u hu, hnorm_eq v hv] at htri
      simpa [Pi.add_apply] using htri
    have hmem_sq_g : ∀ m ∈ Finset.Ico M k,
        MemLp (fun x ↦ ‖g m x‖ ^ 2) 2 unitIntervalVolume := fun m _ ↦ by
      obtain ⟨C, hC⟩ := hbdd_g m
      exact MemLp.of_bound ((hmeas_g m).norm.pow_const 2).aestronglyMeasurable (C ^ 2)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2)
    have hmem_R : ∀ m ∈ Finset.Ico M k, MemLp (R m) 2 unitIntervalVolume := fun m _ ↦ by
      obtain ⟨C₁, hC₁⟩ := hbdd_S m; obtain ⟨C₂, hC₂⟩ := hbdd_g m
      have hC₁_nn : 0 ≤ C₁ := le_trans (norm_nonneg _) (hC₁ 0)
      exact MemLp.of_bound
        (measurable_const.mul (Complex.continuous_re.measurable.comp
          ((hmeas_S m).mul (continuous_star.measurable.comp (hmeas_g m))))).aestronglyMeasurable
        (2 * (C₁ * C₂)) (Filter.Eventually.of_forall fun x ↦ by
          dsimp only [R]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact (Complex.abs_re_le_norm _).trans (by
            rw [norm_mul, norm_star]; exact mul_le_mul (hC₁ x) (hC₂ x) (norm_nonneg _) hC₁_nn))
    have hmem_finset : ∀ (s : Finset ℕ) (φ : ℕ → ℝ → ℝ),
        (∀ m ∈ s, MemLp (φ m) 2 unitIntervalVolume) →
        MemLp (fun x ↦ ∑ m ∈ s, φ m x) 2 unitIntervalVolume := fun s φ hφ ↦ by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact MemLp.zero
      | @insert a s has ih =>
        have ha := hφ a (Finset.mem_insert_self a s)
        have hs' : ∀ m ∈ s, MemLp (φ m) 2 unitIntervalVolume :=
          fun m hm ↦ hφ m (Finset.mem_insert_of_mem hm)
        simp only [Finset.sum_insert has]
        exact ha.add (ih hs')
    have hmem_sum1 : MemLp (fun x ↦ ∑ m ∈ Finset.Ico M k, ‖g m x‖ ^ 2) 2 unitIntervalVolume :=
      hmem_finset (Finset.Ico M k) (fun m x ↦ ‖g m x‖ ^ 2) hmem_sq_g
    have hmem_sum2 : MemLp (fun x ↦ ∑ m ∈ Finset.Ico M k, R m x) 2 unitIntervalVolume :=
      hmem_finset (Finset.Ico M k) R hmem_R
    have hpart1 : Real.sqrt (∫ x, (∑ m ∈ Finset.Ico M k, ‖g m x‖ ^ 2) ^ 2
        ∂unitIntervalVolume) ≤ B := by
      have htri_fin : ∀ s : Finset ℕ, (∀ m ∈ s, MemLp (fun x ↦ ‖g m x‖ ^ 2) 2 unitIntervalVolume) →
          Real.sqrt (∫ x, (∑ m ∈ s, ‖g m x‖ ^ 2) ^ 2 ∂unitIntervalVolume) ≤
            ∑ m ∈ s, Real.sqrt (∫ x, (‖g m x‖ ^ 2) ^ 2 ∂unitIntervalVolume) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          have ha := hs a (Finset.mem_insert_self a s)
          have hs' : ∀ m ∈ s, MemLp (fun x ↦ ‖g m x‖ ^ 2) 2 unitIntervalVolume :=
            fun m hm ↦ hs m (Finset.mem_insert_of_mem hm)
          have hms : MemLp (fun x ↦ ∑ m ∈ s, ‖g m x‖ ^ 2) 2 unitIntervalVolume :=
            hmem_finset s (fun m x ↦ ‖g m x‖ ^ 2) hs'
          simp_rw [Finset.sum_insert has]
          exact (hL2_sum _ _ ha hms).trans (add_le_add_right (ih hs') _)
      refine (htri_fin (Finset.Ico M k) hmem_sq_g).trans ?_
      have hterm : ∀ m ∈ Finset.Ico M k,
          Real.sqrt (∫ x, (‖g m x‖ ^ 2) ^ 2 ∂unitIntervalVolume) ≤
            ∑ s ∈ Finset.range (2 ^ (4 * m)), ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2 := by
        intro m _
        have h4 := l4_norm_pow_four (blockOp m f)
        have hcongr : ∫ x, ‖(blockOp m f : ℝ → ℂ) x‖ ^ 4 ∂unitIntervalVolume =
            ∫ x, (‖g m x‖ ^ 2) ^ 2 ∂unitIntervalVolume :=
          integral_congr_ae ((ae_blockOp m f).mono fun x hx ↦ by dsimp only [g]; rw [hx]; ring)
        rw [hcongr] at h4
        rw [← h4, show ‖blockOp m f‖ ^ 4 = (‖blockOp m f‖ ^ 2) ^ 2 by ring,
          Real.sqrt_sq (sq_nonneg _)]
        exact norm_blockOp_sq_le m f
      exact (Finset.sum_le_sum hterm).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hkN)
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hpart2 : Real.sqrt (∫ x, (∑ m ∈ Finset.Ico M k, R m x) ^ 2 ∂unitIntervalVolume) ≤
        2 * Mstar * Real.sqrt B := by
      have hsq_sum : ∫ x, (∑ m ∈ Finset.Ico M k, R m x) ^ 2 ∂unitIntervalVolume =
          ∑ m ∈ Finset.Ico M k, ∫ x, R m x ^ 2 ∂unitIntervalVolume := by
        have hexp : (fun x ↦ (∑ m ∈ Finset.Ico M k, R m x) ^ 2) =
            fun x ↦ ∑ m₁ ∈ Finset.Ico M k, ∑ m₂ ∈ Finset.Ico M k, R m₁ x * R m₂ x := by
          ext x; rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
        have hint_RR : ∀ m₁ m₂, Integrable (fun x ↦ R m₁ x * R m₂ x) unitIntervalVolume := by
          intro m₁ m₂
          obtain ⟨C₁, hC₁⟩ := hbdd_S m₁; obtain ⟨D₁, hD₁⟩ := hbdd_g m₁
          obtain ⟨C₂, hC₂⟩ := hbdd_S m₂; obtain ⟨D₂, hD₂⟩ := hbdd_g m₂
          have hC₁_nn : 0 ≤ C₁ := le_trans (norm_nonneg _) (hC₁ 0)
          have hC₂_nn : 0 ≤ C₂ := le_trans (norm_nonneg _) (hC₂ 0)
          have hmR : ∀ m, Measurable (R m) := fun m ↦
            measurable_const.mul (Complex.continuous_re.measurable.comp
              ((hmeas_S m).mul (continuous_star.measurable.comp (hmeas_g m))))
          refine Integrable.of_bound ((hmR m₁).mul (hmR m₂)).aestronglyMeasurable
            ((2 * (C₁ * D₁)) * (2 * (C₂ * D₂))) (Filter.Eventually.of_forall fun x ↦ ?_)
          rw [norm_mul]
          have hb : ∀ (m : ℕ) (C D : ℝ), 0 ≤ C → (∀ y, ‖S_fn m y‖ ≤ C) → (∀ y, ‖g m y‖ ≤ D) →
              ‖R m x‖ ≤ 2 * (C * D) := fun m C D hCn hCS hCg ↦ by
            dsimp only [R]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact (Complex.abs_re_le_norm _).trans (by
              rw [norm_mul, norm_star]; exact mul_le_mul (hCS x) (hCg x) (norm_nonneg _) hCn)
          exact mul_le_mul (hb m₁ C₁ D₁ hC₁_nn hC₁ hD₁) (hb m₂ C₂ D₂ hC₂_nn hC₂ hD₂)
            (norm_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg hC₁_nn
              (le_trans (norm_nonneg _) (hD₁ 0))))
        have hint_sum_RR : ∀ m₁, Integrable (fun x ↦ ∑ m₂ ∈ Finset.Ico M k, R m₁ x * R m₂ x)
            unitIntervalVolume := fun m₁ ↦ by
          induction Finset.Ico M k using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (hint_RR m₁ a).add ih
        rw [hexp, integral_finsetSum (Finset.Ico M k) fun m₁ _ ↦ hint_sum_RR m₁]
        refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
        rw [integral_finsetSum (Finset.Ico M k) (fun m₂ _ ↦ hint_RR m₁ m₂),
          Finset.sum_eq_single m₁]
        · simp_rw [sq]
        · intro m₂ _ hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have heq : (fun x ↦ R m₁ x * R m₂ x) = fun x ↦ R m₂ x * R m₁ x := by
              ext x; ring
            rw [heq]; exact horth_R m₂ m₁ hlt
          · exact horth_R m₁ m₂ hgt
        · intro hnot; exact (hnot hm₁).elim
      have hterm_R : ∀ m ∈ Finset.Ico M k,
          ∫ x, R m x ^ 2 ∂unitIntervalVolume ≤
            4 * Mstar ^ 2 *
              ∑ s ∈ Finset.range (2 ^ (4 * m)), ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2 := by
        intro m hm
        have hm_Icc : m ∈ Finset.Icc M N :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm).1, le_trans (Finset.mem_Ico.mp hm).2.le hkN⟩
        have hR_le : ∀ x : ℝ, R m x ^ 2 ≤ 4 * (‖S_fn m x‖ ^ 2 * ‖g m x‖ ^ 2) := fun x ↦ by
          have habs : |R m x| ≤ 2 * (‖S_fn m x‖ * ‖g m x‖) := by
            dsimp only [R]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star])
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
        have hint_Sg : Integrable (fun x ↦ ‖S_fn m x‖ ^ 2 * ‖g m x‖ ^ 2) unitIntervalVolume := by
          obtain ⟨C₁, hC₁⟩ := hbdd_S m; obtain ⟨C₂, hC₂⟩ := hbdd_g m
          exact Integrable.of_bound
            (((hmeas_S m).norm.pow_const 2).mul ((hmeas_g m).norm.pow_const 2)).aestronglyMeasurable
            (C₁ ^ 2 * C₂ ^ 2) (Filter.Eventually.of_forall fun x ↦ by
              rw [Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC₁ x) 2)
                (pow_le_pow_left₀ (norm_nonneg _) (hC₂ x) 2) (sq_nonneg _) (sq_nonneg _))
        have hcs_int : ∫ x, ‖S_fn m x‖ ^ 2 * ‖g m x‖ ^ 2 ∂unitIntervalVolume ≤
            ‖S_lp m‖ ^ 2 * ‖blockOp m f‖ ^ 2 := by
          have h1 : MemLp (fun x ↦ ‖S_fn m x‖ ^ 2) 2 unitIntervalVolume := by
            obtain ⟨C₁, hC₁⟩ := hbdd_S m
            exact MemLp.of_bound ((hmeas_S m).norm.pow_const 2).aestronglyMeasurable (C₁ ^ 2)
              (Filter.Eventually.of_forall fun x ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                exact pow_le_pow_left₀ (norm_nonneg _) (hC₁ x) 2)
          have h2 : MemLp (fun x ↦ ‖g m x‖ ^ 2) 2 unitIntervalVolume := hmem_sq_g m hm
          have hcs := abs_real_inner_le_norm (h1.toLp (fun x ↦ ‖S_fn m x‖ ^ 2))
            (h2.toLp (fun x ↦ ‖g m x‖ ^ 2))
          have hinner_eq : ⟪h1.toLp (fun x ↦ ‖S_fn m x‖ ^ 2),
              h2.toLp (fun x ↦ ‖g m x‖ ^ 2)⟫_ℝ =
              ∫ x, ‖S_fn m x‖ ^ 2 * ‖g m x‖ ^ 2 ∂unitIntervalVolume := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with x hx1 hx2
            simp [hx1, hx2, mul_comm]
          have hnS : ‖h1.toLp (fun x ↦ ‖S_fn m x‖ ^ 2)‖ = ‖S_lp m‖ ^ 2 := by
            have h4 := l4_norm_pow_four (S_lp m)
            have hcongr : ∫ x, ‖(S_lp m : ℝ → ℂ) x‖ ^ 4 ∂unitIntervalVolume =
                ∫ x, (‖S_fn m x‖ ^ 2) ^ 2 ∂unitIntervalVolume :=
              integral_congr_ae ((hae_S m).mono fun x hx ↦ by dsimp only; rw [hx]; ring)
            rw [hcongr] at h4
            rw [Lp.norm_def, eLpNorm_congr_ae h1.coeFn_toLp,
              eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
                h1.aestronglyMeasurable]
            simp only [ENNReal.toReal_ofNat, one_div]
            rw [← ENNReal.toReal_rpow, ← one_div, ← Real.sqrt_eq_rpow]
            have hint : Integrable (fun x ↦ (‖S_fn m x‖ ^ 2) ^ 2) unitIntervalVolume := by
              simpa using h1.integrable_sq
            have hlint : (∫⁻ x, ‖‖S_fn m x‖ ^ 2‖ₑ ^ (2 : ℝ) ∂unitIntervalVolume).toReal =
                ∫ x, (‖S_fn m x‖ ^ 2) ^ 2 ∂unitIntervalVolume := by
              rw [integral_eq_lintegral_of_nonneg_ae
                (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint.aestronglyMeasurable]
              congr 1; refine lintegral_congr fun x ↦ ?_
              rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
                ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num)]
              norm_cast
            rw [hlint, ← h4, show ‖S_lp m‖ ^ 4 = (‖S_lp m‖ ^ 2) ^ 2 by ring,
              Real.sqrt_sq (sq_nonneg _)]
          have hng : ‖h2.toLp (fun x ↦ ‖g m x‖ ^ 2)‖ = ‖blockOp m f‖ ^ 2 := by
            have h4 := l4_norm_pow_four (blockOp m f)
            have hcongr : ∫ x, ‖(blockOp m f : ℝ → ℂ) x‖ ^ 4 ∂unitIntervalVolume =
                ∫ x, (‖g m x‖ ^ 2) ^ 2 ∂unitIntervalVolume :=
              integral_congr_ae ((ae_blockOp m f).mono fun x hx ↦ by dsimp only [g]; rw [hx]; ring)
            rw [hcongr] at h4
            rw [Lp.norm_def, eLpNorm_congr_ae h2.coeFn_toLp,
              eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
                h2.aestronglyMeasurable]
            simp only [ENNReal.toReal_ofNat, one_div]
            rw [← ENNReal.toReal_rpow, ← one_div, ← Real.sqrt_eq_rpow]
            have hint : Integrable (fun x ↦ (‖g m x‖ ^ 2) ^ 2) unitIntervalVolume := by
              simpa using h2.integrable_sq
            have hlint : (∫⁻ x, ‖‖g m x‖ ^ 2‖ₑ ^ (2 : ℝ) ∂unitIntervalVolume).toReal =
                ∫ x, (‖g m x‖ ^ 2) ^ 2 ∂unitIntervalVolume := by
              rw [integral_eq_lintegral_of_nonneg_ae
                (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint.aestronglyMeasurable]
              congr 1; refine lintegral_congr fun x ↦ ?_
              rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
                ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num)]
              norm_cast
            rw [hlint, ← h4, show ‖blockOp m f‖ ^ 4 = (‖blockOp m f‖ ^ 2) ^ 2 by ring,
              Real.sqrt_sq (sq_nonneg _)]
          rw [hinner_eq, hnS, hng] at hcs
          exact (le_abs_self _).trans hcs
        have hmono : ∫ x, R m x ^ 2 ∂unitIntervalVolume ≤
            4 * ∫ x, ‖S_fn m x‖ ^ 2 * ‖g m x‖ ^ 2 ∂unitIntervalVolume := by
          rw [← integral_const_mul]
          exact integral_mono (hint_R2 m hm) (hint_Sg.const_mul 4) hR_le
        refine hmono.trans ?_
        have hSm : ‖S_lp m‖ ^ 2 ≤ Mstar ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hle_Mstar m hm_Icc) 2
        have hgm := norm_blockOp_sq_le m f
        calc 4 * ∫ x, ‖S_fn m x‖ ^ 2 * ‖g m x‖ ^ 2 ∂unitIntervalVolume
            ≤ 4 * (‖S_lp m‖ ^ 2 * ‖blockOp m f‖ ^ 2) := by gcongr
          _ ≤ 4 * (Mstar ^ 2 * ∑ s ∈ Finset.range (2 ^ (4 * m)),
                ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2) := by gcongr
          _ = 4 * Mstar ^ 2 * ∑ s ∈ Finset.range (2 ^ (4 * m)),
                ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2 := by ring
      have htot : ∫ x, (∑ m ∈ Finset.Ico M k, R m x) ^ 2 ∂unitIntervalVolume ≤
          (2 * Mstar) ^ 2 * B := by
        rw [hsq_sum]
        calc ∑ m ∈ Finset.Ico M k, ∫ x, R m x ^ 2 ∂unitIntervalVolume
            ≤ ∑ m ∈ Finset.Ico M k, 4 * Mstar ^ 2 *
                ∑ s ∈ Finset.range (2 ^ (4 * m)), ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2 :=
              Finset.sum_le_sum hterm_R
          _ = (2 * Mstar) ^ 2 * ∑ m ∈ Finset.Ico M k,
                ∑ s ∈ Finset.range (2 ^ (4 * m)), ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2 := by
              rw [← Finset.mul_sum]; ring
          _ ≤ (2 * Mstar) ^ 2 * B := by
              gcongr
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hkN)
                fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      refine (Real.sqrt_le_sqrt htot).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    rw [hS_norm_sq]
    simp_rw [htele]
    exact (hL2_sum _ _ hmem_sum1 hmem_sum2).trans (add_le_add hpart1 hpart2)
  have hMstar_sq : Mstar ^ 2 ≤ B + 2 * Mstar * Real.sqrt B := by
    have hMstar_le : Mstar ≤ Real.sqrt (B + 2 * Mstar * Real.sqrt B) := by
      refine Finset.sup'_le _ _ fun k hk ↦ ?_
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (hstep k hk)
    exact (Real.le_sqrt hMstar_nn (by positivity)).mp hMstar_le
  have hMstar_bound : Mstar ≤ 3 * Real.sqrt B := by
    have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_nn
    have h0 : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
    nlinarith [sq_nonneg (Mstar - Real.sqrt B), hMstar_sq, hsqB, h0, hMstar_nn]
  exact (hle_Mstar N (Finset.right_mem_Icc.mpr hMN.le)).trans hMstar_bound

end VanishingSymbolBlocks

end Papers.arxiv_2602_22844

end
