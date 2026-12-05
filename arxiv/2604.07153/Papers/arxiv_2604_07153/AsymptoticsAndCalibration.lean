module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Lacroix, Bertrand Michel, Franck
   Picard, Vincent Rivoirard, "Non-asymptotic two-sample kernel testing with the spectrally
   truncated normalized MMD", arXiv:2604.07153, https://arxiv.org/abs/2604.07153. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07153.MainTheorems
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Asymptotic Regimes (Propositions 1–2) and Data-Driven Calibration (Section 4.2)

Formalizes under standard Lean axioms Sections 3.4 and 4.1–4.2 of `arXiv:2604.07153v1`:

1. **Proposition 1 (`\label{prop: asymp1}` / `\label{asymptotic_regime_with_delta_condition}`,
   lines 395–421)**:
   * `prop1_forward_nonasymptotic`, `prop1_converse_nonasymptotic`, `prop1_asymptotic_regime`, and
     `prop1_log_regime` (including the corrected `M_k` scale on `λ_t`).
2. **Proposition 2 (`\label{Condition_simplification}`, lines 431–451)**:
   * `prop2_forward_nonasymptotic`, `prop2_converse_and_calibrated_quantile`, and
     `prop2_converse_maxCalibratedQuantile_pointwise` (eqs. `(434)` and `(440)` at
     `δ = log (9 T / α)`).
3. **Data-Driven Selection and Calibration (Section 4.2, lines 463–503)**:
   * `selectedTruncation_le_two_mul`, `lt_selectedTruncation_spec`, `pos_of_lt_selectedTruncation`,
     `one_le_selectedTruncation_iff_of_bddAbove`, `one_le_selectedTruncation_empirical_iff`,
     `not_dataDrivenRejects_of_selectedTruncation_eq_zero`, `dataDriven_empiricalQuantile_bounds`,
     `dataDriven_empiricalQuantile_half_bounds`, `dataDriven_empiricalQuantile_strict_lt`, and
     `dataDriven_empiricalQuantile_tendsto_zero_and_top`.

## Source correspondence

* `KernelTesting_arxiv.tex` (`arXiv:2604.07153v1`), Section 3.4
  (`\label{prop: asymp1}`, lines 395–421), Section 4.1 (`\label{Condition_simplification}`,
  lines 431–460), Section 4.2 (`\label{eq:rhofinal}`, lines 463–503), and
  Appendix C.2.
-/

public section

namespace Papers.arxiv_2604_07153

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped RealInnerProductSpace BigOperators

/-! ### 1. Asymptotic Regime (Proposition 1) -/

section Proposition1Asymptotic

private lemma quantileTermK2_div_sqrt_le {n : ℕ} {Mk δ : ℝ} (hMk : 0 ≤ Mk) (hδ1 : 1 ≤ δ) :
    quantileTermK2 n Mk δ / √δ ≤ 36 * Mk ^ ((3 : ℝ) / 2) * √(δ / (n : ℝ)) := by
  have hδ_pos : 0 < δ := by linarith
  have hsqrtδ_ge : 1 ≤ √δ := Real.le_sqrt_of_sq_le (by linarith)
  have hsqrt2_gt : (1.41 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_lt : √2 < (1.42 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1 : 1 + √(2 * δ) ≤ 2.42 * √δ := by
    rw [Real.sqrt_mul zero_le_two δ]
    calc 1 + √2 * √δ ≤ √δ + 1.42 * √δ :=
          add_le_add hsqrtδ_ge (mul_le_mul_of_nonneg_right hsqrt2_lt.le (Real.sqrt_nonneg _))
      _ = 2.42 * √δ := by ring
  have hinv2 : 1 / √2 ≤ 1 / (1.41 : ℝ) :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) hsqrt2_gt.le
  have h2 : 1 + √(δ / 2) ≤ (1 + 1 / (1.41 : ℝ)) * √δ := by
    rw [Real.sqrt_div hδ_pos.le 2]
    calc 1 + √δ / √2 = 1 + (1 / √2) * √δ := by ring
      _ ≤ √δ + (1 / (1.41 : ℝ)) * √δ := by gcongr
      _ = (1 + 1 / (1.41 : ℝ)) * √δ := by ring
  have hcoeff : 12 * ((2.42 : ℝ) * (1 + 1 / (1.41 : ℝ)) / (1.41 : ℝ)) ≤ 36 := by norm_num
  have hden_le : 1 / √(2 * (n : ℝ)) ≤ (1 / (1.41 : ℝ)) / √(n : ℝ) := by
    rw [Real.sqrt_mul zero_le_two (n : ℝ), div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hinv2 (Real.sqrt_nonneg _)
  rw [quantileTermK2_def]
  calc (12 * Mk ^ ((3 : ℝ) / 2) / √(2 * (n : ℝ))) * (1 + √(2 * δ)) * (1 + √(δ / 2)) / √δ
      = (12 * Mk ^ ((3 : ℝ) / 2)) * (1 / √(2 * (n : ℝ))) * (1 + √(2 * δ)) *
          (1 + √(δ / 2)) / √δ := by ring
    _ ≤ (12 * Mk ^ ((3 : ℝ) / 2)) * ((1 / (1.41 : ℝ)) / √(n : ℝ)) * (2.42 * √δ) *
          ((1 + 1 / (1.41 : ℝ)) * √δ) / √δ := by gcongr
    _ = (12 * ((2.42 : ℝ) * (1 + 1 / (1.41 : ℝ)) / (1.41 : ℝ))) * Mk ^ ((3 : ℝ) / 2) *
          (√δ / √(n : ℝ)) := by field_simp [(Real.sqrt_pos.mpr hδ_pos).ne']
    _ ≤ 36 * Mk ^ ((3 : ℝ) / 2) * √(δ / (n : ℝ)) := by
        rw [← Real.sqrt_div hδ_pos.le (n : ℝ)]; gcongr

/-- Explicit non-asymptotic forward implication of Proposition 1
(`\label{asymptotic_regime_with_delta_condition}`, lines 396–413): under `(A₂)`, `(SP1)`, `(SP2)`,
and `1 ≤ δ`, we deduce `λ_t Δ_t ≥ 12 √2 M_k^2 √(δ/n)`, the `M_k`-rescaled eigenvalue lower bound
`λ_t ≥ √(24 √2) M_k (δ/n)^{1/4}` (see `README.md`), and `(SP3)` with explicit constant `1 / 3`. -/
theorem prop1_forward_nonasymptotic {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {δ : ℝ} (hδ1 : 1 ≤ δ)
    (hsp1 : SpectralGapCondition n T Mk δ (spectralHalfGap (covOp H P)))
    (hsp2 : EigenvalueCondition n T Mk δ (opEigenvalue (covOp H P))
      (spectralHalfGap (covOp H P))) :
    let lam := opEigenvalue (covOp H P)
    let Δ := spectralHalfGap (covOp H P)
    (∀ t < T, 12 * √2 * Mk ^ 2 * √(δ / (n : ℝ)) ≤ lam t * Δ t) ∧
      (∀ t < T, √(24 * √2) * Mk * (δ / (n : ℝ)) ^ ((1 : ℝ) / 4) ≤ lam t) ∧
      SimplifiedQuantileCondition (1 / 3) n T Mk δ lam Δ := by
  let SigmaOp := covOp H P
  let lam := opEigenvalue SigmaOp
  let Δ := spectralHalfGap SigmaOp
  have hMk_nn : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  have hΔ0_le : Δ 0 ≤ Mk / 2 :=
    (spectralHalfGap_le_opEigenvalue_div_two SigmaOp 0).trans
      (div_le_div_of_nonneg_right (opEigenvalue_covOp_le H P hMk hφ 0) zero_le_two)
  have hMk_pos : 0 < Mk := by
    rcases eq_or_lt_of_le hMk_nn with h0 | hpos
    · have hgap0 := (spectralGapCondition_iff.mp hsp1) 0 hT
      rw [← h0] at hgap0 hΔ0_le
      simp only [mul_zero, zero_div, zero_mul] at hgap0
      linarith
    · exact hpos
  have hδ : 0 < δ := by linarith
  have hn2 : 2 ≤ n := n_ge_two_of_spectralGapCondition hMk_pos hδ hn hΔ0_le
    ((spectralGapCondition_iff.mp hsp1) 0 hT)
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hratio : (1 / 2 : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) :=
    (le_div_iff₀ (by linarith)).mpr (by linarith)
  have h12_div : 12 / √2 = 6 * √2 := by
    rw [div_eq_iff (by positivity)]; symm
    calc 6 * √2 * √2 = 6 * (√2 * √2) := by ring
      _ = 12 := by rw [Real.mul_self_sqrt zero_le_two]; norm_num
  have h24_div : 24 / √2 = 12 * √2 := by
    calc (24 : ℝ) / √2 = 2 * (12 / √2) := by ring
      _ = 2 * (6 * √2) := by rw [h12_div]
      _ = 12 * √2 := by ring
  have hk1_lb : ∀ t < T,
      8 * Mk * √(δ / (n : ℝ)) + (12 * √2 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) ≤
        quantileTermK1 n Mk δ (Δ t) := fun t ht ↦ by
    have hΔ_pos : 0 < Δ t :=
      lt_of_le_of_lt (by positivity) ((spectralGapCondition_iff.mp hsp1) t ht)
    have ht1 : 8 * Mk * √(δ / (n : ℝ)) ≤
        4 * Mk * (1 + 2 * (((n : ℝ) - 1) / (n : ℝ))) * √(δ / (n : ℝ)) := by
      calc 8 * Mk * √(δ / (n : ℝ)) = 4 * Mk * 2 * √(δ / (n : ℝ)) := by ring
        _ ≤ 4 * Mk * (1 + 2 * (((n : ℝ) - 1) / (n : ℝ))) * √(δ / (n : ℝ)) := by
            gcongr; linarith
    have ht2 : (12 * √2 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) ≤
        (24 * Mk ^ 2 / Δ t) *
          (√2 * (1 + √(2 * δ)) / (n : ℝ) + (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) *
          (1 + √(δ / 2)) := by
      have hsq : 1 ≤ 4 * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 := by nlinarith [hratio]
      have hmid : 1 / √(n : ℝ) ≤
          √2 * (1 + √(2 * δ)) / (n : ℝ) + (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 := by
        have hpos1 : 0 ≤ √2 * (1 + √(2 * δ)) / (n : ℝ) := by positivity
        calc 1 / √(n : ℝ) = (1 / √(n : ℝ)) * 1 := (mul_one _).symm
          _ ≤ (1 / √(n : ℝ)) * (4 * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) := by gcongr
          _ = (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 := by ring
          _ ≤ _ := le_add_of_nonneg_left hpos1
      have hprod : (1 / √(n : ℝ)) * √(δ / 2) ≤
          (√2 * (1 + √(2 * δ)) / (n : ℝ) + (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) *
            (1 + √(δ / 2)) :=
        mul_le_mul hmid (by linarith) (by positivity) (by positivity)
      have heq : (24 * Mk ^ 2 / Δ t) * ((1 / √(n : ℝ)) * √(δ / 2)) =
          (12 * √2 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) := by
        rw [Real.sqrt_div hδ.le 2, Real.sqrt_div hδ.le (n : ℝ)]
        calc (24 * Mk ^ 2 / Δ t) * ((1 / √(n : ℝ)) * (√δ / √2))
            = (24 / √2) * (Mk ^ 2 / Δ t) * (√δ / √(n : ℝ)) := by ring
          _ = (12 * √2 * Mk ^ 2 / Δ t) * (√δ / √(n : ℝ)) := by rw [h24_div]; ring
      rw [← heq]
      calc (24 * Mk ^ 2 / Δ t) * ((1 / √(n : ℝ)) * √(δ / 2))
          ≤ (24 * Mk ^ 2 / Δ t) *
              ((√2 * (1 + √(2 * δ)) / (n : ℝ) +
                (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) * (1 + √(δ / 2))) := by gcongr
        _ = _ := by ring
    have ht3 : 0 ≤ (2 * Mk / (n : ℝ)) * (2 + √δ) ^ 2 := by positivity
    rw [quantileTermK1_def]; linarith
  have hmul : ∀ t < T, 12 * √2 * Mk ^ 2 * √(δ / (n : ℝ)) ≤ lam t * Δ t := fun t ht ↦ by
    have hΔ_pos : 0 < Δ t :=
      lt_of_le_of_lt (by positivity) ((spectralGapCondition_iff.mp hsp1) t ht)
    have hlt := (eigenvalueCondition_iff.mp hsp2) t ht
    have h1 := hk1_lb t ht
    have h8_nn : 0 ≤ 8 * Mk * √(δ / (n : ℝ)) := by positivity
    have hdiv_le : (12 * √2 * Mk ^ 2 * √(δ / (n : ℝ))) / Δ t ≤ lam t := by
      have hdiv_eq : (12 * √2 * Mk ^ 2 * √(δ / (n : ℝ))) / Δ t =
          (12 * √2 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) := by ring
      rw [hdiv_eq]; linarith
    exact (div_le_iff₀ hΔ_pos).mp hdiv_le
  refine ⟨hmul, fun t ht ↦ ?_, simplifiedQuantileCondition_iff.mpr fun t ht ↦ ?_⟩
  · have heig := eigenvalue_ge_of_mul_spectralHalfGap_ge hn hMk_nn hδ (by positivity)
      (opEigenvalue_nonneg SigmaOp t) (spectralHalfGap_le_opEigenvalue_div_two SigmaOp t)
      (hmul t ht)
    rwa [show 2 * (12 * √2) = 24 * √2 by ring] at heig
  · have hΔ_pos : 0 < Δ t :=
      lt_of_le_of_lt (by positivity) ((spectralGapCondition_iff.mp hsp1) t ht)
    have hgap_lb : 6 * √2 * Mk * √(δ / (n : ℝ)) ≤ Δ t := by
      have hsp := (spectralGapCondition_iff.mp hsp1) t ht
      have h1 : (12 * Mk / √(n : ℝ)) * √(δ / 2) ≤ (12 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (12 * Mk / √(n : ℝ)) * √(δ / 2) = 6 * √2 * Mk * √(δ / (n : ℝ)) := by
        rw [Real.sqrt_div hδ.le 2, Real.sqrt_div hδ.le (n : ℝ)]
        calc (12 * Mk / √(n : ℝ)) * (√δ / √2) = (12 / √2) * Mk * (√δ / √(n : ℝ)) := by ring
          _ = 6 * √2 * Mk * (√δ / √(n : ℝ)) := by rw [h12_div]
      linarith
    have hsub_lb :
        12 * √2 * Mk ^ 2 * √(δ / (n : ℝ)) ≤ Δ t * (lam t - 4 * Mk * √(δ / (n : ℝ))) := by
      have hlt := (eigenvalueCondition_iff.mp hsp2) t ht
      have h1 := hk1_lb t ht
      have h4_nn : 0 ≤ 4 * Mk * √(δ / (n : ℝ)) := by positivity
      have hdiv_le :
          (12 * √2 * Mk ^ 2 * √(δ / (n : ℝ))) / Δ t ≤ lam t - 4 * Mk * √(δ / (n : ℝ)) := by
        have hdiv_eq : (12 * √2 * Mk ^ 2 * √(δ / (n : ℝ))) / Δ t =
            (12 * √2 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) := by ring
        rw [hdiv_eq]; linarith
      exact ((div_le_iff₀ hΔ_pos).mp hdiv_le).trans_eq (mul_comm _ _)
    have hprod_eq : (6 * √2 * Mk * √(δ / (n : ℝ))) * (12 * √2 * Mk ^ 2 * √(δ / (n : ℝ))) =
        (12 * Mk ^ ((3 : ℝ) / 2) * √(δ / (n : ℝ))) ^ 2 := by
      have hMk3 : (Mk ^ ((3 : ℝ) / 2)) ^ 2 = Mk ^ 3 := by
        rw [← Real.rpow_natCast (Mk ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hMk_nn]; norm_num
      calc (6 * √2 * Mk * √(δ / (n : ℝ))) * (12 * √2 * Mk ^ 2 * √(δ / (n : ℝ)))
          = 72 * (√2 * √2) * Mk ^ 3 * (√(δ / (n : ℝ)) * √(δ / (n : ℝ))) := by ring
        _ = 144 * Mk ^ 3 * (δ / (n : ℝ)) := by
            rw [Real.mul_self_sqrt zero_le_two, Real.mul_self_sqrt (by positivity)]; ring
        _ = 144 * (Mk ^ ((3 : ℝ) / 2)) ^ 2 * (√(δ / (n : ℝ))) ^ 2 := by
            rw [hMk3, Real.sq_sqrt (by positivity)]
        _ = (12 * Mk ^ ((3 : ℝ) / 2) * √(δ / (n : ℝ))) ^ 2 := by ring
    have hrhs_sq : (12 * Mk ^ ((3 : ℝ) / 2) * √(δ / (n : ℝ))) ^ 2 ≤
        (Δ t * √(lam t - 4 * Mk * √(δ / (n : ℝ)))) ^ 2 := by
      have h4_le : 0 ≤ lam t - 4 * Mk * √(δ / (n : ℝ)) := by
        have := (eigenvalueCondition_iff.mp hsp2) t ht
        linarith [four_mul_sqrt_le_quantileTermK1 hn (δ := δ) hMk_nn hΔ_pos]
      calc (12 * Mk ^ ((3 : ℝ) / 2) * √(δ / (n : ℝ))) ^ 2
          = (6 * √2 * Mk * √(δ / (n : ℝ))) * (12 * √2 * Mk ^ 2 * √(δ / (n : ℝ))) :=
              hprod_eq.symm
        _ ≤ Δ t * (Δ t * (lam t - 4 * Mk * √(δ / (n : ℝ)))) :=
              mul_le_mul hgap_lb hsub_lb (by positivity) hΔ_pos.le
        _ = Δ t ^ 2 * (lam t - 4 * Mk * √(δ / (n : ℝ))) := by ring
        _ = (Δ t * √(lam t - 4 * Mk * √(δ / (n : ℝ)))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt h4_le]
    have h12_le :=
      (sq_le_sq₀ (by positivity) (mul_nonneg hΔ_pos.le (Real.sqrt_nonneg _))).mp hrhs_sq
    have hk2_le := quantileTermK2_div_sqrt_le (n := n) hMk_nn hδ1
    dsimp only [Δ, lam] at h12_le
    calc (1 / 3 : ℝ) * quantileTermK2 n Mk δ / √δ
        = (1 / 3 : ℝ) * (quantileTermK2 n Mk δ / √δ) := by ring
      _ ≤ (1 / 3 : ℝ) * (36 * Mk ^ ((3 : ℝ) / 2) * √(δ / (n : ℝ))) := by gcongr
      _ = 12 * Mk ^ ((3 : ℝ) / 2) * √(δ / (n : ℝ)) := by ring
      _ ≤ _ := h12_le

/-- Non-asymptotic converse and eq. `(407)` of Proposition 1
(`\label{simplied_version_asymptotic_bound}`, lines 405–415): under `(SP1)`, `1 ≤ δ`, and
`λ_t Δ_t ≥ 310 M_k^2 √(δ/n)`, both `(SP2)` and `(SP3)` (`c = 2 - √2`) hold, and the `κ = 300`
asymptotic quantile bound satisfies the `9 T e^{-δ}` tail inequality. -/
theorem prop1_converse_nonasymptotic {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {δ : ℝ} (hδ1 : 1 ≤ δ)
    (hsp1 : SpectralGapCondition n T Mk δ (spectralHalfGap (covOp H P)))
    (hmul : ∀ t < T, 310 * Mk ^ 2 * √(δ / (n : ℝ)) ≤
      opEigenvalue (covOp H P) t * spectralHalfGap (covOp H P) t) :
    let SigmaOp := covOp H P
    let lam := opEigenvalue SigmaOp
    let Δ := spectralHalfGap SigmaOp
    EigenvalueCondition n T Mk δ lam Δ ∧
      SimplifiedQuantileCondition (2 - √2) n T Mk δ lam Δ ∧
      (twoSampleMeasure P P n n).real
          {p | 2 * (1 + (2 - √2)⁻¹) ^ 2 * (T : ℝ) * δ *
            (Finset.range T).sup' (Finset.nonempty_range_iff.mpr hT.ne')
              (fun t ↦ (lam t - 8 * Mk * √(δ / (n : ℝ))) /
                (lam t - (8 * Mk + 300 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)))) <
            stNormalizedMMD H T p.1 p.2} ≤
        9 * (T : ℝ) * Real.exp (-δ) := by
  let SigmaOp := covOp H P
  let lam := opEigenvalue SigmaOp
  let Δ := spectralHalfGap SigmaOp
  have hMk_nn : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  have hΔ0_le : Δ 0 ≤ Mk / 2 :=
    (spectralHalfGap_le_opEigenvalue_div_two SigmaOp 0).trans
      (div_le_div_of_nonneg_right (opEigenvalue_covOp_le H P hMk hφ 0) zero_le_two)
  have hMk_pos : 0 < Mk := by
    rcases eq_or_lt_of_le hMk_nn with h0 | hpos
    · have hgap0 := (spectralGapCondition_iff.mp hsp1) 0 hT
      rw [← h0] at hgap0 hΔ0_le
      simp only [mul_zero, zero_div, zero_mul] at hgap0
      linarith
    · exact hpos
  have hδ : 0 < δ := by linarith
  have hδn : δ ≤ (n : ℝ) := by
    have hgap0 := (spectralGapCondition_iff.mp hsp1) 0 hT
    have hsqrt_n : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have h1 : (12 * Mk / √(n : ℝ)) * √(δ / 2) <
        (12 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have h2 : (12 * Mk / √(n : ℝ)) * √(δ / 2) < Mk / 2 := h1.trans (hgap0.trans_le hΔ0_le)
    have h3 : 24 * √(δ / 2) < √(n : ℝ) := by
      have hmul2 : (24 * √(δ / 2)) * Mk < √(n : ℝ) * Mk := by
        have h2' := mul_lt_mul_of_pos_right h2 (by positivity : 0 < 2 * √(n : ℝ))
        have hl : (12 * Mk / √(n : ℝ)) * √(δ / 2) * (2 * √(n : ℝ)) =
            (24 * √(δ / 2)) * Mk := by
          field_simp [hsqrt_n.ne']; norm_num
        have hr : (Mk / 2) * (2 * √(n : ℝ)) = √(n : ℝ) * Mk := by ring
        linarith
      exact lt_of_mul_lt_mul_right hmul2 hMk_pos.le
    have hsq : (24 * √(δ / 2)) ^ 2 < √(n : ℝ) ^ 2 :=
      pow_lt_pow_left₀ h3 (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
    linarith
  have hn2 : 2 ≤ n := n_ge_two_of_spectralGapCondition hMk_pos hδ hn hΔ0_le
    ((spectralGapCondition_iff.mp hsp1) 0 hT)
  have hΔ_bd : ∀ t < T, 0 < Δ t ∧ Δ t ≤ Mk / 2 := fun t ht ↦
    ⟨lt_of_le_of_lt (by positivity) ((spectralGapCondition_iff.mp hsp1) t ht),
      (spectralHalfGap_le_opEigenvalue_div_two SigmaOp t).trans
        (div_le_div_of_nonneg_right (opEigenvalue_covOp_le H P hMk hφ t) zero_le_two)⟩
  obtain ⟨heig, hsp3⟩ := eigenvalueCondition_and_simplifiedQuantileCondition_of_condDeltaLambda
    hn2 hMk_pos hδ1 hδn hΔ_bd hsp1 hmul
  have hlam_gt : ∀ t < T, (8 * Mk + 300 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) < lam t := fun t ht ↦ by
    obtain ⟨hΔ_pos, hΔ_le⟩ := hΔ_bd t ht
    have hMk_le : Mk ≤ Mk ^ 2 / (2 * Δ t) := by
      rw [le_div_iff₀ (by positivity)]; calc Mk * (2 * Δ t) ≤ Mk * Mk := by gcongr; linarith
        _ = Mk ^ 2 := (sq Mk).symm
    have hlam_ge : (310 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) ≤ lam t := by
      rw [show (310 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) =
          (310 * Mk ^ 2 * √(δ / (n : ℝ))) / Δ t by ring, div_le_iff₀ hΔ_pos]
      exact hmul t ht
    have h8_le : 8 * Mk * √(δ / (n : ℝ)) ≤ (4 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) := by
      calc 8 * Mk * √(δ / (n : ℝ)) ≤ 8 * (Mk ^ 2 / (2 * Δ t)) * √(δ / (n : ℝ)) := by gcongr
        _ = (4 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) := by ring
    have hdn_pos : 0 < √(δ / (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hlt_310 : (304 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) <
        (310 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) := by gcongr; norm_num
    calc (8 * Mk + 300 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ))
        = 8 * Mk * √(δ / (n : ℝ)) + (300 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) := by ring
      _ ≤ (4 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) + (300 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) := by
            gcongr
      _ = (304 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) := by ring
      _ < (310 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) := hlt_310
      _ ≤ lam t := hlam_ge
  have hk1_le : ∀ t < T, quantileTermK1 n Mk δ (Δ t) ≤
      4 * Mk * √(δ / (n : ℝ)) + (300 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) := fun t ht ↦
    quantileTermK1_le_asymptotic hn2 hMk_pos hδ1 hδn (hΔ_bd t ht).1 (hΔ_bd t ht).2
  have hc_pos : 0 < 2 - √2 := by
    have : √2 < 2 := by rw [Real.sqrt_lt' zero_lt_two]; norm_num
    linarith
  have hqs_le := simplifiedQuantile_le_asymptotic (c := 2 - √2) hn hT hMk_nn hδ.le (by norm_num)
    hc_pos (fun t ht ↦ (hΔ_bd t ht).1) hlam_gt hk1_le
  have hsub : {p : (Fin n → Z) × (Fin n → Z) |
      2 * (1 + (2 - √2)⁻¹) ^ 2 * (T : ℝ) * δ *
        (Finset.range T).sup' (Finset.nonempty_range_iff.mpr hT.ne')
          (fun t ↦ (lam t - 8 * Mk * √(δ / (n : ℝ))) /
            (lam t - (8 * Mk + 300 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)))) <
        stNormalizedMMD H T p.1 p.2} ⊆
      {p | simplifiedQuantile (2 - √2) n T δ Mk lam Δ < stNormalizedMMD H T p.1 p.2} :=
    fun p hp ↦ lt_of_le_of_lt hqs_le hp
  exact ⟨heig, hsp3,
    (measureReal_mono hsub).trans (bound_simple H P hMk hφ hn hT hδ hc_pos hsp1 heig hsp3)⟩

/-- Full asymptotic regime Proposition 1 (`\label{prop: asymp1}` /
`\label{asymptotic_regime_with_delta_condition}`, lines 395–415): whenever `δ(n) → +∞` and
`δ(n)/n → 0`, for all sufficiently large `n` we have `1 ≤ δ(n) ≤ n` and both forward (`(SP1)` +
`(SP2)` ⇒ `(SP3)` and `λ_t Δ_t` / `λ_t` lower bounds) and converse (`(SP1)` + `λ_t Δ_t ≥ ...`
⇒ `(SP2)`, `(SP3)`, and eq. `(407)`) for probability measures `P n`. -/
theorem prop1_asymptotic_regime {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : ℕ → Measure Z) [∀ n, IsProbabilityMeasure (P n)] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {T : ℕ} (hT : 0 < T) {δ : ℕ → ℝ}
    (hδ_inf : Tendsto δ atTop atTop)
    (hδ_div : Tendsto (fun n : ℕ ↦ δ n / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      0 < n ∧ 1 ≤ δ n ∧ δ n ≤ (n : ℝ) ∧
        (SpectralGapCondition n T Mk (δ n) (spectralHalfGap (covOp H (P n))) →
          EigenvalueCondition n T Mk (δ n) (opEigenvalue (covOp H (P n)))
            (spectralHalfGap (covOp H (P n))) →
          (∀ t < T, 12 * √2 * Mk ^ 2 * √(δ n / (n : ℝ)) ≤
            opEigenvalue (covOp H (P n)) t * spectralHalfGap (covOp H (P n)) t) ∧
          (∀ t < T, √(24 * √2) * Mk * (δ n / (n : ℝ)) ^ ((1 : ℝ) / 4) ≤
            opEigenvalue (covOp H (P n)) t) ∧
          SimplifiedQuantileCondition (1 / 3) n T Mk (δ n) (opEigenvalue (covOp H (P n)))
            (spectralHalfGap (covOp H (P n)))) ∧
        (SpectralGapCondition n T Mk (δ n) (spectralHalfGap (covOp H (P n))) →
          (∀ t < T, 310 * Mk ^ 2 * √(δ n / (n : ℝ)) ≤
            opEigenvalue (covOp H (P n)) t * spectralHalfGap (covOp H (P n)) t) →
          EigenvalueCondition n T Mk (δ n) (opEigenvalue (covOp H (P n)))
            (spectralHalfGap (covOp H (P n))) ∧
          SimplifiedQuantileCondition (2 - √2) n T Mk (δ n) (opEigenvalue (covOp H (P n)))
            (spectralHalfGap (covOp H (P n))) ∧
          (twoSampleMeasure (P n) (P n) n n).real
              {p | 2 * (1 + (2 - √2)⁻¹) ^ 2 * (T : ℝ) * δ n *
                (Finset.range T).sup' (Finset.nonempty_range_iff.mpr hT.ne')
                  (fun t ↦ (opEigenvalue (covOp H (P n)) t - 8 * Mk * √(δ n / (n : ℝ))) /
                    (opEigenvalue (covOp H (P n)) t -
                      (8 * Mk + 300 * Mk ^ 2 / spectralHalfGap (covOp H (P n)) t) *
                        √(δ n / (n : ℝ)))) <
                stNormalizedMMD H T p.1 p.2} ≤
            9 * (T : ℝ) * Real.exp (-δ n)) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 1 ≤ δ n ∧ δ n / (n : ℝ) ≤ 1 :=
    (eventually_ge_atTop 1).and
      ((hδ_inf.eventually (eventually_ge_atTop (1 : ℝ))).and
        (hδ_div.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))))
  refine hev.mono fun n ⟨hn1, hδ1, hdiv1⟩ ↦ ?_
  have hn_pos : 0 < n := Nat.lt_of_succ_le hn1
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hδn : δ n ≤ (n : ℝ) := (div_le_one hnR).mp hdiv1
  exact ⟨hn_pos, hδ1, hδn,
    fun hsp1 hsp2 ↦ prop1_forward_nonasymptotic H (P n) hMk hφ hn_pos hT hδ1 hsp1 hsp2,
    fun hsp1 hmul ↦ prop1_converse_nonasymptotic H (P n) hMk hφ hn_pos hT hδ1 hsp1 hmul⟩

/-- Polynomial tail decay `9 T / n^γ` at `δ(n) = γ log n` (`γ > 0`) in Proposition 1
(line 421) for probability measures `P n`. -/
theorem prop1_log_regime {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : ℕ → Measure Z) [∀ n, IsProbabilityMeasure (P n)] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {T : ℕ} (hT : 0 < T) {γ : ℝ} (hγ : 0 < γ) :
    let δ : ℕ → ℝ := fun n ↦ γ * Real.log (n : ℝ)
    Tendsto δ atTop atTop ∧ Tendsto (fun n : ℕ ↦ δ n / (n : ℝ)) atTop (𝓝 0) ∧
      ∀ n : ℕ, 0 < n → 1 ≤ δ n →
        SpectralGapCondition n T Mk (δ n) (spectralHalfGap (covOp H (P n))) →
        (∀ t < T, 310 * Mk ^ 2 * √(δ n / (n : ℝ)) ≤
          opEigenvalue (covOp H (P n)) t * spectralHalfGap (covOp H (P n)) t) →
        (twoSampleMeasure (P n) (P n) n n).real
            {p | 2 * (1 + (2 - √2)⁻¹) ^ 2 * (T : ℝ) * δ n *
              (Finset.range T).sup' (Finset.nonempty_range_iff.mpr hT.ne')
                (fun t ↦ (opEigenvalue (covOp H (P n)) t - 8 * Mk * √(δ n / (n : ℝ))) /
                  (opEigenvalue (covOp H (P n)) t -
                    (8 * Mk + 300 * Mk ^ 2 / spectralHalfGap (covOp H (P n)) t) *
                      √(δ n / (n : ℝ)))) <
              stNormalizedMMD H T p.1 p.2} ≤
          9 * (T : ℝ) / (n : ℝ) ^ γ := by
  let δ : ℕ → ℝ := fun n ↦ γ * Real.log (n : ℝ)
  have hδ_inf : Tendsto δ atTop atTop :=
    Tendsto.const_mul_atTop hγ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hδ_div : Tendsto (fun n : ℕ ↦ δ n / (n : ℝ)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have heq : (fun n : ℕ ↦ δ n / (n : ℝ)) = fun n : ℕ ↦ γ * (Real.log (n : ℝ) / (n : ℝ)) :=
      funext fun n ↦ by dsimp [δ]; ring
    rw [heq]; simpa using tendsto_const_nhds.mul hlog
  refine ⟨hδ_inf, hδ_div, fun n hn hδ1 hsp1 hmul ↦ ?_⟩
  have hbd := (prop1_converse_nonasymptotic H (P n) hMk hφ hn hT hδ1 hsp1 hmul).2.2
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hexp : Real.exp (-(δ n)) = ((n : ℝ) ^ γ)⁻¹ := by
    dsimp [δ]
    rw [Real.exp_neg, show γ * Real.log (n : ℝ) = Real.log (n : ℝ) * γ by ring,
      ← Real.rpow_def_of_pos hnR]
  rw [hexp] at hbd
  exact hbd.trans_eq (by ring)

end Proposition1Asymptotic

/-! ### 2. Fixed-Level Simplification (Proposition 2) -/

section Proposition2Simplification

private lemma one_lt_log_nine_mul_div {T : ℕ} (hT : 0 < T) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) : 1 < Real.log (9 * (T : ℝ) / α) := by
  have hbound := Real.exp_bound (x := (1 : ℝ)) (n := 2) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hbound
  have hexp_lt : Real.exp 1 < 9 := by linarith [(abs_sub_le_iff.mp hbound).1]
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have h9_le : 9 < 9 * (T : ℝ) / α := by
    rw [lt_div_iff₀ hα0]; nlinarith
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (hexp_lt.trans h9_le)

/-- Forward fixed-level implication of Proposition 2 (Section 4.1, lines 431–437) at
`δ = log (9 T / α)`: `(SP1)` and `(SP2)` imply `c₄ M_k^2 / √n ≤ λ_t Δ_t` with explicit
`(α, T)`-dependent constant `c₄ = 12 √(2 log (9 T / α))` (see `README.md`), together with
`(SP3)` at `c = 1 / 3`. -/
theorem prop2_forward_nonasymptotic {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hsp1 : SpectralGapCondition n T Mk (Real.log (9 * (T : ℝ) / α))
      (spectralHalfGap (covOp H P)))
    (hsp2 : EigenvalueCondition n T Mk (Real.log (9 * (T : ℝ) / α))
      (opEigenvalue (covOp H P)) (spectralHalfGap (covOp H P))) :
    let δ := Real.log (9 * (T : ℝ) / α)
    let c₄ := 12 * √(2 * δ)
    let lam := opEigenvalue (covOp H P)
    let Δ := spectralHalfGap (covOp H P)
    (∀ t < T, c₄ * Mk ^ 2 / √(n : ℝ) ≤ lam t * Δ t) ∧
      SimplifiedQuantileCondition (1 / 3) n T Mk δ lam Δ := by
  intro δ c₄ lam Δ
  have hδ1 : 1 ≤ δ := (one_lt_log_nine_mul_div hT hα0 hα1).le
  have hδ_nn : 0 ≤ δ := by linarith
  have hfwd := prop1_forward_nonasymptotic H P hMk hφ hn hT hδ1 hsp1 hsp2
  refine ⟨fun t ht ↦ ?_, hfwd.2.2⟩
  have h1 := hfwd.1 t ht
  have hrew : c₄ * Mk ^ 2 / √(n : ℝ) = 12 * √2 * Mk ^ 2 * √(δ / (n : ℝ)) := by
    dsimp [c₄]
    rw [Real.sqrt_mul zero_le_two δ, Real.sqrt_div hδ_nn (n : ℝ)]
    ring
  rwa [hrew]

/-- Converse fixed-level bound and calibrated `χ^2(T)` quantile properties of Proposition 2
(`\label{Condition_simplification}`, eqs. `(434)` and `(440)`, lines 431–454) at
`δ = log (9 T / α)` and `c₄ = 310 √δ` (depending on both `α` and `T` per `README.md`):
there exists an `n`-independent vector `ρ` (`ρ_t > 0`) such that for every `n > 0` satisfying
`(SP1)` and `λ_t Δ_t ≥ 310 √δ M_k^2 / √n`, `(SP2)`, `(SP3)` (`c = 2 - √2`), and the level-`α`
Type-I bound `(440)` hold for `simplifiedQuantile`, the denominators `1 - ρ_t / (√n λ_t Δ_t)`
are positive with `q_{1-α}(χ^2(T)) < maxCalibratedQuantile n T α ρ λ Δ`, and
`maxCalibratedQuantile n T α ρ λ Δ → q_{1-α}(χ^2(T))` as `n → ∞` (see `README.md` regarding
uniform `(440)` for `maxCalibratedQuantile` with `n`-independent `ρ` as `α → 1⁻`). -/
theorem prop2_converse_and_calibrated_quantile {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {T : ℕ} (hT : 0 < T)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hΔ_pos : ∀ t < T, 0 < spectralHalfGap (covOp H P) t) :
    let δ := Real.log (9 * (T : ℝ) / α)
    let lam := opEigenvalue (covOp H P)
    let Δ := spectralHalfGap (covOp H P)
    ∃ ρ : ℕ → ℝ,
      (∀ t < T, 0 < ρ t) ∧
      (∀ n : ℕ, 0 < n →
        SpectralGapCondition n T Mk δ Δ →
        (∀ t < T, (310 * √δ) * Mk ^ 2 / √(n : ℝ) ≤ lam t * Δ t) →
        EigenvalueCondition n T Mk δ lam Δ ∧
        SimplifiedQuantileCondition (2 - √2) n T Mk δ lam Δ ∧
        (twoSampleMeasure P P n n).real
            {p | simplifiedQuantile (2 - √2) n T δ Mk lam Δ <
              stNormalizedMMD H T p.1 p.2} ≤ α ∧
        (∀ t < T, 0 < 1 - ρ t / (√(n : ℝ) * lam t * Δ t)) ∧
        chiSqQuantile T α < maxCalibratedQuantile n T α ρ lam Δ) ∧
      Tendsto (fun n : ℕ ↦ maxCalibratedQuantile n T α ρ lam Δ) atTop
        (𝓝 (chiSqQuantile T α)) := by
  intro δ lam Δ
  have hΔ0_le : Δ 0 ≤ Mk / 2 :=
    (spectralHalfGap_le_opEigenvalue_div_two (covOp H P) 0).trans
      (div_le_div_of_nonneg_right (opEigenvalue_covOp_le H P hMk hφ 0) zero_le_two)
  have hMk_pos : 0 < Mk := by linarith [hΔ_pos 0 hT]
  have hδ1 : 1 ≤ δ := (one_lt_log_nine_mul_div hT hα0 hα1).le
  have hδ : 0 < δ := by linarith
  let ρ : ℕ → ℝ := fun _ ↦ 155 * √δ * Mk ^ 2
  have hρ_pos : ∀ t < T, 0 < ρ t := fun _ _ ↦ by dsimp [ρ]; positivity
  have hlamΔ_pos : ∀ t < T, 0 < lam t * Δ t := fun t ht ↦
    mul_pos (opEigenvalue_pos_of_spectralHalfGap_pos (hΔ_pos t ht)) (hΔ_pos t ht)
  have hq_pos : 0 < chiSqQuantile T α := by
    rw [chiSqQuantile_def]
    exact chiSquaredMeasure_quantile_pos
      (Nat.cast_pos.mpr hT) (sub_pos.mpr hα1) (sub_lt_self 1 hα0)
  refine ⟨ρ, hρ_pos, fun n hn hsp1 hmul ↦ ?_,
    (maxCalibratedQuantile_tendsto_chiSqQuantile hT hα0 hα1 ρ lam Δ hρ_pos hlamΔ_pos).2⟩
  have hmul' : ∀ t < T, 310 * Mk ^ 2 * √(δ / (n : ℝ)) ≤ lam t * Δ t := fun t ht ↦ by
    have hrew : (310 * √δ) * Mk ^ 2 / √(n : ℝ) = 310 * Mk ^ 2 * √(δ / (n : ℝ)) := by
      rw [Real.sqrt_div hδ.le (n : ℝ)]; ring
    exact hrew ▸ hmul t ht
  have hprop1 := prop1_converse_nonasymptotic H P hMk hφ hn hT hδ1 hsp1 hmul'
  have hc_pos : 0 < 2 - √2 := by
    have : √2 < 2 := by rw [Real.sqrt_lt' zero_lt_two]; norm_num
    linarith
  have hα_simp := typeI_error_simplifiedQuantile H P hMk hφ hn hT hα0 hα1 hc_pos hsp1 hprop1.1
    hprop1.2.1
  have hsqrtn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hden_pos : ∀ t < T, 0 < 1 - ρ t / (√(n : ℝ) * lam t * Δ t) := fun t ht ↦ by
    have hprod_pos : 0 < √(n : ℝ) * lam t * Δ t := by
      rw [mul_assoc]; exact mul_pos hsqrtn_pos (hlamΔ_pos t ht)
    have h2ρ : 2 * ρ t ≤ √(n : ℝ) * lam t * Δ t := by
      have hm := mul_le_mul_of_nonneg_left (hmul t ht) hsqrtn_pos.le
      have hl : √(n : ℝ) * ((310 * √δ) * Mk ^ 2 / √(n : ℝ)) = 2 * ρ t := by
        dsimp [ρ]; field_simp [hsqrtn_pos.ne']; ring
      linarith [show √(n : ℝ) * (lam t * Δ t) = √(n : ℝ) * lam t * Δ t by ring]
    have hdiv_le : ρ t / (√(n : ℝ) * lam t * Δ t) ≤ 1 / 2 := by
      rw [div_le_iff₀ hprod_pos]; linarith
    linarith
  have hstrict_q : chiSqQuantile T α < maxCalibratedQuantile n T α ρ lam Δ := by
    rw [maxCalibratedQuantile_of_pos n hT]
    have hden0 : 0 < 1 - ρ 0 / (√(n : ℝ) * lam 0 * Δ 0) := hden_pos 0 hT
    have hratio0 : 0 < ρ 0 / (√(n : ℝ) * lam 0 * Δ 0) := by
      rw [mul_assoc]
      exact div_pos (hρ_pos 0 hT) (mul_pos hsqrtn_pos (hlamΔ_pos 0 hT))
    have hinv0 : 1 < (1 - ρ 0 / (√(n : ℝ) * lam 0 * Δ 0))⁻¹ :=
      one_lt_inv_iff₀.mpr ⟨hden0, by linarith⟩
    have hsup_gt : 1 < (Finset.range T).sup' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t ↦ (1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹) :=
      lt_of_lt_of_le hinv0
        (Finset.le_sup' (fun t ↦ (1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹)
          (Finset.mem_range.mpr hT))
    exact (mul_lt_mul_of_pos_left hsup_gt hq_pos).trans_eq' (mul_one _)
  exact ⟨hprop1.1, hprop1.2.1, hα_simp, hden_pos, hstrict_q⟩

/-- Pointwise fixed-`(n, α)` repair of eq. `(440)` in Proposition 2: for each fixed `n > 0` and
`α ∈ (0, 1)` satisfying `(SP1)`
and `λ_t Δ_t ≥ 310 √(log(9 T / α)) M_k^2 / √n`, there exist positive hyperparameters `ρ_{1:T}`
(depending on `(n, α)`, avoiding the uniform `α → 1⁻` obstruction in
`counterexample_prop2_n_independent_rho`) such that the denominators `1 - ρ_t / (√n λ_t Δ_t)` are
positive, `q_{1-α}(χ^2(T)) < maxCalibratedQuantile n T α ρ λ Δ`, and
`ℙ(D̂_T^2 > maxCalibratedQuantile n T α ρ λ Δ) ≤ α`. -/
theorem prop2_converse_maxCalibratedQuantile_pointwise {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    (P : Measure Z) [IsProbabilityMeasure P] {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (hφ : StronglyMeasurable (featureMap H)) {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hsp1 : SpectralGapCondition n T Mk (Real.log (9 * (T : ℝ) / α))
      (spectralHalfGap (covOp H P)))
    (hmul : ∀ t < T, (310 * √(Real.log (9 * (T : ℝ) / α))) * Mk ^ 2 / √(n : ℝ) ≤
      opEigenvalue (covOp H P) t * spectralHalfGap (covOp H P) t) :
    let lam := opEigenvalue (covOp H P)
    let Δ := spectralHalfGap (covOp H P)
    ∃ ρ : ℕ → ℝ,
      (∀ t < T, 0 < ρ t) ∧
      (∀ t < T, 0 < 1 - ρ t / (√(n : ℝ) * lam t * Δ t)) ∧
      chiSqQuantile T α < maxCalibratedQuantile n T α ρ lam Δ ∧
      (twoSampleMeasure P P n n).real
          {p | maxCalibratedQuantile n T α ρ lam Δ < stNormalizedMMD H T p.1 p.2} ≤ α := by
  intro lam Δ
  let δ := Real.log (9 * (T : ℝ) / α)
  have hMk_nn : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  have hδ1 : 1 ≤ δ := (one_lt_log_nine_mul_div hT hα0 hα1).le
  have hδ : 0 < δ := by linarith
  have hΔ_pos : ∀ t < T, 0 < Δ t := fun t ht ↦
    lt_of_le_of_lt (by positivity) ((spectralGapCondition_iff.mp hsp1) t ht)
  have hlamΔ_pos : ∀ t < T, 0 < lam t * Δ t := fun t ht ↦
    mul_pos (opEigenvalue_pos_of_spectralHalfGap_pos (hΔ_pos t ht)) (hΔ_pos t ht)
  have hmul' : ∀ t < T, 310 * Mk ^ 2 * √(δ / (n : ℝ)) ≤ lam t * Δ t := fun t ht ↦ by
    have hrew : (310 * √δ) * Mk ^ 2 / √(n : ℝ) = 310 * Mk ^ 2 * √(δ / (n : ℝ)) := by
      rw [Real.sqrt_div hδ.le (n : ℝ)]; ring
    exact hrew ▸ hmul t ht
  have hprop1 := prop1_converse_nonasymptotic H P hMk hφ hn hT hδ1 hsp1 hmul'
  have hc_pos : 0 < 2 - √2 := by
    have : √2 < 2 := by rw [Real.sqrt_lt' zero_lt_two]; norm_num
    linarith
  have hα_simp := typeI_error_simplifiedQuantile H P hMk hφ hn hT hα0 hα1 hc_pos hsp1 hprop1.1
    hprop1.2.1
  have hhp := hp_positivity hn hT hMk_nn hδ hΔ_pos hprop1.1
  let qs : ℝ := simplifiedQuantile (2 - √2) n T δ Mk lam Δ
  let qchi : ℝ := chiSqQuantile T α
  have hqs_pos : 0 < qs :=
    lt_of_lt_of_le hhp.2.2.1
      (nonAsymptoticQuantile_le_simplifiedQuantile hn hT hMk_nn hδ hc_pos hΔ_pos hprop1.1
        hprop1.2.1)
  have hqchi_pos : 0 < qchi := by
    dsimp only [qchi]; rw [chiSqQuantile_def]
    exact chiSquaredMeasure_quantile_pos
      (Nat.cast_pos.mpr hT) (sub_pos.mpr hα1) (sub_lt_self 1 hα0)
  let m : ℝ := min (1 / 2 : ℝ) (qchi / qs)
  have hm_pos : 0 < m := lt_min (by norm_num) (div_pos hqchi_pos hqs_pos)
  have hm_le_half : m ≤ 1 / 2 := min_le_left _ _
  have hm_le_ratio : m ≤ qchi / qs := min_le_right _ _
  let cρ : ℝ := 1 - m
  have hcρ_pos : 0 < cρ := by dsimp [cρ]; linarith
  have hsqrtn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let ρ : ℕ → ℝ := fun t ↦ cρ * √(n : ℝ) * lam t * Δ t
  have hρ_pos : ∀ t < T, 0 < ρ t := fun t ht ↦ by
    dsimp only [ρ]
    calc 0 < cρ * (√(n : ℝ) * (lam t * Δ t)) :=
      mul_pos hcρ_pos (mul_pos hsqrtn_pos (hlamΔ_pos t ht))
      _ = cρ * √(n : ℝ) * lam t * Δ t := by ring
  have hratio_eq : ∀ t < T, 1 - ρ t / (√(n : ℝ) * lam t * Δ t) = m := fun t ht ↦ by
    have hprod_ne : √(n : ℝ) * lam t * Δ t ≠ 0 := by
      rw [mul_assoc]; exact (mul_pos hsqrtn_pos (hlamΔ_pos t ht)).ne'
    have hnum : ρ t = cρ * (√(n : ℝ) * lam t * Δ t) := by dsimp [ρ]; ring
    rw [hnum, mul_div_cancel_right₀ _ hprod_ne]
    dsimp [cρ]; ring
  have hden_pos : ∀ t < T, 0 < 1 - ρ t / (√(n : ℝ) * lam t * Δ t) := fun t ht ↦ by
    rw [hratio_eq t ht]; exact hm_pos
  have hqs_le_max : qs ≤ maxCalibratedQuantile n T α ρ lam Δ := by
    rw [maxCalibratedQuantile_of_pos n hT]
    have hinv0 : (1 - ρ 0 / (√(n : ℝ) * lam 0 * Δ 0))⁻¹ = m⁻¹ := by rw [hratio_eq 0 hT]
    have hle_sup : m⁻¹ ≤ (Finset.range T).sup' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t ↦ (1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹) :=
      hinv0 ▸ Finset.le_sup' (fun t ↦ (1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹)
        (Finset.mem_range.mpr hT)
    have hqs_le_qchi_m : qs ≤ qchi * m⁻¹ := by
      have hm_qs : m * qs ≤ qchi := (le_div_iff₀ hqs_pos).mp hm_le_ratio
      calc qs = m⁻¹ * (m * qs) := by field_simp [hm_pos.ne']
        _ ≤ m⁻¹ * qchi := mul_le_mul_of_nonneg_left hm_qs (inv_nonneg.mpr hm_pos.le)
        _ = qchi * m⁻¹ := mul_comm _ _
    exact hqs_le_qchi_m.trans (mul_le_mul_of_nonneg_left hle_sup hqchi_pos.le)
  have hstrict_q : qchi < maxCalibratedQuantile n T α ρ lam Δ := by
    rw [maxCalibratedQuantile_of_pos n hT]
    have hinv0 : (1 - ρ 0 / (√(n : ℝ) * lam 0 * Δ 0))⁻¹ = m⁻¹ := by rw [hratio_eq 0 hT]
    have h1_lt_m : 1 < m⁻¹ := one_lt_inv_iff₀.mpr ⟨hm_pos, by linarith⟩
    have hle_sup : m⁻¹ ≤ (Finset.range T).sup' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t ↦ (1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹) :=
      hinv0 ▸ Finset.le_sup' (fun t ↦ (1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹)
        (Finset.mem_range.mpr hT)
    exact (mul_one qchi).symm.trans_lt
      (mul_lt_mul_of_pos_left (lt_of_lt_of_le h1_lt_m hle_sup) hqchi_pos)
  have hsub : {p : (Fin n → Z) × (Fin n → Z) |
      maxCalibratedQuantile n T α ρ lam Δ < stNormalizedMMD H T p.1 p.2} ⊆
      {p | qs < stNormalizedMMD H T p.1 p.2} := fun p hp ↦ lt_of_le_of_lt hqs_le_max hp
  exact ⟨ρ, hρ_pos, hden_pos, hstrict_q, (measureReal_mono hsub).trans hα_simp⟩

end Proposition2Simplification

/-! ### 3. Data-Driven Truncation Selection and Plug-In Calibration (Section 4.2) -/

section DataDrivenSelection

/-- Finite-rank empirical bound `selectedTruncation n (opEigenvalue Σ̂) (spectralHalfGap Σ̂) ≤ 2 n`
from `λ̂_{2n} = 0` (`opEigenvalue_empiricalWithinGroupCovOp_eq_zero_of_le`, lines 254, 495). -/
theorem selectedTruncation_le_two_mul {Z : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {n : ℕ} (hn : 0 < n)
    (X Y : Fin n → Z) :
    let C := empiricalWithinGroupCovOp H X Y
    selectedTruncation n (opEigenvalue C) (spectralHalfGap C) ≤ 2 * n := by
  intro C
  let S : Set ℕ := {t : ℕ | ∀ s < t,
    √(opEigenvalue C 0) / √(2 * (n : ℝ)) ≤ opEigenvalue C s ∧
      √(spectralHalfGap C 0) / √(n : ℝ) ≤ 2 * spectralHalfGap C s}
  rw [selectedTruncation_def]
  change sSup S ≤ 2 * n
  by_cases hbdd : BddAbove S
  · by_cases hpos : 0 < opEigenvalue C 0
    · refine csSup_le ⟨0, fun _ hs ↦ absurd hs (Nat.not_lt_zero _)⟩ fun t ht ↦ ?_
      by_contra hgt
      have h2n_lt : 2 * n < t := Nat.lt_of_not_ge hgt
      have hcond := (ht (2 * n) h2n_lt).1
      rw [show C = empiricalWithinGroupCovOp H X Y from rfl,
        opEigenvalue_empiricalWithinGroupCovOp_eq_zero_of_le H X Y (by omega : n + n ≤ 2 * n)]
        at hcond
      have hnum_pos : 0 < √(opEigenvalue C 0) / √(2 * (n : ℝ)) :=
        div_pos (Real.sqrt_pos.mpr hpos) (Real.sqrt_pos.mpr (by positivity))
      linarith
    · have h0 : opEigenvalue C 0 = 0 := le_antisymm (not_lt.mp hpos) (opEigenvalue_nonneg C 0)
      have hall0 : ∀ s : ℕ, opEigenvalue C s = 0 ∧ spectralHalfGap C s = 0 := fun s ↦ by
        have hs0 : opEigenvalue C s = 0 :=
          le_antisymm ((antitone_opEigenvalue C (Nat.zero_le s)).trans_eq h0)
            (opEigenvalue_nonneg C s)
        have hs1 : opEigenvalue C (s + 1) = 0 :=
          le_antisymm ((antitone_opEigenvalue C (Nat.zero_le (s + 1))).trans_eq h0)
            (opEigenvalue_nonneg C (s + 1))
        refine ⟨hs0, ?_⟩
        cases s with
        | zero => rw [spectralHalfGap_def, spectralHalfGapFromSeq_zero, h0, hs1]; norm_num
        | succ k =>
            have hk0 : opEigenvalue C k = 0 :=
              le_antisymm ((antitone_opEigenvalue C (Nat.zero_le k)).trans_eq h0)
                (opEigenvalue_nonneg C k)
            rw [spectralHalfGap_def, spectralHalfGapFromSeq_succ, hs0, hs1, hk0]; norm_num
      have huniv : S = Set.univ := by
        ext t
        refine ⟨fun _ ↦ trivial, fun _ s _ ↦ ?_⟩
        rw [(hall0 0).1, (hall0 0).2, (hall0 s).1, (hall0 s).2]
        simp
      exfalso
      obtain ⟨M, hM⟩ := hbdd
      have hlt : M + 1 ≤ M := hM (huniv ▸ Set.mem_univ (M + 1))
      omega
  · rw [Nat.sSup_of_not_bddAbove hbdd]
    exact Nat.zero_le _

/-- Every index `s < selectedTruncation n lamHat ΔHat` satisfies the two SNR inequalities of
`\label{eq:choixT}` (lines 495–499) for `0 < n`. -/
theorem lt_selectedTruncation_spec {n s : ℕ} (hn : 0 < n) {lamHat ΔHat : ℕ → ℝ}
    (hs : s < selectedTruncation n lamHat ΔHat) :
    √(lamHat 0) / √(2 * (n : ℝ)) ≤ lamHat s ∧ √(ΔHat 0) / √(n : ℝ) ≤ 2 * ΔHat s := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR
  have hs2n : 0 < √(2 * (n : ℝ)) := Real.sqrt_pos.mpr (mul_pos two_pos hnR)
  let S : Set ℕ := {t : ℕ | ∀ k < t,
    √(lamHat 0) ≤ lamHat k * √(2 * (n : ℝ)) ∧ √(ΔHat 0) ≤ 2 * ΔHat k * √(n : ℝ)}
  have hS_eq : selectedTruncation n lamHat ΔHat = sSup S := by
    rw [selectedTruncation_def]
    congr 1; ext t
    dsimp only [S]
    simp only [Set.mem_ofPred_eq, div_le_iff₀ hs2n, div_le_iff₀ hsn]
  rw [hS_eq] at hs
  by_cases hbdd : BddAbove S
  · have hmem : sSup S ∈ S := Nat.sSup_mem ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩ hbdd
    obtain ⟨h1, h2⟩ := hmem s hs
    exact ⟨(div_le_iff₀ hs2n).mpr h1, (div_le_iff₀ hsn).mpr h2⟩
  · rw [Nat.sSup_of_not_bddAbove hbdd] at hs
    exact absurd hs (Nat.not_lt_zero _)

/-- Positivity of `lamHat t`, `ΔHat t`, and `lamHat t * ΔHat t` for all `t < T̂` whenever
`0 < n`, `0 < lamHat 0`, and `0 < ΔHat 0`. -/
theorem pos_of_lt_selectedTruncation {n t : ℕ} (hn : 0 < n) {lamHat ΔHat : ℕ → ℝ}
    (hlam0 : 0 < lamHat 0) (hΔ0 : 0 < ΔHat 0) (ht : t < selectedTruncation n lamHat ΔHat) :
    0 < lamHat t ∧ 0 < ΔHat t ∧ 0 < lamHat t * ΔHat t := by
  obtain ⟨hl, hd⟩ := lt_selectedTruncation_spec hn ht
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl_pos : 0 < lamHat t :=
    lt_of_lt_of_le (div_pos (Real.sqrt_pos.mpr hlam0) (Real.sqrt_pos.mpr (by positivity))) hl
  have hd_pos : 0 < ΔHat t := by
    have hnum : 0 < √(ΔHat 0) / √(n : ℝ) :=
      div_pos (Real.sqrt_pos.mpr hΔ0) (Real.sqrt_pos.mpr hnR)
    linarith
  exact ⟨hl_pos, hd_pos, mul_pos hl_pos hd_pos⟩

/-- Exact characterization of `1 ≤ selectedTruncation n lamHat ΔHat` whenever the candidate set
in `\label{eq:choixT}` is bounded above. -/
theorem one_le_selectedTruncation_iff_of_bddAbove {n : ℕ} (hn : 0 < n) {lamHat ΔHat : ℕ → ℝ}
    (hbdd : BddAbove {t : ℕ | ∀ s < t,
      √(lamHat 0) / √(2 * (n : ℝ)) ≤ lamHat s ∧ √(ΔHat 0) / √(n : ℝ) ≤ 2 * ΔHat s}) :
    1 ≤ selectedTruncation n lamHat ΔHat ↔
      √(lamHat 0) / √(2 * (n : ℝ)) ≤ lamHat 0 ∧ √(ΔHat 0) / √(n : ℝ) ≤ 2 * ΔHat 0 := by
  constructor
  · intro h1
    exact lt_selectedTruncation_spec hn (Nat.lt_of_succ_le h1)
  · intro h0
    rw [selectedTruncation_def]
    refine le_csSup hbdd fun s hs ↦ ?_
    have hs0 : s = 0 := Nat.lt_one_iff.mp hs
    subst hs0
    exact h0

/-- Exact characterization of `1 ≤ T̂` for the empirical within-group covariance operator `Σ̂`
whenever `0 < n` and `0 < λ̂_0` (`\label{eq:choixT}`, lines 495–500). -/
theorem one_le_selectedTruncation_empirical_iff {Z : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {n : ℕ} (hn : 0 < n)
    (X Y : Fin n → Z) (hlam0 : 0 < opEigenvalue (empiricalWithinGroupCovOp H X Y) 0) :
    let C := empiricalWithinGroupCovOp H X Y
    1 ≤ selectedTruncation n (opEigenvalue C) (spectralHalfGap C) ↔
      √(opEigenvalue C 0) / √(2 * (n : ℝ)) ≤ opEigenvalue C 0 ∧
        √(spectralHalfGap C 0) / √(n : ℝ) ≤ 2 * spectralHalfGap C 0 := by
  intro C
  refine one_le_selectedTruncation_iff_of_bddAbove hn ⟨2 * n, fun t ht ↦ ?_⟩
  by_contra hgt
  have h2n_lt : 2 * n < t := Nat.lt_of_not_ge hgt
  have hcond := (ht (2 * n) h2n_lt).1
  rw [show C = empiricalWithinGroupCovOp H X Y from rfl,
    opEigenvalue_empiricalWithinGroupCovOp_eq_zero_of_le H X Y (by omega : n + n ≤ 2 * n)]
    at hcond
  have hnum_pos : 0 < √(opEigenvalue C 0) / √(2 * (n : ℝ)) :=
    div_pos (Real.sqrt_pos.mpr hlam0) (Real.sqrt_pos.mpr (by positivity))
  linarith

/-- When `T̂ = 0`, the data-driven testing rule retains `H₀` (`¬ dataDrivenRejects`, line 500). -/
theorem not_dataDrivenRejects_of_selectedTruncation_eq_zero {Z : Type*} (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ]
    {n : ℕ} (α η : ℝ) (X Y : Fin n → Z)
    (h0 : selectedTruncation n (opEigenvalue (empiricalWithinGroupCovOp H X Y))
      (spectralHalfGap (empiricalWithinGroupCovOp H X Y)) = 0) :
    ¬ dataDrivenRejects H α η X Y := by
  rw [dataDrivenRejects_iff]
  intro ⟨hpos, _⟩
  exact absurd hpos (by omega)

/-- Data-driven calibration bounds (`\label{eq:quantile-estimated}`, Remark
at lines 482–487): whenever `0 < T̂`, `0 < λ̂_0`, and `0 < Δ̂_0` (or `HasSimpleEigenvalues Σ̂`),
the calibrated parameter `ρ` is positive with positive denominators `1 - ρ / (√n λ̂_t Δ̂_t)` and
`q_{1-α}(χ^2(T̂)) < Q̂_{1-α}(T̂) ≤ (1 - η)⁻¹ q_{1-α}(χ^2(T̂))`. -/
theorem dataDriven_empiricalQuantile_bounds {Z : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {n : ℕ} (hn : 0 < n) {α η : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hη0 : 0 < η) (hη1 : η < 1) (X Y : Fin n → Z)
    (hT : 0 < selectedTruncation n (opEigenvalue (empiricalWithinGroupCovOp H X Y))
      (spectralHalfGap (empiricalWithinGroupCovOp H X Y)))
    (hlam0 : 0 < opEigenvalue (empiricalWithinGroupCovOp H X Y) 0)
    (hΔ0 : 0 < spectralHalfGap (empiricalWithinGroupCovOp H X Y) 0) :
    let C := empiricalWithinGroupCovOp H X Y
    let T := selectedTruncation n (opEigenvalue C) (spectralHalfGap C)
    let ρ := calibratedRho η n T (opEigenvalue C) (spectralHalfGap C)
    0 < ρ ∧
      (∀ t < T, 0 < 1 - ρ / (√(n : ℝ) * opEigenvalue C t * spectralHalfGap C t)) ∧
      chiSqQuantile T α < empiricalQuantile H T α (fun _ ↦ ρ) X Y ∧
      empiricalQuantile H T α (fun _ ↦ ρ) X Y ≤ (1 - η)⁻¹ * chiSqQuantile T α := by
  intro C T ρ
  have hT' : 0 < T := hT
  have hpos : ∀ t < T, 0 < opEigenvalue C t * spectralHalfGap C t := fun t ht ↦
    (pos_of_lt_selectedTruncation hn hlam0 hΔ0 ht).2.2
  have hne := Finset.nonempty_range_iff.mpr hT'.ne'
  have hm_pos : 0 < (Finset.range T).inf' hne (fun t ↦ opEigenvalue C t * spectralHalfGap C t) :=
    (Finset.lt_inf'_iff hne).mpr fun t ht ↦ hpos t (Finset.mem_range.mp ht)
  have hrho_pos : 0 < ρ := by
    dsimp only [ρ]; rw [calibratedRho_of_pos η n hT']
    exact mul_pos (mul_pos hη0 (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))) hm_pos
  have hden_pos : ∀ t < T, 0 < 1 - ρ / (√(n : ℝ) * opEigenvalue C t * spectralHalfGap C t) :=
    fun t ht ↦ by
      have hnR : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have hdiv_eq : ρ / (√(n : ℝ) * opEigenvalue C t * spectralHalfGap C t) =
          η * ((Finset.range T).inf' hne (fun s ↦ opEigenvalue C s * spectralHalfGap C s) /
            (opEigenvalue C t * spectralHalfGap C t)) := by
        dsimp only [ρ]; rw [calibratedRho_of_pos η n hT']; field_simp [hnR.ne']
      have hfrac : (Finset.range T).inf' hne (fun s ↦ opEigenvalue C s * spectralHalfGap C s) /
          (opEigenvalue C t * spectralHalfGap C t) ≤ 1 :=
        (div_le_one (hpos t ht)).mpr (Finset.inf'_le _ (Finset.mem_range.mpr ht))
      have hmul : η * ((Finset.range T).inf' hne
            (fun s ↦ opEigenvalue C s * spectralHalfGap C s) /
            (opEigenvalue C t * spectralHalfGap C t)) ≤ η :=
        (mul_le_mul_of_nonneg_left hfrac hη0.le).trans_eq (mul_one η)
      rw [hdiv_eq]; linarith
  have hq := calibrated_empiricalQuantile_bounds hn hT' hα0 hα1 hη0 hη1 hpos
  change chiSqQuantile T α <
      averagedQuantile n T α (fun _ ↦ ρ) (opEigenvalue C) (spectralHalfGap C) ∧
    averagedQuantile n T α (fun _ ↦ ρ) (opEigenvalue C) (spectralHalfGap C) ≤
      (1 - η)⁻¹ * chiSqQuantile T α at hq
  rw [← empiricalQuantile_def] at hq
  exact ⟨hrho_pos, hden_pos, hq.1, hq.2⟩

/-- Specialization of `dataDriven_empiricalQuantile_bounds` at the default `η = 1 / 2`
(`\label{eq:rhofinal}`, line 477): `q_{1-α}(χ^2(T̂)) < Q̂_{1-α}(T̂) ≤ 2 q_{1-α}(χ^2(T̂))`. -/
theorem dataDriven_empiricalQuantile_half_bounds {Z : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (X Y : Fin n → Z)
    (hT : 0 < selectedTruncation n (opEigenvalue (empiricalWithinGroupCovOp H X Y))
      (spectralHalfGap (empiricalWithinGroupCovOp H X Y)))
    (hlam0 : 0 < opEigenvalue (empiricalWithinGroupCovOp H X Y) 0)
    (hΔ0 : 0 < spectralHalfGap (empiricalWithinGroupCovOp H X Y) 0) :
    let C := empiricalWithinGroupCovOp H X Y
    let T := selectedTruncation n (opEigenvalue C) (spectralHalfGap C)
    let ρ := calibratedRho (1 / 2) n T (opEigenvalue C) (spectralHalfGap C)
    chiSqQuantile T α < empiricalQuantile H T α (fun _ ↦ ρ) X Y ∧
      empiricalQuantile H T α (fun _ ↦ ρ) X Y ≤ 2 * chiSqQuantile T α := by
  have hb := dataDriven_empiricalQuantile_bounds H hn hα0 hα1 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) X Y hT hlam0 hΔ0
  exact ⟨hb.2.2.1, hb.2.2.2.trans_eq (by norm_num)⟩

/-- Strict upper bound `Q̂_{1-α}(T̂) < (1 - η)⁻¹ q_{1-α}(χ^2(T̂))` whenever `2 ≤ T̂` and `Σ̂`
has simple positive eigenvalues (complementing `counterexample_remark486_strict_upper_at_T1`). -/
theorem dataDriven_empiricalQuantile_strict_lt {Z : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {n : ℕ} (hn : 0 < n) {α η : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hη0 : 0 < η) (hη1 : η < 1) (X Y : Fin n → Z)
    (hT : 2 ≤ selectedTruncation n (opEigenvalue (empiricalWithinGroupCovOp H X Y))
      (spectralHalfGap (empiricalWithinGroupCovOp H X Y)))
    (hsimple : HasSimpleEigenvalues (empiricalWithinGroupCovOp H X Y))
    (hlam0 : 0 < opEigenvalue (empiricalWithinGroupCovOp H X Y) 0) :
    let C := empiricalWithinGroupCovOp H X Y
    let T := selectedTruncation n (opEigenvalue C) (spectralHalfGap C)
    empiricalQuantile H T α (fun _ ↦ calibratedRho η n T (opEigenvalue C) (spectralHalfGap C))
        X Y <
      (1 - η)⁻¹ * chiSqQuantile T α := by
  intro C T
  have hT' : 2 ≤ T := hT
  have hΔ0 : 0 < spectralHalfGap C 0 := spectralHalfGap_pos_of_hasSimpleEigenvalues hsimple hlam0
  have hpos : ∀ t < T, 0 < opEigenvalue C t * spectralHalfGap C t := fun t ht ↦
    (pos_of_lt_selectedTruncation hn hlam0 hΔ0 ht).2.2
  have hlam1_pos : 0 < opEigenvalue C 1 := (pos_of_lt_selectedTruncation hn hlam0 hΔ0 hT').1
  have h10_lam : opEigenvalue C 1 < opEigenvalue C 0 :=
    (hasSimpleEigenvalues_iff.mp hsimple) 0 hlam0
  have h10 : opEigenvalue C 1 * spectralHalfGap C 1 < opEigenvalue C 0 * spectralHalfGap C 0 := by
    simpa [spectralHalfGap_def] using mul_spectralHalfGapFromSeq_one_lt_zero hlam1_pos h10_lam
  rw [empiricalQuantile_def]
  exact calibrated_empiricalQuantile_strict_lt hn hT' hα0 hα1 hη0 hη1 hpos h10

/-- Endpoint limits in `η` for the data-driven empirical quantile (Remark, line 489):
as `η → 0⁺`, `Q̂_{1-α}(T̂) → q_{1-α}(χ^2(T̂))`; as `η → 1⁻`, `Q̂_{1-α}(T̂) → +∞`. -/
theorem dataDriven_empiricalQuantile_tendsto_zero_and_top {Z : Type*} (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Z ℝ] {n : ℕ}
    (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (X Y : Fin n → Z)
    (hT : 0 < selectedTruncation n (opEigenvalue (empiricalWithinGroupCovOp H X Y))
      (spectralHalfGap (empiricalWithinGroupCovOp H X Y)))
    (hlam0 : 0 < opEigenvalue (empiricalWithinGroupCovOp H X Y) 0)
    (hΔ0 : 0 < spectralHalfGap (empiricalWithinGroupCovOp H X Y) 0) :
    let C := empiricalWithinGroupCovOp H X Y
    let T := selectedTruncation n (opEigenvalue C) (spectralHalfGap C)
    Tendsto
        (fun η ↦ empiricalQuantile H T α
          (fun _ ↦ calibratedRho η n T (opEigenvalue C) (spectralHalfGap C)) X Y)
        (𝓝[>] 0) (𝓝 (chiSqQuantile T α)) ∧
      Tendsto
        (fun η ↦ empiricalQuantile H T α
          (fun _ ↦ calibratedRho η n T (opEigenvalue C) (spectralHalfGap C)) X Y)
        (𝓝[<] 1) atTop := by
  intro C T
  have hT' : 0 < T := hT
  have hpos : ∀ t < T, 0 < opEigenvalue C t * spectralHalfGap C t := fun t ht ↦
    (pos_of_lt_selectedTruncation hn hlam0 hΔ0 ht).2.2
  simpa only [empiricalQuantile_def] using
    calibrated_empiricalQuantile_tendsto_zero_and_top hn hT' hα0 hα1 hpos

end DataDrivenSelection

end Papers.arxiv_2604_07153
