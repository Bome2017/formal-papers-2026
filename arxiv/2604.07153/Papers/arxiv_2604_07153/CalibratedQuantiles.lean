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

public import Papers.arxiv_2604_07153.DeterministicBounds

/-!
# Simplified Quantiles, Asymptotic Regime Algebra, and Plug-In Calibration Bounds

Deterministic inequalities for the simplified quantile `simplifiedQuantile`, asymptotic
regime comparisons (`Proposition 1` and `Proposition 2` helpers), and plug-in empirical calibration
bounds (`calibratedRho`, `averagedQuantile`, `maxCalibratedQuantile`) for `arXiv:2604.07153v1`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_07153.nonAsymptoticQuantile_le_simplifiedQuantile`
* `Papers.arxiv_2604_07153.spectralHalfGap_le_opEigenvalue_div_two`
* `Papers.arxiv_2604_07153.eigenvalue_ge_of_mul_spectralHalfGap_ge`
* `Papers.arxiv_2604_07153.quantileTermK1_le_asymptotic`
* `Papers.arxiv_2604_07153.eigenvalueCondition_and_simplifiedQuantileCondition_of_condDeltaLambda`
* `Papers.arxiv_2604_07153.simplifiedQuantile_le_asymptotic`
* `Papers.arxiv_2604_07153.averagedQuantile_le_maxCalibratedQuantile`
* `Papers.arxiv_2604_07153.mul_spectralHalfGapFromSeq_one_lt_zero`
* `Papers.arxiv_2604_07153.calibrated_empiricalQuantile_bounds`
* `Papers.arxiv_2604_07153.calibrated_empiricalQuantile_strict_lt`
* `Papers.arxiv_2604_07153.calibrated_empiricalQuantile_tendsto_zero_and_top`
* `Papers.arxiv_2604_07153.maxCalibratedQuantile_tendsto_chiSqQuantile`

## Source correspondence

* `KernelTesting_arxiv.tex` (`arXiv:2604.07153v1`), Sections
  3.1, 3.4, and 4.1–4.2, and Appendix C.
-/

public section

namespace Papers.arxiv_2604_07153

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped RealInnerProductSpace BigOperators

section SimplifiedAsymptoticAndCalibration

/-- Quantile inequality `𝒬 ≤ 𝒬_s` of Corollary `bound_simple` (lines 850–853). -/
theorem nonAsymptoticQuantile_le_simplifiedQuantile {c : ℝ} {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {Mk δ : ℝ} (hMk : 0 ≤ Mk) (hδ : 0 < δ) (hc : 0 < c) {lam Δ : ℕ → ℝ}
    (hΔ : ∀ t < T, 0 < Δ t) (heig : EigenvalueCondition n T Mk δ lam Δ)
    (hsp3 : SimplifiedQuantileCondition c n T Mk δ lam Δ) :
    nonAsymptoticQuantile n T δ Mk lam Δ ≤ simplifiedQuantile c n T δ Mk lam Δ := by
  have hhp := hp_positivity hn hT hMk hδ hΔ heig
  rw [nonAsymptoticQuantile_of_pos n hT, simplifiedQuantile_of_pos c n hT]
  set hne := Finset.nonempty_range_iff.mpr hT.ne'
  let M : ℝ := (Finset.range T).sup' hne
    (fun t ↦ (lam t - 4 * Mk * √(δ / (n : ℝ))) / (lam t - quantileTermK1 n Mk δ (Δ t)))
  let m : ℝ := (Finset.range T).inf' hne (fun t ↦ Δ t * √(lam t - 4 * Mk * √(δ / (n : ℝ))))
  have hM_nn : 0 ≤ M :=
    (div_pos (hhp.1 0 hT).1 (sub_pos.mpr ((eigenvalueCondition_iff.mp heig) 0 hT))).le.trans
      (Finset.le_sup'
        (fun t ↦ (lam t - 4 * Mk * √(δ / (n : ℝ))) / (lam t - quantileTermK1 n Mk δ (Δ t)))
        (Finset.mem_range.mpr hT))
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff hne).mpr fun t ht ↦ (hhp.2.1 t (Finset.mem_range.mp ht)).1
  have hm_ge : c * quantileTermK2 n Mk δ / √δ ≤ m :=
    Finset.le_inf' hne _ fun t ht ↦
      (simplifiedQuantileCondition_iff.mp hsp3) t (Finset.mem_range.mp ht)
  have hsqrt_δ : 0 < √δ := Real.sqrt_pos.mpr hδ
  have hk2_nn : 0 ≤ quantileTermK2 n Mk δ := quantileTermK2_nonneg hMk
  have hk2_div_le : quantileTermK2 n Mk δ / m ≤ c⁻¹ * √δ := by
    rw [div_le_iff₀ hm_pos]
    have hinv := mul_le_mul_of_nonneg_left ((div_le_iff₀ hsqrt_δ).mp hm_ge) (inv_nonneg.mpr hc.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hinv; linarith
  have hsum_nn : 0 ≤ √δ + quantileTermK2 n Mk δ / m :=
    add_nonneg hsqrt_δ.le (div_nonneg hk2_nn hm_pos.le)
  have hsq_le : (√δ + quantileTermK2 n Mk δ / m) ^ 2 ≤ (1 + c⁻¹) ^ 2 * δ := by
    calc (√δ + quantileTermK2 n Mk δ / m) ^ 2 ≤ ((1 + c⁻¹) * √δ) ^ 2 :=
          pow_le_pow_left₀ hsum_nn (by linarith) 2
    _ = (1 + c⁻¹) ^ 2 * δ := by rw [mul_pow, Real.sq_sqrt hδ.le]
  calc 2 * (T : ℝ) * M * (√δ + quantileTermK2 n Mk δ / m) ^ 2
      ≤ 2 * (T : ℝ) * M * ((1 + c⁻¹) ^ 2 * δ) :=
        mul_le_mul_of_nonneg_left hsq_le (mul_nonneg (by positivity) hM_nn)
  _ = 2 * (1 + c⁻¹) ^ 2 * (T : ℝ) * δ * M := by ring

/-- The spectral half-gap of a Hilbert–Schmidt operator satisfies `Δ_t ≤ λ_t / 2`. -/
theorem spectralHalfGap_le_opEigenvalue_div_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : TauCeti.HilbertSchmidtOp ℝ E E) (t : ℕ) :
    spectralHalfGap C t ≤ opEigenvalue C t / 2 := by
  cases t with
  | zero =>
      rw [spectralHalfGap_def, spectralHalfGapFromSeq_zero]; linarith [opEigenvalue_nonneg C 1]
  | succ k =>
      rw [spectralHalfGap_def, spectralHalfGapFromSeq_succ]
      have hmin := min_le_left (opEigenvalue C (k + 1) - opEigenvalue C (k + 2))
        (opEigenvalue C k - opEigenvalue C (k + 1))
      linarith [opEigenvalue_nonneg C (k + 2)]

/-- First asymptotic implication in Proposition `asymptotic_regime_with_delta_condition`
(lines 399–403): `c₁ M_k^2 √(δ / n) ≤ λ_t Δ_t` with `Δ_t ≤ λ_t / 2` implies
`√(2 c₁) M_k (δ / n)^{1/4} ≤ λ_t`. -/
theorem eigenvalue_ge_of_mul_spectralHalfGap_ge {Mk δ c₁ : ℝ} {n t : ℕ} {lam Δ : ℕ → ℝ}
    (hn : 0 < n) (hMk : 0 ≤ Mk) (hδ : 0 < δ) (hc₁ : 0 < c₁) (hlam : 0 ≤ lam t)
    (hΔ_le : Δ t ≤ lam t / 2)
    (hmul : c₁ * Mk ^ 2 * √(δ / (n : ℝ)) ≤ lam t * Δ t) :
    √(2 * c₁) * Mk * (δ / (n : ℝ)) ^ ((1 : ℝ) / 4) ≤ lam t := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdn_nn : 0 ≤ δ / (n : ℝ) := div_nonneg hδ.le hnR.le
  have hrpow : ((δ / (n : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2 = √(δ / (n : ℝ)) := by
    rw [← Real.rpow_natCast ((δ / (n : ℝ)) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hdn_nn,
      show ((1 : ℝ) / 4) * ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
  have hsq : (√(2 * c₁) * Mk * (δ / (n : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2 ≤ lam t ^ 2 := by
    calc (√(2 * c₁) * Mk * (δ / (n : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2
        = (√(2 * c₁)) ^ 2 * Mk ^ 2 * ((δ / (n : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
    _ = 2 * c₁ * Mk ^ 2 * √(δ / (n : ℝ)) := by rw [Real.sq_sqrt (by positivity), hrpow]
    _ ≤ 2 * (lam t * Δ t) := by linarith
    _ ≤ 2 * (lam t * (lam t / 2)) := by gcongr
    _ = lam t ^ 2 := by ring
  exact (sq_le_sq₀ (by positivity) hlam).mp hsq

/-- Uniform asymptotic upper bound on `quantileTermK1` with explicit constant `κ₀ = 300`. -/
theorem quantileTermK1_le_asymptotic {n : ℕ} (hn : 2 ≤ n) {Mk δ Δt : ℝ} (hMk : 0 < Mk)
    (hδ1 : 1 ≤ δ) (hδn : δ ≤ (n : ℝ)) (hΔt_pos : 0 < Δt) (hΔt_le : Δt ≤ Mk / 2) :
    quantileTermK1 n Mk δ Δt ≤
      4 * Mk * √(δ / (n : ℝ)) + (300 * Mk ^ 2 / Δt) * √(δ / (n : ℝ)) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hδ_pos : 0 < δ := by linarith
  have hsqrt2_lt : √2 < (1.42 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrtδ_ge : 1 ≤ √δ := Real.le_sqrt_of_sq_le (by linarith)
  have hsqrtdn_le : √(δ / (n : ℝ)) ≤ 1 := by rw [Real.sqrt_le_one, div_le_one hn_pos]; exact hδn
  have hMk_le : Mk ≤ Mk ^ 2 / (2 * Δt) := by
    rw [le_div_iff₀ (by positivity)]
    calc Mk * (2 * Δt) ≤ Mk * Mk := by gcongr; linarith
    _ = Mk ^ 2 := (sq Mk).symm
  have hratio_le : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
  have hratio_nn : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg (by linarith) hn_pos.le
  have hdn_le_r : δ / (n : ℝ) ≤ √(δ / (n : ℝ)) := by
    calc δ / (n : ℝ) = √(δ / (n : ℝ)) * √(δ / (n : ℝ)) :=
          (Real.mul_self_sqrt (by positivity)).symm
    _ ≤ 1 * √(δ / (n : ℝ)) := by gcongr
    _ = √(δ / (n : ℝ)) := one_mul _
  have hpieceA : 8 * (((n : ℝ) - 1) / (n : ℝ)) * Mk * √(δ / (n : ℝ)) ≤
      4 * Mk ^ 2 / Δt * √(δ / (n : ℝ)) := by
    calc 8 * (((n : ℝ) - 1) / (n : ℝ)) * Mk * √(δ / (n : ℝ))
        ≤ 8 * 1 * (Mk ^ 2 / (2 * Δt)) * √(δ / (n : ℝ)) := by gcongr
    _ = 4 * Mk ^ 2 / Δt * √(δ / (n : ℝ)) := by ring
  have hpieceB : (2 * Mk / (n : ℝ)) * (2 + √δ) ^ 2 ≤ 9 * Mk ^ 2 / Δt * √(δ / (n : ℝ)) := by
    have h2delta : (2 + √δ) ^ 2 ≤ 9 * δ := by
      calc (2 + √δ) ^ 2 ≤ (3 * √δ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 9 * δ := by rw [mul_pow, Real.sq_sqrt hδ_pos.le]; ring
    calc (2 * Mk / (n : ℝ)) * (2 + √δ) ^ 2 ≤ (2 * Mk / (n : ℝ)) * (9 * δ) := by gcongr
    _ = 18 * Mk * (δ / (n : ℝ)) := by ring
    _ ≤ 18 * (Mk ^ 2 / (2 * Δt)) * √(δ / (n : ℝ)) := by gcongr
    _ = 9 * Mk ^ 2 / Δt * √(δ / (n : ℝ)) := by ring
  have hsqrtn_ge : √2 ≤ √(n : ℝ) := Real.sqrt_le_sqrt hnR
  have hsqrtdn_eq : √δ / √(n : ℝ) = √(δ / (n : ℝ)) := (Real.sqrt_div hδ_pos.le _).symm
  have hsqrt2δ : √(2 * δ) = √2 * √δ := Real.sqrt_mul zero_le_two δ
  have hsqrtδ2 : √(δ / 2) = √δ / √2 := Real.sqrt_div hδ_pos.le 2
  have hdiv2_eq : (√2 + 2) / √2 = 1 + √2 := by
    rw [div_eq_iff (by positivity)]; symm
    calc (1 + √2) * √2 = √2 + √2 * √2 := by ring
    _ = √2 + 2 := by rw [Real.mul_self_sqrt zero_le_two]
  have h4div2 : 4 / √2 = 2 * √2 := by
    rw [div_eq_iff (by positivity)]; symm
    calc 2 * √2 * √2 = 2 * (√2 * √2) := by ring
    _ = 4 := by rw [Real.mul_self_sqrt zero_le_two]; norm_num
  have hsub1 : (√2 * (1 + √(2 * δ)) / (n : ℝ)) * (1 + √(δ / 2)) ≤
      (2 * √2 + 2) * √(δ / (n : ℝ)) := by
    have h1 : √2 * (1 + √(2 * δ)) ≤ (√2 + 2) * √δ := by
      rw [hsqrt2δ]
      calc √2 * (1 + √2 * √δ) ≤ √2 * (√δ + √2 * √δ) := by gcongr
      _ = (√2 + √2 * √2) * √δ := by ring
      _ = (√2 + 2) * √δ := by rw [Real.mul_self_sqrt zero_le_two]
    have hprod : ((√2 + 2) * √δ / (n : ℝ)) * (1 + √(δ / 2)) =
        ((√2 + 2) / √(n : ℝ)) * √(δ / (n : ℝ)) + ((√2 + 2) / √2) * (δ / (n : ℝ)) := by
      rw [hsqrtδ2, ← hsqrtdn_eq]
      calc ((√2 + 2) * √δ / (n : ℝ)) * (1 + √δ / √2)
          = (√2 + 2) * (√δ / (√(n : ℝ) * √(n : ℝ))) +
              ((√2 + 2) / √2) * ((√δ * √δ) / (n : ℝ)) := by
            rw [Real.mul_self_sqrt hn_pos.le]; ring
      _ = ((√2 + 2) / √(n : ℝ)) * (√δ / √(n : ℝ)) + ((√2 + 2) / √2) * (δ / (n : ℝ)) := by
            rw [Real.mul_self_sqrt hδ_pos.le]; ring
    have hterm1 : ((√2 + 2) / √(n : ℝ)) * √(δ / (n : ℝ)) ≤ (1 + √2) * √(δ / (n : ℝ)) := by
      have : (√2 + 2) / √(n : ℝ) ≤ (√2 + 2) / √2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrtn_ge
      rw [hdiv2_eq] at this; gcongr
    have hterm2 : ((√2 + 2) / √2) * (δ / (n : ℝ)) ≤ (1 + √2) * √(δ / (n : ℝ)) := by
      rw [hdiv2_eq]; gcongr
    calc (√2 * (1 + √(2 * δ)) / (n : ℝ)) * (1 + √(δ / 2))
        ≤ ((√2 + 2) * √δ / (n : ℝ)) * (1 + √(δ / 2)) := by gcongr
    _ = ((√2 + 2) / √(n : ℝ)) * √(δ / (n : ℝ)) + ((√2 + 2) / √2) * (δ / (n : ℝ)) := hprod
    _ ≤ (1 + √2) * √(δ / (n : ℝ)) + (1 + √2) * √(δ / (n : ℝ)) := add_le_add hterm1 hterm2
    _ = (2 * √2 + 2) * √(δ / (n : ℝ)) := by ring
  have hsub2 : ((4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) * (1 + √(δ / 2)) ≤
      (4 + 2 * √2) * √(δ / (n : ℝ)) := by
    have hsq_le : (((n : ℝ) - 1) / (n : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ hratio_nn hratio_le
    have h1_le : 4 / √(n : ℝ) ≤ 4 * (√δ / √(n : ℝ)) := by
      calc 4 / √(n : ℝ) = 4 * (1 / √(n : ℝ)) := by ring
      _ ≤ 4 * (√δ / √(n : ℝ)) := by gcongr
    calc ((4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) * (1 + √(δ / 2))
        ≤ (4 / √(n : ℝ) * 1) * (1 + √(δ / 2)) := by gcongr
    _ = 4 / √(n : ℝ) + (4 / √2) * (√δ / √(n : ℝ)) := by rw [hsqrtδ2]; ring
    _ ≤ 4 * (√δ / √(n : ℝ)) + (2 * √2) * (√δ / √(n : ℝ)) := by rw [h4div2]; gcongr
    _ = (4 + 2 * √2) * √(δ / (n : ℝ)) := by rw [hsqrtdn_eq]; ring
  have hpieceC : (24 * Mk ^ 2 / Δt) *
      (√2 * (1 + √(2 * δ)) / (n : ℝ) + (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) *
      (1 + √(δ / 2)) ≤ 287 * Mk ^ 2 / Δt * √(δ / (n : ℝ)) := by
    have hinner : (√2 * (1 + √(2 * δ)) / (n : ℝ) +
        (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) * (1 + √(δ / 2)) ≤
        (6 + 4 * √2) * √(δ / (n : ℝ)) := by rw [add_mul]; linarith
    have hnum_lt : 24 * (6 + 4 * √2) ≤ (287 : ℝ) := by linarith
    calc (24 * Mk ^ 2 / Δt) *
          (√2 * (1 + √(2 * δ)) / (n : ℝ) + (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) *
          (1 + √(δ / 2))
        = (24 * Mk ^ 2 / Δt) * ((√2 * (1 + √(2 * δ)) / (n : ℝ) +
            (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) * (1 + √(δ / 2))) := by ring
    _ ≤ (24 * Mk ^ 2 / Δt) * ((6 + 4 * √2) * √(δ / (n : ℝ))) := by gcongr
    _ = (24 * (6 + 4 * √2)) * (Mk ^ 2 / Δt * √(δ / (n : ℝ))) := by ring
    _ ≤ 287 * Mk ^ 2 / Δt * √(δ / (n : ℝ)) := by
        calc (24 * (6 + 4 * √2)) * (Mk ^ 2 / Δt * √(δ / (n : ℝ)))
            ≤ 287 * (Mk ^ 2 / Δt * √(δ / (n : ℝ))) := by gcongr
        _ = 287 * Mk ^ 2 / Δt * √(δ / (n : ℝ)) := by ring
  rw [quantileTermK1_def,
    show 4 * Mk * (1 + 2 * (((n : ℝ) - 1) / (n : ℝ))) * √(δ / (n : ℝ)) =
      4 * Mk * √(δ / (n : ℝ)) + 8 * (((n : ℝ) - 1) / (n : ℝ)) * Mk * √(δ / (n : ℝ)) by ring]
  linarith [show (4 * Mk ^ 2 / Δt * √(δ / (n : ℝ)) + 287 * Mk ^ 2 / Δt * √(δ / (n : ℝ)) +
      9 * Mk ^ 2 / Δt * √(δ / (n : ℝ))) = (300 * Mk ^ 2 / Δt) * √(δ / (n : ℝ)) by ring]

/-- Under `λ_t Δ_t ≥ 310 M_k^2 √(δ / n)` and `(SP1)` (`Δ_t ≤ M_k / 2`, `1 ≤ δ ≤ n`, `2 ≤ n`),
both `(SP2)` (`EigenvalueCondition`) and `(SP3)` (`SimplifiedQuantileCondition (2 - √2)`) hold
(Proposition `asymptotic_regime_with_delta_condition`, lines 396–414). -/
theorem eigenvalueCondition_and_simplifiedQuantileCondition_of_condDeltaLambda
    {n T : ℕ} (hn : 2 ≤ n) {Mk δ : ℝ} (hMk : 0 < Mk) (hδ1 : 1 ≤ δ) (hδn : δ ≤ (n : ℝ))
    {lam Δ : ℕ → ℝ} (hΔ : ∀ t < T, 0 < Δ t ∧ Δ t ≤ Mk / 2)
    (hsp1 : SpectralGapCondition n T Mk δ Δ)
    (hmul : ∀ t < T, 310 * Mk ^ 2 * √(δ / (n : ℝ)) ≤ lam t * Δ t) :
    EigenvalueCondition n T Mk δ lam Δ ∧
      SimplifiedQuantileCondition (2 - √2) n T Mk δ lam Δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := by linarith
  have hdn_pos : 0 < √(δ / (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt2_gt : (1.41 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_lt : √2 < (1.42 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrtδ_ge : 1 ≤ √δ := Real.le_sqrt_of_sq_le (by linarith)
  have hlam_ge_of : ∀ t < T, (310 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) ≤ lam t := fun t ht ↦ by
    rw [show (310 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) =
        (310 * Mk ^ 2 * √(δ / (n : ℝ))) / Δ t by ring, div_le_iff₀ (hΔ t ht).1]
    exact hmul t ht
  have h4_le_of : ∀ t < T, 4 * Mk * √(δ / (n : ℝ)) ≤ (2 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) :=
    fun t ht ↦ by
      have hΔ_pos := (hΔ t ht).1
      have hMk_le : Mk ≤ Mk ^ 2 / (2 * Δ t) := by
        rw [le_div_iff₀ (by positivity)]
        calc Mk * (2 * Δ t) ≤ Mk * Mk := by gcongr; linarith [(hΔ t ht).2]
        _ = Mk ^ 2 := (sq Mk).symm
      calc 4 * Mk * √(δ / (n : ℝ)) ≤ 4 * (Mk ^ 2 / (2 * Δ t)) * √(δ / (n : ℝ)) := by gcongr
      _ = (2 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) := by ring
  have heig : EigenvalueCondition n T Mk δ lam Δ := by
    rw [eigenvalueCondition_iff]
    intro t ht
    obtain ⟨hΔ_pos, hΔ_le⟩ := hΔ t ht
    have hk1 := quantileTermK1_le_asymptotic hn hMk hδ1 hδn hΔ_pos hΔ_le
    have h4 := h4_le_of t ht
    have hlam_ge := hlam_ge_of t ht
    have hstrict : (302 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) <
        (310 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) := by gcongr; norm_num
    have hadd : (2 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) + (300 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) =
        (302 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) := by ring
    linarith
  refine ⟨heig, simplifiedQuantileCondition_iff.mpr fun t ht ↦ ?_⟩
  obtain ⟨hΔ_pos, _⟩ := hΔ t ht
  have hk2_bound : quantileTermK2 n Mk δ / √δ ≤ 36 * Mk ^ ((3 : ℝ) / 2) * √(δ / (n : ℝ)) := by
    rw [quantileTermK2_def]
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
    calc (12 * Mk ^ ((3 : ℝ) / 2) / √(2 * (n : ℝ))) * (1 + √(2 * δ)) * (1 + √(δ / 2)) / √δ
        = (12 * Mk ^ ((3 : ℝ) / 2)) * (1 / √(2 * (n : ℝ))) * (1 + √(2 * δ)) *
            (1 + √(δ / 2)) / √δ := by ring
    _ ≤ (12 * Mk ^ ((3 : ℝ) / 2)) * ((1 / (1.41 : ℝ)) / √(n : ℝ)) * (2.42 * √δ) *
          ((1 + 1 / (1.41 : ℝ)) * √δ) / √δ := by gcongr
    _ = (12 * ((2.42 : ℝ) * (1 + 1 / (1.41 : ℝ)) / (1.41 : ℝ))) * Mk ^ ((3 : ℝ) / 2) *
          (√δ / √(n : ℝ)) := by field_simp [(Real.sqrt_pos.mpr hδ_pos).ne']
    _ ≤ 36 * Mk ^ ((3 : ℝ) / 2) * √(δ / (n : ℝ)) := by
        rw [← Real.sqrt_div hδ_pos.le (n : ℝ)]; gcongr
  have hlhs_le : (2 - √2) * quantileTermK2 n Mk δ / √δ ≤
      36 * Mk ^ ((3 : ℝ) / 2) * √(δ / (n : ℝ)) := by
    have hk2_div_nn : 0 ≤ quantileTermK2 n Mk δ / √δ :=
      div_nonneg (quantileTermK2_nonneg hMk.le) (Real.sqrt_nonneg _)
    calc (2 - √2) * quantileTermK2 n Mk δ / √δ
        = (2 - √2) * (quantileTermK2 n Mk δ / √δ) := by ring
    _ ≤ 1 * (quantileTermK2 n Mk δ / √δ) := mul_le_mul_of_nonneg_right (by linarith) hk2_div_nn
    _ ≤ 36 * Mk ^ ((3 : ℝ) / 2) * √(δ / (n : ℝ)) := by rwa [one_mul]
  have h4_le_half : 4 * Mk * √(δ / (n : ℝ)) ≤ lam t / 2 := by
    have h4' := h4_le_of t ht
    have hlam_ge := hlam_ge_of t ht
    have h155 : (2 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) ≤ (155 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) := by
      gcongr; norm_num
    have hhalf : (155 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) ≤ lam t / 2 := by
      rw [le_div_iff₀ zero_lt_two,
        show (155 * Mk ^ 2 / Δ t * √(δ / (n : ℝ))) * 2 =
          (310 * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) by ring]
      exact hlam_ge
    exact h4'.trans (h155.trans hhalf)
  have hgap_lb : 6 * √2 * Mk * √(δ / (n : ℝ)) ≤ Δ t := by
    have hsp := (spectralGapCondition_iff.mp hsp1) t ht
    have h1 : (12 * Mk / √(n : ℝ)) * √(δ / 2) ≤ (12 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hdiv12 : 12 / √2 = 6 * √2 := by
      rw [div_eq_iff (by positivity)]; symm
      calc 6 * √2 * √2 = 6 * (√2 * √2) := by ring
      _ = 12 := by rw [Real.mul_self_sqrt zero_le_two]; norm_num
    have h2 : (12 * Mk / √(n : ℝ)) * √(δ / 2) = 6 * √2 * Mk * √(δ / (n : ℝ)) := by
      rw [Real.sqrt_div hδ_pos.le 2, Real.sqrt_div hδ_pos.le (n : ℝ)]
      calc (12 * Mk / √(n : ℝ)) * (√δ / √2) = (12 / √2) * Mk * (√δ / √(n : ℝ)) := by ring
      _ = 6 * √2 * Mk * (√δ / √(n : ℝ)) := by rw [hdiv12]
    linarith [h1.trans hsp.le]
  have hlam_pos : 0 ≤ lam t :=
    nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ 310 * Mk ^ 2 * √(δ / (n : ℝ))).trans
      (hmul t ht)) hΔ_pos
  have hMk3 : (Mk ^ ((3 : ℝ) / 2)) ^ 2 = Mk ^ 3 := by
    rw [← Real.rpow_natCast (Mk ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hMk.le]; norm_num
  have hconst : (1296 : ℝ) ≤ 930 * √2 := by
    have hsq : (1296 : ℝ) ^ 2 ≤ (930 * √2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    exact (sq_le_sq₀ (by norm_num) (by positivity)).mp hsq
  have hprod_eq :
      (1 / 2 : ℝ) * (6 * √2 * Mk * √(δ / (n : ℝ))) * (310 * Mk ^ 2 * √(δ / (n : ℝ))) =
        930 * √2 * Mk ^ 3 * (δ / (n : ℝ)) := by
    calc _ = 930 * √2 * Mk ^ 3 * (√(δ / (n : ℝ)) * √(δ / (n : ℝ))) := by ring
    _ = 930 * √2 * Mk ^ 3 * (δ / (n : ℝ)) := by rw [Real.mul_self_sqrt (by positivity)]
  have hrhs_sq : (36 * Mk ^ ((3 : ℝ) / 2) * √(δ / (n : ℝ))) ^ 2 ≤
      (Δ t * √(lam t - 4 * Mk * √(δ / (n : ℝ)))) ^ 2 := by
    calc (36 * Mk ^ ((3 : ℝ) / 2) * √(δ / (n : ℝ))) ^ 2
        = 1296 * (Mk ^ ((3 : ℝ) / 2)) ^ 2 * (√(δ / (n : ℝ))) ^ 2 := by ring
    _ = 1296 * Mk ^ 3 * (δ / (n : ℝ)) := by rw [hMk3, Real.sq_sqrt (by positivity)]
    _ ≤ (930 * √2) * Mk ^ 3 * (δ / (n : ℝ)) := by gcongr
    _ = (1 / 2 : ℝ) * (6 * √2 * Mk * √(δ / (n : ℝ))) * (310 * Mk ^ 2 * √(δ / (n : ℝ))) :=
      hprod_eq.symm
    _ ≤ (1 / 2 : ℝ) * Δ t * (lam t * Δ t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hgap_lb (by norm_num)) (hmul t ht) (by positivity)
        (by positivity)
    _ = Δ t ^ 2 * (lam t / 2) := by ring
    _ ≤ Δ t ^ 2 * (lam t - 4 * Mk * √(δ / (n : ℝ))) := by gcongr; linarith
    _ = (Δ t * √(lam t - 4 * Mk * √(δ / (n : ℝ)))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
  exact hlhs_le.trans
    ((sq_le_sq₀ (by positivity) (mul_nonneg hΔ_pos.le (Real.sqrt_nonneg _))).mp hrhs_sq)

/-- Asymptotic simplified-quantile bound (Proposition `asymptotic_regime_with_delta_condition`,
line 407). -/
theorem simplifiedQuantile_le_asymptotic {c κ : ℝ} {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {Mk δ : ℝ} (hMk : 0 ≤ Mk) (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (hc : 0 < c) {lam Δ : ℕ → ℝ}
    (hΔ : ∀ t < T, 0 < Δ t)
    (hlam_gt : ∀ t < T, (8 * Mk + κ * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)) < lam t)
    (hk1_le : ∀ t < T,
      quantileTermK1 n Mk δ (Δ t) ≤
        4 * Mk * √(δ / (n : ℝ)) + (κ * Mk ^ 2 / Δ t) * √(δ / (n : ℝ))) :
    simplifiedQuantile c n T δ Mk lam Δ ≤
      2 * (1 + c⁻¹) ^ 2 * (T : ℝ) * δ *
        (Finset.range T).sup' (Finset.nonempty_range_iff.mpr hT.ne')
          (fun t ↦ (lam t - 8 * Mk * √(δ / (n : ℝ))) /
            (lam t - (8 * Mk + κ * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)))) := by
  rw [simplifiedQuantile_of_pos c n hT]
  set hne := Finset.nonempty_range_iff.mpr hT.ne'
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_dn_nn : 0 ≤ √(δ / (n : ℝ)) :=
    Real.le_sqrt_of_sq_le ((zero_pow two_ne_zero).le.trans (div_nonneg hδ hnR.le))
  have hsup_le :
      (Finset.range T).sup' hne
          (fun t ↦ (lam t - 4 * Mk * √(δ / (n : ℝ))) / (lam t - quantileTermK1 n Mk δ (Δ t))) ≤
        (Finset.range T).sup' hne
          (fun t ↦ (lam t - 8 * Mk * √(δ / (n : ℝ))) /
            (lam t - (8 * Mk + κ * Mk ^ 2 / Δ t) * √(δ / (n : ℝ)))) := by
    rw [Finset.sup'_le_iff]
    intro t ht
    have htT : t < T := Finset.mem_range.mp ht
    refine le_trans ?_ (Finset.le_sup' _ ht)
    let a : ℝ := Mk * √(δ / (n : ℝ))
    let κc : ℝ := (κ * Mk ^ 2 / Δ t) * √(δ / (n : ℝ))
    let b : ℝ := quantileTermK1 n Mk δ (Δ t)
    have ha_nn : 0 ≤ a := mul_nonneg hMk hsqrt_dn_nn
    have hκc_nn : 0 ≤ κc :=
      mul_nonneg (div_nonneg (mul_nonneg hκ (sq_nonneg _)) (hΔ t htT).le) hsqrt_dn_nn
    have hden2_pos : 0 < lam t - (8 * a + κc) := by
      have := hlam_gt t htT; dsimp [a, κc]; linarith
    have hb_le : b ≤ 4 * a + κc := by have := hk1_le t htT; dsimp [a, κc, b]; linarith
    have hden1_pos : 0 < lam t - b := by linarith
    have hmagic :
        (lam t - 4 * a) * (lam t - (8 * a + κc)) - (lam t - 8 * a) * (lam t - b) =
          (b - (4 * a + κc)) * (lam t - (8 * a + κc)) + κc * (b - (8 * a + κc)) := by ring
    have hterm1 : (b - (4 * a + κc)) * (lam t - (8 * a + κc)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hden2_pos.le
    have hterm2 : κc * (b - (8 * a + κc)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hκc_nn (by linarith)
    have hquot : (lam t - 4 * a) / (lam t - b) ≤ (lam t - 8 * a) / (lam t - (8 * a + κc)) := by
      rw [div_le_div_iff₀ hden1_pos hden2_pos]; linarith [hmagic, hterm1, hterm2]
    simpa [a, κc, b, mul_assoc, add_mul] using hquot
  have hpre_nn : 0 ≤ 2 * (1 + c⁻¹) ^ 2 * (T : ℝ) * δ :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (pow_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr hc.le)) 2)) (Nat.cast_nonneg T)) hδ
  exact mul_le_mul_of_nonneg_left hsup_le hpre_nn

/-- Direction-averaged quantile bound is at most the max-calibrated quantile bound
(Section 4.1, lines 446–460). -/
theorem averagedQuantile_le_maxCalibratedQuantile {n T : ℕ} (hT : 0 < T) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ρ lam Δ : ℕ → ℝ) :
    averagedQuantile n T α ρ lam Δ ≤ maxCalibratedQuantile n T α ρ lam Δ := by
  rw [averagedQuantile_def, maxCalibratedQuantile_of_pos n hT]
  have hq_pos : 0 < chiSqQuantile T α := by
    rw [chiSqQuantile_def]
    exact chiSquaredMeasure_quantile_pos (Nat.cast_pos.mpr hT) (sub_pos.mpr hα1)
      (sub_lt_self 1 hα0)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  set hne := Finset.nonempty_range_iff.mpr hT.ne'
  let f : ℕ → ℝ := fun t ↦ (1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹
  let M : ℝ := (Finset.range T).sup' hne f
  have hsum_le : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f t ≤ M := by
    have h1 : ∑ t ∈ Finset.range T, f t ≤ ∑ _t ∈ Finset.range T, M :=
      Finset.sum_le_sum fun t ht ↦ Finset.le_sup' f ht
    have hconst : ∑ _t ∈ Finset.range T, M = (T : ℝ) * M := by
      simp [Finset.sum_const, Finset.card_range]
    calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f t ≤ (T : ℝ)⁻¹ * ((T : ℝ) * M) := by
          rw [← hconst]; exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hTpos.le)
    _ = M := by rw [← mul_assoc, inv_mul_cancel₀ hTpos.ne', one_mul]
  exact mul_le_mul_of_nonneg_left hsum_le hq_pos.le

/-- Automatic strict dominance `λ̂_1 Δ̂_1 < λ̂_0 Δ̂_0` whenever `0 < λ̂_1 < λ̂_0` and
`Δ̂ = spectralHalfGapFromSeq λ̂`. -/
theorem mul_spectralHalfGapFromSeq_one_lt_zero {lamHat : ℕ → ℝ}
    (h1_pos : 0 < lamHat 1) (h10 : lamHat 1 < lamHat 0) :
    lamHat 1 * spectralHalfGapFromSeq lamHat 1 <
      lamHat 0 * spectralHalfGapFromSeq lamHat 0 := by
  rw [spectralHalfGapFromSeq_zero, spectralHalfGapFromSeq_succ]
  have hΔ_le : (1 / 2 : ℝ) * min (lamHat 1 - lamHat 2) (lamHat 0 - lamHat 1) ≤
      (1 / 2 : ℝ) * (lamHat 0 - lamHat 1) := by gcongr; exact min_le_right _ _
  exact (mul_le_mul_of_nonneg_left hΔ_le h1_pos.le).trans_lt
    (mul_lt_mul_of_pos_right h10 (by linarith))

private lemma calibratedRho_ratio_eq {n T : ℕ} (hn : 0 < n) (hT : 0 < T) (η : ℝ)
    {lamHat ΔHat : ℕ → ℝ} {t : ℕ} :
    calibratedRho η n T lamHat ΔHat / (√(n : ℝ) * lamHat t * ΔHat t) =
      η * ((Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun s ↦ lamHat s * ΔHat s) / (lamHat t * ΔHat t)) := by
  have hsqrtn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [calibratedRho_of_pos η n hT]; field_simp [hsqrtn_pos.ne']

private lemma calibrated_term_bounds {n T : ℕ} (hn : 0 < n) (hT : 0 < T) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η < 1) {lamHat ΔHat : ℕ → ℝ} (hpos : ∀ t < T, 0 < lamHat t * ΔHat t)
    {t : ℕ} (ht : t ∈ Finset.range T) :
    0 < 1 - calibratedRho η n T lamHat ΔHat / (√(n : ℝ) * lamHat t * ΔHat t) ∧
      (1 - calibratedRho η n T lamHat ΔHat / (√(n : ℝ) * lamHat t * ΔHat t))⁻¹ ≤ (1 - η)⁻¹ := by
  set hne := Finset.nonempty_range_iff.mpr hT.ne'
  have hprod_pos : 0 < lamHat t * ΔHat t := hpos t (Finset.mem_range.mp ht)
  have hfrac_le : (Finset.range T).inf' hne (fun s ↦ lamHat s * ΔHat s) /
      (lamHat t * ΔHat t) ≤ 1 := (div_le_one hprod_pos).mpr (Finset.inf'_le _ ht)
  have hmul_le : η * ((Finset.range T).inf' hne (fun s ↦ lamHat s * ΔHat s) /
      (lamHat t * ΔHat t)) ≤ η := (mul_le_mul_of_nonneg_left hfrac_le hη0).trans_eq (mul_one η)
  rw [calibratedRho_ratio_eq hn hT η]
  have hsub_pos : 0 < 1 - η * ((Finset.range T).inf' hne (fun s ↦ lamHat s * ΔHat s) /
      (lamHat t * ΔHat t)) := by linarith
  exact ⟨hsub_pos, (inv_le_inv₀ hsub_pos (sub_pos.mpr hη1)).mpr (by linarith)⟩

/-- Calibration bounds (Remark at lines 481–487):
`q_{1-α}(χ^2(T)) < Q̂_{1-α}(T) ≤ (1 - η)⁻¹ q_{1-α}(χ^2(T))`. -/
theorem calibrated_empiricalQuantile_bounds {n T : ℕ} (hn : 0 < n) (hT : 0 < T) {α η : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hη0 : 0 < η) (hη1 : η < 1) {lamHat ΔHat : ℕ → ℝ}
    (hpos : ∀ t < T, 0 < lamHat t * ΔHat t) :
    let ρ := fun _ : ℕ ↦ calibratedRho η n T lamHat ΔHat
    chiSqQuantile T α < averagedQuantile n T α ρ lamHat ΔHat ∧
      averagedQuantile n T α ρ lamHat ΔHat ≤ (1 - η)⁻¹ * chiSqQuantile T α := by
  intro ρ
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hq_pos : 0 < chiSqQuantile T α := by
    rw [chiSqQuantile_def]
    exact chiSquaredMeasure_quantile_pos hTpos (sub_pos.mpr hα1) (sub_lt_self 1 hα0)
  set hne := Finset.nonempty_range_iff.mpr hT.ne'
  let m : ℝ := (Finset.range T).inf' hne (fun t ↦ lamHat t * ΔHat t)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun t ht ↦ hpos t (Finset.mem_range.mp ht)
  have hterm_gt : ∀ t ∈ Finset.range T,
      1 < (1 - ρ t / (√(n : ℝ) * lamHat t * ΔHat t))⁻¹ := fun t ht ↦ by
    have hprod_pos : 0 < lamHat t * ΔHat t := hpos t (Finset.mem_range.mp ht)
    have hmul_pos : 0 < η * (m / (lamHat t * ΔHat t)) := mul_pos hη0 (div_pos hm_pos hprod_pos)
    have hsub_pos := (calibrated_term_bounds hn hT hη0.le hη1 hpos ht).1
    rw [calibratedRho_ratio_eq hn hT η] at hsub_pos ⊢
    exact one_lt_inv_iff₀.mpr ⟨hsub_pos, by linarith⟩
  have hsum_lower : (T : ℝ) <
      ∑ t ∈ Finset.range T, (1 - ρ t / (√(n : ℝ) * lamHat t * ΔHat t))⁻¹ := by
    have hconst : ∑ _t ∈ Finset.range T, (1 : ℝ) = (T : ℝ) := by
      simp [Finset.sum_const, Finset.card_range]
    rw [← hconst]
    exact Finset.sum_lt_sum (fun t ht ↦ (hterm_gt t ht).le)
      ⟨0, Finset.mem_range.mpr hT, hterm_gt 0 (Finset.mem_range.mpr hT)⟩
  have havg_lower : 1 < (T : ℝ)⁻¹ *
      ∑ t ∈ Finset.range T, (1 - ρ t / (√(n : ℝ) * lamHat t * ΔHat t))⁻¹ := by
    have := mul_lt_mul_of_pos_left hsum_lower (inv_pos.mpr hTpos)
    rwa [inv_mul_cancel₀ hTpos.ne'] at this
  have hsum_upper :
      ∑ t ∈ Finset.range T, (1 - ρ t / (√(n : ℝ) * lamHat t * ΔHat t))⁻¹ ≤
        (T : ℝ) * (1 - η)⁻¹ := by
    have hconst : ∑ _t ∈ Finset.range T, (1 - η)⁻¹ = (T : ℝ) * (1 - η)⁻¹ := by
      simp [Finset.sum_const, Finset.card_range]
    rw [← hconst]
    exact Finset.sum_le_sum fun t ht ↦ (calibrated_term_bounds hn hT hη0.le hη1 hpos ht).2
  have havg_upper : (T : ℝ)⁻¹ *
      ∑ t ∈ Finset.range T, (1 - ρ t / (√(n : ℝ) * lamHat t * ΔHat t))⁻¹ ≤ (1 - η)⁻¹ := by
    have := mul_le_mul_of_nonneg_left hsum_upper (inv_nonneg.mpr hTpos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hTpos.ne', one_mul] at this
  rw [averagedQuantile_def]
  exact ⟨(mul_lt_mul_of_pos_left havg_lower hq_pos).trans_eq' (mul_one _),
    (mul_le_mul_of_nonneg_left havg_upper hq_pos.le).trans_eq (mul_comm _ _)⟩

/-- Strict upper calibration bound `Q̂_{1-α}(T) < (1 - η)⁻¹ q_{1-α}(χ^2(T))` when `2 ≤ T` and
`λ̂_1 Δ̂_1 < λ̂_0 Δ̂_0` (Remark at lines 481–487). -/
theorem calibrated_empiricalQuantile_strict_lt {n T : ℕ} (hn : 0 < n) (hT : 2 ≤ T) {α η : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hη0 : 0 < η) (hη1 : η < 1) {lamHat ΔHat : ℕ → ℝ}
    (hpos : ∀ t < T, 0 < lamHat t * ΔHat t) (h10 : lamHat 1 * ΔHat 1 < lamHat 0 * ΔHat 0) :
    averagedQuantile n T α (fun _ ↦ calibratedRho η n T lamHat ΔHat) lamHat ΔHat <
      (1 - η)⁻¹ * chiSqQuantile T α := by
  have hT_pos : 0 < T := lt_of_lt_of_le (by decide) hT
  have hTR_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hq_pos : 0 < chiSqQuantile T α := by
    rw [chiSqQuantile_def]
    exact chiSquaredMeasure_quantile_pos hTR_pos (sub_pos.mpr hα1) (sub_lt_self 1 hα0)
  set hne := Finset.nonempty_range_iff.mpr hT_pos.ne'
  let m : ℝ := (Finset.range T).inf' hne (fun t ↦ lamHat t * ΔHat t)
  let ρ : ℕ → ℝ := fun _ ↦ calibratedRho η n T lamHat ΔHat
  have hterm0_lt : (1 - ρ 0 / (√(n : ℝ) * lamHat 0 * ΔHat 0))⁻¹ < (1 - η)⁻¹ := by
    have hprod0_pos : 0 < lamHat 0 * ΔHat 0 := hpos 0 hT_pos
    have hm_lt0 : m < lamHat 0 * ΔHat 0 :=
      lt_of_le_of_lt (Finset.inf'_le _ (Finset.mem_range.mpr (by omega))) h10
    have hmul_lt : η * (m / (lamHat 0 * ΔHat 0)) < η :=
      (mul_lt_mul_of_pos_left ((div_lt_one hprod0_pos).mpr hm_lt0) hη0).trans_eq (mul_one η)
    rw [calibratedRho_ratio_eq hn hT_pos η]
    exact (inv_lt_inv₀ (by linarith [sub_pos.mpr hη1]) (sub_pos.mpr hη1)).mpr (by linarith)
  have hsum_lt :
      ∑ t ∈ Finset.range T, (1 - ρ t / (√(n : ℝ) * lamHat t * ΔHat t))⁻¹ <
        (T : ℝ) * (1 - η)⁻¹ := by
    have hconst : ∑ _t ∈ Finset.range T, (1 - η)⁻¹ = (T : ℝ) * (1 - η)⁻¹ := by
      simp [Finset.sum_const, Finset.card_range]
    rw [← hconst]
    exact Finset.sum_lt_sum (fun t ht ↦ (calibrated_term_bounds hn hT_pos hη0.le hη1 hpos ht).2)
      ⟨0, Finset.mem_range.mpr hT_pos, hterm0_lt⟩
  have havg_lt :
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (1 - ρ t / (√(n : ℝ) * lamHat t * ΔHat t))⁻¹ <
        (1 - η)⁻¹ := by
    have := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hTR_pos)
    rwa [← mul_assoc, inv_mul_cancel₀ hTR_pos.ne', one_mul] at this
  rw [averagedQuantile_def]
  exact (mul_lt_mul_of_pos_left havg_lt hq_pos).trans_eq (mul_comm _ _)

/-- Endpoint limits of the calibrated empirical quantile (Remark, line 489): as `η → 0⁺`,
`Q̂_{1-α}(T) → q_{1-α}(χ^2(T))`; as `η → 1⁻`, `Q̂_{1-α}(T) → +∞`. -/
theorem calibrated_empiricalQuantile_tendsto_zero_and_top {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {lamHat ΔHat : ℕ → ℝ}
    (hpos : ∀ t < T, 0 < lamHat t * ΔHat t) :
    Tendsto
        (fun η ↦ averagedQuantile n T α (fun _ ↦ calibratedRho η n T lamHat ΔHat) lamHat ΔHat)
        (𝓝[>] 0) (𝓝 (chiSqQuantile T α)) ∧
      Tendsto
        (fun η ↦ averagedQuantile n T α (fun _ ↦ calibratedRho η n T lamHat ΔHat) lamHat ΔHat)
        (𝓝[<] 1) atTop := by
  have hTR_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hq_pos : 0 < chiSqQuantile T α := by
    rw [chiSqQuantile_def]
    exact chiSquaredMeasure_quantile_pos hTR_pos (sub_pos.mpr hα1) (sub_lt_self 1 hα0)
  set hne := Finset.nonempty_range_iff.mpr hT.ne'
  let m : ℝ := (Finset.range T).inf' hne (fun t ↦ lamHat t * ΔHat t)
  constructor
  · have hsum_tend :
        Tendsto (fun η : ℝ ↦ ∑ t ∈ Finset.range T,
            (1 - calibratedRho η n T lamHat ΔHat / (√(n : ℝ) * lamHat t * ΔHat t))⁻¹)
          (𝓝 0) (𝓝 (T : ℝ)) := by
      have hconst : ∑ _t ∈ Finset.range T, (1 : ℝ) = (T : ℝ) := by
        simp [Finset.sum_const, Finset.card_range]
      rw [← hconst]
      refine tendsto_finsetSum (Finset.range T) fun t ht ↦ ?_
      have hterm_eq : (fun η : ℝ ↦
          (1 - calibratedRho η n T lamHat ΔHat / (√(n : ℝ) * lamHat t * ΔHat t))⁻¹) =
          fun η ↦ (1 - η * (m / (lamHat t * ΔHat t)))⁻¹ := funext fun η ↦ by
        rw [calibratedRho_ratio_eq hn hT η]
      rw [hterm_eq]
      have hlim1 : Tendsto (fun η : ℝ ↦ 1 - η * (m / (lamHat t * ΔHat t))) (𝓝 0)
          (𝓝 (1 - 0 * (m / (lamHat t * ΔHat t)))) :=
        tendsto_const_nhds.sub (tendsto_id.mul_const _)
      rw [zero_mul, sub_zero] at hlim1
      simpa using hlim1.inv₀ one_ne_zero
    have havg : Tendsto
        (fun η ↦ averagedQuantile n T α (fun _ ↦ calibratedRho η n T lamHat ΔHat) lamHat ΔHat)
        (𝓝 0) (𝓝 (chiSqQuantile T α)) := by
      simp_rw [averagedQuantile_def]
      have hlim := (tendsto_const_nhds (x := chiSqQuantile T α)).mul
        ((tendsto_const_nhds (x := (T : ℝ)⁻¹)).mul hsum_tend)
      simpa [inv_mul_cancel₀ hTR_pos.ne'] using hlim
    exact havg.mono_left nhdsWithin_le_nhds
  · obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun t ↦ lamHat t * ΔHat t)
    have ht₀_pos : 0 < lamHat t₀ * ΔHat t₀ := hpos t₀ (Finset.mem_range.mp ht₀_mem)
    have hinv_tend : Tendsto (fun η : ℝ ↦ (1 - η)⁻¹) (𝓝[<] 1) atTop := by
      have hlim0 : Tendsto (fun η : ℝ ↦ 1 - η) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at hlim0
      exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim0.mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun η hη ↦ sub_pos.mpr hη⟩)
    have hscaled : Tendsto (fun η : ℝ ↦ (chiSqQuantile T α / (T : ℝ)) * (1 - η)⁻¹)
        (𝓝[<] 1) atTop := Tendsto.const_mul_atTop (div_pos hq_pos hTR_pos) hinv_tend
    refine tendsto_atTop_mono' (𝓝[<] 1) ?_ hscaled
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with η hη
    have hnonneg : ∀ t ∈ Finset.range T,
        0 ≤ (1 - calibratedRho η n T lamHat ΔHat / (√(n : ℝ) * lamHat t * ΔHat t))⁻¹ :=
      fun t ht ↦ inv_nonneg.mpr (calibrated_term_bounds hn hT hη.1.le hη.2 hpos ht).1.le
    have ht₀_term :
        (1 - calibratedRho η n T lamHat ΔHat / (√(n : ℝ) * lamHat t₀ * ΔHat t₀))⁻¹ =
          (1 - η)⁻¹ := by
      rw [calibratedRho_ratio_eq hn hT η]
      change (1 - η * (m / (lamHat t₀ * ΔHat t₀)))⁻¹ = _
      have hm_eq : m = lamHat t₀ * ΔHat t₀ := ht₀_eq
      rw [hm_eq, div_self ht₀_pos.ne', mul_one]
    have hsingle : (1 - η)⁻¹ ≤ ∑ t ∈ Finset.range T,
        (1 - calibratedRho η n T lamHat ΔHat / (√(n : ℝ) * lamHat t * ΔHat t))⁻¹ :=
      ht₀_term ▸ Finset.single_le_sum hnonneg ht₀_mem
    rw [averagedQuantile_def]
    calc (chiSqQuantile T α / (T : ℝ)) * (1 - η)⁻¹
        = chiSqQuantile T α * ((T : ℝ)⁻¹ * (1 - η)⁻¹) := by ring
    _ ≤ chiSqQuantile T α * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          (1 - calibratedRho η n T lamHat ΔHat / (√(n : ℝ) * lamHat t * ΔHat t))⁻¹) := by gcongr

/-- Eventual denominator positivity, strict upward calibration
`q_{1-α}(χ^2(T)) < max_{t < T} ...`, and asymptotic convergence
`maxCalibratedQuantile n T α ρ lam Δ → chiSqQuantile T α` as `n → ∞`
(Section 4.1, lines 449–454). -/
theorem maxCalibratedQuantile_tendsto_chiSqQuantile {T : ℕ} (hT : 0 < T) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ρ lam Δ : ℕ → ℝ) (hρ : ∀ t < T, 0 < ρ t)
    (hpos : ∀ t < T, 0 < lam t * Δ t) :
    (∀ᶠ n : ℕ in atTop,
        (∀ t < T, 0 < 1 - ρ t / (√(n : ℝ) * lam t * Δ t)) ∧
          chiSqQuantile T α < maxCalibratedQuantile n T α ρ lam Δ) ∧
      Tendsto (fun n : ℕ ↦ maxCalibratedQuantile n T α ρ lam Δ) atTop
        (𝓝 (chiSqQuantile T α)) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hq_pos : 0 < chiSqQuantile T α := by
    rw [chiSqQuantile_def]
    exact chiSquaredMeasure_quantile_pos hTpos (sub_pos.mpr hα1) (sub_lt_self 1 hα0)
  have hdiv : ∀ t ∈ Finset.range T,
      Tendsto (fun n : ℕ ↦ ρ t / (√(n : ℝ) * lam t * Δ t)) atTop (𝓝 0) := by
    intro t _
    have hinv : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have heq : (fun n : ℕ ↦ ρ t / (√(n : ℝ) * lam t * Δ t)) =
        fun n : ℕ ↦ (ρ t / (lam t * Δ t)) * (√(n : ℝ))⁻¹ := funext fun n ↦ by ring
    rw [heq]; simpa using hinv.const_mul (ρ t / (lam t * Δ t))
  have hterm : ∀ t ∈ Finset.range T,
      Tendsto (fun n : ℕ ↦ (1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹) atTop (𝓝 1) := by
    intro t ht
    have hsub : Tendsto (fun n : ℕ ↦ 1 - ρ t / (√(n : ℝ) * lam t * Δ t)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hdiv t ht)
    simpa using hsub.inv₀ one_ne_zero
  set hne := Finset.nonempty_range_iff.mpr hT.ne'
  have hev : ∀ᶠ n : ℕ in atTop,
      (∀ t < T, 0 < 1 - ρ t / (√(n : ℝ) * lam t * Δ t)) ∧
        chiSqQuantile T α < maxCalibratedQuantile n T α ρ lam Δ := by
    have hev_all : ∀ᶠ n : ℕ in atTop,
        1 ≤ n ∧ ∀ t ∈ Finset.range T, ρ t / (√(n : ℝ) * lam t * Δ t) < 1 :=
      (eventually_ge_atTop 1).and <|
        (eventually_all_finset (Finset.range T)).mpr fun t ht ↦
          (hdiv t ht).eventually (Iio_mem_nhds one_pos)
    refine hev_all.mono fun n ⟨hn1, hn_lt⟩ ↦ ?_
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
    have hden_pos : ∀ t < T, 0 < 1 - ρ t / (√(n : ℝ) * lam t * Δ t) := fun t ht ↦
      sub_pos.mpr (hn_lt t (Finset.mem_range.mpr ht))
    have hgt0 : 1 < (1 - ρ 0 / (√(n : ℝ) * lam 0 * Δ 0))⁻¹ := by
      have hden0_pos : 0 < 1 - ρ 0 / (√(n : ℝ) * lam 0 * Δ 0) := hden_pos 0 hT
      have hratio0_pos : 0 < ρ 0 / (√(n : ℝ) * lam 0 * Δ 0) := by
        rw [show √(n : ℝ) * lam 0 * Δ 0 = √(n : ℝ) * (lam 0 * Δ 0) by ring]
        exact div_pos (hρ 0 hT) (mul_pos hsqrt_pos (hpos 0 hT))
      exact one_lt_inv_iff₀.mpr ⟨hden0_pos, by linarith⟩
    have hsup_gt : 1 < (Finset.range T).sup' hne
        (fun t ↦ (1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹) :=
      lt_of_lt_of_le hgt0
        (Finset.le_sup' (fun t ↦ (1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹)
          (Finset.mem_range.mpr hT))
    refine ⟨hden_pos, ?_⟩
    rw [maxCalibratedQuantile_of_pos n hT]
    exact (mul_lt_mul_of_pos_left hsup_gt hq_pos).trans_eq' (mul_one _)
  have hsup : Tendsto (fun n : ℕ ↦
      (Finset.range T).sup' hne (fun t ↦ (1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹))
      atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hev' : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Finset.range T,
        |(1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹ - 1| < ε :=
      (eventually_all_finset (Finset.range T)).mpr fun t ht ↦ by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hterm t ht) ε hε
        exact eventually_atTop.mpr ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev'
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hlt_all : ∀ t ∈ Finset.range T,
        1 - ε < (1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹ ∧
          (1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹ < 1 + ε := fun t ht ↦ by
      have := abs_lt.mp (hN n hn t ht); exact ⟨by linarith, by linarith⟩
    have hlow : 1 - ε <
        (Finset.range T).sup' hne (fun t ↦ (1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹) :=
      (hlt_all 0 (Finset.mem_range.mpr hT)).1.trans_le
        (Finset.le_sup' (fun t ↦ (1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹)
          (Finset.mem_range.mpr hT))
    have hhigh :
        (Finset.range T).sup' hne (fun t ↦ (1 - ρ t / (√(n : ℝ) * lam t * Δ t))⁻¹) < 1 + ε :=
      (Finset.sup'_lt_iff hne).mpr fun t ht ↦ (hlt_all t ht).2
    exact ⟨by linarith, by linarith⟩
  have hlim : Tendsto (fun n : ℕ ↦ maxCalibratedQuantile n T α ρ lam Δ) atTop
      (𝓝 (chiSqQuantile T α * 1)) := by
    simp_rw [maxCalibratedQuantile_of_pos _ hT]; exact tendsto_const_nhds.mul hsup
  exact ⟨hev, by simpa using hlim⟩

end SimplifiedAsymptoticAndCalibration

end Papers.arxiv_2604_07153
