module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v2), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.MainTheorem

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Known Survival Set Specialization (`cor:knownSurvivalSet` and `rem:improving`)

Formalization of Appendix B.2 (`cor:knownSurvivalSet`, `main.tex` L932--951) and
`rem:improving` (`main.tex` L3324--3328) for *Linear Regression with Unknown Truncation
Beyond Gaussian Features* (`arXiv:2602.12534v2`), proved under standard Lean axioms:

- `knownSurvivalSet_parameter_estimation` (for explicitly given endpoints `l₀, r₀ : Fin k → ℝ`)
  and `knownSurvivalSet_general_parameter_estimation` (for any known
  `IsUnionOfIntervals k SStar`): bypassing Phase I set learning and directly running Phase II
  `algReduction` yields sample complexity $\exp(\mathrm{poly}(\sigma, \beta, 1/\rho, 1/\alpha))
  \cdot \widetilde{O}(d (1 + R)^2 \zeta^{-2} \log(1/\delta))$ and polynomial work
  `algReductionWork ≤ workCap`. As noted in `rem:improving` (`main.tex` L3324--3328), the
  $\exp(\mathrm{poly}(\sigma, \beta, 1/\rho, 1/\alpha))$ factor stems from analyzing `algReduction`
  over the Euclidean ball `projectionBall` rather than the algebraic projection set of
  Daskalakis–Gouleakis–Tzamos (2019).

## Main declarations

- `Papers.«arxiv-2602.12534».knownClippedLeft`, `Papers.«arxiv-2602.12534».knownClippedRight`
- `Papers.«arxiv-2602.12534».knownSurvivalSet_parameter_estimation`
- `Papers.«arxiv-2602.12534».knownSurvivalSet_general_parameter_estimation`

## Source correspondence

- `cor:knownSurvivalSet` (`main.tex` L932--951) and `rem:improving` (`main.tex` L3324--3328):
  `knownSurvivalSet_parameter_estimation`, `knownSurvivalSet_general_parameter_estimation`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section KnownSurvivalSet

private lemma clipped_known_responseMarginalMass_le
    {d : ℕ} {D : Measure (Euc d)} [IsProbabilityMeasure D] {wStar : Euc d} {SStar S_clip : Set ℝ}
    {α β R σ ε R_S : ℝ} (hSStar : MeasurableSet SStar) (hS_clip : MeasurableSet S_clip)
    (hmass : HasSurvivalMass D wStar SStar α)
    (hsg : IsSubGaussianFeature D σ) (hβ : ‖∫ x, x ∂D‖ ≤ β) (hR : ‖wStar‖ ≤ R)
    (hε0 : 0 < ε) (hε_half : ε < 1 / 2) (hRS : R_S = mainClipRadius α β R σ ε)
    (hzero : ∀ x : Euc d,
      survivalProb x wStar (symmDiff (SStar ∩ Set.Icc (-R_S) R_S) S_clip) = 0) :
    responseMarginalMass D wStar wStar SStar (symmDiff SStar S_clip) ≤ ε := by
  let Dobs := obsFeatureMeasure D wStar SStar
  have : IsProbabilityMeasure Dobs :=
    isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hmass.expectedSurvivalProb_pos
  have : IsProbabilityMeasure (responseMarginalMeasure D wStar wStar SStar) :=
    isProbabilityMeasure_responseMarginalMeasure D wStar wStar hSStar hmass.expectedSurvivalProb_pos
  let Λ := 2 * (σ + β); let M := 3 * (σ + β)
  have hmom := hsg.hasFeatureMomentBounds hβ
  have hdiff_le : |⟪wStar, (∫ x, x ∂D) - (∫ x, x ∂Dobs)⟫_ℝ| ≤ ‖wStar‖ * (Λ / α) := by
    by_cases hw0 : wStar = 0
    · subst hw0; simp
    · have hwn : 0 < ‖wStar‖ := norm_pos_iff.mpr hw0
      set u := ‖wStar‖⁻¹ • wStar
      have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hwn.ne']
      have hsq := sq_inner_mean_sub_obsMean_le hSStar hmass hmom hsg.2.1 hu
      have hu_le : |⟪u, (∫ x, x ∂D) - (∫ x, x ∂Dobs)⟫_ℝ| ≤ Λ / α :=
        (sq_le_sq₀ (abs_nonneg _) (div_nonneg hmom.1 hmass.1.le)).mp (by rwa [sq_abs, div_pow])
      have hsc : ⟪wStar, (∫ x, x ∂D) - (∫ x, x ∂Dobs)⟫_ℝ =
          ‖wStar‖ * ⟪u, (∫ x, x ∂D) - (∫ x, x ∂Dobs)⟫_ℝ := by
        dsimp [u]
        rw [inner_smul_left, conj_trivial, ← mul_assoc, mul_inv_cancel₀ hwn.ne', one_mul]
      rw [hsc, abs_mul, abs_of_pos hwn]
      exact mul_le_mul_of_nonneg_left hu_le hwn.le
  set μhat := ∫ x, x ∂Dobs
  set L := intervalBoundRadius wStar σ α Λ ε
  have hσ0 : 0 ≤ σ := zero_le_one.trans hsg.1
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have hclip_ge : setLearningClipRadius wStar (∫ x, x ∂D) σ α Λ ε ≤ R_S := by
    have hα0 : 0 < α := hmass.1
    have hΛ0 : 0 ≤ Λ := by dsimp [Λ]; positivity
    have h1 := setLearningClipRadius_le_mul_sqrt_log_inv wStar (∫ x, x ∂D) (Λ := Λ)
      hsg.1 hα0 hmass.2.1 hΛ0 hε0 hε_half
    have h1α : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα0).mpr hmass.2.1)
    have hlogε : 0 ≤ Real.log (1 / ε) :=
      Real.log_nonneg ((one_le_div hε0).mpr (by linarith only [hε_half]))
    have hpos_mid : 0 ≤ ‖∫ x, x ∂D‖ + σ + 2 * (σ + β) / α := by positivity
    have hpos_R : 0 ≤ 1 + R := by positivity
    refine h1.trans ?_
    rw [hRS, mainClipRadius_def]
    dsimp [Λ]
    simp only [mul_assoc]
    gcongr
  have habs_shift : |⟪wStar, μhat⟫_ℝ| + L ≤ R_S := by
    have htri : |⟪wStar, μhat⟫_ℝ| ≤
        |⟪wStar, ∫ x, x ∂D⟫_ℝ| + |⟪wStar, (∫ x, x ∂D) - μhat⟫_ℝ| := by
      have : ⟪wStar, μhat⟫_ℝ = ⟪wStar, ∫ x, x ∂D⟫_ℝ - ⟪wStar, (∫ x, x ∂D) - μhat⟫_ℝ := by
        rw [inner_sub_right]; ring
      rw [this]; exact abs_sub _ _
    have hcs : |⟪wStar, ∫ x, x ∂D⟫_ℝ| ≤ ‖wStar‖ * ‖∫ x, x ∂D‖ := abs_real_inner_le_norm _ _
    rw [setLearningClipRadius_def] at hclip_ge
    linarith
  have hT_sub : Set.Icc (⟪wStar, μhat⟫_ℝ - L) (⟪wStar, μhat⟫_ℝ + L) ⊆ Set.Icc (-R_S) R_S :=
    fun z ⟨hz1, hz2⟩ ↦ by
      rcases abs_le.mp (show |⟪wStar, μhat⟫_ℝ| ≤ R_S - L by linarith) with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  let μy := responseMarginalMeasure D wStar wStar SStar
  have hI_ge : 1 - ε / 2 ≤ μy.real (Set.Icc (-R_S) R_S) := by
    have hL := responseMarginalMass_Icc_obsMean_ge hSStar hmass hmom hsg hε0
      (by linarith : ε ≤ 1) (le_refl L)
    dsimp only at hL
    rw [← responseMarginalMeasure_real_eq_responseMarginalMass D wStar wStar hSStar
      measurableSet_Icc] at hL
    exact hL.trans (measureReal_mono hT_sub (measure_ne_top μy _))
  have hcompl_le : μy.real (Set.Icc (-R_S) R_S)ᶜ ≤ ε / 2 := by
    rw [measureReal_compl measurableSet_Icc, probReal_univ]
    linarith
  set T_diff : Set ℝ := symmDiff (SStar ∩ Set.Icc (-R_S) R_S) S_clip
  have hsd_sub : symmDiff SStar S_clip ⊆ (Set.Icc (-R_S) R_S)ᶜ ∪ T_diff := fun z hz ↦ by
    by_cases hzI : z ∈ Set.Icc (-R_S) R_S
    · refine Or.inr ?_
      rcases hz with ⟨hzS, hzC⟩ | ⟨hzC, hzS⟩
      · exact Or.inl ⟨⟨hzS, hzI⟩, hzC⟩
      · exact Or.inr ⟨hzC, fun h ↦ hzS h.1⟩
    · exact Or.inl hzI
  have hT_m : MeasurableSet T_diff := (hSStar.inter measurableSet_Icc).symmDiff hS_clip
  have hsd_m : MeasurableSet (symmDiff SStar S_clip) := hSStar.symmDiff hS_clip
  have hT_zero : μy.real T_diff = 0 := by
    rw [responseMarginalMeasure_real_eq_responseMarginalMass D wStar wStar hSStar hT_m,
      responseMarginalMass_def]
    simp_rw [hzero]
    exact integral_zero _ _
  have hmono : μy.real (symmDiff SStar S_clip) ≤ μy.real ((Set.Icc (-R_S) R_S)ᶜ ∪ T_diff) :=
    measureReal_mono hsd_sub (measure_ne_top μy _)
  have hunion : μy.real ((Set.Icc (-R_S) R_S)ᶜ ∪ T_diff) ≤
      μy.real (Set.Icc (-R_S) R_S)ᶜ + μy.real T_diff :=
    measureReal_union_le (Set.Icc (-R_S) R_S)ᶜ T_diff
  rw [← responseMarginalMeasure_real_eq_responseMarginalMass D wStar wStar hSStar hsd_m]
  linarith only [hmono, hunion, hcompl_le, hT_zero, hε0]

private lemma knownSetParams_bounds (d : ℕ) {α β R σ ρ ζ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ) (hβ0 : 0 ≤ β) (hR0 : 0 ≤ R)
    (hζ : 0 < ζ) :
    0 < min ρ 1 ∧ min ρ 1 ≤ 1 ∧ 1 ≤ σ + β ∧ 1 ≤ (d : ℝ) + 1 ∧ 1 ≤ 1 + R ∧
      2 ≤ 2 * (σ + β) ∧ 1 ≤ 2 * (σ + β) ∧ 1 ≤ 3 * (σ + β) ∧ 0 < min ζ 1 ∧ min ζ 1 ≤ 1 ∧
      1 ≤ ((d : ℝ) + 1) * (1 + R) * (σ + β) * (2 * (σ + β)) * (3 * (σ + β)) /
          (min ρ 1 * α * min ζ 1) ∧
      1 ≤ 1 + Real.log (((d : ℝ) + 1) * (1 + R) * (σ + β) * (2 * (σ + β)) * (3 * (σ + β)) /
          (min ρ 1 * α * min ζ 1)) := by
  have hρ'0 : 0 < min ρ 1 := lt_min hρ0 zero_lt_one
  have hρ'1 : min ρ 1 ≤ 1 := min_le_right ρ 1
  have hS1 : 1 ≤ σ + β := by linarith only [hσ1, hβ0]
  have hD1 : 1 ≤ (d : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) d]
  have hW1 : 1 ≤ 1 + R := by linarith only [hR0]
  have hΛ2 : 2 ≤ 2 * (σ + β) := by linarith only [hS1]
  have hΛ1 : 1 ≤ 2 * (σ + β) := by linarith only [hΛ2]
  have hM1 : 1 ≤ 3 * (σ + β) := by linarith only [hS1]
  have hζ1_pos : 0 < min ζ 1 := lt_min hζ zero_lt_one
  have hζ1_le1 : min ζ 1 ≤ 1 := min_le_right ζ 1
  have hU1 : 1 ≤ ((d : ℝ) + 1) * (1 + R) * (σ + β) * (2 * (σ + β)) * (3 * (σ + β)) /
      (min ρ 1 * α * min ζ 1) := by
    refine (one_le_div (by positivity)).mpr ?_
    have hden1 : min ρ 1 * α ≤ 1 := (mul_le_of_le_one_left hα0.le hρ'1).trans hα1
    have hden : min ρ 1 * α * min ζ 1 ≤ 1 :=
      (mul_le_of_le_one_left hζ1_pos.le hden1).trans hζ1_le1
    have hnum : 1 ≤ ((d : ℝ) + 1) * (1 + R) * (σ + β) * (2 * (σ + β)) * (3 * (σ + β)) := by
      calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    exact hden.trans hnum
  have hLlog1 : 1 ≤ 1 + Real.log (((d : ℝ) + 1) * (1 + R) * (σ + β) * (2 * (σ + β)) *
      (3 * (σ + β)) / (min ρ 1 * α * min ζ 1)) := by
    linarith only [Real.log_nonneg hU1]
  exact ⟨hρ'0, hρ'1, hS1, hD1, hW1, hΛ2, hΛ1, hM1, hζ1_pos, hζ1_le1, hU1, hLlog1⟩

private lemma one_add_log_inv_mainSetError_le (d : ℕ) {α β R σ ρ ζ δ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ)
    (hβ0 : 0 ≤ β) (hR0 : 0 ≤ R) (hζ : 0 < ζ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    1 + Real.log (1 / mainSetError d α β R σ ρ ζ) ≤
      72000 * ((3 * (σ + β)) ^ 4 * (2 * (σ + β)) ^ 2 / (min ρ 1 ^ 6 * α ^ 3)) *
        (1 + Real.log (((d : ℝ) + 1) * (1 + R) * (σ + β) * (2 * (σ + β)) * (3 * (σ + β)) /
          (min ρ 1 * α * min ζ 1))) := by
  set Λ := 2 * (σ + β)
  set M := 3 * (σ + β)
  set ρ' := min ρ 1
  set D1 := (d : ℝ) + 1
  set S_sm := σ + β
  set W := 1 + R
  set ζ1 := min ζ 1
  set U := D1 * W * S_sm * Λ * M / (ρ' * α * ζ1)
  set Llog := 1 + Real.log U
  obtain ⟨hρ'0, hρ'1, hS1, hD1, hW1, hΛ2, hΛ1, hM1, hζ1_pos, hζ1_le1, hU1, hLlog1⟩ :=
    knownSetParams_bounds d hα0 hα1 hρ0 hσ1 hβ0 hR0 hζ
  have hΛ_eq : max Λ 1 = Λ := max_eq_left hΛ1
  have hM_eq : max M 1 = M := max_eq_left hM1
  have hsched := (reduction_parameter_estimation_schedule d 0 (α := α) (Λ := Λ) (M := M)
    (ρ := ρ) (σ := σ) (μ_bd := β) (W_bd := R) (C_R := 1) (ε := 1) (ζ := ζ) (δ := δ)
    hα0 hα1 hρ0 hσ1 hβ0 hR0 zero_le_one hζ hδ0 (by linarith only [hδ1]) zero_lt_one le_rfl).2.1
  rw [hΛ_eq, hM_eq] at hsched
  set low : ℝ := (1 / (10 ^ 9 : ℝ)) ^ 24 *
      Real.exp (-(96 + 34560 * M ^ 4 * Λ ^ 2 / (ρ' ^ 6 * α ^ 3))) *
      (α ^ 144 * ρ' ^ 240 / (Λ ^ 216 * M ^ 4)) *
      (ζ1 ^ 24 / (D1 ^ 12 * W ^ 16 * S_sm ^ 16 * (1 + 1) ^ 16))
  have hlow_pos : 0 < low := by positivity
  have hlow_quarter : low ≤ 1 / 4 := by
    have h1 : (1 / (10 ^ 9 : ℝ)) ^ 24 ≤ 1 / 4 :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (by norm_num : 1 ≤ 24)).trans
        (by rw [pow_one]; norm_num)
    have h2 : Real.exp (-(96 + 34560 * M ^ 4 * Λ ^ 2 / (ρ' ^ 6 * α ^ 3))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h3 : α ^ 144 * ρ' ^ 240 / (Λ ^ 216 * M ^ 4) ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (by positivity)
      have hn : α ^ 144 * ρ' ^ 240 ≤ 1 :=
        (mul_le_of_le_one_left (pow_nonneg hρ'0.le 240) (pow_le_one₀ hα0.le hα1)).trans
          (pow_le_one₀ hρ'0.le hρ'1)
      have hd : 1 ≤ Λ ^ 216 * M ^ 4 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΛ1) (one_le_pow₀ hM1)
      exact hn.trans hd
    have h4 : ζ1 ^ 24 / (D1 ^ 12 * W ^ 16 * S_sm ^ 16 * (1 + 1) ^ 16) ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (by positivity)
      have hn : ζ1 ^ 24 ≤ 1 := pow_le_one₀ hζ1_pos.le hζ1_le1
      have hd : 1 ≤ D1 ^ 12 * W ^ 16 * S_sm ^ 16 * (1 + 1) ^ 16 := by
        calc (1 : ℝ) = 1 ^ 12 * 1 ^ 16 * 1 ^ 16 * 1 ^ 16 := by norm_num
          _ ≤ _ := by gcongr; norm_num
      exact hn.trans hd
    calc low ≤ (1 / 4) * 1 * 1 * 1 := by dsimp [low]; gcongr
      _ = 1 / 4 := by ring
  have hlow_le : low ≤ mainSetError d α β R σ ρ ζ := by
    rw [mainSetError_def]; exact le_min hsched hlow_quarter
  have ⟨hε0, _, _, _⟩ := mainSetError_bounds d hα0 hα1 hρ0 hσ1 hβ0 hR0 hζ
  have hinv_le : 1 / mainSetError d α β R σ ρ ζ ≤ 1 / low :=
    one_div_le_one_div_of_le hlow_pos hlow_le
  have hlog_inv_le : Real.log (1 / mainSetError d α β R σ ρ ζ) ≤ Real.log (1 / low) :=
    Real.log_le_log (one_div_pos.mpr hε0) hinv_le
  have hpoly_le : (Λ ^ 216 * M ^ 4 / (α ^ 144 * ρ' ^ 240)) *
      (D1 ^ 12 * W ^ 16 * S_sm ^ 16 * (1 + 1) ^ 16 / ζ1 ^ 24) ≤ U ^ 240 := by
    have h2_16 : (1 + 1 : ℝ) ^ 16 ≤ Λ ^ 16 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hΛ2] : (1 + 1 : ℝ) ≤ Λ) 16
    have hΛ240 : Λ ^ 232 ≤ Λ ^ 240 := pow_le_pow_right₀ hΛ1 (by norm_num)
    have hM240 : M ^ 4 ≤ M ^ 240 := pow_le_pow_right₀ hM1 (by norm_num)
    have hD240 : D1 ^ 12 ≤ D1 ^ 240 := pow_le_pow_right₀ hD1 (by norm_num)
    have hW240 : W ^ 16 ≤ W ^ 240 := pow_le_pow_right₀ hW1 (by norm_num)
    have hS240 : S_sm ^ 16 ≤ S_sm ^ 240 := pow_le_pow_right₀ hS1 (by norm_num)
    have hα240 : α ^ 240 ≤ α ^ 144 := pow_le_pow_of_le_one hα0.le hα1 (by norm_num)
    have hζ240 : ζ1 ^ 240 ≤ ζ1 ^ 24 := pow_le_pow_of_le_one hζ1_pos.le hζ1_le1 (by norm_num)
    have hU240 : U ^ 240 = (D1 ^ 240 * W ^ 240 * S_sm ^ 240 * Λ ^ 240 * M ^ 240) /
        (ρ' ^ 240 * α ^ 240 * ζ1 ^ 240) := by
      dsimp only [U]
      simp only [div_pow, mul_pow]
    have hfrac_alg : ∀ b c d e f g h j : ℝ,
        (b ^ 216 * c ^ 4 / (e ^ 144 * d ^ 240)) * (f ^ 12 * g ^ 16 * h ^ 16 * b ^ 16 / j ^ 24) =
          (f ^ 12 * g ^ 16 * h ^ 16 * b ^ 232 * c ^ 4) / (d ^ 240 * e ^ 144 * j ^ 24) := by
      intro b c d e f g h j
      rw [div_mul_div_comm, show (232 : ℕ) = 216 + 16 from rfl, pow_add]
      ring
    calc (Λ ^ 216 * M ^ 4 / (α ^ 144 * ρ' ^ 240)) *
          (D1 ^ 12 * W ^ 16 * S_sm ^ 16 * (1 + 1) ^ 16 / ζ1 ^ 24)
        ≤ (Λ ^ 216 * M ^ 4 / (α ^ 144 * ρ' ^ 240)) *
            (D1 ^ 12 * W ^ 16 * S_sm ^ 16 * Λ ^ 16 / ζ1 ^ 24) := by gcongr
      _ = (D1 ^ 12 * W ^ 16 * S_sm ^ 16 * Λ ^ 232 * M ^ 4) /
            (ρ' ^ 240 * α ^ 144 * ζ1 ^ 24) := hfrac_alg Λ M ρ' α D1 W S_sm ζ1
      _ ≤ (D1 ^ 240 * W ^ 240 * S_sm ^ 240 * Λ ^ 240 * M ^ 240) /
            (ρ' ^ 240 * α ^ 240 * ζ1 ^ 240) := by gcongr
      _ = U ^ 240 := hU240.symm
  have h1low_le : 1 / low ≤ (10 ^ 9 : ℝ) ^ 24 *
      Real.exp (96 + 34560 * M ^ 4 * Λ ^ 2 / (ρ' ^ 6 * α ^ 3)) * U ^ 240 := by
    have heq : 1 / low = (10 ^ 9 : ℝ) ^ 24 *
        Real.exp (96 + 34560 * M ^ 4 * Λ ^ 2 / (ρ' ^ 6 * α ^ 3)) *
        ((Λ ^ 216 * M ^ 4 / (α ^ 144 * ρ' ^ 240)) *
          (D1 ^ 12 * W ^ 16 * S_sm ^ 16 * (1 + 1) ^ 16 / ζ1 ^ 24)) := by
      dsimp [low]
      rw [Real.exp_neg]
      field_simp [hα0.ne', hρ'0.ne', (zero_lt_one.trans_le hΛ1).ne',
        (zero_lt_one.trans_le hM1).ne', hζ1_pos.ne']
    rw [heq]; gcongr
  have hlog_10 : 24 * (9 * Real.log (10 : ℝ)) ≤ 720 := by
    have h1 : (10 ^ 9 : ℝ) ≤ (2 : ℝ) ^ 30 := by norm_num
    have h2 := Real.log_le_log (by positivity) h1
    simp only [Real.log_pow] at h2
    push_cast at h2
    have h3 : 9 * Real.log (10 : ℝ) ≤ 30 := by linarith only [h2, Real.log_two_lt_d9]
    linarith only [h3]
  have hlog_rhs : Real.log (1 / low) ≤
      720 + (96 + 34560 * M ^ 4 * Λ ^ 2 / (ρ' ^ 6 * α ^ 3)) + 240 * Real.log U := by
    have h1 := Real.log_le_log (one_div_pos.mpr hlow_pos) h1low_le
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp] at h1
    simp only [Real.log_pow] at h1
    push_cast at h1
    linarith only [h1, hlog_10]
  have hX1 : 1 ≤ M ^ 4 * Λ ^ 2 / (ρ' ^ 6 * α ^ 3) := by
    refine (one_le_div (by positivity)).mpr ?_
    have hden : ρ' ^ 6 * α ^ 3 ≤ 1 :=
      (mul_le_of_le_one_left (pow_nonneg hα0.le 3) (pow_le_one₀ hρ'0.le hρ'1)).trans
        (pow_le_one₀ hα0.le hα1)
    have hnum : 1 ≤ M ^ 4 * Λ ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (one_le_pow₀ hΛ1)
    exact hden.trans hnum
  have hlogU_nn : 0 ≤ Real.log U := Real.log_nonneg hU1
  have hsum : 1 + 720 + 96 + 34560 * (M ^ 4 * Λ ^ 2 / (ρ' ^ 6 * α ^ 3)) + 240 * Real.log U ≤
      72000 * (M ^ 4 * Λ ^ 2 / (ρ' ^ 6 * α ^ 3)) * Llog := by
    have hLlog_nn : 0 ≤ Llog := zero_le_one.trans hLlog1
    have ha : (817 : ℝ) ≤ 817 * (M ^ 4 * Λ ^ 2 / (ρ' ^ 6 * α ^ 3)) * Llog := by
      have h1 : (1 : ℝ) ≤ (M ^ 4 * Λ ^ 2 / (ρ' ^ 6 * α ^ 3)) * Llog :=
        one_le_mul_of_one_le_of_one_le hX1 hLlog1
      linarith only [h1]
    have hb : 34560 * (M ^ 4 * Λ ^ 2 / (ρ' ^ 6 * α ^ 3)) ≤
        34560 * (M ^ 4 * Λ ^ 2 / (ρ' ^ 6 * α ^ 3)) * Llog :=
      le_mul_of_one_le_right (by positivity) hLlog1
    have hc : 240 * Real.log U ≤ 240 * (M ^ 4 * Λ ^ 2 / (ρ' ^ 6 * α ^ 3)) * Llog := by
      have hU_L : Real.log U ≤ Llog := by change Real.log U ≤ 1 + Real.log U; linarith only
      have hU_le : Real.log U ≤ (M ^ 4 * Λ ^ 2 / (ρ' ^ 6 * α ^ 3)) * Llog :=
        hU_L.trans (le_mul_of_one_le_left hLlog_nn hX1)
      linarith only [hU_le]
    linarith only [ha, hb, hc]
  rw [mul_assoc 34560 (M ^ 4) (Λ ^ 2), mul_div_assoc] at hlog_rhs
  exact (by linarith only [hlog_inv_le, hlog_rhs, hsum] :
    1 + Real.log (1 / mainSetError d α β R σ ρ ζ) ≤
      72000 * (M ^ 4 * Λ ^ 2 / (ρ' ^ 6 * α ^ 3)) * Llog)

/-- Clipped left endpoints for general interval families `I : Fin k → Set ℝ` under radius `R_S`
(`cor:knownSurvivalSet`). -/
def knownClippedLeft {k : ℕ} (I : Fin k → Set ℝ) (R_S : ℝ) (i : Fin k) : ℝ := by
  classical
  exact if (I i ∩ Set.Icc (-R_S) R_S).Nonempty then sInf (I i ∩ Set.Icc (-R_S) R_S) else 1

/-- Clipped right endpoints for general interval families `I : Fin k → Set ℝ` under radius `R_S`
(`cor:knownSurvivalSet`). -/
def knownClippedRight {k : ℕ} (I : Fin k → Set ℝ) (R_S : ℝ) (i : Fin k) : ℝ := by
  classical
  exact if (I i ∩ Set.Icc (-R_S) R_S).Nonempty then sSup (I i ∩ Set.Icc (-R_S) R_S) else 0

private lemma ordConnected_inter_Icc_props {k : ℕ} {I : Fin k → Set ℝ} {i : Fin k}
    (hI : Set.OrdConnected (I i)) (R_S : ℝ) :
    let J := I i ∩ Set.Icc (-R_S) R_S
    let l := knownClippedLeft I R_S i
    let r := knownClippedRight I R_S i
    Set.Icc l r ⊆ Set.Icc (-R_S) R_S ∧ symmDiff J (Set.Icc l r) ⊆ ({l, r} : Set ℝ) := by
  classical
  intro J l r
  by_cases hJ : J.Nonempty
  · have hl_eq : l = sInf J := by
      dsimp only [l]; rw [knownClippedLeft]; split_ifs with h'; · rfl
      · exact absurd hJ h'
    have hr_eq : r = sSup J := by
      dsimp only [r]; rw [knownClippedRight]; split_ifs with h'; · rfl
      · exact absurd hJ h'
    have hsub : Set.Icc l r ⊆ Set.Icc (-R_S) R_S := fun z ⟨hz1, hz2⟩ ↦ by
      have h1 : -R_S ≤ sInf J := le_csInf hJ fun y hy ↦ hy.2.1
      have h2 : sSup J ≤ R_S := csSup_le hJ fun y hy ↦ hy.2.2
      rw [hl_eq] at hz1; rw [hr_eq] at hz2
      exact ⟨h1.trans hz1, hz2.trans h2⟩
    have hbddB : BddBelow J := ⟨-R_S, fun y hy ↦ hy.2.1⟩
    have hbddA : BddAbove J := ⟨R_S, fun y hy ↦ hy.2.2⟩
    have hJ_ord : Set.OrdConnected J := hI.inter Set.ordConnected_Icc
    refine ⟨hsub, fun z hz ↦ ?_⟩
    rcases hz with ⟨hzJ, hzIcc⟩ | ⟨hzIcc, hzJ⟩
    · exfalso
      exact hzIcc ⟨hl_eq ▸ csInf_le hbddB hzJ, hr_eq ▸ le_csSup hbddA hzJ⟩
    · by_contra hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
      have hl_lt : sInf J < z := lt_of_le_of_ne (hl_eq ▸ hzIcc.1) (Ne.symm (hl_eq ▸ hne.1))
      have hr_lt : z < sSup J := lt_of_le_of_ne (hr_eq ▸ hzIcc.2) (hr_eq ▸ hne.2)
      obtain ⟨a, haJ, haz⟩ := exists_lt_of_csInf_lt hJ hl_lt
      obtain ⟨b, hbJ, hzb⟩ := exists_lt_of_lt_csSup hJ hr_lt
      exact hzJ (hJ_ord.out haJ hbJ ⟨haz.le, hzb.le⟩)
  · have hl_eq : l = 1 := by
      dsimp only [l]; rw [knownClippedLeft]; split_ifs with h'; · exact absurd h' hJ
      · rfl
    have hr_eq : r = 0 := by
      dsimp only [r]; rw [knownClippedRight]; split_ifs with h'; · exact absurd h' hJ
      · rfl
    have hJ_emp : J = ∅ := Set.not_nonempty_iff_eq_empty.mp hJ
    have hIcc_emp : Set.Icc l r = ∅ := by
      ext z; simp only [hl_eq, hr_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith
    refine ⟨fun z hz ↦ by simp [hIcc_emp] at hz, fun z hz ↦ ?_⟩
    rw [hJ_emp, hIcc_emp, symmDiff_self] at hz
    simp at hz

private lemma gaussianReal_singleton_zero (μ : ℝ) (c : ℝ) :
    (gaussianReal μ 1) ({c} : Set ℝ) = 0 := by
  rw [gaussianReal_of_var_ne_zero μ one_ne_zero, withDensity_apply _ (measurableSet_singleton c),
    Measure.restrict_eq_zero.mpr (by simp), lintegral_zero_measure]

private lemma knownSurvivalSet_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d k : ℕ} {D : Measure (Euc d)} [IsProbabilityMeasure D]
    {wStar : Euc d} {SStar : Set ℝ} (hSStar_m : MeasurableSet SStar)
    {α β R σ ρ ζ δ : ℝ} (hmass : HasSurvivalMass D wStar SStar α)
    (hsg : IsSubGaussianFeature D σ) (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ)
    (hβ : ‖∫ x, x ∂D‖ ≤ β) (hR : ‖wStar‖ ≤ R)
    (hζ : 0 < ζ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (l r : Fin k → ℝ)
    (hS_sub : (⋃ i : Fin k, Set.Icc (l i) (r i)) ⊆
      Set.Icc (-mainClipRadius α β R σ (mainSetError d α β R σ ρ ζ))
        (mainClipRadius α β R σ (mainSetError d α β R σ ρ ζ)))
    (hS_close : responseMarginalMass D wStar wStar SStar
      (symmDiff SStar (⋃ i : Fin k, Set.Icc (l i) (r i))) ≤ mainSetError d α β R σ ρ ζ)
    {xy : Fin (reductionSampleSize d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R ζ δ) → Ω →
      Euc d × ℝ}
    (hxy_m : ∀ i, Measurable (xy i))
    (hxy_indep : iIndepFun xy P)
    (hxy_law : ∀ i, HasLaw (xy i) (truncatedModelMeasure D wStar SStar) P)
    {u : Fin (psgdBoosterReps (δ / 2)) →
      Fin (psgdHorizon d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R ζ) → Ω → Set.Ioo (0 : ℝ) 1}
    (hu_m : ∀ k_run t, Measurable (u k_run t))
    (hu_indep : iIndepFun (fun (p : Fin (psgdBoosterReps (δ / 2)) ×
      Fin (psgdHorizon d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R ζ)) ω ↦ u p.1 p.2 ω) P)
    (hu_law : ∀ k_run t, HasLaw (u k_run t) unifIooMeasure P)
    (h_indep_xy_u : IndepFun (fun ω i ↦ xy i ω)
      (fun ω (p : Fin (psgdBoosterReps (δ / 2)) ×
        Fin (psgdHorizon d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R ζ)) ↦ u p.1 p.2 ω) P) :
    (reductionSampleSize d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R ζ δ : ℝ) ≤
        10 ^ 24 * Real.exp (3000 * (3 * (σ + β)) ^ 4 * (2 * (σ + β)) ^ 2 /
            (min ρ 1 ^ 6 * α ^ 3)) *
          ((2 * (σ + β)) ^ 20 * (3 * (σ + β)) ^ 4 / (min ρ 1 ^ 24 * α ^ 16)) *
          (((d : ℝ) + 1) * (1 + R) ^ 2 * (σ + β) ^ 4 / min ζ 1 ^ 2) *
          (1 + Real.log (((d : ℝ) + 1) * (1 + R) * (σ + β) * (2 * (σ + β)) *
            (3 * (σ + β)) / (min ρ 1 * α * min ζ 1))) *
          (1 + Real.log (2 / δ)) ∧
      ((olsWarmStartSampleSize d α (2 * (σ + β)) ρ σ β R (δ / 2) : ℝ) *
          ((d : ℝ) ^ 2 + (d : ℝ) + 1) + ((d : ℝ) ^ 3 + 1) +
          (psgdBoosterReps (δ / 2) : ℝ) *
            (psgdHorizon d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R ζ : ℝ) *
            ((d : ℝ) + ((k : ℝ) + 1) *
              psgdStepCap d k α (2 * (σ + β)) ρ σ R (mainSetError d α β R σ ρ ζ)
                (Real.sqrt (mainSetError d α β R σ ρ ζ))
                ((δ / 4) / ((psgdBoosterReps (δ / 2) : ℝ) *
                  (psgdHorizon d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R ζ : ℝ)))) +
          (psgdBoosterReps (δ / 2) : ℝ) ^ 2 * ((d : ℝ) + 1)) ≤
        72 * 10 ^ 39 * Real.exp (3000 * (3 * (σ + β)) ^ 4 * (2 * (σ + β)) ^ 2 /
            (min ρ 1 ^ 6 * α ^ 3)) *
          ((2 * (σ + β)) ^ 30 * (3 * (σ + β)) ^ 8 / (min ρ 1 ^ 38 * α ^ 28)) *
          (((d : ℝ) + 1) ^ 3 * ((k : ℝ) + 1) ^ 3 * (1 + R) ^ 4 * (σ + β) ^ 6 /
            min ζ 1 ^ 2) *
          (1 + Real.log (((d : ℝ) + 1) * (1 + R) * (σ + β) * (2 * (σ + β)) *
            (3 * (σ + β)) / (min ρ 1 * α * min ζ 1))) ^ 3 *
          (1 + Real.log (2 / δ)) ^ 2 ∧
      1 - δ ≤ P.real {ω |
        ‖algReduction l r α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R
            (mainSetError d α β R σ ρ ζ) ζ δ (fun i ↦ xy i ω)
            (fun k_run t ↦ u k_run t ω) - wStar‖ ≤ ζ ∧
        algReductionWork l r α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R
            (mainSetError d α β R σ ρ ζ) ζ δ (fun i ↦ xy i ω)
            (fun k_run t ↦ u k_run t ω) ≤
          (olsWarmStartSampleSize d α (2 * (σ + β)) ρ σ β R (δ / 2) : ℝ) *
            ((d : ℝ) ^ 2 + (d : ℝ) + 1) + ((d : ℝ) ^ 3 + 1) +
            (psgdBoosterReps (δ / 2) : ℝ) *
              (psgdHorizon d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R ζ : ℝ) *
              ((d : ℝ) + ((k : ℝ) + 1) *
                psgdStepCap d k α (2 * (σ + β)) ρ σ R (mainSetError d α β R σ ρ ζ)
                  (Real.sqrt (mainSetError d α β R σ ρ ζ))
                  ((δ / 4) / ((psgdBoosterReps (δ / 2) : ℝ) *
                    (psgdHorizon d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R ζ : ℝ)))) +
            (psgdBoosterReps (δ / 2) : ℝ) ^ 2 * ((d : ℝ) + 1)} := by
  set Λ := 2 * (σ + β)
  set M := 3 * (σ + β)
  set ε := mainSetError d α β R σ ρ ζ
  set ρ' := min ρ 1
  set D1 := (d : ℝ) + 1
  set S_sm := σ + β
  set W := 1 + R
  set ζ1 := min ζ 1
  set Lδ := 1 + Real.log (2 / δ)
  set Llog := 1 + Real.log (D1 * W * S_sm * Λ * M / (ρ' * α * ζ1))
  set expTerm := Real.exp (3000 * M ^ 4 * Λ ^ 2 / (ρ' ^ 6 * α ^ 3))
  set N := reductionSampleSize d α Λ M ρ σ β R ζ δ
  set K := psgdBoosterReps (δ / 2)
  set T := psgdHorizon d α Λ M ρ σ β R ζ
  set η := (δ / 4) / ((K : ℝ) * (T : ℝ))
  set stepCap := psgdStepCap d k α Λ ρ σ R ε (Real.sqrt ε) η
  set workCap := (olsWarmStartSampleSize d α Λ ρ σ β R (δ / 2) : ℝ) *
      ((d : ℝ) ^ 2 + (d : ℝ) + 1) + ((d : ℝ) ^ 3 + 1) +
      (K : ℝ) * (T : ℝ) * ((d : ℝ) + ((k : ℝ) + 1) * stepCap) + (K : ℝ) ^ 2 * ((d : ℝ) + 1)
  have hα0 := hmass.1; have hα1 := hmass.2.1; have hρ0 := hcons.1; have hσ1 := hsg.1
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have ⟨hε0, hε_q, _, hε_red⟩ := mainSetError_bounds d hα0 hα1 hρ0 hσ1 hβ0 hR0 hζ
  have hε_le1 : ε ≤ 1 := by linarith only [hε_q]
  obtain ⟨hρ'0, _, hS1, hD1, hW1, _, hΛ1, hM1, hζ1_pos, _, _, hLlog1⟩ :=
    knownSetParams_bounds d hα0 hα1 hρ0 hσ1 hβ0 hR0 hζ
  set R_S : ℝ := mainClipRadius α β R σ ε
  have hR_S0 : 0 ≤ R_S := by
    have h1α : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα0).mpr hα1)
    have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε_le1)
    dsimp [R_S]; rw [mainClipRadius_def]; positivity
  have hΛ_eq : max Λ 1 = Λ := max_eq_left hΛ1
  have hM_eq : max M 1 = M := max_eq_left hM1
  have hR_S_bd : R_S ≤ 8 * 1 * Real.sqrt (1 + Real.log (1 / α)) * (1 + R) *
      (β + σ + max Λ 1 / α) * Real.sqrt (Real.log (1 / ε)) := by
    rw [hΛ_eq, mul_one]; dsimp [R_S]; rw [mainClipRadius_def]
  have hsched := reduction_parameter_estimation_schedule d k (α := α) (Λ := Λ) (M := M)
    (ρ := ρ) (σ := σ) (μ_bd := β) (W_bd := R) (C_R := 1) (ε := ε) (ζ := ζ) (δ := δ)
    hα0 hα1 hρ0 hσ1 hβ0 hR0 zero_le_one hζ hδ0 (by linarith only [hδ1]) hε0 hε_le1
  dsimp only at hsched
  rw [hΛ_eq, hM_eq] at hsched
  have hlogε_le := one_add_log_inv_mainSetError_le d hα0 hα1 hρ0 hσ1 hβ0 hR0 hζ hδ0 hδ1
  have hLlog_nn : 0 ≤ Llog := zero_le_one.trans hLlog1
  have hLδ_nn : 0 ≤ Lδ := by
    have h2δ0 : 0 ≤ Real.log (2 / δ) :=
      Real.log_nonneg ((one_le_div hδ0).mpr (by linarith only [hδ1]))
    dsimp [Lδ]; linarith only [h2δ0]
  have hwork_le : workCap ≤ 72 * 10 ^ 39 * expTerm * (Λ ^ 30 * M ^ 8 / (ρ' ^ 38 * α ^ 28)) *
      (D1 ^ 3 * ((k : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog ^ 3 * Lδ ^ 2 := by
    have hexp_nn : 0 ≤ expTerm := (Real.exp_pos _).le
    have hΛ_nn : 0 ≤ Λ := zero_le_one.trans hΛ1
    have hM_nn : 0 ≤ M := zero_le_one.trans hM1
    have hD1_nn : 0 ≤ D1 := zero_le_one.trans hD1
    have hW_nn : 0 ≤ W := zero_le_one.trans hW1
    have hS_nn : 0 ≤ S_sm := zero_le_one.trans hS1
    have hpre_nn : 0 ≤ 10 ^ 36 * expTerm * (Λ ^ 28 * M ^ 4 / (ρ' ^ 32 * α ^ 25)) *
        (D1 ^ 3 * ((k : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog ^ 2 * Lδ ^ 2 := by
      positivity
    have hwork_alg : ∀ a b c d e f g h : ℝ,
        10 ^ 36 * a * (b ^ 28 * c ^ 4 / (d ^ 32 * e ^ 25)) * f * g ^ 2 * h ^ 2 *
          (72000 * (c ^ 4 * b ^ 2 / (d ^ 6 * e ^ 3)) * g) =
        72 * 10 ^ 39 * a * (b ^ 30 * c ^ 8 / (d ^ 38 * e ^ 28)) * f * g ^ 3 * h ^ 2 := by
      intro a b c d e f g h; ring
    calc workCap ≤ 10 ^ 36 * expTerm * (Λ ^ 28 * M ^ 4 / (ρ' ^ 32 * α ^ 25)) *
            (D1 ^ 3 * ((k : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog ^ 2 * Lδ ^ 2 *
            (1 + Real.log (1 / ε)) := hsched.2.2
      _ ≤ 10 ^ 36 * expTerm * (Λ ^ 28 * M ^ 4 / (ρ' ^ 32 * α ^ 25)) *
            (D1 ^ 3 * ((k : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog ^ 2 * Lδ ^ 2 *
            (72000 * (M ^ 4 * Λ ^ 2 / (ρ' ^ 6 * α ^ 3)) * Llog) :=
          mul_le_mul_of_nonneg_left hlogε_le hpre_nn
      _ = 72 * 10 ^ 39 * expTerm * (Λ ^ 30 * M ^ 8 / (ρ' ^ 38 * α ^ 28)) *
            (D1 ^ 3 * ((k : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog ^ 3 * Lδ ^ 2 :=
          hwork_alg expTerm Λ M ρ' α _ Llog Lδ
  have hprob := reduction_parameter_estimation hSStar_m hmass (hsg.hasFeatureMomentBounds hβ)
    hcons hsg hβ hR hζ hδ0 (by linarith only [hδ1]) hε0 hε_red hS_close hR_S0 hS_sub hR_S_bd
    hxy_m hxy_indep hxy_law hu_m hu_indep hu_law h_indep_xy_u
  exact ⟨hsched.1, hwork_le, hprob⟩

/-- **Known Survival Set Specialization (`cor:knownSurvivalSet`, `main.tex` L932--951, and
`rem:improving`, `main.tex` L3324--3328)** for explicitly given closed-interval endpoints
`(l₀, r₀)`: when $S^\star = \bigcup_{i=1}^k [l_{0,i}, r_{0,i}]$ is known, clipping the endpoints to
$[-R_S, R_S]$ and running Phase II `algReduction` bypasses Phase I set learning and succeeds with
probability at least $1 - \delta$ using sample complexity
$\exp(\mathrm{poly}(\sigma, \beta, 1/\rho, 1/\alpha)) \cdot
\widetilde{O}((1 + R)^2 (d + 1) \zeta^{-2} \log(2/\delta))$ and explicit `workCap` runtime
bound. -/
theorem knownSurvivalSet_parameter_estimation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d k : ℕ} {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {l₀ r₀ : Fin k → ℝ}
    {SStar : Set ℝ} (hS_eq : SStar = ⋃ i : Fin k, Set.Icc (l₀ i) (r₀ i))
    {α β R σ ρ ζ δ : ℝ}
    (hmass : HasSurvivalMass D wStar SStar α) (hsg : IsSubGaussianFeature D σ)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ)
    (hβ : ‖∫ x, x ∂D‖ ≤ β) (hR : ‖wStar‖ ≤ R)
    (hζ : 0 < ζ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {xy : Fin (reductionSampleSize d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R ζ δ) → Ω →
      EuclideanSpace ℝ (Fin d) × ℝ}
    (hxy_m : ∀ i, Measurable (xy i))
    (hxy_indep : iIndepFun xy P)
    (hxy_law : ∀ i, HasLaw (xy i) (truncatedModelMeasure D wStar SStar) P)
    {u : Fin (psgdBoosterReps (δ / 2)) →
      Fin (psgdHorizon d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R ζ) → Ω → Set.Ioo (0 : ℝ) 1}
    (hu_m : ∀ k_run t, Measurable (u k_run t))
    (hu_indep : iIndepFun (fun (p : Fin (psgdBoosterReps (δ / 2)) ×
      Fin (psgdHorizon d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R ζ)) ω ↦ u p.1 p.2 ω) P)
    (hu_law : ∀ k_run t, HasLaw (u k_run t) unifIooMeasure P)
    (h_indep_xy_u : IndepFun (fun ω i ↦ xy i ω)
      (fun ω (p : Fin (psgdBoosterReps (δ / 2)) ×
        Fin (psgdHorizon d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R ζ)) ↦ u p.1 p.2 ω) P) :
    let Λ := 2 * (σ + β)
    let M := 3 * (σ + β)
    let ε := mainSetError d α β R σ ρ ζ
    let R_S := mainClipRadius α β R σ ε
    let l : Fin k → ℝ := fun i ↦ max (l₀ i) (-R_S)
    let r : Fin k → ℝ := fun i ↦ min (r₀ i) R_S
    let ρ' := min ρ 1
    let D1 := (d : ℝ) + 1
    let S_sm := σ + β
    let W := 1 + R
    let ζ1 := min ζ 1
    let Lδ := 1 + Real.log (2 / δ)
    let Llog := 1 + Real.log (D1 * W * S_sm * Λ * M / (ρ' * α * ζ1))
    let expTerm := Real.exp (3000 * M ^ 4 * Λ ^ 2 / (ρ' ^ 6 * α ^ 3))
    let N := reductionSampleSize d α Λ M ρ σ β R ζ δ
    let K := psgdBoosterReps (δ / 2)
    let T := psgdHorizon d α Λ M ρ σ β R ζ
    let η := (δ / 4) / ((K : ℝ) * (T : ℝ))
    let stepCap := psgdStepCap d k α Λ ρ σ R ε (Real.sqrt ε) η
    let workCap := (olsWarmStartSampleSize d α Λ ρ σ β R (δ / 2) : ℝ) *
        ((d : ℝ) ^ 2 + (d : ℝ) + 1) + ((d : ℝ) ^ 3 + 1) +
        (K : ℝ) * (T : ℝ) * ((d : ℝ) + ((k : ℝ) + 1) * stepCap) + (K : ℝ) ^ 2 * ((d : ℝ) + 1)
    (N : ℝ) ≤ 10 ^ 24 * expTerm * (Λ ^ 20 * M ^ 4 / (ρ' ^ 24 * α ^ 16)) *
        (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * Llog * Lδ ∧
      workCap ≤ 72 * 10 ^ 39 * expTerm * (Λ ^ 30 * M ^ 8 / (ρ' ^ 38 * α ^ 28)) *
        (D1 ^ 3 * ((k : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog ^ 3 * Lδ ^ 2 ∧
      1 - δ ≤ P.real {ω |
        ‖algReduction l r α Λ M ρ σ β R ε ζ δ (fun i ↦ xy i ω) (fun k_run t ↦ u k_run t ω) -
          wStar‖ ≤ ζ ∧
        algReductionWork l r α Λ M ρ σ β R ε ζ δ (fun i ↦ xy i ω) (fun k_run t ↦ u k_run t ω) ≤
          workCap} := by
  intro Λ M ε R_S l r
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have ⟨hε0, _, hε_half, _⟩ :=
    mainSetError_bounds d hmass.1 hmass.2.1 hcons.1 hsg.1 hβ0 hR0 hζ
  have hSStar_m : MeasurableSet SStar := by
    rw [hS_eq]; exact MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
  have hS_clip_eq : (⋃ i : Fin k, Set.Icc (l i) (r i)) = SStar ∩ Set.Icc (-R_S) R_S := by
    rw [hS_eq, Set.iUnion_inter]
    exact Set.iUnion_congr fun i ↦ Set.Icc_inter_Icc.symm
  have hS_sub : (⋃ i : Fin k, Set.Icc (l i) (r i)) ⊆ Set.Icc (-R_S) R_S := fun _ hz ↦
    (hS_clip_eq ▸ hz).2
  have hS_clip_m : MeasurableSet (⋃ i : Fin k, Set.Icc (l i) (r i)) :=
    MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
  have hzero : ∀ x : Euc d,
      survivalProb x wStar (symmDiff (SStar ∩ Set.Icc (-R_S) R_S)
        (⋃ i : Fin k, Set.Icc (l i) (r i))) = 0 := fun x ↦ by
    rw [hS_clip_eq, symmDiff_self, Set.bot_eq_empty, survivalProb_def, measureReal_empty]
  have hS_close : responseMarginalMass D wStar wStar SStar
      (symmDiff SStar (⋃ i : Fin k, Set.Icc (l i) (r i))) ≤ ε :=
    clipped_known_responseMarginalMass_le hSStar_m hS_clip_m hmass hsg hβ hR hε0 hε_half rfl
      hzero
  exact knownSurvivalSet_core hSStar_m hmass hsg hcons hβ hR hζ hδ0 hδ1 l r hS_sub hS_close
    hxy_m hxy_indep hxy_law hu_m hu_indep hu_law h_indep_xy_u

/-- **General Known Survival Set Specialization (`cor:knownSurvivalSet`, `main.tex` L932--951)**
for arbitrary interval families `I : Fin k → Set ℝ` (allowing open, half-open, or unbounded
intervals): extracting clipped closed endpoints via `knownClippedLeft I R_S` and
`knownClippedRight I R_S` disagrees with `SStar ∩ [-R_S, R_S]` on at most $2k$ endpoint singletons
(measure zero under every Gaussian conditional), yielding the same
$\exp(\mathrm{poly}(\sigma, \beta, 1/\rho, 1/\alpha)) \cdot
\widetilde{O}((1 + R)^2 (d + 1) \zeta^{-2} \log(2/\delta))$ sample complexity and work bound. -/
theorem knownSurvivalSet_general_parameter_estimation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d k : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} (I : Fin k → Set ℝ) (hI_ord : ∀ i, Set.OrdConnected (I i))
    {SStar : Set ℝ} (hS_eq : SStar = ⋃ i : Fin k, I i)
    {α β R σ ρ ζ δ : ℝ}
    (hmass : HasSurvivalMass D wStar SStar α) (hsg : IsSubGaussianFeature D σ)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ)
    (hβ : ‖∫ x, x ∂D‖ ≤ β) (hR : ‖wStar‖ ≤ R)
    (hζ : 0 < ζ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {xy : Fin (reductionSampleSize d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R ζ δ) → Ω →
      EuclideanSpace ℝ (Fin d) × ℝ}
    (hxy_m : ∀ i, Measurable (xy i))
    (hxy_indep : iIndepFun xy P)
    (hxy_law : ∀ i, HasLaw (xy i) (truncatedModelMeasure D wStar SStar) P)
    {u : Fin (psgdBoosterReps (δ / 2)) →
      Fin (psgdHorizon d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R ζ) → Ω → Set.Ioo (0 : ℝ) 1}
    (hu_m : ∀ k_run t, Measurable (u k_run t))
    (hu_indep : iIndepFun (fun (p : Fin (psgdBoosterReps (δ / 2)) ×
      Fin (psgdHorizon d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R ζ)) ω ↦ u p.1 p.2 ω) P)
    (hu_law : ∀ k_run t, HasLaw (u k_run t) unifIooMeasure P)
    (h_indep_xy_u : IndepFun (fun ω i ↦ xy i ω)
      (fun ω (p : Fin (psgdBoosterReps (δ / 2)) ×
        Fin (psgdHorizon d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R ζ)) ↦ u p.1 p.2 ω) P) :
    let Λ := 2 * (σ + β)
    let M := 3 * (σ + β)
    let ε := mainSetError d α β R σ ρ ζ
    let R_S := mainClipRadius α β R σ ε
    let l := knownClippedLeft I R_S
    let r := knownClippedRight I R_S
    let ρ' := min ρ 1
    let D1 := (d : ℝ) + 1
    let S_sm := σ + β
    let W := 1 + R
    let ζ1 := min ζ 1
    let Lδ := 1 + Real.log (2 / δ)
    let Llog := 1 + Real.log (D1 * W * S_sm * Λ * M / (ρ' * α * ζ1))
    let expTerm := Real.exp (3000 * M ^ 4 * Λ ^ 2 / (ρ' ^ 6 * α ^ 3))
    let N := reductionSampleSize d α Λ M ρ σ β R ζ δ
    let K := psgdBoosterReps (δ / 2)
    let T := psgdHorizon d α Λ M ρ σ β R ζ
    let η := (δ / 4) / ((K : ℝ) * (T : ℝ))
    let stepCap := psgdStepCap d k α Λ ρ σ R ε (Real.sqrt ε) η
    let workCap := (olsWarmStartSampleSize d α Λ ρ σ β R (δ / 2) : ℝ) *
        ((d : ℝ) ^ 2 + (d : ℝ) + 1) + ((d : ℝ) ^ 3 + 1) +
        (K : ℝ) * (T : ℝ) * ((d : ℝ) + ((k : ℝ) + 1) * stepCap) + (K : ℝ) ^ 2 * ((d : ℝ) + 1)
    (N : ℝ) ≤ 10 ^ 24 * expTerm * (Λ ^ 20 * M ^ 4 / (ρ' ^ 24 * α ^ 16)) *
        (D1 * W ^ 2 * S_sm ^ 4 / ζ1 ^ 2) * Llog * Lδ ∧
      workCap ≤ 72 * 10 ^ 39 * expTerm * (Λ ^ 30 * M ^ 8 / (ρ' ^ 38 * α ^ 28)) *
        (D1 ^ 3 * ((k : ℝ) + 1) ^ 3 * W ^ 4 * S_sm ^ 6 / ζ1 ^ 2) * Llog ^ 3 * Lδ ^ 2 ∧
      1 - δ ≤ P.real {ω |
        ‖algReduction l r α Λ M ρ σ β R ε ζ δ (fun i ↦ xy i ω) (fun k_run t ↦ u k_run t ω) -
          wStar‖ ≤ ζ ∧
        algReductionWork l r α Λ M ρ σ β R ε ζ δ (fun i ↦ xy i ω) (fun k_run t ↦ u k_run t ω) ≤
          workCap} := by
  intro Λ M ε R_S l r
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have ⟨hε0, _, hε_half, _⟩ :=
    mainSetError_bounds d hmass.1 hmass.2.1 hcons.1 hsg.1 hβ0 hR0 hζ
  have hSStar_int : IsUnionOfIntervals k SStar := ⟨I, hI_ord, hS_eq⟩
  have hSStar_m : MeasurableSet SStar := hSStar_int.measurableSet
  have hS_sub : (⋃ i : Fin k, Set.Icc (l i) (r i)) ⊆ Set.Icc (-R_S) R_S :=
    Set.iUnion_subset fun i ↦ (ordConnected_inter_Icc_props (hI_ord i) R_S).1
  have hS_clip_m : MeasurableSet (⋃ i : Fin k, Set.Icc (l i) (r i)) :=
    MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
  have hdiff_sub : symmDiff (SStar ∩ Set.Icc (-R_S) R_S) (⋃ i : Fin k, Set.Icc (l i) (r i)) ⊆
      ⋃ i : Fin k, ({l i, r i} : Set ℝ) := fun z hz ↦ by
    rw [hS_eq, Set.iUnion_inter] at hz
    rcases hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz1
      refine Set.mem_iUnion.mpr ⟨i, (ordConnected_inter_Icc_props (hI_ord i) R_S).2 ?_⟩
      exact Or.inl ⟨hi, fun h ↦ hz2 (Set.mem_iUnion.mpr ⟨i, h⟩)⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz1
      refine Set.mem_iUnion.mpr ⟨i, (ordConnected_inter_Icc_props (hI_ord i) R_S).2 ?_⟩
      exact Or.inr ⟨hi, fun h ↦ hz2 (Set.mem_iUnion.mpr ⟨i, h⟩)⟩
  have hzero : ∀ x : Euc d,
      survivalProb x wStar (symmDiff (SStar ∩ Set.Icc (-R_S) R_S)
        (⋃ i : Fin k, Set.Icc (l i) (r i))) = 0 := fun x ↦ by
    refine le_antisymm ?_ (survivalProb_nonneg x wStar _)
    have hle := measureReal_mono (μ := gaussianReal ⟪wStar, x⟫_ℝ 1) hdiff_sub (measure_ne_top _ _)
    have hnull : (gaussianReal ⟪wStar, x⟫_ℝ 1) (⋃ i : Fin k, ({l i, r i} : Set ℝ)) = 0 := by
      refine measure_iUnion_null fun i ↦ ?_
      rw [Set.insert_eq]
      exact measure_union_null (gaussianReal_singleton_zero _ _) (gaussianReal_singleton_zero _ _)
    have hnull_r : (gaussianReal ⟪wStar, x⟫_ℝ 1).real (⋃ i : Fin k, ({l i, r i} : Set ℝ)) = 0 := by
      simp [Measure.real, hnull]
    rw [survivalProb_def]
    linarith only [hle, hnull_r]
  have hS_close : responseMarginalMass D wStar wStar SStar
      (symmDiff SStar (⋃ i : Fin k, Set.Icc (l i) (r i))) ≤ ε :=
    clipped_known_responseMarginalMass_le hSStar_m hS_clip_m hmass hsg hβ hR hε0 hε_half rfl
      hzero
  exact knownSurvivalSet_core hSStar_m hmass hsg hcons hβ hR hζ hδ0 hδ1 l r hS_sub hS_close
    hxy_m hxy_indep hxy_law hu_m hu_indep hu_law h_indep_xy_u

end KnownSurvivalSet

end Papers.arxiv_2602_12534

end
