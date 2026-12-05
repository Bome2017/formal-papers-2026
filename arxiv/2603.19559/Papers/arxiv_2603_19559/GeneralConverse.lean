module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Ang, Sungyoon Kim, Mert Pilanci,
   "Optimal Scalar Quantization for Matrix Multiplication: Closed-Form Density and Phase
   Transition", arXiv:2603.19559 (v1), https://arxiv.org/abs/2603.19559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19559.ConverseBoxBounds

import Papers.arxiv_2603_19559.ScalarHighRate

/-!
# General Matrix Multiplication Quantization Converse

This module formalizes the general unrestricted and monotone $K$-level converse lower bounds for
matrix multiplication mean squared error (`thm_main_general_converse_unrestricted` and
`thm_main_general_converse_monotone`) from `arXiv:2603.19559v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2603.19559».thm_main_general_converse_unrestricted`: unrestricted high-rate
  converse for arbitrary $K_X$- and $K_Y$-level quantizers under everywhere positive continuous
  joint density.
- `Papers.«arxiv-2603.19559».thm_main_general_converse_monotone`: high-rate converse for monotone
  $K_X$- and $K_Y$-level quantizers under nonnegative continuous joint density with strictly
  positive weighted marginals.

## Source correspondence

- Section 2.2 (`\label{thm:main_general}`) and Appendix B.5 (`\label{app:scalar_converse}`):
  general two-dimensional converse bounds extending the scalar compact-set converse to arbitrary
  and monotone matrix-multiplication scalar quantizers.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_19559

open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ### Unrestricted and Monotone General Matrix-Multiplication Converses -/

private theorem cube_le_cube_of_le {a b : ℝ} (hab : a ≤ b) : a ^ 3 ≤ b ^ 3 := by
  have h : 0 ≤ (b - a) * ((2 * a + b) ^ 2 + 3 * b ^ 2) :=
    mul_nonneg (sub_nonneg.2 hab) (by positivity)
  linarith

private theorem mul_div_add_one_le {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) :
    a * (B / (a + 1)) ≤ B := by
  calc
    a * (B / (a + 1)) = (a / (a + 1)) * B := by ring
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).2 (by linarith)) hB
    _ = B := one_mul B

private theorem exists_truncation_scale_for_converse {fXY : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry fXY)) (hf_nonneg : ∀ x y : ℝ, 0 ≤ fXY x y)
    (h_aeX : ∀ᵐ x ∂volume, Integrable (fun y : ℝ ↦ y ^ 2 * fXY x y) ∧
      marginalX fXY x * condSecondMomentX fXY x = ∫ y : ℝ, y ^ 2 * fXY x y)
    (h_aeY : ∀ᵐ y ∂volume, Integrable (fun x : ℝ ↦ x ^ 2 * fXY x y) ∧
      marginalY fXY y * condSecondMomentY fXY y = ∫ x : ℝ, x ^ 2 * fXY x y)
    (hInt_crX : Integrable
      (fun x : ℝ ↦ (marginalX fXY x * condSecondMomentX fXY x) ^ ((1 : ℝ) / 3)))
    (hInt_crY : Integrable
      (fun y : ℝ ↦ (marginalY fXY y * condSecondMomentY fXY y) ^ ((1 : ℝ) / 3)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M δ η F_max ω_X ω_Y r₀ : ℝ,
      1 ≤ M ∧ 0 < δ ∧ 0 ≤ η ∧ 0 ≤ F_max ∧ 0 ≤ ω_X ∧ 0 ≤ ω_Y ∧ 0 < r₀ ∧
      (∀ x ∈ Set.Icc (-M) M, ∀ y ∈ Set.Icc (-M) M, fXY x y ≤ F_max) ∧
      (∀ x₁ ∈ Set.Icc (-M) M, ∀ y₁ ∈ Set.Icc (-M) M,
        ∀ x₂ ∈ Set.Icc (-M) M, ∀ y₂ ∈ Set.Icc (-M) M,
        |x₁ - x₂| ≤ δ → |y₁ - y₂| ≤ δ → |fXY x₁ y₁ - fXY x₂ y₂| ≤ η) ∧
      (∀ x₁ ∈ Set.Icc (-M) M, ∀ x₂ ∈ Set.Icc (-M) M, |x₁ - x₂| ≤ δ →
        |(∫ y in Set.Icc (-M) M, y ^ 2 * fXY x₁ y) ^ ((1 : ℝ) / 3) -
          (∫ y in Set.Icc (-M) M, y ^ 2 * fXY x₂ y) ^ ((1 : ℝ) / 3)| ≤ ω_X) ∧
      (∀ y₁ ∈ Set.Icc (-M) M, ∀ y₂ ∈ Set.Icc (-M) M, |y₁ - y₂| ≤ δ →
        |(∫ x in Set.Icc (-M) M, x ^ 2 * fXY x y₁) ^ ((1 : ℝ) / 3) -
          (∫ x in Set.Icc (-M) M, x ^ 2 * fXY x y₂) ^ ((1 : ℝ) / 3)| ≤ ω_Y) ∧
      (∀ r_X r_Y : ℝ, 0 ≤ r_X → r_X ≤ r₀ → 0 ≤ r_Y → r_Y ≤ r₀ →
        let I_XM := ∫ x in Set.Icc (-M) M, (∫ y in Set.Icc (-M) M, y ^ 2 * fXY x y) ^ ((1 : ℝ) / 3)
        let I_YM := ∫ y in Set.Icc (-M) M, (∫ x in Set.Icc (-M) M, x ^ 2 * fXY x y) ^ ((1 : ℝ) / 3)
        let γX := F_max * M ^ 2 * r_Y + 2 * M * (2 * η * M ^ 2 + 2 * M * F_max * δ)
        let γY := F_max * M ^ 2 * r_X + 2 * M * (2 * η * M ^ 2 + 2 * M * F_max * δ)
        let I_remX := max (I_XM - (2 * F_max * M ^ 3) ^ ((1 : ℝ) / 3) * r_X -
          2 * M * (ω_X + γX ^ ((1 : ℝ) / 3))) 0
        let I_remY := max (I_YM - (2 * F_max * M ^ 3) ^ ((1 : ℝ) / 3) * r_Y -
          2 * M * (ω_Y + γY ^ ((1 : ℝ) / 3))) 0
        integralConstX fXY ^ 3 / 12 - ε ≤ I_remX ^ 3 / 12 ∧
        integralConstY fXY ^ 3 / 12 - ε ≤ I_remY ^ 3 / 12) := by
  have hcX : Continuous fun t : ℝ ↦ (integralConstX fXY - t) ^ 3 / 12 := by fun_prop
  have hcY : Continuous fun t : ℝ ↦ (integralConstY fXY - t) ^ 3 / 12 := by fun_prop
  obtain ⟨γ₁, hγ₁, h_cX⟩ := Metric.continuous_iff.1 hcX 0 ε hε
  obtain ⟨γ₂, hγ₂, h_cY⟩ := Metric.continuous_iff.1 hcY 0 ε hε
  let γ : ℝ := min γ₁ γ₂ / 2
  have hγ_pos : 0 < γ := by positivity
  have h_epsX : integralConstX fXY ^ 3 / 12 - ε ≤ (integralConstX fXY - γ) ^ 3 / 12 := by
    have h := h_cX γ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hγ_pos]; dsimp [γ]; linarith [min_le_left γ₁ γ₂])
    rw [Real.dist_eq, sub_zero] at h; linarith [(abs_lt.1 h).1]
  have h_epsY : integralConstY fXY ^ 3 / 12 - ε ≤ (integralConstY fXY - γ) ^ 3 / 12 := by
    have h := h_cY γ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hγ_pos]; dsimp [γ]; linarith [min_le_right γ₁ γ₂])
    rw [Real.dist_eq, sub_zero] at h; linarith [(abs_lt.1 h).1]
  obtain ⟨M_X, hMX⟩ := Metric.tendsto_atTop.1
    (tendsto_truncated_cubeRoot_of_ae hf_cont hf_nonneg h_aeX hInt_crX) (γ / 2) (half_pos hγ_pos)
  obtain ⟨M_Y, hMY⟩ := Metric.tendsto_atTop.1
    (tendsto_truncated_cubeRootY_of_ae hf_cont hf_nonneg h_aeY hInt_crY) (γ / 2) (half_pos hγ_pos)
  let M : ℝ := max 1 (max M_X M_Y)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  have hI_XM : integralConstX fXY - γ / 2 ≤
      ∫ x in Set.Icc (-M) M, (∫ y in Set.Icc (-M) M, y ^ 2 * fXY x y) ^ ((1 : ℝ) / 3) := by
    have h := hMX M ((le_max_left M_X M_Y).trans (le_max_right 1 _))
    rw [Real.dist_eq] at h; linarith [(abs_lt.1 h).1]
  have hI_YM : integralConstY fXY - γ / 2 ≤
      ∫ y in Set.Icc (-M) M, (∫ x in Set.Icc (-M) M, x ^ 2 * fXY x y) ^ ((1 : ℝ) / 3) := by
    have h := hMY M ((le_max_right M_X M_Y).trans (le_max_right 1 _))
    rw [Real.dist_eq] at h; linarith [(abs_lt.1 h).1]
  have h_box_ne : (Set.Icc (-M) M ×ˢ Set.Icc (-M) M).Nonempty :=
    ⟨(0, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  obtain ⟨p_max, _, hp_max⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn h_box_ne hf_cont.continuousOn
  let F_max : ℝ := max (fXY p_max.1 p_max.2) 0
  have hF_nn : 0 ≤ F_max := le_max_right _ _
  have hF_bd : ∀ x ∈ Set.Icc (-M) M, ∀ y ∈ Set.Icc (-M) M, fXY x y ≤ F_max := fun x hx y hy ↦
    (hp_max (a := (x, y)) ⟨hx, hy⟩).trans (le_max_left _ _)
  let γ_half : ℝ := γ / 2
  let t₀ : ℝ := γ_half / (6 * M)
  have ht₀_pos : 0 < t₀ := by positivity
  let B : ℝ := t₀ ^ 3 / 3
  have hB_pos : 0 < B := by positivity
  let η : ℝ := B / (4 * M ^ 3 + 1)
  have hη_pos : 0 < η := by positivity
  let ω_X : ℝ := t₀ / 2
  let ω_Y : ℝ := t₀ / 2
  have hω_pos : 0 < ω_X := by positivity
  let r₀ : ℝ := min (B / (F_max * M ^ 2 + 1))
    (γ_half / (2 * ((2 * F_max * M ^ 3) ^ ((1 : ℝ) / 3) + 1)))
  have hr₀_pos : 0 < r₀ := lt_min (by positivity)
    (div_pos (by positivity) (by
      have := Real.rpow_nonneg (by positivity : 0 ≤ 2 * F_max * M ^ 3) ((1 : ℝ) / 3); positivity))
  have huc_f := (isCompact_Icc (a := -M) (b := M)).prod
    (isCompact_Icc (a := -M) (b := M)) |>.uniformContinuousOn_of_continuous hf_cont.continuousOn
  obtain ⟨δ₁, hδ₁, h_f_uc⟩ := Metric.uniformContinuousOn_iff.1 huc_f η hη_pos
  have hφX : Continuous (Function.uncurry fun x y : ℝ ↦ y ^ 2 * fXY x y) :=
    (continuous_snd.pow 2).mul hf_cont
  have hφY : Continuous (Function.uncurry fun y x : ℝ ↦ x ^ 2 * fXY x y) := by
    have hsw : Continuous (Function.uncurry fun y x : ℝ ↦ fXY x y) := hf_cont.comp continuous_swap
    exact (continuous_snd.pow 2).mul hsw
  have hc_hX : Continuous fun x : ℝ ↦ (∫ y in Set.Icc (-M) M, y ^ 2 * fXY x y) ^ ((1 : ℝ) / 3) :=
    (continuous_setIntegral_Icc_param hφX M).rpow_const fun _ ↦ Or.inr (by norm_num)
  have hc_hY : Continuous fun y : ℝ ↦ (∫ x in Set.Icc (-M) M, x ^ 2 * fXY x y) ^ ((1 : ℝ) / 3) :=
    (continuous_setIntegral_Icc_param hφY M).rpow_const fun _ ↦ Or.inr (by norm_num)
  obtain ⟨δ₂, hδ₂, h_hX_uc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -M) (b := M)).uniformContinuousOn_of_continuous hc_hX.continuousOn)
    ω_X hω_pos
  obtain ⟨δ₃, hδ₃, h_hY_uc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -M) (b := M)).uniformContinuousOn_of_continuous hc_hY.continuousOn)
    ω_Y hω_pos
  let δ : ℝ := min (min δ₁ (min δ₂ δ₃) / 2) (B / (4 * M ^ 2 * F_max + 1))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨M, δ, η, F_max, ω_X, ω_Y, r₀, hM1, hδ_pos, hη_pos.le, hF_nn, hω_pos.le, hω_pos.le,
    hr₀_pos, hF_bd, ?_, ?_, ?_, ?_⟩
  · intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hx hy
    have h_le1 : δ < δ₁ := (min_le_left _ _).trans_lt (by
      have := min_le_left δ₁ (min δ₂ δ₃); linarith)
    have hdist : dist (x₁, y₁) (x₂, y₂) < δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (hx.trans_lt h_le1) (hy.trans_lt h_le1)
    exact (h_f_uc (x₁, y₁) ⟨hx₁, hy₁⟩ (x₂, y₂) ⟨hx₂, hy₂⟩ hdist).le
  · intro x₁ hx₁ x₂ hx₂ hx
    have h_le2 : δ < δ₂ := (min_le_left _ _).trans_lt (by
      have := min_le_right δ₁ (min δ₂ δ₃); have := min_le_left δ₂ δ₃; linarith)
    have hdist : dist x₁ x₂ < δ₂ := by rw [Real.dist_eq]; exact hx.trans_lt h_le2
    exact (h_hX_uc x₁ hx₁ x₂ hx₂ hdist).le
  · intro y₁ hy₁ y₂ hy₂ hy
    have h_le3 : δ < δ₃ := (min_le_left _ _).trans_lt (by
      have := min_le_right δ₁ (min δ₂ δ₃); have := min_le_right δ₂ δ₃; linarith)
    have hdist : dist y₁ y₂ < δ₃ := by rw [Real.dist_eq]; exact hy.trans_lt h_le3
    exact (h_hY_uc y₁ hy₁ y₂ hy₂ hdist).le
  · intro r_X r_Y hrX_nn hrX_le hrY_nn hrY_le I_XM I_YM γX γY I_remX I_remY
    have h_side : ∀ {I I_M r_a r_b I_rem γ_a : ℝ}, I - γ_half ≤ I_M → 0 ≤ r_a → r_a ≤ r₀ →
        0 ≤ r_b → r_b ≤ r₀ →
        γ_a = F_max * M ^ 2 * r_b + 2 * M * (2 * η * M ^ 2 + 2 * M * F_max * δ) →
        I_rem = max (I_M - (2 * F_max * M ^ 3) ^ ((1 : ℝ) / 3) * r_a -
          2 * M * (t₀ / 2 + γ_a ^ ((1 : ℝ) / 3))) 0 →
        (I - γ) ^ 3 / 12 ≤ I_rem ^ 3 / 12 := by
      intro I I_M r_a r_b I_rem γ_a hIM hra_nn hra_le hrb_nn hrb_le hγa hIrem
      have h1 : F_max * M ^ 2 * r_b ≤ B := by
        calc
          F_max * M ^ 2 * r_b ≤ F_max * M ^ 2 * (B / (F_max * M ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left (hrb_le.trans (min_le_left _ _)) (by positivity)
          _ ≤ B := mul_div_add_one_le (by positivity) hB_pos.le
      have h2 : 2 * M * (2 * η * M ^ 2) ≤ B := by
        rw [show 2 * M * (2 * η * M ^ 2) = (4 * M ^ 3) * (B / (4 * M ^ 3 + 1)) by dsimp [η]; ring]
        exact mul_div_add_one_le (by positivity) hB_pos.le
      have h3 : 2 * M * (2 * M * F_max * δ) ≤ B := by
        calc
          2 * M * (2 * M * F_max * δ) = (4 * M ^ 2 * F_max) * δ := by ring
          _ ≤ (4 * M ^ 2 * F_max) * (B / (4 * M ^ 2 * F_max + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ ≤ B := mul_div_add_one_le (by positivity) hB_pos.le
      have hγa_le : γ_a ≤ t₀ ^ 3 := by
        have htB : 3 * B = t₀ ^ 3 := by dsimp [B]; ring
        linarith [show γ_a = F_max * M ^ 2 * r_b + 2 * M * (2 * η * M ^ 2) +
          2 * M * (2 * M * F_max * δ) by rw [hγa]; ring]
      have hγa_cr : γ_a ^ ((1 : ℝ) / 3) ≤ t₀ := by
        have hγa_nn : 0 ≤ γ_a := by rw [hγa]; positivity
        calc
          γ_a ^ ((1 : ℝ) / 3) ≤ (t₀ ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow hγa_nn hγa_le (by norm_num)
          _ = t₀ := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht₀_pos.le]; norm_num
      have h_term2 : 2 * M * (t₀ / 2 + γ_a ^ ((1 : ℝ) / 3)) ≤ γ_half / 2 := by
        have hM_t0 : 3 * M * t₀ = γ_half / 2 := by
          dsimp [t₀]; field_simp [hM_pos.ne']; ring
        nlinarith
      have h_term1 : (2 * F_max * M ^ 3) ^ ((1 : ℝ) / 3) * r_a ≤ γ_half / 2 := by
        let K : ℝ := (2 * F_max * M ^ 3) ^ ((1 : ℝ) / 3)
        have hK_nn : 0 ≤ K := Real.rpow_nonneg (by positivity) _
        calc
          K * r_a ≤ K * (γ_half / (2 * (K + 1))) :=
            mul_le_mul_of_nonneg_left (hra_le.trans (min_le_right _ _)) hK_nn
          _ = K * ((γ_half / 2) / (K + 1)) := by dsimp [γ_half]; field_simp
          _ ≤ γ_half / 2 := mul_div_add_one_le hK_nn (by positivity)
      have h_le : I - γ ≤ I_rem := by
        rw [hIrem]
        dsimp [γ_half] at hIM h_term1 h_term2
        exact le_max_of_le_left (by linarith)
      exact div_le_div_of_nonneg_right (cube_le_cube_of_le h_le) (by norm_num)
    exact ⟨(h_epsX.trans (h_side hI_XM hrX_nn hrX_le hrY_nn hrY_le rfl rfl)),
      (h_epsY.trans (h_side hI_YM hrY_nn hrY_le hrX_nn hrX_le rfl rfl))⟩

private theorem eventually_converse_of_box_dichotomy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m k n : ℕ}
    (A : Ω → Matrix (Fin m) (Fin k) ℝ) (B : Ω → Matrix (Fin k) (Fin n) ℝ)
    (X Y : Fin k → Ω → ℝ) (X₀ Y₀ : Ω → ℝ) (fXY : ℝ → ℝ → ℝ)
    (hModel : IsPairIIDModel μ A B X Y X₀ Y₀)
    (hLaw : HasLaw (fun ω ↦ (X₀ ω, Y₀ ω))
      (volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fXY p.1 p.2))) μ)
    (hf_cont : Continuous (Function.uncurry fXY)) (hf_nonneg : ∀ x y : ℝ, 0 ≤ fXY x y)
    {ε : ℝ} (M_box : ℝ) {C_cut : ℝ} (hε : 0 < ε) (hC : 0 < C_cut) (P_Q : (ℝ → ℝ) → Prop)
    (h_dich : ∀ {K_X K_Y : ℕ} {Q_X Q_Y : ℝ → ℝ}, 1 ≤ K_X → 1 ≤ K_Y →
      IsKLevelQuantizer K_X Q_X → IsKLevelQuantizer K_Y Q_Y → P_Q Q_X → P_Q Q_Y →
      C_cut ≤ ∫ p in Set.Icc (-M_box) M_box ×ˢ Set.Icc (-M_box) M_box,
          fXY p.1 p.2 * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2 ∨
      (integralConstX fXY ^ 3 / (12 * (K_X : ℝ) ^ 2) +
          integralConstY fXY ^ 3 / (12 * (K_Y : ℝ) ^ 2)) -
        ε * (1 / (K_X : ℝ) ^ 2 + 1 / (K_Y : ℝ) ^ 2) ≤
        ∫ p in Set.Icc (-M_box) M_box ×ˢ Set.Icc (-M_box) M_box,
          fXY p.1 p.2 * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2) :
    ∀ᶠ K : ℕ × ℕ in atTop ×ˢ atTop, ∀ Q_X Q_Y : ℝ → ℝ,
      IsKLevelQuantizer K.1 Q_X → IsKLevelQuantizer K.2 Q_Y → P_Q Q_X → P_Q Q_Y →
      (m : ℝ) * (n : ℝ) * (k : ℝ) *
        ((integralConstX fXY ^ 3 / (12 * (K.1 : ℝ) ^ 2) +
            integralConstY fXY ^ 3 / (12 * (K.2 : ℝ) ^ 2)) -
          ε * (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) ≤
        matMulMSE μ Q_X Q_Y A B := by
  let AX : ℝ := max (integralConstX fXY ^ 3 / 12) 0 + 1
  let AY : ℝ := max (integralConstY fXY ^ 3 / 12) 0 + 1
  obtain ⟨n_X, hnX⟩ := exists_nat_one_div_lt (div_pos hC (by positivity : 0 < 2 * AX))
  obtain ⟨n_Y, hnY⟩ := exists_nat_one_div_lt (div_pos hC (by positivity : 0 < 2 * AY))
  refine ((eventually_ge_atTop (n_X + 1)).prod_mk (eventually_ge_atTop (n_Y + 1))).mono ?_
  rintro ⟨K_X, K_Y⟩ ⟨hKX, hKY⟩ Q_X Q_Y hQX hQY hPQX hPQY
  have h1X : 1 ≤ K_X := by omega
  have h1Y : 1 ≤ K_Y := by omega
  have h_box_le : (integralConstX fXY ^ 3 / (12 * (K_X : ℝ) ^ 2) +
        integralConstY fXY ^ 3 / (12 * (K_Y : ℝ) ^ 2)) -
      ε * (1 / (K_X : ℝ) ^ 2 + 1 / (K_Y : ℝ) ^ 2) ≤
      ∫ p in Set.Icc (-M_box) M_box ×ˢ Set.Icc (-M_box) M_box,
        fXY p.1 p.2 * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2 := by
    rcases h_dich h1X h1Y hQX hQY hPQX hPQY with h_cut | h_ok
    · have h_term : ∀ {I A : ℝ} {K n₀ : ℕ}, A = max (I ^ 3 / 12) 0 + 1 →
          (1 : ℝ) / ((n₀ : ℝ) + 1) < C_cut / (2 * A) → n₀ + 1 ≤ K →
          I ^ 3 / (12 * (K : ℝ) ^ 2) ≤ C_cut / 2 := by
        intro I A K n₀ hA hn hK
        have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
        have hKN : ((n₀ : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast hK
        have hinv : 1 / (K : ℝ) ^ 2 ≤ 1 / ((n₀ : ℝ) + 1) := by
          rw [one_div, one_div, inv_le_inv₀ (by positivity) (by positivity)]
          exact hKN.trans (by nlinarith)
        have hA_pos : 0 < A := by rw [hA]; positivity
        have hI_le : I ^ 3 / 12 ≤ A := by rw [hA]; linarith [le_max_left (I ^ 3 / 12) 0]
        calc
          I ^ 3 / (12 * (K : ℝ) ^ 2) = (I ^ 3 / 12) * (1 / (K : ℝ) ^ 2) := by ring
          _ ≤ A * (1 / (K : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hI_le (by positivity)
          _ ≤ A * (1 / ((n₀ : ℝ) + 1)) := mul_le_mul_of_nonneg_left hinv hA_pos.le
          _ ≤ A * (C_cut / (2 * A)) := mul_le_mul_of_nonneg_left hn.le hA_pos.le
          _ = C_cut / 2 := by field_simp [hA_pos.ne']
      have hX_le := h_term (I := integralConstX fXY) rfl hnX hKX
      have hY_le := h_term (I := integralConstY fXY) rfl hnY hKY
      have h_eps_nn : 0 ≤ ε * (1 / (K_X : ℝ) ^ 2 + 1 / (K_Y : ℝ) ^ 2) := by positivity
      linarith
    · exact h_ok
  exact (mul_le_mul_of_nonneg_left h_box_le (by positivity)).trans
    (matMulMSE_ge_of_setIntegral_Icc μ A B X Y X₀ Y₀ fXY hModel hLaw hf_cont hf_nonneg
      hQX hQY M_box)

private theorem trimmed_cells_rem_le {fXY : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry fXY)) (hf_nonneg : ∀ x y : ℝ, 0 ≤ fXY x y)
    {M δ f_min : ℝ} (hM : 0 < M) (hδ : 0 < δ) (hf_min_pos : 0 < f_min)
    (hf_min : ∀ x ∈ Set.Icc (-M) M, ∀ y ∈ Set.Icc (-M) M, f_min ≤ fXY x y)
    {K_X K_Y : ℕ} {Q_X Q_Y : ℝ → ℝ}
    (hQX : IsKLevelQuantizer K_X Q_X) (hQY : IsKLevelQuantizer K_Y Q_Y)
    {S_X : Finset ℝ} (hSX_range : Set.range Q_X ⊆ ↑S_X) :
    let E : ℝ → Set ℝ := fun a ↦ Set.Icc (-M) M ∩ Q_X ⁻¹' {a}
    let A : ℝ → Set ℝ := fun a ↦ E a ∩ Set.Icc (setMean (E a) - δ / 2) (setMean (E a) + δ / 2)
    f_min * ((2 * M) ^ 3 / 12) * (δ / 2) ^ 2 *
        volume.real (Set.Icc (-M) M \ ⋃ a ∈ S_X, A a) ≤
      ∫ p in Set.Icc (-M) M ×ˢ Set.Icc (-M) M,
        fXY p.1 p.2 * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2 := by
  intro E A
  obtain ⟨hQX_m, _, _, _⟩ := isKLevelQuantizer_iff.mp hQX
  obtain ⟨hQY_m, S_Y, _, hSY⟩ := isKLevelQuantizer_iff.mp hQY
  let C_Y := S_Y.sup' ⟨Q_Y 0, hSY ⟨0, rfl⟩⟩ fun s ↦ |s|
  have hQY_bd : ∃ C : ℝ, ∀ y ∈ Set.Icc (-M) M, |Q_Y y| ≤ C :=
    ⟨C_Y, fun y _ ↦ Finset.le_sup' (fun s ↦ |s|) (hSY ⟨y, rfl⟩)⟩
  have hE_meas : ∀ a : ℝ, MeasurableSet (E a) := fun a ↦
    measurableSet_Icc.inter (hQX_m (measurableSet_singleton a))
  have hE_sub : ∀ a : ℝ, E a ⊆ Set.Icc (-M) M := fun _ ↦ Set.inter_subset_left
  have hA_meas : ∀ a : ℝ, MeasurableSet (A a) := fun a ↦ (hE_meas a).inter measurableSet_Icc
  have h_disj_E : Set.Pairwise (S_X : Set ℝ) (Function.onFun Disjoint E) := by
    intro a₁ _ a₂ _ hne; change Disjoint (E a₁) (E a₂)
    rw [Set.disjoint_left]; intro x h1 h2; exact hne (h1.2.symm.trans h2.2)
  have h_disj_diff : Set.Pairwise (S_X : Set ℝ) (Function.onFun Disjoint fun a ↦ E a \ A a) :=
    fun a₁ h1 a₂ h2 hne ↦ (h_disj_E h1 h2 hne).mono sdiff_subset sdiff_subset
  have h_eq_rem : Set.Icc (-M) M \ ⋃ a ∈ S_X, A a = ⋃ a ∈ S_X, (E a \ A a) := by
    ext x; simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and]
    constructor
    · rintro ⟨hxM, hnot⟩
      refine ⟨Q_X x, hSX_range ⟨x, rfl⟩, ⟨hxM, rfl⟩, hnot (Q_X x) (hSX_range ⟨x, rfl⟩)⟩
    · rintro ⟨a, _, ⟨hxM, hqx⟩, hnot⟩
      refine ⟨hxM, fun a' _ hxA ↦ ?_⟩
      rcases eq_or_ne a a' with rfl | hne
      · exact hnot hxA
      · exact hne (hqx.symm.trans hxA.1.2)
  have h_vol_sum := (biUnion_volume_real_le hM.le (fun a _ ↦ (hE_meas a).diff (hA_meas a))
    (fun a _ ↦ sdiff_subset.trans (hE_sub a)) h_disj_diff).1
  have hI_fin : volume (Set.Icc (-M) M) ≠ ⊤ :=
    (isCompact_Icc (a := -M) (b := M)).measure_lt_top.ne
  obtain ⟨p, hp_mem, hp⟩ := (isCompact_Icc (a := -M) (b := M)).prod
    (isCompact_Icc (a := -M) (b := M)) |>.exists_isMaxOn
    ⟨(0, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩ hf_cont.continuousOn
  have h_box_int := integrableOn_fXY_quant_box hf_cont hf_nonneg hM
    ((hf_min_pos.le).trans (hf_min p.1 hp_mem.1 p.2 hp_mem.2))
    (fun x hx y hy ↦ hp (show (x, y) ∈ Set.Icc (-M) M ×ˢ Set.Icc (-M) M from ⟨hx, hy⟩)) hQX hQY
  have h_cell : ∀ a ∈ S_X, f_min * ((2 * M) ^ 3 / 12) * (δ / 2) ^ 2 * volume.real (E a \ A a) ≤
      ∫ p in E a ×ˢ Set.Icc (-M) M, fXY p.1 p.2 * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2 := by
    intro a _
    let d := E a \ A a
    have hd_meas : MeasurableSet d := (hE_meas a).diff (hA_meas a)
    have hd_fin : volume d ≠ ⊤ :=
      ne_top_of_le_ne_top hI_fin (measure_mono (sdiff_subset.trans (hE_sub a)))
    have hE_int : IntegrableOn (fun x : ℝ ↦ (x - setMean (E a)) ^ 2) (E a) :=
      ((continuous_id.sub continuous_const).pow 2).continuousOn.integrableOn_Icc.mono_set (hE_sub a)
    have h_d_le : (δ / 2) ^ 2 * volume.real d ≤ ∫ x in E a, (x - setMean (E a)) ^ 2 := by
      have h1 := setIntegral_mono_on (integrableOn_const hd_fin (C := (δ / 2) ^ 2))
        (hE_int.mono_set sdiff_subset) hd_meas fun x hx ↦ by
          have h_abs : δ / 2 < |x - setMean (E a)| := by
            by_contra! hle; rw [abs_le] at hle
            exact hx.2 ⟨hx.1, ⟨by linarith, by linarith⟩⟩
          rw [← sq_abs (x - setMean (E a))]; exact pow_le_pow_left₀ (by positivity) h_abs.le 2
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      exact h1.trans (setIntegral_mono_set hE_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ hx ↦ sdiff_subset hx))
    have h_y2_lb : (2 * M) ^ 3 / 12 ≤ ∫ y in Set.Icc (-M) M, y ^ 2 := by
      simpa [show M - (-M) = 2 * M by ring] using
        div_twelve_cube_le_integral_Icc_sub_sq (by linarith : -M ≤ M) 0
    have h_prod_unw : ((2 * M) ^ 3 / 12) * ((δ / 2) ^ 2 * volume.real d) ≤
        ∫ p in E a ×ˢ Set.Icc (-M) M, (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2 := by
      have h_mul := mul_le_mul h_y2_lb h_d_le (by positivity) (by positivity)
      have h_fub := setIntegral_prod_fubini_lb (hE_meas a) (hE_sub a) hQY_m hQY_bd a
      have h_congr : (∫ p in E a ×ˢ Set.Icc (-M) M, (p.1 * p.2 - a * Q_Y p.2) ^ 2) =
          ∫ p in E a ×ˢ Set.Icc (-M) M, (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2 :=
        setIntegral_congr_fun ((hE_meas a).prod measurableSet_Icc) fun p hp ↦ by
          rw [hp.1.2]
      exact h_mul.trans (h_fub.trans_eq h_congr)
    have h_prod_int_unw : IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2)
        (E a ×ˢ Set.Icc (-M) M) := by
      have hb := integrableOn_fXY_quant_box (fXY_b := fun _ _ ↦ (1 : ℝ))
        continuous_const (fun _ _ ↦ zero_le_one) hM zero_le_one (fun _ _ _ _ ↦ le_rfl) hQX hQY
      simpa only [one_mul] using hb.mono_set (Set.prod_mono (hE_sub a) Subset.rfl)
    have h_const_int : IntegrableOn (fun p : ℝ × ℝ ↦ f_min * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2)
        (E a ×ˢ Set.Icc (-M) M) := h_prod_int_unw.const_mul f_min
    have h_mono_f : f_min * ∫ p in E a ×ˢ Set.Icc (-M) M, (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2 ≤
        ∫ p in E a ×ˢ Set.Icc (-M) M, fXY p.1 p.2 * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2 := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on h_const_int
        (h_box_int.mono_set (Set.prod_mono (hE_sub a) Subset.rfl))
        ((hE_meas a).prod measurableSet_Icc) fun p hp ↦
        mul_le_mul_of_nonneg_right (hf_min p.1 (hE_sub a hp.1) p.2 hp.2) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h_prod_unw hf_min_pos.le]
  have h_sum := Finset.sum_le_sum h_cell
  rw [← Finset.mul_sum, h_vol_sum, ← h_eq_rem] at h_sum
  have h_disj_prod :
      Set.Pairwise (S_X : Set ℝ) (Function.onFun Disjoint fun a ↦ E a ×ˢ Set.Icc (-M) M) := by
    intro a₁ h1 a₂ h2 hne; change Disjoint (E a₁ ×ˢ Set.Icc (-M) M) (E a₂ ×ˢ Set.Icc (-M) M)
    rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨hx1, _⟩ ⟨hx2, _⟩
    exact (h_disj_E h1 h2 hne).le_bot ⟨hx1, hx2⟩
  rw [← integral_biUnion_finset S_X (fun a _ ↦ (hE_meas a).prod measurableSet_Icc) h_disj_prod
    (fun a _ ↦ h_box_int.mono_set (Set.prod_mono (hE_sub a) Subset.rfl))] at h_sum
  exact h_sum.trans (setIntegral_mono_set h_box_int
    (Eventually.of_forall fun p ↦ mul_nonneg (hf_nonneg p.1 p.2) (sq_nonneg _))
    (Eventually.of_forall fun _ hp ↦
      Set.iUnion₂_subset (fun a _ ↦ Set.prod_mono (hE_sub a) Subset.rfl) hp))

/-- General unrestricted high-rate converse for Theorem 1 (`\label{thm:main_general}`) under
everywhere strictly positive continuous joint density `fXY`: for any `ε > 0`, eventually as
`(K_X, K_Y) → (∞, ∞)`, every pair of `K_X`- and `K_Y`-level measurable scalar quantizers
`Q_X, Q_Y` satisfies
`m * n * k * ((I_X^3 / (12 K_X^2) + I_Y^3 / (12 K_Y^2)) - ε (K_X^{-2} + K_Y^{-2})) ≤ matMulMSE`. -/
theorem thm_main_general_converse_unrestricted {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m k n : ℕ}
    (A : Ω → Matrix (Fin m) (Fin k) ℝ) (B : Ω → Matrix (Fin k) (Fin n) ℝ)
    (X Y : Fin k → Ω → ℝ) (X₀ Y₀ : Ω → ℝ) (fXY : ℝ → ℝ → ℝ)
    (hModel : IsPairIIDModel μ A B X Y X₀ Y₀)
    (hLaw : HasLaw (fun ω ↦ (X₀ ω, Y₀ ω))
      (volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fXY p.1 p.2))) μ)
    (hf_cont : Continuous (Function.uncurry fXY)) (hf_pos : ∀ x y : ℝ, 0 < fXY x y)
    (hInt_crX : Integrable
      (fun x : ℝ ↦ (marginalX fXY x * condSecondMomentX fXY x) ^ ((1 : ℝ) / 3)))
    (hInt_crY : Integrable
      (fun y : ℝ ↦ (marginalY fXY y * condSecondMomentY fXY y) ^ ((1 : ℝ) / 3)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ × ℕ in atTop ×ˢ atTop, ∀ Q_X Q_Y : ℝ → ℝ,
      IsKLevelQuantizer K.1 Q_X → IsKLevelQuantizer K.2 Q_Y →
      (m : ℝ) * (n : ℝ) * (k : ℝ) *
        ((integralConstX fXY ^ 3 / (12 * (K.1 : ℝ) ^ 2) +
            integralConstY fXY ^ 3 / (12 * (K.2 : ℝ) ^ 2)) -
          ε * (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) ≤
        matMulMSE μ Q_X Q_Y A B := by
  have hf_nn : ∀ x y : ℝ, 0 ≤ fXY x y := fun x y ↦ (hf_pos x y).le
  obtain ⟨h_aeX, h_aeY⟩ := ae_integrable_and_condSecondMoment_of_hasLaw μ X₀ Y₀ fXY
    hLaw hf_cont hf_pos hModel.hasFiniteFourPlusEpsMoments
  obtain ⟨M, δ, η, F_max, ω_X, ω_Y, r₀, hM1, hδ, hη, hF_nn, hωX, hωY, hr₀,
    hF_bd, h_uc_f, h_uc_hX, h_uc_hY, h_rem⟩ :=
    exists_truncation_scale_for_converse hf_cont hf_nn h_aeX h_aeY hInt_crX hInt_crY hε
  have hM : 0 < M := by linarith
  obtain ⟨p_min, _, hp_min⟩ := (isCompact_Icc (a := -M) (b := M)).prod
    (isCompact_Icc (a := -M) (b := M)) |>.exists_isMinOn
    ⟨(0, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩ hf_cont.continuousOn
  let f_min : ℝ := fXY p_min.1 p_min.2
  have hf_min_pos : 0 < f_min := hf_pos p_min.1 p_min.2
  have hf_min : ∀ x ∈ Set.Icc (-M) M, ∀ y ∈ Set.Icc (-M) M, f_min ≤ fXY x y := fun x hx y hy ↦
    hp_min (a := (x, y)) ⟨hx, hy⟩
  let C_cut : ℝ := f_min * ((2 * M) ^ 3 / 12) * (δ / 2) ^ 2 * r₀
  have hC_pos : 0 < C_cut := by positivity
  have h_res := eventually_converse_of_box_dichotomy μ A B X Y X₀ Y₀ fXY hModel hLaw hf_cont hf_nn
    M hε hC_pos (fun _ ↦ True) ?_
  · exact h_res.mono fun K hK Q_X Q_Y hQX hQY ↦ hK Q_X Q_Y hQX hQY trivial trivial
  · intro K_X K_Y Q_X Q_Y h1X h1Y hQX hQY _ _
    rcases le_total C_cut (∫ p in Set.Icc (-M) M ×ˢ Set.Icc (-M) M,
        fXY p.1 p.2 * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2) with h_ge | h_le
    · exact Or.inl h_ge
    · right
      obtain ⟨hQX_m, S_X, hSX_card, hSX_range⟩ := isKLevelQuantizer_iff.mp hQX
      obtain ⟨hQY_m, S_Y, hSY_card, hSY_range⟩ := isKLevelQuantizer_iff.mp hQY
      let E : ℝ → Set ℝ := fun a ↦ Set.Icc (-M) M ∩ Q_X ⁻¹' {a}
      let F : ℝ → Set ℝ := fun b ↦ Set.Icc (-M) M ∩ Q_Y ⁻¹' {b}
      let A_cell : ℝ → Set ℝ :=
        fun a ↦ E a ∩ Set.Icc (setMean (E a) - δ / 2) (setMean (E a) + δ / 2)
      let B_cell : ℝ → Set ℝ :=
        fun b ↦ F b ∩ Set.Icc (setMean (F b) - δ / 2) (setMean (F b) + δ / 2)
      have h_remX_prod :=
        trimmed_cells_rem_le hf_cont hf_nn hM hδ hf_min_pos hf_min hQX hQY hSX_range
      have h_swap_cont : Continuous (Function.uncurry fun y x : ℝ ↦ fXY x y) :=
        hf_cont.comp continuous_swap
      have h_remY_prod := trimmed_cells_rem_le h_swap_cont (fun y x ↦ hf_nn x y) hM hδ hf_min_pos
        (fun y hy x hx ↦ hf_min x hx y hy) hQY hQX hSY_range
      have h_box_swap : (∫ q in Set.Icc (-M) M ×ˢ Set.Icc (-M) M,
            fXY q.2 q.1 * (q.1 * q.2 - Q_Y q.1 * Q_X q.2) ^ 2) =
          ∫ p in Set.Icc (-M) M ×ˢ Set.Icc (-M) M,
            fXY p.1 p.2 * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2 := by
        rw [Measure.volume_eq_prod ℝ ℝ, ← MeasureTheory.setIntegral_prod_swap]
        refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ ?_
        simp only [Prod.fst_swap, Prod.snd_swap]
        ring
      rw [h_box_swap] at h_remY_prod
      have h_den_pos : 0 < f_min * ((2 * M) ^ 3 / 12) * (δ / 2) ^ 2 := by positivity
      have hrX_le : volume.real (Set.Icc (-M) M \ ⋃ a ∈ S_X, A_cell a) ≤ r₀ := by
        have h1 : f_min * ((2 * M) ^ 3 / 12) * (δ / 2) ^ 2 *
            volume.real (Set.Icc (-M) M \ ⋃ a ∈ S_X, A_cell a) ≤
            f_min * ((2 * M) ^ 3 / 12) * (δ / 2) ^ 2 * r₀ := h_remX_prod.trans h_le
        exact le_of_mul_le_mul_left h1 h_den_pos
      have hrY_le : volume.real (Set.Icc (-M) M \ ⋃ b ∈ S_Y, B_cell b) ≤ r₀ := by
        have h1 : f_min * ((2 * M) ^ 3 / 12) * (δ / 2) ^ 2 *
            volume.real (Set.Icc (-M) M \ ⋃ b ∈ S_Y, B_cell b) ≤
            f_min * ((2 * M) ^ 3 / 12) * (δ / 2) ^ 2 * r₀ := h_remY_prod.trans h_le
        exact le_of_mul_le_mul_left h1 h_den_pos
      have hA_diam : ∀ a ∈ S_X, ∀ x₁ ∈ A_cell a, ∀ x₂ ∈ A_cell a, |x₁ - x₂| ≤ δ :=
        fun a _ x₁ h1 x₂ h2 ↦ abs_le.2 ⟨by linarith [h1.2.1, h2.2.2], by linarith [h1.2.2, h2.2.1]⟩
      have hB_diam : ∀ b ∈ S_Y, ∀ y₁ ∈ B_cell b, ∀ y₂ ∈ B_cell b, |y₁ - y₂| ≤ δ :=
        fun b _ y₁ h1 y₂ h2 ↦ abs_le.2 ⟨by linarith [h1.2.1, h2.2.2], by linarith [h1.2.2, h2.2.1]⟩
      have h_box := compact_box_two_sided_lb hf_cont hf_nn hM hδ.le hη hF_nn hωX hωY
        hF_bd h_uc_f h_uc_hX h_uc_hY hQX hQY hSX_card hSY_card hSX_range hSY_range
        (fun a _ ↦
          (measurableSet_Icc.inter (hQX_m (measurableSet_singleton a))).inter measurableSet_Icc)
        (fun b _ ↦
          (measurableSet_Icc.inter (hQY_m (measurableSet_singleton b))).inter measurableSet_Icc)
        (fun _ _ ↦ Set.inter_subset_left.trans Set.inter_subset_left)
        (fun _ _ ↦ Set.inter_subset_left.trans Set.inter_subset_left)
        (fun a _ x hx ↦ hx.1.2) (fun b _ y hy ↦ hy.1.2)
        (fun a₁ _ a₂ _ hne ↦ by
          change Disjoint (A_cell a₁) (A_cell a₂)
          rw [Set.disjoint_left]; intro x h1 h2; exact hne (h1.1.2.symm.trans h2.1.2))
        (fun b₁ _ b₂ _ hne ↦ by
          change Disjoint (B_cell b₁) (B_cell b₂)
          rw [Set.disjoint_left]; intro y h1 h2; exact hne (h1.1.2.symm.trans h2.1.2))
        hA_diam hB_diam hrX_le hrY_le
      obtain ⟨h_remX_lb, h_remY_lb⟩ := h_rem r₀ r₀ hr₀.le le_rfl hr₀.le le_rfl
      have hKX_pos : (0 : ℝ) < (K_X : ℝ) := Nat.cast_pos.2 h1X
      have hKY_pos : (0 : ℝ) < (K_Y : ℝ) := Nat.cast_pos.2 h1Y
      have h_div_sq : ∀ {u K : ℝ}, u ^ 3 / (12 * K ^ 2) = (u ^ 3 / 12) / K ^ 2 := fun {_ _} ↦ by
        ring
      have hX_term : integralConstX fXY ^ 3 / (12 * (K_X : ℝ) ^ 2) - ε * (1 / (K_X : ℝ) ^ 2) ≤
          (max ((∫ x in Set.Icc (-M) M,
            (∫ y in Set.Icc (-M) M, y ^ 2 * fXY x y) ^ ((1 : ℝ) / 3)) -
            (2 * F_max * M ^ 3) ^ ((1 : ℝ) / 3) * r₀ -
            2 * M * (ω_X + (F_max * M ^ 2 * r₀ + 2 * M * (2 * η * M ^ 2 + 2 * M * F_max * δ)) ^
              ((1 : ℝ) / 3))) 0) ^ 3 / (12 * (K_X : ℝ) ^ 2) := by
        rw [show integralConstX fXY ^ 3 / (12 * (K_X : ℝ) ^ 2) - ε * (1 / (K_X : ℝ) ^ 2) =
            (integralConstX fXY ^ 3 / 12 - ε) / (K_X : ℝ) ^ 2 by ring, h_div_sq]
        exact div_le_div_of_nonneg_right h_remX_lb (by positivity)
      have hY_term : integralConstY fXY ^ 3 / (12 * (K_Y : ℝ) ^ 2) - ε * (1 / (K_Y : ℝ) ^ 2) ≤
          (max ((∫ y in Set.Icc (-M) M,
            (∫ x in Set.Icc (-M) M, x ^ 2 * fXY x y) ^ ((1 : ℝ) / 3)) -
            (2 * F_max * M ^ 3) ^ ((1 : ℝ) / 3) * r₀ -
            2 * M * (ω_Y + (F_max * M ^ 2 * r₀ + 2 * M * (2 * η * M ^ 2 + 2 * M * F_max * δ)) ^
              ((1 : ℝ) / 3))) 0) ^ 3 / (12 * (K_Y : ℝ) ^ 2) := by
        rw [show integralConstY fXY ^ 3 / (12 * (K_Y : ℝ) ^ 2) - ε * (1 / (K_Y : ℝ) ^ 2) =
            (integralConstY fXY ^ 3 / 12 - ε) / (K_Y : ℝ) ^ 2 by ring, h_div_sq]
        exact div_le_div_of_nonneg_right h_remY_lb (by positivity)
      linarith

private theorem exists_radius_weighted_pos_on_Icc {fXY : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry fXY)) (hf_nonneg : ∀ x y : ℝ, 0 ≤ fXY x y)
    (h_intX : ∀ x : ℝ, Integrable (fun y : ℝ ↦ y ^ 2 * fXY x y))
    (h_posX : ∀ x : ℝ, 0 < ∫ y : ℝ, y ^ 2 * fXY x y) {M₁ : ℝ} (hM₁ : 0 < M₁) :
    ∃ M₂ c_X : ℝ, M₁ ≤ M₂ ∧ 0 < c_X ∧
      ∀ x ∈ Set.Icc (-M₁) M₁, c_X ≤ ∫ y in Set.Icc (-M₂) M₂, y ^ 2 * fXY x y := by
  let U : ℕ → Set ℝ := fun n ↦ {x : ℝ | 0 < ∫ y in Set.Icc (-(n : ℝ)) (n : ℝ), y ^ 2 * fXY x y}
  have hφ : Continuous (Function.uncurry fun x y : ℝ ↦ y ^ 2 * fXY x y) :=
    (continuous_snd.pow 2).mul hf_cont
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦
    isOpen_lt continuous_const (continuous_setIntegral_Icc_param hφ (n : ℝ))
  have h_cov : Set.Icc (-M₁) M₁ ⊆ ⋃ n : ℕ, U n := by
    intro x _
    obtain ⟨R, hR⟩ := eventually_atTop.1
      ((tendsto_setIntegral_Icc_of_integrable (h_intX x)).eventually (lt_mem_nhds (h_posX x)))
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact Set.mem_iUnion.2 ⟨n, hR (n : ℝ) hn⟩
  obtain ⟨t, ht⟩ := (isCompact_Icc (a := -M₁) (b := M₁)).elim_finite_subcover U hU_open h_cov
  let M₂ : ℝ := max M₁ (t.sup id : ℕ)
  have hM₂_ge : M₁ ≤ M₂ := le_max_left _ _
  have h_pos_on : ∀ x ∈ Set.Icc (-M₁) M₁, 0 < ∫ y in Set.Icc (-M₂) M₂, y ^ 2 * fXY x y := by
    intro x hx
    obtain ⟨n, hnt, hnx⟩ := Set.mem_iUnion₂.1 (ht hx)
    have hn_le : (n : ℝ) ≤ M₂ :=
      (Nat.cast_le.2 (Finset.le_sup (f := id) hnt)).trans (le_max_right _ _)
    have h_mono : ∫ y in Set.Icc (-(n : ℝ)) (n : ℝ), y ^ 2 * fXY x y ≤
        ∫ y in Set.Icc (-M₂) M₂, y ^ 2 * fXY x y := by
      have h_int_x : IntegrableOn (fun y : ℝ ↦ y ^ 2 * fXY x y) (Set.Icc (-M₂) M₂) :=
        ((continuous_id.pow 2).mul
          (hf_cont.comp (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_Icc
      exact setIntegral_mono_set h_int_x
        (Eventually.of_forall fun y ↦ mul_nonneg (sq_nonneg _) (hf_nonneg x y))
        (Eventually.of_forall fun _ hy ↦ Set.Icc_subset_Icc (by linarith) hn_le hy)
    exact lt_of_lt_of_le hnx h_mono
  obtain ⟨x₀, hx₀, hx₀_min⟩ := (isCompact_Icc (a := -M₁) (b := M₁)).exists_isMinOn
    ⟨0, ⟨by linarith, by linarith⟩⟩ (continuous_setIntegral_Icc_param hφ M₂).continuousOn
  exact ⟨M₂, ∫ y in Set.Icc (-M₂) M₂, y ^ 2 * fXY x₀ y, hM₂_ge, h_pos_on x₀ hx₀,
    fun x hx ↦ hx₀_min hx⟩

private theorem monotone_wide_cell_lb {fXY : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry fXY)) (hf_nonneg : ∀ x y : ℝ, 0 ≤ fXY x y)
    {M₁ M₂ c_X δ' η₀ : ℝ} (hM₁ : 0 < M₁) (hM₁₂ : M₁ ≤ M₂) (hδ' : 0 < δ')
    (h_lb : ∀ x ∈ Set.Icc (-M₁) M₁, c_X ≤ ∫ y in Set.Icc (-M₂) M₂, y ^ 2 * fXY x y)
    (h_eta_bd : η₀ * (∫ y in Set.Icc (-M₂) M₂, y ^ 2) ≤ c_X / 2)
    (h_uc : ∀ x₁ ∈ Set.Icc (-M₂) M₂, ∀ y₁ ∈ Set.Icc (-M₂) M₂,
      ∀ x₂ ∈ Set.Icc (-M₂) M₂, ∀ y₂ ∈ Set.Icc (-M₂) M₂,
      |x₁ - x₂| ≤ δ' → |y₁ - y₂| ≤ δ' → |fXY x₁ y₁ - fXY x₂ y₂| ≤ η₀)
    {K_X K_Y : ℕ} {Q_X Q_Y : ℝ → ℝ}
    (hQX : IsKLevelQuantizer K_X Q_X) (hQY : IsKLevelQuantizer K_Y Q_Y) (hQX_mono : Monotone Q_X)
    {u v : ℝ} (hu : u ∈ Set.Icc (-M₁) M₁) (hv : v ∈ Set.Icc (-M₁) M₁)
    (huv_dist : δ' < |u - v|) (huv_eq : Q_X u = Q_X v) :
    (c_X / 2) * (δ' ^ 3 / 12) ≤
      ∫ p in Set.Icc (-M₂) M₂ ×ˢ Set.Icc (-M₂) M₂,
        fXY p.1 p.2 * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2 := by
  have hM₂_pos : 0 < M₂ := hM₁.trans_le hM₁₂
  obtain ⟨x₁, x₂, hx₁, hx₂, hx₁₂_len, hx₁_eq, hx₂_eq⟩ :
      ∃ x₁ x₂ : ℝ, x₁ ∈ Set.Icc (-M₁) M₁ ∧ x₂ ∈ Set.Icc (-M₁) M₁ ∧
        x₁ + δ' < x₂ ∧ Q_X x₁ = Q_X u ∧ Q_X x₂ = Q_X u := by
    rcases le_total u v with huv | hvu
    · exact ⟨u, v, hu, hv, by
        rw [abs_of_nonpos (sub_nonpos.2 huv), neg_sub] at huv_dist; linarith,
        rfl, huv_eq.symm⟩
    · exact ⟨v, u, hv, hu, by
        rw [abs_of_nonneg (sub_nonneg.2 hvu)] at huv_dist; linarith,
        huv_eq.symm, rfl⟩
  let a : ℝ := Q_X u
  let I : Set ℝ := Set.Icc x₁ (x₁ + δ')
  have hI_sub1 : I ⊆ Set.Icc (-M₁) M₁ := fun x hx ↦
    ⟨hx₁.1.trans hx.1, hx.2.trans (hx₁₂_len.le.trans hx₂.2)⟩
  have hI_sub2 : I ⊆ Set.Icc (-M₂) M₂ := fun x hx ↦
    ⟨by linarith [(hI_sub1 hx).1], (hI_sub1 hx).2.trans hM₁₂⟩
  have hI_const : ∀ x ∈ I, Q_X x = a := fun x hx ↦ by
    have h1 : a ≤ Q_X x := calc
      a = Q_X x₁ := hx₁_eq.symm
      _ ≤ Q_X x := hQX_mono hx.1
    have h2 : Q_X x ≤ a := calc
      Q_X x ≤ Q_X x₂ := hQX_mono (hx.2.trans hx₁₂_len.le)
      _ = a := hx₂_eq
    exact le_antisymm h2 h1
  let w : ℝ → ℝ := fun y ↦ max (fXY x₁ y - η₀) 0
  have hw_cont : Continuous w :=
    ((hf_cont.comp (continuous_const.prodMk continuous_id)).sub continuous_const).max
      continuous_const
  obtain ⟨y_m, _, hy_m⟩ := (isCompact_Icc (a := -M₂) (b := M₂)).exists_isMaxOn
    ⟨0, ⟨by linarith, by linarith⟩⟩ hw_cont.continuousOn
  obtain ⟨_, S_Y, _, hSY⟩ := isKLevelQuantizer_iff.mp hQY
  obtain ⟨hQY_m, _, _, _⟩ := isKLevelQuantizer_iff.mp hQY
  let C_Y := S_Y.sup' ⟨Q_Y 0, hSY ⟨0, rfl⟩⟩ fun s ↦ |s|
  have h_w_fub := setIntegral_prod_weighted_fubini_lb (U := I) (V := Set.Icc (-M₂) M₂)
    measurableSet_Icc measurableSet_Icc
    isCompact_Icc.isBounded isCompact_Icc.isBounded hw_cont.measurable (fun _ ↦ le_max_right _ _)
    ⟨w y_m, fun y hy ↦ hy_m hy⟩ hQY_m ⟨C_Y, fun y _ ↦ Finset.le_sup' (fun s ↦ |s|) (hSY ⟨y, rfl⟩)⟩ a
  have h_wy2_lb : c_X / 2 ≤ ∫ y in Set.Icc (-M₂) M₂, w y * y ^ 2 := by
    have h_int_fy : IntegrableOn (fun y : ℝ ↦ fXY x₁ y * y ^ 2) (Set.Icc (-M₂) M₂) :=
      ((hf_cont.comp (continuous_const.prodMk continuous_id)).mul
        (continuous_id.pow 2)).continuousOn.integrableOn_Icc
    have h_int_ey : IntegrableOn (fun y : ℝ ↦ η₀ * y ^ 2) (Set.Icc (-M₂) M₂) :=
      (continuous_const.mul (continuous_id.pow 2)).continuousOn.integrableOn_Icc
    have h_int_wy : IntegrableOn (fun y : ℝ ↦ w y * y ^ 2) (Set.Icc (-M₂) M₂) :=
      (hw_cont.mul (continuous_id.pow 2)).continuousOn.integrableOn_Icc
    have h_sub_le : ∫ y in Set.Icc (-M₂) M₂, (fXY x₁ y * y ^ 2 - η₀ * y ^ 2) ≤
        ∫ y in Set.Icc (-M₂) M₂, w y * y ^ 2 :=
      setIntegral_mono_on (h_int_fy.sub h_int_ey) h_int_wy measurableSet_Icc fun y _ ↦ by
        nlinarith [le_max_left (fXY x₁ y - η₀) 0, sq_nonneg y]
    rw [integral_sub h_int_fy h_int_ey, integral_const_mul] at h_sub_le
    have h_fx1 : c_X ≤ ∫ y in Set.Icc (-M₂) M₂, fXY x₁ y * y ^ 2 := by
      refine (h_lb x₁ hx₁).trans_eq ?_
      exact setIntegral_congr_fun measurableSet_Icc fun y _ ↦ mul_comm _ _
    linarith
  have h_var_lb : δ' ^ 3 / 12 ≤ ∫ x in I, (x - setMean I) ^ 2 := by
    simpa [show (x₁ + δ') - x₁ = δ' by ring] using
      div_twelve_cube_le_integral_Icc_sub_sq (by linarith : x₁ ≤ x₁ + δ') (setMean I)
  have h_lhs : (c_X / 2) * (δ' ^ 3 / 12) ≤
      (∫ y in Set.Icc (-M₂) M₂, w y * y ^ 2) * ∫ x in I, (x - setMean I) ^ 2 :=
    mul_le_mul h_wy2_lb h_var_lb (by positivity) (by positivity)
  obtain ⟨p_max, _, hp_max⟩ := (isCompact_Icc (a := -M₂) (b := M₂)).prod
    (isCompact_Icc (a := -M₂) (b := M₂)) |>.exists_isMaxOn
    ⟨(0, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩ hf_cont.continuousOn
  have h_box_int := integrableOn_fXY_quant_box hf_cont hf_nonneg hM₂_pos
    ((hf_nonneg 0 0).trans (hp_max (show (0, 0) ∈ Set.Icc (-M₂) M₂ ×ˢ Set.Icc (-M₂) M₂ from
      ⟨⟨by linarith [hM₂_pos], by linarith [hM₂_pos]⟩,
       ⟨by linarith [hM₂_pos], by linarith [hM₂_pos]⟩⟩)))
    (fun x hx y hy ↦ hp_max (show (x, y) ∈ Set.Icc (-M₂) M₂ ×ˢ Set.Icc (-M₂) M₂ from
      ⟨hx, hy⟩)) hQX hQY
  have h_w_int : IntegrableOn (fun p : ℝ × ℝ ↦ w p.2 * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2)
      (I ×ˢ Set.Icc (-M₂) M₂) := by
    have hb := integrableOn_fXY_quant_box (fXY_b := fun _ y ↦ w y) (hw_cont.comp continuous_snd)
      (fun _ _ ↦ le_max_right _ _) hM₂_pos
      ((le_max_right _ _).trans (hy_m (show (0 : ℝ) ∈ Set.Icc (-M₂) M₂ from
        ⟨by linarith [hM₂_pos], by linarith [hM₂_pos]⟩)))
      (fun _ _ y hy ↦ hy_m hy) hQX hQY
    exact hb.mono_set (Set.prod_mono hI_sub2 Subset.rfl)
  have h_congr : (∫ p in I ×ˢ Set.Icc (-M₂) M₂, w p.2 * (p.1 * p.2 - a * Q_Y p.2) ^ 2) =
      ∫ p in I ×ˢ Set.Icc (-M₂) M₂, w p.2 * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2 :=
    setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p hp ↦ by
      rw [hI_const p.1 hp.1]
  have h_mono_p : ∫ p in I ×ˢ Set.Icc (-M₂) M₂, w p.2 * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2 ≤
      ∫ p in I ×ˢ Set.Icc (-M₂) M₂, fXY p.1 p.2 * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2 := by
    refine setIntegral_mono_on h_w_int (h_box_int.mono_set (Set.prod_mono hI_sub2 Subset.rfl))
      (measurableSet_Icc.prod measurableSet_Icc) fun p hp ↦
      mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have huc := h_uc p.1 (hI_sub2 hp.1) p.2 hp.2 x₁
      ⟨by linarith [hx₁.1], hx₁.2.trans hM₁₂⟩ p.2 hp.2
      (abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩) (by simp [hδ'.le])
    exact max_le (by linarith [(abs_le.1 huc).1]) (hf_nonneg p.1 p.2)
  exact h_lhs.trans (h_w_fub.trans (h_congr.symm ▸ h_mono_p.trans (setIntegral_mono_set h_box_int
    (Eventually.of_forall fun p ↦ mul_nonneg (hf_nonneg p.1 p.2) (sq_nonneg _))
    (Eventually.of_forall fun _ hp ↦ Set.prod_mono hI_sub2 Subset.rfl hp))))

/-- General high-rate converse for monotone scalar quantizers (`\label{thm:main_general}`)
requiring only nonnegative continuous joint density `fXY ≥ 0` and strictly positive weighted
marginals `f_X(x) w_X(x) > 0` and `f_Y(y) w_Y(y) > 0` everywhere: for any `ε > 0`, eventually
as `(K_X, K_Y) → (∞, ∞)`, every pair of monotone `K_X`- and `K_Y`-level quantizers `Q_X, Q_Y`
satisfies
`m * n * k * ((I_X^3 / (12 K_X^2) + I_Y^3 / (12 K_Y^2)) - ε (K_X^{-2} + K_Y^{-2})) ≤ matMulMSE`. -/
theorem thm_main_general_converse_monotone {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m k n : ℕ}
    (A : Ω → Matrix (Fin m) (Fin k) ℝ) (B : Ω → Matrix (Fin k) (Fin n) ℝ)
    (X Y : Fin k → Ω → ℝ) (X₀ Y₀ : Ω → ℝ) (fXY : ℝ → ℝ → ℝ)
    (hModel : IsPairIIDModel μ A B X Y X₀ Y₀)
    (hLaw : HasLaw (fun ω ↦ (X₀ ω, Y₀ ω))
      (volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fXY p.1 p.2))) μ)
    (hf_cont : Continuous (Function.uncurry fXY)) (hf_nonneg : ∀ x y : ℝ, 0 ≤ fXY x y)
    (hwX_pos : ∀ x : ℝ, 0 < marginalX fXY x * condSecondMomentX fXY x)
    (hwY_pos : ∀ y : ℝ, 0 < marginalY fXY y * condSecondMomentY fXY y)
    (hInt_crX : Integrable
      (fun x : ℝ ↦ (marginalX fXY x * condSecondMomentX fXY x) ^ ((1 : ℝ) / 3)))
    (hInt_crY : Integrable
      (fun y : ℝ ↦ (marginalY fXY y * condSecondMomentY fXY y) ^ ((1 : ℝ) / 3)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ × ℕ in atTop ×ˢ atTop, ∀ Q_X Q_Y : ℝ → ℝ,
      IsKLevelQuantizer K.1 Q_X → IsKLevelQuantizer K.2 Q_Y →
      Monotone Q_X → Monotone Q_Y →
      (m : ℝ) * (n : ℝ) * (k : ℝ) *
        ((integralConstX fXY ^ 3 / (12 * (K.1 : ℝ) ^ 2) +
            integralConstY fXY ^ 3 / (12 * (K.2 : ℝ) ^ 2)) -
          ε * (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) ≤
        matMulMSE μ Q_X Q_Y A B := by
  have hX_all : ∀ x : ℝ, Integrable (fun y : ℝ ↦ y ^ 2 * fXY x y) ∧
      marginalX fXY x * condSecondMomentX fXY x = ∫ y : ℝ, y ^ 2 * fXY x y := by
    intro x
    have hmx_ne : marginalX fXY x ≠ 0 := fun h0 ↦ by
      have h0' : marginalX fXY x * condSecondMomentX fXY x = 0 := by simp [h0]
      linarith [hwX_pos x]
    have h_eq := marginalX_mul_condSecondMomentX fXY x hmx_ne
    have h_int : Integrable (fun y : ℝ ↦ y ^ 2 * fXY x y) := by
      by_contra hnot
      have h0 := integral_undef hnot
      linarith [hwX_pos x]
    exact ⟨h_int, h_eq⟩
  have hY_all : ∀ y : ℝ, Integrable (fun x : ℝ ↦ x ^ 2 * fXY x y) ∧
      marginalY fXY y * condSecondMomentY fXY y = ∫ x : ℝ, x ^ 2 * fXY x y := by
    intro y
    have hmy_ne : marginalY fXY y ≠ 0 := fun h0 ↦ by
      have h0' : marginalY fXY y * condSecondMomentY fXY y = 0 := by simp [h0]
      linarith [hwY_pos y]
    have h_eq := marginalY_mul_condSecondMomentY fXY y hmy_ne
    have h_int : Integrable (fun x : ℝ ↦ x ^ 2 * fXY x y) := by
      by_contra hnot
      have h0 := integral_undef hnot
      linarith [hwY_pos y]
    exact ⟨h_int, h_eq⟩
  obtain ⟨M₁, δ₁, η, F_max, ω_X, ω_Y, r₀, hM₁_ge, hδ₁, hη, hF_nn, hωX, hωY, hr₀,
    hF_bd, h_uc_f, h_uc_hX, h_uc_hY, h_rem⟩ :=
    exists_truncation_scale_for_converse hf_cont hf_nonneg (Eventually.of_forall hX_all)
      (Eventually.of_forall hY_all) hInt_crX hInt_crY hε
  have hM₁ : 0 < M₁ := by linarith
  obtain ⟨M_X, c_X, hMX_ge, hcX_pos, hcX_lb⟩ := exists_radius_weighted_pos_on_Icc hf_cont hf_nonneg
    (fun x ↦ (hX_all x).1) (fun x ↦ (hX_all x).2 ▸ hwX_pos x) hM₁
  have h_swap_cont : Continuous (Function.uncurry fun y x : ℝ ↦ fXY x y) :=
    hf_cont.comp continuous_swap
  obtain ⟨M_Y, c_Y, hMY_ge, hcY_pos, hcY_lb⟩ := exists_radius_weighted_pos_on_Icc h_swap_cont
    (fun y x ↦ hf_nonneg x y) (fun y ↦ (hY_all y).1) (fun y ↦ (hY_all y).2 ▸ hwY_pos y) hM₁
  let M₂ : ℝ := max M_X M_Y
  have hM₁₂ : M₁ ≤ M₂ := hMX_ge.trans (le_max_left _ _)
  have hM₂_pos : 0 < M₂ := hM₁.trans_le hM₁₂
  have hcX_M₂ : ∀ x ∈ Set.Icc (-M₁) M₁, c_X ≤ ∫ y in Set.Icc (-M₂) M₂, y ^ 2 * fXY x y := by
    intro x hx
    have h_int_x : IntegrableOn (fun y : ℝ ↦ y ^ 2 * fXY x y) (Set.Icc (-M₂) M₂) :=
      ((continuous_id.pow 2).mul
        (hf_cont.comp (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_Icc
    exact (hcX_lb x hx).trans (setIntegral_mono_set h_int_x
      (Eventually.of_forall fun y ↦ mul_nonneg (sq_nonneg _) (hf_nonneg x y))
      (Eventually.of_forall fun _ hy ↦
        Set.Icc_subset_Icc (by linarith [le_max_left M_X M_Y]) (le_max_left _ _) hy))
  have hcY_M₂ : ∀ y ∈ Set.Icc (-M₁) M₁, c_Y ≤ ∫ x in Set.Icc (-M₂) M₂, x ^ 2 * fXY x y := by
    intro y hy
    have h_int_y : IntegrableOn (fun x : ℝ ↦ x ^ 2 * fXY x y) (Set.Icc (-M₂) M₂) :=
      ((continuous_id.pow 2).mul
        (h_swap_cont.comp (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_Icc
    exact (hcY_lb y hy).trans (setIntegral_mono_set h_int_y
      (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (hf_nonneg x y))
      (Eventually.of_forall fun _ hx ↦
        Set.Icc_subset_Icc (by linarith [le_max_right M_X M_Y]) (le_max_right _ _) hx))
  let c_min : ℝ := min c_X c_Y
  have hc_min : 0 < c_min := lt_min hcX_pos hcY_pos
  let J₂ : ℝ := ∫ y in Set.Icc (-M₂) M₂, y ^ 2
  have hJ₂_nn : 0 ≤ J₂ := setIntegral_nonneg measurableSet_Icc fun y _ ↦ sq_nonneg y
  let η₀ : ℝ := c_min / (2 * (J₂ + 1))
  have hη₀_pos : 0 < η₀ := by positivity
  have h_uc2 := (isCompact_Icc (a := -M₂) (b := M₂)).prod
    (isCompact_Icc (a := -M₂) (b := M₂)) |>.uniformContinuousOn_of_continuous hf_cont.continuousOn
  obtain ⟨δ_wide, hδ_wide, h_f_uc2⟩ := Metric.uniformContinuousOn_iff.1 h_uc2 η₀ hη₀_pos
  let δ' : ℝ := min δ₁ (δ_wide / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ₁ (half_pos hδ_wide)
  let C_cut : ℝ := (c_min / 2) * (δ' ^ 3 / 12)
  have hC_pos : 0 < C_cut := by positivity
  exact eventually_converse_of_box_dichotomy μ A B X Y X₀ Y₀ fXY hModel hLaw hf_cont hf_nonneg
    M₂ hε hC_pos Monotone fun {K_X K_Y Q_X Q_Y} h1X h1Y hQX hQY hQX_m hQY_m ↦ by
    obtain ⟨hQX_meas, S_X, hSX_card, hSX_range⟩ := isKLevelQuantizer_iff.mp hQX
    obtain ⟨hQY_meas, S_Y, hSY_card, hSY_range⟩ := isKLevelQuantizer_iff.mp hQY
    let E : ℝ → Set ℝ := fun a ↦ Set.Icc (-M₁) M₁ ∩ Q_X ⁻¹' {a}
    let F : ℝ → Set ℝ := fun b ↦ Set.Icc (-M₁) M₁ ∩ Q_Y ⁻¹' {b}
    by_cases h_small :
        (∀ a ∈ S_X, ∀ x₁ ∈ E a, ∀ x₂ ∈ E a, |x₁ - x₂| ≤ δ') ∧
        (∀ b ∈ S_Y, ∀ y₁ ∈ F b, ∀ y₂ ∈ F b, |y₁ - y₂| ≤ δ')
    · right
      have h_rem_empty_X : Set.Icc (-M₁) M₁ \ ⋃ a ∈ S_X, E a = ∅ := by
        ext x; simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and,
          Set.mem_empty_iff_false, iff_false, not_and, not_forall, not_not]
        intro hxM; exact ⟨Q_X x, hSX_range ⟨x, rfl⟩, ⟨hxM, rfl⟩⟩
      have h_rem_empty_Y : Set.Icc (-M₁) M₁ \ ⋃ b ∈ S_Y, F b = ∅ := by
        ext y; simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and,
          Set.mem_empty_iff_false, iff_false, not_and, not_forall, not_not]
        intro hyM; exact ⟨Q_Y y, hSY_range ⟨y, rfl⟩, ⟨hyM, rfl⟩⟩
      have hrX0 : volume.real (Set.Icc (-M₁) M₁ \ ⋃ a ∈ S_X, E a) ≤ 0 := by
        rw [h_rem_empty_X, measureReal_empty]
      have hrY0 : volume.real (Set.Icc (-M₁) M₁ \ ⋃ b ∈ S_Y, F b) ≤ 0 := by
        rw [h_rem_empty_Y, measureReal_empty]
      have h_box := compact_box_two_sided_lb hf_cont hf_nonneg hM₁ hδ₁.le hη hF_nn hωX hωY
        hF_bd h_uc_f h_uc_hX h_uc_hY hQX hQY hSX_card hSY_card hSX_range hSY_range
        (fun a _ ↦ measurableSet_Icc.inter (hQX_meas (measurableSet_singleton a)))
        (fun b _ ↦ measurableSet_Icc.inter (hQY_meas (measurableSet_singleton b)))
        (fun _ _ ↦ Set.inter_subset_left) (fun _ _ ↦ Set.inter_subset_left)
        (fun a _ x hx ↦ hx.2) (fun b _ y hy ↦ hy.2)
        (fun a₁ _ a₂ _ hne ↦ by
          change Disjoint (E a₁) (E a₂)
          rw [Set.disjoint_left]; intro x h1 h2; exact hne (h1.2.symm.trans h2.2))
        (fun b₁ _ b₂ _ hne ↦ by
          change Disjoint (F b₁) (F b₂)
          rw [Set.disjoint_left]; intro y h1 h2; exact hne (h1.2.symm.trans h2.2))
        (fun a ha x₁ h1 x₂ h2 ↦ (h_small.1 a ha x₁ h1 x₂ h2).trans (min_le_left _ _))
        (fun b hb y₁ h1 y₂ h2 ↦ (h_small.2 b hb y₁ h1 y₂ h2).trans (min_le_left _ _))
        hrX0 hrY0
      obtain ⟨p_max2, _, hp_max2⟩ := (isCompact_Icc (a := -M₂) (b := M₂)).prod
        (isCompact_Icc (a := -M₂) (b := M₂)) |>.exists_isMaxOn
        ⟨(0, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩ hf_cont.continuousOn
      have h_box2_int := integrableOn_fXY_quant_box hf_cont hf_nonneg hM₂_pos
        (F_max := fXY p_max2.1 p_max2.2)
        ((hf_nonneg 0 0).trans (hp_max2 (show (0, 0) ∈ Set.Icc (-M₂) M₂ ×ˢ Set.Icc (-M₂) M₂ from
          ⟨⟨by linarith [hM₂_pos], by linarith [hM₂_pos]⟩,
           ⟨by linarith [hM₂_pos], by linarith [hM₂_pos]⟩⟩)))
        (fun x hx y hy ↦ hp_max2 (show (x, y) ∈ Set.Icc (-M₂) M₂ ×ˢ Set.Icc (-M₂) M₂ from
          ⟨hx, hy⟩)) hQX hQY
      have h_mono_M : ∫ p in Set.Icc (-M₁) M₁ ×ˢ Set.Icc (-M₁) M₁,
            fXY p.1 p.2 * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2 ≤
          ∫ p in Set.Icc (-M₂) M₂ ×ˢ Set.Icc (-M₂) M₂,
            fXY p.1 p.2 * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2 :=
        setIntegral_mono_set h_box2_int
          (Eventually.of_forall fun p ↦ mul_nonneg (hf_nonneg p.1 p.2) (sq_nonneg _))
          (Eventually.of_forall fun _ hp ↦ Set.prod_mono (Set.Icc_subset_Icc (by linarith) hM₁₂)
            (Set.Icc_subset_Icc (by linarith) hM₁₂) hp)
      obtain ⟨h_remX_lb, h_remY_lb⟩ := h_rem 0 0 le_rfl hr₀.le le_rfl hr₀.le
      have hKX_pos : (0 : ℝ) < (K_X : ℝ) := Nat.cast_pos.2 h1X
      have hKY_pos : (0 : ℝ) < (K_Y : ℝ) := Nat.cast_pos.2 h1Y
      have h_div_sq : ∀ {u K : ℝ}, u ^ 3 / (12 * K ^ 2) = (u ^ 3 / 12) / K ^ 2 := fun {_ _} ↦ by
        ring
      have hX_term : integralConstX fXY ^ 3 / (12 * (K_X : ℝ) ^ 2) - ε * (1 / (K_X : ℝ) ^ 2) ≤
          (max ((∫ x in Set.Icc (-M₁) M₁,
            (∫ y in Set.Icc (-M₁) M₁, y ^ 2 * fXY x y) ^ ((1 : ℝ) / 3)) -
            (2 * F_max * M₁ ^ 3) ^ ((1 : ℝ) / 3) * 0 -
            2 * M₁ * (ω_X + (F_max * M₁ ^ 2 * 0 + 2 * M₁ * (2 * η * M₁ ^ 2 + 2 * M₁ * F_max * δ₁)) ^
              ((1 : ℝ) / 3))) 0) ^ 3 / (12 * (K_X : ℝ) ^ 2) := by
        rw [show integralConstX fXY ^ 3 / (12 * (K_X : ℝ) ^ 2) - ε * (1 / (K_X : ℝ) ^ 2) =
            (integralConstX fXY ^ 3 / 12 - ε) / (K_X : ℝ) ^ 2 by ring, h_div_sq]
        exact div_le_div_of_nonneg_right h_remX_lb (by positivity)
      have hY_term : integralConstY fXY ^ 3 / (12 * (K_Y : ℝ) ^ 2) - ε * (1 / (K_Y : ℝ) ^ 2) ≤
          (max ((∫ y in Set.Icc (-M₁) M₁,
            (∫ x in Set.Icc (-M₁) M₁, x ^ 2 * fXY x y) ^ ((1 : ℝ) / 3)) -
            (2 * F_max * M₁ ^ 3) ^ ((1 : ℝ) / 3) * 0 -
            2 * M₁ * (ω_Y + (F_max * M₁ ^ 2 * 0 + 2 * M₁ * (2 * η * M₁ ^ 2 + 2 * M₁ * F_max * δ₁)) ^
              ((1 : ℝ) / 3))) 0) ^ 3 / (12 * (K_Y : ℝ) ^ 2) := by
        rw [show integralConstY fXY ^ 3 / (12 * (K_Y : ℝ) ^ 2) - ε * (1 / (K_Y : ℝ) ^ 2) =
            (integralConstY fXY ^ 3 / 12 - ε) / (K_Y : ℝ) ^ 2 by ring, h_div_sq]
        exact div_le_div_of_nonneg_right h_remY_lb (by positivity)
      linarith
    · left
      have h_eta_J2 : η₀ * J₂ ≤ c_min / 2 := by
        calc
          η₀ * J₂ = J₂ * ((c_min / 2) / (J₂ + 1)) := by dsimp [η₀]; field_simp
          _ ≤ c_min / 2 := mul_div_add_one_le hJ₂_nn (by positivity)
      have h_uc_box2 : ∀ x₁ ∈ Set.Icc (-M₂) M₂, ∀ y₁ ∈ Set.Icc (-M₂) M₂,
          ∀ x₂ ∈ Set.Icc (-M₂) M₂, ∀ y₂ ∈ Set.Icc (-M₂) M₂,
          |x₁ - x₂| ≤ δ' → |y₁ - y₂| ≤ δ' → |fXY x₁ y₁ - fXY x₂ y₂| ≤ η₀ := by
        intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hx hy
        have hdist : dist (x₁, y₁) (x₂, y₂) < δ_wide := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_lt (hx.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_wide)))
            (hy.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_wide)))
        exact (h_f_uc2 (x₁, y₁) ⟨hx₁, hy₁⟩ (x₂, y₂) ⟨hx₂, hy₂⟩ hdist).le
      rw [not_and_or] at h_small
      rcases h_small with h_bigX | h_bigY
      · push Not at h_bigX
        obtain ⟨a, _, x₁, hx₁, x₂, hx₂, h_dist⟩ := h_bigX
        have h_lb := monotone_wide_cell_lb hf_cont hf_nonneg hM₁ hM₁₂ hδ'_pos
          hcX_M₂ (h_eta_J2.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))
          h_uc_box2 hQX hQY hQX_m hx₁.1 hx₂.1 h_dist (hx₁.2.trans hx₂.2.symm)
        exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_left _ _)
          (by norm_num)) (by positivity)).trans h_lb
      · push Not at h_bigY
        obtain ⟨b, _, y₁, hy₁, y₂, hy₂, h_dist⟩ := h_bigY
        have h_lb := monotone_wide_cell_lb h_swap_cont (fun y x ↦ hf_nonneg x y) hM₁ hM₁₂
          hδ'_pos hcY_M₂
          (h_eta_J2.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))
          (fun y₁ hy₁ x₁ hx₁ y₂ hy₂ x₂ hx₂ hy hx ↦ h_uc_box2 x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hx hy)
          hQY hQX hQY_m hy₁.1 hy₂.1 h_dist (hy₁.2.trans hy₂.2.symm)
        have h_box_swap : (∫ q in Set.Icc (-M₂) M₂ ×ˢ Set.Icc (-M₂) M₂,
              fXY q.2 q.1 * (q.1 * q.2 - Q_Y q.1 * Q_X q.2) ^ 2) =
            ∫ p in Set.Icc (-M₂) M₂ ×ˢ Set.Icc (-M₂) M₂,
              fXY p.1 p.2 * (p.1 * p.2 - Q_X p.1 * Q_Y p.2) ^ 2 := by
          rw [Measure.volume_eq_prod ℝ ℝ, ← MeasureTheory.setIntegral_prod_swap]
          refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ ?_
          simp only [Prod.fst_swap, Prod.snd_swap]
          ring
        rw [h_box_swap] at h_lb
        exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_right _ _)
          (by norm_num)) (by positivity)).trans h_lb

end Papers.arxiv_2603_19559
