module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.ExpModeInfra

/-!
# Exponentially Weighted `L²` Energy and Dissipation Mode Series Bounds

Component extraction bounds for `nonzeroThetaEnergy`, `nonzeroThetaDissipation`,
`nonzeroOmegaEnergy`, and `nonzeroOmegaDissipation` across all frequency exponents and weights for
Nangao Zhang, *Stability threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations*
(`arXiv:2610.07598`, `arXiv:2610.07598v1`), under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2610.07598v1`, Section 2 (`\eqref{2.6}`–`\eqref{2.13}`) and Section 4.
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Filter Complex

private theorem te_rpow (ν δ₀ t : ℝ) {D : VerticalDomain} {μ m : ℝ} {θk : ℤ → ℝ → ℂ}
    (hsum : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergy D μ k.1 (θk k.1)) (r c : ℝ) (u : ℤ → ℝ)
    (hnn : ∀ k, 0 ≤ u k) (hpt : ∀ k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ r * u k.1 ≤ c * modeThetaEnergy D μ k.1 (θk k.1)) :
    ExpModeBound ν μ (2 * m + r) δ₀ t u (c * nonzeroThetaEnergy D ν μ m δ₀ t θk) := by
  rw [nonzeroThetaEnergy_def]
  exact exp_tsum_rpow_le_of_pointwise (m := m) (g := fun k ↦ modeThetaEnergy D μ k (θk k))
    (fun k ↦ ⟨hnn k.1, hpt k⟩) hsum

private theorem td_rpow (ν δ₀ t : ℝ) {D : VerticalDomain} {μ m : ℝ} {θk : ℤ → ℝ → ℂ}
    (hsum : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1 (θk k.1)) (r c : ℝ) (u : ℤ → ℝ)
    (hnn : ∀ k, 0 ≤ u k) (hpt : ∀ k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ r * u k.1 ≤ c * modeThetaDissipation D μ k.1 (θk k.1)) :
    ExpModeBound ν μ (2 * m + r) δ₀ t u (c * nonzeroThetaDissipation D ν μ m δ₀ t θk) := by
  rw [nonzeroThetaDissipation_def]
  exact exp_tsum_rpow_le_of_pointwise (m := m) (g := fun k ↦ modeThetaDissipation D μ k (θk k))
    (fun k ↦ ⟨hnn k.1, hpt k⟩) hsum

private theorem oe_rpow (μ δ₀ t : ℝ) {D : VerticalDomain} {ν m : ℝ} {ωk φk : ℤ → ℝ → ℂ}
    (hsum : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)) (r c : ℝ) (u : ℤ → ℝ)
    (hnn : ∀ k, 0 ≤ u k) (hpt : ∀ k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ r * u k.1 ≤ c * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)) :
    ExpModeBound ν μ (2 * m + r) δ₀ t u (c * nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk) := by
  rw [nonzeroOmegaEnergy_def]
  exact exp_tsum_rpow_le_of_pointwise (m := m) (g := fun k ↦ modeOmegaEnergy D ν k (ωk k) (φk k))
    (fun k ↦ ⟨hnn k.1, hpt k⟩) hsum

private theorem od_rpow (μ δ₀ t : ℝ) {D : VerticalDomain} {ν m : ℝ} {ωk φk : ℤ → ℝ → ℂ}
    (hsum : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) (r c : ℝ)
    (u : ℤ → ℝ) (hnn : ∀ k, 0 ≤ u k) (hpt : ∀ k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ r * u k.1 ≤ c * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) :
    ExpModeBound ν μ (2 * m + r) δ₀ t u (c * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) := by
  rw [nonzeroOmegaDissipation_def]
  exact exp_tsum_rpow_le_of_pointwise (m := m)
    (g := fun k ↦ modeOmegaDissipation D ν k (ωk k) (φk k)) (fun k ↦ ⟨hnn k.1, hpt k⟩) hsum

private theorem le_neg_rpow_mul {α a X E : ℝ} (hα : 0 < α) (hle : α ^ a * X ≤ E) :
    X ≤ α ^ (-a) * E := by
  refine ((le_inv_mul_iff₀ (Real.rpow_pos_of_pos hα a)).mpr hle).trans_eq ?_
  rw [Real.rpow_neg hα.le]

private theorem pt_td_nn {D : VerticalDomain} {α : ℝ} (hα : 0 ≤ α) (k : ℤ) (g : ℝ → ℂ) :
    0 ≤ α ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D g ∧
      0 ≤ α * modeGradSq D k g ∧
      0 ≤ α ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun g) ∧
      0 ≤ |(k : ℝ)| * yNormSq D (fun y : ℝ ↦ (y : ℂ) * g y) ∧
      0 ≤ α ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * weightedModeGradSq D k g :=
  ⟨mul_nonneg (by positivity) (yNormSq_nonneg D g), mul_nonneg hα (modeGradSq_nonneg D k g),
    mul_nonneg (by positivity) (modeGradSq_nonneg D k (dyFun g)),
    mul_nonneg (abs_nonneg _) (yNormSq_nonneg D _),
    mul_nonneg (by positivity) (weightedModeGradSq_nonneg D k g)⟩

theorem pt_td_half_yNormSq {D : VerticalDomain} {α : ℝ} (hα : 0 < α) (k : ℤ) (g : ℝ → ℂ) :
    |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D g ≤ α ^ (-(1 / 2 : ℝ)) * modeThetaDissipation D α k g := by
  obtain ⟨_, h2, h3, h4, h5⟩ := pt_td_nn (D := D) hα.le k g
  refine le_neg_rpow_mul hα (a := (1 / 2 : ℝ)) ?_
  rw [modeThetaDissipation_def, mul_assoc (α ^ (1 / 2 : ℝ))]
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg le_rfl h2) h3) h4) h5

private theorem pt_td_sq_yNormSq {D : VerticalDomain} {α : ℝ} (hα : 0 < α) (k : ℤ) (g : ℝ → ℂ) :
    |(k : ℝ)| ^ (2 : ℝ) * yNormSq D g ≤ α⁻¹ * modeThetaDissipation D α k g := by
  obtain ⟨h1, _, h3, h4, h5⟩ := pt_td_nn (D := D) hα.le k g
  have hdy := yNormSq_nonneg D (dyFun g)
  rw [modeThetaDissipation_def, modeGradSq_def, Real.rpow_two, sq_abs]
  refine (le_inv_mul_iff₀ hα).mpr ?_
  have hk : (k : ℝ) ^ 2 * yNormSq D g ≤ yNormSq D (dyFun g) + (k : ℝ) ^ 2 * yNormSq D g :=
    le_add_of_nonneg_of_le hdy le_rfl
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (le_add_of_nonneg_of_le h1 (mul_le_mul_of_nonneg_left hk hα.le)) h3) h4) h5

private theorem pt_td_dy_yNormSq {D : VerticalDomain} {α : ℝ} (hα : 0 < α) (k : ℤ) (g : ℝ → ℂ) :
    yNormSq D (dyFun g) ≤ α⁻¹ * modeThetaDissipation D α k g := by
  obtain ⟨h1, _, h3, h4, h5⟩ := pt_td_nn (D := D) hα.le k g
  have hkg := mul_nonneg (sq_nonneg (k : ℝ)) (yNormSq_nonneg D g)
  rw [modeThetaDissipation_def, modeGradSq_def]
  refine (le_inv_mul_iff₀ hα).mpr ?_
  have hdy : yNormSq D (dyFun g) ≤ yNormSq D (dyFun g) + (k : ℝ) ^ 2 * yNormSq D g :=
    le_add_of_le_of_nonneg le_rfl hkg
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (le_add_of_nonneg_of_le h1 (mul_le_mul_of_nonneg_left hdy hα.le)) h3) h4) h5

private theorem pt_td_32_dy_yNormSq {D : VerticalDomain} {α : ℝ} (hα : 0 < α) {k : ℤ}
    (hk : k ≠ 0) (g : ℝ → ℂ) :
    |(k : ℝ)| ^ (3 / 2 : ℝ) * yNormSq D (dyFun g) ≤
      α ^ (-(3 / 2 : ℝ)) * modeThetaDissipation D α k g := by
  obtain ⟨h1, h2, _, h4, h5⟩ := pt_td_nn (D := D) hα.le k g
  have hk_pos : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hdyy := yNormSq_nonneg D (dyyFun g)
  rw [show |(k : ℝ)| ^ (3 / 2 : ℝ) * yNormSq D (dyFun g) =
    |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * ((k : ℝ) ^ 2 * yNormSq D (dyFun g)) by
      rw [← mul_assoc, ← sq_abs (k : ℝ), ← Real.rpow_two, ← Real.rpow_add hk_pos]
      congr 2; norm_num]
  refine le_neg_rpow_mul hα (a := (3 / 2 : ℝ)) ?_
  have h3 : α ^ (3 / 2 : ℝ) * (|(k : ℝ)| ^ (-(1 / 2 : ℝ)) * ((k : ℝ) ^ 2 * yNormSq D (dyFun g))) ≤
      α ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun g) := by
    rw [← mul_assoc, modeGradSq_def, dyFun_dyFun]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le hdyy le_rfl) (by positivity)
  rw [modeThetaDissipation_def]
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (le_add_of_nonneg_of_le (add_nonneg h1 h2) h3) h4) h5

private theorem pt_td_m12_dyy_yNormSq {D : VerticalDomain} {α : ℝ} (hα : 0 < α) (k : ℤ)
    (g : ℝ → ℂ) :
    |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyyFun g) ≤
      α ^ (-(3 / 2 : ℝ)) * modeThetaDissipation D α k g := by
  obtain ⟨h1, h2, _, h4, h5⟩ := pt_td_nn (D := D) hα.le k g
  refine le_neg_rpow_mul hα (a := (3 / 2 : ℝ)) ?_
  have h3 : α ^ (3 / 2 : ℝ) * (|(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyyFun g)) ≤
      α ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun g) := by
    rw [← mul_assoc, modeGradSq_def, dyFun_dyFun]
    exact mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg le_rfl
      (mul_nonneg (sq_nonneg _) (yNormSq_nonneg D _))) (by positivity)
  rw [modeThetaDissipation_def]
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (le_add_of_nonneg_of_le (add_nonneg h1 h2) h3) h4) h5

private theorem pt_td_one_y_yNormSq {D : VerticalDomain} {α : ℝ} (hα : 0 ≤ α) (k : ℤ)
    (g : ℝ → ℂ) :
    |(k : ℝ)| * yNormSq D (fun y : ℝ ↦ (y : ℂ) * g y) ≤ modeThetaDissipation D α k g := by
  obtain ⟨h1, h2, h3, _, h5⟩ := pt_td_nn (D := D) hα k g
  rw [modeThetaDissipation_def]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (add_nonneg (add_nonneg h1 h2) h3) le_rfl) h5

private theorem pt_td_52_y_yNormSq {D : VerticalDomain} {α : ℝ} (hα : 0 < α) {k : ℤ}
    (hk : k ≠ 0) (g : ℝ → ℂ) :
    |(k : ℝ)| ^ (5 / 2 : ℝ) * yNormSq D (fun y : ℝ ↦ (y : ℂ) * g y) ≤
      α ^ (-(1 / 2 : ℝ)) * modeThetaDissipation D α k g := by
  obtain ⟨h1, h2, h3, h4, _⟩ := pt_td_nn (D := D) hα.le k g
  have hk_pos : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  rw [show |(k : ℝ)| ^ (5 / 2 : ℝ) * yNormSq D (fun y : ℝ ↦ (y : ℂ) * g y) =
    |(k : ℝ)| ^ (1 / 2 : ℝ) * ((k : ℝ) ^ 2 * yNormSq D (fun y : ℝ ↦ (y : ℂ) * g y)) by
      rw [← mul_assoc, ← sq_abs (k : ℝ), ← Real.rpow_two, ← Real.rpow_add hk_pos]
      congr 2; norm_num]
  refine le_neg_rpow_mul hα (a := (1 / 2 : ℝ)) ?_
  rw [modeThetaDissipation_def, weightedModeGradSq_def, mul_add]
  have hnn : 0 ≤ α ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
      yNormSq D (fun y : ℝ ↦ (y : ℂ) * dyFun g y) := mul_nonneg (by positivity) (yNormSq_nonneg D _)
  rw [← mul_assoc (α ^ (1 / 2 : ℝ))]
  exact le_add_of_nonneg_of_le (add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4)
    (le_add_of_nonneg_of_le hnn le_rfl)

private theorem scale_le {S : Prop} {A C D₁ D₂ : ℝ} (hC : 0 ≤ C) (hD : D₁ ≤ D₂)
    (h : S ∧ A ≤ C * D₁) : S ∧ A ≤ C * D₂ := ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left hD hC)⟩

theorem exp_tsum_nonzeroThetaEnergy_bounds {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hμ : 0 < μ) {θk : ℤ → ℝ → ℂ} (hreg : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (θk k))
    (hsumE : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergy D μ k.1 (θk k.1)) :
    ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ yNormSq D (θk k))
      (2 * nonzeroThetaEnergy D ν μ m δ₀ t θk) ∧
    ExpModeBound ν μ (2 * m - 1 / 2) δ₀ t (fun k ↦ yNormSq D (dyFun (θk k)))
      ((2 : ℝ) ^ 9 * μ ^ (-(1 / 2 : ℝ)) * nonzeroThetaEnergy D ν μ m δ₀ t θk) ∧
    ExpModeBound ν μ (2 * m + 1 / 2) δ₀ t (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * θk k y)
      ((2 : ℝ) ^ 11 * μ ^ (1 / 2 : ℝ) * nonzeroThetaEnergy D ν μ m δ₀ t θk) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [add_zero] using te_rpow ν δ₀ t hsumE 0 2 (fun k ↦ yNormSq D (θk k))
      (fun _ ↦ yNormSq_nonneg _ _) fun k ↦ by
        rw [Real.rpow_zero, one_mul]; exact yNormSq_le_two_mul_modeThetaEnergy_of_memLp hμ k.2
          (hreg k.1 k.2).memLp_y_g (hreg k.1 k.2).memLp_dy
  · rw [sub_eq_add_neg]
    exact te_rpow ν δ₀ t hsumE (-(1 / 2 : ℝ)) ((2 : ℝ) ^ 9 * μ ^ (-(1 / 2 : ℝ)))
      (fun k ↦ yNormSq D (dyFun (θk k))) (fun _ ↦ yNormSq_nonneg _ _) fun k ↦
        yNormSq_dyFun_le_modeThetaEnergy hμ k.2 (hreg k.1 k.2).memLp_y_g (hreg k.1 k.2).memLp_dy
  · exact te_rpow ν δ₀ t hsumE (1 / 2 : ℝ) ((2 : ℝ) ^ 11 * μ ^ (1 / 2 : ℝ))
      (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * θk k y) (fun _ ↦ yNormSq_nonneg _ _) fun k ↦
        yNormSq_y_le_modeThetaEnergy hμ k.2 (hreg k.1 k.2).memLp_y_g (hreg k.1 k.2).memLp_dy

theorem exp_tsum_theta_le_nonzeroThetaDissipation {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hμ : 0 < μ) {θk : ℤ → ℝ → ℂ} (hsumD : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1 (θk k.1)) :
    ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ yNormSq D (θk k))
      (μ ^ (-(1 / 2 : ℝ)) * nonzeroThetaDissipation D ν μ m δ₀ t θk) ∧
    ExpModeBound ν μ (2 * m + 1 / 2) δ₀ t (fun k ↦ yNormSq D (θk k))
      (μ ^ (-(1 / 2 : ℝ)) * nonzeroThetaDissipation D ν μ m δ₀ t θk) ∧
    ExpModeBound ν μ (2 * m + 1) δ₀ t (fun k ↦ yNormSq D (θk k))
      (μ ^ (-(2 / 3 : ℝ)) * nonzeroThetaDissipation D ν μ m δ₀ t θk) ∧
    ExpModeBound ν μ (2 * m + 3 / 2) δ₀ t (fun k ↦ yNormSq D (θk k))
      (μ ^ (-(5 / 6 : ℝ)) * nonzeroThetaDissipation D ν μ m δ₀ t θk) ∧
    ExpModeBound ν μ (2 * m + 2) δ₀ t (fun k ↦ yNormSq D (θk k))
      (μ⁻¹ * nonzeroThetaDissipation D ν μ m δ₀ t θk) := by
  have h2 := td_rpow ν δ₀ t hsumD (1 / 2 : ℝ) (μ ^ (-(1 / 2 : ℝ))) (fun k ↦ yNormSq D (θk k))
    (fun _ ↦ yNormSq_nonneg _ _) fun k ↦ pt_td_half_yNormSq hμ k.1 (θk k.1)
  have h5 := td_rpow ν δ₀ t hsumD (2 : ℝ) μ⁻¹ (fun k ↦ yNormSq D (θk k))
    (fun _ ↦ yNormSq_nonneg _ _) fun k ↦ pt_td_sq_yNormSq hμ k.1 (θk k.1)
  have h3 := exp_tsum_holder_one_third (ν := ν) (μ := μ) (m := m) (α := 2) (β := 1 / 2)
    (δ₀ := δ₀) (t := t) (c₁ := μ⁻¹) (c₂ := μ ^ (-(1 / 2 : ℝ)))
    (D := nonzeroThetaDissipation D ν μ m δ₀ t θk) (f := fun k ↦ yNormSq D (θk k))
    (fun k ↦ yNormSq_nonneg D (θk k.1)) (inv_nonneg.mpr hμ.le) (by positivity)
    (nonzeroThetaDissipation_nonneg hμ.le θk) h5 h2
  have h4 := exp_tsum_holder_one_third (ν := ν) (μ := μ) (m := m) (α := 1 / 2) (β := 2)
    (δ₀ := δ₀) (t := t) (c₁ := μ ^ (-(1 / 2 : ℝ))) (c₂ := μ⁻¹)
    (D := nonzeroThetaDissipation D ν μ m δ₀ t θk) (f := fun k ↦ yNormSq D (θk k))
    (fun k ↦ yNormSq_nonneg D (θk k.1)) (by positivity) (inv_nonneg.mpr hμ.le)
    (nonzeroThetaDissipation_nonneg hμ.le θk) h2 h5
  have hc3 : (μ⁻¹) ^ (1 / 3 : ℝ) * (μ ^ (-(1 / 2 : ℝ))) ^ (2 / 3 : ℝ) = μ ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_neg_one μ, ← Real.rpow_mul hμ.le, ← Real.rpow_mul hμ.le, ← Real.rpow_add hμ]
    congr 1; norm_num
  have hc4 : (μ ^ (-(1 / 2 : ℝ))) ^ (1 / 3 : ℝ) * (μ⁻¹) ^ (2 / 3 : ℝ) = μ ^ (-(5 / 6 : ℝ)) := by
    rw [← Real.rpow_neg_one μ, ← Real.rpow_mul hμ.le, ← Real.rpow_mul hμ.le, ← Real.rpow_add hμ]
    congr 1; norm_num
  rw [show (2 : ℝ) / 3 + 2 * (1 / 2 : ℝ) / 3 = 1 by norm_num, hc3] at h3
  rw [show (1 / 2 : ℝ) / 3 + 2 * (2 : ℝ) / 3 = 3 / 2 by norm_num, hc4] at h4
  refine ⟨?_, h2, h3, h4, h5⟩
  simpa only [add_zero] using td_rpow ν δ₀ t hsumD 0 (μ ^ (-(1 / 2 : ℝ)))
    (fun k ↦ yNormSq D (θk k)) (fun _ ↦ yNormSq_nonneg _ _) fun k ↦ by
      rw [Real.rpow_zero, one_mul]
      exact (le_mul_of_one_le_left (yNormSq_nonneg _ _) (Real.one_le_rpow
        (by exact_mod_cast Int.one_le_abs k.2) (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans
        (pt_td_half_yNormSq hμ k.1 (θk k.1))

theorem exp_tsum_dy_theta_le_nonzeroThetaDissipation {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hμ : 0 < μ) {θk : ℤ → ℝ → ℂ} (hsumD : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1 (θk k.1)) :
    ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ yNormSq D (dyFun (θk k)))
      (μ⁻¹ * nonzeroThetaDissipation D ν μ m δ₀ t θk) ∧
    ExpModeBound ν μ (2 * m + 3 / 2) δ₀ t (fun k ↦ yNormSq D (dyFun (θk k)))
      (μ ^ (-(3 / 2 : ℝ)) * nonzeroThetaDissipation D ν μ m δ₀ t θk) ∧
    ExpModeBound ν μ (2 * m - 1 / 2) δ₀ t (fun k ↦ yNormSq D (dyyFun (θk k)))
      (μ ^ (-(3 / 2 : ℝ)) * nonzeroThetaDissipation D ν μ m δ₀ t θk) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [add_zero] using td_rpow ν δ₀ t hsumD 0 μ⁻¹ (fun k ↦ yNormSq D (dyFun (θk k)))
      (fun _ ↦ yNormSq_nonneg _ _) fun k ↦ by
        rw [Real.rpow_zero, one_mul]; exact pt_td_dy_yNormSq hμ k.1 (θk k.1)
  · exact td_rpow ν δ₀ t hsumD (3 / 2 : ℝ) (μ ^ (-(3 / 2 : ℝ))) (fun k ↦ yNormSq D (dyFun (θk k)))
      (fun _ ↦ yNormSq_nonneg _ _) fun k ↦ pt_td_32_dy_yNormSq hμ k.2 (θk k.1)
  · rw [sub_eq_add_neg]; exact td_rpow ν δ₀ t hsumD (-(1 / 2 : ℝ)) (μ ^ (-(3 / 2 : ℝ)))
      (fun k ↦ yNormSq D (dyyFun (θk k))) (fun _ ↦ yNormSq_nonneg _ _) fun k ↦
        pt_td_m12_dyy_yNormSq hμ k.1 (θk k.1)

theorem exp_tsum_y_theta_le_nonzeroThetaDissipation {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hμ : 0 < μ) {θk : ℤ → ℝ → ℂ} (hsumD : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1 (θk k.1)) :
    ExpModeBound ν μ (2 * m + 1) δ₀ t (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * θk k y)
      (nonzeroThetaDissipation D ν μ m δ₀ t θk) ∧
    ExpModeBound ν μ (2 * m + 5 / 2) δ₀ t (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * θk k y)
      (μ ^ (-(1 / 2 : ℝ)) * nonzeroThetaDissipation D ν μ m δ₀ t θk) ∧
    ExpModeBound ν μ (2 * m + 3 / 2) δ₀ t (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * θk k y)
      (μ ^ (-(1 / 2 : ℝ)) * nonzeroThetaDissipation D ν μ m δ₀ t θk) ∧
    ExpModeBound ν μ (2 * m + 2) δ₀ t (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * θk k y)
      (μ ^ (-(1 / 3 : ℝ)) * nonzeroThetaDissipation D ν μ m δ₀ t θk) ∧
    ExpModeBound ν μ (2 * m + 1 / 2) δ₀ t (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * dyFun (θk k) y)
      (μ ^ (-(1 / 2 : ℝ)) * nonzeroThetaDissipation D ν μ m δ₀ t θk) ∧
    ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * dyFun (θk k) y)
      (μ ^ (-(1 / 2 : ℝ)) * nonzeroThetaDissipation D ν μ m δ₀ t θk) := by
  have h1 := td_rpow ν δ₀ t hsumD 1 1 (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * θk k y)
    (fun _ ↦ yNormSq_nonneg _ _) fun k ↦ by
      rw [Real.rpow_one, one_mul]; exact pt_td_one_y_yNormSq hμ.le k.1 (θk k.1)
  have h2 := td_rpow ν δ₀ t hsumD (5 / 2 : ℝ) (μ ^ (-(1 / 2 : ℝ)))
    (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * θk k y) (fun _ ↦ yNormSq_nonneg _ _) fun k ↦
      pt_td_52_y_yNormSq hμ k.2 (θk k.1)
  have h4 := exp_tsum_holder_one_third (ν := ν) (μ := μ) (m := m) (α := 1) (β := 5 / 2)
    (δ₀ := δ₀) (t := t) (c₁ := 1) (c₂ := μ ^ (-(1 / 2 : ℝ)))
    (D := nonzeroThetaDissipation D ν μ m δ₀ t θk)
    (f := fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * θk k y)
    (fun k ↦ yNormSq_nonneg D fun y : ℝ ↦ (y : ℂ) * θk k.1 y)
    zero_le_one (by positivity) (nonzeroThetaDissipation_nonneg hμ.le θk) h1 h2
  have hc4 : (1 : ℝ) ^ (1 / 3 : ℝ) * (μ ^ (-(1 / 2 : ℝ))) ^ (2 / 3 : ℝ) = μ ^ (-(1 / 3 : ℝ)) := by
    rw [Real.one_rpow, one_mul, ← Real.rpow_mul hμ.le]; congr 1; norm_num
  rw [show (1 : ℝ) / 3 + 2 * (5 / 2 : ℝ) / 3 = 2 by norm_num, hc4] at h4
  have hpt_ydy : ∀ k : ℤ, |(k : ℝ)| ^ (1 / 2 : ℝ) *
      yNormSq D (fun y : ℝ ↦ (y : ℂ) * dyFun (θk k) y) ≤
      μ ^ (-(1 / 2 : ℝ)) * modeThetaDissipation D μ k (θk k) := fun k ↦ by
    refine le_neg_rpow_mul hμ (a := (1 / 2 : ℝ)) ?_
    rw [← mul_assoc]
    exact modeThetaDissipation_lower_weighted hμ.le (θk k)
  refine ⟨by simpa only [one_mul] using h1, h2, ?_, h4, ?_, ?_⟩
  · exact td_rpow ν δ₀ t hsumD (3 / 2 : ℝ) (μ ^ (-(1 / 2 : ℝ)))
      (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * θk k y) (fun _ ↦ yNormSq_nonneg _ _) fun k ↦
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast Int.one_le_abs k.2) (by norm_num : (3 / 2 : ℝ) ≤ 5 / 2))
          (yNormSq_nonneg _ _)).trans (pt_td_52_y_yNormSq hμ k.2 (θk k.1))
  · exact td_rpow ν δ₀ t hsumD (1 / 2 : ℝ) (μ ^ (-(1 / 2 : ℝ)))
      (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * dyFun (θk k) y) (fun _ ↦ yNormSq_nonneg _ _)
      fun k ↦ hpt_ydy k.1
  · simpa only [add_zero] using td_rpow ν δ₀ t hsumD 0 (μ ^ (-(1 / 2 : ℝ)))
      (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * dyFun (θk k) y) (fun _ ↦ yNormSq_nonneg _ _)
      fun k ↦ by
        rw [Real.rpow_zero, one_mul]
        exact (le_mul_of_one_le_left (yNormSq_nonneg _ _) (Real.one_le_rpow
          (by exact_mod_cast Int.one_le_abs k.2) (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans
          (hpt_ydy k.1)

theorem exp_tsum_nonzeroOmegaEnergy_bounds {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hν : 0 < ν) {ωk φk : ℤ → ℝ → ℂ} (hreg : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (ωk k))
    (hsumE : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)) :
    ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ yNormSq D (ωk k))
      (2 * nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m - 1 / 2) δ₀ t (fun k ↦ yNormSq D (dyFun (ωk k)))
      (4 * ν ^ (-(1 / 2 : ℝ)) * nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m + 1 / 2) δ₀ t (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * ωk k y)
      (ν ^ (1 / 2 : ℝ) * nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * ωk k y)
      (ν ^ (1 / 2 : ℝ) * nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [add_zero] using oe_rpow μ δ₀ t hsumE 0 2 (fun k ↦ yNormSq D (ωk k))
      (fun _ ↦ yNormSq_nonneg _ _) fun k ↦ by
        rw [Real.rpow_zero, one_mul]
        exact yNormSq_le_two_mul_modeOmegaEnergy_of_memLp hν k.2 (hreg k.1 k.2).memLp_y_g
          (hreg k.1 k.2).memLp_dy
  · rw [sub_eq_add_neg]
    exact oe_rpow μ δ₀ t hsumE (-(1 / 2 : ℝ)) (4 * ν ^ (-(1 / 2 : ℝ)))
      (fun k ↦ yNormSq D (dyFun (ωk k))) (fun _ ↦ yNormSq_nonneg _ _) fun k ↦
        yNormSq_dyFun_le_modeOmegaEnergy hν k.2 (hreg k.1 k.2).memLp_y_g (hreg k.1 k.2).memLp_dy
  · exact oe_rpow μ δ₀ t hsumE (1 / 2 : ℝ) (ν ^ (1 / 2 : ℝ))
      (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * ωk k y) (fun _ ↦ yNormSq_nonneg _ _) fun k ↦
        yNormSq_y_le_modeOmegaEnergy hν k.2 (hreg k.1 k.2).memLp_y_g (hreg k.1 k.2).memLp_dy
  · simpa only [add_zero] using oe_rpow μ δ₀ t hsumE 0 (ν ^ (1 / 2 : ℝ))
      (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * ωk k y) (fun _ ↦ yNormSq_nonneg _ _) fun k ↦ by
        rw [Real.rpow_zero, one_mul]
        exact (le_mul_of_one_le_left (yNormSq_nonneg _ _) (Real.one_le_rpow
          (by exact_mod_cast Int.one_le_abs k.2) (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans
          (yNormSq_y_le_modeOmegaEnergy hν k.2 (hreg k.1 k.2).memLp_y_g (hreg k.1 k.2).memLp_dy)

theorem exp_tsum_stream_le_nonzeroOmegaEnergy {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hν : 0 < ν) {ωk φk : ℤ → ℝ → ℂ} (hreg : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (ωk k))
    (hsumE : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)) :
    ExpModeBound ν μ (2 * m + 1 / 2) δ₀ t (fun k ↦ modeGradSq D k (φk k))
      (ν ^ (1 / 2 : ℝ) * nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ modeGradSq D k (φk k))
      (ν ^ (1 / 2 : ℝ) * nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m + 1 / 2) δ₀ t (fun k ↦ yNormSq D (dyFun (φk k)))
      (ν ^ (1 / 2 : ℝ) * nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m + 5 / 2) δ₀ t (fun k ↦ yNormSq D (φk k))
      (ν ^ (1 / 2 : ℝ) * nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m + 3 / 2) δ₀ t (fun k ↦ yNormSq D (φk k))
      (ν ^ (1 / 2 : ℝ) * nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk) := by
  have hpt_g : ∀ k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (1 / 2 : ℝ) * modeGradSq D k.1 (φk k.1) ≤
      ν ^ (1 / 2 : ℝ) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1) := fun k ↦
    abs_rpow_half_mul_modeGradSq_le_modeOmegaEnergy hν k.2 (hreg k.1 k.2).memLp_y_g
      (hreg k.1 k.2).memLp_dy
  have hpt_52 : ∀ k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (5 / 2 : ℝ) * yNormSq D (φk k.1) ≤
      ν ^ (1 / 2 : ℝ) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1) := fun k ↦ by
    have hk_pos : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
    have hmul : |(k.1 : ℝ)| ^ (5 / 2 : ℝ) * yNormSq D (φk k.1) ≤
        |(k.1 : ℝ)| ^ (1 / 2 : ℝ) * modeGradSq D k.1 (φk k.1) := by
      rw [show (5 / 2 : ℝ) = 1 / 2 + 2 by norm_num, Real.rpow_add hk_pos, Real.rpow_two, sq_abs,
        mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [modeGradSq_def]
      exact le_add_of_nonneg_of_le (yNormSq_nonneg D (dyFun (φk k.1))) le_rfl
    exact hmul.trans (hpt_g k)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact oe_rpow μ δ₀ t hsumE (1 / 2 : ℝ) (ν ^ (1 / 2 : ℝ)) (fun k ↦ modeGradSq D k (φk k))
      (fun k ↦ modeGradSq_nonneg D k (φk k)) hpt_g
  · simpa only [add_zero] using oe_rpow μ δ₀ t hsumE 0 (ν ^ (1 / 2 : ℝ))
      (fun k ↦ modeGradSq D k (φk k)) (fun k ↦ modeGradSq_nonneg D k (φk k)) fun k ↦ by
        rw [Real.rpow_zero, one_mul]
        exact (le_mul_of_one_le_left (modeGradSq_nonneg _ _ _) (Real.one_le_rpow
          (by exact_mod_cast Int.one_le_abs k.2) (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans (hpt_g k)
  · exact oe_rpow μ δ₀ t hsumE (1 / 2 : ℝ) (ν ^ (1 / 2 : ℝ)) (fun k ↦ yNormSq D (dyFun (φk k)))
      (fun _ ↦ yNormSq_nonneg _ _) fun k ↦ by
        have hle : yNormSq D (dyFun (φk k.1)) ≤ modeGradSq D k.1 (φk k.1) := by
          rw [modeGradSq_def]
          exact le_add_of_le_of_nonneg le_rfl (mul_nonneg (sq_nonneg _) (yNormSq_nonneg D _))
        exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans (hpt_g k)
  · exact oe_rpow μ δ₀ t hsumE (5 / 2 : ℝ) (ν ^ (1 / 2 : ℝ)) (fun k ↦ yNormSq D (φk k))
      (fun _ ↦ yNormSq_nonneg _ _) hpt_52
  · exact oe_rpow μ δ₀ t hsumE (3 / 2 : ℝ) (ν ^ (1 / 2 : ℝ)) (fun k ↦ yNormSq D (φk k))
      (fun _ ↦ yNormSq_nonneg _ _) fun k ↦
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast Int.one_le_abs k.2) (by norm_num : (3 / 2 : ℝ) ≤ 5 / 2))
          (yNormSq_nonneg _ _)).trans (hpt_52 k)

theorem exp_tsum_omega_le_nonzeroOmegaDissipation {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hν : 0 < ν) {ωk φk : ℤ → ℝ → ℂ} (hsumD : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) :
    ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ yNormSq D (ωk k))
      (ν ^ (-(1 / 2 : ℝ)) * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m + 1 / 2) δ₀ t (fun k ↦ yNormSq D (ωk k))
      (ν ^ (-(1 / 2 : ℝ)) * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m + 1) δ₀ t (fun k ↦ yNormSq D (ωk k))
      (ν ^ (-(2 / 3 : ℝ)) * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m + 3 / 2) δ₀ t (fun k ↦ yNormSq D (ωk k))
      (ν ^ (-(5 / 6 : ℝ)) * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m + 2) δ₀ t (fun k ↦ yNormSq D (ωk k))
      (ν⁻¹ * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) := by
  obtain ⟨hs, hle⟩ :=
    nonzeroThetaDissipation_swap_le_nonzeroOmegaDissipation (μ := μ) (δ₀ := δ₀) (t := t) hν.le hsumD
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    exp_tsum_theta_le_nonzeroThetaDissipation (ν := μ) (δ₀ := δ₀) (t := t) hν hs
  exact ⟨scale_le (by positivity) hle (expModeBound_comm h1),
    scale_le (by positivity) hle (expModeBound_comm h2),
    scale_le (by positivity) hle (expModeBound_comm h3),
    scale_le (by positivity) hle (expModeBound_comm h4),
    scale_le (inv_nonneg.mpr hν.le) hle (expModeBound_comm h5)⟩

theorem exp_tsum_dy_omega_le_nonzeroOmegaDissipation {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hν : 0 < ν) {ωk φk : ℤ → ℝ → ℂ} (hsumD : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) :
    ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ yNormSq D (dyFun (ωk k)))
      (ν⁻¹ * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m + 3 / 2) δ₀ t (fun k ↦ yNormSq D (dyFun (ωk k)))
      (ν ^ (-(3 / 2 : ℝ)) * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m - 1 / 2) δ₀ t (fun k ↦ yNormSq D (dyyFun (ωk k)))
      (ν ^ (-(3 / 2 : ℝ)) * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) := by
  obtain ⟨hs, hle⟩ :=
    nonzeroThetaDissipation_swap_le_nonzeroOmegaDissipation (μ := μ) (δ₀ := δ₀) (t := t) hν.le hsumD
  obtain ⟨h1, h2, h3⟩ :=
    exp_tsum_dy_theta_le_nonzeroThetaDissipation (ν := μ) (δ₀ := δ₀) (t := t) hν hs
  exact ⟨scale_le (inv_nonneg.mpr hν.le) hle (expModeBound_comm h1),
    scale_le (by positivity) hle (expModeBound_comm h2),
    scale_le (by positivity) hle (expModeBound_comm h3)⟩

theorem exp_tsum_y_omega_le_nonzeroOmegaDissipation {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hν : 0 < ν) {ωk φk : ℤ → ℝ → ℂ} (hsumD : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) :
    ExpModeBound ν μ (2 * m + 1) δ₀ t (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * ωk k y)
      (nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m + 5 / 2) δ₀ t (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * ωk k y)
      (ν ^ (-(1 / 2 : ℝ)) * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m + 3 / 2) δ₀ t (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * ωk k y)
      (ν ^ (-(1 / 2 : ℝ)) * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m + 2) δ₀ t (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * ωk k y)
      (ν ^ (-(1 / 3 : ℝ)) * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m + 1 / 2) δ₀ t
      (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * dyFun (ωk k) y)
      (ν ^ (-(1 / 2 : ℝ)) * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m) δ₀ t
      (fun k ↦ yNormSq D fun y : ℝ ↦ (y : ℂ) * dyFun (ωk k) y)
      (ν ^ (-(1 / 2 : ℝ)) * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) := by
  obtain ⟨hs, hle⟩ :=
    nonzeroThetaDissipation_swap_le_nonzeroOmegaDissipation (μ := μ) (δ₀ := δ₀) (t := t) hν.le hsumD
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    exp_tsum_y_theta_le_nonzeroThetaDissipation (ν := μ) (δ₀ := δ₀) (t := t) hν hs
  exact ⟨⟨(expModeBound_comm h1).1, (expModeBound_comm h1).2.trans hle⟩,
    scale_le (by positivity) hle (expModeBound_comm h2),
    scale_le (by positivity) hle (expModeBound_comm h3),
    scale_le (by positivity) hle (expModeBound_comm h4),
    scale_le (by positivity) hle (expModeBound_comm h5),
    scale_le (by positivity) hle (expModeBound_comm h6)⟩

theorem exp_tsum_stream_le_nonzeroOmegaDissipation {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hν : 0 ≤ ν) {ωk φk : ℤ → ℝ → ℂ} (hsumD : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) :
    ExpModeBound ν μ (2 * m + 1) δ₀ t (fun k ↦ modeGradSq D k (φk k))
      (nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m + 1) δ₀ t (fun k ↦ yNormSq D (dyFun (φk k)))
      (nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m + 3) δ₀ t (fun k ↦ yNormSq D (φk k))
      (nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) := by
  have hpt : ∀ k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| * modeGradSq D k.1 (φk k.1) ≤
      modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1) := fun k ↦
    modeOmegaDissipation_lower_phi (D := D) (k := k.1) hν (ωk k.1) (φk k.1)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_mul] using od_rpow μ δ₀ t hsumD 1 1 (fun k ↦ modeGradSq D k (φk k))
      (fun k ↦ modeGradSq_nonneg D k (φk k)) fun k ↦ by rw [Real.rpow_one, one_mul]; exact hpt k
  · simpa only [one_mul] using od_rpow μ δ₀ t hsumD 1 1 (fun k ↦ yNormSq D (dyFun (φk k)))
      (fun _ ↦ yNormSq_nonneg _ _) fun k ↦ by
        rw [Real.rpow_one, one_mul]
        have hle : yNormSq D (dyFun (φk k.1)) ≤ modeGradSq D k.1 (φk k.1) := by
          rw [modeGradSq_def]
          exact le_add_of_le_of_nonneg le_rfl (mul_nonneg (sq_nonneg _) (yNormSq_nonneg D _))
        exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans (hpt k)
  · simpa only [one_mul] using od_rpow μ δ₀ t hsumD 3 1 (fun k ↦ yNormSq D (φk k))
      (fun _ ↦ yNormSq_nonneg _ _) fun k ↦ by
        rw [one_mul, show (3 : ℝ) = 1 + 2 by norm_num,
          Real.rpow_add (abs_pos.mpr (Int.cast_ne_zero.mpr k.2)), Real.rpow_one, Real.rpow_two,
          sq_abs, mul_assoc]
        refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans (hpt k)
        rw [modeGradSq_def]
        exact le_add_of_nonneg_of_le (yNormSq_nonneg D (dyFun (φk k.1))) le_rfl

end Papers.arxiv_2610_07598
