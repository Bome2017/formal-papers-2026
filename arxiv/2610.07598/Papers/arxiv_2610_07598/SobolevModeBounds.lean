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

public import Papers.arxiv_2610_07598.ModeEnergyBounds

/-!
# Exponentially Weighted `L^∞(D)` and `ℓ¹` Mode Series Bounds (`\eqref{psi}`)

Streamfunction `L^∞(D)` bounds `\eqref{psi}` and discrete `ℓ¹` Sobolev embeddings (`m > 1 / 2`)
for `θ_k`, `ω_k`, `φ_k`, `∂_y φ_k`, `y ∂_y φ_k`, and `y θ_k / y ω_k` for Nangao Zhang, *Stability
threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations* (`arXiv:2610.07598`,
`arXiv:2610.07598v1`), under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2610.07598v1`, Section 4 (`\eqref{psi}`, `\eqref{i521}`).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Filter Complex

private theorem rpow_sq_eq {x p : ℝ} (hx : 0 ≤ x) : (x ^ p) ^ 2 = x ^ (2 * p) := by
  rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hx, mul_comm]

private theorem l1_of_rpow_l2 (ν μ δ₀ t α β c B : ℝ) {m : ℝ} (hm : 1 / 2 < m) (hc : 0 ≤ c)
    (hαβ : 2 * β = α) {g : ℤ → ℝ} (hg : ∀ k : ℤ, 0 ≤ g k)
    (h : ExpModeBound ν μ (2 * m + α) δ₀ t (fun k ↦ g k ^ 2) (c ^ 2 * B)) :
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| ^ β * g k) (pSeriesConst m * c * Real.sqrt B) := by
  have heq : (fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * (|(k.1 : ℝ)| ^ β * g k.1) ^ 2) =
      fun k ↦ |(k.1 : ℝ)| ^ (2 * m + α) * g k.1 ^ 2 := funext fun k ↦ by
    have hk_pos : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
    rw [mul_pow, rpow_sq_eq hk_pos.le, ← mul_assoc, ← Real.rpow_add hk_pos, hαβ]
  have hsq : ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ (|(k : ℝ)| ^ β * g k) ^ 2) (c ^ 2 * B) :=
    ⟨by rw [heq]; exact h.1, by rw [heq]; exact h.2⟩
  refine (exp_tsum_l1_of_bound hm (fun k ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hg k))
    hsq).imp id fun hle ↦ hle.trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]; ring

private theorem l1_of_l2 (ν μ δ₀ t c B : ℝ) {m : ℝ} (hm : 1 / 2 < m) (hc : 0 ≤ c) {g : ℤ → ℝ}
    (hg : ∀ k : ℤ, 0 ≤ g k) (h : ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ g k ^ 2) (c ^ 2 * B)) :
    ExpL1Bound ν μ δ₀ t g (pSeriesConst m * c * Real.sqrt B) := by
  simpa using l1_of_rpow_l2 ν μ δ₀ t 0 0 c B hm hc (by ring) hg (by simpa using h)

private theorem l1_of_one_l2 (ν μ δ₀ t c B : ℝ) {m : ℝ} (hm : 1 / 2 < m) (hc : 0 ≤ c)
    {g : ℤ → ℝ} (hg : ∀ k : ℤ, 0 ≤ g k)
    (h : ExpModeBound ν μ (2 * m + 2) δ₀ t (fun k ↦ g k ^ 2) (c ^ 2 * B)) :
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| * g k) (pSeriesConst m * c * Real.sqrt B) := by
  simpa using l1_of_rpow_l2 ν μ δ₀ t 2 1 c B hm hc (by norm_num) hg h

private theorem l1_of_yNormSq {D : VerticalDomain} (ν μ δ₀ t c B : ℝ) {m : ℝ}
    (hm : 1 / 2 < m) (hc : 0 ≤ c) (g : ℤ → ℝ → ℂ)
    (h : ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ yNormSq D (g k)) (c ^ 2 * B)) :
    ExpL1Bound ν μ δ₀ t (fun k ↦ yNorm D (g k)) (pSeriesConst m * c * Real.sqrt B) :=
  l1_of_l2 ν μ δ₀ t c B hm hc (fun k ↦ yNorm_nonneg D (g k))
    ⟨by simp_rw [sq_yNorm]; exact h.1, by simp_rw [sq_yNorm]; exact h.2⟩

private theorem l1_of_rpow_yNormSq {D : VerticalDomain} (ν μ δ₀ t α β c B : ℝ) {m : ℝ}
    (hm : 1 / 2 < m) (hc : 0 ≤ c) (hαβ : 2 * β = α) (g : ℤ → ℝ → ℂ)
    (h : ExpModeBound ν μ (2 * m + α) δ₀ t (fun k ↦ yNormSq D (g k)) (c ^ 2 * B)) :
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| ^ β * yNorm D (g k))
      (pSeriesConst m * c * Real.sqrt B) :=
  l1_of_rpow_l2 ν μ δ₀ t α β c B hm hc hαβ (fun k ↦ yNorm_nonneg D (g k))
    ⟨by simp_rw [sq_yNorm]; exact h.1, by simp_rw [sq_yNorm]; exact h.2⟩

private theorem scale_l1 {S : Prop} {A C D₁ D₂ : ℝ} (hC : 0 ≤ C) (hD : D₁ ≤ D₂)
    (h : S ∧ A ≤ C * D₁) : S ∧ A ≤ C * D₂ := ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left hD hC)⟩

/-- `\eqref{psi}` (`L850–L854`): `e^{2δ₀ κ^{1/2} t} ∑ |k|^{2m+2} ‖φ_k‖_{L^∞}² ≤ 𝒟_{ω,≠}`. -/
theorem exp_tsum_ySupNorm_sq_stream_le {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hν : 0 ≤ ν) {ωk φk : ℤ → ℝ → ℂ} (hregφ : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (φk k))
    (hsumD : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) :
    ExpModeBound ν μ (2 * m + 2) δ₀ t (fun k ↦ ySupNorm D (φk k) ^ 2)
      (nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) := by
  rw [nonzeroOmegaDissipation_def]
  simpa only [one_mul] using exp_tsum_rpow_le_of_pointwise (ν := ν) (μ := μ) (m := m) (α := 2)
    (δ₀ := δ₀) (t := t) (c := 1) (f := fun k ↦ ySupNorm D (φk k) ^ 2)
    (g := fun k ↦ modeOmegaDissipation D ν k (ωk k) (φk k)) (fun k ↦ ⟨sq_nonneg _, by
      rw [one_mul, Real.rpow_two, show |(k.1 : ℝ)| ^ 2 * ySupNorm D (φk k.1) ^ 2 =
        |(k.1 : ℝ)| * (|(k.1 : ℝ)| * ySupNorm D (φk k.1) ^ 2) by ring]
      have h1 : |(k.1 : ℝ)| * (|(k.1 : ℝ)| * ySupNorm D (φk k.1) ^ 2) ≤
          |(k.1 : ℝ)| * ((1 / 2 : ℝ) * modeGradSq D k.1 (φk k.1)) :=
        mul_le_mul_of_nonneg_left
          (abs_mul_ySupNorm_sq_le_half_modeGradSq (k := k.1) (hregφ k.1 k.2)) (abs_nonneg _)
      have h2 : |(k.1 : ℝ)| * ((1 / 2 : ℝ) * modeGradSq D k.1 (φk k.1)) ≤
          |(k.1 : ℝ)| * modeGradSq D k.1 (φk k.1) := by
        rw [← mul_assoc, mul_comm |(k.1 : ℝ)| (1 / 2 : ℝ), mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (modeGradSq_nonneg D _ _))
          (by norm_num)
      exact h1.trans (h2.trans (modeOmegaDissipation_lower_phi hν (ωk k.1) (φk k.1)))⟩) hsumD

theorem exp_tsum_ySupNorm_sq_stream_energy_bounds {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hν : 0 < ν) {ωk φk : ℤ → ℝ → ℂ} (hregω : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (ωk k))
    (hregφ : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (φk k))
    (hlap : ∀ k : ℤ, k ≠ 0 → ∀ y ∈ D.domainSet, modeLap k (φk k) y = ωk k y)
    (hsumE : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)) :
    ExpModeBound ν μ (2 * m + 3 / 2) δ₀ t (fun k ↦ ySupNorm D (φk k) ^ 2)
      ((1 / 2 : ℝ) * ν ^ (1 / 2 : ℝ) * nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m + 1) δ₀ t (fun k ↦ ySupNorm D (dyFun (φk k)) ^ 2)
      (4 * nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ ySupNorm D (dyFun (φk k)) ^ 2)
      (2 * Real.sqrt 2 * ν ^ (1 / 4 : ℝ) * nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m + 1 / 2) δ₀ t
      (fun k ↦ ySupNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (φk k) y) ^ 2)
      (32 * ν ^ (1 / 2 : ℝ) * nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m) δ₀ t
      (fun k ↦ ySupNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (φk k) y) ^ 2)
      (32 * ν ^ (1 / 2 : ℝ) * nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk) := by
  have hpt4 : ∀ k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (1 / 2 : ℝ) * ySupNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (φk k.1) y) ^ 2 ≤
        32 * ν ^ (1 / 2 : ℝ) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1) := fun k ↦ by
    have hsup := mul_le_mul_of_nonneg_left (ySupNorm_sq_y_dyFun_le_of_modeLap k.2 (hregφ k.1 k.2)
      (hregω k.1 k.2).memLp_y_g (hlap k.1 k.2)) (by positivity : 0 ≤ |(k.1 : ℝ)| ^ (1 / 2 : ℝ))
    have hy := yNormSq_y_le_modeOmegaEnergy hν k.2 (hregω k.1 k.2).memLp_y_g
      (hregω k.1 k.2).memLp_dy (φ := φk k.1)
    have hg := abs_rpow_half_mul_modeGradSq_le_modeOmegaEnergy hν k.2 (hregω k.1 k.2).memLp_y_g
      (hregω k.1 k.2).memLp_dy (φ := φk k.1)
    calc |(k.1 : ℝ)| ^ (1 / 2 : ℝ) * ySupNorm D (fun y ↦ (y : ℂ) * dyFun (φk k.1) y) ^ 2
        ≤ 16 * (|(k.1 : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D (fun y ↦ (y : ℂ) * ωk k.1 y) +
            |(k.1 : ℝ)| ^ (1 / 2 : ℝ) * modeGradSq D k.1 (φk k.1)) := hsup.trans_eq (by ring)
      _ ≤ 16 * (ν ^ (1 / 2 : ℝ) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1) +
            ν ^ (1 / 2 : ℝ) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)) :=
          mul_le_mul_of_nonneg_left (add_le_add hy hg) (by norm_num)
      _ = _ := by ring
  have hoe : ∀ (α c : ℝ) (u : ℤ → ℝ), (∀ k, 0 ≤ u k) →
      (∀ k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ α * u k.1 ≤ c * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)) →
      ExpModeBound ν μ (2 * m + α) δ₀ t u (c * nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk) := by
    intro α c u hnn hpt
    rw [nonzeroOmegaEnergy_def]
    exact exp_tsum_rpow_le_of_pointwise (m := m) (g := fun k ↦ modeOmegaEnergy D ν k (ωk k) (φk k))
      (fun k ↦ ⟨hnn k.1, hpt k⟩) hsumE
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hoe (3 / 2) ((1 / 2 : ℝ) * ν ^ (1 / 2 : ℝ)) (fun k ↦ ySupNorm D (φk k) ^ 2)
      (fun _ ↦ sq_nonneg _) fun k ↦ by
        have hk_pos : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
        have h1 := mul_le_mul_of_nonneg_left
          (abs_mul_ySupNorm_sq_le_half_modeGradSq (k := k.1) (hregφ k.1 k.2))
          (by positivity : 0 ≤ |(k.1 : ℝ)| ^ (1 / 2 : ℝ))
        have hg := abs_rpow_half_mul_modeGradSq_le_modeOmegaEnergy hν k.2 (hregω k.1 k.2).memLp_y_g
          (hregω k.1 k.2).memLp_dy (φ := φk k.1)
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hk_pos, Real.rpow_one]
        calc |(k.1 : ℝ)| ^ (1 / 2 : ℝ) * |(k.1 : ℝ)| * ySupNorm D (φk k.1) ^ 2
            = |(k.1 : ℝ)| ^ (1 / 2 : ℝ) * (|(k.1 : ℝ)| * ySupNorm D (φk k.1) ^ 2) := by ring
          _ ≤ (1 / 2 : ℝ) * (|(k.1 : ℝ)| ^ (1 / 2 : ℝ) * modeGradSq D k.1 (φk k.1)) :=
              h1.trans_eq (by ring)
          _ ≤ (1 / 2 : ℝ) * (ν ^ (1 / 2 : ℝ) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)) :=
              mul_le_mul_of_nonneg_left hg (by norm_num)
          _ = _ := by ring
  · exact hoe 1 4 (fun k ↦ ySupNorm D (dyFun (φk k)) ^ 2) (fun _ ↦ sq_nonneg _) fun k ↦ by
      rw [Real.rpow_one]
      have h1 := ySupNorm_sq_dyFun_le_of_modeLap (hregφ k.1 k.2) (hlap k.1 k.2)
      have h2 := yNormSq_le_two_mul_modeOmegaEnergy_of_memLp hν k.2 (hregω k.1 k.2).memLp_y_g
        (hregω k.1 k.2).memLp_dy (φ := φk k.1)
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two)).trans_eq (by ring)
  · have r3 := hoe 0 (2 * Real.sqrt 2 * ν ^ (1 / 4 : ℝ)) (fun k ↦ ySupNorm D (dyFun (φk k)) ^ 2)
        (fun _ ↦ sq_nonneg _) fun k ↦ by
      rw [Real.rpow_zero, one_mul]
      set E := modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)
      have hE : 0 ≤ E := modeOmegaEnergy_nonneg hν k.2 (hregω k.1 k.2).memLp_y_g
        (hregω k.1 k.2).memLp_dy
      have hg : modeGradSq D k.1 (φk k.1) ≤ ν ^ (1 / 2 : ℝ) * E :=
        (le_mul_of_one_le_left (modeGradSq_nonneg _ _ _) (Real.one_le_rpow
          (by exact_mod_cast Int.one_le_abs k.2) (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans
          (abs_rpow_half_mul_modeGradSq_le_modeOmegaEnergy hν k.2 (hregω k.1 k.2).memLp_y_g
            (hregω k.1 k.2).memLp_dy)
      have hdy : yNorm D (dyFun (φk k.1)) ≤ ν ^ (1 / 4 : ℝ) * Real.sqrt E := by
        refine (yNorm_dyFun_le_sqrt_modeGradSq D k.1 (φk k.1)).trans
          ((Real.sqrt_le_sqrt hg).trans_eq ?_)
        rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (ν ^ (1 / 2 : ℝ)),
          ← Real.rpow_mul hν.le, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num]
      have hdyy : yNorm D (dyyFun (φk k.1)) ≤ Real.sqrt 2 * Real.sqrt E := by
        refine (yNorm_dyyFun_le_of_modeLap (hregφ k.1 k.2) (hlap k.1 k.2)).trans ?_
        rw [yNorm_def]; exact (Real.sqrt_le_sqrt (yNormSq_le_two_mul_modeOmegaEnergy_of_memLp hν
          k.2 (hregω k.1 k.2).memLp_y_g (hregω k.1 k.2).memLp_dy)).trans_eq
          (Real.sqrt_mul zero_le_two E)
      calc ySupNorm D (dyFun (φk k.1)) ^ 2
          ≤ 2 * yNorm D (dyFun (φk k.1)) * yNorm D (dyyFun (φk k.1)) :=
            ySupNorm_sq_dyFun_φ_le (hregφ k.1 k.2)
        _ ≤ 2 * (ν ^ (1 / 4 : ℝ) * Real.sqrt E) * (Real.sqrt 2 * Real.sqrt E) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdy zero_le_two) hdyy (yNorm_nonneg _ _)
              (by positivity)
        _ = 2 * Real.sqrt 2 * ν ^ (1 / 4 : ℝ) * (Real.sqrt E * Real.sqrt E) := by ring
        _ = 2 * Real.sqrt 2 * ν ^ (1 / 4 : ℝ) * E := by rw [Real.mul_self_sqrt hE]
    rwa [add_zero] at r3
  · exact hoe (1 / 2) (32 * ν ^ (1 / 2 : ℝ))
      (fun k ↦ ySupNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (φk k) y) ^ 2)
      (fun _ ↦ sq_nonneg _) hpt4
  · have r5 := hoe 0 (32 * ν ^ (1 / 2 : ℝ))
        (fun k ↦ ySupNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (φk k) y) ^ 2)
        (fun _ ↦ sq_nonneg _) fun k ↦ by
      rw [Real.rpow_zero, one_mul]
      exact (le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow
        (by exact_mod_cast Int.one_le_abs k.2) (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans (hpt4 k)
    rwa [add_zero] at r5

theorem exp_tsum_ySupNorm_sq_stream_dissipation_bounds {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hν : 0 < ν) {ωk φk : ℤ → ℝ → ℂ} (hregω : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (ωk k))
    (hregφ : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (φk k))
    (hlap : ∀ k : ℤ, k ≠ 0 → ∀ y ∈ D.domainSet, modeLap k (φk k) y = ωk k y)
    (hsumD : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) :
    ExpModeBound ν μ (2 * m + 3 / 2) δ₀ t (fun k ↦ ySupNorm D (dyFun (φk k)) ^ 2)
      (2 * ν ^ (-(1 / 2 : ℝ)) * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m + 1) δ₀ t (fun k ↦ ySupNorm D (dyFun (φk k)) ^ 2)
      (2 * ν ^ (-(1 / 2 : ℝ)) * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ ySupNorm D (dyFun (φk k)) ^ 2)
      (2 * ν ^ (-(1 / 2 : ℝ)) * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) ∧
    ExpModeBound ν μ (2 * m + 1) δ₀ t
      (fun k ↦ ySupNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (φk k) y) ^ 2)
      (32 * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) := by
  have hpt1 : ∀ k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (3 / 2 : ℝ) * ySupNorm D (dyFun (φk k.1)) ^ 2 ≤
        2 * ν ^ (-(1 / 2 : ℝ)) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1) := fun k ↦ by
    have hk_pos : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
    have h1 := mul_le_mul_of_nonneg_left
      (ySupNorm_sq_dyFun_le_of_modeLap (hregφ k.1 k.2) (hlap k.1 k.2))
      (by positivity : 0 ≤ |(k.1 : ℝ)| ^ (1 / 2 : ℝ))
    have h2 := (pt_td_half_yNormSq (D := D) hν k.1 (ωk k.1)).trans
      (mul_le_mul_of_nonneg_left (modeThetaDissipation_le_modeOmegaDissipation (D := D) k.1
        (ωk k.1) (φk k.1)) (by positivity))
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hk_pos, Real.rpow_one]
    calc |(k.1 : ℝ)| ^ (1 / 2 : ℝ) * |(k.1 : ℝ)| * ySupNorm D (dyFun (φk k.1)) ^ 2
        = |(k.1 : ℝ)| ^ (1 / 2 : ℝ) * (|(k.1 : ℝ)| * ySupNorm D (dyFun (φk k.1)) ^ 2) := by ring
      _ ≤ 2 * (|(k.1 : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D (ωk k.1)) := h1.trans_eq (by ring)
      _ ≤ 2 * (ν ^ (-(1 / 2 : ℝ)) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) :=
          mul_le_mul_of_nonneg_left h2 zero_le_two
      _ = _ := by ring
  have hpt2 : ∀ k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| * ySupNorm D (dyFun (φk k.1)) ^ 2 ≤
        2 * ν ^ (-(1 / 2 : ℝ)) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1) := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ |(k.1 : ℝ)| := by exact_mod_cast Int.one_le_abs k.2
    have hle := Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    rw [Real.rpow_one] at hle
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans (hpt1 k)
  have hod : ∀ (α c : ℝ) (u : ℤ → ℝ), (∀ k, 0 ≤ u k) →
      (∀ k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ α * u k.1 ≤ c * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) →
      ExpModeBound ν μ (2 * m + α) δ₀ t u (c * nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk) := by
    intro α c u hnn hpt
    rw [nonzeroOmegaDissipation_def]
    exact exp_tsum_rpow_le_of_pointwise (m := m)
      (g := fun k ↦ modeOmegaDissipation D ν k (ωk k) (φk k)) (fun k ↦ ⟨hnn k.1, hpt k⟩) hsumD
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hod (3 / 2) (2 * ν ^ (-(1 / 2 : ℝ))) (fun k ↦ ySupNorm D (dyFun (φk k)) ^ 2)
      (fun _ ↦ sq_nonneg _) hpt1
  · exact hod 1 (2 * ν ^ (-(1 / 2 : ℝ))) (fun k ↦ ySupNorm D (dyFun (φk k)) ^ 2)
      (fun _ ↦ sq_nonneg _) fun k ↦ by rw [Real.rpow_one]; exact hpt2 k
  · have r3 := hod 0 (2 * ν ^ (-(1 / 2 : ℝ))) (fun k ↦ ySupNorm D (dyFun (φk k)) ^ 2)
        (fun _ ↦ sq_nonneg _) fun k ↦ by
      rw [Real.rpow_zero, one_mul]
      exact (le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast Int.one_le_abs k.2)).trans
        (hpt2 k)
    rwa [add_zero] at r3
  · exact hod 1 32 (fun k ↦ ySupNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (φk k) y) ^ 2)
      (fun _ ↦ sq_nonneg _) fun k ↦ by
      rw [Real.rpow_one]
      have hsup : |(k.1 : ℝ)| * ySupNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun (φk k.1) y) ^ 2 ≤
          16 * (|(k.1 : ℝ)| * yNormSq D (fun y : ℝ ↦ (y : ℂ) * ωk k.1 y) +
            |(k.1 : ℝ)| * modeGradSq D k.1 (φk k.1)) :=
        (mul_le_mul_of_nonneg_left (ySupNorm_sq_y_dyFun_le_of_modeLap k.2
          (hregφ k.1 k.2) (hregω k.1 k.2).memLp_y_g (hlap k.1 k.2)) (abs_nonneg _)).trans_eq
          (by ring)
      calc |(k.1 : ℝ)| * ySupNorm D (fun y ↦ (y : ℂ) * dyFun (φk k.1) y) ^ 2
          ≤ 16 * (modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1) +
              modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) :=
            hsup.trans (mul_le_mul_of_nonneg_left (add_le_add
              (modeOmegaDissipation_lower_y_mul hν.le (ωk k.1) (φk k.1))
              (modeOmegaDissipation_lower_phi hν.le (ωk k.1) (φk k.1))) (by norm_num))
        _ = _ := by ring

theorem exp_tsum_l1_stream_energy_bounds {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hm : 1 / 2 < m) (hν : 0 < ν) {ωk φk : ℤ → ℝ → ℂ}
    (hregω : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (ωk k))
    (hregφ : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (φk k))
    (hlap : ∀ k : ℤ, k ≠ 0 → ∀ y ∈ D.domainSet, modeLap k (φk k) y = ωk k y)
    (hsumE : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)) :
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| ^ (3 / 4 : ℝ) * ySupNorm D (φk k))
      (pSeriesConst m * Real.sqrt (1 / 2) * ν ^ (1 / 4 : ℝ) *
        Real.sqrt (nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk)) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ ySupNorm D (dyFun (φk k)))
      (pSeriesConst m * (2 : ℝ) ^ (3 / 4 : ℝ) * ν ^ (1 / 8 : ℝ) *
        Real.sqrt (nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk)) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ ySupNorm D fun y : ℝ ↦ (y : ℂ) * dyFun (φk k) y)
      (pSeriesConst m * 4 * Real.sqrt 2 * ν ^ (1 / 4 : ℝ) *
        Real.sqrt (nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk)) := by
  obtain ⟨h1, _, h3, _, h5⟩ := exp_tsum_ySupNorm_sq_stream_energy_bounds
    (μ := μ) (δ₀ := δ₀) (t := t) hν hregω hregφ hlap hsumE
  have hc1 : (Real.sqrt (1 / 2) * ν ^ (1 / 4 : ℝ)) ^ 2 = (1 / 2 : ℝ) * ν ^ (1 / 2 : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), rpow_sq_eq hν.le]; norm_num
  have hc2 : ((2 : ℝ) ^ (3 / 4 : ℝ) * ν ^ (1 / 8 : ℝ)) ^ 2 = 2 * Real.sqrt 2 * ν ^ (1 / 4 : ℝ) := by
    rw [mul_pow, rpow_sq_eq two_pos.le, rpow_sq_eq hν.le,
      show 2 * (3 / 4 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]; norm_num
  have hc3 : (4 * Real.sqrt 2 * ν ^ (1 / 4 : ℝ)) ^ 2 = 32 * ν ^ (1 / 2 : ℝ) := by
    rw [mul_assoc (4 : ℝ), mul_pow, mul_pow, Real.sq_sqrt two_pos.le, rpow_sq_eq hν.le]
    norm_num; ring
  let E := nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk
  have r1 := l1_of_rpow_l2 ν μ δ₀ t (3 / 2) (3 / 4) (Real.sqrt (1 / 2) * ν ^ (1 / 4 : ℝ)) E
    hm (by positivity) (by norm_num) (fun k ↦ ySupNorm_nonneg D (φk k))
    ⟨h1.1, by rw [hc1]; exact h1.2⟩
  have r2 := l1_of_l2 ν μ δ₀ t ((2 : ℝ) ^ (3 / 4 : ℝ) * ν ^ (1 / 8 : ℝ)) E hm (by positivity)
    (fun k ↦ ySupNorm_nonneg D (dyFun (φk k))) ⟨h3.1, by rw [hc2]; exact h3.2⟩
  have r3 := l1_of_l2 ν μ δ₀ t (4 * Real.sqrt 2 * ν ^ (1 / 4 : ℝ)) E hm (by positivity)
    (fun k ↦ ySupNorm_nonneg D fun y : ℝ ↦ (y : ℂ) * dyFun (φk k) y)
    ⟨h5.1, by rw [hc3]; exact h5.2⟩
  exact ⟨⟨r1.1, r1.2.trans_eq (by ring)⟩, ⟨r2.1, r2.2.trans_eq (by ring)⟩,
    ⟨r3.1, r3.2.trans_eq (by ring)⟩⟩

theorem exp_tsum_l1_stream_dissipation_bounds {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hm : 1 / 2 < m) (hν : 0 < ν) {ωk φk : ℤ → ℝ → ℂ}
    (hregω : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (ωk k))
    (hregφ : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (φk k))
    (hlap : ∀ k : ℤ, k ≠ 0 → ∀ y ∈ D.domainSet, modeLap k (φk k) y = ωk k y)
    (hsumD : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) :
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| * ySupNorm D (φk k))
      (pSeriesConst m * Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk)) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| ^ (3 / 4 : ℝ) * ySupNorm D (dyFun (φk k)))
      (pSeriesConst m * Real.sqrt 2 * ν ^ (-(1 / 4 : ℝ)) *
        Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk)) ∧
    ExpL1Bound ν μ δ₀ t
      (fun k ↦ |(k : ℝ)| ^ (1 / 2 : ℝ) * ySupNorm D fun y : ℝ ↦ (y : ℂ) * dyFun (φk k) y)
      (pSeriesConst m * 4 * Real.sqrt 2 *
        Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk)) := by
  have hpsi := exp_tsum_ySupNorm_sq_stream_le (μ := μ) (δ₀ := δ₀) (t := t) hν.le hregφ hsumD
  obtain ⟨hd1, _, _, hd4⟩ := exp_tsum_ySupNorm_sq_stream_dissipation_bounds
    (μ := μ) (δ₀ := δ₀) (t := t) hν hregω hregφ hlap hsumD
  have hc2 : (Real.sqrt 2 * ν ^ (-(1 / 4 : ℝ))) ^ 2 = 2 * ν ^ (-(1 / 2 : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt two_pos.le, rpow_sq_eq hν.le]; norm_num
  have hc3 : (4 * Real.sqrt 2) ^ 2 = (32 : ℝ) := by rw [mul_pow, Real.sq_sqrt two_pos.le]; norm_num
  let B := nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk
  have r1 := l1_of_one_l2 ν μ δ₀ t 1 B hm zero_le_one (fun k ↦ ySupNorm_nonneg D (φk k))
    ⟨hpsi.1, by rw [one_pow, one_mul]; exact hpsi.2⟩
  have r2 := l1_of_rpow_l2 ν μ δ₀ t (3 / 2) (3 / 4) (Real.sqrt 2 * ν ^ (-(1 / 4 : ℝ))) B hm
    (by positivity) (by norm_num) (fun k ↦ ySupNorm_nonneg D (dyFun (φk k)))
    ⟨hd1.1, by rw [hc2]; exact hd1.2⟩
  have r3 := l1_of_rpow_l2 ν μ δ₀ t 1 (1 / 2) (4 * Real.sqrt 2) B hm (by positivity)
    (by norm_num) (fun k ↦ ySupNorm_nonneg D fun y : ℝ ↦ (y : ℂ) * dyFun (φk k) y)
    ⟨hd4.1, by rw [hc3]; exact hd4.2⟩
  exact ⟨⟨r1.1, r1.2.trans_eq (by ring)⟩, ⟨r2.1, r2.2.trans_eq (by ring)⟩,
    ⟨r3.1, r3.2.trans_eq (by ring)⟩⟩

theorem exp_tsum_l1_theta_energy_bounds {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hm : 1 / 2 < m) (hμ : 0 < μ) {θk : ℤ → ℝ → ℂ}
    (hreg : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (θk k))
    (hsumE : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergy D μ k.1 (θk k.1)) :
    ExpL1Bound ν μ δ₀ t (fun k ↦ yNorm D (θk k))
      (pSeriesConst m * Real.sqrt 2 * Real.sqrt (nonzeroThetaEnergy D ν μ m δ₀ t θk)) ∧
    ExpL1Bound ν μ δ₀ t
      (fun k ↦ |(k : ℝ)| ^ (1 / 4 : ℝ) * yNorm D fun y : ℝ ↦ (y : ℂ) * θk k y)
      (pSeriesConst m * 32 * Real.sqrt 2 * μ ^ (1 / 4 : ℝ) *
        Real.sqrt (nonzeroThetaEnergy D ν μ m δ₀ t θk)) := by
  obtain ⟨h1, _, h3⟩ := exp_tsum_nonzeroThetaEnergy_bounds (ν := ν) (δ₀ := δ₀) (t := t)
    hμ hreg hsumE
  have hc2 : (32 * Real.sqrt 2 * μ ^ (1 / 4 : ℝ)) ^ 2 = (2 : ℝ) ^ 11 * μ ^ (1 / 2 : ℝ) := by
    rw [mul_assoc (32 : ℝ), mul_pow, mul_pow, Real.sq_sqrt two_pos.le, rpow_sq_eq hμ.le]
    norm_num; ring
  let B := nonzeroThetaEnergy D ν μ m δ₀ t θk
  have r1 := l1_of_yNormSq ν μ δ₀ t (Real.sqrt 2) B hm (Real.sqrt_nonneg 2) θk
    ⟨h1.1, by rw [Real.sq_sqrt two_pos.le]; exact h1.2⟩
  have r2 := l1_of_rpow_yNormSq ν μ δ₀ t (1 / 2) (1 / 4) (32 * Real.sqrt 2 * μ ^ (1 / 4 : ℝ)) B
    hm (by positivity) (by norm_num) (fun k y ↦ (y : ℂ) * θk k y) ⟨h3.1, by rw [hc2]; exact h3.2⟩
  exact ⟨r1, ⟨r2.1, r2.2.trans_eq (by ring)⟩⟩

theorem exp_tsum_l1_theta_dissipation_bounds {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hm : 1 / 2 < m) (hμ : 0 < μ) {θk : ℤ → ℝ → ℂ}
    (hsumD : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1 (θk k.1)) :
    ExpL1Bound ν μ δ₀ t (fun k ↦ yNorm D (θk k))
      (pSeriesConst m * μ ^ (-(1 / 4 : ℝ)) *
        Real.sqrt (nonzeroThetaDissipation D ν μ m δ₀ t θk)) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| ^ (1 / 4 : ℝ) * yNorm D (θk k))
      (pSeriesConst m * μ ^ (-(1 / 4 : ℝ)) *
        Real.sqrt (nonzeroThetaDissipation D ν μ m δ₀ t θk)) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| ^ (3 / 4 : ℝ) * yNorm D (θk k))
      (pSeriesConst m * μ ^ (-(5 / 12 : ℝ)) *
        Real.sqrt (nonzeroThetaDissipation D ν μ m δ₀ t θk)) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| * yNorm D (θk k))
      (pSeriesConst m * μ ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (nonzeroThetaDissipation D ν μ m δ₀ t θk)) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ yNorm D (dyFun (θk k)))
      (pSeriesConst m * μ ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (nonzeroThetaDissipation D ν μ m δ₀ t θk)) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| ^ (-(1 / 4 : ℝ)) * yNorm D (dyyFun (θk k)))
      (pSeriesConst m * μ ^ (-(3 / 4 : ℝ)) *
        Real.sqrt (nonzeroThetaDissipation D ν μ m δ₀ t θk)) ∧
    ExpL1Bound ν μ δ₀ t
      (fun k ↦ |(k : ℝ)| ^ (1 / 2 : ℝ) * yNorm D fun y : ℝ ↦ (y : ℂ) * θk k y)
      (pSeriesConst m * Real.sqrt (nonzeroThetaDissipation D ν μ m δ₀ t θk)) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ yNorm D fun y : ℝ ↦ (y : ℂ) * dyFun (θk k) y)
      (pSeriesConst m * μ ^ (-(1 / 4 : ℝ)) *
        Real.sqrt (nonzeroThetaDissipation D ν μ m δ₀ t θk)) := by
  obtain ⟨ht1, ht2, _, ht4, ht5⟩ := exp_tsum_theta_le_nonzeroThetaDissipation
    (ν := ν) (δ₀ := δ₀) (t := t) hμ hsumD
  obtain ⟨hd1, _, hd3⟩ := exp_tsum_dy_theta_le_nonzeroThetaDissipation
    (ν := ν) (δ₀ := δ₀) (t := t) hμ hsumD
  obtain ⟨hy1, _, _, _, _, hy5_0⟩ := exp_tsum_y_theta_le_nonzeroThetaDissipation
    (ν := ν) (δ₀ := δ₀) (t := t) hμ hsumD
  have hc_m14 : (μ ^ (-(1 / 4 : ℝ))) ^ 2 = μ ^ (-(1 / 2 : ℝ)) := by rw [rpow_sq_eq hμ.le]; norm_num
  have hc_m512 : (μ ^ (-(5 / 12 : ℝ))) ^ 2 = μ ^ (-(5 / 6 : ℝ)) := by
    rw [rpow_sq_eq hμ.le]; norm_num
  have hc_m12 : (μ ^ (-(1 / 2 : ℝ))) ^ 2 = μ⁻¹ := by
    rw [rpow_sq_eq hμ.le, show 2 * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hc_m34 : (μ ^ (-(3 / 4 : ℝ))) ^ 2 = μ ^ (-(3 / 2 : ℝ)) := by rw [rpow_sq_eq hμ.le]; norm_num
  let B := nonzeroThetaDissipation D ν μ m δ₀ t θk
  have r1 := l1_of_yNormSq ν μ δ₀ t (μ ^ (-(1 / 4 : ℝ))) B hm (by positivity) θk
    ⟨ht1.1, by rw [hc_m14]; exact ht1.2⟩
  have r2 := l1_of_rpow_yNormSq ν μ δ₀ t (1 / 2) (1 / 4) (μ ^ (-(1 / 4 : ℝ))) B hm
    (by positivity) (by norm_num) θk ⟨ht2.1, by rw [hc_m14]; exact ht2.2⟩
  have r3 := l1_of_rpow_yNormSq ν μ δ₀ t (3 / 2) (3 / 4) (μ ^ (-(5 / 12 : ℝ))) B hm
    (by positivity) (by norm_num) θk ⟨ht4.1, by rw [hc_m512]; exact ht4.2⟩
  have r4 := l1_of_one_l2 ν μ δ₀ t (μ ^ (-(1 / 2 : ℝ))) B hm (by positivity)
    (fun k ↦ yNorm_nonneg D (θk k))
    ⟨by simp_rw [sq_yNorm]; exact ht5.1, by simp_rw [sq_yNorm]; rw [hc_m12]; exact ht5.2⟩
  have r5 := l1_of_yNormSq ν μ δ₀ t (μ ^ (-(1 / 2 : ℝ))) B hm (by positivity) (fun k ↦ dyFun (θk k))
    ⟨hd1.1, by rw [hc_m12]; exact hd1.2⟩
  have r6 := l1_of_rpow_yNormSq ν μ δ₀ t (-(1 / 2)) (-(1 / 4)) (μ ^ (-(3 / 4 : ℝ))) B hm
    (by positivity) (by norm_num) (fun k ↦ dyyFun (θk k))
    ⟨by rw [← sub_eq_add_neg]; exact hd3.1, by rw [← sub_eq_add_neg, hc_m34]; exact hd3.2⟩
  have r7 := l1_of_rpow_yNormSq ν μ δ₀ t 1 (1 / 2) 1 B hm zero_le_one (by norm_num)
    (fun k y ↦ (y : ℂ) * θk k y) ⟨hy1.1, by rw [one_pow, one_mul]; exact hy1.2⟩
  have r8 := l1_of_yNormSq ν μ δ₀ t (μ ^ (-(1 / 4 : ℝ))) B hm (by positivity)
    (fun k y ↦ (y : ℂ) * dyFun (θk k) y) ⟨hy5_0.1, by rw [hc_m14]; exact hy5_0.2⟩
  exact ⟨r1, r2, r3, r4, r5, r6, ⟨r7.1, r7.2.trans_eq (by ring)⟩, r8⟩

theorem exp_tsum_l1_omega_energy_bounds {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hm : 1 / 2 < m) (hν : 0 < ν) {ωk φk : ℤ → ℝ → ℂ}
    (hreg : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (ωk k))
    (hsumE : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)) :
    ExpL1Bound ν μ δ₀ t (fun k ↦ yNorm D (ωk k))
      (pSeriesConst m * Real.sqrt 2 * Real.sqrt (nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk)) ∧
    ExpL1Bound ν μ δ₀ t
      (fun k ↦ |(k : ℝ)| ^ (1 / 4 : ℝ) * yNorm D fun y : ℝ ↦ (y : ℂ) * ωk k y)
      (pSeriesConst m * ν ^ (1 / 4 : ℝ) * Real.sqrt (nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk)) := by
  obtain ⟨h1, _, h3, _⟩ := exp_tsum_nonzeroOmegaEnergy_bounds (μ := μ) (δ₀ := δ₀) (t := t)
    hν hreg hsumE
  have hc : (ν ^ (1 / 4 : ℝ)) ^ 2 = ν ^ (1 / 2 : ℝ) := by rw [rpow_sq_eq hν.le]; norm_num
  let E := nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk
  have r1 := l1_of_yNormSq ν μ δ₀ t (Real.sqrt 2) E hm (Real.sqrt_nonneg 2) ωk
    ⟨h1.1, by rw [Real.sq_sqrt two_pos.le]; exact h1.2⟩
  have r2 := l1_of_rpow_yNormSq ν μ δ₀ t (1 / 2) (1 / 4) (ν ^ (1 / 4 : ℝ)) E hm (by positivity)
    (by norm_num) (fun k y ↦ (y : ℂ) * ωk k y) ⟨h3.1, by rw [hc]; exact h3.2⟩
  exact ⟨r1, r2⟩

theorem exp_tsum_l1_omega_dissipation_bounds {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hm : 1 / 2 < m) (hν : 0 < ν) {ωk φk : ℤ → ℝ → ℂ}
    (hsumD : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) :
    ExpL1Bound ν μ δ₀ t (fun k ↦ yNorm D (ωk k))
      (pSeriesConst m * ν ^ (-(1 / 4 : ℝ)) *
        Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk)) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| ^ (1 / 4 : ℝ) * yNorm D (ωk k))
      (pSeriesConst m * ν ^ (-(1 / 4 : ℝ)) *
        Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk)) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| ^ (3 / 4 : ℝ) * yNorm D (ωk k))
      (pSeriesConst m * ν ^ (-(5 / 12 : ℝ)) *
        Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk)) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| * yNorm D (ωk k))
      (pSeriesConst m * ν ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk)) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ yNorm D (dyFun (ωk k)))
      (pSeriesConst m * ν ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk)) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ |(k : ℝ)| ^ (-(1 / 4 : ℝ)) * yNorm D (dyyFun (ωk k)))
      (pSeriesConst m * ν ^ (-(3 / 4 : ℝ)) *
        Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk)) ∧
    ExpL1Bound ν μ δ₀ t
      (fun k ↦ |(k : ℝ)| ^ (1 / 2 : ℝ) * yNorm D fun y : ℝ ↦ (y : ℂ) * ωk k y)
      (pSeriesConst m * Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk)) ∧
    ExpL1Bound ν μ δ₀ t (fun k ↦ yNorm D fun y : ℝ ↦ (y : ℂ) * dyFun (ωk k) y)
      (pSeriesConst m * ν ^ (-(1 / 4 : ℝ)) *
        Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk)) := by
  obtain ⟨hs, hle⟩ :=
    nonzeroThetaDissipation_swap_le_nonzeroOmegaDissipation (μ := μ) (δ₀ := δ₀) (t := t) hν.le hsumD
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exp_tsum_l1_theta_dissipation_bounds (ν := μ) (δ₀ := δ₀) (t := t) hm hν hs
  have hsle := Real.sqrt_le_sqrt hle
  have hp := pSeriesConst_nonneg m
  exact ⟨scale_l1 (mul_nonneg hp (by positivity)) hsle (expL1Bound_comm h1),
    scale_l1 (mul_nonneg hp (by positivity)) hsle (expL1Bound_comm h2),
    scale_l1 (mul_nonneg hp (by positivity)) hsle (expL1Bound_comm h3),
    scale_l1 (mul_nonneg hp (by positivity)) hsle (expL1Bound_comm h4),
    scale_l1 (mul_nonneg hp (by positivity)) hsle (expL1Bound_comm h5),
    scale_l1 (mul_nonneg hp (by positivity)) hsle (expL1Bound_comm h6),
    scale_l1 hp hsle (expL1Bound_comm h7),
    scale_l1 (mul_nonneg hp (by positivity)) hsle (expL1Bound_comm h8)⟩

end Papers.arxiv_2610_07598
