module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianxi Ji, "Bridging Differential Privacy
   and Random Triangles", arXiv:2608.01412 (v1), https://arxiv.org/abs/2608.01412. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01412.HemisphereDiffeo

import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# Hemisphere Joint Density (Theorem 3.2) and PLRV Reconstruction (Corollary 2)

This module formalizes the exact joint probability density function $f(\theta, \phi)$ of the
hemisphere coordinates $(\theta, \phi) \in (0, 2\pi) \times (0, \pi/2)$ under isotropic Gaussian
noise $\mathbf{n} \sim \mathcal{N}(\mathbf{0}, \sigma^2 \mathbf{I}_M)$ for $M \ge 2$, together
with the exact reconstruction of the Gaussian privacy loss random variable (PLRV) and resolution
of the sign discrepancy in Corollary 2 of `arXiv:2608.01412v1`.

## Main declarations

- `hemisphereJointPDF`, `hemisphereJointPDF_pos`, `hemisphereJointPDF_nonneg`,
  `measurable_hemisphereJointPDF`, `hasLaw_hemisphereCoords`: exact joint Lebesgue density
  $f(\theta, \phi)$ on `(0, 2π) × (0, π/2)`.
- `hemispherePLRVPaperFormula`, `hemispherePLRVFormula`,
  `gaussianPLRVFormula_eq_hemispherePLRVFormula`,
  `ae_llr_gaussianMechanism_eq_hemispherePLRVFormula`, `hemispherePLRVPaperFormula_eq_neg`,
  `hemispherePLRVPaperFormula_ne_gaussianPLRVFormula_example`,
  `colGramNorm_longitude_fails_hemispherePLRV_example`:
  exact hemisphere PLRV identity, `MeasureTheory.llr` bridge, sign-error witness, and concrete
  witness that Proposition 2's column-space longitude fails Corollary 2 and Proposition 3.

## Source correspondence

From `arXiv:2608.01412v1`:

- Theorem `\label{thm:spherepdf}` (`sections/spheretool.tex`, Appendix `\label{app:proof-spherepdf}`
  in `sections/appendix.tex`): `hemisphereJointPDF`, `hasLaw_hemisphereCoords` (for the row-space
  map `noiseToHemisphere` used in `\label{app:proof-spherepdf}`).
- Corollary `\label{corollary:sphere-plrv}` (`sections/insights.tex`, Appendix
  `\label{app:sphere-plrv-proof}` in `sections/appendix.tex`): `hemispherePLRVPaperFormula`,
  `hemispherePLRVFormula`, `gaussianPLRVFormula_eq_hemispherePLRVFormula`,
  `ae_llr_gaussianMechanism_eq_hemispherePLRVFormula`,
  `hemispherePLRVPaperFormula_ne_gaussianPLRVFormula_example`,
  `colGramNorm_longitude_fails_hemispherePLRV_example`.

## Formalization Notes

1. In Corollary `\label{corollary:sphere-plrv}` (`sections/insights.tex`), the paper prints an
   extraneous leading minus sign, writing
   $-\frac{\sqrt{3}(\Delta_2 f)^2}{2\sigma^2}\cot\phi\sin\theta$ instead of
   $+\frac{\sqrt{3}(\Delta_2 f)^2}{2\sigma^2}\cot\phi\sin\theta$.
2. Theorem `\label{thm:spherepdf}` cites `\eqref{eq:long-lat}` (column-space `colGramNorm`), while
   Appendix `\label{app:proof-spherepdf}` pushes forward along `noiseToHemisphere` (`rowGramNorm`).
   `hasLaw_hemisphereCoords` and `gaussianPLRVFormula_eq_hemispherePLRVFormula` formalize the
   corrected row-space version, while `colGramNorm_longitude_fails_hemispherePLRV_example` shows
   Proposition 2's column-space longitude fails `hemispherePLRVFormula` and `hemisphereToNoise`;
   see `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Matrix MeasureTheory

namespace Papers.arxiv_2608_01412

/-! ### 1. Exact Joint Probability Density Function on the Hemisphere -/

section HemispherePDF

/-- Joint probability density function $f(\theta, \phi)$ of the hemisphere coordinates
$(\theta, \phi) \in (0, 2\pi) \times (0, \pi/2)$ under isotropic Gaussian noise of scale
$\sigma$. -/
noncomputable def hemisphereJointPDF (M : ℕ) (Δ σ θ φ : ℝ) : ℝ :=
  (1 / (Real.sqrt (2 * Real.pi) * 2 ^ (((M : ℝ) - 1) / 2 - 1) *
    Real.Gamma (((M : ℝ) - 1) / 2))) *
    (Real.sqrt 3 * Δ / (2 * σ)) ^ M *
    (Real.cos φ * (1 - Real.cos φ * Real.cos θ) ^ (M - 1) / Real.sin φ ^ (M + 1)) *
    Real.exp (-(Δ ^ 2 / (8 * σ ^ 2) * hemispherePhi θ φ))

/-- Unfolding formula for `hemisphereJointPDF`. -/
lemma hemisphereJointPDF_def (M : ℕ) (Δ σ θ φ : ℝ) :
    hemisphereJointPDF M Δ σ θ φ =
      (1 / (Real.sqrt (2 * Real.pi) * 2 ^ (((M : ℝ) - 1) / 2 - 1) *
        Real.Gamma (((M : ℝ) - 1) / 2))) *
        (Real.sqrt 3 * Δ / (2 * σ)) ^ M *
        (Real.cos φ * (1 - Real.cos φ * Real.cos θ) ^ (M - 1) / Real.sin φ ^ (M + 1)) *
        Real.exp (-(Δ ^ 2 / (8 * σ ^ 2) * hemispherePhi θ φ)) := by rfl

/-- `hemisphereJointPDF` is strictly positive on `hemisphereRect` when $M \ge 2$, $\Delta > 0$,
and $\sigma > 0$. -/
theorem hemisphereJointPDF_pos {M : ℕ} (hM : 2 ≤ M) {Δ σ : ℝ} (hΔ : 0 < Δ) (hσ : 0 < σ)
    {p : ℝ × ℝ} (hp : p ∈ hemisphereRect) :
    0 < hemisphereJointPDF M Δ σ p.1 p.2 := by
  rw [hemisphereRect_def] at hp
  rcases hp with ⟨_, ⟨hφ0, hφ2⟩⟩
  have hsin_φ : 0 < Real.sin p.2 :=
    Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hcos_φ_pos : 0 < Real.cos p.2 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ2⟩
  have hcos_φ_lt_one : Real.cos p.2 < 1 := by
    nlinarith [Real.cos_sq_add_sin_sq p.2, sq_pos_of_pos hsin_φ]
  have h1m_pos : 0 < 1 - Real.cos p.2 * Real.cos p.1 := by
    have hle : Real.cos p.2 * Real.cos p.1 ≤ Real.cos p.2 * 1 :=
      mul_le_mul_of_nonneg_left (Real.cos_le_one p.1) hcos_φ_pos.le
    linarith
  have hk_pos : 0 < ((M : ℝ) - 1) / 2 := by
    have hM' : (2 : ℝ) ≤ M := Nat.cast_le.mpr hM
    linarith
  have hgamma_pos : 0 < Real.Gamma (((M : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos hk_pos
  rw [hemisphereJointPDF_def]
  positivity

/-- `hemisphereJointPDF` is nonnegative on `hemisphereRect` when $M \ge 2$, $0 \le \Delta$, and
$0 < \sigma$. -/
theorem hemisphereJointPDF_nonneg {M : ℕ} (hM : 2 ≤ M) {Δ σ : ℝ} (hΔ : 0 ≤ Δ) (hσ : 0 < σ)
    {p : ℝ × ℝ} (hp : p ∈ hemisphereRect) :
    0 ≤ hemisphereJointPDF M Δ σ p.1 p.2 := by
  rcases hΔ.eq_or_lt with rfl | hΔ'
  · have hM_ne : M ≠ 0 := by omega
    rw [hemisphereJointPDF_def]
    simp [zero_pow hM_ne]
  · exact (hemisphereJointPDF_pos hM hΔ' hσ hp).le

/-- Measurability of `hemisphereJointPDF M Δ σ` on $\mathbb{R}^2$. -/
@[fun_prop]
theorem measurable_hemisphereJointPDF (M : ℕ) (Δ σ : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ hemisphereJointPDF M Δ σ p.1 p.2 := by
  simp only [hemisphereJointPDF_def, hemispherePhi_def]
  fun_prop

private noncomputable def noisePairPDF (M : ℕ) (σ a b : ℝ) : ℝ :=
  (1 / (Real.sqrt (2 * Real.pi) * 2 ^ (((M : ℝ) - 1) / 2 - 1) *
    Real.Gamma (((M : ℝ) - 1) / 2) * σ ^ M)) *
    b ^ (M - 2) * Real.exp (-(a ^ 2 + b ^ 2) / (2 * σ ^ 2))

private lemma hasLaw_noiseParallel_and_orthNorm {M : ℕ} (hM : 2 ≤ M)
    {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun n ↦ (noiseParallel v n, Real.sqrt (noiseOrthNormSq v n)))
      ((volume.restrict (Set.univ ×ˢ Set.Ioi 0)).withDensity
        fun z ↦ ENNReal.ofReal (noisePairPDF M σ z.1 z.2))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
        ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))) := by
  set P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
    ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
  obtain ⟨hlaw_par, hlaw_orth, hindep⟩ := hasLaw_noiseParallel_and_orthNormSq hM hv hσ
  have hmeas_par : Measurable (noiseParallel v) := measurable_noiseParallel v
  have hmeas_orth : Measurable (noiseOrthNormSq v) := measurable_noiseOrthNormSq v
  have hmeas_pair : Measurable fun n ↦ (noiseParallel v n, noiseOrthNormSq v n) :=
    hmeas_par.prodMk hmeas_orth
  let vσ : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hvσ_ne : vσ ≠ 0 := by
    intro h
    have h0 : (vσ : ℝ) = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
    exact (sq_pos_of_pos hσ).ne' h0
  set k : ℝ := (M : ℝ) - 1
  have hk_pos : 0 < k := by
    have hM' : (2 : ℝ) ≤ M := Nat.cast_le.mpr hM
    dsimp only [k]; linarith
  have hlaw_prod :
      P.map (fun n ↦ (noiseParallel v n, noiseOrthNormSq v n)) =
        (gaussianReal 0 vσ).prod
          ((TauCeti.Probability.chiSquaredMeasure k).map (fun u ↦ σ ^ 2 * u)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hmeas_par.aemeasurable hmeas_orth.aemeasurable).mp
      hindep, hlaw_par.map_eq, hlaw_orth.map_eq]
  have hae_ne_zero : ∀ᵐ q : ℝ × ℝ ∂volume, q.2 ≠ 0 := by
    rw [ae_iff]
    have hset : {q : ℝ × ℝ | ¬ q.2 ≠ 0} = Set.univ ×ˢ ({0} : Set ℝ) := by
      ext q; simp
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hlaw_base :
      (gaussianReal 0 vσ).prod (TauCeti.Probability.chiSquaredMeasure k) =
        (volume.restrict (Set.univ ×ˢ Set.Ioi 0)).withDensity
          fun q : ℝ × ℝ ↦ ENNReal.ofReal
            (gaussianPDFReal 0 vσ q.1 * TauCeti.Probability.chiSquaredPDFReal k q.2) := by
    rw [gaussianReal_of_var_ne_zero 0 hvσ_ne,
      TauCeti.Probability.chiSquaredMeasure_eq_withDensity hk_pos,
      MeasureTheory.prod_withDensity (measurable_gaussianPDF 0 vσ)
        (TauCeti.Probability.measurable_chiSquaredPDF k),
      ← Measure.volume_eq_prod,
      ← MeasureTheory.withDensity_indicator (MeasurableSet.univ.prod measurableSet_Ioi)]
    refine withDensity_congr_ae (hae_ne_zero.mono fun q hq0 ↦ ?_)
    by_cases hq2 : q.2 ∈ Set.Ioi 0
    · have hmem : q ∈ Set.univ ×ˢ Set.Ioi 0 := ⟨Set.mem_univ _, hq2⟩
      simp only [Set.indicator_of_mem hmem, gaussianPDF,
        TauCeti.Probability.chiSquaredPDF_eq_ofReal]
      rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 vσ q.1)]
    · have hnot : q ∉ Set.univ ×ˢ Set.Ioi 0 := fun h ↦ hq2 h.2
      have hneg : q.2 < 0 := lt_of_le_of_ne (not_lt.mp hq2) hq0
      simp only [Set.indicator_of_notMem hnot, TauCeti.Probability.chiSquaredPDF_of_neg hneg,
        mul_zero]
  let ψ₁ : (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦ (q.1, σ * Real.sqrt q.2)
  let φ₁ : (ℝ × ℝ) → (ℝ × ℝ) := fun z ↦ (z.1, (z.2 / σ) ^ 2)
  let φ₁' : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun z ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((2 * z.2 / σ ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hψ₁_meas : Measurable ψ₁ := by dsimp only [ψ₁]; fun_prop
  have hOpen : IsOpen (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioi
  have hψ₁_mem : ∀ q ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ), ψ₁ q ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) :=
    fun _ hq ↦ ⟨Set.mem_univ _, mul_pos hσ (Real.sqrt_pos.mpr hq.2)⟩
  have hφ₁_mem : ∀ z ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ), φ₁ z ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) :=
    fun _ hz ↦ ⟨Set.mem_univ _, sq_pos_of_pos (div_pos hz.2 hσ)⟩
  have hφ₁ψ₁ : ∀ q ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ), φ₁ (ψ₁ q) = q := by
    rintro q ⟨_, hq2⟩
    ext
    · rfl
    · dsimp only [φ₁, ψ₁]; rw [mul_div_cancel_left₀ _ hσ.ne', Real.sq_sqrt hq2.le]
  have hψ₁φ₁ : ∀ z ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ), ψ₁ (φ₁ z) = z := by
    rintro z ⟨_, hz2⟩
    ext
    · rfl
    · dsimp only [ψ₁, φ₁]; rw [Real.sqrt_sq (div_pos hz2 hσ).le, mul_div_cancel₀ _ hσ.ne']
  have hφ₁_deriv : ∀ z ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ), HasFDerivAt φ₁ (φ₁' z) z := by
    intro z _
    have hf2 : HasFDerivAt (fun w : ℝ × ℝ ↦ (w.2 / σ) ^ 2)
        ((2 * z.2 / σ ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      have hdiv : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 / σ)
          (σ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
        simpa [div_eq_inv_mul] using
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).const_mul σ⁻¹
      refine HasFDerivAt.congr_fderiv (hdiv.pow 2) (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, inv_eq_one_div]
      norm_num
      field_simp [hσ.ne']
    exact hasFDerivAt_fst.prodMk hf2
  have hdet_φ₁ : ∀ z : ℝ × ℝ, (φ₁' z).det = 2 * z.2 / σ ^ 2 := by
    intro z
    let b := Module.Basis.finTwoProd ℝ
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp [b, LinearMap.toMatrix_apply, φ₁']
  have hpush := map_withDensity_of_open_bij hOpen hψ₁_meas hψ₁_mem hφ₁_mem hφ₁ψ₁ hψ₁φ₁ hφ₁_deriv
    (fun q ↦ gaussianPDFReal 0 vσ q.1 * TauCeti.Probability.chiSquaredPDFReal k q.2)
  have hcomp_map :
      (fun n ↦ (noiseParallel v n, Real.sqrt (noiseOrthNormSq v n))) =
        ψ₁ ∘ (fun n ↦ (noiseParallel v n, noiseOrthNormSq v n / σ ^ 2)) := by
    funext n; ext
    · rfl
    · dsimp only [Function.comp_apply, ψ₁]
      rw [noiseOrthNormSq_def, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hσ.le,
        mul_div_cancel₀ _ hσ.ne']
  have hmap_base :
      P.map (fun n ↦ (noiseParallel v n, noiseOrthNormSq v n / σ ^ 2)) =
        (gaussianReal 0 vσ).prod (TauCeti.Probability.chiSquaredMeasure k) := by
    have hinv_pair :
        (fun n ↦ (noiseParallel v n, noiseOrthNormSq v n / σ ^ 2)) =
          (fun q : ℝ × ℝ ↦ (q.1, q.2 / σ ^ 2)) ∘
            (fun n ↦ (noiseParallel v n, noiseOrthNormSq v n)) := rfl
    rw [hinv_pair, ← Measure.map_map (by fun_prop) hmeas_pair, hlaw_prod]
    have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk_pos.le
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
    have hpre : (fun q : ℝ × ℝ ↦ (q.1, q.2 / σ ^ 2)) ⁻¹' (s ×ˢ t) =
        s ×ˢ ((fun u : ℝ ↦ u / σ ^ 2) ⁻¹' t) := by
      ext q
      simp [Set.mem_prod]
    have hmeas_div : Measurable (fun u : ℝ ↦ u / σ ^ 2) := by fun_prop
    rw [hpre, Measure.prod_prod, Measure.map_apply (measurable_const_mul _) (hmeas_div ht)]
    have hpre2 : (fun u : ℝ ↦ σ ^ 2 * u) ⁻¹' ((fun u : ℝ ↦ u / σ ^ 2) ⁻¹' t) = t := by
      ext u
      simp [mul_div_cancel_left₀ u (sq_pos_of_pos hσ).ne']
    rw [hpre2]
  refine {
    aemeasurable := (hmeas_par.prodMk hmeas_orth.sqrt).aemeasurable
    map_eq := ?_
  }
  rw [hcomp_map, ← Measure.map_map hψ₁_meas (hmeas_par.prodMk (hmeas_orth.div_const _)),
    hmap_base, hlaw_base, hpush]
  refine withDensity_congr_ae (ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Ioi)
    fun z hz ↦ ?_)
  have hb : 0 < z.2 := hz.2
  dsimp only
  rw [hdet_φ₁ z, abs_of_pos (by positivity)]
  congr 1
  dsimp only [φ₁, noisePairPDF, gaussianPDFReal, vσ, k]
  simp only [NNReal.coe_mk]
  rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg (sq_nonneg _)]
  have hsqrt_var : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hpow_mul : ((z.2 / σ) ^ 2) ^ (((M : ℝ) - 1) / 2 - 1) * (z.2 / σ) = (z.2 / σ) ^ (M - 2) := by
    have hpos : 0 < z.2 / σ := div_pos hb hσ
    calc
      ((z.2 / σ) ^ 2) ^ (((M : ℝ) - 1) / 2 - 1) * (z.2 / σ)
        = (z.2 / σ) ^ (2 * (((M : ℝ) - 1) / 2 - 1)) * (z.2 / σ) ^ (1 : ℝ) := by
          rw [← Real.rpow_natCast (z.2 / σ) 2, ← Real.rpow_mul hpos.le, Real.rpow_one]
          norm_num
      _ = (z.2 / σ) ^ (2 * (((M : ℝ) - 1) / 2 - 1) + 1) := by
          rw [← Real.rpow_add hpos]
      _ = (z.2 / σ) ^ ((M - 2 : ℕ) : ℝ) := by
          congr 1
          rw [Nat.cast_sub hM]
          ring
      _ = (z.2 / σ) ^ (M - 2) := Real.rpow_natCast _ _
  have htwo_pow : (2 : ℝ) ^ (((M : ℝ) - 1) / 2) = 2 * 2 ^ (((M : ℝ) - 1) / 2 - 1) := by
    have hexp : ((M : ℝ) - 1) / 2 = (((M : ℝ) - 1) / 2 - 1) + 1 := by ring
    conv_lhs => rw [hexp, Real.rpow_add two_pos, Real.rpow_one]
    ring
  have hσM_eq : σ ^ M = σ * σ * σ ^ (M - 2) := by
    have hM_eq : M = 2 + (M - 2) := by omega
    calc
      σ ^ M = σ ^ (2 + (M - 2)) := by rw [← hM_eq]
      _ = σ * σ * σ ^ (M - 2) := by rw [pow_add, pow_two]
  have hgamma_ne : Real.Gamma (((M : ℝ) - 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (half_pos hk_pos)).ne'
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have h2pow_ne : (2 : ℝ) ^ (((M : ℝ) - 1) / 2 - 1) ≠ 0 := by positivity
  rw [hsqrt_var, htwo_pow]
  have hexp_eq : -(z.1 - 0) ^ 2 / (2 * σ ^ 2) + -(z.2 ^ 2 / σ ^ 2) / 2 =
      -(z.1 ^ 2 + z.2 ^ 2) / (2 * σ ^ 2) := by
    field_simp [hσ.ne']; ring
  calc
    2 * z.2 / σ ^ 2 *
        ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(z.1 - 0) ^ 2 / (2 * σ ^ 2)) *
          (((z.2 / σ) ^ 2) ^ (((M : ℝ) - 1) / 2 - 1) * Real.exp (-(z.2 / σ) ^ 2 / 2) /
            (2 * 2 ^ (((M : ℝ) - 1) / 2 - 1) * Real.Gamma (((M : ℝ) - 1) / 2))))
      = (1 / (Real.sqrt (2 * Real.pi) * 2 ^ (((M : ℝ) - 1) / 2 - 1) *
          Real.Gamma (((M : ℝ) - 1) / 2) * (σ * σ))) *
          (((z.2 / σ) ^ 2) ^ (((M : ℝ) - 1) / 2 - 1) * (z.2 / σ)) *
          (Real.exp (-(z.1 - 0) ^ 2 / (2 * σ ^ 2)) * Real.exp (-(z.2 / σ) ^ 2 / 2)) := by
        field_simp [hpi_ne, h2pow_ne, hgamma_ne, hσ.ne']
    _ = (1 / (Real.sqrt (2 * Real.pi) * 2 ^ (((M : ℝ) - 1) / 2 - 1) *
          Real.Gamma (((M : ℝ) - 1) / 2) * σ ^ M)) *
          z.2 ^ (M - 2) * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / (2 * σ ^ 2)) := by
        rw [hpow_mul, div_pow, div_pow, ← Real.exp_add, hexp_eq, hσM_eq]
        field_simp [hpi_ne, h2pow_ne, hgamma_ne, hσ.ne']

/-- **Theorem 3.2 (Exact Joint Density on the Hemisphere)**: for $M \ge 2$, $\bm{v} \ne \mathbf{0}$,
and $\sigma > 0$, under isotropic Gaussian noise $\mathbf{n} \sim \mathcal{N}(\mathbf{0},
\sigma^2 \mathbf{I}_M)$, the induced hemisphere coordinates $(\theta, \phi)$ have joint
density `hemisphereJointPDF M ‖v‖ σ` on $(0, 2\pi) \times (0, \pi/2)$. -/
theorem hasLaw_hemisphereCoords {M : ℕ} (hM : 2 ≤ M)
    {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0) {σ : ℝ} (hσ : 0 < σ) :
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
      ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
    HasLaw (fun n ↦ noiseToHemisphere ‖v‖ (noiseParallel v n, Real.sqrt (noiseOrthNormSq v n)))
      ((volume.restrict hemisphereRect).withDensity
        fun p ↦ ENNReal.ofReal (hemisphereJointPDF M ‖v‖ σ p.1 p.2)) P := by
  intro P
  have hΔ : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnoise := hasLaw_noiseParallel_and_orthNorm hM hv hσ
  have hmeas_in : Measurable fun n ↦ (noiseParallel v n, Real.sqrt (noiseOrthNormSq v n)) :=
    (measurable_noiseParallel v).prodMk (measurable_noiseOrthNormSq v).sqrt
  have hmeas_out : Measurable (noiseToHemisphere ‖v‖) := by
    rw [funext (noiseToHemisphere_def ‖v‖)]
    have hatan : Measurable fun z : ℝ × ℝ ↦
        Real.arctan2 (‖v‖ * z.2 + 2 * z.1 * z.2) (‖v‖ ^ 2 + ‖v‖ * z.1 + z.1 ^ 2 - z.2 ^ 2) := by
      change Measurable fun z : ℝ × ℝ ↦ Complex.arg _
      fun_prop
    refine Measurable.prodMk ?_ ?_
    · exact Measurable.ite (measurableSet_le measurable_const hatan) hatan
        (hatan.add measurable_const)
    · fun_prop
  have hvol_cut :
      volume (({-‖v‖ / 2} : Set ℝ) ×ˢ Set.Ioc 0 (Real.sqrt 3 * ‖v‖ / 2)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hrestrict_eq :
      volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ)) =
        volume.restrict (noiseHemisphereDomain ‖v‖) := by
    refine Measure.restrict_congr_set ?_
    rw [ae_eq_set]
    have hsub : (Set.univ ×ˢ Set.Ioi (0 : ℝ)) \ noiseHemisphereDomain ‖v‖ ⊆
        ({-‖v‖ / 2} : Set ℝ) ×ˢ Set.Ioc 0 (Real.sqrt 3 * ‖v‖ / 2) := by
      intro z hz
      rw [noiseHemisphereDomain_def] at hz
      by_contra hnot
      exact hz.2 ⟨hz.1, hnot⟩
    have hemp : noiseHemisphereDomain ‖v‖ \ (Set.univ ×ˢ Set.Ioi (0 : ℝ)) = ∅ := by
      rw [noiseHemisphereDomain_def]
      exact Set.sdiff_eq_empty.mpr Set.sdiff_subset
    exact ⟨measure_mono_null hsub hvol_cut, by rw [hemp, measure_empty]⟩
  have hpush := map_withDensity_of_open_bij isOpen_hemisphereRect hmeas_out
    (fun _ hz ↦ noiseToHemisphere_mem_rect hΔ hz)
    (fun _ hp ↦ hemisphereToNoise_mem_domain hΔ hp)
    (fun _ hz ↦ hemisphereToNoise_left_inv hΔ hz)
    (fun _ hp ↦ hemisphereToNoise_right_inv hΔ hp)
    (fun _ hp ↦ hasFDerivAt_hemisphereToNoise ‖v‖ hp)
    (fun z ↦ noisePairPDF M σ z.1 z.2)
  refine {
    aemeasurable := (hmeas_out.comp hmeas_in).aemeasurable
    map_eq := ?_
  }
  change Measure.map (noiseToHemisphere ‖v‖ ∘
    fun n ↦ (noiseParallel v n, Real.sqrt (noiseOrthNormSq v n))) P = _
  rw [← Measure.map_map hmeas_out hmeas_in, hnoise.map_eq, hrestrict_eq, hpush]
  refine withDensity_congr_ae (ae_restrict_of_forall_mem measurableSet_hemisphereRect fun p hp ↦ ?_)
  obtain ⟨hsin_φ, hcos_φ_pos, _, h1m_pos⟩ := hemisphereRect_trig_pos hp
  have hdet_pos : 0 < (hemisphereToNoiseFDeriv ‖v‖ p.1 p.2).det := by
    rw [det_hemisphereToNoiseFDeriv]; positivity
  dsimp only
  rw [abs_of_pos hdet_pos, det_hemisphereToNoiseFDeriv]
  congr 1
  have henergy := noiseEnergy_eq_hemispherePhi (Δ := ‖v‖) (θ := p.1) (φ := p.2) hsin_φ.ne'
  dsimp only [noisePairPDF]
  rw [hemisphereJointPDF_def, henergy]
  have hb_eq : (hemisphereToNoise ‖v‖ p).2 =
      (Real.sqrt 3 * ‖v‖ / 2) * ((1 - Real.cos p.2 * Real.cos p.1) / Real.sin p.2) := by
    rw [hemisphereToNoise_def]
  rw [hb_eq]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hk_pos : 0 < ((M : ℝ) - 1) / 2 := by
    have hM' : (2 : ℝ) ≤ M := Nat.cast_le.mpr hM
    linarith
  have hgamma_ne : Real.Gamma (((M : ℝ) - 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos hk_pos).ne'
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have h2pow_ne : (2 : ℝ) ^ (((M : ℝ) - 1) / 2 - 1) ≠ 0 := by positivity
  have hM_eq : M = (M - 2) + 2 := by omega
  have hpow_c : (Real.sqrt 3 * ‖v‖ / 2) ^ (M - 2) * (3 * ‖v‖ ^ 2 / 4) =
      (Real.sqrt 3 * ‖v‖ / 2) ^ M := by
    have hsq_c : 3 * ‖v‖ ^ 2 / 4 = (Real.sqrt 3 * ‖v‖ / 2) ^ 2 := by
      calc
        3 * ‖v‖ ^ 2 / 4 = Real.sqrt 3 ^ 2 * ‖v‖ ^ 2 / 4 := by rw [h3]
        _ = (Real.sqrt 3 * ‖v‖ / 2) ^ 2 := by ring
    rw [hsq_c, ← pow_add, ← hM_eq]
  have hpow_num : (1 - Real.cos p.2 * Real.cos p.1) ^ (M - 2) *
      (1 - Real.cos p.2 * Real.cos p.1) = (1 - Real.cos p.2 * Real.cos p.1) ^ (M - 1) := by
    have hsub : M - 2 + 1 = M - 1 := by omega
    rw [← pow_succ, hsub]
  have hpow_sin : Real.sin p.2 ^ (M - 2) * Real.sin p.2 ^ 3 = Real.sin p.2 ^ (M + 1) := by
    have hsub : M - 2 + 3 = M + 1 := by omega
    rw [← pow_add, hsub]
  have hexp_eq : -((‖v‖ ^ 2 / 4) * hemispherePhi p.1 p.2) / (2 * σ ^ 2) =
      -(‖v‖ ^ 2 / (8 * σ ^ 2) * hemispherePhi p.1 p.2) := by
    field_simp [hσ.ne']; ring
  rw [mul_pow, div_pow (1 - Real.cos p.2 * Real.cos p.1) (Real.sin p.2) (M - 2), hexp_eq]
  calc
    3 * ‖v‖ ^ 2 / 4 * (Real.cos p.2 * (1 - Real.cos p.2 * Real.cos p.1) / Real.sin p.2 ^ 3) *
        ((1 / (Real.sqrt (2 * Real.pi) * 2 ^ (((M : ℝ) - 1) / 2 - 1) *
          Real.Gamma (((M : ℝ) - 1) / 2) * σ ^ M)) *
          ((Real.sqrt 3 * ‖v‖ / 2) ^ (M - 2) *
            ((1 - Real.cos p.2 * Real.cos p.1) ^ (M - 2) / Real.sin p.2 ^ (M - 2))) *
          Real.exp (-(‖v‖ ^ 2 / (8 * σ ^ 2) * hemispherePhi p.1 p.2)))
      = (1 / (Real.sqrt (2 * Real.pi) * 2 ^ (((M : ℝ) - 1) / 2 - 1) *
          Real.Gamma (((M : ℝ) - 1) / 2))) *
          (((Real.sqrt 3 * ‖v‖ / 2) ^ (M - 2) * (3 * ‖v‖ ^ 2 / 4)) / σ ^ M) *
          (Real.cos p.2 * ((1 - Real.cos p.2 * Real.cos p.1) ^ (M - 2) *
            (1 - Real.cos p.2 * Real.cos p.1)) / (Real.sin p.2 ^ (M - 2) * Real.sin p.2 ^ 3)) *
          Real.exp (-(‖v‖ ^ 2 / (8 * σ ^ 2) * hemispherePhi p.1 p.2)) := by
        field_simp [hpi_ne, h2pow_ne, hgamma_ne, hσ.ne', hsin_φ.ne']
    _ = (1 / (Real.sqrt (2 * Real.pi) * 2 ^ (((M : ℝ) - 1) / 2 - 1) *
          Real.Gamma (((M : ℝ) - 1) / 2))) *
          (Real.sqrt 3 * ‖v‖ / (2 * σ)) ^ M *
          (Real.cos p.2 * (1 - Real.cos p.2 * Real.cos p.1) ^ (M - 1) / Real.sin p.2 ^ (M + 1)) *
          Real.exp (-(‖v‖ ^ 2 / (8 * σ ^ 2) * hemispherePhi p.1 p.2)) := by
        rw [hpow_c, hpow_num, hpow_sin, ← div_pow, div_div]

end HemispherePDF

/-! ### 2. Hemisphere PLRV Reconstruction and Sign Discrepancy Repair -/

section HemispherePLRV

/-- Hemisphere PLRV formula as printed in Corollary 2 of `arXiv:2608.01412v1` (with an
extraneous leading minus sign). -/
noncomputable def hemispherePLRVPaperFormula (Δ σ θ φ : ℝ) : ℝ :=
  -(Real.sqrt 3 * Δ ^ 2 / (2 * σ ^ 2)) * (Real.cos φ / Real.sin φ * Real.sin θ)

/-- Unfolding formula for `hemispherePLRVPaperFormula`. -/
lemma hemispherePLRVPaperFormula_def (Δ σ θ φ : ℝ) :
    hemispherePLRVPaperFormula Δ σ θ φ =
      -(Real.sqrt 3 * Δ ^ 2 / (2 * σ ^ 2)) * (Real.cos φ / Real.sin φ * Real.sin θ) := by rfl

/-- Corrected hemisphere PLRV reconstruction
$\mathrm{PLRV}(\theta, \phi) = \frac{\sqrt{3} \Delta^2}{2\sigma^2} \cot\phi \sin\theta$. -/
noncomputable def hemispherePLRVFormula (Δ σ θ φ : ℝ) : ℝ :=
  (Real.sqrt 3 * Δ ^ 2 / (2 * σ ^ 2)) * (Real.cos φ / Real.sin φ * Real.sin θ)

/-- Unfolding formula for `hemispherePLRVFormula`. -/
lemma hemispherePLRVFormula_def (Δ σ θ φ : ℝ) :
    hemispherePLRVFormula Δ σ θ φ =
      (Real.sqrt 3 * Δ ^ 2 / (2 * σ ^ 2)) * (Real.cos φ / Real.sin φ * Real.sin θ) := by rfl

/-- `hemispherePLRVPaperFormula` is the exact negation of `hemispherePLRVFormula`. -/
theorem hemispherePLRVPaperFormula_eq_neg (Δ σ θ φ : ℝ) :
    hemispherePLRVPaperFormula Δ σ θ φ = -hemispherePLRVFormula Δ σ θ φ := by
  rw [hemispherePLRVPaperFormula_def, hemispherePLRVFormula_def]
  ring

/-- **Exact Hemisphere PLRV Reconstruction**: for any $\bm{v} \ne \mathbf{0}$, $\sigma \ne 0$,
and $\mathbf{n}$ with nonzero orthogonal component $\mathbf{n}_\perp \ne \mathbf{0}$,
`gaussianPLRVFormula v n σ` agrees with `hemispherePLRVFormula ‖v‖ σ θ φ`. -/
theorem gaussianPLRVFormula_eq_hemispherePLRVFormula {M : ℕ}
    {v n : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0) (horth : noiseOrth v n ≠ 0)
    {σ : ℝ} (hσ : σ ≠ 0) :
    let p := noiseToHemisphere ‖v‖ (noiseParallel v n, Real.sqrt (noiseOrthNormSq v n))
    gaussianPLRVFormula v n σ = hemispherePLRVFormula ‖v‖ σ p.1 p.2 := by
  intro p
  have hΔ : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hb : 0 < Real.sqrt (noiseOrthNormSq v n) := by
    rw [noiseOrthNormSq_def, Real.sqrt_sq (norm_nonneg _)]
    exact norm_pos_iff.mpr horth
  set a := noiseParallel v n
  set b := Real.sqrt (noiseOrthNormSq v n)
  set D := ‖v‖ ^ 2 + ‖v‖ * a + a ^ 2 + b ^ 2
  set xC := ‖v‖ ^ 2 + ‖v‖ * a + a ^ 2 - b ^ 2
  set yC := ‖v‖ * b + 2 * a * b
  have hD : 0 < D := noiseDenom_pos_of_pos hΔ hb
  have hnum_le_D : Real.sqrt 3 * ‖v‖ * b ≤ D := by
    have hdiff : 0 ≤ D - Real.sqrt 3 * ‖v‖ * b := by rw [noiseDenom_sub_num_eq]; positivity
    linarith
  have hratio_pos : 0 < Real.sqrt 3 * ‖v‖ * b / D := div_pos (by positivity) hD
  have hratio_le_one : Real.sqrt 3 * ‖v‖ * b / D ≤ 1 := (div_le_one hD).mpr hnum_le_D
  have hp_eq : p =
      (if 0 ≤ Real.arctan2 yC xC then Real.arctan2 yC xC else Real.arctan2 yC xC + 2 * Real.pi,
        Real.arcsin (Real.sqrt 3 * ‖v‖ * b / D)) := by
    dsimp only [p]
    rw [noiseToHemisphere_def]
  have hsin_φ : Real.sin p.2 = Real.sqrt 3 * ‖v‖ * b / D := by
    rw [hp_eq]
    exact Real.sin_arcsin (by linarith) hratio_le_one
  have hcos_φ : Real.cos p.2 = Real.sqrt (xC ^ 2 + yC ^ 2) / D := by
    rw [hp_eq]
    dsimp only
    rw [Real.cos_arcsin]
    have hsq : 1 - (Real.sqrt 3 * ‖v‖ * b / D) ^ 2 = (xC ^ 2 + yC ^ 2) / D ^ 2 := by
      rw [div_pow, one_sub_div (by positivity : D ^ 2 ≠ 0)]
      congr 1
      linarith [noiseRadius_sq_identity (Δ := ‖v‖) (a := a) (b := b)]
    rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hD.le]
  set raw := Real.arctan2 yC xC
  have hsin_θ : Real.sin p.1 = Real.sin raw := by
    rw [hp_eq]
    dsimp only
    split_ifs <;> simp [raw]
  have hcoss : Real.cos p.2 * Real.sin p.1 = yC / D := by
    rw [hcos_φ, hsin_θ, div_mul_eq_mul_div, Real.norm_mul_sin_arctan2]
  have hinner : ⟪n, v⟫ = a * ‖v‖ := by
    dsimp only [a]; rw [noiseParallel_def, div_mul_cancel₀ _ hΔ.ne']
  rw [gaussianPLRVFormula_def, hinner, hemispherePLRVFormula_def]
  have hrearr :
      (Real.sqrt 3 * ‖v‖ ^ 2 / (2 * σ ^ 2)) * (Real.cos p.2 / Real.sin p.2 * Real.sin p.1) =
        (Real.sqrt 3 * ‖v‖ ^ 2 / (2 * σ ^ 2)) * ((Real.cos p.2 * Real.sin p.1) / Real.sin p.2) := by
    ring
  rw [hrearr, hcoss, hsin_φ]
  dsimp only [yC]
  field_simp [hD.ne', hΔ.ne', hb.ne', hσ]
  ring

/-- For $M \ge 2$, $\sigma \ne 0$, and neighboring datasets $\bm{x}, \bm{x}'$ with nonzero
sensitivity $\bm{v} = f(\bm{x}) - f(\bm{x}') \ne \mathbf{0}$, the measure-theoretic
log-likelihood ratio `MeasureTheory.llr` of the Gaussian mechanism agrees almost everywhere with the
corrected hemisphere PLRV reconstruction `hemispherePLRVFormula`. -/
theorem ae_llr_gaussianMechanism_eq_hemispherePLRVFormula {M : ℕ} (hM : 2 ≤ M) {X : Type*}
    (f : X → EuclideanSpace ℝ (Fin M)) (x x' : X)
    (hv : sensitivityVec f x x' ≠ 0) {σ : ℝ} (hσ : σ ≠ 0) :
    let S : Matrix (Fin M) (Fin M) ℝ := (σ ^ 2) • 1
    ∀ᵐ s ∂multivariateGaussian (f x) S,
      let v := sensitivityVec f x x'
      let p := noiseToHemisphere ‖v‖ (noiseParallel v (s - f x),
        Real.sqrt (noiseOrthNormSq v (s - f x)))
      llr (multivariateGaussian (f x) S) (multivariateGaussian (f x') S) s =
        hemispherePLRVFormula ‖v‖ σ p.1 p.2 := by
  intro S
  filter_upwards [ae_llr_gaussianMechanism_eq_plrv f x x' hσ,
    ae_noiseOrth_sub_ne_zero hM (f x) hv hσ] with s hs horth
  rw [hs, gaussianPLRVFormula_eq_hemispherePLRVFormula hv horth hσ]

/-- **Concrete Sign-Discrepancy Witness**: on $\mathbb{R}^2$ with $\bm{v} = (1, 0)$,
$\mathbf{n} = (1, 1)$, and $\sigma = 1$, the induced coordinates $p = (\theta, \phi)$ lie in
`hemisphereRect` and `gaussianPLRVFormula v n 1 = 3 / 2`, whereas `hemispherePLRVPaperFormula`
evaluates to `-3 / 2`. -/
theorem hemispherePLRVPaperFormula_ne_gaussianPLRVFormula_example :
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let n : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let p := noiseToHemisphere ‖v‖ (noiseParallel v n, Real.sqrt (noiseOrthNormSq v n))
    p ∈ hemisphereRect ∧
      gaussianPLRVFormula v n 1 = 3 / 2 ∧
      hemispherePLRVPaperFormula ‖v‖ 1 p.1 p.2 = -(3 / 2) ∧
      hemispherePLRVPaperFormula ‖v‖ 1 p.1 p.2 ≠ gaussianPLRVFormula v n 1 := by
  intro v n p
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [v]
    nlinarith [norm_nonneg v]
  have hv_pos : 0 < ‖v‖ := by rw [hv_norm]; norm_num
  have hv : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hv_norm; norm_num at hv_norm
  have hinner : ⟪n, v⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [v, n]
  have hpar : noiseParallel v n = 1 := by
    rw [noiseParallel_def, hinner, hv_norm, div_one]
  have horth_eq : noiseOrth v n = WithLp.toLp 2 ![0, 1] := by
    rw [noiseOrth_def, hpar, hv_norm]
    ext i; fin_cases i <;> simp [v, n]
  have horth : noiseOrth v n ≠ 0 := by
    intro h; rw [horth_eq] at h
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h
    simp at h1
  have horth_norm : Real.sqrt (noiseOrthNormSq v n) = 1 := by
    rw [noiseOrthNormSq_def, Real.sqrt_sq (norm_nonneg _)]
    have hsq : ‖noiseOrth v n‖ ^ 2 = 1 ^ 2 := by
      rw [horth_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    nlinarith [norm_nonneg (noiseOrth v n)]
  have hz_mem : (noiseParallel v n, Real.sqrt (noiseOrthNormSq v n)) ∈
      noiseHemisphereDomain ‖v‖ := by
    rw [hpar, horth_norm, hv_norm, noiseHemisphereDomain_def]
    refine ⟨⟨Set.mem_univ _, one_pos⟩, ?_⟩
    rintro ⟨hx, _⟩
    rw [Set.mem_singleton_iff] at hx
    norm_num at hx
  have hp_mem : p ∈ hemisphereRect := noiseToHemisphere_mem_rect hv_pos hz_mem
  have hplrv : gaussianPLRVFormula v n 1 = 3 / 2 := by
    rw [gaussianPLRVFormula_def, hinner, hv_norm]; norm_num
  have hbridge := gaussianPLRVFormula_eq_hemispherePLRVFormula hv horth one_ne_zero
  have hpaper : hemispherePLRVPaperFormula ‖v‖ 1 p.1 p.2 = -(3 / 2) := by
    rw [hemispherePLRVPaperFormula_eq_neg, ← hbridge, hplrv]
  refine ⟨hp_mem, hplrv, hpaper, ?_⟩
  rw [hplrv, hpaper]
  norm_num

/-- **Column-Space vs. Row-Space Coordinate Failure Witness (Theorem 3.2 / Corollary 2 /
Proposition 3)**: on $\mathbb{R}^2$ with $\bm{v} = (1, 0)$, $\mathbf{n} = (1, 1)$, and
$\sigma = 1$, there exists $(\theta_{\mathrm{col}}, \phi) \in \mathrm{hemisphereRect}$ satisfying
Proposition 2's column-space Gram equations (`colGramNorm`), and for every $(\theta_{\mathrm{col}},
\phi)$ satisfying those equations, both `hemispherePLRVFormula` and `hemisphereToNoise` disagree
with the true values (`-(√3 / 4) ≠ 3 / 2` and `(-(√3 / 4) - 1 / 2, 15 / 4) ≠ (1, 1)`). -/
theorem colGramNorm_longitude_fails_hemispherePLRV_example :
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let n : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    (∃ θ_col φ : ℝ, (θ_col, φ) ∈ hemisphereRect ∧
      colGramNorm v n 0 0 - colGramNorm v n 1 1 = Real.cos φ * Real.cos θ_col ∧
      2 * colGramNorm v n 0 1 = Real.cos φ * Real.sin θ_col ∧
      2 * Real.sqrt (colGramNorm v n).det = Real.sin φ) ∧
    (∀ θ_col φ : ℝ,
      colGramNorm v n 0 0 - colGramNorm v n 1 1 = Real.cos φ * Real.cos θ_col →
      2 * colGramNorm v n 0 1 = Real.cos φ * Real.sin θ_col →
      2 * Real.sqrt (colGramNorm v n).det = Real.sin φ →
      hemispherePLRVFormula ‖v‖ 1 θ_col φ = -(Real.sqrt 3 / 4) ∧
        hemispherePLRVFormula ‖v‖ 1 θ_col φ ≠ gaussianPLRVFormula v n 1 ∧
        hemisphereToNoise ‖v‖ (θ_col, φ) = (-(Real.sqrt 3 / 4) - 1 / 2, 15 / 4) ∧
        hemisphereToNoise ‖v‖ (θ_col, φ) ≠
          (noiseParallel v n, Real.sqrt (noiseOrthNormSq v n))) := by
  intro v n
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [v]
    nlinarith [norm_nonneg v]
  have hv : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hv_norm; norm_num at hv_norm
  have hinner : ⟪n, v⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [v, n]
  have hpar : noiseParallel v n = 1 := by
    rw [noiseParallel_def, hinner, hv_norm, div_one]
  have horth_eq : noiseOrth v n = WithLp.toLp 2 ![0, 1] := by
    rw [noiseOrth_def, hpar, hv_norm]
    ext i; fin_cases i <;> simp [v, n]
  have horth_norm : Real.sqrt (noiseOrthNormSq v n) = 1 := by
    rw [noiseOrthNormSq_def, Real.sqrt_sq (norm_nonneg _)]
    have hsq : ‖noiseOrth v n‖ ^ 2 = 1 ^ 2 := by
      rw [horth_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    nlinarith [norm_nonneg (noiseOrth v n)]
  have hnv_sq : ‖n‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [n]; norm_num
  have hnv_add_sq : ‖n + v‖ ^ 2 = 5 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [v, n]; norm_num
  have hS : triangleFrobSq v n = 8 := by
    rw [triangleFrobSq_def, hv_norm, hnv_sq, hnv_add_sq]; norm_num
  have hdiag : colGramNorm v n 0 0 - colGramNorm v n 1 1 = -(7 / 8 : ℝ) := by
    rw [colGramNorm_diag_sub hv n, simplexCoords_def]
    dsimp only
    rw [hnv_add_sq, hS]
    norm_num
  have hoff : 2 * colGramNorm v n 0 1 = -(Real.sqrt 3 / 8) := by
    rw [colGramNorm_two_mul_offDiag hv n, simplexCoords_def]
    dsimp only
    rw [hv_norm, hnv_sq, hS]
    ring
  have hdet : 2 * Real.sqrt (colGramNorm v n).det = Real.sqrt 3 / 4 := by
    rw [colGramNorm_det hv n, rowGramNorm_def, Matrix.det_smul, Fintype.card_fin,
      rowGramUnnorm_det, rowGramUnnorm_trace, hv_norm, hpar, horth_norm]
    have hsq :
        (2 * (1 ^ 2 + 1 * 1 + 1 ^ 2 + 1 ^ 2))⁻¹ ^ 2 * (3 * 1 ^ 2 * 1 ^ 2) =
          (Real.sqrt 3 / 8) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsq, Real.sqrt_sq (by positivity)]
    ring
  have hex : ∃ θ_col φ : ℝ, (θ_col, φ) ∈ hemisphereRect ∧
      colGramNorm v n 0 0 - colGramNorm v n 1 1 = Real.cos φ * Real.cos θ_col ∧
      2 * colGramNorm v n 0 1 = Real.cos φ * Real.sin θ_col ∧
      2 * Real.sqrt (colGramNorm v n).det = Real.sin φ := by
    obtain ⟨α, hα, h1, h2, h3⟩ := colGramNorm_hemisphere_coords hv n
    set σ₁ := (Matrix.toEuclideanLin (normalizedTriangle v n)).singularValues 0
    set σ₂ := (Matrix.toEuclideanLin (normalizedTriangle v n)).singularValues 1
    refine ⟨hemisphereLongitude α, hemisphereLatitude σ₁ σ₂, ?_, h1, h2, h3⟩
    rw [hemisphereRect_def, Set.mem_prod]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · by_contra hle
      push Not at hle
      have hα0 : α = 0 :=
        le_antisymm (by rw [hemisphereLongitude_def] at hle; linarith) hα.1
      rw [hα0, hemisphereLongitude_def, mul_zero, Real.sin_zero, mul_zero, hoff] at h2
      have h3pos : (0 : ℝ) < Real.sqrt 3 := by positivity
      linarith
    · rw [hemisphereLongitude_def]; linarith [hα.2]
    · rw [hemisphereLatitude_singularValues_eq hv n, hdet, Real.arcsin_pos]
      positivity
    · rw [hemisphereLatitude_singularValues_eq hv n, hdet]
      refine Real.arcsin_lt_pi_div_two.mpr ?_
      have h3_lt : Real.sqrt 3 < 4 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
      linarith
  refine ⟨hex, fun θ_col φ h1 h2 h3 ↦ ?_⟩
  rw [hdiag] at h1
  rw [hoff] at h2
  rw [hdet] at h3
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hplrv_col : hemispherePLRVFormula ‖v‖ 1 θ_col φ = -(Real.sqrt 3 / 4) := by
    rw [hemispherePLRVFormula_def, hv_norm]
    have hrearr :
        (Real.sqrt 3 * 1 ^ 2 / (2 * 1 ^ 2)) * (Real.cos φ / Real.sin φ * Real.sin θ_col) =
          (Real.sqrt 3 / 2) * ((Real.cos φ * Real.sin θ_col) / Real.sin φ) := by
      ring
    rw [hrearr, ← h2, ← h3]
    field_simp [hsqrt3_ne]
    norm_num
  have hplrv_true : gaussianPLRVFormula v n 1 = 3 / 2 := by
    rw [gaussianPLRVFormula_def, hinner, hv_norm]; norm_num
  have hplrv_ne : hemispherePLRVFormula ‖v‖ 1 θ_col φ ≠ gaussianPLRVFormula v n 1 := by
    rw [hplrv_col, hplrv_true]
    have h3pos : (0 : ℝ) < Real.sqrt 3 := by positivity
    linarith
  have hinv_col :
      hemisphereToNoise ‖v‖ (θ_col, φ) = (-(Real.sqrt 3 / 4) - 1 / 2, 15 / 4) := by
    rw [hemisphereToNoise_def, hv_norm]
    ext
    · dsimp only
      have hrearr :
          Real.sqrt 3 * 1 / 2 * (Real.cos φ / Real.sin φ) * Real.sin θ_col - 1 / 2 =
            (Real.sqrt 3 / 2) * ((Real.cos φ * Real.sin θ_col) / Real.sin φ) - 1 / 2 := by
        ring
      rw [hrearr, ← h2, ← h3]
      field_simp [hsqrt3_ne]
      ring
    · dsimp only
      rw [← h1, ← h3]
      field_simp [hsqrt3_ne]
      norm_num
  have hinv_ne :
      hemisphereToNoise ‖v‖ (θ_col, φ) ≠
        (noiseParallel v n, Real.sqrt (noiseOrthNormSq v n)) := by
    rw [hinv_col, hpar, horth_norm]
    intro heq
    have h2eq := congrArg Prod.snd heq
    norm_num at h2eq
  exact ⟨hplrv_col, hplrv_ne, hinv_col, hinv_ne⟩

end HemispherePLRV

end Papers.arxiv_2608_01412
