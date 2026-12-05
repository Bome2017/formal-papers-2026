module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maha Daoud, Hichem Hajaiej, "Lower and
   Upper Bounds for Sums of Eigenvalues of the Fractional-Logarithmic Laplacian",
   arXiv:2603.14250, https://arxiv.org/abs/2603.14250v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14250.CutoffEstimates

import Papers.arxiv_2603_14250.BoundaryLayerEnergy
import Papers.arxiv_2603_14250.FracLogKernel

/-!
# Ball Symbol Integral and Cutoff Remainder Bounds (Lemma 3.1)

This module evaluates the ball integral $\mathcal{M}_{s,\ln}(r) = \int_{B_r} |z|^{2s} \ln |z|^2\,dz$
(equation `(3.4)` of `arXiv:2603.14250v2`), defines the modulated plane-wave cutoff
$v_\sigma(z, x) = w_\sigma(x) e^{-i\langle x, z\rangle}$ and the cutoff remainder
$\Psi_{s,\ln}(r, \sigma)$ (equation `(3.3)`), and proves the three-regime remainder estimate
`(3.5)` and coupled regime bound `(eq:psi-coupled)` of Lemma 3.1 on $0 < s < 1$.

## Main declarations

- `Papers.arxiv_2603_14250.ballSymbolIntegral`: closed-form symbol integral
  $\mathcal{M}_{s,\ln}(r)$ (equation `(3.4)`).
- `Papers.arxiv_2603_14250.planeWaveCutoff`,
  `Papers.arxiv_2603_14250.cutoffRemainder`: plane-wave test function $v_\sigma(z, x)$ and
  exact cutoff remainder $\Psi_{s,\ln}(r, \sigma)$ (equation `(3.3)`).
- `Papers.arxiv_2603_14250.lemma_3_1`: Lemma 3.1 equations `(3.3)`, `(3.4)`, and `(3.5)`
  bounding $|\Psi_{s,\ln}(r, \sigma)|$ across the three regimes $s < 1/2$, $s = 1/2$, and
  $1/2 < s < 1$.
- `Papers.arxiv_2603_14250.lemma_3_1_coupled`: coupled regime `(eq:psi-coupled)` showing
  $|\Psi_{s,\ln}(r, \sigma)| \le C_1 r^{n+2s} \sigma$ for $\sigma = c_0 r^{-\beta}$ with
  $0 < \beta < \min\{1, 2s\}$.

## Source correspondence

Corresponds to `arXiv:2603.14250v2` (`..._With_Numerical_Part_V2-26aout2026.tex`,
`lines 912–971`):
- Section 3: `planeWaveCutoff`.
- `\label{Lemma 3.1}`, equations `(3.3)`–`(3.5)` and `(eq:psi-coupled)`: `ballSymbolIntegral`,
  `cutoffRemainder`, `lemma_3_1`, `lemma_3_1_coupled`.
-/

public section
noncomputable section

open Filter FractionalLogLaplacian MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2603_14250

section BallSymbolAndPlaneWave

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Equation `(3.4)`: ball integral
`𝓜_{s,ln}(r) = n ω_n r^{n + 2s} (ln(r^2) / (n + 2s) - 2 / (n + 2s)^2)`. -/
def ballSymbolIntegral (s r : ℝ) : ℝ :=
  (Module.finrank ℝ E : ℝ) * unitBallVolume E * r ^ ((Module.finrank ℝ E : ℝ) + 2 * s) *
    (Real.log (r ^ 2) / ((Module.finrank ℝ E : ℝ) + 2 * s) -
      2 / ((Module.finrank ℝ E : ℝ) + 2 * s) ^ 2)

/-- Definitional unfolding of `ballSymbolIntegral`. -/
theorem ballSymbolIntegral_def (s r : ℝ) :
    ballSymbolIntegral E s r =
      (Module.finrank ℝ E : ℝ) * unitBallVolume E * r ^ ((Module.finrank ℝ E : ℝ) + 2 * s) *
        (Real.log (r ^ 2) / ((Module.finrank ℝ E : ℝ) + 2 * s) -
          2 / ((Module.finrank ℝ E : ℝ) + 2 * s) ^ 2) := by
  unfold ballSymbolIntegral; rfl

variable {E}

/-- Evaluation of `∫ z in ball 0 r, fracLogSymbol s z` as `ballSymbolIntegral E s r` for
`0 < s` and `0 < r`. -/
theorem integral_fracLogSymbol_ball_eq_ballSymbolIntegral (hd : 1 ≤ Module.finrank ℝ E)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ∫ z in ball (0 : E) r, fracLogSymbol s z = ballSymbolIntegral E s r := by
  rw [ballSymbolIntegral_def, unitBallVolume_def]
  exact integral_fracLogSymbol_ball hd hs hr

/-- Positivity of `ballSymbolIntegral E s r` for `1 ≤ finrank ℝ E`, `0 < s`,
and `Real.exp 1 ≤ r`. -/
theorem ballSymbolIntegral_pos (hd : 1 ≤ Module.finrank ℝ E) {s r : ℝ} (hs : 0 < s)
    (hr : Real.exp 1 ≤ r) : 0 < ballSymbolIntegral E s r := by
  have hd1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr (by omega)
  have hω_pos : 0 < unitBallVolume E := unitBallVolume_pos hd
  have hr_pos : 0 < r := (Real.exp_pos 1).trans_le hr
  have hlog_ge : 1 ≤ Real.log r := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hr
    rwa [Real.log_exp] at h1
  have hlog_sq : 2 ≤ Real.log (r ^ 2) := by
    rw [Real.log_pow]
    push_cast
    linarith
  have hden1 : 1 < (Module.finrank ℝ E : ℝ) + 2 * s := by linarith
  have hden_pos : 0 < (Module.finrank ℝ E : ℝ) + 2 * s := by positivity
  have hdiff_pos : 0 < Real.log (r ^ 2) / ((Module.finrank ℝ E : ℝ) + 2 * s) -
      2 / ((Module.finrank ℝ E : ℝ) + 2 * s) ^ 2 := by
    rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hden_pos) hden_pos]
    nlinarith [sq_pos_of_pos hden_pos]
  unfold ballSymbolIntegral
  positivity

/-- Modulated plane-wave cutoff `v_σ(z, x) = w_σ(x) * exp (-i * ⟪x, z⟫_ℝ)` (Section 3). -/
def planeWaveCutoff (Ω : Set E) (σ : ℝ) (z x : E) : ℂ :=
  (domainCutoff Ω σ x : ℂ) * Complex.exp (-Complex.I * (⟪x, z⟫_ℝ : ℂ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `planeWaveCutoff`. -/
theorem planeWaveCutoff_def (Ω : Set E) (σ : ℝ) (z x : E) :
    planeWaveCutoff Ω σ z x =
      (domainCutoff Ω σ x : ℂ) * Complex.exp (-Complex.I * (⟪x, z⟫_ℝ : ℂ)) := by
  unfold planeWaveCutoff; rfl

/-- Fourier transform of the modulated plane-wave cutoff:
`bochnerFourier (planeWaveCutoff Ω σ z) ξ = bochnerFourier w_σ (ξ + z)`. -/
theorem bochnerFourier_planeWaveCutoff (Ω : Set E) (σ : ℝ) (z ξ : E) :
    bochnerFourier (planeWaveCutoff Ω σ z) ξ =
      bochnerFourier (fun x : E ↦ (domainCutoff Ω σ x : ℂ)) (ξ + z) := by
  rw [bochnerFourier_def, bochnerFourier_def]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [planeWaveCutoff, smul_eq_mul (α := ℂ)]
  calc Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) *
        ((domainCutoff Ω σ x : ℂ) * Complex.exp (-Complex.I * (⟪x, z⟫_ℝ : ℂ)))
      = (Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) *
          Complex.exp (-Complex.I * (⟪x, z⟫_ℝ : ℂ))) * (domainCutoff Ω σ x : ℂ) := by ring
    _ = Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I + -Complex.I * (⟪x, z⟫_ℝ : ℂ)) *
          (domainCutoff Ω σ x : ℂ) := by rw [← Complex.exp_add]
    _ = Complex.exp (-(⟪x, ξ + z⟫_ℝ : ℂ) * Complex.I) * (domainCutoff Ω σ x : ℂ) := by
          rw [inner_add_right]
          push_cast
          congr 2
          ring

/-- Cutoff remainder `Ψ_{s,ln}(r, σ)` in Lemma 3.1 (equation `(3.3)`). -/
def cutoffRemainder (Ω : Set E) (s r σ : ℝ) : ℝ :=
  (∫ z in ball (0 : E) r,
    ∫ ξ : E, fracLogSymbol s ξ *
      ‖bochnerFourier (planeWaveCutoff Ω σ z) ξ‖ ^ 2) -
    ballSymbolIntegral E s r * ∫ y in Ω, (domainCutoff Ω σ y) ^ 2

/-- Definitional unfolding of `cutoffRemainder`. -/
theorem cutoffRemainder_def (Ω : Set E) (s r σ : ℝ) :
    cutoffRemainder Ω s r σ =
      (∫ z in ball (0 : E) r,
        ∫ ξ : E, fracLogSymbol s ξ *
          ‖bochnerFourier (planeWaveCutoff Ω σ z) ξ‖ ^ 2) -
        ballSymbolIntegral E s r * ∫ y in Ω, (domainCutoff Ω σ y) ^ 2 := by
  unfold cutoffRemainder; rfl

end BallSymbolAndPlaneWave

section Lemma31

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma measurable_fracLogSymbol (s : ℝ) : Measurable (fracLogSymbol s : E → ℝ) := by
  have h1 : Measurable (fun ξ : E ↦ ‖ξ‖ ^ (2 * s)) := measurable_norm.pow_const (2 * s)
  have h2 : Measurable (fun ξ : E ↦ Real.log (‖ξ‖ ^ 2)) :=
    (Real.measurable_log.comp (measurable_id.pow_const 2)).comp measurable_norm
  exact h1.mul h2

private lemma volume_real_ball_eq (hd : 1 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r) :
    volume.real (ball (0 : E) r) = unitBallVolume E * r ^ (Module.finrank ℝ E : ℝ) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) hd
  rw [unitBallVolume_def, measureReal_def, Measure.addHaar_ball volume (0 : E) hr.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _), Real.rpow_natCast,
    ← measureReal_def, mul_comm]

private lemma integrableOn_fracLogSymbol_ball {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (r : ℝ) :
    IntegrableOn (fun z : E ↦ fracLogSymbol s z) (ball (0 : E) r) volume := by
  obtain ⟨C₀, hC₀_pos, hsym⟩ :=
    FractionalLogLaplacian.exists_const_abs_fracLogSymbol_le (E := E) hs0 hs1
  refine (integrableOn_const (C := C₀ * (1 + r ^ 2)) measure_ball_lt_top.ne).mono'
    (measurable_fracLogSymbol (E := E) s).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  rw [Real.norm_eq_abs]
  have hz_le : ‖z‖ ≤ r := (mem_ball_zero_iff.mp hz).le
  have h1 : ‖z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_le 2
  exact (hsym z).trans (mul_le_mul_of_nonneg_left (by linarith) hC₀_pos.le)

private lemma integrableOn_planeWave_energy_ball {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {s r σ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hσ_pos : 0 < σ) :
    IntegrableOn (fun z : E ↦
      ∫ ξ : E, fracLogSymbol s (ξ - z) *
        ‖bochnerFourier (fun x : E ↦ (domainCutoff Ω σ x : ℂ)) ξ‖ ^ 2)
      (ball (0 : E) r) volume := by
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hΩ_fin : volume Ω ≠ ⊤ := hΩ_bdd.measure_lt_top.ne
  let w : E → ℝ := domainCutoff Ω σ
  let wc : E → ℂ := fun x ↦ (w x : ℂ)
  have hw_lip := lipschitzWith_domainCutoff Ω hσ_pos
  have hwc_cont : Continuous wc := Complex.continuous_ofReal.comp hw_lip.continuous
  have hw_bound : ∀ x, |w x| ≤ 1 := fun x ↦
    abs_le.mpr ⟨by linarith [domainCutoff_nonneg Ω σ x], domainCutoff_le_one Ω σ x⟩
  have hwc_le : ∀ x : E, ‖wc x‖ ≤ Ω.indicator (fun _ : E ↦ (1 : ℝ)) x := fun x ↦ by
    by_cases hx : x ∈ Ω
    · simp [indicator_of_mem hx, wc, Complex.norm_real, hw_bound x]
    · dsimp only [wc, w]
      rw [indicator_of_notMem hx, domainCutoff_eq_zero_of_notMem σ hx]
      simp
  have hwc_int : Integrable wc volume :=
    ((integrableOn_const (C := (1 : ℝ)) hΩ_fin).integrable_indicator hΩ_meas).mono'
      hwc_cont.aestronglyMeasurable (Eventually.of_forall hwc_le)
  have hwc_mem : MemLp wc 2 volume := by
    refine (memLp_indicator_const 2 hΩ_meas.nullMeasurableSet (1 : ℂ) (Or.inr hΩ_fin)).mono
      hwc_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · simpa [indicator_of_mem hx] using hwc_le x
    · simpa [indicator_of_notMem hx] using hwc_le x
  have hwc_hat_mem : MemLp (bochnerFourier wc) 2 volume :=
    hwc_int.memLp_bochnerFourier_two hwc_mem
  have hhat_sq_int : Integrable (fun ξ : E ↦ ‖bochnerFourier wc ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hwc_hat_mem.aestronglyMeasurable).mp hwc_hat_mem
  have hdiff_supp : ∀ (e : E), ‖e‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) σ,
      volume {x : E | w (x + t • e) ≠ w x} ≤ ENNReal.ofReal (2 * volume.real Ω) := by
    intro e _ t _
    have hsub : {x : E | w (x + t • e) ≠ w x} ⊆ Ω ∪ ((fun x : E ↦ x + t • e) ⁻¹' Ω) := by
      intro x hx
      by_contra hnot
      rw [mem_union, not_or, mem_preimage] at hnot
      exact hx ((domainCutoff_eq_zero_of_notMem σ hnot.2).trans
        (domainCutoff_eq_zero_of_notMem σ hnot.1).symm)
    have hpre : volume ((fun x : E ↦ x + t • e) ⁻¹' Ω) = volume Ω :=
      (measurePreserving_add_right volume (t • e)).measure_preimage hΩ_meas.nullMeasurableSet
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
    rw [hpre, ← two_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, measureReal_def,
      ENNReal.ofReal_toReal hΩ_fin]
  have hgrad_int : Integrable (fun ξ : E ↦ ‖ξ‖ ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2) volume :=
    (integral_norm_sq_mul_bochnerFourier_le_of_lipschitz hΩ_meas hΩ_fin zero_le_one hw_bound
      hw_lip (fun x hx ↦ domainCutoff_eq_zero_of_notMem σ hx) hσ_pos (by positivity)
      hdiff_supp).1
  obtain ⟨C₀, hC₀_pos, hsym_quad⟩ :=
    FractionalLogLaplacian.exists_const_abs_fracLogSymbol_le (E := E) hs0 hs1
  let dom : E → ℝ := fun ξ ↦
    C₀ * (1 + 2 * r ^ 2) * ‖bochnerFourier wc ξ‖ ^ 2 +
      2 * C₀ * (‖ξ‖ ^ 2 * ‖bochnerFourier wc ξ‖ ^ 2)
  have hdom_int : Integrable dom volume :=
    (hhat_sq_int.const_mul (C₀ * (1 + 2 * r ^ 2))).add (hgrad_int.const_mul (2 * C₀))
  have hprod_dom : Integrable (fun p : E × E ↦ (1 : ℝ) * dom p.2)
      ((volume.restrict (ball (0 : E) r)).prod volume) :=
    (integrableOn_const measure_ball_lt_top.ne).mul_prod hdom_int
  have hmeas : AEStronglyMeasurable (fun p : E × E ↦
      fracLogSymbol s (p.2 - p.1) * ‖bochnerFourier wc p.2‖ ^ 2)
      ((volume.restrict (ball (0 : E) r)).prod volume) :=
    (((measurable_fracLogSymbol (E := E) s).comp
      (continuous_snd.sub continuous_fst).measurable).aestronglyMeasurable.mul
      (hwc_hat_mem.aestronglyMeasurable.comp_snd.norm.pow 2))
  have hfst : ∀ᵐ p : E × E ∂((volume.restrict (ball (0 : E) r)).prod volume),
      p.1 ∈ ball (0 : E) r :=
    MeasureTheory.QuasiMeasurePreserving.ae MeasureTheory.Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_ball)
  have hfub_int : Integrable (fun p : E × E ↦
      fracLogSymbol s (p.2 - p.1) * ‖bochnerFourier wc p.2‖ ^ 2)
      ((volume.restrict (ball (0 : E) r)).prod volume) := by
    refine hprod_dom.mono' hmeas ?_
    filter_upwards [hfst] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖bochnerFourier wc p.2‖), one_mul]
    have hz_lt : ‖p.1‖ < r := mem_ball_zero_iff.mp hp
    have hnorm_sq : ‖p.2 - p.1‖ ^ 2 ≤ 2 * ‖p.2‖ ^ 2 + 2 * r ^ 2 := by
      have h1 : ‖p.2 - p.1‖ ≤ ‖p.2‖ + ‖p.1‖ := norm_sub_le p.2 p.1
      nlinarith [norm_nonneg (p.2 - p.1), norm_nonneg p.2, norm_nonneg p.1,
        sq_nonneg (‖p.2‖ - ‖p.1‖)]
    have hsym_le : |fracLogSymbol s (p.2 - p.1)| ≤
        C₀ * (1 + 2 * r ^ 2) + 2 * C₀ * ‖p.2‖ ^ 2 := by
      have h1 := hsym_quad (p.2 - p.1)
      have h2 : C₀ * (1 + ‖p.2 - p.1‖ ^ 2) ≤ C₀ * (1 + (2 * ‖p.2‖ ^ 2 + 2 * r ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC₀_pos.le
      linarith
    calc |fracLogSymbol s (p.2 - p.1)| * ‖bochnerFourier wc p.2‖ ^ 2
        ≤ (C₀ * (1 + 2 * r ^ 2) + 2 * C₀ * ‖p.2‖ ^ 2) * ‖bochnerFourier wc p.2‖ ^ 2 := by
          gcongr
      _ = dom p.2 := by dsimp [dom]; ring
  exact hfub_int.integral_prod_left

/-- Active Lemma 3.1 (`arXiv:2603.14250v2`, equations `(3.3)`, `(3.4)`, `(3.5)`): for
`1 ≤ finrank ℝ E`, a bounded nonempty open domain `Ω` satisfying the boundary-layer volume bound
`|Ω_t| ≤ C_Ω t` on `(0, t₀]`, and `0 < s < 1`, there exists `C > 0` such that for all `r ≥ e`
and `0 < σ ≤ min (t₀ / 2) (1 / 2)`, the modulated plane-wave energy satisfies `(3.3)` and `(3.4)`
with the three-regime remainder bound `(3.5)`. -/
theorem lemma_3_1 (hd : 1 ≤ Module.finrank ℝ E) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {t₀ CΩ : ℝ} (ht₀ : 0 < t₀) (hCΩ : 0 ≤ CΩ)
    (hbl : ∀ t ∈ Ioc (0 : ℝ) t₀, volume.real (boundaryLayer Ω t) ≤ CΩ * t) :
    ∃ C > 0, ∀ {r σ : ℝ}, Real.exp 1 ≤ r → 0 < σ → σ ≤ min (t₀ / 2) (1 / 2) →
      (∫ z in ball (0 : E) r,
        ∫ ξ : E, fracLogSymbol s ξ *
          ‖bochnerFourier (planeWaveCutoff Ω σ z) ξ‖ ^ 2) =
        ballSymbolIntegral E s r * (∫ y in Ω, (domainCutoff Ω σ y) ^ 2) +
          cutoffRemainder Ω s r σ ∧
      (∫ z in ball (0 : E) r, fracLogSymbol s z) = ballSymbolIntegral E s r ∧
      0 < ballSymbolIntegral E s r ∧
      |cutoffRemainder Ω s r σ| ≤
        C * r ^ (Module.finrank ℝ E : ℝ) *
          (if s < 1 / 2 then 1
           else if s = 1 / 2 then (1 + |Real.log σ|) ^ 2
           else σ ^ (1 - 2 * s) * (1 + |Real.log σ|)) := by
  obtain ⟨C_K, hCK_pos, h_ker_diff⟩ :=
    abs_integral_fracLogSymbol_sub_planeWave_le (E := E) hd hs0 hs1
  obtain ⟨C_E, hCE_pos, h_ker_E⟩ :=
    boundaryLayer_kernel_integral_bound hd hΩ_open hΩ_ne hΩ_bdd hs0 hs1 ht₀
      (show 0 < CΩ + 1 by positivity) (fun t ht ↦ (hbl t ht).trans (by nlinarith [ht.1]))
  have hω_pos : 0 < unitBallVolume E := unitBallVolume_pos hd
  let C : ℝ := unitBallVolume E * C_K * C_E
  refine ⟨C, by positivity, fun {r σ} hr hσ_pos hσ_le ↦ ?_⟩
  have hr_pos : 0 < r := (Real.exp_pos 1).trans_le hr
  have h33 : (∫ z in ball (0 : E) r,
      ∫ ξ : E, fracLogSymbol s ξ *
        ‖bochnerFourier (planeWaveCutoff Ω σ z) ξ‖ ^ 2) =
      ballSymbolIntegral E s r * (∫ y in Ω, (domainCutoff Ω σ y) ^ 2) +
        cutoffRemainder Ω s r σ := by
    rw [cutoffRemainder_def]
    ring
  have h34_eq : (∫ z in ball (0 : E) r, fracLogSymbol s z) = ballSymbolIntegral E s r :=
    integral_fracLogSymbol_ball_eq_ballSymbolIntegral hd hs0 hr_pos
  have h34_pos : 0 < ballSymbolIntegral E s r := ballSymbolIntegral_pos hd hs0 hr
  refine ⟨h33, h34_eq, h34_pos, ?_⟩
  obtain ⟨hint_ker, h_ker_bd⟩ := h_ker_E hσ_pos hσ_le
  let wc : E → ℂ := fun x ↦ (domainCutoff Ω σ x : ℂ)
  let E_σ : ℝ := ∫ h : E,
    (1 + |Real.log ‖h‖|) * ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) *
      ∫ x : E, (domainCutoff Ω σ (x + h) - domainCutoff Ω σ x) ^ 2
  let P : ℝ :=
    if s < 1 / 2 then 1
    else if s = 1 / 2 then (1 + |Real.log σ|) ^ 2
    else σ ^ (1 - 2 * s) * (1 + |Real.log σ|)
  have h_shift : ∀ z : E,
      (∫ ξ : E, fracLogSymbol s ξ * ‖bochnerFourier (planeWaveCutoff Ω σ z) ξ‖ ^ 2) =
        ∫ ξ : E, fracLogSymbol s (ξ - z) * ‖bochnerFourier wc ξ‖ ^ 2 := by
    intro z
    have h_eq : (fun ξ : E ↦ fracLogSymbol s ξ *
          ‖bochnerFourier (planeWaveCutoff Ω σ z) ξ‖ ^ 2) =
        fun ξ : E ↦ fracLogSymbol s ((ξ + z) - z) * ‖bochnerFourier wc (ξ + z)‖ ^ 2 := by
      ext ξ
      rw [bochnerFourier_planeWaveCutoff, add_sub_cancel_right]
    rw [h_eq, integral_add_right_eq_self
      (fun ξ : E ↦ fracLogSymbol s (ξ - z) * ‖bochnerFourier wc ξ‖ ^ 2) z]
  have hint_left : IntegrableOn (fun z : E ↦
      ∫ ξ : E, fracLogSymbol s (ξ - z) * ‖bochnerFourier wc ξ‖ ^ 2) (ball (0 : E) r) volume :=
    integrableOn_planeWave_energy_ball hΩ_open hΩ_bdd hs0 hs1 hσ_pos
  have hint_right : IntegrableOn (fun z : E ↦
      fracLogSymbol s z * ∫ y in Ω, (domainCutoff Ω σ y) ^ 2) (ball (0 : E) r) volume :=
    (integrableOn_fracLogSymbol_ball hs0 hs1 r).mul_const _
  have h_rem_eq : cutoffRemainder Ω s r σ = ∫ z in ball (0 : E) r,
      ((∫ ξ : E, fracLogSymbol s (ξ - z) * ‖bochnerFourier wc ξ‖ ^ 2) -
        fracLogSymbol s z * ∫ y in Ω, (domainCutoff Ω σ y) ^ 2) := by
    rw [cutoffRemainder_def]
    have h_lhs : (∫ z in ball (0 : E) r,
        ∫ ξ : E, fracLogSymbol s ξ * ‖bochnerFourier (planeWaveCutoff Ω σ z) ξ‖ ^ 2) =
        ∫ z in ball (0 : E) r,
          ∫ ξ : E, fracLogSymbol s (ξ - z) * ‖bochnerFourier wc ξ‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_ball fun z _ ↦ h_shift z
    have h_rhs : ballSymbolIntegral E s r * (∫ y in Ω, (domainCutoff Ω σ y) ^ 2) =
        ∫ z in ball (0 : E) r,
          fracLogSymbol s z * (∫ y in Ω, (domainCutoff Ω σ y) ^ 2) := by
      rw [← h34_eq, ← integral_mul_const]
    rw [h_lhs, h_rhs, ← integral_sub hint_left hint_right]
  rw [h_rem_eq, ← Real.norm_eq_abs]
  calc ‖∫ z in ball (0 : E) r,
        ((∫ ξ : E, fracLogSymbol s (ξ - z) * ‖bochnerFourier wc ξ‖ ^ 2) -
          fracLogSymbol s z * ∫ y in Ω, (domainCutoff Ω σ y) ^ 2)‖
      ≤ ∫ z in ball (0 : E) r,
          ‖(∫ ξ : E, fracLogSymbol s (ξ - z) * ‖bochnerFourier wc ξ‖ ^ 2) -
            fracLogSymbol s z * ∫ y in Ω, (domainCutoff Ω σ y) ^ 2‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ in ball (0 : E) r, (C_K * E_σ) := by
        refine setIntegral_mono_on (hint_left.sub hint_right).norm
          (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun z _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact h_ker_diff hΩ_open hΩ_bdd hσ_pos hint_ker z
    _ = (C_K * E_σ) * volume.real (ball (0 : E) r) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ = unitBallVolume E * C_K * r ^ (Module.finrank ℝ E : ℝ) * E_σ := by
        rw [volume_real_ball_eq hd hr_pos]; ring
    _ ≤ unitBallVolume E * C_K * r ^ (Module.finrank ℝ E : ℝ) * (C_E * P) := by
        have h_pre_nn : 0 ≤ unitBallVolume E * C_K * r ^ (Module.finrank ℝ E : ℝ) := by
          positivity
        exact mul_le_mul_of_nonneg_left h_ker_bd h_pre_nn
    _ = C * r ^ (Module.finrank ℝ E : ℝ) * P := by
        dsimp [C]; ring

/-- Coupled-regime specialization `(eq:psi-coupled)` of Lemma 3.1 (`arXiv:2603.14250v2`):
setting `σ = c₀ * r ^ (-β)` with `c₀ > 0` and `0 < β < min 1 (2 * s)`, for all sufficiently
large `r` one obtains `|Ψ_{s,ln}(r, σ)| ≤ C₁ r^{n + 2s} σ`. -/
theorem lemma_3_1_coupled (hd : 1 ≤ Module.finrank ℝ E) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {t₀ CΩ : ℝ} (ht₀ : 0 < t₀) (hCΩ : 0 ≤ CΩ)
    (hbl : ∀ t ∈ Ioc (0 : ℝ) t₀, volume.real (boundaryLayer Ω t) ≤ CΩ * t)
    {c₀ β : ℝ} (hc₀ : 0 < c₀) (hβ0 : 0 < β) (hβ_lt : β < min 1 (2 * s)) :
    ∃ r₀ > 0, ∃ C₁ > 0, ∀ {r : ℝ}, r₀ ≤ r →
      let σ : ℝ := c₀ * r ^ (-β)
      0 < σ ∧ σ ≤ min (t₀ / 2) (1 / 2) ∧
      (∫ z in ball (0 : E) r,
        ∫ ξ : E, fracLogSymbol s ξ *
          ‖bochnerFourier (planeWaveCutoff Ω σ z) ξ‖ ^ 2) =
        ballSymbolIntegral E s r * (∫ y in Ω, (domainCutoff Ω σ y) ^ 2) +
          cutoffRemainder Ω s r σ ∧
      0 < ballSymbolIntegral E s r ∧
      |cutoffRemainder Ω s r σ| ≤
        C₁ * r ^ ((Module.finrank ℝ E : ℝ) + 2 * s) * σ := by
  have hβ1 : β < 1 := hβ_lt.trans_le (min_le_left _ _)
  have hβ2s : β < 2 * s := hβ_lt.trans_le (min_le_right _ _)
  obtain ⟨C, hC_pos, h31⟩ := lemma_3_1 hd hΩ_open hΩ_ne hΩ_bdd hs0 hs1 ht₀ hCΩ hbl
  let m₀ : ℝ := min (t₀ / 2) (1 / 2)
  have hm₀_pos : 0 < m₀ := lt_min (half_pos ht₀) (by norm_num)
  have hm₀_le : m₀ ≤ 1 / 2 := min_le_right _ _
  let r₀ : ℝ := max (Real.exp 1) ((c₀ / m₀) ^ (1 / β))
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (Real.exp_pos 1) (le_max_left _ _)
  let K₀ : ℝ := 1 + β + |Real.log c₀|
  have hK₀_pos : 0 < K₀ := by positivity
  let M_piece : ℝ :=
    1 + (2 * K₀ / (1 - β)) ^ 2 + c₀ ^ (1 - 2 * s) * K₀ / (2 * s * (1 - β))
  have h1β_pos : 0 < 1 - β := by linarith
  have hM_pos : 0 < M_piece := by dsimp [M_piece]; positivity
  let C₁ : ℝ := C * (M_piece / c₀)
  refine ⟨r₀, hr₀_pos, C₁, by positivity, fun {r} hr₀ ↦ ?_⟩
  intro σ
  have hr_exp : Real.exp 1 ≤ r := (le_max_left _ _).trans hr₀
  have hr_pos : 0 < r := (Real.exp_pos 1).trans_le hr_exp
  have hr_ge1 : 1 ≤ r := (Real.one_le_exp zero_le_one).trans hr_exp
  have hlogr_ge1 : 1 ≤ Real.log r := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hr_exp
    rwa [Real.log_exp] at h1
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hσ_le : σ ≤ m₀ := by
    have h_base : (c₀ / m₀) ^ (1 / β) ≤ r := (le_max_right _ _).trans hr₀
    have h_rpow : c₀ / m₀ ≤ r ^ β := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h_base hβ0.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one] at h1
    have hσ_eq : σ = c₀ / r ^ β := by
      dsimp [σ]
      rw [Real.rpow_neg hr_pos.le, div_eq_mul_inv]
    rw [hσ_eq, div_le_iff₀ (Real.rpow_pos_of_pos hr_pos β)]
    linarith [(div_le_iff₀ hm₀_pos).mp h_rpow]
  obtain ⟨h33, _, h34_pos, h_rem⟩ := h31 hr_exp hσ_pos hσ_le
  refine ⟨hσ_pos, hσ_le, h33, h34_pos, ?_⟩
  have hσ_lt1 : σ < 1 := hσ_le.trans_lt (hm₀_le.trans_lt (by norm_num))
  have hlogσ_nonpos : Real.log σ ≤ 0 := Real.log_nonpos hσ_pos.le hσ_lt1.le
  have hlogσ_eq : Real.log σ = Real.log c₀ - β * Real.log r := by
    dsimp [σ]
    rw [Real.log_mul hc₀.ne' (Real.rpow_pos_of_pos hr_pos _).ne', Real.log_rpow hr_pos]
    ring
  have h_abs_logσ : 1 + |Real.log σ| ≤ K₀ * Real.log r := by
    rw [abs_of_nonpos hlogσ_nonpos, hlogσ_eq]
    have hneg_c0 : -Real.log c₀ ≤ |Real.log c₀| := neg_le_abs _
    have h1_le : (1 : ℝ) ≤ 1 * Real.log r := by linarith
    have hc_le : |Real.log c₀| ≤ |Real.log c₀| * Real.log r :=
      le_mul_of_one_le_right (abs_nonneg _) hlogr_ge1
    dsimp [K₀]
    linarith
  have hlog_le_rpow : ∀ {α : ℝ}, 0 < α → Real.log r ≤ r ^ α / α := by
    intro α hα
    have h1 := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr_pos α)).trans
      (sub_le_self _ zero_le_one)
    rw [Real.log_rpow hr_pos α] at h1
    exact (le_div_iff₀' hα).mpr h1
  let P : ℝ :=
    if s < 1 / 2 then 1
    else if s = 1 / 2 then (1 + |Real.log σ|) ^ 2
    else σ ^ (1 - 2 * s) * (1 + |Real.log σ|)
  have hP_le : P ≤ M_piece * r ^ (2 * s - β) := by
    dsimp [P]
    split_ifs with hs_lt hs_eq
    · have h1 : 1 ≤ r ^ (2 * s - β) := Real.one_le_rpow hr_ge1 (by linarith)
      have h2 : 1 ≤ M_piece := by
        dsimp [M_piece]
        linarith [sq_nonneg (2 * K₀ / (1 - β)),
          show 0 ≤ c₀ ^ (1 - 2 * s) * K₀ / (2 * s * (1 - β)) by positivity]
      nlinarith
    · let α : ℝ := (1 - β) / 2
      have hα : 0 < α := by dsimp [α]; linarith
      have h_lin : 1 + |Real.log σ| ≤ (2 * K₀ / (1 - β)) * r ^ α := by
        calc 1 + |Real.log σ| ≤ K₀ * Real.log r := h_abs_logσ
          _ ≤ K₀ * (r ^ α / α) := mul_le_mul_of_nonneg_left (hlog_le_rpow hα) hK₀_pos.le
          _ = (2 * K₀ / (1 - β)) * r ^ α := by
              dsimp [α]
              rw [div_div_eq_mul_div]
              ring
      have h_sq : (1 + |Real.log σ|) ^ 2 ≤ (2 * K₀ / (1 - β)) ^ 2 * r ^ (2 * s - β) := by
        have h1 := pow_le_pow_left₀ (by positivity) h_lin 2
        rw [mul_pow, ← Real.rpow_natCast (r ^ α) 2, ← Real.rpow_mul hr_pos.le] at h1
        refine h1.trans_eq ?_
        congr 2
        dsimp [α]
        rw [hs_eq]
        ring
      have h_coef : (2 * K₀ / (1 - β)) ^ 2 ≤ M_piece := by
        dsimp [M_piece]
        linarith [show 0 ≤ c₀ ^ (1 - 2 * s) * K₀ / (2 * s * (1 - β)) by positivity]
      exact h_sq.trans (mul_le_mul_of_nonneg_right h_coef (Real.rpow_nonneg hr_pos.le _))
    · let γ : ℝ := 2 * s * (1 - β)
      have hγ : 0 < γ := by dsimp [γ]; positivity
      have hσ_pow : σ ^ (1 - 2 * s) = c₀ ^ (1 - 2 * s) * r ^ (β * (2 * s - 1)) := by
        dsimp [σ]
        rw [Real.mul_rpow hc₀.le (Real.rpow_nonneg hr_pos.le _), ← Real.rpow_mul hr_pos.le]
        congr 2
        ring
      have h_lin : 1 + |Real.log σ| ≤ (K₀ / γ) * r ^ γ := by
        calc 1 + |Real.log σ| ≤ K₀ * Real.log r := h_abs_logσ
          _ ≤ K₀ * (r ^ γ / γ) := mul_le_mul_of_nonneg_left (hlog_le_rpow hγ) hK₀_pos.le
          _ = (K₀ / γ) * r ^ γ := by ring
      have h_prod : σ ^ (1 - 2 * s) * (1 + |Real.log σ|) ≤
          (c₀ ^ (1 - 2 * s) * K₀ / (2 * s * (1 - β))) * r ^ (2 * s - β) := by
        calc σ ^ (1 - 2 * s) * (1 + |Real.log σ|)
            ≤ (c₀ ^ (1 - 2 * s) * r ^ (β * (2 * s - 1))) * ((K₀ / γ) * r ^ γ) := by
              rw [hσ_pow]
              gcongr
          _ = (c₀ ^ (1 - 2 * s) * K₀ / γ) * (r ^ (β * (2 * s - 1)) * r ^ γ) := by ring
          _ = (c₀ ^ (1 - 2 * s) * K₀ / (2 * s * (1 - β))) * r ^ (2 * s - β) := by
              rw [← Real.rpow_add hr_pos]
              dsimp [γ]
              congr 2
              ring
      have h_coef : c₀ ^ (1 - 2 * s) * K₀ / (2 * s * (1 - β)) ≤ M_piece := by
        dsimp [M_piece]
        linarith [sq_nonneg (2 * K₀ / (1 - β))]
      exact h_prod.trans (mul_le_mul_of_nonneg_right h_coef (Real.rpow_nonneg hr_pos.le _))
  calc |cutoffRemainder Ω s r σ|
      ≤ C * r ^ (Module.finrank ℝ E : ℝ) * P := h_rem
    _ ≤ C * r ^ (Module.finrank ℝ E : ℝ) * (M_piece * r ^ (2 * s - β)) := by gcongr
    _ = C * (M_piece / c₀ * c₀) * (r ^ (Module.finrank ℝ E : ℝ) * r ^ (2 * s - β)) := by
        rw [div_mul_cancel₀ M_piece hc₀.ne']
        ring
    _ = C₁ * (r ^ (Module.finrank ℝ E : ℝ) * r ^ (2 * s - β)) * c₀ := by
        dsimp [C₁]
        ring
    _ = C₁ * (r ^ ((Module.finrank ℝ E : ℝ) + 2 * s) * r ^ (-β)) * c₀ := by
        rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos,
          show (Module.finrank ℝ E : ℝ) + (2 * s - β) = (Module.finrank ℝ E : ℝ) + 2 * s + -β by
            ring]
    _ = C₁ * r ^ ((Module.finrank ℝ E : ℝ) + 2 * s) * σ := by
        dsimp [σ]
        ring

end Lemma31

end Papers.arxiv_2603_14250
