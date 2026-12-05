module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsu Kokuvi Angélo Passah, Rodrigo C. de
   Lamare, Arsenia Chorti, "Channel Chart Location Privacy Based on Geo-Indistinguishability",
   arXiv:2606.03571 (v1), https://arxiv.org/abs/2606.03571v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.DifferentialPrivacy.MultivariateGaussianMechanism
public import Papers.arxiv_2606_03571.Defs

/-!
# Differential Privacy, Geo-Indistinguishability, and Chart Location Indistinguishability

This module formalizes the foundational privacy guarantees, calculus lemmas, and bridges to
differential privacy from Sections II.B and IV of Passah, de Lamare, and Chorti, *Channel Chart
Location Privacy Based on Geo-Indistinguishability* (`arXiv:2606.03571v1`), under standard Lean
axioms:

1. **Differential privacy and the Gaussian mechanism**: eventwise characterization of
   $(\alpha, \beta)$-differential privacy (`isDifferentiallyPrivate_iff_eventwise`), strict
   positivity of the calibrated Gaussian variance $\sigma_{\mathrm{dp}}^2 = 2\Delta^2
   \ln(1.25/\delta)/\varepsilon^2$ (`gaussianDPVariance_pos`), and $(\varepsilon,
   \delta)$-differential privacy of the isotropic multivariate Gaussian mechanism with variance
   `gaussianDPVariance Δ ε δ` (`gaussianDP_isDifferentiallyPrivate`).
2. **Geo-indistinguishability and chart location indistinguishability**: equivalence of symmetric
   $\varepsilon$-CLI with pairwise $(\varepsilon\, d_c(z, z'), 0)$-approximate
   indistinguishability (`satisfiesCLI_iff_isApproxIndistinguishable`), a pointwise density-ratio
   criterion (`satisfiesCLI_of_density_le`), measurable post-processing invariance, monotonicity in
   the privacy budget $\varepsilon$, protection-radius $\ell = \varepsilon r$ privacy guarantees
   (`SatisfiesGI.ell_privacy_within_radius`, `SatisfiesCLI.ell_privacy_within_radius`,
   `SatisfiesCLI.real_le_of_dist_le`), a bridge from Hamming-metric indistinguishability to
   $(\varepsilon, 0)$-differential privacy, and a negative witness for deterministic Dirac outputs
   (`not_satisfiesGI_dirac`).

## Main declarations

- `isDifferentiallyPrivate_iff_eventwise`, `gaussianDPVariance_pos`,
  `gaussianDP_isDifferentiallyPrivate`
- `satisfiesCLI_iff_isApproxIndistinguishability`, `satisfiesCLI_of_density_le`
- `SatisfiesMetricIndistinguishability.map`, `SatisfiesCLI.map`,
  `SatisfiesCLI.isApproxIndistinguishable_map`, `SatisfiesGI.map`
- `SatisfiesMetricIndistinguishability.mono`, `SatisfiesCLI.mono`, `SatisfiesGI.mono`
- `SatisfiesCLI.real_le_of_dist_le`, `SatisfiesCLI.ell_privacy_within_radius`,
  `SatisfiesGI.ell_privacy_within_radius`
- `isDifferentiallyPrivate_of_satisfiesMetricIndistinguishability_hammingDist`,
  `not_satisfiesGI_dirac`

## Source correspondence

Anchored to `main.tex` (`arXiv:2606.03571v1`):

- Section II.B (`\label{def_dp_}`, Eqs. (7)–(8)): `isDifferentiallyPrivate_iff_eventwise`,
  `gaussianDPVariance_pos`, `gaussianDP_isDifferentiallyPrivate`.
- Section II.B (`\label{def_geo}`, Eq. (9), protection radius $r$ and
  $\ell = \varepsilon r$): `SatisfiesGI.map`, `SatisfiesGI.mono`,
  `SatisfiesGI.ell_privacy_within_radius`, `not_satisfiesGI_dirac`,
  `isDifferentiallyPrivate_of_satisfiesMetricIndistinguishability_hammingDist`.
- Section IV (`\label{def_CLI}`, Eq. (14)): `satisfiesCLI_iff_isApproxIndistinguishable`,
  `satisfiesCLI_of_density_le`, `SatisfiesCLI.map`, `SatisfiesCLI.isApproxIndistinguishable_map`,
  `SatisfiesCLI.mono`, `SatisfiesCLI.real_le_of_dist_le`,
  `SatisfiesCLI.ell_privacy_within_radius`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_03571

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Differential Privacy and Gaussian DP Calibration -/

section DifferentialPrivacyAndGaussian

/-- Eventwise characterization of $(\alpha, \beta)$-differential privacy for mechanisms taking
finite-measure values: `IsDifferentiallyPrivate A α β` holds if and only if for all adjacent
datasets $x_1, x_2$ and measurable sets $S$,
$\Pr[A(x_1) \in S] \le e^\alpha \Pr[A(x_2) \in S] + \beta$. -/
theorem isDifferentiallyPrivate_iff_eventwise {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (A : (Fin n → Z) → Measure Y) [∀ x, IsFiniteMeasure (A x)] (α β : ℝ) :
    InformationTheory.IsDifferentiallyPrivate A α β ↔
      ∀ x₁ x₂ : Fin n → Z, InformationTheory.AdjacentDatasets x₁ x₂ →
        ∀ S : Set Y, MeasurableSet S →
          (A x₁).real S ≤ Real.exp α * (A x₂).real S + β := by
  rw [InformationTheory.isDifferentiallyPrivate_iff]
  constructor
  · intro hDP x₁ x₂ hAdj S hS
    exact ((hDP x₁ x₂ hAdj).approxIndistinguishableReal hS).le_exp_mul_add_left
  · intro h x₁ x₂ hAdj
    rw [InformationTheory.isApproxIndistinguishable_iff_forall]
    intro S hS
    rw [InformationTheory.approxIndistinguishableReal_iff]
    exact ⟨h x₁ x₂ hAdj S hS, h x₂ x₁ hAdj.symm S hS⟩

/-- The Gaussian differential privacy noise variance is strictly positive whenever the sensitivity
$\Delta > 0$, privacy budget $\varepsilon > 0$, and failure probability $\delta \in (0, 1)$. -/
theorem gaussianDPVariance_pos {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < gaussianDPVariance Δ ε δ := by
  have hlog : 0 < Real.log (1.25 / δ) :=
    Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  rw [gaussianDPVariance_def]
  positivity

/-- The calibrated multivariate Gaussian mechanism $x \mapsto \mathcal{N}(q(x),
\sigma_{\mathrm{dp}}^2 I)$ with variance $\sigma_{\mathrm{dp}}^2 = 2 \Delta^2 \ln(1.25 / \delta)
/ \varepsilon^2$ satisfies $(\varepsilon, \delta)$-differential privacy for any query $q$ of
$\ell_2$-sensitivity at most $\Delta > 0$ when $0 < \varepsilon \le 1$ and $0 < \delta < 1$. -/
theorem gaussianDP_isDifferentiallyPrivate {Z ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {q : (Fin n → Z) → EuclideanSpace ℝ ι} {Δ ε δ : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hq : ∀ x x' : Fin n → Z, InformationTheory.AdjacentDatasets x x' → ‖q x - q x'‖ ≤ Δ) :
    InformationTheory.IsDifferentiallyPrivate
      (fun x ↦ ProbabilityTheory.multivariateGaussian (q x)
        (gaussianDPVariance Δ ε δ • (1 : Matrix ι ι ℝ)))
      ε δ := by
  have hlog : 0 < Real.log (1.25 / δ) :=
    Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  set κ : ℝ := √(2 * Real.log (1.25 / δ))
  set σ : ℝ := √(gaussianDPVariance Δ ε δ)
  have hκ : 0 < κ := Real.sqrt_pos.mpr (by positivity)
  have hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
  have hvar_pos : 0 < gaussianDPVariance Δ ε δ := gaussianDPVariance_pos hΔ hε hδ0 hδ1
  have hσ2 : σ ^ 2 = gaussianDPVariance Δ ε δ := Real.sq_sqrt hvar_pos.le
  have hσ_eq : gaussianDPVariance Δ ε δ = (κ * Δ / ε) ^ 2 := by
    rw [gaussianDPVariance_def, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hσ : κ * Δ / ε ≤ σ := by
    dsimp only [σ]
    rw [hσ_eq, Real.sqrt_sq (by positivity)]
  simpa only [hσ2] using
    InformationTheory.isDifferentiallyPrivate_gaussianEuclidean
      hΔ hε hε1 hδ0 hκ hκ2 hσ hq

end DifferentialPrivacyAndGaussian

/-! ### 2. Metric, Geo-, and Chart Location Indistinguishability Calculus -/

section IndistinguishabilityCalculus

/-- When the chart dissimilarity $d_c$ is symmetric, $\varepsilon$-chart location
indistinguishability holds if and only if every $M(z)$ is a probability measure and every pair
$(M(z), M(z'))$ is $(\varepsilon \, d_c(z, z'), 0)$-indistinguishable. -/
theorem satisfiesCLI_iff_isApproxIndistinguishable {Z : Type*} [MeasurableSpace Z]
    {dc : Z → Z → ℝ} (hdc : ∀ z z', dc z z' = dc z' z)
    (M : Z → Measure Z) (ε : ℝ) :
    SatisfiesCLI dc M ε ↔
      (∀ z, IsProbabilityMeasure (M z)) ∧
        ∀ z z', InformationTheory.IsApproxIndistinguishable (ε * dc z z') 0 (M z) (M z') := by
  rw [satisfiesCLI_iff, satisfiesMetricIndistinguishability_iff]
  constructor
  · rintro ⟨hprob, hle⟩
    refine ⟨hprob, fun z z' ↦ ?_⟩
    have hz : IsProbabilityMeasure (M z) := hprob z
    have hz' : IsProbabilityMeasure (M z') := hprob z'
    rw [InformationTheory.isApproxIndistinguishable_iff]
    refine ⟨measure_ne_top (M z) Set.univ, measure_ne_top (M z') Set.univ, fun S hS ↦ ?_⟩
    rw [InformationTheory.approxIndistinguishableReal_iff, add_zero, add_zero]
    exact ⟨hle z z' S hS, by simpa [hdc z z'] using hle z' z S hS⟩
  · rintro ⟨hprob, hind⟩
    refine ⟨hprob, fun z z' S hS ↦ ?_⟩
    have h1 := ((hind z z').approxIndistinguishableReal hS).le_exp_mul_add_left
    rwa [add_zero] at h1

/-- Sufficient pointwise density-ratio condition for $\varepsilon$-chart location
indistinguishability: if each $M(z)$ is a probability measure with density $p(z, \cdot)$
against a reference measure $\mu$ satisfying $p(z, w) \le e^{\varepsilon d_c(z, z')} p(z', w)$,
then $M$ satisfies $\varepsilon$-chart location indistinguishability. -/
theorem satisfiesCLI_of_density_le {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} {dc : Z → Z → ℝ} {p : Z → Z → ℝ} {M : Z → Measure Z} {ε : ℝ}
    (hM : ∀ z, M z = μ.withDensity (fun z' ↦ ENNReal.ofReal (p z z')))
    (hprob : ∀ z, IsProbabilityMeasure (M z))
    (hp_le : ∀ z z' w, p z w ≤ Real.exp (ε * dc z z') * p z' w) :
    SatisfiesCLI dc M ε := by
  rw [satisfiesCLI_iff, satisfiesMetricIndistinguishability_iff]
  refine ⟨hprob, fun z z' S hS ↦ ?_⟩
  have hz' : IsProbabilityMeasure (M z') := hprob z'
  set c : ℝ := Real.exp (ε * dc z z')
  have hle_enn : M z S ≤ ENNReal.ofReal c * M z' S := by
    rw [hM z, hM z', withDensity_apply _ hS, withDensity_apply _ hS,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' hS (Filter.Eventually.of_forall fun w _ ↦ ?_)
    rcases le_total 0 (p z' w) with hp' | hp'
    · rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hp_le z z' w)
    · have hp : p z w ≤ 0 :=
        (hp_le z z' w).trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hp')
      rw [ENNReal.ofReal_eq_zero.mpr hp]
      exact bot_le
  have hne_top : ENNReal.ofReal c * M z' S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (M z') S)
  calc
    (M z).real S = (M z S).toReal := rfl
    _ ≤ (ENNReal.ofReal c * M z' S).toReal := ENNReal.toReal_mono hne_top hle_enn
    _ = c * (M z').real S := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), measureReal_def]

/-- Measurable post-processing preserves $\varepsilon$-metric indistinguishability. -/
theorem SatisfiesMetricIndistinguishability.map {Z : Type*} [MeasurableSpace Z]
    {d : Z → Z → ℝ} {M : Z → Measure Z} {ε : ℝ}
    (h : SatisfiesMetricIndistinguishability d M ε) {f : Z → Z} (hf : Measurable f) :
    SatisfiesMetricIndistinguishability d (fun z ↦ (M z).map f) ε := by
  rw [satisfiesMetricIndistinguishability_iff] at h ⊢
  refine ⟨fun z ↦ ?_, fun z z' S hS ↦ ?_⟩
  · have hz : IsProbabilityMeasure (M z) := h.1 z
    infer_instance
  · rw [map_measureReal_apply hf hS, map_measureReal_apply hf hS]
    exact h.2 z z' (f ⁻¹' S) (hf hS)

/-- Measurable post-processing preserves $\varepsilon$-chart location indistinguishability. -/
theorem SatisfiesCLI.map {Z : Type*} [MeasurableSpace Z] {dc : Z → Z → ℝ}
    {M : Z → Measure Z} {ε : ℝ} (h : SatisfiesCLI dc M ε) {f : Z → Z}
    (hf : Measurable f) :
    SatisfiesCLI dc (fun z ↦ (M z).map f) ε := by
  rw [satisfiesCLI_iff] at h ⊢
  exact SatisfiesMetricIndistinguishability.map h hf

/-- Measurable post-processing into an arbitrary measurable space preserves pairwise
$(\varepsilon \, d_c(z, z'), 0)$-indistinguishability when $d_c$ is symmetric. -/
theorem SatisfiesCLI.isApproxIndistinguishable_map {Z Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace Y] {dc : Z → Z → ℝ}
    (hdc : ∀ z z', dc z z' = dc z' z) {M : Z → Measure Z} {ε : ℝ}
    (h : SatisfiesCLI dc M ε) {f : Z → Y} (hf : Measurable f) (z z' : Z) :
    InformationTheory.IsApproxIndistinguishable
      (ε * dc z z') 0 ((M z).map f) ((M z').map f) :=
  (((satisfiesCLI_iff_isApproxIndistinguishable hdc M ε).mp h).2 z z').map hf

/-- Measurable post-processing preserves $\varepsilon$-geo-indistinguishability. -/
theorem SatisfiesGI.map {Z : Type*} [MeasurableSpace Z] [PseudoMetricSpace Z]
    {M : Z → Measure Z} {ε : ℝ} (h : SatisfiesGI M ε) {f : Z → Z} (hf : Measurable f) :
    SatisfiesGI (fun z ↦ (M z).map f) ε := by
  rw [satisfiesGI_iff] at h ⊢
  exact SatisfiesMetricIndistinguishability.map h hf

/-- Monotonicity of $\varepsilon$-metric indistinguishability in the privacy budget
$\varepsilon$ when the dissimilarity is nonnegative. -/
theorem SatisfiesMetricIndistinguishability.mono {Z : Type*} [MeasurableSpace Z]
    {d : Z → Z → ℝ} {M : Z → Measure Z} {ε₁ ε₂ : ℝ}
    (h : SatisfiesMetricIndistinguishability d M ε₁)
    (hε : ε₁ ≤ ε₂) (hd : ∀ z z', 0 ≤ d z z') :
    SatisfiesMetricIndistinguishability d M ε₂ := by
  rw [satisfiesMetricIndistinguishability_iff] at h ⊢
  refine ⟨h.1, fun z z' S hS ↦ ?_⟩
  have hexp : Real.exp (ε₁ * d z z') ≤ Real.exp (ε₂ * d z z') :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hε (hd z z'))
  exact (h.2 z z' S hS).trans (mul_le_mul_of_nonneg_right hexp measureReal_nonneg)

/-- Monotonicity of $\varepsilon$-chart location indistinguishability in the privacy budget
$\varepsilon$ when the chart dissimilarity is nonnegative. -/
theorem SatisfiesCLI.mono {Z : Type*} [MeasurableSpace Z] {dc : Z → Z → ℝ}
    {M : Z → Measure Z} {ε₁ ε₂ : ℝ} (h : SatisfiesCLI dc M ε₁)
    (hε : ε₁ ≤ ε₂) (hdc : ∀ z z', 0 ≤ dc z z') :
    SatisfiesCLI dc M ε₂ := by
  rw [satisfiesCLI_iff] at h ⊢
  exact SatisfiesMetricIndistinguishability.mono h hε hdc

/-- Monotonicity of $\varepsilon$-geo-indistinguishability in the privacy budget
$\varepsilon$. -/
theorem SatisfiesGI.mono {Z : Type*} [MeasurableSpace Z] [PseudoMetricSpace Z]
    {M : Z → Measure Z} {ε₁ ε₂ : ℝ} (h : SatisfiesGI M ε₁) (hε : ε₁ ≤ ε₂) :
    SatisfiesGI M ε₂ := by
  rw [satisfiesGI_iff] at h ⊢
  exact SatisfiesMetricIndistinguishability.mono h hε (fun _ _ ↦ dist_nonneg)

/-- Within protection radius $r \ge 0$, $\varepsilon$-chart location indistinguishability yields
multiplicative privacy loss at most $e^{\varepsilon r}$ when $\varepsilon \ge 0$. -/
theorem SatisfiesCLI.real_le_of_dist_le {Z : Type*} [MeasurableSpace Z] {dc : Z → Z → ℝ}
    {M : Z → Measure Z} {ε r : ℝ} (h : SatisfiesCLI dc M ε) (hε : 0 ≤ ε)
    {z z' : Z} (hr : dc z z' ≤ r) {S : Set Z} (hS : MeasurableSet S) :
    (M z).real S ≤ Real.exp (ε * r) * (M z').real S := by
  rw [satisfiesCLI_iff, satisfiesMetricIndistinguishability_iff] at h
  have hexp : Real.exp (ε * dc z z') ≤ Real.exp (ε * r) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr hε)
  exact (h.2 z z' S hS).trans (mul_le_mul_of_nonneg_right hexp measureReal_nonneg)

/-- Protection-radius privacy bound for $\varepsilon$-chart location indistinguishability: within
protection radius $r$ under $d_c$ ($d_c(z, z') \le r$), the mechanism achieves $\ell$-privacy
with privacy loss $\ell = \varepsilon r$, i.e., $\Pr[M(z) \in S] \le e^{\varepsilon r}
\Pr[M(z') \in S]$. -/
theorem SatisfiesCLI.ell_privacy_within_radius {Z : Type*} [MeasurableSpace Z] {dc : Z → Z → ℝ}
    {M : Z → Measure Z} {ε r : ℝ} (h : SatisfiesCLI dc M ε) (hε : 0 ≤ ε)
    {z z' : Z} (hr : dc z z' ≤ r) {S : Set Z} (hS : MeasurableSet S) :
    (M z).real S ≤ Real.exp (ε * r) * (M z').real S :=
  h.real_le_of_dist_le hε hr hS

/-- Protection-radius privacy bound for $\varepsilon$-geo-indistinguishability: within
protection radius $r$ (`dist z z' ≤ r`), the mechanism achieves $\ell$-privacy with privacy loss
$\ell = \varepsilon r$, i.e., $\Pr[M(z) \in S] \le e^{\varepsilon r} \Pr[M(z') \in S]$. -/
theorem SatisfiesGI.ell_privacy_within_radius {Z : Type*} [MeasurableSpace Z]
    [PseudoMetricSpace Z] {M : Z → Measure Z} {ε r : ℝ} (h : SatisfiesGI M ε) (hε : 0 ≤ ε)
    {z z' : Z} (hr : dist z z' ≤ r) {S : Set Z} (hS : MeasurableSet S) :
    (M z).real S ≤ Real.exp (ε * r) * (M z').real S :=
  ((satisfiesCLI_iff dist M ε).mpr ((satisfiesGI_iff M ε).mp h)).real_le_of_dist_le hε hr hS

/-- Setting the privacy budget $\varepsilon = \ell / r$ achieves $\ell$-privacy within
protection radius $r > 0$ under $d_c$ when $\ell \ge 0$. -/
theorem SatisfiesCLI.ell_privacy_of_budget {Z : Type*} [MeasurableSpace Z] {dc : Z → Z → ℝ}
    {M : Z → Measure Z} {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (hr : 0 < r)
    (h : SatisfiesCLI dc M (ℓ / r)) {z z' : Z} (hdist : dc z z' ≤ r)
    {S : Set Z} (hS : MeasurableSet S) :
    (M z).real S ≤ Real.exp ℓ * (M z').real S := by
  have hbound := h.ell_privacy_within_radius (div_nonneg hℓ hr.le) hdist hS
  rwa [div_mul_cancel₀ ℓ hr.ne'] at hbound

/-- Setting the privacy budget $\varepsilon = \ell / r$ achieves $\ell$-geo-indistinguishability
within protection radius $r > 0$ when $\ell \ge 0$. -/
theorem SatisfiesGI.ell_privacy_of_budget {Z : Type*} [MeasurableSpace Z] [PseudoMetricSpace Z]
    {M : Z → Measure Z} {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (hr : 0 < r)
    (h : SatisfiesGI M (ℓ / r)) {z z' : Z} (hdist : dist z z' ≤ r)
    {S : Set Z} (hS : MeasurableSet S) :
    (M z).real S ≤ Real.exp ℓ * (M z').real S := by
  have hbound := h.ell_privacy_within_radius (div_nonneg hℓ hr.le) hdist hS
  rwa [div_mul_cancel₀ ℓ hr.ne'] at hbound

/-- Any mechanism on $n$-sample datasets satisfying $\varepsilon$-metric indistinguishability with
respect to Hamming distance (with $\varepsilon \ge 0$) is $(\varepsilon, 0)$-differentially
private. -/
theorem isDifferentiallyPrivate_of_satisfiesMetricIndistinguishability_hammingDist
    {Z : Type*} [MeasurableSpace Z] [DecidableEq Z] {n : ℕ}
    {M : (Fin n → Z) → Measure (Fin n → Z)} {ε : ℝ}
    (h : SatisfiesMetricIndistinguishability (fun S S' ↦ (hammingDist S S' : ℝ)) M ε)
    (hε : 0 ≤ ε) :
    InformationTheory.IsDifferentiallyPrivate M ε 0 := by
  have hiff := (satisfiesCLI_iff_isApproxIndistinguishable
    (fun S S' ↦ by rw [hammingDist_comm]) M ε).mp
      ((satisfiesCLI_iff (fun S S' ↦ (hammingDist S S' : ℝ)) M ε).mpr h)
  rw [InformationTheory.isDifferentiallyPrivate_iff]
  intro S S' hAdj
  have hhd : (hammingDist S S' : ℝ) ≤ 1 := by
    exact_mod_cast InformationTheory.hammingDist_le_one_of_adjacentDatasets hAdj
  exact (hiff.2 S S').mono (by simpa using mul_le_mul_of_nonneg_left hhd hε) le_rfl

/-- On $\mathbb{R}^2$, deterministic Dirac outputs do not satisfy
$\varepsilon$-geo-indistinguishability for any $\varepsilon \in \mathbb{R}$. -/
theorem not_satisfiesGI_dirac (ε : ℝ) :
    ¬ SatisfiesGI (fun z : EuclideanSpace ℝ (Fin 2) ↦ Measure.dirac z) ε := by
  intro h
  rw [satisfiesGI_iff, satisfiesMetricIndistinguishability_iff] at h
  let z₀ : EuclideanSpace ℝ (Fin 2) := 0
  let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hne : z₁ ≠ z₀ := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [z₀, z₁] at h0
  have hle := h.2 z₀ z₁ {z₀} (MeasurableSet.singleton z₀)
  simp [Measure.real, hne] at hle
  linarith

end IndistinguishabilityCalculus

end Papers.arxiv_2606_03571
