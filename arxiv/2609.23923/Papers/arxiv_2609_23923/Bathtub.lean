module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial-Envelope Bathtub Principle and Polar Frequency-Envelope Moments

This module develops the Euclidean ball-volume and Weyl scaling constants, the radial-envelope
bathtub principle for nonnegative integrable densities on $\mathbb{R}^n$, and the radial
frequency-envelope mass and second-moment formulas in polar coordinates.

## Main declarations

* `Papers.arxiv_2609_23923.unitBallVolume`, `Papers.arxiv_2609_23923.weylConstant`,
  `Papers.arxiv_2609_23923.volumeScaleFactor`:
  the Euclidean unit-ball volume $\omega_n = |B_1(0)|$, the Weyl constant
  $C_n = (2\pi)^2 \omega_n^{-2/n}$, and the phase-space volume scale factor
  $\alpha_n(V) = \omega_n V / (2\pi)^n$, together with positivity, low-dimensional evaluations,
  and the power scaling identity $\alpha_n(V)^{-2/n} = C_n V^{-2/n}$.
* `Papers.arxiv_2609_23923.bathtub_radial_envelope`,
  `Papers.arxiv_2609_23923.bathtub_radial_envelope_of_antitoneOn`:
  the radial-envelope bathtub principle in `[0, ∞]` (`ENNReal`) radius and extended-nonnegative
  second-moment generality, for locally integrable or radially nonincreasing envelopes.
* `Papers.arxiv_2609_23923.bathtub_radial_envelope_finite_radius`,
  `Papers.arxiv_2609_23923.bathtub_radial_envelope_finite_radius_of_antitoneOn`,
  `Papers.arxiv_2609_23923.bathtub_radial_envelope_eq_iff`: finite-radius Bochner-integral
  specialization under strict total capacity and the almost-everywhere ball-indicator
  characterization of equality.
* `Papers.arxiv_2609_23923.radialFrequencyEnvelope`,
  `Papers.arxiv_2609_23923.lintegral_radialFrequencyEnvelope_eq_top`:
  the piecewise radial cap $h_L(r) = (V / (2\pi)^n) \min\{1, L / r^2\}$ (with value
  $V / (2\pi)^n$ at $r = 0$), its continuity, monotonicity, and infinite total mass in
  dimension $n \ge 2$.
* `Papers.arxiv_2609_23923.setIntegral_const_ball_mass`,
  `Papers.arxiv_2609_23923.setIntegral_norm_sq_const_ball`,
  `Papers.arxiv_2609_23923.setIntegral_radialFrequencyEnvelope_highDim`,
  `Papers.arxiv_2609_23923.setIntegral_norm_sq_radialFrequencyEnvelope_highDim`,
  `Papers.arxiv_2609_23923.setIntegral_radialFrequencyEnvelope_twoDim`,
  `Papers.arxiv_2609_23923.setIntegral_norm_sq_radialFrequencyEnvelope_twoDim`: exact
  polar-coordinate evaluations of ball mass and second moment for the constant cap and for the
  radial frequency envelope in dimensions $n \ge 3$ and $n = 2$.

## Source correspondence

Corresponds to `arXiv:2609.23923v1`:
* Eq. (1.1) and Eq. (4.1): `Papers.arxiv_2609_23923.unitBallVolume`,
  `Papers.arxiv_2609_23923.weylConstant`, `Papers.arxiv_2609_23923.volumeScaleFactor`, and
  `Papers.arxiv_2609_23923.volumeScaleFactor_rpow_neg_two_div`.
* Lemma 2.1 and Eq. (2.8): `Papers.arxiv_2609_23923.bathtub_radial_envelope` and
  `Papers.arxiv_2609_23923.bathtub_radial_envelope_of_antitoneOn`.
* Remark 2.2: `Papers.arxiv_2609_23923.bathtub_radial_envelope_finite_radius` and
  `Papers.arxiv_2609_23923.bathtub_radial_envelope_finite_radius_of_antitoneOn`.
* Remark 2.3: `Papers.arxiv_2609_23923.bathtub_radial_envelope_eq_iff`.
* Eq. (3.1): `Papers.arxiv_2609_23923.radialFrequencyEnvelope` and
  `Papers.arxiv_2609_23923.lintegral_radialFrequencyEnvelope_eq_top`.
* Eq. (4.7) and Eq. (4.8):
  `Papers.arxiv_2609_23923.setIntegral_radialFrequencyEnvelope_highDim` and
  `Papers.arxiv_2609_23923.setIntegral_norm_sq_radialFrequencyEnvelope_highDim`.
* Eq. (4.14) and Eq. (4.15):
  `Papers.arxiv_2609_23923.setIntegral_radialFrequencyEnvelope_twoDim` and
  `Papers.arxiv_2609_23923.setIntegral_norm_sq_radialFrequencyEnvelope_twoDim`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2609_23923

/-! ### Dimensional Constants -/

section DimensionalConstants

/-- Lebesgue volume $\omega_n = |B_1(0)|$ of the open unit ball in `EuclideanSpace ℝ (Fin n)`. -/
def unitBallVolume (n : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1)

/-- Definitional unfolding of `Papers.arxiv_2609_23923.unitBallVolume`. -/
theorem unitBallVolume_def (n : ℕ) :
    unitBallVolume n = (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) :=
  rfl

/-- Gamma-function formula for `Papers.arxiv_2609_23923.unitBallVolume` in positive dimension. -/
private lemma unitBallVolume_eq_div_gamma {n : ℕ} (hn : 1 ≤ n) :
    unitBallVolume n = Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [unitBallVolume_def, Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  have hGamma : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  exact ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hGamma.le)

/-- Strict positivity of the Euclidean unit-ball volume $\omega_n$ for $n \ge 1$. -/
theorem unitBallVolume_pos {n : ℕ} (hn : 1 ≤ n) : 0 < unitBallVolume n := by
  rw [unitBallVolume_eq_div_gamma hn]
  have hGamma : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Area of the planar unit disc: $\omega_2 = \pi$. -/
theorem unitBallVolume_two : unitBallVolume 2 = Real.pi := by
  rw [unitBallVolume_def, Measure.real, EuclideanSpace.volume_ball_fin_two]
  simp [ENNReal.toReal_ofReal Real.pi_nonneg]

/-- Volume of the three-dimensional unit ball: $\omega_3 = \frac{4}{3}\pi$. -/
theorem unitBallVolume_three : unitBallVolume 3 = 4 / 3 * Real.pi := by
  rw [unitBallVolume_def, Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The Weyl constant $C_n = (2\pi)^2 \omega_n^{-2/n}$ in dimension `n`. -/
def weylConstant (n : ℕ) : ℝ :=
  (2 * Real.pi) ^ 2 * (unitBallVolume n) ^ (-(2 : ℝ) / (n : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2609_23923.weylConstant`. -/
theorem weylConstant_def (n : ℕ) :
    weylConstant n = (2 * Real.pi) ^ 2 * (unitBallVolume n) ^ (-(2 : ℝ) / (n : ℝ)) :=
  rfl

/-- Strict positivity of the Weyl constant $C_n$ for $n \ge 1$. -/
theorem weylConstant_pos {n : ℕ} (hn : 1 ≤ n) : 0 < weylConstant n := by
  have hω : 0 < unitBallVolume n := unitBallVolume_pos hn
  rw [weylConstant_def]
  positivity

/-- Two-dimensional Weyl constant: $C_2 = 4\pi$. -/
theorem weylConstant_two : weylConstant 2 = 4 * Real.pi := by
  rw [weylConstant_def, unitBallVolume_two,
    show -(2 : ℝ) / ((2 : ℕ) : ℝ) = (-1 : ℝ) by norm_num,
    Real.rpow_neg_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  norm_num

/-- Phase-space ball volume scaling factor $\alpha_n(V) = \omega_n V / (2\pi)^n$. -/
def volumeScaleFactor (n : ℕ) (V : ℝ) : ℝ :=
  unitBallVolume n * V / (2 * Real.pi) ^ n

/-- Definitional unfolding of `Papers.arxiv_2609_23923.volumeScaleFactor`. -/
theorem volumeScaleFactor_def (n : ℕ) (V : ℝ) :
    volumeScaleFactor n V = unitBallVolume n * V / (2 * Real.pi) ^ n :=
  rfl

/-- Strict positivity of $\alpha_n(V)$ for $n \ge 1$ and $V > 0$. -/
theorem volumeScaleFactor_pos {n : ℕ} {V : ℝ} (hn : 1 ≤ n) (hV : 0 < V) :
    0 < volumeScaleFactor n V := by
  have hω : 0 < unitBallVolume n := unitBallVolume_pos hn
  rw [volumeScaleFactor_def]
  positivity

/-- Two-dimensional phase-space scaling factor: $\alpha_2(V) = V / (4\pi)$. -/
theorem volumeScaleFactor_two (V : ℝ) : volumeScaleFactor 2 V = V / (4 * Real.pi) := by
  rw [volumeScaleFactor_def, unitBallVolume_two]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Power-scaling identity relating `volumeScaleFactor` and `weylConstant`: for $n \ge 1$ and
$V > 0$, $\alpha_n(V)^{-2/n} = C_n V^{-2/n}$. -/
theorem volumeScaleFactor_rpow_neg_two_div {n : ℕ} {V : ℝ} (hn : 1 ≤ n) (hV : 0 < V) :
    (volumeScaleFactor n V) ^ (-(2 : ℝ) / (n : ℝ)) =
      weylConstant n * V ^ (-(2 : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hω : 0 < unitBallVolume n := unitBallVolume_pos hn
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [volumeScaleFactor_def, weylConstant_def,
    Real.div_rpow (mul_nonneg hω.le hV.le) (pow_nonneg h2pi.le n),
    Real.mul_rpow hω.le hV.le, ← Real.rpow_natCast (2 * Real.pi) n,
    ← Real.rpow_mul h2pi.le, mul_div_cancel₀ _ hn_pos.ne',
    Real.rpow_neg h2pi.le, div_inv_eq_mul, Real.rpow_two]
  ring

end DimensionalConstants

/-! ### Radial-Envelope Bathtub Principle -/

section BathtubPrinciple

private lemma nontrivial_euclideanSpace_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact inferInstance

private lemma integrableOn_radial_ball {n : ℕ} {h : ℝ → ℝ}
    (hh_loc : LocallyIntegrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ h ‖ξ‖) volume) (r : ℝ) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ h ‖ξ‖) (Metric.ball 0 r) volume :=
  (hh_loc.integrableOn_isCompact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall

private lemma integrableOn_norm_sq_mul_radial_ball {n : ℕ} {h : ℝ → ℝ}
    (hh_nonneg : ∀ r ≥ 0, 0 ≤ h r)
    (hh_loc : LocallyIntegrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ h ‖ξ‖) volume) (r : ℝ) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2 * h ‖ξ‖)
      (Metric.ball 0 r) volume := by
  refine ((integrableOn_radial_ball hh_loc r).const_mul (r ^ 2)).mono' ?_ ?_
  · exact (((continuous_norm.pow 2).aestronglyMeasurable).mul
      hh_loc.aestronglyMeasurable).restrict
  · filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
    have hξ_lt : ‖ξ‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hξ
    have hhξ : 0 ≤ h ‖ξ‖ := hh_nonneg ‖ξ‖ (norm_nonneg ξ)
    have hsq : ‖ξ‖ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [norm_nonneg ξ]) hξ_lt.le
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg ‖ξ‖) hhξ)]
    exact mul_le_mul_of_nonneg_right hsq hhξ

/-- Continuity of $r \mapsto \int_{B_r(0)} h(\|\xi\|)\,d\xi$ in dimension $n \ge 1$, proved via
dominated convergence and vanishing Lebesgue measure of Euclidean spheres. -/
private lemma continuous_ball_mass {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℝ}
    (hh_nonneg : ∀ r ≥ 0, 0 ≤ h r)
    (hh_loc : LocallyIntegrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ h ‖ξ‖) volume) :
    Continuous (fun r : ℝ ↦ ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, h ‖ξ‖) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := nontrivial_euclideanSpace_of_one_le hn
  rw [continuous_iff_continuousAt]
  intro r₀
  let R₀ : ℝ := max r₀ 0 + 1
  let bound : E → ℝ := (Metric.closedBall (0 : E) R₀).indicator (fun ξ ↦ h ‖ξ‖)
  have hbound_int : Integrable bound volume :=
    (hh_loc.integrableOn_isCompact (isCompact_closedBall (0 : E) R₀)).integrable_indicator
      measurableSet_closedBall
  have hF_eq : ∀ r : ℝ, (∫ ξ in Metric.ball (0 : E) r, h ‖ξ‖) =
      ∫ ξ : E, (Metric.ball (0 : E) r).indicator (fun ξ ↦ h ‖ξ‖) ξ :=
    fun r ↦ (integral_indicator measurableSet_ball).symm
  change Tendsto (fun r : ℝ ↦ ∫ ξ in Metric.ball (0 : E) r, h ‖ξ‖) (𝓝 r₀)
    (𝓝 (∫ ξ in Metric.ball (0 : E) r₀, h ‖ξ‖))
  simp_rw [hF_eq]
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · exact Eventually.of_forall fun r ↦
      ((integrableOn_radial_ball hh_loc r).integrable_indicator
        measurableSet_ball).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds r₀ zero_lt_one] with r hr
    refine Eventually.of_forall fun ξ ↦ ?_
    have hr_lt : r < R₀ := by
      have : |r - r₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hr
      linarith [abs_lt.mp this, le_max_left r₀ 0]
    by_cases hξ : ξ ∈ Metric.ball (0 : E) r
    · have hξ_cb : ξ ∈ Metric.closedBall (0 : E) R₀ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have : ‖ξ‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hξ
        exact (this.trans hr_lt).le
      simp only [bound, indicator_of_mem hξ, indicator_of_mem hξ_cb,
        Real.norm_of_nonneg (hh_nonneg ‖ξ‖ (norm_nonneg ξ)), le_refl]
    · simp only [bound, indicator_of_notMem hξ, norm_zero]
      by_cases hξ_cb : ξ ∈ Metric.closedBall (0 : E) R₀
      · simp [indicator_of_mem hξ_cb, hh_nonneg ‖ξ‖ (norm_nonneg ξ)]
      · simp [indicator_of_notMem hξ_cb]
  · have hsphere : (volume : Measure E) (Metric.sphere (0 : E) r₀) = 0 :=
      Measure.addHaar_sphere volume 0 r₀
    filter_upwards [compl_mem_ae_iff.mpr hsphere] with ξ hξ_sp
    have hne : ‖ξ‖ ≠ r₀ := by simpa [Metric.mem_sphere, dist_zero_right] using hξ_sp
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioi_mem_nhds hlt] with r hr
      have h1 : ξ ∈ Metric.ball (0 : E) r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hlt
      have h2 : ξ ∈ Metric.ball (0 : E) r := by simpa [Metric.mem_ball, dist_zero_right] using hr
      simp [indicator_of_mem h1, indicator_of_mem h2]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Iio_mem_nhds hgt] with r hr
      have h1 : ξ ∉ Metric.ball (0 : E) r₀ := by
        simpa [Metric.mem_ball, dist_zero_right, not_lt] using hgt.le
      have h2 : ξ ∉ Metric.ball (0 : E) r := by
        simpa [Metric.mem_ball, dist_zero_right, not_lt] using hr.le
      simp [indicator_of_notMem h1, indicator_of_notMem h2]

/-- Monotone convergence of the ball lintegrals $\int_{B_k(0)} h(\|\xi\|)\,d\xi$ to the global
lintegral $\int_{\mathbb{R}^n} h(\|\xi\|)\,d\xi$ along natural radii $k \to \infty$. -/
private lemma iSup_lintegral_ball_nat_eq {n : ℕ} {h : ℝ → ℝ}
    (hh_loc : LocallyIntegrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ h ‖ξ‖) volume) :
    (⨆ k : ℕ, ∫⁻ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ),
      ENNReal.ofReal (h ‖ξ‖)) =
      ∫⁻ ξ : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (h ‖ξ‖) := by
  let G : EuclideanSpace ℝ (Fin n) → ENNReal := fun ξ ↦ ENNReal.ofReal (h ‖ξ‖)
  have hG_meas : AEMeasurable G volume := hh_loc.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [iSup_congr fun k : ℕ ↦ (lintegral_indicator measurableSet_ball G).symm, ← lintegral_iSup']
  · refine lintegral_congr fun ξ ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ‖ξ‖
    have hmem : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ) := by
      simpa [Metric.mem_ball, dist_zero_right] using hk
    refine le_antisymm (iSup_le fun j ↦ indicator_le_self _ _ ξ) ?_
    exact (indicator_of_mem hmem G).symm.le.trans
      (le_iSup (fun j : ℕ ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (j : ℝ)).indicator G ξ) k)
  · exact fun k ↦ hG_meas.indicator measurableSet_ball
  · exact ae_of_all _ fun ξ _ _ hij ↦ Set.indicator_le_indicator_of_subset
      (Metric.ball_subset_ball (Nat.cast_le.mpr hij)) (zero_le : 0 ≤ G) ξ

/-- Core finite-radius bathtub identity and pointwise nonnegativity: for $R \ge 0$, if $f$ has
finite mass equal to $\int_{B_R} h(\|\xi\|)\,d\xi$, finite second moment, and
$0 \le f \le h(\|\cdot\|)$ almost everywhere, then
$(\|\xi\|^2 - R^2)(f(\xi) - h(\|\xi\|)\mathbf{1}_{B_R}(\xi))$ is integrable, almost everywhere
nonnegative, and integrates to the difference of second moments. -/
private lemma bathtub_finite_radius_diff_identity {n : ℕ} {h : ℝ → ℝ}
    (hh_nonneg : ∀ r ≥ 0, 0 ≤ h r)
    (hh_loc : LocallyIntegrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ h ‖ξ‖) volume)
    {R : ℝ} (hR : 0 ≤ R)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_int : Integrable f volume)
    (hf_mom : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2 * f ξ) volume)
    (hf_bounds : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ f ξ ∧ f ξ ≤ h ‖ξ‖)
    (hf_mass : (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, h ‖ξ‖) =
      ∫ ξ : EuclideanSpace ℝ (Fin n), f ξ) :
    let gR : EuclideanSpace ℝ (Fin n) → ℝ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun ξ ↦ h ‖ξ‖)
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ (‖ξ‖ ^ 2 - R ^ 2) * (f ξ - gR ξ)
    Integrable φ volume ∧ (0 ≤ᵐ[volume] φ) ∧
      (∫ ξ, φ ξ) =
        (∫ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ^ 2 * f ξ) -
          (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖ξ‖ ^ 2 * h ‖ξ‖) := by
  intro gR φ
  have hgR_int : Integrable gR volume :=
    (integrableOn_radial_ball hh_loc R).integrable_indicator measurableSet_ball
  have hgR_mom_eq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2 * gR ξ) =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun ξ ↦ ‖ξ‖ ^ 2 * h ‖ξ‖) :=
    funext fun ξ ↦ by by_cases hξ : ξ ∈ Metric.ball 0 R <;> simp [gR, hξ]
  have hgR_mom : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2 * gR ξ) volume :=
    hgR_mom_eq ▸ (integrableOn_norm_sq_mul_radial_ball hh_nonneg hh_loc R).integrable_indicator
      measurableSet_ball
  have hu₁ : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f ξ - ‖ξ‖ ^ 2 * gR ξ) volume := hf_mom.sub hgR_mom
  have hu₂ : Integrable (fun ξ ↦ R ^ 2 * (f ξ - gR ξ)) volume :=
    (hf_int.sub hgR_int).const_mul (R ^ 2)
  have hφ_eq_sub : φ = fun ξ ↦ (‖ξ‖ ^ 2 * f ξ - ‖ξ‖ ^ 2 * gR ξ) - R ^ 2 * (f ξ - gR ξ) :=
    funext fun ξ ↦ by
      dsimp [φ]
      ring
  have hφ_int : Integrable φ volume := hφ_eq_sub ▸ hu₁.sub hu₂
  have hφ_nonneg : 0 ≤ᵐ[volume] φ := by
    filter_upwards [hf_bounds] with ξ ⟨hf0, hfh⟩
    dsimp [φ]
    by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R
    · have hlt : ‖ξ‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hξ
      have hsq : ‖ξ‖ ^ 2 - R ^ 2 ≤ 0 :=
        sub_nonpos.mpr (sq_le_sq' (by linarith [norm_nonneg ξ]) hlt.le)
      have hdiff : f ξ - gR ξ ≤ 0 := by simp [gR, indicator_of_mem hξ, hfh]
      exact mul_nonneg_of_nonpos_of_nonpos hsq hdiff
    · have hge : R ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hξ
      have hsq : 0 ≤ ‖ξ‖ ^ 2 - R ^ 2 :=
        sub_nonneg.mpr (sq_le_sq' (by linarith) hge)
      have hdiff : 0 ≤ f ξ - gR ξ := by simp [gR, indicator_of_notMem hξ, hf0]
      exact mul_nonneg hsq hdiff
  have hφ_integral : (∫ ξ, φ ξ) =
      (∫ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ^ 2 * f ξ) -
        (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖ξ‖ ^ 2 * h ‖ξ‖) := by
    have h1 : (∫ ξ, φ ξ) =
        (∫ ξ, (‖ξ‖ ^ 2 * f ξ - ‖ξ‖ ^ 2 * gR ξ)) - ∫ ξ, R ^ 2 * (f ξ - gR ξ) := by
      rw [hφ_eq_sub]
      exact integral_sub hu₁ hu₂
    rw [h1, integral_sub hf_mom hgR_mom, integral_const_mul, integral_sub hf_int hgR_int]
    have hgR_mass : (∫ ξ, gR ξ) =
        ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, h ‖ξ‖ :=
      integral_indicator measurableSet_ball
    have hgR_mom_int : (∫ ξ, ‖ξ‖ ^ 2 * gR ξ) =
        ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖ξ‖ ^ 2 * h ‖ξ‖ := by
      rw [hgR_mom_eq, integral_indicator measurableSet_ball]
    rw [hgR_mass, hf_mass, sub_self, mul_zero, sub_zero, hgR_mom_int]
  exact ⟨hφ_int, hφ_nonneg, hφ_integral⟩

/-- **Bathtub principle under a radial envelope**: for $n \ge 1$, a nonnegative locally integrable
radial envelope $h(\|\cdot\|)$ on $\mathbb{R}^n$ of total capacity at least $M \ge 0$, and an
integrable function $f : \mathbb{R}^n \to \mathbb{R}$ satisfying $0 \le f(\xi) \le h(\|\xi\|)$
almost everywhere and $\int_{\mathbb{R}^n} f(\xi)\,d\xi = M$, there exists $R \in [0, \infty]$
such that $\int_{B_R(0)} h(\|\xi\|)\,d\xi = M$ and the second moment of $f$ dominates that of
$h(\|\cdot\|)\mathbf{1}_{B_R}$ in $[0, \infty]$. -/
theorem bathtub_radial_envelope {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℝ}
    (hh_nonneg : ∀ r ≥ 0, 0 ≤ h r)
    (hh_loc : LocallyIntegrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ h ‖ξ‖) volume)
    {M : ℝ} (hM : 0 ≤ M)
    (hcap : ENNReal.ofReal M ≤ ∫⁻ ξ : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (h ‖ξ‖))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_int : Integrable f volume)
    (hf_bounds : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ f ξ ∧ f ξ ≤ h ‖ξ‖)
    (hf_mass : (∫ ξ : EuclideanSpace ℝ (Fin n), f ξ) = M) :
    ∃ R : ENNReal,
      (∫⁻ ξ in Metric.eball (0 : EuclideanSpace ℝ (Fin n)) R, ENNReal.ofReal (h ‖ξ‖)) =
        ENNReal.ofReal M ∧
      (∫⁻ ξ in Metric.eball (0 : EuclideanSpace ℝ (Fin n)) R,
          ENNReal.ofReal (‖ξ‖ ^ 2 * h ‖ξ‖)) ≤
        ∫⁻ ξ : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖ξ‖ ^ 2 * f ξ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let H : ℝ → ℝ := fun r ↦ ∫ ξ in Metric.ball (0 : E) r, h ‖ξ‖
  have hH_cont : Continuous H := continuous_ball_mass hn hh_nonneg hh_loc
  have hH_zero : H 0 = 0 := by simp [H]
  have hH_lint : ∀ r : ℝ, ENNReal.ofReal (H r) =
      ∫⁻ ξ in Metric.ball (0 : E) r, ENNReal.ofReal (h ‖ξ‖) := by
    intro r
    exact ofReal_integral_eq_lintegral_ofReal (integrableOn_radial_ball hh_loc r)
      (ae_of_all _ fun ξ ↦ hh_nonneg ‖ξ‖ (norm_nonneg ξ))
  -- Step 1: determine whether a finite radius achieves mass `M` or `R = ⊤`.
  by_cases hex : ∃ k : ℕ, M ≤ H k
  · -- Step 2: finite filling radius via the intermediate value theorem.
    obtain ⟨k, hk⟩ := hex
    have hmem : M ∈ Icc (H 0) (H (k : ℝ)) := ⟨hH_zero.symm ▸ hM, hk⟩
    obtain ⟨r, hr_Icc, hr_eq⟩ :=
      intermediate_value_Icc (Nat.cast_nonneg k) hH_cont.continuousOn hmem
    have hr_nonneg : 0 ≤ r := hr_Icc.1
    refine ⟨ENNReal.ofReal r, ?_, ?_⟩
    · rw [Metric.eball_ofReal, ← hH_lint r, hr_eq]
    · rw [Metric.eball_ofReal]
      by_cases hmom_top : (∫⁻ ξ : E, ENNReal.ofReal (‖ξ‖ ^ 2 * f ξ)) = ⊤
      · exact hmom_top.symm ▸ le_top
      · have hf_mom_meas : AEStronglyMeasurable (fun ξ : E ↦ ‖ξ‖ ^ 2 * f ξ) volume :=
          ((continuous_norm.pow 2).aestronglyMeasurable).mul hf_int.aestronglyMeasurable
        have hf_mom_nn : 0 ≤ᵐ[volume] fun ξ : E ↦ ‖ξ‖ ^ 2 * f ξ :=
          hf_bounds.mono fun ξ hξ ↦ mul_nonneg (sq_nonneg ‖ξ‖) hξ.1
        have hf_mom : Integrable (fun ξ : E ↦ ‖ξ‖ ^ 2 * f ξ) volume := by
          refine ⟨hf_mom_meas, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
          have hcongr : (∫⁻ ξ : E, ‖‖ξ‖ ^ 2 * f ξ‖ₑ) =
              ∫⁻ ξ : E, ENNReal.ofReal (‖ξ‖ ^ 2 * f ξ) :=
            lintegral_congr_ae (hf_mom_nn.mono fun _ hξ ↦ Real.eNorm_eq_ofReal hξ)
          exact hcongr ▸ lt_top_iff_ne_top.mpr hmom_top
        obtain ⟨_, hφ_nn, hφ_eq⟩ := bathtub_finite_radius_diff_identity hh_nonneg hh_loc
          hr_nonneg hf_int hf_mom hf_bounds (hr_eq.trans hf_mass.symm)
        have h_bochner_le : (∫ ξ in Metric.ball (0 : E) r, ‖ξ‖ ^ 2 * h ‖ξ‖) ≤
            ∫ ξ : E, ‖ξ‖ ^ 2 * f ξ := by linarith [integral_nonneg_of_ae hφ_nn]
        have hlhs : (∫⁻ ξ in Metric.ball (0 : E) r, ENNReal.ofReal (‖ξ‖ ^ 2 * h ‖ξ‖)) =
            ENNReal.ofReal (∫ ξ in Metric.ball (0 : E) r, ‖ξ‖ ^ 2 * h ‖ξ‖) :=
          (ofReal_integral_eq_lintegral_ofReal
            (integrableOn_norm_sq_mul_radial_ball hh_nonneg hh_loc r)
            (ae_of_all _ fun ξ ↦ mul_nonneg (sq_nonneg ‖ξ‖) (hh_nonneg ‖ξ‖ (norm_nonneg ξ)))).symm
        have hrhs : (∫⁻ ξ : E, ENNReal.ofReal (‖ξ‖ ^ 2 * f ξ)) =
            ENNReal.ofReal (∫ ξ : E, ‖ξ‖ ^ 2 * f ξ) :=
          (ofReal_integral_eq_lintegral_ofReal hf_mom hf_mom_nn).symm
        change (∫⁻ ξ in Metric.ball (0 : E) r, ENNReal.ofReal (‖ξ‖ ^ 2 * h ‖ξ‖)) ≤
          ∫⁻ ξ : E, ENNReal.ofReal (‖ξ‖ ^ 2 * f ξ)
        exact hlhs ▸ hrhs ▸ ENNReal.ofReal_le_ofReal h_bochner_le
  · -- Step 3: `R = ⊤`, where total capacity equals `M` and `f = h ∘ norm` a.e.
    push Not at hex
    have hcap_le : (∫⁻ ξ : E, ENNReal.ofReal (h ‖ξ‖)) ≤ ENNReal.ofReal M :=
      (iSup_lintegral_ball_nat_eq hh_loc) ▸
        iSup_le fun k ↦ (hH_lint k) ▸ ENNReal.ofReal_le_ofReal (hex k).le
    have hcap_eq : (∫⁻ ξ : E, ENNReal.ofReal (h ‖ξ‖)) = ENNReal.ofReal M :=
      le_antisymm hcap_le hcap
    refine ⟨⊤, ?_, ?_⟩
    · simpa only [Metric.eball_top, Measure.restrict_univ] using hcap_eq
    · simp only [Metric.eball_top, Measure.restrict_univ]
      have hf_lint : (∫⁻ ξ : E, ENNReal.ofReal (f ξ)) = ENNReal.ofReal M :=
        hf_mass ▸ (ofReal_integral_eq_lintegral_ofReal hf_int
          (hf_bounds.mono fun _ hξ ↦ hξ.1)).symm
      have hsplit : (∫⁻ ξ : E, ENNReal.ofReal (h ‖ξ‖)) =
          (∫⁻ ξ : E, ENNReal.ofReal (f ξ)) + ∫⁻ ξ : E, ENNReal.ofReal (h ‖ξ‖ - f ξ) := by
        rw [← lintegral_add_left' hf_int.aemeasurable.ennreal_ofReal]
        refine lintegral_congr_ae (hf_bounds.mono fun ξ ⟨hf0, hfh⟩ ↦ ?_)
        dsimp only
        rw [← ENNReal.ofReal_add hf0 (sub_nonneg.mpr hfh), add_sub_cancel]
      rw [hcap_eq, hf_lint] at hsplit
      have hdiff_zero : (∫⁻ ξ : E, ENNReal.ofReal (h ‖ξ‖ - f ξ)) = 0 :=
        (ENNReal.add_right_inj (@ENNReal.ofReal_ne_top M)).mp
          (by simpa [add_zero] using hsplit.symm)
      have hdiff_meas : AEMeasurable (fun ξ : E ↦ ENNReal.ofReal (h ‖ξ‖ - f ξ)) volume :=
        (hh_loc.aestronglyMeasurable.sub hf_int.aestronglyMeasurable).aemeasurable.ennreal_ofReal
      have hae_eq : ∀ᵐ ξ : E, h ‖ξ‖ = f ξ := by
        filter_upwards [(lintegral_eq_zero_iff' hdiff_meas).mp hdiff_zero, hf_bounds] with ξ h0 hξ
        linarith [ENNReal.ofReal_eq_zero.mp h0, hξ.2]
      exact le_of_eq (lintegral_congr_ae
        (hae_eq.mono fun ξ hξ ↦ congrArg (fun t ↦ ENNReal.ofReal (‖ξ‖ ^ 2 * t)) hξ))

/-- A nonnegative radial profile that is antitone on `[0, ∞)` induces a locally integrable
radial function on $\mathbb{R}^n$. -/
private lemma locallyIntegrable_radial_of_antitoneOn {n : ℕ} {h : ℝ → ℝ}
    (hh_nonneg : ∀ r ≥ 0, 0 ≤ h r) (hh_anti : AntitoneOn h (Set.Ici 0)) :
    LocallyIntegrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ h ‖ξ‖) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let hExt : ℝ → ℝ := fun r ↦ h (max r 0)
  have hhExt_anti : Antitone hExt := fun r₁ r₂ hr ↦
    hh_anti (le_max_right r₁ 0) (le_max_right r₂ 0) (max_le_max_right 0 hr)
  have hmeas : Measurable (fun ξ : E ↦ h ‖ξ‖) := by
    have heq : (fun ξ : E ↦ h ‖ξ‖) = fun ξ : E ↦ hExt ‖ξ‖ := by
      ext ξ
      simp [hExt]
    rw [heq]
    exact hhExt_anti.measurable.comp continuous_norm.measurable
  rw [locallyIntegrable_iff]
  intro K hK
  refine (integrableOn_const (C := h 0) hK.measure_lt_top.ne).mono'
    hmeas.aestronglyMeasurable.restrict ?_
  refine ae_of_all _ fun ξ ↦ ?_
  rw [Real.norm_of_nonneg (hh_nonneg ‖ξ‖ (norm_nonneg ξ))]
  exact hh_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (norm_nonneg ξ) (norm_nonneg ξ)

/-- **Bathtub principle under a nonincreasing radial envelope**: specialization of
`Papers.arxiv_2609_23923.bathtub_radial_envelope` when $h$ is nonnegative and antitone on
$[0, \infty)$ (so $0 \le h(\|\xi\|) \le h(0)$ is automatically locally integrable). -/
theorem bathtub_radial_envelope_of_antitoneOn {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℝ}
    (hh_nonneg : ∀ r ≥ 0, 0 ≤ h r) (hh_anti : AntitoneOn h (Set.Ici 0))
    {M : ℝ} (hM : 0 ≤ M)
    (hcap : ENNReal.ofReal M ≤ ∫⁻ ξ : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (h ‖ξ‖))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_int : Integrable f volume)
    (hf_bounds : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ f ξ ∧ f ξ ≤ h ‖ξ‖)
    (hf_mass : (∫ ξ : EuclideanSpace ℝ (Fin n), f ξ) = M) :
    ∃ R : ENNReal,
      (∫⁻ ξ in Metric.eball (0 : EuclideanSpace ℝ (Fin n)) R, ENNReal.ofReal (h ‖ξ‖)) =
        ENNReal.ofReal M ∧
      (∫⁻ ξ in Metric.eball (0 : EuclideanSpace ℝ (Fin n)) R,
          ENNReal.ofReal (‖ξ‖ ^ 2 * h ‖ξ‖)) ≤
        ∫⁻ ξ : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖ξ‖ ^ 2 * f ξ) :=
  bathtub_radial_envelope hn hh_nonneg (locallyIntegrable_radial_of_antitoneOn hh_nonneg hh_anti)
    hM hcap hf_int hf_bounds hf_mass

/-- **Finite-radius radial-envelope bathtub principle**: when the prescribed mass $M \ge 0$ is
strictly smaller than the total envelope capacity $\int_{\mathbb{R}^n} h(\|\xi\|)\,d\xi$ and
$\|\xi\|^2 f(\xi)$ is integrable, there exists a finite radius $R \ge 0$ achieving exact Bochner
ball mass $\int_{B_R(0)} h(\|\xi\|)\,d\xi = M$ and minimizing the Bochner second moment. -/
theorem bathtub_radial_envelope_finite_radius {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℝ}
    (hh_nonneg : ∀ r ≥ 0, 0 ≤ h r)
    (hh_loc : LocallyIntegrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ h ‖ξ‖) volume)
    {M : ℝ} (hM : 0 ≤ M)
    (hcap : ENNReal.ofReal M < ∫⁻ ξ : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (h ‖ξ‖))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_int : Integrable f volume)
    (hf_mom : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2 * f ξ) volume)
    (hf_bounds : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ f ξ ∧ f ξ ≤ h ‖ξ‖)
    (hf_mass : (∫ ξ : EuclideanSpace ℝ (Fin n), f ξ) = M) :
    ∃ R : ℝ, 0 ≤ R ∧
      (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, h ‖ξ‖) = M ∧
      (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖ξ‖ ^ 2 * h ‖ξ‖) ≤
        ∫ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ^ 2 * f ξ := by
  let E := EuclideanSpace ℝ (Fin n)
  let H : ℝ → ℝ := fun r ↦ ∫ ξ in Metric.ball (0 : E) r, h ‖ξ‖
  rw [← iSup_lintegral_ball_nat_eq hh_loc, lt_iSup_iff] at hcap
  obtain ⟨k, hk⟩ := hcap
  have hk_real : M < H k := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_radial_ball hh_loc k)
      (ae_of_all _ fun ξ ↦ hh_nonneg ‖ξ‖ (norm_nonneg ξ))] at hk
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hM).mp hk
  have hH_zero : H 0 = 0 := by simp [H]
  obtain ⟨r, hr_Icc, hr_eq⟩ := intermediate_value_Icc (Nat.cast_nonneg k)
    (continuous_ball_mass hn hh_nonneg hh_loc).continuousOn
    ⟨by simpa [hH_zero] using hM, hk_real.le⟩
  obtain ⟨_, hφ_nn, hφ_eq⟩ := bathtub_finite_radius_diff_identity hh_nonneg hh_loc
    hr_Icc.1 hf_int hf_mom hf_bounds (hr_eq.trans hf_mass.symm)
  exact ⟨r, hr_Icc.1, hr_eq, by linarith [integral_nonneg_of_ae hφ_nn]⟩

/-- **Finite-radius radial-envelope bathtub principle for nonincreasing profiles**: specialization
of `Papers.arxiv_2609_23923.bathtub_radial_envelope_finite_radius` when $h$ is antitone on
$[0, \infty)$. -/
theorem bathtub_radial_envelope_finite_radius_of_antitoneOn {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℝ}
    (hh_nonneg : ∀ r ≥ 0, 0 ≤ h r) (hh_anti : AntitoneOn h (Set.Ici 0))
    {M : ℝ} (hM : 0 ≤ M)
    (hcap : ENNReal.ofReal M < ∫⁻ ξ : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (h ‖ξ‖))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_int : Integrable f volume)
    (hf_mom : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2 * f ξ) volume)
    (hf_bounds : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ f ξ ∧ f ξ ≤ h ‖ξ‖)
    (hf_mass : (∫ ξ : EuclideanSpace ℝ (Fin n), f ξ) = M) :
    ∃ R : ℝ, 0 ≤ R ∧
      (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, h ‖ξ‖) = M ∧
      (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖ξ‖ ^ 2 * h ‖ξ‖) ≤
        ∫ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ^ 2 * f ξ :=
  bathtub_radial_envelope_finite_radius hn hh_nonneg
    (locallyIntegrable_radial_of_antitoneOn hh_nonneg hh_anti)
    hM hcap hf_int hf_mom hf_bounds hf_mass

/-- **Equality in the radial-envelope bathtub inequality**: for a finite filling radius $R \ge 0$
in dimension $n \ge 1$, the second moment of $f$ equals $\int_{B_R(0)} \|\xi\|^2 h(\|\xi\|)\,d\xi$
if and only if $f(\xi) = h(\|\xi\|)\mathbf{1}_{B_R(0)}(\xi)$ almost everywhere on $\mathbb{R}^n$. -/
theorem bathtub_radial_envelope_eq_iff {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℝ}
    (hh_nonneg : ∀ r ≥ 0, 0 ≤ h r)
    (hh_loc : LocallyIntegrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ h ‖ξ‖) volume)
    {R : ℝ} (hR : 0 ≤ R)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_int : Integrable f volume)
    (hf_bounds : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ f ξ ∧ f ξ ≤ h ‖ξ‖)
    (hf_mom : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2 * f ξ) volume)
    (hf_mass : (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, h ‖ξ‖) =
      ∫ ξ : EuclideanSpace ℝ (Fin n), f ξ) :
    (∫ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ^ 2 * f ξ) =
        (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖ξ‖ ^ 2 * h ‖ξ‖) ↔
      f =ᵐ[volume] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun ξ ↦ h ‖ξ‖) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := nontrivial_euclideanSpace_of_one_le hn
  let gR : E → ℝ := (Metric.ball (0 : E) R).indicator (fun ξ ↦ h ‖ξ‖)
  obtain ⟨hφ_int, hφ_nn, hφ_eq⟩ :=
    bathtub_finite_radius_diff_identity hh_nonneg hh_loc hR hf_int hf_mom hf_bounds hf_mass
  constructor
  · intro heq
    have hint_zero : (∫ ξ : E, (‖ξ‖ ^ 2 - R ^ 2) * (f ξ - gR ξ)) = 0 := by
      rw [hφ_eq, heq, sub_self]
    have hae_zero : (fun ξ : E ↦ (‖ξ‖ ^ 2 - R ^ 2) * (f ξ - gR ξ)) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hφ_nn hφ_int).mp hint_zero
    have hsphere : (volume : Measure E) (Metric.sphere (0 : E) R) = 0 :=
      Measure.addHaar_sphere volume 0 R
    filter_upwards [hae_zero, compl_mem_ae_iff.mpr hsphere] with ξ hξ_prod hξ_sp
    have hne : ‖ξ‖ ≠ R := by simpa [Metric.mem_sphere, dist_zero_right] using hξ_sp
    have hsq_ne : ‖ξ‖ ^ 2 - R ^ 2 ≠ 0 := by
      intro hsq
      exact hne ((sq_eq_sq₀ (norm_nonneg ξ) hR).mp (sub_eq_zero.mp hsq))
    rcases mul_eq_zero.mp hξ_prod with hsq | hdiff
    · exact absurd hsq hsq_ne
    · exact sub_eq_zero.mp hdiff
  · intro hae
    have hcongr : (fun ξ : E ↦ ‖ξ‖ ^ 2 * f ξ) =ᵐ[volume]
        (Metric.ball (0 : E) R).indicator (fun ξ ↦ ‖ξ‖ ^ 2 * h ‖ξ‖) := by
      filter_upwards [hae] with ξ hξ
      rw [hξ]
      by_cases hmem : ξ ∈ Metric.ball (0 : E) R <;> simp [hmem]
    rw [integral_congr_ae hcongr, integral_indicator measurableSet_ball]

section
set_option linter.unusedVariables false

/-- Direct positive ground witness instantiating `bathtub_radial_envelope` on the 2D unit-disc
indicator under the constant radial envelope `h _ = 1`. -/
theorem bathtub_radial_envelope_unitDisk_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ (1 : ℝ))
    ∃ R : ENNReal,
      (∫⁻ ξ in Metric.eball (0 : EuclideanSpace ℝ (Fin 2)) R, ENNReal.ofReal 1) =
        ENNReal.ofReal Real.pi ∧
      (∫⁻ ξ in Metric.eball (0 : EuclideanSpace ℝ (Fin 2)) R, ENNReal.ofReal (‖ξ‖ ^ 2 * 1)) ≤
        ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖ξ‖ ^ 2 * f ξ) := by
  intro f
  have hball_vol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      ENNReal.ofReal Real.pi := by
    rw [EuclideanSpace.volume_ball_fin_two]
    simp
  have hcap : ENNReal.ofReal Real.pi ≤
      ∫⁻ _ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (1 : ℝ) := by
    calc
      ENNReal.ofReal Real.pi
        = ∫⁻ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ENNReal.ofReal (1 : ℝ) := by
            simp [hball_vol]
      _ ≤ ∫⁻ _ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (1 : ℝ) :=
            setLIntegral_le_lintegral _ _
  have hf_int : Integrable f volume :=
    (integrableOn_const (C := (1 : ℝ))
      (by rw [hball_vol]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_ball
  have hf_bounds : ∀ᵐ ξ : EuclideanSpace ℝ (Fin 2), 0 ≤ f ξ ∧ f ξ ≤ 1 :=
    Eventually.of_forall fun ξ ↦ by
      by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;> simp [f, hξ]
  have hf_mass : (∫ ξ : EuclideanSpace ℝ (Fin 2), f ξ) = Real.pi := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, hball_vol, ENNReal.toReal_ofReal Real.pi_nonneg]
  exact bathtub_radial_envelope (by decide : 1 ≤ 2) (fun _ _ ↦ zero_le_one)
    (locallyIntegrable_const 1) Real.pi_nonneg hcap hf_int hf_bounds hf_mass

end

end BathtubPrinciple

/-! ### Radial Frequency Envelope and Polar Moment Identities -/

section RadialFrequencyEnvelope

/-- Radial Fourier-density envelope $h_L(r) = \frac{V}{(2\pi)^n} \min\{1, L / r^2\}$, taking the
constant value $\frac{V}{(2\pi)^n}$ at $r = 0$. -/
def radialFrequencyEnvelope (n : ℕ) (V L r : ℝ) : ℝ :=
  V / (2 * Real.pi) ^ n * if r = 0 then 1 else min 1 (L / r ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2609_23923.radialFrequencyEnvelope`. -/
theorem radialFrequencyEnvelope_def (n : ℕ) (V L r : ℝ) :
    radialFrequencyEnvelope n V L r =
      V / (2 * Real.pi) ^ n * if r = 0 then 1 else min 1 (L / r ^ 2) :=
  rfl

/-- Evaluation of `Papers.arxiv_2609_23923.radialFrequencyEnvelope` at the origin $r = 0$. -/
@[simp, grind =]
theorem radialFrequencyEnvelope_zero (n : ℕ) (V L : ℝ) :
    radialFrequencyEnvelope n V L 0 = V / (2 * Real.pi) ^ n := by
  simp [radialFrequencyEnvelope_def]

/-- Evaluation of `Papers.arxiv_2609_23923.radialFrequencyEnvelope` away from the origin
($r \ne 0$). -/
theorem radialFrequencyEnvelope_of_ne_zero {n : ℕ} {V L r : ℝ} (hr : r ≠ 0) :
    radialFrequencyEnvelope n V L r = V / (2 * Real.pi) ^ n * min 1 (L / r ^ 2) := by
  simp [radialFrequencyEnvelope_def, hr]

/-- Threshold reformulation of `Papers.arxiv_2609_23923.radialFrequencyEnvelope` for $L \ge 0$: the
envelope is constant on $r^2 \le L$ and decays as $L / r^2$ for $r^2 > L$. -/
theorem radialFrequencyEnvelope_eq_ite_sq {n : ℕ} {V L : ℝ} (hL : 0 ≤ L) (r : ℝ) :
    radialFrequencyEnvelope n V L r =
      V / (2 * Real.pi) ^ n * if r ^ 2 ≤ L then 1 else L / r ^ 2 := by
  rw [radialFrequencyEnvelope_def]
  congr 1
  rcases eq_or_ne r 0 with rfl | hr
  · simp [hL]
  · have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    simp only [hr, ↓reduceIte]
    split_ifs with hle
    · exact min_eq_left ((one_le_div hr2).mpr hle)
    · exact min_eq_right ((div_le_one hr2).mpr (lt_of_not_ge hle).le)

/-- Nonnegativity of `Papers.arxiv_2609_23923.radialFrequencyEnvelope` for $V \ge 0$ and
$L \ge 0$. -/
theorem radialFrequencyEnvelope_nonneg {n : ℕ} {V L : ℝ} (hV : 0 ≤ V) (hL : 0 ≤ L) (r : ℝ) :
    0 ≤ radialFrequencyEnvelope n V L r := by
  rw [radialFrequencyEnvelope_def]
  split_ifs <;> positivity

/-- Global continuity of $r \mapsto \text{radialFrequencyEnvelope } n\ V\ L\ r$ when $L > 0$. -/
theorem continuous_radialFrequencyEnvelope {n : ℕ} {V L : ℝ} (hL : 0 < L) :
    Continuous (radialFrequencyEnvelope n V L) := by
  have heq : radialFrequencyEnvelope n V L =
      fun r : ℝ ↦ V / (2 * Real.pi) ^ n * (L / max (r ^ 2) L) := by
    ext r
    rw [radialFrequencyEnvelope_eq_ite_sq hL.le r]
    congr 1
    split_ifs with hle
    · rw [max_eq_right hle, div_self hL.ne']
    · rw [max_eq_left (lt_of_not_ge hle).le]
  rw [heq]
  refine continuous_const.mul (continuous_const.div ((continuous_pow 2).max continuous_const) ?_)
  intro r
  exact (lt_of_lt_of_le hL (le_max_right (r ^ 2) L)).ne'

/-- Radial monotonicity: for $V \ge 0$ and $L \ge 0$, `radialFrequencyEnvelope n V L` is
nonincreasing on $[0, \infty)$. -/
theorem antitoneOn_radialFrequencyEnvelope {n : ℕ} {V L : ℝ} (hV : 0 ≤ V) (hL : 0 ≤ L) :
    AntitoneOn (radialFrequencyEnvelope n V L) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hr
  rw [radialFrequencyEnvelope_eq_ite_sq hL r₁, radialFrequencyEnvelope_eq_ite_sq hL r₂]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := sq_le_sq' (by linarith [mem_Ici.mp hr₁]) hr
  split_ifs with h2 h1 h1
  · exact le_rfl
  · exact absurd (hsq.trans h2) h1
  · have hr2_pos : 0 < r₂ ^ 2 := lt_of_le_of_lt hL (lt_of_not_ge h2)
    exact (div_le_one hr2_pos).mpr (lt_of_not_ge h2).le
  · have hr1_pos : 0 < r₁ ^ 2 := lt_of_le_of_lt hL (lt_of_not_ge h1)
    exact div_le_div_of_nonneg_left hL hr1_pos hsq

/-- Polar-coordinate reduction of a continuous radial integrand on `Metric.ball 0 R` ($R \ge 0$,
$n \ge 1$) to a one-dimensional interval integral:
$$\int_{B_R(0)} g(\|\xi\|)\,d\xi = n \omega_n \int_0^R s^{n-1} g(s)\,ds.$$ -/
private lemma setIntegral_radial_ball_eq_intervalIntegral {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    (hR : 0 ≤ R) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, g ‖ξ‖) =
      (n : ℝ) * unitBallVolume n * ∫ s in (0 : ℝ)..R, s ^ (n - 1) * g s := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := nontrivial_euclideanSpace_of_one_le hn
  have hcont : Continuous (fun ξ : E ↦ g ‖ξ‖) := hg.comp continuous_norm
  have hint : IntegrableOn (fun ξ : E ↦ g ‖ξ‖) (Metric.ball (0 : E) R) volume :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint]
  have hfin : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  rw [hfin]
  have hcongr : ∫ s in Ioo (0 : ℝ) R,
        s ^ (n - 1) • ∫ θ : sphere (0 : E) 1, g ‖s • (θ : E)‖ ∂(volume : Measure E).toSphere =
      ∫ s in Ioo (0 : ℝ) R, ((n : ℝ) * unitBallVolume n) * (s ^ (n - 1) * g s) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs_nn : 0 ≤ s := hs.1.le
    have hnorm : ∀ θ : sphere (0 : E) 1, ‖s • (θ : E)‖ = s := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs_nn]
    simp_rw [hnorm]
    rw [integral_const, Measure.toSphere_real_apply_univ, hfin, ← unitBallVolume_def,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR]

/-- Constant-envelope ball mass formula: for $n \ge 1$ and $R \ge 0$,
$$\int_{B_R(0)} \frac{V}{(2\pi)^n}\,d\xi = \alpha_n(V) R^n.$$ -/
theorem setIntegral_const_ball_mass {n : ℕ} (hn : 1 ≤ n) {V R : ℝ} (hR : 0 ≤ R) :
    (∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, (V / (2 * Real.pi) ^ n)) =
      volumeScaleFactor n V * R ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [setIntegral_radial_ball_eq_intervalIntegral hn hR (g := fun _ ↦ V / (2 * Real.pi) ^ n)
    continuous_const]
  simp_rw [mul_comm _ (V / (2 * Real.pi) ^ n)]
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero,
    Nat.sub_add_cancel hn,
    show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast Nat.sub_add_cancel hn,
    volumeScaleFactor_def]
  field_simp

/-- Constant-envelope ball second-moment formula: for $n \ge 1$ and $R \ge 0$,
$$\int_{B_R(0)} \|\xi\|^2 \frac{V}{(2\pi)^n}\,d\xi = \alpha_n(V) \frac{n}{n + 2} R^{n + 2}.$$ -/
theorem setIntegral_norm_sq_const_ball {n : ℕ} (hn : 1 ≤ n) {V R : ℝ} (hR : 0 ≤ R) :
    (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖ξ‖ ^ 2 * (V / (2 * Real.pi) ^ n)) =
      volumeScaleFactor n V * ((n : ℝ) / ((n : ℝ) + 2)) * R ^ (n + 2) := by
  rw [setIntegral_radial_ball_eq_intervalIntegral hn hR
    (g := fun s ↦ s ^ 2 * (V / (2 * Real.pi) ^ n)) (by fun_prop)]
  have hpow : ∀ s : ℝ, s ^ (n - 1) * (s ^ 2 * (V / (2 * Real.pi) ^ n)) =
      (V / (2 * Real.pi) ^ n) * s ^ (n + 1) := fun s ↦ by
    calc s ^ (n - 1) * (s ^ 2 * (V / (2 * Real.pi) ^ n))
      _ = (V / (2 * Real.pi) ^ n) * (s ^ (n - 1) * s ^ 2) := by ring
      _ = (V / (2 * Real.pi) ^ n) * s ^ (n + 1) := by
        rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
  simp_rw [hpow]
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero,
    show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring, volumeScaleFactor_def]
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp

private lemma sqrt_pow_eq_rpow_div_two {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    Real.sqrt L ^ n = L ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL]
  ring_nf

/-- Sub/super-threshold polar decomposition of $\int_{B_R(0)} \|\xi\|^m h_L(\|\xi\|)\,d\xi$ at
the transition radius $r_0 = \sqrt{L} \le R$. -/
private lemma setIntegral_pow_mul_radialFrequencyEnvelope_split {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    {V L R : ℝ} (hL : 0 < L) (hR : Real.sqrt L ≤ R) :
    (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖ξ‖ ^ m * radialFrequencyEnvelope n V L ‖ξ‖) =
      (n : ℝ) * volumeScaleFactor n V *
        (Real.sqrt L ^ (n + m) / ((n : ℝ) + (m : ℝ)) +
          L * ∫ s in Real.sqrt L..R, s ^ (n - 1 + m) / s ^ 2) := by
  let r₀ : ℝ := Real.sqrt L
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hL
  have hr₀_sq : r₀ ^ 2 = L := Real.sq_sqrt hL.le
  have hR_nn : 0 ≤ R := (hr₀_pos.trans_le hR).le
  have hg_cont : Continuous (fun s : ℝ ↦ s ^ m * radialFrequencyEnvelope n V L s) :=
    (continuous_pow m).mul (continuous_radialFrequencyEnvelope hL)
  rw [setIntegral_radial_ball_eq_intervalIntegral hn hR_nn hg_cont]
  have hint_full :
      Continuous (fun s : ℝ ↦ s ^ (n - 1) * (s ^ m * radialFrequencyEnvelope n V L s)) :=
    (continuous_pow (n - 1)).mul hg_cont
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_full.intervalIntegrable 0 r₀) (hint_full.intervalIntegrable r₀ R)]
  have hI1 : (∫ s in (0 : ℝ)..r₀, s ^ (n - 1) * (s ^ m * radialFrequencyEnvelope n V L s)) =
      (V / (2 * Real.pi) ^ n) * (r₀ ^ (n + m) / ((n : ℝ) + (m : ℝ))) := by
    have hcongr : EqOn (fun s : ℝ ↦ s ^ (n - 1) * (s ^ m * radialFrequencyEnvelope n V L s))
        (fun s : ℝ ↦ (V / (2 * Real.pi) ^ n) * s ^ (n - 1 + m)) (Set.uIcc 0 r₀) := by
      rw [Set.uIcc_of_le hr₀_pos.le]
      intro s hs
      dsimp only
      have hs_sq : s ^ 2 ≤ L := by
        rw [← hr₀_sq]
        exact sq_le_sq' (by linarith [hs.1]) hs.2
      rw [radialFrequencyEnvelope_eq_ite_sq hL.le s]
      simp only [hs_sq, ↓reduceIte]
      calc s ^ (n - 1) * (s ^ m * (V / (2 * Real.pi) ^ n * 1))
        _ = (V / (2 * Real.pi) ^ n) * (s ^ (n - 1) * s ^ m) := by ring
        _ = (V / (2 * Real.pi) ^ n) * s ^ (n - 1 + m) := by rw [← pow_add]
    have hexp : n - 1 + m + 1 = n + m := by omega
    have hcast : ((n - 1 + m : ℕ) : ℝ) + 1 = (n : ℝ) + (m : ℝ) := by
      exact_mod_cast hexp
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (by omega), sub_zero, hexp, hcast]
  have hI2 : (∫ s in r₀..R, s ^ (n - 1) * (s ^ m * radialFrequencyEnvelope n V L s)) =
      ((V / (2 * Real.pi) ^ n) * L) * ∫ s in r₀..R, s ^ (n - 1 + m) / s ^ 2 := by
    have hcongr : EqOn (fun s : ℝ ↦ s ^ (n - 1) * (s ^ m * radialFrequencyEnvelope n V L s))
        (fun s : ℝ ↦ ((V / (2 * Real.pi) ^ n) * L) * (s ^ (n - 1 + m) / s ^ 2))
        (Set.uIcc r₀ R) := by
      rw [Set.uIcc_of_le hR]
      intro s hs
      dsimp only
      have hs_pos : 0 < s := lt_of_lt_of_le hr₀_pos hs.1
      have hs_sq : L ≤ s ^ 2 := by
        rw [← hr₀_sq]
        exact sq_le_sq' (by linarith) hs.1
      rw [radialFrequencyEnvelope_of_ne_zero hs_pos.ne',
        min_eq_right ((div_le_one (sq_pos_of_pos hs_pos)).mpr hs_sq), pow_add]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  rw [hI1, hI2, volumeScaleFactor_def]
  ring

/-- Unified super-threshold ball second-moment formula in any dimension $n \ge 1$: for $L > 0$ and
$x \ge 1$,
$$\int_{B_{x\sqrt{L}}(0)} \|\xi\|^2 h_L(\|\xi\|)\,d\xi =
  \alpha_n(V) L^{1 + n/2} \Bigl(x^n - \frac{2}{n + 2}\Bigr).$$ -/
private lemma setIntegral_norm_sq_radialFrequencyEnvelope_of_one_le {n : ℕ} (hn : 1 ≤ n)
    {V L x : ℝ} (hL : 0 < L) (hx : 1 ≤ x) :
    (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (x * Real.sqrt L),
        ‖ξ‖ ^ 2 * radialFrequencyEnvelope n V L ‖ξ‖) =
      volumeScaleFactor n V * L ^ (1 + (n : ℝ) / 2) * (x ^ n - 2 / ((n : ℝ) + 2)) := by
  let r₀ : ℝ := Real.sqrt L
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hL
  have hr₀_le : r₀ ≤ x * r₀ := by nlinarith
  rw [setIntegral_pow_mul_radialFrequencyEnvelope_split hn 2 hL hr₀_le]
  have htail : (∫ s in r₀..(x * r₀), s ^ (n - 1 + 2) / s ^ 2) =
      ((x * r₀) ^ n - r₀ ^ n) / (n : ℝ) := by
    have hcongr : EqOn (fun s : ℝ ↦ s ^ (n - 1 + 2) / s ^ 2)
        (fun s : ℝ ↦ s ^ (n - 1)) (Set.uIcc r₀ (x * r₀)) := by
      rw [Set.uIcc_of_le hr₀_le]
      intro s hs
      have hs2 : s ^ 2 ≠ 0 := (sq_pos_of_pos (lt_of_lt_of_le hr₀_pos hs.1)).ne'
      dsimp only
      rw [pow_add, mul_div_cancel_right₀ _ hs2]
    rw [intervalIntegral.integral_congr hcongr, integral_pow, Nat.sub_add_cancel hn,
      show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast Nat.sub_add_cancel hn]
  have hr₀_n : r₀ ^ n = L ^ ((n : ℝ) / 2) := sqrt_pow_eq_rpow_div_two hL.le n
  have hL_rpow : L * L ^ ((n : ℝ) / 2) = L ^ (1 + (n : ℝ) / 2) := by
    rw [← Real.rpow_one_add' hL.le (by positivity)]
  have hr₀_n2 : r₀ ^ (n + 2) = L ^ (1 + (n : ℝ) / 2) := by
    rw [pow_add, hr₀_n, Real.sq_sqrt hL.le, mul_comm, hL_rpow]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  change (n : ℝ) * volumeScaleFactor n V *
      (r₀ ^ (n + 2) / ((n : ℝ) + ((2 : ℕ) : ℝ)) +
        L * ∫ s in r₀..(x * r₀), s ^ (n - 1 + 2) / s ^ 2) = _
  rw [htail, mul_pow, hr₀_n, hr₀_n2, Nat.cast_ofNat, ← hL_rpow]
  field_simp
  ring

/-- Higher-dimensional super-threshold ball mass formula: for $n \ge 3$, $L > 0$, and $x \ge 1$,
$$\int_{B_{x\sqrt{L}}(0)} h_L(\|\xi\|)\,d\xi =
  \alpha_n(V) L^{n/2} \frac{n x^{n-2} - 2}{n - 2}.$$ -/
theorem setIntegral_radialFrequencyEnvelope_highDim {n : ℕ} (hn : 3 ≤ n) {V L x : ℝ}
    (hL : 0 < L) (hx : 1 ≤ x) :
    (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (x * Real.sqrt L),
        radialFrequencyEnvelope n V L ‖ξ‖) =
      volumeScaleFactor n V * L ^ ((n : ℝ) / 2) *
        (((n : ℝ) * x ^ (n - 2) - 2) / ((n : ℝ) - 2)) := by
  have hn1 : 1 ≤ n := by omega
  let r₀ : ℝ := Real.sqrt L
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hL
  have hr₀_le : r₀ ≤ x * r₀ := by nlinarith
  have h0 := setIntegral_pow_mul_radialFrequencyEnvelope_split hn1 0 hL
    (V := V) (R := x * r₀) hr₀_le
  simp only [pow_zero, one_mul, Nat.cast_zero, add_zero] at h0
  rw [h0]
  have htail : (∫ s in r₀..(x * r₀), s ^ (n - 1) / s ^ 2) =
      ((x * r₀) ^ (n - 2) - r₀ ^ (n - 2)) / ((n : ℝ) - 2) := by
    have hcongr : EqOn (fun s : ℝ ↦ s ^ (n - 1) / s ^ 2)
        (fun s : ℝ ↦ s ^ (n - 3)) (Set.uIcc r₀ (x * r₀)) := by
      rw [Set.uIcc_of_le hr₀_le]
      intro s hs
      have hs2 : s ^ 2 ≠ 0 := (sq_pos_of_pos (lt_of_lt_of_le hr₀_pos hs.1)).ne'
      dsimp only
      rw [show n - 1 = n - 3 + 2 by omega, pow_add, mul_div_cancel_right₀ _ hs2]
    have hsub3 : n - 3 + 1 = n - 2 := by omega
    have hcast3 : ((n - 3 : ℕ) : ℝ) + 1 = (n : ℝ) - 2 := by
      have hreal : ((n - 3 : ℕ) : ℝ) + 3 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
      linarith
    rw [intervalIntegral.integral_congr hcongr, integral_pow, hsub3, hcast3]
  have hr₀_n : r₀ ^ n = L ^ ((n : ℝ) / 2) := sqrt_pow_eq_rpow_div_two hL.le n
  have hL_r0_n2 : L * r₀ ^ (n - 2) = L ^ ((n : ℝ) / 2) := by
    calc L * r₀ ^ (n - 2) = r₀ ^ 2 * r₀ ^ (n - 2) := by rw [Real.sq_sqrt hL.le]
      _ = r₀ ^ n := by rw [← pow_add, show 2 + (n - 2) = n by omega]
      _ = L ^ ((n : ℝ) / 2) := hr₀_n
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn1).ne'
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  change (n : ℝ) * volumeScaleFactor n V *
      (r₀ ^ n / (n : ℝ) + L * ∫ s in r₀..(x * r₀), s ^ (n - 1) / s ^ 2) = _
  rw [htail, mul_pow, hr₀_n, ← hL_r0_n2]
  field_simp
  ring

/-- Higher-dimensional super-threshold ball second-moment formula: for $n \ge 3$, $L > 0$, and
$x \ge 1$,
$$\int_{B_{x\sqrt{L}}(0)} \|\xi\|^2 h_L(\|\xi\|)\,d\xi =
  \alpha_n(V) L^{1 + n/2} \Bigl(x^n - \frac{2}{n + 2}\Bigr).$$ -/
theorem setIntegral_norm_sq_radialFrequencyEnvelope_highDim {n : ℕ} (hn : 3 ≤ n) {V L x : ℝ}
    (hL : 0 < L) (hx : 1 ≤ x) :
    (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (x * Real.sqrt L),
        ‖ξ‖ ^ 2 * radialFrequencyEnvelope n V L ‖ξ‖) =
      volumeScaleFactor n V * L ^ (1 + (n : ℝ) / 2) * (x ^ n - 2 / ((n : ℝ) + 2)) :=
  setIntegral_norm_sq_radialFrequencyEnvelope_of_one_le (by omega) hL hx

/-- Two-dimensional super-threshold ball mass formula: for $L > 0$ and $y \ge 1$,
$$\int_{B_{\sqrt{yL}}(0)} h_L(\|\xi\|)\,d\xi = \alpha_2(V) L (1 + \log y).$$ -/
theorem setIntegral_radialFrequencyEnvelope_twoDim {V L y : ℝ} (hL : 0 < L) (hy : 1 ≤ y) :
    (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (y * L)),
        radialFrequencyEnvelope 2 V L ‖ξ‖) =
      volumeScaleFactor 2 V * L * (1 + Real.log y) := by
  let r₀ : ℝ := Real.sqrt L
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hL
  let R : ℝ := Real.sqrt (y * L)
  have hR_eq : R = Real.sqrt y * r₀ := Real.sqrt_mul (by linarith) L
  have hr₀_le : r₀ ≤ R := by
    have : 1 ≤ Real.sqrt y := Real.one_le_sqrt.mpr hy
    rw [hR_eq]
    nlinarith
  have hR_pos : 0 < R := lt_of_lt_of_le hr₀_pos hr₀_le
  have h0 := setIntegral_pow_mul_radialFrequencyEnvelope_split (by omega : 1 ≤ 2) 0 hL
    (V := V) (R := R) hr₀_le
  simp only [pow_zero, one_mul, Nat.cast_zero, add_zero, Nat.reduceSub, pow_one,
    Nat.cast_ofNat] at h0
  rw [h0]
  have htail : (∫ s in r₀..R, s / s ^ 2) = Real.log y / 2 := by
    have hcongr : EqOn (fun s : ℝ ↦ s / s ^ 2) (fun s : ℝ ↦ s⁻¹) (Set.uIcc r₀ R) := by
      rw [Set.uIcc_of_le hr₀_le]
      intro s hs
      dsimp only
      have hs_ne : s ≠ 0 := (lt_of_lt_of_le hr₀_pos hs.1).ne'
      field_simp
    rw [intervalIntegral.integral_congr hcongr, integral_inv_of_pos hr₀_pos hR_pos, hR_eq,
      mul_div_cancel_right₀ _ hr₀_pos.ne', Real.log_sqrt (by linarith)]
  change (2 : ℝ) * volumeScaleFactor 2 V *
      (r₀ ^ 2 / 2 + L * ∫ s in r₀..R, s / s ^ 2) = _
  rw [htail, Real.sq_sqrt hL.le]
  ring

/-- Two-dimensional super-threshold ball second-moment formula: for $L > 0$ and $y \ge 1$,
$$\int_{B_{\sqrt{yL}}(0)} \|\xi\|^2 h_L(\|\xi\|)\,d\xi =
  \alpha_2(V) L^2 \Bigl(y - \frac{1}{2}\Bigr).$$ -/
theorem setIntegral_norm_sq_radialFrequencyEnvelope_twoDim {V L y : ℝ} (hL : 0 < L) (hy : 1 ≤ y) :
    (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (y * L)),
        ‖ξ‖ ^ 2 * radialFrequencyEnvelope 2 V L ‖ξ‖) =
      volumeScaleFactor 2 V * L ^ 2 * (y - 1 / 2) := by
  have hy_nn : 0 ≤ y := by linarith
  rw [Real.sqrt_mul hy_nn L,
    setIntegral_norm_sq_radialFrequencyEnvelope_of_one_le (by omega : 1 ≤ 2) hL
      (Real.one_le_sqrt.mpr hy),
    show (1 : ℝ) + ((2 : ℕ) : ℝ) / 2 = (2 : ℝ) by norm_num, Real.rpow_two,
    Real.sq_sqrt hy_nn]
  norm_num

/-- Divergence of the total capacity of `radialFrequencyEnvelope` in dimension $n \ge 2$ when
$V > 0$ and $L > 0$: $\int_{\mathbb{R}^n} h_L(\|\xi\|)\,d\xi = +\infty$. -/
theorem lintegral_radialFrequencyEnvelope_eq_top {n : ℕ} (hn : 2 ≤ n) {V L : ℝ}
    (hV : 0 < V) (hL : 0 < L) :
    (∫⁻ ξ : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (radialFrequencyEnvelope n V L ‖ξ‖)) = ⊤ := by
  let E := EuclideanSpace ℝ (Fin n)
  let I : ENNReal := ∫⁻ ξ : E, ENNReal.ofReal (radialFrequencyEnvelope n V L ‖ξ‖)
  have hball_le : ∀ R : ℝ,
      ENNReal.ofReal (∫ ξ in Metric.ball (0 : E) R, radialFrequencyEnvelope n V L ‖ξ‖) ≤ I := by
    intro R
    have hint : IntegrableOn (fun ξ : E ↦ radialFrequencyEnvelope n V L ‖ξ‖)
        (Metric.ball 0 R) volume :=
      (((continuous_radialFrequencyEnvelope hL).comp continuous_norm).continuousOn
        |>.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun ξ ↦ radialFrequencyEnvelope_nonneg hV.le hL.le ‖ξ‖)]
    exact setLIntegral_le_lintegral _ _
  by_contra hne_top
  let M : ℝ := I.toReal + 1
  have hM_pos : 0 < M := by positivity
  suffices hex : ∃ R : ℝ, M ≤ ∫ ξ in Metric.ball (0 : E) R, radialFrequencyEnvelope n V L ‖ξ‖ by
    obtain ⟨R, hR⟩ := hex
    have hle : ENNReal.ofReal M ≤ I := (ENNReal.ofReal_le_ofReal hR).trans (hball_le R)
    have hreal : M ≤ I.toReal := by
      simpa [ENNReal.toReal_ofReal hM_pos.le] using ENNReal.toReal_mono hne_top hle
    linarith
  rcases eq_or_lt_of_le hn with rfl | hn3
  · let c : ℝ := volumeScaleFactor 2 V * L
    have hα2 : volumeScaleFactor 2 V ≠ 0 := (volumeScaleFactor_pos (by omega) hV).ne'
    have hc_pos : 0 < c := mul_pos (volumeScaleFactor_pos (by omega) hV) hL
    refine ⟨Real.sqrt (Real.exp (M / c) * L), ?_⟩
    rw [setIntegral_radialFrequencyEnvelope_twoDim hL (Real.one_le_exp (by positivity)),
      Real.log_exp]
    linarith [show volumeScaleFactor 2 V * L * (1 + M / c) = c + M by dsimp [c]; field_simp]
  · let c : ℝ := volumeScaleFactor n V * L ^ ((n : ℝ) / 2)
    have hc_pos : 0 < c :=
      mul_pos (volumeScaleFactor_pos (by omega) hV) (Real.rpow_pos_of_pos hL _)
    let x : ℝ := 1 + M / c
    have hx_ge : 1 ≤ x := le_add_of_nonneg_right (div_pos hM_pos hc_pos).le
    refine ⟨x * Real.sqrt L, ?_⟩
    rw [setIntegral_radialFrequencyEnvelope_highDim hn3 hL hx_ge]
    have hx_pow : x ≤ x ^ (n - 2) := by
      simpa using pow_le_pow_right₀ hx_ge (by omega : 1 ≤ n - 2)
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith [show (3 : ℝ) ≤ n from Nat.cast_le.mpr hn3]
    have hfrac_ge : x ≤ ((n : ℝ) * x ^ (n - 2) - 2) / ((n : ℝ) - 2) :=
      (le_div_iff₀ hn2_pos).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    nlinarith [mul_le_mul_of_nonneg_left hfrac_ge hc_pos.le,
      show c + M = c * x by dsimp [x]; field_simp]

end RadialFrequencyEnvelope

end Papers.arxiv_2609_23923
