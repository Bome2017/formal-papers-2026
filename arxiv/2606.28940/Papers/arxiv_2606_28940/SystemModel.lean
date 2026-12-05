module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushlendra Pandey, Nithin V Sabu, Abhishek
   K. Gupta, "Modeling and Analysis of Sensing Assisted UAV Networks for Urban Vehicular
   Communications", arXiv:2606.28940 (v1), https://arxiv.org/abs/2606.28940. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_28940/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2606_28940.CoxRealization
public import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# System Model: Channel, Blockage, Directional Radar Sensing, and Sensing Radius

This module formalizes Sections II.A–II.F (Definitions 3–4) of `arXiv:2606.28940v1`:

1. **Channel, RCS, and blockage models**:
   3D slant distance $d(r, H) = \sqrt{r^2 + H^2}$, millimeter-wave path loss with molecular
   absorption $g(d) = d^{-\alpha} e^{-\kappa_f d}$, Swerling I exponential radar cross-section law
   $\sigma \sim \mathrm{Exp}(1/\bar{\sigma})$, elevation-dependent sigmoid LoS probability
   $p_{\mathsf{L}}(r, H)$ with distance monotonicity on $(0, \infty)$, and its step-function limit
   as $b \to \infty$ defining the blockage cutoff radius $r_{\mathrm{L}} = H / \tan(\pi a / 180)$.
2. **Directional radar sensing (Definitions 3–4)**:
   sectored antenna gain $G_{\mathrm{s}}(\gamma) = \frac{2\pi}{3\gamma}$, monostatic echo SNR,
   detection and conditional detection probabilities $\mathrm{P_d}(r), \mathrm{P_d^{cond}}(r)$,
   monotonicity of conditional DP, and maximum reliable sensing distance
   $r_{\mathrm{s}} = \min(r_{\mathrm{s}}^{\mathrm{snr}}, r_{\mathrm{L}})$.

## Main declarations

- `Papers.arxiv_2606_28940.slantDist`, `Papers.arxiv_2606_28940.pathLoss`,
  `Papers.arxiv_2606_28940.swerlingRCSMeasure`, `Papers.arxiv_2606_28940.losProb`,
  `Papers.arxiv_2606_28940.nlosProb`, `Papers.arxiv_2606_28940.blockageRadius`,
  `Papers.arxiv_2606_28940.antitoneOn_losProb_Ioi`,
  `Papers.arxiv_2606_28940.tendsto_losProb_atTop_eq_one`,
  `Papers.arxiv_2606_28940.tendsto_losProb_atTop_eq_zero`:
  3D geometry, path loss, Swerling I RCS law, and sigmoid/step-function blockage.
- `Papers.arxiv_2606_28940.mainLobeGain`, `Papers.arxiv_2606_28940.effectiveSensingGain`,
  `Papers.arxiv_2606_28940.sensingSNR`, `Papers.arxiv_2606_28940.condDetectionProb`,
  `Papers.arxiv_2606_28940.detectionProb`, `Papers.arxiv_2606_28940.snrCondDetectionProb`,
  `Papers.arxiv_2606_28940.stepCondDetectionProb`,
  `Papers.arxiv_2606_28940.antitoneOn_condDetectionProb_Ioi`,
  `Papers.arxiv_2606_28940.reliableSensingDistSup`,
  `Papers.arxiv_2606_28940.snrSensingRadius`,
  `Papers.arxiv_2606_28940.maxReliableSensingRadius`:
  Definitions 3 and 4.

## Source correspondence

- `uav_isac_f.tex` (`arXiv:2606.28940v1`):
  Section II, lines 324–440 (eqs. (3)–(12),
  Definitions 3–4, Table II).

## Formalization Notes

None in Section II.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28940

/-! ### Section II: 3D slant distance, path loss, Swerling I RCS, and blockage model -/

/-- Three-dimensional slant distance $d(r) = \sqrt{r^2 + H^2}$ between a UAV at altitude $H$ and a
ground vehicle at horizontal distance $r$. -/
def slantDist (r H : ℝ) : ℝ :=
  √(r ^ 2 + H ^ 2)

/-- Defining equation for `slantDist`. -/
theorem slantDist_def (r H : ℝ) : slantDist r H = √(r ^ 2 + H ^ 2) := (rfl)

/-- The 3D slant distance is always nonnegative. -/
@[simp]
theorem slantDist_nonneg (r H : ℝ) : 0 ≤ slantDist r H :=
  Real.sqrt_nonneg _

/-- The 3D slant distance is strictly positive whenever $H > 0$. -/
theorem slantDist_pos_of_pos_right (r : ℝ) {H : ℝ} (hH : 0 < H) : 0 < slantDist r H :=
  Real.sqrt_pos.mpr (by positivity)

/-- The 3D slant distance is strictly positive whenever $r > 0$. -/
theorem slantDist_pos_of_pos_left {r : ℝ} (hr : 0 < r) (H : ℝ) : 0 < slantDist r H :=
  Real.sqrt_pos.mpr (by positivity)

/-- Square of the 3D slant distance: $d(r, H)^2 = r^2 + H^2$. -/
@[simp, grind =]
theorem sq_slantDist (r H : ℝ) : slantDist r H ^ 2 = r ^ 2 + H ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- At $r = 0$, the slant distance equals $|H|$ (and $H$ when $H \ge 0$). -/
@[simp]
theorem slantDist_zero_left {H : ℝ} (hH : 0 ≤ H) : slantDist 0 H = H := by
  simp [slantDist_def, Real.sqrt_sq hH]

/-- The slant distance is at least the altitude $H$. -/
theorem le_slantDist_right (r H : ℝ) : H ≤ slantDist r H := by
  calc H ≤ |H| := le_abs_self H
    _ = √(H ^ 2) := (Real.sqrt_sq_eq_abs H).symm
    _ ≤ √(r ^ 2 + H ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg r])

/-- The slant distance is at least the horizontal distance $r$. -/
theorem le_slantDist_left (r H : ℝ) : r ≤ slantDist r H := by
  calc r ≤ |r| := le_abs_self r
    _ = √(r ^ 2) := (Real.sqrt_sq_eq_abs r).symm
    _ ≤ √(r ^ 2 + H ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg H])

/-- The slant distance $r \mapsto \sqrt{r^2 + H^2}$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_slantDist (H : ℝ) : StrictMonoOn (fun r ↦ slantDist r H) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  dsimp only
  rw [slantDist_def, slantDist_def]
  apply Real.sqrt_lt_sqrt (by positivity)
  have hsq : r₁ ^ 2 < r₂ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hr₁, abs_of_nonneg hr₂])
  linarith

/-- Continuity of `slantDist · H`. -/
@[fun_prop]
theorem continuous_slantDist (H : ℝ) : Continuous (fun r ↦ slantDist r H) := by
  simp only [slantDist_def]; fun_prop

/-- Large-scale millimeter-wave path-loss model $g(d) = d^{-\alpha} \exp(-\kappa_f d)$ combining
geometric spreading with exponent $\alpha$ and molecular absorption $\kappa_f$. -/
def pathLoss (α κf d : ℝ) : ℝ :=
  d ^ (-α) * Real.exp (-κf * d)

/-- Defining equation for `pathLoss`. -/
theorem pathLoss_def (α κf d : ℝ) : pathLoss α κf d = d ^ (-α) * Real.exp (-κf * d) := (rfl)

/-- For $d > 0$, the path-loss factor $g(d)$ is strictly positive. -/
theorem pathLoss_pos (α κf : ℝ) {d : ℝ} (hd : 0 < d) : 0 < pathLoss α κf d :=
  mul_pos (Real.rpow_pos_of_pos hd _) (Real.exp_pos _)

/-- Reciprocal of the path-loss factor for $d > 0$: $(g(d))^{-1} = d^\alpha \exp(\kappa_f d)$. -/
theorem inv_pathLoss (α κf : ℝ) {d : ℝ} (hd : 0 < d) :
    (pathLoss α κf d)⁻¹ = d ^ α * Real.exp (κf * d) := by
  rw [pathLoss_def, mul_inv, ← Real.rpow_neg hd.le, neg_neg, ← Real.exp_neg, neg_mul, neg_neg]

/-- Exponential Swerling I radar cross-section distribution `expMeasure (1 / σBar)` with mean
$\bar{\sigma} > 0$. -/
def swerlingRCSMeasure (σBar : ℝ) : Measure ℝ :=
  expMeasure (1 / σBar)

/-- Defining equation for `swerlingRCSMeasure`. -/
theorem swerlingRCSMeasure_def (σBar : ℝ) : swerlingRCSMeasure σBar = expMeasure (1 / σBar) :=
  (rfl)

/-- For $\bar{\sigma} > 0$, the Swerling I RCS law has mean $\bar{\sigma}$. -/
@[simp]
theorem integral_id_swerlingRCSMeasure {σBar : ℝ} (hσ : 0 < σBar) :
    ∫ σ, σ ∂swerlingRCSMeasure σBar = σBar := by
  rw [swerlingRCSMeasure_def, TauCeti.Probability.integral_id_expMeasure (one_div_pos.mpr hσ),
    one_div, inv_inv]

/-- For $\bar{\sigma} > 0$ and $x \ge 0$, the Swerling I RCS tail probability is
$\mathbb{P}(\sigma > x) = \exp(-x / \bar{\sigma})$. -/
@[simp]
theorem measureReal_Ioi_swerlingRCSMeasure {σBar : ℝ} (hσ : 0 < σBar) {x : ℝ} (hx : 0 ≤ x) :
    (swerlingRCSMeasure σBar).real (Ioi x) = Real.exp (-x / σBar) := by
  rw [swerlingRCSMeasure_def,
    TauCeti.Probability.measureReal_Ioi_expMeasure (one_div_pos.mpr hσ) x, ite_eq_left_iff.mpr
      (fun h ↦ False.elim (h hx))]
  congr 1
  ring

/-- For $\bar{\sigma} > 0$ and $x \ge 0$, the Swerling I RCS survival probability is
$\mathbb{P}(\sigma \ge x) = \exp(-x / \bar{\sigma})$. -/
@[simp]
theorem measureReal_Ici_swerlingRCSMeasure {σBar : ℝ} (hσ : 0 < σBar) {x : ℝ} (hx : 0 ≤ x) :
    (swerlingRCSMeasure σBar).real (Ici x) = Real.exp (-x / σBar) := by
  have h_eq : Ici x = Ioi x ∪ {x} := by
    ext y
    simp [le_iff_lt_or_eq]
  have hsing : (swerlingRCSMeasure σBar) {x} = 0 := by
    rw [swerlingRCSMeasure_def]
    exact measure_singleton x
  have hm : (swerlingRCSMeasure σBar) (Ici x) = (swerlingRCSMeasure σBar) (Ioi x) := by
    refine le_antisymm ?_ (measure_mono Ioi_subset_Ici_self)
    rw [h_eq]
    calc (swerlingRCSMeasure σBar) (Ioi x ∪ {x})
        ≤ (swerlingRCSMeasure σBar) (Ioi x) + (swerlingRCSMeasure σBar) {x} :=
          measure_union_le _ _
      _ = (swerlingRCSMeasure σBar) (Ioi x) := by rw [hsing, add_zero]
  rw [measureReal_def, hm, ← measureReal_def, measureReal_Ioi_swerlingRCSMeasure hσ hx]

/-- Elevation angle $\theta_{\mathrm{e}}(r, H)$ in radians, equal to $\frac{\pi}{2} -
\arctan(r / H)$ for $H > 0$ (agreeing with $\arctan(H / r)$ on $(0, \infty) \times (0, \infty)$
and attaining $\frac{\pi}{2}$ directly beneath the UAV at $r = 0$, avoiding division by zero). -/
def elevationAngle (r H : ℝ) : ℝ :=
  if 0 < H then Real.pi / 2 - Real.arctan (r / H) else Real.arctan (H / r)

/-- Defining equation for `elevationAngle`. -/
theorem elevationAngle_def (r H : ℝ) :
    elevationAngle r H =
      if 0 < H then Real.pi / 2 - Real.arctan (r / H) else Real.arctan (H / r) := (rfl)

/-- For $H > 0$, `elevationAngle r H = Real.pi / 2 - Real.arctan (r / H)`. -/
theorem elevationAngle_eq_of_pos {r H : ℝ} (hH : 0 < H) :
    elevationAngle r H = Real.pi / 2 - Real.arctan (r / H) := by
  simp [elevationAngle_def, hH]

/-- Directly beneath a UAV at altitude $H > 0$ ($r = 0$), `elevationAngle 0 H = Real.pi / 2`. -/
@[simp, grind =]
theorem elevationAngle_zero {H : ℝ} (hH : 0 < H) : elevationAngle 0 H = Real.pi / 2 := by
  simp [elevationAngle_def, hH]

/-- For $r > 0$ and $H > 0$, `elevationAngle r H = Real.arctan (H / r)`. -/
theorem elevationAngle_eq_arctan_div {r H : ℝ} (hr : 0 < r) (hH : 0 < H) :
    elevationAngle r H = Real.arctan (H / r) := by
  rw [elevationAngle_eq_of_pos hH]
  simpa only [inv_div] using (Real.arctan_inv_of_pos (div_pos hr hH)).symm

/-- For $H > 0$ and $0 \le r$, `elevationAngle r H` lies in $(0, \pi / 2]$. -/
theorem elevationAngle_mem_Ioc {r H : ℝ} (hr : 0 ≤ r) (hH : 0 < H) :
    0 < elevationAngle r H ∧ elevationAngle r H ≤ Real.pi / 2 := by
  rw [elevationAngle_eq_of_pos hH]
  exact ⟨sub_pos.mpr (Real.arctan_lt_pi_div_two _),
    sub_le_self _ (Real.arctan_nonneg.mpr (div_nonneg hr hH.le))⟩

/-- For $H > 0$, `r ↦ elevationAngle r H` is antitone on all of `ℝ` (and hence on `[0, ∞)`). -/
theorem antitone_elevationAngle {H : ℝ} (hH : 0 < H) :
    Antitone (fun r ↦ elevationAngle r H) := by
  intro r₁ r₂ hle
  dsimp only
  rw [elevationAngle_eq_of_pos hH, elevationAngle_eq_of_pos hH]
  exact sub_le_sub_left (Real.arctan_mono (div_le_div_of_nonneg_right hle hH.le)) _

/-- Continuity of `r ↦ elevationAngle r H` when $H > 0$. -/
theorem continuous_elevationAngle {H : ℝ} (hH : 0 < H) :
    Continuous (fun r ↦ elevationAngle r H) := by
  have heq : (fun r ↦ elevationAngle r H) = fun r ↦ Real.pi / 2 - Real.arctan (r / H) :=
    funext fun r ↦ elevationAngle_eq_of_pos hH
  rw [heq]
  exact continuous_const.sub (Real.continuous_arctan.comp (continuous_id.div_const H))

/-- Sigmoid line-of-sight (LoS) blockage probability
$p_{\mathsf{L}}(r, H) = \left(1 + a \exp\!\left(-b\left[\frac{180}{\pi}\theta_{\mathrm{e}}(r, H)
  - a\right]\right)\right)^{-1}$. -/
def losProb (a b r H : ℝ) : ℝ :=
  1 / (1 + a * Real.exp (-b * ((180 / Real.pi) * elevationAngle r H - a)))

/-- Defining equation for `losProb`. -/
theorem losProb_def (a b r H : ℝ) :
    losProb a b r H =
      1 / (1 + a * Real.exp (-b * ((180 / Real.pi) * elevationAngle r H - a))) := (rfl)

/-- On $r > 0$ and $H > 0$, `losProb` equals the $\arctan(H / r)$ sigmoid expression. -/
theorem losProb_eq_arctan_div {a b r H : ℝ} (hr : 0 < r) (hH : 0 < H) :
    losProb a b r H =
      1 / (1 + a * Real.exp (-b * ((180 / Real.pi) * Real.arctan (H / r) - a))) := by
  rw [losProb_def, elevationAngle_eq_arctan_div hr hH]

/-- For $a \ge 0$, the LoS probability $p_{\mathsf{L}}(r, H)$ is strictly positive. -/
theorem losProb_pos {a : ℝ} (ha : 0 ≤ a) (b r H : ℝ) : 0 < losProb a b r H := by
  rw [losProb_def]
  have h : 0 ≤ a * Real.exp (-b * ((180 / Real.pi) * elevationAngle r H - a)) :=
    mul_nonneg ha (Real.exp_nonneg _)
  positivity

/-- For $a \ge 0$, the LoS probability satisfies $p_{\mathsf{L}}(r, H) \le 1$. -/
theorem losProb_le_one {a : ℝ} (ha : 0 ≤ a) (b r H : ℝ) : losProb a b r H ≤ 1 := by
  rw [losProb_def, div_le_iff₀]
  · linarith [mul_nonneg ha
      (Real.exp_nonneg (-b * ((180 / Real.pi) * elevationAngle r H - a)))]
  · linarith [mul_nonneg ha
      (Real.exp_nonneg (-b * ((180 / Real.pi) * elevationAngle r H - a)))]

/-- When $a = 0$, the LoS probability is identically $1$ (no blockage). -/
@[simp, grind =]
theorem losProb_zero_left (b r H : ℝ) : losProb 0 b r H = 1 := by
  simp [losProb_def]

/-- For $a \ge 0$, $b \ge 0$, and $H > 0$, the LoS probability $r \mapsto p_{\mathsf{L}}(r, H)$
is antitone on all of `ℝ` (and in particular on $[0, \infty)$). -/
theorem antitone_losProb {a b H : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : 0 < H) :
    Antitone (fun r ↦ losProb a b r H) := by
  intro r₁ r₂ hle
  dsimp only
  have hθ : elevationAngle r₂ H ≤ elevationAngle r₁ H := antitone_elevationAngle hH hle
  have hpi : 0 ≤ 180 / Real.pi := by positivity
  have hlin : -b * ((180 / Real.pi) * elevationAngle r₁ H - a) ≤
      -b * ((180 / Real.pi) * elevationAngle r₂ H - a) := by
    have hsub : (180 / Real.pi) * elevationAngle r₂ H - a ≤
        (180 / Real.pi) * elevationAngle r₁ H - a := by gcongr
    have hmul : b * ((180 / Real.pi) * elevationAngle r₂ H - a) ≤
        b * ((180 / Real.pi) * elevationAngle r₁ H - a) := mul_le_mul_of_nonneg_left hsub hb
    linarith
  have hexp : Real.exp (-b * ((180 / Real.pi) * elevationAngle r₁ H - a)) ≤
      Real.exp (-b * ((180 / Real.pi) * elevationAngle r₂ H - a)) :=
    Real.exp_le_exp.mpr hlin
  have hden : 1 + a * Real.exp (-b * ((180 / Real.pi) * elevationAngle r₁ H - a)) ≤
      1 + a * Real.exp (-b * ((180 / Real.pi) * elevationAngle r₂ H - a)) := by gcongr
  have hden1_pos :
      0 < 1 + a * Real.exp (-b * ((180 / Real.pi) * elevationAngle r₁ H - a)) := by
    have := mul_nonneg ha
      (Real.exp_nonneg (-b * ((180 / Real.pi) * elevationAngle r₁ H - a)))
    linarith
  rw [losProb_def, losProb_def]
  exact one_div_le_one_div_of_le hden1_pos hden

/-- For $a \ge 0$, $b \ge 0$, and $H > 0$, $r \mapsto p_{\mathsf{L}}(r, H)$ is antitone on
$[0, \infty)$. -/
theorem antitoneOn_losProb_Ici {a b H : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : 0 < H) :
    AntitoneOn (fun r ↦ losProb a b r H) (Ici 0) :=
  (antitone_losProb ha hb hH).antitoneOn _

/-- For $a \ge 0$, $b \ge 0$, and $H \ge 0$, the LoS probability $r \mapsto p_{\mathsf{L}}(r, H)$
is antitone on $(0, \infty)$. -/
theorem antitoneOn_losProb_Ioi {a b H : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : 0 ≤ H) :
    AntitoneOn (fun r ↦ losProb a b r H) (Ioi 0) := by
  rcases eq_or_lt_of_le hH with rfl | hH_pos
  · intro r₁ _ r₂ _ _
    simp [losProb_def, elevationAngle_def]
  · exact (antitone_losProb ha hb hH_pos).antitoneOn _

/-- Continuity of `r ↦ losProb a b r H` when $a \ge 0$ and $H > 0$. -/
theorem continuous_losProb {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H : ℝ} (hH : 0 < H) :
    Continuous (fun r ↦ losProb a b r H) := by
  simp only [losProb_def]
  refine continuous_const.div ?_ fun r ↦ ?_
  · exact continuous_const.add (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_const.mul (continuous_elevationAngle hH)).sub
        continuous_const))))
  · linarith [mul_nonneg ha (Real.exp_nonneg (-b * ((180 / Real.pi) * elevationAngle r H - a)))]

/-- Measurability of `r ↦ losProb a b r H` on `ℝ`. -/
@[fun_prop]
theorem measurable_losProb (a b H : ℝ) : Measurable (fun r ↦ losProb a b r H) := by
  simp only [losProb_def]
  have helev : Measurable (fun r : ℝ ↦ elevationAngle r H) := by
    by_cases hH : 0 < H
    · have heq : (fun r ↦ elevationAngle r H) = fun r ↦ Real.pi / 2 - Real.arctan (r / H) :=
        funext fun r ↦ elevationAngle_eq_of_pos hH
      rw [heq]
      exact measurable_const.sub (Real.continuous_arctan.measurable.comp
        (measurable_id.div_const H))
    · have heq : (fun r ↦ elevationAngle r H) = fun r ↦ Real.arctan (H / r) :=
        funext fun r ↦ by simp [elevationAngle_def, hH]
      rw [heq]
      exact Real.continuous_arctan.measurable.comp (measurable_const.div measurable_id)
  have hexp : Measurable
      (fun r : ℝ ↦ 1 + a * Real.exp (-b * ((180 / Real.pi) * elevationAngle r H - a))) :=
    measurable_const.add
      (measurable_const.mul
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul ((measurable_const.mul helev).sub measurable_const))))
  exact measurable_const.div hexp

/-- Non-line-of-sight (NLoS) probability $p_{\mathsf{N}}(r, H) = 1 - p_{\mathsf{L}}(r, H)$. -/
def nlosProb (a b r H : ℝ) : ℝ :=
  1 - losProb a b r H

/-- Defining equation for `nlosProb`. -/
theorem nlosProb_def (a b r H : ℝ) : nlosProb a b r H = 1 - losProb a b r H := (rfl)

@[simp, grind =]
theorem losProb_add_nlosProb (a b r H : ℝ) : losProb a b r H + nlosProb a b r H = 1 :=
  add_sub_cancel _ _

/-- For $a \ge 0$, the NLoS probability lies in $[0, 1)$. -/
theorem nlosProb_nonneg {a : ℝ} (ha : 0 ≤ a) (b r H : ℝ) : 0 ≤ nlosProb a b r H :=
  sub_nonneg.mpr (losProb_le_one ha b r H)

/-- Blockage-limited horizontal cutoff radius $r_{\mathrm{L}} = H / \tan(\pi a / 180)$. -/
def blockageRadius (a H : ℝ) : ℝ :=
  H / Real.tan (Real.pi * a / 180)

/-- Defining equation for `blockageRadius`. -/
theorem blockageRadius_def (a H : ℝ) : blockageRadius a H = H / Real.tan (Real.pi * a / 180) :=
  (rfl)

/-- Step-function limit of the LoS probability inside the LoS cone: when the elevation angle
exceeds $\pi a / 180$, $\lim_{b \to \infty} p_{\mathsf{L}}(r, H) = 1$. -/
theorem tendsto_losProb_atTop_eq_one {a r H : ℝ}
    (hθ : Real.pi * a / 180 < elevationAngle r H) :
    Tendsto (fun b ↦ losProb a b r H) atTop (𝓝 1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiff : 0 < (180 / Real.pi) * elevationAngle r H - a := by
    have h1 : Real.pi * a < 180 * elevationAngle r H := by
      have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 180)).mp hθ
      linarith
    have h2 : a < 180 * elevationAngle r H / Real.pi := by
      rw [lt_div_iff₀' hpi]
      exact h1
    linarith [show (180 / Real.pi) * elevationAngle r H =
      180 * elevationAngle r H / Real.pi by ring]
  have hexp : Tendsto
      (fun b : ℝ ↦ Real.exp (-b * ((180 / Real.pi) * elevationAngle r H - a))) atTop (𝓝 0) := by
    rw [Real.tendsto_exp_comp_nhds_zero]
    have hmul : Tendsto (fun b : ℝ ↦ b * ((180 / Real.pi) * elevationAngle r H - a))
        atTop atTop := Tendsto.atTop_mul_const hdiff tendsto_id
    refine (tendsto_neg_atTop_atBot.comp hmul).congr fun b ↦ ?_
    dsimp
    ring
  have hdenom : Tendsto
      (fun b : ℝ ↦ 1 + a * Real.exp (-b * ((180 / Real.pi) * elevationAngle r H - a)))
      atTop (𝓝 (1 + a * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
  simp only [mul_zero, add_zero] at hdenom
  have hinv := hdenom.inv₀ one_ne_zero
  rw [inv_one] at hinv
  exact hinv.congr fun b ↦ by simp [losProb_def]

/-- Step-function limit of the LoS probability outside the LoS cone: when $a > 0$ and the
elevation angle is strictly below $\pi a / 180$, $\lim_{b \to \infty} p_{\mathsf{L}}(r, H) = 0$.
-/
theorem tendsto_losProb_atTop_eq_zero {a r H : ℝ} (ha : 0 < a)
    (hθ : elevationAngle r H < Real.pi * a / 180) :
    Tendsto (fun b ↦ losProb a b r H) atTop (𝓝 0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiff : 0 < a - (180 / Real.pi) * elevationAngle r H := by
    have h1 : 180 * elevationAngle r H < Real.pi * a := by
      have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 180)).mp hθ
      linarith
    have h2 : 180 * elevationAngle r H / Real.pi < a := by
      rw [div_lt_iff₀' hpi]
      exact h1
    linarith [show (180 / Real.pi) * elevationAngle r H =
      180 * elevationAngle r H / Real.pi by ring]
  have hexp : Tendsto
      (fun b : ℝ ↦ Real.exp (-b * ((180 / Real.pi) * elevationAngle r H - a))) atTop atTop := by
    have hmul : Tendsto (fun b : ℝ ↦ b * (a - (180 / Real.pi) * elevationAngle r H))
        atTop atTop := Tendsto.atTop_mul_const hdiff tendsto_id
    refine (Real.tendsto_exp_atTop.comp hmul).congr fun b ↦ ?_
    dsimp
    congr 1
    ring
  have hdenom : Tendsto
      (fun b : ℝ ↦ 1 + a * Real.exp (-b * ((180 / Real.pi) * elevationAngle r H - a)))
      atTop atTop :=
    Filter.tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop ha hexp)
  have hinv := tendsto_inv_atTop_zero.comp hdenom
  exact hinv.congr fun b ↦ by simp [losProb_def]

/-- For $r \ge 0$, $H > 0$, and $a \in (0, 90)$, the elevation angle exceeds $\pi a / 180$ iff the
horizontal distance is strictly below the blockage-limited radius $r_{\mathrm{L}}$. -/
theorem elevationAngle_gt_iff_lt_blockageRadius {a r H : ℝ} (ha0 : 0 < a) (ha90 : a < 90)
    (hr : 0 ≤ r) (hH : 0 < H) :
    Real.pi * a / 180 < elevationAngle r H ↔ r < blockageRadius a H := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hang_pos : 0 < Real.pi * a / 180 := by positivity
  have hang_lt : Real.pi * a / 180 < Real.pi / 2 := by
    calc Real.pi * a / 180 < Real.pi * 90 / 180 := by gcongr
      _ = Real.pi / 2 := by ring
  have htan_pos : 0 < Real.tan (Real.pi * a / 180) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hang_pos hang_lt
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [elevationAngle_zero hH, blockageRadius_def]
    exact ⟨fun _ ↦ div_pos hH htan_pos, fun _ ↦ hang_lt⟩
  · have harc : Real.pi * a / 180 = Real.arctan (Real.tan (Real.pi * a / 180)) :=
      (Real.arctan_tan (by linarith) hang_lt).symm
    rw [elevationAngle_eq_arctan_div hr_pos hH, blockageRadius_def]
    conv_lhs => rw [harc]
    rw [Real.arctan_lt_arctan_iff, lt_div_iff₀ hr_pos, lt_div_iff₀ htan_pos, mul_comm]

/-- For $r > 0$, $H > 0$, and $a \in (0, 90)$, $\arctan(H / r) > \pi a / 180$ iff
$r < r_{\mathrm{L}}$. -/
theorem arctan_div_gt_iff_lt_blockageRadius {a r H : ℝ} (ha0 : 0 < a) (ha90 : a < 90)
    (hr : 0 < r) (hH : 0 < H) :
    Real.pi * a / 180 < Real.arctan (H / r) ↔ r < blockageRadius a H := by
  simpa only [elevationAngle_eq_arctan_div hr hH] using
    elevationAngle_gt_iff_lt_blockageRadius ha0 ha90 hr.le hH

/-- At the blockage cutoff radius $r = r_{\mathrm{L}}$ ($a \in (0, 90)$, $H > 0$), the elevation
angle equals $\pi a / 180$ and the LoS probability equals $1 / (1 + a)$ independently of $b$. -/
theorem losProb_blockageRadius {a : ℝ} (ha0 : 0 < a) (ha90 : a < 90) (b : ℝ) {H : ℝ} (hH : 0 < H) :
    losProb a b (blockageRadius a H) H = 1 / (1 + a) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hang_pos : 0 < Real.pi * a / 180 := by positivity
  have hang_lt : Real.pi * a / 180 < Real.pi / 2 := by
    calc Real.pi * a / 180 < Real.pi * 90 / 180 := by gcongr
      _ = Real.pi / 2 := by ring
  have htan_pos : 0 < Real.tan (Real.pi * a / 180) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hang_pos hang_lt
  have hrL_pos : 0 < blockageRadius a H := div_pos hH htan_pos
  have helev : elevationAngle (blockageRadius a H) H = Real.pi * a / 180 := by
    rw [elevationAngle_eq_arctan_div hrL_pos hH, blockageRadius_def, div_div_cancel₀ hH.ne',
      Real.arctan_tan (by linarith) hang_lt]
  have hdeg : (180 / Real.pi) * (Real.pi * a / 180) - a = 0 := by
    field_simp [hpi.ne']; ring
  rw [losProb_def, helev, hdeg, mul_zero, Real.exp_zero, mul_one]

/-! ### Directional antenna gain, sensing SNR, detection probability, and sensing radius -/

/-- Main-lobe sectored antenna gain $G_{\mathrm{s}}(\gamma) = \frac{2\pi}{3\gamma}$. -/
def mainLobeGain (γ : ℝ) : ℝ :=
  2 * Real.pi / (3 * γ)

/-- Defining equation for `mainLobeGain`. -/
theorem mainLobeGain_def (γ : ℝ) : mainLobeGain γ = 2 * Real.pi / (3 * γ) := (rfl)

/-- For $\gamma > 0$, the main-lobe antenna gain $G_{\mathrm{s}}(\gamma)$ is strictly positive. -/
theorem mainLobeGain_pos {γ : ℝ} (hγ : 0 < γ) : 0 < mainLobeGain γ := by
  rw [mainLobeGain_def]
  positivity

/-- Effective directional sensing gain $G_{\mathrm{eff}}(\Theta_{\mathrm{o}}, \theta)$ for a
boresight $\Theta_{\mathrm{o}}$ and vehicle azimuth $\theta$. -/
def effectiveSensingGain (γ Θo θ : ℝ) : ℝ :=
  if |θ - Θo| ≤ γ / 2 then mainLobeGain γ else 0

/-- Defining equation for `effectiveSensingGain`. -/
theorem effectiveSensingGain_def (γ Θo θ : ℝ) :
    effectiveSensingGain γ Θo θ = if |θ - Θo| ≤ γ / 2 then mainLobeGain γ else 0 := (rfl)

@[simp]
theorem effectiveSensingGain_of_le (γ : ℝ) {Θo θ : ℝ} (h : |θ - Θo| ≤ γ / 2) :
    effectiveSensingGain γ Θo θ = mainLobeGain γ := by
  simp [effectiveSensingGain_def, h]

@[simp]
theorem effectiveSensingGain_of_gt (γ : ℝ) {Θo θ : ℝ} (h : γ / 2 < |θ - Θo|) :
    effectiveSensingGain γ Θo θ = 0 := by
  simp [effectiveSensingGain_def, not_le.mpr h]

/-- Monostatic radar echo sensing signal-to-noise ratio:
$$\mathrm{SNR}_{\mathrm{s}}(d, \theta) =
  \frac{P_{\mathrm{t}} G_{\mathrm{eff}}^2(\Theta_{\mathrm{o}})\, \lambda_c^2\, \sigma}
       {(4\pi)^3 d^{2\alpha} N_0} \exp(-2\kappa_f d).$$ -/
def sensingSNR (Pt γ Θo lamC α κf N0 d θ σ : ℝ) : ℝ :=
  (Pt * effectiveSensingGain γ Θo θ ^ 2 * lamC ^ 2 * σ) /
    ((4 * Real.pi) ^ 3 * d ^ (2 * α) * N0) * Real.exp (-2 * κf * d)

/-- Defining equation for `sensingSNR`. -/
theorem sensingSNR_def (Pt γ Θo lamC α κf N0 d θ σ : ℝ) :
    sensingSNR Pt γ Θo lamC α κf N0 d θ σ =
      (Pt * effectiveSensingGain γ Θo θ ^ 2 * lamC ^ 2 * σ) /
        ((4 * Real.pi) ^ 3 * d ^ (2 * α) * N0) * Real.exp (-2 * κf * d) := (rfl)

/-- Required RCS threshold $\sigma_{\min}(d)$ for $\mathrm{SNR}_{\mathrm{s}} \ge \tau_{\mathrm{s}}$
inside the main lobe ($G_{\mathrm{eff}} = G_{\mathrm{s}}(\gamma)$). -/
def rcsThreshold (Pt γ lamC α κf N0 τs d : ℝ) : ℝ :=
  (τs * (4 * Real.pi) ^ 3 * d ^ (2 * α) * N0 * Real.exp (2 * κf * d)) /
    (Pt * mainLobeGain γ ^ 2 * lamC ^ 2)

/-- Defining equation for `rcsThreshold`. -/
theorem rcsThreshold_def (Pt γ lamC α κf N0 τs d : ℝ) :
    rcsThreshold Pt γ lamC α κf N0 τs d =
      (τs * (4 * Real.pi) ^ 3 * d ^ (2 * α) * N0 * Real.exp (2 * κf * d)) /
        (Pt * mainLobeGain γ ^ 2 * lamC ^ 2) := (rfl)

/-- The SNR-only conditional detection probability factor
$\exp(-\sigma_{\min}(d(r, H)) / \bar{\sigma})$. -/
def snrCondDetectionProb (H Pt γ lamC σBar α κf N0 τs r : ℝ) : ℝ :=
  Real.exp (-rcsThreshold Pt γ lamC α κf N0 τs (slantDist r H) / σBar)

/-- Defining equation for `snrCondDetectionProb`. -/
theorem snrCondDetectionProb_def (H Pt γ lamC σBar α κf N0 τs r : ℝ) :
    snrCondDetectionProb H Pt γ lamC σBar α κf N0 τs r =
      Real.exp (-rcsThreshold Pt γ lamC α κf N0 τs (slantDist r H) / σBar) := (rfl)

/-- The SNR-only conditional detection probability is always nonnegative. -/
theorem snrCondDetectionProb_nonneg (H Pt γ lamC σBar α κf N0 τs r : ℝ) :
    0 ≤ snrCondDetectionProb H Pt γ lamC σBar α κf N0 τs r :=
  (Real.exp_pos _).le

/-- Monotonicity of `snrCondDetectionProb` on $[0, \infty)$ under physical parameters. -/
theorem antitoneOn_snrCondDetectionProb_Ici {H Pt γ lamC σBar α κf N0 τs : ℝ}
    (hPt : 0 < Pt) (hγ : 0 < γ) (hlamC : lamC ≠ 0) (hσ : 0 < σBar)
    (hα : 0 ≤ α) (hκf : 0 ≤ κf) (hN0 : 0 ≤ N0) (hτs : 0 ≤ τs) :
    AntitoneOn (snrCondDetectionProb H Pt γ lamC σBar α κf N0 τs) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have hd_le : slantDist r₁ H ≤ slantDist r₂ H :=
    (strictMonoOn_slantDist H).monotoneOn hr₁ hr₂ hle
  have hd_nonneg : 0 ≤ slantDist r₁ H := slantDist_nonneg r₁ H
  have hrpow : slantDist r₁ H ^ (2 * α) ≤ slantDist r₂ H ^ (2 * α) :=
    Real.rpow_le_rpow hd_nonneg hd_le (by positivity)
  have hexp : Real.exp (2 * κf * slantDist r₁ H) ≤ Real.exp (2 * κf * slantDist r₂ H) :=
    Real.exp_le_exp.mpr (by gcongr)
  have hGs : 0 < mainLobeGain γ := mainLobeGain_pos hγ
  have hlam2 : 0 < lamC ^ 2 := sq_pos_of_ne_zero hlamC
  have hthresh : rcsThreshold Pt γ lamC α κf N0 τs (slantDist r₁ H) ≤
      rcsThreshold Pt γ lamC α κf N0 τs (slantDist r₂ H) := by
    rw [rcsThreshold_def, rcsThreshold_def]
    have hpi : 0 ≤ (4 * Real.pi) ^ 3 := by positivity
    have hd2_nonneg : 0 ≤ slantDist r₂ H := slantDist_nonneg r₂ H
    gcongr
  rw [snrCondDetectionProb_def, snrCondDetectionProb_def, Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (neg_le_neg hthresh) hσ.le

/-- Conditional detection probability $\mathrm{P_d^{cond}}(r)$ given main-lobe alignment. -/
def condDetectionProb (a b H Pt γ lamC σBar α κf N0 τs r : ℝ) : ℝ :=
  losProb a b r H * snrCondDetectionProb H Pt γ lamC σBar α κf N0 τs r

/-- Defining equation for `condDetectionProb`. -/
theorem condDetectionProb_def (a b H Pt γ lamC σBar α κf N0 τs r : ℝ) :
    condDetectionProb a b H Pt γ lamC σBar α κf N0 τs r =
      losProb a b r H * snrCondDetectionProb H Pt γ lamC σBar α κf N0 τs r := (rfl)

/-- Continuity of `r ↦ condDetectionProb a b H ... r` when $a \ge 0$ and $H > 0$. -/
theorem continuous_condDetectionProb {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {H : ℝ} (hH : 0 < H)
    (Pt γ lamC σBar α κf N0 τs : ℝ) :
    Continuous (fun r ↦ condDetectionProb a b H Pt γ lamC σBar α κf N0 τs r) := by
  simp only [condDetectionProb_def, snrCondDetectionProb_def, rcsThreshold_def]
  refine (continuous_losProb ha b hH).mul (Real.continuous_exp.comp ?_)
  have hc : Continuous fun r ↦ slantDist r H := continuous_slantDist H
  have hc_pos : ∀ r, slantDist r H ≠ 0 := fun r ↦ (slantDist_pos_of_pos_right r hH).ne'
  refine (Continuous.neg ?_).div_const σBar
  refine ((((continuous_const.mul (hc.rpow_const fun r ↦ Or.inl (hc_pos r))).mul
    continuous_const).mul (Real.continuous_exp.comp (continuous_const.mul hc)))).div_const _

/-- For nonnegative physical parameters with $H > 0$, `condDetectionProb` decreases monotonically
on $[0, \infty)$. -/
theorem antitoneOn_condDetectionProb_Ici {a b H Pt γ lamC σBar α κf N0 τs : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : 0 < H) (hPt : 0 < Pt) (hγ : 0 < γ)
    (hlamC : lamC ≠ 0) (hσ : 0 < σBar) (hα : 0 ≤ α) (hκf : 0 ≤ κf)
    (hN0 : 0 ≤ N0) (hτs : 0 ≤ τs) :
    AntitoneOn (condDetectionProb a b H Pt γ lamC σBar α κf N0 τs) (Ici 0) := by
  have h1 := antitoneOn_losProb_Ici ha hb hH (b := b)
  have h2 := antitoneOn_snrCondDetectionProb_Ici hPt hγ hlamC hσ hα hκf hN0 hτs (H := H)
  intro r₁ hr₁ r₂ hr₂ hle
  simp only [condDetectionProb_def]
  exact mul_le_mul (h1 hr₁ hr₂ hle) (h2 hr₁ hr₂ hle)
    (snrCondDetectionProb_nonneg _ _ _ _ _ _ _ _ _ _) (losProb_pos ha b r₁ H).le

/-- For nonnegative physical parameters, `condDetectionProb` decreases monotonically on
$(0, \infty)$. -/
theorem antitoneOn_condDetectionProb_Ioi {a b H Pt γ lamC σBar α κf N0 τs : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : 0 ≤ H) (hPt : 0 < Pt) (hγ : 0 < γ)
    (hlamC : lamC ≠ 0) (hσ : 0 < σBar) (hα : 0 ≤ α) (hκf : 0 ≤ κf)
    (hN0 : 0 ≤ N0) (hτs : 0 ≤ τs) :
    AntitoneOn (condDetectionProb a b H Pt γ lamC σBar α κf N0 τs) (Ioi 0) := by
  have h1 := antitoneOn_losProb_Ioi ha hb hH (b := b)
  have h2 := (antitoneOn_snrCondDetectionProb_Ici hPt hγ hlamC hσ hα hκf hN0 hτs
    (H := H)).mono Ioi_subset_Ici_self
  intro r₁ hr₁ r₂ hr₂ hle
  simp only [condDetectionProb_def]
  exact mul_le_mul (h1 hr₁ hr₂ hle) (h2 hr₁ hr₂ hle)
    (snrCondDetectionProb_nonneg _ _ _ _ _ _ _ _ _ _) (losProb_pos ha b r₁ H).le

/-- Unconditional detection probability $\mathrm{P_d}(r) = \frac{\gamma}{2\pi}
\mathrm{P_d^{cond}}(r)$ of a vehicle at horizontal distance $r$. -/
def detectionProb (a b H Pt γ lamC σBar α κf N0 τs r : ℝ) : ℝ :=
  (γ / (2 * Real.pi)) * condDetectionProb a b H Pt γ lamC σBar α κf N0 τs r

/-- Defining equation for `detectionProb`. -/
theorem detectionProb_def (a b H Pt γ lamC σBar α κf N0 τs r : ℝ) :
    detectionProb a b H Pt γ lamC σBar α κf N0 τs r =
      (γ / (2 * Real.pi)) * condDetectionProb a b H Pt γ lamC σBar α κf N0 τs r := (rfl)

/-- Step-blockage conditional detection probability obtained by replacing $p_{\mathsf{L}}(r, H)$
with its $b \to \infty$ step-function limit $\mathbbm{1}(r \le r_{\mathrm{L}})$. -/
def stepCondDetectionProb (a H Pt γ lamC σBar α κf N0 τs r : ℝ) : ℝ :=
  if r ≤ blockageRadius a H then snrCondDetectionProb H Pt γ lamC σBar α κf N0 τs r else 0

/-- Defining equation for `stepCondDetectionProb`. -/
theorem stepCondDetectionProb_def (a H Pt γ lamC σBar α κf N0 τs r : ℝ) :
    stepCondDetectionProb a H Pt γ lamC σBar α κf N0 τs r =
      if r ≤ blockageRadius a H then snrCondDetectionProb H Pt γ lamC σBar α κf N0 τs r else 0 :=
  (rfl)

/-- Monotonicity of `stepCondDetectionProb` on $[0, \infty)$ under physical parameters. -/
theorem antitoneOn_stepCondDetectionProb_Ici {a H Pt γ lamC σBar α κf N0 τs : ℝ}
    (hPt : 0 < Pt) (hγ : 0 < γ) (hlamC : lamC ≠ 0) (hσ : 0 < σBar)
    (hα : 0 ≤ α) (hκf : 0 ≤ κf) (hN0 : 0 ≤ N0) (hτs : 0 ≤ τs) :
    AntitoneOn (stepCondDetectionProb a H Pt γ lamC σBar α κf N0 τs) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  simp only [stepCondDetectionProb_def]
  by_cases h2 : r₂ ≤ blockageRadius a H
  · have h1 : r₁ ≤ blockageRadius a H := hle.trans h2
    simp only [h1, h2, ↓reduceIte]
    exact antitoneOn_snrCondDetectionProb_Ici hPt hγ hlamC hσ hα hκf hN0 hτs hr₁ hr₂ hle
  · simp only [h2, ↓reduceIte]
    split_ifs
    · exact snrCondDetectionProb_nonneg _ _ _ _ _ _ _ _ _ _
    · exact le_rfl

/-- Maximum reliable sensing distance supremum functional
$\sup\{r \ge 0 : \mathrm{P_d^{cond}}(r) \ge \delta\}$. -/
def reliableSensingDistSup (Pcond : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ δ ≤ Pcond r}

/-- Defining equation for `reliableSensingDistSup`. -/
theorem reliableSensingDistSup_def (Pcond : ℝ → ℝ) (δ : ℝ) :
    reliableSensingDistSup Pcond δ = sSup {r : ℝ | 0 ≤ r ∧ δ ≤ Pcond r} := (rfl)

/-- Power-limited (SNR-limited) horizontal sensing radius $r_{\mathrm{s}}^{\mathrm{snr}} =
\sqrt{d_{\mathrm{s}}^2 - H^2}$. -/
def snrSensingRadius (ds H : ℝ) : ℝ :=
  √(ds ^ 2 - H ^ 2)

/-- Defining equation for `snrSensingRadius`. -/
theorem snrSensingRadius_def (ds H : ℝ) : snrSensingRadius ds H = √(ds ^ 2 - H ^ 2) := (rfl)

/-- Jointly constrained maximum reliable horizontal sensing radius
$r_{\mathrm{s}} = \min(r_{\mathrm{s}}^{\mathrm{snr}}, r_{\mathrm{L}})$. -/
def maxReliableSensingRadius (rsSnr rL : ℝ) : ℝ :=
  min rsSnr rL

/-- Defining equation for `maxReliableSensingRadius`. -/
theorem maxReliableSensingRadius_def (rsSnr rL : ℝ) :
    maxReliableSensingRadius rsSnr rL = min rsSnr rL := (rfl)

end Papers.arxiv_2606_28940
