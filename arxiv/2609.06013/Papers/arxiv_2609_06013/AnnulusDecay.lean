module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raúl Fierro, Gastón Vergara-Hermosilla,
   "Remarks on a Liouville-type theorem by Chae and Wolf for stationary Navier-Stokes
   equations", arXiv:2609.06013v1, https://arxiv.org/abs/2609.06013. Original paper copyright
   (c) 2026 Raúl Fierro, Gaston Vergara-Hermosilla, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.HomogeneousNavierStokes
public import Papers.arxiv_2609_06013.Defs
public import Papers.arxiv_2609_06013.Weights
public import Papers.arxiv_2609_06013.PhiQ

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Decay Estimates for the Local Energy Remainder Terms $I_1$ and $I_2$

This module formalizes Sections 3.1 and 3.2 of Fierro and Vergara-Hermosilla (`arXiv:2609.06013v1`),
controlling the radial remainder quantities in the local gradient estimate `\eqref{estimate.base}`:
$$
I_1(v, R) := R^{-1} \int_{A_R} \|v(x)\|^3\,dx, \qquad
I_2(v, R) := R^{-1/6} + R^{-7/6} \int_{B_{2R}} \|v(x)\|^3\,dx
$$
for $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ satisfying
$\int_{\mathbb{R}^3} \|v\|^{9/2} \omega(\|v\|)\,dx < +\infty$ with an admissible weight $\omega$.

All declarations in this module rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_06013.termI1`, `Papers.arxiv_2609_06013.termI2`: shell and ball cubic
  remainder functionals $I_1(v, R)$ and $I_2(v, R)$.
* `Papers.arxiv_2609_06013.integrable_norm_rpow_of_memDotH1Vec3_weighted_l92`,
  `Papers.arxiv_2609_06013.memLp_of_memDotH1Vec3_weighted_l92`: global $L^p(\mathbb{R}^3)$
  integrability for $p \in (9/2, 6]$.
* `Papers.arxiv_2609_06013.ball_integral_norm_cube_le_rpow`,
  `Papers.arxiv_2609_06013.rpow_neg_seven_sixths_mul_ball_cube_le`,
  `Papers.arxiv_2609_06013.tendsto_termI2_atTop_zero`: Jensen ball $L^3$ control, radial power
  estimate `(2)`, and convergence $I_2(v, R) \to 0$ as $R \to +\infty$.
* `Papers.arxiv_2609_06013.phiQ_three_halves_annulusAvgConst_termI1_le`: Orlicz–Jensen shell
  inequality via $\varphi_{3/2}$.
* `Papers.arxiv_2609_06013.exists_annulusAR_integral_norm_le_div_log`,
  `Papers.arxiv_2609_06013.exists_annulusAR_weighted_l92_le_div_log`: Chae–Wolf logarithmic
  annulus lemma and Corollary `cor.log`.
* `Papers.arxiv_2609_06013.annulusHighSet`, `Papers.arxiv_2609_06013.annulusLowSet`,
  `Papers.arxiv_2609_06013.exists_gt_termI1_le_phiQInv`,
  `Papers.arxiv_2609_06013.forall_pos_exists_gt_termI1_lt`,
  `Papers.arxiv_2609_06013.exists_seq_tendsto_atTop_termI1_zero`: shell decomposition
  $A_R = A_1 \cup A_2$, inverse $\varphi_{3/2}^{-1}$ bound, and subsequential decay of $I_1$.

## Source correspondence

* `v1.tex` (`arXiv:2609.06013v1`):
  * Section 3, `\eqref{estimate.base}` (lines 546–554): `termI1`, `termI2`,
    `exists_seq_tendsto_atTop_termI1_and_termI2_zero`.
  * Section 3.1, `Control of I_2` (lines 555–645):
    `integrable_norm_rpow_of_memDotH1Vec3_weighted_l92`, `memLp_of_memDotH1Vec3_weighted_l92`,
    `ball_setAverage_norm_cube_le_rpow`, `ball_integral_norm_cube_le_rpow`,
    `rpow_neg_seven_sixths_mul_ball_cube_le`, `tendsto_rpow_neg_seven_sixths_ball_cube_zero`,
    `tendsto_termI2_atTop_zero`.
  * Section 3.2, `Control of I_1` (lines 647–757): `annulusAvgConst_mul_termI1_eq_setAverage`,
    `phiQ_three_halves_annulusAvgConst_termI1_le`, `exists_gt_annulusAR_integral_norm_le_div_log`,
    `exists_annulusAR_integral_norm_le_div_log`, `exists_gt_annulusAR_weighted_l92_le_div_log`,
    `exists_annulusAR_weighted_l92_le_div_log`, `annulusHighSet`, `annulusLowSet`,
    `setIntegral_annulusLowSet_weighted_le`, `setIntegral_annulusHighSet_weighted_le`,
    `exists_gt_phiQ_annulusAvgConst_termI1_le`, `exists_gt_termI1_le_phiQInv`,
    `forall_pos_exists_gt_termI1_lt`, `exists_seq_tendsto_atTop_termI1_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06013

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### Remainder Terms $I_1(v, R)$ and $I_2(v, R)$ -/

/-- The dyadic-shell cubic remainder $I_1(v, R) := R^{-1} \int_{A_R} \|v(x)\|^3\,dx$. -/
def termI1 (v : Vec3 → Vec3) (R : ℝ) : ℝ :=
  R⁻¹ * ∫ x in annulusAR R, ‖v x‖ ^ 3

/-- Function-level formula for `termI1`. -/
theorem termI1_def (v : Vec3 → Vec3) :
    termI1 v = fun R ↦ R⁻¹ * ∫ x in annulusAR R, ‖v x‖ ^ 3 := by
  rw [funext_iff]; intro R; simp [termI1]

/-- Pointwise evaluation formula for `termI1`. -/
@[simp]
theorem termI1_apply (v : Vec3 → Vec3) (R : ℝ) :
    termI1 v R = R⁻¹ * ∫ x in annulusAR R, ‖v x‖ ^ 3 := by
  simp [termI1]

/-- Nonnegativity of $I_1(v, R)$ for $R \ge 0$. -/
theorem termI1_nonneg (v : Vec3 → Vec3) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ termI1 v R :=
  mul_nonneg (inv_nonneg.mpr hR) (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3)

/-- The ball cubic remainder $I_2(v, R) := R^{-1/6} + R^{-7/6} \int_{B_{2R}} \|v(x)\|^3\,dx$. -/
def termI2 (v : Vec3 → Vec3) (R : ℝ) : ℝ :=
  R ^ (-(1 / 6 : ℝ)) + R ^ (-(7 / 6 : ℝ)) * ∫ x in Metric.ball (0 : Vec3) (2 * R), ‖v x‖ ^ 3

/-- Function-level formula for `termI2`. -/
theorem termI2_def (v : Vec3 → Vec3) :
    termI2 v = fun R ↦ R ^ (-(1 / 6 : ℝ)) +
      R ^ (-(7 / 6 : ℝ)) * ∫ x in Metric.ball (0 : Vec3) (2 * R), ‖v x‖ ^ 3 := by
  rw [funext_iff]; intro R; simp [termI2]

/-- Pointwise evaluation formula for `termI2`. -/
@[simp]
theorem termI2_apply (v : Vec3 → Vec3) (R : ℝ) :
    termI2 v R = R ^ (-(1 / 6 : ℝ)) +
      R ^ (-(7 / 6 : ℝ)) * ∫ x in Metric.ball (0 : Vec3) (2 * R), ‖v x‖ ^ 3 := by
  simp [termI2]

/-- Nonnegativity of $I_2(v, R)$ for $R \ge 0$. -/
theorem termI2_nonneg (v : Vec3 → Vec3) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ termI2 v R :=
  add_nonneg (Real.rpow_nonneg hR _)
    (mul_nonneg (Real.rpow_nonneg hR _) (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3))

/-! ### Section 3.1: Control of $I_2$ -/

private lemma rpow_mul_weight_nonneg_of_nonneg {ω : ℝ → ℝ} (hω : IsAdmissibleWeight ω)
    {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) : 0 ≤ t ^ p * ω t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow hp.ne']
  · exact mul_nonneg (Real.rpow_nonneg ht_pos.le p) (hω.nonneg ht_pos)

/-- Global $L^p(\mathbb{R}^3)$ norm-power integrability: if $v \in \dot{H}^1(\mathbb{R}^3;
\mathbb{R}^3)$ satisfies $\int_{\mathbb{R}^3} \|v\|^{9/2} \omega(\|v\|)\,dx < +\infty$ for an
admissible weight $\omega$, then $\|v\|^p$ is integrable on $\mathbb{R}^3$ for $p \in (9/2, 6]$. -/
theorem integrable_norm_rpow_of_memDotH1Vec3_weighted_l92 {v : Vec3 → Vec3} {ω : ℝ → ℝ}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) (hω : IsAdmissibleWeight ω)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) volume)
    {p : ℝ} (hp : p ∈ Set.Ioc (9 / 2) 6) : Integrable (fun x ↦ ‖v x‖ ^ p) volume := by
  have hp_pos : 0 < p := by linarith [hp.1]
  obtain ⟨Cp, hCp, hbd⟩ := hω.exists_rpow_inv_le_on_Ioc (sub_pos.mpr hp.1)
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖v x‖ ^ p) volume :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_aestronglyMeasurable
      hv.memLp_six.aestronglyMeasurable.norm
  refine ((hw.const_mul Cp).add hv.integrable_norm_pow_six).mono' hmeas
    (Eventually.of_forall fun x ↦ ?_)
  have ht_nn : 0 ≤ ‖v x‖ := norm_nonneg (v x)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_nn p)]
  dsimp only [Pi.add_apply]
  have hw_nn : 0 ≤ Cp * (‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) :=
    mul_nonneg hCp.le (rpow_mul_weight_nonneg_of_nonneg hω (by norm_num) ht_nn)
  have h6_nn : 0 ≤ ‖v x‖ ^ 6 := pow_nonneg ht_nn 6
  rcases le_or_gt ‖v x‖ 1 with hle1 | hgt1
  · rcases eq_or_lt_of_le ht_nn with h0 | ht_pos
    · rw [← h0, Real.zero_rpow hp_pos.ne']; linarith
    · have hω_pos : 0 < ω ‖v x‖ := hω.pos ht_pos
      have h1 := mul_le_mul_of_nonneg_right (hbd ht_pos hle1)
        (mul_nonneg (Real.rpow_nonneg ht_pos.le (9 / 2 : ℝ)) hω_pos.le)
      have hlhs : ‖v x‖ ^ (p - 9 / 2) * (ω ‖v x‖)⁻¹ * (‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) =
          ‖v x‖ ^ p := by
        calc ‖v x‖ ^ (p - 9 / 2) * (ω ‖v x‖)⁻¹ * (‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖)
            = (‖v x‖ ^ (p - 9 / 2) * ‖v x‖ ^ (9 / 2 : ℝ)) * ((ω ‖v x‖)⁻¹ * ω ‖v x‖) := by ring
          _ = ‖v x‖ ^ (p - 9 / 2 + 9 / 2) * 1 := by
              rw [← Real.rpow_add ht_pos, inv_mul_cancel₀ hω_pos.ne']
          _ = ‖v x‖ ^ p := by ring_nf
      rw [hlhs] at h1; linarith
  · have hlarge : ‖v x‖ ^ p ≤ ‖v x‖ ^ 6 := by
      rw [← Real.rpow_natCast ‖v x‖ 6]
      exact Real.rpow_le_rpow_of_exponent_le hgt1.le hp.2
    linarith

/-- Global $L^p(\mathbb{R}^3)$ membership for $p \in (9/2, 6]$ under $v \in \dot{H}^1(\mathbb{R}^3;
\mathbb{R}^3)$ and weighted $L^{9/2}$ integrability. -/
theorem memLp_of_memDotH1Vec3_weighted_l92 {v : Vec3 → Vec3} {ω : ℝ → ℝ}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) (hω : IsAdmissibleWeight ω)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) volume)
    {p : ℝ} (hp : p ∈ Set.Ioc (9 / 2) 6) : MemLp v (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := by linarith [hp.1]
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hqtop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← memLp_norm_rpow_iff hv.memLp_six.aestronglyMeasurable hq0 hqtop,
    ENNReal.div_self hq0 hqtop, ENNReal.toReal_ofReal hp_pos.le, memLp_one_iff_integrable]
  exact integrable_norm_rpow_of_memDotH1Vec3_weighted_l92 hv hω hw hp

private lemma integrableOn_ball_norm_cube_of_integrable_rpow {v : Vec3 → Vec3} {q : ℝ}
    (hq3 : 3 < q) (hvq : Integrable (fun x ↦ ‖v x‖ ^ q) volume) (r : ℝ) :
    IntegrableOn (fun x ↦ ‖v x‖ ^ 3) (Metric.ball (0 : Vec3) r) volume := by
  have hq_pos : 0 < q := by linarith
  have hcont : Continuous (fun s : ℝ ↦ max s 0 ^ (3 / q)) :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (div_pos (by norm_num) hq_pos).le
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖v x‖ ^ 3) volume := by
    have heq : (fun x ↦ ‖v x‖ ^ 3) = fun x ↦ max (‖v x‖ ^ q) 0 ^ (3 / q) := by
      ext x
      have hnn : 0 ≤ ‖v x‖ := norm_nonneg (v x)
      rw [max_eq_left (Real.rpow_nonneg hnn q), ← Real.rpow_mul hnn,
        mul_div_cancel₀ 3 hq_pos.ne']
      exact (Real.rpow_natCast ‖v x‖ 3).symm
    exact heq ▸ hcont.comp_aestronglyMeasurable hvq.aestronglyMeasurable
  refine ((integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).add hvq.integrableOn).mono'
    hmeas.restrict (Eventually.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ ‖v x‖ := norm_nonneg (v x)
  have hq_nn : 0 ≤ ‖v x‖ ^ q := Real.rpow_nonneg hnn q
  rw [Real.norm_of_nonneg (pow_nonneg hnn 3)]
  dsimp only [Pi.add_apply]
  rcases le_or_gt ‖v x‖ 1 with hle1 | hgt1
  · linarith [pow_le_one₀ (n := 3) hnn hle1]
  · have h3_le : ‖v x‖ ^ 3 ≤ ‖v x‖ ^ q := by
      rw [← Real.rpow_natCast ‖v x‖ 3]
      exact Real.rpow_le_rpow_of_exponent_le hgt1.le (by norm_num; linarith)
    linarith

/-- Jensen's inequality on $B_{2R}$ for $q > 3$:
$\fint_{B_{2R}} \|v\|^3\,dx \le \left(\fint_{B_{2R}} \|v\|^q\,dx\right)^{3/q}$. -/
theorem ball_setAverage_norm_cube_le_rpow {v : Vec3 → Vec3} {q : ℝ} (hq3 : 3 < q)
    (hvq : Integrable (fun x ↦ ‖v x‖ ^ q) volume) {R : ℝ} (hR : 0 < R) :
    (⨍ x in Metric.ball (0 : Vec3) (2 * R), ‖v x‖ ^ 3) ≤
      (⨍ x in Metric.ball (0 : Vec3) (2 * R), ‖v x‖ ^ q) ^ (3 / q) := by
  let B : Set Vec3 := Metric.ball (0 : Vec3) (2 * R)
  have hq_pos : 0 < q := by linarith
  have hB_pos : 0 < volume.real B := by
    rw [volume_real_ball_vec3 (by positivity : 0 ≤ 2 * R)]
    have := Real.pi_pos; positivity
  have hB0 : volume B ≠ 0 := (measureReal_ne_zero_iff measure_ball_lt_top.ne).mp hB_pos.ne'
  have hpt_eq : ∀ x : Vec3, (‖v x‖ ^ 3) ^ (q / 3) = ‖v x‖ ^ q := fun x ↦ by
    rw [← Real.rpow_natCast ‖v x‖ 3, ← Real.rpow_mul (norm_nonneg (v x))]
    congr 1; push_cast; field_simp
  have hcomp_eq : ((fun u : ℝ ↦ u ^ (q / 3)) ∘ fun x : Vec3 ↦ ‖v x‖ ^ 3) =
      fun x : Vec3 ↦ ‖v x‖ ^ q := funext hpt_eq
  have hjensen : (⨍ x in B, ‖v x‖ ^ 3) ^ (q / 3) ≤ ⨍ x in B, ‖v x‖ ^ q := by
    have h := (convexOn_rpow (by linarith : 1 ≤ q / 3)).map_set_average_le
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)) isClosed_Ici hB0
      measure_ball_lt_top.ne (Eventually.of_forall fun x ↦ pow_nonneg (norm_nonneg (v x)) 3)
      (integrableOn_ball_norm_cube_of_integrable_rpow hq3 hvq (2 * R))
      (hcomp_eq ▸ hvq.integrableOn)
    simpa only [hpt_eq] using h
  have havg3_nn : 0 ≤ ⨍ x in B, ‖v x‖ ^ 3 := by
    rw [MeasureTheory.setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hB_pos.le)
      (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3)
  have hmul_eq : q / 3 * (3 / q) = 1 := by field_simp [hq_pos.ne']
  calc (⨍ x in B, ‖v x‖ ^ 3)
      = ((⨍ x in B, ‖v x‖ ^ 3) ^ (q / 3)) ^ (3 / q) := by
        rw [← Real.rpow_mul havg3_nn, hmul_eq, Real.rpow_one]
    _ ≤ (⨍ x in B, ‖v x‖ ^ q) ^ (3 / q) :=
        Real.rpow_le_rpow (Real.rpow_nonneg havg3_nn _) hjensen (by positivity)

/-- Ball $L^3$ control by $L^q$ for $q > 3$:
$\int_{B_{2R}} \|v\|^3\,dx \le \mathrm{vol}(B_{2R})^{1 - 3/q}
\left(\int_{B_{2R}} \|v\|^q\,dx\right)^{3/q}$. -/
theorem ball_integral_norm_cube_le_rpow {v : Vec3 → Vec3} {q : ℝ} (hq3 : 3 < q)
    (hvq : Integrable (fun x ↦ ‖v x‖ ^ q) volume) {R : ℝ} (hR : 0 < R) :
    ∫ x in Metric.ball (0 : Vec3) (2 * R), ‖v x‖ ^ 3 ≤
      (volume.real (Metric.ball (0 : Vec3) (2 * R))) ^ (1 - 3 / q) *
        (∫ x in Metric.ball (0 : Vec3) (2 * R), ‖v x‖ ^ q) ^ (3 / q) := by
  let B : Set Vec3 := Metric.ball (0 : Vec3) (2 * R)
  have hB_pos : 0 < volume.real B := by
    rw [volume_real_ball_vec3 (by positivity : 0 ≤ 2 * R)]
    have := Real.pi_pos; positivity
  have havg := ball_setAverage_norm_cube_le_rpow hq3 hvq hR
  change (⨍ x in B, ‖v x‖ ^ 3) ≤ (⨍ x in B, ‖v x‖ ^ q) ^ (3 / q) at havg
  rw [MeasureTheory.setAverage_eq, MeasureTheory.setAverage_eq, smul_eq_mul, smul_eq_mul] at havg
  have hint_q_nn : 0 ≤ ∫ x in B, ‖v x‖ ^ q :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg (v x)) q
  have hmul := mul_le_mul_of_nonneg_left havg hB_pos.le
  have hlhs : volume.real B * ((volume.real B)⁻¹ * ∫ x in B, ‖v x‖ ^ 3) =
      ∫ x in B, ‖v x‖ ^ 3 := by field_simp [hB_pos.ne']
  have hne : 1 + -(3 / q) ≠ 0 := by
    have : 3 / q < 1 := (div_lt_one (by linarith)).mpr hq3
    linarith
  have hrhs : volume.real B * ((volume.real B)⁻¹ * ∫ x in B, ‖v x‖ ^ q) ^ (3 / q) =
      (volume.real B) ^ (1 - 3 / q) * (∫ x in B, ‖v x‖ ^ q) ^ (3 / q) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hB_pos.le) hint_q_nn, Real.inv_rpow hB_pos.le, ← mul_assoc]
    congr 1
    rw [← Real.rpow_neg hB_pos.le, ← Real.rpow_one_add' hB_pos.le hne]
    ring_nf
  rwa [hlhs, hrhs] at hmul

/-- Weighted radial scaling bound: for $q > 3$ and $R > 0$,
$R^{-7/6} \int_{B_{2R}} \|v\|^3\,dx \le (32\pi / 3)^{1 - 3/q}
(\int_{\mathbb{R}^3} \|v\|^q\,dx)^{3/q} R^{11/6 - 9/q}$. -/
theorem rpow_neg_seven_sixths_mul_ball_cube_le {v : Vec3 → Vec3} {q : ℝ} (hq3 : 3 < q)
    (hvq : Integrable (fun x ↦ ‖v x‖ ^ q) volume) {R : ℝ} (hR : 0 < R) :
    R ^ (-(7 / 6 : ℝ)) * ∫ x in Metric.ball (0 : Vec3) (2 * R), ‖v x‖ ^ 3 ≤
      ((32 / 3 * Real.pi) ^ (1 - 3 / q) * (∫ x, ‖v x‖ ^ q) ^ (3 / q)) *
        R ^ (11 / 6 - 9 / q) := by
  let B : Set Vec3 := Metric.ball (0 : Vec3) (2 * R)
  have hq_pos : 0 < q := by linarith
  have hpi_pos : 0 < 32 / 3 * Real.pi := by have := Real.pi_pos; positivity
  have hvol_rpow : (volume.real B) ^ (1 - 3 / q) =
      (32 / 3 * Real.pi) ^ (1 - 3 / q) * R ^ (3 - 9 / q) := by
    have hvol : volume.real B = (32 / 3 * Real.pi) * R ^ 3 := by
      rw [volume_real_ball_vec3 (by positivity : 0 ≤ 2 * R)]; ring
    rw [hvol, Real.mul_rpow hpi_pos.le (pow_nonneg hR.le 3), ← Real.rpow_natCast R 3,
      ← Real.rpow_mul hR.le]
    congr 2; push_cast; ring
  have hint_le : (∫ x in B, ‖v x‖ ^ q) ^ (3 / q) ≤ (∫ x, ‖v x‖ ^ q) ^ (3 / q) :=
    Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg (v x)) q)
      (setIntegral_le_integral hvq
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg (v x)) q))
      (by positivity)
  have hball := ball_integral_norm_cube_le_rpow hq3 hvq hR
  change ∫ x in B, ‖v x‖ ^ 3 ≤
    (volume.real B) ^ (1 - 3 / q) * (∫ x in B, ‖v x‖ ^ q) ^ (3 / q) at hball
  calc R ^ (-(7 / 6 : ℝ)) * ∫ x in B, ‖v x‖ ^ 3
      ≤ R ^ (-(7 / 6 : ℝ)) * ((volume.real B) ^ (1 - 3 / q) * (∫ x in B, ‖v x‖ ^ q) ^ (3 / q)) :=
        mul_le_mul_of_nonneg_left hball (Real.rpow_nonneg hR.le _)
    _ ≤ R ^ (-(7 / 6 : ℝ)) * ((volume.real B) ^ (1 - 3 / q) * (∫ x, ‖v x‖ ^ q) ^ (3 / q)) := by
        gcongr
    _ = ((32 / 3 * Real.pi) ^ (1 - 3 / q) * (∫ x, ‖v x‖ ^ q) ^ (3 / q)) *
          (R ^ (-(7 / 6 : ℝ)) * R ^ (3 - 9 / q)) := by rw [hvol_rpow]; ring
    _ = ((32 / 3 * Real.pi) ^ (1 - 3 / q) * (∫ x, ‖v x‖ ^ q) ^ (3 / q)) *
          R ^ (11 / 6 - 9 / q) := by rw [← Real.rpow_add hR]; congr 2; ring

/-- Convergence $R^{-7/6} \int_{B_{2R}} \|v\|^3\,dx \to 0$ as $R \to +\infty$ under
$v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ and weighted $L^{9/2}$ integrability. -/
theorem tendsto_rpow_neg_seven_sixths_ball_cube_zero {v : Vec3 → Vec3} {ω : ℝ → ℝ}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) (hω : IsAdmissibleWeight ω)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) volume) :
    Tendsto (fun R : ℝ ↦ R ^ (-(7 / 6 : ℝ)) *
      ∫ x in Metric.ball (0 : Vec3) (2 * R), ‖v x‖ ^ 3) atTop (𝓝 0) := by
  let q : ℝ := 19 / 4
  have hvq := integrable_norm_rpow_of_memDotH1Vec3_weighted_l92 hv hω hw
    (show q ∈ Set.Ioc (9 / 2) 6 by dsimp only [q]; constructor <;> norm_num)
  let M : ℝ := (32 / 3 * Real.pi) ^ (1 - 3 / q) * (∫ x, ‖v x‖ ^ q) ^ (3 / q)
  have hrhs : Tendsto (fun R : ℝ ↦ M * R ^ (11 / 6 - 9 / q)) atTop (𝓝 0) := by
    rw [show (11 / 6 - 9 / q : ℝ) = -(7 / 114 : ℝ) by dsimp only [q]; norm_num]
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 114)).const_mul M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact mul_nonneg (Real.rpow_nonneg hR.le _)
      (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact rpow_neg_seven_sixths_mul_ball_cube_le (by dsimp only [q]; norm_num) hvq hR

/-- Full convergence $I_2(v, R) \to 0$ as $R \to +\infty$ under
$v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ and weighted $L^{9/2}$ integrability. -/
theorem tendsto_termI2_atTop_zero {v : Vec3 → Vec3} {ω : ℝ → ℝ}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) (hω : IsAdmissibleWeight ω)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) volume) :
    Tendsto (termI2 v) atTop (𝓝 0) := by
  simpa [termI2_def] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).add
    (tendsto_rpow_neg_seven_sixths_ball_cube_zero hv hω hw)

/-! ### Section 3.2: Control of $I_1$ -/

private lemma sq_mul_cube_rpow_three_halves {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    (R ^ 2 * t ^ 3) ^ (3 / 2 : ℝ) = R ^ 3 * t ^ (9 / 2 : ℝ) := by
  rw [Real.mul_rpow (pow_nonneg hR 2) (pow_nonneg ht 3), ← Real.rpow_natCast R 2,
    ← Real.rpow_natCast t 3, ← Real.rpow_mul hR, ← Real.rpow_mul ht]
  have h1 : ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) := by norm_num
  have h2 : ((3 : ℕ) : ℝ) * (3 / 2) = 9 / 2 := by norm_num
  rw [h1, Real.rpow_natCast, h2]

private lemma integrableOn_annulusAR_norm_rpow {v : Vec3 → Vec3}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) {p : ℝ} (hp : p ∈ Set.Icc (1 : ℝ) 6)
    (R : ℝ) : IntegrableOn (fun x ↦ ‖v x‖ ^ p) (annulusAR R) volume :=
  ((hv.locallyIntegrable_norm_rpow hp).integrableOn_isCompact
    (isCompact_closedBall (0 : Vec3) R)).mono_set
    ((annulusAR_subset_ball R).trans Metric.ball_subset_closedBall)

private lemma aestronglyMeasurable_shell_weighted {v : Vec3 → Vec3} {ω : ℝ → ℝ}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) (hω : IsAdmissibleWeight ω)
    {R : ℝ} (hR : 0 < R) :
    AEStronglyMeasurable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3)) volume := by
  let u : Vec3 → ℝ := fun x ↦ R ^ 2 * ‖v x‖ ^ 3
  have hu : AEStronglyMeasurable u volume :=
    (hv.memLp_six.aestronglyMeasurable.norm.pow 3).const_mul (R ^ 2)
  have h1 := (hω.aestronglyMeasurable_rpow_mul (by norm_num : (0 : ℝ) < 3 / 2) hu).const_mul
    (R ^ 3)⁻¹
  have heq : (fun x ↦ (R ^ 3)⁻¹ * (‖u x‖ ^ (3 / 2 : ℝ) * ω ‖u x‖)) =
      fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3) := by
    ext x; dsimp only [u]
    rw [Real.norm_of_nonneg (by positivity), sq_mul_cube_rpow_three_halves hR.le (norm_nonneg _)]
    field_simp [hR.ne']
  rwa [heq] at h1

private lemma shell_weighted_nonneg {ω : ℝ → ℝ} (hω : IsAdmissibleWeight ω) {R : ℝ} (hR : 0 < R)
    (t : ℝ) (ht : 0 ≤ t) : 0 ≤ t ^ (9 / 2 : ℝ) * ω (R ^ 2 * t ^ 3) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow (by norm_num : (9 / 2 : ℝ) ≠ 0)]
  · exact mul_nonneg (Real.rpow_nonneg ht_pos.le _) (hω.nonneg (by positivity))

private lemma integrableOn_annulusAR_shell_weighted {v : Vec3 → Vec3} {ω : ℝ → ℝ}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) (hω : IsAdmissibleWeight ω)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3)) (annulusAR R) volume := by
  obtain ⟨Cω, _, hbdd⟩ := hω.bddAbove
  have hp : (9 / 2 : ℝ) ∈ Set.Icc (1 : ℝ) 6 := ⟨by norm_num, by norm_num⟩
  refine ((integrableOn_annulusAR_norm_rpow hv hp R).const_mul Cω).mono'
    (aestronglyMeasurable_shell_weighted hv hω hR).restrict (Eventually.of_forall fun x ↦ ?_)
  have ht : 0 ≤ ‖v x‖ := norm_nonneg (v x)
  rw [Real.norm_of_nonneg (shell_weighted_nonneg hω hR ‖v x‖ ht)]
  rcases eq_or_lt_of_le ht with h0 | ht_pos
  · simp [← h0, Real.zero_rpow (by norm_num : (9 / 2 : ℝ) ≠ 0)]
  · rw [mul_comm Cω]
    exact mul_le_mul_of_nonneg_left (hbdd (by positivity)) (Real.rpow_nonneg ht_pos.le _)

/-- Shell set-average representation $\mathcal{C}\,I_1(v, R) = \fint_{A_R} R^2 \|v(x)\|^3\,dx$
for $R > 0$. -/
theorem annulusAvgConst_mul_termI1_eq_setAverage (v : Vec3 → Vec3) {R : ℝ} (hR : 0 < R) :
    annulusAvgConst * termI1 v R = ⨍ x in annulusAR R, R ^ 2 * ‖v x‖ ^ 3 := by
  have hC : annulusAvgConst ≠ 0 := annulusAvgConst_pos.ne'
  rw [MeasureTheory.setAverage_eq, smul_eq_mul, volume_real_annulusAR hR, integral_const_mul,
    termI1_apply]
  field_simp [hC, hR.ne']

/-- Orlicz–Jensen shell inequality: for $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$, any
admissible weight $\omega$, and $R > 0$,
$\varphi_{3/2}(\mathcal{C}\,I_1(v, R)) \le \frac{2}{3}\mathcal{C} \int_{A_R} \|v(x)\|^{9/2}
\omega(R^2 \|v(x)\|^3)\,dx$. -/
theorem phiQ_three_halves_annulusAvgConst_termI1_le {v : Vec3 → Vec3} {ω : ℝ → ℝ}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) (hω : IsAdmissibleWeight ω)
    {R : ℝ} (hR : 0 < R) :
    phiQ ω (3 / 2) (annulusAvgConst * termI1 v R) ≤
      (2 / 3) * annulusAvgConst *
        ∫ x in annulusAR R, ‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3) := by
  have hωb := hω.toIsBoundedMonotoneWeight
  have hq : (1 : ℝ) < 3 / 2 := by norm_num
  let f : Vec3 → ℝ := fun x ↦ R ^ 2 * ‖v x‖ ^ 3
  have hf_int : IntegrableOn f (annulusAR R) volume :=
    (((hv.locallyIntegrable_norm_pow (by norm_num) (by norm_num)).integrableOn_isCompact
      (isCompact_closedBall (0 : Vec3) R)).mono_set
      ((annulusAR_subset_ball R).trans Metric.ball_subset_closedBall)).const_mul (R ^ 2)
  have hw_int := integrableOn_annulusAR_shell_weighted hv hω hR
  have hpt : ∀ x : Vec3, phiQ ω (3 / 2) (f x) ≤
      (2 / 3 * R ^ 3) * (‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3)) := fun x ↦ by
    have ht : 0 ≤ ‖v x‖ := norm_nonneg (v x)
    rcases eq_or_lt_of_le ht with h0 | _
    · simp [f, ← h0, Real.zero_rpow (by norm_num : (9 / 2 : ℝ) ≠ 0)]
    · have hle := phiQ_le hωb hq (show 0 ≤ f x by dsimp only [f]; positivity)
      dsimp only [f] at hle ⊢
      rw [sq_mul_cube_rpow_three_halves hR.le ht] at hle; linarith
  have hphi_int : IntegrableOn (fun x ↦ phiQ ω (3 / 2) (f x)) (annulusAR R) volume := by
    refine (hw_int.const_mul (2 / 3 * R ^ 3)).mono'
      ((continuous_phiQ hωb hq).comp_aestronglyMeasurable
        ((hv.memLp_six.aestronglyMeasurable.norm.pow 3).const_mul (R ^ 2))).restrict
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (phiQ_nonneg hωb (3 / 2) (f x))]; exact hpt x
  rw [annulusAvgConst_mul_termI1_eq_setAverage v hR]
  refine (phiQ_setAverage_le hωb hq (volume_annulusAR_ne_zero hR) (volume_annulusAR_ne_top R)
    (Eventually.of_forall fun x ↦ by dsimp only [f]; positivity) hf_int hphi_int).trans ?_
  rw [MeasureTheory.setAverage_eq, smul_eq_mul, volume_real_annulusAR hR]
  have hint_mono : ∫ x in annulusAR R, phiQ ω (3 / 2) (f x) ≤
      (2 / 3 * R ^ 3) * ∫ x in annulusAR R, ‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3) := by
    rw [← integral_const_mul]
    exact integral_mono hphi_int (hw_int.const_mul (2 / 3 * R ^ 3)) hpt
  have hC := annulusAvgConst_pos
  calc (annulusAvgConst⁻¹ * R ^ 3)⁻¹ * ∫ x in annulusAR R, phiQ ω (3 / 2) (f x)
      ≤ (annulusAvgConst⁻¹ * R ^ 3)⁻¹ * ((2 / 3 * R ^ 3) *
          ∫ x in annulusAR R, ‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3)) :=
        mul_le_mul_of_nonneg_left hint_mono (by positivity)
    _ = (2 / 3) * annulusAvgConst *
          ∫ x in annulusAR R, ‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3) := by
        field_simp [hC.ne', hR.ne']

/-! ### Chae–Wolf Logarithmic Annulus Lemma and Weighted Corollary -/

/-- Strengthened Chae–Wolf logarithmic annulus lemma with arbitrary lower threshold $R_0$: for
$f \in L^1(\mathbb{R}^3)$, $R_0 \in \mathbb{R}$, and $\varepsilon > 0$, there exists
$R > \max(R_0, \varepsilon^{-1})$ such that $\int_{A_R} |f(x)|\,dx \le \varepsilon / \log R$. -/
theorem exists_gt_annulusAR_integral_norm_le_div_log {f : Vec3 → ℝ} (hf : Integrable f volume)
    {R₀ ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, max R₀ ε⁻¹ < R ∧ ∫ x in annulusAR R, |f x| ≤ ε / Real.log R := by
  by_contra! hcontra
  let M : ℝ := max (max R₀ ε⁻¹) 2
  have hM_ge2 : 2 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := by linarith
  let R : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (k + 1) * M
  have hR_gt_M : ∀ k : ℕ, M < R k := fun k ↦ by
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos k)
    dsimp only [R]; nlinarith
  have hdisj : Pairwise (fun i j : ℕ ↦ Disjoint (annulusAR (R i)) (annulusAR (R j))) := by
    have hlt : ∀ ⦃i j : ℕ⦄, i < j → Disjoint (annulusAR (R i)) (annulusAR (R j)) := fun i j hij ↦ by
      apply disjoint_annulusAR_of_le
      have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij
      dsimp only [R]
      calc (2 : ℝ) ^ (i + 1) * M ≤ (2 : ℝ) ^ j * M := mul_le_mul_of_nonneg_right hpow hM_pos.le
        _ = ((2 : ℝ) ^ (j + 1) * M) / 2 := by rw [pow_succ]; ring
    exact fun i j hij ↦ (lt_or_gt_of_ne hij).elim (fun h ↦ hlt h) (fun h ↦ (hlt h).symm)
  let L : ℝ := Real.log 2 + Real.log M
  have hL_pos : 0 < L :=
    add_pos_of_pos_of_nonneg (Real.log_pos one_lt_two) (Real.log_nonneg (by linarith))
  have hsum_bdd : ∀ N : ℕ,
      (ε / L) * (∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1))) ≤ ∫ x, |f x| := fun N ↦ by
    have hterm_le : ∀ k ∈ Finset.range N,
        (ε / L) * (1 / ((k : ℝ) + 1)) ≤ ∫ x in annulusAR (R k), |f x| := fun k _ ↦ by
      have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
      have hRk2 : 2 < R k := lt_of_le_of_lt hM_ge2 (hR_gt_M k)
      have hlogR_pos : 0 < Real.log (R k) := Real.log_pos (by linarith)
      have hlogR_le : Real.log (R k) ≤ ((k : ℝ) + 1) * L := by
        have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
        have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        dsimp only [R, L]
        rw [Real.log_mul (by positivity) hM_pos.ne', Real.log_pow, Nat.cast_add_one]
        nlinarith
      calc (ε / L) * (1 / ((k : ℝ) + 1))
          = ε / (((k : ℝ) + 1) * L) := by field_simp [hL_pos.ne', hk1_pos.ne']
        _ ≤ ε / Real.log (R k) := div_le_div_of_nonneg_left hε.le hlogR_pos hlogR_le
        _ ≤ ∫ x in annulusAR (R k), |f x| :=
            (hcontra (R k) ((le_max_left _ _).trans_lt (hR_gt_M k))).le
    calc (ε / L) * (∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)))
        = ∑ k ∈ Finset.range N, (ε / L) * (1 / ((k : ℝ) + 1)) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range N, ∫ x in annulusAR (R k), |f x| := Finset.sum_le_sum hterm_le
      _ = ∫ x in ⋃ k ∈ Finset.range N, annulusAR (R k), |f x| :=
          (MeasureTheory.integral_biUnion_finset (Finset.range N)
            (fun k _ ↦ measurableSet_annulusAR (R k)) (fun i _ j _ hij ↦ hdisj hij)
            (fun _ _ ↦ hf.abs.integrableOn)).symm
      _ ≤ ∫ x, |f x| := setIntegral_le_integral hf.abs (Eventually.of_forall fun x ↦ abs_nonneg _)
  have hdiv := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (div_pos hε hL_pos)
  obtain ⟨N, hN⟩ := (hdiv.eventually_gt_atTop (∫ x, |f x|)).exists
  linarith [hsum_bdd N]

/-- Chae–Wolf logarithmic annulus lemma: for $f \in L^1(\mathbb{R}^3)$ and $\varepsilon > 0$, there
exists $R > \varepsilon^{-1}$ such that $\int_{A_R} |f(x)|\,dx \le \varepsilon / \log R$. -/
theorem exists_annulusAR_integral_norm_le_div_log {f : Vec3 → ℝ} (hf : Integrable f volume)
    {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ε⁻¹ < R ∧ ∫ x in annulusAR R, |f x| ≤ ε / Real.log R := by
  obtain ⟨R, hR, hint⟩ := exists_gt_annulusAR_integral_norm_le_div_log (R₀ := ε⁻¹) hf hε
  exact ⟨R, (le_max_right _ _).trans_lt hR, hint⟩

/-- Weighted logarithmic annulus bound with lower threshold $R_0$: under weighted $L^{9/2}$
integrability, for $R_0 \in \mathbb{R}$ and $\varepsilon > 0$ there exists
$R > \max(R_0, \varepsilon^{-1})$ such that
$\int_{A_R} \|v(x)\|^{9/2} \omega(\|v(x)\|)\,dx \le \varepsilon / \log R$. -/
theorem exists_gt_annulusAR_weighted_l92_le_div_log {v : Vec3 → Vec3} {ω : ℝ → ℝ}
    (hω : IsAdmissibleWeight ω)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) volume) {R₀ ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, max R₀ ε⁻¹ < R ∧
      ∫ x in annulusAR R, ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖ ≤ ε / Real.log R := by
  obtain ⟨R, hR, hint⟩ := exists_gt_annulusAR_integral_norm_le_div_log (R₀ := R₀) hw hε
  refine ⟨R, hR, (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans_le hint⟩
  exact (abs_of_nonneg
    (rpow_mul_weight_nonneg_of_nonneg hω (by norm_num) (norm_nonneg (v x)))).symm

/-- Weighted logarithmic annulus bound: under weighted $L^{9/2}$ integrability, for every
$\varepsilon > 0$ there exists $R > \varepsilon^{-1}$ such that
$\int_{A_R} \|v(x)\|^{9/2} \omega(\|v(x)\|)\,dx \le \varepsilon / \log R$. -/
theorem exists_annulusAR_weighted_l92_le_div_log {v : Vec3 → Vec3} {ω : ℝ → ℝ}
    (hω : IsAdmissibleWeight ω)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ε⁻¹ < R ∧
      ∫ x in annulusAR R, ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖ ≤ ε / Real.log R := by
  obtain ⟨R, hR, hint⟩ := exists_gt_annulusAR_weighted_l92_le_div_log (R₀ := ε⁻¹) hω hw hε
  exact ⟨R, (le_max_right _ _).trans_lt hR, hint⟩

/-! ### High/Low Shell Decomposition $A_R = A_1 \cup A_2$ and Subsequential Decay of $I_1$ -/

/-- The high-velocity shell subset $A_1 := \{ x \in A_R : R^2 \|v(x)\|^3 > \varepsilon \}$. -/
def annulusHighSet (v : Vec3 → Vec3) (R ε : ℝ) : Set Vec3 :=
  { x ∈ annulusAR R | ε < R ^ 2 * ‖v x‖ ^ 3 }

/-- Set-comprehension formula for `annulusHighSet`. -/
theorem annulusHighSet_def (v : Vec3 → Vec3) (R ε : ℝ) :
    annulusHighSet v R ε = { x ∈ annulusAR R | ε < R ^ 2 * ‖v x‖ ^ 3 } := by
  ext x; simp [annulusHighSet]

/-- Membership characterization for `annulusHighSet`. -/
@[simp]
theorem mem_annulusHighSet {v : Vec3 → Vec3} {R ε : ℝ} {x : Vec3} :
    x ∈ annulusHighSet v R ε ↔ x ∈ annulusAR R ∧ ε < R ^ 2 * ‖v x‖ ^ 3 := by
  simp [annulusHighSet]

/-- The low-velocity shell subset $A_2 := \{ x \in A_R : R^2 \|v(x)\|^3 \le \varepsilon \}$. -/
def annulusLowSet (v : Vec3 → Vec3) (R ε : ℝ) : Set Vec3 :=
  { x ∈ annulusAR R | R ^ 2 * ‖v x‖ ^ 3 ≤ ε }

/-- Set-comprehension formula for `annulusLowSet`. -/
theorem annulusLowSet_def (v : Vec3 → Vec3) (R ε : ℝ) :
    annulusLowSet v R ε = { x ∈ annulusAR R | R ^ 2 * ‖v x‖ ^ 3 ≤ ε } := by
  ext x; simp [annulusLowSet]

/-- Membership characterization for `annulusLowSet`. -/
@[simp]
theorem mem_annulusLowSet {v : Vec3 → Vec3} {R ε : ℝ} {x : Vec3} :
    x ∈ annulusLowSet v R ε ↔ x ∈ annulusAR R ∧ R ^ 2 * ‖v x‖ ^ 3 ≤ ε := by
  simp [annulusLowSet]

/-- Partition identity $A_1 \cup A_2 = A_R$. -/
theorem annulusHighSet_union_annulusLowSet (v : Vec3 → Vec3) (R ε : ℝ) :
    annulusHighSet v R ε ∪ annulusLowSet v R ε = annulusAR R := by
  ext x; simp only [mem_union, mem_annulusHighSet, mem_annulusLowSet]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
    (lt_or_ge ε (R ^ 2 * ‖v x‖ ^ 3)).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩

/-- Disjointness of $A_1$ and $A_2$. -/
theorem disjoint_annulusHighSet_annulusLowSet (v : Vec3 → Vec3) (R ε : ℝ) :
    Disjoint (annulusHighSet v R ε) (annulusLowSet v R ε) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.2]

private lemma lt_of_pow_three_lt {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 3 < b ^ 3) :
    a < b := by
  contrapose! h; exact pow_le_pow_left₀ hb h 3

private lemma nullMeasurableSet_annulusLowSet {v : Vec3 → Vec3}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) (R ε : ℝ) :
    NullMeasurableSet (annulusLowSet v R ε) volume := by
  rw [annulusLowSet_def]
  exact (measurableSet_annulusAR R).nullMeasurableSet.inter
    (((hv.memLp_six.aestronglyMeasurable.norm.pow 3).const_mul
      (R ^ 2)).aemeasurable.nullMeasurable measurableSet_Iic)

private lemma nullMeasurableSet_annulusHighSet {v : Vec3 → Vec3}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) (R ε : ℝ) :
    NullMeasurableSet (annulusHighSet v R ε) volume := by
  rw [annulusHighSet_def]
  exact (measurableSet_annulusAR R).nullMeasurableSet.inter
    (((hv.memLp_six.aestronglyMeasurable.norm.pow 3).const_mul
      (R ^ 2)).aemeasurable.nullMeasurable measurableSet_Ioi)

/-- Low-set ($A_2$) shell estimate: for $R > 0$ and $\varepsilon \in (0, 1)$, if
$\omega(t) \le C_\omega$ on $(0, +\infty)$, then
$\int_{A_2} \|v(x)\|^{9/2} \omega(R^2 \|v(x)\|^3)\,dx \le
(\mathcal{C}^{-1} C_\omega) \varepsilon$. -/
theorem setIntegral_annulusLowSet_weighted_le {v : Vec3 → Vec3} {ω : ℝ → ℝ}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) (hω : IsAdmissibleWeight ω) {Cω : ℝ}
    (hCω_bdd : ∀ ⦃t : ℝ⦄, 0 < t → ω t ≤ Cω) {R ε : ℝ} (hR : 0 < R) (hε : ε ∈ Set.Ioo 0 1) :
    ∫ x in annulusLowSet v R ε, ‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3) ≤
      (annulusAvgConst⁻¹ * Cω) * ε := by
  let A₂ := annulusLowSet v R ε
  have hsub : A₂ ⊆ annulusAR R := fun _ hx ↦ hx.1
  have hint := (integrableOn_annulusAR_shell_weighted hv hω hR).mono_set hsub
  have hA₂_top : volume A₂ ≠ ⊤ := ((measure_mono hsub).trans_lt (volume_annulusAR_lt_top R)).ne
  let c : ℝ := (ε ^ (3 / 2 : ℝ) / R ^ 3) * ω ε
  have hωε_nn : 0 ≤ ω ε := hω.nonneg hε.1
  have hc_nn : 0 ≤ c :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg hε.1.le _) (pow_nonneg hR.le 3)) hωε_nn
  have hpt : ∀ x ∈ A₂, ‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3) ≤ c := fun x hx ↦ by
    have ht : 0 ≤ ‖v x‖ := norm_nonneg (v x)
    rcases eq_or_lt_of_le ht with h0 | ht_pos
    · simpa [← h0, Real.zero_rpow (by norm_num : (9 / 2 : ℝ) ≠ 0)] using hc_nn
    · have harg_pos : 0 < R ^ 2 * ‖v x‖ ^ 3 := by positivity
      have hle_mul : ‖v x‖ ^ 3 * R ^ 2 ≤ ε := by linarith [hx.2]
      have hcube_le : ‖v x‖ ^ 3 ≤ ε / R ^ 2 := (le_div_iff₀ (pow_pos hR 2)).mpr hle_mul
      have hrpow_le : ‖v x‖ ^ (9 / 2 : ℝ) ≤ ε ^ (3 / 2 : ℝ) / R ^ 3 := by
        have h1 := Real.rpow_le_rpow (pow_nonneg ht 3) hcube_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
        have hlhs : (‖v x‖ ^ 3) ^ (3 / 2 : ℝ) = ‖v x‖ ^ (9 / 2 : ℝ) := by
          rw [← Real.rpow_natCast ‖v x‖ 3, ← Real.rpow_mul ht]; norm_num
        have hrhs : (ε / R ^ 2) ^ (3 / 2 : ℝ) = ε ^ (3 / 2 : ℝ) / R ^ 3 := by
          rw [Real.div_rpow hε.1.le (pow_nonneg hR.le 2), ← Real.rpow_natCast R 2,
            ← Real.rpow_mul hR.le]
          have h23 : ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) := by norm_num
          rw [h23, Real.rpow_natCast]
        rwa [hlhs, hrhs] at h1
      exact mul_le_mul hrpow_le (hω.monotoneOn harg_pos hε.1 hx.2) (hω.nonneg harg_pos)
        (div_nonneg (Real.rpow_nonneg hε.1.le _) (pow_nonneg hR.le 3))
  have hint_le : ∫ x in A₂, ‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3) ≤ volume.real A₂ * c := by
    calc ∫ x in A₂, ‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3)
        ≤ ∫ _ in A₂, c := integral_mono_ae hint (integrableOn_const hA₂_top)
            ((ae_restrict_mem₀ (nullMeasurableSet_annulusLowSet hv R ε)).mono hpt)
      _ = volume.real A₂ * c := by rw [setIntegral_const, smul_eq_mul]
  have hvol_le : volume.real A₂ ≤ annulusAvgConst⁻¹ * R ^ 3 := by
    rw [← volume_real_annulusAR hR]; exact measureReal_mono hsub (volume_annulusAR_ne_top R)
  have hε32_le : ε ^ (3 / 2 : ℝ) ≤ ε := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2.le (by norm_num : (1 : ℝ) ≤ 3 / 2)
  calc ∫ x in A₂, ‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3)
      ≤ (annulusAvgConst⁻¹ * R ^ 3) * c := hint_le.trans (mul_le_mul_of_nonneg_right hvol_le hc_nn)
    _ = annulusAvgConst⁻¹ * (ε ^ (3 / 2 : ℝ) * ω ε) := by dsimp only [c]; field_simp [hR.ne']
    _ ≤ annulusAvgConst⁻¹ * (ε * Cω) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hε32_le (hCω_bdd hε.1) hωε_nn hε.1.le)
          (inv_nonneg.mpr annulusAvgConst_pos.le)
    _ = (annulusAvgConst⁻¹ * Cω) * ε := by ring

/-- High-set ($A_1$) shell estimate: when $R > \max(2, (t_0^{-1})^2)$ and $R > \varepsilon^{-1}$
with $\varepsilon \in (0, 1)$, if $\int_{A_R} \|v\|^{9/2} \omega(\|v\|)\,dx \le
\varepsilon / \log R$, then
$\int_{A_1} \|v(x)\|^{9/2} \omega(R^2 \|v(x)\|^3)\,dx \le (C_\omega C)\,\varepsilon$. -/
theorem setIntegral_annulusHighSet_weighted_le {v : Vec3 → Vec3} {ω : ℝ → ℝ}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) (hω : IsAdmissibleWeight ω)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) volume)
    {Cω C t₀ : ℝ} (hCω_pos : 0 < Cω) (hC_pos : 0 < C) (ht₀ : t₀ ∈ Set.Ioo 0 1)
    (hCω_bdd : ∀ ⦃t : ℝ⦄, 0 < t → ω t ≤ Cω)
    (hg : ∀ ⦃t : ℝ⦄, 0 < t → t < t₀ → (ω t)⁻¹ ≤ C * Real.log (1 / t))
    {R ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hR2 : 2 < R) (hRt₀ : (t₀⁻¹) ^ 2 < R) (hRε : ε⁻¹ < R)
    (hcor : ∫ x in annulusAR R, ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖ ≤ ε / Real.log R) :
    ∫ x in annulusHighSet v R ε, ‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3) ≤
      (Cω * C) * ε := by
  let A₁ := annulusHighSet v R ε
  have hR_pos : 0 < R := by linarith
  have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith : (1 : ℝ) < R)
  let τ : ℝ := (ε / R ^ 2) ^ (1 / 3 : ℝ)
  have hεR_pos : 0 < ε / R ^ 2 := div_pos hε.1 (pow_pos hR_pos 2)
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hεR_pos _
  have hτ_cube : τ ^ 3 = ε / R ^ 2 := by
    dsimp only [τ]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hεR_pos.le]; norm_num
  have hτ_lt_t₀ : τ < t₀ := by
    apply lt_of_pow_three_lt hτ_pos.le ht₀.1.le
    have hpow_le : (t₀⁻¹) ^ 3 ≤ (t₀⁻¹) ^ 4 :=
      pow_le_pow_right₀ ((one_lt_inv₀ ht₀.1).mpr ht₀.2).le (by norm_num)
    have hpow_lt : (t₀⁻¹) ^ 4 < R ^ 2 := by
      have hsq := pow_lt_pow_left₀ hRt₀ (pow_nonneg (inv_nonneg.mpr ht₀.1.le) 2) two_ne_zero
      linarith [show ((t₀⁻¹) ^ 2) ^ 2 = (t₀⁻¹) ^ 4 by ring]
    have hinv_lt : (R ^ 2)⁻¹ < t₀ ^ 3 := by
      have h := inv_strictAnti₀ (pow_pos (inv_pos.mpr ht₀.1) 3) (hpow_le.trans_lt hpow_lt)
      simpa [inv_pow] using h
    calc τ ^ 3 = ε * (R ^ 2)⁻¹ := by rw [hτ_cube, div_eq_mul_inv]
      _ < 1 * t₀ ^ 3 := mul_lt_mul'' hε.2 hinv_lt hε.1.le (inv_nonneg.mpr (pow_nonneg hR_pos.le 2))
      _ = t₀ ^ 3 := one_mul _
  have hinv_τ_lt_R : 1 / τ < R := by
    apply lt_of_pow_three_lt (one_div_pos.mpr hτ_pos).le hR_pos.le
    rw [one_div, inv_pow, hτ_cube, inv_div, div_eq_mul_inv]
    exact (mul_lt_mul_of_pos_left hRε (pow_pos hR_pos 2)).trans_eq (by ring)
  have hωτ_inv_le : (ω τ)⁻¹ ≤ C * Real.log R := by
    have hlog := Real.log_le_log (one_div_pos.mpr hτ_pos) hinv_τ_lt_R.le
    exact (hg hτ_pos hτ_lt_t₀).trans (mul_le_mul_of_nonneg_left hlog hC_pos.le)
  have hsub : A₁ ⊆ annulusAR R := fun _ hx ↦ hx.1
  have hpt : ∀ x ∈ A₁, ‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3) ≤
      (Cω * C * Real.log R) * (‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) := fun x hx ↦ by
    have hτ_lt_vx : τ < ‖v x‖ :=
      lt_of_pow_three_lt hτ_pos.le (norm_nonneg (v x))
        (by rw [hτ_cube, div_lt_iff₀ (pow_pos hR_pos 2)]; linarith [hx.2])
    have hvx_pos : 0 < ‖v x‖ := hτ_pos.trans hτ_lt_vx
    have hω_vx_pos : 0 < ω ‖v x‖ := hω.pos hvx_pos
    have hω_vx_inv_le : (ω ‖v x‖)⁻¹ ≤ C * Real.log R :=
      (inv_anti₀ (hω.pos hτ_pos) (hω.monotoneOn hτ_pos hvx_pos hτ_lt_vx.le)).trans hωτ_inv_le
    have hone_le : 1 ≤ (C * Real.log R) * ω ‖v x‖ := by
      have h1 := mul_le_mul_of_nonneg_right hω_vx_inv_le hω_vx_pos.le
      rwa [inv_mul_cancel₀ hω_vx_pos.ne'] at h1
    calc ‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3)
        ≤ ‖v x‖ ^ (9 / 2 : ℝ) * Cω :=
          mul_le_mul_of_nonneg_left (hCω_bdd (by positivity)) (Real.rpow_nonneg hvx_pos.le _)
      _ = Cω * ‖v x‖ ^ (9 / 2 : ℝ) * 1 := by ring
      _ ≤ Cω * ‖v x‖ ^ (9 / 2 : ℝ) * ((C * Real.log R) * ω ‖v x‖) :=
          mul_le_mul_of_nonneg_left hone_le (by positivity)
      _ = (Cω * C * Real.log R) * (‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) := by ring
  have hmono_set := setIntegral_mono_set hw.integrableOn
    (Eventually.of_forall fun x ↦
      rpow_mul_weight_nonneg_of_nonneg hω (by norm_num) (norm_nonneg (v x))) hsub.eventuallySubset
  calc ∫ x in A₁, ‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3)
      ≤ ∫ x in A₁, (Cω * C * Real.log R) * (‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) :=
        integral_mono_ae ((integrableOn_annulusAR_shell_weighted hv hω hR_pos).mono_set hsub)
          ((hw.integrableOn.mono_set hsub).const_mul _)
          ((ae_restrict_mem₀ (nullMeasurableSet_annulusHighSet hv R ε)).mono hpt)
    _ = (Cω * C * Real.log R) * ∫ x in A₁, ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖ := integral_const_mul _ _
    _ ≤ (Cω * C * Real.log R) * (ε / Real.log R) :=
        mul_le_mul_of_nonneg_left (hmono_set.trans hcor) (by positivity)
    _ = (Cω * C) * ε := by field_simp [hlogR_pos.ne']

/-- Combined Orlicz shell bound: under $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ and weighted
$L^{9/2}$ integrability, there exists $K > 0$ depending only on $\omega$ such that for every
$\varepsilon \in (0, 1)$ and $R_0 \in \mathbb{R}$, some $R > \max(R_0, \varepsilon^{-1})$ satisfies
$\varphi_{3/2}(\mathcal{C}\,I_1(v, R)) \le K \varepsilon$. -/
theorem exists_gt_phiQ_annulusAvgConst_termI1_le {v : Vec3 → Vec3} {ω : ℝ → ℝ}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) (hω : IsAdmissibleWeight ω)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) volume) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃ε : ℝ⦄, ε ∈ Set.Ioo 0 1 → ∀ R₀ : ℝ,
      ∃ R : ℝ, max R₀ ε⁻¹ < R ∧ phiQ ω (3 / 2) (annulusAvgConst * termI1 v R) ≤ K * ε := by
  obtain ⟨Cω, hCω, hCω_bdd⟩ := hω.bddAbove
  obtain ⟨C, t₀, hC, ht₀, hg⟩ := hω.growthNearOrigin
  let K : ℝ := (2 / 3) * annulusAvgConst * (Cω * C + annulusAvgConst⁻¹ * Cω)
  have hK_pos : 0 < K := by have := annulusAvgConst_pos; positivity
  refine ⟨K, hK_pos, fun ε hε R₀ ↦ ?_⟩
  let R₁ : ℝ := max (max R₀ 2) ((t₀⁻¹) ^ 2)
  obtain ⟨R, hR_gt, hcor⟩ := exists_gt_annulusAR_weighted_l92_le_div_log (R₀ := R₁) hω hw hε.1
  have hR₁_lt : R₁ < R := (le_max_left _ _).trans_lt hR_gt
  have hRε : ε⁻¹ < R := (le_max_right _ _).trans_lt hR_gt
  have hR0_lt : R₀ < R := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hR₁_lt
  have hR2 : 2 < R := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hR₁_lt
  have hRt₀ : (t₀⁻¹) ^ 2 < R := (le_max_right _ _).trans_lt hR₁_lt
  have hR_pos : 0 < R := by linarith
  refine ⟨R, max_lt hR0_lt hRε, ?_⟩
  have hshell_int := integrableOn_annulusAR_shell_weighted hv hω hR_pos
  have hsplit : ∫ x in annulusAR R, ‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3) =
      (∫ x in annulusHighSet v R ε, ‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3)) +
        ∫ x in annulusLowSet v R ε, ‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3) := by
    rw [← annulusHighSet_union_annulusLowSet v R ε]
    exact MeasureTheory.setIntegral_union₀
      (disjoint_annulusHighSet_annulusLowSet v R ε).aedisjoint
      (nullMeasurableSet_annulusLowSet hv R ε)
      (hshell_int.mono_set fun _ hx ↦ hx.1) (hshell_int.mono_set fun _ hx ↦ hx.1)
  have hhigh := setIntegral_annulusHighSet_weighted_le hv hω hw hCω hC ht₀ hCω_bdd hg
    hε hR2 hRt₀ hRε hcor
  have hlow := setIntegral_annulusLowSet_weighted_le hv hω hCω_bdd hR_pos hε
  calc phiQ ω (3 / 2) (annulusAvgConst * termI1 v R)
      ≤ (2 / 3) * annulusAvgConst *
          ∫ x in annulusAR R, ‖v x‖ ^ (9 / 2 : ℝ) * ω (R ^ 2 * ‖v x‖ ^ 3) :=
        phiQ_three_halves_annulusAvgConst_termI1_le hv hω hR_pos
    _ ≤ (2 / 3) * annulusAvgConst * ((Cω * C) * ε + (annulusAvgConst⁻¹ * Cω) * ε) := by
        rw [hsplit]; refine mul_le_mul_of_nonneg_left (add_le_add hhigh hlow) ?_
        have := annulusAvgConst_pos; positivity
    _ = K * ε := by dsimp only [K]; ring

/-- Inverse Orlicz shell bound: under $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ and weighted
$L^{9/2}$ integrability, there exists $K > 0$ depending only on $\omega$ such that for every
$\varepsilon \in (0, 1)$ and $R_0 \in \mathbb{R}$, some $R > \max(R_0, \varepsilon^{-1})$ satisfies
$\mathcal{C}\,I_1(v, R) \le \varphi_{3/2}^{-1}(K \varepsilon)$. -/
theorem exists_gt_termI1_le_phiQInv {v : Vec3 → Vec3} {ω : ℝ → ℝ}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) (hω : IsAdmissibleWeight ω)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) volume) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃ε : ℝ⦄, ε ∈ Set.Ioo 0 1 → ∀ R₀ : ℝ,
      ∃ R : ℝ, max R₀ ε⁻¹ < R ∧ annulusAvgConst * termI1 v R ≤ phiQInv ω (3 / 2) (K * ε) := by
  obtain ⟨K, hK, hex⟩ := exists_gt_phiQ_annulusAvgConst_termI1_le hv hω hw
  refine ⟨K, hK, fun ε hε R₀ ↦ ?_⟩
  obtain ⟨R, hR_gt, hphi⟩ := hex hε R₀
  have hR_pos : 0 < R := (inv_pos.mpr hε.1).trans ((le_max_right _ _).trans_lt hR_gt)
  have hlhs_nn := mul_nonneg annulusAvgConst_pos.le (termI1_nonneg v hR_pos.le)
  exact ⟨R, hR_gt, (le_phiQInv_iff hω.toIsBoundedMonotoneWeight (by norm_num : (1 : ℝ) < 3 / 2)
    hlhs_nn (mul_pos hK hε.1).le).mpr hphi⟩

/-- Arbitrarily large radii with small $I_1(v, R)$: for every $\delta > 0$ and $R_0 \in \mathbb{R}$,
there exists $R > R_0$ such that $I_1(v, R) < \delta$. -/
theorem forall_pos_exists_gt_termI1_lt {v : Vec3 → Vec3} {ω : ℝ → ℝ}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) (hω : IsAdmissibleWeight ω)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) volume)
    {δ : ℝ} (hδ : 0 < δ) (R₀ : ℝ) : ∃ R : ℝ, R₀ < R ∧ termI1 v R < δ := by
  obtain ⟨K, hK, hex⟩ := exists_gt_termI1_le_phiQInv hv hω hw
  have htend := (tendsto_phiQInv_zero hω.toIsBoundedMonotoneWeight
    (by norm_num : (1 : ℝ) < 3 / 2)).eventually (Iio_mem_nhds (mul_pos annulusAvgConst_pos hδ))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at htend
  obtain ⟨r, hr_pos, hr⟩ := htend
  let ε : ℝ := min (1 / 2) (r / (2 * K))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hKε_pos : 0 < K * ε := mul_pos hK hε_pos
  have hKε_lt_r : dist (K * ε) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hKε_pos]
    have hle : K * ε ≤ r / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans_eq (by field_simp [hK.ne'])
    linarith
  obtain ⟨R, hR_gt, hle⟩ := hex ⟨hε_pos, (min_le_left _ _).trans_lt (by norm_num)⟩ R₀
  exact ⟨R, (le_max_left _ _).trans_lt hR_gt,
    lt_of_mul_lt_mul_left (hle.trans_lt (hr hKε_lt_r hKε_pos.le)) annulusAvgConst_pos.le⟩

/-- Subsequential decay of $I_1$: there exists a sequence of radii $R_n > n + 1$ diverging to
$+\infty$ such that $I_1(v, R_n) \to 0$ as $n \to \infty$. -/
theorem exists_seq_tendsto_atTop_termI1_zero {v : Vec3 → Vec3} {ω : ℝ → ℝ}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) (hω : IsAdmissibleWeight ω)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) volume) :
    ∃ R : ℕ → ℝ, (∀ n : ℕ, (n : ℝ) + 1 < R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n ↦ termI1 v (R n)) atTop (𝓝 0) := by
  choose R hR_gt hR_lt using fun n : ℕ ↦
    forall_pos_exists_gt_termI1_lt hv hω hw (by positivity : 0 < ((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1)
  have hnat_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine ⟨R, hR_gt, tendsto_atTop_mono (fun n ↦ (hR_gt n).le) hnat_atTop, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp hnat_atTop)
    (fun n ↦ termI1_nonneg v (lt_trans (by positivity) (hR_gt n)).le) (fun n ↦ (hR_lt n).le)

/-- Joint subsequential convergence $(I_1(v, R_n), I_2(v, R_n)) \to (0, 0)$ along $R_n > n + 1$. -/
theorem exists_seq_tendsto_atTop_termI1_and_termI2_zero {v : Vec3 → Vec3} {ω : ℝ → ℝ}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) (hω : IsAdmissibleWeight ω)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) volume) :
    ∃ R : ℕ → ℝ, (∀ n : ℕ, (n : ℝ) + 1 < R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n ↦ termI1 v (R n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ termI2 v (R n)) atTop (𝓝 0) := by
  obtain ⟨R, hR_gt, hR_top, hI1⟩ := exists_seq_tendsto_atTop_termI1_zero hv hω hw
  exact ⟨R, hR_gt, hR_top, hI1, (tendsto_termI2_atTop_zero hv hω hw).comp hR_top⟩

/-- Non-vacuity witness: the smooth compactly supported nonzero solenoidal velocity field
`IncompressibleNavierStokes.solenoidalBump3D` satisfies `MemDotH1Vec3` and global weighted
$L^{9/2}$ integrability for every admissible weight $\omega$. -/
theorem integrable_solenoidalBump3D_weighted_l92 {ω : ℝ → ℝ} (hω : IsAdmissibleWeight ω) :
    IncompressibleNavierStokes.MemDotH1Vec3 IncompressibleNavierStokes.solenoidalBump3D ∧
      IncompressibleNavierStokes.solenoidalBump3D 0 ≠ 0 ∧
      Integrable (fun x ↦ ‖IncompressibleNavierStokes.solenoidalBump3D x‖ ^ (9 / 2 : ℝ) *
        ω ‖IncompressibleNavierStokes.solenoidalBump3D x‖) volume := by
  have hcont : Continuous (fun x ↦ ‖IncompressibleNavierStokes.solenoidalBump3D x‖ ^ (9 / 2 : ℝ)) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).comp
      IncompressibleNavierStokes.contDiff_solenoidalBump3D.continuous.norm
  have hsupp : HasCompactSupport
      (fun x ↦ ‖IncompressibleNavierStokes.solenoidalBump3D x‖ ^ (9 / 2 : ℝ)) :=
    IncompressibleNavierStokes.hasCompactSupport_solenoidalBump3D.norm.comp_left
      (g := fun t : ℝ ↦ t ^ (9 / 2 : ℝ)) (Real.zero_rpow (by norm_num : (9 / 2 : ℝ) ≠ 0))
  exact ⟨IncompressibleNavierStokes.memDotH1Vec3_solenoidalBump3D,
    IncompressibleNavierStokes.solenoidalBump3D_zero_ne_zero,
    (hω.integrable_weighted_of_integrable_rpow (by norm_num : (0 : ℝ) < 9 / 2)
      IncompressibleNavierStokes.contDiff_solenoidalBump3D.continuous.aestronglyMeasurable
      (hcont.integrable_of_hasCompactSupport hsupp)).1⟩

end Papers.arxiv_2609_06013
