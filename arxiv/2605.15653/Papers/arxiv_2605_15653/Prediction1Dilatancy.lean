module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Hamblin, Victor Calo, Klaus
   Regenauer-Lieb, "Thermodynamic Invariants of Coupled Channels: A Many-Channel
   Tolman-Ehrenfest Effect", arXiv:2605.15653 (v1), https://arxiv.org/abs/2605.15653v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15653.CouplingAndSylvester
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Prediction 1: Exact Cancellation and Case-2 Dilatancy Refutations

Formalizes the exact cancellation of $g_{V\sigma}$ in $(\log \zeta_V + \log \chi)'$, the true
level-set dilatancy identity $D = (\sigma / V)(\chi / \mathcal{A})$, and the Case-2 refutations of
Prediction 1 (`main.tex:216-223`, `eq:dil-ruppeiner`, SM S4) in both the exact decoupled and
coupled asymptotic regimes (including explicit verification of $\zeta_V \chi = \mathrm{const}$).
All results hold under standard Lean axioms only.

## Main declarations
- `Papers.arxiv_2605_15653.dilatancyRatio`: $D = -(dV/V)/(d\sigma/\sigma)$.
- `Papers.arxiv_2605_15653.omegaPullback_add_log_temp_cancellation`: Exact cancellation of
  $g_{01}$ in $(\log \zeta_V + \log \chi)'$.
- `Papers.arxiv_2605_15653.dilatancy_exact_levelSet`: True level-set dilatancy identity
  $D = (\sigma/V)(\chi/\mathcal{A})$.
- `Papers.arxiv_2605_15653.coupledQuadEntropyEps`,
  `Papers.arxiv_2605_15653.isConcaveEntropyOn_coupledQuadEntropyEps`: Coupled quadratic family.
- `Papers.arxiv_2605_15653.refute_prediction1_exact_decoupled`,
  `Papers.arxiv_2605_15653.refute_prediction1_asymptotic`: Case-2 refutations of Eq. (9).

## Source correspondence
- `main.tex:216-223`, SM S4: Prediction 1 (refuted and replaced by
  `dilatancy_exact_levelSet`).
-/

namespace Papers.arxiv_2605_15653

public section

noncomputable section

open Matrix
open scoped RealInnerProductSpace

/-- Granular dilatancy ratio $D = -(dV / V) / (d\sigma / \sigma)$ (`main.tex:218`, SM S4). -/
def dilatancyRatio (V σ dV dσ : ℝ) : ℝ :=
  -((dV / V) / (dσ / σ))

theorem dilatancyRatio_def :
    dilatancyRatio = fun V σ dV dσ ↦ -((dV / V) / (dσ / σ)) := by
  ext V σ dV dσ; rw [dilatancyRatio]

@[simp]
theorem dilatancyRatio_apply (V σ dV dσ : ℝ) :
    dilatancyRatio V σ dV dσ = -((dV / V) / (dσ / σ)) := by
  rw [dilatancyRatio]

/-- Exact analytic cancellation in $(\log \zeta_V + \log \chi)'$ along any $C^2$ surface and
differentiable path: the $g_{01}$ terms from $\gamma^* \omega_0$ and $-\beta_0' / \beta_0$ cancel
identically, leaving $(g_{00} / \beta_0)(V' + (\beta_1 / \beta_0)\sigma')$. -/
theorem omegaPullback_add_log_temp_cancellation
    {S : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ 2 S Ω) (hγΩ : γ t ∈ Ω)
    (hγ : DifferentiableAt ℝ γ t) (hβ0 : beta S 0 (γ t) ≠ 0) :
    omegaPullback S 0 γ t +
        (-(deriv (fun s ↦ beta S 0 (γ s)) t) / beta S 0 (γ t)) =
      ((ruppeinerMetric S (γ t) 0 0 * beta S 1 (γ t) -
          ruppeinerMetric S (γ t) 0 1 * beta S 0 (γ t)) / (beta S 0 (γ t)) ^ 2) *
          (deriv γ t) 1 +
        (-(-ruppeinerMetric S (γ t) 0 0 * (deriv γ t) 0 -
          ruppeinerMetric S (γ t) 0 1 * (deriv γ t) 1) / beta S 0 (γ t)) ∧
    omegaPullback S 0 γ t +
        (-(deriv (fun s ↦ beta S 0 (γ s)) t) / beta S 0 (γ t)) =
      (ruppeinerMetric S (γ t) 0 0 / beta S 0 (γ t)) *
        ((deriv γ t) 0 + (beta S 1 (γ t) / beta S 0 (γ t)) * (deriv γ t) 1) := by
  have hSt : ContDiffAt ℝ 2 S (γ t) := hS.contDiffAt (hΩ.mem_nhds hγΩ)
  have hpull : omegaPullback S 0 γ t =
      ((ruppeinerMetric S (γ t) 0 0 * beta S 1 (γ t) -
          ruppeinerMetric S (γ t) 0 1 * beta S 0 (γ t)) / (beta S 0 (γ t)) ^ 2) *
          (deriv γ t) 1 := by
    rw [omegaPullback_def, omegaOneForm_apply, Fin.sum_univ_two, omegaCoeff_self, zero_mul,
      zero_add, omegaCoeff_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]
  have hb_deriv : deriv (fun s ↦ beta S 0 (γ s)) t =
      -ruppeinerMetric S (γ t) 0 0 * (deriv γ t) 0 -
        ruppeinerMetric S (γ t) 0 1 * (deriv γ t) 1 := by
    have hb := (hasDerivAt_beta_comp hSt hγ.hasDerivAt 0).deriv
    rw [Fin.sum_univ_two] at hb; linarith
  refine ⟨by rw [hpull, hb_deriv], ?_⟩
  rw [hpull, hb_deriv]; field_simp; ring

/-- Sound level-set dilatancy theorem replacing Prediction 1 (`main.tex:216-223`, SM S4):
along any level-set curve $(S \circ \gamma)'(t) = 0$ of a $C^2$ two-channel surface,
(a) the $g_{01}$ terms cancel identically in $(\log \zeta_V + \log \chi)'$,
(b) $V' / \sigma' = -\chi / \mathcal{A}$ (independent of $g_{01}/g_{00}$), and
(c) $D = (\sigma / V)(\chi / \mathcal{A})$. -/
theorem dilatancy_exact_levelSet
    {S : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ 2 S Ω) (hγΩ : γ t ∈ Ω)
    (hγ : DifferentiableAt ℝ γ t) (hlevel : HasDerivAt (fun s ↦ S (γ s)) 0 t)
    (hβ0 : beta S 0 (γ t) ≠ 0) (hβ1 : beta S 1 (γ t) ≠ 0)
    (hV : γ t 0 ≠ 0) (hσ : γ t 1 ≠ 0) (hdσ : (deriv γ t) 1 ≠ 0) :
    ((ruppeinerMetric S (γ t) 0 0 * beta S 1 (γ t) -
        ruppeinerMetric S (γ t) 0 1 * beta S 0 (γ t)) / (beta S 0 (γ t)) ^ 2) *
        (deriv γ t) 1 +
      (-(-ruppeinerMetric S (γ t) 0 0 * (deriv γ t) 0 -
        ruppeinerMetric S (γ t) 0 1 * (deriv γ t) 1) / beta S 0 (γ t)) =
      (ruppeinerMetric S (γ t) 0 0 / beta S 0 (γ t)) *
        ((deriv γ t) 0 + (beta S 1 (γ t) / beta S 0 (γ t)) * (deriv γ t) 1) ∧
    (deriv γ t) 0 / (deriv γ t) 1 = -(temp S 0 (γ t) / temp S 1 (γ t)) ∧
    dilatancyRatio (γ t 0) (γ t 1) ((deriv γ t) 0) ((deriv γ t) 1) =
      (γ t 1 / γ t 0) * (temp S 0 (γ t) / temp S 1 (γ t)) := by
  have hcancel := omegaPullback_add_log_temp_cancellation hΩ hS hγΩ hγ hβ0
  have hSt : DifferentiableAt ℝ S (γ t) :=
    (hS.contDiffAt (hΩ.mem_nhds hγΩ)).differentiableAt (by norm_num)
  have hsum : beta S 0 (γ t) * (deriv γ t) 0 + beta S 1 (γ t) * (deriv γ t) 1 = 0 := by
    simpa [Fin.sum_univ_two] using (hasDerivAt_entropy_comp hSt hγ.hasDerivAt).unique hlevel
  have hT1 : temp S 1 (γ t) ≠ 0 := by rw [temp_def]; exact inv_ne_zero hβ1
  have hslope : (deriv γ t) 0 / (deriv γ t) 1 = -(temp S 0 (γ t) / temp S 1 (γ t)) := by
    have hmul : ((deriv γ t) 0 / (deriv γ t) 1) * temp S 1 (γ t) = -temp S 0 (γ t) := by
      rw [temp_def, temp_def]; field_simp [hβ0, hβ1, hdσ]; linarith
    rw [← neg_div]; exact (eq_div_iff hT1).mpr hmul
  refine ⟨hcancel.1.symm.trans hcancel.2, hslope, ?_⟩
  rw [dilatancyRatio_apply]
  have hr : -(((deriv γ t) 0 / γ t 0) / ((deriv γ t) 1 / γ t 1)) =
      -(γ t 1 / γ t 0) * ((deriv γ t) 0 / (deriv γ t) 1) := by field_simp
  rw [hr, hslope]; ring

/-- Coupled quadratic entropy family
$S_\varepsilon(q_0, q_1) = 10 q_0 + 10 q_1 - q_0^2 - q_1^2 + \varepsilon q_0 q_1$
used to test the exact and asymptotic regimes of Prediction 1 (`eq:dil-ruppeiner`). -/
def coupledQuadEntropyEps (ε : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  10 * q 0 + 10 * q 1 - (q 0) ^ 2 - (q 1) ^ 2 + ε * q 0 * q 1

theorem coupledQuadEntropyEps_def (ε : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    coupledQuadEntropyEps ε q =
      10 * q 0 + 10 * q 1 - (q 0) ^ 2 - (q 1) ^ 2 + ε * q 0 * q 1 := by
  rw [coupledQuadEntropyEps]

private lemma coupledQuadEntropyEps_eq_quad (ε : ℝ) :
    coupledQuadEntropyEps ε = quadEntropy 10 10 1 1 ε := by
  ext q; simp [coupledQuadEntropyEps_def, quadEntropy_def]

@[simp]
theorem beta_coupledQuadEntropyEps_zero (ε : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    beta (coupledQuadEntropyEps ε) 0 q = 10 - 2 * q 0 + ε * q 1 := by
  rw [coupledQuadEntropyEps_eq_quad, quadEntropy_beta_zero]; ring

@[simp]
theorem beta_coupledQuadEntropyEps_one (ε : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    beta (coupledQuadEntropyEps ε) 1 q = 10 - 2 * q 1 + ε * q 0 := by
  rw [coupledQuadEntropyEps_eq_quad, quadEntropy_beta_one]; ring

theorem ruppeinerMetric_coupledQuadEntropyEps (ε : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    ruppeinerMetric (coupledQuadEntropyEps ε) q = Matrix.of ![![2, -ε], ![-ε, 2]] := by
  rw [coupledQuadEntropyEps_eq_quad, quadEntropy_ruppeinerMetric]; simp

/-- `coupledQuadEntropyEps ε` satisfies `IsConcaveEntropyOn` on `Metric.ball 0 1` for every
coupling parameter `|ε| ≤ 1`. -/
theorem isConcaveEntropyOn_coupledQuadEntropyEps {ε : ℝ} (hε : |ε| ≤ 1) :
    IsConcaveEntropyOn (coupledQuadEntropyEps ε) (Metric.ball 0 1) := by
  rw [isConcaveEntropyOn_iff, coupledQuadEntropyEps_eq_quad]
  refine ⟨Metric.isOpen_ball, (quadEntropy_contDiff 10 10 1 1 ε).contDiffOn, fun q hq ↦ ⟨?_, ?_⟩⟩
  · have hb0 := abs_lt.mp (ball_coord_abs_lt hq 0)
    have hb1 := abs_lt.mp (ball_coord_abs_lt hq 1)
    have hmul0 : |ε * q 1| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg ε, abs_nonneg (q 1), ball_coord_abs_lt hq 1]
    have hmul1 : |ε * q 0| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg ε, abs_nonneg (q 0), ball_coord_abs_lt hq 0]
    intro i; fin_cases i <;> dsimp
    · rw [quadEntropy_beta_zero]; linarith [hb0.2, (abs_le.mp hmul0).1]
    · rw [quadEntropy_beta_one]; linarith [hb1.2, (abs_le.mp hmul1).1]
  · rw [quadEntropy_ruppeinerMetric]
    have hsym : (Matrix.of ![![2 * (1 : ℝ), -ε], ![-ε, 2 * 1]]).IsSymm := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [posDef_twoByTwo_iff hsym]
    have hdet : (Matrix.of ![![2 * (1 : ℝ), -ε], ![-ε, 2 * 1]]).det = 4 - ε ^ 2 := by
      rw [Matrix.det_fin_two]; simp; ring
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith [abs_le.mp hε]
    rw [hdet]; norm_num; linarith

private def ellipseCenter (ε : ℝ) : ℝ := 10 / (2 - ε)
private def ellipseR1 (ε : ℝ) : ℝ := 1 / 4 - ellipseCenter ε
private def ellipseR2 (ε : ℝ) : ℝ := ellipseR1 ε * Real.sqrt ((2 - ε) / (2 + ε))

private def ellipseLevelCurve (ε s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  trigCurve (ellipseCenter ε) (ellipseR1 ε) (ellipseR2 ε)
    (ellipseCenter ε) (ellipseR1 ε) (-ellipseR2 ε) s

private lemma ellipseLevelCurve_entropy_const {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (s : ℝ) :
    coupledQuadEntropyEps ε (ellipseLevelCurve ε s) =
      coupledQuadEntropyEps ε (ellipseLevelCurve ε 0) := by
  have hc0 : (2 - ε) * ellipseCenter ε = 10 := by
    rw [ellipseCenter]; have hne : 2 - ε ≠ 0 := by linarith
    field_simp [hne]
  have hr2sq : (2 + ε) * (ellipseR2 ε) ^ 2 = (2 - ε) * (ellipseR1 ε) ^ 2 := by
    rw [ellipseR2, mul_pow, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
    have hne : 2 + ε ≠ 0 := by linarith
    field_simp [hne]
  have hval : ∀ u : ℝ, coupledQuadEntropyEps ε (ellipseLevelCurve ε u) =
      (20 * ellipseCenter ε - 2 * (ellipseCenter ε) ^ 2 + ε * (ellipseCenter ε) ^ 2) -
        (2 - ε) * (ellipseR1 ε) ^ 2 := by
    intro u
    rw [coupledQuadEntropyEps_def, ellipseLevelCurve, trigCurve_apply_zero, trigCurve_apply_one]
    have hlin : 10 - 2 * ellipseCenter ε + ε * ellipseCenter ε = 0 := by linarith
    have htrig : (Real.cos u) ^ 2 + (Real.sin u) ^ 2 = 1 := Real.cos_sq_add_sin_sq u
    calc
      10 * (ellipseCenter ε + ellipseR1 ε * Real.cos u + ellipseR2 ε * Real.sin u) +
          10 * (ellipseCenter ε + ellipseR1 ε * Real.cos u + -ellipseR2 ε * Real.sin u) -
          (ellipseCenter ε + ellipseR1 ε * Real.cos u + ellipseR2 ε * Real.sin u) ^ 2 -
          (ellipseCenter ε + ellipseR1 ε * Real.cos u + -ellipseR2 ε * Real.sin u) ^ 2 +
          ε * (ellipseCenter ε + ellipseR1 ε * Real.cos u + ellipseR2 ε * Real.sin u) *
            (ellipseCenter ε + ellipseR1 ε * Real.cos u + -ellipseR2 ε * Real.sin u)
        = (20 * ellipseCenter ε - 2 * (ellipseCenter ε) ^ 2 + ε * (ellipseCenter ε) ^ 2) +
            2 * ellipseR1 ε * Real.cos u * (10 - 2 * ellipseCenter ε + ε * ellipseCenter ε) -
            (2 - ε) * (ellipseR1 ε) ^ 2 * (Real.cos u) ^ 2 -
            (2 + ε) * (ellipseR2 ε) ^ 2 * (Real.sin u) ^ 2 := by ring
      _ = (20 * ellipseCenter ε - 2 * (ellipseCenter ε) ^ 2 + ε * (ellipseCenter ε) ^ 2) -
            (2 - ε) * (ellipseR1 ε) ^ 2 * ((Real.cos u) ^ 2 + (Real.sin u) ^ 2) := by
          rw [hlin, hr2sq]; ring
      _ = (20 * ellipseCenter ε - 2 * (ellipseCenter ε) ^ 2 + ε * (ellipseCenter ε) ^ 2) -
            (2 - ε) * (ellipseR1 ε) ^ 2 := by rw [htrig, mul_one]
  rw [hval s, hval 0]

private lemma ellipseLevelCurve_mem_ball {ε s : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hs : s ∈ Set.Icc (-1 / 100 : ℝ) (1 / 100)) :
    ellipseLevelCurve ε s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hc0_lo : 5 ≤ ellipseCenter ε := by rw [ellipseCenter, le_div_iff₀ (by linarith)]; linarith
  have hc0_hi : ellipseCenter ε ≤ 20 / 3 := by
    rw [ellipseCenter, div_le_iff₀ (by linarith)]; linarith
  have hr1_abs : |ellipseR1 ε| ≤ 7 := by rw [ellipseR1, abs_le]; constructor <;> linarith
  have hsqrt_le : Real.sqrt ((2 - ε) / (2 + ε)) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have hr2_abs : |ellipseR2 ε| ≤ 7 := by
    rw [ellipseR2, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [abs_nonneg (ellipseR1 ε)]
  have hcos_abs : |Real.cos s - 1| ≤ 1 / 20000 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one s))]
    have hssq : s ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith [hs.1, hs.2]
    linarith [one_sub_cos_le_half_sq s]
  have hsin_abs : |Real.sin s| ≤ 1 / 100 :=
    (Real.abs_sin_le_abs).trans (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
  have h0_diff : |ellipseLevelCurve ε s 0 - 1 / 4| ≤ 1 / 10 := by
    have h0_eq : ellipseLevelCurve ε s 0 - 1 / 4 =
        ellipseR1 ε * (Real.cos s - 1) + ellipseR2 ε * Real.sin s := by
      rw [ellipseLevelCurve, trigCurve_apply_zero, ellipseR1]; ring
    rw [h0_eq]
    have hle := abs_lin_comb_le hr1_abs hr2_abs hcos_abs hsin_abs
    linarith
  have h1_diff : |ellipseLevelCurve ε s 1 - 1 / 4| ≤ 1 / 10 := by
    have h1_eq : ellipseLevelCurve ε s 1 - 1 / 4 =
        ellipseR1 ε * (Real.cos s - 1) + (-ellipseR2 ε) * Real.sin s := by
      rw [ellipseLevelCurve, trigCurve_apply_one, ellipseR1]; ring
    rw [h1_eq]
    have hneg_r2 : |-ellipseR2 ε| ≤ 7 := by rw [abs_neg]; exact hr2_abs
    have hle := abs_lin_comb_le hr1_abs hneg_r2 hcos_abs hsin_abs
    linarith
  have h0_b : |ellipseLevelCurve ε s 0| ≤ 7 / 20 := by
    have := abs_le.mp h0_diff; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1_b : |ellipseLevelCurve ε s 1| ≤ 7 / 20 := by
    have := abs_le.mp h1_diff; exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact norm_sq_lt_of_abs_le h0_b h1_b (by norm_num) zero_le_one

private lemma ellipseLevelCurve_at_zero_props {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    ellipseLevelCurve ε 0 0 = 1 / 4 ∧ ellipseLevelCurve ε 0 1 = 1 / 4 ∧
    (deriv (ellipseLevelCurve ε) 0) 1 ≠ 0 ∧
    dilatancyRatio (ellipseLevelCurve ε 0 0) (ellipseLevelCurve ε 0 1)
      ((deriv (ellipseLevelCurve ε) 0) 0) ((deriv (ellipseLevelCurve ε) 0) 1) = 1 ∧
    temp (coupledQuadEntropyEps ε) 0 (ellipseLevelCurve ε 0) /
      temp (coupledQuadEntropyEps ε) 1 (ellipseLevelCurve ε 0) = 1 := by
  have hc0_lo : 5 ≤ ellipseCenter ε := by rw [ellipseCenter, le_div_iff₀ (by linarith)]; linarith
  have hr1_neg : ellipseR1 ε < 0 := by rw [ellipseR1]; linarith
  have hsqrt_pos : 0 < Real.sqrt ((2 - ε) / (2 + ε)) :=
    Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  have hr2_ne : ellipseR2 ε ≠ 0 := by rw [ellipseR2]; exact mul_ne_zero hr1_neg.ne hsqrt_pos.ne'
  have hq0 : ellipseLevelCurve ε 0 0 = 1 / 4 := by
    rw [ellipseLevelCurve, trigCurve_apply_zero, ellipseR1]; simp
  have hq1 : ellipseLevelCurve ε 0 1 = 1 / 4 := by
    rw [ellipseLevelCurve, trigCurve_apply_one, ellipseR1]; simp
  have hd0 : (deriv (ellipseLevelCurve ε) 0) 0 = ellipseR2 ε := by
    change (deriv (trigCurve (ellipseCenter ε) (ellipseR1 ε) (ellipseR2 ε)
      (ellipseCenter ε) (ellipseR1 ε) (-ellipseR2 ε)) 0) 0 = ellipseR2 ε
    rw [(trigCurve_hasDerivAt _ _ _ _ _ _ 0).deriv]; simp
  have hd1 : (deriv (ellipseLevelCurve ε) 0) 1 = -ellipseR2 ε := by
    change (deriv (trigCurve (ellipseCenter ε) (ellipseR1 ε) (ellipseR2 ε)
      (ellipseCenter ε) (ellipseR1 ε) (-ellipseR2 ε)) 0) 1 = -ellipseR2 ε
    rw [(trigCurve_hasDerivAt _ _ _ _ _ _ 0).deriv]; simp
  have hd1_ne : (deriv (ellipseLevelCurve ε) 0) 1 ≠ 0 := by rw [hd1]; exact neg_ne_zero.mpr hr2_ne
  have hD : dilatancyRatio (ellipseLevelCurve ε 0 0) (ellipseLevelCurve ε 0 1)
      ((deriv (ellipseLevelCurve ε) 0) 0) ((deriv (ellipseLevelCurve ε) 0) 1) = 1 := by
    rw [dilatancyRatio_apply, hq0, hq1, hd0, hd1]; field_simp [hr2_ne]
  have hT : temp (coupledQuadEntropyEps ε) 0 (ellipseLevelCurve ε 0) /
      temp (coupledQuadEntropyEps ε) 1 (ellipseLevelCurve ε 0) = 1 := by
    rw [temp_def, temp_def, beta_coupledQuadEntropyEps_zero, beta_coupledQuadEntropyEps_one,
      hq0, hq1]
    have hpos : 10 - 2 * (1 / 4 : ℝ) + ε * (1 / 4 : ℝ) ≠ 0 := by linarith
    field_simp [hpos]
  exact ⟨hq0, hq1, hd1_ne, hD, hT⟩

/-- Explicit decoupled counterexample witness for Prediction 1 on `decoupledQuadEntropy`:
along a non-trivial level-set arc in `Metric.ball 0 1` maintaining both $S = \mathrm{const}$ and
$\zeta_0 T_0 = \mathrm{const}$ with $V > 0$, $\sigma > 0$, $\sigma' \neq 0$, `dilatancyRatio` is
$1 \neq 0 = (g_{01}/g_{00})(\chi/\mathcal{A})$. -/
theorem prediction1_exact_decoupled_witness :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b t : ℝ),
      IsConcaveEntropyOn decoupledQuadEntropy Ω ∧
      (∀ q ∈ Ω, ruppeinerMetric decoupledQuadEntropy q 0 1 = 0) ∧
      a < b ∧ t ∈ Set.Icc a b ∧
      (∀ s ∈ Set.Icc a b, γ s ∈ Ω) ∧
      (∀ s ∈ Set.Icc a b, DifferentiableAt ℝ γ s) ∧
      ContinuousOn (deriv γ) (Set.Icc a b) ∧
      (∀ s ∈ Set.Icc a b, HasDerivAt (fun u ↦ decoupledQuadEntropy (γ u)) 0 s) ∧
      (∀ s ∈ Set.Icc a b,
        zetaAlongPath decoupledQuadEntropy 0 1 γ a s * temp decoupledQuadEntropy 0 (γ s) =
          temp decoupledQuadEntropy 0 (γ a)) ∧
      0 < γ t 0 ∧ 0 < γ t 1 ∧ (deriv γ t) 1 ≠ 0 ∧
      dilatancyRatio (γ t 0) (γ t 1) ((deriv γ t) 0) ((deriv γ t) 1) ≠
        (ruppeinerMetric decoupledQuadEntropy (γ t) 0 1 /
          ruppeinerMetric decoupledQuadEntropy (γ t) 0 0) *
          (temp decoupledQuadEntropy 0 (γ t) / temp decoupledQuadEntropy 1 (γ t)) := by
  have hS_eq : coupledQuadEntropyEps 0 = decoupledQuadEntropy := by
    ext q; rw [coupledQuadEntropyEps_def, decoupledQuadEntropy_def]; ring
  have hlev : ∀ s ∈ Set.Icc (-1 / 100 : ℝ) (1 / 100),
      HasDerivAt (fun u ↦ decoupledQuadEntropy (ellipseLevelCurve 0 u)) 0 s := by
    intro s _
    have hc : (fun u ↦ decoupledQuadEntropy (ellipseLevelCurve 0 u)) =
        fun _ ↦ coupledQuadEntropyEps 0 (ellipseLevelCurve 0 0) := by
      ext u; rw [← hS_eq]; exact ellipseLevelCurve_entropy_const le_rfl (by norm_num) u
    rw [hc]; exact hasDerivAt_const s _
  have hmcte : ∀ s ∈ Set.Icc (-1 / 100 : ℝ) (1 / 100),
      zetaAlongPath decoupledQuadEntropy 0 1 (ellipseLevelCurve 0) (-1 / 100) s *
          temp decoupledQuadEntropy 0 (ellipseLevelCurve 0 s) =
        temp decoupledQuadEntropy 0 (ellipseLevelCurve 0 (-1 / 100)) := by
    intro s hs
    have hsub : Set.uIcc (-1 / 100 : ℝ) s ⊆ Set.Icc (-1 / 100) (1 / 100) := by
      intro u hu
      rw [Set.uIcc_of_le hs.1] at hu
      exact ⟨hu.1, hu.2.trans hs.2⟩
    simpa [one_mul] using mcte_invariant_on_levelSet isConcaveEntropyOn_decoupledQuadEntropy
      (fun u hu ↦ ellipseLevelCurve_mem_ball le_rfl (by norm_num) (hsub hu))
      (fun u _ ↦ (trigCurve_hasDerivAt _ _ _ _ _ _ u).differentiableAt)
      (trigCurve_contDeriv _ _ _ _ _ _).continuousOn
      (fun u hu ↦ hlev u (hsub hu)) (i := 0) (lam := 1)
  have h0 := ellipseLevelCurve_at_zero_props le_rfl (by norm_num)
  refine ⟨Metric.ball 0 1, ellipseLevelCurve 0, -1 / 100, 1 / 100, 0,
    isConcaveEntropyOn_decoupledQuadEntropy, fun q _ ↦ ?_, by norm_num, ⟨by norm_num, by norm_num⟩,
    fun s hs ↦ ellipseLevelCurve_mem_ball le_rfl (by norm_num) hs,
    fun s _ ↦ (trigCurve_hasDerivAt _ _ _ _ _ _ s).differentiableAt,
    (trigCurve_contDeriv _ _ _ _ _ _).continuousOn, hlev, hmcte,
    by linarith [h0.1], by linarith [h0.2.1], h0.2.2.1, ?_⟩
  · rw [ruppeinerMetric_decoupledQuadEntropy,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]
  · rw [h0.2.2.2.1, ruppeinerMetric_decoupledQuadEntropy]; simp

/-- Case-2 refutation of Prediction 1 in the decoupled case (`main.tex:216-223`,
`eq:dil-ruppeiner`): on `decoupledQuadEntropy` ($g_{01} = 0$), along a non-trivial level-set arc
maintaining $\zeta_0 T_0 = \mathrm{const}$ with $V > 0$, $\sigma > 0$, $\sigma' \neq 0$, the
dilatancy ratio is $D = 1 \neq 0 = (g_{01}/g_{00})(\chi/\mathcal{A})$. -/
theorem refute_prediction1_exact_decoupled :
    ¬ (∀ (S : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
        (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b t : ℝ),
        IsConcaveEntropyOn S Ω →
        (∀ q ∈ Ω, ruppeinerMetric S q 0 1 = 0) →
        a < b → t ∈ Set.Icc a b →
        (∀ s ∈ Set.Icc a b, γ s ∈ Ω) →
        (∀ s ∈ Set.Icc a b, DifferentiableAt ℝ γ s) →
        ContinuousOn (deriv γ) (Set.Icc a b) →
        (∀ s ∈ Set.Icc a b, HasDerivAt (fun u ↦ S (γ u)) 0 s) →
        (∀ s ∈ Set.Icc a b, zetaAlongPath S 0 1 γ a s * temp S 0 (γ s) = temp S 0 (γ a)) →
        0 < γ t 0 → 0 < γ t 1 → (deriv γ t) 1 ≠ 0 →
        dilatancyRatio (γ t 0) (γ t 1) ((deriv γ t) 0) ((deriv γ t) 1) =
          (ruppeinerMetric S (γ t) 0 1 / ruppeinerMetric S (γ t) 0 0) *
            (temp S 0 (γ t) / temp S 1 (γ t))) := by
  intro h
  obtain ⟨Ω, γ, a, b, t, hS, h01, hab, ht, hγΩ, hγd, hγc, hlev, hmcte, hV, hσ, hdσ, hne⟩ :=
    prediction1_exact_decoupled_witness
  exact hne (h decoupledQuadEntropy Ω γ a b t hS h01 hab ht hγΩ hγd hγc hlev hmcte hV hσ hdσ)

/-- Coupled asymptotic counterexample witness for Prediction 1 (`eq:dil-ruppeiner`): for every
big-O constant `C : ℝ` and threshold `δ > 0`, there is a coupled concave entropy surface
$S_\varepsilon$ on `Metric.ball 0 1` and a level-set arc maintaining $\zeta_0 T_0 = \mathrm{const}$
with $0 < |g_{01}/g_{00}| < \delta$, $V > 0$, $\sigma > 0$, $\sigma' \neq 0$, yet
$|D - (g_{01}/g_{00})(\chi/\mathcal{A})| > C (g_{01}/g_{00})^2$. -/
theorem prediction1_asymptotic_witness (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b t : ℝ),
      IsConcaveEntropyOn S Ω ∧
      a < b ∧ t ∈ Set.Icc a b ∧
      (∀ s ∈ Set.Icc a b, γ s ∈ Ω) ∧
      (∀ s ∈ Set.Icc a b, DifferentiableAt ℝ γ s) ∧
      ContinuousOn (deriv γ) (Set.Icc a b) ∧
      (∀ s ∈ Set.Icc a b, HasDerivAt (fun u ↦ S (γ u)) 0 s) ∧
      (∀ s ∈ Set.Icc a b, zetaAlongPath S 0 1 γ a s * temp S 0 (γ s) = temp S 0 (γ a)) ∧
      0 < γ t 0 ∧ 0 < γ t 1 ∧ (deriv γ t) 1 ≠ 0 ∧
      0 < |ruppeinerMetric S (γ t) 0 1 / ruppeinerMetric S (γ t) 0 0| ∧
      |ruppeinerMetric S (γ t) 0 1 / ruppeinerMetric S (γ t) 0 0| < δ ∧
      C * (ruppeinerMetric S (γ t) 0 1 / ruppeinerMetric S (γ t) 0 0) ^ 2 <
        |dilatancyRatio (γ t 0) (γ t 1) ((deriv γ t) 0) ((deriv γ t) 1) -
          (ruppeinerMetric S (γ t) 0 1 / ruppeinerMetric S (γ t) 0 0) *
            (temp S 0 (γ t) / temp S 1 (γ t))| := by
  let ε : ℝ := min (1 / 2) (min δ (1 / (|C| + 1)))
  have hε_pos : 0 < ε :=
    lt_min (by norm_num) (lt_min hδ (one_div_pos.mpr (by linarith [abs_nonneg C])))
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_δ : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_C : ε ≤ 1 / (|C| + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hS : IsConcaveEntropyOn (coupledQuadEntropyEps ε) (Metric.ball 0 1) :=
    isConcaveEntropyOn_coupledQuadEntropyEps (by rw [abs_of_pos hε_pos]; linarith)
  have hlev : ∀ s ∈ Set.Icc (-1 / 100 : ℝ) (1 / 100),
      HasDerivAt (fun u ↦ coupledQuadEntropyEps ε (ellipseLevelCurve ε u)) 0 s := by
    intro s _
    have hc : (fun u ↦ coupledQuadEntropyEps ε (ellipseLevelCurve ε u)) =
        fun _ ↦ coupledQuadEntropyEps ε (ellipseLevelCurve ε 0) := by
      ext u; exact ellipseLevelCurve_entropy_const hε_pos.le hε_le_half u
    rw [hc]; exact hasDerivAt_const s _
  have hmcte : ∀ s ∈ Set.Icc (-1 / 100 : ℝ) (1 / 100),
      zetaAlongPath (coupledQuadEntropyEps ε) 0 1 (ellipseLevelCurve ε) (-1 / 100) s *
          temp (coupledQuadEntropyEps ε) 0 (ellipseLevelCurve ε s) =
        temp (coupledQuadEntropyEps ε) 0 (ellipseLevelCurve ε (-1 / 100)) := by
    intro s hs
    have hsub : Set.uIcc (-1 / 100 : ℝ) s ⊆ Set.Icc (-1 / 100) (1 / 100) := by
      intro u hu
      rw [Set.uIcc_of_le hs.1] at hu
      exact ⟨hu.1, hu.2.trans hs.2⟩
    simpa [one_mul] using mcte_invariant_on_levelSet hS
      (fun u hu ↦ ellipseLevelCurve_mem_ball hε_pos.le hε_le_half (hsub hu))
      (fun u _ ↦ (trigCurve_hasDerivAt _ _ _ _ _ _ u).differentiableAt)
      (trigCurve_contDeriv _ _ _ _ _ _).continuousOn
      (fun u hu ↦ hlev u (hsub hu)) (i := 0) (lam := 1)
  have h0 := ellipseLevelCurve_at_zero_props hε_pos.le hε_le_half
  have hratio : ruppeinerMetric (coupledQuadEntropyEps ε) (ellipseLevelCurve ε 0) 0 1 /
      ruppeinerMetric (coupledQuadEntropyEps ε) (ellipseLevelCurve ε 0) 0 0 = -ε / 2 := by
    rw [ruppeinerMetric_coupledQuadEntropyEps]; simp [div_eq_mul_inv]
  have habs_ratio : |ruppeinerMetric (coupledQuadEntropyEps ε) (ellipseLevelCurve ε 0) 0 1 /
      ruppeinerMetric (coupledQuadEntropyEps ε) (ellipseLevelCurve ε 0) 0 0| = ε / 2 := by
    rw [hratio, abs_div, abs_neg, abs_of_pos hε_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine ⟨coupledQuadEntropyEps ε, Metric.ball 0 1, ellipseLevelCurve ε,
    -1 / 100, 1 / 100, 0, hS, by norm_num, ⟨by norm_num, by norm_num⟩,
    fun s hs ↦ ellipseLevelCurve_mem_ball hε_pos.le hε_le_half hs,
    fun s _ ↦ (trigCurve_hasDerivAt _ _ _ _ _ _ s).differentiableAt,
    (trigCurve_contDeriv _ _ _ _ _ _).continuousOn, hlev, hmcte,
    by linarith [h0.1], by linarith [h0.2.1], h0.2.2.1, ?_, ?_, ?_⟩
  · rw [habs_ratio]; linarith
  · rw [habs_ratio]; linarith
  · rw [h0.2.2.2.1, h0.2.2.2.2, hratio, mul_one]
    have hdiff : (1 : ℝ) - -ε / 2 = 1 + ε / 2 := by ring
    rw [hdiff, abs_of_pos (by linarith)]
    have hCε : |C| * ε ≤ 1 := by
      have h1 : |C| * ε ≤ |C| * (1 / (|C| + 1)) :=
        mul_le_mul_of_nonneg_left hε_le_C (abs_nonneg C)
      have h2 : |C| * (1 / (|C| + 1)) < 1 := by
        rw [mul_one_div, div_lt_one (by linarith [abs_nonneg C])]; linarith
      linarith
    have hRHS : C * (-ε / 2) ^ 2 ≤ 1 / 8 := by
      calc C * (-ε / 2) ^ 2 ≤ |C| * (ε ^ 2 / 4) := by
            have heq : (-ε / 2) ^ 2 = ε ^ 2 / 4 := by ring
            rw [heq]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ = (|C| * ε) * (ε / 4) := by ring
        _ ≤ 1 * ((1 / 2) / 4) := by gcongr
        _ = 1 / 8 := by norm_num
    linarith

/-- Case-2 refutation of Prediction 1 (`main.tex:216-223`, `eq:dil-ruppeiner`, SM S4):
no constant `C` and threshold `δ > 0` make the asymptotic estimate
$|D - (g_{01}/g_{00})(\chi/\mathcal{A})| \le C (g_{01}/g_{00})^2$ valid for all coupled
concave entropy level-set arcs maintaining $\zeta_0 T_0 = \mathrm{const}$. -/
theorem refute_prediction1_asymptotic :
    ¬ (∃ (C δ : ℝ), 0 < δ ∧
      ∀ (S : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
        (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b t : ℝ),
        IsConcaveEntropyOn S Ω →
        a < b → t ∈ Set.Icc a b →
        (∀ s ∈ Set.Icc a b, γ s ∈ Ω) →
        (∀ s ∈ Set.Icc a b, DifferentiableAt ℝ γ s) →
        ContinuousOn (deriv γ) (Set.Icc a b) →
        (∀ s ∈ Set.Icc a b, HasDerivAt (fun u ↦ S (γ u)) 0 s) →
        (∀ s ∈ Set.Icc a b, zetaAlongPath S 0 1 γ a s * temp S 0 (γ s) = temp S 0 (γ a)) →
        0 < γ t 0 → 0 < γ t 1 → (deriv γ t) 1 ≠ 0 →
        0 < |ruppeinerMetric S (γ t) 0 1 / ruppeinerMetric S (γ t) 0 0| →
        |ruppeinerMetric S (γ t) 0 1 / ruppeinerMetric S (γ t) 0 0| < δ →
        |dilatancyRatio (γ t 0) (γ t 1) ((deriv γ t) 0) ((deriv γ t) 1) -
            (ruppeinerMetric S (γ t) 0 1 / ruppeinerMetric S (γ t) 0 0) *
              (temp S 0 (γ t) / temp S 1 (γ t))| ≤
          C * (ruppeinerMetric S (γ t) 0 1 / ruppeinerMetric S (γ t) 0 0) ^ 2) := by
  rintro ⟨C, δ, hδ, h⟩
  obtain ⟨S, Ω, γ, a, b, t, hS, hab, ht, hγΩ, hγd, hγc, hlev, hmcte, hV, hσ, hdσ,
    hgt0, hltδ, hfail⟩ := prediction1_asymptotic_witness C hδ
  linarith [h S Ω γ a b t hS hab ht hγΩ hγd hγc hlev hmcte hV hσ hdσ hgt0 hltδ]

end

end

end Papers.arxiv_2605_15653
