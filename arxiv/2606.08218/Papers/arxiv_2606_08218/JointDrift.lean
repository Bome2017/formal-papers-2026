module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kozdoba, Shie Mannor, "How Deep Are
   Deep GPs, Really? A Sharp Threshold and a Non-Gaussian Limit for Compositional GPs",
   arXiv:2606.08218 (v1), https://arxiv.org/abs/2606.08218. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import Papers.arxiv_2606_08218.ScalarChain

import Mathlib.Topology.Instances.Matrix
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Topology.Constructions.Pi

/-!
# Marginal Reduction, Lyapunov Drifts, and Minorization for the Joint Pairwise-Distance Chain

Multi-point Lyapunov drift and Doeblin minorization estimates for Part I of
`thm:sync_Z_convergence` in Mark Kozdoba and Shie Mannor, *How Deep Are Deep GPs, Really? A Sharp
Threshold and a Non-Gaussian Limit for Compositional GPs* (`arXiv:2606.08218v1`):

* **Per-pair marginal reduction**: `pairProj`, `jointDistKernel_map_pairProj`,
  `jointDistKernel_map_logPair`.
* **Quadratic sum-of-squared-logs drift**: `logChiSqVar`, `quadDriftFn`, `quadSumLyapunov`,
  `integral_sq_logChainKernel`, `bddAbove_range_quadDriftFn`, `jointDistKernel_quad_drift`.
* **Geometric tent drift**: `jointTentWeight`, `jointDistKernel_tent_drift_exists`.
* **Compact sublevels and minorization**: `isCompact_pair_log_box`,
  `continuous_jointCovMatrix_inv`, `jointDistKernel_minorized_on_sublevel`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix Kronecker RealInnerProductSpace Topology

namespace Papers.arxiv_2606_08218

/-! ### 1. Per-Pair Marginal Reduction of `jointDistKernel` -/

/-- Projection from `RealizableSqDist n d` to a single positive pairwise squared distance
`PosReal = (0, ∞)`. -/
def pairProj (n d : ℕ) (p : PairIdx n) (u : RealizableSqDist n d) : PosReal :=
  ⟨u.1 p, realizableSqDist_pos u p⟩

theorem pairProj_def (n d : ℕ) (p : PairIdx n) :
    pairProj n d p = fun u ↦ ⟨u.1 p, realizableSqDist_pos u p⟩ := by rfl

@[simp]
theorem pairProj_coe (n d : ℕ) (p : PairIdx n) (u : RealizableSqDist n d) :
    (pairProj n d p u).1 = u.1 p := by rfl

theorem continuous_pairProj (n d : ℕ) (p : PairIdx n) : Continuous (pairProj n d p) :=
  ((continuous_apply p).comp continuous_subtype_val).subtype_mk _

theorem measurable_pairProj (n d : ℕ) (p : PairIdx n) : Measurable (pairProj n d p) :=
  (continuous_pairProj n d p).measurable

/-- Each pairwise squared-distance coordinate marginal of `jointDistKernel r n d u` coincides with
the scalar transition kernel `scalarChainKernel r d` evaluated at `pairProj n d p u`. -/
theorem jointDistKernel_map_pairProj {r : ℝ} (hr : 0 < r) {n d : ℕ} (hd : 1 ≤ d)
    (u : RealizableSqDist n d) (p : PairIdx n) :
    (jointDistKernel r n d u).map (pairProj n d p) = scalarChainKernel r d (pairProj n d p u) := by
  have hlhs : ((jointDistKernel r n d u).map (pairProj n d p)).map Subtype.val =
      (gpStepLaw r (n := n) (d := d) u.1).map (fun w ↦ ‖w p.1.1 - w p.1.2‖ ^ 2) := by
    rw [Measure.map_map measurable_subtype_coe (measurable_pairProj n d p),
      show (Subtype.val ∘ pairProj n d p) = (fun v : PairIdx n → ℝ ↦ v p) ∘ Subtype.val from rfl,
      ← Measure.map_map (measurable_pi_apply p) measurable_subtype_coe,
      jointDistKernel_apply_val hr hd u,
      Measure.map_map (measurable_pi_apply p) (measurable_pairwiseSqDist n d)]
    rfl
  obtain ⟨z, hz⟩ := u.2
  dsimp only at hz
  rw [← hz] at hlhs
  have hscalar := gpStepLaw_pairwiseSqDist_map_norm_sq_of_ne hr hd z.1 p.2.ne (z.2.ne p.2.ne)
  have hu_eq :
      (⟨‖z.1 p.1.1 - z.1 p.1.2‖ ^ 2,
          sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (z.2.ne p.2.ne)))⟩ : PosReal) =
        pairProj n d p u := by
    ext; simpa [pairwiseSqDist_apply] using congrFun hz p
  rw [hu_eq] at hscalar
  have hval := hlhs.trans hscalar
  rw [← measurableEmbedding_posReal.comap_map ((jointDistKernel r n d u).map (pairProj n d p)),
    hval, measurableEmbedding_posReal.comap_map]

/-- Logarithmic per-pair marginal reduction: pushing forward `jointDistKernel r n d u` along
`v ↦ Real.log (v.1 p)` recovers `logChainKernel r d (Real.log (u.1 p))`. -/
theorem jointDistKernel_map_logPair {r : ℝ} (hr : 0 < r) {n d : ℕ} (hd : 1 ≤ d)
    (u : RealizableSqDist n d) (p : PairIdx n) :
    (jointDistKernel r n d u).map (fun v ↦ Real.log (v.1 p)) =
      logChainKernel r d (Real.log (u.1 p)) := by
  have hm_log : Measurable (fun y : PosReal ↦ Real.log y.1) :=
    Real.measurable_log.comp measurable_subtype_coe
  have hu_eq : expPosRealHomeomorph (Real.log (u.1 p)) = pairProj n d p u :=
    Subtype.ext (Real.exp_log (realizableSqDist_pos u p))
  rw [show (fun v : RealizableSqDist n d ↦ Real.log (v.1 p)) =
        (fun y : PosReal ↦ Real.log y.1) ∘ pairProj n d p from rfl,
    ← Measure.map_map hm_log (measurable_pairProj n d p), jointDistKernel_map_pairProj hr hd u p,
    ← hu_eq, scalarChainKernel_map_log hr hd (Real.log (u.1 p))]

/-! ### 2. Per-Pair Quadratic Drift and Sum-of-Squared-Logs Drift (`eq:per_pair_quad_drift`) -/

/-- Variance `Var(log X)` for `X ~ χ²_d` (`d ≥ 1`). -/
def logChiSqVar (d : ℕ) : ℝ :=
  ∫ x : PosReal, (Real.log x.1 - (Real.digamma ((d : ℝ) / 2) + Real.log 2)) ^ 2
    ∂(chiSquaredPosMeasure d)

theorem logChiSqVar_def :
    logChiSqVar = fun d ↦
      ∫ x : PosReal, (Real.log x.1 - (Real.digamma ((d : ℝ) / 2) + Real.log 2)) ^ 2
        ∂(chiSquaredPosMeasure d) := by rfl

theorem logChiSqVar_nonneg (d : ℕ) : 0 ≤ logChiSqVar d :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Exact per-pair quadratic drift `Δ(L) = 𝔼[(L_{i+1})^2 - L_i^2 | L_i = L]` from
`eq:per_pair_quad_drift`. -/
def quadDriftFn (r : ℝ) (d : ℕ) (L : ℝ) : ℝ :=
  (Real.log (rbfStepVariance r (Real.exp L)) + Real.digamma ((d : ℝ) / 2) + Real.log 2) ^ 2 -
    L ^ 2 + logChiSqVar d

theorem quadDriftFn_def (r : ℝ) (d : ℕ) :
    quadDriftFn r d = fun L ↦
      (Real.log (rbfStepVariance r (Real.exp L)) + Real.digamma ((d : ℝ) / 2) + Real.log 2) ^ 2 -
        L ^ 2 + logChiSqVar d := by rfl

@[simp]
theorem quadDriftFn_apply (r : ℝ) (d : ℕ) (L : ℝ) :
    quadDriftFn r d L =
      (Real.log (rbfStepVariance r (Real.exp L)) + Real.digamma ((d : ℝ) / 2) + Real.log 2) ^ 2 -
        L ^ 2 + logChiSqVar d := by rfl

theorem continuous_quadDriftFn {r : ℝ} (hr : 0 < r) (d : ℕ) : Continuous (quadDriftFn r d) := by
  have hlog : Continuous fun L : ℝ ↦ Real.log (rbfStepVariance r (Real.exp L)) :=
    ((continuous_rbfStepVariance r).comp Real.continuous_exp).log
      fun L ↦ (rbfStepVariance_pos hr (Real.exp_pos L)).ne'
  rw [quadDriftFn_def]
  exact ((((hlog.add continuous_const).add continuous_const).pow 2).sub
    (continuous_pow 2)).add continuous_const

/-- Exact second-moment identity (`eq:per_pair_quad_drift`): `y ↦ y ^ 2` is integrable under
`logChainKernel r d L` and `∫ y, y ^ 2 ∂(logChainKernel r d L) - L ^ 2 = quadDriftFn r d L`. -/
theorem integral_sq_logChainKernel {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 1 ≤ d) (L : ℝ) :
    Integrable (fun y : ℝ ↦ y ^ 2) (logChainKernel r d L) ∧
      ∫ y : ℝ, y ^ 2 ∂(logChainKernel r d L) - L ^ 2 = quadDriftFn r d L := by
  let _ := isProbabilityMeasure_chiSquaredPosMeasure hd
  set c : ℝ := L + logDriftFn r L; set μX : ℝ := Real.digamma ((d : ℝ) / 2) + Real.log 2
  set step : PosReal → ℝ := fun x ↦ c + Real.log x.1
  have hstep_meas : Measurable step :=
    measurable_const.add (Real.measurable_log.comp measurable_subtype_coe)
  have hsq_asm : AEStronglyMeasurable (fun y : ℝ ↦ y ^ 2) ((chiSquaredPosMeasure d).map step) :=
    (by fun_prop : Measurable fun y : ℝ ↦ y ^ 2).aestronglyMeasurable
  have hint_log := integrable_log_chiSquaredPosMeasure hd
  have hint_sq := integrable_sq_log_chiSquaredPosMeasure hd
  have hint_comp : Integrable (fun x : PosReal ↦ (step x) ^ 2) (chiSquaredPosMeasure d) := by
    rw [show (fun x : PosReal ↦ (step x) ^ 2) =
        fun x : PosReal ↦ c ^ 2 + 2 * c * Real.log x.1 + (Real.log x.1) ^ 2 by
      funext x; dsimp only [step]; ring]
    exact ((integrable_const (c ^ 2)).add (hint_log.const_mul (2 * c))).add hint_sq
  have hint_y2 : Integrable (fun y : ℝ ↦ y ^ 2) (logChainKernel r d L) := by
    rw [logChainKernel_apply]
    exact (integrable_map_measure hsq_asm hstep_meas.aemeasurable).mpr hint_comp
  refine ⟨hint_y2, ?_⟩
  rw [logChainKernel_apply, integral_map hstep_meas.aemeasurable hsq_asm]
  have hint_cen : Integrable (fun x : PosReal ↦ Real.log x.1 - μX) (chiSquaredPosMeasure d) :=
    hint_log.sub (integrable_const μX)
  have hint_cen_sq :
      Integrable (fun x : PosReal ↦ (Real.log x.1 - μX) ^ 2) (chiSquaredPosMeasure d) := by
    rw [show (fun x : PosReal ↦ (Real.log x.1 - μX) ^ 2) =
        fun x : PosReal ↦ (Real.log x.1) ^ 2 - 2 * μX * Real.log x.1 + μX ^ 2 by funext x; ring]
    exact (hint_sq.sub (hint_log.const_mul (2 * μX))).add (integrable_const (μX ^ 2))
  have hint_zero : ∫ x : PosReal, (Real.log x.1 - μX) ∂(chiSquaredPosMeasure d) = 0 := by
    rw [integral_sub hint_log (integrable_const μX), integral_log_chiSquaredPosMeasure hd,
      integral_const, probReal_univ, one_smul, sub_self]
  have hdecomp : (fun x : PosReal ↦ (step x) ^ 2) = fun x : PosReal ↦
      ((c + μX) ^ 2 + 2 * (c + μX) * (Real.log x.1 - μX)) + (Real.log x.1 - μX) ^ 2 := by
    funext x; dsimp only [step]; ring
  change ∫ x : PosReal, (step x) ^ 2 ∂(chiSquaredPosMeasure d) - L ^ 2 = quadDriftFn r d L
  rw [hdecomp, integral_add (f := fun x : PosReal ↦
      (c + μX) ^ 2 + 2 * (c + μX) * (Real.log x.1 - μX))
      ((integrable_const ((c + μX) ^ 2)).add (hint_cen.const_mul (2 * (c + μX)))) hint_cen_sq,
    integral_add (f := fun _ : PosReal ↦ (c + μX) ^ 2)
      (g := fun x : PosReal ↦ 2 * (c + μX) * (Real.log x.1 - μX))
      (integrable_const _) (hint_cen.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, hint_zero, mul_zero, add_zero]
  have hc_eq : c + μX = Real.log (rbfStepVariance r (Real.exp L)) +
      Real.digamma ((d : ℝ) / 2) + Real.log 2 := by
    dsimp only [c, μX]; rw [logDriftFn_eq_log_sub hr L]; ring
  have hvar_eq : ∫ x : PosReal, (Real.log x.1 - μX) ^ 2 ∂(chiSquaredPosMeasure d) =
      logChiSqVar d := by rfl
  rw [hvar_eq, hc_eq, quadDriftFn_apply]; ring

theorem tendsto_quadDriftFn_atBot {r : ℝ} (hr : 0 < r) {d : ℕ} (hrc : r < criticalRadius d) :
    Tendsto (quadDriftFn r d) atBot atBot := by
  have hρ : 0 < criticalRate r d := (criticalRate_pos_iff hr d).mpr hrc
  let μFn : ℝ → ℝ := fun L ↦ logDriftFn r L + Real.digamma ((d : ℝ) / 2) + Real.log 2
  have hμ_tend : Tendsto μFn atBot (𝓝 (criticalRate r d)) := by
    rw [show criticalRate r d = -2 * Real.log r + Real.digamma ((d : ℝ) / 2) + Real.log 2 by
      rw [criticalRate_def]; ring]
    exact ((tendsto_logDriftFn_atBot hr).add_const _).add_const _
  have hlin : Tendsto (fun L : ℝ ↦ L * (2 * μFn L)) atBot atBot :=
    tendsto_id.atBot_mul_pos (by linarith) (hμ_tend.const_mul 2)
  have hrem : Tendsto (fun L : ℝ ↦ μFn L ^ 2 + logChiSqVar d) atBot
      (𝓝 (criticalRate r d ^ 2 + logChiSqVar d)) := (hμ_tend.pow 2).add_const _
  rw [show quadDriftFn r d = fun L ↦ L * (2 * μFn L) + (μFn L ^ 2 + logChiSqVar d) by
    funext L; rw [quadDriftFn_apply, show Real.log (rbfStepVariance r (Real.exp L)) +
      Real.digamma ((d : ℝ) / 2) + Real.log 2 = L + μFn L by
      dsimp only [μFn]; rw [logDriftFn_eq_log_sub hr L]; ring]; ring]
  exact hlin.atBot_add hrem

theorem tendsto_quadDriftFn_atTop {r : ℝ} (hr : 0 < r) (d : ℕ) :
    Tendsto (quadDriftFn r d) atTop atBot := by
  have hexp_neg : Tendsto (fun L : ℝ ↦ -Real.exp L / (2 * r ^ 2)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp
      (Real.tendsto_exp_atTop.atTop_div_const (by positivity : 0 < 2 * r ^ 2))).congr
      fun L ↦ by simp [neg_div]
  have hF : Tendsto (fun L : ℝ ↦ rbfStepVariance r (Real.exp L)) atTop (𝓝 2) := by
    simpa [rbfStepVariance_def] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_exp_atBot.comp hexp_neg)).const_mul 2
  have hhead : Tendsto (fun L : ℝ ↦ (Real.log (rbfStepVariance r (Real.exp L)) +
      Real.digamma ((d : ℝ) / 2) + Real.log 2) ^ 2 + logChiSqVar d) atTop
      (𝓝 ((Real.log 2 + Real.digamma ((d : ℝ) / 2) + Real.log 2) ^ 2 + logChiSqVar d)) :=
    ((((((Real.continuousAt_log two_ne_zero).tendsto.comp hF).add_const _).add_const _).pow
      2).add_const _)
  have htail : Tendsto (fun L : ℝ ↦ -(L ^ 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  rw [show quadDriftFn r d = fun L ↦ ((Real.log (rbfStepVariance r (Real.exp L)) +
      Real.digamma ((d : ℝ) / 2) + Real.log 2) ^ 2 + logChiSqVar d) + (-(L ^ 2)) by
    funext L; rw [quadDriftFn_apply]; ring]
  exact hhead.add_atBot htail

theorem bddAbove_range_quadDriftFn {r : ℝ} (hr : 0 < r) {d : ℕ} (hrc : r < criticalRadius d) :
    ∃ B : ℝ, ∀ L : ℝ, quadDriftFn r d L ≤ B := by
  obtain ⟨a, ha⟩ := eventually_atBot.mp
    ((tendsto_quadDriftFn_atBot hr hrc).eventually (eventually_le_atBot 0))
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    ((tendsto_quadDriftFn_atTop hr d).eventually (eventually_le_atBot 0))
  let a' : ℝ := min a 0; let b' : ℝ := max b 0
  obtain ⟨L_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨a', left_mem_Icc.mpr ((min_le_right a 0).trans (le_max_right b 0))⟩
    (continuous_quadDriftFn hr d).continuousOn
  refine ⟨max 0 (quadDriftFn r d L_max), fun L ↦ ?_⟩
  rcases le_total L a' with hL1 | hL1
  · exact (ha L (hL1.trans (min_le_left _ _))).trans (le_max_left _ _)
  · rcases le_total L b' with hL2 | hL2
    · exact (hmax ⟨hL1, hL2⟩).trans (le_max_right _ _)
    · exact (hb L ((le_max_left b 0).trans hL2)).trans (le_max_left _ _)

/-- Sum-of-squared-logs Lyapunov function `V(u) = ∑_{s < t} (log u_{st}) ^ 2` on
`RealizableSqDist n d`. -/
def quadSumLyapunov {n d : ℕ} (u : RealizableSqDist n d) : ℝ :=
  ∑ p : PairIdx n, (Real.log (u.1 p)) ^ 2

theorem quadSumLyapunov_def (n d : ℕ) :
    quadSumLyapunov (n := n) (d := d) = fun u ↦ ∑ p : PairIdx n, (Real.log (u.1 p)) ^ 2 := by rfl

@[simp]
theorem quadSumLyapunov_apply {n d : ℕ} (u : RealizableSqDist n d) :
    quadSumLyapunov u = ∑ p : PairIdx n, (Real.log (u.1 p)) ^ 2 := by rfl

theorem quadSumLyapunov_nonneg {n d : ℕ} (u : RealizableSqDist n d) :
    0 ≤ quadSumLyapunov u := by
  rw [quadSumLyapunov_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem continuous_quadSumLyapunov (n d : ℕ) :
    Continuous (quadSumLyapunov (n := n) (d := d)) := by
  rw [quadSumLyapunov_def]
  refine continuous_finsetSum Finset.univ fun p _ ↦ ?_
  exact (((continuous_apply p).comp continuous_subtype_val).log
    fun u ↦ (realizableSqDist_pos u p).ne').pow 2

theorem measurable_quadSumLyapunov (n d : ℕ) :
    Measurable (quadSumLyapunov (n := n) (d := d)) :=
  (continuous_quadSumLyapunov n d).measurable

/-- **Multi-pair quadratic Foster–Lyapunov drift (`eq:sum_quad_drift`)**: for `0 < r < r_c(d)` and
`1 ≤ d`, `quadSumLyapunov` is integrable under `jointDistKernel r n d u`, its one-step drift equals
`∑ p, quadDriftFn r d (log (u.1 p))`, and outside `{u | ∀ p, |log (u.1 p)| ≤ M}` this drift is
at most `-1`. -/
theorem jointDistKernel_quad_drift {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 1 ≤ d)
    (hrc : r < criticalRadius d) (n : ℕ) :
    ∃ B M : ℝ, 0 < M ∧ (∀ L : ℝ, quadDriftFn r d L ≤ B) ∧
      ∀ u : RealizableSqDist n d,
        Integrable quadSumLyapunov (jointDistKernel r n d u) ∧
        ∫ v, quadSumLyapunov v ∂(jointDistKernel r n d u) - quadSumLyapunov u =
          ∑ p : PairIdx n, quadDriftFn r d (Real.log (u.1 p)) ∧
        ((∃ p₀ : PairIdx n, M < |Real.log (u.1 p₀)|) →
          ∫ v, quadSumLyapunov v ∂(jointDistKernel r n d u) ≤ quadSumLyapunov u - 1) := by
  obtain ⟨B₀, hB₀⟩ := bddAbove_range_quadDriftFn hr hrc
  set B : ℝ := max 0 B₀
  have hB_nonneg : 0 ≤ B := le_max_left 0 B₀
  have hB : ∀ L : ℝ, quadDriftFn r d L ≤ B := fun L ↦ (hB₀ L).trans (le_max_right 0 B₀)
  let k : ℕ := Fintype.card (PairIdx n)
  let C : ℝ := -B * (k : ℝ) - 1
  obtain ⟨M₁, hM₁⟩ := eventually_atBot.mp
    ((tendsto_quadDriftFn_atBot hr hrc).eventually (eventually_le_atBot C))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
    ((tendsto_quadDriftFn_atTop hr d).eventually (eventually_le_atBot C))
  set M : ℝ := max 1 (max (-M₁) M₂)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC : ∀ L : ℝ, M < |L| → quadDriftFn r d L ≤ C := fun L hL ↦ by
    rcases le_total L 0 with hneg | hpos
    · have hM1 : -M₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      rw [abs_of_nonpos hneg] at hL; exact hM₁ L (by linarith)
    · have hM2 : M₂ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      rw [abs_of_nonneg hpos] at hL; exact hM₂ L (by linarith)
  refine ⟨B, M, hM_pos, hB, fun u ↦ ?_⟩
  have hsq_asm : ∀ μ : Measure ℝ, AEStronglyMeasurable (fun y : ℝ ↦ y ^ 2) μ := fun _ ↦
    (by fun_prop : Measurable fun y : ℝ ↦ y ^ 2).aestronglyMeasurable
  have hpair : ∀ p : PairIdx n,
      Integrable (fun v : RealizableSqDist n d ↦ (Real.log (v.1 p)) ^ 2)
        (jointDistKernel r n d u) ∧
      ∫ v : RealizableSqDist n d, (Real.log (v.1 p)) ^ 2 ∂(jointDistKernel r n d u) -
          (Real.log (u.1 p)) ^ 2 = quadDriftFn r d (Real.log (u.1 p)) := fun p ↦ by
    have hm_p : Measurable (fun v : RealizableSqDist n d ↦ Real.log (v.1 p)) :=
      Real.measurable_log.comp ((measurable_pi_apply p).comp measurable_subtype_coe)
    obtain ⟨hint_y2, heq_y2⟩ := integral_sq_logChainKernel hr hd (Real.log (u.1 p))
    rw [← jointDistKernel_map_logPair hr hd u p] at hint_y2 heq_y2
    rw [integral_map hm_p.aemeasurable (hsq_asm _)] at heq_y2
    exact ⟨(integrable_map_measure (hsq_asm _) hm_p.aemeasurable).mp hint_y2, heq_y2⟩
  have hint_sum : Integrable quadSumLyapunov (jointDistKernel r n d u) := by
    rw [quadSumLyapunov_def]; exact integrable_finsetSum Finset.univ fun p _ ↦ (hpair p).1
  have heq_sum : ∫ v, quadSumLyapunov v ∂(jointDistKernel r n d u) - quadSumLyapunov u =
      ∑ p : PairIdx n, quadDriftFn r d (Real.log (u.1 p)) := by
    have hint_eq := integral_finsetSum Finset.univ fun p (_ : p ∈ Finset.univ) ↦ (hpair p).1
    simp only [quadSumLyapunov_apply] at hint_eq ⊢
    rw [hint_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ (hpair p).2
  refine ⟨hint_sum, heq_sum, fun ⟨p₀, hp₀⟩ ↦ ?_⟩
  have hsum_le : ∑ p : PairIdx n, quadDriftFn r d (Real.log (u.1 p)) ≤ -1 := by
    have hsplit := (Finset.add_sum_erase Finset.univ
      (fun p ↦ quadDriftFn r d (Real.log (u.1 p))) (Finset.mem_univ p₀)).symm
    have hcard : (Finset.univ.erase p₀).card = k - 1 := by
      simp [k, Finset.card_erase_of_mem (Finset.mem_univ p₀)]
    have hrest : ∑ p ∈ Finset.univ.erase p₀, quadDriftFn r d (Real.log (u.1 p)) ≤
        ((k - 1 : ℕ) : ℝ) * B :=
      (Finset.sum_le_sum fun p _ ↦ hB _).trans_eq (by simp [hcard])
    have hk_pos : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨p₀⟩
    have hfirst := hC (Real.log (u.1 p₀)) hp₀
    have htmp : C + ((k - 1 : ℕ) : ℝ) * B = -B - 1 := by
      rw [Nat.cast_sub hk_pos, Nat.cast_one]; dsimp only [C]; ring
    linarith
  linarith

/-! ### 3. Geometric Tent Lyapunov Drift for `jointDistKernel` -/

/-- Sum-of-exponential-tents Lyapunov function
`V(u) = ∑_{s < t} exp (θ * (max 0 (L₀ - log u_{st}) + max 0 (log u_{st} - L_hi)))` on
`RealizableSqDist n d`. -/
def jointTentWeight (L₀ L_hi θ : ℝ) {n d : ℕ} (u : RealizableSqDist n d) : ℝ :=
  ∑ p : PairIdx n, logTentWeight L₀ L_hi θ (Real.log (u.1 p))

theorem jointTentWeight_def (L₀ L_hi θ : ℝ) (n d : ℕ) :
    jointTentWeight L₀ L_hi θ (n := n) (d := d) =
      fun u ↦ ∑ p : PairIdx n, logTentWeight L₀ L_hi θ (Real.log (u.1 p)) := by rfl

@[simp]
theorem jointTentWeight_apply (L₀ L_hi θ : ℝ) {n d : ℕ} (u : RealizableSqDist n d) :
    jointTentWeight L₀ L_hi θ u =
      ∑ p : PairIdx n, logTentWeight L₀ L_hi θ (Real.log (u.1 p)) := by rfl

theorem measurable_jointTentWeight (L₀ L_hi θ : ℝ) (n d : ℕ) :
    Measurable (jointTentWeight L₀ L_hi θ (n := n) (d := d)) := by
  rw [jointTentWeight_def]
  exact Finset.measurable_sum Finset.univ fun p _ ↦ (measurable_logTentWeight L₀ L_hi θ).comp
    (Real.measurable_log.comp ((measurable_pi_apply p).comp measurable_subtype_coe))

theorem jointTentWeight_nonneg {L₀ L_hi θ : ℝ} (hθ : 0 ≤ θ) {n d : ℕ}
    (u : RealizableSqDist n d) : 0 ≤ jointTentWeight L₀ L_hi θ u := by
  rw [jointTentWeight_apply]
  exact Finset.sum_nonneg fun p _ ↦ logTentWeight_nonneg hθ (Real.log (u.1 p))

private lemma one_le_logTentWeight {L₀ L_hi θ : ℝ} (hθ : 0 ≤ θ) (L : ℝ) :
    1 ≤ logTentWeight L₀ L_hi θ L := by
  rw [logTentWeight_def]
  exact Real.one_le_exp (mul_nonneg hθ (add_nonneg (le_max_left _ _) (le_max_left _ _)))

theorem one_le_jointTentWeight_of_nonempty {L₀ L_hi θ : ℝ} (hθ : 0 ≤ θ) {n d : ℕ} (hn : 2 ≤ n)
    (u : RealizableSqDist n d) : 1 ≤ jointTentWeight L₀ L_hi θ u := by
  let p₀ : PairIdx n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩
  rw [jointTentWeight_apply]
  exact (one_le_logTentWeight hθ (Real.log (u.1 p₀))).trans (Finset.single_le_sum
    (f := fun p : PairIdx n ↦ logTentWeight L₀ L_hi θ (Real.log (u.1 p)))
    (fun p _ ↦ logTentWeight_nonneg hθ (Real.log (u.1 p))) (Finset.mem_univ p₀))

/-- Geometric Foster–Lyapunov drift for `jointDistKernel r n d` under `jointTentWeight` in the
subcritical regime `0 < r < r_c(d)` (`1 ≤ d`). -/
theorem jointDistKernel_tent_drift_exists {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 1 ≤ d)
    (hrc : r < criticalRadius d) (n : ℕ) :
    ∃ (L₀ L_hi θ γ K : ℝ),
      L₀ < L_hi ∧ 0 < θ ∧ θ < 1 / 4 ∧ 0 ≤ γ ∧ γ < 1 ∧ 0 ≤ K ∧
      ∀ u : RealizableSqDist n d,
        Integrable (jointTentWeight L₀ L_hi θ) (jointDistKernel r n d u) ∧
        ∫ v, jointTentWeight L₀ L_hi θ v ∂(jointDistKernel r n d u) ≤
          γ * jointTentWeight L₀ L_hi θ u + K := by
  obtain ⟨L₀, L_hi, θ, γ, K_sc, hL, hθ0, hθ1, hγ0, hγ1, hK_sc, hdrift⟩ :=
    logChainKernel_drift_exists hr hd hrc
  set K : ℝ := (Fintype.card (PairIdx n) : ℝ) * K_sc
  refine ⟨L₀, L_hi, θ, γ, K, hL, hθ0, hθ1, hγ0, hγ1, mul_nonneg (Nat.cast_nonneg _) hK_sc,
    fun u ↦ ?_⟩
  have hpair : ∀ p : PairIdx n,
      Integrable (fun v : RealizableSqDist n d ↦ logTentWeight L₀ L_hi θ (Real.log (v.1 p)))
        (jointDistKernel r n d u) ∧
      ∫ v : RealizableSqDist n d, logTentWeight L₀ L_hi θ (Real.log (v.1 p))
          ∂(jointDistKernel r n d u) ≤
        γ * logTentWeight L₀ L_hi θ (Real.log (u.1 p)) + K_sc := fun p ↦ by
    have hm_p : Measurable (fun v : RealizableSqDist n d ↦ Real.log (v.1 p)) :=
      Real.measurable_log.comp ((measurable_pi_apply p).comp measurable_subtype_coe)
    obtain ⟨hint_W, hle_W⟩ := hdrift (Real.log (u.1 p))
    rw [← jointDistKernel_map_logPair hr hd u p] at hint_W hle_W
    rw [integral_map hm_p.aemeasurable
      (measurable_logTentWeight L₀ L_hi θ).aestronglyMeasurable] at hle_W
    exact ⟨(integrable_map_measure (measurable_logTentWeight L₀ L_hi θ).aestronglyMeasurable
      hm_p.aemeasurable).mp hint_W, hle_W⟩
  have hint_sum : Integrable (jointTentWeight L₀ L_hi θ) (jointDistKernel r n d u) := by
    rw [jointTentWeight_def]; exact integrable_finsetSum Finset.univ fun p _ ↦ (hpair p).1
  refine ⟨hint_sum, ?_⟩
  have hint_eq := integral_finsetSum Finset.univ fun p (_ : p ∈ Finset.univ) ↦ (hpair p).1
  simp only [jointTentWeight_apply] at hint_eq ⊢
  rw [hint_eq]
  calc
    ∑ p : PairIdx n, ∫ v : RealizableSqDist n d,
        logTentWeight L₀ L_hi θ (Real.log (v.1 p)) ∂(jointDistKernel r n d u)
        ≤ ∑ p : PairIdx n, (γ * logTentWeight L₀ L_hi θ (Real.log (u.1 p)) + K_sc) :=
          Finset.sum_le_sum fun p _ ↦ (hpair p).2
    _ = γ * ∑ p : PairIdx n, logTentWeight L₀ L_hi θ (Real.log (u.1 p)) + K := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]

/-! ### 4. Compact Sublevel Sets and Gaussian-Ball Doeblin Minorization -/

/-- Every log-distance box `{u : RealizableSqDist n d | ∀ p, log (u.1 p) ∈ [a, b]}` (`n ≥ 2`) is
compact in the subspace topology of `RealizableSqDist n d`. -/
theorem isCompact_pair_log_box {n d : ℕ} (hn : 2 ≤ n) (a b : ℝ) :
    IsCompact {u : RealizableSqDist n d | ∀ p : PairIdx n, Real.log (u.1 p) ∈ Icc a b} := by
  let S : Set (RealizableSqDist n d) := {u | ∀ p : PairIdx n, Real.log (u.1 p) ∈ Icc a b}
  let i0 : Fin n := ⟨0, by omega⟩; let R_box : ℝ := Real.sqrt (Real.exp b)
  let Z : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {z | z i0 = 0 ∧ (∀ s : Fin n, ‖z s‖ ≤ R_box) ∧
      (∀ p : PairIdx n, ‖z p.1.1 - z p.1.2‖ ^ 2 ∈ Icc (Real.exp a) (Real.exp b))}
  have hZ_sub : Z ⊆ Set.univ.pi (fun _ : Fin n ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
      R_box) := fun z hz s _ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2.1 s
  have hZ_closed : IsClosed Z := by
    have h1 : IsClosed {z : Fin n → EuclideanSpace ℝ (Fin d) | z i0 = 0} :=
      isClosed_eq (continuous_apply i0) continuous_const
    have h2 : IsClosed {z : Fin n → EuclideanSpace ℝ (Fin d) | ∀ s : Fin n, ‖z s‖ ≤ R_box} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun s ↦ isClosed_le (continuous_apply s).norm continuous_const
    have h3 : IsClosed {z : Fin n → EuclideanSpace ℝ (Fin d) |
        ∀ p : PairIdx n, ‖z p.1.1 - z p.1.2‖ ^ 2 ∈ Icc (Real.exp a) (Real.exp b)} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun p ↦ isClosed_Icc.preimage
        (((continuous_apply p.1.1).sub (continuous_apply p.1.2)).norm.pow 2)
    exact h1.inter (h2.inter h3)
  have hZ_compact : IsCompact Z :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R_box).of_isClosed_subset hZ_closed hZ_sub
  have hz_inj : ∀ {z : Fin n → EuclideanSpace ℝ (Fin d)}, z ∈ Z → Function.Injective z := by
    intro z hz s t hst
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · have hm := (hz.2.2 ⟨(s, t), hlt⟩).1
      rw [hst, sub_self, norm_zero, sq, mul_zero] at hm; linarith [Real.exp_pos a]
    · rfl
    · have hm := (hz.2.2 ⟨(t, s), hgt⟩).1
      rw [hst, sub_self, norm_zero, sq, mul_zero] at hm; linarith [Real.exp_pos a]
  let f : Z → RealizableSqDist n d := fun z ↦ toRealizableSqDist ⟨z.1, hz_inj z.2⟩
  have hf_cont : Continuous f :=
    ((continuous_pairwiseSqDist n d).comp continuous_subtype_val).subtype_mk _
  have _ : CompactSpace Z := isCompact_iff_compactSpace.mp hZ_compact
  have hrange_eq : Set.range f = S := by
    ext u; constructor
    · rintro ⟨⟨z, hz⟩, rfl⟩ p
      have hp := hz.2.2 p
      change ‖z p.1.1 - z p.1.2‖ ^ 2 ∈ Icc (Real.exp a) (Real.exp b) at hp
      have hpos : 0 < ‖z p.1.1 - z p.1.2‖ ^ 2 := lt_of_lt_of_le (Real.exp_pos a) hp.1
      change Real.log (‖z p.1.1 - z p.1.2‖ ^ 2) ∈ Icc a b
      exact ⟨by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos a) hp.1,
        by simpa [Real.log_exp] using Real.log_le_log hpos hp.2⟩
    · intro hu; obtain ⟨z₀, hz₀⟩ := u.2
      let z : Fin n → EuclideanSpace ℝ (Fin d) := fun s ↦ z₀.1 s - z₀.1 i0
      have hdist : ∀ s t : Fin n, z s - z t = z₀.1 s - z₀.1 t := fun s t ↦ by dsimp [z]; abel
      have hz_mem : z ∈ Z := by
        refine ⟨by simp [z], fun s ↦ ?_, fun p ↦ ?_⟩
        · by_cases hs : s = i0
          · subst hs; simp [z, R_box, Real.sqrt_nonneg]
          · have hlt : i0 < s := Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hs (Fin.ext h0))
            let p : PairIdx n := ⟨(i0, s), hlt⟩
            have hnorm_sq : ‖z s‖ ^ 2 = u.1 p := by
              rw [show z s = -(z i0 - z s) by simp [z], norm_neg, hdist i0 s]
              simpa [pairwiseSqDist_apply, p] using congrFun hz₀ p
            have hle_b : ‖z s‖ ^ 2 ≤ Real.exp b := by
              rw [hnorm_sq, ← Real.exp_log (realizableSqDist_pos u p)]
              exact Real.exp_le_exp.mpr (hu p).2
            simpa [R_box, Real.sqrt_sq (norm_nonneg (z s))] using Real.sqrt_le_sqrt hle_b
        · have hp_eq : ‖z p.1.1 - z p.1.2‖ ^ 2 = u.1 p := by
            rw [hdist p.1.1 p.1.2]; simpa [pairwiseSqDist_apply] using congrFun hz₀ p
          rw [hp_eq, ← Real.exp_log (realizableSqDist_pos u p)]
          exact ⟨Real.exp_le_exp.mpr (hu p).1, Real.exp_le_exp.mpr (hu p).2⟩
      refine ⟨⟨z, hz_mem⟩, Subtype.ext (funext fun p ↦ ?_)⟩
      change ‖z p.1.1 - z p.1.2‖ ^ 2 = u.1 p
      rw [hdist p.1.1 p.1.2]; simpa [pairwiseSqDist_apply] using congrFun hz₀ p
  change IsCompact S; rw [← hrange_eq]; exact isCompact_range hf_cont

theorem continuous_jointCovMatrix_inv {r : ℝ} (hr : 0 < r) (n d : ℕ) :
    Continuous (fun u : RealizableSqDist n d ↦ (jointCovMatrix r d u.1)⁻¹) := by
  have hmat : Continuous (fun u : RealizableSqDist n d ↦ jointCovMatrix r d u.1) :=
    (continuous_jointCovMatrix r n d).comp continuous_subtype_val
  have heq : (fun u : RealizableSqDist n d ↦ (jointCovMatrix r d u.1)⁻¹) =
      fun u ↦ (jointCovMatrix r d u.1).det⁻¹ • (jointCovMatrix r d u.1).adjugate := by
    funext u; rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [heq]
  exact (hmat.matrix_det.inv₀ fun u ↦ (posDef_jointCovMatrix_of_realizable hr u).det_pos.ne').smul
    hmat.matrix_adjugate

/-- **Small-set Doeblin minorization for `jointDistKernel`**: for `0 < r`, `2 ≤ n`, `1 ≤ d`,
`L₀, L_hi : ℝ`, `0 < θ`, and `1 ≤ R`, `jointDistKernel r n d` is small-set Doeblin minorized on the
sublevel set `{u | jointTentWeight L₀ L_hi θ u ≤ R}` by a scaled pushforward of the unit ball. -/
theorem jointDistKernel_minorized_on_sublevel {r : ℝ} (hr : 0 < r) {n d : ℕ} (hn : 2 ≤ n)
    (hd : 1 ≤ d) (L₀ L_hi : ℝ) {θ R : ℝ} (hθ : 0 < θ) (hR : 1 ≤ R) :
    ∃ α > 0, ∃ ν : Measure (RealizableSqDist n d),
      ProbabilityTheory.IsSmallSetDoeblinMinorized (jointDistKernel r n d)
        {u : RealizableSqDist n d | jointTentWeight L₀ L_hi θ u ≤ R} α ν := by
  let C : Set (RealizableSqDist n d) := {u | jointTentWeight L₀ L_hi θ u ≤ R}
  let B : ℝ := Real.log R / θ; let a : ℝ := L₀ - B; let b : ℝ := L_hi + B
  let K_R : Set (RealizableSqDist n d) := {u | ∀ p : PairIdx n, Real.log (u.1 p) ∈ Icc a b}
  have hC_sub : C ⊆ K_R := fun u hu p ↦ by
    have hp_le : logTentWeight L₀ L_hi θ (Real.log (u.1 p)) ≤ R := by
      rw [mem_ofPred_eq, jointTentWeight_apply] at hu
      exact (Finset.single_le_sum (f := fun q : PairIdx n ↦
        logTentWeight L₀ L_hi θ (Real.log (u.1 q)))
        (fun q _ ↦ logTentWeight_nonneg hθ.le (Real.log (u.1 q))) (Finset.mem_univ p)).trans hu
    rw [logTentWeight_def, ← Real.le_log_iff_exp_le (lt_of_lt_of_le zero_lt_one hR)] at hp_le
    have hdiv : max 0 (L₀ - Real.log (u.1 p)) + max 0 (Real.log (u.1 p) - L_hi) ≤ B :=
      (le_div_iff₀' hθ).mpr hp_le
    exact ⟨by dsimp only [a]; linarith [le_max_left 0 (Real.log (u.1 p) - L_hi),
        le_max_right 0 (L₀ - Real.log (u.1 p))],
      by dsimp only [b]; linarith [le_max_left 0 (L₀ - Real.log (u.1 p)),
        le_max_right 0 (Real.log (u.1 p) - L_hi)]⟩
  have hK_compact : IsCompact K_R := isCompact_pair_log_box hn a b
  obtain ⟨u₀⟩ := nonempty_realizableSqDist (n := n) hd
  let B₀ : Set (EuclideanSpace ℝ (Fin n × Fin d)) := Metric.closedBall 0 1
  have hB₀_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n × Fin d))) B₀ :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume 0 zero_lt_one)
      (measure_mono Metric.ball_subset_closedBall)
  have hB₀_lt_top : (volume : Measure (EuclideanSpace ℝ (Fin n × Fin d))) B₀ < ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n × Fin d)) 1).measure_lt_top
  let μ₀ : Measure (EuclideanSpace ℝ (Fin n × Fin d)) := (volume B₀)⁻¹ • volume.restrict B₀
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    dsimp only [μ₀]; rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hB₀_pos.ne' hB₀_lt_top.ne]⟩
  obtain ⟨g, hg_meas, hg_inj⟩ : ∃ g : (Fin n → EuclideanSpace ℝ (Fin d)) → RealizableSqDist n d,
      Measurable g ∧ ∀ z (hz : Function.Injective z), g z = toRealizableSqDist ⟨z, hz⟩ := by
    classical
    refine ⟨fun z ↦ if h : Function.Injective z then toRealizableSqDist ⟨z, h⟩ else u₀, ?_,
      fun z hz ↦ dite_eq_left hz⟩
    have hset : MeasurableSet {z : Fin n → EuclideanSpace ℝ (Fin d) | Function.Injective z} :=
      (TauCeti.isOpen_setOf_injective (X := EuclideanSpace ℝ (Fin d)) (κ := Fin n)).measurableSet
    have hval : Measurable fun z : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (if h : Function.Injective z then toRealizableSqDist ⟨z, h⟩ else u₀).1 := by
      rw [show (fun z : Fin n → EuclideanSpace ℝ (Fin d) ↦
            (if h : Function.Injective z then toRealizableSqDist ⟨z, h⟩ else u₀).1) =
          fun z ↦ if Function.Injective z then pairwiseSqDist z else u₀.1 by
        funext z; split_ifs <;> rfl]
      exact Measurable.piecewise hset (measurable_pairwiseSqDist n d) measurable_const
    exact hval.subtype_mk
  let φ : EuclideanSpace ℝ (Fin n × Fin d) → RealizableSqDist n d := g ∘ gpConfigEquiv n d
  have hφ_meas : Measurable φ := hg_meas.comp (gpConfigEquiv n d).measurable
  let ν : Measure (RealizableSqDist n d) := μ₀.map φ
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr hμ₀_prob
  by_cases hK_ne : K_R.Nonempty
  · let pdfFn : RealizableSqDist n d × EuclideanSpace ℝ (Fin n × Fin d) → ℝ :=
      fun ux ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 (jointCovMatrix r d ux.1.1) ux.2
    have hpdf_cont : Continuous pdfFn := by
      have hmat : Continuous fun ux : RealizableSqDist n d × EuclideanSpace ℝ (Fin n × Fin d) ↦
          jointCovMatrix r d ux.1.1 :=
        (continuous_jointCovMatrix r n d).comp (continuous_subtype_val.comp continuous_fst)
      have hinv : Continuous fun ux : RealizableSqDist n d × EuclideanSpace ℝ (Fin n × Fin d) ↦
          (jointCovMatrix r d ux.1.1)⁻¹ :=
        (continuous_jointCovMatrix_inv hr n d).comp continuous_fst
      have hquad : Continuous fun ux : RealizableSqDist n d × EuclideanSpace ℝ (Fin n × Fin d) ↦
          ⟪ux.2, (jointCovMatrix r d ux.1.1)⁻¹.toEuclideanLin ux.2⟫ := by
        rw [show (fun ux : RealizableSqDist n d × EuclideanSpace ℝ (Fin n × Fin d) ↦
              ⟪ux.2, (jointCovMatrix r d ux.1.1)⁻¹.toEuclideanLin ux.2⟫) =
            fun ux ↦ ∑ i : Fin n × Fin d, ∑ j : Fin n × Fin d,
              (jointCovMatrix r d ux.1.1)⁻¹ i j * ux.2 j * ux.2 i by
          funext ux; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
            Matrix.mulVec, dotProduct, Finset.sum_mul]]
        exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
          (((continuous_apply_apply i j).comp hinv).mul
            ((PiLp.continuous_apply 2 _ j).comp continuous_snd)).mul
            ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
      rw [show pdfFn = fun ux ↦ (2 * Real.pi) ^ (-(Fintype.card (Fin n × Fin d) : ℝ) / 2) *
          ((jointCovMatrix r d ux.1.1).det ^ (-(1 : ℝ) / 2)) *
          Real.exp (-⟪ux.2, (jointCovMatrix r d ux.1.1)⁻¹.toEuclideanLin ux.2⟫ / 2) by
        funext ux; dsimp only [pdfFn]
        rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; simp only [sub_zero]]
      exact (continuous_const.mul (hmat.matrix_det.rpow continuous_const fun ux ↦
        Or.inl (posDef_jointCovMatrix_of_realizable hr ux.1).det_pos.ne')).mul
        (Real.continuous_exp.comp (hquad.neg.div_const 2))
    obtain ⟨ux_min, _, hux_min_isMin⟩ := (hK_compact.prod (isCompact_closedBall 0 1)).exists_isMinOn
      (hK_ne.prod ⟨0, Metric.mem_closedBall_self zero_le_one⟩) hpdf_cont.continuousOn
    set c_min : ℝ := pdfFn ux_min
    have hc_min_pos : 0 < c_min := TauCeti.Probability.multivariateGaussianPDFReal_pos
      (posDef_jointCovMatrix_of_realizable hr ux_min.1).det_pos 0 ux_min.2
    set α : ℝ := c_min * (volume B₀).toReal
    have hα_pos : 0 < α := mul_pos hc_min_pos (ENNReal.toReal_pos hB₀_pos.ne' hB₀_lt_top.ne)
    refine ⟨α, hα_pos, ν, (isSmallSetDoeblinMinorized_iff).mpr ⟨hα_pos.le, hν_prob, ?_⟩⟩
    intro u hu A hA
    have hu_K : u ∈ K_R := hC_sub hu
    let S : Set (EuclideanSpace ℝ (Fin n × Fin d)) := B₀ ∩ (φ ⁻¹' A)
    have hS_meas : MeasurableSet S := measurableSet_closedBall.inter (hA.preimage hφ_meas)
    have hS_sub : S ⊆ φ ⁻¹' A := Set.inter_subset_right
    have hmap_eq : (gpStepLaw r u.1).map (stepDistMap n d u) = (gpStepLaw r u.1).map g := by
      refine Measure.map_congr ?_
      filter_upwards [gpStepLaw_ae_injective hr hd u] with z hz
      rw [stepDistMap_of_injective u hz, hg_inj z hz]
    have hstep_eq : (jointDistKernel r n d u) A =
        (multivariateGaussian 0 (jointCovMatrix r d u.1)) (φ ⁻¹' A) := by
      rw [jointDistKernel_apply, hmap_eq, gpStepLaw_def,
        Measure.map_map hg_meas (gpConfigEquiv n d).measurable, Measure.map_apply hφ_meas hA]
    have hvol_S : (volume : Measure (EuclideanSpace ℝ (Fin n × Fin d))) S = volume B₀ * ν A := by
      have hν_eq : ν A = (volume B₀)⁻¹ * volume S := by
        dsimp only [ν, μ₀, S]
        rw [Measure.map_apply hφ_meas hA, _root_.smul_apply, smul_eq_mul,
          Measure.restrict_apply (hA.preimage hφ_meas), Set.inter_comm (φ ⁻¹' A) B₀]
      rw [hν_eq, ← mul_assoc, ENNReal.mul_inv_cancel hB₀_pos.ne' hB₀_lt_top.ne, one_mul]
    have hpt_le : ∀ x ∈ S, ENNReal.ofReal c_min ≤
        TauCeti.Probability.multivariateGaussianPDF 0 (jointCovMatrix r d u.1) x := fun x hx ↦ by
      rw [TauCeti.Probability.multivariateGaussianPDF_def]
      exact ENNReal.ofReal_le_ofReal (hux_min_isMin (mk_mem_prod hu_K hx.1))
    calc
      ENNReal.ofReal α * ν A = (ENNReal.ofReal c_min * volume B₀) * ν A := by
            rw [show α = c_min * (volume B₀).toReal from rfl,
              ENNReal.ofReal_mul hc_min_pos.le, ENNReal.ofReal_toReal hB₀_lt_top.ne]
      _ = ENNReal.ofReal c_min * volume S := by rw [mul_assoc, hvol_S]
      _ = ∫⁻ _ in S, ENNReal.ofReal c_min := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in S, TauCeti.Probability.multivariateGaussianPDF 0 (jointCovMatrix r d u.1) x :=
            setLIntegral_mono' hS_meas hpt_le
      _ = (multivariateGaussian 0 (jointCovMatrix r d u.1)) S := by
            rw [TauCeti.Probability.multivariateGaussian_eq_withDensity
              (posDef_jointCovMatrix_of_realizable hr u) 0, withDensity_apply _ hS_meas]
      _ ≤ (jointDistKernel r n d u) A := by rw [hstep_eq]; exact measure_mono hS_sub
  · have hK_empty : K_R = ∅ := Set.not_nonempty_iff_eq_empty.mp hK_ne
    refine ⟨1, zero_lt_one, ν, (isSmallSetDoeblinMinorized_iff).mpr
      ⟨zero_le_one, hν_prob, fun u hu _ _ ↦ ?_⟩⟩
    have hmem := hC_sub hu; rw [hK_empty] at hmem; exact hmem.elim

end Papers.arxiv_2606_08218
