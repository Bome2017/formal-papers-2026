module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhang Liu, "Almost Positive Sectional
   Curvature with Bounded Geometry on $S^2\times S^2$", arXiv:2608.20888,
   https://arxiv.org/abs/2608.20888. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20888.AlmostConcave
public import Papers.arxiv_2608_20888.Basic
public import Papers.arxiv_2608_20888.InjectivityBound
public import Papers.arxiv_2608_20888.Needle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure

/-!
# Pre-Pullback Conformal Metrics on $S^2 \times S^2$ (Section 5 and Uniform Geometry)

This module formalizes Section 5 ("Construction before the final pullback") and the pre-pullback
uniform geometry estimates (`eq:bilipschitz`, `eq:inj-hat`) of Yuhang Liu, *Almost Positive
Sectional Curvature with Bounded Geometry on $S^2 \times S^2$* (`arXiv:2608.20888`):

* Fixing the needle parameters $R_*, c_*, C_*$ at $q = (N, N)$ with $B_{g_0}(q, R_*)$ disjoint from
  $\Sigma_\delta$ for all $\delta \le 1/100$, together with $\tau_0 \in (0, 1)$ and
  $\Lambda = 2 C_* + 4$.
* For each $\varepsilon > 0$, choosing $\tau, \delta, a, \sigma$ (`eq:tau`), the needle radius
  $R = R_\tau \le \min\{R_*, 1\}$ satisfying the small-volume bound (`eq:R-volume`), and the total
  conformal factor $f = u_{a,\delta} + w$ and metric $\widehat{g}_\tau = e^{2f} g_0$ (`eq:f-total`).
* Uniform $C^0$, gradient, and Hessian estimates (`eq:f-small`, `eq:hess-total-upper`,
  `eq:hess-total-lower`).
* Proposition 5.1 (`prop:curvature-hat`): global curvature bounds $-\tau < \sec_{\widehat{g}_\tau}
  \le \Lambda$, core curvature $> 1$ on $B_{g_0}(q, \rho)$, and strict positivity outside
  $\Sigma_\delta \cup \overline{B_{g_0}(q, R)}$.
* The closed exceptional set $\widehat{S}_\tau$ (`eq:Shat`), strict positivity on
  $M \setminus \widehat{S}_\tau$ (`eq:positive-away-hat`), and relative volume bound
  $\mathrm{Vol}(\widehat{S}_\tau, \widehat{g}_\tau)/\mathrm{Vol}(M, \widehat{g}_\tau) < \tau$
  (`eq:relative-volume-hat`).
* Uniform bilipschitz, volume, diameter (`eq:bilipschitz`), and injectivity-radius (`eq:inj-hat`)
  bounds across the entire pre-pullback family (`exists_prePullback_family`).

All proofs use standard Lean axioms only.

## Main definitions

* `Papers.«arxiv-2608.20888».needleRStar`, `needleCStarSmall`, `needleCStar`, `lambdaBound`,
  `tauZero`: fixed constants from Lemma 4.1 at $q = (N, N)$.
* `Papers.«arxiv-2608.20888».tauParam`, `deltaParam`, `aParam`, `sigmaParam`, `rHat`, `wHat`,
  `rhoHat`, `fHat`, `gHat`, `sHat`: Section 5 parameters, total conformal factor, metric, and
  closed exceptional set.

## Main results

* `rHat_volume_lt`: ball volume bound (`eq:R-volume`).
* `fHat_bounds`, `norm_mgradient_fHat_le`: $C^0$ and gradient estimates (`eq:f-small`).
* `hessian_fHat_le`, `hessian_fHat_ge`: upper and lower Hessian bounds (`eq:hess-total-upper`,
  `eq:hess-total-lower`).
* `prop_curvature_hat`: Proposition 5.1 (`prop:curvature-hat`).
* `isClosed_sHat`, `disjoint_riemannianBall_rhoHat_sHat`,
  `sectionalCurvature_gHat_pos_of_notMem_sHat`, `relativeVol_gHat_sHat_lt`: properties of
  $\widehat{S}_\tau$ (`eq:Shat`, `eq:positive-away-hat`, `eq:relative-volume-hat`).
* `gHat_bilipschitz`, `riemannianTotalVol_gHat_bounds`, `riemannianDiam_gHat_bounds`,
  `exists_injRadius_lower_bound_gHat`, `exists_prePullback_family`: uniform geometry bounds
  (`eq:bilipschitz`, `eq:inj-hat`) and the pre-pullback family assembly theorem.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Module Set TauCeti
  TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_2608_20888

/-! ### 1. Needle constants at $q = (N, N)$ and disjointness from $\Sigma_\delta$ -/

private theorem exists_radius_disjoint_sigmaSlab :
    ∃ r > (0 : ℝ), Disjoint (riemannianBall g0 qBase r) (sigmaSlab (1 / 100)) := by
  let _ := metricSpaceOfMetric g0
  have hq : qBase ∈ (sigmaSlab (1 / 100))ᶜ :=
    qBase_notMem_sigmaSlab (by norm_num : (1 / 100 : ℝ) < 1)
  have hopen : IsOpen ((TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g0 → M) ⁻¹'
      (sigmaSlab (1 / 100))ᶜ) := by
    simpa only [TauCeti.WithMetric.coe_homeomorph] using
      (isOpen_compl_sigmaSlab (1 / 100)).preimage (TauCeti.WithMetric.homeomorph g0).continuous
  have hmem : TauCeti.WithMetric.toWithMetric g0 qBase ∈
      (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g0 → M) ⁻¹' (sigmaSlab (1 / 100))ᶜ := by
    simpa [TauCeti.WithMetric.ofWithMetric_toWithMetric] using hq
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen _ hmem
  refine ⟨r, hr_pos, Set.disjoint_left.mpr fun x hx_ball hx_slab ↦ ?_⟩
  have hball := (mem_riemannianBall_iff_mem_ball_withMetric g0).mp hx_ball
  have hnot := hr_sub hball
  simp only [Set.mem_preimage, Set.mem_compl_iff] at hnot
  exact hnot hx_slab

private theorem exists_needle_at_qBase :
    ∃ R_star > (0 : ℝ), ∃ c_star > (0 : ℝ), ∃ C_star > (1 : ℝ),
      Disjoint (riemannianBall g0 qBase R_star) (sigmaSlab (1 / 100)) ∧
      ∀ {σ R : ℝ}, 0 < σ → σ ≤ 1 → 0 < R → R ≤ R_star →
        ∃ w : M → ℝ,
          ContMDiff I_M 𝓘(ℝ) ∞ w ∧
          (∀ x, x ∉ riemannianBall g0 qBase R → w x = 0) ∧
          (∃ s < R, ∀ x, s < riemannianDist g0 qBase x → w x = 0) ∧
          (∀ x (v : TangentSpace I_M x),
            -C_star * ‖v‖ ^ 2 ≤ hessian I_M w x v v ∧
              hessian I_M w x v v ≤ σ * ‖v‖ ^ 2) ∧
          (∃ ρ, c_star * σ * R ≤ ρ ∧ ρ < R ∧
            ∀ x ∈ riemannianBall g0 qBase ρ, ∀ v : TangentSpace I_M x,
              hessian I_M w x v v ≤ -3 * ‖v‖ ^ 2) ∧
          (∀ x, ‖mgradient I_M w x‖ ≤ C_star * σ * R) ∧
          (∀ x (v : TangentSpace I_M x), |mvfderiv I_M w x v| ≤ C_star * σ * R * ‖v‖) ∧
          (∀ x, 0 ≤ w x ∧ w x ≤ C_star * σ * R ^ 2) := by
  obtain ⟨R₀, hR₀, c_star, hc_star, C_star, hC_star, hneedle⟩ :=
    lem_needle_ofMetric g0 riemannianBundle_prod_sphere_eq_g0 qBase
  obtain ⟨r_disj, hr_disj, hdisj⟩ := exists_radius_disjoint_sigmaSlab
  refine ⟨min R₀ r_disj, lt_min hR₀ hr_disj, c_star, hc_star, C_star, hC_star, ?_,
    fun hσ0 hσ1 hR0 hRR ↦ hneedle hσ0 hσ1 hR0 (hRR.trans (min_le_left _ _))⟩
  refine hdisj.mono_left fun x hx ↦ ?_
  rw [mem_riemannianBall] at hx ⊢
  exact hx.trans_le (min_le_right _ _)

/-- Fixed shrunk needle radius $R_* > 0$ at $q = (N, N)$ from Lemma 4.1 (`lem:needle`). -/
def needleRStar : ℝ := exists_needle_at_qBase.choose

/-- Fixed core-radius constant $c_* > 0$ at $q = (N, N)$ from Lemma 4.1 (`lem:needle`). -/
def needleCStarSmall : ℝ := exists_needle_at_qBase.choose_spec.2.choose

/-- Fixed needle Hessian/gradient constant $C_* > 1$ at $q = (N, N)$ from Lemma 4.1 (`lem:needle`).
-/
def needleCStar : ℝ := exists_needle_at_qBase.choose_spec.2.choose_spec.2.choose

/-- Positivity of `needleRStar`. -/
theorem needleRStar_pos : 0 < needleRStar := exists_needle_at_qBase.choose_spec.1

/-- Positivity of `needleCStarSmall`. -/
theorem needleCStarSmall_pos : 0 < needleCStarSmall :=
  exists_needle_at_qBase.choose_spec.2.choose_spec.1

/-- Lower bound `1 < needleCStar`. -/
theorem needleCStar_gt_one : 1 < needleCStar :=
  exists_needle_at_qBase.choose_spec.2.choose_spec.2.choose_spec.1

/-- Disjointness of $B_{g_0}(q, R_*)$ from $\Sigma_\delta$ for every $\delta \le 1/100$. -/
theorem disjoint_riemannianBall_needleRStar_sigmaSlab {δ : ℝ} (hδ : δ ≤ 1 / 100) :
    Disjoint (riemannianBall g0 qBase needleRStar) (sigmaSlab δ) :=
  exists_needle_at_qBase.choose_spec.2.choose_spec.2.choose_spec.2.1.mono_right (sigmaSlab_mono hδ)

/-- Needle existence theorem at `qBase` with the fixed constants `needleRStar`, `needleCStarSmall`,
and `needleCStar`. -/
theorem needle_at_qBase {σ R : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hR0 : 0 < R)
    (hRR : R ≤ needleRStar) :
    ∃ w : M → ℝ,
      ContMDiff I_M 𝓘(ℝ) ∞ w ∧
      (∀ x, x ∉ riemannianBall g0 qBase R → w x = 0) ∧
      (∃ s < R, ∀ x, s < riemannianDist g0 qBase x → w x = 0) ∧
      (∀ x (v : TangentSpace I_M x),
        -needleCStar * ‖v‖ ^ 2 ≤ hessian I_M w x v v ∧
          hessian I_M w x v v ≤ σ * ‖v‖ ^ 2) ∧
      (∃ ρ, needleCStarSmall * σ * R ≤ ρ ∧ ρ < R ∧
        ∀ x ∈ riemannianBall g0 qBase ρ, ∀ v : TangentSpace I_M x,
          hessian I_M w x v v ≤ -3 * ‖v‖ ^ 2) ∧
      (∀ x, ‖mgradient I_M w x‖ ≤ needleCStar * σ * R) ∧
      (∀ x (v : TangentSpace I_M x), |mvfderiv I_M w x v| ≤ needleCStar * σ * R * ‖v‖) ∧
      (∀ x, 0 ≤ w x ∧ w x ≤ needleCStar * σ * R ^ 2) :=
  exists_needle_at_qBase.choose_spec.2.choose_spec.2.choose_spec.2.2 hσ0 hσ1 hR0 hRR

/-- Uniform sectional curvature upper bound $\Lambda := 2 C_* + 4$ (`prop:curvature-hat`). -/
def lambdaBound : ℝ := 2 * needleCStar + 4

/-- Definitional unfolding of `lambdaBound`. -/
theorem lambdaBound_def : lambdaBound = 2 * needleCStar + 4 := by rw [lambdaBound]

/-- Fixed small threshold $\tau_0 \in (0, 1)$ in Section 5 (`eq:tau`). -/
def tauZero : ℝ := 1 / 2

/-- Definitional unfolding of `tauZero`. -/
theorem tauZero_def : tauZero = 1 / 2 := by rw [tauZero]

/-- Bounds `0 < tauZero` and `tauZero < 1`. -/
theorem tauZero_bounds : 0 < tauZero ∧ tauZero < 1 := by rw [tauZero_def]; norm_num

/-! ### 2. Section 5 parameters (`eq:tau`) and ball volume choice (`eq:R-volume`) -/

/-- The clamped parameter $\tau = \min\{\varepsilon, \tau_0\}$ (`eq:tau`). -/
def tauParam (ε : ℝ) : ℝ := min ε tauZero

/-- Definitional unfolding of `tauParam`. -/
theorem tauParam_def (ε : ℝ) : tauParam ε = min ε tauZero := by rw [tauParam]

/-- Positivity of `tauParam ε` for `ε > 0`. -/
theorem tauParam_pos {ε : ℝ} (hε : 0 < ε) : 0 < tauParam ε := by
  rw [tauParam_def]; exact lt_min hε tauZero_bounds.1

/-- `tauParam ε ≤ ε`. -/
theorem tauParam_le_eps (ε : ℝ) : tauParam ε ≤ ε := by rw [tauParam_def]; exact min_le_left _ _

/-- `tauParam ε < 1`. -/
theorem tauParam_lt_one (ε : ℝ) : tauParam ε < 1 := by
  rw [tauParam_def]; exact (min_le_right _ _).trans_lt tauZero_bounds.2

/-- Equatorial band half-width $\delta = \tau / 100$ (`eq:tau`). -/
def deltaParam (ε : ℝ) : ℝ := tauParam ε / 100

/-- Definitional unfolding of `deltaParam`. -/
theorem deltaParam_def (ε : ℝ) : deltaParam ε = tauParam ε / 100 := by rw [deltaParam]

/-- Positivity `0 < deltaParam ε` for `ε > 0`. -/
theorem deltaParam_pos {ε : ℝ} (hε : 0 < ε) : 0 < deltaParam ε := by
  rw [deltaParam_def]; linarith [tauParam_pos hε]

/-- Upper bound `deltaParam ε < 1 / 100`. -/
theorem deltaParam_lt_one_div_hundred (ε : ℝ) : deltaParam ε < 1 / 100 := by
  rw [deltaParam_def]; linarith [tauParam_lt_one ε]

/-- Base conformal amplitude $a = \tau \delta / (100 (C_\beta + 1))$ (`eq:tau`). -/
def aParam (ε : ℝ) : ℝ := tauParam ε * deltaParam ε / (100 * (cBeta + 1))

/-- Definitional unfolding of `aParam`. -/
theorem aParam_def (ε : ℝ) :
    aParam ε = tauParam ε * deltaParam ε / (100 * (cBeta + 1)) := by rw [aParam]

/-- Positivity `0 < aParam ε` for `ε > 0`. -/
theorem aParam_pos {ε : ℝ} (hε : 0 < ε) : 0 < aParam ε := by
  rw [aParam_def]
  exact div_pos (mul_pos (tauParam_pos hε) (deltaParam_pos hε)) (by linarith [cBeta_pos])

/-- Strict inequality `aParam ε < deltaParam ε` (so Proposition 3.1 applies). -/
theorem aParam_lt_deltaParam {ε : ℝ} (hε : 0 < ε) : aParam ε < deltaParam ε := by
  rw [aParam_def, div_lt_iff₀ (by linarith [cBeta_pos])]
  nlinarith [tauParam_lt_one ε, deltaParam_pos hε, cBeta_pos]

/-- Needle amplitude $\sigma = \tau / (100 (C_* + 1))$ (`eq:tau`). -/
def sigmaParam (ε : ℝ) : ℝ := tauParam ε / (100 * (needleCStar + 1))

/-- Definitional unfolding of `sigmaParam`. -/
theorem sigmaParam_def (ε : ℝ) : sigmaParam ε = tauParam ε / (100 * (needleCStar + 1)) := by
  rw [sigmaParam]

/-- Positivity `0 < sigmaParam ε` for `ε > 0`. -/
theorem sigmaParam_pos {ε : ℝ} (hε : 0 < ε) : 0 < sigmaParam ε := by
  rw [sigmaParam_def]
  exact div_pos (tauParam_pos hε) (by linarith [needleCStar_gt_one])

/-- Upper bound `sigmaParam ε ≤ 1`. -/
theorem sigmaParam_le_one (ε : ℝ) : sigmaParam ε ≤ 1 := by
  rw [sigmaParam_def, div_le_one (by linarith [needleCStar_gt_one])]
  linarith [tauParam_lt_one ε, needleCStar_gt_one]

/-- Bound `needleCStar * sigmaParam ε ≤ tauParam ε / 100`. -/
theorem needleCStar_mul_sigmaParam_le {ε : ℝ} (hε : 0 < ε) :
    needleCStar * sigmaParam ε ≤ tauParam ε / 100 := by
  rw [sigmaParam_def]
  have hC : 0 < needleCStar + 1 := by linarith [needleCStar_gt_one]
  have hmul : needleCStar * (tauParam ε / (100 * (needleCStar + 1))) =
      (needleCStar / (needleCStar + 1)) * (tauParam ε / 100) := by
    field_simp [hC.ne']
  rw [hmul]
  have hfrac : needleCStar / (needleCStar + 1) ≤ 1 := (div_le_one hC).mpr (by linarith)
  nlinarith [tauParam_pos hε]

private theorem riemannianVolume_withMetric_g0_singleton (q : M) :
    TauCeti.riemannianVolume I_M (TauCeti.WithMetric g0)
      {TauCeti.WithMetric.toWithMetric g0 q} = 0 := by
  let _ := metricSpaceOfMetric g0
  set q' : TauCeti.WithMetric g0 := TauCeti.WithMetric.toWithMetric g0 q
  have hsub : ({q'} : Set (TauCeti.WithMetric g0)) ⊆
      (chartAt (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) q').source := by
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact mem_chart_source _ q'
  rw [TauCeti.riemannianVolume_apply_of_subset hsub,
    TauCeti.chartRiemannianVolume_apply q' (measurableSet_singleton q')]
  have himg : (extChartAt I_M q') '' ({q'} ∩ (extChartAt I_M q').source) ⊆
      {extChartAt I_M q' q'} := by
    rintro y ⟨x, ⟨hx, _⟩, rfl⟩
    rw [Set.mem_singleton_iff.mp hx]
    rfl
  have _ : Nontrivial E_M := by
    refine ⟨(EuclideanSpace.single 0 1, 0), (0, 0), fun h ↦ ?_⟩
    have h0 := congrArg (fun p : E_M ↦ p.1 0) h
    simp at h0
  let _ : MeasurableSpace E_M := TauCeti.extChartAtMeasurableSpaceE
  let _ : BorelSpace E_M := TauCeti.extChartAtBorelSpaceE
  exact setLIntegral_measure_zero _ _ (measure_mono_null himg (measure_singleton _))

private theorem exists_radius_closure_volume_lt {τ : ℝ} (hτ : 0 < τ) :
    ∃ R : ℝ, 0 < R ∧ R ≤ min needleRStar 1 ∧
      riemannianSetVol g0 (closure (riemannianBall g0 qBase R)) / riemannianTotalVol g0 <
        τ / 100 := by
  let _ := metricSpaceOfMetric g0
  set q' : TauCeti.WithMetric g0 := TauCeti.WithMetric.toWithMetric g0 qBase
  set μ := TauCeti.riemannianVolume I_M (TauCeti.WithMetric g0)
  let A : ℕ → Set (TauCeti.WithMetric g0) := fun n ↦ Metric.ball q' (1 / (n + 1 : ℝ))
  have hA_meas : ∀ n, NullMeasurableSet (A n) μ := fun n ↦
    Metric.isOpen_ball.measurableSet.nullMeasurableSet
  have hA_anti : Antitone A := by
    intro m n hmn x hx
    simp only [A, Metric.mem_ball] at hx ⊢
    exact hx.trans_le (by gcongr)
  have hA_inter : (⋂ n : ℕ, A n) = {q'} := by
    ext x
    simp only [Set.mem_iInter, A, Metric.mem_ball, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
      linarith [hx n]
    · rintro rfl n; rw [dist_self]; positivity
  have htend : Filter.Tendsto (fun n ↦ μ (A n)) Filter.atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top μ _⟩
    rwa [hA_inter, riemannianVolume_withMetric_g0_singleton qBase] at h
  have hvol_pos : 0 < riemannianTotalVol g0 := riemannianTotalVol_pos g0
  have htarget_pos : 0 < (τ / 100) * riemannianTotalVol g0 := by positivity
  have hev_vol : ∀ᶠ n : ℕ in Filter.atTop,
      μ (A n) < ENNReal.ofReal ((τ / 100) * riemannianTotalVol g0) :=
    htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr htarget_pos))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev_vol
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (lt_min needleRStar_pos zero_lt_one)
  let N : ℕ := max N₁ N₂
  let r : ℝ := 1 / (N + 1 : ℝ)
  let R : ℝ := r / 2
  have hr_pos : 0 < r := by positivity
  have hR_pos : 0 < R := half_pos hr_pos
  have hr_le : r ≤ min needleRStar 1 := by
    have h1 : (1 : ℝ) / (N + 1 : ℝ) ≤ 1 / (N₂ + 1 : ℝ) := by
      gcongr; exact Nat.le_max_right N₁ N₂
    exact h1.trans hN₂.le
  have hR_le : R ≤ min needleRStar 1 := by dsimp only [R]; linarith
  have hcl_sub : TauCeti.WithMetric.toWithMetric g0 '' closure (riemannianBall g0 qBase R) ⊆
      A N := by
    have heq : TauCeti.WithMetric.toWithMetric g0 '' closure (riemannianBall g0 qBase R) =
        closure (Metric.ball q' R) := by
      rw [← image_toWithMetric_riemannianBall g0 qBase R]
      have hcl := (TauCeti.WithMetric.homeomorph g0).symm.image_closure
        (riemannianBall g0 qBase R)
      simpa only [TauCeti.WithMetric.coe_homeomorph_symm] using hcl
    rw [heq]
    exact Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by dsimp only [R, r]; linarith))
  have hmeas_lt : μ (TauCeti.WithMetric.toWithMetric g0 '' closure (riemannianBall g0 qBase R)) <
      ENNReal.ofReal ((τ / 100) * riemannianTotalVol g0) :=
    (measure_mono hcl_sub).trans_lt (hN₁ N (le_max_left N₁ N₂))
  have hreal_lt : riemannianSetVol g0 (closure (riemannianBall g0 qBase R)) <
      (τ / 100) * riemannianTotalVol g0 := by
    rw [riemannianSetVol_def]
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hmeas_lt
    rwa [ENNReal.toReal_ofReal htarget_pos.le] at h
  exact ⟨R, hR_pos, hR_le, (div_lt_iff₀ hvol_pos).mpr hreal_lt⟩

/-- Chosen needle radius $R = R_\tau \le \min\{R_*, 1\}$ satisfying the small-volume bound
(`eq:R-volume`) on the closed ball $\overline{B_{g_0}(q, R)}$. -/
def rHat (ε : ℝ) (hε : 0 < ε) : ℝ :=
  (exists_radius_closure_volume_lt (tauParam_pos hε)).choose

/-- Positivity `0 < rHat ε hε`. -/
theorem rHat_pos {ε : ℝ} (hε : 0 < ε) : 0 < rHat ε hε :=
  (exists_radius_closure_volume_lt (tauParam_pos hε)).choose_spec.1

/-- `rHat ε hε ≤ needleRStar`. -/
theorem rHat_le_needleRStar {ε : ℝ} (hε : 0 < ε) : rHat ε hε ≤ needleRStar :=
  (exists_radius_closure_volume_lt (tauParam_pos hε)).choose_spec.2.1.trans (min_le_left _ _)

/-- `rHat ε hε ≤ 1`. -/
theorem rHat_le_one {ε : ℝ} (hε : 0 < ε) : rHat ε hε ≤ 1 :=
  (exists_radius_closure_volume_lt (tauParam_pos hε)).choose_spec.2.1.trans (min_le_right _ _)

/-- Closed-ball volume bound
$\mathrm{Vol}(\overline{B_{g_0}(q, R)}, g_0) / \mathrm{Vol}(M, g_0) < \tau / 100$. -/
theorem rHat_closure_volume_lt {ε : ℝ} (hε : 0 < ε) :
    riemannianSetVol g0 (closure (riemannianBall g0 qBase (rHat ε hε))) /
      riemannianTotalVol g0 < tauParam ε / 100 :=
  (exists_radius_closure_volume_lt (tauParam_pos hε)).choose_spec.2.2

/-- Open-ball volume bound (`eq:R-volume`):
$\mathrm{Vol}(B_{g_0}(q, R), g_0) / \mathrm{Vol}(M, g_0) < \tau / 100$. -/
theorem rHat_volume_lt {ε : ℝ} (hε : 0 < ε) :
    riemannianSetVol g0 (riemannianBall g0 qBase (rHat ε hε)) /
      riemannianTotalVol g0 < tauParam ε / 100 := by
  have hle : riemannianSetVol g0 (riemannianBall g0 qBase (rHat ε hε)) ≤
      riemannianSetVol g0 (closure (riemannianBall g0 qBase (rHat ε hε))) := by
    rw [riemannianSetVol_def, riemannianSetVol_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.image_mono subset_closure))
  exact (div_le_div_of_nonneg_right hle (riemannianTotalVol_pos g0).le).trans_lt
    (rHat_closure_volume_lt hε)

/-! ### 3. Needle function $w$, total conformal factor $f$, and metric $\widehat g_\tau$
(`eq:f-total`) -/

/-- The needle function $w = w_{\sigma, R}$ at $q = (N, N)$ for parameter $\varepsilon > 0$. -/
def wHat (ε : ℝ) (hε : 0 < ε) : M → ℝ :=
  (needle_at_qBase (sigmaParam_pos hε) (sigmaParam_le_one ε) (rHat_pos hε)
    (rHat_le_needleRStar hε)).choose

/-- Smoothness of `wHat ε hε`. -/
theorem contMDiff_wHat {ε : ℝ} (hε : 0 < ε) : ContMDiff I_M 𝓘(ℝ) ∞ (wHat ε hε) :=
  (needle_at_qBase (sigmaParam_pos hε) (sigmaParam_le_one ε) (rHat_pos hε)
    (rHat_le_needleRStar hε)).choose_spec.1

/-- `wHat ε hε` vanishes outside `riemannianBall g0 qBase (rHat ε hε)`. -/
theorem wHat_eq_zero_of_notMem_ball {ε : ℝ} (hε : 0 < ε) {x : M}
    (hx : x ∉ riemannianBall g0 qBase (rHat ε hε)) : wHat ε hε x = 0 :=
  (needle_at_qBase (sigmaParam_pos hε) (sigmaParam_le_one ε) (rHat_pos hε)
    (rHat_le_needleRStar hε)).choose_spec.2.1 x hx

/-- Global Hessian bounds for `wHat ε hε`. -/
theorem hessian_wHat_bounds {ε : ℝ} (hε : 0 < ε) (x : M) (v : TangentSpace I_M x) :
    -needleCStar * ‖v‖ ^ 2 ≤ hessian I_M (wHat ε hε) x v v ∧
      hessian I_M (wHat ε hε) x v v ≤ sigmaParam ε * ‖v‖ ^ 2 :=
  (needle_at_qBase (sigmaParam_pos hε) (sigmaParam_le_one ε) (rHat_pos hε)
    (rHat_le_needleRStar hε)).choose_spec.2.2.2.1 x v

/-- Global gradient norm bound for `wHat ε hε`. -/
theorem norm_mgradient_wHat_le {ε : ℝ} (hε : 0 < ε) (x : M) :
    ‖mgradient I_M (wHat ε hε) x‖ ≤ needleCStar * sigmaParam ε * rHat ε hε :=
  (needle_at_qBase (sigmaParam_pos hε) (sigmaParam_le_one ε) (rHat_pos hε)
    (rHat_le_needleRStar hε)).choose_spec.2.2.2.2.2.1 x

/-- Global $C^0$ bounds for `wHat ε hε`. -/
theorem wHat_bounds {ε : ℝ} (hε : 0 < ε) (x : M) :
    0 ≤ wHat ε hε x ∧ wHat ε hε x ≤ needleCStar * sigmaParam ε * rHat ε hε ^ 2 :=
  (needle_at_qBase (sigmaParam_pos hε) (sigmaParam_le_one ε) (rHat_pos hε)
    (rHat_le_needleRStar hε)).choose_spec.2.2.2.2.2.2.2 x

/-- The needle core radius $\rho \ge c_* \sigma R$ from part (iii) of Lemma 4.1. -/
def rhoHat (ε : ℝ) (hε : 0 < ε) : ℝ :=
  (needle_at_qBase (sigmaParam_pos hε) (sigmaParam_le_one ε) (rHat_pos hε)
    (rHat_le_needleRStar hε)).choose_spec.2.2.2.2.1.choose

/-- Lower bound `needleCStarSmall * sigmaParam ε * rHat ε hε ≤ rhoHat ε hε`. -/
theorem rhoHat_ge {ε : ℝ} (hε : 0 < ε) :
    needleCStarSmall * sigmaParam ε * rHat ε hε ≤ rhoHat ε hε :=
  (needle_at_qBase (sigmaParam_pos hε) (sigmaParam_le_one ε) (rHat_pos hε)
    (rHat_le_needleRStar hε)).choose_spec.2.2.2.2.1.choose_spec.1

/-- Strict positivity `0 < rhoHat ε hε`. -/
theorem rhoHat_pos {ε : ℝ} (hε : 0 < ε) : 0 < rhoHat ε hε :=
  lt_of_lt_of_le
    (mul_pos (mul_pos needleCStarSmall_pos (sigmaParam_pos hε)) (rHat_pos hε)) (rhoHat_ge hε)

/-- Upper bound `rhoHat ε hε < rHat ε hε`. -/
theorem rhoHat_lt_rHat {ε : ℝ} (hε : 0 < ε) : rhoHat ε hε < rHat ε hε :=
  (needle_at_qBase (sigmaParam_pos hε) (sigmaParam_le_one ε) (rHat_pos hε)
    (rHat_le_needleRStar hε)).choose_spec.2.2.2.2.1.choose_spec.2.1

/-- Core concavity of `wHat ε hε` on $B_{g_0}(q, \rho)$: $\mathrm{Hess}_{g_0} w \le -3 g_0$. -/
theorem hessian_wHat_core {ε : ℝ} (hε : 0 < ε) {x : M}
    (hx : x ∈ riemannianBall g0 qBase (rhoHat ε hε)) (v : TangentSpace I_M x) :
    hessian I_M (wHat ε hε) x v v ≤ -3 * ‖v‖ ^ 2 :=
  (needle_at_qBase (sigmaParam_pos hε) (sigmaParam_le_one ε) (rHat_pos hε)
    (rHat_le_needleRStar hε)).choose_spec.2.2.2.2.1.choose_spec.2.2 x hx v

/-- Total conformal factor $f = u_{a,\delta} + w$ (`eq:f-total`). -/
def fHat (ε : ℝ) (hε : 0 < ε) : M → ℝ :=
  uFunc (aParam ε) (deltaParam ε) + wHat ε hε

/-- Definitional unfolding of `fHat`. -/
theorem fHat_def (ε : ℝ) (hε : 0 < ε) :
    fHat ε hε = uFunc (aParam ε) (deltaParam ε) + wHat ε hε := by rw [fHat]

/-- Smoothness of the total conformal factor `fHat ε hε`. -/
theorem contMDiff_fHat {ε : ℝ} (hε : 0 < ε) : ContMDiff I_M 𝓘(ℝ) ∞ (fHat ε hε) := by
  rw [fHat_def]; exact (contMDiff_uFunc (deltaParam_pos hε)).add (contMDiff_wHat hε)

/-- The pre-pullback conformal metric $\widehat{g}_\tau = e^{2f} g_0$ (`eq:f-total`). -/
def gHat (ε : ℝ) (hε : 0 < ε) :
    Bundle.ContMDiffRiemannianMetric I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x) :=
  conformalMetric g0 (contMDiff_fHat hε)

/-- Definitional unfolding of `gHat`. -/
theorem gHat_def (ε : ℝ) (hε : 0 < ε) :
    gHat ε hε = conformalMetric g0 (contMDiff_fHat hε) := by rw [gHat]

/-! ### 4. $C^0$, gradient, and Hessian estimates (`eq:f-small`, `eq:hess-total-upper`,
`eq:hess-total-lower`) -/

private theorem aParam_le_tau_div {ε : ℝ} (hε : 0 < ε) : aParam ε ≤ tauParam ε / 10000 := by
  rw [aParam_def]
  have h1 : tauParam ε * deltaParam ε / (100 * (cBeta + 1)) ≤
      tauParam ε * deltaParam ε / 100 :=
    div_le_div_of_nonneg_left
      (mul_nonneg (tauParam_pos hε).le (deltaParam_pos hε).le) (by norm_num)
      (by linarith [cBeta_pos])
  have h2 : tauParam ε * deltaParam ε / 100 ≤ tauParam ε / 10000 := by
    nlinarith [deltaParam_lt_one_div_hundred ε, tauParam_pos hε]
  exact h1.trans h2

private theorem aParam_mul_cBeta_div_delta_le {ε : ℝ} (hε : 0 < ε) :
    aParam ε * cBeta / deltaParam ε ≤ tauParam ε / 100 := by
  have hδ : deltaParam ε ≠ 0 := (deltaParam_pos hε).ne'
  have hC : 0 < cBeta + 1 := by linarith [cBeta_pos]
  have heq : aParam ε * cBeta / deltaParam ε =
      (cBeta / (cBeta + 1)) * (tauParam ε / 100) := by
    rw [aParam_def]; field_simp [hδ]
  rw [heq]
  have hfrac : cBeta / (cBeta + 1) ≤ 1 := (div_le_one hC).mpr (by linarith)
  nlinarith [tauParam_pos hε]

/-- Uniform $C^0$ estimate (`eq:f-small`): $0 \le f \le 1/10$. -/
theorem fHat_bounds {ε : ℝ} (hε : 0 < ε) (x : M) :
    0 ≤ fHat ε hε x ∧ fHat ε hε x ≤ 1 / 10 := by
  rw [fHat_def, Pi.add_apply]
  have hu_nn := uFunc_nonneg (aParam_pos hε).le (deltaParam_pos hε) x
  have hu_le := uFunc_le (aParam_pos hε).le (deltaParam_pos hε) x
  have hw := wHat_bounds hε x
  have ha_le : aParam ε ≤ 1 / 10000 :=
    (aParam_le_tau_div hε).trans (by linarith [tauParam_lt_one ε])
  have hR_sq : rHat ε hε ^ 2 ≤ 1 := by nlinarith [rHat_pos hε, rHat_le_one hε]
  have hCs : needleCStar * sigmaParam ε ≤ 1 / 100 :=
    (needleCStar_mul_sigmaParam_le hε).trans (by linarith [tauParam_lt_one ε])
  have hCs_nn : 0 ≤ needleCStar * sigmaParam ε :=
    mul_nonneg (by linarith [needleCStar_gt_one]) (sigmaParam_pos hε).le
  have hu_small : uFunc (aParam ε) (deltaParam ε) x ≤ 1 / 20 := by
    nlinarith [aParam_pos hε, deltaParam_lt_one_div_hundred ε]
  have hw_small : wHat ε hε x ≤ 1 / 20 := by nlinarith [hw.2, hR_sq, hCs, hCs_nn]
  exact ⟨add_nonneg hu_nn hw.1, by linarith⟩

/-- Uniform gradient estimate (`eq:f-small`): $|\nabla^{g_0} f|_{g_0} \le \tau / 20$. -/
theorem norm_mgradient_fHat_le {ε : ℝ} (hε : 0 < ε) (x : M) :
    ‖mgradient I_M (fHat ε hε) x‖ ≤ tauParam ε / 20 := by
  rw [fHat_def]
  have hu_md := (contMDiff_uFunc (a := aParam ε) (deltaParam_pos hε)).mdifferentiable (by simp)
  have hw_md := (contMDiff_wHat hε).mdifferentiable (by simp)
  rw [TauCeti.Manifold.mgradient_add hu_md hw_md, Pi.add_apply]
  have hu_grad_sq := norm_sq_mgradient_uFunc_le (a := aParam ε) (deltaParam_pos hε) x
  have hu_grad : ‖mgradient I_M (uFunc (aParam ε) (deltaParam ε)) x‖ ≤ 2 * aParam ε := by
    nlinarith [norm_nonneg (mgradient I_M (uFunc (aParam ε) (deltaParam ε)) x), aParam_pos hε]
  have hw_grad : ‖mgradient I_M (wHat ε hε) x‖ ≤ tauParam ε / 100 := by
    have hCs_nn : 0 ≤ needleCStar * sigmaParam ε :=
      mul_nonneg (by linarith [needleCStar_gt_one]) (sigmaParam_pos hε).le
    nlinarith [norm_mgradient_wHat_le hε x, needleCStar_mul_sigmaParam_le hε, rHat_le_one hε]
  calc ‖mgradient I_M (uFunc (aParam ε) (deltaParam ε)) x + mgradient I_M (wHat ε hε) x‖
      ≤ ‖mgradient I_M (uFunc (aParam ε) (deltaParam ε)) x‖ + ‖mgradient I_M (wHat ε hε) x‖ :=
        norm_add_le _ _
    _ ≤ 2 * aParam ε + tauParam ε / 100 := add_le_add hu_grad hw_grad
    _ ≤ tauParam ε / 20 := by linarith [aParam_le_tau_div hε, tauParam_pos hε]

private theorem hessian_fHat_eq {ε : ℝ} (hε : 0 < ε) (x : M) (v : TangentSpace I_M x) :
    hessian I_M (fHat ε hε) x v v =
      hessian I_M (uFunc (aParam ε) (deltaParam ε)) x v v +
        hessian I_M (wHat ε hε) x v v := by
  rw [fHat_def]
  have hu2 : ContMDiff I_M 𝓘(ℝ) 2 (uFunc (aParam ε) (deltaParam ε)) :=
    (contMDiff_uFunc (deltaParam_pos hε)).of_le (by simp)
  have hw2 : ContMDiff I_M 𝓘(ℝ) 2 (wHat ε hε) := (contMDiff_wHat hε).of_le (by simp)
  rw [TauCeti.Manifold.hessian_add I_M hu2 hw2]

/-- Global upper Hessian estimate (`eq:hess-total-upper`):
$\mathrm{Hess}_{g_0} f \le (\tau / 50) g_0$. -/
theorem hessian_fHat_le {ε : ℝ} (hε : 0 < ε) (x : M) (v : TangentSpace I_M x) :
    hessian I_M (fHat ε hε) x v v ≤ (tauParam ε / 50) * ‖v‖ ^ 2 := by
  rw [hessian_fHat_eq hε x v]
  have hu := (hessian_uFunc_global (aParam_pos hε).le (deltaParam_pos hε) x v).2.1
  rw [g0_inner_eq_inner, real_inner_self_eq_norm_sq] at hu
  have h2 : sigmaParam ε ≤ tauParam ε / 100 := by
    rw [sigmaParam_def]
    exact div_le_div_of_nonneg_left (tauParam_pos hε).le (by norm_num)
      (by linarith [needleCStar_gt_one])
  nlinarith [(hessian_wHat_bounds hε x v).2, aParam_mul_cBeta_div_delta_le hε, sq_nonneg ‖v‖]

/-- Global lower Hessian estimate (`eq:hess-total-lower`):
$\mathrm{Hess}_{g_0} f \ge -(C_* + 1) g_0$. -/
theorem hessian_fHat_ge {ε : ℝ} (hε : 0 < ε) (x : M) (v : TangentSpace I_M x) :
    -(needleCStar + 1) * ‖v‖ ^ 2 ≤ hessian I_M (fHat ε hε) x v v := by
  rw [hessian_fHat_eq hε x v]
  have hu := (hessian_uFunc_global (aParam_pos hε).le (deltaParam_pos hε) x v).1
  rw [g0_inner_eq_inner, real_inner_self_eq_norm_sq] at hu
  have ha_le_one : aParam ε ≤ 1 :=
    (aParam_le_tau_div hε).trans (by linarith [tauParam_lt_one ε])
  nlinarith [(hessian_wHat_bounds hε x v).1, sq_nonneg ‖v‖]

/-- Core Hessian bound on $B_{g_0}(q, \rho)$:
$\mathrm{Hess}_{g_0} f \le (-3 + \tau / 100) g_0$. -/
theorem hessian_fHat_core {ε : ℝ} (hε : 0 < ε) {x : M}
    (hx : x ∈ riemannianBall g0 qBase (rhoHat ε hε)) (v : TangentSpace I_M x) :
    hessian I_M (fHat ε hε) x v v ≤ (-3 + tauParam ε / 100) * ‖v‖ ^ 2 := by
  rw [hessian_fHat_eq hε x v]
  have hu := (hessian_uFunc_global (aParam_pos hε).le (deltaParam_pos hε) x v).2.1
  rw [g0_inner_eq_inner, real_inner_self_eq_norm_sq] at hu
  nlinarith [hessian_wHat_core hε hx v, aParam_mul_cBeta_div_delta_le hε, sq_nonneg ‖v‖]

/-! ### 5. Proposition 5.1 (`prop:curvature-hat`) -/

private theorem mgradient_congr_of_eventuallyEq_M {f₁ f₂ : M → ℝ} {x : M}
    (hfg : f₁ =ᶠ[𝓝 x] f₂) : mgradient I_M f₁ x = mgradient I_M f₂ x := by
  refine @ext_inner_right ℝ (TangentSpace I_M x) _ _ _ _ _ fun v ↦ ?_
  rw [inner_mgradient, inner_mgradient, hfg.mvfderiv_eq]

private theorem hessian_congr_of_eventuallyEq_M {f₁ f₂ : M → ℝ} {x : M}
    (hf₁ : ContMDiffAt I_M 𝓘(ℝ) 2 f₁ x) (hf₂ : ContMDiffAt I_M 𝓘(ℝ) 2 f₂ x)
    (hfg : f₁ =ᶠ[𝓝 x] f₂) (v w : TangentSpace I_M x) :
    hessian I_M f₁ x v w = hessian I_M f₂ x v w := by
  let _ : IsManifold I_M (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hG₁ : MDifferentiableAt I_M I_M.tangent (T% (mgradient I_M f₁)) x :=
    (contMDiffAt_mgradient (n := 1)
      (by simpa only [one_add_one_eq_two] using hf₁)).mdifferentiableAt one_ne_zero
  have hG₂ : MDifferentiableAt I_M I_M.tangent (T% (mgradient I_M f₂)) x :=
    (contMDiffAt_mgradient (n := 1)
      (by simpa only [one_add_one_eq_two] using hf₂)).mdifferentiableAt one_ne_zero
  have hgrad_ev : mgradient I_M f₁ =ᶠ[𝓝 x] mgradient I_M f₂ := by
    filter_upwards [hfg.eventuallyEq_nhds] with y hy
    exact mgradient_congr_of_eventuallyEq_M hy
  rw [hessian_def, hessian_def,
    (leviCivitaConnection I_M M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hG₁ hG₂ Filter.univ_mem hgrad_ev]

private theorem sectionalCurvature_gHat_eq_gBar_of_notMem_closure {ε : ℝ} (hε : 0 < ε)
    {x : M} (hx : x ∉ closure (riemannianBall g0 qBase (rHat ε hε)))
    {u v : TangentSpace I_M x} (huv : LinearIndependent ℝ ![u, v]) :
    (gHat ε hε).sectionalCurvature x u v =
      (gBar (aParam ε) (deltaParam ε) (deltaParam_pos hε)).sectionalCurvature x u v := by
  have hev : fHat ε hε =ᶠ[𝓝 x] uFunc (aParam ε) (deltaParam ε) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    have hy_not : y ∉ riemannianBall g0 qBase (rHat ε hε) := fun hmem ↦ hy (subset_closure hmem)
    rw [fHat_def, Pi.add_apply, wHat_eq_zero_of_notMem_ball hε hy_not, add_zero]
  obtain ⟨e₁, e₂, he, _, hsec⟩ := exists_orthonormal_same_sectionalCurvature x huv
  rw [hsec (gHat ε hε), hsec (gBar (aParam ε) (deltaParam ε) (deltaParam_pos hε)),
    gHat_def, gBar_def]
  have hc1 := exp_two_mul_sectionalCurvature_conformalMetric g0
    riemannianBundle_prod_sphere_eq_g0 (contMDiff_fHat hε) x he
  have hc2 := exp_two_mul_sectionalCurvature_conformalMetric g0
    riemannianBundle_prod_sphere_eq_g0 (contMDiff_uFunc (a := aParam ε) (deltaParam_pos hε)) x he
  have hf_eq : fHat ε hε x = uFunc (aParam ε) (deltaParam ε) x := hev.eq_of_nhds
  have hdf_eq :
      mvfderiv I_M (fHat ε hε) x = mvfderiv I_M (uFunc (aParam ε) (deltaParam ε)) x :=
    hev.mvfderiv_eq
  have hgrad_eq := mgradient_congr_of_eventuallyEq_M hev
  have hf2 : ContMDiffAt I_M 𝓘(ℝ) 2 (fHat ε hε) x :=
    ((contMDiff_fHat hε).of_le (by simp)).contMDiffAt
  have hu2 : ContMDiffAt I_M 𝓘(ℝ) 2 (uFunc (aParam ε) (deltaParam ε)) x :=
    ((contMDiff_uFunc (a := aParam ε) (deltaParam_pos hε)).of_le (by simp)).contMDiffAt
  have hh1 := hessian_congr_of_eventuallyEq_M hf2 hu2 hev e₁ e₁
  have hh2 := hessian_congr_of_eventuallyEq_M hf2 hu2 hev e₂ e₂
  have hmul : Real.exp (2 * fHat ε hε x) *
        (conformalMetric g0 (contMDiff_fHat hε)).sectionalCurvature x e₁ e₂ =
      Real.exp (2 * fHat ε hε x) *
        (conformalMetric g0
          (contMDiff_uFunc (a := aParam ε) (deltaParam_pos hε))).sectionalCurvature
          x e₁ e₂ := by
    rw [hc1, hh1, hh2, hdf_eq, hgrad_eq, ← hc2, hf_eq]
  exact mul_left_cancel₀ (Real.exp_pos _).ne' hmul

/-- **Proposition 5.1 (`prop:curvature-hat`)**: for every $\varepsilon > 0$ with
$\tau = \min\{\varepsilon, \tau_0\}$, $\delta = \tau/100$, and $\Lambda = 2 C_* + 4$:
(i) $-\tau < \sec_{\widehat{g}_\tau} \le \Lambda$ everywhere on $M$;
(ii) $\sec_{\widehat{g}_\tau} > 1$ on $B_{g_0}(q, \rho)$;
(iii) $\sec_{\widehat{g}_\tau} > 0$ on $M \setminus (\Sigma_\delta \cup \overline{B_{g_0}(q, R)})$.
-/
theorem prop_curvature_hat {ε : ℝ} (hε : 0 < ε) :
    (∀ (x : M) (u v : TangentSpace I_M x), LinearIndependent ℝ ![u, v] →
      -tauParam ε < (gHat ε hε).sectionalCurvature x u v ∧
        (gHat ε hε).sectionalCurvature x u v ≤ lambdaBound) ∧
    (∀ x ∈ riemannianBall g0 qBase (rhoHat ε hε),
      ∀ (u v : TangentSpace I_M x), LinearIndependent ℝ ![u, v] →
        1 < (gHat ε hε).sectionalCurvature x u v) ∧
    (∀ x ∉ sigmaSlab (deltaParam ε) ∪ closure (riemannianBall g0 qBase (rHat ε hε)),
      ∀ (u v : TangentSpace I_M x), LinearIndependent ℝ ![u, v] →
        0 < (gHat ε hε).sectionalCurvature x u v) := by
  have hτ_pos : 0 < tauParam ε := tauParam_pos hε
  have hτ_lt : tauParam ε < 1 := tauParam_lt_one ε
  refine ⟨?_, ?_, ?_⟩
  · intro x u v huv
    obtain ⟨e₁, e₂, he, _, hsec⟩ := exists_orthonormal_same_sectionalCurvature x huv
    rw [hsec (gHat ε hε), gHat_def]
    have hconf := exp_two_mul_sectionalCurvature_conformalMetric g0
      riemannianBundle_prod_sphere_eq_g0 (contMDiff_fHat hε) x he
    have hg0 := sectionalCurvature_g0_bounds x he.linearIndependent
    have he1 : ‖e₁‖ = 1 := he.1 0
    have he2 : ‖e₂‖ = 1 := he.1 1
    have hgrad_sq : ‖mgradient I_M (fHat ε hε) x‖ ^ 2 ≤ (tauParam ε / 20) ^ 2 := by
      nlinarith [norm_mgradient_fHat_le hε x, norm_nonneg (mgradient I_M (fHat ε hε) x)]
    have hexp_ge : 1 ≤ Real.exp (2 * fHat ε hε x) :=
      Real.one_le_exp (mul_nonneg (by norm_num) (fHat_bounds hε x).1)
    constructor
    · have hh1 : hessian I_M (fHat ε hε) x e₁ e₁ ≤ tauParam ε / 50 := by
        simpa [he1] using hessian_fHat_le hε x e₁
      have hh2 : hessian I_M (fHat ε hε) x e₂ e₂ ≤ tauParam ε / 50 := by
        simpa [he2] using hessian_fHat_le hε x e₂
      have hprod : -tauParam ε < Real.exp (2 * fHat ε hε x) *
          (conformalMetric g0 (contMDiff_fHat hε)).sectionalCurvature x e₁ e₂ := by
        rw [hconf]; nlinarith [gradient_plane_terms_ge (fHat ε hε) x e₁ e₂]
      exact lt_of_mul_lt_mul_left (by nlinarith) (Real.exp_pos _).le
    · have hh1 : -(needleCStar + 1) ≤ hessian I_M (fHat ε hε) x e₁ e₁ := by
        simpa [he1] using hessian_fHat_ge hε x e₁
      have hh2 : -(needleCStar + 1) ≤ hessian I_M (fHat ε hε) x e₂ e₂ := by
        simpa [he2] using hessian_fHat_ge hε x e₂
      have hΛ : 0 ≤ lambdaBound := by rw [lambdaBound_def]; linarith [needleCStar_gt_one]
      have hprod : Real.exp (2 * fHat ε hε x) *
          (conformalMetric g0 (contMDiff_fHat hε)).sectionalCurvature x e₁ e₂ ≤ lambdaBound := by
        rw [hconf, lambdaBound_def]; linarith [gradient_plane_terms_le (fHat ε hε) x he]
      exact le_of_mul_le_mul_left (by nlinarith) (Real.exp_pos _)
  · intro x hx u v huv
    obtain ⟨e₁, e₂, he, _, hsec⟩ := exists_orthonormal_same_sectionalCurvature x huv
    rw [hsec (gHat ε hε), gHat_def]
    have hconf := exp_two_mul_sectionalCurvature_conformalMetric g0
      riemannianBundle_prod_sphere_eq_g0 (contMDiff_fHat hε) x he
    have hg0_ge := (sectionalCurvature_g0_bounds x he.linearIndependent).1
    have he1 : ‖e₁‖ = 1 := he.1 0
    have he2 : ‖e₂‖ = 1 := he.1 1
    have hh1 : hessian I_M (fHat ε hε) x e₁ e₁ ≤ -3 + tauParam ε / 100 := by
      simpa [he1] using hessian_fHat_core hε hx e₁
    have hh2 : hessian I_M (fHat ε hε) x e₂ e₂ ≤ -3 + tauParam ε / 100 := by
      simpa [he2] using hessian_fHat_core hε hx e₂
    have hgrad_sq : ‖mgradient I_M (fHat ε hε) x‖ ^ 2 ≤ (tauParam ε / 20) ^ 2 := by
      nlinarith [norm_mgradient_fHat_le hε x, norm_nonneg (mgradient I_M (fHat ε hε) x)]
    have hprod_gt : 5 < Real.exp (2 * fHat ε hε x) *
        (conformalMetric g0 (contMDiff_fHat hε)).sectionalCurvature x e₁ e₂ := by
      rw [hconf]; nlinarith [gradient_plane_terms_ge (fHat ε hε) x e₁ e₂]
    have hexp_lt : Real.exp (2 * fHat ε hε x) < 3 :=
      (Real.exp_le_exp.mpr (by linarith [(fHat_bounds hε x).2])).trans_lt
        (Real.exp_one_lt_d9.trans (by norm_num))
    exact lt_of_mul_lt_mul_left (by linarith) (Real.exp_pos _).le
  · intro x hx u v huv
    rw [sectionalCurvature_gHat_eq_gBar_of_notMem_closure hε (fun h ↦ hx (Or.inr h)) huv]
    exact sectionalCurvature_gBar_pos_of_notMem_sigmaSlab (aParam_pos hε)
      (aParam_lt_deltaParam hε) (fun h ↦ hx (Or.inl h)) huv

/-! ### 6. Closed exceptional set $\widehat S_\tau$, positivity, and relative volume
(`eq:Shat`, `eq:positive-away-hat`, `eq:relative-volume-hat`) -/

/-- The closed exceptional set
$\widehat{S}_\tau = \Sigma_\delta \cup (\overline{B_{g_0}(q, R)} \setminus B_{g_0}(q, \rho))$
(`eq:Shat`). -/
def sHat (ε : ℝ) (hε : 0 < ε) : Set M :=
  sigmaSlab (deltaParam ε) ∪
    (closure (riemannianBall g0 qBase (rHat ε hε)) \ riemannianBall g0 qBase (rhoHat ε hε))

/-- Definitional unfolding of `sHat`. -/
theorem sHat_def (ε : ℝ) (hε : 0 < ε) :
    sHat ε hε = sigmaSlab (deltaParam ε) ∪
      (closure (riemannianBall g0 qBase (rHat ε hε)) \ riemannianBall g0 qBase (rhoHat ε hε)) := by
  rw [sHat]

/-- `sHat ε hε` is closed in $M$. -/
theorem isClosed_sHat {ε : ℝ} (hε : 0 < ε) : IsClosed (sHat ε hε) := by
  rw [sHat_def]
  exact (isClosed_sigmaSlab _).union
    (isClosed_closure.sdiff (isOpen_riemannianBall g0 qBase (rhoHat ε hε)))

/-- The positive-curvature core $B_{g_0}(q, \rho)$ is disjoint from $\widehat{S}_\tau$. -/
theorem disjoint_riemannianBall_rhoHat_sHat {ε : ℝ} (hε : 0 < ε) :
    Disjoint (riemannianBall g0 qBase (rhoHat ε hε)) (sHat ε hε) := by
  rw [sHat_def]
  refine Set.disjoint_left.mpr fun x hx hmem ↦ ?_
  rcases hmem with hslab | ⟨_, hnot⟩
  · have hsub : x ∈ riemannianBall g0 qBase needleRStar := by
      rw [mem_riemannianBall] at hx ⊢
      exact hx.trans ((rhoHat_lt_rHat hε).trans_le (rHat_le_needleRStar hε))
    exact Set.disjoint_left.mp
      (disjoint_riemannianBall_needleRStar_sigmaSlab (deltaParam_lt_one_div_hundred ε).le)
      hsub hslab
  · exact hnot hx

/-- Positivity of sectional curvature away from $\widehat{S}_\tau$ (`eq:positive-away-hat`). -/
theorem sectionalCurvature_gHat_pos_of_notMem_sHat {ε : ℝ} (hε : 0 < ε) {x : M}
    (hx : x ∉ sHat ε hε) {u v : TangentSpace I_M x} (huv : LinearIndependent ℝ ![u, v]) :
    0 < (gHat ε hε).sectionalCurvature x u v := by
  have hprop := prop_curvature_hat hε
  by_cases hcore : x ∈ riemannianBall g0 qBase (rhoHat ε hε)
  · exact zero_lt_one.trans (hprop.2.1 x hcore u v huv)
  · refine hprop.2.2 x ?_ u v huv
    rintro (hslab | hcl)
    · exact hx (by rw [sHat_def]; exact Or.inl hslab)
    · exact hx (by rw [sHat_def]; exact Or.inr ⟨hcl, hcore⟩)

private theorem finrank_E_M : Module.finrank ℝ E_M = 4 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin]

private theorem riemannianSetVol_union_le (A B : Set M) :
    riemannianSetVol g0 (A ∪ B) ≤ riemannianSetVol g0 A + riemannianSetVol g0 B := by
  rw [riemannianSetVol_def, riemannianSetVol_def, riemannianSetVol_def, Set.image_union,
    ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    (measure_union_le _ _)

private theorem riemannianSetVol_mono {A B : Set M} (hAB : A ⊆ B) :
    riemannianSetVol g0 A ≤ riemannianSetVol g0 B := by
  rw [riemannianSetVol_def, riemannianSetVol_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.image_mono hAB))

/-- Relative volume bound (`eq:relative-volume-hat`):
$\mathrm{Vol}(\widehat{S}_\tau, \widehat{g}_\tau) / \mathrm{Vol}(M, \widehat{g}_\tau) < \tau$. -/
theorem relativeVol_gHat_sHat_lt {ε : ℝ} (hε : 0 < ε) :
    riemannianSetVol (gHat ε hε) (sHat ε hε) / riemannianTotalVol (gHat ε hε) < tauParam ε := by
  rw [gHat_def]
  have hrel := relativeVol_conformalMetric_le g0 (contMDiff_fHat hε) (fHat_bounds hε) (sHat ε hε)
  rw [finrank_E_M] at hrel
  have hsub : sHat ε hε ⊆ sigmaSlab (deltaParam ε) ∪
      closure (riemannianBall g0 qBase (rHat ε hε)) := by
    rw [sHat_def]; exact Set.union_subset_union_right _ Set.sdiff_subset
  have hvol_le : riemannianSetVol g0 (sHat ε hε) ≤
      riemannianSetVol g0 (sigmaSlab (deltaParam ε)) +
        riemannianSetVol g0 (closure (riemannianBall g0 qBase (rHat ε hε))) :=
    (riemannianSetVol_mono hsub).trans (riemannianSetVol_union_le _ _)
  have htot_pos : 0 < riemannianTotalVol g0 := riemannianTotalVol_pos g0
  have hdiv_le : riemannianSetVol g0 (sHat ε hε) / riemannianTotalVol g0 ≤
      riemannianSetVol g0 (sigmaSlab (deltaParam ε)) / riemannianTotalVol g0 +
        riemannianSetVol g0 (closure (riemannianBall g0 qBase (rHat ε hε))) /
          riemannianTotalVol g0 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hvol_le htot_pos.le
  have hslab_lt : riemannianSetVol g0 (sigmaSlab (deltaParam ε)) / riemannianTotalVol g0 <
      tauParam ε / 50 := by
    have h := sigmaSlab_volume_ratio_lt (deltaParam_pos hε)
      ((deltaParam_lt_one_div_hundred ε).le.trans (by norm_num))
    have hd : 2 * deltaParam ε = tauParam ε / 50 := by rw [deltaParam_def]; ring
    linarith
  have hsum_lt : riemannianSetVol g0 (sHat ε hε) / riemannianTotalVol g0 <
      tauParam ε / 50 + tauParam ε / 100 :=
    hdiv_le.trans_lt (add_lt_add hslab_lt (rHat_closure_volume_lt hε))
  have hexp_lt : Real.exp ((4 : ℝ) * (1 / 10)) < 3 :=
    (Real.exp_le_exp.mpr (by norm_num)).trans_lt (Real.exp_one_lt_d9.trans (by norm_num))
  have hτ_pos : 0 < tauParam ε := tauParam_pos hε
  have hexp_pos : 0 < Real.exp ((4 : ℝ) * (1 / 10)) := Real.exp_pos _
  have hstep : Real.exp ((4 : ℝ) * (1 / 10)) *
      (riemannianSetVol g0 (sHat ε hε) / riemannianTotalVol g0) <
      3 * (tauParam ε / 50 + tauParam ε / 100) := by
    nlinarith [div_nonneg (riemannianSetVol_nonneg g0 (sHat ε hε)) htot_pos.le]
  have hcast : ((4 : ℕ) : ℝ) * (1 / 10 : ℝ) = (4 : ℝ) * (1 / 10) := by norm_num
  rw [hcast] at hrel
  exact hrel.trans_lt (hstep.trans (by linarith))

/-! ### 7. Uniform geometry before pullback (`eq:bilipschitz`, `eq:inj-hat`) and assembly -/

/-- Pointwise bilipschitz equivalence (`eq:bilipschitz`):
$g_0 \le \widehat{g}_\tau \le e^{1/5} g_0$. -/
theorem gHat_bilipschitz {ε : ℝ} (hε : 0 < ε) (x : M) (v : TangentSpace I_M x) :
    g0.inner x v v ≤ (gHat ε hε).inner x v v ∧
      (gHat ε hε).inner x v v ≤ Real.exp (1 / 5) * g0.inner x v v := by
  rw [gHat_def, conformalMetric_inner]
  have hnn : 0 ≤ g0.inner x v v := by rw [g0_inner_eq_inner]; exact real_inner_self_nonneg
  have hf := fHat_bounds hε x
  have h1 : 1 ≤ Real.exp (2 * fHat ε hε x) := Real.one_le_exp (by linarith [hf.1])
  have h2 : Real.exp (2 * fHat ε hε x) ≤ Real.exp (1 / 5) :=
    Real.exp_le_exp.mpr (by linarith [hf.2])
  exact ⟨by nlinarith, mul_le_mul_of_nonneg_right h2 hnn⟩

/-- Uniform total-volume bounds for $\widehat{g}_\tau$ (`eq:bilipschitz`):
$\mathrm{Vol}(M, g_0) \le \mathrm{Vol}(M, \widehat{g}_\tau) \le e^{2/5} \mathrm{Vol}(M, g_0)$. -/
theorem riemannianTotalVol_gHat_bounds {ε : ℝ} (hε : 0 < ε) :
    riemannianTotalVol g0 ≤ riemannianTotalVol (gHat ε hε) ∧
      riemannianTotalVol (gHat ε hε) ≤ Real.exp (2 / 5) * riemannianTotalVol g0 := by
  rw [gHat_def]
  have h := riemannianTotalVol_conformalMetric_bounds g0 (contMDiff_fHat hε) (fHat_bounds hε)
  rw [finrank_E_M] at h
  have h0 : ((4 : ℕ) : ℝ) * 0 = 0 := by norm_num
  have h1 : ((4 : ℕ) : ℝ) * (1 / 10 : ℝ) = 2 / 5 := by norm_num
  rwa [h0, Real.exp_zero, one_mul, h1] at h

/-- Uniform diameter bounds for $\widehat{g}_\tau$ (`eq:bilipschitz`):
$\mathrm{diam}(M, g_0) \le \mathrm{diam}(M, \widehat{g}_\tau) \le e^{1/10} \mathrm{diam}(M, g_0)$.
-/
theorem riemannianDiam_gHat_bounds {ε : ℝ} (hε : 0 < ε) :
    riemannianDiam g0 ≤ riemannianDiam (gHat ε hε) ∧
      riemannianDiam (gHat ε hε) ≤ Real.exp (1 / 10) * riemannianDiam g0 := by
  rw [gHat_def]
  have h := riemannianDiam_conformalMetric_bounds g0 (contMDiff_fHat hε) (fHat_bounds hε)
  rwa [Real.exp_zero, one_mul] at h

/-- Uniform positive injectivity-radius lower bound across the entire pre-pullback family
(`eq:inj-hat`): there exists $i_0 > 0$ independent of $\varepsilon$ such that
$\mathrm{inj}(M, \widehat{g}_\tau) \ge i_0$. -/
theorem exists_injRadius_lower_bound_gHat :
    ∃ i₀ > (0 : ℝ), ∀ {ε : ℝ} (hε : 0 < ε),
      ENNReal.ofReal i₀ ≤ riemannianInjRadius (gHat ε hε) := by
  obtain ⟨i₀, hi₀, hinj⟩ := exists_injRadius_lower_bound_conformal g0
    riemannianBundle_prod_sphere_eq_g0
    (ι := {ε : ℝ // 0 < ε}) (f := fun j ↦ fHat j.1 j.2) (fun j ↦ contMDiff_fHat j.2)
    (a := 0) (b := 1 / 10) (B₁ := 1 / 20) (Λ := lambdaBound)
    (fun j x ↦ fHat_bounds j.2 x)
    (fun j x ↦ (norm_mgradient_fHat_le j.2 x).trans (by linarith [tauParam_lt_one j.1]))
    (fun j x u v huv ↦ ((prop_curvature_hat j.2).1 x u v huv).2)
  exact ⟨i₀, hi₀, fun {ε} hε ↦ by simpa only [gHat_def] using hinj ⟨ε, hε⟩⟩

/-- **Pre-pullback family assembly (Section 5 + `eq:bilipschitz` + `eq:inj-hat`)**: there exist
constants $\Lambda$ and $i_0 > 0$ independent of $\varepsilon$ such that for every $\varepsilon > 0$
there are a smooth metric $\widehat{g}$ on $M$, a closed set $\widehat{S} \subset M$, and a radius
$\rho > 0$ enjoying the curvature, core, relative-volume, volume, diameter, and injectivity-radius
estimates required before applying the radial compression diffeomorphism. -/
theorem exists_prePullback_family :
    ∃ (Λ : ℝ) (i₀ : ℝ), 0 < i₀ ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (gHat' : Bundle.ContMDiffRiemannianMetric I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x))
          (SHat : Set M) (ρ : ℝ),
          0 < ρ ∧
          IsClosed SHat ∧
          Disjoint (riemannianBall g0 qBase ρ) SHat ∧
          (∀ x ∉ SHat, ∀ u v : TangentSpace I_M x, LinearIndependent ℝ ![u, v] →
            0 < gHat'.sectionalCurvature x u v) ∧
          riemannianSetVol gHat' SHat / riemannianTotalVol gHat' < ε ∧
          (∀ x ∈ riemannianBall g0 qBase ρ, ∀ u v : TangentSpace I_M x,
            LinearIndependent ℝ ![u, v] → 1 < gHat'.sectionalCurvature x u v) ∧
          (∀ x (u v : TangentSpace I_M x), LinearIndependent ℝ ![u, v] →
            -ε < gHat'.sectionalCurvature x u v ∧ gHat'.sectionalCurvature x u v ≤ Λ) ∧
          (riemannianTotalVol g0 ≤ riemannianTotalVol gHat' ∧
            riemannianTotalVol gHat' ≤ Real.exp (2 / 5) * riemannianTotalVol g0) ∧
          (riemannianDiam g0 ≤ riemannianDiam gHat' ∧
            riemannianDiam gHat' ≤ Real.exp (1 / 10) * riemannianDiam g0) ∧
          ENNReal.ofReal i₀ ≤ riemannianInjRadius gHat' := by
  obtain ⟨i₀, hi₀, hinj⟩ := exists_injRadius_lower_bound_gHat
  refine ⟨lambdaBound, i₀, hi₀, fun {ε} hε ↦ ?_⟩
  have hprop := prop_curvature_hat hε
  refine ⟨gHat ε hε, sHat ε hε, rhoHat ε hε, rhoHat_pos hε, isClosed_sHat hε,
    disjoint_riemannianBall_rhoHat_sHat hε,
    fun x hx u v huv ↦ sectionalCurvature_gHat_pos_of_notMem_sHat hε hx huv,
    (relativeVol_gHat_sHat_lt hε).trans_le (tauParam_le_eps ε),
    hprop.2.1,
    fun x u v huv ↦
      ⟨lt_of_le_of_lt (neg_le_neg (tauParam_le_eps ε)) (hprop.1 x u v huv).1,
        (hprop.1 x u v huv).2⟩,
    riemannianTotalVol_gHat_bounds hε,
    riemannianDiam_gHat_bounds hε,
    hinj hε⟩

end Papers.arxiv_2608_20888
