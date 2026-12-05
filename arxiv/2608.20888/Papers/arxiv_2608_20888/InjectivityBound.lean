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

public import PaperLib.Geometry.Riemannian.KlingenbergInjectivity
public import Papers.arxiv_2608_20888.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Conformal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-!
# Bilipschitz Geometry, Conformal Bounds, and Injectivity Radius Lower Bounds

This module formalizes the geometric comparison estimates and the uniform injectivity-radius
lower bound from Sections 5–6 of Yuhang Liu, *Almost Positive Sectional Curvature with Bounded
Geometry on $S^2 \times S^2$* (`arXiv:2608.20888`):

* Bilipschitz distance and diameter comparison (`eq:bilipschitz`).
* Conformal volume and relative volume comparison (`eq:bilipschitz`, `eq:relative-volume-hat`).
* The conformal Levi-Civita connection formula (`eq:connection-conformal`).
* Lemma 6.1 (`lem:inj`): uniform positive lower bound on the injectivity radius of a family of
  smooth metrics with uniform bilipschitz control, uniform Christoffel bounds in a fixed finite
  atlas, and a uniform sectional curvature upper bound.
* Specialization to conformal metrics `e^{2 f_j} g_0` with uniform `C^0`, gradient, and sectional
  curvature upper bounds (`eq:inj-hat`).

All proofs use standard Lean axioms only.

## Main results

* `Papers.«arxiv-2608.20888».dist_le_mul_of_metric_le`,
  `Papers.«arxiv-2608.20888».mul_dist_le_of_le_metric`,
  `Papers.«arxiv-2608.20888».riemannianDiam_bounds_of_bilipschitz`,
  `Papers.«arxiv-2608.20888».riemannianDiam_conformalMetric_bounds`:
  bilipschitz and conformal distance/diameter bounds.
* `Papers.«arxiv-2608.20888».riemannianSetVol_conformalMetric_bounds`,
  `Papers.«arxiv-2608.20888».riemannianTotalVol_conformalMetric_bounds`,
  `Papers.«arxiv-2608.20888».relativeVol_conformalMetric_le`:
  conformal volume and relative volume comparison.
* `Papers.«arxiv-2608.20888».leviCivitaConnection_conformalMetric_apply`:
  conformal Levi-Civita connection identity (`eq:connection-conformal`).
* `Papers.«arxiv-2608.20888».lem_inj`: Lemma 6.1 (injectivity from first-order control).
* `Papers.«arxiv-2608.20888».exists_injRadius_lower_bound_conformal`: conformal injectivity-radius
  lower bound (`eq:inj-hat`).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_2608_20888

/-! ### 1. Bilipschitz distance and diameter comparison -/

section BilipschitzDistance

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [PreconnectedSpace N]

/-- If `g₁ ≤ c₂² g₀` with `0 < c₂`, then the intrinsic Riemannian distance of `g₁` is bounded
above by `c₂` times that of `g₀`. -/
theorem dist_le_mul_of_metric_le
    {g₀ g₁ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)}
    {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hle : ∀ (x : N) (v : TangentSpace I x), g₁.inner x v v ≤ c₂ ^ 2 * g₀.inner x v v)
    (x y : N) :
    (let _ := metricSpaceOfMetric g₁
     dist (TauCeti.WithMetric.toWithMetric g₁ x) (TauCeti.WithMetric.toWithMetric g₁ y)) ≤
      c₂ * (let _ := metricSpaceOfMetric g₀
        dist (TauCeti.WithMetric.toWithMetric g₀ x) (TauCeti.WithMetric.toWithMetric g₀ y)) := by
  let d₀ : ℝ :=
    let _ := metricSpaceOfMetric g₀
    dist (TauCeti.WithMetric.toWithMetric g₀ x) (TauCeti.WithMetric.toWithMetric g₀ y)
  let d₁ : ℝ :=
    let _ := metricSpaceOfMetric g₁
    dist (TauCeti.WithMetric.toWithMetric g₁ x) (TauCeti.WithMetric.toWithMetric g₁ y)
  change d₁ ≤ c₂ * d₀
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : d₀ < d₀ + ε / c₂ := by linarith [div_pos hε hc₂]
  have ⟨γ, hγ0, hγ1, hγ_c1, hγ_len⟩ :
      ∃ γ : ℝ → TauCeti.WithMetric g₀,
        γ 0 = TauCeti.WithMetric.toWithMetric g₀ x ∧
        γ 1 = TauCeti.WithMetric.toWithMetric g₀ y ∧
        ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) ∧
        pathELength I γ 0 1 < ENNReal.ofReal (d₀ + ε / c₂) := by
    let _ := metricSpaceOfMetric g₀
    have _ := isRiemannianManifold_ofMetric g₀
    exact TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt I hlt
  let φ := TauCeti.WithMetric.diffeomorphWithMetric g₀ g₁ ∞
  let γ₁ : ℝ → TauCeti.WithMetric g₁ := φ ∘ γ
  have hγ₁_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ₁ (Icc 0 1) :=
    (φ.contMDiff.of_le (by simp)).comp_contMDiffOn hγ_c1
  have hγ₁0 : γ₁ 0 = TauCeti.WithMetric.toWithMetric g₁ x := by
    simp [γ₁, φ, hγ0]
  have hγ₁1 : γ₁ 1 = TauCeti.WithMetric.toWithMetric g₁ y := by
    simp [γ₁, φ, hγ1]
  have hlen_le : pathELength I γ₁ 0 1 ≤ ENNReal.ofReal c₂ * pathELength I γ 0 1 := by
    rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
      ((hγ_c1 t (Ioo_subset_Icc_self ht)).contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt
        one_ne_zero
    have hφ_md : MDifferentiableAt I I φ (γ t) := φ.contMDiff.mdifferentiable (by simp) (γ t)
    have hcomp : mfderiv 𝓘(ℝ, ℝ) I γ₁ t 1 = mfderiv 𝓘(ℝ, ℝ) I γ t 1 := by
      have hc := mfderiv_comp_apply t hφ_md hγ_md (1 : ℝ)
      rw [TauCeti.WithMetric.mfderiv_diffeomorphWithMetric] at hc
      exact hc
    set v₀ : TangentSpace I (γ t) := mfderiv 𝓘(ℝ, ℝ) I γ t 1
    set v₁ : TangentSpace I (γ₁ t) := mfderiv 𝓘(ℝ, ℝ) I γ₁ t 1
    have hnorm : ‖v₁‖ ≤ c₂ * ‖v₀‖ := by
      have hsq : ‖v₁‖ ^ 2 ≤ (c₂ * ‖v₀‖) ^ 2 := by
        rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          TauCeti.WithMetric.inner_def, TauCeti.WithMetric.inner_def,
          TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
          TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
        have hbase : (γ₁ t).ofWithMetric = (γ t).ofWithMetric := by simp [γ₁, φ]
        have hv : (v₁ : E) = (v₀ : E) := hcomp
        change g₁.inner (γ₁ t).ofWithMetric v₁ v₁ ≤ c₂ ^ 2 * g₀.inner (γ t).ofWithMetric v₀ v₀
        rw [hbase, show (v₁ : TangentSpace I (γ t).ofWithMetric) = v₀ from hv]
        exact hle (γ t).ofWithMetric v₀
      nlinarith [norm_nonneg v₁, mul_nonneg hc₂.le (norm_nonneg v₀)]
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc₂.le]
    exact ENNReal.ofReal_le_ofReal hnorm
  have hbound_enn : pathELength I γ₁ 0 1 ≤ ENNReal.ofReal (c₂ * (d₀ + ε / c₂)) := by
    calc pathELength I γ₁ 0 1
        ≤ ENNReal.ofReal c₂ * pathELength I γ 0 1 := hlen_le
      _ ≤ ENNReal.ofReal c₂ * ENNReal.ofReal (d₀ + ε / c₂) := by gcongr
      _ = ENNReal.ofReal (c₂ * (d₀ + ε / c₂)) := (ENNReal.ofReal_mul hc₂.le).symm
  have hd₁_le : d₁ ≤ (pathELength I γ₁ 0 1).toReal := by
    let _ := metricSpaceOfMetric g₁
    have _ := isRiemannianManifold_ofMetric g₁
    exact TauCeti.IsRiemannianManifold.dist_le_toReal_pathELength I hγ₁_c1 hγ₁0 hγ₁1 zero_le_one
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound_enn)
  have hnonneg : 0 ≤ c₂ * (d₀ + ε / c₂) := by
    have hd₀_nn : 0 ≤ d₀ := by
      let _ := metricSpaceOfMetric g₀
      exact dist_nonneg
    exact mul_nonneg hc₂.le (by linarith [div_pos hε hc₂])
  have htoReal : (pathELength I γ₁ 0 1).toReal ≤ c₂ * (d₀ + ε / c₂) := by
    calc (pathELength I γ₁ 0 1).toReal
        ≤ (ENNReal.ofReal (c₂ * (d₀ + ε / c₂))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_enn
      _ = c₂ * (d₀ + ε / c₂) := ENNReal.toReal_ofReal hnonneg
  have hmul : c₂ * (d₀ + ε / c₂) = c₂ * d₀ + ε := by field_simp [hc₂.ne']
  linarith

/-- If `c₁² g₀ ≤ g₁` with `0 < c₁`, then `c₁` times the `g₀`-distance is bounded above by the
`g₁`-distance. -/
theorem mul_dist_le_of_le_metric
    {g₀ g₁ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)}
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hle : ∀ (x : N) (v : TangentSpace I x), c₁ ^ 2 * g₀.inner x v v ≤ g₁.inner x v v)
    (x y : N) :
    c₁ * (let _ := metricSpaceOfMetric g₀
        dist (TauCeti.WithMetric.toWithMetric g₀ x) (TauCeti.WithMetric.toWithMetric g₀ y)) ≤
      (let _ := metricSpaceOfMetric g₁
       dist (TauCeti.WithMetric.toWithMetric g₁ x) (TauCeti.WithMetric.toWithMetric g₁ y)) := by
  have hinv : ∀ (z : N) (v : TangentSpace I z), g₀.inner z v v ≤ c₁⁻¹ ^ 2 * g₁.inner z v v := by
    intro z v
    have h1 := hle z v
    have hc1sq : 0 < c₁ ^ 2 := sq_pos_of_pos hc₁
    rw [inv_pow]
    exact (le_inv_mul_iff₀ hc1sq).mpr h1
  have h := dist_le_mul_of_metric_le (inv_pos.mpr hc₁) hinv x y
  exact (le_inv_mul_iff₀ hc₁).mp h

/-- Bilipschitz diameter comparison (`eq:bilipschitz`): if `c₁² g₀ ≤ g₁ ≤ c₂² g₀` with
`0 < c₁, c₂`, then `c₁ diam(g₀) ≤ diam(g₁) ≤ c₂ diam(g₀)`. -/
theorem riemannianDiam_bounds_of_bilipschitz
    {g₀ g₁ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)}
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbilip : ∀ (x : N) (v : TangentSpace I x),
      c₁ ^ 2 * g₀.inner x v v ≤ g₁.inner x v v ∧ g₁.inner x v v ≤ c₂ ^ 2 * g₀.inner x v v) :
    c₁ * riemannianDiam g₀ ≤ riemannianDiam g₁ ∧ riemannianDiam g₁ ≤ c₂ * riemannianDiam g₀ := by
  constructor
  · have hle : riemannianDiam g₀ ≤ c₁⁻¹ * riemannianDiam g₁ := by
      rw [riemannianDiam_def, riemannianDiam_def]
      let _ := metricSpaceOfMetric g₀
      refine Metric.diam_le_of_forall_dist_le
        (mul_nonneg (inv_nonneg.mpr hc₁.le) (by
          let _ := metricSpaceOfMetric g₁
          exact Metric.diam_nonneg)) fun p _ q _ ↦ ?_
      have hd := mul_dist_le_of_le_metric hc₁ (fun z v ↦ (hbilip z v).1) p.ofWithMetric
        q.ofWithMetric
      have hdm :
          (let _ := metricSpaceOfMetric g₁
           dist (TauCeti.WithMetric.toWithMetric g₁ p.ofWithMetric)
             (TauCeti.WithMetric.toWithMetric g₁ q.ofWithMetric)) ≤
            (let _ := metricSpaceOfMetric g₁
             Metric.diam (Set.univ : Set (TauCeti.WithMetric g₁))) := by
        let _ := metricSpaceOfMetric g₁
        exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
      have hp : TauCeti.WithMetric.toWithMetric g₀ p.ofWithMetric = p :=
        TauCeti.WithMetric.toWithMetric_ofWithMetric g₀ p
      have hq : TauCeti.WithMetric.toWithMetric g₀ q.ofWithMetric = q :=
        TauCeti.WithMetric.toWithMetric_ofWithMetric g₀ q
      have h1 : c₁ * dist p q ≤
          (let _ := metricSpaceOfMetric g₁
           Metric.diam (Set.univ : Set (TauCeti.WithMetric g₁))) := by
        calc c₁ * dist p q
            = c₁ * dist (TauCeti.WithMetric.toWithMetric g₀ p.ofWithMetric)
                (TauCeti.WithMetric.toWithMetric g₀ q.ofWithMetric) := by rw [hp, hq]
          _ ≤ _ := hd
          _ ≤ _ := hdm
      exact (le_inv_mul_iff₀ hc₁).mpr h1
    exact (le_inv_mul_iff₀ hc₁).mp hle
  · rw [riemannianDiam_def, riemannianDiam_def]
    let _ := metricSpaceOfMetric g₁
    refine Metric.diam_le_of_forall_dist_le
      (mul_nonneg hc₂.le (by
        let _ := metricSpaceOfMetric g₀
        exact Metric.diam_nonneg)) fun p _ q _ ↦ ?_
    have hd := dist_le_mul_of_metric_le hc₂ (fun z v ↦ (hbilip z v).2) p.ofWithMetric
      q.ofWithMetric
    have hdm :
        (let _ := metricSpaceOfMetric g₀
         dist (TauCeti.WithMetric.toWithMetric g₀ p.ofWithMetric)
           (TauCeti.WithMetric.toWithMetric g₀ q.ofWithMetric)) ≤
          (let _ := metricSpaceOfMetric g₀
           Metric.diam (Set.univ : Set (TauCeti.WithMetric g₀))) := by
      let _ := metricSpaceOfMetric g₀
      exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
    have hp : TauCeti.WithMetric.toWithMetric g₁ p.ofWithMetric = p :=
      TauCeti.WithMetric.toWithMetric_ofWithMetric g₁ p
    have hq : TauCeti.WithMetric.toWithMetric g₁ q.ofWithMetric = q :=
      TauCeti.WithMetric.toWithMetric_ofWithMetric g₁ q
    calc dist p q
        = dist (TauCeti.WithMetric.toWithMetric g₁ p.ofWithMetric)
            (TauCeti.WithMetric.toWithMetric g₁ q.ofWithMetric) := by rw [hp, hq]
      _ ≤ _ := hd
      _ ≤ _ := mul_le_mul_of_nonneg_left hdm hc₂.le

/-- Conformal diameter comparison (`eq:bilipschitz`): if `a ≤ f ≤ b`, then
`e^a diam(g₀) ≤ diam(e^{2f} g₀) ≤ e^b diam(g₀)`. -/
theorem riemannianDiam_conformalMetric_bounds
    (g₀ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    {f : N → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {a b : ℝ}
    (hfab : ∀ x : N, a ≤ f x ∧ f x ≤ b) :
    Real.exp a * riemannianDiam g₀ ≤ riemannianDiam (conformalMetric g₀ hf) ∧
      riemannianDiam (conformalMetric g₀ hf) ≤ Real.exp b * riemannianDiam g₀ := by
  refine riemannianDiam_bounds_of_bilipschitz (Real.exp_pos a) (Real.exp_pos b) fun x v ↦ ?_
  rw [conformalMetric_inner]
  have hnn : 0 ≤ g₀.inner x v v := by
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
    exact real_inner_self_nonneg (x := v)
  have h1 : Real.exp a ^ 2 ≤ Real.exp (2 * f x) := by
    rw [sq, ← Real.exp_add, ← two_mul]
    exact Real.exp_le_exp.mpr (by linarith [(hfab x).1])
  have h2 : Real.exp (2 * f x) ≤ Real.exp b ^ 2 := by
    rw [sq, ← Real.exp_add, ← two_mul]
    exact Real.exp_le_exp.mpr (by linarith [(hfab x).2])
  exact ⟨mul_le_mul_of_nonneg_right h1 hnn, mul_le_mul_of_nonneg_right h2 hnn⟩

end BilipschitzDistance

/-! ### 2. Conformal volume and relative volume comparison -/

section ConformalVolume

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [CompactSpace N]

/-- Conformal volume comparison for any subset `S ⊆ N` (`eq:bilipschitz`): if `a ≤ f ≤ b` on a
compact manifold of dimension `d = finrank ℝ E`, then
`e^{d a} Vol_{g₀}(S) ≤ Vol_{e^{2f} g₀}(S) ≤ e^{d b} Vol_{g₀}(S)`. -/
theorem riemannianSetVol_conformalMetric_bounds
    (g₀ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    {f : N → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {a b : ℝ}
    (hfab : ∀ x : N, a ≤ f x ∧ f x ≤ b) (S : Set N) :
    Real.exp ((Module.finrank ℝ E : ℝ) * a) * riemannianSetVol g₀ S ≤
        riemannianSetVol (conformalMetric g₀ hf) S ∧
      riemannianSetVol (conformalMetric g₀ hf) S ≤
        Real.exp ((Module.finrank ℝ E : ℝ) * b) * riemannianSetVol g₀ S := by
  rw [conformalMetric_def]
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set hfun : N → ℝ := fun x ↦ Real.exp (2 * f x)
  have hh : ContMDiff I 𝓘(ℝ) ∞ hfun :=
    (Real.contDiff_exp.of_le le_top).contMDiff.comp (contMDiff_const.mul hf)
  have hh_pos : ∀ x, 0 < hfun x := fun x ↦ Real.exp_pos (2 * f x)
  set g := g₀.rescale hfun hh hh_pos
  set μ₀ := TauCeti.riemannianVolume I (TauCeti.WithMetric g₀)
  set μ₁ := TauCeti.riemannianVolume I (TauCeti.WithMetric g)
  set ρ : TauCeti.WithMetric g₀ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (hfun x.ofWithMetric ^ (d / 2))
  let e : TauCeti.WithMetric g₀ ≃ᵐ TauCeti.WithMetric g :=
    ((TauCeti.WithMetric.homeomorph g₀).trans
      (TauCeti.WithMetric.homeomorph g).symm).toMeasurableEquiv
  have hvol : μ₁ = (μ₀.withDensity ρ).map e := by
    have he_fun : (e : TauCeti.WithMetric g₀ → TauCeti.WithMetric g) =
        fun x ↦ TauCeti.WithMetric.toWithMetric g x.ofWithMetric := funext fun _ ↦ by simp [e]
    rw [he_fun]
    exact TauCeti.WithMetric.riemannianVolume_rescale (g := g₀) (hf := hh) (hf_pos := hh_pos)
  have hρ_eq : ∀ x : TauCeti.WithMetric g₀,
      ρ x = ENNReal.ofReal (Real.exp (d * f x.ofWithMetric)) := by
    intro x
    simp only [ρ, hfun, ← Real.exp_mul]
    congr 2
    ring
  have hρ_le : ∀ x, ENNReal.ofReal (Real.exp (d * a)) ≤ ρ x ∧
      ρ x ≤ ENNReal.ofReal (Real.exp (d * b)) := fun x ↦ by
    rw [hρ_eq]
    have hd_nn : 0 ≤ d := Nat.cast_nonneg _
    exact ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hfab _).1 hd_nn)),
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hfab _).2 hd_nn))⟩
  have hle_lo : ENNReal.ofReal (Real.exp (d * a)) • μ₀ ≤ μ₀.withDensity ρ := by
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hA]
    calc ENNReal.ofReal (Real.exp (d * a)) * μ₀ A
        = ∫⁻ _ in A, ENNReal.ofReal (Real.exp (d * a)) ∂μ₀ := by simp
      _ ≤ ∫⁻ x in A, ρ x ∂μ₀ := setLIntegral_mono' hA fun x _ ↦ (hρ_le x).1
  have hle_hi : μ₀.withDensity ρ ≤ ENNReal.ofReal (Real.exp (d * b)) • μ₀ := by
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hA]
    calc ∫⁻ x in A, ρ x ∂μ₀
        ≤ ∫⁻ _ in A, ENNReal.ofReal (Real.exp (d * b)) ∂μ₀ :=
          setLIntegral_mono' hA fun x _ ↦ (hρ_le x).2
      _ = ENNReal.ofReal (Real.exp (d * b)) * μ₀ A := by simp
  have hpre : e ⁻¹' (TauCeti.WithMetric.toWithMetric g '' S) =
      TauCeti.WithMetric.toWithMetric g₀ '' S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, e, Homeomorph.toMeasurableEquiv_coe,
      Homeomorph.trans_apply, TauCeti.WithMetric.coe_homeomorph,
      TauCeti.WithMetric.coe_homeomorph_symm]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact ⟨y, hy, by
        have h1 := congrArg TauCeti.WithMetric.ofWithMetric hyx
        simpa using TauCeti.WithMetric.ofWithMetric_injective (by simpa using h1)⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
  have hmeas_eq : μ₁ (TauCeti.WithMetric.toWithMetric g '' S) =
      (μ₀.withDensity ρ) (TauCeti.WithMetric.toWithMetric g₀ '' S) := by
    rw [hvol, e.map_apply, hpre]
  have hlo_enn :
      ENNReal.ofReal (Real.exp (d * a)) * μ₀ (TauCeti.WithMetric.toWithMetric g₀ '' S) ≤
        μ₁ (TauCeti.WithMetric.toWithMetric g '' S) := by
    rw [hmeas_eq]
    exact Measure.le_iff'.mp hle_lo _
  have hhi_enn :
      μ₁ (TauCeti.WithMetric.toWithMetric g '' S) ≤
        ENNReal.ofReal (Real.exp (d * b)) * μ₀ (TauCeti.WithMetric.toWithMetric g₀ '' S) := by
    rw [hmeas_eq]
    exact Measure.le_iff'.mp hle_hi _
  have hμ₀_ne : μ₀ (TauCeti.WithMetric.toWithMetric g₀ '' S) ≠ ⊤ := measure_ne_top _ _
  have hμ₁_ne : μ₁ (TauCeti.WithMetric.toWithMetric g '' S) ≠ ⊤ := measure_ne_top _ _
  rw [riemannianSetVol_def, riemannianSetVol_def]
  constructor
  · have h := ENNReal.toReal_mono hμ₁_ne hlo_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
  · have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ₀_ne) hhi_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h

/-- Conformal total volume comparison (`eq:bilipschitz`): if `a ≤ f ≤ b`, then
`e^{d a} Vol(N, g₀) ≤ Vol(N, e^{2f} g₀) ≤ e^{d b} Vol(N, g₀)`. -/
theorem riemannianTotalVol_conformalMetric_bounds
    (g₀ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    {f : N → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {a b : ℝ}
    (hfab : ∀ x : N, a ≤ f x ∧ f x ≤ b) :
    Real.exp ((Module.finrank ℝ E : ℝ) * a) * riemannianTotalVol g₀ ≤
        riemannianTotalVol (conformalMetric g₀ hf) ∧
      riemannianTotalVol (conformalMetric g₀ hf) ≤
        Real.exp ((Module.finrank ℝ E : ℝ) * b) * riemannianTotalVol g₀ := by
  simpa only [riemannianSetVol_univ] using
    riemannianSetVol_conformalMetric_bounds g₀ hf hfab Set.univ

/-- Relative conformal volume comparison (`eq:relative-volume-hat`): if `0 ≤ f ≤ b` on a nonempty
compact manifold `N` of dimension `d`, then
`Vol_{e^{2f} g₀}(S) / Vol(N, e^{2f} g₀) ≤ e^{d b} (Vol_{g₀}(S) / Vol(N, g₀))`. -/
theorem relativeVol_conformalMetric_le [Nonempty N]
    (g₀ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    {f : N → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {b : ℝ}
    (hfb : ∀ x : N, 0 ≤ f x ∧ f x ≤ b) (S : Set N) :
    riemannianSetVol (conformalMetric g₀ hf) S / riemannianTotalVol (conformalMetric g₀ hf) ≤
      Real.exp ((Module.finrank ℝ E : ℝ) * b) *
        (riemannianSetVol g₀ S / riemannianTotalVol g₀) := by
  have hnum := (riemannianSetVol_conformalMetric_bounds g₀ hf hfb S).2
  have hden := (riemannianTotalVol_conformalMetric_bounds g₀ hf hfb).1
  simp only [mul_zero, Real.exp_zero, one_mul] at hden
  have hv₀ : 0 < riemannianTotalVol g₀ := riemannianTotalVol_pos g₀
  have hv₁ : 0 < riemannianTotalVol (conformalMetric g₀ hf) := lt_of_lt_of_le hv₀ hden
  calc riemannianSetVol (conformalMetric g₀ hf) S / riemannianTotalVol (conformalMetric g₀ hf)
      ≤ (Real.exp ((Module.finrank ℝ E : ℝ) * b) * riemannianSetVol g₀ S) /
          riemannianTotalVol (conformalMetric g₀ hf) :=
        div_le_div_of_nonneg_right hnum hv₁.le
    _ ≤ (Real.exp ((Module.finrank ℝ E : ℝ) * b) * riemannianSetVol g₀ S) /
          riemannianTotalVol g₀ :=
        div_le_div_of_nonneg_left
          (mul_nonneg (Real.exp_pos _).le (riemannianSetVol_nonneg g₀ S)) hv₀ hden
    _ = Real.exp ((Module.finrank ℝ E : ℝ) * b) *
          (riemannianSetVol g₀ S / riemannianTotalVol g₀) := by
        rw [mul_div_assoc]

end ConformalVolume

/-! ### 3. Conformal Levi-Civita connection (`eq:connection-conformal`) -/

section ConformalConnection

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- Conformal Levi-Civita connection formula (`eq:connection-conformal`): for $\widetilde{g} =
e^{2f} g_0$,
$\widetilde{\nabla}_X Y = \nabla^0_X Y + df(X)\, Y + df(Y)\, X - g_0(X, Y)\,\nabla^0 f$. -/
theorem leviCivitaConnection_conformalMetric_apply
    [inst : RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
    (g₀ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (hg₀ : RiemannianBundle.g = g₀.toRiemannianMetric)
    {f : N → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {Y : Π x : N, TangentSpace I x} {x : N} (hY : MDiffAt (T% Y) x)
    (X : TangentSpace I x) :
    (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) :=
        ⟨(conformalMetric g₀ hf).toRiemannianMetric⟩;
      CovariantDerivative.leviCivitaConnection I N Y x X) =
      CovariantDerivative.leviCivitaConnection I N Y x X +
        mvfderiv I f x X • Y x + mvfderiv I f x (Y x) • X -
        g₀.inner x X (Y x) • TauCeti.Manifold.mgradient I f x := by
  obtain ⟨_⟩ := inst
  subst hg₀
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
  have hres := Bundle.ContMDiffRiemannianMetric.leviCivitaConnection_rescale_apply g₀ (by simp)
    (f := fun y ↦ Real.exp (2 * f y))
    ((Real.contDiff_exp.of_le le_top).contMDiff.comp (contMDiff_const.mul hf))
    (fun y ↦ Real.exp_pos (2 * f y)) hY X
  rw [conformalMetric_def]
  refine hres.trans ?_
  rw [TauCeti.Manifold.conformalConnectionTensor_exp_two_mul_apply]
  have hsymm : inner ℝ (Y x) X = g₀.inner x X (Y x) := g₀.symm x (Y x) X
  rw [hsymm]
  abel

end ConformalConnection

/-! ### 4. Lemma 6.1 (`lem:inj`): uniform injectivity radius lower bound -/

section Lemma61

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- On `TauCeti.WithMetric g`, the chart Christoffel map at `toWithMetric g p` agrees with the
Christoffel map of `g` on `N` at `p`. -/
private theorem christoffelMap_withMetric_eq
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (p : N) {x : TauCeti.WithMetric g}
    (hx : x ∈ (trivializationAt E (TangentSpace I) (TauCeti.WithMetric.toWithMetric g p)).baseSet)
    (v w : E) :
    TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
      ((CovariantDerivative.leviCivitaConnection I
        (TauCeti.WithMetric g)).isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) (TauCeti.WithMetric.toWithMetric g p)).baseSet))
      x v w =
    (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
     TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
      ((CovariantDerivative.leviCivitaConnection I N).isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) p).baseSet))
      x.ofWithMetric v w) := by
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  set e' := trivializationAt E (TangentSpace I) (TauCeti.WithMetric.toWithMetric g p)
  set e := trivializationAt E (TangentSpace I) p
  have hx' : x.ofWithMetric ∈ e.baseSet := by
    simpa [e', e, TauCeti.WithMetric.mem_chartAt_source_iff] using hx
  have hinv_of : ∀ y : TauCeti.WithMetric g,
      (mfderiv I I (TauCeti.WithMetric.ofWithMetric (g := g)) y).IsInvertible := fun y ↦ by
    have h := (TauCeti.WithMetric.diffeomorph g ∞).isInvertible_mfderiv (x := y) (by simp)
    rwa [TauCeti.WithMetric.coe_diffeomorph] at h
  have hiso : TauCeti.IsLocalRiemannianIsometry I I (TauCeti.WithMetric.ofWithMetric (g := g)) :=
    { contMDiff := TauCeti.WithMetric.contMDiff_ofWithMetric
      isInvertible_mfderiv := hinv_of
      inner_mfderiv := fun y u₁ u₂ ↦ (TauCeti.WithMetric.inner_def y u₁ u₂).symm }
  have hsymm_eq : ∀ (y : TauCeti.WithMetric g), y ∈ e'.baseSet → ∀ u : E,
      e'.symm y u = e.symm y.ofWithMetric u := by
    intro y hy u
    have hy' : y.ofWithMetric ∈ e.baseSet := by
      simpa [e', e, TauCeti.WithMetric.mem_chartAt_source_iff] using hy
    have h1 := TauCeti.WithMetric.trivializationAt_linearEquivAt_symm_apply
      (TauCeti.WithMetric.toWithMetric g p) y hy hy' u
    simpa [e', e, Trivialization.symmL_apply, hy, hy'] using h1
  have hpull : (fun y : TauCeti.WithMetric g ↦ e'.symm y v) =ᶠ[𝓝 x]
      VectorField.mpullback I I (TauCeti.WithMetric.ofWithMetric (g := g))
        (fun z : N ↦ e.symm z v) := by
    filter_upwards [e'.open_baseSet.mem_nhds hx] with y hy
    symm
    refine (hiso.mpullback_apply_eq_iff (fun z : N ↦ e.symm z v) (e'.symm y v)).2 ?_
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply, hsymm_eq y hy v]
  have hY_md : MDiffAt (T% (fun z : N ↦ e.symm z v)) x.ofWithMetric := by
    rw [e.mdifferentiableAt_section_iff I _ hx']
    have hev : (fun z : N ↦ (e ⟨z, e.symm z v⟩).2) =ᶠ[𝓝 x.ofWithMetric] fun _ ↦ v := by
      filter_upwards [e.open_baseSet.mem_nhds hx'] with z hz
      exact congrArg Prod.snd (e.apply_mk_symm hz v)
    exact mdifferentiableAt_const.congr_of_eventuallyEq hev
  have hY'_md : MDifferentiableAt I I.tangent
      (T% (fun y : TauCeti.WithMetric g ↦ e'.symm y v)) x := by
    rw [e'.mdifferentiableAt_section_iff I _ hx]
    have hev : (fun y : TauCeti.WithMetric g ↦ (e' ⟨y, e'.symm y v⟩).2) =ᶠ[𝓝 x] fun _ ↦ v := by
      filter_upwards [e'.open_baseSet.mem_nhds hx] with y hy
      exact congrArg Prod.snd (e'.apply_mk_symm hy v)
    exact mdifferentiableAt_const.congr_of_eventuallyEq hev
  have hcov_eq := hiso.mfderiv_leviCivitaConnection_mpullback hY_md (e'.symm x w)
  rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at hcov_eq
  have hcongr :
      CovariantDerivative.leviCivitaConnection I (TauCeti.WithMetric g)
          (fun y ↦ e'.symm y v) x (e'.symm x w) =
        CovariantDerivative.leviCivitaConnection I (TauCeti.WithMetric g)
          (VectorField.mpullback I I (TauCeti.WithMetric.ofWithMetric (g := g))
            (fun z : N ↦ e.symm z v)) x (e'.symm x w) := by
    have h1 := ((CovariantDerivative.leviCivitaConnection I
      (TauCeti.WithMetric g)).isCovariantDerivativeOnUniv).congr_of_eventuallyEq
      hY'_md (hiso.mdifferentiableAt_mpullback hY_md) univ_mem hpull
    exact congrArg (fun L ↦ L (e'.symm x w)) h1
  have hleft :
      e'.symm x (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
        ((CovariantDerivative.leviCivitaConnection I
          (TauCeti.WithMetric g)).isCovariantDerivativeOn (s := e'.baseSet)) x v w) =
      e.symm x.ofWithMetric (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
        ((CovariantDerivative.leviCivitaConnection I N).isCovariantDerivativeOn
          (s := e.baseSet)) x.ofWithMetric v w) := by
    rw [← TauCeti.Manifold.covariantDerivative_symm_apply_symm _ _ hx,
      ← TauCeti.Manifold.covariantDerivative_symm_apply_symm _ _ hx', hcongr, hcov_eq,
      hsymm_eq x hx w]
  rw [hsymm_eq x hx] at hleft
  have h2 := congrArg (fun z ↦ e.continuousLinearMapAt ℝ x.ofWithMetric z) hleft
  simpa only [← e.symmL_apply (R := ℝ) hx', e.continuousLinearMapAt_symmL hx'] using h2

/-- Sectional curvature on `TauCeti.WithMetric g` agrees with `g.sectionalCurvature`. -/
private theorem sectionalCurvature_withMetric_eq [T2Space N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (x : TauCeti.WithMetric g) (u v : TangentSpace I x) :
    let _ : T2Space (TauCeti.WithMetric g) :=
      (TauCeti.WithMetric.homeomorph g).isEmbedding.t2Space
    (CovariantDerivative.leviCivitaConnection I (TauCeti.WithMetric g)).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x u v =
      g.sectionalCurvature x.ofWithMetric u v := by
  let _ : T2Space (TauCeti.WithMetric g) :=
    (TauCeti.WithMetric.homeomorph g).isEmbedding.t2Space
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have hiso : TauCeti.IsLocalRiemannianIsometry I I (TauCeti.WithMetric.ofWithMetric (g := g)) :=
    { contMDiff := TauCeti.WithMetric.contMDiff_ofWithMetric
      isInvertible_mfderiv := fun y ↦ by
        have h1 := (TauCeti.WithMetric.diffeomorph g ∞).isInvertible_mfderiv (x := y) (by simp)
        rwa [TauCeti.WithMetric.coe_diffeomorph] at h1
      inner_mfderiv := fun y u₁ u₂ ↦ (TauCeti.WithMetric.inner_def y u₁ u₂).symm }
  have h := (hiso.sectionalCurvature_mfderiv x u v).symm
  rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at h
  exact h.trans (Bundle.ContMDiffRiemannianMetric.sectionalCurvature_def g x.ofWithMetric u v).symm

/-- Uniform ellipticity of a smooth metric `g_ref` on a compact subset `K` of a chart domain
`(chartAt H p).source`: there exist `m > 0` and `M > 0` such that
`m ‖w‖² ≤ g_ref(e.symmL x w, e.symmL x w) ≤ M ‖w‖²` for all `x ∈ K` and `w : E`. -/
private theorem exists_ellipticity_bounds_on_compact
    (g_ref : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (p : N) {K : Set N} (hK : IsCompact K) (hK_sub : K ⊆ (chartAt H p).source) :
    ∃ m > 0, ∃ M > 0, ∀ x ∈ K, ∀ w : E,
      m * ‖w‖ ^ 2 ≤
          g_ref.inner x ((trivializationAt E (TangentSpace I) p).symmL ℝ x w)
            ((trivializationAt E (TangentSpace I) p).symmL ℝ x w) ∧
        g_ref.inner x ((trivializationAt E (TangentSpace I) p).symmL ℝ x w)
            ((trivializationAt E (TangentSpace I) p).symmL ℝ x w) ≤
          M * ‖w‖ ^ 2 := by
  by_cases hE : Nontrivial E
  · by_cases hKne : K.Nonempty
    · set e := trivializationAt E (TangentSpace I) p
      let B : N → (E →L[ℝ] E →L[ℝ] ℝ) := fun x ↦
        (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun y : N ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) p
          ⟨x, g_ref.inner x⟩).2
      have hB_eq : ∀ x ∈ (chartAt H p).source, ∀ w : E,
          B x w w = g_ref.inner x (e.symmL ℝ x w) (e.symmL ℝ x w) := fun x hx w ↦ by
        have h1 := Bundle.trivializationAt_bilinearForm_apply hx (g_ref.inner x) w w
        have h2 : tangentCoordChange I p x x w = e.symmL ℝ x w := by
          rw [TangentBundle.symmL_trivializationAt_eq_core hx]; rfl
        rw [← h2]
        exact h1
      have hB_cont : ContinuousOn B (chartAt H p).source := by
        have hsec : Continuous (fun x : N ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
            (E := fun y : N ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
            x (g_ref.inner x)) :=
          g_ref.contMDiff.continuous
        let tr := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun y : N ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) p
        have htr_src : ∀ x ∈ (chartAt H p).source,
            TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
              (E := fun y : N ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
              x (g_ref.inner x) ∈ tr.source := fun x hx ↦ by
          rw [tr.mem_source]
          simpa [tr] using hx
        exact continuous_snd.comp_continuousOn
          (tr.continuousOn.comp hsec.continuousOn htr_src)
      let Φ : N × E → ℝ := fun q ↦ B q.1 q.2 q.2
      have hΦ_cont : ContinuousOn Φ (K ×ˢ Metric.sphere (0 : E) 1) := by
        have h1 : ContinuousOn (fun q : N × E ↦ B q.1 q.2) (K ×ˢ Metric.sphere (0 : E) 1) :=
          ContinuousOn.clm_apply (hB_cont.comp continuousOn_fst fun q hq ↦ hK_sub hq.1)
            continuousOn_snd
        exact h1.clm_apply continuousOn_snd
      have hKS_comp : IsCompact (K ×ˢ Metric.sphere (0 : E) 1) :=
        hK.prod (isCompact_sphere (0 : E) 1)
      have hS_ne : (Metric.sphere (0 : E) 1).Nonempty :=
        NormedSpace.sphere_nonempty.mpr zero_le_one
      have hKS_ne : (K ×ˢ Metric.sphere (0 : E) 1).Nonempty := hKne.prod hS_ne
      obtain ⟨q_min, hq_min, hmin⟩ := hKS_comp.exists_isMinOn hKS_ne hΦ_cont
      obtain ⟨q_max, hq_max, hmax⟩ := hKS_comp.exists_isMaxOn hKS_ne hΦ_cont
      have hpos : ∀ q ∈ K ×ˢ Metric.sphere (0 : E) 1, 0 < Φ q := by
        rintro ⟨x, w⟩ ⟨hx, hw⟩
        simp only [Φ, hB_eq x (hK_sub hx) w]
        have hw0 : w ≠ 0 := by
          intro h0
          have hn := mem_sphere_zero_iff_norm.mp hw
          simp [h0] at hn
        have hx_base : x ∈ e.baseSet := by simpa [e] using hK_sub hx
        have hsymm0 : e.symmL ℝ x w ≠ 0 := fun h0 ↦ hw0 <| by
          have h1 := congrArg (e.continuousLinearMapAt ℝ x) h0
          rwa [e.continuousLinearMapAt_symmL hx_base, map_zero] at h1
        let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨g_ref.toRiemannianMetric⟩
        exact real_inner_self_pos.mpr hsymm0
      refine ⟨Φ q_min, hpos q_min hq_min, Φ q_max, hpos q_max hq_max, fun x hx w ↦ ?_⟩
      by_cases hw0 : w = 0
      · simp [hw0]
      · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        set w' : E := ‖w‖⁻¹ • w
        have hw'_mem : w' ∈ Metric.sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw.le),
            inv_mul_cancel₀ hnw.ne']
        have hscale :
            g_ref.inner x (e.symmL ℝ x w) (e.symmL ℝ x w) =
              ‖w‖ ^ 2 * Φ (x, w') := by
          have hw_eq : w = ‖w‖ • w' := by
            simp [w', smul_smul, mul_inv_cancel₀ hnw.ne']
          conv_lhs => rw [hw_eq, map_smul]
          let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨g_ref.toRiemannianMetric⟩
          change inner ℝ (‖w‖ • e.symmL ℝ x w') (‖w‖ • e.symmL ℝ x w') = _
          rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
            show Φ (x, w') = g_ref.inner x (e.symmL ℝ x w') (e.symmL ℝ x w') from
              hB_eq x (hK_sub hx) w']
          rfl
        rw [hscale]
        have hlo : Φ q_min ≤ Φ (x, w') := hmin ⟨hx, hw'_mem⟩
        have hhi : Φ (x, w') ≤ Φ q_max := hmax ⟨hx, hw'_mem⟩
        constructor
        · rw [mul_comm (‖w‖ ^ 2)]; exact mul_le_mul_of_nonneg_right hlo (sq_nonneg _)
        · rw [mul_comm (‖w‖ ^ 2)]; exact mul_le_mul_of_nonneg_right hhi (sq_nonneg _)
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x hx ↦ absurd ⟨x, hx⟩ hKne⟩
  · have hsub : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x _ w ↦ ?_⟩
    have hw0 : w = 0 := Subsingleton.elim w 0
    simp [hw0]

/-- In a compact Hausdorff space, any open neighborhood `U` of `x` contains the closure of an
open neighborhood `W` of `x`. -/
private theorem exists_open_closure_subset_of_mem_open [T2Space N] [CompactSpace N]
    {x : N} {U : Set N} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ W : Set N, IsOpen W ∧ x ∈ W ∧ closure W ⊆ U := by
  obtain ⟨F, ⟨hF_nhds, hF_closed⟩, hFU⟩ := (closed_nhds_basis x).mem_iff.mp (hU.mem_nhds hx)
  exact ⟨interior F, isOpen_interior, mem_interior_iff_mem_nhds.mpr hF_nhds,
    (closure_minimal interior_subset hF_closed).trans hFU⟩

/-- Finite precompact refinement of an open cover on a compact Hausdorff space: given open sets
`U : Fin k → Set N` covering `Set.univ`, there exist finitely many open sets `V : Fin m → Set N`
and an index map `idx : Fin m → Fin k` such that `⋃ r, V r = Set.univ` and
`closure (V r) ⊆ U (idx r)` for every `r`. -/
private theorem exists_finite_precompact_refinement [T2Space N] [CompactSpace N]
    {k : ℕ} {U : Fin k → Set N} (hU_open : ∀ i, IsOpen (U i))
    (hU_cov : ⋃ i, U i = Set.univ) :
    ∃ (m : ℕ) (V : Fin m → Set N) (idx : Fin m → Fin k),
      (∀ r, IsOpen (V r)) ∧ (⋃ r, V r = Set.univ) ∧ (∀ r, closure (V r) ⊆ U (idx r)) := by
  have hpoint : ∀ x : N, ∃ i : Fin k, ∃ W : Set N, IsOpen W ∧ x ∈ W ∧ closure W ⊆ U i := by
    intro x
    have hx : x ∈ ⋃ i, U i := by rw [hU_cov]; exact mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨W, hW_open, hxW, hW_cl⟩ := exists_open_closure_subset_of_mem_open (hU_open i) hi
    exact ⟨i, W, hW_open, hxW, hW_cl⟩
  choose idx₀ W₀ hW₀_open hxW₀ hW₀_cl using hpoint
  have hcov : (Set.univ : Set N) ⊆ ⋃ x : N, W₀ x := fun x _ ↦ mem_iUnion.mpr ⟨x, hxW₀ x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W₀ hW₀_open hcov
  let e := s.equivFin
  refine ⟨s.card, fun r ↦ W₀ (e.symm r).1, fun r ↦ idx₀ (e.symm r).1,
    fun r ↦ hW₀_open _, ?_, fun r ↦ hW₀_cl _⟩
  refine Set.eq_univ_of_forall fun y ↦ ?_
  have hy := hs (mem_univ y)
  simp only [mem_iUnion] at hy ⊢
  obtain ⟨x, hx, hyx⟩ := hy
  exact ⟨e ⟨x, hx⟩, by simpa using hyx⟩

/-- **Lemma 6.1 (`lem:inj`) — Injectivity from first-order control**: on a compact, Hausdorff,
preconnected, boundaryless smooth manifold `N`, if a family of smooth metrics `g j` satisfies:
(i) uniform bilipschitz equivalence to a fixed smooth metric `g_ref`,
(ii) uniformly bounded Christoffel maps in a fixed finite coordinate atlas, and
(iii) uniform upper sectional curvature bound `sec_{g j} ≤ Λ`,
then there exists `i₀ > 0` such that `ENNReal.ofReal i₀ ≤ riemannianInjRadius (g j)` for all `j`.
-/
theorem lem_inj [I.Boundaryless] [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g_ref : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    {ι : Type*}
    (g : ι → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (h_bilip : ∃ c₁ > 0, ∃ c₂ > 0, ∀ j (x : N) (v : TangentSpace I x),
      c₁ ^ 2 * g_ref.inner x v v ≤ (g j).inner x v v ∧
        (g j).inner x v v ≤ c₂ ^ 2 * g_ref.inner x v v)
    (h_atlas : ∃ (k : ℕ) (p : Fin k → N) (U : Fin k → Set N) (B : ℝ),
      (∀ i, IsOpen (U i)) ∧ (∀ i, U i ⊆ (chartAt H (p i)).source) ∧ (⋃ i, U i = Set.univ) ∧
      ∀ j i, ∀ x ∈ U i,
        let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨(g j).toRiemannianMetric⟩
        ‖TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
          ((CovariantDerivative.leviCivitaConnection I N).isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) (p i)).baseSet)) x‖ ≤ B)
    (h_curv : ∃ Λ : ℝ, ∀ j (x : N) (u v : TangentSpace I x),
      LinearIndependent ℝ ![u, v] → (g j).sectionalCurvature x u v ≤ Λ) :
    ∃ i₀ > 0, ∀ j, ENNReal.ofReal i₀ ≤ riemannianInjRadius (g j) := by
  by_cases hE : Nontrivial E
  · obtain ⟨c₁, hc₁, c₂, hc₂, hbilip⟩ := h_bilip
    obtain ⟨k, p, U, B, hU_open, hU_sub, hU_cov, hB⟩ := h_atlas
    obtain ⟨Λ, hΛ⟩ := h_curv
    -- Step 1: Shrink the open cover to precompact open sets `V r` with `closure (V r) ⊆ U (idx r)`.
    obtain ⟨m, V, idx, hV_open, hV_cov, hV_cl⟩ :=
      exists_finite_precompact_refinement hU_open hU_cov
    -- Step 2: Lebesgue number `δ_L > 0` for `{V r}` with respect to `g_ref`.
    obtain ⟨δ_L, hδ_L, hleb⟩ :
        ∃ δ_L > 0, ∀ x : N, ∃ r : Fin m,
          (let _ := metricSpaceOfMetric g_ref
           Metric.ball (TauCeti.WithMetric.toWithMetric g_ref x) δ_L ⊆
             TauCeti.WithMetric.toWithMetric g_ref '' V r) := by
      let _ := metricSpaceOfMetric g_ref
      have hopen : ∀ r : Fin m, IsOpen (TauCeti.WithMetric.toWithMetric g_ref '' V r) := fun r ↦ by
        rw [show (TauCeti.WithMetric.toWithMetric g_ref '' V r) =
          (TauCeti.WithMetric.homeomorph g_ref) ⁻¹' V r by
          ext y
          simp only [Set.mem_image, Set.mem_preimage, TauCeti.WithMetric.coe_homeomorph]
          exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨y.ofWithMetric, hy, rfl⟩⟩]
        exact (hV_open r).preimage (TauCeti.WithMetric.homeomorph g_ref).continuous
      have hcov' : (Set.univ : Set (TauCeti.WithMetric g_ref)) ⊆
          ⋃ r : Fin m, TauCeti.WithMetric.toWithMetric g_ref '' V r := by
        intro y _
        have hy : y.ofWithMetric ∈ ⋃ r : Fin m, V r := by rw [hV_cov]; exact mem_univ _
        obtain ⟨r, hr⟩ := mem_iUnion.mp hy
        exact mem_iUnion.mpr ⟨r, ⟨y.ofWithMetric, hr,
          TauCeti.WithMetric.toWithMetric_ofWithMetric _ y⟩⟩
      obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcov'
      exact ⟨δ, hδ, fun x ↦ hball _ (mem_univ _)⟩
    -- Step 3: Uniform ellipticity constants `m_ell > 0`, `M_ell > 0` across all `closure (V r)`.
    have hell_each : ∀ r : Fin m, ∃ m_r > 0, ∃ M_r > 0, ∀ x ∈ closure (V r), ∀ w : E,
        m_r * ‖w‖ ^ 2 ≤
            g_ref.inner x ((trivializationAt E (TangentSpace I) (p (idx r))).symmL ℝ x w)
              ((trivializationAt E (TangentSpace I) (p (idx r))).symmL ℝ x w) ∧
          g_ref.inner x ((trivializationAt E (TangentSpace I) (p (idx r))).symmL ℝ x w)
              ((trivializationAt E (TangentSpace I) (p (idx r))).symmL ℝ x w) ≤
            M_r * ‖w‖ ^ 2 := fun r ↦
      exists_ellipticity_bounds_on_compact g_ref (p (idx r)) isClosed_closure.isCompact
        ((hV_cl r).trans (hU_sub (idx r)))
    choose m_r hm_r M_r hM_r hell_r using hell_each
    set m_ell : ℝ :=
      if hm : 0 < m then Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) m_r else 1
    set M_ell : ℝ :=
      if hm : 0 < m then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) M_r else 1
    have hm_ell_pos : 0 < m_ell := by
      dsimp only [m_ell]
      split_ifs with hm
      · rw [Finset.lt_inf'_iff]; exact fun r _ ↦ hm_r r
      · exact zero_lt_one
    have hM_ell_pos : 0 < M_ell := by
      dsimp only [M_ell]
      split_ifs with hm
      · obtain ⟨r₀⟩ :=
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩ : (Finset.univ : Finset (Fin m)).Nonempty)
        exact (hM_r r₀).trans_le (Finset.le_sup' M_r (Finset.mem_univ r₀))
      · exact zero_lt_one
    have hell : ∀ r : Fin m, ∀ x ∈ closure (V r), ∀ w : E,
        m_ell * ‖w‖ ^ 2 ≤
            g_ref.inner x ((trivializationAt E (TangentSpace I) (p (idx r))).symmL ℝ x w)
              ((trivializationAt E (TangentSpace I) (p (idx r))).symmL ℝ x w) ∧
          g_ref.inner x ((trivializationAt E (TangentSpace I) (p (idx r))).symmL ℝ x w)
              ((trivializationAt E (TangentSpace I) (p (idx r))).symmL ℝ x w) ≤
            M_ell * ‖w‖ ^ 2 := fun r x hx w ↦ by
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (Fin.pos r).ne'
      have hm_le : m_ell ≤ m_r r := by
        simp only [m_ell, hm_pos, ↓reduceDIte]
        exact Finset.inf'_le m_r (Finset.mem_univ r)
      have hM_ge : M_r r ≤ M_ell := by
        simp only [M_ell, hm_pos, ↓reduceDIte]
        exact Finset.le_sup' M_r (Finset.mem_univ r)
      exact ⟨(mul_le_mul_of_nonneg_right hm_le (sq_nonneg _)).trans (hell_r r x hx w).1,
        (hell_r r x hx w).2.trans (mul_le_mul_of_nonneg_right hM_ge (sq_nonneg _))⟩
    -- Step 4: Set uniform constants `κ, r_conj, c, C, A, i₀`.
    set κ : ℝ := max Λ 1
    have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one (le_max_right Λ 1)
    set r_conj : ℝ := Real.pi / Real.sqrt κ
    have hr_conj_pos : 0 < r_conj := div_pos Real.pi_pos (Real.sqrt_pos.mpr hκ_pos)
    set c_vel : ℝ := (c₂ * Real.sqrt M_ell)⁻¹
    set C_vel : ℝ := (c₁ * Real.sqrt m_ell)⁻¹
    have hc_vel_pos : 0 < c_vel := inv_pos.mpr (mul_pos hc₂ (Real.sqrt_pos.mpr hM_ell_pos))
    have hC_vel_pos : 0 < C_vel := inv_pos.mpr (mul_pos hc₁ (Real.sqrt_pos.mpr hm_ell_pos))
    set A : ℝ := max B 0 * C_vel ^ 2
    have hA_nn : 0 ≤ A := mul_nonneg (le_max_right B 0) (sq_nonneg _)
    set i₀ : ℝ := min (r_conj / 2) (min (c₁ * δ_L / 3) (c_vel / (A + 1)))
    have hi₀_pos : 0 < i₀ := by
      refine lt_min (half_pos hr_conj_pos) (lt_min ?_ ?_)
      · exact div_pos (mul_pos hc₁ hδ_L) (by norm_num)
      · exact div_pos hc_vel_pos (by linarith)
    refine ⟨i₀, hi₀_pos, fun j ↦ ?_⟩
    by_contra hlt_inj
    push Not at hlt_inj
    -- Step 5: Rauch conjugate radius lower bound + Klingenberg geodesic loop.
    let _ := metricSpaceOfMetric (g j)
    have _ := isRiemannianManifold_ofMetric (g j)
    have hconj : ENNReal.ofReal r_conj ≤
        TauCeti.Manifold.conjugateRadius I (TauCeti.WithMetric (g j)) := by
      refine RiemannianGeometry.conjugateRadius_ge_pi_div_sqrt_of_sectionalCurvature_le hκ_pos
        fun x u v huv ↦ ?_
      rw [sectionalCurvature_withMetric_eq (g j) x u v]
      exact (hΛ j x.ofWithMetric u v huv).trans (le_max_left Λ 1)
    have hinj_lt_conj :
        TauCeti.Manifold.injectivityRadius I (TauCeti.WithMetric (g j)) <
          TauCeti.Manifold.conjugateRadius I (TauCeti.WithMetric (g j)) := by
      rw [← riemannianInjRadius_def (g j)]
      refine hlt_inj.trans_le ?_
      exact (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (by linarith))).trans hconj
    obtain ⟨hr_pos, γ, hγ_geo, hγ_unit, hγ_loop⟩ :=
      RiemannianGeometry.exists_geodesicLoop_of_injectivityRadius_lt_conjugateRadius hinj_lt_conj
    set r : ℝ := (TauCeti.Manifold.injectivityRadius I (TauCeti.WithMetric (g j))).toReal
    set L : ℝ := 2 * r
    have hL_pos : 0 < L := by positivity
    have hr_ne_top : TauCeti.Manifold.injectivityRadius I (TauCeti.WithMetric (g j)) ≠ ⊤ :=
      ne_top_of_lt hinj_lt_conj
    have hr_lt_i₀ : r < i₀ := by
      have h1 : ENNReal.ofReal r < ENNReal.ofReal i₀ := by
        rwa [ENNReal.ofReal_toReal hr_ne_top, ← riemannianInjRadius_def (g j)]
      exact (ENNReal.ofReal_lt_ofReal_iff hi₀_pos).mp h1
    have hL_lt_δ : L < c₁ * δ_L := by
      have h1 : r < c₁ * δ_L / 3 := hr_lt_i₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      linarith [mul_pos hc₁ hδ_L]
    have hAr_lt_c : A * r < c_vel := by
      have h1 : r < c_vel / (A + 1) :=
        hr_lt_i₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : (A + 1) * r < c_vel := (lt_div_iff₀' (by linarith : 0 < A + 1)).mp h1
      linarith
    -- Step 6: Locate the entire loop `γ([0, L])` inside one chart `V r_idx`.
    obtain ⟨r_idx, hr_ball⟩ := hleb (γ 0).ofWithMetric
    have hγ_c2 : ContMDiff 𝓘(ℝ, ℝ) I 2 γ := (TauCeti.Manifold.isGeodesicCurve_iff.mp hγ_geo).1
    have hγ_acc : ∀ t : ℝ,
        CovariantDerivative.acceleration
          (CovariantDerivative.leviCivitaConnection I (TauCeti.WithMetric (g j))) γ t = 0 :=
      (TauCeti.Manifold.isGeodesicCurve_iff.mp hγ_geo).2
    have hγ_lip : LipschitzOnWith 1 γ (Icc 0 L) :=
      TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le
        ordConnected_Icc (fun t _ ↦ (hγ_c2 t).of_le one_le_two)
        (fun t _ ↦ by simp [hγ_unit t])
    have hγ_in_V : ∀ t ∈ Icc 0 L, (γ t).ofWithMetric ∈ V r_idx := fun t ht ↦ by
      have hdist_j : dist (γ 0) (γ t) ≤ L := by
        have h1 := hγ_lip.dist_le_mul 0 (left_mem_Icc.mpr hL_pos.le) t ht
        rw [NNReal.coe_one, one_mul, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht.1] at h1
        exact h1.trans ht.2
      have hdist_ref :
          (let _ := metricSpaceOfMetric g_ref
           dist (TauCeti.WithMetric.toWithMetric g_ref (γ 0).ofWithMetric)
             (TauCeti.WithMetric.toWithMetric g_ref (γ t).ofWithMetric)) < δ_L := by
        have hbil := mul_dist_le_of_le_metric hc₁ (fun z v ↦ (hbilip j z v).1)
          (γ 0).ofWithMetric (γ t).ofWithMetric
        have hgj_eq :
            (let _ := metricSpaceOfMetric (g j)
             dist (TauCeti.WithMetric.toWithMetric (g j) (γ 0).ofWithMetric)
               (TauCeti.WithMetric.toWithMetric (g j) (γ t).ofWithMetric)) =
              dist (γ 0) (γ t) := by
          simp only [TauCeti.WithMetric.toWithMetric_ofWithMetric]
        rw [hgj_eq] at hbil
        have hlt1 : c₁ * (let _ := metricSpaceOfMetric g_ref
            dist (TauCeti.WithMetric.toWithMetric g_ref (γ 0).ofWithMetric)
              (TauCeti.WithMetric.toWithMetric g_ref (γ t).ofWithMetric)) < c₁ * δ_L :=
          lt_of_le_of_lt (hbil.trans hdist_j) hL_lt_δ
        exact (mul_lt_mul_iff_right₀ hc₁).mp hlt1
      have hmem_img : TauCeti.WithMetric.toWithMetric g_ref (γ t).ofWithMetric ∈
          TauCeti.WithMetric.toWithMetric g_ref '' V r_idx := by
        refine hr_ball ?_
        let _ := metricSpaceOfMetric g_ref
        rw [Metric.mem_ball, dist_comm]
        exact hdist_ref
      obtain ⟨y, hyV, hy_eq⟩ := hmem_img
      rwa [← TauCeti.WithMetric.toWithMetric_injective g_ref hy_eq]
    -- Step 7: Coordinate curve `u(t) = extChartAt I p_i (γ t)` and its ODE bounds.
    set p₀ : N := p (idx r_idx)
    set p₀' : TauCeti.WithMetric (g j) := TauCeti.WithMetric.toWithMetric (g j) p₀
    set u : ℝ → E := extChartAt I p₀' ∘ γ
    have hγ_src : ∀ t ∈ Icc 0 L, γ t ∈ (chartAt H p₀').source := fun t ht ↦ by
      rw [TauCeti.WithMetric.mem_chartAt_source_iff, TauCeti.WithMetric.ofWithMetric_toWithMetric]
      exact hU_sub (idx r_idx) (hV_cl r_idx (subset_closure (hγ_in_V t ht)))
    have hγ_base : ∀ t ∈ Icc 0 L,
        γ t ∈ (trivializationAt E (TangentSpace I) p₀').baseSet := fun t ht ↦ by
      simpa using hγ_src t ht
    have hu_c2 : ∀ t ∈ Icc 0 L, ContDiffAt ℝ 2 u t := fun t ht ↦ by
      rw [← contMDiffAt_iff_contDiffAt]
      exact (contMDiffAt_extChartAt' (hγ_src t ht)).comp t (hγ_c2 t)
    have hvel_eq : ∀ t ∈ Icc 0 L,
        (trivializationAt E (TangentSpace I) p₀).symmL ℝ (γ t).ofWithMetric (deriv u t) =
          TauCeti.Manifold.curveVelocity I γ t := fun t ht ↦ by
      have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := (hγ_c2 t).mdifferentiableAt two_ne_zero
      have hhd := (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd).hasDerivAt_extChartAt_comp
        (by simpa [extChartAt_source] using hγ_src t ht)
      have hdu : deriv u t =
          tangentCoordChange I (γ t) p₀' (γ t) (TauCeti.Manifold.curveVelocity I γ t) :=
        hhd.deriv
      rw [hdu]
      have hbase_N : (γ t).ofWithMetric ∈ (trivializationAt E (TangentSpace I) p₀).baseSet := by
        simpa [TauCeti.WithMetric.mem_chartAt_source_iff] using hγ_src t ht
      have hbase_j : γ t ∈ (trivializationAt E (TangentSpace I) p₀').baseSet := hγ_base t ht
      have h1 : (trivializationAt E (TangentSpace I) p₀).symmL ℝ (γ t).ofWithMetric
          (tangentCoordChange I (γ t) p₀' (γ t) (TauCeti.Manifold.curveVelocity I γ t)) =
          (trivializationAt E (TangentSpace I) p₀').symmL ℝ (γ t)
            (tangentCoordChange I (γ t) p₀' (γ t) (TauCeti.Manifold.curveVelocity I γ t)) := by
        have h := TauCeti.WithMetric.trivializationAt_linearEquivAt_symm_apply p₀' (γ t)
          hbase_j hbase_N
          (tangentCoordChange I (γ t) p₀' (γ t) (TauCeti.Manifold.curveVelocity I γ t))
        simp only [Trivialization.linearEquivAt_symm_apply] at h
        rw [Trivialization.symmL_apply _ hbase_N, Trivialization.symmL_apply _ hbase_j]
        exact h.symm
      rw [h1]
      have h2 : tangentCoordChange I (γ t) p₀' (γ t) (TauCeti.Manifold.curveVelocity I γ t) =
          (trivializationAt E (TangentSpace I) p₀').continuousLinearMapAt ℝ (γ t)
            (TauCeti.Manifold.curveVelocity I γ t) := by
        rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hbase_j]
        rfl
      rw [h2, Trivialization.symmL_continuousLinearMapAt _ hbase_j]
    have hvel_bounds : ∀ t ∈ Icc 0 L, c_vel ≤ ‖deriv u t‖ ∧ ‖deriv u t‖ ≤ C_vel := fun t ht ↦ by
      have hg_one : (g j).inner (γ t).ofWithMetric
          ((trivializationAt E (TangentSpace I) p₀).symmL ℝ (γ t).ofWithMetric (deriv u t))
          ((trivializationAt E (TangentSpace I) p₀).symmL ℝ (γ t).ofWithMetric (deriv u t)) =
            1 := by
        rw [hvel_eq t ht]
        have h1 : ‖TauCeti.Manifold.curveVelocity I γ t‖ ^ 2 = 1 := by rw [hγ_unit t, one_pow]
        rw [← real_inner_self_eq_norm_sq, TauCeti.WithMetric.inner_def,
          TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at h1
        exact h1
      have hcl : (γ t).ofWithMetric ∈ closure (V r_idx) := subset_closure (hγ_in_V t ht)
      have hb := hbilip j (γ t).ofWithMetric
        ((trivializationAt E (TangentSpace I) p₀).symmL ℝ (γ t).ofWithMetric (deriv u t))
      have he := hell r_idx (γ t).ofWithMetric hcl (deriv u t)
      constructor
      · have hsq : 1 ≤ (c₂ * Real.sqrt M_ell * ‖deriv u t‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hM_ell_pos.le]
          calc (1 : ℝ) = (g j).inner _ _ _ := hg_one.symm
            _ ≤ c₂ ^ 2 * g_ref.inner _ _ _ := hb.2
            _ ≤ c₂ ^ 2 * (M_ell * ‖deriv u t‖ ^ 2) :=
              mul_le_mul_of_nonneg_left he.2 (sq_nonneg _)
            _ = c₂ ^ 2 * M_ell * ‖deriv u t‖ ^ 2 := by ring
        have hlin : 1 ≤ c₂ * Real.sqrt M_ell * ‖deriv u t‖ := by
          nlinarith [mul_nonneg (mul_nonneg hc₂.le (Real.sqrt_nonneg M_ell))
            (norm_nonneg (deriv u t))]
        exact (inv_le_iff_one_le_mul₀' (mul_pos hc₂ (Real.sqrt_pos.mpr hM_ell_pos))).mpr hlin
      · have hsq : (c₁ * Real.sqrt m_ell * ‖deriv u t‖) ^ 2 ≤ 1 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hm_ell_pos.le]
          calc c₁ ^ 2 * m_ell * ‖deriv u t‖ ^ 2
              = c₁ ^ 2 * (m_ell * ‖deriv u t‖ ^ 2) := by ring
            _ ≤ c₁ ^ 2 * g_ref.inner _ _ _ := mul_le_mul_of_nonneg_left he.1 (sq_nonneg _)
            _ ≤ (g j).inner _ _ _ := hb.1
            _ = 1 := hg_one
        have hlin : c₁ * Real.sqrt m_ell * ‖deriv u t‖ ≤ 1 := by
          nlinarith [mul_nonneg (mul_nonneg hc₁.le (Real.sqrt_nonneg m_ell))
            (norm_nonneg (deriv u t))]
        rw [show C_vel = 1 / (c₁ * Real.sqrt m_ell) by simp [C_vel, one_div]]
        exact (le_div_iff₀' (mul_pos hc₁ (Real.sqrt_pos.mpr hm_ell_pos))).mpr hlin
    have hacc_bound : ∀ t ∈ Icc 0 L, ‖deriv (deriv u) t‖ ≤ A := fun t ht ↦ by
      have hacc0 :
          CovariantDerivative.accelerationWithin
            (CovariantDerivative.leviCivitaConnection I (TauCeti.WithMetric (g j))) γ univ t =
              0 := by
        rw [CovariantDerivative.accelerationWithin_univ]
        exact hγ_acc t
      rw [CovariantDerivative.accelerationWithin_eq_symmL
        (CovariantDerivative.leviCivitaConnection I (TauCeti.WithMetric (g j))) γ
        uniqueDiffOn_univ hγ_c2.contMDiffOn (mem_univ t) (hγ_base t ht)] at hacc0
      simp only [derivWithin_univ] at hacc0
      have hode : deriv (deriv u) t +
          TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
            ((CovariantDerivative.leviCivitaConnection I
              (TauCeti.WithMetric (g j))).isCovariantDerivativeOn
              (s := (trivializationAt E (TangentSpace I) p₀').baseSet))
            (γ t) (deriv u t) (deriv u t) = 0 := by
        have h1 := congrArg
          ((trivializationAt E (TangentSpace I) p₀').continuousLinearMapAt ℝ (γ t)) hacc0
        rwa [Trivialization.continuousLinearMapAt_symmL _ (hγ_base t ht), map_zero] at h1
      have hneg : deriv (deriv u) t =
          -(TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
            ((CovariantDerivative.leviCivitaConnection I
              (TauCeti.WithMetric (g j))).isCovariantDerivativeOn
              (s := (trivializationAt E (TangentSpace I) p₀').baseSet))
            (γ t) (deriv u t) (deriv u t)) := eq_neg_of_add_eq_zero_left hode
      rw [hneg, norm_neg, christoffelMap_withMetric_eq (g j) p₀ (hγ_base t ht)]
      let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨(g j).toRiemannianMetric⟩
      set Γ := TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
        ((CovariantDerivative.leviCivitaConnection I N).isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) p₀).baseSet)) (γ t).ofWithMetric
      have hΓ_le : ‖Γ‖ ≤ max B 0 :=
        (hB j (idx r_idx) (γ t).ofWithMetric
          (hV_cl r_idx (subset_closure (hγ_in_V t ht)))).trans (le_max_left B 0)
      have hdu_le : ‖deriv u t‖ ≤ C_vel := (hvel_bounds t ht).2
      calc ‖Γ (deriv u t) (deriv u t)‖
          ≤ ‖Γ (deriv u t)‖ * ‖deriv u t‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖Γ‖ * ‖deriv u t‖) * ‖deriv u t‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖Γ‖ * ‖deriv u t‖ ^ 2 := by ring
        _ ≤ max B 0 * C_vel ^ 2 :=
            mul_le_mul hΓ_le
              (sq_le_sq' (by linarith [norm_nonneg (deriv u t), hC_vel_pos]) hdu_le)
              (sq_nonneg _) (le_max_right B 0)
    -- Step 8: FTC on `F(t) = u(t) + (L - t) • u'(t)` over `[0, L]` yields `c_vel ≤ A * r`.
    let F : ℝ → E := fun t ↦ u t + (L - t) • deriv u t
    have hF_deriv : ∀ t ∈ uIcc 0 L, HasDerivAt F ((L - t) • deriv (deriv u) t) t := fun t ht ↦ by
      rw [uIcc_of_le hL_pos.le] at ht
      have hu1 : HasDerivAt u (deriv u t) t :=
        ((hu_c2 t ht).differentiableAt two_ne_zero).hasDerivAt
      have hu2 : HasDerivAt (deriv u) (deriv (deriv u) t) t := by
        have hd1 : ContDiffAt ℝ 1 (deriv u) t :=
          (hu_c2 t ht).derivWithin (m := 1) (by norm_num)
        exact (hd1.differentiableAt one_ne_zero).hasDerivAt
      have hlin : HasDerivAt (fun s : ℝ ↦ L - s) (-1 : ℝ) t := by
        simpa using (hasDerivAt_const t L).fun_sub (hasDerivAt_id t)
      have hsmul := hlin.smul hu2
      have hadd := hu1.add hsmul
      refine hadd.congr_deriv ?_
      simp
    have hF_int : IntervalIntegrable (fun t ↦ (L - t) • deriv (deriv u) t) volume 0 L := by
      have hcont : ContinuousOn (fun t ↦ (L - t) • deriv (deriv u) t) (uIcc 0 L) := by
        rw [uIcc_of_le hL_pos.le]
        refine (continuousOn_const.sub continuousOn_id).smul fun t ht ↦ ?_
        have hd2 : ContinuousAt (deriv (deriv u)) t := by
          have hd1 : ContDiffAt ℝ 1 (deriv u) t :=
            (hu_c2 t ht).derivWithin (m := 1) (by norm_num)
          exact (hd1.derivWithin (m := 0) (by norm_num)).continuousAt
        exact hd2.continuousWithinAt
      exact hcont.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int
    have huL : u L = u 0 := by simp [u, hγ_loop]
    have hF_sub : F L - F 0 = -(L • deriv u 0) := by
      simp [F, huL]
    rw [hF_sub] at hftc
    have hnorm_lhs : L * c_vel ≤ ‖∫ t in (0 : ℝ)..L, (L - t) • deriv (deriv u) t‖ := by
      rw [hftc, norm_neg, norm_smul, Real.norm_of_nonneg hL_pos.le]
      exact mul_le_mul_of_nonneg_left (hvel_bounds 0 (left_mem_Icc.mpr hL_pos.le)).1 hL_pos.le
    have hnorm_rhs : ‖∫ t in (0 : ℝ)..L, (L - t) • deriv (deriv u) t‖ ≤ A * (L ^ 2 / 2) := by
      calc ‖∫ t in (0 : ℝ)..L, (L - t) • deriv (deriv u) t‖
          ≤ ∫ t in (0 : ℝ)..L, ‖(L - t) • deriv (deriv u) t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hL_pos.le
        _ ≤ ∫ t in (0 : ℝ)..L, (L - t) * A := by
            refine intervalIntegral.integral_mono_on hL_pos.le hF_int.norm
              ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable
              fun t ht ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
            exact mul_le_mul_of_nonneg_left (hacc_bound t ht) (sub_nonneg.mpr ht.2)
        _ = A * (L ^ 2 / 2) := by
            have hanti : ∀ t ∈ uIcc (0 : ℝ) L,
                HasDerivAt (fun s : ℝ ↦ -(L - s) ^ 2 / 2 * A) ((L - t) * A) t := fun t _ ↦ by
              have h1 : HasDerivAt (fun s : ℝ ↦ L - s) (-1 : ℝ) t := by
                simpa using (hasDerivAt_const t L).fun_sub (hasDerivAt_id t)
              have h2 := ((h1.pow 2).neg.div_const 2).mul_const A
              refine h2.congr_deriv ?_
              ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
              ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable]
            ring
    have hcontra : L * c_vel ≤ A * (L ^ 2 / 2) := hnorm_lhs.trans hnorm_rhs
    have hdiv : c_vel ≤ A * r := by
      have h1 : L * c_vel ≤ L * (A * r) := by
        simpa [L, show A * ((2 * r) ^ 2 / 2) = 2 * r * (A * r) by ring] using hcontra
      exact le_of_mul_le_mul_left h1 hL_pos
    linarith
  · -- Zero-dimensional case (`Subsingleton E`): the unit tangent sphere is empty, so `inj = ⊤`.
    have hsub : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    refine ⟨1, zero_lt_one, fun j ↦ ?_⟩
    rw [riemannianInjRadius_def]
    let _ := metricSpaceOfMetric (g j)
    rw [TauCeti.Manifold.injectivityRadius_def]
    refine le_iInf fun p ↦ ?_
    rw [TauCeti.Manifold.injectivityRadiusAt_def]
    refine le_iInf fun v ↦ ?_
    have : Subsingleton (TangentSpace I p) := hsub
    have hv0 : v.1 = 0 := Subsingleton.elim v.1 0
    have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    rw [hv0, norm_zero] at hv1
    exact absurd hv1 zero_ne_one

end Lemma61

/-! ### 5. Conformal specialization (`eq:inj-hat`) -/

section ConformalInjectivity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- **Conformal injectivity-radius lower bound (`eq:inj-hat`)**: on a compact, Hausdorff,
preconnected, boundaryless smooth manifold `(N, g₀)`, any family of conformal metrics
`e^{2 f_j} g₀` with uniform `C^0` bounds `a ≤ f_j ≤ b`, uniform gradient bound `|∇ f_j| ≤ B₁`,
and uniform sectional curvature upper bound `sec ≤ Λ` has a uniform positive lower bound on its
injectivity radius. -/
theorem exists_injRadius_lower_bound_conformal [I.Boundaryless] [T2Space N] [CompactSpace N]
    [PreconnectedSpace N]
    [inst : RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
    (g₀ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (hg₀ : RiemannianBundle.g = g₀.toRiemannianMetric)
    {ι : Type*} {f : ι → N → ℝ} (hf : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (f j))
    {a b B₁ Λ : ℝ}
    (hf_bound : ∀ j (x : N), a ≤ f j x ∧ f j x ≤ b)
    (hgrad_bound : ∀ j (x : N), ‖TauCeti.Manifold.mgradient I (f j) x‖ ≤ B₁)
    (hcurv : ∀ j (x : N) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (conformalMetric g₀ (hf j)).sectionalCurvature x u v ≤ Λ) :
    ∃ i₀ > 0, ∀ j, ENNReal.ofReal i₀ ≤ riemannianInjRadius (conformalMetric g₀ (hf j)) := by
  obtain ⟨_⟩ := inst
  subst hg₀
  let _ : RiemannianBundle (fun x : N ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩
  -- Build a finite precompact open cover of `N` by subsets of chart sources.
  have hpt : ∀ x : N, ∃ W : Set N, IsOpen W ∧ x ∈ W ∧ closure W ⊆ (chartAt H x).source :=
    fun x ↦ exists_open_closure_subset_of_mem_open (chartAt H x).open_source (mem_chart_source H x)
  choose W₀ hW₀_open hxW₀ hW₀_cl using hpt
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W₀ hW₀_open
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hxW₀ x⟩)
  let eFin := s.equivFin
  let k : ℕ := s.card
  let p : Fin k → N := fun i ↦ (eFin.symm i).1
  let U : Fin k → Set N := fun i ↦ W₀ (p i)
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦ hW₀_open (p i)
  have hU_cl : ∀ i, closure (U i) ⊆ (chartAt H (p i)).source := fun i ↦ hW₀_cl (p i)
  have hU_sub : ∀ i, U i ⊆ (chartAt H (p i)).source := fun i ↦
    subset_closure.trans (hU_cl i)
  have hU_cov : ⋃ i, U i = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    have hy := hs (mem_univ y)
    simp only [mem_iUnion] at hy ⊢
    obtain ⟨x, hx, hyx⟩ := hy
    exact ⟨eFin ⟨x, hx⟩, by simpa [U, p] using hyx⟩
  -- Bound the conformal Christoffel map on each chart `i : Fin k` uniformly in `j`.
  have hchart_bound : ∀ i : Fin k, ∃ B_i : ℝ, ∀ j, ∀ x ∈ U i,
      (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) :=
          ⟨(conformalMetric g₀ (hf j)).toRiemannianMetric⟩;
        ‖TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
          ((CovariantDerivative.leviCivitaConnection I N).isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) (p i)).baseSet)) x‖ ≤ B_i) := by
    intro i
    set K := closure (U i)
    have hK_comp : IsCompact K := isClosed_closure.isCompact
    have hK_sub : K ⊆ (chartAt H (p i)).source := hU_cl i
    set e := trivializationAt E (TangentSpace I) (p i)
    have hK_base : K ⊆ e.baseSet := by simpa [e] using hK_sub
    -- Ellipticity of `g₀` on `K`.
    obtain ⟨m_i, hm_i, M_i, hM_i, hell_i⟩ :=
      exists_ellipticity_bounds_on_compact g₀ (p i) hK_comp hK_sub
    -- Continuity of `christoffelMap` of `g₀` on `e.baseSet` gives a uniform bound `B₀` on `K`.
    have hΓ₀_cont : ContinuousOn (fun x : N ↦
        ‖TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
          ((CovariantDerivative.leviCivitaConnection I N).isCovariantDerivativeOn
            (s := e.baseSet)) x‖) K := by
      have hcm := CovariantDerivative.contMDiffOn_christoffelMap_leviCivitaConnection
        (I := I) (M := N) (b := Module.finBasis ℝ E) (e := e) (m := ∞) (k := ∞) (n := 0)
        (by simp) (by simp)
      exact (hcm.continuousOn.mono hK_base).norm
    obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ x ∈ K,
        ‖TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
          ((CovariantDerivative.leviCivitaConnection I N).isCovariantDerivativeOn
            (s := e.baseSet)) x‖ ≤ B₀ := by
      by_cases hKne : K.Nonempty
      · obtain ⟨x₀, hx₀, hmax⟩ := hK_comp.exists_isMaxOn hKne hΓ₀_cont
        exact ⟨max ‖TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
            ((CovariantDerivative.leviCivitaConnection I N).isCovariantDerivativeOn
              (s := e.baseSet)) x₀‖ 0,
          le_max_right _ _, fun x hx ↦ (hmax hx).trans (le_max_left _ _)⟩
      · exact ⟨0, le_rfl, fun x hx ↦ absurd ⟨x, hx⟩ hKne⟩
    set B₁' : ℝ := max B₁ 0
    have hB₁'_nn : 0 ≤ B₁' := le_max_right B₁ 0
    set C_symm : ℝ := Real.sqrt M_i
    set C_clm : ℝ := (Real.sqrt m_i)⁻¹
    have hC_symm_nn : 0 ≤ C_symm := Real.sqrt_nonneg _
    have hC_clm_nn : 0 ≤ C_clm := inv_nonneg.mpr (Real.sqrt_nonneg _)
    refine ⟨B₀ + 2 * B₁' * C_symm + C_symm ^ 2 * C_clm * B₁', fun j x hxU ↦ ?_⟩
    have hxK : x ∈ K := subset_closure hxU
    have hx_base : x ∈ e.baseSet := hK_base hxK
    have hsymm_norm : ∀ u : E, ‖e.symmL ℝ x u‖ ≤ C_symm * ‖u‖ := fun u ↦ by
      have hsq : ‖e.symmL ℝ x u‖ ^ 2 ≤ (C_symm * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hM_i.le, ← real_inner_self_eq_norm_sq]
        exact (hell_i x hxK u).2
      nlinarith [norm_nonneg (e.symmL ℝ x u), mul_nonneg hC_symm_nn (norm_nonneg u)]
    have hclm_norm : ∀ ξ : TangentSpace I x, ‖e.continuousLinearMapAt ℝ x ξ‖ ≤ C_clm * ‖ξ‖ := by
      intro ξ
      set u : E := e.continuousLinearMapAt ℝ x ξ
      have hu : e.symmL ℝ x u = ξ := e.symmL_continuousLinearMapAt hx_base ξ
      have hsq : (Real.sqrt m_i * ‖u‖) ^ 2 ≤ ‖ξ‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hm_i.le, ← hu, ← real_inner_self_eq_norm_sq (x := e.symmL ℝ x u)]
        exact (hell_i x hxK u).1
      have hlin : Real.sqrt m_i * ‖u‖ ≤ ‖ξ‖ := by
        nlinarith [mul_nonneg (Real.sqrt_nonneg m_i) (norm_nonneg u), norm_nonneg ξ]
      exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hm_i)).mpr hlin
    have hB₀_nn : 0 ≤ B₀ := hB₀.1
    have hB_nn : 0 ≤ B₀ + 2 * B₁' * C_symm + C_symm ^ 2 * C_clm * B₁' := by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ hB_nn fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB_nn (norm_nonneg v)) fun w ↦ ?_
    -- Compute the conformal Christoffel map using `leviCivitaConnection_conformalMetric_apply`.
    have hY_md : MDiffAt (T% (fun y : N ↦ e.symm y v)) x := by
      rw [e.mdifferentiableAt_section_iff I _ hx_base]
      have hev : (fun y : N ↦ (e ⟨y, e.symm y v⟩).2) =ᶠ[𝓝 x] fun _ ↦ v := by
        filter_upwards [e.open_baseSet.mem_nhds hx_base] with y hy
        exact congrArg Prod.snd (e.apply_mk_symm hy v)
      exact mdifferentiableAt_const.congr_of_eventuallyEq hev
    have hconf := leviCivitaConnection_conformalMetric_apply g₀ rfl (hf j) hY_md (e.symm x w)
    have hΓ_eq :
        (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) :=
            ⟨(conformalMetric g₀ (hf j)).toRiemannianMetric⟩;
          TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
            ((CovariantDerivative.leviCivitaConnection I N).isCovariantDerivativeOn
              (s := e.baseSet)) x v w) =
          TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
            ((CovariantDerivative.leviCivitaConnection I N).isCovariantDerivativeOn
              (s := e.baseSet)) x v w +
            mvfderiv I (f j) x (e.symmL ℝ x w) • v +
            mvfderiv I (f j) x (e.symmL ℝ x v) • w -
            inner ℝ (e.symmL ℝ x w) (e.symmL ℝ x v) •
              e.continuousLinearMapAt ℝ x (TauCeti.Manifold.mgradient I (f j) x) := by
      have hlhs :
          (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) :=
              ⟨(conformalMetric g₀ (hf j)).toRiemannianMetric⟩;
            CovariantDerivative.leviCivitaConnection I N (fun y ↦ e.symm y v) x (e.symm x w)) =
            e.symmL ℝ x (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) :=
                ⟨(conformalMetric g₀ (hf j)).toRiemannianMetric⟩;
              TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
                ((CovariantDerivative.leviCivitaConnection I N).isCovariantDerivativeOn
                  (s := e.baseSet)) x v w) := by
        let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) :=
          ⟨(conformalMetric g₀ (hf j)).toRiemannianMetric⟩
        rw [e.symmL_apply (R := ℝ) hx_base]
        exact TauCeti.Manifold.covariantDerivative_symm_apply_symm _ _ hx_base v w
      have hrhs :
          CovariantDerivative.leviCivitaConnection I N (fun y ↦ e.symm y v) x (e.symm x w) =
            e.symmL ℝ x (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
              ((CovariantDerivative.leviCivitaConnection I N).isCovariantDerivativeOn
                (s := e.baseSet)) x v w) := by
        rw [e.symmL_apply (R := ℝ) hx_base]
        exact TauCeti.Manifold.covariantDerivative_symm_apply_symm _ _ hx_base v w
      have hstep := congrArg (e.continuousLinearMapAt ℝ x) (hlhs.symm.trans (hconf.trans (by
        rw [hrhs, ← e.symmL_apply (R := ℝ) hx_base v, ← e.symmL_apply (R := ℝ) hx_base w])))
      simp only [map_sub, map_add, map_smul, e.continuousLinearMapAt_symmL hx_base] at hstep
      exact hstep
    rw [hΓ_eq]
    have hgrad_le : ‖TauCeti.Manifold.mgradient I (f j) x‖ ≤ B₁' :=
      (hgrad_bound j x).trans (le_max_left B₁ 0)
    have hdf_le : ∀ ξ : TangentSpace I x, |mvfderiv I (f j) x ξ| ≤ B₁' * ‖ξ‖ := fun ξ ↦ by
      rw [← TauCeti.Manifold.inner_mgradient]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg _))
    have hterm0 : ‖TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
        ((CovariantDerivative.leviCivitaConnection I N).isCovariantDerivativeOn
          (s := e.baseSet)) x v w‖ ≤ B₀ * ‖v‖ * ‖w‖ := by
      calc _ ≤ ‖TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
            ((CovariantDerivative.leviCivitaConnection I N).isCovariantDerivativeOn
              (s := e.baseSet)) x v‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
            ((CovariantDerivative.leviCivitaConnection I N).isCovariantDerivativeOn
              (s := e.baseSet)) x‖ * ‖v‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (B₀ * ‖v‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hB₀.2 x hxK) (norm_nonneg _)) (norm_nonneg _)
    have hterm1 : ‖mvfderiv I (f j) x (e.symmL ℝ x w) • v‖ ≤ B₁' * C_symm * ‖v‖ * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |mvfderiv I (f j) x (e.symmL ℝ x w)| * ‖v‖
          ≤ (B₁' * ‖e.symmL ℝ x w‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (hdf_le _) (norm_nonneg _)
        _ ≤ (B₁' * (C_symm * ‖w‖)) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hsymm_norm w) hB₁'_nn) (norm_nonneg _)
        _ = B₁' * C_symm * ‖v‖ * ‖w‖ := by ring
    have hterm2 : ‖mvfderiv I (f j) x (e.symmL ℝ x v) • w‖ ≤ B₁' * C_symm * ‖v‖ * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |mvfderiv I (f j) x (e.symmL ℝ x v)| * ‖w‖
          ≤ (B₁' * ‖e.symmL ℝ x v‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (hdf_le _) (norm_nonneg _)
        _ ≤ (B₁' * (C_symm * ‖v‖)) * ‖w‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hsymm_norm v) hB₁'_nn) (norm_nonneg _)
        _ = B₁' * C_symm * ‖v‖ * ‖w‖ := by ring
    have hterm3 : ‖inner ℝ (e.symmL ℝ x w) (e.symmL ℝ x v) •
        e.continuousLinearMapAt ℝ x (TauCeti.Manifold.mgradient I (f j) x)‖ ≤
        C_symm ^ 2 * C_clm * B₁' * ‖v‖ * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |inner ℝ (e.symmL ℝ x w) (e.symmL ℝ x v)| *
            ‖e.continuousLinearMapAt ℝ x (TauCeti.Manifold.mgradient I (f j) x)‖
          ≤ (‖e.symmL ℝ x w‖ * ‖e.symmL ℝ x v‖) *
              (C_clm * ‖TauCeti.Manifold.mgradient I (f j) x‖) :=
            mul_le_mul (abs_real_inner_le_norm _ _) (hclm_norm _) (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ ((C_symm * ‖w‖) * (C_symm * ‖v‖)) * (C_clm * B₁') :=
            mul_le_mul
              (mul_le_mul (hsymm_norm w) (hsymm_norm v) (norm_nonneg _)
                (mul_nonneg hC_symm_nn (norm_nonneg _)))
              (mul_le_mul_of_nonneg_left hgrad_le hC_clm_nn)
              (mul_nonneg hC_clm_nn (norm_nonneg _))
              (mul_nonneg (mul_nonneg hC_symm_nn (norm_nonneg _))
                (mul_nonneg hC_symm_nn (norm_nonneg _)))
        _ = C_symm ^ 2 * C_clm * B₁' * ‖v‖ * ‖w‖ := by ring
    calc _ ≤ ‖TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
            ((CovariantDerivative.leviCivitaConnection I N).isCovariantDerivativeOn
              (s := e.baseSet)) x v w +
            mvfderiv I (f j) x (e.symmL ℝ x w) • v +
            mvfderiv I (f j) x (e.symmL ℝ x v) • w‖ +
          ‖inner ℝ (e.symmL ℝ x w) (e.symmL ℝ x v) •
            e.continuousLinearMapAt ℝ x (TauCeti.Manifold.mgradient I (f j) x)‖ :=
          norm_sub_le _ _
      _ ≤ (‖TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
            ((CovariantDerivative.leviCivitaConnection I N).isCovariantDerivativeOn
              (s := e.baseSet)) x v w‖ +
          ‖mvfderiv I (f j) x (e.symmL ℝ x w) • v‖) +
          ‖mvfderiv I (f j) x (e.symmL ℝ x v) • w‖ +
          ‖inner ℝ (e.symmL ℝ x w) (e.symmL ℝ x v) •
            e.continuousLinearMapAt ℝ x (TauCeti.Manifold.mgradient I (f j) x)‖ := by
          gcongr
          calc _ ≤ _ + _ := norm_add_le _ _
            _ ≤ _ := add_le_add_left (norm_add_le _ _) _
      _ ≤ (B₀ * ‖v‖ * ‖w‖ + B₁' * C_symm * ‖v‖ * ‖w‖) +
          B₁' * C_symm * ‖v‖ * ‖w‖ + C_symm ^ 2 * C_clm * B₁' * ‖v‖ * ‖w‖ := by
          gcongr
      _ = (B₀ + 2 * B₁' * C_symm + C_symm ^ 2 * C_clm * B₁') * ‖v‖ * ‖w‖ := by ring
  choose B_i hB_i using hchart_bound
  set B_unif : ℝ :=
    if hk : 0 < k then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) B_i else 0
  refine lem_inj g₀ (fun j ↦ conformalMetric g₀ (hf j)) ?_ ?_ ⟨Λ, hcurv⟩
  · refine ⟨Real.exp a, Real.exp_pos a, Real.exp b, Real.exp_pos b, fun j x v ↦ ?_⟩
    rw [conformalMetric_inner]
    have hnn : 0 ≤ g₀.inner x v v := real_inner_self_nonneg (x := v)
    have h1 : Real.exp a ^ 2 ≤ Real.exp (2 * f j x) := by
      rw [sq, ← Real.exp_add, ← two_mul]
      exact Real.exp_le_exp.mpr (by linarith [(hf_bound j x).1])
    have h2 : Real.exp (2 * f j x) ≤ Real.exp b ^ 2 := by
      rw [sq, ← Real.exp_add, ← two_mul]
      exact Real.exp_le_exp.mpr (by linarith [(hf_bound j x).2])
    exact ⟨mul_le_mul_of_nonneg_right h1 hnn, mul_le_mul_of_nonneg_right h2 hnn⟩
  · refine ⟨k, p, U, B_unif, hU_open, hU_sub, hU_cov, fun j i x hx ↦ ?_⟩
    have hk_pos : 0 < k := Nat.pos_of_ne_zero (Fin.pos i).ne'
    have hle : B_i i ≤ B_unif := by
      simp only [B_unif, hk_pos, ↓reduceDIte]
      exact Finset.le_sup' B_i (Finset.mem_univ i)
    exact (hB_i i j x hx).trans hle

end ConformalInjectivity

end Papers.arxiv_2608_20888
