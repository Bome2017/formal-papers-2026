module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhang Liu, "A Smooth Nonnegatively Curved
   Sphere Whose Zero-Curvature Point Locus Has Hausdorff Dimension 1/2", arXiv:2609.27898,
   https://arxiv.org/abs/2609.27898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Hausdorff
public import Papers.arxiv_2609_27898.CantorSet
public import Papers.arxiv_2609_27898.Hypersurface
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Global Curvature, Zero-Curvature Point Locus, and Hausdorff Dimension

This module establishes the global sectional curvature properties of the smooth closed convex
hypersurface $\Sigma \subset \mathbb{R}^{m+1}$ with its induced Riemannian metric $g$, identifies
its zero-curvature point locus $\mathcal{Z}(g)$ with the Cantor curve image on the first coordinate
axis, proves bi-Lipschitz equivalence between $\mathcal{Z}(g)$ and a self-similar Cantor set,
computes the Hausdorff dimension of $\mathcal{Z}(g)$ in the intrinsic Riemannian metric, the
ambient Euclidean metric, and chartwise manifold Hausdorff dimension, shows that the complement
$\Sigma \setminus \mathcal{Z}(g)$ is open and dense, and concludes the main theorem and its
generalization to any prescribed Hausdorff dimension $\alpha \in (0, 1)$.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_27898

open Bundle ContinuousLinearMap CovariantDerivative Filter Function Manifold Metric Set
  TopologicalSpace Topology
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold NNReal Pointwise TauCeti Topology

/-! ### Part 1: Axis Curve, Global Sectional Curvature, and Exact Zero-Curvature Point Locus -/

/-- For $|t| < 1$, the axis multiple $t e_0$ lies in the open unit ball $B^m$. -/
theorem smul_axisVec_mem_ball {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : |t| < 1) :
    t • axisVec hm ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_axisVec, mul_one, Real.norm_eq_abs]
  exact ht

private lemma abs_lt_one_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (-1 / 16 : ℝ) (1 / 16)) :
    |t| < 1 :=
  abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma abs_le_one_sixteenth_of_mem_Icc {t : ℝ}
    (ht : t ∈ Set.Icc (-1 / 16 : ℝ) (1 / 16)) : |t| ≤ 1 / 16 :=
  abs_le.mpr ⟨by linarith [ht.1], ht.2⟩

/-- Curve $\gamma(t) = ((t, 0), F(t, 0))$ in $(\Sigma, g)$ for $|t| < 1$, extended by a constant
point for $|t| \ge 1$. -/
def axisCurve {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) (t : ℝ) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  if ht : |t| < 1 then
    lowerGraphToHypersurface hm hq_smooth hq_bounds
      (TauCeti.WithMetric.toWithMetric
        (graphMetric (unitBallOpens m) (globalF hm q) (contDiffOn_globalF hm hq_smooth))
        ⟨t • axisVec hm, smul_axisVec_mem_ball hm ht⟩)
  else
    lowerGraphToHypersurface hm hq_smooth hq_bounds
      (TauCeti.WithMetric.toWithMetric
        (graphMetric (unitBallOpens m) (globalF hm q) (contDiffOn_globalF hm hq_smooth))
        ⟨0, Metric.mem_ball_self zero_lt_one⟩)

/-- Definitional unfolding of `axisCurve`. -/
theorem axisCurve_def {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    axisCurve hm hq_smooth hq_bounds = fun t ↦
      if ht : |t| < 1 then
        lowerGraphToHypersurface hm hq_smooth hq_bounds
          (TauCeti.WithMetric.toWithMetric
            (graphMetric (unitBallOpens m) (globalF hm q) (contDiffOn_globalF hm hq_smooth))
            ⟨t • axisVec hm, smul_axisVec_mem_ball hm ht⟩)
      else
        lowerGraphToHypersurface hm hq_smooth hq_bounds
          (TauCeti.WithMetric.toWithMetric
            (graphMetric (unitBallOpens m) (globalF hm q) (contDiffOn_globalF hm hq_smooth))
            ⟨0, Metric.mem_ball_self zero_lt_one⟩) := by
  intros; rfl

/-- Evaluation of `axisCurve` for $|t| < 1$. -/
theorem axisCurve_of_abs_lt_one {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {t : ℝ} (ht : |t| < 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    axisCurve hm hq_smooth hq_bounds t =
      lowerGraphToHypersurface hm hq_smooth hq_bounds
        (TauCeti.WithMetric.toWithMetric
          (graphMetric (unitBallOpens m) (globalF hm q) (contDiffOn_globalF hm hq_smooth))
          ⟨t • axisVec hm, smul_axisVec_mem_ball hm ht⟩) := by
  intros
  rw [axisCurve_def]
  simp [ht]

/-- Ambient coordinates of `axisCurve` for $|t| < 1$. -/
@[simp]
theorem coe_ofWithMetric_axisCurve {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {t : ℝ} (ht : |t| < 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    ((axisCurve hm hq_smooth hq_bounds t).ofWithMetric : EuclideanSpace ℝ (Fin (m + 1))) =
      graphEmbed m (t • axisVec hm) (globalF hm q (t • axisVec hm)) := by
  intros
  rw [axisCurve_of_abs_lt_one hm hq_smooth hq_bounds ht,
    coe_ofWithMetric_lowerGraphToHypersurface]

/-- Ambient coordinates of `axisCurve` on $[-1/16, 1/16]$, where $F(t e_0) = u(t) - 1/2$. -/
theorem coe_ofWithMetric_axisCurve_of_abs_le {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {t : ℝ} (ht : |t| ≤ 1 / 16) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    ((axisCurve hm hq_smooth hq_bounds t).ofWithMetric : EuclideanSpace ℝ (Fin (m + 1))) =
      graphEmbed m (t • axisVec hm) (localU1D q t - 1 / 2) := by
  intros
  rw [coe_ofWithMetric_axisCurve hm hq_smooth hq_bounds (by linarith),
    globalF_smul_axisVec hm hq_smooth hq_bounds ht]

/-- `axisCurve` is injective on $(-1, 1)$. -/
theorem injOn_axisCurve_Ioo {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    Set.InjOn (axisCurve hm hq_smooth hq_bounds) (Set.Ioo (-1 : ℝ) 1) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  fun s hs t ht hst ↦ by
    have hs1 : |s| < 1 := abs_lt.mpr hs
    have ht1 : |t| < 1 := abs_lt.mpr ht
    have hamb := congrArg (fun z ↦ (z.ofWithMetric : EuclideanSpace ℝ (Fin (m + 1)))) hst
    rw [coe_ofWithMetric_axisCurve hm hq_smooth hq_bounds hs1,
      coe_ofWithMetric_axisCurve hm hq_smooth hq_bounds ht1, graphEmbed_eq_iff] at hamb
    have hcoord := congrArg (tCoordCLM hm) hamb.1
    simpa [map_smul, tCoordCLM_axisVec] using hcoord

/-- `axisCurve` is $C^\infty$ at every $t$ with $|t| < 1$. -/
theorem contMDiffAt_axisCurve {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {t : ℝ} (ht : |t| < 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 m) ∞ (axisCurve hm hq_smooth hq_bounds) t :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  by
    let U : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
    let cU : U → unitBallOpens m :=
      fun r ↦ ⟨r.1 • axisVec hm, smul_axisVec_mem_ball hm (abs_lt.mpr r.2)⟩
    have hcU : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ cU := by
      rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (unitBallOpens m) cU]
      have hlin : ContDiff ℝ ∞ (fun s : ℝ ↦ s • axisVec hm) := contDiff_id.smul contDiff_const
      exact hlin.contMDiff.comp contMDiff_subtype_val
    let φ : U → TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds) :=
      lowerGraphToHypersurface hm hq_smooth hq_bounds ∘
        TauCeti.WithMetric.toWithMetric
          (graphMetric (unitBallOpens m) (globalF hm q) (contDiffOn_globalF hm hq_smooth)) ∘ cU
    have hφ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 m) ∞ φ :=
      (isLocalRiemannianIsometry_lowerGraphToHypersurface hm hq_smooth hq_bounds).contMDiff.comp
        (TauCeti.WithMetric.contMDiff_toWithMetric.comp hcU)
    let tU : U := ⟨t, abs_lt.mp ht⟩
    let dflt : ℝ → TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds) :=
      fun _ ↦ axisCurve hm hq_smooth hq_bounds 0
    have hext : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 m) ∞ (Subtype.val.extend φ dflt) tU.1 :=
      (hφ tU).extend_subtypeVal dflt
    have heq : axisCurve hm hq_smooth hq_bounds =ᶠ[𝓝 tU.1] Subtype.val.extend φ dflt := by
      filter_upwards [isOpen_Ioo.mem_nhds tU.2] with r hr
      let rU : U := ⟨r, hr⟩
      have h1 : Subtype.val.extend φ dflt rU.1 = φ rU :=
        Subtype.val_injective.extend_apply φ dflt rU
      rw [show r = rU.1 from rfl, h1]
      exact axisCurve_of_abs_lt_one hm hq_smooth hq_bounds (abs_lt.mpr hr)
    exact hext.congr_of_eventuallyEq heq

/-- On the upper spherical collar, the induced metric on $(\Sigma, g)$ has constant sectional
curvature $1$. -/
theorem sectionalCurvature_upperCollar_eq_one {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (p : upperCollarSphereOpens m) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    let _ := t2Space_withMetric_hypersurface hm hq_smooth hq_bounds
    ∀ (u v : TangentSpace (𝓡 m) (upperCollarToHypersurface hm hq_smooth hq_bounds p)),
      LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection (𝓡 m)
          (TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds))).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection (𝓡 m))
          (upperCollarToHypersurface hm hq_smooth hq_bounds p) u v = 1 :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  let _ := t2Space_withMetric_hypersurface hm hq_smooth hq_bounds
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  fun u v huv ↦ by
    have hiso := isLocalRiemannianIsometry_upperCollarToHypersurface hm hq_smooth hq_bounds
    have hval := isLocalRiemannianIsometry_upperCollarVal m
    obtain ⟨e, he⟩ := hiso.exists_linearIsometryEquiv_eq_mfderiv p
    obtain ⟨u₀, rfl⟩ := e.surjective u
    obtain ⟨v₀, rfl⟩ := e.surjective v
    have hli₀ : LinearIndependent ℝ ![u₀, v₀] := by
      have hcomp : e.toLinearEquiv ∘ ![u₀, v₀] = ![e u₀, e v₀] := by
        ext i; fin_cases i <;> simp
      rw [← hcomp] at huv
      exact (e.toLinearEquiv.toLinearMap.linearIndependent_iff
        (LinearEquiv.ker e.toLinearEquiv)).mp huv
    obtain ⟨e', he'⟩ := hval.exists_linearIsometryEquiv_eq_mfderiv p
    have hli₁ : LinearIndependent ℝ ![e' u₀, e' v₀] := by
      have hcomp : e'.toLinearEquiv ∘ ![u₀, v₀] = ![e' u₀, e' v₀] := by
        ext i; fin_cases i <;> simp
      rw [← hcomp]
      exact (e'.toLinearEquiv.toLinearMap.linearIndependent_iff
        (LinearEquiv.ker e'.toLinearEquiv)).mpr hli₀
    rw [he u₀, he v₀, hiso.sectionalCurvature_mfderiv p u₀ v₀,
      ← hval.sectionalCurvature_mfderiv p u₀ v₀, ← he' u₀, ← he' v₀]
    exact ((TauCeti.hasConstantSectionalCurvature_sphere (n := m)
      (E := EuclideanSpace ℝ (Fin (m + 1)))).hasSectionalCurvatureAt p.1).sectionalCurvature_eq
      (e' u₀) (e' v₀) hli₁

/-- Every tangent $2$-plane at every point of $(\Sigma, g)$ has nonnegative sectional curvature. -/
theorem sectionalCurvature_hypersurface_nonneg {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    let _ := t2Space_withMetric_hypersurface hm hq_smooth hq_bounds
    ∀ (z : TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds))
      (u v : TangentSpace (𝓡 m) z),
      LinearIndependent ℝ ![u, v] →
      0 ≤ (leviCivitaConnection (𝓡 m)
          (TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds))).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection (𝓡 m)) z u v :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  let _ := t2Space_withMetric_hypersurface hm hq_smooth hq_bounds
  fun z u v huv ↦ by
    by_cases hz : z ∈ Set.range (lowerGraphToHypersurface hm hq_smooth hq_bounds)
    · obtain ⟨x, rfl⟩ := hz
      have hiso := isLocalRiemannianIsometry_lowerGraphToHypersurface hm hq_smooth hq_bounds
      obtain ⟨e, he⟩ := hiso.exists_linearIsometryEquiv_eq_mfderiv x
      obtain ⟨u₀, rfl⟩ := e.surjective u
      obtain ⟨v₀, rfl⟩ := e.surjective v
      have hli₀ : LinearIndependent ℝ ![u₀, v₀] := by
        have hcomp : e.toLinearEquiv ∘ ![u₀, v₀] = ![e u₀, e v₀] := by
          ext i; fin_cases i <;> simp
        rw [← hcomp] at huv
        exact (e.toLinearEquiv.toLinearMap.linearIndependent_iff
          (LinearEquiv.ker e.toLinearEquiv)).mp huv
      rw [he u₀, he v₀, hiso.sectionalCurvature_mfderiv x u₀ v₀]
      exact sectionalCurvature_graph_nonneg_of_hessian_psd (contDiffOn_globalF hm hq_smooth) x
        (hessian_globalF_posSemidef hm hq_smooth hq_bounds x.ofWithMetric.2) u₀ v₀ hli₀
    · obtain ⟨p, rfl⟩ := notMem_range_lowerGraph_imp_mem_range_upperCollar hm hq_smooth hq_bounds
        z hz
      rw [sectionalCurvature_upperCollar_eq_one hm hq_smooth hq_bounds p u v huv]
      exact zero_le_one

private lemma linearIndependent_axisVec_single {m : ℕ} (hm2 : 2 ≤ m) :
    let hm1 : 1 ≤ m := by omega
    LinearIndependent ℝ ![axisVec hm1, EuclideanSpace.single ⟨1, hm2⟩ (1 : ℝ)] := by
  intro hm1
  have horth := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin m)).linearIndependent
  have hcomp : (fun i : Fin 2 ↦
      EuclideanSpace.single (𝕜 := ℝ) (ι := Fin m) (![(⟨0, hm1⟩ : Fin m), ⟨1, hm2⟩] i) 1) =
      ![axisVec hm1, EuclideanSpace.single ⟨1, hm2⟩ (1 : ℝ)] := by
    funext i
    fin_cases i
    · simp [axisVec_def]
    · simp
  rw [← hcomp]
  refine horth.comp ![(⟨0, hm1⟩ : Fin m), ⟨1, hm2⟩] ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Exact description of the zero-curvature point locus $\mathcal{Z}(g)$ of $(\Sigma, g)$ as the
image of $E = q^{-1}(\{0\})$ under `axisCurve`. -/
theorem zeroCurvatureLocus_hypersurface_eq {m : ℕ} (hm2 : 2 ≤ m) {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16)) :
    let hm1 : 1 ≤ m := by omega
    let _ := hypersurfaceChartedSpace hm1 hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm1 hq_smooth hq_bounds
    let _ := t2Space_withMetric_hypersurface hm1 hq_smooth hq_bounds
    zeroCurvatureLocus (𝓡 m)
        (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds)) =
      axisCurve hm1 hq_smooth hq_bounds '' E := by
  intro hm1 _ _ _
  ext z
  constructor
  · intro hz
    by_cases hrange : z ∈ Set.range (lowerGraphToHypersurface hm1 hq_smooth hq_bounds)
    · obtain ⟨x, rfl⟩ := hrange
      have hiso := isLocalRiemannianIsometry_lowerGraphToHypersurface hm1 hq_smooth hq_bounds
      have hx_zero : x ∈ zeroCurvatureLocus 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) :=
        (IsLocalRiemannianIsometry.mem_zeroCurvatureLocus_iff hiso x).mp hz
      have hxK : x.ofWithMetric.1 ∈ singularLocus hm1 E := by
        by_contra hnotK
        exact not_mem_zeroCurvatureLocus_of_hessian_posDef (contDiffOn_globalF hm1 hq_smooth) x
          (fun w hw ↦ hessian_globalF_posDef_of_notMem_singularLocus hm1 hq_smooth hq_bounds
            hq_zero x.ofWithMetric.2 hnotK hw) hx_zero
      obtain ⟨t, htE, htx⟩ := (mem_singularLocus_iff_exists hm1).mp hxK
      refine ⟨t, htE, ?_⟩
      rw [axisCurve_of_abs_lt_one hm1 hq_smooth hq_bounds (abs_lt_one_of_mem_Icc (hE_sub htE))]
      congr 1
      exact TauCeti.WithMetric.ofWithMetric_injective (Subtype.ext htx.symm)
    · obtain ⟨p, rfl⟩ := notMem_range_lowerGraph_imp_mem_range_upperCollar hm1 hq_smooth hq_bounds
        z hrange
      obtain ⟨u, v, huv, hsec0⟩ :=
        (mem_zeroCurvatureLocus_iff (𝓡 m) (upperCollarToHypersurface hm1 hq_smooth hq_bounds p)).mp
          hz
      have hsec1 : (leviCivitaConnection (𝓡 m)
          (TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds))).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection (𝓡 m))
          (upperCollarToHypersurface hm1 hq_smooth hq_bounds p) u v = 1 :=
        sectionalCurvature_upperCollar_eq_one hm1 hq_smooth hq_bounds p u v huv
      linarith
  · rintro ⟨t, htE, rfl⟩
    have ht1 : |t| < 1 := abs_lt_one_of_mem_Icc (hE_sub htE)
    rw [axisCurve_of_abs_lt_one hm1 hq_smooth hq_bounds ht1]
    have hiso := isLocalRiemannianIsometry_lowerGraphToHypersurface hm1 hq_smooth hq_bounds
    rw [IsLocalRiemannianIsometry.mem_zeroCurvatureLocus_iff hiso]
    let x₀ : TauCeti.WithMetric (graphMetric (unitBallOpens m) (globalF hm1 q)
        (contDiffOn_globalF hm1 hq_smooth)) :=
      TauCeti.WithMetric.toWithMetric _ ⟨t • axisVec hm1, smul_axisVec_mem_ball hm1 ht1⟩
    have hxK : x₀.ofWithMetric.1 ∈ singularLocus hm1 E :=
      (mem_singularLocus_iff_exists hm1).mpr ⟨t, htE, rfl⟩
    exact mem_zeroCurvatureLocus_of_hessian_null (contDiffOn_globalF hm1 hq_smooth) x₀
      (axisVec hm1) (EuclideanSpace.single ⟨1, hm2⟩ 1) (linearIndependent_axisVec_single hm2)
      (hessian_globalF_axisVec_eq_zero hm1 hq_smooth hq_bounds hq_zero hE_sub hxK _)
      (hessian_globalF_axisVec_eq_zero hm1 hq_smooth hq_bounds hq_zero hE_sub hxK _)

/-- Ambient description of the zero-curvature point locus in `hypersurface hm1 q`:
$\mathcal{Z}(g) = \{((t, 0), F(t, 0)) : t \in E\}$. -/
theorem ofWithMetric_zeroCurvatureLocus_hypersurface_eq {m : ℕ} (hm2 : 2 ≤ m)
    {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16)) :
    let hm1 : 1 ≤ m := by omega
    let _ := hypersurfaceChartedSpace hm1 hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm1 hq_smooth hq_bounds
    let _ := t2Space_withMetric_hypersurface hm1 hq_smooth hq_bounds
    TauCeti.WithMetric.ofWithMetric ''
        zeroCurvatureLocus (𝓡 m)
          (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds)) =
      { p : hypersurface hm1 q |
        ∃ t ∈ E, (p : EuclideanSpace ℝ (Fin (m + 1))) =
          graphEmbed m (t • axisVec hm1) (globalF hm1 q (t • axisVec hm1)) } := by
  intro hm1 _ _ _
  have hZ : zeroCurvatureLocus (𝓡 m)
      (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds)) =
      axisCurve hm1 hq_smooth hq_bounds '' E :=
    zeroCurvatureLocus_hypersurface_eq hm2 hq_smooth hq_bounds hq_zero hE_sub
  rw [hZ, ← Set.image_comp]
  ext p
  constructor
  · rintro ⟨t, htE, rfl⟩
    exact ⟨t, htE, coe_ofWithMetric_axisCurve hm1 hq_smooth hq_bounds
      (abs_lt_one_of_mem_Icc (hE_sub htE))⟩
  · rintro ⟨t, htE, hp⟩
    refine ⟨t, htE, Subtype.ext ?_⟩
    rw [Function.comp_apply,
      coe_ofWithMetric_axisCurve hm1 hq_smooth hq_bounds (abs_lt_one_of_mem_Icc (hE_sub htE)), hp]

/-- At every point outside $\mathcal{Z}(g)$, every tangent $2$-plane of $(\Sigma, g)$ has strictly
positive sectional curvature. -/
theorem sectionalCurvature_hypersurface_pos_of_notMem_zeroCurvatureLocus {m : ℕ} (hm : 1 ≤ m)
    {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    let _ := t2Space_withMetric_hypersurface hm hq_smooth hq_bounds
    ∀ (z : TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds)),
      z ∉ zeroCurvatureLocus (𝓡 m)
        (M := TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds)) →
      ∀ (u v : TangentSpace (𝓡 m) z),
        LinearIndependent ℝ ![u, v] →
        0 < (leviCivitaConnection (𝓡 m)
            (TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds))).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection (𝓡 m)) z u v := by
  intro _ _ _ z hz_not u v huv
  have hge : 0 ≤ (leviCivitaConnection (𝓡 m)
      (TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds))).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 m)) z u v :=
    sectionalCurvature_hypersurface_nonneg hm hq_smooth hq_bounds z u v huv
  have hne : (leviCivitaConnection (𝓡 m)
      (TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds))).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 m)) z u v ≠ 0 :=
    fun h0 ↦ hz_not ((mem_zeroCurvatureLocus_iff (𝓡 m) z).mpr ⟨u, v, huv, h0⟩)
  exact lt_of_le_of_ne hge hne.symm

/-! ### Part 2: Bi-Lipschitz Equivalence, Hausdorff Dimension, and Open Dense Complement -/

/-- Upper Lipschitz constant $\sqrt{1 + \varepsilon^2}$ for `axisCurve` on $[-1/16, 1/16]$. -/
def zeroLocusLipConst : ℝ≥0 :=
  Real.toNNReal (Real.sqrt (1 + localEps ^ 2))

/-- Definitional unfolding of `zeroLocusLipConst`. -/
theorem zeroLocusLipConst_def :
    zeroLocusLipConst = Real.toNNReal (Real.sqrt (1 + localEps ^ 2)) := by rfl

/-- `zeroLocusLipConst` is strictly positive. -/
theorem zeroLocusLipConst_pos : 0 < zeroLocusLipConst := by
  rw [zeroLocusLipConst_def, Real.toNNReal_pos]
  exact Real.sqrt_pos_of_pos (by positivity)

/-- Coercion of `zeroLocusLipConst` to `ℝ`. -/
@[simp]
theorem coe_zeroLocusLipConst :
    (zeroLocusLipConst : ℝ) = Real.sqrt (1 + localEps ^ 2) :=
  Real.coe_toNNReal _ (Real.sqrt_nonneg _)

private lemma graphEmbed_sub {m : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin m)) (z₁ z₂ : ℝ) :
    graphEmbed m x₁ z₁ - graphEmbed m x₂ z₂ = graphEmbed m (x₁ - x₂) (z₁ - z₂) := by
  have h1 : graphEmbedCLM m (x₁, z₁) - graphEmbedCLM m (x₂, z₂) =
      graphEmbedCLM m ((x₁, z₁) - (x₂, z₂)) :=
    (map_sub (graphEmbedCLM m) (x₁, z₁) (x₂, z₂)).symm
  simpa only [Prod.mk_sub_mk, graphEmbedCLM_apply] using h1

/-- Ambient Euclidean chordal lower bound for `axisCurve` on $(-1, 1)$:
$|s - t| \le \| \Phi(s) - \Phi(t) \|$. -/
theorem abs_sub_le_ambient_dist_axisCurve {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {s t : ℝ} (hs : |s| < 1) (ht : |t| < 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    |s - t| ≤ dist
      ((axisCurve hm hq_smooth hq_bounds s).ofWithMetric : EuclideanSpace ℝ (Fin (m + 1)))
      ((axisCurve hm hq_smooth hq_bounds t).ofWithMetric : EuclideanSpace ℝ (Fin (m + 1))) := by
  intro _ _
  rw [dist_eq_norm, coe_ofWithMetric_axisCurve hm hq_smooth hq_bounds hs,
    coe_ofWithMetric_axisCurve hm hq_smooth hq_bounds ht, graphEmbed_sub, ← sub_smul]
  have hsq : (s - t) ^ 2 ≤
      ‖graphEmbed m ((s - t) • axisVec hm)
        (globalF hm q (s • axisVec hm) - globalF hm q (t • axisVec hm))‖ ^ 2 := by
    rw [norm_sq_graphEmbed, norm_smul, norm_axisVec, mul_one, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (globalF hm q (s • axisVec hm) - globalF hm q (t • axisVec hm))]
  nlinarith [abs_nonneg (s - t), sq_abs (s - t),
    norm_nonneg (graphEmbed m ((s - t) • axisVec hm)
      (globalF hm q (s • axisVec hm) - globalF hm q (t • axisVec hm)))]

/-- Ambient Euclidean upper Lipschitz bound for `axisCurve` on $[-1/16, 1/16]$. -/
theorem ambient_dist_axisCurve_le {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {s t : ℝ} (hs : s ∈ Set.Icc (-1 / 16 : ℝ) (1 / 16))
    (ht : t ∈ Set.Icc (-1 / 16 : ℝ) (1 / 16)) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    dist
      ((axisCurve hm hq_smooth hq_bounds s).ofWithMetric : EuclideanSpace ℝ (Fin (m + 1)))
      ((axisCurve hm hq_smooth hq_bounds t).ofWithMetric : EuclideanSpace ℝ (Fin (m + 1))) ≤
      Real.sqrt (1 + localEps ^ 2) * |s - t| := by
  intro _ _
  rw [dist_eq_norm,
    coe_ofWithMetric_axisCurve_of_abs_le hm hq_smooth hq_bounds
      (abs_le_one_sixteenth_of_mem_Icc hs),
    coe_ofWithMetric_axisCurve_of_abs_le hm hq_smooth hq_bounds
      (abs_le_one_sixteenth_of_mem_Icc ht),
    graphEmbed_sub, sub_sub_sub_cancel_right, ← sub_smul]
  have hu_lip : |localU1D q s - localU1D q t| ≤ localEps * |s - t| := by
    have hu_diff : ∀ r, HasDerivAt (localU1D q) (deriv (localU1D q) r) r := fun r ↦ by
      rw [deriv_localU1D hq_smooth r]
      exact hasDerivAt_localU1D hq_smooth r
    have hmv : ‖localU1D q s - localU1D q t‖ ≤ localEps * ‖s - t‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r _ ↦ (hu_diff r).hasDerivWithinAt)
        (fun r hr ↦ ?_) (convex_Icc (-1 / 16 : ℝ) (1 / 16)) ht hs
      rw [Real.norm_eq_abs]
      have hr_abs : |r| ≤ 1 / 16 := abs_le_one_sixteenth_of_mem_Icc hr
      calc
        |deriv (localU1D q) r| ≤ localEps * |r| := abs_deriv_localU1D_le hq_smooth hq_bounds r
        _ ≤ localEps * 1 := mul_le_mul_of_nonneg_left (by linarith) localEps_pos.le
        _ = localEps := mul_one _
    simpa [Real.norm_eq_abs] using hmv
  have hsq : ‖graphEmbed m ((s - t) • axisVec hm) (localU1D q s - localU1D q t)‖ ^ 2 ≤
      (Real.sqrt (1 + localEps ^ 2) * |s - t|) ^ 2 := by
    rw [norm_sq_graphEmbed, norm_smul, norm_axisVec, mul_one, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (by positivity), sq_abs]
    have hsq_u : (localU1D q s - localU1D q t) ^ 2 ≤ (localEps * |s - t|) ^ 2 := by
      nlinarith [abs_nonneg (localU1D q s - localU1D q t), sq_abs (localU1D q s - localU1D q t),
        abs_nonneg (s - t), localEps_pos]
    rw [mul_pow, sq_abs] at hsq_u
    linarith
  have hnonneg : 0 ≤ Real.sqrt (1 + localEps ^ 2) * |s - t| := by positivity
  nlinarith [norm_nonneg (graphEmbed m ((s - t) • axisVec hm) (localU1D q s - localU1D q t))]

/-- Intrinsic Riemannian speed of `axisCurve` at $r \in [-1/16, 1/16]$ equals
$\sqrt{1 + u'(r)^2}$. -/
theorem norm_curveVelocity_axisCurve {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {r : ℝ} (hr : |r| ≤ 1 / 16) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    ‖TauCeti.Manifold.curveVelocity (𝓡 m) (axisCurve hm hq_smooth hq_bounds) r‖ =
      Real.sqrt (1 + deriv (localU1D q) r ^ 2) := by
  intro _ _
  have hr1 : |r| < 1 := by linarith
  have himm :=
    (isIsometricEmbedding_withMetric_hypersurface hm hq_smooth hq_bounds).isIsometricImmersion
  let f : TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds) →
      EuclideanSpace ℝ (Fin (m + 1)) :=
    fun z ↦ (z.ofWithMetric : EuclideanSpace ℝ (Fin (m + 1)))
  have hf_md : MDifferentiableAt (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) f
      (axisCurve hm hq_smooth hq_bounds r) :=
    himm.mdifferentiableAt (by simp) _
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 m) (axisCurve hm hq_smooth hq_bounds) r :=
    ((contMDiffAt_axisCurve hm hq_smooth hq_bounds hr1).of_le (by simp)).mdifferentiableAt
      one_ne_zero
  have hvel := TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ_md
  have hderiv_comp : HasDerivAt (f ∘ axisCurve hm hq_smooth hq_bounds)
      (mvfderiv (𝓡 m) f (axisCurve hm hq_smooth hq_bounds r)
        (TauCeti.Manifold.curveVelocity (𝓡 m) (axisCurve hm hq_smooth hq_bounds) r)) r :=
    TauCeti.Manifold.hasDerivAt_comp_curve hf_md hvel
  let g : ℝ → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun s ↦ graphEmbed m (s • axisVec hm) (localU1D q s - 1 / 2)
  have hfg : f ∘ axisCurve hm hq_smooth hq_bounds =ᶠ[𝓝 r] g := by
    have hr_norm : ‖r • axisVec hm‖ ≤ 1 / 16 := by
      rw [norm_smul, norm_axisVec, mul_one, Real.norm_eq_abs]
      exact hr
    have hevF := globalF_eventuallyEq_localU_of_norm_le hm hq_smooth hq_bounds hr_norm
    have hcont : Continuous (fun s : ℝ ↦ s • axisVec hm) := continuous_id.smul continuous_const
    have hev_axis : (fun s : ℝ ↦ globalF hm q (s • axisVec hm)) =ᶠ[𝓝 r]
        (fun s : ℝ ↦ localU hm q (s • axisVec hm)) :=
      hcont.continuousAt.eventually hevF
    have hIoo : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 r := isOpen_Ioo.mem_nhds (abs_lt.mp hr1)
    filter_upwards [hIoo, hev_axis] with s hs hsF
    dsimp only [Function.comp_apply, f, g]
    rw [coe_ofWithMetric_axisCurve hm hq_smooth hq_bounds (abs_lt.mpr hs), hsF,
      localU_smul_axisVec]
  have hg_deriv : HasDerivAt g (graphEmbed m (axisVec hm) (deriv (localU1D q) r)) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • axisVec hm) (axisVec hm) r := by
      simpa using (hasDerivAt_id r).smul_const (axisVec hm)
    have h2 : HasDerivAt (fun s : ℝ ↦ localU1D q s - 1 / 2) (deriv (localU1D q) r) r := by
      rw [deriv_localU1D hq_smooth r]
      exact (hasDerivAt_localU1D hq_smooth r).sub_const (1 / 2 : ℝ)
    have hpair : HasDerivAt (fun s : ℝ ↦ (s • axisVec hm, localU1D q s - 1 / 2))
        (axisVec hm, deriv (localU1D q) r) r := h1.prodMk h2
    have hcomp := (graphEmbedCLM m).hasFDerivAt.comp_hasDerivAt r hpair
    have hfun : (graphEmbedCLM m ∘ fun s : ℝ ↦ (s • axisVec hm, localU1D q s - 1 / 2)) = g := by
      funext s; exact graphEmbedCLM_apply m _
    rwa [hfun, graphEmbedCLM_apply] at hcomp
  have heq_vec : mvfderiv (𝓡 m) f (axisCurve hm hq_smooth hq_bounds r)
      (TauCeti.Manifold.curveVelocity (𝓡 m) (axisCurve hm hq_smooth hq_bounds) r) =
      graphEmbed m (axisVec hm) (deriv (localU1D q) r) :=
    (hderiv_comp.congr_of_eventuallyEq hfg.symm).unique hg_deriv
  rw [← himm.norm_mfderiv (axisCurve hm hq_smooth hq_bounds r),
    TauCeti.norm_mfderiv_eq_norm_mvfderiv, heq_vec]
  have hsq : ‖graphEmbed m (axisVec hm) (deriv (localU1D q) r)‖ ^ 2 =
      1 + deriv (localU1D q) r ^ 2 := by
    rw [norm_sq_graphEmbed, norm_axisVec, one_pow]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Canonical Riemannian `MetricSpace` on `WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds)`
whose distance is the infimum of smooth curve lengths. -/
@[reducible]
def hypersurfaceRiemannianMetricSpace {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    MetricSpace (TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds)) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  let _ := t3Space_withMetric_hypersurface hm hq_smooth hq_bounds
  let _ := connectedSpace_withMetric_hypersurface hm hq_smooth hq_bounds
  TauCeti.MetricSpace.ofRiemannianMetric (𝓡 m)
    (TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds))

/-- On $[-1/16, 1/16]$, `axisCurve` is $(1, \sqrt{1 + \varepsilon^2})$-bi-Lipschitz with respect
to the intrinsic Riemannian distance on $(\Sigma, g)$. -/
theorem biLipschitzOnWith_axisCurve_Icc {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    let _ : MetricSpace (TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds)) :=
      hypersurfaceRiemannianMetricSpace hm hq_smooth hq_bounds
    BiLipschitzOnWith 1 zeroLocusLipConst
      (axisCurve hm hq_smooth hq_bounds) (Set.Icc (-1 / 16 : ℝ) (1 / 16)) := by
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  let _ := t3Space_withMetric_hypersurface hm hq_smooth hq_bounds
  let _ := connectedSpace_withMetric_hypersurface hm hq_smooth hq_bounds
  let _ : MetricSpace (TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds)) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 m)
      (TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds))
  refine ⟨AntilipschitzOnWith.of_le_mul_dist fun s hs t ht ↦ ?_,
    TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le (I := 𝓡 m)
      Set.ordConnected_Icc
      (fun r hr ↦ (contMDiffAt_axisCurve hm hq_smooth hq_bounds
        (abs_lt_one_of_mem_Icc hr)).of_le (by simp))
      (fun r hr ↦ ?_)⟩
  · rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have himm :=
      (isIsometricEmbedding_withMetric_hypersurface hm hq_smooth hq_bounds).isIsometricImmersion
    have hedist := himm.edist_le_riemannianEDist (by simp)
      (axisCurve hm hq_smooth hq_bounds s) (axisCurve hm hq_smooth hq_bounds t)
    have hne_top : riemannianEDist (𝓡 m)
        (axisCurve hm hq_smooth hq_bounds s) (axisCurve hm hq_smooth hq_bounds t) ≠ ⊤ :=
      TauCeti.Manifold.riemannianEDist_ne_top (𝓡 m) _ _
    have hdist_le : dist
        ((axisCurve hm hq_smooth hq_bounds s).ofWithMetric : EuclideanSpace ℝ (Fin (m + 1)))
        ((axisCurve hm hq_smooth hq_bounds t).ofWithMetric : EuclideanSpace ℝ (Fin (m + 1))) ≤
        dist (axisCurve hm hq_smooth hq_bounds s) (axisCurve hm hq_smooth hq_bounds t) := by
      rw [dist_edist, TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist (𝓡 m)]
      exact ENNReal.toReal_mono hne_top hedist
    exact (abs_sub_le_ambient_dist_axisCurve hm hq_smooth hq_bounds
      (abs_lt_one_of_mem_Icc hs) (abs_lt_one_of_mem_Icc ht)).trans hdist_le
  · rw [coe_zeroLocusLipConst,
      norm_curveVelocity_axisCurve hm hq_smooth hq_bounds (abs_le_one_sixteenth_of_mem_Icc hr)]
    refine Real.sqrt_le_sqrt ?_
    have hr_abs : |r| ≤ 1 / 16 := abs_le_one_sixteenth_of_mem_Icc hr
    have hderiv_le : |deriv (localU1D q) r| ≤ localEps := calc
      |deriv (localU1D q) r| ≤ localEps * |r| := abs_deriv_localU1D_le hq_smooth hq_bounds r
      _ ≤ localEps * 1 := mul_le_mul_of_nonneg_left (by linarith) localEps_pos.le
      _ = localEps := mul_one _
    have hsq : deriv (localU1D q) r ^ 2 ≤ localEps ^ 2 := by
      nlinarith [abs_nonneg (deriv (localU1D q) r), sq_abs (deriv (localU1D q) r), localEps_pos]
    linarith

private lemma dimH_image_eq_of_biLipschitzOnWith {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {K₁ K₂ : ℝ≥0} {g : X → Y} {s : Set X} (h : BiLipschitzOnWith K₁ K₂ g s) :
    dimH (g '' s) = dimH s := by
  refine le_antisymm h.lipschitzOnWith.dimH_image_le ?_
  have hisoS : Isometry (Subtype.val : s → X) := fun _ _ ↦ rfl
  have hisoT : Isometry (Subtype.val : (g '' s) → Y) := fun _ _ ↦ rfl
  have himgS : dimH s = dimH (Set.univ : Set s) := by
    conv_lhs => rw [← Subtype.coe_image_univ s]
    exact hisoS.dimH_image (Set.univ : Set s)
  have himgT : dimH (g '' s) = dimH (Set.univ : Set (g '' s)) := by
    conv_lhs => rw [← Subtype.coe_image_univ (g '' s)]
    exact hisoT.dimH_image (Set.univ : Set (g '' s))
  rw [himgS, himgT]
  let g_res : s → g '' s := fun x ↦ ⟨g x.1, ⟨x.1, x.2, rfl⟩⟩
  have hanti : AntilipschitzWith K₁ g_res := by
    rw [antilipschitzWith_iff_le_mul_dist]
    intro x y
    exact (biLipschitzOnWith_iff_dist.mp h x.1 x.2 y.1 y.2).1
  exact (hanti.le_dimH_image Set.univ).trans (dimH_mono (Set.subset_univ _))

/-- Bijection $\Phi : E \xrightarrow{\sim} \mathcal{Z}(g)$ mapping $t \in E$ to
`axisCurve hm1 hq_smooth hq_bounds t`. -/
def zeroLocusEquiv {m : ℕ} (hm2 : 2 ≤ m) {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16)) :
    let hm1 : 1 ≤ m := by omega
    let _ := hypersurfaceChartedSpace hm1 hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm1 hq_smooth hq_bounds
    let _ := t2Space_withMetric_hypersurface hm1 hq_smooth hq_bounds
    E ≃ zeroCurvatureLocus (𝓡 m)
      (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds)) :=
  let hm1 : 1 ≤ m := by omega
  let _ := hypersurfaceChartedSpace hm1 hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm1 hq_smooth hq_bounds
  let _ := t2Space_withMetric_hypersurface hm1 hq_smooth hq_bounds
  have hZ : zeroCurvatureLocus (𝓡 m)
      (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds)) =
      axisCurve hm1 hq_smooth hq_bounds '' E :=
    zeroCurvatureLocus_hypersurface_eq hm2 hq_smooth hq_bounds hq_zero hE_sub
  let Φ : E → zeroCurvatureLocus (𝓡 m)
      (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds)) :=
    fun t ↦ ⟨axisCurve hm1 hq_smooth hq_bounds t.1, by rw [hZ]; exact ⟨t.1, t.2, rfl⟩⟩
  Equiv.ofBijective Φ ⟨fun s t hst ↦ Subtype.ext <|
      injOn_axisCurve_Ioo hm1 hq_smooth hq_bounds
        (abs_lt.mp (abs_lt_one_of_mem_Icc (hE_sub s.2)))
        (abs_lt.mp (abs_lt_one_of_mem_Icc (hE_sub t.2))) (congrArg Subtype.val hst),
    fun z ↦ by
      have hz : z.1 ∈ axisCurve hm1 hq_smooth hq_bounds '' E := by
        rw [← hZ]; exact z.2
      obtain ⟨t, htE, htz⟩ := hz
      exact ⟨⟨t, htE⟩, Subtype.ext htz⟩⟩

/-- Pointwise evaluation of `zeroLocusEquiv`. -/
@[simp]
theorem coe_zeroLocusEquiv_apply {m : ℕ} (hm2 : 2 ≤ m) {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16)) (t : E) :
    let hm1 : 1 ≤ m := by omega
    let _ := hypersurfaceChartedSpace hm1 hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm1 hq_smooth hq_bounds
    let _ := t2Space_withMetric_hypersurface hm1 hq_smooth hq_bounds
    ((zeroLocusEquiv hm2 hq_smooth hq_bounds hq_zero hE_sub t :
      zeroCurvatureLocus (𝓡 m)
        (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds))) :
      TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds)) =
      axisCurve hm1 hq_smooth hq_bounds t.1 := by
  intro _ _ _ _
  rfl

/-- The bijection $\Phi : E \to \mathcal{Z}(g)$ is $(1, \sqrt{1 + \varepsilon^2})$-bi-Lipschitz
with respect to the intrinsic Riemannian distance on $(\Sigma, g)$. -/
theorem biLipschitzWith_zeroLocusEquiv {m : ℕ} (hm2 : 2 ≤ m) {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16)) :
    let hm1 : 1 ≤ m := by omega
    let _ := hypersurfaceChartedSpace hm1 hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm1 hq_smooth hq_bounds
    let _ := t2Space_withMetric_hypersurface hm1 hq_smooth hq_bounds
    let _ : MetricSpace (TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds)) :=
      hypersurfaceRiemannianMetricSpace hm1 hq_smooth hq_bounds
    BiLipschitzWith 1 zeroLocusLipConst
      (zeroLocusEquiv hm2 hq_smooth hq_bounds hq_zero hE_sub) := by
  intro hm1 _ _ _ _
  rw [biLipschitzWith_iff_dist]
  intro s t
  have hbi := (biLipschitzOnWith_iff_dist.mp
    ((biLipschitzOnWith_axisCurve_Icc hm1 hq_smooth hq_bounds).mono hE_sub)) s.1 s.2 t.1 t.2
  simpa only [Subtype.dist_eq, coe_zeroLocusEquiv_apply] using hbi

/-- In the intrinsic Riemannian metric on $(\Sigma, g)$, the Hausdorff dimension of
$\mathcal{Z}(g)$ equals $\dim_H E$. -/
theorem dimH_zeroCurvatureLocus_eq {m : ℕ} (hm2 : 2 ≤ m) {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16)) :
    let hm1 : 1 ≤ m := by omega
    let _ := hypersurfaceChartedSpace hm1 hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm1 hq_smooth hq_bounds
    let _ := t2Space_withMetric_hypersurface hm1 hq_smooth hq_bounds
    let _ : MetricSpace (TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds)) :=
      hypersurfaceRiemannianMetricSpace hm1 hq_smooth hq_bounds
    dimH (zeroCurvatureLocus (𝓡 m)
      (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds))) = dimH E := by
  intro hm1 _ _ _ _
  have hZ := zeroCurvatureLocus_hypersurface_eq hm2 hq_smooth hq_bounds hq_zero hE_sub
  rw [hZ]
  exact dimH_image_eq_of_biLipschitzOnWith
    ((biLipschitzOnWith_axisCurve_Icc hm1 hq_smooth hq_bounds).mono hE_sub)

/-- In the ambient Euclidean metric on $\mathbb{R}^{m+1}$, the Hausdorff dimension of the ambient
image of $\mathcal{Z}(g)$ equals $\dim_H E$. -/
theorem dimH_ambient_zeroCurvatureLocus_eq {m : ℕ} (hm2 : 2 ≤ m) {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16)) :
    let hm1 : 1 ≤ m := by omega
    let _ := hypersurfaceChartedSpace hm1 hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm1 hq_smooth hq_bounds
    let _ := t2Space_withMetric_hypersurface hm1 hq_smooth hq_bounds
    dimH ((fun z : TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds) ↦
        (z.ofWithMetric : EuclideanSpace ℝ (Fin (m + 1)))) ''
        zeroCurvatureLocus (𝓡 m)
          (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds))) =
      dimH E := by
  intro hm1 _ _ _
  let ψ : ℝ → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun t ↦ ((axisCurve hm1 hq_smooth hq_bounds t).ofWithMetric : EuclideanSpace ℝ (Fin (m + 1)))
  have hZ := zeroCurvatureLocus_hypersurface_eq hm2 hq_smooth hq_bounds hq_zero hE_sub
  have himg : (fun z : TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds) ↦
      (z.ofWithMetric : EuclideanSpace ℝ (Fin (m + 1)))) ''
      zeroCurvatureLocus (𝓡 m)
        (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds)) = ψ '' E := by
    rw [hZ, ← Set.image_comp]
    rfl
  rw [himg]
  refine dimH_image_eq_of_biLipschitzOnWith (K₁ := 1) (K₂ := zeroLocusLipConst) ?_
  rw [biLipschitzOnWith_iff_dist]
  intro s hs t ht
  rw [NNReal.coe_one, one_mul, coe_zeroLocusLipConst, Real.dist_eq]
  exact ⟨abs_sub_le_ambient_dist_axisCurve hm1 hq_smooth hq_bounds
      (abs_lt_one_of_mem_Icc (hE_sub hs)) (abs_lt_one_of_mem_Icc (hE_sub ht)),
    ambient_dist_axisCurve_le hm1 hq_smooth hq_bounds (hE_sub hs) (hE_sub ht)⟩

/-- The chartwise manifold Hausdorff dimension `Manifold.manifoldDimH` of $\mathcal{Z}(g)$ on
$(\Sigma, g)$ also equals $\dim_H E$. -/
theorem manifoldDimH_zeroCurvatureLocus_eq {m : ℕ} (hm2 : 2 ≤ m) {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16)) :
    let hm1 : 1 ≤ m := by omega
    let _ := hypersurfaceChartedSpace hm1 hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm1 hq_smooth hq_bounds
    let _ := t2Space_withMetric_hypersurface hm1 hq_smooth hq_bounds
    Manifold.manifoldDimH (𝓡 m)
      (zeroCurvatureLocus (𝓡 m)
        (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds))) = dimH E := by
  intro hm1 _ _ _
  let _ := compactSpace_withMetric_hypersurface hm1 hq_smooth hq_bounds
  let f : TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds) →
      EuclideanSpace ℝ (Fin (m + 1)) :=
    fun z ↦ (z.ofWithMetric : EuclideanSpace ℝ (Fin (m + 1)))
  have hf_cmd : ContMDiff (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 1 f :=
    ((isIsometricEmbedding_withMetric_hypersurface hm1 hq_smooth hq_bounds).contMDiff).of_le
      (by simp)
  apply le_antisymm
  · let U : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
    let cU : U → unitBallOpens m :=
      fun r ↦ ⟨r.1 • axisVec hm1, smul_axisVec_mem_ball hm1 (abs_lt.mpr r.2)⟩
    have hcU : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ cU := by
      rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (unitBallOpens m) cU]
      have hlin : ContDiff ℝ ∞ (fun s : ℝ ↦ s • axisVec hm1) := contDiff_id.smul contDiff_const
      exact hlin.contMDiff.comp contMDiff_subtype_val
    let φ : U → TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds) :=
      fun r ↦ lowerGraphToHypersurface hm1 hq_smooth hq_bounds
        (TauCeti.WithMetric.toWithMetric
          (graphMetric (unitBallOpens m) (globalF hm1 q) (contDiffOn_globalF hm1 hq_smooth))
          (cU r))
    have hφ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 m) 1 φ :=
      ((isLocalRiemannianIsometry_lowerGraphToHypersurface hm1 hq_smooth hq_bounds).contMDiff.comp
        (TauCeti.WithMetric.contMDiff_toWithMetric.comp hcU)).of_le (by simp)
    let EU : Set U := (Subtype.val : U → ℝ) ⁻¹' E
    have hZ := zeroCurvatureLocus_hypersurface_eq hm2 hq_smooth hq_bounds hq_zero hE_sub
    have himg : zeroCurvatureLocus (𝓡 m)
        (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds)) = φ '' EU := by
      rw [hZ]
      ext z
      constructor
      · rintro ⟨t, htE, rfl⟩
        have htU : t ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp (abs_lt_one_of_mem_Icc (hE_sub htE))
        exact ⟨⟨t, htU⟩, htE,
          (axisCurve_of_abs_lt_one hm1 hq_smooth hq_bounds (abs_lt.mpr htU)).symm⟩
      · rintro ⟨⟨t, htU⟩, htE, rfl⟩
        exact ⟨t, htE, axisCurve_of_abs_lt_one hm1 hq_smooth hq_bounds (abs_lt.mpr htU)⟩
    have hdimEU : Manifold.manifoldDimH 𝓘(ℝ, ℝ) EU ≤ dimH E := by
      rw [Manifold.manifoldDimH_def]
      refine iSup_le fun x ↦ ?_
      have hchart : extChartAt 𝓘(ℝ, ℝ) x '' (EU ∩ (extChartAt 𝓘(ℝ, ℝ) x).source) ⊆ E := by
        rintro _ ⟨y, ⟨hyE, _⟩, rfl⟩
        exact hyE
      exact dimH_mono hchart
    rw [himg]
    exact (Manifold.manifoldDimH_image_le_of_contMDiff hφ EU).trans hdimEU
  · calc
      dimH E = dimH (f '' zeroCurvatureLocus (𝓡 m)
          (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds))) :=
        (dimH_ambient_zeroCurvatureLocus_eq hm2 hq_smooth hq_bounds hq_zero hE_sub).symm
      _ = Manifold.manifoldDimH 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
          (f '' zeroCurvatureLocus (𝓡 m)
            (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds))) :=
        (Manifold.manifoldDimH_modelSpace _).symm
      _ ≤ Manifold.manifoldDimH (𝓡 m)
          (zeroCurvatureLocus (𝓡 m)
            (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds))) :=
        Manifold.manifoldDimH_image_le_of_contMDiff hf_cmd _

/-- When $E$ is compact, $\mathcal{Z}(g)$ is compact in $(\Sigma, g)$. -/
theorem isCompact_zeroCurvatureLocus {m : ℕ} (hm2 : 2 ≤ m) {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16))
    (hE_compact : IsCompact E) :
    let hm1 : 1 ≤ m := by omega
    let _ := hypersurfaceChartedSpace hm1 hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm1 hq_smooth hq_bounds
    let _ := t2Space_withMetric_hypersurface hm1 hq_smooth hq_bounds
    IsCompact (zeroCurvatureLocus (𝓡 m)
      (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds))) := by
  intro hm1 _ _ _
  have hZ := zeroCurvatureLocus_hypersurface_eq hm2 hq_smooth hq_bounds hq_zero hE_sub
  rw [hZ]
  exact hE_compact.image_of_continuousOn fun _ ht ↦
    (contMDiffAt_axisCurve hm1 hq_smooth hq_bounds
      (abs_lt_one_of_mem_Icc (hE_sub ht))).continuousAt.continuousWithinAt

/-- When $E$ is compact, $\mathcal{Z}(g)$ is closed in $(\Sigma, g)$. -/
theorem isClosed_zeroCurvatureLocus {m : ℕ} (hm2 : 2 ≤ m) {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16))
    (hE_compact : IsCompact E) :
    let hm1 : 1 ≤ m := by omega
    let _ := hypersurfaceChartedSpace hm1 hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm1 hq_smooth hq_bounds
    let _ := t2Space_withMetric_hypersurface hm1 hq_smooth hq_bounds
    IsClosed (zeroCurvatureLocus (𝓡 m)
      (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds))) := by
  intro _ _ _ _
  exact (isCompact_zeroCurvatureLocus hm2 hq_smooth hq_bounds hq_zero hE_sub hE_compact).isClosed

/-- When $E$ is compact, the complement $\Sigma \setminus \mathcal{Z}(g)$ is open. -/
theorem isOpen_compl_zeroCurvatureLocus {m : ℕ} (hm2 : 2 ≤ m) {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16))
    (hE_compact : IsCompact E) :
    let hm1 : 1 ≤ m := by omega
    let _ := hypersurfaceChartedSpace hm1 hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm1 hq_smooth hq_bounds
    let _ := t2Space_withMetric_hypersurface hm1 hq_smooth hq_bounds
    IsOpen (zeroCurvatureLocus (𝓡 m)
      (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds)))ᶜ := by
  intro _ _ _ _
  exact
    (isClosed_zeroCurvatureLocus hm2 hq_smooth hq_bounds hq_zero hE_sub hE_compact).isOpen_compl

/-- Whenever $\dim_H E < m$, the zero-curvature point locus $\mathcal{Z}(g)$ has empty interior in
$(\Sigma, g)$. -/
theorem interior_zeroCurvatureLocus_eq_empty {m : ℕ} (hm2 : 2 ≤ m) {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16))
    (hdim_lt : dimH E < (m : ℝ≥0∞)) :
    let hm1 : 1 ≤ m := by omega
    let _ := hypersurfaceChartedSpace hm1 hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm1 hq_smooth hq_bounds
    let _ := t2Space_withMetric_hypersurface hm1 hq_smooth hq_bounds
    interior (zeroCurvatureLocus (𝓡 m)
      (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds))) = ∅ := by
  intro hm1 _ _ _
  by_contra hne
  obtain ⟨z₀, hz₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
  let Z := zeroCurvatureLocus (𝓡 m)
      (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds))
  let Uopen : Set (EuclideanSpace ℝ (Fin m)) :=
    (extChartAt (𝓡 m) z₀).target ∩ (extChartAt (𝓡 m) z₀).symm ⁻¹' interior Z
  have hU_open : IsOpen Uopen :=
    (continuousOn_extChartAt_symm z₀).isOpen_inter_preimage (isOpen_extChartAt_target z₀)
      isOpen_interior
  have hz₀_mem : extChartAt (𝓡 m) z₀ z₀ ∈ Uopen := by
    refine ⟨mem_extChartAt_target z₀, ?_⟩
    change (extChartAt (𝓡 m) z₀).symm (extChartAt (𝓡 m) z₀ z₀) ∈ interior Z
    rwa [(extChartAt (𝓡 m) z₀).left_inv (mem_extChartAt_source z₀)]
  have hU_sub : Uopen ⊆ extChartAt (𝓡 m) z₀ '' (Z ∩ (extChartAt (𝓡 m) z₀).source) := by
    rintro y ⟨hy_tgt, hy_int⟩
    refine ⟨(extChartAt (𝓡 m) z₀).symm y,
      ⟨interior_subset hy_int, (extChartAt (𝓡 m) z₀).map_target hy_tgt⟩,
      (extChartAt (𝓡 m) z₀).right_inv hy_tgt⟩
  have hint_ne : (interior (extChartAt (𝓡 m) z₀ '' (Z ∩ (extChartAt (𝓡 m) z₀).source))).Nonempty :=
    ⟨extChartAt (𝓡 m) z₀ z₀, hU_open.subset_interior_iff.mpr hU_sub hz₀_mem⟩
  have hdim_chart : dimH (extChartAt (𝓡 m) z₀ '' (Z ∩ (extChartAt (𝓡 m) z₀).source)) =
      (m : ℝ≥0∞) := by
    rw [Real.dimH_of_nonempty_interior hint_ne, finrank_euclideanSpace_fin]
  have hle : (m : ℝ≥0∞) ≤ Manifold.manifoldDimH (𝓡 m) Z := by
    rw [Manifold.manifoldDimH_def, ← hdim_chart]
    exact le_iSup
      (fun x ↦ dimH (extChartAt (𝓡 m) x '' (Z ∩ (extChartAt (𝓡 m) x).source))) z₀
  have hdimZ : Manifold.manifoldDimH (𝓡 m) Z = dimH E :=
    manifoldDimH_zeroCurvatureLocus_eq hm2 hq_smooth hq_bounds hq_zero hE_sub
  rw [hdimZ] at hle
  exact not_lt_of_ge hle hdim_lt

/-- When $E$ is compact and $\dim_H E < m$, $\mathcal{Z}(g)$ is closed and nowhere dense in
$(\Sigma, g)$. -/
theorem isNowhereDense_zeroCurvatureLocus {m : ℕ} (hm2 : 2 ≤ m) {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16))
    (hE_compact : IsCompact E) (hdim_lt : dimH E < (m : ℝ≥0∞)) :
    let hm1 : 1 ≤ m := by omega
    let _ := hypersurfaceChartedSpace hm1 hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm1 hq_smooth hq_bounds
    let _ := t2Space_withMetric_hypersurface hm1 hq_smooth hq_bounds
    IsNowhereDense (zeroCurvatureLocus (𝓡 m)
      (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds))) := by
  intro _ _ _ _
  have hcl : IsClosed (zeroCurvatureLocus (𝓡 m)
      (M := TauCeti.WithMetric (hypersurfaceMetric (by omega) hq_smooth hq_bounds))) :=
    isClosed_zeroCurvatureLocus hm2 hq_smooth hq_bounds hq_zero hE_sub hE_compact
  rw [IsNowhereDense, hcl.closure_eq]
  exact interior_zeroCurvatureLocus_eq_empty hm2 hq_smooth hq_bounds hq_zero hE_sub hdim_lt

/-- When $\dim_H E < m$, the complement $\Sigma \setminus \mathcal{Z}(g)$ is dense in
$(\Sigma, g)$. -/
theorem dense_compl_zeroCurvatureLocus {m : ℕ} (hm2 : 2 ≤ m) {q : ℝ → ℝ} {E : Set ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (hq_zero : q ⁻¹' {0} = E) (hE_sub : E ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16))
    (hdim_lt : dimH E < (m : ℝ≥0∞)) :
    let hm1 : 1 ≤ m := by omega
    let _ := hypersurfaceChartedSpace hm1 hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm1 hq_smooth hq_bounds
    let _ := t2Space_withMetric_hypersurface hm1 hq_smooth hq_bounds
    Dense (zeroCurvatureLocus (𝓡 m)
      (M := TauCeti.WithMetric (hypersurfaceMetric hm1 hq_smooth hq_bounds)))ᶜ := by
  intro _ _ _ _
  exact interior_eq_empty_iff_dense_compl.mp
    (interior_zeroCurvatureLocus_eq_empty hm2 hq_smooth hq_bounds hq_zero hE_sub hdim_lt)

/-! ### Part 3: Main Theorem, Prescribed Hausdorff Dimension, and Dimension-3 Witness -/

/-- Equivalence between `selfSimilarCantorSet ρ` and the zero-curvature point locus
$\mathcal{Z}(g)$ for `scaledCantorQ ρ hρ₀ hρ₁`. -/
def cantorZeroLocusEquiv {m : ℕ} (hm2 : 2 ≤ m) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    let hm1 : 1 ≤ m := by omega
    let _ := hypersurfaceChartedSpace hm1 (contDiff_scaledCantorQ hρ₀ hρ₁)
      (scaledCantorQ_bounds hρ₀ hρ₁)
    let _ := hypersurfaceIsManifold hm1 (contDiff_scaledCantorQ hρ₀ hρ₁)
      (scaledCantorQ_bounds hρ₀ hρ₁)
    let _ := t2Space_withMetric_hypersurface hm1 (contDiff_scaledCantorQ hρ₀ hρ₁)
      (scaledCantorQ_bounds hρ₀ hρ₁)
    selfSimilarCantorSet ρ ≃
      zeroCurvatureLocus (𝓡 m)
        (M := TauCeti.WithMetric (hypersurfaceMetric hm1
          (contDiff_scaledCantorQ hρ₀ hρ₁) (scaledCantorQ_bounds hρ₀ hρ₁))) :=
  let hm1 : 1 ≤ m := by omega
  let _ := hypersurfaceChartedSpace hm1 (contDiff_scaledCantorQ hρ₀ hρ₁)
    (scaledCantorQ_bounds hρ₀ hρ₁)
  let _ := hypersurfaceIsManifold hm1 (contDiff_scaledCantorQ hρ₀ hρ₁)
    (scaledCantorQ_bounds hρ₀ hρ₁)
  let _ := t2Space_withMetric_hypersurface hm1 (contDiff_scaledCantorQ hρ₀ hρ₁)
    (scaledCantorQ_bounds hρ₀ hρ₁)
  (cantorToScaledEquiv ρ).trans
    (zeroLocusEquiv hm2 (contDiff_scaledCantorQ hρ₀ hρ₁) (scaledCantorQ_bounds hρ₀ hρ₁)
      (scaledCantorQ_zeroSet hρ₀ hρ₁) (scaledCantorSet_subset_Icc hρ₀ hρ₁))

/-- `cantorZeroLocusEquiv` is $(8, \frac{1}{8}\sqrt{1 + \varepsilon^2})$-bi-Lipschitz with respect
to the intrinsic Riemannian distance on $(\Sigma, g)$. -/
theorem biLipschitzWith_cantorZeroLocusEquiv {m : ℕ} (hm2 : 2 ≤ m) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    let hm1 : 1 ≤ m := by omega
    let _ := hypersurfaceChartedSpace hm1 (contDiff_scaledCantorQ hρ₀ hρ₁)
      (scaledCantorQ_bounds hρ₀ hρ₁)
    let _ := hypersurfaceIsManifold hm1 (contDiff_scaledCantorQ hρ₀ hρ₁)
      (scaledCantorQ_bounds hρ₀ hρ₁)
    let _ := t2Space_withMetric_hypersurface hm1 (contDiff_scaledCantorQ hρ₀ hρ₁)
      (scaledCantorQ_bounds hρ₀ hρ₁)
    let _ : MetricSpace (TauCeti.WithMetric (hypersurfaceMetric hm1
        (contDiff_scaledCantorQ hρ₀ hρ₁) (scaledCantorQ_bounds hρ₀ hρ₁))) :=
      hypersurfaceRiemannianMetricSpace hm1
        (contDiff_scaledCantorQ hρ₀ hρ₁) (scaledCantorQ_bounds hρ₀ hρ₁)
    BiLipschitzWith 8 (zeroLocusLipConst * (1 / 8))
      (cantorZeroLocusEquiv hm2 hρ₀ hρ₁) := by
  intro hm1 _ _ _ _
  have h1 := biLipschitzWith_cantorToScaledEquiv ρ
  have h2 := biLipschitzWith_zeroLocusEquiv hm2
    (contDiff_scaledCantorQ hρ₀ hρ₁) (scaledCantorQ_bounds hρ₀ hρ₁)
    (scaledCantorQ_zeroSet hρ₀ hρ₁) (scaledCantorSet_subset_Icc hρ₀ hρ₁)
  simpa only [cantorZeroLocusEquiv, Equiv.coe_trans, mul_one] using h2.comp h1

/-- Concrete smooth closed hypersurface $\Sigma \subset \mathbb{R}^{m+1}$ associated with the
quarter-ratio Cantor function `paperQ`. -/
abbrev paperHypersurface {m : ℕ} (hm : 1 ≤ m) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  hypersurface hm paperQ

/-- Definitional unfolding of `paperHypersurface`. -/
theorem paperHypersurface_def {m : ℕ} (hm : 1 ≤ m) :
    paperHypersurface hm = hypersurface hm paperQ := by rfl

/-- Concrete compact convex body $\Omega \subset \mathbb{R}^{m+1}$ bounded by `paperHypersurface`.
-/
abbrev paperConvexBody {m : ℕ} (hm : 1 ≤ m) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  convexBody hm paperQ

/-- Definitional unfolding of `paperConvexBody`. -/
theorem paperConvexBody_def {m : ℕ} (hm : 1 ≤ m) :
    paperConvexBody hm = convexBody hm paperQ := by rfl

/-- Bi-Lipschitz equivalence between `cantorQuarter` and the zero-curvature point locus
$\mathcal{Z}(g)$ of `paperHypersurface`. -/
def paperCantorZeroLocusEquiv {m : ℕ} (hm2 : 2 ≤ m) :
    let hm1 : 1 ≤ m := by omega
    let _ := hypersurfaceChartedSpace hm1 contDiff_paperQ paperQ_bounds
    let _ := hypersurfaceIsManifold hm1 contDiff_paperQ paperQ_bounds
    let _ := t2Space_withMetric_hypersurface hm1 contDiff_paperQ paperQ_bounds
    cantorQuarter ≃
      zeroCurvatureLocus (𝓡 m)
        (M := TauCeti.WithMetric (hypersurfaceMetric hm1 contDiff_paperQ paperQ_bounds)) :=
  let hm1 : 1 ≤ m := by omega
  let _ := hypersurfaceChartedSpace hm1 contDiff_paperQ paperQ_bounds
  let _ := hypersurfaceIsManifold hm1 contDiff_paperQ paperQ_bounds
  let _ := t2Space_withMetric_hypersurface hm1 contDiff_paperQ paperQ_bounds
  let hc1 : cantorQuarter ≃ selfSimilarCantorSet (1 / 4) :=
    { toFun := fun x ↦ ⟨x.1, cantorQuarter_def ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, cantorQuarter_def.symm ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let hc2 : scaledCantorSet (1 / 4) ≃ cantorE :=
    { toFun := fun x ↦ ⟨x.1, cantorE_def.symm ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, cantorE_def ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  (hc1.trans (cantorToScaledEquiv (1 / 4))).trans
    (hc2.trans
      (zeroLocusEquiv hm2 contDiff_paperQ paperQ_bounds paperQ_zeroSet cantorE_subset_Icc))

/-- `paperCantorZeroLocusEquiv` is $(8, \frac{1}{8}\sqrt{1 + \varepsilon^2})$-bi-Lipschitz with
respect to the intrinsic Riemannian distance on `paperHypersurface`. -/
theorem biLipschitzWith_paperCantorZeroLocusEquiv {m : ℕ} (hm2 : 2 ≤ m) :
    let hm1 : 1 ≤ m := by omega
    let _ := hypersurfaceChartedSpace hm1 contDiff_paperQ paperQ_bounds
    let _ := hypersurfaceIsManifold hm1 contDiff_paperQ paperQ_bounds
    let _ := t2Space_withMetric_hypersurface hm1 contDiff_paperQ paperQ_bounds
    let _ : MetricSpace
        (TauCeti.WithMetric (hypersurfaceMetric hm1 contDiff_paperQ paperQ_bounds)) :=
      hypersurfaceRiemannianMetricSpace hm1 contDiff_paperQ paperQ_bounds
    BiLipschitzWith 8 (zeroLocusLipConst * (1 / 8)) (paperCantorZeroLocusEquiv hm2) := by
  intro hm1 _ _ _ _
  let e1 : cantorQuarter ≃ selfSimilarCantorSet (1 / 4) :=
    { toFun := fun x ↦ ⟨x.1, cantorQuarter_def ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, cantorQuarter_def.symm ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e2 : scaledCantorSet (1 / 4) ≃ cantorE :=
    { toFun := fun x ↦ ⟨x.1, cantorE_def.symm ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, cantorE_def ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hc1 : BiLipschitzWith 1 1 e1 := by
    rw [biLipschitzWith_iff_dist]; intro x y; simp [e1, Subtype.dist_eq]
  have hc2 : BiLipschitzWith 1 1 e2 := by
    rw [biLipschitzWith_iff_dist]; intro x y; simp [e2, Subtype.dist_eq]
  have hscale := biLipschitzWith_cantorToScaledEquiv (1 / 4)
  have hzero := biLipschitzWith_zeroLocusEquiv hm2 contDiff_paperQ paperQ_bounds
    paperQ_zeroSet cantorE_subset_Icc
  have hcomp := (hzero.comp hc2).comp (hscale.comp hc1)
  simpa only [paperCantorZeroLocusEquiv, e1, e2, Equiv.coe_trans, one_mul, mul_one] using hcomp

/-- For every integer $m \ge 3$, `paperHypersurface` is a smooth closed embedded hypersurface in
$\mathbb{R}^{m+1}$ (the boundary of the compact convex body `paperConvexBody`), smoothly
diffeomorphic to $\mathbb{S}^m$, whose induced smooth Riemannian metric $g$ satisfies:
(1) $\mathrm{sec}_g \ge 0$ everywhere;
(2) every tangent $2$-plane has strictly positive sectional curvature at every point of the open
dense complement $\Sigma \setminus \mathcal{Z}(g)$;
(3) $\dim_H \mathcal{Z}(g) = 1/2$ (in the intrinsic Riemannian metric, the ambient Euclidean
metric, and chartwise manifold Hausdorff dimension); and
(4) $\mathcal{Z}(g)$ is bi-Lipschitz equivalent to the self-similar Cantor set `cantorQuarter` of
Hausdorff dimension $1/2$. -/
theorem theorem_main {m : ℕ} (hm : 3 ≤ m) :
    let hm1 : 1 ≤ m := by omega
    let _ := hypersurfaceChartedSpace hm1 contDiff_paperQ paperQ_bounds
    let _ := hypersurfaceIsManifold hm1 contDiff_paperQ paperQ_bounds
    let g := hypersurfaceMetric hm1 contDiff_paperQ paperQ_bounds
    let _ := t2Space_withMetric_hypersurface hm1 contDiff_paperQ paperQ_bounds
    let _ : MetricSpace (TauCeti.WithMetric g) :=
      hypersurfaceRiemannianMetricSpace hm1 contDiff_paperQ paperQ_bounds
    let Z := zeroCurvatureLocus (𝓡 m) (M := TauCeti.WithMetric g)
    Convex ℝ (paperConvexBody hm1) ∧ IsCompact (paperConvexBody hm1) ∧
      frontier (paperConvexBody hm1) = paperHypersurface hm1 ∧
      IsCompact (paperHypersurface hm1) ∧ IsClosed (paperHypersurface hm1) ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ m
        (paperHypersurface hm1) ∧
      Nonempty (paperHypersurface hm1 ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ∧
      (∀ (z : TauCeti.WithMetric g) (u v : TangentSpace (𝓡 m) z),
        LinearIndependent ℝ ![u, v] →
        0 ≤ (leviCivitaConnection (𝓡 m) (TauCeti.WithMetric g)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection (𝓡 m)) z u v) ∧
      IsOpen Zᶜ ∧ Dense Zᶜ ∧ IsClosed Z ∧ IsNowhereDense Z ∧
      (∀ z ∈ Zᶜ, ∀ (u v : TangentSpace (𝓡 m) z),
        LinearIndependent ℝ ![u, v] →
        0 < (leviCivitaConnection (𝓡 m) (TauCeti.WithMetric g)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection (𝓡 m)) z u v) ∧
      dimH Z = 1 / 2 ∧
      dimH ((fun z : TauCeti.WithMetric g ↦
        (z.ofWithMetric : EuclideanSpace ℝ (Fin (m + 1)))) '' Z) = 1 / 2 ∧
      Manifold.manifoldDimH (𝓡 m) Z = 1 / 2 ∧
      dimH cantorQuarter = 1 / 2 ∧
      ∃ (K₁ K₂ : ℝ≥0) (e : Z ≃ cantorQuarter),
        0 < K₁ ∧ 0 < K₂ ∧ BiLipschitzWith K₁ K₂ e := by
  intro hm1 _ _ g _ _ Z
  have hm2 : 2 ≤ m := by omega
  have hdim_lt : dimH cantorE < (m : ℝ≥0∞) := by
    rw [dimH_cantorE_eq_half]
    calc
      (1 / 2 : ℝ≥0∞) < 1 := by norm_num
      _ ≤ (m : ℝ≥0∞) := by exact_mod_cast hm1
  refine ⟨convex_convexBody hm1 contDiff_paperQ paperQ_bounds,
    isCompact_convexBody hm1 contDiff_paperQ,
    frontier_convexBody_eq_hypersurface hm1 contDiff_paperQ paperQ_bounds,
    isCompact_hypersurface hm1 contDiff_paperQ paperQ_bounds,
    isClosed_hypersurface hm1 contDiff_paperQ paperQ_bounds,
    isEmbeddedSubmanifold_hypersurface hm1 contDiff_paperQ paperQ_bounds,
    ⟨hypersurfaceDiffeomorphSphere hm1 contDiff_paperQ paperQ_bounds⟩,
    sectionalCurvature_hypersurface_nonneg hm1 contDiff_paperQ paperQ_bounds,
    isOpen_compl_zeroCurvatureLocus hm2 contDiff_paperQ paperQ_bounds
      paperQ_zeroSet cantorE_subset_Icc isCompact_cantorE,
    dense_compl_zeroCurvatureLocus hm2 contDiff_paperQ paperQ_bounds
      paperQ_zeroSet cantorE_subset_Icc hdim_lt,
    isClosed_zeroCurvatureLocus hm2 contDiff_paperQ paperQ_bounds
      paperQ_zeroSet cantorE_subset_Icc isCompact_cantorE,
    isNowhereDense_zeroCurvatureLocus hm2 contDiff_paperQ paperQ_bounds
      paperQ_zeroSet cantorE_subset_Icc isCompact_cantorE hdim_lt,
    fun z hz u v huv ↦
      sectionalCurvature_hypersurface_pos_of_notMem_zeroCurvatureLocus hm1
        contDiff_paperQ paperQ_bounds z hz u v huv,
    by rw [dimH_zeroCurvatureLocus_eq hm2 contDiff_paperQ paperQ_bounds
        paperQ_zeroSet cantorE_subset_Icc, dimH_cantorE_eq_half],
    by rw [dimH_ambient_zeroCurvatureLocus_eq hm2 contDiff_paperQ paperQ_bounds
        paperQ_zeroSet cantorE_subset_Icc, dimH_cantorE_eq_half],
    by rw [manifoldDimH_zeroCurvatureLocus_eq hm2 contDiff_paperQ paperQ_bounds
        paperQ_zeroSet cantorE_subset_Icc, dimH_cantorE_eq_half],
    dimH_cantorQuarter_eq_half,
    zeroLocusLipConst * (1 / 8), 8, (paperCantorZeroLocusEquiv hm2).symm,
    mul_pos zeroLocusLipConst_pos (by norm_num), by norm_num,
    Equiv.biLipschitzWith_symm (biLipschitzWith_paperCantorZeroLocusEquiv hm2)⟩

/-- For every integer $m \ge 3$ and any prescribed Hausdorff dimension $\alpha \in (0, 1)$,
choosing the contraction ratio $\lambda = 2^{-1/\alpha} \in (0, 1/2)$ yields a smooth closed
embedded hypersurface $\Sigma \subset \mathbb{R}^{m+1}$ diffeomorphic to $\mathbb{S}^m$ whose
induced Riemannian metric $g$ has $\mathrm{sec}_g \ge 0$ everywhere, $\mathrm{sec}_g > 0$ on the
open dense set $\Sigma \setminus \mathcal{Z}(g)$, and zero-curvature point locus $\mathcal{Z}(g)$
bi-Lipschitz equivalent to `selfSimilarCantorSet (cantorRatioOfDim α)` of Hausdorff dimension
$\alpha$. -/
theorem remark_prescribed_dimension {m : ℕ} (hm : 3 ≤ m) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let hm1 : 1 ≤ m := by omega
    let ρ := cantorRatioOfDim α
    let hρ₀ := cantorRatioOfDim_pos α
    let hρ₁ : ρ < 1 := by linarith [cantorRatioOfDim_lt_half hα₀ hα₁]
    let q := scaledCantorQ ρ hρ₀.le hρ₁
    let hq_smooth := contDiff_scaledCantorQ hρ₀.le hρ₁
    let hq_bounds := scaledCantorQ_bounds hρ₀.le hρ₁
    let _ := hypersurfaceChartedSpace hm1 hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm1 hq_smooth hq_bounds
    let g := hypersurfaceMetric hm1 hq_smooth hq_bounds
    let _ := t2Space_withMetric_hypersurface hm1 hq_smooth hq_bounds
    let _ : MetricSpace (TauCeti.WithMetric g) :=
      hypersurfaceRiemannianMetricSpace hm1 hq_smooth hq_bounds
    let Z := zeroCurvatureLocus (𝓡 m) (M := TauCeti.WithMetric g)
    Convex ℝ (convexBody hm1 q) ∧ IsCompact (convexBody hm1 q) ∧
      frontier (convexBody hm1 q) = hypersurface hm1 q ∧
      IsCompact (hypersurface hm1 q) ∧ IsClosed (hypersurface hm1 q) ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ m
        (hypersurface hm1 q) ∧
      Nonempty (hypersurface hm1 q ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ∧
      (∀ (z : TauCeti.WithMetric g) (u v : TangentSpace (𝓡 m) z),
        LinearIndependent ℝ ![u, v] →
        0 ≤ (leviCivitaConnection (𝓡 m) (TauCeti.WithMetric g)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection (𝓡 m)) z u v) ∧
      IsOpen Zᶜ ∧ Dense Zᶜ ∧ IsClosed Z ∧ IsNowhereDense Z ∧
      (∀ z ∈ Zᶜ, ∀ (u v : TangentSpace (𝓡 m) z),
        LinearIndependent ℝ ![u, v] →
        0 < (leviCivitaConnection (𝓡 m) (TauCeti.WithMetric g)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection (𝓡 m)) z u v) ∧
      dimH Z = ENNReal.ofReal α ∧
      dimH ((fun z : TauCeti.WithMetric g ↦
        (z.ofWithMetric : EuclideanSpace ℝ (Fin (m + 1)))) '' Z) = ENNReal.ofReal α ∧
      Manifold.manifoldDimH (𝓡 m) Z = ENNReal.ofReal α ∧
      dimH (selfSimilarCantorSet ρ) = ENNReal.ofReal α ∧
      ∃ (K₁ K₂ : ℝ≥0) (e : Z ≃ selfSimilarCantorSet ρ),
        0 < K₁ ∧ 0 < K₂ ∧ BiLipschitzWith K₁ K₂ e := by
  intro hm1 ρ hρ₀ hρ₁ q hq_smooth hq_bounds _ _ g _ _ Z
  have hm2 : 2 ≤ m := by omega
  have hq_zero : q ⁻¹' {0} = scaledCantorSet ρ := scaledCantorQ_zeroSet hρ₀.le hρ₁
  have hE_sub : scaledCantorSet ρ ⊆ Set.Icc (-1 / 16 : ℝ) (1 / 16) :=
    scaledCantorSet_subset_Icc hρ₀.le hρ₁
  have hE_comp : IsCompact (scaledCantorSet ρ) := isCompact_scaledCantorSet hρ₀.le hρ₁
  have hdimE : dimH (scaledCantorSet ρ) = ENNReal.ofReal α :=
    dimH_scaledCantorSet_cantorRatioOfDim hα₀ hα₁
  have hdim_lt : dimH (scaledCantorSet ρ) < (m : ℝ≥0∞) := by
    rw [hdimE]
    calc
      ENNReal.ofReal α < ENNReal.ofReal 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hα₁
      _ = 1 := ENNReal.ofReal_one
      _ ≤ (m : ℝ≥0∞) := by exact_mod_cast hm1
  refine ⟨convex_convexBody hm1 hq_smooth hq_bounds,
    isCompact_convexBody hm1 hq_smooth,
    frontier_convexBody_eq_hypersurface hm1 hq_smooth hq_bounds,
    isCompact_hypersurface hm1 hq_smooth hq_bounds,
    isClosed_hypersurface hm1 hq_smooth hq_bounds,
    isEmbeddedSubmanifold_hypersurface hm1 hq_smooth hq_bounds,
    ⟨hypersurfaceDiffeomorphSphere hm1 hq_smooth hq_bounds⟩,
    sectionalCurvature_hypersurface_nonneg hm1 hq_smooth hq_bounds,
    isOpen_compl_zeroCurvatureLocus hm2 hq_smooth hq_bounds hq_zero hE_sub hE_comp,
    dense_compl_zeroCurvatureLocus hm2 hq_smooth hq_bounds hq_zero hE_sub hdim_lt,
    isClosed_zeroCurvatureLocus hm2 hq_smooth hq_bounds hq_zero hE_sub hE_comp,
    isNowhereDense_zeroCurvatureLocus hm2 hq_smooth hq_bounds hq_zero hE_sub hE_comp hdim_lt,
    fun z hz u v huv ↦
      sectionalCurvature_hypersurface_pos_of_notMem_zeroCurvatureLocus hm1 hq_smooth hq_bounds
        z hz u v huv,
    by rw [dimH_zeroCurvatureLocus_eq hm2 hq_smooth hq_bounds hq_zero hE_sub, hdimE],
    by rw [dimH_ambient_zeroCurvatureLocus_eq hm2 hq_smooth hq_bounds hq_zero hE_sub, hdimE],
    by rw [manifoldDimH_zeroCurvatureLocus_eq hm2 hq_smooth hq_bounds hq_zero hE_sub, hdimE],
    dimH_selfSimilarCantorSet_cantorRatioOfDim hα₀ hα₁,
    zeroLocusLipConst * (1 / 8), 8, (cantorZeroLocusEquiv hm2 hρ₀.le hρ₁).symm,
    mul_pos zeroLocusLipConst_pos (by norm_num), by norm_num,
    Equiv.biLipschitzWith_symm (biLipschitzWith_cantorZeroLocusEquiv hm2 hρ₀.le hρ₁)⟩

/-- Concrete dimension-$3$ witness (`m = 3`) confirming that both the zero-curvature point locus
$\mathcal{Z}(g)$ and its strictly positively curved complement $\Sigma \setminus \mathcal{Z}(g)$
are inhabited on `paperHypersurface`: `axisCurve _ _ _ (-1 / 16)` belongs to $\mathcal{Z}(g)$, the
north pole `(0, 0, 0, 1)` belongs to $\mathcal{Z}(g)^c$ with constant sectional curvature $1 > 0$,
and $\dim_H \mathcal{Z}(g) = 1/2$. -/
theorem nonvacuity_dim_three :
    let hm1 : 1 ≤ 3 := by decide
    let _ := hypersurfaceChartedSpace hm1 contDiff_paperQ paperQ_bounds
    let _ := hypersurfaceIsManifold hm1 contDiff_paperQ paperQ_bounds
    let g := hypersurfaceMetric hm1 contDiff_paperQ paperQ_bounds
    let _ := t2Space_withMetric_hypersurface hm1 contDiff_paperQ paperQ_bounds
    let _ : MetricSpace (TauCeti.WithMetric g) :=
      hypersurfaceRiemannianMetricSpace hm1 contDiff_paperQ paperQ_bounds
    let Z := zeroCurvatureLocus (𝓡 3) (M := TauCeti.WithMetric g)
    axisCurve hm1 contDiff_paperQ paperQ_bounds (-1 / 16) ∈ Z ∧
      (∃ zPos ∈ Zᶜ,
        (zPos.ofWithMetric : EuclideanSpace ℝ (Fin 4)) = graphEmbed 3 0 1 ∧
        ∀ (u v : TangentSpace (𝓡 3) zPos), LinearIndependent ℝ ![u, v] →
          (leviCivitaConnection (𝓡 3) (TauCeti.WithMetric g)).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection (𝓡 3)) zPos u v = 1) ∧
      dimH Z = 1 / 2 := by
  intro hm1 _ _ g _ _ Z
  have hm2 : 2 ≤ 3 := by decide
  have hm3 : 3 ≤ 3 := le_rfl
  have hZ : Z = axisCurve hm1 contDiff_paperQ paperQ_bounds '' cantorE :=
    zeroCurvatureLocus_hypersurface_eq hm2 contDiff_paperQ paperQ_bounds
      paperQ_zeroSet cantorE_subset_Icc
  have hmemE : (-1 / 16 : ℝ) ∈ cantorE := by
    rw [cantorE_def, mem_scaledCantorSet_iff]
    convert zero_mem_selfSimilarCantorSet (1 / 4) using 1
    norm_num
  have hz₀ : axisCurve hm1 contDiff_paperQ paperQ_bounds (-1 / 16) ∈ Z := by
    rw [hZ]
    exact ⟨-1 / 16, hmemE, rfl⟩
  let npVec : EuclideanSpace ℝ (Fin 4) := graphEmbed 3 0 1
  have hnp_norm : ‖npVec‖ = 1 := by
    have hsq : ‖npVec‖ ^ 2 = 1 := by
      rw [norm_sq_graphEmbed, norm_zero]
      norm_num
    nlinarith [norm_nonneg npVec]
  let np : upperCollarSphereOpens 3 :=
    ⟨⟨npVec, mem_sphere_zero_iff_norm.mpr hnp_norm⟩, by
      rw [mem_upperCollarSphereOpens_iff]
      simp [npVec, splitLastEquiv_graphEmbed]
      norm_num⟩
  let zPos : TauCeti.WithMetric g := upperCollarToHypersurface hm1 contDiff_paperQ paperQ_bounds np
  have hzPos_coe : (zPos.ofWithMetric : EuclideanSpace ℝ (Fin 4)) = graphEmbed 3 0 1 :=
    coe_ofWithMetric_upperCollarToHypersurface hm1 contDiff_paperQ paperQ_bounds np
  have hzPos_sec : ∀ (u v : TangentSpace (𝓡 3) zPos), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection (𝓡 3) (TauCeti.WithMetric g)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡 3)) zPos u v = 1 :=
    sectionalCurvature_upperCollar_eq_one hm1 contDiff_paperQ paperQ_bounds np
  have hzPos_notZ : zPos ∈ Zᶜ := by
    intro hzZ
    obtain ⟨u, v, huv, h0⟩ := (mem_zeroCurvatureLocus_iff (𝓡 3) zPos).mp hzZ
    have h1 := hzPos_sec u v huv
    linarith
  have hdim : dimH Z = 1 / 2 := (theorem_main hm3).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hz₀, ⟨zPos, hzPos_notZ, hzPos_coe, hzPos_sec⟩, hdim⟩

end Papers.arxiv_2609_27898

end

end
