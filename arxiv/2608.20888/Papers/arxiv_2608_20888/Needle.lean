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

public import PaperLib.Geometry.Riemannian.NormalHessianExpansion
public import Papers.arxiv_2608_20888.Basic
public import Papers.arxiv_2608_20888.NeedleProfile
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Polar.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric

/-!
# Bounded-Curvature Positive Needle (Section 4)

This module formalizes the geometric part of Section 4 ("A bounded-curvature positive needle") of
Yuhang Liu, *Almost Positive Sectional Curvature with Bounded Geometry on $S^2 \times S^2$*
(`arXiv:2608.20888`): the smooth radial function $w(x) = F(\mathrm{dist}(q, x))$ built from the
one-variable profile in `Papers.«arxiv-2608.20888».NeedleProfile`, the radial Hessian identity
$\mathrm{Hess}_g w = q_1(r)\,dr^2 + Q(r)\,\mathrm{Hess}_g r$, the local needle lemma
(`lem:needle`) on a general smooth boundaryless Riemannian manifold $(N, g)$, and its
`TauCeti.WithMetric` transport for any smooth metric `g` on a compact preconnected Hausdorff
boundaryless manifold.

All proofs use standard Lean axioms only.

## Main definitions

* `Papers.«arxiv-2608.20888».needleRadial`: the smooth radial function
  $w(x) = F(\mathrm{dist}(q, x))$.
* `Papers.«arxiv-2608.20888».riemannianDist`, `riemannianBall`: intrinsic Riemannian distance and
  open geodesic ball of a smooth metric `g` via `TauCeti.WithMetric g`.

## Main results

* `contMDiff_needleRadial`, `hessian_needleRadial_of_ne`,
  `hessian_needleRadial_of_mem_ball_ell`: smoothness and radial Hessian formulas
  (`eq:hess-radial-w`).
* `lem_needle`: Lemma 4.1 (`lem:needle`) on a general smooth boundaryless Riemannian manifold.
* `lem_needle_ofMetric`: Lemma 4.1 transported to `(N, g)` via `TauCeti.WithMetric g`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_2608_20888

/-! ### 1. Local Riemannian distance helpers and the radial needle function (`lem:needle`) -/

section GeneralManifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
  [IsRiemannianManifold I N]

private theorem mem_image_riemannianExp_ball {q x : N} {r : ℝ}
    (hU : IsNormalDomain I N q (Metric.ball 0 r)) (hx : x ∈ Metric.ball q r) :
    x ∈ riemannianExp I N q '' Metric.ball 0 r := by
  rw [hU.image_riemannianExp_ball Subset.rfl, Metric.mem_eball', edist_dist]
  have hdist : dist q x < r := by simpa only [dist_comm] using Metric.mem_ball.mp hx
  exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hdist)).mpr hdist

private theorem norm_riemannianLog_eq_dist_ball {q x : N} {r : ℝ}
    (hU : IsNormalDomain I N q (Metric.ball 0 r)) (hx : x ∈ Metric.ball q r) :
    ‖riemannianLog I N q (Metric.ball 0 r) x‖ = dist q x := by
  have hx_img := mem_image_riemannianExp_ball hU hx
  have hed := hU.edist_eq_enorm_riemannianLog_of_mem_ball Subset.rfl hx_img
  rw [dist_edist, hed, toReal_eNorm]

private theorem contMDiffAt_dist_of_ne_ball {q x : N} {r : ℝ}
    (hU : IsNormalDomain I N q (Metric.ball 0 r)) (hx : x ∈ Metric.ball q r) (hne : x ≠ q) :
    ContMDiffAt I 𝓘(ℝ) ∞ (dist q) x := by
  have hx_img := mem_image_riemannianExp_ball hU hx
  have hv_ne : riemannianLog I N q (Metric.ball 0 r) x ≠ 0 := by
    intro h0
    have hd : dist q x = 0 := by
      rw [← norm_riemannianLog_eq_dist_ball hU hx, h0, norm_zero]
    exact hne (dist_eq_zero.mp hd).symm
  have hlog : ContMDiffAt I 𝓘(ℝ, TangentSpace I q) ∞ (riemannianLog I N q (Metric.ball 0 r)) x :=
    hU.contMDiffOn_riemannianLog.contMDiffAt (hU.isOpen_image.mem_nhds hx_img)
  have hnorm : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ ‖riemannianLog I N q (Metric.ball 0 r) y‖) x :=
    (contDiffAt_norm ℝ hv_ne).contMDiffAt.comp x hlog
  refine hnorm.congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
  exact (norm_riemannianLog_eq_dist_ball hU hy).symm

omit [I.Boundaryless] [IsRiemannianManifold I N] in
private theorem hessian_congr_of_eventuallyEq {f₁ f₂ : N → ℝ} {x : N}
    (hf₁ : ContMDiffAt I 𝓘(ℝ) 2 f₁ x) (hf₂ : ContMDiffAt I 𝓘(ℝ) 2 f₂ x)
    (hfg : f₁ =ᶠ[𝓝 x] f₂) (v w : TangentSpace I x) :
    hessian I f₁ x v w = hessian I f₂ x v w := by
  let _ : IsManifold I (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have hG₁ : MDiffAt (T% (mgradient I f₁)) x :=
    (contMDiffAt_mgradient (n := 1)
      (by simpa only [one_add_one_eq_two] using hf₁)).mdifferentiableAt one_ne_zero
  have hG₂ : MDiffAt (T% (mgradient I f₂)) x :=
    (contMDiffAt_mgradient (n := 1)
      (by simpa only [one_add_one_eq_two] using hf₂)).mdifferentiableAt one_ne_zero
  have hgrad_ev : mgradient I f₁ =ᶠ[𝓝 x] mgradient I f₂ := by
    filter_upwards [hfg.eventuallyEq_nhds] with y hy
    refine @ext_inner_right ℝ (TangentSpace I y) _ _ _ _ _ fun u ↦ ?_
    rw [inner_mgradient, inner_mgradient, hy.mvfderiv_eq]
  rw [hessian_def, hessian_def,
    (leviCivitaConnection I N).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hG₁ hG₂ Filter.univ_mem hgrad_ev]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
  [IsRiemannianManifold I N] in
private theorem mgradient_congr_of_eventuallyEq {f₁ f₂ : N → ℝ} {x : N}
    (hfg : f₁ =ᶠ[𝓝 x] f₂) : mgradient I f₁ x = mgradient I f₂ x := by
  refine @ext_inner_right ℝ (TangentSpace I x) _ _ _ _ _ fun v ↦ ?_
  rw [inner_mgradient, inner_mgradient, hfg.mvfderiv_eq]

private theorem hasFDerivAt_half_norm_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (z : F) :
    HasFDerivAt (fun y : F ↦ ‖y‖ ^ 2 / 2) (innerSL ℝ z) z := by
  have hsq : HasFDerivAt (fun y : F ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
    have hd : DifferentiableAt ℝ (fun y : F ↦ ‖y‖ ^ 2) z :=
      (contDiff_norm_sq ℝ (n := 2)).differentiable two_ne_zero z
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext w
    simp [fderiv_norm_sq_apply]
  have hhalf := hsq.const_smul (2⁻¹ : ℝ)
  have hfun : ((2⁻¹ : ℝ) • fun y : F ↦ ‖y‖ ^ 2) = fun y : F ↦ ‖y‖ ^ 2 / 2 := by
    funext y
    simp [div_eq_inv_mul]
  rw [hfun] at hhalf
  refine hhalf.congr_fderiv ?_
  ext w
  simp [smul_smul]

/-- Gauss-lemma gradient bound `|d(dist q)_x ξ| ≤ ‖ξ‖` away from `q` in a normal ball. -/
private theorem abs_mvfderiv_dist_le {q x : N} {r : ℝ}
    (hU : IsNormalDomain I N q (Metric.ball 0 r)) (hx : x ∈ Metric.ball q r) (hne : x ≠ q)
    (ξ : TangentSpace I x) :
    |mvfderiv I (dist q) x ξ| ≤ ‖ξ‖ := by
  have hd_pos : 0 < dist q x := dist_pos.mpr hne.symm
  have hx_img := mem_image_riemannianExp_ball hU hx
  set z : TangentSpace I q := riemannianLog I N q (Metric.ball 0 r) x
  have hz_mem : z ∈ Metric.ball (0 : TangentSpace I q) r := by
    obtain ⟨v, hv, rfl⟩ := hx_img
    simpa [z, hU.riemannianLog_riemannianExp hv] using hv
  have hz_norm : ‖z‖ = dist q x := norm_riemannianLog_eq_dist_ball hU hx
  have hdist_mdiff : MDifferentiableAt I 𝓘(ℝ) (dist q) x :=
    (contMDiffAt_dist_of_ne_ball hU hx hne).mdifferentiableAt (by simp)
  have hsq_deriv : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (dist q x) (dist q x) := by
    have h := ((hasDerivAt_pow 2 (dist q x)).div_const (2 : ℝ))
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_div_cancel_left₀ _
      (two_ne_zero' ℝ)] using h
  have h1 : mvfderiv I (fun y ↦ dist q y ^ 2 / 2) x ξ = dist q x * mvfderiv I (dist q) x ξ := by
    have h := mvfderiv_comp_apply_of_differentiableAt (I := I)
      (φ := fun t : ℝ ↦ t ^ 2 / 2) hsq_deriv.differentiableAt hdist_mdiff ξ
    change mvfderiv I ((fun t : ℝ ↦ t ^ 2 / 2) ∘ dist q) x ξ = _
    rw [h, hsq_deriv.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_comm]
  have hev : (fun y ↦ dist q y ^ 2 / 2) =ᶠ[𝓝 x]
      fun y ↦ ‖riemannianLog I N q (Metric.ball 0 r) y‖ ^ 2 / 2 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    rw [norm_riemannianLog_eq_dist_ball hU hy]
  have hlog :
      MDifferentiableAt I 𝓘(ℝ, TangentSpace I q) (riemannianLog I N q (Metric.ball 0 r)) x :=
    hU.mdifferentiableAt_riemannianLog hx_img
  have h2 : mvfderiv I (fun y ↦ dist q y ^ 2 / 2) x ξ =
      inner ℝ z (mvfderiv I (riemannianLog I N q (Metric.ball 0 r)) x ξ) := by
    rw [hev.mvfderiv_eq]
    have hfd := hasFDerivAt_half_norm_sq z
    have hcomp := mvfderiv_comp_apply_of_differentiableAt (I := I)
      (φ := fun y : TangentSpace I q ↦ ‖y‖ ^ 2 / 2) hfd.differentiableAt hlog ξ
    change mvfderiv I ((fun y : TangentSpace I q ↦ ‖y‖ ^ 2 / 2) ∘
      riemannianLog I N q (Metric.ball 0 r)) x ξ = _
    rw [hcomp]
    change fderiv ℝ (fun y : TangentSpace I q ↦ ‖y‖ ^ 2 / 2) z _ = _
    rw [hfd.fderiv, innerSL_apply_apply]
  set w : TangentSpace I q := mvfderiv I (riemannianLog I N q (Metric.ball 0 r)) x ξ
  have hexp_z : riemannianExp I N q z = x := riemannianExp_riemannianLog hx_img
  have hpush : mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I N q) z w =
      (hexp_z.symm ▸ ξ : TangentSpace I (riemannianExp I N q z)) := by
    have hcomp := DFunLike.congr_fun
      (hU.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hz_mem)
      (hexp_z.symm ▸ ξ : TangentSpace I (riemannianExp I N q z))
    have htr : ∀ (y : N) (hy : y = x) (η : TangentSpace I y), HEq η ξ →
        mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I N q) z
            (mfderiv I 𝓘(ℝ, TangentSpace I q) (riemannianLog I N q (Metric.ball 0 r)) y η) = η →
        mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I N q) z w =
          (hy.symm ▸ ξ : TangentSpace I y) := by
      intro y hy η hη h
      subst hy
      rw [eq_of_heq hη] at h
      simpa only [w, mvfderiv_apply_eq_mfderiv_apply] using h
    have hheq : HEq (hexp_z.symm ▸ ξ : TangentSpace I (riemannianExp I N q z)) ξ :=
      eqRec_heq hexp_z.symm ξ
    exact htr (riemannianExp I N q z) hexp_z (hexp_z.symm ▸ ξ) hheq hcomp
  have hnorm_push : ‖mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I N q) z w‖ = ‖ξ‖ := by
    rw [hpush]
    have hnorm_rec : ∀ (y : N) (hy : y = x), ‖(hy.symm ▸ ξ : TangentSpace I y)‖ = ‖ξ‖ := by
      intro y hy
      subst hy
      rfl
    exact hnorm_rec (riemannianExp I N q z) hexp_z
  have hpolar := abs_inner_le_norm_mul_norm_mfderiv_riemannianExp (I := I) (M := N) (p := q)
    (v := z) (w := w) (hU.subset_expDomain hz_mem)
  rw [hz_norm, hnorm_push, ← h2, h1, abs_mul, abs_of_pos hd_pos] at hpolar
  exact le_of_mul_le_mul_left hpolar hd_pos

private theorem norm_mgradient_dist_le_one {q x : N} {r : ℝ}
    (hU : IsNormalDomain I N q (Metric.ball 0 r)) (hx : x ∈ Metric.ball q r) (hne : x ≠ q) :
    ‖mgradient I (dist q) x‖ ≤ 1 := by
  rw [norm_mgradient_eq_norm_mvfderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
  rw [one_mul, Real.norm_eq_abs]
  exact abs_mvfderiv_dist_le hU hx hne ξ

/-- The radial needle function $w_{\sigma, R}(x) = F_{\sigma, R}(\mathrm{dist}(q, x))$. -/
def needleRadial (q : N) (σ R : ℝ) (x : N) : ℝ := needleProfile σ R (dist q x)

/-- Definitional unfolding of `needleRadial`. -/
theorem needleRadial_def (q : N) (σ R : ℝ) :
    needleRadial q σ R = fun x : N ↦ needleProfile σ R (dist q x) := by
  ext x
  rw [needleRadial]

/-- Pointwise evaluation of `needleRadial`. -/
@[simp]
theorem needleRadial_apply (q : N) (σ R : ℝ) (x : N) :
    needleRadial q σ R x = needleProfile σ R (dist q x) := by
  rw [needleRadial_def]

/-- Near the center ($x \in B(q, \ell)$), `needleRadial q σ R` agrees locally with
$F(0) - A \cdot (\mathrm{dist}(q, \cdot)^2 / 2)$. -/
private theorem needleRadial_eventuallyEq_quadratic {q x : N} {σ R : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hR : 0 < R) (hx : x ∈ Metric.ball q (needleEll σ R)) :
    needleRadial q σ R =ᶠ[𝓝 x]
      fun y ↦ needleProfile σ R 0 - needleA * (dist q y ^ 2 / 2) := by
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
  have hd : dist q y < needleEll σ R := by simpa only [dist_comm] using Metric.mem_ball.mp hy
  rw [needleRadial_apply, needleProfile_eq_quadratic hσ0 hσ1 hR dist_nonneg hd.le]

/-- Outside the inner cutoff radius ($R - \ell < \mathrm{dist}(q, x)$), `needleRadial q σ R`
vanishes locally identically. -/
private theorem needleRadial_eventuallyEq_zero {q x : N} {σ R : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hR : 0 < R) (hx : R - needleEll σ R < dist q x) :
    needleRadial q σ R =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
  have hopen : IsOpen {y : N | R - needleEll σ R < dist q y} :=
    isOpen_lt continuous_const (continuous_const.dist continuous_id)
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact needleProfile_eq_zero_of_sub_le hσ0 hσ1 hR hy.le

/-- Smoothness of `needleRadial q σ R` across the entire manifold `N` (including the center `q`
and the boundary $\partial B(q, R)$). -/
theorem contMDiff_needleRadial {q : N} {r₀ σ R : ℝ}
    (hU : IsNormalDomain I N q (Metric.ball 0 r₀))
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hR0 : 0 < R) (hRr : R ≤ r₀) :
    ContMDiff I 𝓘(ℝ) ∞ (needleRadial q σ R) := by
  have hℓ := needleEll_pos hσ0 hR0
  have h4 := four_mul_needleEll_lt hσ1 hR0
  intro x
  by_cases hx1 : dist q x < needleEll σ R
  · have hx_ball : x ∈ Metric.ball q (needleEll σ R) := by
      rw [Metric.mem_ball, dist_comm]
      exact hx1
    have hx_r0 : x ∈ Metric.ball q r₀ :=
      Metric.ball_subset_ball (by linarith) hx_ball
    have hhalf : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ dist q y ^ 2 / 2) x :=
      RiemannianGeometry.contMDiffAt_half_dist_sq hU hx_r0
    have haff : ContMDiffAt I 𝓘(ℝ) ∞
        (fun y ↦ needleProfile σ R 0 - needleA * (dist q y ^ 2 / 2)) x :=
      contMDiffAt_const.sub (contMDiffAt_const.mul hhalf)
    exact haff.congr_of_eventuallyEq (needleRadial_eventuallyEq_quadratic hσ0 hσ1 hR0 hx_ball)
  · push Not at hx1
    by_cases hx2 : dist q x < R
    · have hx_r0 : x ∈ Metric.ball q r₀ := by
        rw [Metric.mem_ball, dist_comm]
        exact hx2.trans_le hRr
      have hne : x ≠ q := fun h ↦ by
        rw [h, dist_self] at hx1
        linarith
      have hdist := contMDiffAt_dist_of_ne_ball hU hx_r0 hne
      have hcomp : ContMDiffAt I 𝓘(ℝ) ∞ (needleProfile σ R ∘ dist q) x :=
        (contDiff_needleProfile σ R).contMDiff.contMDiffAt.comp x hdist
      simpa only [needleRadial_def, Function.comp_def] using hcomp
    · push Not at hx2
      have hx3 : R - needleEll σ R < dist q x := by linarith
      exact contMDiffAt_const.congr_of_eventuallyEq
        (needleRadial_eventuallyEq_zero hσ0 hσ1 hR0 hx3)

/-- Radial Hessian identity (`eq:hess-radial-w`): for $0 < \mathrm{dist}(q, x) < R \le r_0$,
$\mathrm{Hess}_g w_x(v, v) = q_1(r)\,(dr_x(v))^2 + Q(r)\,\mathrm{Hess}_g r_x(v, v)$. -/
theorem hessian_needleRadial_of_ne {q x : N} {r₀ σ R : ℝ}
    (hU : IsNormalDomain I N q (Metric.ball 0 r₀)) (hRr : R ≤ r₀)
    (hx : x ∈ Metric.ball q R) (hne : x ≠ q) (v : TangentSpace I x) :
    hessian I (needleRadial q σ R) x v v =
      needleQ1 σ R (dist q x) * mvfderiv I (dist q) x v ^ 2 +
        needleQ σ R (dist q x) * hessian I (dist q) x v v := by
  have hx_r0 : x ∈ Metric.ball q r₀ := Metric.ball_subset_ball hRr hx
  have hF2 : ContDiffAt ℝ 2 (needleProfile σ R) (dist q x) :=
    ((contDiff_needleProfile σ R).of_le (by simp)).contDiffAt
  have hr2 : ContMDiffAt I 𝓘(ℝ) 2 (dist q) x :=
    (contMDiffAt_dist_of_ne_ball hU hx_r0 hne).of_le (by simp)
  change hessian I (needleProfile σ R ∘ dist q) x v v = _
  rw [hessian_comp hF2 hr2 v v, deriv_needleProfile, deriv_deriv_needleProfile]
  ring

/-- Core Hessian identity: on $B(q, \ell)$,
$\mathrm{Hess}_g w_x(v, v) = -A\,\mathrm{Hess}_g(r^2 / 2)_x(v, v)$. -/
theorem hessian_needleRadial_of_mem_ball_ell {q x : N} {r₀ σ R : ℝ}
    (hU : IsNormalDomain I N q (Metric.ball 0 r₀))
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hR0 : 0 < R) (hRr : R ≤ r₀)
    (hx : x ∈ Metric.ball q (needleEll σ R)) (v : TangentSpace I x) :
    hessian I (needleRadial q σ R) x v v =
      -needleA * hessian I (fun y ↦ dist q y ^ 2 / 2) x v v := by
  have h4 := four_mul_needleEll_lt hσ1 hR0
  have hx_r0 : x ∈ Metric.ball q r₀ := Metric.ball_subset_ball (by linarith) hx
  have hhalf2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ dist q y ^ 2 / 2) x :=
    (RiemannianGeometry.contMDiffAt_half_dist_sq hU hx_r0).of_le (by simp)
  have hw2 : ContMDiffAt I 𝓘(ℝ) 2 (needleRadial q σ R) x :=
    ((contMDiff_needleRadial hU hσ0 hσ1 hR0 hRr).of_le (by simp)).contMDiffAt
  let h : ℝ → ℝ := fun t ↦ needleProfile σ R 0 - needleA * t
  have hh2 : ContDiffAt ℝ 2 h (dist q x ^ 2 / 2) :=
    (contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffAt
  have hcomp2 : ContMDiffAt I 𝓘(ℝ) 2 (h ∘ fun y ↦ dist q y ^ 2 / 2) x :=
    hh2.contMDiffAt.comp x hhalf2
  have hd1 : deriv h (dist q x ^ 2 / 2) = -needleA := by
    have hda : HasDerivAt h (-needleA) (dist q x ^ 2 / 2) := by
      have := (hasDerivAt_const (dist q x ^ 2 / 2) (needleProfile σ R 0)).fun_sub
        ((hasDerivAt_id' (dist q x ^ 2 / 2)).const_mul needleA)
      simpa only [mul_one, zero_sub] using this
    exact hda.deriv
  have hd2 : deriv (deriv h) (dist q x ^ 2 / 2) = 0 := by
    have hfun : deriv h = fun _ : ℝ ↦ -needleA := by
      funext t
      have := (hasDerivAt_const t (needleProfile σ R 0)).fun_sub
        ((hasDerivAt_id' t).const_mul needleA)
      simpa only [mul_one, zero_sub] using this.deriv
    rw [hfun, deriv_const]
  rw [hessian_congr_of_eventuallyEq hw2 hcomp2
      (needleRadial_eventuallyEq_quadratic hσ0 hσ1 hR0 hx) v v]
  change hessian I (h ∘ fun y ↦ dist q y ^ 2 / 2) x v v = _
  rw [hessian_comp (I := I) (f := fun y ↦ dist q y ^ 2 / 2) hh2 hhalf2 v v, hd1, hd2]
  ring

/-- **Lemma 4.1 (`lem:needle`, local needle)** on a general smooth boundaryless Riemannian
manifold `(N, g)`.

Given $q \in N$, there exist constants $R_* > 0$, $c_* > 0$, $C_* > 1$ such that for every
$0 < \sigma \le 1$ and $0 < R \le R_*$, there exists a smooth function $w : N \to [0, \infty)$
vanishing outside $B_g(q, R)$ and on a neighborhood of $\partial B_g(q, R)$, satisfying
$-C_* g \le \mathrm{Hess}_g w \le \sigma g$ everywhere, $\mathrm{Hess}_g w \le -3 g$ on
$B_g(q, \rho)$ for some $\rho \in [c_* \sigma R, R)$, and $|dw|_g \le C_* \sigma R$,
$0 \le w \le C_* \sigma R^2$. -/
theorem lem_needle (q : N) :
    ∃ R_star > 0, ∃ c_star > 0, ∃ C_star > (1 : ℝ),
      ∀ {σ R : ℝ}, 0 < σ → σ ≤ 1 → 0 < R → R ≤ R_star →
        ∃ w : N → ℝ,
          ContMDiff I 𝓘(ℝ) ∞ w ∧
          (∀ x, x ∉ Metric.ball q R → w x = 0) ∧
          (∃ s < R, ∀ x, s < dist q x → w x = 0) ∧
          (∀ x (v : TangentSpace I x),
            -C_star * ‖v‖ ^ 2 ≤ hessian I w x v v ∧
              hessian I w x v v ≤ σ * ‖v‖ ^ 2) ∧
          (∃ ρ, c_star * σ * R ≤ ρ ∧ ρ < R ∧
            ∀ x ∈ Metric.ball q ρ, ∀ v : TangentSpace I x,
              hessian I w x v v ≤ -3 * ‖v‖ ^ 2) ∧
          (∀ x, ‖mgradient I w x‖ ≤ C_star * σ * R) ∧
          (∀ x (v : TangentSpace I x), |mvfderiv I w x v| ≤ C_star * σ * R * ‖v‖) ∧
          (∀ x, 0 ≤ w x ∧ w x ≤ C_star * σ * R ^ 2) := by
  obtain ⟨r₀, hr₀, C, hC, hU, hhalf_bd, hdist_bd⟩ :=
    RiemannianGeometry.exists_normalBall_hessian_dist_expansion (I := I) q
  set R_star : ℝ := min (r₀ / 2) (1 / (2 * Real.sqrt C))
  have hR_star_pos : 0 < R_star := lt_min (by positivity) (by positivity)
  have hR_star_lt : R_star < r₀ := (min_le_left _ _).trans_lt (by linarith)
  have hCR2 : C * R_star ^ 2 ≤ 1 / 4 := by
    have hle : R_star ≤ 1 / (2 * Real.sqrt C) := min_le_right _ _
    have hsq : R_star ^ 2 ≤ (1 / (2 * Real.sqrt C)) ^ 2 :=
      pow_le_pow_left₀ hR_star_pos.le hle 2
    have hsimp : (1 / (2 * Real.sqrt C)) ^ 2 = 1 / (4 * C) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hC.le]
      ring
    rw [hsimp] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq hC.le
    have hcancel : C * (1 / (4 * C)) = 1 / 4 := by field_simp [hC.ne']
    linarith
  refine ⟨R_star, hR_star_pos, needleC, by rw [needleC_def]; norm_num, 5, by norm_num, ?_⟩
  intro σ R hσ0 hσ1 hR0 hRR
  have hRr : R ≤ r₀ := hRR.trans hR_star_lt.le
  have hℓ := needleEll_pos hσ0 hR0
  have h4 := four_mul_needleEll_lt hσ1 hR0
  have hCR : C * R ^ 2 ≤ 1 / 4 := by
    have hsq : R ^ 2 ≤ R_star ^ 2 := pow_le_pow_left₀ hR0.le hRR 2
    exact (mul_le_mul_of_nonneg_left hsq hC.le).trans hCR2
  have hgrad_all : ∀ x, ‖mgradient I (needleRadial q σ R) x‖ ≤ 5 * σ * R := by
    intro x
    by_cases hxq : x = q
    · subst x
      have hev :=
        needleRadial_eventuallyEq_quadratic hσ0 hσ1 hR0 (Metric.mem_ball_self (x := q) hℓ)
      let h : ℝ → ℝ := fun t ↦ needleProfile σ R 0 - needleA * t
      have hdiff_h : DifferentiableAt ℝ h (dist q q ^ 2 / 2) :=
        ((hasDerivAt_const (dist q q ^ 2 / 2) (needleProfile σ R 0)).fun_sub
          ((hasDerivAt_id' (dist q q ^ 2 / 2)).const_mul needleA)).differentiableAt
      have hdiff_f : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ dist q y ^ 2 / 2) q :=
        (RiemannianGeometry.contMDiffAt_half_dist_sq hU
          (Metric.mem_ball_self (x := q) (hR0.trans_le hRr))).mdifferentiableAt (by simp)
      have hgrad0 : mgradient I (needleRadial q σ R) q = 0 := by
        rw [mgradient_congr_of_eventuallyEq hev]
        change mgradient I (h ∘ fun y ↦ dist q y ^ 2 / 2) q = 0
        rw [mgradient_comp_deriv (I := I) (f := fun y ↦ dist q y ^ 2 / 2) hdiff_h hdiff_f,
          RiemannianGeometry.mgradient_half_dist_sq_self, smul_zero]
      rw [hgrad0, norm_zero]
      positivity
    · by_cases hxR : x ∈ Metric.ball q R
      · have hx_r0 : x ∈ Metric.ball q r₀ := Metric.ball_subset_ball hRr hxR
        have hdiff_F : DifferentiableAt ℝ (needleProfile σ R) (dist q x) :=
          (hasDerivAt_needleProfile σ R (dist q x)).differentiableAt
        have hdiff_r : MDifferentiableAt I 𝓘(ℝ) (dist q) x :=
          (contMDiffAt_dist_of_ne_ball hU hx_r0 hxq).mdifferentiableAt (by simp)
        change ‖mgradient I (needleProfile σ R ∘ dist q) x‖ ≤ 5 * σ * R
        rw [mgradient_comp_deriv hdiff_F hdiff_r, deriv_needleProfile, norm_smul, Real.norm_eq_abs]
        have hQ := abs_needleQ_le hσ0 hσ1 hR0 (r := dist q x) dist_nonneg
        have hr1 := norm_mgradient_dist_le_one hU hx_r0 hxq
        have hmul : |needleQ σ R (dist q x)| * ‖mgradient I (dist q) x‖ ≤
            8 * needleC * σ * R * 1 :=
          mul_le_mul hQ hr1 (norm_nonneg _) (by rw [needleC_def]; positivity)
        rw [needleC_def] at hmul
        nlinarith
      · rw [Metric.mem_ball, dist_comm, not_lt] at hxR
        have hev := needleRadial_eventuallyEq_zero hσ0 hσ1 hR0 (by linarith)
        rw [mgradient_congr_of_eventuallyEq hev, mgradient_const, Pi.zero_apply, norm_zero]
        positivity
  refine ⟨needleRadial q σ R, contMDiff_needleRadial hU hσ0 hσ1 hR0 hRr, ?_, ?_, ?_, ?_,
    hgrad_all, ?_, ?_⟩
  · intro x hx
    rw [Metric.mem_ball, dist_comm, not_lt] at hx
    exact needleProfile_eq_zero_of_sub_le hσ0 hσ1 hR0 (by linarith)
  · refine ⟨R - needleEll σ R, by linarith, fun x hx ↦ ?_⟩
    exact needleProfile_eq_zero_of_sub_le hσ0 hσ1 hR0 hx.le
  · -- Global Hessian bounds: `-5 * ‖v‖^2 ≤ Hess w(v, v) ≤ σ * ‖v‖^2`
    intro x v
    have hv2 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
    by_cases hx_ball : x ∈ Metric.ball q (needleEll σ R)
    · rw [hessian_needleRadial_of_mem_ball_ell hU hσ0 hσ1 hR0 hRr hx_ball v, needleA_def]
      have hx_r0 : x ∈ Metric.ball q r₀ := Metric.ball_subset_ball (by linarith) hx_ball
      have hdist_le : dist q x ≤ R := by
        have := Metric.mem_ball.mp hx_ball
        rw [dist_comm] at this
        linarith
      have hbd := abs_le.mp (hhalf_bd x hx_r0 v)
      have hCd : C * dist q x ^ 2 ≤ 1 / 4 := by
        have hsq : dist q x ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hdist_le 2
        exact (mul_le_mul_of_nonneg_left hsq hC.le).trans hCR
      have hmul : C * dist q x ^ 2 * ‖v‖ ^ 2 ≤ (1 / 4) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hCd hv2
      constructor <;> nlinarith
    · by_cases hxR : x ∈ Metric.ball q R
      · have hne : x ≠ q := fun h ↦ hx_ball (h ▸ Metric.mem_ball_self hℓ)
        have hd_pos : 0 < dist q x := dist_pos.mpr hne.symm
        have hd_lt : dist q x < R := by simpa only [dist_comm] using Metric.mem_ball.mp hxR
        have hx_r0 : x ∈ Metric.ball q r₀ := Metric.ball_subset_ball hRr hxR
        rw [hessian_needleRadial_of_ne hU hRr hxR hne v]
        set r := dist q x
        set dr := mvfderiv I (dist q) x v
        set Er := hessian I (dist q) x v v - r⁻¹ * (‖v‖ ^ 2 - dr ^ 2)
        have hsplit : needleQ1 σ R r * dr ^ 2 + needleQ σ R r * hessian I (dist q) x v v =
            needleQ1 σ R r * dr ^ 2 + (needleQ σ R r / r) * (‖v‖ ^ 2 - dr ^ 2) +
              needleQ σ R r * Er := by
          simp only [Er, div_eq_mul_inv]
          ring
        rw [hsplit]
        have hdr_le : dr ^ 2 ≤ ‖v‖ ^ 2 := by
          have h := abs_mvfderiv_dist_le hU hx_r0 hne v
          have hsq : |dr| ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
          simpa only [sq_abs] using hsq
        have htang : 0 ≤ ‖v‖ ^ 2 - dr ^ 2 := by linarith
        have hq1 := needleQ1_bounds hσ0 hσ1 hR0 r
        rw [needleA_def] at hq1
        have hQ_neg := needleQ_nonpos hσ0 hσ1 hR0 hd_pos.le
        have hQ_abs := abs_needleQ_le hσ0 hσ1 hR0 hd_pos.le
        have hQ_div := needleQ_div_ge hσ0 hσ1 hR0 hd_pos
        rw [needleA_def] at hQ_div
        have hEr : |Er| ≤ C * r * ‖v‖ ^ 2 := hdist_bd x hx_r0 hne v
        have hErr_abs : |needleQ σ R r * Er| ≤ (3 / 4) * σ * ‖v‖ ^ 2 := by
          rw [abs_mul]
          have h1 : |needleQ σ R r| * |Er| ≤ (8 * needleC * σ * R) * (C * r * ‖v‖ ^ 2) :=
            mul_le_mul hQ_abs hEr (abs_nonneg _) (by rw [needleC_def]; positivity)
          have h2 : (8 * needleC * σ * R) * (C * r * ‖v‖ ^ 2) ≤
              (8 * needleC * σ * R) * (C * R * ‖v‖ ^ 2) := by
            have hnn : 0 ≤ 8 * needleC * σ * R := by rw [needleC_def]; positivity
            refine mul_le_mul_of_nonneg_left ?_ hnn
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_lt.le hC.le) hv2
          have h3 : (8 * needleC * σ * R) * (C * R * ‖v‖ ^ 2) =
              (8 * needleC * (C * R ^ 2)) * (σ * ‖v‖ ^ 2) := by ring
          have h4' : 8 * needleC * (C * R ^ 2) ≤ 3 / 4 := by
            rw [needleC_def]
            linarith
          have h5 : (8 * needleC * (C * R ^ 2)) * (σ * ‖v‖ ^ 2) ≤ (3 / 4) * (σ * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h4' (mul_nonneg hσ0.le hv2)
          linarith
        have hErr_bd := abs_le.mp hErr_abs
        constructor
        · have hlow1 : -4 * dr ^ 2 ≤ needleQ1 σ R r * dr ^ 2 :=
            mul_le_mul_of_nonneg_right hq1.1 (sq_nonneg _)
          have hlow2 : -4 * (‖v‖ ^ 2 - dr ^ 2) ≤ (needleQ σ R r / r) * (‖v‖ ^ 2 - dr ^ 2) :=
            mul_le_mul_of_nonneg_right hQ_div htang
          nlinarith
        · have hup1 : needleQ1 σ R r * dr ^ 2 ≤ (σ / 4) * ‖v‖ ^ 2 := by
            calc
              needleQ1 σ R r * dr ^ 2 ≤ (σ / 4) * dr ^ 2 :=
                mul_le_mul_of_nonneg_right hq1.2 (sq_nonneg _)
              _ ≤ (σ / 4) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hdr_le (by positivity)
          have hup2 : (needleQ σ R r / r) * (‖v‖ ^ 2 - dr ^ 2) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hQ_neg hd_pos.le) htang
          linarith
      · -- Outside `Metric.ball q R`: `w =ᶠ[𝓝 x] 0`, so `Hess w = 0`
        rw [Metric.mem_ball, dist_comm, not_lt] at hxR
        have hx3 : R - needleEll σ R < dist q x := by linarith
        have hw2 : ContMDiffAt I 𝓘(ℝ) 2 (needleRadial q σ R) x :=
          ((contMDiff_needleRadial hU hσ0 hσ1 hR0 hRr).of_le (by simp)).contMDiffAt
        rw [hessian_congr_of_eventuallyEq hw2 contMDiffAt_const
            (needleRadial_eventuallyEq_zero hσ0 hσ1 hR0 hx3) v v, hessian_const]
        exact ⟨by nlinarith, by nlinarith⟩
  · -- Core negative Hessian: `ρ = needleEll σ R`
    refine ⟨needleEll σ R, by rw [needleEll_def], by linarith, fun x hx v ↦ ?_⟩
    rw [hessian_needleRadial_of_mem_ball_ell hU hσ0 hσ1 hR0 hRr hx v, needleA_def]
    have hx_r0 : x ∈ Metric.ball q r₀ := Metric.ball_subset_ball (by linarith) hx
    have hdist_le : dist q x ≤ R := by
      have := Metric.mem_ball.mp hx
      rw [dist_comm] at this
      linarith
    have hbd := abs_le.mp (hhalf_bd x hx_r0 v)
    have hCd : C * dist q x ^ 2 ≤ 1 / 4 := by
      have hsq : dist q x ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hdist_le 2
      exact (mul_le_mul_of_nonneg_left hsq hC.le).trans hCR
    have hmul : C * dist q x ^ 2 * ‖v‖ ^ 2 ≤ (1 / 4) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hCd (sq_nonneg _)
    nlinarith
  · -- Differential bound: `|mvfderiv I w x v| ≤ 5 * σ * R * ‖v‖`
    intro x v
    rw [← inner_mgradient]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hgrad_all x) (norm_nonneg v))
  · -- Function range bound: `0 ≤ w x ∧ w x ≤ 5 * σ * R^2`
    intro x
    have hF := needleProfile_bounds hσ0 hσ1 hR0 (r := dist q x) dist_nonneg
    refine ⟨hF.1, hF.2.trans ?_⟩
    rw [needleC_def]
    nlinarith [sq_nonneg R]

end GeneralManifold

/-! ### 2. Intrinsic distance, geodesic balls, and `WithMetric` transport (`lem:needle`) -/

section WithMetricNeedle

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- Intrinsic Riemannian distance on `(N, g)` induced by `metricSpaceOfMetric g`. -/
def riemannianDist [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (x y : N) : ℝ :=
  let _ := metricSpaceOfMetric g
  dist (TauCeti.WithMetric.toWithMetric g x) (TauCeti.WithMetric.toWithMetric g y)

/-- Definitional unfolding of `riemannianDist`. -/
theorem riemannianDist_def [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)) :
    riemannianDist g = fun x y : N ↦
      (let _ := metricSpaceOfMetric g
       dist (TauCeti.WithMetric.toWithMetric g x) (TauCeti.WithMetric.toWithMetric g y)) := by
  ext x y
  rw [riemannianDist]

/-- Intrinsic Riemannian distance is nonnegative. -/
theorem riemannianDist_nonneg [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (x y : N) : 0 ≤ riemannianDist g x y := by
  rw [riemannianDist_def]
  let _ := metricSpaceOfMetric g
  exact dist_nonneg

/-- Intrinsic Riemannian distance is symmetric. -/
theorem riemannianDist_comm [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (x y : N) : riemannianDist g x y = riemannianDist g y x := by
  rw [riemannianDist_def]
  let _ := metricSpaceOfMetric g
  exact dist_comm _ _

/-- Open intrinsic Riemannian ball $B_g(q, r) \subset N$. -/
def riemannianBall [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (q : N) (r : ℝ) : Set N :=
  {x : N | riemannianDist g q x < r}

/-- Definitional unfolding of `riemannianBall`. -/
theorem riemannianBall_def [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (q : N) (r : ℝ) :
    riemannianBall g q r = {x : N | riemannianDist g q x < r} := by
  rw [riemannianBall]

/-- Membership characterization of `riemannianBall`. -/
@[simp]
theorem mem_riemannianBall [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    {q x : N} {r : ℝ} :
    x ∈ riemannianBall g q r ↔ riemannianDist g q x < r := by
  rw [riemannianBall_def, Set.mem_ofPred_eq]

/-- Membership in `riemannianBall g q r` corresponds to membership in `Metric.ball` on
`TauCeti.WithMetric g`. -/
theorem mem_riemannianBall_iff_mem_ball_withMetric [T2Space N] [CompactSpace N]
    [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    {q x : N} {r : ℝ} :
    x ∈ riemannianBall g q r ↔
      (let _ := metricSpaceOfMetric g
       TauCeti.WithMetric.toWithMetric g x ∈
         Metric.ball (TauCeti.WithMetric.toWithMetric g q) r) := by
  rw [mem_riemannianBall, riemannianDist_def]
  let _ := metricSpaceOfMetric g
  rw [Metric.mem_ball, dist_comm]

/-- `riemannianBall g q r` is open in `N`. -/
theorem isOpen_riemannianBall [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (q : N) (r : ℝ) : IsOpen (riemannianBall g q r) := by
  let _ := metricSpaceOfMetric g
  have heq : riemannianBall g q r =
      (TauCeti.WithMetric.toWithMetric g) ⁻¹'
        Metric.ball (TauCeti.WithMetric.toWithMetric g q) r := by
    ext x
    exact mem_riemannianBall_iff_mem_ball_withMetric g
  rw [heq]
  exact Metric.isOpen_ball.preimage (TauCeti.WithMetric.continuous_toWithMetric (g := g))

/-- The image of `riemannianBall g q r` under `toWithMetric g` is the metric ball in
`WithMetric g`. -/
theorem image_toWithMetric_riemannianBall [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (q : N) (r : ℝ) :
    TauCeti.WithMetric.toWithMetric g '' riemannianBall g q r =
      (let _ := metricSpaceOfMetric g
       Metric.ball (TauCeti.WithMetric.toWithMetric g q) r) := by
  let _ := metricSpaceOfMetric g
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_riemannianBall_iff_mem_ball_withMetric g).mp hx
  · intro hy
    refine ⟨y.ofWithMetric, ?_, TauCeti.WithMetric.toWithMetric_ofWithMetric g y⟩
    rw [mem_riemannianBall_iff_mem_ball_withMetric g, TauCeti.WithMetric.toWithMetric_ofWithMetric]
    exact hy

/-- Transport of tangent vector norms from `N` to `TauCeti.WithMetric g`. -/
theorem norm_mfderiv_toWithMetric [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (hg : RiemannianBundle.g = g.toRiemannianMetric)
    (x : N) (v : TangentSpace I x) :
    ‖mfderiv I I (TauCeti.WithMetric.toWithMetric g) x v‖ = ‖v‖ := by
  have hsq : ‖mfderiv I I (TauCeti.WithMetric.toWithMetric g) x v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, TauCeti.WithMetric.inner_def,
      TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    change (g.toRiemannianMetric.inner x) v v = (RiemannianBundle.g.inner x) v v
    rw [hg]
  nlinarith [norm_nonneg (mfderiv I I (TauCeti.WithMetric.toWithMetric g) x v), norm_nonneg v]

omit [FiniteDimensional ℝ E] in
/-- Transport of scalar differentials between `TauCeti.WithMetric g` and `N`. -/
theorem mvfderiv_comp_toWithMetric
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (u : TauCeti.WithMetric g → ℝ) (x : N) (v : TangentSpace I x) :
    mvfderiv I (u ∘ TauCeti.WithMetric.toWithMetric g) x v =
      mvfderiv I u (TauCeti.WithMetric.toWithMetric g x)
        (mfderiv I I (TauCeti.WithMetric.toWithMetric g) x v) := by
  have hu : u = (u ∘ TauCeti.WithMetric.toWithMetric g) ∘ TauCeti.WithMetric.ofWithMetric := by
    funext y
    simp [TauCeti.WithMetric.toWithMetric_ofWithMetric]
  have h := TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply (g := g)
    (u ∘ TauCeti.WithMetric.toWithMetric g) (TauCeti.WithMetric.toWithMetric g x)
    (mfderiv I I (TauCeti.WithMetric.toWithMetric g) x v)
  rw [← hu, TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric] at h
  exact h.symm

/-- Transport of gradient norm between `TauCeti.WithMetric g` and `N`. -/
theorem norm_mgradient_comp_toWithMetric [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (hg : RiemannianBundle.g = g.toRiemannianMetric)
    (u : TauCeti.WithMetric g → ℝ) (x : N) :
    ‖mgradient I (u ∘ TauCeti.WithMetric.toWithMetric g) x‖ =
      ‖mgradient I u (TauCeti.WithMetric.toWithMetric g x)‖ := by
  have hle₁ : ‖mgradient I (u ∘ TauCeti.WithMetric.toWithMetric g) x‖ ≤
      ‖mgradient I u (TauCeti.WithMetric.toWithMetric g x)‖ := by
    rw [norm_mgradient_eq_norm_mvfderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    rw [Real.norm_eq_abs, mvfderiv_comp_toWithMetric, ← inner_mgradient]
    calc
      |inner ℝ (mgradient I u (TauCeti.WithMetric.toWithMetric g x))
          (mfderiv I I (TauCeti.WithMetric.toWithMetric g) x v)|
          ≤ ‖mgradient I u (TauCeti.WithMetric.toWithMetric g x)‖ *
            ‖mfderiv I I (TauCeti.WithMetric.toWithMetric g) x v‖ := abs_real_inner_le_norm _ _
      _ = ‖mgradient I u (TauCeti.WithMetric.toWithMetric g x)‖ * ‖v‖ := by
          rw [norm_mfderiv_toWithMetric g hg x v]
  have hle₂ : ‖mgradient I u (TauCeti.WithMetric.toWithMetric g x)‖ ≤
      ‖mgradient I (u ∘ TauCeti.WithMetric.toWithMetric g) x‖ := by
    rw [norm_mgradient_eq_norm_mvfderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    set v' : TangentSpace I x :=
      mfderiv I I TauCeti.WithMetric.ofWithMetric (TauCeti.WithMetric.toWithMetric g x) v
    have hv : mfderiv I I (TauCeti.WithMetric.toWithMetric g) x v' = v :=
      TauCeti.WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric (g := g)
        (TauCeti.WithMetric.toWithMetric g x) v
    rw [Real.norm_eq_abs]
    calc
      |mvfderiv I u (TauCeti.WithMetric.toWithMetric g x) v|
          = |inner ℝ (mgradient I (u ∘ TauCeti.WithMetric.toWithMetric g) x) v'| := by
        rw [← hv, ← mvfderiv_comp_toWithMetric, ← inner_mgradient]
      _ ≤ ‖mgradient I (u ∘ TauCeti.WithMetric.toWithMetric g) x‖ * ‖v'‖ :=
        abs_real_inner_le_norm _ _
      _ = ‖mgradient I (u ∘ TauCeti.WithMetric.toWithMetric g) x‖ * ‖v‖ := by
        rw [← norm_mfderiv_toWithMetric g hg x v', hv]
  exact le_antisymm hle₁ hle₂

/-- Transport of the scalar Hessian between `TauCeti.WithMetric g` and `N`. -/
theorem hessian_comp_toWithMetric [inst : RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : N ↦ TangentSpace I x)]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (hg : RiemannianBundle.g = g.toRiemannianMetric)
    {u : TauCeti.WithMetric g → ℝ} {x : N}
    (hu : ContMDiffAt I 𝓘(ℝ) 2 u (TauCeti.WithMetric.toWithMetric g x))
    (v w : TangentSpace I x) :
    hessian I (u ∘ TauCeti.WithMetric.toWithMetric g) x v w =
      hessian I u (TauCeti.WithMetric.toWithMetric g x)
        (mfderiv I I (TauCeti.WithMetric.toWithMetric g) x v)
        (mfderiv I I (TauCeti.WithMetric.toWithMetric g) x w) := by
  obtain ⟨_⟩ := inst
  subst hg
  have hcomp : ContMDiffAt I 𝓘(ℝ) 2 (u ∘ TauCeti.WithMetric.toWithMetric g) x :=
    hu.comp x (TauCeti.WithMetric.contMDiff_toWithMetric (g := g) (k := 2)).contMDiffAt
  have htr := TauCeti.WithMetric.hessian_comp_ofWithMetric (g := g) (hn := by simp) hcomp v w
  have heq : (u ∘ TauCeti.WithMetric.toWithMetric g) ∘ TauCeti.WithMetric.ofWithMetric = u := by
    funext y
    simp [TauCeti.WithMetric.toWithMetric_ofWithMetric]
  rw [heq] at htr
  exact htr.symm

/-- **Lemma 4.1 (`lem:needle`) transported to `(N, g)` via `TauCeti.WithMetric g`.**
This version applies directly to any smooth metric `g` on a compact preconnected Hausdorff
boundaryless manifold `N` (such as `(M, g0)` in Section 5) using the intrinsic geodesic distance
`riemannianDist g` and intrinsic geodesic balls `riemannianBall g`. -/
theorem lem_needle_ofMetric [I.Boundaryless] [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : N ↦ TangentSpace I x)]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (hg : RiemannianBundle.g = g.toRiemannianMetric)
    (q : N) :
    ∃ R_star > 0, ∃ c_star > 0, ∃ C_star > (1 : ℝ),
      ∀ {σ R : ℝ}, 0 < σ → σ ≤ 1 → 0 < R → R ≤ R_star →
        ∃ w : N → ℝ,
          ContMDiff I 𝓘(ℝ) ∞ w ∧
          (∀ x, x ∉ riemannianBall g q R → w x = 0) ∧
          (∃ s < R, ∀ x, s < riemannianDist g q x → w x = 0) ∧
          (∀ x (v : TangentSpace I x),
            -C_star * ‖v‖ ^ 2 ≤ hessian I w x v v ∧
              hessian I w x v v ≤ σ * ‖v‖ ^ 2) ∧
          (∃ ρ, c_star * σ * R ≤ ρ ∧ ρ < R ∧
            ∀ x ∈ riemannianBall g q ρ, ∀ v : TangentSpace I x,
              hessian I w x v v ≤ -3 * ‖v‖ ^ 2) ∧
          (∀ x, ‖mgradient I w x‖ ≤ C_star * σ * R) ∧
          (∀ x (v : TangentSpace I x), |mvfderiv I w x v| ≤ C_star * σ * R * ‖v‖) ∧
          (∀ x, 0 ≤ w x ∧ w x ≤ C_star * σ * R ^ 2) := by
  let _ := metricSpaceOfMetric g
  have _ := isRiemannianManifold_ofMetric g
  obtain ⟨R_star, hR_star, c_star, hc_star, C_star, hC_star, hneedle⟩ :=
    lem_needle (I := I) (N := TauCeti.WithMetric g) (TauCeti.WithMetric.toWithMetric g q)
  refine ⟨R_star, hR_star, c_star, hc_star, C_star, hC_star, fun hσ0 hσ1 hR0 hRR ↦ ?_⟩
  obtain ⟨wMetric, hwMetric, hout, hnbhd, hhess, ⟨ρ, hρ_ge, hρ_lt, hcore⟩, hgrad, hderiv, hrange⟩ :=
    hneedle hσ0 hσ1 hR0 hRR
  refine ⟨wMetric ∘ TauCeti.WithMetric.toWithMetric g,
    hwMetric.comp (TauCeti.WithMetric.contMDiff_toWithMetric (g := g)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hout (TauCeti.WithMetric.toWithMetric g x)
      (fun hmem ↦ hx ((mem_riemannianBall_iff_mem_ball_withMetric g).mpr hmem))
  · obtain ⟨s, hsR, hs⟩ := hnbhd
    refine ⟨s, hsR, fun x hx ↦ ?_⟩
    rw [riemannianDist_def] at hx
    exact hs (TauCeti.WithMetric.toWithMetric g x) hx
  · intro x v
    have hwMetric2 : ContMDiffAt I 𝓘(ℝ) 2 wMetric (TauCeti.WithMetric.toWithMetric g x) :=
      (hwMetric.of_le (by simp)).contMDiffAt
    rw [hessian_comp_toWithMetric g hg hwMetric2 v v]
    have hbd := hhess (TauCeti.WithMetric.toWithMetric g x)
      (mfderiv I I (TauCeti.WithMetric.toWithMetric g) x v)
    rw [norm_mfderiv_toWithMetric g hg x v] at hbd
    exact hbd
  · refine ⟨ρ, hρ_ge, hρ_lt, fun x hx v ↦ ?_⟩
    have hwMetric2 : ContMDiffAt I 𝓘(ℝ) 2 wMetric (TauCeti.WithMetric.toWithMetric g x) :=
      (hwMetric.of_le (by simp)).contMDiffAt
    rw [hessian_comp_toWithMetric g hg hwMetric2 v v]
    have hbd := hcore (TauCeti.WithMetric.toWithMetric g x)
      ((mem_riemannianBall_iff_mem_ball_withMetric g).mp hx)
      (mfderiv I I (TauCeti.WithMetric.toWithMetric g) x v)
    rw [norm_mfderiv_toWithMetric g hg x v] at hbd
    exact hbd
  · intro x
    rw [norm_mgradient_comp_toWithMetric g hg wMetric x]
    exact hgrad (TauCeti.WithMetric.toWithMetric g x)
  · intro x v
    rw [mvfderiv_comp_toWithMetric g wMetric x v]
    have hbd := hderiv (TauCeti.WithMetric.toWithMetric g x)
      (mfderiv I I (TauCeti.WithMetric.toWithMetric g) x v)
    rw [norm_mfderiv_toWithMetric g hg x v] at hbd
    exact hbd
  · intro x
    exact hrange (TauCeti.WithMetric.toWithMetric g x)

end WithMetricNeedle

end Papers.arxiv_2608_20888
