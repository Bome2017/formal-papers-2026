module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent P. Grande, Marina Meila, "Selecting
   Interpretable Circular Coordinates from Data", arXiv:2607.08230v1,
   https://arxiv.org/abs/2607.08230. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.ConjugateIndex
public import Papers.arxiv_2607_08230.SphereAverage
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Short-Range Geodesic Integrals and Normal-Coordinate Integration

This module develops the Riemannian normal-coordinate integration machinery underlying the
continuum convergence proof for the density-corrected cochain inner product on smooth compact
boundaryless Riemannian manifolds:

* **Part 1 (`injBall`, `geodesicIntegral`)**: normal-domain properties of the injectivity ball,
  short-range geodesic path integrals $\alpha(x, y)$ of smooth $1$-forms, radial and unit-speed
  representations, skew-symmetry $\alpha(y, x) = -\alpha(x, y)$, continuity on pairs below the
  injectivity radius, joint measurability, and uniform Lipschitz-in-distance bounds.
* **Part 2 (`normalExp`, `normalJacobian`)**: normal-coordinate parametrization and Riemannian
  Jacobian with respect to an orthonormal tangent basis, basis-independence, and Bochner integral
  change-of-variables formulas over geodesic balls and short-range radial kernels.

Uniform normal-coordinate Taylor expansions across $(x, b)$ are proved in the companion module
`Papers.arxiv_2607_08230.NormalTaylor`.

## Source correspondence

Formalized from `arXiv:2607.08230v1`, `circular-convergence.tex` (lines 10–25, 79–107, 213–221).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_08230

open Bundle Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

/-! ### 1. Injectivity Ball and Short-Range Geodesic Integrals -/

section GeodesicIntegral

private theorem exists_pos_ofReal_between {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hab : a < b) :
    ∃ r : ℝ, 0 < r ∧ a < ENNReal.ofReal r ∧ ENNReal.ofReal r < b := by
  by_cases hb : b = ⊤
  · have hr_pos : 0 < a.toReal + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
    refine ⟨a.toReal + 1, hr_pos, ?_, hb ▸ ENNReal.ofReal_lt_top⟩
    conv_lhs => rw [← ENNReal.ofReal_toReal ha]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (lt_add_one a.toReal)
  · have hlt : a.toReal < b.toReal := (ENNReal.toReal_lt_toReal ha hb).mpr hab
    have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    have hb_pos : 0 < b.toReal := lt_of_le_of_lt ha0 hlt
    have hr_pos : 0 < (a.toReal + b.toReal) / 2 := by linarith
    refine ⟨(a.toReal + b.toReal) / 2, hr_pos, ?_, ?_⟩
    · conv_lhs => rw [← ENNReal.ofReal_toReal ha]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith)
    · conv_rhs => rw [← ENNReal.ofReal_toReal hb]
      exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr (by linarith)

section InjBallDefs

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]

/-- Open ball of radius `TauCeti.Manifold.injectivityRadius I M` in `TangentSpace I x`. -/
noncomputable def injBall (I : ModelWithCorners ℝ E H) (M : Type*) [MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (x : M) :
    Set (TangentSpace I x) :=
  {v | ‖v‖ₑ < TauCeti.Manifold.injectivityRadius I M}

/-- Definitional formula for `injBall`. -/
theorem injBall_def (I : ModelWithCorners ℝ E H) (M : Type*) [MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (x : M) :
    injBall I M x = {v | ‖v‖ₑ < TauCeti.Manifold.injectivityRadius I M} := by
  rfl

/-- Membership in `injBall` means extended norm strictly below `injectivityRadius`. -/
@[simp]
theorem mem_injBall {I : ModelWithCorners ℝ E H} {M : Type*} [MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {x : M}
    {v : TangentSpace I x} :
    v ∈ injBall I M x ↔ ‖v‖ₑ < TauCeti.Manifold.injectivityRadius I M := by
  rfl

/-- Short-range geodesic integral $\alpha(x, y)$ of a smooth $1$-form along the unique minimizing
geodesic from $x$ to $y$ when $d_{\mathcal{M}}(x, y) < \mathrm{inj}(\mathcal{M})$, and $0$
otherwise. -/
noncomputable def geodesicIntegral (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (α : TauCeti.SmoothForm I M ℝ 1) (x y : M) : ℝ :=
  if edist x y < TauCeti.Manifold.injectivityRadius I M then
    TauCeti.pathIntegral α.1
      (fun s : ℝ ↦ TauCeti.Manifold.riemannianExp I M x
        (s • TauCeti.Manifold.riemannianLog I M x (injBall I M x) y)) 0 1
  else 0

/-- Definitional formula for `geodesicIntegral`. -/
theorem geodesicIntegral_def (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (α : TauCeti.SmoothForm I M ℝ 1) (x y : M) :
    geodesicIntegral I α x y =
      if edist x y < TauCeti.Manifold.injectivityRadius I M then
        TauCeti.pathIntegral α.1
          (fun s : ℝ ↦ TauCeti.Manifold.riemannianExp I M x
            (s • TauCeti.Manifold.riemannianLog I M x (injBall I M x) y)) 0 1
      else 0 := by
  rfl

/-- Smooth integrand $(s, (x, v)) \mapsto \alpha_{\exp_x(s v)}((D\exp_x)_{s v}(v))$ of the radial
geodesic integral on $\mathbb{R} \times T\mathcal{M}$. -/
noncomputable def geodesicIntegrand (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (α : TauCeti.SmoothForm I M ℝ 1) (p : ℝ × TangentBundle I M) : ℝ :=
  α.1 (TauCeti.Manifold.riemannianExp I M p.2.proj (p.1 • p.2.2))
    (fun _ ↦ mfderiv 𝓘(ℝ, TangentSpace I p.2.proj) I
      (TauCeti.Manifold.riemannianExp I M p.2.proj) (p.1 • p.2.2) p.2.2)

/-- Definitional formula for `geodesicIntegrand`. -/
theorem geodesicIntegrand_def (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (α : TauCeti.SmoothForm I M ℝ 1) (p : ℝ × TangentBundle I M) :
    geodesicIntegrand I α p =
      α.1 (TauCeti.Manifold.riemannianExp I M p.2.proj (p.1 • p.2.2))
        (fun _ ↦ mfderiv 𝓘(ℝ, TangentSpace I p.2.proj) I
          (TauCeti.Manifold.riemannianExp I M p.2.proj) (p.1 • p.2.2) p.2.2) := by
  rfl

end InjBallDefs

section CompactNormalProps

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Every open tangent ball of radius `0 < r` below `injectivityRadius` is a normal domain. -/
theorem isNormalDomain_ball_of_lt_injectivityRadius (x : M) {r : ℝ} (hr : 0 < r)
    (hlt : ENNReal.ofReal r < TauCeti.Manifold.injectivityRadius I M) :
    TauCeti.Manifold.IsNormalDomain I M x (Metric.ball 0 r) :=
  TauCeti.Manifold.isNormalDomain_ball_of_lt_injectivityRadiusAt hr
    (hlt.trans_le (TauCeti.Manifold.injectivityRadius_le_injectivityRadiusAt x))

/-- The full injectivity ball `injBall I M x` is a normal domain at `x`. -/
theorem isNormalDomain_injBall (x : M) :
    TauCeti.Manifold.IsNormalDomain I M x (injBall I M x) := by
  have hinj_pos : 0 < TauCeti.Manifold.injectivityRadius I M :=
    TauCeti.Manifold.injectivityRadius_pos_of_compactSpace (I := I) (M := M)
  have heball : injBall I M x = Metric.eball 0 (TauCeti.Manifold.injectivityRadius I M) := by
    ext v; simp [Metric.mem_eball, edist_zero_right]
  have hexp_univ : TauCeti.Manifold.expDomain I M x = univ :=
    TauCeti.Manifold.expDomain_eq_univ_of_compactSpace x
  refine ⟨heball ▸ Metric.isOpen_eball, by simpa using hinj_pos, ?_, hexp_univ ▸ subset_univ _,
    ?_, ?_⟩
  · intro v hv a b _ hb hab
    rw [mem_injBall] at hv ⊢
    have hb_le : b ≤ 1 := by linarith
    calc ‖a • (0 : TangentSpace I x) + b • v‖ₑ
        = ENNReal.ofReal b * ‖v‖ₑ := by
          rw [smul_zero, zero_add, eNorm_smul, Real.eNorm_eq_ofReal hb]
      _ ≤ 1 * ‖v‖ₑ := by gcongr; exact ENNReal.ofReal_le_one.mpr hb_le
      _ < TauCeti.Manifold.injectivityRadius I M := by rwa [one_mul]
  · intro u hu v hv huv
    obtain ⟨r, hr, hlt_r, hr_inj⟩ := exists_pos_ofReal_between
      (max_lt_iff.mpr ⟨eNorm_lt_top, eNorm_lt_top⟩).ne (max_lt hu hv)
    have hu_r : u ∈ Metric.ball 0 r := by
      rw [mem_ball_zero_iff, ← ENNReal.ofReal_lt_ofReal_iff hr, ofReal_norm]
      exact (le_max_left _ _).trans_lt hlt_r
    have hv_r : v ∈ Metric.ball 0 r := by
      rw [mem_ball_zero_iff, ← ENNReal.ofReal_lt_ofReal_iff hr, ofReal_norm]
      exact (le_max_right _ _).trans_lt hlt_r
    exact (isNormalDomain_ball_of_lt_injectivityRadius x hr hr_inj).injOn hu_r hv_r huv
  · rintro ⟨v, hv⟩
    obtain ⟨r, hr, hlt_r, hr_inj⟩ := exists_pos_ofReal_between eNorm_ne_top hv
    have hv_r : v ∈ Metric.ball 0 r := by
      rw [mem_ball_zero_iff, ← ENNReal.ofReal_lt_ofReal_iff hr, ofReal_norm]
      exact hlt_r
    exact (isNormalDomain_ball_of_lt_injectivityRadius x hr hr_inj).isLocalDiffeomorphOn ⟨v, hv_r⟩

/-- On `injBall I M x`, the exponential map preserves extended distance to `x`. -/
theorem edist_riemannianExp_injBall {x : M} {v : TangentSpace I x} (hv : v ∈ injBall I M x) :
    edist x (TauCeti.Manifold.riemannianExp I M x v) = ‖v‖ₑ := by
  obtain ⟨r, hr, hlt_r, hr_inj⟩ := exists_pos_ofReal_between eNorm_ne_top hv
  have hv_r : v ∈ Metric.ball 0 r := by
    rw [mem_ball_zero_iff, ← ENNReal.ofReal_lt_ofReal_iff hr, ofReal_norm]
    exact hlt_r
  exact (isNormalDomain_ball_of_lt_injectivityRadius x hr hr_inj).edist_riemannianExp_eq_of_mem_ball
    Subset.rfl hv_r

/-- On `injBall I M x`, the exponential map preserves metric distance to `x`. -/
theorem dist_riemannianExp_injBall {x : M} {v : TangentSpace I x} (hv : v ∈ injBall I M x) :
    dist x (TauCeti.Manifold.riemannianExp I M x v) = ‖v‖ := by
  rw [dist_edist, edist_riemannianExp_injBall hv, toReal_eNorm]

/-- The exponential image of `injBall I M x` is the open metric ball of radius
`injectivityRadius I M` around `x`. -/
theorem image_riemannianExp_injBall (x : M) :
    TauCeti.Manifold.riemannianExp I M x '' injBall I M x =
      {y : M | edist x y < TauCeti.Manifold.injectivityRadius I M} := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa [edist_riemannianExp_injBall hv] using hv
  · intro hy
    obtain ⟨r, hr, hlt_r, hr_inj⟩ := exists_pos_ofReal_between (edist_ne_top x y) hy
    have hy_eball : y ∈ Metric.eball x (ENNReal.ofReal r) := by
      rw [Metric.mem_eball, edist_comm]; exact hlt_r
    rw [← (isNormalDomain_ball_of_lt_injectivityRadius x hr hr_inj).image_riemannianExp_ball
      Subset.rfl] at hy_eball
    rcases hy_eball with ⟨v, hv_r, rfl⟩
    refine ⟨v, ?_, rfl⟩
    rw [mem_injBall, ← ofReal_norm]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (mem_ball_zero_iff.mp hv_r)).trans hr_inj

/-- `riemannianLog` on `injBall I M x` left-inverts `riemannianExp` for `v ∈ injBall I M x`. -/
@[simp]
theorem riemannianLog_riemannianExp_injBall {x : M} {v : TangentSpace I x}
    (hv : v ∈ injBall I M x) :
    TauCeti.Manifold.riemannianLog I M x (injBall I M x)
      (TauCeti.Manifold.riemannianExp I M x v) = v :=
  (isNormalDomain_injBall x).riemannianLog_riemannianExp hv

/-- `riemannianExp` right-inverts `riemannianLog` on `injBall I M x` whenever
`edist x y < injectivityRadius I M`. -/
@[simp]
theorem riemannianExp_riemannianLog_injBall {x y : M}
    (hy : edist x y < TauCeti.Manifold.injectivityRadius I M) :
    TauCeti.Manifold.riemannianExp I M x
      (TauCeti.Manifold.riemannianLog I M x (injBall I M x) y) = y :=
  TauCeti.Manifold.riemannianExp_riemannianLog (by rwa [image_riemannianExp_injBall])

/-- For `edist x y < injectivityRadius I M`, `riemannianLog` lies in `injBall I M x`. -/
theorem riemannianLog_injBall_mem {x y : M}
    (hy : edist x y < TauCeti.Manifold.injectivityRadius I M) :
    TauCeti.Manifold.riemannianLog I M x (injBall I M x) y ∈ injBall I M x :=
  TauCeti.Manifold.riemannianLog_mem (by rwa [image_riemannianExp_injBall])

/-- The norm of `riemannianLog I M x (injBall I M x) y` equals `dist x y` below the injectivity
radius. -/
theorem norm_riemannianLog_injBall {x y : M}
    (hy : edist x y < TauCeti.Manifold.injectivityRadius I M) :
    ‖TauCeti.Manifold.riemannianLog I M x (injBall I M x) y‖ = dist x y := by
  have hmem := riemannianLog_injBall_mem hy
  conv_rhs => rw [← riemannianExp_riemannianLog_injBall hy, dist_riemannianExp_injBall hmem]

/-- Radial exponential formula for `geodesicIntegral` (`circular-convergence.tex`,
eq. `eq:Fxalpha`). -/
theorem geodesicIntegral_riemannianExp (α : TauCeti.SmoothForm I M ℝ 1) {x : M}
    {v : TangentSpace I x} (hv : v ∈ injBall I M x) :
    geodesicIntegral I α x (TauCeti.Manifold.riemannianExp I M x v) =
      ∫ s in (0 : ℝ)..1,
        α.1 (TauCeti.Manifold.riemannianExp I M x (s • v))
          (fun _ ↦ mfderiv 𝓘(ℝ, TangentSpace I x) I (TauCeti.Manifold.riemannianExp I M x)
            (s • v) v) := by
  have hed : edist x (TauCeti.Manifold.riemannianExp I M x v) <
      TauCeti.Manifold.injectivityRadius I M := by
    rwa [edist_riemannianExp_injBall hv]
  rw [geodesicIntegral_def]
  simp only [hed, ↓reduceIte, riemannianLog_riemannianExp_injBall hv, TauCeti.pathIntegral_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  congr 1
  funext _
  exact TauCeti.Manifold.curveVelocity_riemannianExp_smul
    (by simp [TauCeti.Manifold.expDomain_eq_univ_of_compactSpace])

omit [IsRiemannianManifold I M] in
private theorem contMDiff_riemannianExp_smul_curve (x : M) (v : TangentSpace I x) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun s : ℝ ↦ TauCeti.Manifold.riemannianExp I M x (s • v)) := by
  have hexp : ContMDiff 𝓘(ℝ, TangentSpace I x) I ∞ (TauCeti.Manifold.riemannianExp I M x) := by
    rw [← contMDiffOn_univ, ← TauCeti.Manifold.expDomain_eq_univ_of_compactSpace (I := I) x]
    exact TauCeti.Manifold.contMDiffOn_riemannianExp x
  exact hexp.comp (contDiff_id.smul contDiff_const).contMDiff

omit [IsRiemannianManifold I M] in
/-- Unit-speed geodesic integral representation of `geodesicIntegral` (`circular-convergence.tex`,
line 16). -/
theorem geodesicIntegral_unitSpeed (α : TauCeti.SmoothForm I M ℝ 1) {x y : M}
    (hpos : 0 < dist x y) (hy : edist x y < TauCeti.Manifold.injectivityRadius I M) :
    geodesicIntegral I α x y =
      TauCeti.pathIntegral α.1
        (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp I M x
          ((t / dist x y) • TauCeti.Manifold.riemannianLog I M x (injBall I M x) y))
        0 (dist x y) := by
  rw [geodesicIntegral_def]
  simp only [hy, ↓reduceIte]
  let ξ := TauCeti.Manifold.riemannianLog I M x (injBall I M x) y
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun s : ℝ ↦ TauCeti.Manifold.riemannianExp I M x (s • ξ)) :=
    (contMDiff_riemannianExp_smul_curve x ξ).of_le (by simp)
  have hα0 : TauCeti.IsSmoothForm I 0 α.1 := by
    rw [TauCeti.isSmoothForm_def]
    exact ((TauCeti.isSmoothForm_def ∞ α.1).mp α.isSmoothForm).of_le bot_le
  have hcomp := TauCeti.pathIntegral_comp_mul_add hα0 hγ (dist x y)⁻¹ 0 0 (dist x y)
  simp only [mul_zero, add_zero, inv_mul_cancel₀ hpos.ne', inv_mul_eq_div] at hcomp
  exact hcomp.symm

/-- `geodesicIntegral` vanishes on the diagonal `y = x`. -/
@[simp]
theorem geodesicIntegral_self (α : TauCeti.SmoothForm I M ℝ 1) (x : M) :
    geodesicIntegral I α x x = 0 := by
  rw [geodesicIntegral_def]
  split_ifs with h
  · simp_rw [(isNormalDomain_injBall x).riemannianLog_self, smul_zero,
      TauCeti.Manifold.riemannianExp_zero]
    exact TauCeti.pathIntegral_const_curve α.1 x 0 1
  · rfl

private theorem geodesicIntegral_eq_of_riemannianExp (α : TauCeti.SmoothForm I M ℝ 1) {p q : M}
    {w : TangentSpace I p} (hw : w ∈ injBall I M p)
    (hq : TauCeti.Manifold.riemannianExp I M p w = q) :
    geodesicIntegral I α p q =
      TauCeti.pathIntegral α.1
        (fun s : ℝ ↦ TauCeti.Manifold.riemannianExp I M p (s • w)) 0 1 := by
  subst hq
  have hed : edist p (TauCeti.Manifold.riemannianExp I M p w) <
      TauCeti.Manifold.injectivityRadius I M := by
    rwa [edist_riemannianExp_injBall hw]
  rw [geodesicIntegral_def]
  simp only [hed, ↓reduceIte, riemannianLog_riemannianExp_injBall hw]

/-- Skew-symmetry of `geodesicIntegral` under reversing endpoints (`circular-convergence.tex`,
line 22). -/
theorem geodesicIntegral_symm (α : TauCeti.SmoothForm I M ℝ 1) (x y : M) :
    geodesicIntegral I α y x = -geodesicIntegral I α x y := by
  by_cases hxy : edist x y < TauCeti.Manifold.injectivityRadius I M
  · let ξ := TauCeti.Manifold.riemannianLog I M x (injBall I M x) y
    have hξ_mem : ξ ∈ injBall I M x := riemannianLog_injBall_mem hxy
    let γ : ℝ → M := TauCeti.Manifold.maximalGeodesic I M x ξ
    have hγ_exp : ∀ s : ℝ, TauCeti.Manifold.riemannianExp I M x (s • ξ) = γ s :=
      TauCeti.Manifold.riemannianExp_smul x ξ
    have hγ_from := TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace
      (I := I) x ξ
    have hγ_geo : TauCeti.Manifold.IsGeodesicCurve I γ :=
      TauCeti.Manifold.isGeodesicCurveOn_univ.mp hγ_from.isGeodesicCurveOn
    let φ : ℝ → ℝ := fun s ↦ (-1 : ℝ) * s + 1
    let δ : ℝ → M := γ ∘ φ
    have hδ_geo : TauCeti.Manifold.IsGeodesicCurve I δ := hγ_geo.comp_affine (-1) 1
    have hδ_on : TauCeti.Manifold.IsGeodesicCurveOn I δ univ :=
      TauCeti.Manifold.isGeodesicCurveOn_univ.mpr hδ_geo
    let y' : M := δ 0
    let η : TangentSpace I y' := TauCeti.Manifold.curveVelocityWithin I δ univ 0
    have hδ_from : TauCeti.Manifold.IsGeodesicCurveOnFrom I δ univ y' η :=
      hδ_on.isGeodesicCurveOnFrom (mem_univ 0)
    have hgeo_int : TauCeti.Manifold.geodesicInterval I M y' η = univ :=
      eq_univ_of_forall fun t ↦ TauCeti.Manifold.mem_geodesicInterval_iff_smul_mem_expDomain.mpr
        (by simp [TauCeti.Manifold.expDomain_eq_univ_of_compactSpace])
    have hmax_eq : EqOn (TauCeti.Manifold.maximalGeodesic I M y' η) δ univ :=
      hδ_from.eqOn_maximalGeodesic_of_subset isPreconnected_univ (by simp [hgeo_int])
    have hexp_η : ∀ s : ℝ, TauCeti.Manifold.riemannianExp I M y' (s • η) = γ (1 - s) := fun s ↦ by
      rw [TauCeti.Manifold.riemannianExp_smul, hmax_eq (mem_univ s)]
      dsimp [δ, φ]
      ring_nf
    have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
      simpa [funext hγ_exp] using contMDiff_riemannianExp_smul_curve x ξ
    have hη_vel : η = (-1 : ℝ) • TauCeti.Manifold.curveVelocity I γ (φ 0) := by
      dsimp [η]
      rw [TauCeti.Manifold.curveVelocityWithin_univ]
      refine TauCeti.Manifold.curveVelocity_comp ?_
        (hγ_smooth.contMDiffAt.mdifferentiableAt (by simp))
      convert ((hasDerivAt_id' (0 : ℝ)).const_mul (-1 : ℝ)).add_const (1 : ℝ) using 1
      ring
    have hnorm_γφ0 : ‖TauCeti.Manifold.curveVelocity I γ (φ 0)‖ = ‖ξ‖ := by
      have hφ0_mem : φ 0 ∈ TauCeti.Manifold.geodesicInterval I M x ξ :=
        TauCeti.Manifold.mem_geodesicInterval_iff_smul_mem_expDomain.mpr
          (by simp [TauCeti.Manifold.expDomain_eq_univ_of_compactSpace])
      have hinn := TauCeti.Manifold.inner_curveVelocity_maximalGeodesic_self (I := I) hφ0_mem
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinn
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hinn
    have hη_norm : ‖η‖ = ‖ξ‖ := by
      rw [hη_vel, norm_smul, Real.norm_of_nonpos (by norm_num), neg_neg, one_mul, hnorm_γφ0]
    have hη_mem : η ∈ injBall I M y' := by
      rw [mem_injBall, ← ofReal_norm, hη_norm, ofReal_norm]
      exact hξ_mem
    have hy' : y' = y := by
      dsimp [y', δ, φ]
      have h1 : (-1 : ℝ) * 0 + 1 = 1 := by ring
      rw [h1, ← hγ_exp 1, one_smul, riemannianExp_riemannianLog_injBall hxy]
    have hx_eq : TauCeti.Manifold.riemannianExp I M y' η = x := by
      simpa using (hexp_η 1).trans (by rw [sub_self, ← hγ_exp 0, zero_smul,
        TauCeti.Manifold.riemannianExp_zero])
    have hα0 : TauCeti.IsSmoothForm I 0 α.1 := by
      rw [TauCeti.isSmoothForm_def]
      exact ((TauCeti.isSmoothForm_def ∞ α.1).mp α.isSmoothForm).of_le bot_le
    conv_lhs => rw [← hy']
    rw [geodesicIntegral_eq_of_riemannianExp α hη_mem hx_eq]
    simp_rw [hexp_η]
    rw [TauCeti.pathIntegral_comp_sub_left hα0 (hγ_smooth.of_le (by simp)) 1 0 1,
      sub_self, sub_zero, geodesicIntegral_def]
    simp only [hxy, ↓reduceIte]
    have hcurve_eq :
        (fun s : ℝ ↦ TauCeti.Manifold.riemannianExp I M x
          (s • TauCeti.Manifold.riemannianLog I M x (injBall I M x) y)) = γ :=
      funext hγ_exp
    rw [hcurve_eq]
  · have hyx : ¬ edist y x < TauCeti.Manifold.injectivityRadius I M := by rwa [edist_comm]
    rw [geodesicIntegral_def, geodesicIntegral_def]
    simp only [hyx, hxy, ↓reduceIte, neg_zero]

/-! #### Smoothness on `TangentBundle`, Continuity, Measurability, and Distance Bound -/

omit [IsRiemannianManifold I M] in
private theorem contMDiff_riemannianExp_tangentBundle_univ :
    ContMDiff I.tangent I ∞
      (fun z : TangentBundle I M ↦ TauCeti.Manifold.riemannianExp I M z.proj z.2) := by
  rw [← contMDiffOn_univ]
  have huniv : {z : TangentBundle I M | z.2 ∈ TauCeti.Manifold.expDomain I M z.proj} = univ :=
    eq_univ_of_forall fun z ↦ by simp [TauCeti.Manifold.expDomain_eq_univ_of_compactSpace]
  rw [← huniv]
  exact TauCeti.Manifold.contMDiffOn_riemannianExp_tangentBundle

omit [IsRiemannianManifold I M] in
/-- `geodesicIntegrand I α` is jointly $C^\infty$ on $\mathbb{R} \times T\mathcal{M}$. -/
theorem contMDiff_geodesicIntegrand (α : TauCeti.SmoothForm I M ℝ 1) :
    ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) ∞ (geodesicIntegrand I α) := by
  let G : ℝ × TangentBundle I M → M :=
    fun p ↦ TauCeti.Manifold.riemannianExp I M p.2.proj (p.1 • p.2.2)
  have hsmul : ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) I.tangent ∞
      (fun p : ℝ × TangentBundle I M ↦ (⟨p.2.proj, p.1 • p.2.2⟩ : TangentBundle I M)) :=
    ContMDiff.smul_totalSpace contMDiff_fst contMDiff_snd
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) I ∞ G :=
    contMDiff_riemannianExp_tangentBundle_univ.comp hsmul
  let β := TauCeti.SmoothForm.mpullback G hG α
  let W : (p : ℝ × TangentBundle I M) → TangentSpace (𝓘(ℝ, ℝ).prod I.tangent) p :=
    fun p ↦ ((1 : ℝ), (0 : TangentSpace I.tangent p.2))
  have hW : ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) (𝓘(ℝ, ℝ).prod I.tangent).tangent ∞
      (fun p ↦ (⟨p, W p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I.tangent) (ℝ × TangentBundle I M))) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ).tangent ∞
        (fun p : ℝ × TangentBundle I M ↦ (⟨p.1, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
      intro p₀
      rw [Bundle.contMDiffAt_totalSpace_iff]
      exact ⟨contMDiff_fst.contMDiffAt, by simp [contMDiffAt_const]⟩
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) I.tangent.tangent ∞
        (fun p : ℝ × TangentBundle I M ↦
          (⟨p.2, (0 : TangentSpace I.tangent p.2)⟩ :
            TangentBundle I.tangent (TangentBundle I M))) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace I.tangent)).comp contMDiff_snd
    exact contMDiff_equivTangentBundleProd_symm.comp (h1.prodMk h2)
  have heval_tot := ContMDiff.clm_bundle_apply (TauCeti.SmoothForm.degreeOneEquiv β).contMDiff hW
  have heval : ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) ∞
      (fun p ↦ (TauCeti.SmoothForm.degreeOneEquiv β) p (W p)) := by
    intro p₀
    exact (Bundle.contMDiffAt_totalSpace_iff.mp (heval_tot p₀)).2
  have hfun : geodesicIntegrand I α = fun p ↦ (TauCeti.SmoothForm.degreeOneEquiv β) p (W p) := by
    funext ⟨s, z⟩
    dsimp only [geodesicIntegrand]
    rw [TauCeti.SmoothForm.degreeOneEquiv_apply_apply, TauCeti.SmoothForm.mpullback_apply]
    congr 1
    funext _
    have hinj : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I.tangent) (fun t : ℝ ↦ (t, z)) s
        ((ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) s)).prod 0) :=
      (hasMFDerivAt_id s).prodMk (hasMFDerivAt_const z s)
    have hG_at : MDifferentiableAt (𝓘(ℝ, ℝ).prod I.tangent) I G (s, z) :=
      hG.contMDiffAt.mdifferentiableAt (by simp)
    have hcomp := (hG_at.hasMFDerivAt.comp s hinj).mfderiv
    have happ : mfderiv 𝓘(ℝ, ℝ) I (G ∘ fun t : ℝ ↦ (t, z)) s (1 : ℝ) =
        mfderiv (𝓘(ℝ, ℝ).prod I.tangent) I G (s, z) (W (s, z)) :=
      congrArg (fun L ↦ L (1 : TangentSpace 𝓘(ℝ, ℝ) s)) hcomp
    have hvel := TauCeti.Manifold.curveVelocity_riemannianExp_smul (p := z.proj) (v := z.2) (t := s)
      (by simp [TauCeti.Manifold.expDomain_eq_univ_of_compactSpace])
    rw [TauCeti.Manifold.curveVelocity_apply] at hvel
    exact hvel.symm.trans happ
  rwa [hfun]

private theorem continuousOn_riemannianLog_totalSpace {r : ℝ} (_hr : 0 < r)
    (hr_inj : ENNReal.ofReal r < TauCeti.Manifold.injectivityRadius I M) :
    ContinuousOn
      (fun p : M × M ↦
        (⟨p.1, TauCeti.Manifold.riemannianLog I M p.1 (injBall I M p.1) p.2⟩ : TangentBundle I M))
      {p : M × M | dist p.1 p.2 ≤ r} := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨R, hR_pos, hrR, hR_inj⟩ :=
    exists_pos_ofReal_between ENNReal.ofReal_ne_top hr_inj
  have hrltR : r < R := (ENNReal.ofReal_lt_ofReal_iff hR_pos).mp hrR
  let K : Set (TangentBundle I M) := {z | ‖z.2‖ ≤ r}
  have hK_eq : K = {z : TangentBundle I M | z.proj ∈ (univ : Set M) ∧ ‖z.2‖ ≤ r} := by
    ext z; simp [K]
  have hK_comp : IsCompact K := hK_eq ▸ isCompact_univ.norm_le_bundle r
  let D : Set (M × M) := {p | dist p.1 p.2 ≤ r}
  let Ψ : TangentBundle I M → M × M :=
    fun z ↦ (z.proj, TauCeti.Manifold.riemannianExp I M z.proj z.2)
  have hΨ_cont : Continuous Ψ := by
    have hΨ_smooth : ContMDiff I.tangent (I.prod I) ∞ Ψ := by
      rw [← contMDiffOn_univ]
      have huniv :
          {z : TangentBundle I M | z.2 ∈ TauCeti.Manifold.expDomain I M z.proj} = univ :=
        eq_univ_of_forall fun z ↦ by simp [TauCeti.Manifold.expDomain_eq_univ_of_compactSpace]
      rw [← huniv]
      exact TauCeti.Manifold.contMDiffOn_prodMk_proj_riemannianExp
    exact hΨ_smooth.continuous
  have hmaps : MapsTo Ψ K D := by
    intro z hz
    have hnormR := isNormalDomain_ball_of_lt_injectivityRadius z.proj hR_pos hR_inj
    have hsub : closedBall (0 : TangentSpace I z.proj) r ⊆ ball 0 R :=
      closedBall_subset_ball hrltR
    have hv_cb : z.2 ∈ closedBall (0 : TangentSpace I z.proj) r :=
      mem_closedBall_zero_iff.mpr hz
    change dist z.proj (TauCeti.Manifold.riemannianExp I M z.proj z.2) ≤ r
    rw [hnormR.dist_riemannianExp_eq hsub hv_cb]
    exact hz
  let inv : D → K := fun p ↦
    ⟨⟨p.1.1, TauCeti.Manifold.riemannianLog I M p.1.1 (injBall I M p.1.1) p.1.2⟩, by
      have hed : edist p.1.1 p.1.2 < TauCeti.Manifold.injectivityRadius I M := by
        rw [edist_dist]
        exact (ENNReal.ofReal_le_ofReal p.2).trans_lt hr_inj
      change ‖TauCeti.Manifold.riemannianLog I M p.1.1 (injBall I M p.1.1) p.1.2‖ ≤ r
      rw [norm_riemannianLog_injBall hed]
      exact p.2⟩
  let e : K ≃ D :=
    { toFun := fun z ↦ ⟨Ψ z.1, hmaps z.2⟩
      invFun := inv
      left_inv := fun ⟨⟨x, v⟩, hv⟩ ↦ by
        apply Subtype.ext
        have hv_inj : v ∈ injBall I M x := by
          rw [mem_injBall, ← ofReal_norm]
          exact (ENNReal.ofReal_le_ofReal hv).trans_lt hr_inj
        simp [Ψ, inv, riemannianLog_riemannianExp_injBall hv_inj]
      right_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ by
        apply Subtype.ext
        have hed : edist x y < TauCeti.Manifold.injectivityRadius I M := by
          rw [edist_dist]
          exact (ENNReal.ofReal_le_ofReal hxy).trans_lt hr_inj
        simp [Ψ, inv, riemannianExp_riemannianLog_injBall hed] }
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have he_cont : Continuous e := (hΨ_cont.comp continuous_subtype_val).subtype_mk _
  let homeo := he_cont.homeoOfEquivCompactToT2
  have hinv_cont : Continuous fun p : D ↦ (homeo.symm p : TangentBundle I M) :=
    continuous_subtype_val.comp homeo.symm.continuous
  exact continuousOn_iff_continuous_domRestrict.mpr hinv_cont

/-- `geodesicIntegral I α` is jointly continuous on `{p : M × M | edist p.1 p.2 < inj(M)}`. -/
theorem continuousOn_geodesicIntegral (α : TauCeti.SmoothForm I M ℝ 1) :
    ContinuousOn (fun p : M × M ↦ geodesicIntegral I α p.1 p.2)
      {p : M × M | edist p.1 p.2 < TauCeti.Manifold.injectivityRadius I M} := by
  let F_TB : TangentBundle I M → ℝ :=
    fun z ↦ ∫ s in (0 : ℝ)..1, geodesicIntegrand I α (s, z)
  have hF_cont : Continuous F_TB := by
    have hcont_unc : Continuous (Function.uncurry fun (z : TangentBundle I M) (s : ℝ) ↦
        geodesicIntegrand I α (s, z)) :=
      (contMDiff_geodesicIntegrand α).continuous.comp (continuous_snd.prodMk continuous_fst)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_unc 0 1
  intro p₀ hp₀
  obtain ⟨r, hr, hlt_r, hr_inj⟩ :=
    exists_pos_ofReal_between (edist_ne_top p₀.1 p₀.2) hp₀
  have hp₀_lt : dist p₀.1 p₀.2 < r := by
    rw [edist_dist] at hlt_r
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hlt_r
  let U_r : Set (M × M) := {p | dist p.1 p.2 < r}
  have hU_open : IsOpen U_r := isOpen_lt (continuous_fst.dist continuous_snd) continuous_const
  have hlog_cont : ContinuousOn
      (fun p : M × M ↦
        (⟨p.1, TauCeti.Manifold.riemannianLog I M p.1 (injBall I M p.1) p.2⟩ : TangentBundle I M))
      U_r :=
    (continuousOn_riemannianLog_totalSpace hr hr_inj).mono fun _ (hp : dist _ _ < r) ↦ le_of_lt hp
  have hcomp_cont : ContinuousOn
      (fun p : M × M ↦
        F_TB ⟨p.1, TauCeti.Manifold.riemannianLog I M p.1 (injBall I M p.1) p.2⟩) U_r :=
    hF_cont.comp_continuousOn hlog_cont
  have heq_on : EqOn (fun p : M × M ↦ geodesicIntegral I α p.1 p.2)
      (fun p : M × M ↦
        F_TB ⟨p.1, TauCeti.Manifold.riemannianLog I M p.1 (injBall I M p.1) p.2⟩) U_r := by
    intro p hp
    have hed : edist p.1 p.2 < TauCeti.Manifold.injectivityRadius I M := by
      rw [edist_dist]
      exact ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hp).trans hr_inj
    dsimp only
    conv_lhs => rw [← riemannianExp_riemannianLog_injBall hed]
    exact geodesicIntegral_riemannianExp α (riemannianLog_injBall_mem hed)
  have hcont_Ur : ContinuousOn (fun p : M × M ↦ geodesicIntegral I α p.1 p.2) U_r :=
    hcomp_cont.congr heq_on
  exact (hcont_Ur.continuousAt (hU_open.mem_nhds hp₀_lt)).continuousWithinAt

/-- `geodesicIntegral I α` is jointly measurable on `M × M`. -/
theorem measurable_geodesicIntegral [MeasurableSpace M] [BorelSpace M]
    (α : TauCeti.SmoothForm I M ℝ 1) :
    Measurable (fun p : M × M ↦ geodesicIntegral I α p.1 p.2) := by
  classical
  let U : Set (M × M) := {p | edist p.1 p.2 < TauCeti.Manifold.injectivityRadius I M}
  have hU_open : IsOpen U := isOpen_lt (continuous_fst.edist continuous_snd) continuous_const
  have hcont := continuousOn_geodesicIntegral α
  refine measurable_of_isOpen fun S hS ↦ ?_
  obtain ⟨V, hV_open, hVU⟩ := continuousOn_iff'.mp hcont S hS
  let f : M × M → ℝ := fun p ↦ geodesicIntegral I α p.1 p.2
  have hsplit : f ⁻¹' S = (f ⁻¹' S ∩ U) ∪ ((f ⁻¹' S) \ U) :=
    (Set.inter_union_sdiff (f ⁻¹' S) U).symm
  have hout : (f ⁻¹' S) \ U = if (0 : ℝ) ∈ S then Uᶜ else ∅ := by
    ext p
    by_cases hp : p ∈ U
    · simp only [Set.mem_sdiff, hp, not_true_eq_false, and_false, false_iff]
      split_ifs
      · simp [hp]
      · simp
    · have hfp : f p = 0 := by
        have hnot : ¬ edist p.1 p.2 < TauCeti.Manifold.injectivityRadius I M := hp
        simp [f, geodesicIntegral_def, hnot]
      by_cases h0 : (0 : ℝ) ∈ S <;> simp [hfp, h0, hp]
  rw [hsplit, hVU, hout]
  refine (hV_open.inter hU_open).measurableSet.union ?_
  split_ifs
  · exact hU_open.isClosed_compl.measurableSet
  · exact MeasurableSet.empty

/-- Uniform Lipschitz-in-distance bound on `geodesicIntegral` for pairs at distance
`≤ r₀ < inj(M)`. -/
theorem exists_bound_geodesicIntegral (α : TauCeti.SmoothForm I M ℝ 1) {r₀ : ℝ} (_hr₀ : 0 < r₀)
    (hr₀_inj : ENNReal.ofReal r₀ < TauCeti.Manifold.injectivityRadius I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, dist x y ≤ r₀ → |geodesicIntegral I α x y| ≤ C * dist x y := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let K₁ : Set (TangentBundle I M) := {z | ‖z.2‖ ≤ 1}
  have hK₁_eq : K₁ = {z : TangentBundle I M | z.proj ∈ (univ : Set M) ∧ ‖z.2‖ ≤ 1} := by
    ext z; simp [K₁]
  have hK₁_comp : IsCompact K₁ := hK₁_eq ▸ isCompact_univ.norm_le_bundle 1
  have hK_prod : IsCompact (Icc (0 : ℝ) r₀ ×ˢ K₁) := isCompact_Icc.prod hK₁_comp
  have hΦ_cont : Continuous (fun p : ℝ × TangentBundle I M ↦ |geodesicIntegrand I α p|) :=
    continuous_abs.comp (contMDiff_geodesicIntegrand α).continuous
  obtain ⟨C₀, hC₀⟩ := hK_prod.exists_bound_of_continuousOn hΦ_cont.continuousOn
  refine ⟨max C₀ 0, le_max_right _ _, fun x y hxy ↦ ?_⟩
  by_cases hdist0 : dist x y = 0
  · rw [dist_eq_zero.mp hdist0, geodesicIntegral_self, abs_zero, dist_self, mul_zero]
  · have hdist_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hdist0)
    have hed : edist x y < TauCeti.Manifold.injectivityRadius I M := by
      rw [edist_dist]
      exact (ENNReal.ofReal_le_ofReal hxy).trans_lt hr₀_inj
    let v := TauCeti.Manifold.riemannianLog I M x (injBall I M x) y
    have hv_mem : v ∈ injBall I M x := riemannianLog_injBall_mem hed
    let r : ℝ := dist x y
    have hv_norm : ‖v‖ = r := norm_riemannianLog_injBall hed
    have hr_pos : 0 < r := hdist_pos
    let θ : TangentSpace I x := r⁻¹ • v
    have hθ_norm : ‖θ‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hv_norm,
        inv_mul_cancel₀ hr_pos.ne']
    have hv_eq : v = r • θ := by simp [θ, smul_smul, mul_inv_cancel₀ hr_pos.ne']
    have hint_eq : geodesicIntegral I α x y =
        ∫ s in (0 : ℝ)..1, geodesicIntegrand I α (s, ⟨x, v⟩) := by
      conv_lhs => rw [← riemannianExp_riemannianLog_injBall hed]
      exact geodesicIntegral_riemannianExp α hv_mem
    rw [hint_eq]
    let evalAt (w u : TangentSpace I x) : ℝ :=
      α.1 (TauCeti.Manifold.riemannianExp I M x w)
        (fun _ ↦ mfderiv 𝓘(ℝ, TangentSpace I x) I (TauCeti.Manifold.riemannianExp I M x) w u)
    have heval_smul (w u : TangentSpace I x) (c : ℝ) : evalAt w (c • u) = c * evalAt w u := by
      dsimp only [evalAt]
      have hmf : mfderiv 𝓘(ℝ, TangentSpace I x) I (TauCeti.Manifold.riemannianExp I M x) w (c • u) =
          c • mfderiv 𝓘(ℝ, TangentSpace I x) I (TauCeti.Manifold.riemannianExp I M x) w u :=
        (mfderiv 𝓘(ℝ, TangentSpace I x) I (TauCeti.Manifold.riemannianExp I M x) w).map_smul c u
      have hfun : (fun _ : Fin 1 ↦
          mfderiv 𝓘(ℝ, TangentSpace I x) I (TauCeti.Manifold.riemannianExp I M x) w (c • u)) =
          fun _ : Fin 1 ↦
            c • mfderiv 𝓘(ℝ, TangentSpace I x) I (TauCeti.Manifold.riemannianExp I M x) w u :=
        funext fun _ ↦ hmf
      rw [hfun]
      simpa [Fin.prod_univ_one] using
        (α.1 (TauCeti.Manifold.riemannianExp I M x w)).map_smul_univ (fun _ : Fin 1 ↦ c)
          (fun _ : Fin 1 ↦ mfderiv 𝓘(ℝ, TangentSpace I x) I
            (TauCeti.Manifold.riemannianExp I M x) w u)
    have hbound_s : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖geodesicIntegrand I α (s, ⟨x, v⟩)‖ ≤ max C₀ 0 * r := by
      intro s hs
      have hscale : geodesicIntegrand I α (s, ⟨x, v⟩) =
          r * geodesicIntegrand I α (s * r, ⟨x, θ⟩) := by
        change evalAt (s • v) v = r * evalAt ((s * r) • θ) θ
        have hsv : s • v = (s * r) • θ := by rw [hv_eq, smul_smul]
        rw [hsv]
        conv_lhs => rw [hv_eq]
        exact heval_smul ((s * r) • θ) θ r
      rw [Real.norm_eq_abs, hscale, abs_mul, abs_of_pos hr_pos, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hr_pos.le
      have hmem_K : (s * r, (⟨x, θ⟩ : TangentBundle I M)) ∈ Icc (0 : ℝ) r₀ ×ˢ K₁ := by
        refine ⟨⟨mul_nonneg hs.1 hr_pos.le, ?_⟩, hθ_norm.le⟩
        calc s * r ≤ 1 * r₀ := mul_le_mul hs.2 hxy hr_pos.le zero_le_one
          _ = r₀ := one_mul r₀
      have hle := hC₀ _ hmem_K
      simp only [Real.norm_eq_abs, abs_abs] at hle
      exact hle.trans (le_max_left _ _)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := max C₀ 0 * r) fun s hs ↦ by
        rw [uIoc_of_le zero_le_one] at hs
        exact hbound_s s (Ioc_subset_Icc_self hs)
    simpa [Real.norm_eq_abs, r] using hint_le

end CompactNormalProps

end GeodesicIntegral

/-! ### 2. Normal-Coordinate Bochner Integral Change of Variables -/

section NormalCoordIntegration

section NormalDefs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]

/-- Exponential map at `x` expressed in normal coordinates with respect to an orthonormal basis `b`
of `TangentSpace I x`. -/
noncomputable def normalExp (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (x : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : M :=
  TauCeti.Manifold.riemannianExp I M x (b.repr.symm u)

/-- Definitional formula for `normalExp`. -/
theorem normalExp_def (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (x : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)) :
    normalExp I x b = fun u ↦ TauCeti.Manifold.riemannianExp I M x (b.repr.symm u) := by
  rfl

/-- Pointwise evaluation formula for `normalExp`. -/
@[simp]
theorem normalExp_apply (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (x : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    normalExp I x b u = TauCeti.Manifold.riemannianExp I M x (b.repr.symm u) := by
  rfl

/-- `normalExp I x b` maps the origin `0` to `x`. -/
theorem normalExp_zero (I : ModelWithCorners ℝ E H) [I.Boundaryless] [TopologicalSpace M]
    [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (x : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)) :
    normalExp I x b 0 = x := by
  rw [normalExp_apply, map_zero, TauCeti.Manifold.riemannianExp_zero]

/-- Riemannian volume Jacobian of `normalExp I x b` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def normalJacobian (I : ModelWithCorners ℝ E H) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (x : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : ℝ :=
  TauCeti.riemannianJacobian (I := I)
    (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis (normalExp I x b) u

/-- Definitional formula for `normalJacobian`. -/
theorem normalJacobian_def (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (x : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    normalJacobian I x b u =
      TauCeti.riemannianJacobian (I := I)
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis (normalExp I x b) u := by
  rfl

/-- `normalJacobian` is everywhere non-negative. -/
theorem normalJacobian_nonneg (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (x : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    0 ≤ normalJacobian I x b u :=
  TauCeti.riemannianJacobian_nonneg _ _ _

end NormalDefs

section NormalProps

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem map_basisFun_repr_symm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) :
    (EuclideanSpace.basisFun ι ℝ).toBasis.map
        b.repr.symm.toContinuousLinearEquiv.toLinearEquiv = b.toBasis := by
  classical
  ext i
  simp only [Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, OrthonormalBasis.coe_toBasis]
  apply b.repr.injective
  rw [b.repr.apply_symm_apply]
  ext j
  rw [b.repr_apply_apply]
  simp [EuclideanSpace.basisFun_apply, orthonormal_iff_ite.mp b.orthonormal, eq_comm]

/-- `normalJacobian I x b u` equals `riemannianJacobian` of `riemannianExp I M x` at
`b.repr.symm u` with respect to `b.toBasis`. -/
theorem normalJacobian_eq_riemannianJacobian (x : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    normalJacobian I x b u =
      TauCeti.riemannianJacobian (I := I) b.toBasis
        (TauCeti.Manifold.riemannianExp I M x) (b.repr.symm u) := by
  let A := b.repr.symm.toContinuousLinearEquiv
  let eb := (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
  have hexp_diff : MDifferentiableAt 𝓘(ℝ, TangentSpace I x) I
      (TauCeti.Manifold.riemannianExp I M x) (A u) := by
    have hexp : ContMDiff 𝓘(ℝ, TangentSpace I x) I ∞ (TauCeti.Manifold.riemannianExp I M x) := by
      rw [← contMDiffOn_univ, ← TauCeti.Manifold.expDomain_eq_univ_of_compactSpace (I := I) x]
      exact TauCeti.Manifold.contMDiffOn_riemannianExp x
    exact hexp.contMDiffAt.mdifferentiableAt (by simp)
  have hcomp := TauCeti.riemannianJacobian_comp_continuousLinearEquiv (I := I) A eb hexp_diff
  rw [normalJacobian_def, normalExp_def]
  exact hcomp.trans (by rw [map_basisFun_repr_symm b]; rfl)

/-- `normalJacobian I x b u` depends only on the tangent vector `b.repr.symm u`, not on the choice
of orthonormal basis `b`. -/
theorem normalJacobian_eq_normDet (x : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    normalJacobian I x b u =
      LinearMap.normDet (U := TangentSpace I x)
        (mfderiv 𝓘(ℝ, TangentSpace I x) I
          (TauCeti.Manifold.riemannianExp I M x) (b.repr.symm u)).toLinearMap := by
  rw [normalJacobian_eq_riemannianJacobian, TauCeti.riemannianJacobian_eq_normDet]

omit [CompactSpace M] in
/-- At the origin `u = 0`, `normalJacobian I x b 0 = 1`. -/
@[simp]
theorem normalJacobian_zero (x : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)) :
    normalJacobian I x b 0 = 1 := by
  let A := b.repr.symm.toContinuousLinearEquiv
  let eb := (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
  have hexp_diff : MDifferentiableAt 𝓘(ℝ, TangentSpace I x) I
      (TauCeti.Manifold.riemannianExp I M x) (A 0) := by
    rw [map_zero]
    exact (TauCeti.Manifold.hasMFDerivAt_riemannianExp_zero x).mdifferentiableAt
  have hcomp := TauCeti.riemannianJacobian_comp_continuousLinearEquiv (I := I) A eb hexp_diff
  rw [normalJacobian_def, normalExp_def]
  refine hcomp.trans ?_
  rw [map_basisFun_repr_symm b]
  change TauCeti.riemannianJacobian (I := I) b.toBasis
    (TauCeti.Manifold.riemannianExp I M x) (b.repr.symm 0) = 1
  rw [map_zero, TauCeti.riemannianJacobian_eq_sqrt_det_gram]
  have hgram : Matrix.gram ℝ (fun i ↦
      mfderiv 𝓘(ℝ, TangentSpace I x) I (TauCeti.Manifold.riemannianExp I M x) 0
        (b.toBasis i)) = 1 := by
    classical
    ext i j
    rw [Matrix.gram_apply, OrthonormalBasis.coe_toBasis,
      ← TauCeti.Manifold.riemannianExpPullbackMetric_apply,
      TauCeti.Manifold.riemannianExpPullbackMetric_zero, innerSL_apply_apply,
      Matrix.one_apply]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  rw [hgram, Matrix.det_one, Real.sqrt_one]

section ChangeOfVariables

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

/-- Bochner integral change of variables from a geodesic ball `Metric.ball x h` (`h < inj(M)`) to
normal coordinates on `Metric.ball 0 h` in `EuclideanSpace ℝ (Fin d)`. -/
theorem setIntegral_ball_eq_normalCoords (x : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    {h : ℝ} (hh : 0 < h) (hh_inj : ENNReal.ofReal h < TauCeti.Manifold.injectivityRadius I M)
    (f : M → ℝ) :
    ∫ y in Metric.ball x h, f y ∂(TauCeti.riemannianVolume I M) =
      ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) h,
        f (normalExp I x b u) * normalJacobian I x b u ∂volume := by
  let d := Module.finrank ℝ E
  let V := EuclideanSpace ℝ (Fin d)
  have hU := isNormalDomain_ball_of_lt_injectivityRadius x hh hh_inj
  let A : V ≃L[ℝ] TangentSpace I x := b.repr.symm.toContinuousLinearEquiv
  have hmap_ball : MapsTo A (Metric.ball (0 : V) h) (Metric.ball 0 h) := by
    intro u hu
    rw [mem_ball_zero_iff] at hu ⊢
    simpa [A] using hu
  obtain ⟨Φ_inf, hΦ_inf_src, hΦ_inf_coe⟩ :=
    hU.exists_partialDiffeomorph_riemannianExp_comp A Metric.isOpen_ball hmap_ball
  let Φ : PartialDiffeomorph 𝓘(ℝ, V) I V M 1 := Φ_inf.ofLE (by simp)
  have hΦ_src : Φ.source = Metric.ball (0 : V) h := by
    rw [Φ_inf.ofLE_toPartialEquiv]
    exact hΦ_inf_src
  have hΦ_coe : (Φ : V → M) = normalExp I x b := by
    rw [Φ_inf.ofLE_toPartialEquiv]
    exact hΦ_inf_coe
  have hΦ_tgt : Φ.target = Metric.ball x h := by
    rw [← Φ.toPartialEquiv.image_source_eq_target, hΦ_src, hΦ_coe, normalExp_def, ← Set.image_image]
    have himgA : (fun u : V ↦ b.repr.symm u) '' Metric.ball (0 : V) h =
        Metric.ball (0 : TangentSpace I x) h := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩
        simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hu
      · intro hv
        refine ⟨b.repr v, ?_, b.repr.symm_apply_apply v⟩
        simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hv
    rw [himgA, hU.image_riemannianExp_ball Subset.rfl]
    ext y
    simp [Metric.mem_ball]
  let eb := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have heb_haar : eb.addHaar = (volume : Measure V) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).addHaar_eq_volume
  have hmap_vol := Φ.map_withDensity_riemannianJacobian (by simp) eb
  rw [heb_haar, hΦ_tgt] at hmap_vol
  let w : V → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (normalJacobian I x b u)
  have hw_eq : (fun u : V ↦ ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) eb Φ u)) = w := by
    funext u
    rw [hΦ_coe]
    rfl
  rw [hw_eq] at hmap_vol
  let ν : Measure V := (volume.restrict Φ.source).withDensity w
  let S : Set V := Φ.source
  let T : Set M := Φ.target
  let ιS : S → V := Subtype.val
  let ιT : T → M := Subtype.val
  have hemb_S : MeasurableEmbedding ιS :=
    Φ.open_source.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hemb_T : MeasurableEmbedding ιT :=
    Φ.open_target.isOpenEmbedding_subtypeVal.measurableEmbedding
  let homeoST : S ≃ₜ T := Φ.toOpenPartialHomeomorph.toHomeomorphSourceTarget
  have hemb_ST : MeasurableEmbedding homeoST := homeoST.measurableEmbedding
  classical
  let Φ' : V → M := S.piecewise Φ (fun _ ↦ x)
  have hΦ'_meas : Measurable Φ' :=
    Φ.contMDiffOn_toFun.continuousOn.measurable_piecewise continuousOn_const
      Φ.open_source.measurableSet
  have hS_compl_null : (volume.restrict S) Sᶜ = 0 := by
    rw [Measure.restrict_apply Φ.open_source.isClosed_compl.measurableSet, compl_inter_self,
      measure_empty]
  have hν_compl : ν Sᶜ = 0 := by
    rw [withDensity_apply _ Φ.open_source.isClosed_compl.measurableSet]
    exact setLIntegral_measure_zero Sᶜ w hS_compl_null
  have hΦ_ae : (Φ : V → M) =ᵐ[ν] Φ' := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null ?_ hν_compl
    intro u (hu : ¬ Φ u = Φ' u)
    change u ∉ S
    intro huS
    exact hu (S.piecewise_eq_of_mem _ _ huS).symm
  have hmap_Φ' : Measure.map Φ' ν = (TauCeti.riemannianVolume I M).restrict (Metric.ball x h) := by
    rw [← Measure.map_congr hΦ_ae]
    exact hmap_vol
  have hmap_comap : Measure.map ιS (Measure.comap ιS ν) = ν := by
    rw [hemb_S.map_comap]
    have hrange : range ιS = S := Subtype.range_coe
    rw [hrange]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν_compl)
  have hcomp_Φ' : Φ' ∘ ιS = ιT ∘ homeoST := by
    funext z
    change S.piecewise Φ (fun _ ↦ x) z.1 = (homeoST z : M)
    rw [S.piecewise_eq_of_mem _ _ z.2]
    rfl
  have hemb_comp : MeasurableEmbedding (Φ' ∘ ιS) := hcomp_Φ' ▸ (hemb_T.comp hemb_ST)
  have hmap_sub : Measure.map (Φ' ∘ ιS) (Measure.comap ιS ν) =
      (TauCeti.riemannianVolume I M).restrict (Metric.ball x h) := by
    rw [← Measure.map_map hΦ'_meas hemb_S.measurable, hmap_comap, hmap_Φ']
  have hint1 : ∫ y in Metric.ball x h, f y ∂(TauCeti.riemannianVolume I M) =
      ∫ u, f (normalExp I x b u) ∂ν := by
    rw [← hmap_sub, hemb_comp.integral_map f]
    have hpull := (hemb_S.integral_map (μ := Measure.comap ιS ν) (f ∘ Φ')).symm
    simp only [Function.comp_apply] at hpull ⊢
    rw [hpull, hmap_comap]
    refine integral_congr_ae ?_
    filter_upwards [hΦ_ae] with u hu
    rw [← hu, hΦ_coe]
  rw [hint1]
  have hw_aemeas : AEMeasurable w (volume.restrict Φ.source) := by
    have hcont : ContinuousOn (TauCeti.riemannianJacobian (I := I) eb Φ) Φ.source :=
      TauCeti.continuousOn_riemannianJacobian eb Φ.contMDiffOn_toFun Φ.open_source
    have hcont_w : ContinuousOn w Φ.source := by
      rw [← hw_eq]
      exact ENNReal.continuous_ofReal.comp_continuousOn hcont
    exact hcont_w.aemeasurable Φ.open_source.measurableSet
  have hw_lt : ∀ᵐ _ ∂(volume.restrict Φ.source), w ‹_› < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hw_aemeas hw_lt, hΦ_src]
  refine setIntegral_congr_fun measurableSet_ball fun u _ ↦ ?_
  dsimp only [w]
  rw [ENNReal.toReal_ofReal (normalJacobian_nonneg I x b u), smul_eq_mul, mul_comm]

/-- Normal-coordinate change of variables for short-range radial kernel integrals
(`circular-convergence.tex`, lines 86–93 and eq. `eq:q-expansion-normal-coordinates`). -/
theorem integral_kernel_mul_eq_normalCoords {κ : ℝ → ℝ} (hκ : IsKernelProfile κ) (x : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    {h : ℝ} (hh : 0 < h) (hh_inj : ENNReal.ofReal h < TauCeti.Manifold.injectivityRadius I M)
    (f : M → ℝ) :
    ∫ y, ((h ^ (Module.finrank ℝ E))⁻¹ * κ (dist x y / h)) * f y
        ∂(TauCeti.riemannianVolume I M) =
      ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) h,
        ((h ^ (Module.finrank ℝ E))⁻¹ * κ (‖u‖ / h)) * f (normalExp I x b u) *
          normalJacobian I x b u ∂volume := by
  let g : M → ℝ := fun y ↦ ((h ^ (Module.finrank ℝ E))⁻¹ * κ (dist x y / h)) * f y
  have hcompl : ∀ y ∉ Metric.ball x h, g y = 0 := by
    intro y hy
    have hge : h ≤ dist x y := by
      rw [Metric.mem_ball, dist_comm, not_lt] at hy
      exact hy
    have h1 : 1 ≤ dist x y / h := (one_le_div hh).mpr hge
    simp [g, hκ.eq_zero_of_one_le h1]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    setIntegral_ball_eq_normalCoords x b hh hh_inj g]
  have hU := isNormalDomain_ball_of_lt_injectivityRadius x hh hh_inj
  refine setIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_
  have hv_ball : b.repr.symm u ∈ Metric.ball (0 : TangentSpace I x) h := by
    simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hu
  have hdist : dist x (normalExp I x b u) = ‖u‖ := by
    rw [normalExp_apply, hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv_ball,
      b.repr.symm.norm_map]
  dsimp only [g]
  rw [hdist]

end ChangeOfVariables

end NormalProps

end NormalCoordIntegration

end Papers.arxiv_2607_08230
