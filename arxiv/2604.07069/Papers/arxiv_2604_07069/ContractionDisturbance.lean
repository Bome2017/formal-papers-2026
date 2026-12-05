module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Zakwan, Vaibhav Gupta, Alireza
   Karimi, Efe C. Balta, Giancarlo Ferrari-Trecate, "Controller Design for Structured
   State-space Models via Contraction Theory", arXiv:2604.07069 (v1),
   https://arxiv.org/abs/2604.07069. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Papers.arxiv_2604_07069.Defs

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Riemannian Contraction with Additive Disturbance and Discrete Convolution Bounds

Riemannian path distance induced by a smooth nonsingular state-dependent matrix factor $\Theta(x)$
on $\mathbb{R}^{n_x}$, discrete-time contraction under additive disturbance, constant-metric and
non-smooth incremental specializations, and discrete convolution / geometric decay bounds for the
formalization of `arXiv:2604.07069v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2604.07069».thetaRiemannianMetric`,
  `Papers.«arxiv-2604.07069».thetaRiemannianDist`,
  `Papers.«arxiv-2604.07069».thetaRiemannianDist_const`: genuine smooth Riemannian metric and
  geodesic path distance induced by $M(x) = \Theta(x)^\top \Theta(x)$, evaluating on constant
  $\Theta_0$ to $\|\Theta_0 (x - y)\|$.
- `Papers.«arxiv-2604.07069».disturbedTraj`,
  `Papers.«arxiv-2604.07069».undisturbedTraj`,
  `Papers.«arxiv-2604.07069».StructuredStateSpace.disturbedClosedLoopTraj`: disturbed and
  undisturbed discrete-time closed-loop trajectories.
- `Papers.«arxiv-2604.07069».riemannianDist_contraction_disturbance`,
  `Papers.«arxiv-2604.07069».dt_contraction_disturbance`,
  `Papers.«arxiv-2604.07069».weightedNorm_contraction_disturbance_of_incremental`: state-dependent
  Riemannian, constant-metric SSM, and incremental non-smooth disturbance contraction bounds.
- `Papers.«arxiv-2604.07069».le_pow_mul_add_sum_of_one_step`,
  `Papers.«arxiv-2604.07069».le_pow_mul_add_geometric_sum_of_one_step`,
  `Papers.«arxiv-2604.07069».exists_geometric_bound_of_contraction_disturbance`: discrete
  variation-of-constants and uniform exponential decay bounds.

## Source correspondence

- `content/main_results.tex:424-476`: discrete-time contraction with disturbance and Riemannian
  line-element integration.
- `content/main_results.tex:533-539`: discrete convolution bound and exponential convergence.
-/

public section

namespace Papers.arxiv_2604_07069

open Bundle Manifold Matrix MeasureTheory
open scoped ContDiff Manifold Matrix.Norms.L2Operator Topology

/-! ### Riemannian Metric and Distance from a Smooth Matrix Factor -/

section RiemannianDistance

variable {ιx : Type*} [Fintype ιx] [DecidableEq ιx]

private noncomputable def toEuclideanCLMCont :
    Matrix ιx ιx ℝ →L[ℝ] (EuclideanSpace ℝ ιx →L[ℝ] EuclideanSpace ℝ ιx) :=
  LinearMap.mkContinuous
    (Matrix.toEuclideanCLM (n := ιx) (𝕜 := ℝ)).toAlgEquiv.toLinearMap 1 fun M ↦ by
    rw [one_mul]
    exact (Matrix.l2_opNorm_toEuclideanCLM M).le

private noncomputable def thetaModelBilin (M : Matrix ιx ιx ℝ) :
    EuclideanSpace ℝ ιx →L[ℝ] EuclideanSpace ℝ ιx →L[ℝ] ℝ :=
  (innerSL ℝ (E := EuclideanSpace ℝ ιx)).bilinearComp
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M) (Matrix.toEuclideanCLM (𝕜 := ℝ) M)

private noncomputable def thetaTangentBilin
    (Θ : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ) (x : EuclideanSpace ℝ ιx) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) x →L[ℝ] ℝ :=
  (innerSL ℝ (E := EuclideanSpace ℝ ιx)).bilinearComp
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Θ x)).comp
      (NormedSpace.fromTangentSpace x).toContinuousLinearMap)
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Θ x)).comp
      (NormedSpace.fromTangentSpace x).toContinuousLinearMap)

private lemma toEuclideanCLM_ne_zero_of_isUnit {M : Matrix ιx ιx ℝ} (hM : IsUnit M)
    {v : EuclideanSpace ℝ ιx} (hv : v ≠ 0) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) M v ≠ 0 := by
  intro h0
  apply hv
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hM
  have hm : M *ᵥ v.ofLp = 0 := by
    simpa only [← Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_zero] using congrArg WithLp.ofLp h0
  exact WithLp.ofLp_injective 2 (hinj (by rw [hm, WithLp.ofLp_zero, Matrix.mulVec_zero]))

/-- Any nonsingular real matrix `Θ` defines a symmetric positive-definite metric matrix
`Θᵀ * Θ`. -/
theorem posDef_transpose_mul_self_of_isUnit {Θ : Matrix ιx ιx ℝ} (hΘ : IsUnit Θ) :
    (Θᵀ * Θ).PosDef := by
  have hsymm : (Θᵀ * Θ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  have hne : Θ *ᵥ v ≠ 0 := by
    intro h0
    apply hv
    exact Matrix.mulVec_injective_iff_isUnit.mpr hΘ (by rw [h0, Matrix.mulVec_zero])
  have hnorm : 0 < ‖WithLp.toLp 2 (Θ *ᵥ v)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (fun h ↦ hne (congrArg WithLp.ofLp h)))
  rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    at hnorm

/-- The smooth Riemannian metric on `EuclideanSpace ℝ ιx` induced by a smooth pointwise-invertible
matrix factor `Θ : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ`, with fiber inner product
`g_x(v, w) = ⟪(Θ x).toEuclideanLin v, (Θ x).toEuclideanLin w⟫`. -/
noncomputable def thetaRiemannianMetric
    (Θ : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ)
    (hΘ_smooth : ContDiff ℝ ∞ Θ) (hΘ_unit : ∀ x, IsUnit (Θ x)) :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ ιx) ∞ (EuclideanSpace ℝ ιx)
      (fun x : EuclideanSpace ℝ ιx ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) x) where
  inner x := thetaTangentBilin Θ x
  symm x v w := by
    simp only [thetaTangentBilin, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
    exact real_inner_comm _ _
  pos x v hv := by
    simp only [thetaTangentBilin, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, innerSL_apply_apply,
      real_inner_self_pos]
    refine toEuclideanCLM_ne_zero_of_isUnit (hΘ_unit x) ?_
    exact (NormedSpace.fromTangentSpace x).map_ne_zero_iff.mpr hv
  isVonNBounded x := by
    let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
    let : IsNormableSpace ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) x) := e.isNormableSpace
    have hc : Bornology.IsVonNBounded ℝ
        {v : EuclideanSpace ℝ ιx | thetaModelBilin (Θ x) v v < 1} :=
      (thetaModelBilin (Θ x)).isVonNBounded_setOf_lt_one_of_pos fun v hv ↦
        real_inner_self_pos.mpr (toEuclideanCLM_ne_zero_of_isUnit (hΘ_unit x) hv)
    refine (hc.image e.symm.toContinuousLinearMap).subset ?_
    intro v hv
    exact ⟨e v, hv, e.symm_apply_apply v⟩
  contMDiff := by
    have hβ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ ιx)
        (𝓘(ℝ, EuclideanSpace ℝ ιx).prod
          𝓘(ℝ, EuclideanSpace ℝ ιx →L[ℝ] EuclideanSpace ℝ ιx →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk'
          (EuclideanSpace ℝ ιx →L[ℝ] EuclideanSpace ℝ ιx →L[ℝ] ℝ)
          (E := fun y ↦ Bundle.Trivial (EuclideanSpace ℝ ιx) (EuclideanSpace ℝ ιx) y →L[ℝ]
            Bundle.Trivial (EuclideanSpace ℝ ιx) (EuclideanSpace ℝ ιx) y →L[ℝ] ℝ)
          x (innerSL ℝ (E := EuclideanSpace ℝ ιx))) := by
      intro x₀
      rw [Bundle.contMDiffAt_section_iff]
      convert! contMDiffAt_const (c := innerSL ℝ (E := EuclideanSpace ℝ ιx))
      ext v w
      simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
    have hA : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ ιx)
        (𝓘(ℝ, EuclideanSpace ℝ ιx).prod
          𝓘(ℝ, EuclideanSpace ℝ ιx →L[ℝ] EuclideanSpace ℝ ιx)) ∞
        (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ ιx →L[ℝ] EuclideanSpace ℝ ιx)
          (E := fun y ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) y →L[ℝ]
            Bundle.Trivial (EuclideanSpace ℝ ιx) (EuclideanSpace ℝ ιx) y)
          x ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Θ x)).comp
            (NormedSpace.fromTangentSpace x).toContinuousLinearMap)) := by
      intro x₀
      rw [Bundle.contMDiffAt_section_iff]
      have hL : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ ιx)
          𝓘(ℝ, EuclideanSpace ℝ ιx →L[ℝ] EuclideanSpace ℝ ιx) ∞
          (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Θ x)) x₀ :=
        ((((toEuclideanCLMCont (ιx := ιx)).contDiff (n := ∞)).comp hΘ_smooth).contDiffAt
          (x := x₀)).contMDiffAt
      refine hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      refine ContinuousLinearMap.ext fun v ↦ ?_
      dsimp only
      rw [hom_trivializationAt_apply]
      simp [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.one_def]
      rfl
    exact hβ.bilinearComp_bundle hA

/-- Pointwise inner product of `thetaRiemannianMetric`. -/
@[simp, grind =]
theorem thetaRiemannianMetric_inner (Θ : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ)
    (hΘ_smooth : ContDiff ℝ ∞ Θ) (hΘ_unit : ∀ x, IsUnit (Θ x)) (x : EuclideanSpace ℝ ιx)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) x) :
    (thetaRiemannianMetric Θ hΘ_smooth hΘ_unit).inner x v w =
      inner ℝ ((Θ x).toEuclideanLin (NormedSpace.fromTangentSpace x v))
        ((Θ x).toEuclideanLin (NormedSpace.fromTangentSpace x w)) := by
  rfl

/-- Quadratic-form representation of `thetaRiemannianMetric` via `M(x) = Θ(x)ᵀ * Θ(x)`. -/
theorem thetaRiemannianMetric_inner_eq_dotProduct (Θ : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ)
    (hΘ_smooth : ContDiff ℝ ∞ Θ) (hΘ_unit : ∀ x, IsUnit (Θ x)) (x : EuclideanSpace ℝ ιx)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) x) :
    (thetaRiemannianMetric Θ hΘ_smooth hΘ_unit).inner x v w =
      (NormedSpace.fromTangentSpace x v).ofLp ⬝ᵥ
        (((Θ x)ᵀ * Θ x) *ᵥ (NormedSpace.fromTangentSpace x w).ofLp) := by
  rw [thetaRiemannianMetric_inner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm]
  change (Θ x *ᵥ (NormedSpace.fromTangentSpace x v).ofLp) ⬝ᵥ
      (Θ x *ᵥ (NormedSpace.fromTangentSpace x w).ofLp) = _
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- Finite Riemannian path distance on `EuclideanSpace ℝ ιx` with respect to the smooth metric
$M(x) = \Theta(x)^\top \Theta(x)$. -/
noncomputable def thetaRiemannianDist (Θ : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ)
    (hΘ_smooth : ContDiff ℝ ∞ Θ) (hΘ_unit : ∀ x, IsUnit (Θ x))
    (x y : EuclideanSpace ℝ ιx) : ℝ :=
  let _ : RiemannianBundle
      (fun z : EuclideanSpace ℝ ιx ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) z) :=
    ⟨(thetaRiemannianMetric Θ hΘ_smooth hΘ_unit).toRiemannianMetric⟩
  (riemannianEDist 𝓘(ℝ, EuclideanSpace ℝ ιx) x y).toReal

/-- Definitional formula for `thetaRiemannianDist`. -/
theorem thetaRiemannianDist_def (Θ : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ)
    (hΘ_smooth : ContDiff ℝ ∞ Θ) (hΘ_unit : ∀ x, IsUnit (Θ x)) (x y : EuclideanSpace ℝ ιx) :
    thetaRiemannianDist Θ hΘ_smooth hΘ_unit x y =
      (let _ : RiemannianBundle
          (fun z : EuclideanSpace ℝ ιx ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) z) :=
        ⟨(thetaRiemannianMetric Θ hΘ_smooth hΘ_unit).toRiemannianMetric⟩
      (riemannianEDist 𝓘(ℝ, EuclideanSpace ℝ ιx) x y).toReal) := by
  rfl

private lemma theta_tangent_norm_eq (Θ : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ)
    (hΘ_smooth : ContDiff ℝ ∞ Θ) (hΘ_unit : ∀ x, IsUnit (Θ x)) (x : EuclideanSpace ℝ ιx)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) x) :
    (let _ : RiemannianBundle
        (fun z : EuclideanSpace ℝ ιx ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) z) :=
      ⟨(thetaRiemannianMetric Θ hΘ_smooth hΘ_unit).toRiemannianMetric⟩
    ‖v‖) = ‖(Θ x).toEuclideanLin (NormedSpace.fromTangentSpace x v)‖ := by
  let _ : RiemannianBundle
      (fun z : EuclideanSpace ℝ ιx ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) z) :=
    ⟨(thetaRiemannianMetric Θ hΘ_smooth hΘ_unit).toRiemannianMetric⟩
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  rfl

private lemma theta_tangent_enorm_eq (Θ : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ)
    (hΘ_smooth : ContDiff ℝ ∞ Θ) (hΘ_unit : ∀ x, IsUnit (Θ x)) (x : EuclideanSpace ℝ ιx)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) x) :
    (let _ : RiemannianBundle
        (fun z : EuclideanSpace ℝ ιx ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) z) :=
      ⟨(thetaRiemannianMetric Θ hΘ_smooth hΘ_unit).toRiemannianMetric⟩
    ‖v‖ₑ) = ‖(Θ x).toEuclideanLin (NormedSpace.fromTangentSpace x v)‖ₑ := by
  let _ : RiemannianBundle
      (fun z : EuclideanSpace ℝ ιx ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) z) :=
    ⟨(thetaRiemannianMetric Θ hΘ_smooth hΘ_unit).toRiemannianMetric⟩
  simp only [eNorm_eq_nnNorm, ENNReal.coe_inj]
  exact Subtype.ext (by simpa using theta_tangent_norm_eq Θ hΘ_smooth hΘ_unit x v)

omit [DecidableEq ιx] in
private lemma mfderiv_segment_apply_one (x v : EuclideanSpace ℝ ιx) (t : ℝ) :
    NormedSpace.fromTangentSpace (x + t • v)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ ιx) (fun s : ℝ ↦ x + s • v) t 1) = v := by
  have hd : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have hf : fderiv ℝ (fun s : ℝ ↦ x + s • v) t (1 : ℝ) = v := by rw [hd.hasFDerivAt.fderiv]; simp
  rw [mfderiv_eq_fderiv]
  exact hf

private lemma theta_riemannianEDist_add_le (Θ : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ)
    (hΘ_smooth : ContDiff ℝ ∞ Θ) (hΘ_unit : ∀ x, IsUnit (Θ x))
    (z v : EuclideanSpace ℝ ιx) {B : ENNReal}
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(Θ (z + t • v)).toEuclideanLin v‖ₑ ≤ B) :
    (let _ : RiemannianBundle
        (fun u : EuclideanSpace ℝ ιx ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) u) :=
      ⟨(thetaRiemannianMetric Θ hΘ_smooth hΘ_unit).toRiemannianMetric⟩
    riemannianEDist 𝓘(ℝ, EuclideanSpace ℝ ιx) z (z + v)) ≤ B := by
  let _ : RiemannianBundle
      (fun u : EuclideanSpace ℝ ιx ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) u) :=
    ⟨(thetaRiemannianMetric Θ hΘ_smooth hΘ_unit).toRiemannianMetric⟩
  let γ : ℝ → EuclideanSpace ℝ ιx := fun t ↦ z + t • v
  have hγ : CMDiff[Set.Icc 0 1] 1 γ := by
    rw [contMDiffOn_iff_contDiffOn]
    exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
  calc
    riemannianEDist 𝓘(ℝ, EuclideanSpace ℝ ιx) z (z + v) ≤
        pathELength 𝓘(ℝ, EuclideanSpace ℝ ιx) γ 0 1 :=
      riemannianEDist_le_pathELength hγ (by simp [γ]) (by simp [γ]) zero_le_one
    _ = ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ ιx) γ t 1‖ₑ :=
      pathELength_eq_lintegral_mfderiv_Icc
    _ ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1, B := by
      refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
      rw [theta_tangent_enorm_eq Θ hΘ_smooth hΘ_unit (γ t), mfderiv_segment_apply_one]
      exact hB t ht
    _ = B := by simp [Real.volume_Icc]

private lemma theta_riemannianEDist_ne_top (Θ : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ)
    (hΘ_smooth : ContDiff ℝ ∞ Θ) (hΘ_unit : ∀ x, IsUnit (Θ x)) (x y : EuclideanSpace ℝ ιx) :
    (let _ : RiemannianBundle
        (fun z : EuclideanSpace ℝ ιx ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) z) :=
      ⟨(thetaRiemannianMetric Θ hΘ_smooth hΘ_unit).toRiemannianMetric⟩
    riemannianEDist 𝓘(ℝ, EuclideanSpace ℝ ιx) x y) ≠ ⊤ := by
  have hγ_cont : Continuous (fun t : ℝ ↦ x + t • (y - x)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖Θ (x + t • (y - x))‖) (Set.Icc 0 1) :=
    (continuous_norm.comp (hΘ_smooth.continuous.comp hγ_cont)).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let B : ℝ := max C 0 * ‖y - x‖
  have hed := theta_riemannianEDist_add_le Θ hΘ_smooth hΘ_unit x (y - x)
    (B := ENNReal.ofReal B) fun t ht ↦ by
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hCt : ‖Θ (x + t • (y - x))‖ ≤ max C 0 := by
        have h1 := hC t ht
        rw [Real.norm_eq_abs] at h1
        exact (le_abs_self _).trans (h1.trans (le_max_left C 0))
      exact ((Θ (x + t • (y - x))).l2_opNorm_mulVec (y - x)).trans
        (mul_le_mul_of_nonneg_right hCt (norm_nonneg (y - x)))
  rw [add_sub_cancel] at hed
  exact (hed.trans_lt ENNReal.ofReal_lt_top).ne

/-- The Riemannian distance from any state to itself vanishes. -/
@[simp, grind =]
theorem thetaRiemannianDist_self (Θ : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ)
    (hΘ_smooth : ContDiff ℝ ∞ Θ) (hΘ_unit : ∀ x, IsUnit (Θ x)) (x : EuclideanSpace ℝ ιx) :
    thetaRiemannianDist Θ hΘ_smooth hΘ_unit x x = 0 := by
  let _ : RiemannianBundle
      (fun z : EuclideanSpace ℝ ιx ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) z) :=
    ⟨(thetaRiemannianMetric Θ hΘ_smooth hΘ_unit).toRiemannianMetric⟩
  rw [thetaRiemannianDist_def]
  dsimp only
  rw [riemannianEDist_self, ENNReal.toReal_zero]

/-- The Riemannian distance induced by `Θ` is nonnegative. -/
theorem thetaRiemannianDist_nonneg (Θ : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ)
    (hΘ_smooth : ContDiff ℝ ∞ Θ) (hΘ_unit : ∀ x, IsUnit (Θ x)) (x y : EuclideanSpace ℝ ιx) :
    0 ≤ thetaRiemannianDist Θ hΘ_smooth hΘ_unit x y := ENNReal.toReal_nonneg

/-- Symmetry of `thetaRiemannianDist`. -/
theorem thetaRiemannianDist_comm (Θ : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ)
    (hΘ_smooth : ContDiff ℝ ∞ Θ) (hΘ_unit : ∀ x, IsUnit (Θ x)) (x y : EuclideanSpace ℝ ιx) :
    thetaRiemannianDist Θ hΘ_smooth hΘ_unit x y =
      thetaRiemannianDist Θ hΘ_smooth hΘ_unit y x := by
  let _ : RiemannianBundle
      (fun z : EuclideanSpace ℝ ιx ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) z) :=
    ⟨(thetaRiemannianMetric Θ hΘ_smooth hΘ_unit).toRiemannianMetric⟩
  simp only [thetaRiemannianDist_def, riemannianEDist_comm]

/-- Triangle inequality for `thetaRiemannianDist`. -/
theorem thetaRiemannianDist_triangle (Θ : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ)
    (hΘ_smooth : ContDiff ℝ ∞ Θ) (hΘ_unit : ∀ x, IsUnit (Θ x)) (x y z : EuclideanSpace ℝ ιx) :
    thetaRiemannianDist Θ hΘ_smooth hΘ_unit x z ≤
      thetaRiemannianDist Θ hΘ_smooth hΘ_unit x y +
        thetaRiemannianDist Θ hΘ_smooth hΘ_unit y z := by
  have hxy := theta_riemannianEDist_ne_top Θ hΘ_smooth hΘ_unit x y
  have hyz := theta_riemannianEDist_ne_top Θ hΘ_smooth hΘ_unit y z
  let _ : RiemannianBundle
      (fun w : EuclideanSpace ℝ ιx ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) w) :=
    ⟨(thetaRiemannianMetric Θ hΘ_smooth hΘ_unit).toRiemannianMetric⟩
  simp only [thetaRiemannianDist_def]
  rw [← ENNReal.toReal_add hxy hyz]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hxy, hyz⟩) riemannianEDist_triangle

/-- For a constant invertible matrix `Θ₀`, the Riemannian path distance induced by `fun _ ↦ Θ₀`
coincides with the weighted Euclidean norm `‖Θ₀.toEuclideanLin (x - y)‖`. -/
@[simp]
theorem thetaRiemannianDist_const (Θ₀ : Matrix ιx ιx ℝ)
    (hΘ_smooth : ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ ιx ↦ Θ₀))
    (hΘ_unit : ∀ _ : EuclideanSpace ℝ ιx, IsUnit Θ₀) (x y : EuclideanSpace ℝ ιx) :
    thetaRiemannianDist (fun _ ↦ Θ₀) hΘ_smooth hΘ_unit x y =
      ‖Θ₀.toEuclideanLin (x - y)‖ := by
  let _ : RiemannianBundle
      (fun z : EuclideanSpace ℝ ιx ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) z) :=
    ⟨(thetaRiemannianMetric (fun _ ↦ Θ₀) hΘ_smooth hΘ_unit).toRiemannianMetric⟩
  suffices hed : riemannianEDist 𝓘(ℝ, EuclideanSpace ℝ ιx) x y =
      ‖Θ₀.toEuclideanLin (y - x)‖ₑ by
    rw [thetaRiemannianDist_def]
    dsimp only
    rw [hed, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ← neg_sub y x, map_neg,
      norm_neg]
  refine le_antisymm ?_ ?_
  · have hup := theta_riemannianEDist_add_le (fun _ ↦ Θ₀) hΘ_smooth hΘ_unit x (y - x)
      (fun _ _ ↦ le_rfl)
    simpa only [add_sub_cancel] using hup
  · refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
    have hγ_cd : ContDiffOn ℝ 1 γ (Set.Icc 0 1) := contMDiffOn_iff_contDiffOn.mp hγ
    let L : EuclideanSpace ℝ ιx →L[ℝ] EuclideanSpace ℝ ιx := Matrix.toEuclideanCLM (𝕜 := ℝ) Θ₀
    have hLγ : ContDiffOn ℝ 1 (L ∘ γ) (Set.Icc 0 1) := L.contDiff.comp_contDiffOn hγ_cd
    have hsub := eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hLγ zero_le_one
    have hdiff_end : (L ∘ γ) 1 - (L ∘ γ) 0 = Θ₀.toEuclideanLin (y - x) := by
      simp only [Function.comp_apply, h0, h1, ← map_sub]
      rfl
    rw [hdiff_end] at hsub
    refine hsub.trans_eq ?_
    rw [pathELength_eq_lintegral_mfderivWithin_Icc]
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    rw [theta_tangent_enorm_eq (fun _ ↦ Θ₀) hΘ_smooth hΘ_unit (γ t)]
    have hu : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t :=
      uniqueDiffOn_Icc zero_lt_one t ht
    have hd : DifferentiableWithinAt ℝ γ (Set.Icc 0 1) t :=
      hγ_cd.differentiableOn one_ne_zero t ht
    have hcomp_fd : fderivWithin ℝ (L ∘ γ) (Set.Icc 0 1) t =
        L.comp (fderivWithin ℝ γ (Set.Icc 0 1) t) :=
      (L.hasFDerivAt.comp_hasFDerivWithinAt t hd.hasFDerivWithinAt).fderivWithin hu
    have hderiv : derivWithin (L ∘ γ) (Set.Icc 0 1) t =
        Θ₀.toEuclideanLin (fderivWithin ℝ γ (Set.Icc 0 1) t 1) := by
      rw [← fderivWithin_derivWithin, hcomp_fd, ContinuousLinearMap.comp_apply]
      rfl
    have hmf : NormedSpace.fromTangentSpace (γ t)
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ ιx) γ (Set.Icc 0 1) t 1) =
        fderivWithin ℝ γ (Set.Icc 0 1) t 1 := by
      rw [mfderivWithin_eq_fderivWithin]
      rfl
    rw [hderiv, hmf]

end RiemannianDistance

/-! ### Disturbed and Undisturbed Discrete-Time Trajectories -/

section Trajectories

variable {ιx : Type*}

/-- Discrete-time state trajectory `x_{k+1} = Φ(x_k) + w_k` of a map `Φ` subject to additive
disturbance `w : ℕ → EuclideanSpace ℝ ιx` starting from `x₀`. -/
noncomputable def disturbedTraj (Φ : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιx)
    (x₀ : EuclideanSpace ℝ ιx) (w : ℕ → EuclideanSpace ℝ ιx) : ℕ → EuclideanSpace ℝ ιx :=
  Nat.rec x₀ fun k xk ↦ Φ xk + w k

/-- Definitional formula for `disturbedTraj`. -/
theorem disturbedTraj_def (Φ : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιx)
    (x₀ : EuclideanSpace ℝ ιx) (w : ℕ → EuclideanSpace ℝ ιx) :
    disturbedTraj Φ x₀ w = Nat.rec x₀ fun k xk ↦ Φ xk + w k := by
  rfl

/-- Initial state of `disturbedTraj`. -/
@[simp, grind =]
theorem disturbedTraj_zero (Φ : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιx)
    (x₀ : EuclideanSpace ℝ ιx) (w : ℕ → EuclideanSpace ℝ ιx) :
    disturbedTraj Φ x₀ w 0 = x₀ := by
  rfl

/-- One-step recurrence of `disturbedTraj`. -/
@[simp, grind =]
theorem disturbedTraj_succ (Φ : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιx)
    (x₀ : EuclideanSpace ℝ ιx) (w : ℕ → EuclideanSpace ℝ ιx) (k : ℕ) :
    disturbedTraj Φ x₀ w (k + 1) = Φ (disturbedTraj Φ x₀ w k) + w k := by
  rfl

/-- Undisturbed discrete-time reference trajectory `x*_{k+1} = Φ(x*_k)` starting from `xStar₀`. -/
noncomputable def undisturbedTraj (Φ : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιx)
    (xStar₀ : EuclideanSpace ℝ ιx) : ℕ → EuclideanSpace ℝ ιx :=
  Nat.rec xStar₀ fun _ xk ↦ Φ xk

/-- Definitional formula for `undisturbedTraj`. -/
theorem undisturbedTraj_def (Φ : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιx)
    (xStar₀ : EuclideanSpace ℝ ιx) :
    undisturbedTraj Φ xStar₀ = Nat.rec xStar₀ fun _ xk ↦ Φ xk := by
  rfl

/-- Initial state of `undisturbedTraj`. -/
@[simp, grind =]
theorem undisturbedTraj_zero (Φ : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιx)
    (xStar₀ : EuclideanSpace ℝ ιx) :
    undisturbedTraj Φ xStar₀ 0 = xStar₀ := by
  rfl

/-- One-step recurrence of `undisturbedTraj`. -/
@[simp, grind =]
theorem undisturbedTraj_succ (Φ : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιx)
    (xStar₀ : EuclideanSpace ℝ ιx) (k : ℕ) :
    undisturbedTraj Φ xStar₀ (k + 1) = Φ (undisturbedTraj Φ xStar₀ k) := by
  rfl

/-- With zero disturbance, `disturbedTraj` reduces to `undisturbedTraj`. -/
@[simp]
theorem disturbedTraj_zero_disturbance (Φ : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιx)
    (x₀ : EuclideanSpace ℝ ιx) (k : ℕ) :
    disturbedTraj Φ x₀ (fun _ ↦ 0) k = undisturbedTraj Φ x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

end Trajectories

/-! ### Discrete-Time Contraction with Additive Disturbance -/

section ContractionDisturbance

variable {ιx ιu ιuBar ιyBar ιy : Type*}
variable [Fintype ιx] [DecidableEq ιx]

/-- Disturbed closed-loop SSM trajectory $x_{k+1} = A x_k + B \mathcal{S}_u(K x_k) + w_k$ under
linear state feedback $u_k = K x_k$. -/
noncomputable def StructuredStateSpace.disturbedClosedLoopTraj
    [Fintype ιuBar] [DecidableEq ιuBar]
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy) (K : Matrix ιu ιx ℝ)
    (x₀ : EuclideanSpace ℝ ιx) (w : ℕ → EuclideanSpace ℝ ιx) : ℕ → EuclideanSpace ℝ ιx :=
  disturbedTraj (ssm.closedLoopMap K) x₀ w

/-- Definitional formula for `StructuredStateSpace.disturbedClosedLoopTraj`. -/
theorem StructuredStateSpace.disturbedClosedLoopTraj_def
    [Fintype ιuBar] [DecidableEq ιuBar]
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy) (K : Matrix ιu ιx ℝ)
    (x₀ : EuclideanSpace ℝ ιx) (w : ℕ → EuclideanSpace ℝ ιx) :
    ssm.disturbedClosedLoopTraj K x₀ w = disturbedTraj (ssm.closedLoopMap K) x₀ w := by
  rfl

/-- Initial state of `StructuredStateSpace.disturbedClosedLoopTraj`. -/
@[simp, grind =]
theorem StructuredStateSpace.disturbedClosedLoopTraj_zero
    [Fintype ιuBar] [DecidableEq ιuBar]
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy) (K : Matrix ιu ιx ℝ)
    (x₀ : EuclideanSpace ℝ ιx) (w : ℕ → EuclideanSpace ℝ ιx) :
    ssm.disturbedClosedLoopTraj K x₀ w 0 = x₀ := by
  rfl

/-- One-step recurrence of `StructuredStateSpace.disturbedClosedLoopTraj` matching
$x_{k+1} = A x_k + B \mathcal{S}_u(K x_k) + w_k$. -/
theorem StructuredStateSpace.disturbedClosedLoopTraj_succ
    [Fintype ιuBar] [DecidableEq ιuBar]
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy) (K : Matrix ιu ιx ℝ)
    (x₀ : EuclideanSpace ℝ ιx) (w : ℕ → EuclideanSpace ℝ ιx) (k : ℕ) :
    ssm.disturbedClosedLoopTraj K x₀ w (k + 1) =
      ssm.A.toEuclideanLin (ssm.disturbedClosedLoopTraj K x₀ w k) +
        ssm.B.toEuclideanLin (ssm.Su (K.toEuclideanLin (ssm.disturbedClosedLoopTraj K x₀ w k))) +
        w k := by
  rw [StructuredStateSpace.disturbedClosedLoopTraj_def, disturbedTraj_succ,
    StructuredStateSpace.closedLoopMap_def, StructuredStateSpace.stateStep_def]

/-- Differential contraction `‖Θ (Φ x) * fderivMatrix Φ x * (Θ x)⁻¹‖ ≤ ρ` implies global
Riemannian distance contraction `d_M(Φ x, Φ y) ≤ ρ * d_M(x, y)`. -/
theorem thetaRiemannianDist_map_le
    (Φ : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιx)
    (hΦ : ContDiff ℝ (1 : ℕ∞) Φ)
    (Θ : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ)
    (hΘ_smooth : ContDiff ℝ ∞ Θ) (hΘ_unit : ∀ x, IsUnit (Θ x))
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF : ∀ x, ‖Θ (Φ x) * fderivMatrix Φ x * (Θ x)⁻¹‖ ≤ ρ)
    (x y : EuclideanSpace ℝ ιx) :
    thetaRiemannianDist Θ hΘ_smooth hΘ_unit (Φ x) (Φ y) ≤
      ρ * thetaRiemannianDist Θ hΘ_smooth hΘ_unit x y := by
  have hxy_fin := theta_riemannianEDist_ne_top Θ hΘ_smooth hΘ_unit x y
  let _ : RiemannianBundle
      (fun z : EuclideanSpace ℝ ιx ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ιx) z) :=
    ⟨(thetaRiemannianMetric Θ hΘ_smooth hΘ_unit).toRiemannianMetric⟩
  have hed_bound : ∀ δ : ℝ, 0 < δ →
      thetaRiemannianDist Θ hΘ_smooth hΘ_unit (Φ x) (Φ y) ≤
        ρ * (thetaRiemannianDist Θ hΘ_smooth hΘ_unit x y + δ) := by
    intro δ hδ
    let r : ENNReal := riemannianEDist 𝓘(ℝ, EuclideanSpace ℝ ιx) x y + ENNReal.ofReal δ
    have hr_lt : riemannianEDist 𝓘(ℝ, EuclideanSpace ℝ ιx) x y < r := by
      have hpos : 0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
      exact ENNReal.lt_add_right hxy_fin hpos.ne'
    obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hr_lt
    have hΦ_md : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ ιx) 𝓘(ℝ, EuclideanSpace ℝ ιx) 1 Φ :=
      contMDiff_iff_contDiff.mpr hΦ
    have hΦγ : CMDiff[Set.Icc 0 1] 1 (Φ ∘ γ) := hΦ_md.comp_contMDiffOn hγ
    have hγ_cd : ContDiffOn ℝ 1 γ (Set.Icc 0 1) := contMDiffOn_iff_contDiffOn.mp hγ
    have hpoint : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ ιx) (Φ ∘ γ) t 1‖ₑ ≤
          ENNReal.ofReal ρ * ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ ιx) γ t 1‖ₑ := by
      intro t ht
      have hγ_at : DifferentiableAt ℝ γ t :=
        (hγ_cd.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero
      have hΦ_at : DifferentiableAt ℝ Φ (γ t) :=
        (hΦ.contDiffAt (x := γ t)).differentiableAt one_ne_zero
      have hvel_γ : NormedSpace.fromTangentSpace (γ t)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ ιx) γ t 1) = fderiv ℝ γ t (1 : ℝ) := by
        rw [mfderiv_eq_fderiv]
        rfl
      have hvel_Φγ : NormedSpace.fromTangentSpace (Φ (γ t))
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ ιx) (Φ ∘ γ) t 1) =
          (fderivMatrix Φ (γ t)).toEuclideanLin (fderiv ℝ γ t (1 : ℝ)) := by
        have hcomp_eq : NormedSpace.fromTangentSpace (Φ (γ t))
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ ιx) (Φ ∘ γ) t 1) =
            fderiv ℝ (Φ ∘ γ) t (1 : ℝ) := by
          rw [mfderiv_eq_fderiv]
          rfl
        rw [hcomp_eq, fderiv_comp t hΦ_at hγ_at, ContinuousLinearMap.comp_apply,
          toEuclideanLin_fderivMatrix]
        rfl
      rw [theta_tangent_enorm_eq Θ hΘ_smooth hΘ_unit (Φ (γ t)),
        theta_tangent_enorm_eq Θ hΘ_smooth hΘ_unit (γ t), hvel_Φγ, hvel_γ]
      set z := γ t
      set v := fderiv ℝ γ t (1 : ℝ)
      let Fz : Matrix ιx ιx ℝ := Θ (Φ z) * fderivMatrix Φ z * (Θ z)⁻¹
      have hinv : (Θ z)⁻¹ * Θ z = 1 :=
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det (Θ z)).mp (hΘ_unit z))
      have hmul : (Θ (Φ z)).toEuclideanLin ((fderivMatrix Φ z).toEuclideanLin v) =
          Fz.toEuclideanLin ((Θ z).toEuclideanLin v) := by
        apply WithLp.ofLp_injective 2
        change Θ (Φ z) *ᵥ (fderivMatrix Φ z *ᵥ v.ofLp) = Fz *ᵥ (Θ z *ᵥ v.ofLp)
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        have hmat : Fz * Θ z = Θ (Φ z) * fderivMatrix Φ z := by
          dsimp only [Fz]
          rw [Matrix.mul_assoc _ ((Θ z)⁻¹) (Θ z), hinv, Matrix.mul_one]
        rw [hmat]
      have hreal : ‖(Θ (Φ z)).toEuclideanLin ((fderivMatrix Φ z).toEuclideanLin v)‖ ≤
          ρ * ‖(Θ z).toEuclideanLin v‖ := by
        rw [hmul]
        have hop : ‖Fz.toEuclideanLin ((Θ z).toEuclideanLin v)‖ ≤
            ‖Fz‖ * ‖(Θ z).toEuclideanLin v‖ :=
          Fz.l2_opNorm_mulVec ((Θ z).toEuclideanLin v)
        exact hop.trans (mul_le_mul_of_nonneg_right (hF z) (norm_nonneg _))
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hρ]
      exact ENNReal.ofReal_le_ofReal hreal
    have hlen_Φγ :
        riemannianEDist 𝓘(ℝ, EuclideanSpace ℝ ιx) (Φ x) (Φ y) ≤ ENNReal.ofReal ρ * r := by
      calc
        riemannianEDist 𝓘(ℝ, EuclideanSpace ℝ ιx) (Φ x) (Φ y) ≤
            pathELength 𝓘(ℝ, EuclideanSpace ℝ ιx) (Φ ∘ γ) 0 1 :=
          riemannianEDist_le_pathELength hΦγ (by simp [h0]) (by simp [h1]) zero_le_one
        _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1,
              ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ ιx) (Φ ∘ γ) t 1‖ₑ :=
          pathELength_eq_lintegral_mfderiv_Ioo
        _ ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1,
              ENNReal.ofReal ρ * ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ ιx) γ t 1‖ₑ :=
          setLIntegral_mono' measurableSet_Ioo hpoint
        _ = ENNReal.ofReal ρ *
              ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ ιx) γ t 1‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal ρ * pathELength 𝓘(ℝ, EuclideanSpace ℝ ιx) γ 0 1 := by
          rw [pathELength_eq_lintegral_mfderiv_Ioo]
        _ ≤ ENNReal.ofReal ρ * r := by gcongr
    have hr_fin : r ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hxy_fin, ENNReal.ofReal_ne_top⟩
    have hprod_fin : ENNReal.ofReal ρ * r ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr_fin
    have htoReal := ENNReal.toReal_mono hprod_fin hlen_Φγ
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ,
      ENNReal.toReal_add hxy_fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at htoReal
    exact htoReal
  by_contra hnot
  push Not at hnot
  by_cases hρ0 : ρ = 0
  · subst hρ0
    have h0 := hed_bound 1 zero_lt_one
    linarith
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
    set diff := thetaRiemannianDist Θ hΘ_smooth hΘ_unit (Φ x) (Φ y) -
        ρ * thetaRiemannianDist Θ hΘ_smooth hΘ_unit x y
    have hdiff_pos : 0 < diff := sub_pos.mpr hnot
    have hb := hed_bound (diff / (2 * ρ)) (by positivity)
    have hmul_eq : ρ * (diff / (2 * ρ)) = diff / 2 := by
      field_simp [hρ_pos.ne']
    linarith

/-- Uniform spectral-norm bound `‖Θ x‖ ≤ cΘ` controls the Riemannian distance of an additive
perturbation: `d_M(z + w, z) ≤ cΘ * ‖w‖`. -/
theorem thetaRiemannianDist_add_right_le
    (Θ : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ)
    (hΘ_smooth : ContDiff ℝ ∞ Θ) (hΘ_unit : ∀ x, IsUnit (Θ x))
    {cΘ : ℝ} (hΘ_norm : ∀ x, ‖Θ x‖ ≤ cΘ)
    (z w : EuclideanSpace ℝ ιx) :
    thetaRiemannianDist Θ hΘ_smooth hΘ_unit (z + w) z ≤ cΘ * ‖w‖ := by
  have hcΘ : 0 ≤ cΘ := (norm_nonneg (Θ 0)).trans (hΘ_norm 0)
  rw [thetaRiemannianDist_comm]
  have hed := theta_riemannianEDist_add_le Θ hΘ_smooth hΘ_unit z w
    (B := ENNReal.ofReal (cΘ * ‖w‖)) fun t _ ↦ by
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      exact ((Θ (z + t • w)).l2_opNorm_mulVec w).trans
        (mul_le_mul_of_nonneg_right (hΘ_norm (z + t • w)) (norm_nonneg w))
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
  rw [thetaRiemannianDist_def]
  rwa [ENNReal.toReal_ofReal (mul_nonneg hcΘ (norm_nonneg w))] at htoReal

/-- State-dependent Riemannian discrete-time contraction with disturbance: if `Φ` is $C^1$,
`Θ(x)` is smooth and invertible everywhere with `‖Θ (Φ x) * fderivMatrix Φ x * (Θ x)⁻¹‖ ≤ ρ`
(`0 ≤ ρ`) and `‖Θ x‖ ≤ cΘ`, then along any disturbed trajectory `x_{k+1} = Φ(x_k) + w_k` and
undisturbed trajectory `x*_{k+1} = Φ(x*_k)`,
$d_M(x_{k+1}, x^*_{k+1}) \le \rho \, d_M(x_k, x^*_k) + c_\Theta \|w_k\|$. -/
theorem riemannianDist_contraction_disturbance
    (Φ : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιx)
    (hΦ : ContDiff ℝ (1 : ℕ∞) Φ)
    (Θ : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ)
    (hΘ_smooth : ContDiff ℝ ∞ Θ) (hΘ_unit : ∀ x, IsUnit (Θ x))
    {ρ cΘ : ℝ} (hρ : 0 ≤ ρ)
    (hF : ∀ x, ‖Θ (Φ x) * fderivMatrix Φ x * (Θ x)⁻¹‖ ≤ ρ)
    (hΘ_norm : ∀ x, ‖Θ x‖ ≤ cΘ)
    (x₀ xStar₀ : EuclideanSpace ℝ ιx) (w : ℕ → EuclideanSpace ℝ ιx) (k : ℕ) :
    thetaRiemannianDist Θ hΘ_smooth hΘ_unit
        (disturbedTraj Φ x₀ w (k + 1)) (undisturbedTraj Φ xStar₀ (k + 1)) ≤
      ρ * thetaRiemannianDist Θ hΘ_smooth hΘ_unit
        (disturbedTraj Φ x₀ w k) (undisturbedTraj Φ xStar₀ k) + cΘ * ‖w k‖ := by
  rw [disturbedTraj_succ, undisturbedTraj_succ]
  set xk := disturbedTraj Φ x₀ w k
  set xSk := undisturbedTraj Φ xStar₀ k
  calc
    thetaRiemannianDist Θ hΘ_smooth hΘ_unit (Φ xk + w k) (Φ xSk)
      ≤ thetaRiemannianDist Θ hΘ_smooth hΘ_unit (Φ xk + w k) (Φ xk) +
          thetaRiemannianDist Θ hΘ_smooth hΘ_unit (Φ xk) (Φ xSk) :=
      thetaRiemannianDist_triangle Θ hΘ_smooth hΘ_unit (Φ xk + w k) (Φ xk) (Φ xSk)
    _ ≤ cΘ * ‖w k‖ + ρ * thetaRiemannianDist Θ hΘ_smooth hΘ_unit xk xSk :=
      add_le_add
        (thetaRiemannianDist_add_right_le Θ hΘ_smooth hΘ_unit hΘ_norm (Φ xk) (w k))
        (thetaRiemannianDist_map_le Φ hΦ Θ hΘ_smooth hΘ_unit hρ hF xk xSk)
    _ = ρ * thetaRiemannianDist Θ hΘ_smooth hΘ_unit xk xSk + cΘ * ‖w k‖ := add_comm _ _

/-- Closed-loop SSM smoothness helper: if the input scaffolding `ssm.Su` is $C^1$, then the
closed-loop map `ssm.closedLoopMap K` is $C^1$. -/
theorem StructuredStateSpace.contDiff_closedLoopMap
    [Fintype ιuBar] [DecidableEq ιuBar] [Fintype ιu]
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy) (K : Matrix ιu ιx ℝ)
    (hSu : ContDiff ℝ (1 : ℕ∞) ssm.Su) :
    ContDiff ℝ (1 : ℕ∞) (ssm.closedLoopMap K) := by
  have hA : ContDiff ℝ (1 : ℕ∞) (fun x ↦ ssm.A.toEuclideanLin x) :=
    ssm.A.toEuclideanLin.toContinuousLinearMap.contDiff
  have hB : ContDiff ℝ (1 : ℕ∞) (fun v ↦ ssm.B.toEuclideanLin v) :=
    ssm.B.toEuclideanLin.toContinuousLinearMap.contDiff
  have hK : ContDiff ℝ (1 : ℕ∞) (fun x ↦ K.toEuclideanLin x) :=
    K.toEuclideanLin.toContinuousLinearMap.contDiff
  have hcomp : ContDiff ℝ (1 : ℕ∞)
      (fun x ↦ ssm.A.toEuclideanLin x + ssm.B.toEuclideanLin (ssm.Su (K.toEuclideanLin x))) :=
    hA.add (hB.comp (hSu.comp hK))
  convert hcomp using 1
  ext x i
  rw [StructuredStateSpace.closedLoopMap_def, StructuredStateSpace.stateStep_def]

/-- Discrete-time contraction with disturbance on a structured state-space model: for
$x_{k+1} = A x_k + B \mathcal{S}_u(K x_k) + w_k$, undisturbed reference
$x^*_{k+1} = A x^*_k + B \mathcal{S}_u(K x^*_k)$, and constant metric factor $\Theta$
($M = \Theta^\top \Theta \succ 0$) satisfying $\|\Theta \frac{\partial \Phi}{\partial x}(x)
\Theta^{-1}\| \le \rho$ and $\|\Theta\| \le c_\Theta$, the Riemannian distance satisfies
$d_{k+1} \le \rho d_k + c_\Theta \|w_k\|$ for all $k$. -/
theorem dt_contraction_disturbance
    [Fintype ιuBar] [DecidableEq ιuBar] [Fintype ιu]
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy) (K : Matrix ιu ιx ℝ)
    (hSu : ContDiff ℝ (1 : ℕ∞) ssm.Su)
    {Θ : Matrix ιx ιx ℝ} (hΘ : IsUnit Θ)
    {ρ cΘ : ℝ} (hρ : 0 ≤ ρ)
    (hF : ∀ x, ‖Θ * fderivMatrix (ssm.closedLoopMap K) x * Θ⁻¹‖ ≤ ρ)
    (hΘ_norm : ‖Θ‖ ≤ cΘ)
    (x₀ xStar₀ : EuclideanSpace ℝ ιx) (w : ℕ → EuclideanSpace ℝ ιx) (k : ℕ) :
    thetaRiemannianDist (fun _ ↦ Θ) contDiff_const (fun _ ↦ hΘ)
        (ssm.disturbedClosedLoopTraj K x₀ w (k + 1))
        (undisturbedTraj (ssm.closedLoopMap K) xStar₀ (k + 1)) ≤
      ρ * thetaRiemannianDist (fun _ ↦ Θ) contDiff_const (fun _ ↦ hΘ)
        (ssm.disturbedClosedLoopTraj K x₀ w k)
        (undisturbedTraj (ssm.closedLoopMap K) xStar₀ k) + cΘ * ‖w k‖ :=
  riemannianDist_contraction_disturbance
    (ssm.closedLoopMap K) (ssm.contDiff_closedLoopMap K hSu)
    (fun _ ↦ Θ) contDiff_const (fun _ ↦ hΘ) hρ hF (fun _ ↦ hΘ_norm) x₀ xStar₀ w k

/-- Incremental weighted-norm one-step disturbance bound keeping the exact weighted disturbance
term `‖Θ.toEuclideanLin (w k)‖`, valid for arbitrary (possibly non-differentiable) maps `Φ`. -/
theorem weightedNorm_contraction_disturbance_of_incremental_exact
    (Φ : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιx)
    (Θ : Matrix ιx ιx ℝ) {ρ : ℝ}
    (hΦ_inc : ∀ x y, ‖Θ.toEuclideanLin (Φ x - Φ y)‖ ≤ ρ * ‖Θ.toEuclideanLin (x - y)‖)
    (x₀ xStar₀ : EuclideanSpace ℝ ιx) (w : ℕ → EuclideanSpace ℝ ιx) (k : ℕ) :
    ‖Θ.toEuclideanLin (disturbedTraj Φ x₀ w (k + 1) - undisturbedTraj Φ xStar₀ (k + 1))‖ ≤
      ρ * ‖Θ.toEuclideanLin (disturbedTraj Φ x₀ w k - undisturbedTraj Φ xStar₀ k)‖ +
        ‖Θ.toEuclideanLin (w k)‖ := by
  rw [disturbedTraj_succ, undisturbedTraj_succ]
  set xk := disturbedTraj Φ x₀ w k
  set xSk := undisturbedTraj Φ xStar₀ k
  have hsplit : Φ xk + w k - Φ xSk = (Φ xk - Φ xSk) + w k :=
    add_sub_right_comm (Φ xk) (w k) (Φ xSk)
  rw [hsplit, map_add]
  exact (norm_add_le _ _).trans
    (add_le_add_left (hΦ_inc xk xSk) ‖Θ.toEuclideanLin (w k)‖)

/-- Incremental constant-metric disturbance contraction bound for arbitrary (possibly non-smooth,
e.g. leaky-ReLU) closed-loop maps `Φ`: if `‖Θ‖ ≤ cΘ` and
`‖Θ (Φ x - Φ y)‖ ≤ ρ * ‖Θ (x - y)‖` for all `x, y`, then
`‖Θ (x_{k+1} - x*_{k+1})‖ ≤ ρ * ‖Θ (x_k - x*_k)‖ + cΘ * ‖w_k‖`. -/
theorem weightedNorm_contraction_disturbance_of_incremental
    (Φ : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιx)
    (Θ : Matrix ιx ιx ℝ) {ρ cΘ : ℝ}
    (hΘ_norm : ‖Θ‖ ≤ cΘ)
    (hΦ_inc : ∀ x y, ‖Θ.toEuclideanLin (Φ x - Φ y)‖ ≤ ρ * ‖Θ.toEuclideanLin (x - y)‖)
    (x₀ xStar₀ : EuclideanSpace ℝ ιx) (w : ℕ → EuclideanSpace ℝ ιx) (k : ℕ) :
    ‖Θ.toEuclideanLin (disturbedTraj Φ x₀ w (k + 1) - undisturbedTraj Φ xStar₀ (k + 1))‖ ≤
      ρ * ‖Θ.toEuclideanLin (disturbedTraj Φ x₀ w k - undisturbedTraj Φ xStar₀ k)‖ +
        cΘ * ‖w k‖ := by
  refine (weightedNorm_contraction_disturbance_of_incremental_exact
    Φ Θ hΦ_inc x₀ xStar₀ w k).trans ?_
  have hw : ‖Θ.toEuclideanLin (w k)‖ ≤ cΘ * ‖w k‖ :=
    (Θ.l2_opNorm_mulVec (w k)).trans (mul_le_mul_of_nonneg_right hΘ_norm (norm_nonneg (w k)))
  linarith

end ContractionDisturbance

/-! ### Discrete Convolution and Uniform Exponential Decay Bounds -/

section DiscreteConvolution

/-- Discrete variation-of-constants inequality: if `0 ≤ ρ` and `d (k + 1) ≤ ρ * d k + v k` for
every `k`, then $d_k \le \rho^k d_0 + \sum_{i=0}^{k-1} \rho^{k - 1 - i} v_i$. -/
theorem le_pow_mul_add_sum_of_one_step {d v : ℕ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ k, d (k + 1) ≤ ρ * d k + v k) (k : ℕ) :
    d k ≤ ρ ^ k * d 0 + ∑ i ∈ Finset.range k, ρ ^ (k - 1 - i) * v i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : ρ * d k ≤ ρ * (ρ ^ k * d 0 + ∑ i ∈ Finset.range k, ρ ^ (k - 1 - i) * v i) :=
      mul_le_mul_of_nonneg_left ih hρ
    have hsum : ρ * ∑ i ∈ Finset.range k, ρ ^ (k - 1 - i) * v i + v k =
        ∑ i ∈ Finset.range (k + 1), ρ ^ (k - i) * v i := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k := Finset.mem_range.mp hi
      have hexp : k - 1 - i + 1 = k - i := by omega
      calc
        ρ * (ρ ^ (k - 1 - i) * v i) = ρ ^ (k - 1 - i + 1) * v i := by rw [pow_succ', mul_assoc]
        _ = ρ ^ (k - i) * v i := by rw [hexp]
    calc
      d (k + 1) ≤ ρ * d k + v k := hstep k
      _ ≤ ρ * (ρ ^ k * d 0 + ∑ i ∈ Finset.range k, ρ ^ (k - 1 - i) * v i) + v k :=
        add_le_add_left hmul (v k)
      _ = ρ ^ (k + 1) * d 0 + (ρ * ∑ i ∈ Finset.range k, ρ ^ (k - 1 - i) * v i + v k) := by
        rw [pow_succ']
        ring
      _ = ρ ^ (k + 1) * d 0 + ∑ i ∈ Finset.range (k + 1), ρ ^ (k + 1 - 1 - i) * v i := by
        simp only [Nat.add_sub_cancel, hsum]

/-- Geometric-disturbance convolution bound: if `0 ≤ ρ_c` and
`d (k + 1) ≤ ρ_c * d k + c * ρ_o ^ k` for all `k`, then
$d_k \le \rho_c^k d_0 + c \sum_{i=0}^{k-1} \rho_c^{k - 1 - i} \rho_o^i$. -/
theorem le_pow_mul_add_geometric_sum_of_one_step {d : ℕ → ℝ} {ρ_c ρ_o c : ℝ} (hρ_c : 0 ≤ ρ_c)
    (hstep : ∀ k, d (k + 1) ≤ ρ_c * d k + c * ρ_o ^ k) (k : ℕ) :
    d k ≤ ρ_c ^ k * d 0 + c * ∑ i ∈ Finset.range k, ρ_c ^ (k - 1 - i) * ρ_o ^ i := by
  refine (le_pow_mul_add_sum_of_one_step hρ_c hstep k).trans_eq ?_
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Uniform exponential decay of a contracting recurrence driven by an exponentially decaying
disturbance: for any contraction rates `ρ_c, ρ_o ∈ (0, 1)`, setting
`γ = (max ρ_c ρ_o + 1) / 2 ∈ (0, 1)`, there exists an explicit constant `K > 0` depending only on
`(ρ_c, ρ_o)` such that whenever `0 ≤ d 0`, `0 ≤ c`, and
`∀ k, d (k + 1) ≤ ρ_c * d k + c * ρ_o ^ k`, one has `d k ≤ K * (d 0 + c) * γ ^ k` for all `k`. -/
theorem exists_geometric_bound_of_contraction_disturbance {ρ_c ρ_o : ℝ}
    (hρ_c : ρ_c ∈ Set.Ioo (0 : ℝ) 1) (hρ_o : ρ_o ∈ Set.Ioo (0 : ℝ) 1) :
    let γ := (max ρ_c ρ_o + 1) / 2
    γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ K : ℝ, 0 < K ∧
        ∀ (d : ℕ → ℝ) (c : ℝ), 0 ≤ d 0 → 0 ≤ c →
          (∀ k, d (k + 1) ≤ ρ_c * d k + c * ρ_o ^ k) →
          ∀ k, d k ≤ K * (d 0 + c) * γ ^ k := by
  set r := max ρ_c ρ_o
  have hr_pos : 0 < r := lt_max_of_lt_left hρ_c.1
  have hr_lt : r < 1 := max_lt hρ_c.2 hρ_o.2
  dsimp only
  set γ := (r + 1) / 2
  have hγ_gt : r < γ := by dsimp [γ]; linarith
  have hγ_lt : γ < 1 := by dsimp [γ]; linarith
  have hγ_pos : 0 < γ := hr_pos.trans hγ_gt
  refine ⟨⟨hγ_pos, hγ_lt⟩, 2 / (1 - r), by positivity, ?_⟩
  intro d c hd0 hc hstep k
  set K := 2 / (1 - r)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have hK_ge_one : 1 ≤ K := by
    dsimp [K]
    rw [le_div_iff₀ h1r_pos]
    linarith
  have hconv := le_pow_mul_add_geometric_sum_of_one_step hρ_c.1.le hstep k
  have hterm1 : ρ_c ^ k * d 0 ≤ K * d 0 * γ ^ k := by
    have hpow : ρ_c ^ k ≤ γ ^ k :=
      pow_le_pow_left₀ hρ_c.1.le ((le_max_left ρ_c ρ_o).trans hγ_gt.le) k
    calc
      ρ_c ^ k * d 0 ≤ γ ^ k * d 0 := mul_le_mul_of_nonneg_right hpow hd0
      _ = 1 * (d 0 * γ ^ k) := by ring
      _ ≤ K * (d 0 * γ ^ k) :=
        mul_le_mul_of_nonneg_right hK_ge_one (mul_nonneg hd0 (pow_nonneg hγ_pos.le k))
      _ = K * d 0 * γ ^ k := by ring
  have hterm2 : c * ∑ i ∈ Finset.range k, ρ_c ^ (k - 1 - i) * ρ_o ^ i ≤ K * c * γ ^ k := by
    cases k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, mul_one]
      exact mul_nonneg (by positivity) hc
    | succ m =>
      have hsum_le : ∑ i ∈ Finset.range (m + 1), ρ_c ^ (m + 1 - 1 - i) * ρ_o ^ i ≤
          (m + 1 : ℝ) * r ^ m := by
        have hcard : ∑ _ ∈ Finset.range (m + 1), r ^ m = (m + 1 : ℝ) * r ^ m := by
          simp [Finset.sum_const, nsmul_eq_mul]
        rw [← hcard]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 : ρ_c ^ (m - i) ≤ r ^ (m - i) :=
          pow_le_pow_left₀ hρ_c.1.le (le_max_left ρ_c ρ_o) (m - i)
        have h2 : ρ_o ^ i ≤ r ^ i :=
          pow_le_pow_left₀ hρ_o.1.le (le_max_right ρ_c ρ_o) i
        calc
          ρ_c ^ (m + 1 - 1 - i) * ρ_o ^ i = ρ_c ^ (m - i) * ρ_o ^ i := by simp
          _ ≤ r ^ (m - i) * r ^ i :=
            mul_le_mul h1 h2 (pow_nonneg hρ_o.1.le i) (pow_nonneg hr_pos.le (m - i))
          _ = r ^ (m - i + i) := (pow_add r (m - i) i).symm
          _ = r ^ m := by rw [Nat.sub_add_cancel him]
      let δ : ℝ := (γ - r) / r
      have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hγ_gt) hr_pos
      have hbern : (m + 1 : ℝ) * δ ≤ (1 + δ) ^ (m + 1) := by
        have hb := one_add_mul_le_pow (a := δ) (by linarith) (m + 1)
        push_cast at hb
        linarith
      have h1δ_r : (1 + δ) * r = γ := by
        dsimp [δ]
        field_simp [hr_pos.ne']
        ring
      have hδr_eq : δ * r = (1 - r) / 2 := by
        dsimp [δ, γ]
        field_simp [hr_pos.ne']
        ring
      have hkr_le : (m + 1 : ℝ) * r ^ m ≤ K * γ ^ (m + 1) := by
        have hmul_r : ((m + 1 : ℝ) * δ) * r ^ (m + 1) ≤ (1 + δ) ^ (m + 1) * r ^ (m + 1) :=
          mul_le_mul_of_nonneg_right hbern (pow_nonneg hr_pos.le (m + 1))
        have hrhs : (1 + δ) ^ (m + 1) * r ^ (m + 1) = γ ^ (m + 1) := by
          rw [← mul_pow, h1δ_r]
        have hlhs : ((m + 1 : ℝ) * δ) * r ^ (m + 1) =
            ((1 - r) / 2) * ((m + 1 : ℝ) * r ^ m) := by
          rw [pow_succ, show ((m + 1 : ℝ) * δ) * (r ^ m * r) =
            (δ * r) * ((m + 1 : ℝ) * r ^ m) by ring, hδr_eq]
        rw [hrhs, hlhs] at hmul_r
        dsimp [K]
        rw [div_mul_eq_mul_div, le_div_iff₀ h1r_pos]
        linarith
      calc
        c * ∑ i ∈ Finset.range (m + 1), ρ_c ^ (m + 1 - 1 - i) * ρ_o ^ i
          ≤ c * ((m + 1 : ℝ) * r ^ m) := mul_le_mul_of_nonneg_left hsum_le hc
        _ ≤ c * (K * γ ^ (m + 1)) := mul_le_mul_of_nonneg_left hkr_le hc
        _ = K * c * γ ^ (m + 1) := by ring
  calc
    d k ≤ ρ_c ^ k * d 0 + c * ∑ i ∈ Finset.range k, ρ_c ^ (k - 1 - i) * ρ_o ^ i := hconv
    _ ≤ K * d 0 * γ ^ k + K * c * γ ^ k := add_le_add hterm1 hterm2
    _ = K * (d 0 + c) * γ ^ k := by ring

end DiscreteConvolution

end Papers.arxiv_2604_07069
