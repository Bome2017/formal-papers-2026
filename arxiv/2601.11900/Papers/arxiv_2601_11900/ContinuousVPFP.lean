module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shiheng Zhang and Jingwei Hu, "A Separable and Asymptotic-Preserving Dynamical Low-Rank Method
for the Vlasov-Poisson-Fokker-Planck System", arXiv:2601.11900, DOI 10.1051/m2an/2026047,
https://arxiv.org/abs/2601.11900. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.FDeriv.Integral
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Continuous VPFP System and Dynamical Low-Rank Formulation
Continuous VPFP system and projector-splitting dynamical low-rank (DLR) formulation from Sections
1 and 2 of Shiheng Zhang and Jingwei Hu (`arXiv:2601.11900`).
## Main declarations
- **Local Maxwellian**: `localMaxwellian`, `localMaxwellian_def`, `localMaxwellian_pos`,
  `continuous_localMaxwellian`, `contDiff_localMaxwellian`, `integral_localMaxwellian_eq_one`,
  `integral_coord_mul_localMaxwellian`, `gradient_localMaxwellian`.
- **Operators & moments**: `velDiv`, `advectionOp`, `fokkerPlanckDriftDiffOp`,
  `fokkerPlanckMaxwellianOp`, `fokkerPlanckMaxwellianOp_eq_velDiv_flux`,
  `fokkerPlanckMaxwellianOp_eq_driftDiff_sub`, `fokkerPlanckMaxwellianOp_mul_localMaxwellian`,
  `vpfp_eq_iff_original`, `velDiv_neg_gradient_eq`, `integral_velDiv_eq_zero`,
  `integral_fokkerPlanckMaxwellianOp_eq_zero`, `macroDensity`, `macroCurrent`, `macroMomentumFlux`,
  `macroCurrent_mul_localMaxwellian`, `integral_coord_mul_fokkerPlanckMaxwellianOp`,
  `integral_smul_fokkerPlanckMaxwellianOp`, `continuity_eq_of_vpfp`, `momentum_eq_of_vpfp`,
  `macroDrift_eq_of_continuity_localMaxwellian`.
- **DLR & separability**: `lowRankExpansion`, `kMode`, `kFormExpansion`, `lMode`,
  `lFormExpansion`, `spatialInner`, `velInner`, `phaseInner`, `IsSpatialOrthonormal`,
  `IsVelOrthonormal`, `projBasisX`, `projBasisV`, `projXPhase`, `projVPhase`, `projXVPhase`,
  `contTangentProj`, `contTangentProj_lowRankExpansion`, `contTangentProj_add_kForm_lForm`,
  `contTangentProj_idem_on_sum`, `contTangentProj_idem`, `integral_advectionOp_kForm_mul`,
  `integral_advectionOp_lForm_mul`, `phaseInner_advectionOp_lowRank`, `IsProjectedDLR`,
  `IsContinuousKStep`, `IsContinuousSStep`, `IsContinuousLStep`.
- **1D1V rank-2 witnesses**: `nonvacuity_localMaxwellian_1d`,
  `nonvacuity_contTangentProj_lowRank_1d_rank2`, `nonvacuity_advection_separable_1d_rank2`.
## Source correspondence
- `revised.tex`: Section 1 and Section 2
  (, , , ,
  , , ,
  , , , ,
  , line 235).
-/

public section
noncomputable section
namespace Papers.arxiv_2601_11900
open MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff RealInnerProductSpace Topology
private abbrev coordProj {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

/-! ### 1. Local Maxwellian -/
section LocalMaxwellian
/-- Local Maxwellian `(2π)^(-d_v/2) exp(-‖v - E‖² / 2)`. -/
def localMaxwellian {d_v : ℕ} (E v : EuclideanSpace ℝ (Fin d_v)) : ℝ :=
  (2 * Real.pi) ^ (-(d_v : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖v - E‖ ^ 2)
/-- Unfolded definition of `localMaxwellian`. -/
theorem localMaxwellian_def {d_v : ℕ} (E v : EuclideanSpace ℝ (Fin d_v)) :
    localMaxwellian E v =
      (2 * Real.pi) ^ (-(d_v : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖v - E‖ ^ 2) := by
  rw [localMaxwellian]
/-- Strict positivity of `localMaxwellian`. -/
theorem localMaxwellian_pos {d_v : ℕ} (E v : EuclideanSpace ℝ (Fin d_v)) :
    0 < localMaxwellian E v := by
  rw [localMaxwellian_def]
  exact mul_pos (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _) (Real.exp_pos _)
/-- Non-vanishing of `localMaxwellian`. -/
theorem localMaxwellian_ne_zero {d_v : ℕ} (E v : EuclideanSpace ℝ (Fin d_v)) :
    localMaxwellian E v ≠ 0 := (localMaxwellian_pos E v).ne'
@[simp, grind =] theorem localMaxwellian_add_right {d_v : ℕ} (E v : EuclideanSpace ℝ (Fin d_v)) :
    localMaxwellian E (v + E) = localMaxwellian 0 v := by simp [localMaxwellian_def]
@[simp, grind =] theorem localMaxwellian_zero_neg {d_v : ℕ} (v : EuclideanSpace ℝ (Fin d_v)) :
    localMaxwellian 0 (-v) = localMaxwellian 0 v := by simp [localMaxwellian_def]
/-- Continuity of `localMaxwellian E` in velocity `v`. -/
theorem continuous_localMaxwellian {d_v : ℕ} (E : EuclideanSpace ℝ (Fin d_v)) :
    Continuous (localMaxwellian E) := by
  rw [show localMaxwellian E = fun v ↦ (2 * Real.pi) ^ (-(d_v : ℝ) / 2) *
    Real.exp (-(1 / 2 : ℝ) * ‖v - E‖ ^ 2) from funext (localMaxwellian_def E)]; fun_prop
/-- Smoothness (`C^n`) of `localMaxwellian E` in velocity `v`. -/
theorem contDiff_localMaxwellian {d_v : ℕ} (E : EuclideanSpace ℝ (Fin d_v)) {n : ℕ∞ω} :
    ContDiff ℝ n (localMaxwellian E) := by
  rw [show localMaxwellian E = fun v ↦ (2 * Real.pi) ^ (-(d_v : ℝ) / 2) *
    Real.exp (-(1 / 2 : ℝ) * ‖v - E‖ ^ 2) from funext (localMaxwellian_def E)]
  exact contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)))
private lemma localMaxwellian_zero_toLp_eq {d_v : ℕ} (x : Fin d_v → ℝ) :
    localMaxwellian (0 : EuclideanSpace ℝ (Fin d_v)) (WithLp.toLp 2 x) =
      (2 * Real.pi) ^ (-(d_v : ℝ) / 2) * ∏ i : Fin d_v, Real.exp (-(1 / 2 : ℝ) * (x i) ^ 2) := by
  rw [localMaxwellian_def, sub_zero, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
/-- Integrability of `localMaxwellian E` on `EuclideanSpace ℝ (Fin d_v)`. -/
theorem integrable_localMaxwellian {d_v : ℕ} (E : EuclideanSpace ℝ (Fin d_v)) :
    Integrable (localMaxwellian E) := by
  have h0 : Integrable (localMaxwellian (0 : EuclideanSpace ℝ (Fin d_v))) := by
    rw [← (PiLp.volume_preserving_toLp (Fin d_v)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    simp only [Function.comp_def, localMaxwellian_zero_toLp_eq]
    exact (Integrable.fintype_prod (f := fun (_ : Fin d_v) (t : ℝ) ↦
      Real.exp (-(1 / 2 : ℝ) * t ^ 2)) fun _ ↦ integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  rw [show localMaxwellian E = fun v ↦ localMaxwellian 0 (v - E) from by
    ext v; simp [localMaxwellian_def]]; exact h0.comp_sub_right E
/-- Normalization of the local Maxwellian: `∫ v, localMaxwellian E v = 1`. -/
theorem integral_localMaxwellian_eq_one {d_v : ℕ} (E : EuclideanSpace ℝ (Fin d_v)) :
    ∫ v : EuclideanSpace ℝ (Fin d_v), localMaxwellian E v = 1 := by
  have hshift : (∫ v : EuclideanSpace ℝ (Fin d_v), localMaxwellian E v) =
      ∫ v : EuclideanSpace ℝ (Fin d_v), localMaxwellian 0 v := by
    rw [← integral_add_right_eq_self (localMaxwellian E) E]; simp_rw [localMaxwellian_add_right]
  rw [hshift, ← (PiLp.volume_preserving_toLp (Fin d_v)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  simp only [localMaxwellian_zero_toLp_eq]
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
    (f := fun (_ : Fin d_v) (t : ℝ) ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2))]
  simp only [integral_gaussian, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2pi : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hsqrt : Real.sqrt (Real.pi / (1 / 2 : ℝ)) = (2 * Real.pi) ^ (1 / 2 : ℝ) := by
    rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.sqrt_eq_rpow]
  rw [hsqrt, ← Real.rpow_natCast, ← Real.rpow_mul h2pi.le, ← Real.rpow_add h2pi,
    show -(d_v : ℝ) / 2 + 1 / 2 * (d_v : ℝ) = 0 by ring, Real.rpow_zero]
/-- Integrability of first velocity coordinate moments against `localMaxwellian E`. -/
theorem integrable_coord_mul_localMaxwellian {d_v : ℕ} (E : EuclideanSpace ℝ (Fin d_v))
    (i : Fin d_v) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d_v) ↦ v i * localMaxwellian E v) := by
  have h0 : Integrable (fun v : EuclideanSpace ℝ (Fin d_v) ↦ v i * localMaxwellian 0 v) := by
    rw [← (PiLp.volume_preserving_toLp (Fin d_v)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    simp only [Function.comp_def]
    rw [show (fun x : Fin d_v → ℝ ↦ (WithLp.toLp 2 x) i * localMaxwellian 0 (WithLp.toLp 2 x)) =
      fun x ↦ (2 * Real.pi) ^ (-(d_v : ℝ) / 2) * ∏ j : Fin d_v,
        (if j = i then x j else 1) * Real.exp (-(1 / 2 : ℝ) * (x j) ^ 2) from by
      ext x; rw [localMaxwellian_zero_toLp_eq, PiLp.toLp_apply, Finset.prod_mul_distrib,
        Finset.prod_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]; ring]
    refine (Integrable.fintype_prod (f := fun j (t : ℝ) ↦
      (if j = i then t else 1) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) fun j ↦ ?_).const_mul _
    split_ifs <;> first | exact integrable_mul_exp_neg_mul_sq (by norm_num) |
      simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show (fun v : EuclideanSpace ℝ (Fin d_v) ↦ v i * localMaxwellian E v) = fun v ↦
    (v - E) i * localMaxwellian 0 (v - E) + E i * localMaxwellian 0 (v - E) from by
    ext v; have hm : localMaxwellian E v = localMaxwellian 0 (v - E) := by
      simp [localMaxwellian_def]
    rw [hm, PiLp.sub_apply]; ring]
  exact (h0.comp_sub_right E).add ((integrable_localMaxwellian 0).comp_sub_right E |>.const_mul _)
/-- First velocity moment of `localMaxwellian E`: `∫ v, v i * localMaxwellian E v = E i`. -/
theorem integral_coord_mul_localMaxwellian {d_v : ℕ} (E : EuclideanSpace ℝ (Fin d_v))
    (i : Fin d_v) : ∫ v : EuclideanSpace ℝ (Fin d_v), v i * localMaxwellian E v = E i := by
  have hodd : (∫ v : EuclideanSpace ℝ (Fin d_v), v i * localMaxwellian 0 v) = 0 := by
    let eNeg := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d_v))
    have hneg : (∫ v : EuclideanSpace ℝ (Fin d_v), v i * localMaxwellian 0 v) =
        ∫ v : EuclideanSpace ℝ (Fin d_v), (-v) i * localMaxwellian 0 (-v) := by
      rw [← eNeg.measurePreserving.integral_comp eNeg.toHomeomorph.measurableEmbedding]; rfl
    rw [show (fun v : EuclideanSpace ℝ (Fin d_v) ↦ (-v) i * localMaxwellian 0 (-v)) =
      fun v ↦ -(v i * localMaxwellian 0 v) from by ext v; simp [localMaxwellian_zero_neg],
      integral_neg] at hneg; linarith
  rw [← integral_add_right_eq_self (fun v : EuclideanSpace ℝ (Fin d_v) ↦ v i * localMaxwellian E v)
    E, show (fun v : EuclideanSpace ℝ (Fin d_v) ↦ (v + E) i * localMaxwellian E (v + E)) =
    fun v ↦ v i * localMaxwellian 0 v + E i * localMaxwellian 0 v from by
    ext v; rw [localMaxwellian_add_right, PiLp.add_apply]; ring,
    integral_add (integrable_coord_mul_localMaxwellian 0 i)
      ((integrable_localMaxwellian 0).const_mul (E i)), hodd, zero_add, integral_const_mul,
    integral_localMaxwellian_eq_one 0, mul_one]
/-- Gradient derivative witness for `localMaxwellian E`. -/
theorem hasGradientAt_localMaxwellian {d_v : ℕ} (E v : EuclideanSpace ℝ (Fin d_v)) :
    HasGradientAt (localMaxwellian E) (-localMaxwellian E v • (v - E)) v := by
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d_v) ↦ -(1 / 2 : ℝ) * ‖w - E‖ ^ 2)
      (toDual ℝ (EuclideanSpace ℝ (Fin d_v)) (-(v - E))) v := by
    refine ((((hasFDerivAt_id v).sub_const E).norm_sq).const_mul (-(1 / 2 : ℝ))).congr_fderiv ?_
    ext hvec; simp [toDual_apply_apply, two_smul]; ring
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  have hexp : HasFDerivAt (fun w ↦ (2 * Real.pi) ^ (-(d_v : ℝ) / 2) *
      Real.exp (-(1 / 2 : ℝ) * ‖w - E‖ ^ 2))
      (toDual ℝ (EuclideanSpace ℝ (Fin d_v)) (-localMaxwellian E v • (v - E))) v := by
    refine ((hsq.exp).const_mul ((2 * Real.pi) ^ (-(d_v : ℝ) / 2))).congr_fderiv ?_
    ext hvec; simp [localMaxwellian_def, toDual_apply_apply]; ring
  have hM : localMaxwellian E = fun w ↦ (2 * Real.pi) ^ (-(d_v : ℝ) / 2) *
      Real.exp (-(1 / 2 : ℝ) * ‖w - E‖ ^ 2) := funext (localMaxwellian_def E)
  rw [hM]; exact hexp
/-- Exact gradient of the local Maxwellian: `∇_v M(v) = -M(v) (v - E)`. -/
theorem gradient_localMaxwellian {d_v : ℕ} (E v : EuclideanSpace ℝ (Fin d_v)) :
    gradient (localMaxwellian E) v = -localMaxwellian E v • (v - E) :=
  (hasGradientAt_localMaxwellian E v).gradient
end LocalMaxwellian
/-! ### 2. Continuous VPFP Operators, Drift Absorption, and Velocity Moments -/
section Operators
/-- Euclidean divergence $\nabla \cdot F(v) = \sum_i \partial_{v_i} F_i(v)$. -/
def velDiv {d_v : ℕ} (F : EuclideanSpace ℝ (Fin d_v) → EuclideanSpace ℝ (Fin d_v))
    (v : EuclideanSpace ℝ (Fin d_v)) : ℝ :=
  ∑ i : Fin d_v, fderiv ℝ (fun u ↦ F u i) v (EuclideanSpace.single i 1)
/-- Unfolded definition of `velDiv`. -/
theorem velDiv_def {d_v : ℕ} (F : EuclideanSpace ℝ (Fin d_v) → EuclideanSpace ℝ (Fin d_v))
    (v : EuclideanSpace ℝ (Fin d_v)) :
    velDiv F v =
      ∑ i : Fin d_v, fderiv ℝ (fun u ↦ F u i) v (EuclideanSpace.single i 1) := by rw [velDiv]
@[simp, grind =] theorem velDiv_zero {d_v : ℕ} (v : EuclideanSpace ℝ (Fin d_v)) :
    velDiv (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d_v))) v = 0 := by simp [velDiv_def]
/-- Congruence of `velDiv` on a neighborhood of `v`. -/
theorem velDiv_congr_nhds {d_v : ℕ} {F G : EuclideanSpace ℝ (Fin d_v) → EuclideanSpace ℝ (Fin d_v)}
    {v : EuclideanSpace ℝ (Fin d_v)} (h : F =ᶠ[𝓝 v] G) : velDiv F v = velDiv G v := by
  rw [velDiv_def, velDiv_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (fun u ↦ F u i) =ᶠ[𝓝 v] fun u ↦ G u i :=
    Filter.Eventually.mono h fun u hu ↦ congrArg (fun z : EuclideanSpace ℝ (Fin d_v) ↦ z i) hu
  rw [hi.fderiv_eq]
/-- Additivity of `velDiv` for differentiable vector fields. -/
theorem velDiv_add {d_v : ℕ} {F G : EuclideanSpace ℝ (Fin d_v) → EuclideanSpace ℝ (Fin d_v)}
    {v : EuclideanSpace ℝ (Fin d_v)} (hF : DifferentiableAt ℝ F v) (hG : DifferentiableAt ℝ G v) :
    velDiv (fun u ↦ F u + G u) v = velDiv F v + velDiv G v := by
  rw [velDiv_def, velDiv_def, velDiv_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hFi : DifferentiableAt ℝ (fun u ↦ F u i) v := (coordProj i).differentiableAt.comp v hF
  have hGi : DifferentiableAt ℝ (fun u ↦ G u i) v := (coordProj i).differentiableAt.comp v hG
  rw [show (fun u ↦ (F u + G u) i) = fun u ↦ F u i + G u i from rfl,
    fderiv_fun_add hFi hGi, add_apply]
/-- Scalar homogeneity of `velDiv`. -/
theorem velDiv_const_smul {d_v : ℕ} (c : ℝ)
    (F : EuclideanSpace ℝ (Fin d_v) → EuclideanSpace ℝ (Fin d_v))
    (v : EuclideanSpace ℝ (Fin d_v)) : velDiv (fun u ↦ c • F u) v = c * velDiv F v := by
  rw [velDiv_def, velDiv_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show (fun u ↦ (c • F u) i) = c • (fun u ↦ F u i) from by ext u; simp [Pi.smul_apply],
      fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]
/-- Subtractivity of `velDiv` for differentiable vector fields. -/
theorem velDiv_sub {d_v : ℕ} {F G : EuclideanSpace ℝ (Fin d_v) → EuclideanSpace ℝ (Fin d_v)}
    {v : EuclideanSpace ℝ (Fin d_v)} (hF : DifferentiableAt ℝ F v) (hG : DifferentiableAt ℝ G v) :
    velDiv (fun u ↦ F u - G u) v = velDiv F v - velDiv G v := by
  rw [velDiv_def, velDiv_def, velDiv_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hFi : DifferentiableAt ℝ (fun u ↦ F u i) v := (coordProj i).differentiableAt.comp v hF
  have hGi : DifferentiableAt ℝ (fun u ↦ G u i) v := (coordProj i).differentiableAt.comp v hG
  rw [show (fun u ↦ (F u - G u) i) = fun u ↦ F u i - G u i from rfl,
    fderiv_fun_sub hFi hGi, sub_apply]
/-- The divergence of the gradient of a `C²` scalar function is its Laplacian. -/
theorem velDiv_gradient_eq_laplacian {d_v : ℕ} {f : EuclideanSpace ℝ (Fin d_v) → ℝ}
    (hf : ContDiff ℝ 2 f) (v : EuclideanSpace ℝ (Fin d_v)) :
    velDiv (gradient f) v = laplacian f v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) v :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero v
  rw [velDiv_def, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
    (EuclideanSpace.basisFun (Fin d_v) ℝ) hd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun u : EuclideanSpace ℝ (Fin d_v) ↦ (gradient f u).ofLp i) =
      fun u ↦ fderiv ℝ f u (EuclideanSpace.basisFun (Fin d_v) ℝ i) := by
    ext u
    have h1 : ⟪gradient f u, EuclideanSpace.basisFun (Fin d_v) ℝ i⟫_ℝ =
        fderiv ℝ f u (EuclideanSpace.basisFun (Fin d_v) ℝ i) := inner_gradient_left
    rw [EuclideanSpace.inner_basisFun_real (Fin d_v) (gradient f u) i] at h1
    exact h1
  rw [hfun, EuclideanSpace.basisFun_apply]
private lemma fderiv_single_eq_gradient {d_v : ℕ} (f : EuclideanSpace ℝ (Fin d_v) → ℝ)
    (v : EuclideanSpace ℝ (Fin d_v)) (i : Fin d_v) :
    fderiv ℝ f v (EuclideanSpace.single i 1) = gradient f v i := by
  have h1 : ⟪gradient f v, EuclideanSpace.basisFun (Fin d_v) ℝ i⟫_ℝ =
      fderiv ℝ f v (EuclideanSpace.basisFun (Fin d_v) ℝ i) := inner_gradient_left
  rw [EuclideanSpace.inner_basisFun_real (Fin d_v) (gradient f v) i,
    EuclideanSpace.basisFun_apply] at h1
  exact h1.symm
/-- Divergence of a scalar multiple of a constant vector: `∇ · (f · c) = ⟪c, ∇f⟫`. -/
theorem velDiv_smul_const {d_v : ℕ} {f : EuclideanSpace ℝ (Fin d_v) → ℝ}
    (c : EuclideanSpace ℝ (Fin d_v)) (v : EuclideanSpace ℝ (Fin d_v))
    (hf : DifferentiableAt ℝ f v) : velDiv (fun u ↦ f u • c) v = ⟪c, gradient f v⟫_ℝ := by
  rw [velDiv_def]
  have hterm (i : Fin d_v) :
      fderiv ℝ (fun u ↦ (f u • c) i) v (EuclideanSpace.single i 1) = c i * gradient f v i := by
    rw [show (fun u ↦ (f u • c) i) = fun u ↦ c i * f u from by
      ext u; simp [PiLp.smul_apply, smul_eq_mul, mul_comm], fderiv_const_mul hf, smul_apply,
      smul_eq_mul, fderiv_single_eq_gradient f v i]
  simp_rw [hterm, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm (c _)]
/-- Divergence product rule `∇ · (f F) = f (∇ · F) + ⟪∇f, F⟫`. -/
theorem velDiv_smul_fun {d_v : ℕ} {f : EuclideanSpace ℝ (Fin d_v) → ℝ}
    {F : EuclideanSpace ℝ (Fin d_v) → EuclideanSpace ℝ (Fin d_v)}
    {v : EuclideanSpace ℝ (Fin d_v)} (hf : DifferentiableAt ℝ f v) (hF : DifferentiableAt ℝ F v) :
    velDiv (fun u ↦ f u • F u) v = f v * velDiv F v + ⟪gradient f v, F v⟫_ℝ := by
  rw [velDiv_def, velDiv_def, Finset.mul_sum]
  have hterm (i : Fin d_v) : fderiv ℝ (fun u ↦ (f u • F u) i) v (EuclideanSpace.single i 1) =
      f v * fderiv ℝ (fun u ↦ F u i) v (EuclideanSpace.single i 1) + F v i * gradient f v i := by
    have hFi : DifferentiableAt ℝ (fun u ↦ F u i) v := (coordProj i).differentiableAt.comp v hF
    rw [show (fun u ↦ (f u • F u) i) = fun u ↦ f u * F u i from by
      ext u; simp [PiLp.smul_apply, smul_eq_mul], fderiv_fun_mul hf hFi, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, fderiv_single_eq_gradient f v i]
  simp_rw [hterm, Finset.sum_add_distrib, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
/-- Advection operator `-v · ∇_x f(x, v)`. -/
def advectionOp {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) : ℝ := -⟪v, gradient (fun y ↦ f y v) x⟫_ℝ
/-- Unfolded definition of `advectionOp`. -/
theorem advectionOp_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    advectionOp f x v = -⟪v, gradient (fun y ↦ f y v) x⟫_ℝ := by rw [advectionOp]
@[simp, grind =] theorem advectionOp_zero {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    advectionOp (fun _ _ ↦ (0 : ℝ)) x v = 0 := by simp [advectionOp_def]
/-- Drift-diffusion Fokker--Planck operator `Δ_v f + ∇_v · (v f)`. -/
def fokkerPlanckDriftDiffOp {d_v : ℕ} (f : EuclideanSpace ℝ (Fin d_v) → ℝ)
    (v : EuclideanSpace ℝ (Fin d_v)) : ℝ := laplacian f v + velDiv (fun u ↦ f u • u) v
/-- Unfolded definition of `fokkerPlanckDriftDiffOp`. -/
theorem fokkerPlanckDriftDiffOp_def {d_v : ℕ} (f : EuclideanSpace ℝ (Fin d_v) → ℝ)
    (v : EuclideanSpace ℝ (Fin d_v)) :
    fokkerPlanckDriftDiffOp f v =
      laplacian f v + velDiv (fun u ↦ f u • u) v := by rw [fokkerPlanckDriftDiffOp]
/-- Maxwellian Fokker--Planck operator `∇_v · (M ∇_v (f / M))`. -/
def fokkerPlanckMaxwellianOp {d_v : ℕ} (M f : EuclideanSpace ℝ (Fin d_v) → ℝ)
    (v : EuclideanSpace ℝ (Fin d_v)) : ℝ :=
  velDiv (fun u ↦ M u • gradient (fun w ↦ f w / M w) u) v
/-- Unfolded definition of `fokkerPlanckMaxwellianOp`. -/
theorem fokkerPlanckMaxwellianOp_def {d_v : ℕ} (M f : EuclideanSpace ℝ (Fin d_v) → ℝ)
    (v : EuclideanSpace ℝ (Fin d_v)) :
    fokkerPlanckMaxwellianOp M f v =
      velDiv (fun u ↦ M u • gradient (fun w ↦ f w / M w) u) v := by rw [fokkerPlanckMaxwellianOp]
private lemma localMaxwellian_smul_gradient_div {d_v : ℕ} (E : EuclideanSpace ℝ (Fin d_v))
    {f : EuclideanSpace ℝ (Fin d_v) → ℝ} {u : EuclideanSpace ℝ (Fin d_v)}
    (hf : DifferentiableAt ℝ f u) :
    localMaxwellian E u • gradient (fun w ↦ f w / localMaxwellian E w) u =
      gradient f u + f u • (u - E) := by
  have hMne := localMaxwellian_ne_zero E u
  have hinv := (hasDerivAt_inv hMne).comp_hasFDerivAt (E := EuclideanSpace ℝ (Fin d_v)) u
    (hasGradientAt_localMaxwellian E u).hasFDerivAt
  change HasFDerivAt (fun w ↦ (localMaxwellian E w)⁻¹) _ u at hinv
  refine ext_inner_right ℝ fun hvec ↦ ?_
  rw [real_inner_smul_left, inner_gradient_left,
    show (fun w ↦ f w / localMaxwellian E w) = fun w ↦ f w * (localMaxwellian E w)⁻¹ from by
      ext w; exact div_eq_mul_inv _ _,
    fderiv_fun_mul hf hinv.differentiableAt, hinv.fderiv, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, smul_apply, smul_eq_mul, toDual_apply_apply,
    inner_add_left, inner_gradient_left, real_inner_smul_left]
  rw [real_inner_smul_left]
  field_simp; ring
/-- Flux representation of `fokkerPlanckMaxwellianOp` for `C¹` functions. -/
theorem fokkerPlanckMaxwellianOp_eq_velDiv_flux {d_v : ℕ} (E : EuclideanSpace ℝ (Fin d_v))
    {f : EuclideanSpace ℝ (Fin d_v) → ℝ} (hf : ContDiff ℝ 1 f) (v : EuclideanSpace ℝ (Fin d_v)) :
    fokkerPlanckMaxwellianOp (localMaxwellian E) f v =
      velDiv (fun u ↦ gradient f u + f u • (u - E)) v := by
  rw [fokkerPlanckMaxwellianOp_def]
  congr 1; funext u; exact localMaxwellian_smul_gradient_div E (hf.differentiable one_ne_zero u)
/-- Exact VPFP drift-absorption identity (`\eqref{eq:VPFP-original}` $\iff$ `\eqref{eq:VPFP}`). -/
theorem fokkerPlanckMaxwellianOp_eq_driftDiff_sub {d_v : ℕ} (E : EuclideanSpace ℝ (Fin d_v))
    {f : EuclideanSpace ℝ (Fin d_v) → ℝ} (hf : ContDiff ℝ 2 f) (v : EuclideanSpace ℝ (Fin d_v)) :
    fokkerPlanckMaxwellianOp (localMaxwellian E) f v =
      laplacian f v + velDiv (fun u ↦ f u • u) v - ⟪E, gradient f v⟫_ℝ := by
  rw [fokkerPlanckMaxwellianOp_eq_velDiv_flux E (hf.of_le (by norm_num)) v]
  have hf1 : DifferentiableAt ℝ f v := hf.differentiable (by norm_num) v
  have hg1 : DifferentiableAt ℝ (gradient f) v :=
    (hf.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero v
  have hfu : DifferentiableAt ℝ (fun u ↦ f u • u) v := hf1.fun_smul differentiableAt_id
  rw [show (fun u ↦ gradient f u + f u • (u - E)) = fun u ↦ (gradient f u + f u • u) - f u • E
    from by ext u; rw [smul_sub]; abel_nf, velDiv_sub (hg1.fun_add hfu)
    (hf1.fun_smul (differentiableAt_const E)), velDiv_add hg1 hfu,
    velDiv_gradient_eq_laplacian hf v, velDiv_smul_const E v hf1]
/-- Equilibrium annihilation: $\mathcal{L}(\rho M) = 0$. -/
theorem fokkerPlanckMaxwellianOp_mul_localMaxwellian {d_v : ℕ}
    (E : EuclideanSpace ℝ (Fin d_v)) (ρ : ℝ) (v : EuclideanSpace ℝ (Fin d_v)) :
    fokkerPlanckMaxwellianOp (localMaxwellian E) (fun w ↦ ρ * localMaxwellian E w) v = 0 := by
  rw [fokkerPlanckMaxwellianOp_def]
  have hconst : (fun w ↦ (ρ * localMaxwellian E w) / localMaxwellian E w) = fun _ ↦ ρ := by
    ext w; exact mul_div_cancel_right₀ ρ (localMaxwellian_ne_zero E w)
  simp only [hconst, gradient_fun_const', smul_zero, velDiv_zero]
/-- Equivalence between `\eqref{eq:VPFP}` and `\eqref{eq:VPFP-original}`. -/
theorem vpfp_eq_iff_original {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ε t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) (hf : ContDiff ℝ 2 (f t x)) :
    deriv (fun s ↦ f s x v) t = advectionOp (f t) x v +
        ε⁻¹ * fokkerPlanckMaxwellianOp (localMaxwellian (E t x)) (f t x) v ↔
      deriv (fun s ↦ f s x v) t + ⟪v, gradient (fun y ↦ f t y v) x⟫_ℝ +
          ε⁻¹ * ⟪E t x, gradient (f t x) v⟫_ℝ = ε⁻¹ * fokkerPlanckDriftDiffOp (f t x) v := by
  rw [advectionOp_def, fokkerPlanckMaxwellianOp_eq_driftDiff_sub (E t x) hf v,
    fokkerPlanckDriftDiffOp_def, mul_sub]
  constructor <;> intro h <;> linarith
/-- Poisson divergence identity (`\eqref{eq:Poisson}`): `∇ · E = ρ - η` when `E = -∇φ`. -/
theorem velDiv_neg_gradient_eq {d_x : ℕ} {φ : EuclideanSpace ℝ (Fin d_x) → ℝ}
    {E : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x)}
    {ρ η : EuclideanSpace ℝ (Fin d_x) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hE : ∀ x, E x = -gradient φ x) (hPois : ∀ x, -laplacian φ x = ρ x - η x)
    (x : EuclideanSpace ℝ (Fin d_x)) : velDiv E x = ρ x - η x := by
  rw [show E = fun y ↦ (-1 : ℝ) • gradient φ y from by ext y; rw [hE y, neg_one_smul],
    velDiv_const_smul, velDiv_gradient_eq_laplacian hφ x, neg_one_mul, hPois x]
private lemma continuous_velDiv {d_v : ℕ}
    {F : EuclideanSpace ℝ (Fin d_v) → EuclideanSpace ℝ (Fin d_v)} (hF : ContDiff ℝ 1 F) :
    Continuous (velDiv F) := by
  rw [show velDiv F = fun v ↦ ∑ i : Fin d_v, fderiv ℝ (fun u ↦ (coordProj i) (F u)) v
    (EuclideanSpace.single i 1) from funext (velDiv_def F)]
  exact continuous_finsetSum _ fun i _ ↦
    (((coordProj i).contDiff.comp hF).continuous_fderiv one_ne_zero).clm_apply continuous_const
/-- Vanishing integral of the divergence of a compactly supported `C¹` velocity field via
`TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport`. -/
theorem integral_velDiv_eq_zero {d_v : ℕ}
    {F : EuclideanSpace ℝ (Fin d_v) → EuclideanSpace ℝ (Fin d_v)}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    Integrable (velDiv F) ∧ ∫ v : EuclideanSpace ℝ (Fin d_v), velDiv F v = 0 := by
  have hcomp (i : Fin d_v) : ContDiff ℝ 1 (fun v ↦ F v i) := (coordProj i).contDiff.comp hF
  have hcs (i : Fin d_v) : HasCompactSupport (fun v ↦ F v i) :=
    hFc.comp_left (map_zero (coordProj i))
  have hint (i : Fin d_v) :
      Integrable (fun v ↦ fderiv ℝ (fun u ↦ F u i) v (EuclideanSpace.single i 1)) :=
    (((hcomp i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hcs i).fderiv_apply (𝕜 := ℝ) _)
  rw [show velDiv F = fun v ↦ ∑ i : Fin d_v, fderiv ℝ (fun u ↦ F u i) v
    (EuclideanSpace.single i 1) from funext (velDiv_def F)]
  refine ⟨integrable_finsetSum _ fun i _ ↦ hint i, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  exact Finset.sum_eq_zero fun i _ ↦
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hcomp i) (hcs i)
      (EuclideanSpace.single i 1)
private lemma integral_velDiv_smul_eq_zero {d_v : ℕ}
    (M : EuclideanSpace ℝ (Fin d_v) → ℝ)
    (G : EuclideanSpace ℝ (Fin d_v) → EuclideanSpace ℝ (Fin d_v))
    (hM : ContDiff ℝ 1 M) (hG : ContDiff ℝ 1 G) (hGcs : HasCompactSupport G) :
    Integrable (velDiv fun u ↦ M u • G u) ∧
      ∫ v : EuclideanSpace ℝ (Fin d_v), velDiv (fun u ↦ M u • G u) v = 0 :=
  integral_velDiv_eq_zero (hM.fun_smul hG)
    (hGcs.mono' fun v hv ↦ by_contra fun hn ↦ hv (by simp [image_eq_zero_of_notMem_tsupport hn]))
/-- Vanishing zeroth velocity moment of the Fokker--Planck operator. -/
theorem integral_fokkerPlanckMaxwellianOp_eq_zero {d_v : ℕ}
    {M f : EuclideanSpace ℝ (Fin d_v) → ℝ} (hM : ContDiff ℝ 2 M) (hMne : ∀ v, M v ≠ 0)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    Integrable (fokkerPlanckMaxwellianOp M f) ∧
      ∫ v : EuclideanSpace ℝ (Fin d_v), fokkerPlanckMaxwellianOp M f v = 0 := by
  have hq : ContDiff ℝ 2 (fun w ↦ f w / M w) := hf.div hM hMne
  have hqcs : HasCompactSupport (fun w ↦ f w / M w) := hfc.mono' fun v hv ↦ by_contra fun hn ↦
    hv (by simp [image_eq_zero_of_notMem_tsupport hn])
  have h0 := integral_velDiv_smul_eq_zero M (gradient (fun w ↦ f w / M w))
    (hM.of_le (by norm_num)) (hq.gradient_right (m := 1) (by norm_num)) hqcs.gradient
  change Integrable (fokkerPlanckMaxwellianOp M f) ∧
      ∫ v : EuclideanSpace ℝ (Fin d_v), fokkerPlanckMaxwellianOp M f v = 0
  rw [show fokkerPlanckMaxwellianOp M f = velDiv fun u ↦ M u • gradient (fun w ↦ f w / M w) u
    from funext (fokkerPlanckMaxwellianOp_def M f)]
  exact h0
/-- Specialization of `integral_fokkerPlanckMaxwellianOp_eq_zero` to `localMaxwellian E`. -/
theorem integral_fokkerPlanckMaxwellianOp_localMaxwellian_eq_zero {d_v : ℕ}
    (E : EuclideanSpace ℝ (Fin d_v)) {f : EuclideanSpace ℝ (Fin d_v) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    Integrable (fokkerPlanckMaxwellianOp (localMaxwellian E) f) ∧
      ∫ v : EuclideanSpace ℝ (Fin d_v), fokkerPlanckMaxwellianOp (localMaxwellian E) f v = 0 :=
  integral_fokkerPlanckMaxwellianOp_eq_zero (contDiff_localMaxwellian E)
    (localMaxwellian_ne_zero E) hf hfc
/-- Macroscopic density $\rho = \int f \, \mathrm{d}v$. -/
def macroDensity {d_v : ℕ} (f : EuclideanSpace ℝ (Fin d_v) → ℝ) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin d_v), f v
/-- Unfolded definition of `macroDensity`. -/
theorem macroDensity_def {d_v : ℕ} (f : EuclideanSpace ℝ (Fin d_v) → ℝ) :
    macroDensity f = ∫ v : EuclideanSpace ℝ (Fin d_v), f v := by rw [macroDensity]
/-- Macroscopic current density $J = \int f v \, \mathrm{d}v$. -/
def macroCurrent {d_v : ℕ} (f : EuclideanSpace ℝ (Fin d_v) → ℝ) : EuclideanSpace ℝ (Fin d_v) :=
  ∫ v : EuclideanSpace ℝ (Fin d_v), f v • v
/-- Unfolded definition of `macroCurrent`. -/
theorem macroCurrent_def {d_v : ℕ} (f : EuclideanSpace ℝ (Fin d_v) → ℝ) :
    macroCurrent f = ∫ v : EuclideanSpace ℝ (Fin d_v), f v • v := by rw [macroCurrent]
/-- Second velocity moment tensor component $\int v_i v_j f(v) \, \mathrm{d}v$. -/
def macroMomentumFlux {d_v : ℕ} (f : EuclideanSpace ℝ (Fin d_v) → ℝ) (i j : Fin d_v) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin d_v), v i * v j * f v
/-- Unfolded definition of `macroMomentumFlux`. -/
theorem macroMomentumFlux_def {d_v : ℕ} (f : EuclideanSpace ℝ (Fin d_v) → ℝ) (i j : Fin d_v) :
    macroMomentumFlux f i j = ∫ v : EuclideanSpace ℝ (Fin d_v), v i * v j * f v := by
  rw [macroMomentumFlux]
/-- Coordinate evaluation of `macroCurrent f`. -/
theorem macroCurrent_apply {d_v : ℕ} {f : EuclideanSpace ℝ (Fin d_v) → ℝ}
    (hf : ∀ i : Fin d_v, Integrable (fun v ↦ v i * f v)) (i : Fin d_v) :
    macroCurrent f i = ∫ v : EuclideanSpace ℝ (Fin d_v), v i * f v := by
  have hvec : Integrable (fun v : EuclideanSpace ℝ (Fin d_v) ↦ f v • v) := by
    rw [show (fun v : EuclideanSpace ℝ (Fin d_v) ↦ f v • v) =
      fun v ↦ ∑ j : Fin d_v, (v j * f v) • EuclideanSpace.single j (1 : ℝ) from by
      ext v j; simp [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Pi.single_apply, mul_comm]]
    exact integrable_finsetSum _ fun j _ ↦ (hf j).smul_const _
  change coordProj i (∫ v, f v • v) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ hvec]
  congr 1; ext v; simp [coordProj, smul_eq_mul, mul_comm]
/-- Macroscopic density at local Maxwellian equilibrium `f = ρ * M`. -/
theorem macroDensity_mul_localMaxwellian {d_v : ℕ} (E : EuclideanSpace ℝ (Fin d_v)) (ρ : ℝ) :
    macroDensity (fun v ↦ ρ * localMaxwellian E v) = ρ := by
  rw [macroDensity, integral_const_mul, integral_localMaxwellian_eq_one E, mul_one]
/-- Macroscopic drift closure (`\eqref{eq:macro_drift}`): `J = ρ • E` when `f = ρ * M`. -/
theorem macroCurrent_mul_localMaxwellian {d_v : ℕ} (E : EuclideanSpace ℝ (Fin d_v)) (ρ : ℝ) :
    macroCurrent (fun v ↦ ρ * localMaxwellian E v) = ρ • E := by
  ext i
  rw [macroCurrent_apply (fun j ↦ by simpa [mul_left_comm] using
    (integrable_coord_mul_localMaxwellian E j).const_mul ρ) i, PiLp.smul_apply, smul_eq_mul,
    show (fun v : EuclideanSpace ℝ (Fin d_v) ↦ v i * (ρ * localMaxwellian E v)) =
      fun v ↦ ρ * (v i * localMaxwellian E v) from by ext v; ring,
    integral_const_mul, integral_coord_mul_localMaxwellian E i]
private lemma hasCompactSupport_mul_velDiv {d_v : ℕ}
    {F : EuclideanSpace ℝ (Fin d_v) → EuclideanSpace ℝ (Fin d_v)}
    (hFcs : HasCompactSupport F) (w : EuclideanSpace ℝ (Fin d_v) → ℝ) :
    HasCompactSupport (fun v ↦ w v * velDiv F v) :=
  hFcs.mono' fun v hv ↦ by_contra fun hn ↦ hv <| by
    dsimp only
    rw [velDiv_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hn : F =ᶠ[𝓝 v] 0)]
    change w v * velDiv (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d_v))) v = 0
    rw [velDiv_zero, mul_zero]
private lemma integrable_mul_velDiv_flux {d_v : ℕ} (E : EuclideanSpace ℝ (Fin d_v))
    {f : EuclideanSpace ℝ (Fin d_v) → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    {w : EuclideanSpace ℝ (Fin d_v) → ℝ} (hw : Continuous w) :
    Integrable (fun v ↦ w v * fokkerPlanckMaxwellianOp (localMaxwellian E) f v) := by
  let F := fun u : EuclideanSpace ℝ (Fin d_v) ↦ gradient f u + f u • (u - E)
  have hF : ContDiff ℝ 1 F := (hf.gradient_right (m := 1) (by norm_num)).add
    ((hf.of_le (by norm_num)).fun_smul (contDiff_id.sub contDiff_const))
  have hFcs : HasCompactSupport F := hfc.mono' fun v hv ↦ by_contra fun hn ↦ hv <| by
    simp [F, TauCeti.gradient_of_notMem_tsupport hn, image_eq_zero_of_notMem_tsupport hn]
  have hint := (hw.fun_mul (continuous_velDiv hF)).integrable_of_hasCompactSupport
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d_v)))) (hasCompactSupport_mul_velDiv hFcs w)
  exact hint.congr (Filter.Eventually.of_forall fun v ↦
    (congrArg (w v * ·) (fokkerPlanckMaxwellianOp_eq_velDiv_flux E
      (hf.of_le (by norm_num)) v)).symm)
/-- First velocity coordinate moment of the Fokker--Planck operator:
$\int v_k \mathcal{L}(f)\,\mathrm{d}v = \rho E_k - J_k$. -/
theorem integral_coord_mul_fokkerPlanckMaxwellianOp {d_v : ℕ} (E : EuclideanSpace ℝ (Fin d_v))
    {f : EuclideanSpace ℝ (Fin d_v) → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (k : Fin d_v) :
    ∫ v : EuclideanSpace ℝ (Fin d_v), v k * fokkerPlanckMaxwellianOp (localMaxwellian E) f v =
      macroDensity f * E k - macroCurrent f k := by
  let F := fun u : EuclideanSpace ℝ (Fin d_v) ↦ gradient f u + f u • (u - E)
  have hF : ContDiff ℝ 1 F := (hf.gradient_right (m := 1) (by norm_num)).add
    ((hf.of_le (by norm_num)).fun_smul (contDiff_id.sub contDiff_const))
  have hFcs : HasCompactSupport F := hfc.mono' fun v hv ↦ by_contra fun hn ↦ hv <| by
    simp [F, TauCeti.gradient_of_notMem_tsupport hn, image_eq_zero_of_notMem_tsupport hn]
  have hvk : ContDiff ℝ 1 (coordProj k) := (coordProj k).contDiff
  have hgrad_vk (u : EuclideanSpace ℝ (Fin d_v)) :
      gradient (coordProj k) u = EuclideanSpace.single k (1 : ℝ) := by
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
    convert (coordProj k).hasFDerivAt using 1
    ext w; simp [coordProj, toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hpt (u : EuclideanSpace ℝ (Fin d_v)) :
      velDiv (fun w ↦ w k • F w) u = u k * velDiv F u + F u k := by
    change velDiv (fun w ↦ coordProj k w • F w) u = _
    rw [velDiv_smul_fun (hvk.differentiable one_ne_zero u) (hF.differentiable one_ne_zero u),
      hgrad_vk u, EuclideanSpace.inner_single_left, conj_trivial, one_mul]; rfl
  have h1int : Integrable (fun u ↦ u k * velDiv F u) :=
    ((coordProj k).continuous.fun_mul (continuous_velDiv hF)).integrable_of_hasCompactSupport
      (hasCompactSupport_mul_velDiv hFcs (coordProj k))
  have h2int : Integrable (fun u ↦ F u k) :=
    ((coordProj k).continuous.comp hF.continuous).integrable_of_hasCompactSupport
      (hFcs.comp_left (map_zero (coordProj k)))
  have hsum_zero : (∫ u, u k * velDiv F u) + ∫ u, F u k = 0 := by
    rw [← integral_add h1int h2int, show (fun u ↦ u k * velDiv F u + F u k) =
      velDiv (fun w ↦ w k • F w) from funext fun u ↦ (hpt u).symm]
    exact (integral_velDiv_eq_zero (hvk.fun_smul hF) (hFcs.mono' fun w hw ↦ by_contra fun hn ↦
      hw <| by simp [image_eq_zero_of_notMem_tsupport hn])).2
  have hFk_int : ∫ u, F u k = macroCurrent f k - macroDensity f * E k := by
    have hg_int : Integrable (fun u ↦ gradient f u k) :=
      ((coordProj k).continuous.comp (hf.continuous_gradient
        (by norm_num))).integrable_of_hasCompactSupport (hfc.gradient.comp_left (map_zero _))
    have hgrad_zero : ∫ u : EuclideanSpace ℝ (Fin d_v), gradient f u k = 0 := by
      rw [show (fun u : EuclideanSpace ℝ (Fin d_v) ↦ gradient f u k) =
        fun u ↦ fderiv ℝ f u (EuclideanSpace.single k 1) from by
        ext u; exact (fderiv_single_eq_gradient f u k).symm]
      exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
        (hf.of_le (by norm_num)) hfc (EuclideanSpace.single k 1)
    have huf_int (j : Fin d_v) : Integrable (fun u ↦ u j * f u) :=
      ((coordProj j).continuous.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
    have hFk_rew : (fun u ↦ F u k) = fun u ↦ gradient f u k + (u k * f u - E k * f u) := by
      ext u; simp [F, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]; ring
    have hsub_int : Integrable (fun u ↦ u k * f u - E k * f u) :=
      (huf_int k).sub ((hf.continuous.integrable_of_hasCompactSupport hfc).const_mul (E k))
    rw [hFk_rew, integral_add hg_int hsub_int, hgrad_zero, zero_add,
      integral_sub (huf_int k) ((hf.continuous.integrable_of_hasCompactSupport hfc).const_mul _),
      integral_const_mul, ← macroCurrent_apply huf_int k, macroDensity, mul_comm]
  rw [show (fun v ↦ v k * fokkerPlanckMaxwellianOp (localMaxwellian E) f v) =
    fun v ↦ v k * velDiv F v from by
    ext v; rw [fokkerPlanckMaxwellianOp_eq_velDiv_flux E (hf.of_le (by norm_num)) v]]; linarith
/-- Vector-valued first velocity moment of the Fokker--Planck operator. -/
theorem integral_smul_fokkerPlanckMaxwellianOp {d_v : ℕ} (E : EuclideanSpace ℝ (Fin d_v))
    {f : EuclideanSpace ℝ (Fin d_v) → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ v : EuclideanSpace ℝ (Fin d_v), fokkerPlanckMaxwellianOp (localMaxwellian E) f v • v =
      macroDensity f • E - macroCurrent f := by
  have hintL : Integrable (fun v ↦ fokkerPlanckMaxwellianOp (localMaxwellian E) f v • v) := by
    rw [show (fun v : EuclideanSpace ℝ (Fin d_v) ↦
        fokkerPlanckMaxwellianOp (localMaxwellian E) f v • v) = fun v ↦
        ∑ j : Fin d_v, (v j * fokkerPlanckMaxwellianOp (localMaxwellian E) f v) •
          EuclideanSpace.single j (1 : ℝ) from by
      ext v j; simp [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Pi.single_apply, mul_comm]]
    exact integrable_finsetSum _ fun j _ ↦
      (integrable_mul_velDiv_flux E hf hfc (coordProj j).continuous).smul_const _
  ext k
  change coordProj k (∫ v, fokkerPlanckMaxwellianOp (localMaxwellian E) f v • v) =
    (macroDensity f • E - macroCurrent f) k
  rw [← ContinuousLinearMap.integral_comp_comm _ hintL, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, show (fun v : EuclideanSpace ℝ (Fin d_v) ↦
        coordProj k (fokkerPlanckMaxwellianOp (localMaxwellian E) f v • v)) =
      fun v ↦ v k * fokkerPlanckMaxwellianOp (localMaxwellian E) f v from by
      ext v; simp [coordProj, smul_eq_mul, mul_comm],
    integral_coord_mul_fokkerPlanckMaxwellianOp E hf hfc k]
private lemma hasFDerivAt_integral_param_mul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] {d : ℕ} {g : H → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 (fun p : H × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2))
    (hsupp : ∃ R : ℝ, ∀ y v, R ≤ ‖v‖ → g y v = 0)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : Continuous w) (y₀ : H) :
    Integrable (fun v ↦ w v • fderiv ℝ (fun z ↦ g z v) y₀) ∧
      HasFDerivAt (fun y ↦ ∫ v, w v * g y v) (∫ v, w v • fderiv ℝ (fun z ↦ g z v) y₀) y₀ := by
  obtain ⟨R, hR⟩ := hsupp
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (max R 1)
  have hK : IsCompact K := isCompact_closedBall 0 (max R 1)
  let D : H → EuclideanSpace ℝ (Fin d) → H →L[ℝ] ℝ := fun y v ↦
    w v • (fderiv ℝ (fun p : H × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2) (y, v)).comp
      (ContinuousLinearMap.inl ℝ H (EuclideanSpace ℝ (Fin d)))
  have hDc : Continuous (fun p : H × EuclideanSpace ℝ (Fin d) ↦ D p.1 p.2) :=
    (hw.comp continuous_snd).smul (((ContinuousLinearMap.compL ℝ H (H × EuclideanSpace ℝ (Fin d))
      ℝ).flip (ContinuousLinearMap.inl ℝ H _)).continuous.comp (hg.continuous_fderiv one_ne_zero))
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall y₀ 1 |>.prod hK).exists_bound_of_continuousOn hDc.continuousOn
  have hD_eq (y : H) (v : EuclideanSpace ℝ (Fin d)) : D y v = w v • fderiv ℝ (fun z ↦ g z v) y := by
    have h := (hg.differentiable one_ne_zero (y, v)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) y v)
    change HasFDerivAt (fun z ↦ g z v) _ y at h; simp [D, h.fderiv]
  have hzero (y : H) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∉ K) : g y v = 0 ∧ D y v = 0 := by
    have hfz : ∀ z, g z v = 0 := fun z ↦ hR z v ((le_max_left R 1).trans (le_of_not_gt fun hlt ↦
      hv (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hlt.le))))
    exact ⟨hfz y, by rw [hD_eq]; simp [hfz]⟩
  have hg_cont (y : H) : Continuous (fun v ↦ w v * g y v) :=
    hw.mul (hg.continuous.comp (continuous_const.prodMk continuous_id))
  have hD_int : Integrable (fun v ↦ w v • fderiv ℝ (fun z ↦ g z v) y₀) volume :=
    ((hDc.comp (continuous_const.prodMk continuous_id)).congr fun v ↦
      hD_eq y₀ v).integrable_of_hasCompactSupport (μ := volume)
      (HasCompactSupport.intro hK fun v hv ↦ by rw [← hD_eq, (hzero y₀ hv).2])
  have hbound_int : Integrable (K.indicator fun _ : EuclideanSpace ℝ (Fin d) ↦ C) volume :=
    (integrableOn_const (μ := volume) (C := C) (hs := hK.measure_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y v ↦ w v * g y v) (F' := D) (bound := K.indicator fun _ ↦ C)
    (Metric.closedBall_mem_nhds y₀ one_pos)
    (Filter.Eventually.of_forall fun y ↦ (hg_cont y).aestronglyMeasurable)
    ((hg_cont y₀).integrable_of_hasCompactSupport (μ := volume)
      (HasCompactSupport.intro hK fun v hv ↦ by simp [(hzero y₀ hv).1]))
    (hDc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v y hy ↦ by
      by_cases hv : v ∈ K
      · rw [Set.indicator_of_mem hv]; exact hC (y, v) ⟨hy, hv⟩
      · rw [Set.indicator_of_notMem hv, (hzero y hv).2, norm_zero])
    hbound_int
    (Filter.Eventually.of_forall fun v y _ ↦ by
      have hderiv := ((hg.differentiable one_ne_zero (y, v)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) y v)).const_mul (w v)
      change HasFDerivAt (fun z ↦ w v * g z v)
        (w v • (fderiv ℝ (fun p : H × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2) (y, v)).comp
          (ContinuousLinearMap.inl ℝ H (EuclideanSpace ℝ (Fin d)))) y at hderiv
      exact hderiv)
  exact ⟨hD_int, by convert hmain using 1; congr 1; funext v; exact (hD_eq y₀ v).symm⟩
private lemma vp_slice_contDiff {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f p.1 p.2.1 p.2.2)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ 2 (f t x) :=
  hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
private lemma vp_slice_compactSupport {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : ∃ R : ℝ, ∀ t x v, R ≤ ‖v‖ → f t x v = 0)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : HasCompactSupport (f t x) := by
  obtain ⟨R, hR⟩ := hsupp
  exact HasCompactSupport.intro (isCompact_closedBall 0 (max R 1)) fun v hv ↦
    hR t x v ((le_max_left R 1).trans (le_of_not_gt fun hlt ↦
      hv (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hlt.le))))
private lemma vp_moment_identities {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f p.1 p.2.1 p.2.2)) (hsupp : ∃ R : ℝ, ∀ s y v, R ≤ ‖v‖ → f s y v = 0)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (hw : Continuous w)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ ∫ v, w v * f s x v) t = ∫ v, w v * deriv (fun s ↦ f s x v) t ∧
      velDiv (fun y ↦ WithLp.toLp 2 (fun k ↦ ∫ v, w v * v k * f t y v)) x =
        -∫ v, w v * advectionOp (f t) x v ∧
      Integrable (fun v ↦ w v * advectionOp (f t) x v) := by
  obtain ⟨R, hR⟩ := hsupp
  have hg_t : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ f p.1 x p.2) :=
    (hf.of_le (by norm_num)).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hg_x : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f t p.1 p.2) :=
    (hf.of_le (by norm_num)).comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
  obtain ⟨hInt_t, hF_t⟩ := hasFDerivAt_integral_param_mul hg_t ⟨R, fun s v hv ↦ hR s x v hv⟩ hw t
  have hderiv : deriv (fun s ↦ ∫ v, w v * f s x v) t = ∫ v, w v * deriv (fun s ↦ f s x v) t := by
    rw [hF_t.hasDerivAt.deriv, ContinuousLinearMap.integral_apply hInt_t (1 : ℝ)]
    simp [fderiv_eq_smul_deriv]
  have hInt_k (k : Fin d) : Integrable (fun v ↦ (w v * v k) * fderiv ℝ (fun y ↦ f t y v) x
      (EuclideanSpace.single k 1)) := by
    obtain ⟨hIm, _⟩ := hasFDerivAt_integral_param_mul hg_x ⟨R, fun y v hv ↦ hR t y v hv⟩
      (hw.mul (coordProj k).continuous) x
    simpa [smul_eq_mul] using hIm.apply_continuousLinearMap (EuclideanSpace.single k 1)
  have hdiv : velDiv (fun y ↦ WithLp.toLp 2 (fun k ↦ ∫ v, w v * v k * f t y v)) x =
      -∫ v, w v * advectionOp (f t) x v := by
    rw [velDiv_def]
    have hterm (k : Fin d) : fderiv ℝ (fun y ↦ (WithLp.toLp 2
        (fun m ↦ ∫ v, w v * v m * f t y v)) k) x (EuclideanSpace.single k 1) =
        ∫ v, (w v * v k) * fderiv ℝ (fun y ↦ f t y v) x (EuclideanSpace.single k 1) := by
      obtain ⟨hIk, hFk⟩ := hasFDerivAt_integral_param_mul hg_x ⟨R, fun y v hv ↦ hR t y v hv⟩
        (hw.mul (coordProj k).continuous) x
      rw [show (fun y ↦ (WithLp.toLp 2 (fun m ↦ ∫ v, w v * v m * f t y v)) k) =
        fun y ↦ ∫ v, (w * ⇑(coordProj k)) v * f t y v from by ext y; simp [coordProj, mul_assoc],
        hFk.fderiv, ContinuousLinearMap.integral_apply hIk]
      simp [coordProj, smul_eq_mul, mul_assoc]
    simp_rw [hterm]; rw [← integral_finsetSum _ fun k _ ↦ hInt_k k, ← integral_neg]
    congr 1; ext v; rw [advectionOp_def, mul_neg, neg_neg, PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [RCLike.inner_apply, conj_trivial, fderiv_single_eq_gradient]; ring
  have hIntA : Integrable (fun v ↦ w v * advectionOp (f t) x v) := by
    rw [show (fun v ↦ w v * advectionOp (f t) x v) = fun v ↦ -∑ k : Fin d,
      (w v * v k) * fderiv ℝ (fun y ↦ f t y v) x (EuclideanSpace.single k 1) from by
      ext v; rw [advectionOp_def, mul_neg, PiLp.inner_apply, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [RCLike.inner_apply, conj_trivial, fderiv_single_eq_gradient]; ring]
    exact (integrable_finsetSum _ fun k _ ↦ hInt_k k).neg
  exact ⟨hderiv, hdiv, hIntA⟩
/-- Continuity balance `\eqref{eq:continuity}`: $\partial_t \rho + \nabla_x \cdot J = 0$. -/
theorem continuity_eq_of_vpfp {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f p.1 p.2.1 p.2.2)) (hsupp : ∃ R : ℝ, ∀ s y v, R ≤ ‖v‖ → f s y v = 0)
    (ε t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hvpfp : ∀ v : EuclideanSpace ℝ (Fin d), deriv (fun s ↦ f s x v) t = advectionOp (f t) x v +
      ε⁻¹ * fokkerPlanckMaxwellianOp (localMaxwellian (E t x)) (f t x) v) :
    deriv (fun s ↦ macroDensity (f s x)) t + velDiv (fun y ↦ macroCurrent (f t y)) x = 0 := by
  obtain ⟨hderiv, hdiv, hIntA⟩ := vp_moment_identities hf hsupp (fun _ ↦ 1) continuous_const t x
  have hL := integral_fokkerPlanckMaxwellianOp_localMaxwellian_eq_zero (E t x)
    (vp_slice_contDiff hf t x) (vp_slice_compactSupport hsupp t x)
  have hcur : (fun y ↦ macroCurrent (f t y)) =
      fun y ↦ WithLp.toLp 2 (fun k ↦ ∫ v, (1 : ℝ) * v k * f t y v) := by
    ext y k; rw [macroCurrent_apply (fun j ↦ ((coordProj j).continuous.mul
      (vp_slice_contDiff hf t y).continuous).integrable_of_hasCompactSupport
      (vp_slice_compactSupport hsupp t y).mul_left) k]; simp
  rw [show (fun s ↦ macroDensity (f s x)) = fun s ↦ ∫ v, (1 : ℝ) * f s x v from by
    ext s; simp [macroDensity], hderiv, hcur, hdiv]
  simp only [one_mul] at hIntA ⊢
  rw [show (fun v ↦ deriv (fun s ↦ f s x v) t) = _ from funext hvpfp,
    integral_add hIntA (hL.1.const_mul ε⁻¹), integral_const_mul, hL.2, mul_zero, add_zero]; ring
/-- Momentum balance `\eqref{eq:momentum}`. -/
theorem momentum_eq_of_vpfp {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f p.1 p.2.1 p.2.2)) (hsupp : ∃ R : ℝ, ∀ s y v, R ≤ ‖v‖ → f s y v = 0)
    (ε t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (hvpfp : ∀ v : EuclideanSpace ℝ (Fin d), deriv (fun s ↦ f s x v) t = advectionOp (f t) x v +
      ε⁻¹ * fokkerPlanckMaxwellianOp (localMaxwellian (E t x)) (f t x) v) :
    deriv (fun s ↦ macroCurrent (f s x) i) t +
        velDiv (fun y ↦ WithLp.toLp 2 (fun k ↦ macroMomentumFlux (f t y) i k)) x =
      ε⁻¹ * (macroDensity (f t x) * E t x i - macroCurrent (f t x) i) := by
  obtain ⟨hderiv, hdiv, hIntA⟩ :=
    vp_moment_identities hf hsupp (fun v ↦ v i) (coordProj i).continuous t x
  have hcur : (fun s ↦ macroCurrent (f s x) i) = fun s ↦ ∫ v, v i * f s x v := by
    ext s; exact macroCurrent_apply (fun j ↦ ((coordProj j).continuous.mul
      (vp_slice_contDiff hf s x).continuous).integrable_of_hasCompactSupport
      (vp_slice_compactSupport hsupp s x).mul_left) i
  have hIntL : Integrable (fun v ↦ v i * (ε⁻¹ *
      fokkerPlanckMaxwellianOp (localMaxwellian (E t x)) (f t x) v)) := by
    have h0 := (integrable_mul_velDiv_flux (E t x) (vp_slice_contDiff hf t x)
      (vp_slice_compactSupport hsupp t x) (coordProj i).continuous).const_mul ε⁻¹
    exact h0.congr (Filter.Eventually.of_forall fun v ↦ by simp [coordProj, mul_left_comm])
  have hmom := integral_coord_mul_fokkerPlanckMaxwellianOp (E t x)
    (vp_slice_contDiff hf t x) (vp_slice_compactSupport hsupp t x) i
  rw [hcur, hderiv, show (fun y ↦ WithLp.toLp 2 (fun k ↦ macroMomentumFlux (f t y) i k)) =
    fun y ↦ WithLp.toLp 2 (fun k ↦ ∫ v, v i * v k * f t y v) from by
    ext y k; simp [macroMomentumFlux], hdiv,
    show (fun v ↦ v i * deriv (fun s ↦ f s x v) t) = fun v ↦ v i * advectionOp (f t) x v +
      v i * (ε⁻¹ * fokkerPlanckMaxwellianOp (localMaxwellian (E t x)) (f t x) v) from by
    ext v; rw [hvpfp v, mul_add], integral_add hIntA hIntL,
    show (∫ v, v i * (ε⁻¹ * fokkerPlanckMaxwellianOp (localMaxwellian (E t x)) (f t x) v)) =
      ε⁻¹ * ∫ v, v i * fokkerPlanckMaxwellianOp (localMaxwellian (E t x)) (f t x) v from by
    rw [← integral_const_mul]; congr 1; ext v; ring, hmom]; ring
/-- Macroscopic drift system `\eqref{eq:macro_drift}` from local Maxwellian closure $f = \rho M$. -/
theorem macroDrift_eq_of_continuity_localMaxwellian {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hcont : deriv (fun s ↦ macroDensity (f s x)) t + velDiv (fun y ↦ macroCurrent (f t y)) x = 0)
    (heq : ∀ s y v, f s y v = ρ s y * localMaxwellian (E s y) v) :
    deriv (fun s ↦ ρ s x) t + velDiv (fun y ↦ ρ t y • E t y) x = 0 := by
  have h1 : (fun s ↦ macroDensity (f s x)) = fun s ↦ ρ s x := by
    ext s; rw [show f s x = fun v ↦ ρ s x * localMaxwellian (E s x) v from funext (heq s x),
      macroDensity_mul_localMaxwellian]
  have h2 : (fun y ↦ macroCurrent (f t y)) = fun y ↦ ρ t y • E t y := by
    ext y k; rw [show f t y = fun v ↦ ρ t y * localMaxwellian (E t y) v from funext (heq t y),
      macroCurrent_mul_localMaxwellian]
  rw [h1, h2] at hcont; exact hcont
end Operators
/-! ### 3. Continuous DLR Ansatz, Tangent Projection, and K--S--L Separability -/
section ContinuousDLR
/-- Continuous rank-`r` dynamical low-rank ansatz. -/
def lowRankExpansion {d_x d_v r : ℕ} (X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin r, X i x * S i j * V j v
/-- Unfolded definition of `lowRankExpansion`. -/
theorem lowRankExpansion_def {d_x d_v r : ℕ} (X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) :
    lowRankExpansion X S V x v =
      ∑ i : Fin r, ∑ j : Fin r, X i x * S i j * V j v := by rw [lowRankExpansion]
/-- K-step spatial factor $K_j(x) = \sum_i X_i(x) S_{ij}$. -/
def kMode {d_x r : ℕ} (X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (j : Fin r) (x : EuclideanSpace ℝ (Fin d_x)) : ℝ :=
  ∑ i : Fin r, X i x * S i j
/-- K-form low-rank expansion $f(x, v) = \sum_j K_j(x) V_j(v)$. -/
def kFormExpansion {d_x d_v r : ℕ} (K : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ)
    (V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) : ℝ :=
  ∑ j : Fin r, K j x * V j v
/-- Unfolded definition of `kFormExpansion`. -/
theorem kFormExpansion_def {d_x d_v r : ℕ} (K : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ)
    (V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) :
    kFormExpansion K V x v = ∑ j : Fin r, K j x * V j v := by rw [kFormExpansion]
/-- Equivalence between `lowRankExpansion` and `kFormExpansion` (`\eqref{eq:f_K_form}`). -/
theorem lowRankExpansion_eq_kFormExpansion {d_x d_v r : ℕ}
    (X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) :
    lowRankExpansion X S V x v = kFormExpansion (kMode X S) V x v := by
  rw [lowRankExpansion_def, kFormExpansion_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [kMode, Finset.sum_mul]
/-- L-step velocity factor $L_i(v) = \sum_j S_{ij} V_j(v)$. -/
def lMode {d_v r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ)
    (V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ) (i : Fin r) (v : EuclideanSpace ℝ (Fin d_v)) : ℝ :=
  ∑ j : Fin r, S i j * V j v
/-- L-form low-rank expansion $f(x, v) = \sum_i X_i(x) L_i(v)$. -/
def lFormExpansion {d_x d_v r : ℕ} (X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ)
    (L : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) : ℝ :=
  ∑ i : Fin r, X i x * L i v
/-- Unfolded definition of `lFormExpansion`. -/
theorem lFormExpansion_def {d_x d_v r : ℕ} (X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ)
    (L : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) :
    lFormExpansion X L x v = ∑ i : Fin r, X i x * L i v := by rw [lFormExpansion]
/-- Equivalence between `lowRankExpansion` and `lFormExpansion` (`\eqref{eq:f_L_form}`). -/
theorem lowRankExpansion_eq_lFormExpansion {d_x d_v r : ℕ}
    (X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) :
    lowRankExpansion X S V x v = lFormExpansion X (lMode S V) x v := by
  rw [lowRankExpansion_def, lFormExpansion_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [lMode, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Spatial $L^2(\Omega_x)$ inner product. -/
def spatialInner {d_x : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d_x)))
    (φ ψ : EuclideanSpace ℝ (Fin d_x) → ℝ) : ℝ := ∫ x in Ω_x, φ x * ψ x
/-- Unfolded definition of `spatialInner`. -/
theorem spatialInner_def {d_x : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d_x)))
    (φ ψ : EuclideanSpace ℝ (Fin d_x) → ℝ) :
    spatialInner Ω_x φ ψ = ∫ x in Ω_x, φ x * ψ x := by rw [spatialInner]
/-- Velocity $L^2(\mathbb{R}^{d_v})$ inner product. -/
def velInner {d_v : ℕ} (φ ψ : EuclideanSpace ℝ (Fin d_v) → ℝ) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin d_v), φ v * ψ v
/-- Unfolded definition of `velInner`. -/
theorem velInner_def {d_v : ℕ} (φ ψ : EuclideanSpace ℝ (Fin d_v) → ℝ) :
    velInner φ ψ = ∫ v : EuclideanSpace ℝ (Fin d_v), φ v * ψ v := by rw [velInner]
/-- Phase-space $L^2(\Omega_x \times \mathbb{R}^{d_v})$ inner product. -/
def phaseInner {d_x d_v : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d_x)))
    (φ ψ : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_v) → ℝ) : ℝ :=
  ∫ x in Ω_x, ∫ v : EuclideanSpace ℝ (Fin d_v), φ x v * ψ x v
/-- Unfolded definition of `phaseInner`. -/
theorem phaseInner_def {d_x d_v : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d_x)))
    (φ ψ : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_v) → ℝ) :
    phaseInner Ω_x φ ψ = ∫ x in Ω_x, ∫ v : EuclideanSpace ℝ (Fin d_v), φ x v * ψ x v := by
  rw [phaseInner]
/-- Spatial $L^2(\Omega_x)$-orthonormality of $\{X_i\}_{i=1}^r$. -/
def IsSpatialOrthonormal {d_x r : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d_x)))
    (X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ) : Prop :=
  (∀ i : Fin r, MemLp (X i) 2 (volume.restrict Ω_x)) ∧
    ∀ i j : Fin r, spatialInner Ω_x (X i) (X j) = if i = j then 1 else 0
/-- Velocity $L^2(\mathbb{R}^{d_v})$-orthonormality of $\{V_j\}_{j=1}^r$. -/
def IsVelOrthonormal {d_v r : ℕ} (V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ) : Prop :=
  (∀ j : Fin r, MemLp (V j) 2 volume) ∧
    ∀ i j : Fin r, velInner (V i) (V j) = if i = j then 1 else 0
/-- Orthogonal spatial $L^2(\Omega_x)$ projector $P_X$. -/
def projBasisX {d_x r : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d_x)))
    (X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d_x) → ℝ) (x : EuclideanSpace ℝ (Fin d_x)) : ℝ :=
  ∑ i : Fin r, spatialInner Ω_x φ (X i) * X i x
/-- Unfolded definition of `projBasisX`. -/
theorem projBasisX_def {d_x r : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d_x)))
    (X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d_x) → ℝ) (x : EuclideanSpace ℝ (Fin d_x)) :
    projBasisX Ω_x X φ x = ∑ i : Fin r, spatialInner Ω_x φ (X i) * X i x := by rw [projBasisX]
/-- Orthogonal velocity $L^2(\mathbb{R}^{d_v})$ projector $P_V$. -/
def projBasisV {d_v r : ℕ} (V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d_v) → ℝ) (v : EuclideanSpace ℝ (Fin d_v)) : ℝ :=
  ∑ j : Fin r, velInner ψ (V j) * V j v
/-- Unfolded definition of `projBasisV`. -/
theorem projBasisV_def {d_v r : ℕ} (V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d_v) → ℝ) (v : EuclideanSpace ℝ (Fin d_v)) :
    projBasisV V ψ v = ∑ j : Fin r, velInner ψ (V j) * V j v := by rw [projBasisV]
/-- Phase-space spatial projector $(P_X \otimes I)$. -/
def projXPhase {d_x d_v r : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d_x)))
    (X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ)
    (g : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) : ℝ :=
  projBasisX Ω_x X (fun y ↦ g y v) x
/-- Unfolded definition of `projXPhase`. -/
theorem projXPhase_def {d_x d_v r : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d_x)))
    (X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ)
    (g : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) :
    projXPhase Ω_x X g x v = projBasisX Ω_x X (fun y ↦ g y v) x := by rw [projXPhase]
/-- Phase-space velocity projector $(I \otimes P_V)$. -/
def projVPhase {d_x d_v r : ℕ} (V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (g : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) : ℝ :=
  projBasisV V (g x) v
/-- Unfolded definition of `projVPhase`. -/
theorem projVPhase_def {d_x d_v r : ℕ} (V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (g : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) :
    projVPhase V g x v = projBasisV V (g x) v := by rw [projVPhase]
/-- Tensor-product projector $(P_X \otimes P_V)$. -/
def projXVPhase {d_x d_v r : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d_x)))
    (X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ) (V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (g : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin r, phaseInner Ω_x g (fun y w ↦ X i y * V j w) * (X i x * V j v)
/-- Unfolded definition of `projXVPhase`. -/
theorem projXVPhase_def {d_x d_v r : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d_x)))
    (X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ) (V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (g : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) :
    projXVPhase Ω_x X V g x v =
      ∑ i : Fin r, ∑ j : Fin r,
        phaseInner Ω_x g (fun y w ↦ X i y * V j w) * (X i x * V j v) := by rw [projXVPhase]
/-- Tangent space projector :
$(I \otimes P_V) g - (P_X \otimes P_V) g + (P_X \otimes I) g$. -/
def contTangentProj {d_x d_v r : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d_x)))
    (X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ) (V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (g : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) : ℝ :=
  projVPhase V g x v - projXVPhase Ω_x X V g x v + projXPhase Ω_x X g x v
/-- Unfolded definition of `contTangentProj`. -/
theorem contTangentProj_def {d_x d_v r : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d_x)))
    (X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ) (V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (g : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) :
    contTangentProj Ω_x X V g x v =
      projVPhase V g x v - projXVPhase Ω_x X V g x v +
        projXPhase Ω_x X g x v := by rw [contTangentProj]
/-- Reproducing property of `projBasisX` on $\mathrm{span}\{X_i\}$. -/
theorem projBasisX_span {d_x r : ℕ} {Ω_x : Set (EuclideanSpace ℝ (Fin d_x))}
    {X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ} (hX : IsSpatialOrthonormal Ω_x X)
    (c : Fin r → ℝ) (x : EuclideanSpace ℝ (Fin d_x)) :
    projBasisX Ω_x X (fun y ↦ ∑ m : Fin r, c m * X m y) x = ∑ m : Fin r, c m * X m x := by
  rw [projBasisX]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsp : spatialInner Ω_x (fun y ↦ ∑ m : Fin r, c m * X m y) (X i) = c i := by
    simp_rw [spatialInner, Finset.sum_mul]
    rw [integral_finsetSum _ fun m _ ↦ by
      simpa [mul_assoc] using ((hX.1 m).integrable_mul (hX.1 i)).const_mul (c m)]
    simp_rw [show ∀ m : Fin r, (∫ y in Ω_x, c m * X m y * X i y) =
      c m * spatialInner Ω_x (X m) (X i) from fun m ↦ by
      rw [spatialInner, ← integral_const_mul]; congr 1; ext y; ring, hX.2]; simp
  rw [hsp]
/-- Idempotence of `projBasisX`. -/
theorem projBasisX_idem {d_x r : ℕ} {Ω_x : Set (EuclideanSpace ℝ (Fin d_x))}
    {X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ} (hX : IsSpatialOrthonormal Ω_x X)
    (φ : EuclideanSpace ℝ (Fin d_x) → ℝ) :
    projBasisX Ω_x X (projBasisX Ω_x X φ) = projBasisX Ω_x X φ := by
  ext x; exact projBasisX_span hX (fun i ↦ spatialInner Ω_x φ (X i)) x
/-- Reproducing property of `projBasisV` on $\mathrm{span}\{V_j\}$. -/
theorem projBasisV_span {d_v r : ℕ} {V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ}
    (hV : IsVelOrthonormal V) (c : Fin r → ℝ) (v : EuclideanSpace ℝ (Fin d_v)) :
    projBasisV V (fun w ↦ ∑ ℓ : Fin r, c ℓ * V ℓ w) v = ∑ ℓ : Fin r, c ℓ * V ℓ v := by
  rw [projBasisV]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hvp : velInner (fun w ↦ ∑ ℓ : Fin r, c ℓ * V ℓ w) (V j) = c j := by
    simp_rw [velInner, Finset.sum_mul]
    rw [integral_finsetSum _ fun ℓ _ ↦ by
      simpa [mul_assoc] using ((hV.1 ℓ).integrable_mul (hV.1 j)).const_mul (c ℓ)]
    simp_rw [show ∀ ℓ : Fin r, (∫ w, c ℓ * V ℓ w * V j w) = c ℓ * velInner (V ℓ) (V j) from
      fun ℓ ↦ by rw [velInner, ← integral_const_mul]; congr 1; ext w; ring, hV.2]; simp
  rw [hvp]
/-- Idempotence of `projBasisV`. -/
theorem projBasisV_idem {d_v r : ℕ} {V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ}
    (hV : IsVelOrthonormal V) (ψ : EuclideanSpace ℝ (Fin d_v) → ℝ) :
    projBasisV V (projBasisV V ψ) = projBasisV V ψ := by
  ext v; exact projBasisV_span hV (fun j ↦ velInner ψ (V j)) v
private lemma velInner_kForm_basis {d_x d_v r : ℕ} {V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ}
    (hV : IsVelOrthonormal V) (K : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ)
    (y : EuclideanSpace ℝ (Fin d_x)) (j : Fin r) (c : ℝ) :
    (∫ w, kFormExpansion K V y w * (c * V j w)) = K j y * c := by
  simp_rw [kFormExpansion_def, Finset.sum_mul]
  rw [integral_finsetSum _ fun ℓ _ ↦ by simpa [mul_left_comm, mul_assoc] using
    ((hV.1 ℓ).integrable_mul (hV.1 j)).const_mul (K ℓ y * c)]
  simp_rw [show ∀ ℓ : Fin r, (∫ w, K ℓ y * V ℓ w * (c * V j w)) =
    (K ℓ y * c) * velInner (V ℓ) (V j) from fun ℓ ↦ by
    rw [velInner, ← integral_const_mul]; congr 1; ext w; ring, hV.2]; simp
private lemma velInner_lForm_basis {d_x d_v r : ℕ} {X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ}
    {V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ} {L : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ}
    (hL : ∀ m j : Fin r, Integrable (fun w ↦ L m w * V j w))
    (y : EuclideanSpace ℝ (Fin d_x)) (j : Fin r) (c : ℝ) :
    (∫ w, lFormExpansion X L y w * (c * V j w)) =
      ∑ m : Fin r, velInner (L m) (V j) * (X m y * c) := by
  simp_rw [lFormExpansion_def, Finset.sum_mul]
  rw [integral_finsetSum _ fun m _ ↦ by
    simpa [mul_left_comm, mul_assoc] using (hL m j).const_mul (X m y * c)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show (fun w ↦ X m y * L m w * (c * V j w)) =
    fun w ↦ (X m y * c) * (L m w * V j w) from by ext w; ring, integral_const_mul, ← velInner]
  ring
/-- Action of `contTangentProj` on K-form functions $f(x, v) = \sum_\ell K_\ell(x) V_\ell(v)$. -/
theorem contTangentProj_kFormExpansion {d_x d_v r : ℕ} {Ω_x : Set (EuclideanSpace ℝ (Fin d_x))}
    {X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ} {V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ}
    (hV : IsVelOrthonormal V) {K : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hK : ∀ ℓ i : Fin r, IntegrableOn (fun y ↦ K ℓ y * X i y) Ω_x)
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) :
    contTangentProj Ω_x X V (kFormExpansion K V) x v = kFormExpansion K V x v := by
  have hPV : projVPhase V (kFormExpansion K V) x v = kFormExpansion K V x v := by
    rw [projVPhase]; exact projBasisV_span hV (fun ℓ ↦ K ℓ x) v
  have hPX : projXPhase Ω_x X (kFormExpansion K V) x v =
      ∑ i : Fin r, ∑ ℓ : Fin r, spatialInner Ω_x (K ℓ) (X i) * (X i x * V ℓ v) := by
    rw [projXPhase, projBasisX]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [spatialInner, kFormExpansion_def, Finset.sum_mul]
    rw [integral_finsetSum _ fun ℓ _ ↦ by
      simpa [mul_right_comm] using (hK ℓ i).mul_const (V ℓ v), Finset.sum_mul]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [show (fun y ↦ K ℓ y * V ℓ v * X i y) = fun y ↦ V ℓ v * (K ℓ y * X i y) by ext y; ring,
        integral_const_mul, ← spatialInner]; ring
  have hPXV : projXVPhase Ω_x X V (kFormExpansion K V) x v =
      ∑ i : Fin r, ∑ j : Fin r, spatialInner Ω_x (K j) (X i) * (X i x * V j v) := by
    rw [projXVPhase]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [phaseInner, velInner_kForm_basis hV K _ j _]; rfl
  rw [contTangentProj_def, hPV, hPX, hPXV, sub_add_cancel]
/-- Action of `contTangentProj` on L-form functions $f(x, v) = \sum_m X_m(x) L_m(v)$. -/
theorem contTangentProj_lFormExpansion {d_x d_v r : ℕ} {Ω_x : Set (EuclideanSpace ℝ (Fin d_x))}
    {X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ} {V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ}
    (hX : IsSpatialOrthonormal Ω_x X) {L : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ}
    (hL : ∀ m j : Fin r, Integrable (fun w ↦ L m w * V j w))
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) :
    contTangentProj Ω_x X V (lFormExpansion X L) x v = lFormExpansion X L x v := by
  have hPX : projXPhase Ω_x X (lFormExpansion X L) x v = lFormExpansion X L x v := by
    rw [projXPhase]; simpa [lFormExpansion_def, mul_comm] using projBasisX_span hX (fun m ↦ L m v) x
  have hPV : projVPhase V (lFormExpansion X L) x v =
      ∑ i : Fin r, ∑ j : Fin r, velInner (L i) (V j) * (X i x * V j v) := by
    rw [projVPhase, projBasisV, Finset.sum_comm]
    have hrow (j : Fin r) : velInner (lFormExpansion X L x) (V j) * V j v =
        ∑ i : Fin r, velInner (L i) (V j) * (X i x * V j v) := by
      have h1 := velInner_lForm_basis (X := X) hL x j 1
      simp only [one_mul] at h1
      rw [velInner, h1, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hrow]
  have hPXV : projXVPhase Ω_x X V (lFormExpansion X L) x v =
      ∑ i : Fin r, ∑ j : Fin r, velInner (L i) (V j) * (X i x * V j v) := by
    rw [projXVPhase]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [phaseInner, velInner_lForm_basis (X := X) hL _ j _]
    have hterm (m : Fin r) : IntegrableOn (fun y ↦ velInner (L m) (V j) * (X m y * X i y)) Ω_x :=
      ((hX.1 m).integrable_mul (hX.1 i)).const_mul _
    rw [integral_finsetSum _ fun m _ ↦ hterm m]
    simp_rw [show ∀ m : Fin r, (∫ y in Ω_x, velInner (L m) (V j) * (X m y * X i y)) =
      velInner (L m) (V j) * spatialInner Ω_x (X m) (X i) from fun m ↦ by
      rw [spatialInner, integral_const_mul], hX.2]; simp
  rw [contTangentProj_def, hPV, hPXV, hPX, sub_self, zero_add]
private lemma contTangentProj_add {d_x d_v r : ℕ} {Ω_x : Set (EuclideanSpace ℝ (Fin d_x))}
    {X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ} {V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ}
    (g₁ g₂ : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_v) → ℝ)
    (h1V : ∀ y j, Integrable (fun w ↦ g₁ y w * V j w))
    (h2V : ∀ y j, Integrable (fun w ↦ g₂ y w * V j w))
    (h1X : ∀ w i, IntegrableOn (fun y ↦ g₁ y w * X i y) Ω_x)
    (h2X : ∀ w i, IntegrableOn (fun y ↦ g₂ y w * X i y) Ω_x)
    (h1Y : ∀ i j, IntegrableOn (fun y ↦ ∫ w, g₁ y w * (X i y * V j w)) Ω_x)
    (h2Y : ∀ i j, IntegrableOn (fun y ↦ ∫ w, g₂ y w * (X i y * V j w)) Ω_x)
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) :
    contTangentProj Ω_x X V (fun y w ↦ g₁ y w + g₂ y w) x v =
      contTangentProj Ω_x X V g₁ x v + contTangentProj Ω_x X V g₂ x v := by
  have hPV : projVPhase V (fun y w ↦ g₁ y w + g₂ y w) x v =
      projVPhase V g₁ x v + projVPhase V g₂ x v := by
    simp only [projVPhase, projBasisV, velInner, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp_rw [add_mul, integral_add (h1V x j) (h2V x j), add_mul]
  have hPX : projXPhase Ω_x X (fun y w ↦ g₁ y w + g₂ y w) x v =
      projXPhase Ω_x X g₁ x v + projXPhase Ω_x X g₂ x v := by
    simp only [projXPhase, projBasisX, spatialInner, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp_rw [add_mul, integral_add (h1X v i) (h2X v i), add_mul]
  have hPXV : projXVPhase Ω_x X V (fun y w ↦ g₁ y w + g₂ y w) x v =
      projXVPhase Ω_x X V g₁ x v + projXVPhase Ω_x X V g₂ x v := by
    simp only [projXVPhase, phaseInner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (fun y ↦ ∫ w, (g₁ y w + g₂ y w) * (X i y * V j w)) = fun y ↦
        (∫ w, g₁ y w * (X i y * V j w)) + ∫ w, g₂ y w * (X i y * V j w) from by
      ext y; simp_rw [add_mul]
      exact integral_add (by simpa [mul_left_comm, mul_assoc] using (h1V y j).const_mul (X i y))
        (by simpa [mul_left_comm, mul_assoc] using (h2V y j).const_mul (X i y)),
      integral_add (h1Y i j) (h2Y i j), add_mul]
  rw [contTangentProj_def, contTangentProj_def, contTangentProj_def, hPV, hPX, hPXV]; ring
/-- `contTangentProj` fixes `ran(I ⊗ P_V) + ran(P_X ⊗ I)`. -/
theorem contTangentProj_add_kForm_lForm {d_x d_v r : ℕ} {Ω_x : Set (EuclideanSpace ℝ (Fin d_x))}
    {X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ} {V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ}
    (hX : IsSpatialOrthonormal Ω_x X) (hV : IsVelOrthonormal V)
    {K : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ} {L : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ}
    (hK : ∀ ℓ i : Fin r, IntegrableOn (fun y ↦ K ℓ y * X i y) Ω_x)
    (hL : ∀ m j : Fin r, Integrable (fun w ↦ L m w * V j w))
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) :
    contTangentProj Ω_x X V (fun y w ↦ kFormExpansion K V y w + lFormExpansion X L y w) x v =
      kFormExpansion K V x v + lFormExpansion X L x v := by
  have h1V (y : EuclideanSpace ℝ (Fin d_x)) (j : Fin r) :
      Integrable (fun w ↦ kFormExpansion K V y w * V j w) := by
    simp_rw [kFormExpansion_def, Finset.sum_mul]; exact integrable_finsetSum _ fun ℓ _ ↦ by
      simpa [mul_assoc] using ((hV.1 ℓ).integrable_mul (hV.1 j)).const_mul (K ℓ y)
  have h2V (y : EuclideanSpace ℝ (Fin d_x)) (j : Fin r) :
      Integrable (fun w ↦ lFormExpansion X L y w * V j w) := by
    simp_rw [lFormExpansion_def, Finset.sum_mul]
    exact integrable_finsetSum _ fun m _ ↦ by simpa [mul_assoc] using (hL m j).const_mul (X m y)
  have h1X (w : EuclideanSpace ℝ (Fin d_v)) (i : Fin r) :
      IntegrableOn (fun y ↦ kFormExpansion K V y w * X i y) Ω_x := by
    simp_rw [kFormExpansion_def, Finset.sum_mul]; exact integrable_finsetSum _ fun ℓ _ ↦ by
      simpa [mul_right_comm] using (hK ℓ i).mul_const (V ℓ w)
  have h2X (w : EuclideanSpace ℝ (Fin d_v)) (i : Fin r) :
      IntegrableOn (fun y ↦ lFormExpansion X L y w * X i y) Ω_x := by
    simp_rw [lFormExpansion_def, Finset.sum_mul]; exact integrable_finsetSum _ fun m _ ↦ by
      simpa [mul_right_comm] using ((hX.1 m).integrable_mul (hX.1 i)).mul_const (L m w)
  have h1Y (i j : Fin r) :
      IntegrableOn (fun y ↦ ∫ w, kFormExpansion K V y w * (X i y * V j w)) Ω_x := by
    simp_rw [velInner_kForm_basis hV K _ j _]; exact hK j i
  have h2Y (i j : Fin r) :
      IntegrableOn (fun y ↦ ∫ w, lFormExpansion X L y w * (X i y * V j w)) Ω_x := by
    simp_rw [velInner_lForm_basis (X := X) hL _ j _]
    exact integrable_finsetSum _ fun m _ ↦ ((hX.1 m).integrable_mul (hX.1 i)).const_mul _
  rw [contTangentProj_add (kFormExpansion K V) (lFormExpansion X L) h1V h2V h1X h2X h1Y h2Y x v,
    contTangentProj_kFormExpansion hV hK x v, contTangentProj_lFormExpansion hX hL x v]
/-- `contTangentProj` preserves `lowRankExpansion`. -/
theorem contTangentProj_lowRankExpansion {d_x d_v r : ℕ} {Ω_x : Set (EuclideanSpace ℝ (Fin d_x))}
    {X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ} (S : Matrix (Fin r) (Fin r) ℝ)
    {V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ} (hX : IsSpatialOrthonormal Ω_x X)
    (hV : IsVelOrthonormal V) (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) :
    contTangentProj Ω_x X V (lowRankExpansion X S V) x v = lowRankExpansion X S V x v := by
  rw [show lowRankExpansion X S V = kFormExpansion (kMode X S) V from by
    ext y w; exact lowRankExpansion_eq_kFormExpansion X S V y w]
  refine contTangentProj_kFormExpansion hV (fun ℓ i ↦ ?_) x v
  rw [show (fun y ↦ kMode X S ℓ y * X i y) = fun y ↦ ∑ m : Fin r, S m ℓ * (X m y * X i y) from by
    ext y; rw [kMode, Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring]
  exact integrable_finsetSum _ fun m _ ↦ ((hX.1 m).integrable_mul (hX.1 i)).const_mul _
/-- Idempotence of `contTangentProj` on
$\mathrm{ran}(I \otimes P_V) + \mathrm{ran}(P_X \otimes I)$. -/
theorem contTangentProj_idem_on_sum {d_x d_v r : ℕ} {Ω_x : Set (EuclideanSpace ℝ (Fin d_x))}
    {X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ} {V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ}
    (hX : IsSpatialOrthonormal Ω_x X) (hV : IsVelOrthonormal V)
    {K : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ} {L : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ}
    (hK : ∀ ℓ i : Fin r, IntegrableOn (fun y ↦ K ℓ y * X i y) Ω_x)
    (hL : ∀ m j : Fin r, Integrable (fun w ↦ L m w * V j w))
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) :
    contTangentProj Ω_x X V (contTangentProj Ω_x X V
        (fun y w ↦ kFormExpansion K V y w + lFormExpansion X L y w)) x v =
      contTangentProj Ω_x X V (fun y w ↦ kFormExpansion K V y w + lFormExpansion X L y w) x v := by
  have hfix : contTangentProj Ω_x X V (fun y w ↦ kFormExpansion K V y w + lFormExpansion X L y w) =
      fun y w ↦ kFormExpansion K V y w + lFormExpansion X L y w := by
    ext y w; exact contTangentProj_add_kForm_lForm hX hV hK hL y w
  rw [hfix, hfix]
/-- Idempotence of `contTangentProj` on arbitrary phase-space functions with integrable modes. -/
theorem contTangentProj_idem {d_x d_v r : ℕ} {Ω_x : Set (EuclideanSpace ℝ (Fin d_x))}
    {X : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ} {V : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ}
    (hX : IsSpatialOrthonormal Ω_x X) (hV : IsVelOrthonormal V)
    {g : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_v) → ℝ}
    (hgK : ∀ j i : Fin r, IntegrableOn (fun y ↦ velInner (g y) (V j) * X i y) Ω_x)
    (hgL : ∀ m j : Fin r, Integrable (fun w ↦ spatialInner Ω_x (fun y ↦ g y w) (X m) * V j w))
    (x : EuclideanSpace ℝ (Fin d_x)) (v : EuclideanSpace ℝ (Fin d_v)) :
    contTangentProj Ω_x X V (contTangentProj Ω_x X V g) x v = contTangentProj Ω_x X V g x v := by
  let Kg : Fin r → EuclideanSpace ℝ (Fin d_x) → ℝ := fun j y ↦
    velInner (g y) (V j) - ∑ i : Fin r, phaseInner Ω_x g (fun z w ↦ X i z * V j w) * X i y
  let Lg : Fin r → EuclideanSpace ℝ (Fin d_v) → ℝ := fun m w ↦
    spatialInner Ω_x (fun y ↦ g y w) (X m)
  rw [show contTangentProj Ω_x X V g = fun y w ↦ kFormExpansion Kg V y w + lFormExpansion X Lg y w
    from by
      ext y w; rw [contTangentProj_def, projVPhase, projBasisV, projXVPhase, projXPhase, projBasisX,
        kFormExpansion_def, lFormExpansion_def]
      simp only [Kg, Lg, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun i j ↦ phaseInner Ω_x g (fun z u ↦ X i z * V j u) * (X i y * V j w))]
      simp_rw [show ∀ j i, phaseInner Ω_x g (fun z u ↦ X i z * V j u) * X i y * V j w =
        phaseInner Ω_x g (fun z u ↦ X i z * V j u) * (X i y * V j w) from fun _ _ ↦ by ring,
        mul_comm (spatialInner Ω_x _ _) (X _ y)]]
  refine contTangentProj_add_kForm_lForm hX hV (fun j i ↦ ?_) hgL x v
  rw [show (fun y ↦ Kg j y * X i y) = fun y ↦ velInner (g y) (V j) * X i y -
    ∑ m : Fin r, phaseInner Ω_x g (fun z w ↦ X m z * V j w) * (X m y * X i y) from by
    ext y; simp only [Kg, sub_mul, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by ring]
  exact (hgK j i).sub
    (integrable_finsetSum _ fun m _ ↦ ((hX.1 m).integrable_mul (hX.1 i)).const_mul _)
private lemma gradient_sum_mul {d r : ℕ} {A : Fin r → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hA : ∀ m : Fin r, DifferentiableAt ℝ (A m) x)
    (c : Fin r → ℝ) :
    gradient (fun y ↦ ∑ m : Fin r, A m y * c m) x = ∑ m : Fin r, c m • gradient (A m) x := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [inner_gradient_left, fderiv_fun_sum fun m _ ↦ (hA m).mul_const (c m), sum_apply, sum_inner]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [fderiv_mul_const (hA m), smul_apply, smul_eq_mul, real_inner_smul_left,
      inner_gradient_left, mul_comm]
/-- **Separability of continuous advection** (K-step, line 231 / `\eqref{eq:K_comp_evo}`). -/
theorem integral_advectionOp_kForm_mul {d r : ℕ}
    (K : Fin r → EuclideanSpace ℝ (Fin d) → ℝ) (V : Fin r → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin r) (hK : ∀ ℓ : Fin r, DifferentiableAt ℝ (K ℓ) x)
    (hInt : ∀ ℓ : Fin r, ∀ k : Fin d,
      Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ v k * V ℓ v * V j v)) :
    ∫ v : EuclideanSpace ℝ (Fin d), advectionOp (kFormExpansion K V) x v * V j v =
      -∑ ℓ : Fin r, ∑ k : Fin d,
        (∫ v : EuclideanSpace ℝ (Fin d), v k * V ℓ v * V j v) * gradient (K ℓ) x k := by
  have hpt (v : EuclideanSpace ℝ (Fin d)) : advectionOp (kFormExpansion K V) x v * V j v =
      -∑ ℓ : Fin r, ∑ k : Fin d, (v k * V ℓ v * V j v) * gradient (K ℓ) x k := by
    rw [advectionOp_def, show (fun y ↦ kFormExpansion K V y v) = fun y ↦ ∑ ℓ, K ℓ y * V ℓ v
      from rfl, gradient_sum_mul hK (fun ℓ ↦ V ℓ v), inner_sum, neg_mul, Finset.sum_mul, neg_inj]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [inner_smul_right, PiLp.inner_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [RCLike.inner_apply, conj_trivial]; ring
  simp_rw [hpt, integral_neg]; congr 1
  rw [integral_finsetSum _ fun ℓ _ ↦ integrable_finsetSum _ fun k _ ↦
    (hInt ℓ k).mul_const (gradient (K ℓ) x k)]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ (hInt ℓ k).mul_const (gradient (K ℓ) x k)]
  exact Finset.sum_congr rfl fun k _ ↦ integral_mul_const _ _
/-- **Separability of continuous advection** (L-step, `\eqref{eq:L_comp_evo}`). -/
theorem integral_advectionOp_lForm_mul {d r : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d)))
    (X : Fin r → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin r → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin r) (hX : ∀ m : Fin r, Differentiable ℝ (X m))
    (hInt : ∀ m : Fin r, ∀ k : Fin d, IntegrableOn (fun x ↦ gradient (X m) x k * X i x) Ω_x) :
    ∫ x in Ω_x, advectionOp (lFormExpansion X L) x v * X i x =
      -∑ m : Fin r, ∑ k : Fin d, v k * L m v * ∫ x in Ω_x, gradient (X m) x k * X i x := by
  have hpt (x : EuclideanSpace ℝ (Fin d)) : advectionOp (lFormExpansion X L) x v * X i x =
      -∑ m : Fin r, ∑ k : Fin d, (v k * L m v) * (gradient (X m) x k * X i x) := by
    rw [advectionOp_def, show (fun y ↦ lFormExpansion X L y v) = fun y ↦ ∑ m, X m y * L m v
      from rfl, gradient_sum_mul (fun m ↦ hX m x) (fun m ↦ L m v), inner_sum, neg_mul,
      Finset.sum_mul, neg_inj]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_smul_right, PiLp.inner_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [RCLike.inner_apply, conj_trivial]; ring
  simp_rw [hpt, integral_neg]; congr 1
  rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun k _ ↦ (hInt m k).const_mul _]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ (hInt m k).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
/-- **Separability of continuous advection** (S-step, `\eqref{eq:S_comp_evo}`). -/
theorem phaseInner_advectionOp_lowRank {d r : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d)))
    (X : Fin r → EuclideanSpace ℝ (Fin d) → ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (V : Fin r → EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin r)
    (hX : ∀ m : Fin r, Differentiable ℝ (X m))
    (hIntX : ∀ m : Fin r, ∀ k : Fin d, IntegrableOn (fun x ↦ gradient (X m) x k * X i x) Ω_x)
    (hIntV : ∀ ℓ : Fin r, ∀ k : Fin d, Integrable (fun v ↦ v k * V ℓ v * V j v)) :
    phaseInner Ω_x (advectionOp (lowRankExpansion X S V)) (fun x v ↦ X i x * V j v) =
      -∑ m : Fin r, ∑ ℓ : Fin r, S m ℓ * ∑ k : Fin d,
        (∫ x in Ω_x, gradient (X m) x k * X i x) * (∫ v, v k * V ℓ v * V j v) := by
  have heq : lowRankExpansion X S V = kFormExpansion (kMode X S) V := by
    ext x v; exact lowRankExpansion_eq_kFormExpansion X S V x v
  have hinner (x : EuclideanSpace ℝ (Fin d)) :
      (∫ v, advectionOp (lowRankExpansion X S V) x v * (X i x * V j v)) =
        -∑ m : Fin r, ∑ ℓ : Fin r, S m ℓ * ∑ k : Fin d,
          (gradient (X m) x k * X i x) * (∫ v, v k * V ℓ v * V j v) := by
    rw [heq, show (fun v ↦ advectionOp (kFormExpansion (kMode X S) V) x v * (X i x * V j v)) =
      fun v ↦ X i x * (advectionOp (kFormExpansion (kMode X S) V) x v * V j v) from by
      ext v; ring, integral_const_mul, integral_advectionOp_kForm_mul (kMode X S) V x j
      (fun ℓ ↦ DifferentiableAt.fun_sum fun m _ ↦ (hX m x).mul_const (S m ℓ)) hIntV]
    have hgrad_k (ℓ : Fin r) (k : Fin d) :
        gradient (kMode X S ℓ) x k = ∑ m : Fin r, S m ℓ * gradient (X m) x k := by
      have hg : gradient (kMode X S ℓ) x = ∑ m : Fin r, S m ℓ • gradient (X m) x :=
        gradient_sum_mul (fun m ↦ hX m x) (fun m ↦ S m ℓ)
      change coordProj k (gradient (kMode X S ℓ) x) = _
      rw [hg, map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, smul_eq_mul]; rfl
    simp_rw [hgrad_k]; rw [mul_neg, neg_inj, Finset.mul_sum]; simp_rw [Finset.mul_sum]
    conv_lhs => arg 2; ext ℓ; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun ℓ _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [phaseInner, hinner, integral_neg]; congr 1
  have hInt1 (m ℓ : Fin r) : IntegrableOn (fun x ↦ S m ℓ *
      ∑ k : Fin d, (gradient (X m) x k * X i x) * ∫ v, v k * V ℓ v * V j v) Ω_x :=
    (integrable_finsetSum _ fun k _ ↦ (hIntX m k).mul_const _).const_mul _
  rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun ℓ _ ↦ hInt1 m ℓ]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_finsetSum _ fun ℓ _ ↦ hInt1 m ℓ]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ (hIntX m k).mul_const _]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_mul_const _ _
/-- Continuous projected DLR equation:
$\partial_t f = P_f(\mathcal{A}(f) + \varepsilon^{-1}\mathcal{L}(f))$. -/
def IsProjectedDLR {d r : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ → Fin r → EuclideanSpace ℝ (Fin d) → ℝ)
    (V : ℝ → Fin r → EuclideanSpace ℝ (Fin d) → ℝ)
    (E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε t : ℝ) : Prop :=
  ∀ x v, deriv (fun s ↦ f s x v) t = contTangentProj Ω_x (X t) (V t)
    (fun y w ↦ advectionOp (f t) y w +
      ε⁻¹ * fokkerPlanckMaxwellianOp (localMaxwellian (E t y)) (f t y) w) x v
/-- Unfolded definition of `IsProjectedDLR`. -/
theorem isProjectedDLR_def {d r : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ → Fin r → EuclideanSpace ℝ (Fin d) → ℝ)
    (V : ℝ → Fin r → EuclideanSpace ℝ (Fin d) → ℝ)
    (E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε t : ℝ) :
    IsProjectedDLR Ω_x f X V E ε t ↔
      ∀ x v, deriv (fun s ↦ f s x v) t = contTangentProj Ω_x (X t) (V t)
        (fun y w ↦ advectionOp (f t) y w +
          ε⁻¹ * fokkerPlanckMaxwellianOp (localMaxwellian (E t y)) (f t y) w) x v := by
  rw [IsProjectedDLR]
/-- Continuous K-step evolution:
$\partial_t K_j = \langle (\mathcal{A}+\varepsilon^{-1}\mathcal{L})f_K, V_j \rangle_v$. -/
def IsContinuousKStep {d r : ℕ} (K : ℝ → Fin r → EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Fin r → EuclideanSpace ℝ (Fin d) → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε t : ℝ) : Prop :=
  ∀ j x, deriv (fun s ↦ K s j x) t = velInner (fun v ↦
    advectionOp (kFormExpansion (K t) V) x v +
      ε⁻¹ * fokkerPlanckMaxwellianOp (localMaxwellian (E x)) (kFormExpansion (K t) V x) v) (V j)
/-- Unfolded definition of `IsContinuousKStep`. -/
theorem isContinuousKStep_def {d r : ℕ} (K : ℝ → Fin r → EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Fin r → EuclideanSpace ℝ (Fin d) → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε t : ℝ) :
    IsContinuousKStep K V E ε t ↔
      ∀ j x, deriv (fun s ↦ K s j x) t = velInner (fun v ↦
        advectionOp (kFormExpansion (K t) V) x v +
          ε⁻¹ * fokkerPlanckMaxwellianOp (localMaxwellian (E x))
            (kFormExpansion (K t) V x) v) (V j) := by rw [IsContinuousKStep]
/-- Continuous S-step ODE:
$\dot{S}_{ij} = -\langle (\mathcal{A}+\varepsilon^{-1}\mathcal{L})f, X_i V_j \rangle_{xv}$. -/
def IsContinuousSStep {d r : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d)))
    (X : Fin r → EuclideanSpace ℝ (Fin d) → ℝ) (S : ℝ → Matrix (Fin r) (Fin r) ℝ)
    (V : Fin r → EuclideanSpace ℝ (Fin d) → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε t : ℝ) : Prop :=
  ∀ i j, deriv (fun s ↦ S s i j) t = -phaseInner Ω_x (fun x v ↦
    advectionOp (lowRankExpansion X (S t) V) x v +
      ε⁻¹ * fokkerPlanckMaxwellianOp (localMaxwellian (E x)) (lowRankExpansion X (S t) V x) v)
    (fun x v ↦ X i x * V j v)
/-- Unfolded definition of `IsContinuousSStep`. -/
theorem isContinuousSStep_def {d r : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d)))
    (X : Fin r → EuclideanSpace ℝ (Fin d) → ℝ) (S : ℝ → Matrix (Fin r) (Fin r) ℝ)
    (V : Fin r → EuclideanSpace ℝ (Fin d) → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε t : ℝ) :
    IsContinuousSStep Ω_x X S V E ε t ↔
      ∀ i j, deriv (fun s ↦ S s i j) t = -phaseInner Ω_x (fun x v ↦
        advectionOp (lowRankExpansion X (S t) V) x v +
          ε⁻¹ * fokkerPlanckMaxwellianOp (localMaxwellian (E x)) (lowRankExpansion X (S t) V x) v)
        (fun x v ↦ X i x * V j v) := by rw [IsContinuousSStep]
/-- Continuous L-step evolution:
$\partial_t L_i = \langle (\mathcal{A}+\varepsilon^{-1}\mathcal{L})f_L, X_i \rangle_x$. -/
def IsContinuousLStep {d r : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d)))
    (X : Fin r → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ → Fin r → EuclideanSpace ℝ (Fin d) → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε t : ℝ) : Prop :=
  ∀ i v, deriv (fun s ↦ L s i v) t = spatialInner Ω_x (fun x ↦
    advectionOp (lFormExpansion X (L t)) x v +
      ε⁻¹ * fokkerPlanckMaxwellianOp (localMaxwellian (E x)) (lFormExpansion X (L t) x) v) (X i)
/-- Unfolded definition of `IsContinuousLStep`. -/
theorem isContinuousLStep_def {d r : ℕ} (Ω_x : Set (EuclideanSpace ℝ (Fin d)))
    (X : Fin r → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ → Fin r → EuclideanSpace ℝ (Fin d) → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε t : ℝ) :
    IsContinuousLStep Ω_x X L E ε t ↔
      ∀ i v, deriv (fun s ↦ L s i v) t = spatialInner Ω_x (fun x ↦
        advectionOp (lFormExpansion X (L t)) x v +
          ε⁻¹ * fokkerPlanckMaxwellianOp (localMaxwellian (E x))
            (lFormExpansion X (L t) x) v) (X i) := by rw [IsContinuousLStep]
end ContinuousDLR
/-! ### 4. Concrete `d_x = d_v = 1`, `r = 2` Non-Vacuity Checks -/
section NonVacuity
private def e1D : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
private lemma e1D_apply (t : ℝ) : (e1D t) 0 = t := rfl
private lemma measurePreserving_e1D : MeasurePreserving e1D volume volume :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
/-- Spatial domain $\Omega_x = [0, 1] \subset \mathbb{R}^1$ for 1D1V rank-2 checks. -/
def unitInterval1D : Set (EuclideanSpace ℝ (Fin 1)) := (coordProj 0) ⁻¹' Set.Icc (0 : ℝ) 1
/-- Orthonormal spatial basis $\{1, \sqrt{3}(2x - 1)\}$ on $\Omega_x = [0, 1]$. -/
def spatialBasisWitness : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ
  | 0 => fun _ ↦ 1
  | 1 => fun x ↦ Real.sqrt 3 * (2 * x 0 - 1)
/-- Orthonormal Hermite velocity basis $\{\psi_0, \psi_1\}$ on $\mathbb{R}^1$. -/
def velBasisWitness : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun j v ↦ TauCeti.hermiteFunction j.val (v 0)
/-- Orthonormality of `spatialBasisWitness` on `unitInterval1D`. -/
theorem isSpatialOrthonormal_spatialBasisWitness :
    IsSpatialOrthonormal unitInterval1D spatialBasisWitness := by
  have hpre : e1D ⁻¹' unitInterval1D = Set.Icc (0 : ℝ) 1 := by
    ext t; simp [unitInterval1D, coordProj, e1D_apply]
  refine ⟨fun i ↦ memLp_two_iff_integrable_sq ?_ |>.2 ?_, fun i j ↦ ?_⟩
  · fin_cases i
    · exact continuous_const.aestronglyMeasurable
    · exact (continuous_const.mul ((continuous_const.mul
        (coordProj 0).continuous).sub continuous_const)).aestronglyMeasurable
  · change IntegrableOn (fun x ↦ spatialBasisWitness i x ^ 2) unitInterval1D volume
    rw [← measurePreserving_e1D.integrableOn_comp_preimage e1D.measurableEmbedding, hpre]
    fin_cases i
    · have h0 : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1) := continuousOn_const
      simpa only [Function.comp_def, spatialBasisWitness, one_pow] using
        h0.integrableOn_Icc (μ := (volume : Measure ℝ))
    · have h1 : ContinuousOn (fun t : ℝ ↦ (Real.sqrt 3 * (2 * t - 1)) ^ 2) (Set.Icc 0 1) := by
        fun_prop
      simpa only [Function.comp_def, spatialBasisWitness, e1D_apply] using
        h1.integrableOn_Icc (μ := (volume : Measure ℝ))
  · rw [spatialInner, ← measurePreserving_e1D.setIntegral_preimage_emb e1D.measurableEmbedding,
      hpre, integral_Icc_eq_integral_Ioc (μ := (volume : Measure ℝ)),
      ← intervalIntegral.integral_of_le zero_le_one]
    have h01 : (∫ t in (0 : ℝ)..1, (1 : ℝ) * (Real.sqrt 3 * (2 * t - 1))) = 0 := by
      rw [show (fun t : ℝ ↦ (1 : ℝ) * (Real.sqrt 3 * (2 * t - 1))) =
        fun t ↦ Real.sqrt 3 * (2 * t ^ 1 - 1) from by ext t; ring,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub ((intervalIntegral.intervalIntegrable_pow 1).const_mul 2)
          intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_pow,
        intervalIntegral.integral_const]; norm_num
    fin_cases i <;> fin_cases j <;> simp only [↓reduceIte, spatialBasisWitness, e1D_apply]
    · simp
    · exact h01
    · rw [show (fun x : ℝ ↦ Real.sqrt 3 * (2 * x - 1) * 1) =
        fun t ↦ (1 : ℝ) * (Real.sqrt 3 * (2 * t - 1)) from by ext t; ring]; exact h01
    · rw [show (fun t : ℝ ↦ Real.sqrt 3 * (2 * t - 1) * (Real.sqrt 3 * (2 * t - 1))) =
        fun t ↦ 3 * (4 * t ^ 2 - 4 * t ^ 1 + 1) from by
        ext t; rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num)]; ring,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          (((intervalIntegral.intervalIntegrable_pow 2).const_mul 4).sub
            ((intervalIntegral.intervalIntegrable_pow 1).const_mul 4)) intervalIntegrable_const,
        intervalIntegral.integral_sub ((intervalIntegral.intervalIntegrable_pow 2).const_mul 4)
          ((intervalIntegral.intervalIntegrable_pow 1).const_mul 4),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_pow, intervalIntegral.integral_const]; norm_num
/-- Orthonormality of `velBasisWitness` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem isVelOrthonormal_velBasisWitness : IsVelOrthonormal velBasisWitness := by
  refine ⟨fun j ↦ ?_, fun i j ↦ ?_⟩
  · exact (TauCeti.memLp_two_hermiteFunction j.val).comp_measurePreserving
      measurePreserving_e1D.symm
  · rw [velInner, ← measurePreserving_e1D.integral_comp e1D.measurableEmbedding]
    simpa [velBasisWitness, e1D_apply, Fin.ext_iff] using
      TauCeti.integral_hermiteFunction_mul_hermiteFunction i.val j.val
private lemma integrable_coord_mul_velBasisWitness (ℓ j : Fin 2) (k : Fin 1) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦
      v k * velBasisWitness ℓ v * velBasisWitness j v) := by
  rw [← measurePreserving_e1D.integrable_comp_emb e1D.measurableEmbedding]
  have hk : k = 0 := Fin.eq_zero k; subst hk
  let q : Polynomial ℝ := Polynomial.X *
    ((TauCeti.hermiteDilated ℓ.val) * (TauCeti.hermiteDilated j.val))
  rw [show ((fun v : EuclideanSpace ℝ (Fin 1) ↦
      v 0 * velBasisWitness ℓ v * velBasisWitness j v) ∘ e1D) = fun t : ℝ ↦
      (q.eval t * Real.exp (-t ^ 2)) /
        (Real.sqrt ((ℓ.val.factorial : ℝ) * Real.sqrt Real.pi) *
          Real.sqrt ((j.val.factorial : ℝ) * Real.sqrt Real.pi)) from by
    ext t
    have henv : Real.exp (-(t ^ 2 / 2)) * Real.exp (-(t ^ 2 / 2)) = Real.exp (-t ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [Function.comp_apply, velBasisWitness, e1D_apply, TauCeti.hermiteFunction_def,
      ← TauCeti.eval_hermiteDilated, q, Polynomial.eval_mul, Polynomial.eval_X]
    rw [← henv]; ring]
  exact (TauCeti.integrable_eval_mul_exp_neg_sq q).div_const _
/-- Non-vacuity witness for 1D local Maxwellian normalization, drift moment, and annihilation. -/
theorem nonvacuity_localMaxwellian_1d (ρ : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    let E₁ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    0 < localMaxwellian E₁ v ∧ ∫ u, localMaxwellian E₁ u = 1 ∧
      ∫ u, u 0 * localMaxwellian E₁ u = 1 ∧
      macroCurrent (fun u ↦ ρ * localMaxwellian E₁ u) = ρ • E₁ ∧
      fokkerPlanckMaxwellianOp (localMaxwellian E₁) (fun u ↦ ρ * localMaxwellian E₁ u) v = 0 := by
  let E₁ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  exact ⟨localMaxwellian_pos E₁ v, integral_localMaxwellian_eq_one E₁,
    by simpa [E₁] using integral_coord_mul_localMaxwellian E₁ 0,
    macroCurrent_mul_localMaxwellian E₁ ρ, fokkerPlanckMaxwellianOp_mul_localMaxwellian E₁ ρ v⟩
/-- Non-vacuity witness: 1D1V rank-2 expansion preserved by `contTangentProj`. -/
theorem nonvacuity_contTangentProj_lowRank_1d_rank2 (x v : EuclideanSpace ℝ (Fin 1)) :
    let S := Matrix.of fun i j : Fin 2 ↦ (i.1 : ℝ) + 2 * (j.1 : ℝ) + 1
    contTangentProj unitInterval1D spatialBasisWitness velBasisWitness
      (lowRankExpansion spatialBasisWitness S velBasisWitness) x v =
      lowRankExpansion spatialBasisWitness S velBasisWitness x v :=
  contTangentProj_lowRankExpansion _ isSpatialOrthonormal_spatialBasisWitness
    isVelOrthonormal_velBasisWitness x v
/-- Non-vacuity witness: separability of continuous 1D1V advection for rank-2 K-form. -/
theorem nonvacuity_advection_separable_1d_rank2 (x : EuclideanSpace ℝ (Fin 1)) (j : Fin 2) :
    let K : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i y ↦ if i = 0 then y 0 else (y 0) ^ 2
    ∫ v : EuclideanSpace ℝ (Fin 1),
        advectionOp (kFormExpansion K velBasisWitness) x v * velBasisWitness j v =
      -∑ ℓ : Fin 2, ∑ k : Fin 1,
        (∫ v : EuclideanSpace ℝ (Fin 1), v k * velBasisWitness ℓ v * velBasisWitness j v) *
          gradient (K ℓ) x k := by
  let K : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i y ↦ if i = 0 then y 0 else (y 0) ^ 2
  refine integral_advectionOp_kForm_mul K velBasisWitness x j (fun ℓ ↦ ?_)
    (fun ℓ k ↦ integrable_coord_mul_velBasisWitness ℓ j k)
  fin_cases ℓ <;> first | exact (coordProj 0).differentiableAt |
    exact ((coordProj 0).differentiableAt.pow 2)
end NonVacuity
end Papers.arxiv_2601_11900
