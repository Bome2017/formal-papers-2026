module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniele A. Di Pietro, Simon Mendez,
Aurelio E. Spadotto, "Numerical simulation of biological capsules based on interface-fitted
polygonal meshes", arXiv:2610.18172 (v1), https://arxiv.org/abs/2610.18172.
Original paper copyright (c) 2026 Daniele A. Di Pietro, Simon Mendez, Aurelio E. Spadotto,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Curvilinear Membrane Geometry, Intrinsic Calculus, and Elastic/Bending Forces

Frenet-Serret frame geometry along closed arc-length curves, curvilinear intrinsic gradient,
divergence, and Laplace-Beltrami operators, curvilinear integration by parts, linear elastic
strain force density, Willmore-Helfrich bending energy and force density, and circular membrane
profiles from Section 2 and Section 3.1
of Di Pietro, Mendez, and Spadotto (`arXiv:2610.18172v1`).

## Main declarations

- **Frenet geometry**: `planeVec`, `outwardNormalRot`, `IsClosedArcLengthCurve`, `curveTangent`,
  `curveNormal`, `curveCurvatureVec`, `curveCurvature`, `inner_deriv_curveTangent_self`,
  `deriv_curveTangent_eq_neg_curveCurvature_smul`, `curveCurvatureVec_eq_curveCurvature_smul`,
  `deriv_curveNormal_eq_curveCurvature_smul`.
- **Intrinsic operators & integration by parts**: `vecOuter`, `intrinsicGradScalar`,
  `intrinsicGradVec`, `intrinsicDivVec`, `intrinsicDivTensor`, `intrinsicLaplacianScalar`,
  `intrinsicLaplacianVec`, `intrinsicDivTensor_vecOuter_curveTangent`,
  `intrinsicLaplacianScalar_eq_deriv_deriv`, `intrinsicLaplacianVec_eq_deriv_deriv`,
  `curveL2InnerVec`, `curveL2InnerTensor`, `curveL2InnerVec_intrinsicDivTensor_eq`,
  `curveL2InnerVec_intrinsicDivTensor_of_tangential`, `curveL2InnerVec_intrinsicLaplacianVec`,
  `div_ipp_printed_sign_counterexample`.
- **Membrane elasticity, bending & circles**: `membraneStrain`, `membraneTension`,
  `strainStressTensor`, `strainForceDensity`, `strainForceDensity_eq`,
  `curveL2InnerVec_strainForceDensity`, `bendingEnergy`, `bendingForceDensity`,
  `membraneForceDensity`, `circleCurve`, `isClosedArcLengthCurve_circleCurve`,
  `curveCurvature_circleCurve`, `bendingEnergy_circleCurve`, `bendingForceDensity_circleCurve`,
  `hasDerivAt_bendingEnergy_circleCurve_radial`,
  `curveL2InnerVec_bendingForceDensity_circleCurve_eq_neg_deriv`,
  `bending_virtual_work_sign_circle_counterexample`.

## Source correspondence

- `capsHHO.tex`, Section 2 (`\label{sec:pm-model}`, lines 306-356)
  and Section 3.1 (`\label{subsec:intf.disc}`, lines 454-471: `\label{eq:div-ipp}`).

## Formalization Notes

1. **Curvilinear divergence IBP (`\label{eq:div-ipp}`, line 460)**: under
   `d\hat{t}_γ/dη = -k \hat{n}_γ`, the curvature term is `+(σ, z ⊗ k \hat{n}_γ)_γ`
   (`curveL2InnerVec_intrinsicDivTensor_eq`, `div_ipp_printed_sign_counterexample`); for tangential
   `σ` it vanishes.
2. **Bending virtual-work sign (line 347 vs `\label{eq:f.bnd}`)**: the restoring force `f_bnd`
   satisfies `∫_γ f_bnd · δγ dη = -δE`
   (`curveL2InnerVec_bendingForceDensity_circleCurve_eq_neg_deriv`,
   `bending_virtual_work_sign_circle_counterexample`).
-/

public section

namespace Papers.arxiv_2610_18172

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Planar Coordinates, Outward Normal Rotation, and Frenet-Serret Geometry -/

/-- Construct a vector `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planeVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
theorem planeVec_def (x y : ℝ) : planeVec x y = WithLp.toLp 2 ![x, y] := by rfl
@[simp, grind =] theorem planeVec_apply_zero (x y : ℝ) : planeVec x y 0 = x := by rfl
@[simp, grind =] theorem planeVec_apply_one (x y : ℝ) : planeVec x y 1 = y := by rfl

private lemma planeVec_eq_smul_add (x y : ℝ) :
    planeVec x y = x • planeVec 1 0 + y • planeVec 0 1 := by ext i; fin_cases i <;> simp
private lemma inner_planeVec (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪planeVec x₁ y₁, planeVec x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma norm_sq_planeVec (x y : ℝ) : ‖planeVec x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma hasDerivAt_planeVec {f g : ℝ → ℝ} {f' g' η : ℝ}
    (hf : HasDerivAt f f' η) (hg : HasDerivAt g g' η) :
    HasDerivAt (fun s ↦ planeVec (f s) (g s)) (planeVec f' g') η := by
  rw [show (fun s ↦ planeVec (f s) (g s)) = fun s ↦ f s • planeVec 1 0 + g s • planeVec 0 1 from
    funext fun _ ↦ planeVec_eq_smul_add _ _, planeVec_eq_smul_add f' g']
  exact (hf.smul_const (planeVec 1 0)).add (hg.smul_const (planeVec 0 1))
private lemma continuous_euclidean_apply {X : Type*} [TopologicalSpace X]
    {f : X → EuclideanSpace ℝ (Fin 2)} (hf : Continuous f) (i : Fin 2) :
    Continuous fun x ↦ f x i := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).continuous.comp hf
private lemma hasDerivAt_euclidean_apply {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    {z' : EuclideanSpace ℝ (Fin 2)} {η : ℝ} (hz : HasDerivAt z z' η) (i : Fin 2) :
    HasDerivAt (fun s ↦ z s i) (z' i) η :=
  (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt η hz
private lemma periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {L : ℝ} (hf : Function.Periodic f L) : Function.Periodic (deriv f) L := fun η ↦ by
  rw [← deriv_comp_add_const f L η, funext hf]

/-- Planar quarter-turn linear isometry `(x₀, x₁) ↦ (x₁, -x₀)` sending the positively oriented unit
tangent of a counter-clockwise curve to its outward unit normal. -/
noncomputable def outwardNormalRot :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := planeVec (v 1) (-v 0)
  map_add' u v := by ext i; fin_cases i <;> simp [planeVec, add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp [planeVec]
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖planeVec (v 1) (-v 0)‖ ^ 2 = ‖v‖ ^ 2
    rw [norm_sq_planeVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs, add_comm]

section OutwardNormal
variable (v : EuclideanSpace ℝ (Fin 2))
theorem outwardNormalRot_def : outwardNormalRot v = planeVec (v 1) (-v 0) := by rfl
@[simp, grind =] theorem outwardNormalRot_apply_zero : outwardNormalRot v 0 = v 1 := by rfl
@[simp, grind =] theorem outwardNormalRot_apply_one : outwardNormalRot v 1 = -v 0 := by rfl
@[simp, grind =] theorem outwardNormalRot_planeVec (x y : ℝ) :
    outwardNormalRot (planeVec x y) = planeVec y (-x) := by rfl
/-- `outwardNormalRot` preserves the Euclidean norm. -/
theorem norm_outwardNormalRot : ‖outwardNormalRot v‖ = ‖v‖ := outwardNormalRot.norm_map v
@[simp, grind =] theorem inner_self_outwardNormalRot : ⟪v, outwardNormalRot v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, outwardNormalRot_apply_zero,
    outwardNormalRot_apply_one]; ring
@[simp, grind =] theorem inner_outwardNormalRot_self : ⟪outwardNormalRot v, v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_outwardNormalRot]
@[simp, grind =] theorem outwardNormalRot_outwardNormalRot :
    outwardNormalRot (outwardNormalRot v) = -v := by ext i; fin_cases i <;> simp
end OutwardNormal

/-- Orthonormal frame expansion along a unit vector `t` and `outwardNormalRot t`. -/
theorem eq_inner_smul_add_inner_outwardNormalRot_smul {t : EuclideanSpace ℝ (Fin 2)}
    (ht : ‖t‖ = 1) (w : EuclideanSpace ℝ (Fin 2)) :
    w = ⟪w, t⟫_ℝ • t + ⟪w, outwardNormalRot t⟫_ℝ • outwardNormalRot t := by
  have htsq : t 0 ^ 2 + t 1 ^ 2 = 1 := by
    have h1 : ‖t‖ ^ 2 = 1 := by rw [ht, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, outwardNormalRot_apply_zero,
      outwardNormalRot_apply_one]; linear_combination -w 0 * htsq
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, outwardNormalRot_apply_zero,
      outwardNormalRot_apply_one]; linear_combination -w 1 * htsq

/-- Predicate for a `C^4` closed planar curve `γ` of positive perimeter `L` parametrized by
arc-length (`‖deriv γ η‖ = 1` everywhere). -/
structure IsClosedArcLengthCurve (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) : Prop where
  /-- Strictly positive total arc-length `L > 0`. -/
  length_pos : 0 < L
  /-- Periodicity `γ (η + L) = γ η` along the closed contour. -/
  periodic : Function.Periodic γ L
  /-- `C^4` regularity so curvature `k` is `C^2` and `Δ_γ k` is classical. -/
  contDiff : ContDiff ℝ 4 γ
  /-- Unit-speed arc-length condition `‖dγ/dη‖ = 1` at all `η`. -/
  norm_deriv : ∀ η, ‖deriv γ η‖ = 1

theorem isClosedArcLengthCurve_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ} :
    IsClosedArcLengthCurve γ L ↔
      0 < L ∧ Function.Periodic γ L ∧ ContDiff ℝ 4 γ ∧ ∀ η, ‖deriv γ η‖ = 1 :=
  ⟨fun h ↦ ⟨h.length_pos, h.periodic, h.contDiff, h.norm_deriv⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

section FrenetDefs
variable (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (η : ℝ)
/-- Unit tangent vector `\hat{t}_γ(η) = dγ/dη` along `γ`. -/
noncomputable def curveTangent : EuclideanSpace ℝ (Fin 2) := deriv γ η
theorem curveTangent_def : curveTangent γ = deriv γ := by rfl
@[simp, grind =] theorem curveTangent_apply : curveTangent γ η = deriv γ η := by rfl
/-- Outward unit normal vector `\hat{n}_γ(η) = outwardNormalRot (\hat{t}_γ(η))`. -/
noncomputable def curveNormal : EuclideanSpace ℝ (Fin 2) := outwardNormalRot (curveTangent γ η)
theorem curveNormal_def : curveNormal γ η = outwardNormalRot (curveTangent γ η) := by rfl
@[simp, grind =] theorem curveNormal_apply :
    curveNormal γ η = outwardNormalRot (deriv γ η) := by rfl
/-- Curvature vector `\hat{k}_γ(η) = -d\hat{t}_γ/dη`. -/
noncomputable def curveCurvatureVec : EuclideanSpace ℝ (Fin 2) := -deriv (curveTangent γ) η
theorem curveCurvatureVec_def : curveCurvatureVec γ η = -deriv (curveTangent γ) η := by rfl
@[simp, grind =] theorem curveCurvatureVec_apply :
    curveCurvatureVec γ η = -deriv (deriv γ) η := by rfl
/-- Signed scalar curvature `k(η) = -⟪d\hat{t}_γ/dη, \hat{n}_γ(η)⟫_ℝ`. -/
noncomputable def curveCurvature : ℝ := -⟪deriv (curveTangent γ) η, curveNormal γ η⟫_ℝ
theorem curveCurvature_def :
    curveCurvature γ η = -⟪deriv (curveTangent γ) η, curveNormal γ η⟫_ℝ := by rfl
@[simp, grind =] theorem curveCurvature_apply :
    curveCurvature γ η = -⟪deriv (deriv γ) η, outwardNormalRot (deriv γ η)⟫_ℝ := by rfl
theorem norm_curveNormal : ‖curveNormal γ η‖ = ‖deriv γ η‖ := outwardNormalRot.norm_map _
theorem inner_curveTangent_curveNormal : ⟪curveTangent γ η, curveNormal γ η⟫_ℝ = 0 :=
  inner_self_outwardNormalRot _
theorem inner_curveNormal_curveTangent : ⟪curveNormal γ η, curveTangent γ η⟫_ℝ = 0 :=
  inner_outwardNormalRot_self _
end FrenetDefs

section FrenetLemmas
variable {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L η : ℝ}
/-- Non-vanishing of `curveNormal` when `‖deriv γ η‖ = 1`. -/
theorem curveNormal_ne_zero (h : ‖deriv γ η‖ = 1) : curveNormal γ η ≠ 0 := by
  intro h0; have hn : ‖curveNormal γ η‖ = 1 := by rw [norm_curveNormal, h]
  rw [h0, norm_zero] at hn; norm_num at hn
private lemma IsClosedArcLengthCurve.contDiff_curveTangent (hγ : IsClosedArcLengthCurve γ L) :
    ContDiff ℝ 3 (curveTangent γ) :=
  (show ContDiff ℝ ((3 : WithTop ℕ∞) + 1) γ from hγ.contDiff).deriv'
private lemma IsClosedArcLengthCurve.contDiff_curveNormal (hγ : IsClosedArcLengthCurve γ L) :
    ContDiff ℝ 3 (curveNormal γ) :=
  outwardNormalRot.toContinuousLinearMap.contDiff.comp hγ.contDiff_curveTangent
private lemma IsClosedArcLengthCurve.contDiff_curveCurvature (hγ : IsClosedArcLengthCurve γ L) :
    ContDiff ℝ 2 (curveCurvature γ) :=
  (((show ContDiff ℝ ((2 : WithTop ℕ∞) + 1) (curveTangent γ) from hγ.contDiff_curveTangent).deriv')
    |>.inner ℝ (hγ.contDiff_curveNormal.of_le (by norm_num))).neg
private lemma IsClosedArcLengthCurve.periodic_curveTangent (hγ : IsClosedArcLengthCurve γ L) :
    Function.Periodic (curveTangent γ) L := periodic_deriv hγ.periodic
private lemma IsClosedArcLengthCurve.periodic_curveNormal (hγ : IsClosedArcLengthCurve γ L) :
    Function.Periodic (curveNormal γ) L := fun s ↦
  congrArg outwardNormalRot (hγ.periodic_curveTangent s)

/-- Differentiating `‖\hat{t}_γ(s)‖^2 = 1` shows `d\hat{t}_γ/dη` is orthogonal to `\hat{t}_γ`. -/
theorem inner_deriv_curveTangent_self (ht : DifferentiableAt ℝ (curveTangent γ) η)
    (hunit : ∀ s, ‖curveTangent γ s‖ = 1) : ⟪deriv (curveTangent γ) η, curveTangent γ η⟫_ℝ = 0 := by
  have hsq := ht.hasDerivAt.norm_sq
  rw [show (fun s ↦ ‖curveTangent γ s‖ ^ 2) = fun _ ↦ (1 : ℝ) from
    funext fun s ↦ by rw [hunit s, one_pow]] at hsq
  have hzero := hsq.unique (hasDerivAt_const η (1 : ℝ))
  rw [real_inner_comm]; linarith

/-- First Frenet-Serret equation `d\hat{t}_γ/dη = -k(η) \hat{n}_γ(η)`. -/
theorem deriv_curveTangent_eq_neg_curveCurvature_smul (ht : DifferentiableAt ℝ (curveTangent γ) η)
    (hunit : ∀ s, ‖curveTangent γ s‖ = 1) :
    deriv (curveTangent γ) η = -curveCurvature γ η • curveNormal γ η := by
  have hexp := eq_inner_smul_add_inner_outwardNormalRot_smul (hunit η) (deriv (curveTangent γ) η)
  rw [inner_deriv_curveTangent_self ht hunit, zero_smul, zero_add] at hexp
  rw [hexp, curveCurvature_def, neg_neg]; rfl

/-- Relation `\hat{k}_γ(η) = k(η) \hat{n}_γ(η)` between curvature vector and scalar curvature. -/
theorem curveCurvatureVec_eq_curveCurvature_smul (ht : DifferentiableAt ℝ (curveTangent γ) η)
    (hunit : ∀ s, ‖curveTangent γ s‖ = 1) :
    curveCurvatureVec γ η = curveCurvature γ η • curveNormal γ η := by
  rw [curveCurvatureVec_def, deriv_curveTangent_eq_neg_curveCurvature_smul ht hunit,
    neg_smul, neg_neg]

/-- Second Frenet-Serret equation `d\hat{n}_γ/dη = k(η) \hat{t}_γ(η)`. -/
theorem deriv_curveNormal_eq_curveCurvature_smul (ht : DifferentiableAt ℝ (curveTangent γ) η)
    (hunit : ∀ s, ‖curveTangent γ s‖ = 1) :
    deriv (curveNormal γ) η = curveCurvature γ η • curveTangent γ η := by
  have hdn : HasDerivAt (curveNormal γ) (outwardNormalRot (deriv (curveTangent γ) η)) η :=
    outwardNormalRot.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt η ht.hasDerivAt
  rw [hdn.deriv, deriv_curveTangent_eq_neg_curveCurvature_smul ht hunit,
    neg_smul, map_neg, map_smul, curveNormal_def, outwardNormalRot_outwardNormalRot,
    smul_neg, neg_neg]
end FrenetLemmas

/-! ### Intrinsic Differential Operators and Curvilinear Integration by Parts -/

section VecOuter
variable (u v w : EuclideanSpace ℝ (Fin 2))
/-- Tensor outer product `(u ⊗ v)_{i,j} = u_i v_j` of two vectors in `EuclideanSpace ℝ (Fin 2)`. -/
def vecOuter : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ u i * v j
theorem vecOuter_def : vecOuter u v = Matrix.of fun i j ↦ u i * v j := by rfl
@[simp, grind =] theorem vecOuter_apply (i j : Fin 2) : vecOuter u v i j = u i * v j := by rfl
@[simp, grind =] theorem trace_vecOuter : (vecOuter u v).trace = ⟪u, v⟫_ℝ := by
  rw [Matrix.trace, PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
@[simp, grind =] theorem toEuclideanLin_vecOuter : (vecOuter u v).toEuclideanLin w = ⟪v, w⟫_ℝ • u :=
  by ext i; fin_cases i <;> (simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, vecOuter_apply, PiLp.smul_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, smul_eq_mul]; ring)
/-- Frobenius inner product of a 2-tensor `A` with `u ⊗ v`. -/
theorem frobenius_inner_vecOuter_eq_inner_toEuclideanLin (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ⟪A, vecOuter u v⟫_ℝ = ⟪u, A.toEuclideanLin v⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, vecOuter_apply, Matrix.toLpLin_apply, PiLp.toLp_apply,
    Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial]; ring
end VecOuter

private lemma frobenius_inner_one_left (B : Matrix (Fin 2) (Fin 2) ℝ) :
    ⟪(1 : Matrix (Fin 2) (Fin 2) ℝ), B⟫_ℝ = B.trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_one, Matrix.one_mul]

section IntrinsicOperators
variable (γ : ℝ → EuclideanSpace ℝ (Fin 2))
/-- Intrinsic surface gradient `∇_γ z = (dz/dη) \hat{t}_γ` of a scalar field `z`. -/
noncomputable def intrinsicGradScalar (z : ℝ → ℝ) (η : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  deriv z η • curveTangent γ η
theorem intrinsicGradScalar_def (z : ℝ → ℝ) (η : ℝ) :
    intrinsicGradScalar γ z η = deriv z η • curveTangent γ η := by rfl
@[simp, grind =] theorem intrinsicGradScalar_apply (z : ℝ → ℝ) (η : ℝ) (i : Fin 2) :
    intrinsicGradScalar γ z η i = deriv z η * deriv γ η i := by rfl
/-- Intrinsic surface gradient `∇_γ z = (dz/dη) ⊗ \hat{t}_γ` of a vector field `z`. -/
noncomputable def intrinsicGradVec (z : ℝ → EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := vecOuter (deriv z η) (curveTangent γ η)
theorem intrinsicGradVec_def (z : ℝ → EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    intrinsicGradVec γ z η = vecOuter (deriv z η) (curveTangent γ η) := by rfl
@[simp, grind =] theorem intrinsicGradVec_apply (z : ℝ → EuclideanSpace ℝ (Fin 2)) (η : ℝ)
    (i j : Fin 2) : intrinsicGradVec γ z η i j = deriv z η i * deriv γ η j := by rfl
/-- Intrinsic surface divergence `\mathrm{div}_γ z = \mathrm{tr}(∇_γ z)` of a vector field `z`. -/
noncomputable def intrinsicDivVec (z : ℝ → EuclideanSpace ℝ (Fin 2)) (η : ℝ) : ℝ :=
  (intrinsicGradVec γ z η).trace
theorem intrinsicDivVec_def (z : ℝ → EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    intrinsicDivVec γ z η = (intrinsicGradVec γ z η).trace := by rfl
@[simp, grind =] theorem intrinsicDivVec_eq_inner (z : ℝ → EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    intrinsicDivVec γ z η = ⟪deriv z η, curveTangent γ η⟫_ℝ := by
  rw [intrinsicDivVec_def, intrinsicGradVec_def, trace_vecOuter]
/-- Intrinsic surface divergence `(\mathrm{div}_γ σ)_i = ∑_j (dσ_{ij}/dη) (\hat{t}_γ)_j`. -/
noncomputable def intrinsicDivTensor (σ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (η : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin 2, deriv (fun s ↦ σ s i j) η * curveTangent γ η j
theorem intrinsicDivTensor_def (σ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (η : ℝ) :
    intrinsicDivTensor γ σ η =
      WithLp.toLp 2 fun i ↦ ∑ j : Fin 2, deriv (fun s ↦ σ s i j) η * curveTangent γ η j := by rfl
@[simp, grind =] theorem intrinsicDivTensor_apply (σ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (η : ℝ)
    (i : Fin 2) :
    intrinsicDivTensor γ σ η i = ∑ j : Fin 2, deriv (fun s ↦ σ s i j) η * deriv γ η j := by rfl
/-- Intrinsic Laplace-Beltrami operator `Δ_γ z = \mathrm{div}_γ (∇_γ z)` on a scalar field `z`. -/
noncomputable def intrinsicLaplacianScalar (z : ℝ → ℝ) (η : ℝ) : ℝ :=
  intrinsicDivVec γ (intrinsicGradScalar γ z) η
theorem intrinsicLaplacianScalar_def (z : ℝ → ℝ) (η : ℝ) :
    intrinsicLaplacianScalar γ z η = intrinsicDivVec γ (intrinsicGradScalar γ z) η := by rfl
/-- Intrinsic Laplace-Beltrami operator `Δ_γ z = \mathrm{div}_γ (∇_γ z)` on a vector field `z`. -/
noncomputable def intrinsicLaplacianVec (z : ℝ → EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    EuclideanSpace ℝ (Fin 2) := intrinsicDivTensor γ (intrinsicGradVec γ z) η
theorem intrinsicLaplacianVec_def (z : ℝ → EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    intrinsicLaplacianVec γ z η = intrinsicDivTensor γ (intrinsicGradVec γ z) η := by rfl
end IntrinsicOperators

/-- Curvilinear `L^2` inner product `(p, q)_γ = ∫_0^L ⟪p(η), q(η)⟫_ℝ dη` of vector fields. -/
noncomputable def curveL2InnerVec (L : ℝ) (p q : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ η in (0 : ℝ)..L, ⟪p η, q η⟫_ℝ
theorem curveL2InnerVec_def (L : ℝ) (p q : ℝ → EuclideanSpace ℝ (Fin 2)) :
    curveL2InnerVec L p q = ∫ η in (0 : ℝ)..L, ⟪p η, q η⟫_ℝ := by rfl
/-- Curvilinear `L^2` inner product `(A, B)_γ = ∫_0^L ⟪A(η), B(η)⟫_Frob dη` of 2-tensor fields. -/
noncomputable def curveL2InnerTensor (L : ℝ) (A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∫ η in (0 : ℝ)..L, ⟪A η, B η⟫_ℝ
theorem curveL2InnerTensor_def (L : ℝ) (A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    curveL2InnerTensor L A B = ∫ η in (0 : ℝ)..L, ⟪A η, B η⟫_ℝ := by rfl

/-- For any unit-speed curve with differentiable tangent at `η` and differentiable vector field `a`,
`\mathrm{div}_γ (a ⊗ \hat{t}_γ)(η) = da/dη(η)`. -/
theorem intrinsicDivTensor_vecOuter_curveTangent {γ a : ℝ → EuclideanSpace ℝ (Fin 2)} {η : ℝ}
    (ht : DifferentiableAt ℝ (curveTangent γ) η) (hunit : ∀ s, ‖curveTangent γ s‖ = 1)
    (ha : DifferentiableAt ℝ a η) :
    intrinsicDivTensor γ (fun s ↦ vecOuter (a s) (curveTangent γ s)) η = deriv a η := by
  have htsq : ∑ j : Fin 2, curveTangent γ η j * curveTangent γ η j = 1 := by
    have h1 : ‖curveTangent γ η‖ ^ 2 = 1 := by rw [hunit η, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1; simpa [Real.norm_eq_abs, sq_abs, sq] using h1
  have horth : ∑ j : Fin 2, deriv (curveTangent γ) η j * curveTangent γ η j = 0 := by
    have h0 := inner_deriv_curveTangent_self ht hunit
    rw [PiLp.inner_apply] at h0; simpa [mul_comm] using h0
  ext i; rw [intrinsicDivTensor_apply]
  have hd (j : Fin 2) : deriv (fun s ↦ a s i * curveTangent γ s j) η =
      deriv a η i * curveTangent γ η j + a η i * deriv (curveTangent γ) η j :=
    ((hasDerivAt_euclidean_apply ha.hasDerivAt i).mul
      (hasDerivAt_euclidean_apply ht.hasDerivAt j)).deriv
  calc ∑ j : Fin 2, deriv (fun s ↦ vecOuter (a s) (curveTangent γ s) i j) η * deriv γ η j
      = deriv a η i * (∑ j : Fin 2, curveTangent γ η j * curveTangent γ η j) +
          a η i * (∑ j : Fin 2, deriv (curveTangent γ) η j * curveTangent γ η j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show (fun s ↦ vecOuter (a s) (curveTangent γ s) i j) =
          fun s ↦ a s i * curveTangent γ s j from rfl, hd j, curveTangent_apply]; ring
    _ = deriv a η i := by rw [htsq, horth]; ring

section CurvilinearCalculus
variable {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}

/-- For an `IsClosedArcLengthCurve` and a `C^2` scalar field `z`, `Δ_γ z = d^2 z / dη^2`. -/
theorem intrinsicLaplacianScalar_eq_deriv_deriv (hγ : IsClosedArcLengthCurve γ L)
    {z : ℝ → ℝ} (hz : ContDiff ℝ 2 z) (η : ℝ) :
    intrinsicLaplacianScalar γ z η = deriv (deriv z) η := by
  have ht := hγ.contDiff_curveTangent.differentiable (by norm_num) η
  have hg : HasDerivAt (intrinsicGradScalar γ z)
      (deriv z η • deriv (curveTangent γ) η + deriv (deriv z) η • curveTangent γ η) η :=
    (hz.differentiable_deriv_two η).hasDerivAt.smul ht.hasDerivAt
  rw [intrinsicLaplacianScalar_def, intrinsicDivVec_eq_inner, hg.deriv, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    inner_deriv_curveTangent_self ht hγ.norm_deriv, curveTangent_apply, hγ.norm_deriv η]; ring

/-- For an `IsClosedArcLengthCurve` and a `C^2` vector field `z`, `Δ_γ z = d^2 z / dη^2`. -/
theorem intrinsicLaplacianVec_eq_deriv_deriv (hγ : IsClosedArcLengthCurve γ L)
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} (hz : ContDiff ℝ 2 z) (η : ℝ) :
    intrinsicLaplacianVec γ z η = deriv (deriv z) η :=
  intrinsicDivTensor_vecOuter_curveTangent
    (hγ.contDiff_curveTangent.differentiable (by norm_num) η) hγ.norm_deriv
    (hz.differentiable_deriv_two η)

private lemma intbl_fin2_sum2 {f : Fin 2 → Fin 2 → ℝ → ℝ} (L : ℝ)
    (hf : ∀ i j, Continuous (f i j)) :
    IntervalIntegrable (fun η ↦ ∑ i : Fin 2, ∑ j : Fin 2, f i j η) MeasureTheory.volume 0 L := by
  refine Continuous.intervalIntegrable ?_ 0 L
  simp only [Fin.sum_univ_two]; exact ((hf 0 0).add (hf 0 1)).add ((hf 1 0).add (hf 1 1))

/-- **Curvilinear integration by parts** on a closed arc-length curve `γ` of length `L`:
`(\mathrm{div}_γ σ, z)_γ = -(σ, ∇_γ z)_γ + (σ, z ⊗ k \hat{n}_γ)_γ`. -/
theorem curveL2InnerVec_intrinsicDivTensor_eq (hγ : IsClosedArcLengthCurve γ L)
    {σ : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hσ_per : Function.Periodic σ L)
    (hσ_diff : ∀ i j, ContDiff ℝ 1 (fun η ↦ σ η i j))
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} (hz_per : Function.Periodic z L)
    (hz_diff : ContDiff ℝ 1 z) :
    curveL2InnerVec L (intrinsicDivTensor γ σ) z =
      -curveL2InnerTensor L σ (intrinsicGradVec γ z) +
        curveL2InnerTensor L σ
          (fun η ↦ vecOuter (z η) (curveCurvature γ η • curveNormal γ η)) := by
  let term (i j : Fin 2) (η : ℝ) : ℝ := σ η i j * z η i * curveTangent γ η j
  let F (η : ℝ) : ℝ := term 0 0 η + term 0 1 η + (term 1 0 η + term 1 1 η)
  have ht_c1 : ContDiff ℝ 1 (curveTangent γ) := hγ.contDiff_curveTangent.of_le (by norm_num)
  have hF_per : F L = F 0 := by
    simpa [F, term] using
      show F (0 + L) = F 0 by simp only [F, term, hσ_per 0, hz_per 0, hγ.periodic_curveTangent 0]
  let g1 : ℝ → ℝ := fun η ↦ ⟪intrinsicDivTensor γ σ η, z η⟫_ℝ
  let g2 : ℝ → ℝ := fun η ↦ ⟪σ η, intrinsicGradVec γ z η⟫_ℝ
  let g3 : ℝ → ℝ := fun η ↦ ⟪σ η, vecOuter (z η) (curveCurvature γ η • curveNormal γ η)⟫_ℝ
  have hterm_d (i j : Fin 2) (η : ℝ) : HasDerivAt (term i j)
      ((deriv (fun s ↦ σ s i j) η * z η i + σ η i j * deriv z η i) * curveTangent γ η j +
        σ η i j * z η i * deriv (curveTangent γ) η j) η :=
    show HasDerivAt (((fun s ↦ σ s i j) * fun s ↦ z s i) * fun s ↦ curveTangent γ s j) _ η from
      ((((hσ_diff i j).differentiable one_ne_zero η).hasDerivAt.mul
        (hasDerivAt_euclidean_apply (hz_diff.differentiable one_ne_zero η).hasDerivAt i)).mul
        (hasDerivAt_euclidean_apply (ht_c1.differentiable one_ne_zero η).hasDerivAt j))
  have hF_deriv (η : ℝ) : HasDerivAt F (g1 η + g2 η - g3 η) η := by
    have hfrenet (j : Fin 2) : deriv (curveTangent γ) η j =
        -(curveCurvature γ η * curveNormal γ η j) := by
      rw [deriv_curveTangent_eq_neg_curveCurvature_smul
        (ht_c1.differentiable one_ne_zero η) hγ.norm_deriv]; simp
    convert ((hterm_d 0 0 η).add (hterm_d 0 1 η)).add ((hterm_d 1 0 η).add (hterm_d 1 1 η)) using 1
    simp only [g1, g2, g3, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two, intrinsicDivTensor_apply,
      intrinsicGradVec_apply, vecOuter_apply, PiLp.smul_apply, smul_eq_mul, curveTangent_apply,
      hfrenet]; ring
  have hi1 : IntervalIntegrable g1 MeasureTheory.volume 0 L := by
    simp only [g1, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, intrinsicDivTensor_apply,
      Finset.mul_sum]
    exact intbl_fin2_sum2 L fun i j ↦ (continuous_euclidean_apply hz_diff.continuous i).mul
      ((hσ_diff i j).continuous_deriv_one.mul (continuous_euclidean_apply ht_c1.continuous j))
  have hi2 : IntervalIntegrable g2 MeasureTheory.volume 0 L := by
    simp only [g2, Matrix.frobenius_real_inner_eq_sum_mul, intrinsicGradVec_apply]
    exact intbl_fin2_sum2 L fun i j ↦ (hσ_diff i j).continuous.mul
      ((continuous_euclidean_apply hz_diff.continuous_deriv_one i).mul
        (continuous_euclidean_apply ht_c1.continuous j))
  have hi3 : IntervalIntegrable g3 MeasureTheory.volume 0 L := by
    simp only [g3, Matrix.frobenius_real_inner_eq_sum_mul, vecOuter_apply, PiLp.smul_apply,
      smul_eq_mul]
    exact intbl_fin2_sum2 L fun i j ↦ (hσ_diff i j).continuous.mul
      ((continuous_euclidean_apply hz_diff.continuous i).mul
        (hγ.contDiff_curveCurvature.continuous.mul
          (continuous_euclidean_apply hγ.contDiff_curveNormal.continuous j)))
  have hint : ∫ η in (0 : ℝ)..L, ((g1 η + g2 η) - g3 η) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun η _ ↦ hF_deriv η)
      ((hi1.add hi2).sub hi3), hF_per, sub_self]
  rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
    at hint
  change curveL2InnerVec L (intrinsicDivTensor γ σ) z +
      curveL2InnerTensor L σ (intrinsicGradVec γ z) -
      curveL2InnerTensor L σ
        (fun η ↦ vecOuter (z η) (curveCurvature γ η • curveNormal γ η)) = 0 at hint
  linarith

private lemma curveL2InnerVec_intrinsicDivTensor_of_normal_zero (hγ : IsClosedArcLengthCurve γ L)
    {σ : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hσ_per : Function.Periodic σ L)
    (hσ_diff : ∀ i j, ContDiff ℝ 1 (fun η ↦ σ η i j))
    (hσ_norm : ∀ η, (σ η).toEuclideanLin (curveNormal γ η) = 0)
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} (hz_per : Function.Periodic z L)
    (hz_diff : ContDiff ℝ 1 z) :
    curveL2InnerVec L (intrinsicDivTensor γ σ) z =
      -curveL2InnerTensor L σ (intrinsicGradVec γ z) := by
  rw [curveL2InnerVec_intrinsicDivTensor_eq hγ hσ_per hσ_diff hz_per hz_diff]
  have hvanish : curveL2InnerTensor L σ
      (fun η ↦ vecOuter (z η) (curveCurvature γ η • curveNormal γ η)) = 0 := by
    rw [curveL2InnerTensor_def, show (fun η ↦ ⟪σ η,
      vecOuter (z η) (curveCurvature γ η • curveNormal γ η)⟫_ℝ) = fun _ ↦ (0 : ℝ) from
        funext fun η ↦ by rw [frobenius_inner_vecOuter_eq_inner_toEuclideanLin, map_smul,
          hσ_norm η, smul_zero, inner_zero_right]]; simp
  linarith

/-- If `σ = (σ · \hat{t}_γ) ⊗ \hat{t}_γ`, then `(\mathrm{div}_γ σ, z)_γ = -(σ, ∇_γ z)_γ`. -/
theorem curveL2InnerVec_intrinsicDivTensor_of_tangential (hγ : IsClosedArcLengthCurve γ L)
    {σ : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hσ_per : Function.Periodic σ L)
    (hσ_diff : ∀ i j, ContDiff ℝ 1 (fun η ↦ σ η i j))
    (hσ_tan : ∀ η, σ η = vecOuter ((σ η).toEuclideanLin (curveTangent γ η)) (curveTangent γ η))
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} (hz_per : Function.Periodic z L)
    (hz_diff : ContDiff ℝ 1 z) :
    curveL2InnerVec L (intrinsicDivTensor γ σ) z =
      -curveL2InnerTensor L σ (intrinsicGradVec γ z) :=
  curveL2InnerVec_intrinsicDivTensor_of_normal_zero hγ hσ_per hσ_diff
    (fun η ↦ by rw [hσ_tan η, toEuclideanLin_vecOuter, inner_curveTangent_curveNormal, zero_smul])
    hz_per hz_diff

/-- Vector intrinsic Laplace-Beltrami integration by parts `(Δ_γ u, z)_γ = -(∇_γ u, ∇_γ z)_γ`. -/
theorem curveL2InnerVec_intrinsicLaplacianVec (hγ : IsClosedArcLengthCurve γ L)
    {u z : ℝ → EuclideanSpace ℝ (Fin 2)} (hu_per : Function.Periodic u L)
    (hu_diff : ContDiff ℝ 2 u) (hz_per : Function.Periodic z L) (hz_diff : ContDiff ℝ 1 z) :
    curveL2InnerVec L (intrinsicLaplacianVec γ u) z =
      -curveL2InnerTensor L (intrinsicGradVec γ u) (intrinsicGradVec γ z) := by
  have hdu_c1 : ContDiff ℝ 1 (deriv u) :=
    (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) u from hu_diff).deriv'
  have ht_c1 : ContDiff ℝ 1 (curveTangent γ) := hγ.contDiff_curveTangent.of_le (by norm_num)
  exact curveL2InnerVec_intrinsicDivTensor_of_normal_zero (σ := intrinsicGradVec γ u) hγ
    (fun η ↦ by rw [intrinsicGradVec_def, intrinsicGradVec_def, periodic_deriv hu_per η,
      hγ.periodic_curveTangent η])
    (fun i j ↦ (contDiff_euclidean.mp hdu_c1 i).mul (contDiff_euclidean.mp ht_c1 j))
    (fun η ↦ by rw [intrinsicGradVec_def, toEuclideanLin_vecOuter,
      inner_curveTangent_curveNormal, zero_smul]) hz_per hz_diff
end CurvilinearCalculus

/-! ### Membrane Strain, Tension, Bending Energy, and the Circular Family -/

/-- Relative membrane arc-length extension `ε(η) = (dη / dη₀) - 1`. -/
def membraneStrain (stretch : ℝ → ℝ) (η : ℝ) : ℝ := stretch η - 1
theorem membraneStrain_def (stretch : ℝ → ℝ) (η : ℝ) :
    membraneStrain stretch η = stretch η - 1 := by rfl
@[simp, grind =] theorem membraneStrain_apply (stretch : ℝ → ℝ) (η : ℝ) :
    membraneStrain stretch η = stretch η - 1 := by rfl
/-- Linear elastic membrane tension `T(η) = lamStr * ε(η)` with Young modulus `lamStr`. -/
def membraneTension (lamStr : ℝ) (ε : ℝ → ℝ) (η : ℝ) : ℝ := lamStr * ε η
theorem membraneTension_def (lamStr : ℝ) (ε : ℝ → ℝ) (η : ℝ) :
    membraneTension lamStr ε η = lamStr * ε η := by rfl
@[simp, grind =] theorem membraneTension_apply (lamStr : ℝ) (ε : ℝ → ℝ) (η : ℝ) :
    membraneTension lamStr ε η = lamStr * ε η := by rfl

section MembraneDefs
variable (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (lamBnd : ℝ) (T : ℝ → ℝ) (η : ℝ)
/-- Tangential membrane Cauchy stress tensor `T(η) \hat{t}_γ(η) ⊗ \hat{t}_γ(η)`. -/
noncomputable def strainStressTensor : Matrix (Fin 2) (Fin 2) ℝ :=
  T η • vecOuter (curveTangent γ η) (curveTangent γ η)
theorem strainStressTensor_def :
    strainStressTensor γ T η = T η • vecOuter (curveTangent γ η) (curveTangent γ η) := by rfl
@[simp, grind =] theorem strainStressTensor_apply (i j : Fin 2) :
    strainStressTensor γ T η i j = T η * (deriv γ η i * deriv γ η j) := by rfl
/-- Elastic strain force density `f_str = \mathrm{div}_γ (T \hat{t}_γ ⊗ \hat{t}_γ)`. -/
noncomputable def strainForceDensity : EuclideanSpace ℝ (Fin 2) :=
  intrinsicDivTensor γ (strainStressTensor γ T) η
theorem strainForceDensity_def :
    strainForceDensity γ T η = intrinsicDivTensor γ (strainStressTensor γ T) η := by rfl
/-- Willmore-Helfrich planar bending energy `E(γ) = (lamBnd / 2) ∫_0^L k(η)^2 dη`. -/
noncomputable def bendingEnergy (L : ℝ) (k : ℝ → ℝ) : ℝ :=
  (lamBnd / 2) * ∫ s in (0 : ℝ)..L, k s ^ 2
theorem bendingEnergy_def (L : ℝ) (k : ℝ → ℝ) :
    bendingEnergy lamBnd L k = (lamBnd / 2) * ∫ s in (0 : ℝ)..L, k s ^ 2 := by rfl
/-- Explicit membrane bending force density `f_bnd(η) = lamBnd ((1/2) k^3 + Δ_γ k) \hat{n}_γ`. -/
noncomputable def bendingForceDensity : EuclideanSpace ℝ (Fin 2) :=
  (lamBnd * ((1 / 2 : ℝ) * curveCurvature γ η ^ 3 +
    intrinsicLaplacianScalar γ (curveCurvature γ) η)) • curveNormal γ η
theorem bendingForceDensity_def : bendingForceDensity γ lamBnd η =
    (lamBnd * ((1 / 2 : ℝ) * curveCurvature γ η ^ 3 +
      intrinsicLaplacianScalar γ (curveCurvature γ) η)) • curveNormal γ η := by rfl
/-- Total membrane force density `f_γ = f_bnd + f_str` acting on `γ`. -/
noncomputable def membraneForceDensity : EuclideanSpace ℝ (Fin 2) :=
  bendingForceDensity γ lamBnd η + strainForceDensity γ T η
theorem membraneForceDensity_def :
    membraneForceDensity γ lamBnd T η =
      bendingForceDensity γ lamBnd η + strainForceDensity γ T η := by rfl
@[simp, grind =] theorem membraneForceDensity_apply (i : Fin 2) :
    membraneForceDensity γ lamBnd T η i =
      bendingForceDensity γ lamBnd η i + strainForceDensity γ T η i := by rfl
end MembraneDefs

/-- Frenet decomposition `f_str(η) = (dT/dη) \hat{t}_γ(η) - T(η) k(η) \hat{n}_γ(η)`. -/
theorem strainForceDensity_eq {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ → ℝ} {η : ℝ}
    (ht : DifferentiableAt ℝ (curveTangent γ) η) (hunit : ∀ s, ‖curveTangent γ s‖ = 1)
    (hT : DifferentiableAt ℝ T η) :
    strainForceDensity γ T η =
      deriv T η • curveTangent γ η - (T η * curveCurvature γ η) • curveNormal γ η := by
  have heq : strainStressTensor γ T =
      fun s ↦ vecOuter (T s • curveTangent γ s) (curveTangent γ s) := by
    ext s i j; simp [strainStressTensor_apply, mul_assoc]
  have hd : HasDerivAt (fun s ↦ T s • curveTangent γ s)
      (T η • deriv (curveTangent γ) η + deriv T η • curveTangent γ η) η :=
    hT.hasDerivAt.smul ht.hasDerivAt
  rw [strainForceDensity_def, heq, intrinsicDivTensor_vecOuter_curveTangent ht hunit
    hd.differentiableAt, hd.deriv, deriv_curveTangent_eq_neg_curveCurvature_smul ht hunit]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Variational weak form `(f_str, z)_γ = -(T \hat{t}_γ ⊗ \hat{t}_γ, ∇_γ z)_γ`. -/
theorem curveL2InnerVec_strainForceDensity {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : IsClosedArcLengthCurve γ L) {T : ℝ → ℝ} (hT_per : Function.Periodic T L)
    (hT_diff : ContDiff ℝ 1 T) {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz_per : Function.Periodic z L) (hz_diff : ContDiff ℝ 1 z) :
    curveL2InnerVec L (strainForceDensity γ T) z =
      -curveL2InnerTensor L (strainStressTensor γ T) (intrinsicGradVec γ z) := by
  have ht_c1 : ContDiff ℝ 1 (curveTangent γ) := hγ.contDiff_curveTangent.of_le (by norm_num)
  exact curveL2InnerVec_intrinsicDivTensor_of_normal_zero (σ := strainStressTensor γ T) hγ
    (fun η ↦ by rw [strainStressTensor_def, strainStressTensor_def, hT_per η,
      hγ.periodic_curveTangent η])
    (fun i j ↦ hT_diff.mul ((contDiff_euclidean.mp ht_c1 i).mul (contDiff_euclidean.mp ht_c1 j)))
    (fun η ↦ by rw [strainStressTensor_def, map_smul, LinearMap.smul_apply, toEuclideanLin_vecOuter,
      inner_curveTangent_curveNormal, zero_smul, smul_zero]) hz_per hz_diff

/-- Positively oriented arc-length parametrization `(R cos(η/R), R sin(η/R))` of a circle. -/
noncomputable def circleCurve (R η : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeVec (R * Real.cos (η / R)) (R * Real.sin (η / R))
theorem circleCurve_def (R η : ℝ) :
    circleCurve R η = planeVec (R * Real.cos (η / R)) (R * Real.sin (η / R)) := by rfl
@[simp, grind =] theorem circleCurve_apply_zero (R η : ℝ) :
    circleCurve R η 0 = R * Real.cos (η / R) := by rfl
@[simp, grind =] theorem circleCurve_apply_one (R η : ℝ) :
    circleCurve R η 1 = R * Real.sin (η / R) := by rfl

section CircleGeometry
variable {R : ℝ}

private lemma hasDerivAt_circleCurve (hR : R ≠ 0) (η : ℝ) :
    HasDerivAt (circleCurve R) (planeVec (-Real.sin (η / R)) (Real.cos (η / R))) η := by
  have harg : HasDerivAt (fun s ↦ s / R) (1 / R) η := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id η).mul_const R⁻¹
  exact hasDerivAt_planeVec (by convert harg.cos.const_mul R using 1; field_simp [hR])
    (by convert harg.sin.const_mul R using 1; field_simp [hR])

/-- Unit tangent `(-sin(η/R), cos(η/R))` of `circleCurve R` for `R ≠ 0`. -/
theorem curveTangent_circleCurve (hR : R ≠ 0) (η : ℝ) :
    curveTangent (circleCurve R) η = planeVec (-Real.sin (η / R)) (Real.cos (η / R)) :=
  (hasDerivAt_circleCurve hR η).deriv

/-- Unit-speed arc-length property `‖deriv (circleCurve R) η‖ = 1` for `R ≠ 0`. -/
theorem norm_deriv_circleCurve (hR : R ≠ 0) (η : ℝ) : ‖deriv (circleCurve R) η‖ = 1 := by
  rw [← curveTangent_apply, curveTangent_circleCurve hR]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [norm_sq_planeVec, neg_sq, Real.sin_sq_add_cos_sq, one_pow])

/-- For `0 < R`, `circleCurve R` is an `IsClosedArcLengthCurve` of perimeter `2 * π * R`. -/
theorem isClosedArcLengthCurve_circleCurve (hR : 0 < R) :
    IsClosedArcLengthCurve (circleCurve R) (2 * Real.pi * R) where
  length_pos := by positivity
  periodic η := by
    have hdiv : (η + 2 * Real.pi * R) / R = η / R + 2 * Real.pi := by field_simp [hR.ne']
    simp only [circleCurve_def, hdiv, Real.cos_add_two_pi, Real.sin_add_two_pi]
  contDiff := by
    rw [contDiff_euclidean]; intro i; fin_cases i
    · simpa [circleCurve, div_eq_mul_inv] using
        contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.mul contDiff_const))
    · simpa [circleCurve, div_eq_mul_inv] using
        contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.mul contDiff_const))
  norm_deriv := norm_deriv_circleCurve hR.ne'

/-- Outward unit normal `(cos(η/R), sin(η/R))` of `circleCurve R` for `R ≠ 0`. -/
theorem curveNormal_circleCurve (hR : R ≠ 0) (η : ℝ) :
    curveNormal (circleCurve R) η = planeVec (Real.cos (η / R)) (Real.sin (η / R)) := by
  rw [curveNormal_def, curveTangent_circleCurve hR, outwardNormalRot_planeVec, neg_neg]

private lemma hasDerivAt_curveTangent_circleCurve (hR : R ≠ 0) (η : ℝ) :
    HasDerivAt (curveTangent (circleCurve R))
      (planeVec (-(Real.cos (η / R) / R)) (-(Real.sin (η / R) / R))) η := by
  rw [funext (curveTangent_circleCurve hR)]
  have harg : HasDerivAt (fun s ↦ s / R) (1 / R) η := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id η).mul_const R⁻¹
  exact hasDerivAt_planeVec (by convert harg.sin.neg using 1; ring)
    (by convert harg.cos using 1; ring)

/-- Constant scalar curvature `k(η) = 1 / R` of `circleCurve R` for `R ≠ 0`. -/
theorem curveCurvature_circleCurve (hR : R ≠ 0) (η : ℝ) :
    curveCurvature (circleCurve R) η = 1 / R := by
  rw [curveCurvature_def, (hasDerivAt_curveTangent_circleCurve hR η).deriv,
    curveNormal_circleCurve hR, inner_planeVec]
  calc -(-(Real.cos (η / R) / R) * Real.cos (η / R) +
          -(Real.sin (η / R) / R) * Real.sin (η / R))
      = (Real.cos (η / R) ^ 2 + Real.sin (η / R) ^ 2) / R := by ring
    _ = 1 / R := by rw [Real.cos_sq_add_sin_sq]

/-- Counterexample witnessing the sign discrepancy in the printed curvilinear divergence
integration-by-parts formula on `circleCurve R` (`0 < R`): for `σ = 1` and `z = curveNormal γ`,
`(\mathrm{div}_γ σ, z)_γ = 0`, whereas `-(σ, ∇_γ z)_γ - (σ, z ⊗ k \hat{n}_γ)_γ = -4 * π ≠ 0`. -/
theorem div_ipp_printed_sign_counterexample (hR : 0 < R) :
    let γ := circleCurve R; let L := 2 * Real.pi * R
    let σ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1; let z := curveNormal γ
    let printedRhs := -curveL2InnerTensor L σ (intrinsicGradVec γ z) -
      curveL2InnerTensor L σ (fun η ↦ vecOuter (z η) (curveCurvature γ η • curveNormal γ η))
    IsClosedArcLengthCurve γ L ∧ Function.Periodic σ L ∧
      (∀ i j, ContDiff ℝ 1 (fun η ↦ σ η i j)) ∧ Function.Periodic z L ∧ ContDiff ℝ 1 z ∧
      curveL2InnerVec L (intrinsicDivTensor γ σ) z = 0 ∧ printedRhs = -4 * Real.pi ∧
      curveL2InnerVec L (intrinsicDivTensor γ σ) z ≠ printedRhs := by
  dsimp only; have hγ := isClosedArcLengthCurve_circleCurve hR
  have hlhs : curveL2InnerVec (2 * Real.pi * R)
      (intrinsicDivTensor (circleCurve R) (fun _ ↦ 1)) (curveNormal (circleCurve R)) = 0 := by
    rw [curveL2InnerVec_def, show (fun η ↦ ⟪intrinsicDivTensor (circleCurve R) (fun _ ↦ 1) η,
      curveNormal (circleCurve R) η⟫_ℝ) = fun _ ↦ (0 : ℝ) from funext fun η ↦ by
        rw [show intrinsicDivTensor (circleCurve R) (fun _ ↦ 1) η = 0 by ext i; simp [deriv_const],
          inner_zero_left]]; simp
  have hint_c {B : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hB : ∀ η, (B η).trace = 1 / R) :
      curveL2InnerTensor (2 * Real.pi * R) (fun _ ↦ 1) B = 2 * Real.pi := by
    rw [curveL2InnerTensor_def, show (fun η ↦ ⟪(1 : Matrix (Fin 2) (Fin 2) ℝ), B η⟫_ℝ) =
      fun _ ↦ 1 / R from funext fun η ↦ by rw [frobenius_inner_one_left, hB η],
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [hR.ne']
  have hi1 := hint_c (B := intrinsicGradVec (circleCurve R) (curveNormal (circleCurve R)))
    fun η ↦ by
      rw [intrinsicGradVec_def, trace_vecOuter, deriv_curveNormal_eq_curveCurvature_smul
        (hγ.contDiff_curveTangent.differentiable (by norm_num) η) hγ.norm_deriv,
        real_inner_smul_left, real_inner_self_eq_norm_sq, curveTangent_apply, hγ.norm_deriv η,
        curveCurvature_circleCurve hR.ne']; ring
  have hi2 := hint_c (B := fun η ↦ vecOuter (curveNormal (circleCurve R) η)
    (curveCurvature (circleCurve R) η • curveNormal (circleCurve R) η)) fun η ↦ by
      rw [trace_vecOuter, inner_smul_right, real_inner_self_eq_norm_sq, norm_curveNormal,
        hγ.norm_deriv η, curveCurvature_circleCurve hR.ne']; ring
  refine ⟨hγ, fun _ ↦ rfl, fun _ _ ↦ contDiff_const, hγ.periodic_curveNormal,
    hγ.contDiff_curveNormal.of_le (by norm_num), hlhs, by linarith, ?_⟩
  rw [hlhs, hi1, hi2]; linarith [Real.pi_pos]

/-- Willmore bending energy `E(circleCurve R) = π * lamBnd / R` of a circle of radius `R > 0`. -/
theorem bendingEnergy_circleCurve (hR : 0 < R) (lamBnd : ℝ) :
    bendingEnergy lamBnd (2 * Real.pi * R) (curveCurvature (circleCurve R)) =
      Real.pi * lamBnd / R := by
  rw [bendingEnergy_def, show (fun η ↦ curveCurvature (circleCurve R) η ^ 2) = fun _ ↦ (1 / R) ^ 2
    from funext fun η ↦ by rw [curveCurvature_circleCurve hR.ne'],
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [hR.ne']

/-- Explicit bending force density `f_bnd = (lamBnd / (2 R^3)) \hat{n}_γ` on `circleCurve R`. -/
theorem bendingForceDensity_circleCurve (hR : R ≠ 0) (lamBnd η : ℝ) :
    bendingForceDensity (circleCurve R) lamBnd η =
      (lamBnd / (2 * R ^ 3)) • curveNormal (circleCurve R) η := by
  have hlap0 : intrinsicLaplacianScalar (circleCurve R) (curveCurvature (circleCurve R)) η = 0 := by
    rw [funext (curveCurvature_circleCurve hR), intrinsicLaplacianScalar_def,
      intrinsicDivVec_eq_inner, show intrinsicGradScalar (circleCurve R) (fun _ ↦ 1 / R) =
        fun _ ↦ 0 from by ext s i; simp [intrinsicGradScalar_def, deriv_const],
      deriv_const, inner_zero_left]
  rw [bendingForceDensity_def, hlap0, curveCurvature_circleCurve hR, add_zero]; congr 1; ring

/-- Constant-tension elastic force `f_str = -(c / R) \hat{n}_γ` on `circleCurve R`. -/
theorem strainForceDensity_circleCurve_const (hR : R ≠ 0) (c η : ℝ) :
    strainForceDensity (circleCurve R) (fun _ ↦ c) η =
      -(c / R) • curveNormal (circleCurve R) η := by
  rw [strainForceDensity_eq (hasDerivAt_curveTangent_circleCurve hR η).differentiableAt
    (norm_deriv_circleCurve hR) (differentiableAt_const c), deriv_const, zero_smul, zero_sub,
    curveCurvature_circleCurve hR, neg_smul]; congr 2; ring

/-- First variation `(d/dε)|_{ε=0} E(circleCurve (R + ε)) = -π * lamBnd / R^2` (`0 < R`). -/
theorem hasDerivAt_bendingEnergy_circleCurve_radial (hR : 0 < R) (lamBnd : ℝ) :
    HasDerivAt (fun ε ↦ bendingEnergy lamBnd (2 * Real.pi * (R + ε))
      (curveCurvature (circleCurve (R + ε)))) (-Real.pi * lamBnd / R ^ 2) 0 := by
  have hcont : ContinuousAt (fun ε : ℝ ↦ R + ε) 0 :=
    (continuous_const.add continuous_id').continuousAt
  have hev : (fun ε ↦ bendingEnergy lamBnd (2 * Real.pi * (R + ε))
      (curveCurvature (circleCurve (R + ε)))) =ᶠ[nhds (0 : ℝ)]
      fun ε ↦ (Real.pi * lamBnd) * (R + ε)⁻¹ := by
    filter_upwards [hcont.eventually (lt_mem_nhds (show (0 : ℝ) < R + 0 by linarith))] with ε hpos
    rw [bendingEnergy_circleCurve hpos lamBnd, div_eq_mul_inv]
  have hadd : HasDerivAt (fun ε ↦ R + ε) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add R
  exact (show HasDerivAt (fun ε ↦ (Real.pi * lamBnd) * (R + ε)⁻¹) (-Real.pi * lamBnd / R ^ 2) 0 by
    convert (hadd.inv (by linarith)).const_mul (Real.pi * lamBnd) using 1; ring
  ).congr_of_eventuallyEq hev

private lemma curveL2InnerVec_bendingForceDensity_circleCurve (hR : 0 < R) (lamBnd : ℝ) :
    curveL2InnerVec (2 * Real.pi * R) (bendingForceDensity (circleCurve R) lamBnd)
      (curveNormal (circleCurve R)) = Real.pi * lamBnd / R ^ 2 := by
  rw [curveL2InnerVec_def, show (fun η ↦ ⟪bendingForceDensity (circleCurve R) lamBnd η,
    curveNormal (circleCurve R) η⟫_ℝ) = fun _ ↦ lamBnd / (2 * R ^ 3) from funext fun η ↦ by
      rw [bendingForceDensity_circleCurve hR.ne', real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_curveNormal, norm_deriv_circleCurve hR.ne' η]; ring,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [hR.ne']

/-- Mechanical restoring-force virtual-work identity on `circleCurve R` (`0 < R`):
`∫_γ f_bnd · \hat{n}_γ dη = -(d/dε)|_{ε=0} E(circleCurve (R + ε))`. -/
theorem curveL2InnerVec_bendingForceDensity_circleCurve_eq_neg_deriv (hR : 0 < R) (lamBnd : ℝ) :
    curveL2InnerVec (2 * Real.pi * R) (bendingForceDensity (circleCurve R) lamBnd)
      (curveNormal (circleCurve R)) =
      -deriv (fun ε ↦ bendingEnergy lamBnd (2 * Real.pi * (R + ε))
        (curveCurvature (circleCurve (R + ε)))) 0 := by
  rw [curveL2InnerVec_bendingForceDensity_circleCurve hR lamBnd,
    (hasDerivAt_bendingEnergy_circleCurve_radial hR lamBnd).deriv]; ring

/-- Counterexample witnessing the missing minus sign in the virtual-work formula: for `0 < R` and
`lamBnd ≠ 0`, `∫_γ f_bnd · \hat{n}_γ dη ≠ +(d/dε)|_{ε=0} E(circleCurve (R + ε))`. -/
theorem bending_virtual_work_sign_circle_counterexample {lamBnd : ℝ} (hR : 0 < R)
    (hlam : lamBnd ≠ 0) :
    curveL2InnerVec (2 * Real.pi * R) (bendingForceDensity (circleCurve R) lamBnd)
      (curveNormal (circleCurve R)) ≠
      deriv (fun ε ↦ bendingEnergy lamBnd (2 * Real.pi * (R + ε))
        (curveCurvature (circleCurve (R + ε)))) 0 := by
  rw [curveL2InnerVec_bendingForceDensity_circleCurve hR lamBnd,
    (hasDerivAt_bendingEnergy_circleCurve_radial hR lamBnd).deriv]
  intro heq
  rcases div_eq_zero_iff.mp (show (2 * (Real.pi * lamBnd)) / R ^ 2 = 0 by linear_combination heq)
    with h2 | hpow
  · exact mul_ne_zero Real.pi_ne_zero hlam (by linarith)
  · exact pow_ne_zero 2 hR.ne' hpow
end CircleGeometry

end Papers.arxiv_2610_18172
