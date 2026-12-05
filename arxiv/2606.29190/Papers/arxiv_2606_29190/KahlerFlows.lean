module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wang, "Geometry of BPS Attractor,
   Hessian, and Spectral Flows", arXiv:2606.29190 (v3), https://arxiv.org/abs/2606.29190.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29190.Defs
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.Kahler

import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

namespace Papers.arxiv_2606_29190

/-!
# Kähler Flows, Orthogonality, Hamiltonian Structure, and Tropical Limit (`arXiv:2606.29190v3`)

This module proves the differential-geometric and coordinate results on BPS attractor, gradient
Hessian, and characteristic Hessian flows from Qiang Wang, *Geometry of BPS Attractor, Hessian, and
Spectral Flows* (`arXiv:2606.29190v3`, `main.tex`).

## Main declarations

* `rigidCentralCharge_mdifferentiableAt`: holomorphicity of local rigid special Kähler central
  charges formed from holomorphic periods.
* `marginalStabilityWall_add_and_norm`: phase-aligned wall closure and strict constituent mass
  splitting `‖Z₁(u)‖ < ‖Z₁(u) + Z₂(u)‖` at binary split attractor vertices.
* `hfVectorField_eq_complex_safVectorField`, `prop_1_1_orthogonality`,
  `prop_1_1_orthogonality_of_isKahler`, `prop_1_1_span_invariant`, `prop_1_1_span_finrank_two`,
  `prop_1_1_span_finrank_zero_at_critical`, `prop_1_1_hfVectorField_not_tangent_to_wall`,
  `safVectorField_mem_wall_ker`, `kahlerSymplecticForm_saf_hf_eq_norm_sq`: complex-rotation
  identity `V_HF = I V_SAF`, Riemannian orthogonality (including for
  `TauCeti.SmoothTwoForm.IsKahler` via `IsHermitianMetric`), `I`-invariance and dimension `2` of
  `span_ℝ {V_SAF, V_HF}` in `T_u M` away from critical points (with dimension-`0` critical-point
  and non-tangency counterexamples), tangency of `V_SAF` to `{f = 0}`, and symplectic pairing
  `ω(V_SAF, V_HF) = ‖V_HF‖^2`.
* `hfVectorField_lieDeriv_nonpos`, `hfVectorField_lieDeriv_eq_zero_iff`,
  `characteristicHFVectorField_lieDeriv_zero`, `characteristicHFVectorField_isHamiltonian`,
  `characteristicHFVectorField_add`: potential descent along `V_HF`, wall preservation and
  Hamiltonian identity `ω(V_charHF, ·) = -df` for `V_charHF = -J V_HF`, and charge additivity.
* `app_A_coordinate_orthogonality`, `specialKahlerPotential_wirtinger_hessian`,
  `tropical_characteristicHF_straight_line`, `stdPlaneKahlerForm`, `stdPlaneKahlerForm_eval₂`,
  `stdPlaneKahlerForm_isKahler`, `nonvacuity_kahler_wall`, `nonvacuity_kahler_symplectic_wall`:
  general Wirtinger coordinate orthogonality on `EuclideanSpace ℂ (Fin n)`, special Kähler mixed
  Wirtinger Hessian `∂_{\bar{j}} ∂_i K = Im(τ_{ij})`, straight-line tropical characteristic flows,
  explicit `IsKahler` form on `ℂ`, and concrete non-vacuity witnesses on `ℂ`.

## Source correspondence

* Proposition 1.1 (`\label{prop:orth}`, `main.tex:50–60`), Section 4 (`main.tex:137–161`), &
  Remark 4.1 (`main.tex:163–165`): `hfVectorField_eq_complex_safVectorField`,
  `prop_1_1_orthogonality`, `prop_1_1_orthogonality_of_isKahler`, `prop_1_1_span_invariant`,
  `prop_1_1_span_finrank_two`, `prop_1_1_span_finrank_zero_at_critical`,
  `prop_1_1_hfVectorField_not_tangent_to_wall`, `safVectorField_mem_wall_ker`,
  `kahlerSymplecticForm_saf_hf_eq_norm_sq`.
* Definition 2.1 (`main.tex:83–90`) & Section 3.1 (`\label{eq:SAF}`, `main.tex:96–101`,
  `main.tex:255–257`): `rigidCentralCharge_mdifferentiableAt`, `marginalStabilityWall_add_and_norm`,
  `specialKahlerPotential_wirtinger_hessian`.
* Sections 3.2–3.3 (`\label{eq:HF}`, `main.tex:103–128`), Section 5 Step 2
  (`main.tex:181–190`), Section 7.3 (`main.tex:365, 370`), & Section 8.2 (`main.tex:452`):
  `hfVectorField_lieDeriv_nonpos`, `hfVectorField_lieDeriv_eq_zero_iff`,
  `characteristicHFVectorField_lieDeriv_zero`, `characteristicHFVectorField_isHamiltonian`,
  `characteristicHFVectorField_add`.
* Section 8.1 (`main.tex:434–443`) & Appendix A (`\label{app:orth}`, `main.tex:536–552`):
  `tropical_characteristicHF_straight_line`, `app_A_coordinate_orthogonality`,
  `isHermitianMetric_complexPlane`, `stdPlaneKahlerForm`, `stdPlaneKahlerForm_eval₂`,
  `stdPlaneKahlerForm_isKahler`, `nonvacuity_kahler_wall`, `nonvacuity_kahler_symplectic_wall`.

## Formalization notes

In `prop:orth` (`main.tex:59`), the `I`-invariant real 2-plane `span_ℝ {V_SAF, V_HF}` is a complex
line in the ambient tangent space `T_u M` (matching `main.tex:161`), whereas `V_HF` is normal to
the codimension-one wall `{f = 0}` whenever `V_HF ≠ 0` (`main.tex:111–113`, illustrated on `ℂ` by
`prop_1_1_hfVectorField_not_tangent_to_wall`), and collapses to dimension `0` at critical wall
points (`prop_1_1_span_finrank_zero_at_critical`).
-/

@[expose] public section

open Bundle
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold
open TauCeti

section PrivateHelpers

private lemma norm_exp_neg_I_mul (ϑ : ℝ) :
    ‖Complex.exp (-Complex.I * (ϑ : ℂ))‖ = 1 := by
  have h : -Complex.I * (ϑ : ℂ) = (((-ϑ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma hasFDerivAt_norm_ofReal_pos {r : ℝ} (hr : 0 < r) :
    HasFDerivAt (fun z : ℂ ↦ ‖z‖) Complex.reCLM (r : ℂ) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have h := TauCeti.hasFDerivAt_norm_of_ne (E := ℂ) hr0
  convert h using 1
  ext w
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, Complex.inner,
    Complex.norm_real, Real.norm_of_nonneg hr.le, smul_eq_mul, Complex.reCLM_apply,
    Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  field_simp [hr.ne']

private lemma complex_inner_I_self (z : ℂ) : ⟪z, Complex.I * z⟫ = 0 := by
  simp [mul_comm]

private lemma euclidean_inner_I_self {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    ⟪x, Complex.I • x⟫ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simpa [smul_eq_mul] using complex_inner_I_self (x i)

private lemma euclideanSpace_single_eq_smul {n : ℕ} (i : Fin n) (c : ℂ) :
    EuclideanSpace.single i c = c • EuclideanSpace.single i (1 : ℂ) := by
  ext j
  simp [EuclideanSpace.single]

private lemma isHermitianMetric_inner_apply_left
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} (hHerm : IsHermitianMetric J)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) : ⟪J x u, v⟫ = -⟪u, J x v⟫ := by
  have h := hHerm x u (J x v)
  rw [J.apply_apply, inner_neg_right] at h
  linarith

private lemma isHermitianMetric_inner_apply_self
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} (hHerm : IsHermitianMetric J)
    (x : M) (u : TangentSpace 𝓘(ℝ, E) x) : ⟪J x u, u⟫ = 0 := by
  have h : ⟪J x u, u⟫ = -⟪J x u, u⟫ := by
    calc ⟪J x u, u⟫ = -⟪u, J x u⟫ := isHermitianMetric_inner_apply_left hHerm x u u
      _ = -⟪J x u, u⟫ := by rw [real_inner_comm]
  linarith

private lemma isHermitianMetric_norm_apply
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} (hHerm : IsHermitianMetric J)
    (x : M) (u : TangentSpace 𝓘(ℝ, E) x) : ‖J x u‖ = ‖u‖ := by
  have hsq : ‖J x u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact hHerm x u u
  nlinarith [norm_nonneg (J x u), norm_nonneg u]

private lemma isHermitianMetric_of_isKahler
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (hKahler : ω₀.IsKahler J)
    (hω₀ : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x), ω₀.eval₂ x u v = ⟪J x u, v⟫) :
    IsHermitianMetric J := by
  intro x u v
  have hinv : ω₀.eval₂ x (J x u) (J x (J x v)) = ω₀.eval₂ x u (J x v) :=
    hKahler.compatible.invariant.apply x u (J x v)
  rw [hω₀, hω₀, J.apply_apply, J.apply_apply, inner_neg_left, inner_neg_right, neg_neg] at hinv
  exact hinv.symm

private lemma fromTangentSpace_ofComplexManifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) (v : TangentSpace 𝓘(ℝ, E) x) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        (SmoothAlmostComplexStructure.ofComplexManifold E E x v) =
      Complex.I • NormedSpace.fromTangentSpace (𝕜 := ℝ) x v := by
  rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply]
  exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := E) x v

private lemma specialKahlerPotential_wirtingerDel {r : ℕ}
    (F : Fin r → EuclideanSpace ℂ (Fin r) → ℂ) (w : EuclideanSpace ℂ (Fin r))
    (hF : ∀ k : Fin r, DifferentiableAt ℂ (F k) w) (i : Fin r) :
    (1 / 2 : ℂ) *
      (fderiv ℝ (fun z ↦ (specialKahlerPotential (fun k u ↦ u k) F z : ℂ)) w
          (EuclideanSpace.single i (1 : ℂ)) -
        Complex.I *
          fderiv ℝ (fun z ↦ (specialKahlerPotential (fun k u ↦ u k) F z : ℂ)) w
            (EuclideanSpace.single i Complex.I)) =
      (1 / (2 * Complex.I)) *
        ((∑ k : Fin r, star (w k) * fderiv ℂ (F k) w (EuclideanSpace.single i (1 : ℂ))) -
          star (F i w)) := by
  let E := EuclideanSpace ℂ (Fin r)
  let e : Fin r → E := fun k ↦ EuclideanSpace.single k (1 : ℂ)
  let ie : Fin r → E := fun k ↦ EuclideanSpace.single k Complex.I
  let S : Fin r → E →L[ℝ] ℂ := fun k ↦
    Complex.conjCLE.toContinuousLinearMap.comp ((EuclideanSpace.proj k).restrictScalars ℝ)
  let L : Fin r → E →L[ℝ] ℂ := fun k ↦ (fderiv ℂ (F k) w).restrictScalars ℝ
  let D : Fin r → E →L[ℝ] ℂ := fun k ↦
    Complex.ofRealCLM.comp (Complex.imCLM.comp (star (w k) • L k + F k w • S k))
  have hS (k : Fin r) : HasFDerivAt (fun z : E ↦ star (z k)) (S k) w :=
    (S k).hasFDerivAt
  have hmul (k : Fin r) :
      HasFDerivAt (fun z : E ↦ star (z k) * F k z) (star (w k) • L k + F k w • S k) w :=
    (hS k).fun_mul ((hF k).hasFDerivAt.restrictScalars ℝ)
  have hterm (k : Fin r) :
      HasFDerivAt (fun z : E ↦ ((star (z k) * F k z).im : ℂ)) (D k) w :=
    (Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt.comp w (hmul k)
  have hsum : HasFDerivAt (fun z : E ↦ (specialKahlerPotential (fun k u ↦ u k) F z : ℂ))
      (∑ k : Fin r, D k) w := by
    have hfun : (fun z : E ↦ (specialKahlerPotential (fun k u ↦ u k) F z : ℂ)) =
        fun z : E ↦ ∑ k : Fin r, ((star (z k) * F k z).im : ℂ) := by
      ext z
      simp [specialKahlerPotential_apply]
    rw [hfun]
    exact HasFDerivAt.fun_sum fun k _ ↦ hterm k
  have hS_e (k : Fin r) : S k (e i) = if k = i then (1 : ℂ) else 0 := by
    simp only [S, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      e, EuclideanSpace.proj, EuclideanSpace.single]
    change Complex.conjCLE ((PiLp.proj 2 (fun _ : Fin r ↦ ℂ) k) (PiLp.single 2 i (1 : ℂ))) = _
    rw [PiLp.proj_apply, PiLp.single_apply]
    split_ifs <;> simp
  have hS_ie (k : Fin r) : S k (ie i) = if k = i then -Complex.I else 0 := by
    simp only [S, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ie, EuclideanSpace.proj, EuclideanSpace.single]
    change Complex.conjCLE ((PiLp.proj 2 (fun _ : Fin r ↦ ℂ) k) (PiLp.single 2 i Complex.I)) = _
    rw [PiLp.proj_apply, PiLp.single_apply]
    split_ifs <;> simp
  have hL_ie (k : Fin r) : L k (ie i) = Complex.I * L k (e i) := by
    have hie : ie i = Complex.I • e i := euclideanSpace_single_eq_smul i Complex.I
    simp only [L, ContinuousLinearMap.coe_restrictScalars', hie, map_smul, smul_eq_mul]
  have hinv : (1 / (2 * Complex.I)) = -(Complex.I / 2) := by
    rw [one_div, mul_inv, Complex.inv_I]
    ring
  have hcalc (k : Fin r) :
      (1 / 2 : ℂ) * (D k (e i) - Complex.I * D k (ie i)) =
        (1 / (2 * Complex.I)) *
          (star (w k) * fderiv ℂ (F k) w (e i) - if k = i then star (F k w) else 0) := by
    have hDe : D k (e i) =
        (((star (w k) * fderiv ℂ (F k) w (e i) +
            F k w * (if k = i then (1 : ℂ) else 0)).im : ℝ) : ℂ) := by
      simp [D, L, hS_e k, smul_eq_mul]
    have hDie : D k (ie i) =
        (((star (w k) * (Complex.I * fderiv ℂ (F k) w (e i)) +
            F k w * (if k = i then -Complex.I else 0)).im : ℝ) : ℂ) := by
      simp only [D, ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul,
        hL_ie k, hS_ie k, Complex.imCLM_apply, Complex.ofRealCLM_apply]
      rfl
    rw [hDe, hDie, hinv]
    by_cases hki : k = i
    · simp only [hki, ↓reduceIte, mul_one, mul_neg]
      refine Complex.ext ?_ ?_ <;> simp [Complex.mul_re, Complex.mul_im]
      ring
    · simp only [hki, ↓reduceIte, mul_zero, add_zero, sub_zero]
      refine Complex.ext ?_ ?_ <;> simp [Complex.mul_re, Complex.mul_im]
      ring
  rw [hsum.fderiv]
  simp only [sum_apply]
  change (1 / 2 : ℂ) * ((∑ k : Fin r, D k (e i)) - Complex.I * ∑ k : Fin r, D k (ie i)) = _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  calc ∑ k : Fin r, (1 / 2 : ℂ) * (D k (e i) - Complex.I * D k (ie i))
      = ∑ k : Fin r, (1 / (2 * Complex.I)) *
          (star (w k) * fderiv ℂ (F k) w (e i) - if k = i then star (F k w) else 0) :=
        Finset.sum_congr rfl fun k _ ↦ hcalc k
    _ = (1 / (2 * Complex.I)) *
          ((∑ k : Fin r, star (w k) * fderiv ℂ (F k) w (e i)) -
            ∑ k : Fin r, (if k = i then star (F k w) else 0)) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    _ = (1 / (2 * Complex.I)) *
          ((∑ k : Fin r, star (w k) * fderiv ℂ (F k) w (e i)) - star (F i w)) := by
        simp

end PrivateHelpers

/-- The canonical complex structure on `ℂ` preserves the standard Euclidean inner product. -/
theorem isHermitianMetric_complexPlane :
    IsHermitianMetric (canonicalComplexStructure ℂ ℂ) := by
  intro x u v
  rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace,
    TauCeti.Manifold.inner_tangentSpace_vectorSpace,
    fromTangentSpace_ofComplexManifold,
    fromTangentSpace_ofComplexManifold]
  simp [Complex.inner]

/-- The standard flat Kähler two-form `ω₀(u, v) = ⟪I u, v⟫` on `ℂ`. -/
noncomputable def stdPlaneKahlerForm : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ :=
  let B : LinearMap.BilinForm ℝ ℂ :=
    LinearMap.BilinForm.compLeft (innerₗ ℂ) (ContinuousLinearMap.mul ℝ ℂ Complex.I).toLinearMap
  let J₀ : AlmostComplexStructure ℂ :=
    ⟨(Complex.I • ContinuousLinearMap.id ℝ ℂ).toLinearMap, by
      ext v
      simp [← mul_assoc]⟩
  have hAlt : B.IsAlt := fun u ↦ by
    simp only [B, LinearMap.BilinForm.compLeft_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.mul_apply', innerₗ_apply_apply]
    rw [real_inner_comm]
    exact complex_inner_I_self u
  have hTames : ∀ v : ℂ, v ≠ 0 → 0 < B v (J₀ v) := fun v hv ↦ by
    simp only [B, J₀, LinearMap.BilinForm.compLeft_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.mul_apply', smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      innerₗ_apply_apply]
    simpa [real_inner_self_eq_norm_sq] using sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hNondeg : B.Nondegenerate :=
    hAlt.isRefl.nondegenerate_iff_separatingLeft.mpr fun v hv ↦ by
      by_contra hne
      exact (hTames v hne).ne' (hv (J₀ v))
  ({ toBilinForm := B
     isAlt := hAlt
     nondegenerate := hNondeg } : SymplecticForm ℂ).constSmooth

/-- Evaluating `stdPlaneKahlerForm` at any point `x : ℂ` agrees with `⟪I u, v⟫`. -/
theorem stdPlaneKahlerForm_eval₂ (x : ℂ) (u v : TangentSpace 𝓘(ℝ, ℂ) x) :
    stdPlaneKahlerForm.eval₂ x u v = ⟪canonicalComplexStructure ℂ ℂ x u, v⟫ := by
  rw [stdPlaneKahlerForm, SymplecticForm.fromTangentSpace_constSmooth_apply]
  change ⟪Complex.I * NormedSpace.fromTangentSpace (𝕜 := ℝ) x u,
      NormedSpace.fromTangentSpace (𝕜 := ℝ) x v⟫ = _
  rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace, fromTangentSpace_ofComplexManifold,
    smul_eq_mul]

/-- The standard flat two-form `stdPlaneKahlerForm` is Kähler with respect to
`canonicalComplexStructure ℂ ℂ`. -/
theorem stdPlaneKahlerForm_isKahler :
    stdPlaneKahlerForm.IsKahler (canonicalComplexStructure ℂ ℂ) := by
  let B : LinearMap.BilinForm ℝ ℂ :=
    LinearMap.BilinForm.compLeft (innerₗ ℂ) (ContinuousLinearMap.mul ℝ ℂ Complex.I).toLinearMap
  let J₀ : AlmostComplexStructure ℂ :=
    ⟨(Complex.I • ContinuousLinearMap.id ℝ ℂ).toLinearMap, by
      ext v
      simp [← mul_assoc]⟩
  have hAlt : B.IsAlt := fun u ↦ by
    simp only [B, LinearMap.BilinForm.compLeft_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.mul_apply', innerₗ_apply_apply]
    rw [real_inner_comm]
    exact complex_inner_I_self u
  have hTames : ∀ v : ℂ, v ≠ 0 → 0 < B v (J₀ v) := fun v hv ↦ by
    simp only [B, J₀, LinearMap.BilinForm.compLeft_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.mul_apply', smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      innerₗ_apply_apply]
    simpa [real_inner_self_eq_norm_sq] using sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hNondeg : B.Nondegenerate :=
    hAlt.isRefl.nondegenerate_iff_separatingLeft.mpr fun v hv ↦ by
      by_contra hne
      exact (hTames v hne).ne' (hv (J₀ v))
  let ω₀ : SymplecticForm ℂ :=
    { toBilinForm := B
      isAlt := hAlt
      nondegenerate := hNondeg }
  have hCompat : ω₀.Compatible J₀ := by
    refine SymplecticForm.Compatible.of_tames ?_ fun v hv ↦ hTames v hv
    rw [SymplecticForm.invariant_iff]
    intro v w
    change ⟪Complex.I * (Complex.I * v), Complex.I * w⟫ = ⟪Complex.I * v, w⟫
    have hmul : Complex.I * (Complex.I * v) = -v := by
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    rw [hmul, inner_neg_left]
    simp [Complex.inner]
    ring
  have hJ : J₀.constSmooth = canonicalComplexStructure ℂ ℂ := by
    ext x v
    exact (AlmostComplexStructure.constSmooth_apply J₀ x v).trans
      (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) (M := ℂ) x v).symm
  have hω : stdPlaneKahlerForm = ω₀.constSmooth := rfl
  rw [hω, ← hJ, SymplecticForm.isKahler_constSmooth_iff]
  exact hCompat

section SpecialKahlerAndWalls

/-- If the local period functions `X i` and `F i` are complex-differentiable at `z`, then
`rigidCentralCharge X F p q` is complex-differentiable at `z`. -/
theorem rigidCentralCharge_mdifferentiableAt
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {X F : Fin r → M → ℂ} (p q : Fin r → ℤ) {z : M}
    (hX : ∀ i : Fin r, MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) (X i) z)
    (hF : ∀ i : Fin r, MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) (F i) z) :
    MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) (rigidCentralCharge X F p q) z := by
  have hsum : rigidCentralCharge X F p q =
      ∑ i : Fin r, (fun w ↦ (q i : ℂ) * X i w - (p i : ℂ) * F i w) := by
    ext w
    simp [rigidCentralCharge_apply]
  rw [hsum]
  refine MDifferentiableAt.sum fun i _ ↦ ?_
  exact ((mdifferentiableAt_const.mul (hX i)).sub (mdifferentiableAt_const.mul (hF i)))

/-- At any point `u` lying simultaneously on the marginal stability walls of `Z₁` and `Z₂` at phase
`ϑ`, the sum `Z₁ + Z₂` also lies on the `ϑ`-wall and satisfies additive mass splitting
`‖Z₁(u) + Z₂(u)‖ = ‖Z₁(u)‖ + ‖Z₂(u)‖` with strictly lighter constituents. -/
theorem marginalStabilityWall_add_and_norm
    {M : Type*} {Z₁ Z₂ : M → ℂ} {ϑ : ℝ} {u : M}
    (h₁ : u ∈ marginalStabilityWall Z₁ ϑ)
    (h₂ : u ∈ marginalStabilityWall Z₂ ϑ) :
    u ∈ marginalStabilityWall (fun x ↦ Z₁ x + Z₂ x) ϑ ∧
    ‖Z₁ u + Z₂ u‖ = ‖Z₁ u‖ + ‖Z₂ u‖ ∧
    ‖Z₁ u‖ < ‖Z₁ u + Z₂ u‖ ∧
    ‖Z₂ u‖ < ‖Z₁ u + Z₂ u‖ := by
  rcases h₁ with ⟨_, r₁, hr₁, hrot₁⟩
  rcases h₂ with ⟨_, r₂, hr₂, hrot₂⟩
  have hnorm₁ : ‖Z₁ u‖ = r₁ := by
    have hn := congrArg Norm.norm hrot₁
    rw [rotatedCentralCharge_apply, norm_mul, norm_exp_neg_I_mul, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hr₁.le] at hn
    exact hn
  have hnorm₂ : ‖Z₂ u‖ = r₂ := by
    have hn := congrArg Norm.norm hrot₂
    rw [rotatedCentralCharge_apply, norm_mul, norm_exp_neg_I_mul, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hr₂.le] at hn
    exact hn
  have hrot_sum : rotatedCentralCharge (fun x ↦ Z₁ x + Z₂ x) ϑ u = ((r₁ + r₂ : ℝ) : ℂ) := by
    rw [rotatedCentralCharge_apply, mul_add, ← rotatedCentralCharge_apply,
      ← rotatedCentralCharge_apply, hrot₁, hrot₂, Complex.ofReal_add]
  have hnorm_sum : ‖Z₁ u + Z₂ u‖ = r₁ + r₂ := by
    have hn := congrArg Norm.norm hrot_sum
    rw [rotatedCentralCharge_apply, norm_mul, norm_exp_neg_I_mul, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (add_pos hr₁ hr₂).le] at hn
    exact hn
  have hne_sum : Z₁ u + Z₂ u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_sum
    linarith
  refine ⟨⟨hne_sum, r₁ + r₂, add_pos hr₁ hr₂, hrot_sum⟩, ?_, ?_, ?_⟩
  · rw [hnorm_sum, hnorm₁, hnorm₂]
  · rw [hnorm_sum, hnorm₁]
    linarith
  · rw [hnorm_sum, hnorm₂]
    linarith

end SpecialKahlerAndWalls

section Proposition1_1

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- On a Hermitian complex manifold `(M, g, I)`, at any point `u` on the marginal stability wall
of a complex-differentiable central charge `Z`, the gradient Hessian flow equals the `I`-rotation
of the split attractor flow: `V_HF(u) = I(V_SAF(u))`. -/
theorem hfVectorField_eq_complex_safVectorField
    (hHerm : IsHermitianMetric (canonicalComplexStructure E M))
    {Z : M → ℂ} {ϑ : ℝ} {u : M}
    (hZ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) Z u)
    (hu : u ∈ marginalStabilityWall Z ϑ) :
    hfVectorField E Z ϑ u = canonicalComplexStructure E M u (safVectorField E Z u) := by
  let rot : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (Complex.exp (-Complex.I * (ϑ : ℂ)))
  let w : M → ℂ := rotatedCentralCharge Z ϑ
  have hw_eq : w = rot ∘ Z := rfl
  have hZ_real : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) Z u := hZ.restrictScalars ℝ
  have hw_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) w u :=
    rot.mdifferentiableAt.comp u hZ_real
  have hnorm_eq : (fun x ↦ ‖Z x‖) = (fun x ↦ ‖w x‖) := by
    ext x
    simp only [w, rotatedCentralCharge_apply, norm_mul, norm_exp_neg_I_mul, one_mul]
  obtain ⟨_, r, hr, hwu⟩ := hu
  have hwu' : w u = (r : ℂ) := hwu
  have hnorm_fd : HasFDerivAt (fun z : ℂ ↦ ‖z‖) Complex.reCLM (w u) := by
    rw [hwu']
    exact hasFDerivAt_norm_ofReal_pos hr
  have hHol : IsPseudoholomorphicAt
      (canonicalComplexStructure E M)
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) Z u :=
    isPseudoholomorphicAt_ofComplexManifold_iff.mpr hZ
  have hdZ_J (v : TangentSpace 𝓘(ℝ, E) u) :
      mvfderiv 𝓘(ℝ, E) Z u (canonicalComplexStructure E M u v) =
        Complex.I * mvfderiv 𝓘(ℝ, E) Z u v := by
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) (Z u)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) Z u (canonicalComplexStructure E M u v)) =
      Complex.I * NormedSpace.fromTangentSpace (𝕜 := ℝ) (Z u)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) Z u v)
    rw [hHol.mfderiv_apply_commute v, fromTangentSpace_ofComplexManifold, smul_eq_mul]
  have hdw_J (v : TangentSpace 𝓘(ℝ, E) u) :
      mvfderiv 𝓘(ℝ, E) w u (canonicalComplexStructure E M u v) =
        Complex.I * mvfderiv 𝓘(ℝ, E) w u v := by
    rw [hw_eq, rot.mvfderiv_comp_apply hZ_real, rot.mvfderiv_comp_apply hZ_real, hdZ_J v]
    simp only [rot, ContinuousLinearMap.mul_apply']
    ring
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [hfVectorField_def, inner_neg_left, TauCeti.Manifold.inner_mgradient]
  rw [isHermitianMetric_inner_apply_left hHerm u (safVectorField E Z u) v]
  rw [safVectorField_def, inner_neg_left, neg_neg, TauCeti.Manifold.inner_mgradient, hnorm_eq]
  change -(mvfderiv 𝓘(ℝ, E) (Complex.imCLM ∘ w) u v) =
    mvfderiv 𝓘(ℝ, E) ((fun z : ℂ ↦ ‖z‖) ∘ w) u (canonicalComplexStructure E M u v)
  rw [mvfderiv_comp_apply_of_differentiableAt Complex.imCLM.differentiableAt hw_diff v]
  rw [mvfderiv_comp_apply_of_differentiableAt hnorm_fd.differentiableAt hw_diff
    (canonicalComplexStructure E M u v)]
  rw [Complex.imCLM.fderiv, hnorm_fd.fderiv, hdw_J v]
  let z : ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) (w u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) w u v)
  change -z.im = (Complex.I * z).re
  simp [Complex.mul_re]

/-- On the marginal stability wall of a holomorphic central charge `Z` on a Hermitian complex
manifold, `V_SAF` and `V_HF` are everywhere orthogonal with respect to the Riemannian metric. -/
theorem prop_1_1_orthogonality
    (hHerm : IsHermitianMetric (canonicalComplexStructure E M))
    {Z : M → ℂ} {ϑ : ℝ} {u : M}
    (hZ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) Z u)
    (hu : u ∈ marginalStabilityWall Z ϑ) :
    ⟪safVectorField E Z u, hfVectorField E Z ϑ u⟫ = 0 := by
  rw [hfVectorField_eq_complex_safVectorField hHerm hZ hu, real_inner_comm]
  exact isHermitianMetric_inner_apply_self hHerm u (safVectorField E Z u)

/-- Specialization of Riemannian orthogonality between `V_SAF` and `V_HF` to any Kähler manifold
`(M, g, ω, I)` satisfying `ω.IsKahler I` with `ω(X, Y) = g(I X, Y)`. -/
theorem prop_1_1_orthogonality_of_isKahler
    (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M)
    (hKahler : ω₀.IsKahler (canonicalComplexStructure E M))
    (hω₀ : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
      ω₀.eval₂ x u v = ⟪canonicalComplexStructure E M x u, v⟫)
    {Z : M → ℂ} {ϑ : ℝ} {u : M}
    (hZ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) Z u)
    (hu : u ∈ marginalStabilityWall Z ϑ) :
    ⟪safVectorField E Z u, hfVectorField E Z ϑ u⟫ = 0 :=
  prop_1_1_orthogonality (isHermitianMetric_of_isKahler hKahler hω₀) hZ hu

/-- On the marginal stability wall of a holomorphic central charge `Z`, `V_SAF(u)` lies in the
kernel of `d(wallPotential Z ϑ)` (tangent to the level set `{f = 0}`). -/
theorem safVectorField_mem_wall_ker
    (hHerm : IsHermitianMetric (canonicalComplexStructure E M))
    {Z : M → ℂ} {ϑ : ℝ} {u : M}
    (hZ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) Z u)
    (hu : u ∈ marginalStabilityWall Z ϑ) :
    mvfderiv 𝓘(ℝ, E) (wallPotential Z ϑ) u (safVectorField E Z u) = 0 := by
  rw [← TauCeti.Manifold.inner_mgradient]
  have hgrad : TauCeti.Manifold.mgradient 𝓘(ℝ, E) (wallPotential Z ϑ) u =
      -hfVectorField E Z ϑ u := by
    rw [hfVectorField_def, neg_neg]
  rw [hgrad, inner_neg_left, real_inner_comm, prop_1_1_orthogonality hHerm hZ hu, neg_zero]

/-- On the marginal stability wall, the real span `span_ℝ {V_SAF(u), V_HF(u)}` inside `T_u M` is
invariant under the complex structure `I`. -/
theorem prop_1_1_span_invariant
    (hHerm : IsHermitianMetric (canonicalComplexStructure E M))
    {Z : M → ℂ} {ϑ : ℝ} {u : M}
    (hZ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) Z u)
    (hu : u ∈ marginalStabilityWall Z ϑ) :
    ∀ w ∈ Submodule.span ℝ
        ({safVectorField E Z u, hfVectorField E Z ϑ u} : Set (TangentSpace 𝓘(ℝ, E) u)),
      canonicalComplexStructure E M u w ∈ Submodule.span ℝ
        ({safVectorField E Z u, hfVectorField E Z ϑ u} : Set (TangentSpace 𝓘(ℝ, E) u)) := by
  intro w hw
  rcases Submodule.mem_span_pair.mp hw with ⟨a, b, rfl⟩
  have h1 : canonicalComplexStructure E M u (safVectorField E Z u) = hfVectorField E Z ϑ u :=
    (hfVectorField_eq_complex_safVectorField hHerm hZ hu).symm
  have h2 : canonicalComplexStructure E M u (hfVectorField E Z ϑ u) = -safVectorField E Z u := by
    rw [hfVectorField_eq_complex_safVectorField hHerm hZ hu]
    exact (canonicalComplexStructure E M).apply_apply u (safVectorField E Z u)
  have hlin : canonicalComplexStructure E M u
        (a • safVectorField E Z u + b • hfVectorField E Z ϑ u) =
      a • canonicalComplexStructure E M u (safVectorField E Z u) +
      b • canonicalComplexStructure E M u (hfVectorField E Z ϑ u) := by
    change ((canonicalComplexStructure E M).toEndomorphism u)
        (a • safVectorField E Z u + b • hfVectorField E Z ϑ u) =
      a • ((canonicalComplexStructure E M).toEndomorphism u) (safVectorField E Z u) +
      b • ((canonicalComplexStructure E M).toEndomorphism u) (hfVectorField E Z ϑ u)
    rw [map_add, map_smul, map_smul]
  rw [hlin, h1, h2]
  exact Submodule.mem_span_pair.mpr ⟨-b, a, by module⟩

/-- At any non-critical wall point (`safVectorField E Z u ≠ 0`), the `I`-invariant real subspace
`span_ℝ {V_SAF(u), V_HF(u)}` has real dimension `2`. -/
theorem prop_1_1_span_finrank_two
    (hHerm : IsHermitianMetric (canonicalComplexStructure E M))
    {Z : M → ℂ} {ϑ : ℝ} {u : M}
    (hZ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) Z u)
    (hu : u ∈ marginalStabilityWall Z ϑ)
    (hsaf : safVectorField E Z u ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ
      ({safVectorField E Z u, hfVectorField E Z ϑ u} : Set (TangentSpace 𝓘(ℝ, E) u))) = 2 := by
  set v₁ := safVectorField E Z u
  set v₂ := hfVectorField E Z ϑ u
  have horth : ⟪v₁, v₂⟫ = 0 := prop_1_1_orthogonality hHerm hZ hu
  have hv₁_pos : 0 < ‖v₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsaf)
  have hv₂_norm : ‖v₂‖ = ‖v₁‖ := by
    dsimp only [v₂]
    rw [hfVectorField_eq_complex_safVectorField hHerm hZ hu]
    exact isHermitianMetric_norm_apply hHerm u v₁
  have hv₂_pos : 0 < ‖v₂‖ ^ 2 := hv₂_norm ▸ hv₁_pos
  have hli : LinearIndependent ℝ ![v₁, v₂] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    have hc' : c 0 • v₁ + c 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hc
    have hi0 : ⟪v₁, c 0 • v₁ + c 1 • v₂⟫ = 0 := by rw [hc', inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, horth, mul_zero, add_zero,
      real_inner_self_eq_norm_sq, mul_eq_zero] at hi0
    have hi1 : ⟪v₂, c 0 • v₁ + c 1 • v₂⟫ = 0 := by rw [hc', inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm v₁ v₂, horth,
      mul_zero, zero_add, real_inner_self_eq_norm_sq, mul_eq_zero] at hi1
    intro i
    fin_cases i
    · exact hi0.resolve_right hv₁_pos.ne'
    · exact hi1.resolve_right hv₂_pos.ne'
  have hrange : ({v₁, v₂} : Set (TangentSpace 𝓘(ℝ, E) u)) = Set.range ![v₁, v₂] := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  rw [hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- On the marginal stability wall, any Kähler-compatible two-form `ω(X, Y) = g(I X, Y)`
evaluates on `(V_SAF(u), V_HF(u))` to `‖V_HF(u)‖^2`, showing that `span_ℝ {V_SAF, V_HF}` is
symplectic (non-isotropic) whenever `V_HF(u) ≠ 0`. -/
theorem kahlerSymplecticForm_saf_hf_eq_norm_sq
    (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M)
    (hω₀ : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
      ω₀.eval₂ x u v = ⟪canonicalComplexStructure E M x u, v⟫)
    (hHerm : IsHermitianMetric (canonicalComplexStructure E M))
    {Z : M → ℂ} {ϑ : ℝ} {u : M}
    (hZ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) Z u)
    (hu : u ∈ marginalStabilityWall Z ϑ) :
    ω₀.eval₂ u (safVectorField E Z u) (hfVectorField E Z ϑ u) =
      ‖hfVectorField E Z ϑ u‖ ^ 2 := by
  rw [hω₀, ← hfVectorField_eq_complex_safVectorField hHerm hZ hu, real_inner_self_eq_norm_sq]

/-- Critical-point counterexample for Proposition 1.1 (`main.tex:59`): on `ℂ` with holomorphic
`Z(z) = 1 + z^2` at `ϑ = 0` and `u = 0`, `u` lies on the marginal stability wall, yet
`V_SAF(0) = 0`, `V_HF(0) = 0`, and `span_ℝ {V_SAF(0), V_HF(0)}` has dimension `0`, showing that
`hsaf` in `prop_1_1_span_finrank_two` is necessary. -/
theorem prop_1_1_span_finrank_zero_at_critical :
    let Z : ℂ → ℂ := fun z ↦ 1 + z ^ 2
    (0 : ℂ) ∈ marginalStabilityWall Z 0 ∧
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ) Z (0 : ℂ) ∧
    safVectorField ℂ Z (0 : ℂ) = 0 ∧
    hfVectorField ℂ Z 0 (0 : ℂ) = 0 ∧
    Module.finrank ℝ (Submodule.span ℝ
      ({safVectorField ℂ Z (0 : ℂ), hfVectorField ℂ Z 0 (0 : ℂ)} :
        Set (TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ)))) = 0 := by
  intro Z
  have hwall : (0 : ℂ) ∈ marginalStabilityWall Z 0 :=
    ⟨by norm_num [Z], 1, zero_lt_one, by simp [Z]⟩
  have hZ : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ) Z (0 : ℂ) :=
    mdifferentiableAt_const.add (mdifferentiableAt_id.pow 2)
  have hsaf : safVectorField ℂ Z (0 : ℂ) = 0 := by
    have hderiv : HasDerivAt Z 0 (0 : ℂ) := by
      simpa [Z] using ((hasDerivAt_id (0 : ℂ)).pow 2).const_add 1
    have hZ_real : HasFDerivAt Z (0 : ℂ →L[ℝ] ℂ) (0 : ℂ) := by
      simpa using hderiv.hasFDerivAt.restrictScalars ℝ
    have hZ0 : Z (0 : ℂ) = ((1 : ℝ) : ℂ) := by simp [Z]
    have hnorm_fd : HasFDerivAt (fun x : ℂ ↦ ‖Z x‖) (0 : ℂ →L[ℝ] ℝ) (0 : ℂ) := by
      simpa using (hZ0 ▸ hasFDerivAt_norm_ofReal_pos zero_lt_one).comp (0 : ℂ) hZ_real
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [safVectorField_def, inner_neg_left, inner_zero_left, TauCeti.Manifold.inner_mgradient,
      TauCeti.mvfderiv_eq_fderiv_apply, hnorm_fd.fderiv]
    exact neg_zero
  have hhf : hfVectorField ℂ Z 0 (0 : ℂ) = 0 := by
    rw [hfVectorField_eq_complex_safVectorField isHermitianMetric_complexPlane hZ hwall, hsaf]
    exact ((canonicalComplexStructure ℂ ℂ).toEndomorphism (0 : ℂ)).map_zero
  have hfinrank : Module.finrank ℝ (Submodule.span ℝ
      ({safVectorField ℂ Z (0 : ℂ), hfVectorField ℂ Z 0 (0 : ℂ)} :
        Set (TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ)))) = 0 := by
    rw [hsaf, hhf]
    have hset : ({(0 : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ)), 0} : Set _) = {0} := by simp
    rw [hset, Submodule.span_zero_singleton, finrank_bot]
  exact ⟨hwall, hZ, hsaf, hhf, hfinrank⟩

/-- Non-tangency counterexample for Proposition 1.1 (`main.tex:59`): on `ℂ` with `Z = id`, `ϑ = 0`,
and `u = 1 ∈ marginalStabilityWall id 0`, `df_1(V_HF(1)) = -1 ≠ 0`, showing that `V_HF` is normal
to `{f = 0}` rather than tangent to `T_u(W_ϑ)`. -/
theorem prop_1_1_hfVectorField_not_tangent_to_wall :
    (1 : ℂ) ∈ marginalStabilityWall (id : ℂ → ℂ) 0 ∧
    mvfderiv 𝓘(ℝ, ℂ) (wallPotential (id : ℂ → ℂ) 0) (1 : ℂ)
      (hfVectorField ℂ (id : ℂ → ℂ) 0 (1 : ℂ)) = -1 ∧
    mvfderiv 𝓘(ℝ, ℂ) (wallPotential (id : ℂ → ℂ) 0) (1 : ℂ)
      (hfVectorField ℂ (id : ℂ → ℂ) 0 (1 : ℂ)) ≠ 0 := by
  have hwall : (1 : ℂ) ∈ marginalStabilityWall (id : ℂ → ℂ) 0 :=
    ⟨one_ne_zero, 1, zero_lt_one, by simp⟩
  have hwp : wallPotential (id : ℂ → ℂ) 0 = Complex.imCLM := by
    ext z
    simp
  let eI : TangentSpace 𝓘(ℝ, ℂ) (1 : ℂ) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : ℂ)).symm Complex.I
  have hhf : hfVectorField ℂ (id : ℂ → ℂ) 0 (1 : ℂ) = -eI := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [hfVectorField_def, inner_neg_left, TauCeti.Manifold.inner_mgradient,
      TauCeti.mvfderiv_eq_fderiv_apply, hwp, Complex.imCLM.fderiv, inner_neg_left,
      TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    simp only [eI, ContinuousLinearEquiv.apply_symm_apply]
    change -(NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : ℂ) v).im =
      -⟪Complex.I, NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : ℂ) v⟫
    simp [Complex.inner]
  have hderiv : mvfderiv 𝓘(ℝ, ℂ) (wallPotential (id : ℂ → ℂ) 0) (1 : ℂ)
      (hfVectorField ℂ (id : ℂ → ℂ) 0 (1 : ℂ)) = -1 := by
    rw [hhf, TauCeti.mvfderiv_eq_fderiv_apply, hwp, Complex.imCLM.fderiv]
    change Complex.imCLM (-(Complex.I : ℂ)) = -1
    simp
  exact ⟨hwall, hderiv, by rw [hderiv]; norm_num⟩

end Proposition1_1

section FlowIdentities

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- Along the gradient Hessian flow `V_HF`, the directional derivative of `wallPotential Z ϑ`
equals `-‖V_HF‖^2 ≤ 0`. -/
theorem hfVectorField_lieDeriv_nonpos (Z : M → ℂ) (ϑ : ℝ) (u : M) :
    mvfderiv 𝓘(ℝ, E) (wallPotential Z ϑ) u (hfVectorField E Z ϑ u) =
      -‖hfVectorField E Z ϑ u‖ ^ 2 ∧
    mvfderiv 𝓘(ℝ, E) (wallPotential Z ϑ) u (hfVectorField E Z ϑ u) ≤ 0 := by
  have heq : mvfderiv 𝓘(ℝ, E) (wallPotential Z ϑ) u (hfVectorField E Z ϑ u) =
      -‖hfVectorField E Z ϑ u‖ ^ 2 := by
    rw [← TauCeti.Manifold.inner_mgradient]
    have hgrad : TauCeti.Manifold.mgradient 𝓘(ℝ, E) (wallPotential Z ϑ) u =
        -hfVectorField E Z ϑ u := by
      rw [hfVectorField_def, neg_neg]
    rw [hgrad, inner_neg_left, real_inner_self_eq_norm_sq]
  exact ⟨heq, heq ▸ neg_nonpos.mpr (sq_nonneg _)⟩

/-- The directional derivative of `wallPotential Z ϑ` along `V_HF(u)` vanishes if and only if
`u` is a fixed point (`hfVectorField E Z ϑ u = 0`). -/
theorem hfVectorField_lieDeriv_eq_zero_iff (Z : M → ℂ) (ϑ : ℝ) (u : M) :
    mvfderiv 𝓘(ℝ, E) (wallPotential Z ϑ) u (hfVectorField E Z ϑ u) = 0 ↔
      hfVectorField E Z ϑ u = 0 := by
  rw [(hfVectorField_lieDeriv_nonpos (E := E) Z ϑ u).1, neg_eq_zero, sq_eq_zero_iff,
    norm_eq_zero]

/-- For any Riemannian-Hermitian almost complex structure `J`, the characteristic Hessian flow
`V_charHF = -J V_HF` preserves the level sets of `wallPotential Z ϑ`: `df(V_charHF) = 0`. -/
theorem characteristicHFVectorField_lieDeriv_zero
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} (hHerm : IsHermitianMetric J)
    (Z : M → ℂ) (ϑ : ℝ) (u : M) :
    mvfderiv 𝓘(ℝ, E) (wallPotential Z ϑ) u (characteristicHFVectorField J Z ϑ u) = 0 := by
  rw [← TauCeti.Manifold.inner_mgradient]
  have hgrad : TauCeti.Manifold.mgradient 𝓘(ℝ, E) (wallPotential Z ϑ) u =
      -hfVectorField E Z ϑ u := by
    rw [hfVectorField_def, neg_neg]
  rw [hgrad, characteristicHFVectorField_def, inner_neg_left, inner_neg_right, neg_neg,
    real_inner_comm]
  exact isHermitianMetric_inner_apply_self hHerm u (hfVectorField E Z ϑ u)

/-- With respect to a two-form `ω(X, Y) = g(J X, Y)`, the characteristic Hessian flow
satisfies `ω(V_charHF, v) = -df(v)` for all tangent vectors `v`, making `V_charHF` the
Hamiltonian vector field of `-wallPotential Z ϑ`. -/
theorem characteristicHFVectorField_isHamiltonian
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M)
    (hω₀ : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x), ω₀.eval₂ x u v = ⟪J x u, v⟫)
    (Z : M → ℂ) (ϑ : ℝ) :
    (∀ (u : M) (v : TangentSpace 𝓘(ℝ, E) u),
      ω₀.eval₂ u (characteristicHFVectorField J Z ϑ u) v =
        -mvfderiv 𝓘(ℝ, E) (wallPotential Z ϑ) u v) ∧
    ω₀.IsHamiltonianVectorField (-wallPotential Z ϑ) (characteristicHFVectorField J Z ϑ) := by
  have heval : ∀ (u : M) (v : TangentSpace 𝓘(ℝ, E) u),
      ω₀.eval₂ u (characteristicHFVectorField J Z ϑ u) v =
        -mvfderiv 𝓘(ℝ, E) (wallPotential Z ϑ) u v := by
    intro u v
    rw [hω₀, characteristicHFVectorField_def, hfVectorField_def]
    set g := TauCeti.Manifold.mgradient 𝓘(ℝ, E) (wallPotential Z ϑ) u
    have hmap : J u (-(J u (-g))) = -g := by
      have h1 : -(J u (-g)) = J u g := by
        change -(J.toEndomorphism u (-g)) = J.toEndomorphism u g
        rw [map_neg, neg_neg]
      rw [h1, J.apply_apply]
    rw [hmap, inner_neg_left, TauCeti.Manifold.inner_mgradient]
  refine ⟨heval, (SmoothTwoForm.isHamiltonianVectorField_iff).mpr fun u v ↦ ?_⟩
  rw [heval u v, mvfderiv_neg]
  rfl

/-- Additivity of the characteristic Hessian flow in the central charge:
`V_charHF(Z₁ + Z₂) = V_charHF(Z₁) + V_charHF(Z₂)` at any point where `Z₁` and `Z₂` are
real-differentiable. -/
theorem characteristicHFVectorField_add
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M)
    {Z₁ Z₂ : M → ℂ} (ϑ : ℝ) {u : M}
    (hZ₁ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) Z₁ u)
    (hZ₂ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) Z₂ u) :
    characteristicHFVectorField J (fun x ↦ Z₁ x + Z₂ x) ϑ u =
      characteristicHFVectorField J Z₁ ϑ u + characteristicHFVectorField J Z₂ ϑ u := by
  let φ : ℂ →L[ℝ] ℝ :=
    Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (-Complex.I * (ϑ : ℂ))))
  have hφ₁ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (wallPotential Z₁ ϑ) u :=
    φ.mdifferentiableAt.comp u hZ₁
  have hφ₂ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (wallPotential Z₂ ϑ) u :=
    φ.mdifferentiableAt.comp u hZ₂
  have hwp : wallPotential (fun x ↦ Z₁ x + Z₂ x) ϑ =
      wallPotential Z₁ ϑ + wallPotential Z₂ ϑ := by
    ext x
    simp only [wallPotential_apply, rotatedCentralCharge_apply, Pi.add_apply, mul_add,
      Complex.add_im]
  have hgrad : TauCeti.Manifold.mgradient 𝓘(ℝ, E) (wallPotential (fun x ↦ Z₁ x + Z₂ x) ϑ) u =
      TauCeti.Manifold.mgradient 𝓘(ℝ, E) (wallPotential Z₁ ϑ) u +
        TauCeti.Manifold.mgradient 𝓘(ℝ, E) (wallPotential Z₂ ϑ) u := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [TauCeti.Manifold.inner_mgradient, inner_add_left, TauCeti.Manifold.inner_mgradient,
      TauCeti.Manifold.inner_mgradient, hwp, mvfderiv_add hφ₁ hφ₂]
    rfl
  simp only [characteristicHFVectorField_def, hfVectorField_def, hgrad, neg_add]
  change -(J.toEndomorphism u _) = -(J.toEndomorphism u _) + -(J.toEndomorphism u _)
  rw [map_add, neg_add]

end FlowIdentities

section AppendixAAndTropical

/-- Coordinate verification of Wirtinger gradient identities and Riemannian orthogonality on
`EuclideanSpace ℂ (Fin n)` with Hermitian inverse metric matrix `gInv` for any complex
differentiable central charge `Z` at a wall point `z₀` with `Z z₀ = r • exp(iϑ)` (`r > 0`). -/
theorem app_A_coordinate_orthogonality
    (n : ℕ) (gInv : Matrix (Fin n) (Fin n) ℂ) (hgInv : gInv.IsHermitian)
    (Z : EuclideanSpace ℂ (Fin n) → ℂ) (z₀ : EuclideanSpace ℂ (Fin n))
    (ϑ r : ℝ) (hr : 0 < r) (hZ_diff : DifferentiableAt ℂ Z z₀)
    (hZ₀ : Z z₀ = r • Complex.exp (Complex.I * (ϑ : ℂ))) :
    let dZ : Fin n → ℂ := fun i ↦ fderiv ℂ Z z₀ (EuclideanSpace.single i (1 : ℂ))
    let dAbsZ : Fin n → ℂ := fun i ↦ (1 / 2 : ℂ) *
      ((fderiv ℝ (fun y ↦ ‖Z y‖) z₀ (EuclideanSpace.single i (1 : ℂ)) : ℂ) -
        Complex.I * (fderiv ℝ (fun y ↦ ‖Z y‖) z₀ (EuclideanSpace.single i Complex.I) : ℂ))
    let df : Fin n → ℂ := fun i ↦ (1 / 2 : ℂ) *
      ((fderiv ℝ (fun y ↦ (Complex.exp (-Complex.I * (ϑ : ℂ)) * Z y).im) z₀
          (EuclideanSpace.single i (1 : ℂ)) : ℂ) -
        Complex.I * (fderiv ℝ (fun y ↦ (Complex.exp (-Complex.I * (ϑ : ℂ)) * Z y).im) z₀
          (EuclideanSpace.single i Complex.I) : ℂ))
    (∀ i : Fin n, dAbsZ i = (1 / 2 : ℂ) * Complex.exp (-Complex.I * (ϑ : ℂ)) * dZ i) ∧
    (∀ i : Fin n, df i = (1 / (2 * Complex.I)) * Complex.exp (-Complex.I * (ϑ : ℂ)) * dZ i) ∧
    (∀ i : Fin n, df i = -Complex.I * dAbsZ i) ∧
    (∑ i : Fin n, ∑ j : Fin n, gInv i j * dAbsZ i * star (df j) =
      Complex.I * ∑ i : Fin n, ∑ j : Fin n, gInv i j * dAbsZ i * star (dAbsZ j)) ∧
    (∑ i : Fin n, ∑ j : Fin n, gInv i j * dAbsZ i * star (df j)).re = 0 := by
  intro dZ dAbsZ df
  let L : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := fderiv ℂ Z z₀
  have hZ_real : HasFDerivAt Z (L.restrictScalars ℝ) z₀ :=
    hZ_diff.hasFDerivAt.restrictScalars ℝ
  let rot : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (Complex.exp (-Complex.I * (ϑ : ℂ)))
  have hw_eq : (fun y ↦ Complex.exp (-Complex.I * (ϑ : ℂ)) * Z y) = rot ∘ Z := rfl
  have hw0 : Complex.exp (-Complex.I * (ϑ : ℂ)) * Z z₀ = (r : ℂ) := by
    rw [hZ₀, Complex.real_smul]
    calc Complex.exp (-Complex.I * (ϑ : ℂ)) *
          ((r : ℂ) * Complex.exp (Complex.I * (ϑ : ℂ)))
        = (r : ℂ) *
            (Complex.exp (-Complex.I * (ϑ : ℂ)) * Complex.exp (Complex.I * (ϑ : ℂ))) := by
          ring
      _ = (r : ℂ) := by
          rw [← Complex.exp_add]
          simp
  have hw_fd : HasFDerivAt (fun y ↦ Complex.exp (-Complex.I * (ϑ : ℂ)) * Z y)
      (rot.comp (L.restrictScalars ℝ)) z₀ :=
    hw_eq ▸ rot.hasFDerivAt.comp z₀ hZ_real
  have hnorm_eq : (fun y ↦ ‖Z y‖) =
      (fun z : ℂ ↦ ‖z‖) ∘ (fun y ↦ Complex.exp (-Complex.I * (ϑ : ℂ)) * Z y) := by
    ext y
    simp only [Function.comp_apply, norm_mul, norm_exp_neg_I_mul, one_mul]
  have hnorm_fd : HasFDerivAt (fun y ↦ ‖Z y‖)
      (Complex.reCLM.comp (rot.comp (L.restrictScalars ℝ))) z₀ := by
    rw [hnorm_eq]
    refine HasFDerivAt.comp z₀ ?_ hw_fd
    rw [hw0]
    exact hasFDerivAt_norm_ofReal_pos hr
  have him_fd : HasFDerivAt (fun y ↦ (Complex.exp (-Complex.I * (ϑ : ℂ)) * Z y).im)
      (Complex.imCLM.comp (rot.comp (L.restrictScalars ℝ))) z₀ :=
    Complex.imCLM.hasFDerivAt.comp z₀ hw_fd
  have hL_one (i : Fin n) : L (EuclideanSpace.single i (1 : ℂ)) = dZ i := rfl
  have hL_I (i : Fin n) : L (EuclideanSpace.single i Complex.I) = dZ i * Complex.I := by
    rw [euclideanSpace_single_eq_smul i Complex.I, map_smul, smul_eq_mul, hL_one i, mul_comm]
  have hdAbsZ : ∀ i : Fin n,
      dAbsZ i = (1 / 2 : ℂ) * Complex.exp (-Complex.I * (ϑ : ℂ)) * dZ i := by
    intro i
    simp only [dAbsZ, hnorm_fd.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', rot, ContinuousLinearMap.mul_apply',
      Complex.reCLM_apply]
    rw [hL_one i, hL_I i]
    refine Complex.ext ?_ ?_
    · simp [Complex.mul_re, Complex.mul_im]
      ring
    · simp [Complex.mul_re, Complex.mul_im]
      ring
  have hdf : ∀ i : Fin n,
      df i = (1 / (2 * Complex.I)) * Complex.exp (-Complex.I * (ϑ : ℂ)) * dZ i := by
    intro i
    simp only [df, him_fd.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', rot, ContinuousLinearMap.mul_apply',
      Complex.imCLM_apply]
    rw [hL_one i, hL_I i]
    have hinv : (1 / (2 * Complex.I)) = -(Complex.I / 2) := by
      rw [one_div, mul_inv, Complex.inv_I]
      ring
    rw [hinv]
    refine Complex.ext ?_ ?_
    · simp [Complex.mul_re, Complex.mul_im]
      ring
    · simp [Complex.mul_re, Complex.mul_im]
      ring
  have hdf_eq : ∀ i : Fin n, df i = -Complex.I * dAbsZ i := by
    intro i
    rw [hdAbsZ i, hdf i]
    have hinv : (1 / (2 * Complex.I)) = -Complex.I * (1 / 2 : ℂ) := by
      rw [one_div, mul_inv, Complex.inv_I]
      ring
    rw [hinv]
    ring
  have hprod : ∑ i : Fin n, ∑ j : Fin n, gInv i j * dAbsZ i * star (df j) =
      Complex.I * ∑ i : Fin n, ∑ j : Fin n, gInv i j * dAbsZ i * star (dAbsZ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdf_eq j, star_mul', star_neg, Complex.star_def, Complex.conj_I]
    ring
  refine ⟨hdAbsZ, hdf, hdf_eq, hprod, ?_⟩
  let Q : ℂ := ∑ i : Fin n, ∑ j : Fin n, gInv i j * dAbsZ i * star (dAbsZ j)
  have hQ_conj : star Q = Q := by
    simp only [Q, star_sum, star_mul, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hgInv.apply i j]
    ring
  have hQ_im : Q.im = 0 := Complex.conj_eq_iff_im.mp (by simpa using hQ_conj)
  rw [hprod]
  change (Complex.I * Q).re = 0
  rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, hQ_im, neg_zero]

/-- Mixed Wirtinger Hessian of `specialKahlerPotential` in special holomorphic coordinates
`X k z = z k`: for `C^2` holomorphic dual periods `F`, `∂_{\bar{j}} ∂_i K` equals
`(1 / (2i)) * (∂_i F_j - conj(∂_j F_i))`, and when `∂_i F_j = ∂_j F_i` (as holds for second
derivatives of a holomorphic prepotential), it equals `Im(∂_i F_j)`. -/
theorem specialKahlerPotential_wirtinger_hessian
    (r : ℕ) (F : Fin r → EuclideanSpace ℂ (Fin r) → ℂ) (z₀ : EuclideanSpace ℂ (Fin r))
    (hF : ∀ k : Fin r, ContDiffAt ℂ 2 (F k) z₀) (i j : Fin r) :
    let X : Fin r → EuclideanSpace ℂ (Fin r) → ℂ := fun k z ↦ z k
    let e : Fin r → EuclideanSpace ℂ (Fin r) := fun k ↦ EuclideanSpace.single k (1 : ℂ)
    let ie : Fin r → EuclideanSpace ℂ (Fin r) := fun k ↦ EuclideanSpace.single k Complex.I
    let dK : Fin r → EuclideanSpace ℂ (Fin r) → ℂ := fun k z ↦ (1 / 2 : ℂ) *
      ((fderiv ℝ (fun w ↦ (specialKahlerPotential X F w : ℂ)) z (e k)) -
        Complex.I * (fderiv ℝ (fun w ↦ (specialKahlerPotential X F w : ℂ)) z (ie k)))
    let ddK : ℂ := (1 / 2 : ℂ) *
      ((fderiv ℝ (dK i) z₀ (e j)) + Complex.I * (fderiv ℝ (dK i) z₀ (ie j)))
    ddK = (1 / (2 * Complex.I)) *
        (fderiv ℂ (F j) z₀ (e i) - star (fderiv ℂ (F i) z₀ (e j))) ∧
      (fderiv ℂ (F j) z₀ (e i) = fderiv ℂ (F i) z₀ (e j) →
        ddK = ((fderiv ℂ (F j) z₀ (e i)).im : ℂ)) := by
  intro X e ie dK ddK
  let E := EuclideanSpace ℂ (Fin r)
  have hev : ∀ᶠ w in 𝓝 z₀, ∀ k : Fin r, DifferentiableAt ℂ (F k) w :=
    Filter.eventually_all.mpr fun k ↦
      ((hF k).eventually (by simp)).mono fun _ hw ↦ hw.differentiableAt (by simp)
  have hdK_eq : dK i =ᶠ[𝓝 z₀] fun w : E ↦ (1 / (2 * Complex.I)) *
      ((∑ k : Fin r, star (w k) * fderiv ℂ (F k) w (e i)) - star (F i w)) :=
    hev.mono fun w hw ↦ specialKahlerPotential_wirtingerDel F w hw i
  have hτ_diff (k : Fin r) : DifferentiableAt ℂ (fun w : E ↦ fderiv ℂ (F k) w (e i)) z₀ :=
    (((hF k).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (e i) z₀) |>.differentiableAt
  let A : Fin r → E →L[ℝ] ℂ := fun k ↦
    (fderiv ℂ (fun w : E ↦ fderiv ℂ (F k) w (e i)) z₀).restrictScalars ℝ
  let S : Fin r → E →L[ℝ] ℂ := fun k ↦
    Complex.conjCLE.toContinuousLinearMap.comp ((EuclideanSpace.proj k).restrictScalars ℝ)
  let Lᵢ : E →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp ((fderiv ℂ (F i) z₀).restrictScalars ℝ)
  let M : E →L[ℝ] ℂ := (1 / (2 * Complex.I)) •
    ((∑ k : Fin r, (star (z₀ k) • A k + fderiv ℂ (F k) z₀ (e i) • S k)) - Lᵢ)
  have hM : HasFDerivAt (fun w : E ↦ (1 / (2 * Complex.I)) *
      ((∑ k : Fin r, star (w k) * fderiv ℂ (F k) w (e i)) - star (F i w))) M z₀ := by
    have hterm (k : Fin r) :
        HasFDerivAt (fun w : E ↦ star (w k) * fderiv ℂ (F k) w (e i))
          (star (z₀ k) • A k + fderiv ℂ (F k) z₀ (e i) • S k) z₀ :=
      (S k).hasFDerivAt.fun_mul ((hτ_diff k).hasFDerivAt.restrictScalars ℝ)
    have hsum : HasFDerivAt (fun w : E ↦ ∑ k : Fin r, star (w k) * fderiv ℂ (F k) w (e i))
        (∑ k : Fin r, (star (z₀ k) • A k + fderiv ℂ (F k) z₀ (e i) • S k)) z₀ :=
      HasFDerivAt.fun_sum fun k _ ↦ hterm k
    have hstar : HasFDerivAt (fun w : E ↦ star (F i w)) Lᵢ z₀ :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z₀
        (((hF i).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ)
    exact (hsum.fun_sub hstar).const_mul (1 / (2 * Complex.I))
  have hfderiv_dK : fderiv ℝ (dK i) z₀ = M := hdK_eq.fderiv_eq.trans hM.fderiv
  have hA_sum (k : Fin r) : A k (e j) + Complex.I * A k (ie j) = 0 := by
    have hie : ie j = Complex.I • e j := euclideanSpace_single_eq_smul j Complex.I
    simp only [A, ContinuousLinearMap.coe_restrictScalars', hie, map_smul, smul_eq_mul]
    calc fderiv ℂ (fun w : E ↦ fderiv ℂ (F k) w (e i)) z₀ (e j) +
          Complex.I * (Complex.I * fderiv ℂ (fun w : E ↦ fderiv ℂ (F k) w (e i)) z₀ (e j))
        = (1 + Complex.I * Complex.I) *
            fderiv ℂ (fun w : E ↦ fderiv ℂ (F k) w (e i)) z₀ (e j) := by ring
      _ = 0 := by simp [Complex.I_mul_I]
  have hS_sum (k : Fin r) :
      S k (e j) + Complex.I * S k (ie j) = if k = j then (2 : ℂ) else 0 := by
    have hSe : S k (e j) = if k = j then (1 : ℂ) else 0 := by
      simp only [S, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        e, EuclideanSpace.proj, EuclideanSpace.single]
      change Complex.conjCLE ((PiLp.proj 2 (fun _ : Fin r ↦ ℂ) k) (PiLp.single 2 j (1 : ℂ))) = _
      rw [PiLp.proj_apply, PiLp.single_apply]
      split_ifs <;> simp
    have hSie : S k (ie j) = if k = j then -Complex.I else 0 := by
      simp only [S, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ie, EuclideanSpace.proj, EuclideanSpace.single]
      change Complex.conjCLE ((PiLp.proj 2 (fun _ : Fin r ↦ ℂ) k) (PiLp.single 2 j Complex.I)) = _
      rw [PiLp.proj_apply, PiLp.single_apply]
      split_ifs <;> simp
    rw [hSe, hSie]
    split_ifs <;> simp [Complex.I_mul_I]
    ring
  have hLi_sum : Lᵢ (e j) + Complex.I * Lᵢ (ie j) = 2 * star (fderiv ℂ (F i) z₀ (e j)) := by
    have hie : ie j = Complex.I • e j := euclideanSpace_single_eq_smul j Complex.I
    have hL₁ : Lᵢ (e j) = star (fderiv ℂ (F i) z₀ (e j)) := rfl
    have hL₂ : Lᵢ (ie j) = star (Complex.I * fderiv ℂ (F i) z₀ (e j)) := by
      change Complex.conjCLE (fderiv ℂ (F i) z₀ (ie j)) = _
      rw [hie, map_smul, smul_eq_mul, Complex.conjCLE_apply, Complex.star_def]
    rw [hL₁, hL₂, star_mul', Complex.star_def, Complex.conj_I]
    calc (starRingEnd ℂ) (fderiv ℂ (F i) z₀ (e j)) +
          Complex.I * (-Complex.I * (starRingEnd ℂ) (fderiv ℂ (F i) z₀ (e j)))
        = (1 - Complex.I * Complex.I) * (starRingEnd ℂ) (fderiv ℂ (F i) z₀ (e j)) := by ring
      _ = 2 * star (fderiv ℂ (F i) z₀ (e j)) := by
          rw [Complex.I_mul_I, Complex.star_def]
          ring
  have hddK : ddK = (1 / (2 * Complex.I)) *
      (fderiv ℂ (F j) z₀ (e i) - star (fderiv ℂ (F i) z₀ (e j))) := by
    have hM_eval : M (e j) + Complex.I * M (ie j) = (1 / (2 * Complex.I)) *
        ((∑ k : Fin r, (star (z₀ k) * (A k (e j) + Complex.I * A k (ie j)) +
            fderiv ℂ (F k) z₀ (e i) * (S k (e j) + Complex.I * S k (ie j)))) -
          (Lᵢ (e j) + Complex.I * Lᵢ (ie j))) := by
      simp only [M, smul_apply, sub_apply, sum_apply, add_apply, smul_eq_mul]
      calc (1 / (2 * Complex.I)) *
              ((∑ k : Fin r, (star (z₀ k) * A k (e j) + fderiv ℂ (F k) z₀ (e i) * S k (e j))) -
                Lᵢ (e j)) +
            Complex.I * ((1 / (2 * Complex.I)) *
              ((∑ k : Fin r, (star (z₀ k) * A k (ie j) +
                  fderiv ℂ (F k) z₀ (e i) * S k (ie j))) - Lᵢ (ie j)))
          = (1 / (2 * Complex.I)) *
              (((∑ k : Fin r, (star (z₀ k) * A k (e j) + fderiv ℂ (F k) z₀ (e i) * S k (e j))) +
                  ∑ k : Fin r, Complex.I * (star (z₀ k) * A k (ie j) +
                    fderiv ℂ (F k) z₀ (e i) * S k (ie j))) -
                (Lᵢ (e j) + Complex.I * Lᵢ (ie j))) := by
              rw [← Finset.mul_sum]
              ring
        _ = (1 / (2 * Complex.I)) *
              ((∑ k : Fin r, (star (z₀ k) * (A k (e j) + Complex.I * A k (ie j)) +
                  fderiv ℂ (F k) z₀ (e i) * (S k (e j) + Complex.I * S k (ie j)))) -
                (Lᵢ (e j) + Complex.I * Lᵢ (ie j))) := by
              rw [← Finset.sum_add_distrib]
              congr 2
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
    dsimp only [ddK]
    rw [hfderiv_dK, hM_eval]
    simp only [hA_sum, mul_zero, zero_add, hS_sum, hLi_sum, mul_ite, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  refine ⟨hddK, fun hsym ↦ ?_⟩
  rw [hddK, hsym]
  let w : ℂ := fderiv ℂ (F i) z₀ (e j)
  change (1 / (2 * Complex.I)) * (w - star w) = ((w.im : ℝ) : ℂ)
  have hinv : (1 / (2 * Complex.I)) = -(Complex.I / 2) := by
    rw [one_div, mul_inv, Complex.inv_I]
    ring
  rw [hinv]
  refine Complex.ext ?_ ?_ <;> simp [Complex.mul_re, Complex.mul_im]
  ring

/-- For any affine central charge `Z(y) = L y + c` on `EuclideanSpace ℂ (Fin n)` with `L`
`ℝ`-linear, the characteristic Hessian flow vector field is spatially constant and its integral
curves are straight lines `γ(t) = y₀ + t • v₀` preserving `wallPotential Z ϑ`. -/
theorem tropical_characteristicHF_straight_line
    (n : ℕ) (L : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] ℂ) (c : ℂ) (ϑ : ℝ)
    (y₀ : EuclideanSpace ℂ (Fin n)) :
    let Z : EuclideanSpace ℂ (Fin n) → ℂ := fun y ↦ L y + c
    let J : SmoothAlmostComplexStructure
        𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) :=
      canonicalComplexStructure (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))
    let v₀ : EuclideanSpace ℂ (Fin n) :=
      NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀ (characteristicHFVectorField J Z ϑ y₀)
    let γ : ℝ → EuclideanSpace ℂ (Fin n) := fun t ↦ y₀ + t • v₀
    (∀ y : EuclideanSpace ℂ (Fin n),
      NormedSpace.fromTangentSpace (𝕜 := ℝ) y (characteristicHFVectorField J Z ϑ y) = v₀) ∧
    (∀ t : ℝ, HasDerivAt γ
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t) (characteristicHFVectorField J Z ϑ (γ t))) t) ∧
    (∀ t : ℝ, wallPotential Z ϑ (γ t) = wallPotential Z ϑ y₀) := by
  intro Z J v₀ γ
  let F := EuclideanSpace ℂ (Fin n)
  let Lc : F →L[ℝ] ℂ := L.toContinuousLinearMap
  let Λ : F →L[ℝ] ℝ :=
    (Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (-Complex.I * (ϑ : ℂ))))).comp Lc
  let c₀ : ℝ := (Complex.exp (-Complex.I * (ϑ : ℂ)) * c).im
  have hwp_eq (y : F) : wallPotential Z ϑ y = Λ y + c₀ := by
    simp only [wallPotential_apply, rotatedCentralCharge_apply, Z, mul_add, Complex.add_im, Λ, c₀,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', Complex.imCLM_apply, Lc,
      LinearMap.coe_toContinuousLinearMap']
  have hderiv (y : F) (w : TangentSpace 𝓘(ℝ, F) y) :
      mvfderiv 𝓘(ℝ, F) (wallPotential Z ϑ) y w =
        Λ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y w) := by
    rw [TauCeti.mvfderiv_eq_fderiv_apply]
    have hfd : HasFDerivAt (wallPotential Z ϑ) Λ y := by
      have hfn : wallPotential Z ϑ = fun x ↦ Λ x + c₀ := funext hwp_eq
      rw [hfn]
      exact Λ.hasFDerivAt.add_const c₀
    rw [hfd.fderiv]
    rfl
  let g₀ : F := (InnerProductSpace.toDual ℝ F).symm Λ
  have hgrad (y : F) :
      NormedSpace.fromTangentSpace (𝕜 := ℝ) y
          (TauCeti.Manifold.mgradient 𝓘(ℝ, F) (wallPotential Z ϑ) y) = g₀ := by
    refine ext_inner_right ℝ fun w ↦ ?_
    let w' : TangentSpace 𝓘(ℝ, F) y := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w
    have hiso : w = NormedSpace.fromTangentSpace (𝕜 := ℝ) y w' := by
      simp [w']
    rw [hiso, ← TauCeti.Manifold.inner_tangentSpace_vectorSpace,
      TauCeti.Manifold.inner_mgradient, hderiv y w']
    simp only [w', ContinuousLinearEquiv.apply_symm_apply]
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := F)).symm
  have hchar (y : F) :
      NormedSpace.fromTangentSpace (𝕜 := ℝ) y (characteristicHFVectorField J Z ϑ y) =
        Complex.I • g₀ := by
    rw [characteristicHFVectorField_def, map_neg, fromTangentSpace_ofComplexManifold,
      hfVectorField_def, map_neg, hgrad y, smul_neg, neg_neg]
  have hconst : ∀ y : F,
      NormedSpace.fromTangentSpace (𝕜 := ℝ) y (characteristicHFVectorField J Z ϑ y) = v₀ := by
    intro y
    rw [hchar y, show v₀ = Complex.I • g₀ from hchar y₀]
  refine ⟨hconst, ?_, ?_⟩
  · intro t
    rw [hconst (γ t)]
    have hd : HasDerivAt (fun s : ℝ ↦ s • v₀) ((1 : ℝ) • v₀) t :=
      (hasDerivAt_id t).smul_const v₀
    simpa [γ] using hd.const_add y₀
  · intro t
    rw [hwp_eq (γ t), hwp_eq y₀]
    have hΛv : Λ v₀ = 0 := by
      have hv₀ : v₀ = Complex.I • g₀ := hchar y₀
      rw [hv₀]
      have hdual : ⟪g₀, Complex.I • g₀⟫ = Λ (Complex.I • g₀) :=
        InnerProductSpace.toDual_symm_apply
      rw [← hdual]
      exact euclidean_inner_I_self g₀
    simp [γ, map_add, map_smul, hΛv]

/-- Concrete non-vacuity witness for BPS wall geometry on `ℂ` with `Z = id`, `ϑ = 0`, and
`u = 1`: the canonical complex structure is Hermitian, `(1 : ℂ)` lies on the wall, and both
`V_SAF` and `V_HF` are nonzero. -/
theorem nonvacuity_kahler_wall :
    IsHermitianMetric (canonicalComplexStructure ℂ ℂ) ∧
    (1 : ℂ) ∈ marginalStabilityWall (id : ℂ → ℂ) 0 ∧
    safVectorField ℂ (id : ℂ → ℂ) (1 : ℂ) ≠ 0 ∧
    hfVectorField ℂ (id : ℂ → ℂ) 0 (1 : ℂ) ≠ 0 := by
  have hwall : (1 : ℂ) ∈ marginalStabilityWall (id : ℂ → ℂ) 0 :=
    ⟨one_ne_zero, 1, zero_lt_one, by simp⟩
  have hsaf : safVectorField ℂ (id : ℂ → ℂ) (1 : ℂ) ≠ 0 := by
    intro h0
    let e₁ : TangentSpace 𝓘(ℝ, ℂ) (1 : ℂ) :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : ℂ)).symm (1 : ℂ)
    have hinner : ⟪safVectorField ℂ (id : ℂ → ℂ) (1 : ℂ), e₁⟫ = 0 := by
      rw [h0, inner_zero_left]
    rw [safVectorField_def, inner_neg_left, TauCeti.Manifold.inner_mgradient,
      TauCeti.mvfderiv_eq_fderiv_apply] at hinner
    have hid : (fun x : ℂ ↦ ‖(id : ℂ → ℂ) x‖) = fun x : ℂ ↦ ‖x‖ := rfl
    have hfd : HasFDerivAt (fun x : ℂ ↦ ‖x‖) Complex.reCLM (1 : ℂ) := by
      simpa using hasFDerivAt_norm_ofReal_pos zero_lt_one
    rw [hid, hfd.fderiv] at hinner
    change -((1 : ℂ).re) = 0 at hinner
    norm_num at hinner
  have hhf : hfVectorField ℂ (id : ℂ → ℂ) 0 (1 : ℂ) ≠ 0 := by
    rw [hfVectorField_eq_complex_safVectorField isHermitianMetric_complexPlane
      mdifferentiableAt_id hwall]
    intro h0
    apply hsaf
    exact (canonicalComplexStructure ℂ ℂ).injective (1 : ℂ) (h0.trans (map_zero _).symm)
  exact ⟨isHermitianMetric_complexPlane, hwall, hsaf, hhf⟩

/-- Concrete Kähler-symplectic non-vacuity witness on `ℂ` with `ω₀ = stdPlaneKahlerForm`,
`Z = id`, `ϑ = 0`, and `u = 1`: `stdPlaneKahlerForm` is Kähler with respect to
`canonicalComplexStructure ℂ ℂ` and satisfies `ω₀(u, v) = ⟪I u, v⟫`, `(1 : ℂ)` lies on the wall,
and both `V_SAF` and `V_HF` are nonzero. -/
theorem nonvacuity_kahler_symplectic_wall :
    stdPlaneKahlerForm.IsKahler (canonicalComplexStructure ℂ ℂ) ∧
    (∀ (x : ℂ) (u v : TangentSpace 𝓘(ℝ, ℂ) x),
      stdPlaneKahlerForm.eval₂ x u v = ⟪canonicalComplexStructure ℂ ℂ x u, v⟫) ∧
    (1 : ℂ) ∈ marginalStabilityWall (id : ℂ → ℂ) 0 ∧
    safVectorField ℂ (id : ℂ → ℂ) (1 : ℂ) ≠ 0 ∧
    hfVectorField ℂ (id : ℂ → ℂ) 0 (1 : ℂ) ≠ 0 :=
  let ⟨_, hwall, hsaf, hhf⟩ := nonvacuity_kahler_wall
  ⟨stdPlaneKahlerForm_isKahler, stdPlaneKahlerForm_eval₂, hwall, hsaf, hhf⟩

end AppendixAAndTropical

end

end Papers.arxiv_2606_29190
