module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Graf, Ioannis G. Kevrekidis, Alex
   Townsend, "Blow-up Parameter Landscapes for Polynomial Dynamical Systems", arXiv:2607.14269
   (v1), https://arxiv.org/abs/2607.14269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14269.Basic
public import Papers.arxiv_2607_14269.BlowupExistence
public import Papers.arxiv_2607_14269.PlanarNoBlowup
public import Papers.arxiv_2607_14269.TmaxCriterion

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Closedness of Discriminant Loci and Parameter-Space Persistence

Closedness of `X_A, X_R, X_S, X_D, X_P`, Implicit Function Theorem persistence and finiteness of
equilibria at infinity off `X_A`, and connected-component structural stability of finite-time
blow-up for Graf, Kevrekidis, and Townsend, *Blow-up Parameter Landscapes for Polynomial Dynamical
Systems* (`arXiv:2607.14269v1`).

## Main declarations

* `contDiff_param_*`: joint `C^∞` smoothness in `(λ, z)` of `fₙ`, `g̃`, `μ_⊥`, and `J_z g̃`.
* `isClosed_algDiscriminant`, `isClosed_radDiscriminant`, `isClosed_posDiscriminant`,
  `isClosed_degDiscriminant`, `isClosed_stabDiscriminant`: closedness of all five loci.
* `equilibriaAtInf`, `inner_infTangentialField_self`,
  `exists_smooth_eqAtInf_branch_of_not_mem_algDiscriminant`,
  `finite_equilibriaAtInf_of_not_mem_algDiscriminant`: local IFT continuation and finiteness.
* `ncard_equilibriaAtInf_eq_of_isPreconnected`, `exists_equilibriumAtInf_iff_of_isPreconnected`,
  `exists_neg_radialEigenvalue_iff_of_isPreconnected`,
  `exists_posOrthant_neg_radialEigenvalue_iff_of_isPreconnected`, `HasDirectionalBlowup`,
  `SystemHasDirectionalBlowup`, `systemHasDirectionalBlowup_iff_of_isPreconnected`,
  `systemHasBlowup_iff_of_isPreconnected`,
  `systemHasPositiveOrthantBlowup_iff_of_isPreconnected`: persistence on connected cells.

## Source correspondence

* `BlowupLandscapesarxiv.tex`: `sec:intro` (`139`), `sec:disc` (`255–288`),
  `sec:discbound` (`658–789`), and `subsec:decompproof` (`842–847`, `909`).
-/

public section

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2607_14269

/-! ### 1. Joint Smoothness in `(λ, z)` of `fₙ`, `g̃`, `μ_⊥`, and `J_z g̃` -/

section JointSmoothness

private def stateWeight (d m : ℕ) : Fin d ⊕ Fin m → ℕ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)

private noncomputable def stateHomogPart {d m : ℕ} (n : ℕ)
    (p : MvPolynomial (Fin d ⊕ Fin m) ℝ) : MvPolynomial (Fin d ⊕ Fin m) ℝ :=
  MvPolynomial.weightedHomogeneousComponent (stateWeight d m) n p

private lemma isHomogeneous_eval₂_monomial {d m : ℕ} (lam : Fin m → ℝ)
    (s : (Fin d ⊕ Fin m) →₀ ℕ) (c : ℝ) :
    (MvPolynomial.eval₂ MvPolynomial.C
      (Sum.elim MvPolynomial.X fun j ↦ MvPolynomial.C (lam j))
      (MvPolynomial.monomial s c)).IsHomogeneous (Finsupp.weight (stateWeight d m) s) := by
  let g : Fin d ⊕ Fin m → MvPolynomial (Fin d) ℝ :=
    Sum.elim MvPolynomial.X fun j ↦ MvPolynomial.C (lam j)
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  refine (MvPolynomial.IsHomogeneous.prod s.support (fun k ↦ g k ^ s k)
    (fun k ↦ s k • stateWeight d m k) fun k _ ↦ ?_).C_mul c
  rcases k with i | j
  · simpa [g, stateWeight] using (MvPolynomial.isHomogeneous_X ℝ i).pow (s (Sum.inl i))
  · dsimp [g, stateWeight]; rw [← map_pow]; exact MvPolynomial.isHomogeneous_C (Fin d) _

private lemma homogeneousComponent_specializeParam {d m : ℕ} (F : ParamPolyField d m)
    (lam : Fin m → ℝ) (n : ℕ) (i : Fin d) :
    MvPolynomial.homogeneousComponent n (specializeParam F lam i) =
      specializeParam (fun j ↦ stateHomogPart n (F j)) lam i := by
  rw [specializeParam_apply, specializeParam_apply]
  induction (F i) using MvPolynomial.induction_on' with
  | monomial s c =>
      have hs := MvPolynomial.isWeightedHomogeneous_monomial (stateWeight d m) s c rfl
      have hhom := isHomogeneous_eval₂_monomial lam s c
      by_cases hdeg : Finsupp.weight (stateWeight d m) s = n
      · rw [show stateHomogPart n (MvPolynomial.monomial s c) = MvPolynomial.monomial s c from
          hdeg ▸ hs.weightedHomogeneousComponent_same]
        exact MvPolynomial.homogeneousComponent_eq_self (hdeg ▸ hhom)
      · rw [show stateHomogPart n (MvPolynomial.monomial s c) = 0 from
          hs.weightedHomogeneousComponent_ne n (Ne.symm hdeg), MvPolynomial.eval₂_zero]
        exact MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_ne n hhom
          (Ne.symm hdeg)
  | add p q hp hq =>
      simp only [stateHomogPart] at hp hq ⊢; simp only [MvPolynomial.eval₂_add, map_add, hp, hq]

private lemma contDiff_param_mvPolynomialEval {d m : ℕ}
    (q : MvPolynomial (Fin d ⊕ Fin m) ℝ) {k : ℕ∞ω} :
    ContDiff ℝ k (fun p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) ↦
      MvPolynomial.eval (Sum.elim (fun j ↦ p.2 j) p.1) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p₁ p₂ hp₁ hp₂ => simpa only [map_add] using hp₁.add hp₂
  | mul_X p₁ s hp₁ =>
      have hcoord : ContDiff ℝ k (fun p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) ↦
          Sum.elim (fun j ↦ p.2 j) p.1 s) := by
        rcases s with j | j
        · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
            ((EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap.comp
              (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (EuclideanSpace ℝ (Fin d))))).contDiff
        · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).comp
            (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (EuclideanSpace ℝ (Fin d)))).contDiff
      simpa only [map_mul, MvPolynomial.eval_X] using hp₁.mul hcoord

/-- Joint `C^∞` smoothness of `(λ, z) ↦ fₙ(z, λ)`. -/
theorem contDiff_param_homogTerm {d m : ℕ} (F : ParamPolyField d m) (n : ℕ) {k : ℕ∞ω} :
    ContDiff ℝ k (fun p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) ↦
      evalPolyField (homogTerm (specializeParam F p.1) n) p.2) := by
  rw [show (fun p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) ↦
      evalPolyField (homogTerm (specializeParam F p.1) n) p.2) =
      fun p ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm
        (fun i ↦ MvPolynomial.eval (Sum.elim (fun j ↦ p.2 j) p.1) (stateHomogPart n (F i))) from by
    ext p i; simp only [evalPolyField_apply, homogTerm_apply, homogeneousComponent_specializeParam,
      eval_specializeParam]; rfl]
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.contDiff.comp ?_
  rw [contDiff_pi]; exact fun i ↦ contDiff_param_mvPolynomialEval (stateHomogPart n (F i))

/-- Joint `C^∞` smoothness of `(λ, z) ↦ g̃(z, λ)`. -/
theorem contDiff_param_infTangentialField {d m : ℕ} (F : ParamPolyField d m) (n : ℕ) {k : ℕ∞ω} :
    ContDiff ℝ k (fun p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) ↦
      infTangentialField (specializeParam F p.1) n p.2) := by
  rw [show (fun p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) ↦
      infTangentialField (specializeParam F p.1) n p.2) =
      fun p ↦ evalPolyField (homogTerm (specializeParam F p.1) n) p.2 -
        ⟪p.2, evalPolyField (homogTerm (specializeParam F p.1) n) p.2⟫ • p.2 from by
    ext p; simp [infTangentialField_apply, ODE.sphereProject_apply]]
  exact (contDiff_param_homogTerm F n).sub
    ((contDiff_snd.inner ℝ (contDiff_param_homogTerm F n)).smul contDiff_snd)

/-- Joint `C^∞` smoothness of `(λ, z) ↦ μ_⊥(z, λ)`. -/
theorem contDiff_param_radialEigenvalue {d m : ℕ} (F : ParamPolyField d m) (n : ℕ) {k : ℕ∞ω} :
    ContDiff ℝ k (fun p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) ↦
      radialEigenvalue (specializeParam F p.1) n p.2) := by
  rw [show (fun p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) ↦
      radialEigenvalue (specializeParam F p.1) n p.2) =
      fun p ↦ -⟪p.2, evalPolyField (homogTerm (specializeParam F p.1) n) p.2⟫ from by
    ext p; exact radialEigenvalue_apply (specializeParam F p.1) n p.2]
  exact (contDiff_snd.inner ℝ (contDiff_param_homogTerm F n)).neg

private lemma fderiv_infTangentialField_eq_comp_inr {d m : ℕ} (F : ParamPolyField d m) (n : ℕ)
    (lam : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (infTangentialField (specializeParam F lam) n) z =
      (fderiv ℝ (fun p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) ↦
        infTangentialField (specializeParam F p.1) n p.2) (lam, z)).comp
        (ContinuousLinearMap.inr ℝ (Fin m → ℝ) (EuclideanSpace ℝ (Fin d))) :=
  ((((contDiff_param_infTangentialField F n (k := 1)).differentiable
    one_ne_zero _).hasFDerivAt).comp z ((hasFDerivAt_const lam z).prodMk (hasFDerivAt_id z))).fderiv

/-- Joint `C^∞` smoothness of `(λ, z) ↦ J_z g̃(z, λ)`. -/
theorem contDiff_param_fderiv_infTangentialField {d m : ℕ} (F : ParamPolyField d m) (n : ℕ)
    {k : ℕ∞ω} :
    ContDiff ℝ k (fun p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (infTangentialField (specializeParam F p.1) n) p.2) := by
  let G : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ infTangentialField (specializeParam F p.1) n p.2
  let R := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
    ((Fin m → ℝ) × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).flip
    (ContinuousLinearMap.inr ℝ (Fin m → ℝ) (EuclideanSpace ℝ (Fin d)))
  rw [show (fun p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (infTangentialField (specializeParam F p.1) n) p.2) = fun p ↦ R (fderiv ℝ G p) from
    funext fun p ↦ fderiv_infTangentialField_eq_comp_inr F n p.1 p.2]
  exact R.contDiff.comp
    (contDiff_succ_iff_fderiv.mp ((contDiff_param_infTangentialField F n).of_le le_top)).2.2

end JointSmoothness

/-! ### 2. Closedness of All Five Discriminant Loci -/

section Closedness

private noncomputable def jacobianMatrix {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (L (EuclideanSpace.single j (1 : ℝ))) i

private lemma continuous_jacobianMatrix_entry {d m : ℕ} (F : ParamPolyField d m) (n : ℕ)
    (i j : Fin d) :
    Continuous (fun p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) ↦
      jacobianMatrix (fderiv ℝ (infTangentialField (specializeParam F p.1) n) p.2) i j) :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
    ((contDiff_param_fderiv_infTangentialField F n (k := 0)).continuous.clm_apply continuous_const)

private lemma det_fderiv_eq_jacobianMatrix_det {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (jacobianMatrix L).det := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis]
  refine congr_arg Matrix.det ?_; ext i j; rw [LinearMap.toMatrix_apply]
  have hbj : b.toBasis j = EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [b, EuclideanSpace.basisFun_apply]
  simp [jacobianMatrix, hbj]; rfl

private lemma continuous_det_param_fderiv {d m : ℕ} (F : ParamPolyField d m) (n : ℕ) :
    Continuous (fun p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) ↦
      LinearMap.det (fderiv ℝ (infTangentialField (specializeParam F p.1) n) p.2 :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) := by
  simp_rw [det_fderiv_eq_jacobianMatrix_det]
  exact Continuous.matrix_det (continuous_matrix fun i j ↦ continuous_jacobianMatrix_entry F n i j)

private lemma isClosed_sphere_exists_eqAtInf {d m : ℕ} (F : ParamPolyField d m) (n : ℕ)
    {P : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ) → Prop}
    (hP_cl : IsClosed {q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (Fin m → ℝ) |
      P q.1.1 q.2}) :
    IsClosed {lam : Fin m → ℝ | ∃ z : EuclideanSpace ℝ (Fin d),
      IsEquilibriumAtInf (specializeParam F lam) n z ∧ P z lam} := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let Z : Set (S × (Fin m → ℝ)) :=
    {q | infTangentialField (specializeParam F q.2) n q.1.1 = 0 ∧ P q.1.1 q.2}
  have hcont1 : Continuous (fun q : S × (Fin m → ℝ) ↦
      infTangentialField (specializeParam F q.2) n q.1.1) :=
    (contDiff_param_infTangentialField F n (k := 0)).continuous.comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  rw [show {lam : Fin m → ℝ | ∃ z : EuclideanSpace ℝ (Fin d),
      IsEquilibriumAtInf (specializeParam F lam) n z ∧ P z lam} = Prod.snd '' Z by
    ext lam; constructor
    · rintro ⟨z, hz, hPz⟩; have hz' := (isEquilibriumAtInf_iff _ _ _).mp hz
      exact ⟨(⟨z, mem_sphere_zero_iff_norm.mpr hz'.1⟩, lam), ⟨hz'.2, hPz⟩, rfl⟩
    · rintro ⟨⟨⟨z, hz⟩, _⟩, ⟨hinf, hPz⟩, rfl⟩
      exact ⟨z, (isEquilibriumAtInf_iff _ _ _).mpr ⟨mem_sphere_zero_iff_norm.mp hz, hinf⟩, hPz⟩]
  exact isClosedMap_snd_of_compactSpace Z ((isClosed_singleton.preimage hcont1).inter hP_cl)

/-- The algebraic discriminant locus `X_A` is closed (`BlowupLandscapesarxiv.tex:677`). -/
theorem isClosed_algDiscriminant {d m : ℕ} (F : ParamPolyField d m) (n : ℕ) :
    IsClosed (algDiscriminant F n) := by
  rw [show algDiscriminant F n = {lam | ∃ z : EuclideanSpace ℝ (Fin d),
      IsEquilibriumAtInf (specializeParam F lam) n z ∧
        LinearMap.det (fderiv ℝ (infTangentialField (specializeParam F lam) n) z :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 0}
    from Set.ext fun _ ↦ mem_algDiscriminant_iff]
  exact isClosed_sphere_exists_eqAtInf F n (isClosed_singleton.preimage
    ((continuous_det_param_fderiv F n).comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))))

/-- The radial discriminant locus `X_R` is closed (`BlowupLandscapesarxiv.tex:720`). -/
theorem isClosed_radDiscriminant {d m : ℕ} (F : ParamPolyField d m) (n : ℕ) :
    IsClosed (radDiscriminant F n) := by
  rw [show radDiscriminant F n = {lam | ∃ z : EuclideanSpace ℝ (Fin d),
      IsEquilibriumAtInf (specializeParam F lam) n z ∧
        radialEigenvalue (specializeParam F lam) n z = 0}
    from Set.ext fun _ ↦ mem_radDiscriminant_iff]
  exact isClosed_sphere_exists_eqAtInf F n (isClosed_singleton.preimage
    ((contDiff_param_radialEigenvalue F n (k := 0)).continuous.comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))))

/-- The positive discriminant locus `X_P` is closed (`BlowupLandscapesarxiv.tex:787`). -/
theorem isClosed_posDiscriminant {d m : ℕ} (F : ParamPolyField d m) (n : ℕ) :
    IsClosed (posDiscriminant F n) := by
  rw [show posDiscriminant F n = {lam | ∃ z : EuclideanSpace ℝ (Fin d),
      IsEquilibriumAtInf (specializeParam F lam) n z ∧ ∃ i : Fin d, z i = 0}
    from Set.ext fun _ ↦ mem_posDiscriminant_iff]
  refine isClosed_sphere_exists_eqAtInf F n ?_
  rw [show {q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (Fin m → ℝ) |
      ∃ i : Fin d, q.1.1 i = 0} =
      ⋃ i : Fin d, {q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (Fin m → ℝ) |
        q.1.1 i = 0} by ext q; simp]
  exact isClosed_iUnion_of_finite fun i ↦ isClosed_singleton.preimage
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
      (continuous_subtype_val.comp continuous_fst))

/-- The degree discriminant locus `X_D` is closed (`BlowupLandscapesarxiv.tex:770`). -/
theorem isClosed_degDiscriminant {d m : ℕ} (F : ParamPolyField d m) (n : ℕ) :
    IsClosed (degDiscriminant F n) := by
  rw [show degDiscriminant F n = ⋂ z : EuclideanSpace ℝ (Fin d),
      (fun lam ↦ evalPolyField (homogTerm (specializeParam F lam) n) z) ⁻¹' {0}
    by ext lam; simp [mem_degDiscriminant_iff]]
  exact isClosed_iInter fun z ↦ isClosed_singleton.preimage
    ((contDiff_param_homogTerm F n (k := 0)).continuous.comp
      (continuous_id.prodMk continuous_const))

private lemma aeval_charpoly_eq_det_scalar_sub {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (μ : ℂ) :
    Polynomial.aeval μ M.charpoly = (Matrix.scalar (Fin d) μ - M.map (algebraMap ℝ ℂ)).det := by
  let φ : Polynomial ℝ →+* ℂ := (Polynomial.aeval μ).toRingHom
  change φ M.charpoly = _; rw [Matrix.charpoly, RingHom.map_det]; congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.scalar_apply]
  by_cases hij : i = j <;> simp [φ, hij]

private lemma norm_le_sum_abs_of_aeval_charpoly_eq_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {μ : ℂ} (hμ : Polynomial.aeval μ M.charpoly = 0) :
    ‖μ‖ ≤ ∑ i : Fin d, ∑ j : Fin d, |M i j| := by
  let A : Matrix (Fin d) (Fin d) ℂ := Matrix.scalar (Fin d) μ - M.map (algebraMap ℝ ℂ)
  have hdet : LinearMap.det (Matrix.toLin' A) = 0 := by
    rw [LinearMap.det_toLin', ← aeval_charpoly_eq_det_scalar_sub]; exact hμ
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot] at hdet
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdet
  have hv_mul : Matrix.mulVec A v = 0 := by
    simpa [LinearMap.mem_ker, Matrix.toLin'_apply] using hv_ker
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, v i₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hv_ne (funext h0)
  obtain ⟨i, -, hi_max⟩ := Finset.exists_max_image Finset.univ (fun k ↦ ‖v k‖)
    ⟨i₀, Finset.mem_univ _⟩
  have hrow : μ * v i = ∑ j : Fin d, (M i j : ℂ) * v j := by
    have hi := congr_fun hv_mul i
    simp only [A, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.map_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, sub_eq_zero] at hi
    simpa [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ] using hi
  have hnorm_row : ‖μ‖ * ‖v i‖ ≤ (∑ j : Fin d, |M i j|) * ‖v i‖ := calc
    ‖μ‖ * ‖v i‖ = ‖μ * v i‖ := (norm_mul μ (v i)).symm
    _ = ‖∑ j : Fin d, (M i j : ℂ) * v j‖ := by rw [hrow]
    _ ≤ ∑ j : Fin d, ‖(M i j : ℂ) * v j‖ := norm_sum_le _ _
    _ = ∑ j : Fin d, |M i j| * ‖v j‖ := Finset.sum_congr rfl fun j _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin d, |M i j| * ‖v i‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hi_max j (Finset.mem_univ _)) (abs_nonneg _)
    _ = (∑ j : Fin d, |M i j|) * ‖v i‖ := (Finset.sum_mul _ _ _).symm
  exact (le_of_mul_le_mul_right hnorm_row
      (lt_of_lt_of_le (norm_pos_iff.mpr hi₀) (hi_max i₀ (Finset.mem_univ _)))).trans
    (Finset.single_le_sum (f := fun a ↦ ∑ j : Fin d, |M a j|)
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _) (Finset.mem_univ i))

private lemma continuous_finset_sum' {α ι M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The stability discriminant locus `X_S` is closed (`BlowupLandscapesarxiv.tex:732`). -/
theorem isClosed_stabDiscriminant {d m : ℕ} (F : ParamPolyField d m) (n : ℕ) :
    IsClosed (stabDiscriminant F n) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro lam₀ hlam₀
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let normSum : EuclideanSpace ℝ (Fin d) × (Fin m → ℝ) → ℝ := fun q ↦ ∑ i : Fin d, ∑ j : Fin d,
    |jacobianMatrix (fderiv ℝ (infTangentialField (specializeParam F q.2) n) q.1) i j|
  have hnormSum_cont : Continuous normSum := continuous_finset_sum' _ fun i _ ↦
    continuous_finset_sum' _ fun j _ ↦
      ((continuous_jacobianMatrix_entry F n i j).comp (continuous_snd.prodMk continuous_fst)).abs
  obtain ⟨B, hB⟩ := ((isCompact_sphere _ _).prod
    (isCompact_closedBall lam₀ 1)).exists_bound_of_continuousOn hnormSum_cont.continuousOn
  have : CompactSpace (Icc (-B) B) := isCompact_iff_compactSpace.mp isCompact_Icc
  let P := S × Icc (-B) B
  let M (q : P × (Fin m → ℝ)) :=
    jacobianMatrix (fderiv ℝ (infTangentialField (specializeParam F q.2) n) q.1.1.1)
  let Z : Set (P × (Fin m → ℝ)) :=
    {q | infTangentialField (specializeParam F q.2) n q.1.1.1 = 0 ∧
      (Matrix.scalar (Fin d) (Complex.I * (q.1.2.1 : ℂ)) - (M q).map (algebraMap ℝ ℂ)).det = 0}
  have hcont1 : Continuous (fun q : P × (Fin m → ℝ) ↦
      infTangentialField (specializeParam F q.2) n q.1.1.1) :=
    (contDiff_param_infTangentialField F n (k := 0)).continuous.comp
      (continuous_snd.prodMk (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))
  have hcont2 : Continuous (fun q : P × (Fin m → ℝ) ↦
      (Matrix.scalar (Fin d) (Complex.I * (q.1.2.1 : ℂ)) - (M q).map (algebraMap ℝ ℂ)).det) := by
    refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
    have hM (a b : Fin d) : Continuous (fun r : P × (Fin m → ℝ) ↦ (M r a b : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_jacobianMatrix_entry F n a b).comp
        (continuous_snd.prodMk (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))))
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply]
    split_ifs with hij
    · subst hij
      exact (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).sub (hM i i)
    · exact (hM i j).neg.congr fun _ ↦ by simp
  let D : Set (Fin m → ℝ) := Prod.snd '' Z
  have hD_cl : IsClosed D := isClosedMap_snd_of_compactSpace Z
    ((isClosed_singleton.preimage hcont1).inter (isClosed_singleton.preimage hcont2))
  have hD_sub : D ⊆ stabDiscriminant F n := by
    rintro lam ⟨⟨⟨⟨z, hz⟩, ⟨w, _⟩⟩, _⟩, ⟨hinf, hw⟩, rfl⟩
    refine mem_stabDiscriminant_iff.mpr ⟨z, (isEquilibriumAtInf_iff _ _ _).mpr
      ⟨mem_sphere_zero_iff_norm.mp hz, hinf⟩, Complex.I * (w : ℂ), ?_, by simp⟩
    rwa [charpoly_fderiv_eq_matrix_charpoly, aeval_charpoly_eq_det_scalar_sub]
  refine Filter.mem_of_superset (Filter.inter_mem (Metric.ball_mem_nhds lam₀ one_pos)
    (hD_cl.isOpen_compl.mem_nhds fun h ↦ hlam₀ (hD_sub h))) fun lam hlam hstab ↦ hlam.2 ?_
  rcases mem_stabDiscriminant_iff.mp hstab with ⟨z, hz, μ, hμ, hre⟩
  rw [show μ = Complex.I * (μ.im : ℂ) by apply Complex.ext <;> simp [hre]] at hμ
  have hbd := norm_le_sum_abs_of_aeval_charpoly_eq_zero _
    (charpoly_fderiv_eq_matrix_charpoly _ z ▸ hμ)
  have hnorm_eq : ‖Complex.I * (μ.im : ℂ)‖ = |μ.im| := by simp [Real.norm_eq_abs]
  have hz_sph : z ∈ S := mem_sphere_zero_iff_norm.mpr ((isEquilibriumAtInf_iff _ _ _).mp hz).1
  have hB_q : normSum (z, lam) ≤ B :=
    (le_abs_self _).trans (hB (z, lam) ⟨hz_sph, Metric.ball_subset_closedBall hlam.1⟩)
  refine ⟨(⟨⟨z, hz_sph⟩, ⟨μ.im, abs_le.mp ((hnorm_eq ▸ hbd).trans hB_q)⟩⟩, lam),
    ⟨((isEquilibriumAtInf_iff _ _ _).mp hz).2, ?_⟩, rfl⟩
  rw [← aeval_charpoly_eq_det_scalar_sub]; dsimp only [M, jacobianMatrix]
  rw [charpoly_fderiv_eq_matrix_charpoly] at hμ; exact hμ

end Closedness

/-! ### 3. Implicit Function Theorem Persistence and Finiteness off `X_A` -/

section ImplicitFunctionPersistence

/-- The set of equilibria at infinity `{z ∈ ℝ^d | IsEquilibriumAtInf f n z}` on `S^{d-1}`. -/
def equilibriaAtInf {d : ℕ} (f : PolyField d) (n : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | IsEquilibriumAtInf f n z}

theorem equilibriaAtInf_def {d : ℕ} (f : PolyField d) (n : ℕ) :
    equilibriaAtInf f n = {z | IsEquilibriumAtInf f n z} := (rfl)

@[simp]
theorem mem_equilibriaAtInf_iff {d : ℕ} {f : PolyField d} {n : ℕ}
    {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ equilibriaAtInf f n ↔ IsEquilibriumAtInf f n z := Iff.rfl

/-- Radial projection identity `⟪z, g̃(z)⟫ = -(1 - ‖z‖ ^ 2) * μ_⊥(z)`. In particular, wherever
`μ_⊥(z) ≠ 0`, `g̃(z) = 0` automatically forces `‖z‖ = 1`. -/
theorem inner_infTangentialField_self {d : ℕ} (f : PolyField d) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ⟪z, infTangentialField f n z⟫ = -(1 - ‖z‖ ^ 2) * radialEigenvalue f n z := by
  rw [infTangentialField_apply, ODE.sphereProject_apply, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, radialEigenvalue_apply]; ring

private lemma isInvertible_of_det_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [T2Space E] (L : E →L[ℝ] E)
    (hdet : LinearMap.det (L : E →ₗ[ℝ] E) ≠ 0) : L.IsInvertible := by
  have hinj : Function.Injective (L : E →ₗ[ℝ] E) := LinearMap.ker_eq_bot.mp
    (not_not.mp fun hne ↦ hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne))
  exact ⟨(LinearEquiv.ofBijective (L : E →ₗ[ℝ] E)
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv, by ext; rfl⟩

private lemma eventually_strict_sign_iff {α : Type*} [TopologicalSpace α] {f : α → ℝ} {x₀ : α}
    (hf : ContinuousAt f x₀) (h0 : f x₀ ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, (f x < 0 ↔ f x₀ < 0) ∧ (0 < f x ↔ 0 < f x₀) := by
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · exact (hf.eventually (gt_mem_nhds hneg)).mono fun x hx ↦
      ⟨⟨fun _ ↦ hneg, fun _ ↦ hx⟩, ⟨fun h ↦ (lt_asymm hx h).elim, fun h ↦ (lt_asymm hneg h).elim⟩⟩
  · exact (hf.eventually (lt_mem_nhds hpos)).mono fun x hx ↦
      ⟨⟨fun h ↦ (lt_asymm h hx).elim, fun h ↦ (lt_asymm h hpos).elim⟩, ⟨fun _ ↦ hpos, fun _ ↦ hx⟩⟩

/-- **Local `C^∞` continuation of equilibria at infinity off `X_A`**: if `λ₀ ∉ X_A` and `e₀` is an
equilibrium at infinity at `λ₀`, then there is a locally unique `C^∞` branch `ψ(λ)` through
`ψ(λ₀) = e₀` preserving the strict sign of `μ_⊥` and, off `X_P`, coordinate signs. -/
theorem exists_smooth_eqAtInf_branch_of_not_mem_algDiscriminant {d m : ℕ}
    (F : ParamPolyField d m) (n : ℕ) {lam₀ : Fin m → ℝ} (hlam₀ : lam₀ ∉ algDiscriminant F n)
    {e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : IsEquilibriumAtInf (specializeParam F lam₀) n e₀) :
    ∃ (ψ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin d)) (r : ℝ) (U : Set (Fin m → ℝ)),
      0 < r ∧ U ∈ 𝓝 lam₀ ∧ ψ lam₀ = e₀ ∧ ContDiffAt ℝ ∞ ψ lam₀ ∧
      (∀ lam ∈ U, ψ lam ∈ Metric.ball e₀ r) ∧
      (∀ lam ∈ U, ∀ z ∈ Metric.ball e₀ r,
        IsEquilibriumAtInf (specializeParam F lam) n z ↔ z = ψ lam) ∧
      (∀ lam ∈ U,
        (radialEigenvalue (specializeParam F lam) n (ψ lam) < 0 ↔
          radialEigenvalue (specializeParam F lam₀) n e₀ < 0) ∧
        (0 < radialEigenvalue (specializeParam F lam) n (ψ lam) ↔
          0 < radialEigenvalue (specializeParam F lam₀) n e₀)) ∧
      (lam₀ ∉ posDiscriminant F n →
        ∀ lam ∈ U, ∀ i : Fin d, 0 < ψ lam i ↔ 0 < e₀ i) := by
  let G : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ infTangentialField (specializeParam F p.1) n p.2
  have hG : ContDiffAt ℝ ∞ G (lam₀, e₀) := (contDiff_param_infTangentialField F n).contDiffAt
  have hdet : LinearMap.det (fderiv ℝ (infTangentialField (specializeParam F lam₀) n) e₀ :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 :=
    fun h0 ↦ hlam₀ (mem_algDiscriminant_iff.mpr ⟨e₀, he₀, h0⟩)
  have hinv : (fderiv ℝ G (lam₀, e₀) ∘L
      ContinuousLinearMap.inr ℝ (Fin m → ℝ) (EuclideanSpace ℝ (Fin d))).IsInvertible := by
    rw [← fderiv_infTangentialField_eq_comp_inr F n lam₀ e₀]
    exact isInvertible_of_det_ne_zero _ hdet
  let ψ := hG.implicitFunction (by simp) hinv
  have hψ0 : ψ lam₀ = e₀ := hG.implicitFunction_apply_self (by simp) hinv
  have hψ_cd : ContDiffAt ℝ ∞ ψ lam₀ := hG.contDiffAt_implicitFunction (by simp) hinv
  have hψ_cont := hψ_cd.continuousAt
  have hG0 : G (lam₀, e₀) = 0 := ((isEquilibriumAtInf_iff _ _ _).mp he₀).2
  have hμ₀_ne : radialEigenvalue (specializeParam F lam₀) n e₀ ≠ 0 := fun hμ ↦
    hdet (det_fderiv_infTangentialField_eq_zero_of_radialEigenvalue_zero he₀ hμ)
  have hev_iff := hG.eventually_apply_eq_iff_implicitFunction (by simp) hinv
  rw [hG0, nhds_prod_eq] at hev_iff
  obtain ⟨U₁, hU₁, B₁, hB₁, hUB⟩ := Filter.eventually_prod_iff.mp hev_iff
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hB₁
  have hev_eq := hG.eventually_apply_implicitFunction (by simp) hinv; rw [hG0] at hev_eq
  have hev_uniq : ∀ᶠ lam in 𝓝 lam₀, ∀ z ∈ Metric.ball e₀ r, G (lam, z) = 0 ↔ z = ψ lam := by
    filter_upwards [hU₁] with lam hlam z hz; exact (hUB hlam (hr_sub hz)).trans eq_comm
  have hev_ball : ∀ᶠ lam in 𝓝 lam₀, ψ lam ∈ Metric.ball e₀ r :=
    hψ_cont.tendsto (by rw [hψ0]; exact Metric.ball_mem_nhds e₀ hr_pos)
  have hev_μ := eventually_strict_sign_iff
    ((contDiff_param_radialEigenvalue F n (k := 0)).continuous.continuousAt.comp
      (continuousAt_id.prodMk hψ_cont)) (by simpa [hψ0] using hμ₀_ne)
  have hev_pos : ∀ᶠ lam in 𝓝 lam₀,
      lam₀ ∉ posDiscriminant F n → ∀ i : Fin d, 0 < ψ lam i ↔ 0 < e₀ i := by
    by_cases hnoP : lam₀ ∉ posDiscriminant F n
    · refine (Filter.eventually_all.mpr fun i ↦ ?_).mono fun lam hlam _ ↦ hlam
      have hci := (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).continuousAt.comp hψ_cont
      have hi0 : e₀ i ≠ 0 := fun hi ↦ hnoP (mem_posDiscriminant_iff.mpr ⟨e₀, he₀, i, hi⟩)
      exact (eventually_strict_sign_iff hci (by simpa [hψ0] using hi0)).mono fun _ h ↦ by
        simpa [hψ0] using h.2
    · exact Eventually.of_forall fun _ h ↦ (hnoP h).elim
  obtain ⟨U, hU_mem, hU⟩ := Filter.eventually_iff_exists_mem.mp
    (hev_uniq.and (hev_eq.and (hev_ball.and (hev_μ.and hev_pos))))
  refine ⟨ψ, r, U, hr_pos, hU_mem, hψ0, hψ_cd, fun lam hlam ↦ (hU lam hlam).2.2.1,
    fun lam hlam z hz ↦ ?_, fun lam hlam ↦ by simpa [hψ0] using (hU lam hlam).2.2.2.1,
    fun hnoP lam hlam i ↦ (hU lam hlam).2.2.2.2 hnoP i⟩
  refine ⟨fun hzeq ↦ ((hU lam hlam).1 z hz).mp ((isEquilibriumAtInf_iff _ _ _).mp hzeq).2, ?_⟩
  rintro rfl; have hlam' := hU lam hlam
  refine (isEquilibriumAtInf_iff _ _ _).mpr ⟨?_, hlam'.2.1⟩
  have hinner := inner_infTangentialField_self (specializeParam F lam) n (ψ lam)
  rw [show infTangentialField (specializeParam F lam) n (ψ lam) = 0 from hlam'.2.1,
    inner_zero_right] at hinner
  have hsign := hlam'.2.2.2.1; dsimp only [Function.comp_def, id_eq] at hsign; rw [hψ0] at hsign
  have hμ_ne : radialEigenvalue (specializeParam F lam) n (ψ lam) ≠ 0 :=
    (lt_or_gt_of_ne hμ₀_ne).elim (fun h ↦ (hsign.1.mpr h).ne) fun h ↦ (hsign.2.mpr h).ne'
  nlinarith [norm_nonneg (ψ lam), (mul_eq_zero.mp hinner.symm).resolve_right hμ_ne]

/-- Off the algebraic discriminant locus `X_A`, the set of equilibria at infinity is finite
(`BlowupLandscapesarxiv.tex:268`). -/
theorem finite_equilibriaAtInf_of_not_mem_algDiscriminant {d m : ℕ} (F : ParamPolyField d m)
    (n : ℕ) {lam : Fin m → ℝ} (hlam : lam ∉ algDiscriminant F n) :
    (equilibriaAtInf (specializeParam F lam) n).Finite := by
  let S := equilibriaAtInf (specializeParam F lam) n
  have hS_cl : IsClosed S := by
    rw [show S = Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∩
        (infTangentialField (specializeParam F lam) n) ⁻¹' {0}
      by ext z; simp [S, isEquilibriumAtInf_iff]]
    exact isClosed_sphere.inter (isClosed_singleton.preimage
      (contDiff_infTangentialField (specializeParam F lam) n (k := 0)).continuous)
  have hS_comp : IsCompact S := (isCompact_sphere _ _).of_isClosed_subset hS_cl fun z hz ↦
    mem_sphere_zero_iff_norm.mpr ((isEquilibriumAtInf_iff _ _ _).mp hz).1
  classical
  have hrad : ∀ e : EuclideanSpace ℝ (Fin d),
      ∃ r > 0, e ∈ S → ∀ z ∈ Metric.ball e r, z ∈ S → z = e := fun e ↦ by
    by_cases he : e ∈ S
    · obtain ⟨_, r, U, hr, hU_mem, hψ0, _, _, huniq, _, _⟩ :=
        exists_smooth_eqAtInf_branch_of_not_mem_algDiscriminant F n hlam he
      exact ⟨r, hr, fun _ z hz hzx ↦ by
        simpa [hψ0] using (huniq lam (mem_of_mem_nhds hU_mem) z hz).mp hzx⟩
    · exact ⟨1, one_pos, fun h ↦ (he h).elim⟩
  choose r hr_pos hr_uniq using hrad
  obtain ⟨t, ht_sub, ht_fin, hcov⟩ := hS_comp.elim_finite_subcover_image
    (fun e _ ↦ isOpen_ball) fun e he ↦ mem_iUnion₂.mpr ⟨e, he, mem_ball_self (hr_pos e)⟩
  refine ht_fin.subset fun z hz ↦ ?_; obtain ⟨e, he_t, hze⟩ := mem_iUnion₂.mp (hcov hz)
  rw [hr_uniq e (ht_sub he_t) z hze hz]; exact he_t

end ImplicitFunctionPersistence

/-! ### 4. Locally Constant Invariants and Connected-Component Persistence -/

section ConnectedComponentPersistence

private lemma eventually_equilibriaAtInf_branch_family_of_not_mem_algDiscriminant {d m : ℕ}
    (F : ParamPolyField d m) (n : ℕ) {lam₀ : Fin m → ℝ} (hlam₀ : lam₀ ∉ algDiscriminant F n) :
    ∃ (E₀ : Finset (EuclideanSpace ℝ (Fin d)))
      (ψ : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin d))
      (V : Set (Fin m → ℝ)),
      (E₀ : Set (EuclideanSpace ℝ (Fin d))) = equilibriaAtInf (specializeParam F lam₀) n ∧
      V ∈ 𝓝 lam₀ ∧ (∀ lam ∈ V, Set.InjOn (fun e ↦ ψ e lam) (E₀ : Set _)) ∧
      (∀ lam ∈ V, equilibriaAtInf (specializeParam F lam) n =
        (fun e ↦ ψ e lam) '' (E₀ : Set _)) ∧
      (∀ lam ∈ V, ∀ e ∈ E₀,
        (radialEigenvalue (specializeParam F lam) n (ψ e lam) < 0 ↔
          radialEigenvalue (specializeParam F lam₀) n e < 0) ∧
        (0 < radialEigenvalue (specializeParam F lam) n (ψ e lam) ↔
          0 < radialEigenvalue (specializeParam F lam₀) n e)) ∧
      (lam₀ ∉ posDiscriminant F n →
        ∀ lam ∈ V, ∀ e ∈ E₀, ∀ i : Fin d, 0 < ψ e lam i ↔ 0 < e i) := by
  have hfin := finite_equilibriaAtInf_of_not_mem_algDiscriminant F n hlam₀
  let E₀ : Finset (EuclideanSpace ℝ (Fin d)) := hfin.toFinset
  have hE₀_eq : (E₀ : Set _) = equilibriaAtInf (specializeParam F lam₀) n := hfin.coe_toFinset
  classical
  choose ψ' r' U' hspec' using fun e : E₀ ↦
    exists_smooth_eqAtInf_branch_of_not_mem_algDiscriminant F n hlam₀
      (mem_equilibriaAtInf_iff.mp (hE₀_eq ▸ (Finset.mem_coe.mpr e.2)))
  let ψ : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun e lam ↦ if he : e ∈ E₀ then ψ' ⟨e, he⟩ lam else 0
  let W : Set (EuclideanSpace ℝ (Fin d)) := ⋃ e : E₀, Metric.ball e.1 (r' e)
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1 \ W
  have : CompactSpace K := isCompact_iff_compactSpace.mp ((isCompact_sphere _ _).of_isClosed_subset
    (isClosed_sphere.sdiff (isOpen_iUnion fun _ ↦ isOpen_ball)) fun _ h ↦ h.1)
  let Z : Set (K × (Fin m → ℝ)) := {q | infTangentialField (specializeParam F q.2) n q.1.1 = 0}
  let B : Set (Fin m → ℝ) := Prod.snd '' Z
  have hB_cl : IsClosed B := isClosedMap_snd_of_compactSpace Z (isClosed_singleton.preimage
    ((contDiff_param_infTangentialField F n (k := 0)).continuous.comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))))
  have hlam₀_B : lam₀ ∉ B := by
    rintro ⟨⟨z, lam⟩, hz_inf, hlam⟩
    change lam = lam₀ at hlam; subst hlam
    have hz_eq : z.1 ∈ E₀ := hfin.mem_toFinset.mpr
      ((isEquilibriumAtInf_iff _ _ _).mpr ⟨mem_sphere_zero_iff_norm.mp z.2.1, hz_inf⟩)
    exact z.2.2 (mem_iUnion.mpr ⟨⟨z.1, hz_eq⟩, mem_ball_self (hspec' ⟨z.1, hz_eq⟩).1⟩)
  have hinj_ev : ∀ᶠ lam in 𝓝 lam₀, Set.InjOn (fun e ↦ ψ e lam) (E₀ : Set _) := by
    have hpair : ∀ p : E₀ × E₀, ∀ᶠ lam in 𝓝 lam₀, p.1 ≠ p.2 → ψ' p.1 lam ≠ ψ' p.2 lam := by
      rintro ⟨e₁, e₂⟩
      by_cases hne : e₁ ≠ e₂
      · have hne0 : ψ' e₁ lam₀ - ψ' e₂ lam₀ ≠ 0 := by
          rw [(hspec' e₁).2.2.1, (hspec' e₂).2.2.1]
          exact sub_ne_zero.mpr (fun h ↦ hne (Subtype.ext h))
        exact (((hspec' e₁).2.2.2.1.continuousAt.sub
          (hspec' e₂).2.2.2.1.continuousAt).eventually_ne hne0).mono fun _ h _ ↦ sub_ne_zero.mp h
      · exact Eventually.of_forall fun _ h ↦ (hne h).elim
    refine (Filter.eventually_all.mpr hpair).mono fun lam hlam e₁ he₁ e₂ he₂ heq ↦ ?_
    by_contra hne
    simp only [ψ, Finset.mem_coe.mp he₁, ↓reduceDIte, Finset.mem_coe.mp he₂] at heq
    exact hlam (⟨e₁, he₁⟩, ⟨e₂, he₂⟩) (fun h ↦ hne (congr_arg Subtype.val h)) heq
  obtain ⟨W_inj, hW_inj_mem, hinj_W⟩ := Filter.eventually_iff_exists_mem.mp hinj_ev
  refine ⟨E₀, ψ, Bᶜ ∩ (⋂ e : E₀, U' e) ∩ W_inj, hE₀_eq, Filter.inter_mem (Filter.inter_mem
    (hB_cl.isOpen_compl.mem_nhds hlam₀_B) (Filter.iInter_mem.mpr fun e ↦ (hspec' e).2.1))
    hW_inj_mem, fun _ h ↦ hinj_W _ h.2, fun lam hlam ↦ ?_, fun lam hlam e he ↦ ?_,
    fun hnoP lam hlam e he i ↦ ?_⟩
  · ext z; simp only [mem_equilibriaAtInf_iff, mem_image, SetLike.mem_coe]
    constructor
    · intro hz; have hz' := (isEquilibriumAtInf_iff _ _ _).mp hz
      have hz_W : z ∈ W := by
        by_contra hz_notW
        exact hlam.1.1 ⟨(⟨z, ⟨mem_sphere_zero_iff_norm.mpr hz'.1, hz_notW⟩⟩, lam), hz'.2, rfl⟩
      obtain ⟨⟨e, he⟩, hze⟩ := mem_iUnion.mp hz_W
      exact ⟨e, he, by simp [ψ, he,
        ((hspec' ⟨e, he⟩).2.2.2.2.2.1 lam (mem_iInter.mp hlam.1.2 ⟨e, he⟩) z hze).mp hz]⟩
    · rintro ⟨e, he, rfl⟩
      have hUe := mem_iInter.mp hlam.1.2 ⟨e, he⟩
      simpa [ψ, he] using ((hspec' ⟨e, he⟩).2.2.2.2.2.1 lam hUe (ψ' ⟨e, he⟩ lam)
        ((hspec' ⟨e, he⟩).2.2.2.2.1 lam hUe)).mpr rfl
  · simpa [ψ, he] using (hspec' ⟨e, he⟩).2.2.2.2.2.2.1 lam (mem_iInter.mp hlam.1.2 ⟨e, he⟩)
  · simpa [ψ, he] using (hspec' ⟨e, he⟩).2.2.2.2.2.2.2 hnoP lam (mem_iInter.mp hlam.1.2 ⟨e, he⟩) i

/-- On any preconnected subset `C ⊆ (algDiscriminant F n)ᶜ`, the number of equilibria at infinity
is constant (`BlowupLandscapesarxiv.tex:268, 844`). -/
theorem ncard_equilibriaAtInf_eq_of_isPreconnected {d m : ℕ} (F : ParamPolyField d m) (n : ℕ)
    {C : Set (Fin m → ℝ)} (hC_conn : IsPreconnected C) (hC_sub : C ⊆ (algDiscriminant F n)ᶜ)
    {lam₁ lam₂ : Fin m → ℝ} (h₁ : lam₁ ∈ C) (h₂ : lam₂ ∈ C) :
    (equilibriaAtInf (specializeParam F lam₁) n).ncard =
      (equilibriaAtInf (specializeParam F lam₂) n).ncard := by
  let g : (Fin m → ℝ) → ℕ := fun lam ↦ (equilibriaAtInf (specializeParam F lam) n).ncard
  exact hC_conn.constant (fun lam₀ hlam₀ ↦ by
    obtain ⟨E₀, ψ, V, hE₀, hV, hinj, himg, _, _⟩ :=
      eventually_equilibriaAtInf_branch_family_of_not_mem_algDiscriminant F n (hC_sub hlam₀)
    have hev : g =ᶠ[𝓝 lam₀] fun _ ↦ g lam₀ := by
      filter_upwards [hV] with lam hlam
      dsimp only [g]; rw [himg lam hlam, (hinj lam hlam).ncard_image, hE₀]
    exact (tendsto_const_nhds.congr' hev.symm).mono_left nhdsWithin_le_nhds) h₁ h₂

/-- On any preconnected subset `C ⊆ (algDiscriminant F n)ᶜ`, existence of an equilibrium at
infinity is constant across `C`. -/
theorem exists_equilibriumAtInf_iff_of_isPreconnected {d m : ℕ} (F : ParamPolyField d m)
    (n : ℕ) {C : Set (Fin m → ℝ)} (hC_conn : IsPreconnected C)
    (hC_sub : C ⊆ (algDiscriminant F n)ᶜ) {lam₁ lam₂ : Fin m → ℝ}
    (h₁ : lam₁ ∈ C) (h₂ : lam₂ ∈ C) :
    (∃ z, IsEquilibriumAtInf (specializeParam F lam₁) n z) ↔
      (∃ z, IsEquilibriumAtInf (specializeParam F lam₂) n z) := by
  change (equilibriaAtInf (specializeParam F lam₁) n).Nonempty ↔
    (equilibriaAtInf (specializeParam F lam₂) n).Nonempty
  rw [← Set.ncard_pos (finite_equilibriaAtInf_of_not_mem_algDiscriminant F n (hC_sub h₁)),
    ← Set.ncard_pos (finite_equilibriaAtInf_of_not_mem_algDiscriminant F n (hC_sub h₂)),
    ncard_equilibriaAtInf_eq_of_isPreconnected F n hC_conn hC_sub h₁ h₂]

private lemma preconnected_prop_const {α : Type*} [TopologicalSpace α] {C : Set α}
    (hC_conn : IsPreconnected C) (P : α → Prop)
    (hloc : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, P y ↔ P x) {x₁ x₂ : α} (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C) :
    P x₁ ↔ P x₂ := by
  classical
  let f : α → ℕ := fun x ↦ if P x then 1 else 0
  have heq : f x₁ = f x₂ := hC_conn.constant (fun x₀ hx₀ ↦ by
    have hev : f =ᶠ[𝓝 x₀] fun _ ↦ f x₀ := (hloc x₀ hx₀).mono fun y hy ↦ by simp [f, hy]
    exact (tendsto_const_nhds.congr' hev.symm).mono_left nhdsWithin_le_nhds) hx₁ hx₂
  by_cases h₁ : P x₁ <;> by_cases h₂ : P x₂ <;> simp [f, h₁, h₂] at heq ⊢

/-- On any preconnected subset `C ⊆ (algDiscriminant F n ∪ radDiscriminant F n)ᶜ`, existence of a
radially attracting equilibrium at infinity (`μ_⊥ < 0`) is constant across `C`
(`BlowupLandscapesarxiv.tex:268, 844`). -/
theorem exists_neg_radialEigenvalue_iff_of_isPreconnected {d m : ℕ} (F : ParamPolyField d m)
    (n : ℕ) {C : Set (Fin m → ℝ)} (hC_conn : IsPreconnected C)
    (hC_sub : C ⊆ (algDiscriminant F n ∪ radDiscriminant F n)ᶜ) {lam₁ lam₂ : Fin m → ℝ}
    (h₁ : lam₁ ∈ C) (h₂ : lam₂ ∈ C) :
    (∃ z, IsEquilibriumAtInf (specializeParam F lam₁) n z ∧
      radialEigenvalue (specializeParam F lam₁) n z < 0) ↔
      (∃ z, IsEquilibriumAtInf (specializeParam F lam₂) n z ∧
        radialEigenvalue (specializeParam F lam₂) n z < 0) := by
  refine preconnected_prop_const hC_conn (fun lam ↦ ∃ z,
    IsEquilibriumAtInf (specializeParam F lam) n z ∧
      radialEigenvalue (specializeParam F lam) n z < 0) (fun lam₀ hlam₀ ↦ ?_) h₁ h₂
  obtain ⟨E₀, ψ, V, hE₀, hV, _, himg, hrad, _⟩ :=
    eventually_equilibriaAtInf_branch_family_of_not_mem_algDiscriminant F n
      (fun h ↦ hC_sub hlam₀ (Or.inl h))
  filter_upwards [hV] with lam hlam
  exact ⟨fun ⟨z, hz, hμ⟩ ↦ by
      obtain ⟨e, he, rfl⟩ := (himg lam hlam).subset (mem_equilibriaAtInf_iff.mpr hz)
      exact ⟨e, mem_equilibriaAtInf_iff.mp (hE₀ ▸ (he : e ∈ (E₀ : Set _))),
        (hrad lam hlam e he).1.mp hμ⟩,
    fun ⟨e, he, hμ⟩ ↦ by
      have he' : e ∈ E₀ := Finset.mem_coe.mp (hE₀ ▸ mem_equilibriaAtInf_iff.mpr he)
      exact ⟨ψ e lam, (himg lam hlam).superset ⟨e, he', rfl⟩, (hrad lam hlam e he').1.mpr hμ⟩⟩

/-- On any preconnected subset `C ⊆ (algDiscriminant F n ∪ posDiscriminant F n)ᶜ`, existence of a
radially attracting equilibrium at infinity in the open positive orthant is constant across `C`
(`BlowupLandscapesarxiv.tex:287`). -/
theorem exists_posOrthant_neg_radialEigenvalue_iff_of_isPreconnected {d m : ℕ}
    (F : ParamPolyField d m) (n : ℕ) {C : Set (Fin m → ℝ)} (hC_conn : IsPreconnected C)
    (hC_sub : C ⊆ (algDiscriminant F n ∪ posDiscriminant F n)ᶜ) {lam₁ lam₂ : Fin m → ℝ}
    (h₁ : lam₁ ∈ C) (h₂ : lam₂ ∈ C) :
    (∃ z, IsEquilibriumAtInf (specializeParam F lam₁) n z ∧
      z ∈ PositiveOrthant d ∧ radialEigenvalue (specializeParam F lam₁) n z < 0) ↔
      (∃ z, IsEquilibriumAtInf (specializeParam F lam₂) n z ∧
        z ∈ PositiveOrthant d ∧ radialEigenvalue (specializeParam F lam₂) n z < 0) := by
  refine preconnected_prop_const hC_conn (fun lam ↦ ∃ z,
    IsEquilibriumAtInf (specializeParam F lam) n z ∧
      z ∈ PositiveOrthant d ∧ radialEigenvalue (specializeParam F lam) n z < 0)
    (fun lam₀ hlam₀ ↦ ?_) h₁ h₂
  have hnoP : lam₀ ∉ posDiscriminant F n := fun h ↦ hC_sub hlam₀ (Or.inr h)
  obtain ⟨E₀, ψ, V, hE₀, hV, _, himg, hrad, hpos⟩ :=
    eventually_equilibriaAtInf_branch_family_of_not_mem_algDiscriminant F n
      (fun h ↦ hC_sub hlam₀ (Or.inl h))
  filter_upwards [hV] with lam hlam
  exact ⟨fun ⟨z, hz, hz_pos, hμ⟩ ↦ by
      obtain ⟨e, he, rfl⟩ := (himg lam hlam).subset (mem_equilibriaAtInf_iff.mpr hz)
      exact ⟨e, mem_equilibriaAtInf_iff.mp (hE₀ ▸ (he : e ∈ (E₀ : Set _))),
        mem_positiveOrthant_iff.mpr fun i ↦
          (hpos hnoP lam hlam e he i).mp (mem_positiveOrthant_iff.mp hz_pos i),
        (hrad lam hlam e he).1.mp hμ⟩,
    fun ⟨e, he, he_pos, hμ⟩ ↦ by
      have he' : e ∈ E₀ := Finset.mem_coe.mp (hE₀ ▸ mem_equilibriaAtInf_iff.mpr he)
      exact ⟨ψ e lam, (himg lam hlam).superset ⟨e, he', rfl⟩, mem_positiveOrthant_iff.mpr fun i ↦
        (hpos hnoP lam hlam e he' i).mpr (mem_positiveOrthant_iff.mp he_pos i),
        (hrad lam hlam e he').1.mpr hμ⟩⟩

/-- Trajectory starting at `x₀` blows up in finite time `t* > 0` in limiting unit direction `e`. -/
def HasDirectionalBlowup {d : ℕ} (f : PolyField d) (x₀ e : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ tStar : ℝ, 0 < tStar ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin d),
    x 0 = x₀ ∧ IsSolutionOn f x (Ico 0 tStar) ∧
      Tendsto (fun t ↦ ‖x t‖) (𝓝[<] tStar) atTop ∧
      Tendsto (fun t ↦ ‖x t‖⁻¹ • x t) (𝓝[<] tStar) (𝓝 e)

theorem hasDirectionalBlowup_iff {d : ℕ} (f : PolyField d) (x₀ e : EuclideanSpace ℝ (Fin d)) :
    HasDirectionalBlowup f x₀ e ↔ ∃ tStar : ℝ, 0 < tStar ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin d),
      x 0 = x₀ ∧ IsSolutionOn f x (Ico 0 tStar) ∧ Tendsto (fun t ↦ ‖x t‖) (𝓝[<] tStar) atTop ∧
      Tendsto (fun t ↦ ‖x t‖⁻¹ • x t) (𝓝[<] tStar) (𝓝 e) := Iff.rfl

/-- The system `ẋ = f(x)` admits at least one directional finite-time blow-up. -/
def SystemHasDirectionalBlowup {d : ℕ} (f : PolyField d) : Prop :=
  ∃ x₀ e : EuclideanSpace ℝ (Fin d), HasDirectionalBlowup f x₀ e

theorem systemHasDirectionalBlowup_iff {d : ℕ} (f : PolyField d) :
    SystemHasDirectionalBlowup f ↔
      ∃ x₀ e : EuclideanSpace ℝ (Fin d), HasDirectionalBlowup f x₀ e := Iff.rfl

theorem systemHasBlowup_of_systemHasDirectionalBlowup {d : ℕ} {f : PolyField d}
    (h : SystemHasDirectionalBlowup f) : SystemHasBlowup f := by
  rcases h with ⟨x₀, _, tStar, htStar, x, hx0, hsol, hblow, _⟩
  exact (systemHasBlowup_iff f).mpr
    ⟨x₀, (hasFiniteTimeBlowup_iff f x₀).mpr ⟨tStar, htStar, x, hx0, hsol, hblow⟩⟩

/-- Characterization of directional finite-time blow-up in arbitrary dimension `d` off
`X_R ∪ X_S` (`BlowupLandscapesarxiv.tex:280–283`): for `1 < n` and `deg f ≤ n`, `f` admits a
directional finite-time blow-up iff it admits an equilibrium at infinity with `μ_⊥ < 0`. -/
theorem systemHasDirectionalBlowup_iff_exists_neg_radialEigenvalue {d n : ℕ} (hn : 1 < n)
    {f : PolyField d} (hdeg : polyFieldDeg f ≤ n)
    (hnoR : ∀ z, IsEquilibriumAtInf f n z → radialEigenvalue f n z ≠ 0)
    (hnoS : ∀ z, IsEquilibriumAtInf f n z → IsHyperbolicAtInf f n z) :
    SystemHasDirectionalBlowup f ↔
      ∃ z, IsEquilibriumAtInf f n z ∧ radialEigenvalue f n z < 0 := by
  constructor
  · rintro ⟨x₀, e, tStar, htStar, x, _, hsol, hblow, hdir⟩
    have he := isEquilibriumAtInf_of_directional_blowup hdeg htStar hsol hblow hdir
    refine ⟨e, he, ?_⟩; by_contra hnot
    have hμ_pos := lt_of_le_of_ne (not_lt.mp hnot) (hnoR e he).symm
    obtain ⟨tInv, _, _, _, _, _, _, htInv_tend, _, hc⟩ :=
      exists_compactified_reparam_Ico hdeg htStar hsol hblow
    let z : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ ODE.poincareDir (x (tInv τ))
    let y : ℝ → ℝ := fun τ ↦ ODE.poincareRad (x (tInv τ))
    have hy_lim := ODE.tendsto_poincareRad_zero_iff_tendsto_norm_atTop.mpr (hblow.comp htInv_tend)
    have hz_lim := ((ODE.tendsto_poincareDir_iff_of_tendsto_norm_atTop hblow).mpr hdir).comp
      htInv_tend
    let H : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ -⟪p.1, rescaledField f n p⟫
    have hH_cont : Continuous H :=
      (continuous_fst.inner (contDiff_rescaledField f n (k := 0)).continuous).neg
    have hH_lim : Tendsto (fun τ ↦ H (z τ, y τ)) atTop (𝓝 (radialEigenvalue f n e)) := by
      have h1 := (hH_cont.tendsto (e, (0 : ℝ))).comp (hz_lim.prodMk_nhds hy_lim)
      simpa only [H, Function.comp_def, rescaledField_zero_right, radialEigenvalue_apply] using h1
    obtain ⟨T₀, hT₀⟩ := mem_atTop_sets.mp (hH_lim.eventually (lt_mem_nhds hμ_pos))
    let T := max T₀ 0
    have hy_deriv : ∀ τ ∈ Ici T, HasDerivWithinAt y (y τ * H (z τ, y τ)) (Ici T) τ := fun τ hτ ↦ by
      have h1 := hasFDerivAt_snd.comp_hasDerivWithinAt τ (hc τ ((le_max_right T₀ 0).trans hτ))
      refine (h1.mono fun s hs ↦ (le_max_right T₀ 0).trans hs).congr_deriv ?_
      change (compactifiedField f n (z τ, y τ)).2 = _; rw [compactifiedField_snd]; dsimp [H]; ring
    have hy_mono : MonotoneOn y (Ici T) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
      (fun τ hτ ↦ (hy_deriv τ hτ).continuousWithinAt)
      (fun τ hτ ↦ (hy_deriv τ (interior_subset hτ)).mono interior_subset)
      fun τ hτ ↦ (mul_pos (ODE.poincareRad_pos _)
        (hT₀ τ ((le_max_left _ _).trans (interior_subset hτ)))).le
    linarith [ODE.poincareRad_pos (x (tInv T)), ge_of_tendsto hy_lim
      ((eventually_ge_atTop T).mono fun τ hτ ↦ hy_mono (mem_Ici.mpr le_rfl) hτ hτ)]
  · rintro ⟨e, he, hμ⟩
    obtain ⟨x₀, _, _, _, _, _, _, _, _, _, _, _, _, _, tStar, htStar, x, hx0, hsol, hblow,
        hdir_p⟩ := exists_compactified_stable_blowup_of_isHyperbolicAtInf_neg hn hdeg (hnoS e he) hμ
    exact ⟨x₀, e, tStar, htStar, x, hx0, hsol, hblow,
      (ODE.tendsto_poincareDir_iff_of_tendsto_norm_atTop hblow).mp hdir_p⟩

private lemma polyFieldDeg_eq_of_not_mem_degDiscriminant {d m n : ℕ} (F : ParamPolyField d m)
    (hn : 0 < n) {lam : Fin m → ℝ} (hle : polyFieldDeg (specializeParam F lam) ≤ n)
    (hnoD : lam ∉ degDiscriminant F n) : polyFieldDeg (specializeParam F lam) = n :=
  le_antisymm hle (not_lt.mp fun h ↦ hnoD ((mem_degDiscriminant_iff_polyFieldDeg_lt hn hle).mpr h))

/-- **Structural stability of directional blow-up in arbitrary dimension `d`**
(`BlowupLandscapesarxiv.tex:280–283`): on any preconnected subset `C` disjoint from
`X_A ∪ X_R ∪ X_S ∪ X_D`, with `1 < n` and `∀ lam ∈ C, polyFieldDeg (specializeParam F lam) ≤ n`,
existence of a directional finite-time blow-up is constant across `C`. -/
theorem systemHasDirectionalBlowup_iff_of_isPreconnected {d m : ℕ} (F : ParamPolyField d m)
    {n : ℕ} (hn : 1 < n) {C : Set (Fin m → ℝ)} (hC_conn : IsPreconnected C)
    (hC_sub : C ⊆ (algDiscriminant F n ∪ radDiscriminant F n ∪
      stabDiscriminant F n ∪ degDiscriminant F n)ᶜ)
    (hdeg : ∀ lam ∈ C, polyFieldDeg (specializeParam F lam) ≤ n)
    {lam₁ lam₂ : Fin m → ℝ} (h₁ : lam₁ ∈ C) (h₂ : lam₂ ∈ C) :
    SystemHasDirectionalBlowup (specializeParam F lam₁) ↔
      SystemHasDirectionalBlowup (specializeParam F lam₂) := by
  have heq : ∀ lam ∈ C, SystemHasDirectionalBlowup (specializeParam F lam) ↔
      ∃ z, IsEquilibriumAtInf (specializeParam F lam) n z ∧
        radialEigenvalue (specializeParam F lam) n z < 0 := fun lam hlam ↦
    systemHasDirectionalBlowup_iff_exists_neg_radialEigenvalue hn (hdeg lam hlam)
      (fun z hz hμ ↦ hC_sub hlam (.inl (.inl (.inr (mem_radDiscriminant_iff.mpr ⟨z, hz, hμ⟩)))))
      (not_mem_stabDiscriminant_iff.mp fun h ↦ hC_sub hlam (.inl (.inr h)))
  rw [heq lam₁ h₁, heq lam₂ h₂]
  exact exists_neg_radialEigenvalue_iff_of_isPreconnected F n hC_conn
    (fun _ h hm ↦ hm.elim (fun hA ↦ hC_sub h (.inl (.inl (.inl hA))))
      fun hR ↦ hC_sub h (.inl (.inl (.inr hR)))) h₁ h₂

/-- **Structural stability of finite-time blow-up in dimension `d ≤ 2`**
(`BlowupLandscapesarxiv.tex:266–275, 842–847, 909`): on any preconnected subset `C` disjoint from
`X_A ∪ X_R ∪ X_S ∪ X_D`, with `1 < n`, `∀ lam ∈ C, polyFieldDeg (specializeParam F lam) ≤ n`, and
at least one equilibrium at infinity in `C`, `SystemHasBlowup` is constant across `C`. -/
theorem systemHasBlowup_iff_of_isPreconnected {d m : ℕ} (hd : d ≤ 2) (F : ParamPolyField d m)
    {n : ℕ} (hn : 1 < n) {C : Set (Fin m → ℝ)} (hC_conn : IsPreconnected C)
    (hC_sub : C ⊆ (algDiscriminant F n ∪ radDiscriminant F n ∪
      stabDiscriminant F n ∪ degDiscriminant F n)ᶜ)
    (hdeg : ∀ lam ∈ C, polyFieldDeg (specializeParam F lam) ≤ n)
    (hex : ∃ lam ∈ C, ∃ z, IsEquilibriumAtInf (specializeParam F lam) n z)
    {lam₁ lam₂ : Fin m → ℝ} (h₁ : lam₁ ∈ C) (h₂ : lam₂ ∈ C) :
    SystemHasBlowup (specializeParam F lam₁) ↔ SystemHasBlowup (specializeParam F lam₂) := by
  have hC_alg : C ⊆ (algDiscriminant F n)ᶜ := fun _ h hA ↦ hC_sub h (.inl (.inl (.inl hA)))
  have heq : ∀ lam ∈ C, SystemHasBlowup (specializeParam F lam) ↔
      ∃ z, IsEquilibriumAtInf (specializeParam F lam) n z ∧
        radialEigenvalue (specializeParam F lam) n z < 0 := fun lam hlam ↦ by
    have hdeg_eq := polyFieldDeg_eq_of_not_mem_degDiscriminant F (Nat.zero_lt_of_lt hn)
      (hdeg lam hlam) fun h ↦ hC_sub hlam (.inr h)
    have hhyp := not_mem_stabDiscriminant_iff.mp fun h ↦ hC_sub hlam (.inl (.inr h))
    rcases hex with ⟨lam₀, h₀, z₀, hz₀⟩
    have hex_lam := (exists_equilibriumAtInf_iff_of_isPreconnected F n hC_conn hC_alg h₀ hlam).mp
      ⟨z₀, hz₀⟩
    obtain ⟨_, hpos_dir, hno_dir⟩ := prop_decomp hdeg_eq hhyp
    refine ⟨fun hblow ↦ ?_, hpos_dir hn⟩
    by_contra hnone; push Not at hnone; exact hno_dir hn hd hex_lam hnone hblow
  rw [heq lam₁ h₁, heq lam₂ h₂]
  exact exists_neg_radialEigenvalue_iff_of_isPreconnected F n hC_conn
    (fun _ h hm ↦ hm.elim (fun hA ↦ hC_alg h hA) fun hR ↦ hC_sub h (.inl (.inl (.inr hR)))) h₁ h₂

/-- **Structural stability of positive-orthant finite-time blow-up in dimension `d ≤ 2`**
(`BlowupLandscapesarxiv.tex:287, 909`): on any preconnected subset `C` disjoint from
`X_A ∪ X_R ∪ X_S ∪ X_D ∪ X_P`, with `1 < n`, `∀ lam ∈ C, polyFieldDeg (specializeParam F lam) ≤ n`,
and at least one equilibrium at infinity in `C`, positive-orthant blow-up is constant across `C`. -/
theorem systemHasPositiveOrthantBlowup_iff_of_isPreconnected {d m : ℕ} (hd : d ≤ 2)
    (F : ParamPolyField d m) {n : ℕ} (hn : 1 < n) {C : Set (Fin m → ℝ)}
    (hC_conn : IsPreconnected C)
    (hC_sub : C ⊆ (algDiscriminant F n ∪ radDiscriminant F n ∪
      stabDiscriminant F n ∪ degDiscriminant F n ∪ posDiscriminant F n)ᶜ)
    (hdeg : ∀ lam ∈ C, polyFieldDeg (specializeParam F lam) ≤ n)
    (hex : ∃ lam ∈ C, ∃ z, IsEquilibriumAtInf (specializeParam F lam) n z)
    {lam₁ lam₂ : Fin m → ℝ} (h₁ : lam₁ ∈ C) (h₂ : lam₂ ∈ C) :
    SystemHasPositiveOrthantBlowup (specializeParam F lam₁) ↔
      SystemHasPositiveOrthantBlowup (specializeParam F lam₂) := by
  have hC_alg : C ⊆ (algDiscriminant F n)ᶜ := fun _ h hA ↦ hC_sub h (.inl (.inl (.inl (.inl hA))))
  have heq : ∀ lam ∈ C, SystemHasPositiveOrthantBlowup (specializeParam F lam) ↔
      ∃ z, IsEquilibriumAtInf (specializeParam F lam) n z ∧ z ∈ PositiveOrthant d ∧
        radialEigenvalue (specializeParam F lam) n z < 0 := fun lam hlam ↦ by
    have hdeg_eq := polyFieldDeg_eq_of_not_mem_degDiscriminant F (Nat.zero_lt_of_lt hn)
      (hdeg lam hlam) fun h ↦ hC_sub hlam (.inl (.inr h))
    have hhyp := not_mem_stabDiscriminant_iff.mp fun h ↦ hC_sub hlam (.inl (.inl (.inr h)))
    have hnoP : ∀ z, IsEquilibriumAtInf (specializeParam F lam) n z → ∀ i, z i ≠ 0 :=
      fun z hz i hi ↦ hC_sub hlam (.inr (mem_posDiscriminant_iff.mpr ⟨z, hz, i, hi⟩))
    rcases hex with ⟨lam₀, h₀, z₀, hz₀⟩
    have hex_lam := (exists_equilibriumAtInf_iff_of_isPreconnected F n hC_conn hC_alg h₀ hlam).mp
      ⟨z₀, hz₀⟩
    obtain ⟨_, hpos_dir, hno_dir⟩ := prop_decomp_positive_orthant hdeg_eq hhyp hnoP
    refine ⟨fun hblow ↦ ?_, fun ⟨z, hz, hz_pos, hμ⟩ ↦
      hpos_dir hn ⟨z, hz, fun i ↦ (mem_positiveOrthant_iff.mp hz_pos i).le, hμ⟩⟩
    by_contra hnone; push Not at hnone
    exact hno_dir hn hd hex_lam (fun z hz hz_nn ↦ hnone z hz (mem_positiveOrthant_iff.mpr fun i ↦
      lt_of_le_of_ne (hz_nn i) (hnoP z hz i).symm)) hblow
  rw [heq lam₁ h₁, heq lam₂ h₂]
  exact exists_posOrthant_neg_radialEigenvalue_iff_of_isPreconnected F n hC_conn
    (fun _ h hm ↦ hm.elim (fun hA ↦ hC_alg h hA) fun hP ↦ hC_sub h (.inr hP)) h₁ h₂

end ConnectedComponentPersistence

end Papers.arxiv_2607_14269
