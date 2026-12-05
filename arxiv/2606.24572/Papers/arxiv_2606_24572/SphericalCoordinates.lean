module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. S. Shikakhwa, "The Vector and Canonical
   Components of the Momentum Operator in 3D Euclidean Space Spanned by General Curvilinear
   Coordinates", arXiv:2606.24572 (v1), https://arxiv.org/abs/2606.24572, DOI:
   https://doi.org/10.1088/1361-6404/ae68c4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24572.Operators

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Momentum Operator Components in Spherical Polar Coordinates

Formalization of Appendix A.3 of `arXiv:2606.24572v1` for spherical polar coordinates
$(q^0, q^1, q^2) = (r, \theta, \phi)$ on `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `sphericalMap`, `sphericalEr`, `sphericalEtheta`, `sphericalEphi`: coordinate map and unit frame.
* `covariantBasis_sphericalMap_{zero,one,two}`, `metricMatrix_sphericalMap`,
  `jacobianDet_sphericalMap`, `invMetricMatrix_sphericalMap`,
  `contravariantBasis_sphericalMap_{zero,one,two}`: dual bases, metric, volume factor.
* `laplaceBeltramiCoord_spherical`, `vanishing_sum_spherical`, `heisenberg_spherical`: spherical
  Laplacian, divergence sum, and Heisenberg velocity identity.
* `hermitianMomVecComp_spherical_{r,theta,phi,sum}`, `canonMom_spherical_{r,theta,phi}`,
  `canonMom_spherical_eq_symDotProj`: Hermitian vector and canonical scalar momenta.

## Source correspondence

* `pedagogical_momentum_GCC_arxiv.tex` (`arXiv:2606.24572v1`), Appendix A.3 (lines 601--720).

## Formalization Notes

None for Appendix A.3 under standard Lean axioms.
-/

public section
open scoped Matrix InnerProductSpace Topology ContDiff
namespace Papers.arxiv_2606_24572
open PaperLib.Curvilinear TauCeti

/-! ### Spherical coordinate map and orthonormal unit frame -/
section SphericalFrame

/-- Spherical coordinate map `(r, θ, φ) ↦ (r sin θ cos φ, r sin θ sin φ, r cos θ)`. -/
noncomputable def sphericalMap (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![q 0 * Real.sin (q 1) * Real.cos (q 2),
    q 0 * Real.sin (q 1) * Real.sin (q 2), q 0 * Real.cos (q 1)]
theorem sphericalMap_def (q : EuclideanSpace ℝ (Fin 3)) :
    sphericalMap q = WithLp.toLp 2 ![q 0 * Real.sin (q 1) * Real.cos (q 2),
      q 0 * Real.sin (q 1) * Real.sin (q 2), q 0 * Real.cos (q 1)] := (rfl)
@[simp] theorem sphericalMap_apply_zero (q : EuclideanSpace ℝ (Fin 3)) :
    sphericalMap q 0 = q 0 * Real.sin (q 1) * Real.cos (q 2) := (rfl)
@[simp] theorem sphericalMap_apply_one (q : EuclideanSpace ℝ (Fin 3)) :
    sphericalMap q 1 = q 0 * Real.sin (q 1) * Real.sin (q 2) := (rfl)
@[simp] theorem sphericalMap_apply_two (q : EuclideanSpace ℝ (Fin 3)) :
    sphericalMap q 2 = q 0 * Real.cos (q 1) := (rfl)

/-- Radial spherical unit vector `ê_r(r, θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)`. -/
noncomputable def sphericalEr (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin (q 1) * Real.cos (q 2), Real.sin (q 1) * Real.sin (q 2), Real.cos (q 1)]
theorem sphericalEr_def (q : EuclideanSpace ℝ (Fin 3)) : sphericalEr q = WithLp.toLp 2
    ![Real.sin (q 1) * Real.cos (q 2), Real.sin (q 1) * Real.sin (q 2), Real.cos (q 1)] := (rfl)
@[simp] theorem sphericalEr_apply_zero (q : EuclideanSpace ℝ (Fin 3)) :
    sphericalEr q 0 = Real.sin (q 1) * Real.cos (q 2) := (rfl)
@[simp] theorem sphericalEr_apply_one (q : EuclideanSpace ℝ (Fin 3)) :
    sphericalEr q 1 = Real.sin (q 1) * Real.sin (q 2) := (rfl)
@[simp] theorem sphericalEr_apply_two (q : EuclideanSpace ℝ (Fin 3)) :
    sphericalEr q 2 = Real.cos (q 1) := (rfl)

/-- Polar spherical unit vector `ê_θ(r, θ, φ) = (cos θ cos φ, cos θ sin φ, -sin θ)`. -/
noncomputable def sphericalEtheta (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos (q 1) * Real.cos (q 2), Real.cos (q 1) * Real.sin (q 2), -Real.sin (q 1)]
theorem sphericalEtheta_def (q : EuclideanSpace ℝ (Fin 3)) : sphericalEtheta q = WithLp.toLp 2
    ![Real.cos (q 1) * Real.cos (q 2), Real.cos (q 1) * Real.sin (q 2), -Real.sin (q 1)] := (rfl)
@[simp] theorem sphericalEtheta_apply_zero (q : EuclideanSpace ℝ (Fin 3)) :
    sphericalEtheta q 0 = Real.cos (q 1) * Real.cos (q 2) := (rfl)
@[simp] theorem sphericalEtheta_apply_one (q : EuclideanSpace ℝ (Fin 3)) :
    sphericalEtheta q 1 = Real.cos (q 1) * Real.sin (q 2) := (rfl)
@[simp] theorem sphericalEtheta_apply_two (q : EuclideanSpace ℝ (Fin 3)) :
    sphericalEtheta q 2 = -Real.sin (q 1) := (rfl)

/-- Azimuthal spherical unit vector `ê_φ(r, θ, φ) = (-sin φ, cos φ, 0)`. -/
noncomputable def sphericalEphi (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-Real.sin (q 2), Real.cos (q 2), 0]
theorem sphericalEphi_def (q : EuclideanSpace ℝ (Fin 3)) :
    sphericalEphi q = WithLp.toLp 2 ![-Real.sin (q 2), Real.cos (q 2), 0] := (rfl)
@[simp] theorem sphericalEphi_apply_zero (q : EuclideanSpace ℝ (Fin 3)) :
    sphericalEphi q 0 = -Real.sin (q 2) := (rfl)
@[simp] theorem sphericalEphi_apply_one (q : EuclideanSpace ℝ (Fin 3)) :
    sphericalEphi q 1 = Real.cos (q 2) := (rfl)
@[simp] theorem sphericalEphi_apply_two (q : EuclideanSpace ℝ (Fin 3)) :
    sphericalEphi q 2 = 0 := (rfl)

/-- Position vector in spherical coordinates: `Φ(q) = r • ê_r(q)`. -/
theorem sphericalMap_eq_smul_sphericalEr (q : EuclideanSpace ℝ (Fin 3)) :
    sphericalMap q = q 0 • sphericalEr q := by ext m; fin_cases m <;> simp [mul_assoc]

private lemma contDiff_of_components {f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (fun q ↦ WithLp.toLp 2 ![f₀ q, f₁ q, f₂ q]) := by
  rw [show (fun q ↦ WithLp.toLp 2 ![f₀ q, f₁ q, f₂ q]) = fun q ↦ f₀ q • EuclideanSpace.single 0
      1 + f₁ q • EuclideanSpace.single 1 1 + f₂ q • EuclideanSpace.single 2 1 from by
    funext q; ext m; fin_cases m <;> simp]
  exact ((h₀.smul contDiff_const).add (h₁.smul contDiff_const)).add (h₂.smul contDiff_const)
private lemma contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
private lemma contDiff_sin (i : Fin 3) : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) ↦
    Real.sin (q i)) := (Real.contDiff_sin.of_le le_top).comp (contDiff_coord i)
private lemma contDiff_cos (i : Fin 3) : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) ↦
    Real.cos (q i)) := (Real.contDiff_cos.of_le le_top).comp (contDiff_coord i)

/-- `sphericalEr` is `C^∞`. -/
theorem contDiff_sphericalEr : ContDiff ℝ ∞ sphericalEr :=
  contDiff_of_components ((contDiff_sin 1).mul (contDiff_cos 2))
    ((contDiff_sin 1).mul (contDiff_sin 2)) (contDiff_cos 1)
/-- `sphericalMap` is `C^∞`. -/
theorem contDiff_sphericalMap : ContDiff ℝ ∞ sphericalMap :=
  (funext sphericalMap_eq_smul_sphericalEr : sphericalMap = _) ▸
    (contDiff_coord 0).smul contDiff_sphericalEr
/-- `sphericalEtheta` is `C^∞`. -/
theorem contDiff_sphericalEtheta : ContDiff ℝ ∞ sphericalEtheta :=
  contDiff_of_components ((contDiff_cos 1).mul (contDiff_cos 2))
    ((contDiff_cos 1).mul (contDiff_sin 2)) (contDiff_sin 1).neg
/-- `sphericalEphi` is `C^∞`. -/
theorem contDiff_sphericalEphi : ContDiff ℝ ∞ sphericalEphi :=
  contDiff_of_components (contDiff_sin 2).neg (contDiff_cos 2) contDiff_const

private lemma inner_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring
/-- `⟪ê_r, ê_r⟫ = 1`. -/
theorem inner_sphericalEr_self (q : EuclideanSpace ℝ (Fin 3)) :
    ⟪sphericalEr q, sphericalEr q⟫_ℝ = 1 := by
  rw [inner_fin3]; simp; linear_combination
    Real.sin (q 1) ^ 2 * Real.cos_sq_add_sin_sq (q 2) + Real.sin_sq_add_cos_sq (q 1)
/-- `⟪ê_θ, ê_θ⟫ = 1`. -/
theorem inner_sphericalEtheta_self (q : EuclideanSpace ℝ (Fin 3)) :
    ⟪sphericalEtheta q, sphericalEtheta q⟫_ℝ = 1 := by
  rw [inner_fin3]; simp; linear_combination
    Real.cos (q 1) ^ 2 * Real.cos_sq_add_sin_sq (q 2) + Real.cos_sq_add_sin_sq (q 1)
/-- `⟪ê_φ, ê_φ⟫ = 1`. -/
theorem inner_sphericalEphi_self (q : EuclideanSpace ℝ (Fin 3)) :
    ⟪sphericalEphi q, sphericalEphi q⟫_ℝ = 1 := by
  rw [inner_fin3]; simp; linear_combination Real.sin_sq_add_cos_sq (q 2)
/-- `⟪ê_r, ê_θ⟫ = 0`. -/
theorem inner_sphericalEr_sphericalEtheta (q : EuclideanSpace ℝ (Fin 3)) :
    ⟪sphericalEr q, sphericalEtheta q⟫_ℝ = 0 := by
  rw [inner_fin3]; simp
  linear_combination Real.sin (q 1) * Real.cos (q 1) * Real.cos_sq_add_sin_sq (q 2)
/-- `⟪ê_r, ê_φ⟫ = 0`. -/
theorem inner_sphericalEr_sphericalEphi (q : EuclideanSpace ℝ (Fin 3)) :
    ⟪sphericalEr q, sphericalEphi q⟫_ℝ = 0 := by rw [inner_fin3]; simp; ring
/-- `⟪ê_θ, ê_φ⟫ = 0`. -/
theorem inner_sphericalEtheta_sphericalEphi (q : EuclideanSpace ℝ (Fin 3)) :
    ⟪sphericalEtheta q, sphericalEphi q⟫_ℝ = 0 := by rw [inner_fin3]; simp; ring

private lemma diff_coord {D : ℕ} (j : Fin D) (q : EuclideanSpace ℝ (Fin D)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin D) ↦ y j) q :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
private lemma diff_sq_coord (j : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y j ^ 2) q :=
  ((diff_coord j q).fun_mul (diff_coord j q)).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun y ↦ sq (y j))
private lemma diff_sin_coord (j : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (y j)) q :=
  Real.differentiable_sin.differentiableAt.comp q (diff_coord j q)
private lemma pd_comp_coord {g : ℝ → ℝ} {g' : ℝ} {i j : Fin 3}
    {q : EuclideanSpace ℝ (Fin 3)} (hg : HasDerivAt g g' (q j)) :
    partialDeriv i (fun y : EuclideanSpace ℝ (Fin 3) ↦ g (y j)) q = if j = i then g' else 0 := by
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ g (y j)) q =
      (ContinuousLinearMap.toSpanSingleton ℝ g').comp (EuclideanSpace.proj (𝕜 := ℝ) j) :=
    (hg.hasFDerivAt.comp q (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).fderiv
  rw [partialDeriv_eq_fderiv, hfd]; simp [eq_comm]
private lemma pd_sin (i j : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv i (fun y ↦ Real.sin (y j)) q = if j = i then Real.cos (q j) else 0 :=
  pd_comp_coord (Real.hasDerivAt_sin (q j))
private lemma pd_sq_coord (i j : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv i (fun y ↦ y j ^ 2) q = if j = i then 2 * q j else 0 := by
  rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ y j ^ 2) = fun y ↦ y j * y j from funext fun _ ↦
    sq _, partialDeriv_mul (diff_coord j q) (diff_coord j q) i, partialDeriv_coord]
  split_ifs <;> ring
private lemma pd_mul_comp {f g : ℝ → ℝ} {f' g' : ℝ} {a b i : Fin 3}
    {q : EuclideanSpace ℝ (Fin 3)} (hf : HasDerivAt f f' (q a)) (hg : HasDerivAt g g' (q b)) :
    partialDeriv i (fun y : EuclideanSpace ℝ (Fin 3) ↦ f (y a) * g (y b)) q =
      (if a = i then f' else 0) * g (q b) + f (q a) * (if b = i then g' else 0) := by
  have h1 : DifferentiableAt ℝ (fun y ↦ f (y a)) q := hf.differentiableAt.comp q (diff_coord a q)
  have h2 : DifferentiableAt ℝ (fun y ↦ g (y b)) q := hg.differentiableAt.comp q (diff_coord b q)
  rw [partialDeriv_mul h1 h2 i, pd_comp_coord hf, pd_comp_coord hg]
private lemma diff_cd {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : ContDiff ℝ ∞ v) (q : EuclideanSpace ℝ (Fin 3)) : DifferentiableAt ℝ v q :=
  hv.contDiffAt.differentiableAt (by norm_num)
private lemma cd_fin3 {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {q w : EuclideanSpace ℝ (Fin 3)} (hv : ContDiff ℝ ∞ v) (i : Fin 3)
    (h0 : partialDeriv i (fun y ↦ v y 0) q = w 0) (h1 : partialDeriv i (fun y ↦ v y 1) q = w 1)
    (h2 : partialDeriv i (fun y ↦ v y 2) q = w 2) : coordinateDeriv [i] v q = w := by
  ext m; rw [← covariantBasis_def, covariantBasis_apply (diff_cd hv q) i m, jacobianMatrix_apply]
  fin_cases m <;> assumption
private lemma cd_er_eq (i : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    coordinateDeriv [i] sphericalEr q = WithLp.toLp 2
      ![(if (1 : Fin 3) = i then Real.cos (q 1) else 0) * Real.cos (q 2) + Real.sin (q 1) *
          (if (2 : Fin 3) = i then -Real.sin (q 2) else 0), (if (1 : Fin 3) = i then Real.cos (q 1)
            else 0) * Real.sin (q 2) + Real.sin (q 1) * (if (2 : Fin 3) = i then Real.cos (q 2)
              else 0), if (1 : Fin 3) = i then -Real.sin (q 1) else 0] :=
  cd_fin3 contDiff_sphericalEr i (pd_mul_comp (Real.hasDerivAt_sin _) (Real.hasDerivAt_cos _))
    (pd_mul_comp (Real.hasDerivAt_sin _) (Real.hasDerivAt_sin _))
    (pd_comp_coord (Real.hasDerivAt_cos (q 1)))
private lemma cd_et_eq (i : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    coordinateDeriv [i] sphericalEtheta q = WithLp.toLp 2
      ![(if (1 : Fin 3) = i then -Real.sin (q 1) else 0) * Real.cos (q 2) + Real.cos (q 1) *
          (if (2 : Fin 3) = i then -Real.sin (q 2) else 0), (if (1 : Fin 3) = i then
            -Real.sin (q 1) else 0) * Real.sin (q 2) + Real.cos (q 1) * (if (2 : Fin 3) = i then
              Real.cos (q 2) else 0), -(if (1 : Fin 3) = i then Real.cos (q 1) else 0)] :=
  cd_fin3 contDiff_sphericalEtheta i (pd_mul_comp (Real.hasDerivAt_cos _) (Real.hasDerivAt_cos _))
    (pd_mul_comp (Real.hasDerivAt_cos _) (Real.hasDerivAt_sin _))
    (by change partialDeriv i (fun y ↦ -Real.sin (y 1)) q = _; rw [partialDeriv_neg, pd_sin]; simp)
private lemma cd_ep_eq (i : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    coordinateDeriv [i] sphericalEphi q = WithLp.toLp 2 ![-(if (2 : Fin 3) = i then Real.cos (q 2)
      else 0), if (2 : Fin 3) = i then -Real.sin (q 2) else 0, 0] :=
  cd_fin3 contDiff_sphericalEphi i
    (by change partialDeriv i (fun y ↦ -Real.sin (y 2)) q = _; rw [partialDeriv_neg, pd_sin]; simp)
    (pd_comp_coord (Real.hasDerivAt_cos (q 2))) (partialDeriv_const i 0 q)
private lemma coordinateDeriv_smul_vec {D : ℕ} (i : Fin D)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {v : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hf : DifferentiableAt ℝ f q) (hv : DifferentiableAt ℝ v q) :
    coordinateDeriv [i] (fun y ↦ f y • v y) q =
      partialDeriv i f q • v q + f q • coordinateDeriv [i] v q := by
  have hev := congrArg (· (EuclideanSpace.single i 1)) (hf.hasFDerivAt.smul hv.hasFDerivAt).fderiv
  rw [show (fun y ↦ f y • v y) = f • v from rfl]
  simpa [partialDeriv_eq_fderiv, coordinateDeriv_cons, coordinateDeriv_nil, add_comm] using hev

/-- `∂_r ê_r = 0`. -/
theorem coordinateDeriv_zero_sphericalEr (q : EuclideanSpace ℝ (Fin 3)) :
    coordinateDeriv [0] sphericalEr q = 0 := by rw [cd_er_eq]; ext m; fin_cases m <;> simp
/-- `∂_r ê_θ = 0`. -/
theorem coordinateDeriv_zero_sphericalEtheta (q : EuclideanSpace ℝ (Fin 3)) :
    coordinateDeriv [0] sphericalEtheta q = 0 := by rw [cd_et_eq]; ext m; fin_cases m <;> simp
/-- `∂_r ê_φ = 0`. -/
theorem coordinateDeriv_zero_sphericalEphi (q : EuclideanSpace ℝ (Fin 3)) :
    coordinateDeriv [0] sphericalEphi q = 0 := by rw [cd_ep_eq]; ext m; fin_cases m <;> simp
/-- `∂_θ ê_r = ê_θ`. -/
theorem coordinateDeriv_one_sphericalEr (q : EuclideanSpace ℝ (Fin 3)) :
    coordinateDeriv [1] sphericalEr q = sphericalEtheta q := by
  rw [cd_er_eq]; ext m; fin_cases m <;> simp
/-- `∂_θ ê_θ = -ê_r`. -/
theorem coordinateDeriv_one_sphericalEtheta (q : EuclideanSpace ℝ (Fin 3)) :
    coordinateDeriv [1] sphericalEtheta q = -sphericalEr q := by
  rw [cd_et_eq]; ext m; fin_cases m <;> simp
/-- `∂_θ ê_φ = 0`. -/
theorem coordinateDeriv_one_sphericalEphi (q : EuclideanSpace ℝ (Fin 3)) :
    coordinateDeriv [1] sphericalEphi q = 0 := by rw [cd_ep_eq]; ext m; fin_cases m <;> simp
/-- `∂_φ ê_r = sin θ • ê_φ`. -/
theorem coordinateDeriv_two_sphericalEr (q : EuclideanSpace ℝ (Fin 3)) :
    coordinateDeriv [2] sphericalEr q = Real.sin (q 1) • sphericalEphi q := by
  rw [cd_er_eq]; ext m; fin_cases m <;> simp
/-- `∂_φ ê_θ = cos θ • ê_φ`. -/
theorem coordinateDeriv_two_sphericalEtheta (q : EuclideanSpace ℝ (Fin 3)) :
    coordinateDeriv [2] sphericalEtheta q = Real.cos (q 1) • sphericalEphi q := by
  rw [cd_et_eq]; ext m; fin_cases m <;> simp
/-- `∂_φ ê_φ = -(sin θ • ê_r + cos θ • ê_θ)`. -/
theorem coordinateDeriv_two_sphericalEphi (q : EuclideanSpace ℝ (Fin 3)) :
    coordinateDeriv [2] sphericalEphi q =
      -(Real.sin (q 1) • sphericalEr q + Real.cos (q 1) • sphericalEtheta q) := by
  rw [cd_ep_eq]; ext m; fin_cases m <;> simp
  · linear_combination Real.cos (q 2) * Real.sin_sq_add_cos_sq (q 1)
  · linear_combination Real.sin (q 2) * Real.sin_sq_add_cos_sq (q 1)
  · ring

end SphericalFrame

/-! ### Covariant/contravariant bases, metric tensor, and volume factor -/

section CovariantContravariantMetric

private lemma coordDeriv_smul_sphericalEr (i : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    covariantBasis sphericalMap i q =
      partialDeriv i (fun y ↦ y 0) q • sphericalEr q + q 0 • coordinateDeriv [i] sphericalEr q := by
  rw [covariantBasis_def, (funext sphericalMap_eq_smul_sphericalEr : sphericalMap = _)]
  exact coordinateDeriv_smul_vec i (diff_coord 0 q) (diff_cd contDiff_sphericalEr q)

/-- `u_r = ê_r`. -/
theorem covariantBasis_sphericalMap_zero (q : EuclideanSpace ℝ (Fin 3)) :
    covariantBasis sphericalMap 0 q = sphericalEr q := by
  rw [coordDeriv_smul_sphericalEr 0 q, partialDeriv_coord, coordinateDeriv_zero_sphericalEr]; simp
/-- `u_θ = r • ê_θ`. -/
theorem covariantBasis_sphericalMap_one (q : EuclideanSpace ℝ (Fin 3)) :
    covariantBasis sphericalMap 1 q = q 0 • sphericalEtheta q := by
  rw [coordDeriv_smul_sphericalEr 1 q, partialDeriv_coord, coordinateDeriv_one_sphericalEr]; simp
/-- `u_φ = (r sin θ) • ê_φ`. -/
theorem covariantBasis_sphericalMap_two (q : EuclideanSpace ℝ (Fin 3)) :
    covariantBasis sphericalMap 2 q = (q 0 * Real.sin (q 1)) • sphericalEphi q := by
  rw [coordDeriv_smul_sphericalEr 2 q, partialDeriv_coord, coordinateDeriv_two_sphericalEr]
  simp [smul_smul]

/-- Metric tensor `g_{ij} = diag(1, r², r² sin² θ)`. -/
theorem metricMatrix_sphericalMap (q : EuclideanSpace ℝ (Fin 3)) :
    metricMatrix sphericalMap q = Matrix.diagonal ![1, q 0 ^ 2, q 0 ^ 2 * Real.sin (q 1) ^ 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [metricMatrix_apply, Matrix.diagonal_apply,
    Fin.reduceFinMk, Fin.reduceEq, ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, covariantBasis_sphericalMap_zero,
    covariantBasis_sphericalMap_one, covariantBasis_sphericalMap_two, real_inner_smul_left,
    real_inner_smul_right, inner_sphericalEr_self, inner_sphericalEtheta_self,
    inner_sphericalEphi_self, inner_sphericalEr_sphericalEtheta, inner_sphericalEr_sphericalEphi,
    inner_sphericalEtheta_sphericalEphi, (real_inner_comm (sphericalEr q) _).trans
      (inner_sphericalEr_sphericalEtheta q), (real_inner_comm (sphericalEr q) _).trans
      (inner_sphericalEr_sphericalEphi q), (real_inner_comm (sphericalEtheta q) _).trans
      (inner_sphericalEtheta_sphericalEphi q), mul_zero, mul_one] <;> ring

/-- Jacobian determinant `det J_Φ(q) = r² sin θ`. -/
theorem jacobianDet_sphericalMap (q : EuclideanSpace ℝ (Fin 3)) :
    jacobianDet sphericalMap q = q 0 ^ 2 * Real.sin (q 1) := by
  have hj : ∀ m i : Fin 3, jacobianMatrix sphericalMap q m i = covariantBasis sphericalMap i q m :=
    fun m i ↦ (covariantBasis_apply (diff_cd contDiff_sphericalMap q) i m).symm
  rw [jacobianDet_eq_det, Matrix.det_fin_three]; simp only [hj, covariantBasis_sphericalMap_zero,
    covariantBasis_sphericalMap_one, covariantBasis_sphericalMap_two, PiLp.smul_apply, smul_eq_mul,
    sphericalEr_apply_zero, sphericalEr_apply_one, sphericalEr_apply_two,
    sphericalEtheta_apply_zero, sphericalEtheta_apply_one, sphericalEtheta_apply_two,
    sphericalEphi_apply_zero, sphericalEphi_apply_one, sphericalEphi_apply_two, mul_zero]
  linear_combination q 0 ^ 2 * Real.sin (q 1) * (Real.sin (q 1) ^ 2 * Real.cos_sq_add_sin_sq
    (q 2) + Real.cos (q 1) ^ 2 * Real.cos_sq_add_sin_sq (q 2) + Real.sin_sq_add_cos_sq (q 1))

/-- Nonvanishing of `jacobianDet sphericalMap` away from coordinate axes. -/
theorem jacobianDet_sphericalMap_ne_zero {q : EuclideanSpace ℝ (Fin 3)}
    (hr : q 0 ≠ 0) (hθ : Real.sin (q 1) ≠ 0) : jacobianDet sphericalMap q ≠ 0 :=
  jacobianDet_sphericalMap q ▸ mul_ne_zero (pow_ne_zero 2 hr) hθ
/-- Metric determinant `g(q) = (r² sin θ)²`. -/
theorem metricDet_sphericalMap (q : EuclideanSpace ℝ (Fin 3)) :
    metricDet sphericalMap q = (q 0 ^ 2 * Real.sin (q 1)) ^ 2 := by
  rw [metricDet_eq_sq (diff_cd contDiff_sphericalMap q), jacobianDet_sphericalMap]
/-- General volume factor `√g(q) = |r² sin θ|`. -/
theorem volumeFactor_sphericalMap_eq_abs (q : EuclideanSpace ℝ (Fin 3)) :
    volumeFactor sphericalMap q = |q 0 ^ 2 * Real.sin (q 1)| := by
  rw [volumeFactor_eq_abs (diff_cd contDiff_sphericalMap q), jacobianDet_sphericalMap]
/-- Volume factor `√g(q) = r² sin θ` for `0 ≤ sin θ`. -/
theorem volumeFactor_sphericalMap {q : EuclideanSpace ℝ (Fin 3)} (hθ : 0 ≤ Real.sin (q 1)) :
    volumeFactor sphericalMap q = q 0 ^ 2 * Real.sin (q 1) := by
  rw [volumeFactor_sphericalMap_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hθ)]

/-- Inverse metric tensor `g^{ij} = diag(1, r⁻², (r² sin² θ)⁻¹)` for `r ≠ 0`, `sin θ ≠ 0`. -/
theorem invMetricMatrix_sphericalMap {q : EuclideanSpace ℝ (Fin 3)}
    (hr : q 0 ≠ 0) (hθ : Real.sin (q 1) ≠ 0) : invMetricMatrix sphericalMap q =
      Matrix.diagonal ![1, (q 0 ^ 2)⁻¹, (q 0 ^ 2 * Real.sin (q 1) ^ 2)⁻¹] := by
  refine invMetricMatrix_def sphericalMap q ▸ Matrix.inv_eq_right_inv ?_
  rw [metricMatrix_sphericalMap, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hr, hθ]

/-- Contravariant radial basis vector `u^r = ê_r`. -/
theorem contravariantBasis_sphericalMap_zero {q : EuclideanSpace ℝ (Fin 3)}
    (hr : q 0 ≠ 0) (hθ : Real.sin (q 1) ≠ 0) :
    contravariantBasis sphericalMap 0 q = sphericalEr q := by
  rw [contravariantBasis_def, Fin.sum_univ_three, invMetricMatrix_sphericalMap hr hθ,
    covariantBasis_sphericalMap_zero]; simp
/-- Contravariant polar basis vector `u^θ = r⁻¹ • ê_θ`. -/
theorem contravariantBasis_sphericalMap_one {q : EuclideanSpace ℝ (Fin 3)}
    (hr : q 0 ≠ 0) (hθ : Real.sin (q 1) ≠ 0) :
    contravariantBasis sphericalMap 1 q = (q 0)⁻¹ • sphericalEtheta q := by
  rw [contravariantBasis_def, Fin.sum_univ_three, invMetricMatrix_sphericalMap hr hθ,
    covariantBasis_sphericalMap_one]; simp [smul_smul]; congr 1; field_simp [hr]
/-- Contravariant azimuthal basis vector `u^φ = (r sin θ)⁻¹ • ê_φ`. -/
theorem contravariantBasis_sphericalMap_two {q : EuclideanSpace ℝ (Fin 3)}
    (hr : q 0 ≠ 0) (hθ : Real.sin (q 1) ≠ 0) :
    contravariantBasis sphericalMap 2 q = (q 0 * Real.sin (q 1))⁻¹ • sphericalEphi q := by
  rw [contravariantBasis_def, Fin.sum_univ_three, invMetricMatrix_sphericalMap hr hθ,
    covariantBasis_sphericalMap_two]; simp [smul_smul]; congr 1; field_simp [hr, hθ]

end CovariantContravariantMetric

/-! ### Spherical Laplacian, vanishing sum, and Heisenberg equation -/
section LaplacianAndHeisenberg

private lemma ofReal_ne2 {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : (a : ℂ) ≠ 0 ∧ (b : ℂ) ≠ 0 :=
  ⟨Complex.ofReal_ne_zero.mpr ha, Complex.ofReal_ne_zero.mpr hb⟩
private lemma eventually_spherical_nonzero {q : EuclideanSpace ℝ (Fin 3)}
    (hr : q 0 ≠ 0) (hθ : Real.sin (q 1) ≠ 0) :
    (∀ᶠ y in nhds q, y 0 ≠ 0) ∧ (∀ᶠ y in nhds q, Real.sin (y 1) ≠ 0) :=
  ⟨(diff_coord 0 q).continuousAt.eventually_ne hr,
    (diff_sin_coord 1 q).continuousAt.eventually_ne hθ⟩
private lemma volumeFactor_sphericalMap_eventuallyEq {q : EuclideanSpace ℝ (Fin 3)}
    (hθ : Real.sin (q 1) ≠ 0) : ∃ s : ℝ, s ≠ 0 ∧
      volumeFactor sphericalMap =ᶠ[nhds q] fun y ↦ s * (y 0 ^ 2 * Real.sin (y 1)) := by
  rcases lt_or_gt_of_ne hθ with h | h
  · exact ⟨-1, by norm_num, ((diff_sin_coord 1 q).continuousAt.eventually
      (isOpen_Iio.mem_nhds h)).mono fun y hy ↦ by rw [volumeFactor_sphericalMap_eq_abs,
        abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hy.le)]; ring⟩
  · exact ⟨1, by norm_num, ((diff_sin_coord 1 q).continuousAt.eventually
      (isOpen_Ioi.mem_nhds h)).mono fun y hy ↦ by rw [volumeFactor_sphericalMap_eq_abs,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) hy.le)]; ring⟩
private lemma diff_ofReal_sq_coord (j : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y j ^ 2 : ℂ)) q := by
  have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y j : ℂ)) q :=
    Complex.ofRealCLM.differentiableAt.comp q (diff_coord j q)
  simpa only [sq] using hd.fun_mul hd
private lemma diff_ofReal_sin_coord (j : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (Real.sin (y j) : ℂ)) q :=
  Complex.ofRealCLM.differentiableAt.comp q (diff_sin_coord j q)

/-- Explicit spherical coordinate form of the Laplace--Beltrami operator:
`Δ ψ = r⁻² ∂_r (r² ∂_r ψ) + (r² sin θ)⁻¹ ∂_θ (sin θ ∂_θ ψ) + (r sin θ)⁻² ∂_φ² ψ`. -/
theorem laplaceBeltramiCoord_spherical {ψ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {q : EuclideanSpace ℝ (Fin 3)} (hr : q 0 ≠ 0) (hθ : Real.sin (q 1) ≠ 0)
    (hψ : ContDiffAt ℝ 2 ψ q) :
    laplaceBeltramiCoord sphericalMap ψ q =
      ((q 0 ^ 2)⁻¹ : ℂ) * coordinateDeriv [0] (fun y ↦ (y 0 ^ 2 : ℂ) * coordinateDeriv [0] ψ y) q +
        ((q 0 ^ 2 * Real.sin (q 1))⁻¹ : ℂ) *
          coordinateDeriv [1] (fun y ↦ (Real.sin (y 1) : ℂ) * coordinateDeriv [1] ψ y) q +
        (((q 0 * Real.sin (q 1)) ^ 2)⁻¹ : ℂ) * coordinateDeriv [2] (coordinateDeriv [2] ψ) q := by
  obtain ⟨s, hs0, hvol_ev⟩ := volumeFactor_sphericalMap_eventuallyEq hθ
  obtain ⟨hy0, hyθ⟩ := eventually_spherical_nonzero hr hθ
  have hev (i : Fin 3) : (fun y ↦ (volumeFactor sphericalMap y : ℂ) * ∑ j : Fin 3,
      (invMetricMatrix sphericalMap y i j : ℂ) * coordinateDeriv [j] ψ y) =ᶠ[nhds q] fun y ↦
      (s : ℂ) • match i with
        | 0 => (Real.sin (y 1) : ℂ) * ((y 0 ^ 2 : ℂ) * coordinateDeriv [0] ψ y)
        | 1 => (Real.sin (y 1) : ℂ) * coordinateDeriv [1] ψ y
        | 2 => ((Real.sin (y 1))⁻¹ : ℂ) * coordinateDeriv [2] ψ y := by
    filter_upwards [hvol_ev, hy0, hyθ] with y hv h0 h1
    have ⟨hy0c, hy1c⟩ := ofReal_ne2 h0 h1
    rw [hv, Fin.sum_univ_three, invMetricMatrix_sphericalMap h0 h1]
    fin_cases i <;> simp [Complex.ofReal_mul, Complex.ofReal_pow, -Complex.ofReal_sin] <;>
      field_simp [hy0c, hy1c]
  have hd0p := (diff_ofReal_sq_coord 0 q).fun_mul (differentiableAt_coordinateDeriv hψ 0)
  have hd_sin1 := diff_ofReal_sin_coord 1 q; have ⟨hrc, hθc⟩ := ofReal_ne2 hr hθ
  have hsc := Complex.ofReal_ne_zero.mpr hs0; have hd_inv := hd_sin1.fun_inv hθc
  have hsin0 : coordinateDeriv [0] (fun y : EuclideanSpace ℝ (Fin 3) ↦ (Real.sin (y 1) : ℂ)) q =
      0 := by rw [coordinateDeriv_ofReal (diff_sin_coord 1 q) 0, pd_sin]; simp
  have hinv2 : coordinateDeriv [2] (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ((Real.sin (y 1))⁻¹ : ℂ)) q = 0 := by rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦
    ((Real.sin (y 1))⁻¹ : ℂ)) = fun y ↦ (((Real.sin (y 1))⁻¹ : ℝ) : ℂ) from funext fun _ ↦
      (Complex.ofReal_inv _).symm, coordinateDeriv_ofReal ((diff_sin_coord 1 q).fun_inv hθ) 2,
    partialDeriv_inv (diff_sin_coord 1 q) hθ 2, pd_sin]; simp
  rw [laplaceBeltramiCoord_def, Fin.sum_univ_three, coordinateDeriv_congr_eventuallyEq (hev 0) 0,
    coordinateDeriv_congr_eventuallyEq (hev 1) 1, coordinateDeriv_congr_eventuallyEq (hev 2) 2,
    coordinateDeriv_const_smul_complex (s : ℂ) (hd_sin1.fun_mul hd0p) 0,
    coordinateDeriv_const_smul_complex (s : ℂ) (hd_sin1.fun_mul (differentiableAt_coordinateDeriv
      hψ 1)) 1, coordinateDeriv_const_smul_complex (s : ℂ) (hd_inv.fun_mul
      (differentiableAt_coordinateDeriv hψ 2)) 2, coordinateDeriv_mul_complex hd_sin1 hd0p 0, hsin0,
    coordinateDeriv_mul_complex hd_inv (differentiableAt_coordinateDeriv hψ 2) 2, hinv2,
    hvol_ev.eq_of_nhds]
  simp only [smul_eq_mul, zero_mul, zero_add, Complex.ofReal_mul, Complex.ofReal_pow]
  field_simp [hrc, hθc, hsc]

/-- Vanishing divergence sum identity in spherical coordinates:
`∂_r (√g u^r) + ∂_θ (√g u^θ) + ∂_φ (√g u^φ) = 0` and `(√g)⁻¹ • ∑_i ∂_i (√g u^i) = 0`. -/
theorem vanishing_sum_spherical {q : EuclideanSpace ℝ (Fin 3)}
    (hr : q 0 ≠ 0) (hθ : Real.sin (q 1) ≠ 0) :
    (coordinateDeriv [0] (fun y ↦ volumeFactor sphericalMap y • contravariantBasis sphericalMap 0 y)
          q + coordinateDeriv [1] (fun y ↦ volumeFactor sphericalMap y • contravariantBasis
          sphericalMap 1 y) q + coordinateDeriv [2] (fun y ↦ volumeFactor sphericalMap y •
          contravariantBasis sphericalMap 2 y) q = 0) ∧
      (volumeFactor sphericalMap q)⁻¹ • ∑ i : Fin 3, coordinateDeriv [i]
        (fun y ↦ volumeFactor sphericalMap y • contravariantBasis sphericalMap i y) q = 0 := by
  have hsum := sum_partialDeriv_volumeFactor_smul_contravariantBasis_eq_zero
    (contDiff_sphericalMap.contDiffAt.of_le (by norm_num) (x := q))
    (jacobianDet_sphericalMap_ne_zero hr hθ)
  exact ⟨by simpa [Fin.sum_univ_three, add_assoc] using hsum, by rw [hsum, smul_zero]⟩

private lemma coordDeriv_weighted_comm (i : Fin 3) {w ψ f : EuclideanSpace ℝ (Fin 3) → ℂ}
    {q : EuclideanSpace ℝ (Fin 3)} (hw : DifferentiableAt ℝ w q) (hψ : ContDiffAt ℝ 2 ψ q)
    (hf : ContDiffAt ℝ 2 f q) : coordinateDeriv [i] (fun y ↦ w y * coordinateDeriv [i] (fun z ↦
      ψ z * f z) y) q - f q * coordinateDeriv [i] (fun y ↦ w y * coordinateDeriv [i] ψ y) q = 2 *
        w q * coordinateDeriv [i] ψ q * coordinateDeriv [i] f q + ψ q * coordinateDeriv [i]
          (fun y ↦ w y * coordinateDeriv [i] f y) q := by
  have hpe : (fun y ↦ w y * coordinateDeriv [i] (fun z ↦ ψ z * f z) y) =ᶠ[nhds q] fun y ↦
      (w y * coordinateDeriv [i] ψ y) * f y + ψ y * (w y * coordinateDeriv [i] f y) := by
    filter_upwards [(hψ.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
      (hf.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)] with y h1 h2
    rw [coordinateDeriv_mul_complex h1 h2 i]; ring
  have hwψ := hw.fun_mul (differentiableAt_coordinateDeriv hψ i)
  have hwf := hw.fun_mul (differentiableAt_coordinateDeriv hf i)
  have hψ1 := hψ.differentiableAt (by norm_num); have hf1 := hf.differentiableAt (by norm_num)
  rw [coordinateDeriv_congr_eventuallyEq hpe i, coordinateDeriv_add (hwψ.fun_mul hf1)
    (hψ1.fun_mul hwf) i, coordinateDeriv_mul_complex hwψ hf1 i,
    coordinateDeriv_mul_complex hψ1 hwf i]; ring

private lemma contDiffAt_ofReal_sphericalMap_comp (m : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ (sphericalMap y m : ℂ)) q :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp q ((EuclideanSpace.proj (𝕜 := ℝ) m).contDiff
    |>.contDiffAt.comp q (contDiff_sphericalMap.contDiffAt.of_le (by norm_num)))
private lemma coordDeriv_ofReal_vec_comp {D : ℕ}
    {v : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hv : DifferentiableAt ℝ v q) (i m : Fin D) :
    coordinateDeriv [i] (fun y ↦ (v y m : ℂ)) q = (coordinateDeriv [i] v q m : ℂ) := by
  have h := congrArg (· m) (coordinateDeriv_toComplexVec hv i)
  rw [coordinateDeriv_vecC_apply (differentiableAt_toComplexVec hv) i m] at h; simpa using h
private lemma coordDeriv_ofReal_sphericalMap (m i : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    coordinateDeriv [i] (fun z ↦ (sphericalMap z m : ℂ)) y =
      (covariantBasis sphericalMap i y m : ℂ) := by
  rw [coordDeriv_ofReal_vec_comp (diff_cd contDiff_sphericalMap y) i m, covariantBasis_def]
private lemma cd_ofReal_smul_vec (i m : Fin 3) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {q : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f q) (hv : DifferentiableAt ℝ v q) :
    coordinateDeriv [i] (fun y ↦ (f y : ℂ) * (v y m : ℂ)) q =
      ((partialDeriv i f q * v q m + f q * coordinateDeriv [i] v q m : ℝ) : ℂ) := by
  have hF : DifferentiableAt ℝ (fun y ↦ f y • v y) q := hf.smul hv
  rw [show (fun y ↦ (f y : ℂ) * (v y m : ℂ)) = fun y ↦ ((f y • v y) m : ℂ) from
      funext fun y ↦ by simp [Complex.ofReal_mul],
    coordDeriv_ofReal_vec_comp hF i m, coordinateDeriv_smul_vec i hf hv]; rfl

private lemma laplaceBeltramiCoord_sphericalMap_coord {q : EuclideanSpace ℝ (Fin 3)}
    (hr : q 0 ≠ 0) (hθ : Real.sin (q 1) ≠ 0) (m : Fin 3) :
    laplaceBeltramiCoord sphericalMap (fun y ↦ (sphericalMap y m : ℂ)) q = 0 := by
  have ⟨hrc, hθc⟩ := ofReal_ne2 hr hθ
  have ht0 : coordinateDeriv [0] (fun y ↦ (y 0 ^ 2 : ℂ) * coordinateDeriv [0] (fun z ↦
      (sphericalMap z m : ℂ)) y) q = 2 * (q 0 : ℂ) * (sphericalEr q m : ℂ) := by
    rw [show (fun y ↦ (y 0 ^ 2 : ℂ) * coordinateDeriv [0] (fun z ↦ (sphericalMap z m : ℂ)) y) =
        fun y ↦ ((y 0 ^ 2 : ℝ) : ℂ) * (sphericalEr y m : ℂ) from funext fun y ↦ by
          rw [coordDeriv_ofReal_sphericalMap m 0 y, covariantBasis_sphericalMap_zero]
          simp [Complex.ofReal_pow], cd_ofReal_smul_vec 0 m (diff_sq_coord 0 q)
        (diff_cd contDiff_sphericalEr q), coordinateDeriv_zero_sphericalEr, pd_sq_coord]; simp
  have ht1 : coordinateDeriv [1] (fun y ↦ (Real.sin (y 1) : ℂ) * coordinateDeriv [1] (fun z ↦
      (sphericalMap z m : ℂ)) y) q = (q 0 : ℂ) * ((Real.cos (q 1) : ℂ) *
        (sphericalEtheta q m : ℂ) - (Real.sin (q 1) : ℂ) * (sphericalEr q m : ℂ)) := by
    rw [show (fun y ↦ (Real.sin (y 1) : ℂ) * coordinateDeriv [1] (fun z ↦ (sphericalMap z m : ℂ))
          y) = fun y ↦ ((y 0 * Real.sin (y 1) : ℝ) : ℂ) * (sphericalEtheta y m : ℂ) from funext
        fun y ↦ by simp [coordDeriv_ofReal_sphericalMap, covariantBasis_sphericalMap_one]; ring,
      cd_ofReal_smul_vec 1 m ((diff_coord 0 q).fun_mul (diff_sin_coord 1 q))
        (diff_cd contDiff_sphericalEtheta q), coordinateDeriv_one_sphericalEtheta,
      partialDeriv_mul (diff_coord 0 q) (diff_sin_coord 1 q) 1, partialDeriv_coord, pd_sin]
    simp [Complex.ofReal_mul]; ring
  have ht2 : coordinateDeriv [2] (coordinateDeriv [2] (fun z ↦ (sphericalMap z m : ℂ))) q =
      -((q 0 : ℂ) * (Real.sin (q 1) : ℂ) * ((Real.sin (q 1) : ℂ) * (sphericalEr q m : ℂ) +
        (Real.cos (q 1) : ℂ) * (sphericalEtheta q m : ℂ))) := by
    rw [show coordinateDeriv [2] (fun z ↦ (sphericalMap z m : ℂ)) = fun y ↦
        ((y 0 * Real.sin (y 1) : ℝ) : ℂ) * (sphericalEphi y m : ℂ) from funext fun y ↦ by
          simp [coordDeriv_ofReal_sphericalMap, covariantBasis_sphericalMap_two],
      cd_ofReal_smul_vec 2 m ((diff_coord 0 q).fun_mul (diff_sin_coord 1 q))
        (diff_cd contDiff_sphericalEphi q), coordinateDeriv_two_sphericalEphi,
      partialDeriv_mul (diff_coord 0 q) (diff_sin_coord 1 q) 2, partialDeriv_coord, pd_sin]
    simp [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul]; ring
  rw [laplaceBeltramiCoord_spherical hr hθ (contDiffAt_ofReal_sphericalMap_comp m q), ht0, ht1, ht2]
  field_simp [hrc, hθc]; ring

/-- Heisenberg equation of motion for position in spherical coordinates:
`(m / (i ħ)) [r, H] ψ = -i ħ (u^r ∂_r ψ + u^θ ∂_θ ψ + u^φ ∂_φ ψ + (2√g)⁻¹ ∑_i ∂_i(√g u^i) ψ) = p ψ`.
-/
theorem heisenberg_spherical (hbar mass : ℝ) (V : EuclideanSpace ℝ (Fin 3) → ℂ)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℂ} {q : EuclideanSpace ℝ (Fin 3)} (hhbar : hbar ≠ 0)
    (hmass : mass ≠ 0) (hr : q 0 ≠ 0) (hθ : Real.sin (q 1) ≠ 0) (hψ : ContDiffAt ℝ 2 ψ q) :
    ((mass : ℂ) / (Complex.I * (hbar : ℂ))) •
        vecScalarComm (posVecMul sphericalMap) (hamiltonian hbar mass V sphericalMap) ψ q =
      (-Complex.I * (hbar : ℂ)) • (coordinateDeriv [0] ψ q • toComplexVec (contravariantBasis
          sphericalMap 0 q) + coordinateDeriv [1] ψ q • toComplexVec (contravariantBasis
          sphericalMap 1 q) + coordinateDeriv [2] ψ q • toComplexVec (contravariantBasis
          sphericalMap 2 q) + (((2 * volumeFactor sphericalMap q)⁻¹ : ℝ) : ℂ) • (ψ q •
          toComplexVec (coordinateDeriv [0] (fun y ↦ volumeFactor sphericalMap y •
              contravariantBasis sphericalMap 0 y) q + coordinateDeriv [1] (fun y ↦
              volumeFactor sphericalMap y • contravariantBasis sphericalMap 1 y) q +
            coordinateDeriv [2] (fun y ↦ volumeFactor sphericalMap y •
              contravariantBasis sphericalMap 2 y) q))) ∧
    (-Complex.I * (hbar : ℂ)) • (coordinateDeriv [0] ψ q • toComplexVec (contravariantBasis
          sphericalMap 0 q) + coordinateDeriv [1] ψ q • toComplexVec (contravariantBasis
          sphericalMap 1 q) + coordinateDeriv [2] ψ q • toComplexVec (contravariantBasis
          sphericalMap 2 q) + (((2 * volumeFactor sphericalMap q)⁻¹ : ℝ) : ℂ) • (ψ q •
          toComplexVec (coordinateDeriv [0] (fun y ↦ volumeFactor sphericalMap y •
              contravariantBasis sphericalMap 0 y) q + coordinateDeriv [1] (fun y ↦
              volumeFactor sphericalMap y • contravariantBasis sphericalMap 1 y) q +
            coordinateDeriv [2] (fun y ↦ volumeFactor sphericalMap y •
              contravariantBasis sphericalMap 2 y) q))) = momVec hbar sphericalMap ψ q := by
  have ⟨hrc, hθc⟩ := ofReal_ne2 hr hθ; have ⟨hhc, hmc⟩ := ofReal_ne2 hhbar hmass
  have hA : ((mass : ℂ) / (Complex.I * (hbar : ℂ))) •
      vecScalarComm (posVecMul sphericalMap) (hamiltonian hbar mass V sphericalMap) ψ q =
      momVec hbar sphericalMap ψ q := by
    ext m; have hf := contDiffAt_ofReal_sphericalMap_comp m q
    have hc0 := coordDeriv_weighted_comm 0 (diff_ofReal_sq_coord 0 q) hψ hf
    have hc1 := coordDeriv_weighted_comm 1 (diff_ofReal_sin_coord 1 q) hψ hf
    have hc2 := coordDeriv_weighted_comm 2 (differentiableAt_const (1 : ℂ)) hψ hf
    simp only [one_mul, mul_one] at hc2
    have hlap := laplaceBeltramiCoord_sphericalMap_coord hr hθ m
    rw [laplaceBeltramiCoord_spherical hr hθ hf] at hlap
    have halg {a b c x y0 y1 y2 z0 z1 z2 u0 u1 u2 v0 v1 v2 : ℂ} (h0 : y0 - x * z0 = u0 + v0)
        (h1 : y1 - x * z1 = u1 + v1) (h2 : y2 - x * z2 = u2 + v2) (hs : a * v0 + b * v1 + c * v2
          = 0) : a * y0 + b * y1 + c * y2 - x * (a * z0 + b * z1 + c * z2) = a * u0 + b * u1 +
          c * u2 := by linear_combination a * h0 + b * h1 + c * h2 + hs
    have hcomm_Δ : laplaceBeltramiCoord sphericalMap (fun y ↦ ψ y * (sphericalMap y m : ℂ)) q -
        (sphericalMap q m : ℂ) * laplaceBeltramiCoord sphericalMap ψ q = 2 * (coordinateDeriv [0]
          ψ q * (contravariantBasis sphericalMap 0 q m : ℂ) + coordinateDeriv [1] ψ q *
          (contravariantBasis sphericalMap 1 q m : ℂ) + coordinateDeriv [2] ψ q *
          (contravariantBasis sphericalMap 2 q m : ℂ)) := by
      rw [laplaceBeltramiCoord_spherical hr hθ (hψ.mul hf), laplaceBeltramiCoord_spherical hr hθ
          hψ, halg hc0 hc1 hc2 (by linear_combination ψ q * hlap),
        coordDeriv_ofReal_sphericalMap m 0 q, coordDeriv_ofReal_sphericalMap m 1 q,
        coordDeriv_ofReal_sphericalMap m 2 q, covariantBasis_sphericalMap_zero,
        covariantBasis_sphericalMap_one, covariantBasis_sphericalMap_two,
        contravariantBasis_sphericalMap_zero hr hθ, contravariantBasis_sphericalMap_one hr hθ,
        contravariantBasis_sphericalMap_two hr hθ]
      simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
      field_simp [hrc, hθc]
    simp only [PiLp.smul_apply, smul_eq_mul, vecScalarComm_apply, posVecMul_apply,
      hamiltonian_def, momVec_apply, Fin.sum_univ_three]
    rw [eq_add_of_sub_eq' hcomm_Δ]
    simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    field_simp [hhc, hmc, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  refine ⟨hA.trans (Eq.symm ?_), ?_⟩ <;>
  · rw [(vanishing_sum_spherical hr hθ).1, toComplexVec_zero, smul_zero, smul_zero, add_zero]
    ext m; rw [momVec_apply, Fin.sum_univ_three]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, toComplexVec_apply]; ring

end LaplacianAndHeisenberg

/-! ### Hermitian vector and canonical scalar momenta in spherical coordinates -/
section HermitianAndCanonicalMomenta

private lemma pd_spherical_vol_components (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv 0 (fun y ↦ s * (y 0 ^ 2 * Real.sin (y 1))) q = s * (2 * q 0 * Real.sin (q 1)) ∧
      partialDeriv 1 (fun y ↦ s * (y 0 ^ 2 * Real.sin (y 1))) q =
        s * (q 0 ^ 2 * Real.cos (q 1)) := by
  have h (i : Fin 3) : partialDeriv i (fun y ↦ s * (y 0 ^ 2 * Real.sin (y 1))) q =
      s * ((if (0 : Fin 3) = i then 2 * q 0 else 0) * Real.sin (q 1) +
        q 0 ^ 2 * (if (1 : Fin 3) = i then Real.cos (q 1) else 0)) := by
    rw [partialDeriv_const_mul, partialDeriv_mul (diff_sq_coord 0 q) (diff_sin_coord 1 q) i,
      pd_sin, pd_sq_coord]
  exact ⟨by rw [h 0]; simp only [ite_true, ite_false, Fin.reduceEq]; ring,
    by rw [h 1]; simp only [ite_true, ite_false, Fin.reduceEq]; ring⟩
private lemma pd_spherical_weight {q : EuclideanSpace ℝ (Fin 3)} (hθ : Real.sin (q 1) ≠ 0) :
    ∃ s : ℝ, s ≠ 0 ∧ volumeFactor sphericalMap q = s * (q 0 ^ 2 * Real.sin (q 1)) ∧
      partialDeriv 0 (volumeFactor sphericalMap) q = s * (2 * q 0 * Real.sin (q 1)) ∧
      partialDeriv 1 (volumeFactor sphericalMap) q = s * (q 0 ^ 2 * Real.cos (q 1)) := by
  obtain ⟨s, hs0, hvol_ev⟩ := volumeFactor_sphericalMap_eventuallyEq hθ
  obtain ⟨h0, h1⟩ := pd_spherical_vol_components s q
  exact ⟨s, hs0, hvol_ev.eq_of_nhds, by rwa [partialDeriv_congr_eventuallyEq hvol_ev 0],
    by rwa [partialDeriv_congr_eventuallyEq hvol_ev 1]⟩
private lemma cd_vol_contrabasis_all {q : EuclideanSpace ℝ (Fin 3)}
    (hr : q 0 ≠ 0) (hθ : Real.sin (q 1) ≠ 0) : ∃ s : ℝ, s ≠ 0 ∧
      volumeFactor sphericalMap q = s * (q 0 ^ 2 * Real.sin (q 1)) ∧
      coordinateDeriv [0] (fun y ↦ volumeFactor sphericalMap y • contravariantBasis sphericalMap 0
        y) q = (s * (2 * q 0 * Real.sin (q 1))) • sphericalEr q ∧
      coordinateDeriv [1] (fun y ↦ volumeFactor sphericalMap y • contravariantBasis sphericalMap 1
        y) q = (s * q 0 * Real.cos (q 1)) • sphericalEtheta q - (s * q 0 * Real.sin (q 1)) •
          sphericalEr q ∧
      coordinateDeriv [2] (fun y ↦ volumeFactor sphericalMap y • contravariantBasis sphericalMap 2
        y) q = -(s * q 0) • (Real.sin (q 1) • sphericalEr q + Real.cos (q 1) •
          sphericalEtheta q) := by
  obtain ⟨s, hs0, hvol_ev⟩ := volumeFactor_sphericalMap_eventuallyEq hθ
  obtain ⟨hy0, hyθ⟩ := eventually_spherical_nonzero hr hθ
  refine ⟨s, hs0, hvol_ev.eq_of_nhds, ?_, ?_, ?_⟩
  · rw [coordinateDeriv_congr_eventuallyEq (g := fun y ↦ (s * (y 0 ^ 2 * Real.sin (y 1))) •
        sphericalEr y) (by
          filter_upwards [hvol_ev, hy0, hyθ] with y hv h0 h1
          rw [hv, contravariantBasis_sphericalMap_zero h0 h1]) 0,
      coordinateDeriv_smul_vec 0 (((diff_sq_coord 0 q).fun_mul (diff_sin_coord 1 q)).const_mul s)
        (diff_cd contDiff_sphericalEr q), coordinateDeriv_zero_sphericalEr, smul_zero, add_zero,
      (pd_spherical_vol_components s q).1]
  · rw [coordinateDeriv_congr_eventuallyEq (g := fun y ↦ (s * (y 0 * Real.sin (y 1))) •
        sphericalEtheta y) (by
          filter_upwards [hvol_ev, hy0, hyθ] with y hv h0 h1
          rw [hv, contravariantBasis_sphericalMap_one h0 h1, smul_smul]; congr 1; field_simp [h0])
        1, coordinateDeriv_smul_vec 1 (((diff_coord 0 q).fun_mul (diff_sin_coord 1 q)).const_mul s)
        (diff_cd contDiff_sphericalEtheta q), coordinateDeriv_one_sphericalEtheta, smul_neg,
      partialDeriv_const_mul, partialDeriv_mul (diff_coord 0 q) (diff_sin_coord 1 q) 1,
      partialDeriv_coord, pd_sin]; simp [sub_eq_add_neg, mul_assoc]
  · rw [coordinateDeriv_congr_eventuallyEq (g := fun y ↦ (s * y 0) • sphericalEphi y)
        (by filter_upwards [hvol_ev, hy0, hyθ] with y hv h0 h1
            rw [hv, contravariantBasis_sphericalMap_two h0 h1, smul_smul]
            congr 1; field_simp [h0, h1]) 2,
      coordinateDeriv_smul_vec 2 ((diff_coord 0 q).const_mul s) (diff_cd contDiff_sphericalEphi q),
      coordinateDeriv_two_sphericalEphi, partialDeriv_const_mul, partialDeriv_coord]
    simp [neg_smul, add_comm]

/-- Explicit Hermitian radial vector momentum component in spherical coordinates:
`p_r^H ψ = -i ħ (∂_r ψ • ê_r + r⁻¹ • ψ • ê_r)`. -/
theorem hermitianMomVecComp_spherical_r (hbar : ℝ) {ψ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {q : EuclideanSpace ℝ (Fin 3)} (hr : q 0 ≠ 0) (hθ : Real.sin (q 1) ≠ 0) :
    hermitianMomVecComp hbar sphericalMap 0 ψ q =
      (-Complex.I * (hbar : ℂ)) • (coordinateDeriv [0] ψ q • toComplexVec (sphericalEr q) +
        (((q 0)⁻¹ : ℝ) : ℂ) • (ψ q • toComplexVec (sphericalEr q))) := by
  obtain ⟨s, hs0, hvol_q, hcd, _, _⟩ := cd_vol_contrabasis_all hr hθ
  have ⟨hrc, hθc⟩ := ofReal_ne2 hr hθ; have hsc := Complex.ofReal_ne_zero.mpr hs0
  rw [hermitianMomVecComp_def, contravariantBasis_sphericalMap_zero hr hθ, hcd, hvol_q]; ext m
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, toComplexVec_apply, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]; field_simp [hrc, hθc, hsc]

/-- Explicit Hermitian polar vector momentum component in spherical coordinates:
`p_θ^H ψ = -i ħ (r⁻¹ ∂_θ ψ ê_θ + (2r)⁻¹ cot θ ψ ê_θ - (2r)⁻¹ ψ ê_r)`. -/
theorem hermitianMomVecComp_spherical_theta (hbar : ℝ) {ψ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {q : EuclideanSpace ℝ (Fin 3)} (hr : q 0 ≠ 0) (hθ : Real.sin (q 1) ≠ 0) :
    hermitianMomVecComp hbar sphericalMap 1 ψ q = (-Complex.I * (hbar : ℂ)) •
      (((q 0)⁻¹ : ℂ) • (coordinateDeriv [1] ψ q • toComplexVec (sphericalEtheta q)) +
        (((2 * q 0)⁻¹ * (Real.cos (q 1) / Real.sin (q 1)) : ℝ) : ℂ) •
          (ψ q • toComplexVec (sphericalEtheta q)) -
        (((2 * q 0)⁻¹ : ℝ) : ℂ) • (ψ q • toComplexVec (sphericalEr q))) := by
  obtain ⟨s, hs0, hvol_q, _, hcd, _⟩ := cd_vol_contrabasis_all hr hθ
  have ⟨hrc, hθc⟩ := ofReal_ne2 hr hθ; have hsc := Complex.ofReal_ne_zero.mpr hs0
  rw [hermitianMomVecComp_def, contravariantBasis_sphericalMap_one hr hθ, hcd, hvol_q]; ext m
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, toComplexVec_apply,
    Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_ofNat]; field_simp [hrc, hθc, hsc]; ring

/-- Explicit Hermitian azimuthal vector momentum component in spherical coordinates:
`p_φ^H ψ = -i ħ ((r sin θ)⁻¹ ∂_φ ψ ê_φ - (2r)⁻¹ ψ ê_r - (2r)⁻¹ cot θ ψ ê_θ)`. -/
theorem hermitianMomVecComp_spherical_phi (hbar : ℝ) {ψ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {q : EuclideanSpace ℝ (Fin 3)} (hr : q 0 ≠ 0) (hθ : Real.sin (q 1) ≠ 0) :
    hermitianMomVecComp hbar sphericalMap 2 ψ q = (-Complex.I * (hbar : ℂ)) •
      (((q 0 * Real.sin (q 1))⁻¹ : ℂ) • (coordinateDeriv [2] ψ q •
          toComplexVec (sphericalEphi q)) -
        (((2 * q 0)⁻¹ : ℝ) : ℂ) • (ψ q • toComplexVec (sphericalEr q)) -
        (((2 * q 0)⁻¹ * (Real.cos (q 1) / Real.sin (q 1)) : ℝ) : ℂ) •
          (ψ q • toComplexVec (sphericalEtheta q))) := by
  obtain ⟨s, hs0, hvol_q, _, _, hcd⟩ := cd_vol_contrabasis_all hr hθ
  have ⟨hrc, hθc⟩ := ofReal_ne2 hr hθ; have hsc := Complex.ofReal_ne_zero.mpr hs0
  rw [hermitianMomVecComp_def, contravariantBasis_sphericalMap_two hr hθ, hcd, hvol_q]; ext m
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, toComplexVec_apply,
    Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_ofNat]; field_simp [hrc, hθc, hsc]; ring

/-- The sum of the three spherical Hermitian vector momentum components reproduces the full
momentum operator: `p_r^H + p_θ^H + p_φ^H = p`. -/
theorem hermitianMomVecComp_spherical_sum (hbar : ℝ) {ψ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {q : EuclideanSpace ℝ (Fin 3)} (hr : q 0 ≠ 0) (hθ : Real.sin (q 1) ≠ 0) :
    hermitianMomVecComp hbar sphericalMap 0 ψ q + hermitianMomVecComp hbar sphericalMap 1 ψ q +
        hermitianMomVecComp hbar sphericalMap 2 ψ q = momVec hbar sphericalMap ψ q := by
  ext m; have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v m : ℂ))
    (vanishing_sum_spherical hr hθ).1
  simp only [PiLp.add_apply, PiLp.zero_apply, Complex.ofReal_add, Complex.ofReal_zero] at hc
  rw [PiLp.add_apply, PiLp.add_apply, hermitianMomVecComp_apply, hermitianMomVecComp_apply,
    hermitianMomVecComp_apply, momVec_apply, Fin.sum_univ_three]
  linear_combination (-Complex.I * (hbar : ℂ)) * (2 * (volumeFactor sphericalMap q : ℂ))⁻¹ *
    ψ q * hc

/-- Explicit spherical canonical radial momentum `p_r^H = -i ħ (∂_r + r⁻¹)`. -/
theorem canonMom_spherical_r (hbar : ℝ) {ψ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {q : EuclideanSpace ℝ (Fin 3)} (hr : q 0 ≠ 0) (hθ : Real.sin (q 1) ≠ 0) :
    canonMom hbar sphericalMap 0 ψ q =
      (-Complex.I * (hbar : ℂ)) * (coordinateDeriv [0] ψ q + (((q 0)⁻¹ : ℝ) : ℂ) * ψ q) := by
  obtain ⟨s, hs0, hvol_q, hpd, _⟩ := pd_spherical_weight hθ
  rw [canonMom_def, symDeriv_def, hvol_q, hpd]; congr 1; congr 2; norm_cast
  field_simp [hr, hθ, hs0]

/-- Explicit spherical canonical polar momentum `p_θ^H = -i ħ (∂_θ + (1 / 2) cot θ)`. -/
theorem canonMom_spherical_theta (hbar : ℝ) {ψ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {q : EuclideanSpace ℝ (Fin 3)} (hr : q 0 ≠ 0) (hθ : Real.sin (q 1) ≠ 0) :
    canonMom hbar sphericalMap 1 ψ q = (-Complex.I * (hbar : ℂ)) * (coordinateDeriv [1] ψ q +
      (((2⁻¹ * (Real.cos (q 1) / Real.sin (q 1))) : ℝ) : ℂ) * ψ q) := by
  obtain ⟨s, hs0, hvol_q, _, hpd⟩ := pd_spherical_weight hθ
  rw [canonMom_def, symDeriv_def, hvol_q, hpd]; congr 1; congr 2; norm_cast
  field_simp [hr, hθ, hs0]

/-- Explicit spherical canonical azimuthal momentum `p_φ^H = -i ħ ∂_φ`. -/
theorem canonMom_spherical_phi (hbar : ℝ) {ψ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {q : EuclideanSpace ℝ (Fin 3)} (hr : q 0 ≠ 0) (hθ : Real.sin (q 1) ≠ 0) :
    canonMom hbar sphericalMap 2 ψ q = (-Complex.I * (hbar : ℂ)) * coordinateDeriv [2] ψ q := by
  have hJ := jacobianDet_sphericalMap_ne_zero hr hθ
  have hΦ : ContDiffAt ℝ 2 sphericalMap q := contDiff_sphericalMap.contDiffAt.of_le (by norm_num)
  have hchris : ∑ j : Fin 3, christoffelSecond sphericalMap j 2 j q = 0 := by
    rw [Fin.sum_univ_three, christoffelSecond_def, christoffelSecond_def, christoffelSecond_def,
      contravariantBasis_sphericalMap_zero hr hθ, contravariantBasis_sphericalMap_one hr hθ,
      contravariantBasis_sphericalMap_two hr hθ,
      (funext covariantBasis_sphericalMap_zero : covariantBasis sphericalMap 0 = _),
      (funext covariantBasis_sphericalMap_one : covariantBasis sphericalMap 1 = _),
      (funext covariantBasis_sphericalMap_two : covariantBasis sphericalMap 2 = _),
      coordinateDeriv_two_sphericalEr, coordinateDeriv_smul_vec 2 (diff_coord 0 q)
        (diff_cd contDiff_sphericalEtheta q), coordinateDeriv_smul_vec 2 ((diff_coord 0 q).fun_mul
        (diff_sin_coord 1 q)) (diff_cd contDiff_sphericalEphi q), partialDeriv_mul (diff_coord 0 q)
        (diff_sin_coord 1 q) 2, partialDeriv_coord, pd_sin, coordinateDeriv_two_sphericalEtheta,
      coordinateDeriv_two_sphericalEphi]
    simp [real_inner_smul_left, real_inner_smul_right, inner_add_right, inner_neg_right,
      inner_sphericalEr_sphericalEphi, inner_sphericalEtheta_sphericalEphi,
      (real_inner_comm (sphericalEr q) _).trans (inner_sphericalEr_sphericalEphi q),
      (real_inner_comm (sphericalEtheta q) _).trans (inner_sphericalEtheta_sphericalEphi q)]
  have hpd := (mul_eq_zero.mp (hchris ▸ voss_weyl_identity hΦ hJ 2)).resolve_left
    (inv_ne_zero (volumeFactor_ne_zero (hΦ.differentiableAt (by norm_num)) hJ))
  rw [canonMom_def, symDeriv_def, hpd]; simp

private lemma sum_mul_ofReal_inner {D : ℕ} (a : ℂ) (u v : EuclideanSpace ℝ (Fin D)) :
    (∑ m : Fin D, a * ((u m : ℂ) * (v m : ℂ))) = a * (⟪u, v⟫_ℝ : ℂ) := by
  rw [← Finset.mul_sum, ← complexDot_toComplexVec, complexDot_def]; simp [toComplexVec_apply]
private lemma differentiableAt_volumeFactor {D : ℕ}
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ q) (hJ : jacobianDet Φ q ≠ 0) :
    DifferentiableAt ℝ (volumeFactor Φ) q := by
  have hΦe : ∀ᶠ y in nhds q, DifferentiableAt ℝ Φ y :=
    (hΦ.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hJd := differentiableAt_jacobianDet hΦ
  rcases lt_or_gt_of_ne hJ with h | h
  · exact hJd.neg.congr_of_eventuallyEq <| (hΦe.and (hJd.continuousAt.eventually
      (isOpen_Iio.mem_nhds h))).mono fun _ ⟨h1, h2⟩ ↦ (volumeFactor_eq_abs h1).trans (abs_of_neg h2)
  · exact hJd.congr_of_eventuallyEq <| (hΦe.and (hJd.continuousAt.eventually
      (isOpen_Ioi.mem_nhds h))).mono fun _ ⟨h1, h2⟩ ↦ (volumeFactor_eq_abs h1).trans (abs_of_pos h2)
private lemma canonMom_eq_symDotProj_general {D : ℕ} (hbar : ℝ)
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {ψ : EuclideanSpace ℝ (Fin D) → ℂ} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ q) (hJ : jacobianDet Φ q ≠ 0) (hψ : DifferentiableAt ℝ ψ q)
    (a : Fin D) :
    canonMom hbar Φ a ψ q = symDotProj (fun y ↦ toComplexVec (covariantBasis Φ a y))
      (hermitianMomVecComp hbar Φ a) ψ q := by
  have hΦd := hΦ.differentiableAt (by norm_num); have hud := differentiableAt_covariantBasis hΦ a
  set u := covariantBasis Φ a q; set u' := contravariantBasis Φ a q
  set du := coordinateDeriv [a] (covariantBasis Φ a) q; set c := -Complex.I * (hbar : ℂ)
  set dw := coordinateDeriv [a] (fun y ↦ volumeFactor Φ y • contravariantBasis Φ a y) q
  have h_ui : ⟪u, u'⟫_ℝ = 1 := by simp [u, u', inner_covariantBasis_contravariantBasis hΦd hJ a a]
  have h_dinv : ⟪u, coordinateDeriv [a] (contravariantBasis Φ a) q⟫_ℝ =
      -christoffelSecond Φ a a a q := by
    rw [partialDeriv_contravariantBasis hΦ hJ a a, inner_neg_right, inner_sum]; dsimp only [u]
    simp [real_inner_smul_right, inner_covariantBasis_contravariantBasis hΦd hJ a]
  have h_udw : ⟪u, dw⟫_ℝ = partialDeriv a (volumeFactor Φ) q -
      volumeFactor Φ q * christoffelSecond Φ a a a q := by
    rw [show dw = _ from coordinateDeriv_smul_vec a (differentiableAt_volumeFactor hΦ hJ)
        (differentiableAt_contravariantBasis hΦ hJ a), inner_add_right, real_inner_smul_right,
      real_inner_smul_right, h_ui, h_dinv]; ring
  have hcd : ∀ m : Fin D, coordinateDeriv [a] (fun y ↦ (covariantBasis Φ a y m : ℂ) * ψ y) q =
      (du m : ℂ) * ψ q + (u m : ℂ) * coordinateDeriv [a] ψ q := fun m ↦ by
    have hum : DifferentiableAt ℝ (fun y ↦ (covariantBasis Φ a y m : ℂ)) q := Complex.ofRealCLM
      |>.differentiableAt.comp q ((EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt.comp q hud)
    rw [coordinateDeriv_mul_complex hum hψ a, coordDeriv_ofReal_vec_comp hud a m]
  rw [symDotProj_def, hermitianMomVecComp_def, complexDot_smul_right, complexDot_add_right,
    complexDot_smul_right, complexDot_toComplexVec, h_ui, complexDot_smul_right,
    complexDot_smul_right, complexDot_toComplexVec]
  simp_rw [show ∀ m : Fin D, hermitianMomVecComp hbar Φ a (fun y ↦ toComplexVec
      (covariantBasis Φ a y) m * ψ y) q m = (c * ψ q * ((du m : ℂ) * (u' m : ℂ)) +
        c * coordinateDeriv [a] ψ q * ((u m : ℂ) * (u' m : ℂ))) +
        c * (((2 * volumeFactor Φ q)⁻¹ : ℝ) : ℂ) * ψ q * ((u m : ℂ) * (dw m : ℂ)) from
    fun m ↦ by simp only [toComplexVec_apply, hermitianMomVecComp_apply, hcd,
      Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring,
    Finset.sum_add_distrib, sum_mul_ofReal_inner]
  rw [real_inner_comm u' du, ← christoffelSecond_def Φ a a a q, h_ui, h_udw, canonMom_def,
    symDeriv_def]
  simp only [c, Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr (volumeFactor_ne_zero hΦd hJ)]; ring

/-- Symmetrized covariant projection reproduces all three canonical spherical momenta
`p_i^H = (1 / 2) (u_i · p_i^H + p_i^H · u_i)`. -/
theorem canonMom_spherical_eq_symDotProj (hbar : ℝ) {ψ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {q : EuclideanSpace ℝ (Fin 3)} (hr : q 0 ≠ 0) (hθ : Real.sin (q 1) ≠ 0)
    (hψ : DifferentiableAt ℝ ψ q) (a : Fin 3) :
    canonMom hbar sphericalMap a ψ q = symDotProj
      (fun y ↦ toComplexVec (covariantBasis sphericalMap a y))
      (hermitianMomVecComp hbar sphericalMap a) ψ q :=
  canonMom_eq_symDotProj_general hbar (contDiff_sphericalMap.contDiffAt.of_le (by norm_num))
    (jacobianDet_sphericalMap_ne_zero hr hθ) hψ a

end HermitianAndCanonicalMomenta
end Papers.arxiv_2606_24572
end
