module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beldjilali Gherici, Bayour Benaoumeur,
   Bouzir Habib, "Torse-forming vector field with certain deformations", arXiv:2602.00112 (v1),
   https://arxiv.org/abs/2602.00112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00112.DIsometricDeformation

import PaperLib.Geometry.TorseForming.DiagonalMetric

/-!
# Concrete Counterexamples and Witnesses for $\mathcal{D}$-Isometric Deformations

This module provides concrete three-dimensional counterexamples and non-vacuity witnesses on
`EuclideanSpace ℝ (Fin 3)` accompanying Section 2.2 of Beldjilali Gherici, Bayour Benaoumeur, and
Bouzir Habib, *Torse-forming vector field with certain deformations* (`arXiv:2602.00112v1`),
verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_00112.exists_properTorseForming_addFlatSq_not_isParallel`: counterexample
  on hyperbolic 3-space in horospherical coordinates showing that a proper torse-forming vector
  field `V` satisfying `ω(V) = e^{2ρ}`, `V(ρ) V - e^{2ρ} grad_g ρ = 0`, and `V(ρ) = 0` need not
  become parallel on `(M, ḡ)` when `f ≠ 0`.
- `Papers.arxiv_2602_00112.exists_isParallelVectorField_addFlatSq`: concrete non-vacuity witness
  for `isParallelVectorField_addFlatSq_of_grad_eq` on flat `ℝ³`.
- `Papers.arxiv_2602_00112.exists_leviCivitaConnection_addFlatSq_self_ne_literal`: concrete
  counterexample on `EuclideanSpace ℝ (Fin 3)` refuting the literal Eq. `\label{Eq240}` coefficient
  `e^{2ρ} / (1 + e^{2ρ})` on `dρ(X)`.

## Source correspondence

- `TorseForming_Deformation.tex` (`arXiv:2602.00112v1`), Section 2.2:
  - Eq. `\label{Eq240}` (line 326): `exists_leviCivitaConnection_addFlatSq_self_ne_literal`.
  - Theorem 2.4 (`\label{Eq260}`, lines 346–350):
    `exists_properTorseForming_addFlatSq_not_isParallel`, `exists_isParallelVectorField_addFlatSq`.

## Formalization notes

- `exists_leviCivitaConnection_addFlatSq_self_ne_literal` exhibits a proper torse-forming witness on
  `EuclideanSpace ℝ (Fin 3)` refuting the literal Eq. `\label{Eq240}` coefficient
  `e^{2ρ}/(1 + e^{2ρ})` on `dρ(X)` (the combined coefficient is `(1 + 2 e^{2ρ})/(1 + e^{2ρ})`, as
  proved in `leviCivitaConnection_addFlatSq_self`).
- `exists_properTorseForming_addFlatSq_not_isParallel` exhibits a proper torse-forming witness on
  hyperbolic 3-space in horospherical coordinates satisfying `ω(V) = e^{2ρ}`,
  `V(ρ) V - e^{2ρ} grad_g ρ = 0`, and `V(ρ) = 0` that is not parallel on `(M, ḡ)` because
  `f = 1 ≠ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00112

open Bundle ContMDiffRiemannianMetric Manifold VectorField
open scoped Bundle ContDiff Manifold Topology

section Examples

private def horosphericalScale (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if i = 0 then 1 else Real.exp (x 0)

private lemma contMDiff_horosphericalScale (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (horosphericalScale i) := by
  have hp : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  fin_cases i
  · exact contMDiff_const
  · exact hp.exp.contMDiff
  · exact hp.exp.contMDiff

private lemma horosphericalScale_ne_zero (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    horosphericalScale i x ≠ 0 := by
  fin_cases i <;> simp [horosphericalScale, Real.exp_ne_zero]

/-- Concrete counterexample on hyperbolic 3-space in horospherical coordinates
$dx_0^2 + e^{2x_0}(dx_1^2 + dx_2^2)$ showing that a proper torse-forming vector field `V`
satisfying $\omega(V) = e^{2\rho}$, $V(\rho) V - e^{2\rho}\mathrm{grad}\rho = 0$, and
$V(\rho) = 0$ need not become parallel under $\bar{g} = g + \omega \otimes \omega$ when the
concircularity relation $f = \frac{1 + 2e^{2\rho}}{1 + e^{2\rho}} V(\rho)$ fails. -/
theorem exists_properTorseForming_addFlatSq_not_isParallel :
    ∃ (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) x))
      (f ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (θ : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x →L[ℝ] ℝ)
      (V : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x)
      (hV : CMDiff ∞ (T% V)),
      g.IsProperTorseFormingWith f θ V ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), g.flat V x (V x) = Real.exp (2 * ρ x)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        mvfderiv (𝓡 3) ρ x (V x) • V x - Real.exp (2 * ρ x) • g.mgradient ρ x = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), mvfderiv (𝓡 3) ρ x (V x) = 0) ∧
      ¬ (g.addFlatSq V hV).IsParallelVectorField V := by
  let g := diagonalRiemannianMetric horosphericalScale
    contMDiff_horosphericalScale horosphericalScale_ne_zero
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
  let θ : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x →L[ℝ] ℝ :=
    fun x ↦ -mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x
  let V : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x :=
    fun x ↦ diagonalFrame horosphericalScale 0 x
  have hV : CMDiff ∞ (T% V) :=
    contMDiff_diagonalFrame contMDiff_horosphericalScale horosphericalScale_ne_zero 0
  have hproj : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff
  have hθ_smooth : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x (θ x)) := by
    refine ((contMDiff_const (c := (-1 : ℝ))).smul_section
      (g.contMDiff_mvfderiv_section hproj)).congr fun x ↦ ?_
    dsimp only [TotalSpace.mk', θ]
    congr 1
    ext u
    simp
  have hθV : ∀ x : EuclideanSpace ℝ (Fin 3), θ x (V x) = -1 := fun x ↦ by
    dsimp only [θ, V]
    rw [neg_apply, mvfderiv_diagonalFrame]
    have hs0 : horosphericalScale 0 x = 1 := rfl
    rw [hs0, coordPartial_coord, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    norm_num
  have hθ_other : ∀ (x : EuclideanSpace ℝ (Fin 3)) {i : Fin 3}, i ≠ 0 →
      θ x (diagonalFrame horosphericalScale i x) = 0 := fun x i hi ↦ by
    dsimp only [θ]
    rw [neg_apply, mvfderiv_diagonalFrame, coordPartial_coord,
      ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
    ring
  have htf_eq : ∀ (x : EuclideanSpace ℝ (Fin 3)) (u : TangentSpace (𝓡 3) x),
      g.leviCivitaConnection V x u = f x • u + θ x u • V x := by
    intro x u
    refine DFunLike.congr_fun
      (clm_ext_diagonalFrame contMDiff_horosphericalScale horosphericalScale_ne_zero
        (L₁ := g.leviCivitaConnection V x)
        (L₂ := f x • ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) x) +
          (θ x).smulRight (V x)) fun i ↦ ?_) u
    have hs0 : horosphericalScale 0 = fun _ ↦ 1 := rfl
    have hs1 : horosphericalScale 1 = fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (y 0) := rfl
    have hs2 : horosphericalScale 2 = fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (y 0) := rfl
    have hexp0 : coordPartial 0 (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (y 0)) x =
        Real.exp (x 0) := by
      rw [coordPartial_comp_coord_eq Real.differentiableAt_exp, Real.deriv_exp,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
    · have h00 : g.leviCivitaConnection V x (diagonalFrame horosphericalScale 0 x) = 0 := by
        dsimp only [g]
        rw [leviCivitaConnection_def, leviCivitaConnection_diagonalFrame_zero_zero, hs0]
        simp
      rw [h00, hθV x]
      simp [f, V]
    · have h01 : g.leviCivitaConnection V x (diagonalFrame horosphericalScale 1 x) =
          diagonalFrame horosphericalScale 1 x := by
        dsimp only [g]
        rw [leviCivitaConnection_def, leviCivitaConnection_diagonalFrame_zero_one, hs1, hs0, hexp0]
        simp [Real.exp_ne_zero]
      rw [h01, hθ_other x (by decide)]
      simp [f]
    · have h02 : g.leviCivitaConnection V x (diagonalFrame horosphericalScale 2 x) =
          diagonalFrame horosphericalScale 2 x := by
        dsimp only [g]
        rw [leviCivitaConnection_def, leviCivitaConnection_diagonalFrame_zero_two, hs2, hs0, hexp0]
        simp [Real.exp_ne_zero]
      rw [h02, hθ_other x (by decide)]
      simp [f]
  have hp : g.IsProperTorseFormingWith f θ V := by
    rw [g.isProperTorseFormingWith_iff, g.isTorseFormingWith_iff]
    refine ⟨⟨hV, contMDiff_const, hθ_smooth, htf_eq⟩,
      fun h0 ↦ one_ne_zero (congrFun h0 0), Set.univ, isOpen_univ, dense_univ, fun x _ h0 ↦ ?_⟩
    have h1 := congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ ↦ L (V x)) h0
    rw [hθV x, zero_apply] at h1
    norm_num at h1
  have hρ : ∀ x : EuclideanSpace ℝ (Fin 3), g.flat V x (V x) = Real.exp (2 * ρ x) := by
    intro x
    rw [flat_apply]
    dsimp only [g, V, ρ]
    rw [diagonalRiemannianMetric_inner_diagonalFrame]
    simp
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 3),
      mvfderiv (𝓡 3) ρ x (V x) • V x - Real.exp (2 * ρ x) • g.mgradient ρ x = 0 := by
    intro x
    simp [ρ]
  have hVρ : ∀ x : EuclideanSpace ℝ (Fin 3), mvfderiv (𝓡 3) ρ x (V x) = 0 := by
    intro x
    simp [ρ]
  refine ⟨g, f, ρ, θ, V, hV, hp, hρ, hgrad, hVρ, fun hpar ↦ ?_⟩
  rw [(g.addFlatSq V hV).isParallelVectorField_def] at hpar
  have htf := isTorseFormingWith_addFlatSq_of_grad_eq g hV hp.isTorseFormingWith hρ hgrad
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hVne : ∀ x : EuclideanSpace ℝ (Fin 3), V x ≠ 0 := g.ne_zero_of_flat_self_eq_exp_two_mul hρ
  obtain ⟨hf0, -⟩ := htf.unique hdim hVne hpar
  exact hp.scalar_ne_zero hf0

/-- Concrete non-vacuity witness for `isParallelVectorField_addFlatSq_of_grad_eq`: on
`EuclideanSpace ℝ (Fin 3)` equipped with the flat Euclidean metric, the constant unit vector field
`V = ∂_x` (`f = 0`, `θ = 0`, `ρ = 0`) satisfies all hypotheses of Theorem 2.4 (Part 3) and is
parallel with respect to $\bar{g} = g + \omega \otimes \omega$. -/
theorem exists_isParallelVectorField_addFlatSq :
    let g := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)
    ∃ (f ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (θ : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x →L[ℝ] ℝ)
      (V : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x)
      (hV : CMDiff ∞ (T% V)),
      g.IsTorseFormingWith f θ V ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), g.flat V x (V x) = Real.exp (2 * ρ x)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        mvfderiv (𝓡 3) ρ x (V x) • V x - Real.exp (2 * ρ x) • g.mgradient ρ x = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        f x = ((1 + 2 * Real.exp (2 * ρ x)) / (1 + Real.exp (2 * ρ x))) *
          mvfderiv (𝓡 3) ρ x (V x)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), mvfderiv (𝓡 3) ρ x (V x) = 0) ∧
      (g.addFlatSq V hV).IsParallelVectorField V := by
  let g := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)
  let V : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x :=
    fun x ↦ (tangentSpaceCastModel (𝓡 3) x).symm (EuclideanSpace.single (0 : Fin 3) 1)
  have h : g.IsTorseFormingWith 0 0 V := by
    rw [← isParallelVectorField_def]
    exact isParallelVectorField_euclideanConst (F := EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single (0 : Fin 3) 1)
  have hV : CMDiff ∞ (T% V) := h.contMDiff
  have hρ : ∀ x : EuclideanSpace ℝ (Fin 3),
      g.flat V x (V x) = Real.exp (2 * (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x) := by
    intro x
    rw [flat_apply, ofLE_inner]
    change inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = Real.exp (2 * 0)
    rw [PiLp.inner_apply]
    simp
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 3),
      mvfderiv (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x (V x) • V x -
        Real.exp (2 * (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x) •
          g.mgradient (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 := by
    intro x
    have h0 : (0 : EuclideanSpace ℝ (Fin 3) → ℝ) = fun _ ↦ 0 := rfl
    rw [h0]
    simp
  have hf : ∀ x : EuclideanSpace ℝ (Fin 3),
      (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x =
        ((1 + 2 * Real.exp (2 * (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x)) /
          (1 + Real.exp (2 * (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x))) *
          mvfderiv (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x (V x) := by
    intro x
    have h0 : (0 : EuclideanSpace ℝ (Fin 3) → ℝ) = fun _ ↦ 0 := rfl
    rw [h0]
    simp
  have hVρ : ∀ x : EuclideanSpace ℝ (Fin 3),
      mvfderiv (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x (V x) = 0 := by
    intro x
    have h0 : (0 : EuclideanSpace ℝ (Fin 3) → ℝ) = fun _ ↦ 0 := rfl
    rw [h0]
    simp
  exact ⟨0, 0, 0, V, hV, h, hρ, hgrad, hf, hVρ,
    isParallelVectorField_addFlatSq_of_grad_eq g hV h hρ hgrad hf hVρ⟩

private def eq240Scale (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if i = 0 then Real.exp (x 0) else Real.exp (2 * x 0)

private lemma contMDiff_eq240Scale (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (eq240Scale i) := by
  have hp : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  fin_cases i
  · exact hp.exp.contMDiff
  · exact (contDiff_const.mul hp).exp.contMDiff
  · exact (contDiff_const.mul hp).exp.contMDiff

private lemma eq240Scale_ne_zero (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    eq240Scale i x ≠ 0 := by
  fin_cases i <;> simp [eq240Scale, Real.exp_ne_zero]

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin 3)` refuting the literal Eq. `\label{Eq240}`
(`TorseForming_Deformation.tex:326`, `arXiv:2602.00112v1`), where the coefficient on `dρ(X)` is
written as $e^{2\rho} / (1 + e^{2\rho})$ instead of $(1 + 2 e^{2\rho}) / (1 + e^{2\rho})$. With
diagonal metric $e^{2x_0} dx_0^2 + e^{4x_0}(dx_1^2 + dx_2^2)$ and proper torse-forming field
$V = e^{x_0} e_0$ ($f = 2$, $\theta = -dx_0$, $\rho(x) = x_0$), the literal identity fails at
`x = 0`, `u = V 0`. -/
theorem exists_leviCivitaConnection_addFlatSq_self_ne_literal :
    ∃ (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) x))
      (f ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (θ : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x →L[ℝ] ℝ)
      (V : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x)
      (hV : CMDiff ∞ (T% V))
      (x : EuclideanSpace ℝ (Fin 3)) (u : TangentSpace (𝓡 3) x),
      2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      g.IsProperTorseFormingWith f θ V ∧
      (∀ y : EuclideanSpace ℝ (Fin 3), g.flat V y (V y) = Real.exp (2 * ρ y)) ∧
      (g.addFlatSq V hV).leviCivitaConnection V x u ≠
        f x • u +
          ((Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) * mvfderiv (𝓡 3) ρ x u -
            f x * Real.exp (-2 * ρ x) * g.flat V x u) • V x +
          g.flat V x u •
            (mvfderiv (𝓡 3) ρ x (V x) • V x - Real.exp (2 * ρ x) • g.mgradient ρ x) := by
  let g := diagonalRiemannianMetric eq240Scale contMDiff_eq240Scale eq240Scale_ne_zero
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 2
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ y 0
  let c : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ Real.exp (y 0)
  let θ : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x →L[ℝ] ℝ :=
    fun x ↦ -mvfderiv (𝓡 3) ρ x
  let V : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x :=
    fun x ↦ c x • diagonalFrame eq240Scale 0 x
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hc_smooth : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c := hρ_cd.exp.contMDiff
  have hc_diff : ∀ x : EuclideanSpace ℝ (Fin 3), DifferentiableAt ℝ c x := fun x ↦
    ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt).exp
  have hV : CMDiff ∞ (T% V) :=
    hc_smooth.smul_section (contMDiff_diagonalFrame contMDiff_eq240Scale eq240Scale_ne_zero 0)
  have hθ_smooth : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x (θ x)) := by
    refine ((contMDiff_const (c := (-1 : ℝ))).smul_section
      (g.contMDiff_mvfderiv_section hρ_cd.contMDiff)).congr fun x ↦ ?_
    dsimp only [TotalSpace.mk', θ]
    congr 1
    ext u
    simp
  have hθ0 : ∀ x : EuclideanSpace ℝ (Fin 3),
      θ x (diagonalFrame eq240Scale 0 x) = -(Real.exp (x 0))⁻¹ := fun x ↦ by
    dsimp only [θ, ρ]
    rw [neg_apply, mvfderiv_diagonalFrame, coordPartial_coord,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have hs0 : eq240Scale 0 x = Real.exp (x 0) := rfl
    rw [hs0, mul_one]
  have hθ_other : ∀ (x : EuclideanSpace ℝ (Fin 3)) {i : Fin 3}, i ≠ 0 →
      θ x (diagonalFrame eq240Scale i x) = 0 := fun x i hi ↦ by
    dsimp only [θ, ρ]
    rw [neg_apply, mvfderiv_diagonalFrame, coordPartial_coord,
      ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
    ring
  have htf_eq : ∀ (x : EuclideanSpace ℝ (Fin 3)) (u : TangentSpace (𝓡 3) x),
      g.leviCivitaConnection V x u = f x • u + θ x u • V x := by
    intro x u
    refine DFunLike.congr_fun
      (clm_ext_diagonalFrame contMDiff_eq240Scale eq240Scale_ne_zero
        (L₁ := g.leviCivitaConnection V x)
        (L₂ := f x • ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) x) +
          (θ x).smulRight (V x)) fun i ↦ ?_) u
    have hs0 : eq240Scale 0 = fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (y 0) := rfl
    have hs1 : eq240Scale 1 = fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (2 * y 0) := rfl
    have hs2 : eq240Scale 2 = fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (2 * y 0) := rfl
    have hcp_c : ∀ k : Fin 3,
        coordPartial k (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (y 0)) x =
          if k = 0 then Real.exp (x 0) else 0 := fun k ↦ by
      rw [coordPartial_comp_coord_eq Real.differentiableAt_exp, Real.deriv_exp]
    have hcp_2 : coordPartial 0 (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (2 * y 0)) x =
        2 * Real.exp (2 * x 0) := by
      have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ 2 * y 0) x :=
        (differentiableAt_const (2 : ℝ)).mul
          (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt
      rw [coordPartial_exp hd, coordPartial_const_mul, coordPartial_coord,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      ring
    have he1 : Real.exp (x 0) ≠ 0 := Real.exp_ne_zero _
    have he2 : Real.exp (2 * x 0) ≠ 0 := Real.exp_ne_zero _
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
    · have h0 : g.leviCivitaConnection V x (diagonalFrame eq240Scale 0 x) =
          diagonalFrame eq240Scale 0 x := by
        dsimp only [g, V]
        rw [leviCivitaConnection_def,
          leviCivitaConnection_smul_diagonalFrame_zero contMDiff_eq240Scale eq240Scale_ne_zero
            (hc_diff x) 0, hs0]
        simp [c, hcp_c, he1]
      rw [h0, hθ0 x]
      dsimp only [f, V, c]
      rw [smul_smul, neg_mul, inv_mul_cancel₀ he1]
      module
    · have h1 : g.leviCivitaConnection V x (diagonalFrame eq240Scale 1 x) =
          (2 : ℝ) • diagonalFrame eq240Scale 1 x := by
        dsimp only [g, V]
        rw [leviCivitaConnection_def,
          leviCivitaConnection_smul_diagonalFrame_zero contMDiff_eq240Scale eq240Scale_ne_zero
            (hc_diff x) 1, hs1, hs0, hcp_2]
        dsimp only [c]
        rw [hcp_c 1, hcp_c 0]
        simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, zero_div, zero_smul, zero_add]
        congr 1
        field_simp [he1, he2]
      rw [h1, hθ_other x (by decide)]
      simp [f]
    · have h2 : g.leviCivitaConnection V x (diagonalFrame eq240Scale 2 x) =
          (2 : ℝ) • diagonalFrame eq240Scale 2 x := by
        dsimp only [g, V]
        rw [leviCivitaConnection_def,
          leviCivitaConnection_smul_diagonalFrame_zero contMDiff_eq240Scale eq240Scale_ne_zero
            (hc_diff x) 2, hs2, hs0, hcp_2]
        dsimp only [c]
        rw [hcp_c 2, hcp_c 0]
        simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, zero_div, zero_smul, zero_add]
        congr 1
        field_simp [he1, he2]
      rw [h2, hθ_other x (by decide)]
      simp [f]
  have hp : g.IsProperTorseFormingWith f θ V := by
    rw [g.isProperTorseFormingWith_iff, g.isTorseFormingWith_iff]
    refine ⟨⟨hV, contMDiff_const, hθ_smooth, htf_eq⟩,
      fun h0 ↦ by have h := congrFun h0 0; norm_num [f] at h,
      Set.univ, isOpen_univ, dense_univ, fun x _ h0 ↦ ?_⟩
    have h1 := congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ ↦ L (diagonalFrame eq240Scale 0 x)) h0
    rw [hθ0 x, zero_apply] at h1
    exact neg_ne_zero.mpr (inv_ne_zero (Real.exp_ne_zero _)) h1
  have hρ : ∀ y : EuclideanSpace ℝ (Fin 3), g.flat V y (V y) = Real.exp (2 * ρ y) := by
    intro y
    rw [flat_apply]
    dsimp only [g, V, c, ρ]
    simp only [map_smul, smul_apply, smul_eq_mul, diagonalRiemannianMetric_inner_diagonalFrame]
    simp [← Real.exp_add, two_mul]
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  refine ⟨g, f, ρ, θ, V, hV, 0, V 0, hdim, hp, hρ, fun heq ↦ ?_⟩
  rw [leviCivitaConnection_addFlatSq_self g hV hp.isTorseFormingWith hρ 0 (V 0)] at heq
  have h1 := add_left_cancel (add_right_cancel heq)
  have hV0_ne : V 0 ≠ 0 := g.ne_zero_of_flat_self_eq_exp_two_mul hρ 0
  have hsc :
      ((1 + 2 * Real.exp (2 * ρ 0)) / (1 + Real.exp (2 * ρ 0))) * mvfderiv (𝓡 3) ρ 0 (V 0) -
          f 0 * Real.exp (-2 * ρ 0) * g.flat V 0 (V 0) =
        (Real.exp (2 * ρ 0) / (1 + Real.exp (2 * ρ 0))) * mvfderiv (𝓡 3) ρ 0 (V 0) -
          f 0 * Real.exp (-2 * ρ 0) * g.flat V 0 (V 0) :=
    smul_left_injective ℝ hV0_ne h1
  have hdρ0 : mvfderiv (𝓡 3) ρ 0 (V 0) = 1 := by
    dsimp only [V, c, ρ]
    rw [map_smul, smul_eq_mul, mvfderiv_diagonalFrame, coordPartial_coord,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have hs0 : eq240Scale 0 0 = Real.exp ((0 : EuclideanSpace ℝ (Fin 3)) 0) := rfl
    rw [hs0]
    simp
  have hρ0 : ρ 0 = 0 := rfl
  rw [hdρ0, hρ0] at hsc
  norm_num at hsc

end Examples

end Papers.arxiv_2602_00112
