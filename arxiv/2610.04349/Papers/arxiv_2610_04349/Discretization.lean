module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remi Abgrall, Yongle Liu, Mario Ricchiuto,
   "On the involution preserving properties of semi-discrete Active Flux methods on simplex",
   arXiv:2610.04349, https://arxiv.org/abs/2610.04349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.BarycentricCalculus.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.BarycentricCalculus.Stokes
public import PaperLib.NumericalAnalysis.FiniteElement.TriangularMesh.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Active Flux PDE Formulations, Simplicial Cell-Average Evolutions, and Nodal Weight Positivity

Formalization of Section 1.1, Section 3, and Appendix B (`\ref{app:1}`) of R. Abgrall, Y. Liu,
and M. Ricchiuto, *"On the involution preserving properties of semi-discrete Active Flux methods on
simplex"* (`arXiv:2610.04349`, `paperV5.tex`):

1. **Continuous 2D differential identities and PDE systems** (Section 1.1, `\eqref{eq:1}`,
   `\eqref{stokes}`, `\eqref{eq:max1}`, `\eqref{gauss}`, `\eqref{eq:con}`): the 2D scalar-to-vector
   curl `scalarCurlOp`, exact de Rham identities `rot(grad φ) = 0` and `div(curl φ) = 0` for `C²`
   scalar potentials on open planar domains, conservative matrix flux formulations `acousticFlux`
   and `maxwellFlux` equivalent to the first-order acoustic and 2D Maxwell systems, and closed-curve
   circulation and normal-flux integral involutions via the Fundamental Theorem of Calculus.
2. **Semi-discrete Active Flux cell-average and moment evolution identities** (Section 3,
   `\eqref{average}`, `\eqref{381}`): boundary-flux to volume-gradient/curl identities on planar
   triangles for the acoustic velocity and Maxwell magnetic field cell averages, together with the
   higher-order barycentric moment integration-by-parts identities.
3. **Appendix B (`\ref{app:1}`): Symmetry and positive definiteness of nodal weighting matrices**:
   exact spectral decomposition of `acousticDirectionalJacobian n` on its orthonormal eigenbasis
   `r₀, r₊, r₋` with eigenvalues `0, ‖n‖, -‖n‖`, the positive-part upwind matrix `upwindPosPart`,
   interior-vertex cancellation under `∑ t ∈ s, n t = 0`, and unconditional symmetric positive
   definiteness (`Matrix.PosDef`, hence invertibility) of the nodal matrices `acousticNodalMatrix`
   and `maxwellNodalMatrix` at every interior vertex of a conformal planar triangulation with
   `ε = 0` (and with `ε • 1` for `ε > 0` at arbitrary boundary or edge nodes).

## Main declarations

* `Papers.arxiv_2610_04349.scalarCurlOp`,
  `Papers.arxiv_2610_04349.scalarCurl2D_gradient_eq_zero`,
  `Papers.arxiv_2610_04349.pointwiseDiv_scalarCurlOp_eq_zero`,
  `Papers.arxiv_2610_04349.acousticFlux`, `Papers.arxiv_2610_04349.maxwellFlux`,
  `Papers.arxiv_2610_04349.acousticSystem_iff_conservative`,
  `Papers.arxiv_2610_04349.maxwellSystem_iff_conservative`,
  `Papers.arxiv_2610_04349.closedCurveCirculation_const_of_acoustic`,
  `Papers.arxiv_2610_04349.closedCurveNormalFlux_const_of_maxwell`.
* `Papers.arxiv_2610_04349.triangle_boundary_normal_integral_eq_gradient`,
  `Papers.arxiv_2610_04349.triangle_boundary_curl_normal_integral_eq_scalarCurlOp`,
  `Papers.arxiv_2610_04349.barycentricMoment_div_ibp`,
  `Papers.arxiv_2610_04349.barycentricMoment_fluxDiv_ibp`.
* `Papers.arxiv_2610_04349.acousticDirectionalJacobian`,
  `Papers.arxiv_2610_04349.maxwellDirectionalJacobian`,
  `Papers.arxiv_2610_04349.upwindPosPart`, `Papers.arxiv_2610_04349.absJacobian`,
  `Papers.arxiv_2610_04349.two_smul_upwindPosPart_eq_add_absJacobian`,
  `Papers.arxiv_2610_04349.dotProduct_upwindPosPart_mulVec`,
  `Papers.arxiv_2610_04349.sum_upwindPosPart_eq_half_sum_absJacobian`,
  `Papers.arxiv_2610_04349.dotProduct_sum_upwindPosPart_mulVec_of_sum_eq_zero`,
  `Papers.arxiv_2610_04349.acousticNodalMatrix`, `Papers.arxiv_2610_04349.maxwellNodalMatrix`,
  `Papers.arxiv_2610_04349.posDef_acousticNodalWeightMatrix`,
  `Papers.arxiv_2610_04349.posDef_maxwellNodalWeightMatrix`,
  `Papers.arxiv_2610_04349.posDef_sum_upwindPosPart_add_smul_one`,
  `Papers.arxiv_2610_04349.posDef_nodalWeightMatrix_add_eps`.

## Source correspondence

* `paperV5.tex`:
  * Section 1.1 (`lines 57–118`), `\eqref{eq:1}`, `\eqref{stokes}`, `\eqref{eq:max1}`,
    `\eqref{gauss}`, `\eqref{eq:con}`: continuous 2D differential operators, de Rham identities,
    conservative flux formulations, and closed-curve integral involutions.
  * Section 3 (`lines 288–340`, `374–384`, `399`, `434`, `548`), `\eqref{average}`, `\eqref{381}`:
    cell-average boundary flux identities and higher-order moment integration by parts.
  * Appendix B (`\ref{app:1}`, `lines 832–976`), `\eqref{eq:tt}`: directional Jacobians,
    eigenbasis `r₀, r₊, r₋`, positive-part upwind matrix `K_n^+`, interior-vertex cancellation,
    and positive definiteness of nodal weighting matrices for acoustics and 2D Maxwell.

## Formalization Notes

* In Appendix B (`\ref{app:1}`, `paperV5.tex` `lines 865–895`), the sum
  `∑_{K, σ ∈ K} (K_{n_σ}^K)^+ = (1/2) ∑_{K, σ ∈ K} ‖n_σ^K‖ (r_+ ⊗ r_+ + r_- ⊗ r_-)` relies on
  interior-vertex closure `∑_{K, σ ∈ K} n_σ^K = 0` to cancel `(1/2) ∑_{K, σ ∈ K} K_{n_σ}^K`; for
  a single normal `n`, `(K_n)^+ = (K_n + |K_n|)/2` retains `(K_n)/2` and its quadratic form has
  prefactor `1/(2 ‖n‖)` rather than `1/‖n‖`. Likewise, in line 889 of `paperV5.tex`, the overall
  prefactor `1/2` from line 875 is omitted in the displayed quadratic form expansion without
  affecting positivity.
-/

@[expose] public section

namespace Papers.arxiv_2610_04349

open Finset Filter MeasureTheory Set WithLp
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix Topology

/-! ### 1. Continuous 2D Differential Identities and PDE Systems (`\ref{sec:1.1}`) -/

section ContinuousPDE

/-- Two-dimensional scalar-to-vector curl `curl φ = (∂_y φ, -∂_x φ)` on `ℝ²`
(`paperV5.tex`, Section 1, line 57). -/
noncomputable def scalarCurlOp (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.curl2Dₗᵢ (gradient φ x)

theorem scalarCurlOp_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    scalarCurlOp φ x = EuclideanSpace.curl2Dₗᵢ (gradient φ x) := rfl

@[simp, grind =]
theorem scalarCurlOp_apply_zero (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    scalarCurlOp φ x 0 = gradient φ x 1 := rfl

@[simp, grind =]
theorem scalarCurlOp_apply_one (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    scalarCurlOp φ x 1 = -gradient φ x 0 := rfl

private lemma fderiv_gradient_coord {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (i j : Fin 2) :
    fderiv ℝ (gradient φ) x (EuclideanSpace.single i 1) j =
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hfw : ContDiffOn ℝ 1 (fderivWithin ℝ φ U) U :=
    hφ.fderivWithin hU.uniqueDiffOn (by norm_num)
  let Jdual : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap
  have hgp : ContDiffOn ℝ 1 (gradient φ) U :=
    (Jdual.contDiff.comp_contDiffOn hfw).congr fun y hy ↦ by
      simp only [Function.comp_apply, fderivWithin_of_isOpen hU hy]; rfl
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp Jdual
  have hL : ∀ f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)),
      L f = f (EuclideanSpace.single j 1) := fun f ↦ by
    change (Jdual f) j = f (EuclideanSpace.single j 1)
    have hev : ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f,
        EuclideanSpace.single j 1⟫_ℝ = f (EuclideanSpace.single j 1) :=
      InnerProductSpace.toDual_symm_apply
    rw [EuclideanSpace.inner_single_right] at hev
    simpa [Jdual] using hev
  have hfd1 := (L.hasFDerivAt.comp x hD.hasFDerivAt).fderiv
  have hfd2 := ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp x
    ((hgp.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have hcomp_eq : (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∘ gradient φ =
      L ∘ fderiv ℝ φ := rfl
  have heq := congrArg (fun ψ ↦ ψ (EuclideanSpace.single i 1))
    ((hfd2.symm.trans (congrArg (fderiv ℝ · x) hcomp_eq)).trans hfd1)
  simpa [ContinuousLinearMap.comp_apply, hL] using heq

/-- **2D de Rham identity `rot(grad φ) = 0`**: for any `C²` scalar function `φ` on an open
set `U ⊆ ℝ²` and `x ∈ U`, `scalarCurl2D (gradient φ) x = 0` (`paperV5.tex`, line 59). -/
theorem scalarCurl2D_gradient_eq_zero {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) :
    TauCeti.PDE.scalarCurl2D (gradient φ) x = 0 := by
  have hsymm := (hφ.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by norm_num)
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  rw [TauCeti.PDE.scalarCurl2D_def, fderiv_gradient_coord hU hφ hx 0 1,
    fderiv_gradient_coord hU hφ hx 1 0, hsymm, sub_self]

/-- **2D de Rham identity `div(curl φ) = 0`**: for any `C²` scalar function `φ` on an open
set `U ⊆ ℝ²` and `x ∈ U`, `pointwiseDiv (scalarCurlOp φ) x = 0` (`paperV5.tex`, line 59). -/
theorem pointwiseDiv_scalarCurlOp_eq_zero {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) :
    TauCeti.PDE.pointwiseDiv (scalarCurlOp φ) x = 0 := by
  have hfw : ContDiffOn ℝ 1 (fderivWithin ℝ φ U) U :=
    hφ.fderivWithin hU.uniqueDiffOn (by norm_num)
  let Jdual : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap
  have hgp : ContDiffOn ℝ 1 (gradient φ) U :=
    (Jdual.contDiff.comp_contDiffOn hfw).congr fun y hy ↦ by
      simp only [Function.comp_apply, fderivWithin_of_isOpen hU hy]; rfl
  have hgAt : DifferentiableAt ℝ (gradient φ) x :=
    (hgp.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hfderiv : fderiv ℝ (scalarCurlOp φ) x =
      EuclideanSpace.curl2Dₗᵢ.toContinuousLinearMap.comp (fderiv ℝ (gradient φ) x) :=
    (EuclideanSpace.curl2Dₗᵢ.toContinuousLinearMap.hasFDerivAt.comp x hgAt.hasFDerivAt).fderiv
  have hsymm := (hφ.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by norm_num)
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, hfderiv]
  simp only [ContinuousLinearMap.comp_apply]
  change (EuclideanSpace.curl2Dₗᵢ (fderiv ℝ (gradient φ) x (EuclideanSpace.single 0 1))) 0 +
      (EuclideanSpace.curl2Dₗᵢ (fderiv ℝ (gradient φ) x (EuclideanSpace.single 1 1))) 1 = 0
  rw [EuclideanSpace.curl2Dₗᵢ_apply_zero, EuclideanSpace.curl2Dₗᵢ_apply_one,
    fderiv_gradient_coord hU hφ hx 0 1, fderiv_gradient_coord hU hφ hx 1 0, hsymm]
  ring

/-- Conservative flux matrix `f(U) ∈ ℝ^{3×2}` for 2D linear acoustics with state
`U = (u₁, u₂, p)` (`paperV5.tex`, `\eqref{eq:con}`, lines 102–104). -/
def acousticFlux (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => U 2
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => U 2
    | 2, 0 => U 0
    | 2, 1 => U 1

/-- Conservative flux matrix `f(U) ∈ ℝ^{3×2}` for 2D Maxwell equations with state
`U = (B₁, B₂, E)` (`paperV5.tex`, `\eqref{eq:con}`, lines 107–109). -/
def maxwellFlux (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => U 2
    | 1, 0 => -U 2
    | 1, 1 => 0
    | 2, 0 => -U 1
    | 2, 1 => U 0

/-- Row-wise spatial divergence `(∇ · F)_i = ∂_0 F_{i,0} + ∂_1 F_{i,1}` of a `3 × 2` flux
field `F : ℝ² → Matrix (Fin 3) (Fin 2) ℝ` (`paperV5.tex`, `\eqref{eq:con}`). -/
noncomputable def fluxDiv
    (F : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 3) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) : ℝ :=
  fderiv ℝ (fun y ↦ F y i 0) x (EuclideanSpace.single 0 1) +
    fderiv ℝ (fun y ↦ F y i 1) x (EuclideanSpace.single 1 1)

private lemma gradient_coord_eq_fderiv {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (j : Fin 2) :
    gradient p x j = fderiv ℝ p x (EuclideanSpace.single j 1) := by
  have h : ⟪gradient p x, EuclideanSpace.single j 1⟫_ℝ =
      fderiv ℝ p x (EuclideanSpace.single j 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [← h, EuclideanSpace.inner_single_right]
  simp

private lemma fderiv_vec_coord {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u x) (i j : Fin 2) :
    fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) =
      fderiv ℝ u x (EuclideanSpace.single j 1) i := by
  have hcomp : (fun y ↦ u y i) = (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∘ u :=
    rfl
  rw [hcomp, ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp x
    hu.hasFDerivAt).fderiv]
  rfl

/-- Equivalence between the 2D linear acoustic system `\eqref{eq:1}` (`∂_t u + ∇p = 0`,
`∂_t p + div u = 0`) and the conservative divergence form `\eqref{eq:con}` (`paperV5.tex`,
lines 65–70 and 97–104). -/
theorem acousticSystem_iff_conservative
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) (_hp : DifferentiableAt ℝ p x)
    (u_t : EuclideanSpace ℝ (Fin 2)) (p_t : ℝ) :
    (u_t + gradient p x = 0 ∧ p_t + TauCeti.PDE.pointwiseDiv u x = 0) ↔
      (![u_t 0, u_t 1, p_t] +
        fluxDiv (fun y ↦ acousticFlux ![u y 0, u y 1, p y]) x = 0) := by
  have h0 : fluxDiv (fun y ↦ acousticFlux ![u y 0, u y 1, p y]) x 0 = gradient p x 0 := by
    simp [fluxDiv, acousticFlux, gradient_coord_eq_fderiv]
  have h1 : fluxDiv (fun y ↦ acousticFlux ![u y 0, u y 1, p y]) x 1 = gradient p x 1 := by
    simp [fluxDiv, acousticFlux, gradient_coord_eq_fderiv]
  have h2 : fluxDiv (fun y ↦ acousticFlux ![u y 0, u y 1, p y]) x 2 =
      TauCeti.PDE.pointwiseDiv u x := by
    simp only [fluxDiv, acousticFlux, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, fderiv_vec_coord hu, TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq]
  constructor
  · rintro ⟨hu0, hp0⟩
    ext i
    fin_cases i
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hu0
      simpa [h0] using this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hu0
      simpa [h1] using this
    · simpa [h2] using hp0
  · intro h
    refine ⟨?_, ?_⟩
    · ext i
      fin_cases i
      · have := congrFun h 0; simpa [h0] using this
      · have := congrFun h 1; simpa [h1] using this
    · have := congrFun h 2; simpa [h2] using this

/-- Equivalence between the 2D Maxwell system `\eqref{eq:max1}` (`∂_t B + curl E = 0`,
`∂_t E - rot B = 0`) and the conservative divergence form `\eqref{eq:con}` (`paperV5.tex`,
lines 81–86 and 97–110). -/
theorem maxwellSystem_iff_conservative
    {B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {E : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hB : DifferentiableAt ℝ B x) (_hE : DifferentiableAt ℝ E x)
    (B_t : EuclideanSpace ℝ (Fin 2)) (E_t : ℝ) :
    (B_t + scalarCurlOp E x = 0 ∧ E_t - TauCeti.PDE.scalarCurl2D B x = 0) ↔
      (![B_t 0, B_t 1, E_t] +
        fluxDiv (fun y ↦ maxwellFlux ![B y 0, B y 1, E y]) x = 0) := by
  have h0 : fluxDiv (fun y ↦ maxwellFlux ![B y 0, B y 1, E y]) x 0 = scalarCurlOp E x 0 := by
    simp [fluxDiv, maxwellFlux, gradient_coord_eq_fderiv]
  have h1 : fluxDiv (fun y ↦ maxwellFlux ![B y 0, B y 1, E y]) x 1 = scalarCurlOp E x 1 := by
    have hneg : fderiv ℝ (fun y ↦ -E y) x (EuclideanSpace.single 0 1) =
        -fderiv ℝ E x (EuclideanSpace.single 0 1) := by
      change fderiv ℝ (-E) x (EuclideanSpace.single 0 1) = _
      rw [fderiv_neg]; rfl
    have hzero : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x
        (EuclideanSpace.single 1 1) = 0 := by simp
    simp only [fluxDiv, maxwellFlux, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val, hneg, hzero, add_zero, scalarCurlOp_apply_one, gradient_coord_eq_fderiv]
  have h2 : fluxDiv (fun y ↦ maxwellFlux ![B y 0, B y 1, E y]) x 2 =
      -TauCeti.PDE.scalarCurl2D B x := by
    have hneg : fderiv ℝ (fun y ↦ -B y 1) x (EuclideanSpace.single 0 1) =
        -fderiv ℝ (fun y ↦ B y 1) x (EuclideanSpace.single 0 1) := by
      change fderiv ℝ (-(fun y ↦ B y 1)) x (EuclideanSpace.single 0 1) = _
      rw [fderiv_neg]; rfl
    simp only [fluxDiv, maxwellFlux, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_one,
      Matrix.cons_val_zero, hneg, fderiv_vec_coord hB, TauCeti.PDE.scalarCurl2D_def]
    ring
  constructor
  · rintro ⟨hB0, hE0⟩
    ext i
    fin_cases i
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hB0
      simpa [h0] using this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hB0
      simpa [h1] using this
    · simpa [h2, sub_eq_add_neg] using hE0
  · intro h
    refine ⟨?_, ?_⟩
    · ext i
      fin_cases i
      · have := congrFun h 0; simpa [h0] using this
      · have := congrFun h 1; simpa [h1] using this
    · have := congrFun h 2; simpa [h2, sub_eq_add_neg] using this

private lemma closedCurve_integral_const_of_neg_gradient
    {γ γ' : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ_closed : γ 1 = γ 0)
    (hγ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' s) s)
    (hγ'_cont : ContinuousOn γ' (Set.Icc 0 1))
    {w : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {S : Set ℝ} (hS : IsOpen S) {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁) (htS : Set.Icc t₀ t₁ ⊆ S)
    (hw_int : ∀ t ∈ S, IntervalIntegrable (fun s ↦ ⟪w t (γ s), γ' s⟫_ℝ) volume 0 1)
    (hw_deriv : ∀ t ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ w τ (γ s)) (-gradient (ψ t) (γ s)) t)
    (hψ_diff : ∀ t ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (ψ t) (γ s))
    (hψ_grad_cont : ∀ t ∈ S, ContinuousOn (fun s ↦ gradient (ψ t) (γ s)) (Set.Icc 0 1))
    {C : ℝ} (hbound : ∀ t ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖gradient (ψ t) (γ s)‖ * ‖γ' s‖ ≤ C) :
    ∫ s in (0 : ℝ)..1, ⟪w t₁ (γ s), γ' s⟫_ℝ =
      ∫ s in (0 : ℝ)..1, ⟪w t₀ (γ s), γ' s⟫_ℝ := by
  by_cases heq : t₀ = t₁
  · subst heq; rfl
  have ht_lt : t₀ < t₁ := lt_of_le_of_ne ht₀₁ heq
  let I : ℝ → ℝ := fun t ↦ ∫ s in Set.Ioc (0 : ℝ) 1, ⟪w t (γ s), γ' s⟫_ℝ
  have hI_eq : ∀ t, (∫ s in (0 : ℝ)..1, ⟪w t (γ s), γ' s⟫_ℝ) = I t := fun t ↦
    intervalIntegral.integral_of_le zero_le_one
  rw [hI_eq t₁, hI_eq t₀]
  have hI_deriv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt I 0 t := by
    intro t ht
    have ht_mem : t ∈ S := htS ht
    obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hS t ht_mem
    have hF_meas : ∀ᶠ τ in 𝓝 t,
        AEStronglyMeasurable (fun s ↦ ⟪w τ (γ s), γ' s⟫_ℝ) (volume.restrict (Set.Ioc 0 1)) := by
      filter_upwards [Metric.ball_mem_nhds t hδ] with τ hτ
      exact (hw_int τ (hball_sub hτ)).1.aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (fun s ↦ ⟪-gradient (ψ t) (γ s), γ' s⟫_ℝ)
        (volume.restrict (Set.Ioc 0 1)) := by
      have hcont : ContinuousOn (fun s ↦ ⟪-gradient (ψ t) (γ s), γ' s⟫_ℝ) (Set.Icc 0 1) :=
        ((hψ_grad_cont t ht_mem).neg).inner hγ'_cont
      exact (hcont.intervalIntegrable_of_Icc zero_le_one).1.aestronglyMeasurable
    have hF_deriv : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 1)),
        ∀ τ ∈ Metric.ball t δ,
          HasDerivAt (fun r ↦ ⟪w r (γ s), γ' s⟫_ℝ) (⟪-gradient (ψ τ) (γ s), γ' s⟫_ℝ) τ := by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun s hs τ hτ ↦ ?_)
      have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hs
      have h1 : HasDerivAt (fun r ↦ ⟪γ' s, w r (γ s)⟫_ℝ)
          (⟪γ' s, -gradient (ψ τ) (γ s)⟫_ℝ) τ :=
        (innerSL ℝ (γ' s)).hasFDerivAt.comp_hasDerivAt τ
          (hw_deriv τ (hball_sub hτ) s hs_icc)
      simpa only [real_inner_comm (γ' s)] using h1
    have hF_bound : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 1)),
        ∀ τ ∈ Metric.ball t δ, ‖⟪-gradient (ψ τ) (γ s), γ' s⟫_ℝ‖ ≤ C := by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun s hs τ hτ ↦ ?_)
      calc ‖⟪-gradient (ψ τ) (γ s), γ' s⟫_ℝ‖
          ≤ ‖-gradient (ψ τ) (γ s)‖ * ‖γ' s‖ := abs_real_inner_le_norm _ _
        _ = ‖gradient (ψ τ) (γ s)‖ * ‖γ' s‖ := by rw [norm_neg]
        _ ≤ C := hbound τ (hball_sub hτ) s (Set.Ioc_subset_Icc_self hs)
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t hδ) hF_meas (hw_int t ht_mem).1 hF'_meas hF_bound
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hF_deriv).2
    have hftc : (∫ s in Set.Ioc (0 : ℝ) 1, ⟪-gradient (ψ t) (γ s), γ' s⟫_ℝ) = 0 := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hpot : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun r ↦ -ψ t (γ r)) (⟪-gradient (ψ t) (γ s), γ' s⟫_ℝ) s := by
        intro s hs
        have hs' : s ∈ Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs
        have h1 := ((hψ_diff t ht_mem s hs').hasFDerivAt.comp_hasDerivAt s (hγ_deriv s hs')).neg
        refine h1.congr_deriv ?_
        have hg : fderiv ℝ (ψ t) (γ s) (γ' s) = ⟪gradient (ψ t) (γ s), γ' s⟫_ℝ := by
          rw [gradient, InnerProductSpace.toDual_symm_apply]
        rw [hg, inner_neg_left]
      have hint_deriv : IntervalIntegrable (fun s ↦ ⟪-gradient (ψ t) (γ s), γ' s⟫_ℝ)
          volume 0 1 :=
        (((hψ_grad_cont t ht_mem).neg).inner hγ'_cont).intervalIntegrable_of_Icc zero_le_one
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hpot hint_deriv, hγ_closed, sub_self]
    rwa [hftc] at hd
  refine (convex_Icc t₀ t₁).is_const_of_fderivWithin_eq_zero
    (fun t ht ↦ (hI_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_) (right_mem_Icc.mpr ht₀₁) (left_mem_Icc.mpr ht₀₁)
  rw [(hI_deriv t ht).differentiableAt.fderivWithin (uniqueDiffOn_Icc ht_lt t ht),
    (hI_deriv t ht).hasFDerivAt.fderiv]
  simp

/-- **Continuous acoustic circulation involution `\eqref{stokes}`** (`paperV5.tex`, line 75):
along any closed `C¹` curve `γ` (`γ 1 = γ 0`), if `∂_t u = -∇p`, then the tangential circulation
`∫_0^1 ⟪u(t, γ(s)), γ'(s)⟫ ds` is constant in time. -/
theorem closedCurveCirculation_const_of_acoustic
    {γ γ' : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ_closed : γ 1 = γ 0)
    (hγ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' s) s)
    (hγ'_cont : ContinuousOn γ' (Set.Icc 0 1))
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {S : Set ℝ} (hS : IsOpen S) {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁) (htS : Set.Icc t₀ t₁ ⊆ S)
    (hu_int : ∀ t ∈ S, IntervalIntegrable (fun s ↦ ⟪u t (γ s), γ' s⟫_ℝ) volume 0 1)
    (hu_deriv : ∀ t ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ u τ (γ s)) (-gradient (p t) (γ s)) t)
    (hp_diff : ∀ t ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (p t) (γ s))
    (hp_grad_cont : ∀ t ∈ S, ContinuousOn (fun s ↦ gradient (p t) (γ s)) (Set.Icc 0 1))
    {C : ℝ} (hbound : ∀ t ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖gradient (p t) (γ s)‖ * ‖γ' s‖ ≤ C) :
    ∫ s in (0 : ℝ)..1, ⟪u t₁ (γ s), γ' s⟫_ℝ =
      ∫ s in (0 : ℝ)..1, ⟪u t₀ (γ s), γ' s⟫_ℝ :=
  closedCurve_integral_const_of_neg_gradient hγ_closed hγ_deriv hγ'_cont hS ht₀₁ htS
    hu_int hu_deriv hp_diff hp_grad_cont hbound

/-- **Continuous Maxwell normal-flux involution `\eqref{gauss}`** (`paperV5.tex`, line 94):
along any closed `C¹` curve `γ` (`γ 1 = γ 0`) with outward normal element `curl2D(γ'(s)) ds`, if
`∂_t B = -curl E`, then `∫_0^1 ⟪B(t, γ(s)), curl2D(γ'(s))⟫ ds` is constant in time. -/
theorem closedCurveNormalFlux_const_of_maxwell
    {γ γ' : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ_closed : γ 1 = γ 0)
    (hγ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' s) s)
    (hγ'_cont : ContinuousOn γ' (Set.Icc 0 1))
    {B : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {E : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {S : Set ℝ} (hS : IsOpen S) {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁) (htS : Set.Icc t₀ t₁ ⊆ S)
    (hB_int : ∀ t ∈ S,
      IntervalIntegrable (fun s ↦ ⟪B t (γ s), EuclideanSpace.curl2Dₗᵢ (γ' s)⟫_ℝ) volume 0 1)
    (hB_deriv : ∀ t ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ B τ (γ s)) (-scalarCurlOp (E t) (γ s)) t)
    (hE_diff : ∀ t ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (E t) (γ s))
    (hE_grad_cont : ∀ t ∈ S, ContinuousOn (fun s ↦ gradient (E t) (γ s)) (Set.Icc 0 1))
    {C : ℝ} (hbound : ∀ t ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖gradient (E t) (γ s)‖ * ‖γ' s‖ ≤ C) :
    ∫ s in (0 : ℝ)..1, ⟪B t₁ (γ s), EuclideanSpace.curl2Dₗᵢ (γ' s)⟫_ℝ =
      ∫ s in (0 : ℝ)..1, ⟪B t₀ (γ s), EuclideanSpace.curl2Dₗᵢ (γ' s)⟫_ℝ := by
  let w : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t x ↦ EuclideanSpace.curl2Dₗᵢ.symm (B t x)
  have hw_eq : ∀ t s, ⟪w t (γ s), γ' s⟫_ℝ = ⟪B t (γ s), EuclideanSpace.curl2Dₗᵢ (γ' s)⟫_ℝ := by
    intro t s
    calc ⟪EuclideanSpace.curl2Dₗᵢ.symm (B t (γ s)), γ' s⟫_ℝ
        = ⟪EuclideanSpace.curl2Dₗᵢ (EuclideanSpace.curl2Dₗᵢ.symm (B t (γ s))),
            EuclideanSpace.curl2Dₗᵢ (γ' s)⟫_ℝ :=
          (EuclideanSpace.curl2Dₗᵢ.inner_map_map _ _).symm
      _ = ⟪B t (γ s), EuclideanSpace.curl2Dₗᵢ (γ' s)⟫_ℝ := by
          rw [LinearIsometryEquiv.apply_symm_apply]
  have hw_deriv : ∀ t ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ w τ (γ s)) (-gradient (E t) (γ s)) t := by
    intro t ht s hs
    have h1 := EuclideanSpace.curl2Dₗᵢ.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hB_deriv t ht s hs)
    refine h1.congr_deriv ?_
    simp [scalarCurlOp_def]
  have hmain := closedCurve_integral_const_of_neg_gradient (w := w) hγ_closed hγ_deriv hγ'_cont
    hS ht₀₁ htS
    (fun t ht ↦ (hB_int t ht).congr fun s _ ↦ (hw_eq t s).symm)
    hw_deriv hE_diff hE_grad_cont hbound
  simpa only [hw_eq] using hmain

end ContinuousPDE

/-! ### 2. Semi-Discrete Active Flux Cell-Average and Moment Evolution Identities (`\ref{sec:3}`) -/

section SemiDiscreteMoments

/-- **Acoustic cell-average boundary-flux to volume-gradient identity** (`paperV5.tex`,
`\eqref{average}`, lines 399 and 434): on any planar triangle `T` and any `C¹` scalar pressure `p`
on an open neighborhood `U` of `T.closedSimplex`,
`∑ i, (|e_i| ∫_0^1 p(γ_i(t)) dt) • n_i = ∫_T ∇p`. -/
theorem triangle_boundary_normal_integral_eq_gradient
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hTU : T.closedSimplex ⊆ U)
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} (hp : ContDiffOn ℝ 1 p U) :
    ∑ i : Fin 3,
        (FiniteElement.edgeLength T i * ∫ t in (0 : ℝ)..1, p (FiniteElement.edgeParam T i t)) •
          FiniteElement.edgeOutwardNormal T i =
      ∫ x in T.closedSimplex, gradient p x :=
  (FiniteElement.integral_gradient_closedSimplex T hU hTU hp).symm

/-- **Maxwell cell-average boundary-flux to volume-curl identity** (`paperV5.tex`, line 548):
on any planar triangle `T` and any `C¹` scalar electric field `E` on an open neighborhood `U` of
`T.closedSimplex`,
`∑ i, (|e_i| ∫_0^1 E(γ_i(t)) dt) • curl2D(n_i) = ∫_T curl E`. -/
theorem triangle_boundary_curl_normal_integral_eq_scalarCurlOp
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hTU : T.closedSimplex ⊆ U)
    {E : EuclideanSpace ℝ (Fin 2) → ℝ} (hE : ContDiffOn ℝ 1 E U) :
    ∑ i : Fin 3,
        (FiniteElement.edgeLength T i * ∫ t in (0 : ℝ)..1, E (FiniteElement.edgeParam T i t)) •
          EuclideanSpace.curl2Dₗᵢ (FiniteElement.edgeOutwardNormal T i) =
      ∫ x in T.closedSimplex, scalarCurlOp E x := by
  have hcont : ContinuousOn (gradient E) T.closedSimplex := by
    refine (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp_continuousOn
      ?_
    exact (hE.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).mono hTU |>.congr fun x hx ↦
      (fderivWithin_of_isOpen hU (hTU hx)).symm
  have hint : IntegrableOn (gradient E) T.closedSimplex :=
    hcont.integrableOn_compact T.isCompact_closedSimplex
  have hcomm : ∫ x in T.closedSimplex, scalarCurlOp E x =
      EuclideanSpace.curl2Dₗᵢ (∫ x in T.closedSimplex, gradient E x) := by
    simpa [scalarCurlOp_def] using
      EuclideanSpace.curl2Dₗᵢ.toContinuousLinearMap.integral_comp_comm hint
  rw [hcomm, ← triangle_boundary_normal_integral_eq_gradient T hU hTU hE, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]

private lemma contDiff_barycentricMonomial
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (μ : Fin 3 → ℕ) :
    ContDiff ℝ 1 (FiniteElement.barycentricMonomial T μ) := by
  have hcoord : ∀ i : Fin 3, ContDiff ℝ 1 (FiniteElement.barycentricCoord T i) := fun i ↦ by
    have hfun : (FiniteElement.barycentricCoord T i : EuclideanSpace ℝ (Fin 2) → ℝ) =
        fun x ↦ FiniteElement.barycentricCoord T i 0 +
          innerSL ℝ (FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)) x := by
      ext x
      have h := FiniteElement.inner_affineGrad_sub (FiniteElement.barycentricCoord T i) 0 x
      rw [sub_zero] at h
      simpa [innerSL_apply_apply] using eq_add_of_sub_eq' h.symm
    rw [hfun]
    exact contDiff_const.add
      (innerSL ℝ (FiniteElement.affineGrad (FiniteElement.barycentricCoord T i))).contDiff
  have hprod : ContDiff ℝ 1 (fun x ↦
      (FiniteElement.barycentricCoord T 0 x) ^ (μ 0) *
        (FiniteElement.barycentricCoord T 1 x) ^ (μ 1) *
        (FiniteElement.barycentricCoord T 2 x) ^ (μ 2)) :=
    (((hcoord 0).pow (μ 0)).mul ((hcoord 1).pow (μ 1))).mul ((hcoord 2).pow (μ 2))
  have hfun : FiniteElement.barycentricMonomial T μ = fun x ↦
      (FiniteElement.barycentricCoord T 0 x) ^ (μ 0) *
        (FiniteElement.barycentricCoord T 1 x) ^ (μ 1) *
        (FiniteElement.barycentricCoord T 2 x) ^ (μ 2) := by
    ext x; rw [FiniteElement.barycentricMonomial_def, Fin.prod_univ_three]
  rwa [hfun]

/-- **Higher-order barycentric moment integration by parts (`\eqref{381}`, vector form)**
(`paperV5.tex`, lines 377–382): for any multi-index `μ : Fin 3 → ℕ` and any `C¹` vector flux
`F : ℝ² → ℝ²` on an open neighborhood `U` of `T.closedSimplex`,
`∫_T λ^μ div F = -∫_T ⟪∇(λ^μ), F⟫ + ∑ i, |e_i| ∫_0^1 λ^μ(γ_i(t)) ⟪F(γ_i(t)), n_i⟫ dt`. -/
theorem barycentricMoment_div_ibp
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (μ : Fin 3 → ℕ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hTU : T.closedSimplex ⊆ U)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F U) :
    ∫ x in T.closedSimplex,
        FiniteElement.barycentricMonomial T μ x * TauCeti.PDE.pointwiseDiv F x =
      (-∫ x in T.closedSimplex,
          ⟪gradient (FiniteElement.barycentricMonomial T μ) x, F x⟫_ℝ) +
        ∑ i : Fin 3, FiniteElement.edgeLength T i *
          ∫ t in (0 : ℝ)..1,
            FiniteElement.barycentricMonomial T μ (FiniteElement.edgeParam T i t) *
              ⟪F (FiniteElement.edgeParam T i t), FiniteElement.edgeOutwardNormal T i⟫_ℝ := by
  have hibp := FiniteElement.integral_inner_gradient_closedSimplex T hU hTU
    (contDiff_barycentricMonomial T μ).contDiffOn hF
  have hibp' : ∫ x in T.closedSimplex,
      ⟪gradient (FiniteElement.barycentricMonomial T μ) x, F x⟫_ℝ =
    (∑ i : Fin 3, FiniteElement.edgeLength T i *
      ∫ t in (0 : ℝ)..1,
        FiniteElement.barycentricMonomial T μ (FiniteElement.edgeParam T i t) *
          ⟪F (FiniteElement.edgeParam T i t), FiniteElement.edgeOutwardNormal T i⟫_ℝ) -
      ∫ x in T.closedSimplex,
        FiniteElement.barycentricMonomial T μ x * TauCeti.PDE.pointwiseDiv F x := by
    convert hibp using 2
  rw [hibp']
  ring

/-- **Higher-order barycentric moment integration by parts (`\eqref{381}`, matrix flux form)**
(`paperV5.tex`, lines 377–382): for each component `j : Fin 3` of a `C¹` flux matrix
`f : ℝ² → Matrix (Fin 3) (Fin 2) ℝ`,
`∫_T λ^μ (∇ · f)_j = -∫_T ∇(λ^μ) · f_j + ∫_{∂T} λ^μ (f_j · n)`. -/
theorem barycentricMoment_fluxDiv_ibp
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (μ : Fin 3 → ℕ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hTU : T.closedSimplex ⊆ U)
    {f : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 3) (Fin 2) ℝ}
    (hf : ∀ (j : Fin 3) (k : Fin 2), ContDiffOn ℝ 1 (fun x ↦ f x j k) U)
    (j : Fin 3) :
    ∫ x in T.closedSimplex, FiniteElement.barycentricMonomial T μ x * fluxDiv f x j =
      (-∫ x in T.closedSimplex,
          (gradient (FiniteElement.barycentricMonomial T μ) x 0 * f x j 0 +
            gradient (FiniteElement.barycentricMonomial T μ) x 1 * f x j 1)) +
        ∑ i : Fin 3, FiniteElement.edgeLength T i *
          ∫ t in (0 : ℝ)..1,
            FiniteElement.barycentricMonomial T μ (FiniteElement.edgeParam T i t) *
              (f (FiniteElement.edgeParam T i t) j 0 * FiniteElement.edgeOutwardNormal T i 0 +
                f (FiniteElement.edgeParam T i t) j 1 * FiniteElement.edgeOutwardNormal T i 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ f x j 0 • e₀ + f x j 1 • e₁
  have hF : ContDiffOn ℝ 1 F U :=
    ((hf j 0).smul contDiffOn_const).add ((hf j 1).smul contDiffOn_const)
  have hdiv : ∀ x ∈ T.closedSimplex, TauCeti.PDE.pointwiseDiv F x = fluxDiv f x j := by
    intro x hx
    have h0 : DifferentiableAt ℝ (fun y ↦ f y j 0) x :=
      ((hf j 0).contDiffAt (hU.mem_nhds (hTU hx))).differentiableAt one_ne_zero
    have h1 : DifferentiableAt ℝ (fun y ↦ f y j 1) x :=
      ((hf j 1).contDiffAt (hU.mem_nhds (hTU hx))).differentiableAt one_ne_zero
    have hfd : fderiv ℝ F x =
        (fderiv ℝ (fun y ↦ f y j 0) x).smulRight e₀ +
          (fderiv ℝ (fun y ↦ f y j 1) x).smulRight e₁ :=
      ((h0.hasFDerivAt.smul_const e₀).add (h1.hasFDerivAt.smul_const e₁)).fderiv
    rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, fluxDiv, hfd]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀, e₁, PiLp.single_apply]
    norm_num
  have hvol : ∀ x ∈ T.closedSimplex,
      ⟪gradient (FiniteElement.barycentricMonomial T μ) x, F x⟫_ℝ =
        gradient (FiniteElement.barycentricMonomial T μ) x 0 * f x j 0 +
          gradient (FiniteElement.barycentricMonomial T μ) x 1 * f x j 1 := by
    intro x _
    simp only [F, e₀, e₁, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    norm_num; ring
  have hbdry : ∀ (i : Fin 3) (t : ℝ),
      ⟪F (FiniteElement.edgeParam T i t), FiniteElement.edgeOutwardNormal T i⟫_ℝ =
        f (FiniteElement.edgeParam T i t) j 0 * FiniteElement.edgeOutwardNormal T i 0 +
          f (FiniteElement.edgeParam T i t) j 1 * FiniteElement.edgeOutwardNormal T i 1 := by
    intro i t
    simp only [F, e₀, e₁, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    norm_num; ring
  have hmain := barycentricMoment_div_ibp T μ hU hTU hF
  have h1 : (∫ x in T.closedSimplex,
        FiniteElement.barycentricMonomial T μ x * TauCeti.PDE.pointwiseDiv F x) =
      ∫ x in T.closedSimplex, FiniteElement.barycentricMonomial T μ x * fluxDiv f x j :=
    setIntegral_congr_fun T.measurableSet_closedSimplex fun x hx ↦ by rw [hdiv x hx]
  have h2 : (∫ x in T.closedSimplex,
        ⟪gradient (FiniteElement.barycentricMonomial T μ) x, F x⟫_ℝ) =
      ∫ x in T.closedSimplex,
        (gradient (FiniteElement.barycentricMonomial T μ) x 0 * f x j 0 +
          gradient (FiniteElement.barycentricMonomial T μ) x 1 * f x j 1) :=
    setIntegral_congr_fun T.measurableSet_closedSimplex fun x hx ↦ hvol x hx
  have h3 : (∑ i : Fin 3, FiniteElement.edgeLength T i *
        ∫ t in (0 : ℝ)..1,
          FiniteElement.barycentricMonomial T μ (FiniteElement.edgeParam T i t) *
            ⟪F (FiniteElement.edgeParam T i t), FiniteElement.edgeOutwardNormal T i⟫_ℝ) =
      ∑ i : Fin 3, FiniteElement.edgeLength T i *
        ∫ t in (0 : ℝ)..1,
          FiniteElement.barycentricMonomial T μ (FiniteElement.edgeParam T i t) *
            (f (FiniteElement.edgeParam T i t) j 0 * FiniteElement.edgeOutwardNormal T i 0 +
              f (FiniteElement.edgeParam T i t) j 1 * FiniteElement.edgeOutwardNormal T i 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (FiniteElement.edgeLength T i * ·) ?_
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [hbdry i t]
  rw [← h1, hmain]
  exact congrArg₂ (· + ·) (congrArg Neg.neg h2) h3

end SemiDiscreteMoments

/-! ### 3. Appendix B (`\ref{app:1}`): Well-Posedness of Nodal Weighting Matrices -/

section NodalWeightPositivity

/-- Directional flux Jacobian `K_n^{ac} = ∂(f^{ac} · n)/∂U ∈ ℝ^{3×3}` for 2D linear acoustics
in direction `n ∈ ℝ²` (`paperV5.tex`, Appendix B, lines 836–841). -/
def acousticDirectionalJacobian (n : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 2 => n 0
    | 1, 2 => n 1
    | 2, 0 => n 0
    | 2, 1 => n 1
    | _, _ => 0

/-- Directional flux Jacobian `K_n^{max} = K_{curl2D(n)}^{ac} ∈ ℝ^{3×3}` for the 2D Maxwell
system in direction `n ∈ ℝ²` (`paperV5.tex`, Appendix B, lines 907–926). -/
noncomputable def maxwellDirectionalJacobian (n : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  acousticDirectionalJacobian (EuclideanSpace.curl2Dₗᵢ n)

@[simp]
theorem acousticDirectionalJacobian_zero :
    acousticDirectionalJacobian (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem acousticDirectionalJacobian_add (n₁ n₂ : EuclideanSpace ℝ (Fin 2)) :
    acousticDirectionalJacobian (n₁ + n₂) =
      acousticDirectionalJacobian n₁ + acousticDirectionalJacobian n₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [acousticDirectionalJacobian]

theorem isSymm_acousticDirectionalJacobian (n : EuclideanSpace ℝ (Fin 2)) :
    (acousticDirectionalJacobian n).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Zero-eigenvalue unit eigenvector `r₀ = (-n₁/‖n‖, n₀/‖n‖, 0)^T` of
`acousticDirectionalJacobian n` (`paperV5.tex`, line 844). -/
noncomputable def acousticEigenvectorZero (n : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![-n 1 / ‖n‖, n 0 / ‖n‖, 0]

/-- Positive-eigenvalue unit eigenvector `r₊ = (1/√2)(n₀/‖n‖, n₁/‖n‖, 1)^T` of
`acousticDirectionalJacobian n` (`paperV5.tex`, line 846). -/
noncomputable def acousticEigenvectorPos (n : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![(1 / Real.sqrt 2) * (n 0 / ‖n‖), (1 / Real.sqrt 2) * (n 1 / ‖n‖), 1 / Real.sqrt 2]

/-- Negative-eigenvalue unit eigenvector `r₋ = (1/√2)(-n₀/‖n‖, -n₁/‖n‖, 1)^T` of
`acousticDirectionalJacobian n` (`paperV5.tex`, line 853). -/
noncomputable def acousticEigenvectorNeg (n : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![(1 / Real.sqrt 2) * (-n 0 / ‖n‖), (1 / Real.sqrt 2) * (-n 1 / ‖n‖), 1 / Real.sqrt 2]

private lemma norm_sq_vec2 (n : EuclideanSpace ℝ (Fin 2)) :
    n 0 ^ 2 + n 1 ^ 2 = ‖n‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem acousticDirectionalJacobian_mulVec_eigenvectorZero (n : EuclideanSpace ℝ (Fin 2)) :
    acousticDirectionalJacobian n *ᵥ acousticEigenvectorZero n = 0 := by
  ext i
  fin_cases i
  · simp [acousticDirectionalJacobian, acousticEigenvectorZero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  · simp [acousticDirectionalJacobian, acousticEigenvectorZero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  · simp [acousticDirectionalJacobian, acousticEigenvectorZero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    ring

theorem acousticDirectionalJacobian_mulVec_eigenvectorPos
    {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0) :
    acousticDirectionalJacobian n *ᵥ acousticEigenvectorPos n =
      ‖n‖ • acousticEigenvectorPos n := by
  have hnorm : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have hsq : n 0 ^ 2 + n 1 ^ 2 = ‖n‖ ^ 2 := norm_sq_vec2 n
  ext i
  fin_cases i
  · simp [acousticDirectionalJacobian, acousticEigenvectorPos, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    field_simp [hnorm]
  · simp [acousticDirectionalJacobian, acousticEigenvectorPos, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    field_simp [hnorm]
  · simp [acousticDirectionalJacobian, acousticEigenvectorPos, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    field_simp [hnorm]
    linarith

theorem acousticDirectionalJacobian_mulVec_eigenvectorNeg
    {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0) :
    acousticDirectionalJacobian n *ᵥ acousticEigenvectorNeg n =
      (-‖n‖) • acousticEigenvectorNeg n := by
  have hnorm : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have hsq : n 0 ^ 2 + n 1 ^ 2 = ‖n‖ ^ 2 := norm_sq_vec2 n
  ext i
  fin_cases i
  · simp [acousticDirectionalJacobian, acousticEigenvectorNeg, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    field_simp [hnorm]
  · simp [acousticDirectionalJacobian, acousticEigenvectorNeg, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    field_simp [hnorm]
  · simp [acousticDirectionalJacobian, acousticEigenvectorNeg, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    field_simp [hnorm]
    linarith

theorem dotProduct_acousticEigenvectorZero_self
    {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0) :
    dotProduct (acousticEigenvectorZero n) (acousticEigenvectorZero n) = 1 := by
  have hnorm : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have hsq : n 0 ^ 2 + n 1 ^ 2 = ‖n‖ ^ 2 := norm_sq_vec2 n
  simp [acousticEigenvectorZero, dotProduct, Fin.sum_univ_three]
  field_simp [hnorm]
  linarith

theorem dotProduct_acousticEigenvectorPos_self
    {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0) :
    dotProduct (acousticEigenvectorPos n) (acousticEigenvectorPos n) = 1 := by
  have hnorm : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have hsq : n 0 ^ 2 + n 1 ^ 2 = ‖n‖ ^ 2 := norm_sq_vec2 n
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  simp [acousticEigenvectorPos, dotProduct, Fin.sum_univ_three]
  field_simp [hnorm]
  rw [h2]; linarith

theorem dotProduct_acousticEigenvectorNeg_self
    {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0) :
    dotProduct (acousticEigenvectorNeg n) (acousticEigenvectorNeg n) = 1 := by
  have hnorm : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have hsq : n 0 ^ 2 + n 1 ^ 2 = ‖n‖ ^ 2 := norm_sq_vec2 n
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  simp [acousticEigenvectorNeg, dotProduct, Fin.sum_univ_three]
  field_simp [hnorm]
  rw [h2]; linarith

theorem dotProduct_acousticEigenvectorZero_pos (n : EuclideanSpace ℝ (Fin 2)) :
    dotProduct (acousticEigenvectorZero n) (acousticEigenvectorPos n) = 0 := by
  simp [acousticEigenvectorZero, acousticEigenvectorPos, dotProduct, Fin.sum_univ_three]
  ring

theorem dotProduct_acousticEigenvectorZero_neg (n : EuclideanSpace ℝ (Fin 2)) :
    dotProduct (acousticEigenvectorZero n) (acousticEigenvectorNeg n) = 0 := by
  simp [acousticEigenvectorZero, acousticEigenvectorNeg, dotProduct, Fin.sum_univ_three]
  ring

theorem dotProduct_acousticEigenvectorPos_neg
    {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0) :
    dotProduct (acousticEigenvectorPos n) (acousticEigenvectorNeg n) = 0 := by
  have hnorm : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have hsq : n 0 ^ 2 + n 1 ^ 2 = ‖n‖ ^ 2 := norm_sq_vec2 n
  simp [acousticEigenvectorPos, acousticEigenvectorNeg, dotProduct, Fin.sum_univ_three]
  field_simp [hnorm]
  linarith

/-- Positive-part upwind matrix `(K_n^{ac})^+ = ‖n‖ r_+ r_+^T ∈ ℝ^{3×3}` (`0` when `n = 0`)
(`paperV5.tex`, line 331 and Appendix B). -/
noncomputable def upwindPosPart (n : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (1 / 2 : ℝ) * (n 0 ^ 2 / ‖n‖)
    | 0, 1 => (1 / 2 : ℝ) * (n 0 * n 1 / ‖n‖)
    | 0, 2 => (1 / 2 : ℝ) * n 0
    | 1, 0 => (1 / 2 : ℝ) * (n 0 * n 1 / ‖n‖)
    | 1, 1 => (1 / 2 : ℝ) * (n 1 ^ 2 / ‖n‖)
    | 1, 2 => (1 / 2 : ℝ) * n 1
    | 2, 0 => (1 / 2 : ℝ) * n 0
    | 2, 1 => (1 / 2 : ℝ) * n 1
    | 2, 2 => (1 / 2 : ℝ) * ‖n‖

/-- Modulus Jacobian matrix `|K_n^{ac}| = ‖n‖ (r_+ r_+^T + r_- r_-^T) ∈ ℝ^{3×3}` (`0` when
`n = 0`) (`paperV5.tex`, line 331 and Appendix B, lines 865–866). -/
noncomputable def absJacobian (n : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => n 0 ^ 2 / ‖n‖
    | 0, 1 => n 0 * n 1 / ‖n‖
    | 1, 0 => n 0 * n 1 / ‖n‖
    | 1, 1 => n 1 ^ 2 / ‖n‖
    | 2, 2 => ‖n‖
    | _, _ => 0

@[simp]
theorem upwindPosPart_zero : upwindPosPart (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [upwindPosPart]

@[simp]
theorem absJacobian_zero : absJacobian (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [absJacobian]

theorem isSymm_upwindPosPart (n : EuclideanSpace ℝ (Fin 2)) :
    (upwindPosPart n).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem isSymm_absJacobian (n : EuclideanSpace ℝ (Fin 2)) :
    (absJacobian n).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem upwindPosPart_eq_smul_vecMulVec {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0) :
    upwindPosPart n =
      ‖n‖ • Matrix.vecMulVec (acousticEigenvectorPos n) (acousticEigenvectorPos n) := by
  have hnorm : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upwindPosPart, Matrix.vecMulVec, acousticEigenvectorPos] <;>
    field_simp [hnorm] <;> simp [h2] <;> ring

theorem absJacobian_eq_smul_vecMulVec_add {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0) :
    absJacobian n =
      ‖n‖ • (Matrix.vecMulVec (acousticEigenvectorPos n) (acousticEigenvectorPos n) +
        Matrix.vecMulVec (acousticEigenvectorNeg n) (acousticEigenvectorNeg n)) := by
  have hnorm : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [absJacobian, Matrix.vecMulVec, acousticEigenvectorPos, acousticEigenvectorNeg] <;>
    ring_nf <;> simp [h2] <;> field_simp [hnorm]

/-- Exact identity `2 • K_n^+ = K_n + |K_n|` (`paperV5.tex`, line 331). -/
theorem two_smul_upwindPosPart_eq_add_absJacobian (n : EuclideanSpace ℝ (Fin 2)) :
    (2 : ℝ) • upwindPosPart n = acousticDirectionalJacobian n + absJacobian n := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upwindPosPart, acousticDirectionalJacobian, absJacobian]

/-- Single-vector quadratic form of `upwindPosPart n` for `n ≠ 0`:
`x ⬝ᵥ (K_n^+ *ᵥ x) = (2 * ‖n‖)⁻¹ * (x₀ n₀ + x₁ n₁ + ‖n‖ x₂)²`. -/
theorem dotProduct_upwindPosPart_mulVec
    {n : EuclideanSpace ℝ (Fin 2)} (hn : n ≠ 0) (x : Fin 3 → ℝ) :
    dotProduct x (upwindPosPart n *ᵥ x) =
      (2 * ‖n‖)⁻¹ * (x 0 * n 0 + x 1 * n 1 + ‖n‖ * x 2) ^ 2 := by
  have hnorm : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  simp [upwindPosPart, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  field_simp [hnorm]

theorem dotProduct_upwindPosPart_mulVec_nonneg
    (n : EuclideanSpace ℝ (Fin 2)) (x : Fin 3 → ℝ) :
    0 ≤ dotProduct x (upwindPosPart n *ᵥ x) := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [dotProduct_upwindPosPart_mulVec hn]
    have hpos : 0 < 2 * ‖n‖ := mul_pos two_pos (norm_pos_iff.mpr hn)
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (sq_nonneg _)

/-- **Interior-vertex cancellation** (`paperV5.tex`, Appendix B, lines 865–880): whenever
`∑ t ∈ s, n t = 0`, the linear terms `(1/2) ∑ t ∈ s, K_{n_t}` cancel and
`∑ t ∈ s, K_{n_t}^+ = (1/2) • ∑ t ∈ s, |K_{n_t}|`. -/
theorem sum_upwindPosPart_eq_half_sum_absJacobian {α : Type*} (s : Finset α)
    (n : α → EuclideanSpace ℝ (Fin 2)) (hsum : ∑ t ∈ s, n t = 0) :
    ∑ t ∈ s, upwindPosPart (n t) = (1 / 2 : ℝ) • ∑ t ∈ s, absJacobian (n t) := by
  classical
  have hlin : ∑ t ∈ s, acousticDirectionalJacobian (n t) = 0 := by
    have hcomm : ∀ u : Finset α,
        ∑ t ∈ u, acousticDirectionalJacobian (n t) =
          acousticDirectionalJacobian (∑ t ∈ u, n t) := by
      intro u
      induction u using Finset.induction_on with
      | empty => simp
      | insert a u ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, acousticDirectionalJacobian_add]
    rw [hcomm, hsum, acousticDirectionalJacobian_zero]
  have htwo : (2 : ℝ) • ∑ t ∈ s, upwindPosPart (n t) = ∑ t ∈ s, absJacobian (n t) := by
    calc (2 : ℝ) • ∑ t ∈ s, upwindPosPart (n t)
        = ∑ t ∈ s, (2 : ℝ) • upwindPosPart (n t) := Finset.smul_sum
      _ = ∑ t ∈ s, (acousticDirectionalJacobian (n t) + absJacobian (n t)) :=
          Finset.sum_congr rfl fun t _ ↦ two_smul_upwindPosPart_eq_add_absJacobian (n t)
      _ = (∑ t ∈ s, acousticDirectionalJacobian (n t)) + ∑ t ∈ s, absJacobian (n t) :=
          Finset.sum_add_distrib
      _ = ∑ t ∈ s, absJacobian (n t) := by rw [hlin, zero_add]
  have hhalf := congrArg ((1 / 2 : ℝ) • ·) htwo
  simpa [smul_smul] using hhalf

private lemma dotProduct_absJacobian_mulVec
    (v : EuclideanSpace ℝ (Fin 2)) (x : Fin 3 → ℝ) :
    dotProduct x (absJacobian v *ᵥ x) =
      if v = 0 then 0 else (‖v‖)⁻¹ * (x 0 * v 0 + x 1 * v 1) ^ 2 + ‖v‖ * x 2 ^ 2 := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [ite_eq_right hv]
    have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    simp [absJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    field_simp [hnorm]

/-- **Exact interior nodal quadratic form** (`paperV5.tex`, Appendix B, lines 884–895):
whenever `∑ t ∈ s, n t = 0`, for every `x : Fin 3 → ℝ`,
`x ⬝ᵥ ((∑ t ∈ s, K_{n_t}^+) *ᵥ x) =
  (1/2) ∑ t ∈ s, (‖n_t‖⁻¹ (x₀ n_{t,0} + x₁ n_{t,1})² + ‖n_t‖ x₂²)`. -/
theorem dotProduct_sum_upwindPosPart_mulVec_of_sum_eq_zero {α : Type*} (s : Finset α)
    (n : α → EuclideanSpace ℝ (Fin 2)) (hsum : ∑ t ∈ s, n t = 0) (x : Fin 3 → ℝ) :
    dotProduct x ((∑ t ∈ s, upwindPosPart (n t)) *ᵥ x) =
      (1 / 2 : ℝ) * ∑ t ∈ s,
        (if n t = 0 then 0
         else (‖n t‖)⁻¹ * (x 0 * n t 0 + x 1 * n t 1) ^ 2 + ‖n t‖ * x 2 ^ 2) := by
  rw [sum_upwindPosPart_eq_half_sum_absJacobian s n hsum, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ dotProduct_absJacobian_mulVec (n t) x

/-- Acoustic nodal weighting matrix `N_v^{-1} = ∑_{K, v ∈ K} (K_{n_v^K}^+)` at a vertex `v` of a
planar triangulation `F` with `ε = 0` (`paperV5.tex`, lines 330, 338, and Appendix B). -/
noncomputable def acousticNodalMatrix {ι : Type*} [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ t ∈ FiniteElement.incidentTriangles F v,
    upwindPosPart (FiniteElement.vertexOppositeOutwardNormalVec (F t) v)

/-- 2D Maxwell nodal weighting matrix `N_v^{-1} = ∑_{K, v ∈ K} (K_{t_v^K}^+)` at a vertex `v` of
a planar triangulation `F` with `ε = 0` (`paperV5.tex`, lines 330, 338, and Appendix B). -/
noncomputable def maxwellNodalMatrix {ι : Type*} [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ t ∈ FiniteElement.incidentTriangles F v,
    upwindPosPart
      (EuclideanSpace.curl2Dₗᵢ (FiniteElement.vertexOppositeOutwardNormalVec (F t) v))

private lemma isHermitian_sum_upwindPosPart {α : Type*} (s : Finset α)
    (n : α → EuclideanSpace ℝ (Fin 2)) :
    (∑ t ∈ s, upwindPosPart (n t)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun t _ ↦ by
    have hs := isSymm_upwindPosPart (n t)
    exact congrFun (congrFun hs i) j

/-- **Appendix B Theorem (`\ref{app:1}`, Acoustics)**: at every interior vertex `v` of a
conformal planar triangulation `F`, the acoustic nodal weighting matrix `acousticNodalMatrix F v`
(with `ε = 0`) is symmetric positive definite (`Matrix.PosDef`, hence invertible)
(`paperV5.tex`, lines 873–903). -/
theorem posDef_acousticNodalWeightMatrix {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : FiniteElement.IsInteriorVertex F v) :
    (acousticNodalMatrix F v).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_sum_upwindPosPart _ _) ?_
  intro x hx
  simp only [star_trivial, acousticNodalMatrix]
  rw [dotProduct_sum_upwindPosPart_mulVec_of_sum_eq_zero _ _
    (FiniteElement.sum_vertexOppositeOutwardNormalVec_eq_zero hF hv)]
  refine mul_pos (by norm_num) ?_
  let n : ι → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ FiniteElement.vertexOppositeOutwardNormalVec (F t) v
  have hn_ne : ∀ t ∈ FiniteElement.incidentTriangles F v, n t ≠ 0 := fun t ht ↦
    FiniteElement.vertexOppositeOutwardNormalVec_ne_zero_of_mem (F t)
      ((FiniteElement.mem_incidentTriangles_iff F).mp ht)
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, x 1]
  have hrewrite :
      ∑ t ∈ FiniteElement.incidentTriangles F v,
        (if n t = 0 then 0 else (‖n t‖)⁻¹ * (x 0 * n t 0 + x 1 * n t 1) ^ 2 + ‖n t‖ * x 2 ^ 2) =
      (∑ t ∈ FiniteElement.incidentTriangles F v, (‖n t‖)⁻¹ * ⟪x₂, n t⟫_ℝ ^ 2) +
        (∑ t ∈ FiniteElement.incidentTriangles F v, ‖n t‖ * x 2 ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [ite_eq_right (hn_ne t ht)]
    have hinner : x 0 * n t 0 + x 1 * n t 1 = ⟪x₂, n t⟫_ℝ := by
      simp [x₂, PiLp.inner_apply, Fin.sum_univ_two]; ring
    rw [hinner]
  rw [hrewrite]
  by_cases hx₂ : x₂ ≠ 0
  · have h1 : 0 < ∑ t ∈ FiniteElement.incidentTriangles F v, (‖n t‖)⁻¹ * ⟪x₂, n t⟫_ℝ ^ 2 :=
      FiniteElement.pos_sum_sq_inner_vertexOppositeOutwardNormalVec hF hv
        (fun t ht ↦ inv_pos.mpr (norm_pos_iff.mpr (hn_ne t ht))) hx₂
    have h2 : 0 ≤ ∑ t ∈ FiniteElement.incidentTriangles F v, ‖n t‖ * x 2 ^ 2 :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)
    linarith
  · push Not at hx₂
    have hx0 : x 0 = 0 := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hx₂; simpa [x₂] using this
    have hx1 : x 1 = 0 := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hx₂; simpa [x₂] using this
    have hx2 : x 2 ≠ 0 := by
      intro h0
      apply hx
      ext i; fin_cases i <;> simp [hx0, hx1, h0]
    have h1 : 0 ≤ ∑ t ∈ FiniteElement.incidentTriangles F v, (‖n t‖)⁻¹ * ⟪x₂, n t⟫_ℝ ^ 2 :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sq_nonneg _)
    obtain ⟨t₀, ht₀⟩ := hv.nonempty_incidentTriangles
    have h2 : 0 < ∑ t ∈ FiniteElement.incidentTriangles F v, ‖n t‖ * x 2 ^ 2 :=
      Finset.sum_pos' (fun t _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
        ⟨t₀, ht₀, mul_pos (norm_pos_iff.mpr (hn_ne t₀ ht₀)) (sq_pos_of_ne_zero hx2)⟩
    linarith

/-- **Appendix B Theorem (`\ref{app:1}`, 2D Maxwell)**: at every interior vertex `v` of a
conformal planar triangulation `F`, the Maxwell nodal weighting matrix `maxwellNodalMatrix F v`
(with `ε = 0`) is symmetric positive definite (`Matrix.PosDef`, hence invertible)
(`paperV5.tex`, lines 905–976). -/
theorem posDef_maxwellNodalWeightMatrix {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hF : SimplexSpline.IsConformalTriangulation F)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : FiniteElement.IsInteriorVertex F v) :
    (maxwellNodalMatrix F v).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_sum_upwindPosPart _ _) ?_
  intro x hx
  simp only [star_trivial, maxwellNodalMatrix]
  let m : ι → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ EuclideanSpace.curl2Dₗᵢ (FiniteElement.vertexOppositeOutwardNormalVec (F t) v)
  have hmsum : ∑ t ∈ FiniteElement.incidentTriangles F v, m t = 0 := by
    simp_rw [m, ← map_sum, FiniteElement.sum_vertexOppositeOutwardNormalVec_eq_zero hF hv, map_zero]
  rw [dotProduct_sum_upwindPosPart_mulVec_of_sum_eq_zero _ _ hmsum]
  refine mul_pos (by norm_num) ?_
  have hm_ne : ∀ t ∈ FiniteElement.incidentTriangles F v, m t ≠ 0 := fun t ht ↦ by
    have hn := FiniteElement.vertexOppositeOutwardNormalVec_ne_zero_of_mem (F t)
      ((FiniteElement.mem_incidentTriangles_iff F).mp ht)
    intro h0
    exact hn (EuclideanSpace.curl2Dₗᵢ.injective (h0.trans (map_zero _).symm))
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, x 1]
  have hrewrite :
      ∑ t ∈ FiniteElement.incidentTriangles F v,
        (if m t = 0 then 0 else (‖m t‖)⁻¹ * (x 0 * m t 0 + x 1 * m t 1) ^ 2 + ‖m t‖ * x 2 ^ 2) =
      (∑ t ∈ FiniteElement.incidentTriangles F v,
        (‖m t‖)⁻¹ * ⟪x₂, FiniteElement.vertexOppositeTangentVec (F t) v⟫_ℝ ^ 2) +
        (∑ t ∈ FiniteElement.incidentTriangles F v, ‖m t‖ * x 2 ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [ite_eq_right (hm_ne t ht)]
    have hinner : x 0 * m t 0 + x 1 * m t 1 =
        -⟪x₂, FiniteElement.vertexOppositeTangentVec (F t) v⟫_ℝ := by
      have hm_eq : m t = -FiniteElement.vertexOppositeTangentVec (F t) v := by
        dsimp only [m]
        rw [EuclideanSpace.curl2Dₗᵢ_apply_eq_neg_rotQuarterFinTwoₗᵢ,
          FiniteElement.vertexOppositeTangentVec_def]
      rw [hm_eq]
      simp [x₂, PiLp.inner_apply, Fin.sum_univ_two]; ring
    rw [hinner, neg_sq]
  rw [hrewrite]
  by_cases hx₂ : x₂ ≠ 0
  · have h1 : 0 < ∑ t ∈ FiniteElement.incidentTriangles F v,
        (‖m t‖)⁻¹ * ⟪x₂, FiniteElement.vertexOppositeTangentVec (F t) v⟫_ℝ ^ 2 :=
      FiniteElement.pos_sum_sq_inner_vertexOppositeTangentVec hF hv
        (fun t ht ↦ inv_pos.mpr (norm_pos_iff.mpr (hm_ne t ht))) hx₂
    have h2 : 0 ≤ ∑ t ∈ FiniteElement.incidentTriangles F v, ‖m t‖ * x 2 ^ 2 :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)
    linarith
  · push Not at hx₂
    have hx0 : x 0 = 0 := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hx₂; simpa [x₂] using this
    have hx1 : x 1 = 0 := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hx₂; simpa [x₂] using this
    have hx2 : x 2 ≠ 0 := by
      intro h0
      apply hx
      ext i; fin_cases i <;> simp [hx0, hx1, h0]
    have h1 : 0 ≤ ∑ t ∈ FiniteElement.incidentTriangles F v,
        (‖m t‖)⁻¹ * ⟪x₂, FiniteElement.vertexOppositeTangentVec (F t) v⟫_ℝ ^ 2 :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sq_nonneg _)
    obtain ⟨t₀, ht₀⟩ := hv.nonempty_incidentTriangles
    have h2 : 0 < ∑ t ∈ FiniteElement.incidentTriangles F v, ‖m t‖ * x 2 ^ 2 :=
      Finset.sum_pos' (fun t _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
        ⟨t₀, ht₀, mul_pos (norm_pos_iff.mpr (hm_ne t₀ ht₀)) (sq_pos_of_ne_zero hx2)⟩
    linarith

/-- **Boundary/edge regularization (`ε > 0`)** (`paperV5.tex`, lines 330, 338–339, 903, 975):
for any finite family of direction vectors `n : α → ℝ²` (including boundary or edge nodes where
`∑ t ∈ s, n t ≠ 0`) and any `ε > 0`, adding `ε • 1` yields a symmetric positive definite matrix. -/
theorem posDef_sum_upwindPosPart_add_smul_one {α : Type*} (s : Finset α)
    (n : α → EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 < ε) :
    ((∑ t ∈ s, upwindPosPart (n t)) + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
  have hherm :
      ((∑ t ∈ s, upwindPosPart (n t)) + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)).IsHermitian := by
    refine Matrix.IsHermitian.add (isHermitian_sum_upwindPosPart s n) ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      Matrix.transpose_one]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm ?_
  intro x hx
  simp only [star_trivial, Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 : 0 ≤ ∑ t ∈ s, dotProduct x (upwindPosPart (n t) *ᵥ x) :=
    Finset.sum_nonneg fun t _ ↦ dotProduct_upwindPosPart_mulVec_nonneg (n t) x
  have hxx : 0 < dotProduct x x := by
    have heq : dotProduct x x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three, sq]
    rw [heq]
    by_contra hle
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1' : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h2' : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    apply hx
    ext i; fin_cases i <;> simp [h0, h1', h2']
  have h2 : 0 < ε * dotProduct x x := mul_pos hε hxx
  linarith

/-- Specialization of `posDef_sum_upwindPosPart_add_smul_one` to any vertex `v` of a planar
triangulation `F` (interior or boundary) for any `ε > 0`. -/
theorem posDef_nodalWeightMatrix_add_eps {ι : Type*} [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 < ε) :
    (acousticNodalMatrix F v + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef :=
  posDef_sum_upwindPosPart_add_smul_one _ _ hε

end NodalWeightPositivity

end Papers.arxiv_2610_04349
