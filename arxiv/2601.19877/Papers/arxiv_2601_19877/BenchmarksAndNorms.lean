module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunnar Birke, Christian Engwer, Sandra May,
   Louis Petri, Hendrik Ranocha, "An Energy-Preserving Domain of Dependence Stabilization for
   the Linear Wave Equation on Cut-Cell Meshes", arXiv:2601.19877,
   https://arxiv.org/abs/2601.19877. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2601_19877.CutCellMesh

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuous Acoustic Wave Equation, Error Norms, and Exact Benchmark Solutions

Formalizes the continuous first-order 2D acoustic wave equation `IsWavePDESolution`, the
reflecting wall boundary condition `SatisfiesWallBC` (`eq: wall boundary condition`), rotational
and scaling covariance `transformWaveSolution`, the discrete total energy `E_h(t)`, the `L²`,
unfiltered `L^∞`, and volume-fraction-filtered `L^∞_ρ` error norms (`eq: filtered inf norm`), and
the exact analytical solutions for Test 1 (rotated square standing wave) and Test 2 (rotated
periodic channel plane wave) from Sections 2 and 5.2–5.4 of Birke, Engwer, May, Petri, and Ranocha
(`arXiv:2601.19877`).

## Main declarations

* `Papers.arxiv_2601_19877.IsWavePDESolution`, `SatisfiesWallBC`,
  `dirFlux_zero_of_satisfiesWallBC`
* `Papers.arxiv_2601_19877.rotVec`, `transformWaveSolution`,
  `isWavePDESolution_transformWaveSolution`, `satisfiesWallBC_transformWaveSolution`
* `Papers.arxiv_2601_19877.discreteTotalEnergy`, `l2ErrorNorm`, `cellLInfNorm`,
  `meshLInfNorm`, `filteredMeshCells`, `filteredLInfNorm`, `filteredLInfNorm_mono_anti`,
  `filteredLInfNorm_le_meshLInfNorm`
* `Papers.arxiv_2601_19877.test1RefSolution`, `isWavePDESolution_test1RefSolution`,
  `test1RefSolution_wallBC`
* `Papers.arxiv_2601_19877.test2RefSolution`, `isWavePDESolution_test2RefSolution`,
  `test2RefSolution_periodic`, `test2RefSolution_wallBC_horizontal`,
  `test2RotatedSolution`, `isWavePDESolution_test2RotatedSolution`,
  `test2RotatedSolution_wallBC_diag`

## Source correspondence

* `main.tex`:
  - `\label{sec: base setting}` (lines 166–175): continuous wave PDE and
    `\eqref{eq: wall boundary condition}`.
  - `\label{sec: numerical results}` (lines 1152–1308): `L²` norm, `L^∞` norm, filtered mesh
    `\mathcal{M}_{h,\rho}`, filtered `L^∞_ρ` norm `\eqref{eq: filtered inf norm}`, Test 1
    rotated square exact solution, Test 2 rotated channel exact solution, and discrete total
    energy `E_h(t) = ‖u_h(·, t)‖_{L²}`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2601_19877

/-! ### 1. Continuous 2D Acoustic Wave Equation and Reflecting Wall Boundary Condition -/

section ContinuousWavePDE

/-- A space-time state field `u(x, t) = (p(x, t), v₁(x, t), v₂(x, t))` solves the continuous
first-order 2D acoustic wave equation `∂_t u + ∇ · f(u) = 0` with sound speed `c` on `Ω × (0, T)`.
-/
def IsWavePDESolution (c : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) (T : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
    deriv (fun s ↦ u x s) t +
      ∑ k : Fin 2, physFlux c k (fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single k 1)) = 0

/-- Reflecting wall boundary condition `v · n = 0` on `Γ × [0, T]` (`eq: wall boundary condition`).
-/
def SatisfiesWallBC (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (T : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ x ∈ Γ, ∀ t ∈ Set.Icc 0 T, u x t 1 * n x 0 + u x t 2 * n x 1 = 0

/-- At a reflecting wall boundary point where `v · n = 0`, the pressure component of the
directional flux `Aₙ u` vanishes. -/
theorem dirFlux_zero_of_satisfiesWallBC {c : ℝ} {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    {n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hbc : SatisfiesWallBC Γ n T u) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Γ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    dirFlux c (n x) (u x t) 0 = 0 := by
  have hvn := hbc x hx t ht
  simp only [dirFlux_apply, ↓reduceIte]
  linear_combination c * hvn

/-- Counterclockwise rotation by angle `θ` on `EuclideanSpace ℝ (Fin 2)`. -/
def rotVec (θ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦
    if i = 0 then Real.cos θ * y 0 - Real.sin θ * y 1
    else Real.sin θ * y 0 + Real.cos θ * y 1

@[simp, grind =]
theorem rotVec_apply_zero (θ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    rotVec θ y 0 = Real.cos θ * y 0 - Real.sin θ * y 1 := by rfl

@[simp, grind =]
theorem rotVec_apply_one (θ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    rotVec θ y 1 = Real.sin θ * y 0 + Real.cos θ * y 1 := by rfl

@[simp]
theorem rotVec_neg_rotVec (θ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    rotVec (-θ) (rotVec θ y) = y := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, rotVec_apply_zero, Real.cos_neg, Real.sin_neg,
      rotVec_apply_one]
    have h := Real.sin_sq_add_cos_sq θ
    linear_combination y 0 * h
  · simp only [Fin.mk_one, Fin.isValue, rotVec_apply_one, Real.sin_neg, Real.cos_neg,
      rotVec_apply_zero]
    have h := Real.sin_sq_add_cos_sq θ
    linear_combination y 1 * h

@[simp]
theorem rotVec_rotVec_neg (θ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    rotVec θ (rotVec (-θ) y) = y := by
  simpa using rotVec_neg_rotVec (-θ) y

theorem inner_rotVec (θ : ℝ) (y z : EuclideanSpace ℝ (Fin 2)) :
    ⟪rotVec θ y, rotVec θ z⟫ = ⟪y, z⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    rotVec_apply_zero, rotVec_apply_one]
  have h := Real.sin_sq_add_cos_sq θ
  linear_combination (y 0 * z 0 + y 1 * z 1) * h

/-- Transform a reference acoustic state field `uRef(x̂, t̂)` by rotation angle `θ` and positive
spatial/temporal scale `s`: `u(x, t) = (p̂(Rθ⁻¹ x / s, t / s), Rθ v̂(Rθ⁻¹ x / s, t / s))`. -/
def transformWaveSolution (θ s : ℝ)
    (uRef : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let xHat := s⁻¹ • rotVec (-θ) x
  let tHat := s⁻¹ * t
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun a ↦
    if a = 0 then uRef xHat tHat 0
    else if a = 1 then Real.cos θ * uRef xHat tHat 1 - Real.sin θ * uRef xHat tHat 2
    else Real.sin θ * uRef xHat tHat 1 + Real.cos θ * uRef xHat tHat 2

@[simp, grind =]
theorem transformWaveSolution_apply_zero (θ s : ℝ)
    (uRef : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    transformWaveSolution θ s uRef x t 0 = uRef (s⁻¹ • rotVec (-θ) x) (s⁻¹ * t) 0 := by rfl

@[simp, grind =]
theorem transformWaveSolution_apply_one (θ s : ℝ)
    (uRef : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    transformWaveSolution θ s uRef x t 1 =
      Real.cos θ * uRef (s⁻¹ • rotVec (-θ) x) (s⁻¹ * t) 1 -
        Real.sin θ * uRef (s⁻¹ • rotVec (-θ) x) (s⁻¹ * t) 2 := by rfl

@[simp, grind =]
theorem transformWaveSolution_apply_two (θ s : ℝ)
    (uRef : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    transformWaveSolution θ s uRef x t 2 =
      Real.sin θ * uRef (s⁻¹ • rotVec (-θ) x) (s⁻¹ * t) 1 +
        Real.cos θ * uRef (s⁻¹ • rotVec (-θ) x) (s⁻¹ * t) 2 := by rfl

private def rotStateLinear (θ : ℝ) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun w := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun a ↦
    if a = 0 then w 0
    else if a = 1 then Real.cos θ * w 1 - Real.sin θ * w 2
    else Real.sin θ * w 1 + Real.cos θ * w 2
  map_add' w₁ w₂ := by
    ext a
    fin_cases a <;> simp <;> ring
  map_smul' r w := by
    ext a
    fin_cases a <;> simp <;> ring

private def rotStateCLM (θ : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (rotStateLinear θ).toContinuousLinearMap

private def invScaleRotLinear (θ s : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun y := s⁻¹ • rotVec (-θ) y
  map_add' y₁ y₂ := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r y := by
    ext i
    fin_cases i <;> simp <;> ring

private def invScaleRotCLM (θ s : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (invScaleRotLinear θ s).toContinuousLinearMap

private lemma transformWaveSolution_eq_comp (θ s : ℝ)
    (uRef : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    transformWaveSolution θ s uRef x t =
      rotStateCLM θ (uRef (invScaleRotCLM θ s x) (s⁻¹ * t)) := by
  ext a
  fin_cases a <;> rfl

/-- Rotation and positive scaling preserve solutions of the 2D acoustic wave equation. -/
theorem isWavePDESolution_transformWaveSolution {c θ s T : ℝ} (hs : 0 < s)
    {ΩRef : Set (EuclideanSpace ℝ (Fin 2))}
    {uRef : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsWavePDESolution c ΩRef (T / s) uRef) :
    IsWavePDESolution c {x | s⁻¹ • rotVec (-θ) x ∈ ΩRef} T
      (transformWaveSolution θ s uRef) := by
  intro x hx t ht
  have htHat : s⁻¹ * t ∈ Set.Ioo 0 (T / s) := by
    constructor
    · exact mul_pos (inv_pos.2 hs) ht.1
    · rw [div_eq_inv_mul]
      exact mul_lt_mul_of_pos_left ht.2 (inv_pos.2 hs)
  obtain ⟨hdt, hdx, hpde⟩ := hsol (s⁻¹ • rotVec (-θ) x) hx (s⁻¹ * t) htHat
  have hlin_t : HasDerivAt (fun r : ℝ ↦ s⁻¹ * r) (s⁻¹ * 1) t :=
    (hasDerivAt_id t).const_mul s⁻¹
  have hdt_comp : HasDerivAt (fun r ↦ transformWaveSolution θ s uRef x r)
      (rotStateCLM θ (s⁻¹ • deriv (fun r ↦ uRef (s⁻¹ • rotVec (-θ) x) r) (s⁻¹ * t))) t := by
    have h1 := hdt.hasDerivAt.scomp t hlin_t
    have h2 := (rotStateCLM θ).hasFDerivAt.comp_hasDerivAt t h1
    simpa only [Function.comp_def, transformWaveSolution_eq_comp, invScaleRotCLM,
      invScaleRotLinear, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, mul_one] using h2
  have hdx_comp : HasFDerivAt (fun y ↦ transformWaveSolution θ s uRef y t)
      ((rotStateCLM θ).comp
        ((fderiv ℝ (fun z ↦ uRef z (s⁻¹ * t)) (s⁻¹ • rotVec (-θ) x)).comp
          (invScaleRotCLM θ s))) x := by
    have h1 := hdx.hasFDerivAt.comp x (invScaleRotCLM θ s).hasFDerivAt
    have h2 := (rotStateCLM θ).hasFDerivAt.comp x h1
    simpa only [Function.comp_def, transformWaveSolution_eq_comp, invScaleRotCLM,
      invScaleRotLinear, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk] using h2
  refine ⟨hdt_comp.differentiableAt, hdx_comp.differentiableAt, ?_⟩
  rw [hdt_comp.deriv, hdx_comp.fderiv]
  have hrot0 : invScaleRotCLM θ s (EuclideanSpace.single 0 1) =
      (s⁻¹ * Real.cos θ) • EuclideanSpace.single 0 1 +
        (-s⁻¹ * Real.sin θ) • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [invScaleRotCLM, invScaleRotLinear, EuclideanSpace.single]
  have hrot1 : invScaleRotCLM θ s (EuclideanSpace.single 1 1) =
      (s⁻¹ * Real.sin θ) • EuclideanSpace.single 0 1 +
        (s⁻¹ * Real.cos θ) • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [invScaleRotCLM, invScaleRotLinear, EuclideanSpace.single]
  have hpde0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hpde
  have hpde1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hpde
  have hpde2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hpde
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [PiLp.add_apply, PiLp.zero_apply, Fin.sum_univ_two, physFlux_zero_apply,
    physFlux_one_apply, ↓reduceIte, one_ne_zero, h12, h20, h21] at hpde0 hpde1 hpde2
  ext a
  fin_cases a
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, map_smul, hrot0, hrot1, map_add, Fin.sum_univ_two,
      physFlux_zero_apply, physFlux_one_apply, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply, rotStateCLM, rotStateLinear, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.equiv_symm_apply, one_ne_zero, h20, h21]
    have htrig := Real.sin_sq_add_cos_sq θ
    set df0 := fderiv ℝ (fun z ↦ uRef z (s⁻¹ * t)) (s⁻¹ • rotVec (-θ) x) (EuclideanSpace.single 0 1)
    set df1 := fderiv ℝ (fun z ↦ uRef z (s⁻¹ * t)) (s⁻¹ • rotVec (-θ) x) (EuclideanSpace.single 1 1)
    linear_combination s⁻¹ * hpde0 + (s⁻¹ * c * (df0 1 + df1 2)) * htrig
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, map_smul, hrot0, hrot1, map_add, Fin.sum_univ_two,
      physFlux_zero_apply, physFlux_one_apply, one_ne_zero, ↓reduceIte, PiLp.smul_apply,
      smul_eq_mul, PiLp.zero_apply, rotStateCLM, rotStateLinear,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.equiv_symm_apply, h12]
    linear_combination (s⁻¹ * Real.cos θ) * hpde1 - (s⁻¹ * Real.sin θ) * hpde2
  · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, map_smul, hrot0, hrot1, map_add, Fin.sum_univ_two,
      physFlux_zero_apply, physFlux_one_apply, h20, h21, ↓reduceIte, PiLp.smul_apply,
      smul_eq_mul, PiLp.zero_apply, rotStateCLM, rotStateLinear,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.equiv_symm_apply]
    linear_combination (s⁻¹ * Real.sin θ) * hpde1 + (s⁻¹ * Real.cos θ) * hpde2

/-- Rotation and positive scaling preserve the reflecting wall boundary condition `v · n = 0`
when the boundary normal rotates as `n(x) = rotVec θ (nRef(s⁻¹ • rotVec (-θ) x))`. -/
theorem satisfiesWallBC_transformWaveSolution {θ s T : ℝ} (hs : 0 < s)
    {ΓRef : Set (EuclideanSpace ℝ (Fin 2))}
    {nRef : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {uRef : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hbc : SatisfiesWallBC ΓRef nRef (T / s) uRef) :
    SatisfiesWallBC {x | s⁻¹ • rotVec (-θ) x ∈ ΓRef}
      (fun x ↦ rotVec θ (nRef (s⁻¹ • rotVec (-θ) x))) T
      (transformWaveSolution θ s uRef) := by
  intro x hx t ht
  have htHat : s⁻¹ * t ∈ Set.Icc 0 (T / s) := by
    refine ⟨mul_nonneg (inv_nonneg.2 hs.le) ht.1, ?_⟩
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.2 hs.le)
  have h0 := hbc (s⁻¹ • rotVec (-θ) x) hx (s⁻¹ * t) htHat
  simp only [transformWaveSolution_apply_one, transformWaveSolution_apply_two,
    rotVec_apply_zero, rotVec_apply_one]
  have htrig := Real.sin_sq_add_cos_sq θ
  set v1 := uRef (s⁻¹ • rotVec (-θ) x) (s⁻¹ * t) 1
  set v2 := uRef (s⁻¹ • rotVec (-θ) x) (s⁻¹ * t) 2
  set n1 := nRef (s⁻¹ • rotVec (-θ) x) 0
  set n2 := nRef (s⁻¹ • rotVec (-θ) x) 1
  linear_combination h0 + (v1 * n1 + v2 * n2) * htrig

end ContinuousWavePDE

/-! ### 2. Discrete Total Energy, `L²`, `L^∞`, and Filtered `L^∞_ρ` Error Norms -/

section Norms

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))} (M : CutCellMesh Ω)

/-- Discrete total energy `E_h(t) = ‖u_h(·, t)‖_{L²}` (`main.tex:1305`). -/
def discreteTotalEnergy {r : ℕ} (u : DGFunction M r) : ℝ :=
  Real.sqrt (l2NormSq M u)

theorem discreteTotalEnergy_def {r : ℕ} (u : DGFunction M r) :
    discreteTotalEnergy M u = Real.sqrt (l2NormSq M u) := by rfl

@[simp]
theorem discreteTotalEnergy_nonneg {r : ℕ} (u : DGFunction M r) :
    0 ≤ discreteTotalEnergy M u :=
  Real.sqrt_nonneg _

theorem discreteTotalEnergy_sq {r : ℕ} (u : DGFunction M r) :
    discreteTotalEnergy M u ^ 2 = l2NormSq M u :=
  Real.sq_sqrt (l2NormSq_nonneg M u)

theorem discreteTotalEnergy_eq_zero_iff {r : ℕ} (u : DGFunction M r) :
    discreteTotalEnergy M u = 0 ↔ u = 0 := by
  rw [discreteTotalEnergy_def, Real.sqrt_eq_zero (l2NormSq_nonneg M u), l2NormSq_eq_zero_iff]

/-- Mesh `L²` error norm `(∑_{E ∈ M_h} ∫_E e(x)² dx)^{1/2}` (`main.tex:1156`). -/
def l2ErrorNorm (e : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  Real.sqrt (∑ E : M.Cell, ∫ x in M.cell E, (e x) ^ 2)

theorem l2ErrorNorm_def (e : EuclideanSpace ℝ (Fin 2) → ℝ) :
    l2ErrorNorm M e = Real.sqrt (∑ E : M.Cell, ∫ x in M.cell E, (e x) ^ 2) := by rfl

@[simp]
theorem l2ErrorNorm_nonneg (e : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ l2ErrorNorm M e :=
  Real.sqrt_nonneg _

theorem l2ErrorNorm_sq (e : EuclideanSpace ℝ (Fin 2) → ℝ) :
    l2ErrorNorm M e ^ 2 = ∑ E : M.Cell, ∫ x in M.cell E, (e x) ^ 2 := by
  refine Real.sq_sqrt (Finset.sum_nonneg fun E _ ↦ ?_)
  exact setIntegral_nonneg (M.measurableSet_cell E) fun _ _ ↦ sq_nonneg _

/-- Cellwise `L^∞` norm `‖e‖_{E, ∞} = sup_{x ∈ E} |e(x)|` (`main.tex:1161`). -/
def cellLInfNorm (E : M.Cell) (e : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  sSup ((fun x ↦ |e x|) '' M.cell E)

theorem cellLInfNorm_def (E : M.Cell) (e : EuclideanSpace ℝ (Fin 2) → ℝ) :
    cellLInfNorm M E e = sSup ((fun x ↦ |e x|) '' M.cell E) := by rfl

/-- Boundedness of `|e|` on `M.cell E` when `e` is continuous on `closure (M.cell E)`. -/
theorem bddAbove_abs_image_cell_of_continuousOn {E : M.Cell}
    {e : EuclideanSpace ℝ (Fin 2) → ℝ} (hcont : ContinuousOn e (closure (M.cell E))) :
    BddAbove ((fun x ↦ |e x|) '' M.cell E) := by
  have hcomp : IsCompact ((fun x ↦ |e x|) '' closure (M.cell E)) :=
    (M.isCompact_closure_cell E).image_of_continuousOn hcont.abs
  exact hcomp.bddAbove.mono (image_mono subset_closure)

theorem cellLInfNorm_nonneg {E : M.Cell} {e : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hbdd : BddAbove ((fun x ↦ |e x|) '' M.cell E)) :
    0 ≤ cellLInfNorm M E e := by
  obtain ⟨x, hx⟩ := M.cell_nonempty E
  exact (abs_nonneg (e x)).trans (le_csSup hbdd ⟨x, hx, rfl⟩)

theorem cellLInfNorm_nonneg_of_continuousOn {E : M.Cell}
    {e : EuclideanSpace ℝ (Fin 2) → ℝ} (hcont : ContinuousOn e (closure (M.cell E))) :
    0 ≤ cellLInfNorm M E e :=
  cellLInfNorm_nonneg M (bddAbove_abs_image_cell_of_continuousOn M hcont)

theorem abs_le_cellLInfNorm {E : M.Cell} {e : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hbdd : BddAbove ((fun x ↦ |e x|) '' M.cell E))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ M.cell E) :
    |e x| ≤ cellLInfNorm M E e :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Global mesh `L^∞` error norm `‖e‖_∞ = sup_{E ∈ M_h} ‖e‖_{E, ∞}` (`main.tex:1160`). -/
def meshLInfNorm (e : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun E ↦ cellLInfNorm M E e)

theorem meshLInfNorm_def (e : EuclideanSpace ℝ (Fin 2) → ℝ) :
    meshLInfNorm M e = Finset.univ.sup' Finset.univ_nonempty (fun E ↦ cellLInfNorm M E e) := by
  rfl

theorem cellLInfNorm_le_meshLInfNorm (E : M.Cell) (e : EuclideanSpace ℝ (Fin 2) → ℝ) :
    cellLInfNorm M E e ≤ meshLInfNorm M e :=
  Finset.le_sup' (fun E' ↦ cellLInfNorm M E' e) (Finset.mem_univ E)

theorem meshLInfNorm_nonneg {e : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hbdd : ∀ E : M.Cell, BddAbove ((fun x ↦ |e x|) '' M.cell E)) :
    0 ≤ meshLInfNorm M e := by
  obtain ⟨E₀⟩ := M.cellNonempty
  exact (cellLInfNorm_nonneg M (hbdd E₀)).trans (cellLInfNorm_le_meshLInfNorm M E₀ e)

/-- Volume-fraction-filtered submesh `M_{h, ρ} = {E ∈ M_h : |E| / |Ê| > ρ}` (`main.tex:1169`). -/
def filteredMeshCells (ρ : ℝ) : Finset M.Cell :=
  Finset.univ.filter (fun E ↦ ρ < M.cellMeasure E / M.bgMeasure E)

theorem filteredMeshCells_def (ρ : ℝ) :
    filteredMeshCells M ρ =
      Finset.univ.filter (fun E ↦ ρ < M.cellMeasure E / M.bgMeasure E) := by rfl

@[simp]
theorem mem_filteredMeshCells {ρ : ℝ} {E : M.Cell} :
    E ∈ filteredMeshCells M ρ ↔ ρ < M.cellMeasure E / M.bgMeasure E := by
  simp [filteredMeshCells_def]

theorem filteredMeshCells_subset_of_le {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    filteredMeshCells M ρ₂ ⊆ filteredMeshCells M ρ₁ := by
  intro E hE
  rw [mem_filteredMeshCells] at hE ⊢
  exact hρ.trans_lt hE

/-- Filtered `L^∞_ρ` error norm `‖e‖_{∞, ρ} = sup_{E ∈ M_{h, ρ}} ‖e‖_{E, ∞}`
(`eq: filtered inf norm`, `main.tex:1173`). -/
def filteredLInfNorm (ρ : ℝ) (e : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  if h : (filteredMeshCells M ρ).Nonempty then
    (filteredMeshCells M ρ).sup' h (fun E ↦ cellLInfNorm M E e)
  else 0

theorem filteredLInfNorm_def (ρ : ℝ) (e : EuclideanSpace ℝ (Fin 2) → ℝ) :
    filteredLInfNorm M ρ e =
      if h : (filteredMeshCells M ρ).Nonempty then
        (filteredMeshCells M ρ).sup' h (fun E ↦ cellLInfNorm M E e)
      else 0 := by rfl

theorem filteredLInfNorm_of_nonempty {ρ : ℝ} (e : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hne : (filteredMeshCells M ρ).Nonempty) :
    filteredLInfNorm M ρ e = (filteredMeshCells M ρ).sup' hne (fun E ↦ cellLInfNorm M E e) := by
  simp [filteredLInfNorm_def, hne]

theorem filteredLInfNorm_nonneg (ρ : ℝ) {e : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hbdd : ∀ E : M.Cell, BddAbove ((fun x ↦ |e x|) '' M.cell E)) :
    0 ≤ filteredLInfNorm M ρ e := by
  rw [filteredLInfNorm_def]
  split_ifs with hne
  · obtain ⟨E, _⟩ := hne
    exact (cellLInfNorm_nonneg M (hbdd E)).trans
      (Finset.le_sup' (fun E' ↦ cellLInfNorm M E' e) ‹E ∈ filteredMeshCells M ρ›)
  · exact le_rfl

/-- Increasing the volume-fraction filter threshold `ρ₁ ≤ ρ₂` monotonically decreases
`‖e‖_{∞, ρ}` whenever `M_{h, ρ₂}` is nonempty. -/
theorem filteredLInfNorm_mono_anti {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂)
    (e : EuclideanSpace ℝ (Fin 2) → ℝ) (hne₂ : (filteredMeshCells M ρ₂).Nonempty) :
    filteredLInfNorm M ρ₂ e ≤ filteredLInfNorm M ρ₁ e := by
  have hsub := filteredMeshCells_subset_of_le M hρ
  have hne₁ : (filteredMeshCells M ρ₁).Nonempty := hne₂.mono hsub
  rw [filteredLInfNorm_of_nonempty M e hne₂, filteredLInfNorm_of_nonempty M e hne₁]
  refine Finset.sup'_le hne₂ _ fun E hE ↦ ?_
  exact Finset.le_sup' (fun E' ↦ cellLInfNorm M E' e) (hsub hE)

/-- The filtered `L^∞_ρ` error norm is bounded above by the full mesh `L^∞` error norm. -/
theorem filteredLInfNorm_le_meshLInfNorm (ρ : ℝ) {e : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hbdd : ∀ E : M.Cell, BddAbove ((fun x ↦ |e x|) '' M.cell E)) :
    filteredLInfNorm M ρ e ≤ meshLInfNorm M e := by
  rw [filteredLInfNorm_def]
  split_ifs with hne
  · refine Finset.sup'_le hne _ fun E _ ↦ ?_
    exact cellLInfNorm_le_meshLInfNorm M E e
  · exact meshLInfNorm_nonneg M hbdd

end Norms

/-! ### 3. Private Calculus Helper for 3-Component Fields on `ℝ²` -/

section CalcHelpers

private def coordProj (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap

private lemma coordProj_single (j k : Fin 2) :
    coordProj j (EuclideanSpace.single k 1) = if j = k then 1 else 0 := by
  by_cases h : j = k
  · subst h
    simp [coordProj, EuclideanSpace.single]
  · simp [coordProj, EuclideanSpace.single, h]

private lemma hasDerivAt_eucl3_of_coords
    {f : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} {d' : Fin 3 → ℝ}
    (hcomp : ∀ a : Fin 3, HasDerivAt (fun s ↦ f s a) (d' a) t) :
    HasDerivAt f ((WithLp.equiv 2 (Fin 3 → ℝ)).symm d') t := by
  let L : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap
  have heq : f = L ∘ (fun s a ↦ f s a) := by
    ext s a
    rfl
  rw [heq]
  have hf := L.hasFDerivAt.comp t (hasFDerivAt_pi.2 fun a ↦ (hcomp a).hasFDerivAt)
  simpa [L] using hf.hasDerivAt

private lemma hasFDerivAt_eucl3_of_coords
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 2)} {g' : Fin 3 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hcomp : ∀ a : Fin 3, HasFDerivAt (fun y ↦ f y a) (g' a) x) :
    DifferentiableAt ℝ f x ∧
      (∀ a : Fin 3,
        fderiv ℝ f x (EuclideanSpace.single 0 1) a = g' a (EuclideanSpace.single 0 1)) ∧
      (∀ a : Fin 3,
        fderiv ℝ f x (EuclideanSpace.single 1 1) a = g' a (EuclideanSpace.single 1 1)) := by
  let L : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    L.comp (ContinuousLinearMap.pi g')
  have hf : HasFDerivAt f D x := by
    have heq : f = L ∘ (fun y a ↦ f y a) := by
      ext y a
      rfl
    rw [heq]
    exact L.hasFDerivAt.comp x (hasFDerivAt_pi.2 hcomp)
  refine ⟨hf.differentiableAt, fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [hf.fderiv]
    rfl
  · rw [hf.fderiv]
    rfl

end CalcHelpers

/-! ### 4. Test 1: Rotated Square Standing-Wave Exact Solution (§5.3) -/

section Test1

/-- Reference standing-wave exact solution on `[0, 1]²` for Test 1 (`main.tex:1202-1204`). -/
def test1RefSolution (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun a ↦
    if a = 0 then
      Real.sqrt 2 * Real.pi *
        (Real.sin (Real.sqrt 2 * Real.pi * t) - Real.cos (Real.sqrt 2 * Real.pi * t)) *
        Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1)
    else if a = 1 then
      -Real.pi *
        (Real.cos (Real.sqrt 2 * Real.pi * t) + Real.sin (Real.sqrt 2 * Real.pi * t)) *
        Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1)
    else
      -Real.pi *
        (Real.cos (Real.sqrt 2 * Real.pi * t) + Real.sin (Real.sqrt 2 * Real.pi * t)) *
        Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1)

@[simp, grind =]
theorem test1RefSolution_apply_zero (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    test1RefSolution x t 0 =
      Real.sqrt 2 * Real.pi *
        (Real.sin (Real.sqrt 2 * Real.pi * t) - Real.cos (Real.sqrt 2 * Real.pi * t)) *
        Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) := by rfl

@[simp, grind =]
theorem test1RefSolution_apply_one (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    test1RefSolution x t 1 =
      -Real.pi *
        (Real.cos (Real.sqrt 2 * Real.pi * t) + Real.sin (Real.sqrt 2 * Real.pi * t)) *
        Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) := by rfl

@[simp, grind =]
theorem test1RefSolution_apply_two (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    test1RefSolution x t 2 =
      -Real.pi *
        (Real.cos (Real.sqrt 2 * Real.pi * t) + Real.sin (Real.sqrt 2 * Real.pi * t)) *
        Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) := by rfl

/-- `test1RefSolution` solves the 2D acoustic wave equation with `c = 1` on `(0, 1)² × (0, T)`. -/
theorem isWavePDESolution_test1RefSolution (T : ℝ) :
    IsWavePDESolution 1 {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1} T test1RefSolution := by
  intro x _ t _
  set ω := Real.sqrt 2 * Real.pi
  set S := Real.sin (ω * t) - Real.cos (ω * t)
  set C := Real.cos (ω * t) + Real.sin (ω * t)
  have hωt : HasDerivAt (fun s : ℝ ↦ ω * s) (ω * 1) t := (hasDerivAt_id t).const_mul ω
  have hS := hωt.sin.sub hωt.cos
  have hC := hωt.cos.add hωt.sin
  have hdt := hasDerivAt_eucl3_of_coords (f := fun s ↦ test1RefSolution x s) (t := t)
    (d' := fun a ↦
      if a = 0 then
        (ω * (Real.cos (ω * t) * (ω * 1) - -Real.sin (ω * t) * (ω * 1))) *
          Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1)
      else if a = 1 then
        (-Real.pi * (-Real.sin (ω * t) * (ω * 1) + Real.cos (ω * t) * (ω * 1))) *
          Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1)
      else
        (-Real.pi * (-Real.sin (ω * t) * (ω * 1) + Real.cos (ω * t) * (ω * 1))) *
          Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1)) fun a ↦ by
      fin_cases a
      · exact ((hS.const_mul ω).mul_const (Real.cos (Real.pi * x 0))).mul_const
          (Real.cos (Real.pi * x 1))
      · exact ((hC.const_mul (-Real.pi)).mul_const (Real.sin (Real.pi * x 0))).mul_const
          (Real.cos (Real.pi * x 1))
      · exact ((hC.const_mul (-Real.pi)).mul_const (Real.cos (Real.pi * x 0))).mul_const
          (Real.sin (Real.pi * x 1))
  have hcos0 := (((coordProj 0).hasFDerivAt (x := x)).const_mul Real.pi).cos
  have hsin0 := (((coordProj 0).hasFDerivAt (x := x)).const_mul Real.pi).sin
  have hcos1 := (((coordProj 1).hasFDerivAt (x := x)).const_mul Real.pi).cos
  have hsin1 := (((coordProj 1).hasFDerivAt (x := x)).const_mul Real.pi).sin
  have hspatial := hasFDerivAt_eucl3_of_coords (f := fun y ↦ test1RefSolution y t) (x := x)
    (g' := fun a ↦
      if a = 0 then (ω * S) • (Real.cos (Real.pi * (coordProj 0) x) •
        (-Real.sin (Real.pi * (coordProj 1) x) • (Real.pi • coordProj 1)) +
        Real.cos (Real.pi * (coordProj 1) x) •
          (-Real.sin (Real.pi * (coordProj 0) x) • (Real.pi • coordProj 0)))
      else if a = 1 then (-Real.pi * C) • (Real.sin (Real.pi * (coordProj 0) x) •
        (-Real.sin (Real.pi * (coordProj 1) x) • (Real.pi • coordProj 1)) +
        Real.cos (Real.pi * (coordProj 1) x) •
          (Real.cos (Real.pi * (coordProj 0) x) • (Real.pi • coordProj 0)))
      else (-Real.pi * C) • (Real.cos (Real.pi * (coordProj 0) x) •
        (Real.cos (Real.pi * (coordProj 1) x) • (Real.pi • coordProj 1)) +
        Real.sin (Real.pi * (coordProj 1) x) •
          (-Real.sin (Real.pi * (coordProj 0) x) • (Real.pi • coordProj 0))))
    fun a ↦ by
      fin_cases a
      · simp only [Fin.zero_eta, Fin.isValue, test1RefSolution_apply_zero, ite_true]
        have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
            ω * S * Real.cos (Real.pi * y 0) * Real.cos (Real.pi * y 1)) =
            (fun y ↦ ω * S * (Real.cos (Real.pi * y 0) * Real.cos (Real.pi * y 1))) :=
          funext fun y ↦
            mul_assoc (ω * S) (Real.cos (Real.pi * y 0)) (Real.cos (Real.pi * y 1))
        rw [hfun]
        exact (hcos0.mul hcos1).const_mul (ω * S)
      · simp only [Fin.mk_one, Fin.isValue, test1RefSolution_apply_one, one_ne_zero, ite_false,
          ite_true]
        have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
            -Real.pi * C * Real.sin (Real.pi * y 0) * Real.cos (Real.pi * y 1)) =
            (fun y ↦ -Real.pi * C * (Real.sin (Real.pi * y 0) * Real.cos (Real.pi * y 1))) :=
          funext fun y ↦
            mul_assoc (-Real.pi * C) (Real.sin (Real.pi * y 0)) (Real.cos (Real.pi * y 1))
        rw [hfun]
        exact (hsin0.mul hcos1).const_mul (-Real.pi * C)
      · simp only [Fin.reduceFinMk, Fin.isValue, test1RefSolution_apply_two,
          (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), ite_false]
        have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
            -Real.pi * C * Real.cos (Real.pi * y 0) * Real.sin (Real.pi * y 1)) =
            (fun y ↦ -Real.pi * C * (Real.cos (Real.pi * y 0) * Real.sin (Real.pi * y 1))) :=
          funext fun y ↦
            mul_assoc (-Real.pi * C) (Real.cos (Real.pi * y 0)) (Real.sin (Real.pi * y 1))
        rw [hfun]
        exact (hcos0.mul hsin1).const_mul (-Real.pi * C)
  obtain ⟨hdx, hdf0, hdf1⟩ := hspatial
  refine ⟨hdt.differentiableAt, hdx, ?_⟩
  rw [hdt.deriv]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  ext a
  fin_cases a
  · simp [Fin.sum_univ_two, physFlux_zero_apply, physFlux_one_apply, hdf0, hdf1, coordProj]
    linear_combination
      (Real.pi ^ 2 * C * Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1)) * hsq2
  · simp [Fin.sum_univ_two, physFlux_zero_apply, physFlux_one_apply, hdf0, coordProj]
    ring
  · simp [Fin.sum_univ_two, physFlux_zero_apply, physFlux_one_apply, hdf1, coordProj]
    ring

/-- Outward unit normal on the four edges of the unit square `[0, 1]²`. -/
def unitSquareOutNormal (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if x 0 = 0 then -EuclideanSpace.single 0 1
  else if x 0 = 1 then EuclideanSpace.single 0 1
  else if x 1 = 0 then -EuclideanSpace.single 1 1
  else EuclideanSpace.single 1 1

/-- `test1RefSolution` satisfies the reflecting wall boundary condition `v · n = 0` on all four
edges of `[0, 1]²` (`x 0 = 0`, `x 0 = 1`, `x 1 = 0`, `x 1 = 1`) for all `t`. -/
theorem test1RefSolution_wallBC (T : ℝ) :
    SatisfiesWallBC {x : EuclideanSpace ℝ (Fin 2) |
      (x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1)} unitSquareOutNormal T test1RefSolution := by
  intro x hx t _
  simp only [unitSquareOutNormal]
  split_ifs with h0 h1 h2
  · simp [test1RefSolution_apply_one, EuclideanSpace.single, h0]
  · simp [test1RefSolution_apply_one, EuclideanSpace.single, h1]
  · simp [test1RefSolution_apply_two, EuclideanSpace.single, h2]
  · rcases hx with hx0 | hx1 | hy0 | hy1
    · exact absurd hx0 h0
    · exact absurd hx1 h1
    · exact absurd hy0 h2
    · simp [test1RefSolution_apply_two, EuclideanSpace.single, hy1]

end Test1

/-! ### 5. Test 2: Rotated Channel Traveling Plane-Wave Exact Solution (§5.4) -/

section Test2

/-- Reference traveling plane-wave solution on `[0, 1]²` for Test 2 (`main.tex:1297-1299`). -/
def test2RefSolution (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun a ↦
    if a = 0 then Real.sin (2 * Real.pi * (x 0 - t))
    else if a = 1 then Real.sin (2 * Real.pi * (x 0 - t))
    else 0

@[simp, grind =]
theorem test2RefSolution_apply_zero (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    test2RefSolution x t 0 = Real.sin (2 * Real.pi * (x 0 - t)) := by rfl

@[simp, grind =]
theorem test2RefSolution_apply_one (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    test2RefSolution x t 1 = Real.sin (2 * Real.pi * (x 0 - t)) := by rfl

@[simp, grind =]
theorem test2RefSolution_apply_two (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    test2RefSolution x t 2 = 0 := by rfl

/-- `test2RefSolution` solves the 2D acoustic wave equation with `c = 1` on any open `Ω`. -/
theorem isWavePDESolution_test2RefSolution (Ω : Set (EuclideanSpace ℝ (Fin 2))) (T : ℝ) :
    IsWavePDESolution 1 Ω T test2RefSolution := by
  intro x _ t _
  have harg_t : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (x 0 - s)) (2 * Real.pi * -1) t :=
    ((hasDerivAt_id t).const_sub (x 0)).const_mul (2 * Real.pi)
  have hsin_t := harg_t.sin
  have hdt := hasDerivAt_eucl3_of_coords (f := fun s ↦ test2RefSolution x s) (t := t)
    (d' := fun a ↦
      if a = 0 then Real.cos (2 * Real.pi * (x 0 - t)) * (2 * Real.pi * -1)
      else if a = 1 then Real.cos (2 * Real.pi * (x 0 - t)) * (2 * Real.pi * -1)
      else 0) fun a ↦ by
      fin_cases a
      · exact hsin_t
      · exact hsin_t
      · exact hasDerivAt_const t (0 : ℝ)
  have hsin_x := ((((coordProj 0).hasFDerivAt (x := x)).sub_const t).const_mul (2 * Real.pi)).sin
  have hspatial := hasFDerivAt_eucl3_of_coords (f := fun y ↦ test2RefSolution y t) (x := x)
    (g' := fun a ↦
      if a = 0 then Real.cos (2 * Real.pi * (x 0 - t)) • ((2 * Real.pi) • coordProj 0)
      else if a = 1 then Real.cos (2 * Real.pi * (x 0 - t)) • ((2 * Real.pi) • coordProj 0)
      else 0) fun a ↦ by
      fin_cases a
      · exact hsin_x
      · exact hsin_x
      · exact hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x
  obtain ⟨hdx, hdf0, hdf1⟩ := hspatial
  refine ⟨hdt.differentiableAt, hdx, ?_⟩
  rw [hdt.deriv]
  ext a
  fin_cases a <;>
    simp [Fin.sum_univ_two, physFlux_zero_apply, physFlux_one_apply, hdf0, hdf1, coordProj_single]

/-- `test2RefSolution` is `1`-periodic in the longitudinal coordinate `x 0`. -/
theorem test2RefSolution_periodic (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    test2RefSolution (x + EuclideanSpace.single 0 1) t = test2RefSolution x t := by
  ext a
  fin_cases a
  · simp only [Fin.zero_eta, Fin.isValue, test2RefSolution_apply_zero, PiLp.add_apply,
      EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
    have harg : 2 * Real.pi * (x 0 + 1 - t) = 2 * Real.pi * (x 0 - t) + 2 * Real.pi := by ring
    rw [harg, Real.sin_add_two_pi]
  · simp only [Fin.mk_one, Fin.isValue, test2RefSolution_apply_one, PiLp.add_apply,
      EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
    have harg : 2 * Real.pi * (x 0 + 1 - t) = 2 * Real.pi * (x 0 - t) + 2 * Real.pi := by ring
    rw [harg, Real.sin_add_two_pi]
  · simp

/-- `test2RefSolution` satisfies the reflecting wall boundary condition `v · (0, ±1) = 0` on
horizontal walls (`main.tex:1299`). -/
theorem test2RefSolution_wallBC_horizontal (Γ : Set (EuclideanSpace ℝ (Fin 2))) (s : ℝ) (T : ℝ) :
    SatisfiesWallBC Γ (fun _ ↦ s • EuclideanSpace.single 1 1) T test2RefSolution := by
  intro x _ t _
  simp [test2RefSolution_apply_two, EuclideanSpace.single]

/-- `45°`-rotated plane-wave exact solution for the periodic rotated channel (`main.tex:1295-1301`).
-/
def test2RotatedSolution (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  transformWaveSolution (Real.pi / 4) 1 test2RefSolution x t

theorem test2RotatedSolution_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    test2RotatedSolution x t =
      transformWaveSolution (Real.pi / 4) 1 test2RefSolution x t := by rfl

/-- `test2RotatedSolution` solves the 2D acoustic wave equation with `c = 1` on any domain `Ω`. -/
theorem isWavePDESolution_test2RotatedSolution (Ω : Set (EuclideanSpace ℝ (Fin 2))) (T : ℝ) :
    IsWavePDESolution 1 Ω T test2RotatedSolution := by
  have h := isWavePDESolution_transformWaveSolution (c := 1) (θ := Real.pi / 4) (s := 1)
    (T := T) zero_lt_one (isWavePDESolution_test2RefSolution univ (T / 1))
  intro x _ t ht
  exact h x trivial t ht

/-- Along the `45°` rotated channel walls with normal `(1 / √2, -1 / √2)`, `test2RotatedSolution`
satisfies the reflecting wall boundary condition `v · n = 0` (`main.tex:1295`). -/
theorem test2RotatedSolution_wallBC_diag (Γ : Set (EuclideanSpace ℝ (Fin 2))) (T : ℝ) :
    SatisfiesWallBC Γ
      (fun _ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦
        if i = 0 then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2))
      T test2RotatedSolution := by
  intro x _ t _
  simp only [test2RotatedSolution_def, transformWaveSolution_apply_one,
    transformWaveSolution_apply_two, test2RefSolution_apply_one, test2RefSolution_apply_two,
    WithLp.equiv_symm_apply, ↓reduceIte, one_ne_zero, mul_zero, sub_zero, add_zero,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

/-- `test2RotatedSolution` is `1`-periodic along the `45°` rotated channel direction
`rotVec (Real.pi / 4) (EuclideanSpace.single 0 1)`. -/
theorem test2RotatedSolution_periodic (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    test2RotatedSolution (x + rotVec (Real.pi / 4) (EuclideanSpace.single 0 1)) t =
      test2RotatedSolution x t := by
  have hshift :
      (1 : ℝ)⁻¹ • rotVec (-(Real.pi / 4))
        (x + rotVec (Real.pi / 4) (EuclideanSpace.single 0 1)) =
      (1 : ℝ)⁻¹ • rotVec (-(Real.pi / 4)) x + EuclideanSpace.single 0 1 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    ext i
    fin_cases i
    · simp only [inv_one, one_smul, Fin.zero_eta, Fin.isValue, rotVec_apply_zero,
        PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte,
        Real.cos_neg, Real.sin_neg, rotVec_apply_one, mul_one]
      have htrig := Real.sin_sq_add_cos_sq (Real.pi / 4)
      linear_combination htrig
    · simp only [inv_one, one_smul, Fin.mk_one, Fin.isValue, rotVec_apply_one,
        PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply, h10, ↓reduceIte,
        Real.sin_neg, Real.cos_neg, rotVec_apply_zero, mul_one]
      ring
  rw [test2RotatedSolution_def, test2RotatedSolution_def]
  simp only [transformWaveSolution, hshift, test2RefSolution_periodic]

end Test2

end Papers.arxiv_2601_19877
