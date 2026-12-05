module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Krantz, Pritpal Matharu, and
Anna-Karin Tornberg, "Tolerance-driven close evaluation of the Stokes double layer potential on
axisymmetric surfaces", arXiv:2609.11778 (v1), https://arxiv.org/abs/2609.11778v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Axisymmetric Surface Parametrization, Tangents, Normals, and Frame Rotations

Differential-geometric foundations in `EuclideanSpace ℝ (Fin 3)` for smooth axisymmetric particle
surfaces, reduced cylindrical target coordinates, azimuthal frame rotations $B_\alpha$, and
parametric squared-distance and stresslet numerator factors in Krantz, Matharu, and Tornberg
(`arXiv:2609.11778v1`, Sections 2.2 and 3.2–3.4), proved under standard Lean axioms.

## Main declarations

* `radialProfile`, `axialProfile`, `axisymmetricParam`, `axisymmetricSurfaceSet`,
  `axisymmetricSolidSet`, `isCompact_axisymmetricSurfaceSet`, `isCompact_axisymmetricSolidSet`:
  axisymmetric surface and solid parametrizations and compactness.
* `axisymmetricDerivTheta`, `axisymmetricDerivPhi`, `axisymmetricNormalVec`,
  `axisymmetricJacobian`, `axisymmetricUnitNormal`: surface tangents, cross-product normal,
  $\varphi$-independent area element $\mathcal{J}$, and outward unit normal $\widehat{n}$.
* `cylRadius`, `cylAxial`, `atan2Real`, `targetAzimuth`, `azimuthRot`: reduced cylindrical target
  coordinates $(\rho, \zeta)$, real two-argument arctangent, and $\mathrm{O}(3)$ azimuthal
  frame rotation $B_\alpha$ with surface/normal equivariance.
* `surfaceSqDist`, `stressletSmoothFactor`: parametric squared-distance function
  $R_{\boldsymbol{\gamma}}^2(\vartheta, \varphi, \boldsymbol{x})$ and smooth stresslet
  factor $f_{ij}(\vartheta, \varphi, \boldsymbol{x})$.

## Source correspondence

* `\label{ss:axisymmetric_discretization}`,
  `\label{ss:tabulation}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open InnerProductSpace Set
open scoped Matrix

namespace Papers.arxiv_2609_11778

/-! ### Private Euclidean 3-vector calculus helpers -/

private lemma vec3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma real_inner_vec3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_vec3 (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]


private lemma continuousOn_vec3 {X : Type*} [TopologicalSpace X] {s : Set X}
    {f₀ f₁ f₂ : X → ℝ} (h₀ : ContinuousOn f₀ s) (h₁ : ContinuousOn f₁ s)
    (h₂ : ContinuousOn f₂ s) :
    ContinuousOn (fun x ↦ (!₂[f₀ x, f₁ x, f₂ x] : EuclideanSpace ℝ (Fin 3))) s := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ ?_)
  fin_cases i <;> assumption

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {f₀' f₁' f₂' x : ℝ}
    (h₀ : HasDerivAt f₀ f₀' x) (h₁ : HasDerivAt f₁ f₁' x) (h₂ : HasDerivAt f₂ f₂' x) :
    HasDerivAt (fun t ↦ (!₂[f₀ t, f₁ t, f₂ t] : EuclideanSpace ℝ (Fin 3))) !₂[f₀', f₁', f₂'] x := by
  have hpi : HasDerivAt (fun t : ℝ ↦ ![f₀ t, f₁ t, f₂ t]) ![f₀', f₁', f₂'] x := by
    rw [hasDerivAt_pi]; intro i; fin_cases i <;> assumption
  exact (PiLp.hasFDerivAt_toLp (p := 2) (𝕜 := ℝ) (E := fun _ : Fin 3 ↦ ℝ)
    ![f₀ x, f₁ x, f₂ x]).comp_hasDerivAt x hpi

/-! ### Section 1: Axisymmetric Surface and Solid Parametrizations -/

/-- Radial profile $\tilde{a}(\vartheta) = a(\vartheta) \sin\vartheta$. -/
def radialProfile (a : ℝ → ℝ) (ϑ : ℝ) : ℝ := a ϑ * Real.sin ϑ

theorem radialProfile_def (a : ℝ → ℝ) : radialProfile a = fun ϑ ↦ a ϑ * Real.sin ϑ := rfl
@[simp, grind =] theorem radialProfile_apply (a : ℝ → ℝ) (ϑ : ℝ) :
    radialProfile a ϑ = a ϑ * Real.sin ϑ := rfl

/-- The radial profile vanishes at $\vartheta = 0$. -/
theorem radialProfile_zero (a : ℝ → ℝ) : radialProfile a 0 = 0 := by simp

/-- The radial profile vanishes at $\vartheta = \pi$. -/
theorem radialProfile_pi (a : ℝ → ℝ) : radialProfile a Real.pi = 0 := by simp

/-- Axial profile $\tilde{c}(\vartheta) = c(\vartheta) \cos\vartheta$. -/
def axialProfile (c : ℝ → ℝ) (ϑ : ℝ) : ℝ := c ϑ * Real.cos ϑ

theorem axialProfile_def (c : ℝ → ℝ) : axialProfile c = fun ϑ ↦ c ϑ * Real.cos ϑ := rfl
@[simp, grind =] theorem axialProfile_apply (c : ℝ → ℝ) (ϑ : ℝ) :
    axialProfile c ϑ = c ϑ * Real.cos ϑ := rfl

/-- At $\vartheta = 0$, the axial profile equals $c(0)$. -/
theorem axialProfile_zero (c : ℝ → ℝ) : axialProfile c 0 = c 0 := by simp

/-- At $\vartheta = \pi$, the axial profile equals $-c(\pi)$. -/
theorem axialProfile_pi (c : ℝ → ℝ) : axialProfile c Real.pi = -c Real.pi := by simp

/-- Axisymmetric surface parametrization $\boldsymbol{\gamma}(\vartheta, \varphi) =
(a(\vartheta)\sin\vartheta\cos\varphi,\, a(\vartheta)\sin\vartheta\sin\varphi,\,
c(\vartheta)\cos\vartheta)$. -/
def axisymmetricParam (a c : ℝ → ℝ) (ϑ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a ϑ * Real.sin ϑ * Real.cos φ, a ϑ * Real.sin ϑ * Real.sin φ, c ϑ * Real.cos ϑ]

theorem axisymmetricParam_def (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricParam a c ϑ φ =
      !₂[a ϑ * Real.sin ϑ * Real.cos φ, a ϑ * Real.sin ϑ * Real.sin φ, c ϑ * Real.cos ϑ] := rfl
@[simp, grind =] theorem axisymmetricParam_apply_zero (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricParam a c ϑ φ 0 = a ϑ * Real.sin ϑ * Real.cos φ := rfl
@[simp, grind =] theorem axisymmetricParam_apply_one (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricParam a c ϑ φ 1 = a ϑ * Real.sin ϑ * Real.sin φ := rfl
@[simp, grind =] theorem axisymmetricParam_apply_two (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricParam a c ϑ φ 2 = c ϑ * Real.cos ϑ := rfl

/-- Representation of `axisymmetricParam` in terms of `radialProfile` and `axialProfile`. -/
theorem axisymmetricParam_eq_profiles (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricParam a c ϑ φ =
      !₂[radialProfile a ϑ * Real.cos φ, radialProfile a ϑ * Real.sin φ, axialProfile c ϑ] := rfl

/-- Azimuthal $2\pi$-periodicity of `axisymmetricParam`. -/
theorem axisymmetricParam_periodic (a c : ℝ → ℝ) (ϑ : ℝ) :
    Function.Periodic (axisymmetricParam a c ϑ) (2 * Real.pi) := fun φ ↦ by
  refine vec3_ext ?_ ?_ rfl <;> dsimp [axisymmetricParam] <;>
    simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

@[simp, grind =] theorem axisymmetricParam_add_two_pi (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricParam a c ϑ (φ + 2 * Real.pi) = axisymmetricParam a c ϑ φ :=
  axisymmetricParam_periodic a c ϑ φ
@[simp, grind =] theorem axisymmetricParam_sub_two_pi (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricParam a c ϑ (φ - 2 * Real.pi) = axisymmetricParam a c ϑ φ :=
  (axisymmetricParam_periodic a c ϑ).sub_eq φ

/-- Squared norm $\|\boldsymbol{\gamma}(\vartheta, \varphi)\|^2 =
\tilde{a}(\vartheta)^2 + \tilde{c}(\vartheta)^2$, independent of $\varphi$. -/
theorem norm_axisymmetricParam_sq (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    ‖axisymmetricParam a c ϑ φ‖ ^ 2 = radialProfile a ϑ ^ 2 + axialProfile c ϑ ^ 2 := by
  rw [norm_sq_vec3, axisymmetricParam_apply_zero, axisymmetricParam_apply_one,
    axisymmetricParam_apply_two, radialProfile_apply, axialProfile_apply]
  linear_combination (a ϑ * Real.sin ϑ) ^ 2 * Real.cos_sq_add_sin_sq φ

/-- Axisymmetric surface $\Gamma = \{\boldsymbol{\gamma}(\vartheta, \varphi) :
\vartheta \in [0, \pi],\, \varphi \in [0, 2\pi)\}$. -/
def axisymmetricSurfaceSet (a c : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ ϑ ∈ Icc 0 Real.pi, ∃ φ ∈ Ico 0 (2 * Real.pi), axisymmetricParam a c ϑ φ = x}

theorem axisymmetricSurfaceSet_def (a c : ℝ → ℝ) :
    axisymmetricSurfaceSet a c =
      {x | ∃ ϑ ∈ Icc 0 Real.pi, ∃ φ ∈ Ico 0 (2 * Real.pi), axisymmetricParam a c ϑ φ = x} := rfl
@[simp, grind =] theorem mem_axisymmetricSurfaceSet_iff
    {a c : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ axisymmetricSurfaceSet a c ↔
      ∃ ϑ ∈ Icc 0 Real.pi, ∃ φ ∈ Ico 0 (2 * Real.pi), axisymmetricParam a c ϑ φ = x := Iff.rfl

private lemma exists_mem_Ico_two_pi (φ : ℝ) :
    ∃ φ' ∈ Ico 0 (2 * Real.pi), ∃ k : ℤ, φ' = φ - k * (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine ⟨φ - ⌊φ / (2 * Real.pi)⌋ * (2 * Real.pi), ⟨?_, ?_⟩, ⌊φ / (2 * Real.pi)⌋, rfl⟩
  · linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (φ / (2 * Real.pi)))]
  · linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (φ / (2 * Real.pi)))]

/-- Equivalence of `axisymmetricSurfaceSet` membership with unconstrained $\varphi \in
\mathbb{R}$. -/
theorem mem_axisymmetricSurfaceSet_iff_exists_real {a c : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ axisymmetricSurfaceSet a c ↔
      ∃ ϑ ∈ Icc 0 Real.pi, ∃ φ : ℝ, axisymmetricParam a c ϑ φ = x := by
  refine ⟨fun ⟨ϑ, hϑ, φ, _, hx⟩ ↦ ⟨ϑ, hϑ, φ, hx⟩, fun ⟨ϑ, hϑ, φ, hx⟩ ↦ ?_⟩
  rcases exists_mem_Ico_two_pi φ with ⟨φ', hφ', k, rfl⟩
  refine ⟨ϑ, hϑ, φ - k * (2 * Real.pi), hφ', ?_⟩
  rw [← hx]; simpa [zsmul_eq_mul] using (axisymmetricParam_periodic a c ϑ).sub_zsmul_eq k

/-- Equivalence of `axisymmetricSurfaceSet` membership with $\varphi \in [0, 2\pi]$. -/
theorem mem_axisymmetricSurfaceSet_iff_Icc {a c : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ axisymmetricSurfaceSet a c ↔
      ∃ ϑ ∈ Icc 0 Real.pi, ∃ φ ∈ Icc 0 (2 * Real.pi), axisymmetricParam a c ϑ φ = x :=
  ⟨fun ⟨ϑ, hϑ, φ, hφ, hx⟩ ↦ ⟨ϑ, hϑ, φ, Ico_subset_Icc_self hφ, hx⟩,
    fun ⟨ϑ, hϑ, φ, _, hx⟩ ↦ mem_axisymmetricSurfaceSet_iff_exists_real.mpr ⟨ϑ, hϑ, φ, hx⟩⟩

/-- Closed solid particle region swept radially from the symmetry axis to `axisymmetricSurfaceSet`
by $s \in [0, 1]$, $\vartheta \in [0, \pi]$, and $\varphi \in [0, 2\pi]$. -/
def axisymmetricSolidSet (a c : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ s ∈ Icc (0 : ℝ) 1, ∃ ϑ ∈ Icc 0 Real.pi, ∃ φ ∈ Icc 0 (2 * Real.pi),
    !₂[s * radialProfile a ϑ * Real.cos φ, s * radialProfile a ϑ * Real.sin φ,
      axialProfile c ϑ] = x}

theorem axisymmetricSolidSet_def (a c : ℝ → ℝ) :
    axisymmetricSolidSet a c =
      {x | ∃ s ∈ Icc (0 : ℝ) 1, ∃ ϑ ∈ Icc 0 Real.pi, ∃ φ ∈ Icc 0 (2 * Real.pi),
        !₂[s * radialProfile a ϑ * Real.cos φ, s * radialProfile a ϑ * Real.sin φ,
          axialProfile c ϑ] = x} := rfl
@[simp, grind =] theorem mem_axisymmetricSolidSet_iff
    {a c : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ axisymmetricSolidSet a c ↔
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ ϑ ∈ Icc 0 Real.pi, ∃ φ ∈ Icc 0 (2 * Real.pi),
        !₂[s * radialProfile a ϑ * Real.cos φ, s * radialProfile a ϑ * Real.sin φ,
          axialProfile c ϑ] = x := Iff.rfl

/-- Equivalence of `axisymmetricSolidSet` membership with unconstrained $\varphi \in \mathbb{R}$. -/
theorem mem_axisymmetricSolidSet_iff_exists_real {a c : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ axisymmetricSolidSet a c ↔
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ ϑ ∈ Icc 0 Real.pi, ∃ φ : ℝ,
        !₂[s * radialProfile a ϑ * Real.cos φ, s * radialProfile a ϑ * Real.sin φ,
          axialProfile c ϑ] = x := by
  constructor
  · rintro ⟨s, hs, ϑ, hϑ, φ, _, rfl⟩; exact ⟨s, hs, ϑ, hϑ, φ, rfl⟩
  · rintro ⟨s, hs, ϑ, hϑ, φ, rfl⟩
    rcases exists_mem_Ico_two_pi φ with ⟨φ', hφ', k, rfl⟩
    have hper : Function.Periodic
        (fun p : ℝ ↦ (!₂[s * radialProfile a ϑ * Real.cos p,
          s * radialProfile a ϑ * Real.sin p, axialProfile c ϑ] : EuclideanSpace ℝ (Fin 3)))
        (2 * Real.pi) := fun p ↦ by
      refine vec3_ext ?_ ?_ rfl <;> dsimp <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
    refine ⟨s, hs, ϑ, hϑ, φ - k * (2 * Real.pi), Ico_subset_Icc_self hφ', ?_⟩
    simpa only [zsmul_eq_mul] using hper.sub_zsmul_eq (x := φ) k

/-- The axisymmetric surface is contained in the axisymmetric solid region ($s = 1$). -/
theorem axisymmetricSurfaceSet_subset_axisymmetricSolidSet (a c : ℝ → ℝ) :
    axisymmetricSurfaceSet a c ⊆ axisymmetricSolidSet a c := fun _ ⟨ϑ, hϑ, φ, hφ, hx⟩ ↦
  ⟨1, ⟨zero_le_one, le_rfl⟩, ϑ, hϑ, φ, Ico_subset_Icc_self hφ,
    by rw [← hx, axisymmetricParam_eq_profiles]; simp⟩

private def solidMap (a c : ℝ → ℝ) (s ϑ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[s * radialProfile a ϑ * Real.cos φ, s * radialProfile a ϑ * Real.sin φ, axialProfile c ϑ]

private abbrev cubeSet : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi))

private lemma continuousOn_solidMap {a c : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 Real.pi)) (hc : ContinuousOn c (Icc 0 Real.pi)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ solidMap a c p.1 p.2.1 p.2.2) cubeSet := by
  have hθ := continuousOn_fst.comp (s := cubeSet) continuousOn_snd (mapsTo_univ _ _)
  have hφ := continuousOn_snd.comp (s := cubeSet) continuousOn_snd (mapsTo_univ _ _)
  have hra := (ha.comp hθ fun _ hp ↦ hp.2.1).mul
    (Real.continuous_sin.continuousOn.comp hθ (mapsTo_univ _ _))
  have hax := (hc.comp hθ fun _ hp ↦ hp.2.1).mul
    (Real.continuous_cos.continuousOn.comp hθ (mapsTo_univ _ _))
  exact continuousOn_vec3
    ((continuousOn_fst.mul hra).mul (Real.continuous_cos.continuousOn.comp hφ (mapsTo_univ _ _)))
    ((continuousOn_fst.mul hra).mul (Real.continuous_sin.continuousOn.comp hφ (mapsTo_univ _ _)))
    hax

/-- Compactness of `axisymmetricSurfaceSet a c` when $a$ and $c$ are continuous on $[0, \pi]$. -/
theorem isCompact_axisymmetricSurfaceSet {a c : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 Real.pi)) (hc : ContinuousOn c (Icc 0 Real.pi)) :
    IsCompact (axisymmetricSurfaceSet a c) := by
  let K : Set (ℝ × ℝ) := Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)
  have heq : axisymmetricSurfaceSet a c = (fun p : ℝ × ℝ ↦ solidMap a c 1 p.1 p.2) '' K := by
    ext x; rw [mem_axisymmetricSurfaceSet_iff_Icc]
    have h1 : ∀ ϑ φ, axisymmetricParam a c ϑ φ = solidMap a c 1 ϑ φ := fun ϑ φ ↦ by
      refine vec3_ext ?_ ?_ rfl <;> dsimp [axisymmetricParam, solidMap, radialProfile] <;> ring
    simp_rw [h1]
    exact ⟨fun ⟨ϑ, hϑ, φ, hφ, hx⟩ ↦ ⟨(ϑ, φ), ⟨hϑ, hφ⟩, hx⟩,
      fun ⟨⟨ϑ, φ⟩, ⟨hϑ, hφ⟩, hx⟩ ↦ ⟨ϑ, hϑ, φ, hφ, hx⟩⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    ((continuousOn_solidMap ha hc).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hp ↦ ⟨⟨zero_le_one, le_rfl⟩, hp⟩)

/-- Compactness of `axisymmetricSolidSet a c` when $a$ and $c$ are continuous on $[0, \pi]$. -/
theorem isCompact_axisymmetricSolidSet {a c : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 Real.pi)) (hc : ContinuousOn c (Icc 0 Real.pi)) :
    IsCompact (axisymmetricSolidSet a c) := by
  have heq : axisymmetricSolidSet a c =
      (fun p : ℝ × ℝ × ℝ ↦ solidMap a c p.1 p.2.1 p.2.2) '' cubeSet := by
    ext x; rw [mem_axisymmetricSolidSet_iff]
    exact ⟨fun ⟨s, hs, ϑ, hϑ, φ, hφ, hx⟩ ↦ ⟨(s, ϑ, φ), ⟨hs, hϑ, hφ⟩, hx⟩,
      fun ⟨⟨s, ϑ, φ⟩, ⟨hs, hϑ, hφ⟩, hx⟩ ↦ ⟨s, hs, ϑ, hϑ, φ, hφ, hx⟩⟩
  rw [heq]
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn
    (continuousOn_solidMap ha hc)

/-! ### Section 2: Surface Tangents, Normal Vector, Jacobian, and Outward Unit Normal -/

/-- Derivative of `radialProfile a` at a point where $a$ is differentiable. -/
theorem deriv_radialProfile {a : ℝ → ℝ} {ϑ : ℝ} (ha : DifferentiableAt ℝ a ϑ) :
    deriv (radialProfile a) ϑ = deriv a ϑ * Real.sin ϑ + a ϑ * Real.cos ϑ :=
  HasDerivAt.deriv (ha.hasDerivAt.mul (Real.hasDerivAt_sin ϑ))

/-- Derivative of `axialProfile c` at a point where $c$ is differentiable. -/
theorem deriv_axialProfile {c : ℝ → ℝ} {ϑ : ℝ} (hc : DifferentiableAt ℝ c ϑ) :
    deriv (axialProfile c) ϑ = deriv c ϑ * Real.cos ϑ - c ϑ * Real.sin ϑ := by
  have h : HasDerivAt (axialProfile c) (deriv c ϑ * Real.cos ϑ + c ϑ * -Real.sin ϑ) ϑ :=
    hc.hasDerivAt.mul (Real.hasDerivAt_cos ϑ)
  rw [h.deriv]; ring

/-- Polar tangent vector $\partial_\vartheta \boldsymbol{\gamma}(\vartheta, \varphi) =
(\tilde{a}'(\vartheta)\cos\varphi,\, \tilde{a}'(\vartheta)\sin\varphi,\, \tilde{c}'(\vartheta))$. -/
def axisymmetricDerivTheta (a c : ℝ → ℝ) (ϑ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[deriv (radialProfile a) ϑ * Real.cos φ, deriv (radialProfile a) ϑ * Real.sin φ,
    deriv (axialProfile c) ϑ]

theorem axisymmetricDerivTheta_def (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricDerivTheta a c ϑ φ =
      !₂[deriv (radialProfile a) ϑ * Real.cos φ, deriv (radialProfile a) ϑ * Real.sin φ,
        deriv (axialProfile c) ϑ] := rfl
@[simp, grind =] theorem axisymmetricDerivTheta_apply_zero (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricDerivTheta a c ϑ φ 0 = deriv (radialProfile a) ϑ * Real.cos φ := rfl
@[simp, grind =] theorem axisymmetricDerivTheta_apply_one (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricDerivTheta a c ϑ φ 1 = deriv (radialProfile a) ϑ * Real.sin φ := rfl
@[simp, grind =] theorem axisymmetricDerivTheta_apply_two (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricDerivTheta a c ϑ φ 2 = deriv (axialProfile c) ϑ := rfl

/-- `HasDerivAt` formula for `axisymmetricParam` with respect to $\vartheta$. -/
theorem hasDerivAt_axisymmetricParam_theta {a c : ℝ → ℝ} {ϑ : ℝ}
    (ha : DifferentiableAt ℝ a ϑ) (hc : DifferentiableAt ℝ c ϑ) (φ : ℝ) :
    HasDerivAt (fun t ↦ axisymmetricParam a c t φ) (axisymmetricDerivTheta a c ϑ φ) ϑ :=
  hasDerivAt_vec3 ((ha.mul Real.differentiableAt_sin).hasDerivAt.mul_const (Real.cos φ))
    ((ha.mul Real.differentiableAt_sin).hasDerivAt.mul_const (Real.sin φ))
    (hc.mul Real.differentiableAt_cos).hasDerivAt

/-- Vector derivative $\partial_\vartheta \boldsymbol{\gamma}(\vartheta, \varphi)$ when $a$ and $c$
are differentiable at $\vartheta$. -/
theorem deriv_axisymmetricParam_theta {a c : ℝ → ℝ} {ϑ : ℝ}
    (ha : DifferentiableAt ℝ a ϑ) (hc : DifferentiableAt ℝ c ϑ) (φ : ℝ) :
    deriv (fun t ↦ axisymmetricParam a c t φ) ϑ = axisymmetricDerivTheta a c ϑ φ :=
  (hasDerivAt_axisymmetricParam_theta ha hc φ).deriv

/-- Azimuthal tangent vector $\partial_\varphi \boldsymbol{\gamma}(\vartheta, \varphi) =
(-\tilde{a}(\vartheta)\sin\varphi,\, \tilde{a}(\vartheta)\cos\varphi,\, 0)$. -/
def axisymmetricDerivPhi (a _c : ℝ → ℝ) (ϑ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-radialProfile a ϑ * Real.sin φ, radialProfile a ϑ * Real.cos φ, 0]

theorem axisymmetricDerivPhi_def (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricDerivPhi a c ϑ φ =
      !₂[-radialProfile a ϑ * Real.sin φ, radialProfile a ϑ * Real.cos φ, 0] := rfl
@[simp, grind =] theorem axisymmetricDerivPhi_apply_zero (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricDerivPhi a c ϑ φ 0 = -radialProfile a ϑ * Real.sin φ := rfl
@[simp, grind =] theorem axisymmetricDerivPhi_apply_one (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricDerivPhi a c ϑ φ 1 = radialProfile a ϑ * Real.cos φ := rfl
@[simp, grind =] theorem axisymmetricDerivPhi_apply_two (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricDerivPhi a c ϑ φ 2 = 0 := rfl

/-- Unconditional `HasDerivAt` formula for `axisymmetricParam` with respect to $\varphi$. -/
theorem hasDerivAt_axisymmetricParam_phi (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    HasDerivAt (fun p ↦ axisymmetricParam a c ϑ p) (axisymmetricDerivPhi a c ϑ φ) φ :=
  hasDerivAt_vec3 (by simpa [neg_mul] using (Real.hasDerivAt_cos φ).const_mul (radialProfile a ϑ))
    ((Real.hasDerivAt_sin φ).const_mul (radialProfile a ϑ))
    (hasDerivAt_const φ (axialProfile c ϑ))

/-- Unconditional vector derivative $\partial_\varphi \boldsymbol{\gamma}(\vartheta, \varphi)$. -/
theorem deriv_axisymmetricParam_phi (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    deriv (fun p ↦ axisymmetricParam a c ϑ p) φ = axisymmetricDerivPhi a c ϑ φ :=
  (hasDerivAt_axisymmetricParam_phi a c ϑ φ).deriv

/-- Unnormalized outward surface normal vector
$\partial_\vartheta \boldsymbol{\gamma} \times \partial_\varphi \boldsymbol{\gamma}$. -/
def axisymmetricNormalVec (a c : ℝ → ℝ) (ϑ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-radialProfile a ϑ * deriv (axialProfile c) ϑ * Real.cos φ,
    -radialProfile a ϑ * deriv (axialProfile c) ϑ * Real.sin φ,
    radialProfile a ϑ * deriv (radialProfile a) ϑ]

theorem axisymmetricNormalVec_def (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricNormalVec a c ϑ φ =
      !₂[-radialProfile a ϑ * deriv (axialProfile c) ϑ * Real.cos φ,
        -radialProfile a ϑ * deriv (axialProfile c) ϑ * Real.sin φ,
        radialProfile a ϑ * deriv (radialProfile a) ϑ] := rfl
@[simp, grind =] theorem axisymmetricNormalVec_apply_zero (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricNormalVec a c ϑ φ 0 =
      -radialProfile a ϑ * deriv (axialProfile c) ϑ * Real.cos φ := rfl
@[simp, grind =] theorem axisymmetricNormalVec_apply_one (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricNormalVec a c ϑ φ 1 =
      -radialProfile a ϑ * deriv (axialProfile c) ϑ * Real.sin φ := rfl
@[simp, grind =] theorem axisymmetricNormalVec_apply_two (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricNormalVec a c ϑ φ 2 = radialProfile a ϑ * deriv (radialProfile a) ϑ := rfl

/-- `axisymmetricNormalVec` equals the 3D cross product of `axisymmetricDerivTheta` and
`axisymmetricDerivPhi`. -/
theorem axisymmetricNormalVec_eq_crossProduct (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricNormalVec a c ϑ φ =
      WithLp.toLp 2 (WithLp.ofLp (axisymmetricDerivTheta a c ϑ φ) ⨯₃
        WithLp.ofLp (axisymmetricDerivPhi a c ϑ φ)) := by
  refine vec3_ext ?_ ?_ ?_
  · dsimp [cross_apply, axisymmetricNormalVec, axisymmetricDerivTheta, axisymmetricDerivPhi]; ring
  · dsimp [cross_apply, axisymmetricNormalVec, axisymmetricDerivTheta, axisymmetricDerivPhi]; ring
  · dsimp [cross_apply, axisymmetricNormalVec, axisymmetricDerivTheta, axisymmetricDerivPhi,
      radialProfile]
    linear_combination -a ϑ * Real.sin ϑ * deriv (radialProfile a) ϑ * Real.cos_sq_add_sin_sq φ

/-- `axisymmetricNormalVec` is orthogonal to `axisymmetricDerivTheta`. -/
@[simp, grind =] theorem inner_axisymmetricDerivTheta_axisymmetricNormalVec
    (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    ⟪axisymmetricDerivTheta a c ϑ φ, axisymmetricNormalVec a c ϑ φ⟫_ℝ = 0 := by
  rw [real_inner_vec3, axisymmetricDerivTheta_apply_zero, axisymmetricDerivTheta_apply_one,
    axisymmetricDerivTheta_apply_two, axisymmetricNormalVec_apply_zero,
    axisymmetricNormalVec_apply_one, axisymmetricNormalVec_apply_two]
  linear_combination
    -radialProfile a ϑ * deriv (radialProfile a) ϑ * deriv (axialProfile c) ϑ *
      Real.cos_sq_add_sin_sq φ

/-- `axisymmetricNormalVec` is orthogonal to `axisymmetricDerivPhi`. -/
@[simp, grind =] theorem inner_axisymmetricDerivPhi_axisymmetricNormalVec
    (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    ⟪axisymmetricDerivPhi a c ϑ φ, axisymmetricNormalVec a c ϑ φ⟫_ℝ = 0 := by
  rw [real_inner_vec3, axisymmetricDerivPhi_apply_zero, axisymmetricDerivPhi_apply_one,
    axisymmetricDerivPhi_apply_two, axisymmetricNormalVec_apply_zero,
    axisymmetricNormalVec_apply_one, axisymmetricNormalVec_apply_two]; ring

/-- Surface area element (Jacobian) $\mathcal{J}(\vartheta, \varphi) =
\|\partial_\vartheta \boldsymbol{\gamma} \times \partial_\varphi \boldsymbol{\gamma}\|$. -/
def axisymmetricJacobian (a c : ℝ → ℝ) (ϑ φ : ℝ) : ℝ := ‖axisymmetricNormalVec a c ϑ φ‖

theorem axisymmetricJacobian_def (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricJacobian a c ϑ φ = ‖axisymmetricNormalVec a c ϑ φ‖ := rfl
@[simp, grind =] theorem axisymmetricJacobian_apply (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricJacobian a c ϑ φ = ‖axisymmetricNormalVec a c ϑ φ‖ := rfl

/-- Explicit $\varphi$-independent formula for the surface Jacobian:
$\mathcal{J}(\vartheta, \varphi) = |\tilde{a}(\vartheta)| \sqrt{\tilde{a}'(\vartheta)^2 +
\tilde{c}'(\vartheta)^2}$. -/
theorem axisymmetricJacobian_eq (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricJacobian a c ϑ φ =
      |radialProfile a ϑ| *
        Real.sqrt (deriv (radialProfile a) ϑ ^ 2 + deriv (axialProfile c) ϑ ^ 2) := by
  have hsq : ‖axisymmetricNormalVec a c ϑ φ‖ ^ 2 =
      radialProfile a ϑ ^ 2 * (deriv (radialProfile a) ϑ ^ 2 + deriv (axialProfile c) ϑ ^ 2) := by
    rw [norm_sq_vec3, axisymmetricNormalVec_apply_zero, axisymmetricNormalVec_apply_one,
      axisymmetricNormalVec_apply_two]
    linear_combination radialProfile a ϑ ^ 2 * deriv (axialProfile c) ϑ ^ 2 *
      Real.cos_sq_add_sin_sq φ
  rw [axisymmetricJacobian_def, ← Real.sqrt_sq (norm_nonneg _), hsq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Azimuthal $\varphi$-independence of `axisymmetricJacobian`. -/
theorem axisymmetricJacobian_indep_phi (a c : ℝ → ℝ) (ϑ φ₁ φ₂ : ℝ) :
    axisymmetricJacobian a c ϑ φ₁ = axisymmetricJacobian a c ϑ φ₂ := by
  rw [axisymmetricJacobian_eq, axisymmetricJacobian_eq]

/-- Nonnegative radial-scale Jacobian formula on $[0, \pi]$ when $a(\vartheta) \ge 0$. -/
theorem axisymmetricJacobian_eq_of_nonneg {a : ℝ → ℝ} (c : ℝ → ℝ) {ϑ : ℝ}
    (ha : 0 ≤ a ϑ) (hϑ : ϑ ∈ Icc 0 Real.pi) (φ : ℝ) :
    axisymmetricJacobian a c ϑ φ =
      a ϑ * Real.sin ϑ *
        Real.sqrt (deriv (radialProfile a) ϑ ^ 2 + deriv (axialProfile c) ϑ ^ 2) := by
  rw [axisymmetricJacobian_eq, radialProfile_apply,
    abs_of_nonneg (mul_nonneg ha (Real.sin_nonneg_of_mem_Icc hϑ))]

/-- Strict positivity of `axisymmetricJacobian` on $(0, \pi)$ when $a(\vartheta) > 0$ and
$\tilde{a}'(\vartheta)^2 + \tilde{c}'(\vartheta)^2 \ne 0$. -/
theorem axisymmetricJacobian_pos {a c : ℝ → ℝ} {ϑ : ℝ} (hϑ : ϑ ∈ Ioo 0 Real.pi)
    (ha : 0 < a ϑ) (hreg : deriv (radialProfile a) ϑ ^ 2 + deriv (axialProfile c) ϑ ^ 2 ≠ 0)
    (φ : ℝ) : 0 < axisymmetricJacobian a c ϑ φ := by
  rw [axisymmetricJacobian_eq]
  exact mul_pos (abs_pos.mpr (mul_pos ha (Real.sin_pos_of_pos_of_lt_pi hϑ.1 hϑ.2)).ne')
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hreg.symm))

/-- Outward unit normal vector $\widehat{\boldsymbol{n}}(\vartheta, \varphi) =
\mathcal{J}(\vartheta, \varphi)^{-1} (\partial_\vartheta \boldsymbol{\gamma} \times
\partial_\varphi \boldsymbol{\gamma})$. -/
def axisymmetricUnitNormal (a c : ℝ → ℝ) (ϑ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (axisymmetricJacobian a c ϑ φ)⁻¹ • axisymmetricNormalVec a c ϑ φ

theorem axisymmetricUnitNormal_def (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricUnitNormal a c ϑ φ =
      (axisymmetricJacobian a c ϑ φ)⁻¹ • axisymmetricNormalVec a c ϑ φ := rfl
@[simp, grind =] theorem axisymmetricUnitNormal_apply_zero (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricUnitNormal a c ϑ φ 0 =
      (axisymmetricJacobian a c ϑ φ)⁻¹ * axisymmetricNormalVec a c ϑ φ 0 := rfl
@[simp, grind =] theorem axisymmetricUnitNormal_apply_one (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricUnitNormal a c ϑ φ 1 =
      (axisymmetricJacobian a c ϑ φ)⁻¹ * axisymmetricNormalVec a c ϑ φ 1 := rfl
@[simp, grind =] theorem axisymmetricUnitNormal_apply_two (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricUnitNormal a c ϑ φ 2 =
      (axisymmetricJacobian a c ϑ φ)⁻¹ * axisymmetricNormalVec a c ϑ φ 2 := rfl

/-- On $(0, \pi)$, `axisymmetricUnitNormal` has unit norm whenever $a(\vartheta) > 0$ and
$\tilde{a}'(\vartheta)^2 + \tilde{c}'(\vartheta)^2 \ne 0$. -/
theorem norm_axisymmetricUnitNormal {a c : ℝ → ℝ} {ϑ : ℝ} (hϑ : ϑ ∈ Ioo 0 Real.pi)
    (ha : 0 < a ϑ) (hreg : deriv (radialProfile a) ϑ ^ 2 + deriv (axialProfile c) ϑ ^ 2 ≠ 0)
    (φ : ℝ) : ‖axisymmetricUnitNormal a c ϑ φ‖ = 1 := by
  have hJ : 0 < axisymmetricJacobian a c ϑ φ := axisymmetricJacobian_pos hϑ ha hreg φ
  rw [axisymmetricUnitNormal_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hJ,
    ← axisymmetricJacobian_def, inv_mul_cancel₀ hJ.ne']

/-- Unconditional rescaling identity $\mathcal{J}(\vartheta, \varphi)
\widehat{\boldsymbol{n}}(\vartheta, \varphi) = \partial_\vartheta \boldsymbol{\gamma} \times
\partial_\varphi \boldsymbol{\gamma}$. -/
@[grind =] theorem axisymmetricJacobian_smul_axisymmetricUnitNormal
    (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    axisymmetricJacobian a c ϑ φ • axisymmetricUnitNormal a c ϑ φ =
      axisymmetricNormalVec a c ϑ φ := by
  rw [axisymmetricUnitNormal_def, smul_smul]
  by_cases hv : axisymmetricNormalVec a c ϑ φ = 0
  · simp [hv]
  · rw [mul_inv_cancel₀ (by rw [axisymmetricJacobian_def]; exact norm_ne_zero_iff.mpr hv), one_smul]

/-! ### Section 3: Reduced Cylindrical Target Coordinates and Azimuthal Frame Rotation $B_\alpha$ -/

/-- Cylindrical radial coordinate $\rho(x) = \sqrt{x_0^2 + x_1^2}$ of $x \in \mathbb{R}^3$. -/
def cylRadius (x : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

theorem cylRadius_def (x : EuclideanSpace ℝ (Fin 3)) :
    cylRadius x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := rfl
@[simp, grind =] theorem cylRadius_zero : cylRadius 0 = 0 := by simp [cylRadius_def]
theorem cylRadius_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ cylRadius x := Real.sqrt_nonneg _
theorem cylRadius_sq (x : EuclideanSpace ℝ (Fin 3)) : cylRadius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem cylRadius_eq_zero_iff {x : EuclideanSpace ℝ (Fin 3)} :
    cylRadius x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
  rw [cylRadius_def, Real.sqrt_eq_zero (by positivity)]
  exact ⟨fun h ↦ ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)],
    by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩, fun ⟨h0, h1⟩ ↦ by simp [h0, h1]⟩

/-- Cylindrical axial coordinate $\zeta(x) = x_2$ of $x \in \mathbb{R}^3$. -/
def cylAxial (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 2

theorem cylAxial_def (x : EuclideanSpace ℝ (Fin 3)) : cylAxial x = x 2 := rfl
@[simp, grind =] theorem cylAxial_apply (x : EuclideanSpace ℝ (Fin 3)) : cylAxial x = x 2 := rfl

/-- Real two-argument arctangent $\mathrm{atan2}(y, x) = \arg(x + i y) \in (-\pi, \pi]$. -/
def atan2Real (y x : ℝ) : ℝ := Complex.arg ⟨x, y⟩

theorem atan2Real_def (y x : ℝ) : atan2Real y x = Complex.arg ⟨x, y⟩ := rfl
@[simp, grind =] theorem atan2Real_zero_zero : atan2Real 0 0 = 0 := Complex.arg_zero

/-- `atan2Real y x` takes values in $(-\pi, \pi]$. -/
theorem atan2Real_mem_Ioc (y x : ℝ) : atan2Real y x ∈ Ioc (-Real.pi) Real.pi :=
  Complex.arg_mem_Ioc ⟨x, y⟩

/-- Target azimuth $\alpha(x)$ of $x \in \mathbb{R}^3$, equal to $0$ on the symmetry axis
($\rho(x) = 0$) and $\mathrm{atan2}(x_1, x_0)$ off the symmetry axis. -/
def targetAzimuth (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if cylRadius x = 0 then 0 else atan2Real (x 1) (x 0)

theorem targetAzimuth_def (x : EuclideanSpace ℝ (Fin 3)) :
    targetAzimuth x = if cylRadius x = 0 then 0 else atan2Real (x 1) (x 0) := rfl

/-- `targetAzimuth x` agrees unconditionally with `atan2Real (x 1) (x 0)`. -/
theorem targetAzimuth_eq_atan2Real (x : EuclideanSpace ℝ (Fin 3)) :
    targetAzimuth x = atan2Real (x 1) (x 0) := by
  rw [targetAzimuth_def]; split_ifs with h
  · rcases cylRadius_eq_zero_iff.mp h with ⟨h0, h1⟩; simp [h0, h1]
  · rfl

private lemma norm_planar_complex (x : EuclideanSpace ℝ (Fin 3)) :
    ‖(⟨x 0, x 1⟩ : ℂ)‖ = cylRadius x := by
  rw [Complex.norm_def, Complex.normSq_mk, cylRadius_def]; congr 1; ring

/-- Unconditional cylindrical cosine recovery $\rho(x) \cos(\alpha(x)) = x_0$. -/
@[simp, grind =] theorem cylRadius_mul_cos_targetAzimuth (x : EuclideanSpace ℝ (Fin 3)) :
    cylRadius x * Real.cos (targetAzimuth x) = x 0 := by
  rw [targetAzimuth_eq_atan2Real, atan2Real_def, ← norm_planar_complex]
  exact Complex.norm_mul_cos_arg ⟨x 0, x 1⟩

/-- Unconditional cylindrical sine recovery $\rho(x) \sin(\alpha(x)) = x_1$. -/
@[simp, grind =] theorem cylRadius_mul_sin_targetAzimuth (x : EuclideanSpace ℝ (Fin 3)) :
    cylRadius x * Real.sin (targetAzimuth x) = x 1 := by
  rw [targetAzimuth_eq_atan2Real, atan2Real_def, ← norm_planar_complex]
  exact Complex.norm_mul_sin_arg ⟨x 0, x 1⟩

/-- Azimuthal frame rotation $B_\alpha : \mathbb{R}^3 \simeq_{\ell_2} \mathbb{R}^3$ rotating by
$-\alpha$ about the third coordinate axis. -/
def azimuthRot (α : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := !₂[x 0 * Real.cos α + x 1 * Real.sin α, -x 0 * Real.sin α + x 1 * Real.cos α, x 2]
  map_add' x y := by refine vec3_ext ?_ ?_ rfl <;> simp <;> ring
  map_smul' r x := by refine vec3_ext ?_ ?_ rfl <;> simp <;> ring
  invFun x := !₂[x 0 * Real.cos α - x 1 * Real.sin α, x 0 * Real.sin α + x 1 * Real.cos α, x 2]
  left_inv x := by
    refine vec3_ext ?_ ?_ rfl
    · dsimp; linear_combination x 0 * Real.cos_sq_add_sin_sq α
    · dsimp; linear_combination x 1 * Real.cos_sq_add_sin_sq α
  right_inv x := by
    refine vec3_ext ?_ ?_ rfl
    · dsimp; linear_combination x 0 * Real.cos_sq_add_sin_sq α
    · dsimp; linear_combination x 1 * Real.cos_sq_add_sin_sq α
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vec3, norm_sq_vec3]
    dsimp; linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq α

theorem azimuthRot_def (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    azimuthRot α x =
      !₂[x 0 * Real.cos α + x 1 * Real.sin α, -x 0 * Real.sin α + x 1 * Real.cos α, x 2] := rfl
@[simp, grind =] theorem azimuthRot_apply_zero (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    azimuthRot α x 0 = x 0 * Real.cos α + x 1 * Real.sin α := rfl
@[simp, grind =] theorem azimuthRot_apply_one (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    azimuthRot α x 1 = -x 0 * Real.sin α + x 1 * Real.cos α := rfl
@[simp, grind =] theorem azimuthRot_apply_two (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    azimuthRot α x 2 = x 2 := rfl

/-- Rotating any target $x \in \mathbb{R}^3$ by `targetAzimuth x` places it at
$(\rho(x), 0, \zeta(x))$. -/
@[simp, grind =] theorem azimuthRot_targetAzimuth (x : EuclideanSpace ℝ (Fin 3)) :
    azimuthRot (targetAzimuth x) x = !₂[cylRadius x, 0, cylAxial x] := by
  have hx0 := cylRadius_mul_cos_targetAzimuth x
  have hx1 := cylRadius_mul_sin_targetAzimuth x
  refine vec3_ext ?_ ?_ rfl
  · rw [azimuthRot_apply_zero, ← hx0, ← hx1]
    dsimp; linear_combination cylRadius x * Real.cos_sq_add_sin_sq (targetAzimuth x)
  · rw [azimuthRot_apply_one, ← hx0, ← hx1]; dsimp; ring

/-- `azimuthRot 0` is the identity linear isometry equivalence. -/
@[simp, grind =] theorem azimuthRot_zero :
    azimuthRot 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext x i; fin_cases i <;> simp

/-- Group law $B_{\alpha + \beta} = B_\alpha \circ B_\beta$. -/
theorem azimuthRot_add (α β : ℝ) :
    azimuthRot (α + β) = (azimuthRot β).trans (azimuthRot α) := by
  ext x : 1; refine vec3_ext ?_ ?_ rfl
  · rw [azimuthRot_apply_zero, LinearIsometryEquiv.trans_apply, azimuthRot_apply_zero,
      azimuthRot_apply_zero, azimuthRot_apply_one, Real.cos_add, Real.sin_add]; ring
  · rw [azimuthRot_apply_one, LinearIsometryEquiv.trans_apply, azimuthRot_apply_one,
      azimuthRot_apply_zero, azimuthRot_apply_one, Real.cos_add, Real.sin_add]; ring

/-- Inverse law $B_\alpha^{-1} = B_{-\alpha}$. -/
@[simp, grind =] theorem azimuthRot_symm (α : ℝ) : (azimuthRot α).symm = azimuthRot (-α) := by
  ext x : 1; refine vec3_ext ?_ ?_ rfl
  · change x 0 * Real.cos α - x 1 * Real.sin α = _
    rw [azimuthRot_apply_zero, Real.cos_neg, Real.sin_neg]; ring
  · change x 0 * Real.sin α + x 1 * Real.cos α = _
    rw [azimuthRot_apply_one, Real.cos_neg, Real.sin_neg]; ring

/-- `azimuthRot` preserves the cylindrical radius $\rho$. -/
@[simp, grind =] theorem cylRadius_azimuthRot (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    cylRadius (azimuthRot α x) = cylRadius x := by
  rw [cylRadius_def, cylRadius_def, azimuthRot_apply_zero, azimuthRot_apply_one]; congr 1
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq α

/-- Azimuthal equivariance $B_\alpha \boldsymbol{\gamma}(\vartheta, \varphi) =
\boldsymbol{\gamma}(\vartheta, \varphi - \alpha)$. -/
@[simp, grind =] theorem azimuthRot_axisymmetricParam (α : ℝ) (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    azimuthRot α (axisymmetricParam a c ϑ φ) = axisymmetricParam a c ϑ (φ - α) := by
  refine vec3_ext ?_ ?_ rfl
  · rw [azimuthRot_apply_zero, axisymmetricParam_apply_zero, axisymmetricParam_apply_one,
      axisymmetricParam_apply_zero, Real.cos_sub]; ring
  · rw [azimuthRot_apply_one, axisymmetricParam_apply_zero, axisymmetricParam_apply_one,
      axisymmetricParam_apply_one, Real.sin_sub]; ring

/-- Azimuthal equivariance $B_\alpha \boldsymbol{N}(\vartheta, \varphi) =
\boldsymbol{N}(\vartheta, \varphi - \alpha)$. -/
@[simp, grind =] theorem azimuthRot_axisymmetricNormalVec (α : ℝ) (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    azimuthRot α (axisymmetricNormalVec a c ϑ φ) = axisymmetricNormalVec a c ϑ (φ - α) := by
  refine vec3_ext ?_ ?_ rfl
  · rw [azimuthRot_apply_zero, axisymmetricNormalVec_apply_zero, axisymmetricNormalVec_apply_one,
      axisymmetricNormalVec_apply_zero, Real.cos_sub]; ring
  · rw [azimuthRot_apply_one, axisymmetricNormalVec_apply_zero, axisymmetricNormalVec_apply_one,
      axisymmetricNormalVec_apply_one, Real.sin_sub]; ring

/-- Azimuthal equivariance $B_\alpha \widehat{\boldsymbol{n}}(\vartheta, \varphi) =
\widehat{\boldsymbol{n}}(\vartheta, \varphi - \alpha)$. -/
@[simp, grind =] theorem azimuthRot_axisymmetricUnitNormal (α : ℝ) (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    azimuthRot α (axisymmetricUnitNormal a c ϑ φ) = axisymmetricUnitNormal a c ϑ (φ - α) := by
  rw [axisymmetricUnitNormal_def, map_smul, azimuthRot_axisymmetricNormalVec,
    axisymmetricJacobian_indep_phi a c ϑ φ (φ - α), ← axisymmetricUnitNormal_def]


/-! ### Section 4: Surface Squared-Distance and Smooth Stresslet Factor -/

/-- Parametric surface squared-distance function
$R_{\boldsymbol{\gamma}}^2(\vartheta, \varphi, \boldsymbol{x}) =
\sum_{i=1}^3 (\gamma_i(\vartheta, \varphi) - x_i)^2$. -/
def surfaceSqDist (a c : ℝ → ℝ) (ϑ φ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, (axisymmetricParam a c ϑ φ i - x i) ^ 2

theorem surfaceSqDist_def (a c : ℝ → ℝ) (ϑ φ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    surfaceSqDist a c ϑ φ x = ∑ i : Fin 3, (axisymmetricParam a c ϑ φ i - x i) ^ 2 := rfl

/-- Identification of `surfaceSqDist` with `‖axisymmetricParam a c ϑ φ - x‖ ^ 2`. -/
@[simp, grind =] theorem surfaceSqDist_eq_norm_sq (a c : ℝ → ℝ) (ϑ φ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    surfaceSqDist a c ϑ φ x = ‖axisymmetricParam a c ϑ φ - x‖ ^ 2 := by
  rw [surfaceSqDist_def, EuclideanSpace.real_norm_sq_eq]; rfl

theorem surfaceSqDist_nonneg (a c : ℝ → ℝ) (ϑ φ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ surfaceSqDist a c ϑ φ x := by rw [surfaceSqDist_eq_norm_sq]; exact sq_nonneg _

theorem surfaceSqDist_pos_of_notMem {a c : ℝ → ℝ} {ϑ : ℝ} (hϑ : ϑ ∈ Icc 0 Real.pi) (φ : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ axisymmetricSurfaceSet a c) :
    0 < surfaceSqDist a c ϑ φ x := by
  rw [surfaceSqDist_eq_norm_sq]
  refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ hx ?_))
  exact mem_axisymmetricSurfaceSet_iff_exists_real.mpr ⟨ϑ, hϑ, φ, heq⟩

/-- Smooth stresslet numerator factor $f_{ij}(\vartheta, \varphi, \boldsymbol{x}) =
-6 r_i r_j (\boldsymbol{r} \cdot \widehat{\boldsymbol{n}}(\vartheta, \varphi))
\mathcal{J}(\vartheta, \varphi)$ with $\boldsymbol{r} = \boldsymbol{x} -
\boldsymbol{\gamma}(\vartheta, \varphi)$. -/
def stressletSmoothFactor (a c : ℝ → ℝ) (ϑ φ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) : ℝ :=
  -6 * (x - axisymmetricParam a c ϑ φ) i * (x - axisymmetricParam a c ϑ φ) j *
    ⟪x - axisymmetricParam a c ϑ φ, axisymmetricUnitNormal a c ϑ φ⟫_ℝ *
      axisymmetricJacobian a c ϑ φ

theorem stressletSmoothFactor_def (a c : ℝ → ℝ) (ϑ φ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) :
    stressletSmoothFactor a c ϑ φ x i j =
      -6 * (x - axisymmetricParam a c ϑ φ) i * (x - axisymmetricParam a c ϑ φ) j *
        ⟪x - axisymmetricParam a c ϑ φ, axisymmetricUnitNormal a c ϑ φ⟫_ℝ *
          axisymmetricJacobian a c ϑ φ := rfl

/-- Equivalent unnormalized-normal form of `stressletSmoothFactor` avoiding division by
$\mathcal{J}$. -/
theorem stressletSmoothFactor_eq_inner_normalVec (a c : ℝ → ℝ) (ϑ φ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    stressletSmoothFactor a c ϑ φ x i j =
      -6 * (x - axisymmetricParam a c ϑ φ) i * (x - axisymmetricParam a c ϑ φ) j *
        ⟪x - axisymmetricParam a c ϑ φ, axisymmetricNormalVec a c ϑ φ⟫_ℝ := by
  rw [stressletSmoothFactor_def, mul_assoc (-6 * _ * _),
    mul_comm ⟪x - axisymmetricParam a c ϑ φ, axisymmetricUnitNormal a c ϑ φ⟫_ℝ,
    ← real_inner_smul_right, axisymmetricJacobian_smul_axisymmetricUnitNormal]

end Papers.arxiv_2609_11778

end
