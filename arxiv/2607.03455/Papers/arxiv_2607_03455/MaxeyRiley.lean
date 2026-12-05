module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew P. Grace, David Richter,
   "Development and application of a multiphase Lagrangian structure function model in
   anisotropic turbulence", arXiv:2607.03455 (v1), https://arxiv.org/abs/2607.03455. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Maxey–Riley Equations and Cylindrical Coordinates (Section 2.1)

Formalizes the single-particle viscous Maxey–Riley equations, the relative separation and
relative velocity equations for a particle pair, the dimensional-to-viscous rescaling, and the
cylindrical polar orthonormal frame in `EuclideanSpace ℝ (Fin 3)` under standard Lean axioms.

## Source correspondence
- `main.tex` (`arXiv:2607.03455v1`), §2.1
  (`\label{sect:particle}`, lines 127–155): equations `\eqref{particle eoms}`, Stokes and
  settling parameters `St⁺` and `Sv⁺`, Lagrangian separation and relative velocity equations,
  and the cylindrical polar velocity decomposition.
- `Fig1.pdf` (`\label{fig:coords}`): reference/satellite
  particle geometry and the cylindrical frame `(r̂, θ̂, ẑ)`.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_03455

open scoped InnerProductSpace

/-! ### Vertical Unit Vector and Dimensionless Parameters -/

/-- The upward vertical unit vector `ẑ` in `EuclideanSpace ℝ (Fin 3)`. -/
def verticalUnit : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

theorem verticalUnit_def :
    verticalUnit = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by rfl

theorem verticalUnit_apply (i : Fin 3) :
    verticalUnit i = if i = 2 then 1 else 0 := by
  simp [verticalUnit_def, PiLp.single_apply]

@[simp]
theorem verticalUnit_zero : verticalUnit 0 = 0 := by
  simp [verticalUnit_apply]

@[simp]
theorem verticalUnit_one : verticalUnit 1 = 0 := by
  simp [verticalUnit_apply]

@[simp]
theorem verticalUnit_two : verticalUnit 2 = 1 := by
  simp [verticalUnit_apply]

@[simp]
theorem verticalUnit_norm : ‖verticalUnit‖ = 1 := by
  rw [verticalUnit_def]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 2

@[simp]
theorem inner_verticalUnit_left (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪verticalUnit, v⟫_ℝ = v 2 := by
  rw [verticalUnit_def]
  simp [EuclideanSpace.inner_single_left]

@[simp]
theorem inner_verticalUnit_right (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, verticalUnit⟫_ℝ = v 2 := by
  rw [verticalUnit_def]
  simp [EuclideanSpace.inner_single_right]

/-- The viscous Stokes number `St⁺ = τp * uτ^2 / ν` (`main.tex:133`). -/
def stokesPlus (τp uτ ν : ℝ) : ℝ :=
  τp * uτ ^ 2 / ν

theorem stokesPlus_def :
    stokesPlus = fun τp uτ ν ↦ τp * uτ ^ 2 / ν := by rfl

@[simp]
theorem stokesPlus_apply (τp uτ ν : ℝ) :
    stokesPlus τp uτ ν = τp * uτ ^ 2 / ν := by rfl

theorem stokesPlus_pos {τp uτ ν : ℝ} (hτ : 0 < τp) (hu : 0 < uτ) (hν : 0 < ν) :
    0 < stokesPlus τp uτ ν := by
  rw [stokesPlus_apply]
  positivity

theorem stokesPlus_nonneg {τp uτ ν : ℝ} (hτ : 0 ≤ τp) (hν : 0 ≤ ν) :
    0 ≤ stokesPlus τp uτ ν := by
  rw [stokesPlus_apply]
  positivity

theorem stokesPlus_mul_nu (τp uτ : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    stokesPlus τp uτ ν * ν = τp * uτ ^ 2 := by
  rw [stokesPlus_apply]
  exact div_mul_cancel₀ _ hν

/-- The viscous settling parameter `Sv⁺ = vg / uτ` (`main.tex:133`). -/
def settlingPlus (vg uτ : ℝ) : ℝ :=
  vg / uτ

theorem settlingPlus_def :
    settlingPlus = fun vg uτ ↦ vg / uτ := by rfl

@[simp]
theorem settlingPlus_apply (vg uτ : ℝ) :
    settlingPlus vg uτ = vg / uτ := by rfl

theorem settlingPlus_pos {vg uτ : ℝ} (hvg : 0 < vg) (hu : 0 < uτ) :
    0 < settlingPlus vg uτ := by
  rw [settlingPlus_apply]
  exact div_pos hvg hu

theorem settlingPlus_nonneg {vg uτ : ℝ} (hvg : 0 ≤ vg) (hu : 0 ≤ uτ) :
    0 ≤ settlingPlus vg uτ := by
  rw [settlingPlus_apply]
  exact div_nonneg hvg hu

theorem settlingPlus_mul_uτ (vg : ℝ) {uτ : ℝ} (hu : uτ ≠ 0) :
    settlingPlus vg uτ * uτ = vg := by
  rw [settlingPlus_apply]
  exact div_mul_cancel₀ _ hu

theorem settlingPlus_gravity_ratio (τp g : ℝ) {uτ ν : ℝ} (hu : uτ ≠ 0) (hν : ν ≠ 0) :
    settlingPlus (τp * g) uτ = stokesPlus τp uτ ν * (g * ν / uτ ^ 3) := by
  rw [settlingPlus_apply, stokesPlus_apply]
  field_simp

/-! ### Maxey–Riley Single-Particle, Relative Motion, and Viscous Scaling -/

/-- A trajectory `(x, v)` solves the viscous Maxey–Riley single-particle ODEs with fluid
velocity field `u`, Stokes number `stPlus`, and settling parameter `svPlus` (`main.tex:127-130`):
`dx/dt = v` and `St⁺ dv/dt = u(x(t), t) - v(t) - Sv⁺ ẑ`. -/
def IsMaxeyRileyParticle
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (stPlus svPlus : ℝ) (x v : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t : ℝ, HasDerivAt x (v t) t ∧
    ∃ dv : EuclideanSpace ℝ (Fin 3), HasDerivAt v dv t ∧
      stPlus • dv = u (x t) t - v t - svPlus • verticalUnit

theorem isMaxeyRileyParticle_def :
    IsMaxeyRileyParticle = fun u stPlus svPlus x v ↦
      ∀ t : ℝ, HasDerivAt x (v t) t ∧
        ∃ dv : EuclideanSpace ℝ (Fin 3), HasDerivAt v dv t ∧
          stPlus • dv = u (x t) t - v t - svPlus • verticalUnit := by rfl

@[simp]
theorem isMaxeyRileyParticle_iff
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (stPlus svPlus : ℝ) (x v : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsMaxeyRileyParticle u stPlus svPlus x v ↔
      ∀ t : ℝ, HasDerivAt x (v t) t ∧
        ∃ dv : EuclideanSpace ℝ (Fin 3), HasDerivAt v dv t ∧
          stPlus • dv = u (x t) t - v t - svPlus • verticalUnit := by
  rfl

theorem IsMaxeyRileyParticle.hasDerivAt_pos
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {stPlus svPlus : ℝ} {x v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsMaxeyRileyParticle u stPlus svPlus x v) (t : ℝ) :
    HasDerivAt x (v t) t :=
  (isMaxeyRileyParticle_iff u stPlus svPlus x v |>.mp h t).1

theorem IsMaxeyRileyParticle.hasDerivAt_smul_vel
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {stPlus svPlus : ℝ} {x v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsMaxeyRileyParticle u stPlus svPlus x v) (t : ℝ) :
    HasDerivAt (fun s ↦ stPlus • v s)
      (u (x t) t - v t - svPlus • verticalUnit) t := by
  obtain ⟨_, dv, hdv, hEq⟩ := (isMaxeyRileyParticle_iff u stPlus svPlus x v).mp h t
  rw [← hEq]
  exact hdv.const_smul stPlus

theorem IsMaxeyRileyParticle.hasDerivAt_vel_inv
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {stPlus svPlus : ℝ} (hst : stPlus ≠ 0) {x v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsMaxeyRileyParticle u stPlus svPlus x v) (t : ℝ) :
    HasDerivAt v (stPlus⁻¹ • (u (x t) t - v t - svPlus • verticalUnit)) t := by
  obtain ⟨_, dv, hdv, hEq⟩ := (isMaxeyRileyParticle_iff u stPlus svPlus x v).mp h t
  have hdv_eq : dv = stPlus⁻¹ • (u (x t) t - v t - svPlus • verticalUnit) := by
    rw [← hEq, inv_smul_smul₀ hst]
  rwa [← hdv_eq]

/-- Relative particle motion (`main.tex:138-140`): for reference `(xr, vr)` and satellite
`(xs, vs)` particles solving the same Maxey–Riley system, the separation `r = xs - xr` and
relative velocity `ω = vs - vr` satisfy `dr/dt = ω` and `St⁺ dω/dt = Δu - ω`, with the
gravitational drift term `- Sv⁺ ẑ` canceling identically. -/
theorem maxeyRiley_relative_motion
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {stPlus svPlus : ℝ} {xr vr xs vs : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hr : IsMaxeyRileyParticle u stPlus svPlus xr vr)
    (hs : IsMaxeyRileyParticle u stPlus svPlus xs vs) :
    ∀ t : ℝ,
      HasDerivAt (xs - xr) ((vs - vr) t) t ∧
      ∃ dω : EuclideanSpace ℝ (Fin 3), HasDerivAt (vs - vr) dω t ∧
        stPlus • dω = (u (xs t) t - u (xr t) t) - (vs - vr) t := by
  intro t
  obtain ⟨hxr, dvr, hdvr, hEqr⟩ := (isMaxeyRileyParticle_iff u stPlus svPlus xr vr).mp hr t
  obtain ⟨hxs, dvs, hdvs, hEqs⟩ := (isMaxeyRileyParticle_iff u stPlus svPlus xs vs).mp hs t
  refine ⟨hxs.sub hxr, dvs - dvr, hdvs.sub hdvr, ?_⟩
  rw [smul_sub, hEqs, hEqr, Pi.sub_apply]
  abel

/-- Viscous wall-unit scaling (`main.tex:133-135`): if `(xp, vp)` solves the dimensional
Maxey–Riley ODEs `dx/dt = v` and `τp dv/dt = uDim(x, t) - v - vg ẑ` with `uτ > 0` and
`ν > 0`, then `x⁺(t⁺) = (uτ / ν) • xp((ν / uτ^2) * t⁺)` and
`v⁺(t⁺) = uτ⁻¹ • vp((ν / uτ^2) * t⁺)` satisfy `IsMaxeyRileyParticle` with parameters
`(stokesPlus τp uτ ν, settlingPlus vg uτ)` and rescaled velocity field
`u⁺(x⁺, t⁺) = uτ⁻¹ • uDim((ν / uτ) • x⁺, (ν / uτ^2) * t⁺)`. -/
theorem maxeyRiley_viscous_scaling
    {uDim : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {τp vg uτ ν : ℝ} (huτ : 0 < uτ) (hν : 0 < ν)
    {xp vp : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hODE : ∀ t : ℝ, HasDerivAt xp (vp t) t ∧
      ∃ dvp : EuclideanSpace ℝ (Fin 3), HasDerivAt vp dvp t ∧
        τp • dvp = uDim (xp t) t - vp t - vg • verticalUnit) :
    IsMaxeyRileyParticle
      (fun xPlus tPlus ↦ uτ⁻¹ • uDim ((ν / uτ) • xPlus) ((ν / uτ ^ 2) * tPlus))
      (stokesPlus τp uτ ν) (settlingPlus vg uτ)
      (fun tPlus ↦ (uτ / ν) • xp ((ν / uτ ^ 2) * tPlus))
      (fun tPlus ↦ uτ⁻¹ • vp ((ν / uτ ^ 2) * tPlus)) := by
  have huτ0 : uτ ≠ 0 := huτ.ne'
  have hν0 : ν ≠ 0 := hν.ne'
  rw [isMaxeyRileyParticle_iff]
  intro tPlus
  let c : ℝ := ν / uτ ^ 2
  have hc : HasDerivAt (fun s : ℝ ↦ c * s) c tPlus := by
    simpa using (hasDerivAt_id tPlus).const_mul c
  obtain ⟨hxp, dvp, hdvp, hEq⟩ := hODE (c * tPlus)
  refine ⟨?_, (uτ⁻¹ * c) • dvp, ?_, ?_⟩
  · have hcomp : HasDerivAt (fun s : ℝ ↦ xp (c * s)) (c • vp (c * tPlus)) tPlus :=
      hxp.scomp tPlus hc
    have hsmul := hcomp.const_smul (uτ / ν)
    have hcoef : (uτ / ν) • (c • vp (c * tPlus)) = uτ⁻¹ • vp (c * tPlus) := by
      rw [smul_smul]
      congr 1
      dsimp [c]
      field_simp
    rwa [hcoef] at hsmul
  · have hcomp : HasDerivAt (fun s : ℝ ↦ vp (c * s)) (c • dvp) tPlus :=
      hdvp.scomp tPlus hc
    have hsmul := hcomp.const_smul uτ⁻¹
    rwa [smul_smul] at hsmul
  · have hcoeff : stokesPlus τp uτ ν * (uτ⁻¹ * c) = uτ⁻¹ * τp := by
      rw [stokesPlus_apply]
      dsimp [c]
      field_simp
    have hxCancel : (ν / uτ) • ((uτ / ν) • xp (c * tPlus)) = xp (c * tPlus) := by
      rw [smul_smul]
      have h1 : (ν / uτ) * (uτ / ν) = 1 := by field_simp
      rw [h1, one_smul]
    rw [smul_smul, hcoeff, ← smul_smul, hEq, hxCancel, settlingPlus_apply]
    simp only [smul_sub, smul_smul]
    congr 1
    congr 1
    rw [div_eq_mul_inv, mul_comm]

/-! ### Cylindrical Polar Frame (`main.tex:153-155`, `Fig1.pdf`) -/

/-- Horizontal Euclidean norm `√(x₀² + x₁²)` of a 3D separation vector. -/
def horizNorm (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

theorem horizNorm_def :
    horizNorm = fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by rfl

theorem horizNorm_apply (x : EuclideanSpace ℝ (Fin 3)) :
    horizNorm x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by rfl

theorem horizNorm_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ horizNorm x :=
  Real.sqrt_nonneg _

theorem horizNorm_sq (x : EuclideanSpace ℝ (Fin 3)) :
    horizNorm x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [horizNorm_apply]
  exact Real.sq_sqrt (by positivity)

theorem horizNorm_pos_iff (x : EuclideanSpace ℝ (Fin 3)) :
    0 < horizNorm x ↔ x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
  rw [horizNorm_apply, Real.sqrt_pos]
  constructor
  · exact ne_of_gt
  · intro hne
    exact lt_of_le_of_ne (by positivity) hne.symm

theorem horizNorm_ne_zero_iff (x : EuclideanSpace ℝ (Fin 3)) :
    horizNorm x ≠ 0 ↔ x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
  rw [← horizNorm_pos_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne (horizNorm_nonneg x) h.symm, ne_of_gt⟩

theorem horizNorm_eq_zero_iff (x : EuclideanSpace ℝ (Fin 3)) :
    horizNorm x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
  have h1 : horizNorm x = 0 ↔ x 0 ^ 2 + x 1 ^ 2 = 0 := by
    simpa [not_not] using (horizNorm_ne_zero_iff x).not
  rw [h1]
  constructor
  · intro h
    have hx0 : x 0 ^ 2 = 0 :=
      le_antisymm (le_trans (le_add_of_nonneg_right (sq_nonneg _)) h.le) (sq_nonneg _)
    have hx1 : x 1 ^ 2 = 0 :=
      le_antisymm (le_trans (le_add_of_nonneg_left (sq_nonneg _)) h.le) (sq_nonneg _)
    exact ⟨sq_eq_zero_iff.mp hx0, sq_eq_zero_iff.mp hx1⟩
  · rintro ⟨h0, h1⟩
    simp [h0, h1]

/-- Horizontal radial unit vector `r̂(x) = (x₀ e₀ + x₁ e₁) / √(x₀² + x₁²)` (`Fig1.pdf(b)`
corrected from `x₀² + x₁²` to `√(x₀² + x₁²)`). -/
def radialUnit (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (horizNorm x)⁻¹ • (x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1)

theorem radialUnit_def :
    radialUnit = fun x : EuclideanSpace ℝ (Fin 3) ↦
      (horizNorm x)⁻¹ • (x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1) := by
  rfl

theorem radialUnit_eq (x : EuclideanSpace ℝ (Fin 3)) :
    radialUnit x =
      (horizNorm x)⁻¹ • (x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1) := by
  rfl

theorem radialUnit_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    radialUnit x i = (horizNorm x)⁻¹ *
      (x 0 * (if i = 0 then 1 else 0) + x 1 * (if i = 1 then 1 else 0)) := by
  rw [radialUnit_eq]
  simp [PiLp.single_apply, smul_eq_mul, mul_add]

@[simp]
theorem radialUnit_zero (x : EuclideanSpace ℝ (Fin 3)) :
    radialUnit x 0 = (horizNorm x)⁻¹ * x 0 := by
  simp [radialUnit_apply]

@[simp]
theorem radialUnit_one (x : EuclideanSpace ℝ (Fin 3)) :
    radialUnit x 1 = (horizNorm x)⁻¹ * x 1 := by
  simp [radialUnit_apply]

@[simp]
theorem radialUnit_two (x : EuclideanSpace ℝ (Fin 3)) :
    radialUnit x 2 = 0 := by
  simp [radialUnit_apply]

/-- Horizontal azimuthal unit vector `θ̂(x) = (-x₁ e₀ + x₀ e₁) / √(x₀² + x₁²)`. -/
def azimuthalUnit (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (horizNorm x)⁻¹ • ((-x 1) • EuclideanSpace.single 0 1 + x 0 • EuclideanSpace.single 1 1)

theorem azimuthalUnit_def :
    azimuthalUnit = fun x : EuclideanSpace ℝ (Fin 3) ↦
      (horizNorm x)⁻¹ •
        ((-x 1) • EuclideanSpace.single 0 1 + x 0 • EuclideanSpace.single 1 1) := by
  rfl

theorem azimuthalUnit_eq (x : EuclideanSpace ℝ (Fin 3)) :
    azimuthalUnit x =
      (horizNorm x)⁻¹ •
        ((-x 1) • EuclideanSpace.single 0 1 + x 0 • EuclideanSpace.single 1 1) := by
  rfl

theorem azimuthalUnit_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    azimuthalUnit x i = (horizNorm x)⁻¹ *
      ((-x 1) * (if i = 0 then 1 else 0) + x 0 * (if i = 1 then 1 else 0)) := by
  rw [azimuthalUnit_eq]
  simp [PiLp.single_apply, smul_eq_mul, mul_add]
  split_ifs <;> ring

@[simp]
theorem azimuthalUnit_zero (x : EuclideanSpace ℝ (Fin 3)) :
    azimuthalUnit x 0 = -(horizNorm x)⁻¹ * x 1 := by
  simp [azimuthalUnit_apply]

@[simp]
theorem azimuthalUnit_one (x : EuclideanSpace ℝ (Fin 3)) :
    azimuthalUnit x 1 = (horizNorm x)⁻¹ * x 0 := by
  simp [azimuthalUnit_apply]

@[simp]
theorem azimuthalUnit_two (x : EuclideanSpace ℝ (Fin 3)) :
    azimuthalUnit x 2 = 0 := by
  simp [azimuthalUnit_apply]

private theorem inner_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

@[simp]
theorem inner_radialUnit_azimuthal (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪radialUnit x, azimuthalUnit x⟫_ℝ = 0 := by
  rw [inner_fin3]
  simp
  ring

@[simp]
theorem inner_azimuthalUnit_radial (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪azimuthalUnit x, radialUnit x⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact inner_radialUnit_azimuthal x

theorem inner_radialUnit_vertical (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪radialUnit x, verticalUnit⟫_ℝ = 0 := by
  rw [inner_verticalUnit_right, radialUnit_two]

theorem inner_vertical_radialUnit (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪verticalUnit, radialUnit x⟫_ℝ = 0 := by
  rw [inner_verticalUnit_left, radialUnit_two]

theorem inner_azimuthalUnit_vertical (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪azimuthalUnit x, verticalUnit⟫_ℝ = 0 := by
  rw [inner_verticalUnit_right, azimuthalUnit_two]

theorem inner_vertical_azimuthalUnit (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪verticalUnit, azimuthalUnit x⟫_ℝ = 0 := by
  rw [inner_verticalUnit_left, azimuthalUnit_two]

@[simp]
theorem radialUnit_norm {x : EuclideanSpace ℝ (Fin 3)} (hx : horizNorm x ≠ 0) :
    ‖radialUnit x‖ = 1 := by
  have hsq_pos : 0 < horizNorm x ^ 2 := sq_pos_of_ne_zero hx
  have hinner : ⟪radialUnit x, radialUnit x⟫_ℝ = 1 := by
    rw [inner_fin3]
    simp only [radialUnit_zero, radialUnit_one, radialUnit_two, mul_zero, add_zero]
    have h : (horizNorm x)⁻¹ * x 0 * ((horizNorm x)⁻¹ * x 0) +
        (horizNorm x)⁻¹ * x 1 * ((horizNorm x)⁻¹ * x 1) =
        (x 0 ^ 2 + x 1 ^ 2) / horizNorm x ^ 2 := by ring
    rw [h, ← horizNorm_sq x, div_self hsq_pos.ne']
  rw [real_inner_self_eq_norm_sq, sq_eq_one_iff] at hinner
  exact hinner.resolve_right (by linarith [norm_nonneg (radialUnit x)])

@[simp]
theorem azimuthalUnit_norm {x : EuclideanSpace ℝ (Fin 3)} (hx : horizNorm x ≠ 0) :
    ‖azimuthalUnit x‖ = 1 := by
  have hsq_pos : 0 < horizNorm x ^ 2 := sq_pos_of_ne_zero hx
  have hinner : ⟪azimuthalUnit x, azimuthalUnit x⟫_ℝ = 1 := by
    rw [inner_fin3]
    simp only [azimuthalUnit_zero, azimuthalUnit_one, azimuthalUnit_two, mul_zero, add_zero]
    have h : -(horizNorm x)⁻¹ * x 1 * (-(horizNorm x)⁻¹ * x 1) +
        (horizNorm x)⁻¹ * x 0 * ((horizNorm x)⁻¹ * x 0) =
        (x 0 ^ 2 + x 1 ^ 2) / horizNorm x ^ 2 := by ring
    rw [h, ← horizNorm_sq x, div_self hsq_pos.ne']
  rw [real_inner_self_eq_norm_sq, sq_eq_one_iff] at hinner
  exact hinner.resolve_right (by linarith [norm_nonneg (azimuthalUnit x)])

theorem inner_radialUnit_eq (x ω : EuclideanSpace ℝ (Fin 3)) :
    ⟪ω, radialUnit x⟫_ℝ = (horizNorm x)⁻¹ * (ω 0 * x 0 + ω 1 * x 1) := by
  rw [inner_fin3]
  simp
  ring

theorem inner_azimuthalUnit_eq (x ω : EuclideanSpace ℝ (Fin 3)) :
    ⟪ω, azimuthalUnit x⟫_ℝ = (horizNorm x)⁻¹ * (-ω 0 * x 1 + ω 1 * x 0) := by
  rw [inner_fin3]
  simp
  ring

/-- The cylindrical frame `(r̂(x), θ̂(x), ẑ)` is orthonormal whenever `horizNorm x ≠ 0`. -/
theorem cylindrical_orthonormal {x : EuclideanSpace ℝ (Fin 3)} (hx : horizNorm x ≠ 0) :
    Orthonormal ℝ (fun i : Fin 3 ↦
      if i = 0 then radialUnit x else if i = 1 then azimuthalUnit x else verticalUnit) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hx]

/-- Exact cylindrical polar velocity decomposition (`main.tex:153-155`): any vector
`ω : EuclideanSpace ℝ (Fin 3)` expands in `(r̂(x), θ̂(x), ẑ)` when `horizNorm x ≠ 0`,
exhibiting all three components `(ω_∥, ω_θ, ω_z)` listed in `main.tex:155`. -/
theorem cylindrical_velocity_decomposition
    {x : EuclideanSpace ℝ (Fin 3)} (hx : horizNorm x ≠ 0)
    (ω : EuclideanSpace ℝ (Fin 3)) :
    ω = ⟪ω, radialUnit x⟫_ℝ • radialUnit x +
      ⟪ω, azimuthalUnit x⟫_ℝ • azimuthalUnit x +
      ⟪ω, verticalUnit⟫_ℝ • verticalUnit := by
  have hsq : horizNorm x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := horizNorm_sq x
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, radialUnit_apply,
      azimuthalUnit_apply, verticalUnit_apply, inner_radialUnit_eq, inner_azimuthalUnit_eq]
    norm_num
    field_simp [hx]
    rw [hsq]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, radialUnit_apply,
      azimuthalUnit_apply, verticalUnit_apply, inner_radialUnit_eq, inner_azimuthalUnit_eq]
    norm_num
    field_simp [hx]
    rw [hsq]
    ring
  · simp

/-- The two-term formula `main.tex:153` (`ω = ω_∥ r̂ + ω_z ẑ`) holds if and only if the
azimuthal component `ω_θ = ⟪ω, θ̂⟫_ℝ` vanishes. -/
theorem cylindrical_planar_decomposition_iff
    {x : EuclideanSpace ℝ (Fin 3)} (hx : horizNorm x ≠ 0)
    (ω : EuclideanSpace ℝ (Fin 3)) :
    ω = ⟪ω, radialUnit x⟫_ℝ • radialUnit x + ⟪ω, verticalUnit⟫_ℝ • verticalUnit ↔
      ⟪ω, azimuthalUnit x⟫_ℝ = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun v ↦ ⟪v, azimuthalUnit x⟫_ℝ) h
    simp only [inner_add_left, real_inner_smul_left, inner_radialUnit_azimuthal,
      inner_vertical_azimuthalUnit, mul_zero, add_zero] at h1
    exact h1
  · intro hθ
    conv_lhs => rw [cylindrical_velocity_decomposition hx ω]
    rw [hθ, zero_smul, add_zero]

/-- Joint non-vacuity witness for `IsMaxeyRileyParticle` and `maxeyRiley_relative_motion`:
two settling trajectories in a uniform horizontal shear-free fluid velocity field `u ≡ c • e₀`
with distinct initial positions `x₀ ≠ x₁` move with terminal velocity `c • e₀ - Sv⁺ ẑ`. -/
theorem exists_nontrivial_maxeyRiley_pair (stPlus svPlus c : ℝ) :
    ∃ (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
      (xr vr xs vs : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsMaxeyRileyParticle u stPlus svPlus xr vr ∧
      IsMaxeyRileyParticle u stPlus svPlus xs vs ∧
      xs 0 ≠ xr 0 := by
  let v₀ : EuclideanSpace ℝ (Fin 3) := c • EuclideanSpace.single 0 1 - svPlus • verticalUnit
  refine ⟨fun _ _ ↦ c • EuclideanSpace.single 0 1,
    fun t ↦ t • v₀, fun _ ↦ v₀,
    fun t ↦ EuclideanSpace.single 0 1 + t • v₀, fun _ ↦ v₀,
    ?_, ?_, ?_⟩
  · rw [isMaxeyRileyParticle_iff]
    intro t
    refine ⟨?_, 0, hasDerivAt_const t v₀, ?_⟩
    · simpa using ((hasDerivAt_id t).smul_const v₀)
    · simp [v₀]
  · rw [isMaxeyRileyParticle_iff]
    intro t
    refine ⟨?_, 0, hasDerivAt_const t v₀, ?_⟩
    · have hd := ((hasDerivAt_id t).smul_const v₀).const_add (EuclideanSpace.single 0 (1 : ℝ))
      simpa using hd
    · simp [v₀]
  · intro h
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) h
    simp at h0

end Papers.arxiv_2607_03455

end
end
