module

/- Source paper attribution (adapted work):
   Adapted from: Heiner Olbermann, Hidde Schönberger, "Formation of shear bands through
   discrete localized plastic increments", arXiv:2609.37584v1 (2026-09-29),
   https://arxiv.org/abs/2609.37584v1. Copyright (c) 2026 Heiner Olbermann, Hidde Schönberger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2609_37584.FullSpaceKernel
public import TauCeti.Analysis.Sobolev.Trace.Reflection.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2609_37584.FullSpaceSetup
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.Sobolev.Trace.Extension
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Half-Space Neumann Eshelby Kernel and Reduced Energy

This module develops the half-space setup, repaired Neumann Eshelby displacement update `w_{ν,y}`,
weak Neumann PDE, variational minimality, and exact reduced energy `J₀` for Section 5
(`\label{sec:half-space}`) of Olbermann and Schönberger, *Formation of shear bands through discrete
localized plastic increments* (`arXiv:2609.37584v1`). (The Erratum 2 disproofs and main shear-band
formation theorems reside in `Papers.arxiv-2609.37584.HalfSpace`.)

## Main declarations

- `ShearBand.HalfSpace.Plane`, `ShearBand.HalfSpace.halfSpaceOpen`,
  `ShearBand.HalfSpace.reflX₁`, `ShearBand.HalfSpace.planeProdEquiv`: half-space domain
  `ℝ²₊ = {x | 0 < x₀}`, reflection `R(!₂[x₀, x₁]) = !₂[-x₀, x₁]`, and isometric chart to
  `TauCeti.normalHalfSpace 0`.
- `ShearBand.HalfSpace.halfSpaceLattice`, `ShearBand.HalfSpace.HalfSpacePlasticity`,
  `ShearBand.HalfSpace.ballIncHalfSpace`, `ShearBand.HalfSpace.halfSpaceIncrements`,
  `ShearBand.HalfSpace.halfSpaceCellAvg`: offset square lattice `Λ₊`, `L²(ℝ²₊)` plasticity space,
  localized ball increments, and cell averages.
- `ShearBand.HalfSpace.halfSpaceDisp`, `ShearBand.HalfSpace.halfSpaceGrad`,
  `ShearBand.HalfSpace.weakNeumann_halfSpaceDisp`, `ShearBand.HalfSpace.halfSpaceJ0`,
  `ShearBand.HalfSpace.halfSpaceJ0_le_energy`, `ShearBand.HalfSpace.halfSpaceJ0_eq`: repaired
  Neumann displacement update, weak Neumann boundary condition, variational minimality, and exact
  reduced energy `(μ / 2) |B_δ(0)| (1 / 2 - δ² / (8 y₀²))`.

## Source correspondence

In `OlbermannSchonberger26.tex` (`arXiv:2609.37584v1`, `\label{sec:half-space}`):

- `\eqref{eq:latticeplus}`: `halfSpaceLattice`.
- Repaired half-space Eshelby kernel and reduced energy `J₀`: `halfSpaceDisp`, `halfSpaceGrad`,
  `weakNeumann_halfSpaceDisp`, `halfSpaceJ0`, `halfSpaceJ0_le_energy`, `halfSpaceJ0_eq`.

## Formalization notes

In Section 5 (`\label{sec:half-space}`), the preprint defines the half-space displacement update
without reflecting the shear direction across `{0} × ℝ` (`v_ν(x₁ + y₁, x₂ - y₂)` in place of
`v_{R ν}(x₁ + y₁, x₂ - y₂)` with `R ν = (-ν₁, ν₂)`). Here we formalize the repaired Neumann kernel
and its exact isotropic reduced energy; explicit disproofs of the preprint's unreflected formula
appear in `HalfSpace.lean`.

All results in this module are verified under standard Lean axioms.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_37584.ShearBand.HalfSpace

open ShearBand.FullSpace

/-! ### 1. Half-space domain, reflection, chart, lattice, and plasticity space -/

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The open right half-space `ℝ²₊ = {x ∈ ℝ² | 0 < x₀}`. -/
@[expose] def halfSpaceOpen : Opens Plane :=
  ⟨{ x : Plane | 0 < x 0 }, isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)⟩

/-- Membership characterization for `halfSpaceOpen`. -/
theorem mem_halfSpaceOpen_iff {x : Plane} : x ∈ (halfSpaceOpen : Set Plane) ↔ 0 < x 0 :=
  Iff.rfl

/-- Orthogonal reflection across `{0} × ℝ`, mapping `!₂[x₀, x₁]` to `!₂[-x₀, x₁]`. -/
@[expose] def reflX₁ : Plane ≃ₗᵢ[ℝ] Plane where
  toFun x := !₂[-(x 0), x 1]
  invFun x := !₂[-(x 0), x 1]
  map_add' x y := by
    ext i; fin_cases i
    · simp; ring
    · simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]

/-- First coordinate of `reflX₁ x` is `-x 0`. -/
@[simp]
theorem reflX₁_apply_zero (x : Plane) : reflX₁ x 0 = -x 0 := by simp [reflX₁]

/-- Second coordinate of `reflX₁ x` is `x 1`. -/
@[simp]
theorem reflX₁_apply_one (x : Plane) : reflX₁ x 1 = x 1 := by simp [reflX₁]

/-- `reflX₁` is an involution. -/
@[simp]
theorem reflX₁_reflX₁ (x : Plane) : reflX₁ (reflX₁ x) = x := reflX₁.left_inv x

/-- `reflX₁` is its own inverse. -/
@[simp]
theorem reflX₁_symm : reflX₁.symm = reflX₁ := rfl

/-- `reflX₁` reverses `e₁`. -/
@[simp]
theorem reflX₁_e₁ : reflX₁ e₁ = -e₁ := by ext i; fin_cases i <;> simp

/-- `reflX₁` fixes `e₂`. -/
@[simp]
theorem reflX₁_e₂ : reflX₁ e₂ = e₂ := by ext i; fin_cases i <;> simp

/-- `reflX₁` is self-adjoint for the Euclidean inner product. -/
theorem inner_reflX₁_left (x y : Plane) : ⟪reflX₁ x, y⟫_ℝ = ⟪x, reflX₁ y⟫_ℝ := by
  rw [← reflX₁.inner_map_map, reflX₁_reflX₁]

/-- Isometric identification `WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] Plane`. -/
@[expose] def planeProdEquiv : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] Plane where
  toFun p := !₂[p.fst, p.snd]
  invFun x := WithLp.toLp 2 (x 0, x 1)
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  left_inv p := by cases p; simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      WithLp.prod_norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two]

/-- `planeProdEquiv` maps `TauCeti.normalHalfSpace 0` onto `halfSpaceOpen`. -/
theorem planeProdEquiv_mem_halfSpaceOpen_iff (p : WithLp 2 (ℝ × ℝ)) :
    planeProdEquiv p ∈ (halfSpaceOpen : Set Plane) ↔
      p ∈ (TauCeti.normalHalfSpace (E := ℝ) 0 : Set (WithLp 2 (ℝ × ℝ))) := by
  simp [planeProdEquiv]
  rfl

/-- `planeProdEquiv` intertwines `TauCeti.normalLinearReflection ℝ` with `reflX₁`. -/
theorem planeProdEquiv_normalLinearReflection (p : WithLp 2 (ℝ × ℝ)) :
    planeProdEquiv (TauCeti.normalLinearReflection ℝ p) = reflX₁ (planeProdEquiv p) := by
  ext i; fin_cases i <;> simp [planeProdEquiv]

/-- `planeProdEquiv` intertwines `TauCeti.normalReflection ℝ 0` with `reflX₁`. -/
theorem planeProdEquiv_normalReflection_zero (p : WithLp 2 (ℝ × ℝ)) :
    planeProdEquiv (TauCeti.normalReflection ℝ 0 p) = reflX₁ (planeProdEquiv p) := by
  ext i; fin_cases i <;> simp [planeProdEquiv]

/-- The offset half-space square lattice `Λ₊ = {(2m + 1, 2n) | m ∈ ℕ, n ∈ ℤ}`
(`\eqref{eq:latticeplus}`). -/
@[expose] def halfSpaceLattice : Set Plane :=
  { y | ∃ (m : ℕ) (n : ℤ), y = !₂[2 * (m : ℝ) + 1, 2 * (n : ℝ)] }

/-- Membership characterization for `halfSpaceLattice`. -/
theorem mem_halfSpaceLattice_iff {y : Plane} :
    y ∈ halfSpaceLattice ↔ ∃ (m : ℕ) (n : ℤ), y = !₂[2 * (m : ℝ) + 1, 2 * (n : ℝ)] :=
  Iff.rfl

/-- Every point of `halfSpaceLattice` lies in `halfSpaceOpen`. -/
theorem halfSpaceLattice_subset_halfSpaceOpen :
    halfSpaceLattice ⊆ (halfSpaceOpen : Set Plane) := by
  rintro y ⟨m, n, rfl⟩
  rw [mem_halfSpaceOpen_iff]
  simp only [Matrix.cons_val_zero]
  positivity

/-- Any `y ∈ δ • halfSpaceLattice` (`0 < δ`) satisfies `δ ≤ y 0`. -/
theorem le_fst_of_mem_smul_halfSpaceLattice {δ : ℝ} (hδ : 0 < δ) {y : Plane}
    (hy : y ∈ δ • halfSpaceLattice) : δ ≤ y 0 := by
  rcases Set.mem_smul_set.mp hy with ⟨y', ⟨m, n, rfl⟩, rfl⟩
  simp only [PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- If `δ ≤ y 0`, then `ball y δ ⊆ halfSpaceOpen`. -/
theorem ball_subset_halfSpaceOpen_of_le {δ : ℝ} {y : Plane} (hy : δ ≤ y 0) :
    ball y δ ⊆ (halfSpaceOpen : Set Plane) := by
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  have h0 : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 0
  have hlt : |x 0 - y 0| < δ := h0.trans_lt hx
  rw [abs_lt] at hlt
  rw [mem_halfSpaceOpen_iff]
  linarith

/-- For `0 < δ` and `y ∈ δ • halfSpaceLattice`, `ball y δ ⊆ halfSpaceOpen`. -/
theorem ball_subset_halfSpaceOpen_of_mem_smul {δ : ℝ} (hδ : 0 < δ) {y : Plane}
    (hy : y ∈ δ • halfSpaceLattice) : ball y δ ⊆ (halfSpaceOpen : Set Plane) :=
  ball_subset_halfSpaceOpen_of_le (le_fst_of_mem_smul_halfSpaceLattice hδ hy)

/-- If `δ ≤ y 0`, then `ball (reflX₁ y) δ ⊆ {x | x 0 < 0}`. -/
theorem ball_reflX₁_subset_neg_halfSpace {δ : ℝ} {y : Plane} (hy : δ ≤ y 0) :
    ball (reflX₁ y) δ ⊆ { x : Plane | x 0 < 0 } := by
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  have h0 : |x 0 - reflX₁ y 0| ≤ ‖x - reflX₁ y‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - reflX₁ y) 0
  have hlt : |x 0 - (-y 0)| < δ := by simpa using h0.trans_lt hx
  rw [abs_lt] at hlt
  change x 0 < 0
  linarith

/-- If `δ ≤ y 0`, then `ball (reflX₁ y) δ` is disjoint from `halfSpaceOpen`. -/
theorem disjoint_ball_reflX₁_halfSpaceOpen {δ : ℝ} {y : Plane} (hy : δ ≤ y 0) :
    Disjoint (ball (reflX₁ y) δ) (halfSpaceOpen : Set Plane) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hneg : x 0 < 0 := ball_reflX₁_subset_neg_halfSpace hy hx1
  rw [mem_halfSpaceOpen_iff] at hx2
  linarith

/-- Distinct points of `δ • halfSpaceLattice` (`0 < δ`) are separated by at least `2 * δ`. -/
theorem two_mul_le_dist_of_mem_smul_halfSpaceLattice {δ : ℝ} (hδ : 0 < δ) {y₁ y₂ : Plane}
    (h₁ : y₁ ∈ δ • halfSpaceLattice) (h₂ : y₂ ∈ δ • halfSpaceLattice) (hne : y₁ ≠ y₂) :
    2 * δ ≤ dist y₁ y₂ := by
  rcases Set.mem_smul_set.mp h₁ with ⟨z₁, ⟨m₁, n₁, rfl⟩, rfl⟩
  rcases Set.mem_smul_set.mp h₂ with ⟨z₂, ⟨m₂, n₂, rfl⟩, rfl⟩
  have hmn : m₁ ≠ m₂ ∨ n₁ ≠ n₂ := by
    by_contra h
    push Not at h
    exact hne (congrArg (δ • ·) (by rw [h.1, h.2]))
  have hsq_int : (4 : ℤ) ≤ 4 * ((m₁ : ℤ) - m₂) ^ 2 + 4 * (n₁ - n₂) ^ 2 := by
    rcases hmn with hm | hn
    · have : (1 : ℤ) ≤ |(m₁ : ℤ) - m₂| := Int.one_le_abs (by omega)
      nlinarith [sq_abs ((m₁ : ℤ) - m₂), sq_nonneg (n₁ - n₂)]
    · have : (1 : ℤ) ≤ |n₁ - n₂| := Int.one_le_abs (by omega)
      nlinarith [sq_abs (n₁ - n₂), sq_nonneg ((m₁ : ℤ) - m₂)]
  let a : Plane := !₂[2 * (m₁ : ℝ) + 1, 2 * (n₁ : ℝ)]
  let b : Plane := !₂[2 * (m₂ : ℝ) + 1, 2 * (n₂ : ℝ)]
  have hsq : (4 : ℝ) ≤ dist a b ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp only [a, b, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have hcast : (4 : ℝ) ≤ 4 * ((m₁ : ℝ) - m₂) ^ 2 + 4 * ((n₁ : ℝ) - n₂) ^ 2 := by
      exact_mod_cast hsq_int
    linarith
  have hd0 : 0 ≤ dist a b := dist_nonneg
  have hdist2 : 2 ≤ dist a b := by nlinarith
  change 2 * δ ≤ dist (δ • a) (δ • b)
  rw [dist_smul₀, Real.norm_of_nonneg hδ.le]
  nlinarith

/-- Open `δ`-balls centered at distinct points of `δ • halfSpaceLattice` are disjoint. -/
theorem disjoint_ball_of_mem_smul_halfSpaceLattice {δ : ℝ} (hδ : 0 < δ) {y₁ y₂ : Plane}
    (h₁ : y₁ ∈ δ • halfSpaceLattice) (h₂ : y₂ ∈ δ • halfSpaceLattice) (hne : y₁ ≠ y₂) :
    Disjoint (ball y₁ δ) (ball y₂ δ) :=
  Metric.ball_disjoint_ball
    (by linarith [two_mul_le_dist_of_mem_smul_halfSpaceLattice hδ h₁ h₂ hne])

/-- The half-space plastic strain space `P = L²(ℝ²₊; ℝ²)`. -/
abbrev HalfSpacePlasticity : Type :=
  Lp Plane 2 (volume.restrict (halfSpaceOpen : Set Plane))

/-- Finiteness of `volume.restrict halfSpaceOpen` on any ball. -/
theorem measure_restrict_halfSpaceOpen_ball_ne_top (y : Plane) (δ : ℝ) :
    volume.restrict (halfSpaceOpen : Set Plane) (ball y δ) ≠ ⊤ :=
  ((Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top).ne

/-- Localized ball plastic increment `γ₀ 1_{B_δ(y)} ν` in `HalfSpacePlasticity`. -/
@[expose] def ballIncHalfSpace (y ν : Plane) (γ₀ δ : ℝ) : HalfSpacePlasticity :=
  indicatorConstLp 2 (measurableSet_ball (x := y) (ε := δ))
    (measure_restrict_halfSpaceOpen_ball_ne_top y δ) (γ₀ • ν)

/-- Definitional expansion of `ballIncHalfSpace`. -/
theorem ballIncHalfSpace_def (y ν : Plane) (γ₀ δ : ℝ) :
    ballIncHalfSpace y ν γ₀ δ =
      indicatorConstLp 2 (measurableSet_ball (x := y) (ε := δ))
        (measure_restrict_halfSpaceOpen_ball_ne_top y δ) (γ₀ • ν) :=
  rfl

/-- Set of admissible localized plastic increments `I_{γ₀, δ}` on `δ • halfSpaceLattice`. -/
@[expose] def halfSpaceIncrements (γ₀ δ : ℝ) : Set HalfSpacePlasticity :=
  {0} ∪ { q | ∃ ν y, ‖ν‖ = 1 ∧ y ∈ δ • halfSpaceLattice ∧ q = ballIncHalfSpace y ν γ₀ δ }

/-- Exact `L²(halfSpaceOpen)` norm of `ballIncHalfSpace` when `ball y δ ⊆ halfSpaceOpen`. -/
theorem norm_ballIncHalfSpace {y ν : Plane} {γ₀ δ : ℝ}
    (hball : ball y δ ⊆ (halfSpaceOpen : Set Plane)) :
    ‖ballIncHalfSpace y ν γ₀ δ‖ = |γ₀| * ‖ν‖ * Real.sqrt (volume (ball (0 : Plane) δ)).toReal := by
  rw [ballIncHalfSpace_def, norm_indicatorConstLp (by norm_num) (by norm_num),
    norm_smul, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div, Measure.real,
    Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.mpr hball,
    Measure.addHaar_ball_center volume y δ]

/-- A localized half-space increment with `δ ≤ y 0`, `‖ν‖ = 1`, `γ₀ ≠ 0`, `0 < δ` is nonzero. -/
theorem ballIncHalfSpace_ne_zero {y ν : Plane} {γ₀ δ : ℝ} (hδ : 0 < δ) (hy : δ ≤ y 0)
    (hν : ‖ν‖ = 1) (hγ₀ : γ₀ ≠ 0) :
    ballIncHalfSpace y ν γ₀ δ ≠ 0 := by
  intro h
  have hn : ‖ballIncHalfSpace y ν γ₀ δ‖ = 0 := by rw [h, norm_zero]
  rw [norm_ballIncHalfSpace (ball_subset_halfSpaceOpen_of_le hy), hν, mul_one] at hn
  have hpos : 0 < |γ₀| * Real.sqrt (volume (ball (0 : Plane) δ)).toReal :=
    mul_pos (abs_pos.mpr hγ₀) (Real.sqrt_pos.mpr (volume_ball_fin_two_pos hδ 0))
  linarith

/-- Cell average of a half-space plastic strain field `p` over `ball y δ ∩ halfSpaceOpen`. -/
@[expose] def halfSpaceCellAvg (δ : ℝ) (p : HalfSpacePlasticity) (y : Plane) : Plane :=
  (volume (ball (0 : Plane) δ)).toReal⁻¹ •
    ∫ z in ball y δ, p z ∂(volume.restrict (halfSpaceOpen : Set Plane))

private lemma integrableOn_ball_of_halfSpaceLp (p : HalfSpacePlasticity) (y : Plane) (δ : ℝ) :
    IntegrableOn (p : Plane → Plane) (ball y δ)
      (volume.restrict (halfSpaceOpen : Set Plane)) := by
  have hfin : (volume.restrict (halfSpaceOpen : Set Plane)) (ball y δ) < ⊤ :=
    (Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure ((volume.restrict (halfSpaceOpen : Set Plane)).restrict (ball y δ)) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  exact ((Lp.memLp p).restrict (ball y δ)).integrable one_le_two

/-- Cell average of zero vanishes everywhere. -/
@[simp]
theorem halfSpaceCellAvg_zero (δ : ℝ) (y : Plane) : halfSpaceCellAvg δ 0 y = 0 := by
  simp only [halfSpaceCellAvg]
  have h0 : ∫ z in ball y δ, ((0 : HalfSpacePlasticity) : Plane → Plane) z
      ∂(volume.restrict (halfSpaceOpen : Set Plane)) = 0 := by
    rw [setIntegral_congr_ae measurableSet_ball ((Lp.coeFn_zero Plane 2 _).mono fun _ hz _ ↦ hz)]
    simp
  rw [h0, smul_zero]

/-- Cell average is additive in the plastic strain field. -/
theorem halfSpaceCellAvg_add (δ : ℝ) (p q : HalfSpacePlasticity) (y : Plane) :
    halfSpaceCellAvg δ (p + q) y = halfSpaceCellAvg δ p y + halfSpaceCellAvg δ q y := by
  simp only [halfSpaceCellAvg]
  have hint : ∫ z in ball y δ, (p + q : HalfSpacePlasticity) z
        ∂(volume.restrict (halfSpaceOpen : Set Plane)) =
      (∫ z in ball y δ, p z ∂(volume.restrict (halfSpaceOpen : Set Plane))) +
        ∫ z in ball y δ, q z ∂(volume.restrict (halfSpaceOpen : Set Plane)) := by
    rw [setIntegral_congr_ae measurableSet_ball ((Lp.coeFn_add p q).mono fun _ hz _ ↦ hz)]
    exact integral_add (integrableOn_ball_of_halfSpaceLp p y δ)
      (integrableOn_ball_of_halfSpaceLp q y δ)
  rw [hint, smul_add]

/-- Cell average commutes with finite sums of plastic strain fields. -/
theorem halfSpaceCellAvg_sum {ι : Type*} (s : Finset ι) (δ : ℝ)
    (f : ι → HalfSpacePlasticity) (y : Plane) :
    halfSpaceCellAvg δ (∑ i ∈ s, f i) y = ∑ i ∈ s, halfSpaceCellAvg δ (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, halfSpaceCellAvg_add, ih, Finset.sum_insert ha]

/-- Cell average of `ballIncHalfSpace y ν c δ` over its own support ball equals `c • ν` when
`0 < δ` and `ball y δ ⊆ halfSpaceOpen`. -/
theorem halfSpaceCellAvg_ballIncHalfSpace_self {δ : ℝ} (hδ : 0 < δ) {y : Plane}
    (hball : ball y δ ⊆ (halfSpaceOpen : Set Plane)) (ν : Plane) (c : ℝ) :
    halfSpaceCellAvg δ (ballIncHalfSpace y ν c δ) y = c • ν := by
  simp only [halfSpaceCellAvg]
  have hae : ∀ᵐ z ∂(volume.restrict (halfSpaceOpen : Set Plane)), z ∈ ball y δ →
      (ballIncHalfSpace y ν c δ) z = (ball y δ).indicator (fun _ ↦ c • ν) z :=
    indicatorConstLp_coeFn.mono fun _ hz _ ↦ hz
  have hint : ∫ z in ball y δ, (ballIncHalfSpace y ν c δ) z
        ∂(volume.restrict (halfSpaceOpen : Set Plane)) =
      (volume (ball (0 : Plane) δ)).toReal • (c • ν) := by
    rw [setIntegral_congr_ae measurableSet_ball hae,
      setIntegral_congr_fun measurableSet_ball (fun z hz ↦ indicator_of_mem hz _)]
    simp only [Measure.real, setIntegral_const, Measure.restrict_apply
      measurableSet_ball, Set.inter_eq_left.mpr hball, Measure.addHaar_ball_center volume y δ]
  rw [hint, smul_smul, inv_mul_cancel₀ (volume_ball_fin_two_pos hδ 0).ne', one_smul]

/-- Cell average of `ballIncHalfSpace y₁ ν c δ` over any disjoint ball `ball y₂ δ` is `0`. -/
theorem halfSpaceCellAvg_ballIncHalfSpace_of_disjoint (δ : ℝ) {y₁ y₂ : Plane}
    (hdisj : Disjoint (ball y₁ δ) (ball y₂ δ)) (ν : Plane) (c : ℝ) :
    halfSpaceCellAvg δ (ballIncHalfSpace y₁ ν c δ) y₂ = 0 := by
  simp only [halfSpaceCellAvg]
  have hae : ∀ᵐ z ∂(volume.restrict (halfSpaceOpen : Set Plane)), z ∈ ball y₂ δ →
      (ballIncHalfSpace y₁ ν c δ) z = (ball y₁ δ).indicator (fun _ ↦ c • ν) z :=
    indicatorConstLp_coeFn.mono fun _ hz _ ↦ hz
  have hint : ∫ z in ball y₂ δ, (ballIncHalfSpace y₁ ν c δ) z
        ∂(volume.restrict (halfSpaceOpen : Set Plane)) = 0 := by
    rw [setIntegral_congr_ae measurableSet_ball hae,
      setIntegral_congr_fun measurableSet_ball
        (fun z hz ↦ indicator_of_notMem (Set.disjoint_right.mp hdisj hz) _)]
    simp
  rw [hint, smul_zero]

/-- Injectivity of `ballIncHalfSpace` in `(y, ν)` for unit `ν` and `y ∈ δ • halfSpaceLattice`. -/
theorem ballIncHalfSpace_inj {γ₀ δ : ℝ} (hγ₀ : γ₀ ≠ 0) (hδ : 0 < δ) {y₁ y₂ : Plane}
    (hy₁ : y₁ ∈ δ • halfSpaceLattice) (hy₂ : y₂ ∈ δ • halfSpaceLattice)
    {ν₁ ν₂ : Plane} (hν₁ : ‖ν₁‖ = 1)
    (heq : ballIncHalfSpace y₁ ν₁ γ₀ δ = ballIncHalfSpace y₂ ν₂ γ₀ δ) :
    y₁ = y₂ ∧ ν₁ = ν₂ := by
  have hy_eq : y₁ = y₂ := by
    by_contra hne
    have hdisj := disjoint_ball_of_mem_smul_halfSpaceLattice hδ hy₂ hy₁ (Ne.symm hne)
    have havg := congrArg (fun p ↦ halfSpaceCellAvg δ p y₁) heq
    rw [halfSpaceCellAvg_ballIncHalfSpace_self hδ (ball_subset_halfSpaceOpen_of_mem_smul hδ hy₁),
      halfSpaceCellAvg_ballIncHalfSpace_of_disjoint δ hdisj] at havg
    have hnorm := congrArg norm havg
    rw [norm_smul, Real.norm_eq_abs, hν₁, mul_one, norm_zero] at hnorm
    exact hγ₀ (abs_eq_zero.mp hnorm)
  subst hy_eq
  refine ⟨rfl, ?_⟩
  have havg := congrArg (fun p ↦ halfSpaceCellAvg δ p y₁) heq
  rw [halfSpaceCellAvg_ballIncHalfSpace_self hδ (ball_subset_halfSpaceOpen_of_mem_smul hδ hy₁),
    halfSpaceCellAvg_ballIncHalfSpace_self hδ (ball_subset_halfSpaceOpen_of_mem_smul hδ hy₁)]
    at havg
  exact (smul_right_inj hγ₀).mp havg

/-! ### 2. Repaired Neumann displacement update, weak Neumann PDE, and exact `J₀` -/

/-- Repaired half-space Eshelby displacement update `w_{ν,y}`:
`v_ν(x - y) + v_{R ν}(x - R y)`, where `R` is `reflX₁`. -/
@[expose] def halfSpaceDisp (δ : ℝ) (ν y x : Plane) : ℝ :=
  eshelbyDisp δ ν (x - y) + eshelbyDisp δ (reflX₁ ν) (x - reflX₁ y)

/-- Definitional expansion of `halfSpaceDisp`. -/
theorem halfSpaceDisp_def (δ : ℝ) (ν y x : Plane) :
    halfSpaceDisp δ ν y x =
      eshelbyDisp δ ν (x - y) + eshelbyDisp δ (reflX₁ ν) (x - reflX₁ y) :=
  rfl

/-- Gradient of the repaired half-space displacement update:
`∇v_ν(x - y) + ∇v_{R ν}(x - R y)`. -/
@[expose] def halfSpaceGrad (δ : ℝ) (ν y x : Plane) : Plane :=
  eshelbyGrad δ ν (x - y) + eshelbyGrad δ (reflX₁ ν) (x - reflX₁ y)

/-- Definitional expansion of `halfSpaceGrad`. -/
theorem halfSpaceGrad_def (δ : ℝ) (ν y x : Plane) :
    halfSpaceGrad δ ν y x =
      eshelbyGrad δ ν (x - y) + eshelbyGrad δ (reflX₁ ν) (x - reflX₁ y) :=
  rfl

/-- `halfSpaceGrad` vanishes in the zero direction. -/
@[simp]
theorem halfSpaceGrad_zero_dir (δ : ℝ) (y x : Plane) :
    halfSpaceGrad δ 0 y x = 0 := by
  simp [halfSpaceGrad_def]

private lemma eshelbyVec_reflX₁ (δ : ℝ) (z : Plane) :
    eshelbyVec δ (reflX₁ z) = reflX₁ (eshelbyVec δ z) := by
  simp only [eshelbyVec_def, reflX₁.norm_map]
  split_ifs <;> simp

private lemma eshelbyDisp_reflX₁ (δ : ℝ) (ν z : Plane) :
    eshelbyDisp δ (reflX₁ ν) (reflX₁ z) = eshelbyDisp δ ν z := by
  rw [eshelbyDisp_def, eshelbyDisp_def, eshelbyVec_reflX₁, reflX₁.inner_map_map]

private lemma eshelbyGrad_reflX₁ (δ : ℝ) (ν z : Plane) :
    eshelbyGrad δ (reflX₁ ν) (reflX₁ z) = reflX₁ (eshelbyGrad δ ν z) := by
  simp only [eshelbyGrad_def, reflX₁.norm_map, reflX₁.inner_map_map]
  split_ifs <;> simp [map_sub, map_smul]

/-- `halfSpaceDisp` is even under `reflX₁`. -/
theorem halfSpaceDisp_reflX₁ (δ : ℝ) (ν y x : Plane) :
    halfSpaceDisp δ ν y (reflX₁ x) = halfSpaceDisp δ ν y x := by
  rw [halfSpaceDisp_def, halfSpaceDisp_def,
    show reflX₁ x - y = reflX₁ (x - reflX₁ y) by simp [map_sub],
    show reflX₁ x - reflX₁ y = reflX₁ (x - y) by simp [map_sub],
    ← eshelbyDisp_reflX₁ δ (reflX₁ ν) (x - reflX₁ y), reflX₁_reflX₁, eshelbyDisp_reflX₁, add_comm]

/-- `halfSpaceGrad` transforms covariantly under `reflX₁`:
`halfSpaceGrad δ ν y (reflX₁ x) = reflX₁ (halfSpaceGrad δ ν y x)`. -/
theorem halfSpaceGrad_reflX₁ (δ : ℝ) (ν y x : Plane) :
    halfSpaceGrad δ ν y (reflX₁ x) = reflX₁ (halfSpaceGrad δ ν y x) := by
  calc halfSpaceGrad δ ν y (reflX₁ x)
      = eshelbyGrad δ (reflX₁ (reflX₁ ν)) (reflX₁ (x - reflX₁ y)) +
          eshelbyGrad δ (reflX₁ ν) (reflX₁ (x - y)) := by
        rw [halfSpaceGrad_def, reflX₁_reflX₁,
          show reflX₁ x - y = reflX₁ (x - reflX₁ y) by simp [map_sub],
          show reflX₁ x - reflX₁ y = reflX₁ (x - y) by simp [map_sub]]
    _ = reflX₁ (eshelbyGrad δ (reflX₁ ν) (x - reflX₁ y)) + reflX₁ (eshelbyGrad δ ν (x - y)) := by
        rw [eshelbyGrad_reflX₁, eshelbyGrad_reflX₁]
    _ = reflX₁ (halfSpaceGrad δ ν y x) := by
        rw [halfSpaceGrad_def, map_add, add_comm]

private lemma hasWeakFDerivOn_eshelbyDisp_shift {δ : ℝ} (hδ : 0 ≤ δ) (ν y : Plane) :
    TauCeti.HasWeakFDerivOn volume (⊤ : Opens Plane)
      (fun x ↦ eshelbyDisp δ ν (x - y)) (fun x ↦ innerSL ℝ (eshelbyGrad δ ν (x - y))) := by
  have hLip : LocallyLipschitzOn ((⊤ : Opens Plane) : Set Plane) (fun x : Plane ↦ x - y) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun (a b : Plane) ↦ by
      simp [dist_eq_norm]).locallyLipschitz.locallyLipschitzOn
  have h := (hasWeakFDerivOn_eshelbyDisp hδ ν).comp_measurePreserving (Φ := fun x : Plane ↦ x - y)
    (measurePreserving_sub_right volume y) hLip (mapsTo_univ _ _)
  refine h.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
  have hd : fderiv ℝ (fun z : Plane ↦ z - y) x = ContinuousLinearMap.id ℝ Plane :=
    ((hasFDerivAt_id x).sub_const y).fderiv
  dsimp only
  rw [hd, ContinuousLinearMap.comp_id]

/-- `halfSpaceGrad δ ν y` is the weak gradient of `halfSpaceDisp δ ν y` on `halfSpaceOpen`. -/
theorem hasWeakFDerivOn_halfSpaceDisp {δ : ℝ} (hδ : 0 ≤ δ) (ν y : Plane) :
    TauCeti.HasWeakFDerivOn volume halfSpaceOpen
      (halfSpaceDisp δ ν y) (fun x ↦ innerSL ℝ (halfSpaceGrad δ ν y x)) := by
  have htop : TauCeti.HasWeakFDerivOn volume (⊤ : Opens Plane)
      (halfSpaceDisp δ ν y) (fun x ↦ innerSL ℝ (halfSpaceGrad δ ν y x)) := by
    refine ((hasWeakFDerivOn_eshelbyDisp_shift hδ ν y).add
      (hasWeakFDerivOn_eshelbyDisp_shift hδ (reflX₁ ν) (reflX₁ y))).congr_ae_deriv
      (Eventually.of_forall fun x ↦ ?_)
    ext v
    simp [halfSpaceGrad_def]
  exact htop.mono le_top

private lemma integrable_inner_of_memLp2 {μ : Measure Plane} {f g : Plane → Plane}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ :=
  memLp_one_iff_integrable.mp <| (innerSL ℝ).memLp_of_bilin 1 hf hg

private def eshelbyPerturb (δ : ℝ) (ν y x : Plane) : Plane :=
  eshelbyGrad δ ν (x - y) - (ball y δ).indicator (fun _ ↦ ν) x

private lemma eshelbyPerturb_smul (δ c : ℝ) (ν y x : Plane) :
    eshelbyPerturb δ (c • ν) y x = c • eshelbyPerturb δ ν y x := by
  simp only [eshelbyPerturb, eshelbyGrad_smul_dir]
  by_cases hx : x ∈ ball y δ <;> simp [hx, smul_sub]

private lemma eshelbyPerturb_reflX₁ (δ : ℝ) (ν y x : Plane) :
    eshelbyPerturb δ (reflX₁ ν) (reflX₁ y) (reflX₁ x) = reflX₁ (eshelbyPerturb δ ν y x) := by
  simp only [eshelbyPerturb]
  have hmem : reflX₁ x ∈ ball (reflX₁ y) δ ↔ x ∈ ball y δ := by simp [mem_ball]
  rw [show reflX₁ x - reflX₁ y = reflX₁ (x - y) by simp [map_sub], eshelbyGrad_reflX₁, map_sub]
  by_cases hx : x ∈ ball y δ <;> simp [hx, hmem]

private lemma memLp_eshelbyPerturb {δ : ℝ} (hδ : 0 < δ) (ν y : Plane) :
    MemLp (eshelbyPerturb δ ν y) 2 volume := by
  by_cases hν : ν = 0
  · subst hν
    have h0 : eshelbyPerturb δ 0 y = 0 := by ext x; simp [eshelbyPerturb]
    rw [h0]
    exact MemLp.zero
  · let u : Plane := ‖ν‖⁻¹ • ν
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hν)
    have hm := (memLp_and_integral_norm_eshelbyGrad_sub_indicator_sq hδ y hu).1
    have heq : eshelbyPerturb δ ν y = fun x ↦ ‖ν‖ • eshelbyPerturb δ u y x := by
      ext x
      rw [← eshelbyPerturb_smul]
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hν), one_smul]
    rw [heq]
    exact hm.const_smul ‖ν‖

private lemma memLp_indicator_ball (y ν : Plane) (δ : ℝ) :
    MemLp ((ball y δ).indicator (fun _ : Plane ↦ ν)) 2 volume :=
  (Lp.memLp (indicatorConstLp 2 measurableSet_ball measure_ball_lt_top.ne ν)).ae_eq
    indicatorConstLp_coeFn

/-- The stress-perturbation field `halfSpaceGrad δ ν y - 1_{B_δ(y)} ν` belongs to `L²(ℝ²₊)`
for every `0 < δ`, `ν`, `y`. -/
theorem memLp_halfSpaceGrad_sub_indicator {δ : ℝ} (hδ : 0 < δ) (ν y : Plane) :
    MemLp (fun x ↦ halfSpaceGrad δ ν y x - (ball y δ).indicator (fun _ ↦ ν) x) 2
      (volume.restrict (halfSpaceOpen : Set Plane)) := by
  have heq : (fun x ↦ halfSpaceGrad δ ν y x - (ball y δ).indicator (fun _ ↦ ν) x) =
      fun x ↦ eshelbyPerturb δ ν y x + eshelbyPerturb δ (reflX₁ ν) (reflX₁ y) x +
        (ball (reflX₁ y) δ).indicator (fun _ ↦ reflX₁ ν) x := by
    ext x; simp only [halfSpaceGrad_def, eshelbyPerturb]; abel_nf
  rw [heq]
  exact (((memLp_eshelbyPerturb hδ ν y).add
    (memLp_eshelbyPerturb hδ (reflX₁ ν) (reflX₁ y))).add
    (memLp_indicator_ball (reflX₁ y) (reflX₁ ν) δ)).restrict _

private def halfSpacePerturbTot (δ : ℝ) (ν y x : Plane) : Plane :=
  eshelbyPerturb δ ν y x + eshelbyPerturb δ (reflX₁ ν) (reflX₁ y) x

private lemma halfSpacePerturbTot_eqOn_halfSpace {δ : ℝ} {y : Plane} (hy : δ ≤ y 0)
    (ν : Plane) {x : Plane} (hx : x ∈ (halfSpaceOpen : Set Plane)) :
    halfSpacePerturbTot δ ν y x =
      halfSpaceGrad δ ν y x - (ball y δ).indicator (fun _ ↦ ν) x := by
  have hnot : x ∉ ball (reflX₁ y) δ :=
    Set.disjoint_right.mp (disjoint_ball_reflX₁_halfSpaceOpen hy) hx
  simp only [halfSpacePerturbTot, halfSpaceGrad_def, eshelbyPerturb, indicator_of_notMem hnot,
    sub_zero]
  abel

private lemma halfSpacePerturbTot_reflX₁ (δ : ℝ) (ν y x : Plane) :
    halfSpacePerturbTot δ ν y (reflX₁ x) = reflX₁ (halfSpacePerturbTot δ ν y x) := by
  rw [halfSpacePerturbTot, halfSpacePerturbTot, map_add,
    ← eshelbyPerturb_reflX₁ δ (reflX₁ ν) (reflX₁ y) x, reflX₁_reflX₁, reflX₁_reflX₁,
    eshelbyPerturb_reflX₁, add_comm]

private lemma memLp_halfSpacePerturbTot {δ : ℝ} (hδ : 0 < δ) (ν y : Plane) :
    MemLp (halfSpacePerturbTot δ ν y) 2 volume :=
  (memLp_eshelbyPerturb hδ ν y).add (memLp_eshelbyPerturb hδ (reflX₁ ν) (reflX₁ y))

private lemma integral_inner_eshelbyPerturb_gradient_eq_zero {δ : ℝ} (hδ : 0 < δ)
    (ν y : Plane) (φ : 𝓓((⊤ : Opens Plane), ℝ)) :
    ∫ x, ⟪eshelbyPerturb δ ν y x, ∇ (φ : Plane → ℝ) x⟫_ℝ = 0 := by
  by_cases hν : ν = 0
  · subst hν; simp [eshelbyPerturb]
  · let u : Plane := ‖ν‖⁻¹ • ν
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hν)
    have hpert : ∀ x, eshelbyPerturb δ ν y x = ‖ν‖ • eshelbyPerturb δ u y x := fun x ↦ by
      rw [← eshelbyPerturb_smul]
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hν), one_smul]
    simp_rw [hpert, real_inner_smul_left, integral_const_mul]
    rw [show (fun x ↦ ⟪eshelbyPerturb δ u y x, ∇ (φ : Plane → ℝ) x⟫_ℝ) =
        fun x ↦ ⟪eshelbyGrad δ u (x - y) - (ball y δ).indicator (fun _ ↦ u) x,
          ∇ (φ : Plane → ℝ) x⟫_ℝ from rfl,
      integral_inner_eshelbyGrad_sub_indicator_gradient_shift_eq_zero hδ y u φ, mul_zero]

private lemma integral_inner_halfSpacePerturbTot_gradient_eq_zero {δ : ℝ} (hδ : 0 < δ)
    (ν y : Plane) (φ : 𝓓((⊤ : Opens Plane), ℝ)) :
    ∫ x, ⟪halfSpacePerturbTot δ ν y x, ∇ (φ : Plane → ℝ) x⟫_ℝ = 0 := by
  have hg : MemLp (∇ (φ : Plane → ℝ)) 2 volume := by
    have h := Lp.memLp (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ))
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    exact h.ae_eq (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ)
  simp_rw [halfSpacePerturbTot, inner_add_left]
  rw [integral_add (integrable_inner_of_memLp2 (memLp_eshelbyPerturb hδ ν y) hg)
      (integrable_inner_of_memLp2 (memLp_eshelbyPerturb hδ (reflX₁ ν) (reflX₁ y)) hg),
    integral_inner_eshelbyPerturb_gradient_eq_zero hδ ν y φ,
    integral_inner_eshelbyPerturb_gradient_eq_zero hδ (reflX₁ ν) (reflX₁ y) φ, add_zero]

private lemma volume_boundary_line_zero :
    (volume : Measure Plane) { x : Plane | x 0 = 0 } = 0 := by
  have hpre : { p : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp p).1 = 0 } =
      planeProdEquiv ⁻¹' { x : Plane | x 0 = 0 } := by
    ext p; simp [planeProdEquiv]
  have hm : MeasurableSet ({ x : Plane | x 0 = 0 } : Set Plane) := by
    change MeasurableSet ((fun x : Plane ↦ x 0) ⁻¹' {0})
    exact (PiLp.continuous_apply 2 _ 0).measurable (measurableSet_singleton 0)
  rw [← planeProdEquiv.measurePreserving.measure_preimage hm.nullMeasurableSet, ← hpre]
  exact MeasureTheory.Measure.addHaar_setOf_fst_eq (E := ℝ)
    (volume : Measure (WithLp 2 (ℝ × ℝ))) 0

private lemma setIntegral_even_reflX₁ {g : Plane → ℝ} (hg : Integrable g volume)
    (heven : ∀ x, g (reflX₁ x) = g x) :
    ∫ x, g x = 2 * ∫ x in (halfSpaceOpen : Set Plane), g x := by
  let H := (halfSpaceOpen : Set Plane)
  let Hneg : Set Plane := { x : Plane | x 0 < 0 }
  have hHneg_meas : MeasurableSet Hneg :=
    (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).measurableSet
  have hunion_ae : (H ∪ Hneg : Set Plane) =ᵐ[volume] univ := by
    rw [ae_eq_set]
    have hdiff2 : univ \ (H ∪ Hneg) = { x : Plane | x 0 = 0 } := by
      ext x
      simp only [H, Hneg, Set.mem_sdiff, Set.mem_univ, Set.mem_union, mem_halfSpaceOpen_iff,
        mem_ofPred_eq, not_or, not_lt, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
    rw [show (H ∪ Hneg) \ univ = ∅ by simp, hdiff2, measure_empty, volume_boundary_line_zero]
    exact ⟨rfl, rfl⟩
  have hdisj : Disjoint H Hneg := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact lt_asymm (mem_halfSpaceOpen_iff.mp hx1) hx2
  have hneg_eq : ∫ x in Hneg, g x = ∫ x in H, g x := by
    have hpre : Hneg = reflX₁ ⁻¹' H := by
      ext x
      simp only [H, Hneg, mem_preimage, mem_halfSpaceOpen_iff, mem_ofPred_eq, reflX₁_apply_zero]
      constructor <;> intro h <;> linarith
    rw [setIntegral_congr_fun hHneg_meas fun x _ ↦ (heven x).symm, hpre]
    exact reflX₁.measurePreserving.setIntegral_preimage_emb
      reflX₁.toHomeomorph.measurableEmbedding g H
  rw [← setIntegral_univ, ← setIntegral_congr_set hunion_ae,
    setIntegral_union hdisj hHneg_meas hg.integrableOn hg.integrableOn, hneg_eq, two_mul]

private lemma integral_inner_halfSpacePerturbTot_gradient_W1p {δ : ℝ} (hδ : 0 < δ)
    (ν y : Plane) (w : TauCeti.W1p (volume : Measure Plane) halfSpaceOpen 2) :
    ∫ x in (halfSpaceOpen : Set Plane),
      ⟪halfSpacePerturbTot δ ν y x, TauCeti.W1p.gradient w x⟫_ℝ = 0 := by
  let eAff : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] Plane := planeProdEquiv.toAffineIsometryEquiv
  have hUV : (TauCeti.normalHalfSpace (E := ℝ) 0 : Set (WithLp 2 (ℝ × ℝ))) =
      eAff ⁻¹' (halfSpaceOpen : Set Plane) := by
    ext p; exact (planeProdEquiv_mem_halfSpaceOpen_iff p).symm
  have hVU : ((⊤ : Opens Plane) : Set Plane) =
      eAff.symm ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × ℝ))) : Set (WithLp 2 (ℝ × ℝ))) := by
    ext x; simp
  let u := TauCeti.W1p.compAffineIsometryEquivL eAff hUV w
  let U := TauCeti.W1p.extendByReflectionL 0 u
  let W := TauCeti.W1p.compAffineIsometryEquivL eAff.symm hVU U
  have hF_lp : MemLp (halfSpacePerturbTot δ ν y) 2
      (volume.restrict ((⊤ : Opens Plane) : Set Plane)) :=
    (memLp_halfSpacePerturbTot hδ ν y).restrict _
  let FLp : Lp Plane 2 (volume.restrict ((⊤ : Opens Plane) : Set Plane)) := hF_lp.toLp _
  have hF_ae : (FLp : Plane → Plane) =ᵐ[volume] halfSpacePerturbTot δ ν y := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hF_lp.coeFn_toLp
  have hgrad_W_mem : MemLp (TauCeti.W1p.gradient W : Plane → Plane) 2 volume := by
    simpa [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (TauCeti.W1p.gradient W)
  have hint_FW : Integrable (fun x ↦ ⟪halfSpacePerturbTot δ ν y x,
      TauCeti.W1p.gradient W x⟫_ℝ) volume :=
    integrable_inner_of_memLp2 (memLp_halfSpacePerturbTot hδ ν y) hgrad_W_mem
  have hzero_W : ∫ x, ⟪halfSpacePerturbTot δ ν y x, TauCeti.W1p.gradient W x⟫_ℝ = 0 := by
    let Φ : TauCeti.W1p (volume : Measure Plane) ⊤ 2 →L[ℝ] ℝ :=
      ((innerSL ℝ).lpPairing (volume.restrict ((⊤ : Opens Plane) : Set Plane)) 2 2 FLp).comp
        TauCeti.W1p.gradientL
    have hΦ_eq : ∀ Z : TauCeti.W1p (volume : Measure Plane) ⊤ 2,
        Φ Z = ∫ x, ⟪halfSpacePerturbTot δ ν y x, TauCeti.W1p.gradient Z x⟫_ℝ := fun Z ↦ by
      simp only [Φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral,
        Opens.coe_top, Measure.restrict_univ]
      rw [TauCeti.W1p.gradientL_apply]
      exact integral_congr_ae (hF_ae.mono fun x hx ↦ by dsimp only; rw [hx]; rfl)
    have hsub : ∀ φ : 𝓓((⊤ : Opens Plane), ℝ),
        TauCeti.W1p.ofTestFunctionₗ (volume : Measure Plane) ⊤ 2 φ ∈
          LinearMap.ker (Φ : _ →ₗ[ℝ] ℝ) := fun φ ↦ by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hΦ_eq]
      have hga := TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ
      rw [integral_congr_ae (hga.mono fun x hx ↦ congrArg (⟪halfSpacePerturbTot δ ν y x, ·⟫_ℝ) hx)]
      exact integral_inner_halfSpacePerturbTot_gradient_eq_zero hδ ν y φ
    have hker : W ∈ LinearMap.ker (Φ : _ →ₗ[ℝ] ℝ) :=
      (Φ.isClosed_ker.closure_subset_iff.mpr (by rintro _ ⟨φ, rfl⟩; exact hsub φ))
        (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure Plane)) (p := 2)
          ENNReal.ofNat_ne_top W)
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hΦ_eq] at hker
    exact hker
  have hgrad_W_ae : (TauCeti.W1p.gradient W : Plane → Plane) =ᵐ[volume] fun x ↦
      (halfSpaceOpen : Set Plane).indicator (TauCeti.W1p.gradient w : Plane → Plane) x +
        reflX₁ ((halfSpaceOpen : Set Plane).indicator
          (TauCeti.W1p.gradient w : Plane → Plane) (reflX₁ x)) := by
    have h1 := TauCeti.W1p.gradient_compAffineIsometryEquivL_ae eAff.symm hVU U
    simp only [Opens.coe_top, Measure.restrict_univ] at h1
    have h2 := planeProdEquiv.symm.measurePreserving.quasiMeasurePreserving.ae
      (TauCeti.W1p.gradient_extendByReflectionL_ae 0 u)
    have h3 : (fun x : Plane ↦ planeProdEquiv
          ((TauCeti.normalHalfSpace (E := ℝ) 0 : Set _).indicator
            (TauCeti.W1p.gradient u : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ))
            (planeProdEquiv.symm x))) =ᵐ[volume]
        (halfSpaceOpen : Set Plane).indicator (TauCeti.W1p.gradient w : Plane → Plane) := by
      have hu := (ae_restrict_iff' (TauCeti.normalHalfSpace (E := ℝ) 0).isOpen.measurableSet).mp
        (show ∀ᵐ x ∂_, _ from TauCeti.W1p.gradient_compAffineIsometryEquivL_ae eAff hUV w)
      filter_upwards [planeProdEquiv.symm.measurePreserving.quasiMeasurePreserving.ae hu] with x hx
      by_cases hxH : x ∈ (halfSpaceOpen : Set Plane)
      · have hpH : planeProdEquiv.symm x ∈
            (TauCeti.normalHalfSpace (E := ℝ) 0 : Set (WithLp 2 (ℝ × ℝ))) := by
          simpa using (planeProdEquiv_mem_halfSpaceOpen_iff (planeProdEquiv.symm x)).mp
            (by simpa using hxH)
        rw [indicator_of_mem hpH, indicator_of_mem hxH, hx hpH]
        simp [eAff]
      · have hpH : planeProdEquiv.symm x ∉
            (TauCeti.normalHalfSpace (E := ℝ) 0 : Set (WithLp 2 (ℝ × ℝ))) := fun hm ↦
          hxH (by simpa using (planeProdEquiv_mem_halfSpaceOpen_iff (planeProdEquiv.symm x)).mpr hm)
        rw [indicator_of_notMem hpH, indicator_of_notMem hxH, map_zero]
    filter_upwards [h1, h2, h3, reflX₁.measurePreserving.quasiMeasurePreserving.ae h3]
      with x hx1 hx2 hx3 hx4
    have hsymm_refl : TauCeti.normalReflection ℝ 0 (planeProdEquiv.symm x) =
        planeProdEquiv.symm (reflX₁ x) := by
      apply planeProdEquiv.injective
      rw [planeProdEquiv_normalReflection_zero, planeProdEquiv.apply_symm_apply,
        planeProdEquiv.apply_symm_apply]
    have hlins : (eAff.symm.linearIsometryEquiv.symm : WithLp 2 (ℝ × ℝ) → Plane) =
        planeProdEquiv := rfl
    rw [hx1, hlins, show (eAff.symm x : WithLp 2 (ℝ × ℝ)) = planeProdEquiv.symm x from rfl, hx2,
      map_add, planeProdEquiv_normalLinearReflection, hsymm_refl]
    exact congrArg₂ (· + reflX₁ ·) hx3 hx4
  let gw : Plane → Plane := fun x ↦
    (halfSpaceOpen : Set Plane).indicator (TauCeti.W1p.gradient w : Plane → Plane) x
  let Gsym : Plane → Plane := fun x ↦ gw x + reflX₁ (gw (reflX₁ x))
  have hint_even : Integrable (fun x ↦ ⟪halfSpacePerturbTot δ ν y x, Gsym x⟫_ℝ) volume :=
    hint_FW.congr (hgrad_W_ae.mono fun x hx ↦ by simp only [Gsym, gw, hx])
  have heven : ∀ x, ⟪halfSpacePerturbTot δ ν y (reflX₁ x), Gsym (reflX₁ x)⟫_ℝ =
      ⟪halfSpacePerturbTot δ ν y x, Gsym x⟫_ℝ := fun x ↦ by
    rw [halfSpacePerturbTot_reflX₁, show Gsym (reflX₁ x) = reflX₁ (Gsym x) by
      dsimp only [Gsym]; rw [map_add, reflX₁_reflX₁, reflX₁_reflX₁, add_comm],
      reflX₁.inner_map_map]
  have hdouble := setIntegral_even_reflX₁ hint_even heven
  have hzero_sym : ∫ x, ⟪halfSpacePerturbTot δ ν y x, Gsym x⟫_ℝ = 0 := by
    rw [← hzero_W]
    exact integral_congr_ae (hgrad_W_ae.symm.mono fun x hx ↦ by simp only [Gsym, gw, hx])
  rw [hzero_sym] at hdouble
  have hhalf_zero : ∫ x in (halfSpaceOpen : Set Plane),
      ⟪halfSpacePerturbTot δ ν y x, Gsym x⟫_ℝ = 0 := by linarith
  rw [← hhalf_zero]
  refine setIntegral_congr_fun halfSpaceOpen.isOpen.measurableSet fun x hx ↦ ?_
  have hxneg : reflX₁ x ∉ (halfSpaceOpen : Set Plane) := by
    rw [mem_halfSpaceOpen_iff, reflX₁_apply_zero, not_lt]
    linarith [mem_halfSpaceOpen_iff.mp hx]
  dsimp only [Gsym, gw]
  rw [indicator_of_mem hx, indicator_of_notMem hxneg, map_zero, add_zero]

/-- **Weak Neumann boundary PDE for `halfSpaceDisp`**: for `0 < δ`, `δ ≤ y 0`, and every
whole-space test function `φ ∈ 𝓓(⊤, ℝ)`,
`∫ x in halfSpaceOpen, ⟪halfSpaceGrad δ ν y x - (ball y δ).indicator (fun _ ↦ ν) x, ∇ φ x⟫ = 0`.
-/
theorem weakNeumann_halfSpaceDisp {δ : ℝ} (hδ : 0 < δ) {y : Plane} (hy : δ ≤ y 0) (ν : Plane)
    (φ : 𝓓((⊤ : Opens Plane), ℝ)) :
    ∫ x in (halfSpaceOpen : Set Plane),
      ⟪halfSpaceGrad δ ν y x - (ball y δ).indicator (fun _ ↦ ν) x,
        ∇ (φ : Plane → ℝ) x⟫_ℝ = 0 := by
  let w := TauCeti.W1p.restrictL (le_top : halfSpaceOpen ≤ ⊤)
    (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have h0 := integral_inner_halfSpacePerturbTot_gradient_W1p hδ ν y w
  have hw_ae := (ae_restrict_iff' halfSpaceOpen.isOpen.measurableSet).mp
    (show ∀ᵐ x ∂_, _ from (TauCeti.W1p.gradient_restrictL_ae le_top _).trans
      ((TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ).filter_mono
        (ae_mono Measure.restrict_le_self)))
  rw [← h0]
  refine setIntegral_congr_ae halfSpaceOpen.isOpen.measurableSet ?_
  filter_upwards [hw_ae] with x hx hxg
  rw [halfSpacePerturbTot_eqOn_halfSpace hy ν hxg, hx hxg]

private lemma hasFDerivAt_norm_plane {x : Plane} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Plane ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hsqrt := (Real.hasDerivAt_sqrt (pow_pos (norm_pos_iff.mpr hx) 2).ne').comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have heq : (fun y : Plane ↦ ‖y‖) = fun y : Plane ↦ √(‖y‖ ^ 2) := by
    ext y; exact (Real.sqrt_sq (norm_nonneg y)).symm
  rw [heq]
  refine hsqrt.congr_fderiv ?_
  ext v
  simp only [Real.sqrt_sq (norm_nonneg x), smul_apply, innerSL_apply_apply, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul]
  field_simp [norm_ne_zero_iff.mpr hx]

private lemma contDiff_radialCutoff {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Plane ↦ Real.smoothTransition (2 - ‖x‖ / R)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hev : (fun y : Plane ↦ Real.smoothTransition (2 - ‖y‖ / R)) =ᶠ[𝓝 0] fun _ ↦ 1 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with y hy
      rw [mem_ball_zero_iff] at hy
      exact Real.smoothTransition.one_of_one_le (by
        have := (div_le_one hR).mpr hy.le; linarith)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact Real.smoothTransition.contDiffAt.comp x
      (contDiffAt_const.sub ((contDiffAt_norm ℝ hx).div_const R))

private lemma hasCompactSupport_radialCutoff {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (fun x : Plane ↦ Real.smoothTransition (2 - ‖x‖ / R)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (2 * R)) fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff, not_le] at hx
  exact Real.smoothTransition.zero_of_nonpos (by
    have := (lt_div_iff₀ hR).mpr hx; linarith)

private lemma norm_gradient_radialCutoff_le {R M₀ : ℝ} (hR : 0 < R)
    (hM₀ : ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ M₀) (x : Plane) :
    ‖∇ (fun y : Plane ↦ Real.smoothTransition (2 - ‖y‖ / R)) x‖ ≤ M₀ / R := by
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  by_cases hball : ‖x‖ < R
  · have hev : (fun y : Plane ↦ Real.smoothTransition (2 - ‖y‖ / R)) =ᶠ[𝓝 x] fun _ ↦ 1 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hball)] with y hy
      rw [mem_ball_zero_iff] at hy
      exact Real.smoothTransition.one_of_one_le (by
        have := (div_le_one hR).mpr hy.le; linarith)
    rw [hev.fderiv_eq, show (fun _ : Plane ↦ (1 : ℝ)) = Function.const Plane (1 : ℝ) from rfl,
      fderiv_const]
    simp only [Pi.zero_apply, norm_zero]
    positivity
  · have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hR (not_lt.mp hball)).ne'
    have hd_arg : HasFDerivAt (fun y : Plane ↦ 2 - ‖y‖ / R)
        (-(R⁻¹ • (‖x‖⁻¹ • innerSL ℝ x))) x := by
      have hdiv : HasFDerivAt (fun y : Plane ↦ ‖y‖ / R) (R⁻¹ • (‖x‖⁻¹ • innerSL ℝ x)) x := by
        simpa only [div_eq_mul_inv, mul_comm] using (hasFDerivAt_norm_plane hx_ne).const_mul R⁻¹
      exact hdiv.const_sub 2
    rw [hd_arg.smoothTransition.fderiv, norm_smul, norm_neg, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have hnorm_in : ‖‖x‖⁻¹ • innerSL ℝ x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm,
        show innerSL ℝ x = (InnerProductSpace.toDual ℝ Plane) x from rfl,
        LinearIsometryEquiv.norm_map, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
    rw [hnorm_in, mul_one, ← Real.norm_eq_abs, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hM₀ _) hR.le

private lemma eshelbyDisp_decay (δ : ℝ) (hδ : 0 < δ) (ν y x : Plane)
    (hx : 2 * (‖y‖ + δ) ≤ ‖x‖) : |eshelbyDisp δ ν (x - y)| ≤ (δ ^ 2 * ‖ν‖) / ‖x‖ := by
  have hy_nn : 0 ≤ ‖y‖ := norm_nonneg y
  have hxy_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y, norm_sub_rev x y]
  have hxy_not : ¬ ‖x - y‖ < δ := by linarith
  have hxy_pos : 0 < ‖x - y‖ := by linarith
  have hx_pos : 0 < ‖x‖ := by linarith
  rw [eshelbyDisp_def, eshelbyVec_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hxy_not),
    real_inner_smul_right, abs_mul, abs_of_nonneg (by positivity)]
  calc (δ ^ 2 / (2 * ‖x - y‖ ^ 2)) * |⟪ν, x - y⟫_ℝ|
      ≤ (δ ^ 2 / (2 * ‖x - y‖ ^ 2)) * (‖ν‖ * ‖x - y‖) := by
        gcongr; exact abs_real_inner_le_norm _ _
    _ = (δ ^ 2 * ‖ν‖) / (2 * ‖x - y‖) := by field_simp [hxy_pos.ne']
    _ ≤ (δ ^ 2 * ‖ν‖) / ‖x‖ := by gcongr; linarith

private lemma eshelbyPerturb_decay {δ : ℝ} (hδ : 0 < δ) (ν y x : Plane)
    (hx : 2 * (‖y‖ + δ) ≤ ‖x‖) :
    ‖eshelbyPerturb δ ν y x‖ ≤ (2 * δ ^ 2 * ‖ν‖) / ‖x‖ ^ 2 := by
  have hy_nn : 0 ≤ ‖y‖ := norm_nonneg y
  have hxy_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y, norm_sub_rev x y]
  have hnot_ball : x ∉ ball y δ := by rw [mem_ball, dist_eq_norm]; linarith
  have hnot_ball0 : x - y ∉ ball (0 : Plane) δ := by rw [mem_ball_zero_iff]; linarith
  have hx_pos : 0 < ‖x‖ := by linarith
  rw [eshelbyPerturb, indicator_of_notMem hnot_ball, sub_zero,
    norm_eshelbyGrad_notMem_ball hδ hnot_ball0]
  have hsq : ‖x‖ ^ 2 / 4 ≤ ‖x - y‖ ^ 2 := by
    nlinarith [norm_nonneg x, norm_nonneg (x - y)]
  have h2 : ‖x‖ ^ 2 / 2 ≤ 2 * ‖x - y‖ ^ 2 := by linarith
  rw [show δ ^ 2 / (2 * ‖x - y‖ ^ 2) * ‖ν‖ = (δ ^ 2 * ‖ν‖) / (2 * ‖x - y‖ ^ 2) by ring]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h2).trans_eq ?_
  field_simp [hx_pos.ne']

private lemma integral_inner_eq_zero_of_weakDivZero
    {F : Plane → Plane} (hFm : MemLp F 2 volume)
    (hF_div : ∀ φ : 𝓓((⊤ : Opens Plane), ℝ), ∫ x, ⟪F x, ∇ (φ : Plane → ℝ) x⟫_ℝ = 0)
    {R₁ C₁ : ℝ} (_hR₁ : 0 < R₁) (hC₁ : 0 ≤ C₁)
    (hF_dec : ∀ x : Plane, R₁ ≤ ‖x‖ → ‖F x‖ ≤ C₁ / ‖x‖ ^ 2)
    {v : Plane → ℝ} {G : Plane → Plane} (hvc : Continuous v)
    (hv_weak : TauCeti.HasWeakFDerivOn volume (⊤ : Opens Plane) v (fun x ↦ innerSL ℝ (G x)))
    (hGm : MemLp G 2 volume) {R₂ C₂ : ℝ} (_hR₂ : 0 < R₂) (hC₂ : 0 ≤ C₂)
    (hv_dec : ∀ x : Plane, R₂ ≤ ‖x‖ → |v x| ≤ C₂ / ‖x‖) :
    ∫ x : Plane, ⟪F x, G x⟫_ℝ = 0 := by
  obtain ⟨M₀, hM₀⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  let R₀ : ℝ := max 1 (max R₁ R₂)
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  let R : ℕ → ℝ := fun n ↦ R₀ + n
  have hR_ge : ∀ n : ℕ, max R₁ R₂ ≤ R n := fun n ↦
    (le_max_right 1 _).trans (by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hR_pos : ∀ n : ℕ, 0 < R n := fun n ↦ by
    dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let η : ℕ → Plane → ℝ := fun n x ↦ Real.smoothTransition (2 - ‖x‖ / R n)
  have hFm_top : MemLp F 2 (volume.restrict ((⊤ : Opens Plane) : Set Plane)) := hFm.restrict _
  let FLp : Lp Plane 2 (volume.restrict ((⊤ : Opens Plane) : Set Plane)) := hFm_top.toLp F
  have hstep : ∀ n : ℕ, (∫ x, η n x * ⟪F x, G x⟫_ℝ) + (∫ x, v x * ⟪F x, ∇ (η n) x⟫_ℝ) = 0 := by
    intro n
    have hη_cd : ContDiff ℝ (⊤ : ℕ∞) (η n) := contDiff_radialCutoff (hR_pos n)
    have hη_supp : HasCompactSupport (η n) := hasCompactSupport_radialCutoff (hR_pos n)
    have huv_mem : MemLp (fun x ↦ η n x • v x) 2
        (volume.restrict ((⊤ : Opens Plane) : Set Plane)) :=
      ((hη_cd.continuous.smul hvc).memLp_of_hasCompactSupport hη_supp.smul_right).restrict _
    have h2_mem_top : MemLp (fun x ↦ v x • ∇ (η n) x) 2 volume :=
      (hvc.smul (ContDiff.continuous_gradient hη_cd (by simp))).memLp_of_hasCompactSupport
        ((hη_supp.fderiv ℝ).mono (fun x hx h0 ↦ hx (by simp [gradient, h0])))
    have h1_mem_top : MemLp (fun x ↦ η n x • G x) 2 volume := by
      refine hGm.of_le_mul (c := 1) (hη_cd.continuous.aestronglyMeasurable.smul
        hGm.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.abs_le_one _)
    have hg_mem : MemLp (fun x ↦ η n x • G x + v x • ∇ (η n) x) 2
        (volume.restrict ((⊤ : Opens Plane) : Set Plane)) :=
      (h1_mem_top.add h2_mem_top).restrict _
    let uW1p : TauCeti.W1p (volume : Measure Plane) ⊤ 2 :=
      TauCeti.W1p.mk (huv_mem.toLp _) (hg_mem.toLp _)
        (((hv_weak.contDiff_smul_gradient hη_cd).congr_ae huv_mem.coeFn_toLp.symm).congr_ae_deriv
          (hg_mem.coeFn_toLp.mono fun x hx ↦ by simp [hx]))
    let Φ : TauCeti.W1p (volume : Measure Plane) ⊤ 2 →L[ℝ] ℝ :=
      ((innerSL ℝ).lpPairing (volume.restrict ((⊤ : Opens Plane) : Set Plane)) 2 2 FLp).comp
        TauCeti.W1p.gradientL
    have hFm_ae : (FLp : Plane → Plane) =ᵐ[volume] F := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hFm_top.coeFn_toLp
    have hΦ_eq : ∀ Z : TauCeti.W1p (volume : Measure Plane) ⊤ 2,
        Φ Z = ∫ x, ⟪F x, TauCeti.W1p.gradient Z x⟫_ℝ := fun Z ↦ by
      simp only [Φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral,
        Opens.coe_top, Measure.restrict_univ]
      rw [TauCeti.W1p.gradientL_apply]
      exact integral_congr_ae (hFm_ae.mono fun x hx ↦ by dsimp only; rw [hx]; rfl)
    have hsub : ∀ φ : 𝓓((⊤ : Opens Plane), ℝ),
        TauCeti.W1p.ofTestFunctionₗ (volume : Measure Plane) ⊤ 2 φ ∈
          LinearMap.ker (Φ : _ →ₗ[ℝ] ℝ) := fun φ ↦ by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hΦ_eq]
      have hga := TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ
      rw [integral_congr_ae (hga.mono fun x hx ↦ congrArg (⟪F x, ·⟫_ℝ) hx)]
      exact hF_div φ
    have hΦ_u : uW1p ∈ LinearMap.ker (Φ : _ →ₗ[ℝ] ℝ) :=
      (Φ.isClosed_ker.closure_subset_iff.mpr (by rintro _ ⟨φ, rfl⟩; exact hsub φ))
        (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure Plane)) (p := 2)
          ENNReal.ofNat_ne_top uW1p)
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hΦ_eq] at hΦ_u
    have hgrad_ae : (TauCeti.W1p.gradient uW1p : Plane → Plane) =ᵐ[volume]
        fun x ↦ η n x • G x + v x • ∇ (η n) x := by
      simpa [uW1p, Opens.coe_top, Measure.restrict_univ] using hg_mem.coeFn_toLp
    rw [integral_congr_ae (hgrad_ae.mono fun x hx ↦ congrArg (⟪F x, ·⟫_ℝ) hx)] at hΦ_u
    have hint1 : Integrable (fun x ↦ η n x * ⟪F x, G x⟫_ℝ) volume :=
      (integrable_inner_of_memLp2 hFm hGm).bdd_mul hη_cd.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact Real.smoothTransition.abs_le_one _)
    have hint2 : Integrable (fun x ↦ v x * ⟪F x, ∇ (η n) x⟫_ℝ) volume := by
      simpa [real_inner_smul_right] using integrable_inner_of_memLp2 hFm h2_mem_top
    have hsplit : (fun x ↦ ⟪F x, η n x • G x + v x • ∇ (η n) x⟫_ℝ) =
        fun x ↦ η n x * ⟪F x, G x⟫_ℝ + v x * ⟪F x, ∇ (η n) x⟫_ℝ := funext fun x ↦ by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [hsplit, integral_add hint1 hint2] at hΦ_u
    exact hΦ_u
  have hlim1 : Tendsto (fun n : ℕ ↦ ∫ x, η n x * ⟪F x, G x⟫_ℝ) atTop
      (𝓝 (∫ x, ⟪F x, G x⟫_ℝ)) := by
    have hFG : Integrable (fun x ↦ ⟪F x, G x⟫_ℝ) volume := integrable_inner_of_memLp2 hFm hGm
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖⟪F x, G x⟫_ℝ‖)
      (fun n ↦ (contDiff_radialCutoff (hR_pos n)).continuous.aestronglyMeasurable.mul
        hFG.aestronglyMeasurable) hFG.norm
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.abs_le_one _))
      (Eventually.of_forall fun x ↦ ?_)
    have h_ev : ∀ᶠ n : ℕ in atTop, ‖x‖ ≤ R n := by
      refine eventually_atTop.mpr ⟨Nat.ceil ‖x‖, fun n hn ↦ ?_⟩
      dsimp [R]
      linarith [Nat.le_ceil ‖x‖, (Nat.cast_le.mpr hn : (Nat.ceil ‖x‖ : ℝ) ≤ n)]
    refine tendsto_const_nhds.congr' (h_ev.mono fun n hn ↦ ?_)
    have : ‖x‖ / R n ≤ 1 := (div_le_one (hR_pos n)).mpr hn
    simp [η, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - ‖x‖ / R n)]
  have hlim2 : Tendsto (fun n : ℕ ↦ ∫ x, v x * ⟪F x, ∇ (η n) x⟫_ℝ) atTop (𝓝 0) := by
    let C_err : ℝ := 4 * (volume (ball (0 : Plane) 1)).toReal * (C₁ * C₂ * M₀)
    have hbound : ∀ n : ℕ, ‖∫ x, v x * ⟪F x, ∇ (η n) x⟫_ℝ‖ ≤ C_err / (R n) ^ 2 := by
      intro n
      have hsupp_sub : ∀ x ∉ closedBall (0 : Plane) (2 * R n),
          v x * ⟪F x, ∇ (η n) x⟫_ℝ = 0 := by
        intro x hx
        rw [mem_closedBall_zero_iff, not_le] at hx
        have hev : η n =ᶠ[𝓝 x] fun _ ↦ 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
          exact Real.smoothTransition.zero_of_nonpos
            (by have := (lt_div_iff₀ (hR_pos n)).mpr hy; linarith)
        rw [hev.gradient_eq, gradient_fun_const, inner_zero_right, mul_zero]
      have hpt : ∀ x ∈ closedBall (0 : Plane) (2 * R n),
          ‖v x * ⟪F x, ∇ (η n) x⟫_ℝ‖ ≤ (C₁ * C₂ * M₀) / (R n) ^ 4 := by
        intro x _
        by_cases hxR : ‖x‖ < R n
        · have hev : η n =ᶠ[𝓝 x] fun _ ↦ 1 := by
            filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hxR)] with y hy
            rw [mem_ball_zero_iff] at hy
            exact Real.smoothTransition.one_of_one_le (by
              have := (div_le_one (hR_pos n)).mpr hy.le; linarith)
          rw [hev.gradient_eq, gradient_fun_const, inner_zero_right, mul_zero, norm_zero]
          have := hR_pos n; positivity
        · have hgeR : R n ≤ ‖x‖ := not_lt.mp hxR
          have hF_le : ‖F x‖ ≤ C₁ / (R n) ^ 2 :=
            (hF_dec x (((le_max_left R₁ R₂).trans (hR_ge n)).trans hgeR)).trans
              (div_le_div_of_nonneg_left hC₁ (sq_pos_of_pos (hR_pos n)) (by nlinarith [hR_pos n]))
          have hv_le : |v x| ≤ C₂ / R n :=
            (hv_dec x (((le_max_right R₁ R₂).trans (hR_ge n)).trans hgeR)).trans
              (div_le_div_of_nonneg_left hC₂ (hR_pos n) hgeR)
          have hgrad_le : ‖∇ (η n) x‖ ≤ M₀ / R n :=
            norm_gradient_radialCutoff_le (hR_pos n) hM₀ x
          calc ‖v x * ⟪F x, ∇ (η n) x⟫_ℝ‖
              = |v x| * |⟪F x, ∇ (η n) x⟫_ℝ| := by rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ |v x| * (‖F x‖ * ‖∇ (η n) x‖) := by gcongr; exact abs_real_inner_le_norm _ _
            _ ≤ (C₂ / R n) * ((C₁ / (R n) ^ 2) * (M₀ / R n)) := by gcongr
            _ = (C₁ * C₂ * M₀) / (R n) ^ 4 := by field_simp
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_sub]
      refine (norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top hpt).trans ?_
      have hvol : (volume (closedBall (0 : Plane) (2 * R n))).toReal =
          4 * (R n) ^ 2 * (volume (ball (0 : Plane) 1)).toReal := by
        rw [Measure.addHaar_closedBall_eq_addHaar_ball,
          Measure.addHaar_ball_of_pos volume 0 (by positivity : 0 < 2 * R n),
          finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        ring
      rw [Measure.real, hvol]
      have hRn := hR_pos n
      rw [show (C₁ * C₂ * M₀) / (R n) ^ 4 * (4 * (R n) ^ 2 * (volume (ball (0 : Plane) 1)).toReal) =
          C_err / (R n) ^ 2 by dsimp [C_err]; field_simp [hRn.ne']]
    exact squeeze_zero_norm hbound (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)))
  have hzero_sum := hlim1.add hlim2
  rw [add_zero] at hzero_sum
  exact tendsto_nhds_unique (hzero_sum.congr' (Eventually.of_forall hstep)) tendsto_const_nhds

/-- Reduced elastic energy functional
`𝒥₀(1_{B_δ(y)} ν) = (μ / 2) ∫_{ℝ²₊} ‖∇w_{ν,y} - 1_{B_δ(y)} ν‖²` on the half-space. -/
@[expose] def halfSpaceJ0 (μ δ : ℝ) (y ν : Plane) : ℝ :=
  (μ / 2) * ∫ x in (halfSpaceOpen : Set Plane),
    ‖halfSpaceGrad δ ν y x - (ball y δ).indicator (fun _ ↦ ν) x‖ ^ 2

/-- Definitional expansion of `halfSpaceJ0`. -/
theorem halfSpaceJ0_def (μ δ : ℝ) (y ν : Plane) :
    halfSpaceJ0 μ δ y ν = (μ / 2) * ∫ x in (halfSpaceOpen : Set Plane),
      ‖halfSpaceGrad δ ν y x - (ball y δ).indicator (fun _ ↦ ν) x‖ ^ 2 :=
  rfl

private lemma halfSpace_orth_grad {δ : ℝ} (hδ : 0 < δ) {y : Plane} (_hy : δ ≤ y 0) (ν : Plane) :
    ∫ x in (halfSpaceOpen : Set Plane),
      ⟪halfSpacePerturbTot δ ν y x, halfSpaceGrad δ ν y x⟫_ℝ = 0 := by
  have hgrad_mem : MemLp (halfSpaceGrad δ ν y) 2 volume := by
    have heq : halfSpaceGrad δ ν y = fun x ↦ halfSpacePerturbTot δ ν y x +
        (ball y δ).indicator (fun _ ↦ ν) x +
        (ball (reflX₁ y) δ).indicator (fun _ ↦ reflX₁ ν) x := by
      ext x; simp only [halfSpaceGrad_def, halfSpacePerturbTot, eshelbyPerturb]; abel_nf
    rw [heq]
    exact ((memLp_halfSpacePerturbTot hδ ν y).add (memLp_indicator_ball y ν δ)).add
      (memLp_indicator_ball (reflX₁ y) (reflX₁ ν) δ)
  have hvc : Continuous (halfSpaceDisp δ ν y) :=
    continuousOn_univ.mp
      (((locallyLipschitzOn_eshelbyDisp hδ.le ν).continuousOn.comp
        (continuous_id.sub continuous_const).continuousOn (mapsTo_univ _ _)).add
        ((locallyLipschitzOn_eshelbyDisp hδ.le (reflX₁ ν)).continuousOn.comp
          (continuous_id.sub continuous_const).continuousOn (mapsTo_univ _ _)))
  have hv_weak : TauCeti.HasWeakFDerivOn volume (⊤ : Opens Plane) (halfSpaceDisp δ ν y)
      (fun x ↦ innerSL ℝ (halfSpaceGrad δ ν y x)) := by
    refine ((hasWeakFDerivOn_eshelbyDisp_shift hδ.le ν y).add
      (hasWeakFDerivOn_eshelbyDisp_shift hδ.le (reflX₁ ν) (reflX₁ y))).congr_ae_deriv
      (Eventually.of_forall fun x ↦ ?_)
    ext v; simp [halfSpaceGrad_def]
  have hR₁_pos : 0 < 2 * (‖y‖ + δ) := by linarith [norm_nonneg y]
  have hF_dec : ∀ x : Plane, 2 * (‖y‖ + δ) ≤ ‖x‖ →
      ‖halfSpacePerturbTot δ ν y x‖ ≤ (4 * δ ^ 2 * ‖ν‖) / ‖x‖ ^ 2 := fun x hx ↦ by
    have h1 := eshelbyPerturb_decay hδ ν y x hx
    have h2 := eshelbyPerturb_decay hδ (reflX₁ ν) (reflX₁ y) x (by simpa [reflX₁.norm_map] using hx)
    rw [reflX₁.norm_map] at h2
    calc ‖halfSpacePerturbTot δ ν y x‖
        ≤ ‖eshelbyPerturb δ ν y x‖ + ‖eshelbyPerturb δ (reflX₁ ν) (reflX₁ y) x‖ :=
          norm_add_le _ _
      _ ≤ (2 * δ ^ 2 * ‖ν‖) / ‖x‖ ^ 2 + (2 * δ ^ 2 * ‖ν‖) / ‖x‖ ^ 2 := add_le_add h1 h2
      _ = (4 * δ ^ 2 * ‖ν‖) / ‖x‖ ^ 2 := by ring
  have hv_dec : ∀ x : Plane, 2 * (‖y‖ + δ) ≤ ‖x‖ →
      |halfSpaceDisp δ ν y x| ≤ (2 * δ ^ 2 * ‖ν‖) / ‖x‖ := fun x hx ↦ by
    have h1 := eshelbyDisp_decay δ hδ ν y x hx
    have h2 := eshelbyDisp_decay δ hδ (reflX₁ ν) (reflX₁ y) x (by simpa [reflX₁.norm_map] using hx)
    rw [reflX₁.norm_map] at h2
    calc |halfSpaceDisp δ ν y x|
        ≤ |eshelbyDisp δ ν (x - y)| + |eshelbyDisp δ (reflX₁ ν) (x - reflX₁ y)| := abs_add_le _ _
      _ ≤ (δ ^ 2 * ‖ν‖) / ‖x‖ + (δ ^ 2 * ‖ν‖) / ‖x‖ := add_le_add h1 h2
      _ = (2 * δ ^ 2 * ‖ν‖) / ‖x‖ := by ring
  have hfull := integral_inner_eq_zero_of_weakDivZero (memLp_halfSpacePerturbTot hδ ν y)
    (integral_inner_halfSpacePerturbTot_gradient_eq_zero hδ ν y) hR₁_pos (by positivity)
    hF_dec hvc hv_weak hgrad_mem hR₁_pos (by positivity) hv_dec
  have h2 := setIntegral_even_reflX₁
    (integrable_inner_of_memLp2 (memLp_halfSpacePerturbTot hδ ν y) hgrad_mem) fun x ↦ by
      rw [halfSpacePerturbTot_reflX₁, halfSpaceGrad_reflX₁, reflX₁.inner_map_map]
  rw [hfull] at h2
  linarith

/-- **Variational minimality**: for `0 ≤ μ`, `0 < δ`, `δ ≤ y 0`, and any `w ∈ W^{1,2}(ℝ²₊)`,
`halfSpaceJ0 μ δ y ν ≤ (μ / 2) * ‖W1p.gradient w - ballIncHalfSpace y ν 1 δ‖ ^ 2`. -/
theorem halfSpaceJ0_le_energy {μ δ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ) {y : Plane} (hy : δ ≤ y 0)
    (ν : Plane) (w : TauCeti.W1p (volume : Measure Plane) halfSpaceOpen 2) :
    halfSpaceJ0 μ δ y ν ≤
      (μ / 2) * ‖TauCeti.W1p.gradient w - ballIncHalfSpace y ν 1 δ‖ ^ 2 := by
  have hF_mem : MemLp (fun x ↦ halfSpaceGrad δ ν y x - (ball y δ).indicator (fun _ ↦ ν) x) 2
      (volume.restrict (halfSpaceOpen : Set Plane)) := memLp_halfSpaceGrad_sub_indicator hδ ν y
  let FLp : HalfSpacePlasticity := hF_mem.toLp _
  have hJ0_norm : ∫ x in (halfSpaceOpen : Set Plane),
      ‖halfSpaceGrad δ ν y x - (ball y δ).indicator (fun _ ↦ ν) x‖ ^ 2 = ‖FLp‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq FLp]
    refine setIntegral_congr_ae halfSpaceOpen.isOpen.measurableSet ?_
    have hcoe := (ae_restrict_iff' halfSpaceOpen.isOpen.measurableSet).mp
      (show ∀ᵐ x ∂_, _ from hF_mem.coeFn_toLp)
    filter_upwards [hcoe] with x hx hmem
    rw [hx hmem]
  have horth_w : ⟪FLp, TauCeti.W1p.gradient w⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have h1 : ∀ᵐ x ∂(volume.restrict (halfSpaceOpen : Set Plane)),
        ⟪FLp x, TauCeti.W1p.gradient w x⟫_ℝ =
          ⟪halfSpacePerturbTot δ ν y x, TauCeti.W1p.gradient w x⟫_ℝ := by
      filter_upwards [hF_mem.coeFn_toLp, ae_restrict_mem halfSpaceOpen.isOpen.measurableSet]
        with x hx hxg
      rw [hx, halfSpacePerturbTot_eqOn_halfSpace hy ν hxg]
    have h2 : ∫ x in (halfSpaceOpen : Set Plane), ⟪FLp x, TauCeti.W1p.gradient w x⟫_ℝ =
        ∫ x in (halfSpaceOpen : Set Plane),
          ⟪halfSpacePerturbTot δ ν y x, TauCeti.W1p.gradient w x⟫_ℝ :=
      integral_congr_ae h1
    rw [h2]
    exact integral_inner_halfSpacePerturbTot_gradient_W1p hδ ν y w
  have hgrad_half_mem : MemLp (halfSpaceGrad δ ν y) 2
      (volume.restrict (halfSpaceOpen : Set Plane)) := by
    have heq : halfSpaceGrad δ ν y = (fun x ↦ halfSpaceGrad δ ν y x -
        (ball y δ).indicator (fun _ ↦ ν) x) + (ball y δ).indicator (fun _ ↦ ν) := by
      ext x; simp
    rw [heq]
    exact hF_mem.add ((memLp_indicator_ball y ν δ).restrict _)
  let GLp : HalfSpacePlasticity := hgrad_half_mem.toLp _
  have hGLp_eq : GLp = FLp + ballIncHalfSpace y ν 1 δ := by
    apply Lp.ext
    rw [ballIncHalfSpace_def]
    have h4_ae : ((indicatorConstLp 2 (measurableSet_ball (x := y) (ε := δ))
        (measure_restrict_halfSpaceOpen_ball_ne_top y δ) ((1 : ℝ) • ν) :
          HalfSpacePlasticity) : Plane → Plane) =ᵐ[volume.restrict (halfSpaceOpen : Set Plane)]
        (ball y δ).indicator (fun _ ↦ (1 : ℝ) • ν) := indicatorConstLp_coeFn
    filter_upwards [hgrad_half_mem.coeFn_toLp,
      Lp.coeFn_add FLp (indicatorConstLp 2 (measurableSet_ball (x := y) (ε := δ))
        (measure_restrict_halfSpaceOpen_ball_ne_top y δ) ((1 : ℝ) • ν)),
      hF_mem.coeFn_toLp, h4_ae] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, one_smul]
    abel
  have horth_G : ⟪FLp, GLp⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have h1 : ∀ᵐ x ∂(volume.restrict (halfSpaceOpen : Set Plane)),
        ⟪FLp x, GLp x⟫_ℝ = ⟪halfSpacePerturbTot δ ν y x, halfSpaceGrad δ ν y x⟫_ℝ := by
      filter_upwards [hgrad_half_mem.coeFn_toLp, hF_mem.coeFn_toLp,
        ae_restrict_mem halfSpaceOpen.isOpen.measurableSet] with x hg hf hxg
      rw [hg, hf, halfSpacePerturbTot_eqOn_halfSpace hy ν hxg]
    have h2 : ∫ x in (halfSpaceOpen : Set Plane), ⟪FLp x, GLp x⟫_ℝ =
        ∫ x in (halfSpaceOpen : Set Plane),
          ⟪halfSpacePerturbTot δ ν y x, halfSpaceGrad δ ν y x⟫_ℝ :=
      integral_congr_ae h1
    rw [h2]
    exact halfSpace_orth_grad hδ hy ν
  let D : HalfSpacePlasticity := TauCeti.W1p.gradient w - GLp
  have horth_D : ⟪FLp, D⟫_ℝ = 0 := by simp only [D, inner_sub_right, horth_w, horth_G, sub_self]
  have hnorm_ge : ‖FLp‖ ^ 2 ≤ ‖TauCeti.W1p.gradient w - ballIncHalfSpace y ν 1 δ‖ ^ 2 := by
    rw [show TauCeti.W1p.gradient w - ballIncHalfSpace y ν 1 δ = FLp + D by
      simp only [D, hGLp_eq]; abel, norm_add_sq_real, horth_D, mul_zero, add_zero]
    linarith [sq_nonneg ‖D‖]
  rw [halfSpaceJ0_def, hJ0_norm]
  exact mul_le_mul_of_nonneg_left hnorm_ge (by positivity)

private lemma setIntegral_ball_eq_of_harmonicOnNhd_ball_plane {u : Plane → ℝ}
    {y : Plane} {δ : ℝ} (hδ : 0 < δ) (hu : HarmonicOnNhd u (ball y δ))
    (hi : IntegrableOn u (ball y δ) volume) :
    ∫ x in ball y δ, u x = (volume (ball (0 : Plane) δ)).toReal * u y := by
  let r : ℕ → ℝ := fun n ↦ δ * (1 - 1 / ((n : ℝ) + 2))
  have hr_lt : ∀ n : ℕ, r n < δ := fun n ↦ by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  have hr_mono : Monotone r := fun m n hmn ↦ mul_le_mul_of_nonneg_left
    (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) 1) hδ.le
  have hUnion : (⋃ n : ℕ, ball y (r n)) = ball y δ := by
    refine Subset.antisymm (iUnion_subset fun n ↦ ball_subset_ball (hr_lt n).le) fun x hx ↦ ?_
    rw [mem_ball] at hx
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hx) hδ)
    refine mem_iUnion.mpr ⟨N, mem_ball.mpr ?_⟩
    have hle : 1 / ((N : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hmul := (lt_div_iff₀ hδ).mp (lt_of_le_of_lt hle hN)
    nlinarith
  have hmean : ∀ n : ℕ, ∫ x in ball y (r n), u x = volume.real (ball y (r n)) * u y := fun n ↦
    (hu.mono (closedBall_subset_ball (hr_lt n))).setIntegral_ball_eq
  have hlhs : Tendsto (fun n : ℕ ↦ ∫ x in ball y (r n), u x) atTop (𝓝 (∫ x in ball y δ, u x)) := by
    simp_rw [← integral_indicator measurableSet_ball]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖(ball y δ).indicator u x‖)
      (fun n ↦ ((hi.mono_set (ball_subset_ball (hr_lt n).le)).integrable_indicator
        measurableSet_ball).aestronglyMeasurable)
      (hi.integrable_indicator measurableSet_ball).norm
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · by_cases hxn : x ∈ ball y (r n)
      · simp [hxn, ball_subset_ball (hr_lt n).le hxn]
      · simp [hxn]
    · by_cases hxδ : x ∈ ball y δ
      · obtain ⟨N, hN⟩ := mem_iUnion.mp (hUnion.symm ▸ hxδ)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
        simp [ball_subset_ball (hr_mono hn) hN, hxδ]
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
        simp [show x ∉ ball y (r n) from fun h ↦ hxδ (ball_subset_ball (hr_lt n).le h), hxδ]
  have hmeas_tend : Tendsto (fun n : ℕ ↦ volume (ball y (r n))) atTop (𝓝 (volume (ball y δ))) := by
    rw [← hUnion]
    exact tendsto_measure_iUnion_atTop fun m n hmn ↦ ball_subset_ball (hr_mono hmn)
  have hrhs : Tendsto (fun n : ℕ ↦ volume.real (ball y (r n)) * u y) atTop
      (𝓝 ((volume (ball (0 : Plane) δ)).toReal * u y)) := by
    rw [← Measure.addHaar_ball_center volume y δ]
    exact ((ENNReal.tendsto_toReal measure_ball_lt_top.ne).comp hmeas_tend).mul_const (u y)
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (hmean n).symm)

/-- **Exact repaired `J₀` formula**: for `0 < δ`, `δ ≤ y 0`, and unit `ν`,
`halfSpaceJ0 μ δ y ν = (μ / 2) * (volume (ball 0 δ)).toReal * (1 / 2 - δ ^ 2 / (8 * (y 0) ^ 2))`.
-/
theorem halfSpaceJ0_eq (μ : ℝ) {δ : ℝ} (hδ : 0 < δ) {y : Plane} (hy : δ ≤ y 0)
    {ν : Plane} (hν : ‖ν‖ = 1) :
    halfSpaceJ0 μ δ y ν =
      (μ / 2) * (volume (ball (0 : Plane) δ)).toReal * (1 / 2 - δ ^ 2 / (8 * (y 0) ^ 2)) := by
  have hν_refl : ‖reflX₁ ν‖ = 1 := by simpa [reflX₁.norm_map] using hν
  have hF1 := memLp_and_integral_norm_eshelbyGrad_sub_indicator_sq hδ y hν
  have hF2 := memLp_and_integral_norm_eshelbyGrad_sub_indicator_sq hδ (reflX₁ y) hν_refl
  have hhalf_eq : ∫ x in (halfSpaceOpen : Set Plane),
        ‖halfSpaceGrad δ ν y x - (ball y δ).indicator (fun _ ↦ ν) x‖ ^ 2 =
      (1 / 2 : ℝ) * ∫ x : Plane, ‖halfSpacePerturbTot δ ν y x‖ ^ 2 := by
    have hcongr_half : ∫ x in (halfSpaceOpen : Set Plane),
          ‖halfSpaceGrad δ ν y x - (ball y δ).indicator (fun _ ↦ ν) x‖ ^ 2 =
        ∫ x in (halfSpaceOpen : Set Plane), ‖halfSpacePerturbTot δ ν y x‖ ^ 2 :=
      setIntegral_congr_fun halfSpaceOpen.isOpen.measurableSet fun x hx ↦ by
        rw [halfSpacePerturbTot_eqOn_halfSpace hy ν hx]
    have hint_tot : Integrable (fun x : Plane ↦ ‖halfSpacePerturbTot δ ν y x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (memLp_halfSpacePerturbTot hδ ν y).aestronglyMeasurable).mp
        (memLp_halfSpacePerturbTot hδ ν y)
    rw [hcongr_half, setIntegral_even_reflX₁ hint_tot fun x ↦ by
      rw [halfSpacePerturbTot_reflX₁, reflX₁.norm_map]]
    ring
  have hcross1 : ∫ x : Plane,
      ⟪eshelbyPerturb δ ν y x, eshelbyGrad δ (reflX₁ ν) (x - reflX₁ y)⟫_ℝ = 0 := by
    have hG_mem : MemLp (fun x : Plane ↦ eshelbyGrad δ (reflX₁ ν) (x - reflX₁ y)) 2 volume := by
      have heq : (fun x : Plane ↦ eshelbyGrad δ (reflX₁ ν) (x - reflX₁ y)) =
          fun x ↦ eshelbyPerturb δ (reflX₁ ν) (reflX₁ y) x +
            (ball (reflX₁ y) δ).indicator (fun _ ↦ reflX₁ ν) x := by
        ext x; simp [eshelbyPerturb]
      rw [heq]
      exact (memLp_eshelbyPerturb hδ (reflX₁ ν) (reflX₁ y)).add
        (memLp_indicator_ball (reflX₁ y) (reflX₁ ν) δ)
    have hvc : Continuous (fun x : Plane ↦ eshelbyDisp δ (reflX₁ ν) (x - reflX₁ y)) :=
      continuousOn_univ.mp
        ((locallyLipschitzOn_eshelbyDisp hδ.le (reflX₁ ν)).continuousOn.comp
          (continuous_id.sub continuous_const).continuousOn (mapsTo_univ _ _))
    have hR_pos : 0 < 2 * (‖y‖ + δ) := by linarith [norm_nonneg y]
    refine integral_inner_eq_zero_of_weakDivZero (memLp_eshelbyPerturb hδ ν y)
      (integral_inner_eshelbyPerturb_gradient_eq_zero hδ ν y) hR_pos (by positivity)
      (eshelbyPerturb_decay hδ ν y) hvc
      (hasWeakFDerivOn_eshelbyDisp_shift hδ.le (reflX₁ ν) (reflX₁ y)) hG_mem
      (by simpa [reflX₁.norm_map] using hR_pos) (by positivity)
      (eshelbyDisp_decay δ hδ (reflX₁ ν) (reflX₁ y))
  have hball_int : ∫ x in ball (reflX₁ y) δ, ⟪eshelbyPerturb δ ν y x, reflX₁ ν⟫_ℝ =
      (volume (ball (0 : Plane) δ)).toReal * (δ ^ 2 / (8 * (y 0) ^ 2)) := by
    have hdisj_balls : Disjoint (ball (reflX₁ y) δ) (ball y δ) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have h1 := ball_reflX₁_subset_neg_halfSpace hy hx1
      have h2 := ball_subset_halfSpaceOpen_of_le hy hx2
      rw [mem_halfSpaceOpen_iff] at h2
      change x 0 < 0 at h1; linarith
    have heq_on : ∀ x ∈ ball (reflX₁ y) δ,
        ⟪eshelbyPerturb δ ν y x, reflX₁ ν⟫_ℝ =
          ⟪eshelbyGrad δ ν (x - y), reflX₁ ν⟫_ℝ := fun x hx ↦ by
      rw [eshelbyPerturb, indicator_of_notMem (Set.disjoint_left.mp hdisj_balls hx), sub_zero]
    have hgt_ball : ∀ x ∈ ball (reflX₁ y) δ, δ < ‖x - y‖ := by
      intro x hx
      rw [mem_ball, dist_eq_norm] at hx
      have hdist : 2 * δ ≤ ‖y - reflX₁ y‖ := by
        have h0 : y 0 - reflX₁ y 0 = 2 * y 0 := by simp; ring
        have hle : |y 0 - reflX₁ y 0| ≤ ‖y - reflX₁ y‖ := by
          simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y - reflX₁ y) 0
        rw [h0, abs_of_nonneg (by linarith)] at hle; linarith
      have htri : ‖y - reflX₁ y‖ ≤ ‖x - reflX₁ y‖ + ‖x - y‖ := by
        have : y - reflX₁ y = (x - reflX₁ y) - (x - y) := by abel
        rw [this]; exact norm_sub_le _ _
      linarith
    have hharm_disp : HarmonicOnNhd (fun x : Plane ↦ eshelbyDisp δ ν (x - y))
        (ball (reflX₁ y) δ) := fun x hx ↦ by
      have hx_out : x - y ∈ (closedBall (0 : Plane) δ)ᶜ := by
        simpa [mem_closedBall_zero_iff] using hgt_ball x hx
      exact (TauCeti.harmonicAt_comp_add_right_iff (f := eshelbyDisp δ ν) (x := x)
        (a := -y)).mpr (by simpa [sub_eq_add_neg] using
          harmonicOnNhd_eshelbyDisp_compl_closedBall hδ.le ν (x - y) hx_out)
    have hharm_grad : HarmonicOnNhd (fun x : Plane ↦ ⟪eshelbyGrad δ ν (x - y), reflX₁ ν⟫_ℝ)
        (ball (reflX₁ y) δ) := by
      have hfderiv_eq : ∀ x ∈ ball (reflX₁ y) δ,
          fderiv ℝ (fun z : Plane ↦ eshelbyDisp δ ν (z - y)) x (reflX₁ ν) =
            ⟪eshelbyGrad δ ν (x - y), reflX₁ ν⟫_ℝ := fun x hx ↦ by
        have h1 := hasFDerivAt_eshelbyDisp_compl_closedBall hδ.le ν
          (by simpa [mem_closedBall_zero_iff] using hgt_ball x hx)
        have hsub_d : HasFDerivAt (fun z : Plane ↦ z - y)
            (ContinuousLinearMap.id ℝ Plane) x :=
          (hasFDerivAt_id x).sub_const y
        have hd : HasFDerivAt (fun z : Plane ↦ eshelbyDisp δ ν (z - y))
            (innerSL ℝ (eshelbyGrad δ ν (x - y))) x := by
          have hc := h1.comp x hsub_d
          rw [ContinuousLinearMap.comp_id] at hc
          exact hc
        rw [hd.fderiv, innerSL_apply_apply]
      intro x hx
      refine (harmonicAt_congr_nhds ?_).mpr (hharm_disp.fderiv_apply (reflX₁ ν) x hx)
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      exact (hfderiv_eq z hz).symm
    have hint_ball : IntegrableOn (fun x : Plane ↦ ⟪eshelbyGrad δ ν (x - y), reflX₁ ν⟫_ℝ)
        (ball (reflX₁ y) δ) volume := by
      have hsub := (((memLp_eshelbyPerturb hδ ν y).restrict _).integrableOn_of_subset
        one_le_two (ball_subset_closedBall : ball (reflX₁ y) δ ⊆ closedBall (reflX₁ y) δ)
        measure_ball_lt_top.ne).inner_const (𝕜 := ℝ) (reflX₁ ν)
      exact hsub.congr (ae_restrict_of_forall_mem measurableSet_ball heq_on)
    have hcenter : ⟪eshelbyGrad δ ν (reflX₁ y - y), reflX₁ ν⟫_ℝ = δ ^ 2 / (8 * (y 0) ^ 2) := by
      have hdiff : reflX₁ y - y = (-2 * y 0) • e₁ := by
        ext i; fin_cases i
        · simp; ring
        · simp
      have hnorm : ‖reflX₁ y - y‖ = 2 * y 0 := by
        rw [hdiff, norm_smul, norm_e₁, mul_one, Real.norm_eq_abs,
          show (-2 * y 0 : ℝ) = -(2 * y 0) by ring, abs_neg, abs_of_nonneg (by linarith)]
      have hnot : reflX₁ y - y ∉ ball (0 : Plane) δ := by
        rw [mem_ball_zero_iff, hnorm, not_lt]; linarith
      rw [eshelbyGrad_notMem_ball hnot]
      have hy0_ne : y 0 ≠ 0 := by linarith
      have hvec : ‖reflX₁ y - y‖ ^ 2 • ν - (2 * ⟪ν, reflX₁ y - y⟫_ℝ) • (reflX₁ y - y) =
          (4 * (y 0) ^ 2) • reflX₁ ν := by
        rw [hnorm, hdiff, inner_smul_right, inner_e₁_right]
        ext i; fin_cases i
        · simp only [Fin.isValue, Fin.zero_eta, PiLp.sub_apply, PiLp.smul_apply, e₁_apply_zero,
            smul_eq_mul, mul_one, reflX₁_apply_zero]; ring
        · simp only [Fin.isValue, Fin.reduceFinMk, PiLp.sub_apply, PiLp.smul_apply, e₁_apply_one,
            smul_eq_mul, mul_zero, sub_zero, reflX₁_apply_one]; ring
      rw [hvec, hnorm, smul_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_refl,
        one_pow, mul_one]
      field_simp [hy0_ne]
      ring
    rw [setIntegral_congr_fun measurableSet_ball heq_on,
      setIntegral_ball_eq_of_harmonicOnNhd_ball_plane hδ hharm_grad hint_ball, hcenter]
  have hcross : ∫ x : Plane, ⟪eshelbyPerturb δ ν y x, eshelbyPerturb δ (reflX₁ ν) (reflX₁ y) x⟫_ℝ =
      -((volume (ball (0 : Plane) δ)).toReal * (δ ^ 2 / (8 * (y 0) ^ 2))) := by
    have hsplit : (fun x : Plane ↦ ⟪eshelbyPerturb δ ν y x,
          eshelbyPerturb δ (reflX₁ ν) (reflX₁ y) x⟫_ℝ) =
        fun x ↦ ⟪eshelbyPerturb δ ν y x, eshelbyGrad δ (reflX₁ ν) (x - reflX₁ y)⟫_ℝ -
          ⟪eshelbyPerturb δ ν y x, (ball (reflX₁ y) δ).indicator (fun _ ↦ reflX₁ ν) x⟫_ℝ := by
      ext x; simp only [eshelbyPerturb, inner_sub_right]
    have hi1 : Integrable (fun x : Plane ↦
        ⟪eshelbyPerturb δ ν y x, eshelbyGrad δ (reflX₁ ν) (x - reflX₁ y)⟫_ℝ) volume := by
      have heq : (fun x : Plane ↦ eshelbyGrad δ (reflX₁ ν) (x - reflX₁ y)) =
          fun x ↦ eshelbyPerturb δ (reflX₁ ν) (reflX₁ y) x +
            (ball (reflX₁ y) δ).indicator (fun _ ↦ reflX₁ ν) x := by
        ext x; simp [eshelbyPerturb]
      exact integrable_inner_of_memLp2 (memLp_eshelbyPerturb hδ ν y) (heq ▸
        (memLp_eshelbyPerturb hδ (reflX₁ ν) (reflX₁ y)).add
          (memLp_indicator_ball (reflX₁ y) (reflX₁ ν) δ))
    have hi2 : Integrable (fun x : Plane ↦
        ⟪eshelbyPerturb δ ν y x, (ball (reflX₁ y) δ).indicator (fun _ ↦ reflX₁ ν) x⟫_ℝ) volume :=
      integrable_inner_of_memLp2 (memLp_eshelbyPerturb hδ ν y)
        (memLp_indicator_ball (reflX₁ y) (reflX₁ ν) δ)
    have hind : ∫ x : Plane, ⟪eshelbyPerturb δ ν y x,
          (ball (reflX₁ y) δ).indicator (fun _ ↦ reflX₁ ν) x⟫_ℝ =
        ∫ x in ball (reflX₁ y) δ, ⟪eshelbyPerturb δ ν y x, reflX₁ ν⟫_ℝ := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ ball (reflX₁ y) δ
      · simp [hx]
      · simp [hx]
    rw [hsplit, integral_sub hi1 hi2, hcross1, hind, hball_int, zero_sub]
  have hnorm_tot : ∫ x : Plane, ‖halfSpacePerturbTot δ ν y x‖ ^ 2 =
      (volume (ball (0 : Plane) δ)).toReal * (1 - δ ^ 2 / (4 * (y 0) ^ 2)) := by
    have hsq : ∀ x : Plane, ‖halfSpacePerturbTot δ ν y x‖ ^ 2 =
        ‖eshelbyPerturb δ ν y x‖ ^ 2 + ‖eshelbyPerturb δ (reflX₁ ν) (reflX₁ y) x‖ ^ 2 +
          2 * ⟪eshelbyPerturb δ ν y x, eshelbyPerturb δ (reflX₁ ν) (reflX₁ y) x⟫_ℝ := fun x ↦ by
      rw [halfSpacePerturbTot, norm_add_sq_real]; ring
    have hi1 : Integrable (fun x : Plane ↦ ‖eshelbyPerturb δ ν y x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hF1.1.aestronglyMeasurable).mp hF1.1
    have hi2 : Integrable (fun x : Plane ↦
        ‖eshelbyPerturb δ (reflX₁ ν) (reflX₁ y) x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hF2.1.aestronglyMeasurable).mp hF2.1
    have hi12 : Integrable (fun x : Plane ↦
        ‖eshelbyPerturb δ ν y x‖ ^ 2 + ‖eshelbyPerturb δ (reflX₁ ν) (reflX₁ y) x‖ ^ 2) volume :=
      hi1.add hi2
    have hi3 : Integrable (fun x : Plane ↦
        2 * ⟪eshelbyPerturb δ ν y x, eshelbyPerturb δ (reflX₁ ν) (reflX₁ y) x⟫_ℝ) volume :=
      (integrable_inner_of_memLp2 hF1.1 hF2.1).const_mul 2
    have hadd1 := integral_add hi12 hi3
    have hadd2 := integral_add hi1 hi2
    simp_rw [hsq]
    change ∫ x : Plane, (‖eshelbyPerturb δ ν y x‖ ^ 2 +
        ‖eshelbyPerturb δ (reflX₁ ν) (reflX₁ y) x‖ ^ 2) +
        2 * ⟪eshelbyPerturb δ ν y x, eshelbyPerturb δ (reflX₁ ν) (reflX₁ y) x⟫_ℝ = _
    rw [hadd1, hadd2, integral_const_mul, show ∫ x : Plane, ‖eshelbyPerturb δ ν y x‖ ^ 2 =
      (1 / 2 : ℝ) * (volume (ball (0 : Plane) δ)).toReal from hF1.2,
      show ∫ x : Plane, ‖eshelbyPerturb δ (reflX₁ ν) (reflX₁ y) x‖ ^ 2 =
        (1 / 2 : ℝ) * (volume (ball (0 : Plane) δ)).toReal from hF2.2, hcross]
    ring
  rw [halfSpaceJ0_def, hhalf_eq, hnorm_tot]
  ring

end Papers.arxiv_2609_37584.ShearBand.HalfSpace

end
