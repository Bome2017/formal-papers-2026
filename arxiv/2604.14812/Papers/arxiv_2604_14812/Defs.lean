module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Carlos del Valle, Paul Bergold,
   Karolina Kropielnicka, "Time-Dependent Logarithmic Perturbation Theory for Quantum Dynamics:
   Formulation and Applications", arXiv:2604.14812 (v2), https://arxiv.org/abs/2604.14812, DOI:
   https://doi.org/10.1088/1751-8121/ae8c92. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.VectorCalculus.Operators
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Shared Definitions for Time-Dependent Logarithmic Perturbation Theory

This module provides the foundational spatial differential operators, perturbative pseudopotential
recursion, weighted expectation values, and dynamic energy shifts used throughout the formalization
of del Valle, Bergold, and Kropielnicka (`arXiv:2604.14812v2`, `TDLPT-revised_v2.tex`).

## Main declarations

* `Papers.«arxiv-2604.14812».partialDir`: directional derivative `∂_i u(x)` of a complex-valued
  function on `EuclideanSpace ℝ (Fin d)`, defined via `EuclideanSpace.coordPartialDeriv`.
* `Papers.«arxiv-2604.14812».gradDot`: bilinear Euclidean gradient dot product
  `∑ i, (∂_i u)(x) * (∂_i v)(x)`.
* `Papers.«arxiv-2604.14812».laplacian`: Euclidean Laplacian `∑ i, ∂_i^2 u(x)`, defined via
  `EuclideanSpace.laplacian` (and equal to Mathlib's `Δ u x` on `C²` functions).
* `Papers.«arxiv-2604.14812».schrodingerOp`: free time-independent Hamiltonian
  `-(1 / 2) * Δ ψ + V₀ * ψ`.
* `Papers.«arxiv-2604.14812».gaugeOp`: gauge-rotated linear operator
  `-(1 / 2) * (Δ u - 2 * ∇φ₀ · ∇u)`.
* `Papers.«arxiv-2604.14812».pseudopotential`: recursive `n`-th order TDLPT pseudopotential `Q_n`.
* `Papers.«arxiv-2604.14812».weightedExpectation`,
  `Papers.«arxiv-2604.14812».instantaneousEnergyShift`,
  `Papers.«arxiv-2604.14812».dynamicEnergyShift`: ground-state weighted expectation `⟨f⟩_{ψ₀}`,
  instantaneous energy shift `E_n(t)`, and time-averaged dynamic energy shift `Ē_n`.

## Source correspondence

* `TDLPT-revised_v2.tex` Section 1 (`Time-Independent Logarithmic Perturbation Theory`,
  lines 141–208) and Section 2 (`Time-Dependent Case: Generalities`, lines 212–276):
  Hamiltonian partition `eq:partition`, unperturbed Laplacian, and ground state `eq:zero-order`.
* `TDLPT-revised_v2.tex` Section 3 (`Time-Dependent Logarithmic Perturbation Theory`,
  lines 280–479): pseudopotentials `eq:Qn` and generator `eq:L`.
* `TDLPT-revised_v2.tex` Sections 3.4–3.6 (`lines 482–639`): weighted expectation `⟨·⟩_{ψ₀}`,
  instantaneous energy shift `eq:instantaneous_energy`, and dynamic energy shift
  `eq:average_energy_correction`.
-/

public section

namespace Papers.arxiv_2604_14812

open scoped BigOperators
open MeasureTheory

section SpatialOperators

variable {d : ℕ}

/-- Standard `i`-th coordinate basis vector of `EuclideanSpace ℝ (Fin d)`. -/
noncomputable abbrev stdBasis (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single i (1 : ℝ)

theorem stdBasis_def (i : Fin d) :
    stdBasis i = EuclideanSpace.single i (1 : ℝ) :=
  (rfl)

/-- `i`-th spatial partial derivative `∂_i u(x)` of `u : EuclideanSpace ℝ (Fin d) → ℂ`,
reusing `EuclideanSpace.coordPartialDeriv`. -/
noncomputable abbrev partialDir (i : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  EuclideanSpace.coordPartialDeriv i u x

theorem partialDir_def (i : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDir i u x = fderiv ℝ u x (stdBasis i) :=
  EuclideanSpace.coordPartialDeriv_def i u x

theorem partialDir_const (i : Fin d) (c : ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    partialDir i (fun _ ↦ c) x = 0 :=
  EuclideanSpace.coordPartialDeriv_const i c x

@[simp]
theorem partialDir_add (i : Fin d) {u v : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    partialDir i (fun y ↦ u y + v y) x = partialDir i u x + partialDir i v x :=
  EuclideanSpace.coordPartialDeriv_add hu hv

@[simp]
theorem partialDir_sub (i : Fin d) {u v : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    partialDir i (fun y ↦ u y - v y) x = partialDir i u x - partialDir i v x :=
  EuclideanSpace.coordPartialDeriv_sub hu hv

@[simp]
theorem partialDir_neg (i : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDir i (fun y ↦ -u y) x = -partialDir i u x :=
  EuclideanSpace.coordPartialDeriv_neg i u x

@[simp]
theorem partialDir_const_smul (i : Fin d) (c : ℂ) {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    partialDir i (fun y ↦ c * u y) x = c * partialDir i u x := by
  simp only [partialDir_def]
  change fderiv ℝ (c • u) x (stdBasis i) = _
  rw [fderiv_const_smul hu, smul_apply, smul_eq_mul]

theorem partialDir_mul (i : Fin d) {u v : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    partialDir i (fun y ↦ u y * v y) x =
      u x * partialDir i v x + partialDir i u x * v x := by
  simp only [partialDir_def]
  change fderiv ℝ (u * v) x (stdBasis i) = _
  rw [fderiv_mul hu hv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem partialDir_congr_eventuallyEq {i : Fin d} {u v : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (h : u =ᶠ[nhds x] v) :
    partialDir i u x = partialDir i v x :=
  EuclideanSpace.coordPartialDeriv_congr_of_eventuallyEq h

/-- Bilinear gradient dot product `∇u · ∇v = ∑ i, (∂_i u) * (∂_i v)` (without conjugation). -/
noncomputable def gradDot (u v : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ i : Fin d, partialDir i u x * partialDir i v x

theorem gradDot_def (u v : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradDot u v x = ∑ i : Fin d, partialDir i u x * partialDir i v x :=
  (rfl)

theorem gradDot_comm (u v : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradDot u v x = gradDot v u x := by
  simp only [gradDot_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

@[simp]
theorem gradDot_zero_left (v : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradDot (fun _ ↦ 0) v x = 0 := by
  simp [gradDot_def]

@[simp]
theorem gradDot_zero_right (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradDot u (fun _ ↦ 0) x = 0 := by
  simp [gradDot_def]

@[simp]
theorem gradDot_const_left (c : ℂ) (v : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradDot (fun _ ↦ c) v x = 0 := by
  simp [gradDot_def]

@[simp]
theorem gradDot_const_right (u : EuclideanSpace ℝ (Fin d) → ℂ) (c : ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradDot u (fun _ ↦ c) x = 0 := by
  simp [gradDot_def]

theorem gradDot_add_left {u₁ u₂ v : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu₁ : DifferentiableAt ℝ u₁ x)
    (hu₂ : DifferentiableAt ℝ u₂ x) :
    gradDot (fun y ↦ u₁ y + u₂ y) v x = gradDot u₁ v x + gradDot u₂ v x := by
  simp only [gradDot_def, partialDir_add _ hu₁ hu₂, add_mul, Finset.sum_add_distrib]

theorem gradDot_add_right {u v₁ v₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hv₁ : DifferentiableAt ℝ v₁ x)
    (hv₂ : DifferentiableAt ℝ v₂ x) :
    gradDot u (fun y ↦ v₁ y + v₂ y) x = gradDot u v₁ x + gradDot u v₂ x := by
  rw [gradDot_comm, gradDot_add_left hv₁ hv₂, gradDot_comm v₁ u, gradDot_comm v₂ u]

theorem gradDot_smul_left (c : ℂ) {u v : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    gradDot (fun y ↦ c * u y) v x = c * gradDot u v x := by
  simp only [gradDot_def, partialDir_const_smul _ c hu, mul_assoc, ← Finset.mul_sum]

theorem gradDot_smul_right (c : ℂ) {u v : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hv : DifferentiableAt ℝ v x) :
    gradDot u (fun y ↦ c * v y) x = c * gradDot u v x := by
  rw [gradDot_comm, gradDot_smul_left c hv, gradDot_comm]

theorem gradDot_congr_eventuallyEq {u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : u₁ =ᶠ[nhds x] u₂) (hv : v₁ =ᶠ[nhds x] v₂) :
    gradDot u₁ v₁ x = gradDot u₂ v₂ x := by
  simp only [gradDot_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDir_congr_eventuallyEq hu, partialDir_congr_eventuallyEq hv]

/-- Euclidean Laplacian `Δu(x) = ∑ i, ∂_i^2 u(x)` on `EuclideanSpace ℝ (Fin d)`, reusing
`EuclideanSpace.laplacian`. -/
noncomputable abbrev laplacian (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  EuclideanSpace.laplacian u x

theorem laplacian_def (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    laplacian u x = ∑ i : Fin d, partialDir i (partialDir i u) x :=
  EuclideanSpace.laplacian_def u x

theorem laplacian_eq_innerProductSpace {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ (fderiv ℝ u) x) :
    laplacian u x = Laplacian.laplacian u x :=
  EuclideanSpace.laplacian_eq_innerProductSpace_laplacian hu

theorem laplacian_const (c : ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    laplacian (fun _ ↦ c) x = 0 :=
  EuclideanSpace.laplacian_const c x

theorem laplacian_add {u v : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ᶠ y in nhds x, DifferentiableAt ℝ u y)
    (hv : ∀ᶠ y in nhds x, DifferentiableAt ℝ v y)
    (hu2 : ∀ i, DifferentiableAt ℝ (partialDir i u) x)
    (hv2 : ∀ i, DifferentiableAt ℝ (partialDir i v) x) :
    laplacian (fun y ↦ u y + v y) x = laplacian u x + laplacian v x := by
  simp only [laplacian_def]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : (fun y ↦ partialDir i (fun z ↦ u z + v z) y) =ᶠ[nhds x]
      (fun y ↦ partialDir i u y + partialDir i v y) := by
    filter_upwards [hu, hv] with y huy hvy
    exact partialDir_add i huy hvy
  rw [partialDir_congr_eventuallyEq heq, partialDir_add i (hu2 i) (hv2 i)]

theorem laplacian_const_smul (c : ℂ) {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ᶠ y in nhds x, DifferentiableAt ℝ u y)
    (hu2 : ∀ i, DifferentiableAt ℝ (partialDir i u) x) :
    laplacian (fun y ↦ c * u y) x = c * laplacian u x := by
  simp only [laplacian_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : (fun y ↦ partialDir i (fun z ↦ c * u z) y) =ᶠ[nhds x]
      (fun y ↦ c * partialDir i u y) := by
    filter_upwards [hu] with y huy
    exact partialDir_const_smul i c huy
  rw [partialDir_congr_eventuallyEq heq, partialDir_const_smul i c (hu2 i)]

theorem laplacian_congr_eventuallyEq {u v : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (h : u =ᶠ[nhds x] v) :
    laplacian u x = laplacian v x :=
  EuclideanSpace.laplacian_congr_of_eventuallyEq h

/-- Unperturbed Hamiltonian `H₀ ψ = -(1 / 2) Δψ + V₀ ψ`. -/
noncomputable def schrodingerOp (V₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  -(1 / 2 : ℂ) * laplacian ψ x + (V₀ x : ℂ) * ψ x

theorem schrodingerOp_def (V₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerOp V₀ ψ x = -(1 / 2 : ℂ) * laplacian ψ x + (V₀ x : ℂ) * ψ x :=
  (rfl)

/-- Gauge-rotated operator `L u = -(1 / 2) (Δu - 2 ∇φ₀ · ∇u)` of `eq:L` (`TDLPT-revised_v2.tex`,
line 422). -/
noncomputable def gaugeOp (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  -(1 / 2 : ℂ) * (laplacian u x - 2 * gradDot (fun y ↦ (φ₀ y : ℂ)) u x)

theorem gaugeOp_def (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    gaugeOp φ₀ u x =
      -(1 / 2 : ℂ) * (laplacian u x - 2 * gradDot (fun y ↦ (φ₀ y : ℂ)) u x) :=
  (rfl)

@[simp]
theorem gaugeOp_const (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaugeOp φ₀ (fun _ ↦ c) x = 0 := by
  simp [gaugeOp_def]

theorem gaugeOp_add (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    {u v : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ᶠ y in nhds x, DifferentiableAt ℝ u y)
    (hv : ∀ᶠ y in nhds x, DifferentiableAt ℝ v y)
    (hu2 : ∀ i, DifferentiableAt ℝ (partialDir i u) x)
    (hv2 : ∀ i, DifferentiableAt ℝ (partialDir i v) x) :
    gaugeOp φ₀ (fun y ↦ u y + v y) x = gaugeOp φ₀ u x + gaugeOp φ₀ v x := by
  simp only [gaugeOp_def]
  rw [laplacian_add hu hv hu2 hv2, gradDot_add_right hu.self_of_nhds hv.self_of_nhds]
  ring

theorem gaugeOp_const_smul (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℂ)
    {u : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ᶠ y in nhds x, DifferentiableAt ℝ u y)
    (hu2 : ∀ i, DifferentiableAt ℝ (partialDir i u) x) :
    gaugeOp φ₀ (fun y ↦ c * u y) x = c * gaugeOp φ₀ u x := by
  simp only [gaugeOp_def]
  rw [laplacian_const_smul c hu hu2, gradDot_smul_right c hu.self_of_nhds]
  ring

end SpatialOperators

section PseudopotentialsAndShifts

variable {d : ℕ}

/-- The `n`-th TDLPT pseudopotential `Q_n(x, t)` defined in `eq:Qn` (`TDLPT-revised_v2.tex`,
line 360): `Q_0 = 0`, `Q_1 = V_int`, and `Q_n = -(1 / 2) ∑_{k=1}^{n-1} ∇Φ_{n-k} · ∇Φ_k` for
`n ≥ 2`. -/
noncomputable def pseudopotential (V_int : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ) :
    ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ
  | 0, _, _ => 0
  | 1, x, t => V_int x t
  | n + 2, x, t =>
      -(1 / 2 : ℂ) * ∑ k ∈ Finset.Icc 1 (n + 1),
        gradDot (fun y ↦ Φ (n + 2 - k) y t) (fun y ↦ Φ k y t) x

@[simp]
theorem pseudopotential_zero (V_int : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    pseudopotential V_int Φ 0 x t = 0 :=
  (rfl)

@[simp]
theorem pseudopotential_one (V_int : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    pseudopotential V_int Φ 1 x t = V_int x t :=
  (rfl)

theorem pseudopotential_add_two (V_int : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    pseudopotential V_int Φ (n + 2) x t =
      -(1 / 2 : ℂ) * ∑ k ∈ Finset.Icc 1 (n + 1),
        gradDot (fun y ↦ Φ (n + 2 - k) y t) (fun y ↦ Φ k y t) x :=
  (rfl)

@[simp]
theorem pseudopotential_two (V_int : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (Φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    pseudopotential V_int Φ 2 x t =
      -(1 / 2 : ℂ) * gradDot (fun y ↦ Φ 1 y t) (fun y ↦ Φ 1 y t) x := by
  simp [pseudopotential_add_two]

/-- Ground-state weighted expectation value `⟨f⟩_{ψ₀} = ∫_Ω f(x) ψ₀(x)^2 dx`. -/
noncomputable def weightedExpectation (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℂ) : ℂ :=
  ∫ x in Ω, f x * ((ψ₀ x ^ 2 : ℝ) : ℂ)

theorem weightedExpectation_def (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    weightedExpectation ψ₀ Ω f = ∫ x in Ω, f x * ((ψ₀ x ^ 2 : ℝ) : ℂ) :=
  (rfl)

/-- Instantaneous `n`-th order energy shift `E_n(t) = ⟨Q_n(·, t)⟩_{ψ₀}` (`eq:instantaneous_energy`,
`TDLPT-revised_v2.tex`, line 621). -/
noncomputable def instantaneousEnergyShift (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (Q : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (n : ℕ) (t : ℝ) : ℂ :=
  weightedExpectation ψ₀ Ω (fun x ↦ Q n x t)

theorem instantaneousEnergyShift_def (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (Q : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (n : ℕ) (t : ℝ) :
    instantaneousEnergyShift ψ₀ Ω Q n t =
      weightedExpectation ψ₀ Ω (fun x ↦ Q n x t) :=
  (rfl)

/-- Dynamic `n`-th order energy shift `Ē_n` averaged over `[t₀ - T / 2, t₀ + T / 2]` for `T > 0`
(`eq:average_energy_correction`, `TDLPT-revised_v2.tex`, line 629), returning `0` when `T ≤ 0`. -/
noncomputable def dynamicEnergyShift (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (Q : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (n : ℕ) (t₀ T : ℝ) : ℂ :=
  if 0 < T then
    ((T⁻¹ : ℝ) : ℂ) * ∫ t in (t₀ - T / 2)..(t₀ + T / 2),
      instantaneousEnergyShift ψ₀ Ω Q n t
  else 0

theorem dynamicEnergyShift_def (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (Q : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (n : ℕ) (t₀ T : ℝ) :
    dynamicEnergyShift ψ₀ Ω Q n t₀ T =
      if 0 < T then
        ((T⁻¹ : ℝ) : ℂ) * ∫ t in (t₀ - T / 2)..(t₀ + T / 2),
          instantaneousEnergyShift ψ₀ Ω Q n t
      else 0 :=
  (rfl)

theorem dynamicEnergyShift_of_pos (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (Q : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (n : ℕ) (t₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    dynamicEnergyShift ψ₀ Ω Q n t₀ T =
      ((T⁻¹ : ℝ) : ℂ) * ∫ t in (t₀ - T / 2)..(t₀ + T / 2),
        instantaneousEnergyShift ψ₀ Ω Q n t := by
  simp [dynamicEnergyShift_def, hT]

end PseudopotentialsAndShifts

end Papers.arxiv_2604_14812
