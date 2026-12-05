module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartolomeo Fanizza, Florent Renac,
   "Invariant domain preserving limiting of time explicit and time implicit discretizations for
   systems of conservation laws", arXiv:2605.08038, https://arxiv.org/abs/2605.08038. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08038.Defs
public import PaperLib.Analysis.CompressibleEuler.Entropy
public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovEntropy
public import PaperLib.Analysis.NonlinearKineticDecoupling.StrictlyHyperbolic
public import PaperLib.Analysis.PDE.ConservationLaw
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.EntropyScaling
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Invariant Domain Constraints, Conservation Law Models, and Benchmark Setups

Formalization of the continuous conservation law models (Section 1), the five invariant domain
preserving (IDP) limiting constraint mechanisms (Section 2.5), and the benchmark problem setups
and flux Lipschitz bounds (Section 5) from Fanizza and Renac (`arXiv:2605.08038`), using standard
Lean axioms.

## Main declarations

* Continuous PDE models and invariant domains:
  - Scalar conservation laws on canonical `TauCeti.PDE.kruzkovEntropy` and
    `MeasureTheory.kruzkovVectorFlux`: `convex_scalarInvariantDomain`,
    `kruzkovVectorFlux_coord_eq_kruzkovFlux`, `kruzkov_entropy_compatibility_pos`,
    `kruzkov_entropy_compatibility_neg`, `kruzkov_entropy_compatibility_coord_pos`,
    `kruzkov_entropy_compatibility_coord_neg`, `kruzkov_entropy_compatibility_burgers2D_witness`.
  - Compressible Euler equations on canonical `CompressibleEuler` carriers:
    `eulerDensityGeSet`, `eulerInternalEnergyGeSet`, `eulerSpecificEntropyGeSet`,
    `concaveOn_internalEnergyOfCons_posDensity`, `convex_eulerDensityGe`,
    `convex_eulerInternalEnergyGe`, `convex_eulerSpecificEntropySublevel`,
    `isSystemEntropyPairOn_euler_tadmor`, `euler_density_pos_witness`.
* IDP constraint limiting coefficients:
  - Component bounds: `componentBoundCoeff`, `componentBoundCoeff_mem_Icc`,
    `add_componentBoundCoeff_mul_mem_Icc`, `add_componentBoundCoeff_mul_mem_Ioo`.
  - Concave lower and convex upper bounds: `rawConcaveBoundCoeff`, `concaveBoundCoeff`,
    `rawConvexBoundCoeff`, `convexBoundCoeff`, preservation theorems for both unguarded and
    piecewise-guarded formulas, Dirac-mass agreement with `singleEntropyLimiterParam`, and
    explicit witnesses showing over-clipping / zero-denominator behavior of the unguarded ratios.
  - Specific entropy perspective concavity and transport: `specEntropyState`, `primOfCons`,
    `specEntropyOfConvex`, `concaveOn_perspective`, `specificEntropyCoeff`,
    `add_specificEntropyCoeff_smul_eq_specEntropyState`,
    `specEntropy_add_specificEntropyCoeff_ge`, `specEntropy_add_rawSpecificEntropyCoeff_ge`.
  - Discrete entropy inequality: `discreteEntropyBudget`, `discreteEntropy_limited_le`.
  - Sequential limiting: `sequential_limiting_mem_inter`, `euler_sequential_limiting_mem`,
    `euler_three_stage_constructive_mem`, `limitedUpdate_euler_three_stage_mem`.
* Numerical benchmark models:
  - Toro Problem 3: `toroProblem3Left`, `toroProblem3Right`, `toroProblem3Init`,
    `toroProblem3_admissible_and_pressures`.
  - 2D Kelvin–Helmholtz instability: `khiShearProfile`, `khiDensity`, `khiVelocity`, `khiState`,
    `khiState_mem_eulerAdmissibleSet`.
  - Scalar flux Lipschitz bounds: `burgers2DFlux`, `burgers2DFlux_lipschitzOn_Icc`,
    `kppFlux`, `kppFlux_norm_sub_le` (`L_f = 1`).
-/

@[expose] public section

namespace Papers.arxiv_2605_08038

open CompressibleEuler

/-! ### 1. Continuous PDE Models and Canonical Euler Invariant Domains -/

section ScalarModel

/-- The scalar maximum-principle invariant domain `[m, M]` is convex (`ex:scalar_eq`). -/
theorem convex_scalarInvariantDomain (m M : ℝ) : Convex ℝ (Set.Icc m M) :=
  convex_Icc m M

/-- Each coordinate `i : Fin d` of `MeasureTheory.kruzkovVectorFlux` agrees with the 1D
canonical `TauCeti.PDE.kruzkovFlux` of the `i`-th flux component (`ex:scalar_eq`). -/
theorem kruzkovVectorFlux_coord_eq_kruzkovFlux {d : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin d) (K u : ℝ) :
    MeasureTheory.kruzkovVectorFlux F K u i = TauCeti.PDE.kruzkovFlux (fun v ↦ F v i) K u := by
  rw [MeasureTheory.kruzkovVectorFlux_apply, TauCeti.PDE.kruzkovFlux_apply]
  rcases lt_trichotomy u K with hlt | rfl | hgt
  · simp [Real.sign_of_neg (sub_neg.mpr hlt), not_le.mpr hlt]
  · simp
  · simp [Real.sign_of_pos (sub_pos.mpr hgt), hgt.le]

/-- On `u > K`, the canonical multi-dimensional Kružkov pair
`(TauCeti.PDE.kruzkovEntropy K, MeasureTheory.kruzkovVectorFlux F K)` satisfies vector entropy
compatibility `q_K'(u) = η_K'(u) • F'(u)` (`eq:entropy_compatibility_cond`, `ex:scalar_eq`). -/
theorem kruzkov_entropy_compatibility_pos {d : ℕ} {F : ℝ → EuclideanSpace ℝ (Fin d)}
    {F' : EuclideanSpace ℝ (Fin d)} {K u : ℝ} (hu : K < u) (hF : HasDerivAt F F' u) :
    HasDerivAt (TauCeti.PDE.kruzkovEntropy K) 1 u ∧
      HasDerivAt (MeasureTheory.kruzkovVectorFlux F K) ((1 : ℝ) • F') u := by
  have hnhds : ∀ᶠ x in nhds u, K < x := isOpen_Ioi.mem_nhds hu
  have hη_eq : TauCeti.PDE.kruzkovEntropy K =ᶠ[nhds u] fun x ↦ x - K := by
    filter_upwards [hnhds] with x hx
    rw [TauCeti.PDE.kruzkovEntropy_apply, abs_of_pos (sub_pos.mpr hx)]
  have hq_eq : MeasureTheory.kruzkovVectorFlux F K =ᶠ[nhds u] fun x ↦ F x - F K := by
    filter_upwards [hnhds] with x hx
    rw [MeasureTheory.kruzkovVectorFlux_apply, Real.sign_of_pos (sub_pos.mpr hx), one_smul]
  refine ⟨((hasDerivAt_id u).sub_const K).congr_of_eventuallyEq hη_eq, ?_⟩
  rw [one_smul]
  exact (hF.sub_const (F K)).congr_of_eventuallyEq hq_eq

/-- On `u < K`, the canonical multi-dimensional Kružkov pair
`(TauCeti.PDE.kruzkovEntropy K, MeasureTheory.kruzkovVectorFlux F K)` satisfies vector entropy
compatibility `q_K'(u) = η_K'(u) • F'(u)` (`eq:entropy_compatibility_cond`, `ex:scalar_eq`). -/
theorem kruzkov_entropy_compatibility_neg {d : ℕ} {F : ℝ → EuclideanSpace ℝ (Fin d)}
    {F' : EuclideanSpace ℝ (Fin d)} {K u : ℝ} (hu : u < K) (hF : HasDerivAt F F' u) :
    HasDerivAt (TauCeti.PDE.kruzkovEntropy K) (-1) u ∧
      HasDerivAt (MeasureTheory.kruzkovVectorFlux F K) ((-1 : ℝ) • F') u := by
  have hnhds : ∀ᶠ x in nhds u, x < K := isOpen_Iio.mem_nhds hu
  have hη_eq : TauCeti.PDE.kruzkovEntropy K =ᶠ[nhds u] fun x ↦ -(x - K) := by
    filter_upwards [hnhds] with x hx
    rw [TauCeti.PDE.kruzkovEntropy_apply, abs_of_neg (sub_neg.mpr hx)]
  have hq_eq : MeasureTheory.kruzkovVectorFlux F K =ᶠ[nhds u] fun x ↦ -(F x - F K) := by
    filter_upwards [hnhds] with x hx
    rw [MeasureTheory.kruzkovVectorFlux_apply, Real.sign_of_neg (sub_neg.mpr hx), neg_one_smul]
  refine ⟨((hasDerivAt_id u).sub_const K).neg.congr_of_eventuallyEq hη_eq, ?_⟩
  rw [neg_one_smul]
  exact (hF.sub_const (F K)).neg.congr_of_eventuallyEq hq_eq

/-- Coordinatewise (`1 ≤ i ≤ d`) Kružkov entropy compatibility `(q_K)_i'(u) = η_K'(u) * F_i'(u)`
on `u > K` (`eq:entropy_compatibility_cond`, `ex:scalar_eq`). -/
theorem kruzkov_entropy_compatibility_coord_pos {d : ℕ} {F : ℝ → EuclideanSpace ℝ (Fin d)}
    {F' : EuclideanSpace ℝ (Fin d)} {K u : ℝ} (hu : K < u) (hF : HasDerivAt F F' u)
    (i : Fin d) :
    HasDerivAt (TauCeti.PDE.kruzkovEntropy K) 1 u ∧
      HasDerivAt (fun v ↦ MeasureTheory.kruzkovVectorFlux F K v i) (1 * F' i) u := by
  have hcomp := kruzkov_entropy_compatibility_pos hu hF
  have hq : HasDerivAt (fun v ↦ MeasureTheory.kruzkovVectorFlux F K v i) (1 * F' i) u := by
    simpa [Function.comp_def, one_mul] using
      (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt u hcomp.2
  exact ⟨hcomp.1, hq⟩

/-- Coordinatewise (`1 ≤ i ≤ d`) Kružkov entropy compatibility `(q_K)_i'(u) = η_K'(u) * F_i'(u)`
on `u < K` (`eq:entropy_compatibility_cond`, `ex:scalar_eq`). -/
theorem kruzkov_entropy_compatibility_coord_neg {d : ℕ} {F : ℝ → EuclideanSpace ℝ (Fin d)}
    {F' : EuclideanSpace ℝ (Fin d)} {K u : ℝ} (hu : u < K) (hF : HasDerivAt F F' u)
    (i : Fin d) :
    HasDerivAt (TauCeti.PDE.kruzkovEntropy K) (-1) u ∧
      HasDerivAt (fun v ↦ MeasureTheory.kruzkovVectorFlux F K v i) ((-1) * F' i) u := by
  have hcomp := kruzkov_entropy_compatibility_neg hu hF
  have hq : HasDerivAt (fun v ↦ MeasureTheory.kruzkovVectorFlux F K v i) ((-1) * F' i) u := by
    simpa [Function.comp_def, neg_one_mul] using
      (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt u hcomp.2
  exact ⟨hcomp.1, hq⟩

end ScalarModel

section EulerModel

/-- Admissible compressible Euler states with density bounded below by `ρMin`. -/
def eulerDensityGeSet (d : ℕ) (ρMin : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :=
  {U ∈ eulerAdmissibleSet d | ρMin ≤ U.1}

/-- Definitional unfolding of `eulerDensityGeSet`. -/
lemma eulerDensityGeSet_def (d : ℕ) (ρMin : ℝ) :
    eulerDensityGeSet d ρMin = {U ∈ eulerAdmissibleSet d | ρMin ≤ U.1} := rfl

/-- Membership characterization of `eulerDensityGeSet`. -/
@[simp, grind =]
lemma mem_eulerDensityGeSet_iff {d : ℕ} {ρMin : ℝ}
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} :
    U ∈ eulerDensityGeSet d ρMin ↔ U ∈ eulerAdmissibleSet d ∧ ρMin ≤ U.1 := Iff.rfl

/-- Admissible compressible Euler states whose specific internal energy satisfies `e ≥ m`,
equivalently `m * ρ ≤ ρ e = internalEnergyOfCons U`. -/
def eulerInternalEnergyGeSet (d : ℕ) (m : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :=
  {U ∈ eulerAdmissibleSet d | m * U.1 ≤ internalEnergyOfCons U}

/-- Definitional unfolding of `eulerInternalEnergyGeSet`. -/
lemma eulerInternalEnergyGeSet_def (d : ℕ) (m : ℝ) :
    eulerInternalEnergyGeSet d m =
      {U ∈ eulerAdmissibleSet d | m * U.1 ≤ internalEnergyOfCons U} := rfl

/-- Membership characterization of `eulerInternalEnergyGeSet`. -/
@[simp, grind =]
lemma mem_eulerInternalEnergyGeSet_iff {d : ℕ} {m : ℝ}
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} :
    U ∈ eulerInternalEnergyGeSet d m ↔
      U ∈ eulerAdmissibleSet d ∧ m * U.1 ≤ internalEnergyOfCons U := Iff.rfl

/-- Physical specific entropy
`s_phys(U) = -idealGasSpecificEntropy γ U.1 (eulerPressureOfCons γ U) = log (p / ((γ - 1) ρ^γ))`,
so that `eulerMathEntropy γ U = -U.1 * s_phys(U)`. -/
noncomputable def eulerPhysicalSpecificEntropy {d : ℕ} (γ : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  -idealGasSpecificEntropy γ U.1 (eulerPressureOfCons γ U)

/-- Definitional unfolding of `eulerPhysicalSpecificEntropy`. -/
lemma eulerPhysicalSpecificEntropy_def {d : ℕ} (γ : ℝ) :
    eulerPhysicalSpecificEntropy (d := d) γ =
      fun U ↦ -idealGasSpecificEntropy γ U.1 (eulerPressureOfCons γ U) := rfl

/-- Evaluation formula for `eulerPhysicalSpecificEntropy`. -/
@[simp, grind =]
lemma eulerPhysicalSpecificEntropy_apply {d : ℕ} (γ : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerPhysicalSpecificEntropy γ U =
      -idealGasSpecificEntropy γ U.1 (eulerPressureOfCons γ U) := rfl

/-- Relation `eulerMathEntropy γ U = -U.1 * eulerPhysicalSpecificEntropy γ U`. -/
theorem eulerMathEntropy_eq_neg_mul_physicalSpecificEntropy {d : ℕ} (γ : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerMathEntropy γ U = -U.1 * eulerPhysicalSpecificEntropy γ U := by
  rw [eulerMathEntropy_def, idealGasEntropy_eq_mul_specific, eulerPhysicalSpecificEntropy_apply]
  ring

/-- Admissible compressible Euler states satisfying the physical specific entropy minimum
principle `s_phys(U) ≥ s₀`. -/
def eulerSpecificEntropyGeSet (d : ℕ) (γ s₀ : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :=
  {U ∈ eulerAdmissibleSet d | s₀ ≤ eulerPhysicalSpecificEntropy γ U}

/-- Definitional unfolding of `eulerSpecificEntropyGeSet`. -/
lemma eulerSpecificEntropyGeSet_def (d : ℕ) (γ s₀ : ℝ) :
    eulerSpecificEntropyGeSet d γ s₀ =
      {U ∈ eulerAdmissibleSet d | s₀ ≤ eulerPhysicalSpecificEntropy γ U} := rfl

/-- Membership characterization of `eulerSpecificEntropyGeSet`. -/
@[simp, grind =]
lemma mem_eulerSpecificEntropyGeSet_iff {d : ℕ} {γ s₀ : ℝ}
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} :
    U ∈ eulerSpecificEntropyGeSet d γ s₀ ↔
      U ∈ eulerAdmissibleSet d ∧ s₀ ≤ eulerPhysicalSpecificEntropy γ U := Iff.rfl

/-- For admissible states `U ∈ eulerAdmissibleSet d`, the physical specific entropy lower bound
`s₀ ≤ eulerPhysicalSpecificEntropy γ U` is equivalent to `eulerMathEntropy γ U + s₀ * U.1 ≤ 0`. -/
theorem eulerSpecificEntropy_ge_iff_mathEntropy_add_le {d : ℕ} {γ s₀ : ℝ}
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    s₀ ≤ eulerPhysicalSpecificEntropy γ U ↔ eulerMathEntropy γ U + s₀ * U.1 ≤ 0 := by
  have hρ : 0 < U.1 := (mem_eulerAdmissibleSet_iff.mp hU).1
  rw [eulerMathEntropy_eq_neg_mul_physicalSpecificEntropy]
  exact ⟨fun hs ↦ by nlinarith, fun hle ↦ by nlinarith⟩

/-- Concavity of volumetric internal energy `internalEnergyOfCons` on the entire positive-density
half-space `{ U | 0 < U.1 }` (needed in stage 2 of sequential limiting, where the intermediate
state has positive density but possibly negative internal energy). -/
theorem concaveOn_internalEnergyOfCons_posDensity (d : ℕ) :
    ConcaveOn ℝ {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ | 0 < U.1}
      (internalEnergyOfCons (d := d)) := by
  have hconv_half : Convex ℝ {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ | 0 < U.1} := by
    intro U₁ hU₁ U₂ hU₂ a b ha hb hab
    change 0 < a * U₁.1 + b * U₂.1
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hU₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hU₁) (mul_nonneg hb (le_of_lt hU₂))
  refine ⟨hconv_half, fun U₁ hU₁ U₂ hU₂ a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    simp [hb1]
  · rcases hb.eq_or_lt with rfl | hb'
    · have ha1 : a = 1 := by linarith
      simp [ha1]
    · set M := max 0 (1 - internalEnergyOfCons U₁) + max 0 (1 - internalEnergyOfCons U₂)
      let U₁' : ℝ × EuclideanSpace ℝ (Fin d) × ℝ := (U₁.1, U₁.2.1, U₁.2.2 + M)
      let U₂' : ℝ × EuclideanSpace ℝ (Fin d) × ℝ := (U₂.1, U₂.2.1, U₂.2.2 + M)
      have hU₁' : U₁' ∈ eulerAdmissibleSet d := by
        rw [mem_eulerAdmissibleSet_iff]
        refine ⟨hU₁, ?_⟩
        have h1 : 1 - internalEnergyOfCons U₁ ≤ M :=
          (le_max_right _ _).trans (le_add_of_nonneg_right (le_max_left _ _))
        rw [internalEnergyOfCons_def, kineticEnergyOfCons_def] at h1
        change 0 < (U₁.2.2 + M) - ‖U₁.2.1‖ ^ 2 / (2 * U₁.1)
        linarith
      have hU₂' : U₂' ∈ eulerAdmissibleSet d := by
        rw [mem_eulerAdmissibleSet_iff]
        refine ⟨hU₂, ?_⟩
        have h2 : 1 - internalEnergyOfCons U₂ ≤ M :=
          (le_max_right _ _).trans (le_add_of_nonneg_left (le_max_left _ _))
        rw [internalEnergyOfCons_def, kineticEnergyOfCons_def] at h2
        change 0 < (U₂.2.2 + M) - ‖U₂.2.1‖ ^ 2 / (2 * U₂.1)
        linarith
      have h := internalEnergy_convex_ineq ha' hb' hU₁' hU₂'
      simp only [internalEnergyOfCons_def, kineticEnergyOfCons_def, smul_eq_mul]
      change a * (U₁.2.2 - ‖U₁.2.1‖ ^ 2 / (2 * U₁.1)) +
          b * (U₂.2.2 - ‖U₂.2.1‖ ^ 2 / (2 * U₂.1)) ≤
        (a * U₁.2.2 + b * U₂.2.2) -
          ‖a • U₁.2.1 + b • U₂.2.1‖ ^ 2 / (2 * (a * U₁.1 + b * U₂.1))
      change a * ((U₁.2.2 + M) - ‖U₁.2.1‖ ^ 2 / (2 * U₁.1)) +
          b * ((U₂.2.2 + M) - ‖U₂.2.1‖ ^ 2 / (2 * U₂.1)) ≤
        (a * (U₁.2.2 + M) + b * (U₂.2.2 + M)) -
          ‖a • U₁.2.1 + b • U₂.2.1‖ ^ 2 / (2 * (a * U₁.1 + b * U₂.1)) at h
      linarith

/-- Concavity of volumetric internal energy `internalEnergyOfCons` on `eulerAdmissibleSet d`. -/
theorem concaveOn_internalEnergyOfCons (d : ℕ) :
    ConcaveOn ℝ (eulerAdmissibleSet d) (internalEnergyOfCons (d := d)) :=
  (concaveOn_internalEnergyOfCons_posDensity d).subset
    (fun _ hU ↦ (mem_eulerAdmissibleSet_iff.mp hU).1) (convex_eulerAdmissibleSet d)

/-- The density lower-bound Euler invariant domain `{ U ∈ eulerAdmissibleSet d | ρMin ≤ U.1 }`
is convex. -/
theorem convex_eulerDensityGe (d : ℕ) (ρMin : ℝ) :
    Convex ℝ (eulerDensityGeSet d ρMin) := by
  intro U₁ hU₁ U₂ hU₂ a b ha hb hab
  refine ⟨convex_eulerAdmissibleSet d hU₁.1 hU₂.1 ha hb hab, ?_⟩
  change ρMin ≤ a * U₁.1 + b * U₂.1
  calc
    ρMin = (a + b) * ρMin := by rw [hab, one_mul]
    _ = a * ρMin + b * ρMin := add_mul a b ρMin
    _ ≤ a * U₁.1 + b * U₂.1 :=
      add_le_add (mul_le_mul_of_nonneg_left hU₁.2 ha) (mul_le_mul_of_nonneg_left hU₂.2 hb)

/-- The specific internal energy lower-bound Euler invariant domain
`{ U ∈ eulerAdmissibleSet d | m * U.1 ≤ internalEnergyOfCons U }` is convex. -/
theorem convex_eulerInternalEnergyGe (d : ℕ) (m : ℝ) :
    Convex ℝ (eulerInternalEnergyGeSet d m) := by
  intro U₁ hU₁ U₂ hU₂ a b ha hb hab
  refine ⟨convex_eulerAdmissibleSet d hU₁.1 hU₂.1 ha hb hab, ?_⟩
  have hconc := (concaveOn_internalEnergyOfCons d).2 hU₁.1 hU₂.1 ha hb hab
  change m * (a * U₁.1 + b * U₂.1) ≤ internalEnergyOfCons (a • U₁ + b • U₂)
  calc
    m * (a * U₁.1 + b * U₂.1) = a * (m * U₁.1) + b * (m * U₂.1) := by ring
    _ ≤ a * internalEnergyOfCons U₁ + b * internalEnergyOfCons U₂ :=
      add_le_add (mul_le_mul_of_nonneg_left hU₁.2 ha) (mul_le_mul_of_nonneg_left hU₂.2 hb)
    _ ≤ internalEnergyOfCons (a • U₁ + b • U₂) := by simpa [smul_eq_mul] using hconc

/-- The physical specific entropy invariant domain
`{ U ∈ eulerAdmissibleSet d | s₀ ≤ eulerPhysicalSpecificEntropy γ U }` is convex for `γ > 1`. -/
theorem convex_eulerSpecificEntropySublevel (d : ℕ) {γ : ℝ} (hγ : 1 < γ) (s₀ : ℝ) :
    Convex ℝ (eulerSpecificEntropyGeSet d γ s₀) := by
  intro U₁ hU₁ U₂ hU₂ a b ha hb hab
  have hcomb : a • U₁ + b • U₂ ∈ eulerAdmissibleSet d :=
    convex_eulerAdmissibleSet d hU₁.1 hU₂.1 ha hb hab
  refine ⟨hcomb, (eulerSpecificEntropy_ge_iff_mathEntropy_add_le hcomb).mpr ?_⟩
  have h1 : eulerMathEntropy γ U₁ + s₀ * U₁.1 ≤ 0 :=
    (eulerSpecificEntropy_ge_iff_mathEntropy_add_le hU₁.1).mp hU₁.2
  have h2 : eulerMathEntropy γ U₂ + s₀ * U₂.1 ≤ 0 :=
    (eulerSpecificEntropy_ge_iff_mathEntropy_add_le hU₂.1).mp hU₂.2
  have hconv : eulerMathEntropy γ (a • U₁ + b • U₂) ≤
      a * eulerMathEntropy γ U₁ + b * eulerMathEntropy γ U₂ := by
    simpa [smul_eq_mul] using
      (strictConvexOn_eulerMathEntropy (d := d) hγ).convexOn.2 hU₁.1 hU₂.1 ha hb hab
  change eulerMathEntropy γ (a • U₁ + b • U₂) + s₀ * (a * U₁.1 + b * U₂.1) ≤ 0
  have hlin : a * (eulerMathEntropy γ U₁ + s₀ * U₁.1) +
      b * (eulerMathEntropy γ U₂ + s₀ * U₂.1) ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h1) (mul_nonpos_of_nonneg_of_nonpos hb h2)
  linarith

/-- Directional entropy–entropy flux compatibility for the compressible Euler system on
`eulerAdmissibleSet d`: `(tadmorEntropy, tadmorEntropyFlux · j)` is a
`MeasureTheory.IsSystemEntropyPairOn` with `eulerFlux γ j` for every coordinate `j : Fin d`. -/
theorem isSystemEntropyPairOn_euler_tadmor {d : ℕ} {γ ρRef pRef : ℝ}
    (hγ : 1 < γ) (hρRef : 0 < ρRef) (hpRef : 0 < pRef) (j : Fin d) :
    MeasureTheory.IsSystemEntropyPairOn (eulerAdmissibleSet d)
      (eulerFlux γ j) (tadmorEntropy γ ρRef pRef) (tadmorEntropyFlux γ ρRef pRef j) := by
  rw [MeasureTheory.isSystemEntropyPairOn_iff]
  intro U hU
  rcases hasFDerivAt_tadmorEntropyFlux hγ hρRef hpRef j hU with ⟨DF, hDF, hFlux⟩
  have hEnt := hasFDerivAt_tadmorEntropy hγ hρRef hpRef hU
  refine ⟨hDF.differentiableAt, hEnt.differentiableAt, hFlux.differentiableAt, fun V ↦ ?_⟩
  rw [hFlux.fderiv, hEnt.fderiv, hDF.fderiv, ContinuousLinearMap.comp_apply]

/-- Non-vacuity witness for the compressible Euler invariant domains: in every dimension `d`,
the unit-density state `(1, 0, 2)` with `γ = 7 / 5` lies in `eulerAdmissibleSet d`, has density
`≥ 1`, specific internal energy `≥ 2`, and strictly positive pressure. -/
theorem euler_density_pos_witness (d : ℕ) :
    let U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ := (1, 0, 2)
    U ∈ eulerDensityGeSet d 1 ∧ U ∈ eulerInternalEnergyGeSet d 2 ∧
      0 < eulerPressureOfCons (7 / 5) U := by
  intro U
  have hU : U ∈ eulerAdmissibleSet d := by
    rw [mem_eulerAdmissibleSet_iff]
    norm_num [U]
  refine ⟨⟨hU, le_rfl⟩, ⟨hU, ?_⟩, eulerPressureOfCons_pos (by norm_num) hU⟩
  simp [U, internalEnergyOfCons_zero_momentum]

end EulerModel

/-! ### 2. Invariant Domain Preserving Constraints -/

section ComponentBounds

/-- Explicit component-bound limiting coefficient:
returns `(m - uLO) / Au` when `uLO + Au < m`, `(M - uLO) / Au` when `M < uLO + Au`, and `1`
otherwise. -/
noncomputable def componentBoundCoeff (m M uLO Au : ℝ) : ℝ :=
  if uLO + Au < m then (m - uLO) / Au
  else if M < uLO + Au then (M - uLO) / Au
  else 1

/-- Definitional unfolding of `componentBoundCoeff`. -/
lemma componentBoundCoeff_def (m M uLO Au : ℝ) :
    componentBoundCoeff m M uLO Au =
      if uLO + Au < m then (m - uLO) / Au
      else if M < uLO + Au then (M - uLO) / Au
      else 1 := rfl

/-- When `m ≤ uLO ≤ M`, the component-bound limiting coefficient lies in `[0, 1]`. -/
theorem componentBoundCoeff_mem_Icc {m M uLO Au : ℝ} (hm : m ≤ uLO) (hM : uLO ≤ M) :
    componentBoundCoeff m M uLO Au ∈ Set.Icc (0 : ℝ) 1 := by
  rw [componentBoundCoeff_def]
  split_ifs with hlo hhi
  · have hAu : Au < 0 := by linarith
    refine ⟨div_nonneg_of_nonpos (by linarith) hAu.le, ?_⟩
    rw [← neg_div_neg_eq, div_le_one (neg_pos.mpr hAu)]
    linarith
  · have hAu : 0 < Au := by linarith
    refine ⟨div_nonneg (by linarith) hAu.le, (div_le_one hAu).mpr (by linarith)⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- When `m < uLO < M`, the component-bound limiting coefficient is strictly positive. -/
theorem componentBoundCoeff_pos_of_mem_Ioo {m M uLO Au : ℝ} (hm : m < uLO) (hM : uLO < M) :
    0 < componentBoundCoeff m M uLO Au := by
  rw [componentBoundCoeff_def]
  split_ifs with hlo hhi
  · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · exact div_pos (by linarith) (by linarith)
  · exact zero_lt_one

/-- Component-bound preservation: if `uLO ∈ [m, M]`, then
`uLO + componentBoundCoeff m M uLO Au * Au ∈ [m, M]`. -/
theorem add_componentBoundCoeff_mul_mem_Icc {m M uLO Au : ℝ} (hm : m ≤ uLO) (hM : uLO ≤ M) :
    uLO + componentBoundCoeff m M uLO Au * Au ∈ Set.Icc m M := by
  rw [componentBoundCoeff_def]
  split_ifs with hlo hhi
  · have hAu : Au ≠ 0 := by linarith
    rw [div_mul_cancel₀ _ hAu, add_sub_cancel]
    exact ⟨le_rfl, hm.trans hM⟩
  · have hAu : Au ≠ 0 := by linarith
    rw [div_mul_cancel₀ _ hAu, add_sub_cancel]
    exact ⟨hm.trans hM, le_rfl⟩
  · rw [one_mul]
    exact ⟨not_lt.mp hlo, not_lt.mp hhi⟩

/-- Strict interior component-bound preservation with safety margins: if `m < m' ≤ uLO ≤ M' < M`,
then `uLO + componentBoundCoeff m' M' uLO Au * Au ∈ (m, M)`. -/
theorem add_componentBoundCoeff_mul_mem_Ioo {m m' M' M uLO Au : ℝ}
    (hm : m < m') (hm' : m' ≤ uLO) (hM' : uLO ≤ M') (hM : M' < M) :
    uLO + componentBoundCoeff m' M' uLO Au * Au ∈ Set.Ioo m M := by
  have hmem := add_componentBoundCoeff_mul_mem_Icc (Au := Au) hm' hM'
  exact ⟨lt_of_lt_of_le hm hmem.1, lt_of_le_of_lt hmem.2 hM⟩

end ComponentBounds

section ConcaveConvexCoeffDefs

variable {E : Type*} [Add E]

/-- Raw (unguarded) ratio for a lower bound `f(u) ≥ m` on a concave function `f`:
`max (min ((f uLO - m) / (f uLO - f (uLO + A))) 1) 0`. -/
noncomputable def rawConcaveBoundCoeff (f : E → ℝ) (m : ℝ) (uLO A : E) : ℝ :=
  max (min ((f uLO - m) / (f uLO - f (uLO + A))) 1) 0

/-- Definitional unfolding of `rawConcaveBoundCoeff`. -/
lemma rawConcaveBoundCoeff_def (f : E → ℝ) (m : ℝ) (uLO A : E) :
    rawConcaveBoundCoeff f m uLO A =
      max (min ((f uLO - m) / (f uLO - f (uLO + A))) 1) 0 := rfl

/-- Piecewise-guarded coefficient for a lower bound `f(u) ≥ m` on a concave function `f`:
returns `1` whenever `m ≤ f (uLO + A)`, and `rawConcaveBoundCoeff f m uLO A` otherwise. -/
noncomputable def concaveBoundCoeff (f : E → ℝ) (m : ℝ) (uLO A : E) : ℝ :=
  if m ≤ f (uLO + A) then 1 else rawConcaveBoundCoeff f m uLO A

/-- Definitional unfolding of `concaveBoundCoeff`. -/
lemma concaveBoundCoeff_def (f : E → ℝ) (m : ℝ) (uLO A : E) :
    concaveBoundCoeff f m uLO A =
      if m ≤ f (uLO + A) then 1 else rawConcaveBoundCoeff f m uLO A := rfl

/-- `rawConcaveBoundCoeff` always lies in `[0, 1]`. -/
theorem rawConcaveBoundCoeff_mem_Icc (f : E → ℝ) (m : ℝ) (uLO A : E) :
    rawConcaveBoundCoeff f m uLO A ∈ Set.Icc (0 : ℝ) 1 := by
  rw [rawConcaveBoundCoeff_def]
  exact ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩

/-- `concaveBoundCoeff` always lies in `[0, 1]`. -/
theorem concaveBoundCoeff_mem_Icc (f : E → ℝ) (m : ℝ) (uLO A : E) :
    concaveBoundCoeff f m uLO A ∈ Set.Icc (0 : ℝ) 1 := by
  rw [concaveBoundCoeff_def]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact rawConcaveBoundCoeff_mem_Icc f m uLO A

/-- Whenever `f (uLO + A) < m ≤ f uLO`, `rawConcaveBoundCoeff` simplifies to the exact secant
ratio `(f uLO - m) / (f uLO - f (uLO + A))`. -/
theorem rawConcaveBoundCoeff_eq_div_of_lt {f : E → ℝ} {m : ℝ} {uLO A : E}
    (hm : m ≤ f uLO) (hviol : f (uLO + A) < m) :
    rawConcaveBoundCoeff f m uLO A = (f uLO - m) / (f uLO - f (uLO + A)) := by
  have hden : 0 < f uLO - f (uLO + A) := by linarith
  have hle1 : (f uLO - m) / (f uLO - f (uLO + A)) ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hge0 : 0 ≤ (f uLO - m) / (f uLO - f (uLO + A)) := div_nonneg (sub_nonneg.mpr hm) hden.le
  rw [rawConcaveBoundCoeff_def, min_eq_left hle1, max_eq_left hge0]

/-- Affine secant bound for `rawConcaveBoundCoeff`: if `m ≤ f uLO`, then
`m ≤ (1 - k) * f uLO + k * f (uLO + A)` for `k = rawConcaveBoundCoeff f m uLO A`. -/
theorem affine_le_rawConcaveBoundCoeff {f : E → ℝ} {m : ℝ} {uLO A : E} (hm : m ≤ f uLO) :
    m ≤ (1 - rawConcaveBoundCoeff f m uLO A) * f uLO +
      rawConcaveBoundCoeff f m uLO A * f (uLO + A) := by
  by_cases hviol : f (uLO + A) < m
  · have hden : f uLO - f (uLO + A) ≠ 0 := by linarith
    rw [rawConcaveBoundCoeff_eq_div_of_lt hm hviol]
    have heq : (1 - (f uLO - m) / (f uLO - f (uLO + A))) * f uLO +
        (f uLO - m) / (f uLO - f (uLO + A)) * f (uLO + A) = m := by
      field_simp [hden]; ring
    rw [heq]
  · have hge : m ≤ f (uLO + A) := not_lt.mp hviol
    have hk := rawConcaveBoundCoeff_mem_Icc f m uLO A
    nlinarith [hk.1, hk.2]

/-- Affine secant bound for `concaveBoundCoeff`: if `m ≤ f uLO`, then
`m ≤ (1 - k) * f uLO + k * f (uLO + A)` for `k = concaveBoundCoeff f m uLO A`. -/
theorem affine_le_concaveBoundCoeff {f : E → ℝ} {m : ℝ} {uLO A : E} (hm : m ≤ f uLO) :
    m ≤ (1 - concaveBoundCoeff f m uLO A) * f uLO +
      concaveBoundCoeff f m uLO A * f (uLO + A) := by
  rw [concaveBoundCoeff_def]
  split_ifs with hge
  · linarith
  · exact affine_le_rawConcaveBoundCoeff hm

/-- Raw (unguarded) ratio for an upper bound `g(u) ≤ M` on a convex function `g`:
`max (min ((g uLO - M) / (g uLO - g (uLO + A))) 1) 0`. -/
noncomputable def rawConvexBoundCoeff (g : E → ℝ) (M : ℝ) (uLO A : E) : ℝ :=
  max (min ((g uLO - M) / (g uLO - g (uLO + A))) 1) 0

/-- Definitional unfolding of `rawConvexBoundCoeff`. -/
lemma rawConvexBoundCoeff_def (g : E → ℝ) (M : ℝ) (uLO A : E) :
    rawConvexBoundCoeff g M uLO A =
      max (min ((g uLO - M) / (g uLO - g (uLO + A))) 1) 0 := rfl

/-- Piecewise-guarded coefficient for an upper bound `g(u) ≤ M` on a convex function `g`:
returns `1` whenever `g (uLO + A) ≤ M`, and `rawConvexBoundCoeff g M uLO A` otherwise. -/
noncomputable def convexBoundCoeff (g : E → ℝ) (M : ℝ) (uLO A : E) : ℝ :=
  if g (uLO + A) ≤ M then 1 else rawConvexBoundCoeff g M uLO A

/-- Definitional unfolding of `convexBoundCoeff`. -/
lemma convexBoundCoeff_def (g : E → ℝ) (M : ℝ) (uLO A : E) :
    convexBoundCoeff g M uLO A =
      if g (uLO + A) ≤ M then 1 else rawConvexBoundCoeff g M uLO A := rfl

/-- Symmetry between `rawConvexBoundCoeff g M` and `rawConcaveBoundCoeff (-g) (-M)`. -/
theorem rawConvexBoundCoeff_eq_rawConcaveBoundCoeff_neg (g : E → ℝ) (M : ℝ) (uLO A : E) :
    rawConvexBoundCoeff g M uLO A = rawConcaveBoundCoeff (fun u ↦ -g u) (-M) uLO A := by
  rw [rawConvexBoundCoeff_def, rawConcaveBoundCoeff_def]
  have h1 : -g uLO - -M = -(g uLO - M) := by ring
  have h2 : -g uLO - -g (uLO + A) = -(g uLO - g (uLO + A)) := by ring
  rw [h1, h2, neg_div_neg_eq]

/-- Symmetry between `convexBoundCoeff g M` and `concaveBoundCoeff (-g) (-M)`. -/
theorem convexBoundCoeff_eq_concaveBoundCoeff_neg (g : E → ℝ) (M : ℝ) (uLO A : E) :
    convexBoundCoeff g M uLO A = concaveBoundCoeff (fun u ↦ -g u) (-M) uLO A := by
  rw [convexBoundCoeff_def, concaveBoundCoeff_def,
    rawConvexBoundCoeff_eq_rawConcaveBoundCoeff_neg]
  simp only [neg_le_neg_iff]

/-- `rawConvexBoundCoeff` always lies in `[0, 1]`. -/
theorem rawConvexBoundCoeff_mem_Icc (g : E → ℝ) (M : ℝ) (uLO A : E) :
    rawConvexBoundCoeff g M uLO A ∈ Set.Icc (0 : ℝ) 1 := by
  rw [rawConvexBoundCoeff_eq_rawConcaveBoundCoeff_neg]
  exact rawConcaveBoundCoeff_mem_Icc _ _ _ _

/-- `convexBoundCoeff` always lies in `[0, 1]`. -/
theorem convexBoundCoeff_mem_Icc (g : E → ℝ) (M : ℝ) (uLO A : E) :
    convexBoundCoeff g M uLO A ∈ Set.Icc (0 : ℝ) 1 := by
  rw [convexBoundCoeff_eq_concaveBoundCoeff_neg]
  exact concaveBoundCoeff_mem_Icc _ _ _ _

/-- Explicit secant formula for `convexBoundCoeff` when `g uLO ≤ M < g (uLO + A)`. -/
theorem convexBoundCoeff_eq_div_of_gt {g : E → ℝ} {M : ℝ} {uLO A : E}
    (hM : g uLO ≤ M) (hviol : M < g (uLO + A)) :
    convexBoundCoeff g M uLO A = (M - g uLO) / (g (uLO + A) - g uLO) := by
  rw [convexBoundCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hviol)]
  rw [rawConvexBoundCoeff_eq_rawConcaveBoundCoeff_neg,
    rawConcaveBoundCoeff_eq_div_of_lt (f := fun u ↦ -g u) (neg_le_neg hM) (neg_lt_neg hviol)]
  have h1 : -g uLO - -M = M - g uLO := by ring
  have h2 : -g uLO - -g (uLO + A) = g (uLO + A) - g uLO := by ring
  rw [h1, h2]

end ConcaveConvexCoeffDefs

section ConcaveConvexPreservation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Helper: any `k ∈ [0, 1]` satisfying the affine secant lower bound preserves a concave lower
bound `m ≤ f (uLO + k • A)`. -/
private lemma concave_add_smul_ge_of_affine {D : Set E} {f : E → ℝ} {m k : ℝ} {uLO A : E}
    (hf : ConcaveOn ℝ D f) (huLO : uLO ∈ D) (hadd : uLO + A ∈ D)
    (hk : k ∈ Set.Icc (0 : ℝ) 1) (haff : m ≤ (1 - k) * f uLO + k * f (uLO + A)) :
    m ≤ f (uLO + k • A) := by
  have hcomb : uLO + k • A = (1 - k) • uLO + k • (uLO + A) := by
    rw [sub_smul, one_smul, smul_add]; abel
  rw [hcomb]
  have hconc : (1 - k) * f uLO + k * f (uLO + A) ≤ f ((1 - k) • uLO + k • (uLO + A)) := by
    simpa [smul_eq_mul] using hf.2 huLO hadd (sub_nonneg.mpr hk.2) hk.1 (sub_add_cancel 1 k)
  exact haff.trans hconc

/-- Preservation of a concave lower bound `f(uLO + k • A) ≥ m` for `rawConcaveBoundCoeff`. -/
theorem concave_add_rawConcaveBoundCoeff_smul_ge {D : Set E} {f : E → ℝ} {m : ℝ} {uLO A : E}
    (hf : ConcaveOn ℝ D f) (huLO : uLO ∈ D) (hadd : uLO + A ∈ D) (hm : m ≤ f uLO) :
    m ≤ f (uLO + rawConcaveBoundCoeff f m uLO A • A) :=
  concave_add_smul_ge_of_affine hf huLO hadd (rawConcaveBoundCoeff_mem_Icc _ _ _ _)
    (affine_le_rawConcaveBoundCoeff hm)

/-- Preservation of a concave lower bound `f(uLO + k • A) ≥ m` for `concaveBoundCoeff`. -/
theorem concave_add_smul_ge {D : Set E} {f : E → ℝ} {m : ℝ} {uLO A : E}
    (hf : ConcaveOn ℝ D f) (huLO : uLO ∈ D) (hadd : uLO + A ∈ D) (hm : m ≤ f uLO) :
    m ≤ f (uLO + concaveBoundCoeff f m uLO A • A) :=
  concave_add_smul_ge_of_affine hf huLO hadd (concaveBoundCoeff_mem_Icc _ _ _ _)
    (affine_le_concaveBoundCoeff hm)

/-- Preservation of a convex upper bound `g(uLO + k • A) ≤ M` for `rawConvexBoundCoeff`. -/
theorem convex_add_rawConvexBoundCoeff_smul_le {D : Set E} {g : E → ℝ} {M : ℝ} {uLO A : E}
    (hg : ConvexOn ℝ D g) (huLO : uLO ∈ D) (hadd : uLO + A ∈ D) (hM : g uLO ≤ M) :
    g (uLO + rawConvexBoundCoeff g M uLO A • A) ≤ M := by
  rw [rawConvexBoundCoeff_eq_rawConcaveBoundCoeff_neg]
  exact neg_le_neg_iff.mp
    (concave_add_rawConcaveBoundCoeff_smul_ge hg.neg huLO hadd (neg_le_neg hM))

/-- Preservation of a convex upper bound `g(uLO + k • A) ≤ M` for `convexBoundCoeff`. -/
theorem convex_add_smul_le {D : Set E} {g : E → ℝ} {M : ℝ} {uLO A : E}
    (hg : ConvexOn ℝ D g) (huLO : uLO ∈ D) (hadd : uLO + A ∈ D) (hM : g uLO ≤ M) :
    g (uLO + convexBoundCoeff g M uLO A • A) ≤ M := by
  rw [convexBoundCoeff_eq_concaveBoundCoeff_neg]
  exact neg_le_neg_iff.mp (concave_add_smul_ge hg.neg huLO hadd (neg_le_neg hM))

/-- Exact agreement of `convexBoundCoeff` with the canonical
`NumericalAnalysis.DiscontinuousGalerkin.singleEntropyLimiterParam` evaluated on a Dirac point
mass when `g uLO ≤ M`. -/
theorem convexBoundCoeff_eq_singleEntropyLimiterParam_dirac
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} {M : ℝ} {uLO A : F} (hM : g uLO ≤ M) :
    convexBoundCoeff g M uLO A =
      NumericalAnalysis.DiscontinuousGalerkin.singleEntropyLimiterParam
        (MeasureTheory.Measure.dirac ()) Set.univ g uLO (fun _ ↦ uLO + A) M := by
  have hprof :
      NumericalAnalysis.DiscontinuousGalerkin.entropyScalingProfile
        (MeasureTheory.Measure.dirac ()) Set.univ g uLO (fun _ ↦ uLO + A) 1 = g (uLO + A) := by
    rw [NumericalAnalysis.DiscontinuousGalerkin.entropyScalingProfile_one]
    simp
  by_cases hle : g (uLO + A) ≤ M
  · rw [convexBoundCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd hle h,
      NumericalAnalysis.DiscontinuousGalerkin.singleEntropyLimiterParam_eq_one_of_le
        (by rwa [hprof])]
  · have hlt : M < g (uLO + A) := not_le.mp hle
    rw [convexBoundCoeff_eq_div_of_gt hM hlt,
      NumericalAnalysis.DiscontinuousGalerkin.singleEntropyLimiterParam_eq_div_of_lt
        (by rwa [hprof]), hprof]

/-- Explicit non-vacuous discrepancy witnesses for the unguarded concave and convex ratios:
1. Concave case (`f = id`, `m = 1`, `uLO = 2`): at `A = 1`, `f (uLO + A) = 3 ≥ m` is admissible
   (`concaveBoundCoeff = 1`), yet `rawConcaveBoundCoeff = 0`; at `A = 0`, the denominator
   vanishes (`(2 - 1) / 0 = 0`), giving `rawConcaveBoundCoeff = 0` while `concaveBoundCoeff = 1`.
2. Convex case (`g = id`, `M = 2`, `uLO = 1`): at `A = -1`, `g (uLO + A) = 0 ≤ M` is admissible
   (`convexBoundCoeff = 1`), yet `rawConvexBoundCoeff = 0`; at `A = 0`, the denominator vanishes,
   giving `rawConvexBoundCoeff = 0` while `convexBoundCoeff = 1`. -/
theorem rawBoundCoeff_unguarded_witnesses :
    ConcaveOn ℝ Set.univ (id : ℝ → ℝ) ∧ ConvexOn ℝ Set.univ (id : ℝ → ℝ) ∧
      rawConcaveBoundCoeff (id : ℝ → ℝ) 1 2 1 = 0 ∧
      concaveBoundCoeff (id : ℝ → ℝ) 1 2 1 = 1 ∧
      rawConcaveBoundCoeff (id : ℝ → ℝ) 1 2 0 = 0 ∧
      concaveBoundCoeff (id : ℝ → ℝ) 1 2 0 = 1 ∧
      rawConvexBoundCoeff (id : ℝ → ℝ) 2 1 (-1) = 0 ∧
      convexBoundCoeff (id : ℝ → ℝ) 2 1 (-1) = 1 ∧
      rawConvexBoundCoeff (id : ℝ → ℝ) 2 1 0 = 0 ∧
      convexBoundCoeff (id : ℝ → ℝ) 2 1 0 = 1 := by
  refine ⟨concaveOn_id convex_univ, convexOn_id convex_univ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [rawConcaveBoundCoeff_def, concaveBoundCoeff_def,
      rawConvexBoundCoeff_def, convexBoundCoeff_def] <;>
    norm_num

end ConcaveConvexPreservation

section SpecificEntropyPerspective

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- Conservative-from-specific-variable bijection `u(τ, y) = (τ⁻¹, τ⁻¹ • y)` mapping specific
volume `τ = 1 / ρ` and specific variables `y = m / ρ` back to conservative variables `(ρ, m)`. -/
noncomputable def specEntropyState (τ : ℝ) (y : Y) : ℝ × Y :=
  (τ⁻¹, τ⁻¹ • y)

/-- Definitional unfolding of `specEntropyState`. -/
lemma specEntropyState_def :
    specEntropyState (Y := Y) = fun τ y ↦ (τ⁻¹, τ⁻¹ • y) := rfl

/-- Evaluation formula for `specEntropyState`. -/
@[simp, grind =]
lemma specEntropyState_apply (τ : ℝ) (y : Y) :
    specEntropyState τ y = (τ⁻¹, τ⁻¹ • y) := rfl

/-- Specific-from-conservative bijection `w(ρ, m) = (ρ⁻¹, ρ⁻¹ • m)`. -/
noncomputable def primOfCons (U : ℝ × Y) : ℝ × Y :=
  (U.1⁻¹, U.1⁻¹ • U.2)

/-- Definitional unfolding of `primOfCons`. -/
lemma primOfCons_def :
    primOfCons (Y := Y) = fun U ↦ (U.1⁻¹, U.1⁻¹ • U.2) := rfl

/-- Evaluation formula for `primOfCons`. -/
@[simp, grind =]
lemma primOfCons_apply (U : ℝ × Y) :
    primOfCons U = (U.1⁻¹, U.1⁻¹ • U.2) := rfl

/-- Left inverse: `specEntropyState` followed by `primOfCons` is the identity on `τ ≠ 0`. -/
theorem primOfCons_specEntropyState {τ : ℝ} (hτ : τ ≠ 0) (y : Y) :
    primOfCons (specEntropyState τ y) = (τ, y) := by
  ext
  · simp [primOfCons_apply, specEntropyState_apply]
  · simp [primOfCons_apply, specEntropyState_apply, smul_smul, mul_inv_cancel₀ hτ]

/-- Right inverse: `primOfCons` followed by `specEntropyState` is the identity on `U.1 ≠ 0`. -/
theorem specEntropyState_primOfCons {U : ℝ × Y} (hρ : U.1 ≠ 0) :
    specEntropyState (primOfCons U).1 (primOfCons U).2 = U := by
  ext
  · simp [primOfCons_apply, specEntropyState_apply]
  · simp [primOfCons_apply, specEntropyState_apply, smul_smul, mul_inv_cancel₀ hρ]

/-- Specific entropy `s(τ, y) = -τ * η(τ⁻¹, τ⁻¹ • y)` induced by a conservative entropy `η`
via perspective transformation. -/
noncomputable def specEntropyOfConvex (η : ℝ × Y → ℝ) (w : ℝ × Y) : ℝ :=
  -w.1 * η (specEntropyState w.1 w.2)

/-- Definitional unfolding of `specEntropyOfConvex`. -/
lemma specEntropyOfConvex_def (η : ℝ × Y → ℝ) :
    specEntropyOfConvex η = fun w ↦ -w.1 * η (specEntropyState w.1 w.2) := rfl

/-- Evaluation formula for `specEntropyOfConvex`. -/
@[simp, grind =]
lemma specEntropyOfConvex_apply (η : ℝ × Y → ℝ) (w : ℝ × Y) :
    specEntropyOfConvex η w = -w.1 * η (specEntropyState w.1 w.2) := rfl

/-- **Perspective concavity theorem**:
if `η` is convex on a convex domain `D ⊆ ℝ × Y`, then the specific entropy
`s(τ, y) = -τ * η(τ⁻¹, τ⁻¹ • y)` is concave on
`{ w : ℝ × Y | 0 < w.1 ∧ specEntropyState w.1 w.2 ∈ D }`. -/
theorem concaveOn_perspective {D : Set (ℝ × Y)} {η : ℝ × Y → ℝ} (hη : ConvexOn ℝ D η) :
    ConcaveOn ℝ {w : ℝ × Y | 0 < w.1 ∧ specEntropyState w.1 w.2 ∈ D}
      (specEntropyOfConvex η) := by
  set W : Set (ℝ × Y) := {w : ℝ × Y | 0 < w.1 ∧ specEntropyState w.1 w.2 ∈ D}
  have hcomb_eq : ∀ {w₁ w₂ : ℝ × Y} {a b : ℝ},
      0 < w₁.1 → 0 < w₂.1 → 0 ≤ a → 0 ≤ b → a + b = 1 →
      let τ := a * w₁.1 + b * w₂.1
      let lam₁ := a * w₁.1 / τ
      let lam₂ := b * w₂.1 / τ
      0 < τ ∧ 0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧ lam₁ + lam₂ = 1 ∧
        specEntropyState (a • w₁ + b • w₂).1 (a • w₁ + b • w₂).2 =
          lam₁ • specEntropyState w₁.1 w₁.2 + lam₂ • specEntropyState w₂.1 w₂.2 := by
    intro w₁ w₂ a b hw₁ hw₂ ha hb hab
    dsimp only
    have hτ : 0 < a * w₁.1 + b * w₂.1 := by
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hw₂
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hw₁) (mul_nonneg hb hw₂.le)
    refine ⟨hτ, div_nonneg (mul_nonneg ha hw₁.le) hτ.le, div_nonneg (mul_nonneg hb hw₂.le) hτ.le,
      by rw [← add_div, div_self hτ.ne'], ?_⟩
    ext
    · simp only [specEntropyState_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp [hw₁.ne', hw₂.ne', hτ.ne']
      linarith
    · simp only [specEntropyState_apply, Prod.snd_add, Prod.smul_snd, Prod.fst_add,
        Prod.smul_fst, smul_eq_mul, smul_add, smul_smul]
      have hc1 : a * w₁.1 / (a * w₁.1 + b * w₂.1) * w₁.1⁻¹ = (a * w₁.1 + b * w₂.1)⁻¹ * a := by
        field_simp [hw₁.ne', hτ.ne']
      have hc2 : b * w₂.1 / (a * w₁.1 + b * w₂.1) * w₂.1⁻¹ = (a * w₁.1 + b * w₂.1)⁻¹ * b := by
        field_simp [hw₂.ne', hτ.ne']
      rw [hc1, hc2]
  have hW : Convex ℝ W := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    rcases hcomb_eq hw₁.1 hw₂.1 ha hb hab with ⟨hτ, hlam₁, hlam₂, hlam_sum, heq⟩
    exact ⟨hτ, by rw [heq]; exact hη.1 hw₁.2 hw₂.2 hlam₁ hlam₂ hlam_sum⟩
  refine ⟨hW, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
  rcases hcomb_eq hw₁.1 hw₂.1 ha hb hab with ⟨hτ, hlam₁, hlam₂, hlam_sum, heq⟩
  have hconv := hη.2 hw₁.2 hw₂.2 hlam₁ hlam₂ hlam_sum
  rw [← heq] at hconv
  simp only [specEntropyOfConvex_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hconv ⊢
  have hmul := mul_le_mul_of_nonneg_left hconv hτ.le
  have hlhs : (a * w₁.1 + b * w₂.1) *
      (a * w₁.1 / (a * w₁.1 + b * w₂.1) * η (specEntropyState w₁.1 w₁.2) +
        b * w₂.1 / (a * w₁.1 + b * w₂.1) * η (specEntropyState w₂.1 w₂.2)) =
      a * w₁.1 * η (specEntropyState w₁.1 w₁.2) + b * w₂.1 * η (specEntropyState w₂.1 w₂.2) := by
    field_simp [hτ.ne']
  linarith

/-- Exact density-weighted transport coefficient `k = ϑ ρ_LO / (ρ_LO + (1 - ϑ) A_ρ)` converting a
specific-variable convex combination weight `ϑ ∈ [0, 1]` back to conservative space. -/
noncomputable def specificEntropyCoeff (ϑ ρLO Aρ : ℝ) : ℝ :=
  ϑ * ρLO / (ρLO + (1 - ϑ) * Aρ)

/-- Definitional unfolding of `specificEntropyCoeff`. -/
lemma specificEntropyCoeff_def (ϑ ρLO Aρ : ℝ) :
    specificEntropyCoeff ϑ ρLO Aρ = ϑ * ρLO / (ρLO + (1 - ϑ) * Aρ) := rfl

/-- Positivity of the denominator `ρLO + (1 - ϑ) * Aρ` for `0 < ρLO`, `0 < ρLO + Aρ`, and
`ϑ ∈ [0, 1]`. -/
theorem specificEntropyCoeff_denom_pos {ϑ ρLO Aρ : ℝ} (hρLO : 0 < ρLO)
    (hρHO : 0 < ρLO + Aρ) (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) :
    0 < ρLO + (1 - ϑ) * Aρ := by
  have heq : ρLO + (1 - ϑ) * Aρ = ϑ * ρLO + (1 - ϑ) * (ρLO + Aρ) := by ring
  rw [heq]
  rcases hϑ.1.eq_or_lt with h0 | h0
  · rw [← h0]; linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos h0 hρLO)
      (mul_nonneg (sub_nonneg.mpr hϑ.2) hρHO.le)

/-- For `0 < ρLO`, `0 < ρLO + Aρ`, and `ϑ ∈ [0, 1]`, `specificEntropyCoeff ϑ ρLO Aρ ∈ [0, 1]`. -/
theorem specificEntropyCoeff_mem_Icc {ϑ ρLO Aρ : ℝ} (hρLO : 0 < ρLO)
    (hρHO : 0 < ρLO + Aρ) (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) :
    specificEntropyCoeff ϑ ρLO Aρ ∈ Set.Icc (0 : ℝ) 1 := by
  have hden := specificEntropyCoeff_denom_pos hρLO hρHO hϑ
  rw [specificEntropyCoeff_def]
  refine ⟨div_nonneg (mul_nonneg hϑ.1 hρLO.le) hden.le, (div_le_one hden).mpr ?_⟩
  have hsub : ρLO + (1 - ϑ) * Aρ - ϑ * ρLO = (1 - ϑ) * (ρLO + Aρ) := by ring
  have hnonneg : 0 ≤ (1 - ϑ) * (ρLO + Aρ) := mul_nonneg (sub_nonneg.mpr hϑ.2) hρHO.le
  linarith

/-- Positivity of the transported density `ρLO + specificEntropyCoeff ϑ ρLO Aρ * Aρ`. -/
theorem density_add_specificEntropyCoeff_pos {ϑ ρLO Aρ : ℝ} (hρLO : 0 < ρLO)
    (hρHO : 0 < ρLO + Aρ) (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) :
    0 < ρLO + specificEntropyCoeff ϑ ρLO Aρ * Aρ := by
  have hden := specificEntropyCoeff_denom_pos hρLO hρHO hϑ
  have hid : ρLO + specificEntropyCoeff ϑ ρLO Aρ * Aρ =
      ρLO * (ρLO + Aρ) / (ρLO + (1 - ϑ) * Aρ) := by
    rw [specificEntropyCoeff_def]; field_simp [hden.ne']; ring
  rw [hid]
  exact div_pos (mul_pos hρLO hρHO) hden

/-- Scalar reduction (`ρLO = 1`, `Aρ = 0`): `specificEntropyCoeff ϑ 1 0 = ϑ`. -/
@[simp]
theorem specificEntropyCoeff_scalar (ϑ : ℝ) : specificEntropyCoeff ϑ 1 0 = ϑ := by
  rw [specificEntropyCoeff_def]; ring

/-- **Exact algebraic transport theorem**:
for `0 < uLO.1`, `0 < (uLO + A).1`, and `ϑ ∈ [0, 1]`, setting
`k = specificEntropyCoeff ϑ uLO.1 A.1 = ϑ ρ_LO / (ρ_LO + (1 - ϑ) A_ρ)` yields the exact identity
`uLO + k • A = specEntropyState ((1 - ϑ) • primOfCons uLO + ϑ • primOfCons (uLO + A))`. -/
theorem add_specificEntropyCoeff_smul_eq_specEntropyState {uLO A : ℝ × Y} {ϑ : ℝ}
    (hρLO : 0 < uLO.1) (hρHO : 0 < (uLO + A).1) (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) :
    let k := specificEntropyCoeff ϑ uLO.1 A.1
    let w := (1 - ϑ) • primOfCons uLO + ϑ • primOfCons (uLO + A)
    uLO + k • A = specEntropyState w.1 w.2 := by
  intro k w
  have hρHO' : 0 < uLO.1 + A.1 := hρHO
  have hden : 0 < uLO.1 + (1 - ϑ) * A.1 := specificEntropyCoeff_denom_pos hρLO hρHO' hϑ
  have hw1 : w.1 = (uLO.1 + (1 - ϑ) * A.1) / (uLO.1 * (uLO.1 + A.1)) := by
    simp only [w, primOfCons_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp [hρLO.ne', hρHO'.ne']
    ring
  have hw1_inv : w.1⁻¹ = uLO.1 * (uLO.1 + A.1) / (uLO.1 + (1 - ϑ) * A.1) := by
    rw [hw1, inv_div]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, specEntropyState_apply, hw1_inv,
      k, specificEntropyCoeff_def]
    field_simp [hden.ne']
    ring
  · rw [Prod.snd_add, Prod.smul_snd, specEntropyState_apply, hw1_inv]
    simp only [w, primOfCons_apply, Prod.fst_add, Prod.snd_add, Prod.smul_snd,
      smul_add, smul_smul, k, specificEntropyCoeff_def]
    have h1 : uLO.1 * (uLO.1 + A.1) / (uLO.1 + (1 - ϑ) * A.1) * ((1 - ϑ) * uLO.1⁻¹) =
        (1 - ϑ) * (uLO.1 + A.1) / (uLO.1 + (1 - ϑ) * A.1) := by
      field_simp [hρLO.ne', hden.ne']
    have h2 : uLO.1 * (uLO.1 + A.1) / (uLO.1 + (1 - ϑ) * A.1) * (ϑ * (uLO.1 + A.1)⁻¹) =
        ϑ * uLO.1 / (uLO.1 + (1 - ϑ) * A.1) := by
      field_simp [hρHO'.ne', hden.ne']
    have hc1 : (1 - ϑ) * (uLO.1 + A.1) / (uLO.1 + (1 - ϑ) * A.1) +
        ϑ * uLO.1 / (uLO.1 + (1 - ϑ) * A.1) = 1 := by
      rw [← add_div, show (1 - ϑ) * (uLO.1 + A.1) + ϑ * uLO.1 = uLO.1 + (1 - ϑ) * A.1 by ring,
        div_self hden.ne']
    rw [h1, h2, ← add_assoc, ← add_smul, hc1, one_smul]

/-- Helper for specific-entropy preservation from any `ϑ ∈ [0, 1]` satisfying the concave lower
bound in specific variables. -/
private lemma specEntropy_transport_of_bound {η : ℝ × Y → ℝ} {m ϑ : ℝ}
    {uLO A : ℝ × Y} (hρLO : 0 < uLO.1) (hρHO : 0 < (uLO + A).1) (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1)
    (hs_ge : m ≤ specEntropyOfConvex η
      (primOfCons uLO + ϑ • (primOfCons (uLO + A) - primOfCons uLO))) :
    m ≤ specEntropyOfConvex η (primOfCons (uLO + specificEntropyCoeff ϑ uLO.1 A.1 • A)) := by
  have hw_comb : primOfCons uLO + ϑ • (primOfCons (uLO + A) - primOfCons uLO) =
      (1 - ϑ) • primOfCons uLO + ϑ • primOfCons (uLO + A) := by
    rw [smul_sub, sub_smul, one_smul]; abel
  have htr := add_specificEntropyCoeff_smul_eq_specEntropyState hρLO hρHO hϑ
  have hw_pos : 0 < ((1 - ϑ) • primOfCons uLO + ϑ • primOfCons (uLO + A)).1 := by
    have hden := specificEntropyCoeff_denom_pos hρLO hρHO hϑ
    have heq : ((1 - ϑ) • primOfCons uLO + ϑ • primOfCons (uLO + A)).1 =
        (uLO.1 + (1 - ϑ) * A.1) / (uLO.1 * (uLO.1 + A.1)) := by
      simp only [primOfCons_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp [hρLO.ne', (show uLO.1 + A.1 ≠ 0 from hρHO.ne')]; ring
    rw [heq]
    exact div_pos hden (mul_pos hρLO hρHO)
  rw [htr, primOfCons_specEntropyState hw_pos.ne']
  rwa [hw_comb] at hs_ge

/-- Specific-entropy lower-bound preservation under conservative updates using
`specificEntropyCoeff` and the piecewise-guarded `concaveBoundCoeff`. -/
theorem specEntropy_add_specificEntropyCoeff_ge {D : Set (ℝ × Y)} {η : ℝ × Y → ℝ} {m : ℝ}
    {uLO A : ℝ × Y} (hη : ConvexOn ℝ D η)
    (hρLO : 0 < uLO.1) (hρHO : 0 < (uLO + A).1)
    (huLO : uLO ∈ D) (hadd : uLO + A ∈ D)
    (hm : m ≤ specEntropyOfConvex η (primOfCons uLO)) :
    let wLO := primOfCons uLO
    let dW := primOfCons (uLO + A) - primOfCons uLO
    let ϑ := concaveBoundCoeff (specEntropyOfConvex η) m wLO dW
    let k := specificEntropyCoeff ϑ uLO.1 A.1
    m ≤ specEntropyOfConvex η (primOfCons (uLO + k • A)) := by
  intro wLO dW ϑ k
  have hwLO : wLO ∈ {w : ℝ × Y | 0 < w.1 ∧ specEntropyState w.1 w.2 ∈ D} :=
    ⟨inv_pos.mpr hρLO, by rw [specEntropyState_primOfCons hρLO.ne']; exact huLO⟩
  have hwHO : wLO + dW ∈ {w : ℝ × Y | 0 < w.1 ∧ specEntropyState w.1 w.2 ∈ D} := by
    rw [show wLO + dW = primOfCons (uLO + A) from add_sub_cancel _ _]
    exact ⟨inv_pos.mpr hρHO, by rw [specEntropyState_primOfCons hρHO.ne']; exact hadd⟩
  exact specEntropy_transport_of_bound hρLO hρHO (concaveBoundCoeff_mem_Icc _ _ _ _)
    (concave_add_smul_ge (concaveOn_perspective hη) hwLO hwHO hm)

/-- Specific-entropy lower-bound preservation under conservative updates using
`specificEntropyCoeff` and the unguarded `rawConcaveBoundCoeff`. -/
theorem specEntropy_add_rawSpecificEntropyCoeff_ge {D : Set (ℝ × Y)} {η : ℝ × Y → ℝ} {m : ℝ}
    {uLO A : ℝ × Y} (hη : ConvexOn ℝ D η)
    (hρLO : 0 < uLO.1) (hρHO : 0 < (uLO + A).1)
    (huLO : uLO ∈ D) (hadd : uLO + A ∈ D)
    (hm : m ≤ specEntropyOfConvex η (primOfCons uLO)) :
    let wLO := primOfCons uLO
    let dW := primOfCons (uLO + A) - primOfCons uLO
    let ϑ := rawConcaveBoundCoeff (specEntropyOfConvex η) m wLO dW
    let k := specificEntropyCoeff ϑ uLO.1 A.1
    m ≤ specEntropyOfConvex η (primOfCons (uLO + k • A)) := by
  intro wLO dW ϑ k
  have hwLO : wLO ∈ {w : ℝ × Y | 0 < w.1 ∧ specEntropyState w.1 w.2 ∈ D} :=
    ⟨inv_pos.mpr hρLO, by rw [specEntropyState_primOfCons hρLO.ne']; exact huLO⟩
  have hwHO : wLO + dW ∈ {w : ℝ × Y | 0 < w.1 ∧ specEntropyState w.1 w.2 ∈ D} := by
    rw [show wLO + dW = primOfCons (uLO + A) from add_sub_cancel _ _]
    exact ⟨inv_pos.mpr hρHO, by rw [specEntropyState_primOfCons hρHO.ne']; exact hadd⟩
  exact specEntropy_transport_of_bound hρLO hρHO (rawConcaveBoundCoeff_mem_Icc _ _ _ _)
    (concave_add_rawConcaveBoundCoeff_smul_ge (concaveOn_perspective hη) hwLO hwHO hm)

/-- Specialization to compressible Euler: `specEntropyOfConvex (eulerMathEntropy γ)` evaluated
at `primOfCons U` recovers `eulerPhysicalSpecificEntropy γ U` for `U.1 ≠ 0`. -/
theorem specEntropyOfConvex_eulerMathEntropy_eq {d : ℕ} (γ : ℝ)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hρ : U.1 ≠ 0) :
    specEntropyOfConvex (eulerMathEntropy γ) (primOfCons U) =
      eulerPhysicalSpecificEntropy γ U := by
  rw [specEntropyOfConvex_apply, specEntropyState_primOfCons hρ, primOfCons_apply,
    eulerMathEntropy_eq_neg_mul_physicalSpecificEntropy]
  field_simp [hρ]

end SpecificEntropyPerspective

section DiscreteEntropyAndSequential

/-- Discrete entropy inequality RHS budget `m = η(uPrev) - (dt / M) * Q_LO`. -/
noncomputable def discreteEntropyBudget {E : Type*} (η : E → ℝ) (uPrev : E)
    (dt massEntry QLO : ℝ) : ℝ :=
  η uPrev - (dt / massEntry) * QLO

/-- Definitional unfolding of `discreteEntropyBudget`. -/
lemma discreteEntropyBudget_def {E : Type*} (η : E → ℝ) (uPrev : E) (dt massEntry QLO : ℝ) :
    discreteEntropyBudget η uPrev dt massEntry QLO = η uPrev - (dt / massEntry) * QLO := rfl

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Discrete entropy inequality preservation: if `η` is convex on `D`, `uLO, uLO + A ∈ D`, and
`η uLO ≤ discreteEntropyBudget η uPrev dt massEntry QLO`, then both the piecewise-guarded and
raw coefficients preserve the discrete entropy inequality. -/
theorem discreteEntropy_limited_le {D : Set E} {η : E → ℝ} {uPrev uLO A : E}
    {dt massEntry QLO : ℝ}
    (hη : ConvexOn ℝ D η) (huLO : uLO ∈ D) (hadd : uLO + A ∈ D)
    (hLO : η uLO ≤ discreteEntropyBudget η uPrev dt massEntry QLO) :
    let m := discreteEntropyBudget η uPrev dt massEntry QLO
    η (uLO + convexBoundCoeff η m uLO A • A) ≤ m ∧
      η (uLO + rawConvexBoundCoeff η m uLO A • A) ≤ m :=
  ⟨convex_add_smul_le hη huLO hadd hLO, convex_add_rawConvexBoundCoeff_smul_le hη huLO hadd hLO⟩

/-- **Sequential limiting theorem**:
if `D₁, D₂` are convex, `uLO ∈ D₁ ∩ D₂ ∩ D₃`, and nested step fractions satisfy
`0 ≤ k₃ ≤ k₂ ≤ k₁` with `uLO + k₁ • A ∈ D₁`, `uLO + k₂ • A ∈ D₂`, and `uLO + k₃ • A ∈ D₃`, then
the final limited state `uLO + k₃ • A` simultaneously belongs to `D₁ ∩ D₂ ∩ D₃`. -/
theorem sequential_limiting_mem_inter {D₁ D₂ D₃ : Set E}
    (hD₁ : Convex ℝ D₁) (hD₂ : Convex ℝ D₂)
    {uLO A : E} {k₁ k₂ k₃ : ℝ}
    (huLO : uLO ∈ D₁ ∩ D₂ ∩ D₃)
    (hk₃ : 0 ≤ k₃) (hk₃₂ : k₃ ≤ k₂) (hk₂₁ : k₂ ≤ k₁)
    (h1 : uLO + k₁ • A ∈ D₁) (h2 : uLO + k₂ • A ∈ D₂) (h3 : uLO + k₃ • A ∈ D₃) :
    uLO + k₃ • A ∈ D₁ ∩ D₂ ∩ D₃ := by
  have shrink : ∀ {D : Set E}, Convex ℝ D → uLO ∈ D → ∀ {k k' : ℝ},
      0 ≤ k' → k' ≤ k → uLO + k • A ∈ D → uLO + k' • A ∈ D := by
    intro D hD hu k k' hk' hkk' hkD
    by_cases hk0 : k = 0
    · have hk'0 : k' = 0 := le_antisymm (hkk'.trans_eq hk0) hk'
      simpa [hk'0] using hu
    · have hkpos : 0 < k := lt_of_le_of_ne (hk'.trans hkk') (Ne.symm hk0)
      set t := k' / k
      have hrew : uLO + k' • A = (1 - t) • uLO + t • (uLO + k • A) := by
        rw [smul_add, smul_smul, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
        congr 1; simp only [t, div_mul_cancel₀ _ hkpos.ne']
      rw [hrew]
      exact hD hu hkD (sub_nonneg.mpr ((div_le_one hkpos).mpr hkk'))
        (div_nonneg hk' hkpos.le) (sub_add_cancel 1 t)
  exact ⟨⟨shrink hD₁ huLO.1.1 hk₃ (hk₃₂.trans hk₂₁) h1,
    shrink hD₂ huLO.1.2 hk₃ hk₃₂ h2⟩, h3⟩

/-- Instantiation of sequential limiting to the 3-stage compressible Euler constraint sequence
(density `ρ ≥ ρMin`, internal energy `e ≥ eMin`, and specific entropy `s_phys ≥ s₀`). -/
theorem euler_sequential_limiting_mem {d : ℕ} {γ ρMin eMin s₀ : ℝ}
    {uLO A : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} {k₁ k₂ k₃ : ℝ}
    (huLO : uLO ∈ eulerDensityGeSet d ρMin ∩ eulerInternalEnergyGeSet d eMin ∩
      eulerSpecificEntropyGeSet d γ s₀)
    (hk₃ : 0 ≤ k₃) (hk₃₂ : k₃ ≤ k₂) (hk₂₁ : k₂ ≤ k₁)
    (h1 : uLO + k₁ • A ∈ eulerDensityGeSet d ρMin)
    (h2 : uLO + k₂ • A ∈ eulerInternalEnergyGeSet d eMin)
    (h3 : uLO + k₃ • A ∈ eulerSpecificEntropyGeSet d γ s₀) :
    uLO + k₃ • A ∈ eulerDensityGeSet d ρMin ∩ eulerInternalEnergyGeSet d eMin ∩
      eulerSpecificEntropyGeSet d γ s₀ :=
  sequential_limiting_mem_inter
    (convex_eulerDensityGe d ρMin) (convex_eulerInternalEnergyGe d eMin)
    huLO hk₃ hk₃₂ hk₂₁ h1 h2 h3

/-- Constructive 3-stage sequential Euler limiter: starting from an arbitrary flux `A` (even when
`uLO + A` violates density, internal energy, and specific entropy simultaneously), stage 1 limits
density `ρ ≥ ρMin > 0` via `componentBoundCoeff`, stage 2 limits specific internal energy
`e ≥ eMin > 0` via `concaveBoundCoeff` over `{ U | 0 < U.1 }`, and stage 3 limits physical
specific entropy `s_phys ≥ s₀` via `specificEntropyCoeff`, yielding a step fraction
`k₃ ∈ [0, 1]` that preserves all three Euler invariant domains simultaneously. -/
theorem euler_three_stage_constructive_mem {d : ℕ} {γ ρMin eMin s₀ : ℝ}
    (hγ : 1 < γ) (hρMin : 0 < ρMin) (heMin : 0 < eMin)
    {uLO A : ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (huLO : uLO ∈ eulerDensityGeSet d ρMin ∩ eulerInternalEnergyGeSet d eMin ∩
      eulerSpecificEntropyGeSet d γ s₀) :
    let k₁ := componentBoundCoeff ρMin (max uLO.1 (uLO.1 + A.1)) uLO.1 A.1
    let f₂ : ℝ × EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
      fun U ↦ internalEnergyOfCons U - eMin * U.1
    let θ₂ := concaveBoundCoeff f₂ 0 uLO (k₁ • A)
    let k₂ := θ₂ * k₁
    let wLO := primOfCons uLO
    let dW := primOfCons (uLO + k₂ • A) - wLO
    let ϑ₃ := concaveBoundCoeff (specEntropyOfConvex (eulerMathEntropy γ)) s₀ wLO dW
    let k₃ := specificEntropyCoeff ϑ₃ uLO.1 (k₂ • A).1 * k₂
    k₃ ∈ Set.Icc (0 : ℝ) 1 ∧
      uLO + k₃ • A ∈ eulerDensityGeSet d ρMin ∩ eulerInternalEnergyGeSet d eMin ∩
        eulerSpecificEntropyGeSet d γ s₀ := by
  intro k₁ f₂ θ₂ k₂ wLO dW ϑ₃ k₃
  have hk₁ : k₁ ∈ Set.Icc (0 : ℝ) 1 :=
    componentBoundCoeff_mem_Icc huLO.1.1.2 (le_max_left _ _)
  have hρ₁ : ρMin ≤ (uLO + k₁ • A).1 :=
    (add_componentBoundCoeff_mul_mem_Icc huLO.1.1.2 (le_max_left _ _)).1
  have hρLO_pos : 0 < uLO.1 := hρMin.trans_le huLO.1.1.2
  have hρ₁_pos : 0 < (uLO + k₁ • A).1 := hρMin.trans_le hρ₁
  have hf₂_conc : ConcaveOn ℝ {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ | 0 < U.1} f₂ := by
    refine ⟨(concaveOn_internalEnergyOfCons_posDensity d).1, fun U₁ hU₁ U₂ hU₂ a b ha hb hab ↦ ?_⟩
    have hc := (concaveOn_internalEnergyOfCons_posDensity d).2 hU₁ hU₂ ha hb hab
    simp only [f₂, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hc ⊢
    linarith
  have hθ₂ : θ₂ ∈ Set.Icc (0 : ℝ) 1 := concaveBoundCoeff_mem_Icc _ _ _ _
  have hf₂_LO : 0 ≤ f₂ uLO := sub_nonneg.mpr huLO.1.2.2
  have hf₂_k₂ : 0 ≤ f₂ (uLO + k₂ • A) := by
    have h := concave_add_smul_ge hf₂_conc hρLO_pos hρ₁_pos hf₂_LO
    rwa [smul_smul] at h
  have hρ₂ : ρMin ≤ (uLO + k₂ • A).1 := by
    have hcomb : (uLO + k₂ • A).1 = (1 - θ₂) * uLO.1 + θ₂ * (uLO + k₁ • A).1 := by
      simp only [k₂, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    rw [hcomb]
    nlinarith [huLO.1.1.2, hρ₁, hθ₂.1, hθ₂.2]
  have hρ₂_pos : 0 < (uLO + k₂ • A).1 := hρMin.trans_le hρ₂
  have he₂ : eMin * (uLO + k₂ • A).1 ≤ internalEnergyOfCons (uLO + k₂ • A) :=
    sub_nonneg.mp hf₂_k₂
  have hadm₂ : uLO + k₂ • A ∈ eulerAdmissibleSet d := by
    rw [mem_eulerAdmissibleSet_iff]
    exact ⟨hρ₂_pos, lt_of_lt_of_le (mul_pos heMin hρ₂_pos)
      (by simpa [internalEnergyOfCons_def, kineticEnergyOfCons_def] using he₂)⟩
  have hϑ₃ : ϑ₃ ∈ Set.Icc (0 : ℝ) 1 := concaveBoundCoeff_mem_Icc _ _ _ _
  have hks_mem : specificEntropyCoeff ϑ₃ uLO.1 (k₂ • A).1 ∈ Set.Icc (0 : ℝ) 1 :=
    specificEntropyCoeff_mem_Icc hρLO_pos hρ₂_pos hϑ₃
  have hk₂_nonneg : 0 ≤ k₂ := mul_nonneg hθ₂.1 hk₁.1
  have hk₂_le1 : k₂ ≤ 1 := (mul_le_of_le_one_left hk₁.1 hθ₂.2).trans hk₁.2
  have hk₃_nonneg : 0 ≤ k₃ := mul_nonneg hks_mem.1 hk₂_nonneg
  have hk₃_le_k₂ : k₃ ≤ k₂ := mul_le_of_le_one_left hk₂_nonneg hks_mem.2
  have hk₃_le1 : k₃ ≤ 1 := hk₃_le_k₂.trans hk₂_le1
  have hadm₃ : uLO + k₃ • A ∈ eulerAdmissibleSet d := by
    have hrew : uLO + k₃ • A = (1 - specificEntropyCoeff ϑ₃ uLO.1 (k₂ • A).1) • uLO +
        specificEntropyCoeff ϑ₃ uLO.1 (k₂ • A).1 • (uLO + k₂ • A) := by
      simp only [k₃, smul_add, smul_smul, sub_smul, one_smul]; abel
    rw [hrew]
    exact convex_eulerAdmissibleSet d huLO.1.1.1 hadm₂
      (sub_nonneg.mpr hks_mem.2) hks_mem.1 (sub_add_cancel _ _)
  have hsLO : s₀ ≤ specEntropyOfConvex (eulerMathEntropy γ) (primOfCons uLO) := by
    rw [specEntropyOfConvex_eulerMathEntropy_eq γ hρLO_pos.ne']
    exact huLO.2.2
  have hs₃ : s₀ ≤ eulerPhysicalSpecificEntropy γ (uLO + k₃ • A) := by
    have h := specEntropy_add_specificEntropyCoeff_ge
      (strictConvexOn_eulerMathEntropy (d := d) hγ).convexOn
      hρLO_pos hρ₂_pos huLO.1.1.1 hadm₂ hsLO
    dsimp only at h
    have hrew : uLO + specificEntropyCoeff ϑ₃ uLO.1 (k₂ • A).1 • (k₂ • A) = uLO + k₃ • A := by
      simp only [k₃, smul_smul]
    rw [hrew, specEntropyOfConvex_eulerMathEntropy_eq γ
      (mem_eulerAdmissibleSet_iff.mp hadm₃).1.ne'] at h
    exact h
  have h1_mem : uLO + k₂ • A ∈ eulerDensityGeSet d ρMin := ⟨hadm₂, hρ₂⟩
  have h2_mem : uLO + k₂ • A ∈ eulerInternalEnergyGeSet d eMin := ⟨hadm₂, he₂⟩
  have h3_mem : uLO + k₃ • A ∈ eulerSpecificEntropyGeSet d γ s₀ := ⟨hadm₃, hs₃⟩
  exact ⟨⟨hk₃_nonneg, hk₃_le1⟩,
    euler_sequential_limiting_mem huLO hk₃_nonneg hk₃_le_k₂ le_rfl h1_mem h2_mem h3_mem⟩

/-- Coupling sequential Euler limiting with `limitedUpdate_mem_domain`: if every stencil neighbor
satisfies the 3-stage Euler constraints at `k i j`, the convex-limited update preserves density,
internal energy, and physical specific entropy simultaneously. -/
theorem limitedUpdate_euler_three_stage_mem {ι : Type*} {d : ℕ} {γ ρMin eMin s₀ : ℝ}
    (hγ : 1 < γ) {mass : ι → ℝ} {dt : ℝ} {stencil : ι → Finset ι}
    {uLO : ι → ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    {A : ι → ι → ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    {k l α : ι → ι → ℝ} {i : ι}
    (huLO : uLO i ∈ eulerDensityGeSet d ρMin ∩ eulerInternalEnergyGeSet d eMin ∩
      eulerSpecificEntropyGeSet d γ s₀)
    (hα_pos : ∀ j ∈ stencil i, 0 < α i j) (hα_sum : ∑ j ∈ stencil i, α i j = 1)
    (hk_nonneg : ∀ j ∈ stencil i, 0 ≤ k i j)
    (htent : ∀ j ∈ stencil i, tentativeContribution mass dt uLO A k i j ∈
      eulerDensityGeSet d ρMin ∩ eulerInternalEnergyGeSet d eMin ∩
        eulerSpecificEntropyGeSet d γ s₀)
    (hl_bounds : ∀ j ∈ stencil i, 0 ≤ l i j ∧ l i j ≤ α i j * k i j) :
    limitedUpdate mass dt stencil uLO A l i ∈
      eulerDensityGeSet d ρMin ∩ eulerInternalEnergyGeSet d eMin ∩
        eulerSpecificEntropyGeSet d γ s₀ := by
  have hD : Convex ℝ (eulerDensityGeSet d ρMin ∩ eulerInternalEnergyGeSet d eMin ∩
      eulerSpecificEntropyGeSet d γ s₀) :=
    ((convex_eulerDensityGe d ρMin).inter (convex_eulerInternalEnergyGe d eMin)).inter
      (convex_eulerSpecificEntropySublevel d hγ s₀)
  exact limitedUpdate_mem_domain hD huLO hα_pos hα_sum hk_nonneg htent hl_bounds

end DiscreteEntropyAndSequential

/-! ### 3. Benchmark Problem Models -/

section Benchmarks

/-- Left state `(1, 0, 2.5e-2)` (`x < 0`) of Toro Problem 3 in 1D Euler conservative variables. -/
noncomputable def toroProblem3Left : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  (1, 0, 25 / 1000)

/-- Definitional unfolding of `toroProblem3Left`. -/
lemma toroProblem3Left_def : toroProblem3Left = (1, 0, 25 / 1000) := rfl

/-- Right state `(1, 0, 2.5e3)` (`x > 0`) of Toro Problem 3 in 1D Euler conservative variables. -/
noncomputable def toroProblem3Right : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  (1, 0, 2500)

/-- Definitional unfolding of `toroProblem3Right`. -/
lemma toroProblem3Right_def : toroProblem3Right = (1, 0, 2500) := rfl

/-- Piecewise-constant initial condition for Toro Problem 3. -/
noncomputable def toroProblem3Init (x : ℝ) : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  if 0 < x then toroProblem3Right else toroProblem3Left

/-- Definitional unfolding of `toroProblem3Init`. -/
lemma toroProblem3Init_def :
    toroProblem3Init = fun x ↦ if 0 < x then toroProblem3Right else toroProblem3Left := rfl

/-- Evaluation formula for `toroProblem3Init`. -/
@[simp, grind =]
lemma toroProblem3Init_apply (x : ℝ) :
    toroProblem3Init x = if 0 < x then toroProblem3Right else toroProblem3Left := rfl

/-- Admissibility, exact pressures (`p_L = 10⁻²`, `p_R = 10³`), and strict physical specific
entropy ordering (`s_phys(u_L) < s_phys(u_R)`) for Toro Problem 3 with `γ = 7 / 5`. -/
theorem toroProblem3_admissible_and_pressures :
    toroProblem3Left ∈ eulerAdmissibleSet 1 ∧
      toroProblem3Right ∈ eulerAdmissibleSet 1 ∧
      eulerPressureOfCons (7 / 5) toroProblem3Left = 1 / 100 ∧
      eulerPressureOfCons (7 / 5) toroProblem3Right = 1000 ∧
      eulerPhysicalSpecificEntropy (7 / 5) toroProblem3Left <
        eulerPhysicalSpecificEntropy (7 / 5) toroProblem3Right ∧
      ∀ x : ℝ, toroProblem3Init x ∈ eulerAdmissibleSet 1 := by
  have hL : toroProblem3Left ∈ eulerAdmissibleSet 1 := by
    rw [mem_eulerAdmissibleSet_iff]; norm_num [toroProblem3Left_def]
  have hR : toroProblem3Right ∈ eulerAdmissibleSet 1 := by
    rw [mem_eulerAdmissibleSet_iff]; norm_num [toroProblem3Right_def]
  have hpL : eulerPressureOfCons (7 / 5) toroProblem3Left = 1 / 100 := by
    rw [eulerPressureOfCons_def]; norm_num [toroProblem3Left_def]
  have hpR : eulerPressureOfCons (7 / 5) toroProblem3Right = 1000 := by
    rw [eulerPressureOfCons_def]; norm_num [toroProblem3Right_def]
  have hs_lt : eulerPhysicalSpecificEntropy (7 / 5) toroProblem3Left <
      eulerPhysicalSpecificEntropy (7 / 5) toroProblem3Right := by
    rw [eulerPhysicalSpecificEntropy_apply, eulerPhysicalSpecificEntropy_apply, hpL, hpR]
    have hρL : toroProblem3Left.1 = 1 := rfl
    have hρR : toroProblem3Right.1 = 1 := rfl
    rw [hρL, hρR, neg_lt_neg_iff]
    exact idealGasSpecificEntropy_strictAnti_pressure
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hL, hR, hpL, hpR, hs_lt, fun x ↦ ?_⟩
  rw [toroProblem3Init_apply]
  split_ifs
  · exact hR
  · exact hL

/-- 2D Kelvin–Helmholtz shear-layer profile `B(y) = tanh(15 y + 7.5) - tanh(15 y - 7.5)`. -/
noncomputable def khiShearProfile (y : ℝ) : ℝ :=
  Real.tanh (15 * y + 15 / 2) - Real.tanh (15 * y - 15 / 2)

/-- Definitional unfolding of `khiShearProfile`. -/
lemma khiShearProfile_def :
    khiShearProfile = fun y ↦ Real.tanh (15 * y + 15 / 2) - Real.tanh (15 * y - 15 / 2) := rfl

/-- Evaluation formula for `khiShearProfile`. -/
@[simp, grind =]
lemma khiShearProfile_apply (y : ℝ) :
    khiShearProfile y = Real.tanh (15 * y + 15 / 2) - Real.tanh (15 * y - 15 / 2) := rfl

/-- The Kelvin–Helmholtz shear profile satisfies `0 < B(y) < 2` for every `y ∈ ℝ`. -/
theorem khiShearProfile_mem_Ioo (y : ℝ) : khiShearProfile y ∈ Set.Ioo (0 : ℝ) 2 := by
  rw [khiShearProfile_apply]
  have hpos : 0 < Real.tanh (15 * y + 15 / 2) - Real.tanh (15 * y - 15 / 2) :=
    sub_pos.mpr (Real.tanh_strictMono (by linarith))
  have hup1 : Real.tanh (15 * y + 15 / 2) < 1 := Real.tanh_lt_one _
  have hlo2 : -1 < Real.tanh (15 * y - 15 / 2) := by
    have h := Real.tanh_lt_one (-(15 * y - 15 / 2))
    rw [Real.tanh_neg] at h; linarith
  exact ⟨hpos, by linarith⟩

/-- Initial density `ρ_0(y) = 1/2 + (3/4) B(y)` for the 2D Kelvin–Helmholtz instability. -/
noncomputable def khiDensity (y : ℝ) : ℝ :=
  (1 / 2 : ℝ) + (3 / 4 : ℝ) * khiShearProfile y

/-- Definitional unfolding of `khiDensity`. -/
lemma khiDensity_def : khiDensity = fun y ↦ (1 / 2 : ℝ) + (3 / 4 : ℝ) * khiShearProfile y := rfl

/-- Evaluation formula for `khiDensity`. -/
@[simp, grind =]
lemma khiDensity_apply (y : ℝ) :
    khiDensity y = (1 / 2 : ℝ) + (3 / 4 : ℝ) * khiShearProfile y := rfl

/-- Initial velocity `(u_0, v_0) = ((1/2)(B(y) - 1), (1/10) sin(2π x))` for the 2D
Kelvin–Helmholtz instability. -/
noncomputable def khiVelocity (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(1 / 2 : ℝ) * (khiShearProfile y - 1), (1 / 10 : ℝ) * Real.sin (2 * Real.pi * x)]

/-- Definitional unfolding of `khiVelocity`. -/
lemma khiVelocity_def :
    khiVelocity = fun x y ↦
      WithLp.toLp 2
        ![(1 / 2 : ℝ) * (khiShearProfile y - 1), (1 / 10 : ℝ) * Real.sin (2 * Real.pi * x)] := rfl

/-- Conservative state `(ρ_0, ρ_0 v_0, p_0 / (γ - 1) + (1/2) ρ_0 ‖v_0‖²)` with uniform unit
pressure `p_0 = 1` for the 2D Kelvin–Helmholtz instability. -/
noncomputable def khiState (γ x y : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (khiDensity y, khiDensity y • khiVelocity x y,
    1 / (γ - 1) + (1 / 2 : ℝ) * khiDensity y * ‖khiVelocity x y‖ ^ 2)

/-- Definitional unfolding of `khiState`. -/
lemma khiState_def (γ : ℝ) :
    khiState γ = fun x y ↦
      (khiDensity y, khiDensity y • khiVelocity x y,
        1 / (γ - 1) + (1 / 2 : ℝ) * khiDensity y * ‖khiVelocity x y‖ ^ 2) := rfl

/-- For every `γ > 1` and every `(x, y) ∈ ℝ²`, the 2D Kelvin–Helmholtz initial state satisfies
`1/2 < ρ_0(y) < 2`, `p(khiState γ x y) = 1`, and belongs to `eulerAdmissibleSet 2`. -/
theorem khiState_mem_eulerAdmissibleSet {γ : ℝ} (hγ : 1 < γ) (x y : ℝ) :
    khiState γ x y ∈ eulerAdmissibleSet 2 ∧
      (1 / 2 : ℝ) < (khiState γ x y).1 ∧
      (khiState γ x y).1 < 2 ∧
      eulerPressureOfCons γ (khiState γ x y) = 1 := by
  have hB := khiShearProfile_mem_Ioo y
  have hρ_lo : (1 / 2 : ℝ) < khiDensity y := by rw [khiDensity_apply]; linarith [hB.1]
  have hρ_hi : khiDensity y < 2 := by rw [khiDensity_apply]; linarith [hB.2]
  have hρ_pos : 0 < khiDensity y := by linarith
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hke : ‖khiDensity y • khiVelocity x y‖ ^ 2 / (2 * khiDensity y) =
      (1 / 2 : ℝ) * khiDensity y * ‖khiVelocity x y‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, mul_pow]; field_simp [hρ_pos.ne']
  have hint : (khiState γ x y).2.2 -
      ‖(khiState γ x y).2.1‖ ^ 2 / (2 * (khiState γ x y).1) = 1 / (γ - 1) := by
    simp only [khiState_def]; rw [hke]; ring
  have hmem : khiState γ x y ∈ eulerAdmissibleSet 2 := by
    rw [mem_eulerAdmissibleSet_iff, hint]
    exact ⟨hρ_pos, div_pos one_pos hγ1⟩
  have hp : eulerPressureOfCons γ (khiState γ x y) = 1 := by
    rw [eulerPressureOfCons_def, hint]; field_simp [hγ1.ne']
  exact ⟨hmem, hρ_lo, hρ_hi, hp⟩

/-- 2D Burgers flux `f(u) = (1/2) (u², u²)`. -/
noncomputable def burgers2DFlux (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 2 : ℝ) * u ^ 2, (1 / 2 : ℝ) * u ^ 2]

/-- Definitional unfolding of `burgers2DFlux`. -/
lemma burgers2DFlux_def :
    burgers2DFlux = fun u ↦ WithLp.toLp 2 ![(1 / 2 : ℝ) * u ^ 2, (1 / 2 : ℝ) * u ^ 2] := rfl

/-- On `[-3/4, 1]` (the initial-data range of the 2D Burgers benchmark), `burgers2DFlux` has
Euclidean Lipschitz constant `L_f = √2`. -/
theorem burgers2DFlux_lipschitzOn_Icc {u v : ℝ}
    (hu : u ∈ Set.Icc (-(3 / 4 : ℝ)) 1) (hv : v ∈ Set.Icc (-(3 / 4 : ℝ)) 1) :
    ‖burgers2DFlux u - burgers2DFlux v‖ ≤ Real.sqrt 2 * ‖u - v‖ := by
  have hnorm_sq : ‖burgers2DFlux u - burgers2DFlux v‖ ^ 2 =
      2 * ((1 / 2 : ℝ) * u ^ 2 - (1 / 2 : ℝ) * v ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, burgers2DFlux_def, Real.norm_eq_abs, sq_abs]; ring
  have huv_abs : |u + v| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have hsq_le : ‖burgers2DFlux u - burgers2DFlux v‖ ^ 2 ≤ (Real.sqrt 2 * ‖u - v‖) ^ 2 := by
    rw [hnorm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs, sq_abs]
    have hfac : ((1 / 2 : ℝ) * u ^ 2 - (1 / 2 : ℝ) * v ^ 2) ^ 2 =
        (1 / 4 : ℝ) * (u + v) ^ 2 * (u - v) ^ 2 := by ring
    have huv_sq : (u + v) ^ 2 ≤ 4 := by
      have h := sq_le_sq.mpr (show |u + v| ≤ |(2 : ℝ)| by simpa using huv_abs)
      linarith
    rw [hfac]; nlinarith [sq_nonneg (u - v)]
  have hnonneg : 0 ≤ Real.sqrt 2 * ‖u - v‖ := by positivity
  nlinarith [sq_nonneg (‖burgers2DFlux u - burgers2DFlux v‖ - Real.sqrt 2 * ‖u - v‖),
    norm_nonneg (burgers2DFlux u - burgers2DFlux v)]

/-- Concrete 2D Kružkov compatibility witness for `burgers2DFlux` at `K = 0`, `u = 1`. -/
theorem kruzkov_entropy_compatibility_burgers2D_witness :
    HasDerivAt (TauCeti.PDE.kruzkovEntropy 0) 1 1 ∧
      HasDerivAt (MeasureTheory.kruzkovVectorFlux burgers2DFlux 0)
        (WithLp.toLp 2 ![1, 1]) 1 := by
  have hF : HasDerivAt burgers2DFlux (WithLp.toLp 2 ![(1 : ℝ), 1]) 1 := by
    let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
    have heq : burgers2DFlux = fun u : ℝ ↦ ((1 / 2 : ℝ) * (u * u)) • e := by
      ext u i; rw [burgers2DFlux_def]; fin_cases i <;> simp [e, sq]
    rw [heq]
    have hd : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (u * u)) 1 1 := by
      convert ((hasDerivAt_id' (1 : ℝ)).mul (hasDerivAt_id' (1 : ℝ))).const_mul (1 / 2 : ℝ)
      norm_num
    simpa [one_smul] using hd.smul_const e
  simpa [one_smul] using kruzkov_entropy_compatibility_pos zero_lt_one hF

/-- 2D KPP flux `f(u) = (sin u, cos u)`. -/
noncomputable def kppFlux (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sin u, Real.cos u]

/-- Definitional unfolding of `kppFlux`. -/
lemma kppFlux_def : kppFlux = fun u ↦ WithLp.toLp 2 ![Real.sin u, Real.cos u] := rfl

/-- Exact squared Euclidean chord length of the KPP flux:
`‖kppFlux u - kppFlux v‖² = 4 * sin²((u - v) / 2)`. -/
theorem kppFlux_norm_sub_sq (u v : ℝ) :
    ‖kppFlux u - kppFlux v‖ ^ 2 = 4 * Real.sin ((u - v) / 2) ^ 2 := by
  have hnorm : ‖kppFlux u - kppFlux v‖ ^ 2 =
      (Real.sin u - Real.sin v) ^ 2 + (Real.cos u - Real.cos v) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, kppFlux_def, Real.norm_eq_abs, sq_abs]
  have htrig : (Real.sin u - Real.sin v) ^ 2 + (Real.cos u - Real.cos v) ^ 2 =
      2 - 2 * Real.cos (u - v) := by
    rw [Real.cos_sub]
    have hs1 : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := by rw [Real.sin_sq]; ring
    have hs2 : Real.sin v ^ 2 + Real.cos v ^ 2 = 1 := by rw [Real.sin_sq]; ring
    linarith [show (Real.sin u - Real.sin v) ^ 2 + (Real.cos u - Real.cos v) ^ 2 =
      (Real.sin u ^ 2 + Real.cos u ^ 2) + (Real.sin v ^ 2 + Real.cos v ^ 2) -
        2 * (Real.cos u * Real.cos v + Real.sin u * Real.sin v) by ring]
  have hhalf : 4 * Real.sin ((u - v) / 2) ^ 2 = 2 - 2 * Real.cos (u - v) := by
    have h := Real.sin_sq_eq_half_sub (x := (u - v) / 2)
    rw [show 2 * ((u - v) / 2) = u - v by ring] at h; linarith
  linarith

/-- Exact global Lipschitz bound `L_f = 1` for the KPP flux `f(u) = (sin u, cos u)`:
`‖kppFlux u - kppFlux v‖ ≤ ‖u - v‖` for all `u, v : ℝ`. -/
theorem kppFlux_norm_sub_le (u v : ℝ) :
    ‖kppFlux u - kppFlux v‖ ≤ ‖u - v‖ := by
  have hsin : |Real.sin ((u - v) / 2)| ≤ |(u - v) / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin ((u - v) / 2) ^ 2 ≤ ((u - v) / 2) ^ 2 := by
    simpa [sq_abs] using sq_le_sq.mpr hsin
  have hnorm_sq : ‖kppFlux u - kppFlux v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [kppFlux_norm_sub_sq, Real.norm_eq_abs, sq_abs]
    linarith [show 4 * ((u - v) / 2) ^ 2 = (u - v) ^ 2 by ring]
  nlinarith [norm_nonneg (kppFlux u - kppFlux v), norm_nonneg (u - v)]

end Benchmarks

end Papers.arxiv_2605_08038
