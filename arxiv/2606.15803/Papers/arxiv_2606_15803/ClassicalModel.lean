module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "Quantum vortex in a fluid
   flow: negative effective mass and a novel mechanism for turbulence formation",
   arXiv:2606.15803 (v1), https://arxiv.org/abs/2606.15803. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15803.Defs
public import TauCeti.Geometry.Symplectic.StandardCompatible
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Vortex Filament Model, Canonical Momentum, and Symplectic Structure

Formalization of Section 1 of S. V. Talalov's paper on circular quantum vortex filaments in an
infinite cylindrical pipe (`Talalov_14_June_26.tex`, lines 130–297), built on canonical
`Mathlib`, `TauCeti`, and `Papers.arxiv_2606_15803` carriers under standard Lean axioms.

## Main declarations

* Exact LIA circular-helical filament solution (`\label{LIE_pert}`, `\label{our_sol}`):
  `hasDerivAt_circularVortexFilament_tau`, `hasDerivAt_circularVortexFilament_xi`,
  `deriv_circularVortexFilament_xi_two`, `deriv_circularVortexFilament_xi_three`,
  `norm_circularVortexFilament_d1_eq_one`, `norm_circularVortexFilament_d2_eq_one`,
  `circularVortexFilament_binormal`, `circularVortexFilament_solves_lia`,
  `circularVortexFilament_periodic`, and `scaled_circularVortexFilament_mem_pipeDomain`.
* Canonical momentum and Biot–Savart integral (`\label{p_can}`, `\label{p_Gamma}`):
  `filamentMomentum`, `norm_crossProduct_of_orthonormal`, `filamentMomentum_circle_eq`, and
  `filamentMomentum_circularVortexFilament_eq`.
* Oscillator coordinates and main constraint (`\label{new_set1}`, `\label{main_con}`):
  `oscillatorCoords_norm_sq`, `hasDerivAt_oscillatorCoords`, and `main_constraint_eq`.
* Symplectic phase space, Poisson brackets, and Hamilton flow (`\label{hamilt_1}`):
  `PhaseSpace`, `qCoord`, `pCoord`, `varpiCoord`, `chiCoord`, `vortexSymplecticForm`,
  `conditionalHamiltonianOnPhase`, canonical Poisson bracket lemmas (`poissonBracket_q_p`,
  `poissonBracket_p_q`, `poissonBracket_varpi_chi`, `poissonBracket_chi_varpi`, and vanishing
  brackets), `hamiltonianVectorField_conditionalHamiltonian`, `hamiltonianFlow`,
  `hasDerivAt_hamiltonianFlow`, `conditionalHamiltonian_conserved_along_flow`, `liaCenterFlow`,
  and `hamiltonian_vs_lia_drift`.
* Erratum 1 disproofs: `erratum_printed_poisson_bracket_sign_contradicts_flow`,
  `printedSignSymplecticForm`, and `erratum_printed_sign_counterexample_on_sampleMedium`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_15803

open Real
open scoped InnerProductSpace

/-! ### 1. Exact Circular-Helical LIA Solution -/

private theorem hasDerivAt_toLp3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun x ↦ WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x])
      (WithLp.toLp 2 ![d₀, d₁, d₂]) t := by
  have hpi : HasDerivAt (fun x ↦ ![f₀ x, f₁ x, f₂ x]) ![d₀, d₁, d₂] t := by
    refine hasDerivAt_pi.2 fun i ↦ ?_
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t hpi

/-- Time-parameter derivative `∂_τ r(τ, ξ)` of the circular-helical vortex filament. -/
theorem hasDerivAt_circularVortexFilament_tau (α ω R ϕ₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (τ ξ : ℝ) :
    HasDerivAt (fun t ↦ circularVortexFilament α ω R ϕ₀ q t ξ)
      (WithLp.toLp 2 ![-ω * Real.sin (ξ + (ϕ₀ + ω * τ)),
        ω * Real.cos (ξ + (ϕ₀ + ω * τ)), α]) τ := by
  have hθ : HasDerivAt (fun t ↦ ξ + (ϕ₀ + ω * t)) ω τ := by
    have h1 := ((hasDerivAt_id τ).const_mul ω).const_add ϕ₀
    simpa using (h1.const_add ξ)
  have h0 : HasDerivAt (fun t ↦ q 0 / R + Real.cos (ξ + (ϕ₀ + ω * t)))
      (-ω * Real.sin (ξ + (ϕ₀ + ω * τ))) τ := by
    have hc : HasDerivAt (fun t ↦ Real.cos (ξ + (ϕ₀ + ω * t)))
        (-Real.sin (ξ + (ϕ₀ + ω * τ)) * ω) τ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (ξ + (ϕ₀ + ω * τ))).comp τ hθ
    simpa [mul_comm, neg_mul] using hc.const_add (q 0 / R)
  have h1 : HasDerivAt (fun t ↦ q 1 / R + Real.sin (ξ + (ϕ₀ + ω * t)))
      (ω * Real.cos (ξ + (ϕ₀ + ω * τ))) τ := by
    have hs : HasDerivAt (fun t ↦ Real.sin (ξ + (ϕ₀ + ω * t)))
        (Real.cos (ξ + (ϕ₀ + ω * τ)) * ω) τ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (ξ + (ϕ₀ + ω * τ))).comp τ hθ
    simpa [mul_comm] using hs.const_add (q 1 / R)
  have h2 : HasDerivAt (fun t ↦ q 2 / R + α * t) α τ := by
    simpa using ((hasDerivAt_id τ).const_mul α).const_add (q 2 / R)
  have hfun : (fun t ↦ circularVortexFilament α ω R ϕ₀ q t ξ) =
      fun t ↦ WithLp.toLp 2 ![q 0 / R + Real.cos (ξ + (ϕ₀ + ω * t)),
        q 1 / R + Real.sin (ξ + (ϕ₀ + ω * t)), q 2 / R + α * t] := by
    funext t
    exact circularVortexFilament_def α ω R ϕ₀ q t ξ
  rw [hfun]
  exact hasDerivAt_toLp3 h0 h1 h2

/-- First `τ`-derivative of `circularVortexFilament`. -/
theorem deriv_circularVortexFilament_tau (α ω R ϕ₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (τ ξ : ℝ) :
    deriv (fun t ↦ circularVortexFilament α ω R ϕ₀ q t ξ) τ =
      WithLp.toLp 2 ![-ω * Real.sin (ξ + (ϕ₀ + ω * τ)),
        ω * Real.cos (ξ + (ϕ₀ + ω * τ)), α] :=
  (hasDerivAt_circularVortexFilament_tau α ω R ϕ₀ q τ ξ).deriv

/-- Arc-length-parameter derivative `∂_ξ r(τ, ξ)` of the circular-helical vortex filament. -/
theorem hasDerivAt_circularVortexFilament_xi (α ω R ϕ₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (τ ξ : ℝ) :
    HasDerivAt (circularVortexFilament α ω R ϕ₀ q τ)
      (WithLp.toLp 2 ![-Real.sin (ξ + (ϕ₀ + ω * τ)),
        Real.cos (ξ + (ϕ₀ + ω * τ)), 0]) ξ := by
  have hθ : HasDerivAt (fun s ↦ s + (ϕ₀ + ω * τ)) 1 ξ := by
    simpa using (hasDerivAt_id ξ).add_const (ϕ₀ + ω * τ)
  have h0 : HasDerivAt (fun s ↦ q 0 / R + Real.cos (s + (ϕ₀ + ω * τ)))
      (-Real.sin (ξ + (ϕ₀ + ω * τ))) ξ := by
    have hc : HasDerivAt (fun s ↦ Real.cos (s + (ϕ₀ + ω * τ)))
        (-Real.sin (ξ + (ϕ₀ + ω * τ))) ξ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (ξ + (ϕ₀ + ω * τ))).comp ξ hθ
    exact hc.const_add (q 0 / R)
  have h1 : HasDerivAt (fun s ↦ q 1 / R + Real.sin (s + (ϕ₀ + ω * τ)))
      (Real.cos (ξ + (ϕ₀ + ω * τ))) ξ := by
    have hs : HasDerivAt (fun s ↦ Real.sin (s + (ϕ₀ + ω * τ)))
        (Real.cos (ξ + (ϕ₀ + ω * τ))) ξ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (ξ + (ϕ₀ + ω * τ))).comp ξ hθ
    exact hs.const_add (q 1 / R)
  have h2 : HasDerivAt (fun _ : ℝ ↦ q 2 / R + α * τ) 0 ξ := hasDerivAt_const ξ _
  have hfun : circularVortexFilament α ω R ϕ₀ q τ =
      fun s ↦ WithLp.toLp 2 ![q 0 / R + Real.cos (s + (ϕ₀ + ω * τ)),
        q 1 / R + Real.sin (s + (ϕ₀ + ω * τ)), q 2 / R + α * τ] := by
    funext s
    exact circularVortexFilament_def α ω R ϕ₀ q τ s
  rw [hfun]
  exact hasDerivAt_toLp3 h0 h1 h2

/-- First `ξ`-derivative of `circularVortexFilament`. -/
theorem deriv_circularVortexFilament_xi (α ω R ϕ₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (τ ξ : ℝ) :
    deriv (circularVortexFilament α ω R ϕ₀ q τ) ξ =
      WithLp.toLp 2 ![-Real.sin (ξ + (ϕ₀ + ω * τ)),
        Real.cos (ξ + (ϕ₀ + ω * τ)), 0] :=
  (hasDerivAt_circularVortexFilament_xi α ω R ϕ₀ q τ ξ).deriv

private theorem hasDerivAt_d1_xi (ϕ : ℝ) (ξ : ℝ) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![-Real.sin (s + ϕ), Real.cos (s + ϕ), 0])
      (WithLp.toLp 2 ![-Real.cos (ξ + ϕ), -Real.sin (ξ + ϕ), 0]) ξ := by
  have hθ : HasDerivAt (fun s ↦ s + ϕ) 1 ξ := by simpa using (hasDerivAt_id ξ).add_const ϕ
  have h0 : HasDerivAt (fun s ↦ -Real.sin (s + ϕ)) (-Real.cos (ξ + ϕ)) ξ := by
    have hs : HasDerivAt (fun s ↦ Real.sin (s + ϕ)) (Real.cos (ξ + ϕ)) ξ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (ξ + ϕ)).comp ξ hθ
    simpa [Pi.neg_def] using hs.neg
  have h1 : HasDerivAt (fun s ↦ Real.cos (s + ϕ)) (-Real.sin (ξ + ϕ)) ξ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (ξ + ϕ)).comp ξ hθ
  exact hasDerivAt_toLp3 h0 h1 (hasDerivAt_const ξ 0)

private theorem hasDerivAt_d2_xi (ϕ : ℝ) (ξ : ℝ) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![-Real.cos (s + ϕ), -Real.sin (s + ϕ), 0])
      (WithLp.toLp 2 ![Real.sin (ξ + ϕ), -Real.cos (ξ + ϕ), 0]) ξ := by
  have hθ : HasDerivAt (fun s ↦ s + ϕ) 1 ξ := by simpa using (hasDerivAt_id ξ).add_const ϕ
  have h0 : HasDerivAt (fun s ↦ -Real.cos (s + ϕ)) (Real.sin (ξ + ϕ)) ξ := by
    have hc : HasDerivAt (fun s ↦ Real.cos (s + ϕ)) (-Real.sin (ξ + ϕ)) ξ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (ξ + ϕ)).comp ξ hθ
    simpa [Pi.neg_def] using hc.neg
  have h1 : HasDerivAt (fun s ↦ -Real.sin (s + ϕ)) (-Real.cos (ξ + ϕ)) ξ := by
    have hs : HasDerivAt (fun s ↦ Real.sin (s + ϕ)) (Real.cos (ξ + ϕ)) ξ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (ξ + ϕ)).comp ξ hθ
    simpa [Pi.neg_def] using hs.neg
  exact hasDerivAt_toLp3 h0 h1 (hasDerivAt_const ξ 0)

/-- Second `ξ`-derivative `∂_ξ² r(τ, ξ)` of `circularVortexFilament`. -/
theorem deriv_circularVortexFilament_xi_two (α ω R ϕ₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (τ ξ : ℝ) :
    iteratedDeriv 2 (circularVortexFilament α ω R ϕ₀ q τ) ξ =
      WithLp.toLp 2 ![-Real.cos (ξ + (ϕ₀ + ω * τ)),
        -Real.sin (ξ + (ϕ₀ + ω * τ)), 0] := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd : deriv (circularVortexFilament α ω R ϕ₀ q τ) =
      fun s ↦ WithLp.toLp 2 ![-Real.sin (s + (ϕ₀ + ω * τ)),
        Real.cos (s + (ϕ₀ + ω * τ)), 0] :=
    funext (deriv_circularVortexFilament_xi α ω R ϕ₀ q τ)
  rw [hd]
  exact (hasDerivAt_d1_xi (ϕ₀ + ω * τ) ξ).deriv

/-- Third `ξ`-derivative `∂_ξ³ r(τ, ξ)` of `circularVortexFilament`. -/
theorem deriv_circularVortexFilament_xi_three (α ω R ϕ₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (τ ξ : ℝ) :
    iteratedDeriv 3 (circularVortexFilament α ω R ϕ₀ q τ) ξ =
      WithLp.toLp 2 ![Real.sin (ξ + (ϕ₀ + ω * τ)),
        -Real.cos (ξ + (ϕ₀ + ω * τ)), 0] := by
  rw [iteratedDeriv_succ]
  have hd2 : iteratedDeriv 2 (circularVortexFilament α ω R ϕ₀ q τ) =
      fun s ↦ WithLp.toLp 2 ![-Real.cos (s + (ϕ₀ + ω * τ)),
        -Real.sin (s + (ϕ₀ + ω * τ)), 0] :=
    funext (deriv_circularVortexFilament_xi_two α ω R ϕ₀ q τ)
  rw [hd2]
  exact (hasDerivAt_d2_xi (ϕ₀ + ω * τ) ξ).deriv

private theorem norm_toLp3_eq_one_of_sq {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ‖WithLp.toLp 2 ![a, b, c]‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 ![a, b, c]‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_three]
    linarith
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b, c])]

/-- Unit speed parameterization `‖∂_ξ r‖ = 1` along `circularVortexFilament`. -/
theorem norm_circularVortexFilament_d1_eq_one (α ω R ϕ₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (τ ξ : ℝ) :
    ‖deriv (circularVortexFilament α ω R ϕ₀ q τ) ξ‖ = 1 := by
  rw [deriv_circularVortexFilament_xi]
  refine norm_toLp3_eq_one_of_sq ?_
  nlinarith [Real.sin_sq_add_cos_sq (ξ + (ϕ₀ + ω * τ))]

/-- Unit curvature `‖∂_ξ² r‖ = 1` along `circularVortexFilament`. -/
theorem norm_circularVortexFilament_d2_eq_one (α ω R ϕ₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (τ ξ : ℝ) :
    ‖iteratedDeriv 2 (circularVortexFilament α ω R ϕ₀ q τ) ξ‖ = 1 := by
  rw [deriv_circularVortexFilament_xi_two]
  refine norm_toLp3_eq_one_of_sq ?_
  nlinarith [Real.sin_sq_add_cos_sq (ξ + (ϕ₀ + ω * τ))]

/-- Constant unit binormal vector `∂_ξ r × ∂_ξ² r = (0, 0, 1)` of `circularVortexFilament`. -/
theorem circularVortexFilament_binormal (α ω R ϕ₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (τ ξ : ℝ) :
    WithLp.toLp 2 (crossProduct
      (WithLp.ofLp (deriv (circularVortexFilament α ω R ϕ₀ q τ) ξ))
      (WithLp.ofLp (iteratedDeriv 2 (circularVortexFilament α ω R ϕ₀ q τ) ξ))) =
      WithLp.toLp 2 ![0, 0, 1] := by
  rw [deriv_circularVortexFilament_xi, deriv_circularVortexFilament_xi_two]
  ext i
  fin_cases i
  · simp [cross_apply]
  · simp [cross_apply]
  · simp [cross_apply]
    nlinarith [Real.sin_sq_add_cos_sq (ξ + (ϕ₀ + ω * τ))]

/-- The unit vector `(0, 0, 1)` has Euclidean norm `1`. -/
theorem norm_circularVortexFilament_binormal_eq_one (α ω R ϕ₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (τ ξ : ℝ) :
    ‖WithLp.toLp 2 (crossProduct
      (WithLp.ofLp (deriv (circularVortexFilament α ω R ϕ₀ q τ) ξ))
      (WithLp.ofLp (iteratedDeriv 2 (circularVortexFilament α ω R ϕ₀ q τ) ξ)))‖ = 1 := by
  rw [circularVortexFilament_binormal]
  exact norm_toLp3_eq_one_of_sq (by norm_num)

/-- Exact solution verification: `circularVortexFilament` satisfies the LIA PDE with core flow
(`\label{LIE_pert}`, `\label{our_sol}`). -/
theorem circularVortexFilament_solves_lia (α ω R ϕ₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (τ ξ : ℝ) :
    deriv (fun t ↦ circularVortexFilament α ω R ϕ₀ q t ξ) τ =
      liaRhs α ω
        (deriv (circularVortexFilament α ω R ϕ₀ q τ) ξ)
        (iteratedDeriv 2 (circularVortexFilament α ω R ϕ₀ q τ) ξ)
        (iteratedDeriv 3 (circularVortexFilament α ω R ϕ₀ q τ) ξ) := by
  rw [deriv_circularVortexFilament_tau, liaRhs_def]
  have hbin := circularVortexFilament_binormal α ω R ϕ₀ q τ ξ
  change _ = α • WithLp.toLp 2 (crossProduct
      (WithLp.ofLp (deriv (circularVortexFilament α ω R ϕ₀ q τ) ξ))
      (WithLp.ofLp (iteratedDeriv 2 (circularVortexFilament α ω R ϕ₀ q τ) ξ))) + _
  rw [hbin, norm_circularVortexFilament_d2_eq_one,
    deriv_circularVortexFilament_xi, deriv_circularVortexFilament_xi_three]
  ext i
  fin_cases i <;> simp <;> ring

/-- `2π`-periodicity of `circularVortexFilament` in the dimensionless arc-length parameter `ξ`. -/
theorem circularVortexFilament_periodic (α ω R ϕ₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (τ ξ : ℝ) :
    circularVortexFilament α ω R ϕ₀ q τ (ξ + 2 * Real.pi) =
      circularVortexFilament α ω R ϕ₀ q τ ξ := by
  simp only [circularVortexFilament_def]
  have hadd : ξ + 2 * Real.pi + (ϕ₀ + ω * τ) = (ξ + (ϕ₀ + ω * τ)) + 2 * Real.pi := by ring
  rw [hadd, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Containment of the physical vortex filament `R • r(τ, ξ)` inside the cylindrical pipe
interior `P.pipeDomain` whenever `‖(q₀, q₁)‖ + R < P.R₀`. -/
theorem scaled_circularVortexFilament_mem_pipeDomain (P : PipeMedium) (α ω R ϕ₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (hR : 0 < R)
    (hq : Real.sqrt (q 0 ^ 2 + q 1 ^ 2) + R < P.R₀) (τ ξ : ℝ) :
    R • circularVortexFilament α ω R ϕ₀ q τ ξ ∈ P.pipeDomain := by
  rw [PipeMedium.mem_pipeDomain_iff, circularVortexFilament_def]
  set θ := ξ + (ϕ₀ + ω * τ)
  have hR0 : R ≠ 0 := hR.ne'
  have hx : (R • WithLp.toLp 2 ![q 0 / R + Real.cos θ, q 1 / R + Real.sin θ,
      q 2 / R + α * τ]) 0 = q 0 + R * Real.cos θ := by
    simp [mul_add, mul_div_cancel₀ _ hR0]
  have hy : (R • WithLp.toLp 2 ![q 0 / R + Real.cos θ, q 1 / R + Real.sin θ,
      q 2 / R + α * τ]) 1 = q 1 + R * Real.sin θ := by
    simp [mul_add, mul_div_cancel₀ _ hR0]
  rw [hx, hy]
  have hcs : (q 0 * Real.cos θ + q 1 * Real.sin θ) ^ 2 ≤ q 0 ^ 2 + q 1 ^ 2 := by
    have htrig := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (q 0 * Real.sin θ - q 1 * Real.cos θ)]
  have hlin : q 0 * Real.cos θ + q 1 * Real.sin θ ≤ Real.sqrt (q 0 ^ 2 + q 1 ^ 2) :=
    Real.le_sqrt_of_sq_le hcs
  have h2R : 2 * R * (q 0 * Real.cos θ + q 1 * Real.sin θ) ≤
      2 * R * Real.sqrt (q 0 ^ 2 + q 1 ^ 2) :=
    mul_le_mul_of_nonneg_left hlin (by linarith)
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hsq : Real.sqrt (q 0 ^ 2 + q 1 ^ 2) ^ 2 = q 0 ^ 2 + q 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hbound : (q 0 + R * Real.cos θ) ^ 2 + (q 1 + R * Real.sin θ) ^ 2 ≤
      (Real.sqrt (q 0 ^ 2 + q 1 ^ 2) + R) ^ 2 := by
    calc
      (q 0 + R * Real.cos θ) ^ 2 + (q 1 + R * Real.sin θ) ^ 2
        = (q 0 ^ 2 + q 1 ^ 2) + 2 * R * (q 0 * Real.cos θ + q 1 * Real.sin θ) +
            R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = Real.sqrt (q 0 ^ 2 + q 1 ^ 2) ^ 2 +
            2 * R * (q 0 * Real.cos θ + q 1 * Real.sin θ) + R ^ 2 := by rw [hsq, hsc, mul_one]
      _ ≤ Real.sqrt (q 0 ^ 2 + q 1 ^ 2) ^ 2 +
            2 * R * Real.sqrt (q 0 ^ 2 + q 1 ^ 2) + R ^ 2 := by linarith
      _ = (Real.sqrt (q 0 ^ 2 + q 1 ^ 2) + R) ^ 2 := by ring
  have hnonneg : 0 ≤ Real.sqrt (q 0 ^ 2 + q 1 ^ 2) + R := by positivity
  have hlt : (Real.sqrt (q 0 ^ 2 + q 1 ^ 2) + R) ^ 2 < P.R₀ ^ 2 := by nlinarith [P.hR₀]
  exact lt_of_le_of_lt hbound hlt

/-! ### 2. Canonical Momentum & Biot–Savart Integral -/

/-- Canonical vortex momentum (`\label{p_can}`):
`p = p₀ + (ϱ₀ Γ / 2) ∫₀^{2π} r(ξ) × ∂_ξ r(ξ) dξ`. -/
def filamentMomentum (p₀ : EuclideanSpace ℝ (Fin 3)) (ϱ₀ Γ : ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  p₀ + (ϱ₀ * Γ / 2) • ∫ ξ in (0 : ℝ)..(2 * Real.pi),
    WithLp.toLp 2 (crossProduct (WithLp.ofLp (r ξ)) (WithLp.ofLp (deriv r ξ)))

theorem filamentMomentum_def (p₀ : EuclideanSpace ℝ (Fin 3)) (ϱ₀ Γ : ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin 3)) :
    filamentMomentum p₀ ϱ₀ Γ r =
      p₀ + (ϱ₀ * Γ / 2) • ∫ ξ in (0 : ℝ)..(2 * Real.pi),
        WithLp.toLp 2 (crossProduct (WithLp.ofLp (r ξ)) (WithLp.ofLp (deriv r ξ))) := by rfl

private theorem dotProduct_eq_inner_euclid (u v : EuclideanSpace ℝ (Fin 3)) :
    (WithLp.ofLp u) ⬝ᵥ (WithLp.ofLp v) = ⟪u, v⟫_ℝ := by
  rw [PiLp.inner_apply, dotProduct]
  simp [Fin.sum_univ_three, mul_comm]

/-- The cross product of two orthonormal vectors in `ℝ³` has Euclidean norm `1`. -/
theorem norm_crossProduct_of_orthonormal {e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hort : ⟪e₁, e₂⟫_ℝ = 0) :
    ‖WithLp.toLp 2 (crossProduct (WithLp.ofLp e₁) (WithLp.ofLp e₂))‖ = 1 := by
  set b := WithLp.toLp 2 (crossProduct (WithLp.ofLp e₁) (WithLp.ofLp e₂))
  have hsq : ‖b‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, ← dotProduct_eq_inner_euclid]
    change crossProduct (WithLp.ofLp e₁) (WithLp.ofLp e₂) ⬝ᵥ
      crossProduct (WithLp.ofLp e₁) (WithLp.ofLp e₂) = 1
    rw [cross_dot_cross, dotProduct_eq_inner_euclid, dotProduct_eq_inner_euclid,
      dotProduct_eq_inner_euclid, dotProduct_eq_inner_euclid]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁, he₂, hort]
    norm_num
  nlinarith [norm_nonneg b]

private theorem deriv_circle_eq (c e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (R ϕ ξ : ℝ) :
    deriv (fun s ↦ c + R • (Real.cos (s + ϕ) • e₁ + Real.sin (s + ϕ) • e₂)) ξ =
      R • (-Real.sin (ξ + ϕ) • e₁ + Real.cos (ξ + ϕ) • e₂) := by
  have hθ : HasDerivAt (fun s ↦ s + ϕ) 1 ξ := by simpa using (hasDerivAt_id ξ).add_const ϕ
  have hcos : HasDerivAt (fun s ↦ Real.cos (s + ϕ)) (-Real.sin (ξ + ϕ)) ξ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (ξ + ϕ)).comp ξ hθ
  have hsin : HasDerivAt (fun s ↦ Real.sin (s + ϕ)) (Real.cos (ξ + ϕ)) ξ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (ξ + ϕ)).comp ξ hθ
  exact (((hcos.smul_const e₁).add (hsin.smul_const e₂)).const_smul R).const_add c |>.deriv

private theorem crossProduct_circle_integrand (c e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (R ϕ ξ : ℝ) :
    WithLp.toLp 2 (crossProduct
      (WithLp.ofLp (c + R • (Real.cos (ξ + ϕ) • e₁ + Real.sin (ξ + ϕ) • e₂)))
      (WithLp.ofLp (deriv (fun s ↦ c + R • (Real.cos (s + ϕ) • e₁ +
        Real.sin (s + ϕ) • e₂)) ξ))) =
      (-R * Real.sin (ξ + ϕ)) • WithLp.toLp 2 (crossProduct (WithLp.ofLp c) (WithLp.ofLp e₁)) +
        (R * Real.cos (ξ + ϕ)) • WithLp.toLp 2 (crossProduct (WithLp.ofLp c) (WithLp.ofLp e₂)) +
        (R ^ 2) • WithLp.toLp 2 (crossProduct (WithLp.ofLp e₁) (WithLp.ofLp e₂)) := by
  rw [deriv_circle_eq]
  have hcos2 : Real.cos (ξ + ϕ) ^ 2 = 1 - Real.sin (ξ + ϕ) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (ξ + ϕ)]
  ext i
  fin_cases i
  · simp [cross_apply]; ring_nf; rw [hcos2]; ring
  · simp [cross_apply]; ring_nf; rw [hcos2]; ring
  · simp [cross_apply]; ring_nf; rw [hcos2]; ring

/-- Canonical momentum integral of any circle of radius `R` with orthonormal frame `(e₁, e₂)` and
binormal `b = e₁ × e₂` (`\label{p_Gamma}`, line 226). -/
theorem filamentMomentum_circle_eq (p₀ c e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (R ϕ ϱ₀ Γ : ℝ)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hort : ⟪e₁, e₂⟫_ℝ = 0) :
    let b := WithLp.toLp 2 (crossProduct (WithLp.ofLp e₁) (WithLp.ofLp e₂))
    let r := fun ξ ↦ c + R • (Real.cos (ξ + ϕ) • e₁ + Real.sin (ξ + ϕ) • e₂)
    ‖b‖ = 1 ∧ filamentMomentum p₀ ϱ₀ Γ r = p₀ + (Real.pi * ϱ₀ * R ^ 2 * Γ) • b := by
  intro b r
  refine ⟨norm_crossProduct_of_orthonormal he₁ he₂ hort, ?_⟩
  rw [filamentMomentum_def]
  have hint_eq : (fun ξ ↦ WithLp.toLp 2 (crossProduct (WithLp.ofLp (r ξ))
      (WithLp.ofLp (deriv r ξ)))) =
      fun ξ ↦ (-R * Real.sin (ξ + ϕ)) •
          WithLp.toLp 2 (crossProduct (WithLp.ofLp c) (WithLp.ofLp e₁)) +
        ((R * Real.cos (ξ + ϕ)) •
          WithLp.toLp 2 (crossProduct (WithLp.ofLp c) (WithLp.ofLp e₂)) +
        (R ^ 2) • b) := by
    funext ξ
    simpa [r, b, add_assoc] using crossProduct_circle_integrand c e₁ e₂ R ϕ ξ
  rw [hint_eq]
  set c₁ := WithLp.toLp 2 (crossProduct (WithLp.ofLp c) (WithLp.ofLp e₁))
  set c₂ := WithLp.toLp 2 (crossProduct (WithLp.ofLp c) (WithLp.ofLp e₂))
  have hi1 : IntervalIntegrable (fun ξ ↦ (-R * Real.sin (ξ + ϕ)) • c₁) MeasureTheory.volume
      0 (2 * Real.pi) :=
    ((Continuous.smul (continuous_const.mul (Real.continuous_sin.comp
      (continuous_id.add continuous_const))) continuous_const)).intervalIntegrable 0 (2 * Real.pi)
  have hi2 : IntervalIntegrable (fun ξ ↦ (R * Real.cos (ξ + ϕ)) • c₂) MeasureTheory.volume
      0 (2 * Real.pi) :=
    ((Continuous.smul (continuous_const.mul (Real.continuous_cos.comp
      (continuous_id.add continuous_const))) continuous_const)).intervalIntegrable 0 (2 * Real.pi)
  have hi3 : IntervalIntegrable (fun _ : ℝ ↦ (R ^ 2) • b) MeasureTheory.volume
      0 (2 * Real.pi) := intervalIntegrable_const
  rw [intervalIntegral.integral_add hi1 (hi2.add hi3), intervalIntegral.integral_add hi2 hi3]
  have hsin_int : (∫ ξ in (0 : ℝ)..(2 * Real.pi), (-R * Real.sin (ξ + ϕ)) • c₁) = 0 := by
    rw [intervalIntegral.integral_smul_const]
    have hs : ∫ ξ in (0 : ℝ)..(2 * Real.pi), (-R * Real.sin (ξ + ϕ)) = 0 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right,
        integral_sin, zero_add, add_comm (2 * Real.pi) ϕ, Real.cos_add_two_pi]
      ring
    rw [hs, zero_smul]
  have hcos_int : (∫ ξ in (0 : ℝ)..(2 * Real.pi), (R * Real.cos (ξ + ϕ)) • c₂) = 0 := by
    rw [intervalIntegral.integral_smul_const]
    have hc : ∫ ξ in (0 : ℝ)..(2 * Real.pi), (R * Real.cos (ξ + ϕ)) = 0 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right,
        integral_cos, zero_add, add_comm (2 * Real.pi) ϕ, Real.sin_add_two_pi]
      ring
    rw [hc, zero_smul]
  have hb_int : (∫ _ in (0 : ℝ)..(2 * Real.pi), (R ^ 2) • b) = (2 * Real.pi * R ^ 2) • b := by
    rw [intervalIntegral.integral_const, sub_zero, smul_smul]
  rw [hsin_int, hcos_int, hb_int, zero_add, zero_add, smul_smul]
  congr 1
  ring_nf

/-- Specialization of `filamentMomentum_circle_eq` to `R • circularVortexFilament`
(`\label{p_Gamma}`). -/
theorem filamentMomentum_circularVortexFilament_eq (p₀ : EuclideanSpace ℝ (Fin 3))
    (α ω R ϕ₀ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (τ ϱ₀ Γ : ℝ) (hR : R ≠ 0) :
    filamentMomentum p₀ ϱ₀ Γ (fun ξ ↦ R • circularVortexFilament α ω R ϕ₀ q τ ξ) =
      p₀ + (Real.pi * ϱ₀ * R ^ 2 * Γ) • WithLp.toLp 2 ![0, 0, 1] := by
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![q 0, q 1, q 2 + R * α * τ]
  let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  have he₁ : ‖e₁‖ = 1 := norm_toLp3_eq_one_of_sq (by norm_num)
  have he₂ : ‖e₂‖ = 1 := norm_toLp3_eq_one_of_sq (by norm_num)
  have hort : ⟪e₁, e₂⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]
    simp [e₁, e₂, Fin.sum_univ_three]
  have hb : WithLp.toLp 2 (crossProduct (WithLp.ofLp e₁) (WithLp.ofLp e₂)) =
      WithLp.toLp 2 ![0, 0, 1] := by
    ext i
    fin_cases i <;> simp [e₁, e₂, cross_apply]
  have hfun : (fun ξ ↦ R • circularVortexFilament α ω R ϕ₀ q τ ξ) =
      fun ξ ↦ c + R • (Real.cos (ξ + (ϕ₀ + ω * τ)) • e₁ +
        Real.sin (ξ + (ϕ₀ + ω * τ)) • e₂) := by
    funext ξ
    ext i
    fin_cases i
    · simp [c, e₁, e₂, circularVortexFilament_def, mul_add, mul_div_cancel₀ _ hR]
    · simp [c, e₁, e₂, circularVortexFilament_def, mul_add, mul_div_cancel₀ _ hR]
    · simp [c, e₁, e₂, circularVortexFilament_def, mul_add, mul_div_cancel₀ _ hR]
      ring
  rw [hfun, (filamentMomentum_circle_eq p₀ c e₁ e₂ R (ϕ₀ + ω * τ) ϱ₀ Γ he₁ he₂ hort).2, hb]

/-! ### 3. Oscillator Transformation & Main Constraint -/

/-- Radius identity `1 + ϖ² + χ² = (R / Rf)²` for `oscillatorCoords` (`Talalov_14_June_26.tex`,
line 236). -/
theorem oscillatorCoords_norm_sq {R Rf : ℝ} (hRf : 0 < Rf) (hR : Rf ≤ R) (ϕ₀ ω τ : ℝ) :
    1 + (oscillatorCoords R Rf ϕ₀ ω τ).2 ^ 2 + (oscillatorCoords R Rf ϕ₀ ω τ).1 ^ 2 =
      (R / Rf) ^ 2 := by
  rw [oscillatorCoords_def]
  have hdiff : 0 ≤ R ^ 2 - Rf ^ 2 := by nlinarith
  have hsq : Real.sqrt (R ^ 2 - Rf ^ 2) ^ 2 = R ^ 2 - Rf ^ 2 := Real.sq_sqrt hdiff
  have hsc : Real.sin (ϕ₀ + ω * τ) ^ 2 + Real.cos (ϕ₀ + ω * τ) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (ϕ₀ + ω * τ)
  have hRf0 : Rf ≠ 0 := hRf.ne'
  calc
    1 + (Real.sqrt (R ^ 2 - Rf ^ 2) / Rf * Real.sin (ϕ₀ + ω * τ)) ^ 2 +
        (Real.sqrt (R ^ 2 - Rf ^ 2) / Rf * Real.cos (ϕ₀ + ω * τ)) ^ 2
        = 1 + (Real.sqrt (R ^ 2 - Rf ^ 2) ^ 2 / Rf ^ 2) *
            (Real.sin (ϕ₀ + ω * τ) ^ 2 + Real.cos (ϕ₀ + ω * τ) ^ 2) := by ring
    _ = 1 + (R ^ 2 - Rf ^ 2) / Rf ^ 2 := by rw [hsq, hsc, mul_one]
    _ = (R / Rf) ^ 2 := by field_simp; ring

/-- Cleared-denominator radius identity `Rf² (1 + ϖ² + χ²) = R²`. -/
theorem rf_sq_mul_one_add_oscillatorCoords_sq {R Rf : ℝ} (hRf : 0 < Rf) (hR : Rf ≤ R)
    (ϕ₀ ω τ : ℝ) :
    Rf ^ 2 * (1 + (oscillatorCoords R Rf ϕ₀ ω τ).2 ^ 2 +
      (oscillatorCoords R Rf ϕ₀ ω τ).1 ^ 2) = R ^ 2 := by
  rw [oscillatorCoords_norm_sq hRf hR ϕ₀ ω τ]
  have hRf0 : Rf ≠ 0 := hRf.ne'
  field_simp

/-- Dimensionless-time derivative `(dχ/dτ, dϖ/dτ) = (-ω ϖ, ω χ)` of `oscillatorCoords`. -/
theorem hasDerivAt_oscillatorCoords (R Rf ϕ₀ ω τ : ℝ) :
    HasDerivAt (oscillatorCoords R Rf ϕ₀ ω)
      (-ω * (oscillatorCoords R Rf ϕ₀ ω τ).2, ω * (oscillatorCoords R Rf ϕ₀ ω τ).1) τ := by
  have hθ : HasDerivAt (fun t ↦ ϕ₀ + ω * t) ω τ := by
    simpa using ((hasDerivAt_id τ).const_mul ω).const_add ϕ₀
  have h1 : HasDerivAt
      (fun t ↦ Real.sqrt (R ^ 2 - Rf ^ 2) / Rf * Real.cos (ϕ₀ + ω * t))
      (-ω * (Real.sqrt (R ^ 2 - Rf ^ 2) / Rf * Real.sin (ϕ₀ + ω * τ))) τ := by
    have hdc : HasDerivAt (fun t ↦ Real.cos (ϕ₀ + ω * t))
        (-Real.sin (ϕ₀ + ω * τ) * ω) τ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (ϕ₀ + ω * τ)).comp τ hθ
    convert hdc.const_mul (Real.sqrt (R ^ 2 - Rf ^ 2) / Rf) using 1
    ring
  have h2 : HasDerivAt
      (fun t ↦ Real.sqrt (R ^ 2 - Rf ^ 2) / Rf * Real.sin (ϕ₀ + ω * t))
      (ω * (Real.sqrt (R ^ 2 - Rf ^ 2) / Rf * Real.cos (ϕ₀ + ω * τ))) τ := by
    have hds : HasDerivAt (fun t ↦ Real.sin (ϕ₀ + ω * t))
        (Real.cos (ϕ₀ + ω * τ) * ω) τ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (ϕ₀ + ω * τ)).comp τ hθ
    convert hds.const_mul (Real.sqrt (R ^ 2 - Rf ^ 2) / Rf) using 1
    ring
  have hfun : oscillatorCoords R Rf ϕ₀ ω = fun t ↦
      (Real.sqrt (R ^ 2 - Rf ^ 2) / Rf * Real.cos (ϕ₀ + ω * t),
        Real.sqrt (R ^ 2 - Rf ^ 2) / Rf * Real.sin (ϕ₀ + ω * t)) :=
    funext (oscillatorCoords_def R Rf ϕ₀ ω)
  rw [oscillatorCoords_def, hfun]
  exact h1.prodMk h2

/-- Main classical constraint (`\label{main_con}`, line 249):
`(p - p₀)² = π² ϱ₀² Rf⁴ (1 + ϖ² + χ²)² Γ²`. -/
theorem main_constraint_eq {p p₀ b : EuclideanSpace ℝ (Fin 3)} {R Rf ϕ₀ ω τ ϱ₀ Γ : ℝ}
    (hRf : 0 < Rf) (hR : Rf ≤ R) (hb : ‖b‖ = 1)
    (hp : p - p₀ = (Real.pi * ϱ₀ * R ^ 2 * Γ) • b) :
    ‖p - p₀‖ ^ 2 =
      Real.pi ^ 2 * ϱ₀ ^ 2 * Rf ^ 4 *
        (1 + (oscillatorCoords R Rf ϕ₀ ω τ).2 ^ 2 +
          (oscillatorCoords R Rf ϕ₀ ω τ).1 ^ 2) ^ 2 * Γ ^ 2 := by
  rw [hp, norm_smul, Real.norm_eq_abs, hb, mul_one, sq_abs]
  have hrad := rf_sq_mul_one_add_oscillatorCoords_sq hRf hR ϕ₀ ω τ
  calc
    (Real.pi * ϱ₀ * R ^ 2 * Γ) ^ 2 = Real.pi ^ 2 * ϱ₀ ^ 2 * (R ^ 2) ^ 2 * Γ ^ 2 := by ring
    _ = Real.pi ^ 2 * ϱ₀ ^ 2 *
          (Rf ^ 2 * (1 + (oscillatorCoords R Rf ϕ₀ ω τ).2 ^ 2 +
            (oscillatorCoords R Rf ϕ₀ ω τ).1 ^ 2)) ^ 2 * Γ ^ 2 := by rw [hrad]
    _ = Real.pi ^ 2 * ϱ₀ ^ 2 * Rf ^ 4 *
          (1 + (oscillatorCoords R Rf ϕ₀ ω τ).2 ^ 2 +
            (oscillatorCoords R Rf ϕ₀ ω τ).1 ^ 2) ^ 2 * Γ ^ 2 := by ring

/-! ### 4. Symplectic Phase Space, Poisson Brackets, Hamilton Flow & Erratum 1 -/

/-- Classical phase space `ℋ = ℋ_{pq} × ℋ_b` representing `((q, p), (ϖ, χ))`. -/
abbrev PhaseSpace := (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × (ℝ × ℝ)

/-- Position coordinate `q_j` on `PhaseSpace`. -/
def qCoord (j : Fin 3) (z : PhaseSpace) : ℝ := z.1.1 j

theorem qCoord_def (j : Fin 3) (z : PhaseSpace) : qCoord j z = z.1.1 j := by rfl

@[simp]
theorem qCoord_apply (j : Fin 3) (z : PhaseSpace) : qCoord j z = z.1.1 j := by rfl

/-- Momentum coordinate `p_i` on `PhaseSpace`. -/
def pCoord (i : Fin 3) (z : PhaseSpace) : ℝ := z.1.2 i

theorem pCoord_def (i : Fin 3) (z : PhaseSpace) : pCoord i z = z.1.2 i := by rfl

@[simp]
theorem pCoord_apply (i : Fin 3) (z : PhaseSpace) : pCoord i z = z.1.2 i := by rfl

/-- Oscillator momentum-like coordinate `ϖ` on `PhaseSpace`. -/
def varpiCoord (z : PhaseSpace) : ℝ := z.2.1

theorem varpiCoord_def (z : PhaseSpace) : varpiCoord z = z.2.1 := by rfl

@[simp]
theorem varpiCoord_apply (z : PhaseSpace) : varpiCoord z = z.2.1 := by rfl

/-- Oscillator position-like coordinate `χ` on `PhaseSpace`. -/
def chiCoord (z : PhaseSpace) : ℝ := z.2.2

theorem chiCoord_def (z : PhaseSpace) : chiCoord z = z.2.2 := by rfl

@[simp]
theorem chiCoord_apply (z : PhaseSpace) : chiCoord z = z.2.2 := by rfl

private noncomputable def phaseSymplecticBilin (c₁ c₂ : ℝ) :
    LinearMap.BilinForm ℝ PhaseSpace :=
  c₁ • ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).toBilinForm.compl₁₂
      (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ))
      (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ))) +
    c₂ • ((TauCeti.stdSymplecticForm (V := ℝ)).toBilinForm.compl₁₂
      (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ))
      (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ)))

@[simp]
private theorem phaseSymplecticBilin_apply (c₁ c₂ : ℝ) (z₁ z₂ : PhaseSpace) :
    phaseSymplecticBilin c₁ c₂ z₁ z₂ =
      c₁ * (⟪z₁.1.1, z₂.1.2⟫_ℝ - ⟪z₁.1.2, z₂.1.1⟫_ℝ) +
        c₂ * (z₁.2.1 * z₂.2.2 - z₁.2.2 * z₂.2.1) := by
  simp [phaseSymplecticBilin, TauCeti.stdSymplecticForm_apply, mul_comm]

private theorem phaseSymplecticBilin_isAlt (c₁ c₂ : ℝ) :
    (phaseSymplecticBilin c₁ c₂).IsAlt := by
  intro z
  rw [phaseSymplecticBilin_apply, real_inner_comm z.1.2 z.1.1]
  ring

private theorem phaseSymplecticBilin_nondegenerate {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (phaseSymplecticBilin c₁ c₂).Nondegenerate := by
  refine (LinearMap.IsAlt.isRefl
    (phaseSymplecticBilin_isAlt c₁ c₂)).nondegenerate_iff_separatingLeft.mpr ?_
  intro z hz
  have h1 : ∀ w₁ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      TauCeti.stdSymplecticForm z.1 w₁ = 0 := fun w₁ ↦ by
    have h := hz (w₁, (0, 0))
    simp only [phaseSymplecticBilin_apply, mul_zero, sub_self, add_zero] at h
    simpa [TauCeti.stdSymplecticForm_apply] using (mul_eq_zero.mp h).resolve_left hc₁
  have hz1 : z.1 = 0 := TauCeti.stdSymplecticForm.separatingLeft z.1 h1
  have h2 : ∀ w₂ : ℝ × ℝ, TauCeti.stdSymplecticForm z.2 w₂ = 0 := fun w₂ ↦ by
    have h := hz ((0, 0), w₂)
    simp only [phaseSymplecticBilin_apply, inner_zero_right, sub_self, mul_zero,
      zero_add] at h
    simpa [TauCeti.stdSymplecticForm_apply, mul_comm] using (mul_eq_zero.mp h).resolve_left hc₂
  have hz2 : z.2 = 0 := TauCeti.stdSymplecticForm.separatingLeft z.2 h2
  exact Prod.ext hz1 hz2

private noncomputable def phaseSymplecticForm (c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    TauCeti.SymplecticForm PhaseSpace where
  toBilinForm := phaseSymplecticBilin c₁ c₂
  isAlt := phaseSymplecticBilin_isAlt c₁ c₂
  nondegenerate := phaseSymplecticBilin_nondegenerate hc₁ hc₂

@[simp]
private theorem phaseSymplecticForm_apply (c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (z₁ z₂ : PhaseSpace) :
    phaseSymplecticForm c₁ c₂ hc₁ hc₂ z₁ z₂ =
      c₁ * (⟪z₁.1.1, z₂.1.2⟫_ℝ - ⟪z₁.1.2, z₂.1.1⟫_ℝ) +
        c₂ * (z₁.2.1 * z₂.2.2 - z₁.2.2 * z₂.2.1) := by
  simp [phaseSymplecticForm]

/-- Canonical symplectic form on `PhaseSpace` combining `TauCeti.stdSymplecticForm` on `(q, p)`
with `(ℰ₀ * t₀) • TauCeti.stdSymplecticForm` on `(ϖ, χ)`. -/
def vortexSymplecticForm (ℰ₀ t₀ : ℝ) (hℰ : 0 < ℰ₀) (ht : 0 < t₀) :
    TauCeti.SymplecticForm PhaseSpace :=
  phaseSymplecticForm 1 (ℰ₀ * t₀) one_ne_zero (mul_pos hℰ ht).ne'

private theorem vortexSymplecticForm_eq (ℰ₀ t₀ : ℝ) (hℰ : 0 < ℰ₀) (ht : 0 < t₀) :
    vortexSymplecticForm ℰ₀ t₀ hℰ ht =
      phaseSymplecticForm 1 (ℰ₀ * t₀) one_ne_zero (mul_pos hℰ ht).ne' := by rfl

@[simp]
theorem vortexSymplecticForm_apply (ℰ₀ t₀ : ℝ) (hℰ : 0 < ℰ₀) (ht : 0 < t₀)
    (z₁ z₂ : PhaseSpace) :
    vortexSymplecticForm ℰ₀ t₀ hℰ ht z₁ z₂ =
      (⟪z₁.1.1, z₂.1.2⟫_ℝ - ⟪z₁.1.2, z₂.1.1⟫_ℝ) +
        (ℰ₀ * t₀) * (z₁.2.1 * z₂.2.2 - z₁.2.2 * z₂.2.1) := by
  simp [vortexSymplecticForm]

/-- Conditional Hamiltonian `H^#` lifted to `PhaseSpace` (`\label{hamilt_1}`). -/
def conditionalHamiltonianOnPhase (P : PipeMedium) (z : PhaseSpace) : ℝ :=
  conditionalHamiltonian P.μ₀ P.energyScale P.ω z.1.2 z.2.1 z.2.2

theorem conditionalHamiltonianOnPhase_def (P : PipeMedium) (z : PhaseSpace) :
    conditionalHamiltonianOnPhase P z =
      conditionalHamiltonian P.μ₀ P.energyScale P.ω z.1.2 z.2.1 z.2.2 := by rfl

@[simp]
theorem conditionalHamiltonianOnPhase_apply (P : PipeMedium) (z : PhaseSpace) :
    conditionalHamiltonianOnPhase P z =
      ‖z.1.2‖ ^ 2 / (2 * P.μ₀) + P.energyScale * P.ω / 2 * (z.2.1 ^ 2 + z.2.2 ^ 2) := by
  rw [conditionalHamiltonianOnPhase_def, conditionalHamiltonian_def]

private noncomputable def qCoordCLM (j : Fin 3) : PhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ)))

private noncomputable def pCoordCLM (i : Fin 3) : PhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ)))

private noncomputable def varpiCoordCLM : PhaseSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ))

private noncomputable def chiCoordCLM : PhaseSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ))

private noncomputable def pProjCLM :
    PhaseSpace →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ))

private theorem innerSL_apply_eq (x y : EuclideanSpace ℝ (Fin 3)) :
    innerSL ℝ x y = ⟪x, y⟫_ℝ := rfl

private theorem qCoord_eq_clm (j : Fin 3) : qCoord j = qCoordCLM j := by
  funext z; simp [qCoordCLM]

private theorem pCoord_eq_clm (i : Fin 3) : pCoord i = pCoordCLM i := by
  funext z; simp [pCoordCLM]

private theorem varpiCoord_eq_clm : varpiCoord = varpiCoordCLM := by
  funext z; simp [varpiCoordCLM]

private theorem chiCoord_eq_clm : chiCoord = chiCoordCLM := by
  funext z; simp [chiCoordCLM]

private theorem fderiv_qCoord (j : Fin 3) (z : PhaseSpace) :
    fderiv ℝ (qCoord j) z = qCoordCLM j := by
  rw [qCoord_eq_clm, (qCoordCLM j).hasFDerivAt.fderiv]

private theorem fderiv_pCoord (i : Fin 3) (z : PhaseSpace) :
    fderiv ℝ (pCoord i) z = pCoordCLM i := by
  rw [pCoord_eq_clm, (pCoordCLM i).hasFDerivAt.fderiv]

private theorem fderiv_varpiCoord (z : PhaseSpace) :
    fderiv ℝ varpiCoord z = varpiCoordCLM := by
  rw [varpiCoord_eq_clm, varpiCoordCLM.hasFDerivAt.fderiv]

private theorem fderiv_chiCoord (z : PhaseSpace) :
    fderiv ℝ chiCoord z = chiCoordCLM := by
  rw [chiCoord_eq_clm, chiCoordCLM.hasFDerivAt.fderiv]

private theorem phase_hvf_qCoord (c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (j : Fin 3) (z : PhaseSpace) :
    (phaseSymplecticForm c₁ c₂ hc₁ hc₂).hamiltonianVectorField (qCoord j) z =
      ((0, -(c₁⁻¹) • EuclideanSpace.single j (1 : ℝ)), (0, 0)) := by
  symm
  rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  rw [fderiv_qCoord]
  simp [phaseSymplecticForm_apply, qCoordCLM, inner_neg_left, inner_smul_left, conj_trivial,
    EuclideanSpace.inner_single_left]
  field_simp

private theorem phase_hvf_pCoord (c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (i : Fin 3) (z : PhaseSpace) :
    (phaseSymplecticForm c₁ c₂ hc₁ hc₂).hamiltonianVectorField (pCoord i) z =
      ((c₁⁻¹ • EuclideanSpace.single i (1 : ℝ), 0), (0, 0)) := by
  symm
  rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  rw [fderiv_pCoord]
  simp [phaseSymplecticForm_apply, pCoordCLM, inner_smul_left, conj_trivial,
    EuclideanSpace.inner_single_left]
  field_simp

private theorem phase_hvf_varpiCoord (c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (z : PhaseSpace) :
    (phaseSymplecticForm c₁ c₂ hc₁ hc₂).hamiltonianVectorField varpiCoord z =
      ((0, 0), (0, -(1 / c₂))) := by
  symm
  rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  rw [fderiv_varpiCoord]
  simp [phaseSymplecticForm_apply, varpiCoordCLM]
  field_simp

private theorem phase_hvf_chiCoord (c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (z : PhaseSpace) :
    (phaseSymplecticForm c₁ c₂ hc₁ hc₂).hamiltonianVectorField chiCoord z =
      ((0, 0), (1 / c₂, 0)) := by
  symm
  rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  rw [fderiv_chiCoord]
  simp [phaseSymplecticForm_apply, chiCoordCLM]
  field_simp

private theorem hasFDerivAt_conditionalHamiltonianOnPhase (P : PipeMedium) (z : PhaseSpace) :
    HasFDerivAt (conditionalHamiltonianOnPhase P)
      ((1 / P.μ₀) • (innerSL ℝ z.1.2).comp pProjCLM +
        ((P.energyScale * P.ω * z.2.1) • varpiCoordCLM +
          (P.energyScale * P.ω * z.2.2) • chiCoordCLM)) z := by
  have hnorm : HasFDerivAt (fun w : PhaseSpace ↦ ‖w.1.2‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ z.1.2).comp pProjCLM) z :=
    pProjCLM.hasFDerivAt.norm_sq
  have hkin : HasFDerivAt (fun w : PhaseSpace ↦ ‖w.1.2‖ ^ 2 / (2 * P.μ₀))
      ((1 / P.μ₀) • (innerSL ℝ z.1.2).comp pProjCLM) z := by
    have hfun : (fun w : PhaseSpace ↦ ‖w.1.2‖ ^ 2 / (2 * P.μ₀)) =
        fun w : PhaseSpace ↦ 1 / (2 * P.μ₀) * ‖w.1.2‖ ^ 2 := by
      funext w; ring
    rw [hfun]
    refine (hnorm.const_mul (1 / (2 * P.μ₀))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    have hμ : P.μ₀ ≠ 0 := P.hμ₀.ne'
    field_simp
  have hvsq : HasFDerivAt (fun w : PhaseSpace ↦ w.2.1 ^ 2)
      ((2 * z.2.1) • varpiCoordCLM) z := by
    refine ((hasFDerivAt_pow 2 (x := z.2.1)).comp z varpiCoordCLM.hasFDerivAt).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [varpiCoordCLM]
  have hcsq : HasFDerivAt (fun w : PhaseSpace ↦ w.2.2 ^ 2)
      ((2 * z.2.2) • chiCoordCLM) z := by
    refine ((hasFDerivAt_pow 2 (x := z.2.2)).comp z chiCoordCLM.hasFDerivAt).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [chiCoordCLM]
  have hosc : HasFDerivAt
      (fun w : PhaseSpace ↦ P.energyScale * P.ω / 2 * (w.2.1 ^ 2 + w.2.2 ^ 2))
      ((P.energyScale * P.ω * z.2.1) • varpiCoordCLM +
        (P.energyScale * P.ω * z.2.2) • chiCoordCLM) z := by
    refine ((hvsq.add hcsq).const_mul (P.energyScale * P.ω / 2)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hfun : conditionalHamiltonianOnPhase P =
      fun w : PhaseSpace ↦ ‖w.1.2‖ ^ 2 / (2 * P.μ₀) +
        P.energyScale * P.ω / 2 * (w.2.1 ^ 2 + w.2.2 ^ 2) :=
    funext (conditionalHamiltonianOnPhase_apply P)
  rw [hfun]
  exact hkin.add hosc

private theorem differentiableAt_conditionalHamiltonianOnPhase (P : PipeMedium)
    (z : PhaseSpace) : DifferentiableAt ℝ (conditionalHamiltonianOnPhase P) z :=
  (hasFDerivAt_conditionalHamiltonianOnPhase P z).differentiableAt

private theorem phase_hvf_conditionalHamiltonian (P : PipeMedium)
    (c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (z : PhaseSpace) :
    (phaseSymplecticForm c₁ c₂ hc₁ hc₂).hamiltonianVectorField
        (conditionalHamiltonianOnPhase P) z =
      (((c₁⁻¹ / P.μ₀) • z.1.2, 0),
        ((P.energyScale * P.ω / c₂) * z.2.2, -(P.energyScale * P.ω / c₂) * z.2.1)) := by
  symm
  rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  rw [(hasFDerivAt_conditionalHamiltonianOnPhase P z).fderiv]
  simp only [phaseSymplecticForm_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    pProjCLM, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_eq,
    inner_zero_left, sub_zero, inner_smul_left, conj_trivial, varpiCoordCLM, chiCoordCLM,
    smul_eq_mul]
  field_simp
  ring

/-- Canonical Poisson bracket `{q_j, p_i} = δ_{ji}`. -/
theorem poissonBracket_q_p (P : PipeMedium) (j i : Fin 3) (z : PhaseSpace) :
    (vortexSymplecticForm P.energyScale P.timeScale P.energyScale_pos
      P.timeScale_pos).poissonBracket (qCoord j) (pCoord i) z =
      if j = i then 1 else 0 := by
  rw [vortexSymplecticForm_eq, TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    fderiv_qCoord, phase_hvf_pCoord]
  simp [qCoordCLM, PiLp.single_apply]

/-- Canonical Poisson bracket `{p_i, q_j} = -δ_{ij}`
(the corrected sign relative to Eq. (261)). -/
theorem poissonBracket_p_q (P : PipeMedium) (i j : Fin 3) (z : PhaseSpace) :
    (vortexSymplecticForm P.energyScale P.timeScale P.energyScale_pos
      P.timeScale_pos).poissonBracket (pCoord i) (qCoord j) z =
      -(if i = j then 1 else 0) := by
  rw [← TauCeti.SymplecticForm.neg_poissonBracket, poissonBracket_q_p]
  by_cases h : i = j <;> simp [h, eq_comm]

/-- Canonical Poisson bracket `{ϖ, χ} = 1 / (ℰ₀ t₀)`. -/
theorem poissonBracket_varpi_chi (P : PipeMedium) (z : PhaseSpace) :
    (vortexSymplecticForm P.energyScale P.timeScale P.energyScale_pos
      P.timeScale_pos).poissonBracket varpiCoord chiCoord z =
      1 / (P.energyScale * P.timeScale) := by
  rw [vortexSymplecticForm_eq, TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    fderiv_varpiCoord, phase_hvf_chiCoord]
  simp [varpiCoordCLM]

/-- Canonical Poisson bracket `{χ, ϖ} = -(1 / (ℰ₀ t₀))`. -/
theorem poissonBracket_chi_varpi (P : PipeMedium) (z : PhaseSpace) :
    (vortexSymplecticForm P.energyScale P.timeScale P.energyScale_pos
      P.timeScale_pos).poissonBracket chiCoord varpiCoord z =
      -(1 / (P.energyScale * P.timeScale)) := by
  rw [← TauCeti.SymplecticForm.neg_poissonBracket, poissonBracket_varpi_chi]

/-- Vanishing Poisson bracket `{q_i, q_j} = 0`. -/
theorem poissonBracket_q_q (P : PipeMedium) (i j : Fin 3) (z : PhaseSpace) :
    (vortexSymplecticForm P.energyScale P.timeScale P.energyScale_pos
      P.timeScale_pos).poissonBracket (qCoord i) (qCoord j) z = 0 := by
  rw [vortexSymplecticForm_eq, TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    fderiv_qCoord, phase_hvf_qCoord]
  simp [qCoordCLM]

/-- Vanishing Poisson bracket `{p_i, p_j} = 0`. -/
theorem poissonBracket_p_p (P : PipeMedium) (i j : Fin 3) (z : PhaseSpace) :
    (vortexSymplecticForm P.energyScale P.timeScale P.energyScale_pos
      P.timeScale_pos).poissonBracket (pCoord i) (pCoord j) z = 0 := by
  rw [vortexSymplecticForm_eq, TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    fderiv_pCoord, phase_hvf_pCoord]
  simp [pCoordCLM]

/-- Vanishing Poisson bracket `{q_j, ϖ} = 0`. -/
theorem poissonBracket_q_varpi (P : PipeMedium) (j : Fin 3) (z : PhaseSpace) :
    (vortexSymplecticForm P.energyScale P.timeScale P.energyScale_pos
      P.timeScale_pos).poissonBracket (qCoord j) varpiCoord z = 0 := by
  rw [vortexSymplecticForm_eq, TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    fderiv_qCoord, phase_hvf_varpiCoord]
  simp [qCoordCLM]

/-- Vanishing Poisson bracket `{q_j, χ} = 0`. -/
theorem poissonBracket_q_chi (P : PipeMedium) (j : Fin 3) (z : PhaseSpace) :
    (vortexSymplecticForm P.energyScale P.timeScale P.energyScale_pos
      P.timeScale_pos).poissonBracket (qCoord j) chiCoord z = 0 := by
  rw [vortexSymplecticForm_eq, TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    fderiv_qCoord, phase_hvf_chiCoord]
  simp [qCoordCLM]

/-- Vanishing Poisson bracket `{p_i, ϖ} = 0`. -/
theorem poissonBracket_p_varpi (P : PipeMedium) (i : Fin 3) (z : PhaseSpace) :
    (vortexSymplecticForm P.energyScale P.timeScale P.energyScale_pos
      P.timeScale_pos).poissonBracket (pCoord i) varpiCoord z = 0 := by
  rw [vortexSymplecticForm_eq, TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    fderiv_pCoord, phase_hvf_varpiCoord]
  simp [pCoordCLM]

/-- Vanishing Poisson bracket `{p_i, χ} = 0`. -/
theorem poissonBracket_p_chi (P : PipeMedium) (i : Fin 3) (z : PhaseSpace) :
    (vortexSymplecticForm P.energyScale P.timeScale P.energyScale_pos
      P.timeScale_pos).poissonBracket (pCoord i) chiCoord z = 0 := by
  rw [vortexSymplecticForm_eq, TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    fderiv_pCoord, phase_hvf_chiCoord]
  simp [pCoordCLM]

/-- Explicit formula for the Hamiltonian vector field `X_{H^#}` of
`conditionalHamiltonianOnPhase P`. -/
theorem hamiltonianVectorField_conditionalHamiltonian (P : PipeMedium) (z : PhaseSpace) :
    (vortexSymplecticForm P.energyScale P.timeScale P.energyScale_pos
      P.timeScale_pos).hamiltonianVectorField (conditionalHamiltonianOnPhase P) z =
      (((1 / P.μ₀) • z.1.2, 0),
        ((P.ω / P.timeScale) * z.2.2, -(P.ω / P.timeScale) * z.2.1)) := by
  rw [vortexSymplecticForm_eq, phase_hvf_conditionalHamiltonian]
  have hE : P.energyScale ≠ 0 := P.energyScale_pos.ne'
  simp [mul_div_mul_left _ _ hE]

/-- Poisson bracket `{q_j, H^#} = p_j / μ₀`. -/
theorem poissonBracket_q_hamiltonian (P : PipeMedium) (j : Fin 3) (z : PhaseSpace) :
    (vortexSymplecticForm P.energyScale P.timeScale P.energyScale_pos
      P.timeScale_pos).poissonBracket (qCoord j) (conditionalHamiltonianOnPhase P) z =
      z.1.2 j / P.μ₀ := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_qCoord,
    hamiltonianVectorField_conditionalHamiltonian]
  simp [qCoordCLM, div_eq_inv_mul]

/-- Poisson bracket `{p_j, H^#} = 0`. -/
theorem poissonBracket_p_hamiltonian (P : PipeMedium) (j : Fin 3) (z : PhaseSpace) :
    (vortexSymplecticForm P.energyScale P.timeScale P.energyScale_pos
      P.timeScale_pos).poissonBracket (pCoord j) (conditionalHamiltonianOnPhase P) z = 0 := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_pCoord,
    hamiltonianVectorField_conditionalHamiltonian]
  simp [pCoordCLM]

/-- Poisson bracket `{χ, H^#} = -(ω / t₀) ϖ`. -/
theorem poissonBracket_chi_hamiltonian (P : PipeMedium) (z : PhaseSpace) :
    (vortexSymplecticForm P.energyScale P.timeScale P.energyScale_pos
      P.timeScale_pos).poissonBracket chiCoord (conditionalHamiltonianOnPhase P) z =
      -(P.ω / P.timeScale) * z.2.1 := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_chiCoord,
    hamiltonianVectorField_conditionalHamiltonian]
  simp [chiCoordCLM]

/-- Poisson bracket `{ϖ, H^#} = (ω / t₀) χ`. -/
theorem poissonBracket_varpi_hamiltonian (P : PipeMedium) (z : PhaseSpace) :
    (vortexSymplecticForm P.energyScale P.timeScale P.energyScale_pos
      P.timeScale_pos).poissonBracket varpiCoord (conditionalHamiltonianOnPhase P) z =
      (P.ω / P.timeScale) * z.2.2 := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_varpiCoord,
    hamiltonianVectorField_conditionalHamiltonian]
  simp [varpiCoordCLM]

/-- Integral curve of the conditional Hamiltonian `H^#` with respect to conditional time `t^#`,
satisfying `(χ, ϖ) = oscillatorCoords R P.Rf ϕ₀ P.ω (t^# / t₀)` (`Talalov_14_June_26.tex`,
lines 275–285). -/
def hamiltonianFlow (P : PipeMedium) (R ϕ₀ : ℝ)
    (q₀ p₀ : EuclideanSpace ℝ (Fin 3)) (tSharp : ℝ) : PhaseSpace :=
  ((q₀ + (tSharp / P.μ₀) • p₀, p₀),
    ((oscillatorCoords R P.Rf ϕ₀ P.ω (tSharp / P.timeScale)).2,
      (oscillatorCoords R P.Rf ϕ₀ P.ω (tSharp / P.timeScale)).1))

theorem hamiltonianFlow_def (P : PipeMedium) (R ϕ₀ : ℝ)
    (q₀ p₀ : EuclideanSpace ℝ (Fin 3)) (tSharp : ℝ) :
    hamiltonianFlow P R ϕ₀ q₀ p₀ tSharp =
      ((q₀ + (tSharp / P.μ₀) • p₀, p₀),
        ((oscillatorCoords R P.Rf ϕ₀ P.ω (tSharp / P.timeScale)).2,
          (oscillatorCoords R P.Rf ϕ₀ P.ω (tSharp / P.timeScale)).1)) := by rfl

@[simp]
theorem hamiltonianFlow_q (P : PipeMedium) (R ϕ₀ : ℝ)
    (q₀ p₀ : EuclideanSpace ℝ (Fin 3)) (tSharp : ℝ) :
    (hamiltonianFlow P R ϕ₀ q₀ p₀ tSharp).1.1 = q₀ + (tSharp / P.μ₀) • p₀ := by rfl

@[simp]
theorem hamiltonianFlow_p (P : PipeMedium) (R ϕ₀ : ℝ)
    (q₀ p₀ : EuclideanSpace ℝ (Fin 3)) (tSharp : ℝ) :
    (hamiltonianFlow P R ϕ₀ q₀ p₀ tSharp).1.2 = p₀ := by rfl

@[simp]
theorem hamiltonianFlow_varpi (P : PipeMedium) (R ϕ₀ : ℝ)
    (q₀ p₀ : EuclideanSpace ℝ (Fin 3)) (tSharp : ℝ) :
    (hamiltonianFlow P R ϕ₀ q₀ p₀ tSharp).2.1 =
      (oscillatorCoords R P.Rf ϕ₀ P.ω (tSharp / P.timeScale)).2 := by rfl

@[simp]
theorem hamiltonianFlow_chi (P : PipeMedium) (R ϕ₀ : ℝ)
    (q₀ p₀ : EuclideanSpace ℝ (Fin 3)) (tSharp : ℝ) :
    (hamiltonianFlow P R ϕ₀ q₀ p₀ tSharp).2.2 =
      (oscillatorCoords R P.Rf ϕ₀ P.ω (tSharp / P.timeScale)).1 := by rfl

/-- `hamiltonianFlow` is an integral curve of `X_{H^#}` at every conditional time `t^#`. -/
theorem hasDerivAt_hamiltonianFlow (P : PipeMedium) (R ϕ₀ : ℝ)
    (q₀ p₀ : EuclideanSpace ℝ (Fin 3)) (tSharp : ℝ) :
    HasDerivAt (hamiltonianFlow P R ϕ₀ q₀ p₀)
      ((vortexSymplecticForm P.energyScale P.timeScale P.energyScale_pos
        P.timeScale_pos).hamiltonianVectorField (conditionalHamiltonianOnPhase P)
        (hamiltonianFlow P R ϕ₀ q₀ p₀ tSharp)) tSharp := by
  rw [hamiltonianVectorField_conditionalHamiltonian]
  have hq : HasDerivAt (fun t ↦ q₀ + (t / P.μ₀) • p₀) ((1 / P.μ₀) • p₀) tSharp := by
    have ht : HasDerivAt (fun t : ℝ ↦ t / P.μ₀) (1 / P.μ₀) tSharp := by
      simpa using (hasDerivAt_id tSharp).div_const P.μ₀
    simpa using (ht.smul_const p₀).const_add q₀
  have hp : HasDerivAt (fun _ : ℝ ↦ p₀) 0 tSharp := hasDerivAt_const tSharp p₀
  have htScaled : HasDerivAt (fun t : ℝ ↦ t / P.timeScale) (1 / P.timeScale) tSharp := by
    simpa using (hasDerivAt_id tSharp).div_const P.timeScale
  have hosc := HasDerivAt.scomp tSharp
    (hasDerivAt_oscillatorCoords R P.Rf ϕ₀ P.ω (tSharp / P.timeScale)) htScaled
  have hosc_swap : HasDerivAt
      (fun t ↦ ((oscillatorCoords R P.Rf ϕ₀ P.ω (t / P.timeScale)).2,
        (oscillatorCoords R P.Rf ϕ₀ P.ω (t / P.timeScale)).1))
      ((P.ω / P.timeScale) * (oscillatorCoords R P.Rf ϕ₀ P.ω (tSharp / P.timeScale)).1,
        -(P.ω / P.timeScale) * (oscillatorCoords R P.Rf ϕ₀ P.ω (tSharp / P.timeScale)).2)
      tSharp := by
    have h2 : HasDerivAt
        (fun t ↦ (oscillatorCoords R P.Rf ϕ₀ P.ω (t / P.timeScale)).2)
        ((P.ω / P.timeScale) * (oscillatorCoords R P.Rf ϕ₀ P.ω (tSharp / P.timeScale)).1)
        tSharp := by
      refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt
        tSharp hosc).congr_deriv ?_
      simp [ContinuousLinearMap.coe_snd']
      ring
    have h1 : HasDerivAt
        (fun t ↦ (oscillatorCoords R P.Rf ϕ₀ P.ω (t / P.timeScale)).1)
        (-(P.ω / P.timeScale) * (oscillatorCoords R P.Rf ϕ₀ P.ω (tSharp / P.timeScale)).2)
        tSharp := by
      refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt
        tSharp hosc).congr_deriv ?_
      simp [ContinuousLinearMap.coe_fst']
      ring
    exact h2.prodMk h1
  have hfun : hamiltonianFlow P R ϕ₀ q₀ p₀ = fun t ↦
      ((q₀ + (t / P.μ₀) • p₀, p₀),
        ((oscillatorCoords R P.Rf ϕ₀ P.ω (t / P.timeScale)).2,
          (oscillatorCoords R P.Rf ϕ₀ P.ω (t / P.timeScale)).1)) :=
    funext (hamiltonianFlow_def P R ϕ₀ q₀ p₀)
  rw [hfun]
  exact (hq.prodMk hp).prodMk hosc_swap

/-- Conservation of the conditional Hamiltonian `H^#` along `hamiltonianFlow`, proved via
`TauCeti.SymplecticForm.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField`. -/
theorem conditionalHamiltonian_conserved_along_flow (P : PipeMedium) (R ϕ₀ : ℝ)
    (q₀ p₀ : EuclideanSpace ℝ (Fin 3)) (t₀ tSharp : ℝ) :
    conditionalHamiltonianOnPhase P (hamiltonianFlow P R ϕ₀ q₀ p₀ tSharp) =
      conditionalHamiltonianOnPhase P (hamiltonianFlow P R ϕ₀ q₀ p₀ t₀) := by
  exact (vortexSymplecticForm P.energyScale P.timeScale P.energyScale_pos
    P.timeScale_pos).apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
    isPreconnected_univ
    (fun t _ ↦ (hasDerivAt_hamiltonianFlow P R ϕ₀ q₀ p₀ t).hasDerivWithinAt)
    (fun t _ ↦ differentiableAt_conditionalHamiltonianOnPhase P _)
    (Set.mem_univ t₀) (Set.mem_univ tSharp)

/-- Center drift `q(t^#) = q(0) + α R (t^# / t₀) b` extracted from the exact LIA solution
(`\label{our_sol}`, line 288). -/
def liaCenterFlow (P : PipeMedium) (α R : ℝ) (q₀ : EuclideanSpace ℝ (Fin 3))
    (tSharp : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  q₀ + (α * R * (tSharp / P.timeScale)) • WithLp.toLp 2 ![0, 0, 1]

theorem liaCenterFlow_def (P : PipeMedium) (α R : ℝ) (q₀ : EuclideanSpace ℝ (Fin 3))
    (tSharp : ℝ) :
    liaCenterFlow P α R q₀ tSharp =
      q₀ + (α * R * (tSharp / P.timeScale)) • WithLp.toLp 2 ![0, 0, 1] := by rfl

/-- Exact decomposition of the scaled LIA filament into its drifting center `liaCenterFlow`
plus the rotating ring circle. -/
theorem scaled_circularVortexFilament_eq_liaCenterFlow_add (P : PipeMedium) (α ω R ϕ₀ : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 3)) (tSharp ξ : ℝ) (hR : R ≠ 0) :
    R • circularVortexFilament α ω R ϕ₀ q₀ (tSharp / P.timeScale) ξ =
      liaCenterFlow P α R q₀ tSharp +
        R • WithLp.toLp 2 ![Real.cos (ξ + (ϕ₀ + ω * (tSharp / P.timeScale))),
          Real.sin (ξ + (ϕ₀ + ω * (tSharp / P.timeScale))), 0] := by
  rw [liaCenterFlow_def, circularVortexFilament_def]
  ext i
  fin_cases i
  · simp [mul_add, mul_div_cancel₀ _ hR]
  · simp [mul_add, mul_div_cancel₀ _ hR]
  · simp [mul_add, mul_div_cancel₀ _ hR]; ring

/-- Comparison between the Hamiltonian center motion `q_H(t^#)` and the LIA center motion
`q_LIA(t^#)` (`Talalov_14_June_26.tex`, lines 284–288). -/
theorem hamiltonian_vs_lia_drift (P : PipeMedium) (α R ϕ₀ : ℝ)
    (q₀ p₀ : EuclideanSpace ℝ (Fin 3)) (tSharp : ℝ) :
    (hamiltonianFlow P R ϕ₀ q₀ p₀ tSharp).1.1 - liaCenterFlow P α R q₀ tSharp =
      tSharp • ((1 / P.μ₀) • p₀ - (α * R / P.timeScale) • WithLp.toLp 2 ![0, 0, 1]) := by
  rw [hamiltonianFlow_q, liaCenterFlow_def]
  ext i
  fin_cases i
  · simp [div_eq_mul_inv]; ring
  · simp [div_eq_mul_inv]; ring
  · simp [div_eq_mul_inv]; ring

/-! ### Erratum 1: Printed Poisson Bracket Sign Contradicts `q(t^#) = q(0) + (p / μ₀) t^#` -/

private theorem fderiv_conditionalHamiltonianOnPhase_eq_sum (P : PipeMedium) (z : PhaseSpace) :
    fderiv ℝ (conditionalHamiltonianOnPhase P) z =
      ∑ i : Fin 3, (z.1.2 i / P.μ₀) • fderiv ℝ (pCoord i) z +
        (P.energyScale * P.ω * z.2.1) • fderiv ℝ varpiCoord z +
        (P.energyScale * P.ω * z.2.2) • fderiv ℝ chiCoord z := by
  rw [(hasFDerivAt_conditionalHamiltonianOnPhase P z).fderiv]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, pProjCLM,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_eq,
    fderiv_pCoord, fderiv_varpiCoord, fderiv_chiCoord, pCoordCLM, varpiCoordCLM, chiCoordCLM,
    smul_eq_mul, PiLp.inner_apply, EuclideanSpace.coe_proj, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial]
  ring

/-- **Erratum 1 (universal disproof under all standing hypotheses):**
For *any* symplectic form `ω` on `PhaseSpace` satisfying the printed bracket sign
`{p_i, q_j} = δ_{ij}` (`Talalov_14_June_26.tex`, line 261) and vanishing cross brackets
`{ϖ, q_j} = {χ, q_j} = 0`, the Poisson bracket `{q_j, H^#}` necessarily equals `-(p_j / μ₀)`,
strictly contradicting the forward drift `{q_j, H^#} = +(p_j / μ₀)` whenever `p_j ≠ 0`. -/
theorem erratum_printed_poisson_bracket_sign_contradicts_flow (P : PipeMedium)
    (ω : TauCeti.SymplecticForm PhaseSpace)
    (hpq : ∀ i j z, ω.poissonBracket (pCoord i) (qCoord j) z = if i = j then 1 else 0)
    (hvq : ∀ j z, ω.poissonBracket varpiCoord (qCoord j) z = 0)
    (hcq : ∀ j z, ω.poissonBracket chiCoord (qCoord j) z = 0)
    (j : Fin 3) (z : PhaseSpace) :
    ω.poissonBracket (qCoord j) (conditionalHamiltonianOnPhase P) z = -(z.1.2 j / P.μ₀) ∧
      (z.1.2 j ≠ 0 →
        ω.poissonBracket (qCoord j) (conditionalHamiltonianOnPhase P) z ≠ z.1.2 j / P.μ₀) := by
  have hval :
      ω.poissonBracket (qCoord j) (conditionalHamiltonianOnPhase P) z = -(z.1.2 j / P.μ₀) := by
    rw [TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv,
      fderiv_conditionalHamiltonianOnPhase_eq_sum]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    have hpf : ∀ i : Fin 3, fderiv ℝ (pCoord i) z (ω.hamiltonianVectorField (qCoord j) z) =
        if i = j then 1 else 0 := fun i ↦ by
      rw [← ω.poissonBracket_eq_fderiv]; exact hpq i j z
    have hvf : fderiv ℝ varpiCoord z (ω.hamiltonianVectorField (qCoord j) z) = 0 := by
      rw [← ω.poissonBracket_eq_fderiv]; exact hvq j z
    have hcf : fderiv ℝ chiCoord z (ω.hamiltonianVectorField (qCoord j) z) = 0 := by
      rw [← ω.poissonBracket_eq_fderiv]; exact hcq j z
    simp_rw [hpf, hvf, hcf, mul_zero, add_zero]
    fin_cases j <;> simp
  refine ⟨hval, fun hp hEq ↦ ?_⟩
  rw [hval] at hEq
  have h0 : z.1.2 j / P.μ₀ = 0 := by linarith
  exact hp ((div_eq_zero_iff.mp h0).resolve_right P.hμ₀.ne')

/-- Sign-flipped symplectic form matching `{p_i, q_j} = δ_{ij}` and `{ϖ, χ} = 1 / (ℰ₀ t₀)`
literally as printed in `Talalov_14_June_26.tex`, line 261. -/
def printedSignSymplecticForm (ℰ₀ t₀ : ℝ) (hℰ : 0 < ℰ₀) (ht : 0 < t₀) :
    TauCeti.SymplecticForm PhaseSpace :=
  phaseSymplecticForm (-1) (ℰ₀ * t₀) (by norm_num) (mul_pos hℰ ht).ne'

private theorem printedSignSymplecticForm_eq (ℰ₀ t₀ : ℝ) (hℰ : 0 < ℰ₀) (ht : 0 < t₀) :
    printedSignSymplecticForm ℰ₀ t₀ hℰ ht =
      phaseSymplecticForm (-1) (ℰ₀ * t₀) (by norm_num) (mul_pos hℰ ht).ne' := by rfl

@[simp]
theorem printedSignSymplecticForm_apply (ℰ₀ t₀ : ℝ) (hℰ : 0 < ℰ₀) (ht : 0 < t₀)
    (z₁ z₂ : PhaseSpace) :
    printedSignSymplecticForm ℰ₀ t₀ hℰ ht z₁ z₂ =
      -(⟪z₁.1.1, z₂.1.2⟫_ℝ - ⟪z₁.1.2, z₂.1.1⟫_ℝ) +
        (ℰ₀ * t₀) * (z₁.2.1 * z₂.2.2 - z₁.2.2 * z₂.2.1) := by
  simp [printedSignSymplecticForm]

/-- **Erratum 1 (concrete non-vacuous counterexample on `sampleMedium`):**
The sign-flipped form `printedSignSymplecticForm` satisfies all printed Poisson brackets of
`Talalov_14_June_26.tex`, line 261 (`{p_i, q_j} = δ_{ij}`, `{ϖ, χ} = 1/(ℰ₀ t₀)`, and all
vanishing brackets), and its Hamiltonian flow from `((0, (1, 0, 0)), (0, 0))` moves backward to
`q_0(1) = -1 / 500000 ≠ 1 / 500000`. -/
theorem erratum_printed_sign_counterexample_on_sampleMedium :
    let ω := printedSignSymplecticForm sampleMedium.energyScale sampleMedium.timeScale
      sampleMedium.energyScale_pos sampleMedium.timeScale_pos
    let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let γ : ℝ → PhaseSpace := fun t ↦ ((-(t / sampleMedium.μ₀) • p₀, p₀), (0, 0))
    (∀ i j z, ω.poissonBracket (pCoord i) (qCoord j) z = if i = j then 1 else 0) ∧
    (∀ z, ω.poissonBracket varpiCoord chiCoord z =
      1 / (sampleMedium.energyScale * sampleMedium.timeScale)) ∧
    (∀ i j z, ω.poissonBracket (qCoord i) (qCoord j) z = 0) ∧
    (∀ i j z, ω.poissonBracket (pCoord i) (pCoord j) z = 0) ∧
    (∀ j z, ω.poissonBracket (qCoord j) varpiCoord z = 0) ∧
    (∀ j z, ω.poissonBracket (qCoord j) chiCoord z = 0) ∧
    (∀ i z, ω.poissonBracket (pCoord i) varpiCoord z = 0) ∧
    (∀ i z, ω.poissonBracket (pCoord i) chiCoord z = 0) ∧
    γ 0 = ((0, p₀), (0, 0)) ∧
    (∀ t, HasDerivAt γ (ω.hamiltonianVectorField (conditionalHamiltonianOnPhase sampleMedium)
      (γ t)) t) ∧
    qCoord 0 (γ 1) = -(1 / 500000) ∧
    qCoord 0 (γ 1) ≠ 1 / 500000 := by
  intro ω p₀ γ
  have hω : ω = phaseSymplecticForm (-1) (sampleMedium.energyScale * sampleMedium.timeScale)
      (by norm_num) (mul_pos sampleMedium.energyScale_pos sampleMedium.timeScale_pos).ne' :=
    printedSignSymplecticForm_eq _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j z
    rw [hω, TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_pCoord, phase_hvf_qCoord]
    simp [pCoordCLM, PiLp.single_apply]
  · intro z
    rw [hω, TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_varpiCoord,
      phase_hvf_chiCoord]
    simp [varpiCoordCLM]
  · intro i j z
    rw [hω, TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_qCoord, phase_hvf_qCoord]
    simp [qCoordCLM]
  · intro i j z
    rw [hω, TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_pCoord, phase_hvf_pCoord]
    simp [pCoordCLM]
  · intro j z
    rw [hω, TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_qCoord, phase_hvf_varpiCoord]
    simp [qCoordCLM]
  · intro j z
    rw [hω, TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_qCoord, phase_hvf_chiCoord]
    simp [qCoordCLM]
  · intro i z
    rw [hω, TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_pCoord, phase_hvf_varpiCoord]
    simp [pCoordCLM]
  · intro i z
    rw [hω, TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_pCoord, phase_hvf_chiCoord]
    simp [pCoordCLM]
  · simp [γ]
  · intro t
    rw [hω, phase_hvf_conditionalHamiltonian]
    have hE : sampleMedium.energyScale ≠ 0 := sampleMedium.energyScale_pos.ne'
    simp only [inv_neg, inv_one, mul_div_mul_left _ _ hE]
    have hq : HasDerivAt (fun s ↦ -(s / sampleMedium.μ₀) • p₀)
        (-(1 / sampleMedium.μ₀) • p₀) t := by
      have hs : HasDerivAt (fun s : ℝ ↦ -(s / sampleMedium.μ₀)) (-(1 / sampleMedium.μ₀)) t := by
        simpa [Pi.neg_def] using ((hasDerivAt_id t).div_const sampleMedium.μ₀).neg
      exact hs.smul_const p₀
    have hp : HasDerivAt (fun _ : ℝ ↦ p₀) 0 t := hasDerivAt_const t p₀
    have hosc : HasDerivAt (fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))) (0, 0) t := hasDerivAt_const t _
    have hprod : HasDerivAt (fun s ↦ ((-(s / sampleMedium.μ₀) • p₀, p₀), ((0 : ℝ), (0 : ℝ))))
        ((-(1 / sampleMedium.μ₀) • p₀, 0), (0, 0)) t :=
      (hq.prodMk hp).prodMk hosc
    simpa [γ, neg_div] using hprod
  · simp [γ, p₀]
  · simp [γ, p₀]
    norm_num

end Papers.arxiv_2606_15803
