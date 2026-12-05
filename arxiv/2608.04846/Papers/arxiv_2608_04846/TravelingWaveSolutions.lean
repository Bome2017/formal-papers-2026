module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. S. Samanta, S. Sahoo, Vijil Kumar, Rajib
   Mia, "Qualitative analysis, chaotic structure and exact solution of the nonlinear
   seventh-order Caudrey-Dodd-Gibbon-KP equation", arXiv:2608.04846,
   https://arxiv.org/abs/2608.04846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2608_04846.Equation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exact Traveling-Wave Solutions of the Seventh-Order Caudrey-Dodd-Gibbon-KP Equation

This module formalizes the `(G' / (G' + G + A))` traveling-wave expansion method and the
resulting exact traveling-wave solutions of the `(2 + 1)`-dimensional seventh-order
Caudrey-Dodd-Gibbon-KP (sCDG-KP) equation.

## Main declarations

* `IsAuxLinearODESolOn`, `auxRatio`, `IsAuxRiccatiSolOn`, `isAuxRiccatiSolOn_auxRatio`,
  `contDiffAt_of_isAuxRiccatiSolOn`: the second-order linear auxiliary ODE
  `G'' + B G' + C G + A C = 0`, its rational transformation `φ = G' / (G' + G + A)`, the
  associated Riccati ODE, and arbitrary-order smoothness of Riccati solutions on open sets.
* `coeffA0`, `coeffA1`, `coeffA2`, `waveSpeedSigma`, `expansionProfile`,
  `isSCDGKPOde6SolOn_expansionProfile`, `isSCDGKPSolutionOn_expansionProfile`,
  `isSCDGKPSolutionOn_of_isAuxLinearODESolOn`: the quadratic Riccati expansion coefficients,
  verification that `expansionProfile B C φ` solves the twice-integrated sixth-order reduced ODE
  with wave speed `waveSpeedSigma B C α ω`, and lifting to `(2 + 1)`-dimensional sCDG-KP
  solutions.
* `case1Num`, `case1Denom`, `case1Phi`, `case1Profile`, `case1WaveSolution`,
  `isAuxRiccatiSolOn_case1Phi`, `isSCDGKPSolutionOn_case1WaveSolution`,
  `case1Denom_ne_zero_of_pos`, `isSCDGKPSolution_case1WaveSolution_global`,
  `exists_nonconstant_global_case1WaveSolution`: exponential-hyperbolic solutions for
  `B ^ 2 - 4 * C > 0`, global smoothness under `1 - B + C > 0` with nonnegative non-both-zero
  constants, and non-constant global witnesses for `α = ±1`.
* `case2Num`, `case2Denom`, `case2Phi`, `case2Profile`, `case2WaveSolution`,
  `isAuxRiccatiSolOn_case2Phi`, `isSCDGKPSolutionOn_case2WaveSolution`, `case2Profile_periodic`,
  `exists_nonconstant_case2WaveSolution`: periodic trigonometric solutions for `B ^ 2 - 4 * C < 0`,
  periodicity with period `2 * π / √(-(B ^ 2 - 4 * C))`, and non-constant witnesses for `α = ±1`.

## Source correspondence

* Formalized from `arXiv:2608.04846v1` (`paper3.3.tex`), Section 2: the auxiliary ODE and
  expansion ansatz, the coefficient relations, the hyperbolic-exponential family, and the
  trigonometric
  family.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_04846

/-! ### Auxiliary Second-Order Linear ODE and Riccati Reduction -/

/-- Predicate that `G : ℝ → ℝ` is `C^2` and satisfies the auxiliary second-order linear ODE
`G'' + B G' + C G + A C = 0` on `I : Set ℝ`. -/
def IsAuxLinearODESolOn (B C A : ℝ) (I : Set ℝ) (G : ℝ → ℝ) : Prop :=
  (∀ ξ ∈ I, ContDiffAt ℝ 2 G ξ) ∧
    ∀ ξ ∈ I, iteratedDeriv 2 G ξ + B * deriv G ξ + C * G ξ + A * C = 0

/-- Definitional unfolding of `IsAuxLinearODESolOn` for `B`, `C`, `A`, `I`, and `G`. -/
theorem isAuxLinearODESolOn_def (B C A : ℝ) (I : Set ℝ) (G : ℝ → ℝ) :
    IsAuxLinearODESolOn B C A I G =
      ((∀ ξ ∈ I, ContDiffAt ℝ 2 G ξ) ∧
        ∀ ξ ∈ I, iteratedDeriv 2 G ξ + B * deriv G ξ + C * G ξ + A * C = 0) := rfl

/-- Characterization of `IsAuxLinearODESolOn` for `B`, `C`, `A`, `I`, and `G`. -/
@[simp, grind =]
theorem isAuxLinearODESolOn_iff (B C A : ℝ) (I : Set ℝ) (G : ℝ → ℝ) :
    IsAuxLinearODESolOn B C A I G ↔
      (∀ ξ ∈ I, ContDiffAt ℝ 2 G ξ) ∧
        ∀ ξ ∈ I, iteratedDeriv 2 G ξ + B * deriv G ξ + C * G ξ + A * C = 0 := Iff.rfl

/-- Monotonicity of `IsAuxLinearODESolOn` under `I ⊆ J` for `B`, `C`, `A`, and `G`. -/
theorem isAuxLinearODESolOn_mono {B C A : ℝ} {I J : Set ℝ} {G : ℝ → ℝ}
    (hIJ : I ⊆ J) (hG : IsAuxLinearODESolOn B C A J G) : IsAuxLinearODESolOn B C A I G :=
  ⟨fun ξ hξ ↦ hG.1 ξ (hIJ hξ), fun ξ hξ ↦ hG.2 ξ (hIJ hξ)⟩

/-- Rational transformation `G' ξ / (G' ξ + G ξ + A)` for `G : ℝ → ℝ`, `A : ℝ`, and `ξ : ℝ`. -/
def auxRatio (G : ℝ → ℝ) (A ξ : ℝ) : ℝ :=
  deriv G ξ / (deriv G ξ + G ξ + A)

/-- Definitional unfolding of `auxRatio` for `G`, `A`, and `ξ`. -/
theorem auxRatio_def (G : ℝ → ℝ) (A ξ : ℝ) :
    auxRatio G A ξ = deriv G ξ / (deriv G ξ + G ξ + A) := rfl

/-- Evaluation of `auxRatio` for `G`, `A`, and `ξ`. -/
@[simp, grind =]
theorem auxRatio_apply (G : ℝ → ℝ) (A ξ : ℝ) :
    auxRatio G A ξ = deriv G ξ / (deriv G ξ + G ξ + A) := rfl

/-- Predicate that `φ : ℝ → ℝ` is differentiable and satisfies the auxiliary Riccati equation
`φ' = -C + (2 * C - B) * φ + (B - C - 1) * φ ^ 2` on `I : Set ℝ`. -/
def IsAuxRiccatiSolOn (B C : ℝ) (I : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  (∀ ξ ∈ I, DifferentiableAt ℝ φ ξ) ∧
    ∀ ξ ∈ I, deriv φ ξ = -C + (2 * C - B) * φ ξ + (B - C - 1) * φ ξ ^ 2

/-- Definitional unfolding of `IsAuxRiccatiSolOn` for `B`, `C`, `I`, and `φ`. -/
theorem isAuxRiccatiSolOn_def (B C : ℝ) (I : Set ℝ) (φ : ℝ → ℝ) :
    IsAuxRiccatiSolOn B C I φ =
      ((∀ ξ ∈ I, DifferentiableAt ℝ φ ξ) ∧
        ∀ ξ ∈ I, deriv φ ξ = -C + (2 * C - B) * φ ξ + (B - C - 1) * φ ξ ^ 2) := rfl

/-- Characterization of `IsAuxRiccatiSolOn` for `B`, `C`, `I`, and `φ`. -/
@[simp, grind =]
theorem isAuxRiccatiSolOn_iff (B C : ℝ) (I : Set ℝ) (φ : ℝ → ℝ) :
    IsAuxRiccatiSolOn B C I φ ↔
      (∀ ξ ∈ I, DifferentiableAt ℝ φ ξ) ∧
        ∀ ξ ∈ I, deriv φ ξ = -C + (2 * C - B) * φ ξ + (B - C - 1) * φ ξ ^ 2 := Iff.rfl

/-- Monotonicity of `IsAuxRiccatiSolOn` under `I ⊆ J` for `B`, `C`, and `φ`. -/
theorem isAuxRiccatiSolOn_mono {B C : ℝ} {I J : Set ℝ} {φ : ℝ → ℝ}
    (hIJ : I ⊆ J) (hφ : IsAuxRiccatiSolOn B C J φ) : IsAuxRiccatiSolOn B C I φ :=
  ⟨fun ξ hξ ↦ hφ.1 ξ (hIJ hξ), fun ξ hξ ↦ hφ.2 ξ (hIJ hξ)⟩

/-- Reduction of a second-order linear auxiliary ODE solution `G` with non-vanishing denominator
`deriv G ξ + G ξ + A ≠ 0` on `I` to a solution `auxRatio G A` of the Riccati ODE on `I`. -/
theorem isAuxRiccatiSolOn_auxRatio {B C A : ℝ} {I : Set ℝ} {G : ℝ → ℝ}
    (hG : IsAuxLinearODESolOn B C A I G) (hden : ∀ ξ ∈ I, deriv G ξ + G ξ + A ≠ 0) :
    IsAuxRiccatiSolOn B C I (auxRatio G A) := by
  refine ⟨fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · have hG1 : DifferentiableAt ℝ G ξ := (hG.1 ξ hξ).differentiableAt (by norm_num)
    have hG2 : DifferentiableAt ℝ (deriv G) ξ :=
      ((hG.1 ξ hξ).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact hG2.div ((hG2.add hG1).add_const A) (hden ξ hξ)
  · have hG1 : HasDerivAt G (deriv G ξ) ξ :=
      ((hG.1 ξ hξ).differentiableAt (by norm_num)).hasDerivAt
    have hG2 : HasDerivAt (deriv G) (iteratedDeriv 2 G ξ) ξ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (((hG.1 ξ hξ).derivWithin (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasDerivAt
    have hden0 : HasDerivAt (fun η ↦ deriv G η + G η + A)
        (iteratedDeriv 2 G ξ + deriv G ξ) ξ := by
      change HasDerivAt (fun η ↦ (deriv G + G) η + A) (iteratedDeriv 2 G ξ + deriv G ξ) ξ
      exact (hG2.add hG1).add_const A
    have hdiv := hG2.div hden0 (hden ξ hξ)
    have hode := hG.2 ξ hξ
    have h2 : iteratedDeriv 2 G ξ = -B * deriv G ξ - C * G ξ - A * C := by linarith
    change deriv (auxRatio G A) ξ = _
    rw [show auxRatio G A = deriv G / (fun η ↦ deriv G η + G η + A) from rfl, hdiv.deriv, h2]
    simp only [Pi.div_apply]
    field_simp [hden ξ hξ]
    ring

/-- Any solution `φ` of the auxiliary Riccati equation on an open set `I : Set ℝ` is `C^n` at
every `ξ ∈ I` for every `n : ℕ`. -/
theorem contDiffAt_of_isAuxRiccatiSolOn {B C : ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hI : IsOpen I) (hφ : IsAuxRiccatiSolOn B C I φ) (n : ℕ) {ξ : ℝ} (hξ : ξ ∈ I) :
    ContDiffAt ℝ n φ ξ := by
  have hcon : ContDiffOn ℝ n φ I := by
    induction n with
    | zero =>
      exact contDiffOn_zero.mpr fun η hη ↦ (hφ.1 η hη).continuousAt.continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hI]
      refine ⟨fun η hη ↦ (hφ.1 η hη).differentiableWithinAt, by simp, ?_⟩
      refine ContDiffOn.congr ?_ (fun η hη ↦ hφ.2 η hη)
      exact ((contDiffOn_const.add (contDiffOn_const.mul ih)).add
        (contDiffOn_const.mul (ih.pow 2)))
  exact hcon.contDiffAt (hI.mem_nhds hξ)

/-! ### Expansion Coefficients and General Traveling-Wave Solution -/

/-- Constant coefficient `a₀ = -2 (C - B C + C²)` in the `N = 2` expansion. -/
def coeffA0 (B C : ℝ) : ℝ :=
  -2 * (C - B * C + C ^ 2)

/-- Definitional unfolding of `coeffA0` for `B` and `C`. -/
theorem coeffA0_def (B C : ℝ) : coeffA0 B C = -2 * (C - B * C + C ^ 2) := rfl

/-- Evaluation of `coeffA0` for `B` and `C`. -/
@[simp, grind =]
theorem coeffA0_apply (B C : ℝ) : coeffA0 B C = -2 * (C - B * C + C ^ 2) := rfl

/-- Linear coefficient `a₁ = 2 (-B + B² + 2 C - 3 B C + 2 C²)` in the `N = 2` expansion. -/
def coeffA1 (B C : ℝ) : ℝ :=
  2 * (-B + B ^ 2 + 2 * C - 3 * B * C + 2 * C ^ 2)

/-- Definitional unfolding of `coeffA1` for `B` and `C`. -/
theorem coeffA1_def (B C : ℝ) :
    coeffA1 B C = 2 * (-B + B ^ 2 + 2 * C - 3 * B * C + 2 * C ^ 2) := rfl

/-- Evaluation of `coeffA1` for `B` and `C`. -/
@[simp, grind =]
theorem coeffA1_apply (B C : ℝ) :
    coeffA1 B C = 2 * (-B + B ^ 2 + 2 * C - 3 * B * C + 2 * C ^ 2) := rfl

/-- Quadratic coefficient `a₂ = -2 (-1 + B - C)²` in the `N = 2` expansion. -/
def coeffA2 (B C : ℝ) : ℝ :=
  -2 * (-1 + B - C) ^ 2

/-- Definitional unfolding of `coeffA2` for `B` and `C`. -/
theorem coeffA2_def (B C : ℝ) : coeffA2 B C = -2 * (-1 + B - C) ^ 2 := rfl

/-- Evaluation of `coeffA2` for `B` and `C`. -/
@[simp, grind =]
theorem coeffA2_apply (B C : ℝ) : coeffA2 B C = -2 * (-1 + B - C) ^ 2 := rfl

/-- Traveling-wave speed `σ = B⁶ - 12 B⁴ C + 48 B² C² - 64 C³ + α ω²` for `B`, `C`, `α`, `ω`. -/
def waveSpeedSigma (B C α ω : ℝ) : ℝ :=
  B ^ 6 - 12 * B ^ 4 * C + 48 * B ^ 2 * C ^ 2 - 64 * C ^ 3 + α * ω ^ 2

/-- Definitional unfolding of `waveSpeedSigma` for `B`, `C`, `α`, and `ω`. -/
theorem waveSpeedSigma_def (B C α ω : ℝ) :
    waveSpeedSigma B C α ω =
      B ^ 6 - 12 * B ^ 4 * C + 48 * B ^ 2 * C ^ 2 - 64 * C ^ 3 + α * ω ^ 2 := rfl

/-- Evaluation of `waveSpeedSigma` for `B`, `C`, `α`, and `ω`. -/
@[simp, grind =]
theorem waveSpeedSigma_apply (B C α ω : ℝ) :
    waveSpeedSigma B C α ω =
      B ^ 6 - 12 * B ^ 4 * C + 48 * B ^ 2 * C ^ 2 - 64 * C ^ 3 + α * ω ^ 2 := rfl

/-- Quadratic expansion profile `a₀ + a₁ φ ξ + a₂ φ ξ ^ 2` for `B`, `C`, `φ`, and `ξ`. -/
def expansionProfile (B C : ℝ) (φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  coeffA0 B C + coeffA1 B C * φ ξ + coeffA2 B C * φ ξ ^ 2

/-- Definitional unfolding of `expansionProfile` for `B`, `C`, `φ`, and `ξ`. -/
theorem expansionProfile_def (B C : ℝ) (φ : ℝ → ℝ) (ξ : ℝ) :
    expansionProfile B C φ ξ =
      coeffA0 B C + coeffA1 B C * φ ξ + coeffA2 B C * φ ξ ^ 2 := rfl

/-- Evaluation of `expansionProfile` for `B`, `C`, `φ`, and `ξ`. -/
@[simp, grind =]
theorem expansionProfile_apply (B C : ℝ) (φ : ℝ → ℝ) (ξ : ℝ) :
    expansionProfile B C φ ξ =
      coeffA0 B C + coeffA1 B C * φ ξ + coeffA2 B C * φ ξ ^ 2 := rfl

/-- Smoothness of `expansionProfile B C φ` to arbitrary order `n : ℕ` on an open set `I`
whenever `φ` solves `IsAuxRiccatiSolOn B C I φ`. -/
theorem contDiffAt_expansionProfile (B C : ℝ) {I : Set ℝ} {φ : ℝ → ℝ}
    (hI : IsOpen I) (hφ : IsAuxRiccatiSolOn B C I φ) (n : ℕ) {ξ : ℝ} (hξ : ξ ∈ I) :
    ContDiffAt ℝ n (expansionProfile B C φ) ξ := by
  have hsm := contDiffAt_of_isAuxRiccatiSolOn hI hφ n hξ
  exact (contDiffAt_const.add (contDiffAt_const.mul hsm)).add
    (contDiffAt_const.mul (hsm.pow 2))

private lemma iteratedDeriv_succ_eq_of_isOpen {I : Set ℝ} (hI : IsOpen I)
    {f g : ℝ → ℝ} (k : ℕ) (hfg : ∀ η ∈ I, iteratedDeriv k f η = g η)
    {g' : ℝ → ℝ} (hg : ∀ η ∈ I, HasDerivAt g (g' η) η) :
    ∀ η ∈ I, iteratedDeriv (k + 1) f η = g' η := by
  intro η hη
  have hev : iteratedDeriv k f =ᶠ[nhds η] g :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds hη, hfg⟩
  rw [iteratedDeriv_succ, hev.deriv_eq, (hg η hη).deriv]

private lemma hasDerivAt_z_pow {z : ℝ → ℝ} {c ξ : ℝ} (hz : HasDerivAt z (z ξ ^ 2 - c) ξ)
    (m : ℕ) : HasDerivAt (fun η ↦ z η ^ m) (m * z ξ ^ (m - 1) * (z ξ ^ 2 - c)) ξ :=
  ((hz.pow m).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by ring)

/-- For any `B`, `C`, `α`, `ω`, open set `I`, and solution `φ` of `IsAuxRiccatiSolOn B C I φ`,
`expansionProfile B C φ` solves `sCDGKPOde6` on `I` with wave speed `waveSpeedSigma B C α ω`. -/
theorem isSCDGKPOde6SolOn_expansionProfile (B C α ω : ℝ) {I : Set ℝ} {φ : ℝ → ℝ}
    (hI : IsOpen I) (hφ : IsAuxRiccatiSolOn B C I φ) :
    IsSCDGKPOde6SolOn α ω (waveSpeedSigma B C α ω) I (expansionProfile B C φ) := by
  rw [isSCDGKPOde6SolOn_iff]
  refine ⟨fun ξ hξ ↦ contDiffAt_expansionProfile B C hI hφ 6 hξ, fun ξ hξ ↦ ?_⟩
  let c : ℝ := (B ^ 2 - 4 * C) / 4
  let z : ℝ → ℝ := fun η ↦ (B - C - 1) * φ η + (2 * C - B) / 2
  have hz : ∀ η ∈ I, HasDerivAt z (z η ^ 2 - c) η := by
    intro η hη
    have hd := ((hφ.1 η hη).hasDerivAt.const_mul (B - C - 1)).add_const ((2 * C - B) / 2)
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [hφ.2 η hη]
    simp only [z, c]
    ring
  have h0 : ∀ η ∈ I, iteratedDeriv 0 (expansionProfile B C φ) η =
      -2 * z η ^ 2 + 2 * c := by
    intro η _
    simp only [iteratedDeriv_zero, expansionProfile_apply, coeffA0_apply, coeffA1_apply,
      coeffA2_apply, z, c]
    ring
  have h1 := iteratedDeriv_succ_eq_of_isOpen hI 0 h0
      (g' := fun η ↦ -4 * z η ^ 3 + 4 * c * z η) fun η hη ↦ by
    have d2 := (hasDerivAt_z_pow (hz η hη) 2).const_mul (-2)
    have d0 := hasDerivAt_const η (2 * c)
    exact ((d2.add d0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply])).congr_deriv
      (by ring)
  have h2 := iteratedDeriv_succ_eq_of_isOpen hI 1 h1
      (g' := fun η ↦ -12 * z η ^ 4 + 16 * c * z η ^ 2 - 4 * c ^ 2) fun η hη ↦ by
    have d3 := (hasDerivAt_z_pow (hz η hη) 3).const_mul (-4)
    have d1 := (hasDerivAt_z_pow (hz η hη) 1).const_mul (4 * c)
    exact ((d3.add d1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply]; ring)).congr_deriv
      (by ring)
  have h3 := iteratedDeriv_succ_eq_of_isOpen hI 2 h2
      (g' := fun η ↦ -48 * z η ^ 5 + 80 * c * z η ^ 3 - 32 * c ^ 2 * z η) fun η hη ↦ by
    have d4 := (hasDerivAt_z_pow (hz η hη) 4).const_mul (-12)
    have d2 := (hasDerivAt_z_pow (hz η hη) 2).const_mul (16 * c)
    have d0 := hasDerivAt_const η (-4 * c ^ 2)
    exact (((d4.add d2).add d0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply]; ring)).congr_deriv
      (by ring)
  have h4 := iteratedDeriv_succ_eq_of_isOpen hI 3 h3
      (g' := fun η ↦ -240 * z η ^ 6 + 480 * c * z η ^ 4 - 272 * c ^ 2 * z η ^ 2 + 32 * c ^ 3)
      fun η hη ↦ by
    have d5 := (hasDerivAt_z_pow (hz η hη) 5).const_mul (-48)
    have d3 := (hasDerivAt_z_pow (hz η hη) 3).const_mul (80 * c)
    have d1 := (hasDerivAt_z_pow (hz η hη) 1).const_mul (-32 * c ^ 2)
    exact (((d5.add d3).add d1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply]; ring)).congr_deriv
      (by ring)
  have h5 := iteratedDeriv_succ_eq_of_isOpen hI 4 h4
      (g' := fun η ↦ -1440 * z η ^ 7 + 3360 * c * z η ^ 5 -
        2464 * c ^ 2 * z η ^ 3 + 544 * c ^ 3 * z η)
      fun η hη ↦ by
    have d6 := (hasDerivAt_z_pow (hz η hη) 6).const_mul (-240)
    have d4 := (hasDerivAt_z_pow (hz η hη) 4).const_mul (480 * c)
    have d2 := (hasDerivAt_z_pow (hz η hη) 2).const_mul (-272 * c ^ 2)
    have d0 := hasDerivAt_const η (32 * c ^ 3)
    exact ((((d6.add d4).add d2).add d0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply]; ring)).congr_deriv
      (by ring)
  have h6 := iteratedDeriv_succ_eq_of_isOpen hI 5 h5
      (g' := fun η ↦ -10080 * z η ^ 8 + 26880 * c * z η ^ 6 -
        24192 * c ^ 2 * z η ^ 4 + 7936 * c ^ 3 * z η ^ 2 - 544 * c ^ 4)
      fun η hη ↦ by
    have d7 := (hasDerivAt_z_pow (hz η hη) 7).const_mul (-1440)
    have d5 := (hasDerivAt_z_pow (hz η hη) 5).const_mul (3360 * c)
    have d3 := (hasDerivAt_z_pow (hz η hη) 3).const_mul (-2464 * c ^ 2)
    have d1 := (hasDerivAt_z_pow (hz η hη) 1).const_mul (544 * c ^ 3)
    exact ((((d7.add d5).add d3).add d1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply]; ring)).congr_deriv
      (by ring)
  have hU0 : expansionProfile B C φ ξ = -2 * z ξ ^ 2 + 2 * c := by
    simpa [iteratedDeriv_zero] using h0 ξ hξ
  have hsig : α * ω ^ 2 - waveSpeedSigma B C α ω = -64 * c ^ 3 := by
    simp only [waveSpeedSigma_apply, c]
    ring
  rw [sCDGKPOde6_def, hU0, h2 ξ hξ, h4 ξ hξ, h6 ξ hξ, hsig]
  ring

/-- Lifting a Riccati solution `φ` on an open set `I : Set ℝ` to a `(2 + 1)`-dimensional
traveling-wave solution of the sCDG-KP equation on the preimage of `I`. -/
theorem isSCDGKPSolutionOn_expansionProfile (B C α ω : ℝ) {I : Set ℝ} {φ : ℝ → ℝ}
    (hI : IsOpen I) (hφ : IsAuxRiccatiSolOn B C I φ) :
    IsSCDGKPSolutionOn α
      {p | travelingWavePhase ω (waveSpeedSigma B C α ω) p ∈ I}
      (travelingWaveMap ω (waveSpeedSigma B C α ω) (expansionProfile B C φ)) :=
  isSCDGKPSolutionOn_travelingWaveMap_of_isSCDGKPOde6SolOn hI
    (fun _ hξ ↦ contDiffAt_expansionProfile B C hI hφ 8 hξ)
    (isSCDGKPOde6SolOn_expansionProfile B C α ω hI hφ)

/-- Direct corollary lifting a second-order auxiliary linear ODE solution `G` with non-vanishing
denominator `deriv G ξ + G ξ + A ≠ 0` on an open set `I` to a `(2 + 1)`-dimensional sCDG-KP
traveling-wave solution. -/
theorem isSCDGKPSolutionOn_of_isAuxLinearODESolOn (B C A α ω : ℝ) {I : Set ℝ}
    {G : ℝ → ℝ} (hI : IsOpen I) (hG : IsAuxLinearODESolOn B C A I G)
    (hden : ∀ ξ ∈ I, deriv G ξ + G ξ + A ≠ 0) :
    IsSCDGKPSolutionOn α
      {p | travelingWavePhase ω (waveSpeedSigma B C α ω) p ∈ I}
      (travelingWaveMap ω (waveSpeedSigma B C α ω) (expansionProfile B C (auxRatio G A))) :=
  isSCDGKPSolutionOn_expansionProfile B C α ω hI (isAuxRiccatiSolOn_auxRatio hG hden)

/-! ### Hyperbolic-Exponential Traveling-Wave Solutions (`B ^ 2 - 4 * C > 0`) -/

/-- Numerator of the Case 1 auxiliary ratio for `B`, `C`, `c1`, `c2`, and `ξ`. -/
def case1Num (B C c1 c2 ξ : ℝ) : ℝ :=
  (B + Real.sqrt (B ^ 2 - 4 * C)) * c1 +
    Real.exp (Real.sqrt (B ^ 2 - 4 * C) * ξ) * (B - Real.sqrt (B ^ 2 - 4 * C)) * c2

/-- Definitional unfolding of `case1Num` for `B`, `C`, `c1`, `c2`, and `ξ`. -/
theorem case1Num_def (B C c1 c2 ξ : ℝ) :
    case1Num B C c1 c2 ξ =
      (B + Real.sqrt (B ^ 2 - 4 * C)) * c1 +
        Real.exp (Real.sqrt (B ^ 2 - 4 * C) * ξ) * (B - Real.sqrt (B ^ 2 - 4 * C)) * c2 := rfl

/-- Evaluation of `case1Num` for `B`, `C`, `c1`, `c2`, and `ξ`. -/
@[simp, grind =]
theorem case1Num_apply (B C c1 c2 ξ : ℝ) :
    case1Num B C c1 c2 ξ =
      (B + Real.sqrt (B ^ 2 - 4 * C)) * c1 +
        Real.exp (Real.sqrt (B ^ 2 - 4 * C) * ξ) * (B - Real.sqrt (B ^ 2 - 4 * C)) * c2 := rfl

/-- Denominator of the Case 1 auxiliary ratio for `B`, `C`, `c1`, `c2`, and `ξ`. -/
def case1Denom (B C c1 c2 ξ : ℝ) : ℝ :=
  (-2 + B + Real.sqrt (B ^ 2 - 4 * C)) * c1 +
    Real.exp (Real.sqrt (B ^ 2 - 4 * C) * ξ) * (-2 + B - Real.sqrt (B ^ 2 - 4 * C)) * c2

/-- Definitional unfolding of `case1Denom` for `B`, `C`, `c1`, `c2`, and `ξ`. -/
theorem case1Denom_def (B C c1 c2 ξ : ℝ) :
    case1Denom B C c1 c2 ξ =
      (-2 + B + Real.sqrt (B ^ 2 - 4 * C)) * c1 +
        Real.exp (Real.sqrt (B ^ 2 - 4 * C) * ξ) *
          (-2 + B - Real.sqrt (B ^ 2 - 4 * C)) * c2 := rfl

/-- Evaluation of `case1Denom` for `B`, `C`, `c1`, `c2`, and `ξ`. -/
@[simp, grind =]
theorem case1Denom_apply (B C c1 c2 ξ : ℝ) :
    case1Denom B C c1 c2 ξ =
      (-2 + B + Real.sqrt (B ^ 2 - 4 * C)) * c1 +
        Real.exp (Real.sqrt (B ^ 2 - 4 * C) * ξ) *
          (-2 + B - Real.sqrt (B ^ 2 - 4 * C)) * c2 := rfl

/-- Case 1 Riccati ratio `case1Num B C c1 c2 ξ / case1Denom B C c1 c2 ξ` for `B`, `C`, `c1`,
`c2`, and `ξ`. -/
def case1Phi (B C c1 c2 ξ : ℝ) : ℝ :=
  case1Num B C c1 c2 ξ / case1Denom B C c1 c2 ξ

/-- Definitional unfolding of `case1Phi` for `B`, `C`, `c1`, `c2`, and `ξ`. -/
theorem case1Phi_def (B C c1 c2 ξ : ℝ) :
    case1Phi B C c1 c2 ξ = case1Num B C c1 c2 ξ / case1Denom B C c1 c2 ξ := rfl

/-- Evaluation of `case1Phi` for `B`, `C`, `c1`, `c2`, and `ξ`. -/
@[simp, grind =]
theorem case1Phi_apply (B C c1 c2 ξ : ℝ) :
    case1Phi B C c1 c2 ξ = case1Num B C c1 c2 ξ / case1Denom B C c1 c2 ξ := rfl

/-- Case 1 one-dimensional wave profile `expansionProfile B C (case1Phi B C c1 c2) ξ` for `B`,
`C`, `c1`, `c2`, and `ξ`. -/
def case1Profile (B C c1 c2 ξ : ℝ) : ℝ :=
  expansionProfile B C (case1Phi B C c1 c2) ξ

/-- Definitional unfolding of `case1Profile` for `B`, `C`, `c1`, `c2`, and `ξ`. -/
theorem case1Profile_def (B C c1 c2 ξ : ℝ) :
    case1Profile B C c1 c2 ξ = expansionProfile B C (case1Phi B C c1 c2) ξ := rfl

/-- Evaluation of `case1Profile` for `B`, `C`, `c1`, `c2`, and `ξ`. -/
@[simp, grind =]
theorem case1Profile_apply (B C c1 c2 ξ : ℝ) :
    case1Profile B C c1 c2 ξ = expansionProfile B C (case1Phi B C c1 c2) ξ := rfl

/-- Case 1 `(2 + 1)`-dimensional traveling-wave solution for `B`, `C`, `α`, `ω`, `c1`, `c2`. -/
def case1WaveSolution (B C α ω c1 c2 : ℝ) : TauCeti.CoordinateSpace 3 → ℝ :=
  travelingWaveMap ω (waveSpeedSigma B C α ω) (case1Profile B C c1 c2)

/-- Definitional unfolding of `case1WaveSolution` for `B`, `C`, `α`, `ω`, `c1`, `c2`, and `p`. -/
theorem case1WaveSolution_def (B C α ω c1 c2 : ℝ) (p : TauCeti.CoordinateSpace 3) :
    case1WaveSolution B C α ω c1 c2 p =
      travelingWaveMap ω (waveSpeedSigma B C α ω) (case1Profile B C c1 c2) p := rfl

/-- Evaluation of `case1WaveSolution` for `B`, `C`, `α`, `ω`, `c1`, `c2`, and `p`. -/
@[simp, grind =]
theorem case1WaveSolution_apply (B C α ω c1 c2 : ℝ) (p : TauCeti.CoordinateSpace 3) :
    case1WaveSolution B C α ω c1 c2 p =
      travelingWaveMap ω (waveSpeedSigma B C α ω) (case1Profile B C c1 c2) p := rfl

private lemma isOpen_case1Domain (B C c1 c2 : ℝ) :
    IsOpen {ξ : ℝ | case1Denom B C c1 c2 ξ ≠ 0} := by
  have hcont : Continuous (case1Denom B C c1 c2) := by
    unfold case1Denom
    fun_prop
  exact isOpen_compl_singleton.preimage hcont

private lemma riccati_quotient_identity {N N' D D' B C : ℝ} (hD : D ≠ 0)
    (hpoly : N' * D - N * D' = -C * D ^ 2 + (2 * C - B) * N * D + (B - C - 1) * N ^ 2) :
    (N' * D - N * D') / D ^ 2 = -C + (2 * C - B) * (N / D) + (B - C - 1) * (N / D) ^ 2 := by
  field_simp [hD]
  linear_combination hpoly

/-- Verification that `case1Phi B C c1 c2` solves the auxiliary Riccati ODE on the non-vanishing
locus `{ξ | case1Denom B C c1 c2 ξ ≠ 0}` when `0 < B ^ 2 - 4 * C`. -/
theorem isAuxRiccatiSolOn_case1Phi {B C : ℝ} (c1 c2 : ℝ) (hΓ : 0 < B ^ 2 - 4 * C) :
    IsAuxRiccatiSolOn B C {ξ | case1Denom B C c1 c2 ξ ≠ 0} (case1Phi B C c1 c2) := by
  set r : ℝ := Real.sqrt (B ^ 2 - 4 * C)
  have hr2 : r ^ 2 = B ^ 2 - 4 * C := Real.sq_sqrt hΓ.le
  have hC : C = (B ^ 2 - r ^ 2) / 4 := by linarith
  refine ⟨fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · have hnum : DifferentiableAt ℝ (case1Num B C c1 c2) ξ := by
      unfold case1Num
      fun_prop
    have hden : DifferentiableAt ℝ (case1Denom B C c1 c2) ξ := by
      unfold case1Denom
      fun_prop
    exact hnum.div hden hξ
  · have hexp : HasDerivAt (fun η ↦ Real.exp (r * η)) (Real.exp (r * ξ) * (r * 1)) ξ :=
      ((hasDerivAt_id ξ).const_mul r).exp
    have hnum : HasDerivAt (case1Num B C c1 c2)
        (0 + Real.exp (r * ξ) * (r * 1) * (B - r) * c2) ξ := by
      change HasDerivAt (fun η ↦ (B + r) * c1 + Real.exp (r * η) * (B - r) * c2) _ ξ
      exact (hasDerivAt_const ξ ((B + r) * c1)).add ((hexp.mul_const (B - r)).mul_const c2)
    have hden : HasDerivAt (case1Denom B C c1 c2)
        (0 + Real.exp (r * ξ) * (r * 1) * (-2 + B - r) * c2) ξ := by
      change HasDerivAt (fun η ↦ (-2 + B + r) * c1 + Real.exp (r * η) * (-2 + B - r) * c2) _ ξ
      exact (hasDerivAt_const ξ ((-2 + B + r) * c1)).add
        ((hexp.mul_const (-2 + B - r)).mul_const c2)
    have hdiv := hnum.div hden hξ
    change deriv (case1Phi B C c1 c2) ξ = _
    rw [show case1Phi B C c1 c2 = case1Num B C c1 c2 / case1Denom B C c1 c2 from rfl, hdiv.deriv]
    refine riccati_quotient_identity hξ ?_
    simp only [case1Num_apply, case1Denom_apply]
    rw [show Real.sqrt (B ^ 2 - 4 * C) = r from rfl, hC]
    ring

/-- The Case 1 traveling-wave map `case1WaveSolution B C α ω c1 c2` solves the `(2 + 1)`-dimensional
sCDG-KP equation on the non-vanishing locus of `case1Denom` when `0 < B ^ 2 - 4 * C`. -/
theorem isSCDGKPSolutionOn_case1WaveSolution {B C : ℝ} (α ω c1 c2 : ℝ)
    (hΓ : 0 < B ^ 2 - 4 * C) :
    IsSCDGKPSolutionOn α
      {p | case1Denom B C c1 c2 (travelingWavePhase ω (waveSpeedSigma B C α ω) p) ≠ 0}
      (case1WaveSolution B C α ω c1 c2) :=
  isSCDGKPSolutionOn_expansionProfile B C α ω
    (isOpen_case1Domain B C c1 c2) (isAuxRiccatiSolOn_case1Phi c1 c2 hΓ)

/-- Specialization of `isSCDGKPSolutionOn_case1WaveSolution` to the standard sCDG-KP parameter
values `α = 1` or `α = -1`. -/
theorem isSCDGKPSolutionOn_case1WaveSolution_pm_one {B C α : ℝ} (ω c1 c2 : ℝ)
    (hα : α = 1 ∨ α = -1) (hΓ : 0 < B ^ 2 - 4 * C) :
    IsSCDGKPSolutionOn α
      {p | case1Denom B C c1 c2 (travelingWavePhase ω (waveSpeedSigma B C α ω) p) ≠ 0}
      (case1WaveSolution B C α ω c1 c2) := by
  rcases hα with rfl | rfl <;> exact isSCDGKPSolutionOn_case1WaveSolution _ ω c1 c2 hΓ

/-- Global non-vanishing of `case1Denom B C c1 c2 ξ` when `0 < B ^ 2 - 4 * C`, `0 < 1 - B + C`,
`0 ≤ c1`, `0 ≤ c2`, and `c1 ≠ 0 ∨ c2 ≠ 0`. -/
theorem case1Denom_ne_zero_of_pos {B C c1 c2 : ℝ} (hΓ : 0 < B ^ 2 - 4 * C)
    (hpos : 0 < 1 - B + C) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc : c1 ≠ 0 ∨ c2 ≠ 0) (ξ : ℝ) :
    case1Denom B C c1 c2 ξ ≠ 0 := by
  set r : ℝ := Real.sqrt (B ^ 2 - 4 * C)
  have hr2 : r ^ 2 = B ^ 2 - 4 * C := Real.sq_sqrt hΓ.le
  set a : ℝ := -2 + B + r
  set b : ℝ := -2 + B - r
  have hab : a * b = 4 * (1 - B + C) := by
    dsimp [a, b]
    linear_combination -hr2
  have hab_pos : 0 < a * b := by linarith
  have hexp_pos : 0 < Real.exp (r * ξ) := Real.exp_pos (r * ξ)
  change a * c1 + Real.exp (r * ξ) * b * c2 ≠ 0
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hb : b < 0 := neg_of_mul_pos_right hab_pos ha.le
    rcases hc with hc1' | hc2'
    · have hc1_pos : 0 < c1 := lt_of_le_of_ne hc1 hc1'.symm
      have h1 : a * c1 < 0 := mul_neg_of_neg_of_pos ha hc1_pos
      have h2 : Real.exp (r * ξ) * b * c2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hexp_pos.le hb.le) hc2
      linarith
    · have hc2_pos : 0 < c2 := lt_of_le_of_ne hc2 hc2'.symm
      have h1 : a * c1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le hc1
      have h2 : Real.exp (r * ξ) * b * c2 < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hexp_pos hb) hc2_pos
      linarith
  · exfalso
    rw [ha, zero_mul] at hab_pos
    exact lt_irrefl 0 hab_pos
  · have hb : 0 < b := pos_of_mul_pos_right hab_pos ha.le
    rcases hc with hc1' | hc2'
    · have hc1_pos : 0 < c1 := lt_of_le_of_ne hc1 hc1'.symm
      have h1 : 0 < a * c1 := mul_pos ha hc1_pos
      have h2 : 0 ≤ Real.exp (r * ξ) * b * c2 :=
        mul_nonneg (mul_nonneg hexp_pos.le hb.le) hc2
      linarith
    · have hc2_pos : 0 < c2 := lt_of_le_of_ne hc2 hc2'.symm
      have h1 : 0 ≤ a * c1 := mul_nonneg ha.le hc1
      have h2 : 0 < Real.exp (r * ξ) * b * c2 :=
        mul_pos (mul_pos hexp_pos hb) hc2_pos
      linarith

/-- Global smoothness theorem: under `0 < B ^ 2 - 4 * C`, `0 < 1 - B + C`, `0 ≤ c1`, `0 ≤ c2`,
and `c1 ≠ 0 ∨ c2 ≠ 0`, `case1WaveSolution B C α ω c1 c2` is a global solution of the sCDG-KP
equation on `Set.univ`. -/
theorem isSCDGKPSolution_case1WaveSolution_global {B C : ℝ} (α ω : ℝ) {c1 c2 : ℝ}
    (hΓ : 0 < B ^ 2 - 4 * C) (hpos : 0 < 1 - B + C) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hc : c1 ≠ 0 ∨ c2 ≠ 0) :
    IsSCDGKPSolution α (case1WaveSolution B C α ω c1 c2) := by
  have huniv :
      {p | case1Denom B C c1 c2 (travelingWavePhase ω (waveSpeedSigma B C α ω) p) ≠ 0} =
        Set.univ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact case1Denom_ne_zero_of_pos hΓ hpos hc1 hc2 hc _
  rw [isSCDGKPSolution_def, ← huniv]
  exact isSCDGKPSolutionOn_case1WaveSolution α ω c1 c2 hΓ

/-- Global Case 1 sCDG-KP solution theorem specialized to `α = 1 ∨ α = -1`. -/
theorem isSCDGKPSolution_case1WaveSolution_global_pm_one {B C α : ℝ} (ω : ℝ) {c1 c2 : ℝ}
    (hα : α = 1 ∨ α = -1) (hΓ : 0 < B ^ 2 - 4 * C) (hpos : 0 < 1 - B + C)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc : c1 ≠ 0 ∨ c2 ≠ 0) :
    IsSCDGKPSolution α (case1WaveSolution B C α ω c1 c2) := by
  rcases hα with rfl | rfl <;>
    exact isSCDGKPSolution_case1WaveSolution_global _ ω hΓ hpos hc1 hc2 hc

/-- Existence of non-constant global Case 1 traveling-wave solutions of the `(2 + 1)`-dimensional
sCDG-KP equation for both `α = 1` and `α = -1`. -/
theorem exists_nonconstant_global_case1WaveSolution {α : ℝ} (hα : α = 1 ∨ α = -1) :
    ∃ B C ω c1 c2 : ℝ,
      0 < B ^ 2 - 4 * C ∧
      IsSCDGKPSolution α (case1WaveSolution B C α ω c1 c2) ∧
      ∃ p q : TauCeti.CoordinateSpace 3,
        case1WaveSolution B C α ω c1 c2 p ≠ case1WaveSolution B C α ω c1 c2 q := by
  refine ⟨-3, 0, 1, 1, 1, by norm_num, ?_, 0, EuclideanSpace.single 0 1, ?_⟩
  · exact isSCDGKPSolution_case1WaveSolution_global_pm_one 1 hα
      (by norm_num) (by norm_num) zero_le_one zero_le_one (Or.inl one_ne_zero)
  · have hsqrt : Real.sqrt ((-3 : ℝ) ^ 2 - 4 * 0) = 3 := by
      rw [show (-3 : ℝ) ^ 2 - 4 * 0 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h0 : case1Profile (-3) 0 1 1 0 = 72 / 25 := by
      unfold case1Profile expansionProfile case1Phi case1Num case1Denom coeffA0 coeffA1 coeffA2
      rw [hsqrt]
      norm_num
    have h1 : case1Profile (-3) 0 1 1 1 = 72 * Real.exp 3 / (1 + 4 * Real.exp 3) ^ 2 := by
      have hphi1 : case1Phi (-3) 0 1 1 1 = 3 * Real.exp 3 / (1 + 4 * Real.exp 3) := by
        unfold case1Phi case1Num case1Denom
        rw [hsqrt, show (3 : ℝ) * 1 = 3 by ring]
        have hnum : (-3 + 3 : ℝ) * 1 + Real.exp 3 * (-3 - 3) * 1 =
            (-2) * (3 * Real.exp 3) := by
          ring
        have hden : (-2 + -3 + 3 : ℝ) * 1 + Real.exp 3 * (-2 + -3 - 3) * 1 =
            (-2) * (1 + 4 * Real.exp 3) := by
          ring
        rw [hnum, hden]
        exact mul_div_mul_left _ _ (by norm_num)
      unfold case1Profile expansionProfile coeffA0 coeffA1 coeffA2
      rw [hphi1]
      have hden : (1 + 4 * Real.exp 3 : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have hp0 : travelingWavePhase 1 (waveSpeedSigma (-3) 0 α 1) 0 = 0 := by
      simp [travelingWavePhase_apply]
    have hq0 : travelingWavePhase 1 (waveSpeedSigma (-3) 0 α 1)
        (EuclideanSpace.single 0 1) = 1 := by
      simp [travelingWavePhase_apply]
    rw [case1WaveSolution_apply, travelingWaveMap_apply, hp0, h0,
      case1WaveSolution_apply, travelingWaveMap_apply, hq0, h1]
    have hexp : 1 < Real.exp 3 := Real.one_lt_exp_iff.mpr (by norm_num)
    intro heq
    have hden_pos : 0 < (1 + 4 * Real.exp 3) ^ 2 := by positivity
    have hcross : (72 : ℝ) * (1 + 4 * Real.exp 3) ^ 2 = 25 * (72 * Real.exp 3) := by
      calc (72 : ℝ) * (1 + 4 * Real.exp 3) ^ 2
          = (72 / 25) * (25 * (1 + 4 * Real.exp 3) ^ 2) := by ring
        _ = (72 * Real.exp 3 / (1 + 4 * Real.exp 3) ^ 2) *
              (25 * (1 + 4 * Real.exp 3) ^ 2) := by rw [heq]
        _ = 25 * (72 * Real.exp 3) := by field_simp
    nlinarith

/-! ### Periodic Trigonometric Traveling-Wave Solutions (`B ^ 2 - 4 * C < 0`) -/

/-- Numerator of the Case 2 auxiliary ratio for `B`, `C`, `C1`, `C2`, and `ξ`. -/
def case2Num (B C C1 C2 ξ : ℝ) : ℝ :=
  Real.sin (Real.sqrt (-(B ^ 2 - 4 * C)) * ξ / 2) *
      (Real.sqrt (-(B ^ 2 - 4 * C)) * C1 + B * C2) +
    Real.cos (Real.sqrt (-(B ^ 2 - 4 * C)) * ξ / 2) *
      (B * C1 - Real.sqrt (-(B ^ 2 - 4 * C)) * C2)

/-- Definitional unfolding of `case2Num` for `B`, `C`, `C1`, `C2`, and `ξ`. -/
theorem case2Num_def (B C C1 C2 ξ : ℝ) :
    case2Num B C C1 C2 ξ =
      Real.sin (Real.sqrt (-(B ^ 2 - 4 * C)) * ξ / 2) *
          (Real.sqrt (-(B ^ 2 - 4 * C)) * C1 + B * C2) +
        Real.cos (Real.sqrt (-(B ^ 2 - 4 * C)) * ξ / 2) *
          (B * C1 - Real.sqrt (-(B ^ 2 - 4 * C)) * C2) := rfl

/-- Evaluation of `case2Num` for `B`, `C`, `C1`, `C2`, and `ξ`. -/
@[simp, grind =]
theorem case2Num_apply (B C C1 C2 ξ : ℝ) :
    case2Num B C C1 C2 ξ =
      Real.sin (Real.sqrt (-(B ^ 2 - 4 * C)) * ξ / 2) *
          (Real.sqrt (-(B ^ 2 - 4 * C)) * C1 + B * C2) +
        Real.cos (Real.sqrt (-(B ^ 2 - 4 * C)) * ξ / 2) *
          (B * C1 - Real.sqrt (-(B ^ 2 - 4 * C)) * C2) := rfl

/-- Denominator of the Case 2 auxiliary ratio for `B`, `C`, `C1`, `C2`, and `ξ`. -/
def case2Denom (B C C1 C2 ξ : ℝ) : ℝ :=
  Real.sin (Real.sqrt (-(B ^ 2 - 4 * C)) * ξ / 2) *
      (Real.sqrt (-(B ^ 2 - 4 * C)) * C1 + (B - 2) * C2) +
    Real.cos (Real.sqrt (-(B ^ 2 - 4 * C)) * ξ / 2) *
      ((B - 2) * C1 - Real.sqrt (-(B ^ 2 - 4 * C)) * C2)

/-- Definitional unfolding of `case2Denom` for `B`, `C`, `C1`, `C2`, and `ξ`. -/
theorem case2Denom_def (B C C1 C2 ξ : ℝ) :
    case2Denom B C C1 C2 ξ =
      Real.sin (Real.sqrt (-(B ^ 2 - 4 * C)) * ξ / 2) *
          (Real.sqrt (-(B ^ 2 - 4 * C)) * C1 + (B - 2) * C2) +
        Real.cos (Real.sqrt (-(B ^ 2 - 4 * C)) * ξ / 2) *
          ((B - 2) * C1 - Real.sqrt (-(B ^ 2 - 4 * C)) * C2) := rfl

/-- Evaluation of `case2Denom` for `B`, `C`, `C1`, `C2`, and `ξ`. -/
@[simp, grind =]
theorem case2Denom_apply (B C C1 C2 ξ : ℝ) :
    case2Denom B C C1 C2 ξ =
      Real.sin (Real.sqrt (-(B ^ 2 - 4 * C)) * ξ / 2) *
          (Real.sqrt (-(B ^ 2 - 4 * C)) * C1 + (B - 2) * C2) +
        Real.cos (Real.sqrt (-(B ^ 2 - 4 * C)) * ξ / 2) *
          ((B - 2) * C1 - Real.sqrt (-(B ^ 2 - 4 * C)) * C2) := rfl

/-- Case 2 Riccati ratio `case2Num B C C1 C2 ξ / case2Denom B C C1 C2 ξ` for `B`, `C`, `C1`,
`C2`, and `ξ`. -/
def case2Phi (B C C1 C2 ξ : ℝ) : ℝ :=
  case2Num B C C1 C2 ξ / case2Denom B C C1 C2 ξ

/-- Definitional unfolding of `case2Phi` for `B`, `C`, `C1`, `C2`, and `ξ`. -/
theorem case2Phi_def (B C C1 C2 ξ : ℝ) :
    case2Phi B C C1 C2 ξ = case2Num B C C1 C2 ξ / case2Denom B C C1 C2 ξ := rfl

/-- Evaluation of `case2Phi` for `B`, `C`, `C1`, `C2`, and `ξ`. -/
@[simp, grind =]
theorem case2Phi_apply (B C C1 C2 ξ : ℝ) :
    case2Phi B C C1 C2 ξ = case2Num B C C1 C2 ξ / case2Denom B C C1 C2 ξ := rfl

/-- Case 2 one-dimensional wave profile `expansionProfile B C (case2Phi B C C1 C2) ξ` for `B`,
`C`, `C1`, `C2`, and `ξ`. -/
def case2Profile (B C C1 C2 ξ : ℝ) : ℝ :=
  expansionProfile B C (case2Phi B C C1 C2) ξ

/-- Definitional unfolding of `case2Profile` for `B`, `C`, `C1`, `C2`, and `ξ`. -/
theorem case2Profile_def (B C C1 C2 ξ : ℝ) :
    case2Profile B C C1 C2 ξ = expansionProfile B C (case2Phi B C C1 C2) ξ := rfl

/-- Evaluation of `case2Profile` for `B`, `C`, `C1`, `C2`, and `ξ`. -/
@[simp, grind =]
theorem case2Profile_apply (B C C1 C2 ξ : ℝ) :
    case2Profile B C C1 C2 ξ = expansionProfile B C (case2Phi B C C1 C2) ξ := rfl

/-- Case 2 `(2 + 1)`-dimensional traveling-wave solution for `B`, `C`, `α`, `ω`, `C1`, `C2`. -/
def case2WaveSolution (B C α ω C1 C2 : ℝ) : TauCeti.CoordinateSpace 3 → ℝ :=
  travelingWaveMap ω (waveSpeedSigma B C α ω) (case2Profile B C C1 C2)

/-- Definitional unfolding of `case2WaveSolution` for `B`, `C`, `α`, `ω`, `C1`, `C2`, and `p`. -/
theorem case2WaveSolution_def (B C α ω C1 C2 : ℝ) (p : TauCeti.CoordinateSpace 3) :
    case2WaveSolution B C α ω C1 C2 p =
      travelingWaveMap ω (waveSpeedSigma B C α ω) (case2Profile B C C1 C2) p := rfl

/-- Evaluation of `case2WaveSolution` for `B`, `C`, `α`, `ω`, `C1`, `C2`, and `p`. -/
@[simp, grind =]
theorem case2WaveSolution_apply (B C α ω C1 C2 : ℝ) (p : TauCeti.CoordinateSpace 3) :
    case2WaveSolution B C α ω C1 C2 p =
      travelingWaveMap ω (waveSpeedSigma B C α ω) (case2Profile B C C1 C2) p := rfl

private lemma isOpen_case2Domain (B C C1 C2 : ℝ) :
    IsOpen {ξ : ℝ | case2Denom B C C1 C2 ξ ≠ 0} := by
  have hcont : Continuous (case2Denom B C C1 C2) := by
    unfold case2Denom
    fun_prop
  exact isOpen_compl_singleton.preimage hcont

/-- Verification that `case2Phi B C C1 C2` solves the auxiliary Riccati ODE on the non-vanishing
locus `{ξ | case2Denom B C C1 C2 ξ ≠ 0}` when `B ^ 2 - 4 * C < 0`. -/
theorem isAuxRiccatiSolOn_case2Phi {B C : ℝ} (C1 C2 : ℝ) (hΓ : B ^ 2 - 4 * C < 0) :
    IsAuxRiccatiSolOn B C {ξ | case2Denom B C C1 C2 ξ ≠ 0} (case2Phi B C C1 C2) := by
  set r : ℝ := Real.sqrt (-(B ^ 2 - 4 * C))
  have hr2 : r ^ 2 = -(B ^ 2 - 4 * C) := Real.sq_sqrt (by linarith)
  have hC : C = (B ^ 2 + r ^ 2) / 4 := by linarith
  refine ⟨fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · have hnum : DifferentiableAt ℝ (case2Num B C C1 C2) ξ := by
      unfold case2Num
      fun_prop
    have hden : DifferentiableAt ℝ (case2Denom B C C1 C2) ξ := by
      unfold case2Denom
      fun_prop
    exact hnum.div hden hξ
  · have hang : HasDerivAt (fun η ↦ r * η / 2) (r * 1 / 2) ξ :=
      ((hasDerivAt_id ξ).const_mul r).div_const 2
    have hsin : HasDerivAt (fun η ↦ Real.sin (r * η / 2))
        (Real.cos (r * ξ / 2) * (r * 1 / 2)) ξ := hang.sin
    have hcos : HasDerivAt (fun η ↦ Real.cos (r * η / 2))
        (-Real.sin (r * ξ / 2) * (r * 1 / 2)) ξ := hang.cos
    have hnum : HasDerivAt (case2Num B C C1 C2)
        (Real.cos (r * ξ / 2) * (r * 1 / 2) * (r * C1 + B * C2) +
          -Real.sin (r * ξ / 2) * (r * 1 / 2) * (B * C1 - r * C2)) ξ := by
      change HasDerivAt
        (fun η ↦ Real.sin (r * η / 2) * (r * C1 + B * C2) +
          Real.cos (r * η / 2) * (B * C1 - r * C2)) _ ξ
      exact (hsin.mul_const (r * C1 + B * C2)).add (hcos.mul_const (B * C1 - r * C2))
    have hden : HasDerivAt (case2Denom B C C1 C2)
        (Real.cos (r * ξ / 2) * (r * 1 / 2) * (r * C1 + (B - 2) * C2) +
          -Real.sin (r * ξ / 2) * (r * 1 / 2) * ((B - 2) * C1 - r * C2)) ξ := by
      change HasDerivAt
        (fun η ↦ Real.sin (r * η / 2) * (r * C1 + (B - 2) * C2) +
          Real.cos (r * η / 2) * ((B - 2) * C1 - r * C2)) _ ξ
      exact (hsin.mul_const (r * C1 + (B - 2) * C2)).add (hcos.mul_const ((B - 2) * C1 - r * C2))
    have hdiv := hnum.div hden hξ
    change deriv (case2Phi B C C1 C2) ξ = _
    rw [show case2Phi B C C1 C2 = case2Num B C C1 C2 / case2Denom B C C1 C2 from rfl, hdiv.deriv]
    refine riccati_quotient_identity hξ ?_
    simp only [case2Num_apply, case2Denom_apply]
    rw [show Real.sqrt (-(B ^ 2 - 4 * C)) = r from rfl, hC]
    ring

/-- The Case 2 traveling-wave map `case2WaveSolution B C α ω C1 C2` solves the `(2 + 1)`-dimensional
sCDG-KP equation on the non-vanishing locus of `case2Denom` when `B ^ 2 - 4 * C < 0`. -/
theorem isSCDGKPSolutionOn_case2WaveSolution {B C : ℝ} (α ω C1 C2 : ℝ)
    (hΓ : B ^ 2 - 4 * C < 0) :
    IsSCDGKPSolutionOn α
      {p | case2Denom B C C1 C2 (travelingWavePhase ω (waveSpeedSigma B C α ω) p) ≠ 0}
      (case2WaveSolution B C α ω C1 C2) :=
  isSCDGKPSolutionOn_expansionProfile B C α ω
    (isOpen_case2Domain B C C1 C2) (isAuxRiccatiSolOn_case2Phi C1 C2 hΓ)

/-- Specialization of `isSCDGKPSolutionOn_case2WaveSolution` to the standard sCDG-KP parameter
values `α = 1` or `α = -1`. -/
theorem isSCDGKPSolutionOn_case2WaveSolution_pm_one {B C α : ℝ} (ω C1 C2 : ℝ)
    (hα : α = 1 ∨ α = -1) (hΓ : B ^ 2 - 4 * C < 0) :
    IsSCDGKPSolutionOn α
      {p | case2Denom B C C1 C2 (travelingWavePhase ω (waveSpeedSigma B C α ω) p) ≠ 0}
      (case2WaveSolution B C α ω C1 C2) := by
  rcases hα with rfl | rfl <;> exact isSCDGKPSolutionOn_case2WaveSolution _ ω C1 C2 hΓ

/-- Periodicity of `case2Profile B C C1 C2` with period `2 * π / √(-(B ^ 2 - 4 * C))` when
`B ^ 2 - 4 * C < 0`. -/
theorem case2Profile_periodic {B C : ℝ} (C1 C2 : ℝ) (hΓ : B ^ 2 - 4 * C < 0) (ξ : ℝ) :
    case2Profile B C C1 C2 (ξ + 2 * Real.pi / Real.sqrt (-(B ^ 2 - 4 * C))) =
      case2Profile B C C1 C2 ξ := by
  set r : ℝ := Real.sqrt (-(B ^ 2 - 4 * C))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hang : r * (ξ + 2 * Real.pi / r) / 2 = r * ξ / 2 + Real.pi := by
    field_simp [hr_pos.ne']
  have hnum : case2Num B C C1 C2 (ξ + 2 * Real.pi / r) = -case2Num B C C1 C2 ξ := by
    simp only [case2Num_apply]
    rw [show Real.sqrt (-(B ^ 2 - 4 * C)) = r from rfl, hang, Real.sin_add_pi, Real.cos_add_pi]
    ring
  have hden : case2Denom B C C1 C2 (ξ + 2 * Real.pi / r) = -case2Denom B C C1 C2 ξ := by
    simp only [case2Denom_apply]
    rw [show Real.sqrt (-(B ^ 2 - 4 * C)) = r from rfl, hang, Real.sin_add_pi, Real.cos_add_pi]
    ring
  have hphi : case2Phi B C C1 C2 (ξ + 2 * Real.pi / r) = case2Phi B C C1 C2 ξ := by
    rw [case2Phi_apply, case2Phi_apply, hnum, hden, neg_div_neg_eq]
  simp only [case2Profile_apply, expansionProfile_apply, hphi]

/-- Existence of non-constant periodic Case 2 traveling-wave solutions of the `(2 + 1)`-dimensional
sCDG-KP equation for both `α = 1` and `α = -1`. -/
theorem exists_nonconstant_case2WaveSolution {α : ℝ} (hα : α = 1 ∨ α = -1) :
    ∃ B C ω C1 C2 : ℝ,
      B ^ 2 - 4 * C < 0 ∧
      (∀ ξ : ℝ,
        case2Profile B C C1 C2 (ξ + 2 * Real.pi / Real.sqrt (-(B ^ 2 - 4 * C))) =
          case2Profile B C C1 C2 ξ) ∧
      IsSCDGKPSolutionOn α
        {p | case2Denom B C C1 C2 (travelingWavePhase ω (waveSpeedSigma B C α ω) p) ≠ 0}
        (case2WaveSolution B C α ω C1 C2) ∧
      ∃ p ∈ {p | case2Denom B C C1 C2 (travelingWavePhase ω (waveSpeedSigma B C α ω) p) ≠ 0},
        ∃ q ∈ {p | case2Denom B C C1 C2 (travelingWavePhase ω (waveSpeedSigma B C α ω) p) ≠ 0},
          case2WaveSolution B C α ω C1 C2 p ≠ case2WaveSolution B C α ω C1 C2 q := by
  refine ⟨0, 1, 1, 2, 1, by norm_num, fun ξ ↦ case2Profile_periodic 2 1 (by norm_num) ξ,
    isSCDGKPSolutionOn_case2WaveSolution_pm_one 1 2 1 hα (by norm_num),
    0, ?_, EuclideanSpace.single 0 (Real.pi / 2), ?_, ?_⟩
  · have hsqrt : Real.sqrt (-((0 : ℝ) ^ 2 - 4 * 1)) = 2 := by
      rw [show -((0 : ℝ) ^ 2 - 4 * 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hp0 : travelingWavePhase 1 (waveSpeedSigma 0 1 α 1) 0 = 0 := by
      simp [travelingWavePhase_apply]
    simp only [Set.mem_ofPred_eq, hp0, case2Denom_apply, hsqrt]
    norm_num
  · have hsqrt : Real.sqrt (-((0 : ℝ) ^ 2 - 4 * 1)) = 2 := by
      rw [show -((0 : ℝ) ^ 2 - 4 * 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hq0 : travelingWavePhase 1 (waveSpeedSigma 0 1 α 1)
        (EuclideanSpace.single 0 (Real.pi / 2)) = Real.pi / 2 := by
      simp [travelingWavePhase_apply]
    simp only [Set.mem_ofPred_eq, hq0, case2Denom_apply, hsqrt]
    rw [show (2 : ℝ) * (Real.pi / 2) / 2 = Real.pi / 2 by ring,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  · have hsqrt : Real.sqrt (-((0 : ℝ) ^ 2 - 4 * 1)) = 2 := by
      rw [show -((0 : ℝ) ^ 2 - 4 * 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hp0 : travelingWavePhase 1 (waveSpeedSigma 0 1 α 1) 0 = 0 := by
      simp [travelingWavePhase_apply]
    have hq0 : travelingWavePhase 1 (waveSpeedSigma 0 1 α 1)
        (EuclideanSpace.single 0 (Real.pi / 2)) = Real.pi / 2 := by
      simp [travelingWavePhase_apply]
    simp only [case2WaveSolution_apply, travelingWaveMap_apply, hp0, hq0,
      case2Profile_apply, expansionProfile_apply, case2Phi_apply, case2Num_apply,
      case2Denom_apply, coeffA0_apply, coeffA1_apply, coeffA2_apply, hsqrt]
    rw [show (2 : ℝ) * 0 / 2 = 0 by ring, Real.sin_zero, Real.cos_zero,
      show (2 : ℝ) * (Real.pi / 2) / 2 = Real.pi / 2 by ring,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num

end Papers.arxiv_2608_04846
