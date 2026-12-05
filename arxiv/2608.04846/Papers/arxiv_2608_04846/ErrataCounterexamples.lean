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

public import Papers.arxiv_2608_04846.Equation
public import Papers.arxiv_2608_04846.TravelingWaveSolutions
public import Papers.arxiv_2608_04846.PolynomialTrialAndHamiltonian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Formalization Notes Counterexamples and Sharp Repairs

This module formalizes compiling Lean 4 counterexamples and sharp repairs for the four
mathematical discrepancies identified in `arXiv:2608.04846v1` (`paper3.3.tex`):

1. **Twice-integrated sixth-order ODE (`\label{2.7}` and Section 3 display)**: the exact
   twice-integrated ODE `sCDGKPOde6` contains `105 * u ^ 4` and `(α * ω ^ 2 - σ) * u`, whereas
   `printedOde27` replaces these with `105 * u^{(4)}` and `(α * ω ^ 2 - σ) * u'`, and
   `printedOdeSec3` replaces `105 * u ^ 4` with `105 * u^{(4)}` and omits the coefficient `35` on
   `(u'') ^ 2`. Along the global traveling-wave solution `errataWitnessU` (`B = -2`, `C = 0`,
   `α = 1`, `ω = 1`, `c₁ = 1`, `c₂ = 1`, `σ = 65`), `sCDGKPOde6` vanishes identically while
   `printedOde27` evaluates to `-(21813 / 16 : ℝ)` and `printedOdeSec3` evaluates to
   `-(25191 / 16 : ℝ)` at `ξ = 0`.
2. **Omitted exponent on the quadratic term**: `printedAnsatz28` omits the square
   on the second basis power; substituting the `(-2, 0, 1, 1, 1, 1)` parameters yields
   `sCDGKPOde6 1 1 65 ... 0 = (24597 / 2 : ℝ) ≠ 0`.
3. **Integration constant placement in the first-order trial equation**:
   `printedTrialRhs34` places `+ d₀` outside the square root; for `R = 1`
   (`p₀ = 3 / 2`, `p₁ = 1`, `p₂ = -(3 / 2)`, `d₀ = 4`) at `u = 0`, the true first integral
   `v ^ 2 = 4` has roots `v = ±2`, whereas `printedTrialRhs34` evaluates to `4`.
4. **Planar equilibrium classification and numerical coordinates (Subsection 3.1)**: for
   `p₂ = -(3 / 2 : ℝ)` and `0 < eqDiscriminant p₀ p₁ p₂`, the left equilibrium `eqPoint1` is
   always a saddle and the right equilibrium `eqPoint2` is always a center; in Case 2
   (`p₀ = -(1 / 2)`, `p₁ = -(9 / 2)`) both equilibria are strictly negative and `(2745 / 1000, 0)`
   is not an equilibrium; in Case 4 (`p₀ = -(1 / 2)`, `p₁ = 9 / 2`) neither `(121 / 1000, 0)` nor
   `(2745 / 1000, 0)` is an equilibrium; and in Quadrants 2 and 4 without `0 < eqDiscriminant`,
   `(p₀, p₁) = (-1, ±1)` has no real equilibria.

## Main declarations

* `errataWitnessU`, `printedAnsatz28`: the global traveling-wave witness profile at
  `(B, C, c₁, c₂) = (-2, 0, 1, 1)` and the un-squared expansion expression.
* `errataWitnessU_global_pde`, `errataWitnessU_ode6`, `errataWitnessU_ode8`,
  `errataWitnessU_printedOde27_at_zero`, `errataWitnessU_printedOdeSec3_at_zero`: PDE/ODE
  verification for `errataWitnessU` and non-vanishing witnesses for `printedOde27` and
  `printedOdeSec3`.
* `errataWitness_params`, `errata_eq28_missing_square_at_zero`: parameter evaluations and
  non-vanishing witness for `printedAnsatz28`.
* `errata_eq34_counterexample`: counterexample for `printedTrialRhs34` on the `R = 1` branch.
* `errata_bifurcation_saddle_center_all_quadrants`, `errata_case2_numerical_witness`,
  `errata_case4_numerical_witness`, `errata_quadrant2_quadrant4_empty_equilibria`: planar
  Jacobian determinant sign theorems, numerical equilibrium checks, and discriminant necessity.

## Source correspondence

* Formalized from `arXiv:2608.04846v1` (`paper3.3.tex`), Sections 2 and 3 (`\label{2.7}`, and
  Subsection 3.1 Cases 1–4).
-/

@[expose] public section

namespace Papers.arxiv_2608_04846

/-! ### Computable Integer Polynomial Derivative Evaluator -/

private def addPolyZ : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: addPolyZ as bs

private def scalePolyZ (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => (c * a) :: scalePolyZ c as

private def derivPolyZ : List ℤ → List ℤ
  | [] => []
  | [_] => []
  | _ :: as => addPolyZ as (0 :: derivPolyZ as)

private def stepPolyZ (as : List ℤ) : List ℤ :=
  let dp := derivPolyZ as
  0 :: addPolyZ (scalePolyZ 2 dp) (0 :: scalePolyZ (-3) dp)

private def evalAtHalfScaled : List ℤ → ℤ × ℕ
  | [] => (0, 0)
  | a :: as =>
    let res := evalAtHalfScaled as
    (a * (2 : ℤ) ^ (res.2 + 1) + res.1, res.2 + 1)

noncomputable section

private def evalPolyZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: as, x => (a : ℝ) + x * evalPolyZ as x

private lemma evalPolyZ_half (as : List ℤ) :
    evalPolyZ as (1 / 2 : ℝ) =
      ((evalAtHalfScaled as).1 : ℝ) / (2 : ℝ) ^ (evalAtHalfScaled as).2 := by
  induction as with
  | nil => simp [evalPolyZ, evalAtHalfScaled]
  | cons a as ih =>
    simp only [evalPolyZ, evalAtHalfScaled, ih, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, pow_succ]
    field_simp

private lemma evalPolyZ_add (as bs : List ℤ) (x : ℝ) :
    evalPolyZ (addPolyZ as bs) x = evalPolyZ as x + evalPolyZ bs x := by
  induction as generalizing bs with
  | nil => simp [addPolyZ, evalPolyZ]
  | cons a as ih =>
    cases bs with
    | nil => simp [addPolyZ, evalPolyZ]
    | cons b bs =>
      simp only [addPolyZ, evalPolyZ, Int.cast_add, ih bs]
      ring

private lemma evalPolyZ_scale (c : ℤ) (as : List ℤ) (x : ℝ) :
    evalPolyZ (scalePolyZ c as) x = (c : ℝ) * evalPolyZ as x := by
  induction as with
  | nil => simp [scalePolyZ, evalPolyZ]
  | cons a as ih =>
    simp only [scalePolyZ, evalPolyZ, Int.cast_mul, ih]
    ring

private lemma hasDerivAt_evalPolyZ (as : List ℤ) (x : ℝ) :
    HasDerivAt (evalPolyZ as) (evalPolyZ (derivPolyZ as) x) x := by
  induction as with
  | nil => simpa [evalPolyZ, derivPolyZ] using hasDerivAt_const x (0 : ℝ)
  | cons a as ih =>
    have hmul := (hasDerivAt_id x).mul ih
    have hadd := (hasDerivAt_const x (a : ℝ)).add hmul
    refine hadd.congr_deriv ?_
    cases as with
    | nil => simp [evalPolyZ, derivPolyZ]
    | cons b bs => simp [evalPolyZ, derivPolyZ, evalPolyZ_add]

private lemma evalPolyZ_step (as : List ℤ) (x : ℝ) :
    evalPolyZ (stepPolyZ as) x = evalPolyZ (derivPolyZ as) x * (2 * x - 3 * x ^ 2) := by
  simp only [stepPolyZ, evalPolyZ, evalPolyZ_add, evalPolyZ_scale, Int.cast_zero,
    Int.cast_ofNat, Int.cast_neg, zero_add]
  ring

private lemma hasDerivAt_evalPolyZ_comp {φ : ℝ → ℝ}
    (hφ : ∀ ξ : ℝ, HasDerivAt φ (2 * φ ξ - 3 * φ ξ ^ 2) ξ) (as : List ℤ) (ξ : ℝ) :
    HasDerivAt (fun η ↦ evalPolyZ as (φ η)) (evalPolyZ (stepPolyZ as) (φ ξ)) ξ := by
  have hcomp := (hasDerivAt_evalPolyZ as (φ ξ)).comp ξ (hφ ξ)
  refine hcomp.congr_deriv ?_
  rw [evalPolyZ_step]

private lemma iteratedDeriv_evalPolyZ_comp {φ : ℝ → ℝ}
    (hφ : ∀ ξ : ℝ, HasDerivAt φ (2 * φ ξ - 3 * φ ξ ^ 2) ξ) (as : List ℤ) (k : ℕ) (ξ : ℝ) :
    iteratedDeriv k (fun η ↦ evalPolyZ as (φ η)) ξ = evalPolyZ (stepPolyZ^[k] as) (φ ξ) := by
  induction k generalizing as with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hder : deriv (fun η ↦ evalPolyZ as (φ η)) =
        fun η ↦ evalPolyZ (stepPolyZ as) (φ η) := by
      ext η
      exact (hasDerivAt_evalPolyZ_comp hφ as η).deriv
    rw [hder, ih (stepPolyZ as), Function.iterate_succ_apply]

/-! ### Witness Definitions and Discrepancies 1 and 2 -/

/-- Traveling-wave profile `case1Profile (-2) 0 1 1` evaluated at `ξ : ℝ`, serving as a global
exact solution witness for the sixth-order reduced ODE and the sCDG-KP equation. -/
def errataWitnessU (ξ : ℝ) : ℝ :=
  case1Profile (-2) 0 1 1 ξ

/-- Definitional unfolding of `errataWitnessU` at `ξ : ℝ`. -/
theorem errataWitnessU_def (ξ : ℝ) :
    errataWitnessU ξ = case1Profile (-2) 0 1 1 ξ := rfl

/-- Evaluation of `errataWitnessU` at `ξ : ℝ`. -/
@[simp, grind =]
theorem errataWitnessU_apply (ξ : ℝ) :
    errataWitnessU ξ = case1Profile (-2) 0 1 1 ξ := rfl

/-- Expansion expression `a0 + a1 * φ + a2 * φ` omitting the exponent `2` on the quadratic
coefficient `a2`, for coefficients `a0`, `a1`, `a2` and basis value `φ`. -/
def printedAnsatz28 (a0 a1 a2 φ : ℝ) : ℝ :=
  a0 + a1 * φ + a2 * φ

/-- Definitional unfolding of `printedAnsatz28` for `a0`, `a1`, `a2`, and `φ`. -/
theorem printedAnsatz28_def (a0 a1 a2 φ : ℝ) :
    printedAnsatz28 a0 a1 a2 φ = a0 + a1 * φ + a2 * φ := rfl

/-- Evaluation of `printedAnsatz28` for `a0`, `a1`, `a2`, and `φ`. -/
@[simp, grind =]
theorem printedAnsatz28_apply (a0 a1 a2 φ : ℝ) :
    printedAnsatz28 a0 a1 a2 φ = a0 + a1 * φ + a2 * φ := rfl

/-- Parameter evaluations at `(B, C, α, ω) = (-2, 0, 1, 1)`: `coeffA0 (-2) 0 = 0`,
`coeffA1 (-2) 0 = 12`, `coeffA2 (-2) 0 = -18`, and `waveSpeedSigma (-2) 0 1 1 = 65`. -/
theorem errataWitness_params :
    coeffA0 (-2) 0 = 0 ∧
      coeffA1 (-2) 0 = 12 ∧
      coeffA2 (-2) 0 = -18 ∧
      waveSpeedSigma (-2) 0 1 1 = 65 := by
  rw [coeffA0_apply, coeffA1_apply, coeffA2_apply, waveSpeedSigma_apply]
  norm_num

private lemma case1Denom_witness_ne_zero (ξ : ℝ) : case1Denom (-2) 0 1 1 ξ ≠ 0 :=
  case1Denom_ne_zero_of_pos (by norm_num) (by norm_num) zero_le_one zero_le_one
    (Or.inl one_ne_zero) ξ

private lemma isAuxRiccatiSolOn_witness :
    IsAuxRiccatiSolOn (-2) 0 Set.univ (case1Phi (-2) 0 1 1) := by
  have huniv : {ξ : ℝ | case1Denom (-2) 0 1 1 ξ ≠ 0} = Set.univ := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact case1Denom_witness_ne_zero ξ
  have hric := isAuxRiccatiSolOn_case1Phi (B := -2) (C := 0) 1 1 (by norm_num)
  rwa [huniv] at hric

private lemma case1Phi_witness_hasDerivAt (ξ : ℝ) :
    HasDerivAt (case1Phi (-2) 0 1 1)
      (2 * case1Phi (-2) 0 1 1 ξ - 3 * case1Phi (-2) 0 1 1 ξ ^ 2) ξ := by
  obtain ⟨hdiff, hder⟩ := (isAuxRiccatiSolOn_iff (-2) 0 Set.univ (case1Phi (-2) 0 1 1)).mp
    isAuxRiccatiSolOn_witness
  refine (hdiff ξ (Set.mem_univ ξ)).hasDerivAt.congr_deriv ?_
  rw [hder ξ (Set.mem_univ ξ)]
  ring

private lemma case1Phi_witness_zero : case1Phi (-2) 0 1 1 0 = (1 / 2 : ℝ) := by
  rw [case1Phi_apply, case1Num_apply, case1Denom_apply]
  have hsqrt : Real.sqrt ((-2 : ℝ) ^ 2 - 4 * 0) = 2 := by
    rw [show (-2 : ℝ) ^ 2 - 4 * 0 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

private lemma errataWitnessU_eq_evalPolyZ :
    errataWitnessU = fun η ↦ evalPolyZ [0, 12, -18] (case1Phi (-2) 0 1 1 η) := by
  ext η
  rw [errataWitnessU_def, case1Profile_apply, expansionProfile_apply,
    errataWitness_params.1, errataWitness_params.2.1, errataWitness_params.2.2.1]
  simp only [evalPolyZ, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zero_add, mul_zero,
    add_zero]
  ring

private lemma errataWitnessU_iteratedDeriv_zero (k : ℕ) :
    iteratedDeriv k errataWitnessU 0 =
      ((evalAtHalfScaled (stepPolyZ^[k] [0, 12, -18])).1 : ℝ) /
        (2 : ℝ) ^ (evalAtHalfScaled (stepPolyZ^[k] [0, 12, -18])).2 := by
  rw [errataWitnessU_eq_evalPolyZ, iteratedDeriv_evalPolyZ_comp case1Phi_witness_hasDerivAt,
    case1Phi_witness_zero, evalPolyZ_half]

private lemma errataWitnessU_derivs_at_zero :
    errataWitnessU 0 = (3 / 2 : ℝ) ∧
      deriv errataWitnessU 0 = -(3 / 2 : ℝ) ∧
      iteratedDeriv 2 errataWitnessU 0 = -(3 / 4 : ℝ) ∧
      iteratedDeriv 4 errataWitnessU 0 = -(39 / 4 : ℝ) ∧
      iteratedDeriv 6 errataWitnessU 0 = (2469 / 8 : ℝ) := by
  have q0 : evalAtHalfScaled (stepPolyZ^[0] [0, 12, -18]) = (12, 3) := rfl
  have q1 : evalAtHalfScaled (stepPolyZ^[1] [0, 12, -18]) = (-24, 4) := rfl
  have q2 : evalAtHalfScaled (stepPolyZ^[2] [0, 12, -18]) = (-24, 5) := rfl
  have q4 : evalAtHalfScaled (stepPolyZ^[4] [0, 12, -18]) = (-1248, 7) := rfl
  have q6 : evalAtHalfScaled (stepPolyZ^[6] [0, 12, -18]) = (158016, 9) := rfl
  have h0 : errataWitnessU 0 = (3 / 2 : ℝ) := by
    change iteratedDeriv 0 errataWitnessU 0 = (3 / 2 : ℝ)
    rw [errataWitnessU_iteratedDeriv_zero, q0]
    norm_num
  have h1 : deriv errataWitnessU 0 = -(3 / 2 : ℝ) := by
    rw [← iteratedDeriv_one, errataWitnessU_iteratedDeriv_zero, q1]
    norm_num
  have h2 : iteratedDeriv 2 errataWitnessU 0 = -(3 / 4 : ℝ) := by
    rw [errataWitnessU_iteratedDeriv_zero, q2]
    norm_num
  have h4 : iteratedDeriv 4 errataWitnessU 0 = -(39 / 4 : ℝ) := by
    rw [errataWitnessU_iteratedDeriv_zero, q4]
    norm_num
  have h6 : iteratedDeriv 6 errataWitnessU 0 = (2469 / 8 : ℝ) := by
    rw [errataWitnessU_iteratedDeriv_zero, q6]
    norm_num
  exact ⟨h0, h1, h2, h4, h6⟩

/-- Global `(2 + 1)`-dimensional sCDG-KP solution witness `case1WaveSolution (-2) 0 1 1 1 1`
for parameter `α = 1`. -/
theorem errataWitnessU_global_pde :
    IsSCDGKPSolution 1 (case1WaveSolution (-2) 0 1 1 1 1) :=
  isSCDGKPSolution_case1WaveSolution_global 1 1 (by norm_num) (by norm_num)
    zero_le_one zero_le_one (Or.inl one_ne_zero)

/-- Global sixth-order reduced ODE solution witness `IsSCDGKPOde6Sol 1 1 65 errataWitnessU`. -/
theorem errataWitnessU_ode6 : IsSCDGKPOde6Sol 1 1 65 errataWitnessU := by
  have hode := isSCDGKPOde6SolOn_expansionProfile (-2) 0 1 1 isOpen_univ isAuxRiccatiSolOn_witness
  have hprof : expansionProfile (-2) 0 (case1Phi (-2) 0 1 1) = errataWitnessU := by
    ext ξ
    rw [errataWitnessU_def, case1Profile_def]
  rw [errataWitness_params.2.2.2, hprof, ← isSCDGKPOde6Sol_def] at hode
  exact hode

/-- Global eighth-order reduced ODE solution witness `IsSCDGKPOde8Sol 1 1 65 errataWitnessU`. -/
theorem errataWitnessU_ode8 : IsSCDGKPOde8Sol 1 1 65 errataWitnessU := by
  have hcd : ContDiff ℝ 8 errataWitnessU := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    have hc := contDiffAt_expansionProfile (-2) 0 isOpen_univ isAuxRiccatiSolOn_witness 8
      (Set.mem_univ ξ)
    have hprof : expansionProfile (-2) 0 (case1Phi (-2) 0 1 1) = errataWitnessU := by
      ext η
      rw [errataWitnessU_def, case1Profile_def]
    rwa [hprof] at hc
  exact isSCDGKPOde8Sol_of_isSCDGKPOde6Sol hcd errataWitnessU_ode6

/-- Evaluation and non-vanishing of `printedOde27 1 1 65 errataWitnessU` at `0`:
`printedOde27 1 1 65 errataWitnessU 0 = -(21813 / 16 : ℝ)` and `≠ 0`. -/
theorem errataWitnessU_printedOde27_at_zero :
    printedOde27 1 1 65 errataWitnessU 0 = -(21813 / 16 : ℝ) ∧
      printedOde27 1 1 65 errataWitnessU 0 ≠ 0 := by
  rcases errataWitnessU_derivs_at_zero with ⟨h0, h1, h2, h4, h6⟩
  have hval : printedOde27 1 1 65 errataWitnessU 0 = -(21813 / 16 : ℝ) := by
    rw [printedOde27_def, h0, h1, h2, h4, h6]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Evaluation and non-vanishing of `printedOdeSec3 1 1 65 errataWitnessU` at `0`:
`printedOdeSec3 1 1 65 errataWitnessU 0 = -(25191 / 16 : ℝ)` and `≠ 0`. -/
theorem errataWitnessU_printedOdeSec3_at_zero :
    printedOdeSec3 1 1 65 errataWitnessU 0 = -(25191 / 16 : ℝ) ∧
      printedOdeSec3 1 1 65 errataWitnessU 0 ≠ 0 := by
  rcases errataWitnessU_derivs_at_zero with ⟨h0, _, h2, h4, h6⟩
  have hval : printedOdeSec3 1 1 65 errataWitnessU 0 = -(25191 / 16 : ℝ) := by
    rw [printedOdeSec3_def, h0, h2, h4, h6]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Non-vanishing of `sCDGKPOde6 1 1 65` at `0` on `printedAnsatz28` for
`(B, C, α, ω, c₁, c₂) = (-2, 0, 1, 1, 1, 1)`, evaluating to `(24597 / 2 : ℝ) ≠ 0`. -/
theorem errata_eq28_missing_square_at_zero :
    sCDGKPOde6 1 1 65
        (fun ξ ↦ printedAnsatz28 (coeffA0 (-2) 0) (coeffA1 (-2) 0) (coeffA2 (-2) 0)
          (case1Phi (-2) 0 1 1 ξ)) 0 = (24597 / 2 : ℝ) ∧
      sCDGKPOde6 1 1 65
        (fun ξ ↦ printedAnsatz28 (coeffA0 (-2) 0) (coeffA1 (-2) 0) (coeffA2 (-2) 0)
          (case1Phi (-2) 0 1 1 ξ)) 0 ≠ 0 := by
  let V : ℝ → ℝ := fun ξ ↦
    printedAnsatz28 (coeffA0 (-2) 0) (coeffA1 (-2) 0) (coeffA2 (-2) 0) (case1Phi (-2) 0 1 1 ξ)
  have hV_eq : V = fun η ↦ evalPolyZ [0, -6] (case1Phi (-2) 0 1 1 η) := by
    ext η
    dsimp only [V]
    rw [printedAnsatz28_apply, errataWitness_params.1, errataWitness_params.2.1,
      errataWitness_params.2.2.1]
    simp only [evalPolyZ, Int.cast_zero, Int.cast_neg, Int.cast_ofNat, zero_add, mul_zero,
      add_zero]
    ring
  have hiter : ∀ k : ℕ,
      iteratedDeriv k V 0 =
        ((evalAtHalfScaled (stepPolyZ^[k] [0, -6])).1 : ℝ) /
          (2 : ℝ) ^ (evalAtHalfScaled (stepPolyZ^[k] [0, -6])).2 := by
    intro k
    rw [hV_eq, iteratedDeriv_evalPolyZ_comp case1Phi_witness_hasDerivAt, case1Phi_witness_zero,
      evalPolyZ_half]
  have q0 : evalAtHalfScaled (stepPolyZ^[0] [0, -6]) = (-12, 2) := rfl
  have q2 : evalAtHalfScaled (stepPolyZ^[2] [0, -6]) = (24, 4) := rfl
  have q4 : evalAtHalfScaled (stepPolyZ^[4] [0, -6]) = (-480, 6) := rfl
  have q6 : evalAtHalfScaled (stepPolyZ^[6] [0, -6]) = (14784, 8) := rfl
  have h0 : V 0 = -3 := by
    change iteratedDeriv 0 V 0 = -3
    rw [hiter, q0]
    norm_num
  have h2 : iteratedDeriv 2 V 0 = (3 / 2 : ℝ) := by
    rw [hiter, q2]
    norm_num
  have h4 : iteratedDeriv 4 V 0 = -(15 / 2 : ℝ) := by
    rw [hiter, q4]
    norm_num
  have h6 : iteratedDeriv 6 V 0 = (231 / 4 : ℝ) := by
    rw [hiter, q6]
    norm_num
  have hval : sCDGKPOde6 1 1 65 V 0 = (24597 / 2 : ℝ) := by
    rw [sCDGKPOde6_def, h0, h2, h4, h6]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-! ### Discrepancy 3: First-Order Integrated Trial Equation -/

/-- Counterexample for `printedTrialRhs34` on the `R = 1` algebraic solution branch
`(p₀, p₁, p₂, d₀) = (3 / 2, 1, -(3 / 2), 4)` (with `(α, ω, σ) = (1, 1, -88)`) at `u = 0`:
the true first-integral relation `v ^ 2 = 4` has solutions `v = 2 ∨ v = -2`, whereas
`printedTrialRhs34` evaluates to `4` and fails `v ^ 2 = 4`. -/
theorem errata_eq34_counterexample :
    SatisfiesTrialAlgebraicSystem (3 / 2 : ℝ) 1 (-(3 / 2 : ℝ)) 4 1 1 (-88) ∧
      (∀ v : ℝ,
        v ^ 2 = 2 * (3 / 2 : ℝ) * 0 + 1 * 0 ^ 2 +
          (2 / 3 : ℝ) * (-(3 / 2 : ℝ)) * 0 ^ 3 + 4 ↔ v = 2 ∨ v = -2) ∧
      printedTrialRhs34 (3 / 2 : ℝ) 1 (-(3 / 2 : ℝ)) 4 0 = 4 ∧
      printedTrialRhs34 (3 / 2 : ℝ) 1 (-(3 / 2 : ℝ)) 4 0 ^ 2 ≠ 4 ∧
      printedTrialRhs34 (3 / 2 : ℝ) 1 (-(3 / 2 : ℝ)) 4 0 ≠ 2 ∧
      printedTrialRhs34 (3 / 2 : ℝ) 1 (-(3 / 2 : ℝ)) 4 0 ≠ -2 := by
  have hsys : SatisfiesTrialAlgebraicSystem (3 / 2 : ℝ) 1 (-(3 / 2 : ℝ)) 4 1 1 (-88) := by
    have hc := satisfiesTrialAlgebraicSystem_of_cube (α := 1) (ω := 1) (σ := -88) (R := 1)
      (by norm_num)
    convert hc using 1 <;> norm_num
  have hroots : ∀ v : ℝ,
      v ^ 2 = 2 * (3 / 2 : ℝ) * 0 + 1 * 0 ^ 2 +
        (2 / 3 : ℝ) * (-(3 / 2 : ℝ)) * 0 ^ 3 + 4 ↔ v = 2 ∨ v = -2 := by
    intro v
    have hrhs : 2 * (3 / 2 : ℝ) * 0 + 1 * 0 ^ 2 +
        (2 / 3 : ℝ) * (-(3 / 2 : ℝ)) * 0 ^ 3 + 4 = (2 : ℝ) ^ 2 := by
      norm_num
    rw [hrhs, sq_eq_sq_iff_eq_or_eq_neg]
  have heval : printedTrialRhs34 (3 / 2 : ℝ) 1 (-(3 / 2 : ℝ)) 4 0 = 4 := by
    rw [printedTrialRhs34_def]
    norm_num
  refine ⟨hsys, hroots, heval, ?_, ?_, ?_⟩ <;>
  · rw [heval]
    norm_num

/-! ### Discrepancy 4: Equilibrium Classification and Numerical Witnesses -/

/-- Whenever `p₂ = -(3 / 2 : ℝ)` and `0 < eqDiscriminant p₀ p₁ p₂`, the left equilibrium
`eqPoint1 p₀ p₁ p₂` has strictly smaller first coordinate and strictly negative Jacobian
determinant (saddle), while the right equilibrium `eqPoint2 p₀ p₁ p₂` has strictly positive
Jacobian determinant (center). -/
theorem errata_bifurcation_saddle_center_all_quadrants {p₀ p₁ p₂ : ℝ}
    (hp₂ : p₂ = -(3 / 2 : ℝ)) (hdisc : 0 < eqDiscriminant p₀ p₁ p₂) :
    (eqPoint1 p₀ p₁ p₂).1 < (eqPoint2 p₀ p₁ p₂).1 ∧
      Matrix.det (planarWaveJacobian p₁ p₂ (eqPoint1 p₀ p₁ p₂).1) < 0 ∧
      0 < Matrix.det (planarWaveJacobian p₁ p₂ (eqPoint2 p₀ p₁ p₂).1) := by
  have hp2_neg : p₂ < 0 := by linarith
  have hclass := equilibria_classification_of_neg_p2 hp2_neg hdisc
  exact ⟨hclass.2.2.1, hclass.2.2.2.2.1, hclass.2.2.2.2.2.2.1⟩

/-- Numerical witness for `p₀ = -(1 / 2 : ℝ)`, `p₁ = -(9 / 2 : ℝ)`, `p₂ = -(3 / 2 : ℝ)`:
`((2745 / 1000 : ℝ), 0)` is not an equilibrium of `planarWaveField`, both equilibria `eqPoint1`
and `eqPoint2` have strictly negative first coordinates, `eqPoint1` is a saddle, and `eqPoint2`
is a center. -/
theorem errata_case2_numerical_witness :
    planarWaveField (-(1 / 2 : ℝ)) (-(9 / 2 : ℝ)) (-(3 / 2 : ℝ))
        ((2745 / 1000 : ℝ), 0) ≠ 0 ∧
      (eqPoint1 (-(1 / 2 : ℝ)) (-(9 / 2 : ℝ)) (-(3 / 2 : ℝ))).1 < 0 ∧
      (eqPoint2 (-(1 / 2 : ℝ)) (-(9 / 2 : ℝ)) (-(3 / 2 : ℝ))).1 < 0 ∧
      Matrix.det (planarWaveJacobian (-(9 / 2 : ℝ)) (-(3 / 2 : ℝ))
        (eqPoint1 (-(1 / 2 : ℝ)) (-(9 / 2 : ℝ)) (-(3 / 2 : ℝ))).1) < 0 ∧
      0 < Matrix.det (planarWaveJacobian (-(9 / 2 : ℝ)) (-(3 / 2 : ℝ))
        (eqPoint2 (-(1 / 2 : ℝ)) (-(9 / 2 : ℝ)) (-(3 / 2 : ℝ))).1) := by
  have hdisc : 0 < eqDiscriminant (-(1 / 2 : ℝ)) (-(9 / 2 : ℝ)) (-(3 / 2 : ℝ)) := by
    rw [eqDiscriminant_def]
    norm_num
  have hne : planarWaveField (-(1 / 2 : ℝ)) (-(9 / 2 : ℝ)) (-(3 / 2 : ℝ))
      ((2745 / 1000 : ℝ), 0) ≠ 0 := by
    rw [planarWaveField_apply]
    intro h
    have hsnd := congrArg Prod.snd h
    dsimp at hsnd
    norm_num at hsnd
  have hq2 := quadrant2_root_signs (by norm_num) (by norm_num) (by norm_num) hdisc
  have hclass := errata_bifurcation_saddle_center_all_quadrants rfl hdisc
  exact ⟨hne, by linarith, hq2.2, hclass.2.1, hclass.2.2⟩

/-- Numerical witness for `p₀ = -(1 / 2 : ℝ)`, `p₁ = (9 / 2 : ℝ)`, `p₂ = -(3 / 2 : ℝ)`:
neither `((121 / 1000 : ℝ), 0)` nor `((2745 / 1000 : ℝ), 0)` is an equilibrium of
`planarWaveField`, both equilibria satisfy `0 < (eqPoint1 ...).1 < (eqPoint2 ...).1`, `eqPoint1`
is a saddle, and `eqPoint2` is a center. -/
theorem errata_case4_numerical_witness :
    planarWaveField (-(1 / 2 : ℝ)) (9 / 2 : ℝ) (-(3 / 2 : ℝ))
        ((121 / 1000 : ℝ), 0) ≠ 0 ∧
      planarWaveField (-(1 / 2 : ℝ)) (9 / 2 : ℝ) (-(3 / 2 : ℝ))
        ((2745 / 1000 : ℝ), 0) ≠ 0 ∧
      0 < (eqPoint1 (-(1 / 2 : ℝ)) (9 / 2 : ℝ) (-(3 / 2 : ℝ))).1 ∧
      (eqPoint1 (-(1 / 2 : ℝ)) (9 / 2 : ℝ) (-(3 / 2 : ℝ))).1 <
        (eqPoint2 (-(1 / 2 : ℝ)) (9 / 2 : ℝ) (-(3 / 2 : ℝ))).1 ∧
      Matrix.det (planarWaveJacobian (9 / 2 : ℝ) (-(3 / 2 : ℝ))
        (eqPoint1 (-(1 / 2 : ℝ)) (9 / 2 : ℝ) (-(3 / 2 : ℝ))).1) < 0 ∧
      0 < Matrix.det (planarWaveJacobian (9 / 2 : ℝ) (-(3 / 2 : ℝ))
        (eqPoint2 (-(1 / 2 : ℝ)) (9 / 2 : ℝ) (-(3 / 2 : ℝ))).1) := by
  have hdisc : 0 < eqDiscriminant (-(1 / 2 : ℝ)) (9 / 2 : ℝ) (-(3 / 2 : ℝ)) := by
    rw [eqDiscriminant_def]
    norm_num
  have hne1 : planarWaveField (-(1 / 2 : ℝ)) (9 / 2 : ℝ) (-(3 / 2 : ℝ))
      ((121 / 1000 : ℝ), 0) ≠ 0 := by
    rw [planarWaveField_apply]
    intro h
    have hsnd := congrArg Prod.snd h
    dsimp at hsnd
    norm_num at hsnd
  have hne2 : planarWaveField (-(1 / 2 : ℝ)) (9 / 2 : ℝ) (-(3 / 2 : ℝ))
      ((2745 / 1000 : ℝ), 0) ≠ 0 := by
    rw [planarWaveField_apply]
    intro h
    have hsnd := congrArg Prod.snd h
    dsimp at hsnd
    norm_num at hsnd
  have hq4 := quadrant4_root_signs (by norm_num) (by norm_num) (by norm_num) hdisc
  have hclass := errata_bifurcation_saddle_center_all_quadrants rfl hdisc
  exact ⟨hne1, hne2, hq4.1, hq4.2, hclass.2.1, hclass.2.2⟩

/-- Absence of real equilibrium points for `(p₀, p₁, p₂) = (-1, -1, -(3 / 2 : ℝ))` and
`(p₀, p₁, p₂) = (-1, 1, -(3 / 2 : ℝ))`, demonstrating that `0 < eqDiscriminant p₀ p₁ p₂` is
necessary for real equilibria in Quadrants 2 and 4. -/
theorem errata_quadrant2_quadrant4_empty_equilibria :
    (¬ ∃ z : ℝ × ℝ, planarWaveField (-1) (-1) (-(3 / 2 : ℝ)) z = 0) ∧
      (¬ ∃ z : ℝ × ℝ, planarWaveField (-1) 1 (-(3 / 2 : ℝ)) z = 0) := by
  refine ⟨not_exists_equilibrium_of_disc_neg (by norm_num) ?_,
    not_exists_equilibrium_of_disc_neg (by norm_num) ?_⟩ <;>
  · rw [eqDiscriminant_def]
    norm_num

end

end Papers.arxiv_2608_04846
