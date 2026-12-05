module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Peralta, "Rational arrival processes
   with strictly positive densities need not be Markovian", arXiv:2603.28047 (v1),
   https://arxiv.org/abs/2603.28047. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MomentGeneratingFunction
public import PaperLib.LinearAlgebra.Matrix.PeripheralSpectrum
public import PaperLib.Probability.PointProcess.ArrivalRepresentation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Definitions for `arXiv:2603.28047v1`: Arrival Processes, Telek's Conjecture, and Counterexample

Canonical shared definitions and target statements for Oscar Peralta, *"Rational arrival
processes with strictly positive densities need not be Markovian"*, `arXiv:2603.28047v1`
(`RAPnotMAP_Final.tex`).
-/

namespace Papers.arxiv_2603_28047

open scoped Matrix Topology
open Filter MeasureTheory

public section

/-! ### 1. Finite-dimensional arrival representations (recalled from `PaperLib`) -/

/-- Finite-dimensional point-process representation `(ν, G₀, G₁)` indexed by `ι`. -/
abbrev ArrivalRepresentation := ProbabilityTheory.ArrivalRepresentation

/-- All-ones column vector on `ι`. -/
@[expose] def onesVec (ι : Type*) : ι → ℝ := fun _ ↦ 1

@[simp, grind =]
theorem onesVec_apply (ι : Type*) (i : ι) : onesVec ι i = 1 := rfl

/-- Markovian arrival process (MAP) sign conditions (`RAPnotMAP_Final.tex`, Section 1). -/
abbrev IsMarkovianArrival {ι : Type*} [Fintype ι]
    (rep : ArrivalRepresentation ι) : Prop :=
  ProbabilityTheory.IsMarkovianArrival rep

theorem isMarkovianArrival_iff {ι : Type*} [Fintype ι] (rep : ArrivalRepresentation ι) :
    IsMarkovianArrival rep ↔
      (∀ i, 0 ≤ rep.init i) ∧ (∀ i j, 0 ≤ rep.arrivalRate i j) ∧
        (∀ i j, i ≠ j → 0 ≤ rep.hiddenRate i j) ∧ (∀ i, ∑ j, rep.hiddenRate i j ≤ 0) :=
  ProbabilityTheory.isMarkovianArrival_iff rep

/-- `k`-fold inter-arrival joint density `\eqref{eq:joint-density}`. -/
noncomputable abbrev jointDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rep : ArrivalRepresentation ι) {k : ℕ} (t : Fin k → ℝ) : ℝ :=
  ProbabilityTheory.jointDensity rep t

theorem jointDensity_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rep : ArrivalRepresentation ι) {k : ℕ} (t : Fin k → ℝ) :
    jointDensity rep t =
      rep.init ⬝ᵥ
        ((List.ofFn fun i : Fin k ↦
            NormedSpace.exp (t i • rep.hiddenRate) * rep.arrivalRate).prod *ᵥ
          (fun _ ↦ (1 : ℝ))) :=
  ProbabilityTheory.jointDensity_def rep t

theorem jointDensity_zero_dim {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rep : ArrivalRepresentation ι) (t : Fin 0 → ℝ) :
    jointDensity rep t = rep.init ⬝ᵥ (fun _ ↦ (1 : ℝ)) :=
  ProbabilityTheory.jointDensity_zero_dim rep t

theorem jointDensity_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rep : ArrivalRepresentation ι) (t : Fin 1 → ℝ) :
    jointDensity rep t =
      rep.init ⬝ᵥ
        ((NormedSpace.exp (t 0 • rep.hiddenRate) * rep.arrivalRate) *ᵥ (fun _ ↦ (1 : ℝ))) :=
  ProbabilityTheory.jointDensity_one rep t

theorem jointDensity_zero_time {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rep : ArrivalRepresentation ι) (k : ℕ) :
    jointDensity rep (0 : Fin k → ℝ) = rep.init ⬝ᵥ ((rep.arrivalRate ^ k) *ᵥ (fun _ ↦ (1 : ℝ))) :=
  ProbabilityTheory.jointDensity_zero_time rep k

theorem continuous_jointDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rep : ArrivalRepresentation ι) (k : ℕ) :
    Continuous (fun t : Fin k → ℝ ↦ jointDensity rep t) :=
  ProbabilityTheory.continuous_jointDensity rep k

theorem jointDensity_one_eq_phaseTypePDF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rep : ArrivalRepresentation ι)
    (hcons : ∀ i, ∑ j, (rep.hiddenRate + rep.arrivalRate) i j = 0) (t : ℝ) :
    jointDensity rep ![t] = PaperLib.ProbabilityTheory.phaseTypePDF rep.init rep.hiddenRate t :=
  ProbabilityTheory.jointDensity_one_eq_phaseTypePDF rep hcons t

/-- Rational arrival process (RAP): nonnegative `k`-fold joint densities on `[0, ∞)^k`. -/
abbrev IsRationalArrival {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rep : ArrivalRepresentation ι) : Prop :=
  ProbabilityTheory.IsRationalArrival rep

/-- Strict positivity of `k`-fold joint densities on `(0, ∞)^k` (`k ≥ 1`). -/
abbrev HasStrictlyPositiveDensities {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rep : ArrivalRepresentation ι) : Prop :=
  ProbabilityTheory.HasStrictlyPositiveDensities rep

/-- Exact conservation-of-mass condition `\eqref{eq:marginal-consistency-intro}`. -/
abbrev IsConservativeArrival {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rep : ArrivalRepresentation ι) : Prop :=
  ProbabilityTheory.IsConservativeArrival rep

/-- Equivalence of finite-dimensional arrival representations on `(0, ∞)^k` (`k ≥ 1`). -/
abbrev AreEquivalentArrivals {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (rep₁ : ArrivalRepresentation ι) (rep₂ : ArrivalRepresentation κ) : Prop :=
  ProbabilityTheory.AreEquivalentArrivals rep₁ rep₂

theorem AreEquivalentArrivals.jointDensity_eq_of_nonneg {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {rep₁ : ArrivalRepresentation ι} {rep₂ : ArrivalRepresentation κ}
    (heq : AreEquivalentArrivals rep₁ rep₂) {k : ℕ} (hk : 1 ≤ k) {t : Fin k → ℝ}
    (ht : ∀ i, 0 ≤ t i) : jointDensity rep₁ t = jointDensity rep₂ t :=
  ProbabilityTheory.AreEquivalentArrivals.jointDensity_eq_of_nonneg heq hk ht

/-! ### 2. Dominant-eigenvalue conditions, iterated integrals, and Telek's conjecture -/

/-- Literal dominant-eigenvalue condition of `\label{conj:telek}`: `G₀` has a unique real
eigenvalue of maximal real part. -/
def HasUniqueRealMaxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ : Matrix ι ι ℝ) : Prop :=
  ∃ r : ℝ,
    (r : ℂ) ∈ spectrum ℂ (G₀.map Complex.ofReal) ∧
      (∀ μ ∈ spectrum ℂ (G₀.map Complex.ofReal), μ.re ≤ r) ∧
      ∀ s : ℝ, (s : ℂ) ∈ spectrum ℂ (G₀.map Complex.ofReal) →
        (∀ μ ∈ spectrum ℂ (G₀.map Complex.ofReal), μ.re ≤ s) → s = r

theorem hasUniqueRealMaxEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ : Matrix ι ι ℝ) :
    HasUniqueRealMaxEigenvalue G₀ ↔
      ∃ r : ℝ,
        (r : ℂ) ∈ spectrum ℂ (G₀.map Complex.ofReal) ∧
          (∀ μ ∈ spectrum ℂ (G₀.map Complex.ofReal), μ.re ≤ r) ∧
          ∀ s : ℝ, (s : ℂ) ∈ spectrum ℂ (G₀.map Complex.ofReal) →
            (∀ μ ∈ spectrum ℂ (G₀.map Complex.ofReal), μ.re ≤ s) → s = r := Iff.rfl

/-- Strict dominant-eigenvalue condition: `G₀` has a unique complex eigenvalue of maximal real
part, which is real. -/
def HasUniqueDominantRealEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ : Matrix ι ι ℝ) : Prop :=
  ∃ r : ℝ,
    (r : ℂ) ∈ spectrum ℂ (G₀.map Complex.ofReal) ∧
      ∀ μ ∈ spectrum ℂ (G₀.map Complex.ofReal), μ ≠ (r : ℂ) → μ.re < r

theorem hasUniqueDominantRealEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ : Matrix ι ι ℝ) :
    HasUniqueDominantRealEigenvalue G₀ ↔
      ∃ r : ℝ,
        (r : ℂ) ∈ spectrum ℂ (G₀.map Complex.ofReal) ∧
          ∀ μ ∈ spectrum ℂ (G₀.map Complex.ofReal), μ ≠ (r : ℂ) → μ.re < r := Iff.rfl

/-- Simple strictly dominant real eigenvalue condition (`\label{prop:dominant}` proof). -/
def HasSimpleDominantRealEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ : Matrix ι ι ℝ) : Prop :=
  ∃ r : ℝ,
    (r : ℂ) ∈ spectrum ℂ (G₀.map Complex.ofReal) ∧ G₀.charpoly.rootMultiplicity r = 1 ∧
      ∀ μ ∈ spectrum ℂ (G₀.map Complex.ofReal), μ ≠ (r : ℂ) → μ.re < r

theorem hasSimpleDominantRealEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ : Matrix ι ι ℝ) :
    HasSimpleDominantRealEigenvalue G₀ ↔
      ∃ r : ℝ,
        (r : ℂ) ∈ spectrum ℂ (G₀.map Complex.ofReal) ∧ G₀.charpoly.rootMultiplicity r = 1 ∧
          ∀ μ ∈ spectrum ℂ (G₀.map Complex.ofReal), μ ≠ (r : ℂ) → μ.re < r := Iff.rfl

/-- Recursive `k`-fold improper integral over `(0, ∞)^k`. -/
@[expose] noncomputable def iteratedPositiveIntegral :
    (k : ℕ) → ((Fin k → ℝ) → ℝ) → ℝ
  | 0, f => f 0
  | k + 1, f =>
    iteratedPositiveIntegral k (fun t : Fin k → ℝ ↦ ∫ s in Set.Ioi (0 : ℝ), f (Fin.snoc t s))

@[simp] theorem iteratedPositiveIntegral_zero (f : (Fin 0 → ℝ) → ℝ) :
    iteratedPositiveIntegral 0 f = f 0 := rfl

theorem iteratedPositiveIntegral_succ (k : ℕ) (f : (Fin (k + 1) → ℝ) → ℝ) :
    iteratedPositiveIntegral (k + 1) f =
      iteratedPositiveIntegral k (fun t : Fin k → ℝ ↦ ∫ s in Set.Ioi (0 : ℝ), f (Fin.snoc t s)) :=
  rfl

/-- **Telek's Conjecture** in literal form. -/
def TelekConjecture : Prop :=
  ∀ (n : ℕ) (rep : ArrivalRepresentation (Fin n)),
    IsRationalArrival rep → HasStrictlyPositiveDensities rep →
      HasUniqueRealMaxEigenvalue rep.hiddenRate →
      ∃ (m : ℕ) (mapRep : ArrivalRepresentation (Fin m)),
        IsMarkovianArrival mapRep ∧ AreEquivalentArrivals rep mapRep

theorem telekConjecture_def :
    TelekConjecture ↔
      ∀ (n : ℕ) (rep : ArrivalRepresentation (Fin n)),
        IsRationalArrival rep → HasStrictlyPositiveDensities rep →
          HasUniqueRealMaxEigenvalue rep.hiddenRate →
          ∃ (m : ℕ) (mapRep : ArrivalRepresentation (Fin m)),
            IsMarkovianArrival mapRep ∧ AreEquivalentArrivals rep mapRep := Iff.rfl

/-- Subprobability variant of Telek's conjecture imposing `∫_{(0,∞)^k} f_k ≤ 1`. -/
def TelekConjectureSubprobability : Prop :=
  ∀ (n : ℕ) (rep : ArrivalRepresentation (Fin n)),
    IsRationalArrival rep → HasStrictlyPositiveDensities rep →
      HasUniqueRealMaxEigenvalue rep.hiddenRate →
      (∀ (k : ℕ), 1 ≤ k → iteratedPositiveIntegral k (jointDensity rep) ≤ 1) →
      ∃ (m : ℕ) (mapRep : ArrivalRepresentation (Fin m)),
        IsMarkovianArrival mapRep ∧ AreEquivalentArrivals rep mapRep

theorem telekConjectureSubprobability_def :
    TelekConjectureSubprobability ↔
      ∀ (n : ℕ) (rep : ArrivalRepresentation (Fin n)),
        IsRationalArrival rep → HasStrictlyPositiveDensities rep →
          HasUniqueRealMaxEigenvalue rep.hiddenRate →
          (∀ (k : ℕ), 1 ≤ k → iteratedPositiveIntegral k (jointDensity rep) ≤ 1) →
          ∃ (m : ℕ) (mapRep : ArrivalRepresentation (Fin m)),
            IsMarkovianArrival mapRep ∧ AreEquivalentArrivals rep mapRep := Iff.rfl

/-! ### 3. The order-3 counterexample (`\label{eq:irrational}`–`\label{eq:full-nu}`) -/

/-- Planar rotation matrix `R_φ = [[cos φ, -sin φ], [sin φ, cos φ]]`. -/
@[expose] noncomputable def rotMat (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => Real.cos φ
    | 0, 1 => -Real.sin φ
    | 1, 0 => Real.sin φ
    | _, _ => Real.cos φ

@[simp] theorem rotMat_apply_zero_zero (φ : ℝ) : rotMat φ 0 0 = Real.cos φ := rfl
@[simp] theorem rotMat_apply_zero_one (φ : ℝ) : rotMat φ 0 1 = -Real.sin φ := rfl
@[simp] theorem rotMat_apply_one_zero (φ : ℝ) : rotMat φ 1 0 = Real.sin φ := rfl
@[simp] theorem rotMat_apply_one_one (φ : ℝ) : rotMat φ 1 1 = Real.cos φ := rfl

/-- Coupling vector `u = (2 - cos φ + sin φ, 2 - cos φ - sin φ)ᵀ` (`\eqref{eq:u-def}`). -/
@[expose] noncomputable def couplingVec (φ : ℝ) : Fin 2 → ℝ :=
  ![2 - Real.cos φ + Real.sin φ, 2 - Real.cos φ - Real.sin φ]

@[simp] theorem couplingVec_zero (φ : ℝ) : couplingVec φ 0 = 2 - Real.cos φ + Real.sin φ := rfl
@[simp] theorem couplingVec_one (φ : ℝ) : couplingVec φ 1 = 2 - Real.cos φ - Real.sin φ := rfl

/-- Hidden-phase generator `G₀ = diag(-1, -2, -2)` (`\eqref{eq:G0-choice}`). -/
@[expose] def counterexampleG0 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-1, -2, -2]

theorem counterexampleG0_def :
    counterexampleG0 = Matrix.diagonal ![-1, -2, -2] := rfl

/-- Arrival-transition matrix `G₁(φ)` (`\eqref{eq:full-G1}`). -/
@[expose] noncomputable def counterexampleG1 (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, _ => 0
    | 1, 0 => 2 - Real.cos φ + Real.sin φ
    | 1, 1 => Real.cos φ
    | 1, _ => -Real.sin φ
    | _, 0 => 2 - Real.cos φ - Real.sin φ
    | _, 1 => Real.sin φ
    | _, _ => Real.cos φ

@[simp] theorem counterexampleG1_apply_zero_zero (φ : ℝ) : counterexampleG1 φ 0 0 = 1 := rfl
@[simp] theorem counterexampleG1_apply_zero_one (φ : ℝ) : counterexampleG1 φ 0 1 = 0 := rfl
@[simp] theorem counterexampleG1_apply_zero_two (φ : ℝ) : counterexampleG1 φ 0 2 = 0 := rfl
@[simp] theorem counterexampleG1_apply_one_zero (φ : ℝ) :
    counterexampleG1 φ 1 0 = 2 - Real.cos φ + Real.sin φ := rfl
@[simp] theorem counterexampleG1_apply_one_one (φ : ℝ) : counterexampleG1 φ 1 1 = Real.cos φ := rfl
@[simp] theorem counterexampleG1_apply_one_two (φ : ℝ) :
    counterexampleG1 φ 1 2 = -Real.sin φ := rfl
@[simp] theorem counterexampleG1_apply_two_zero (φ : ℝ) :
    counterexampleG1 φ 2 0 = 2 - Real.cos φ - Real.sin φ := rfl
@[simp] theorem counterexampleG1_apply_two_one (φ : ℝ) : counterexampleG1 φ 2 1 = Real.sin φ := rfl
@[simp] theorem counterexampleG1_apply_two_two (φ : ℝ) : counterexampleG1 φ 2 2 = Real.cos φ := rfl

/-- Initial row vector `ν_ε = (1 - ε, ε, 0)` (`\eqref{eq:full-nu}`). -/
@[expose] def counterexampleInit (ε : ℝ) : Fin 3 → ℝ :=
  ![1 - ε, ε, 0]

@[simp] theorem counterexampleInit_zero (ε : ℝ) : counterexampleInit ε 0 = 1 - ε := rfl
@[simp] theorem counterexampleInit_one (ε : ℝ) : counterexampleInit ε 1 = ε := rfl
@[simp] theorem counterexampleInit_two (ε : ℝ) : counterexampleInit ε 2 = 0 := rfl

/-- Order-3 RAP representation `(ν_ε, G₀, G₁(φ))`. -/
@[expose] noncomputable def counterexampleRep (φ ε : ℝ) :
    ArrivalRepresentation (Fin 3) where
  init := counterexampleInit ε
  hiddenRate := counterexampleG0
  arrivalRate := counterexampleG1 φ

@[simp] theorem counterexampleRep_init (φ ε : ℝ) :
    (counterexampleRep φ ε).init = counterexampleInit ε := rfl
@[simp] theorem counterexampleRep_hiddenRate (φ ε : ℝ) :
    (counterexampleRep φ ε).hiddenRate = counterexampleG0 := rfl
@[simp] theorem counterexampleRep_arrivalRate (φ ε : ℝ) :
    (counterexampleRep φ ε).arrivalRate = counterexampleG1 φ := rfl

/-- Uniform bound `M(φ) = √2 (2 + 1 / sin(φ / 2))` in Proposition `\label{prop:positivity}`. -/
@[expose] noncomputable def positivityBound (φ : ℝ) : ℝ :=
  Real.sqrt 2 * (2 + 1 / Real.sin (φ / 2))

theorem positivityBound_def (φ : ℝ) :
    positivityBound φ = Real.sqrt 2 * (2 + 1 / Real.sin (φ / 2)) := rfl

end

end Papers.arxiv_2603_28047
