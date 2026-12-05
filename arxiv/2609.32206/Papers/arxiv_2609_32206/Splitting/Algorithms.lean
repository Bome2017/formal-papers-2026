module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dauda Gambo, James A. Rossmanith,
   "Positivity-preserving semi-Lagrangian discontinuous Galerkin methods for multi-species
   Vlasov-Ampère models of plasma", arXiv:2609.32206 (v1), https://arxiv.org/abs/2609.32206.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2609_32206.Splitting.ProblemA
public import Papers.arxiv_2609_32206.Splitting.ProblemB

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operator Splitting Algorithms (Algorithms 1–2, Table 1) and Non-Trivial Witness

Formalization under standard Lean axioms of Section 3.5 (`\label{subsec:strang_algorithm}`,
Algorithm 1, Table 1, Algorithm 2) of Gambo and Rossmanith, *Positivity-preserving
semi-Lagrangian discontinuous Galerkin methods for multi-species Vlasov–Ampère models of plasma*
(`arXiv:2609.32206v1`).

## Main declarations

* **Operator splitting algorithms (Algorithms 1–2 & Table 1)**: `VAState`,
  `stepProblemA`, `stepProblemB`, `strangStep`, `blanesMoanCoeffs`, `blanesMoanZeta`,
  `sum_blanesMoan_A_eq_one`, `sum_blanesMoan_B_eq_one`, `blanesMoan_palindromic`,
  `blanesMoan_subinterval_bounds`, `rkn4StageStep`, `rkn4Loop`, `rkn4Step`,
  `stepProblemA_conserves_mass_energy`, `stepProblemB_conserves_mass_energy`,
  `strangStep_conserves_mass_energy`, `rkn4Step_conserves_mass_energy`.
* **Two-species non-trivial witness**: `twoSpeciesMaxwellianF`, `twoSpeciesInitE`,
  `twoSpeciesWitnessState`, `twoSpeciesWitness_nontrivial_problemB`,
  `twoSpeciesWitness_strang_rkn4_conserves`.

## Source correspondence

* `main.tex` (`arXiv:2609.32206v1`), Section 3.5:
  - Algorithm 1: `VAState`, `stepProblemA`, `stepProblemB`,
    `strangStep`, `strangStep_conserves_mass_energy`.
  - Table 1: `blanesMoanCoeffs`, `blanesMoanZeta`,
    `sum_blanesMoan_A_eq_one`, `sum_blanesMoan_B_eq_one`, `blanesMoan_palindromic`,
    `blanesMoan_subinterval_bounds`.
  - Algorithm 2: `rkn4StageStep`, `rkn4Loop`, `rkn4Step`,
    `rkn4Step_conserves_invariant`, `rkn4Step_conserves_mass_energy`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2609_32206

/-! ### Strang Splitting (Algorithm 1), Blanes–Moan Table 1, and 4th-Order RKN (Algorithm 2) -/

section SplittingAlgorithms

/-- Phase-space + electric-field state for multi-species 1D1V Vlasov–Ampère. -/
structure VAState (S : ℕ) where
  /-- Species distribution functions `f_s(x, v)`. -/
  f : Fin S → ℝ → ℝ → ℝ
  /-- Electric field `E(x)`. -/
  E : ℝ → ℝ

/-- Exact Problem A substep advancing `(f, E)` over time step `dt`. -/
def stepProblemA {S : ℕ} (dt : ℝ) (st : VAState S) : VAState S where
  f := fun s x v ↦ problemACharSol (st.f s) dt x v
  E := st.E

/-- Definitional unfolding of `stepProblemA`. -/
theorem stepProblemA_def {S : ℕ} (dt : ℝ) (st : VAState S) :
    stepProblemA dt st = ⟨fun s x v ↦ problemACharSol (st.f s) dt x v, st.E⟩ := rfl

/-- Evaluation of `stepProblemA` at `dt = 0`. -/
@[simp, grind =]
theorem stepProblemA_zero {S : ℕ} (st : VAState S) : stepProblemA 0 st = st := by
  rcases st with ⟨f, E⟩; simp [stepProblemA]

/-- Semigroup composition `stepProblemA dt₂ (stepProblemA dt₁ st) = stepProblemA (dt₁ + dt₂) st`. -/
theorem stepProblemA_comp {S : ℕ} (dt₁ dt₂ : ℝ) (st : VAState S) :
    stepProblemA dt₂ (stepProblemA dt₁ st) = stepProblemA (dt₁ + dt₂) st := by
  rcases st with ⟨f, E⟩
  simp only [stepProblemA]
  congr 1; funext s x v; exact problemACharSol_add (f s) dt₁ dt₂ x v

/-- Exact Problem B substep advancing `(f, E)` over time step `dt`. -/
def stepProblemB {S : ℕ} (q m : Fin S → ℝ) (dt : ℝ) (st : VAState S) : VAState S :=
  let ρ := fun s x ↦ ∫ v : ℝ, st.f s x v
  let ω := fun x ↦ plasmaFreq q m ρ x
  let J₀ := fun x ↦ ∑ s, q s * ∫ v : ℝ, v * st.f s x v
  let eStar := fun x ↦ hoEStar (ω x) (st.E x) (J₀ x) dt
  ⟨fun s x v ↦ problemBCharSol (q s) (m s) (st.f s) (eStar x) dt x v,
   fun x ↦ hoEUpdate (ω x) (st.E x) (J₀ x) dt⟩

/-- Definitional unfolding of `stepProblemB`. -/
theorem stepProblemB_def {S : ℕ} (q m : Fin S → ℝ) (dt : ℝ) (st : VAState S) :
    stepProblemB q m dt st =
      ⟨fun s x v ↦ problemBCharSol (q s) (m s) (st.f s)
          (hoEStar (plasmaFreq q m (fun s' y ↦ ∫ v' : ℝ, st.f s' y v') x)
            (st.E x) (∑ s', q s' * ∫ v' : ℝ, v' * st.f s' x v') dt) dt x v,
       fun x ↦ hoEUpdate (plasmaFreq q m (fun s' y ↦ ∫ v' : ℝ, st.f s' y v') x)
         (st.E x) (∑ s', q s' * ∫ v' : ℝ, v' * st.f s' x v') dt⟩ := rfl

/-- Evaluation of `stepProblemB` at `dt = 0`. -/
@[simp, grind =]
theorem stepProblemB_zero {S : ℕ} (q m : Fin S → ℝ) (st : VAState S) :
    stepProblemB q m 0 st = st := by
  rcases st with ⟨f, E⟩; simp [stepProblemB_def]

/-- Second-order symmetric Strang splitting step
`stepProblemA (dt / 2) ∘ stepProblemB dt ∘ stepProblemA (dt / 2)`. -/
def strangStep {S : ℕ} (q m : Fin S → ℝ) (dt : ℝ) (st : VAState S) : VAState S :=
  stepProblemA (dt / 2) (stepProblemB q m dt (stepProblemA (dt / 2) st))

/-- Definitional unfolding of `strangStep`. -/
theorem strangStep_def {S : ℕ} (q m : Fin S → ℝ) (dt : ℝ) (st : VAState S) :
    strangStep q m dt st =
      stepProblemA (dt / 2) (stepProblemB q m dt (stepProblemA (dt / 2) st)) := rfl

/-- At `dt = 0`, `strangStep` leaves the state invariant. -/
@[simp, grind =]
theorem strangStep_zero {S : ℕ} (q m : Fin S → ℝ) (st : VAState S) :
    strangStep q m 0 st = st := by simp [strangStep_def]

/-- Total species-weighted mass on `[xMin, xMax]`. -/
def totalMass {S : ℕ} (m : Fin S → ℝ) (xMin xMax : ℝ) (st : VAState S) : ℝ :=
  ∑ s, m s * ∫ x in xMin..xMax, ∫ v : ℝ, st.f s x v

/-- Species-wise particle count on `[xMin, xMax]`. -/
def speciesMass {S : ℕ} (xMin xMax : ℝ) (st : VAState S) (s : Fin S) : ℝ :=
  ∫ x in xMin..xMax, ∫ v : ℝ, st.f s x v

/-- Total field + kinetic energy on `[xMin, xMax]`. -/
def totalEnergy {S : ℕ} (m : Fin S → ℝ) (xMin xMax : ℝ) (st : VAState S) : ℝ :=
  (∫ x in xMin..xMax, st.E x ^ 2 / 2) +
    ∑ s, m s * ∫ x in xMin..xMax, ∫ v : ℝ, (v ^ 2 / 2) * st.f s x v

/-- Blanes–Moan 4th-order 13-stage symmetric RKN splitting coefficients: odd stages
`ζ₁, ζ₃, ζ₅, ζ₇, ζ₉, ζ₁₁, ζ₁₃` (`Fin 7 → ℝ`) for Problem $\mathcal{A}$, and even stages
`ζ₂, ζ₄, ζ₆, ζ₈, ζ₁₀, ζ₁₂` (`Fin 6 → ℝ`) for Problem $\mathcal{B}$. -/
def blanesMoanCoeffs : (Fin 7 → ℝ) × (Fin 6 → ℝ) :=
  (![ 0.0829844064174052,
      0.3963098014983680,
     -0.0390563049223486,
      0.1195241940131508,
     -0.0390563049223486,
      0.3963098014983680,
      0.0829844064174052],
   ![ 0.2452989571842710,
      0.6048726657110800,
     -0.3501716228953510,
     -0.3501716228953510,
      0.6048726657110800,
      0.2452989571842710])

/-- Combined 13-stage Blanes–Moan coefficient sequence `(ζ₁, …, ζ₁₃)`, with even 0-based indices
(`0, 2, …, 12`) driving Problem $\mathcal{A}$ and odd 0-based indices (`1, 3, …, 11`) driving
Problem $\mathcal{B}$. -/
def blanesMoanZeta (k : Fin 13) : ℝ :=
  if h : k.1 % 2 = 0 then blanesMoanCoeffs.1 ⟨k.1 / 2, by omega⟩
  else blanesMoanCoeffs.2 ⟨k.1 / 2, by omega⟩

/-- Exact consistency identity `\sum_{j=0}^6 \zeta_{2j+1} = 1` for the odd Blanes–Moan stages. -/
theorem sum_blanesMoan_A_eq_one : (∑ i : Fin 7, blanesMoanCoeffs.1 i) = 1 := by
  rw [Fin.sum_univ_seven]
  simp only [blanesMoanCoeffs, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val]
  norm_num

/-- Exact consistency identity `\sum_{j=1}^6 \zeta_{2j} = 1` for the even Blanes–Moan stages. -/
theorem sum_blanesMoan_B_eq_one : (∑ i : Fin 6, blanesMoanCoeffs.2 i) = 1 := by
  rw [Fin.sum_univ_six]
  simp only [blanesMoanCoeffs, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val]
  norm_num

/-- Palindromic symmetry of the 13-stage Blanes–Moan RKN4 coefficients. -/
theorem blanesMoan_palindromic :
    blanesMoanCoeffs.1 0 = blanesMoanCoeffs.1 6 ∧
    blanesMoanCoeffs.1 1 = blanesMoanCoeffs.1 5 ∧
    blanesMoanCoeffs.1 2 = blanesMoanCoeffs.1 4 ∧
    blanesMoanCoeffs.2 0 = blanesMoanCoeffs.2 5 ∧
    blanesMoanCoeffs.2 1 = blanesMoanCoeffs.2 4 ∧
    blanesMoanCoeffs.2 2 = blanesMoanCoeffs.2 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [blanesMoanCoeffs]

/-- All intermediate cumulative time fractions of `blanesMoanCoeffs` lie inside `[0, 1]`,
ensuring every substep remains in `[t^n, t^n + Δt]`. -/
theorem blanesMoan_subinterval_bounds :
    (∀ m : Fin 7, ∑ i ∈ Finset.univ.filter (· ≤ m), blanesMoanCoeffs.1 i ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ m : Fin 6, ∑ i ∈ Finset.univ.filter (· ≤ m), blanesMoanCoeffs.2 i ∈ Set.Icc (0 : ℝ) 1) := by
  constructor
  · intro m
    rw [Finset.sum_filter, Fin.sum_univ_seven]
    fin_cases m <;>
      simp [blanesMoanCoeffs, Fin.le_def] <;> norm_num
  · intro m
    rw [Finset.sum_filter, Fin.sum_univ_six]
    fin_cases m <;>
      simp [blanesMoanCoeffs, Fin.le_def] <;> norm_num

/-- Single stage (`m = k + 1 ∈ {1,…,6}`) of the 13-stage RKN4 scheme: Problem B with
`ζ_{2m} * dt`, followed by Problem A with `ζ_{2m+1} * dt`. -/
def rkn4StageStep {S : ℕ} (q m : Fin S → ℝ) (dt : ℝ) (k : Fin 6) (st : VAState S) : VAState S :=
  let aNext := blanesMoanCoeffs.1 ⟨(k : ℕ) + 1, by omega⟩
  stepProblemA (aNext * dt) (stepProblemB q m (blanesMoanCoeffs.2 k * dt) st)

/-- Six-iteration loop of `rkn4StageStep` over `k = 0, 1, 2, 3, 4, 5`. -/
def rkn4Loop {S : ℕ} (q m : Fin S → ℝ) (dt : ℝ) (st : VAState S) : VAState S :=
  Fin.foldl 6 (fun acc k ↦ rkn4StageStep q m dt k acc) st

/-- Fourth-order 13-stage symmetric Blanes–Moan RKN splitting step. -/
def rkn4Step {S : ℕ} (q m : Fin S → ℝ) (dt : ℝ) (st : VAState S) : VAState S :=
  rkn4Loop q m dt (stepProblemA (blanesMoanCoeffs.1 0 * dt) st)

/-- At `dt = 0`, `rkn4Step` leaves the state invariant. -/
@[simp, grind =]
theorem rkn4Step_zero {S : ℕ} (q m : Fin S → ℝ) (st : VAState S) :
    rkn4Step q m 0 st = st := by
  simp [rkn4Step, rkn4Loop, rkn4StageStep, Fin.foldl_succ_last]

/-- Exact species-wise mass and total energy conservation of `stepProblemA dt` for periodic
states. -/
theorem stepProblemA_conserves_mass_energy {S : ℕ} (m : Fin S → ℝ) (xMin xMax dt : ℝ)
    (st : VAState S)
    (hper : ∀ s v, Function.Periodic (fun x ↦ st.f s x v) (xMax - xMin))
    (hint0 : ∀ s, Integrable (fun q : ℝ × ℝ ↦ st.f s q.1 q.2)
      ((volume.restrict (Ι xMin xMax)).prod volume))
    (hint2 : ∀ s, Integrable (fun q : ℝ × ℝ ↦ q.2 ^ 2 * st.f s q.1 q.2)
      ((volume.restrict (Ι xMin xMax)).prod volume))
    (hshift0 : ∀ s, Integrable (fun q : ℝ × ℝ ↦ st.f s (q.1 - q.2 * dt) q.2)
      ((volume.restrict (Ι xMin xMax)).prod volume))
    (hshift2 : ∀ s, Integrable (fun q : ℝ × ℝ ↦ q.2 ^ 2 * st.f s (q.1 - q.2 * dt) q.2)
      ((volume.restrict (Ι xMin xMax)).prod volume)) :
    (∀ s, speciesMass xMin xMax (stepProblemA dt st) s = speciesMass xMin xMax st s) ∧
      totalEnergy m xMin xMax (stepProblemA dt st) = totalEnergy m xMin xMax st := by
  have h0s : ∀ s, ∫ x in xMin..xMax, ∫ v : ℝ, problemACharSol (st.f s) dt x v =
      ∫ x in xMin..xMax, ∫ v : ℝ, st.f s x v := fun s ↦ by
    rw [intervalIntegral_integral_swap (hshift0 s), intervalIntegral_integral_swap (hint0 s)]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    have hper_eq := (hper s v).intervalIntegral_add_eq (xMin - v * dt) xMin
    rw [show xMin - v * dt + (xMax - xMin) = xMax - v * dt by ring,
      show xMin + (xMax - xMin) = xMax by ring,
      ← intervalIntegral.integral_comp_sub_right (fun x ↦ st.f s x v) (v * dt)] at hper_eq
    exact hper_eq
  have h2s : ∀ s, ∫ x in xMin..xMax, ∫ v : ℝ, v ^ 2 * problemACharSol (st.f s) dt x v =
      ∫ x in xMin..xMax, ∫ v : ℝ, v ^ 2 * st.f s x v := fun s ↦ by
    rw [intervalIntegral_integral_swap (hshift2 s), intervalIntegral_integral_swap (hint2 s)]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    have hper_v : Function.Periodic (fun x ↦ v ^ 2 * st.f s x v) (xMax - xMin) := by
      intro x; dsimp only; exact congrArg (v ^ 2 * ·) (hper s v x)
    have hper_eq := hper_v.intervalIntegral_add_eq (xMin - v * dt) xMin
    rw [show xMin - v * dt + (xMax - xMin) = xMax - v * dt by ring,
      show xMin + (xMax - xMin) = xMax by ring,
      ← intervalIntegral.integral_comp_sub_right (fun x ↦ v ^ 2 * st.f s x v) (v * dt)] at hper_eq
    exact hper_eq
  refine ⟨h0s, ?_⟩
  dsimp [totalEnergy, stepProblemA]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  have hhalf : ∀ g : ℝ → ℝ → ℝ,
      (∫ x in xMin..xMax, ∫ v : ℝ, (v ^ 2 / 2) * g x v) =
        (1 / 2 : ℝ) * ∫ x in xMin..xMax, ∫ v : ℝ, v ^ 2 * g x v := fun g ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v ↦ by ring)
  change (∫ x in xMin..xMax, ∫ v : ℝ, (v ^ 2 / 2) * problemACharSol (st.f s) dt x v) =
      ∫ x in xMin..xMax, ∫ v : ℝ, (v ^ 2 / 2) * st.f s x v
  rw [hhalf (fun x v ↦ problemACharSol (st.f s) dt x v), hhalf (st.f s), h2s s]

/-- Exact species-wise mass and total energy conservation of `stepProblemB q m dt` under
spatial integrability on `[xMin, xMax]`. -/
theorem stepProblemB_conserves_mass_energy {S : ℕ} (q m : Fin S → ℝ) (xMin xMax dt : ℝ)
    (st : VAState S) (hm : ∀ s, 0 < m s)
    (hρ : ∀ s x, 0 ≤ ∫ v : ℝ, st.f s x v)
    (h0 : ∀ s x, Integrable (fun v ↦ st.f s x v) volume)
    (h1 : ∀ s x, Integrable (fun v ↦ v * st.f s x v) volume)
    (h2 : ∀ s x, Integrable (fun v ↦ v ^ 2 * st.f s x v) volume)
    (hE_int₀ : IntervalIntegrable (fun x ↦ st.E x ^ 2 / 2) volume xMin xMax)
    (hE_int₁ : IntervalIntegrable (fun x ↦ (stepProblemB q m dt st).E x ^ 2 / 2)
      volume xMin xMax)
    (hK_int₀ : ∀ s, IntervalIntegrable
      (fun x ↦ ∫ v : ℝ, (v ^ 2 / 2) * st.f s x v) volume xMin xMax)
    (hK_int₁ : ∀ s, IntervalIntegrable
      (fun x ↦ ∫ v : ℝ, (v ^ 2 / 2) * (stepProblemB q m dt st).f s x v) volume xMin xMax) :
    (∀ s, speciesMass xMin xMax (stepProblemB q m dt st) s = speciesMass xMin xMax st s) ∧
      totalEnergy m xMin xMax (stepProblemB q m dt st) = totalEnergy m xMin xMax st := by
  have hcons : ∀ x,
      (∀ s, ∫ v : ℝ, (stepProblemB q m dt st).f s x v = ∫ v : ℝ, st.f s x v) ∧
        ((stepProblemB q m dt st).E x ^ 2 / 2 +
            ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * (stepProblemB q m dt st).f s x v =
          st.E x ^ 2 / 2 + ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * st.f s x v) := fun x ↦
    problemBCharSol_energy_conservation q m st.f (st.E x) dt x hm (fun s ↦ hρ s x)
      (fun s ↦ h0 s x) (fun s ↦ h1 s x) (fun s ↦ h2 s x)
  refine ⟨fun s ↦ intervalIntegral.integral_congr fun x _ ↦ (hcons x).1 s, ?_⟩
  have hsum_int : ∀ (Efn : ℝ → ℝ) (ffn : Fin S → ℝ → ℝ → ℝ),
      IntervalIntegrable (fun x ↦ Efn x ^ 2 / 2) volume xMin xMax →
      (∀ s, IntervalIntegrable (fun x ↦ ∫ v : ℝ, (v ^ 2 / 2) * ffn s x v) volume xMin xMax) →
      (∫ x in xMin..xMax, Efn x ^ 2 / 2) +
          ∑ s, m s * ∫ x in xMin..xMax, ∫ v : ℝ, (v ^ 2 / 2) * ffn s x v =
        ∫ x in xMin..xMax,
          (Efn x ^ 2 / 2 + ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * ffn s x v) :=
    fun Efn ffn hEi hKi ↦ by
      have hsum_k : (∑ s, m s * ∫ x in xMin..xMax, ∫ v : ℝ, (v ^ 2 / 2) * ffn s x v) =
          ∫ x in xMin..xMax, ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * ffn s x v := by
        simp_rw [← intervalIntegral.integral_const_mul]
        exact (intervalIntegral.integral_finsetSum fun s _ ↦ (hKi s).const_mul (m s)).symm
      have hsum_ii : IntervalIntegrable
          (fun x ↦ ∑ s : Fin S, m s * ∫ v : ℝ, (v ^ 2 / 2) * ffn s x v) volume xMin xMax := by
        have hsum_fn : (fun x ↦ ∑ s : Fin S, m s * ∫ v : ℝ, (v ^ 2 / 2) * ffn s x v) =
            ∑ s : Fin S, fun x ↦ m s * ∫ v : ℝ, (v ^ 2 / 2) * ffn s x v := by
          ext x; simp
        rw [hsum_fn]
        exact IntervalIntegrable.sum Finset.univ fun s _ ↦ (hKi s).const_mul (m s)
      rw [hsum_k, ← intervalIntegral.integral_add hEi hsum_ii]
  dsimp [totalEnergy]
  rw [hsum_int _ _ hE_int₁ hK_int₁, hsum_int _ _ hE_int₀ hK_int₀]
  exact intervalIntegral.integral_congr fun x _ ↦ (hcons x).2

private structure ValidState {S : ℕ} (xMin xMax : ℝ) (st : VAState S) : Prop where
  nn : ∀ s x v, 0 ≤ st.f s x v
  per_f : ∀ s v, Function.Periodic (fun x ↦ st.f s x v) (xMax - xMin)
  per_E : Function.Periodic st.E (xMax - xMin)
  cont_f : ∀ s, Continuous (fun p : ℝ × ℝ ↦ st.f s p.1 p.2)
  cont_E : Continuous st.E
  decay : ∀ s, ∃ C : ℝ, ∀ x v, |st.f s x v| ≤ C / (1 + v ^ 2) ^ 2

private lemma decay_bound_inv_one_add_sq {g : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : ∀ x v, |g x v| ≤ C / (1 + v ^ 2) ^ 2) :
    (∀ x v, |g x v| ≤ C * (1 + v ^ 2)⁻¹) ∧
    (∀ x v, |v * g x v| ≤ C * (1 + v ^ 2)⁻¹) ∧
    (∀ x v, |v ^ 2 * g x v| ≤ C * (1 + v ^ 2)⁻¹) ∧
    (∀ x v, |(v ^ 2 / 2) * g x v| ≤ C * (1 + v ^ 2)⁻¹) := by
  have h1 : ∀ v : ℝ, 1 ≤ 1 + v ^ 2 := fun v ↦ by nlinarith [sq_nonneg v]
  have hv1 : ∀ v : ℝ, |v| ≤ 1 + v ^ 2 := fun v ↦ by
    nlinarith [sq_nonneg (1 - |v|), sq_abs v]
  have hv2 : ∀ v : ℝ, v ^ 2 ≤ 1 + v ^ 2 := fun v ↦ by linarith
  have hv2h : ∀ v : ℝ, |v ^ 2 / 2| ≤ 1 + v ^ 2 := fun v ↦ by
    rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg v]
  have hdiv : ∀ {w : ℝ} {v : ℝ}, 0 ≤ w → w ≤ 1 + v ^ 2 →
      w * (C / (1 + v ^ 2) ^ 2) ≤ C * (1 + v ^ 2)⁻¹ := fun {w} {v} hw0 hw ↦ by
    have hC0 : 0 ≤ C := by
      have h := hC 0 0
      norm_num at h
      exact (abs_nonneg _).trans h
    have hpos : 0 < 1 + v ^ 2 := by positivity
    calc w * (C / (1 + v ^ 2) ^ 2)
        ≤ (1 + v ^ 2) * (C / (1 + v ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_right hw (div_nonneg hC0 (by positivity))
      _ = C * (1 + v ^ 2)⁻¹ := by field_simp
  refine ⟨fun x v ↦ ?_, fun x v ↦ ?_, fun x v ↦ ?_, fun x v ↦ ?_⟩
  · simpa only [one_mul] using
      (mul_le_mul_of_nonneg_left (hC x v) zero_le_one).trans (hdiv zero_le_one (h1 v))
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hC x v) (abs_nonneg v)).trans (hdiv (abs_nonneg v) (hv1 v))
  · rw [abs_mul, abs_of_nonneg (sq_nonneg v)]
    exact (mul_le_mul_of_nonneg_left (hC x v) (sq_nonneg v)).trans (hdiv (sq_nonneg v) (hv2 v))
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hC x v) (abs_nonneg _)).trans (hdiv (abs_nonneg _) (hv2h v))

private lemma integrable_of_decay_x_v {xMin xMax : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : Continuous fun q : ℝ × ℝ ↦ g q.1 q.2) {C : ℝ}
    (hbound : ∀ x v, |g x v| ≤ C * (1 + v ^ 2)⁻¹) :
    Integrable (fun q : ℝ × ℝ ↦ g q.1 q.2) ((volume.restrict (Ι xMin xMax)).prod volume) := by
  have hx_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ι xMin xMax)) :=
    (intervalIntegrable_const (μ := volume) (a := xMin) (b := xMax) (c := (1 : ℝ))).def'
  have hv_int : Integrable (fun v : ℝ ↦ C * (1 + v ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul C
  have hprod : Integrable (fun q : ℝ × ℝ ↦ (1 : ℝ) * (C * (1 + q.2 ^ 2)⁻¹))
      ((volume.restrict (Ι xMin xMax)).prod volume) := hx_int.mul_prod hv_int
  refine hprod.mono' hg.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  simpa only [Real.norm_eq_abs, one_mul] using hbound q.1 q.2

private lemma integrable_v_of_decay {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (hbound : ∀ v, |g v| ≤ C * (1 + v ^ 2)⁻¹) : Integrable g volume :=
  (integrable_inv_one_add_sq.const_mul C).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun v ↦ by simpa only [Real.norm_eq_abs] using hbound v)

private lemma continuous_vel_integral_of_decay {g : ℝ → ℝ → ℝ}
    (hg : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2) {C : ℝ}
    (hbound : ∀ x v, |g x v| ≤ C * (1 + v ^ 2)⁻¹) :
    Continuous fun x ↦ ∫ v : ℝ, g x v := by
  refine continuous_of_dominated ?_ (fun x ↦ ae_of_all _ fun v ↦ ?_)
    (integrable_inv_one_add_sq.const_mul C) (ae_of_all _ fun v ↦ ?_)
  · exact fun x ↦ (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · simpa only [Real.norm_eq_abs] using hbound x v
  · exact hg.comp (continuous_id.prodMk continuous_const)

private lemma validState_stepProblemA {S : ℕ} (xMin xMax dt : ℝ) {st : VAState S}
    (hst : ValidState xMin xMax st) : ValidState xMin xMax (stepProblemA dt st) where
  nn s x v := hst.nn s (x - v * dt) v
  per_f s v x := by
    change problemACharSol (st.f s) dt (x + (xMax - xMin)) v = problemACharSol (st.f s) dt x v
    simp only [problemACharSol_apply]
    rw [show x + (xMax - xMin) - v * dt = (x - v * dt) + (xMax - xMin) by ring]
    exact hst.per_f s v (x - v * dt)
  per_E := hst.per_E
  cont_f s := (hst.cont_f s).comp ((continuous_fst.sub (continuous_snd.mul continuous_const)).prodMk
    continuous_snd)
  cont_E := hst.cont_E
  decay s := by
    obtain ⟨C, hC⟩ := hst.decay s
    exact ⟨C, fun x v ↦ hC (x - v * dt) v⟩

private lemma validState_stepProblemA_conserves {S : ℕ} (m : Fin S → ℝ) (xMin xMax dt : ℝ)
    {st : VAState S} (hst : ValidState xMin xMax st) :
    ValidState xMin xMax (stepProblemA dt st) ∧
      (∀ s, speciesMass xMin xMax (stepProblemA dt st) s = speciesMass xMin xMax st s) ∧
      totalEnergy m xMin xMax (stepProblemA dt st) = totalEnergy m xMin xMax st := by
  refine ⟨validState_stepProblemA xMin xMax dt hst, stepProblemA_conserves_mass_energy m xMin xMax
    dt st hst.per_f ?_ ?_ ?_ ?_⟩
  · intro s
    obtain ⟨C, hC⟩ := hst.decay s
    exact integrable_of_decay_x_v (hst.cont_f s) (decay_bound_inv_one_add_sq hC).1
  · intro s
    obtain ⟨C, hC⟩ := hst.decay s
    exact integrable_of_decay_x_v ((continuous_snd.pow 2).mul (hst.cont_f s))
      (decay_bound_inv_one_add_sq hC).2.2.1
  · intro s
    obtain ⟨C, hC⟩ := hst.decay s
    refine integrable_of_decay_x_v (g := fun x v ↦ st.f s (x - v * dt) v)
      ((hst.cont_f s).comp
        ((continuous_fst.sub (continuous_snd.mul continuous_const)).prodMk continuous_snd))
      (fun x v ↦ (decay_bound_inv_one_add_sq hC).1 (x - v * dt) v)
  · intro s
    obtain ⟨C, hC⟩ := hst.decay s
    refine integrable_of_decay_x_v (g := fun x v ↦ v ^ 2 * st.f s (x - v * dt) v)
      ((continuous_snd.pow 2).mul ((hst.cont_f s).comp
        ((continuous_fst.sub (continuous_snd.mul continuous_const)).prodMk continuous_snd)))
      (fun x v ↦ (decay_bound_inv_one_add_sq hC).2.2.1 (x - v * dt) v)

private lemma continuous_hoEStar_comp {ω E₀ J₀ : ℝ → ℝ} (dt : ℝ)
    (hω : Continuous ω) (hE : Continuous E₀) (hJ : Continuous J₀) :
    Continuous fun x ↦ hoEStar (ω x) (E₀ x) (J₀ x) dt := by
  simp only [hoEStar_apply]
  exact ((Real.continuous_sinc.comp (hω.mul continuous_const)).mul hE).sub
    ((continuous_const.mul
      ((Real.continuous_sinc.comp ((hω.mul continuous_const).div_const 2)).pow 2)).mul hJ)

private lemma validState_stepProblemB_conserves {S : ℕ} (q m : Fin S → ℝ) (xMin xMax dt : ℝ)
    (hx : xMin < xMax) (hm : ∀ s, 0 < m s) {st : VAState S}
    (hst : ValidState xMin xMax st) :
    ValidState xMin xMax (stepProblemB q m dt st) ∧
      (∀ s, speciesMass xMin xMax (stepProblemB q m dt st) s = speciesMass xMin xMax st s) ∧
      totalEnergy m xMin xMax (stepProblemB q m dt st) = totalEnergy m xMin xMax st := by
  choose C hC using hst.decay
  have hb := fun s ↦ decay_bound_inv_one_add_sq (hC s)
  have hcont_slice : ∀ s x, Continuous fun v ↦ st.f s x v := fun s x ↦
    (hst.cont_f s).comp (continuous_const.prodMk continuous_id)
  have h0_int : ∀ s x, Integrable (fun v ↦ st.f s x v) volume := fun s x ↦
    integrable_v_of_decay (hcont_slice s x) (fun v ↦ (hb s).1 x v)
  have h1_int : ∀ s x, Integrable (fun v ↦ v * st.f s x v) volume := fun s x ↦
    integrable_v_of_decay (continuous_id.mul (hcont_slice s x)) (fun v ↦ (hb s).2.1 x v)
  have h2_int : ∀ s x, Integrable (fun v ↦ v ^ 2 * st.f s x v) volume := fun s x ↦
    integrable_v_of_decay ((continuous_pow 2).mul (hcont_slice s x)) (fun v ↦ (hb s).2.2.1 x v)
  let ρ : Fin S → ℝ → ℝ := fun s x ↦ ∫ v : ℝ, st.f s x v
  let ω : ℝ → ℝ := fun x ↦ plasmaFreq q m ρ x
  let J₀ : ℝ → ℝ := fun x ↦ ∑ s, q s * ∫ v : ℝ, v * st.f s x v
  let eStar : ℝ → ℝ := fun x ↦ hoEStar (ω x) (st.E x) (J₀ x) dt
  have hsum_cont : ∀ (g : Fin S → ℝ → ℝ), (∀ s, Continuous (g s)) →
      Continuous fun x ↦ ∑ s : Fin S, g s x := fun g hg ↦ by
    induction (Finset.univ : Finset (Fin S)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert _ _ ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hg _).add ih
  have hρ_cont : ∀ s, Continuous (ρ s) := fun s ↦
    continuous_vel_integral_of_decay (hst.cont_f s) (hb s).1
  have hJ₀_cont : Continuous J₀ := hsum_cont _ fun s ↦
    continuous_const.mul (continuous_vel_integral_of_decay
      (continuous_snd.mul (hst.cont_f s)) (hb s).2.1)
  have hω_cont : Continuous ω := by
    change Continuous fun x ↦ Real.sqrt (∑ s, (q s ^ 2 / m s) * ρ s x)
    exact (hsum_cont _ fun s ↦ continuous_const.mul (hρ_cont s)).sqrt
  have heStar_cont : Continuous eStar := continuous_hoEStar_comp dt hω_cont hst.cont_E hJ₀_cont
  have hE1_cont : Continuous (stepProblemB q m dt st).E := by
    change Continuous fun x ↦ hoEUpdate (ω x) (st.E x) (J₀ x) dt
    simp only [hoEUpdate_apply]
    exact (hst.cont_E.mul (Real.continuous_cos.comp (hω_cont.mul continuous_const))).sub
      ((continuous_const.mul (Real.continuous_sinc.comp (hω_cont.mul continuous_const))).mul
        hJ₀_cont)
  have hρ_per : ∀ s, Function.Periodic (ρ s) (xMax - xMin) := fun s x ↦ by
    dsimp only [ρ]; simp_rw [hst.per_f s _ x]
  have hJ₀_per : Function.Periodic J₀ (xMax - xMin) := fun x ↦ by
    dsimp only [J₀]; simp_rw [hst.per_f _ _ x]
  have hω_per : Function.Periodic ω (xMax - xMin) := fun x ↦ by
    dsimp only [ω, plasmaFreq_apply]; simp_rw [hρ_per _ x]
  have heStar_per : Function.Periodic eStar (xMax - xMin) := fun x ↦ by
    dsimp only [eStar]; rw [hω_per x, hst.per_E x, hJ₀_per x]
  have hE1_per : Function.Periodic (stepProblemB q m dt st).E (xMax - xMin) := fun x ↦ by
    change hoEUpdate (ω (x + (xMax - xMin))) (st.E (x + (xMax - xMin))) (J₀ (x + (xMax - xMin)))
      dt = hoEUpdate (ω x) (st.E x) (J₀ x) dt
    rw [hω_per x, hst.per_E x, hJ₀_per x]
  have hT : 0 < xMax - xMin := sub_pos.mpr hx
  obtain ⟨ME, hME⟩ : ∃ ME : ℝ, ∀ x : ℝ, |eStar x| ≤ ME := by
    obtain ⟨M0, hM0⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := xMax - xMin)).exists_bound_of_continuousOn
        heStar_cont.continuousOn
    refine ⟨M0, fun x ↦ ?_⟩
    let n : ℤ := ⌊x / (xMax - xMin)⌋
    have hn_le : (n : ℝ) ≤ x / (xMax - xMin) := Int.floor_le (x / (xMax - xMin))
    have hlt_n : x / (xMax - xMin) < (n : ℝ) + 1 := Int.lt_floor_add_one (x / (xMax - xMin))
    have hx_mem : x - (n : ℝ) * (xMax - xMin) ∈ Set.Icc (0 : ℝ) (xMax - xMin) := by
      rw [Set.mem_Icc]
      have h1 : (n : ℝ) * (xMax - xMin) ≤ x := (le_div_iff₀ hT).mp hn_le
      have h2 : x < ((n : ℝ) + 1) * (xMax - xMin) := (div_lt_iff₀ hT).mp hlt_n
      exact ⟨by linarith, by linarith⟩
    have hper_eq : eStar (x - (n : ℝ) * (xMax - xMin)) = eStar x := by
      have hsub := heStar_per.sub_zsmul_eq (x := x) n
      simpa only [zsmul_eq_mul] using hsub
    rw [← hper_eq]
    simpa only [Real.norm_eq_abs] using hM0 _ hx_mem
  have hValid1 : ValidState xMin xMax (stepProblemB q m dt st) :=
    { nn := fun s x v ↦ hst.nn s x _
      per_f := fun s v x ↦ by
        change st.f s (x + (xMax - xMin)) (v - (q s / m s) * dt * eStar (x + (xMax - xMin))) =
          st.f s x (v - (q s / m s) * dt * eStar x)
        rw [heStar_per x]
        exact hst.per_f s (v - (q s / m s) * dt * eStar x) x
      per_E := hE1_per
      cont_f := fun s ↦ by
        change Continuous fun p : ℝ × ℝ ↦
          st.f s p.1 (p.2 - (q s / m s) * dt * eStar p.1)
        exact (hst.cont_f s).comp (continuous_fst.prodMk
          (continuous_snd.sub (continuous_const.mul (heStar_cont.comp continuous_fst))))
      cont_E := hE1_cont
      decay := fun s ↦ by
        let A : ℝ := |q s / m s * dt| * ME
        have hA_bound : ∀ x : ℝ, |(q s / m s) * dt * eStar x| ≤ A := fun x ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hME x) (abs_nonneg _)
        refine ⟨C s * (2 + 2 * A ^ 2) ^ 2, fun x v ↦ ?_⟩
        let a : ℝ := (q s / m s) * dt * eStar x
        have h1 : 1 + v ^ 2 ≤ (2 + 2 * A ^ 2) * (1 + (v - a) ^ 2) := by
          have ha2 : a ^ 2 ≤ A ^ 2 := by
            rw [← sq_abs a]
            exact pow_le_pow_left₀ (abs_nonneg a) (hA_bound x) 2
          have hsq : v ^ 2 ≤ 2 * (v - a) ^ 2 + 2 * a ^ 2 := by
            nlinarith [sq_nonneg (v - 2 * a)]
          have hnonneg : 0 ≤ (v - a) ^ 2 := sq_nonneg _
          nlinarith
        have hC0 : 0 ≤ C s := by
          have h := hC s 0 0
          norm_num at h
          exact (abs_nonneg _).trans h
        have hsq_le : (1 + v ^ 2) ^ 2 ≤ (2 + 2 * A ^ 2) ^ 2 * (1 + (v - a) ^ 2) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + v ^ 2) h1 2
          rwa [mul_pow] at this
        have hstep := hC s x (v - a)
        change |st.f s x (v - a)| ≤ C s * (2 + 2 * A ^ 2) ^ 2 / (1 + v ^ 2) ^ 2
        refine hstep.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc C s * (1 + v ^ 2) ^ 2
            ≤ C s * ((2 + 2 * A ^ 2) ^ 2 * (1 + (v - a) ^ 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq_le hC0
          _ = C s * (2 + 2 * A ^ 2) ^ 2 * (1 + (v - a) ^ 2) ^ 2 := by ring }
  choose C₁ hC₁ using hValid1.decay
  have hb₁ := fun s ↦ decay_bound_inv_one_add_sq (hC₁ s)
  have hK0_cont : ∀ s, Continuous fun x ↦ ∫ v : ℝ, (v ^ 2 / 2) * st.f s x v := fun s ↦
    continuous_vel_integral_of_decay (((continuous_snd.pow 2).div_const 2).mul (hst.cont_f s))
      (hb s).2.2.2
  have hK1_cont : ∀ s, Continuous fun x ↦
      ∫ v : ℝ, (v ^ 2 / 2) * (stepProblemB q m dt st).f s x v := fun s ↦
    continuous_vel_integral_of_decay
      (((continuous_snd.pow 2).div_const 2).mul (hValid1.cont_f s)) (hb₁ s).2.2.2
  refine ⟨hValid1, stepProblemB_conserves_mass_energy q m xMin xMax dt st hm
    (fun s x ↦ integral_nonneg fun v ↦ hst.nn s x v) h0_int h1_int h2_int ?_ ?_ ?_ ?_⟩
  · exact ((hst.cont_E.pow 2).div_const 2).intervalIntegrable xMin xMax
  · exact ((hE1_cont.pow 2).div_const 2).intervalIntegrable xMin xMax
  · exact fun s ↦ (hK0_cont s).intervalIntegrable xMin xMax
  · exact fun s ↦ (hK1_cont s).intervalIntegrable xMin xMax

/-- Strang splitting mass and energy conservation: `strangStep` preserves species-wise particle
mass and total kinetic + field energy on `[xMin, xMax]` for any continuous, nonnegative, spatially
periodic initial state with `(1 + v^2)^{-2}` velocity decay. -/
theorem strangStep_conserves_mass_energy {S : ℕ} (q m : Fin S → ℝ) (xMin xMax dt : ℝ)
    (st : VAState S) (hx : xMin ≤ xMax) (hm : ∀ s, 0 < m s)
    (hf_nn : ∀ s x v, 0 ≤ st.f s x v)
    (hper_f : ∀ s v, Function.Periodic (fun x ↦ st.f s x v) (xMax - xMin))
    (hper_E : Function.Periodic st.E (xMax - xMin))
    (hcont_f : ∀ s, Continuous (fun p : ℝ × ℝ ↦ st.f s p.1 p.2))
    (hcont_E : Continuous st.E)
    (hdecay : ∀ s, ∃ C : ℝ, ∀ x v, |st.f s x v| ≤ C / (1 + v ^ 2) ^ 2) :
    (∀ s, speciesMass xMin xMax (strangStep q m dt st) s = speciesMass xMin xMax st s) ∧
      totalEnergy m xMin xMax (strangStep q m dt st) = totalEnergy m xMin xMax st := by
  rcases eq_or_lt_of_le hx with rfl | hx_lt
  · simp [speciesMass, totalEnergy]
  · have hst : ValidState xMin xMax st := ⟨hf_nn, hper_f, hper_E, hcont_f, hcont_E, hdecay⟩
    obtain ⟨hv1, hm1, he1⟩ := validState_stepProblemA_conserves m xMin xMax (dt / 2) hst
    obtain ⟨hv2, hm2, he2⟩ := validState_stepProblemB_conserves q m xMin xMax dt hx_lt hm hv1
    obtain ⟨_, hm3, he3⟩ := validState_stepProblemA_conserves m xMin xMax (dt / 2) hv2
    exact ⟨fun s ↦ (hm3 s).trans ((hm2 s).trans (hm1 s)), he3.trans (he2.trans he1)⟩

/-- Stagewise invariant preservation: `rkn4Step` preserves any functional `I : VAState S → ℝ`
preserved by the initial `stepProblemA` substep and every `rkn4StageStep`. -/
theorem rkn4Step_conserves_invariant {S : ℕ} (q m : Fin S → ℝ) (dt : ℝ) (st : VAState S)
    (I : VAState S → ℝ)
    (hA0 : I (stepProblemA (blanesMoanCoeffs.1 0 * dt) st) = I st)
    (hStages : ∀ (k : Fin 6) (acc : VAState S),
      I acc = I st → I (rkn4StageStep q m dt k acc) = I st) :
    I (rkn4Step q m dt st) = I st := by
  dsimp [rkn4Step, rkn4Loop]
  have hfold : ∀ (k : ℕ) (hk : k ≤ 6) (init : VAState S), I init = I st →
      I (Fin.foldl k (fun acc j ↦ rkn4StageStep q m dt ⟨j.1, by omega⟩ acc) init) = I st := by
    intro k hk
    induction k with
    | zero => intro init hinit; simpa using hinit
    | succ k ih =>
        intro init hinit; rw [Fin.foldl_succ_last]
        exact hStages ⟨k, by omega⟩ _ (ih (by omega) init hinit)
  simpa using hfold 6 le_rfl (stepProblemA (blanesMoanCoeffs.1 0 * dt) st) hA0

/-- Blanes–Moan RKN4 mass and energy conservation: `rkn4Step` preserves every species particle
count and the total kinetic + electric energy on `[xMin, xMax]` for any continuous, nonnegative,
spatially periodic initial state with `(1 + v^2)^{-2}` velocity decay. -/
theorem rkn4Step_conserves_mass_energy {S : ℕ} (q m : Fin S → ℝ) (xMin xMax dt : ℝ)
    (st : VAState S) (hx : xMin ≤ xMax) (hm : ∀ s, 0 < m s)
    (hf_nn : ∀ s x v, 0 ≤ st.f s x v)
    (hper_f : ∀ s v, Function.Periodic (fun x ↦ st.f s x v) (xMax - xMin))
    (hper_E : Function.Periodic st.E (xMax - xMin))
    (hcont_f : ∀ s, Continuous (fun p : ℝ × ℝ ↦ st.f s p.1 p.2))
    (hcont_E : Continuous st.E)
    (hdecay : ∀ s, ∃ C : ℝ, ∀ x v, |st.f s x v| ≤ C / (1 + v ^ 2) ^ 2) :
    (∀ s, speciesMass xMin xMax (rkn4Step q m dt st) s = speciesMass xMin xMax st s) ∧
      totalEnergy m xMin xMax (rkn4Step q m dt st) = totalEnergy m xMin xMax st := by
  rcases eq_or_lt_of_le hx with rfl | hx_lt
  · simp [speciesMass, totalEnergy]
  · have hst : ValidState xMin xMax st := ⟨hf_nn, hper_f, hper_E, hcont_f, hcont_E, hdecay⟩
    obtain ⟨hv0, hm0, he0⟩ :=
      validState_stepProblemA_conserves m xMin xMax (blanesMoanCoeffs.1 0 * dt) hst
    have hfold : ∀ (k : ℕ) (hk : k ≤ 6) (init : VAState S),
        ValidState xMin xMax init ∧
          (∀ s, speciesMass xMin xMax init s = speciesMass xMin xMax st s) ∧
          totalEnergy m xMin xMax init = totalEnergy m xMin xMax st →
        let res := Fin.foldl k (fun acc j ↦ rkn4StageStep q m dt ⟨j.1, by omega⟩ acc) init
        ValidState xMin xMax res ∧
          (∀ s, speciesMass xMin xMax res s = speciesMass xMin xMax st s) ∧
          totalEnergy m xMin xMax res = totalEnergy m xMin xMax st := by
      intro k hk
      induction k with
      | zero => intro init hinit; simpa using hinit
      | succ k ih =>
          intro init hinit; rw [Fin.foldl_succ_last]
          obtain ⟨hv_i, hm_i, he_i⟩ := ih (by omega) init hinit
          obtain ⟨hv_b, hm_b, he_b⟩ := validState_stepProblemB_conserves q m xMin xMax
            (blanesMoanCoeffs.2 ⟨k, by omega⟩ * dt) hx_lt hm hv_i
          obtain ⟨hv_a, hm_a, he_a⟩ := validState_stepProblemA_conserves m xMin xMax
            (blanesMoanCoeffs.1 ⟨k + 1, by omega⟩ * dt) hv_b
          exact ⟨hv_a, fun s ↦ (hm_a s).trans ((hm_b s).trans (hm_i s)),
            he_a.trans (he_b.trans he_i)⟩
    have hfin := hfold 6 le_rfl (stepProblemA (blanesMoanCoeffs.1 0 * dt) st) ⟨hv0, hm0, he0⟩
    exact ⟨hfin.2.1, hfin.2.2⟩

end SplittingAlgorithms

/-! ### Two-Species Non-Trivial Harmonic Oscillator and Splitting Witness -/

section TwoSpeciesWitness

/-- Concrete two-species (`s = 0` ions, `s = 1` electrons) Maxwellian initial distribution with
density perturbation `(2 + cos x)` and nonzero electron drift velocity `1`. -/
def twoSpeciesMaxwellianF (s : Fin 2) (x v : ℝ) : ℝ :=
  if s = 0 then (2 + Real.cos x) * Real.exp (-v ^ 2)
  else (2 + Real.cos x) * Real.exp (-(v - 1) ^ 2)

/-- Concrete initial electric field `E_0(x) = \cos x`. -/
def twoSpeciesInitE (x : ℝ) : ℝ := Real.cos x

/-- Concrete two-species charge `(1, -1)` and mass `(2, 1)` parameters. -/
def twoSpeciesCharges : Fin 2 → ℝ := ![1, -1]

/-- Concrete two-species masses `(2, 1)`. -/
def twoSpeciesMasses : Fin 2 → ℝ := ![2, 1]

/-- Initial `VAState 2` for the concrete two-species Maxwellian witness. -/
def twoSpeciesWitnessState : VAState 2 :=
  ⟨twoSpeciesMaxwellianF, twoSpeciesInitE⟩

private lemma gaussian_odd_integral_zero : ∫ v : ℝ, v * Real.exp (-v ^ 2) = 0 := by
  have hneg : (∫ v : ℝ, (-v) * Real.exp (-(-v) ^ 2)) = ∫ v : ℝ, v * Real.exp (-v ^ 2) :=
    integral_neg_eq_self (fun v ↦ v * Real.exp (-v ^ 2)) volume
  have hflip : (fun v : ℝ ↦ (-v) * Real.exp (-(-v) ^ 2)) = fun v ↦ -(v * Real.exp (-v ^ 2)) := by
    ext v; ring_nf
  rw [hflip, integral_neg] at hneg
  linarith

private lemma twoSpecies_integrals (x : ℝ) :
    (∫ v : ℝ, twoSpeciesMaxwellianF 0 x v) = (2 + Real.cos x) * √Real.pi ∧
    (∫ v : ℝ, twoSpeciesMaxwellianF 1 x v) = (2 + Real.cos x) * √Real.pi ∧
    (∫ v : ℝ, v * twoSpeciesMaxwellianF 0 x v) = 0 ∧
    (∫ v : ℝ, v * twoSpeciesMaxwellianF 1 x v) = (2 + Real.cos x) * √Real.pi ∧
    Integrable (fun v ↦ twoSpeciesMaxwellianF 0 x v) volume ∧
    Integrable (fun v ↦ twoSpeciesMaxwellianF 1 x v) volume ∧
    Integrable (fun v ↦ v * twoSpeciesMaxwellianF 0 x v) volume ∧
    Integrable (fun v ↦ v * twoSpeciesMaxwellianF 1 x v) volume ∧
    Integrable (fun v ↦ v ^ 2 * twoSpeciesMaxwellianF 0 x v) volume ∧
    Integrable (fun v ↦ v ^ 2 * twoSpeciesMaxwellianF 1 x v) volume := by
  have hint0 : Integrable (fun v : ℝ ↦ Real.exp (-v ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
  have hval0 : ∫ v : ℝ, Real.exp (-v ^ 2) = √Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  have hint1 : Integrable (fun v : ℝ ↦ v * Real.exp (-v ^ 2)) volume := by
    simpa using integrable_mul_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
  have hint2 : Integrable (fun v : ℝ ↦ v ^ 2 * Real.exp (-v ^ 2)) volume := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one (s := 2) (by norm_num)
    refine h.congr (ae_of_all _ fun v ↦ ?_)
    simp only [Real.rpow_two]; ring_nf
  have h0_shift : Integrable (fun v : ℝ ↦ Real.exp (-(v - 1) ^ 2)) volume :=
    hint0.comp_sub_right 1
  have h1_shift_id : (fun v : ℝ ↦ v * Real.exp (-(v - 1) ^ 2)) =
      fun v ↦ (v - 1) * Real.exp (-(v - 1) ^ 2) + Real.exp (-(v - 1) ^ 2) := by ext v; ring
  have h1_shift : Integrable (fun v : ℝ ↦ v * Real.exp (-(v - 1) ^ 2)) volume := by
    rw [h1_shift_id]; exact (hint1.comp_sub_right 1).add h0_shift
  have h2_shift_id : (fun v : ℝ ↦ v ^ 2 * Real.exp (-(v - 1) ^ 2)) =
      fun v ↦ (v - 1) ^ 2 * Real.exp (-(v - 1) ^ 2) +
        2 * ((v - 1) * Real.exp (-(v - 1) ^ 2)) + Real.exp (-(v - 1) ^ 2) := by ext v; ring
  have h2_shift : Integrable (fun v : ℝ ↦ v ^ 2 * Real.exp (-(v - 1) ^ 2)) volume := by
    rw [h2_shift_id]
    exact ((hint2.comp_sub_right 1).add ((hint1.comp_sub_right 1).const_mul 2)).add h0_shift
  have hval_s0 : ∫ v : ℝ, twoSpeciesMaxwellianF 0 x v = (2 + Real.cos x) * √Real.pi := by
    simp only [twoSpeciesMaxwellianF, ↓reduceIte, integral_const_mul, hval0]
  have hval_s1 : ∫ v : ℝ, twoSpeciesMaxwellianF 1 x v = (2 + Real.cos x) * √Real.pi := by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [twoSpeciesMaxwellianF, hne, ↓reduceIte, integral_const_mul,
      integral_sub_right_eq_self (fun v : ℝ ↦ Real.exp (-v ^ 2)) 1, hval0]
  have hval_v0 : ∫ v : ℝ, v * twoSpeciesMaxwellianF 0 x v = 0 := by
    have hmul : (fun v : ℝ ↦ v * twoSpeciesMaxwellianF 0 x v) =
        fun v ↦ (2 + Real.cos x) * (v * Real.exp (-v ^ 2)) := by
      ext v; simp [twoSpeciesMaxwellianF]; ring
    rw [hmul, integral_const_mul, gaussian_odd_integral_zero, mul_zero]
  have hval_v1 : ∫ v : ℝ, v * twoSpeciesMaxwellianF 1 x v = (2 + Real.cos x) * √Real.pi := by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    have hmul : (fun v : ℝ ↦ v * twoSpeciesMaxwellianF 1 x v) =
        fun v ↦ (2 + Real.cos x) * ((v - 1) * Real.exp (-(v - 1) ^ 2) +
          Real.exp (-(v - 1) ^ 2)) := by ext v; simp [twoSpeciesMaxwellianF, hne]; ring
    rw [hmul, integral_const_mul,
      integral_add (hint1.comp_sub_right 1) (hint0.comp_sub_right 1),
      integral_sub_right_eq_self (fun v : ℝ ↦ v * Real.exp (-v ^ 2)) 1,
      integral_sub_right_eq_self (fun v : ℝ ↦ Real.exp (-v ^ 2)) 1,
      gaussian_odd_integral_zero, zero_add, hval0]
  have hint_f0 : Integrable (fun v ↦ twoSpeciesMaxwellianF 0 x v) volume := by
    simpa [twoSpeciesMaxwellianF] using hint0.const_mul (2 + Real.cos x)
  have hint_f1 : Integrable (fun v ↦ twoSpeciesMaxwellianF 1 x v) volume := by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simpa [twoSpeciesMaxwellianF, hne] using h0_shift.const_mul (2 + Real.cos x)
  have hint_v0 : Integrable (fun v ↦ v * twoSpeciesMaxwellianF 0 x v) volume := by
    have hmul : (fun v : ℝ ↦ v * twoSpeciesMaxwellianF 0 x v) =
        fun v ↦ (2 + Real.cos x) * (v * Real.exp (-v ^ 2)) := by
      ext v; simp [twoSpeciesMaxwellianF]; ring
    rw [hmul]; exact hint1.const_mul (2 + Real.cos x)
  have hint_v1 : Integrable (fun v ↦ v * twoSpeciesMaxwellianF 1 x v) volume := by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    have hmul : (fun v : ℝ ↦ v * twoSpeciesMaxwellianF 1 x v) =
        fun v ↦ (2 + Real.cos x) * (v * Real.exp (-(v - 1) ^ 2)) := by
      ext v; simp [twoSpeciesMaxwellianF, hne]; ring
    rw [hmul]; exact h1_shift.const_mul (2 + Real.cos x)
  have hint_v20 : Integrable (fun v ↦ v ^ 2 * twoSpeciesMaxwellianF 0 x v) volume := by
    have hmul : (fun v : ℝ ↦ v ^ 2 * twoSpeciesMaxwellianF 0 x v) =
        fun v ↦ (2 + Real.cos x) * (v ^ 2 * Real.exp (-v ^ 2)) := by
      ext v; simp [twoSpeciesMaxwellianF]; ring
    rw [hmul]; exact hint2.const_mul (2 + Real.cos x)
  have hint_v21 : Integrable (fun v ↦ v ^ 2 * twoSpeciesMaxwellianF 1 x v) volume := by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    have hmul : (fun v : ℝ ↦ v ^ 2 * twoSpeciesMaxwellianF 1 x v) =
        fun v ↦ (2 + Real.cos x) * (v ^ 2 * Real.exp (-(v - 1) ^ 2)) := by
      ext v; simp [twoSpeciesMaxwellianF, hne]; ring
    rw [hmul]; exact h2_shift.const_mul (2 + Real.cos x)
  exact ⟨hval_s0, hval_s1, hval_v0, hval_v1, hint_f0, hint_f1, hint_v0, hint_v1, hint_v20,
    hint_v21⟩

/-- Concrete non-vacuity and non-trivial oscillation witness for `twoSpeciesWitnessState` at
`x = 0`: positive plasma frequency `ω(0) = \sqrt{9\sqrt{\pi}/2}`, nonzero initial current
`J_0(0) = -3\sqrt{\pi}`, nonzero field `E_0(0) = 1`, exact Problem B PDE solution, and exact
pointwise energy conservation. -/
theorem twoSpeciesWitness_nontrivial_problemB (dt : ℝ) :
    let q := twoSpeciesCharges
    let m := twoSpeciesMasses
    let f0 := twoSpeciesMaxwellianF
    let E₀ := twoSpeciesInitE
    let ω₀ := plasmaFreq q m (fun s y ↦ ∫ v : ℝ, f0 s y v) 0
    let J₀ := ∑ s, q s * ∫ v : ℝ, v * f0 s 0 v
    0 < ω₀ ∧ ω₀ ^ 2 = (9 / 2 : ℝ) * √Real.pi ∧ J₀ = -3 * √Real.pi ∧ E₀ 0 = 1 ∧
      IsProblemBSol q m
        (fun s t x v ↦ problemBCharSol (q s) (m s) (f0 s)
          (hoEStar (plasmaFreq q m (fun s' y ↦ ∫ v' : ℝ, f0 s' y v') x) (E₀ x)
            (∑ s', q s' * ∫ v' : ℝ, v' * f0 s' x v') t) t x v)
        (fun t x ↦ hoEUpdate (plasmaFreq q m (fun s' y ↦ ∫ v' : ℝ, f0 s' y v') x) (E₀ x)
          (∑ s', q s' * ∫ v' : ℝ, v' * f0 s' x v') t) ∧
      ((stepProblemB q m dt twoSpeciesWitnessState).E 0 ^ 2 / 2 +
          ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * (stepProblemB q m dt twoSpeciesWitnessState).f s 0 v =
        E₀ 0 ^ 2 / 2 + ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f0 s 0 v) := by
  intro q m f0 E₀ ω₀ J₀
  have hm : ∀ s : Fin 2, 0 < m s := fun s ↦ by
    fin_cases s <;> simp [m, twoSpeciesMasses]
  have hnn : ∀ s x v, 0 ≤ f0 s x v := fun s x v ↦ by
    have hcos : 0 ≤ 2 + Real.cos x := by linarith [Real.neg_one_le_cos x]
    by_cases hs : s = 0
    · simp only [f0, twoSpeciesMaxwellianF, hs, ↓reduceIte]
      exact mul_nonneg hcos (Real.exp_pos _).le
    · simp only [f0, twoSpeciesMaxwellianF, hs, ↓reduceIte]
      exact mul_nonneg hcos (Real.exp_pos _).le
  have hdiff : ∀ s x, Differentiable ℝ (fun v ↦ f0 s x v) := fun s x ↦ by
    by_cases hs : s = 0
    · simp only [f0, twoSpeciesMaxwellianF, hs, ↓reduceIte]; fun_prop
    · simp only [f0, twoSpeciesMaxwellianF, hs, ↓reduceIte]; fun_prop
  have hi0 := twoSpecies_integrals 0
  have hωsq : ω₀ ^ 2 = (9 / 2 : ℝ) * √Real.pi := by
    have hsq := plasmaFreq_sq (q := q) (m := m) (ρ := fun s y ↦ ∫ v : ℝ, f0 s y v) (x := 0)
      hm (fun s ↦ integral_nonneg fun v ↦ hnn s 0 v)
    change ω₀ ^ 2 = ∑ s, (q s ^ 2 / m s) * ∫ v : ℝ, f0 s 0 v at hsq
    rw [hsq, Fin.sum_univ_two]
    simp only [q, m, twoSpeciesCharges, twoSpeciesMasses, Matrix.cons_val_zero,
      Matrix.cons_val_one, f0, hi0.1, hi0.2.1, Real.cos_zero]
    ring
  have hωpos : 0 < ω₀ := by
    have hsq_pos : 0 < ω₀ ^ 2 := by rw [hωsq]; positivity
    exact Real.sqrt_pos.mpr (by
      have hsq := plasmaFreq_sq (q := q) (m := m) (ρ := fun s y ↦ ∫ v : ℝ, f0 s y v) (x := 0)
        hm (fun s ↦ integral_nonneg fun v ↦ hnn s 0 v)
      change ω₀ ^ 2 = ∑ s, (q s ^ 2 / m s) * ∫ v : ℝ, f0 s 0 v at hsq
      linarith)
  have hJ0_eq : J₀ = -3 * √Real.pi := by
    dsimp [J₀]
    rw [Fin.sum_univ_two]
    simp only [q, twoSpeciesCharges, Matrix.cons_val_zero, Matrix.cons_val_one,
      f0, hi0.2.2.1, hi0.2.2.2.1, Real.cos_zero]
    ring
  have hE0_eq : E₀ 0 = 1 := by simp [E₀, twoSpeciesInitE]
  have hBsol : IsProblemBSol q m
      (fun s t x v ↦ problemBCharSol (q s) (m s) (f0 s)
        (hoEStar (plasmaFreq q m (fun s' y ↦ ∫ v' : ℝ, f0 s' y v') x) (E₀ x)
          (∑ s', q s' * ∫ v' : ℝ, v' * f0 s' x v') t) t x v)
      (fun t x ↦ hoEUpdate (plasmaFreq q m (fun s' y ↦ ∫ v' : ℝ, f0 s' y v') x) (E₀ x)
        (∑ s', q s' * ∫ v' : ℝ, v' * f0 s' x v') t) := by
    simpa only [sub_zero] using isProblemBSol_charSol q m f0 E₀ 0 hm hnn hdiff
      (fun s x ↦ by fin_cases s <;> [exact (twoSpecies_integrals x).2.2.2.2.1;
        exact (twoSpecies_integrals x).2.2.2.2.2.1])
      (fun s x ↦ by fin_cases s <;> [exact (twoSpecies_integrals x).2.2.2.2.2.2.1;
        exact (twoSpecies_integrals x).2.2.2.2.2.2.2.1])
  have hcons := (problemBCharSol_energy_conservation q m f0 (E₀ 0) dt 0 hm
    (fun s ↦ integral_nonneg fun v ↦ hnn s 0 v)
    (fun s ↦ by fin_cases s <;> [exact hi0.2.2.2.2.1; exact hi0.2.2.2.2.2.1])
    (fun s ↦ by fin_cases s <;> [exact hi0.2.2.2.2.2.2.1; exact hi0.2.2.2.2.2.2.2.1])
    (fun s ↦ by fin_cases s <;> [exact hi0.2.2.2.2.2.2.2.2.1;
      exact hi0.2.2.2.2.2.2.2.2.2])).2
  refine ⟨hωpos, hωsq, hJ0_eq, hE0_eq, hBsol, ?_⟩
  simpa [stepProblemB, twoSpeciesWitnessState, f0, E₀, q, m] using hcons

/-- Concrete conservation witness for `strangStep` and `rkn4Step` applied to
`twoSpeciesWitnessState` on `[0, 2π]` over any time step `dt`. -/
theorem twoSpeciesWitness_strang_rkn4_conserves (dt : ℝ) :
    ((∀ s, speciesMass 0 (2 * Real.pi)
        (strangStep twoSpeciesCharges twoSpeciesMasses dt twoSpeciesWitnessState) s =
        speciesMass 0 (2 * Real.pi) twoSpeciesWitnessState s) ∧
      totalEnergy twoSpeciesMasses 0 (2 * Real.pi)
        (strangStep twoSpeciesCharges twoSpeciesMasses dt twoSpeciesWitnessState) =
        totalEnergy twoSpeciesMasses 0 (2 * Real.pi) twoSpeciesWitnessState) ∧
    ((∀ s, speciesMass 0 (2 * Real.pi)
        (rkn4Step twoSpeciesCharges twoSpeciesMasses dt twoSpeciesWitnessState) s =
        speciesMass 0 (2 * Real.pi) twoSpeciesWitnessState s) ∧
      totalEnergy twoSpeciesMasses 0 (2 * Real.pi)
        (rkn4Step twoSpeciesCharges twoSpeciesMasses dt twoSpeciesWitnessState) =
        totalEnergy twoSpeciesMasses 0 (2 * Real.pi) twoSpeciesWitnessState) := by
  have hx : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hm : ∀ s : Fin 2, 0 < twoSpeciesMasses s := fun s ↦ by
    fin_cases s <;> simp [twoSpeciesMasses]
  have hf_nn : ∀ s x v, 0 ≤ twoSpeciesWitnessState.f s x v := fun s x v ↦ by
    have hcos : 0 ≤ 2 + Real.cos x := by linarith [Real.neg_one_le_cos x]
    change 0 ≤ twoSpeciesMaxwellianF s x v
    by_cases hs : s = 0
    · simp only [twoSpeciesMaxwellianF, hs, ↓reduceIte]
      exact mul_nonneg hcos (Real.exp_pos _).le
    · simp only [twoSpeciesMaxwellianF, hs, ↓reduceIte]
      exact mul_nonneg hcos (Real.exp_pos _).le
  have hper_f : ∀ s v, Function.Periodic (fun x ↦ twoSpeciesWitnessState.f s x v)
      (2 * Real.pi - 0) := fun s v x ↦ by
    simp only [sub_zero, twoSpeciesWitnessState, twoSpeciesMaxwellianF]
    by_cases hs : s = 0 <;> simp [hs, Real.cos_add_two_pi]
  have hper_E : Function.Periodic twoSpeciesWitnessState.E (2 * Real.pi - 0) := fun x ↦ by
    simp only [sub_zero, twoSpeciesWitnessState, twoSpeciesInitE, Real.cos_add_two_pi]
  have hcont_f : ∀ s : Fin 2, Continuous (fun p : ℝ × ℝ ↦ twoSpeciesWitnessState.f s p.1 p.2) :=
    fun s ↦ by
      fin_cases s
      · change Continuous fun p : ℝ × ℝ ↦ (2 + Real.cos p.1) * Real.exp (-p.2 ^ 2); fun_prop
      · change Continuous fun p : ℝ × ℝ ↦ (2 + Real.cos p.1) * Real.exp (-(p.2 - 1) ^ 2)
        fun_prop
  have hcont_E : Continuous twoSpeciesWitnessState.E := by
    change Continuous fun x : ℝ ↦ Real.cos x; fun_prop
  have hexp_decay : ∀ u : ℝ, Real.exp (-u ^ 2) ≤ 4 / (1 + u ^ 2) ^ 2 := fun u ↦ by
    have h1 : 1 + u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
      simpa only [add_comm] using Real.add_one_le_exp (u ^ 2 / 2)
    have h2 : (1 + u ^ 2 / 2) ^ 2 ≤ Real.exp (u ^ 2) := by
      calc (1 + u ^ 2 / 2) ^ 2 ≤ (Real.exp (u ^ 2 / 2)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = Real.exp (2 * (u ^ 2 / 2)) := (Real.exp_nat_mul (u ^ 2 / 2) 2).symm
        _ = Real.exp (u ^ 2) := by ring_nf
    have h3 : (1 + u ^ 2) ^ 2 ≤ 4 * Real.exp (u ^ 2) := by
      calc (1 + u ^ 2) ^ 2 ≤ (2 * (1 + u ^ 2 / 2)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = 4 * (1 + u ^ 2 / 2) ^ 2 := by ring
        _ ≤ 4 * Real.exp (u ^ 2) := by linarith
    rw [le_div_iff₀ (by positivity), Real.exp_neg, mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos (u ^ 2))).mpr (by linarith)
  have hdecay : ∀ s : Fin 2, ∃ C : ℝ, ∀ x v,
      |twoSpeciesWitnessState.f s x v| ≤ C / (1 + v ^ 2) ^ 2 := fun s ↦ by
    refine ⟨192, fun x v ↦ ?_⟩
    have hcos_pos : 0 ≤ 2 + Real.cos x := by linarith [Real.neg_one_le_cos x]
    have hcos_le : 2 + Real.cos x ≤ 3 := by linarith [Real.cos_le_one x]
    fin_cases s
    · change |twoSpeciesMaxwellianF 0 x v| ≤ 192 / (1 + v ^ 2) ^ 2
      simp only [twoSpeciesMaxwellianF, ↓reduceIte,
        abs_of_nonneg (mul_nonneg hcos_pos (Real.exp_pos _).le)]
      have h1 : (2 + Real.cos x) * Real.exp (-v ^ 2) ≤ 3 * (4 / (1 + v ^ 2) ^ 2) :=
        mul_le_mul hcos_le (hexp_decay v) (Real.exp_pos _).le (by norm_num)
      refine h1.trans ?_
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · change |twoSpeciesMaxwellianF 1 x v| ≤ 192 / (1 + v ^ 2) ^ 2
      simp only [twoSpeciesMaxwellianF, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        abs_of_nonneg (mul_nonneg hcos_pos (Real.exp_pos _).le)]
      have hshift : 1 + v ^ 2 ≤ 4 * (1 + (v - 1) ^ 2) := by
        nlinarith [sq_nonneg (v - 2), sq_nonneg (v - 1)]
      have hsq : (1 + v ^ 2) ^ 2 ≤ 16 * (1 + (v - 1) ^ 2) ^ 2 := by
        calc (1 + v ^ 2) ^ 2 ≤ (4 * (1 + (v - 1) ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hshift 2
          _ = 16 * (1 + (v - 1) ^ 2) ^ 2 := by ring
      have hexp1 : Real.exp (-(v - 1) ^ 2) ≤ 64 / (1 + v ^ 2) ^ 2 := by
        have hstep := hexp_decay (v - 1)
        rw [le_div_iff₀ (by positivity)] at hstep ⊢
        calc Real.exp (-(v - 1) ^ 2) * (1 + v ^ 2) ^ 2
            = (1 + v ^ 2) ^ 2 * Real.exp (-(v - 1) ^ 2) := by ring
          _ ≤ 16 * (1 + (v - 1) ^ 2) ^ 2 * Real.exp (-(v - 1) ^ 2) :=
              mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
          _ = 16 * (Real.exp (-(v - 1) ^ 2) * (1 + (v - 1) ^ 2) ^ 2) := by ring
          _ ≤ 16 * 4 := by linarith
          _ = 64 := by norm_num
      have h1 : (2 + Real.cos x) * Real.exp (-(v - 1) ^ 2) ≤ 3 * (64 / (1 + v ^ 2) ^ 2) :=
        mul_le_mul hcos_le hexp1 (Real.exp_pos _).le (by norm_num)
      refine h1.trans ?_
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact ⟨strangStep_conserves_mass_energy twoSpeciesCharges twoSpeciesMasses 0 (2 * Real.pi) dt
      twoSpeciesWitnessState hx hm hf_nn hper_f hper_E hcont_f hcont_E hdecay,
    rkn4Step_conserves_mass_energy twoSpeciesCharges twoSpeciesMasses 0 (2 * Real.pi) dt
      twoSpeciesWitnessState hx hm hf_nn hper_f hper_E hcont_f hcont_E hdecay⟩

end TwoSpeciesWitness

end Papers.arxiv_2609_32206

end
