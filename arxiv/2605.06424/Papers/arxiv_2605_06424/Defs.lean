module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cocconi, Henry Alston, Thibault
   Bertrand, "Finite-Time Optimal Control by Noisy Traps", arXiv:2605.06424 (v1),
   https://arxiv.org/abs/2605.06424v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Noisy Harmonic Trap Control: Core Definitions and Work Functionals

This module formalizes the foundational objects and setup of `arXiv:2605.06424v1`
("Finite-Time Optimal Control by Noisy Traps" by Luca Cocconi, Henry Alston, and
Thibault Bertrand):

1. Continuous-time Markov chain stiffness controllers with master-equation rate matrix `M`
   (`Mᵀ.IsMarkovGenerator`), stationary distributions `π`, detailed balance versus stationary
   probability currents, and stationary stiffness mean `meanStiffness` and variance
   `stiffnessVar`, together with the two-state intermittent trap `intermittentRateMatrix` and a
   three-state cyclic Markov stiffness chain sustaining nonzero stationary probability currents.
2. Overdamped Langevin positional thermal-noise moments `probeMean` and `probeSecondMoment`,
   the moment ODE predicate `SolvesTransportMomentODEs`, and the mild trajectory formula
   `langevinMildProcess`.
3. The joint Fokker-Planck operator `transportJointFPOp`, mode-conditioned and joint expectation
   functionals, pathwise stochastic work `pathwiseTransportWork`, and joint mean work
   `meanTransportWork`.

## Main declarations

* `Papers.arxiv_2605_06424.IsMasterRateMatrix`
* `Papers.arxiv_2605_06424.IsStationaryDist`
* `Papers.arxiv_2605_06424.IsDetailedBalanced`
* `Papers.arxiv_2605_06424.stationaryProbCurrent`
* `Papers.arxiv_2605_06424.meanStiffness`
* `Papers.arxiv_2605_06424.stiffnessVar`
* `Papers.arxiv_2605_06424.intermittentStiffness`
* `Papers.arxiv_2605_06424.intermittentRateMatrix`
* `Papers.arxiv_2605_06424.probeMean`
* `Papers.arxiv_2605_06424.probeSecondMoment`
* `Papers.arxiv_2605_06424.SolvesTransportMomentODEs`
* `Papers.arxiv_2605_06424.langevinMildProcess`
* `Papers.arxiv_2605_06424.transportJointFPOp`
* `Papers.arxiv_2605_06424.pathwiseTransportWork`
* `Papers.arxiv_2605_06424.meanTransportWork`

## Source correspondence

* `main_rework.tex` (`arXiv:2605.06424v1`), Section 1 (detailed
  balance violation and stationary probability currents, line 73) and Section 2
  (`\label{sec:transport}`, and intermittent trap definition at line 171).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2605_06424

open MeasureTheory Matrix BigOperators

/-! ### Continuous-time Markov stiffness controllers -/

section DetailedBalance

variable {ι : Type*}

/-- Detailed balance of a master-equation rate matrix `M` with respect to a distribution `π`:
`M i j * π j = M j i * π i` for every pair of states `i, j`. -/
def IsDetailedBalanced (M : Matrix ι ι ℝ) (π : ι → ℝ) : Prop :=
  ∀ i j, M i j * π j = M j i * π i

lemma isDetailedBalanced_def (M : Matrix ι ι ℝ) (π : ι → ℝ) :
    IsDetailedBalanced M π ↔ ∀ i j, M i j * π j = M j i * π i := by rfl

@[simp]
lemma isDetailedBalanced_iff {M : Matrix ι ι ℝ} {π : ι → ℝ} :
    IsDetailedBalanced M π ↔ ∀ i j, M i j * π j = M j i * π i := by rfl

/-- Stationary probability current from state `j` to state `i` under distribution `π`. -/
def stationaryProbCurrent (M : Matrix ι ι ℝ) (π : ι → ℝ) (i j : ι) : ℝ :=
  M i j * π j - M j i * π i

lemma stationaryProbCurrent_def (M : Matrix ι ι ℝ) (π : ι → ℝ) :
    stationaryProbCurrent M π = fun i j ↦ M i j * π j - M j i * π i := by rfl

@[simp]
lemma stationaryProbCurrent_apply (M : Matrix ι ι ℝ) (π : ι → ℝ) (i j : ι) :
    stationaryProbCurrent M π i j = M i j * π j - M j i * π i := by rfl

/-- Detailed balance holds if and only if all pairwise stationary probability currents vanish. -/
theorem isDetailedBalanced_iff_stationaryProbCurrent_eq_zero (M : Matrix ι ι ℝ) (π : ι → ℝ) :
    IsDetailedBalanced M π ↔ ∀ i j, stationaryProbCurrent M π i j = 0 := by
  simp [IsDetailedBalanced, sub_eq_zero]

end DetailedBalance

section MarkovStiffness

variable {ι : Type*} [Fintype ι]

/-- A matrix `M` is a master-equation transition-rate matrix (column-sum-zero convention
`∂_t p_i = ∑_j M_{ij} p_j`) when its transpose `Mᵀ` is a canonical Markov generator:
off-diagonal entries are nonnegative and every column sums to zero. -/
def IsMasterRateMatrix (M : Matrix ι ι ℝ) : Prop :=
  Mᵀ.IsMarkovGenerator

lemma isMasterRateMatrix_def (M : Matrix ι ι ℝ) :
    IsMasterRateMatrix M ↔ Mᵀ.IsMarkovGenerator := by rfl

@[simp]
lemma isMasterRateMatrix_iff {M : Matrix ι ι ℝ} :
    IsMasterRateMatrix M ↔ Mᵀ.IsMarkovGenerator := by rfl

/-- Entrywise characterization of a master-equation transition-rate matrix: nonnegative
off-diagonal transition rates and zero column sums. -/
theorem isMasterRateMatrix_iff_entries (M : Matrix ι ι ℝ) :
    IsMasterRateMatrix M ↔ (∀ i j, i ≠ j → 0 ≤ M i j) ∧ ∀ j, ∑ i, M i j = 0 := by
  rw [IsMasterRateMatrix, Matrix.isMarkovGenerator_iff]
  constructor
  · rintro ⟨hMetz, hRow⟩
    refine ⟨fun i j hij ↦ hMetz j i hij.symm, fun j ↦ hRow j⟩
  · rintro ⟨hOff, hCol⟩
    refine ⟨fun i j hij ↦ hOff j i hij.symm, fun i ↦ hCol i⟩

theorem IsMasterRateMatrix.offDiag_nonneg {M : Matrix ι ι ℝ} (hM : IsMasterRateMatrix M)
    {i j : ι} (hij : i ≠ j) : 0 ≤ M i j :=
  ((isMasterRateMatrix_iff_entries M).mp hM).1 i j hij

theorem IsMasterRateMatrix.col_sum_eq_zero {M : Matrix ι ι ℝ} (hM : IsMasterRateMatrix M)
    (j : ι) : ∑ i, M i j = 0 :=
  ((isMasterRateMatrix_iff_entries M).mp hM).2 j

theorem IsMasterRateMatrix.diag_nonpos {M : Matrix ι ι ℝ} (hM : IsMasterRateMatrix M) (i : ι) :
    M i i ≤ 0 :=
  Matrix.IsMarkovGenerator.diag_nonpos hM i

/-- A vector `π` is a stationary probability distribution of the master-equation rate matrix `M`
when its entries are nonnegative, sum to `1`, and satisfy `M *ᵥ π = 0`. -/
def IsStationaryDist (M : Matrix ι ι ℝ) (π : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ M *ᵥ π = 0

lemma isStationaryDist_def (M : Matrix ι ι ℝ) (π : ι → ℝ) :
    IsStationaryDist M π ↔ (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ M *ᵥ π = 0 := by rfl

@[simp]
lemma isStationaryDist_iff {M : Matrix ι ι ℝ} {π : ι → ℝ} :
    IsStationaryDist M π ↔ (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ M *ᵥ π = 0 := by rfl

theorem IsStationaryDist.nonneg {M : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : IsStationaryDist M π)
    (i : ι) : 0 ≤ π i :=
  hπ.1 i

theorem IsStationaryDist.sum_eq_one {M : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : IsStationaryDist M π) :
    ∑ i, π i = 1 :=
  hπ.2.1

theorem IsStationaryDist.mulVec_eq_zero {M : Matrix ι ι ℝ} {π : ι → ℝ}
    (hπ : IsStationaryDist M π) : M *ᵥ π = 0 :=
  hπ.2.2

theorem IsStationaryDist.sum_mul_eq_zero {M : Matrix ι ι ℝ} {π : ι → ℝ}
    (hπ : IsStationaryDist M π) (i : ι) : ∑ j, M i j * π j = 0 := by
  have h := congr_fun hπ.2.2 i
  simpa [Matrix.mulVec, dotProduct] using h

/-- Any probability vector satisfying detailed balance with respect to a master-equation rate
matrix `M` is automatically a stationary distribution of `M`. -/
theorem isStationaryDist_of_isDetailedBalanced {M : Matrix ι ι ℝ} {π : ι → ℝ}
    (hM : IsMasterRateMatrix M) (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1)
    (hdb : IsDetailedBalanced M π) : IsStationaryDist M π := by
  refine ⟨hπ_nn, hπ_sum, ?_⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  calc
    ∑ j, M i j * π j = ∑ j, M j i * π i := Finset.sum_congr rfl fun j _ ↦ hdb i j
    _ = (∑ j, M j i) * π i := by rw [Finset.sum_mul]
    _ = 0 := by rw [hM.col_sum_eq_zero i, zero_mul]

/-- Stationary mean stiffness `k̄ = ∑_i k_i π_i` of the fluctuating trap. -/
def meanStiffness (k π : ι → ℝ) : ℝ :=
  ∑ i, k i * π i

lemma meanStiffness_def (k π : ι → ℝ) :
    meanStiffness k π = ∑ i, k i * π i := by rfl

@[simp]
lemma meanStiffness_const (c : ℝ) {π : ι → ℝ} (hπ : ∑ i, π i = 1) :
    meanStiffness (fun _ ↦ c) π = c := by
  simp [meanStiffness, ← Finset.mul_sum, hπ]

/-- Stationary stiffness variance `σ_k² = ∑_i (k_i - k̄)² π_i` of the fluctuating trap. -/
def stiffnessVar (k π : ι → ℝ) : ℝ :=
  ∑ i, (k i - meanStiffness k π) ^ 2 * π i

lemma stiffnessVar_def (k π : ι → ℝ) :
    stiffnessVar k π = ∑ i, (k i - meanStiffness k π) ^ 2 * π i := by rfl

/-- The stationary stiffness variance is nonnegative whenever `π` has nonnegative weights. -/
theorem stiffnessVar_nonneg (k : ι → ℝ) {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) :
    0 ≤ stiffnessVar k π :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hπ i)

/-- Standard second-moment decomposition `σ_k² = ∑_i k_i² π_i - k̄²` for a normalized
distribution `∑_i π_i = 1`. -/
theorem stiffnessVar_eq_sum_sq_sub (k : ι → ℝ) {π : ι → ℝ} (hπ : ∑ i, π i = 1) :
    stiffnessVar k π = (∑ i, k i ^ 2 * π i) - meanStiffness k π ^ 2 := by
  have h1 : ∑ i, (k i - meanStiffness k π) ^ 2 * π i =
      (∑ i, k i ^ 2 * π i) - 2 * meanStiffness k π * (∑ i, k i * π i) +
        meanStiffness k π ^ 2 * (∑ i, π i) := by
    calc
      ∑ i, (k i - meanStiffness k π) ^ 2 * π i
          = ∑ i, (k i ^ 2 * π i - 2 * meanStiffness k π * (k i * π i) +
              meanStiffness k π ^ 2 * π i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = (∑ i, k i ^ 2 * π i) - 2 * meanStiffness k π * (∑ i, k i * π i) +
            meanStiffness k π ^ 2 * (∑ i, π i) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [stiffnessVar_def, h1, hπ]
  have hm : ∑ i, k i * π i = meanStiffness k π := rfl
  rw [hm]
  ring

/-- When the mean stiffness vanishes (`k̄ = 0`), `σ_k² = ∑_i k_i² π_i`. -/
theorem stiffnessVar_of_meanStiffness_eq_zero {k π : ι → ℝ} (h0 : meanStiffness k π = 0) :
    stiffnessVar k π = ∑ i, k i ^ 2 * π i := by
  simp [stiffnessVar_def, h0]

/-- Covariance identity `∑_i k_i (k_i - k̄) π_i = σ_k²` used in multiscale averaging. -/
theorem sum_mul_sub_meanStiffness_eq_stiffnessVar (k : ι → ℝ) {π : ι → ℝ}
    (hπ : ∑ i, π i = 1) :
    ∑ i, k i * (k i - meanStiffness k π) * π i = stiffnessVar k π := by
  rw [stiffnessVar_eq_sum_sq_sub k hπ]
  have hm : ∑ i, k i * π i = meanStiffness k π := rfl
  calc
    ∑ i, k i * (k i - meanStiffness k π) * π i
        = ∑ i, (k i ^ 2 * π i - meanStiffness k π * (k i * π i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = (∑ i, k i ^ 2 * π i) - meanStiffness k π * (∑ i, k i * π i) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ i, k i ^ 2 * π i) - meanStiffness k π ^ 2 := by
          rw [hm]
          ring

end MarkovStiffness

/-! ### Two-state intermittent trap and non-equilibrium 3-state current witness -/

/-- Stiffness vector `![0, κ]` of an intermittent harmonic trap switching between "off" (`0`)
and "on" (`κ`) states. -/
def intermittentStiffness (κ : ℝ) : Fin 2 → ℝ :=
  ![0, κ]

lemma intermittentStiffness_def (κ : ℝ) :
    intermittentStiffness κ = ![0, κ] := by rfl

@[simp]
lemma intermittentStiffness_zero (κ : ℝ) :
    intermittentStiffness κ 0 = 0 := by rfl

@[simp]
lemma intermittentStiffness_one (κ : ℝ) :
    intermittentStiffness κ 1 = κ := by rfl

/-- Master-equation transition-rate matrix of a two-state intermittent trap switching from
"off" (`0`) to "on" (`1`) at rate `rOn` and from "on" (`1`) to "off" (`0`) at rate `rOff`. -/
def intermittentRateMatrix (rOff rOn : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -rOn
    | 0, 1 => rOff
    | 1, 0 => rOn
    | 1, 1 => -rOff

lemma intermittentRateMatrix_def (rOff rOn : ℝ) :
    intermittentRateMatrix rOff rOn =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => -rOn
        | 0, 1 => rOff
        | 1, 0 => rOn
        | 1, 1 => -rOff := by rfl

@[simp]
lemma intermittentRateMatrix_zero_zero (rOff rOn : ℝ) :
    intermittentRateMatrix rOff rOn 0 0 = -rOn := by rfl

@[simp]
lemma intermittentRateMatrix_zero_one (rOff rOn : ℝ) :
    intermittentRateMatrix rOff rOn 0 1 = rOff := by rfl

@[simp]
lemma intermittentRateMatrix_one_zero (rOff rOn : ℝ) :
    intermittentRateMatrix rOff rOn 1 0 = rOn := by rfl

@[simp]
lemma intermittentRateMatrix_one_one (rOff rOn : ℝ) :
    intermittentRateMatrix rOff rOn 1 1 = -rOff := by rfl

/-- Under symmetric switching `rOff = rOn = r`, the intermittent rate matrix is `r` times the
canonical two-state flip generator `Matrix.flipGeneratorFinTwo`. -/
theorem intermittentRateMatrix_symm_eq_smul_flipGenerator (r : ℝ) :
    intermittentRateMatrix r r = r • Matrix.flipGeneratorFinTwo := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.flipGeneratorFinTwo_apply]

/-- `intermittentRateMatrix rOff rOn` is a valid master-equation rate matrix whenever
`0 ≤ rOff` and `0 ≤ rOn`. -/
theorem isMasterRateMatrix_intermittentRateMatrix {rOff rOn : ℝ} (hOff : 0 ≤ rOff)
    (hOn : 0 ≤ rOn) : IsMasterRateMatrix (intermittentRateMatrix rOff rOn) := by
  rw [isMasterRateMatrix_iff_entries]
  refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa using hOff
    · simpa using hOn
    · exact absurd rfl hij
  · fin_cases j <;> simp [Fin.sum_univ_two]

/-- Uniform stationary distribution `(1/2, 1/2)` of the symmetric intermittent trap. -/
noncomputable def uniformDistFinTwo : Fin 2 → ℝ :=
  fun _ ↦ (1 / 2 : ℝ)

lemma uniformDistFinTwo_def :
    uniformDistFinTwo = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by rfl

@[simp]
lemma uniformDistFinTwo_apply (i : Fin 2) :
    uniformDistFinTwo i = (1 / 2 : ℝ) := by rfl

/-- `(1/2, 1/2)` is a stationary distribution of `intermittentRateMatrix r r` for every `r`. -/
theorem isStationaryDist_intermittentRateMatrix_symm (r : ℝ) :
    IsStationaryDist (intermittentRateMatrix r r) uniformDistFinTwo := by
  refine ⟨fun _ ↦ by norm_num, by simp, ?_⟩
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
lemma meanStiffness_intermittent_symm (κ : ℝ) :
    meanStiffness (intermittentStiffness κ) uniformDistFinTwo = κ / 2 := by
  simp [meanStiffness_def, Fin.sum_univ_two]
  ring

@[simp]
lemma stiffnessVar_intermittent_symm (κ : ℝ) :
    stiffnessVar (intermittentStiffness κ) uniformDistFinTwo = κ ^ 2 / 4 := by
  simp [stiffnessVar_def, Fin.sum_univ_two]
  ring

/-- Concrete non-reversible 3-state cyclic Markov stiffness chain sustaining a nonzero
stationary probability current, witnessing detailed-balance violation on a finite stiffness
space. -/
theorem exists_nonDetailedBalanced_masterRateMatrix :
    ∃ (M : Matrix (Fin 3) (Fin 3) ℝ) (π : Fin 3 → ℝ),
      IsMasterRateMatrix M ∧ IsStationaryDist M π ∧ ¬ IsDetailedBalanced M π ∧
      stationaryProbCurrent M π 1 0 ≠ 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if i = j then -1 else if i = j + 1 then 1 else 0
  let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  refine ⟨M, π, ?_, ?_, ?_, ?_⟩
  · rw [isMasterRateMatrix_iff_entries]
    refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [M]
    · fin_cases j <;> simp [M, Fin.sum_univ_three]
  · refine ⟨fun _ ↦ by norm_num, by simp [π], ?_⟩
    ext i
    fin_cases i <;> simp [M, π, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro hdb
    have h10 := hdb 1 0
    simp [M, π] at h10
  · simp [M, π]

/-! ### Overdamped Langevin positional moments and mild trajectories -/

section LangevinDefs

variable {Ω : Type*}

/-- Mild (variation-of-constants) representation of the overdamped Langevin trajectory
`x'(t) = -k(t)(x(t) - λ(t)) + √(2D) η(t)` for a fixed continuous stiffness realization `k`,
protocol `λ`, initial position random variable `x₀`, and integrated thermal noise process `ξ`. -/
noncomputable def langevinMildProcess (k lam : ℝ → ℝ) (x₀ : Ω → ℝ) (ξ : ℝ → Ω → ℝ)
    (t : ℝ) (ω : Ω) : ℝ :=
  let A := fun τ ↦ ∫ s in (0 : ℝ)..τ, k s
  x₀ ω * Real.exp (-A t) +
    Real.exp (-A t) * (∫ s in (0 : ℝ)..t, k s * lam s * Real.exp (A s)) + ξ t ω

lemma langevinMildProcess_def (k lam : ℝ → ℝ) (x₀ : Ω → ℝ) (ξ : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    langevinMildProcess k lam x₀ ξ t ω =
      x₀ ω * Real.exp (-∫ s in (0 : ℝ)..t, k s) +
        Real.exp (-∫ s in (0 : ℝ)..t, k s) *
          (∫ s in (0 : ℝ)..t, k s * lam s * Real.exp (∫ r in (0 : ℝ)..s, k r)) + ξ t ω := by
  rfl

@[simp]
lemma langevinMildProcess_zero (k lam : ℝ → ℝ) (x₀ : Ω → ℝ) {ξ : ℝ → Ω → ℝ}
    (hξ0 : ∀ ω, ξ 0 ω = 0) (ω : Ω) :
    langevinMildProcess k lam x₀ ξ 0 ω = x₀ ω := by
  simp [langevinMildProcess, hξ0 ω]

variable [MeasurableSpace Ω]

/-- Thermal-noise mean position `u(t) = 𝔼_η[x(t)]` on `(Ω, μ)`. -/
noncomputable def probeMean (μ : Measure Ω) (x : ℝ → Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, x t ω ∂μ

lemma probeMean_def (μ : Measure Ω) (x : ℝ → Ω → ℝ) :
    probeMean μ x = fun t ↦ ∫ ω, x t ω ∂μ := by rfl

@[simp]
lemma probeMean_apply (μ : Measure Ω) (x : ℝ → Ω → ℝ) (t : ℝ) :
    probeMean μ x t = ∫ ω, x t ω ∂μ := by rfl

/-- Thermal-noise second positional moment `w(t) = 𝔼_η[x(t)²]` on `(Ω, μ)`. -/
noncomputable def probeSecondMoment (μ : Measure Ω) (x : ℝ → Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, (x t ω) ^ 2 ∂μ

lemma probeSecondMoment_def (μ : Measure Ω) (x : ℝ → Ω → ℝ) :
    probeSecondMoment μ x = fun t ↦ ∫ ω, (x t ω) ^ 2 ∂μ := by rfl

@[simp]
lemma probeSecondMoment_apply (μ : Measure Ω) (x : ℝ → Ω → ℝ) (t : ℝ) :
    probeSecondMoment μ x t = ∫ ω, (x t ω) ^ 2 ∂μ := by rfl

end LangevinDefs

/-- Predicate expressing that `(u, w)` solves the coupled first- and second-moment ODEs
`u'(t) = -k(t) (u(t) - λ(t))` and `w'(t) = -2 k(t) (w(t) - λ(t) u(t)) + 2 D` on a time domain
`s`. -/
def SolvesTransportMomentODEs (k lam : ℝ → ℝ) (D : ℝ) (u w : ℝ → ℝ) (s : Set ℝ) : Prop :=
  (∀ t ∈ s, HasDerivAt u (-k t * (u t - lam t)) t) ∧
    (∀ t ∈ s, HasDerivAt w (-2 * k t * (w t - lam t * u t) + 2 * D) t)

lemma solvesTransportMomentODEs_def (k lam : ℝ → ℝ) (D : ℝ) (u w : ℝ → ℝ) (s : Set ℝ) :
    SolvesTransportMomentODEs k lam D u w s ↔
      (∀ t ∈ s, HasDerivAt u (-k t * (u t - lam t)) t) ∧
        (∀ t ∈ s, HasDerivAt w (-2 * k t * (w t - lam t * u t) + 2 * D) t) := by rfl

@[simp]
lemma solvesTransportMomentODEs_iff {k lam : ℝ → ℝ} {D : ℝ} {u w : ℝ → ℝ} {s : Set ℝ} :
    SolvesTransportMomentODEs k lam D u w s ↔
      (∀ t ∈ s, HasDerivAt u (-k t * (u t - lam t)) t) ∧
        (∀ t ∈ s, HasDerivAt w (-2 * k t * (w t - lam t * u t) + 2 * D) t) := by rfl

/-! ### Joint Fokker-Planck operator and stochastic work functionals -/

/-- Drift part `-∂_u[-k_i(u - λ) P_i] - ∂_w[2 k_i (λ u - w) P_i + 2 D P_i]` of the joint
Fokker-Planck operator in `(u, w)` coordinates for stiffness mode `k_i`. -/
noncomputable def transportMomentDriftFPOp (ki D lam : ℝ) (Pi : ℝ × ℝ → ℝ)
    (uw : ℝ × ℝ) : ℝ :=
  -deriv (fun u ↦ -ki * (u - lam) * Pi (u, uw.2)) uw.1 -
    deriv (fun w ↦ (2 * ki * (lam * uw.1 - w) + 2 * D) * Pi (uw.1, w)) uw.2

lemma transportMomentDriftFPOp_def (ki D lam : ℝ) (Pi : ℝ × ℝ → ℝ) (uw : ℝ × ℝ) :
    transportMomentDriftFPOp ki D lam Pi uw =
      -deriv (fun u ↦ -ki * (u - lam) * Pi (u, uw.2)) uw.1 -
        deriv (fun w ↦ (2 * ki * (lam * uw.1 - w) + 2 * D) * Pi (uw.1, w)) uw.2 := by rfl

section ModeExpectation

variable {ι : Type*}

/-- Mode-conditioned expectation `⟨f(u, w)⟩_i = ∫ du dw f(u, w) P_i(u, w)` on `ℝ × ℝ`. -/
noncomputable def modeExpectation (P : ι → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) (i : ι) : ℝ :=
  ∫ uw, f uw * P i uw

lemma modeExpectation_def (P : ι → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) (i : ι) :
    modeExpectation P f i = ∫ uw, f uw * P i uw := by rfl

@[simp]
lemma modeExpectation_apply (P : ι → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) (i : ι) :
    modeExpectation P f i = ∫ uw, f uw * P i uw := by rfl

end ModeExpectation

section WorkFunctionals

variable {ι : Type*} [Fintype ι]

/-- Full joint Fokker-Planck right-hand side for the `(u, w, k_i)` density `P_i(u, w, t)`
with master-equation transition-rate matrix `M`. -/
noncomputable def transportJointFPOp (M : Matrix ι ι ℝ) (k : ι → ℝ) (D lam : ℝ)
    (P : ι → ℝ × ℝ → ℝ) (i : ι) (uw : ℝ × ℝ) : ℝ :=
  transportMomentDriftFPOp (k i) D lam (P i) uw + ∑ j, M i j * P j uw

lemma transportJointFPOp_def (M : Matrix ι ι ℝ) (k : ι → ℝ) (D lam : ℝ)
    (P : ι → ℝ × ℝ → ℝ) (i : ι) (uw : ℝ × ℝ) :
    transportJointFPOp M k D lam P i uw =
      transportMomentDriftFPOp (k i) D lam (P i) uw + ∑ j, M i j * P j uw := by rfl

/-- Full joint expectation `⟨f(u, w)⟩ = ∑_i ⟨f(u, w)⟩_i`. -/
noncomputable def jointExpectation (P : ι → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∑ i, modeExpectation P f i

lemma jointExpectation_def (P : ι → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) :
    jointExpectation P f = ∑ i, modeExpectation P f i := by rfl

@[simp]
lemma jointExpectation_apply (P : ι → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) :
    jointExpectation P f = ∑ i, modeExpectation P f i := by rfl

/-- Stiffness-weighted joint expectation `⟨k f(u, w)⟩ = ∑_i ∫ du dw k_i f(u, w) P_i(u, w)`. -/
noncomputable def stiffnessWeightedExpectation (k : ι → ℝ) (P : ι → ℝ × ℝ → ℝ)
    (f : ℝ × ℝ → ℝ) : ℝ :=
  ∑ i, ∫ uw, k i * f uw * P i uw

lemma stiffnessWeightedExpectation_def (k : ι → ℝ) (P : ι → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) :
    stiffnessWeightedExpectation k P f = ∑ i, ∫ uw, k i * f uw * P i uw := by rfl

/-- Jump-rate expectation `⟨k̇ f(u, w)⟩ = ∑_{i,j} ∫ du dw f(u, w) (k_i - k_j) M_{ij} P_j(u, w)`
associated with stochastic stiffness transitions. -/
noncomputable def stiffnessRateExpectation (M : Matrix ι ι ℝ) (k : ι → ℝ)
    (P : ι → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∑ i, ∑ j, ∫ uw, f uw * (k i - k j) * M i j * P j uw

lemma stiffnessRateExpectation_def (M : Matrix ι ι ℝ) (k : ι → ℝ)
    (P : ι → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) :
    stiffnessRateExpectation M k P f =
      ∑ i, ∑ j, ∫ uw, f uw * (k i - k j) * M i j * P j uw := by rfl

/-- For a master-equation rate matrix `M` (`∑_i M_{ij} = 0`), the `-k_j` jump term cancels
columnwise, simplifying `⟨k̇ f(u, w)⟩` to `∑_{i,j} k_i M_{ij} ⟨f⟩_j`. -/
theorem stiffnessRateExpectation_eq_sum_modeExpectation {M : Matrix ι ι ℝ}
    (hM : IsMasterRateMatrix M) (k : ι → ℝ) {P : ι → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} :
    stiffnessRateExpectation M k P f =
      ∑ i, ∑ j, k i * M i j * modeExpectation P f j := by
  rw [stiffnessRateExpectation_def]
  have hstep : ∀ i j, (∫ uw, f uw * (k i - k j) * M i j * P j uw) =
      (k i - k j) * M i j * modeExpectation P f j := by
    intro i j
    have heq : (fun uw ↦ f uw * (k i - k j) * M i j * P j uw) =
        fun uw ↦ ((k i - k j) * M i j) * (f uw * P j uw) := by
      ext uw
      ring
    rw [heq, integral_const_mul, modeExpectation_apply]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  trans ∑ j, ∑ i, k i * M i j * modeExpectation P f j
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : ∑ i, (k i - k j) * M i j * modeExpectation P f j =
        (∑ i, k i * M i j * modeExpectation P f j) -
          k j * (∑ i, M i j) * modeExpectation P f j := by
      calc
        ∑ i, (k i - k j) * M i j * modeExpectation P f j
            = ∑ i, (k i * M i j * modeExpectation P f j -
                k j * M i j * modeExpectation P f j) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
        _ = (∑ i, k i * M i j * modeExpectation P f j) -
              ∑ i, k j * M i j * modeExpectation P f j := by
              rw [Finset.sum_sub_distrib]
        _ = (∑ i, k i * M i j * modeExpectation P f j) -
              k j * (∑ i, M i j) * modeExpectation P f j := by
              congr 1
              calc
                ∑ i, k j * M i j * modeExpectation P f j
                    = ∑ i, (k j * modeExpectation P f j) * M i j := by
                      refine Finset.sum_congr rfl fun i _ ↦ ?_
                      ring
                _ = (k j * modeExpectation P f j) * ∑ i, M i j := (Finset.mul_sum ..).symm
                _ = k j * (∑ i, M i j) * modeExpectation P f j := by ring
    rw [hsub, hM.col_sum_eq_zero j]
    ring
  · exact Finset.sum_comm

/-- Full noise- and stiffness-averaged transport work `W̄[λ]` over `[0, T]` expressed in terms of
the joint density `P t`:
`∫_0^T [λ'(λ k̄ - ⟨k u⟩) + (λ² ⟨k̇⟩ + ⟨k̇ w⟩ - 2 λ ⟨k̇ u⟩)/2] dt`. -/
noncomputable def meanTransportWork (M : Matrix ι ι ℝ) (k π : ι → ℝ) (lam : ℝ → ℝ)
    (P : ℝ → ι → ℝ × ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    (deriv lam t * (lam t * meanStiffness k π -
        stiffnessWeightedExpectation k (P t) Prod.fst) +
      (lam t ^ 2 * stiffnessRateExpectation M k (P t) (fun _ ↦ 1) +
        stiffnessRateExpectation M k (P t) Prod.snd -
        2 * lam t * stiffnessRateExpectation M k (P t) Prod.fst) / 2)

lemma meanTransportWork_def (M : Matrix ι ι ℝ) (k π : ι → ℝ) (lam : ℝ → ℝ)
    (P : ℝ → ι → ℝ × ℝ → ℝ) (T : ℝ) :
    meanTransportWork M k π lam P T =
      ∫ t in (0 : ℝ)..T,
        (deriv lam t * (lam t * meanStiffness k π -
            stiffnessWeightedExpectation k (P t) Prod.fst) +
          (lam t ^ 2 * stiffnessRateExpectation M k (P t) (fun _ ↦ 1) +
            stiffnessRateExpectation M k (P t) Prod.snd -
            2 * lam t * stiffnessRateExpectation M k (P t) Prod.fst) / 2) := by rfl

end WorkFunctionals

/-- Pathwise stochastic control work performed on `[0, T]` by translating the trap center along
`lam` while the trap stiffness follows `k`:
`∫_0^T (λ'(t) k(t) (λ(t) - x(t)) + k'(t)/2 (λ(t) - x(t))²) dt`. -/
noncomputable def pathwiseTransportWork (lam k x : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    (deriv lam t * k t * (lam t - x t) + deriv k t / 2 * (lam t - x t) ^ 2)

lemma pathwiseTransportWork_def (lam k x : ℝ → ℝ) (T : ℝ) :
    pathwiseTransportWork lam k x T =
      ∫ t in (0 : ℝ)..T,
        (deriv lam t * k t * (lam t - x t) + deriv k t / 2 * (lam t - x t) ^ 2) := by rfl

/-- For a deterministic time-independent trap stiffness `k(t) ≡ k₀`, the controller-fluctuation
term `(k'/2)(λ - x)²` vanishes identically, recovering the standard deterministic-trap work
integral `∫_0^T k₀ λ'(t) (λ(t) - x(t)) dt`. -/
theorem pathwiseTransportWork_const_stiffness (lam : ℝ → ℝ) (k₀ : ℝ) (x : ℝ → ℝ) (T : ℝ) :
    pathwiseTransportWork lam (fun _ ↦ k₀) x T =
      ∫ t in (0 : ℝ)..T, deriv lam t * k₀ * (lam t - x t) := by
  simp [pathwiseTransportWork_def]

end Papers.arxiv_2605_06424
