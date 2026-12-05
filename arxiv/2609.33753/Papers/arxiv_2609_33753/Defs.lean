module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Yuan Shen, "Concurrent Coded
   Signal-Multiplexing Ranging for Half-Duplex Asynchronous Networks", arXiv:2609.33753 (v1),
   https://arxiv.org/abs/2609.33753. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.33753/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Concurrent Coded Signal-Multiplexing Network Ranging

This module defines the geometric ranging quantities, affine local clock model, binary
transmit--listen codewords, schedule matrices, three-stage protocol schedules, directional
observation counts, feasibility predicates, and optimal round-count quantities for
Concurrent Coded Signal-Multiplexing Network Ranging (CC-SM-NR) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.33753».pairwiseRange`: Euclidean inter-node distance `‖p₁ - p₂‖` in `ℝ²`.
* `Papers.«arxiv-2609.33753».timeOfFlight`: signal propagation delay `d / c`.
* `Papers.«arxiv-2609.33753».clockSkew` and `Papers.«arxiv-2609.33753».observedTimestamp`:
  affine clock skew `1 + e` and timestamp observation `k * t + θ + w`.
* `Papers.«arxiv-2609.33753».codewordSupportEquiv`: canonical bijection between binary length-`R`
  codewords `Fin R → Fin 2` and subsets `Finset (Fin R)`.
* `Papers.«arxiv-2609.33753».roundTransmitters` and `Papers.«arxiv-2609.33753».roundLoad`:
  active non-reference transmitters `𝒮_r` and count `K_r` in round `r`.
* `Papers.«arxiv-2609.33753».dirObsCount`: directional transmit--listen opportunity count
  `Γ_{n₁ → n₂}(X)`.
* `Papers.«arxiv-2609.33753».protocolSchedule` and
  `Papers.«arxiv-2609.33753».protocolDirObsCount`: full `(R + 2)`-round three-stage CC-SM-NR
  schedule including initial and final reference broadcasts.
* `Papers.«arxiv-2609.33753».IsBidirectionallyFeasible`,
  `Papers.«arxiv-2609.33753».IsConstrainedFeasible`, and
  `Papers.«arxiv-2609.33753».IsConstantWeight`: bidirectional, concurrency-constrained, and
  constant-weight schedule predicates.
* `Papers.«arxiv-2609.33753».familyRoundLoad` and `Papers.«arxiv-2609.33753».loadPotential`:
  set-family coordinate degree `K_r(𝒢)` and sum-of-squares imbalance potential `Ψ(𝒢)`.
* `Papers.«arxiv-2609.33753».unconstrainedMinRounds` and
  `Papers.«arxiv-2609.33753».constantWeightMinRounds`: optimal round counts `R^\star_\infty` and
  `R^\star_{\mathrm{cw}}`.

## Source correspondence

* `arXiv:2609.33753v1`, `CC_SMNR_v8.tex`, Section II (`sec:sys`, lines 167--225):
  `pairwiseRange`, `timeOfFlight`, `clockSkew`, `observedTimestamp`, `trueTimeInterval`,
  `observedTimeInterval`.
* `arXiv:2609.33753v1`, `CC_SMNR_v8.tex`, Section III (`sec:protocol`, lines 230--334,
  `\label{eq:gamma_direction}`, `\label{eq:bi_feasible}`):
  `protocolCycleRounds`, `smnrCycleRounds`, `nodeCodeword`, `codewordSupport`,
  `supportCodeword`, `codewordSupportEquiv`, `scheduleOfSupports`, `scheduleFamily`,
  `roundTransmitters`, `roundLoad`, `dirObsCount`, `protocolSchedule`, `protocolDirObsCount`,
  `IsBidirectionallyFeasible`.
* `arXiv:2609.33753v1`, `CC_SMNR_v8.tex`, Section IV (`sec:rounds`, `\label{eq:R_opt_inf}`,
  `\label{prob:min_round}`, `\label{eq:exact_cw_round}`) and Appendix A
  (`app:proof_almost_regular_cw`, `\label{eq:load_potential}`):
  `IsConstrainedFeasible`, `IsConstantWeight`, `familyRoundLoad`, `loadPotential`,
  `unconstrainedMinRounds`, `constantWeightMinRounds`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_33753

open Finset

/-! ### Section II: Nodes, Euclidean Range, Time of Flight, and Clock Model -/

/-- Pairwise Euclidean distance `‖p_{n₁} - p_{n₂}‖` between nodes `n₁` and `n₂` in `ℝ²`. -/
noncomputable def pairwiseRange {N : ℕ}
    (pos : Fin N → EuclideanSpace ℝ (Fin 2)) (n₁ n₂ : Fin N) : ℝ :=
  ‖pos n₁ - pos n₂‖

theorem pairwiseRange_def {N : ℕ} (pos : Fin N → EuclideanSpace ℝ (Fin 2)) :
    pairwiseRange pos = fun n₁ n₂ ↦ ‖pos n₁ - pos n₂‖ := by
  rfl

@[simp]
theorem pairwiseRange_apply {N : ℕ}
    (pos : Fin N → EuclideanSpace ℝ (Fin 2)) (n₁ n₂ : Fin N) :
    pairwiseRange pos n₁ n₂ = ‖pos n₁ - pos n₂‖ := by
  rfl

/-- `pairwiseRange` agrees with the canonical metric distance on `EuclideanSpace ℝ (Fin 2)`. -/
theorem pairwiseRange_eq_dist {N : ℕ}
    (pos : Fin N → EuclideanSpace ℝ (Fin 2)) (n₁ n₂ : Fin N) :
    pairwiseRange pos n₁ n₂ = dist (pos n₁) (pos n₂) := by
  rw [pairwiseRange_apply, dist_eq_norm]

theorem pairwiseRange_self {N : ℕ}
    (pos : Fin N → EuclideanSpace ℝ (Fin 2)) (n : Fin N) :
    pairwiseRange pos n n = 0 := by
  simp [pairwiseRange_apply]

/-- Pairwise Euclidean range is symmetric in its two node arguments. -/
theorem pairwiseRange_comm {N : ℕ}
    (pos : Fin N → EuclideanSpace ℝ (Fin 2)) (n₁ n₂ : Fin N) :
    pairwiseRange pos n₁ n₂ = pairwiseRange pos n₂ n₁ := by
  rw [pairwiseRange_eq_dist, pairwiseRange_eq_dist, dist_comm]

/-- Pairwise Euclidean range is nonnegative. -/
theorem pairwiseRange_nonneg {N : ℕ}
    (pos : Fin N → EuclideanSpace ℝ (Fin 2)) (n₁ n₂ : Fin N) :
    0 ≤ pairwiseRange pos n₁ n₂ := by
  rw [pairwiseRange_apply]
  exact norm_nonneg _

/-- Signal time of flight `d_{n₁, n₂} / c` between nodes `n₁` and `n₂` at propagation speed `c`. -/
noncomputable def timeOfFlight {N : ℕ}
    (pos : Fin N → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (n₁ n₂ : Fin N) : ℝ :=
  pairwiseRange pos n₁ n₂ / c

theorem timeOfFlight_def {N : ℕ} (pos : Fin N → EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    timeOfFlight pos c = fun n₁ n₂ ↦ pairwiseRange pos n₁ n₂ / c := by
  rfl

@[simp]
theorem timeOfFlight_apply {N : ℕ}
    (pos : Fin N → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (n₁ n₂ : Fin N) :
    timeOfFlight pos c n₁ n₂ = ‖pos n₁ - pos n₂‖ / c := by
  rfl

theorem timeOfFlight_self {N : ℕ}
    (pos : Fin N → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (n : Fin N) :
    timeOfFlight pos c n n = 0 := by
  simp [timeOfFlight_apply]

/-- Time of flight is symmetric in its two node arguments. -/
theorem timeOfFlight_comm {N : ℕ}
    (pos : Fin N → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (n₁ n₂ : Fin N) :
    timeOfFlight pos c n₁ n₂ = timeOfFlight pos c n₂ n₁ := by
  simp only [← pairwiseRange_apply, timeOfFlight_apply, pairwiseRange_comm]

/-- Time of flight is nonnegative for positive signal propagation speed `0 < c`. -/
theorem timeOfFlight_nonneg {N : ℕ}
    (pos : Fin N → EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : 0 < c) (n₁ n₂ : Fin N) :
    0 ≤ timeOfFlight pos c n₁ n₂ := by
  rw [timeOfFlight_apply]
  exact div_nonneg (norm_nonneg _) hc.le

/-- Multiplying time of flight by a nonzero propagation speed recovers pairwise range. -/
theorem mul_timeOfFlight_eq_pairwiseRange {N : ℕ}
    (pos : Fin N → EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : c ≠ 0) (n₁ n₂ : Fin N) :
    c * timeOfFlight pos c n₁ n₂ = pairwiseRange pos n₁ n₂ := by
  rw [timeOfFlight_apply, pairwiseRange_apply]
  exact mul_div_cancel₀ _ hc

/-- Local oscillator skew `k = 1 + e` associated with relative frequency deviation `e`. -/
def clockSkew (freqDev : ℝ) : ℝ :=
  1 + freqDev

theorem clockSkew_def : clockSkew = fun freqDev ↦ 1 + freqDev := by
  rfl

@[simp]
theorem clockSkew_apply (freqDev : ℝ) : clockSkew freqDev = 1 + freqDev := by
  rfl

/-- If `e ∈ [-eMax, eMax]` with `eMax < 1`, the clock skew `1 + e` is strictly positive. -/
theorem clockSkew_pos_of_mem_Icc {freqDev eMax : ℝ}
    (he : freqDev ∈ Set.Icc (-eMax) eMax) (heMax : eMax < 1) :
    0 < clockSkew freqDev := by
  simp only [clockSkew_apply]
  linarith [he.1]

/-- Local timestamp `γ = (1 + e) * t + θ + w` recorded at true time `t` with offset `θ` and
measurement error `w`. -/
def observedTimestamp (freqDev offset trueTime noise : ℝ) : ℝ :=
  clockSkew freqDev * trueTime + offset + noise

theorem observedTimestamp_def :
    observedTimestamp = fun freqDev offset trueTime noise ↦
      clockSkew freqDev * trueTime + offset + noise := by
  rfl

@[simp]
theorem observedTimestamp_apply (freqDev offset trueTime noise : ℝ) :
    observedTimestamp freqDev offset trueTime noise =
      (1 + freqDev) * trueTime + offset + noise := by
  rfl

/-- True elapsed time interval `D_{μ,ν} = t_ν - t_μ` between events `μ` and `ν`. -/
def trueTimeInterval (t₁ t₂ : ℝ) : ℝ :=
  t₂ - t₁

theorem trueTimeInterval_def : trueTimeInterval = fun t₁ t₂ ↦ t₂ - t₁ := by
  rfl

@[simp]
theorem trueTimeInterval_apply (t₁ t₂ : ℝ) : trueTimeInterval t₁ t₂ = t₂ - t₁ := by
  rfl

/-- Observed local timestamp difference `γ_ν - γ_μ` between events `μ` and `ν`. -/
def observedTimeInterval (γ₁ γ₂ : ℝ) : ℝ :=
  γ₂ - γ₁

theorem observedTimeInterval_def : observedTimeInterval = fun γ₁ γ₂ ↦ γ₂ - γ₁ := by
  rfl

@[simp]
theorem observedTimeInterval_apply (γ₁ γ₂ : ℝ) : observedTimeInterval γ₁ γ₂ = γ₂ - γ₁ := by
  rfl

/-! ### Section III: Transmit--Listen Codewords, Schedule Matrices, and Protocol Stages -/

/-- Total occupied rounds `R + 2` in one complete CC-SM-NR cycle (two reference broadcasts plus
`R` concurrent coded transmit--listen rounds). -/
def protocolCycleRounds (R : ℕ) : ℕ :=
  R + 2

theorem protocolCycleRounds_def : protocolCycleRounds = fun R ↦ R + 2 := by
  rfl

@[simp]
theorem protocolCycleRounds_apply (R : ℕ) : protocolCycleRounds R = R + 2 := by
  rfl

/-- Total occupied rounds `M * q + 2` in one complete sequential SM-NR cycle with `M`
non-reference nodes and directional redundancy `q`. -/
def smnrCycleRounds (M q : ℕ) : ℕ :=
  M * q + 2

theorem smnrCycleRounds_def : smnrCycleRounds = fun M q ↦ M * q + 2 := by
  rfl

@[simp]
theorem smnrCycleRounds_apply (M q : ℕ) : smnrCycleRounds M q = M * q + 2 := by
  rfl

/-- Binary transmit--listen codeword `χ_j ∈ {0, 1}^R` of non-reference node `j` (column `j` of
schedule matrix `X`). -/
def nodeCodeword {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2)) (j : Fin M) : Fin R → Fin 2 :=
  fun r ↦ X r j

theorem nodeCodeword_def {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2)) :
    nodeCodeword X = fun j r ↦ X r j := by
  rfl

@[simp]
theorem nodeCodeword_apply {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) (j : Fin M) (r : Fin R) :
    nodeCodeword X j r = X r j := by
  rfl

/-- Support `supp(χ) = {r ∈ [R] : χ_r = 1}` of a binary transmit--listen codeword. -/
def codewordSupport {R : ℕ} (x : Fin R → Fin 2) : Finset (Fin R) :=
  univ.filter fun r ↦ x r = 1

theorem codewordSupport_def {R : ℕ} :
    codewordSupport (R := R) = fun x ↦ univ.filter fun r ↦ x r = 1 := by
  rfl

@[simp]
theorem mem_codewordSupport {R : ℕ} {x : Fin R → Fin 2} {r : Fin R} :
    r ∈ codewordSupport x ↔ x r = 1 := by
  simp [codewordSupport]

/-- Complement characterization of `codewordSupport`: `r ∉ supp(χ)` iff `χ_r = 0`. -/
theorem notMem_codewordSupport {R : ℕ} {x : Fin R → Fin 2} {r : Fin R} :
    r ∉ codewordSupport x ↔ x r = 0 := by
  rw [mem_codewordSupport]
  omega

/-- Indicator binary codeword `χ ∈ {0, 1}^R` associated with transmit round set `A ⊆ [R]`. -/
def supportCodeword {R : ℕ} (A : Finset (Fin R)) : Fin R → Fin 2 :=
  fun r ↦ if r ∈ A then 1 else 0

theorem supportCodeword_def {R : ℕ} :
    supportCodeword (R := R) = fun A r ↦ if r ∈ A then 1 else 0 := by
  rfl

@[simp]
theorem supportCodeword_apply {R : ℕ} (A : Finset (Fin R)) (r : Fin R) :
    supportCodeword A r = if r ∈ A then 1 else 0 := by
  rfl

@[simp]
theorem codewordSupport_supportCodeword {R : ℕ} (A : Finset (Fin R)) :
    codewordSupport (supportCodeword A) = A := by
  ext r
  simp [supportCodeword]

@[simp]
theorem supportCodeword_codewordSupport {R : ℕ} (x : Fin R → Fin 2) :
    supportCodeword (codewordSupport x) = x := by
  ext r
  simp only [supportCodeword_apply, mem_codewordSupport]
  rcases (by omega : x r = 0 ∨ x r = 1) with h | h <;> simp [h]

/-- `codewordSupport` is injective on binary length-`R` codewords. -/
theorem codewordSupport_injective {R : ℕ} :
    Function.Injective (codewordSupport (R := R)) := by
  intro x y hxy
  rw [← supportCodeword_codewordSupport x, ← supportCodeword_codewordSupport y, hxy]

/-- Canonical equivalence between binary length-`R` codewords `Fin R → Fin 2` and subsets of
`Fin R`. -/
def codewordSupportEquiv (R : ℕ) : (Fin R → Fin 2) ≃ Finset (Fin R) where
  toFun := codewordSupport
  invFun := supportCodeword
  left_inv := supportCodeword_codewordSupport
  right_inv := codewordSupport_supportCodeword

@[simp]
theorem codewordSupportEquiv_apply {R : ℕ} (x : Fin R → Fin 2) :
    codewordSupportEquiv R x = codewordSupport x := by
  rfl

@[simp]
theorem codewordSupportEquiv_symm_apply {R : ℕ} (A : Finset (Fin R)) :
    (codewordSupportEquiv R).symm A = supportCodeword A := by
  rfl

/-- Schedule matrix `X ∈ {0, 1}^{R × M}` assembled from assigned transmit-round subsets
`A : Fin M → Finset (Fin R)`. -/
def scheduleOfSupports {R M : ℕ} (A : Fin M → Finset (Fin R)) : Matrix (Fin R) (Fin M) (Fin 2) :=
  Matrix.of fun r j ↦ supportCodeword (A j) r

theorem scheduleOfSupports_def {R M : ℕ} :
    scheduleOfSupports (R := R) (M := M) =
      fun A ↦ Matrix.of fun r j ↦ supportCodeword (A j) r := by
  rfl

@[simp]
theorem scheduleOfSupports_apply {R M : ℕ}
    (A : Fin M → Finset (Fin R)) (r : Fin R) (j : Fin M) :
    scheduleOfSupports A r j = if r ∈ A j then 1 else 0 := by
  rfl

@[simp]
theorem nodeCodeword_scheduleOfSupports {R M : ℕ}
    (A : Fin M → Finset (Fin R)) (j : Fin M) :
    nodeCodeword (scheduleOfSupports A) j = supportCodeword (A j) := by
  rfl

theorem codewordSupport_nodeCodeword_scheduleOfSupports {R M : ℕ}
    (A : Fin M → Finset (Fin R)) (j : Fin M) :
    codewordSupport (nodeCodeword (scheduleOfSupports A) j) = A j := by
  simp

/-- Family `ℱ(X) = {supp(χ_j) : j ∈ [M]}` of distinct codeword supports in schedule `X`. -/
def scheduleFamily {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2)) : Finset (Finset (Fin R)) :=
  univ.image fun j ↦ codewordSupport (nodeCodeword X j)

theorem scheduleFamily_def {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2)) :
    scheduleFamily X = univ.image fun j ↦ codewordSupport (nodeCodeword X j) := by
  rfl

@[simp]
theorem mem_scheduleFamily {R M : ℕ}
    {X : Matrix (Fin R) (Fin M) (Fin 2)} {A : Finset (Fin R)} :
    A ∈ scheduleFamily X ↔ ∃ j : Fin M, codewordSupport (nodeCodeword X j) = A := by
  simp [scheduleFamily]

@[simp]
theorem scheduleFamily_scheduleOfSupports {R M : ℕ} (A : Fin M → Finset (Fin R)) :
    scheduleFamily (scheduleOfSupports A) = univ.image A := by
  ext S
  simp [scheduleFamily]

/-- Set `𝒮_r = {j ∈ [M] : X_{r, j} = 1}` of simultaneous non-reference transmitters in round `r`. -/
def roundTransmitters {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2)) (r : Fin R) :
    Finset (Fin M) :=
  univ.filter fun j ↦ X r j = 1

theorem roundTransmitters_def {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2)) :
    roundTransmitters X = fun r ↦ univ.filter fun j ↦ X r j = 1 := by
  rfl

@[simp]
theorem mem_roundTransmitters {R M : ℕ}
    {X : Matrix (Fin R) (Fin M) (Fin 2)} {r : Fin R} {j : Fin M} :
    j ∈ roundTransmitters X r ↔ X r j = 1 := by
  simp [roundTransmitters]

/-- Number `K_r = ∑_{j} X_{r, j}` of simultaneous transmitters in transmit--listen round `r`. -/
def roundLoad {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2)) (r : Fin R) : ℕ :=
  ∑ j : Fin M, (X r j : ℕ)

theorem roundLoad_def {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2)) :
    roundLoad X = fun r ↦ ∑ j : Fin M, (X r j : ℕ) := by
  rfl

@[simp]
theorem roundLoad_apply {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2)) (r : Fin R) :
    roundLoad X r = ∑ j : Fin M, (X r j : ℕ) := by
  rfl

@[simp]
theorem card_roundTransmitters_eq_roundLoad {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) (r : Fin R) :
    #(roundTransmitters X r) = roundLoad X r := by
  rw [roundTransmitters, roundLoad_apply, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  rcases (by omega : X r j = 0 ∨ X r j = 1) with h | h <;> simp [h]

/-- Every per-round transmitter count `K_r(X)` is bounded by the number `M` of non-reference
nodes. -/
theorem roundLoad_le {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2)) (r : Fin R) :
    roundLoad X r ≤ M := by
  rw [← card_roundTransmitters_eq_roundLoad]
  simpa using card_le_univ (roundTransmitters X r)

/-- Directional transmit--listen opportunity count
`Γ_{j₁ → j₂}(X) = ∑_{r=1}^R X_{r, j₁} (1 - X_{r, j₂})` from non-reference node `j₁` to `j₂`. -/
def dirObsCount {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2)) (j₁ j₂ : Fin M) : ℕ :=
  ∑ r : Fin R, (X r j₁ : ℕ) * (1 - (X r j₂ : ℕ))

theorem dirObsCount_def {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2)) :
    dirObsCount X = fun j₁ j₂ ↦ ∑ r : Fin R, (X r j₁ : ℕ) * (1 - (X r j₂ : ℕ)) := by
  rfl

@[simp]
theorem dirObsCount_apply {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) (j₁ j₂ : Fin M) :
    dirObsCount X j₁ j₂ = ∑ r : Fin R, (X r j₁ : ℕ) * (1 - (X r j₂ : ℕ)) := by
  rfl

theorem dirObsCount_self {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2)) (j : Fin M) :
    dirObsCount X j j = 0 := by
  rw [dirObsCount_apply]
  refine sum_eq_zero fun r _ ↦ ?_
  rcases (by omega : X r j = 0 ∨ X r j = 1) with h | h <;> simp [h]

/-- `Γ_{j₁ → j₂}(X)` equals the cardinality of the support difference `supp(χ_{j₁}) \ supp(χ_{j₂})`.
-/
theorem dirObsCount_eq_card_sdiff {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) (j₁ j₂ : Fin M) :
    dirObsCount X j₁ j₂ =
      #(codewordSupport (nodeCodeword X j₁) \ codewordSupport (nodeCodeword X j₂)) := by
  have hsdiff :
      codewordSupport (nodeCodeword X j₁) \ codewordSupport (nodeCodeword X j₂) =
        univ.filter fun r : Fin R ↦ X r j₁ = 1 ∧ X r j₂ = 0 := by
    ext r
    simp only [mem_sdiff, mem_codewordSupport, nodeCodeword_apply, mem_filter, mem_univ, true_and]
    omega
  rw [hsdiff, dirObsCount_apply, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun r _ ↦ ?_
  rcases (by omega : X r j₁ = 0 ∨ X r j₁ = 1) with h1 | h1 <;>
    rcases (by omega : X r j₂ = 0 ∨ X r j₂ = 1) with h2 | h2 <;> simp [h1, h2]

/-- `1 ≤ Γ_{j₁ → j₂}(X)` iff there is a round in which `j₁` transmits and `j₂` listens. -/
theorem one_le_dirObsCount_iff {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) (j₁ j₂ : Fin M) :
    1 ≤ dirObsCount X j₁ j₂ ↔ ∃ r : Fin R, X r j₁ = 1 ∧ X r j₂ = 0 := by
  rw [dirObsCount_eq_card_sdiff, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  simp only [Finset.Nonempty, mem_sdiff, mem_codewordSupport, nodeCodeword_apply]
  constructor
  · rintro ⟨r, hr1, hr2⟩
    exact ⟨r, hr1, by omega⟩
  · rintro ⟨r, hr1, hr2⟩
    exact ⟨r, hr1, by omega⟩

/-- Complete `(R + 2) × (M + 1)` three-stage CC-SM-NR protocol schedule matrix:
reference node `0` transmits alone in rounds `0` and `R + 1` and listens in rounds `1..R`,
while non-reference node `j.succ` listens in rounds `0` and `R + 1` and follows `X` in `1..R`. -/
def protocolSchedule {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2)) :
    Matrix (Fin (R + 2)) (Fin (M + 1)) (Fin 2) :=
  Matrix.of fun r n ↦
    if h0 : r.val = 0 then
      if n = 0 then 1 else 0
    else if hlast : r.val = R + 1 then
      if n = 0 then 1 else 0
    else if hn : n.val = 0 then
      0
    else
      X ⟨r.val - 1, by omega⟩ ⟨n.val - 1, by omega⟩

@[simp]
theorem protocolSchedule_zero {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) (n : Fin (M + 1)) :
    protocolSchedule X 0 n = if n = 0 then 1 else 0 := by
  simp [protocolSchedule]

@[simp]
theorem protocolSchedule_last {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) (n : Fin (M + 1)) :
    protocolSchedule X (Fin.last (R + 1)) n = if n = 0 then 1 else 0 := by
  simp [protocolSchedule, Fin.last]

@[simp]
theorem protocolSchedule_middle_zero {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) (r : Fin R) :
    protocolSchedule X r.castSucc.succ 0 = 0 := by
  have hr : (r : ℕ) ≠ R := by omega
  simp [protocolSchedule, hr]

@[simp]
theorem protocolSchedule_middle_succ {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) (r : Fin R) (j : Fin M) :
    protocolSchedule X r.castSucc.succ j.succ = X r j := by
  have hr : (r : ℕ) ≠ R := by omega
  simp [protocolSchedule, hr]

/-- Directional transmit--listen opportunity count across the full `(R + 2)`-round protocol
between any two network nodes `n₁, n₂ ∈ Fin (M + 1)` (including reference node `0`). -/
def protocolDirObsCount {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) (n₁ n₂ : Fin (M + 1)) : ℕ :=
  ∑ r : Fin (R + 2), (protocolSchedule X r n₁ : ℕ) * (1 - (protocolSchedule X r n₂ : ℕ))

theorem protocolDirObsCount_def {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2)) :
    protocolDirObsCount X = fun n₁ n₂ ↦
      ∑ r : Fin (R + 2), (protocolSchedule X r n₁ : ℕ) * (1 - (protocolSchedule X r n₂ : ℕ)) := by
  rfl

@[simp]
theorem protocolDirObsCount_apply {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) (n₁ n₂ : Fin (M + 1)) :
    protocolDirObsCount X n₁ n₂ =
      ∑ r : Fin (R + 2), (protocolSchedule X r n₁ : ℕ) * (1 - (protocolSchedule X r n₂ : ℕ)) := by
  rfl

/-! ### Section III-C & IV: Feasibility Predicates, Set-Family Loads, and Optimal Round Counts -/

/-- Bidirectional feasibility condition (`\label{eq:bi_feasible}`): every ordered pair of distinct
non-reference nodes has at least one directional transmit--listen opportunity. -/
def IsBidirectionallyFeasible {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2)) : Prop :=
  ∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → 1 ≤ dirObsCount X j₁ j₂

theorem isBidirectionallyFeasible_def {R M : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2)) :
    IsBidirectionallyFeasible X = ∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → 1 ≤ dirObsCount X j₁ j₂ := by
  rfl

@[simp]
theorem isBidirectionallyFeasible_iff {R M : ℕ} {X : Matrix (Fin R) (Fin M) (Fin 2)} :
    IsBidirectionallyFeasible X ↔ ∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → 1 ≤ dirObsCount X j₁ j₂ := by
  rfl

/-- Concurrency- and redundancy-constrained schedule feasibility (`\label{prob:min_round}`):
at least `q` directional observations for every distinct pair of non-reference nodes and at most
`KMax` simultaneous transmitters per round. -/
def IsConstrainedFeasible {R M : ℕ} (q KMax : ℕ) (X : Matrix (Fin R) (Fin M) (Fin 2)) : Prop :=
  (∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → q ≤ dirObsCount X j₁ j₂) ∧
    (∀ r : Fin R, roundLoad X r ≤ KMax)

theorem isConstrainedFeasible_def {R M : ℕ} (q KMax : ℕ) (X : Matrix (Fin R) (Fin M) (Fin 2)) :
    IsConstrainedFeasible q KMax X =
      ((∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → q ≤ dirObsCount X j₁ j₂) ∧
        (∀ r : Fin R, roundLoad X r ≤ KMax)) := by
  rfl

@[simp]
theorem isConstrainedFeasible_iff {R M : ℕ} {q KMax : ℕ} {X : Matrix (Fin R) (Fin M) (Fin 2)} :
    IsConstrainedFeasible q KMax X ↔
      (∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → q ≤ dirObsCount X j₁ j₂) ∧
        (∀ r : Fin R, roundLoad X r ≤ KMax) := by
  rfl

/-- Constant-weight schedule property: every non-reference node transmits in `w` of the `R`
transmit--listen rounds. -/
def IsConstantWeight {R M : ℕ} (w : ℕ) (X : Matrix (Fin R) (Fin M) (Fin 2)) : Prop :=
  ∀ j : Fin M, #(codewordSupport (nodeCodeword X j)) = w

theorem isConstantWeight_def {R M : ℕ} (w : ℕ) (X : Matrix (Fin R) (Fin M) (Fin 2)) :
    IsConstantWeight w X = ∀ j : Fin M, #(codewordSupport (nodeCodeword X j)) = w := by
  rfl

@[simp]
theorem isConstantWeight_iff {R M : ℕ} {w : ℕ} {X : Matrix (Fin R) (Fin M) (Fin 2)} :
    IsConstantWeight w X ↔ ∀ j : Fin M, #(codewordSupport (nodeCodeword X j)) = w := by
  rfl

/-- Coordinate degree `K_r(𝒢) = |{A ∈ 𝒢 : r ∈ A}|` of round `r` in a codeword-support family `𝒢`.
-/
def familyRoundLoad {R : ℕ} (𝒢 : Finset (Finset (Fin R))) (r : Fin R) : ℕ :=
  #{A ∈ 𝒢 | r ∈ A}

theorem familyRoundLoad_def {R : ℕ} (𝒢 : Finset (Finset (Fin R))) :
    familyRoundLoad 𝒢 = fun r ↦ #{A ∈ 𝒢 | r ∈ A} := by
  rfl

@[simp]
theorem familyRoundLoad_apply {R : ℕ} (𝒢 : Finset (Finset (Fin R))) (r : Fin R) :
    familyRoundLoad 𝒢 r = #{A ∈ 𝒢 | r ∈ A} := by
  rfl

/-- If `A : Fin M → Finset (Fin R)` is injective, the round load of `scheduleOfSupports A` agrees
with `familyRoundLoad` of its image `univ.image A`. -/
theorem roundLoad_scheduleOfSupports_eq_familyRoundLoad {R M : ℕ}
    {A : Fin M → Finset (Fin R)} (hA : Function.Injective A) (r : Fin R) :
    roundLoad (scheduleOfSupports A) r = familyRoundLoad (univ.image A) r := by
  rw [← card_roundTransmitters_eq_roundLoad, familyRoundLoad_apply]
  have hfilter :
      {S ∈ univ.image A | r ∈ S} = (univ.filter fun j : Fin M ↦ r ∈ A j).image A := by
    ext S
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, hr⟩
      exact ⟨j, hr, rfl⟩
    · rintro ⟨j, hr, rfl⟩
      exact ⟨⟨j, rfl⟩, hr⟩
  rw [hfilter, card_image_of_injective _ hA]
  congr 1
  ext j
  simp [roundTransmitters, scheduleOfSupports]

/-- Sum-of-squares per-round load potential `Ψ(𝒢) = ∑_{r=1}^R K_r(𝒢)^2`
(`\label{eq:load_potential}`). -/
def loadPotential {R : ℕ} (𝒢 : Finset (Finset (Fin R))) : ℕ :=
  ∑ r : Fin R, familyRoundLoad 𝒢 r ^ 2

theorem loadPotential_def {R : ℕ} :
    loadPotential (R := R) = fun 𝒢 ↦ ∑ r : Fin R, familyRoundLoad 𝒢 r ^ 2 := by
  rfl

@[simp]
theorem loadPotential_apply {R : ℕ} (𝒢 : Finset (Finset (Fin R))) :
    loadPotential 𝒢 = ∑ r : Fin R, familyRoundLoad 𝒢 r ^ 2 := by
  rfl

/-- Unconstrained minimum number of transmit--listen rounds
`R^\star_\infty = min {R ∈ ℕ_{≥ 1} : R.choose (R / 2) ≥ N - 1}` (`\label{eq:R_opt_inf}`). -/
noncomputable def unconstrainedMinRounds (N : ℕ) : ℕ :=
  sInf {R : ℕ | 1 ≤ R ∧ N - 1 ≤ R.choose (R / 2)}

theorem unconstrainedMinRounds_def :
    unconstrainedMinRounds = fun N ↦ sInf {R : ℕ | 1 ≤ R ∧ N - 1 ≤ R.choose (R / 2)} := by
  rfl

/-- Minimum constant-weight transmit--listen round count `R^\star_{\mathrm{cw}}` under concurrency
limit `KMax` for `M` non-reference nodes (`\label{eq:exact_cw_round}`). -/
noncomputable def constantWeightMinRounds (M KMax : ℕ) : ℕ :=
  sInf {R : ℕ | 1 ≤ R ∧ ∃ w ∈ Icc 1 R, M ≤ R.choose w ∧ M * w ≤ R * KMax}

theorem constantWeightMinRounds_def :
    constantWeightMinRounds =
      fun M KMax ↦ sInf {R : ℕ | 1 ≤ R ∧ ∃ w ∈ Icc 1 R, M ≤ R.choose w ∧ M * w ≤ R * KMax} := by
  rfl

end Papers.arxiv_2609_33753
