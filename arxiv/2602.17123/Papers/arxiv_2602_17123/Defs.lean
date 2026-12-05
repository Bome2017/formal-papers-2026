module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sun Mao, Lei Liu, Kun Yang, F. Richard Yu, Duist Niyato, and Chau Yuen,
   "Resource Allocation for STAR-RIS-enhanced Metaverse Systems with Augmented Reality",
   arXiv:2602.17123 (v1), https://arxiv.org/abs/2602.17123v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# STAR-RIS-Enhanced Metaverse AR System Model and Optimization Formulations

System model, communication/computation latency and energy equations, minimax service-latency
problem formulations, rank-one SDP lifting, subproblem feasibility predicates, iterative algorithm
trajectories, and computational complexity expressions for STAR-RIS-enhanced Metaverse systems with
Augmented Reality (`arXiv:2602.17123v1`).

## Main declarations

- **STAR-RIS modes and configuration**: `StarRisMode`, `StarRisConfig`, `StarRisConfig.coeffMatrix`,
  `StarRisConfig.IsReflectingOnly`, `StarRisConfig.IsTransmittingOnly`,
  `StarRisConfig.IsEqualSplitting`.
- **Network and channel parameters**: `StarRisNetwork`, `ricianChannel`, `effectiveChannel`,
  `receivedSignal`, `effectiveGain`.
- **SDMA latency, energy, and minimax problem**: `localLatency`, `localEnergy`, `sdmaInterference`,
  `sdmaSignalPlusInterference`, `sdmaRate`, `commLatency`, `commEnergy`, `totalEnergy`,
  `edgeLatency`, `totalLatency`, `SdmaSchedule`, `IsSdmaFeasible`, `maxServiceLatency`,
  `IsEpigraphFeasible`, `isEpigraphFeasible_iff_maxServiceLatency_le`, `epigraph_minimax_equiv`.
- **Subproblems, SDP lifting, and FDMA extension**: `sdmaRateSurrogate`,
  `IsPowerSubproblemFeasible`, `risSteeringVec`, `cascadedChannelVec`, `liftedBeamMatrix`,
  `liftedChannelMatrix`, `sdmaRateLifted`, `IsBeamformingSubproblemFeasible`,
  `IsSdpRelaxationFeasible`, `IsLocalFreqSubproblemFeasible`, `IsBsSubproblemFeasible`,
  `IsBsKktPoint`, `auxUpdate`, `fdmaRate`, `FdmaSchedule`, `IsFdmaFeasible`,
  `IsFdmaPowerBwFeasible`, `maxEigenvalue`, `optimalLocalFreq`, `Algorithm1Iterate`,
  `Algorithm2Iterate`, and `Algorithm3Iterate`.

## Source correspondence

Corresponds to Sections II, III, IV, and V of Sun Mao et al.,
*Resource Allocation for STAR-RIS-enhanced Metaverse Systems with Augmented Reality*,
`arXiv:2602.17123v1`:
- Section II (eqs. (1)–(5)) and Section III (eqs. (6)–(30)).
- Section IV (eqs. (31)–(34), Algorithm 3) and Section V benchmark schemes.

## Formalization Notes

None in system model definitions.
-/

@[expose] public section

open scoped ComplexOrder BigOperators Matrix

namespace Papers.arxiv_2602_17123

/-! ### 1. STAR-RIS Operating Modes and Energy-Splitting Configuration -/

/-- Operating half-space of an AR user relative to the STAR-RIS surface: reflection space (`r`,
on the same side as the base station) or transmission space (`t`, on the opposite side). -/
inductive StarRisMode where
  | reflect
  | transmit
  deriving DecidableEq, Repr

namespace StarRisMode

/-- Eliminator on `StarRisMode` selecting a reflection value or a transmission value. -/
def choose {α : Type*} (m : StarRisMode) (rVal tVal : α) : α :=
  match m with
  | .reflect => rVal
  | .transmit => tVal

@[simp, grind =] lemma choose_reflect {α : Type*} (rVal tVal : α) :
    choose .reflect rVal tVal = rVal := rfl

@[simp, grind =] lemma choose_transmit {α : Type*} (rVal tVal : α) :
    choose .transmit rVal tVal = tVal := rfl

/-- Partition of the user index set `Fin K` into reflection users and transmission users:
`K_r + K_t = K`. -/
theorem card_reflect_add_card_transmit {K : ℕ} (space : Fin K → StarRisMode) :
    (Finset.univ.filter (fun k ↦ space k = .reflect)).card +
      (Finset.univ.filter (fun k ↦ space k = .transmit)).card = K := by
  have hdisj : Disjoint (Finset.univ.filter (fun k ↦ space k = .reflect))
      (Finset.univ.filter (fun k ↦ space k = .transmit)) := by
    rw [Finset.disjoint_filter]
    intro k _ hr ht
    rw [hr] at ht
    cases ht
  have hunion : Finset.univ.filter (fun k ↦ space k = .reflect) ∪
      Finset.univ.filter (fun k ↦ space k = .transmit) = Finset.univ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases space k <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]

end StarRisMode

/-- STAR-RIS energy-splitting configuration with `N` elements, carrying reflection and
transmission amplitudes `γ_{r,n}, γ_{t,n}` and phase shifts `θ_{r,n}, θ_{t,n}` subject to phase
bounds `0 ≤ θ_{i,n} ≤ 2π`, energy conservation `γ_{t,n} + γ_{r,n} = 1`, and `0 ≤ γ_{i,n}`. -/
@[ext]
structure StarRisConfig (N : ℕ) where
  /-- Reflection amplitude coefficient `γ_{r,n}` of the `n`-th element. -/
  ampReflect : Fin N → ℝ
  /-- Transmission amplitude coefficient `γ_{t,n}` of the `n`-th element. -/
  ampTransmit : Fin N → ℝ
  /-- Reflection phase shift `θ_{r,n}` of the `n`-th element. -/
  phaseReflect : Fin N → ℝ
  /-- Transmission phase shift `θ_{t,n}` of the `n`-th element. -/
  phaseTransmit : Fin N → ℝ
  /-- Lower bound `0 ≤ θ_{r,n}` for reflection phase shifts. -/
  phaseReflect_nonneg : ∀ n, 0 ≤ phaseReflect n
  /-- Upper bound `θ_{r,n} ≤ 2π` for reflection phase shifts. -/
  phaseReflect_le_two_pi : ∀ n, phaseReflect n ≤ 2 * Real.pi
  /-- Lower bound `0 ≤ θ_{t,n}` for transmission phase shifts. -/
  phaseTransmit_nonneg : ∀ n, 0 ≤ phaseTransmit n
  /-- Upper bound `θ_{t,n} ≤ 2π` for transmission phase shifts. -/
  phaseTransmit_le_two_pi : ∀ n, phaseTransmit n ≤ 2 * Real.pi
  /-- Passive energy-splitting conservation `γ_{t,n} + γ_{r,n} = 1`. -/
  amp_sum_eq_one : ∀ n, ampTransmit n + ampReflect n = 1
  /-- Nonnegativity `0 ≤ γ_{r,n}` of reflection amplitudes. -/
  ampReflect_nonneg : ∀ n, 0 ≤ ampReflect n
  /-- Nonnegativity `0 ≤ γ_{t,n}` of transmission amplitudes. -/
  ampTransmit_nonneg : ∀ n, 0 ≤ ampTransmit n

namespace StarRisConfig

/-- Mode-indexed amplitude `γ_{i,n}` for `i ∈ {r, t}`. -/
def amp {N : ℕ} (cfg : StarRisConfig N) (m : StarRisMode) (n : Fin N) : ℝ :=
  m.choose (cfg.ampReflect n) (cfg.ampTransmit n)

lemma amp_def {N : ℕ} (cfg : StarRisConfig N) (m : StarRisMode) (n : Fin N) :
    cfg.amp m n = m.choose (cfg.ampReflect n) (cfg.ampTransmit n) := rfl

@[simp, grind =] lemma amp_reflect {N : ℕ} (cfg : StarRisConfig N) (n : Fin N) :
    cfg.amp .reflect n = cfg.ampReflect n := rfl

@[simp, grind =] lemma amp_transmit {N : ℕ} (cfg : StarRisConfig N) (n : Fin N) :
    cfg.amp .transmit n = cfg.ampTransmit n := rfl

/-- Mode-indexed phase shift `θ_{i,n}` for `i ∈ {r, t}`. -/
def phase {N : ℕ} (cfg : StarRisConfig N) (m : StarRisMode) (n : Fin N) : ℝ :=
  m.choose (cfg.phaseReflect n) (cfg.phaseTransmit n)

lemma phase_def {N : ℕ} (cfg : StarRisConfig N) (m : StarRisMode) (n : Fin N) :
    cfg.phase m n = m.choose (cfg.phaseReflect n) (cfg.phaseTransmit n) := rfl

@[simp, grind =] lemma phase_reflect {N : ℕ} (cfg : StarRisConfig N) (n : Fin N) :
    cfg.phase .reflect n = cfg.phaseReflect n := rfl

@[simp, grind =] lemma phase_transmit {N : ℕ} (cfg : StarRisConfig N) (n : Fin N) :
    cfg.phase .transmit n = cfg.phaseTransmit n := rfl

lemma amp_nonneg {N : ℕ} (cfg : StarRisConfig N) (m : StarRisMode) (n : Fin N) :
    0 ≤ cfg.amp m n := by
  cases m
  · exact cfg.ampReflect_nonneg n
  · exact cfg.ampTransmit_nonneg n

lemma amp_le_one {N : ℕ} (cfg : StarRisConfig N) (m : StarRisMode) (n : Fin N) :
    cfg.amp m n ≤ 1 := by
  have hsum := cfg.amp_sum_eq_one n
  cases m
  · rw [amp_reflect]; linarith [cfg.ampTransmit_nonneg n]
  · rw [amp_transmit]; linarith [cfg.ampReflect_nonneg n]

lemma phase_nonneg {N : ℕ} (cfg : StarRisConfig N) (m : StarRisMode) (n : Fin N) :
    0 ≤ cfg.phase m n := by
  cases m
  · exact cfg.phaseReflect_nonneg n
  · exact cfg.phaseTransmit_nonneg n

lemma phase_le_two_pi {N : ℕ} (cfg : StarRisConfig N) (m : StarRisMode) (n : Fin N) :
    cfg.phase m n ≤ 2 * Real.pi := by
  cases m
  · exact cfg.phaseReflect_le_two_pi n
  · exact cfg.phaseTransmit_le_two_pi n

/-- Complex element response vector
`v_i = (√γ_{i,1} e^{jθ_{i,1}}, ..., √γ_{i,N} e^{jθ_{i,N}})^T`. -/
noncomputable def coeffVec {N : ℕ} (cfg : StarRisConfig N) (m : StarRisMode) : Fin N → ℂ :=
  fun n ↦ (Real.sqrt (cfg.amp m n) : ℂ) * Complex.exp (Complex.I * (cfg.phase m n : ℂ))

lemma coeffVec_def {N : ℕ} (cfg : StarRisConfig N) (m : StarRisMode) :
    cfg.coeffVec m =
      fun n ↦ (Real.sqrt (cfg.amp m n) : ℂ) * Complex.exp (Complex.I * (cfg.phase m n : ℂ)) :=
  rfl

@[simp, grind =] lemma coeffVec_apply {N : ℕ} (cfg : StarRisConfig N) (m : StarRisMode)
    (n : Fin N) :
    cfg.coeffVec m n =
      (Real.sqrt (cfg.amp m n) : ℂ) * Complex.exp (Complex.I * (cfg.phase m n : ℂ)) :=
  rfl

/-- Diagonal STAR-RIS coefficient matrix `Γ_i = diag(√γ_{i,1} e^{jθ_{i,1}}, ...)` for
`i ∈ {r, t}`. -/
noncomputable def coeffMatrix {N : ℕ} (cfg : StarRisConfig N) (m : StarRisMode) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (cfg.coeffVec m)

lemma coeffMatrix_def {N : ℕ} (cfg : StarRisConfig N) (m : StarRisMode) :
    cfg.coeffMatrix m = Matrix.diagonal (cfg.coeffVec m) := rfl

@[simp, grind =] lemma coeffMatrix_apply_same {N : ℕ} (cfg : StarRisConfig N) (m : StarRisMode)
    (n : Fin N) : cfg.coeffMatrix m n n = cfg.coeffVec m n :=
  Matrix.diagonal_apply_eq _ n

/-- Squared modulus of each STAR-RIS coefficient equals its amplitude `γ_{i,n}`. -/
@[grind =] lemma normSq_coeffVec {N : ℕ} (cfg : StarRisConfig N) (m : StarRisMode) (n : Fin N) :
    Complex.normSq (cfg.coeffVec m n) = cfg.amp m n := by
  rw [coeffVec_apply, Complex.normSq_mul, Complex.normSq_ofReal]
  have hunit : Complex.normSq (Complex.exp (Complex.I * (cfg.phase m n : ℂ))) = 1 := by
    rw [← Complex.sq_norm, Complex.norm_exp_I_mul_ofReal, one_pow]
  rw [hunit, mul_one, ← pow_two, Real.sq_sqrt (cfg.amp_nonneg m n)]

/-- Benchmark restriction: conventional reflecting-only RIS (`γ_{r,n} = 1, γ_{t,n} = 0`). -/
def IsReflectingOnly {N : ℕ} (cfg : StarRisConfig N) : Prop :=
  ∀ n, cfg.ampReflect n = 1 ∧ cfg.ampTransmit n = 0

lemma isReflectingOnly_def {N : ℕ} (cfg : StarRisConfig N) :
    cfg.IsReflectingOnly = (∀ n, cfg.ampReflect n = 1 ∧ cfg.ampTransmit n = 0) := rfl

@[simp, grind =] lemma isReflectingOnly_iff {N : ℕ} (cfg : StarRisConfig N) :
    cfg.IsReflectingOnly ↔ ∀ n, cfg.ampReflect n = 1 ∧ cfg.ampTransmit n = 0 := .rfl

/-- Benchmark restriction: transmitting-only (refracting-only) RIS (`γ_{r,n} = 0, γ_{t,n} = 1`). -/
def IsTransmittingOnly {N : ℕ} (cfg : StarRisConfig N) : Prop :=
  ∀ n, cfg.ampReflect n = 0 ∧ cfg.ampTransmit n = 1

lemma isTransmittingOnly_def {N : ℕ} (cfg : StarRisConfig N) :
    cfg.IsTransmittingOnly = (∀ n, cfg.ampReflect n = 0 ∧ cfg.ampTransmit n = 1) := rfl

@[simp, grind =] lemma isTransmittingOnly_iff {N : ℕ} (cfg : StarRisConfig N) :
    cfg.IsTransmittingOnly ↔ ∀ n, cfg.ampReflect n = 0 ∧ cfg.ampTransmit n = 1 := .rfl

/-- Benchmark restriction: equal energy-splitting STAR-RIS (`γ_{r,n} = γ_{t,n} = 1/2`). -/
def IsEqualSplitting {N : ℕ} (cfg : StarRisConfig N) : Prop :=
  ∀ n, cfg.ampReflect n = 1 / 2 ∧ cfg.ampTransmit n = 1 / 2

lemma isEqualSplitting_def {N : ℕ} (cfg : StarRisConfig N) :
    cfg.IsEqualSplitting = (∀ n, cfg.ampReflect n = 1 / 2 ∧ cfg.ampTransmit n = 1 / 2) := rfl

@[simp, grind =] lemma isEqualSplitting_iff {N : ℕ} (cfg : StarRisConfig N) :
    cfg.IsEqualSplitting ↔ ∀ n, cfg.ampReflect n = 1 / 2 ∧ cfg.ampTransmit n = 1 / 2 := .rfl

/-- Canonical reflecting-only RIS configuration
(`γ_{r,n} = 1, γ_{t,n} = 0, θ_{r,n} = θ_{t,n} = 0`). -/
def reflectingOnly (N : ℕ) : StarRisConfig N where
  ampReflect := fun _ ↦ 1
  ampTransmit := fun _ ↦ 0
  phaseReflect := fun _ ↦ 0
  phaseTransmit := fun _ ↦ 0
  phaseReflect_nonneg := fun _ ↦ le_rfl
  phaseReflect_le_two_pi := fun _ ↦ mul_nonneg zero_le_two Real.pi_nonneg
  phaseTransmit_nonneg := fun _ ↦ le_rfl
  phaseTransmit_le_two_pi := fun _ ↦ mul_nonneg zero_le_two Real.pi_nonneg
  amp_sum_eq_one := fun _ ↦ zero_add 1
  ampReflect_nonneg := fun _ ↦ zero_le_one
  ampTransmit_nonneg := fun _ ↦ le_rfl

lemma reflectingOnly_isReflectingOnly (N : ℕ) : (reflectingOnly N).IsReflectingOnly :=
  fun _ ↦ ⟨rfl, rfl⟩

/-- Canonical transmitting-only RIS configuration (`γ_{r,n} = 0, γ_{t,n} = 1`). -/
def transmittingOnly (N : ℕ) : StarRisConfig N where
  ampReflect := fun _ ↦ 0
  ampTransmit := fun _ ↦ 1
  phaseReflect := fun _ ↦ 0
  phaseTransmit := fun _ ↦ 0
  phaseReflect_nonneg := fun _ ↦ le_rfl
  phaseReflect_le_two_pi := fun _ ↦ mul_nonneg zero_le_two Real.pi_nonneg
  phaseTransmit_nonneg := fun _ ↦ le_rfl
  phaseTransmit_le_two_pi := fun _ ↦ mul_nonneg zero_le_two Real.pi_nonneg
  amp_sum_eq_one := fun _ ↦ add_zero 1
  ampReflect_nonneg := fun _ ↦ le_rfl
  ampTransmit_nonneg := fun _ ↦ zero_le_one

lemma transmittingOnly_isTransmittingOnly (N : ℕ) : (transmittingOnly N).IsTransmittingOnly :=
  fun _ ↦ ⟨rfl, rfl⟩

/-- Canonical equal-splitting STAR-RIS configuration (`γ_{r,n} = γ_{t,n} = 1/2`). -/
noncomputable def equalSplitting (N : ℕ) : StarRisConfig N where
  ampReflect := fun _ ↦ 1 / 2
  ampTransmit := fun _ ↦ 1 / 2
  phaseReflect := fun _ ↦ 0
  phaseTransmit := fun _ ↦ 0
  phaseReflect_nonneg := fun _ ↦ le_rfl
  phaseReflect_le_two_pi := fun _ ↦ mul_nonneg zero_le_two Real.pi_nonneg
  phaseTransmit_nonneg := fun _ ↦ le_rfl
  phaseTransmit_le_two_pi := fun _ ↦ mul_nonneg zero_le_two Real.pi_nonneg
  amp_sum_eq_one := fun _ ↦ add_halves 1
  ampReflect_nonneg := fun _ ↦ by norm_num
  ampTransmit_nonneg := fun _ ↦ by norm_num

lemma equalSplitting_isEqualSplitting (N : ℕ) : (equalSplitting N).IsEqualSplitting :=
  fun _ ↦ ⟨rfl, rfl⟩

end StarRisConfig

/-! ### 2. Network Parameters, Rician Channels, and Service Latency/Energy Models -/

/-- Rician fading channel coefficient `√(ρ d^{-ι}) (√(ς / (ς + 1)) + √(1 / (ς + 1)) ĥ)`
parameterized by unit-distance path loss `ρ`, link distance `d`, path-loss exponent `ι`, Rician
factor `ς`, and complex small-scale fading component `ĥ`. -/
noncomputable def ricianChannel (ρ d ι ς : ℝ) (nlos : ℂ) : ℂ :=
  ((Real.sqrt (ρ * d ^ (-ι)) : ℝ) : ℂ) *
    (((Real.sqrt (ς / (ς + 1)) : ℝ) : ℂ) + ((Real.sqrt (1 / (ς + 1)) : ℝ) : ℂ) * nlos)

lemma ricianChannel_def (ρ d ι ς : ℝ) (nlos : ℂ) :
    ricianChannel ρ d ι ς nlos =
      ((Real.sqrt (ρ * d ^ (-ι)) : ℝ) : ℂ) *
        (((Real.sqrt (ς / (ς + 1)) : ℝ) : ℂ) + ((Real.sqrt (1 / (ς + 1)) : ℝ) : ℂ) * nlos) :=
  rfl

/-- Vector Rician fading channel `√(ρ d^{-ι}) (√(ς / (ς + 1)) 1 + √(1 / (ς + 1)) ĥ)` for an
`n`-element wireless link. -/
noncomputable def ricianChannelVec (n : ℕ) (ρ d ι ς : ℝ) (nlos : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ ricianChannel ρ d ι ς (nlos i)

lemma ricianChannelVec_def (n : ℕ) (ρ d ι ς : ℝ) (nlos : Fin n → ℂ) :
    ricianChannelVec n ρ d ι ς nlos = fun i ↦ ricianChannel ρ d ι ς (nlos i) :=
  rfl

/-- STAR-RIS-assisted AR Metaverse network with `K` AR users and `N` STAR-RIS elements,
containing system bandwidth `B`, noise PSD `δ²`, local switched capacitance `κ`, pixel bit
density `β`, BS computation capacity `F`, user spatial half-space assignment `i(k)`, wireless
channel vectors `h_{d,k}, h_r, h_{I,k}`, and positive user task/budget parameters. -/
@[ext]
structure StarRisNetwork (K N : ℕ) where
  /-- Total system bandwidth `B` (Hz). -/
  bandwidth : ℝ
  /-- Gaussian noise power spectral density `δ²` (W/Hz). -/
  noisePsd : ℝ
  /-- Switched capacitance coefficient `κ` of AR user CPU architecture. -/
  switchedCap : ℝ
  /-- Information bits per pixel `β`. -/
  pixelBits : ℝ
  /-- Maximum CPU-cycle frequency `F` of the BS edge Metaverse server. -/
  bsMaxFreq : ℝ
  /-- Half-space assignment `i(k) ∈ {r, t}` of the `k`-th AR user. -/
  space : Fin K → StarRisMode
  /-- Direct link channel coefficient `h_{d,k}` between BS and `k`-th AR user. -/
  directChannel : Fin K → ℂ
  /-- Channel vector `h_r ∈ ℂ^N` between BS and STAR-RIS. -/
  bsRisChannel : Fin N → ℂ
  /-- Channel vector `h_{I,k} ∈ ℂ^N` between STAR-RIS and `k`-th AR user. -/
  risUserChannel : Fin K → Fin N → ℂ
  /-- Local pre-processing computation workload `w_k` (CPU cycles) of `k`-th AR user. -/
  workload : Fin K → ℝ
  /-- Computation image frame side length `d_k` (pixels) of `k`-th AR user. -/
  modelSize : Fin K → ℝ
  /-- Edge CPU cycles required to process 1 bit of data `c_k` for `k`-th AR user. -/
  cyclesPerBit : Fin K → ℝ
  /-- Maximum local CPU-cycle frequency `f_{k,max}` of `k`-th AR user. -/
  userMaxFreq : Fin K → ℝ
  /-- Maximum uplink transmit power `p_{k,max}` of `k`-th AR user. -/
  userMaxPower : Fin K → ℝ
  /-- Maximum total energy budget `E_{k,max}` of `k`-th AR user. -/
  userMaxEnergy : Fin K → ℝ
  /-- Strict positivity of system bandwidth `B > 0`. -/
  bandwidth_pos : 0 < bandwidth
  /-- Strict positivity of noise power spectral density `δ² > 0`. -/
  noisePsd_pos : 0 < noisePsd
  /-- Strict positivity of switched capacitance `κ > 0`. -/
  switchedCap_pos : 0 < switchedCap
  /-- Strict positivity of pixel bit density `β > 0`. -/
  pixelBits_pos : 0 < pixelBits
  /-- Strict positivity of BS computing frequency `F > 0`. -/
  bsMaxFreq_pos : 0 < bsMaxFreq
  /-- Strict positivity of local computation workloads `w_k > 0`. -/
  workload_pos : ∀ k, 0 < workload k
  /-- Strict positivity of image resolutions `d_k > 0`. -/
  modelSize_pos : ∀ k, 0 < modelSize k
  /-- Strict positivity of edge CPU cycles per bit `c_k > 0`. -/
  cyclesPerBit_pos : ∀ k, 0 < cyclesPerBit k
  /-- Strict positivity of local CPU frequency bounds `f_{k,max} > 0`. -/
  userMaxFreq_pos : ∀ k, 0 < userMaxFreq k
  /-- Strict positivity of user transmit power bounds `p_{k,max} > 0`. -/
  userMaxPower_pos : ∀ k, 0 < userMaxPower k
  /-- Strict positivity of user energy budgets `E_{k,max} > 0`. -/
  userMaxEnergy_pos : ∀ k, 0 < userMaxEnergy k

section NetworkQuantities

variable {K N : ℕ} (net : StarRisNetwork K N)

/-- Local YUV-to-RGB pre-processing latency `T_{l,k} = w_k / f_{l,k}` at the `k`-th AR user. -/
noncomputable def localLatency (fL : Fin K → ℝ) (k : Fin K) : ℝ :=
  net.workload k / fL k

lemma localLatency_def (fL : Fin K → ℝ) (k : Fin K) :
    localLatency net fL k = net.workload k / fL k := rfl

lemma localLatency_pos {fL : Fin K → ℝ} (k : Fin K) (hk : 0 < fL k) :
    0 < localLatency net fL k :=
  div_pos (net.workload_pos k) hk

/-- Local computation energy consumption `E_{l,k} = κ f_{l,k}^2 w_k` at the `k`-th AR user. -/
noncomputable def localEnergy (fL : Fin K → ℝ) (k : Fin K) : ℝ :=
  net.switchedCap * fL k ^ 2 * net.workload k

lemma localEnergy_def (fL : Fin K → ℝ) (k : Fin K) :
    localEnergy net fL k = net.switchedCap * fL k ^ 2 * net.workload k := rfl

lemma localEnergy_nonneg (fL : Fin K → ℝ) (k : Fin K) : 0 ≤ localEnergy net fL k :=
  mul_nonneg (mul_nonneg net.switchedCap_pos.le (sq_nonneg _)) (net.workload_pos k).le

/-- Local energy equals `κ f_{l,k}^3 T_{l,k}` whenever `f_{l,k} ≠ 0`. -/
theorem localEnergy_eq_cubed_mul_localLatency {fL : Fin K → ℝ} {k : Fin K} (hf : fL k ≠ 0) :
    localEnergy net fL k = net.switchedCap * fL k ^ 3 * localLatency net fL k := by
  rw [localEnergy_def, localLatency_def]
  field_simp [hf]

/-- Effective complex channel `h_{d,k} + h_r^H Γ_{i(k)} h_{I,k}` of the `k`-th AR user. -/
noncomputable def effectiveChannel (cfg : StarRisConfig N) (k : Fin K) : ℂ :=
  net.directChannel k +
    star net.bsRisChannel ⬝ᵥ (cfg.coeffMatrix (net.space k) *ᵥ net.risUserChannel k)

lemma effectiveChannel_def (cfg : StarRisConfig N) (k : Fin K) :
    effectiveChannel net cfg k =
      net.directChannel k +
        star net.bsRisChannel ⬝ᵥ (cfg.coeffMatrix (net.space k) *ᵥ net.risUserChannel k) :=
  rfl

/-- Explicit sum formula for `effectiveChannel`:
`h_{d,k} + ∑ n, conj(h_{r,n}) * √γ_{i(k),n} * exp(I * θ_{i(k),n}) * h_{I,k,n}`. -/
theorem effectiveChannel_eq_sum (cfg : StarRisConfig N) (k : Fin K) :
    effectiveChannel net cfg k =
      net.directChannel k +
        ∑ n : Fin N,
          star (net.bsRisChannel n) * cfg.coeffVec (net.space k) n * net.risUserChannel k n := by
  rw [effectiveChannel_def]
  congr 1
  simp only [dotProduct, StarRisConfig.coeffMatrix_def, Matrix.mulVec_diagonal, Pi.star_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Baseband received signal at the base station
`y = ∑_k (h_{d,k} + h_r^H Γ_{i(k)} h_{I,k}) √p_k s_k + n_0` for transmitted user symbols
`s : Fin K → ℂ` and additive Gaussian noise sample `n0 : ℂ`. -/
noncomputable def receivedSignal (p : Fin K → ℝ) (cfg : StarRisConfig N)
    (s : Fin K → ℂ) (n0 : ℂ) : ℂ :=
  (∑ k : Fin K, effectiveChannel net cfg k * ((Real.sqrt (p k) : ℝ) : ℂ) * s k) + n0

lemma receivedSignal_def (p : Fin K → ℝ) (cfg : StarRisConfig N) (s : Fin K → ℂ) (n0 : ℂ) :
    receivedSignal net p cfg s n0 =
      (∑ k : Fin K, effectiveChannel net cfg k * ((Real.sqrt (p k) : ℝ) : ℂ) * s k) + n0 :=
  rfl

/-- Effective real channel power gain `|h_{d,k} + h_r^H Γ_{i(k)} h_{I,k}|^2`. -/
noncomputable def effectiveGain (cfg : StarRisConfig N) (k : Fin K) : ℝ :=
  ‖effectiveChannel net cfg k‖ ^ 2

lemma effectiveGain_def (cfg : StarRisConfig N) (k : Fin K) :
    effectiveGain net cfg k = ‖effectiveChannel net cfg k‖ ^ 2 := rfl

lemma effectiveGain_nonneg (cfg : StarRisConfig N) (k : Fin K) :
    0 ≤ effectiveGain net cfg k :=
  sq_nonneg _

/-- SDMA co-channel interference plus noise denominator
`∑_{j ≠ k} p_j |h_{d,j} + h_r^H Γ_{i(j)} h_{I,j}|^2 + B δ²` for the `k`-th AR user. -/
noncomputable def sdmaInterference (p : Fin K → ℝ) (cfg : StarRisConfig N) (k : Fin K) : ℝ :=
  (∑ j ∈ Finset.univ.erase k, p j * effectiveGain net cfg j) + net.bandwidth * net.noisePsd

lemma sdmaInterference_def (p : Fin K → ℝ) (cfg : StarRisConfig N) (k : Fin K) :
    sdmaInterference net p cfg k =
      (∑ j ∈ Finset.univ.erase k, p j * effectiveGain net cfg j) + net.bandwidth * net.noisePsd :=
  rfl

lemma sdmaInterference_pos {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j) (cfg : StarRisConfig N)
    (k : Fin K) : 0 < sdmaInterference net p cfg k := by
  rw [sdmaInterference_def]
  have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase k, p j * effectiveGain net cfg j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (effectiveGain_nonneg net cfg j)
  linarith [mul_pos net.bandwidth_pos net.noisePsd_pos]

/-- Total received signal plus interference plus noise power
`∑_{j ∈ K} p_j |h_{d,j} + h_r^H Γ_{i(j)} h_{I,j}|^2 + B δ²`. -/
noncomputable def sdmaSignalPlusInterference (p : Fin K → ℝ) (cfg : StarRisConfig N) : ℝ :=
  (∑ j : Fin K, p j * effectiveGain net cfg j) + net.bandwidth * net.noisePsd

lemma sdmaSignalPlusInterference_def (p : Fin K → ℝ) (cfg : StarRisConfig N) :
    sdmaSignalPlusInterference net p cfg =
      (∑ j : Fin K, p j * effectiveGain net cfg j) + net.bandwidth * net.noisePsd :=
  rfl

/-- Decomposition of `sdmaSignalPlusInterference net p cfg` into user `k`'s desired received
signal power `p k * effectiveGain net cfg k` and co-channel interference plus noise
`sdmaInterference net p cfg k`. -/
theorem sdmaSignalPlusInterference_eq (p : Fin K → ℝ) (cfg : StarRisConfig N) (k : Fin K) :
    sdmaSignalPlusInterference net p cfg =
      p k * effectiveGain net cfg k + sdmaInterference net p cfg k := by
  rw [sdmaSignalPlusInterference_def, sdmaInterference_def,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ p j * effectiveGain net cfg j) (Finset.mem_univ k)]
  ring

lemma sdmaSignalPlusInterference_pos {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j) (cfg : StarRisConfig N) :
    0 < sdmaSignalPlusInterference net p cfg := by
  rcases isEmpty_or_nonempty (Fin K) with hemp | hne
  · rw [sdmaSignalPlusInterference_def, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    exact mul_pos net.bandwidth_pos net.noisePsd_pos
  · obtain ⟨k₀⟩ := hne
    rw [sdmaSignalPlusInterference_eq net p cfg k₀]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (hp k₀) (effectiveGain_nonneg net cfg k₀))
      (sdmaInterference_pos net hp cfg k₀)

/-- Uplink SDMA transmission rate
`R_k = B log_2(1 + p_k |g_k|^2 / (∑_{j≠k} p_j |g_j|^2 + B δ²))`. -/
noncomputable def sdmaRate (p : Fin K → ℝ) (cfg : StarRisConfig N) (k : Fin K) : ℝ :=
  net.bandwidth * Real.logb 2 (1 + p k * effectiveGain net cfg k / sdmaInterference net p cfg k)

lemma sdmaRate_def (p : Fin K → ℝ) (cfg : StarRisConfig N) (k : Fin K) :
    sdmaRate net p cfg k =
      net.bandwidth *
        Real.logb 2 (1 + p k * effectiveGain net cfg k / sdmaInterference net p cfg k) :=
  rfl

/-- Natural-logarithm difference form of `sdmaRate`:
`R_k = (B / ln 2) * (ln(∑_j p_j |g_j|^2 + B δ²) - ln(∑_{j≠k} p_j |g_j|^2 + B δ²))`. -/
theorem sdmaRate_eq_log_ratio {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j) (cfg : StarRisConfig N)
    (k : Fin K) :
    sdmaRate net p cfg k =
      (net.bandwidth / Real.log 2) *
        (Real.log (sdmaSignalPlusInterference net p cfg) -
          Real.log (sdmaInterference net p cfg k)) := by
  have hint : 0 < sdmaInterference net p cfg k := sdmaInterference_pos net hp cfg k
  have htot : 0 < sdmaSignalPlusInterference net p cfg :=
    sdmaSignalPlusInterference_pos net hp cfg
  have harg : 1 + p k * effectiveGain net cfg k / sdmaInterference net p cfg k =
      sdmaSignalPlusInterference net p cfg / sdmaInterference net p cfg k := by
    rw [sdmaSignalPlusInterference_eq net p cfg k, add_comm]
    field_simp [hint.ne']
  rw [sdmaRate_def, harg, Real.logb, Real.log_div htot.ne' hint.ne']
  ring

/-- Uplink communication delay `T_{c,k} = β d_k^2 / R_k` for the `k`-th AR user. -/
noncomputable def commLatency (p : Fin K → ℝ) (cfg : StarRisConfig N) (k : Fin K) : ℝ :=
  net.pixelBits * net.modelSize k ^ 2 / sdmaRate net p cfg k

lemma commLatency_def (p : Fin K → ℝ) (cfg : StarRisConfig N) (k : Fin K) :
    commLatency net p cfg k = net.pixelBits * net.modelSize k ^ 2 / sdmaRate net p cfg k := rfl

/-- Uplink communication energy consumption `E_{c,k} = p_k T_{c,k} = β p_k d_k^2 / R_k`. -/
noncomputable def commEnergy (p : Fin K → ℝ) (cfg : StarRisConfig N) (k : Fin K) : ℝ :=
  p k * commLatency net p cfg k

lemma commEnergy_def (p : Fin K → ℝ) (cfg : StarRisConfig N) (k : Fin K) :
    commEnergy net p cfg k = p k * commLatency net p cfg k := rfl

lemma commEnergy_eq_div (p : Fin K → ℝ) (cfg : StarRisConfig N) (k : Fin K) :
    commEnergy net p cfg k = net.pixelBits * p k * net.modelSize k ^ 2 / sdmaRate net p cfg k := by
  rw [commEnergy_def, commLatency_def]
  ring

/-- Total energy consumption `E_k = E_{l,k} + E_{c,k}` of the `k`-th AR user. -/
noncomputable def totalEnergy (fL p : Fin K → ℝ) (cfg : StarRisConfig N) (k : Fin K) : ℝ :=
  localEnergy net fL k + commEnergy net p cfg k

lemma totalEnergy_def (fL p : Fin K → ℝ) (cfg : StarRisConfig N) (k : Fin K) :
    totalEnergy net fL p cfg k = localEnergy net fL k + commEnergy net p cfg k := rfl

/-- Edge Metaverse server processing latency `T_{s,k} = β d_k^2 c_k / f_{s,k}` for user `k`. -/
noncomputable def edgeLatency (fS : Fin K → ℝ) (k : Fin K) : ℝ :=
  net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k / fS k

lemma edgeLatency_def (fS : Fin K → ℝ) (k : Fin K) :
    edgeLatency net fS k = net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k / fS k := rfl

/-- Total end-to-end service latency `T_k = T_{l,k} + T_{c,k} + T_{s,k}` of user `k`. -/
noncomputable def totalLatency (fL p : Fin K → ℝ) (cfg : StarRisConfig N) (fS : Fin K → ℝ)
    (k : Fin K) : ℝ :=
  localLatency net fL k + commLatency net p cfg k + edgeLatency net fS k

lemma totalLatency_def (fL p : Fin K → ℝ) (cfg : StarRisConfig N) (fS : Fin K → ℝ) (k : Fin K) :
    totalLatency net fL p cfg fS k =
      localLatency net fL k + commLatency net p cfg k + edgeLatency net fS k :=
  rfl

end NetworkQuantities

/-! ### 3. Joint Resource Allocation and STAR-RIS Minimax Problem (Eqs. (5)–(6)) -/

/-- Joint decision variables `(f_l, p, Γ_r, Γ_t, f_s)` for SDMA service latency minimization. -/
@[ext]
structure SdmaSchedule (K N : ℕ) where
  /-- Local CPU-cycle frequencies `f_{l,k}` of AR users. -/
  fL : Fin K → ℝ
  /-- Uplink transmission powers `p_k` of AR users. -/
  p : Fin K → ℝ
  /-- STAR-RIS reflection and transmission coefficient matrices `(Γ_r, Γ_t)`. -/
  cfg : StarRisConfig N
  /-- Edge server computation resource allocation `f_{s,k}` of the BS. -/
  fS : Fin K → ℝ

section MinimaxProblem

variable {K N : ℕ} (net : StarRisNetwork K N)

/-- Feasibility predicate for the SDMA minimax service-latency problem, enforcing hardware CPU,
transmit power, total energy, and base station computation budgets together with strict positivity
of `f_{l,k}, f_{s,k}` and transmission rates `R_k`. -/
def IsSdmaFeasible (s : SdmaSchedule K N) : Prop :=
  (∀ k, 0 < s.fL k ∧ s.fL k ≤ net.userMaxFreq k) ∧
  (∀ k, 0 ≤ s.p k ∧ s.p k ≤ net.userMaxPower k) ∧
  (∀ k, 0 < sdmaRate net s.p s.cfg k) ∧
  (∀ k, totalEnergy net s.fL s.p s.cfg k ≤ net.userMaxEnergy k) ∧
  (∑ k : Fin K, s.fS k ≤ net.bsMaxFreq) ∧
  (∀ k, 0 < s.fS k)

lemma isSdmaFeasible_def (s : SdmaSchedule K N) :
    IsSdmaFeasible net s =
      ((∀ k, 0 < s.fL k ∧ s.fL k ≤ net.userMaxFreq k) ∧
       (∀ k, 0 ≤ s.p k ∧ s.p k ≤ net.userMaxPower k) ∧
       (∀ k, 0 < sdmaRate net s.p s.cfg k) ∧
       (∀ k, totalEnergy net s.fL s.p s.cfg k ≤ net.userMaxEnergy k) ∧
       (∑ k : Fin K, s.fS k ≤ net.bsMaxFreq) ∧
       (∀ k, 0 < s.fS k)) :=
  rfl

/-- Benchmark feasibility for conventional reflecting-only RIS (`γ_{r,n} = 1, γ_{t,n} = 0`). -/
def IsReflectingRisFeasible (s : SdmaSchedule K N) : Prop :=
  IsSdmaFeasible net s ∧ s.cfg.IsReflectingOnly

lemma isReflectingRisFeasible_def (s : SdmaSchedule K N) :
    IsReflectingRisFeasible net s = (IsSdmaFeasible net s ∧ s.cfg.IsReflectingOnly) := rfl

/-- Benchmark feasibility for transmitting-only RIS (`γ_{r,n} = 0, γ_{t,n} = 1`). -/
def IsTransmittingRisFeasible (s : SdmaSchedule K N) : Prop :=
  IsSdmaFeasible net s ∧ s.cfg.IsTransmittingOnly

lemma isTransmittingRisFeasible_def (s : SdmaSchedule K N) :
    IsTransmittingRisFeasible net s = (IsSdmaFeasible net s ∧ s.cfg.IsTransmittingOnly) := rfl

/-- Benchmark feasibility for equal energy-splitting STAR-RIS (`γ_{r,n} = γ_{t,n} = 1/2`). -/
def IsEqualSplittingRisFeasible (s : SdmaSchedule K N) : Prop :=
  IsSdmaFeasible net s ∧ s.cfg.IsEqualSplitting

lemma isEqualSplittingRisFeasible_def (s : SdmaSchedule K N) :
    IsEqualSplittingRisFeasible net s = (IsSdmaFeasible net s ∧ s.cfg.IsEqualSplitting) := rfl

/-- Worst-case user service latency `max_{k ∈ K} (T_{l,k} + T_{c,k} + T_{s,k})` for a nonempty
user population `[NeZero K]`. -/
noncomputable def maxServiceLatency [NeZero K] (s : SdmaSchedule K N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (totalLatency net s.fL s.p s.cfg s.fS)

lemma maxServiceLatency_def [NeZero K] (s : SdmaSchedule K N) :
    maxServiceLatency net s =
      Finset.univ.sup' Finset.univ_nonempty (totalLatency net s.fL s.p s.cfg s.fS) :=
  rfl

lemma totalLatency_le_maxServiceLatency [NeZero K] (s : SdmaSchedule K N) (k : Fin K) :
    totalLatency net s.fL s.p s.cfg s.fS k ≤ maxServiceLatency net s :=
  Finset.le_sup' (totalLatency net s.fL s.p s.cfg s.fS) (Finset.mem_univ k)

lemma maxServiceLatency_le_iff [NeZero K] (s : SdmaSchedule K N) {t : ℝ} :
    maxServiceLatency net s ≤ t ↔ ∀ k, totalLatency net s.fL s.p s.cfg s.fS k ≤ t :=
  ⟨fun h k ↦ (totalLatency_le_maxServiceLatency net s k).trans h,
   fun h ↦ Finset.sup'_le _ _ fun k _ ↦ h k⟩

lemma maxServiceLatency_pos [NeZero K] {s : SdmaSchedule K N} (hs : IsSdmaFeasible net s) :
    0 < maxServiceLatency net s := by
  let k₀ : Fin K := 0
  have hl := div_pos (net.workload_pos k₀) (hs.1 k₀).1
  have hc := div_pos (mul_pos net.pixelBits_pos (sq_pos_of_pos (net.modelSize_pos k₀)))
    (hs.2.2.1 k₀)
  have he := div_pos
    (mul_pos (mul_pos net.pixelBits_pos (sq_pos_of_pos (net.modelSize_pos k₀)))
      (net.cyclesPerBit_pos k₀))
    (hs.2.2.2.2.2 k₀)
  have htot : 0 < totalLatency net s.fL s.p s.cfg s.fS k₀ := by
    rw [totalLatency_def, localLatency_def, commLatency_def, edgeLatency_def]
    linarith
  exact htot.trans_le (totalLatency_le_maxServiceLatency net s k₀)

/-- Epigraph feasibility predicate: `(s, t)` is feasible if and only if `IsSdmaFeasible net s`
and `T_{l,k} + T_{c,k} + T_{s,k} ≤ t` for all `k ∈ K`. -/
def IsEpigraphFeasible (s : SdmaSchedule K N) (t : ℝ) : Prop :=
  IsSdmaFeasible net s ∧ ∀ k, totalLatency net s.fL s.p s.cfg s.fS k ≤ t

lemma isEpigraphFeasible_def (s : SdmaSchedule K N) (t : ℝ) :
    IsEpigraphFeasible net s t =
      (IsSdmaFeasible net s ∧ ∀ k, totalLatency net s.fL s.p s.cfg s.fS k ≤ t) :=
  rfl

/-- Epigraph characterization: `(s, t)` is epigraph-feasible if and only if `s` is SDMA-feasible
and `maxServiceLatency net s ≤ t`. -/
theorem isEpigraphFeasible_iff_maxServiceLatency_le [NeZero K] (s : SdmaSchedule K N) (t : ℝ) :
    IsEpigraphFeasible net s t ↔ IsSdmaFeasible net s ∧ maxServiceLatency net s ≤ t := by
  rw [isEpigraphFeasible_def, maxServiceLatency_le_iff]

/-- Exact equivalence of minimax service-latency minimization and its epigraph reformulation:
`s*` minimizes `maxServiceLatency net` over `IsSdmaFeasible net` if and only if
`(s*, maxServiceLatency net s*)` minimizes `t` over `IsEpigraphFeasible net`. -/
theorem epigraph_minimax_equiv [NeZero K] (sStar : SdmaSchedule K N) :
    (IsSdmaFeasible net sStar ∧
      ∀ s, IsSdmaFeasible net s → maxServiceLatency net sStar ≤ maxServiceLatency net s) ↔
    (IsEpigraphFeasible net sStar (maxServiceLatency net sStar) ∧
      ∀ s t, IsEpigraphFeasible net s t → maxServiceLatency net sStar ≤ t) := by
  refine ⟨fun ⟨hs, hmin⟩ ↦ ?_, fun ⟨hepi, hmin⟩ ↦ ?_⟩
  · refine ⟨(isEpigraphFeasible_iff_maxServiceLatency_le net sStar _).mpr ⟨hs, le_rfl⟩,
      fun s t hst ↦ ?_⟩
    obtain ⟨hs', hle⟩ := (isEpigraphFeasible_iff_maxServiceLatency_le net s t).mp hst
    exact (hmin s hs').trans hle
  · obtain ⟨hs, _⟩ := (isEpigraphFeasible_iff_maxServiceLatency_le net sStar _).mp hepi
    refine ⟨hs, fun s hs' ↦ hmin s (maxServiceLatency net s)
      ((isEpigraphFeasible_iff_maxServiceLatency_le net s _).mpr ⟨hs', le_rfl⟩)⟩

end MinimaxProblem

/-! ### 4. Subproblems, Matrix Lifting, KKT Conditions, FDMA, and Algorithms -/

section SubproblemsAndLifting

variable {K N : ℕ} (net : StarRisNetwork K N)

/-- Fenchel-conjugate concave rate lower bound
`(B / ln 2) (ln(∑_m p_m |g_m|^2 + B δ²) - y_k (∑_{j≠k} p_j |g_j|^2 + B δ²) + ln y_k + 1)`. -/
noncomputable def sdmaRateSurrogate (p : Fin K → ℝ) (cfg : StarRisConfig N) (y : Fin K → ℝ)
    (k : Fin K) : ℝ :=
  (net.bandwidth / Real.log 2) *
    (Real.log (sdmaSignalPlusInterference net p cfg) -
      y k * sdmaInterference net p cfg k + Real.log (y k) + 1)

lemma sdmaRateSurrogate_def (p : Fin K → ℝ) (cfg : StarRisConfig N) (y : Fin K → ℝ) (k : Fin K) :
    sdmaRateSurrogate net p cfg y k =
      (net.bandwidth / Real.log 2) *
        (Real.log (sdmaSignalPlusInterference net p cfg) -
          y k * sdmaInterference net p cfg k + Real.log (y k) + 1) :=
  rfl

/-- Feasibility of `(p, t)` for the SDMA transmit power control subproblem given
`(f_l, f_s, Γ_r, Γ_t, y)`, with positive surrogate rate `R_k > 0`, `T_{l,k} + T_{s,k} < t`, and
`E_{l,k} < E_{k,max}` guarding division. -/
def IsPowerSubproblemFeasible (fL fS : Fin K → ℝ) (cfg : StarRisConfig N) (y p : Fin K → ℝ)
    (t : ℝ) : Prop :=
  (∀ k, 0 ≤ p k ∧ p k ≤ net.userMaxPower k) ∧
  (∀ k, 0 < sdmaRateSurrogate net p cfg y k) ∧
  (∀ k, localLatency net fL k + edgeLatency net fS k < t) ∧
  (∀ k, net.pixelBits * net.modelSize k ^ 2 / (t - localLatency net fL k - edgeLatency net fS k) ≤
    sdmaRateSurrogate net p cfg y k) ∧
  (∀ k, localEnergy net fL k < net.userMaxEnergy k) ∧
  (∀ k, net.pixelBits * p k * net.modelSize k ^ 2 / (net.userMaxEnergy k - localEnergy net fL k) ≤
    sdmaRateSurrogate net p cfg y k)

lemma isPowerSubproblemFeasible_def (fL fS : Fin K → ℝ) (cfg : StarRisConfig N) (y p : Fin K → ℝ)
    (t : ℝ) :
    IsPowerSubproblemFeasible net fL fS cfg y p t =
      ((∀ k, 0 ≤ p k ∧ p k ≤ net.userMaxPower k) ∧
       (∀ k, 0 < sdmaRateSurrogate net p cfg y k) ∧
       (∀ k, localLatency net fL k + edgeLatency net fS k < t) ∧
       (∀ k, net.pixelBits * net.modelSize k ^ 2 /
          (t - localLatency net fL k - edgeLatency net fS k) ≤
        sdmaRateSurrogate net p cfg y k) ∧
       (∀ k, localEnergy net fL k < net.userMaxEnergy k) ∧
       (∀ k, net.pixelBits * p k * net.modelSize k ^ 2 /
          (net.userMaxEnergy k - localEnergy net fL k) ≤
        sdmaRateSurrogate net p cfg y k)) :=
  rfl

/-- Lifted STAR-RIS beamforming vector `v̂_i = [v_i^T, 1]^T ∈ ℂ^{N+1}` whose first `N` entries
are `√γ_{i,n} e^{jθ_{i,n}}` and whose last entry is `1`. -/
noncomputable def risSteeringVec (N : ℕ) (γ θ : Fin N → ℝ) : Fin (N + 1) → ℂ :=
  Fin.snoc (fun n ↦ (Real.sqrt (γ n) : ℂ) * Complex.exp (Complex.I * (θ n : ℂ))) 1

@[simp] lemma risSteeringVec_castSucc (N : ℕ) (γ θ : Fin N → ℝ) (n : Fin N) :
    risSteeringVec N γ θ n.castSucc =
      (Real.sqrt (γ n) : ℂ) * Complex.exp (Complex.I * (θ n : ℂ)) :=
  Fin.snoc_castSucc _ _ n

@[simp] lemma risSteeringVec_last (N : ℕ) (γ θ : Fin N → ℝ) :
    risSteeringVec N γ θ (Fin.last N) = 1 :=
  Fin.snoc_last _ _

/-- Lifted channel vector `h_k ∈ ℂ^{N+1}` defined so that
`h_k^H = [h_r^H diag(h_{I,k}), h_{d,k}]`, i.e., `h_{k,n} = h_{r,n} * conj(h_{I,k,n})` for
`n < N` and `h_{k,N} = conj(h_{d,k})`. -/
def cascadedChannelVec (k : Fin K) : Fin (N + 1) → ℂ :=
  Fin.snoc (fun n ↦ net.bsRisChannel n * star (net.risUserChannel k n))
    (star (net.directChannel k))

@[simp] lemma cascadedChannelVec_castSucc (k : Fin K) (n : Fin N) :
    cascadedChannelVec net k n.castSucc =
      net.bsRisChannel n * star (net.risUserChannel k n) :=
  Fin.snoc_castSucc _ _ n

@[simp] lemma cascadedChannelVec_last (k : Fin K) :
    cascadedChannelVec net k (Fin.last N) = star (net.directChannel k) :=
  Fin.snoc_last _ _

/-- Lifted rank-one Hermitian beamforming matrix `V̂_i = v̂_i v̂_i^H ∈ ℂ^{(N+1)×(N+1)}` for
`i ∈ {r, t}`. -/
noncomputable def liftedBeamMatrix (cfg : StarRisConfig N) (m : StarRisMode) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.vecMulVec (risSteeringVec N (cfg.amp m) (cfg.phase m))
    (star (risSteeringVec N (cfg.amp m) (cfg.phase m)))

lemma liftedBeamMatrix_def (cfg : StarRisConfig N) (m : StarRisMode) :
    liftedBeamMatrix cfg m =
      Matrix.vecMulVec (risSteeringVec N (cfg.amp m) (cfg.phase m))
        (star (risSteeringVec N (cfg.amp m) (cfg.phase m))) :=
  rfl

/-- Lifted rank-one Hermitian channel matrix `H_k = h_k h_k^H ∈ ℂ^{(N+1)×(N+1)}` for user `k`. -/
def liftedChannelMatrix (k : Fin K) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.vecMulVec (cascadedChannelVec net k) (star (cascadedChannelVec net k))

lemma liftedChannelMatrix_def (k : Fin K) :
    liftedChannelMatrix net k =
      Matrix.vecMulVec (cascadedChannelVec net k) (star (cascadedChannelVec net k)) :=
  rfl

/-- Helper selecting `Vt` or `Vr` according to `mode : StarRisMode`. -/
def selectModeMatrix {α : Type*} (m : StarRisMode) (matR matT : α) : α :=
  m.choose matR matT

@[simp, grind =] lemma selectModeMatrix_reflect {α : Type*} (matR matT : α) :
    selectModeMatrix .reflect matR matT = matR := rfl

@[simp, grind =] lemma selectModeMatrix_transmit {α : Type*} (matR matT : α) :
    selectModeMatrix .transmit matR matT = matT := rfl

/-- Lifted surrogate uplink rate `R_k(p, V̂_t, V̂_r, y_k)` expressed via matrix traces
`Tr(V̂_{i(j)} H_j)`. -/
noncomputable def sdmaRateLifted (p : Fin K → ℝ)
    (Vt Vr : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (y : Fin K → ℝ) (k : Fin K) : ℝ :=
  let g : Fin K → ℝ := fun j ↦
    ((selectModeMatrix (net.space j) Vr Vt * liftedChannelMatrix net j).trace).re
  (net.bandwidth / Real.log 2) *
    (Real.log ((∑ j : Fin K, p j * g j) + net.bandwidth * net.noisePsd) -
      y k * ((∑ j ∈ Finset.univ.erase k, p j * g j) + net.bandwidth * net.noisePsd) +
      Real.log (y k) + 1)

lemma sdmaRateLifted_def (p : Fin K → ℝ) (Vt Vr : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (y : Fin K → ℝ) (k : Fin K) :
    sdmaRateLifted net p Vt Vr y k =
      (net.bandwidth / Real.log 2) *
        (Real.log ((∑ j : Fin K,
            p j * ((selectModeMatrix (net.space j) Vr Vt * liftedChannelMatrix net j).trace).re) +
            net.bandwidth * net.noisePsd) -
          y k * ((∑ j ∈ Finset.univ.erase k,
            p j * ((selectModeMatrix (net.space j) Vr Vt * liftedChannelMatrix net j).trace).re) +
            net.bandwidth * net.noisePsd) +
          Real.log (y k) + 1) :=
  rfl

/-- Feasibility for the rank-one lifted STAR-RIS coefficient matrix subproblem in
`(V̂_t, V̂_r, γ_t, γ_r, t)`. -/
def IsBeamformingSubproblemFeasible (fL p fS y : Fin K → ℝ)
    (Vt Vr : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (γt γr : Fin N → ℝ) (t : ℝ) : Prop :=
  (∀ k, 0 < sdmaRateLifted net p Vt Vr y k) ∧
  (∀ k, localLatency net fL k + edgeLatency net fS k < t) ∧
  (∀ k, net.pixelBits * net.modelSize k ^ 2 / (t - localLatency net fL k - edgeLatency net fS k) ≤
    sdmaRateLifted net p Vt Vr y k) ∧
  (∀ k, localEnergy net fL k < net.userMaxEnergy k) ∧
  (∀ k, net.pixelBits * p k * net.modelSize k ^ 2 / (net.userMaxEnergy k - localEnergy net fL k) ≤
    sdmaRateLifted net p Vt Vr y k) ∧
  (∀ n, Vt n.castSucc n.castSucc = (γt n : ℂ) ∧ Vr n.castSucc n.castSucc = (γr n : ℂ)) ∧
  Vt (Fin.last N) (Fin.last N) = 1 ∧ Vr (Fin.last N) (Fin.last N) = 1 ∧
  Vt.PosSemidef ∧ Vr.PosSemidef ∧
  Vt.rank = 1 ∧ Vr.rank = 1 ∧
  (∀ n, γt n + γr n = 1) ∧
  (∀ n, 0 ≤ γt n ∧ 0 ≤ γr n)

/-- Feasibility for the semidefinite relaxation obtained by dropping the rank-one constraints on
`(V̂_t, V̂_r)`. -/
def IsSdpRelaxationFeasible (fL p fS y : Fin K → ℝ)
    (Vt Vr : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (γt γr : Fin N → ℝ) (t : ℝ) : Prop :=
  (∀ k, 0 < sdmaRateLifted net p Vt Vr y k) ∧
  (∀ k, localLatency net fL k + edgeLatency net fS k < t) ∧
  (∀ k, net.pixelBits * net.modelSize k ^ 2 / (t - localLatency net fL k - edgeLatency net fS k) ≤
    sdmaRateLifted net p Vt Vr y k) ∧
  (∀ k, localEnergy net fL k < net.userMaxEnergy k) ∧
  (∀ k, net.pixelBits * p k * net.modelSize k ^ 2 / (net.userMaxEnergy k - localEnergy net fL k) ≤
    sdmaRateLifted net p Vt Vr y k) ∧
  (∀ n, Vt n.castSucc n.castSucc = (γt n : ℂ) ∧ Vr n.castSucc n.castSucc = (γr n : ℂ)) ∧
  Vt (Fin.last N) (Fin.last N) = 1 ∧ Vr (Fin.last N) (Fin.last N) = 1 ∧
  Vt.PosSemidef ∧ Vr.PosSemidef ∧
  (∀ n, γt n + γr n = 1) ∧
  (∀ n, 0 ≤ γt n ∧ 0 ≤ γr n)

lemma isBeamformingSubproblemFeasible_def (fL p fS y : Fin K → ℝ)
    (Vt Vr : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (γt γr : Fin N → ℝ) (t : ℝ) :
    IsBeamformingSubproblemFeasible net fL p fS y Vt Vr γt γr t =
      ((∀ k, 0 < sdmaRateLifted net p Vt Vr y k) ∧
       (∀ k, localLatency net fL k + edgeLatency net fS k < t) ∧
       (∀ k, net.pixelBits * net.modelSize k ^ 2 /
          (t - localLatency net fL k - edgeLatency net fS k) ≤
        sdmaRateLifted net p Vt Vr y k) ∧
       (∀ k, localEnergy net fL k < net.userMaxEnergy k) ∧
       (∀ k, net.pixelBits * p k * net.modelSize k ^ 2 /
          (net.userMaxEnergy k - localEnergy net fL k) ≤
        sdmaRateLifted net p Vt Vr y k) ∧
       (∀ n, Vt n.castSucc n.castSucc = (γt n : ℂ) ∧ Vr n.castSucc n.castSucc = (γr n : ℂ)) ∧
       Vt (Fin.last N) (Fin.last N) = 1 ∧ Vr (Fin.last N) (Fin.last N) = 1 ∧
       Vt.PosSemidef ∧ Vr.PosSemidef ∧
       Vt.rank = 1 ∧ Vr.rank = 1 ∧
       (∀ n, γt n + γr n = 1) ∧
       (∀ n, 0 ≤ γt n ∧ 0 ≤ γr n)) :=
  rfl

lemma isSdpRelaxationFeasible_def (fL p fS y : Fin K → ℝ)
    (Vt Vr : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (γt γr : Fin N → ℝ) (t : ℝ) :
    IsSdpRelaxationFeasible net fL p fS y Vt Vr γt γr t =
      ((∀ k, 0 < sdmaRateLifted net p Vt Vr y k) ∧
       (∀ k, localLatency net fL k + edgeLatency net fS k < t) ∧
       (∀ k, net.pixelBits * net.modelSize k ^ 2 /
          (t - localLatency net fL k - edgeLatency net fS k) ≤
        sdmaRateLifted net p Vt Vr y k) ∧
       (∀ k, localEnergy net fL k < net.userMaxEnergy k) ∧
       (∀ k, net.pixelBits * p k * net.modelSize k ^ 2 /
          (net.userMaxEnergy k - localEnergy net fL k) ≤
        sdmaRateLifted net p Vt Vr y k) ∧
       (∀ n, Vt n.castSucc n.castSucc = (γt n : ℂ) ∧ Vr n.castSucc n.castSucc = (γr n : ℂ)) ∧
       Vt (Fin.last N) (Fin.last N) = 1 ∧ Vr (Fin.last N) (Fin.last N) = 1 ∧
       Vt.PosSemidef ∧ Vr.PosSemidef ∧
       (∀ n, γt n + γr n = 1) ∧
       (∀ n, 0 ≤ γt n ∧ 0 ≤ γr n)) :=
  rfl

lemma isBeamformingSubproblemFeasible_iff_sdp_and_rank (fL p fS y : Fin K → ℝ)
    (Vt Vr : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (γt γr : Fin N → ℝ) (t : ℝ) :
    IsBeamformingSubproblemFeasible net fL p fS y Vt Vr γt γr t ↔
      IsSdpRelaxationFeasible net fL p fS y Vt Vr γt γr t ∧ Vt.rank = 1 ∧ Vr.rank = 1 := by
  rw [isBeamformingSubproblemFeasible_def, isSdpRelaxationFeasible_def]
  tauto

lemma IsSdpRelaxationFeasible.vt_posSemidef {fL p fS y : Fin K → ℝ}
    {Vt Vr : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {γt γr : Fin N → ℝ} {t : ℝ}
    (h : IsSdpRelaxationFeasible net fL p fS y Vt Vr γt γr t) : Vt.PosSemidef :=
  h.2.2.2.2.2.2.2.2.1

lemma IsSdpRelaxationFeasible.vr_posSemidef {fL p fS y : Fin K → ℝ}
    {Vt Vr : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {γt γr : Fin N → ℝ} {t : ℝ}
    (h : IsSdpRelaxationFeasible net fL p fS y Vt Vr γt γr t) : Vr.PosSemidef :=
  h.2.2.2.2.2.2.2.2.2.1

/-- Feasibility for the local CPU-cycle frequency optimization subproblem given
`(p, Γ_r, Γ_t, y)`. -/
def IsLocalFreqSubproblemFeasible (p : Fin K → ℝ) (cfg : StarRisConfig N) (y fL : Fin K → ℝ) :
    Prop :=
  (∀ k, net.switchedCap * net.workload k * fL k ^ 2 +
    net.pixelBits * p k * net.modelSize k ^ 2 / sdmaRateSurrogate net p cfg y k ≤
      net.userMaxEnergy k) ∧
  (∀ k, 0 < fL k ∧ fL k ≤ net.userMaxFreq k)

lemma isLocalFreqSubproblemFeasible_def (p : Fin K → ℝ) (cfg : StarRisConfig N)
    (y fL : Fin K → ℝ) :
    IsLocalFreqSubproblemFeasible net p cfg y fL =
      ((∀ k, net.switchedCap * net.workload k * fL k ^ 2 +
          net.pixelBits * p k * net.modelSize k ^ 2 / sdmaRateSurrogate net p cfg y k ≤
            net.userMaxEnergy k) ∧
       (∀ k, 0 < fL k ∧ fL k ≤ net.userMaxFreq k)) :=
  rfl

/-- Feasibility for the base station edge computation resource allocation subproblem given fixed
local latencies `tL k` and communication latencies `tC k`. -/
def IsBsSubproblemFeasible (tL tC fS : Fin K → ℝ) (t : ℝ) : Prop :=
  (∀ k, tL k + tC k + edgeLatency net fS k ≤ t) ∧
  (∑ k : Fin K, fS k ≤ net.bsMaxFreq) ∧
  (∀ k, 0 < fS k)

lemma isBsSubproblemFeasible_def (tL tC fS : Fin K → ℝ) (t : ℝ) :
    IsBsSubproblemFeasible net tL tC fS t =
      ((∀ k, tL k + tC k + edgeLatency net fS k ≤ t) ∧
       (∑ k : Fin K, fS k ≤ net.bsMaxFreq) ∧
       (∀ k, 0 < fS k)) :=
  rfl

/-- Karush-Kuhn-Tucker (KKT) optimality conditions for the base station computation resource
allocation subproblem with Lagrange multipliers `a_{1,k}` for user latency constraints and `a_2`
for the total base station computation budget. -/
def IsBsKktPoint (tL tC fS : Fin K → ℝ) (t : ℝ) (a1 : Fin K → ℝ) (a2 : ℝ) : Prop :=
  IsBsSubproblemFeasible net tL tC fS t ∧
  (∀ k, -a1 k * (net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k / fS k ^ 2) + a2 = 0) ∧
  (1 - ∑ k : Fin K, a1 k = 0) ∧
  (∀ k, a1 k * (tL k + tC k + net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k / fS k - t) =
    0) ∧
  (a2 * (∑ k : Fin K, fS k - net.bsMaxFreq) = 0) ∧
  (∀ k, 0 ≤ a1 k) ∧
  0 ≤ a2

lemma isBsKktPoint_def (tL tC fS : Fin K → ℝ) (t : ℝ) (a1 : Fin K → ℝ) (a2 : ℝ) :
    IsBsKktPoint net tL tC fS t a1 a2 =
      (IsBsSubproblemFeasible net tL tC fS t ∧
       (∀ k, -a1 k * (net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k / fS k ^ 2) + a2 =
          0) ∧
       (1 - ∑ k : Fin K, a1 k = 0) ∧
       (∀ k, a1 k *
          (tL k + tC k + net.pixelBits * net.modelSize k ^ 2 * net.cyclesPerBit k / fS k - t) =
          0) ∧
       (a2 * (∑ k : Fin K, fS k - net.bsMaxFreq) = 0) ∧
       (∀ k, 0 ≤ a1 k) ∧
       0 ≤ a2) :=
  rfl

/-- Closed-form Fenchel auxiliary update
`y_k = (∑_{j ≠ k} p_j |h_{d,j} + h_r^H Γ_{i(j)} h_{I,j}|^2 + B δ²)^{-1}`. -/
noncomputable def auxUpdate (p : Fin K → ℝ) (cfg : StarRisConfig N) (k : Fin K) : ℝ :=
  (sdmaInterference net p cfg k)⁻¹

lemma auxUpdate_def (p : Fin K → ℝ) (cfg : StarRisConfig N) (k : Fin K) :
    auxUpdate net p cfg k = (sdmaInterference net p cfg k)⁻¹ := rfl

lemma auxUpdate_pos {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j) (cfg : StarRisConfig N) (k : Fin K) :
    0 < auxUpdate net p cfg k :=
  inv_pos.mpr (sdmaInterference_pos net hp cfg k)

end SubproblemsAndLifting

/-! ### 5. FDMA Extension (Section IV, Eqs. (31)–(34)) -/

section FdmaExtension

variable {K N : ℕ} (net : StarRisNetwork K N)

/-- Orthogonal uplink FDMA transmission rate
`R_k^{FDMA}(b_k, p_k, Γ_r, Γ_t) = b_k B log_2(1 + p_k |h_{d,k} + h_r^H Γ_{i(k)} h_{I,k}|^2 /`
`(b_k B δ²))` for `b_k > 0`, extended continuously by `0` at `b_k ≤ 0`. -/
noncomputable def fdmaRate (bk pk : ℝ) (cfg : StarRisConfig N) (k : Fin K) : ℝ :=
  if 0 < bk then
    bk * net.bandwidth *
      Real.logb 2 (1 + pk * effectiveGain net cfg k / (bk * net.bandwidth * net.noisePsd))
  else 0

lemma fdmaRate_def (bk pk : ℝ) (cfg : StarRisConfig N) (k : Fin K) :
    fdmaRate net bk pk cfg k =
      if 0 < bk then
        bk * net.bandwidth *
          Real.logb 2 (1 + pk * effectiveGain net cfg k / (bk * net.bandwidth * net.noisePsd))
      else 0 :=
  rfl

@[simp] lemma fdmaRate_of_pos {bk : ℝ} (hbk : 0 < bk) (pk : ℝ) (cfg : StarRisConfig N)
    (k : Fin K) :
    fdmaRate net bk pk cfg k =
      bk * net.bandwidth *
        Real.logb 2 (1 + pk * effectiveGain net cfg k / (bk * net.bandwidth * net.noisePsd)) :=
  ite_eq_left hbk

@[simp] lemma fdmaRate_of_nonpos {bk : ℝ} (hbk : bk ≤ 0) (pk : ℝ) (cfg : StarRisConfig N)
    (k : Fin K) : fdmaRate net bk pk cfg k = 0 :=
  ite_eq_right (not_lt.mpr hbk)

/-- Joint decision variables `(b, f_l, p, Γ_r, Γ_t, f_s)` for FDMA service latency minimization. -/
@[ext]
structure FdmaSchedule (K N : ℕ) where
  /-- Sub-band bandwidth allocation ratios `b_k ∈ [0, 1]` of AR users. -/
  b : Fin K → ℝ
  /-- Local CPU-cycle frequencies `f_{l,k}` of AR users. -/
  fL : Fin K → ℝ
  /-- Uplink transmission powers `p_k` of AR users. -/
  p : Fin K → ℝ
  /-- STAR-RIS reflection and transmission coefficient matrices `(Γ_r, Γ_t)`. -/
  cfg : StarRisConfig N
  /-- Edge server computation resource allocation `f_{s,k}` of the BS. -/
  fS : Fin K → ℝ

/-- Total service latency of user `k` under an FDMA schedule. -/
noncomputable def fdmaTotalLatency (s : FdmaSchedule K N) (k : Fin K) : ℝ :=
  localLatency net s.fL k +
    net.pixelBits * net.modelSize k ^ 2 / fdmaRate net (s.b k) (s.p k) s.cfg k +
    edgeLatency net s.fS k

lemma fdmaTotalLatency_def (s : FdmaSchedule K N) (k : Fin K) :
    fdmaTotalLatency net s k =
      localLatency net s.fL k +
        net.pixelBits * net.modelSize k ^ 2 / fdmaRate net (s.b k) (s.p k) s.cfg k +
        edgeLatency net s.fS k :=
  rfl

/-- Feasibility predicate for the FDMA service-latency minimization problem. -/
def IsFdmaFeasible (s : FdmaSchedule K N) : Prop :=
  (∀ k, 0 ≤ s.b k) ∧
  (∑ k : Fin K, s.b k ≤ 1) ∧
  (∀ k, 0 < s.fL k ∧ s.fL k ≤ net.userMaxFreq k) ∧
  (∀ k, 0 ≤ s.p k ∧ s.p k ≤ net.userMaxPower k) ∧
  (∀ k, 0 < fdmaRate net (s.b k) (s.p k) s.cfg k) ∧
  (∀ k, localEnergy net s.fL k +
    net.pixelBits * s.p k * net.modelSize k ^ 2 / fdmaRate net (s.b k) (s.p k) s.cfg k ≤
      net.userMaxEnergy k) ∧
  (∑ k : Fin K, s.fS k ≤ net.bsMaxFreq) ∧
  (∀ k, 0 < s.fS k)

lemma isFdmaFeasible_def (s : FdmaSchedule K N) :
    IsFdmaFeasible net s =
      ((∀ k, 0 ≤ s.b k) ∧
       (∑ k : Fin K, s.b k ≤ 1) ∧
       (∀ k, 0 < s.fL k ∧ s.fL k ≤ net.userMaxFreq k) ∧
       (∀ k, 0 ≤ s.p k ∧ s.p k ≤ net.userMaxPower k) ∧
       (∀ k, 0 < fdmaRate net (s.b k) (s.p k) s.cfg k) ∧
       (∀ k, localEnergy net s.fL k +
         net.pixelBits * s.p k * net.modelSize k ^ 2 / fdmaRate net (s.b k) (s.p k) s.cfg k ≤
           net.userMaxEnergy k) ∧
       (∑ k : Fin K, s.fS k ≤ net.bsMaxFreq) ∧
       (∀ k, 0 < s.fS k)) :=
  rfl

/-- Epigraph feasibility predicate for the FDMA service-latency minimization problem. -/
def IsFdmaEpigraphFeasible (s : FdmaSchedule K N) (t : ℝ) : Prop :=
  IsFdmaFeasible net s ∧ ∀ k, fdmaTotalLatency net s k ≤ t

lemma isFdmaEpigraphFeasible_def (s : FdmaSchedule K N) (t : ℝ) :
    IsFdmaEpigraphFeasible net s t =
      (IsFdmaFeasible net s ∧ ∀ k, fdmaTotalLatency net s k ≤ t) :=
  rfl

/-- Worst-case user service latency for FDMA schedules when `[NeZero K]`. -/
noncomputable def fdmaMaxServiceLatency [NeZero K] (s : FdmaSchedule K N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fdmaTotalLatency net s)

lemma fdmaMaxServiceLatency_def [NeZero K] (s : FdmaSchedule K N) :
    fdmaMaxServiceLatency net s =
      Finset.univ.sup' Finset.univ_nonempty (fdmaTotalLatency net s) :=
  rfl

lemma fdmaTotalLatency_le_fdmaMaxServiceLatency [NeZero K] (s : FdmaSchedule K N) (k : Fin K) :
    fdmaTotalLatency net s k ≤ fdmaMaxServiceLatency net s :=
  Finset.le_sup' (fdmaTotalLatency net s) (Finset.mem_univ k)

lemma fdmaMaxServiceLatency_le_iff [NeZero K] (s : FdmaSchedule K N) {t : ℝ} :
    fdmaMaxServiceLatency net s ≤ t ↔ ∀ k, fdmaTotalLatency net s k ≤ t :=
  ⟨fun h k ↦ (fdmaTotalLatency_le_fdmaMaxServiceLatency net s k).trans h,
   fun h ↦ Finset.sup'_le _ _ fun k _ ↦ h k⟩

/-- Feasibility of `(b, p, t)` for the convex FDMA transmit power and bandwidth allocation
subproblem given fixed `(f_l, f_s, Γ_r, Γ_t)`. -/
def IsFdmaPowerBwFeasible (fL fS : Fin K → ℝ) (cfg : StarRisConfig N) (b p : Fin K → ℝ)
    (t : ℝ) : Prop :=
  (∀ k, 0 ≤ b k) ∧
  (∑ k : Fin K, b k ≤ 1) ∧
  (∀ k, 0 ≤ p k ∧ p k ≤ net.userMaxPower k) ∧
  (∀ k, 0 < fdmaRate net (b k) (p k) cfg k) ∧
  (∀ k, localLatency net fL k + edgeLatency net fS k < t) ∧
  (∀ k, net.pixelBits * net.modelSize k ^ 2 / (t - localLatency net fL k - edgeLatency net fS k) ≤
    fdmaRate net (b k) (p k) cfg k) ∧
  (∀ k, localEnergy net fL k < net.userMaxEnergy k) ∧
  (∀ k, net.pixelBits * p k * net.modelSize k ^ 2 / (net.userMaxEnergy k - localEnergy net fL k) ≤
    fdmaRate net (b k) (p k) cfg k)

lemma isFdmaPowerBwFeasible_def (fL fS : Fin K → ℝ) (cfg : StarRisConfig N) (b p : Fin K → ℝ)
    (t : ℝ) :
    IsFdmaPowerBwFeasible net fL fS cfg b p t =
      ((∀ k, 0 ≤ b k) ∧
       (∑ k : Fin K, b k ≤ 1) ∧
       (∀ k, 0 ≤ p k ∧ p k ≤ net.userMaxPower k) ∧
       (∀ k, 0 < fdmaRate net (b k) (p k) cfg k) ∧
       (∀ k, localLatency net fL k + edgeLatency net fS k < t) ∧
       (∀ k, net.pixelBits * net.modelSize k ^ 2 /
          (t - localLatency net fL k - edgeLatency net fS k) ≤
        fdmaRate net (b k) (p k) cfg k) ∧
       (∀ k, localEnergy net fL k < net.userMaxEnergy k) ∧
       (∀ k, net.pixelBits * p k * net.modelSize k ^ 2 /
          (net.userMaxEnergy k - localEnergy net fL k) ≤
        fdmaRate net (b k) (p k) cfg k)) :=
  rfl

end FdmaExtension

/-! ### 6. Subproblem Optimality, Algorithms 1–3, and Computational Complexity -/

/-- Largest eigenvalue `λ_max(A)` of a complex Hermitian `(m + 1) × (m + 1)` matrix `A`. -/
noncomputable def maxEigenvalue {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ 0

lemma maxEigenvalue_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hA : A.IsHermitian) : maxEigenvalue A hA = hA.eigenvalues₀ 0 := rfl

section AlgorithmSteps

variable {K N : ℕ} (net : StarRisNetwork K N)

/-- Closed-form optimal local CPU frequency `f_{l,k}^*` for the SDMA local computation
subproblem. -/
noncomputable def optimalLocalFreq (p : Fin K → ℝ) (cfg : StarRisConfig N)
    (y : Fin K → ℝ) (k : Fin K) : ℝ :=
  min (Real.sqrt ((net.userMaxEnergy k -
    net.pixelBits * p k * net.modelSize k ^ 2 / sdmaRateSurrogate net p cfg y k) /
    (net.switchedCap * net.workload k))) (net.userMaxFreq k)

lemma optimalLocalFreq_def (p : Fin K → ℝ) (cfg : StarRisConfig N) (y : Fin K → ℝ) (k : Fin K) :
    optimalLocalFreq net p cfg y k =
      min (Real.sqrt ((net.userMaxEnergy k -
        net.pixelBits * p k * net.modelSize k ^ 2 / sdmaRateSurrogate net p cfg y k) /
        (net.switchedCap * net.workload k))) (net.userMaxFreq k) :=
  rfl

/-- Closed-form optimal local CPU frequency for the FDMA local computation subproblem. -/
noncomputable def fdmaOptimalLocalFreq (b p : Fin K → ℝ) (cfg : StarRisConfig N)
    (k : Fin K) : ℝ :=
  min (Real.sqrt ((net.userMaxEnergy k -
    net.pixelBits * p k * net.modelSize k ^ 2 / fdmaRate net (b k) (p k) cfg k) /
    (net.switchedCap * net.workload k))) (net.userMaxFreq k)

lemma fdmaOptimalLocalFreq_def (b p : Fin K → ℝ) (cfg : StarRisConfig N) (k : Fin K) :
    fdmaOptimalLocalFreq net b p cfg k =
      min (Real.sqrt ((net.userMaxEnergy k -
        net.pixelBits * p k * net.modelSize k ^ 2 / fdmaRate net (b k) (p k) cfg k) /
        (net.switchedCap * net.workload k))) (net.userMaxFreq k) :=
  rfl

/-- Feasibility of `(cfg, t)` for the passive STAR-RIS configuration subproblem with fixed
`(f_l, p, f_s, y)`. -/
def IsBeamformingConfigFeasible (fL p fS y : Fin K → ℝ) (cfg : StarRisConfig N)
    (t : ℝ) : Prop :=
  (∀ k, 0 < sdmaRateSurrogate net p cfg y k) ∧
  (∀ k, localLatency net fL k + edgeLatency net fS k < t) ∧
  (∀ k, net.pixelBits * net.modelSize k ^ 2 / (t - localLatency net fL k - edgeLatency net fS k) ≤
    sdmaRateSurrogate net p cfg y k) ∧
  (∀ k, localEnergy net fL k < net.userMaxEnergy k) ∧
  (∀ k, net.pixelBits * p k * net.modelSize k ^ 2 / (net.userMaxEnergy k - localEnergy net fL k) ≤
    sdmaRateSurrogate net p cfg y k)

lemma isBeamformingConfigFeasible_def (fL p fS y : Fin K → ℝ) (cfg : StarRisConfig N)
    (t : ℝ) :
    IsBeamformingConfigFeasible net fL p fS y cfg t =
      ((∀ k, 0 < sdmaRateSurrogate net p cfg y k) ∧
       (∀ k, localLatency net fL k + edgeLatency net fS k < t) ∧
       (∀ k, net.pixelBits * net.modelSize k ^ 2 /
          (t - localLatency net fL k - edgeLatency net fS k) ≤
        sdmaRateSurrogate net p cfg y k) ∧
       (∀ k, localEnergy net fL k < net.userMaxEnergy k) ∧
       (∀ k, net.pixelBits * p k * net.modelSize k ^ 2 /
          (net.userMaxEnergy k - localEnergy net fL k) ≤
        sdmaRateSurrogate net p cfg y k)) :=
  rfl

/-- Global optimality of `(p, t)` for the convex SDMA power control subproblem. -/
def IsOptimalPowerStep (fL fS : Fin K → ℝ) (cfg : StarRisConfig N) (y p : Fin K → ℝ)
    (t : ℝ) : Prop :=
  IsPowerSubproblemFeasible net fL fS cfg y p t ∧
  ∀ p' t', IsPowerSubproblemFeasible net fL fS cfg y p' t' → t ≤ t'

lemma isOptimalPowerStep_def (fL fS : Fin K → ℝ) (cfg : StarRisConfig N) (y p : Fin K → ℝ)
    (t : ℝ) :
    IsOptimalPowerStep net fL fS cfg y p t =
      (IsPowerSubproblemFeasible net fL fS cfg y p t ∧
       ∀ p' t', IsPowerSubproblemFeasible net fL fS cfg y p' t' → t ≤ t') :=
  rfl

/-- Monotone descent / optimality of `(cfgNext, tNext)` over passive STAR-RIS configurations
relative to `(cfgPrev, ·)`. -/
def IsImprovingBeamformingStep (fL p fS : Fin K → ℝ) (cfgPrev cfgNext : StarRisConfig N)
    (y : Fin K → ℝ) (tNext : ℝ) : Prop :=
  IsBeamformingConfigFeasible net fL p fS y cfgNext tNext ∧
  ∀ tPrev, IsBeamformingConfigFeasible net fL p fS y cfgPrev tPrev → tNext ≤ tPrev

lemma isImprovingBeamformingStep_def (fL p fS : Fin K → ℝ) (cfgPrev cfgNext : StarRisConfig N)
    (y : Fin K → ℝ) (tNext : ℝ) :
    IsImprovingBeamformingStep net fL p fS cfgPrev cfgNext y tNext =
      (IsBeamformingConfigFeasible net fL p fS y cfgNext tNext ∧
       ∀ tPrev, IsBeamformingConfigFeasible net fL p fS y cfgPrev tPrev → tNext ≤ tPrev) :=
  rfl

/-- Global optimality of `(fS, t)` for the base station computation resource allocation
subproblem. -/
def IsOptimalBsStep (tL tC fS : Fin K → ℝ) (t : ℝ) : Prop :=
  IsBsSubproblemFeasible net tL tC fS t ∧
  ∀ fS' t', IsBsSubproblemFeasible net tL tC fS' t' → t ≤ t'

lemma isOptimalBsStep_def (tL tC fS : Fin K → ℝ) (t : ℝ) :
    IsOptimalBsStep net tL tC fS t =
      (IsBsSubproblemFeasible net tL tC fS t ∧
       ∀ fS' t', IsBsSubproblemFeasible net tL tC fS' t' → t ≤ t') :=
  rfl

/-- Feasibility of `(cfg, t)` for the FDMA STAR-RIS configuration subproblem with fixed
`(f_l, b, p, f_s)`. -/
def IsFdmaBeamformingConfigFeasible (fL b p fS : Fin K → ℝ) (cfg : StarRisConfig N)
    (t : ℝ) : Prop :=
  (∀ k, 0 < fdmaRate net (b k) (p k) cfg k) ∧
  (∀ k, localLatency net fL k + edgeLatency net fS k < t) ∧
  (∀ k, net.pixelBits * net.modelSize k ^ 2 / (t - localLatency net fL k - edgeLatency net fS k) ≤
    fdmaRate net (b k) (p k) cfg k) ∧
  (∀ k, localEnergy net fL k < net.userMaxEnergy k) ∧
  (∀ k, net.pixelBits * p k * net.modelSize k ^ 2 / (net.userMaxEnergy k - localEnergy net fL k) ≤
    fdmaRate net (b k) (p k) cfg k)

lemma isFdmaBeamformingConfigFeasible_def (fL b p fS : Fin K → ℝ) (cfg : StarRisConfig N)
    (t : ℝ) :
    IsFdmaBeamformingConfigFeasible net fL b p fS cfg t =
      ((∀ k, 0 < fdmaRate net (b k) (p k) cfg k) ∧
       (∀ k, localLatency net fL k + edgeLatency net fS k < t) ∧
       (∀ k, net.pixelBits * net.modelSize k ^ 2 /
          (t - localLatency net fL k - edgeLatency net fS k) ≤
        fdmaRate net (b k) (p k) cfg k) ∧
       (∀ k, localEnergy net fL k < net.userMaxEnergy k) ∧
       (∀ k, net.pixelBits * p k * net.modelSize k ^ 2 /
          (net.userMaxEnergy k - localEnergy net fL k) ≤
        fdmaRate net (b k) (p k) cfg k)) :=
  rfl

/-- Global optimality of `(b, p, t)` for the convex FDMA power and bandwidth subproblem. -/
def IsOptimalFdmaPowerBwStep (fL fS : Fin K → ℝ) (cfg : StarRisConfig N) (b p : Fin K → ℝ)
    (t : ℝ) : Prop :=
  IsFdmaPowerBwFeasible net fL fS cfg b p t ∧
  ∀ b' p' t', IsFdmaPowerBwFeasible net fL fS cfg b' p' t' → t ≤ t'

lemma isOptimalFdmaPowerBwStep_def (fL fS : Fin K → ℝ) (cfg : StarRisConfig N) (b p : Fin K → ℝ)
    (t : ℝ) :
    IsOptimalFdmaPowerBwStep net fL fS cfg b p t =
      (IsFdmaPowerBwFeasible net fL fS cfg b p t ∧
       ∀ b' p' t', IsFdmaPowerBwFeasible net fL fS cfg b' p' t' → t ≤ t') :=
  rfl

/-- Monotone descent / optimality of `(cfgNext, tNext)` over passive STAR-RIS configurations for
the FDMA subproblem relative to `(cfgPrev, ·)`. -/
def IsImprovingFdmaBeamformingStep (fL b p fS : Fin K → ℝ) (cfgPrev cfgNext : StarRisConfig N)
    (tNext : ℝ) : Prop :=
  IsFdmaBeamformingConfigFeasible net fL b p fS cfgNext tNext ∧
  ∀ tPrev, IsFdmaBeamformingConfigFeasible net fL b p fS cfgPrev tPrev → tNext ≤ tPrev

lemma isImprovingFdmaBeamformingStep_def (fL b p fS : Fin K → ℝ) (cfgPrev cfgNext : StarRisConfig N)
    (tNext : ℝ) :
    IsImprovingFdmaBeamformingStep net fL b p fS cfgPrev cfgNext tNext =
      (IsFdmaBeamformingConfigFeasible net fL b p fS cfgNext tNext ∧
       ∀ tPrev, IsFdmaBeamformingConfigFeasible net fL b p fS cfgPrev tPrev → tNext ≤ tPrev) :=
  rfl

end AlgorithmSteps

/-- Linearized spectral penalty objective minimized at each successive convex approximation step
around `(VtRef, VrRef)` with penalty factor `ν > 0`. -/
noncomputable def algorithm1SurrogateObj {N : ℕ} (ν : ℝ)
    (VtRef VrRef Vt Vr : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (uR uT : Fin (N + 1) → ℂ) (t : ℝ) : ℝ :=
  t + ν *
    (((Vt.trace).re - (star uT ⬝ᵥ (Vt - VtRef) *ᵥ uT).re) +
     ((Vr.trace).re - (star uR ⬝ᵥ (Vr - VrRef) *ᵥ uR).re))

lemma algorithm1SurrogateObj_def {N : ℕ} (ν : ℝ)
    (VtRef VrRef Vt Vr : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (uR uT : Fin (N + 1) → ℂ) (t : ℝ) :
    algorithm1SurrogateObj ν VtRef VrRef Vt Vr uR uT t =
      t + ν *
        (((Vt.trace).re - (star uT ⬝ᵥ (Vt - VtRef) *ᵥ uT).re) +
         ((Vr.trace).re - (star uR ⬝ᵥ (Vr - VrRef) *ᵥ uR).re)) :=
  rfl

/-- Exact spectral penalized objective `t + ν ∑_{i ∈ {t,r}} (Tr(V̂_i) - λ_max(V̂_i))`. -/
noncomputable def algorithm1PenalizedObj {N : ℕ} (ν eigMaxT eigMaxR : ℝ)
    (Vt Vr : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (t : ℝ) : ℝ :=
  t + ν * (((Vt.trace).re - eigMaxT) + ((Vr.trace).re - eigMaxR))

lemma algorithm1PenalizedObj_def {N : ℕ} (ν eigMaxT eigMaxR : ℝ)
    (Vt Vr : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (t : ℝ) :
    algorithm1PenalizedObj ν eigMaxT eigMaxR Vt Vr t =
      t + ν * (((Vt.trace).re - eigMaxT) + ((Vr.trace).re - eigMaxR)) :=
  rfl

/-- Penalty-based successive convex approximation trajectory for STAR-RIS beamforming, where each
iterate `(Vt j, Vr j, γt j, γr j, t j)` is feasible for the semidefinite relaxation,
`(uT j, uR j)` are unit maximum eigenvectors, and step `j + 1` globally minimizes the linearized
penalty objective around step `j`. -/
structure Algorithm1Iterate (K N : ℕ) (net : StarRisNetwork K N)
    (fL p fS y : Fin K → ℝ) (ν : ℝ) where
  /-- Lifted transmission matrix sequence `V̂_t^{(j)}`. -/
  Vt : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ
  /-- Lifted reflection matrix sequence `V̂_r^{(j)}`. -/
  Vr : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ
  /-- Transmission amplitude sequence `γ_t^{(j)}`. -/
  γt : ℕ → Fin N → ℝ
  /-- Reflection amplitude sequence `γ_r^{(j)}`. -/
  γr : ℕ → Fin N → ℝ
  /-- Epigraph latency sequence `t^{(j)}`. -/
  t : ℕ → ℝ
  /-- Unit maximum eigenvector `v̂_{max,t}^{(j)}` of `V̂_t^{(j)}`. -/
  uT : ℕ → Fin (N + 1) → ℂ
  /-- Unit maximum eigenvector `v̂_{max,r}^{(j)}` of `V̂_r^{(j)}`. -/
  uR : ℕ → Fin (N + 1) → ℂ
  /-- Strict positivity of penalty factor `ν > 0`. -/
  ν_pos : 0 < ν
  /-- Every iterate is feasible for the semidefinite relaxation. -/
  feasible : ∀ j, IsSdpRelaxationFeasible net fL p fS y (Vt j) (Vr j) (γt j) (γr j) (t j)
  /-- `uT j` and `uR j` are unit vectors in `ℂ^{N+1}`. -/
  u_unit : ∀ j, ‖WithLp.toLp 2 (uT j)‖ = 1 ∧ ‖WithLp.toLp 2 (uR j)‖ = 1
  /-- `uT j` and `uR j` are eigenvectors of `Vt j` and `Vr j` for their maximum eigenvalues. -/
  u_eig : ∀ j,
    (Vt j) *ᵥ (uT j) =
      ((maxEigenvalue (Vt j) (feasible j).vt_posSemidef.isHermitian : ℝ) : ℂ) • (uT j) ∧
    (Vr j) *ᵥ (uR j) =
      ((maxEigenvalue (Vr j) (feasible j).vr_posSemidef.isHermitian : ℝ) : ℂ) • (uR j)
  /-- Step `j + 1` globally minimizes the linearized penalty objective over the semidefinite
  relaxation feasible set. -/
  optimal_step : ∀ j Vt' Vr' γt' γr' t',
    IsSdpRelaxationFeasible net fL p fS y Vt' Vr' γt' γr' t' →
    algorithm1SurrogateObj ν (Vt j) (Vr j) (Vt (j + 1)) (Vr (j + 1)) (uR j) (uT j) (t (j + 1)) ≤
      algorithm1SurrogateObj ν (Vt j) (Vr j) Vt' Vr' (uR j) (uT j) t'

/-- Outer alternating optimization trajectory updating
`(p^{(n)}, Γ^{(n)}, f_l^{(n)}, f_s^{(n)}, y^{(n)})` across the four SDMA resource allocation
subproblems and Fenchel conjugate auxiliary updates. -/
structure Algorithm2Iterate (K N : ℕ) (net : StarRisNetwork K N) where
  /-- SDMA resource schedule at outer iteration `n`. -/
  schedule : ℕ → SdmaSchedule K N
  /-- Auxiliary Fenchel conjugate variables `y^{(n)}`. -/
  y : ℕ → Fin K → ℝ
  /-- Initial schedule `schedule 0` is strictly feasible for the SDMA problem. -/
  init_feasible : IsSdmaFeasible net (schedule 0)
  /-- Closed-form Fenchel auxiliary variable update at each outer iteration `n`. -/
  y_eq : ∀ n k, y n k = auxUpdate net (schedule n).p (schedule n).cfg k
  /-- Step 1: globally optimal transmit power control `p^{(n+1)}` given `(schedule n, y n)`. -/
  power_step : ∀ n, ∃ t1,
    IsOptimalPowerStep net (schedule n).fL (schedule n).fS (schedule n).cfg (y n)
      (schedule (n + 1)).p t1
  /-- Step 2: improving passive STAR-RIS configuration update `cfg^{(n+1)}`. -/
  beam_step : ∀ n, ∃ t2,
    IsImprovingBeamformingStep net (schedule n).fL (schedule (n + 1)).p (schedule n).fS
      (schedule n).cfg (schedule (n + 1)).cfg (y n) t2
  /-- Step 3: closed-form optimal local CPU frequencies `f_l^{(n+1)}`. -/
  freq_step : ∀ n,
    (schedule (n + 1)).fL =
      optimalLocalFreq net (schedule (n + 1)).p (schedule (n + 1)).cfg (y n)
  /-- Step 4: globally optimal base station computation resource allocation `f_s^{(n+1)}`. -/
  bs_step : ∀ n, ∃ t4,
    IsOptimalBsStep net (localLatency net (schedule (n + 1)).fL)
      (fun k ↦ net.pixelBits * net.modelSize k ^ 2 /
        sdmaRateSurrogate net (schedule (n + 1)).p (schedule (n + 1)).cfg (y n) k)
      (schedule (n + 1)).fS t4

/-- Outer alternating optimization trajectory for FDMA-based STAR-RIS-enhanced Metaverse systems. -/
structure Algorithm3Iterate (K N : ℕ) (net : StarRisNetwork K N) where
  /-- FDMA resource schedule at outer iteration `n`. -/
  schedule : ℕ → FdmaSchedule K N
  /-- Initial schedule `schedule 0` is strictly feasible for the FDMA problem. -/
  init_feasible : IsFdmaFeasible net (schedule 0)
  /-- Step 1: globally optimal joint bandwidth and power allocation `(b^{(n+1)}, p^{(n+1)})`. -/
  powerBw_step : ∀ n, ∃ t1,
    IsOptimalFdmaPowerBwStep net (schedule n).fL (schedule n).fS (schedule n).cfg
      (schedule (n + 1)).b (schedule (n + 1)).p t1
  /-- Step 2: STAR-RIS configuration update `cfg^{(n+1)}` for FDMA. -/
  beam_step : ∀ n, ∃ t2,
    IsImprovingFdmaBeamformingStep net (schedule n).fL (schedule (n + 1)).b
      (schedule (n + 1)).p (schedule n).fS (schedule n).cfg (schedule (n + 1)).cfg t2
  /-- Step 3: closed-form optimal local CPU frequencies `f_l^{(n+1)}`. -/
  freq_step : ∀ n,
    (schedule (n + 1)).fL =
      fdmaOptimalLocalFreq net (schedule (n + 1)).b (schedule (n + 1)).p (schedule (n + 1)).cfg
  /-- Step 4: optimal BS computation resource allocation `f_s^{(n+1)}`. -/
  bs_step : ∀ n, ∃ t4,
    IsOptimalBsStep net (localLatency net (schedule (n + 1)).fL)
      (fun k ↦ net.pixelBits * net.modelSize k ^ 2 /
        fdmaRate net ((schedule (n + 1)).b k) ((schedule (n + 1)).p k) (schedule (n + 1)).cfg k)
      (schedule (n + 1)).fS t4

end Papers.arxiv_2602_17123

