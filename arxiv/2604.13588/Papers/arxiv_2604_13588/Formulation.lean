module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai-Chun Chen, I-Hsiang Wang, "On the
   Information Velocity over a Tandem of Erasure Channels", arXiv:2604.13588 (v1),
   https://arxiv.org/abs/2604.13588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Data.Nat.Bitwise

/-!
# Problem Formulation: Tandem of Binary Erasure Channels and Causal Relay Policies

This module formalizes the communication model for transmitting a uniform $m$-bit message over a
$k$-hop tandem of independent binary erasure channels (BECs) across $t$ channel uses, under local
information only and under strictly causal global state information (GSI), together with binary
message bit extraction, block decoding error probability, and minimum delay monotonicity.

## Main declarations

- `Papers.«arxiv-2604.13588».BECOutput`, `Papers.«arxiv-2604.13588».channelState`: BEC output
  alphabet `{0, 1, *}` (`Option Bool`) and link state indicator `S_i[n] = 1{Y_i[n] ≠ *}`.
- `Papers.«arxiv-2604.13588».TandemSampleSpace`, `Papers.«arxiv-2604.13588».clampUnitProb`,
  `Papers.«arxiv-2604.13588».msgMeasure`, `Papers.«arxiv-2604.13588».linkStateMeasure`,
  `Papers.«arxiv-2604.13588».tandemMeasure`: sample space, uniform message law, independent
  Bernoulli link-state law, joint product probability measure, and marginal/cylinder identities.
- `Papers.«arxiv-2604.13588».bitOfMsg`, `Papers.«arxiv-2604.13588».msgOfBits`,
  `Papers.«arxiv-2604.13588».msgOfBits_bitOfMsg`, `Papers.«arxiv-2604.13588».bitOfMsg_msgOfBits`:
  bijective $m$-bit binary representation of messages in `Fin (2 ^ m)`.
- `Papers.«arxiv-2604.13588».LocalRelayPolicy`, `Papers.«arxiv-2604.13588».GSIRelayPolicy`,
  `Papers.«arxiv-2604.13588».LocalRelayPolicy.toGSIRelayPolicy`, `Papers.«arxiv-2604.13588».gsiTx`,
  `Papers.«arxiv-2604.13588».gsiRx`, `Papers.«arxiv-2604.13588».localTx`,
  `Papers.«arxiv-2604.13588».localRx`, `Papers.«arxiv-2604.13588».gsiDecode`,
  `Papers.«arxiv-2604.13588».gsiErrorProb`, `Papers.«arxiv-2604.13588».localErrorProb`: causal
  relay policies without and with GSI, recursive channel evolutions, and block decoding error
  probabilities.
- `Papers.«arxiv-2604.13588».minDelay`, `Papers.«arxiv-2604.13588».gsiMinDelay_le_localMinDelay`,
  `Papers.«arxiv-2604.13588».minDelay_anti_err`, `Papers.«arxiv-2604.13588».minDelay_mono_msg`:
  minimum delay $t^*_{m, k}(\{\epsilon_i\}, \xi)$ and monotonicity in GSI availability, error
  criterion, and message bit-length.

## Source correspondence

Corresponds to `arXiv_v1/sec_formulation.tex`
(`\label{sec: formulation}`) in `arXiv:2604.13588v1`.
-/

public section

namespace Papers.arxiv_2604_13588

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### BEC Alphabet and Tandem Product Probability Space -/

/-- Output alphabet `{0, 1, *}` of a binary erasure channel, where `none` denotes erasure `*` and
`some b` denotes received bit `b`. -/
abbrev BECOutput := Option Bool

/-- Channel state indicator `S = 1{Y ≠ *}` returning `true` iff the channel output is not an
erasure. -/
def channelState (y : BECOutput) : Bool :=
  y.isSome

/-- Unfolding equation for `channelState`. -/
theorem channelState_def (y : BECOutput) : channelState y = y.isSome := by
  rfl

@[simp]
theorem channelState_none : channelState none = false := by
  rfl

@[simp]
theorem channelState_some (b : Bool) : channelState (some b) = true := by
  rfl

@[simp]
theorem channelState_eq_true_iff (y : BECOutput) : channelState y = true ↔ y ≠ none := by
  cases y <;> simp [channelState_def]

@[simp]
theorem channelState_eq_false_iff (y : BECOutput) : channelState y = false ↔ y = none := by
  cases y <;> simp [channelState_def]

/-- Sample space `Fin (2 ^ m) × (Fin k × Fin t → Bool)` for communicating an `m`-bit message over
a `k`-hop tandem of BEC links across `t` channel uses, where `ω.1` is the message and `ω.2 (i, n)`
is `true` iff hop `i` does not erase at time `n`. -/
abbrev TandemSampleSpace (m k t : ℕ) :=
  Fin (2 ^ m) × (Fin k × Fin t → Bool)

/-- Clamps a real number `p` into the unit interval `[0, 1]`. -/
noncomputable def clampUnitProb (p : ℝ) : unitInterval :=
  ⟨max 0 (min 1 p), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Unfolding equation for `clampUnitProb`. -/
theorem clampUnitProb_def (p : ℝ) : (clampUnitProb p : ℝ) = max 0 (min 1 p) := by
  rfl

@[simp]
theorem clampUnitProb_coe_of_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (clampUnitProb p : ℝ) = p := by
  rw [clampUnitProb_def, min_eq_right hp.2, max_eq_right hp.1]

/-- Nonnegativity of `clampUnitProb`. -/
theorem clampUnitProb_nonneg (p : ℝ) : 0 ≤ (clampUnitProb p : ℝ) :=
  (clampUnitProb p).2.1

/-- Upper bound `≤ 1` for `clampUnitProb`. -/
theorem clampUnitProb_le_one (p : ℝ) : (clampUnitProb p : ℝ) ≤ 1 :=
  (clampUnitProb p).2.2

/-- Complement identity `1 - clampUnitProb (1 - r) = r` when `0 ≤ r ≤ 1`. -/
theorem one_sub_clampUnitProb_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    1 - (clampUnitProb (1 - r) : ℝ) = r := by
  rw [clampUnitProb_coe_of_mem_Icc ⟨sub_nonneg.mpr hr.2, sub_le_self 1 hr.1⟩]
  ring

/-- Uniform probability measure on the `m`-bit message alphabet `Fin (2 ^ m)`. -/
noncomputable def msgMeasure (m : ℕ) : Measure (Fin (2 ^ m)) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin (2 ^ m)))

/-- Unfolding equation for `msgMeasure`. -/
theorem msgMeasure_def (m : ℕ) :
    msgMeasure m = Measure.uniformOfFinset (Finset.univ : Finset (Fin (2 ^ m))) := by
  rfl

/-- Product Bernoulli probability measure on link non-erasure indicators `Fin k × Fin t → Bool`. -/
noncomputable def linkStateMeasure (k t : ℕ) (ε : ℕ → ℝ) :
    Measure (Fin k × Fin t → Bool) :=
  Measure.pi fun p : Fin k × Fin t ↦
    ProbabilityTheory.bernoulliMeasure true false (clampUnitProb (1 - ε p.1.1))

/-- Unfolding equation for `linkStateMeasure`. -/
theorem linkStateMeasure_def (k t : ℕ) (ε : ℕ → ℝ) :
    linkStateMeasure k t ε =
      Measure.pi fun p : Fin k × Fin t ↦
        ProbabilityTheory.bernoulliMeasure true false (clampUnitProb (1 - ε p.1.1)) := by
  rfl

/-- `msgMeasure m` is a probability measure. -/
instance isProbabilityMeasure_msgMeasure (m : ℕ) :
    IsProbabilityMeasure (msgMeasure m) where
  measure_univ := by
    rw [msgMeasure, Measure.uniformOfFinset_apply]
    have hpos : (2 ^ m : ℝ≥0∞) ≠ 0 := by positivity
    have htop : (2 ^ m : ℝ≥0∞) ≠ ⊤ := by simp
    simp [ENNReal.div_self hpos htop]

/-- `linkStateMeasure k t ε` is a probability measure. -/
instance isProbabilityMeasure_linkStateMeasure (k t : ℕ) (ε : ℕ → ℝ) :
    IsProbabilityMeasure (linkStateMeasure k t ε) := by
  rw [linkStateMeasure_def]
  infer_instance

/-- Joint probability measure on `TandemSampleSpace m k t` with uniform message `ω.1` on
`Fin (2 ^ m)` and independent Bernoulli(`1 - ε i`) link non-erasure indicators `ω.2 (i, n)`. -/
noncomputable def tandemMeasure (m k t : ℕ) (ε : ℕ → ℝ) :
    Measure (TandemSampleSpace m k t) :=
  (msgMeasure m).prod (linkStateMeasure k t ε)

/-- Unfolding equation for `tandemMeasure` as `(msgMeasure m).prod (linkStateMeasure k t ε)`. -/
theorem tandemMeasure_eq_prod (m k t : ℕ) (ε : ℕ → ℝ) :
    tandemMeasure m k t ε = (msgMeasure m).prod (linkStateMeasure k t ε) := by
  rfl

/-- Expanded product definition for `tandemMeasure`. -/
theorem tandemMeasure_def (m k t : ℕ) (ε : ℕ → ℝ) :
    tandemMeasure m k t ε =
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin (2 ^ m)))).prod
        (Measure.pi fun p : Fin k × Fin t ↦
          ProbabilityTheory.bernoulliMeasure true false (clampUnitProb (1 - ε p.1.1))) := by
  rfl

/-- `tandemMeasure m k t ε` is a probability measure. -/
instance isProbabilityMeasure_tandemMeasure (m k t : ℕ) (ε : ℕ → ℝ) :
    IsProbabilityMeasure (tandemMeasure m k t ε) := by
  rw [tandemMeasure_eq_prod]
  infer_instance

private theorem measureReal_univ_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : μ.real Set.univ = 1 := by
  simp [measureReal_def]

/-- Singleton mass `(2 ^ m)⁻¹` under `msgMeasure m`. -/
theorem msgMeasure_singleton (m : ℕ) (msg : Fin (2 ^ m)) :
    msgMeasure m {msg} = (2 ^ m : ℝ≥0∞)⁻¹ := by
  rw [msgMeasure, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ msg)]
  simp

/-- Real-valued singleton mass `(2 ^ m : ℝ)⁻¹` under `msgMeasure m`. -/
theorem msgMeasure_real_singleton (m : ℕ) (msg : Fin (2 ^ m)) :
    (msgMeasure m).real {msg} = (2 ^ m : ℝ)⁻¹ := by
  rw [measureReal_def, msgMeasure_singleton]
  simp

/-- Marginal probability that the uniform `m`-bit message equals `msg`. -/
theorem tandemMeasure_fst_singleton (m k t : ℕ) (ε : ℕ → ℝ) (msg : Fin (2 ^ m)) :
    (tandemMeasure m k t ε).real {ω | ω.1 = msg} = (2 ^ m : ℝ)⁻¹ := by
  have hset : {ω : TandemSampleSpace m k t | ω.1 = msg} = {msg} ×ˢ Set.univ := by
    ext ω
    simp [eq_comm]
  rw [tandemMeasure_eq_prod, hset, measureReal_prod_prod, msgMeasure_real_singleton,
    measureReal_univ_one, mul_one]

/-- Marginal probability of an event depending only on the link-state coordinates `ω.2`. -/
theorem tandemMeasure_snd_event (m k t : ℕ) (ε : ℕ → ℝ) (E : Set (Fin k × Fin t → Bool)) :
    (tandemMeasure m k t ε).real {ω | ω.2 ∈ E} = (linkStateMeasure k t ε).real E := by
  have hset : {ω : TandemSampleSpace m k t | ω.2 ∈ E} = Set.univ ×ˢ E := by
    ext ω
    simp
  rw [tandemMeasure_eq_prod, hset, measureReal_prod_prod, measureReal_univ_one, one_mul]

/-- Marginal probability that link `i` does not erase at time `n`. -/
theorem tandemMeasure_link_true (m k t : ℕ) (ε : ℕ → ℝ) (i : Fin k) (n : Fin t)
    (hε : 0 ≤ ε i.1 ∧ ε i.1 ≤ 1) :
    (tandemMeasure m k t ε).real {ω | ω.2 (i, n) = true} = 1 - ε i.1 := by
  classical
  have hset : {ω : TandemSampleSpace m k t | ω.2 (i, n) = true} =
      Set.univ ×ˢ Set.pi Set.univ (fun p : Fin k × Fin t ↦
        if p = (i, n) then ({true} : Set Bool) else Set.univ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, Set.mem_pi,
      forall_true_left]
    constructor
    · intro h p
      split_ifs with hp
      · subst hp; exact h
      · trivial
    · intro h
      simpa using h (i, n)
  rw [tandemMeasure_eq_prod, hset, measureReal_prod_prod, measureReal_univ_one, one_mul]
  rw [linkStateMeasure, measureReal_def, Measure.pi_pi]
  rw [Finset.prod_eq_single (i, n)]
  · simp only [↓reduceIte]
    rw [← measureReal_def, ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
      (MeasurableSet.singleton true) (Set.mem_singleton true) (by simp)]
    exact clampUnitProb_coe_of_mem_Icc ⟨sub_nonneg.mpr hε.2, sub_le_self 1 hε.1⟩
  · intro p _ hp
    simp [hp]
  · simp

/-- Marginal probability that link `i` erases at time `n`. -/
theorem tandemMeasure_link_false (m k t : ℕ) (ε : ℕ → ℝ) (i : Fin k) (n : Fin t)
    (hε : 0 ≤ ε i.1 ∧ ε i.1 ≤ 1) :
    (tandemMeasure m k t ε).real {ω | ω.2 (i, n) = false} = ε i.1 := by
  have hcompl : {ω : TandemSampleSpace m k t | ω.2 (i, n) = false} =
      {ω : TandemSampleSpace m k t | ω.2 (i, n) = true}ᶜ := by
    ext ω
    cases h : ω.2 (i, n) <;> simp [h]
  rw [hcompl, measureReal_compl (MeasurableSet.of_discrete), measureReal_univ_one,
    tandemMeasure_link_true m k t ε i n hε]
  ring

/-- Cylinder event probability on the link-state coordinates under `tandemMeasure`. -/
theorem tandemMeasure_snd_pi (m k t : ℕ) (ε : ℕ → ℝ) (s : Fin k × Fin t → Set Bool) :
    (tandemMeasure m k t ε).real {ω | ∀ p, ω.2 p ∈ s p} =
      ∏ p : Fin k × Fin t,
        (ProbabilityTheory.bernoulliMeasure true false
          (clampUnitProb (1 - ε p.1.1))).real (s p) := by
  have hset : {ω : TandemSampleSpace m k t | ∀ p, ω.2 p ∈ s p} =
      Set.univ ×ˢ Set.pi Set.univ s := by
    ext ω
    simp
  rw [tandemMeasure_eq_prod, hset, measureReal_prod_prod, measureReal_univ_one, one_mul]
  rw [linkStateMeasure, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-! ### Binary Representation of `m`-Bit Messages -/

/-- Extracts bit `j ∈ Fin m` (`b_j ∈ Bool`) of an `m`-bit message `msg ∈ Fin (2 ^ m)`. -/
def bitOfMsg {m : ℕ} (msg : Fin (2 ^ m)) (j : Fin m) : Bool :=
  msg.1.testBit j.1

/-- Unfolding equation for `bitOfMsg`. -/
theorem bitOfMsg_def {m : ℕ} (msg : Fin (2 ^ m)) (j : Fin m) :
    bitOfMsg msg j = msg.1.testBit j.1 := by
  rfl

private def msgValOfBits : (m : ℕ) → (Fin m → Bool) → ℕ
  | 0, _ => 0
  | m + 1, bits => (bits 0).toNat + 2 * msgValOfBits m (fun j ↦ bits j.succ)

private theorem msgValOfBits_lt (m : ℕ) (bits : Fin m → Bool) :
    msgValOfBits m bits < 2 ^ m := by
  induction m with
  | zero => simp [msgValOfBits]
  | succ m ih =>
      rw [msgValOfBits, pow_succ']
      have h0 : (bits 0).toNat ≤ 1 := Bool.toNat_le (bits 0)
      have h1 := ih (fun j ↦ bits j.succ)
      omega

private theorem msgValOfBits_bitOfMsg (m n : ℕ) (hn : n < 2 ^ m) :
    msgValOfBits m (fun j : Fin m ↦ n.testBit j.1) = n := by
  induction m generalizing n with
  | zero =>
      simp only [pow_zero, Nat.lt_one_iff] at hn
      subst hn
      rfl
  | succ m ih =>
      rw [msgValOfBits]
      have hn2 : n / 2 < 2 ^ m := by
        rw [pow_succ'] at hn
        omega
      have hsub : (fun j : Fin m ↦ n.testBit j.succ.1) =
          (fun j : Fin m ↦ (n / 2).testBit j.1) := by
        ext j
        simp [Nat.testBit_succ]
      rw [hsub, ih (n / 2) hn2]
      have hbit0 : (n.testBit (0 : Fin (m + 1)).1).toNat = n % 2 := by
        change (n.testBit 0).toNat = n % 2
        rw [Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
      rw [hbit0]
      exact Nat.mod_add_div n 2

private theorem testBit_msgValOfBits :
    ∀ (m : ℕ) (bits : Fin m → Bool) (j : Fin m),
      (msgValOfBits m bits).testBit j.1 = bits j
  | 0, _, j => Fin.elim0 j
  | m + 1, bits, j => by
      refine Fin.cases ?_ ?_ j
      · change ((bits 0).toNat + 2 * msgValOfBits m (fun r ↦ bits r.succ)).testBit 0 = bits 0
        rw [Nat.testBit_zero]
        cases h : bits 0 <;> simp
      · intro i
        change ((bits 0).toNat + 2 * msgValOfBits m (fun r ↦ bits r.succ)).testBit (i.1 + 1) =
          bits i.succ
        rw [Nat.testBit_succ]
        have hdiv : ((bits 0).toNat + 2 * msgValOfBits m (fun r ↦ bits r.succ)) / 2 =
            msgValOfBits m (fun r ↦ bits r.succ) := by
          have h0 : (bits 0).toNat < 2 := by cases bits 0 <;> simp
          rw [Nat.add_mul_div_left _ _ Nat.zero_lt_two, Nat.div_eq_of_lt h0, zero_add]
        rw [hdiv]
        exact testBit_msgValOfBits m (fun r ↦ bits r.succ) i

/-- Reconstructs an `m`-bit message `Fin (2 ^ m)` from its bit vector `Fin m → Bool`. -/
def msgOfBits {m : ℕ} (bits : Fin m → Bool) : Fin (2 ^ m) :=
  ⟨msgValOfBits m bits, msgValOfBits_lt m bits⟩

/-- Round-trip identity reconstructing `msg` from `bitOfMsg msg`. -/
@[simp]
theorem msgOfBits_bitOfMsg {m : ℕ} (msg : Fin (2 ^ m)) :
    msgOfBits (bitOfMsg msg) = msg := by
  ext
  exact msgValOfBits_bitOfMsg m msg.1 msg.2

/-- Round-trip identity extracting bit `j` from `msgOfBits bits`. -/
@[simp]
theorem bitOfMsg_msgOfBits {m : ℕ} (bits : Fin m → Bool) (j : Fin m) :
    bitOfMsg (msgOfBits bits) j = bits j :=
  testBit_msgValOfBits m bits j

/-! ### Causal Relay Policies (Local and Global State Information) -/

/-- Causal relay policy with local information only: the source encoder at time `n` depends on the
message `M`, each intermediate relay `i` at time `n` depends on received symbols on hop `i` up to
time `n - 1`, and the destination decodes from the `t` received symbols on hop `k - 1`. -/
@[ext]
structure LocalRelayPolicy (m k t : ℕ) where
  /-- Source encoder mapping time `n` and message `M` to channel input `X_0[n]`. -/
  srcTx : Fin t → Fin (2 ^ m) → Bool
  /-- Relay `i` encoder mapping time `n` and past received symbols `Y_i[0..n-1]` to `X_{i+1}[n]`. -/
  relayTx : Fin k → (n : Fin t) → (Fin n → BECOutput) → Bool
  /-- Destination decoder mapping received symbols `Y_{k-1}[0..t-1]` to message estimate. -/
  decode : (Fin t → BECOutput) → Fin (2 ^ m)

/-- Causal relay policy with global state information (GSI): every node at time `n` additionally
observes all link channel states across the entire network up to time `n - 1`, and the destination
decoder additionally observes all link channel states up to time `t - 1`. -/
@[ext]
structure GSIRelayPolicy (m k t : ℕ) where
  /-- Source encoder with causal GSI `S[0..k-1, 0..n-1]`. -/
  srcTx : (n : Fin t) → Fin (2 ^ m) → (Fin k × Fin n → Bool) → Bool
  /-- Relay `i` encoder with past received symbols `Y_i[0..n-1]` and causal GSI. -/
  relayTx : Fin k → (n : Fin t) → (Fin n → BECOutput) → (Fin k × Fin n → Bool) → Bool
  /-- Destination decoder with received symbols `Y_{k-1}[0..t-1]` and full GSI. -/
  decode : (Fin t → BECOutput) → (Fin k × Fin t → Bool) → Fin (2 ^ m)

/-- Canonical embedding of a local relay policy into a GSI relay policy ignoring global state. -/
def LocalRelayPolicy.toGSIRelayPolicy {m k t : ℕ} (pol : LocalRelayPolicy m k t) :
    GSIRelayPolicy m k t where
  srcTx n msg _ := pol.srcTx n msg
  relayTx i n rx _ := pol.relayTx i n rx
  decode rx _ := pol.decode rx

/-- Unfolding equation for `LocalRelayPolicy.toGSIRelayPolicy`. -/
theorem LocalRelayPolicy.toGSIRelayPolicy_def {m k t : ℕ} (pol : LocalRelayPolicy m k t) :
    pol.toGSIRelayPolicy =
      { srcTx := fun n msg _ ↦ pol.srcTx n msg
        relayTx := fun i n rx _ ↦ pol.relayTx i n rx
        decode := fun rx _ ↦ pol.decode rx } := by
  rfl

@[simp]
theorem toGSIRelayPolicy_srcTx {m k t : ℕ} (pol : LocalRelayPolicy m k t)
    (n : Fin t) (msg : Fin (2 ^ m)) (s : Fin k × Fin n → Bool) :
    pol.toGSIRelayPolicy.srcTx n msg s = pol.srcTx n msg := by
  rfl

@[simp]
theorem toGSIRelayPolicy_relayTx {m k t : ℕ} (pol : LocalRelayPolicy m k t)
    (i : Fin k) (n : Fin t) (rx : Fin n → BECOutput) (s : Fin k × Fin n → Bool) :
    pol.toGSIRelayPolicy.relayTx i n rx s = pol.relayTx i n rx := by
  rfl

@[simp]
theorem toGSIRelayPolicy_decode {m k t : ℕ} (pol : LocalRelayPolicy m k t)
    (rx : Fin t → BECOutput) (s : Fin k × Fin t → Bool) :
    pol.toGSIRelayPolicy.decode rx s = pol.decode rx := by
  rfl

/-- Channel input symbol `X_i[n]` transmitted over hop `i` at time `n` under a GSI policy `pol`
and sample point `ω`, defined by structural recursion on hop index `i.1`. -/
def gsiTx {m k t : ℕ} (pol : GSIRelayPolicy m k t) (ω : TandemSampleSpace m k t)
    (i : Fin k) (n : Fin t) : Bool :=
  Nat.rec
    (motive := fun iVal ↦ iVal < k → Fin t → Bool)
    (fun _ n' ↦ pol.srcTx n' ω.1 (fun p ↦ ω.2 (p.1, ⟨p.2.1, Nat.lt_trans p.2.2 n'.2⟩)))
    (fun iVal ih hi n' ↦
      let prevHi : iVal < k := Nat.lt_of_succ_lt hi
      pol.relayTx ⟨iVal, prevHi⟩ n'
        (fun r ↦
          let rTime : Fin t := ⟨r.1, Nat.lt_trans r.2 n'.2⟩
          if ω.2 (⟨iVal, prevHi⟩, rTime) then some (ih prevHi rTime) else none)
        (fun p ↦ ω.2 (p.1, ⟨p.2.1, Nat.lt_trans p.2.2 n'.2⟩)))
    i.1 i.2 n

/-- Channel output symbol `Y_i[n]` observed at node `i + 1` at time `n` under GSI policy `pol`. -/
def gsiRx {m k t : ℕ} (pol : GSIRelayPolicy m k t) (ω : TandemSampleSpace m k t)
    (i : Fin k) (n : Fin t) : BECOutput :=
  if ω.2 (i, n) then some (gsiTx pol ω i n) else none

/-- Unfolding equation for `gsiTx`. -/
theorem gsiTx_def {m k t : ℕ} (pol : GSIRelayPolicy m k t) (ω : TandemSampleSpace m k t)
    (i : Fin k) (n : Fin t) :
    gsiTx pol ω i n =
      Nat.rec
        (motive := fun iVal ↦ iVal < k → Fin t → Bool)
        (fun _ n' ↦ pol.srcTx n' ω.1 (fun p ↦ ω.2 (p.1, ⟨p.2.1, Nat.lt_trans p.2.2 n'.2⟩)))
        (fun iVal ih hi n' ↦
          let prevHi : iVal < k := Nat.lt_of_succ_lt hi
          pol.relayTx ⟨iVal, prevHi⟩ n'
            (fun r ↦
              let rTime : Fin t := ⟨r.1, Nat.lt_trans r.2 n'.2⟩
              if ω.2 (⟨iVal, prevHi⟩, rTime) then some (ih prevHi rTime) else none)
            (fun p ↦ ω.2 (p.1, ⟨p.2.1, Nat.lt_trans p.2.2 n'.2⟩)))
        i.1 i.2 n := by
  rfl

/-- Unfolding equation for `gsiRx`. -/
theorem gsiRx_def {m k t : ℕ} (pol : GSIRelayPolicy m k t) (ω : TandemSampleSpace m k t)
    (i : Fin k) (n : Fin t) :
    gsiRx pol ω i n = if ω.2 (i, n) then some (gsiTx pol ω i n) else none := by
  rfl

/-- Source hop `i = 0` transmission equation for `gsiTx`. -/
theorem gsiTx_zero {m k t : ℕ} (pol : GSIRelayPolicy m k t) (ω : TandemSampleSpace m k t)
    (hk : 0 < k) (n : Fin t) :
    gsiTx pol ω ⟨0, hk⟩ n =
      pol.srcTx n ω.1 (fun p ↦ ω.2 (p.1, ⟨p.2.1, Nat.lt_trans p.2.2 n.2⟩)) := by
  rfl

/-- Relay hop `i + 1` transmission equation for `gsiTx`. -/
theorem gsiTx_succ {m k t : ℕ} (pol : GSIRelayPolicy m k t) (ω : TandemSampleSpace m k t)
    (i : ℕ) (hi : i + 1 < k) (n : Fin t) :
    gsiTx pol ω ⟨i + 1, hi⟩ n =
      pol.relayTx ⟨i, Nat.lt_of_succ_lt hi⟩ n
        (fun r ↦ gsiRx pol ω ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨r.1, Nat.lt_trans r.2 n.2⟩)
        (fun p ↦ ω.2 (p.1, ⟨p.2.1, Nat.lt_trans p.2.2 n.2⟩)) := by
  rfl

@[simp]
theorem channelState_gsiRx {m k t : ℕ} (pol : GSIRelayPolicy m k t)
    (ω : TandemSampleSpace m k t) (i : Fin k) (n : Fin t) :
    channelState (gsiRx pol ω i n) = ω.2 (i, n) := by
  rw [gsiRx_def]
  cases ω.2 (i, n) <;> simp

/-- Channel input symbol `X_i[n]` transmitted over hop `i` at time `n` under a local policy
`pol`. -/
def localTx {m k t : ℕ} (pol : LocalRelayPolicy m k t) (ω : TandemSampleSpace m k t)
    (i : Fin k) (n : Fin t) : Bool :=
  gsiTx pol.toGSIRelayPolicy ω i n

/-- Channel output symbol `Y_i[n]` observed at node `i + 1` at time `n` under local policy
`pol`. -/
def localRx {m k t : ℕ} (pol : LocalRelayPolicy m k t) (ω : TandemSampleSpace m k t)
    (i : Fin k) (n : Fin t) : BECOutput :=
  gsiRx pol.toGSIRelayPolicy ω i n

/-- Unfolding equation for `localTx`. -/
theorem localTx_def {m k t : ℕ} (pol : LocalRelayPolicy m k t) (ω : TandemSampleSpace m k t)
    (i : Fin k) (n : Fin t) :
    localTx pol ω i n = gsiTx pol.toGSIRelayPolicy ω i n := by
  rfl

/-- Unfolding equation for `localRx`. -/
theorem localRx_def {m k t : ℕ} (pol : LocalRelayPolicy m k t) (ω : TandemSampleSpace m k t)
    (i : Fin k) (n : Fin t) :
    localRx pol ω i n = if ω.2 (i, n) then some (localTx pol ω i n) else none := by
  rfl

/-- Source hop `i = 0` transmission equation for `localTx`. -/
theorem localTx_zero {m k t : ℕ} (pol : LocalRelayPolicy m k t) (ω : TandemSampleSpace m k t)
    (hk : 0 < k) (n : Fin t) :
    localTx pol ω ⟨0, hk⟩ n = pol.srcTx n ω.1 := by
  rfl

/-- Relay hop `i + 1` transmission equation for `localTx`. -/
theorem localTx_succ {m k t : ℕ} (pol : LocalRelayPolicy m k t) (ω : TandemSampleSpace m k t)
    (i : ℕ) (hi : i + 1 < k) (n : Fin t) :
    localTx pol ω ⟨i + 1, hi⟩ n =
      pol.relayTx ⟨i, Nat.lt_of_succ_lt hi⟩ n
        (fun r ↦ localRx pol ω ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨r.1, Nat.lt_trans r.2 n.2⟩) := by
  rfl

@[simp]
theorem gsiTx_toGSIRelayPolicy {m k t : ℕ} (pol : LocalRelayPolicy m k t)
    (ω : TandemSampleSpace m k t) (i : Fin k) (n : Fin t) :
    gsiTx pol.toGSIRelayPolicy ω i n = localTx pol ω i n := by
  rfl

@[simp]
theorem gsiRx_toGSIRelayPolicy {m k t : ℕ} (pol : LocalRelayPolicy m k t)
    (ω : TandemSampleSpace m k t) (i : Fin k) (n : Fin t) :
    gsiRx pol.toGSIRelayPolicy ω i n = localRx pol ω i n := by
  rfl

/-- Decoded message `M̂_{k, t}` at destination node `k` after `t` channel uses under GSI policy
`pol`. -/
def gsiDecode {m k t : ℕ} (pol : GSIRelayPolicy m k t) (hk : 0 < k)
    (ω : TandemSampleSpace m k t) : Fin (2 ^ m) :=
  pol.decode (fun n ↦ gsiRx pol ω ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ n) ω.2

/-- Unfolding equation for `gsiDecode`. -/
theorem gsiDecode_def {m k t : ℕ} (pol : GSIRelayPolicy m k t) (hk : 0 < k)
    (ω : TandemSampleSpace m k t) :
    gsiDecode pol hk ω =
      pol.decode (fun n ↦ gsiRx pol ω ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ n) ω.2 := by
  rfl

@[simp]
theorem gsiDecode_toGSIRelayPolicy {m k t : ℕ} (pol : LocalRelayPolicy m k t) (hk : 0 < k)
    (ω : TandemSampleSpace m k t) :
    gsiDecode pol.toGSIRelayPolicy hk ω =
      pol.decode (fun n ↦ localRx pol ω ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ n) := by
  rfl

/-- Block decoding error probability `P{M̂_{k, t} ≠ M}` of a GSI relay policy `pol`. -/
noncomputable def gsiErrorProb (m k t : ℕ) (hk : 0 < k) (ε : ℕ → ℝ)
    (pol : GSIRelayPolicy m k t) : ℝ :=
  (tandemMeasure m k t ε).real {ω | gsiDecode pol hk ω ≠ ω.1}

/-- Unfolding equation for `gsiErrorProb`. -/
theorem gsiErrorProb_def (m k t : ℕ) (hk : 0 < k) (ε : ℕ → ℝ) (pol : GSIRelayPolicy m k t) :
    gsiErrorProb m k t hk ε pol =
      (tandemMeasure m k t ε).real {ω | gsiDecode pol hk ω ≠ ω.1} := by
  rfl

/-- Block decoding error probability `P{M̂_{k, t} ≠ M}` of a local relay policy `pol`. -/
noncomputable def localErrorProb (m k t : ℕ) (hk : 0 < k) (ε : ℕ → ℝ)
    (pol : LocalRelayPolicy m k t) : ℝ :=
  gsiErrorProb m k t hk ε pol.toGSIRelayPolicy

/-- Unfolding equation for `localErrorProb`. -/
theorem localErrorProb_def (m k t : ℕ) (hk : 0 < k) (ε : ℕ → ℝ)
    (pol : LocalRelayPolicy m k t) :
    localErrorProb m k t hk ε pol = gsiErrorProb m k t hk ε pol.toGSIRelayPolicy := by
  rfl

/-- Nonnegativity of `gsiErrorProb`. -/
theorem gsiErrorProb_nonneg (m k t : ℕ) (hk : 0 < k) (ε : ℕ → ℝ)
    (pol : GSIRelayPolicy m k t) : 0 ≤ gsiErrorProb m k t hk ε pol :=
  measureReal_nonneg

/-- Upper bound `gsiErrorProb ≤ 1`. -/
theorem gsiErrorProb_le_one (m k t : ℕ) (hk : 0 < k) (ε : ℕ → ℝ)
    (pol : GSIRelayPolicy m k t) : gsiErrorProb m k t hk ε pol ≤ 1 :=
  measureReal_le_one

/-- Nonnegativity of `localErrorProb`. -/
theorem localErrorProb_nonneg (m k t : ℕ) (hk : 0 < k) (ε : ℕ → ℝ)
    (pol : LocalRelayPolicy m k t) : 0 ≤ localErrorProb m k t hk ε pol :=
  measureReal_nonneg

/-- Upper bound `localErrorProb ≤ 1`. -/
theorem localErrorProb_le_one (m k t : ℕ) (hk : 0 < k) (ε : ℕ → ℝ)
    (pol : LocalRelayPolicy m k t) : localErrorProb m k t hk ε pol ≤ 1 :=
  measureReal_le_one

/-- Decomposition of `gsiErrorProb` as the uniform average over `msg ∈ Fin (2 ^ m)` of conditional
link-state error probabilities. -/
theorem gsiErrorProb_eq_avg (m k t : ℕ) (hk : 0 < k) (ε : ℕ → ℝ)
    (pol : GSIRelayPolicy m k t) :
    gsiErrorProb m k t hk ε pol =
      (2 ^ m : ℝ)⁻¹ *
        ∑ msg : Fin (2 ^ m),
          (linkStateMeasure k t ε).real {s | gsiDecode pol hk (msg, s) ≠ msg} := by
  rw [gsiErrorProb_def, measureReal_def, tandemMeasure_eq_prod,
    Measure.prod_apply (MeasurableSet.of_discrete), lintegral_fintype]
  have hterm : ∀ msg : Fin (2 ^ m),
      linkStateMeasure k t ε (Prod.mk msg ⁻¹' {ω | gsiDecode pol hk ω ≠ ω.1}) *
          msgMeasure m {msg} =
        (2 ^ m : ℝ≥0∞)⁻¹ *
          linkStateMeasure k t ε {s | gsiDecode pol hk (msg, s) ≠ msg} := by
    intro msg
    rw [msgMeasure_singleton, mul_comm]
    rfl
  simp_rw [hterm, ← Finset.mul_sum]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  rfl

/-! ### Minimum Delay and Monotonicity -/

/-- Minimum delay `t*_{m, k}({ε_i}, ξ)` required to achieve block error probability strictly less
than `ξ` over `k` hops (`hasGSI = true` allows GSI policies; `hasGSI = false` restricts to local
policies). -/
noncomputable def minDelay (hasGSI : Bool) (m k : ℕ) (hk : 0 < k) (ε : ℕ → ℝ) (ξ : ℝ) : ℕ :=
  sInf {t : ℕ | ∃ pol : GSIRelayPolicy m k t,
    (hasGSI = false → ∃ lpol : LocalRelayPolicy m k t, pol = lpol.toGSIRelayPolicy) ∧
      gsiErrorProb m k t hk ε pol < ξ}

/-- Unfolding equation for `minDelay`. -/
theorem minDelay_def (hasGSI : Bool) (m k : ℕ) (hk : 0 < k) (ε : ℕ → ℝ) (ξ : ℝ) :
    minDelay hasGSI m k hk ε ξ =
      sInf {t : ℕ | ∃ pol : GSIRelayPolicy m k t,
        (hasGSI = false → ∃ lpol : LocalRelayPolicy m k t, pol = lpol.toGSIRelayPolicy) ∧
          gsiErrorProb m k t hk ε pol < ξ} := by
  rfl

/-- Characterization of `minDelay` in the GSI regime (`hasGSI = true`). -/
theorem minDelay_true_eq (m k : ℕ) (hk : 0 < k) (ε : ℕ → ℝ) (ξ : ℝ) :
    minDelay true m k hk ε ξ =
      sInf {t : ℕ | ∃ pol : GSIRelayPolicy m k t, gsiErrorProb m k t hk ε pol < ξ} := by
  rw [minDelay_def]
  congr 1
  ext t
  simp

/-- Characterization of `minDelay` in the local-information regime (`hasGSI = false`). -/
theorem minDelay_false_eq (m k : ℕ) (hk : 0 < k) (ε : ℕ → ℝ) (ξ : ℝ) :
    minDelay false m k hk ε ξ =
      sInf {t : ℕ | ∃ lpol : LocalRelayPolicy m k t, localErrorProb m k t hk ε lpol < ξ} := by
  rw [minDelay_def]
  congr 1
  ext t
  simp [localErrorProb_def]

/-- Upper bound `minDelay true m k hk ε ξ ≤ t` from any GSI policy achieving `< ξ`. -/
theorem minDelay_true_le_of_lt {m k t : ℕ} (hk : 0 < k) {ε : ℕ → ℝ} {ξ : ℝ}
    {pol : GSIRelayPolicy m k t} (hpol : gsiErrorProb m k t hk ε pol < ξ) :
    minDelay true m k hk ε ξ ≤ t := by
  rw [minDelay_true_eq]
  exact Nat.sInf_le ⟨pol, hpol⟩

/-- Upper bound `minDelay false m k hk ε ξ ≤ t` from any local policy achieving `< ξ`. -/
theorem minDelay_false_le_of_lt {m k t : ℕ} (hk : 0 < k) {ε : ℕ → ℝ} {ξ : ℝ}
    {lpol : LocalRelayPolicy m k t} (hlpol : localErrorProb m k t hk ε lpol < ξ) :
    minDelay false m k hk ε ξ ≤ t := by
  rw [minDelay_false_eq]
  exact Nat.sInf_le ⟨lpol, hlpol⟩

/-- Minimum delay with GSI is at most minimum delay with local information only. -/
theorem gsiMinDelay_le_localMinDelay (m k : ℕ) (hk : 0 < k) (ε : ℕ → ℝ) (ξ : ℝ)
    (hne : {t : ℕ | ∃ lpol : LocalRelayPolicy m k t, localErrorProb m k t hk ε lpol < ξ}.Nonempty) :
    minDelay true m k hk ε ξ ≤ minDelay false m k hk ε ξ := by
  rw [minDelay_true_eq, minDelay_false_eq]
  refine csInf_le_csInf' hne ?_
  rintro t ⟨lpol, hlpol⟩
  exact ⟨lpol.toGSIRelayPolicy, hlpol⟩

/-- Monotonicity of `minDelay` when relaxing the error threshold `ξ₁ ≤ ξ₂`. -/
theorem minDelay_anti_err (hasGSI : Bool) (m k : ℕ) (hk : 0 < k) (ε : ℕ → ℝ)
    {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ≤ ξ₂)
    (hne : {t : ℕ | ∃ pol : GSIRelayPolicy m k t,
      (hasGSI = false → ∃ lpol : LocalRelayPolicy m k t, pol = lpol.toGSIRelayPolicy) ∧
        gsiErrorProb m k t hk ε pol < ξ₁}.Nonempty) :
    minDelay hasGSI m k hk ε ξ₂ ≤ minDelay hasGSI m k hk ε ξ₁ := by
  rw [minDelay_def, minDelay_def]
  refine csInf_le_csInf' hne ?_
  rintro t ⟨pol, hloc, hpol⟩
  exact ⟨pol, hloc, lt_of_lt_of_le hpol hξ⟩

private def embedMsg {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (r : Fin (2 ^ (m₂ - m₁)))
    (msg₁ : Fin (2 ^ m₁)) : Fin (2 ^ m₂) :=
  ⟨msg₁.1 + 2 ^ m₁ * r.1, by
    have h1 : msg₁.1 + 2 ^ m₁ * r.1 < 2 ^ m₁ * (r.1 + 1) := by
      rw [mul_add, mul_one]
      omega
    have h2 : 2 ^ m₁ * (r.1 + 1) ≤ 2 ^ m₁ * 2 ^ (m₂ - m₁) :=
      Nat.mul_le_mul_left _ r.2
    have h3 : 2 ^ m₁ * 2 ^ (m₂ - m₁) = 2 ^ m₂ := by
      rw [← pow_add, Nat.add_sub_of_le hm]
    omega⟩

private def projMsg (m₁ m₂ : ℕ) (msg₂ : Fin (2 ^ m₂)) : Fin (2 ^ m₁) :=
  ⟨msg₂.1 % 2 ^ m₁, Nat.mod_lt _ (by positivity)⟩

private theorem projMsg_embedMsg {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (r : Fin (2 ^ (m₂ - m₁)))
    (msg₁ : Fin (2 ^ m₁)) :
    projMsg m₁ m₂ (embedMsg hm r msg₁) = msg₁ := by
  ext
  simp [projMsg, embedMsg, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt msg₁.2]

private def msgSplitEquiv {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    Fin (2 ^ (m₂ - m₁)) × Fin (2 ^ m₁) ≃ Fin (2 ^ m₂) where
  toFun p := embedMsg hm p.1 p.2
  invFun msg₂ :=
    (⟨msg₂.1 / 2 ^ m₁, by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hm]
        exact msg₂.2⟩,
     projMsg m₁ m₂ msg₂)
  left_inv p := by
    ext
    · simp only [embedMsg]
      have hpos : 0 < 2 ^ m₁ := Nat.pos_of_ne_zero (by positivity)
      rw [Nat.add_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt p.2.2, add_zero]
    · exact congrArg Fin.val (projMsg_embedMsg hm p.1 p.2)
  right_inv msg₂ := by
    ext
    simp [embedMsg, projMsg, Nat.mod_add_div]

private def restrictGSIPolicy {m₁ m₂ k t : ℕ} (hm : m₁ ≤ m₂) (r : Fin (2 ^ (m₂ - m₁)))
    (pol : GSIRelayPolicy m₂ k t) : GSIRelayPolicy m₁ k t where
  srcTx n msg₁ s := pol.srcTx n (embedMsg hm r msg₁) s
  relayTx := pol.relayTx
  decode rx s := projMsg m₁ m₂ (pol.decode rx s)

private def restrictLocalPolicy {m₁ m₂ k t : ℕ} (hm : m₁ ≤ m₂) (r : Fin (2 ^ (m₂ - m₁)))
    (lpol : LocalRelayPolicy m₂ k t) : LocalRelayPolicy m₁ k t where
  srcTx n msg₁ := lpol.srcTx n (embedMsg hm r msg₁)
  relayTx := lpol.relayTx
  decode rx := projMsg m₁ m₂ (lpol.decode rx)

private theorem restrictGSIPolicy_toGSI {m₁ m₂ k t : ℕ} (hm : m₁ ≤ m₂)
    (r : Fin (2 ^ (m₂ - m₁))) (lpol : LocalRelayPolicy m₂ k t) :
    restrictGSIPolicy hm r lpol.toGSIRelayPolicy =
      (restrictLocalPolicy hm r lpol).toGSIRelayPolicy :=
  rfl

private theorem gsiTx_restrictGSIPolicy {m₁ m₂ k t : ℕ} (hm : m₁ ≤ m₂)
    (r : Fin (2 ^ (m₂ - m₁))) (pol : GSIRelayPolicy m₂ k t)
    (msg₁ : Fin (2 ^ m₁)) (s : Fin k × Fin t → Bool) (i : Fin k) (n : Fin t) :
    gsiTx (restrictGSIPolicy hm r pol) (msg₁, s) i n =
      gsiTx pol (embedMsg hm r msg₁, s) i n := by
  obtain ⟨iVal, hi⟩ := i
  induction iVal generalizing n with
  | zero => rfl
  | succ iVal ih =>
      have prevHi : iVal < k := Nat.lt_of_succ_lt hi
      rw [gsiTx_succ, gsiTx_succ]
      have hfn :
          (fun u : Fin n ↦
            gsiRx (restrictGSIPolicy hm r pol) (msg₁, s) ⟨iVal, prevHi⟩
              ⟨u.1, Nat.lt_trans u.2 n.2⟩) =
          (fun u : Fin n ↦
            gsiRx pol (embedMsg hm r msg₁, s) ⟨iVal, prevHi⟩
              ⟨u.1, Nat.lt_trans u.2 n.2⟩) := by
        funext u
        rw [gsiRx_def, gsiRx_def]
        dsimp only
        rw [ih ⟨u.1, Nat.lt_trans u.2 n.2⟩ prevHi]
      change pol.relayTx ⟨iVal, prevHi⟩ n _ _ = pol.relayTx ⟨iVal, prevHi⟩ n _ _
      rw [hfn]

private theorem gsiDecode_restrictGSIPolicy {m₁ m₂ k t : ℕ} (hm : m₁ ≤ m₂)
    (r : Fin (2 ^ (m₂ - m₁))) (pol : GSIRelayPolicy m₂ k t) (hk : 0 < k)
    (msg₁ : Fin (2 ^ m₁)) (s : Fin k × Fin t → Bool) :
    gsiDecode (restrictGSIPolicy hm r pol) hk (msg₁, s) =
      projMsg m₁ m₂ (gsiDecode pol hk (embedMsg hm r msg₁, s)) := by
  rw [gsiDecode_def, gsiDecode_def]
  have hfn :
      (fun n : Fin t ↦
        gsiRx (restrictGSIPolicy hm r pol) (msg₁, s)
          ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ n) =
      (fun n : Fin t ↦
        gsiRx pol (embedMsg hm r msg₁, s)
          ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ n) := by
    funext n
    rw [gsiRx_def, gsiRx_def]
    dsimp only
    rw [gsiTx_restrictGSIPolicy hm r pol msg₁ s _ n]
  change projMsg m₁ m₂ (pol.decode _ s) = projMsg m₁ m₂ (pol.decode _ s)
  rw [hfn]

/-- For `m₁ ≤ m₂`, any `m₂`-bit policy induces an `m₁`-bit policy with no larger block error
probability, preserving locality when `hasGSI = false`. -/
theorem exists_policy_gsiErrorProb_le_of_le (hasGSI : Bool) {m₁ m₂ k t : ℕ} (hm : m₁ ≤ m₂)
    (hk : 0 < k) (ε : ℕ → ℝ) (pol₂ : GSIRelayPolicy m₂ k t)
    (hloc₂ : hasGSI = false → ∃ lpol₂ : LocalRelayPolicy m₂ k t, pol₂ = lpol₂.toGSIRelayPolicy) :
    ∃ pol₁ : GSIRelayPolicy m₁ k t,
      (hasGSI = false → ∃ lpol₁ : LocalRelayPolicy m₁ k t, pol₁ = lpol₁.toGSIRelayPolicy) ∧
      gsiErrorProb m₁ k t hk ε pol₁ ≤ gsiErrorProb m₂ k t hk ε pol₂ := by
  have hsum_le :
      ∑ r : Fin (2 ^ (m₂ - m₁)), gsiErrorProb m₁ k t hk ε (restrictGSIPolicy hm r pol₂) ≤
        ∑ _r : Fin (2 ^ (m₂ - m₁)), gsiErrorProb m₂ k t hk ε pol₂ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [gsiErrorProb_eq_avg]
    rw [← Finset.mul_sum]
    have hpoint : ∀ (r : Fin (2 ^ (m₂ - m₁))) (msg₁ : Fin (2 ^ m₁)),
        (linkStateMeasure k t ε).real
            {s | gsiDecode (restrictGSIPolicy hm r pol₂) hk (msg₁, s) ≠ msg₁} ≤
          (linkStateMeasure k t ε).real
            {s | gsiDecode pol₂ hk (embedMsg hm r msg₁, s) ≠ embedMsg hm r msg₁} := by
      intro r msg₁
      refine measureReal_mono (μ := linkStateMeasure k t ε) fun s hs hdec ↦ hs ?_
      rw [gsiDecode_restrictGSIPolicy, hdec, projMsg_embedMsg]
    have hsum2 :
        (∑ r : Fin (2 ^ (m₂ - m₁)), ∑ msg₁ : Fin (2 ^ m₁),
            (linkStateMeasure k t ε).real
              {s | gsiDecode (restrictGSIPolicy hm r pol₂) hk (msg₁, s) ≠ msg₁}) ≤
          ∑ msg₂ : Fin (2 ^ m₂),
            (linkStateMeasure k t ε).real {s | gsiDecode pol₂ hk (msg₂, s) ≠ msg₂} := by
      calc
        (∑ r : Fin (2 ^ (m₂ - m₁)), ∑ msg₁ : Fin (2 ^ m₁),
            (linkStateMeasure k t ε).real
              {s | gsiDecode (restrictGSIPolicy hm r pol₂) hk (msg₁, s) ≠ msg₁})
            ≤ ∑ r : Fin (2 ^ (m₂ - m₁)), ∑ msg₁ : Fin (2 ^ m₁),
                (linkStateMeasure k t ε).real
                  {s | gsiDecode pol₂ hk (embedMsg hm r msg₁, s) ≠ embedMsg hm r msg₁} :=
              Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun msg₁ _ ↦ hpoint r msg₁
        _ = ∑ p : Fin (2 ^ (m₂ - m₁)) × Fin (2 ^ m₁),
              (linkStateMeasure k t ε).real
                {s | gsiDecode pol₂ hk (msgSplitEquiv hm p, s) ≠ msgSplitEquiv hm p} := by
              rw [Fintype.sum_prod_type]
              rfl
        _ = ∑ msg₂ : Fin (2 ^ m₂),
              (linkStateMeasure k t ε).real {s | gsiDecode pol₂ hk (msg₂, s) ≠ msg₂} :=
              Equiv.sum_comp (msgSplitEquiv hm)
                (fun msg₂ ↦ (linkStateMeasure k t ε).real
                  {s | gsiDecode pol₂ hk (msg₂, s) ≠ msg₂})
    have hcoeff :
        ((2 : ℝ) ^ m₁)⁻¹ = ((2 : ℝ) ^ (m₂ - m₁)) * ((2 : ℝ) ^ m₂)⁻¹ := by
      have hm2 : (2 : ℝ) ^ m₂ = (2 : ℝ) ^ m₁ * (2 : ℝ) ^ (m₂ - m₁) := by
        rw [← pow_add, Nat.add_sub_of_le hm]
      rw [hm2]
      field_simp
    have hc_nonneg : 0 ≤ ((2 : ℝ) ^ (m₂ - m₁)) * ((2 : ℝ) ^ m₂)⁻¹ :=
      mul_nonneg (by positivity) (by positivity)
    push_cast
    rw [hcoeff, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum2 hc_nonneg
  have hne_r : (Finset.univ : Finset (Fin (2 ^ (m₂ - m₁)))).Nonempty :=
    ⟨⟨0, by positivity⟩, Finset.mem_univ _⟩
  obtain ⟨r, _, hr⟩ := Finset.exists_le_of_sum_le hne_r hsum_le
  refine ⟨restrictGSIPolicy hm r pol₂, ?_, hr⟩
  intro hfalse
  obtain ⟨lpol₂, rfl⟩ := hloc₂ hfalse
  exact ⟨restrictLocalPolicy hm r lpol₂, restrictGSIPolicy_toGSI hm r lpol₂⟩

/-- Monotonicity of `minDelay` in message bit-length `m₁ ≤ m₂`. -/
theorem minDelay_mono_msg (hasGSI : Bool) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (k : ℕ) (hk : 0 < k)
    (ε : ℕ → ℝ) (ξ : ℝ)
    (hne : {t : ℕ | ∃ pol : GSIRelayPolicy m₂ k t,
      (hasGSI = false → ∃ lpol : LocalRelayPolicy m₂ k t, pol = lpol.toGSIRelayPolicy) ∧
        gsiErrorProb m₂ k t hk ε pol < ξ}.Nonempty) :
    minDelay hasGSI m₁ k hk ε ξ ≤ minDelay hasGSI m₂ k hk ε ξ := by
  rw [minDelay_def, minDelay_def]
  refine csInf_le_csInf' hne ?_
  rintro t ⟨pol₂, hloc₂, hpol₂⟩
  obtain ⟨pol₁, hloc₁, hle⟩ := exists_policy_gsiErrorProb_le_of_le hasGSI hm hk ε pol₂ hloc₂
  exact ⟨pol₁, hloc₁, lt_of_le_of_lt hle hpol₂⟩

end Papers.arxiv_2604_13588
