module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Condrey, "Privacy-Preserving Proof of
   Human Authorship via Zero-Knowledge Process Attestation", arXiv:2603.00179 (v3),
   https://arxiv.org/abs/2603.00179. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00179.Defs
public import Papers.arxiv_2603_00179.MinimumLeakage
public import Papers.arxiv_2603_00179.Commitment

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# ZK-PoP Arithmetic Circuit Construction and Security Analysis

This module formalizes Sections IV and VII of
`paper.tex` (`arXiv:2603.00179v3`) on top of `Defs`,
`MinimumLeakage`, and `Commitment`:
1. **Arithmetic circuit constraint systems (C1)–(C4)** (Section IV.C, Equations 1–4):
   - **(C1) SWF chain & Poseidon Merkle verification**: `swfSampleIndex`,
     `SatisfiesSWFSampledChain`, `SatisfiesSWFMerkleChain`, `SatisfiesFullSWFChain`, probabilistic
     uniform Merkle-sampling evasion and detection theorems `prob_uniform_swf_evasion_checkpoint`,
     `prob_uniform_swf_evasion_session`, `prob_uniform_swf_detection_session`, and numerical bounds
     (`swfCheckpointEvasionProb_01_2`, `swfCumulativeDetectionProb_20_gt`,
     `swf_session_evasion_120_bounds`).
   - **(C2) Behavioral range verification**: `SatisfiesBehavioralRange` and centered deviation.
   - **(C3) Temporal consistency**: `SatisfiesTemporalConsistency`,
     `SatisfiesSessionTemporalConsistency`, strict monotonicity, and total duration lower bound
     (`CheckpointPublicInput.claimedDuration` is carried as a public input at `paper.tex:334`,
     while Equation 3 at `paper.tex:362` enforces $\tau_i - \tau_{i-1} \ge d_{\min}$).
   - **(C4) Content binding wired to Pedersen commitments**: `SatisfiesContentBinding`,
     `SatisfiesPedersenContentBinding`, `SatisfiesPedersenContentBinding.collision_or_dl_of_ne`,
     and combined circuit relation `SatisfiesZKPoPCircuit`.
2. **Circuit size analysis and batch verification** (Sections IV.D–IV.E, Table I; Poseidon vs.
   SHA-256 also at `paper.tex:321`): `basicCircuitR1CS_decomposition`,
   `poseidon_vs_sha256_r1cs_ratio`, `batchVerificationPairings_lt_naive`,
   `batchVerificationPairings_ten`, and `batchVerificationPairings_ten_ratio`.
3. **Concrete computational soundness reduction, adaptive EER, and ideal functionality**
   (Section VII, Theorem 6 `\label{thm:soundness}`): derived event inclusions
   `zkpop_forgery_subset_reduction` and `zkpop_forgery_subset_reduction_with_dl` (explicitly wiring
   `SatisfiesPedersenContentBinding.collision_or_dl_of_ne` into `zkpopPedersenDLEvent`), measure
   bounds `zkpop_soundness_measureReal_bound` and `zkpop_soundness_measureReal_bound_with_dl`,
   asymptotic negligibility `zkpop_computational_soundness`,
   `zkpop_computational_soundness_of_game`, and `zkpop_computational_soundness_of_game_with_dl`,
   adaptive EER bounds, `PassesRetypeDefense`, `retype_defense_calibration_gaps`,
   `idealFunctionalityPoP`, and concrete `Multiplicative (ZMod 7)` witnesses
   (`example_satisfiesZKPoPCircuit`, `example_zkpop_computational_soundness_of_game`,
   $m = 12, N = 10, k = 2$).

## Source correspondence

* Section IV.C (`\label{sec:construction}`, lines 325–370; public input `claimedDuration` at
  line 334, Eq. 3 at line 362): `swfSampleIndex`, `SatisfiesSWFSampledChain`,
  `SatisfiesSWFMerkleChain`, `SatisfiesFullSWFChain`, `swfFabricatedCount`,
  `swfFabricatedFraction`, `prob_uniform_swf_evasion_checkpoint`,
  `prob_uniform_swf_evasion_session`, `prob_uniform_swf_detection_session`,
  `swfCheckpointEvasionProb`, `swfSessionEvasionProb`, `swfCumulativeDetectionProb`,
  `swfCheckpointEvasionProb_01_2`, `SatisfiesBehavioralRange`, `SatisfiesTemporalConsistency`,
  `SatisfiesSessionTemporalConsistency`, `SatisfiesContentBinding`,
  `SatisfiesPedersenContentBinding`, `SatisfiesZKPoPCircuit`.
* Sections IV.D–IV.E & Table I (`\label{tab:circuit-size}`, lines 371–465; batch verification
  pairing ratio at line 463; Poseidon vs. SHA-256 also at line 321):
  `basicCircuitR1CS_decomposition`, `poseidon_vs_sha256_r1cs_ratio`,
  `batchVerificationPairings_lt_naive`, `batchVerificationPairings_ten`,
  `batchVerificationPairings_ten_ratio`.
* Section VII (`\label{sec:security}`, lines 586–627):
  `zkpop_forgery_subset_reduction`, `zkpop_soundness_measureReal_bound`,
  `zkpop_computational_soundness`, `zkpop_computational_soundness_of_game`,
  `zkpopPedersenDLEvent`, `zkpopValidReferenceEventWithDL`,
  `zkpop_forgery_subset_reduction_with_dl`, `zkpop_soundness_measureReal_bound_with_dl`,
  `zkpop_computational_soundness_of_game_with_dl`, `example_zkpop_computational_soundness_of_game`,
  `marginal_false_accept_120_lt_120`, `adaptive_eer_120_bounds`, `adaptive_eer_120_lt_neg_57`,
  `adaptive_eer_96_lt`, `PassesRetypeDefense`, `retype_defense_calibration_gaps`,
  `idealFunctionalityPoP`, `idealFunctionalityPoP_eq_true_iff`.

## Formalization notes

Two power approximations in `arXiv:2603.00179v3` round slightly past the stated power-of-ten bound:
1. Section IV.C (line 352): for $f = 0.1$, $k = 2$, $n = 120$, $(0.9)^{240} \in (10^{-11},
   1.05 \times 10^{-11})$ (`swf_session_evasion_120_bounds`,
   `swfCumulativeDetectionProb_120_bounds`), whereas $242$ samples satisfy $(0.9)^{242} < 10^{-11}$
   (`swf_evasion_242_lt`).
2. Section VII.A (line 602): for adaptive EER $= 32.9\%$, $n = 120$, $0.329^{120} \in (10^{-58},
   1.16 \times 10^{-58})$ (`adaptive_eer_120_bounds`, `adaptive_eer_120_lt_neg_57`), whereas
   $0.329^{96} < 10^{-46}$ holds strictly (`adaptive_eer_96_lt`).

In addition, for `arXiv:2603.00179v3`:
3. Section VII.B (lines 610–612): `retype_defense_calibration_gaps` reflects the `v3`
   ScholaWrite/KLiCKe calibration (revision ratio separation $0.02 < 0.23$, KLiCKe lag-1
   autocorrelation $r_1 = 0.111 > 0$, and $\tau_\delta = 0.08$ threshold midpoint
   $(4.1\% + 6.3\%) / 2 = 5.2\%$).
4. Section VII.C (lines 622–627): `idealFunctionalityPoP` formalizes the standalone circuit ideal
   functionality of Section VII.C (UC extension is explicitly left to future work in `v3`).
-/

public section

open MeasureTheory ProbabilityTheory Set Computability
open scoped BigOperators

namespace Papers.arxiv_2603_00179

/-! ### Constraint System (C1): SWF Chain Verification and Merkle Sampling -/

/-- Deterministic Fiat–Shamir SWF chain index selector $j_\ell = H_{\mathsf{P}}(R_i \| \ell)
\bmod N$ mapping sample index $\ell \in \mathbb{N}$ to $\mathrm{Fin}\,N$. -/
def swfSampleIndex {Digest : Type*} (poseidonSample : Digest → ℕ → ℕ) (root : Digest)
    (N : ℕ) [NeZero N] (ℓ : ℕ) : Fin N :=
  ⟨poseidonSample root ℓ % N, Nat.mod_lt _ (NeZero.pos N)⟩

/-- Definitional unfolding of `swfSampleIndex`. -/
lemma swfSampleIndex_def {Digest : Type*} (poseidonSample : Digest → ℕ → ℕ) (root : Digest)
    (N : ℕ) [NeZero N] (ℓ : ℕ) :
    swfSampleIndex poseidonSample root N ℓ =
      ⟨poseidonSample root ℓ % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by rfl

/-- The underlying natural number value of `swfSampleIndex` is `poseidonSample root ℓ % N`. -/
@[simp]
lemma swfSampleIndex_val {Digest : Type*} (poseidonSample : Digest → ℕ → ℕ) (root : Digest)
    (N : ℕ) [NeZero N] (ℓ : ℕ) :
    (swfSampleIndex poseidonSample root N ℓ).val = poseidonSample root ℓ % N := by rfl

/-- Sampled SWF chain verification: for all $\ell \in \mathrm{Fin}\,k$, the Fiat–Shamir sampled
position $j_\ell = \mathsf{swfSampleIndex}(R_i, \ell)$ satisfies $s_{j_\ell + 1} = H(s_{j_\ell})$.
-/
def SatisfiesSWFSampledChain {Digest State : Type*} {N : ℕ} [NeZero N]
    (swfStep : State → State) (poseidonSample : Digest → ℕ → ℕ) (root : Digest) (k : ℕ)
    (s : Fin (N + 1) → State) : Prop :=
  ∀ ℓ : Fin k,
    let j := swfSampleIndex poseidonSample root N ℓ.val
    swfStep (s j.castSucc) = s j.succ

/-- Definitional unfolding of `SatisfiesSWFSampledChain`. -/
lemma satisfiesSWFSampledChain_def {Digest State : Type*} {N : ℕ} [NeZero N]
    (swfStep : State → State) (poseidonSample : Digest → ℕ → ℕ) (root : Digest) (k : ℕ)
    (s : Fin (N + 1) → State) :
    SatisfiesSWFSampledChain swfStep poseidonSample root k s =
      ∀ ℓ : Fin k,
        let j := swfSampleIndex poseidonSample root N ℓ.val
        swfStep (s j.castSucc) = s j.succ := by rfl

/-- Logical characterization of `SatisfiesSWFSampledChain`. -/
@[simp]
theorem satisfiesSWFSampledChain_iff {Digest State : Type*} {N : ℕ} [NeZero N]
    (swfStep : State → State) (poseidonSample : Digest → ℕ → ℕ) (root : Digest) (k : ℕ)
    (s : Fin (N + 1) → State) :
    SatisfiesSWFSampledChain swfStep poseidonSample root k s ↔
      ∀ ℓ : Fin k,
        swfStep (s (swfSampleIndex poseidonSample root N ℓ.val).castSucc) =
          s (swfSampleIndex poseidonSample root N ℓ.val).succ := by rfl

/-- At $k = 0$ samples, `SatisfiesSWFSampledChain` holds vacuously. -/
theorem satisfiesSWFSampledChain_zero {Digest State : Type*} {N : ℕ} [NeZero N]
    (swfStep : State → State) (poseidonSample : Digest → ℕ → ℕ) (root : Digest)
    (s : Fin (N + 1) → State) :
    SatisfiesSWFSampledChain swfStep poseidonSample root 0 s :=
  (satisfiesSWFSampledChain_iff ..).mpr fun ℓ ↦ Fin.elim0 ℓ

/-- Decreasing the sample count $k_1 \le k_2$ preserves `SatisfiesSWFSampledChain`. -/
theorem SatisfiesSWFSampledChain.mono_le {Digest State : Type*} {N : ℕ} [NeZero N]
    {swfStep : State → State} {poseidonSample : Digest → ℕ → ℕ} {root : Digest} {k₁ k₂ : ℕ}
    {s : Fin (N + 1) → State} (hk : k₁ ≤ k₂)
    (h : SatisfiesSWFSampledChain swfStep poseidonSample root k₂ s) :
    SatisfiesSWFSampledChain swfStep poseidonSample root k₁ s :=
  (satisfiesSWFSampledChain_iff ..).mpr fun ℓ ↦
    (satisfiesSWFSampledChain_iff ..).mp h ⟨ℓ.val, ℓ.isLt.trans_le hk⟩

/-- Constraint (C1): Poseidon Merkle root binding $\mathsf{merkleRoot}(s) = R_i$ together with
sampled SWF step verification at the $k$ Fiat–Shamir positions derived from $R_i$. -/
def SatisfiesSWFMerkleChain {Digest State : Type*} {N : ℕ} [NeZero N]
    (merkleRoot : (Fin (N + 1) → State) → Digest) (swfStep : State → State)
    (poseidonSample : Digest → ℕ → ℕ) (root : Digest) (k : ℕ)
    (s : Fin (N + 1) → State) : Prop :=
  merkleRoot s = root ∧ SatisfiesSWFSampledChain swfStep poseidonSample root k s

/-- Definitional unfolding of `SatisfiesSWFMerkleChain`. -/
lemma satisfiesSWFMerkleChain_def {Digest State : Type*} {N : ℕ} [NeZero N]
    (merkleRoot : (Fin (N + 1) → State) → Digest) (swfStep : State → State)
    (poseidonSample : Digest → ℕ → ℕ) (root : Digest) (k : ℕ)
    (s : Fin (N + 1) → State) :
    SatisfiesSWFMerkleChain merkleRoot swfStep poseidonSample root k s =
      (merkleRoot s = root ∧ SatisfiesSWFSampledChain swfStep poseidonSample root k s) := by rfl

/-- Logical characterization of `SatisfiesSWFMerkleChain`. -/
@[simp]
theorem satisfiesSWFMerkleChain_iff {Digest State : Type*} {N : ℕ} [NeZero N]
    (merkleRoot : (Fin (N + 1) → State) → Digest) (swfStep : State → State)
    (poseidonSample : Digest → ℕ → ℕ) (root : Digest) (k : ℕ)
    (s : Fin (N + 1) → State) :
    SatisfiesSWFMerkleChain merkleRoot swfStep poseidonSample root k s ↔
      merkleRoot s = root ∧ SatisfiesSWFSampledChain swfStep poseidonSample root k s := by rfl

/-- Full SWF chain validity across all $N$ sequential steps: $s_{j+1} = H(s_j)$ for all $j$. -/
def SatisfiesFullSWFChain {State : Type*} {N : ℕ}
    (swfStep : State → State) (s : Fin (N + 1) → State) : Prop :=
  ∀ j : Fin N, swfStep (s j.castSucc) = s j.succ

/-- Definitional unfolding of `SatisfiesFullSWFChain`. -/
lemma satisfiesFullSWFChain_def {State : Type*} {N : ℕ}
    (swfStep : State → State) (s : Fin (N + 1) → State) :
    SatisfiesFullSWFChain swfStep s = ∀ j : Fin N, swfStep (s j.castSucc) = s j.succ := by rfl

/-- Logical characterization of `SatisfiesFullSWFChain`. -/
@[simp]
theorem satisfiesFullSWFChain_iff {State : Type*} {N : ℕ}
    (swfStep : State → State) (s : Fin (N + 1) → State) :
    SatisfiesFullSWFChain swfStep s ↔ ∀ j : Fin N, swfStep (s j.castSucc) = s j.succ := by rfl

/-- Any honestly computed full SWF chain satisfies the sampled SWF constraint for every $k$. -/
theorem SatisfiesFullSWFChain.satisfiesSWFSampledChain {Digest State : Type*} {N : ℕ} [NeZero N]
    {swfStep : State → State} {s : Fin (N + 1) → State}
    (hfull : SatisfiesFullSWFChain swfStep s) (poseidonSample : Digest → ℕ → ℕ)
    (root : Digest) (k : ℕ) :
    SatisfiesSWFSampledChain swfStep poseidonSample root k s :=
  (satisfiesSWFSampledChain_iff ..).mpr fun ℓ ↦
    (satisfiesFullSWFChain_iff ..).mp hfull (swfSampleIndex poseidonSample root N ℓ.val)

/-- Completeness of (C1): any honestly computed full SWF chain committed to `root` satisfies
`SatisfiesSWFMerkleChain`. -/
theorem SatisfiesFullSWFChain.satisfiesSWFMerkleChain {Digest State : Type*} {N : ℕ} [NeZero N]
    {merkleRoot : (Fin (N + 1) → State) → Digest} {swfStep : State → State}
    {s : Fin (N + 1) → State} {root : Digest}
    (hfull : SatisfiesFullSWFChain swfStep s) (hroot : merkleRoot s = root)
    (poseidonSample : Digest → ℕ → ℕ) (k : ℕ) :
    SatisfiesSWFMerkleChain merkleRoot swfStep poseidonSample root k s :=
  (satisfiesSWFMerkleChain_iff ..).mpr ⟨hroot, hfull.satisfiesSWFSampledChain poseidonSample root k⟩

/-- Per-checkpoint evasion probability $(1 - f)^k$ when an adversary fabricates a fraction $f$ of
SWF chain states and the circuit checks $k$ sampled positions. -/
def swfCheckpointEvasionProb (f : ℝ) (k : ℕ) : ℝ := (1 - f) ^ k

/-- Session evasion probability $(1 - f)^{k n}$ across $n$ checkpoints with $k$ samples each. -/
def swfSessionEvasionProb (f : ℝ) (k n : ℕ) : ℝ := (1 - f) ^ (k * n)

/-- Cumulative detection probability $1 - (1 - f)^{k n}$ across $n$ checkpoints with $k$ samples
each for an adversary fabricating fraction $f$ of SWF states. -/
def swfCumulativeDetectionProb (f : ℝ) (k n : ℕ) : ℝ := 1 - (1 - f) ^ (k * n)

/-- Definitional unfolding of `swfCheckpointEvasionProb`. -/
lemma swfCheckpointEvasionProb_def (f : ℝ) (k : ℕ) :
    swfCheckpointEvasionProb f k = (1 - f) ^ k := by rfl

/-- Definitional unfolding of `swfSessionEvasionProb`. -/
lemma swfSessionEvasionProb_def (f : ℝ) (k n : ℕ) :
    swfSessionEvasionProb f k n = (1 - f) ^ (k * n) := by rfl

/-- Definitional unfolding of `swfCumulativeDetectionProb`. -/
lemma swfCumulativeDetectionProb_def (f : ℝ) (k n : ℕ) :
    swfCumulativeDetectionProb f k n = 1 - (1 - f) ^ (k * n) := by rfl

/-- Cumulative detection probability is the complement of session evasion probability. -/
theorem swfCumulativeDetectionProb_eq_one_sub (f : ℝ) (k n : ℕ) :
    swfCumulativeDetectionProb f k n = 1 - swfSessionEvasionProb f k n := by rfl

/-- Compounding identity: raising the per-checkpoint evasion probability $(1 - f)^k$ to the $n$-th
power yields the session evasion probability $(1 - f)^{k n}$. -/
theorem swfCheckpointEvasionProb_pow (f : ℝ) (k n : ℕ) :
    (swfCheckpointEvasionProb f k) ^ n = swfSessionEvasionProb f k n := by
  rw [swfCheckpointEvasionProb_def, swfSessionEvasionProb_def, ← pow_mul]

/-- With zero fabrication ($f = 0$), per-checkpoint evasion probability is $1$. -/
@[simp]
theorem swfCheckpointEvasionProb_zero_left (k : ℕ) : swfCheckpointEvasionProb 0 k = 1 := by
  simp [swfCheckpointEvasionProb_def]

/-- With zero fabrication ($f = 0$), cumulative detection probability is $0$. -/
@[simp]
theorem swfCumulativeDetectionProb_zero_left (k n : ℕ) :
    swfCumulativeDetectionProb 0 k n = 0 := by simp [swfCumulativeDetectionProb_def]

/-- Per-checkpoint evasion probability lies in $[0, 1]$ for $f \in [0, 1]$. -/
theorem swfCheckpointEvasionProb_mem_Icc {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (k : ℕ) :
    swfCheckpointEvasionProb f k ∈ Icc 0 1 := by
  rw [swfCheckpointEvasionProb_def]
  exact ⟨pow_nonneg (by linarith) k, pow_le_one₀ (by linarith) (by linarith)⟩

/-- Session evasion probability lies in $[0, 1]$ for $f \in [0, 1]$. -/
theorem swfSessionEvasionProb_mem_Icc {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (k n : ℕ) :
    swfSessionEvasionProb f k n ∈ Icc 0 1 := by
  rw [swfSessionEvasionProb_def]
  exact ⟨pow_nonneg (by linarith) (k * n), pow_le_one₀ (by linarith) (by linarith)⟩

/-- Cumulative detection probability lies in $[0, 1]$ for $f \in [0, 1]$. -/
theorem swfCumulativeDetectionProb_mem_Icc {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (k n : ℕ) :
    swfCumulativeDetectionProb f k n ∈ Icc 0 1 := by
  have ⟨h0, h1⟩ := swfSessionEvasionProb_mem_Icc hf0 hf1 k n
  rw [swfCumulativeDetectionProb_eq_one_sub]; exact ⟨by linarith, by linarith⟩

/-- Cumulative detection probability is monotone increasing in the fabricated fraction
$f \in [0, 1]$. -/
theorem swfCumulativeDetectionProb_mono_f {f₁ f₂ : ℝ} (hf₂ : f₂ ≤ 1) (h12 : f₁ ≤ f₂) (k n : ℕ) :
    swfCumulativeDetectionProb f₁ k n ≤ swfCumulativeDetectionProb f₂ k n := by
  rw [swfCumulativeDetectionProb_def, swfCumulativeDetectionProb_def]
  linarith [pow_le_pow_left₀ (by linarith) (by linarith : 1 - f₂ ≤ 1 - f₁) (k * n)]

/-- Cumulative detection probability is monotone increasing in the sample count $k$. -/
theorem swfCumulativeDetectionProb_mono_k {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (n : ℕ) :
    swfCumulativeDetectionProb f k₁ n ≤ swfCumulativeDetectionProb f k₂ n := by
  rw [swfCumulativeDetectionProb_def, swfCumulativeDetectionProb_def]
  linarith [pow_le_pow_of_le_one (by linarith) (by linarith : 1 - f ≤ 1)
    (Nat.mul_le_mul_right n hk)]

/-- Cumulative detection probability is monotone increasing in the number of checkpoints $n$. -/
theorem swfCumulativeDetectionProb_mono_n {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (k : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    swfCumulativeDetectionProb f k n₁ ≤ swfCumulativeDetectionProb f k n₂ := by
  rw [swfCumulativeDetectionProb_def, swfCumulativeDetectionProb_def]
  linarith [pow_le_pow_of_le_one (by linarith) (by linarith : 1 - f ≤ 1)
    (Nat.mul_le_mul_left k hn)]

/-! ### Probabilistic Merkle-Sampling Evasion and Detection Bounds -/

/-- Number of fabricated SWF transitions $j \in \mathrm{Fin}\,N$ with
$H(s_j) \ne s_{j+1}$ in a candidate chain $s : \mathrm{Fin}\,(N + 1) \to \mathrm{State}$. -/
def swfFabricatedCount {State : Type*} [DecidableEq State] {N : ℕ}
    (swfStep : State → State) (s : Fin (N + 1) → State) : ℕ :=
  (Finset.univ.filter fun j : Fin N ↦ swfStep (s j.castSucc) ≠ s j.succ).card

/-- Definitional unfolding of `swfFabricatedCount`. -/
lemma swfFabricatedCount_def {State : Type*} [DecidableEq State] {N : ℕ}
    (swfStep : State → State) (s : Fin (N + 1) → State) :
    swfFabricatedCount swfStep s =
      (Finset.univ.filter fun j : Fin N ↦ swfStep (s j.castSucc) ≠ s j.succ).card := by rfl

/-- Fraction $f = |\text{fabricated}| / N$ of invalid transitions in a candidate SWF chain. -/
noncomputable def swfFabricatedFraction {State : Type*} [DecidableEq State] {N : ℕ}
    (swfStep : State → State) (s : Fin (N + 1) → State) : ℝ :=
  (swfFabricatedCount swfStep s : ℝ) / (N : ℝ)

/-- Definitional unfolding of `swfFabricatedFraction`. -/
lemma swfFabricatedFraction_def {State : Type*} [DecidableEq State] {N : ℕ}
    (swfStep : State → State) (s : Fin (N + 1) → State) :
    swfFabricatedFraction swfStep s = (swfFabricatedCount swfStep s : ℝ) / (N : ℝ) := by rfl

private lemma valid_card_div_eq_one_sub {State : Type*} [DecidableEq State] {N : ℕ} [NeZero N]
    (swfStep : State → State) (s : Fin (N + 1) → State) :
    ((Finset.univ.filter fun j : Fin N ↦ swfStep (s j.castSucc) = s j.succ).card : ℝ) /
      (N : ℝ) = 1 - swfFabricatedFraction swfStep s := by
  have hsum : (Finset.univ.filter fun j : Fin N ↦ swfStep (s j.castSucc) = s j.succ).card +
      swfFabricatedCount swfStep s = N := by
    rw [swfFabricatedCount_def]
    simpa [Fintype.card_fin] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin N)))
      (p := fun j : Fin N ↦ swfStep (s j.castSucc) = s j.succ)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hcast : ((Finset.univ.filter fun j : Fin N ↦ swfStep (s j.castSucc) = s j.succ).card : ℝ) =
      (N : ℝ) - (swfFabricatedCount swfStep s : ℝ) := by
    have : ((Finset.univ.filter fun j : Fin N ↦ swfStep (s j.castSucc) = s j.succ).card : ℝ) +
        (swfFabricatedCount swfStep s : ℝ) = (N : ℝ) := by exact_mod_cast hsum
    linarith
  rw [swfFabricatedFraction_def, hcast, sub_div, div_self hN]

/-- Under uniform independent sampling of $k$ positions from $\mathrm{Fin}\,N$, the probability
that a candidate SWF chain $s$ with fabricated fraction $f$ passes all $k$ checks equals
$(1 - f)^k$. -/
theorem prob_uniform_swf_evasion_checkpoint {State : Type*} [DecidableEq State] {N : ℕ}
    [NeZero N] (swfStep : State → State) (s : Fin (N + 1) → State) (k : ℕ) :
    (((PMF.uniformFintype (Fin k → Fin N)).map fun idx ↦
        decide (∀ ℓ : Fin k, swfStep (s (idx ℓ).castSucc) = s (idx ℓ).succ)) true).toReal =
      swfCheckpointEvasionProb (swfFabricatedFraction swfStep s) k := by
  let V : Finset (Fin N) :=
    Finset.univ.filter fun j : Fin N ↦ swfStep (s j.castSucc) = s j.succ
  have hfilter : (Finset.univ.filter fun idx : Fin k → Fin N ↦
        decide (∀ ℓ : Fin k, swfStep (s (idx ℓ).castSucc) = s (idx ℓ).succ) = true) =
      Fintype.piFinset (fun _ : Fin k ↦ V) := by
    ext idx
    simp [V, Fintype.mem_piFinset]
  rw [toReal_map_uniformFintype_true, hfilter, Fintype.card_piFinset, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_pow, ← div_pow, valid_card_div_eq_one_sub, swfCheckpointEvasionProb_def]

/-- Across $n$ checkpoints with uniform independent sampling of $k$ positions per checkpoint, if
every checkpoint chain has fabricated fraction $f$, the probability of evading detection across
the entire session equals $(1 - f)^{k n}$. -/
theorem prob_uniform_swf_evasion_session {State : Type*} [DecidableEq State] {N : ℕ}
    [NeZero N] (swfStep : State → State) {n : ℕ} (s : Fin n → Fin (N + 1) → State)
    (k : ℕ) {f : ℝ} (hf : ∀ i : Fin n, swfFabricatedFraction swfStep (s i) = f) :
    (((PMF.uniformFintype (Fin n → Fin k → Fin N)).map fun idx ↦
        decide (∀ (i : Fin n) (ℓ : Fin k),
          swfStep (s i (idx i ℓ).castSucc) = s i (idx i ℓ).succ)) true).toReal =
      swfSessionEvasionProb f k n := by
  let V : Fin n → Finset (Fin N) :=
    fun i ↦ Finset.univ.filter fun j : Fin N ↦ swfStep (s i j.castSucc) = s i j.succ
  have hfilter : (Finset.univ.filter fun idx : Fin n → Fin k → Fin N ↦
        decide (∀ (i : Fin n) (ℓ : Fin k),
          swfStep (s i (idx i ℓ).castSucc) = s i (idx i ℓ).succ) = true) =
      Fintype.piFinset (fun i : Fin n ↦ Fintype.piFinset (fun _ : Fin k ↦ V i)) := by
    ext idx
    simp [V, Fintype.mem_piFinset]
  rw [toReal_map_uniformFintype_true, hfilter, Fintype.card_piFinset]
  have hnum : ((∏ i : Fin n, (Fintype.piFinset (fun _ : Fin k ↦ V i)).card : ℕ) : ℝ) =
      ∏ i : Fin n, ((V i).card : ℝ) ^ k := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  have hden : (Fintype.card (Fin n → Fin k → Fin N) : ℝ) = ∏ _i : Fin n, (N : ℝ) ^ k := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow]
  rw [hnum, hden, ← Finset.prod_div_distrib]
  calc ∏ i : Fin n, ((V i).card : ℝ) ^ k / (N : ℝ) ^ k
      = ∏ i : Fin n, (((V i).card : ℝ) / (N : ℝ)) ^ k :=
        Finset.prod_congr rfl fun i _ ↦ (div_pow _ _ _).symm
    _ = ∏ _i : Fin n, (1 - f) ^ k :=
        Finset.prod_congr rfl fun i _ ↦ by rw [valid_card_div_eq_one_sub, hf i]
    _ = swfSessionEvasionProb f k n := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
          swfSessionEvasionProb_def]

/-- Across $n$ checkpoints with uniform independent sampling of $k$ positions per checkpoint, if
every checkpoint chain has fabricated fraction $f$, the probability of detecting at least one
fabricated transition equals $1 - (1 - f)^{k n}$. -/
theorem prob_uniform_swf_detection_session {State : Type*} [DecidableEq State] {N : ℕ}
    [NeZero N] (swfStep : State → State) {n : ℕ} (s : Fin n → Fin (N + 1) → State)
    (k : ℕ) {f : ℝ} (hf : ∀ i : Fin n, swfFabricatedFraction swfStep (s i) = f) :
    (((PMF.uniformFintype (Fin n → Fin k → Fin N)).map fun idx ↦
        decide (∃ (i : Fin n) (ℓ : Fin k),
          swfStep (s i (idx i ℓ).castSucc) ≠ s i (idx i ℓ).succ)) true).toReal =
      swfCumulativeDetectionProb f k n := by
  let P := PMF.uniformFintype (Fin n → Fin k → Fin N)
  let D : (Fin n → Fin k → Fin N) → Bool := fun idx ↦
    decide (∀ (i : Fin n) (ℓ : Fin k), swfStep (s i (idx i ℓ).castSucc) = s i (idx i ℓ).succ)
  have hnot : (fun idx : Fin n → Fin k → Fin N ↦
        decide (∃ (i : Fin n) (ℓ : Fin k),
          swfStep (s i (idx i ℓ).castSucc) ≠ s i (idx i ℓ).succ)) = fun idx ↦ !D idx := by
    funext idx
    by_cases h : ∀ (i : Fin n) (ℓ : Fin k), swfStep (s i (idx i ℓ).castSucc) = s i (idx i ℓ).succ
    · simp [D, h]
    · have hex : ∃ (i : Fin n) (ℓ : Fin k),
          swfStep (s i (idx i ℓ).castSucc) ≠ s i (idx i ℓ).succ := by
        push Not at h; exact h
      simp [D, h, hex]
  have hmap : (P.map fun idx ↦ !D idx) true = (P.map D) false := by
    rw [PMF.map_apply, PMF.map_apply]
    congr 1; funext idx; cases D idx <;> simp
  have hsum := toReal_map_bool_true_add_false P D
  have hev := prob_uniform_swf_evasion_session swfStep s k hf
  rw [hnot, hmap, swfCumulativeDetectionProb_eq_one_sub]
  linarith

/-! ### Numerical SWF Evasion and Detection Bounds -/

/-- At $f = 0.1$ and $k = 2$, the per-checkpoint evasion probability equals $0.81$. -/
theorem swfCheckpointEvasionProb_01_2 :
    swfCheckpointEvasionProb (1 / 10) 2 = 81 / 100 := by
  rw [swfCheckpointEvasionProb_def]; norm_num

/-- At $f = 0.1$, $k = 2$, and $n = 20$ checkpoints, cumulative detection exceeds $98.5\%$. -/
theorem swfCumulativeDetectionProb_20_gt :
    985 / 1000 < swfCumulativeDetectionProb (1 / 10) 2 20 := by
  rw [swfCumulativeDetectionProb_def]; norm_num

/-- Sharp two-sided bounds on session evasion probability $(0.9)^{240}$ at $f = 0.1$, $k = 2$,
$n = 120$: $10^{-11} < (0.9)^{240} < 1.05 \times 10^{-11}$. -/
theorem swf_session_evasion_120_bounds :
    (10 : ℝ) ^ (-11 : ℤ) < swfSessionEvasionProb (1 / 10) 2 120 ∧
      swfSessionEvasionProb (1 / 10) 2 120 < (105 / 100 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) := by
  rw [swfSessionEvasionProb_def]; norm_num

/-- Sharp two-sided bounds on cumulative detection probability $1 - (0.9)^{240}$ at $f = 0.1$,
$k = 2$, $n = 120$: $1 - 1.05 \times 10^{-11} < 1 - (0.9)^{240} < 1 - 10^{-11}$. -/
theorem swfCumulativeDetectionProb_120_bounds :
    1 - (105 / 100 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) < swfCumulativeDetectionProb (1 / 10) 2 120 ∧
      swfCumulativeDetectionProb (1 / 10) 2 120 < 1 - (10 : ℝ) ^ (-11 : ℤ) := by
  rw [swfCumulativeDetectionProb_def]; norm_num

/-- At $f = 0.1$, $k = 2$, $n = 120$, cumulative detection lies in $(1 - 10^{-10}, 1)$. -/
theorem swfCumulativeDetectionProb_120_gt_ten_neg_ten :
    1 - (10 : ℝ) ^ (-10 : ℤ) < swfCumulativeDetectionProb (1 / 10) 2 120 ∧
      swfCumulativeDetectionProb (1 / 10) 2 120 < 1 := by
  rw [swfCumulativeDetectionProb_def]; norm_num

/-- Increasing the total sample count from $240$ to $242$ pushes evasion below $10^{-11}$:
$0 < (0.9)^{242} < 10^{-11}$. -/
theorem swf_evasion_242_lt :
    0 < (9 / 10 : ℝ) ^ 242 ∧ (9 / 10 : ℝ) ^ 242 < (10 : ℝ) ^ (-11 : ℤ) := by norm_num

/-! ### Constraint System (C2): Behavioral Range Verification -/

/-- Constraint (C2): every behavioral feature $f_j$ ($j \in \mathrm{Fin}\,m$) lies within
$[\mu_j - k_\sigma \sigma_j, \mu_j + k_\sigma \sigma_j]$ (default $k_\sigma = 3$). -/
def SatisfiesBehavioralRange {m : ℕ} (μ σ f : Fin m → ℝ) (kSigma : ℝ := 3) : Prop :=
  ∀ j : Fin m, inPopulationRange (μ j) (σ j) (f j) kSigma

/-- Definitional unfolding of `SatisfiesBehavioralRange`. -/
lemma satisfiesBehavioralRange_def {m : ℕ} (μ σ f : Fin m → ℝ) (kSigma : ℝ) :
    SatisfiesBehavioralRange μ σ f kSigma =
      ∀ j : Fin m, inPopulationRange (μ j) (σ j) (f j) kSigma := by rfl

/-- Logical characterization of `SatisfiesBehavioralRange`. -/
@[simp]
theorem satisfiesBehavioralRange_iff {m : ℕ} (μ σ f : Fin m → ℝ) (kSigma : ℝ) :
    SatisfiesBehavioralRange μ σ f kSigma ↔
      ∀ j : Fin m, inPopulationRange (μ j) (σ j) (f j) kSigma := by rfl

/-- Equivalence between (C2) behavioral range verification and componentwise centered deviation
$|f_j - \mu_j| \le k_\sigma \sigma_j$. -/
theorem satisfiesBehavioralRange_iff_abs_sub_le {m : ℕ} (μ σ f : Fin m → ℝ) (kSigma : ℝ) :
    SatisfiesBehavioralRange μ σ f kSigma ↔ ∀ j : Fin m, |f j - μ j| ≤ kSigma * σ j := by
  simp only [satisfiesBehavioralRange_iff, inPopulationRange_iff_abs_sub_le]

/-- The population mean vector $\mathbf{f} = \boldsymbol{\mu}$ satisfies (C2) whenever
$k_\sigma \ge 0$ and $\sigma_j \ge 0$. -/
theorem satisfiesBehavioralRange_self {m : ℕ} (μ σ : Fin m → ℝ) {kSigma : ℝ}
    (hk : 0 ≤ kSigma) (hσ : ∀ j : Fin m, 0 ≤ σ j) :
    SatisfiesBehavioralRange μ σ μ kSigma := by
  rw [satisfiesBehavioralRange_iff_abs_sub_le]
  intro j; rw [sub_self, abs_zero]; exact mul_nonneg hk (hσ j)

/-- Widening the multiplier $k_{\sigma,1} \le k_{\sigma,2}$ preserves (C2) when $\sigma_j \ge 0$. -/
theorem SatisfiesBehavioralRange.mono_kSigma {m : ℕ} {μ σ f : Fin m → ℝ} {k₁ k₂ : ℝ}
    (hk : k₁ ≤ k₂) (hσ : ∀ j : Fin m, 0 ≤ σ j) (h : SatisfiesBehavioralRange μ σ f k₁) :
    SatisfiesBehavioralRange μ σ f k₂ := by
  rw [satisfiesBehavioralRange_iff_abs_sub_le] at h ⊢
  exact fun j ↦ (h j).trans (mul_le_mul_of_nonneg_right hk (hσ j))

/-! ### Constraint System (C3): Temporal Consistency -/

/-- Constraint (C3) for a single checkpoint transition: $\tau_i - \tau_{i-1} \ge d_{\min}$. -/
def SatisfiesTemporalConsistency (d_min : ℤ) (τ_prev τ_curr : ℤ) : Prop := d_min ≤ τ_curr - τ_prev

/-- Definitional unfolding of `SatisfiesTemporalConsistency`. -/
lemma satisfiesTemporalConsistency_def (d_min : ℤ) (τ_prev τ_curr : ℤ) :
    SatisfiesTemporalConsistency d_min τ_prev τ_curr = (d_min ≤ τ_curr - τ_prev) := by rfl

/-- Logical characterization of `SatisfiesTemporalConsistency`. -/
@[simp]
theorem satisfiesTemporalConsistency_iff (d_min : ℤ) (τ_prev τ_curr : ℤ) :
    SatisfiesTemporalConsistency d_min τ_prev τ_curr ↔ d_min ≤ τ_curr - τ_prev := by rfl

/-- Additive reorganization of `SatisfiesTemporalConsistency`:
$\tau_{i-1} + d_{\min} \le \tau_i$. -/
theorem satisfiesTemporalConsistency_iff_add_le (d_min : ℤ) (τ_prev τ_curr : ℤ) :
    SatisfiesTemporalConsistency d_min τ_prev τ_curr ↔ τ_prev + d_min ≤ τ_curr := by
  rw [satisfiesTemporalConsistency_iff, le_sub_iff_add_le, add_comm]

/-- When $d_{\min} > 0$, `SatisfiesTemporalConsistency` enforces $\tau_{i-1} < \tau_i$. -/
theorem SatisfiesTemporalConsistency.lt_of_pos {d_min τ_prev τ_curr : ℤ}
    (hd : 0 < d_min) (h : SatisfiesTemporalConsistency d_min τ_prev τ_curr) :
    τ_prev < τ_curr := by rw [satisfiesTemporalConsistency_iff] at h; omega

/-- Session-wide temporal consistency across $n$ checkpoint intervals: every consecutive pair of
timestamps $(\tau_i, \tau_{i+1})$ satisfies $\tau_{i+1} - \tau_i \ge d_{\min}$. -/
def SatisfiesSessionTemporalConsistency (d_min : ℤ) {n : ℕ} (τ : Fin (n + 1) → ℤ) : Prop :=
  ∀ i : Fin n, SatisfiesTemporalConsistency d_min (τ i.castSucc) (τ i.succ)

/-- Definitional unfolding of `SatisfiesSessionTemporalConsistency`. -/
lemma satisfiesSessionTemporalConsistency_def (d_min : ℤ) {n : ℕ} (τ : Fin (n + 1) → ℤ) :
    SatisfiesSessionTemporalConsistency d_min τ =
      ∀ i : Fin n, SatisfiesTemporalConsistency d_min (τ i.castSucc) (τ i.succ) := by rfl

/-- Logical characterization of `SatisfiesSessionTemporalConsistency`. -/
@[simp]
theorem satisfiesSessionTemporalConsistency_iff (d_min : ℤ) {n : ℕ} (τ : Fin (n + 1) → ℤ) :
    SatisfiesSessionTemporalConsistency d_min τ ↔
      ∀ i : Fin n, d_min ≤ τ i.succ - τ i.castSucc := by rfl

/-- When $d_{\min} > 0$, any session timestamp trajectory satisfying (C3) is strictly monotone. -/
theorem SatisfiesSessionTemporalConsistency.strictMono {d_min : ℤ} {n : ℕ}
    {τ : Fin (n + 1) → ℤ} (hd : 0 < d_min) (h : SatisfiesSessionTemporalConsistency d_min τ) :
    StrictMono τ :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦
    ((satisfiesSessionTemporalConsistency_iff ..).mp h i |>
      (satisfiesTemporalConsistency_iff ..).mpr).lt_of_pos hd

/-- Cumulative session duration lower bound from (C3): across $n$ checkpoints with minimum interval
$d_{\min}$, the total elapsed duration satisfies $\tau_n - \tau_0 \ge n \cdot d_{\min}$. -/
theorem SatisfiesSessionTemporalConsistency.total_duration_ge {d_min : ℤ} {n : ℕ}
    {τ : Fin (n + 1) → ℤ} (h : SatisfiesSessionTemporalConsistency d_min τ) :
    (n : ℤ) * d_min ≤ τ (Fin.last n) - τ 0 := by
  induction n with
  | zero => simp [Fin.last]
  | succ n ih =>
    have hprev := ih (τ := fun i ↦ τ i.castSucc)
      ((satisfiesSessionTemporalConsistency_iff ..).mpr fun i ↦ by
        simpa only [Fin.succ_castSucc] using
          (satisfiesSessionTemporalConsistency_iff ..).mp h i.castSucc)
    have hlast : d_min ≤ τ (Fin.last (n + 1)) - τ (Fin.castSucc (Fin.last n)) := by
      simpa only [Fin.succ_last] using (satisfiesSessionTemporalConsistency_iff ..).mp h
        (Fin.last n)
    simp only [Fin.castSucc_zero] at hprev; push_cast; linarith

/-! ### Constraint System (C4): Content Binding, Pedersen Commitments, and Full Circuit -/

/-- Generic content hash chain binding: $h_i = \mathsf{SHA256}(h_{i-1} \| \delta_i \| C)$. -/
def SatisfiesContentBinding {Digest Commit : Type*}
    (sha256 : Digest → Digest → Commit → Digest)
    (h_prev h_curr δ : Digest) (C_session : Commit) : Prop :=
  h_curr = sha256 h_prev δ C_session

/-- Definitional unfolding of `SatisfiesContentBinding`. -/
lemma satisfiesContentBinding_def {Digest Commit : Type*}
    (sha256 : Digest → Digest → Commit → Digest)
    (h_prev h_curr δ : Digest) (C_session : Commit) :
    SatisfiesContentBinding sha256 h_prev h_curr δ C_session =
      (h_curr = sha256 h_prev δ C_session) := by rfl

/-- Logical characterization of `SatisfiesContentBinding`. -/
@[simp]
theorem satisfiesContentBinding_iff {Digest Commit : Type*}
    (sha256 : Digest → Digest → Commit → Digest)
    (h_prev h_curr δ : Digest) (C_session : Commit) :
    SatisfiesContentBinding sha256 h_prev h_curr δ C_session ↔
      h_curr = sha256 h_prev δ C_session := by rfl

/-- Explicit SHA-256 collision extraction from distinct preimage triples sharing a checkpoint hash.
-/
theorem SatisfiesContentBinding.collision_of_ne {Digest Commit : Type*}
    {sha256 : Digest → Digest → Commit → Digest}
    {h_prev₁ h_prev₂ h_curr δ₁ δ₂ : Digest} {C₁ C₂ : Commit}
    (h₁ : SatisfiesContentBinding sha256 h_prev₁ h_curr δ₁ C₁)
    (h₂ : SatisfiesContentBinding sha256 h_prev₂ h_curr δ₂ C₂)
    (hne : (h_prev₁, δ₁, C₁) ≠ (h_prev₂, δ₂, C₂)) :
    (h_prev₁, δ₁, C₁) ≠ (h_prev₂, δ₂, C₂) ∧ sha256 h_prev₁ δ₁ C₁ = sha256 h_prev₂ δ₂ C₂ :=
  ⟨hne, ((satisfiesContentBinding_iff ..).mp h₁).symm.trans
    ((satisfiesContentBinding_iff ..).mp h₂)⟩

/-- Constraint (C4) wired to Pedersen session commitments:
$h_i = \mathsf{SHA256}(h_{i-1} \| \delta_i \| \mathsf{pedersenSessionCommitZMod}(g, h,
\mathsf{encode}(\mathbf{f}_i), \mathbf{r}_i))$. -/
def SatisfiesPedersenContentBinding {Digest G : Type*} [CommGroup G] {q m : ℕ}
    (sha256 : Digest → Digest → G → Digest) (g h : G)
    (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (h_prev h_curr δ : Digest) (features : Fin m → ℝ) (randomness : Fin m → ZMod q) : Prop :=
  SatisfiesContentBinding sha256 h_prev h_curr δ
    (pedersenSessionCommitZMod g h (encodeFeat features) randomness)

/-- Definitional unfolding of `SatisfiesPedersenContentBinding`. -/
lemma satisfiesPedersenContentBinding_def {Digest G : Type*} [CommGroup G] {q m : ℕ}
    (sha256 : Digest → Digest → G → Digest) (g h : G)
    (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (h_prev h_curr δ : Digest) (features : Fin m → ℝ) (randomness : Fin m → ZMod q) :
    SatisfiesPedersenContentBinding sha256 g h encodeFeat h_prev h_curr δ features randomness =
      SatisfiesContentBinding sha256 h_prev h_curr δ
        (pedersenSessionCommitZMod g h (encodeFeat features) randomness) := by rfl

/-- Logical characterization of `SatisfiesPedersenContentBinding`. -/
@[simp]
theorem satisfiesPedersenContentBinding_iff {Digest G : Type*} [CommGroup G] {q m : ℕ}
    (sha256 : Digest → Digest → G → Digest) (g h : G)
    (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (h_prev h_curr δ : Digest) (features : Fin m → ℝ) (randomness : Fin m → ZMod q) :
    SatisfiesPedersenContentBinding sha256 g h encodeFeat h_prev h_curr δ features randomness ↔
      h_curr = sha256 h_prev δ
        (pedersenSessionCommitZMod g h (encodeFeat features) randomness) := by rfl

/-- Binding reduction for (C4): if two witness openings sharing
$(h_{\mathrm{prev}}, h_{\mathrm{curr}}, \delta)$ have distinct aggregated Pedersen exponents
$(\sum_j \tilde f_j, \sum_j r_j)$, then either `sha256` collides on distinct session commitments
or `pedersenCommitZMod` collides and `extractDiscreteLog` recovers $\log_g h$. -/
theorem SatisfiesPedersenContentBinding.collision_or_dl_of_ne {Digest G : Type*} [CommGroup G]
    {q m : ℕ} [Fact (Nat.Prime q)] {sha256 : Digest → Digest → G → Digest} {g h : G}
    (hg : orderOf g = q) (hh : orderOf h = q)
    {encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q)}
    {h_prev h_curr δ : Digest} {f₁ f₂ : Fin m → ℝ} {r₁ r₂ : Fin m → ZMod q}
    (h₁ : SatisfiesPedersenContentBinding sha256 g h encodeFeat h_prev h_curr δ f₁ r₁)
    (h₂ : SatisfiesPedersenContentBinding sha256 g h encodeFeat h_prev h_curr δ f₂ r₂)
    (hne : (∑ j : Fin m, encodeFeat f₁ j, ∑ j : Fin m, r₁ j) ≠
      (∑ j : Fin m, encodeFeat f₂ j, ∑ j : Fin m, r₂ j)) :
    (pedersenSessionCommitZMod g h (encodeFeat f₁) r₁ ≠
        pedersenSessionCommitZMod g h (encodeFeat f₂) r₂ ∧
      sha256 h_prev δ (pedersenSessionCommitZMod g h (encodeFeat f₁) r₁) =
        sha256 h_prev δ (pedersenSessionCommitZMod g h (encodeFeat f₂) r₂)) ∨
    (pedersenCommitZMod g h (∑ j : Fin m, encodeFeat f₁ j) (∑ j : Fin m, r₁ j) =
        pedersenCommitZMod g h (∑ j : Fin m, encodeFeat f₂ j) (∑ j : Fin m, r₂ j) ∧
      g ^ (extractDiscreteLog (∑ j : Fin m, encodeFeat f₁ j) (∑ j : Fin m, r₁ j)
            (∑ j : Fin m, encodeFeat f₂ j) (∑ j : Fin m, r₂ j)).val = h) := by
  classical
  by_cases hC : pedersenSessionCommitZMod g h (encodeFeat f₁) r₁ =
      pedersenSessionCommitZMod g h (encodeFeat f₂) r₂
  · right
    have hcol : pedersenCommitZMod g h (∑ j : Fin m, encodeFeat f₁ j) (∑ j : Fin m, r₁ j) =
        pedersenCommitZMod g h (∑ j : Fin m, encodeFeat f₂ j) (∑ j : Fin m, r₂ j) := by
      rwa [pedersenSessionCommitZMod_eq_pedersenCommitZMod_sum hg hh,
        pedersenSessionCommitZMod_eq_pedersenCommitZMod_sum hg hh] at hC
    exact ⟨hcol, pow_extractDiscreteLog_eq_of_collision hg hh hne hcol⟩
  · left
    exact ⟨hC, ((satisfiesPedersenContentBinding_iff ..).mp h₁).symm.trans
      ((satisfiesPedersenContentBinding_iff ..).mp h₂)⟩

/-- Complete ZK-PoP arithmetic circuit relation $\mathcal{C}_{\mathsf{PoP}}(\mathbf{x}, \mathbf{w})$
combining Poseidon Merkle-wired (C1), behavioral range (C2), temporal consistency (C3), and
Pedersen-wired content binding (C4). The public input `CheckpointPublicInput.claimedDuration` is
carried as checkpoint metadata, while constraint (C3) directly enforces
$\tau_i - \tau_{i-1} \ge d_{\min}$ on the witness timestamps. -/
def SatisfiesZKPoPCircuit {Digest State G : Type*} [CommGroup G] {q m N : ℕ} [NeZero N]
    (merkleRoot : (Fin (N + 1) → State) → Digest) (swfStep : State → State)
    (poseidonSample : Digest → ℕ → ℕ) (sha256 : Digest → Digest → G → Digest)
    (g h : G) (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (k : ℕ) (d_min : ℤ) (kSigma : ℝ)
    (x : CheckpointPublicInput Digest m) (w : CheckpointWitness Digest State (ZMod q) m N) :
    Prop :=
  SatisfiesSWFMerkleChain merkleRoot swfStep poseidonSample x.swfChainRoot k w.swfStates ∧
    SatisfiesBehavioralRange x.popMean x.popStd w.features kSigma ∧
    SatisfiesTemporalConsistency d_min w.prevTimestamp w.currTimestamp ∧
    SatisfiesPedersenContentBinding sha256 g h encodeFeat x.prevCheckpointHash
      x.checkpointHash w.contentDiffHash w.features w.randomness

/-- Definitional unfolding of `SatisfiesZKPoPCircuit`. -/
lemma satisfiesZKPoPCircuit_def {Digest State G : Type*} [CommGroup G] {q m N : ℕ} [NeZero N]
    (merkleRoot : (Fin (N + 1) → State) → Digest) (swfStep : State → State)
    (poseidonSample : Digest → ℕ → ℕ) (sha256 : Digest → Digest → G → Digest)
    (g h : G) (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (k : ℕ) (d_min : ℤ) (kSigma : ℝ)
    (x : CheckpointPublicInput Digest m) (w : CheckpointWitness Digest State (ZMod q) m N) :
    SatisfiesZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h encodeFeat k d_min kSigma
        x w =
      (SatisfiesSWFMerkleChain merkleRoot swfStep poseidonSample x.swfChainRoot k w.swfStates ∧
        SatisfiesBehavioralRange x.popMean x.popStd w.features kSigma ∧
        SatisfiesTemporalConsistency d_min w.prevTimestamp w.currTimestamp ∧
        SatisfiesPedersenContentBinding sha256 g h encodeFeat x.prevCheckpointHash
          x.checkpointHash w.contentDiffHash w.features w.randomness) := by rfl

/-- Logical characterization of `SatisfiesZKPoPCircuit`. -/
@[simp]
theorem satisfiesZKPoPCircuit_iff {Digest State G : Type*} [CommGroup G] {q m N : ℕ} [NeZero N]
    (merkleRoot : (Fin (N + 1) → State) → Digest) (swfStep : State → State)
    (poseidonSample : Digest → ℕ → ℕ) (sha256 : Digest → Digest → G → Digest)
    (g h : G) (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (k : ℕ) (d_min : ℤ) (kSigma : ℝ)
    (x : CheckpointPublicInput Digest m) (w : CheckpointWitness Digest State (ZMod q) m N) :
    SatisfiesZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h encodeFeat k d_min kSigma
        x w ↔
      SatisfiesSWFMerkleChain merkleRoot swfStep poseidonSample x.swfChainRoot k w.swfStates ∧
        SatisfiesBehavioralRange x.popMean x.popStd w.features kSigma ∧
        SatisfiesTemporalConsistency d_min w.prevTimestamp w.currTimestamp ∧
        SatisfiesPedersenContentBinding sha256 g h encodeFeat x.prevCheckpointHash
          x.checkpointHash w.contentDiffHash w.features w.randomness := by rfl

/-! ### Circuit Size Analysis and Batch Verification -/

/-- R1CS constraint count for SWF Merkle verification ($k = 2$ samples). -/
def swfMerkleR1CS : ℕ := 12847
/-- R1CS constraint count for behavioral range proofs ($m = 12$ features). -/
def behavioralRangeR1CS : ℕ := 38412
/-- R1CS constraint count for temporal consistency verification. -/
def temporalConsistencyR1CS : ℕ := 847
/-- R1CS constraint count for content hash binding. -/
def contentBindingR1CS : ℕ := 25153
/-- Total R1CS constraint count for the basic ZK-PoP circuit ($k = 2$, $m = 12$). -/
def basicCircuitR1CS : ℕ := 77259
/-- Total R1CS constraint count for the full behavioral circuit ($m = 24$). -/
def fullBehavioralR1CS : ℕ := 115671
/-- Total R1CS constraint count for the extended SWF circuit ($k = 8$, $m = 24$). -/
def extendedSWFR1CS : ℕ := 154212
/-- Approximate R1CS constraint cost of a single Poseidon hash invocation. -/
def poseidonHashR1CS : ℕ := 250
/-- Approximate R1CS constraint cost of a single SHA-256 hash invocation. -/
def sha256HashR1CS : ℕ := 25000

/-- Sub-circuit constraint decomposition identity: the four basic sub-circuit counts sum to
`basicCircuitR1CS = 77259`, and `fullBehavioralR1CS = basicCircuitR1CS + behavioralRangeR1CS`. -/
theorem basicCircuitR1CS_decomposition :
    swfMerkleR1CS + behavioralRangeR1CS + temporalConsistencyR1CS + contentBindingR1CS =
        basicCircuitR1CS ∧
      basicCircuitR1CS + behavioralRangeR1CS = fullBehavioralR1CS ∧
      basicCircuitR1CS < fullBehavioralR1CS ∧
      fullBehavioralR1CS < extendedSWFR1CS := by decide

/-- A single Poseidon hash gadget requires $100\times$ fewer R1CS constraints than a SHA-256 gadget
($250$ vs. $25{,}000$). -/
theorem poseidon_vs_sha256_r1cs_ratio : 100 * poseidonHashR1CS = sha256HashR1CS := by decide

/-- Number of pairing operations required to verify $b$ Groth16 proofs individually: $3b$. -/
def naiveVerificationPairings (b : ℕ) : ℕ := 3 * b

/-- Number of pairing operations required to verify $b$ Groth16 proofs via randomized linear
combination batching: $3 + b$. -/
def batchVerificationPairings (b : ℕ) : ℕ := 3 + b

/-- Batch Groth16 verification strictly reduces pairing operations for every $b \ge 2$. -/
theorem batchVerificationPairings_lt_naive {b : ℕ} (hb : 2 ≤ b) :
    batchVerificationPairings b < naiveVerificationPairings b := by
  change 3 + b < 3 * b; omega

/-- At batch size $b = 10$, batch verification costs $13$ pairings versus $30$ naive pairings. -/
theorem batchVerificationPairings_ten :
    batchVerificationPairings 10 = 13 ∧ naiveVerificationPairings 10 = 30 := by decide

/-- At batch size $b = 10$, batch verification yields a pairing reduction factor
$30 / 13 \in (2.3, 2.31)$. -/
theorem batchVerificationPairings_ten_ratio :
    (23 / 10 : ℝ) < (naiveVerificationPairings 10 : ℝ) / (batchVerificationPairings 10 : ℝ) ∧
      (naiveVerificationPairings 10 : ℝ) / (batchVerificationPairings 10 : ℝ) < 231 / 100 := by
  rw [batchVerificationPairings_ten.2, batchVerificationPairings_ten.1]
  norm_num

/-! ### Concrete Soundness Reduction, Adaptive EER, and Retype Defense -/

/-- Verifier acceptance event: `verify (x ω) (proof ω) = true`. -/
def zkpopAcceptEvent {Ω Digest Proof : Type*} {m : ℕ}
    (verify : CheckpointPublicInput Digest m → Proof → Bool)
    (x : Ω → CheckpointPublicInput Digest m) (proof : Ω → Proof) : Set Ω :=
  {ω | verify (x ω) (proof ω) = true}

/-- Knowledge-extraction success event: the extracted witness satisfies `SatisfiesZKPoPCircuit`. -/
def zkpopExtractedEvent {Ω Digest State G : Type*} [CommGroup G] {q m N : ℕ} [NeZero N]
    (merkleRoot : (Fin (N + 1) → State) → Digest) (swfStep : State → State)
    (poseidonSample : Digest → ℕ → ℕ) (sha256 : Digest → Digest → G → Digest)
    (g h : G) (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (k : ℕ) (d_min : ℤ) (kSigma : ℝ)
    (x : Ω → CheckpointPublicInput Digest m)
    (extract : Ω → CheckpointWitness Digest State (ZMod q) m N) : Set Ω :=
  {ω | SatisfiesZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h encodeFeat
    k d_min kSigma (x ω) (extract ω)}

/-- Valid reference-claim event: the extracted behavioral features and timestamps satisfy (C2) and
(C3), the committed reference SWF states pass sampled SWF verification, and the extracted
Pedersen content preimage matches the committed reference preimage. -/
def zkpopValidReferenceEvent {Ω Digest State G : Type*} [CommGroup G] {q m N : ℕ} [NeZero N]
    (swfStep : State → State) (poseidonSample : Digest → ℕ → ℕ)
    (g h : G) (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (k : ℕ) (d_min : ℤ) (kSigma : ℝ)
    (x : Ω → CheckpointPublicInput Digest m)
    (extract : Ω → CheckpointWitness Digest State (ZMod q) m N)
    (refStates : Ω → Fin (N + 1) → State)
    (refPrev refDiff : Ω → Digest) (refCommit : Ω → G) : Set Ω :=
  {ω | SatisfiesBehavioralRange (x ω).popMean (x ω).popStd (extract ω).features kSigma ∧
    SatisfiesTemporalConsistency d_min (extract ω).prevTimestamp (extract ω).currTimestamp ∧
    SatisfiesSWFSampledChain swfStep poseidonSample (x ω).swfChainRoot k (refStates ω) ∧
    ((x ω).prevCheckpointHash, (extract ω).contentDiffHash,
      pedersenSessionCommitZMod g h (encodeFeat (extract ω).features) (extract ω).randomness) =
      (refPrev ω, refDiff ω, refCommit ω)}

/-- Poseidon Merkle-tree collision event between the extracted SWF states and reference states. -/
def zkpopPoseidonCollisionEvent {Ω Digest State Rand : Type*} {m N : ℕ}
    (merkleRoot : (Fin (N + 1) → State) → Digest)
    (extract : Ω → CheckpointWitness Digest State Rand m N)
    (refStates : Ω → Fin (N + 1) → State) : Set Ω :=
  {ω | (extract ω).swfStates ≠ refStates ω ∧
    merkleRoot (extract ω).swfStates = merkleRoot (refStates ω)}

/-- SHA-256 content-binding collision event between the extracted Pedersen preimage and the
committed reference preimage. -/
def zkpopSHA256CollisionEvent {Ω Digest State G : Type*} [CommGroup G] {q m N : ℕ}
    (sha256 : Digest → Digest → G → Digest) (g h : G)
    (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (x : Ω → CheckpointPublicInput Digest m)
    (extract : Ω → CheckpointWitness Digest State (ZMod q) m N)
    (refPrev refDiff : Ω → Digest) (refCommit : Ω → G) : Set Ω :=
  {ω | ((x ω).prevCheckpointHash, (extract ω).contentDiffHash,
        pedersenSessionCommitZMod g h (encodeFeat (extract ω).features) (extract ω).randomness) ≠
      (refPrev ω, refDiff ω, refCommit ω) ∧
    sha256 (x ω).prevCheckpointHash (extract ω).contentDiffHash
        (pedersenSessionCommitZMod g h (encodeFeat (extract ω).features) (extract ω).randomness) =
      sha256 (refPrev ω) (refDiff ω) (refCommit ω)}

/-- **Concrete Soundness Event Reduction**: whenever the verifier accepts a proof for a public
input whose reference SWF root and checkpoint hash are committed by `refStates` and
`(refPrev, refDiff, refCommit)`, any failure of `zkpopValidReferenceEvent` implies either Groth16
knowledge-extraction failure, a Poseidon Merkle collision, or a SHA-256 content-binding collision.
-/
theorem zkpop_forgery_subset_reduction {Ω Digest State G Proof : Type*} [CommGroup G]
    {q m N : ℕ} [NeZero N]
    (merkleRoot : (Fin (N + 1) → State) → Digest) (swfStep : State → State)
    (poseidonSample : Digest → ℕ → ℕ) (sha256 : Digest → Digest → G → Digest)
    (g h : G) (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (k : ℕ) (d_min : ℤ) (kSigma : ℝ)
    (verify : CheckpointPublicInput Digest m → Proof → Bool)
    (x : Ω → CheckpointPublicInput Digest m) (proof : Ω → Proof)
    (extract : Ω → CheckpointWitness Digest State (ZMod q) m N)
    (refStates : Ω → Fin (N + 1) → State)
    (refPrev refDiff : Ω → Digest) (refCommit : Ω → G)
    (hrefRoot : ∀ ω, merkleRoot (refStates ω) = (x ω).swfChainRoot)
    (hrefHash : ∀ ω, sha256 (refPrev ω) (refDiff ω) (refCommit ω) = (x ω).checkpointHash) :
    zkpopAcceptEvent verify x proof ∩
        (zkpopValidReferenceEvent swfStep poseidonSample g h encodeFeat k d_min kSigma
          x extract refStates refPrev refDiff refCommit)ᶜ ⊆
      (zkpopAcceptEvent verify x proof ∩
          (zkpopExtractedEvent merkleRoot swfStep poseidonSample sha256 g h encodeFeat
            k d_min kSigma x extract)ᶜ) ∪
        zkpopPoseidonCollisionEvent merkleRoot extract refStates ∪
        zkpopSHA256CollisionEvent sha256 g h encodeFeat x extract refPrev refDiff refCommit := by
  classical
  intro ω ⟨hacc, hnotval⟩
  by_cases hext : ω ∈ zkpopExtractedEvent merkleRoot swfStep poseidonSample sha256 g h encodeFeat
      k d_min kSigma x extract
  · rcases (satisfiesZKPoPCircuit_iff ..).mp hext with ⟨hc1, hc2, hc3, hc4⟩
    rcases (satisfiesSWFMerkleChain_iff ..).mp hc1 with ⟨hroot_ext, hchain_ext⟩
    by_cases hst : (extract ω).swfStates = refStates ω
    · have hchain_ref :
          SatisfiesSWFSampledChain swfStep poseidonSample (x ω).swfChainRoot k (refStates ω) :=
        hst ▸ hchain_ext
      by_cases hpre : ((x ω).prevCheckpointHash, (extract ω).contentDiffHash,
            pedersenSessionCommitZMod g h (encodeFeat (extract ω).features)
              (extract ω).randomness) = (refPrev ω, refDiff ω, refCommit ω)
      · exact absurd ⟨hc2, hc3, hchain_ref, hpre⟩ hnotval
      · exact Or.inr ⟨hpre, ((satisfiesPedersenContentBinding_iff ..).mp hc4).symm.trans
          (hrefHash ω).symm⟩
    · exact Or.inl (Or.inr ⟨hst, hroot_ext.trans (hrefRoot ω).symm⟩)
  · exact Or.inl (Or.inl ⟨hacc, hext⟩)

/-- **Concrete Soundness Probability Bound**: on any finite measure space $(\Omega, P)$, the
probability of an accepted forgery violating `zkpopValidReferenceEvent` is bounded by the sum of
the Groth16 extraction-failure probability, the Poseidon Merkle collision probability, and the
SHA-256 collision probability. -/
theorem zkpop_soundness_measureReal_bound {Ω Digest State G Proof : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] [CommGroup G] {q m N : ℕ} [NeZero N]
    (merkleRoot : (Fin (N + 1) → State) → Digest) (swfStep : State → State)
    (poseidonSample : Digest → ℕ → ℕ) (sha256 : Digest → Digest → G → Digest)
    (g h : G) (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (k : ℕ) (d_min : ℤ) (kSigma : ℝ)
    (verify : CheckpointPublicInput Digest m → Proof → Bool)
    (x : Ω → CheckpointPublicInput Digest m) (proof : Ω → Proof)
    (extract : Ω → CheckpointWitness Digest State (ZMod q) m N)
    (refStates : Ω → Fin (N + 1) → State)
    (refPrev refDiff : Ω → Digest) (refCommit : Ω → G)
    (hrefRoot : ∀ ω, merkleRoot (refStates ω) = (x ω).swfChainRoot)
    (hrefHash : ∀ ω, sha256 (refPrev ω) (refDiff ω) (refCommit ω) = (x ω).checkpointHash) :
    P.real (zkpopAcceptEvent verify x proof ∩
        (zkpopValidReferenceEvent swfStep poseidonSample g h encodeFeat k d_min kSigma
          x extract refStates refPrev refDiff refCommit)ᶜ) ≤
      P.real (zkpopAcceptEvent verify x proof ∩
          (zkpopExtractedEvent merkleRoot swfStep poseidonSample sha256 g h encodeFeat
            k d_min kSigma x extract)ᶜ) +
        P.real (zkpopPoseidonCollisionEvent merkleRoot extract refStates) +
        P.real (zkpopSHA256CollisionEvent sha256 g h encodeFeat x extract refPrev refDiff
          refCommit) := by
  have hsub := zkpop_forgery_subset_reduction merkleRoot swfStep poseidonSample sha256 g h
    encodeFeat k d_min kSigma verify x proof extract refStates refPrev refDiff refCommit
    hrefRoot hrefHash
  have h1 := measureReal_mono (μ := P) hsub
  have h2 := measureReal_union_le (μ := P)
    ((zkpopAcceptEvent verify x proof ∩
        (zkpopExtractedEvent merkleRoot swfStep poseidonSample sha256 g h encodeFeat
          k d_min kSigma x extract)ᶜ) ∪
      zkpopPoseidonCollisionEvent merkleRoot extract refStates)
    (zkpopSHA256CollisionEvent sha256 g h encodeFeat x extract refPrev refDiff refCommit)
  have h3 := measureReal_union_le (μ := P)
    (zkpopAcceptEvent verify x proof ∩
      (zkpopExtractedEvent merkleRoot swfStep poseidonSample sha256 g h encodeFeat
        k d_min kSigma x extract)ᶜ)
    (zkpopPoseidonCollisionEvent merkleRoot extract refStates)
  linarith

/-- **Asymptotic Computational Soundness (Sum Bound)**: if the adversary's cheating probability
$\mathsf{cheatProb}(\lambda) \ge 0$ is bounded at every security parameter $\lambda$ by the sum of
three negligible error functions $\varepsilon_{\mathsf{Groth16}}(\lambda) +
\varepsilon_{\mathsf{Poseidon}}(\lambda) + \varepsilon_{\mathsf{SHA256}}(\lambda)$, then
$\mathsf{cheatProb}$ is negligible in $\lambda$. -/
theorem zkpop_computational_soundness
    {cheatProb ε_groth16 ε_poseidon ε_sha256 : ℕ → ℝ}
    (hnonneg : ∀ lam : ℕ, 0 ≤ cheatProb lam)
    (hbound : ∀ lam : ℕ, cheatProb lam ≤ ε_groth16 lam + ε_poseidon lam + ε_sha256 lam)
    (hgroth : IsNegligible ε_groth16) (hposeidon : IsNegligible ε_poseidon)
    (hsha : IsNegligible ε_sha256) :
    IsNegligible cheatProb := by
  refine ((hgroth.add hposeidon).add hsha).mono ⟨0, fun lam _ ↦ ?_⟩
  rw [abs_of_nonneg (hnonneg lam)]
  exact (hbound lam).trans (le_abs_self _)

/-- **Asymptotic Computational Soundness on a Security-Parameter Game Family**: if Groth16
knowledge-extraction failure, Poseidon Merkle collisions, and SHA-256 content-binding collisions
each occur with negligible probability in $\lambda$, then the accepted-forgery probability is
negligible in $\lambda$. -/
theorem zkpop_computational_soundness_of_game
    {Ω Digest State G Proof : ℕ → Type*} [∀ lam, MeasurableSpace (Ω lam)]
    (P : ∀ lam, Measure (Ω lam)) [∀ lam, IsFiniteMeasure (P lam)] [∀ lam, CommGroup (G lam)]
    {q m N : ℕ → ℕ} [∀ lam, NeZero (N lam)]
    (merkleRoot : ∀ lam, (Fin (N lam + 1) → State lam) → Digest lam)
    (swfStep : ∀ lam, State lam → State lam)
    (poseidonSample : ∀ lam, Digest lam → ℕ → ℕ)
    (sha256 : ∀ lam, Digest lam → Digest lam → G lam → Digest lam)
    (g h : ∀ lam, G lam)
    (encodeFeat : ∀ lam, (Fin (m lam) → ℝ) → (Fin (m lam) → ZMod (q lam)))
    (k : ℕ → ℕ) (d_min : ℕ → ℤ) (kSigma : ℕ → ℝ)
    (verify : ∀ lam, CheckpointPublicInput (Digest lam) (m lam) → Proof lam → Bool)
    (x : ∀ lam, Ω lam → CheckpointPublicInput (Digest lam) (m lam))
    (proof : ∀ lam, Ω lam → Proof lam)
    (extract : ∀ lam, Ω lam → CheckpointWitness (Digest lam) (State lam) (ZMod (q lam))
      (m lam) (N lam))
    (refStates : ∀ lam, Ω lam → Fin (N lam + 1) → State lam)
    (refPrev refDiff : ∀ lam, Ω lam → Digest lam) (refCommit : ∀ lam, Ω lam → G lam)
    (hrefRoot : ∀ lam ω, merkleRoot lam (refStates lam ω) = (x lam ω).swfChainRoot)
    (hrefHash : ∀ lam ω,
      sha256 lam (refPrev lam ω) (refDiff lam ω) (refCommit lam ω) = (x lam ω).checkpointHash)
    (hgroth : IsNegligible fun lam ↦ (P lam).real
      (zkpopAcceptEvent (verify lam) (x lam) (proof lam) ∩
        (zkpopExtractedEvent (merkleRoot lam) (swfStep lam) (poseidonSample lam) (sha256 lam)
          (g lam) (h lam) (encodeFeat lam) (k lam) (d_min lam) (kSigma lam)
          (x lam) (extract lam))ᶜ))
    (hposeidon : IsNegligible fun lam ↦ (P lam).real
      (zkpopPoseidonCollisionEvent (merkleRoot lam) (extract lam) (refStates lam)))
    (hsha : IsNegligible fun lam ↦ (P lam).real
      (zkpopSHA256CollisionEvent (sha256 lam) (g lam) (h lam) (encodeFeat lam)
        (x lam) (extract lam) (refPrev lam) (refDiff lam) (refCommit lam))) :
    IsNegligible fun lam ↦ (P lam).real
      (zkpopAcceptEvent (verify lam) (x lam) (proof lam) ∩
        (zkpopValidReferenceEvent (swfStep lam) (poseidonSample lam) (g lam) (h lam)
          (encodeFeat lam) (k lam) (d_min lam) (kSigma lam) (x lam) (extract lam)
          (refStates lam) (refPrev lam) (refDiff lam) (refCommit lam))ᶜ) :=
  zkpop_computational_soundness (fun _ ↦ measureReal_nonneg)
    (fun lam ↦ zkpop_soundness_measureReal_bound (P lam) (merkleRoot lam) (swfStep lam)
      (poseidonSample lam) (sha256 lam) (g lam) (h lam) (encodeFeat lam) (k lam) (d_min lam)
      (kSigma lam) (verify lam) (x lam) (proof lam) (extract lam) (refStates lam)
      (refPrev lam) (refDiff lam) (refCommit lam) (hrefRoot lam) (hrefHash lam))
    hgroth hposeidon hsha

/-- Pedersen discrete-logarithm extraction event: the extracted witness has distinct aggregated
Pedersen exponents from the committed reference witness and `extractDiscreteLog` recovers
$\log_g h$. -/
def zkpopPedersenDLEvent {Ω Digest State G : Type*} [CommGroup G] {q m N : ℕ}
    (g h : G) (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (extract : Ω → CheckpointWitness Digest State (ZMod q) m N)
    (refFeatures : Ω → Fin m → ℝ) (refRand : Ω → Fin m → ZMod q) : Set Ω :=
  {ω | (∑ j : Fin m, encodeFeat (extract ω).features j, ∑ j : Fin m, (extract ω).randomness j) ≠
      (∑ j : Fin m, encodeFeat (refFeatures ω) j, ∑ j : Fin m, refRand ω j) ∧
    g ^ (extractDiscreteLog (∑ j : Fin m, encodeFeat (extract ω).features j)
          (∑ j : Fin m, (extract ω).randomness j)
          (∑ j : Fin m, encodeFeat (refFeatures ω) j)
          (∑ j : Fin m, refRand ω j)).val = h}

/-- Valid reference-claim event strengthened with aggregated Pedersen exponent binding: in addition
to `zkpopValidReferenceEvent`, the extracted aggregated feature and randomness sums match the
committed reference sums. -/
def zkpopValidReferenceEventWithDL {Ω Digest State G : Type*} [CommGroup G] {q m N : ℕ} [NeZero N]
    (swfStep : State → State) (poseidonSample : Digest → ℕ → ℕ)
    (g h : G) (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (k : ℕ) (d_min : ℤ) (kSigma : ℝ)
    (x : Ω → CheckpointPublicInput Digest m)
    (extract : Ω → CheckpointWitness Digest State (ZMod q) m N)
    (refStates : Ω → Fin (N + 1) → State)
    (refPrev refDiff : Ω → Digest) (refCommit : Ω → G)
    (refFeatures : Ω → Fin m → ℝ) (refRand : Ω → Fin m → ZMod q) : Set Ω :=
  {ω | ω ∈ zkpopValidReferenceEvent swfStep poseidonSample g h encodeFeat k d_min kSigma
      x extract refStates refPrev refDiff refCommit ∧
    (∑ j : Fin m, encodeFeat (extract ω).features j, ∑ j : Fin m, (extract ω).randomness j) =
      (∑ j : Fin m, encodeFeat (refFeatures ω) j, ∑ j : Fin m, refRand ω j)}

/-- **Concrete Soundness Event Reduction with Pedersen Discrete-Log Extraction**: extending
`zkpop_forgery_subset_reduction`, any accepted forgery violating `zkpopValidReferenceEventWithDL`
yields either Groth16 extraction failure, a Poseidon Merkle collision, a SHA-256 collision, or
an explicit discrete logarithm $\log_g h$ via
`SatisfiesPedersenContentBinding.collision_or_dl_of_ne`. -/
theorem zkpop_forgery_subset_reduction_with_dl {Ω Digest State G Proof : Type*} [CommGroup G]
    {q m N : ℕ} [Fact (Nat.Prime q)] [NeZero N]
    (merkleRoot : (Fin (N + 1) → State) → Digest) (swfStep : State → State)
    (poseidonSample : Digest → ℕ → ℕ) (sha256 : Digest → Digest → G → Digest)
    {g h : G} (hg : orderOf g = q) (hh : orderOf h = q)
    (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (k : ℕ) (d_min : ℤ) (kSigma : ℝ)
    (verify : CheckpointPublicInput Digest m → Proof → Bool)
    (x : Ω → CheckpointPublicInput Digest m) (proof : Ω → Proof)
    (extract : Ω → CheckpointWitness Digest State (ZMod q) m N)
    (refStates : Ω → Fin (N + 1) → State)
    (refPrev refDiff : Ω → Digest) (refCommit : Ω → G)
    (refFeatures : Ω → Fin m → ℝ) (refRand : Ω → Fin m → ZMod q)
    (hrefRoot : ∀ ω, merkleRoot (refStates ω) = (x ω).swfChainRoot)
    (hrefCommit : ∀ ω,
      refCommit ω = pedersenSessionCommitZMod g h (encodeFeat (refFeatures ω)) (refRand ω))
    (hrefHash : ∀ ω, sha256 (refPrev ω) (refDiff ω) (refCommit ω) = (x ω).checkpointHash) :
    zkpopAcceptEvent verify x proof ∩
        (zkpopValidReferenceEventWithDL swfStep poseidonSample g h encodeFeat k d_min kSigma
          x extract refStates refPrev refDiff refCommit refFeatures refRand)ᶜ ⊆
      (zkpopAcceptEvent verify x proof ∩
          (zkpopExtractedEvent merkleRoot swfStep poseidonSample sha256 g h encodeFeat
            k d_min kSigma x extract)ᶜ) ∪
        zkpopPoseidonCollisionEvent merkleRoot extract refStates ∪
        zkpopSHA256CollisionEvent sha256 g h encodeFeat x extract refPrev refDiff refCommit ∪
        zkpopPedersenDLEvent g h encodeFeat extract refFeatures refRand := by
  classical
  intro ω ⟨hacc, hnotval⟩
  by_cases hext : ω ∈ zkpopExtractedEvent merkleRoot swfStep poseidonSample sha256 g h encodeFeat
      k d_min kSigma x extract
  · rcases (satisfiesZKPoPCircuit_iff ..).mp hext with ⟨hc1, hc2, hc3, hc4⟩
    rcases (satisfiesSWFMerkleChain_iff ..).mp hc1 with ⟨hroot_ext, hchain_ext⟩
    by_cases hst : (extract ω).swfStates = refStates ω
    · have hchain_ref :
          SatisfiesSWFSampledChain swfStep poseidonSample (x ω).swfChainRoot k (refStates ω) :=
        hst ▸ hchain_ext
      by_cases hpd : (x ω).prevCheckpointHash = refPrev ω ∧
          (extract ω).contentDiffHash = refDiff ω
      · rcases hpd with ⟨hprev_eq, hdiff_eq⟩
        have href_cb : SatisfiesPedersenContentBinding sha256 g h encodeFeat
            (x ω).prevCheckpointHash (x ω).checkpointHash (extract ω).contentDiffHash
            (refFeatures ω) (refRand ω) := by
          rw [satisfiesPedersenContentBinding_iff, hprev_eq, hdiff_eq, ← hrefCommit ω]
          exact (hrefHash ω).symm
        by_cases hagg :
            (∑ j : Fin m, encodeFeat (extract ω).features j,
                ∑ j : Fin m, (extract ω).randomness j) =
              (∑ j : Fin m, encodeFeat (refFeatures ω) j, ∑ j : Fin m, refRand ω j)
        · rcases Prod.mk.inj hagg with ⟨hagg₁, hagg₂⟩
          have hcomm_eq :
              pedersenSessionCommitZMod g h (encodeFeat (extract ω).features)
                (extract ω).randomness = refCommit ω := by
            rw [hrefCommit ω, pedersenSessionCommitZMod_eq_pedersenCommitZMod_sum hg hh,
              pedersenSessionCommitZMod_eq_pedersenCommitZMod_sum hg hh, hagg₁, hagg₂]
          have hpre : ((x ω).prevCheckpointHash, (extract ω).contentDiffHash,
              pedersenSessionCommitZMod g h (encodeFeat (extract ω).features)
                (extract ω).randomness) = (refPrev ω, refDiff ω, refCommit ω) :=
            Prod.ext hprev_eq (Prod.ext hdiff_eq hcomm_eq)
          exact absurd ⟨⟨hc2, hc3, hchain_ref, hpre⟩, hagg⟩ hnotval
        · rcases SatisfiesPedersenContentBinding.collision_or_dl_of_ne hg hh hc4 href_cb hagg
            with ⟨hCne, _⟩ | ⟨_, hdl⟩
          · refine Or.inl (Or.inr ⟨fun hpre ↦ hCne ?_,
              ((satisfiesPedersenContentBinding_iff ..).mp hc4).symm.trans (hrefHash ω).symm⟩)
            have hCeq : pedersenSessionCommitZMod g h (encodeFeat (extract ω).features)
                (extract ω).randomness = refCommit ω := congr_arg (fun t ↦ t.2.2) hpre
            exact hCeq.trans (hrefCommit ω)
          · exact Or.inr ⟨hagg, hdl⟩
      · refine Or.inl (Or.inr ⟨fun hpre ↦ hpd ⟨congr_arg Prod.fst hpre,
            congr_arg (fun t ↦ t.2.1) hpre⟩,
          ((satisfiesPedersenContentBinding_iff ..).mp hc4).symm.trans (hrefHash ω).symm⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨hst, hroot_ext.trans (hrefRoot ω).symm⟩))
  · exact Or.inl (Or.inl (Or.inl ⟨hacc, hext⟩))

/-- **Concrete Soundness Probability Bound with Pedersen DL**: on any finite measure space
$(\Omega, P)$, the probability of an accepted forgery violating `zkpopValidReferenceEventWithDL`
is bounded by the sum of the Groth16 extraction-failure, Poseidon collision, SHA-256 collision,
and Pedersen discrete-log extraction probabilities. -/
theorem zkpop_soundness_measureReal_bound_with_dl {Ω Digest State G Proof : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] [CommGroup G]
    {q m N : ℕ} [Fact (Nat.Prime q)] [NeZero N]
    (merkleRoot : (Fin (N + 1) → State) → Digest) (swfStep : State → State)
    (poseidonSample : Digest → ℕ → ℕ) (sha256 : Digest → Digest → G → Digest)
    {g h : G} (hg : orderOf g = q) (hh : orderOf h = q)
    (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (k : ℕ) (d_min : ℤ) (kSigma : ℝ)
    (verify : CheckpointPublicInput Digest m → Proof → Bool)
    (x : Ω → CheckpointPublicInput Digest m) (proof : Ω → Proof)
    (extract : Ω → CheckpointWitness Digest State (ZMod q) m N)
    (refStates : Ω → Fin (N + 1) → State)
    (refPrev refDiff : Ω → Digest) (refCommit : Ω → G)
    (refFeatures : Ω → Fin m → ℝ) (refRand : Ω → Fin m → ZMod q)
    (hrefRoot : ∀ ω, merkleRoot (refStates ω) = (x ω).swfChainRoot)
    (hrefCommit : ∀ ω,
      refCommit ω = pedersenSessionCommitZMod g h (encodeFeat (refFeatures ω)) (refRand ω))
    (hrefHash : ∀ ω, sha256 (refPrev ω) (refDiff ω) (refCommit ω) = (x ω).checkpointHash) :
    P.real (zkpopAcceptEvent verify x proof ∩
        (zkpopValidReferenceEventWithDL swfStep poseidonSample g h encodeFeat k d_min kSigma
          x extract refStates refPrev refDiff refCommit refFeatures refRand)ᶜ) ≤
      P.real (zkpopAcceptEvent verify x proof ∩
          (zkpopExtractedEvent merkleRoot swfStep poseidonSample sha256 g h encodeFeat
            k d_min kSigma x extract)ᶜ) +
        P.real (zkpopPoseidonCollisionEvent merkleRoot extract refStates) +
        P.real (zkpopSHA256CollisionEvent sha256 g h encodeFeat x extract refPrev refDiff
          refCommit) +
        P.real (zkpopPedersenDLEvent g h encodeFeat extract refFeatures refRand) := by
  have hsub := zkpop_forgery_subset_reduction_with_dl merkleRoot swfStep poseidonSample sha256
    hg hh encodeFeat k d_min kSigma verify x proof extract refStates refPrev refDiff refCommit
    refFeatures refRand hrefRoot hrefCommit hrefHash
  have h1 := measureReal_mono (μ := P) hsub
  have h2 := measureReal_union_le (μ := P)
    (((zkpopAcceptEvent verify x proof ∩
        (zkpopExtractedEvent merkleRoot swfStep poseidonSample sha256 g h encodeFeat
          k d_min kSigma x extract)ᶜ) ∪
      zkpopPoseidonCollisionEvent merkleRoot extract refStates) ∪
      zkpopSHA256CollisionEvent sha256 g h encodeFeat x extract refPrev refDiff refCommit)
    (zkpopPedersenDLEvent g h encodeFeat extract refFeatures refRand)
  have h3 := measureReal_union_le (μ := P)
    ((zkpopAcceptEvent verify x proof ∩
        (zkpopExtractedEvent merkleRoot swfStep poseidonSample sha256 g h encodeFeat
          k d_min kSigma x extract)ᶜ) ∪
      zkpopPoseidonCollisionEvent merkleRoot extract refStates)
    (zkpopSHA256CollisionEvent sha256 g h encodeFeat x extract refPrev refDiff refCommit)
  have h4 := measureReal_union_le (μ := P)
    (zkpopAcceptEvent verify x proof ∩
      (zkpopExtractedEvent merkleRoot swfStep poseidonSample sha256 g h encodeFeat
        k d_min kSigma x extract)ᶜ)
    (zkpopPoseidonCollisionEvent merkleRoot extract refStates)
  linarith

/-- **Asymptotic Computational Soundness on a Security-Parameter Game Family with Pedersen DL**:
if Groth16 extraction failure, Poseidon collisions, SHA-256 collisions, and Pedersen discrete-log
extraction each occur with negligible probability in $\lambda$, then the probability of an
accepted forgery violating `zkpopValidReferenceEventWithDL` is negligible in $\lambda$. -/
theorem zkpop_computational_soundness_of_game_with_dl
    {Ω Digest State G Proof : ℕ → Type*} [∀ lam, MeasurableSpace (Ω lam)]
    (P : ∀ lam, Measure (Ω lam)) [∀ lam, IsFiniteMeasure (P lam)] [∀ lam, CommGroup (G lam)]
    {q m N : ℕ → ℕ} [∀ lam, Fact (Nat.Prime (q lam))] [∀ lam, NeZero (N lam)]
    (merkleRoot : ∀ lam, (Fin (N lam + 1) → State lam) → Digest lam)
    (swfStep : ∀ lam, State lam → State lam)
    (poseidonSample : ∀ lam, Digest lam → ℕ → ℕ)
    (sha256 : ∀ lam, Digest lam → Digest lam → G lam → Digest lam)
    (g h : ∀ lam, G lam)
    (hg : ∀ lam, orderOf (g lam) = q lam) (hh : ∀ lam, orderOf (h lam) = q lam)
    (encodeFeat : ∀ lam, (Fin (m lam) → ℝ) → (Fin (m lam) → ZMod (q lam)))
    (k : ℕ → ℕ) (d_min : ℕ → ℤ) (kSigma : ℕ → ℝ)
    (verify : ∀ lam, CheckpointPublicInput (Digest lam) (m lam) → Proof lam → Bool)
    (x : ∀ lam, Ω lam → CheckpointPublicInput (Digest lam) (m lam))
    (proof : ∀ lam, Ω lam → Proof lam)
    (extract : ∀ lam, Ω lam → CheckpointWitness (Digest lam) (State lam) (ZMod (q lam))
      (m lam) (N lam))
    (refStates : ∀ lam, Ω lam → Fin (N lam + 1) → State lam)
    (refPrev refDiff : ∀ lam, Ω lam → Digest lam) (refCommit : ∀ lam, Ω lam → G lam)
    (refFeatures : ∀ lam, Ω lam → Fin (m lam) → ℝ)
    (refRand : ∀ lam, Ω lam → Fin (m lam) → ZMod (q lam))
    (hrefRoot : ∀ lam ω, merkleRoot lam (refStates lam ω) = (x lam ω).swfChainRoot)
    (hrefCommit : ∀ lam ω,
      refCommit lam ω = pedersenSessionCommitZMod (g lam) (h lam)
        (encodeFeat lam (refFeatures lam ω)) (refRand lam ω))
    (hrefHash : ∀ lam ω,
      sha256 lam (refPrev lam ω) (refDiff lam ω) (refCommit lam ω) = (x lam ω).checkpointHash)
    (hgroth : IsNegligible fun lam ↦ (P lam).real
      (zkpopAcceptEvent (verify lam) (x lam) (proof lam) ∩
        (zkpopExtractedEvent (merkleRoot lam) (swfStep lam) (poseidonSample lam) (sha256 lam)
          (g lam) (h lam) (encodeFeat lam) (k lam) (d_min lam) (kSigma lam)
          (x lam) (extract lam))ᶜ))
    (hposeidon : IsNegligible fun lam ↦ (P lam).real
      (zkpopPoseidonCollisionEvent (merkleRoot lam) (extract lam) (refStates lam)))
    (hsha : IsNegligible fun lam ↦ (P lam).real
      (zkpopSHA256CollisionEvent (sha256 lam) (g lam) (h lam) (encodeFeat lam)
        (x lam) (extract lam) (refPrev lam) (refDiff lam) (refCommit lam)))
    (hdl : IsNegligible fun lam ↦ (P lam).real
      (zkpopPedersenDLEvent (g lam) (h lam) (encodeFeat lam) (extract lam)
        (refFeatures lam) (refRand lam))) :
    IsNegligible fun lam ↦ (P lam).real
      (zkpopAcceptEvent (verify lam) (x lam) (proof lam) ∩
        (zkpopValidReferenceEventWithDL (swfStep lam) (poseidonSample lam) (g lam) (h lam)
          (encodeFeat lam) (k lam) (d_min lam) (kSigma lam) (x lam) (extract lam)
          (refStates lam) (refPrev lam) (refDiff lam) (refCommit lam)
          (refFeatures lam) (refRand lam))ᶜ) := by
  refine (((hgroth.add hposeidon).add hsha).add hdl).mono ⟨0, fun lam _ ↦ ?_⟩
  rw [abs_of_nonneg measureReal_nonneg]
  exact (zkpop_soundness_measureReal_bound_with_dl (P lam) (merkleRoot lam) (swfStep lam)
    (poseidonSample lam) (sha256 lam) (hg lam) (hh lam) (encodeFeat lam) (k lam) (d_min lam)
    (kSigma lam) (verify lam) (x lam) (proof lam) (extract lam) (refStates lam)
    (refPrev lam) (refDiff lam) (refCommit lam) (refFeatures lam) (refRand lam)
    (hrefRoot lam) (hrefCommit lam) (hrefHash lam)).trans (le_abs_self _)

/-- Marginal false acceptance bound over $n = 120$ checkpoints at $\alpha = 0.058$ per checkpoint:
$0 < 0.058^{120} < 10^{-120}$. -/
theorem marginal_false_accept_120_lt_120 :
    0 < (58 / 1000 : ℝ) ^ 120 ∧ (58 / 1000 : ℝ) ^ 120 < (10 : ℝ) ^ (-120 : ℤ) :=
  ⟨false_accept_120_lt.1, false_accept_120_lt.2.trans (by norm_num)⟩

/-- Sharp two-sided bounds on white-box adaptive EER compounding $0.329^{120}$ over $n = 120$
checkpoints: $10^{-58} < 0.329^{120} < 1.16 \times 10^{-58}$. -/
theorem adaptive_eer_120_bounds :
    (10 : ℝ) ^ (-58 : ℤ) < (329 / 1000 : ℝ) ^ 120 ∧
      (329 / 1000 : ℝ) ^ 120 < (116 / 100 : ℝ) * (10 : ℝ) ^ (-58 : ℤ) := by norm_num

/-- White-box adaptive EER compounding over $n = 120$ checkpoints satisfies
$0 < 0.329^{120} < 10^{-57}$. -/
theorem adaptive_eer_120_lt_neg_57 :
    0 < (329 / 1000 : ℝ) ^ 120 ∧ (329 / 1000 : ℝ) ^ 120 < (10 : ℝ) ^ (-57 : ℤ) := by norm_num

/-- Conservative autocorrelation-adjusted white-box adaptive EER bound over $n_{\mathrm{eff}} = 96$
effective checkpoints: $0 < 0.329^{96} < 10^{-46}$. -/
theorem adaptive_eer_96_lt :
    0 < (329 / 1000 : ℝ) ^ 96 ∧ (329 / 1000 : ℝ) ^ 96 < (10 : ℝ) ^ (-46 : ℤ) := by norm_num

/-- Post-verification retype-attack defense predicate: edit-delta Shannon entropy $H(\delta_i)$
exceeds the revision calibration threshold $\tau_\delta$. -/
def PassesRetypeDefense (τ_δ deltaEntropy : ℝ) : Prop := τ_δ < deltaEntropy

/-- Definitional unfolding of `PassesRetypeDefense`. -/
lemma passesRetypeDefense_def (τ_δ deltaEntropy : ℝ) :
    PassesRetypeDefense τ_δ deltaEntropy = (τ_δ < deltaEntropy) := by rfl

/-- Logical characterization of `PassesRetypeDefense`. -/
@[simp]
theorem passesRetypeDefense_iff (τ_δ deltaEntropy : ℝ) :
    PassesRetypeDefense τ_δ deltaEntropy ↔ τ_δ < deltaEntropy := by rfl

/-- Empirical retype-defense calibration quantities from ScholaWrite and KLiCKe: revision ratio
separation ($0.02 < 0.23$), positive lag-1 autocorrelation ($r_1 = 0.111 > 0$), and the midpoint
of $\mathrm{FRR} = 4.1\%$ and $\mathrm{FAR} = 6.3\%$ at $\tau_\delta = 0.08$ ($5.2\%$). -/
theorem retype_defense_calibration_gaps :
    (2 / 100 : ℝ) < 23 / 100 ∧
      (0 : ℝ) < 111 / 1000 ∧
      ((41 / 1000 : ℝ) + 63 / 1000) / 2 = 52 / 1000 := by norm_num

/-- Standalone circuit ideal functionality $\mathcal{F}_{\text{PoP}}$: given public input
$\mathbf{x}$ and private witness $\mathbf{w}$, checks constraints (C1)–(C4) and outputs only the
Boolean decision (`true` = accept, `false` = reject). -/
noncomputable def idealFunctionalityPoP {Digest State G : Type*} [CommGroup G] {q m N : ℕ}
    [NeZero N] (merkleRoot : (Fin (N + 1) → State) → Digest) (swfStep : State → State)
    (poseidonSample : Digest → ℕ → ℕ) (sha256 : Digest → Digest → G → Digest)
    (g h : G) (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (k : ℕ) (d_min : ℤ) (kSigma : ℝ)
    (x : CheckpointPublicInput Digest m)
    (w : CheckpointWitness Digest State (ZMod q) m N) : Bool := by
  classical
  exact decide (SatisfiesZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h encodeFeat
    k d_min kSigma x w)

/-- The ideal functionality $\mathcal{F}_{\text{PoP}}$ outputs `true` iff all four constraints
(C1)–(C4) hold. -/
@[simp]
theorem idealFunctionalityPoP_eq_true_iff {Digest State G : Type*} [CommGroup G] {q m N : ℕ}
    [NeZero N] (merkleRoot : (Fin (N + 1) → State) → Digest) (swfStep : State → State)
    (poseidonSample : Digest → ℕ → ℕ) (sha256 : Digest → Digest → G → Digest)
    (g h : G) (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (k : ℕ) (d_min : ℤ) (kSigma : ℝ)
    (x : CheckpointPublicInput Digest m)
    (w : CheckpointWitness Digest State (ZMod q) m N) :
    idealFunctionalityPoP merkleRoot swfStep poseidonSample sha256 g h encodeFeat k d_min kSigma
        x w = true ↔
      SatisfiesZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h encodeFeat k d_min kSigma
        x w := by
  classical simp [idealFunctionalityPoP]

/-- The ideal functionality $\mathcal{F}_{\text{PoP}}$ outputs `false` iff at least one circuit
constraint (C1)–(C4) fails. -/
@[simp]
theorem idealFunctionalityPoP_eq_false_iff {Digest State G : Type*} [CommGroup G] {q m N : ℕ}
    [NeZero N] (merkleRoot : (Fin (N + 1) → State) → Digest) (swfStep : State → State)
    (poseidonSample : Digest → ℕ → ℕ) (sha256 : Digest → Digest → G → Digest)
    (g h : G) (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (k : ℕ) (d_min : ℤ) (kSigma : ℝ)
    (x : CheckpointPublicInput Digest m)
    (w : CheckpointWitness Digest State (ZMod q) m N) :
    idealFunctionalityPoP merkleRoot swfStep poseidonSample sha256 g h encodeFeat k d_min kSigma
        x w = false ↔
      ¬SatisfiesZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h encodeFeat k d_min kSigma
        x w := by
  classical simp [idealFunctionalityPoP]

/-! ### Intended-Domain Non-Vacuity Witness on `Multiplicative (ZMod 7)` ($m=12, N=10, k=2$) -/

/-- Concrete fixed-point field encoding mapping $12$ real features into $(\mathbb{Z}_7)^{12}$. -/
noncomputable def exampleEncodeFeat (f : Fin 12 → ℝ) : Fin 12 → ZMod 7 :=
  fun j ↦ ((⌊f j⌋ : ℤ) : ZMod 7)

/-- Concrete Poseidon-style Merkle root aggregator over $11$ SWF states. -/
def exampleMerkleRoot (s : Fin 11 → ℕ) : ℕ := ∑ j : Fin 11, s j

/-- Concrete SHA-256-style content hash combiner over `Multiplicative (ZMod 7)`. -/
def exampleSha256 (h_prev δ : ℕ) (C : Multiplicative (ZMod 7)) : ℕ :=
  h_prev + δ + (Multiplicative.toAdd C).val

/-- Concrete public input for a basic ZK-PoP checkpoint ($m = 12$, $\mu_j = 100$, $\sigma_j = 15$)
wired to `Multiplicative (ZMod 7)` Pedersen commitments with `exampleGeneratorG` and
`exampleGeneratorH`. -/
def examplePublicInput : CheckpointPublicInput ℕ 12 where
  checkpointHash := exampleSha256 100 12
    (pedersenSessionCommitZMod exampleGeneratorG exampleGeneratorH
      (fun _ : Fin 12 ↦ (5 : ZMod 7)) (fun _ : Fin 12 ↦ (2 : ZMod 7)))
  swfChainRoot := 55
  prevCheckpointHash := 100
  claimedDuration := 30
  popMean := fun _ ↦ 100
  popStd := fun _ ↦ 15

/-- Concrete private witness for a basic ZK-PoP checkpoint ($m = 12$, $N = 10$) with features
$f_j = 110$, SWF chain $s_j = j$, timestamps $1000 \to 1030$, and Pedersen blinding randomness
$r_j = 2 \in \mathbb{Z}_7$. -/
def exampleWitness : CheckpointWitness ℕ ℕ (ZMod 7) 12 10 where
  features := fun _ ↦ 110
  swfStates := fun j ↦ j.val
  prevTimestamp := 1000
  currTimestamp := 1030
  randomness := fun _ ↦ (2 : ZMod 7)
  contentDiffHash := 12

/-- The concrete witness `exampleWitness` satisfies the full 10-step SWF chain relation for
`swfStep s = s + 1`. -/
theorem example_satisfiesFullSWFChain :
    SatisfiesFullSWFChain (fun s : ℕ ↦ s + 1) exampleWitness.swfStates :=
  (satisfiesFullSWFChain_iff ..).mpr fun _ ↦ rfl

/-- Intended-domain non-vacuity: the concrete $m = 12$, $N = 10$, $k = 2$ checkpoint on
`Multiplicative (ZMod 7)` with `exampleGeneratorG` and `exampleGeneratorH` satisfies all four
wired constraints (C1)–(C4) of `SatisfiesZKPoPCircuit` and is accepted by `idealFunctionalityPoP`.
-/
theorem example_satisfiesZKPoPCircuit :
    SatisfiesZKPoPCircuit exampleMerkleRoot (fun s : ℕ ↦ s + 1) (fun r ℓ ↦ r + ℓ) exampleSha256
        exampleGeneratorG exampleGeneratorH exampleEncodeFeat 2 25 3
        examplePublicInput exampleWitness ∧
      idealFunctionalityPoP exampleMerkleRoot (fun s : ℕ ↦ s + 1) (fun r ℓ ↦ r + ℓ) exampleSha256
        exampleGeneratorG exampleGeneratorH exampleEncodeFeat 2 25 3
        examplePublicInput exampleWitness = true := by
  have hroot : exampleMerkleRoot exampleWitness.swfStates = examplePublicInput.swfChainRoot := by
    change ∑ j : Fin 11, j.val = 55; decide
  have henc : exampleEncodeFeat exampleWitness.features = fun _ : Fin 12 ↦ (5 : ZMod 7) := by
    funext j
    change ((⌊(110 : ℝ)⌋ : ℤ) : ZMod 7) = 5
    rw [show ⌊(110 : ℝ)⌋ = (110 : ℤ) from Int.floor_ofNat 110]
    decide
  have hcircuit :
      SatisfiesZKPoPCircuit exampleMerkleRoot (fun s : ℕ ↦ s + 1) (fun r ℓ ↦ r + ℓ) exampleSha256
        exampleGeneratorG exampleGeneratorH exampleEncodeFeat 2 25 3
        examplePublicInput exampleWitness := by
    refine (satisfiesZKPoPCircuit_iff ..).mpr
      ⟨example_satisfiesFullSWFChain.satisfiesSWFMerkleChain hroot (fun r ℓ ↦ r + ℓ) 2,
        (satisfiesBehavioralRange_iff_abs_sub_le _ _ _ 3).mpr fun _ ↦ ?_,
        (satisfiesTemporalConsistency_iff ..).mpr ?_,
        (satisfiesPedersenContentBinding_iff ..).mpr ?_⟩
    · change |(110 : ℝ) - 100| ≤ 3 * 15; norm_num
    · change (25 : ℤ) ≤ 1030 - 1000; omega
    · rw [henc]; rfl
  exact ⟨hcircuit, (idealFunctionalityPoP_eq_true_iff ..).mpr hcircuit⟩

/-- Concrete non-vacuous game instantiation of `zkpop_computational_soundness_of_game_with_dl` on
`Multiplicative (ZMod 7)` ($m = 12$, $N = 10$, $k = 2$) over the non-singleton sample space `Bool`
with uniform probability measure and non-constant verifier `verify _ b = b`, verifying that all
soundness-game hypotheses hold jointly while the verifier accepts with probability $1 / 2$. -/
theorem example_zkpop_computational_soundness_of_game :
    let P : Measure Bool := (PMF.uniformFintype Bool).toMeasure
    let refCommit : Bool → Multiplicative (ZMod 7) := fun _ ↦
      pedersenSessionCommitZMod exampleGeneratorG exampleGeneratorH
        (exampleEncodeFeat exampleWitness.features) exampleWitness.randomness
    P.real (zkpopAcceptEvent (fun _ (b : Bool) ↦ b) (fun _ ↦ examplePublicInput) id) = 1 / 2 ∧
      IsNegligible fun _ : ℕ ↦ P.real
        (zkpopAcceptEvent (fun _ (b : Bool) ↦ b) (fun _ ↦ examplePublicInput) id ∩
          (zkpopValidReferenceEventWithDL (fun s : ℕ ↦ s + 1) (fun r ℓ ↦ r + ℓ)
            exampleGeneratorG exampleGeneratorH exampleEncodeFeat 2 25 3
            (fun _ ↦ examplePublicInput) (fun _ ↦ exampleWitness)
            (fun _ ↦ exampleWitness.swfStates)
            (fun _ ↦ examplePublicInput.prevCheckpointHash)
            (fun _ ↦ exampleWitness.contentDiffHash) refCommit
            (fun _ ↦ exampleWitness.features) (fun _ ↦ exampleWitness.randomness))ᶜ) := by
  intro P refCommit
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hc := (satisfiesZKPoPCircuit_iff ..).mp example_satisfiesZKPoPCircuit.1
  have hroot : exampleMerkleRoot exampleWitness.swfStates = examplePublicInput.swfChainRoot :=
    ((satisfiesSWFMerkleChain_iff ..).mp hc.1).1
  have hhash : exampleSha256 examplePublicInput.prevCheckpointHash exampleWitness.contentDiffHash
      (refCommit true) = examplePublicInput.checkpointHash :=
    ((satisfiesPedersenContentBinding_iff ..).mp hc.2.2.2).symm
  have hacc_eq : zkpopAcceptEvent (fun _ (b : Bool) ↦ b) (fun _ ↦ examplePublicInput) id =
      {true} := by
    ext b; cases b <;> simp [zkpopAcceptEvent]
  have hacc_prob : P.real (zkpopAcceptEvent (fun _ (b : Bool) ↦ b)
      (fun _ ↦ examplePublicInput) id) = 1 / 2 := by
    rw [hacc_eq, Measure.real, PMF.toMeasure_apply_singleton _ true (measurableSet_singleton true),
      PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, one_div]
  have hzero : IsNegligible fun _ : ℕ ↦ (0 : ℝ) := IsNegligible.zero
  have hgroth : IsNegligible fun _ : ℕ ↦ P.real
      (zkpopAcceptEvent (fun _ (b : Bool) ↦ b) (fun _ ↦ examplePublicInput) id ∩
        (zkpopExtractedEvent exampleMerkleRoot (fun s : ℕ ↦ s + 1) (fun r ℓ ↦ r + ℓ) exampleSha256
          exampleGeneratorG exampleGeneratorH exampleEncodeFeat 2 25 3
          (fun _ ↦ examplePublicInput) (fun _ ↦ exampleWitness))ᶜ) := by
    convert hzero using 1; funext _; rw [← measureReal_empty (μ := P)]; congr 1
    exact Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h2⟩ ↦ h2 example_satisfiesZKPoPCircuit.1
  have hpos : IsNegligible fun _ : ℕ ↦ P.real
      (zkpopPoseidonCollisionEvent exampleMerkleRoot (fun _ ↦ exampleWitness)
        (fun _ ↦ exampleWitness.swfStates)) := by
    convert hzero using 1; funext _; rw [← measureReal_empty (μ := P)]; congr 1
    exact Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.1 rfl
  have hsha : IsNegligible fun _ : ℕ ↦ P.real
      (zkpopSHA256CollisionEvent exampleSha256 exampleGeneratorG exampleGeneratorH exampleEncodeFeat
        (fun _ ↦ examplePublicInput) (fun _ ↦ exampleWitness)
        (fun _ ↦ examplePublicInput.prevCheckpointHash) (fun _ ↦ exampleWitness.contentDiffHash)
        refCommit) := by
    convert hzero using 1; funext _; rw [← measureReal_empty (μ := P)]; congr 1
    exact Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.1 rfl
  have hdl : IsNegligible fun _ : ℕ ↦ P.real
      (zkpopPedersenDLEvent exampleGeneratorG exampleGeneratorH exampleEncodeFeat
        (fun _ ↦ exampleWitness) (fun _ ↦ exampleWitness.features)
        (fun _ ↦ exampleWitness.randomness)) := by
    convert hzero using 1; funext _; rw [← measureReal_empty (μ := P)]; congr 1
    exact Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.1 rfl
  refine ⟨hacc_prob, ?_⟩
  exact zkpop_computational_soundness_of_game_with_dl (fun _ ↦ P)
    (fun _ ↦ exampleMerkleRoot) (fun _ s ↦ s + 1) (fun _ r ℓ ↦ r + ℓ) (fun _ ↦ exampleSha256)
    (fun _ ↦ exampleGeneratorG) (fun _ ↦ exampleGeneratorH)
    (fun _ ↦ orderOf_exampleGeneratorG) (fun _ ↦ orderOf_exampleGeneratorH)
    (fun _ ↦ exampleEncodeFeat) (fun _ ↦ 2) (fun _ ↦ 25) (fun _ ↦ 3)
    (fun _ _ b ↦ b) (fun _ _ ↦ examplePublicInput) (fun _ ↦ id)
    (fun _ _ ↦ exampleWitness) (fun _ _ ↦ exampleWitness.swfStates)
    (fun _ _ ↦ examplePublicInput.prevCheckpointHash) (fun _ _ ↦ exampleWitness.contentDiffHash)
    (fun _ ↦ refCommit) (fun _ _ ↦ exampleWitness.features) (fun _ _ ↦ exampleWitness.randomness)
    (fun _ _ ↦ hroot) (fun _ _ ↦ rfl) (fun _ _ ↦ hhash) hgroth hpos hsha hdl

end Papers.arxiv_2603_00179

end
