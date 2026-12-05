module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tushin Mallick, Ashish Kundu, Ramana
   Kompella, "Onion-Routed Multi-Circuit Key Establishment for Quantum-Resilient Sessions",
   arXiv:2605.21349, https://arxiv.org/abs/2605.21349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import Papers.arxiv_2605_21349.Correlation
public import Papers.arxiv_2605_21349.Defs
public import Papers.arxiv_2605_21349.Protocol
public import Papers.arxiv_2605_21349.Security
import CslibFrontier.Languages.Probabilistic.Basic
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Tactic.NormNum

/-!
# Concrete Intended-Domain Non-Vacuity Witnesses

Unconditional non-degenerate witnesses on the paper's benchmark parameters (`P = 20` Tor relays,
`f = 0.05 = 1/20`, `n = 10` ephemeral circuits, `M = 100` endpoint pairs, `key_type = 768` bits,
`num_of_splits = 10`, non-identity shuffle, and non-trivial `Cslib.Crypto.PKE` encryption;
`main.tex:728-733, 897-900, 1087-1099`), confirming joint satisfiability of all headline theorem
hypotheses under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2605_21349.xorMaskPKE`: concrete `Cslib.Crypto.PKE` scheme masking fragment
  payloads with a sampled key bit `b : Bool`.
* `Papers.arxiv_2605_21349.lens768`: 10-fragment length partition summing to `768` bits.
* `Papers.arxiv_2605_21349.sampleKey768`: concrete non-constant 768-bit session key.

## Main results

* `Papers.arxiv_2605_21349.nonvacuity_onion_security`: joint witness for single-circuit,
  without-replacement, 10-circuit (`< 10⁻²⁶`), `AnonymityPreservingReconstruction`, and
  pinned-guard reuse theorems on `Fin 20` relays and `Fin 100` endpoint pairs.
* `Papers.arxiv_2605_21349.nonvacuity_bandwidth_bias`: concrete witness showing above-average
  surveilled bandwidth strictly increases 10-circuit correlation above `(1/20)^20`.
* `Papers.arxiv_2605_21349.nonvacuity_encrypted_protocol`: joint witness for 768-bit 10-fragment
  shuffled PKE encryption, two-party tag-matched agreement, and partial-fragment guessing bound
  `≤ 2⁻⁷⁶` when 9 of 10 fragments are decrypted.
* `Papers.arxiv_2605_21349.nonvacuity_measure_iIndepSet`: concrete 10-circuit probability-space
  witness for `measure_iInter_correlation_le`.
-/

public section

namespace Papers.arxiv_2605_21349

open scoped NNReal ENNReal

/-- Concrete `Cslib.Crypto.PKE` instance on `IndexedFragment n`: samples a random mask bit `b` as
`(pk, sk) = (b, b)`, encrypts by XORing every payload bit with `pk`, and decrypts by XORing every
payload bit with `sk`. -/
noncomputable def xorMaskPKE (n : ℕ) :
    Cslib.Crypto.PKE Bool Bool (IndexedFragment n) (IndexedFragment n) where
  keyGen := do
    let b ← Cslib.ProbComp.uniform Bool
    return (b, b)
  encrypt pk frag := pure ⟨frag.index, frag.payload.map (Bool.xor pk)⟩
  decrypt sk ct := some ⟨ct.index, ct.payload.map (Bool.xor sk)⟩

/-- `xorMaskPKE n` satisfies `Cslib.Crypto.PKE.Correct` unconditionally. -/
theorem xorMaskPKE_correct (n : ℕ) : (xorMaskPKE n).Correct := by
  intro keys hkeys frag ct hct
  have hkeys_eq : keys.1 = keys.2 := by
    have hsupp : keys ∈ ((Cslib.Probability.PMF.uniformOfFintype Bool).bind
        fun b => PMF.pure (b, b)).support := by
      simpa only [xorMaskPKE, Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_uniform,
        Cslib.ProbComp.eval_pure] using hkeys
    rcases (PMF.mem_support_bind_iff _ _ _).mp hsupp with ⟨b, _, hb⟩
    have hpair : keys = (b, b) := (PMF.mem_support_pure_iff _ _).mp hb
    rw [hpair]
  have hct_eq : ct = ⟨frag.index, frag.payload.map (Bool.xor keys.1)⟩ := by
    have hsupp : ct ∈ (PMF.pure (⟨frag.index, frag.payload.map (Bool.xor keys.1)⟩ :
        IndexedFragment n)).support := by
      simpa only [xorMaskPKE, Cslib.ProbComp.eval_pure] using hct
    exact (PMF.mem_support_pure_iff _ _).mp hsupp
  rw [hct_eq, xorMaskPKE, ← hkeys_eq]
  simp only [List.map_map, Option.some.injEq]
  cases frag with
  | mk idx bits =>
    congr 1
    have hinv : (Bool.xor keys.1 ∘ Bool.xor keys.1) = id := by
      funext x
      cases keys.1 <;> cases x <;> rfl
    rw [hinv, List.map_id]

/-- Partition of a `768`-bit session key into `10` fragments (`8 × 77 + 2 × 76 = 768`,
matching Listing 2 `main.tex:729-730`). -/
def lens768 : Fin 10 → ℕ :=
  fun i => if i.val < 8 then 77 else 76

/-- The 10 fragment lengths in `lens768` sum to `768`. -/
theorem sum_lens768 : ∑ i : Fin 10, lens768 i = 768 := by
  decide

/-- Concrete non-constant 768-bit session key (`i % 3 == 0`). -/
def sampleKey768 : List Bool :=
  List.ofFn fun i : Fin 768 => decide (i.val % 3 = 0)

/-- `sampleKey768` has exact length `768 = ∑ i, lens768 i`. -/
theorem length_sampleKey768 : sampleKey768.length = ∑ i : Fin 10, lens768 i := by
  rw [sampleKey768, List.length_ofFn, sum_lens768]

/-- **Joint non-vacuity witness for onion-routing correlation and APR security**:
on the paper's benchmark setting (`20` relays, `1` surveilled relay giving `f = 1/20 = 0.05`,
`10` ephemeral circuits, and `100` endpoint pairs; `main.tex:897-900`), every headline hypothesis
holds simultaneously and yields `Pr[corr₁] = (1/20)²`, without-replacement `< (1/20)²`,
`Pr[corr₁..₁₀] = (1/20)²⁰ < 10⁻²⁶`, `AnonymityPreservingReconstruction`, and strictly larger
pinned-guard correlation `(1/20)¹¹ > (1/20)²⁰`. -/
theorem nonvacuity_onion_security :
    let S : Finset (Fin 20) := {0}
    ((uniformCircuitPMF (Fin 20)).toOuterMeasure {c | correlatesGuards S c}).toReal =
        (1 / 20 : ℝ) ^ 2 ∧
      ((distinctGuardPairPMF (Fin 20) (by decide)).toOuterMeasure
        {p | p.1 ∈ S ∧ p.2 ∈ S}).toReal < (1 / 20 : ℝ) ^ 2 ∧
      ((multiCircuitPMF (Fin 20) 10).toOuterMeasure {cs | correlatesAllCircuits S cs}).toReal <
        (10 : ℝ)⁻¹ ^ 26 ∧
      AnonymityPreservingReconstruction
        (onionSessionTraffic (R := Fin 20) (E := Fin 100) S)
        (optimalCorrelationAdversary (R := Fin 20) (E := Fin 100)) ∧
      ((multiCircuitPMF (Fin 20) 10).toOuterMeasure {cs | correlatesAllCircuits S cs}).toReal <
        ((pinnedGuardMultiCircuitPMF (Fin 20) 10).toOuterMeasure
          {cs | correlatesAllCircuits S cs}).toReal := by
  intro S
  have hf : (surveillanceFraction S : ℝ) = 1 / 20 := by
    rw [coe_surveillanceFraction]
    norm_num [S]
  have hlt : S.card < Fintype.card (Fin 20) := by decide
  have hpos : 0 < S.card := by decide
  have hne : S.Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [singleCircuit_correlation_prob, hf]
  · simpa only [hf] using distinctGuards_correlation_prob_lt (R := Fin 20) (by decide) hpos hlt
  · rw [multiCircuit_correlation_prob, hf]
    exact numerical_example_five_percent_ten_circuits
  · exact onionSessionTraffic_anonymityPreservingReconstruction hlt _
  · exact pinnedGuard_gt_independent hne hlt (by decide)

/-- **Joint non-vacuity witness for bandwidth-weighted relay bias (`main.tex:1094-1099`)**:
giving the single surveilled relay `0` bandwidth `5` and the 19 honest relays bandwidth `1`
(total bandwidth `24`) strictly increases 10-circuit correlation above uniform `(1/20)²⁰`. -/
theorem nonvacuity_bandwidth_bias :
    let S : Finset (Fin 20) := {0}
    let w : Fin 20 → ℝ≥0 := fun r => if r = 0 then 5 else 1
    ∃ hw : 0 < ∑ r : Fin 20, w r,
      ((multiCircuitPMF (Fin 20) 10).toOuterMeasure {cs | correlatesAllCircuits S cs}).toReal <
        ((bandwidthMultiCircuitPMF w hw 10).toOuterMeasure
          {cs | correlatesAllCircuits S cs}).toReal := by
  intro S w
  have hsum : ∑ r : Fin 20, w r = 24 := by
    have hnat : ∑ r : Fin 20, (if r = 0 then (5 : ℕ) else 1) = 24 := by decide
    have hcast : ((∑ r : Fin 20, (if r = 0 then (5 : ℕ) else 1) : ℕ) : ℝ≥0) = (24 : ℝ≥0) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_ofNat, Nat.cast_one] using hcast
  have hw : 0 < ∑ r : Fin 20, w r := by
    rw [hsum]
    norm_num
  have hbias : (S.card : ℝ≥0) * (∑ r : Fin 20, w r) <
      (Fintype.card (Fin 20) : ℝ≥0) * (∑ r ∈ S, w r) := by
    rw [hsum]
    have hSsum : ∑ r ∈ S, w r = 5 := by simp [S, w]
    rw [hSsum]
    norm_num [S]
  exact ⟨hw, bandwidthBias_increases_correlation w hw S hbias (by decide)⟩

/-- **Joint non-vacuity witness for the 768-bit 10-fragment encrypted protocol and all-or-nothing
secrecy (`main.tex:728-733, 750-793`)**: Alice and Bob agree on the exact 768-bit `sampleKey768`
under matching session tag `"session-2026-05-12-001"`, non-identity shuffles, and `xorMaskPKE 10`,
while an adversary capturing 9 of the 10 decrypted fragments guesses a random 768-bit key with
probability at most `2⁻⁷⁶`. -/
theorem nonvacuity_encrypted_protocol :
    let tag := "session-2026-05-12-001"
    let σA : Equiv.Perm (Fin 10) := Equiv.swap 0 6
    let σB : Equiv.Perm (Fin 10) := Equiv.swap 1 7
    let ctsA : Fin 10 → IndexedFragment 10 := fun i =>
      let f := shuffleFragments σA (splitKey lens768 sampleKey768) i
      ⟨f.index, f.payload.map (Bool.xor true)⟩
    let ctsB : Fin 10 → IndexedFragment 10 := fun i =>
      let f := shuffleFragments σB (splitKey lens768 sampleKey768) i
      ⟨f.index, f.payload.map (Bool.xor false)⟩
    qkmsIssuePair tag tag sampleKey768 = some (sampleKey768, sampleKey768) ∧
      clientReceiveAndReconstruct (xorMaskPKE 10) true (List.ofFn ctsA) = some sampleKey768 ∧
      clientReceiveAndReconstruct (xorMaskPKE 10) false (List.ofFn ctsB) = some sampleKey768 ∧
      ∀ (guesser : ((i : (Finset.univ.erase (9 : Fin 10))) → List Bool) → PMF (List Bool)),
        partialKeyGuessProb lens768 (Finset.univ.erase (9 : Fin 10)) guesser ≤
          ((2 : ℝ≥0∞) ^ 76)⁻¹ := by
  intro tag σA σB ctsA ctsB
  have hkeysA : (true, true) ∈ (xorMaskPKE 10).keyGen.eval.support := by
    simp only [xorMaskPKE, Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_uniform,
      Cslib.ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨true, Cslib.Probability.PMF.mem_support_uniformOfFintype true, rfl⟩
  have hkeysB : (false, false) ∈ (xorMaskPKE 10).keyGen.eval.support := by
    simp only [xorMaskPKE, Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_uniform,
      Cslib.ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨false, Cslib.Probability.PMF.mem_support_uniformOfFintype false, rfl⟩
  have hctsA : ∀ i : Fin 10,
      ctsA i ∈ ((xorMaskPKE 10).encrypt true
        (shuffleFragments σA (splitKey lens768 sampleKey768) i)).eval.support := by
    intro i
    simp [xorMaskPKE, Cslib.ProbComp.eval_pure, ctsA]
  have hctsB : ∀ i : Fin 10,
      ctsB i ∈ ((xorMaskPKE 10).encrypt false
        (shuffleFragments σB (splitKey lens768 sampleKey768) i)).eval.support := by
    intro i
    simp [xorMaskPKE, Cslib.ProbComp.eval_pure, ctsB]
  have hagree := twoParty_session_key_agreement (xorMaskPKE 10) (xorMaskPKE_correct 10)
    (tagA := tag) (tagB := tag) rfl hkeysA hkeysB lens768 sampleKey768 length_sampleKey768
    σA σB ctsA ctsB hctsA hctsB
  refine ⟨hagree.1, hagree.2.1, hagree.2.2, fun guesser => ?_⟩
  have hmiss : (9 : Fin 10) ∉ (Finset.univ.erase (9 : Fin 10)) := Finset.notMem_erase _ _
  have hlen9 : lens768 (9 : Fin 10) = 76 := by decide
  simpa only [hlen9] using missingSingleFragment_keyGuess_prob_le lens768 hmiss guesser

/-- **Non-vacuity witness for measure-theoretic Proposition 1 (`measure_iInter_correlation_le`)**:
on the discrete product probability space
`(Fin 10 → OnionCircuit (Fin 20), (multiCircuitPMF ...).toMeasure)`, the 10 coordinate correlation
events satisfy `ProbabilityTheory.iIndepSet` and yield the `((1/20) : ℝ≥0∞) ^ 20` measure bound. -/
theorem nonvacuity_measure_iIndepSet :
    let _ : MeasurableSpace (OnionCircuit (Fin 20)) := ⊤
    let _ : MeasurableSingletonClass (OnionCircuit (Fin 20)) := ⟨fun _ => trivial⟩
    let S : Finset (Fin 20) := {0}
    let μ := (multiCircuitPMF (Fin 20) 10).toMeasure
    let corr : Fin 10 → Set (Fin 10 → OnionCircuit (Fin 20)) :=
      fun i => {cs | correlatesGuards S (cs i)}
    ProbabilityTheory.iIndepSet corr μ ∧
      μ (⋂ i : Fin 10, corr i) ≤ (surveillanceFraction S : ℝ≥0∞) ^ (2 * 10) := by
  intro _ _ S μ corr
  have hpi_eq : multiCircuitPMF (Fin 20) 10 =
      Cslib.Probability.PMF.pi (fun _ : Fin 10 => uniformCircuitPMF (Fin 20)) := by
    rw [multiCircuitPMF_eq_iid]
    exact Cslib.Probability.PMF.iid_eq_pi (uniformCircuitPMF (Fin 20)) 10
  have hindFun :
      ProbabilityTheory.iIndepFun
        (fun (i : Fin 10) (cs : Fin 10 → OnionCircuit (Fin 20)) => cs i) μ := by
    change ProbabilityTheory.iIndepFun _ (multiCircuitPMF (Fin 20) 10).toMeasure
    rw [hpi_eq]
    exact Cslib.Probability.PMF.iIndepFun_pi (fun _ : Fin 10 => uniformCircuitPMF (Fin 20))
  have hindSet : ProbabilityTheory.iIndepSet corr μ := by
    rw [ProbabilityTheory.iIndepSet_iff]
    intro s f hf
    refine (ProbabilityTheory.iIndepFun_iff _ _ _).mp hindFun s fun i hi => ?_
    have hle : MeasurableSpace.generateFrom {corr i} ≤
        MeasurableSpace.comap (fun cs : Fin 10 → OnionCircuit (Fin 20) => cs i) ⊤ := by
      refine MeasurableSpace.generateFrom_le fun t ht => ?_
      rcases Set.mem_singleton_iff.mp ht with rfl
      exact ⟨{c | correlatesGuards S c}, trivial, rfl⟩
    exact hle (f i) (hf i hi)
  have hbound : ∀ i : Fin 10, μ (corr i) ≤ (surveillanceFraction S : ℝ≥0∞) ^ 2 := by
    intro i
    change (multiCircuitPMF (Fin 20) 10).toMeasure
        ((fun cs : Fin 10 → OnionCircuit (Fin 20) => cs i) ⁻¹' {c | correlatesGuards S c}) ≤ _
    have hmeas_eval : Measurable (fun cs : Fin 10 → OnionCircuit (Fin 20) => cs i) :=
      measurable_pi_apply i
    have hmeas_set : MeasurableSet {c : OnionCircuit (Fin 20) | correlatesGuards S c} := trivial
    have hmap :
        (multiCircuitPMF (Fin 20) 10).toMeasure
            ((fun cs : Fin 10 → OnionCircuit (Fin 20) => cs i) ⁻¹' {c | correlatesGuards S c}) =
          (uniformCircuitPMF (Fin 20)).toMeasure {c | correlatesGuards S c} := by
      have hmarg :
          (multiCircuitPMF (Fin 20) 10).map (fun cs => cs i) = uniformCircuitPMF (Fin 20) := by
        rw [hpi_eq]
        exact Cslib.Probability.PMF.pi_map_eval (fun _ : Fin 10 => uniformCircuitPMF (Fin 20)) i
      rw [← hmarg, ← PMF.toMeasure_map _ _ hmeas_eval,
        MeasureTheory.Measure.map_apply hmeas_eval hmeas_set]
    rw [hmap, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hmeas_set,
      singleCircuit_correlation_prob_ennreal]
  exact ⟨hindSet, measure_iInter_correlation_le μ corr hindSet hbound⟩

end Papers.arxiv_2605_21349
