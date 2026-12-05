module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19158.Conjectures
public import Papers.arxiv_2608_19158.OracleBPPSubsetBQP
public import Papers.arxiv_2608_19158.OracleImplicationsSim

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.OuterMeasure

/-!
# Conditional Random-Oracle Implications (`PromiseBPP` vs. `PromiseBQP`)

This module proves the two conditional random-oracle implications of
`oracle-implications.tex:153-191` and `intro.tex:266-276` in `arXiv:2608.19158` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. `random_oracle_unrelativized_equivalence` (`thm:random oracle unrelativized equivalence`):
   assuming `StrongHeavyVariableConjecture`,
   `(randomOracleMeasure {O | PromiseBPPOracle O ≠ PromiseBQPOracle O} = 1) ↔
     PromiseBPP ≠ PromiseBQP` (together with the equality form
   `random_oracle_unrelativized_eq_equivalence`).
2. `implication_weak_conjecture` (`thm:implication-weak-conjecture`):
   assuming `HeavyVariableConjecture`, if `PromiseBPP = PromiseBQP` then
   `randomOracleMeasure {O | PromiseBQPOracle O ⊆ PromiseHeurBPPOracle O} = 1`.

## Main results

* `Papers.arxiv_2608_19158.random_oracle_unrelativized_equivalence`,
  `Papers.arxiv_2608_19158.random_oracle_unrelativized_eq_equivalence`.
* `Papers.arxiv_2608_19158.implication_weak_conjecture`.
-/

public section

open scoped BigOperators ENNReal MeasureTheory
open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Complexity Cslib.Probability
open MeasureTheory ProbabilityTheory Turing Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Elementary Series and Logarithmic Growth Lemmas -/

lemma tsum_two_pow_mul_five_pow_neg_succ :
    ∑' n : ℕ, (2 : ℝ≥0∞) ^ n * ENNReal.ofReal ((5 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) =
      (3 : ℝ≥0∞)⁻¹ := by
  have hterm : ∀ n : ℕ,
      (2 : ℝ≥0∞) ^ n * ENNReal.ofReal ((5 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) =
        (5 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) / 5) ^ n := fun n ↦ by
    rw [zpow_neg, zpow_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, pow_succ,
      ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by simp))),
      ENNReal.inv_pow, div_eq_mul_inv, mul_pow]
    ring
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞) / 5 = (3 : ℝ≥0∞) / 5 := by
    rw [show (1 : ℝ≥0∞) = (5 : ℝ≥0∞) / 5 from (ENNReal.div_self (by norm_num) (by simp)).symm,
      ← ENNReal.sub_div fun _ _ ↦ by norm_num,
      show (5 : ℝ≥0∞) - 2 = 3 from by
        rw [show (5 : ℝ≥0∞) = (3 : ℝ≥0∞) + 2 by norm_num, ENNReal.add_sub_cancel_right (by simp)]]
  rw [hsub, ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by norm_num)),
    mul_div_assoc', ENNReal.inv_mul_cancel (by norm_num) (by simp), one_div]

lemma half_pow_le_ninth_five_pow (n : ℕ) :
    (1 / 2 : ℝ) ^ (3 * n + 8) ≤ (1 / 9 : ℝ) * (5 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
  rw [zpow_neg, zpow_natCast, one_div, inv_pow, one_div, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  have hnat : 9 * 5 ^ (n + 1) ≤ 2 ^ (3 * n + 8) := by
    calc 9 * 5 ^ (n + 1) = 45 * 5 ^ n := by rw [pow_succ]; ring
      _ ≤ 256 * 8 ^ n := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) n)
      _ = 2 ^ (3 * n + 8) := by rw [pow_add, pow_mul]; norm_num; ring
  exact_mod_cast hnat

lemma log_nine_mul_five_pow_le (n : ℕ) :
    max 1 (Real.log (1 / ((1 / 9 : ℝ) * (5 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))))) ≤
      ((3 * n + 6 : ℕ) : ℝ) := by
  refine max_le (by exact_mod_cast (by omega : 1 ≤ 3 * n + 6)) ?_
  have hsimp : 1 / ((1 / 9 : ℝ) * (5 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) = 9 * (5 : ℝ) ^ (n + 1) := by
    rw [zpow_neg, zpow_natCast]; field_simp
  rw [hsimp]
  have hle : (9 : ℝ) * (5 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ (3 * n + 6) := by
    have hnat : 9 * 5 ^ (n + 1) ≤ 2 ^ (3 * n + 6) := by
      calc 9 * 5 ^ (n + 1) = 45 * 5 ^ n := by rw [pow_succ]; ring
        _ ≤ 64 * 8 ^ n := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) n)
        _ = 2 ^ (3 * n + 6) := by rw [pow_add, pow_mul]; norm_num; ring
    exact_mod_cast hnat
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  calc Real.log (9 * (5 : ℝ) ^ (n + 1))
      ≤ Real.log ((2 : ℝ) ^ (3 * n + 6)) := Real.log_le_log (by positivity) hle
    _ = ((3 * n + 6 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (3 * n + 6)
    _ ≤ ((3 * n + 6 : ℕ) : ℝ) * 1 := by gcongr
    _ = ((3 * n + 6 : ℕ) : ℝ) := mul_one _

private lemma tsum_inv_succ_sub_inv_succ_succ_le :
    ∑' k : ℕ, ENNReal.ofReal ((1 / 3 : ℝ) *
      (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ))) ≤ (3 : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun M ↦ ?_
  have hnn : ∀ k : ℕ,
      0 ≤ (1 / 3 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := fun k ↦ by
    refine mul_nonneg (by norm_num) (sub_nonneg.mpr ?_)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ k + 2))
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hnn k]
  have htel : ∑ k ∈ Finset.range M,
      ((1 / 3 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ))) =
      (1 / 3 : ℝ) * (1 - 1 / ((M + 1 : ℕ) : ℝ)) := by
    rw [← Finset.mul_sum]
    congr 1
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [htel]
  have hle : (1 / 3 : ℝ) * (1 - 1 / ((M + 1 : ℕ) : ℝ)) ≤ 1 / 3 := by
    have hpos : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
    linarith
  calc ENNReal.ofReal ((1 / 3 : ℝ) * (1 - 1 / ((M + 1 : ℕ) : ℝ)))
      ≤ ENNReal.ofReal (1 / 3) := ENNReal.ofReal_le_ofReal hle
    _ = (3 : ℝ≥0∞)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private lemma half_pow_clog_le_inv_poly (c n : ℕ) :
    (1 / 2 : ℝ) ^ ((c + 2) * Nat.clog 2 (n + 1) + 5) ≤
      1 / (27 * ((n + 1 : ℕ) : ℝ) ^ (c + 2)) := by
  rw [one_div, inv_pow, one_div]
  refine inv_anti₀ (by positivity) ?_
  have hnat : 27 * (n + 1) ^ (c + 2) ≤ 2 ^ ((c + 2) * Nat.clog 2 (n + 1) + 5) := by
    have hcl : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog one_lt_two (n + 1)
    calc 27 * (n + 1) ^ (c + 2)
        ≤ 32 * (2 ^ Nat.clog 2 (n + 1)) ^ (c + 2) :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hcl _)
      _ = 2 ^ ((c + 2) * Nat.clog 2 (n + 1) + 5) := by
          rw [← pow_mul, mul_comm (Nat.clog 2 (n + 1)), pow_add]; norm_num; ring
  exact_mod_cast hnat

/-! ### Part 2: `thm:random oracle unrelativized equivalence` (`oracle-implications.tex:159-183`) -/

private lemma exists_bqp_decider_of_eq (hEq : PromiseBPP = PromiseBQP) :
    ∃ dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool,
      IsPPTOn (encPair (encPair encLayeredCircuit encBits) encUnary) encBool dec ∧
      ∀ (A : LayeredCircuit) (x : List Bool) (budget : ℕ),
        A.WellFormed x.length →
        (2 / 3 ≤ A.acceptProb x → 2 / 3 ≤ Pr[dec ((A, x), budget)]) ∧
        (A.acceptProb x ≤ 1 / 3 → Pr[dec ((A, x), budget)] ≤ 1 / 3) := by
  have hmem : CircuitAcceptPromise ∈ PromiseBPP := hEq.symm ▸ circuitAcceptPromise_mem_PromiseBQP
  obtain ⟨M, hM, hMyes, hMno⟩ := (mem_PromiseBPP_iff_exists_isPPTOn).mp hmem
  let dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool :=
    fun p ↦ M (encodeBQPCircuit p.1.1 p.1.2)
  refine ⟨dec, IsPPTOn.preprocess hM (computableInPolyTime_encodeBQPCircuit.comp
    ComputableInPolyTime.id'.fst'), fun A x _ hA ↦ ⟨fun hyes ↦ ?_, fun hno ↦ ?_⟩⟩
  · exact hMyes (encodeBQPCircuit A x) (mem_CircuitAcceptPromise_yes.mpr ⟨A, x, hA, rfl, hyes⟩)
  · have hnot := hMno (encodeBQPCircuit A x) (mem_CircuitAcceptPromise_no.mpr ⟨A, x, hA, rfl, hno⟩)
    rw [ProbComp.probability_not] at hnot
    linarith

private lemma measurable_uniformOracleCircuitFamily_acceptProb (F : UniformOracleCircuitFamily)
    (x : List Bool) : Measurable fun O : Oracle ↦ F.acceptProb O x := by
  have h : (fun O : Oracle ↦ F.acceptProb O x) = fun O ↦ (F.circuit x.length).acceptProb O x :=
    funext fun O ↦ F.acceptProb_eq O x
  rw [h]
  exact measurable_layeredOracleCircuit_acceptProb (F.wellFormed x.length)

private lemma sim_event_measurable (F : UniformOracleCircuitFamily) :
    MeasurableSet {O : Oracle |
      ∃ M : List Bool → WordOracleComp Unit Bool,
        IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
        ∀ x : List Bool,
          (2 / 3 ≤ F.acceptProb O x → 2 / 3 ≤ oracleAcceptProb M O x) ∧
          (F.acceptProb O x ≤ 1 / 3 → oracleAcceptProb M O x ≤ 1 / 3)} := by
  let ValidCodes : Set OraclePTMCode :=
    {code | ∃ M : List Bool → WordOracleComp Unit Bool,
      IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
      ∀ O x, oracleAcceptProb M O x = code.acceptProb O x}
  have heq : {O : Oracle |
      ∃ M : List Bool → WordOracleComp Unit Bool,
        IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
        ∀ x : List Bool,
          (2 / 3 ≤ F.acceptProb O x → 2 / 3 ≤ oracleAcceptProb M O x) ∧
          (F.acceptProb O x ≤ 1 / 3 → oracleAcceptProb M O x ≤ 1 / 3)} =
      ⋃ code ∈ ValidCodes, ⋂ x : List Bool,
        (({O : Oracle | F.acceptProb O x < 2 / 3} ∪
            {O : Oracle | 2 / 3 ≤ code.acceptProb O x}) ∩
         ({O : Oracle | 1 / 3 < F.acceptProb O x} ∪
            {O : Oracle | code.acceptProb O x ≤ 1 / 3})) := by
    ext O
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_union, not_le.symm, ValidCodes]
    constructor
    · rintro ⟨M, hM, hsim⟩
      obtain ⟨code, hcode⟩ := exists_oraclePTMCode_of_isOraclePPTOn hM
      refine ⟨code, ⟨M, hM, hcode⟩, fun x ↦ ?_⟩
      constructor
      · by_cases h : 2 / 3 ≤ F.acceptProb O x
        · exact Or.inr (hcode O x ▸ (hsim x).1 h)
        · exact Or.inl h
      · by_cases h : F.acceptProb O x ≤ 1 / 3
        · exact Or.inr (hcode O x ▸ (hsim x).2 h)
        · exact Or.inl h
    · rintro ⟨code, ⟨M, hM, hcode⟩, hsim⟩
      refine ⟨M, hM, fun x ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
      · rcases (hsim x).1 with hlt | hge
        · exact absurd h hlt
        · rwa [hcode O x]
      · rcases (hsim x).2 with hgt | hle
        · exact absurd h hgt
        · rwa [hcode O x]
  rw [heq]
  refine MeasurableSet.biUnion (Set.to_countable ValidCodes) fun code _ ↦ ?_
  refine MeasurableSet.iInter fun x ↦ ?_
  have hFm : Measurable fun O : Oracle ↦ F.acceptProb O x :=
    measurable_uniformOracleCircuitFamily_acceptProb F x
  have hCm : Measurable fun O : Oracle ↦ code.acceptProb O x :=
    measurable_oraclePTMCode_acceptProb code x
  exact ((measurableSet_lt hFm measurable_const).union
    (measurableSet_le measurable_const hCm)).inter
    ((measurableSet_lt measurable_const hFm).union
    (measurableSet_le hCm measurable_const))

private lemma exists_sim_strong_ge_two_thirds (hSHV : StrongHeavyVariableConjecture)
    (hEq : PromiseBPP = PromiseBQP) (F : UniformOracleCircuitFamily) :
    ∃ M : List Bool → WordOracleComp Unit Bool,
      IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
      (2 : ℝ≥0∞) / 3 ≤ randomOracleMeasure {O : Oracle |
        ∀ x : List Bool,
          (2 / 3 ≤ F.acceptProb O x → 2 / 3 ≤ oracleAcceptProb M O x) ∧
          (F.acceptProb O x ≤ 1 / 3 → oracleAcceptProb M O x ≤ 1 / 3)} := by
  obtain ⟨C₀, c₀, hC₀, hSHV'⟩ := strong_eps_dependent_conjecture hSHV
  obtain ⟨dec, hdec, hdec_ok⟩ := exists_bqp_decider_of_eq hEq
  let invEtaOf (x : List Bool) : ℕ :=
    let C := F.circuit x.length
    C.effectiveSlots * C₀ *
      (100 * (C.effectiveRounds * C.effectiveSlots) * (3 * x.length + 6)) ^ c₀ + 1
  let M : List Bool → WordOracleComp Unit Bool :=
    fun x ↦ simCircuitProg dec ((F.circuit x.length, x), (invEtaOf x, 3 * x.length + 8, 0))
  have hM_ppt : IsOraclePPTOn (Operation := Unit) encBits encBool M := by
    have hlen : ComputableInPolyTime (fun x : List Bool ↦ x.length) encBits encUnary :=
      ComputableInPolyTime.length_bits
    have hC : ComputableInPolyTime (fun x : List Bool ↦ F.circuit x.length) encBits
        encLayeredOracleCircuit := F.computableInPolyTime_circuit.comp hlen
    have hR := computableInPolyTime_effectiveRounds.comp hC
    have hS := computableInPolyTime_effectiveSlots.comp hC
    have h3n6 : ComputableInPolyTime (fun x : List Bool ↦ 3 * x.length + 6) encBits encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hlen)
        (ComputableInPolyTime.const 6)
    have hinv : ComputableInPolyTime invEtaOf encBits encUnary :=
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_mul' hS (ComputableInPolyTime.const C₀))
          ((ComputableInPolyTime.unary_pow c₀).comp
            (ComputableInPolyTime.unary_mul'
              (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 100)
                (ComputableInPolyTime.unary_mul' hR hS)) h3n6)))
        (ComputableInPolyTime.const 1)).of_enc_eq fun _ ↦ rfl
    have hconf : ComputableInPolyTime (fun x : List Bool ↦ 3 * x.length + 8) encBits encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hlen)
        (ComputableInPolyTime.const 8)
    exact (isOraclePPTOn_simCircuitProg hdec).preprocess
      ((hC.prod ComputableInPolyTime.id').prod
        (hinv.prod (hconf.prod (ComputableInPolyTime.const 0))))
  refine ⟨M, hM_ppt, ?_⟩
  let FailX (x : List Bool) : Set Oracle :=
    {O : Oracle |
      (2 / 3 ≤ F.acceptProb O x ∧ oracleAcceptProb M O x < 2 / 3) ∨
      (F.acceptProb O x ≤ 1 / 3 ∧ 1 / 3 < oracleAcceptProb M O x)}
  have hfail_x : ∀ x : List Bool,
      randomOracleMeasure (FailX x) ≤
        ENNReal.ofReal ((5 : ℝ) ^ (-((x.length + 1 : ℕ) : ℤ))) := by
    intro x
    set C := F.circuit x.length
    set δ₂ : ℝ := (1 / 9 : ℝ) * (5 : ℝ) ^ (-((x.length + 1 : ℕ) : ℤ))
    have hδ₂_pos : 0 < δ₂ := by positivity
    have hCwf : C.WellFormed x.length := F.wellFormed x.length
    have hbound := simCircuitProg_fail_prob_le (dec := dec) hCwf (invEta := invEtaOf x)
      (conf := 3 * x.length + 8) (budget := 0) (by dsimp only [invEtaOf]; omega)
      (fun _ ↦ hdec_ok (stripEmptyQueries C) x 0 (wellFormed_stripEmptyQueries hCwf))
      (fun _ π _ _ _ aBits bBits r j words idx _ ↦ by
        have hRwf := wellFormed_restrictCircuit hCwf π
        have hPwf := wellFormed_prefixIntervalCircuit hRwf r.val j.val aBits bBits
        have hHwf := wellFormed_substHashCircuit hPwf (trinomialLimb_pos _)
          (le_two_mul_trinomialLimb _) ((List.ofFn words).map List.ofFn)
        exact hdec_ok _ [] 0 (wellFormed_qncAmplify (x := []) hHwf _ _))
      (fun _ π _ _ _ words idx _ ↦ by
        have hRwf := wellFormed_restrictCircuit hCwf π
        have hHwf := wellFormed_substHashCircuit hRwf (trinomialLimb_pos _)
          (le_two_mul_trinomialLimb _) ((List.ofFn words).map List.ofFn)
        exact hdec_ok _ [] 0 (wellFormed_qncAmplify (x := x) hHwf _ _))
      hδ₂_pos.le
      (fun _ π _ _ _ hreg ↦ by
        set A := (C.toParallelQuantumAlg x).restrictAlg (restrictionOfList C.queryWidth π)
        set δ := unifProbPred (fun z : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool ↦
          (1 / 100 : ℝ) ≤ |A.acceptProb z - 𝔼 w, A.acceptProb w|)
        by_contra hgt; push Not at hgt
        have hδ_pos : 0 < δ := hδ₂_pos.trans hgt
        have hd : 1 ≤ C.effectiveRounds := by rw [C.effectiveRounds_eq]; omega
        have ht : 1 ≤ C.effectiveSlots := by rw [C.effectiveSlots_eq]; omega
        let B := A.flattenToSequential ht
        have hB_acc : B.acceptProb = A.acceptProb :=
          funext fun z ↦ flattenToSequential_acceptProb A ht z
        have hδB_pos : 0 < unifProbPred (fun z : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool ↦
            (1 / 100 : ℝ) ≤ |B.acceptProb z - 𝔼 w, B.acceptProb w|) := by
          simpa only [hB_acc] using hδ_pos
        obtain ⟨i, hi⟩ := hSHV' B (Nat.mul_pos hd ht) (by norm_num : (0 : ℝ) < 1 / 100) hδB_pos
        rw [show min (1 : ℝ) (1 / 100) = 1 / 100 by norm_num] at hi
        simp only [hB_acc] at hi
        have hlog_le : max 1 (Real.log (1 / δ)) ≤ ((3 * x.length + 6 : ℕ) : ℝ) := by
          refine (max_le_max_left 1 (Real.log_le_log (by positivity)
            (one_div_le_one_div_of_le hδ₂_pos hgt.le))).trans (log_nine_mul_five_pow_le x.length)
        have hwt : 𝔼 z : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool, B.totalIndexWeight z i ≤
            (C.effectiveSlots : ℝ) * ((1 : ℝ) / (invEtaOf x : ℝ)) := by
          calc 𝔼 z, B.totalIndexWeight z i
              ≤ 𝔼 z, (C.effectiveSlots : ℝ) * A.totalIndexWeight z i :=
                Finset.expect_le_expect fun z _ ↦ flattenToSequential_totalIndexWeight_le A ht z i
            _ = (C.effectiveSlots : ℝ) * 𝔼 z, A.totalIndexWeight z i := by rw [Finset.mul_expect]
            _ ≤ (C.effectiveSlots : ℝ) * ((1 : ℝ) / (invEtaOf x : ℝ)) :=
                mul_le_mul_of_nonneg_left (hreg.le i) (Nat.cast_nonneg _)
        have hbase_le : ((C.effectiveRounds * C.effectiveSlots : ℕ) : ℝ) *
              max 1 (Real.log (1 / δ)) / (1 / 100 : ℝ) ≤
            ((100 * (C.effectiveRounds * C.effectiveSlots) * (3 * x.length + 6) : ℕ) : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hlog_le
            (Nat.cast_nonneg (α := ℝ) (C.effectiveRounds * C.effectiveSlots))
          push_cast at h1 ⊢; linarith
        have hbase_pos : 0 < ((C.effectiveRounds * C.effectiveSlots : ℕ) : ℝ) *
            max 1 (Real.log (1 / δ)) / (1 / 100 : ℝ) :=
          div_pos (mul_pos (Nat.cast_pos.mpr (Nat.mul_pos hd ht))
            (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) (by norm_num)
        have hlow : ((C₀ * (100 * (C.effectiveRounds * C.effectiveSlots) *
              (3 * x.length + 6)) ^ c₀ : ℕ) : ℝ)⁻¹ ≤
            (C₀ : ℝ)⁻¹ * (((C.effectiveRounds * C.effectiveSlots : ℕ) : ℝ) *
              max 1 (Real.log (1 / δ)) / (1 / 100 : ℝ)) ^ (-(c₀ : ℤ)) := by
          rw [zpow_neg, zpow_natCast, Nat.cast_mul, mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Nat.cast_pow]
          exact inv_anti₀ (pow_pos hbase_pos c₀) (pow_le_pow_left₀ hbase_pos.le hbase_le c₀)
        have hstrict : (C.effectiveSlots : ℝ) * ((1 : ℝ) / (invEtaOf x : ℝ)) <
            ((C₀ * (100 * (C.effectiveRounds * C.effectiveSlots) *
              (3 * x.length + 6)) ^ c₀ : ℕ) : ℝ)⁻¹ := by
          have hden_pos : (0 : ℝ) < ((C₀ * (100 * (C.effectiveRounds * C.effectiveSlots) *
              (3 * x.length + 6)) ^ c₀ : ℕ) : ℝ) := by
            refine Nat.cast_pos.mpr (Nat.mul_pos hC₀ (Nat.pow_pos ?_))
            exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos hd ht)) (by omega)
          have hinv_pos : (0 : ℝ) < (invEtaOf x : ℝ) := by dsimp only [invEtaOf]; positivity
          rw [mul_one_div, inv_eq_one_div, div_lt_div_iff₀ hinv_pos hden_pos, one_mul]
          have hnat : C.effectiveSlots * (C₀ * (100 * (C.effectiveRounds * C.effectiveSlots) *
              (3 * x.length + 6)) ^ c₀) < invEtaOf x := by
            dsimp only [invEtaOf, C]; rw [← mul_assoc]; omega
          exact_mod_cast hnat
        linarith)
    have hfail_eq : FailX x = {O : Oracle |
        (2 / 3 ≤ C.acceptProb O x ∧
          oracleAcceptProb (fun _ ↦ simCircuitProg dec ((C, x), (invEtaOf x, 3 * x.length + 8, 0)))
            O x < 2 / 3) ∨
        (C.acceptProb O x ≤ 1 / 3 ∧
          1 / 3 < oracleAcceptProb
            (fun _ ↦ simCircuitProg dec ((C, x), (invEtaOf x, 3 * x.length + 8, 0))) O x)} := by
      ext O
      simp only [FailX, Set.mem_ofPred_eq, UniformOracleCircuitFamily.acceptProb_eq,
        oracleAcceptProb_eq, M, C]
    rw [hfail_eq]
    refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
    have hhalf := half_pow_le_ninth_five_pow x.length
    dsimp only [δ₂]
    linarith
  have hunion_le : randomOracleMeasure (⋃ x : List Bool, FailX x) ≤ (3 : ℝ≥0∞)⁻¹ := by
    have hre : (⋃ x : List Bool, FailX x) =
        ⋃ n : ℕ, ⋃ w : Fin n → Bool, FailX (List.ofFn w) := by
      ext O; simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨x.length, fun i ↦ x[i.val], by simpa using hx⟩
      · rintro ⟨n, w, hw⟩
        exact ⟨List.ofFn w, hw⟩
    rw [hre]
    calc randomOracleMeasure (⋃ n : ℕ, ⋃ w : Fin n → Bool, FailX (List.ofFn w))
        ≤ ∑' n : ℕ, randomOracleMeasure (⋃ w : Fin n → Bool, FailX (List.ofFn w)) :=
          measure_iUnion_le _
      _ ≤ ∑' n : ℕ, ∑ w : Fin n → Bool, randomOracleMeasure (FailX (List.ofFn w)) :=
          tsum_le_tsum fun n ↦ measure_iUnion_fintype_le _ _
      _ ≤ ∑' n : ℕ, (2 : ℝ≥0∞) ^ n * ENNReal.ofReal ((5 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) := by
          refine tsum_le_tsum fun n ↦ ?_
          calc ∑ w : Fin n → Bool, randomOracleMeasure (FailX (List.ofFn w))
              ≤ ∑ _w : Fin n → Bool, ENNReal.ofReal ((5 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) :=
                Finset.sum_le_sum fun w _ ↦ by simpa using hfail_x (List.ofFn w)
            _ = (2 : ℝ≥0∞) ^ n * ENNReal.ofReal ((5 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                  Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = (3 : ℝ≥0∞)⁻¹ := tsum_two_pow_mul_five_pow_neg_succ
  have hcomp_eq : {O : Oracle |
      ∀ x : List Bool,
        (2 / 3 ≤ F.acceptProb O x → 2 / 3 ≤ oracleAcceptProb M O x) ∧
        (F.acceptProb O x ≤ 1 / 3 → oracleAcceptProb M O x ≤ 1 / 3)} =
      (⋃ x : List Bool, FailX x)ᶜ := by
    ext O
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, FailX, not_exists, not_or,
      not_and, not_lt]
  rw [hcomp_eq]
  have hmeas_union : MeasurableSet (⋃ x : List Bool, FailX x) := by
    obtain ⟨code, hcode⟩ := exists_oraclePTMCode_of_isOraclePPTOn hM_ppt
    refine MeasurableSet.iUnion fun x ↦ ?_
    have hFm := measurable_uniformOracleCircuitFamily_acceptProb F x
    have hMm : Measurable fun O : Oracle ↦ oracleAcceptProb M O x := by
      have : (fun O : Oracle ↦ oracleAcceptProb M O x) = fun O ↦ code.acceptProb O x :=
        funext fun O ↦ hcode O x
      rw [this]; exact measurable_oraclePTMCode_acceptProb code x
    exact ((measurableSet_le measurable_const hFm).inter
      (measurableSet_lt hMm measurable_const)).union
      ((measurableSet_le hFm measurable_const).inter
      (measurableSet_lt measurable_const hMm))
  rw [measure_compl hmeas_union (measure_ne_top _ _), measure_univ]
  calc (2 : ℝ≥0∞) / 3
      = 1 - (3 : ℝ≥0∞)⁻¹ := by
        rw [show (1 : ℝ≥0∞) = (3 : ℝ≥0∞) / 3 from (ENNReal.div_self (by norm_num) (by simp)).symm,
          show (3 : ℝ≥0∞)⁻¹ = 1 / 3 from (one_div 3).symm,
          ← ENNReal.sub_div fun _ _ ↦ by norm_num,
          show (3 : ℝ≥0∞) - 1 = 2 from by
            rw [show (3 : ℝ≥0∞) = (2 : ℝ≥0∞) + 1 by norm_num,
              ENNReal.add_sub_cancel_right (by simp)]]
    _ ≤ 1 - randomOracleMeasure (⋃ x : List Bool, FailX x) := tsub_le_tsub_left hunion_le 1

private lemma exists_measurable_ae_eq_of_bpp_eq_bqp (hSHV : StrongHeavyVariableConjecture)
    (hEq : PromiseBPP = PromiseBQP) :
    ∃ G : Set Oracle, MeasurableSet G ∧ randomOracleMeasure G = 1 ∧
      G ⊆ {O : Oracle | PromiseBPPOracle O = PromiseBQPOracle O} := by
  let S := {f : ℕ → LayeredOracleCircuit | ∃ F : UniformOracleCircuitFamily, F.circuit = f}
  have hS_cnt : Set.Countable S := countable_uniformOracleCircuitFamily_circuits
  have hfam_one : ∀ F : UniformOracleCircuitFamily,
      randomOracleMeasure {O : Oracle |
        ∃ M : List Bool → WordOracleComp Unit Bool,
          IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
          ∀ x : List Bool,
            (2 / 3 ≤ F.acceptProb O x → 2 / 3 ≤ oracleAcceptProb M O x) ∧
            (F.acceptProb O x ≤ 1 / 3 → oracleAcceptProb M O x ≤ 1 / 3)} = 1 := by
    intro F
    refine randomOracleMeasure_eq_one_of_cylinder_boost (sim_event_measurable F) fun S' v ↦ ?_
    let Fv := restrictUniformFamily F (patchOfAtom S' v)
    obtain ⟨Mv, hMv_ppt, hMv_ge⟩ := exists_sim_strong_ge_two_thirds hSHV hEq Fv
    obtain ⟨code, hcode⟩ := exists_oraclePTMCode_of_isOraclePPTOn hMv_ppt
    refine ⟨_, ?_, hMv_ge, fun u O hOv hO' ↦ ?_⟩
    · have hEqSet : {O' : Oracle |
          ∀ x : List Bool,
            (2 / 3 ≤ Fv.acceptProb O' x → 2 / 3 ≤ oracleAcceptProb Mv O' x) ∧
            (Fv.acceptProb O' x ≤ 1 / 3 → oracleAcceptProb Mv O' x ≤ 1 / 3)} =
          ⋂ x : List Bool,
            (({O' : Oracle | Fv.acceptProb O' x < 2 / 3} ∪
                {O' : Oracle | 2 / 3 ≤ code.acceptProb O' x}) ∩
             ({O' : Oracle | 1 / 3 < Fv.acceptProb O' x} ∪
                {O' : Oracle | code.acceptProb O' x ≤ 1 / 3})) := by
        ext O'
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_union,
          ← hcode O', ← not_le]
        refine forall_congr' fun x ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
        · by_cases h : 2 / 3 ≤ Fv.acceptProb O' x
          · exact Or.inr (h1 h)
          · exact Or.inl h
        · by_cases h : Fv.acceptProb O' x ≤ 1 / 3
          · exact Or.inr (h2 h)
          · exact Or.inl h
        · intro h; rcases h1 with hlt | hge
          · exact absurd h hlt
          · exact hge
        · intro h; rcases h2 with hgt | hle
          · exact absurd h hgt
          · exact hle
      rw [hEqSet]
      refine MeasurableSet.iInter fun x ↦ ?_
      have hFm := measurable_uniformOracleCircuitFamily_acceptProb Fv x
      have hCm := measurable_oraclePTMCode_acceptProb code x
      exact ((measurableSet_lt hFm measurable_const).union
        (measurableSet_le measurable_const hCm)).inter
        ((measurableSet_lt measurable_const hFm).union
        (measurableSet_le hCm measurable_const))
    · refine ⟨patchOracleProg (patchOfAtom S' u) Mv, isOraclePPTOn_patchOracleProg _ hMv_ppt,
        fun x ↦ ?_⟩
      obtain ⟨hpu, hpv⟩ := restrictOracleList_patchOfAtom_flipAtom S' v u hOv
      have hF_eq : Fv.acceptProb (flipAtom S' v u O) x = F.acceptProb O x := by
        rw [acceptProb_restrictUniformFamily F (nodup_patchOfAtom S' v), hpv]
      have hM_eq : oracleAcceptProb (patchOracleProg (patchOfAtom S' u) Mv) O x =
          oracleAcceptProb Mv (flipAtom S' v u O) x := by
        rw [oracleAcceptProb_patchOracleProg, hpu]
      rw [hM_eq, ← hF_eq]
      exact hO' x
  have : Countable S := Set.countable_coe_iff.mp hS_cnt
  let G : Set Oracle :=
    ⋂ f : S,
      {O : Oracle |
        ∃ M : List Bool → WordOracleComp Unit Bool,
          IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
          ∀ x : List Bool,
            (2 / 3 ≤ f.2.choose.acceptProb O x → 2 / 3 ≤ oracleAcceptProb M O x) ∧
            (f.2.choose.acceptProb O x ≤ 1 / 3 → oracleAcceptProb M O x ≤ 1 / 3)}
  have hG_meas : MeasurableSet G := MeasurableSet.iInter fun f ↦ sim_event_measurable f.2.choose
  have hcompl_zero : randomOracleMeasure Gᶜ = 0 := by
    rw [show Gᶜ = ⋃ f : S, _ from Set.compl_iInter _]
    refine measure_iUnion_null fun f ↦ ?_
    rw [measure_compl (sim_event_measurable f.2.choose) (measure_ne_top _ _), measure_univ,
      hfam_one f.2.choose, tsub_self]
  have hG_one : randomOracleMeasure G = 1 := by
    have hcomp := measure_compl hG_meas (measure_ne_top randomOracleMeasure _)
    rw [hcompl_zero, measure_univ] at hcomp
    exact le_antisymm
      (by rw [← measure_univ (μ := randomOracleMeasure)]; exact measure_mono (Set.subset_univ _))
      (tsub_eq_zero_iff_le.mp hcomp.symm)
  refine ⟨G, hG_meas, hG_one, fun O hO ↦ ?_⟩
  apply Set.Subset.antisymm (PromiseBPPOracle_subset_PromiseBQPOracle O)
  intro L hL
  obtain ⟨F, hyes, hno⟩ := mem_PromiseBQPOracle_iff.mp hL
  let f : S := ⟨F.circuit, F, rfl⟩
  obtain ⟨M, hM, hsim⟩ := Set.mem_iInter.mp hO f
  have hacc_eq : ∀ x : List Bool, f.2.choose.acceptProb O x = F.acceptProb O x := fun x ↦ by
    rw [UniformOracleCircuitFamily.acceptProb_eq, UniformOracleCircuitFamily.acceptProb_eq,
      f.2.choose_spec]
  refine mem_PromiseBPPOracle_iff.mpr ⟨M, hM, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (hsim x).1 (by rw [hacc_eq x]; exact hyes x hx)
  · exact (hsim x).2 (by rw [hacc_eq x]; exact hno x hx)

/-- **Theorem (`thm:random oracle unrelativized equivalence`, `oracle-implications.tex:159-183`)**:
assuming `StrongHeavyVariableConjecture`, `PromiseBPP^O ≠ PromiseBQP^O` holds with probability `1`
for a random oracle `O` if and only if `PromiseBPP ≠ PromiseBQP`. -/
theorem random_oracle_unrelativized_equivalence (hSHV : StrongHeavyVariableConjecture) :
    (randomOracleMeasure {O : Oracle | PromiseBPPOracle O ≠ PromiseBQPOracle O} = 1) ↔
      PromiseBPP ≠ PromiseBQP := by
  constructor
  · intro hne1 hEq
    obtain ⟨G, hG_meas, hG_one, hG_sub⟩ := exists_measurable_ae_eq_of_bpp_eq_bqp hSHV hEq
    have hsub : {O : Oracle | PromiseBPPOracle O ≠ PromiseBQPOracle O} ⊆ Gᶜ := fun O hO hG ↦
      hO (hG_sub hG)
    have h0 : randomOracleMeasure Gᶜ = 0 := by
      rw [measure_compl hG_meas (measure_ne_top _ _), measure_univ, hG_one, tsub_self]
    have hzero := measure_mono_null hsub h0
    rw [hne1] at hzero; norm_num at hzero
  · intro hne
    have hex : ∃ L : PromiseProblem (List Bool), L ∈ PromiseBQP ∧ L ∉ PromiseBPP := by
      by_contra hall; push Not at hall
      exact hne (Set.Subset.antisymm PromiseBPP_subset_PromiseBQP fun L hL ↦ hall L hL)
    obtain ⟨L, hL_bqp, hL_not_bpp⟩ := hex
    have hzero : randomOracleMeasure {O : Oracle | L ∈ PromiseBPPOracle O} = 0 :=
      not_mem_PromiseBPPOracle_ae hL_not_bpp
    have hsub : {O : Oracle | L ∉ PromiseBPPOracle O} ⊆
        {O : Oracle | PromiseBPPOracle O ≠ PromiseBQPOracle O} := fun O hO heq ↦
      hO (heq ▸ PromiseBQP_subset_PromiseBQPOracle O hL_bqp)
    have hcompl1 : randomOracleMeasure {O : Oracle | L ∉ PromiseBPPOracle O} = 1 := by
      have h1 : randomOracleMeasure {O : Oracle | L ∈ PromiseBPPOracle O} +
          randomOracleMeasure {O : Oracle | L ∉ PromiseBPPOracle O} ≥ 1 := by
        calc (1 : ℝ≥0∞) = randomOracleMeasure Set.univ := measure_univ.symm
          _ = randomOracleMeasure
                ({O | L ∈ PromiseBPPOracle O} ∪ {O | L ∉ PromiseBPPOracle O}) := by
              congr 1; ext O; simp [em]
          _ ≤ randomOracleMeasure {O | L ∈ PromiseBPPOracle O} +
              randomOracleMeasure {O | L ∉ PromiseBPPOracle O} := measure_union_le _ _
      rw [hzero, zero_add] at h1
      exact le_antisymm
        (by rw [← measure_univ (μ := randomOracleMeasure)]; exact measure_mono (Set.subset_univ _))
        h1
    exact le_antisymm
      (by rw [← measure_univ (μ := randomOracleMeasure)]; exact measure_mono (Set.subset_univ _))
      (hcompl1 ▸ measure_mono hsub)

/-- Equality form of `thm:random oracle unrelativized equivalence`: assuming
`StrongHeavyVariableConjecture`, `PromiseBPP^O = PromiseBQP^O` with probability `1` for a random
oracle `O` if and only if `PromiseBPP = PromiseBQP`. -/
theorem random_oracle_unrelativized_eq_equivalence (hSHV : StrongHeavyVariableConjecture) :
    (randomOracleMeasure {O : Oracle | PromiseBPPOracle O = PromiseBQPOracle O} = 1) ↔
      PromiseBPP = PromiseBQP := by
  constructor
  · intro heq1
    by_contra hne
    obtain ⟨L, hL_bqp, hL_not_bpp⟩ : ∃ L, L ∈ PromiseBQP ∧ L ∉ PromiseBPP := by
      by_contra hall; push Not at hall
      exact hne (Set.Subset.antisymm PromiseBPP_subset_PromiseBQP fun L hL ↦ hall L hL)
    have hsub : {O : Oracle | PromiseBPPOracle O = PromiseBQPOracle O} ⊆
        {O : Oracle | L ∈ PromiseBPPOracle O} := fun O hO ↦ by
      change PromiseBPPOracle O = PromiseBQPOracle O at hO
      change L ∈ PromiseBPPOracle O
      rw [hO]
      exact PromiseBQP_subset_PromiseBQPOracle O hL_bqp
    have h0 := measure_mono_null hsub (not_mem_PromiseBPPOracle_ae hL_not_bpp)
    rw [heq1] at h0; norm_num at h0
  · intro hEq
    obtain ⟨G, _, hG_one, hG_sub⟩ := exists_measurable_ae_eq_of_bpp_eq_bqp hSHV hEq
    exact le_antisymm
      (by rw [← measure_univ (μ := randomOracleMeasure)]; exact measure_mono (Set.subset_univ _))
      (hG_one ▸ measure_mono hG_sub)

/-! ### Part 3: `thm:implication-weak-conjecture` (`oracle-implications.tex:186-191`) -/

private lemma measurable_unifProbPred_fail (F : UniformOracleCircuitFamily) (code : OraclePTMCode)
    (n : ℕ) :
    Measurable fun O : Oracle ↦
      unifProbPred fun x : Fin n → Bool ↦
        (2 / 3 ≤ F.acceptProb O (List.ofFn x) ∧ code.acceptProb O (List.ofFn x) < 2 / 3) ∨
        (F.acceptProb O (List.ofFn x) ≤ 1 / 3 ∧ 1 / 3 < code.acceptProb O (List.ofFn x)) := by
  classical
  have heq : (fun O : Oracle ↦ unifProbPred fun x : Fin n → Bool ↦
      (2 / 3 ≤ F.acceptProb O (List.ofFn x) ∧ code.acceptProb O (List.ofFn x) < 2 / 3) ∨
      (F.acceptProb O (List.ofFn x) ≤ 1 / 3 ∧ 1 / 3 < code.acceptProb O (List.ofFn x))) =
      fun O ↦ (∑ x : Fin n → Bool,
        ({O' : Oracle |
          (2 / 3 ≤ F.acceptProb O' (List.ofFn x) ∧ code.acceptProb O' (List.ofFn x) < 2 / 3) ∨
          (F.acceptProb O' (List.ofFn x) ≤ 1 / 3 ∧
            1 / 3 < code.acceptProb O' (List.ofFn x))}).indicator (fun _ ↦ (1 : ℝ)) O) /
        (Fintype.card (Fin n → Bool) : ℝ) := by
    funext O
    rw [unifProbPred_eq_expect, Finset.expect_eq_sum_div_card, Finset.card_univ]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : (2 / 3 ≤ F.acceptProb O (List.ofFn x) ∧ code.acceptProb O (List.ofFn x) < 2 / 3) ∨
        (F.acceptProb O (List.ofFn x) ≤ 1 / 3 ∧ 1 / 3 < code.acceptProb O (List.ofFn x)) <;>
      simp [Set.indicator]
  rw [heq]
  refine (Finset.measurable_sum _ fun x _ ↦ ?_).div_const _
  have hFm := measurable_uniformOracleCircuitFamily_acceptProb F (List.ofFn x)
  have hCm := measurable_oraclePTMCode_acceptProb code (List.ofFn x)
  exact measurable_const.indicator
    (((measurableSet_le measurable_const hFm).inter (measurableSet_lt hCm measurable_const)).union
      ((measurableSet_le hFm measurable_const).inter (measurableSet_lt measurable_const hCm)))

private lemma heur_sim_event_measurable (F : UniformOracleCircuitFamily) (c : ℕ) :
    MeasurableSet {O : Oracle |
      ∃ M : List Bool → WordOracleComp Unit Bool,
        IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
        ∀ n : ℕ, 1 ≤ n →
          unifProbPred (fun x : Fin n → Bool ↦
            (2 / 3 ≤ F.acceptProb O (List.ofFn x) ∧ oracleAcceptProb M O (List.ofFn x) < 2 / 3) ∨
            (F.acceptProb O (List.ofFn x) ≤ 1 / 3 ∧
              1 / 3 < oracleAcceptProb M O (List.ofFn x))) ≤ 1 / (n : ℝ) ^ c} := by
  let ValidCodes : Set OraclePTMCode :=
    {code | ∃ M : List Bool → WordOracleComp Unit Bool,
      IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
      ∀ O x, oracleAcceptProb M O x = code.acceptProb O x}
  have heq : {O : Oracle |
      ∃ M : List Bool → WordOracleComp Unit Bool,
        IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
        ∀ n : ℕ, 1 ≤ n →
          unifProbPred (fun x : Fin n → Bool ↦
            (2 / 3 ≤ F.acceptProb O (List.ofFn x) ∧ oracleAcceptProb M O (List.ofFn x) < 2 / 3) ∨
            (F.acceptProb O (List.ofFn x) ≤ 1 / 3 ∧
              1 / 3 < oracleAcceptProb M O (List.ofFn x))) ≤ 1 / (n : ℝ) ^ c} =
      ⋃ code ∈ ValidCodes, ⋂ n : ℕ, ⋂ _ : 1 ≤ n,
        {O : Oracle |
          unifProbPred (fun x : Fin n → Bool ↦
            (2 / 3 ≤ F.acceptProb O (List.ofFn x) ∧ code.acceptProb O (List.ofFn x) < 2 / 3) ∨
            (F.acceptProb O (List.ofFn x) ≤ 1 / 3 ∧
              1 / 3 < code.acceptProb O (List.ofFn x))) ≤ 1 / (n : ℝ) ^ c} := by
    ext O
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, ValidCodes]
    constructor
    · rintro ⟨M, hM, hsim⟩
      obtain ⟨code, hcode⟩ := exists_oraclePTMCode_of_isOraclePPTOn hM
      refine ⟨code, ⟨M, hM, hcode⟩, fun n hn ↦ ?_⟩
      simpa only [← hcode O] using hsim n hn
    · rintro ⟨code, ⟨M, hM, hcode⟩, hsim⟩
      refine ⟨M, hM, fun n hn ↦ ?_⟩
      simpa only [hcode O] using hsim n hn
  rw [heq]
  refine MeasurableSet.biUnion (Set.to_countable ValidCodes) fun code _ ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_unifProbPred_fail F code n) measurable_const

private lemma exists_sim_weak_ge_two_thirds (hHV : HeavyVariableConjecture)
    (hEq : PromiseBPP = PromiseBQP) (F : UniformOracleCircuitFamily) (c : ℕ) :
    ∃ M : List Bool → WordOracleComp Unit Bool,
      IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
      (2 : ℝ≥0∞) / 3 ≤ randomOracleMeasure {O : Oracle |
        ∀ n : ℕ, 1 ≤ n →
          unifProbPred (fun x : Fin n → Bool ↦
            (2 / 3 ≤ F.acceptProb O (List.ofFn x) ∧ oracleAcceptProb M O (List.ofFn x) < 2 / 3) ∨
            (F.acceptProb O (List.ofFn x) ≤ 1 / 3 ∧
              1 / 3 < oracleAcceptProb M O (List.ofFn x))) ≤ 1 / (n : ℝ) ^ c} := by
  obtain ⟨C₀, c₀, hC₀, hHV'⟩ := eps_dependent_conjecture hHV
  obtain ⟨dec, hdec, hdec_ok⟩ := exists_bqp_decider_of_eq hEq
  let invEtaOf (x : List Bool) : ℕ :=
    let C := F.circuit x.length
    C.effectiveSlots * C₀ *
      (2700 * (C.effectiveRounds * C.effectiveSlots) * (x.length + 1) ^ (c + 2)) ^ c₀ + 1
  let confOf (x : List Bool) : ℕ := (c + 2) * Nat.clog 2 (x.length + 1) + 5
  let M : List Bool → WordOracleComp Unit Bool :=
    fun x ↦ simCircuitProg dec ((F.circuit x.length, x), (invEtaOf x, confOf x, 0))
  have hM_ppt : IsOraclePPTOn (Operation := Unit) encBits encBool M := by
    have hlen : ComputableInPolyTime (fun x : List Bool ↦ x.length) encBits encUnary :=
      ComputableInPolyTime.length_bits
    have hC : ComputableInPolyTime (fun x : List Bool ↦ F.circuit x.length) encBits
        encLayeredOracleCircuit := F.computableInPolyTime_circuit.comp hlen
    have hR := computableInPolyTime_effectiveRounds.comp hC
    have hS := computableInPolyTime_effectiveSlots.comp hC
    have hn1 : ComputableInPolyTime (fun x : List Bool ↦ x.length + 1) encBits encUnary :=
      ComputableInPolyTime.unary_add' hlen (ComputableInPolyTime.const 1)
    have hinv : ComputableInPolyTime invEtaOf encBits encUnary :=
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_mul' hS (ComputableInPolyTime.const C₀))
          ((ComputableInPolyTime.unary_pow c₀).comp
            (ComputableInPolyTime.unary_mul'
              (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2700)
                (ComputableInPolyTime.unary_mul' hR hS))
              ((ComputableInPolyTime.unary_pow (c + 2)).comp hn1))))
        (ComputableInPolyTime.const 1)).of_enc_eq fun _ ↦ rfl
    have hconf : ComputableInPolyTime confOf encBits encUnary :=
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (c + 2))
          (computableInPolyTime_clog2.comp hn1))
        (ComputableInPolyTime.const 5)).of_enc_eq fun _ ↦ rfl
    exact (isOraclePPTOn_simCircuitProg hdec).preprocess
      ((hC.prod ComputableInPolyTime.id').prod
        (hinv.prod (hconf.prod (ComputableInPolyTime.const 0))))
  refine ⟨M, hM_ppt, ?_⟩
  obtain ⟨code, hcode⟩ := exists_oraclePTMCode_of_isOraclePPTOn hM_ppt
  let FailOn (O : Oracle) (x : List Bool) : Prop :=
    (2 / 3 ≤ F.acceptProb O x ∧ oracleAcceptProb M O x < 2 / 3) ∨
    (F.acceptProb O x ≤ 1 / 3 ∧ 1 / 3 < oracleAcceptProb M O x)
  have hfail_x : ∀ x : List Bool,
      randomOracleMeasure {O : Oracle | FailOn O x} ≤
        ENNReal.ofReal (1 / (3 * ((x.length + 1 : ℕ) : ℝ) ^ (c + 2))) := by
    intro x
    set C := F.circuit x.length
    set δ₂ : ℝ := 1 / (27 * ((x.length + 1 : ℕ) : ℝ) ^ (c + 2))
    have hδ₂_pos : 0 < δ₂ := by positivity
    have hCwf : C.WellFormed x.length := F.wellFormed x.length
    have hbound := simCircuitProg_fail_prob_le (dec := dec) hCwf (invEta := invEtaOf x)
      (conf := confOf x) (budget := 0) (by dsimp only [invEtaOf]; omega)
      (fun _ ↦ hdec_ok (stripEmptyQueries C) x 0 (wellFormed_stripEmptyQueries hCwf))
      (fun _ π _ _ _ aBits bBits r j words idx _ ↦ by
        have hRwf := wellFormed_restrictCircuit hCwf π
        have hPwf := wellFormed_prefixIntervalCircuit hRwf r.val j.val aBits bBits
        have hHwf := wellFormed_substHashCircuit hPwf (trinomialLimb_pos _)
          (le_two_mul_trinomialLimb _) ((List.ofFn words).map List.ofFn)
        exact hdec_ok _ [] 0 (wellFormed_qncAmplify (x := []) hHwf _ _))
      (fun _ π _ _ _ words idx _ ↦ by
        have hRwf := wellFormed_restrictCircuit hCwf π
        have hHwf := wellFormed_substHashCircuit hRwf (trinomialLimb_pos _)
          (le_two_mul_trinomialLimb _) ((List.ofFn words).map List.ofFn)
        exact hdec_ok _ [] 0 (wellFormed_qncAmplify (x := x) hHwf _ _))
      hδ₂_pos.le
      (fun _ π _ _ _ hreg ↦ by
        set A := (C.toParallelQuantumAlg x).restrictAlg (restrictionOfList C.queryWidth π)
        set δ := unifProbPred (fun z : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool ↦
          (1 / 100 : ℝ) ≤ |A.acceptProb z - 𝔼 w, A.acceptProb w|)
        by_contra hgt; push Not at hgt
        have hδ_pos : 0 < δ := hδ₂_pos.trans hgt
        have hd : 1 ≤ C.effectiveRounds := by rw [C.effectiveRounds_eq]; omega
        have ht : 1 ≤ C.effectiveSlots := by rw [C.effectiveSlots_eq]; omega
        let B := A.flattenToSequential ht
        have hB_acc : B.acceptProb = A.acceptProb :=
          funext fun z ↦ flattenToSequential_acceptProb A ht z
        have hδB_pos : 0 < unifProbPred (fun z : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool ↦
            (1 / 100 : ℝ) ≤ |B.acceptProb z - 𝔼 w, B.acceptProb w|) := by
          simpa only [hB_acc] using hδ_pos
        obtain ⟨i, hi⟩ := hHV' B (Nat.mul_pos hd ht) (by norm_num : (0 : ℝ) < 1 / 100) hδB_pos
        rw [show min (1 : ℝ) (1 / 100) = 1 / 100 by norm_num] at hi
        simp only [hB_acc] at hi
        have hwt : 𝔼 z : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool, B.totalIndexWeight z i ≤
            (C.effectiveSlots : ℝ) * ((1 : ℝ) / (invEtaOf x : ℝ)) := by
          calc 𝔼 z, B.totalIndexWeight z i
              ≤ 𝔼 z, (C.effectiveSlots : ℝ) * A.totalIndexWeight z i :=
                Finset.expect_le_expect fun z _ ↦ flattenToSequential_totalIndexWeight_le A ht z i
            _ = (C.effectiveSlots : ℝ) * 𝔼 z, A.totalIndexWeight z i := by rw [Finset.mul_expect]
            _ ≤ (C.effectiveSlots : ℝ) * ((1 : ℝ) / (invEtaOf x : ℝ)) :=
                mul_le_mul_of_nonneg_left (hreg.le i) (Nat.cast_nonneg _)
        have hbase_ge : ((2700 * (C.effectiveRounds * C.effectiveSlots) *
              (x.length + 1) ^ (c + 2) : ℕ) : ℝ)⁻¹ ≤
            (1 / 100 : ℝ) * δ / ((C.effectiveRounds * C.effectiveSlots : ℕ) : ℝ) := by
          have h1 : (1 / 100 : ℝ) * δ₂ / ((C.effectiveRounds * C.effectiveSlots : ℕ) : ℝ) ≤
              (1 / 100 : ℝ) * δ / ((C.effectiveRounds * C.effectiveSlots : ℕ) : ℝ) := by gcongr
          refine le_trans ?_ h1
          dsimp only [δ₂]
          have hdt_pos : (0 : ℝ) < ((C.effectiveRounds * C.effectiveSlots : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (Nat.mul_pos hd ht)
          push_cast; field_simp; ring_nf; exact le_rfl
        have hlow : ((C₀ * (2700 * (C.effectiveRounds * C.effectiveSlots) *
              (x.length + 1) ^ (c + 2)) ^ c₀ : ℕ) : ℝ)⁻¹ ≤
            (C₀ : ℝ)⁻¹ * ((1 / 100 : ℝ) * δ /
              ((C.effectiveRounds * C.effectiveSlots : ℕ) : ℝ)) ^ c₀ := by
          rw [Nat.cast_mul, mul_inv, Nat.cast_pow, ← inv_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_ge c₀)
            (by positivity)
        have hstrict : (C.effectiveSlots : ℝ) * ((1 : ℝ) / (invEtaOf x : ℝ)) <
            ((C₀ * (2700 * (C.effectiveRounds * C.effectiveSlots) *
              (x.length + 1) ^ (c + 2)) ^ c₀ : ℕ) : ℝ)⁻¹ := by
          have hden_pos : (0 : ℝ) < ((C₀ * (2700 * (C.effectiveRounds * C.effectiveSlots) *
              (x.length + 1) ^ (c + 2)) ^ c₀ : ℕ) : ℝ) := by
            refine Nat.cast_pos.mpr (Nat.mul_pos hC₀ (Nat.pow_pos ?_))
            exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos hd ht))
              (Nat.pow_pos (Nat.succ_pos _))
          have hinv_pos : (0 : ℝ) < (invEtaOf x : ℝ) := by dsimp only [invEtaOf]; positivity
          rw [mul_one_div, inv_eq_one_div, div_lt_div_iff₀ hinv_pos hden_pos, one_mul]
          have hnat : C.effectiveSlots * (C₀ * (2700 * (C.effectiveRounds * C.effectiveSlots) *
              (x.length + 1) ^ (c + 2)) ^ c₀) < invEtaOf x := by
            dsimp only [invEtaOf, C]; rw [← mul_assoc]; omega
          exact_mod_cast hnat
        linarith)
    have hfail_eq : {O : Oracle | FailOn O x} = {O : Oracle |
        (2 / 3 ≤ C.acceptProb O x ∧
          oracleAcceptProb (fun _ ↦ simCircuitProg dec ((C, x), (invEtaOf x, confOf x, 0))) O x <
            2 / 3) ∨
        (C.acceptProb O x ≤ 1 / 3 ∧
          1 / 3 < oracleAcceptProb
            (fun _ ↦ simCircuitProg dec ((C, x), (invEtaOf x, confOf x, 0))) O x)} := by
      ext O
      simp only [FailOn, Set.mem_ofPred_eq, UniformOracleCircuitFamily.acceptProb_eq,
        oracleAcceptProb_eq, M, C]
    rw [hfail_eq]
    refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
    have hhalf := half_pow_clog_le_inv_poly c x.length
    have h3 : 3 * (3 * (1 / (27 * ((x.length + 1 : ℕ) : ℝ) ^ (c + 2)))) =
        1 / (3 * ((x.length + 1 : ℕ) : ℝ) ^ (c + 2)) := by ring
    dsimp only [δ₂, confOf]
    linarith
  let BadN (k : ℕ) : Set Oracle :=
    {O : Oracle | 1 / ((k + 1 : ℕ) : ℝ) ^ c <
      unifProbPred fun x : Fin (k + 1) → Bool ↦ FailOn O (List.ofFn x)}
  have hBadN_le : ∀ k : ℕ,
      randomOracleMeasure (BadN k) ≤
        ENNReal.ofReal ((1 / 3 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ))) := by
    intro k
    have hmeas_x : ∀ x : Fin (k + 1) → Bool,
        MeasurableSet {O : Oracle | FailOn O (List.ofFn x)} := by
      intro x
      have hFm := measurable_uniformOracleCircuitFamily_acceptProb F (List.ofFn x)
      have hMm : Measurable fun O : Oracle ↦ oracleAcceptProb M O (List.ofFn x) := by
        have : (fun O ↦ oracleAcceptProb M O (List.ofFn x)) =
            fun O ↦ code.acceptProb O (List.ofFn x) := funext fun O ↦ hcode O _
        rw [this]; exact measurable_oraclePTMCode_acceptProb code _
      exact ((measurableSet_le measurable_const hFm).inter
        (measurableSet_lt hMm measurable_const)).union
        ((measurableSet_le hFm measurable_const).inter
        (measurableSet_lt measurable_const hMm))
    have hmk := randomOracleMeasure_unifProbPred_gt_le (P := fun O x ↦ FailOn O (List.ofFn x))
      hmeas_x (p_err := 1 / (3 * ((k + 2 : ℕ) : ℝ) ^ (c + 2)))
      (α := 1 / ((k + 1 : ℕ) : ℝ) ^ c) (by positivity) (by positivity) fun x ↦ by
        have h := hfail_x (List.ofFn x)
        rw [List.length_ofFn] at h
        simpa only [show k + 1 + 1 = k + 2 from rfl] using h
    refine hmk.trans (ENNReal.ofReal_le_ofReal ?_)
    have hdiv : (1 / (3 * ((k + 2 : ℕ) : ℝ) ^ (c + 2))) / (1 / ((k + 1 : ℕ) : ℝ) ^ c) =
        ((k + 1 : ℕ) : ℝ) ^ c / (3 * ((k + 2 : ℕ) : ℝ) ^ (c + 2)) := by
      field_simp
    rw [hdiv]
    have hpow_le : ((k + 1 : ℕ) : ℝ) ^ c ≤ ((k + 2 : ℕ) : ℝ) ^ c :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ k + 2)) c
    have h2 : ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by
      have : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ k + 2)
      nlinarith
    have hstep1 : ((k + 1 : ℕ) : ℝ) ^ c / (3 * ((k + 2 : ℕ) : ℝ) ^ (c + 2)) ≤
        1 / (3 * ((k + 2 : ℕ) : ℝ) ^ 2) := by
      rw [pow_add, show 3 * (((k + 2 : ℕ) : ℝ) ^ c * ((k + 2 : ℕ) : ℝ) ^ 2) =
          ((k + 2 : ℕ) : ℝ) ^ c * (3 * ((k + 2 : ℕ) : ℝ) ^ 2) by ring,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      nlinarith [show (0 : ℝ) < 3 * ((k + 2 : ℕ) : ℝ) ^ 2 by positivity]
    have hstep2 : 1 / (3 * ((k + 2 : ℕ) : ℝ) ^ 2) ≤
        (1 / 3 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := by
      have hdiff : (1 / 3 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) =
          1 / (3 * ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hk1, hk2]; push_cast; ring
      rw [hdiff]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    exact hstep1.trans hstep2
  have hunion_le : randomOracleMeasure (⋃ k : ℕ, BadN k) ≤ (3 : ℝ≥0∞)⁻¹ :=
    (measure_iUnion_le BadN).trans
      ((tsum_le_tsum hBadN_le).trans tsum_inv_succ_sub_inv_succ_succ_le)
  have hcomp_eq : {O : Oracle |
      ∀ n : ℕ, 1 ≤ n →
        unifProbPred (fun x : Fin n → Bool ↦ FailOn O (List.ofFn x)) ≤ 1 / (n : ℝ) ^ c} =
      (⋃ k : ℕ, BadN k)ᶜ := by
    ext O
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, BadN, not_exists, not_lt]
    constructor
    · intro h k; exact h (k + 1) (Nat.succ_pos k)
    · intro h n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); exact h k
  have hmeas_union : MeasurableSet (⋃ k : ℕ, BadN k) := by
    refine MeasurableSet.iUnion fun k ↦ ?_
    have heqB : BadN k = {O : Oracle | 1 / ((k + 1 : ℕ) : ℝ) ^ c <
        unifProbPred fun x : Fin (k + 1) → Bool ↦
          (2 / 3 ≤ F.acceptProb O (List.ofFn x) ∧ code.acceptProb O (List.ofFn x) < 2 / 3) ∨
          (F.acceptProb O (List.ofFn x) ≤ 1 / 3 ∧ 1 / 3 < code.acceptProb O (List.ofFn x))} := by
      ext O; simp only [BadN, FailOn, Set.mem_ofPred_eq, hcode O]
    rw [heqB]
    exact measurableSet_lt measurable_const (measurable_unifProbPred_fail F code (k + 1))
  rw [hcomp_eq, measure_compl hmeas_union (measure_ne_top _ _), measure_univ]
  calc (2 : ℝ≥0∞) / 3
      = 1 - (3 : ℝ≥0∞)⁻¹ := by
        rw [show (1 : ℝ≥0∞) = (3 : ℝ≥0∞) / 3 from (ENNReal.div_self (by norm_num) (by simp)).symm,
          show (3 : ℝ≥0∞)⁻¹ = 1 / 3 from (one_div 3).symm,
          ← ENNReal.sub_div fun _ _ ↦ by norm_num,
          show (3 : ℝ≥0∞) - 1 = 2 from by
            rw [show (3 : ℝ≥0∞) = (2 : ℝ≥0∞) + 1 by norm_num,
              ENNReal.add_sub_cancel_right (by simp)]]
    _ ≤ 1 - randomOracleMeasure (⋃ k : ℕ, BadN k) := tsub_le_tsub_left hunion_le 1

/-- **Theorem (`thm:implication-weak-conjecture`, `oracle-implications.tex:186-191`)**:
assuming `HeavyVariableConjecture`, if `PromiseBPP = PromiseBQP` then
`PromiseBQP^O ⊆ PromiseHeurBPP^O` holds with probability `1` over a random oracle `O`. -/
theorem implication_weak_conjecture (hHV : HeavyVariableConjecture)
    (hEq : PromiseBPP = PromiseBQP) :
    randomOracleMeasure {O : Oracle | PromiseBQPOracle O ⊆ PromiseHeurBPPOracle O} = 1 := by
  let S := {f : ℕ → LayeredOracleCircuit | ∃ F : UniformOracleCircuitFamily, F.circuit = f}
  have hS_cnt : Set.Countable S := countable_uniformOracleCircuitFamily_circuits
  have hfam_one : ∀ (F : UniformOracleCircuitFamily) (c : ℕ),
      randomOracleMeasure {O : Oracle |
        ∃ M : List Bool → WordOracleComp Unit Bool,
          IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
          ∀ n : ℕ, 1 ≤ n →
            unifProbPred (fun x : Fin n → Bool ↦
              (2 / 3 ≤ F.acceptProb O (List.ofFn x) ∧
                oracleAcceptProb M O (List.ofFn x) < 2 / 3) ∨
              (F.acceptProb O (List.ofFn x) ≤ 1 / 3 ∧
                1 / 3 < oracleAcceptProb M O (List.ofFn x))) ≤ 1 / (n : ℝ) ^ c} = 1 := by
    intro F c
    refine randomOracleMeasure_eq_one_of_cylinder_boost (heur_sim_event_measurable F c)
      fun S' v ↦ ?_
    let Fv := restrictUniformFamily F (patchOfAtom S' v)
    obtain ⟨Mv, hMv_ppt, hMv_ge⟩ := exists_sim_weak_ge_two_thirds hHV hEq Fv c
    obtain ⟨code, hcode⟩ := exists_oraclePTMCode_of_isOraclePPTOn hMv_ppt
    refine ⟨_, ?_, hMv_ge, fun u O hOv hO' ↦ ?_⟩
    · have hEqSet : {O' : Oracle |
          ∀ n : ℕ, 1 ≤ n →
            unifProbPred (fun x : Fin n → Bool ↦
              (2 / 3 ≤ Fv.acceptProb O' (List.ofFn x) ∧
                oracleAcceptProb Mv O' (List.ofFn x) < 2 / 3) ∨
              (Fv.acceptProb O' (List.ofFn x) ≤ 1 / 3 ∧
                1 / 3 < oracleAcceptProb Mv O' (List.ofFn x))) ≤ 1 / (n : ℝ) ^ c} =
          ⋂ n : ℕ, ⋂ _ : 1 ≤ n,
            {O' : Oracle |
              unifProbPred (fun x : Fin n → Bool ↦
                (2 / 3 ≤ Fv.acceptProb O' (List.ofFn x) ∧
                  code.acceptProb O' (List.ofFn x) < 2 / 3) ∨
                (Fv.acceptProb O' (List.ofFn x) ≤ 1 / 3 ∧
                  1 / 3 < code.acceptProb O' (List.ofFn x))) ≤ 1 / (n : ℝ) ^ c} := by
        ext O'; simp only [Set.mem_ofPred_eq, Set.mem_iInter, hcode O']
      rw [hEqSet]
      exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (measurable_unifProbPred_fail Fv code n) measurable_const
    · refine ⟨patchOracleProg (patchOfAtom S' u) Mv, isOraclePPTOn_patchOracleProg _ hMv_ppt,
        fun n hn ↦ ?_⟩
      obtain ⟨hpu, hpv⟩ := restrictOracleList_patchOfAtom_flipAtom S' v u hOv
      have hF_eq : ∀ x, Fv.acceptProb (flipAtom S' v u O) x = F.acceptProb O x := fun x ↦ by
        rw [acceptProb_restrictUniformFamily F (nodup_patchOfAtom S' v), hpv]
      have hM_eq : ∀ x, oracleAcceptProb (patchOracleProg (patchOfAtom S' u) Mv) O x =
          oracleAcceptProb Mv (flipAtom S' v u O) x := fun x ↦ by
        rw [oracleAcceptProb_patchOracleProg, hpu]
      simpa only [hM_eq, ← hF_eq] using hO' n hn
  have : Countable S := Set.countable_coe_iff.mp hS_cnt
  let GoodAll : Set Oracle :=
    ⋂ p : S × ℕ,
      {O : Oracle |
        ∃ M : List Bool → WordOracleComp Unit Bool,
          IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
          ∀ n : ℕ, 1 ≤ n →
            unifProbPred (fun x : Fin n → Bool ↦
              (2 / 3 ≤ p.1.2.choose.acceptProb O (List.ofFn x) ∧
                oracleAcceptProb M O (List.ofFn x) < 2 / 3) ∨
              (p.1.2.choose.acceptProb O (List.ofFn x) ≤ 1 / 3 ∧
                1 / 3 < oracleAcceptProb M O (List.ofFn x))) ≤ 1 / (n : ℝ) ^ p.2}
  have hmeas_all : MeasurableSet GoodAll :=
    MeasurableSet.iInter fun p ↦ heur_sim_event_measurable p.1.2.choose p.2
  have hcompl_zero : randomOracleMeasure GoodAllᶜ = 0 := by
    rw [show GoodAllᶜ = ⋃ p : S × ℕ, _ from Set.compl_iInter _]
    refine measure_iUnion_null fun p ↦ ?_
    rw [measure_compl (heur_sim_event_measurable p.1.2.choose p.2) (measure_ne_top _ _),
      measure_univ, hfam_one p.1.2.choose p.2, tsub_self]
  have hGood_one : randomOracleMeasure GoodAll = 1 := by
    have hcomp := measure_compl hmeas_all (measure_ne_top randomOracleMeasure _)
    rw [hcompl_zero, measure_univ] at hcomp
    exact le_antisymm
      (by rw [← measure_univ (μ := randomOracleMeasure)]; exact measure_mono (Set.subset_univ _))
      (tsub_eq_zero_iff_le.mp hcomp.symm)
  have hsub : GoodAll ⊆ {O : Oracle | PromiseBQPOracle O ⊆ PromiseHeurBPPOracle O} := by
    intro O hO L hL
    obtain ⟨F, hyes, hno⟩ := mem_PromiseBQPOracle_iff.mp hL
    rw [mem_PromiseHeurBPPOracle_iff]
    intro c
    let f : S := ⟨F.circuit, F, rfl⟩
    obtain ⟨M, hM, hsim⟩ := Set.mem_iInter.mp hO (f, c)
    have hacc_eq : ∀ x : List Bool, f.2.choose.acceptProb O x = F.acceptProb O x := fun x ↦ by
      rw [UniformOracleCircuitFamily.acceptProb_eq, UniformOracleCircuitFamily.acceptProb_eq,
        f.2.choose_spec]
    refine ⟨M, hM, fun n hn ↦ ?_⟩
    rw [incorrectFraction_eq]
    refine (unifProbPred_mono fun x hx ↦ ?_).trans (hsim n hn)
    rw [hacc_eq]
    rcases isIncorrectAt_iff.mp hx with ⟨hy, hlt⟩ | ⟨hno', hgt⟩
    · exact Or.inl ⟨hyes _ hy, hlt⟩
    · exact Or.inr ⟨hno _ hno', hgt⟩
  exact le_antisymm
    (by rw [← measure_univ (μ := randomOracleMeasure)]; exact measure_mono (Set.subset_univ _))
    (hGood_one ▸ measure_mono hsub)

end Papers.arxiv_2608_19158
