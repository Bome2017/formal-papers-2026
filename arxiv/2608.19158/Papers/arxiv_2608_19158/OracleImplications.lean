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

public import Papers.arxiv_2608_19158.OracleImplicationsBQP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.OuterMeasure

/-!
# Unconditional Random-Oracle Equivalence for `PromiseQNC` (`thm:QNC equivalence`)

This module proves the unconditional random-oracle equivalence for polylogarithmic-depth quantum
circuits (`thm:QNC equivalence`, `oracle-implications.tex:194`, `intro.tex:288-291`) of
`arXiv:2608.19158` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and
re-exports the conditional `PromiseBPP` vs. `PromiseBQP` random-oracle theorems from
`OracleImplicationsBQP.lean`.

## Main results

* `Papers.arxiv_2608_19158.qnc_random_oracle_equivalence`:
  `(randomOracleMeasure {O | ¬ (PromiseQNCOracle O ⊆ PromiseQuasiOracle O)} = 1) ↔
    ¬ (PromiseQNC ⊆ PromiseQuasi)`.
* `Papers.arxiv_2608_19158.qnc_random_oracle_subset_equivalence`:
  `(randomOracleMeasure {O | PromiseQNCOracle O ⊆ PromiseQuasiOracle O} = 1) ↔
    PromiseQNC ⊆ PromiseQuasi`.
-/

public section

open scoped BigOperators ENNReal MeasureTheory
open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Complexity Cslib.Probability
open MeasureTheory ProbabilityTheory Turing Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Quasipolynomial Closure and `rsquared_with_eps` Exponent Bound -/

private lemma exists_poly_of_pt' {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f encIn encOut) :
    ∃ c d : ℕ, ∀ x : α, (encOut (f x)).length ≤ c * ((encIn x).length + 1) ^ d := by
  obtain ⟨p, hp, hle⟩ := hf.polyBounded_length
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hp
  exact ⟨c, d, fun x ↦ (hle x).trans (hcd (encIn x).length)⟩

private lemma quasiBound_comp_quasiBound (c₁ c₂ : ℕ) :
    ∃ c_tot B₀ : ℕ, ∀ n : ℕ, quasiBound c₁ (quasiBound c₂ n) ≤ quasiBound c_tot n + B₀ := by
  let c_tot := c₂ + 1 + (c₂ + 2) * c₁
  let B₀ := quasiBound c₁ (quasiBound c₂ 0)
  refine ⟨c_tot, B₀, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn; exact Nat.le_add_left _ _
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    set L := Nat.clog 2 (n + 2)
    have hL2 : 2 ≤ L := by
      have hlt : 2 ^ 1 < n + 2 := by omega
      have := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr hlt
      omega
    set q := quasiBound c₂ n
    have hq_ge2 : 2 ≤ q := by
      rw [show q = (n + 2) ^ (L ^ c₂) from quasiBound_eq c₂ n]
      have h1 : 1 ≤ L ^ c₂ := Nat.one_le_pow _ _ (by omega)
      calc 2 ≤ n + 2 := by omega
        _ = (n + 2) ^ 1 := (pow_one _).symm
        _ ≤ (n + 2) ^ (L ^ c₂) := Nat.pow_le_pow_right (by omega) h1
    have hq2 : q + 2 ≤ (n + 2) ^ (L ^ c₂ + 1) := by
      calc q + 2 ≤ 2 * q := by omega
        _ ≤ (n + 2) * q := Nat.mul_le_mul_right q (by omega)
        _ = (n + 2) ^ (L ^ c₂ + 1) := by dsimp only [q]; rw [pow_succ', quasiBound_eq]
    have hclog_q : Nat.clog 2 (q + 2) ≤ L ^ (c₂ + 2) := by
      have h1 : Nat.clog 2 (q + 2) ≤ (L ^ c₂ + 1) * L :=
        (Nat.clog_mono_right 2 hq2).trans (clog2_pow_le (n + 2) (L ^ c₂ + 1))
      have h2 : L ^ c₂ + 1 ≤ L ^ (c₂ + 1) := by
        have hpos : 1 ≤ L ^ c₂ := Nat.one_le_pow _ _ (by omega)
        calc L ^ c₂ + 1 ≤ L ^ c₂ + L ^ c₂ := Nat.add_le_add_left hpos _
          _ = 2 * L ^ c₂ := by ring
          _ ≤ L * L ^ c₂ := Nat.mul_le_mul_right _ hL2
          _ = L ^ (c₂ + 1) := (pow_succ' _ _).symm
      calc Nat.clog 2 (q + 2) ≤ (L ^ c₂ + 1) * L := h1
        _ ≤ L ^ (c₂ + 1) * L := Nat.mul_le_mul_right L h2
        _ = L ^ (c₂ + 2) := (pow_succ _ _).symm
    have hexp : (L ^ c₂ + 1) * (Nat.clog 2 (q + 2)) ^ c₁ ≤ L ^ c_tot := by
      have h2 : L ^ c₂ + 1 ≤ L ^ (c₂ + 1) := by
        have hpos : 1 ≤ L ^ c₂ := Nat.one_le_pow _ _ (by omega)
        calc L ^ c₂ + 1 ≤ 2 * L ^ c₂ := by omega
          _ ≤ L * L ^ c₂ := Nat.mul_le_mul_right _ hL2
          _ = L ^ (c₂ + 1) := (pow_succ' _ _).symm
      have h3 : (Nat.clog 2 (q + 2)) ^ c₁ ≤ L ^ ((c₂ + 2) * c₁) := by
        calc (Nat.clog 2 (q + 2)) ^ c₁ ≤ (L ^ (c₂ + 2)) ^ c₁ := Nat.pow_le_pow_left hclog_q c₁
          _ = L ^ ((c₂ + 2) * c₁) := (pow_mul _ _ _).symm
      calc (L ^ c₂ + 1) * (Nat.clog 2 (q + 2)) ^ c₁
          ≤ L ^ (c₂ + 1) * L ^ ((c₂ + 2) * c₁) := Nat.mul_le_mul h2 h3
        _ = L ^ c_tot := (pow_add _ _ _).symm
    have hle : quasiBound c₁ q ≤ quasiBound c_tot n := by
      rw [quasiBound_eq, quasiBound_eq]
      calc (q + 2) ^ ((Nat.clog 2 (q + 2)) ^ c₁)
          ≤ ((n + 2) ^ (L ^ c₂ + 1)) ^ ((Nat.clog 2 (q + 2)) ^ c₁) := Nat.pow_le_pow_left hq2 _
        _ = (n + 2) ^ ((L ^ c₂ + 1) * (Nat.clog 2 (q + 2)) ^ c₁) := (pow_mul _ _ _).symm
        _ ≤ (n + 2) ^ (L ^ c_tot) := Nat.pow_le_pow_right (by omega) hexp
    exact hle.trans (Nat.le_add_right _ _)

private def qncEtaExp (C : LayeredOracleCircuit) (n : ℕ) : ℕ :=
  93 * C.effectiveRounds ^ 2 +
    11 * C.effectiveRounds * Nat.clog 2 (100 * C.effectiveSlots * (3 * n + 6))

private lemma pt_qncEtaExp :
    ComputableInPolyTime (fun p : LayeredOracleCircuit × ℕ ↦ qncEtaExp p.1 p.2)
      (encPair encLayeredOracleCircuit encUnary) encUnary := by
  let encP := encPair encLayeredOracleCircuit encUnary
  have hC : ComputableInPolyTime (fun p : LayeredOracleCircuit × ℕ ↦ p.1) encP
      encLayeredOracleCircuit := ComputableInPolyTime.id'.fst'
  have hn : ComputableInPolyTime (fun p : LayeredOracleCircuit × ℕ ↦ p.2) encP encUnary :=
    ComputableInPolyTime.id'.snd'
  have hR := computableInPolyTime_effectiveRounds.comp hC
  have hS := computableInPolyTime_effectiveSlots.comp hC
  have h3n6 : ComputableInPolyTime (fun p : LayeredOracleCircuit × ℕ ↦ 3 * p.2 + 6) encP encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hn)
      (ComputableInPolyTime.const 6)
  have harg := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 100) hS) h3n6
  have ht1 := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 93)
    ((ComputableInPolyTime.unary_pow 2).comp hR)
  have ht2 := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 11) hR)
    (computableInPolyTime_clog2.comp harg)
  exact (ComputableInPolyTime.unary_add' ht1 ht2).of_enc_eq fun _ ↦ rfl

private lemma exists_quasiBound_qncEtaExp (F : UniformQNCOracleFamily) :
    ∃ c_eta B_eta : ℕ, ∀ n : ℕ, 2 ^ qncEtaExp (F.circuit n) n ≤ quasiBound c_eta n + B_eta := by
  obtain ⟨c₁, c₂, hD⟩ := F.polylog_depth
  obtain ⟨cs, ds, hcs⟩ := exists_poly_of_pt'
    (computableInPolyTime_effectiveSlots.comp F.computableInPolyTime_circuit)
  have hS_le : ∀ n, (F.circuit n).effectiveSlots ≤ cs * (n + 1) ^ ds := fun n ↦ by
    simpa [encUnary_apply, List.length_replicate] using hcs n
  let A := 600 * cs + ds + 4
  let C_E := 93 * (c₁ + 1) ^ 2 + 11 * (c₁ + 1) * A
  let c_eta := C_E + (2 * c₂ + 1)
  let B_eta := 2 ^ qncEtaExp (F.circuit 0) 0
  refine ⟨c_eta, B_eta, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn; exact Nat.le_add_left _ _
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    set L := Nat.clog 2 (n + 2)
    have hL2 : 2 ≤ L := by
      have hlt : 2 ^ 1 < n + 2 := by omega
      have := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr hlt
      omega
    have h1L : 1 ≤ L ^ c₂ := Nat.one_le_pow _ _ (by omega)
    have hd_le : (F.circuit n).effectiveRounds ≤ (c₁ + 1) * L ^ c₂ := by
      rw [LayeredOracleCircuit.effectiveRounds_eq]
      have hqr : (F.circuit n).queryRounds ≤ (F.circuit n).depth := by
        rw [LayeredOracleCircuit.queryRounds_eq, LayeredOracleCircuit.depth_eq]
        exact List.countP_le_length
      have hC_dep := hD n
      have hmax : max 1 (F.circuit n).queryRounds ≤ (F.circuit n).depth + 1 := by omega
      nlinarith
    have harg_le : 100 * (F.circuit n).effectiveSlots * (3 * n + 6) ≤ (n + 2) ^ A := by
      have h1 : 600 * cs + 1 ≤ (n + 2) ^ (600 * cs + 1) :=
        (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) _)
      have h2 : (n + 1) ^ ds ≤ (n + 2) ^ ds := Nat.pow_le_pow_left (by omega) ds
      have h3n : 3 * n + 6 ≤ 6 * (n + 2) := by omega
      calc 100 * (F.circuit n).effectiveSlots * (3 * n + 6)
          ≤ 100 * (cs * (n + 1) ^ ds) * (6 * (n + 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 100 (hS_le n)) h3n
        _ = 600 * cs * ((n + 1) ^ ds * (n + 2)) := by ring
        _ ≤ (600 * cs + 1) * ((n + 2) ^ ds * (n + 2)) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ h2)
        _ ≤ (n + 2) ^ (600 * cs + 1) * (n + 2) ^ (ds + 1) :=
            Nat.mul_le_mul h1 (by rw [pow_succ])
        _ = (n + 2) ^ (600 * cs + 1 + (ds + 1)) := (pow_add _ _ _).symm
        _ ≤ (n + 2) ^ A := Nat.pow_le_pow_right (by omega) (by dsimp only [A]; omega)
    have hclog_arg : Nat.clog 2 (100 * (F.circuit n).effectiveSlots * (3 * n + 6)) ≤ A * L :=
      (Nat.clog_mono_right 2 harg_le).trans (clog2_pow_le (n + 2) A)
    have hE_le : qncEtaExp (F.circuit n) n ≤ C_E * L ^ (2 * c₂ + 1) := by
      unfold qncEtaExp
      have ht1 : 93 * (F.circuit n).effectiveRounds ^ 2 ≤ 93 * (c₁ + 1) ^ 2 * L ^ (2 * c₂ + 1) := by
        have hsq : (F.circuit n).effectiveRounds ^ 2 ≤ (c₁ + 1) ^ 2 * (L ^ c₂) ^ 2 := by
          calc (F.circuit n).effectiveRounds ^ 2 ≤ ((c₁ + 1) * L ^ c₂) ^ 2 :=
                Nat.pow_le_pow_left hd_le 2
            _ = (c₁ + 1) ^ 2 * (L ^ c₂) ^ 2 := Nat.mul_pow _ _ 2
        have hpow : (L ^ c₂) ^ 2 ≤ L ^ (2 * c₂ + 1) := by
          rw [← pow_mul, mul_comm c₂ 2]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        calc 93 * (F.circuit n).effectiveRounds ^ 2
            ≤ 93 * ((c₁ + 1) ^ 2 * (L ^ c₂) ^ 2) := Nat.mul_le_mul_left 93 hsq
          _ ≤ 93 * ((c₁ + 1) ^ 2 * L ^ (2 * c₂ + 1)) :=
              Nat.mul_le_mul_left 93 (Nat.mul_le_mul_left _ hpow)
          _ = 93 * (c₁ + 1) ^ 2 * L ^ (2 * c₂ + 1) := by ring
      have ht2 : 11 * (F.circuit n).effectiveRounds *
            Nat.clog 2 (100 * (F.circuit n).effectiveSlots * (3 * n + 6)) ≤
            11 * (c₁ + 1) * A * L ^ (2 * c₂ + 1) := by
        have hpow : L ^ c₂ * L ≤ L ^ (2 * c₂ + 1) := by
          rw [← pow_succ]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        calc 11 * (F.circuit n).effectiveRounds *
              Nat.clog 2 (100 * (F.circuit n).effectiveSlots * (3 * n + 6))
            ≤ 11 * ((c₁ + 1) * L ^ c₂) * (A * L) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 11 hd_le) hclog_arg
          _ = 11 * (c₁ + 1) * A * (L ^ c₂ * L) := by ring
          _ ≤ 11 * (c₁ + 1) * A * L ^ (2 * c₂ + 1) := Nat.mul_le_mul_left _ hpow
      dsimp only [C_E]; linarith
    have hCE_L : C_E ≤ L ^ C_E :=
      (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hL2 C_E)
    have hE_pow : qncEtaExp (F.circuit n) n ≤ L ^ c_eta := by
      calc qncEtaExp (F.circuit n) n ≤ C_E * L ^ (2 * c₂ + 1) := hE_le
        _ ≤ L ^ C_E * L ^ (2 * c₂ + 1) := Nat.mul_le_mul_right _ hCE_L
        _ = L ^ c_eta := (pow_add _ _ _).symm
    have h2 : 2 ^ qncEtaExp (F.circuit n) n ≤ quasiBound c_eta n := by
      rw [quasiBound_eq]
      calc 2 ^ qncEtaExp (F.circuit n) n
          ≤ (n + 2) ^ qncEtaExp (F.circuit n) n := Nat.pow_le_pow_left (by omega) _
        _ ≤ (n + 2) ^ (L ^ c_eta) := Nat.pow_le_pow_right (by omega) hE_pow
    exact h2.trans (Nat.le_add_right _ _)

/-! ### Part 2: Single-Family Quasipolynomial Simulator and Measure-1 Boosting -/

private lemma measurable_uniformQNCOracleFamily_acceptProb (F : UniformQNCOracleFamily)
    (x : List Bool) : Measurable fun O : Oracle ↦ F.acceptProb O x := by
  have h : (fun O : Oracle ↦ F.acceptProb O x) = fun O ↦ (F.circuit x.length).acceptProb O x :=
    funext fun O ↦ F.toUniformOracleCircuitFamily.acceptProb_eq O x
  rw [h]
  exact measurable_layeredOracleCircuit_acceptProb (F.wellFormed x.length)

private lemma qnc_sim_event_measurable (F : UniformQNCOracleFamily) :
    MeasurableSet {O : Oracle |
      ∃ (c : ℕ) (M : List Bool → WordOracleComp Unit Bool),
        IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
        ∀ x : List Bool,
          (2 / 3 ≤ F.acceptProb O x → 2 / 3 ≤ oracleAcceptProb M O (padQuasi c x)) ∧
          (F.acceptProb O x ≤ 1 / 3 → oracleAcceptProb M O (padQuasi c x) ≤ 1 / 3)} := by
  let ValidCodes : Set OraclePTMCode :=
    {code | ∃ M : List Bool → WordOracleComp Unit Bool,
      IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
      ∀ O x, oracleAcceptProb M O x = code.acceptProb O x}
  have heq : {O : Oracle |
      ∃ (c : ℕ) (M : List Bool → WordOracleComp Unit Bool),
        IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
        ∀ x : List Bool,
          (2 / 3 ≤ F.acceptProb O x → 2 / 3 ≤ oracleAcceptProb M O (padQuasi c x)) ∧
          (F.acceptProb O x ≤ 1 / 3 → oracleAcceptProb M O (padQuasi c x) ≤ 1 / 3)} =
      ⋃ c : ℕ, ⋃ code ∈ ValidCodes, ⋂ x : List Bool,
        (({O : Oracle | F.acceptProb O x < 2 / 3} ∪
            {O : Oracle | 2 / 3 ≤ code.acceptProb O (padQuasi c x)}) ∩
         ({O : Oracle | 1 / 3 < F.acceptProb O x} ∪
            {O : Oracle | code.acceptProb O (padQuasi c x) ≤ 1 / 3})) := by
    ext O
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_union, not_le.symm, ValidCodes]
    constructor
    · rintro ⟨c, M, hM, hsim⟩
      obtain ⟨code, hcode⟩ := exists_oraclePTMCode_of_isOraclePPTOn hM
      refine ⟨c, code, ⟨M, hM, hcode⟩, fun x ↦ ?_⟩
      constructor
      · by_cases h : 2 / 3 ≤ F.acceptProb O x
        · exact Or.inr (hcode O (padQuasi c x) ▸ (hsim x).1 h)
        · exact Or.inl h
      · by_cases h : F.acceptProb O x ≤ 1 / 3
        · exact Or.inr (hcode O (padQuasi c x) ▸ (hsim x).2 h)
        · exact Or.inl h
    · rintro ⟨c, code, ⟨M, hM, hcode⟩, hsim⟩
      refine ⟨c, M, hM, fun x ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
      · rcases (hsim x).1 with hlt | hge
        · exact absurd h hlt
        · rwa [hcode O (padQuasi c x)]
      · rcases (hsim x).2 with hgt | hle
        · exact absurd h hgt
        · rwa [hcode O (padQuasi c x)]
  rw [heq]
  refine MeasurableSet.iUnion fun c ↦
    MeasurableSet.biUnion (Set.to_countable ValidCodes) fun code _ ↦
      MeasurableSet.iInter fun x ↦ ?_
  have hFm := measurable_uniformQNCOracleFamily_acceptProb F x
  have hCm := measurable_oraclePTMCode_acceptProb code (padQuasi c x)
  exact ((measurableSet_lt hFm measurable_const).union
    (measurableSet_le measurable_const hCm)).inter
    ((measurableSet_lt measurable_const hFm).union
    (measurableSet_le hCm measurable_const))

private lemma exists_sim_qnc_ge_two_thirds (hSub : PromiseQNC ⊆ PromiseQuasi)
    (F : UniformQNCOracleFamily) :
    ∃ (c_final : ℕ) (M : List Bool → WordOracleComp Unit Bool),
      IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
      (2 : ℝ≥0∞) / 3 ≤ randomOracleMeasure {O : Oracle |
        ∀ x : List Bool,
          (2 / 3 ≤ F.acceptProb O x → 2 / 3 ≤ oracleAcceptProb M O (padQuasi c_final x)) ∧
          (F.acceptProb O x ≤ 1 / 3 → oracleAcceptProb M O (padQuasi c_final x) ≤ 1 / 3)} := by
  obtain ⟨c₁, c₂, hD⟩ := F.polylog_depth
  obtain ⟨cQ, dec, hdec, hdec_ok⟩ :=
    exists_qnc_decider_of_subset hSub (qncRegC1 c₁ c₂) (qncRegC2 c₂)
  obtain ⟨c_reg, d_reg, hpoly_reg⟩ := exists_poly_encodeQNC_reg_bound c₁ c₂
  obtain ⟨c_exp, d_exp, hpoly_exp⟩ := exists_poly_encodeQNC_expect_bound c₁ c₂
  obtain ⟨c_st, d_st, hpoly_st⟩ := exists_poly_of_pt'
    ((computableInPolyTime_encodeQNCCircuit (qncRegC1 c₁ c₂) (qncRegC2 c₂)).comp
      ((computableInPolyTime_stripEmptyQueries.comp ComputableInPolyTime.id'.fst').prod
        ComputableInPolyTime.id'.snd'))
  obtain ⟨c_F, d_F, hpoly_F⟩ := exists_poly_of_pt' F.computableInPolyTime_circuit
  obtain ⟨c_eta, B_eta, hq_eta⟩ := exists_quasiBound_qncEtaExp F
  let d_all := max (max d_reg d_exp) d_st * max d_F 1
  let K_in := 8 * c_F + 20 * B_eta + 500
  let c_all := (c_reg + c_exp + c_st + 1) * (K_in + 1) ^ max (max d_reg d_exp) d_st
  obtain ⟨c_mid, B_mid, hqb_poly⟩ := quasiBound_comp_poly cQ c_all d_all
  obtain ⟨c_tot, B_tot0, hqb_qb⟩ := quasiBound_comp_quasiBound c_mid c_eta
  let c_final := max c_tot c_eta
  let B_final := B_tot0 + B_mid + B_eta
  let pairDec := Decoder.pair Decoder.bits Decoder.unary
  let M : List Bool → WordOracleComp Unit Bool := fun w ↦
    let p := pairDec.decode w
    let x := p.1
    let B := p.2
    let C := F.circuit x.length
    let invEta := cappedPow2 (B + B_eta) (qncEtaExp C x.length)
    simCircuitProg dec ((C, x), (invEta, 3 * x.length + 8, B + B_final))
  have hM_ppt : IsOraclePPTOn (Operation := Unit) encBits encBool M := by
    have hdecP : ComputableInPolyTime pairDec.decode encBits (encPair encBits encUnary) :=
      pairDec.computableInPolyTime
    have hx : ComputableInPolyTime (fun w : List Bool ↦ (pairDec.decode w).1) encBits encBits :=
      hdecP.fst'
    have hB : ComputableInPolyTime (fun w : List Bool ↦ (pairDec.decode w).2) encBits encUnary :=
      hdecP.snd'
    have hlen : ComputableInPolyTime (fun w : List Bool ↦ (pairDec.decode w).1.length) encBits
        encUnary := ComputableInPolyTime.length_bits.comp hx
    have hC : ComputableInPolyTime (fun w : List Bool ↦ F.circuit (pairDec.decode w).1.length)
        encBits encLayeredOracleCircuit := F.computableInPolyTime_circuit.comp hlen
    have hcap : ComputableInPolyTime (fun w : List Bool ↦ (pairDec.decode w).2 + B_eta) encBits
        encUnary := ComputableInPolyTime.unary_add' hB (ComputableInPolyTime.const B_eta)
    have hexp : ComputableInPolyTime
        (fun w : List Bool ↦ qncEtaExp (F.circuit (pairDec.decode w).1.length)
          (pairDec.decode w).1.length) encBits encUnary :=
      pt_qncEtaExp.comp (hC.prod hlen)
    have hinv : ComputableInPolyTime
        (fun w : List Bool ↦ cappedPow2 ((pairDec.decode w).2 + B_eta)
          (qncEtaExp (F.circuit (pairDec.decode w).1.length) (pairDec.decode w).1.length))
        encBits encUnary := computableInPolyTime_cappedPow2.comp (hcap.prod hexp)
    have hconf : ComputableInPolyTime (fun w : List Bool ↦ 3 * (pairDec.decode w).1.length + 8)
        encBits encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hlen)
        (ComputableInPolyTime.const 8)
    have hbud : ComputableInPolyTime (fun w : List Bool ↦ (pairDec.decode w).2 + B_final)
        encBits encUnary := ComputableInPolyTime.unary_add' hB (ComputableInPolyTime.const B_final)
    exact (isOraclePPTOn_simCircuitProg hdec).preprocess
      ((hC.prod hx).prod (hinv.prod (hconf.prod hbud)))
  refine ⟨c_final, M, hM_ppt, ?_⟩
  let FailX (x : List Bool) : Set Oracle :=
    {O : Oracle |
      (2 / 3 ≤ F.acceptProb O x ∧ oracleAcceptProb M O (padQuasi c_final x) < 2 / 3) ∨
      (F.acceptProb O x ≤ 1 / 3 ∧ 1 / 3 < oracleAcceptProb M O (padQuasi c_final x))}
  have hfail_x : ∀ x : List Bool,
      randomOracleMeasure (FailX x) ≤
        ENNReal.ofReal ((5 : ℝ) ^ (-((x.length + 1 : ℕ) : ℤ))) := by
    intro x
    set n := x.length
    set C := F.circuit n
    obtain ⟨invEta, hinvEta_eq⟩ : ∃ v : ℕ, v = 2 ^ qncEtaExp C n := ⟨_, rfl⟩
    set B := quasiBound c_final n
    set budget := B + B_final
    have hCwf : C.WellFormed n := F.wellFormed n
    have hCD : C.depth ≤ c₁ * (Nat.clog 2 (C.width + 2)) ^ c₂ := by
      have hnW : n ≤ C.width := ((LayeredOracleCircuit.wellFormed_iff n C).mp hCwf).1
      exact (hD n).trans (Nat.mul_le_mul_left c₁
        (Nat.pow_le_pow_left (Nat.clog_mono_right 2 (by omega)) c₂))
    have hqb_mono_c : quasiBound c_eta n ≤ B := by
      dsimp only [B]; rw [quasiBound_eq, quasiBound_eq]
      exact Nat.pow_le_pow_right (by omega)
        (Nat.pow_le_pow_right (Nat.clog_pos one_lt_two (by omega)) (le_max_right _ _))
    have hqb_tot_le : quasiBound c_tot n ≤ B := by
      dsimp only [B]; rw [quasiBound_eq, quasiBound_eq]
      exact Nat.pow_le_pow_right (by omega)
        (Nat.pow_le_pow_right (Nat.clog_pos one_lt_two (by omega)) (le_max_left _ _))
    have hcap_eq : cappedPow2 (B + B_eta) (qncEtaExp C n) = invEta := by
      rw [hinvEta_eq, cappedPow2_eq, min_eq_right]
      exact (hq_eta n).trans (Nat.add_le_add_right hqb_mono_c B_eta)
    have hM_eval : M (padQuasi c_final x) =
        simCircuitProg dec ((C, x), (invEta, 3 * n + 8, budget)) := by
      dsimp only [M]
      have hdec_eq : pairDec.decode (padQuasi c_final x) = (x, B) := by
        rw [padQuasi_eq]; exact pairDec.decode_enc (x, B)
      rw [hdec_eq]
      dsimp only
      rw [hcap_eq]
    have hQ_ge_n1 : n + 1 ≤ quasiBound c_eta n := by
      rw [quasiBound_eq]
      have h1 : 1 ≤ (Nat.clog 2 (n + 2)) ^ c_eta :=
        Nat.one_le_pow _ _ (Nat.clog_pos one_lt_two (by omega))
      calc n + 1 ≤ n + 2 := by omega
        _ = (n + 2) ^ 1 := (pow_one _).symm
        _ ≤ (n + 2) ^ ((Nat.clog 2 (n + 2)) ^ c_eta) := Nat.pow_le_pow_right (by omega) h1
    have hQ_ge1 : 1 ≤ quasiBound c_eta n := le_trans (by omega) hQ_ge_n1
    have hlen_core : (encPair encRegCoreIn encUnary (((C, x), (invEta, 3 * n + 8)), 100)).length ≤
        K_in * (quasiBound c_eta n + 1) ^ max d_F 1 := by
      have hC_len : (encLayeredOracleCircuit C).length ≤ c_F * (n + 1) ^ d_F := by
        simpa [encUnary_apply, List.length_replicate] using hpoly_F n
      have hC_len' : (encLayeredOracleCircuit C).length ≤
          c_F * (quasiBound c_eta n + 1) ^ max d_F 1 := by
        calc (encLayeredOracleCircuit C).length ≤ c_F * (n + 1) ^ d_F := hC_len
          _ ≤ c_F * (quasiBound c_eta n + 1) ^ d_F :=
              Nat.mul_le_mul_left c_F (Nat.pow_le_pow_left (by omega) d_F)
          _ ≤ c_F * (quasiBound c_eta n + 1) ^ max d_F 1 :=
              Nat.mul_le_mul_left c_F (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      have hQ_pow : quasiBound c_eta n + 1 ≤ (quasiBound c_eta n + 1) ^ max d_F 1 :=
        (pow_one _).symm.trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      have h1_pow : 1 ≤ (quasiBound c_eta n + 1) ^ max d_F 1 := Nat.one_le_pow _ _ (by omega)
      have hinv_le : invEta ≤ quasiBound c_eta n + B_eta := hinvEta_eq ▸ hq_eta n
      have hxn : x.length = n := rfl
      dsimp only [K_in]
      simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate, hxn]
      nlinarith
    have hlen_reg_in : (encRegCoreIn ((C, x), (invEta, 3 * n + 8))).length ≤
        K_in * (quasiBound c_eta n + 1) ^ max d_F 1 := by
      have h1 : (encRegCoreIn ((C, x), (invEta, 3 * n + 8))).length ≤
          (encPair encRegCoreIn encUnary (((C, x), (invEta, 3 * n + 8)), 100)).length := by
        simp only [length_encPair]; omega
      exact h1.trans hlen_core
    have hlen_cx : (encPair encLayeredOracleCircuit encBits (C, x)).length ≤
        K_in * (quasiBound c_eta n + 1) ^ max d_F 1 := by
      have h1 : (encPair encLayeredOracleCircuit encBits (C, x)).length ≤
          (encRegCoreIn ((C, x), (invEta, 3 * n + 8))).length := by
        simp only [length_encPair]; omega
      exact h1.trans hlen_reg_in
    have hbud_of_le : ∀ L : ℕ, L ≤ c_all * (quasiBound c_eta n + 1) ^ d_all →
        quasiBound cQ L ≤ budget := fun L hL ↦ by
      calc quasiBound cQ L
          ≤ quasiBound cQ (c_all * (quasiBound c_eta n + 1) ^ d_all) := quasiBound_mono hL
        _ ≤ quasiBound c_mid (quasiBound c_eta n) + B_mid := hqb_poly (quasiBound c_eta n)
        _ ≤ (quasiBound c_tot n + B_tot0) + B_mid := Nat.add_le_add_right (hqb_qb n) B_mid
        _ ≤ budget := by dsimp only [budget, B_final]; omega
    have hpoly_lift : ∀ (c' d' m : ℕ), c' ≤ c_reg + c_exp + c_st + 1 →
        d' ≤ max (max d_reg d_exp) d_st →
        m ≤ K_in * (quasiBound c_eta n + 1) ^ max d_F 1 →
        c' * (m + 1) ^ d' ≤ c_all * (quasiBound c_eta n + 1) ^ d_all := fun c' d' m hc' hd' hm ↦ by
      have h1_pow : 1 ≤ (quasiBound c_eta n + 1) ^ max d_F 1 := Nat.one_le_pow _ _ (by omega)
      have hm1 : m + 1 ≤ (K_in + 1) * (quasiBound c_eta n + 1) ^ max d_F 1 := by nlinarith
      have hd1 : 1 ≤ (K_in + 1) * (quasiBound c_eta n + 1) ^ max d_F 1 := by
        have : 1 ≤ K_in + 1 := Nat.succ_pos _; nlinarith
      calc c' * (m + 1) ^ d'
          ≤ (c_reg + c_exp + c_st + 1) *
              ((K_in + 1) * (quasiBound c_eta n + 1) ^ max d_F 1) ^ d' :=
            Nat.mul_le_mul hc' (Nat.pow_le_pow_left hm1 d')
        _ ≤ (c_reg + c_exp + c_st + 1) *
              ((K_in + 1) * (quasiBound c_eta n + 1) ^ max d_F 1) ^ max (max d_reg d_exp) d_st :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd1 hd')
        _ = c_all * (quasiBound c_eta n + 1) ^ d_all := by
            dsimp only [c_all, d_all]
            rw [Nat.mul_pow, ← pow_mul, mul_assoc, mul_comm (max d_F 1)]
    set δ₂ : ℝ := (1 / 9 : ℝ) * (5 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))
    have hδ₂_pos : 0 < δ₂ := by positivity
    have hinv1 : 1 ≤ invEta := hinvEta_eq ▸ Nat.one_le_pow _ _ two_pos
    have hbound := simCircuitProg_fail_prob_le (dec := dec) hCwf (invEta := invEta)
      (conf := 3 * n + 8) (budget := budget) hinv1
      (fun _ ↦ by
        have hSwf := wellFormed_stripEmptyQueries hCwf
        have hSdep := depth_stripEmptyQueries_polylog hCD
        have hSlen : (encodeQNCCircuit (qncRegC1 c₁ c₂) (qncRegC2 c₂)
            (stripEmptyQueries C) x).length ≤ c_all * (quasiBound c_eta n + 1) ^ d_all := by
          have h1 := hpoly_st (C, x)
          simp only [encBits_apply] at h1
          exact h1.trans (hpoly_lift c_st d_st _ (by omega) (le_max_right _ _) hlen_cx)
        exact hdec_ok (stripEmptyQueries C) x budget hSwf hSdep (hbud_of_le _ hSlen))
      (fun hpos π hπlen _ hπeach aBits bBits r j words idx hidx ↦ by
        intro A
        have hRwf := wellFormed_restrictCircuit hCwf π
        have hPwf := wellFormed_prefixIntervalCircuit hRwf r.val j.val aBits bBits
        have hclen : ((List.ofFn words).map List.ofFn).length =
            2 * ((prefixIntervalCircuit (restrictCircuit C π) x r.val j.val aBits
              bBits).effectiveRounds *
              (prefixIntervalCircuit (restrictCircuit C π) x r.val j.val aBits
              bBits).effectiveSlots) := by simp
        have hHwf := wellFormed_substHashCircuit hPwf (trinomialLimb_pos _)
          (le_two_mul_trinomialLimb _) ((List.ofFn words).map List.ofFn)
        have hAwf : A.WellFormed 0 := wellFormed_qncAmplify (x := []) hHwf _ _
        have hk1 : 1 ≤ estAmpCopies (2 * max ((restrictCircuit C π).effectiveRounds *
            (restrictCircuit C π).effectiveSlots * max (4 * max invEta 1) 1) 1) := by
          simp only [estAmpCopies_eq, estGrid_eq]
          have := le_max_right (2 * max ((restrictCircuit C π).effectiveRounds *
            (restrictCircuit C π).effectiveSlots * max (4 * max invEta 1) 1) 1) 1
          nlinarith
        have hℓ1 : 1 ≤ (idx + 1) * (8 * estGrid (2 * max ((restrictCircuit C π).effectiveRounds *
            (restrictCircuit C π).effectiveSlots * max (4 * max invEta 1) 1) 1)) := by
          simp only [estGrid_eq]
          have := le_max_right (2 * max ((restrictCircuit C π).effectiveRounds *
            (restrictCircuit C π).effectiveSlots * max (4 * max invEta 1) 1) 1) 1
          nlinarith
        have hAdep : A.depth ≤ qncRegC1 c₁ c₂ * (Nat.clog 2 (A.width + 2)) ^ qncRegC2 c₂ :=
          depth_qncReg_pipeline_polylog hCwf hpos hCD hπeach r.val j.val aBits bBits
            hclen hk1 hℓ1
        have hAlen := (hpoly_reg C x invEta (3 * n + 8) hCwf hinv1 π hπlen hπeach aBits bBits r j
          words idx hidx).trans (hpoly_lift c_reg d_reg _ (by omega)
            (le_trans (le_max_left _ _) (le_max_left _ _)) hlen_reg_in)
        exact hdec_ok A [] budget hAwf hAdep (hbud_of_le _ hAlen))
      (fun hpos π hπlen _ hπeach words idx hidx ↦ by
        intro A
        have hRwf := wellFormed_restrictCircuit hCwf π
        have hclen : ((List.ofFn words).map List.ofFn).length =
            2 * ((restrictCircuit C π).effectiveRounds * (restrictCircuit C π).effectiveSlots) := by
          simp
        have hHwf := wellFormed_substHashCircuit hRwf (trinomialLimb_pos _)
          (le_two_mul_trinomialLimb _) ((List.ofFn words).map List.ofFn)
        have hAwf : A.WellFormed 0 := wellFormed_qncAmplify (x := x) hHwf _ _
        have hk1 : 1 ≤ estAmpCopies (2 * max 100 1) := by
          simp only [estAmpCopies_eq, estGrid_eq]; norm_num
        have hℓ1 : 1 ≤ (idx + 1) * (8 * estGrid (2 * max 100 1)) :=
          Nat.mul_pos (Nat.succ_pos idx) (by simp only [estGrid_eq]; norm_num)
        have hAdep : A.depth ≤ qncRegC1 c₁ c₂ * (Nat.clog 2 (A.width + 2)) ^ qncRegC2 c₂ :=
          depth_qncExpect_pipeline_polylog hCwf hpos hCD hπeach hclen hk1 hℓ1
        have hAlen := (hpoly_exp C x invEta 100 (3 * n + 8) hinv1 (by norm_num) π hπlen hπeach
          words idx hidx).trans (hpoly_lift c_exp d_exp _ (by omega)
            (le_trans (le_max_right _ _) (le_max_left _ _)) hlen_core)
        exact hdec_ok A [] budget hAwf hAdep (hbud_of_le _ hAlen))
      hδ₂_pos.le
      (fun _ π _ _ _ hreg ↦ by
        set A := (C.toParallelQuantumAlg x).restrictAlg (restrictionOfList C.queryWidth π)
        have hd : 1 ≤ C.effectiveRounds := by rw [C.effectiveRounds_eq]; omega
        have ht : 1 ≤ C.effectiveSlots := by rw [C.effectiveSlots_eq]; omega
        refine rsquared_with_eps A hd ht (by norm_num : (0 : ℝ) < 1 / 100) hδ₂_pos ?_ hreg
        rw [show min (1 : ℝ) (1 / 100) = 1 / 100 by norm_num]
        have hlog := log_nine_mul_five_pow_le n
        have hbase_le : (C.effectiveSlots : ℝ) * max 1 (Real.log (1 / δ₂)) / (1 / 100 : ℝ) ≤
            (2 : ℝ) ^ Nat.clog 2 (100 * C.effectiveSlots * (3 * n + 6)) := by
          have h1 : (C.effectiveSlots : ℝ) * max 1 (Real.log (1 / δ₂)) / (1 / 100 : ℝ) ≤
              ((100 * C.effectiveSlots * (3 * n + 6) : ℕ) : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) C.effectiveSlots)
            dsimp only [δ₂]
            push_cast at hmul ⊢; linarith
          have h2 : ((100 * C.effectiveSlots * (3 * n + 6) : ℕ) : ℝ) ≤
              (2 : ℝ) ^ Nat.clog 2 (100 * C.effectiveSlots * (3 * n + 6)) := by
            exact_mod_cast Nat.le_pow_clog one_lt_two (100 * C.effectiveSlots * (3 * n + 6))
          exact h1.trans h2
        have hbase_pos : 0 < (C.effectiveSlots : ℝ) * max 1 (Real.log (1 / δ₂)) / (1 / 100 : ℝ) :=
          div_pos (mul_pos (Nat.cast_pos.mpr ht) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
            (by norm_num)
        have hR_eq : (2 : ℝ) ^ (-(93 * (C.effectiveRounds : ℤ) ^ 2)) *
            ((C.effectiveSlots : ℝ) * max 1 (Real.log (1 / δ₂)) / (1 / 100 : ℝ)) ^
              (-(11 * (C.effectiveRounds : ℤ))) =
            ((2 : ℝ) ^ (93 * C.effectiveRounds ^ 2) *
              ((C.effectiveSlots : ℝ) * max 1 (Real.log (1 / δ₂)) / (1 / 100 : ℝ)) ^
                (11 * C.effectiveRounds))⁻¹ := by
          rw [zpow_neg, zpow_neg, mul_inv,
            show (93 * (C.effectiveRounds : ℤ) ^ 2) = ((93 * C.effectiveRounds ^ 2 : ℕ) : ℤ) by
              push_cast; ring,
            show (11 * (C.effectiveRounds : ℤ)) = ((11 * C.effectiveRounds : ℕ) : ℤ) by
              push_cast; ring,
            zpow_natCast, zpow_natCast]
        rw [hR_eq, one_div]
        refine inv_anti₀ (mul_pos (by positivity) (pow_pos hbase_pos _)) ?_
        calc (2 : ℝ) ^ (93 * C.effectiveRounds ^ 2) *
              ((C.effectiveSlots : ℝ) * max 1 (Real.log (1 / δ₂)) / (1 / 100 : ℝ)) ^
                (11 * C.effectiveRounds)
            ≤ (2 : ℝ) ^ (93 * C.effectiveRounds ^ 2) *
              ((2 : ℝ) ^ Nat.clog 2 (100 * C.effectiveSlots * (3 * n + 6))) ^
                (11 * C.effectiveRounds) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_pos.le hbase_le _) (by positivity)
          _ = (invEta : ℝ) := by
              rw [hinvEta_eq]
              dsimp only [qncEtaExp]
              rw [← pow_mul, ← pow_add, mul_comm (Nat.clog 2 _)]
              push_cast; rfl)
    have hfail_eq : FailX x = {O : Oracle |
        (2 / 3 ≤ C.acceptProb O x ∧
          oracleAcceptProb (fun _ ↦ simCircuitProg dec ((C, x), (invEta, 3 * n + 8, budget))) O x <
            2 / 3) ∨
        (C.acceptProb O x ≤ 1 / 3 ∧
          1 / 3 < oracleAcceptProb
            (fun _ ↦ simCircuitProg dec ((C, x), (invEta, 3 * n + 8, budget))) O x)} := by
      ext O
      simp only [FailX, Set.mem_ofPred_eq, UniformOracleCircuitFamily.acceptProb_eq,
        oracleAcceptProb_eq, hM_eval, C, n]
    rw [hfail_eq]
    refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
    have hhalf := half_pow_le_ninth_five_pow n
    dsimp only [δ₂]
    linarith
  have hunion_le : randomOracleMeasure (⋃ x : List Bool, FailX x) ≤ (3 : ℝ≥0∞)⁻¹ := by
    have hre : (⋃ x : List Bool, FailX x) =
        ⋃ n : ℕ, ⋃ w : Fin n → Bool, FailX (List.ofFn w) := by
      ext O; simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨x, hx⟩; exact ⟨x.length, fun i ↦ x[i.val], by simpa using hx⟩
      · rintro ⟨n, w, hw⟩; exact ⟨List.ofFn w, hw⟩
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
        (2 / 3 ≤ F.acceptProb O x → 2 / 3 ≤ oracleAcceptProb M O (padQuasi c_final x)) ∧
        (F.acceptProb O x ≤ 1 / 3 → oracleAcceptProb M O (padQuasi c_final x) ≤ 1 / 3)} =
      (⋃ x : List Bool, FailX x)ᶜ := by
    ext O
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, FailX, not_exists, not_or,
      not_and, not_lt]
  obtain ⟨code, hcode⟩ := exists_oraclePTMCode_of_isOraclePPTOn hM_ppt
  have hmeas_union : MeasurableSet (⋃ x : List Bool, FailX x) := by
    refine MeasurableSet.iUnion fun x ↦ ?_
    have hFm := measurable_uniformQNCOracleFamily_acceptProb F x
    have hMm : Measurable fun O : Oracle ↦ oracleAcceptProb M O (padQuasi c_final x) := by
      have : (fun O ↦ oracleAcceptProb M O (padQuasi c_final x)) =
          fun O ↦ code.acceptProb O (padQuasi c_final x) := funext fun O ↦ hcode O _
      rw [this]; exact measurable_oraclePTMCode_acceptProb code _
    exact ((measurableSet_le measurable_const hFm).inter
      (measurableSet_lt hMm measurable_const)).union
      ((measurableSet_le hFm measurable_const).inter
      (measurableSet_lt measurable_const hMm))
  rw [hcomp_eq, measure_compl hmeas_union (measure_ne_top _ _), measure_univ]
  calc (2 : ℝ≥0∞) / 3
      = 1 - (3 : ℝ≥0∞)⁻¹ := by
        rw [show (1 : ℝ≥0∞) = (3 : ℝ≥0∞) / 3 from (ENNReal.div_self (by norm_num) (by simp)).symm,
          show (3 : ℝ≥0∞)⁻¹ = 1 / 3 from (one_div 3).symm,
          ← ENNReal.sub_div fun _ _ ↦ by norm_num,
          show (3 : ℝ≥0∞) - 1 = 2 from by
            rw [show (3 : ℝ≥0∞) = (2 : ℝ≥0∞) + 1 by norm_num,
              ENNReal.add_sub_cancel_right (by simp)]]
    _ ≤ 1 - randomOracleMeasure (⋃ x : List Bool, FailX x) := tsub_le_tsub_left hunion_le 1

private lemma exists_measurable_ae_qnc_sub_quasi (hSub : PromiseQNC ⊆ PromiseQuasi) :
    ∃ G : Set Oracle, MeasurableSet G ∧ randomOracleMeasure G = 1 ∧
      G ⊆ {O : Oracle | PromiseQNCOracle O ⊆ PromiseQuasiOracle O} := by
  let S := {f : ℕ → LayeredOracleCircuit | ∃ F : UniformQNCOracleFamily, F.circuit = f}
  have hS_cnt : Set.Countable S := countable_uniformQNCOracleFamily_circuits
  have hfam_one : ∀ F : UniformQNCOracleFamily,
      randomOracleMeasure {O : Oracle |
        ∃ (c : ℕ) (M : List Bool → WordOracleComp Unit Bool),
          IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
          ∀ x : List Bool,
            (2 / 3 ≤ F.acceptProb O x → 2 / 3 ≤ oracleAcceptProb M O (padQuasi c x)) ∧
            (F.acceptProb O x ≤ 1 / 3 → oracleAcceptProb M O (padQuasi c x) ≤ 1 / 3)} = 1 := by
    intro F
    refine randomOracleMeasure_eq_one_of_cylinder_boost (qnc_sim_event_measurable F) fun S' v ↦ ?_
    let Fv := restrictUniformQNCFamily F (patchOfAtom S' v)
    obtain ⟨cf, Mv, hMv_ppt, hMv_ge⟩ := exists_sim_qnc_ge_two_thirds hSub Fv
    obtain ⟨code, hcode⟩ := exists_oraclePTMCode_of_isOraclePPTOn hMv_ppt
    refine ⟨_, ?_, hMv_ge, fun u O hOv hO' ↦ ?_⟩
    · have hEqSet : {O' : Oracle |
          ∀ x : List Bool,
            (2 / 3 ≤ Fv.acceptProb O' x → 2 / 3 ≤ oracleAcceptProb Mv O' (padQuasi cf x)) ∧
            (Fv.acceptProb O' x ≤ 1 / 3 → oracleAcceptProb Mv O' (padQuasi cf x) ≤ 1 / 3)} =
          ⋂ x : List Bool,
            (({O' : Oracle | Fv.acceptProb O' x < 2 / 3} ∪
                {O' : Oracle | 2 / 3 ≤ code.acceptProb O' (padQuasi cf x)}) ∩
             ({O' : Oracle | 1 / 3 < Fv.acceptProb O' x} ∪
                {O' : Oracle | code.acceptProb O' (padQuasi cf x) ≤ 1 / 3})) := by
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
      have hFm := measurable_uniformQNCOracleFamily_acceptProb Fv x
      have hCm := measurable_oraclePTMCode_acceptProb code (padQuasi cf x)
      exact ((measurableSet_lt hFm measurable_const).union
        (measurableSet_le measurable_const hCm)).inter
        ((measurableSet_lt measurable_const hFm).union
        (measurableSet_le hCm measurable_const))
    · refine ⟨cf, patchOracleProg (patchOfAtom S' u) Mv, isOraclePPTOn_patchOracleProg _ hMv_ppt,
        fun x ↦ ?_⟩
      obtain ⟨hpu, hpv⟩ := restrictOracleList_patchOfAtom_flipAtom S' v u hOv
      have hF_eq : Fv.acceptProb (flipAtom S' v u O) x = F.acceptProb O x := by
        rw [acceptProb_restrictUniformQNCFamily F (nodup_patchOfAtom S' v), hpv]
      have hM_eq : oracleAcceptProb (patchOracleProg (patchOfAtom S' u) Mv) O (padQuasi cf x) =
          oracleAcceptProb Mv (flipAtom S' v u O) (padQuasi cf x) := by
        rw [oracleAcceptProb_patchOracleProg, hpu]
      rw [hM_eq, ← hF_eq]
      exact hO' x
  have : Countable S := Set.countable_coe_iff.mp hS_cnt
  let G : Set Oracle :=
    ⋂ f : S,
      {O : Oracle |
        ∃ (c : ℕ) (M : List Bool → WordOracleComp Unit Bool),
          IsOraclePPTOn (Operation := Unit) encBits encBool M ∧
          ∀ x : List Bool,
            (2 / 3 ≤ f.2.choose.acceptProb O x → 2 / 3 ≤ oracleAcceptProb M O (padQuasi c x)) ∧
            (f.2.choose.acceptProb O x ≤ 1 / 3 → oracleAcceptProb M O (padQuasi c x) ≤ 1 / 3)}
  have hG_meas : MeasurableSet G :=
    MeasurableSet.iInter fun f ↦ qnc_sim_event_measurable f.2.choose
  have hcompl_zero : randomOracleMeasure Gᶜ = 0 := by
    rw [show Gᶜ = ⋃ f : S, _ from Set.compl_iInter _]
    refine measure_iUnion_null fun f ↦ ?_
    rw [measure_compl (qnc_sim_event_measurable f.2.choose) (measure_ne_top _ _), measure_univ,
      hfam_one f.2.choose, tsub_self]
  have hG_one : randomOracleMeasure G = 1 := by
    have hcomp := measure_compl hG_meas (measure_ne_top randomOracleMeasure _)
    rw [hcompl_zero, measure_univ] at hcomp
    exact le_antisymm
      (by rw [← measure_univ (μ := randomOracleMeasure)]; exact measure_mono (Set.subset_univ _))
      (tsub_eq_zero_iff_le.mp hcomp.symm)
  refine ⟨G, hG_meas, hG_one, fun O hO L hL ↦ ?_⟩
  obtain ⟨F, hyes, hno⟩ := mem_PromiseQNCOracle_iff.mp hL
  let f : S := ⟨F.circuit, F, rfl⟩
  obtain ⟨c, M, hM, hsim⟩ := Set.mem_iInter.mp hO f
  have hacc_eq : ∀ x : List Bool, f.2.choose.acceptProb O x = F.acceptProb O x := fun x ↦ by
    rw [UniformOracleCircuitFamily.acceptProb_eq, UniformOracleCircuitFamily.acceptProb_eq,
      f.2.choose_spec]
  refine mem_PromiseQuasiOracle_iff.mpr ⟨c, M, hM, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (hsim x).1 (by rw [hacc_eq x]; exact hyes x hx)
  · exact (hsim x).2 (by rw [hacc_eq x]; exact hno x hx)

/-! ### Part 3: Headline Theorems (`thm:QNC equivalence`) -/

/-- Containment form of `thm:QNC equivalence` (unconditional): `PromiseQNC^O ⊆ PromiseQuasi^O`
holds with probability `1` over a random oracle `O` if and only if `PromiseQNC ⊆ PromiseQuasi`. -/
theorem qnc_random_oracle_subset_equivalence :
    (randomOracleMeasure {O : Oracle | PromiseQNCOracle O ⊆ PromiseQuasiOracle O} = 1) ↔
      PromiseQNC ⊆ PromiseQuasi := by
  constructor
  · intro h1
    by_contra hnot
    obtain ⟨L, hL_qnc, hL_not_q⟩ : ∃ L, L ∈ PromiseQNC ∧ L ∉ PromiseQuasi := by
      by_contra hall; push Not at hall
      exact hnot fun L hL ↦ hall L hL
    have hsub : {O : Oracle | PromiseQNCOracle O ⊆ PromiseQuasiOracle O} ⊆
        {O : Oracle | L ∈ PromiseQuasiOracle O} := fun O hO ↦
      hO (PromiseQNC_subset_PromiseQNCOracle O hL_qnc)
    have h0 := measure_mono_null hsub (not_mem_PromiseQuasiOracle_ae hL_not_q)
    rw [h1] at h0; norm_num at h0
  · intro hSub
    obtain ⟨G, _, hG_one, hG_sub⟩ := exists_measurable_ae_qnc_sub_quasi hSub
    exact le_antisymm
      (by rw [← measure_univ (μ := randomOracleMeasure)]; exact measure_mono (Set.subset_univ _))
      (hG_one ▸ measure_mono hG_sub)

/-- **Theorem (`thm:QNC equivalence`, `oracle-implications.tex:194`, `intro.tex:288-291`)**:
unconditionally, `PromiseQNC^O ⊈ PromiseQuasi^O` holds with probability `1` over a random oracle
`O` if and only if `PromiseQNC ⊈ PromiseQuasi`. -/
theorem qnc_random_oracle_equivalence :
    (randomOracleMeasure {O : Oracle | ¬ (PromiseQNCOracle O ⊆ PromiseQuasiOracle O)} = 1) ↔
      ¬ (PromiseQNC ⊆ PromiseQuasi) := by
  constructor
  · intro hne1 hSub
    obtain ⟨G, hG_meas, hG_one, hG_sub⟩ := exists_measurable_ae_qnc_sub_quasi hSub
    have hsub : {O : Oracle | ¬ (PromiseQNCOracle O ⊆ PromiseQuasiOracle O)} ⊆ Gᶜ :=
      fun O hO hG ↦ hO (hG_sub hG)
    have h0 : randomOracleMeasure Gᶜ = 0 := by
      rw [measure_compl hG_meas (measure_ne_top _ _), measure_univ, hG_one, tsub_self]
    have hzero := measure_mono_null hsub h0
    rw [hne1] at hzero; norm_num at hzero
  · intro hnot
    obtain ⟨L, hL_qnc, hL_not_q⟩ : ∃ L, L ∈ PromiseQNC ∧ L ∉ PromiseQuasi := by
      by_contra hall; push Not at hall
      exact hnot fun L hL ↦ hall L hL
    have hzero : randomOracleMeasure {O : Oracle | L ∈ PromiseQuasiOracle O} = 0 :=
      not_mem_PromiseQuasiOracle_ae hL_not_q
    have hsub : {O : Oracle | L ∉ PromiseQuasiOracle O} ⊆
        {O : Oracle | ¬ (PromiseQNCOracle O ⊆ PromiseQuasiOracle O)} := fun O hO hsub' ↦
      hO (hsub' (PromiseQNC_subset_PromiseQNCOracle O hL_qnc))
    have hcompl1 : randomOracleMeasure {O : Oracle | L ∉ PromiseQuasiOracle O} = 1 := by
      have h1 : randomOracleMeasure {O : Oracle | L ∈ PromiseQuasiOracle O} +
          randomOracleMeasure {O : Oracle | L ∉ PromiseQuasiOracle O} ≥ 1 := by
        calc (1 : ℝ≥0∞) = randomOracleMeasure Set.univ := measure_univ.symm
          _ = randomOracleMeasure ({O | L ∈ PromiseQuasiOracle O} ∪
              {O | L ∉ PromiseQuasiOracle O}) := by congr 1; ext O; simp [em]
          _ ≤ randomOracleMeasure {O | L ∈ PromiseQuasiOracle O} +
              randomOracleMeasure {O | L ∉ PromiseQuasiOracle O} := measure_union_le _ _
      rw [hzero, zero_add] at h1
      exact le_antisymm
        (by rw [← measure_univ (μ := randomOracleMeasure)]; exact measure_mono (Set.subset_univ _))
        h1
    exact le_antisymm
      (by rw [← measure_univ (μ := randomOracleMeasure)]; exact measure_mono (Set.subset_univ _))
      (hcompl1 ▸ measure_mono hsub)

end Papers.arxiv_2608_19158
