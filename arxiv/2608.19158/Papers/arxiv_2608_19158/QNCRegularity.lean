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

public import Papers.arxiv_2608_19158.AlgorithmicRegularity

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.List.GetD

/-!
# Polylogarithmic-Depth Algorithmic Regularity (`claim:QNC-regularity`)

This module proves unconditional polylogarithmic-depth preservation through the restriction,
prefix-interval, polynomial-hash substitution, and parallel threshold-amplification compilers,
establishes quasipolynomial budget closure under polynomial input expansion, and instantiates
`algorithmicRegularityProg` under `PromiseQNC ⊆ PromiseQuasi` to prove Claim
`claim:QNC-regularity` (`oracle-implications.tex:147-150`) of `arXiv:2608.19158` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_19158.stripEmptyQueries`: removes empty oracle-query layers from a
  zero-slot `LayeredOracleCircuit` to obtain a plain `LayeredCircuit` of identical behavior.
* `Papers.arxiv_2608_19158.qncRegC1`, `qncRegC2`: explicit polylogarithmic-depth constants
  covering both the regularity-finder (`restrictCircuit` → `prefixIntervalCircuit` →
  `substHashCircuit` → `qncAmplify`) and expectation-estimation (`restrictCircuit` →
  `substHashCircuit` → `qncAmplify`) pipelines.

## Main results

* `Papers.arxiv_2608_19158.quasiBound_comp_poly`: quasipolynomial bounds absorb polynomial input
  growth up to an additive constant `B₀` handling the `n = 0` base case.
* `Papers.arxiv_2608_19158.depth_qncReg_pipeline_polylog`,
  `Papers.arxiv_2608_19158.depth_qncExpect_pipeline_polylog`: unconditional polylogarithmic-depth
  preservation through both QNC simulation pipelines.
* `Papers.arxiv_2608_19158.exists_poly_encodeQNC_reg_bound`,
  `Papers.arxiv_2608_19158.exists_poly_encodeQNC_expect_bound`: uniform polynomial upper bounds on
  the `encodeQNCCircuit` length of every intermediate amplified circuit queried by
  `algorithmicRegularityProg` and `approxExpectProg`.
* `Papers.arxiv_2608_19158.claim_QNC_regularity`: formal statement of Claim
  `claim:QNC-regularity` (`oracle-implications.tex:147-150`).
-/

public section

open scoped BigOperators ENNReal
open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Complexity Cslib.Probability
open Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Elementary `Nat.clog 2` and `quasiBound` Closure Lemmas -/

lemma clog2_mul_le (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · rw [Nat.clog_le_iff_le_pow one_lt_two, pow_add]
      exact Nat.mul_le_mul (Nat.le_pow_clog one_lt_two a) (Nat.le_pow_clog one_lt_two b)

lemma clog2_pow_le (a k : ℕ) : Nat.clog 2 (a ^ k) ≤ k * Nat.clog 2 a := by
  rw [Nat.clog_le_iff_le_pow one_lt_two, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two a) k

lemma clog2_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  rw [Nat.clog_le_iff_le_pow one_lt_two]
  exact Nat.lt_two_pow_self.le

lemma quasiBound_mono {c n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : quasiBound c n₁ ≤ quasiBound c n₂ := by
  rw [quasiBound_eq, quasiBound_eq]
  have h1 : n₁ + 2 ≤ n₂ + 2 := by omega
  have h2 : (Nat.clog 2 (n₁ + 2)) ^ c ≤ (Nat.clog 2 (n₂ + 2)) ^ c :=
    Nat.pow_le_pow_left (Nat.clog_mono_right 2 h1) c
  calc (n₁ + 2) ^ ((Nat.clog 2 (n₁ + 2)) ^ c)
      ≤ (n₂ + 2) ^ ((Nat.clog 2 (n₁ + 2)) ^ c) := Nat.pow_le_pow_left h1 _
    _ ≤ (n₂ + 2) ^ ((Nat.clog 2 (n₂ + 2)) ^ c) := Nat.pow_le_pow_right (by omega) h2

/-- Quasipolynomial growth absorbs polynomial expansion of the input length up to an additive
constant `B₀` (covering the degenerate `n = 0` base case where `quasiBound c 0 = 2`). -/
theorem quasiBound_comp_poly (cQ c_bud d_bud : ℕ) :
    ∃ c_tot B₀ : ℕ, ∀ n : ℕ,
      quasiBound cQ (c_bud * (n + 1) ^ d_bud) ≤ quasiBound c_tot n + B₀ := by
  let A : ℕ := c_bud + d_bud + 2
  let c_tot : ℕ := A ^ (cQ + 1) + cQ
  let B₀ : ℕ := quasiBound cQ (c_bud * 1 ^ d_bud)
  refine ⟨c_tot, B₀, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn; exact Nat.le_add_left _ _
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hL2 : 2 ≤ Nat.clog 2 (n + 2) := by
      have hlt : 2 ^ 1 < n + 2 := by omega
      have := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr hlt
      omega
    have hM_le : c_bud * (n + 1) ^ d_bud + 2 ≤ (n + 2) ^ A := by
      have h1 : c_bud + 2 ≤ (n + 2) ^ (c_bud + 2) :=
        (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) _)
      have h2 : (n + 1) ^ d_bud ≤ (n + 2) ^ d_bud := Nat.pow_le_pow_left (by omega) d_bud
      have h3 : c_bud * (n + 1) ^ d_bud + 2 ≤ (c_bud + 2) * (n + 2) ^ d_bud := by
        have hpos : 1 ≤ (n + 2) ^ d_bud := Nat.one_le_pow _ _ (by omega)
        have hmul : c_bud * (n + 1) ^ d_bud ≤ c_bud * (n + 2) ^ d_bud :=
          Nat.mul_le_mul_left _ h2
        nlinarith
      calc c_bud * (n + 1) ^ d_bud + 2
          ≤ (c_bud + 2) * (n + 2) ^ d_bud := h3
        _ ≤ (n + 2) ^ (c_bud + 2) * (n + 2) ^ d_bud := Nat.mul_le_mul_right _ h1
        _ = (n + 2) ^ A := by rw [← pow_add]; congr 1; dsimp only [A]; omega
    have hclog : Nat.clog 2 (c_bud * (n + 1) ^ d_bud + 2) ≤ A * Nat.clog 2 (n + 2) :=
      (Nat.clog_mono_right 2 hM_le).trans (clog2_pow_le (n + 2) A)
    have hexp : A * (Nat.clog 2 (c_bud * (n + 1) ^ d_bud + 2)) ^ cQ ≤
        (Nat.clog 2 (n + 2)) ^ c_tot := by
      have hpow : (Nat.clog 2 (c_bud * (n + 1) ^ d_bud + 2)) ^ cQ ≤
          A ^ cQ * (Nat.clog 2 (n + 2)) ^ cQ := by
        calc (Nat.clog 2 (c_bud * (n + 1) ^ d_bud + 2)) ^ cQ
            ≤ (A * Nat.clog 2 (n + 2)) ^ cQ := Nat.pow_le_pow_left hclog cQ
          _ = A ^ cQ * (Nat.clog 2 (n + 2)) ^ cQ := Nat.mul_pow _ _ _
      have hA_le : A ^ (cQ + 1) ≤ (Nat.clog 2 (n + 2)) ^ (A ^ (cQ + 1)) :=
        (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hL2 _)
      calc A * (Nat.clog 2 (c_bud * (n + 1) ^ d_bud + 2)) ^ cQ
          ≤ A * (A ^ cQ * (Nat.clog 2 (n + 2)) ^ cQ) := Nat.mul_le_mul_left A hpow
        _ = A ^ (cQ + 1) * (Nat.clog 2 (n + 2)) ^ cQ := by rw [pow_succ', mul_assoc]
        _ ≤ (Nat.clog 2 (n + 2)) ^ (A ^ (cQ + 1)) * (Nat.clog 2 (n + 2)) ^ cQ :=
            Nat.mul_le_mul_right _ hA_le
        _ = (Nat.clog 2 (n + 2)) ^ c_tot := by rw [← pow_add]
    have hqb : quasiBound cQ (c_bud * (n + 1) ^ d_bud) ≤ quasiBound c_tot n := by
      rw [quasiBound_eq, quasiBound_eq]
      calc (c_bud * (n + 1) ^ d_bud + 2) ^ ((Nat.clog 2 (c_bud * (n + 1) ^ d_bud + 2)) ^ cQ)
          ≤ ((n + 2) ^ A) ^ ((Nat.clog 2 (c_bud * (n + 1) ^ d_bud + 2)) ^ cQ) :=
            Nat.pow_le_pow_left hM_le _
        _ = (n + 2) ^ (A * (Nat.clog 2 (c_bud * (n + 1) ^ d_bud + 2)) ^ cQ) := by rw [← pow_mul]
        _ ≤ (n + 2) ^ ((Nat.clog 2 (n + 2)) ^ c_tot) := Nat.pow_le_pow_right (by omega) hexp
    exact hqb.trans (Nat.le_add_right _ _)

/-! ### Part 2: Zero-Slot Stripping and Query-Width Bound -/

/-- Remove all oracle-query layers from a `LayeredOracleCircuit` (exact equivalence when
`C.maxParallelSlots = 0`). -/
@[expose] def stripEmptyQueries (C : LayeredOracleCircuit) : LayeredCircuit where
  width := C.width
  layers := C.layers.flatMap fun L ↦ match L with
    | .gates gs => [gs]
    | .query _ => []

lemma wellFormed_stripEmptyQueries {n : ℕ} {C : LayeredOracleCircuit} (hC : C.WellFormed n) :
    (stripEmptyQueries C).WellFormed n := by
  rw [LayeredOracleCircuit.wellFormed_iff] at hC
  rw [LayeredCircuit.wellFormed_iff]
  refine ⟨hC.1, hC.2.1, fun layer hlayer ↦ ?_⟩
  obtain ⟨L, hL, hmatch⟩ := List.mem_flatMap.mp hlayer
  cases L with
  | gates gs =>
    simp only [List.mem_singleton] at hmatch
    subst hmatch
    exact (OracleLayer.wellFormed_gates_iff C.width C.queryWidth layer).mp
      (hC.2.2 (.gates layer) hL)
  | query _ => simp at hmatch

lemma depth_stripEmptyQueries_le (C : LayeredOracleCircuit) :
    (stripEmptyQueries C).depth ≤ C.depth := by
  rw [LayeredCircuit.depth_eq, LayeredOracleCircuit.depth_eq]
  change (C.layers.flatMap fun L ↦ match L with | .gates gs => [gs] | .query _ => []).length ≤
    C.layers.length
  induction C.layers with
  | nil => simp
  | cons L rest ih =>
    cases L <;>
      simp only [List.flatMap_cons, List.singleton_append, List.nil_append, List.length_cons] <;>
      omega

private lemma exists_query_slot_of_foldl_pos {ls : List OracleLayer} {acc : ℕ}
    (h : 1 ≤ ls.foldl (fun m L ↦ match L with | .gates _ => m | .query sl => max m sl.length) acc)
    (hacc : acc = 0) :
    ∃ slots, OracleLayer.query slots ∈ ls ∧ 1 ≤ slots.length := by
  induction ls generalizing acc with
  | nil => simp [hacc] at h
  | cons L rest ih =>
    cases L with
    | gates gs =>
      simp only [List.foldl_cons] at h
      obtain ⟨slots, hmem, hlen⟩ := ih h hacc
      exact ⟨slots, List.mem_cons_of_mem _ hmem, hlen⟩
    | query slots =>
      simp only [List.foldl_cons, hacc, Nat.zero_max] at h
      by_cases hsl : 1 ≤ slots.length
      · exact ⟨slots, List.mem_cons_self, hsl⟩
      · have hsl0 : slots.length = 0 := by omega
        obtain ⟨slots', hmem, hlen⟩ := ih h hsl0
        exact ⟨slots', List.mem_cons_of_mem _ hmem, hlen⟩

/-- Every well-formed `LayeredOracleCircuit` with at least one parallel query slot has
`C.queryWidth < C.width`. -/
lemma queryWidth_lt_width_of_pos_slots {n : ℕ} {C : LayeredOracleCircuit}
    (hC : C.WellFormed n) (hpos : 1 ≤ C.maxParallelSlots) :
    C.queryWidth < C.width := by
  rw [LayeredOracleCircuit.maxParallelSlots_eq] at hpos
  obtain ⟨slots, hmem, hsl⟩ := exists_query_slot_of_foldl_pos hpos rfl
  have hLwf := (OracleLayer.wellFormed_query_iff C.width C.queryWidth slots).mp
    (((LayeredOracleCircuit.wellFormed_iff _ _).mp hC).2.2 (.query slots) hmem)
  cases slots with
  | nil => simp at hsl
  | cons s rest =>
    have hs_len : s.1.length = C.queryWidth + 1 := hLwf.1 s List.mem_cons_self
    have hs_nd : s.1.Nodup := by
      have hnd := hLwf.2.1
      rw [List.flatMap_cons, List.nodup_append] at hnd
      exact (List.nodup_cons.mp hnd.1).2
    have hsub : s.1.toFinset ⊆ Finset.range C.width := by
      intro w hw
      rw [Finset.mem_range]
      exact hLwf.2.2 s List.mem_cons_self w (List.mem_cons_of_mem _ (List.mem_toFinset.mp hw))
    have hcard : s.1.length ≤ C.width := by
      have := Finset.card_le_card hsub
      rwa [List.toFinset_card_of_nodup hs_nd, Finset.card_range] at this
    omega

/-- When `C.maxParallelSlots = 0`, stripping oracle layers preserves acceptance probability for
every oracle `O`. -/
theorem acceptProb_stripEmptyQueries {C : LayeredOracleCircuit}
    (h0 : C.maxParallelSlots = 0) (O : Oracle) (x : List Bool) :
    (stripEmptyQueries C).acceptProb x = C.acceptProb O x := by
  have hall_nil : ∀ slots, OracleLayer.query slots ∈ C.layers → slots = [] := by
    intro slots hmem
    have hle := mem_query_length_le_maxParallelSlots hmem
    rw [h0] at hle
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
  have hrun : ∀ (ls : List OracleLayer) (ψ : Qubits C.width),
      (∀ slots, OracleLayer.query slots ∈ ls → slots = []) →
      (ls.flatMap fun L ↦ match L with | .gates gs => [gs] | .query _ => []).foldl
        (fun φ gs ↦ Circuit.eval (Circuit.ofCodes C.width gs) φ) ψ =
        LayeredOracleCircuit.runLayers C.width O ls ψ := by
    intro ls
    induction ls with
    | nil => intro ψ _; simp [LayeredOracleCircuit.runLayers_nil]
    | cons L rest ih =>
      intro ψ hnil
      cases L with
      | gates gs =>
        simp only [List.flatMap_cons, List.singleton_append, List.foldl_cons,
          LayeredOracleCircuit.runLayers_cons, OracleLayer.eval_gates]
        exact ih _ fun sl hsl ↦ hnil sl (List.mem_cons_of_mem _ hsl)
      | query slots =>
        have hnil0 : slots = [] := hnil slots List.mem_cons_self
        subst hnil0
        simp only [List.flatMap_cons, List.nil_append, LayeredOracleCircuit.runLayers_cons,
          OracleLayer.eval_query]
        have hid : OracleLayer.slotsPhaseIsometry C.width O [] ψ = ψ := by
          ext z
          rw [OracleLayer.slotsPhaseIsometry_apply, OracleLayer.slotsPhase_eq]
          simp
        rw [hid]
        exact ih ψ fun sl hsl ↦ hnil sl (List.mem_cons_of_mem _ hsl)
  rw [LayeredCircuit.acceptProb_eq, LayeredOracleCircuit.acceptProb_eq,
    Cslib.Quantum.acceptProb]
  congr 1
  have hstep : Circuit.eval (Circuit.ofCodes C.width (stripEmptyQueries C).layers.flatten)
        (ket (inputState C.width x)) =
      (stripEmptyQueries C).layers.foldl
        (fun φ gs ↦ Circuit.eval (Circuit.ofCodes C.width gs) φ) (ket (inputState C.width x)) := by
    have hfold : ∀ (ls : List (List GateCode)) (ψ : Qubits C.width),
        Circuit.eval (Circuit.ofCodes C.width ls.flatten) ψ =
          ls.foldl (fun φ gs ↦ Circuit.eval (Circuit.ofCodes C.width gs) φ) ψ := by
      intro ls
      induction ls with
      | nil => intro ψ; simp [Circuit.ofCodes, Circuit.eval_nil]
      | cons gs rest ih =>
        intro ψ
        simp only [List.flatten_cons, List.foldl_cons]
        rw [Circuit.ofCodes_append, Circuit.eval_append, ih]
    exact hfold _ _
  change Circuit.eval (Circuit.ofCodes C.width (stripEmptyQueries C).layers.flatten)
      (ket (inputState C.width x)) = _
  rw [hstep]
  exact hrun C.layers (ket (inputState C.width x)) hall_nil

private lemma computableInPolyTime_oracleLayerToSingleton :
    ComputableInPolyTime (fun L : OracleLayer ↦ match L with
      | .gates gs => [gs]
      | .query _ => []) encOracleLayer (encList (encList encGateCode)) := by
  have h1 := ComputableInPolyTime.sumElim
    (encA := encList encGateCode) (encB := encList encOracleSlot)
    (encC := encList (encList encGateCode))
    (ComputableInPolyTime.cons' ComputableInPolyTime.id'
      (ComputableInPolyTime.const ([] : List (List GateCode))))
    (ComputableInPolyTime.const ([] : List (List GateCode)))
  have hto : ComputableInPolyTime
      (fun L : OracleLayer ↦ match L with | .gates gs => Sum.inl gs | .query sl => Sum.inr sl)
      encOracleLayer (encSum (encList encGateCode) (encList encOracleSlot)) :=
    ComputableInPolyTime.id'.of_enc_eq fun L ↦ by cases L <;> rfl
  exact (h1.comp hto).of_enc_eq fun L ↦ by cases L <;> rfl

theorem computableInPolyTime_stripEmptyQueries :
    ComputableInPolyTime stripEmptyQueries encLayeredOracleCircuit encLayeredCircuit := by
  have hW : ComputableInPolyTime LayeredOracleCircuit.width encLayeredOracleCircuit encUnary := by
    fun_prop
  have hL : ComputableInPolyTime LayeredOracleCircuit.layers encLayeredOracleCircuit
      (encList encOracleLayer) := by fun_prop
  have hfilt : ComputableInPolyTime
      (fun C : LayeredOracleCircuit ↦ C.layers.flatMap fun L ↦ match L with
        | .gates gs => [gs]
        | .query _ => [])
      encLayeredOracleCircuit (encList (encList encGateCode)) :=
    ComputableInPolyTime.flatMapWith
      (encP := encUnit) (encA := encOracleLayer) (encB := encList encGateCode)
      (computableInPolyTime_oracleLayerToSingleton.comp
        (ComputableInPolyTime.snd encUnit encOracleLayer))
      (ComputableInPolyTime.const ()) hL
  exact (hW.prod hfilt).of_enc_eq fun _ ↦ rfl

/-! ### Part 3: Unconditional Polylogarithmic-Depth Preservation -/

private lemma restrictSlotStride_ge (m K : ℕ) :
    K + m + 2 ≤ restrictSlotStride m K := by
  simp only [restrictSlotStride_eq]
  have hPm : m + 1 ≤ cappedPow2 (2 * (m + 1) + 2) (Nat.clog 2 (m + 1)) := by
    rw [cappedPow2_eq, min_eq_right (two_pow_clog_le_two_mul_add_two (m + 1))]
    exact Nat.le_pow_clog one_lt_two (m + 1)
  have hKPm : K ≤ K * cappedPow2 (2 * (m + 1) + 2) (Nat.clog 2 (m + 1)) := by
    have : 1 ≤ cappedPow2 (2 * (m + 1) + 2) (Nat.clog 2 (m + 1)) := by omega
    nlinarith
  omega

/-- Unconditional polylogarithmic-depth preservation of `restrictCircuit` when
`1 ≤ C.maxParallelSlots` and every entry of `π` has word length `≤ C.queryWidth`. -/
lemma depth_restrictCircuit_polylog {c₁ c₂ : ℕ} {C : LayeredOracleCircuit}
    (hpos : 1 ≤ C.maxParallelSlots)
    (hD : C.depth ≤ c₁ * (Nat.clog 2 (C.width + 2)) ^ c₂)
    {π : List (List Bool × Bool)} (hπ : ∀ entry ∈ π, entry.1.length ≤ C.queryWidth) :
    (restrictCircuit C π).depth ≤
      (39 * c₁) * (Nat.clog 2 ((restrictCircuit C π).width + 2)) ^ (c₂ + 1) := by
  have hfilt : π.filter (fun p ↦ decide (p.1.length ≤ C.queryWidth)) = π :=
    List.filter_eq_self.mpr fun e he ↦ decide_eq_true (hπ e he)
  by_cases hnil : π = []
  · subst hnil
    have hreq : restrictCircuit C [] = C := by simp only [restrictCircuit_eq]; simp
    rw [hreq]
    set L := Nat.clog 2 (C.width + 2)
    have hL1 : 1 ≤ L := Nat.clog_pos one_lt_two (by omega)
    calc C.depth ≤ c₁ * L ^ c₂ := hD
      _ ≤ (39 * c₁) * (L ^ c₂ * L) := by
          have : L ^ c₂ ≤ L ^ c₂ * L := Nat.le_mul_of_pos_right _ hL1
          nlinarith
      _ = (39 * c₁) * L ^ (c₂ + 1) := by rw [pow_succ]
  · have hK : 1 ≤ π.length := List.length_pos_of_ne_nil hnil
    have hW_eq : (restrictCircuit C π).width =
        C.width + C.maxParallelSlots * restrictSlotStride C.queryWidth π.length := by
      simp only [restrictCircuit_eq]
      rw [hfilt, List.isEmpty_eq_false_iff.mpr hnil]
      rfl
    have hstride := restrictSlotStride_ge C.queryWidth π.length
    have hW_ge : C.width + π.length + C.queryWidth + 2 ≤ (restrictCircuit C π).width := by
      rw [hW_eq]
      have : 1 * restrictSlotStride C.queryWidth π.length ≤
          C.maxParallelSlots * restrictSlotStride C.queryWidth π.length :=
        Nat.mul_le_mul_right _ hpos
      omega
    set L := Nat.clog 2 ((restrictCircuit C π).width + 2)
    have hL1 : 1 ≤ L := Nat.clog_pos one_lt_two (by omega)
    have hLc : Nat.clog 2 (C.width + 2) ≤ L := Nat.clog_mono_right 2 (by omega)
    have hLk : Nat.clog 2 (π.length + 1) ≤ L := Nat.clog_mono_right 2 (by omega)
    have hLm : Nat.clog 2 (C.queryWidth + 2) ≤ L := Nat.clog_mono_right 2 (by omega)
    have hqr : C.queryRounds ≤ C.depth := by
      rw [LayeredOracleCircuit.queryRounds_eq, LayeredOracleCircuit.depth_eq]
      exact List.countP_le_length
    have hdep := depth_restrictCircuit_le C π
    have hC_le : C.depth ≤ c₁ * L ^ c₂ :=
      hD.trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hLc c₂))
    have h1 : (restrictCircuit C π).depth ≤ C.depth * (39 * L) := by nlinarith
    calc (restrictCircuit C π).depth
        ≤ C.depth * (39 * L) := h1
      _ ≤ (c₁ * L ^ c₂) * (39 * L) := Nat.mul_le_mul_right _ hC_le
      _ = (39 * c₁) * L ^ (c₂ + 1) := by rw [pow_succ]; ring

/-- Every `prefixIntervalCircuit` satisfies `queryWidth ≤ width`. -/
lemma queryWidth_prefixIntervalCircuit_le_width (R : LayeredOracleCircuit) (x : List Bool)
    (r j : ℕ) (aBits bBits : List Bool) :
    (prefixIntervalCircuit R x r j aBits bBits).queryWidth ≤
      (prefixIntervalCircuit R x r j aBits bBits).width := by
  simp only [prefixIntervalCircuit_eq]
  cases hpos : (queryPositions R.layers)[r]? with
  | none => rw [Option.elim_none]; decide
  | some idx =>
    rw [Option.elim_some]
    cases hsl : (layerSlots (R.layers.getD idx (.gates [])))[j]? with
    | none => rw [Option.elim_none]; decide
    | some s =>
      rw [Option.elim_some]
      simp only [prefixIntervalCircuitCore_eq]
      have hstr : R.queryWidth + 1 ≤
          cappedPow2 (2 * (R.queryWidth + 1) + 2) (Nat.clog 2 (R.queryWidth + 1)) := by
        rw [cappedPow2_eq, min_eq_right (two_pow_clog_le_two_mul_add_two (R.queryWidth + 1))]
        exact Nat.le_pow_clog one_lt_two (R.queryWidth + 1)
      have hcmp : 2 * (R.queryWidth + 1) ≤
          2 * (Nat.clog 2 (R.queryWidth + 1) + 1) *
            cappedPow2 (2 * (R.queryWidth + 1) + 2) (Nat.clog 2 (R.queryWidth + 1)) := by
        have h1 : 1 ≤ Nat.clog 2 (R.queryWidth + 1) + 1 := by omega
        nlinarith
      omega

/-- Unconditional polylogarithmic-depth preservation of `prefixIntervalCircuit`. -/
lemma depth_prefixIntervalCircuit_polylog {c₁ c₂ : ℕ} {R : LayeredOracleCircuit}
    (hD : R.depth ≤ c₁ * (Nat.clog 2 (R.width + 2)) ^ c₂)
    (x : List Bool) (r j : ℕ) (aBits bBits : List Bool) :
    (prefixIntervalCircuit R x r j aBits bBits).depth ≤
      (c₁ + 21) * (Nat.clog 2 ((prefixIntervalCircuit R x r j aBits bBits).width + 2)) ^
        max c₂ 1 := by
  simp only [prefixIntervalCircuit_eq]
  cases hpos : (queryPositions R.layers)[r]? with
  | none =>
    rw [Option.elim_none, LayeredOracleCircuit.depth_eq]; exact Nat.zero_le _
  | some idx =>
    rw [Option.elim_some]
    cases hsl : (layerSlots (R.layers.getD idx (.gates [])))[j]? with
    | none =>
      rw [Option.elim_none, LayeredOracleCircuit.depth_eq]; exact Nat.zero_le _
    | some s =>
      rw [Option.elim_some]
      have hdep : (prefixIntervalCircuitCore R x idx s aBits bBits).depth ≤
          R.depth + 6 * Nat.clog 2 (R.queryWidth + 1) + 15 := by
        have := depth_prefixIntervalCircuit_le R x r j aBits bBits
        simp only [prefixIntervalCircuit_eq] at this
        rw [hpos, Option.elim_some, hsl, Option.elim_some] at this
        exact this
      have hW_ge :
          R.width + R.queryWidth ≤ (prefixIntervalCircuitCore R x idx s aBits bBits).width := by
        simp only [prefixIntervalCircuitCore_eq]
        have hstr : R.queryWidth + 1 ≤
            cappedPow2 (2 * (R.queryWidth + 1) + 2) (Nat.clog 2 (R.queryWidth + 1)) := by
          rw [cappedPow2_eq, min_eq_right (two_pow_clog_le_two_mul_add_two (R.queryWidth + 1))]
          exact Nat.le_pow_clog one_lt_two (R.queryWidth + 1)
        have hcmp : 2 * (R.queryWidth + 1) ≤
            2 * (Nat.clog 2 (R.queryWidth + 1) + 1) *
              cappedPow2 (2 * (R.queryWidth + 1) + 2) (Nat.clog 2 (R.queryWidth + 1)) := by
          have h1 : 1 ≤ Nat.clog 2 (R.queryWidth + 1) + 1 := by omega
          nlinarith
        omega
      set L := Nat.clog 2 ((prefixIntervalCircuitCore R x idx s aBits bBits).width + 2)
      have hL1 : 1 ≤ L := Nat.clog_pos one_lt_two (by omega)
      have hLr : Nat.clog 2 (R.width + 2) ≤ L := Nat.clog_mono_right 2 (by omega)
      have hLm : Nat.clog 2 (R.queryWidth + 1) ≤ L := Nat.clog_mono_right 2 (by omega)
      have hp1 : (Nat.clog 2 (R.width + 2)) ^ c₂ ≤ L ^ max c₂ 1 :=
        (Nat.pow_le_pow_left hLr c₂).trans (Nat.pow_le_pow_right hL1 (le_max_left _ _))
      have hL_le : L ≤ L ^ max c₂ 1 := by
        calc L = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ max c₂ 1 := Nat.pow_le_pow_right hL1 (le_max_right _ _)
      have hR_le : R.depth ≤ c₁ * L ^ max c₂ 1 := hD.trans (Nat.mul_le_mul_left c₁ hp1)
      nlinarith

/-- Explicit depth multiplier constant for `substHashCircuit`. -/
@[expose] def qncHashC1 (c₁ c₂ : ℕ) : ℕ :=
  let K := 2 * c₁ + c₂ + 2
  c₁ * (2 * (K * (K + 43) + 9) + 3)

private lemma hashSlotStride_ge (m r k : ℕ) (hr : 1 ≤ r) :
    k ≤ hashSlotStride m r k := by
  simp only [hashSlotStride_eq, hOffNzAnd_eq, hOffNzIn_eq, hOffEstAnc_eq, hOffUCopy_eq,
    hOffUFan_eq, hOffVal_eq, hOffSqAnc_eq]
  have hk := le_hPk k
  have hmul : hPk k ≤ (hLk k + 1) * hPk k * (2 * r) := by
    have h1 : 1 ≤ hLk k + 1 := by omega
    have h2 : 1 ≤ 2 * r := by omega
    calc hPk k = 1 * hPk k * 1 := by ring
      _ ≤ (hLk k + 1) * hPk k * (2 * r) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h2
  omega

/-- Unconditional polylogarithmic-depth preservation of `substHashCircuit` when
`P.queryWidth ≤ P.width` and `coeffs.length = 2 * (P.effectiveRounds * P.effectiveSlots)`. -/
lemma depth_substHashCircuit_polylog {c₁ c₂ : ℕ} {P : LayeredOracleCircuit}
    (hmw : P.queryWidth ≤ P.width)
    (hD : P.depth ≤ c₁ * (Nat.clog 2 (P.width + 2)) ^ c₂)
    {coeffs : List (List Bool)}
    (hlen : coeffs.length = 2 * (P.effectiveRounds * P.effectiveSlots)) :
    (substHashCircuit P (trinomialLimb P.queryWidth) coeffs).depth ≤
      qncHashC1 c₁ c₂ *
        (Nat.clog 2 ((substHashCircuit P (trinomialLimb P.queryWidth) coeffs).width + 2)) ^
          (c₂ + 2) := by
  set r := trinomialLimb P.queryWidth
  set H := substHashCircuit P r coeffs
  set L := Nat.clog 2 (H.width + 2)
  have hL1 : 1 ≤ L := Nat.clog_pos one_lt_two (by omega)
  have hW_eq : H.width =
      P.width + P.maxParallelSlots * hashSlotStride P.queryWidth r coeffs.length :=
    width_substHashCircuit P r coeffs
  have hPW : P.width ≤ H.width := by rw [hW_eq]; exact Nat.le_add_right _ _
  have hLp : Nat.clog 2 (P.width + 2) ≤ L := Nat.clog_mono_right 2 (by omega)
  have hLm_le : hLm P.queryWidth ≤ L := by
    simp only [hLm_eq]; exact Nat.clog_mono_right 2 (by omega)
  have h2r_le : max (2 * r) 1 ≤ 4 * (H.width + 2) := by
    have htr := two_mul_trinomialLimb_le P.queryWidth
    omega
  have hLr_le : Nat.clog 2 (max (2 * r) 1) ≤ 3 * L := by
    have h1 : Nat.clog 2 (max (2 * r) 1) ≤ Nat.clog 2 (4 * (H.width + 2)) :=
      Nat.clog_mono_right 2 h2r_le
    have h2 : Nat.clog 2 (4 * (H.width + 2)) ≤ Nat.clog 2 4 + L := clog2_mul_le 4 (H.width + 2)
    have h4 : Nat.clog 2 4 = 2 := by decide
    omega
  set K := 2 * c₁ + c₂ + 2
  have hLk_le : hLk coeffs.length ≤ K * L := by
    simp only [hLk_eq]
    by_cases hs : 1 ≤ P.maxParallelSlots
    · have hkW : coeffs.length ≤ H.width := by
        rw [hW_eq]
        have hstr := hashSlotStride_ge P.queryWidth r coeffs.length (trinomialLimb_pos _)
        have hmul : 1 * hashSlotStride P.queryWidth r coeffs.length ≤
            P.maxParallelSlots * hashSlotStride P.queryWidth r coeffs.length :=
          Nat.mul_le_mul_right _ hs
        omega
      have h1 : Nat.clog 2 (max coeffs.length 1) ≤ L := Nat.clog_mono_right 2 (by omega)
      have hK1 : 1 ≤ K := by dsimp only [K]; omega
      nlinarith
    · have hs0 : P.maxParallelSlots = 0 := by omega
      have heffS : P.effectiveSlots = 1 := by rw [P.effectiveSlots_eq, hs0]; rfl
      have hqr : P.queryRounds ≤ P.depth := by
        rw [LayeredOracleCircuit.queryRounds_eq, LayeredOracleCircuit.depth_eq]
        exact List.countP_le_length
      have heffR : P.effectiveRounds ≤ P.depth + 1 := by
        rw [P.effectiveRounds_eq]; omega
      have hP_le : P.depth ≤ c₁ * L ^ c₂ :=
        hD.trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hLp c₂))
      have h1L : 1 ≤ L ^ c₂ := Nat.one_le_pow _ _ hL1
      have hk_le : max coeffs.length 1 ≤ (2 * c₁ + 2) * L ^ c₂ := by
        rw [hlen, heffS, mul_one]
        have : 2 * P.effectiveRounds ≤ (2 * c₁ + 2) * L ^ c₂ := by nlinarith
        have : 1 ≤ (2 * c₁ + 2) * L ^ c₂ := by nlinarith
        omega
      calc Nat.clog 2 (max coeffs.length 1)
          ≤ Nat.clog 2 ((2 * c₁ + 2) * L ^ c₂) := Nat.clog_mono_right 2 hk_le
        _ ≤ Nat.clog 2 (2 * c₁ + 2) + Nat.clog 2 (L ^ c₂) := clog2_mul_le _ _
        _ ≤ (2 * c₁ + 2) + c₂ * Nat.clog 2 L :=
            Nat.add_le_add (clog2_le_self _) (clog2_pow_le L c₂)
        _ ≤ (2 * c₁ + 2) + c₂ * L := Nat.add_le_add_left (Nat.mul_le_mul_left _ (clog2_le_self L)) _
        _ ≤ K * L := by dsimp only [K]; nlinarith
  have hpre : slotHashPreDepth P.queryWidth r coeffs.length ≤ (K * (K + 43) + 9) * L ^ 2 := by
    have hsp := slotHashPreDepth_le P.queryWidth r coeffs.length
    have hterm1 : hLk coeffs.length + 8 * Nat.clog 2 (max (2 * r) 1) + 19 ≤ (K + 43) * L := by
      nlinarith
    have hterm2 : hLk coeffs.length * (hLk coeffs.length + 8 * Nat.clog 2 (max (2 * r) 1) + 19) ≤
        K * (K + 43) * L ^ 2 := by
      have hm := Nat.mul_le_mul hLk_le hterm1
      calc hLk coeffs.length * (hLk coeffs.length + 8 * Nat.clog 2 (max (2 * r) 1) + 19)
          ≤ (K * L) * ((K + 43) * L) := hm
        _ = K * (K + 43) * L ^ 2 := by ring
    have hL_sq : L ≤ L ^ 2 := by nlinarith
    have hmax_le : max (hLm P.queryWidth) 1 ≤ L := max_le hLm_le hL1
    nlinarith
  have h2pre : 2 * slotHashPreDepth P.queryWidth r coeffs.length + 3 ≤
      (2 * (K * (K + 43) + 9) + 3) * L ^ 2 := by
    have h1L2 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL1
    nlinarith
  have hP_le : P.depth ≤ c₁ * L ^ c₂ :=
    hD.trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hLp c₂))
  calc H.depth
      ≤ P.depth * (2 * slotHashPreDepth P.queryWidth r coeffs.length + 3) :=
        depth_substHashCircuit_le P r coeffs
    _ ≤ (c₁ * L ^ c₂) * ((2 * (K * (K + 43) + 9) + 3) * L ^ 2) :=
        Nat.mul_le_mul hP_le h2pre
    _ = qncHashC1 c₁ c₂ * L ^ (c₂ + 2) := by
        dsimp only [qncHashC1, K]; rw [pow_add]; ring

/-- Unified polylog-depth coefficient covering both QNC regularity (`restrictCircuit` →
`prefixIntervalCircuit` → `substHashCircuit` → `qncAmplify`) and QNC expectation estimation
(`restrictCircuit` → `substHashCircuit` → `qncAmplify`), as well as `stripEmptyQueries`. -/
@[expose] def qncRegC1 (c₁ c₂ : ℕ) : ℕ :=
  qncHashC1 (39 * c₁ + 21) (max (c₂ + 1) 1) + 40

/-- Unified polylog-depth exponent covering both QNC simulation pipelines. -/
@[expose] def qncRegC2 (c₂ : ℕ) : ℕ :=
  max (max (c₂ + 1) 1 + 2) 2

/-- Depth preservation through the full regularity-finder pipeline:
`restrictCircuit` → `prefixIntervalCircuit` → `substHashCircuit` → `qncAmplify`. -/
theorem depth_qncReg_pipeline_polylog {c₁ c₂ : ℕ} {C : LayeredOracleCircuit} {x : List Bool}
    (hC : C.WellFormed x.length) (hpos : 1 ≤ C.maxParallelSlots)
    (hD : C.depth ≤ c₁ * (Nat.clog 2 (C.width + 2)) ^ c₂)
    {π : List (List Bool × Bool)} (hπ : ∀ entry ∈ π, entry.1.length ≤ C.queryWidth)
    (r j : ℕ) (aBits bBits : List Bool) {coeffs : List (List Bool)}
    (hlen : coeffs.length =
      2 * ((prefixIntervalCircuit (restrictCircuit C π) x r j aBits bBits).effectiveRounds *
           (prefixIntervalCircuit (restrictCircuit C π) x r j aBits bBits).effectiveSlots))
    {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    let P := prefixIntervalCircuit (restrictCircuit C π) x r j aBits bBits
    let H := substHashCircuit P (trinomialLimb P.queryWidth) coeffs
    let A := qncAmplify H [] k ℓ
    A.depth ≤ qncRegC1 c₁ c₂ * (Nat.clog 2 (A.width + 2)) ^ qncRegC2 c₂ := by
  intro P H A
  have hR_dep := depth_restrictCircuit_polylog hpos hD hπ
  have hP_dep := depth_prefixIntervalCircuit_polylog hR_dep x r j aBits bBits
  have hP_mw := queryWidth_prefixIntervalCircuit_le_width (restrictCircuit C π) x r j aBits bBits
  have hH_dep := depth_substHashCircuit_polylog hP_mw hP_dep hlen
  have hR_wf := wellFormed_restrictCircuit hC π
  have hP_wf := wellFormed_prefixIntervalCircuit hR_wf r j aBits bBits
  have hH_wf : H.WellFormed ([] : List Bool).length :=
    wellFormed_substHashCircuit hP_wf (trinomialLimb_pos _) (le_two_mul_trinomialLimb _) coeffs
  exact depth_qncAmplify_polylog hH_wf hH_dep hk hℓ

/-- Depth preservation through the expectation-estimation pipeline:
`restrictCircuit` → `substHashCircuit` → `qncAmplify`. -/
theorem depth_qncExpect_pipeline_polylog {c₁ c₂ : ℕ} {C : LayeredOracleCircuit} {x : List Bool}
    (hC : C.WellFormed x.length) (hpos : 1 ≤ C.maxParallelSlots)
    (hD : C.depth ≤ c₁ * (Nat.clog 2 (C.width + 2)) ^ c₂)
    {π : List (List Bool × Bool)} (hπ : ∀ entry ∈ π, entry.1.length ≤ C.queryWidth)
    {coeffs : List (List Bool)}
    (hlen : coeffs.length =
      2 * ((restrictCircuit C π).effectiveRounds * (restrictCircuit C π).effectiveSlots))
    {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    let R := restrictCircuit C π
    let H := substHashCircuit R (trinomialLimb R.queryWidth) coeffs
    let A := qncAmplify H x k ℓ
    A.depth ≤ qncRegC1 c₁ c₂ * (Nat.clog 2 (A.width + 2)) ^ qncRegC2 c₂ := by
  intro R H A
  have hR_wf := wellFormed_restrictCircuit hC π
  have hR_pos : 1 ≤ R.maxParallelSlots := by rwa [maxParallelSlots_restrictCircuit]
  have hR_mw : R.queryWidth ≤ R.width := (queryWidth_lt_width_of_pos_slots hR_wf hR_pos).le
  have hR_dep : R.depth ≤ (39 * c₁ + 21) * (Nat.clog 2 (R.width + 2)) ^ max (c₂ + 1) 1 := by
    have h1 := depth_restrictCircuit_polylog hpos hD hπ
    have he : max (c₂ + 1) 1 = c₂ + 1 := by omega
    rw [he]
    have hpow := Nat.mul_le_mul_right ((Nat.clog 2 (R.width + 2)) ^ (c₂ + 1))
      (show 39 * c₁ ≤ 39 * c₁ + 21 by omega)
    exact h1.trans hpow
  have hH_dep := depth_substHashCircuit_polylog hR_mw hR_dep hlen
  have hH_wf : H.WellFormed x.length :=
    wellFormed_substHashCircuit hR_wf (trinomialLimb_pos _) (le_two_mul_trinomialLimb _) coeffs
  exact depth_qncAmplify_polylog hH_wf hH_dep hk hℓ

/-- Depth preservation for `stripEmptyQueries` under the same `(qncRegC1, qncRegC2)`. -/
lemma depth_stripEmptyQueries_polylog {c₁ c₂ : ℕ} {C : LayeredOracleCircuit}
    (hD : C.depth ≤ c₁ * (Nat.clog 2 (C.width + 2)) ^ c₂) :
    (stripEmptyQueries C).depth ≤
      qncRegC1 c₁ c₂ * (Nat.clog 2 ((stripEmptyQueries C).width + 2)) ^ qncRegC2 c₂ := by
  set L := Nat.clog 2 (C.width + 2)
  have hL1 : 1 ≤ L := Nat.clog_pos one_lt_two (by omega)
  have hc1 : c₁ ≤ qncRegC1 c₁ c₂ := by
    unfold qncRegC1 qncHashC1; dsimp only
    by_cases h0 : c₁ = 0
    · omega
    · have : 1 ≤ 2 * ((2 * (39 * c₁ + 21) + max (c₂ + 1) 1 + 2) *
          (2 * (39 * c₁ + 21) + max (c₂ + 1) 1 + 2 + 43) + 9) + 3 := by omega
      nlinarith
  have hc2 : c₂ ≤ qncRegC2 c₂ := by unfold qncRegC2; omega
  have hW : (stripEmptyQueries C).width = C.width := rfl
  rw [hW]
  calc (stripEmptyQueries C).depth
      ≤ C.depth := depth_stripEmptyQueries_le C
    _ ≤ c₁ * L ^ c₂ := hD
    _ ≤ qncRegC1 c₁ c₂ * L ^ qncRegC2 c₂ :=
        Nat.mul_le_mul hc1 (Nat.pow_le_pow_right hL1 hc2)

/-! ### Part 4: Truncation Invariance & Polynomial Encoding-Size Bounds -/

private lemma ltTreeLayers_take_eq (cap : ℕ) (qs : List ℕ) (kBits : List Bool) (ancBase L : ℕ) :
    ltTreeLayers cap qs (kBits.take qs.length) ancBase L = ltTreeLayers cap qs kBits ancBase L := by
  simp only [ltTreeLayers_eq]
  have hget : ∀ j < qs.length, (kBits.take qs.length).getD j false = kBits.getD j false := by
    intro j hj
    by_cases hjk : j < kBits.length
    · have hj' : j < (kBits.take qs.length).length := by simp; omega
      rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hjk, List.getElem_take]
    · have hj' : ¬ j < (kBits.take qs.length).length := by simp; omega
      rw [List.getD_eq_default _ _ (not_lt.mp hj'), List.getD_eq_default _ _ (not_lt.mp hjk)]
  have hl1 : ((List.range (cappedPow2 cap L)).filter fun j ↦
        if j < qs.length then !((kBits.take qs.length).getD j false) else true) =
      ((List.range (cappedPow2 cap L)).filter fun j ↦
        if j < qs.length then !(kBits.getD j false) else true) := by
    refine List.filter_congr fun j _ ↦ ?_
    split_ifs with hlt
    · rw [hget j hlt]
    · rfl
  have hl2 : ((List.range qs.length).filter fun j ↦ (kBits.take qs.length).getD j false) =
      ((List.range qs.length).filter fun j ↦ kBits.getD j false) :=
    List.filter_congr fun j hj ↦ hget j (List.mem_range.mp hj)
  rw [hl1, hl2]

/-- `prefixIntervalCircuit` depends on `aBits` and `bBits` only through their first
`R.queryWidth + 1` bits when `R.WellFormed x.length`. -/
lemma prefixIntervalCircuit_take_eq {R : LayeredOracleCircuit} {x : List Bool}
    (hR : R.WellFormed x.length) (r j : ℕ) (aBits bBits : List Bool) :
    prefixIntervalCircuit R x r j (aBits.take (R.queryWidth + 1)) (bBits.take (R.queryWidth + 1)) =
      prefixIntervalCircuit R x r j aBits bBits := by
  simp only [prefixIntervalCircuit_eq]
  cases hpos : (queryPositions R.layers)[r]? with
  | none => rfl
  | some idx =>
    rw [Option.elim_some, Option.elim_some]
    cases hsl : (layerSlots (R.layers.getD idx (.gates [])))[j]? with
    | none => rfl
    | some s =>
      rw [Option.elim_some, Option.elim_some]
      have hidx_mem : idx ∈ queryPositions R.layers :=
        List.mem_of_getElem? hpos
      have hidx_lt : idx < R.layers.length := by
        have hqp : ∀ (ls : List OracleLayer) (k : ℕ), k ∈ queryPositions ls → k < ls.length := by
          intro ls
          induction ls with
          | nil => intro k hk; simp [queryPositions_eq] at hk
          | cons L rest ih =>
            intro k hk
            rw [queryPositions_cons] at hk
            cases L with
            | gates _ =>
              simp only [OracleLayer.isQuery_gates, Bool.false_eq_true, ↓reduceIte,
                List.mem_map] at hk
              obtain ⟨k', hk', rfl⟩ := hk
              exact Nat.succ_lt_succ (ih k' hk')
            | query _ =>
              simp only [OracleLayer.isQuery_query, ↓reduceIte, List.mem_cons, List.mem_map] at hk
              rcases hk with rfl | ⟨k', hk', rfl⟩
              · exact Nat.zero_lt_succ _
              · exact Nat.succ_lt_succ (ih k' hk')
        exact hqp R.layers idx hidx_mem
      have hL_mem : R.layers.getD idx (.gates []) ∈ R.layers := by
        rw [List.getD_eq_getElem _ _ hidx_lt]; exact List.getElem_mem hidx_lt
      have hLwf := ((LayeredOracleCircuit.wellFormed_iff _ _).mp hR).2.2 _ hL_mem
      have hs_len : s.1.length = R.queryWidth + 1 := by
        cases hL : R.layers.getD idx (.gates []) with
        | gates gs => rw [hL] at hsl; simp [layerSlots_gates] at hsl
        | query slots =>
          rw [hL] at hsl hLwf
          have hq := (OracleLayer.wellFormed_query_iff R.width R.queryWidth slots).mp hLwf
          exact hq.1 s (List.mem_of_getElem? hsl)
      simp only [prefixIntervalCircuitCore_eq]
      have hqs_len : (s.1.map (· + 1)).length = R.queryWidth + 1 := by simp [hs_len]
      rw [← hqs_len, ltTreeLayers_take_eq, ltTreeLayers_take_eq]

/-- Core input type for `claim_QNC_regularity`: `((C, x), (invEta, conf))`. -/
abbrev RegCoreIn := (LayeredOracleCircuit × List Bool) × (ℕ × ℕ)

/-- Canonical polynomial-time encoding for `RegCoreIn`. -/
abbrev encRegCoreIn : RegCoreIn ↪ List Bool :=
  encPair (encPair encLayeredOracleCircuit encBits) (encPair encUnary encUnary)

private abbrev QNCRegFlat :=
  ((LayeredOracleCircuit × List Bool) ×
    (List (List Bool × Bool) × (List Bool × List Bool))) ×
  ((ℕ × ℕ) × (List (List Bool) × (ℕ × ℕ)))

private abbrev encQNCRegFlat : QNCRegFlat ↪ List Bool :=
  encPair
    (encPair (encPair encLayeredOracleCircuit encBits)
      (encPair (encList (encPair encBits encBool)) (encPair encBits encBits)))
    (encPair (encPair encUnary encUnary)
      (encPair (encList encBits) (encPair encUnary encUnary)))

private def qncRegFlatR (z : QNCRegFlat) : LayeredOracleCircuit :=
  restrictCircuit z.1.1.1 z.1.2.1

private def qncRegFlatP (z : QNCRegFlat) : LayeredOracleCircuit :=
  prefixIntervalCircuit (qncRegFlatR z) z.1.1.2 z.2.1.1 z.2.1.2 z.1.2.2.1 z.1.2.2.2

private def qncRegFlatH (z : QNCRegFlat) : LayeredCircuit :=
  substHashCircuit (qncRegFlatP z) (trinomialLimb (qncRegFlatP z).queryWidth) z.2.2.1

private def qncRegFlatA (z : QNCRegFlat) : LayeredCircuit :=
  qncAmplify (qncRegFlatH z) [] z.2.2.2.1 z.2.2.2.2

private def qncRegFlatEnc (c₁ c₂ : ℕ) (z : QNCRegFlat) : List Bool :=
  encodeQNCCircuit (qncRegC1 c₁ c₂) (qncRegC2 c₂) (qncRegFlatA z) []

private lemma pt_qncRegFlat_encode (c₁ c₂ : ℕ) :
    ComputableInPolyTime (qncRegFlatEnc c₁ c₂) encQNCRegFlat encBits := by
  have hC : ComputableInPolyTime (fun z : QNCRegFlat ↦ z.1.1.1) encQNCRegFlat
      encLayeredOracleCircuit := ComputableInPolyTime.id'.fst'.fst'.fst'
  have hx : ComputableInPolyTime (fun z : QNCRegFlat ↦ z.1.1.2) encQNCRegFlat encBits :=
    ComputableInPolyTime.id'.fst'.fst'.snd'
  have hπ : ComputableInPolyTime (fun z : QNCRegFlat ↦ z.1.2.1) encQNCRegFlat
      (encList (encPair encBits encBool)) := ComputableInPolyTime.id'.fst'.snd'.fst'
  have ha : ComputableInPolyTime (fun z : QNCRegFlat ↦ z.1.2.2.1) encQNCRegFlat encBits :=
    ComputableInPolyTime.id'.fst'.snd'.snd'.fst'
  have hb : ComputableInPolyTime (fun z : QNCRegFlat ↦ z.1.2.2.2) encQNCRegFlat encBits :=
    ComputableInPolyTime.id'.fst'.snd'.snd'.snd'
  have hr : ComputableInPolyTime (fun z : QNCRegFlat ↦ z.2.1.1) encQNCRegFlat encUnary :=
    ComputableInPolyTime.id'.snd'.fst'.fst'
  have hj : ComputableInPolyTime (fun z : QNCRegFlat ↦ z.2.1.2) encQNCRegFlat encUnary :=
    ComputableInPolyTime.id'.snd'.fst'.snd'
  have hcoeffs : ComputableInPolyTime (fun z : QNCRegFlat ↦ z.2.2.1) encQNCRegFlat
      (encList encBits) := ComputableInPolyTime.id'.snd'.snd'.fst'
  have hk : ComputableInPolyTime (fun z : QNCRegFlat ↦ z.2.2.2.1) encQNCRegFlat encUnary :=
    ComputableInPolyTime.id'.snd'.snd'.snd'.fst'
  have hℓ : ComputableInPolyTime (fun z : QNCRegFlat ↦ z.2.2.2.2) encQNCRegFlat encUnary :=
    ComputableInPolyTime.id'.snd'.snd'.snd'.snd'
  have hR : ComputableInPolyTime qncRegFlatR encQNCRegFlat encLayeredOracleCircuit := by
    have h := computableInPolyTime_restrictCircuit.comp (hC.prod hπ)
    exact h.of_enc_eq fun z ↦ congrArg encLayeredOracleCircuit (rfl : _ = qncRegFlatR z)
  have hP : ComputableInPolyTime qncRegFlatP encQNCRegFlat encLayeredOracleCircuit := by
    have h := computableInPolyTime_prefixIntervalCircuit.comp
      (hR.prod (hx.prod (hr.prod (hj.prod (ha.prod hb)))))
    exact h.of_enc_eq fun z ↦ congrArg encLayeredOracleCircuit (rfl : _ = qncRegFlatP z)
  have hPm : ComputableInPolyTime (fun z : QNCRegFlat ↦ (qncRegFlatP z).queryWidth)
      encQNCRegFlat encUnary := by
    have hq : ComputableInPolyTime LayeredOracleCircuit.queryWidth encLayeredOracleCircuit
        encUnary := by fun_prop
    exact hq.comp hP
  have hlimb : ComputableInPolyTime (fun z : QNCRegFlat ↦ trinomialLimb (qncRegFlatP z).queryWidth)
      encQNCRegFlat encUnary := computableInPolyTime_trinomialLimb.comp hPm
  have hH : ComputableInPolyTime qncRegFlatH encQNCRegFlat encLayeredCircuit := by
    have h := computableInPolyTime_substHashCircuit.comp (hP.prod (hlimb.prod hcoeffs))
    exact h.of_enc_eq fun z ↦ congrArg encLayeredCircuit (rfl : _ = qncRegFlatH z)
  have hA : ComputableInPolyTime qncRegFlatA encQNCRegFlat encLayeredCircuit := by
    have h := computableInPolyTime_qncAmplify.comp
      (hH.prod ((ComputableInPolyTime.const ([] : List Bool)).prod (hk.prod hℓ)))
    exact h.of_enc_eq fun z ↦ congrArg encLayeredCircuit (rfl : _ = qncRegFlatA z)
  have hE := (computableInPolyTime_encodeQNCCircuit (qncRegC1 c₁ c₂) (qncRegC2 c₂)).comp
    (hA.prod (ComputableInPolyTime.const ([] : List Bool)))
  exact hE.of_enc_eq fun z ↦ congrArg encBits (rfl : _ = qncRegFlatEnc c₁ c₂ z)

private lemma exists_poly_of_pt {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f encIn encOut) :
    ∃ c d : ℕ, ∀ x : α, (encOut (f x)).length ≤ c * ((encIn x).length + 1) ^ d := by
  obtain ⟨p, hp, hle⟩ := hf.polyBounded_length
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hp
  exact ⟨c, d, fun x ↦ (hle x).trans (hcd (encIn x).length)⟩

private lemma polyBounded_compose_nat {c₁ d₁ c₂ d₂ : ℕ} :
    ∃ c d : ℕ, ∀ n x : ℕ, x ≤ c₁ * (n + 1) ^ d₁ → c₂ * (x + 1) ^ d₂ ≤ c * (n + 1) ^ d := by
  refine ⟨c₂ * (c₁ + 1) ^ d₂, d₁ * d₂, fun n x hx ↦ ?_⟩
  have h1 : x + 1 ≤ (c₁ + 1) * (n + 1) ^ d₁ := by
    have : 1 ≤ (n + 1) ^ d₁ := Nat.one_le_pow _ _ (Nat.succ_pos n)
    nlinarith
  calc c₂ * (x + 1) ^ d₂
      ≤ c₂ * ((c₁ + 1) * (n + 1) ^ d₁) ^ d₂ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = c₂ * (c₁ + 1) ^ d₂ * (n + 1) ^ (d₁ * d₂) := by rw [Nat.mul_pow, ← pow_mul, mul_assoc]

/-- Uniform polynomial upper bound on
`(encodeQNCCircuit (qncRegC1 c₁ c₂) (qncRegC2 c₂) A []).length` for every intermediate circuit `A`
constructed during `algorithmicRegularityProg` on `p = ((C, x), (invEta, conf))`. -/
theorem exists_poly_encodeQNC_reg_bound (c₁ c₂ : ℕ) :
    ∃ c_bud d_bud : ℕ,
      ∀ (C : LayeredOracleCircuit) (x : List Bool) (invEta conf : ℕ),
        C.WellFormed x.length → 1 ≤ invEta →
        ∀ (π : List (List Bool × Bool)),
          π.length ≤ regStepBound C invEta conf →
          (∀ entry ∈ π, entry.1.length ≤ C.queryWidth) →
          let R := restrictCircuit C π
          ∀ (aBits bBits : List Bool) (r : Fin R.effectiveRounds) (j : Fin R.effectiveSlots),
            let P := prefixIntervalCircuit R x r.val j.val aBits bBits
            let invInner := R.effectiveRounds * R.effectiveSlots * max (4 * max invEta 1) 1
            ∀ words : Fin (2 * (P.effectiveRounds * P.effectiveSlots)) →
                BitString (2 * trinomialLimb P.queryWidth),
              let H := substHashCircuit P (trinomialLimb P.queryWidth)
                ((List.ofFn words).map List.ofFn)
              ∀ idx < estGrid (2 * max invInner 1),
                let A := qncAmplify H [] (estAmpCopies (2 * max invInner 1))
                  ((idx + 1) * (8 * estGrid (2 * max invInner 1)))
                (encodeQNCCircuit (qncRegC1 c₁ c₂) (qncRegC2 c₂) A []).length ≤
                  c_bud * ((encRegCoreIn ((C, x), (invEta, conf))).length + 1) ^ d_bud := by
  obtain ⟨c_e, d_e, hflat⟩ := exists_poly_of_pt (pt_qncRegFlat_encode c₁ c₂)
  have hC_pt : ComputableInPolyTime (fun p : RegCoreIn ↦ p.1.1) encRegCoreIn
      encLayeredOracleCircuit := ComputableInPolyTime.id'.fst'.fst'
  obtain ⟨c_m, d_m, hm_pb⟩ := exists_poly_of_pt
    ((show ComputableInPolyTime LayeredOracleCircuit.queryWidth encLayeredOracleCircuit encUnary by
      fun_prop).comp hC_pt)
  obtain ⟨c_R, d_R, hR_pb⟩ := exists_poly_of_pt (computableInPolyTime_effectiveRounds.comp hC_pt)
  obtain ⟨c_S, d_S, hS_pb⟩ := exists_poly_of_pt (computableInPolyTime_effectiveSlots.comp hC_pt)
  -- Build a single polynomial bound `c_in * (N + 1) ^ d_in` on `(encQNCRegFlat z).length`.
  have hm_le : ∀ p : RegCoreIn, p.1.1.queryWidth ≤ c_m * ((encRegCoreIn p).length + 1) ^ d_m := by
    intro p; simpa [encUnary_apply, List.length_replicate] using hm_pb p
  have hR_le : ∀ p : RegCoreIn,
      p.1.1.effectiveRounds ≤ c_R * ((encRegCoreIn p).length + 1) ^ d_R := by
    intro p; simpa [encUnary_apply, List.length_replicate] using hR_pb p
  have hS_le : ∀ p : RegCoreIn,
      p.1.1.effectiveSlots ≤ c_S * ((encRegCoreIn p).length + 1) ^ d_S := by
    intro p; simpa [encUnary_apply, List.length_replicate] using hS_pb p
  -- Uniform degree `D0 := max (max d_m d_R) (max d_S 1)` and constant `K0 := c_m + c_R + c_S + 2`.
  let D0 : ℕ := max (max d_m d_R) (max d_S 1)
  let K0 : ℕ := c_m + c_R + c_S + 2
  have hbase : ∀ (C : LayeredOracleCircuit) (x : List Bool) (invEta conf : ℕ),
      let N := (encRegCoreIn ((C, x), (invEta, conf))).length
      let U := K0 * (N + 1) ^ D0
      (encPair encLayeredOracleCircuit encBits (C, x)).length ≤ U ∧
      C.queryWidth ≤ U ∧ C.effectiveRounds ≤ U ∧ C.effectiveSlots ≤ U ∧
      invEta ≤ U ∧ conf ≤ U ∧ 1 ≤ U := by
    intro C x invEta conf N U
    have hN1 : 1 ≤ N + 1 := Nat.succ_pos N
    have hpow_ge : N + 1 ≤ (N + 1) ^ D0 := by
      calc N + 1 = (N + 1) ^ 1 := (pow_one _).symm
        _ ≤ (N + 1) ^ D0 :=
            Nat.pow_le_pow_right hN1 (le_trans (le_max_right _ _) (le_max_right _ _))
    have hK2 : 2 ≤ K0 := by dsimp only [K0]; omega
    have hNU : N ≤ U := by dsimp only [U]; nlinarith
    have hcx : (encPair encLayeredOracleCircuit encBits (C, x)).length ≤ N := by
      dsimp only [N, encRegCoreIn]; simp only [length_encPair]; omega
    have hinv : invEta ≤ N := by
      dsimp only [N, encRegCoreIn]
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    have hconf : conf ≤ N := by
      dsimp only [N, encRegCoreIn]
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    have hm' : C.queryWidth ≤ U := by
      calc C.queryWidth ≤ c_m * (N + 1) ^ d_m := hm_le ((C, x), (invEta, conf))
        _ ≤ K0 * (N + 1) ^ D0 := Nat.mul_le_mul (by dsimp only [K0]; omega)
            (Nat.pow_le_pow_right hN1 (le_trans (le_max_left _ _) (le_max_left _ _)))
    have hR' : C.effectiveRounds ≤ U := by
      calc C.effectiveRounds ≤ c_R * (N + 1) ^ d_R := hR_le ((C, x), (invEta, conf))
        _ ≤ K0 * (N + 1) ^ D0 := Nat.mul_le_mul (by dsimp only [K0]; omega)
            (Nat.pow_le_pow_right hN1 (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hS' : C.effectiveSlots ≤ U := by
      calc C.effectiveSlots ≤ c_S * (N + 1) ^ d_S := hS_le ((C, x), (invEta, conf))
        _ ≤ K0 * (N + 1) ^ D0 := Nat.mul_le_mul (by dsimp only [K0]; omega)
            (Nat.pow_le_pow_right hN1 (le_trans (le_max_left _ _) (le_max_right _ _)))
    exact ⟨hcx.trans hNU, hm', hR', hS', hinv.trans hNU, hconf.trans hNU,
      by dsimp only [U]; nlinarith⟩
  -- Every component of `z` is bounded by `C_z * U ^ 8`, hence `(encQNCRegFlat z).length` is poly.
  let C_z : ℕ := 500000
  obtain ⟨c_bud, d_bud, hcomp⟩ := polyBounded_compose_nat (c₁ := C_z * K0 ^ 8) (d₁ := 8 * D0)
    (c₂ := c_e) (d₂ := d_e)
  refine ⟨c_bud, d_bud,
    fun C x invEta conf hC hinv π hπlen hπeach ↦ ?_⟩
  intro R aBits bBits r j P invInner words H idx hidx A
  set N := (encRegCoreIn ((C, x), (invEta, conf))).length
  set U := K0 * (N + 1) ^ D0
  obtain ⟨hcx_U, hm_U, hR_U, hS_U, hinv_U, hconf_U, h1_U⟩ :
      (encPair encLayeredOracleCircuit encBits (C, x)).length ≤ U ∧
      C.queryWidth ≤ U ∧ C.effectiveRounds ≤ U ∧ C.effectiveSlots ≤ U ∧
      invEta ≤ U ∧ conf ≤ U ∧ 1 ≤ U := hbase C x invEta conf
  have hR_wf := wellFormed_restrictCircuit hC π
  have hRm : R.queryWidth = C.queryWidth := queryWidth_restrictCircuit C π
  have hRR : R.effectiveRounds = C.effectiveRounds := by
    rw [R.effectiveRounds_eq, C.effectiveRounds_eq, queryRounds_restrictCircuit]
  have hRS : R.effectiveSlots = C.effectiveSlots := by
    rw [R.effectiveSlots_eq, C.effectiveSlots_eq, maxParallelSlots_restrictCircuit]
  let a' := aBits.take (R.queryWidth + 1)
  let b' := bBits.take (R.queryWidth + 1)
  have hP_eq : prefixIntervalCircuit R x r.val j.val a' b' = P :=
    prefixIntervalCircuit_take_eq hR_wf r.val j.val aBits bBits
  let coeffs := (List.ofFn words).map List.ofFn
  let kAmp := estAmpCopies (2 * max invInner 1)
  let ℓAmp := (idx + 1) * (8 * estGrid (2 * max invInner 1))
  let z : QNCRegFlat := (((C, x), (π, (a', b'))), ((r.val, j.val), (coeffs, (kAmp, ℓAmp))))
  have hz_eval : encodeQNCCircuit (qncRegC1 c₁ c₂) (qncRegC2 c₂) A [] = qncRegFlatEnc c₁ c₂ z := by
    have hR_flat : qncRegFlatR z = R := rfl
    have hP_flat : qncRegFlatP z = P := by
      unfold qncRegFlatP; dsimp only [z]; rw [hR_flat]; exact hP_eq
    have hH_flat : qncRegFlatH z = H := by
      unfold qncRegFlatH; dsimp only [z]; rw [hP_flat]
    have hA_flat : qncRegFlatA z = A := by
      unfold qncRegFlatA; dsimp only [z]; rw [hH_flat]
    unfold qncRegFlatEnc; rw [hA_flat]
  rw [hz_eval]
  have hflat_z := hflat z
  simp only [encBits_apply] at hflat_z
  -- Bound `(encQNCRegFlat z).length ≤ C_z * U ^ 8`.
  have hU_pow : ∀ a b : ℕ, a ≤ b → U ^ a ≤ U ^ b := fun _ _ h ↦ Nat.pow_le_pow_right h1_U h
  have hD_U : regStepBound C invEta conf ≤ 133 * U ^ 7 := by
    simp only [regStepBound_eq]
    have he : max invEta 1 ≤ U := max_le hinv_U h1_U
    have hP_U : C.effectiveRounds * C.effectiveSlots ≤ U ^ 2 := by
      calc C.effectiveRounds * C.effectiveSlots ≤ U * U := Nat.mul_le_mul hR_U hS_U
        _ = U ^ 2 := by ring
    have hP2_U : (C.effectiveRounds * C.effectiveSlots) ^ 2 ≤ U ^ 4 := by
      calc (C.effectiveRounds * C.effectiveSlots) ^ 2 ≤ (U ^ 2) ^ 2 := Nat.pow_le_pow_left hP_U 2
        _ = U ^ 4 := by ring
    have he2 : (max invEta 1) ^ 2 ≤ U ^ 2 := Nat.pow_le_pow_left he 2
    have hconf3 : conf + 3 ≤ 4 * U := by omega
    have ht1 : 32 * (C.effectiveRounds * C.effectiveSlots) ^ 2 * (conf + 3) *
        (max invEta 1) ^ 2 ≤ 128 * U ^ 7 := by
      have hm1 := Nat.mul_le_mul hP2_U hconf3
      have hm2 := Nat.mul_le_mul hm1 he2
      calc 32 * (C.effectiveRounds * C.effectiveSlots) ^ 2 * (conf + 3) * (max invEta 1) ^ 2
          = 32 * ((C.effectiveRounds * C.effectiveSlots) ^ 2 * (conf + 3) *
              (max invEta 1) ^ 2) := by ring
        _ ≤ 32 * (U ^ 4 * (4 * U) * U ^ 2) := Nat.mul_le_mul_left 32 hm2
        _ = 128 * U ^ 7 := by ring
    have ht2 : 4 * (C.effectiveRounds * C.effectiveSlots) * max invEta 1 ≤ 4 * U ^ 3 := by
      have hm := Nat.mul_le_mul hP_U he
      calc 4 * (C.effectiveRounds * C.effectiveSlots) * max invEta 1
          = 4 * ((C.effectiveRounds * C.effectiveSlots) * max invEta 1) := by ring
        _ ≤ 4 * (U ^ 2 * U) := Nat.mul_le_mul_left 4 hm
        _ = 4 * U ^ 3 := by ring
    have h37 : U ^ 3 ≤ U ^ 7 := hU_pow 3 7 (by omega)
    have h07 : 1 ≤ U ^ 7 := Nat.one_le_pow _ _ h1_U
    nlinarith
  have hπ_enc : (encList (encPair encBits encBool) π).length ≤ 1197 * U ^ 8 := by
    rw [length_encList]
    have hsum : (π.map fun e ↦ 2 * (encPair encBits encBool e).length + 1).sum ≤
        (π.map fun _ ↦ 9 * U).sum :=
      List.sum_le_sum fun e he ↦ by
        rw [length_encPair]; simp only [encBits_apply, encBool_apply, List.length_singleton]
        have := hπeach e he; omega
    calc (π.map fun e ↦ 2 * (encPair encBits encBool e).length + 1).sum
        ≤ (π.map fun _ ↦ 9 * U).sum := hsum
      _ = π.length * (9 * U) := by simp [List.map_const', List.sum_replicate, smul_eq_mul]
      _ ≤ (133 * U ^ 7) * (9 * U) := Nat.mul_le_mul_right _ (hπlen.trans hD_U)
      _ = 1197 * U ^ 8 := by ring
  have hab_enc : (encPair encBits encBits (a', b')).length ≤ 7 * U := by
    rw [length_encPair]; simp only [encBits_apply]
    have ha' : a'.length ≤ R.queryWidth + 1 := List.length_take_le _ _
    have hb' : b'.length ≤ R.queryWidth + 1 := List.length_take_le _ _
    omega
  have hrj_enc : (encPair encUnary encUnary (r.val, j.val)).length ≤ 4 * U := by
    rw [length_encPair]; simp only [encUnary_apply, List.length_replicate]
    have hr' : r.val < C.effectiveRounds := hRR ▸ r.isLt
    have hj' : j.val < C.effectiveSlots := hRS ▸ j.isLt
    omega
  have hcoeffs_enc : (encList encBits coeffs).length ≤ 26 * U ^ 3 := by
    rw [length_encList]
    have hPR : P.effectiveRounds ≤ C.effectiveRounds := by
      rw [P.effectiveRounds_eq, C.effectiveRounds_eq, ← queryRounds_restrictCircuit C π]
      have h1 : P.queryRounds ≤ (restrictCircuit C π).queryRounds :=
        queryRounds_prefixIntervalCircuit_le R x r.val j.val aBits bBits
      omega
    have hPS : P.effectiveSlots ≤ C.effectiveSlots := by
      rw [P.effectiveSlots_eq, C.effectiveSlots_eq, ← maxParallelSlots_restrictCircuit C π]
      have h1 : P.maxParallelSlots ≤ (restrictCircuit C π).maxParallelSlots :=
        maxParallelSlots_prefixIntervalCircuit_le R x r.val j.val aBits bBits
      omega
    have hPm : P.queryWidth ≤ C.queryWidth :=
      (queryWidth_prefixIntervalCircuit_le R x r.val j.val aBits bBits).trans hRm.le
    have hlimb : 2 * trinomialLimb P.queryWidth ≤ 6 * U := by
      have := two_mul_trinomialLimb_le P.queryWidth; omega
    have hclen : coeffs.length ≤ 2 * U ^ 2 := by
      dsimp only [coeffs]
      simp only [List.length_map, List.length_ofFn]
      have hm := Nat.mul_le_mul (hPR.trans hR_U) (hPS.trans hS_U)
      calc 2 * (P.effectiveRounds * P.effectiveSlots) ≤ 2 * (U * U) := Nat.mul_le_mul_left 2 hm
        _ = 2 * U ^ 2 := by ring
    have hsum : (coeffs.map fun w ↦ 2 * (encBits w).length + 1).sum ≤
        (coeffs.map fun _ ↦ 13 * U).sum :=
      List.sum_le_sum fun w hw ↦ by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hw
        simp only [encBits_apply, List.length_ofFn]
        omega
    calc (coeffs.map fun w ↦ 2 * (encBits w).length + 1).sum
        ≤ (coeffs.map fun _ ↦ 13 * U).sum := hsum
      _ = coeffs.length * (13 * U) := by simp [List.map_const', List.sum_replicate, smul_eq_mul]
      _ ≤ (2 * U ^ 2) * (13 * U) := Nat.mul_le_mul_right _ hclen
      _ = 26 * U ^ 3 := by ring
  have hamp_enc : (encPair encUnary encUnary (kAmp, ℓAmp)).length ≤ 10000 * U ^ 6 := by
    rw [length_encPair]; simp only [encUnary_apply, List.length_replicate]
    have hinvI : invInner ≤ 4 * U ^ 3 := by
      dsimp only [invInner]
      rw [hRR, hRS]
      have hm1 : C.effectiveRounds * C.effectiveSlots ≤ U ^ 2 := by
        calc C.effectiveRounds * C.effectiveSlots ≤ U * U := Nat.mul_le_mul hR_U hS_U
          _ = U ^ 2 := by ring
      have hm2 : max (4 * max invEta 1) 1 ≤ 4 * U := by
        have : max invEta 1 ≤ U := max_le hinv_U h1_U; omega
      calc C.effectiveRounds * C.effectiveSlots * max (4 * max invEta 1) 1
          ≤ U ^ 2 * (4 * U) := Nat.mul_le_mul hm1 hm2
        _ = 4 * U ^ 3 := by ring
    have hg : estGrid (2 * max invInner 1) ≤ 16 * U ^ 3 := by
      simp only [estGrid_eq]
      have h1U3 : 1 ≤ U ^ 3 := Nat.one_le_pow _ _ h1_U
      have : max invInner 1 ≤ 4 * U ^ 3 := max_le hinvI (by omega)
      omega
    have hk_le : kAmp ≤ 2048 * U ^ 6 := by
      simp only [kAmp, estAmpCopies_eq]
      calc 8 * (estGrid (2 * max invInner 1)) ^ 2 ≤ 8 * (16 * U ^ 3) ^ 2 :=
            Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hg 2)
        _ = 2048 * U ^ 6 := by ring
    have hℓ_le : ℓAmp ≤ 2048 * U ^ 6 := by
      dsimp only [ℓAmp]
      have hidx1 : idx + 1 ≤ 16 * U ^ 3 := by omega
      calc (idx + 1) * (8 * estGrid (2 * max invInner 1))
          ≤ (16 * U ^ 3) * (8 * (16 * U ^ 3)) :=
            Nat.mul_le_mul hidx1 (Nat.mul_le_mul_left 8 hg)
        _ = 2048 * U ^ 6 := by ring
    have h06 : 1 ≤ U ^ 6 := Nat.one_le_pow _ _ h1_U
    omega
  have hz_len : (encQNCRegFlat z).length ≤ C_z * K0 ^ 8 * (N + 1) ^ (8 * D0) := by
    have hz_U : (encQNCRegFlat z).length ≤ C_z * U ^ 8 := by
      have h18 : U ≤ U ^ 8 := by simpa using hU_pow 1 8 (by omega)
      have h38 : U ^ 3 ≤ U ^ 8 := hU_pow 3 8 (by omega)
      have h68 : U ^ 6 ≤ U ^ 8 := hU_pow 6 8 (by omega)
      have h08 : 1 ≤ U ^ 8 := Nat.one_le_pow _ _ h1_U
      have hL1 : (encPair (encList (encPair encBits encBool))
          (encPair encBits encBits) (π, (a', b'))).length ≤ 2402 * U ^ 8 := by
        rw [length_encPair]; dsimp only; omega
      have hL2 : (encPair (encPair encLayeredOracleCircuit encBits)
          (encPair (encList (encPair encBits encBool)) (encPair encBits encBits))
          ((C, x), (π, (a', b')))).length ≤ 2405 * U ^ 8 := by
        rw [length_encPair]; dsimp only; omega
      have hR1 : (encPair (encList encBits) (encPair encUnary encUnary)
          (coeffs, (kAmp, ℓAmp))).length ≤ 10053 * U ^ 8 := by
        rw [length_encPair]; dsimp only; omega
      have hR2 : (encPair (encPair encUnary encUnary)
          (encPair (encList encBits) (encPair encUnary encUnary))
          ((r.val, j.val), (coeffs, (kAmp, ℓAmp)))).length ≤ 10062 * U ^ 8 := by
        rw [length_encPair]; dsimp only; omega
      dsimp only [encQNCRegFlat, z, C_z]
      rw [length_encPair]
      dsimp only
      omega
    calc (encQNCRegFlat z).length ≤ C_z * U ^ 8 := hz_U
      _ = C_z * K0 ^ 8 * (N + 1) ^ (8 * D0) := by
          dsimp only [U]; rw [Nat.mul_pow, ← pow_mul, mul_assoc, mul_comm D0 8]
  exact hflat_z.trans (hcomp N (encQNCRegFlat z).length hz_len)

private abbrev QNCExpFlat :=
  (LayeredOracleCircuit × List Bool) ×
  (List (List Bool × Bool) × (List (List Bool) × (ℕ × ℕ)))

private abbrev encQNCExpFlat : QNCExpFlat ↪ List Bool :=
  encPair (encPair encLayeredOracleCircuit encBits)
    (encPair (encList (encPair encBits encBool))
      (encPair (encList encBits) (encPair encUnary encUnary)))

private def qncExpFlatR (z : QNCExpFlat) : LayeredOracleCircuit :=
  restrictCircuit z.1.1 z.2.1

private def qncExpFlatH (z : QNCExpFlat) : LayeredCircuit :=
  substHashCircuit (qncExpFlatR z) (trinomialLimb (qncExpFlatR z).queryWidth) z.2.2.1

private def qncExpFlatA (z : QNCExpFlat) : LayeredCircuit :=
  qncAmplify (qncExpFlatH z) z.1.2 z.2.2.2.1 z.2.2.2.2

private def qncExpFlatEnc (c₁ c₂ : ℕ) (z : QNCExpFlat) : List Bool :=
  encodeQNCCircuit (qncRegC1 c₁ c₂) (qncRegC2 c₂) (qncExpFlatA z) []

private lemma pt_qncExpFlat_encode (c₁ c₂ : ℕ) :
    ComputableInPolyTime (qncExpFlatEnc c₁ c₂) encQNCExpFlat encBits := by
  have hC : ComputableInPolyTime (fun z : QNCExpFlat ↦ z.1.1) encQNCExpFlat
      encLayeredOracleCircuit := ComputableInPolyTime.id'.fst'.fst'
  have hx : ComputableInPolyTime (fun z : QNCExpFlat ↦ z.1.2) encQNCExpFlat encBits :=
    ComputableInPolyTime.id'.fst'.snd'
  have hπ : ComputableInPolyTime (fun z : QNCExpFlat ↦ z.2.1) encQNCExpFlat
      (encList (encPair encBits encBool)) := ComputableInPolyTime.id'.snd'.fst'
  have hcoeffs : ComputableInPolyTime (fun z : QNCExpFlat ↦ z.2.2.1) encQNCExpFlat
      (encList encBits) := ComputableInPolyTime.id'.snd'.snd'.fst'
  have hk : ComputableInPolyTime (fun z : QNCExpFlat ↦ z.2.2.2.1) encQNCExpFlat encUnary :=
    ComputableInPolyTime.id'.snd'.snd'.snd'.fst'
  have hℓ : ComputableInPolyTime (fun z : QNCExpFlat ↦ z.2.2.2.2) encQNCExpFlat encUnary :=
    ComputableInPolyTime.id'.snd'.snd'.snd'.snd'
  have hR : ComputableInPolyTime qncExpFlatR encQNCExpFlat encLayeredOracleCircuit := by
    have h := computableInPolyTime_restrictCircuit.comp (hC.prod hπ)
    exact h.of_enc_eq fun z ↦ congrArg encLayeredOracleCircuit (rfl : _ = qncExpFlatR z)
  have hRm : ComputableInPolyTime (fun z : QNCExpFlat ↦ (qncExpFlatR z).queryWidth)
      encQNCExpFlat encUnary := by
    have hq : ComputableInPolyTime LayeredOracleCircuit.queryWidth encLayeredOracleCircuit
        encUnary := by fun_prop
    exact hq.comp hR
  have hlimb : ComputableInPolyTime (fun z : QNCExpFlat ↦ trinomialLimb (qncExpFlatR z).queryWidth)
      encQNCExpFlat encUnary := computableInPolyTime_trinomialLimb.comp hRm
  have hH : ComputableInPolyTime qncExpFlatH encQNCExpFlat encLayeredCircuit := by
    have h := computableInPolyTime_substHashCircuit.comp (hR.prod (hlimb.prod hcoeffs))
    exact h.of_enc_eq fun z ↦ congrArg encLayeredCircuit (rfl : _ = qncExpFlatH z)
  have hA : ComputableInPolyTime qncExpFlatA encQNCExpFlat encLayeredCircuit := by
    have h := computableInPolyTime_qncAmplify.comp (hH.prod (hx.prod (hk.prod hℓ)))
    exact h.of_enc_eq fun z ↦ congrArg encLayeredCircuit (rfl : _ = qncExpFlatA z)
  have hE := (computableInPolyTime_encodeQNCCircuit (qncRegC1 c₁ c₂) (qncRegC2 c₂)).comp
    (hA.prod (ComputableInPolyTime.const ([] : List Bool)))
  exact hE.of_enc_eq fun z ↦ congrArg encBits (rfl : _ = qncExpFlatEnc c₁ c₂ z)

/-- Uniform polynomial upper bound on
`(encodeQNCCircuit (qncRegC1 c₁ c₂) (qncRegC2 c₂) A []).length` over every intermediate circuit `A`
constructed during `approxExpectProg` on `restrictCircuit C π` (used in `OracleImplications.lean`
for `thm:QNC equivalence`). -/
theorem exists_poly_encodeQNC_expect_bound (c₁ c₂ : ℕ) :
    ∃ c_bud d_bud : ℕ,
      ∀ (C : LayeredOracleCircuit) (x : List Bool) (invEta invEps conf : ℕ),
        1 ≤ invEta → 1 ≤ invEps →
        ∀ (π : List (List Bool × Bool)),
          π.length ≤ regStepBound C invEta conf →
          (∀ entry ∈ π, entry.1.length ≤ C.queryWidth) →
          let R := restrictCircuit C π
          ∀ words : Fin (2 * (R.effectiveRounds * R.effectiveSlots)) →
              BitString (2 * trinomialLimb R.queryWidth),
            let H := substHashCircuit R (trinomialLimb R.queryWidth)
              ((List.ofFn words).map List.ofFn)
            ∀ idx < estGrid (2 * max invEps 1),
              let A := qncAmplify H x (estAmpCopies (2 * max invEps 1))
                ((idx + 1) * (8 * estGrid (2 * max invEps 1)))
              (encodeQNCCircuit (qncRegC1 c₁ c₂) (qncRegC2 c₂) A []).length ≤
                c_bud * ((encPair encRegCoreIn encUnary
                  (((C, x), (invEta, conf)), invEps)).length + 1) ^ d_bud := by
  obtain ⟨c_e, d_e, hflat⟩ := exists_poly_of_pt (pt_qncExpFlat_encode c₁ c₂)
  let encIn := encPair encRegCoreIn encUnary
  have hC_pt : ComputableInPolyTime (fun p : RegCoreIn × ℕ ↦ p.1.1.1) encIn
      encLayeredOracleCircuit := ComputableInPolyTime.id'.fst'.fst'.fst'
  obtain ⟨c_m, d_m, hm_pb⟩ := exists_poly_of_pt
    ((show ComputableInPolyTime LayeredOracleCircuit.queryWidth encLayeredOracleCircuit encUnary by
      fun_prop).comp hC_pt)
  obtain ⟨c_R, d_R, hR_pb⟩ := exists_poly_of_pt (computableInPolyTime_effectiveRounds.comp hC_pt)
  obtain ⟨c_S, d_S, hS_pb⟩ := exists_poly_of_pt (computableInPolyTime_effectiveSlots.comp hC_pt)
  let D0 : ℕ := max (max d_m d_R) (max d_S 1)
  let K0 : ℕ := c_m + c_R + c_S + 2
  let C_z : ℕ := 100000
  obtain ⟨c_bud, d_bud, hcomp⟩ := polyBounded_compose_nat (c₁ := C_z * K0 ^ 8) (d₁ := 8 * D0)
    (c₂ := c_e) (d₂ := d_e)
  refine ⟨c_bud, d_bud, fun C x invEta invEps conf hinv hinvE π hπlen hπeach ↦ ?_⟩
  intro R words H idx hidx A
  let p : RegCoreIn × ℕ := (((C, x), (invEta, conf)), invEps)
  set N := (encIn p).length
  set U := K0 * (N + 1) ^ D0
  have hN1 : 1 ≤ N + 1 := Nat.succ_pos N
  have hpow_ge : N + 1 ≤ (N + 1) ^ D0 :=
    (pow_one _).symm.trans_le
      (Nat.pow_le_pow_right hN1 (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hK2 : 2 ≤ K0 := by dsimp only [K0]; omega
  have h1_U : 1 ≤ U := by dsimp only [U]; nlinarith
  have hNU : N ≤ U := by dsimp only [U]; nlinarith
  have hcx_U : (encPair encLayeredOracleCircuit encBits (C, x)).length ≤ U := by
    have : (encPair encLayeredOracleCircuit encBits (C, x)).length ≤ N := by
      dsimp only [N, encIn, encRegCoreIn, p]
      simp only [length_encPair]; omega
    exact this.trans hNU
  have hinv_U : invEta ≤ U := by
    have : invEta ≤ N := by
      dsimp only [N, encIn, encRegCoreIn, p]
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    exact this.trans hNU
  have hconf_U : conf ≤ U := by
    have : conf ≤ N := by
      dsimp only [N, encIn, encRegCoreIn, p]
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    exact this.trans hNU
  have hinvE_U : invEps ≤ U := by
    have : invEps ≤ N := by
      dsimp only [N, encIn, p]
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    exact this.trans hNU
  have hm_U : C.queryWidth ≤ U := by
    have h1 : C.queryWidth ≤ c_m * (N + 1) ^ d_m := by
      simpa [encUnary_apply, List.length_replicate] using hm_pb p
    exact h1.trans (Nat.mul_le_mul (by dsimp only [K0]; omega)
      (Nat.pow_le_pow_right hN1 (le_trans (le_max_left _ _) (le_max_left _ _))))
  have hR_U : C.effectiveRounds ≤ U := by
    have h1 : C.effectiveRounds ≤ c_R * (N + 1) ^ d_R := by
      simpa [encUnary_apply, List.length_replicate] using hR_pb p
    exact h1.trans (Nat.mul_le_mul (by dsimp only [K0]; omega)
      (Nat.pow_le_pow_right hN1 (le_trans (le_max_right _ _) (le_max_left _ _))))
  have hS_U : C.effectiveSlots ≤ U := by
    have h1 : C.effectiveSlots ≤ c_S * (N + 1) ^ d_S := by
      simpa [encUnary_apply, List.length_replicate] using hS_pb p
    exact h1.trans (Nat.mul_le_mul (by dsimp only [K0]; omega)
      (Nat.pow_le_pow_right hN1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hRm : R.queryWidth = C.queryWidth := queryWidth_restrictCircuit C π
  have hRR : R.effectiveRounds = C.effectiveRounds := by
    rw [R.effectiveRounds_eq, C.effectiveRounds_eq, queryRounds_restrictCircuit]
  have hRS : R.effectiveSlots = C.effectiveSlots := by
    rw [R.effectiveSlots_eq, C.effectiveSlots_eq, maxParallelSlots_restrictCircuit]
  let coeffs := (List.ofFn words).map List.ofFn
  let kAmp := estAmpCopies (2 * max invEps 1)
  let ℓAmp := (idx + 1) * (8 * estGrid (2 * max invEps 1))
  let z : QNCExpFlat := ((C, x), (π, (coeffs, (kAmp, ℓAmp))))
  have hflat_z := hflat z
  simp only [encBits_apply] at hflat_z
  have hU_pow : ∀ a b : ℕ, a ≤ b → U ^ a ≤ U ^ b := fun _ _ h ↦ Nat.pow_le_pow_right h1_U h
  have hD_U : regStepBound C invEta conf ≤ 133 * U ^ 7 := by
    simp only [regStepBound_eq]
    have he : max invEta 1 ≤ U := max_le hinv_U h1_U
    have hP_U : C.effectiveRounds * C.effectiveSlots ≤ U ^ 2 := by
      calc C.effectiveRounds * C.effectiveSlots ≤ U * U := Nat.mul_le_mul hR_U hS_U
        _ = U ^ 2 := by ring
    have hP2_U : (C.effectiveRounds * C.effectiveSlots) ^ 2 ≤ U ^ 4 := by
      calc (C.effectiveRounds * C.effectiveSlots) ^ 2 ≤ (U ^ 2) ^ 2 := Nat.pow_le_pow_left hP_U 2
        _ = U ^ 4 := by ring
    have he2 : (max invEta 1) ^ 2 ≤ U ^ 2 := Nat.pow_le_pow_left he 2
    have hconf3 : conf + 3 ≤ 4 * U := by omega
    have ht1 : 32 * (C.effectiveRounds * C.effectiveSlots) ^ 2 * (conf + 3) *
        (max invEta 1) ^ 2 ≤ 128 * U ^ 7 := by
      have hm2 := Nat.mul_le_mul (Nat.mul_le_mul hP2_U hconf3) he2
      calc 32 * (C.effectiveRounds * C.effectiveSlots) ^ 2 * (conf + 3) * (max invEta 1) ^ 2
          = 32 * ((C.effectiveRounds * C.effectiveSlots) ^ 2 * (conf + 3) *
              (max invEta 1) ^ 2) := by ring
        _ ≤ 32 * (U ^ 4 * (4 * U) * U ^ 2) := Nat.mul_le_mul_left 32 hm2
        _ = 128 * U ^ 7 := by ring
    have ht2 : 4 * (C.effectiveRounds * C.effectiveSlots) * max invEta 1 ≤ 4 * U ^ 3 := by
      have hm := Nat.mul_le_mul hP_U he
      calc 4 * (C.effectiveRounds * C.effectiveSlots) * max invEta 1
          = 4 * ((C.effectiveRounds * C.effectiveSlots) * max invEta 1) := by ring
        _ ≤ 4 * (U ^ 2 * U) := Nat.mul_le_mul_left 4 hm
        _ = 4 * U ^ 3 := by ring
    have h37 : U ^ 3 ≤ U ^ 7 := hU_pow 3 7 (by omega)
    have h07 : 1 ≤ U ^ 7 := Nat.one_le_pow _ _ h1_U
    nlinarith
  have hπ_enc : (encList (encPair encBits encBool) π).length ≤ 1197 * U ^ 8 := by
    rw [length_encList]
    have hsum : (π.map fun e ↦ 2 * (encPair encBits encBool e).length + 1).sum ≤
        (π.map fun _ ↦ 9 * U).sum :=
      List.sum_le_sum fun e he ↦ by
        rw [length_encPair]; simp only [encBits_apply, encBool_apply, List.length_singleton]
        have := hπeach e he; omega
    calc (π.map fun e ↦ 2 * (encPair encBits encBool e).length + 1).sum
        ≤ (π.map fun _ ↦ 9 * U).sum := hsum
      _ = π.length * (9 * U) := by simp [List.map_const', List.sum_replicate, smul_eq_mul]
      _ ≤ (133 * U ^ 7) * (9 * U) := Nat.mul_le_mul_right _ (hπlen.trans hD_U)
      _ = 1197 * U ^ 8 := by ring
  have hcoeffs_enc : (encList encBits coeffs).length ≤ 26 * U ^ 3 := by
    rw [length_encList]
    have hlimb : 2 * trinomialLimb R.queryWidth ≤ 6 * U := by
      have := two_mul_trinomialLimb_le R.queryWidth; omega
    have hclen : coeffs.length ≤ 2 * U ^ 2 := by
      dsimp only [coeffs]
      simp only [List.length_map, List.length_ofFn, hRR, hRS]
      have hm := Nat.mul_le_mul hR_U hS_U
      calc 2 * (C.effectiveRounds * C.effectiveSlots) ≤ 2 * (U * U) := Nat.mul_le_mul_left 2 hm
        _ = 2 * U ^ 2 := by ring
    have hsum : (coeffs.map fun w ↦ 2 * (encBits w).length + 1).sum ≤
        (coeffs.map fun _ ↦ 13 * U).sum :=
      List.sum_le_sum fun w hw ↦ by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hw
        simp only [encBits_apply, List.length_ofFn]
        omega
    calc (coeffs.map fun w ↦ 2 * (encBits w).length + 1).sum
        ≤ (coeffs.map fun _ ↦ 13 * U).sum := hsum
      _ = coeffs.length * (13 * U) := by simp [List.map_const', List.sum_replicate, smul_eq_mul]
      _ ≤ (2 * U ^ 2) * (13 * U) := Nat.mul_le_mul_right _ hclen
      _ = 26 * U ^ 3 := by ring
  have hamp_enc : (encPair encUnary encUnary (kAmp, ℓAmp)).length ≤ 1000 * U ^ 2 := by
    rw [length_encPair]; simp only [encUnary_apply, List.length_replicate]
    have hg : estGrid (2 * max invEps 1) ≤ 4 * U := by
      simp only [estGrid_eq]; have : max invEps 1 ≤ U := max_le hinvE_U h1_U; omega
    have hk_le : kAmp ≤ 128 * U ^ 2 := by
      simp only [kAmp, estAmpCopies_eq]
      calc 8 * (estGrid (2 * max invEps 1)) ^ 2 ≤ 8 * (4 * U) ^ 2 :=
            Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hg 2)
        _ = 128 * U ^ 2 := by ring
    have hℓ_le : ℓAmp ≤ 128 * U ^ 2 := by
      dsimp only [ℓAmp]
      have hidx1 : idx + 1 ≤ 4 * U := by omega
      calc (idx + 1) * (8 * estGrid (2 * max invEps 1))
          ≤ (4 * U) * (8 * (4 * U)) := Nat.mul_le_mul hidx1 (Nat.mul_le_mul_left 8 hg)
        _ = 128 * U ^ 2 := by ring
    have h02 : 1 ≤ U ^ 2 := Nat.one_le_pow _ _ h1_U
    omega
  have hz_len : (encQNCExpFlat z).length ≤ C_z * K0 ^ 8 * (N + 1) ^ (8 * D0) := by
    have hz_U : (encQNCExpFlat z).length ≤ C_z * U ^ 8 := by
      have h18 : U ≤ U ^ 8 := by simpa using hU_pow 1 8 (by omega)
      have h28 : U ^ 2 ≤ U ^ 8 := hU_pow 2 8 (by omega)
      have h38 : U ^ 3 ≤ U ^ 8 := hU_pow 3 8 (by omega)
      have h08 : 1 ≤ U ^ 8 := Nat.one_le_pow _ _ h1_U
      have hR1 : (encPair (encList encBits) (encPair encUnary encUnary)
          (coeffs, (kAmp, ℓAmp))).length ≤ 1053 * U ^ 8 := by
        rw [length_encPair]; dsimp only; omega
      have hR2 : (encPair (encList (encPair encBits encBool))
          (encPair (encList encBits) (encPair encUnary encUnary))
          (π, (coeffs, (kAmp, ℓAmp)))).length ≤ 3448 * U ^ 8 := by
        rw [length_encPair]; dsimp only; omega
      dsimp only [encQNCExpFlat, z, C_z]
      rw [length_encPair]
      dsimp only
      omega
    calc (encQNCExpFlat z).length ≤ C_z * U ^ 8 := hz_U
      _ = C_z * K0 ^ 8 * (N + 1) ^ (8 * D0) := by
          dsimp only [U]; rw [Nat.mul_pow, ← pow_mul, mul_assoc, mul_comm D0 8]
  have hz_eval : encodeQNCCircuit (qncRegC1 c₁ c₂) (qncRegC2 c₂) A [] = qncExpFlatEnc c₁ c₂ z := by
    have hR_flat : qncExpFlatR z = R := rfl
    have hH_flat : qncExpFlatH z = H := by
      unfold qncExpFlatH; dsimp only [z]; rw [hR_flat]
    have hA_flat : qncExpFlatA z = A := by
      unfold qncExpFlatA; dsimp only [z]; rw [hH_flat]
    unfold qncExpFlatEnc; rw [hA_flat]
  rw [hz_eval]
  exact hflat_z.trans (hcomp N (encQNCExpFlat z).length hz_len)

/-! ### Part 5: Claim `claim:QNC-regularity` (`oracle-implications.tex:147-150`) -/

/-- **Claim (`claim:QNC-regularity`, `oracle-implications.tex:147-150`)**:
assuming `PromiseQNC ⊆ PromiseQuasi`, for any polylogarithmic-depth parameters `(c₁, c₂)` there
exist a quasipolynomial exponent `c_tot` and a strict oracle PPT algorithm `alg` taking
`((C, x), (invEta, conf))` together with a unary quasipolynomial budget `budget` (so running in
quasipolynomial time in `(|C|, |x|, invEta, conf)` when supplied `budget = quasiBound c_tot N`)
that outputs a restriction `π` of length at most `regStepBound C invEta conf`, duplicate-free,
consistent with `O`, and making `(C.toParallelQuantumAlg x).restrictAlg (restrictionOfList m π)`
`(1 / invEta)`-regular, except with joint probability at most `(1 / 2) ^ conf` over a uniform
random oracle and internal randomness. -/
theorem claim_QNC_regularity (hSub : PromiseQNC ⊆ PromiseQuasi) (c₁ c₂ : ℕ) :
    ∃ (c_tot : ℕ)
      (alg : RegCoreIn × ℕ → WordOracleComp Unit (List (List Bool × Bool))),
      IsOraclePPTOn (Operation := Unit) (encPair encRegCoreIn encUnary)
        (encList (encPair encBits encBool)) alg ∧
      ∀ C x invEta conf budget,
        C.WellFormed x.length →
        C.depth ≤ c₁ * (Nat.clog 2 (C.width + 2)) ^ c₂ →
        1 ≤ invEta →
        quasiBound c_tot (encRegCoreIn ((C, x), (invEta, conf))).length ≤ budget →
        let m := C.queryWidth
        let N := 2 ^ (m + 1) - 1
        let D := regStepBound C invEta conf
        (𝔼 y : Fin N → Bool,
          (((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m y))
              (alg (((C, x), (invEta, conf)), budget)) ()).map Prod.fst).toOuterMeasure
            {π | ¬ (π.length ≤ D ∧ (π.map Prod.fst).Nodup ∧
                    (∀ entry ∈ π, entry.1.length ≤ m ∧ entry.2 = oracleOfFinVec m y entry.1) ∧
                    ((C.toParallelQuantumAlg x).restrictAlg
                      (restrictionOfList m π)).IsRegular ((1 : ℝ) / invEta))}).toReal) ≤
          (1 / 2 : ℝ) ^ conf := by
  obtain ⟨cQ, dec, hdec, hdec_ok⟩ :=
    exists_qnc_decider_of_subset hSub (qncRegC1 c₁ c₂) (qncRegC2 c₂)
  obtain ⟨c_bud, d_bud, hpoly⟩ := exists_poly_encodeQNC_reg_bound c₁ c₂
  obtain ⟨c_tot, B₀, hquasi⟩ := quasiBound_comp_poly cQ c_bud d_bud
  let alg : RegCoreIn × ℕ → WordOracleComp Unit (List (List Bool × Bool)) :=
    fun p ↦ algorithmicRegularityProg dec (p.1.1, (p.1.2.1, p.1.2.2, p.2 + B₀))
  have halg : IsOraclePPTOn (Operation := Unit) (encPair encRegCoreIn encUnary)
      (encList (encPair encBits encBool)) alg :=
    (isOraclePPTOn_algorithmicRegularityProg hdec).preprocess
      (ComputableInPolyTime.id'.fst'.fst'.prod
        (ComputableInPolyTime.id'.fst'.snd'.fst'.prod
          (ComputableInPolyTime.id'.fst'.snd'.snd'.prod
            (ComputableInPolyTime.unary_add' ComputableInPolyTime.id'.snd'
              (ComputableInPolyTime.const B₀)))))
  refine ⟨c_tot, alg, halg, fun C x invEta conf budget hC hD hinv hbud ↦ ?_⟩
  have hcorr := algorithmicRegularityProg_correct (dec := dec) hC hinv (conf := conf)
    (budget := budget + B₀) fun hpos π hπlen _ hπeach aBits bBits r j words idx hidx ↦ by
      intro A
      have hRwf : (restrictCircuit C π).WellFormed x.length := wellFormed_restrictCircuit hC π
      have hPwf : (prefixIntervalCircuit (restrictCircuit C π) x r.val j.val aBits
          bBits).WellFormed 0 := wellFormed_prefixIntervalCircuit hRwf r.val j.val aBits bBits
      have hclen : ((List.ofFn words).map List.ofFn).length =
          2 * ((prefixIntervalCircuit (restrictCircuit C π) x r.val j.val aBits
            bBits).effectiveRounds *
            (prefixIntervalCircuit (restrictCircuit C π) x r.val j.val aBits
            bBits).effectiveSlots) := by simp
      have hHwf : (substHashCircuit
          (prefixIntervalCircuit (restrictCircuit C π) x r.val j.val aBits bBits)
          (trinomialLimb (prefixIntervalCircuit (restrictCircuit C π) x r.val j.val aBits
            bBits).queryWidth)
          ((List.ofFn words).map List.ofFn)).WellFormed ([] : List Bool).length :=
        wellFormed_substHashCircuit hPwf (trinomialLimb_pos _) (le_two_mul_trinomialLimb _) _
      have hk1 : 1 ≤ estAmpCopies (2 * max ((restrictCircuit C π).effectiveRounds *
          (restrictCircuit C π).effectiveSlots * max (4 * max invEta 1) 1) 1) := by
        simp only [estAmpCopies_eq, estGrid_eq]
        have : 1 ≤ max (2 * max ((restrictCircuit C π).effectiveRounds *
            (restrictCircuit C π).effectiveSlots * max (4 * max invEta 1) 1) 1) 1 :=
          le_max_right _ _
        nlinarith
      have hℓ1 : 1 ≤ (idx + 1) * (8 * estGrid (2 * max ((restrictCircuit C π).effectiveRounds *
          (restrictCircuit C π).effectiveSlots * max (4 * max invEta 1) 1) 1)) := by
        simp only [estGrid_eq]
        have : 1 ≤ max (2 * max ((restrictCircuit C π).effectiveRounds *
            (restrictCircuit C π).effectiveSlots * max (4 * max invEta 1) 1) 1) 1 :=
          le_max_right _ _
        nlinarith
      have hAwf : A.WellFormed 0 := wellFormed_qncAmplify (x := []) hHwf _ _
      have hAdep : A.depth ≤ qncRegC1 c₁ c₂ * (Nat.clog 2 (A.width + 2)) ^ qncRegC2 c₂ :=
        depth_qncReg_pipeline_polylog hC hpos hD hπeach r.val j.val aBits bBits hclen hk1 hℓ1
      have hAlen := hpoly C x invEta conf hC hinv π hπlen hπeach aBits bBits r j words idx hidx
      have hAbud : quasiBound cQ (encodeQNCCircuit (qncRegC1 c₁ c₂) (qncRegC2 c₂) A []).length ≤
          budget + B₀ :=
        (quasiBound_mono hAlen).trans ((hquasi _).trans (Nat.add_le_add_right hbud B₀))
      exact hdec_ok A [] (budget + B₀) hAwf hAdep hAbud
  dsimp only at hcorr ⊢
  refine (Finset.expect_le_expect fun y _ ↦ ?_).trans hcorr
  refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun π hbad ↦ ?_
  simp only [Set.mem_ofPred_eq] at hbad ⊢
  intro ⟨hlen, hnd, hcons, hwt⟩
  exact hbad ⟨hlen, hnd, hcons,
    ParallelQuantumAlg.isRegular_of_restrictSlotWeight_le (C.toParallelQuantumAlg x)
      (restrictionOfList C.queryWidth π) hwt⟩

end Papers.arxiv_2608_19158
