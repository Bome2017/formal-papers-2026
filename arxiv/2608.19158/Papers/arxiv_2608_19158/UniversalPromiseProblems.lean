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

public import Papers.arxiv_2608_19158.ComplexityClasses
public import Papers.arxiv_2608_19158.UniversalSimSoundness

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Canonical Universal `PromiseBQP` and `PromiseQNC` Problems

This module defines the polynomial-time grid-routing instance encoders `encodeBQPCircuit` and
`encodeQNCCircuit c₁ c₂` and proves that the corresponding circuit-acceptance promise problems
`CircuitAcceptPromise` and `LayeredCircuitAcceptPromise c₁ c₂` belong to `PromiseBQP` and
`PromiseQNC` respectively, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_19158.encodeBQPCircuit`, `Papers.arxiv_2608_19158.CircuitAcceptPromise`.
* `Papers.arxiv_2608_19158.qncSimDepth`, `Papers.arxiv_2608_19158.encodeQNCCircuit`,
  `Papers.arxiv_2608_19158.LayeredCircuitAcceptPromise`.

## Main results

* `Papers.arxiv_2608_19158.computableInPolyTime_clog2`.
* `Papers.arxiv_2608_19158.computableInPolyTime_encodeBQPCircuit`,
  `Papers.arxiv_2608_19158.circuitAcceptPromise_mem_PromiseBQP`.
* `Papers.arxiv_2608_19158.computableInPolyTime_encodeQNCCircuit`,
  `Papers.arxiv_2608_19158.layeredCircuitAcceptPromise_mem_PromiseQNC`.
-/

public section

open Cslib Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

private lemma clog2_eq_find (n : ℕ) :
    Nat.clog 2 n =
      ((List.range (n + 1)).find? fun p ↦ decide (n ≤ cappedPow2 n p)).getD n := by
  have hle_n : Nat.clog 2 n ≤ n := by
    refine Nat.clog_le_of_le_pow ?_
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]; have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num); omega
  have hfind : ((List.range (n + 1)).find? fun p ↦ decide (n ≤ cappedPow2 n p)) =
      some (Nat.clog 2 n) := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨?_, List.range (Nat.clog 2 n),
      (List.range (n - Nat.clog 2 n)).map (· + (Nat.clog 2 n + 1)), ?_, ?_⟩
    · simp only [cappedPow2_eq, decide_eq_true_eq, le_min_iff, le_refl, true_and]
      exact Nat.le_pow_clog (by norm_num) n
    · have hsplit : n + 1 = Nat.clog 2 n + (1 + (n - Nat.clog 2 n)) := by omega
      conv_lhs => rw [hsplit, List.range_add, List.range_add]
      simp [List.map_map, Function.comp_def, add_assoc, add_comm]
    · intro p hp
      have hp' := List.mem_range.mp hp
      have hlt : 2 ^ p < n := Nat.pow_lt_of_lt_clog hp'
      simp only [cappedPow2_eq, Bool.not_eq_true', decide_eq_false_iff_not, le_min_iff, le_refl,
        true_and, not_le]
      exact hlt
  rw [hfind]; rfl

theorem computableInPolyTime_clog2 :
    ComputableInPolyTime (fun n ↦ Nat.clog 2 n) encUnary encUnary := by
  have htest : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ decide (p.1 ≤ cappedPow2 p.1 p.2))
      (encPair encUnary encUnary) encBool := by
    have hle : ComputableInPolyTime (fun q : ℕ × ℕ ↦ decide (q.1 ≤ q.2))
        (encPair encUnary encUnary) encBool := by fun_prop
    exact hle.comp (ComputableInPolyTime.id'.fst'.prod computableInPolyTime_cappedPow2)
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun n p ↦ decide (n ≤ cappedPow2 n p))
    (by fun_prop : ComputableInPolyTime (fun n ↦ List.range (n + 1)) encUnary (encList encUnary))
    htest
  have hget := (ComputableInPolyTime.optionGetD encUnary).comp
    (hfind.prod ComputableInPolyTime.id')
  convert hget using 1
  funext n
  exact clog2_eq_find n

private lemma two_pow_clog2_le_two_mul {B : ℕ} (hB : 1 ≤ B) : 2 ^ Nat.clog 2 B ≤ 2 * B := by
  rcases Nat.eq_or_lt_of_le hB with rfl | hgt
  · simp
  · have hpos : 0 < Nat.clog 2 B := Nat.clog_pos (by norm_num) hgt
    have hlt : 2 ^ (Nat.clog 2 B - 1) < B := Nat.pow_lt_of_lt_clog (by omega)
    have hpow : 2 ^ Nat.clog 2 B = 2 * 2 ^ (Nat.clog 2 B - 1) := by
      conv_lhs => rw [show Nat.clog 2 B = (Nat.clog 2 B - 1) + 1 by omega, pow_succ, mul_comm]
    omega

private lemma univStrideW_mono {a b : ℕ} (hab : a ≤ b) : univStrideW a ≤ univStrideW b := by
  simp only [univStrideW_eq]
  have h1 : 8 * a * a ≤ 8 * b * b :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 8 hab) hab
  have h2 : 4 * a ≤ 4 * b := Nat.mul_le_mul_left 4 hab
  omega

private lemma univInputLenW_strictMono_diag :
    StrictMono (fun p ↦ univInputLenW (2 ^ p) (2 ^ p)) := by
  intro a b hab
  have hpow : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  have hS : univStrideW (2 ^ a) ≤ univStrideW (2 ^ b) := univStrideW_mono hpow.le
  have hmul : 2 ^ a * univStrideW (2 ^ a) ≤ 2 ^ b * univStrideW (2 ^ b) :=
    Nat.mul_le_mul hpow.le hS
  dsimp only
  simp only [univInputLenW_eq]
  omega

/-- Canonical grid-routing encoding of `(C, x)` for the universal `PromiseBQP` problem. -/
def encodeBQPCircuit (C : LayeredCircuit) (x : List Bool) : List Bool :=
  let B := max (max C.width C.depth) 1
  let p := Nat.clog 2 B
  let W := cappedPow2 (2 * B) p
  encodeGridCircuitFromW p W W C x

theorem computableInPolyTime_encodeBQPCircuit :
    ComputableInPolyTime (fun p : LayeredCircuit × List Bool ↦ encodeBQPCircuit p.1 p.2)
      (encPair encLayeredCircuit encBits) encBits := by
  open scoped LayeredCircuit in
  let encIn := encPair encLayeredCircuit encBits
  have hC : ComputableInPolyTime (fun q : LayeredCircuit × List Bool ↦ q.1)
      encIn encLayeredCircuit := ComputableInPolyTime.id'.fst'
  have hx : ComputableInPolyTime (fun q : LayeredCircuit × List Bool ↦ q.2)
      encIn encBits := ComputableInPolyTime.id'.snd'
  have hW : ComputableInPolyTime (fun q : LayeredCircuit × List Bool ↦ q.1.width)
      encIn encUnary := by fun_prop
  have hD : ComputableInPolyTime (fun q : LayeredCircuit × List Bool ↦ q.1.depth)
      encIn encUnary := by
    have : (fun q : LayeredCircuit × List Bool ↦ q.1.depth) =
        fun q ↦ q.1.layers.length := funext fun q ↦ LayeredCircuit.depth_eq q.1
    rw [this]; fun_prop
  have hB : ComputableInPolyTime
      (fun q : LayeredCircuit × List Bool ↦ max (max q.1.width q.1.depth) 1)
      encIn encUnary :=
    ComputableInPolyTime.unary_max.comp
      ((ComputableInPolyTime.unary_max.comp (hW.prod hD)).prod (ComputableInPolyTime.const 1))
  have hp : ComputableInPolyTime
      (fun q : LayeredCircuit × List Bool ↦ Nat.clog 2 (max (max q.1.width q.1.depth) 1))
      encIn encUnary := computableInPolyTime_clog2.comp hB
  have h2B : ComputableInPolyTime
      (fun q : LayeredCircuit × List Bool ↦ 2 * max (max q.1.width q.1.depth) 1)
      encIn encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hB
  have hWW : ComputableInPolyTime
      (fun q : LayeredCircuit × List Bool ↦
        cappedPow2 (2 * max (max q.1.width q.1.depth) 1)
          (Nat.clog 2 (max (max q.1.width q.1.depth) 1)))
      encIn encUnary := computableInPolyTime_cappedPow2.comp (h2B.prod hp)
  exact computableInPolyTime_encodeGridCircuitFromW.comp
    (((hp.prod (hWW.prod hWW)).prod hC).prod hx)

private def pOfLenBQP (n : ℕ) : Option ℕ :=
  (List.range (n + 1)).find? fun p ↦
    univInputLenW (cappedPow2 (n + 1) p) (cappedPow2 (n + 1) p) == n

private lemma pOfLenBQP_eq_some_of_encode (C : LayeredCircuit) (x : List Bool) :
    let p := Nat.clog 2 (max (max C.width C.depth) 1)
    pOfLenBQP (encodeBQPCircuit C x).length = some p := by
  intro p
  let B := max (max C.width C.depth) 1
  have hB : 1 ≤ B := le_max_right _ _
  have hW : cappedPow2 (2 * B) p = 2 ^ p := by
    rw [cappedPow2_eq, min_eq_right (two_pow_clog2_le_two_mul hB)]
  have hlen : (encodeBQPCircuit C x).length = univInputLenW (2 ^ p) (2 ^ p) := by
    unfold encodeBQPCircuit
    change (encodeGridCircuitFromW p (cappedPow2 (2 * B) p) (cappedPow2 (2 * B) p) C x).length = _
    rw [hW, length_encodeGridCircuitFromW]
  rw [hlen]
  set n := univInputLenW (2 ^ p) (2 ^ p)
  have h2p_le : 2 ^ p ≤ n := by simp only [n, univInputLenW_eq]; omega
  have hp_le : p ≤ n := le_trans (Nat.lt_two_pow_self.le) h2p_le
  unfold pOfLenBQP
  rw [List.find?_eq_some_iff_append]
  refine ⟨?_, List.range p, (List.range (n - p)).map (· + (p + 1)), ?_, ?_⟩
  · simp only [beq_iff_eq, cappedPow2_eq, min_eq_right (by omega : 2 ^ p ≤ n + 1)]
    rfl
  · have hsplit : n + 1 = p + (1 + (n - p)) := by omega
    conv_lhs => rw [hsplit, List.range_add, List.range_add]
    simp [List.map_map, Function.comp_def, add_assoc, add_comm]
  · intro q hq
    have hqp : q < p := List.mem_range.mp hq
    have h2q : 2 ^ q < 2 ^ p := Nat.pow_lt_pow_right (by norm_num) hqp
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, cappedPow2_eq,
      min_eq_right (by omega : 2 ^ q ≤ n + 1)]
    exact Nat.ne_of_lt (univInputLenW_strictMono_diag hqp)

private lemma two_pow_le_of_pOfLenBQP_eq_some {n p : ℕ} (h : pOfLenBQP n = some p) :
    2 ^ p ≤ n ∧ univInputLenW (2 ^ p) (2 ^ p) = n := by
  have hsat := List.find?_some h
  simp only [beq_iff_eq] at hsat
  have hle : cappedPow2 (n + 1) p ≤ n := by
    have : cappedPow2 (n + 1) p ≤ univInputLenW (cappedPow2 (n + 1) p) (cappedPow2 (n + 1) p) := by
      simp only [univInputLenW_eq]; omega
    omega
  rw [cappedPow2_eq] at hle hsat
  have h2p : 2 ^ p ≤ n := by omega
  rw [min_eq_right (by omega : 2 ^ p ≤ n + 1)] at hsat
  exact ⟨h2p, hsat⟩

private def bqpSimCircuit (n : ℕ) : LayeredCircuit :=
  (pOfLenBQP n).elim ⟨max n 1, []⟩ fun p ↦
    universalLayeredSimFromW p (cappedPow2 (n + 1) p) (cappedPow2 (n + 1) p)

private lemma bqpSimCircuit_eq_of_encode (C : LayeredCircuit) (x : List Bool) :
    let p := Nat.clog 2 (max (max C.width C.depth) 1)
    bqpSimCircuit (encodeBQPCircuit C x).length = universalLayeredSimFromW p (2 ^ p) (2 ^ p) := by
  intro p
  have hp : pOfLenBQP (encodeBQPCircuit C x).length = some p := pOfLenBQP_eq_some_of_encode C x
  have h2p : 2 ^ p ≤ (encodeBQPCircuit C x).length := (two_pow_le_of_pOfLenBQP_eq_some hp).1
  unfold bqpSimCircuit
  simp only [hp, Option.elim_some, cappedPow2_eq,
    min_eq_right (by omega : 2 ^ p ≤ (encodeBQPCircuit C x).length + 1)]

private lemma acceptProb_bqpSimCircuit_encode {C : LayeredCircuit} {x : List Bool}
    (hC : C.WellFormed x.length) :
    (bqpSimCircuit (encodeBQPCircuit C x).length).acceptProb (encodeBQPCircuit C x) =
      C.acceptProb x := by
  let B := max (max C.width C.depth) 1
  let p := Nat.clog 2 B
  have hB : 1 ≤ B := le_max_right _ _
  have hW : cappedPow2 (2 * B) p = 2 ^ p := by
    rw [cappedPow2_eq, min_eq_right (two_pow_clog2_le_two_mul hB)]
  have hCw : C.width ≤ 2 ^ p :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (Nat.le_pow_clog (by norm_num) B)
  have hCd : C.depth ≤ 2 ^ p :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (Nat.le_pow_clog (by norm_num) B)
  rw [bqpSimCircuit_eq_of_encode]
  unfold encodeBQPCircuit
  change (universalLayeredSimFromW p (2 ^ p) (2 ^ p)).acceptProb
    (encodeGridCircuitFromW p (cappedPow2 (2 * B) p) (cappedPow2 (2 * B) p) C x) = _
  rw [hW]
  exact acceptProb_universalLayeredSim hC hCw hCd

/-- Universal `PromiseBQP` problem: encoded well-formed layered quantum circuits `(C, x)` whose
acceptance probability is at least `2/3` (`yes`) vs. at most `1/3` (`no`). -/
def CircuitAcceptPromise : PromiseProblem (List Bool) where
  yes := {w | ∃ C x, C.WellFormed x.length ∧ w = encodeBQPCircuit C x ∧ 2 / 3 ≤ C.acceptProb x}
  no := {w | ∃ C x, C.WellFormed x.length ∧ w = encodeBQPCircuit C x ∧ C.acceptProb x ≤ 1 / 3}
  disjoint := Set.disjoint_left.mpr fun w ⟨C₁, x₁, hC₁, hw₁, hyes⟩ ⟨C₂, x₂, hC₂, hw₂, hno⟩ ↦ by
    have h1 := acceptProb_bqpSimCircuit_encode hC₁
    have h2 := acceptProb_bqpSimCircuit_encode hC₂
    rw [← hw₁] at h1; rw [← hw₂] at h2
    linarith

private lemma computableInPolyTime_univInputLenW :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ univInputLenW p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  simp only [univInputLenW_eq, univStrideW_eq]
  fun_prop

private lemma pt_cappedPow2_succ :
    ComputableInPolyTime (fun q : ℕ × ℕ ↦ cappedPow2 (q.1 + 1) q.2)
      (encPair encUnary encUnary) encUnary :=
  computableInPolyTime_cappedPow2.comp
    ((ComputableInPolyTime.unary_add' ComputableInPolyTime.id'.fst'
      (ComputableInPolyTime.const 1)).prod ComputableInPolyTime.id'.snd')

private lemma computableInPolyTime_pOfLenBQP :
    ComputableInPolyTime pOfLenBQP encUnary (encOption encUnary) := by
  have hW := pt_cappedPow2_succ
  have htest : ComputableInPolyTime
      (fun q : ℕ × ℕ ↦ univInputLenW (cappedPow2 (q.1 + 1) q.2) (cappedPow2 (q.1 + 1) q.2) == q.1)
      (encPair encUnary encUnary) encBool :=
    ComputableInPolyTime.unary_beq (computableInPolyTime_univInputLenW.comp (hW.prod hW))
      ComputableInPolyTime.id'.fst'
  exact ComputableInPolyTime.findWithInput (by fun_prop) htest

private lemma computableInPolyTime_emptyLayered :
    ComputableInPolyTime (fun n ↦ ({ width := max n 1, layers := [] } : LayeredCircuit))
      encUnary encLayeredCircuit := by
  open scoped LayeredCircuit in
  have hm : ComputableInPolyTime (fun n ↦ max n 1) encUnary encUnary :=
    ComputableInPolyTime.unary_max.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1))
  exact encLayeredCircuit_mk_polyTime hm (ComputableInPolyTime.const ([] : List (List GateCode)))

private lemma computableInPolyTime_bqpSimBody :
    ComputableInPolyTime
      (fun q : ℕ × ℕ ↦ universalLayeredSimFromW q.2
        (cappedPow2 (q.1 + 1) q.2) (cappedPow2 (q.1 + 1) q.2))
      (encPair encUnary encUnary) encLayeredCircuit := by
  have hW := pt_cappedPow2_succ
  have h0 : ComputableInPolyTime
      (fun q : ℕ × ℕ ↦ (q.2, cappedPow2 (q.1 + 1) q.2, cappedPow2 (q.1 + 1) q.2))
      (encPair encUnary encUnary) (encPair encUnary (encPair encUnary encUnary)) :=
    ComputableInPolyTime.id'.snd'.prod (hW.prod hW)
  exact h0.trans computableInPolyTime_universalLayeredSimFromW

private lemma computableInPolyTime_bqpSimCircuit :
    ComputableInPolyTime bqpSimCircuit encUnary encLayeredCircuit :=
  ComputableInPolyTime.optionElimWithInput computableInPolyTime_pOfLenBQP
    computableInPolyTime_emptyLayered computableInPolyTime_bqpSimBody

/-- `CircuitAcceptPromise ∈ PromiseBQP`. -/
theorem circuitAcceptPromise_mem_PromiseBQP : CircuitAcceptPromise ∈ PromiseBQP := by
  rw [mem_PromiseBQP_iff]
  open scoped LayeredCircuit in
  have hwf : ∀ n, (bqpSimCircuit n).WellFormed n := fun n ↦ by
    unfold bqpSimCircuit
    cases hp : pOfLenBQP n with
    | none =>
      simp only [Option.elim_none, LayeredCircuit.wellFormed_iff]
      exact ⟨le_max_left _ _, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), by simp⟩
    | some p =>
      rcases two_pow_le_of_pOfLenBQP_eq_some hp with ⟨h2p, hlen⟩
      simp only [Option.elim_some, cappedPow2_eq,
        min_eq_right (by omega : 2 ^ p ≤ n + 1)]
      rw [← hlen]
      exact wellFormed_universalLayeredSimFromW p (2 ^ p)
  have hwidth : ComputableInPolyTime (fun n ↦ (bqpSimCircuit n).width) encUnary encUnary :=
    (by fun_prop : ComputableInPolyTime LayeredCircuit.width encLayeredCircuit encUnary).comp
      computableInPolyTime_bqpSimCircuit
  have hlayers : ComputableInPolyTime (fun n ↦ (bqpSimCircuit n).layers)
      encUnary (encList (encList encGateCode)) :=
    (by fun_prop : ComputableInPolyTime LayeredCircuit.layers encLayeredCircuit
      (encList (encList encGateCode))).comp computableInPolyTime_bqpSimCircuit
  refine ⟨{
    width := fun n ↦ (bqpSimCircuit n).width
    gates := fun n ↦ (bqpSimCircuit n).layers.flatten
    computableInPolyTime_width := hwidth
    computableInPolyTime_gates := (ComputableInPolyTime.flatten encGateCode).comp hlayers
    le_width := fun n ↦ ((LayeredCircuit.wellFormed_iff _ _).mp (hwf n)).1
    width_pos := fun n ↦ ((LayeredCircuit.wellFormed_iff _ _).mp (hwf n)).2.1
    wellFormed := fun n ↦ by
      simpa only [LayeredCircuit.toCodes_eq] using LayeredCircuit.wellFormed_toCodes (hwf n)
  }, ?_, ?_⟩
  · rintro w ⟨C, x, hC, rfl, hyes⟩
    simp only [UniformCircuitFamily.acceptProb, ← LayeredCircuit.acceptProb_eq,
      acceptProb_bqpSimCircuit_encode hC]
    exact hyes
  · rintro w ⟨C, x, hC, rfl, hno⟩
    simp only [UniformCircuitFamily.acceptProb, ← LayeredCircuit.acceptProb_eq,
      acceptProb_bqpSimCircuit_encode hC]
    exact hno

/-! ### Universal `PromiseQNC` Problem `LayeredCircuitAcceptPromise` -/

/-- Depth budget `c₁ * (p + 2) ^ c₂` used by the universal `PromiseQNC` simulator at width `2^p`. -/
@[expose] def qncSimDepth (c₁ c₂ p : ℕ) : ℕ := c₁ * (p + 2) ^ c₂

private lemma univInputLenW_strictMono_qnc (c₁ c₂ : ℕ) :
    StrictMono (fun p ↦ univInputLenW (2 ^ p) (qncSimDepth c₁ c₂ p)) := by
  intro a b hab
  have hpow : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  have hD : qncSimDepth c₁ c₂ a ≤ qncSimDepth c₁ c₂ b :=
    Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega) c₂)
  have hS : univStrideW (2 ^ a) ≤ univStrideW (2 ^ b) := univStrideW_mono hpow.le
  have hmul : qncSimDepth c₁ c₂ a * univStrideW (2 ^ a) ≤
      qncSimDepth c₁ c₂ b * univStrideW (2 ^ b) := Nat.mul_le_mul hD hS
  dsimp only
  simp only [univInputLenW_eq]
  omega

/-- Canonical grid-routing encoding of `(C, x)` for the universal `PromiseQNC` problem with depth
parameter `(c₁, c₂)`. -/
def encodeQNCCircuit (c₁ c₂ : ℕ) (C : LayeredCircuit) (x : List Bool) : List Bool :=
  let B := max C.width 1
  let p := Nat.clog 2 B
  let W := cappedPow2 (2 * B) p
  encodeGridCircuitFromW p W (qncSimDepth c₁ c₂ p) C x

theorem computableInPolyTime_encodeQNCCircuit (c₁ c₂ : ℕ) :
    ComputableInPolyTime (fun p : LayeredCircuit × List Bool ↦ encodeQNCCircuit c₁ c₂ p.1 p.2)
      (encPair encLayeredCircuit encBits) encBits := by
  open scoped LayeredCircuit in
  let encIn := encPair encLayeredCircuit encBits
  have hC : ComputableInPolyTime (fun q : LayeredCircuit × List Bool ↦ q.1)
      encIn encLayeredCircuit := ComputableInPolyTime.id'.fst'
  have hx : ComputableInPolyTime (fun q : LayeredCircuit × List Bool ↦ q.2)
      encIn encBits := ComputableInPolyTime.id'.snd'
  have hW : ComputableInPolyTime (fun q : LayeredCircuit × List Bool ↦ q.1.width)
      encIn encUnary := by fun_prop
  have hB : ComputableInPolyTime (fun q : LayeredCircuit × List Bool ↦ max q.1.width 1)
      encIn encUnary :=
    ComputableInPolyTime.unary_max.comp (hW.prod (ComputableInPolyTime.const 1))
  have hp : ComputableInPolyTime
      (fun q : LayeredCircuit × List Bool ↦ Nat.clog 2 (max q.1.width 1))
      encIn encUnary := computableInPolyTime_clog2.comp hB
  have h2B : ComputableInPolyTime (fun q : LayeredCircuit × List Bool ↦ 2 * max q.1.width 1)
      encIn encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hB
  have hWW : ComputableInPolyTime
      (fun q : LayeredCircuit × List Bool ↦
        cappedPow2 (2 * max q.1.width 1) (Nat.clog 2 (max q.1.width 1)))
      encIn encUnary := computableInPolyTime_cappedPow2.comp (h2B.prod hp)
  have hD : ComputableInPolyTime
      (fun q : LayeredCircuit × List Bool ↦ qncSimDepth c₁ c₂ (Nat.clog 2 (max q.1.width 1)))
      encIn encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c₁)
      ((ComputableInPolyTime.unary_pow c₂).comp
        (ComputableInPolyTime.unary_add' hp (ComputableInPolyTime.const 2)))
  exact computableInPolyTime_encodeGridCircuitFromW.comp
    (((hp.prod (hWW.prod hD)).prod hC).prod hx)

private def pOfLenQNC (c₁ c₂ n : ℕ) : Option ℕ :=
  (List.range (n + 1)).find? fun p ↦
    univInputLenW (cappedPow2 (n + 1) p) (qncSimDepth c₁ c₂ p) == n

private lemma pOfLenQNC_eq_some_of_encode (c₁ c₂ : ℕ) (C : LayeredCircuit) (x : List Bool) :
    let p := Nat.clog 2 (max C.width 1)
    pOfLenQNC c₁ c₂ (encodeQNCCircuit c₁ c₂ C x).length = some p := by
  intro p
  let B := max C.width 1
  have hB : 1 ≤ B := le_max_right _ _
  have hW : cappedPow2 (2 * B) p = 2 ^ p := by
    rw [cappedPow2_eq, min_eq_right (two_pow_clog2_le_two_mul hB)]
  have hlen : (encodeQNCCircuit c₁ c₂ C x).length =
      univInputLenW (2 ^ p) (qncSimDepth c₁ c₂ p) := by
    unfold encodeQNCCircuit
    change (encodeGridCircuitFromW p (cappedPow2 (2 * B) p) (qncSimDepth c₁ c₂ p) C x).length = _
    rw [hW, length_encodeGridCircuitFromW]
  rw [hlen]
  set n := univInputLenW (2 ^ p) (qncSimDepth c₁ c₂ p)
  have h2p_le : 2 ^ p ≤ n := by simp only [n, univInputLenW_eq]; omega
  have hp_le : p ≤ n := le_trans (Nat.lt_two_pow_self.le) h2p_le
  unfold pOfLenQNC
  rw [List.find?_eq_some_iff_append]
  refine ⟨?_, List.range p, (List.range (n - p)).map (· + (p + 1)), ?_, ?_⟩
  · simp only [beq_iff_eq, cappedPow2_eq, min_eq_right (by omega : 2 ^ p ≤ n + 1)]
    rfl
  · have hsplit : n + 1 = p + (1 + (n - p)) := by omega
    conv_lhs => rw [hsplit, List.range_add, List.range_add]
    simp [List.map_map, Function.comp_def, add_assoc, add_comm]
  · intro q hq
    have hqp : q < p := List.mem_range.mp hq
    have h2q : 2 ^ q < 2 ^ p := Nat.pow_lt_pow_right (by norm_num) hqp
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, cappedPow2_eq,
      min_eq_right (by omega : 2 ^ q ≤ n + 1)]
    exact Nat.ne_of_lt (univInputLenW_strictMono_qnc c₁ c₂ hqp)

private lemma two_pow_le_of_pOfLenQNC_eq_some {c₁ c₂ n p : ℕ} (h : pOfLenQNC c₁ c₂ n = some p) :
    2 ^ p ≤ n ∧ univInputLenW (2 ^ p) (qncSimDepth c₁ c₂ p) = n := by
  have hsat := List.find?_some h
  simp only [beq_iff_eq] at hsat
  have hle : cappedPow2 (n + 1) p ≤ n := by
    have : cappedPow2 (n + 1) p ≤ univInputLenW (cappedPow2 (n + 1) p) (qncSimDepth c₁ c₂ p) := by
      simp only [univInputLenW_eq]; omega
    omega
  rw [cappedPow2_eq] at hle hsat
  have h2p : 2 ^ p ≤ n := by omega
  rw [min_eq_right (by omega : 2 ^ p ≤ n + 1)] at hsat
  exact ⟨h2p, hsat⟩

private def qncSimCircuit (c₁ c₂ n : ℕ) : LayeredCircuit :=
  (pOfLenQNC c₁ c₂ n).elim ⟨max n 1, []⟩ fun p ↦
    universalLayeredSimFromW p (cappedPow2 (n + 1) p) (qncSimDepth c₁ c₂ p)

private lemma qncSimCircuit_eq_of_encode (c₁ c₂ : ℕ) (C : LayeredCircuit) (x : List Bool) :
    let p := Nat.clog 2 (max C.width 1)
    qncSimCircuit c₁ c₂ (encodeQNCCircuit c₁ c₂ C x).length =
      universalLayeredSimFromW p (2 ^ p) (qncSimDepth c₁ c₂ p) := by
  intro p
  have hp : pOfLenQNC c₁ c₂ (encodeQNCCircuit c₁ c₂ C x).length = some p :=
    pOfLenQNC_eq_some_of_encode c₁ c₂ C x
  have h2p : 2 ^ p ≤ (encodeQNCCircuit c₁ c₂ C x).length :=
    (two_pow_le_of_pOfLenQNC_eq_some hp).1
  unfold qncSimCircuit
  simp only [hp, Option.elim_some, cappedPow2_eq,
    min_eq_right (by omega : 2 ^ p ≤ (encodeQNCCircuit c₁ c₂ C x).length + 1)]

private lemma acceptProb_qncSimCircuit_encode {c₁ c₂ : ℕ} {C : LayeredCircuit} {x : List Bool}
    (hC : C.WellFormed x.length) (hCd : C.depth ≤ c₁ * (Nat.clog 2 (C.width + 2)) ^ c₂) :
    (qncSimCircuit c₁ c₂ (encodeQNCCircuit c₁ c₂ C x).length).acceptProb
      (encodeQNCCircuit c₁ c₂ C x) = C.acceptProb x := by
  let B := max C.width 1
  let p := Nat.clog 2 B
  have hB : 1 ≤ B := le_max_right _ _
  have hW : cappedPow2 (2 * B) p = 2 ^ p := by
    rw [cappedPow2_eq, min_eq_right (two_pow_clog2_le_two_mul hB)]
  have hCw : C.width ≤ 2 ^ p :=
    le_trans (le_max_left _ _) (Nat.le_pow_clog (by norm_num) B)
  have hclog : Nat.clog 2 (C.width + 2) ≤ p + 2 := by
    refine Nat.clog_le_of_le_pow ?_
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 2 ^ (p + 2) = 4 * 2 ^ p := by rw [pow_add]; ring
    omega
  have hCd' : C.depth ≤ qncSimDepth c₁ c₂ p :=
    le_trans hCd (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hclog c₂))
  rw [qncSimCircuit_eq_of_encode]
  unfold encodeQNCCircuit
  change (universalLayeredSimFromW p (2 ^ p) (qncSimDepth c₁ c₂ p)).acceptProb
    (encodeGridCircuitFromW p (cappedPow2 (2 * B) p) (qncSimDepth c₁ c₂ p) C x) = _
  rw [hW]
  exact acceptProb_universalLayeredSim hC hCw hCd'

/-- Universal `PromiseQNC` problem for layered quantum circuits of depth at most
`c₁ * (⌈log₂(width + 2)⌉) ^ c₂`. -/
def LayeredCircuitAcceptPromise (c₁ c₂ : ℕ) : PromiseProblem (List Bool) where
  yes := {w | ∃ C x, C.WellFormed x.length ∧ C.depth ≤ c₁ * (Nat.clog 2 (C.width + 2)) ^ c₂ ∧
    w = encodeQNCCircuit c₁ c₂ C x ∧ 2 / 3 ≤ C.acceptProb x}
  no := {w | ∃ C x, C.WellFormed x.length ∧ C.depth ≤ c₁ * (Nat.clog 2 (C.width + 2)) ^ c₂ ∧
    w = encodeQNCCircuit c₁ c₂ C x ∧ C.acceptProb x ≤ 1 / 3}
  disjoint := Set.disjoint_left.mpr fun w ⟨C₁, x₁, hC₁, hD₁, hw₁, hyes⟩
      ⟨C₂, x₂, hC₂, hD₂, hw₂, hno⟩ ↦ by
    have h1 := acceptProb_qncSimCircuit_encode hC₁ hD₁
    have h2 := acceptProb_qncSimCircuit_encode hC₂ hD₂
    rw [← hw₁] at h1; rw [← hw₂] at h2
    linarith

private lemma pt_qncSimDepth (c₁ c₂ : ℕ) :
    ComputableInPolyTime (fun q : ℕ × ℕ ↦ qncSimDepth c₁ c₂ q.2)
      (encPair encUnary encUnary) encUnary :=
  ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c₁)
    ((ComputableInPolyTime.unary_pow c₂).comp
      (ComputableInPolyTime.unary_add' ComputableInPolyTime.id'.snd'
        (ComputableInPolyTime.const 2)))

private lemma computableInPolyTime_pOfLenQNC (c₁ c₂ : ℕ) :
    ComputableInPolyTime (pOfLenQNC c₁ c₂) encUnary (encOption encUnary) := by
  have hW := pt_cappedPow2_succ
  have hD := pt_qncSimDepth c₁ c₂
  have htest : ComputableInPolyTime
      (fun q : ℕ × ℕ ↦ univInputLenW (cappedPow2 (q.1 + 1) q.2) (qncSimDepth c₁ c₂ q.2) == q.1)
      (encPair encUnary encUnary) encBool :=
    ComputableInPolyTime.unary_beq (computableInPolyTime_univInputLenW.comp (hW.prod hD))
      ComputableInPolyTime.id'.fst'
  exact ComputableInPolyTime.findWithInput (by fun_prop) htest

private lemma computableInPolyTime_qncSimCircuit (c₁ c₂ : ℕ) :
    ComputableInPolyTime (qncSimCircuit c₁ c₂) encUnary encLayeredCircuit := by
  have hW := pt_cappedPow2_succ
  have hD := pt_qncSimDepth c₁ c₂
  have h0 : ComputableInPolyTime
      (fun q : ℕ × ℕ ↦ (q.2, cappedPow2 (q.1 + 1) q.2, qncSimDepth c₁ c₂ q.2))
      (encPair encUnary encUnary) (encPair encUnary (encPair encUnary encUnary)) :=
    ComputableInPolyTime.id'.snd'.prod (hW.prod hD)
  have hbody : ComputableInPolyTime
      (fun q : ℕ × ℕ ↦ universalLayeredSimFromW q.2 (cappedPow2 (q.1 + 1) q.2)
        (qncSimDepth c₁ c₂ q.2))
      (encPair encUnary encUnary) encLayeredCircuit :=
    h0.trans computableInPolyTime_universalLayeredSimFromW
  exact ComputableInPolyTime.optionElimWithInput (computableInPolyTime_pOfLenQNC c₁ c₂)
    computableInPolyTime_emptyLayered hbody

/-- `LayeredCircuitAcceptPromise c₁ c₂ ∈ PromiseQNC`. -/
theorem layeredCircuitAcceptPromise_mem_PromiseQNC (c₁ c₂ : ℕ) :
    LayeredCircuitAcceptPromise c₁ c₂ ∈ PromiseQNC := by
  rw [mem_PromiseQNC_iff]
  refine ⟨{
    circuit := qncSimCircuit c₁ c₂
    computableInPolyTime_circuit := computableInPolyTime_qncSimCircuit c₁ c₂
    wellFormed := fun n ↦ by
      unfold qncSimCircuit
      cases hp : pOfLenQNC c₁ c₂ n with
      | none =>
        simp only [Option.elim_none, LayeredCircuit.wellFormed_iff]
        exact ⟨le_max_left _ _, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), by simp⟩
      | some p =>
        rcases two_pow_le_of_pOfLenQNC_eq_some hp with ⟨h2p, hlen⟩
        simp only [Option.elim_some, cappedPow2_eq,
          min_eq_right (by omega : 2 ^ p ≤ n + 1)]
        rw [← hlen]
        exact wellFormed_universalLayeredSimFromW p (qncSimDepth c₁ c₂ p)
    polylog_depth := ⟨48 * c₁ * 3 ^ c₂, c₂ + 1, fun n ↦ by
      unfold qncSimCircuit
      cases hp : pOfLenQNC c₁ c₂ n with
      | none =>
        simp [LayeredCircuit.depth_eq]
      | some p =>
        rcases two_pow_le_of_pOfLenQNC_eq_some hp with ⟨h2p, _⟩
        simp only [Option.elim_some, cappedPow2_eq,
          min_eq_right (by omega : 2 ^ p ≤ n + 1), depth_universalLayeredSimFromW, qncSimDepth]
        set L := Nat.clog 2 (n + 2)
        have hLpos : 1 ≤ L := Nat.clog_pos (by norm_num) (by omega)
        have hpL : p ≤ L := by
          have : p = Nat.clog 2 (2 ^ p) := (Nat.clog_pow 2 p (by norm_num)).symm
          rw [this]
          exact Nat.clog_mono_right 2 (by omega)
        have h1 : p + 2 ≤ 3 * L := by omega
        have h2 : 12 * p + 36 ≤ 48 * L := by omega
        have hpow : (p + 2) ^ c₂ ≤ 3 ^ c₂ * L ^ c₂ := by
          rw [← mul_pow]
          exact Nat.pow_le_pow_left h1 c₂
        have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left c₁ hpow) h2
        calc
          c₁ * (p + 2) ^ c₂ * (12 * p + 36)
              ≤ c₁ * (3 ^ c₂ * L ^ c₂) * (48 * L) := hprod
          _ = 48 * c₁ * 3 ^ c₂ * L ^ (c₂ + 1) := by rw [pow_succ]; ring⟩
  }, ?_, ?_⟩
  · rintro w ⟨C, x, hC, hD, rfl, hyes⟩
    rw [UniformQNCFamily.acceptProb_eq, acceptProb_qncSimCircuit_encode hC hD]
    exact hyes
  · rintro w ⟨C, x, hC, hD, rfl, hno⟩
    rw [UniformQNCFamily.acceptProb_eq, acceptProb_qncSimCircuit_encode hC hD]
    exact hno

/-- Membership in `CircuitAcceptPromise.yes`. -/
lemma mem_CircuitAcceptPromise_yes {w : List Bool} :
    w ∈ CircuitAcceptPromise.yes ↔
      ∃ C x, C.WellFormed x.length ∧ w = encodeBQPCircuit C x ∧ 2 / 3 ≤ C.acceptProb x :=
  Iff.rfl

/-- Membership in `CircuitAcceptPromise.no`. -/
lemma mem_CircuitAcceptPromise_no {w : List Bool} :
    w ∈ CircuitAcceptPromise.no ↔
      ∃ C x, C.WellFormed x.length ∧ w = encodeBQPCircuit C x ∧ C.acceptProb x ≤ 1 / 3 :=
  Iff.rfl

/-- Membership in `(LayeredCircuitAcceptPromise c₁ c₂).yes`. -/
lemma mem_LayeredCircuitAcceptPromise_yes {c₁ c₂ : ℕ} {w : List Bool} :
    w ∈ (LayeredCircuitAcceptPromise c₁ c₂).yes ↔
      ∃ C x, C.WellFormed x.length ∧ C.depth ≤ c₁ * (Nat.clog 2 (C.width + 2)) ^ c₂ ∧
        w = encodeQNCCircuit c₁ c₂ C x ∧ 2 / 3 ≤ C.acceptProb x :=
  Iff.rfl

/-- Membership in `(LayeredCircuitAcceptPromise c₁ c₂).no`. -/
lemma mem_LayeredCircuitAcceptPromise_no {c₁ c₂ : ℕ} {w : List Bool} :
    w ∈ (LayeredCircuitAcceptPromise c₁ c₂).no ↔
      ∃ C x, C.WellFormed x.length ∧ C.depth ≤ c₁ * (Nat.clog 2 (C.width + 2)) ^ c₂ ∧
        w = encodeQNCCircuit c₁ c₂ C x ∧ C.acceptProb x ≤ 1 / 3 :=
  Iff.rfl

end Papers.arxiv_2608_19158
