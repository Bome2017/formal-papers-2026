module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijie Chen, Yang Hu, and Hanlin Ren, "New
   Algebrization Barriers to Circuit Lower Bounds via Communication Complexity of Missing-String",
   lipics-itcs-2026-37, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.37. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_37.Defs

import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Countable.Defs
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2026_37.MultilinearSimulation
import Papers.lipics_itcs_2026_37.OracleSliceCircuits
import Papers.lipics_itcs_2026_37.WinWinCommunication

/-!
# Almost-Everywhere Algebrization Barrier for `BPE` (Theorem 5)

This module proves **Theorem 5** (Section 1.2): there exists an oracle `A₂` and its multilinear
extension `mleOracle A₂` such that `BPE^{Ã₂} ⊆ SIZE^{A₂}[O(n)]` on ALL input lengths.

## Proof outline

1. Choose a geometric length schedule `bpeLen i = 2 ^ (i + 5)` with `XOR-Missing-String`
   instances of dimensions `n_i = 2 ^ (bpeLen i)` and `m_i = 2 ^ (30 * bpeLen i)`, encoded at
   strictly increasing oracle arities `31 * bpeLen i + 1`.
2. At each stage `i`, bundle all active `(BPE machine, input length ℓ)` pairs fitting in time
   `2 ^ (2 * bpeLen i)` into a single randomized list-solver protocol `bpeStageProtocol t i`
   outputting padded truth tables of length `2 ^ (bpeLen i)`.
3. Apply the win-win list-solver lower bound (`winwin_list_lower_bound`, Theorem 6) at every
   finite horizon `t`, and extract an infinite oracle `oracleA2` via König's lemma
   (`koenig_infinite_branch`) using query-length locality (`bpeDep i = 2 * bpeLen i + 1`).
4. For any `L ∈ BPEWithOracle (mleOracle oracleA2)` and any `ℓ : ℕ`, pick the smallest stage `i`
   covering `(M, ℓ)`; then `bpeLen i = O(ℓ + 1)` and `padTruthTable` is a non-solution at stage
   `i`, yielding an `oracleA2`-circuit `xorNonSolCircuitPad` of wire size `62 * bpeLen i + 8 =
   O(ℓ + 1)`.
-/

public section

namespace Papers.lipics_itcs_2026_37

open Cslib Cslib.BitString Cslib.Communication Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.Complexity Cslib.Probability Turing Turing.MultiTapePTM Finset

private theorem pmf_pi_uniform_toReal {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (s : Finset (ι → α)) :
    ((PMF.pi fun _ : ι => PMF.uniformOfFintype α).toOuterMeasure (s : Set (ι → α))).toReal =
      (s.card : ℝ) / (Fintype.card (ι → α) : ℝ) := by
  rw [PMF.pi_uniformOfFintype, PMF.toOuterMeasure_apply_finset]
  simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]

private theorem pmf_toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    ((p.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
      ((PMF.toOuterMeasure_apply_eq_one_iff (p := p) (s := Set.univ)).mpr (Set.subset_univ _)))

private def piCoordSplit {ι : Type*} [DecidableEq ι] (α : ι → Type*) (i : ι) :
    (∀ j : ι, α j) ≃ α i × (∀ j : {j : ι // j ≠ i}, α j.1) where
  toFun r := (r i, fun j => r j.1)
  invFun p j := if h : j = i then h ▸ p.1 else p.2 ⟨j, h⟩
  left_inv r := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  right_inv := fun ⟨r0, rest⟩ => by
    refine Prod.ext (by simp) ?_
    funext j
    simp [j.2]

private theorem bool_hoeffding_lower {α : Type*} [Fintype α] [Nonempty α]
    (f : α → Bool) (K : ℕ) {q μ δ : ℝ} (S : Finset (Fin K → α))
    (hδ : 0 ≤ δ)
    (hmean_ge :
      q ≤ ((Finset.univ.filter fun a : α => f a = true).card : ℝ) / (Fintype.card α : ℝ))
    (hgap : μ ≤ q - δ)
    (hS : ∀ row ∈ S,
      ((Finset.univ.filter fun j : Fin K => f (row j) = true).card : ℝ) ≤ μ * (K : ℝ)) :
    (S.card : ℝ) / (Fintype.card (Fin K → α) : ℝ) ≤ Real.exp (-2 * (K : ℝ) * δ ^ 2) := by
  let u := PMF.uniformOfFintype α
  let score : α → ℝ := fun a => if f a = true then 1 else 0
  have hmean : ∑ a : α, (u a).toReal * score a =
      ((Finset.univ.filter fun a : α => f a = true).card : ℝ) / (Fintype.card α : ℝ) := by
    simp_rw [u, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, inv_mul_eq_div]
    congr 1
    dsimp only [score]
    rw [Finset.sum_boole]
  have hhoeff := PMF.pi_sum_le_mean_sub_card_mul (fun _ : Fin K => u) (fun _ => score)
    (fun _ a _ => by dsimp only [score]; split_ifs <;> constructor <;> norm_num)
    (γ := δ) hδ
  have hsub : (S : Set (Fin K → α)) ⊆
      {row | ∑ j : Fin K, score (row j) ≤
          (∑ _j : Fin K, ∑ a : α, (u a).toReal * score a) -
            (Fintype.card (Fin K) : ℝ) * δ} := by
    intro row hrow
    have hle := hS row hrow
    have hsc : ∑ j : Fin K, score (row j) =
        ((Finset.univ.filter fun j : Fin K => f (row j) = true).card : ℝ) := by
      dsimp only [score]; rw [Finset.sum_boole]
    have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    simp only [Set.mem_ofPred_eq, hmean, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [hsc]
    nlinarith
  have h1 := (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
    ((PMF.pi fun _ : Fin K => u).toOuterMeasure.mono hsub)).trans hhoeff
  change ((PMF.pi fun _ : Fin K => PMF.uniformOfFintype α).toOuterMeasure
    (S : Set (Fin K → α))).toReal ≤ _ at h1
  rw [pmf_pi_uniform_toReal S] at h1
  simpa only [Fintype.card_fin] using h1

/-! ### Geometric Stage Parameters and Elementary Growth Lemmas -/

private def bpeLen (i : ℕ) : ℕ := 2 ^ (i + 5)
private abbrev bpeN (i : ℕ) : ℕ := 2 ^ bpeLen i
private def bpeBitM (i : ℕ) : ℕ := 30 * bpeLen i
private abbrev bpeM (i : ℕ) : ℕ := 2 ^ bpeBitM i
private abbrev bpeHalfLen (i : ℕ) : ℕ := bpeBitM i + bpeLen i
private def bpeTimeCap (i : ℕ) : ℕ := 2 ^ (2 * bpeLen i)
private def bpeAmpReps (i : ℕ) : ℕ := 18 * (bpeLen i + 4)
private def bpeDep (i : ℕ) : ℕ := 2 * bpeLen i + 1

private theorem bpeLen_ge_32 (i : ℕ) : 32 ≤ bpeLen i := by
  unfold bpeLen
  calc 32 = 2 ^ 5 := by decide
    _ ≤ 2 ^ (i + 5) := Nat.pow_le_pow_right (by decide) (by omega)

private theorem bpeLen_succ (i : ℕ) : bpeLen (i + 1) = 2 * bpeLen i := by
  unfold bpeLen
  rw [show i + 1 + 5 = (i + 5) + 1 by omega, Nat.pow_succ, mul_comm]

private theorem bpeLen_strictMono : StrictMono bpeLen :=
  strictMono_nat_of_lt_succ fun i => by
    rw [bpeLen_succ]
    have := bpeLen_ge_32 i
    omega

private theorem bpeHalfLen_strictMono : StrictMono bpeHalfLen := by
  intro a b hab
  unfold bpeHalfLen bpeBitM
  have hlt := bpeLen_strictMono hab
  omega

private theorem i_add_two_le_bpeLen (i : ℕ) : i + 2 ≤ bpeLen i := by
  unfold bpeLen
  have h1 : i + 5 < 2 ^ (i + 5) := Nat.lt_two_pow_self
  omega

private theorem bpeTimeCap_lt_bpeHalfLen_succ {i j : ℕ} (hj : bpeDep i ≤ j) :
    bpeTimeCap i < bpeHalfLen j + 1 := by
  unfold bpeTimeCap bpeHalfLen bpeBitM bpeLen
  have h1 : 2 * bpeLen i < j + 5 := by
    unfold bpeDep at hj
    unfold bpeLen at hj ⊢
    omega
  have h2 : 2 ^ (2 * 2 ^ (i + 5)) < 2 ^ (j + 5) :=
    Nat.pow_lt_pow_right (by decide) (by unfold bpeLen at h1; exact h1)
  omega

private theorem poly4_le_two_pow {x : ℕ} (hx : 32 ≤ x) : 288 * x ^ 4 ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ 2 k, mul_comm (2 ^ k) 2]
    have hstep : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
      have hk2 : k * k ≥ 32 * k := Nat.mul_le_mul_right k hk
      have hk3 : k ^ 3 ≥ 32 * k ^ 2 := by nlinarith
      nlinarith
    calc 288 * (k + 1) ^ 4 ≤ 288 * (2 * k ^ 4) := Nat.mul_le_mul_left 288 hstep
      _ = 2 * (288 * k ^ 4) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih

private theorem sum_geom_two_pow_le {k : ℕ} (hk : 1 ≤ k) :
    ∀ m : ℕ, (∑ j ∈ Finset.range m, 2 ^ (k * bpeLen j)) ≤ 2 * 2 ^ (k * (bpeLen m / 2))
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ]
    have ih := sum_geom_two_pow_le hk m
    have hhalf_m1 : bpeLen (m + 1) / 2 = bpeLen m := by
      rw [bpeLen_succ]
      omega
    rw [hhalf_m1]
    have hhalf_m : bpeLen m / 2 ≤ bpeLen m - 16 := by
      have h32 := bpeLen_ge_32 m
      omega
    have hexp : k * (bpeLen m / 2) + 1 ≤ k * bpeLen m := by
      have h32 := bpeLen_ge_32 m
      have h2 : 2 * (bpeLen m / 2) ≤ bpeLen m := Nat.mul_div_le _ _
      nlinarith
    have hle : 2 * 2 ^ (k * (bpeLen m / 2)) ≤ 2 ^ (k * bpeLen m) := by
      rw [mul_comm 2, ← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) hexp
    omega

/-! ### Enumeration of `BPE` Candidates and Active Pairs -/

private structure BPECandidate : Type where
  k : ℕ
  m : ℕ
  M : MultiTapePTM k Bool (Fin m) Unit
  c : ℕ
  d : ℕ

private instance instCountableBPECandidate : Countable BPECandidate := by
  have : ∀ k m, Countable (MultiTapePTM k Bool (Fin m) Unit) :=
    fun k m => (finite_multiTapePTM k m).to_countable
  let enc : BPECandidate → Σ k m : ℕ, MultiTapePTM k Bool (Fin m) Unit × ℕ × ℕ :=
    fun x => ⟨x.k, x.m, x.M, x.c, x.d⟩
  refine Function.Injective.countable (f := enc) ?_
  intro a b h
  cases a; cases b
  dsimp only [enc] at h
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h1)
  have h3 := eq_of_heq h2
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl, rfl⟩ := h3
  rfl

private instance instNonemptyBPECandidate : Nonempty BPECandidate :=
  ⟨⟨0, 1,
    { initial := 0
      tr := fun _ _ _ _ _ => .step ⟨0, fun i => i.elim0, none, none⟩ (fun _ => none) (fun _ => 0) },
    1, 1⟩⟩

private noncomputable def enumBPE (r : ℕ) : BPECandidate :=
  (exists_surjective_nat BPECandidate).choose r

private theorem enumBPE_surjective : Function.Surjective enumBPE :=
  (exists_surjective_nat BPECandidate).choose_spec

/-- Active `(candidate index r ≤ i, input length ℓ ≤ bpeLen i)` pairs whose running time fits
within `bpeTimeCap i = 2 ^ (2 * bpeLen i)`. -/
private noncomputable def activePairs (i : ℕ) : List (Fin (i + 1) × Fin (bpeLen i + 1)) := by
  classical
  exact ((Finset.univ : Finset (Fin (i + 1) × Fin (bpeLen i + 1))).filter fun p =>
    (enumBPE p.1.val).c * 2 ^ ((enumBPE p.1.val).d * p.2.val) ≤ bpeTimeCap i).toList

private noncomputable def bpeL (i : ℕ) : ℕ := max 1 (activePairs i).length

private theorem one_le_bpeL (i : ℕ) : 1 ≤ bpeL i := le_max_left _ _

private theorem bpeL_le_two_mul_sq (i : ℕ) : bpeL i ≤ 2 * (bpeLen i) ^ 2 := by
  classical
  have hlen : (activePairs i).length ≤ (i + 1) * (bpeLen i + 1) := by
    unfold activePairs
    rw [Finset.length_toList]
    calc _ ≤ (Finset.univ : Finset (Fin (i + 1) × Fin (bpeLen i + 1))).card := Finset.card_le_univ _
      _ = (i + 1) * (bpeLen i + 1) := by simp
  have h1 : i + 1 ≤ bpeLen i := by have := i_add_two_le_bpeLen i; omega
  have h32 := bpeLen_ge_32 i
  have h2 : (i + 1) * (bpeLen i + 1) ≤ 2 * (bpeLen i) ^ 2 := by nlinarith
  have h3 : 1 ≤ 2 * (bpeLen i) ^ 2 := by nlinarith
  exact max_le h3 (hlen.trans h2)

private theorem mem_activePairs_iff (i : ℕ) (p : Fin (i + 1) × Fin (bpeLen i + 1)) :
    p ∈ activePairs i ↔
      (enumBPE p.1.val).c * 2 ^ ((enumBPE p.1.val).d * p.2.val) ≤ bpeTimeCap i := by
  classical
  unfold activePairs
  simp

/-! ### Stage Randomized List-Solver Protocol -/

private def stageRandBits (i : ℕ) : ℕ := bpeN i * bpeAmpReps i * bpeTimeCap i

private noncomputable def stageCoinEquiv (i : ℕ) :
    BitString (stageRandBits i) ≃ (Fin (bpeN i) → Fin (bpeAmpReps i) →
      BitString (bpeTimeCap i)) := by
  classical
  refine Fintype.equivOfCardEq ?_
  rw [BitString.card, Fintype.card_fun, Fintype.card_fun, BitString.card, Fintype.card_fin,
    Fintype.card_fin, ← Nat.pow_mul, ← Nat.pow_mul]
  congr 1
  unfold stageRandBits
  ring

/-- Half-oracle induced by a finite prefix `X` of length `t` (padded with `false` for `j ≥ t`). -/
private def bpeHalfOracle (t : ℕ)
    (Z : MultiXorInput (fun j : Fin t => bpeN j.val) (fun j : Fin t => bpeM j.val)) :
    Language Bool :=
  halfOracleOf bpeHalfLen fun j =>
    if h : j < t then encodeXorHalfBit (bpeLen j) (bpeBitM j) (Z ⟨j, h⟩) else fun _ => false

/-- Full oracle induced by a finite prefix `(X, Y)` of length `t`. -/
private def bpeFullOracle (t : ℕ)
    (X Y : MultiXorInput (fun j : Fin t => bpeN j.val) (fun j : Fin t => bpeM j.val)) :
    Language Bool :=
  fullOracleOf bpeHalfLen
    (fun j => if h : j < t then encodeXorHalfBit (bpeLen j) (bpeBitM j) (X ⟨j,
      h⟩) else fun _ => false)
    (fun j => if h : j < t then encodeXorHalfBit (bpeLen j) (bpeBitM j) (Y ⟨j,
      h⟩) else fun _ => false)

private theorem oracleHalf_bpeFullOracle_false (t : ℕ)
    (X Y : MultiXorInput (fun j : Fin t => bpeN j.val) (fun j : Fin t => bpeM j.val)) :
    oracleHalf (bpeFullOracle t X Y) false = bpeHalfOracle t X :=
  oracleHalf_fullOracleOf_false _ _ _

private theorem oracleHalf_bpeFullOracle_true (t : ℕ)
    (X Y : MultiXorInput (fun j : Fin t => bpeN j.val) (fun j : Fin t => bpeM j.val)) :
    oracleHalf (bpeFullOracle t X Y) true = bpeHalfOracle t Y :=
  oracleHalf_fullOracleOf_true _ _ _

/-- Deterministic simulation of one active pair `(r, ℓ) ∈ activePairs i` using coin grid `c`. -/
private noncomputable def pairSimProtocol (i : ℕ)
    (p : Fin (i + 1) × Fin (bpeLen i + 1)) (hp : p ∈ activePairs i)
    (c : Fin (bpeN i) → Fin (bpeAmpReps i) → BitString (bpeTimeCap i)) :
    Protocol (Language Bool) (Language Bool) (BitString (bpeN i)) :=
  let cand := enumBPE p.1.val
  let ℓ := p.2.val
  let hℓ : ℓ ≤ bpeLen i := Nat.le_of_lt_succ p.2.isLt
  let T := cand.c * 2 ^ (cand.d * ℓ)
  let hT : T ≤ bpeTimeCap i := (mem_activePairs_iff i p).mp hp
  let R := bpeAmpReps i
  let hpow : 2 ^ ℓ ≤ bpeN i := Nat.pow_le_pow_right (by decide) hℓ
  Protocol.runAll
    (fun idx : Fin (2 ^ ℓ * R) =>
      let q := finProdFinEquiv.symm idx
      let x := (BitString.equivFin ℓ).symm q.1
      let coins : BitString T :=
        fun k => c ⟨q.1.val, lt_of_lt_of_le q.1.isLt hpow⟩ q.2 ⟨k.val, lt_of_lt_of_le k.isLt hT⟩
      (simMleProtocol cand.M T (List.ofFn x) coins).map decodeBoolOut)
    (fun outs =>
      padTruthTable ℓ (bpeLen i) hℓ fun x =>
        decide (R < 2 * (Finset.univ.filter fun j : Fin R =>
          outs (finProdFinEquiv (BitString.equivFin ℓ x, j)) = true).card))

private theorem depth_pairSimProtocol_le (i : ℕ)
    (p : Fin (i + 1) × Fin (bpeLen i + 1)) (hp : p ∈ activePairs i)
    (c : Fin (bpeN i) → Fin (bpeAmpReps i) → BitString (bpeTimeCap i)) :
    (pairSimProtocol i p hp c).depth ≤ bpeN i * bpeAmpReps i * (2 * (bpeTimeCap i) ^ 2) := by
  have hℓ : p.2.val ≤ bpeLen i := Nat.le_of_lt_succ p.2.isLt
  have hT : (enumBPE p.1.val).c * 2 ^ ((enumBPE p.1.val).d * p.2.val) ≤ bpeTimeCap i :=
    (mem_activePairs_iff i p).mp hp
  have hpow : 2 ^ p.2.val ≤ bpeN i := Nat.pow_le_pow_right (by decide) hℓ
  unfold pairSimProtocol
  refine (Protocol.depth_runAll_le (d := 2 * (bpeTimeCap i) ^ 2) fun idx => ?_).trans ?_
  · rw [Protocol.depth_map]
    exact (depth_simMleProtocol_le _ _ _ _).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hT 2))
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow)

/-- The randomized list-solver protocol `Q_i` at horizon `t` combining all `activePairs i.val`. -/
private noncomputable def bpeStageProtocol (t : ℕ) (i : Fin t) :
    RandListProtocol
      (MultiXorInput (fun j : Fin t => bpeN j.val) (fun j : Fin t => bpeM j.val))
      (MultiXorInput (fun j : Fin t => bpeN j.val) (fun j : Fin t => bpeM j.val))
      (BitString (bpeN i.val)) (bpeL i.val) where
  randBits := stageRandBits i.val
  commBits := (activePairs i.val).length *
    (bpeN i.val * bpeAmpReps i.val * (2 * (bpeTimeCap i.val) ^ 2))
  proto R :=
    let c := stageCoinEquiv i.val R
    (Protocol.runAll
      (fun idx : Fin (activePairs i.val).length =>
        pairSimProtocol i.val ((activePairs i.val)[idx.val]) (List.getElem_mem idx.isLt) c)
      List.ofFn).comap (bpeHalfOracle t) (bpeHalfOracle t)
  depth_le R := by
    rw [Protocol.depth_comap]
    exact Protocol.depth_runAll_le fun idx => depth_pairSimProtocol_le i.val _ _ _
  length_le R X Y := by
    simp only [Protocol.run_comap, Protocol.run_runAll, List.length_ofFn]
    exact le_max_right 1 _

private theorem bpeStageProtocol_complexity_le (t : ℕ) (i : Fin t) :
    (bpeStageProtocol t i).complexity ≤ 2 ^ (6 * bpeLen i.val) := by
  rw [RandListProtocol.complexity_eq_add]
  unfold bpeStageProtocol stageRandBits
  dsimp only
  have h32 := bpeLen_ge_32 i.val
  have hlen : (activePairs i.val).length ≤ 2 * (bpeLen i.val) ^ 2 :=
    (le_max_right 1 _).trans (bpeL_le_two_mul_sq i.val)
  have hR : bpeAmpReps i.val ≤ 36 * bpeLen i.val := by
    unfold bpeAmpReps
    omega
  have hcap_pos : 1 ≤ bpeTimeCap i.val := Nat.two_pow_pos _
  have hcap_le_sq : bpeTimeCap i.val ≤ (bpeTimeCap i.val) ^ 2 := by nlinarith
  have hcap_sq : (bpeTimeCap i.val) ^ 2 = 2 ^ (4 * bpeLen i.val) := by
    unfold bpeTimeCap
    rw [← Nat.pow_mul]
    congr 1; ring
  have hsum :
      bpeN i.val * bpeAmpReps i.val * bpeTimeCap i.val +
      (activePairs i.val).length * (bpeN i.val * bpeAmpReps i.val * (2 * (bpeTimeCap i.val) ^ 2)) ≤
      (2 * (bpeLen i.val) ^ 2 +
        1) * (bpeN i.val * (36 * bpeLen i.val) * (2 * (bpeTimeCap i.val) ^ 2)) := by
    have h1 : bpeN i.val * bpeAmpReps i.val * bpeTimeCap i.val ≤
        1 * (bpeN i.val * (36 * bpeLen i.val) * (2 * (bpeTimeCap i.val) ^ 2)) := by
      rw [one_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hR) (by nlinarith)
    have h2 : (activePairs i.val).length *
          (bpeN i.val * bpeAmpReps i.val * (2 * (bpeTimeCap i.val) ^ 2)) ≤
        (2 * (bpeLen i.val) ^ 2) *
          (bpeN i.val * (36 * bpeLen i.val) * (2 * (bpeTimeCap i.val) ^ 2)) :=
      Nat.mul_le_mul hlen (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hR))
    linarith
  have hpoly : (2 * (bpeLen i.val) ^ 2 + 1) * (36 * bpeLen i.val) * 2 ≤ 2 ^ (bpeLen i.val) := by
    have h4 := poly4_le_two_pow h32
    have hle : (2 * (bpeLen i.val) ^ 2 + 1) * (36 * bpeLen i.val) * 2 ≤
      288 * (bpeLen i.val) ^ 4 := by
      have hsq : 1 ≤ (bpeLen i.val) ^ 2 := by nlinarith
      have hcub : (bpeLen i.val) ^ 3 ≤ (bpeLen i.val) ^ 4 :=
        Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith
    exact hle.trans h4
  calc bpeN i.val * bpeAmpReps i.val * bpeTimeCap i.val +
        (activePairs i.val).length * (bpeN i.val * bpeAmpReps i.val * (2 * (bpeTimeCap i.val) ^ 2))
      ≤ (2 * (bpeLen i.val) ^ 2 +
        1) * (bpeN i.val * (36 * bpeLen i.val) * (2 * (bpeTimeCap i.val) ^ 2)) :=
        hsum
    _ = ((2 * (bpeLen i.val) ^ 2 + 1) * (36 * bpeLen i.val) * 2) *
          (bpeN i.val * (bpeTimeCap i.val) ^ 2) := by ring
    _ ≤ 2 ^ (bpeLen i.val) * (2 ^ (bpeLen i.val) * 2 ^ (4 * bpeLen i.val)) := by
        rw [hcap_sq]
        exact Nat.mul_le_mul_right _ hpoly
    _ = 2 ^ (6 * bpeLen i.val) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1; ring

/-- Check the Win-Win complexity budget for `bpeStageProtocol t` at every stage `i : Fin t`. -/
private theorem bpeStageProtocol_budget (t : ℕ) (i : Fin t) :
    winWinPrevBits (fun j : Fin t => bpeN j.val) (fun j : Fin t => bpeM j.val) i +
      winWinTestReps (fun j : Fin t => bpeN j.val) (fun j : Fin t => bpeM j.val)
        (fun j : Fin t => bpeL j.val) i * winWinPrevComp (bpeStageProtocol t) i +
      winWinOutReps (fun j : Fin t => bpeN j.val) (fun j : Fin t => bpeL j.val) i *
        (bpeStageProtocol t i).complexity ≤ bpeM i.val / 4 := by
  have h32 := bpeLen_ge_32 i.val
  have hfilt_eq : (Finset.univ.filter fun j : Fin t => j < i) =
      (Finset.range i.val).attach.image fun x =>
        ⟨x.1, lt_trans (Finset.mem_range.mp x.2) i.isLt⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      Subtype.exists, Finset.mem_range]
    constructor
    · intro hj; exact ⟨j.val, hj, Fin.ext rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ha
  have hinj : Function.Injective (fun x : {x // x ∈ Finset.range i.val} =>
      (⟨x.1, lt_trans (Finset.mem_range.mp x.2) i.isLt⟩ : Fin t)) := fun a b h =>
    Subtype.ext (congrArg Fin.val h)
  -- Bound `winWinPrevBits ≤ 2 ^ (16 * bpeLen i)`.
  have hBprev : winWinPrevBits (fun j : Fin t => bpeN j.val) (fun j : Fin t => bpeM j.val) i ≤
      2 ^ (16 * bpeLen i.val) := by
    rw [winWinPrevBits_eq_sum]
    rw [hfilt_eq, Finset.sum_image (fun a _ b _ h => hinj h), Finset.sum_attach
      (f := fun k => 2 * bpeN k * bpeM k)]
    have hterm : ∀ k, 2 * bpeN k * bpeM k = 2 * 2 ^ (31 * bpeLen k) := fun k => by
      unfold bpeN bpeM bpeBitM
      rw [mul_assoc, ← Nat.pow_add]
      congr 2; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hgeom := sum_geom_two_pow_le (k := 31) (by decide) i.val
    have hexp : 2 + 31 * (bpeLen i.val / 2) ≤ 16 * bpeLen i.val := by
      have hdiv : 2 * (bpeLen i.val / 2) ≤ bpeLen i.val := Nat.mul_div_le _ _
      omega
    calc 2 * ∑ k ∈ Finset.range i.val, 2 ^ (31 * bpeLen k)
        ≤ 2 * (2 * 2 ^ (31 * (bpeLen i.val / 2))) := Nat.mul_le_mul_left 2 hgeom
      _ = 2 ^ (2 + 31 * (bpeLen i.val / 2)) := by
          rw [Nat.pow_add]; norm_num; ring
      _ ≤ 2 ^ (16 * bpeLen i.val) := Nat.pow_le_pow_right (by decide) hexp
  -- Bound `winWinPrevN ≤ 2 ^ (bpeLen i)`.
  have hNprev : winWinPrevN (fun j : Fin t => bpeN j.val) i ≤ 2 ^ (bpeLen i.val) := by
    rw [winWinPrevN_eq_sum]
    rw [hfilt_eq, Finset.sum_image (fun a _ b _ h => hinj h), Finset.sum_attach (f := bpeN)]
    have hterm : ∀ k, bpeN k = 2 ^ (1 * bpeLen k) := fun k => by simp [bpeN]
    have hsum_eq : (∑ k ∈ Finset.range i.val, bpeN k) =
        ∑ k ∈ Finset.range i.val, 2 ^ (1 * bpeLen k) :=
      Finset.sum_congr rfl fun k _ => hterm k
    rw [hsum_eq]
    have hgeom := sum_geom_two_pow_le (k := 1) (by decide) i.val
    have hexp : 1 + 1 * (bpeLen i.val / 2) ≤ bpeLen i.val := by
      have hdiv : 2 * (bpeLen i.val / 2) ≤ bpeLen i.val := Nat.mul_div_le _ _
      omega
    calc ∑ k ∈ Finset.range i.val, 2 ^ (1 * bpeLen k)
        ≤ 2 * 2 ^ (1 * (bpeLen i.val / 2)) := hgeom
      _ = 2 ^ (1 + 1 * (bpeLen i.val / 2)) := by rw [Nat.pow_add, pow_one]
      _ ≤ 2 ^ (bpeLen i.val) := Nat.pow_le_pow_right (by decide) hexp
  -- Bound `winWinPrevComp ≤ 2 ^ (3 * bpeLen i + 1)`.
  have hCprev : winWinPrevComp (bpeStageProtocol t) i ≤ 2 ^ (3 * bpeLen i.val + 1) := by
    rw [winWinPrevComp_eq_sum]
    have hle : ∑ j ∈ Finset.univ.filter (fun j : Fin t => j < i),
      (bpeStageProtocol t j).complexity ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin t => j < i), 2 ^ (6 * bpeLen j.val) :=
      Finset.sum_le_sum fun j _ => bpeStageProtocol_complexity_le t j
    conv_rhs at hle =>
      rw [hfilt_eq, Finset.sum_image (fun a _ b _ h => hinj h), Finset.sum_attach
        (f := fun k => 2 ^ (6 * bpeLen k))]
    have hgeom := sum_geom_two_pow_le (k := 6) (by decide) i.val
    have hexp : 1 + 6 * (bpeLen i.val / 2) ≤ 3 * bpeLen i.val + 1 := by
      have hdiv : 2 * (bpeLen i.val / 2) ≤ bpeLen i.val := Nat.mul_div_le _ _
      omega
    calc _ ≤ 2 * 2 ^ (6 * (bpeLen i.val / 2)) := hle.trans hgeom
      _ = 2 ^ (1 + 6 * (bpeLen i.val / 2)) := by rw [Nat.pow_add, pow_one]
      _ ≤ 2 ^ (3 * bpeLen i.val + 1) := Nat.pow_le_pow_right (by decide) hexp
  -- Bound `10 * bpeL i * bpeN i ≤ 2 ^ (2 * bpeLen i)`.
  have hLN : 10 * bpeL i.val * bpeN i.val ≤ 2 ^ (2 * bpeLen i.val) := by
    have hL := bpeL_le_two_mul_sq i.val
    have hpoly : 10 * (2 * (bpeLen i.val) ^ 2) ≤ 2 ^ (bpeLen i.val) := by
      have h4 := poly4_le_two_pow h32
      have h4eq : (bpeLen i.val) ^ 4 = (bpeLen i.val) ^ 2 * (bpeLen i.val) ^ 2 := by ring
      have hsq : 1 ≤ (bpeLen i.val) ^ 2 := by nlinarith
      have : 10 * (2 * (bpeLen i.val) ^ 2) ≤ 288 * (bpeLen i.val) ^ 4 := by nlinarith
      exact this.trans h4
    calc 10 * bpeL i.val * bpeN i.val
        ≤ 10 * (2 * (bpeLen i.val) ^ 2) * 2 ^ (bpeLen i.val) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 hL)
      _ ≤ 2 ^ (bpeLen i.val) * 2 ^ (bpeLen i.val) := Nat.mul_le_mul_right _ hpoly
      _ = 2 ^ (2 * bpeLen i.val) := by rw [← Nat.pow_add]; congr 1; ring
  -- Bound `winWinTestReps ≤ 2 ^ (19 * bpeLen i)`.
  have hKtest :
      winWinTestReps (fun j : Fin t => bpeN j.val) (fun j : Fin t => bpeM j.val)
        (fun j : Fin t => bpeL j.val) i ≤ 2 ^ (19 * bpeLen i.val) := by
    rw [winWinTestReps_eq]
    have hi2 := i_add_two_le_bpeLen i.val
    have hfac : 1152 * (i.val + 1) ^ 2 * (i.val + 2) ^ 2 ≤ 4 * 2 ^ (bpeLen i.val) := by
      have h4 := poly4_le_two_pow h32
      have hle : 1152 * (i.val + 1) ^ 2 * (i.val + 2) ^ 2 ≤ 4 * (288 * (bpeLen i.val) ^ 4) := by
        have h1 : i.val + 1 ≤ bpeLen i.val := by omega
        have h2 : (i.val + 1) ^ 2 ≤ (bpeLen i.val) ^ 2 := Nat.pow_le_pow_left h1 2
        have h3 : (i.val + 2) ^ 2 ≤ (bpeLen i.val) ^ 2 := Nat.pow_le_pow_left hi2 2
        nlinarith
      exact hle.trans (Nat.mul_le_mul_left 4 h4)
    have hinner :
        winWinPrevBits (fun j : Fin t => bpeN j.val) (fun j : Fin t => bpeM j.val) i +
        10 * bpeL i.val * bpeN i.val + winWinPrevN (fun j : Fin t => bpeN j.val) i + 5 ≤
        4 * 2 ^ (16 * bpeLen i.val) := by
      have h2_le_16 : 2 ^ (2 * bpeLen i.val) ≤ 2 ^ (16 * bpeLen i.val) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h1_le_16 : 2 ^ (bpeLen i.val) ≤ 2 ^ (16 * bpeLen i.val) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h5 : 5 ≤ 2 ^ (16 * bpeLen i.val) := by
        calc 5 ≤ 2 ^ 3 := by decide
          _ ≤ 2 ^ (16 * bpeLen i.val) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    calc 1152 * (i.val + 1) ^ 2 * (i.val + 2) ^ 2 *
          (winWinPrevBits (fun j : Fin t => bpeN j.val) (fun j : Fin t => bpeM j.val) i +
            10 * bpeL i.val * bpeN i.val + winWinPrevN (fun j : Fin t => bpeN j.val) i + 5)
        ≤ (4 * 2 ^ (bpeLen i.val)) * (4 * 2 ^ (16 * bpeLen i.val)) :=
          Nat.mul_le_mul hfac hinner
      _ = 2 ^ (4 + 17 * bpeLen i.val) := by
          rw [Nat.pow_add, show (17 * bpeLen i.val) = bpeLen i.val + 16 * bpeLen i.val by ring,
            Nat.pow_add]
          norm_num; ring
      _ ≤ 2 ^ (19 * bpeLen i.val) := Nat.pow_le_pow_right (by decide) (by omega)
  -- Bound `winWinOutReps ≤ 2 ^ (3 * bpeLen i)`.
  have hKout :
      winWinOutReps (fun j : Fin t => bpeN j.val) (fun j : Fin t => bpeL j.val) i ≤
        2 ^ (3 * bpeLen i.val) := by
    rw [winWinOutReps_eq]
    have h72 : 72 ≤ 2 ^ 7 := by decide
    have h3 : 3 ≤ 2 ^ (2 * bpeLen i.val) := by
      calc 3 ≤ 2 ^ 2 := by decide
        _ ≤ 2 ^ (2 * bpeLen i.val) := Nat.pow_le_pow_right (by decide) (by omega)
    calc 72 * (10 * bpeL i.val * bpeN i.val + 3)
        ≤ 2 ^ 7 * (2 * 2 ^ (2 * bpeLen i.val)) := Nat.mul_le_mul h72 (by omega)
      _ = 2 ^ (8 + 2 * bpeLen i.val) := by rw [Nat.pow_add]; norm_num; ring
      _ ≤ 2 ^ (3 * bpeLen i.val) := Nat.pow_le_pow_right (by decide) (by omega)
  -- Combine all three terms against `bpeM i / 4 = 2 ^ (30 * bpeLen i - 2)`.
  have hterm1 : winWinPrevBits (fun j : Fin t => bpeN j.val) (fun j : Fin t => bpeM j.val) i ≤
      2 ^ (24 * bpeLen i.val) :=
    hBprev.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hterm2 :
      winWinTestReps (fun j : Fin t => bpeN j.val) (fun j : Fin t => bpeM j.val)
        (fun j : Fin t => bpeL j.val) i * winWinPrevComp (bpeStageProtocol t) i ≤
        2 ^ (24 * bpeLen i.val) := by
    calc _ ≤ 2 ^ (19 * bpeLen i.val) * 2 ^ (3 * bpeLen i.val + 1) :=
          Nat.mul_le_mul hKtest hCprev
      _ = 2 ^ (22 * bpeLen i.val + 1) := by rw [← Nat.pow_add]; congr 1; ring
      _ ≤ 2 ^ (24 * bpeLen i.val) := Nat.pow_le_pow_right (by decide) (by omega)
  have hterm3 :
      winWinOutReps (fun j : Fin t => bpeN j.val) (fun j : Fin t => bpeL j.val) i *
        (bpeStageProtocol t i).complexity ≤ 2 ^ (24 * bpeLen i.val) := by
    calc _ ≤ 2 ^ (3 * bpeLen i.val) * 2 ^ (6 * bpeLen i.val) :=
          Nat.mul_le_mul hKout (bpeStageProtocol_complexity_le t i)
      _ = 2 ^ (9 * bpeLen i.val) := by rw [← Nat.pow_add]; congr 1; ring
      _ ≤ 2 ^ (24 * bpeLen i.val) := Nat.pow_le_pow_right (by decide) (by omega)
  have htot : 4 * (3 * 2 ^ (24 * bpeLen i.val)) ≤ bpeM i.val := by
    unfold bpeM bpeBitM
    have h12 : 12 ≤ 2 ^ 4 := by decide
    calc 4 * (3 * 2 ^ (24 * bpeLen i.val)) = 12 * 2 ^ (24 * bpeLen i.val) := by ring
      _ ≤ 2 ^ 4 * 2 ^ (24 * bpeLen i.val) := Nat.mul_le_mul_right _ h12
      _ = 2 ^ (4 + 24 * bpeLen i.val) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (30 * bpeLen i.val) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-! ### Accuracy of `bpeStageProtocol` for Valid `BPE` Machines -/

private theorem card_filter_congr_equiv {α β : Type*} [Fintype α] [Fintype β]
    {p : α → Prop} {q : β → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (e : α ≃ β) (h : ∀ a, p a ↔ q (e a)) :
    (@Finset.filter _ p dp Finset.univ).card = (@Finset.filter _ q dq Finset.univ).card := by
  refine Finset.card_bij (fun a _ => e a)
    (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h a).mp (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ heq => e.injective heq)
    (fun b hb => ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (h (e.symm b)).mpr (by simpa using (Finset.mem_filter.mp hb).2)⟩, e.apply_symm_apply b⟩)

/-- If an active pair `p = (r, ℓ) ∈ activePairs i` decides truth table `f : BitString ℓ → Bool`
with error `≤ 1 / 3` relative to `mleOracle A`, where `A` agrees with `bpeFullOracle t X Y` on
all words of length `≤ bpeTimeCap i`, then `bpeStageProtocol t i` hits `padTruthTable f` with
probability at least `2 / 3`. -/
private theorem bpeStageProtocol_hitProb_ge {t : ℕ} (i : Fin t)
    (X Y : MultiXorInput (fun j : Fin t => bpeN j.val) (fun j : Fin t => bpeM j.val))
    (A : Language Bool)
    (hagree : ∀ w : List Bool, w.length ≤ bpeTimeCap i.val →
      (w ∈ A ↔ w ∈ bpeFullOracle t X Y))
    (p : Fin (i.val + 1) × Fin (bpeLen i.val + 1)) (hp : p ∈ activePairs i.val)
    (f : BitString p.2.val → Bool)
    (hdec : ∀ x : BitString p.2.val,
      (2 : ℝ) / 3 ≤ machineProb (enumBPE p.1.val).M (mleOracle A)
        ((enumBPE p.1.val).c * 2 ^ ((enumBPE p.1.val).d * p.2.val)) (List.ofFn x)
        (fun w => decodeBoolOut w = f x)) :
    (2 : ℝ) / 3 ≤
      (bpeStageProtocol t i).hitProb X Y
        (padTruthTable p.2.val (bpeLen i.val) (Nat.le_of_lt_succ p.2.isLt) f) := by
  classical
  let cand := enumBPE p.1.val
  let ℓ := p.2.val
  let hℓ : ℓ ≤ bpeLen i.val := Nat.le_of_lt_succ p.2.isLt
  let T := cand.c * 2 ^ (cand.d * ℓ)
  let hT : T ≤ bpeTimeCap i.val := (mem_activePairs_iff i.val p).mp hp
  let R := bpeAmpReps i.val
  let hpow : 2 ^ ℓ ≤ bpeN i.val := Nat.pow_le_pow_right (by decide) hℓ
  let sTarget : BitString (bpeN i.val) := padTruthTable ℓ (bpeLen i.val) hℓ f
  -- Obtain index `idx0` of `p` in `activePairs i.val`.
  obtain ⟨idx0, hidx0⟩ := List.mem_iff_getElem.mp hp
  let SubCoins := Fin (2 ^ ℓ) → Fin R → BitString T
  let RestIdx :=
    {q : Fin (bpeN i.val) × Fin R × Fin (bpeTimeCap i.val) // ¬(q.1.val < 2 ^ ℓ ∧ q.2.2.val < T)}
  let RestCoins := RestIdx → Bool
  let fullGrid := Fin (bpeN i.val) → Fin R → BitString (bpeTimeCap i.val)
  let splitGrid : fullGrid ≃ SubCoins × RestCoins :=
    { toFun := fun c =>
        (fun ix j k => c ⟨ix.val, lt_of_lt_of_le ix.isLt hpow⟩ j ⟨k.val, lt_of_lt_of_le k.isLt hT⟩,
         fun q => c q.1.1 q.1.2.1 q.1.2.2)
      invFun := fun ⟨sub, rest⟩ a b d =>
        if h : a.val < 2 ^ ℓ ∧ d.val < T then sub ⟨a.val, h.1⟩ b ⟨d.val, h.2⟩
        else rest ⟨(a, b, d), h⟩
      left_inv := fun c => by
        funext a b d
        by_cases h : a.val < 2 ^ ℓ ∧ d.val < T <;> simp [h]
      right_inv := fun ⟨sub, rest⟩ => by
        refine Prod.ext ?_ ?_
        · funext ix j k
          simp [ix.isLt, k.isLt]
        · funext q
          simp [q.2] }
  let eTotal : BitString (stageRandBits i.val) ≃ SubCoins × RestCoins :=
    (stageCoinEquiv i.val).trans splitGrid
  -- For any `sub : SubCoins`, `goodSub sub` means majority of every coordinate `ix` equals `f x`.
  let goodAt (ix : Fin (2 ^ ℓ)) (row : Fin R → BitString T) : Prop :=
    decide (R < 2 * (Finset.univ.filter fun j : Fin R =>
      decodeBoolOut (runWithCoins cand.M (mleOracle A) T
        (List.ofFn ((BitString.equivFin ℓ).symm ix)) (row j)) = true).card) =
      f ((BitString.equivFin ℓ).symm ix)
  let goodSubSet : Finset SubCoins :=
    Finset.univ.filter fun sub => ∀ ix : Fin (2 ^ ℓ), goodAt ix (sub ix)
  -- Show every `(sub, rest)` with `sub ∈ goodSubSet` makes `sTarget ∈ run`.
  have hgood_hits : ∀ r : BitString (stageRandBits i.val),
      (eTotal r).1 ∈ goodSubSet → sTarget ∈ ((bpeStageProtocol t i).proto r).run X Y := by
    intro r hr
    have hgood := (Finset.mem_filter.mp hr).2
    dsimp only [bpeStageProtocol]
    rw [Protocol.run_comap, Protocol.run_runAll, List.mem_ofFn]
    refine ⟨⟨idx0, hidx0.1⟩, ?_⟩
    have hpair_eq : ∀ q (hq : q ∈ activePairs i.val), q = p →
        pairSimProtocol i.val q hq (stageCoinEquiv i.val r) =
          pairSimProtocol i.val p hp (stageCoinEquiv i.val r) := by
      rintro _ _ rfl; rfl
    rw [hpair_eq _ _ hidx0.2]
    unfold pairSimProtocol
    rw [Protocol.run_runAll]
    dsimp only [sTarget]
    congr 1
    funext x
    have hgx := hgood (BitString.equivFin ℓ x)
    have hsym : (BitString.equivFin ℓ).symm (BitString.equivFin ℓ x) = x :=
      (BitString.equivFin ℓ).symm_apply_apply x
    dsimp only [goodAt] at hgx
    rw [hsym] at hgx
    rw [← hgx]
    refine congrArg (fun k => decide (R < 2 * k)) (congrArg Finset.card ?_)
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Protocol.run_map,
      ← oracleHalf_bpeFullOracle_false t X Y, ← oracleHalf_bpeFullOracle_true t X Y,
      run_simMleProtocol]
    have hpair : finProdFinEquiv.symm (finProdFinEquiv (BitString.equivFin p.2.val x, j)) =
        (BitString.equivFin p.2.val x, j) := finProdFinEquiv.symm_apply_apply _
    have hsym' : (BitString.equivFin p.2.val).symm (BitString.equivFin p.2.val x) = x :=
      (BitString.equivFin p.2.val).symm_apply_apply x
    simp only [hpair, hsym']
    have hcongr := runWithCoins_mleOracle_congr cand.M
      (fun w hw => hagree w (hw.trans hT)) (List.ofFn x)
      (fun k => stageCoinEquiv i.val r ⟨(BitString.equivFin ℓ x).val,
        lt_of_lt_of_le (BitString.equivFin ℓ x).isLt hpow⟩ j ⟨k.val, lt_of_lt_of_le k.isLt hT⟩)
    exact iff_of_eq (congrArg (fun w => decodeBoolOut w = true) hcongr.symm)
  -- Bound failure probability of `goodAt ix` on a random row `Fin R → BitString T` by `2 ^
  -- (-(bpeLen i + 4))`.
  have hbad_row_le : ∀ ix : Fin (2 ^ ℓ),
      ((Finset.univ.filter fun row : Fin R → BitString T => ¬goodAt ix row).card : ℝ) /
        (Fintype.card (Fin R → BitString T) : ℝ) ≤ (2 : ℝ) ^ (-((bpeLen i.val + 4 : ℕ) : ℝ)) := by
    intro ix
    let x := (BitString.equivFin ℓ).symm ix
    let agree : BitString T → Bool := fun r =>
      decide (decodeBoolOut (runWithCoins cand.M (mleOracle A) T (List.ofFn x) r) = f x)
    let badRow : Finset (Fin R → BitString T) := Finset.univ.filter fun row => ¬goodAt ix row
    have hmean_ge : (2 : ℝ) / 3 ≤
        ((Finset.univ.filter fun r : BitString T => agree r = true).card : ℝ) /
          (Fintype.card (BitString T) : ℝ) := by
      have heq : ((Finset.univ.filter fun r : BitString T => agree r = true).card : ℝ) /
          (Fintype.card (BitString T) : ℝ) =
          machineProb cand.M (mleOracle A) T (List.ofFn x) (fun w => decodeBoolOut w = f x) := by
        rw [machineProb_eq_card_div, BitString.card, Nat.cast_pow, Nat.cast_ofNat]
        exact congrArg (· / _) (congrArg Nat.cast (congrArg Finset.card (by ext r; simp [agree])))
      rw [heq]
      exact hdec x
    have h1 : (badRow.card : ℝ) / (Fintype.card (Fin R → BitString T) : ℝ) ≤
        Real.exp (-2 * (R : ℝ) * ((1 : ℝ) / 6) ^ 2) :=
      bool_hoeffding_lower agree R badRow (by norm_num) hmean_ge (μ := (1 : ℝ) / 2)
        (by norm_num) fun row hrow => by
          have hnot := (Finset.mem_filter.mp hrow).2
          have hle_half : 2 * (Finset.univ.filter fun j : Fin R =>
              decodeBoolOut (runWithCoins cand.M (mleOracle A) T (List.ofFn x) (row j)) =
                f x).card ≤ R := by
            dsimp only [goodAt] at hnot
            cases hfx : f x with
            | true =>
              rw [hfx] at hnot
              have hf : decide (R < 2 * (Finset.univ.filter fun j : Fin R =>
                  decodeBoolOut (runWithCoins cand.M (mleOracle A) T (List.ofFn x) (row j)) =
                    true).card) =
                  false := by simpa using hnot
              exact not_lt.mp (decide_eq_false_iff_not.mp hf)
            | false =>
              rw [hfx] at hnot
              have ht' : decide (R < 2 * (Finset.univ.filter fun j : Fin R =>
                  decodeBoolOut (runWithCoins cand.M (mleOracle A) T (List.ofFn x) (row j)) =
                    true).card) =
                  true := by simpa using hnot
              have hgt := decide_eq_true_eq.mp ht'
              have hcomp := Finset.card_filter_add_card_filter_not
                (s := (Finset.univ : Finset (Fin R)))
                (p := fun j => decodeBoolOut (runWithCoins cand.M (mleOracle A) T
                  (List.ofFn x) (row j)) = true)
              simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at hcomp
              omega
          have hceq : (Finset.univ.filter fun j : Fin R => agree (row j) = true).card =
              (Finset.univ.filter fun j : Fin R =>
                decodeBoolOut (runWithCoins cand.M (mleOracle A) T (List.ofFn x) (row j)) =
                  f x).card := by
            apply congrArg Finset.card; ext j; simp [agree]
          rw [hceq]
          have hR : (2 : ℝ) * ((Finset.univ.filter fun j : Fin R =>
              decodeBoolOut (runWithCoins cand.M (mleOracle A) T (List.ofFn x) (row j)) =
                f x).card : ℝ) ≤ (R : ℝ) := by exact_mod_cast hle_half
          linarith
    have hexp : -2 * (R : ℝ) * ((1 : ℝ) / 6) ^ 2 = -((bpeLen i.val + 4 : ℕ) : ℝ) := by
      dsimp only [R]; unfold bpeAmpReps; push_cast; ring
    rw [hexp] at h1
    exact h1.trans (exp_neg_le_two_rpow_neg (Nat.cast_nonneg _))
  -- Union bound over all `2 ^ ℓ ≤ 2 ^ bpeLen i` coordinates: `goodSubSet.card / |SubCoins| ≥ 15 /
  -- 16 ≥ 2 / 3`.
  have hSub_pos : (0 : ℝ) < (Fintype.card SubCoins : ℝ) := by exact_mod_cast Fintype.card_pos
  have hbadSub_le :
      ((Finset.univ.filter fun sub : SubCoins => sub ∉ goodSubSet).card : ℝ) /
        (Fintype.card SubCoins : ℝ) ≤ (1 : ℝ) / 16 := by
    let badAt (ix : Fin (2 ^ ℓ)) : Finset SubCoins :=
      Finset.univ.filter fun sub => ¬goodAt ix (sub ix)
    have hbadAt_prob : ∀ ix : Fin (2 ^ ℓ),
        ((badAt ix).card : ℝ) / (Fintype.card SubCoins : ℝ) ≤
          (2 : ℝ) ^ (-((bpeLen i.val + 4 : ℕ) : ℝ)) := by
      intro ix
      let RestS := ∀ j : {j : Fin (2 ^ ℓ) // j ≠ ix}, Fin R → BitString T
      let splitS : SubCoins ≃ (Fin R → BitString T) × RestS :=
        piCoordSplit (fun _ : Fin (2 ^ ℓ) => Fin R → BitString T) ix
      have hcard_s : Fintype.card SubCoins = Fintype.card (Fin R →
        BitString T) * Fintype.card RestS := by
        rw [Fintype.card_congr splitS, Fintype.card_prod]
      have hcard_b : (badAt ix).card =
          (Finset.univ.filter fun row : Fin R → BitString T => ¬goodAt ix row).card *
            Fintype.card RestS := by
        rw [← Finset.card_univ (α := RestS), ← Finset.card_product]
        refine Finset.card_bij (fun sub _ => splitS sub)
          (fun sub hs => Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩,
              Finset.mem_univ _⟩)
          (fun _ _ _ _ h => splitS.injective h)
          (fun q hq => ⟨splitS.symm q, ?_, splitS.apply_symm_apply q⟩)
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 : (splitS.symm q) ix = q.1 := by simp [splitS, piCoordSplit]
        rw [h1]
        exact (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
      rw [hcard_b, hcard_s, Nat.cast_mul, Nat.cast_mul]
      have hRest_pos : (0 : ℝ) < (Fintype.card RestS : ℝ) := by exact_mod_cast Fintype.card_pos
      rw [mul_div_mul_right _ _ hRest_pos.ne']
      exact hbad_row_le ix
    have hsub : (Finset.univ.filter fun sub : SubCoins => sub ∉ goodSubSet) ⊆
        (Finset.univ : Finset (Fin (2 ^ ℓ))).biUnion badAt := by
      intro sub hsub
      have hnot := (Finset.mem_filter.mp hsub).2
      simp only [goodSubSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
      obtain ⟨ix, hix⟩ := hnot
      exact Finset.mem_biUnion.mpr ⟨ix, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hix⟩⟩
    have hcard_le : ((Finset.univ.filter fun sub : SubCoins => sub ∉ goodSubSet).card : ℝ) ≤
        ∑ ix : Fin (2 ^ ℓ), ((badAt ix).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc ((Finset.univ.filter fun sub : SubCoins => sub ∉ goodSubSet).card : ℝ) /
            (Fintype.card SubCoins : ℝ)
        ≤ (∑ ix : Fin (2 ^ ℓ), ((badAt ix).card : ℝ)) / (Fintype.card SubCoins : ℝ) :=
          div_le_div_of_nonneg_right hcard_le hSub_pos.le
      _ = ∑ ix : Fin (2 ^ ℓ), ((badAt ix).card : ℝ) / (Fintype.card SubCoins : ℝ) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ _ix : Fin (2 ^ ℓ), (2 : ℝ) ^ (-((bpeLen i.val + 4 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun ix _ => hbadAt_prob ix
      _ = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-((bpeLen i.val + 4 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; rfl
      _ ≤ (2 : ℝ) ^ (bpeLen i.val) * (2 : ℝ) ^ (-((bpeLen i.val + 4 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hpow
      _ = (1 : ℝ) / 16 := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_add]
          have hne : (2 : ℝ) ^ (bpeLen i.val) ≠ 0 := by positivity
          norm_num
          field_simp
  -- Translate `goodSubSet` back through `eTotal` to `hitProb`.
  have hhit_card : goodSubSet.card * Fintype.card RestCoins ≤
      (Finset.univ.filter fun r : BitString (stageRandBits i.val) =>
        sTarget ∈ ((bpeStageProtocol t i).proto r).run X Y).card := by
    rw [← Finset.card_univ (α := RestCoins), ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun q => eTotal.symm q) (fun q hq => ?_)
      (fun _ _ _ _ h => eTotal.symm.injective h)
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hgood_hits (eTotal.symm q) ?_⟩
    rw [eTotal.apply_symm_apply]
    exact (Finset.mem_product.mp (Finset.mem_coe.mp hq)).1
  have htot_card : 2 ^ stageRandBits i.val = Fintype.card SubCoins * Fintype.card RestCoins := by
    rw [← BitString.card, Fintype.card_congr eTotal, Fintype.card_prod]
  have hRest_pos : (0 : ℝ) < (Fintype.card RestCoins : ℝ) := by exact_mod_cast Fintype.card_pos
  have hgood_ratio : (15 : ℝ) / 16 ≤ (goodSubSet.card : ℝ) / (Fintype.card SubCoins : ℝ) := by
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset SubCoins)) (p := fun sub => sub ∈ goodSubSet)
    have h1 : (Finset.univ.filter fun sub : SubCoins => sub ∈ goodSubSet) = goodSubSet := by
      ext s; simp
    rw [h1, Finset.card_univ] at hcomp
    have hcompR : (goodSubSet.card : ℝ) +
        ((Finset.univ.filter fun sub : SubCoins => sub ∉ goodSubSet).card : ℝ) =
        (Fintype.card SubCoins : ℝ) := by exact_mod_cast hcomp
    have hadd : (goodSubSet.card : ℝ) / (Fintype.card SubCoins : ℝ) +
        ((Finset.univ.filter fun sub : SubCoins => sub ∉ goodSubSet).card : ℝ) /
          (Fintype.card SubCoins : ℝ) = 1 := by
      rw [← add_div, hcompR, div_self hSub_pos.ne']
    linarith
  have htotR : (2 : ℝ) ^ stageRandBits i.val =
      (Fintype.card SubCoins : ℝ) * (Fintype.card RestCoins : ℝ) := by exact_mod_cast htot_card
  have hhitR : (goodSubSet.card : ℝ) * (Fintype.card RestCoins : ℝ) ≤
      ((Finset.univ.filter fun r : BitString (stageRandBits i.val) =>
        sTarget ∈ ((bpeStageProtocol t i).proto r).run X Y).card : ℝ) := by exact_mod_cast hhit_card
  have hratio_le : (goodSubSet.card : ℝ) / (Fintype.card SubCoins : ℝ) ≤
      ((Finset.univ.filter fun r : BitString (stageRandBits i.val) =>
        sTarget ∈ ((bpeStageProtocol t i).proto r).run X Y).card : ℝ) /
        (2 : ℝ) ^ stageRandBits i.val := by
    rw [htotR, ← mul_div_mul_right _ _ hRest_pos.ne']
    exact div_le_div_of_nonneg_right hhitR (mul_pos hSub_pos hRest_pos).le
  have hhit_eq :
      ((Finset.univ.filter fun r : BitString (stageRandBits i.val) =>
        sTarget ∈ ((bpeStageProtocol t i).proto r).run X Y).card : ℝ) /
        (2 : ℝ) ^ stageRandBits i.val =
      (bpeStageProtocol t i).hitProb X Y (padTruthTable p.2.val (bpeLen i.val) hℓ f) := by
    rw [RandListProtocol.hitProb_eq_card_div]
    exact congrArg (· / _) (congrArg Nat.cast
      (card_filter_congr_equiv (Equiv.refl _) fun _ => Iff.rfl))
  calc (2 : ℝ) / 3 ≤ (15 : ℝ) / 16 := by norm_num
    _ ≤ (goodSubSet.card : ℝ) / (Fintype.card SubCoins : ℝ) := hgood_ratio
    _ ≤ _ := hratio_le
    _ = _ := hhit_eq

/-! ### Compactness (König's Lemma) and Proof of Theorem 5 -/

private abbrev StagePair2 (i : ℕ) : Type := XorList (bpeN i) (bpeM i) × XorList (bpeN i) (bpeM i)

/-- A finite prefix `p : ∀ i : Fin N, StagePair2 i` is `Good2` when every stage `i` whose query
horizon `bpeDep i` fits inside `N` refutes `bpeStageProtocol N i` at threshold `< 2 / 3`. -/
private def Good2 (N : ℕ) (p : ∀ i : Fin N, StagePair2 i) : Prop :=
  ∀ (i : Fin N), bpeDep i.val ≤ N →
    ∀ s : BitString (bpeN i.val),
      (xorMissingString (bpeN i.val) (bpeM i.val)).rel (p i).1 (p i).2 s →
      (bpeStageProtocol N i).hitProb (fun j => (p j).1) (fun j => (p j).2) s < (2 : ℝ) / 3

/-- Locality of `bpeStageProtocol`: changing slices `≥ bpeDep i` leaves `(bpeStageProtocol N i).run`
unchanged. -/
private theorem bpeStageProtocol_hitProb_congr {N₁ N₂ : ℕ} (i₁ : Fin N₁) (i₂ : Fin N₂)
    (hi : i₁.val = i₂.val)
    (p₁ : ∀ j : Fin N₁, StagePair2 j.val) (p₂ : ∀ j : Fin N₂, StagePair2 j.val)
    (hdep₁ : bpeDep i₁.val ≤ N₁) (hdep₂ : bpeDep i₂.val ≤ N₂)
    (hagree_pref : ∀ (j : ℕ) (hj1 : j < N₁) (hj2 : j < N₂), j < bpeDep i₁.val →
      p₁ ⟨j, hj1⟩ = p₂ ⟨j, hj2⟩)
    (s : BitString (bpeN i₁.val)) :
    (bpeStageProtocol N₁ i₁).hitProb (fun j => (p₁ j).1) (fun j => (p₁ j).2) s =
      (bpeStageProtocol N₂ i₂).hitProb (fun j => (p₂ j).1) (fun j => (p₂ j).2) (hi ▸ s) := by
  classical
  cases i₁ with
  | mk k hk1 =>
    cases i₂ with
    | mk k' hk2 =>
      dsimp only at hi
      subst hi
      rw [RandListProtocol.hitProb_eq_card_div, RandListProtocol.hitProb_eq_card_div]
      have hrun_eq : ∀ R : BitString (stageRandBits k),
          ((bpeStageProtocol N₁ ⟨k, hk1⟩).proto R).run (fun j => (p₁ j).1) (fun j => (p₁ j).2) =
          ((bpeStageProtocol N₂ ⟨k, hk2⟩).proto R).run (fun j => (p₂ j).1) (fun j => (p₂ j).2) := by
        intro R
        dsimp only [bpeStageProtocol]
        rw [Protocol.run_comap, Protocol.run_comap, Protocol.run_runAll, Protocol.run_runAll]
        congr 1
        funext idx
        unfold pairSimProtocol
        rw [Protocol.run_runAll, Protocol.run_runAll]
        congr 1; funext x
        refine congrArg (fun m => decide (bpeAmpReps k < 2 * m)) (congrArg Finset.card ?_)
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Protocol.run_map]
        rw [← oracleHalf_bpeFullOracle_false N₁ (fun j => (p₁ j).1) (fun j => (p₁ j).2),
          ← oracleHalf_bpeFullOracle_true N₁ (fun j => (p₁ j).1) (fun j => (p₁ j).2),
          ← oracleHalf_bpeFullOracle_false N₂ (fun j => (p₂ j).1) (fun j => (p₂ j).2),
          ← oracleHalf_bpeFullOracle_true N₂ (fun j => (p₂ j).1) (fun j => (p₂ j).2),
          run_simMleProtocol, run_simMleProtocol]
        have hT : (enumBPE ((activePairs k)[idx.val]).1.val).c *
            2 ^ ((enumBPE ((activePairs k)[idx.val]).1.val).d * ((activePairs k)[idx.val]).2.val) ≤
            bpeTimeCap k := (mem_activePairs_iff k _).mp (List.getElem_mem idx.isLt)
        have hO_agree : ∀ w : List Bool, w.length ≤ bpeTimeCap k →
            (w ∈ bpeFullOracle N₁ (fun j => (p₁ j).1) (fun j => (p₁ j).2) ↔
             w ∈ bpeFullOracle N₂ (fun j => (p₂ j).1) (fun j => (p₂ j).2)) := by
          intro w hw
          refine fullOracleOf_agree_le (L := bpeTimeCap k) ?_ ?_ hw
          · intro m hm
            have hmlt : m < bpeDep k := by
              by_contra hge
              have hlt := bpeTimeCap_lt_bpeHalfLen_succ (not_lt.mp hge)
              omega
            have hm1 : m < N₁ := lt_of_lt_of_le hmlt hdep₁
            have hm2 : m < N₂ := lt_of_lt_of_le hmlt hdep₂
            have heq := hagree_pref m hm1 hm2 hmlt
            simp [hm1, hm2, heq]
          · intro m hm
            have hmlt : m < bpeDep k := by
              by_contra hge
              have hlt := bpeTimeCap_lt_bpeHalfLen_succ (not_lt.mp hge)
              omega
            have hm1 : m < N₁ := lt_of_lt_of_le hmlt hdep₁
            have hm2 : m < N₂ := lt_of_lt_of_le hmlt hdep₂
            have heq := hagree_pref m hm1 hm2 hmlt
            simp [hm1, hm2, heq]
        rw [runWithCoins_mleOracle_congr _ (fun w hw => hO_agree w (hw.trans hT))]
      congr 1
      apply congrArg Nat.cast
      exact card_filter_congr_equiv (Equiv.refl _) fun R => by dsimp only; rw [hrun_eq R]; rfl

private theorem good2_down {N : ℕ} (p : ∀ i : Fin (N + 1), StagePair2 i.val)
    (hp : Good2 (N + 1) p) : Good2 N (fun i => p i.castSucc) := by
  intro i hdep s hrel
  have heq := bpeStageProtocol_hitProb_congr i i.castSucc rfl (fun j => p j.castSucc) p
    hdep (le_trans hdep (Nat.le_succ N)) (fun j hj1 hj2 _ => rfl) s
  rw [heq]
  exact hp i.castSucc (le_trans hdep (Nat.le_succ N)) s hrel

private theorem good2_nonempty (N : ℕ) : ∃ p : ∀ i : Fin N, StagePair2 i.val, Good2 N p := by
  have hn : ∀ i : Fin N, 1 ≤ bpeN i.val := fun i => Nat.two_pow_pos _
  have hL : ∀ i : Fin N, 1 ≤ bpeL i.val := fun i => one_le_bpeL i.val
  have hm : ∀ i : Fin N, 40 * bpeL i.val * bpeN i.val ≤ bpeM i.val := fun i => by
    have h32 := bpeLen_ge_32 i.val
    have hLi := bpeL_le_two_mul_sq i.val
    have hpoly : 40 * (2 * (bpeLen i.val) ^ 2) ≤ 2 ^ (bpeLen i.val) := by
      have h4 := poly4_le_two_pow h32
      have h4eq : (bpeLen i.val) ^ 4 = (bpeLen i.val) ^ 2 * (bpeLen i.val) ^ 2 := by ring
      have hsq : 1 ≤ (bpeLen i.val) ^ 2 := by nlinarith
      have : 40 * (2 * (bpeLen i.val) ^ 2) ≤ 288 * (bpeLen i.val) ^ 4 := by nlinarith
      exact this.trans h4
    calc 40 * bpeL i.val * bpeN i.val
        ≤ 40 * (2 * (bpeLen i.val) ^ 2) * 2 ^ (bpeLen i.val) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 hLi)
      _ ≤ 2 ^ (bpeLen i.val) * 2 ^ (bpeLen i.val) := Nat.mul_le_mul_right _ hpoly
      _ = 2 ^ (2 * bpeLen i.val) := by rw [← Nat.pow_add]; congr 1; ring
      _ ≤ 2 ^ (30 * bpeLen i.val) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨X, Y, hXY⟩ := winwin_list_lower_bound
    (fun j : Fin N => bpeN j.val) (fun j : Fin N => bpeM j.val) (fun j : Fin N => bpeL j.val)
    (bpeStageProtocol N) hn hL hm (bpeStageProtocol_budget N)
  refine ⟨fun i => (X i, Y i), fun i _ s hrel => ?_⟩
  exact lt_of_le_of_lt (hXY i s hrel) (winWinThreshold_lt_two_thirds N)

/-- Infinite sequence of `(X_i, Y_i)` extracted via König's lemma for Theorem 5. -/
private noncomputable def bpeInfPairs : ∀ i : ℕ, StagePair2 i :=
  (koenig_infinite_branch Good2 (fun _ hp => good2_down _ hp) good2_nonempty).choose

private theorem bpeInfPairs_good (N : ℕ) : Good2 N (fun i => bpeInfPairs i.val) :=
  (koenig_infinite_branch Good2 (fun _ hp => good2_down _ hp) good2_nonempty).choose_spec N

/-- The oracle `A₂` for Theorem 5. -/
private noncomputable def oracleA2 : Language Bool :=
  fullOracleOf bpeHalfLen
    (fun i => encodeXorHalfBit (bpeLen i) (bpeBitM i) (bpeInfPairs i).1)
    (fun i => encodeXorHalfBit (bpeLen i) (bpeBitM i) (bpeInfPairs i).2)

/-- **Theorem 5** (Section 1.2): there exists an oracle `A₂` and its multilinear extension
`mleOracle A₂` such that `BPE^{Ã₂} ⊆ SIZE^{A₂}[O(n)]` on all input lengths. -/
theorem theorem5_bpe_algebrization_barrier :
    ∃ A₂ : Language Bool, BPEWithOracle (mleOracle A₂) ⊆ LinearOracleSIZE A₂ := by
  classical
  refine ⟨oracleA2, ?_⟩
  rintro L ⟨k, Control, hfin, M, c, d, hL⟩
  let _ := Fintype.ofFinite Control
  let eCtrl := Fintype.equivFin Control
  let M' : MultiTapePTM k Bool (Fin (Fintype.card Control)) Unit := relabelPTM M eCtrl
  obtain ⟨r, hr⟩ := enumBPE_surjective ⟨k, Fintype.card Control, M', c, d⟩
  -- Constant `K` for linear-size `oracleA2`-circuits across ALL input lengths `ℓ`.
  refine ⟨62 * 64 * (2 ^ (r + 5) + d + c + 2) + 10, fun ℓ => ?_⟩
  let target : ℕ := max (2 ^ (r + 5)) ((d + 1) * ℓ + c + 1)
  let i : ℕ := Nat.clog 2 target
  have htarget_ge : target ≤ 2 ^ i := Nat.le_pow_clog (by decide) target
  have htarget_pos : 1 ≤ target := le_trans (by omega) (le_max_right _ _)
  have hpow_le_two_target : 2 ^ i ≤ 2 * target := by
    by_cases hi0 : i = 0
    · rw [hi0, pow_zero]; omega
    · have hlt : 2 ^ (i - 1) < target :=
        Nat.pow_pred_clog_lt_self 2 (show 1 < target by
          have : 32 ≤ 2 ^ (r + 5) := by
            calc 32 = 2 ^ 5 := by decide
              _ ≤ 2 ^ (r + 5) := Nat.pow_le_pow_right (by decide) (by omega)
          have h1 : 2 ^ (r + 5) ≤ target := le_max_left _ _
          omega)
      have hsucc : 2 ^ i = 2 * 2 ^ (i - 1) := by
        have : i = (i - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.pow_succ, mul_comm]
      omega
  have hi_ge_r : r ≤ i := by
    have hpow : 2 ^ (r + 5) ≤ 2 ^ i := (le_max_left _ _).trans htarget_ge
    have hle : r + 5 ≤ i := (Nat.pow_le_pow_iff_right (by decide)).mp hpow
    omega
  have hℓ_le_len : ℓ ≤ bpeLen i := by
    unfold bpeLen
    have h1 : (d + 1) * ℓ + c + 1 ≤ 2 ^ i := (le_max_right _ _).trans htarget_ge
    have h2 : ℓ ≤ 2 ^ i := by nlinarith
    have h3 : 2 ^ i ≤ 2 ^ (i + 5) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hT_le_cap : c * 2 ^ (d * ℓ) ≤ bpeTimeCap i := by
    unfold bpeTimeCap bpeLen
    have hc_le : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
    have h1 : (d + 1) * ℓ + c + 1 ≤ 2 ^ i := (le_max_right _ _).trans htarget_ge
    have h2 : c + d * ℓ ≤ 2 * 2 ^ (i + 5) := by
      have h3 : 2 ^ i ≤ 2 ^ (i + 5) := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    calc c * 2 ^ (d * ℓ) ≤ 2 ^ c * 2 ^ (d * ℓ) := Nat.mul_le_mul_right _ hc_le
      _ = 2 ^ (c + d * ℓ) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 * 2 ^ (i + 5)) := Nat.pow_le_pow_right (by decide) h2
  -- Pair `p = (r, ℓ)` belongs to `activePairs i`.
  let p : Fin (i + 1) × Fin (bpeLen i + 1) :=
    (⟨r, Nat.lt_succ_of_le hi_ge_r⟩, ⟨ℓ, Nat.lt_succ_of_le hℓ_le_len⟩)
  have hp_mem : p ∈ activePairs i := by
    rw [mem_activePairs_iff]
    dsimp only [p]
    rw [hr]
    exact hT_le_cap
  -- Apply `Good2 (bpeDep i)` on `bpeInfPairs` to deduce `padTruthTable fL` is a non-solution at
  -- stage `i`.
  let N := bpeDep i
  have hi_lt_N : i < N := by
    dsimp only [N]; unfold bpeDep
    have := i_add_two_le_bpeLen i
    omega
  let fL : BitString ℓ → Bool := fun x => decide (List.ofFn x ∈ L)
  let sL : BitString (bpeN i) := padTruthTable ℓ (bpeLen i) hℓ_le_len fL
  have hagree_inf : ∀ w : List Bool, w.length ≤ bpeTimeCap i →
      (w ∈ oracleA2 ↔ w ∈ bpeFullOracle N (fun j => (bpeInfPairs j.val).1)
        (fun j => (bpeInfPairs j.val).2)) := by
    intro w hw
    refine fullOracleOf_agree_le (L := bpeTimeCap i) ?_ ?_ hw
    · intro j hj
      have hjlt : j < N := by
        by_contra hge
        have hlt := bpeTimeCap_lt_bpeHalfLen_succ (not_lt.mp hge)
        omega
      simp only [hjlt, dite_true]
    · intro j hj
      have hjlt : j < N := by
        by_contra hge
        have hlt := bpeTimeCap_lt_bpeHalfLen_succ (not_lt.mp hge)
        omega
      simp only [hjlt, dite_true]
  have hdec_fL : ∀ x : BitString ℓ,
      (2 : ℝ) / 3 ≤ machineProb (enumBPE p.1.val).M (mleOracle oracleA2)
        ((enumBPE p.1.val).c * 2 ^ ((enumBPE p.1.val).d * p.2.val)) (List.ofFn x)
        (fun w => decodeBoolOut w = fL x) := by
    intro x
    dsimp only [p]
    rw [hr]
    dsimp only
    rw [machineProb_relabel]
    have hx := hL (List.ofFn x)
    simp only [List.length_ofFn] at hx
    by_cases hmem : List.ofFn x ∈ L
    · have hfx : fL x = true := by simp [fL, hmem]
      rw [hfx]
      exact hx.1 hmem
    · have hfx : fL x = false := by simp [fL, hmem]
      rw [hfx]
      exact hx.2 hmem
  have hhit_ge : (2 : ℝ) / 3 ≤
      (bpeStageProtocol N ⟨i, hi_lt_N⟩).hitProb
        (fun j => (bpeInfPairs j.val).1) (fun j => (bpeInfPairs j.val).2) sL :=
    bpeStageProtocol_hitProb_ge ⟨i, hi_lt_N⟩
      (fun j => (bpeInfPairs j.val).1) (fun j => (bpeInfPairs j.val).2)
      oracleA2 hagree_inf p hp_mem fL hdec_fL
  have hnonSol : ¬(xorMissingString (bpeN i) (bpeM i)).rel
      (bpeInfPairs i).1 (bpeInfPairs i).2 sL := by
    intro hrel
    have hlt := bpeInfPairs_good N ⟨i, hi_lt_N⟩ le_rfl sL hrel
    linarith
  rw [xorMissingString_rel_iff] at hnonSol
  push Not at hnonSol
  obtain ⟨a, b, hab⟩ := hnonSol
  -- Build the linear-size padded oracle circuit `xorNonSolCircuitPad ℓ (bpeLen i) hℓ_le_len
  -- (bpeBitM i) a b`.
  let C := xorNonSolCircuitPad ℓ (bpeLen i) hℓ_le_len (bpeBitM i) a b
  refine ⟨C, ?_, ?_⟩
  · -- Wire size bound: `2 * (30 * bpeLen i + bpeLen i + 1) + 6 = 62 * bpeLen i + 8 ≤ K * (ℓ + 1)`.
    dsimp only [C]
    rw [wireSize_xorNonSolCircuitPad]
    have hlen_le : bpeLen i ≤ 64 * target := by
      unfold bpeLen
      rw [Nat.pow_add]
      have h32 : 2 ^ 5 = 32 := by decide
      rw [h32]
      omega
    have htarget_le : target ≤ (2 ^ (r + 5) + d + c + 2) * (ℓ + 1) := by
      have h1 : 2 ^ (r + 5) ≤ (2 ^ (r + 5) + d + c + 2) * (ℓ + 1) :=
        calc 2 ^ (r + 5) ≤ (2 ^ (r + 5) + d + c + 2) * 1 := by omega
          _ ≤ (2 ^ (r + 5) + d + c + 2) * (ℓ + 1) := Nat.mul_le_mul_left _ (by omega)
      have h2 : (d + 1) * ℓ + c + 1 ≤ (2 ^ (r + 5) + d + c + 2) * (ℓ + 1) := by
        have hmul : (d + 1) * ℓ + c + 1 ≤ (d + c + 2) * (ℓ + 1) := by nlinarith
        have hle : d + c + 2 ≤ 2 ^ (r + 5) + d + c + 2 := by
          rw [show 2 ^ (r + 5) + d + c + 2 = 2 ^ (r + 5) + (d + c + 2) by ring]
          exact Nat.le_add_left _ _
        exact hmul.trans (Nat.mul_le_mul_right _ hle)
      exact max_le h1 h2
    have hbitM : bpeBitM i = 30 * bpeLen i := rfl
    rw [hbitM]
    nlinarith only [hlen_le, htarget_le]
  · -- Correctness of `C` on length `ℓ` for `PromiseProblem.ofSet L`.
    have hslice : oracleA2.slice (bpeBitM i + bpeLen i + 1) =
        encodeXorSliceBit (bpeLen i) (bpeBitM i) (bpeInfPairs i).1 (bpeInfPairs i).2 := by
      have hsl := slice_fullOracleOf bpeHalfLen_strictMono.injective
        (fun j => encodeXorHalfBit (bpeLen j) (bpeBitM j) (bpeInfPairs j).1)
        (fun j => encodeXorHalfBit (bpeLen j) (bpeBitM j) (bpeInfPairs j).2) i
      exact hsl
    have heval : ∀ x : BitString ℓ, C.eval (oracleInterpretation oracleA2) x 0 = fL x := by
      intro x
      dsimp only [C]
      rw [eval_xorNonSolCircuitPad ℓ (bpeLen i) hℓ_le_len (bpeBitM i) oracleA2
        (bpeInfPairs i).1 (bpeInfPairs i).2 hslice a b x]
      have hxor : xor ((bpeInfPairs i).1 a (BitString.equivFin (bpeLen i)
            (padBitString ℓ (bpeLen i) hℓ_le_len x)))
          ((bpeInfPairs i).2 b (BitString.equivFin (bpeLen i)
            (padBitString ℓ (bpeLen i) hℓ_le_len x))) =
          sL (BitString.equivFin (bpeLen i) (padBitString ℓ (bpeLen i) hℓ_le_len x)) :=
        (congrFun hab _).symm
      rw [hxor]
      exact padTruthTable_padBitString ℓ (bpeLen i) hℓ_le_len fL x
    constructor
    · intro x hx
      rw [heval x]
      have hmem : List.ofFn x ∈ L := hx
      simp [fL, hmem]
    · intro x hx
      rw [heval x]
      have hnot : List.ofFn x ∉ L := hx
      simp [fL, hnot]

end Papers.lipics_itcs_2026_37
