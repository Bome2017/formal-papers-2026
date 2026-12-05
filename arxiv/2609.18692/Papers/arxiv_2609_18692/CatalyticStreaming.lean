module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Vinciguerra, "An Operator Approach
   to Register Programs for Catalytic Computing", arXiv:2609.18692,
   https://arxiv.org/abs/2609.18692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18692.SequentialPowering
public import CslibFrontier.Computability.Streaming.MultiPass
public import CslibFrontier.Computability.Streaming.Frequency
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Catalytic Multi-Pass Streaming and Exact Frequency Moments

This module formalizes **Section 5.1** of Antoine Vinciguerra, *An Operator Approach to Register
Programs for Catalytic Computing* (`arXiv:2609.18692`), built directly on
`CslibFrontier.Computability.Streaming.MultiPass` (`Cslib.Streaming.MultiPass`) and
`CslibFrontier.Computability.Streaming.Frequency` (`Cslib.Streaming.freqMoment`).

## Main definitions

* `Papers.arxiv_2609_18692.CatalyticMultiPass`: a deterministic multi-pass catalytic streaming
  algorithm with separate catalytic state `σ_c` and regular working state `σ_r`, an initial
  preprocessing map `prep : σ_c → σ_c × σ_r`, per-item update, end-of-pass transition, and output
  readout, lowering directly to `Cslib.Streaming.MultiPass` via `toMultiPass`.
* `Papers.arxiv_2609_18692.CatalyticMultiPass.IsCatalyticallyClean`: after `q` passes, the
  catalytic register `σ_c` is restored identically to its arbitrary initial value `c₀` on every
  stream.
* `Papers.arxiv_2609_18692.CatalyticMultiPass.CatSpaceLE` and `RegSpaceLE`: injective bit-string
  encodings (`Cslib.BitString`) bounding catalytic and regular memory separately and combining into
  `Cslib.Streaming.MultiPass.SpaceLE`.
* `Papers.arxiv_2609_18692.StreamableAccess`: one-pass additive access `R ← R + c • y(σ)` to a
  streamable element `y(σ)` of a commutative `ZMod p`-algebra `A` using `sBits` of regular memory.

## Main results

* `Papers.arxiv_2609_18692.streamable_commutative_powering`
  (`thm:streamable-commutative-powering`, **Theorem 5.1**): for every `r ≥ 2`, `N ≥ 1`, prime
  `p > max (2r - 1) (Nat.log (2r - 1) N + 1)`, commutative `ZMod p`-algebra `A` of cardinality
  `≤ p ^ d`, and streamable element `y` with `sBits` access workspace, `y(σ) ^ N` is computed
  catalytically cleanly in `q ≤ 4 * δ * N ^ (log 4 / log δ)` passes, `r * d * Nat.clog 2 p`
  catalytic bits, and `d * Nat.clog 2 p + sBits + Nat.clog 2 (q + 1)` regular bits.
* `Papers.arxiv_2609_18692.catalytic_frequency_moments`
  (`cor:catalytic-frequency-moments`, **Corollary 5.1.1**): for every `D ≥ 1`, `r ≥ 3`, `n ≥ 1`,
  and stream length bound `m ≥ 1`, there is a prime `p` with `m ^ D < p` and
  `p ≤ 2 * max (max (2r - 1) (Nat.log (2r - 1) D + 1)) (m ^ D)` and a catalytically clean
  multi-pass streaming algorithm computing the exact `Cslib.Streaming.freqMoment D σ` in
  `q ≤ 4 * (2r - 1) * D ^ (log 4 / log (2r - 1))` passes, `r * n * Nat.clog 2 p` catalytic bits,
  and `Nat.clog 2 p + Nat.clog 2 (q + 1)` regular bits (independent of the universe size `n`).
-/

public section

namespace Papers.arxiv_2609_18692

open Cslib Cslib.Streaming

/-! ### Catalytic multi-pass streaming model -/

/-- A deterministic **catalytic multi-pass streaming algorithm** with catalytic memory `σ_c`,
regular workspace `σ_r`, stream alphabet `α`, and output type `β`. Starting from arbitrary
catalytic memory `c₀ : σ_c`, `prep c₀` performs any stream-free preprocessing before pass `0`,
and each pass folds `update` across the stream followed by `endPass`. -/
structure CatalyticMultiPass (σ_c σ_r α β : Type*) where
  /-- Initial state before reading the first item of pass `0`, given catalytic tape `c₀`. -/
  prep : σ_c → σ_c × σ_r
  /-- Per-item transition during a pass. -/
  update : σ_c × σ_r → α → σ_c × σ_r
  /-- Transition executed at the end of each pass. -/
  endPass : σ_c × σ_r → σ_c × σ_r
  /-- Final answer read from the regular workspace (or full state). -/
  output : σ_c × σ_r → β

namespace CatalyticMultiPass

variable {σ_c σ_r α β : Type*} (M : CatalyticMultiPass σ_c σ_r α β)

/-- Lower `M` with fixed initial catalytic memory `c₀` to a standard
`Cslib.Streaming.MultiPass` algorithm. -/
def toMultiPass (c₀ : σ_c) : MultiPass (σ_c × σ_r) α β where
  init := M.prep c₀
  update := M.update
  output := M.output
  endPass := M.endPass

/-- Final state after `q` passes starting from catalytic memory `c₀`. -/
def finalState (q : ℕ) (c₀ : σ_c) (s : List α) : σ_c × σ_r :=
  (M.toMultiPass c₀).passes s q

/-- Final answer after `q` passes starting from catalytic memory `c₀`. -/
def run (q : ℕ) (c₀ : σ_c) (s : List α) : β :=
  (M.toMultiPass c₀).run q s

/-- `M` is **catalytically clean** in `q` passes if after `q` passes over any stream `s`, the
catalytic register is restored identically to its initial contents `c₀`. -/
def IsCatalyticallyClean (q : ℕ) : Prop :=
  ∀ (c₀ : σ_c) (s : List α), (M.finalState q c₀ s).1 = c₀

/-- `M` uses at most `b_c` bits of catalytic memory. -/
def CatSpaceLE (_ : CatalyticMultiPass σ_c σ_r α β) (b_c : ℕ) : Prop :=
  ∃ enc : σ_c → BitString b_c, Function.Injective enc

/-- `M` uses at most `b_r` bits of regular memory. -/
def RegSpaceLE (_ : CatalyticMultiPass σ_c σ_r α β) (b_r : ℕ) : Prop :=
  ∃ enc : σ_r → BitString b_r, Function.Injective enc

/-- Separate catalytic and regular bit-string encodings combine into a `Cslib.Streaming.MultiPass`
space bound `b_c + b_r` on every initial catalytic configuration `c₀` and stream length `m`. -/
theorem spaceLE_toMultiPass {b_c b_r q m : ℕ}
    (hc : M.CatSpaceLE b_c) (hr : M.RegSpaceLE b_r) (c₀ : σ_c) :
    (M.toMultiPass c₀).SpaceLE q m (b_c + b_r) := by
  obtain ⟨ec, hec⟩ := hc
  obtain ⟨er, her⟩ := hr
  refine ⟨fun st => Fin.append (ec st.1) (er st.2), fun x _ y _ hxy => ?_⟩
  have h1 : ec x.1 = ec y.1 := by
    funext i
    have hi := congr_fun hxy (Fin.castAdd b_r i)
    simpa [Fin.append_left] using hi
  have h2 : er x.2 = er y.2 := by
    funext j
    have hj := congr_fun hxy (Fin.natAdd b_c j)
    simpa [Fin.append_right] using hj
  exact Prod.ext (hec h1) (her h2)

end CatalyticMultiPass

/-- Any finite type of cardinality `≤ 2 ^ b` injects into `Cslib.BitString b`. -/
theorem exists_bitString_inj_of_card_le {τ : Type*} [Fintype τ] {b : ℕ}
    (h : Fintype.card τ ≤ 2 ^ b) :
    ∃ enc : τ → BitString b, Function.Injective enc := by
  have hcard : Fintype.card τ ≤ Fintype.card (BitString b) := by
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨e, e.injective⟩

/-! ### Splitting a register program at its input-access instructions -/

/-- Split a register program `P` into a sequence of `(prefix, target, coeff)` input-access stages
together with the trailing input-free suffix `post`. Every prefix and `post` has `inputCount = 0`.
-/
private noncomputable def splitAtInputs {R : Type*} [CommRing R] {s : ℕ} :
    RegProg R s → List (RegProg R s × Fin s × R) × RegProg R s
  | [] => ([], [])
  | RegInstr.basic i p h :: rest =>
    match splitAtInputs rest with
    | ([], post) => ([], RegInstr.basic i p h :: post)
    | ((pre, tgt, c) :: tl, post) => ((RegInstr.basic i p h :: pre, tgt, c) :: tl, post)
  | RegInstr.input i c :: rest =>
    let (steps, post) := splitAtInputs rest
    (([], i, c) :: steps, post)

private theorem splitAtInputs_length {R : Type*} [CommRing R] {s : ℕ} (P : RegProg R s) :
    (splitAtInputs P).1.length = P.inputCount := by
  induction P with
  | nil => simp [splitAtInputs]
  | cons instr rest ih =>
    cases instr with
    | basic i p h =>
      simp only [splitAtInputs, RegProg.inputCount_cons, RegInstr.isInput_basic,
        Bool.false_eq_true, ↓reduceIte, zero_add]
      cases hsp : splitAtInputs rest with
      | mk steps post =>
        rw [hsp] at ih
        cases steps with
        | nil => exact ih
        | cons hd tl => exact ih
    | input i c =>
      simp only [splitAtInputs, RegProg.inputCount_cons, RegInstr.isInput_input, ↓reduceIte]
      rw [List.length_cons, ih, Nat.add_comm]

private theorem splitAtInputs_inputCount_zero {R : Type*} [CommRing R] {s : ℕ} (P : RegProg R s) :
    (∀ stp ∈ (splitAtInputs P).1, stp.1.inputCount = 0) ∧
      (splitAtInputs P).2.inputCount = 0 := by
  induction P with
  | nil => simp [splitAtInputs]
  | cons instr rest ih =>
    cases instr with
    | basic i p h =>
      simp only [splitAtInputs]
      cases hsp : splitAtInputs rest with
      | mk steps post =>
        rw [hsp] at ih
        cases steps with
        | nil =>
          refine ⟨fun _ h => absurd h (List.not_mem_nil), ?_⟩
          simp [RegProg.inputCount_cons, RegInstr.isInput_basic, ih.2]
        | cons hd tl =>
          refine ⟨fun stp hstp => ?_, ih.2⟩
          rcases List.mem_cons.mp hstp with rfl | hmem
          · have hhd := ih.1 hd (List.mem_cons_self ..)
            simp [RegProg.inputCount_cons, RegInstr.isInput_basic, hhd]
          · exact ih.1 stp (List.mem_cons_of_mem _ hmem)
    | input i c =>
      simp only [splitAtInputs]
      cases hsp : splitAtInputs rest with
      | mk steps post =>
        rw [hsp] at ih
        refine ⟨fun stp hstp => ?_, ih.2⟩
        rcases List.mem_cons.mp hstp with rfl | hmem
        · simp
        · exact ih.1 stp hmem

private theorem splitAtInputs_isPassive {R : Type*} [CommRing R] {s : ℕ} {o : Fin s}
    {P : RegProg R s} (hp : P.IsPassive o) :
    (∀ stp ∈ (splitAtInputs P).1, stp.1.IsPassive o) ∧ (splitAtInputs P).2.IsPassive o := by
  induction P with
  | nil =>
    exact ⟨fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil)⟩
  | cons instr rest ih =>
    have hi : instr.IsPassive o := hp instr (List.mem_cons_self ..)
    have hrest : RegProg.IsPassive o rest := fun j hj => hp j (List.mem_cons_of_mem _ hj)
    have ih' := ih hrest
    cases instr with
    | basic i p h =>
      simp only [splitAtInputs]
      cases hsp : splitAtInputs rest with
      | mk steps post =>
        rw [hsp] at ih'
        cases steps with
        | nil =>
          refine ⟨fun _ h => absurd h (List.not_mem_nil), fun j hj => ?_⟩
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact hi
          · exact ih'.2 j hj'
        | cons hd tl =>
          refine ⟨fun stp hstp => ?_, ih'.2⟩
          rcases List.mem_cons.mp hstp with rfl | hmem
          · intro j hj
            rcases List.mem_cons.mp hj with rfl | hj'
            · exact hi
            · exact ih'.1 hd (List.mem_cons_self ..) j hj'
          · exact ih'.1 stp (List.mem_cons_of_mem _ hmem)
    | input i c =>
      simp only [splitAtInputs]
      cases hsp : splitAtInputs rest with
      | mk steps post =>
        rw [hsp] at ih'
        refine ⟨fun stp hstp => ?_, ih'.2⟩
        rcases List.mem_cons.mp hstp with rfl | hmem
        · exact fun _ h => absurd h (List.not_mem_nil)
        · exact ih'.1 stp hmem

/-- An input-free register program evaluates identically regardless of the input element `x`. -/
private theorem evalA_eq_of_inputCount_zero {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {s : ℕ} {P : RegProg R s} (h0 : P.inputCount = 0) (x₁ x₂ : A) (st : Fin s → A) :
    P.evalA x₁ st = P.evalA x₂ st := by
  induction P generalizing st with
  | nil => simp
  | cons instr rest ih =>
    cases instr with
    | basic i p h =>
      simp only [RegProg.inputCount_cons, RegInstr.isInput_basic, Bool.false_eq_true,
        ↓reduceIte, zero_add] at h0
      simp only [RegProg.evalA_cons, RegInstr.evalA_basic]
      exact ih h0 _
    | input i c =>
      simp only [RegProg.inputCount_cons, RegInstr.isInput_input, ↓reduceIte] at h0
      omega

/-- Evaluate a split program `(steps, post)` sequentially stage-by-stage. -/
private noncomputable def evalStages {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {s : ℕ}
    (steps : List (RegProg R s × Fin s × R)) (post : RegProg R s) (x : A) (st : Fin s → A) :
    Fin s → A :=
  match steps with
  | [] => post.evalA x st
  | (pre, tgt, c) :: tl =>
    let st1 := pre.evalA x st
    let st2 := Function.update st1 tgt (st1 tgt + algebraMap R A c * x)
    evalStages tl post x st2

private theorem evalStages_splitAtInputs {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {s : ℕ} (P : RegProg R s) (x : A) (st : Fin s → A) :
    evalStages (splitAtInputs P).1 (splitAtInputs P).2 x st = P.evalA x st := by
  induction P generalizing st with
  | nil => simp [splitAtInputs, evalStages]
  | cons instr rest ih =>
    cases instr with
    | basic i p h =>
      simp only [splitAtInputs, RegProg.evalA_cons]
      cases hsp : splitAtInputs rest with
      | mk steps post =>
        have ih' := ih (RegInstr.basic i p h |>.evalA x st)
        rw [hsp] at ih'
        cases steps with
        | nil => simpa [evalStages, RegProg.evalA_cons] using ih'
        | cons hd tl =>
          rcases hd with ⟨pre, tgt, c⟩
          simpa [evalStages, RegProg.evalA_cons] using ih'
    | input i c =>
      simp only [splitAtInputs, RegProg.evalA_cons]
      cases hsp : splitAtInputs rest with
      | mk steps post =>
        have ih' := ih (RegInstr.input i c |>.evalA x st)
        rw [hsp] at ih'
        simpa [evalStages, RegProg.evalA_nil, RegInstr.evalA_input] using ih'

/-- A non-constant power `X ^ N` (`N ≥ 1`) cannot be computed with `0` input accesses over a field.
-/
private theorem inputCount_pos_of_clean_pow {K : Type*} [Field K] {s N : ℕ} (hN : 1 ≤ N)
    {o : Fin s} {P : RegProg K s} (hc : P.CleanlyComputesPoly o (Polynomial.X ^ N)) :
    0 < P.inputCount := by
  by_contra h0
  have hzero : P.inputCount = 0 := by omega
  have h01 := evalA_eq_of_inputCount_zero hzero (0 : K) (1 : K) (fun _ => (0 : K))
  have hc0 := congr_fun (hc.evalA_eq (0 : K) (fun _ => (0 : K))) o
  have hc1 := congr_fun (hc.evalA_eq (1 : K) (fun _ => (0 : K))) o
  have heq := congr_fun h01 o
  rw [hc0, hc1] at heq
  simp only [Function.update_self, zero_add, map_pow, Polynomial.aeval_X,
    zero_pow (by omega : N ≠ 0), one_pow] at heq
  exact zero_ne_one heq

/-! ### Theorem 5.1: Streamable powering in a commutative `𝔽_p`-algebra -/

/-- One-pass additive access to a streamable element `y : List α → A` of a `ZMod p`-algebra `A`,
using `sBits` bits of regular working memory `σ_acc`: for any scalar `c : ZMod p` and initial
register value `u : A`, folding `step c` over a stream `s` from `(u, init)` produces
`(u + (c : ZMod p) • y s, init)`. -/
structure StreamableAccess (p : ℕ) (A α σ_acc : Type*) [CommRing A] [Algebra (ZMod p) A]
    (y : List α → A) (sBits : ℕ) where
  /-- Initial auxiliary workspace state (reset at the end of the pass). -/
  init : σ_acc
  /-- Single-item streaming update implementing `+ c • y(s)` into an `A`-valued register. -/
  step : ZMod p → A × σ_acc → α → A × σ_acc
  /-- Finalization at the end of a pass yielding the updated register value. -/
  finish : ZMod p → A × σ_acc → A
  /-- Correctness: one pass adds `c • y(s)` to `u`. -/
  spec : ∀ (c : ZMod p) (u : A) (s : List α),
    finish c (s.foldl (step c) (u, init)) = u + algebraMap (ZMod p) A c * y s
  /-- Regular space bound of the auxiliary streaming workspace `σ_acc`. -/
  space : ∃ enc : σ_acc → BitString sBits, Function.Injective enc

/-- **Theorem 5.1** (`thm:streamable-commutative-powering` of `arXiv:2609.18692`):
Fix `r ≥ 2`, `N ≥ 1`, `δ = 2 * r - 1`, prime `p > max δ (Nat.log δ N + 1)`, and a commutative
`ZMod p`-algebra `A` with `Fintype.card A ≤ p ^ d`. For any streamable element `y : List α → A`
with one-pass additive access using `sBits` regular bits, there is a catalytically clean
`q`-pass streaming algorithm computing `y(s) ^ N` with:
* `q ≤ 4 * δ * N ^ (log 4 / log δ)` passes;
* `r * d * Nat.clog 2 p` bits of catalytic memory;
* `d * Nat.clog 2 p + sBits + Nat.clog 2 (q + 1)` bits of regular memory. -/
theorem streamable_commutative_powering.{u, v, w} {p d r N sBits : ℕ} [Fact p.Prime]
    (hr : 2 ≤ r) (hN : 1 ≤ N)
    (hp : max (2 * r - 1) (Nat.log (2 * r - 1) N + 1) < p)
    {A : Type u} {α : Type v} {σ_acc : Type w} [CommRing A] [Algebra (ZMod p) A] [Fintype A]
    (hcardA : Fintype.card A ≤ p ^ d)
    {y : List α → A} (acc : StreamableAccess p A α σ_acc y sBits) :
    ∃ (q : ℕ) (σ_c : Type u) (σ_r : Type (max u w)) (M : CatalyticMultiPass σ_c σ_r α A),
      (q : ℝ) ≤ 4 * ((2 * r - 1 : ℕ) : ℝ) *
        (N : ℝ) ^ (Real.log 4 / Real.log ((2 * r - 1 : ℕ) : ℝ)) ∧
      M.IsCatalyticallyClean q ∧
      (∀ (c₀ : σ_c) (s : List α), M.run q c₀ s = (y s) ^ N) ∧
      M.CatSpaceLE (r * d * Nat.clog 2 p) ∧
      M.RegSpaceLE (d * Nat.clog 2 p + sBits + Nat.clog 2 (q + 1)) := by
  have hchar : ringChar (ZMod p) = 0 ∨
      max (2 * r - 1) (Nat.log (2 * r - 1) N + 1) < ringChar (ZMod p) :=
    Or.inr (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨q_bound, hq_real, o0, P0, hP0_pass, hP0_cnt, hP0_clean⟩ :=
    four_call_sequential_powering_poly (K := ZMod p) hr hN hchar
  -- Reindex `P0` so the passive output register is `Fin.last r`.
  let sw : Fin (r + 1) ≃ Fin (r + 1) := Equiv.swap o0 (Fin.last r)
  let P : RegProg (ZMod p) (r + 1) := P0.reindex sw sw.injective
  have hP_pass : P.IsPassive (Fin.last r) := by
    intro instr hi
    rcases RegProg.mem_reindex.mp hi with ⟨i₀, hi₀, rfl⟩
    exact RegInstr.isPassive_reindex sw sw.injective (fun j hj => by
      have : sw j = sw o0 := by simpa [sw] using hj
      exact sw.injective this) (hP0_pass i₀ hi₀)
  have hP_clean : P.CleanlyComputesPoly (Fin.last r) (Polynomial.X ^ N) := by
    rw [RegProg.cleanlyComputesPoly_iff, RegProg.evalPoly_def]
    have h := RegProg.evalA_reindex_clean sw sw.injective hP0_clean
      (MvPolynomial.C Polynomial.X : MvPolynomial (Fin (r + 1)) (Polynomial (ZMod p)))
      (fun i => MvPolynomial.X i)
    simp only [sw, Equiv.swap_apply_left, map_pow, Polynomial.aeval_X] at h
    rw [h]
    simp [map_pow]
  have hP_cnt_le : P.inputCount ≤ q_bound := by
    simpa [P, RegProg.inputCount_reindex] using hP0_cnt
  let q := P.inputCount
  have hq_pos : 0 < q := inputCount_pos_of_clean_pow hN hP_clean
  have hq_real' : (q : ℝ) ≤ 4 * ((2 * r - 1 : ℕ) : ℝ) *
      (N : ℝ) ^ (Real.log 4 / Real.log ((2 * r - 1 : ℕ) : ℝ)) :=
    le_trans (Nat.cast_le.mpr hP_cnt_le) hq_real
  -- Split `P` into `q` input-access stages `(pre_k, tgt_k, coeff_k)` and final suffix `post`.
  let sp := splitAtInputs P
  let steps := sp.1
  let post := sp.2
  have hlen : steps.length = q := splitAtInputs_length P
  have hzero_all := splitAtInputs_inputCount_zero P
  -- Helper: evaluate a register program on `(cat, out)` packed as `Fin.snoc cat out`.
  let pack : (Fin r → A) × A → (Fin (r + 1) → A) := fun st => Fin.snoc st.1 st.2
  let unpack : (Fin (r + 1) → A) → (Fin r → A) × A :=
    fun v => (fun j => v (Fin.castSucc j), v (Fin.last r))
  have hpack_unpack : ∀ v, pack (unpack v) = v := by
    intro v; funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [pack, unpack]
    · intro j; simp [pack, unpack]
  have hunpack_pack : ∀ st, unpack (pack st) = st := by
    intro st; ext
    · simp [pack, unpack]
    · simp [pack, unpack]
  let applyProg0 : RegProg (ZMod p) (r + 1) → (Fin r → A) × A → (Fin r → A) × A :=
    fun Q st => unpack (Q.evalA (0 : A) (pack st))
  -- Build the catalytic multi-pass machine.
  let getStep : Fin q → RegProg (ZMod p) (r + 1) × Fin (r + 1) × ZMod p :=
    fun k => steps.get (k.cast hlen.symm)
  let M : CatalyticMultiPass (Fin r → A) (A × σ_acc × Fin (q + 1)) α A :=
    { prep := fun c₀ =>
        let st0 := applyProg0 (getStep ⟨0, hq_pos⟩).1 (c₀, 0)
        (st0.1, (st0.2, acc.init, ⟨0, Nat.succ_pos q⟩))
      update := fun state a =>
        let (cat, out, ws, idx) := state
        if hlt : idx.1 < q then
          let (_, tgt, c) := getStep ⟨idx.1, hlt⟩
          let v := pack (cat, out)
          let (u', ws') := acc.step c (v tgt, ws) a
          let v' := Function.update v tgt u'
          let (cat', out') := unpack v'
          (cat', out', ws', idx)
        else
          state
      endPass := fun state =>
        let (cat, out, ws, idx) := state
        if hlt : idx.1 < q then
          let (_, tgt, c) := getStep ⟨idx.1, hlt⟩
          let v := pack (cat, out)
          let u' := acc.finish c (v tgt, ws)
          let v' := Function.update v tgt u'
          let st' := unpack v'
          if hnext : idx.1 + 1 < q then
            let st'' := applyProg0 (getStep ⟨idx.1 + 1, hnext⟩).1 st'
            (st''.1, (st''.2, acc.init, ⟨idx.1 + 1, Nat.lt_succ_of_lt hnext⟩))
          else
            let st'' := applyProg0 post st'
            (st''.1, (st''.2, acc.init, ⟨q, Nat.lt_succ_self q⟩))
        else
          state
      output := fun state => state.2.1 }
  -- Helper lemma: folding `M.update` over `s` when `idx.1 < q` drives `acc.step`.
  have hfold_pass : ∀ (k : ℕ) (hk : k < q) (v : Fin (r + 1) → A) (ws : σ_acc) (s : List α),
      let (_, tgt, c) := getStep ⟨k, hk⟩
      let res := s.foldl (acc.step c) (v tgt, ws)
      (M.toMultiPass (fun _ => 0)).stateFrom
          ((unpack v).1, ((unpack v).2, ws, ⟨k, by omega⟩)) s =
        let v' := Function.update v tgt res.1
        ((unpack v').1, ((unpack v').2, res.2, ⟨k, by omega⟩)) := by
    intro k hk v ws s
    induction s generalizing v ws with
    | nil =>
      simp only [Algorithm.stateFrom, List.foldl_nil, Function.update_eq_self]
    | cons a s ih =>
      simp only [Algorithm.stateFrom, List.foldl_cons] at ih ⊢
      have hupd_step : M.update ((unpack v).1, ((unpack v).2, ws, ⟨k, by omega⟩)) a =
          let (_, tgt, c) := getStep ⟨k, hk⟩
          let p1 := acc.step c (v tgt, ws) a
          let v1 := Function.update v tgt p1.1
          ((unpack v1).1, ((unpack v1).2, p1.2, ⟨k, by omega⟩)) := by
        simp only [M, hk, ↓reduceDIte, hpack_unpack]
      change (M.toMultiPass (fun _ => 0)).stateFrom
          (M.update ((unpack v).1, ((unpack v).2, ws, ⟨k, by omega⟩)) a) s = _
      rw [hupd_step]
      dsimp only
      have ih1 := ih (Function.update v (getStep ⟨k, hk⟩).2.1
          (acc.step (getStep ⟨k, hk⟩).2.2 (v (getStep ⟨k, hk⟩).2.1, ws) a).1)
        (acc.step (getStep ⟨k, hk⟩).2.2 (v (getStep ⟨k, hk⟩).2.1, ws) a).2
      simp only [Function.update_self, Function.update_idem] at ih1
      exact ih1
  -- Track the partial execution of the first `k` stages of `steps` on input `y s`.
  let prefixState : ℕ → (Fin r → A) → List α → Fin (r + 1) → A := fun k c₀ s =>
    Nat.rec (pack (c₀, 0))
      (fun j st =>
        if hj : j < q then
          let (pre, tgt, c) := getStep ⟨j, hj⟩
          let st1 := pre.evalA (y s) st
          Function.update st1 tgt (st1 tgt + algebraMap (ZMod p) A c * y s)
        else st) k
  have hpasses_inv : ∀ (c₀ : Fin r → A) (s : List α) (k : ℕ) (hk : k ≤ q),
      (M.toMultiPass c₀).passes s k =
        if hlt : k < q then
          let st1 := (getStep ⟨k, hlt⟩).1.evalA (y s) (prefixState k c₀ s)
          ((unpack st1).1, ((unpack st1).2, acc.init, ⟨k, by omega⟩))
        else
          let stf := post.evalA (y s) (prefixState q c₀ s)
          ((unpack stf).1, ((unpack stf).2, acc.init, ⟨q, Nat.lt_succ_self q⟩)) := by
    intro c₀ s k
    induction k with
    | zero =>
      intro _
      simp only [MultiPass.passes_zero, CatalyticMultiPass.toMultiPass, hq_pos, ↓reduceDIte]
      have h0 := hzero_all.1 (getStep ⟨0, hq_pos⟩) (List.get_mem _ _)
      have heq0 := evalA_eq_of_inputCount_zero h0 (0 : A) (y s) (pack (c₀, 0))
      dsimp only [prefixState]
      simp only [M, applyProg0, heq0]
      rfl
    | succ k ih =>
      intro hk
      have hklt : k < q := by omega
      rw [MultiPass.passes_succ, MultiPass.pass, ih (by omega)]
      simp only [hklt, ↓reduceDIte]
      set st1 := (getStep ⟨k, hklt⟩).1.evalA (y s) (prefixState k c₀ s)
      have hf := hfold_pass k hklt st1 acc.init s
      dsimp only at hf
      change M.endPass ((M.toMultiPass (fun _ => 0)).stateFrom
          ((unpack st1).1, ((unpack st1).2, acc.init, ⟨k, by omega⟩)) s) = _
      rw [hf]
      set tgt := (getStep ⟨k, hklt⟩).2.1
      set c := (getStep ⟨k, hklt⟩).2.2
      set res := s.foldl (acc.step c) (st1 tgt, acc.init)
      set v' := Function.update st1 tgt res.1
      have hv'_tgt : v' tgt = res.1 := Function.update_self tgt res.1 st1
      have hfin : acc.finish c (v' tgt, res.2) = st1 tgt + algebraMap (ZMod p) A c * y s := by
        rw [hv'_tgt]; exact acc.spec c (st1 tgt) s
      have hupd_eq : Function.update v' tgt (acc.finish c (v' tgt, res.2)) =
          prefixState (k + 1) c₀ s := by
        rw [hfin]
        simp only [v', Function.update_idem, prefixState, hklt, ↓reduceDIte, st1, tgt, c]
      simp only [M, hklt, ↓reduceDIte, hpack_unpack]
      dsimp only [tgt, c] at hupd_eq
      rw [hupd_eq]
      by_cases hnext : k + 1 < q
      · simp only [hnext, ↓reduceDIte]
        have h0 := hzero_all.1 (getStep ⟨k + 1, hnext⟩) (List.get_mem _ _)
        have heq := evalA_eq_of_inputCount_zero h0 (0 : A) (y s) (prefixState (k + 1) c₀ s)
        simp only [applyProg0, hpack_unpack, heq]
      · simp only [hnext, ↓reduceDIte]
        have hk1q : k + 1 = q := by omega
        rw [hk1q]
        have heq : post.evalA (0 : A) (prefixState q c₀ s) =
            post.evalA (y s) (prefixState q c₀ s) :=
          evalA_eq_of_inputCount_zero hzero_all.2 (0 : A) (y s) (prefixState q c₀ s)
        simp only [applyProg0, hpack_unpack, heq]
  -- Relate `post.evalA (y s) (prefixState q c₀ s)` to `evalStages steps post (y s) (pack (c₀, 0))`.
  have htail : ∀ (c₀ : Fin r → A) (s : List α) (k : ℕ) (hk : k ≤ q),
      evalStages (steps.drop k) post (y s) (prefixState k c₀ s) =
        post.evalA (y s) (prefixState q c₀ s) := by
    intro c₀ s k hk
    have hdesc : ∀ (d : ℕ) (hd : d ≤ q),
        evalStages (steps.drop (q - d)) post (y s) (prefixState (q - d) c₀ s) =
          post.evalA (y s) (prefixState q c₀ s) := by
      intro d
      induction d with
      | zero =>
        intro _
        rw [Nat.sub_zero, List.drop_of_length_le (by omega), evalStages]
      | succ d ih =>
        intro hd
        have hlt : q - (d + 1) < q := by omega
        have hdrop : steps.drop (q - (d + 1)) =
            getStep ⟨q - (d + 1), hlt⟩ :: steps.drop (q - d) := by
          have h1 := List.cons_getElem_drop_succ (l := steps) (n := q - (d + 1)) (h := by omega)
          rw [show q - (d + 1) + 1 = q - d by omega] at h1
          exact h1.symm
        rw [hdrop, evalStages]
        have hnext : prefixState (q - d) c₀ s =
            Function.update ((getStep ⟨q - (d + 1), hlt⟩).1.evalA (y s)
              (prefixState (q - (d + 1)) c₀ s))
              (getStep ⟨q - (d + 1), hlt⟩).2.1
              (((getStep ⟨q - (d + 1), hlt⟩).1.evalA (y s)
                (prefixState (q - (d + 1)) c₀ s)) (getStep ⟨q - (d + 1), hlt⟩).2.1 +
                algebraMap (ZMod p) A (getStep ⟨q - (d + 1), hlt⟩).2.2 * y s) := by
          rw [show q - d = (q - (d + 1)) + 1 by omega]
          simp only [prefixState, hlt, ↓reduceDIte]
        rw [← hnext]
        exact ih (by omega)
    have hd := hdesc (q - k) (by omega)
    rwa [Nat.sub_sub_self hk] at hd
  have hfinal_eq : ∀ (c₀ : Fin r → A) (s : List α),
      post.evalA (y s) (prefixState q c₀ s) =
        Function.update (pack (c₀, 0)) (Fin.last r) ((y s) ^ N) := by
    intro c₀ s
    have h1 := htail c₀ s 0 (Nat.zero_le q)
    rw [List.drop_zero] at h1
    rw [← h1]
    change evalStages sp.1 sp.2 (y s) (pack (c₀, 0)) = _
    rw [evalStages_splitAtInputs, hP_clean.evalA_eq]
    simp [pack]
  -- Space bounds.
  have hp2 : 1 < 2 := by omega
  have hp_le : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog hp2 p
  have hcat_space : M.CatSpaceLE (r * d * Nat.clog 2 p) := by
    apply exists_bitString_inj_of_card_le
    rw [Fintype.card_fun, Fintype.card_fin]
    calc (Fintype.card A) ^ r
        ≤ (p ^ d) ^ r := Nat.pow_le_pow_left hcardA r
      _ = p ^ (r * d) := by rw [← pow_mul, mul_comm]
      _ ≤ (2 ^ Nat.clog 2 p) ^ (r * d) := Nat.pow_le_pow_left hp_le (r * d)
      _ = 2 ^ (r * d * Nat.clog 2 p) := by rw [← pow_mul, mul_comm]
  have hreg_space : M.RegSpaceLE (d * Nat.clog 2 p + sBits + Nat.clog 2 (q + 1)) := by
    obtain ⟨eA, heA⟩ : ∃ enc : A → BitString (d * Nat.clog 2 p), Function.Injective enc := by
      apply exists_bitString_inj_of_card_le
      calc Fintype.card A
          ≤ p ^ d := hcardA
        _ ≤ (2 ^ Nat.clog 2 p) ^ d := Nat.pow_le_pow_left hp_le d
        _ = 2 ^ (d * Nat.clog 2 p) := by rw [← pow_mul, mul_comm]
    obtain ⟨es, hes⟩ := acc.space
    obtain ⟨ek, hek⟩ : ∃ enc : Fin (q + 1) → BitString (Nat.clog 2 (q + 1)),
        Function.Injective enc := by
      apply exists_bitString_inj_of_card_le
      rw [Fintype.card_fin]
      exact Nat.le_pow_clog hp2 (q + 1)
    refine ⟨fun x => Fin.append (Fin.append (eA x.1) (es x.2.1)) (ek x.2.2),
      fun x y hxy => ?_⟩
    have h12 : Fin.append (eA x.1) (es x.2.1) = Fin.append (eA y.1) (es y.2.1) := by
      funext i
      have hi := congr_fun hxy (Fin.castAdd (Nat.clog 2 (q + 1)) i)
      simpa [Fin.append_left] using hi
    have h3 : ek x.2.2 = ek y.2.2 := by
      funext j
      have hj := congr_fun hxy (Fin.natAdd (d * Nat.clog 2 p + sBits) j)
      simpa [Fin.append_right] using hj
    have h1 : eA x.1 = eA y.1 := by
      funext i
      have hi := congr_fun h12 (Fin.castAdd sBits i)
      simpa [Fin.append_left] using hi
    have h2 : es x.2.1 = es y.2.1 := by
      funext j
      have hj := congr_fun h12 (Fin.natAdd (d * Nat.clog 2 p) j)
      simpa [Fin.append_right] using hj
    exact Prod.ext (heA h1) (Prod.ext (hes h2) (hek h3))
  refine ⟨q, Fin r → A, A × σ_acc × Fin (q + 1), M, hq_real', ?_, ?_, hcat_space, hreg_space⟩
  · intro c₀ s
    change ((M.toMultiPass c₀).passes s q).1 = c₀
    rw [hpasses_inv c₀ s q le_rfl]
    simp only [lt_irrefl, ↓reduceDIte, hfinal_eq]
    funext j
    simp [unpack, pack]
  · intro c₀ s
    change M.output ((M.toMultiPass c₀).passes s q) = (y s) ^ N
    rw [hpasses_inv c₀ s q le_rfl]
    simp only [lt_irrefl, ↓reduceDIte, hfinal_eq, M, unpack, Function.update_self]

/-! ### Corollary 5.1.1: Exact frequency moments in catalytic streaming -/

/-- Sum of `D`-th powers of nonnegative integers is at most the `D`-th power of their sum
(for `D ≥ 1`). -/
private theorem sum_pow_le_pow_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) {D : ℕ} (hD : 1 ≤ D) :
    ∑ i ∈ s, f i ^ D ≤ (∑ i ∈ s, f i) ^ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.zero_pow (by omega : 0 < D)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : ∀ u v : ℕ, u ^ D + v ^ D ≤ (u + v) ^ D := by
      intro u v
      cases D with
      | zero => omega
      | succ k =>
        have h1 : u ^ (k + 1) ≤ u * (u + v) ^ k := by
          rw [pow_succ']
          exact Nat.mul_le_mul_left u (Nat.pow_le_pow_left (Nat.le_add_right u v) k)
        have h2 : v ^ (k + 1) ≤ v * (u + v) ^ k := by
          rw [pow_succ']
          exact Nat.mul_le_mul_left v (Nat.pow_le_pow_left (Nat.le_add_left v u) k)
        have h3 : (u + v) ^ (k + 1) = u * (u + v) ^ k + v * (u + v) ^ k := by ring
        omega
    exact le_trans (Nat.add_le_add_left ih _) (hadd (f a) (∑ i ∈ s, f i))

/-- Frequency moment bound: `F_D(s) ≤ s.length ^ D` for `D ≥ 1`. -/
private theorem freqMoment_le_length_pow {α : Type*} [DecidableEq α] {D : ℕ} (hD : 1 ≤ D)
    (s : List α) : freqMoment D s ≤ s.length ^ D := by
  rw [freqMoment]
  calc ∑ a ∈ s.toFinset, s.count a ^ D
      ≤ (∑ a ∈ s.toFinset, s.count a) ^ D := sum_pow_le_pow_sum s.toFinset (fun a => s.count a) hD
    _ = s.length ^ D := by
      congr 1
      have hlen : ∑ a ∈ s.toFinset, s.count a = s.length := by
        induction s with
        | nil => simp
        | cons x tl ih =>
          by_cases hx : x ∈ tl
          · have htf : (x :: tl).toFinset = tl.toFinset := by
              ext y; simp only [List.mem_toFinset, List.mem_cons]
              exact ⟨fun h => h.elim (fun hyx => hyx ▸ hx) id, Or.inr⟩
            rw [htf, List.length_cons, ← ih]
            have hmem : x ∈ tl.toFinset := List.mem_toFinset.mpr hx
            rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
            rw [List.count_cons_self]
            have hrest : ∑ y ∈ tl.toFinset.erase x, (x :: tl).count y =
                ∑ y ∈ tl.toFinset.erase x, tl.count y :=
              Finset.sum_congr rfl fun y hy =>
                List.count_cons_of_ne (Finset.ne_of_mem_erase hy).symm
            rw [hrest]; omega
          · have hmem : x ∉ tl.toFinset := by simpa using hx
            rw [List.toFinset_cons, Finset.sum_insert hmem, List.count_cons_self,
              List.count_eq_zero.mpr hx, List.length_cons, ← ih]
            have hrest : ∑ y ∈ tl.toFinset, (x :: tl).count y =
                ∑ y ∈ tl.toFinset, tl.count y :=
              Finset.sum_congr rfl fun y hy =>
                List.count_cons_of_ne (fun h : x = y => hmem (h ▸ hy))
            rw [hrest]; omega
      exact hlen

/-- Evaluating a single passive instruction on `(cat, O_sum)` tracks `(cat, ∑ i, O i)` without
storing the `n`-vector `O`. -/
private noncomputable def evalInstrSum {p r n : ℕ} (instr : RegInstr (ZMod p) (r + 1))
    (st : (Fin r → Fin n → ZMod p) × ZMod p) : (Fin r → Fin n → ZMod p) × ZMod p :=
  match instr with
  | RegInstr.basic i q _ =>
    let val : Fin n → ZMod p := MvPolynomial.aeval (Fin.snoc st.1 0) q
    if hlt : i.1 < r then
      (Function.update st.1 ⟨i.1, hlt⟩ (st.1 ⟨i.1, hlt⟩ + val), st.2)
    else
      (st.1, st.2 + ∑ t : Fin n, val t)
  | RegInstr.input _ _ => st

private noncomputable def evalProgSum {p r n : ℕ} (P : RegProg (ZMod p) (r + 1))
    (st : (Fin r → Fin n → ZMod p) × ZMod p) : (Fin r → Fin n → ZMod p) × ZMod p :=
  P.foldl (fun s instr => evalInstrSum instr s) st

private theorem evalProgSum_spec {p r n : ℕ} (P : RegProg (ZMod p) (r + 1))
    (h0 : P.inputCount = 0) (hp : P.IsPassive (Fin.last r))
    (x : Fin n → ZMod p) (st : Fin (r + 1) → Fin n → ZMod p) :
    let res := evalProgSum P (fun j => st (Fin.castSucc j), ∑ t : Fin n, st (Fin.last r) t)
    res.1 = (fun j => P.evalA x st (Fin.castSucc j)) ∧
      res.2 = ∑ t : Fin n, P.evalA x st (Fin.last r) t := by
  induction P generalizing st with
  | nil => simp [evalProgSum]
  | cons instr rest ih =>
    cases instr with
    | input i c =>
      simp only [RegProg.inputCount_cons, RegInstr.isInput_input, ↓reduceIte] at h0
      omega
    | basic i q h =>
      simp only [RegProg.inputCount_cons, RegInstr.isInput_basic, Bool.false_eq_true,
        ↓reduceIte, zero_add] at h0
      have hi_pass : (RegInstr.basic i q h).IsPassive (Fin.last r) := hp _ (List.mem_cons_self ..)
      have hrest_pass : RegProg.IsPassive (Fin.last r) rest :=
        fun j hj => hp j (List.mem_cons_of_mem _ hj)
      rw [RegInstr.isPassive_basic] at hi_pass
      have haev : MvPolynomial.aeval (Fin.snoc (fun j => st (Fin.castSucc j)) (0 : Fin n →
        ZMod p)) q =
          MvPolynomial.aeval st q := by
        apply RegInstr.aeval_eq_of_eq_on_vars_aux q
        intro k hk
        refine Fin.lastCases (motive := fun k =>
            k ∈ q.vars →
              Fin.snoc (α := fun _ => Fin n → ZMod p)
                (fun j => st (Fin.castSucc j)) 0 k = st k) ?_ ?_ k hk
        · intro hlast; exact absurd hlast hi_pass
        · intro j _; exact Fin.snoc_castSucc _ _ j
      simp only [evalProgSum, List.foldl_cons, RegProg.evalA_cons, RegInstr.evalA_basic] at ih ⊢
      have hstep : evalInstrSum (RegInstr.basic i q h)
            (fun j => st (Fin.castSucc j), ∑ t : Fin n, st (Fin.last r) t) =
          (fun j => Function.update st i (st i + MvPolynomial.aeval st q) (Fin.castSucc j),
            ∑ t : Fin n, Function.update st i (st i + MvPolynomial.aeval st q) (Fin.last r) t) := by
        simp only [evalInstrSum, haev]
        by_cases hlt : i.1 < r
        · simp only [hlt, ↓reduceDIte]
          have hne : i ≠ Fin.last r := by intro heq; rw [heq] at hlt; simp at hlt
          refine Prod.ext ?_ ?_
          · funext j
            by_cases hji : j = ⟨i.1, hlt⟩
            · subst hji
              have : (Fin.castSucc ⟨i.1, hlt⟩ : Fin (r + 1)) = i := Fin.ext rfl
              simp [this]
            · have hne' : Fin.castSucc j ≠ i := by
                intro heq; apply hji
                exact Fin.ext (show j.1 = i.1 from congrArg Fin.val heq)
              simp [Function.update_of_ne hji, Function.update_of_ne hne']
          · simp [Function.update_of_ne hne.symm]
        · simp only [hlt, ↓reduceDIte]
          have hi_last : i = Fin.last r := Fin.ext (by simp only [Fin.val_last]; omega)
          subst hi_last
          refine Prod.ext ?_ ?_
          · funext j; simp
          · simp [Finset.sum_add_distrib]
      rw [hstep]
      exact ih h0 hrest_pass (Function.update st i (st i + MvPolynomial.aeval st q))

/-- Helper for Corollary 5.1.1 with an explicit `[Fact p.Prime]` instance (avoids `letI`). -/
private theorem catalytic_frequency_moments_of_prime {p r D n m : ℕ} [Fact p.Prime]
    (hD : 1 ≤ D) (hr : 3 ≤ r)
    (hp_alg : max (2 * r - 1) (Nat.log (2 * r - 1) D + 1) < p)
    (hp_mom : m ^ D < p) :
    ∃ (q : ℕ) (σ_c σ_r : Type) (M : CatalyticMultiPass σ_c σ_r (Fin n) ℕ),
      (q : ℝ) ≤ 4 * ((2 * r - 1 : ℕ) : ℝ) *
        (D : ℝ) ^ (Real.log 4 / Real.log ((2 * r - 1 : ℕ) : ℝ)) ∧
      M.IsCatalyticallyClean q ∧
      (∀ (c₀ : σ_c) (s : List (Fin n)), s.length ≤ m → M.run q c₀ s = freqMoment D s) ∧
      M.CatSpaceLE (r * n * Nat.clog 2 p) ∧
      M.RegSpaceLE (Nat.clog 2 p + Nat.clog 2 (q + 1)) := by
  have hchar : ringChar (ZMod p) = 0 ∨
      max (2 * r - 1) (Nat.log (2 * r - 1) D + 1) < ringChar (ZMod p) :=
    Or.inr (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨q_bound, hq_real, o0, P0, hP0_pass, hP0_cnt, hP0_clean⟩ :=
    four_call_sequential_powering_poly (K := ZMod p) (by omega : 2 ≤ r) hD hchar
  let sw : Fin (r + 1) ≃ Fin (r + 1) := Equiv.swap o0 (Fin.last r)
  let P : RegProg (ZMod p) (r + 1) := P0.reindex sw sw.injective
  have hP_pass : P.IsPassive (Fin.last r) := by
    intro instr hi
    rcases RegProg.mem_reindex.mp hi with ⟨i₀, hi₀, rfl⟩
    exact RegInstr.isPassive_reindex sw sw.injective (fun j hj => by
      have : sw j = sw o0 := by simpa [sw] using hj
      exact sw.injective this) (hP0_pass i₀ hi₀)
  have hP_clean : P.CleanlyComputesPoly (Fin.last r) (Polynomial.X ^ D) := by
    rw [RegProg.cleanlyComputesPoly_iff, RegProg.evalPoly_def]
    have h := RegProg.evalA_reindex_clean sw sw.injective hP0_clean
      (MvPolynomial.C Polynomial.X : MvPolynomial (Fin (r + 1)) (Polynomial (ZMod p)))
      (fun i => MvPolynomial.X i)
    simp only [sw, Equiv.swap_apply_left, map_pow, Polynomial.aeval_X] at h
    rw [h]
    simp [map_pow]
  have hP_cnt_le : P.inputCount ≤ q_bound := by
    simpa [P, RegProg.inputCount_reindex] using hP0_cnt
  let q := P.inputCount
  have hq_pos : 0 < q := inputCount_pos_of_clean_pow hD hP_clean
  have hq_real' : (q : ℝ) ≤ 4 * ((2 * r - 1 : ℕ) : ℝ) *
      (D : ℝ) ^ (Real.log 4 / Real.log ((2 * r - 1 : ℕ) : ℝ)) :=
    le_trans (Nat.cast_le.mpr hP_cnt_le) hq_real
  let sp := splitAtInputs P
  let steps := sp.1
  let post := sp.2
  have hlen : steps.length = q := splitAtInputs_length P
  have hzero_all := splitAtInputs_inputCount_zero P
  have hpass_all := splitAtInputs_isPassive hP_pass
  let getStep : Fin q → RegProg (ZMod p) (r + 1) × Fin (r + 1) × ZMod p :=
    fun k => steps.get (k.cast hlen.symm)
  -- Frequency vector `f(s) : Fin n → ZMod p`.
  let freqVec : List (Fin n) → (Fin n → ZMod p) := fun s t => (s.count t : ZMod p)
  -- Catalytic multi-pass algorithm keeping only `O_sum : ZMod p` + pass index `Fin (q + 1)` in
  -- regular memory!
  let M : CatalyticMultiPass (Fin r → Fin n → ZMod p) (ZMod p × Fin (q + 1)) (Fin n) ℕ :=
    { prep := fun c₀ =>
        let st0 := evalProgSum (getStep ⟨0, hq_pos⟩).1 (c₀, 0)
        (st0.1, (st0.2, ⟨0, Nat.succ_pos q⟩))
      update := fun state a =>
        let (cat, oSum, idx) := state
        if hlt : idx.1 < q then
          let (_, tgt, c) := getStep ⟨idx.1, hlt⟩
          if ht : tgt.1 < r then
            let j : Fin r := ⟨tgt.1, ht⟩
            let row' := Function.update (cat j) a (cat j a + c)
            (Function.update cat j row', oSum, idx)
          else
            (cat, oSum + c, idx)
        else
          state
      endPass := fun state =>
        let (cat, oSum, idx) := state
        if hlt : idx.1 < q then
          if hnext : idx.1 + 1 < q then
            let st' := evalProgSum (getStep ⟨idx.1 + 1, hnext⟩).1 (cat, oSum)
            (st'.1, (st'.2, ⟨idx.1 + 1, Nat.lt_succ_of_lt hnext⟩))
          else
            let st' := evalProgSum post (cat, oSum)
            (st'.1, (st'.2, ⟨q, Nat.lt_succ_self q⟩))
        else
          state
      output := fun state => state.2.1.val }
  -- Folding `M.update` over `s` adds `c • freqVec s` to `tgt` (or `∑ t, (c • freqVec s) t` to
  -- `oSum` when `tgt = Fin.last r`).
  have hfold : ∀ (k : ℕ) (hk : k < q) (cat : Fin r → Fin n → ZMod p) (oSum : ZMod p)
      (s : List (Fin n)),
      let (_, tgt, c) := getStep ⟨k, hk⟩
      (M.toMultiPass (fun _ _ => 0)).stateFrom (cat, (oSum, ⟨k, by omega⟩)) s =
        if ht : tgt.1 < r then
          (Function.update cat ⟨tgt.1, ht⟩ (cat ⟨tgt.1, ht⟩ + c • freqVec s),
            (oSum, ⟨k, by omega⟩))
        else
          (cat, (oSum + ∑ t : Fin n, (c • freqVec s) t, ⟨k, by omega⟩)) := by
    intro k hk cat oSum s
    induction s generalizing cat oSum with
    | nil =>
      simp only [Algorithm.stateFrom, List.foldl_nil]
      split_ifs with ht
      · have hf0 : freqVec [] = 0 := by funext t; simp [freqVec]
        simp [hf0]
      · have hf0 : freqVec [] = 0 := by funext t; simp [freqVec]
        simp [hf0]
    | cons a s ih =>
      simp only [Algorithm.stateFrom, List.foldl_cons] at ih ⊢
      set tgt := (getStep ⟨k, hk⟩).2.1
      set c := (getStep ⟨k, hk⟩).2.2
      by_cases ht : tgt.1 < r
      · have hupd : M.update (cat, (oSum, ⟨k, by omega⟩)) a =
            (Function.update cat ⟨tgt.1, ht⟩
              (Function.update (cat ⟨tgt.1, ht⟩) a (cat ⟨tgt.1, ht⟩ a + c)),
              (oSum, ⟨k, by omega⟩)) := by
          simp only [M, hk, ht, ↓reduceDIte, tgt, c]
        change List.foldl (M.toMultiPass (fun _ _ => 0)).update
            (M.update (cat, (oSum, ⟨k, by omega⟩)) a) s = _
        rw [hupd, ih]
        simp only [ht, ↓reduceDIte, Function.update_self, Function.update_idem]
        refine Prod.ext ?_ rfl
        refine congrArg (Function.update cat ⟨tgt.1, ht⟩) ?_
        funext t
        by_cases hta : t = a
        · subst hta
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self, freqVec,
            List.count_cons_self, Nat.cast_add, Nat.cast_one]
          ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_of_ne hta,
            freqVec, List.count_cons_of_ne (Ne.symm hta)]
      · have hupd : M.update (cat, (oSum, ⟨k, by omega⟩)) a =
            (cat, (oSum + c, ⟨k, by omega⟩)) := by
          simp only [M, hk, ht, ↓reduceDIte, tgt, c]
        change List.foldl (M.toMultiPass (fun _ _ => 0)).update
            (M.update (cat, (oSum, ⟨k, by omega⟩)) a) s = _
        rw [hupd, ih]
        simp only [ht, ↓reduceDIte]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        have hsum_cons : ∑ t : Fin n, (c • freqVec (a :: s)) t =
            c + ∑ t : Fin n, (c • freqVec s) t := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          have h1 : (c • freqVec (a :: s)) a = c + (c • freqVec s) a := by
            simp only [Pi.smul_apply, smul_eq_mul, freqVec, List.count_cons_self, Nat.cast_add,
              Nat.cast_one]
            ring
          have h2 : ∑ t ∈ Finset.univ.erase a, (c • freqVec (a :: s)) t =
              ∑ t ∈ Finset.univ.erase a, (c • freqVec s) t :=
            Finset.sum_congr rfl fun t ht => by
              simp only [Pi.smul_apply, smul_eq_mul, freqVec,
                List.count_cons_of_ne (Finset.ne_of_mem_erase ht).symm]
          rw [h1, h2]; ring
        rw [hsum_cons]; ring
  -- Track full vector state `prefixVec k c₀ s : Fin (r + 1) → Fin n → ZMod p`.
  let prefixVec : ℕ → (Fin r → Fin n → ZMod p) → List (Fin n) →
      (Fin (r + 1) → Fin n → ZMod p) := fun k c₀ s =>
    Nat.rec (Fin.snoc c₀ 0)
      (fun j st =>
        if hj : j < q then
          let (pre, tgt, c) := getStep ⟨j, hj⟩
          let st1 := pre.evalA (freqVec s) st
          Function.update st1 tgt (st1 tgt + algebraMap (ZMod p) (Fin n → ZMod p) c * freqVec s)
        else st) k
  have hpasses_inv : ∀ (c₀ : Fin r → Fin n → ZMod p) (s : List (Fin n)) (k : ℕ) (hk : k ≤ q),
      (M.toMultiPass c₀).passes s k =
        if hlt : k < q then
          let st1 := (getStep ⟨k, hlt⟩).1.evalA (freqVec s) (prefixVec k c₀ s)
          (fun j => st1 (Fin.castSucc j),
            (∑ t : Fin n, st1 (Fin.last r) t, ⟨k, by omega⟩))
        else
          let stf := post.evalA (freqVec s) (prefixVec q c₀ s)
          (fun j => stf (Fin.castSucc j),
            (∑ t : Fin n, stf (Fin.last r) t, ⟨q, Nat.lt_succ_self q⟩)) := by
    intro c₀ s k
    induction k with
    | zero =>
      intro _
      simp only [MultiPass.passes_zero, CatalyticMultiPass.toMultiPass, hq_pos, ↓reduceDIte]
      have hspec := evalProgSum_spec (getStep ⟨0, hq_pos⟩).1
        (hzero_all.1 _ (List.get_mem _ _)) (hpass_all.1 _ (List.get_mem _ _))
        (freqVec s) (Fin.snoc c₀ 0)
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply, Finset.sum_const_zero] at hspec
      simp only [M, prefixVec]
      exact Prod.ext hspec.1 (Prod.ext hspec.2 rfl)
    | succ k ih =>
      intro hk
      have hklt : k < q := by omega
      rw [MultiPass.passes_succ, MultiPass.pass, ih (by omega)]
      simp only [hklt, ↓reduceDIte]
      set st1 := (getStep ⟨k, hklt⟩).1.evalA (freqVec s) (prefixVec k c₀ s)
      set tgt := (getStep ⟨k, hklt⟩).2.1
      set c := (getStep ⟨k, hklt⟩).2.2
      have hf := hfold k hklt (fun j => st1 (Fin.castSucc j)) (∑ t : Fin n, st1 (Fin.last r) t) s
      dsimp only at hf
      change M.endPass ((M.toMultiPass (fun _ _ => 0)).stateFrom
          (fun j => st1 (Fin.castSucc j),
            (∑ t : Fin n, st1 (Fin.last r) t, ⟨k, by omega⟩)) s) = _
      rw [hf]
      have hstate_eq : (if ht : tgt.1 < r then
            (Function.update (fun j => st1 (Fin.castSucc j)) ⟨tgt.1, ht⟩
              (st1 (Fin.castSucc ⟨tgt.1, ht⟩) + c • freqVec s),
              ∑ t : Fin n, st1 (Fin.last r) t)
          else
            (fun j => st1 (Fin.castSucc j),
              (∑ t : Fin n, st1 (Fin.last r) t) + ∑ t : Fin n, (c • freqVec s) t)) =
          (fun j => prefixVec (k + 1) c₀ s (Fin.castSucc j),
            ∑ t : Fin n, prefixVec (k + 1) c₀ s (Fin.last r) t) := by
        have hsmul_alg : algebraMap (ZMod p) (Fin n → ZMod p) c * freqVec s = c • freqVec s := by
          funext t; simp [Algebra.algebraMap_eq_smul_one]
        by_cases ht : tgt.1 < r
        · simp only [ht, ↓reduceDIte, prefixVec, hklt, st1, tgt, c, hsmul_alg]
          have hne : (getStep ⟨k, hklt⟩).2.1 ≠ Fin.last r := by
            intro h; dsimp only [tgt] at ht; rw [h] at ht; simp at ht
          refine Prod.ext ?_ ?_
          · funext j
            by_cases hjt : j = ⟨tgt.1, ht⟩
            · subst hjt
              have : (Fin.castSucc ⟨tgt.1, ht⟩ : Fin (r + 1)) = (getStep ⟨k, hklt⟩).2.1 :=
                Fin.ext rfl
              dsimp only [tgt] at this ⊢
              simp [this]
            · have hne' : Fin.castSucc j ≠ (getStep ⟨k, hklt⟩).2.1 := by
                intro h; apply hjt; exact Fin.ext (show j.1 = tgt.1 from congrArg Fin.val h)
              dsimp only [tgt] at hjt
              dsimp only
              rw [Function.update_of_ne hjt, Function.update_of_ne hne']
          · dsimp only
            rw [Function.update_of_ne hne.symm]
        · simp only [ht, ↓reduceDIte, prefixVec, hklt, st1, tgt, c, hsmul_alg]
          have hlast : (getStep ⟨k, hklt⟩).2.1 = Fin.last r :=
            Fin.ext (by simp only [Fin.val_last]; dsimp only [tgt] at ht; omega)
          rw [hlast]
          refine Prod.ext ?_ ?_
          · funext j; simp
          · simp [Finset.sum_add_distrib]
      dsimp only [tgt, c] at hstate_eq
      by_cases hnext : k + 1 < q
      · simp only [hnext, ↓reduceDIte]
        have hspec := evalProgSum_spec (getStep ⟨k + 1, hnext⟩).1
          (hzero_all.1 _ (List.get_mem _ _)) (hpass_all.1 _ (List.get_mem _ _))
          (freqVec s) (prefixVec (k + 1) c₀ s)
        by_cases ht : (getStep ⟨k, hklt⟩).2.1.1 < r
        · simp only [ht, ↓reduceDIte] at hstate_eq ⊢
          have hend : M.endPass
              (Function.update (fun j => st1 (Fin.castSucc j)) ⟨(getStep ⟨k, hklt⟩).2.1.1, ht⟩
                (st1 (Fin.castSucc ⟨(getStep ⟨k, hklt⟩).2.1.1, ht⟩) +
                  (getStep ⟨k, hklt⟩).2.2 • freqVec s),
                ∑ t : Fin n, st1 (Fin.last r) t, ⟨k, Nat.lt_succ_of_lt hklt⟩) =
              let st' := evalProgSum (getStep ⟨k + 1, hnext⟩).1
                (Function.update (fun j => st1 (Fin.castSucc j)) ⟨(getStep ⟨k, hklt⟩).2.1.1, ht⟩
                  (st1 (Fin.castSucc ⟨(getStep ⟨k, hklt⟩).2.1.1, ht⟩) +
                    (getStep ⟨k, hklt⟩).2.2 • freqVec s),
                  ∑ t : Fin n, st1 (Fin.last r) t)
              (st'.1, (st'.2, ⟨k + 1, Nat.lt_succ_of_lt hnext⟩)) := by
            simp only [M, hklt, hnext, ↓reduceDIte]
          rw [hend, hstate_eq]
          exact Prod.ext hspec.1 (Prod.ext hspec.2 rfl)
        · simp only [ht, ↓reduceDIte] at hstate_eq ⊢
          have hend : M.endPass
              (fun j => st1 (Fin.castSucc j),
                (∑ t : Fin n, st1 (Fin.last r) t) +
                  ∑ t : Fin n, ((getStep ⟨k, hklt⟩).2.2 • freqVec s) t,
                ⟨k, Nat.lt_succ_of_lt hklt⟩) =
              let st' := evalProgSum (getStep ⟨k + 1, hnext⟩).1
                (fun j => st1 (Fin.castSucc j),
                  (∑ t : Fin n, st1 (Fin.last r) t) +
                    ∑ t : Fin n, ((getStep ⟨k, hklt⟩).2.2 • freqVec s) t)
              (st'.1, (st'.2, ⟨k + 1, Nat.lt_succ_of_lt hnext⟩)) := by
            simp only [M, hklt, hnext, ↓reduceDIte]
          rw [hend, hstate_eq]
          exact Prod.ext hspec.1 (Prod.ext hspec.2 rfl)
      · simp only [hnext, ↓reduceDIte]
        have hk1q : k + 1 = q := by omega
        have hspec := evalProgSum_spec post hzero_all.2 hpass_all.2
          (freqVec s) (prefixVec q c₀ s)
        rw [hk1q] at hstate_eq
        by_cases ht : (getStep ⟨k, hklt⟩).2.1.1 < r
        · simp only [ht, ↓reduceDIte] at hstate_eq ⊢
          have hend : M.endPass
              (Function.update (fun j => st1 (Fin.castSucc j)) ⟨(getStep ⟨k, hklt⟩).2.1.1, ht⟩
                (st1 (Fin.castSucc ⟨(getStep ⟨k, hklt⟩).2.1.1, ht⟩) +
                  (getStep ⟨k, hklt⟩).2.2 • freqVec s),
                ∑ t : Fin n, st1 (Fin.last r) t, ⟨k, Nat.lt_succ_of_lt hklt⟩) =
              let st' := evalProgSum post
                (Function.update (fun j => st1 (Fin.castSucc j)) ⟨(getStep ⟨k, hklt⟩).2.1.1, ht⟩
                  (st1 (Fin.castSucc ⟨(getStep ⟨k, hklt⟩).2.1.1, ht⟩) +
                    (getStep ⟨k, hklt⟩).2.2 • freqVec s),
                  ∑ t : Fin n, st1 (Fin.last r) t)
              (st'.1, (st'.2, ⟨q, Nat.lt_succ_self q⟩)) := by
            simp only [M, hklt, hnext, ↓reduceDIte]
          rw [hend, hstate_eq]
          exact Prod.ext hspec.1 (Prod.ext hspec.2 rfl)
        · simp only [ht, ↓reduceDIte] at hstate_eq ⊢
          have hend : M.endPass
              (fun j => st1 (Fin.castSucc j),
                (∑ t : Fin n, st1 (Fin.last r) t) +
                  ∑ t : Fin n, ((getStep ⟨k, hklt⟩).2.2 • freqVec s) t,
                ⟨k, Nat.lt_succ_of_lt hklt⟩) =
              let st' := evalProgSum post
                (fun j => st1 (Fin.castSucc j),
                  (∑ t : Fin n, st1 (Fin.last r) t) +
                    ∑ t : Fin n, ((getStep ⟨k, hklt⟩).2.2 • freqVec s) t)
              (st'.1, (st'.2, ⟨q, Nat.lt_succ_self q⟩)) := by
            simp only [M, hklt, hnext, ↓reduceDIte]
          rw [hend, hstate_eq]
          exact Prod.ext hspec.1 (Prod.ext hspec.2 rfl)
  have htail : ∀ (c₀ : Fin r → Fin n → ZMod p) (s : List (Fin n)),
      post.evalA (freqVec s) (prefixVec q c₀ s) =
        Function.update (Fin.snoc c₀ 0) (Fin.last r) ((freqVec s) ^ D) := by
    intro c₀ s
    have hdesc : ∀ (d : ℕ) (hd : d ≤ q),
        evalStages (steps.drop (q - d)) post (freqVec s) (prefixVec (q - d) c₀ s) =
          post.evalA (freqVec s) (prefixVec q c₀ s) := by
      intro d
      induction d with
      | zero => intro _; rw [Nat.sub_zero, List.drop_of_length_le (by omega), evalStages]
      | succ d ih =>
        intro hd
        have hlt : q - (d + 1) < q := by omega
        have hdrop : steps.drop (q - (d + 1)) =
            getStep ⟨q - (d + 1), hlt⟩ :: steps.drop (q - d) := by
          have h1 := List.cons_getElem_drop_succ (l := steps) (n := q - (d + 1)) (h := by omega)
          rw [show q - (d + 1) + 1 = q - d by omega] at h1
          exact h1.symm
        rw [hdrop, evalStages]
        have hnext : prefixVec (q - d) c₀ s =
            Function.update ((getStep ⟨q - (d + 1), hlt⟩).1.evalA (freqVec s)
              (prefixVec (q - (d + 1)) c₀ s))
              (getStep ⟨q - (d + 1), hlt⟩).2.1
              (((getStep ⟨q - (d + 1), hlt⟩).1.evalA (freqVec s)
                (prefixVec (q - (d + 1)) c₀ s)) (getStep ⟨q - (d + 1), hlt⟩).2.1 +
                algebraMap (ZMod p) (Fin n → ZMod p) (getStep ⟨q - (d + 1), hlt⟩).2.2 *
                  freqVec s) := by
          rw [show q - d = (q - (d + 1)) + 1 by omega]
          simp only [prefixVec, hlt, ↓reduceDIte]
        rw [← hnext]
        exact ih (by omega)
    have h0 := hdesc q le_rfl
    rw [Nat.sub_self, List.drop_zero] at h0
    rw [← h0]
    change evalStages sp.1 sp.2 (freqVec s) (Fin.snoc c₀ 0) = _
    rw [evalStages_splitAtInputs, hP_clean.evalA_eq]
    simp
  have hp2 : 1 < 2 := by omega
  have hp_le : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog hp2 p
  have hcat_space : M.CatSpaceLE (r * n * Nat.clog 2 p) := by
    apply exists_bitString_inj_of_card_le
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    calc (p ^ n) ^ r
        = p ^ (r * n) := by rw [← pow_mul, mul_comm]
      _ ≤ (2 ^ Nat.clog 2 p) ^ (r * n) := Nat.pow_le_pow_left hp_le (r * n)
      _ = 2 ^ (r * n * Nat.clog 2 p) := by rw [← pow_mul, mul_comm]
  have hreg_space : M.RegSpaceLE (Nat.clog 2 p + Nat.clog 2 (q + 1)) := by
    apply exists_bitString_inj_of_card_le
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin, pow_add]
    exact Nat.mul_le_mul hp_le (Nat.le_pow_clog hp2 (q + 1))
  refine ⟨q, Fin r → Fin n → ZMod p, ZMod p × Fin (q + 1), M, hq_real', ?_, ?_,
    hcat_space, hreg_space⟩
  · intro c₀ s
    change ((M.toMultiPass c₀).passes s q).1 = c₀
    rw [hpasses_inv c₀ s q le_rfl]
    simp only [lt_irrefl, ↓reduceDIte, htail]
    funext j
    simp
  · intro c₀ s hs
    change M.output ((M.toMultiPass c₀).passes s q) = freqMoment D s
    rw [hpasses_inv c₀ s q le_rfl]
    simp only [lt_irrefl, ↓reduceDIte, htail, M, Function.update_self]
    have hsum_eq : ∑ t : Fin n, ((freqVec s) ^ D) t = (freqMoment D s : ZMod p) := by
      have hfm := freqMoment_eq_sum_of_subset (by omega : D ≠ 0)
        (Finset.subset_univ s.toFinset)
      rw [hfm, Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [freqVec]
    rw [hsum_eq]
    have hlt_p : freqMoment D s < p :=
      lt_of_le_of_lt (le_trans (freqMoment_le_length_pow hD s) (Nat.pow_le_pow_left hs D)) hp_mom
    exact ZMod.val_natCast_of_lt hlt_p

/-- **Corollary 5.1.1** (`cor:catalytic-frequency-moments` of `arXiv:2609.18692`):
For every `D ≥ 1`, `r ≥ 3`, universe size `n`, and stream-length bound `m ≥ 1`, there exists a
prime `p` with `m ^ D < p ≤ 2 * max (max (2 * r - 1) (Nat.log (2 * r - 1) D + 1)) (m ^ D)` and a
catalytically clean multi-pass streaming algorithm computing the exact `D`-th frequency moment
`Cslib.Streaming.freqMoment D s` over every stream `s : List (Fin n)` of length `≤ m` using:
* `q ≤ 4 * (2 * r - 1) * D ^ (log 4 / log (2 * r - 1))` passes;
* `r * n * Nat.clog 2 p` bits of catalytic memory (`O_r(n * D * log(m + 1))`);
* `Nat.clog 2 p + Nat.clog 2 (q + 1)` bits of regular memory (`O_r(D * log(m + 1) + log D)`). -/
theorem catalytic_frequency_moments {D r n m : ℕ} (hD : 1 ≤ D) (hr : 3 ≤ r) :
    ∃ (p q : ℕ) (σ_c σ_r : Type) (M : CatalyticMultiPass σ_c σ_r (Fin n) ℕ),
      Nat.Prime p ∧
      p ≤ 2 * max (max (2 * r - 1) (Nat.log (2 * r - 1) D + 1)) (m ^ D) ∧
      (q : ℝ) ≤ 4 * ((2 * r - 1 : ℕ) : ℝ) *
        (D : ℝ) ^ (Real.log 4 / Real.log ((2 * r - 1 : ℕ) : ℝ)) ∧
      M.IsCatalyticallyClean q ∧
      (∀ (c₀ : σ_c) (s : List (Fin n)), s.length ≤ m → M.run q c₀ s = freqMoment D s) ∧
      M.CatSpaceLE (r * n * Nat.clog 2 p) ∧
      M.RegSpaceLE (Nat.clog 2 p + Nat.clog 2 (q + 1)) := by
  let B := max (max (2 * r - 1) (Nat.log (2 * r - 1) D + 1)) (m ^ D)
  have hBpos : B ≠ 0 := by
    have : 2 * r - 1 ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
    omega
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul B hBpos
  have hp_alg : max (2 * r - 1) (Nat.log (2 * r - 1) D + 1) < p :=
    lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hp_mom : m ^ D < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  obtain ⟨q, σ_c, σ_r, M, hq, hclean, hrun, hcat, hreg⟩ :=
    @catalytic_frequency_moments_of_prime p r D n m ⟨hp_prime⟩ hD hr hp_alg hp_mom
  exact ⟨p, q, σ_c, σ_r, M, hp_prime, hp_le, hq, hclean, hrun, hcat, hreg⟩

end Papers.arxiv_2609_18692
