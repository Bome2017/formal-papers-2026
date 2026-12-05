module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.WitnessingBBProtocol
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Constructible
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LogClock
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.TimePolylog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations for Krajíček--Oliveira Unprovability

This module builds the quantitative Turing-machine, De Morgan circuit-evaluation, and time-hierarchy
infrastructure needed for Section 5.1 (`unprovability.tex:1-90`):

* `ComputableInPolyTime.exists_computableInO_pow`: bridge from `ComputableInPolyTime` to an
  explicit polynomial-degree `ComputableInO` certificate.
* Low-degree `ComputableInO` total decoders (`decodeNatBits`, `unframeList`, `decodeOpBits`,
  `decodeGatesCapped`) inverting the canonical `Cslib.Circuits.Boolean.encCircuit 1` encoding.
* Explicit-degree `ComputableInO` evaluation of De Morgan gate lists agreeing with
  `Cslib.Circuits.Boolean.evalOutput`, plus `PV_1` function symbols `pvCircuitVal` and
  `pvIsCircuitSize`.
* `lemma_time_hierarchy` (`KO17`, Lemma 3.1, `unprovability.tex:31-34`): for every `d ≥ 1`, a
  `PV_1` symbol `pvKoDiag d` deciding a language in `DTIME[n^{d+1}]` such that `PV_1` proves
  separation from every `PV_1` symbol `h` running in `DTIME[n^d]` with `⌊n^{2/3}⌋` advice bits.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open FirstOrder FirstOrder.Language

/-! ### Bridge from `ComputableInPolyTime` to `ComputableInO` -/

/-- Any polynomial-time computable function admits an explicit polynomial-degree `ComputableInO`
certificate. -/
theorem exists_computableInO_pow_of_polyTime {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encIn encOut) :
    ∃ e : ℕ, ComputableInO f encIn encOut
      (fun a => ((encIn a).length + 1) ^ e)
      (fun a => ((encIn a).length + 1) ^ e) := by
  obtain ⟨c, d, k, State, hfin, tm, htm⟩ := Internal.NormalForm.polyTime hf
  refine ⟨d, ComputableInO.of_bounds ⟨k, State, hfin, tm, fun a => (htm a).computesInTimeAndSpace⟩
    (c + 1) (fun a => ?_) (fun a => ?_) (fun a => ?_)⟩
  · have hpos : 1 ≤ ((encIn a).length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  · have hpos : 1 ≤ ((encIn a).length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  · have hl := (htm a).length_output_le
    have hpos : 1 ≤ ((encIn a).length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith

/-! ### Low-degree total decoders for `encNat`, `encList`, `encOp`, `encGate`, `encCircuit` -/

/-- Strip trailing `false` bits from a bit string (left-inverse to `encNat` as bit strings). -/
def stripTrailingFalse (bs : List Bool) : List Bool :=
  (bs.foldl (fun (st : List Bool × List Bool) b =>
    if b then (st.1 ++ st.2 ++ [true], []) else (st.1, st.2 ++ [false])) ([], [])).1

private theorem stripTrailingFalse_foldl_inv (bs g p : List Bool)
    (hp : ∀ x ∈ p, x = false) :
    let res := bs.foldl (fun (st : List Bool × List Bool) b =>
      if b then (st.1 ++ st.2 ++ [true], []) else (st.1, st.2 ++ [false])) (g, p)
    (∀ x ∈ res.2, x = false) ∧ res.1 ++ res.2 = g ++ p ++ bs ∧
      (res.1 = g ∨ ∃ pref, res.1 = pref ++ [true]) := by
  induction bs generalizing g p with
  | nil =>
    refine ⟨hp, by simp, Or.inl rfl⟩
  | cons b tl ih =>
    simp only [List.foldl_cons]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hp' : ∀ x ∈ p ++ [false], x = false := by
        intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hp x h
        · simpa using h
      obtain ⟨h1, h2, h3⟩ := ih g (p ++ [false]) hp'
      refine ⟨h1, ?_, h3⟩
      simpa [List.append_assoc] using h2
    · simp only [↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := ih (g ++ p ++ [true]) [] (by simp)
      refine ⟨h1, ?_, ?_⟩
      · simpa [List.append_assoc] using h2
      · rcases h3 with h3 | ⟨pref, h3⟩
        · exact Or.inr ⟨g ++ p, h3⟩
        · exact Or.inr ⟨pref, h3⟩

private theorem foldr_bit_append_false (l : List Bool) (p : List Bool)
    (hp : ∀ x ∈ p, x = false) :
    (l ++ p).foldr Nat.bit 0 = l.foldr Nat.bit 0 := by
  induction l with
  | nil =>
    simp only [List.nil_append, List.foldr_nil]
    induction p with
    | nil => rfl
    | cons b tl ih =>
      have hb : b = false := hp b (List.mem_cons_self ..)
      subst hb
      simp [ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))]
  | cons b tl ih =>
    simp [ih]

private theorem bits_foldr_bit_of_last_true (pref : List Bool) :
    ((pref ++ [true]).foldr Nat.bit 0).bits = pref ++ [true] := by
  induction pref with
  | nil => decide
  | cons b tl ih =>
    simp only [List.cons_append, List.foldr_cons]
    have hpos : 0 < (tl ++ [true]).foldr Nat.bit 0 := by
      have hne : ((tl ++ [true]).foldr Nat.bit 0).bits ≠ [] := by
        rw [ih]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      exact Nat.pos_of_ne_zero fun h => hne (by simp [h])
    cases b
    · rw [Nat.bit_false, Nat.bit0_bits _ (by omega), ih]
    · rw [Nat.bit_true, Nat.bit1_bits, ih]

/-- Total bit-list to natural number decoder (`bs.foldr Nat.bit 0`). -/
@[expose] def decodeNatBits (bs : List Bool) : ℕ := bs.foldr Nat.bit 0

theorem stripTrailingFalse_eq_encNat (bs : List Bool) :
    stripTrailingFalse bs = encNat (decodeNatBits bs) := by
  unfold stripTrailingFalse decodeNatBits
  obtain ⟨hp, happ, hlast⟩ := stripTrailingFalse_foldl_inv bs [] [] (by simp)
  simp only [List.nil_append] at happ
  conv_rhs => rw [← happ, foldr_bit_append_false _ _ hp]
  rcases hlast with h0 | ⟨pref, h1⟩
  · rw [h0]; rfl
  · rw [h1, encNat_apply, bits_foldr_bit_of_last_true]

theorem decodeNatBits_encNat (n : ℕ) : decodeNatBits (encNat n) = n := by
  simp [decodeNatBits, encNat_apply, Nat.foldr_bit_bits]

theorem length_encNat_decodeNatBits_le (bs : List Bool) :
    (encNat (decodeNatBits bs)).length ≤ bs.length := by
  rw [← stripTrailingFalse_eq_encNat, stripTrailingFalse]
  obtain ⟨_, happ, _⟩ := stripTrailingFalse_foldl_inv bs [] [] (by simp)
  have hlen := congrArg List.length happ
  simp only [List.length_append, List.nil_append] at hlen
  omega

/-- `decodeNatBits` runs in explicit quadratic time and linear space. -/
theorem computableInO_decodeNatBits :
    ComputableInO decodeNatBits encBits encNat
      (fun bs => (bs.length + 1) ^ 2) (fun bs => bs.length + 1) := by
  let step : (List Bool × List Bool) → Bool → List Bool × List Bool := fun st b =>
    if b then (st.1 ++ st.2 ++ [true], []) else (st.1, st.2 ++ [false])
  have hstep : ComputableInO (fun p : (List Bool × List Bool) × Bool => step p.1 p.2)
      (encPair (encPair encBits encBits) encBool) (encPair encBits encBits)
      (fun p => 8 * ((encPair (encPair encBits encBits) encBool p).length + 1))
      (fun p => 8 * ((encPair (encPair encBits encBits) encBool p).length + 1)) := by
    have h1 := (ComputableInO.fst encBits encBits).comp_linear
      (ComputableInO.fst (encPair encBits encBits) encBool)
    have h2 := (ComputableInO.snd encBits encBits).comp_linear
      (ComputableInO.fst (encPair encBits encBits) encBool)
    have hb := ComputableInO.snd (encPair encBits encBits) encBool
    have hT := ((h1.bitsAppend' h2).bitsAppend' (.const [true])).prod
      (.const (encMid := encBits) ([] : List Bool))
    have hF := h1.prod (h2.bitsAppend' (.const [false]))
    refine (hb.ite hT hF).mono 8 (fun p => ?_) (fun p => ?_) <;>
    · simp only [length_encPair, encBits_apply, encBool_apply, List.length_singleton]
      split_ifs <;> omega
  have hlen_inv : ∀ (bs : List Bool) (i : ℕ), i ≤ bs.length →
      let st := (bs.take i).foldl step ([], [])
      st.1.length + st.2.length = i := by
    intro bs i hi
    obtain ⟨_, happ, _⟩ := stripTrailingFalse_foldl_inv (bs.take i) [] [] (by simp)
    have hl := congrArg List.length happ
    simp only [List.nil_append, List.length_append, List.length_take, Nat.min_eq_left hi] at hl
    exact hl
  have hfold := ComputableInO.foldl (encIn := encBits) (encA := encBool) (encL := encBits)
    (encB := encPair encBits encBits)
    (list := fun bs : List Bool => bs) (init := fun _ => ([], [])) (step := step)
    ComputableInO.id' (.const ([], [])) hstep
    (R := fun bs => 32 * (bs.length + 1))
    (Q := fun bs => 32 * (bs.length + 1))
    (B := fun bs => 2 * bs.length + 1)
    (fun bs i hi => by
      have h := hlen_inv bs i hi.le
      simp only [length_encPair, encBits_apply, encBool_apply, List.length_singleton]
      omega)
    (fun bs i hi => by
      have h := hlen_inv bs i hi.le
      simp only [length_encPair, encBits_apply, encBool_apply, List.length_singleton]
      omega)
    (fun bs i hi => by
      have h := hlen_inv bs i hi
      simp only [length_encPair, encBits_apply]
      omega)
  have hfst := (ComputableInO.fst encBits encBits).comp_linear hfold
  refine (hfst.of_enc_eq (g := decodeNatBits) (encC := encNat) fun bs => by
    exact (stripTrailingFalse_eq_encNat bs).symm).mono 64 (fun bs => ?_) (fun bs => ?_)
  · simp only [encBits_apply]
    nlinarith
  · simp only [encBits_apply]
    omega

/-- Split a stream of framed bit strings (`frame s₁ ++ frame s₂ ++ ...`) into its component bit
strings. Total on arbitrary bit strings. -/
def unframeListStep (st : (List (List Bool) × List Bool) × Bool) (b : Bool) :
    (List (List Bool) × List Bool) × Bool :=
  if st.2 then
    ((st.1.1, st.1.2 ++ [b]), false)
  else if b then
    ((st.1.1, st.1.2), true)
  else
    ((st.1.1 ++ [st.1.2], []), false)

/-- Decode a concatenated stream of framed bit strings. -/
def unframeList (bs : List Bool) : List (List Bool) :=
  (bs.foldl unframeListStep (([], []), false)).1.1

private theorem unframeListStep_frame (acc : List (List Bool)) (cur s : List Bool) :
    (frame s).foldl unframeListStep ((acc, cur), false) =
      ((acc ++ [cur ++ s], []), false) := by
  induction s generalizing cur with
  | nil =>
    simp [frame, unframeListStep]
  | cons b tl ih =>
    have hfc : frame (b :: tl) = true :: b :: frame tl := by
      simp [frame]
    rw [hfc, List.foldl_cons, List.foldl_cons]
    simp only [unframeListStep, Bool.false_eq_true, ↓reduceIte]
    simpa [List.append_assoc] using ih (cur ++ [b])

private theorem unframeList_encList_aux {α : Type} (enc : α ↪ List Bool)
    (acc : List (List Bool)) (l : List α) :
    (encList enc l).foldl unframeListStep ((acc, []), false) =
      ((acc ++ l.map enc, []), false) := by
  induction l generalizing acc with
  | nil =>
    simp [encList_nil]
  | cons a tl ih =>
    rw [encList_cons, List.foldl_append, unframeListStep_frame]
    simpa [List.append_assoc] using ih (acc ++ [enc a])

theorem unframeList_encList {α : Type} (enc : α ↪ List Bool) (l : List α) :
    unframeList (encList enc l) = l.map enc := by
  simp [unframeList, unframeList_encList_aux]

private theorem unframeListStep_size_inv (bs : List Bool) :
    let st := bs.foldl unframeListStep (([], []), false)
    (encList encBits st.1.1).length + 2 * st.1.2.length + st.2.toNat ≤ 2 * bs.length := by
  suffices ∀ (st₀ : (List (List Bool) × List Bool) × Bool),
      let st := bs.foldl unframeListStep st₀
      (encList encBits st.1.1).length + 2 * st.1.2.length + st.2.toNat ≤
        (encList encBits st₀.1.1).length + 2 * st₀.1.2.length + st₀.2.toNat + 2 * bs.length by
    simpa [encList_nil] using this (([], []), false)
  induction bs with
  | nil => intro st₀; simp
  | cons b tl ih =>
    intro st₀
    simp only [List.foldl_cons, List.length_cons]
    have h := ih (unframeListStep st₀ b)
    have hstep : (encList encBits (unframeListStep st₀ b).1.1).length +
        2 * (unframeListStep st₀ b).1.2.length + (unframeListStep st₀ b).2.toNat ≤
        (encList encBits st₀.1.1).length + 2 * st₀.1.2.length + st₀.2.toNat + 2 := by
      unfold unframeListStep
      rcases st₀ with ⟨⟨acc, cur⟩, flag⟩
      cases flag
      · cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, encList_append,
            encList_cons, encList_nil, List.append_nil, List.length_append, length_frame,
            encBits_apply, List.length_nil]
          omega
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true]
          omega
      · simp only [↓reduceIte, Bool.toNat_false, Bool.toNat_true, List.length_append,
          List.length_singleton]
        omega
    omega

theorem length_encList_unframeList_le (bs : List Bool) :
    (encList encBits (unframeList bs)).length ≤ 2 * bs.length := by
  have h := unframeListStep_size_inv bs
  dsimp only [unframeList] at h ⊢
  omega

theorem length_unframeList_le (bs : List Bool) : (unframeList bs).length ≤ bs.length := by
  suffices ∀ (st₀ : (List (List Bool) × List Bool) × Bool),
      (bs.foldl unframeListStep st₀).1.1.length ≤ st₀.1.1.length + bs.length by
    simpa [unframeList] using this (([], []), false)
  induction bs with
  | nil => intro _; simp
  | cons b tl ih =>
    intro st₀
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (unframeListStep st₀ b)
    have h2 : (unframeListStep st₀ b).1.1.length ≤ st₀.1.1.length + 1 := by
      unfold unframeListStep
      rcases st₀ with ⟨⟨acc, cur⟩, flag⟩
      cases flag <;> cases b <;> simp
    omega

/-- `unframeList` runs in explicit quadratic time and linear space. -/
theorem computableInO_unframeList :
    ComputableInO unframeList encBits (encList encBits)
      (fun bs => (bs.length + 1) ^ 2) (fun bs => bs.length + 1) := by
  let encSt := encPair (encPair (encList encBits) encBits) encBool
  have hstep : ComputableInO (fun p => unframeListStep p.1 p.2)
      (encPair encSt encBool) encSt
      (fun p => 8 * ((encPair encSt encBool p).length + 1))
      (fun p => 8 * ((encPair encSt encBool p).length + 1)) := by
    have hst := ComputableInO.fst encSt encBool
    have hb := ComputableInO.snd encSt encBool
    have hacc := (ComputableInO.fst (encList encBits) encBits).comp_linear
      ((ComputableInO.fst (encPair (encList encBits) encBits) encBool).comp_linear hst)
    have hcur := (ComputableInO.snd (encList encBits) encBits).comp_linear
      ((ComputableInO.fst (encPair (encList encBits) encBits) encBool).comp_linear hst)
    have hflag := (ComputableInO.snd (encPair (encList encBits) encBits) encBool).comp_linear hst
    have hb1 : ComputableInO (fun p : ((List (List Bool) × List Bool) × Bool) × Bool => [p.2])
        (encPair encSt encBool) encBits
        (fun p => (encPair encSt encBool p).length) (fun p => (encPair encSt encBool p).length) :=
      (ComputableInO.of_eq (encIn := encBool) (encMid := encBits) fun b => rfl).comp_linear hb
    have hT := (hacc.prod (hcur.bitsAppend' hb1)).prod (.const (encMid := encBool) false)
    have hFT := (hacc.prod hcur).prod (.const (encMid := encBool) true)
    have hsnoc := ComputableInO.snoc' (enc := encBits).comp' (hacc.prod hcur)
    have hFF := (hsnoc.prod (.const (encMid := encBits) ([] : List Bool))).prod
      (.const (encMid := encBool) false)
    refine (hflag.ite hT (hb.ite hFT hFF)).mono 16 (fun p => ?_) (fun p => ?_) <;>
    · simp only [encSt, length_encPair, encBits_apply, encBool_apply, List.length_singleton,
        Function.comp_apply]
      split_ifs <;> omega
  have hfold := ComputableInO.foldl (encIn := encBits) (encA := encBool) (encL := encBits)
    (encB := encSt) (list := fun bs : List Bool => bs) (init := fun _ => (([], []), false))
    (step := unframeListStep)
    ComputableInO.id' (.const (([], []), false)) hstep
    (R := fun bs => 256 * (bs.length + 1))
    (Q := fun bs => 256 * (bs.length + 1))
    (B := fun bs => 16 * bs.length + 8)
    (fun bs i hi => by
      have h := unframeListStep_size_inv (bs.take i)
      have hlen : (bs.take i).length = i := List.length_take_of_le hi.le
      rw [hlen] at h
      simp only [encSt, length_encPair, encBits_apply, encBool_apply, List.length_singleton]
      omega)
    (fun bs i hi => by
      have h := unframeListStep_size_inv (bs.take i)
      have hlen : (bs.take i).length = i := List.length_take_of_le hi.le
      rw [hlen] at h
      simp only [encSt, length_encPair, encBits_apply, encBool_apply, List.length_singleton]
      omega)
    (fun bs i hi => by
      have h := unframeListStep_size_inv (bs.take i)
      have hlen : (bs.take i).length = i := List.length_take_of_le hi
      rw [hlen] at h
      simp only [encSt, length_encPair, encBits_apply, encBool_apply, List.length_singleton]
      omega)
  have hout := (ComputableInO.fst (encList encBits) encBits).comp_linear
    ((ComputableInO.fst (encPair (encList encBits) encBits) encBool).comp_linear hfold)
  refine hout.mono 512 (fun bs => ?_) (fun bs => ?_)
  · simp only [encBits_apply]
    nlinarith
  · simp only [encBits_apply]
    omega

/-! ### Linear-time `encBits` / `encList encBool` conversion and `takeBits'` / `dropBits'` -/

theorem length_encList_encBool (bs : List Bool) :
    (encList encBool bs).length = 3 * bs.length := by
  induction bs with
  | nil => simp [encList_nil]
  | cons b tl ih =>
    rw [encList_cons, List.length_append, length_frame, encBool_apply, List.length_singleton,
      List.length_cons, ih]
    omega

private theorem computableInO_bitsToList :
    ComputableInO (fun bs : List Bool => bs) encBits (encList encBool)
      (fun bs => bs.length) (fun bs => bs.length) :=
  ComputableInDegree.bitsToList.inO_one

private theorem computableInO_listToBits :
    ComputableInO (fun bs : List Bool => bs) (encList encBool) encBits
      (fun bs => (encList encBool bs).length) (fun bs => (encList encBool bs).length) :=
  ComputableInDegree.listToBits.inO_one

theorem computableInO_takeBits' {γ : Type} {encIn : γ ↪ List Bool}
    {T₁ S₁ T₂ S₂ : γ → ℕ} {bs : γ → List Bool} {n : γ → ℕ}
    (hbs : ComputableInO bs encIn encBits T₁ S₁) (hn : ComputableInO n encIn encUnary T₂ S₂) :
    ComputableInO (fun x => (bs x).take (n x)) encIn encBits
      (fun x => T₁ x + T₂ x + (bs x).length + n x)
      (fun x => S₁ x + S₂ x + (bs x).length + n x) := by
  have hlist := computableInO_bitsToList.comp_linear hbs
  have htake := ComputableInO.take' hlist hn
  have hout := computableInO_listToBits.comp_linear htake
  refine hout.mono 16 (fun x => ?_) (fun x => ?_) <;>
  · simp only [Function.comp_apply, length_encPair, length_encList_encBool, encUnary_apply,
      List.length_replicate]
    omega

theorem computableInO_dropBits' {γ : Type} {encIn : γ ↪ List Bool}
    {T₁ S₁ T₂ S₂ : γ → ℕ} {bs : γ → List Bool} {n : γ → ℕ}
    (hbs : ComputableInO bs encIn encBits T₁ S₁) (hn : ComputableInO n encIn encUnary T₂ S₂) :
    ComputableInO (fun x => (bs x).drop (n x)) encIn encBits
      (fun x => T₁ x + T₂ x + (bs x).length + n x)
      (fun x => S₁ x + S₂ x + (bs x).length + n x) := by
  have hlist := computableInO_bitsToList.comp_linear hbs
  have hdrop := ComputableInO.drop' hlist hn
  have hout := computableInO_listToBits.comp_linear hdrop
  refine hout.mono 16 (fun x => ?_) (fun x => ?_) <;>
  · simp only [Function.comp_apply, length_encPair, length_encList_encBool, encUnary_apply,
      List.length_replicate]
    omega

theorem computableInO_headDBits' {γ : Type} {encIn : γ ↪ List Bool} {T S : γ → ℕ}
    {bs : γ → List Bool} (d : Bool) (hbs : ComputableInO bs encIn encBits T S) :
    ComputableInO (fun x => (bs x).headD d) encIn encBool
      (fun x => T x + (bs x).length) (fun x => S x + (bs x).length) := by
  have hlist := computableInO_bitsToList.comp_linear hbs
  have hh := (ComputableInO.headD' d (enc := encBool)).comp' hlist
  refine hh.mono 8 (fun x => ?_) (fun x => ?_) <;>
  · simp only [Function.comp_apply, length_encList_encBool]; omega

private theorem computableInO_unary_eq_const : ∀ k : ℕ,
    ComputableInO (fun n : ℕ => decide (n = k)) encUnary encBool
      (fun n => n + 1) (fun n => n + 1)
  | 0 =>
    ((ComputableInDegree.unary_isZero).inO_one.of_enc_eq fun _ => rfl).mono 2
      (fun n => by simp only [encUnary_apply, List.length_replicate]; omega)
      (fun n => by simp only [encUnary_apply, List.length_replicate]; omega)
  | k + 1 => by
    have hz : ComputableInO (fun n : ℕ => decide (n = 0)) encUnary encBool
        (fun n => n + 1) (fun n => n + 1) := computableInO_unary_eq_const 0
    have hrec := (computableInO_unary_eq_const k).comp' ComputableInO.unaryPred'
    have h := (ComputableInO.not' hz).and' hrec
    refine (h.of_enc_eq (g := fun n : ℕ => decide (n = k + 1)) fun n => ?_).mono 4
      (fun n => ?_) (fun n => ?_)
    · simp only [encBool_apply, List.cons.injEq, and_true]
      cases n <;> simp
    · simp only [encUnary_apply, List.length_replicate]; omega
    · simp only [encUnary_apply, List.length_replicate]; omega

/-- Decode a De Morgan gate operation from its unary code (`encOp`). -/
def decodeOpBits (bs : List Bool) : Op :=
  match bs.length with
  | 0 => .const false
  | 1 => .const true
  | 2 => .not
  | 3 => .and
  | _ => .or

theorem decodeOpBits_encOp (op : Op) : decodeOpBits (encOp op) = op := by
  cases op with
  | const b => cases b <;> rfl
  | not => rfl
  | and => rfl
  | or => rfl

/-- `decodeOpBits` runs in linear time and space. -/
theorem computableInO_decodeOpBits :
    ComputableInO decodeOpBits encBits encOp
      (fun bs => bs.length + 1) (fun bs => bs.length + 1) := by
  have hlen : ComputableInO (fun bs : List Bool => bs.length) encBits encUnary
      (fun bs => bs.length) (fun bs => bs.length) := ComputableInO.lengthUnary
  have ht0 := (computableInO_unary_eq_const 0).comp' hlen
  have ht1 := (computableInO_unary_eq_const 1).comp' hlen
  have ht2 := (computableInO_unary_eq_const 2).comp' hlen
  have ht3 := (computableInO_unary_eq_const 3).comp' hlen
  have h := ht0.ite (.const (encMid := encOp) (.const false))
    (ht1.ite (.const (encMid := encOp) (.const true))
      (ht2.ite (.const (encMid := encOp) .not)
        (ht3.ite (.const (encMid := encOp) .and) (.const (encMid := encOp) .or))))
  refine (h.of_enc_eq (g := decodeOpBits) fun bs => ?_).mono 16 (fun bs => ?_) (fun bs => ?_)
  · unfold decodeOpBits
    rcases hn : bs.length with _ | _ | _ | _ | k <;> simp
  · simp only [encBits_apply]
    split_ifs <;> omega
  · simp only [encBits_apply]
    split_ifs <;> omega

/-- Decode a single De Morgan gate `(op, [w₀, w₁])` with wire bit-strings truncated to at most
`maxW` bits (guaranteeing every decoded wire has `(encNat w).length ≤ maxW`). -/
def decodeGateCapped (maxW : ℕ) (g : List Bool) : Op × List ℕ :=
  let op := decodeOpBits (unframe g)
  let rawArgs := unframeList (dropFrame g)
  let w0 := decodeNatBits ((rawArgs.getD 0 []).take maxW)
  let w1 := decodeNatBits ((rawArgs.getD 1 []).take maxW)
  match op with
  | .const _ => (op, [])
  | .not => (op, [w0])
  | .and => (op, [w0, w1])
  | .or => (op, [w0, w1])

theorem decodeGateCapped_encGate {maxW : ℕ} {g : Op × List ℕ}
    (har : g.2.length = signature.Arity g.1)
    (hw : ∀ w ∈ g.2, (encNat w).length ≤ maxW) :
    decodeGateCapped maxW (encGate g) = g := by
  rcases g with ⟨op, args⟩
  have huf : unframe (encGate (op, args)) = encOp op :=
    unframe_frame_append (encOp op) (encList encNat args)
  have hdf : dropFrame (encGate (op, args)) = encList encNat args :=
    dropFrame_frame_append (encOp op) (encList encNat args)
  simp only [decodeGateCapped, huf, hdf, decodeOpBits_encOp, unframeList_encList]
  cases op with
  | const b =>
    simp only [List.length_eq_zero_iff] at har
    subst har; rfl
  | not =>
    rcases args with _ | ⟨a, _ | ⟨b, tl⟩⟩ <;> simp at har
    have ha : (encNat a).length ≤ maxW := hw a (by simp)
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero]
    rw [List.take_of_length_le ha, decodeNatBits_encNat]
  | and =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩ <;> simp at har
    have ha : (encNat a).length ≤ maxW := hw a (by simp)
    have hb : (encNat b).length ≤ maxW := hw b (by simp)
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    rw [List.take_of_length_le ha, List.take_of_length_le hb,
      decodeNatBits_encNat, decodeNatBits_encNat]
  | or =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩ <;> simp at har
    have ha : (encNat a).length ≤ maxW := hw a (by simp)
    have hb : (encNat b).length ≤ maxW := hw b (by simp)
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    rw [List.take_of_length_le ha, List.take_of_length_le hb,
      decodeNatBits_encNat, decodeNatBits_encNat]

theorem decodeGateCapped_wire_len_le (maxW : ℕ) (g : List Bool) :
    ∀ w ∈ (decodeGateCapped maxW g).2, (encNat w).length ≤ maxW := by
  intro w hw
  unfold decodeGateCapped at hw
  cases hop : decodeOpBits (unframe g) <;>
    simp only [hop, List.mem_cons, List.not_mem_nil, or_false] at hw
  · rcases hw with rfl
    exact (length_encNat_decodeNatBits_le _).trans (by simp)
  · rcases hw with rfl | rfl <;>
      exact (length_encNat_decodeNatBits_le _).trans (by simp)
  · rcases hw with rfl | rfl <;>
      exact (length_encNat_decodeNatBits_le _).trans (by simp)

theorem length_encGate_decodeGateCapped_le (maxW : ℕ) (g : List Bool) :
    (encGate (decodeGateCapped maxW g)).length ≤ 4 * maxW + 16 := by
  have h1 : ∀ w ∈ (decodeGateCapped maxW g).2, (encNat w).length ≤ maxW :=
    decodeGateCapped_wire_len_le maxW g
  have hop : ∀ op : Op, (encOp op).length ≤ 4 := by
    intro op; cases op with | const b => cases b <;> decide | _ => decide
  unfold decodeGateCapped at h1 ⊢
  cases hopc : decodeOpBits (unframe g) with
  | const b =>
    simp only [length_encPair, encList_nil, List.length_nil]
    have := hop (.const b); omega
  | not =>
    rw [hopc] at h1
    simp only [length_encPair, encList_cons, encList_nil,
      List.append_nil, length_frame] at h1 ⊢
    have := hop .not
    have hw0 := h1 _ (List.mem_cons_self ..)
    omega
  | and =>
    rw [hopc] at h1
    simp only [length_encPair, encList_cons, encList_nil,
      List.append_nil, List.length_append, length_frame] at h1 ⊢
    have := hop .and
    have hw0 := h1 _ (List.mem_cons_self ..)
    have hw1 := h1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    omega
  | or =>
    rw [hopc] at h1
    simp only [length_encPair, encList_cons, encList_nil,
      List.append_nil, List.length_append, length_frame] at h1 ⊢
    have := hop .or
    have hw0 := h1 _ (List.mem_cons_self ..)
    have hw1 := h1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    omega

/-- `decodeGateCapped` runs in explicit quadratic time in `|g| + maxW`. -/
theorem computableInO_decodeGateCapped :
    ComputableInO (fun p : ℕ × List Bool => decodeGateCapped p.1 p.2)
      (encPair encUnary encBits) encGate
      (fun p => (p.1 + p.2.length + 1) ^ 2) (fun p => p.1 + p.2.length + 1) := by
  have hm := ComputableInO.fst encUnary encBits
  have hg := ComputableInO.snd encUnary encBits
  have hop := computableInO_decodeOpBits.comp' (ComputableInO.unframe' hg)
  have hraw := computableInO_unframeList.comp' (ComputableInO.dropFrame' hg)
  have h0 : ComputableInO (fun p : ℕ × List Bool => (unframeList (dropFrame p.2)).getD 0 [])
      (encPair encUnary encBits) encBits
      (fun p => (p.1 + p.2.length + 1) ^ 2) (fun p => p.1 + p.2.length + 1) := by
    have hh := (ComputableInO.headD' ([] : List Bool) (enc := encBits)).comp' hraw
    refine (hh.of_enc_eq fun p => ?_).mono 32 (fun p => ?_) (fun p => ?_)
    · cases unframeList (dropFrame p.2) <;> rfl
    · have hl1 := length_dropFrame_le p.2
      have hl2 := length_encList_unframeList_le (dropFrame p.2)
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      nlinarith
    · have hl1 := length_dropFrame_le p.2
      have hl2 := length_encList_unframeList_le (dropFrame p.2)
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      omega
  have h1 : ComputableInO (fun p : ℕ × List Bool => (unframeList (dropFrame p.2)).getD 1 [])
      (encPair encUnary encBits) encBits
      (fun p => (p.1 + p.2.length + 1) ^ 2) (fun p => p.1 + p.2.length + 1) := by
    have htl := (ComputableInO.tail' (enc := encBits)).comp' hraw
    have hh := (ComputableInO.headD' ([] : List Bool) (enc := encBits)).comp' htl
    refine (hh.of_enc_eq fun p => ?_).mono 32 (fun p => ?_) (fun p => ?_)
    · cases unframeList (dropFrame p.2) with
      | nil => rfl
      | cons _ tl => cases tl <;> rfl
    · have hl1 := length_dropFrame_le p.2
      have hl2 := length_encList_unframeList_le (dropFrame p.2)
      have hl3 : (encList encBits (unframeList (dropFrame p.2)).tail).length ≤
          (encList encBits (unframeList (dropFrame p.2))).length := by
        cases unframeList (dropFrame p.2) with
        | nil => simp
        | cons x tl => rw [encList_cons, List.length_append]; simp
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      nlinarith
    · have hl1 := length_dropFrame_le p.2
      have hl2 := length_encList_unframeList_le (dropFrame p.2)
      have hl3 : (encList encBits (unframeList (dropFrame p.2)).tail).length ≤
          (encList encBits (unframeList (dropFrame p.2))).length := by
        cases unframeList (dropFrame p.2) with
        | nil => simp
        | cons x tl => rw [encList_cons, List.length_append]; simp
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      omega
  have hw0 := computableInO_decodeNatBits.comp' (computableInO_takeBits' h0 hm)
  have hw1 := computableInO_decodeNatBits.comp' (computableInO_takeBits' h1 hm)
  have hnil : ComputableInO (fun _ : ℕ × List Bool => ([] : List ℕ))
      (encPair encUnary encBits) (encList encNat)
      (fun p => (encPair encUnary encBits p).length)
      (fun p => (encPair encUnary encBits p).length) := .const []
  have h1l := ComputableInO.cons' (enc := encNat).comp' (hw0.prod hnil)
  have h2l := ComputableInO.cons' (enc := encNat).comp'
    (hw0.prod (ComputableInO.cons' (enc := encNat).comp' (hw1.prod hnil)))
  have hargs : ComputableInO (fun p : ℕ × List Bool => (decodeGateCapped p.1 p.2).2)
      (encPair encUnary encBits) (encList encNat)
      (fun p => (p.1 + p.2.length + 1) ^ 2) (fun p => p.1 + p.2.length + 1) := by
    have hnot := ComputableInO.decideEq' (enc := encOp) .not hop
    have hand := ComputableInO.decideEq' (enc := encOp) .and hop
    have hor := ComputableInO.decideEq' (enc := encOp) .or hop
    have hsel := hnot.ite h1l ((hand.or' hor).ite h2l hnil)
    refine (hsel.of_enc_eq fun p => ?_).mono 128 (fun p => ?_) (fun p => ?_)
    · unfold decodeGateCapped
      cases decodeOpBits (unframe p.2) <;> simp
    all_goals
    · have hl_uf := length_unframe_le p.2
      have hl_df := length_dropFrame_le p.2
      have h0len : ((unframeList (dropFrame p.2)).getD 0 []).length ≤ 2 * p.2.length := by
        have h := length_encList_unframeList_le (dropFrame p.2)
        cases hu : unframeList (dropFrame p.2) with
        | nil => simp
        | cons x tl =>
          rw [hu, encList_cons, List.length_append, length_frame] at h
          simp only [List.getD_cons_zero, encBits_apply] at h ⊢; omega
      have h1len : ((unframeList (dropFrame p.2)).getD 1 []).length ≤ 2 * p.2.length := by
        have h := length_encList_unframeList_le (dropFrame p.2)
        cases hu : unframeList (dropFrame p.2) with
        | nil => simp
        | cons x tl =>
          cases tl with
          | nil => simp
          | cons y tl' =>
            rw [hu, encList_cons, encList_cons, List.length_append, List.length_append,
              length_frame, length_frame] at h
            simp only [List.getD_cons_succ, List.getD_cons_zero, encBits_apply] at h ⊢; omega
      have htk0 : (((unframeList (dropFrame p.2)).getD 0 []).take p.1).length ≤ p.1 := by simp
      have htk1 : (((unframeList (dropFrame p.2)).getD 1 []).take p.1).length ≤ p.1 := by simp
      have hn0 :
          (encNat (decodeNatBits (((unframeList (dropFrame p.2)).getD 0 []).take p.1))).length ≤
            p.1 := (length_encNat_decodeNatBits_le _).trans htk0
      have hn1 :
          (encNat (decodeNatBits (((unframeList (dropFrame p.2)).getD 1 []).take p.1))).length ≤
            p.1 := (length_encNat_decodeNatBits_le _).trans htk1
      have hsq0 : ((((unframeList (dropFrame p.2)).getD 0 []).take p.1).length + 1) ^ 2 ≤
          (p.1 + p.2.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hsq1 : ((((unframeList (dropFrame p.2)).getD 1 []).take p.1).length + 1) ^ 2 ≤
          (p.1 + p.2.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hlin : p.1 + p.2.length + 1 ≤ (p.1 + p.2.length + 1) ^ 2 := by nlinarith
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply,
        encList_cons, encList_nil, List.append_nil, List.length_nil, length_frame]
      split_ifs <;> omega
  have hpair := hop.prod hargs
  refine (hpair.of_enc_eq fun p => by
    unfold decodeGateCapped
    cases decodeOpBits (unframe p.2) <;> rfl).mono 16 (fun p => ?_) (fun p => ?_)
  · have hl_uf := length_unframe_le p.2
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    nlinarith
  · have hl_uf := length_unframe_le p.2
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    omega

/-- Decode up to `maxGates` De Morgan gates from a bit-string encoding `gatesBits`, capping every
wire bit-length at `maxW`. -/
def decodeGatesCapped (maxGates maxW : ℕ) (gatesBits : List Bool) : List (Op × List ℕ) :=
  ((unframeList gatesBits).take maxGates).map (decodeGateCapped maxW)

theorem decodeGatesCapped_encList {maxGates maxW : ℕ} {gates : List (Op × List ℕ)}
    (hlen : gates.length ≤ maxGates)
    (har : ∀ g ∈ gates, g.2.length = signature.Arity g.1)
    (hw : ∀ g ∈ gates, ∀ w ∈ g.2, (encNat w).length ≤ maxW) :
    decodeGatesCapped maxGates maxW (encList encGate gates) = gates := by
  rw [decodeGatesCapped, unframeList_encList, ← List.map_take, List.take_of_length_le hlen,
    List.map_map]
  conv_rhs => rw [← List.map_id gates]
  exact List.map_congr_left fun g hg => decodeGateCapped_encGate (har g hg) (hw g hg)

theorem length_decodeGatesCapped_le (maxGates maxW : ℕ) (gatesBits : List Bool) :
    (decodeGatesCapped maxGates maxW gatesBits).length ≤ maxGates := by
  simp [decodeGatesCapped]

theorem decodeGatesCapped_wire_len_le (maxGates maxW : ℕ) (gatesBits : List Bool) :
    ∀ g ∈ decodeGatesCapped maxGates maxW gatesBits, ∀ w ∈ g.2, (encNat w).length ≤ maxW := by
  intro g hg w hw
  rw [decodeGatesCapped, List.mem_map] at hg
  rcases hg with ⟨raw, _, rfl⟩
  exact decodeGateCapped_wire_len_le maxW raw w hw

theorem length_encGate_mem_decodeGatesCapped_le (maxGates maxW : ℕ) (gatesBits : List Bool) :
    ∀ g ∈ decodeGatesCapped maxGates maxW gatesBits, (encGate g).length ≤ 4 * maxW + 16 := by
  intro g hg
  rw [decodeGatesCapped, List.mem_map] at hg
  rcases hg with ⟨raw, _, rfl⟩
  exact length_encGate_decodeGateCapped_le maxW raw

theorem length_encList_decodeGatesCapped_le (maxGates maxW : ℕ) (gatesBits : List Bool) :
    (encList encGate (decodeGatesCapped maxGates maxW gatesBits)).length ≤
      maxGates * (8 * maxW + 33) := by
  have hlen := length_decodeGatesCapped_le maxGates maxW gatesBits
  have hmem : ∀ g ∈ decodeGatesCapped maxGates maxW gatesBits,
      (encGate g).length ≤ 4 * maxW + 16 := by
    intro g hg
    rw [decodeGatesCapped, List.mem_map] at hg
    rcases hg with ⟨raw, _, rfl⟩
    exact length_encGate_decodeGateCapped_le maxW raw
  suffices ∀ l : List (Op × List ℕ), (∀ g ∈ l, (encGate g).length ≤ 4 * maxW + 16) →
      (encList encGate l).length ≤ l.length * (8 * maxW + 33) by
    exact (this _ hmem).trans (Nat.mul_le_mul_right _ hlen)
  intro l hl
  induction l with
  | nil => simp
  | cons g tl ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    have hg := hl g (List.mem_cons_self ..)
    have htl := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    nlinarith

/-- `decodeGatesCapped` runs in explicit cubic time `O((maxGates + maxW + |gatesBits| + 1)^3)`. -/
theorem computableInO_decodeGatesCapped :
    ComputableInO (fun p : (ℕ × ℕ) × List Bool => decodeGatesCapped p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) (encList encGate)
      (fun p => (p.1.1 + p.1.2 + p.2.length + 1) ^ 3)
      (fun p => (p.1.1 + 1) * (p.1.2 + 1) + p.2.length + 1) := by
  have hmg := (ComputableInO.fst encUnary encUnary).comp_linear
    (ComputableInO.fst (encPair encUnary encUnary) encBits)
  have hmw := (ComputableInO.snd encUnary encUnary).comp_linear
    (ComputableInO.fst (encPair encUnary encUnary) encBits)
  have hgb := ComputableInO.snd (encPair encUnary encUnary) encBits
  have hlist := ComputableInO.take' (computableInO_unframeList.comp' hgb) hmg
  have hstep : ComputableInO
      (fun q : (ℕ × List (Op × List ℕ)) × List Bool => q.1.2 ++ [decodeGateCapped q.1.1 q.2])
      (encPair (encPair encUnary (encList encGate)) encBits) (encList encGate)
      (fun q => (q.1.1 + q.2.length + 1) ^ 2 + (encList encGate q.1.2).length)
      (fun q => q.1.1 + q.2.length + 1 + (encList encGate q.1.2).length) := by
    have hacc := (ComputableInO.snd encUnary (encList encGate)).comp_linear
      (ComputableInO.fst (encPair encUnary (encList encGate)) encBits)
    have hmw' := (ComputableInO.fst encUnary (encList encGate)).comp_linear
      (ComputableInO.fst (encPair encUnary (encList encGate)) encBits)
    have hraw := ComputableInO.snd (encPair encUnary (encList encGate)) encBits
    have hdec := computableInO_decodeGateCapped.comp' (hmw'.prod hraw)
    have hsnoc := ComputableInO.snoc' (enc := encGate).comp' (hacc.prod hdec)
    refine hsnoc.mono 64 (fun q => ?_) (fun q => ?_)
    · have hlen := length_encGate_decodeGateCapped_le q.1.1 q.2
      have hsq : q.1.1 + q.2.length + 1 ≤ (q.1.1 + q.2.length + 1) ^ 2 := by nlinarith
      simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate,
        encBits_apply] at hlen ⊢
      omega
    · have hlen := length_encGate_decodeGateCapped_le q.1.1 q.2
      simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate,
        encBits_apply] at hlen ⊢
      omega
  have hfold_eq : ∀ (mw : ℕ) (l : List (List Bool)) (acc : List (Op × List ℕ)),
      l.foldl (fun a raw => a ++ [decodeGateCapped mw raw]) acc =
        acc ++ l.map (decodeGateCapped mw) := by
    intro mw l
    induction l with
    | nil => intro acc; simp
    | cons x tl ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, ih, List.append_assoc, List.singleton_append]
  have hsub_len : ∀ (l : List (List Bool)) (i : ℕ) (hi : i < l.length),
      l[i].length ≤ (encList encBits l).length := by
    intro l
    induction l with
    | nil => intro i hi; simp at hi
    | cons x tl ih =>
      intro i hi
      rw [encList_cons, List.length_append, length_frame]
      cases i with
      | zero => simp only [List.getElem_cons_zero, encBits_apply]; omega
      | succ i =>
        have := ih i (by simpa using hi)
        simp only [List.getElem_cons_succ]; omega
  have hlist_enc_le : ∀ (p : (ℕ × ℕ) × List Bool),
      (encList encBits ((unframeList p.2).take p.1.1)).length ≤ 2 * p.2.length := by
    intro p
    have h1 := length_encList_unframeList_le p.2
    have htake : ∀ (l : List (List Bool)) (k : ℕ),
        (encList encBits (l.take k)).length ≤ (encList encBits l).length := by
      intro l k
      have : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
      conv_rhs => rw [this, encList_append, List.length_append]
      omega
    exact (htake _ _).trans h1
  have hacc_bound : ∀ (p : (ℕ × ℕ) × List Bool) (i : ℕ),
      (encList encGate ((((unframeList p.2).take p.1.1).take i).map
        (decodeGateCapped p.1.2))).length ≤ p.1.1 * (8 * p.1.2 + 33) := by
    intro p i
    have hlen_l : ((((unframeList p.2).take p.1.1).take i).map
        (decodeGateCapped p.1.2)).length ≤ p.1.1 := by
      simp only [List.length_map, List.length_take]; omega
    have hmem_l : ∀ g ∈ ((((unframeList p.2).take p.1.1).take i).map
        (decodeGateCapped p.1.2)), (encGate g).length ≤ 4 * p.1.2 + 16 := by
      intro g hg; rw [List.mem_map] at hg; rcases hg with ⟨raw, _, rfl⟩
      exact length_encGate_decodeGateCapped_le p.1.2 raw
    suffices ∀ l : List (Op × List ℕ), (∀ g ∈ l, (encGate g).length ≤ 4 * p.1.2 + 16) →
        (encList encGate l).length ≤ l.length * (8 * p.1.2 + 33) from
      (this _ hmem_l).trans (Nat.mul_le_mul_right _ hlen_l)
    intro l hl
    induction l with
    | nil => simp
    | cons g tl ih =>
      rw [encList_cons, List.length_append, length_frame, List.length_cons]
      have := hl g (List.mem_cons_self ..)
      have := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      nlinarith
  have hfold := ComputableInO.foldlWith (encIn := encPair (encPair encUnary encUnary) encBits)
    (encP := encUnary) (encA := encBits) (encL := encList encBits) (encB := encList encGate)
    (par := fun p => p.1.2)
    (list := fun p => (unframeList p.2).take p.1.1)
    (init := fun _ => [])
    (step := fun mw acc raw => acc ++ [decodeGateCapped mw raw])
    hmw hlist (.const []) hstep
    (R := fun p => (p.1.2 + 2 * p.2.length + 1) ^ 2 + p.1.1 * (8 * p.1.2 + 33))
    (Q := fun p => p.1.2 + 2 * p.2.length + 1 + p.1.1 * (8 * p.1.2 + 33))
    (B := fun p => p.1.1 * (8 * p.1.2 + 33))
    (fun p i hi => by
      rw [hfold_eq, List.nil_append]
      have hel : (((unframeList p.2).take p.1.1)[i]).length ≤ 2 * p.2.length :=
        (hsub_len _ i hi).trans (hlist_enc_le p)
      have hacc_le := hacc_bound p i
      have hsq : (p.1.2 + ((unframeList p.2).take p.1.1)[i].length + 1) ^ 2 ≤
          (p.1.2 + 2 * p.2.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      dsimp only; omega)
    (fun p i hi => by
      rw [hfold_eq, List.nil_append]
      have hel : (((unframeList p.2).take p.1.1)[i]).length ≤ 2 * p.2.length :=
        (hsub_len _ i hi).trans (hlist_enc_le p)
      have hacc_le := hacc_bound p i
      dsimp only; omega)
    (fun p i _ => by
      rw [hfold_eq, List.nil_append]
      exact hacc_bound p i)
  refine (hfold.of_enc_eq (g := fun p : (ℕ × ℕ) × List Bool => decodeGatesCapped p.1.1 p.1.2 p.2)
    fun p => by simp [decodeGatesCapped, hfold_eq]).mono 256 (fun p => ?_) (fun p => ?_)
  · have hl1 := hlist_enc_le p
    have hl2 : ((unframeList p.2).take p.1.1).length ≤ p.1.1 := by simp
    have hle1 := length_encList_unframeList_le p.2
    simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate,
      encBits_apply]
    set M := p.1.1 + p.1.2 + p.2.length + 1
    have hsq : (p.1.2 + 2 * p.2.length + 1) ^ 2 ≤ 9 * M ^ 2 := by
      calc (p.1.2 + 2 * p.2.length + 1) ^ 2 ≤ (3 * M) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 9 * M ^ 2 := by ring
    have hsq2 : (p.2.length + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hmgw : p.1.1 * (8 * p.1.2 + 33) ≤ 41 * M ^ 2 := by
      have : 8 * p.1.2 + 33 ≤ 41 * M := by omega
      calc p.1.1 * (8 * p.1.2 + 33) ≤ M * (41 * M) := Nat.mul_le_mul (by omega) this
        _ = 41 * M ^ 2 := by ring
    have hMsq : M ^ 2 ≤ M ^ 3 := by
      calc M ^ 2 = 1 * M ^ 2 := (one_mul _).symm
        _ ≤ M * M ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = M ^ 3 := by ring
    have hM1 : M ≤ M ^ 2 := by
      calc M = 1 * M := (one_mul _).symm
        _ ≤ M * M := Nat.mul_le_mul_right _ (by omega)
        _ = M ^ 2 := by ring
    have hprod : (((unframeList p.2).take p.1.1).length + 1) *
        ((p.1.2 + 2 * p.2.length + 1) ^ 2 + p.1.1 * (8 * p.1.2 + 33) +
          p.1.1 * (8 * p.1.2 + 33) + p.1.2 +
          (encList encBits ((unframeList p.2).take p.1.1)).length) ≤
        94 * M ^ 3 := by
      have hA : ((unframeList p.2).take p.1.1).length + 1 ≤ M := by omega
      have hB : (p.1.2 + 2 * p.2.length + 1) ^ 2 + p.1.1 * (8 * p.1.2 + 33) +
          p.1.1 * (8 * p.1.2 + 33) + p.1.2 +
          (encList encBits ((unframeList p.2).take p.1.1)).length ≤ 94 * M ^ 2 := by omega
      calc _ ≤ M * (94 * M ^ 2) := Nat.mul_le_mul hA hB
        _ = 94 * M ^ 3 := by ring
    omega
  · have hl1 := hlist_enc_le p
    have hle1 := length_encList_unframeList_le p.2
    simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate,
      encBits_apply]
    have hmgw : p.1.1 * (8 * p.1.2 + 33) ≤ 41 * ((p.1.1 + 1) * (p.1.2 + 1)) := by nlinarith
    have hf : p.1.1 ≤ (p.1.1 + 1) * (p.1.2 + 1) := by nlinarith
    have hg : p.1.2 ≤ (p.1.1 + 1) * (p.1.2 + 1) := by nlinarith
    omega

/-! ### Explicit-degree `ComputableInO` evaluation of De Morgan circuits -/

/-- Binary-indexed bit lookup on a bit string: `O(vals.length + (|encNat w| + |encNat |vals||)^e)`.
-/
theorem exists_computableInO_getBitBinary :
    ∃ e : ℕ, 1 ≤ e ∧ ComputableInO (fun p : List Bool × ℕ => p.1.getD p.2 false)
      (encPair encBits encNat) encBool
      (fun p => p.1.length + ((encNat p.2).length + (encNat p.1.length).length + 1) ^ e)
      (fun p => p.1.length + ((encNat p.2).length + (encNat p.1.length).length + 1) ^ e) := by
  have hlt_poly : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
      (encPair encNat encNat) encBool :=
    ComputableInPolyTime.binary_lt
  obtain ⟨e, he⟩ := exists_computableInO_pow_of_polyTime hlt_poly
  refine ⟨max e 1, le_max_right _ _, ?_⟩
  have hvals := ComputableInO.fst encBits encNat
  have hw := ComputableInO.snd encBits encNat
  have hlen := ComputableInO.lengthNat.comp' hvals
  have hcond := he.comp' (hw.prod hlen)
  have hdrop := computableInO_dropBits' hvals (ComputableInO.natToUnary.comp' hw)
  have hbit := computableInO_headDBits' false hdrop
  have h := hcond.ite hbit (.const false)
  refine (h.of_enc_eq fun p => ?_).mono (64 * 2 ^ e + 64) (fun p => ?_) (fun p => ?_)
  · by_cases hlt : p.2 < p.1.length
    · simp only [hlt, decide_true, ↓reduceIte, encBool_apply, List.getD_eq_getElem _ _ hlt,
        List.drop_eq_getElem_cons hlt, List.headD_cons]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, encBool_apply]
      rw [List.getD_eq_default _ _ (by omega)]
  all_goals
  · simp only [length_encPair, encBits_apply, List.length_drop]
    set S := (encNat p.2).length + (encNat p.1.length).length + 1
    have hS1 : 1 ≤ S := by omega
    have hpow1 : (2 * (encNat p.2).length + 1 + (encNat p.1.length).length + 1) ^ e ≤
        2 ^ e * S ^ max e 1 := by
      calc (2 * (encNat p.2).length + 1 + (encNat p.1.length).length + 1) ^ e
          ≤ (2 * S) ^ e := Nat.pow_le_pow_left (by omega) e
        _ = 2 ^ e * S ^ e := mul_pow 2 S e
        _ ≤ 2 ^ e * S ^ max e 1 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (le_max_left e 1))
    have hpow2 : S ≤ S ^ max e 1 := by
      calc S = S ^ 1 := (pow_one S).symm
        _ ≤ S ^ max e 1 := Nat.pow_le_pow_right hS1 (le_max_right e 1)
    have h2e : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have hmul : (64 * 2 ^ e + 64) * (p.1.length + S ^ max e 1 + 1) =
        64 * 2 ^ e * p.1.length + 64 * (2 ^ e * S ^ max e 1) + 64 * 2 ^ e +
          64 * p.1.length + 64 * S ^ max e 1 + 64 := by ring
    split_ifs with hlt
    · have hlt' : p.2 < p.1.length := of_decide_eq_true hlt
      omega
    · omega

/-- Explicit-degree `ComputableInO` evaluation of a De Morgan gate list `evalCode`:
linear in the number of gates times `(input length + gate count + maxGateLen^e + encoded size)`. -/
theorem exists_computableInO_evalCode :
    ∃ e : ℕ, 1 ≤ e ∧
      ComputableInO (fun p : List Bool × List (Op × List ℕ) =>
        evalCode Boolean.interpretation false p.1 p.2)
      (encPair encBits (encList encGate)) encBits
      (fun p => (p.2.length + 1) * (p.1.length + p.2.length +
        (listMax (fun g => (encGate g).length) p.2 + 1) ^ e + (encList encGate p.2).length))
      (fun p => p.1.length + p.2.length +
        (listMax (fun g => (encGate g).length) p.2 + 1) ^ e + (encList encGate p.2).length) := by
  obtain ⟨e, he1, hget⟩ := exists_computableInO_getBitBinary
  obtain ⟨C, hC⟩ := exists_pow_length_encNat_le e
  refine ⟨e, he1, ?_⟩
  let step : List Bool → Op × List ℕ → List Bool := fun vals g =>
    evalCodeStep Boolean.interpretation false (vals, g)
  have hstep : ComputableInO (fun q : List Bool × (Op × List ℕ) => step q.1 q.2)
      (encPair encBits encGate) encBits
      (fun q => q.1.length + (encGate q.2).length +
        ((encGate q.2).length + (encNat q.1.length).length + 1) ^ e)
      (fun q => q.1.length + (encGate q.2).length +
        ((encGate q.2).length + (encNat q.1.length).length + 1) ^ e) := by
    have hvals := ComputableInO.fst encBits encGate
    have hg := ComputableInO.snd encBits encGate
    have hop := (ComputableInO.fst encOp (encList encNat)).comp_linear hg
    have hargs := (ComputableInO.snd encOp (encList encNat)).comp_linear hg
    have hw0 := (ComputableInO.headD' (0 : ℕ) (enc := encNat)).comp' hargs
    have hw1 := (ComputableInO.headD' (0 : ℕ) (enc := encNat)).comp'
      ((ComputableInO.tail' (enc := encNat)).comp' hargs)
    have hemp0 := ComputableInO.isEmpty' hargs
    have hemp1 := ComputableInO.isEmpty' ((ComputableInO.tail' (enc := encNat)).comp' hargs)
    have hb0 := hemp0.ite (.const false) (hget.comp' (hvals.prod hw0))
    have hb1 := hemp1.ite (.const false) (hget.comp' (hvals.prod hw1))
    have htF := ComputableInO.decideEq' (enc := encOp) (.const false) hop
    have htT := ComputableInO.decideEq' (enc := encOp) (.const true) hop
    have htN := ComputableInO.decideEq' (enc := encOp) .not hop
    have htA := ComputableInO.decideEq' (enc := encOp) .and hop
    have hbit := htF.ite (.const false)
      (htT.ite (.const true)
        (htN.ite (ComputableInO.not' hb0)
          (htA.ite (ComputableInO.and' hb0 hb1) (ComputableInO.or' hb0 hb1))))
    have hbit1 := (ComputableInO.of_eq (encIn := encBool) (encMid := encBits)
      fun _ => rfl).comp_linear hbit
    have happ := hvals.bitsAppend' hbit1
    refine (happ.of_enc_eq (g := fun q : List Bool × (Op × List ℕ) => step q.1 q.2)
      fun q => ?_).mono 64 (fun q => ?_) (fun q => ?_)
    · simp only [step, evalCodeStep, encBits_apply]
      congr 1; congr 1
      rcases q with ⟨vals, op, args⟩
      cases op with
      | const b => cases b <;> rfl
      | not =>
        cases args with
        | nil => rfl
        | cons a tl => rfl
      | and =>
        cases args with
        | nil => rfl
        | cons a tl => cases tl <;> rfl
      | or =>
        cases args with
        | nil => rfl
        | cons a tl => cases tl <;> rfl
    all_goals
    · dsimp only [Function.comp_apply]
      have hargs_le : (encList encNat q.2.2).length ≤ (encGate q.2).length := by
        simp only [length_encPair]; omega
      have htl_le : (encList encNat q.2.2.tail).length ≤ (encList encNat q.2.2).length := by
        cases q.2.2 with
        | nil => simp [encList_nil]
        | cons a tl => rw [List.tail_cons, encList_cons, List.length_append]; omega
      have hw0_le : (encNat (q.2.2.headD 0)).length ≤ (encGate q.2).length := by
        cases hq : q.2.2 with
        | nil => simp [encNat_apply]
        | cons a tl =>
          have h1 : (encNat a).length ≤ (encList encNat (a :: tl)).length := by
            rw [encList_cons, List.length_append, length_frame]; omega
          rw [hq] at hargs_le
          exact h1.trans hargs_le
      have hw1_le : (encNat (q.2.2.tail.headD 0)).length ≤ (encGate q.2).length := by
        cases hq : q.2.2 with
        | nil => simp [encNat_apply]
        | cons a tl =>
          cases tl with
          | nil => simp [encNat_apply]
          | cons b tl' =>
            have h1 : (encNat b).length ≤ (encList encNat (b :: tl')).length := by
              rw [encList_cons, List.length_append, length_frame]; omega
            rw [hq] at hargs_le
            rw [hq, List.tail_cons] at htl_le
            exact h1.trans (htl_le.trans hargs_le)
      have hp0 : ((encNat (q.2.2.headD 0)).length + (encNat q.1.length).length + 1) ^ e ≤
          ((encGate q.2).length + (encNat q.1.length).length + 1) ^ e :=
        Nat.pow_le_pow_left (by omega) e
      have hp1 : ((encNat (q.2.2.tail.headD 0)).length + (encNat q.1.length).length + 1) ^ e ≤
          ((encGate q.2).length + (encNat q.1.length).length + 1) ^ e :=
        Nat.pow_le_pow_left (by omega) e
      have hqlen : (encPair encBits encGate q).length =
          2 * q.1.length + 1 + (encGate q.2).length := by
        simp [encBits_apply]
      rw [hqlen]
      split_ifs <;> omega
  have hfold_len : ∀ (x : List Bool) (gs : List (Op × List ℕ)),
      (gs.foldl step x).length = x.length + gs.length := by
    intro x gs
    induction gs generalizing x with
    | nil => simp
    | cons g tl ih =>
      rw [List.foldl_cons, ih]
      simp only [step, evalCodeStep, List.length_append, List.length_cons, List.length_nil]
      omega
  have hpow_split : ∀ a b : ℕ, (a + b + 1) ^ e ≤ 2 ^ e * ((a + 1) ^ e + (b + 1) ^ e) := by
    intro a b
    rcases le_total a b with h | h
    · calc (a + b + 1) ^ e ≤ (2 * (b + 1)) ^ e := Nat.pow_le_pow_left (by omega) e
        _ = 2 ^ e * (b + 1) ^ e := mul_pow 2 (b + 1) e
        _ ≤ 2 ^ e * ((a + 1) ^ e + (b + 1) ^ e) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    · calc (a + b + 1) ^ e ≤ (2 * (a + 1)) ^ e := Nat.pow_le_pow_left (by omega) e
        _ = 2 ^ e * (a + 1) ^ e := mul_pow 2 (a + 1) e
        _ ≤ 2 ^ e * ((a + 1) ^ e + (b + 1) ^ e) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  let K := 2 ^ e * (C + 2) + 4
  have hstep_bnd : ∀ (p : List Bool × List (Op × List ℕ)) (i : ℕ) (hi : i < p.2.length),
      ((p.2.take i).foldl step p.1).length + (encGate p.2[i]).length +
        ((encGate p.2[i]).length + (encNat ((p.2.take i).foldl step p.1).length).length + 1) ^ e ≤
      K * (p.1.length + p.2.length +
        (listMax (fun g => (encGate g).length) p.2 + 1) ^ e + 1) := by
    intro p i hi
    rw [hfold_len, List.length_take_of_le hi.le]
    have hg_le : (encGate p.2[i]).length ≤ listMax (fun g => (encGate g).length) p.2 :=
      le_listMax (f := fun g => (encGate g).length) (List.getElem_mem hi)
    have hlen_nat : (encNat (p.1.length + i)).length ≤ (encNat (p.1.length + p.2.length)).length
        := by
      rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
      exact Nat.size_le_size (by omega)
    have hpowA := hpow_split (listMax (fun g => (encGate g).length) p.2)
      (encNat (p.1.length + p.2.length)).length
    have hpowB : ((encGate p.2[i]).length + (encNat (p.1.length + i)).length + 1) ^ e ≤
        (listMax (fun g => (encGate g).length) p.2 +
          (encNat (p.1.length + p.2.length)).length + 1) ^ e :=
      Nat.pow_le_pow_left (by omega) e
    have hCbound := hC (p.1.length + p.2.length)
    have hg_pow : (encGate p.2[i]).length ≤
        (listMax (fun g => (encGate g).length) p.2 + 1) ^ e := by
      calc (encGate p.2[i]).length ≤ listMax (fun g => (encGate g).length) p.2 + 1 := by omega
        _ = (listMax (fun g => (encGate g).length) p.2 + 1) ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) he1
    have hK_eq : K * (p.1.length + p.2.length +
          (listMax (fun g => (encGate g).length) p.2 + 1) ^ e + 1) =
        2 ^ e * (C * (p.1.length + p.2.length + 1)) +
          2 ^ e * 2 * (p.1.length + p.2.length + 1) +
          2 ^ e * (C + 2) * (listMax (fun g => (encGate g).length) p.2 + 1) ^ e +
          4 * (p.1.length + p.2.length +
            (listMax (fun g => (encGate g).length) p.2 + 1) ^ e + 1) := by
      simp only [K]; ring
    have h1 : 2 ^ e * ((encNat (p.1.length + p.2.length)).length + 1) ^ e ≤
        2 ^ e * (C * (p.1.length + p.2.length + 1)) := Nat.mul_le_mul_left _ hCbound
    have h2 : 2 ^ e * ((listMax (fun g => (encGate g).length) p.2 + 1) ^ e +
          ((encNat (p.1.length + p.2.length)).length + 1) ^ e) =
        2 ^ e * (listMax (fun g => (encGate g).length) p.2 + 1) ^ e +
          2 ^ e * ((encNat (p.1.length + p.2.length)).length + 1) ^ e := by ring
    have h3 : 2 ^ e * (listMax (fun g => (encGate g).length) p.2 + 1) ^ e ≤
        2 ^ e * (C + 2) * (listMax (fun g => (encGate g).length) p.2 + 1) ^ e := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    omega
  have hfold := ComputableInO.foldl (encIn := encPair encBits (encList encGate))
    (encA := encGate) (encL := encList encGate) (encB := encBits)
    (list := fun p : List Bool × List (Op × List ℕ) => p.2)
    (init := fun p => p.1) (step := step)
    (ComputableInO.snd encBits (encList encGate))
    (ComputableInO.fst encBits (encList encGate))
    hstep
    (R := fun p => K * (p.1.length + p.2.length +
      (listMax (fun g => (encGate g).length) p.2 + 1) ^ e + 1))
    (Q := fun p => K * (p.1.length + p.2.length +
      (listMax (fun g => (encGate g).length) p.2 + 1) ^ e + 1))
    (B := fun p => p.1.length + p.2.length)
    hstep_bnd hstep_bnd
    (fun p i hi => by
      simp only [encBits_apply, hfold_len, List.length_take_of_le hi]
      omega)
  refine (hfold.of_enc_eq (g := fun p : List Bool × List (Op × List ℕ) =>
    evalCode Boolean.interpretation false p.1 p.2) fun _ => rfl).mono
    (8 * K + 16) (fun p => ?_) (fun p => ?_)
  · set Gmax := listMax (fun g => (encGate g).length) p.2
    have hplen : (encPair encBits (encList encGate) p).length =
        2 * p.1.length + 1 + (encList encGate p.2).length := by
      simp [encBits_apply]
    rw [hplen]
    set S := p.1.length + p.2.length + (Gmax + 1) ^ e + (encList encGate p.2).length
    have hS1 : 1 ≤ S := by
      have : 1 ≤ (Gmax + 1) ^ e := Nat.one_le_pow _ _ (Nat.succ_pos _)
      omega
    have h2 : K * (p.1.length + p.2.length + (Gmax + 1) ^ e + 1) +
        (p.1.length + p.2.length) + (encList encGate p.2).length ≤ (K + 2) * (S + 1) := by
      have hsub : p.1.length + p.2.length + (Gmax + 1) ^ e + 1 ≤ S + 1 := by omega
      have hmul := Nat.mul_le_mul_left K hsub
      have hr : (K + 2) * (S + 1) = K * (S + 1) + 2 * S + 2 := by ring
      omega
    have h5 : (p.2.length + 1) * (K * (p.1.length + p.2.length + (Gmax + 1) ^ e + 1) +
        (p.1.length + p.2.length) + (encList encGate p.2).length) ≤
        (K + 2) * ((p.2.length + 1) * S) + (K + 2) * (p.2.length + 1) := by
      calc _ ≤ (p.2.length + 1) * ((K + 2) * (S + 1)) := Nat.mul_le_mul_left _ h2
        _ = (K + 2) * ((p.2.length + 1) * S) + (K + 2) * (p.2.length + 1) := by ring
    have h4 : p.2.length + 1 ≤ (p.2.length + 1) * S := Nat.le_mul_of_pos_right _ hS1
    have h4m := Nat.mul_le_mul_left (K + 2) h4
    have h6 : S ≤ (p.2.length + 1) * S := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hRHS : (8 * K + 16) * ((p.2.length + 1) * S + 1) =
        8 * (K * ((p.2.length + 1) * S)) + 16 * ((p.2.length + 1) * S) + 8 * K + 16 := by ring
    have hLHS : (K + 2) * ((p.2.length + 1) * S) =
        K * ((p.2.length + 1) * S) + 2 * ((p.2.length + 1) * S) := by ring
    omega
  · set Gmax := listMax (fun g => (encGate g).length) p.2
    have hplen : (encPair encBits (encList encGate) p).length =
        2 * p.1.length + 1 + (encList encGate p.2).length := by
      simp [encBits_apply]
    rw [hplen]
    set S := p.1.length + p.2.length + (Gmax + 1) ^ e + (encList encGate p.2).length
    have hsub : p.1.length + p.2.length + (Gmax + 1) ^ e + 1 ≤ S + 1 := by omega
    have hmul := Nat.mul_le_mul_left K hsub
    have hRHS : (8 * K + 16) * (S + 1) = 8 * (K * (S + 1)) + 16 * S + 16 := by ring
    omega

/-- Explicit-degree `ComputableInO` evaluation of a single output wire `evalOutput x gates out`. -/
theorem exists_computableInO_evalOutput :
    ∃ e : ℕ, 1 ≤ e ∧
      ComputableInO (fun p : (List Bool × List (Op × List ℕ)) × ℕ =>
        Boolean.evalOutput p.1.1 p.1.2 p.2)
      (encPair (encPair encBits (encList encGate)) encNat) encBool
      (fun p => (p.1.2.length + 1) * (p.1.1.length + p.1.2.length +
          (listMax (fun g => (encGate g).length) p.1.2 + 1) ^ e +
          (encList encGate p.1.2).length) +
        ((encNat p.2).length + 1) ^ e)
      (fun p => p.1.1.length + p.1.2.length +
        (listMax (fun g => (encGate g).length) p.1.2 + 1) ^ e +
        (encList encGate p.1.2).length + ((encNat p.2).length + 1) ^ e) := by
  obtain ⟨e₁, he₁, heval⟩ := exists_computableInO_evalCode
  obtain ⟨e₂, he₂, hget⟩ := exists_computableInO_getBitBinary
  let e := max e₁ e₂
  obtain ⟨C, hC⟩ := exists_pow_length_encNat_le e₂
  refine ⟨e, le_trans he₁ (le_max_left _ _), ?_⟩
  have hcode := heval.comp' (ComputableInO.fst (encPair encBits (encList encGate)) encNat)
  have hout := ComputableInO.snd (encPair encBits (encList encGate)) encNat
  have h := hget.comp' (hcode.prod hout)
  have heval_len : ∀ (x : List Bool) (gs : List (Op × List ℕ)),
      (evalCode Boolean.interpretation false x gs).length = x.length + gs.length := by
    intro x gs
    induction gs generalizing x with
    | nil => simp [evalCode]
    | cons g tl ih =>
      simp only [evalCode, List.foldl_cons] at ih ⊢
      rw [ih]
      simp [evalCodeStep]; omega
  have hpow_split : ∀ a b : ℕ, (a + b + 1) ^ e₂ ≤ 2 ^ e₂ * ((a + 1) ^ e₂ + (b + 1) ^ e₂) := by
    intro a b
    rcases le_total a b with h | h
    · calc (a + b + 1) ^ e₂ ≤ (2 * (b + 1)) ^ e₂ := Nat.pow_le_pow_left (by omega) e₂
        _ = 2 ^ e₂ * (b + 1) ^ e₂ := mul_pow 2 (b + 1) e₂
        _ ≤ 2 ^ e₂ * ((a + 1) ^ e₂ + (b + 1) ^ e₂) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    · calc (a + b + 1) ^ e₂ ≤ (2 * (a + 1)) ^ e₂ := Nat.pow_le_pow_left (by omega) e₂
        _ = 2 ^ e₂ * (a + 1) ^ e₂ := mul_pow 2 (a + 1) e₂
        _ ≤ 2 ^ e₂ * ((a + 1) ^ e₂ + (b + 1) ^ e₂) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  let K := 2 ^ e₂ * (C + 2) + 16
  refine (h.of_enc_eq fun _ => rfl).mono K (fun p => ?_) (fun p => ?_)
  · dsimp only
    set Gmax := listMax (fun g => (encGate g).length) p.1.2
    rw [heval_len]
    have hplen : (encPair (encPair encBits (encList encGate)) encNat p).length =
        2 * (2 * p.1.1.length + 1 + (encList encGate p.1.2).length) + 1 + (encNat p.2).length := by
      simp [encBits_apply]
    rw [hplen]
    set S := p.1.1.length + p.1.2.length + (Gmax + 1) ^ e + (encList encGate p.1.2).length
    set T := (p.1.2.length + 1) * S
    set P := ((encNat p.2).length + 1) ^ e
    have hpow1 : (Gmax + 1) ^ e₁ ≤ (Gmax + 1) ^ e :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left e₁ e₂)
    have hpow2 : ((encNat p.2).length + 1) ^ e₂ ≤ P :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right e₁ e₂)
    have hpow3 := hpow_split (encNat p.2).length (encNat (p.1.1.length + p.1.2.length)).length
    have hCbound := hC (p.1.1.length + p.1.2.length)
    have hnat_le : (encNat p.2).length ≤ P := by
      calc (encNat p.2).length ≤ (encNat p.2).length + 1 := Nat.le_succ _
        _ = ((encNat p.2).length + 1) ^ 1 := (pow_one _).symm
        _ ≤ P := Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans he₁ (le_max_left _ _))
    have hmul_le : (p.1.2.length + 1) * (p.1.1.length + p.1.2.length +
          (Gmax + 1) ^ e₁ + (encList encGate p.1.2).length) ≤ T :=
      Nat.mul_le_mul_left _ (by omega)
    have hST : S ≤ T := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hmul_c : 2 ^ e₂ * ((encNat p.2).length + 1) ^ e₂ ≤ 2 ^ e₂ * P :=
      Nat.mul_le_mul_left _ hpow2
    have hmul_c2 : 2 ^ e₂ * ((encNat (p.1.1.length + p.1.2.length)).length + 1) ^ e₂ ≤
        2 ^ e₂ * (C * (T + 1)) :=
      Nat.mul_le_mul_left _ (hCbound.trans (Nat.mul_le_mul_left C (by omega)))
    have h2e_split : 2 ^ e₂ * (((encNat p.2).length + 1) ^ e₂ +
          ((encNat (p.1.1.length + p.1.2.length)).length + 1) ^ e₂) =
        2 ^ e₂ * ((encNat p.2).length + 1) ^ e₂ +
          2 ^ e₂ * ((encNat (p.1.1.length + p.1.2.length)).length + 1) ^ e₂ := by ring
    have hRHS : K * (T + P + 1) =
        2 ^ e₂ * (C * (T + 1)) + 2 ^ e₂ * C * P + 2 * 2 ^ e₂ * T + 2 * 2 ^ e₂ * P +
        2 * 2 ^ e₂ + 16 * T + 16 * P + 16 := by simp only [K]; ring
    have h2eP : 2 * 2 ^ e₂ * P = 2 ^ e₂ * P + 2 ^ e₂ * P := by ring
    omega
  · dsimp only
    set Gmax := listMax (fun g => (encGate g).length) p.1.2
    rw [heval_len]
    have hplen : (encPair (encPair encBits (encList encGate)) encNat p).length =
        2 * (2 * p.1.1.length + 1 + (encList encGate p.1.2).length) + 1 + (encNat p.2).length := by
      simp [encBits_apply]
    rw [hplen]
    set S := p.1.1.length + p.1.2.length + (Gmax + 1) ^ e + (encList encGate p.1.2).length
    set P := ((encNat p.2).length + 1) ^ e
    have hpow1 : (Gmax + 1) ^ e₁ ≤ (Gmax + 1) ^ e :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left e₁ e₂)
    have hpow2 : ((encNat p.2).length + 1) ^ e₂ ≤ P :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right e₁ e₂)
    have hpow3 := hpow_split (encNat p.2).length (encNat (p.1.1.length + p.1.2.length)).length
    have hCbound := hC (p.1.1.length + p.1.2.length)
    have hnat_le : (encNat p.2).length ≤ P := by
      calc (encNat p.2).length ≤ (encNat p.2).length + 1 := Nat.le_succ _
        _ = ((encNat p.2).length + 1) ^ 1 := (pow_one _).symm
        _ ≤ P := Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans he₁ (le_max_left _ _))
    have hmul_c : 2 ^ e₂ * ((encNat p.2).length + 1) ^ e₂ ≤ 2 ^ e₂ * P :=
      Nat.mul_le_mul_left _ hpow2
    have hmul_c2 : 2 ^ e₂ * ((encNat (p.1.1.length + p.1.2.length)).length + 1) ^ e₂ ≤
        2 ^ e₂ * (C * (S + 1)) :=
      Nat.mul_le_mul_left _ (hCbound.trans (Nat.mul_le_mul_left C (by omega)))
    have h2e_split : 2 ^ e₂ * (((encNat p.2).length + 1) ^ e₂ +
          ((encNat (p.1.1.length + p.1.2.length)).length + 1) ^ e₂) =
        2 ^ e₂ * ((encNat p.2).length + 1) ^ e₂ +
          2 ^ e₂ * ((encNat (p.1.1.length + p.1.2.length)).length + 1) ^ e₂ := by ring
    have hRHS : K * (S + P + 1) =
        2 ^ e₂ * (C * (S + 1)) + 2 ^ e₂ * C * P + 2 * 2 ^ e₂ * S + 2 * 2 ^ e₂ * P +
        2 * 2 ^ e₂ + 16 * S + 16 * P + 16 := by simp only [K]; ring
    have h2eP : 2 * 2 ^ e₂ * P = 2 ^ e₂ * P + 2 ^ e₂ * P := by ring
    omega


end Papers.arxiv_2602_19934
