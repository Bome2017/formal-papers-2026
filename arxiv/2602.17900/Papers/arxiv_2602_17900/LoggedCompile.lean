module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Duarte Melo, "Symfrog-512:
   High-Capacity Sponge-Based AEAD Cipher (1024-bit State)", arXiv:2602.17900,
   https://arxiv.org/abs/2602.17900, DOI: https://doi.org/10.5281/zenodo.18705686. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2602_17900.DeferredBounds
public import Papers.arxiv_2602_17900.IdealModel
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith

/-!
# Raw Deferred-Sampling Schedules and Logged Real Compilation

This module defines the list-indexed internal call schedules (`RawInputSpec`, `RawCallSpec`,
`HasRawCollision`) and deferred state sampler (`sampleVals`) that bridge the adaptive ideal
transcript oracle to `DeferredBounds.HasScheduleCollision`, together with `compileRealLogged`,
which augments `compileReal` with a pure chronological accumulator of internal sponge output states.

## Main definitions

* `Papers.arxiv_2602_17900.RawInputSpec`, `RawCallSpec`, `CallsClosed`, `toCallSchedule`,
  `HasRawCollision`, `sampleVals`: list-based schedule representation and deferred state sampler.
* `Papers.arxiv_2602_17900.querySymfrogEncryptLogged`, `compileRealLogged`,
  `runTranscriptStates`: real compilation tracking all intermediate sponge states.

## Main results

* `Papers.arxiv_2602_17900.sampleVals_eq_map_uniform`,
  `Papers.arxiv_2602_17900.hasRawCollision_iff_hasScheduleCollision`: exact equivalence with
  `DeferredBounds.HasScheduleCollision` over `Key × (Fin m → State)`.
* `Papers.arxiv_2602_17900.hasRawCollision_append_singleton_iff`: single-step bad-event
  characterization under internal call extension.
* `Papers.arxiv_2602_17900.interpret_compileRealLogged_map`,
  `Papers.arxiv_2602_17900.isQueryBounded_compileRealLogged`,
  `Papers.arxiv_2602_17900.interpret_evalPerm_querySymfrogEncryptLogged`: exact projection,
  query-budget preservation, and `runTranscriptStates` correspondence under `evalPerm π`.
-/

public section

namespace Papers.arxiv_2602_17900

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.RandomPermutation
open scoped ENNReal

/-! ### List-based internal call specs, deferred sampling, and raw collisions -/

/-- List-indexed internal input specification using a natural-number predecessor index. -/
inductive RawInputSpec where
  /-- Keyed initialization call `InitInput(K, nonce)`. -/
  | init (nonce : Nonce)
  /-- Chained sponge absorption/finalization step from call `pred` with `(blk, ds)`. -/
  | chain (pred : ℕ) (blk : Rate) (ds : Byte)
  deriving DecidableEq

/-- List-indexed internal call specification. -/
@[ext] structure RawCallSpec where
  /-- Input construction rule (`init` or `chain`). -/
  input : RawInputSpec
  /-- Observed `outputTransform` rate if leaked, or `none` if unobserved. -/
  observedOut : Option Rate
  deriving DecidableEq

/-- Every chained call at index `i` points strictly backwards (`p < i`). -/
@[expose] def CallsClosed (raws : List RawCallSpec) : Prop :=
  ∀ i (hi : i < raws.length) p blk ds, (raws[i]'hi).input = .chain p blk ds → p < i

/-- Convert a closed list of `RawCallSpec`s to a `Fin m`-indexed `InternalCallSpec` schedule. -/
@[expose] def toCallSchedule (raws : List RawCallSpec) (hclosed : CallsClosed raws) :
    Fin raws.length → InternalCallSpec raws.length := fun a ↦
  let spec := raws[a.val]'a.isLt
  match h : spec.input with
  | .init n => ⟨.init n, spec.observedOut⟩
  | .chain p blk ds =>
    ⟨.chain ⟨p, Nat.lt_trans (hclosed a.val a.isLt p blk ds h) a.isLt⟩ blk ds, spec.observedOut⟩

/-- Reconstruct the 1024-bit output state of a raw internal call from its uniform draw `u`. -/
@[expose] def evalOutputRaw (spec : RawCallSpec) (u : State) : State :=
  match spec.observedOut with
  | none => u
  | some z => (outputTransformInv u.2 z, u.2)

/-- `evalOutputRaw` on an unobserved call returns `u`. -/
theorem evalOutputRaw_of_none {spec : RawCallSpec} (h : spec.observedOut = none) (u : State) :
    evalOutputRaw spec u = u := by
  simp [evalOutputRaw, h]

/-- `evalOutputRaw` on an explicitly unobserved `RawCallSpec` returns `u`. -/
@[simp] theorem evalOutputRaw_none (inp : RawInputSpec) (u : State) :
    evalOutputRaw ⟨inp, none⟩ u = u := rfl

/-- `evalOutputRaw` on an observed call reconstructs the pre-output rate. -/
theorem evalOutputRaw_of_some {spec : RawCallSpec} {z : Rate}
    (h : spec.observedOut = some z) (u : State) :
    evalOutputRaw spec u = (outputTransformInv u.2 z, u.2) := by
  simp [evalOutputRaw, h]

/-- `evalOutputRaw` on an explicitly observed `RawCallSpec` reconstructs the pre-output rate. -/
@[simp] theorem evalOutputRaw_some (inp : RawInputSpec) (z : Rate) (u : State) :
    evalOutputRaw ⟨inp, some z⟩ u = (outputTransformInv u.2 z, u.2) := rfl

/-- Compute the 1024-bit input of a raw internal call from key `k` and prior output list `vals`. -/
@[expose] def evalInputRaw (iv : IV) (k : Key) (vals : List State) (inp : RawInputSpec) : State :=
  match inp with
  | .init n => initInput iv k n
  | .chain p blk ds =>
    let prev := vals.getD p (zeroBytes 64, zeroBytes 64)
    (fixedBytesXor prev.1 blk, applyDS ds prev.2)

/-- Evaluation of `evalInputRaw` on an `Init` call. -/
@[simp] theorem evalInputRaw_init (iv : IV) (k : Key) (vals : List State) (n : Nonce) :
    evalInputRaw iv k vals (.init n) = initInput iv k n := rfl

/-- Evaluation of `evalInputRaw` on a chained absorption call. -/
@[simp] theorem evalInputRaw_chain (iv : IV) (k : Key) (vals : List State)
    (p : ℕ) (blk : Rate) (ds : Byte) :
    evalInputRaw iv k vals (.chain p blk ds) =
      let prev := vals.getD p (zeroBytes 64, zeroBytes 64)
      (fixedBytesXor prev.1 blk, applyDS ds prev.2) := rfl

/-- Direct-vs-internal collision predicate on list-indexed schedules. -/
@[expose] def DirectPairRaw (iv : IV) (k : Key) (raws : List RawCallSpec) (vals : List State)
    (d : DirectLogEntry) (a : ℕ) (ha : a < raws.length) : Prop :=
  if a < d.internalBefore then
    match d.query with
    | .forward x => evalInputRaw iv k vals (raws[a]'ha).input = x
    | .inverse y => vals.getD a (zeroBytes 64, zeroBytes 64) = y
  else
    evalInputRaw iv k vals (raws[a]'ha).input = d.entry.1

/-- Characterization of `DirectPairRaw`. -/
theorem directPairRaw_iff (iv : IV) (k : Key) (raws : List RawCallSpec) (vals : List State)
    (d : DirectLogEntry) (a : ℕ) (ha : a < raws.length) :
    DirectPairRaw iv k raws vals d a ha ↔
      if a < d.internalBefore then
        match d.query with
        | .forward x => evalInputRaw iv k vals (raws[a]'ha).input = x
        | .inverse y => vals.getD a (zeroBytes 64, zeroBytes 64) = y
      else
        evalInputRaw iv k vals (raws[a]'ha).input = d.entry.1 := Iff.rfl

/-- Full raw schedule collision predicate under key `k` and output list `vals`. -/
@[expose] def HasRawCollision (iv : IV) (k : Key) (directs : List DirectLogEntry)
    (raws : List RawCallSpec) (vals : List State) : Prop :=
  (∃ d ∈ directs, ∃ (a : ℕ) (ha : a < raws.length), DirectPairRaw iv k raws vals d a ha) ∨
    (∃ (a b : ℕ) (ha : a < raws.length) (hb : b < raws.length),
      a < b ∧
        evalInputRaw iv k vals (raws[a]'ha).input = evalInputRaw iv k vals (raws[b]'hb).input)

/-- Every logged direct query occurred at or before the current internal call count `m`. -/
@[expose] def DirectsBounded (directs : List DirectLogEntry) (m : ℕ) : Prop :=
  ∀ d ∈ directs, d.internalBefore ≤ m

/-- Deferred independent uniform sampling of internal output states for a call-spec list. -/
@[expose] noncomputable def sampleVals : List RawCallSpec → PMF (List State)
  | [] => PMF.pure []
  | spec :: rest =>
    (PMF.uniformOfFintype State).bind fun u ↦
      (sampleVals rest).map fun vs ↦ evalOutputRaw spec u :: vs

/-- Base case of `sampleVals`. -/
theorem sampleVals_nil : sampleVals [] = PMF.pure [] := rfl

/-- Cons step of `sampleVals`. -/
theorem sampleVals_cons (spec : RawCallSpec) (rest : List RawCallSpec) :
    sampleVals (spec :: rest) =
      (PMF.uniformOfFintype State).bind fun u ↦
        (sampleVals rest).map fun vs ↦ evalOutputRaw spec u :: vs := rfl

/-- Helper lemma converting `List.getD` at an in-bounds index to `l[i]`. -/
theorem list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- `sampleVals` splits over list concatenation. -/
theorem sampleVals_append (l₁ l₂ : List RawCallSpec) :
    sampleVals (l₁ ++ l₂) =
      (sampleVals l₁).bind fun vs₁ ↦ (sampleVals l₂).map fun vs₂ ↦ vs₁ ++ vs₂ := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, sampleVals, PMF.pure_bind]
    exact (PMF.map_id (sampleVals l₂)).symm
  | cons spec rest ih =>
    simp only [List.cons_append, sampleVals, ih, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
      PMF.map_comp, Function.comp_def]

/-- `sampleVals` on a singleton list maps a single uniform state through `evalOutputRaw`. -/
theorem sampleVals_singleton (spec : RawCallSpec) :
    sampleVals [spec] = (PMF.uniformOfFintype State).map fun u ↦ [evalOutputRaw spec u] := by
  simp only [sampleVals, PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  rfl

/-- Every list in the support of `sampleVals raws` has length `raws.length`. -/
theorem length_of_mem_support_sampleVals {raws : List RawCallSpec} {vals : List State}
    (hmem : vals ∈ (sampleVals raws).support) : vals.length = raws.length := by
  induction raws generalizing vals with
  | nil =>
    simp only [sampleVals, PMF.support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    rfl
  | cons spec rest ih =>
    simp only [sampleVals, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨u, _, vs, hvs, rfl⟩
    simp only [List.length_cons, ih hvs]

/-- `sampleVals raws` equals the pushforward of `PMF.uniformOfFintype (Fin raws.length → State)`. -/
theorem sampleVals_eq_map_uniform (raws : List RawCallSpec) :
    sampleVals raws =
      (PMF.uniformOfFintype (Fin raws.length → State)).map fun U ↦
        List.ofFn fun a : Fin raws.length ↦ evalOutputRaw (raws[a.val]'a.isLt) (U a) := by
  induction raws with
  | nil =>
    have hmap :
        (PMF.uniformOfFintype (Fin 0 → State)).map (fun _ : Fin 0 → State ↦ ([] : List State)) =
          PMF.pure [] := by
      rw [← PMF.bind_pure_comp]
      exact PMF.bind_const (PMF.uniformOfFintype (Fin 0 → State)) (PMF.pure [])
    simpa only [sampleVals, List.length_nil, List.ofFn_zero] using hmap.symm
  | cons spec rest ih =>
    let e : State × (Fin rest.length → State) ≃ (Fin (rest.length + 1) → State) :=
      { toFun := fun (u, U) ↦ Fin.cons u U
        invFun := fun V ↦ (V 0, fun i ↦ V i.succ)
        left_inv := fun (u, U) ↦ by
          ext <;> simp [Fin.cons]
        right_inv := fun V ↦ by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp [Fin.cons] }
    have hprod :
        PMF.uniformOfFintype (Fin (rest.length + 1) → State) =
          (PMF.uniformOfFintype State).bind fun u ↦
            (PMF.uniformOfFintype (Fin rest.length → State)).map fun U ↦ e (u, U) := by
      rw [uniformOfFintype_bind_map]
      exact (uniformOfFintype_map_equiv e).symm
    change sampleVals (spec :: rest) =
      (PMF.uniformOfFintype (Fin (rest.length + 1) → State)).map fun U ↦
        List.ofFn fun a : Fin (rest.length + 1) ↦ evalOutputRaw ((spec :: rest)[a.val]'a.isLt) (U a)
    rw [hprod, PMF.map_bind]
    simp only [sampleVals, ih, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun u ↦ ?_)
    refine congrArg (fun f ↦ (PMF.uniformOfFintype (Fin rest.length → State)).map f) ?_
    funext U
    rw [List.ofFn_succ]
    simp [e, Fin.cons]

/-- `toCallSchedule` preserves the `observedOut` field at every index. -/
theorem toCallSchedule_observedOut (raws : List RawCallSpec) (hclosed : CallsClosed raws)
    (a : Fin raws.length) :
    (toCallSchedule raws hclosed a).observedOut = (raws[a.val]'a.isLt).observedOut := by
  dsimp only [toCallSchedule]
  split <;> rfl

/-- Characterization of `.init` inputs under `toCallSchedule`. -/
theorem toCallSchedule_input_eq_init_iff (raws : List RawCallSpec) (hclosed : CallsClosed raws)
    (a : Fin raws.length) (n : Nonce) :
    (toCallSchedule raws hclosed a).input = .init n ↔ (raws[a.val]'a.isLt).input = .init n := by
  dsimp only [toCallSchedule]
  split
  · rename_i n' hn'
    simp [hn']
  · rename_i p blk ds hp
    simp [hp]

/-- Characterization of `.chain` inputs under `toCallSchedule`. -/
theorem toCallSchedule_input_eq_chain_iff (raws : List RawCallSpec) (hclosed : CallsClosed raws)
    (a : Fin raws.length) (p : Fin raws.length) (blk : Rate) (ds : Byte) :
    (toCallSchedule raws hclosed a).input = .chain p blk ds ↔
      (raws[a.val]'a.isLt).input = .chain p.val blk ds := by
  dsimp only [toCallSchedule]
  split
  · rename_i n hn
    simp [hn]
  · rename_i p' blk' ds' hp'
    simp only [hp', InternalInputSpec.chain.injEq, RawInputSpec.chain.injEq, Fin.ext_iff]

private theorem evalOutput_toCallSchedule (raws : List RawCallSpec) (hclosed : CallsClosed raws)
    (a : Fin raws.length) (u : State) :
    evalOutput (toCallSchedule raws hclosed a) u = evalOutputRaw (raws[a.val]'a.isLt) u := by
  cases h : (raws[a.val]'a.isLt).observedOut with
  | none =>
    rw [evalOutput_of_none ((toCallSchedule_observedOut raws hclosed a).trans h),
      evalOutputRaw_of_none h]
  | some z =>
    rw [evalOutput_of_some ((toCallSchedule_observedOut raws hclosed a).trans h),
      evalOutputRaw_of_some h]

private theorem evalInputRaw_ofFn_eq_evalInput (iv : IV) (raws : List RawCallSpec)
    (hclosed : CallsClosed raws) (k : Key) (U : Fin raws.length → State) (a : Fin raws.length) :
    evalInputRaw iv k
        (List.ofFn fun i : Fin raws.length ↦ evalOutputRaw (raws[i.val]'i.isLt) (U i))
        (raws[a.val]'a.isLt).input =
      evalInput iv (toCallSchedule raws hclosed) k U a := by
  cases h : (raws[a.val]'a.isLt).input with
  | init n =>
    rw [evalInputRaw_init,
      evalInput_of_init iv (toCallSchedule raws hclosed) k U a
        ((toCallSchedule_input_eq_init_iff raws hclosed a n).mpr h)]
  | chain p blk ds =>
    have hp_lt : p < raws.length := Nat.lt_trans (hclosed a.val a.isLt p blk ds h) a.isLt
    rw [evalInputRaw_chain,
      evalInput_of_chain iv (toCallSchedule raws hclosed) k U a
        ((toCallSchedule_input_eq_chain_iff raws hclosed a ⟨p, hp_lt⟩ blk ds).mpr h)]
    have hget : (List.ofFn fun i : Fin raws.length ↦
        evalOutputRaw (raws[i.val]'i.isLt) (U i)).getD p (zeroBytes 64, zeroBytes 64) =
        evalOutput (toCallSchedule raws hclosed ⟨p, hp_lt⟩) (U ⟨p, hp_lt⟩) := by
      rw [list_getD_eq_getElem _ _ _ (by simp [hp_lt]), List.getElem_ofFn,
        evalOutput_toCallSchedule]
    dsimp only
    rw [hget]

/-- `HasRawCollision` on deferred draws agrees with `DeferredBounds.HasScheduleCollision`. -/
theorem hasRawCollision_iff_hasScheduleCollision (iv : IV) (raws : List RawCallSpec)
    (hclosed : CallsClosed raws) (directs : List DirectLogEntry) (k : Key)
    (U : Fin raws.length → State) :
    HasRawCollision iv k directs raws
        (List.ofFn fun i : Fin raws.length ↦ evalOutputRaw (raws[i.val]'i.isLt) (U i)) ↔
      HasScheduleCollision iv (toCallSchedule raws hclosed) directs k U := by
  let vals := List.ofFn fun i : Fin raws.length ↦ evalOutputRaw (raws[i.val]'i.isLt) (U i)
  have hdp : ∀ d (a : Fin raws.length),
      DirectPairRaw iv k raws vals d a.val a.isLt ↔
        DirectPairEvent iv (toCallSchedule raws hclosed) d a (k, U) := fun d a ↦ by
    rw [directPairRaw_iff, directPairEvent_iff]
    split_ifs with hlt
    · cases d.query with
      | forward x =>
        rw [evalInputRaw_ofFn_eq_evalInput]
      | inverse y =>
        have hget : vals.getD a.val (zeroBytes 64, zeroBytes 64) =
            evalOutput (toCallSchedule raws hclosed a) (U a) := by
          rw [list_getD_eq_getElem _ _ _ (by simp [vals]), List.getElem_ofFn,
            evalOutput_toCallSchedule]
        rw [hget]
    · rw [evalInputRaw_ofFn_eq_evalInput]
  constructor
  · rintro (⟨d, hd, a, ha, hpair⟩ | ⟨a, b, ha, hb, hlt, heq⟩)
    · exact Or.inl ⟨d, hd, ⟨a, ha⟩, (hdp d ⟨a, ha⟩).mp hpair⟩
    · refine Or.inr ⟨⟨a, ha⟩, ⟨b, hb⟩, hlt, ?_⟩
      change evalInput iv (toCallSchedule raws hclosed) k U ⟨a, ha⟩ =
        evalInput iv (toCallSchedule raws hclosed) k U ⟨b, hb⟩
      rw [← evalInputRaw_ofFn_eq_evalInput, ← evalInputRaw_ofFn_eq_evalInput]
      exact heq
  · rintro (⟨d, hd, a, hpair⟩ | ⟨a, b, hlt, heq⟩)
    · exact Or.inl ⟨d, hd, a.val, a.isLt, (hdp d a).mpr hpair⟩
    · refine Or.inr ⟨a.val, b.val, a.isLt, b.isLt, hlt, ?_⟩
      rw [evalInputRaw_ofFn_eq_evalInput, evalInputRaw_ofFn_eq_evalInput]
      exact heq

/-- `evalInputRaw` is invariant under appending states beyond all referenced predecessors. -/
theorem evalInputRaw_append_of_lt (iv : IV) (k : Key) (vals extra : List State)
    (inp : RawInputSpec) (hinp : ∀ p blk ds, inp = .chain p blk ds → p < vals.length) :
    evalInputRaw iv k (vals ++ extra) inp = evalInputRaw iv k vals inp := by
  cases inp with
  | init n => rfl
  | chain p blk ds =>
    have hp : p < vals.length := hinp p blk ds rfl
    simp only [evalInputRaw]
    have hget : (vals ++ extra).getD p (zeroBytes 64, zeroBytes 64) =
        vals.getD p (zeroBytes 64, zeroBytes 64) := by
      rw [list_getD_eq_getElem _ _ _ (by simp; omega), list_getD_eq_getElem _ _ _ hp,
        List.getElem_append_left hp]
    rw [hget]

/-- `HasRawCollision` is monotonic under prepending a direct query. -/
theorem hasRawCollision_cons_direct (iv : IV) (k : Key) (d : DirectLogEntry)
    (directs : List DirectLogEntry) (raws : List RawCallSpec) (vals : List State)
    (h : HasRawCollision iv k directs raws vals) :
    HasRawCollision iv k (d :: directs) raws vals := by
  rcases h with ⟨d', hd', a, ha, hpair⟩ | h2
  · exact Or.inl ⟨d', List.mem_cons_of_mem d hd', a, ha, hpair⟩
  · exact Or.inr h2

/-- `HasRawCollision` is monotonic under appending internal calls and their outputs. -/
theorem hasRawCollision_append_raw (iv : IV) (k : Key) (directs : List DirectLogEntry)
    (raws extraSpecs : List RawCallSpec) (vals extraVals : List State)
    (hclosed : CallsClosed raws) (hlen : vals.length = raws.length)
    (h : HasRawCollision iv k directs raws vals) :
    HasRawCollision iv k directs (raws ++ extraSpecs) (vals ++ extraVals) := by
  have heval : ∀ (a : ℕ) (ha : a < raws.length),
      evalInputRaw iv k (vals ++ extraVals)
          ((raws ++ extraSpecs)[a]'(by simp; omega)).input =
        evalInputRaw iv k vals (raws[a]'ha).input := fun a ha ↦ by
    rw [List.getElem_append_left ha]
    exact evalInputRaw_append_of_lt iv k vals extraVals _ fun p blk ds hp ↦ by
      have := hclosed a ha p blk ds hp
      omega
  rcases h with ⟨d, hd, a, ha, hpair⟩ | ⟨a, b, ha, hb, hlt, heq⟩
  · refine Or.inl ⟨d, hd, a, by simp; omega, ?_⟩
    unfold DirectPairRaw at hpair ⊢
    split_ifs at hpair ⊢ with hlt
    · cases hq : d.query with
      | forward x =>
        rw [hq] at hpair
        simpa only [heval a ha] using hpair
      | inverse y =>
        rw [hq] at hpair
        have ha' : a < vals.length := by omega
        have hget : (vals ++ extraVals).getD a (zeroBytes 64, zeroBytes 64) =
            vals.getD a (zeroBytes 64, zeroBytes 64) := by
          rw [list_getD_eq_getElem _ _ _ (by simp; omega), list_getD_eq_getElem _ _ _ ha',
            List.getElem_append_left ha']
        simpa only [hget] using hpair
    · rw [heval a ha]
      exact hpair
  · refine Or.inr ⟨a, b, by simp; omega, by simp; omega, hlt, ?_⟩
    rw [heval a ha, heval b hb]
    exact heq

/-- Characterization of `HasRawCollision` after appending a single raw internal call. -/
theorem hasRawCollision_append_singleton_iff (iv : IV) (k : Key) (directs : List DirectLogEntry)
    (raws : List RawCallSpec) (vals : List State) (spec : RawCallSpec) (v : State)
    (hclosed : CallsClosed raws) (hdir : DirectsBounded directs raws.length)
    (hlen : vals.length = raws.length)
    (hinp : ∀ p blk ds, spec.input = .chain p blk ds → p < raws.length) :
    HasRawCollision iv k directs (raws ++ [spec]) (vals ++ [v]) ↔
      HasRawCollision iv k directs raws vals ∨
        (∃ d ∈ directs, evalInputRaw iv k vals spec.input = d.entry.1) ∨
        (∃ (a : ℕ) (ha : a < raws.length),
          evalInputRaw iv k vals (raws[a]'ha).input = evalInputRaw iv k vals spec.input) := by
  have heval_old : ∀ (a : ℕ) (ha : a < raws.length),
      evalInputRaw iv k (vals ++ [v]) ((raws ++ [spec])[a]'(by simp; omega)).input =
        evalInputRaw iv k vals (raws[a]'ha).input := fun a ha ↦ by
    rw [List.getElem_append_left ha]
    exact evalInputRaw_append_of_lt iv k vals [v] _ fun p blk ds hp ↦ by
      have := hclosed a ha p blk ds hp
      omega
  have heval_new :
      evalInputRaw iv k (vals ++ [v]) ((raws ++ [spec])[raws.length]'(by simp)).input =
        evalInputRaw iv k vals spec.input := by
    rw [List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact evalInputRaw_append_of_lt iv k vals [v] spec.input fun p blk ds hp ↦ by
      have := hinp p blk ds hp
      omega
  constructor
  · rintro (⟨d, hd, a, ha, hpair⟩ | ⟨a, b, ha, hb, hlt, heq⟩)
    · rw [List.length_append, List.length_singleton] at ha
      by_cases halt : a < raws.length
      · refine Or.inl (Or.inl ⟨d, hd, a, halt, ?_⟩)
        unfold DirectPairRaw at hpair ⊢
        split_ifs at hpair ⊢ with hdb
        · cases hq : d.query with
          | forward x =>
            rw [hq] at hpair
            simpa only [heval_old a halt] using hpair
          | inverse y =>
            rw [hq] at hpair
            have ha' : a < vals.length := by omega
            have hget : (vals ++ [v]).getD a (zeroBytes 64, zeroBytes 64) =
                vals.getD a (zeroBytes 64, zeroBytes 64) := by
              rw [list_getD_eq_getElem _ _ _ (by simp; omega), list_getD_eq_getElem _ _ _ ha',
                List.getElem_append_left ha']
            simpa only [hget] using hpair
        · rw [← heval_old a halt]
          exact hpair
      · have haeq : a = raws.length := by omega
        subst haeq
        have hnotlt : ¬ (raws.length < d.internalBefore) := Nat.not_lt.mpr (hdir d hd)
        unfold DirectPairRaw at hpair
        simp only [hnotlt, ↓reduceIte, heval_new] at hpair
        exact Or.inr (Or.inl ⟨d, hd, hpair⟩)
    · rw [List.length_append, List.length_singleton] at hb
      have halt : a < raws.length := by omega
      by_cases hblt : b < raws.length
      · refine Or.inl (Or.inr ⟨a, b, halt, hblt, hlt, ?_⟩)
        rw [← heval_old a halt, ← heval_old b hblt]
        exact heq
      · have hbeq : b = raws.length := by omega
        subst hbeq
        rw [heval_old a halt, heval_new] at heq
        exact Or.inr (Or.inr ⟨a, halt, heq⟩)
  · rintro (h | ⟨d, hd, heq⟩ | ⟨a, ha, heq⟩)
    · exact hasRawCollision_append_raw iv k directs raws [spec] vals [v] hclosed hlen h
    · refine Or.inl ⟨d, hd, raws.length, by simp, ?_⟩
      unfold DirectPairRaw
      simp only [Nat.not_lt.mpr (hdir d hd), ↓reduceIte, heval_new]
      exact heq
    · refine Or.inr ⟨a, raws.length, by simp; omega, by simp, ha, ?_⟩
      rw [heval_old a ha, heval_new]
      exact heq

/-- `CallsClosed` is preserved when appending a single call whose predecessor is `< raws.length`. -/
theorem callsClosed_append_singleton {raws : List RawCallSpec} {spec : RawCallSpec}
    (hclosed : CallsClosed raws)
    (hinp : ∀ p blk ds, spec.input = .chain p blk ds → p < raws.length) :
    CallsClosed (raws ++ [spec]) := by
  intro i hi p blk ds h
  rw [List.length_append, List.length_singleton] at hi
  by_cases hilt : i < raws.length
  · rw [List.getElem_append_left hilt] at h
    exact hclosed i hilt p blk ds h
  · have hieq : i = raws.length := by omega
    subst hieq
    rw [List.getElem_append_right le_rfl] at h
    simp only [Nat.sub_self, List.getElem_cons_zero] at h
    exact hinp p blk ds h

/-! ### Logged real compilation (shared by IND-CPA and INT-CTXT) -/

/-- Query a sequence of block absorptions while logging each post-permutation state. -/
@[expose] def queryAbsorbBlocksLogged (ds : Byte) (s : State) :
    List Rate → OracleComp (PermOracleSpec State) (State × List State)
  | [] => pure (s, [])
  | b :: bs => do
    let s' ← queryAbsorbStep ds s b
    let (sFin, rest) ← queryAbsorbBlocksLogged ds s' bs
    pure (sFin, s' :: rest)

/-- Base case of `queryAbsorbBlocksLogged`. -/
theorem queryAbsorbBlocksLogged_nil (ds : Byte) (s : State) :
    queryAbsorbBlocksLogged ds s [] = pure (s, []) := rfl

/-- Recursive step of `queryAbsorbBlocksLogged`. -/
theorem queryAbsorbBlocksLogged_cons (ds : Byte) (s : State) (b : Rate) (bs : List Rate) :
    queryAbsorbBlocksLogged ds s (b :: bs) =
      (queryAbsorbStep ds s b >>= fun s' ↦
        queryAbsorbBlocksLogged ds s' bs >>= fun (sFin, rest) ↦
          pure (sFin, s' :: rest)) := rfl

/-- Query the duplex encryption stream while logging each post-permutation state. -/
@[expose] def queryEncryptStreamLogged (s : State) (pt : List Byte) :
    OracleComp (PermOracleSpec State)
      ({ ct : List Byte // ct.length = pt.length } × State × List State) :=
  let ks := outputTransform s
  if h : pt.length < 64 then
    let ctTail : List Byte :=
      List.ofFn fun i : Fin pt.length ↦ byteXor pt[i.val] (ks ⟨i.val, by omega⟩)
    do
      let s' ← queryAbsorbStep dsCT s (padRateBlock ctTail)
      pure (⟨ctTail, List.length_ofFn⟩, s', [s'])
  else
    let ctBlk : Rate := fun i ↦ byteXor (pt[i.val]'(by omega)) (ks i)
    do
      let s' ← queryAbsorbStep dsCT s ctBlk
      let res ← queryEncryptStreamLogged s' (pt.drop 64)
      pure (⟨ctBlk.toList ++ res.1.1, by
        rw [List.length_append, FixedBytes.length_toList, res.1.2, List.length_drop]
        omega⟩, res.2.1, s' :: res.2.2)
termination_by pt.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- Unfolding equation for `queryEncryptStreamLogged` on short plaintexts (`pt.length < 64`). -/
theorem queryEncryptStreamLogged_of_lt (s : State) {pt : List Byte} (h : pt.length < 64) :
    queryEncryptStreamLogged s pt =
      let ctTail : List Byte :=
        List.ofFn fun i : Fin pt.length ↦ byteXor pt[i.val] (outputTransform s ⟨i.val, by omega⟩)
      (queryAbsorbStep dsCT s (padRateBlock ctTail) >>= fun s' ↦
        pure (⟨ctTail, List.length_ofFn⟩, s', [s'])) := by
  unfold queryEncryptStreamLogged
  simp only [h, ↓reduceDIte]

/-- Unfolding equation for `queryEncryptStreamLogged` on plaintexts of length `≥ 64`. -/
theorem queryEncryptStreamLogged_of_not_lt (s : State) {pt : List Byte} (h : ¬ pt.length < 64) :
    queryEncryptStreamLogged s pt =
      let ctBlk : Rate := fun i ↦ byteXor (pt[i.val]'(by omega)) (outputTransform s i)
      (queryAbsorbStep dsCT s ctBlk >>= fun s' ↦
        queryEncryptStreamLogged s' (pt.drop 64) >>= fun res ↦
          pure (⟨ctBlk.toList ++ res.1.1, by
            rw [List.length_append, FixedBytes.length_toList, res.1.2, List.length_drop]
            omega⟩, res.2.1, s' :: res.2.2)) := by
  conv_lhs => unfold queryEncryptStreamLogged
  simp only [h, ↓reduceDIte]

/-- Query full SymFrog-512 encryption while logging all `symfrogPermCalls ad pt` output states. -/
@[expose] def querySymfrogEncryptLogged (iv : IV) (k : Key) (n : Nonce) (ad pt : List Byte) :
    OracleComp (PermOracleSpec State) ((FixedBytes pt.length × Tag) × List State) := do
  let s1 ← queryPerm (initInput iv k n)
  let adRes ← queryAbsorbBlocksLogged dsAD s1 (splitPadBlocks ad)
  let ctRes ← queryEncryptStreamLogged adRes.1 pt
  let s4 ← queryPerm (ctRes.2.1.1, applyDS dsTAG ctRes.2.1.2)
  pure ((FixedBytes.ofListExact ctRes.1.1 ctRes.1.2, tagFromRate (outputTransform s4)),
    s1 :: adRes.2 ++ ctRes.2.2 ++ [s4])

/-- Expansion of `querySymfrogEncryptLogged`. -/
theorem querySymfrogEncryptLogged_eq (iv : IV) (k : Key) (n : Nonce) (ad pt : List Byte) :
    querySymfrogEncryptLogged iv k n ad pt =
      (queryPerm (initInput iv k n) >>= fun s1 ↦
        queryAbsorbBlocksLogged dsAD s1 (splitPadBlocks ad) >>= fun adRes ↦
          queryEncryptStreamLogged adRes.1 pt >>= fun ctRes ↦
            queryPerm (ctRes.2.1.1, applyDS dsTAG ctRes.2.1.2) >>= fun s4 ↦
              pure ((FixedBytes.ofListExact ctRes.1.1 ctRes.1.2, tagFromRate (outputTransform s4)),
                s1 :: adRes.2 ++ ctRes.2.2 ++ [s4])) := rfl

/-- Compile `D` into a `PermOracleSpec State` program that also accumulates all internal sponge
output states in chronological order. -/
@[expose] def compileRealLogged {α : Type} (iv : IV) (k : Key) :
    OracleComp IdealAEADSpec α → List EncLogEntry → List State →
      OracleComp (PermOracleSpec State) (α × List EncLogEntry × List State)
  | .pure a, log, acc => pure (a, log, acc)
  | .liftBind q cont, log, acc =>
    match q, cont with
    | .perm pq, cont => do
      let y ← OracleComp.query pq
      compileRealLogged iv k (cont y) log acc
    | .enc n ad pt, cont =>
      if n ∈ log.map Prod.fst then
        compileRealLogged iv k (cont none) log acc
      else do
        let res ← querySymfrogEncryptLogged iv k n ad pt
        compileRealLogged iv k (cont (some res.1))
          ((n, ad, res.1.1.toList, res.1.2) :: log) (acc ++ res.2)

/-- Base case of `compileRealLogged`. -/
theorem compileRealLogged_pure {α : Type} (iv : IV) (k : Key) (a : α) (log : List EncLogEntry)
    (acc : List State) :
    compileRealLogged iv k (.pure a) log acc = pure (a, log, acc) := rfl

/-- Direct permutation step of `compileRealLogged`. -/
theorem compileRealLogged_perm {α : Type} (iv : IV) (k : Key) (pq : PermQuery State)
    (cont : State → OracleComp IdealAEADSpec α) (log : List EncLogEntry) (acc : List State) :
    compileRealLogged iv k (.liftBind (.perm pq) cont) log acc =
      (OracleComp.query pq >>= fun y ↦ compileRealLogged iv k (cont y) log acc) := rfl

/-- Repeated-nonce encryption step of `compileRealLogged`. -/
theorem compileRealLogged_enc_of_mem {α : Type} (iv : IV) (k : Key) (n : Nonce)
    (ad pt : List Byte) (cont : Option (FixedBytes pt.length × Tag) → OracleComp IdealAEADSpec α)
    {log : List EncLogEntry} (acc : List State) (h : n ∈ log.map Prod.fst) :
    compileRealLogged iv k (.liftBind (.enc n ad pt) cont) log acc =
      compileRealLogged iv k (cont none) log acc := by
  simp [compileRealLogged, h]

/-- Fresh-nonce encryption step of `compileRealLogged`. -/
theorem compileRealLogged_enc_of_not_mem {α : Type} (iv : IV) (k : Key) (n : Nonce)
    (ad pt : List Byte) (cont : Option (FixedBytes pt.length × Tag) → OracleComp IdealAEADSpec α)
    {log : List EncLogEntry} (acc : List State) (h : n ∉ log.map Prod.fst) :
    compileRealLogged iv k (.liftBind (.enc n ad pt) cont) log acc =
      (querySymfrogEncryptLogged iv k n ad pt >>= fun res ↦
        compileRealLogged iv k (cont (some res.1))
          ((n, ad, res.1.1.toList, res.1.2) :: log) (acc ++ res.2)) := by
  simp [compileRealLogged, h]

private theorem interpret_queryAbsorbBlocksLogged_map_fst {m : Type → Type} [Monad m]
    [LawfulMonad m] (h : (q : PermQuery State) → m State) (ds : Byte) (s : State)
    (blks : List Rate) :
    Prod.fst <$> OracleComp.interpret h (queryAbsorbBlocksLogged ds s blks) =
      OracleComp.interpret h (queryAbsorbBlocks ds s blks) := by
  induction blks generalizing s with
  | nil => simp [queryAbsorbBlocksLogged, queryAbsorbBlocks_nil]
  | cons b bs ih =>
    simp only [queryAbsorbBlocksLogged, queryAbsorbBlocks_cons, OracleComp.interpret_bind,
      OracleComp.interpret_pure, map_bind, ← ih]
    congr 1
    funext s'
    simp

private theorem interpret_queryEncryptStreamLogged_map_fst_aux {m : Type → Type} [Monad m]
    [LawfulMonad m] (h : (q : PermQuery State) → m State) :
    ∀ n s (pt : List Byte), pt.length = n →
      (fun r ↦ (r.1, r.2.1)) <$> OracleComp.interpret h (queryEncryptStreamLogged s pt) =
        OracleComp.interpret h (queryEncryptStream s pt) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s pt hn
    by_cases hlt : pt.length < 64
    · rw [queryEncryptStreamLogged_of_lt s hlt, queryEncryptStream_of_lt s hlt]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, map_bind, map_pure]
    · have hdrop : (pt.drop 64).length < n := by
        rw [List.length_drop]
        omega
      rw [queryEncryptStreamLogged_of_not_lt s hlt, queryEncryptStream_of_not_lt s hlt]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, map_bind, map_pure]
      congr 1
      funext s'
      rw [← ih _ hdrop s' (pt.drop 64) rfl, bind_map_left]

private theorem interpret_querySymfrogEncryptLogged_map_fst {m : Type → Type} [Monad m]
    [LawfulMonad m] (h : (q : PermQuery State) → m State) (iv : IV) (k : Key) (n : Nonce)
    (ad pt : List Byte) :
    Prod.fst <$> OracleComp.interpret h (querySymfrogEncryptLogged iv k n ad pt) =
      OracleComp.interpret h (querySymfrogEncrypt iv k n ad pt) := by
  simp only [querySymfrogEncryptLogged, querySymfrogEncrypt_eq, OracleComp.interpret_bind,
    OracleComp.interpret_pure, map_bind, map_pure]
  congr 1
  funext s1
  rw [← interpret_queryAbsorbBlocksLogged_map_fst h dsAD s1 (splitPadBlocks ad), bind_map_left]
  congr 1
  funext adRes
  rw [← interpret_queryEncryptStreamLogged_map_fst_aux h pt.length adRes.1 pt rfl, bind_map_left]

/-- Projecting away the state accumulator in `compileRealLogged` yields `compileReal` under any
lawful monadic handler `h`. -/
theorem interpret_compileRealLogged_map {α : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (h : (q : PermQuery State) → m State) (iv : IV) (k : Key) (D : OracleComp IdealAEADSpec α)
    (log : List EncLogEntry) (acc : List State) :
    (fun r ↦ (r.1, r.2.1)) <$> OracleComp.interpret h (compileRealLogged iv k D log acc) =
      OracleComp.interpret h (compileReal iv k D log) := by
  induction D generalizing log acc with
  | pure a =>
    rw [compileRealLogged_pure, compileReal_pure]
    simp
  | liftBind qu cont ih =>
    cases qu with
    | perm pq =>
      simp only [compileRealLogged, compileReal_perm, OracleComp.interpret_bind,
        OracleComp.interpret_query, map_bind]
      congr 1
      funext y
      exact ih y log acc
    | enc n ad pt =>
      by_cases hseen : n ∈ log.map Prod.fst
      · rw [compileRealLogged_enc_of_mem _ _ _ _ _ _ _ hseen,
          compileReal_enc_of_mem _ _ _ _ _ _ hseen]
        exact ih none log acc
      · rw [compileRealLogged_enc_of_not_mem _ _ _ _ _ _ _ hseen,
          compileReal_enc_of_not_mem _ _ _ _ _ _ hseen]
        simp only [OracleComp.interpret_bind, map_bind]
        rw [← interpret_querySymfrogEncryptLogged_map_fst h iv k n ad pt, bind_map_left]
        congr 1
        funext res
        exact ih (some res.1) _ _

/-- Against `forgetfulAnswer`, projecting `compileRealLogged` equals `compileReal`. -/
theorem run_forgetful_compileRealLogged_map {α : Type} (iv : IV) (k : Key)
    (D : OracleComp IdealAEADSpec α) (log : List EncLogEntry) (acc : List State)
    (cache : Cache State) :
    ((OracleComp.interpret forgetfulAnswer (compileRealLogged iv k D log acc)).run cache).map
        (fun r ↦ (r.1.1, r.1.2.1)) =
      ((OracleComp.interpret forgetfulAnswer (compileReal iv k D log)).run cache).map Prod.fst := by
  have h := congrArg (fun x : StateT (Cache State) PMF (α × List EncLogEntry) ↦
    (x.run cache).map Prod.fst) (interpret_compileRealLogged_map forgetfulAnswer iv k D log acc)
  simp only [StateT.run_map] at h
  change PMF.map Prod.fst (PMF.map (fun p ↦ ((p.1.1, p.1.2.1), p.2))
      ((OracleComp.interpret forgetfulAnswer (compileRealLogged iv k D log acc)).run cache)) =
    PMF.map Prod.fst
      ((OracleComp.interpret forgetfulAnswer (compileReal iv k D log)).run cache) at h
  simpa only [PMF.map_comp, Function.comp_def] using h

private theorem isQueryBounded_queryAbsorbBlocksLogged (ds : Byte) (s : State) (blks : List Rate) :
    OracleComp.IsQueryBounded (queryAbsorbBlocksLogged ds s blks) blks.length := by
  induction blks generalizing s with
  | nil => exact OracleComp.IsCostBounded.pure (s, []) 0
  | cons b bs ih =>
    have h1 : OracleComp.IsQueryBounded (queryAbsorbStep ds s b) 1 :=
      OracleComp.IsCostBounded.query (spec := PermOracleSpec State) (PermQuery.forward _)
    have htot := h1.bind fun s' ↦
      (ih s').bind fun r ↦ OracleComp.IsCostBounded.pure (cost := fun _ ↦ 1) (r.1, s' :: r.2) 0
    refine htot.mono ?_
    simp only [List.length_cons]
    omega

private theorem isQueryBounded_queryEncryptStreamLogged_aux :
    ∀ n s (pt : List Byte), pt.length = n →
      OracleComp.IsQueryBounded (queryEncryptStreamLogged s pt) (pt.length / 64 + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s pt hn
    by_cases hlt : pt.length < 64
    · conv_lhs => unfold queryEncryptStreamLogged
      simp only [hlt, ↓reduceDIte]
      have h1 : OracleComp.IsQueryBounded (queryAbsorbStep dsCT s
          (padRateBlock (List.ofFn fun i : Fin pt.length ↦
            byteXor pt[i.val] (outputTransform s ⟨i.val, by omega⟩)))) 1 :=
        OracleComp.IsCostBounded.query (spec := PermOracleSpec State) (PermQuery.forward _)
      have htot := h1.bind fun s' ↦ OracleComp.IsCostBounded.pure (cost := fun _ ↦ 1)
        ((⟨List.ofFn fun i : Fin pt.length ↦
            byteXor pt[i.val] (outputTransform s ⟨i.val, by omega⟩),
          List.length_ofFn⟩ : { ct : List Byte // ct.length = pt.length }), s', [s']) 0
      exact htot.mono (by omega)
    · have hdrop : (pt.drop 64).length < n := by
        rw [List.length_drop]
        omega
      conv_lhs => unfold queryEncryptStreamLogged
      simp only [hlt, ↓reduceDIte]
      let ctBlk : Rate := fun i ↦ byteXor (pt[i.val]'(by omega)) (outputTransform s i)
      have h1 : OracleComp.IsQueryBounded (queryAbsorbStep dsCT s ctBlk) 1 :=
        OracleComp.IsCostBounded.query (spec := PermOracleSpec State) (PermQuery.forward _)
      have htot := h1.bind fun s' ↦
        (ih _ hdrop s' (pt.drop 64) rfl).bind fun res ↦
          OracleComp.IsCostBounded.pure (cost := fun _ ↦ 1)
            ((⟨ctBlk.toList ++ res.1.1, by
              rw [List.length_append, FixedBytes.length_toList, res.1.2, List.length_drop]
              omega⟩ : { ct : List Byte // ct.length = pt.length }), res.2.1, s' :: res.2.2) 0
      refine htot.mono ?_
      rw [List.length_drop]
      omega

/-- Exact permutation-query bound for `querySymfrogEncryptLogged`. -/
theorem isQueryBounded_querySymfrogEncryptLogged (iv : IV) (k : Key) (n : Nonce)
    (ad pt : List Byte) :
    OracleComp.IsQueryBounded (querySymfrogEncryptLogged iv k n ad pt)
      (symfrogPermCalls ad pt) := by
  have h1 : OracleComp.IsQueryBounded (queryPerm (initInput iv k n)) 1 :=
    OracleComp.IsCostBounded.query (spec := PermOracleSpec State) (PermQuery.forward _)
  have htot := h1.bind fun s1 ↦
    (isQueryBounded_queryAbsorbBlocksLogged dsAD s1 (splitPadBlocks ad)).bind fun adRes ↦
      (isQueryBounded_queryEncryptStreamLogged_aux pt.length adRes.1 pt rfl).bind fun ctRes ↦
        (OracleComp.IsCostBounded.query (spec := PermOracleSpec State)
            (PermQuery.forward (ctRes.2.1.1, applyDS dsTAG ctRes.2.1.2))).bind fun s4 ↦
          OracleComp.IsCostBounded.pure (cost := fun _ ↦ 1)
            ((FixedBytes.ofListExact ctRes.1.1 ctRes.1.2, tagFromRate (outputTransform s4)),
              s1 :: adRes.2 ++ ctRes.2.2 ++ [s4]) 0
  refine htot.mono ?_
  rw [length_splitPadBlocks, symfrogPermCalls_eq]
  omega

/-- `compileRealLogged` preserves the total permutation-call budget `q`. -/
theorem isQueryBounded_compileRealLogged {α : Type} (iv : IV) (k : Key)
    {D : OracleComp IdealAEADSpec α} {q : ℕ}
    (hcost : OracleComp.IsCostBounded aeadPermCost D q)
    (log : List EncLogEntry) (acc : List State) :
    OracleComp.IsQueryBounded (compileRealLogged iv k D log acc) q := by
  induction D generalizing q log acc with
  | pure a => exact OracleComp.IsCostBounded.pure (a, log, acc) q
  | liftBind qu cont ih =>
    rw [OracleComp.IsCostBounded.liftBind_iff] at hcost
    rcases hcost with ⟨hle, hcont⟩
    cases qu with
    | perm pq =>
      have h1 : OracleComp.IsQueryBounded
          (OracleComp.query (spec := PermOracleSpec State) pq) 1 :=
        OracleComp.IsCostBounded.query pq
      have htot := h1.bind fun y ↦ ih y (hcont y) log acc
      refine htot.mono ?_
      simp only [aeadPermCost_perm] at hle ⊢
      omega
    | enc n ad pt =>
      simp only [compileRealLogged]
      split_ifs with hseen
      · exact (ih none (hcont none) log acc).mono (by omega)
      · have htot := (isQueryBounded_querySymfrogEncryptLogged iv k n ad pt).bind fun res ↦
          ih (some res.1) (hcont (some res.1))
            ((n, ad, res.1.1.toList, res.1.2) :: log) (acc ++ res.2)
        refine htot.mono ?_
        simp only [aeadPermCost_enc] at hle ⊢
        omega

/-- Deterministic list of all `1 + steps.length` sponge states visited when running `steps` from
post-`Init` state `s`. -/
@[expose] def runTranscriptStates (P : State → State) (s : State) :
    List TranscriptStep → List State
  | [] => [s]
  | step :: rest => s :: runTranscriptStates P (absorbStep P step.2 s step.1) rest

/-- Length of `runTranscriptStates`. -/
@[simp] theorem length_runTranscriptStates (P : State → State) (s : State)
    (steps : List TranscriptStep) :
    (runTranscriptStates P s steps).length = steps.length + 1 := by
  induction steps generalizing s with
  | nil => rfl
  | cons step rest ih => simp [runTranscriptStates, ih]

/-- Indexing `runTranscriptStates P s steps` at `j ≤ steps.length` gives `runTranscript` of the
prefix `steps.take j`. -/
theorem getElem_runTranscriptStates (P : State → State) (s : State)
    (steps : List TranscriptStep) (j : ℕ) (hj : j ≤ steps.length) :
    (runTranscriptStates P s steps)[j]'(by simp; omega) =
      runTranscript P s (steps.take j) := by
  induction steps generalizing s j with
  | nil =>
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simp [runTranscriptStates]
  | cons step rest ih =>
    cases j with
    | zero => simp [runTranscriptStates]
    | succ j' =>
      simp only [runTranscriptStates, List.getElem_cons_succ, List.take_succ_cons,
        runTranscript_cons]
      exact ih (absorbStep P step.2 s step.1) j' (by simp at hj; omega)

private theorem runTranscriptStates_ne_nil (P : State → State) (s : State)
    (l : List TranscriptStep) : runTranscriptStates P s l ≠ [] := by
  cases l <;> simp [runTranscriptStates]

private theorem runTranscriptStates_append (P : State → State) (s : State)
    (l₁ l₂ : List TranscriptStep) :
    runTranscriptStates P s (l₁ ++ l₂) =
      (runTranscriptStates P s l₁).dropLast ++
        runTranscriptStates P (runTranscript P s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => simp [runTranscriptStates]
  | cons step rest ih =>
    simp only [List.cons_append, runTranscriptStates, runTranscript_cons,
      List.dropLast_cons_of_ne_nil (runTranscriptStates_ne_nil P _ rest)]
    exact congrArg (s :: ·) (ih _)

private theorem interpret_evalPerm_queryAbsorbBlocksLogged (π : Equiv.Perm State) (ds : Byte)
    (s : State) (blks : List Rate) :
    OracleComp.interpret (fun q ↦ PMF.pure (evalPerm π q)) (queryAbsorbBlocksLogged ds s blks) =
      PMF.pure (absorbBlocks π ds s blks,
        (runTranscriptStates π s (blks.map fun b ↦ (b, ds))).tail) := by
  induction blks generalizing s with
  | nil => simp [queryAbsorbBlocksLogged, absorbBlocks_nil, runTranscriptStates]
  | cons b bs ih =>
    simp only [queryAbsorbBlocksLogged, absorbBlocks_cons, queryAbsorbStep_eq, queryPerm_eq,
      OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
      monad_bind_eq_bind, PMF.pure_bind, evalPerm_forward, absorbStep_eq, List.map_cons,
      runTranscriptStates, List.tail_cons]
    rw [ih (π (fixedBytesXor s.1 b, applyDS ds s.2)), PMF.pure_bind]
    have hcons :
        π (fixedBytesXor s.1 b, applyDS ds s.2) ::
            (runTranscriptStates π (π (fixedBytesXor s.1 b, applyDS ds s.2))
              (bs.map fun b ↦ (b, ds))).tail =
          runTranscriptStates π (π (fixedBytesXor s.1 b, applyDS ds s.2))
            (bs.map fun b ↦ (b, ds)) := by
      cases bs <;> rfl
    change PMF.pure _ = PMF.pure _
    congr 1
    exact Prod.ext rfl hcons

private theorem interpret_evalPerm_queryEncryptStreamLogged_aux (π : Equiv.Perm State) :
    ∀ n s (pt : List Byte), pt.length = n →
      OracleComp.interpret (fun q ↦ PMF.pure (evalPerm π q)) (queryEncryptStreamLogged s pt) =
        PMF.pure (⟨(encryptStream π s pt).1, length_encryptStream_fst π s pt⟩,
          (encryptStream π s pt).2,
          (runTranscriptStates π s ((splitPadBlocks (encryptStream π s pt).1).map
            fun b ↦ (b, dsCT))).tail) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s pt hn
    by_cases hlt : pt.length < 64
    · rw [queryEncryptStreamLogged_of_lt s hlt]
      simp only [queryAbsorbStep_eq, queryPerm_eq, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.interpret_pure, monad_bind_eq_bind, PMF.pure_bind,
        evalPerm_forward]
      change PMF.pure _ = PMF.pure _
      congr 1
      have hct : (encryptStream π s pt).1 =
          List.ofFn fun i : Fin pt.length ↦
            byteXor pt[i.val] (outputTransform s ⟨i.val, by omega⟩) := by
        rw [encryptStream_of_lt π s hlt]
      have hs2 : (encryptStream π s pt).2 =
          absorbStep π dsCT s (padRateBlock (encryptStream π s pt).1) := by
        rw [encryptStream_of_lt π s hlt]
      have hlen_lt : (encryptStream π s pt).1.length < 64 := by
        rw [length_encryptStream_fst]
        exact hlt
      refine Prod.ext (Subtype.ext hct.symm) (Prod.ext ?_ ?_)
      · dsimp only
        rw [hs2, hct, absorbStep_eq]
      · dsimp only
        rw [splitPadBlocks_of_lt hlen_lt, List.map_singleton, runTranscriptStates,
          runTranscriptStates, List.tail_cons, hct, absorbStep_eq]
    · have hdrop : (pt.drop 64).length < n := by
        rw [List.length_drop]
        omega
      rw [queryEncryptStreamLogged_of_not_lt s hlt]
      simp only [queryAbsorbStep_eq, queryPerm_eq, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.interpret_pure, monad_bind_eq_bind, PMF.pure_bind,
        evalPerm_forward]
      let ctBlk : Rate := fun i ↦ byteXor (pt[i.val]'(by omega)) (outputTransform s i)
      let s' : State := absorbStep π dsCT s ctBlk
      have hs'_eq : π (fixedBytesXor s.1 ctBlk, applyDS dsCT s.2) = s' :=
        (absorbStep_eq π dsCT s ctBlk).symm
      rw [hs'_eq, ih _ hdrop s' (pt.drop 64) rfl, PMF.pure_bind]
      change PMF.pure _ = PMF.pure _
      congr 1
      have henc := encryptStream_of_not_lt π s hlt
      have hct : (encryptStream π s pt).1 =
          ctBlk.toList ++ (encryptStream π s' (pt.drop 64)).1 := by
        simp only [henc, ctBlk, s']
      have hst : (encryptStream π s pt).2 = (encryptStream π s' (pt.drop 64)).2 := by
        simp only [henc, ctBlk, s']
      have hnotlt : ¬ (encryptStream π s pt).1.length < 64 := by
        rw [length_encryptStream_fst]
        exact hlt
      have hsplit : splitPadBlocks (encryptStream π s pt).1 =
          ctBlk :: splitPadBlocks (encryptStream π s' (pt.drop 64)).1 := by
        rw [splitPadBlocks_of_not_lt hnotlt]
        have htake : (encryptStream π s pt).1.take 64 = ctBlk.toList := by
          rw [hct, List.take_left' (FixedBytes.length_toList ctBlk)]
        have hdrop_ct : (encryptStream π s pt).1.drop 64 = (encryptStream π s' (pt.drop 64)).1 := by
          rw [hct, List.drop_left' (FixedBytes.length_toList ctBlk)]
        have hblk : FixedBytes.ofListExact ((encryptStream π s pt).1.take 64)
            (by rw [List.length_take]; omega) = ctBlk := by
          apply ofListExact_eq_of_toList
          exact htake
        rw [hblk, hdrop_ct]
      refine Prod.ext (Subtype.ext hct.symm) (Prod.ext hst.symm ?_)
      dsimp only
      rw [hsplit, List.map_cons, runTranscriptStates, List.tail_cons]
      have hne :
          (splitPadBlocks (encryptStream π s' (pt.drop 64)).1).map (fun b ↦ (b, dsCT)) ≠ [] := by
        intro hemp
        have hlen0 := congrArg List.length hemp
        simp [length_splitPadBlocks] at hlen0
      cases hbl : (splitPadBlocks (encryptStream π s' (pt.drop 64)).1).map (fun b ↦ (b, dsCT)) with
      | nil => exact (hne hbl).elim
      | cons step rest => simp [runTranscriptStates, s']

/-- Interpreting `querySymfrogEncryptLogged` against `evalPerm π` returns `symfrogEncryptFixed`
together with the exact `runTranscriptStates` sequence of its `aeadTranscript`. -/
theorem interpret_evalPerm_querySymfrogEncryptLogged (π : Equiv.Perm State) (iv : IV) (k : Key)
    (n : Nonce) (ad pt : List Byte) :
    OracleComp.interpret (fun q ↦ PMF.pure (evalPerm π q))
        (querySymfrogEncryptLogged iv k n ad pt) =
      PMF.pure (symfrogEncryptFixed π iv k n ad pt,
        runTranscriptStates π (initState π iv k n)
          (aeadTranscript ad (symfrogEncryptFixed π iv k n ad pt).1.toList)) := by
  simp only [querySymfrogEncryptLogged, queryPerm_eq, OracleComp.interpret_bind,
    OracleComp.interpret_query, OracleComp.interpret_pure,
    interpret_evalPerm_queryAbsorbBlocksLogged,
    interpret_evalPerm_queryEncryptStreamLogged_aux π pt.length _ pt rfl,
    monad_bind_eq_bind, PMF.pure_bind, evalPerm_forward]
  change PMF.pure _ = PMF.pure _
  congr 1
  have hfst :
      (FixedBytes.ofListExact (encryptStream π (absorbBlocks π dsAD (π (initInput iv k n))
          (splitPadBlocks ad)) pt).1 (length_encryptStream_fst _ _ _),
        tagFromRate (outputTransform
          (π ((encryptStream π (absorbBlocks π dsAD (π (initInput iv k n))
            (splitPadBlocks ad)) pt).2.1,
            applyDS dsTAG (encryptStream π (absorbBlocks π dsAD (π (initInput iv k n))
              (splitPadBlocks ad)) pt).2.2)))) =
      symfrogEncryptFixed π iv k n ad pt := by
    refine Prod.ext ?_ ?_
    · apply ofListExact_eq_of_toList
      simp only [symfrogEncryptFixed_fst_toList, symfrogEncrypt_eq, initState_eq, absorbBytes_eq]
    · simp only [symfrogEncryptFixed_snd, symfrogEncrypt_eq, initState_eq, absorbBytes_eq,
        finalizeTag_eq, finalizeState_eq]
  refine Prod.ext hfst ?_
  dsimp only
  have hct_toList : (symfrogEncryptFixed π iv k n ad pt).1.toList =
      (encryptStream π (absorbBlocks π dsAD (initState π iv k n) (splitPadBlocks ad)) pt).1 := by
    simp only [symfrogEncryptFixed_fst_toList, symfrogEncrypt_eq, absorbBytes_eq]
  rw [hct_toList]
  let s1 := initState π iv k n
  let s2 := absorbBlocks π dsAD s1 (splitPadBlocks ad)
  let ct := (encryptStream π s2 pt).1
  let s3 := (encryptStream π s2 pt).2
  let s4 := π (s3.1, applyDS dsTAG s3.2)
  have hrun_blocks : ∀ (ds : Byte) (s : State) (blks : List Rate),
      runTranscript π s (blks.map fun b ↦ (b, ds)) = absorbBlocks π ds s blks := by
    intro ds s blks
    induction blks generalizing s with
    | nil => simp [runTranscript_nil, absorbBlocks_nil]
    | cons b bs ih => simp [runTranscript_cons, absorbBlocks_cons, ih]
  have hrun_ad : runTranscript π s1 ((splitPadBlocks ad).map fun b ↦ (b, dsAD)) = s2 :=
    hrun_blocks dsAD s1 (splitPadBlocks ad)
  have hrun_ct : runTranscript π s2 ((splitPadBlocks ct).map fun b ↦ (b, dsCT)) = s3 := by
    rw [hrun_blocks dsCT s2 (splitPadBlocks ct), ← absorbBytes_eq]
    exact (encryptStream_snd_eq_absorbBytes π s2 pt).symm
  have htail_cons : ∀ (s : State) (l : List TranscriptStep),
      l ≠ [] → s :: (runTranscriptStates π s l).tail = runTranscriptStates π s l := by
    intro s l hl
    cases l with
    | nil => exact (hl rfl).elim
    | cons _ _ => rfl
  have hdrop_cons : ∀ (s : State) (l : List TranscriptStep),
      (runTranscriptStates π s l).dropLast ++ [runTranscript π s l] =
        runTranscriptStates π s l := by
    intro s l
    induction l generalizing s with
    | nil => simp [runTranscriptStates]
    | cons step rest ih =>
      simp only [runTranscriptStates, runTranscript_cons,
        List.dropLast_cons_of_ne_nil (runTranscriptStates_ne_nil π _ rest)]
      exact congrArg (s :: ·) (ih _)
  have hne_ad : (splitPadBlocks ad).map (fun b ↦ (b, dsAD)) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [length_splitPadBlocks] at this
  have hne_ct : (splitPadBlocks ct).map (fun b ↦ (b, dsCT)) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [length_splitPadBlocks] at this
  rw [← initState_eq π iv k n]
  change s1 :: (runTranscriptStates π s1 ((splitPadBlocks ad).map fun b ↦ (b, dsAD))).tail ++
      (runTranscriptStates π s2 ((splitPadBlocks ct).map fun b ↦ (b, dsCT))).tail ++ [s4] =
    runTranscriptStates π s1 (aeadTranscript ad ct)
  conv_rhs => rw [aeadTranscript_eq_append, List.append_assoc, runTranscriptStates_append, hrun_ad,
    runTranscriptStates_append, hrun_ct]
  have hfin : runTranscriptStates π s3 [(zeroBytes 64, dsTAG)] = [s3, s4] := by
    simp [runTranscriptStates, absorbStep_eq, fixedBytesXor_zero, s4]
  rw [hfin]
  have hct_split :
      (runTranscriptStates π s2 ((splitPadBlocks ct).map fun b ↦ (b, dsCT))).dropLast ++
        [s3, s4] =
      runTranscriptStates π s2 ((splitPadBlocks ct).map fun b ↦ (b, dsCT)) ++ [s4] := by
    have hpair : ([s3, s4] : List State) = [s3] ++ [s4] := rfl
    rw [hpair, ← List.append_assoc, ← hrun_ct, hdrop_cons]
  rw [hct_split]
  have had_split :
      (runTranscriptStates π s1 ((splitPadBlocks ad).map fun b ↦ (b, dsAD))).dropLast ++
        (runTranscriptStates π s2 ((splitPadBlocks ct).map fun b ↦ (b, dsCT)) ++ [s4]) =
      runTranscriptStates π s1 ((splitPadBlocks ad).map fun b ↦ (b, dsAD)) ++
        (runTranscriptStates π s2 ((splitPadBlocks ct).map fun b ↦ (b, dsCT))).tail ++ [s4] := by
    have hct_head : runTranscriptStates π s2 ((splitPadBlocks ct).map fun b ↦ (b, dsCT)) =
        s2 :: (runTranscriptStates π s2 ((splitPadBlocks ct).map fun b ↦ (b, dsCT))).tail :=
      (htail_cons s2 _ hne_ct).symm
    conv_lhs => rw [hct_head]
    rw [show s2 :: (runTranscriptStates π s2 _).tail =
        [s2] ++ (runTranscriptStates π s2 _).tail from rfl,
      ← List.append_assoc, ← List.append_assoc, ← hrun_ad, hdrop_cons]
  rw [had_split, htail_cons s1 _ hne_ad]


end Papers.arxiv_2602_17900
