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


public import Papers.arxiv_2602_17900.Transcript
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith

/-!
# Single-Step, Transcript-Suffix, and Encryption-Phase Coupling Primitives

This module defines the 4-clause `CacheMatches` invariant between the real forgetful permutation
cache and the direct-query cache, and proves the single-step, multi-step transcript-suffix, and
full SymFrog-512 encryption-phase coupling lemmas used by `Coupling.lean` and `INTCTXT.lean`.

## Main definitions

* `Papers.arxiv_2602_17900.CacheMatches`: 4-clause cache-agreement invariant.
* `Papers.arxiv_2602_17900.chainTranscriptSpecs`: unobserved chained call specs for a
  verification transcript suffix.

## Main results

* `Papers.arxiv_2602_17900.step_internal_unobserved`,
  `Papers.arxiv_2602_17900.step_internal_observed`,
  `Papers.arxiv_2602_17900.step_internal_unobserved_transcript`: single-step and multi-step
  internal forward-query coupling primitives.
* `Papers.arxiv_2602_17900.step_symfrogEncrypt`: coupling of an entire SymFrog-512 encryption
  query (`shadowSymfrogEncrypt` + `sampleVals` vs `querySymfrogEncryptLogged`).
-/

public section

namespace Papers.arxiv_2602_17900

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.RandomPermutation
open scoped ENNReal


/-- 4-clause cache-agreement invariant between the real forgetful cache `realCache` and the direct
cache `st.dirCache` along a collision-free execution. -/
structure CacheMatches (iv : IV) (k : Key) (realCache : Cache State)
    (st : TranscriptState) (vals : List State) : Prop where
  /-- `vals` matches the length of `st.rawCalls`. -/
  len_eq : vals.length = st.rawCalls.length
  /-- Forward lookups outside all internal inputs agree between `realCache` and `st.dirCache`. -/
  lookup_eq : ∀ x,
    (∀ (a : ℕ) (ha : a < st.rawCalls.length),
      evalInputRaw iv k vals (st.rawCalls[a]'ha).input ≠ x) →
    realCache.lookup x = st.dirCache.lookup x
  /-- Inverse lookups outside all internal outputs agree between `realCache` and `st.dirCache`. -/
  invLookup_eq : ∀ y,
    (∀ (a : ℕ) (_ha : a < st.rawCalls.length),
      vals.getD a (zeroBytes 64, zeroBytes 64) ≠ y) →
    invLookup realCache y = invLookup st.dirCache y
  /-- Every domain entry in `realCache` came from either a logged direct query or an internal
  call. -/
  dom_cover : ∀ x, realCache.lookup x ≠ none →
    (∃ d ∈ st.directs, d.entry.1 = x) ∨
      (∃ (a : ℕ) (ha : a < st.rawCalls.length),
        evalInputRaw iv k vals (st.rawCalls[a]'ha).input = x)

/-- `CacheMatches` holds initially on empty caches and states. -/
theorem cacheMatches_empty (iv : IV) (k : Key) :
    CacheMatches iv k [] emptyTranscriptState [] where
  len_eq := rfl
  lookup_eq _ _ := rfl
  invLookup_eq _ _ := rfl
  dom_cover _ h := (h rfl).elim

/-- `CacheMatches` is preserved on a direct cache hit. -/
theorem cacheMatches_cons_direct_hit {iv : IV} {k : Key} {realCache : Cache State}
    {st : TranscriptState} {vals : List State} (hmatch : CacheMatches iv k realCache st vals)
    (d : DirectLogEntry) :
    CacheMatches iv k realCache ⟨d :: st.directs, st.dirCache, st.rawCalls, st.encStarts⟩ vals where
  len_eq := hmatch.len_eq
  lookup_eq := hmatch.lookup_eq
  invLookup_eq := hmatch.invLookup_eq
  dom_cover x hx := by
    rcases hmatch.dom_cover x hx with ⟨d', hd', heq⟩ | h2
    · exact Or.inl ⟨d', List.mem_cons_of_mem d hd', heq⟩
    · exact Or.inr h2

/-- `CacheMatches` is preserved on a direct cache miss. -/
theorem cacheMatches_cons_direct_miss {iv : IV} {k : Key} {realCache : Cache State}
    {st : TranscriptState} {vals : List State} (hmatch : CacheMatches iv k realCache st vals)
    (pq : PermQuery State) (ans : State) :
    let e := PermQuery.toCacheEntry ⟨pq, ans⟩
    let d : DirectLogEntry := ⟨st.rawCalls.length, pq, e⟩
    CacheMatches iv k (e :: realCache)
      ⟨d :: st.directs, e :: st.dirCache, st.rawCalls, st.encStarts⟩ vals := by
  intro e d
  refine
    { len_eq := hmatch.len_eq
      lookup_eq := fun x hx ↦ ?_
      invLookup_eq := fun y hy ↦ ?_
      dom_cover := fun x hx ↦ ?_ }
  · change List.lookup x ((e.1, e.2) :: realCache) = List.lookup x ((e.1, e.2) :: st.dirCache)
    simp only [List.lookup_cons]
    split
    · rfl
    · exact hmatch.lookup_eq x hx
  · simp only [invLookup_cons]
    split
    · rfl
    · exact hmatch.invLookup_eq y hy
  · by_cases hxe : x = e.1
    · exact Or.inl ⟨d, List.mem_cons_self, hxe.symm⟩
    · have hne : (x == e.1) = false := beq_false_of_ne hxe
      change List.lookup x ((e.1, e.2) :: realCache) ≠ none at hx
      simp only [List.lookup_cons, hne] at hx
      rcases hmatch.dom_cover x hx with ⟨d', hd', heq⟩ | h2
      · exact Or.inl ⟨d', List.mem_cons_of_mem d hd', heq⟩
      · exact Or.inr h2

private theorem cacheMatches_append_internal {iv : IV} {k : Key} {realCache : Cache State}
    {st : TranscriptState} {vals : List State}
    (hclosed : CallsClosed st.rawCalls)
    (hmatch : CacheMatches iv k realCache st vals)
    (spec : RawCallSpec) (v : State)
    (hinp : ∀ p blk ds, spec.input = .chain p blk ds → p < st.rawCalls.length) :
    CacheMatches iv k ((evalInputRaw iv k vals spec.input, v) :: realCache)
      (st.appendRaw spec) (vals ++ [v]) := by
  have heval_old : ∀ (a : ℕ) (ha : a < st.rawCalls.length),
      evalInputRaw iv k (vals ++ [v])
          ((st.rawCalls ++ [spec])[a]'(by simp; omega)).input =
        evalInputRaw iv k vals (st.rawCalls[a]'ha).input := fun a ha ↦ by
    rw [List.getElem_append_left ha]
    exact evalInputRaw_append_of_lt iv k vals [v] _ fun p blk ds hp ↦ by
      have := hclosed a ha p blk ds hp
      have := hmatch.len_eq
      omega
  have heval_new :
      evalInputRaw iv k (vals ++ [v])
          ((st.rawCalls ++ [spec])[st.rawCalls.length]'(by simp)).input =
        evalInputRaw iv k vals spec.input := by
    rw [List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact evalInputRaw_append_of_lt iv k vals [v] spec.input fun p blk ds hp ↦ by
      have := hinp p blk ds hp
      have := hmatch.len_eq
      omega
  refine
    { len_eq := by simp [hmatch.len_eq]
      lookup_eq := fun x hx ↦ ?_
      invLookup_eq := fun y hy ↦ ?_
      dom_cover := fun x hx ↦ ?_ }
  · have hne_new : x ≠ evalInputRaw iv k vals spec.input := by
      have := hx st.rawCalls.length (by simp)
      simp only [TranscriptState.appendRaw_rawCalls] at this
      rw [heval_new] at this
      exact this.symm
    have hbeq : (x == evalInputRaw iv k vals spec.input) = false := beq_false_of_ne hne_new
    simp only [List.lookup_cons, hbeq]
    exact hmatch.lookup_eq x fun a ha ↦ by
      have := hx a (by simp; omega)
      simp only [TranscriptState.appendRaw_rawCalls] at this
      rwa [heval_old a ha] at this
  · have hne_v : y ≠ v := by
      have := hy st.rawCalls.length (by simp)
      have hget : (vals ++ [v]).getD st.rawCalls.length (zeroBytes 64, zeroBytes 64) = v := by
        rw [list_getD_eq_getElem _ _ _ (by simp [hmatch.len_eq]),
          List.getElem_append_right (by rw [hmatch.len_eq])]
        simp [hmatch.len_eq]
      rw [hget] at this
      exact this.symm
    have hbeq : (y == v) = false := beq_false_of_ne hne_v
    simp only [invLookup_cons, hbeq]
    exact hmatch.invLookup_eq y fun a ha ↦ by
      have := hy a (by simp; omega)
      have ha' : a < vals.length := by rw [hmatch.len_eq]; exact ha
      have hget : (vals ++ [v]).getD a (zeroBytes 64, zeroBytes 64) =
          vals.getD a (zeroBytes 64, zeroBytes 64) := by
        rw [list_getD_eq_getElem _ _ _ (by simp; omega), list_getD_eq_getElem _ _ _ ha',
          List.getElem_append_left ha']
      rwa [hget] at this
  · by_cases hxe : x = evalInputRaw iv k vals spec.input
    · refine Or.inr ⟨st.rawCalls.length, by simp, ?_⟩
      simpa only [TranscriptState.appendRaw_rawCalls, heval_new] using hxe.symm
    · have hbeq : (x == evalInputRaw iv k vals spec.input) = false := beq_false_of_ne hxe
      simp only [List.lookup_cons, hbeq] at hx
      rcases hmatch.dom_cover x hx with ⟨d, hd, heq⟩ | ⟨a, ha, heq⟩
      · exact Or.inl ⟨d, hd, heq⟩
      · refine Or.inr ⟨a, by simp; omega, ?_⟩
        simpa only [TranscriptState.appendRaw_rawCalls, heval_old a ha] using heq

/-- Drawing `(z, u) ← Unif(Rate) × Unif(State)` and forming `(z, (outputTransformInv u.2 z, u.2))`
has the exact same joint law as drawing `s ← Unif(State)` and forming `(outputTransform s, s)`. -/
theorem uniform_output_pair :
    ((PMF.uniformOfFintype Rate).bind fun z ↦
      (PMF.uniformOfFintype State).map fun u ↦ (z, (outputTransformInv u.2 z, u.2))) =
    (PMF.uniformOfFintype State).map fun s ↦ (outputTransform s, s) := by
  have h1 :
      ((PMF.uniformOfFintype Rate).bind fun z ↦
        (PMF.uniformOfFintype State).map fun u ↦ (z, (outputTransformInv u.2 z, u.2))) =
      ((PMF.uniformOfFintype Rate).bind fun z ↦
        (PMF.uniformOfFintype Capacity).map fun c ↦ (z, (outputTransformInv c z, c))) := by
    refine congrArg (PMF.bind _) (funext fun z ↦ ?_)
    rw [← uniformOfFintype_prod_map_snd (α := Rate) (β := Capacity), PMF.map_comp]
    rfl
  rw [h1]
  conv_rhs => rw [uniform_state_eq_bind_output]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, outputTransform_outputTransformInv]

private theorem toOuterMeasure_bind_eq_zero {α β : Type*} (p : PMF α) (f : α → PMF β)
    (s : Set β) (h : ∀ a ∈ p.support, (f a).toOuterMeasure s = 0) :
    (p.bind f).toOuterMeasure s = 0 := by
  rw [PMF.toOuterMeasure_bind_apply]
  have hz : ∀ a, p a * (f a).toOuterMeasure s = 0 := fun a ↦ by
    by_cases ha : a ∈ p.support
    · rw [h a ha, mul_zero]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr ha, zero_mul]
  simp only [hz, tsum_zero]

/-- Single unobserved internal forward-query coupling step (`spec = ⟨inp, none⟩`). -/
theorem step_internal_unobserved {β : Type} (iv : IV) (k : Key)
    (st : TranscriptState) (vals : List State) (realCache : Cache State)
    (inp : RawInputSpec)
    (hclosed : CallsClosed st.rawCalls)
    (hdir : DirectsBounded st.directs st.rawCalls.length)
    (hinp : ∀ p blk ds, inp = .chain p blk ds → p < st.rawCalls.length)
    (hmatch : CacheMatches iv k realCache st vals)
    (hgood0 : ¬ HasRawCollision iv k st.directs st.rawCalls vals)
    (K_shadow : State → PMF (Option β))
    (K_real : State → Cache State → PMF β)
    (P : β → Prop)
    (hzero : ∀ v : State,
      HasRawCollision iv k st.directs (st.rawCalls ++ [⟨inp, none⟩]) (vals ++ [v]) →
      (K_shadow v).toOuterMeasure {x | ∃ b, x = some b ∧ P b} = 0)
    (hK : ∀ v : State,
      CacheMatches iv k ((evalInputRaw iv k vals inp, v) :: realCache)
        (st.appendRaw ⟨inp, none⟩) (vals ++ [v]) →
      ¬ HasRawCollision iv k st.directs (st.rawCalls ++ [⟨inp, none⟩]) (vals ++ [v]) →
      (K_shadow v).toOuterMeasure {x | ∃ b, x = some b ∧ P b} ≤
        (K_real v ((evalInputRaw iv k vals inp, v) :: realCache)).toOuterMeasure {b | P b}) :
    ((PMF.uniformOfFintype State).bind K_shadow).toOuterMeasure {x | ∃ b, x = some b ∧ P b} ≤
      ((forgetfulAnswer (.forward (evalInputRaw iv k vals inp)) realCache).bind fun (v, c') ↦
        K_real v c').toOuterMeasure {b | P b} := by
  let xNew := evalInputRaw iv k vals inp
  by_cases hcoll :
      (∃ d ∈ st.directs, xNew = d.entry.1) ∨
        (∃ (a : ℕ) (ha : a < st.rawCalls.length),
          evalInputRaw iv k vals (st.rawCalls[a]'ha).input = xNew)
  · have hzero_lhs :
        ((PMF.uniformOfFintype State).bind K_shadow).toOuterMeasure
          {x | ∃ b, x = some b ∧ P b} = 0 :=
      toOuterMeasure_bind_eq_zero _ _ _ fun v _ ↦ hzero v
        ((hasRawCollision_append_singleton_iff iv k st.directs st.rawCalls vals ⟨inp, none⟩ v
          hclosed hdir hmatch.len_eq hinp).mpr (Or.inr hcoll))
    rw [hzero_lhs]
    exact zero_le
  · have hmiss : realCache.lookup xNew = none := by
      by_contra hne
      rcases hmatch.dom_cover xNew hne with ⟨d, hd, heq⟩ | ⟨a, ha, heq⟩
      · exact hcoll (Or.inl ⟨d, hd, heq.symm⟩)
      · exact hcoll (Or.inr ⟨a, ha, heq⟩)
    rw [forgetfulAnswer_forward_of_none hmiss, PMF.bind_map, PMF.toOuterMeasure_bind_apply,
      PMF.toOuterMeasure_bind_apply]
    refine tsum_le_tsum fun v ↦ ?_
    gcongr
    have hgood1 :
        ¬ HasRawCollision iv k st.directs (st.rawCalls ++ [⟨inp, none⟩]) (vals ++ [v]) := by
      rw [hasRawCollision_append_singleton_iff iv k st.directs st.rawCalls vals ⟨inp, none⟩ v
        hclosed hdir hmatch.len_eq hinp]
      rintro (h0 | h1)
      · exact hgood0 h0
      · exact hcoll h1
    exact hK v (cacheMatches_append_internal hclosed hmatch ⟨inp, none⟩ v hinp) hgood1

/-- Single observed internal forward-query coupling step (`spec = ⟨inp, some z⟩`). -/
theorem step_internal_observed {β : Type} (iv : IV) (k : Key)
    (st : TranscriptState) (vals : List State) (realCache : Cache State)
    (inp : RawInputSpec)
    (hclosed : CallsClosed st.rawCalls)
    (hdir : DirectsBounded st.directs st.rawCalls.length)
    (hinp : ∀ p blk ds, inp = .chain p blk ds → p < st.rawCalls.length)
    (hmatch : CacheMatches iv k realCache st vals)
    (hgood0 : ¬ HasRawCollision iv k st.directs st.rawCalls vals)
    (K_shadow : Rate → State → PMF (Option β))
    (K_real : State → Cache State → PMF β)
    (P : β → Prop)
    (hzero : ∀ z : Rate, ∀ v : State,
      HasRawCollision iv k st.directs (st.rawCalls ++ [⟨inp, some z⟩]) (vals ++ [v]) →
      (K_shadow z v).toOuterMeasure {x | ∃ b, x = some b ∧ P b} = 0)
    (hK : ∀ z : Rate, ∀ v : State, outputTransform v = z →
      CacheMatches iv k ((evalInputRaw iv k vals inp, v) :: realCache)
        (st.appendRaw ⟨inp, some z⟩) (vals ++ [v]) →
      ¬ HasRawCollision iv k st.directs (st.rawCalls ++ [⟨inp, some z⟩]) (vals ++ [v]) →
      (K_shadow z v).toOuterMeasure {x | ∃ b, x = some b ∧ P b} ≤
        (K_real v ((evalInputRaw iv k vals inp, v) :: realCache)).toOuterMeasure {b | P b}) :
    ((PMF.uniformOfFintype Rate).bind fun z ↦
      (PMF.uniformOfFintype State).bind fun u ↦
        K_shadow z (outputTransformInv u.2 z, u.2)).toOuterMeasure {x | ∃ b, x = some b ∧ P b} ≤
      ((forgetfulAnswer (.forward (evalInputRaw iv k vals inp)) realCache).bind fun (v, c') ↦
        K_real v c').toOuterMeasure {b | P b} := by
  let xNew := evalInputRaw iv k vals inp
  by_cases hcoll :
      (∃ d ∈ st.directs, xNew = d.entry.1) ∨
        (∃ (a : ℕ) (ha : a < st.rawCalls.length),
          evalInputRaw iv k vals (st.rawCalls[a]'ha).input = xNew)
  · have hzero_lhs :
        ((PMF.uniformOfFintype Rate).bind fun z ↦
          (PMF.uniformOfFintype State).bind fun u ↦
            K_shadow z (outputTransformInv u.2 z, u.2)).toOuterMeasure
          {x | ∃ b, x = some b ∧ P b} = 0 :=
      toOuterMeasure_bind_eq_zero _ _ _ fun z _ ↦
        toOuterMeasure_bind_eq_zero _ _ _ fun u _ ↦ hzero z _
          ((hasRawCollision_append_singleton_iff iv k st.directs st.rawCalls vals ⟨inp, some z⟩
            (outputTransformInv u.2 z, u.2) hclosed hdir hmatch.len_eq hinp).mpr (Or.inr hcoll))
    rw [hzero_lhs]
    exact zero_le
  · have hmiss : realCache.lookup xNew = none := by
      by_contra hne
      rcases hmatch.dom_cover xNew hne with ⟨d, hd, heq⟩ | ⟨a, ha, heq⟩
      · exact hcoll (Or.inl ⟨d, hd, heq.symm⟩)
      · exact hcoll (Or.inr ⟨a, ha, heq⟩)
    have hlhs :
        ((PMF.uniformOfFintype Rate).bind fun z ↦
          (PMF.uniformOfFintype State).bind fun u ↦
            K_shadow z (outputTransformInv u.2 z, u.2)) =
        (PMF.uniformOfFintype State).bind fun s ↦ K_shadow (outputTransform s) s := by
      have hpair :
          ((PMF.uniformOfFintype Rate).bind fun z ↦
            (PMF.uniformOfFintype State).bind fun u ↦
              K_shadow z (outputTransformInv u.2 z, u.2)) =
          ((PMF.uniformOfFintype Rate).bind fun z ↦
            (PMF.uniformOfFintype State).map fun u ↦
              (z, (outputTransformInv u.2 z, u.2))).bind fun p ↦ K_shadow p.1 p.2 := by
        simp only [PMF.bind_bind, PMF.bind_map]
        rfl
      rw [hpair, uniform_output_pair, PMF.bind_map]
      rfl
    rw [hlhs, forgetfulAnswer_forward_of_none hmiss, PMF.bind_map, PMF.toOuterMeasure_bind_apply,
      PMF.toOuterMeasure_bind_apply]
    refine tsum_le_tsum fun s ↦ ?_
    gcongr
    have hgood1 :
        ¬ HasRawCollision iv k st.directs (st.rawCalls ++ [⟨inp, some (outputTransform s)⟩])
          (vals ++ [s]) := by
      rw [hasRawCollision_append_singleton_iff iv k st.directs st.rawCalls vals
        ⟨inp, some (outputTransform s)⟩ s hclosed hdir hmatch.len_eq hinp]
      rintro (h0 | h1)
      · exact hgood0 h0
      · exact hcoll h1
    exact hK (outputTransform s) s rfl
      (cacheMatches_append_internal hclosed hmatch ⟨inp, some (outputTransform s)⟩ s hinp) hgood1

/-! ### Multi-step unobserved transcript coupling (reused by `INTCTXT.lean`) -/

/-- Build the chained list of unobserved `RawCallSpec`s for running `steps` starting from
predecessor index `predIdx`, where the new calls land at indices `baseIdx, baseIdx + 1, ...`. -/
@[expose] def chainTranscriptSpecs (predIdx baseIdx : ℕ) : List TranscriptStep → List RawCallSpec
  | [] => []
  | step :: rest =>
    ⟨.chain predIdx step.1 step.2, none⟩ :: chainTranscriptSpecs baseIdx (baseIdx + 1) rest

/-- Base case of `chainTranscriptSpecs`. -/
theorem chainTranscriptSpecs_nil (predIdx baseIdx : ℕ) :
    chainTranscriptSpecs predIdx baseIdx [] = [] := rfl

/-- Recursive step of `chainTranscriptSpecs`. -/
theorem chainTranscriptSpecs_cons (predIdx baseIdx : ℕ) (step : TranscriptStep)
    (rest : List TranscriptStep) :
    chainTranscriptSpecs predIdx baseIdx (step :: rest) =
      ⟨.chain predIdx step.1 step.2, none⟩ :: chainTranscriptSpecs baseIdx (baseIdx + 1) rest := rfl

/-- Length of `chainTranscriptSpecs`. -/
@[simp] theorem length_chainTranscriptSpecs (predIdx baseIdx : ℕ) (steps : List TranscriptStep) :
    (chainTranscriptSpecs predIdx baseIdx steps).length = steps.length := by
  induction steps generalizing predIdx baseIdx with
  | nil => rfl
  | cons _ _ ih => simp [chainTranscriptSpecs, ih]

/-- Multi-step unobserved transcript-suffix coupling (used directly by `INTCTXT.lean` for both
AEAD forgery verification and Section 8.4 header-tag verification). -/
theorem step_internal_unobserved_transcript {β : Type} (iv : IV) (k : Key)
    (steps : List TranscriptStep) :
    ∀ (predIdx : ℕ) (st : TranscriptState) (vals : List State) (realCache : Cache State)
      (_hclosed : CallsClosed st.rawCalls)
      (_hdir : DirectsBounded st.directs st.rawCalls.length)
      (_hpred : predIdx < st.rawCalls.length)
      (_hmatch : CacheMatches iv k realCache st vals)
      (_hgood0 : ¬ HasRawCollision iv k st.directs st.rawCalls vals)
      (K_shadow : List State → PMF (Option β))
      (K_real : State → Cache State → PMF β)
      (P : β → Prop),
      (∀ newVals, newVals.length = steps.length →
        HasRawCollision iv k st.directs
          (st.rawCalls ++ chainTranscriptSpecs predIdx st.rawCalls.length steps)
          (vals ++ newVals) →
        (K_shadow newVals).toOuterMeasure {x | ∃ b, x = some b ∧ P b} = 0) →
      (∀ newVals cFin,
        newVals.length = steps.length →
        CacheMatches iv k cFin
          (st.appendRaws (chainTranscriptSpecs predIdx st.rawCalls.length steps))
          (vals ++ newVals) →
        ¬ HasRawCollision iv k st.directs
          (st.rawCalls ++ chainTranscriptSpecs predIdx st.rawCalls.length steps)
          (vals ++ newVals) →
        (K_shadow newVals).toOuterMeasure {x | ∃ b, x = some b ∧ P b} ≤
          (K_real ((vals ++ newVals).getD
              (if steps.isEmpty then predIdx else st.rawCalls.length + steps.length - 1)
              (zeroBytes 64, zeroBytes 64)) cFin).toOuterMeasure {b | P b}) →
      ((sampleVals (chainTranscriptSpecs predIdx st.rawCalls.length steps)).bind
          K_shadow).toOuterMeasure {x | ∃ b, x = some b ∧ P b} ≤
      (((OracleComp.interpret forgetfulAnswer
          (queryTranscript (vals.getD predIdx (zeroBytes 64, zeroBytes 64)) steps)).run
            realCache).bind fun (sFin, cFin) ↦ K_real sFin cFin).toOuterMeasure {b | P b} := by
  induction steps with
  | nil =>
    intro predIdx st vals realCache _ _ _ hmatch hgood0 K_shadow K_real P _ hK
    have hmatch' : CacheMatches iv k realCache
        (st.appendRaws (chainTranscriptSpecs predIdx st.rawCalls.length [])) (vals ++ []) := by
      simpa [chainTranscriptSpecs] using hmatch
    have hgood0' : ¬ HasRawCollision iv k st.directs
        (st.rawCalls ++ chainTranscriptSpecs predIdx st.rawCalls.length []) (vals ++ []) := by
      simpa [chainTranscriptSpecs] using hgood0
    simpa only [chainTranscriptSpecs, sampleVals_nil, queryTranscript_nil,
      OracleComp.interpret_pure, StateT.run_pure, monad_pure_eq_pure, PMF.pure_bind,
      List.append_nil, List.isEmpty_nil, ↓reduceIte] using hK [] realCache rfl hmatch' hgood0'
  | cons step rest ih =>
    intro predIdx st vals realCache hclosed hdir hpred hmatch hgood0 K_shadow K_real P hzero hK
    let spec0 : RawCallSpec := ⟨.chain predIdx step.1 step.2, none⟩
    let restSpecs := chainTranscriptSpecs st.rawCalls.length (st.rawCalls.length + 1) rest
    have hinp0 : ∀ p blk ds, spec0.input = .chain p blk ds → p < st.rawCalls.length := by
      intro p blk ds h
      injection h with hp _ _
      simpa [hp] using hpred
    have hclosed1 : CallsClosed (st.rawCalls ++ [spec0]) :=
      callsClosed_append_singleton hclosed hinp0
    have hdir1 : DirectsBounded st.directs (st.rawCalls ++ [spec0]).length :=
      fun d hd ↦ (hdir d hd).trans (by simp)
    have hprev_eq : evalInputRaw iv k vals spec0.input =
        (fixedBytesXor (vals.getD predIdx (zeroBytes 64, zeroBytes 64)).1 step.1,
          applyDS step.2 (vals.getD predIdx (zeroBytes 64, zeroBytes 64)).2) := rfl
    have hlhs :
        (sampleVals (chainTranscriptSpecs predIdx st.rawCalls.length (step :: rest))).bind
          K_shadow =
        (PMF.uniformOfFintype State).bind fun v ↦
          (sampleVals restSpecs).bind fun vs ↦ K_shadow (v :: vs) := by
      simp only [chainTranscriptSpecs, sampleVals_cons, evalOutputRaw_none, PMF.bind_bind,
        PMF.bind_map, Function.comp_def, restSpecs]
    have hrhs :
        ((OracleComp.interpret forgetfulAnswer
            (queryTranscript (vals.getD predIdx (zeroBytes 64, zeroBytes 64))
              (step :: rest))).run realCache).bind (fun (sFin, cFin) ↦ K_real sFin cFin) =
        (forgetfulAnswer (.forward (evalInputRaw iv k vals spec0.input)) realCache).bind
          fun (v, c1) ↦
            ((OracleComp.interpret forgetfulAnswer (queryTranscript v rest)).run c1).bind
              fun (sFin, cFin) ↦ K_real sFin cFin := by
      simp only [queryTranscript_cons, queryAbsorbStep_eq, queryPerm_eq, OracleComp.interpret_bind,
        OracleComp.interpret_query, StateT.run_bind, monad_bind_eq_bind, PMF.bind_bind, hprev_eq]
      rfl
    rw [hlhs, hrhs]
    refine step_internal_unobserved iv k st vals realCache spec0.input hclosed hdir hinp0
      hmatch hgood0
      (fun v ↦ (sampleVals restSpecs).bind fun vs ↦ K_shadow (v :: vs))
      (fun v c1 ↦ ((OracleComp.interpret forgetfulAnswer (queryTranscript v rest)).run c1).bind
        fun (sFin, cFin) ↦ K_real sFin cFin) P ?_ ?_
    · intro v hc1
      refine toOuterMeasure_bind_eq_zero _ _ _ fun vs hmem ↦ ?_
      have hlen_vs : vs.length = rest.length := by
        simpa [restSpecs] using length_of_mem_support_sampleVals hmem
      have hc_all : HasRawCollision iv k st.directs
          (st.rawCalls ++ chainTranscriptSpecs predIdx st.rawCalls.length (step :: rest))
          (vals ++ v :: vs) := by
        have h1 := hasRawCollision_append_raw iv k st.directs
          (st.rawCalls ++ [spec0]) restSpecs (vals ++ [v]) vs
          hclosed1 (by simp [hmatch.len_eq]) hc1
        simpa [chainTranscriptSpecs, List.append_assoc, spec0, restSpecs] using h1
      exact hzero (v :: vs) (by simp [hlen_vs]) hc_all
    · intro v hmatch1 hgood1
      have hv_get : (vals ++ [v]).getD st.rawCalls.length (zeroBytes 64, zeroBytes 64) = v := by
        rw [list_getD_eq_getElem _ _ _ (by simp [hmatch.len_eq]),
          List.getElem_append_right (by rw [hmatch.len_eq])]
        simp [hmatch.len_eq]
      have hlen1 : (st.appendRaw spec0).rawCalls.length = st.rawCalls.length + 1 := by
        simp
      have hspecs_eq :
          chainTranscriptSpecs st.rawCalls.length (st.appendRaw spec0).rawCalls.length rest =
            restSpecs := by
        rw [hlen1]
      have hstep := ih st.rawCalls.length (st.appendRaw spec0) (vals ++ [v])
        ((evalInputRaw iv k vals spec0.input, v) :: realCache)
        hclosed1 hdir1 (by simp) hmatch1 hgood1
        (fun vs ↦ K_shadow (v :: vs)) K_real P
        (fun vs hlen_vs hc ↦ by
          have hc' : HasRawCollision iv k st.directs
              (st.rawCalls ++ chainTranscriptSpecs predIdx st.rawCalls.length (step :: rest))
              (vals ++ v :: vs) := by
            simpa [hspecs_eq, chainTranscriptSpecs, List.append_assoc, spec0, restSpecs] using hc
          exact hzero (v :: vs) (by simp [hlen_vs]) hc')
        (fun vs cFin hlen_vs hmatch_fin hgood_fin ↦ by
          have hmatch_fin' : CacheMatches iv k cFin
              (st.appendRaws (chainTranscriptSpecs predIdx st.rawCalls.length (step :: rest)))
              (vals ++ v :: vs) := by
            simpa [hspecs_eq, chainTranscriptSpecs, List.append_assoc, spec0, restSpecs] using
              hmatch_fin
          have hgood_fin' : ¬ HasRawCollision iv k st.directs
              (st.rawCalls ++ chainTranscriptSpecs predIdx st.rawCalls.length (step :: rest))
              (vals ++ v :: vs) := by
            simpa [hspecs_eq, chainTranscriptSpecs, List.append_assoc, spec0, restSpecs] using
              hgood_fin
          have hidx :
              (if rest.isEmpty then st.rawCalls.length
                else (st.appendRaw spec0).rawCalls.length + rest.length - 1) =
              (if (step :: rest).isEmpty then predIdx
                else st.rawCalls.length + (step :: rest).length - 1) := by
            cases rest <;> simp
            omega
          have hstate_eq :
              ((vals ++ [v]) ++ vs).getD
                (if rest.isEmpty then st.rawCalls.length
                  else (st.appendRaw spec0).rawCalls.length + rest.length - 1)
                (zeroBytes 64, zeroBytes 64) =
              (vals ++ v :: vs).getD
                (if (step :: rest).isEmpty then predIdx
                  else st.rawCalls.length + (step :: rest).length - 1)
                (zeroBytes 64, zeroBytes 64) := by
            rw [hidx, List.append_assoc]
            rfl
          rw [hstate_eq]
          exact hK (v :: vs) cFin (by simp [hlen_vs]) hmatch_fin' hgood_fin')
      rw [hspecs_eq, hv_get] at hstep
      exact hstep

/-! ### Coupling the SymFrog-512 encryption phases -/

private theorem step_absorbAD {β : Type} (iv : IV) (k : Key) (blks : List Rate) :
    blks ≠ [] →
    ∀ (prevIdx : ℕ) (st : TranscriptState) (vals : List State) (realCache : Cache State)
      (_hprev : st.rawCalls.length = prevIdx + 1)
      (_hclosed : CallsClosed st.rawCalls)
      (_hdir : DirectsBounded st.directs st.rawCalls.length)
      (_hmatch : CacheMatches iv k realCache st vals)
      (_hgood0 : ¬ HasRawCollision iv k st.directs st.rawCalls vals)
      (K_shadow : Rate → List RawCallSpec → List State → PMF (Option β))
      (K_real : State → List State → Cache State → PMF β)
      (P : β → Prop),
      (∀ ks0 specs vs,
        (ks0, specs) ∈ (shadowAbsorbAD prevIdx blks).support →
        vs.length = specs.length →
        HasRawCollision iv k st.directs (st.rawCalls ++ specs) (vals ++ vs) →
        (K_shadow ks0 specs vs).toOuterMeasure {x | ∃ b, x = some b ∧ P b} = 0) →
      (∀ ks0 specs vs sFin cFin,
        (ks0, specs) ∈ (shadowAbsorbAD prevIdx blks).support →
        specs.length = blks.length →
        vs.length = blks.length →
        sFin = (vals ++ vs).getD (prevIdx + blks.length) (zeroBytes 64, zeroBytes 64) →
        outputTransform sFin = ks0 →
        CacheMatches iv k cFin (st.appendRaws specs) (vals ++ vs) →
        ¬ HasRawCollision iv k st.directs (st.rawCalls ++ specs) (vals ++ vs) →
        (K_shadow ks0 specs vs).toOuterMeasure {x | ∃ b, x = some b ∧ P b} ≤
          (K_real sFin vs cFin).toOuterMeasure {b | P b}) →
      ((shadowAbsorbAD prevIdx blks).bind fun (ks0, specs) ↦
        (sampleVals specs).bind fun vs ↦ K_shadow ks0 specs vs).toOuterMeasure
        {x | ∃ b, x = some b ∧ P b} ≤
      (((OracleComp.interpret forgetfulAnswer
          (queryAbsorbBlocksLogged dsAD
            (vals.getD prevIdx (zeroBytes 64, zeroBytes 64)) blks)).run realCache).bind
        fun ((sFin, vs), cFin) ↦ K_real sFin vs cFin).toOuterMeasure {b | P b} := by
  induction blks with
  | nil => intro hne; exact (hne rfl).elim
  | cons b bs ih =>
    intro _ prevIdx st vals realCache hprev hclosed hdir hmatch hgood0 K_shadow K_real P hzero hK
    cases bs with
    | nil =>
      have hinp : ∀ p blk ds, RawInputSpec.chain prevIdx b dsAD = .chain p blk ds →
          p < st.rawCalls.length := by
        intro p blk ds h
        injection h with hp _ _
        omega
      have hlhs :
          ((shadowAbsorbAD prevIdx [b]).bind fun (ks0, specs) ↦
            (sampleVals specs).bind fun vs ↦ K_shadow ks0 specs vs) =
          (PMF.uniformOfFintype Rate).bind fun ks0 ↦
            (PMF.uniformOfFintype State).bind fun u ↦
              K_shadow ks0 [⟨.chain prevIdx b dsAD, some ks0⟩]
                [(outputTransformInv u.2 ks0, u.2)] := by
        simp only [shadowAbsorbAD_singleton, PMF.bind_map, sampleVals_singleton,
          evalOutputRaw_some, Function.comp_def]
      have hrhs :
          (((OracleComp.interpret forgetfulAnswer
              (queryAbsorbBlocksLogged dsAD
                (vals.getD prevIdx (zeroBytes 64, zeroBytes 64)) [b])).run realCache).bind
            fun ((sFin, vs), cFin) ↦ K_real sFin vs cFin) =
          (forgetfulAnswer (.forward (evalInputRaw iv k vals (.chain prevIdx b dsAD)))
              realCache).bind fun (v, c1) ↦ K_real v [v] c1 := by
        simp only [queryAbsorbBlocksLogged_cons, queryAbsorbBlocksLogged_nil, queryAbsorbStep_eq,
          queryPerm_eq, OracleComp.interpret_bind, OracleComp.interpret_query,
          OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, monad_bind_eq_bind,
          monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, evalInputRaw_chain]
        rfl
      rw [hlhs, hrhs]
      refine step_internal_observed iv k st vals realCache (.chain prevIdx b dsAD) hclosed hdir
        hinp hmatch hgood0
        (fun ks0 v ↦ K_shadow ks0 [⟨.chain prevIdx b dsAD, some ks0⟩] [v])
        (fun v c1 ↦ K_real v [v] c1) P ?_ ?_
      · intro ks0 v hc
        have hmem : (ks0, [⟨.chain prevIdx b dsAD, some ks0⟩]) ∈
            (shadowAbsorbAD prevIdx [b]).support := by
          simp only [shadowAbsorbAD_singleton, PMF.mem_support_map_iff]
          exact ⟨ks0, by simp, rfl⟩
        exact hzero ks0 _ [v] hmem rfl hc
      · intro ks0 v hout hmatch1 hgood1
        have hmem : (ks0, [⟨.chain prevIdx b dsAD, some ks0⟩]) ∈
            (shadowAbsorbAD prevIdx [b]).support := by
          simp only [shadowAbsorbAD_singleton, PMF.mem_support_map_iff]
          exact ⟨ks0, by simp, rfl⟩
        have hv_get : (vals ++ [v]).getD (prevIdx + 1) (zeroBytes 64, zeroBytes 64) = v := by
          rw [list_getD_eq_getElem _ _ _ (by simp [hmatch.len_eq, hprev]),
            List.getElem_append_right (by rw [hmatch.len_eq, hprev])]
          simp [hmatch.len_eq, hprev]
        exact hK ks0 _ [v] v _ hmem rfl rfl hv_get.symm hout hmatch1 hgood1
    | cons b' bs' =>
      let spec0 : RawCallSpec := ⟨.chain prevIdx b dsAD, none⟩
      have hinp : ∀ p blk ds, spec0.input = .chain p blk ds → p < st.rawCalls.length := by
        intro p blk ds h
        injection h with hp _ _
        omega
      have hclosed1 : CallsClosed (st.rawCalls ++ [spec0]) :=
        callsClosed_append_singleton hclosed hinp
      have hdir1 : DirectsBounded st.directs (st.rawCalls ++ [spec0]).length :=
        fun d hd ↦ (hdir d hd).trans (by simp)
      have hlhs :
          ((shadowAbsorbAD prevIdx (b :: b' :: bs')).bind fun (ks0, specs) ↦
            (sampleVals specs).bind fun vs ↦ K_shadow ks0 specs vs) =
          (PMF.uniformOfFintype State).bind fun v ↦
            (shadowAbsorbAD (prevIdx + 1) (b' :: bs')).bind fun (ks0, restSpecs) ↦
              (sampleVals restSpecs).bind fun restVs ↦
                K_shadow ks0 (spec0 :: restSpecs) (v :: restVs) := by
        simp only [shadowAbsorbAD_cons_cons, PMF.bind_bind, PMF.bind_map, Function.comp_def,
          sampleVals_cons, evalOutputRaw_none, spec0]
        rw [PMF.bind_comm]
      have hrhs :
          (((OracleComp.interpret forgetfulAnswer
              (queryAbsorbBlocksLogged dsAD
                (vals.getD prevIdx (zeroBytes 64, zeroBytes 64)) (b :: b' :: bs'))).run
                realCache).bind fun ((sFin, vs), cFin) ↦ K_real sFin vs cFin) =
          (forgetfulAnswer (.forward (evalInputRaw iv k vals spec0.input)) realCache).bind
            fun (v, c1) ↦
              (((OracleComp.interpret forgetfulAnswer
                  (queryAbsorbBlocksLogged dsAD v (b' :: bs'))).run c1).bind
                fun ((sFin, restVs), cFin) ↦ K_real sFin (v :: restVs) cFin) := by
        simp only [queryAbsorbBlocksLogged_cons, queryAbsorbStep_eq, queryPerm_eq,
          OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
          StateT.run_bind, StateT.run_pure, monad_bind_eq_bind, monad_pure_eq_pure, PMF.bind_bind,
          PMF.pure_bind, evalInputRaw_chain, spec0]
        rfl
      rw [hlhs, hrhs]
      refine step_internal_unobserved iv k st vals realCache spec0.input hclosed hdir hinp
        hmatch hgood0
        (fun v ↦ (shadowAbsorbAD (prevIdx + 1) (b' :: bs')).bind fun (ks0, restSpecs) ↦
          (sampleVals restSpecs).bind fun restVs ↦ K_shadow ks0 (spec0 :: restSpecs) (v :: restVs))
        (fun v c1 ↦ (((OracleComp.interpret forgetfulAnswer
            (queryAbsorbBlocksLogged dsAD v (b' :: bs'))).run c1).bind
          fun ((sFin, restVs), cFin) ↦ K_real sFin (v :: restVs) cFin)) P ?_ ?_
      · intro v hc1
        refine toOuterMeasure_bind_eq_zero _ _ _ fun p hp ↦
          toOuterMeasure_bind_eq_zero _ _ _ fun restVs hvs ↦ ?_
        have hlen_vs := length_of_mem_support_sampleVals hvs
        have hmem_all : (p.1, spec0 :: p.2) ∈
            (shadowAbsorbAD prevIdx (b :: b' :: bs')).support := by
          simp only [shadowAbsorbAD_cons_cons, PMF.mem_support_map_iff]
          exact ⟨p, hp, rfl⟩
        have hc_all : HasRawCollision iv k st.directs (st.rawCalls ++ spec0 :: p.2)
            (vals ++ v :: restVs) := by
          have h1 := hasRawCollision_append_raw iv k st.directs (st.rawCalls ++ [spec0])
            p.2 (vals ++ [v]) restVs hclosed1 (by simp [hmatch.len_eq]) hc1
          simpa [List.append_assoc] using h1
        exact hzero p.1 (spec0 :: p.2) (v :: restVs) hmem_all (by simp [hlen_vs]) hc_all
      · intro v hmatch1 hgood1
        have hv_get : (vals ++ [v]).getD (prevIdx + 1) (zeroBytes 64, zeroBytes 64) = v := by
          rw [list_getD_eq_getElem _ _ _ (by simp [hmatch.len_eq, hprev]),
            List.getElem_append_right (by rw [hmatch.len_eq, hprev])]
          simp [hmatch.len_eq, hprev]
        have hstep := ih (List.cons_ne_nil b' bs') (prevIdx + 1) (st.appendRaw spec0) (vals ++ [v])
          ((evalInputRaw iv k vals spec0.input, v) :: realCache)
          (by simp [hprev]) hclosed1 hdir1 hmatch1 hgood1
          (fun ks0 restSpecs restVs ↦ K_shadow ks0 (spec0 :: restSpecs) (v :: restVs))
          (fun sFin restVs cFin ↦ K_real sFin (v :: restVs) cFin) P
          (fun ks0 restSpecs restVs hp hlen_vs hc ↦ by
            have hmem_all : (ks0, spec0 :: restSpecs) ∈
                (shadowAbsorbAD prevIdx (b :: b' :: bs')).support := by
              simp only [shadowAbsorbAD_cons_cons, PMF.mem_support_map_iff]
              exact ⟨(ks0, restSpecs), hp, rfl⟩
            have hc' : HasRawCollision iv k st.directs (st.rawCalls ++ spec0 :: restSpecs)
                (vals ++ v :: restVs) := by
              simpa [List.append_assoc] using hc
            exact hzero ks0 (spec0 :: restSpecs) (v :: restVs) hmem_all (by simp [hlen_vs]) hc')
          (fun ks0 restSpecs restVs sFin cFin hp hlen_sp hlen_vs hsFin hout hmatch_fin
              hgood_fin ↦ by
            have hmem_all : (ks0, spec0 :: restSpecs) ∈
                (shadowAbsorbAD prevIdx (b :: b' :: bs')).support := by
              simp only [shadowAbsorbAD_cons_cons, PMF.mem_support_map_iff]
              exact ⟨(ks0, restSpecs), hp, rfl⟩
            have hmatch_fin' : CacheMatches iv k cFin (st.appendRaws (spec0 :: restSpecs))
                (vals ++ v :: restVs) := by
              simpa [List.append_assoc] using hmatch_fin
            have hgood_fin' : ¬ HasRawCollision iv k st.directs (st.rawCalls ++ spec0 :: restSpecs)
                (vals ++ v :: restVs) := by
              simpa [List.append_assoc] using hgood_fin
            have hsFin' : sFin = (vals ++ v :: restVs).getD (prevIdx + (b :: b' :: bs').length)
                (zeroBytes 64, zeroBytes 64) := by
              rw [hsFin, List.append_assoc]
              simp only [List.singleton_append, List.length_cons]
              congr 1
              omega
            exact hK ks0 (spec0 :: restSpecs) (v :: restVs) sFin cFin hmem_all
              (by simp [hlen_sp]) (by simp [hlen_vs]) hsFin' hout hmatch_fin' hgood_fin')
        rw [hv_get] at hstep
        exact hstep

private theorem step_encryptStream_aux {β : Type} (iv : IV) (k : Key) :
    ∀ (n : ℕ) (prevIdx : ℕ) (pt : List Byte) (ks0 : Rate)
      (st : TranscriptState) (vals : List State) (realCache : Cache State)
      (_hn : pt.length = n)
      (_hprev : st.rawCalls.length = prevIdx + 1)
      (_hks : outputTransform (vals.getD prevIdx (zeroBytes 64, zeroBytes 64)) = ks0)
      (_hclosed : CallsClosed st.rawCalls)
      (_hdir : DirectsBounded st.directs st.rawCalls.length)
      (_hmatch : CacheMatches iv k realCache st vals)
      (_hgood0 : ¬ HasRawCollision iv k st.directs st.rawCalls vals)
      (K_shadow : { ct : List Byte // ct.length = pt.length } → List RawCallSpec → List State →
        PMF (Option β))
      (K_real : { ct : List Byte // ct.length = pt.length } → State → List State → Cache State →
        PMF β)
      (P : β → Prop),
      (∀ ct specs vs,
        (ct, specs) ∈ (shadowEncryptStream prevIdx pt ks0).support →
        vs.length = specs.length →
        HasRawCollision iv k st.directs (st.rawCalls ++ specs) (vals ++ vs) →
        (K_shadow ct specs vs).toOuterMeasure {x | ∃ b, x = some b ∧ P b} = 0) →
      (∀ ct specs vs sFin cFin,
        (ct, specs) ∈ (shadowEncryptStream prevIdx pt ks0).support →
        specs.length = pt.length / 64 + 1 →
        vs.length = pt.length / 64 + 1 →
        sFin = (vals ++ vs).getD (prevIdx + (pt.length / 64 + 1)) (zeroBytes 64, zeroBytes 64) →
        CacheMatches iv k cFin (st.appendRaws specs) (vals ++ vs) →
        ¬ HasRawCollision iv k st.directs (st.rawCalls ++ specs) (vals ++ vs) →
        (K_shadow ct specs vs).toOuterMeasure {x | ∃ b, x = some b ∧ P b} ≤
          (K_real ct sFin vs cFin).toOuterMeasure {b | P b}) →
      ((shadowEncryptStream prevIdx pt ks0).bind fun (ct, specs) ↦
        (sampleVals specs).bind fun vs ↦ K_shadow ct specs vs).toOuterMeasure
        {x | ∃ b, x = some b ∧ P b} ≤
      (((OracleComp.interpret forgetfulAnswer
          (queryEncryptStreamLogged (vals.getD prevIdx (zeroBytes 64, zeroBytes 64)) pt)).run
            realCache).bind fun ((ct, sFin, vs), cFin) ↦ K_real ct sFin vs cFin).toOuterMeasure
        {b | P b} := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro prevIdx pt ks0 st vals realCache hn hprev hks hclosed hdir hmatch hgood0
      K_shadow K_real P hzero hK
    by_cases hlt : pt.length < 64
    · let ctTail : List Byte :=
        List.ofFn fun i : Fin pt.length ↦ byteXor pt[i.val] (ks0 ⟨i.val, by omega⟩)
      let ctSub : { ct : List Byte // ct.length = pt.length } := ⟨ctTail, List.length_ofFn⟩
      let spec0 : RawCallSpec := ⟨.chain prevIdx (padRateBlock ctTail) dsCT, none⟩
      have hinp : ∀ p blk ds, spec0.input = .chain p blk ds → p < st.rawCalls.length := by
        intro p blk ds h
        injection h with hp _ _
        omega
      have hlhs :
          ((shadowEncryptStream prevIdx pt ks0).bind fun (ct, specs) ↦
            (sampleVals specs).bind fun vs ↦ K_shadow ct specs vs) =
          (PMF.uniformOfFintype State).bind fun v ↦ K_shadow ctSub [spec0] [v] := by
        rw [shadowEncryptStream_of_lt prevIdx ks0 hlt]
        simp only [PMF.pure_bind, sampleVals_singleton, evalOutputRaw_none,
          PMF.bind_map, Function.comp_def, ctSub, ctTail, spec0]
      have hrhs :
          (((OracleComp.interpret forgetfulAnswer
              (queryEncryptStreamLogged (vals.getD prevIdx (zeroBytes 64, zeroBytes 64)) pt)).run
                realCache).bind fun ((ct, sFin, vs), cFin) ↦ K_real ct sFin vs cFin) =
          (forgetfulAnswer (.forward (evalInputRaw iv k vals spec0.input)) realCache).bind
            fun (v, c1) ↦ K_real ctSub v [v] c1 := by
        rw [queryEncryptStreamLogged_of_lt _ hlt]
        simp only [hks, queryAbsorbStep_eq, queryPerm_eq, OracleComp.interpret_bind,
          OracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
          monad_bind_eq_bind, monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, evalInputRaw_chain,
          ctSub, ctTail, spec0]
        rfl
      rw [hlhs, hrhs]
      refine step_internal_unobserved iv k st vals realCache spec0.input hclosed hdir hinp
        hmatch hgood0 (fun v ↦ K_shadow ctSub [spec0] [v]) (fun v c1 ↦ K_real ctSub v [v] c1) P
        ?_ ?_
      · intro v hc
        have hmem : (ctSub, [spec0]) ∈ (shadowEncryptStream prevIdx pt ks0).support := by
          rw [shadowEncryptStream_of_lt prevIdx ks0 hlt]
          simp [ctSub, ctTail, spec0]
        exact hzero ctSub [spec0] [v] hmem rfl hc
      · intro v hmatch1 hgood1
        have hmem : (ctSub, [spec0]) ∈ (shadowEncryptStream prevIdx pt ks0).support := by
          rw [shadowEncryptStream_of_lt prevIdx ks0 hlt]
          simp [ctSub, ctTail, spec0]
        have hdiv : pt.length / 64 = 0 := Nat.div_eq_of_lt hlt
        have hv_get : (vals ++ [v]).getD (prevIdx + (pt.length / 64 + 1))
            (zeroBytes 64, zeroBytes 64) = v := by
          rw [hdiv, zero_add, list_getD_eq_getElem _ _ _ (by simp [hmatch.len_eq, hprev]),
            List.getElem_append_right (by rw [hmatch.len_eq, hprev])]
          simp [hmatch.len_eq, hprev]
        exact hK ctSub [spec0] [v] v _ hmem (by simp [hdiv]) (by simp [hdiv]) hv_get.symm
          hmatch1 hgood1
    · have hdrop : (pt.drop 64).length < n := by
        rw [List.length_drop]
        omega
      let ctBlk : Rate := fun i ↦ byteXor (pt[i.val]'(by omega)) (ks0 i)
      let inp0 : RawInputSpec := .chain prevIdx ctBlk dsCT
      have hinp : ∀ p blk ds, inp0 = .chain p blk ds → p < st.rawCalls.length := by
        intro p blk ds h
        injection h with hp _ _
        omega
      let combineCt : { ct : List Byte // ct.length = (pt.drop 64).length } →
          { ct : List Byte // ct.length = pt.length } := fun rest ↦
        ⟨ctBlk.toList ++ rest.1, by
          rw [List.length_append, FixedBytes.length_toList, rest.2, List.length_drop]
          omega⟩
      have hlhs :
          ((shadowEncryptStream prevIdx pt ks0).bind fun (ct, specs) ↦
            (sampleVals specs).bind fun vs ↦ K_shadow ct specs vs) =
          (PMF.uniformOfFintype Rate).bind fun ks1 ↦
            (PMF.uniformOfFintype State).bind fun u ↦
              let v := (outputTransformInv u.2 ks1, u.2)
              (shadowEncryptStream (prevIdx + 1) (pt.drop 64) ks1).bind fun (rest, restSpecs) ↦
                (sampleVals restSpecs).bind fun restVs ↦
                  K_shadow (combineCt rest) (⟨inp0, some ks1⟩ :: restSpecs) (v :: restVs) := by
        rw [shadowEncryptStream_of_not_lt prevIdx ks0 hlt]
        simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, sampleVals_cons,
          evalOutputRaw_some, ctBlk, inp0, combineCt]
        refine congrArg (PMF.bind _) (funext fun ks1 ↦ ?_)
        rw [PMF.bind_comm]
      have hrhs :
          (((OracleComp.interpret forgetfulAnswer
              (queryEncryptStreamLogged (vals.getD prevIdx (zeroBytes 64, zeroBytes 64)) pt)).run
                realCache).bind fun ((ct, sFin, vs), cFin) ↦ K_real ct sFin vs cFin) =
          (forgetfulAnswer (.forward (evalInputRaw iv k vals inp0)) realCache).bind fun (v, c1) ↦
            (((OracleComp.interpret forgetfulAnswer (queryEncryptStreamLogged v (pt.drop 64))).run
                c1).bind fun ((rest, sFin, restVs), cFin) ↦
              K_real (combineCt rest) sFin (v :: restVs) cFin) := by
        rw [queryEncryptStreamLogged_of_not_lt _ hlt]
        simp only [hks, queryAbsorbStep_eq, queryPerm_eq, OracleComp.interpret_bind,
          OracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
          monad_bind_eq_bind, monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, evalInputRaw_chain,
          ctBlk, inp0, combineCt]
        rfl
      rw [hlhs, hrhs]
      refine step_internal_observed iv k st vals realCache inp0 hclosed hdir hinp hmatch hgood0
        (fun ks1 v ↦ (shadowEncryptStream (prevIdx + 1) (pt.drop 64) ks1).bind
          fun (rest, restSpecs) ↦ (sampleVals restSpecs).bind fun restVs ↦
            K_shadow (combineCt rest) (⟨inp0, some ks1⟩ :: restSpecs) (v :: restVs))
        (fun v c1 ↦ (((OracleComp.interpret forgetfulAnswer
            (queryEncryptStreamLogged v (pt.drop 64))).run c1).bind
          fun ((rest, sFin, restVs), cFin) ↦ K_real (combineCt rest) sFin (v :: restVs) cFin))
        P ?_ ?_
      · intro ks1 v hc1
        let spec0 : RawCallSpec := ⟨inp0, some ks1⟩
        have hclosed1 : CallsClosed (st.rawCalls ++ [spec0]) :=
          callsClosed_append_singleton hclosed hinp
        refine toOuterMeasure_bind_eq_zero _ _ _ fun p hp ↦
          toOuterMeasure_bind_eq_zero _ _ _ fun restVs hvs ↦ ?_
        have hlen_vs := length_of_mem_support_sampleVals hvs
        have hmem_all : (combineCt p.1, spec0 :: p.2) ∈
            (shadowEncryptStream prevIdx pt ks0).support := by
          rw [shadowEncryptStream_of_not_lt prevIdx ks0 hlt]
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
          exact ⟨ks1, by simp, p, hp, rfl⟩
        have hc_all : HasRawCollision iv k st.directs (st.rawCalls ++ spec0 :: p.2)
            (vals ++ v :: restVs) := by
          have h1 := hasRawCollision_append_raw iv k st.directs (st.rawCalls ++ [spec0])
            p.2 (vals ++ [v]) restVs hclosed1 (by simp [hmatch.len_eq]) hc1
          simpa [List.append_assoc] using h1
        exact hzero (combineCt p.1) (spec0 :: p.2) (v :: restVs) hmem_all (by simp [hlen_vs]) hc_all
      · intro ks1 v hout hmatch1 hgood1
        let spec0 : RawCallSpec := ⟨inp0, some ks1⟩
        have hclosed1 : CallsClosed (st.rawCalls ++ [spec0]) :=
          callsClosed_append_singleton hclosed hinp
        have hdir1 : DirectsBounded st.directs (st.rawCalls ++ [spec0]).length :=
          fun d hd ↦ (hdir d hd).trans (by simp)
        have hv_get : (vals ++ [v]).getD (prevIdx + 1) (zeroBytes 64, zeroBytes 64) = v := by
          rw [list_getD_eq_getElem _ _ _ (by simp [hmatch.len_eq, hprev]),
            List.getElem_append_right (by rw [hmatch.len_eq, hprev])]
          simp [hmatch.len_eq, hprev]
        have hstep := ih (pt.drop 64).length hdrop (prevIdx + 1) (pt.drop 64) ks1
          (st.appendRaw spec0) (vals ++ [v])
          ((evalInputRaw iv k vals inp0, v) :: realCache)
          rfl (by simp [hprev])
          (by rw [hv_get]; exact hout) hclosed1 hdir1 hmatch1 hgood1
          (fun rest restSpecs restVs ↦
            K_shadow (combineCt rest) (spec0 :: restSpecs) (v :: restVs))
          (fun rest sFin restVs cFin ↦ K_real (combineCt rest) sFin (v :: restVs) cFin) P
          (fun rest restSpecs restVs hp hlen_vs hc ↦ by
            have hmem_all : (combineCt rest, spec0 :: restSpecs) ∈
                (shadowEncryptStream prevIdx pt ks0).support := by
              rw [shadowEncryptStream_of_not_lt prevIdx ks0 hlt]
              simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
              exact ⟨ks1, by simp, (rest, restSpecs), hp, rfl⟩
            have hc' : HasRawCollision iv k st.directs (st.rawCalls ++ spec0 :: restSpecs)
                (vals ++ v :: restVs) := by
              simpa [List.append_assoc] using hc
            exact hzero (combineCt rest) (spec0 :: restSpecs) (v :: restVs) hmem_all
              (by simp [hlen_vs]) hc')
          (fun rest restSpecs restVs sFin cFin hp hlen_sp hlen_vs hsFin hmatch_fin
              hgood_fin ↦ by
            have hmem_all : (combineCt rest, spec0 :: restSpecs) ∈
                (shadowEncryptStream prevIdx pt ks0).support := by
              rw [shadowEncryptStream_of_not_lt prevIdx ks0 hlt]
              simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
              exact ⟨ks1, by simp, (rest, restSpecs), hp, rfl⟩
            have hdiv : (pt.drop 64).length / 64 + 1 = pt.length / 64 := by
              rw [List.length_drop]
              omega
            have hmatch_fin' : CacheMatches iv k cFin (st.appendRaws (spec0 :: restSpecs))
                (vals ++ v :: restVs) := by
              simpa [List.append_assoc] using hmatch_fin
            have hgood_fin' : ¬ HasRawCollision iv k st.directs (st.rawCalls ++ spec0 :: restSpecs)
                (vals ++ v :: restVs) := by
              simpa [List.append_assoc] using hgood_fin
            have hsFin' : sFin = (vals ++ v :: restVs).getD (prevIdx + (pt.length / 64 + 1))
                (zeroBytes 64, zeroBytes 64) := by
              rw [hsFin, List.append_assoc]
              simp only [List.singleton_append]
              congr 1
              omega
            exact hK (combineCt rest) (spec0 :: restSpecs) (v :: restVs) sFin cFin hmem_all
              (by rw [List.length_cons, hlen_sp, hdiv])
              (by rw [List.length_cons, hlen_vs, hdiv]) hsFin' hmatch_fin' hgood_fin')
        rw [hv_get] at hstep
        exact hstep

private theorem step_symfrogEncrypt_tag {β : Type} (iv : IV) (k : Key) (n : Nonce)
    (ad pt : List Byte) (st : TranscriptState) (vals : List State)
    (s1 : State) (ks0 : Rate) (adSpecs : List RawCallSpec) (adVs : List State)
    (ct : { l : List Byte // l.length = pt.length }) (ctSpecs : List RawCallSpec)
    (ctVs : List State) (s3 : State) (c3 : Cache State)
    (hclosed2 : CallsClosed (((st.appendRaw ⟨.init n, none⟩).appendRaws adSpecs).rawCalls))
    (hdir2 : DirectsBounded st.directs
      (((st.appendRaw ⟨.init n, none⟩).appendRaws adSpecs).rawCalls).length)
    (hpAd : (ks0, adSpecs) ∈ (shadowAbsorbAD st.rawCalls.length (splitPadBlocks ad)).support)
    (hlen_ad : adSpecs.length = (splitPadBlocks ad).length)
    (hlen_adVs : adVs.length = (splitPadBlocks ad).length)
    (hpCt : (ct, ctSpecs) ∈
      (shadowEncryptStream (st.rawCalls.length + adSpecs.length) pt ks0).support)
    (hlen_ct : ctSpecs.length = pt.length / 64 + 1)
    (hlen_ctVs : ctVs.length = pt.length / 64 + 1)
    (hs3 : s3 = (((vals ++ [s1]) ++ adVs) ++ ctVs).getD
      (st.rawCalls.length + adSpecs.length + (pt.length / 64 + 1)) (zeroBytes 64, zeroBytes 64))
    (hmatch3 : CacheMatches iv k c3
      (((st.appendRaw ⟨.init n, none⟩).appendRaws adSpecs).appendRaws ctSpecs)
      (((vals ++ [s1]) ++ adVs) ++ ctVs))
    (hgood3 : ¬ HasRawCollision iv k
      (((st.appendRaw ⟨.init n, none⟩).appendRaws adSpecs).directs)
      ((((st.appendRaw ⟨.init n, none⟩).appendRaws adSpecs).rawCalls) ++ ctSpecs)
      (((vals ++ [s1]) ++ adVs) ++ ctVs))
    (K_shadow : (FixedBytes pt.length × Tag) → List RawCallSpec → List State → PMF (Option β))
    (K_real : (FixedBytes pt.length × Tag) → List State → Cache State → PMF β)
    (P : β → Prop)
    (hzero : ∀ res specs vs,
      (res, specs) ∈ (shadowSymfrogEncrypt st.rawCalls.length n ad pt).support →
      vs.length = specs.length →
      HasRawCollision iv k st.directs (st.rawCalls ++ specs) (vals ++ vs) →
      (K_shadow res specs vs).toOuterMeasure {x | ∃ b, x = some b ∧ P b} = 0)
    (hK : ∀ res specs vs cFin,
      (res, specs) ∈ (shadowSymfrogEncrypt st.rawCalls.length n ad pt).support →
      vs.length = specs.length →
      CacheMatches iv k cFin (st.appendRaws specs) (vals ++ vs) →
      ¬ HasRawCollision iv k st.directs (st.rawCalls ++ specs) (vals ++ vs) →
      (K_shadow res specs vs).toOuterMeasure {x | ∃ b, x = some b ∧ P b} ≤
        (K_real res vs cFin).toOuterMeasure {b | P b}) :
    ((PMF.uniformOfFintype Rate).bind fun ksTag ↦
      (PMF.uniformOfFintype State).bind fun u4 ↦
        K_shadow (FixedBytes.ofListExact ct.1 ct.2, tagFromRate ksTag)
          (⟨.init n, none⟩ :: adSpecs ++ ctSpecs ++
            [⟨.chain (st.rawCalls.length + adSpecs.length + ctSpecs.length)
              (zeroBytes 64) dsTAG, some ksTag⟩])
          (s1 :: adVs ++ ctVs ++ [(outputTransformInv u4.2 ksTag, u4.2)])).toOuterMeasure
      {x | ∃ b, x = some b ∧ P b} ≤
    ((forgetfulAnswer (.forward (s3.1, applyDS dsTAG s3.2)) c3).bind fun (s4, c4) ↦
      K_real (FixedBytes.ofListExact ct.1 ct.2, tagFromRate (outputTransform s4))
        (s1 :: adVs ++ ctVs ++ [s4]) c4).toOuterMeasure {b | P b} := by
  let baseIdx := st.rawCalls.length
  let specInit : RawCallSpec := ⟨.init n, none⟩
  let st3 := ((st.appendRaw specInit).appendRaws adSpecs).appendRaws ctSpecs
  let vals3 := ((vals ++ [s1]) ++ adVs) ++ ctVs
  have hclosed3 : CallsClosed st3.rawCalls :=
    callsClosed_append_shadowEncryptStream hclosed2
      (by simp; omega) hpCt
  have hdir3 : DirectsBounded st3.directs st3.rawCalls.length := fun d hd ↦ by
    have := hdir2 d hd
    simp only [TranscriptState.appendRaw_rawCalls, TranscriptState.appendRaws_rawCalls,
      List.length_append, List.length_singleton, st3] at this ⊢
    omega
  let inpFin : RawInputSpec :=
    .chain (st.rawCalls.length + adSpecs.length + ctSpecs.length) (zeroBytes 64) dsTAG
  have hinp_fin : ∀ p blk ds, inpFin = .chain p blk ds → p < st3.rawCalls.length := by
    intro p blk ds h
    injection h with hp _ _
    simp only [st3, TranscriptState.appendRaw_rawCalls, TranscriptState.appendRaws_rawCalls,
      List.length_append, List.length_singleton] at hp ⊢
    omega
  have hs3_eval : (s3.1, applyDS dsTAG s3.2) = evalInputRaw iv k vals3 inpFin := by
    simp only [evalInputRaw_chain, inpFin, fixedBytesXor_zero]
    have hget_s3 : vals3.getD (st.rawCalls.length + adSpecs.length + ctSpecs.length)
        (zeroBytes 64, zeroBytes 64) = s3 := by
      rw [hs3, hlen_ct]
    rw [hget_s3]
  rw [hs3_eval]
  have hfin := step_internal_observed iv k st3 vals3 c3 inpFin hclosed3 hdir3 hinp_fin
    hmatch3 hgood3
    (fun ksTag s4 ↦ K_shadow (FixedBytes.ofListExact ct.1 ct.2, tagFromRate ksTag)
      (⟨.init n, none⟩ :: adSpecs ++ ctSpecs ++
        [⟨.chain (st.rawCalls.length + adSpecs.length + ctSpecs.length)
          (zeroBytes 64) dsTAG, some ksTag⟩])
      (s1 :: adVs ++ ctVs ++ [s4]))
    (fun s4 c4 ↦ K_real (FixedBytes.ofListExact ct.1 ct.2, tagFromRate (outputTransform s4))
      (s1 :: adVs ++ ctVs ++ [s4]) c4) P
  refine hfin ?_ ?_
  · intro ksTag s4 hc4
    have hmem :
        ((FixedBytes.ofListExact ct.1 ct.2, tagFromRate ksTag),
          specInit :: adSpecs ++ ctSpecs ++ [⟨inpFin, some ksTag⟩]) ∈
        (shadowSymfrogEncrypt baseIdx n ad pt).support := by
      simp only [shadowSymfrogEncrypt_eq, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
      exact ⟨(ks0, adSpecs), hpAd, (ct, ctSpecs), hpCt, ksTag, by simp, rfl⟩
    have hlen_vs : (s1 :: adVs ++ ctVs ++ [s4]).length =
        (specInit :: adSpecs ++ ctSpecs ++ [RawCallSpec.mk inpFin (some ksTag)]).length := by
      simp [hlen_ad, hlen_adVs, hlen_ct, hlen_ctVs]
    have hc4' : HasRawCollision iv k st.directs
        (st.rawCalls ++ (specInit :: adSpecs ++ ctSpecs ++ [⟨inpFin, some ksTag⟩]))
        (vals ++ (s1 :: adVs ++ ctVs ++ [s4])) := by
      simpa [st3, vals3, List.append_assoc] using hc4
    exact hzero _ _ _ hmem hlen_vs hc4'
  · intro ksTag s4 hout4 hmatch4 hgood4
    have hmem :
        ((FixedBytes.ofListExact ct.1 ct.2, tagFromRate ksTag),
          specInit :: adSpecs ++ ctSpecs ++ [⟨inpFin, some ksTag⟩]) ∈
        (shadowSymfrogEncrypt baseIdx n ad pt).support := by
      simp only [shadowSymfrogEncrypt_eq, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
      exact ⟨(ks0, adSpecs), hpAd, (ct, ctSpecs), hpCt, ksTag, by simp, rfl⟩
    have hlen_vs : (s1 :: adVs ++ ctVs ++ [s4]).length =
        (specInit :: adSpecs ++ ctSpecs ++ [RawCallSpec.mk inpFin (some ksTag)]).length := by
      simp [hlen_ad, hlen_adVs, hlen_ct, hlen_ctVs]
    have hmatch4' : CacheMatches iv k ((evalInputRaw iv k vals3 inpFin, s4) :: c3)
        (st.appendRaws (specInit :: adSpecs ++ ctSpecs ++ [⟨inpFin, some ksTag⟩]))
        (vals ++ (s1 :: adVs ++ ctVs ++ [s4])) := by
      simpa [st3, vals3, List.append_assoc] using hmatch4
    have hgood4' : ¬ HasRawCollision iv k st.directs
        (st.rawCalls ++ (specInit :: adSpecs ++ ctSpecs ++ [⟨inpFin, some ksTag⟩]))
        (vals ++ (s1 :: adVs ++ ctVs ++ [s4])) := by
      simpa [st3, vals3, List.append_assoc] using hgood4
    rw [hout4]
    exact hK _ _ _ _ hmem hlen_vs hmatch4' hgood4'

/-- Full encryption-query coupling between `shadowSymfrogEncrypt` and
`querySymfrogEncryptLogged`. -/
theorem step_symfrogEncrypt {β : Type} (iv : IV) (k : Key) (n : Nonce)
    (ad pt : List Byte) (st : TranscriptState) (vals : List State) (realCache : Cache State)
    (hclosed : CallsClosed st.rawCalls)
    (hdir : DirectsBounded st.directs st.rawCalls.length)
    (hmatch : CacheMatches iv k realCache st vals)
    (hgood0 : ¬ HasRawCollision iv k st.directs st.rawCalls vals)
    (K_shadow : (FixedBytes pt.length × Tag) → List RawCallSpec → List State → PMF (Option β))
    (K_real : (FixedBytes pt.length × Tag) → List State → Cache State → PMF β)
    (P : β → Prop)
    (hzero : ∀ res specs vs,
      (res, specs) ∈ (shadowSymfrogEncrypt st.rawCalls.length n ad pt).support →
      vs.length = specs.length →
      HasRawCollision iv k st.directs (st.rawCalls ++ specs) (vals ++ vs) →
      (K_shadow res specs vs).toOuterMeasure {x | ∃ b, x = some b ∧ P b} = 0)
    (hK : ∀ res specs vs cFin,
      (res, specs) ∈ (shadowSymfrogEncrypt st.rawCalls.length n ad pt).support →
      vs.length = specs.length →
      CacheMatches iv k cFin (st.appendRaws specs) (vals ++ vs) →
      ¬ HasRawCollision iv k st.directs (st.rawCalls ++ specs) (vals ++ vs) →
      (K_shadow res specs vs).toOuterMeasure {x | ∃ b, x = some b ∧ P b} ≤
        (K_real res vs cFin).toOuterMeasure {b | P b}) :
    ((shadowSymfrogEncrypt st.rawCalls.length n ad pt).bind fun (res, specs) ↦
      (sampleVals specs).bind fun vs ↦ K_shadow res specs vs).toOuterMeasure
      {x | ∃ b, x = some b ∧ P b} ≤
    (((OracleComp.interpret forgetfulAnswer
        (querySymfrogEncryptLogged iv k n ad pt)).run realCache).bind
      fun ((res, vs), cFin) ↦ K_real res vs cFin).toOuterMeasure {b | P b} := by
  let baseIdx := st.rawCalls.length
  let specInit : RawCallSpec := ⟨.init n, none⟩
  have hinp_init : ∀ p blk ds, specInit.input = .chain p blk ds → p < st.rawCalls.length := by
    intro p blk ds h
    simp [specInit] at h
  have hclosed1 : CallsClosed (st.rawCalls ++ [specInit]) :=
    callsClosed_append_singleton hclosed hinp_init
  have hdir1 : DirectsBounded st.directs (st.rawCalls ++ [specInit]).length :=
    fun d hd ↦ (hdir d hd).trans (by simp)
  have hne_ad : splitPadBlocks ad ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [length_splitPadBlocks] at this
  have hlhs :
      ((shadowSymfrogEncrypt baseIdx n ad pt).bind fun (res, specs) ↦
        (sampleVals specs).bind fun vs ↦ K_shadow res specs vs) =
      (PMF.uniformOfFintype State).bind fun s1 ↦
        (shadowAbsorbAD baseIdx (splitPadBlocks ad)).bind fun (ks0, adSpecs) ↦
          (sampleVals adSpecs).bind fun adVs ↦
            (shadowEncryptStream (baseIdx + adSpecs.length) pt ks0).bind fun (ct, ctSpecs) ↦
              (sampleVals ctSpecs).bind fun ctVs ↦
                (PMF.uniformOfFintype Rate).bind fun ksTag ↦
                  (PMF.uniformOfFintype State).bind fun u4 ↦
                    let s4 := (outputTransformInv u4.2 ksTag, u4.2)
                    K_shadow (FixedBytes.ofListExact ct.1 ct.2, tagFromRate ksTag)
                      (specInit :: adSpecs ++ ctSpecs ++
                        [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length)
                          (zeroBytes 64) dsTAG, some ksTag⟩])
                      (s1 :: adVs ++ ctVs ++ [s4]) := by
    simp only [shadowSymfrogEncrypt_eq, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    have hsplit : ∀ (ks0 : Rate) (adSpecs : List RawCallSpec)
        (ct : { l : List Byte // l.length = pt.length }) (ctSpecs : List RawCallSpec)
        (ksTag : Rate),
        (sampleVals (specInit :: adSpecs ++ ctSpecs ++
            [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length)
              (zeroBytes 64) dsTAG, some ksTag⟩])).bind
          (fun vs ↦ K_shadow (FixedBytes.ofListExact ct.1 ct.2, tagFromRate ksTag)
            (specInit :: adSpecs ++ ctSpecs ++
              [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length)
                (zeroBytes 64) dsTAG, some ksTag⟩]) vs) =
        (PMF.uniformOfFintype State).bind fun s1 ↦
          (sampleVals adSpecs).bind fun adVs ↦
            (sampleVals ctSpecs).bind fun ctVs ↦
              (PMF.uniformOfFintype State).bind fun u4 ↦
                K_shadow (FixedBytes.ofListExact ct.1 ct.2, tagFromRate ksTag)
                  (specInit :: adSpecs ++ ctSpecs ++
                    [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length)
                      (zeroBytes 64) dsTAG, some ksTag⟩])
                  (s1 :: adVs ++ ctVs ++ [(outputTransformInv u4.2 ksTag, u4.2)]) := by
      intro ks0 adSpecs ct ctSpecs ksTag
      simp only [List.cons_append, sampleVals_cons, sampleVals_nil, sampleVals_append,
        evalOutputRaw_none, evalOutputRaw_some, PMF.bind_bind, PMF.bind_map,
        PMF.map_bind, PMF.map_comp, PMF.pure_bind, Function.comp_def, specInit]
    have hstep1 :
        ((shadowAbsorbAD baseIdx (splitPadBlocks ad)).bind fun (ks0, adSpecs) ↦
          (shadowEncryptStream (baseIdx + adSpecs.length) pt ks0).bind fun (ct, ctSpecs) ↦
            (PMF.uniformOfFintype Rate).bind fun ksTag ↦
              (sampleVals (specInit :: adSpecs ++ ctSpecs ++
                [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length)
                  (zeroBytes 64) dsTAG, some ksTag⟩])).bind
                fun vs ↦ K_shadow (FixedBytes.ofListExact ct.1 ct.2, tagFromRate ksTag)
                  (specInit :: adSpecs ++ ctSpecs ++
                    [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length)
                      (zeroBytes 64) dsTAG, some ksTag⟩]) vs) =
        ((shadowAbsorbAD baseIdx (splitPadBlocks ad)).bind fun (ks0, adSpecs) ↦
          (PMF.uniformOfFintype State).bind fun s1 ↦
            (sampleVals adSpecs).bind fun adVs ↦
              (shadowEncryptStream (baseIdx + adSpecs.length) pt ks0).bind fun (ct, ctSpecs) ↦
                (sampleVals ctSpecs).bind fun ctVs ↦
                  (PMF.uniformOfFintype Rate).bind fun ksTag ↦
                    (PMF.uniformOfFintype State).bind fun u4 ↦
                      K_shadow (FixedBytes.ofListExact ct.1 ct.2, tagFromRate ksTag)
                        (specInit :: adSpecs ++ ctSpecs ++
                          [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length)
                            (zeroBytes 64) dsTAG, some ksTag⟩])
                        (s1 :: adVs ++ ctVs ++ [(outputTransformInv u4.2 ksTag, u4.2)])) := by
      refine congrArg (PMF.bind _) (funext fun (ks0, adSpecs) ↦ ?_)
      have hmid :
          ((shadowEncryptStream (baseIdx + adSpecs.length) pt ks0).bind fun (ct, ctSpecs) ↦
            (PMF.uniformOfFintype Rate).bind fun ksTag ↦
              (sampleVals (specInit :: adSpecs ++ ctSpecs ++
                [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length)
                  (zeroBytes 64) dsTAG, some ksTag⟩])).bind
                fun vs ↦ K_shadow (FixedBytes.ofListExact ct.1 ct.2, tagFromRate ksTag)
                  (specInit :: adSpecs ++ ctSpecs ++
                    [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length)
                      (zeroBytes 64) dsTAG, some ksTag⟩]) vs) =
          ((shadowEncryptStream (baseIdx + adSpecs.length) pt ks0).bind fun (ct, ctSpecs) ↦
            (PMF.uniformOfFintype State).bind fun s1 ↦
              (sampleVals adSpecs).bind fun adVs ↦
                (sampleVals ctSpecs).bind fun ctVs ↦
                  (PMF.uniformOfFintype Rate).bind fun ksTag ↦
                    (PMF.uniformOfFintype State).bind fun u4 ↦
                      K_shadow (FixedBytes.ofListExact ct.1 ct.2, tagFromRate ksTag)
                        (specInit :: adSpecs ++ ctSpecs ++
                          [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length)
                            (zeroBytes 64) dsTAG, some ksTag⟩])
                        (s1 :: adVs ++ ctVs ++ [(outputTransformInv u4.2 ksTag, u4.2)])) := by
        refine congrArg (PMF.bind _) (funext fun (ct, ctSpecs) ↦ ?_)
        have hks :
            ((PMF.uniformOfFintype Rate).bind fun ksTag ↦
              (sampleVals (specInit :: adSpecs ++ ctSpecs ++
                [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length)
                  (zeroBytes 64) dsTAG, some ksTag⟩])).bind
                fun vs ↦ K_shadow (FixedBytes.ofListExact ct.1 ct.2, tagFromRate ksTag)
                  (specInit :: adSpecs ++ ctSpecs ++
                    [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length)
                      (zeroBytes 64) dsTAG, some ksTag⟩]) vs) =
            ((PMF.uniformOfFintype Rate).bind fun ksTag ↦
              (PMF.uniformOfFintype State).bind fun s1 ↦
                (sampleVals adSpecs).bind fun adVs ↦
                  (sampleVals ctSpecs).bind fun ctVs ↦
                    (PMF.uniformOfFintype State).bind fun u4 ↦
                      K_shadow (FixedBytes.ofListExact ct.1 ct.2, tagFromRate ksTag)
                        (specInit :: adSpecs ++ ctSpecs ++
                          [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length)
                            (zeroBytes 64) dsTAG, some ksTag⟩])
                        (s1 :: adVs ++ ctVs ++ [(outputTransformInv u4.2 ksTag, u4.2)])) :=
          congrArg (PMF.bind _) (funext fun ksTag ↦ hsplit ks0 adSpecs ct ctSpecs ksTag)
        refine hks.trans ?_
        rw [PMF.bind_comm]
        refine congrArg (PMF.bind _) (funext fun s1 ↦ ?_)
        rw [PMF.bind_comm]
        refine congrArg (PMF.bind _) (funext fun adVs ↦ ?_)
        rw [PMF.bind_comm]
      refine hmid.trans ?_
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun s1 ↦ ?_)
      rw [PMF.bind_comm]
    exact hstep1.trans (PMF.bind_comm _ _ _)
  have hrhs :
      (((OracleComp.interpret forgetfulAnswer
          (querySymfrogEncryptLogged iv k n ad pt)).run realCache).bind
        fun ((res, vs), cFin) ↦ K_real res vs cFin) =
      (forgetfulAnswer (.forward (evalInputRaw iv k vals specInit.input)) realCache).bind
        fun (s1, c1) ↦
          ((OracleComp.interpret forgetfulAnswer
              (queryAbsorbBlocksLogged dsAD s1 (splitPadBlocks ad))).run c1).bind
            fun ((s2, adVs), c2) ↦
              ((OracleComp.interpret forgetfulAnswer
                  (queryEncryptStreamLogged s2 pt)).run c2).bind
                fun ((ct, s3, ctVs), c3) ↦
                  (forgetfulAnswer (.forward (s3.1, applyDS dsTAG s3.2)) c3).bind
                    fun (s4, c4) ↦
                      K_real (FixedBytes.ofListExact ct.1 ct.2, tagFromRate (outputTransform s4))
                        (s1 :: adVs ++ ctVs ++ [s4]) c4 := by
    simp only [querySymfrogEncryptLogged_eq, queryPerm_eq, OracleComp.interpret_bind,
      OracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
      monad_bind_eq_bind, monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, evalInputRaw_init,
      specInit]
    rfl
  rw [hlhs, hrhs]
  refine step_internal_unobserved iv k st vals realCache specInit.input hclosed hdir hinp_init
    hmatch hgood0
    (fun s1 ↦
      (shadowAbsorbAD baseIdx (splitPadBlocks ad)).bind fun (ks0, adSpecs) ↦
        (sampleVals adSpecs).bind fun adVs ↦
          (shadowEncryptStream (baseIdx + adSpecs.length) pt ks0).bind fun (ct, ctSpecs) ↦
            (sampleVals ctSpecs).bind fun ctVs ↦
              (PMF.uniformOfFintype Rate).bind fun ksTag ↦
                (PMF.uniformOfFintype State).bind fun u4 ↦
                  K_shadow (FixedBytes.ofListExact ct.1 ct.2, tagFromRate ksTag)
                    (specInit :: adSpecs ++ ctSpecs ++
                      [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length)
                        (zeroBytes 64) dsTAG, some ksTag⟩])
                    (s1 :: adVs ++ ctVs ++ [(outputTransformInv u4.2 ksTag, u4.2)]))
    (fun s1 c1 ↦
      ((OracleComp.interpret forgetfulAnswer
          (queryAbsorbBlocksLogged dsAD s1 (splitPadBlocks ad))).run c1).bind
        fun ((s2, adVs), c2) ↦
          ((OracleComp.interpret forgetfulAnswer
              (queryEncryptStreamLogged s2 pt)).run c2).bind
            fun ((ct, s3, ctVs), c3) ↦
              (forgetfulAnswer (.forward (s3.1, applyDS dsTAG s3.2)) c3).bind
                fun (s4, c4) ↦
                  K_real (FixedBytes.ofListExact ct.1 ct.2, tagFromRate (outputTransform s4))
                    (s1 :: adVs ++ ctVs ++ [s4]) c4) P ?_ ?_
  · intro s1 hc1
    refine toOuterMeasure_bind_eq_zero _ _ _ fun pAd hpAd ↦
      toOuterMeasure_bind_eq_zero _ _ _ fun adVs hadVs ↦
        toOuterMeasure_bind_eq_zero _ _ _ fun pCt hpCt ↦
          toOuterMeasure_bind_eq_zero _ _ _ fun ctVs hctVs ↦
            toOuterMeasure_bind_eq_zero _ _ _ fun ksTag _ ↦
              toOuterMeasure_bind_eq_zero _ _ _ fun u4 _ ↦ ?_
    let s4 := (outputTransformInv u4.2 ksTag, u4.2)
    let specFin : RawCallSpec :=
      ⟨.chain (baseIdx + pAd.2.length + pCt.2.length) (zeroBytes 64) dsTAG, some ksTag⟩
    have hmem :
        ((FixedBytes.ofListExact pCt.1.1 pCt.1.2, tagFromRate ksTag),
          specInit :: pAd.2 ++ pCt.2 ++ [specFin]) ∈
        (shadowSymfrogEncrypt baseIdx n ad pt).support := by
      simp only [shadowSymfrogEncrypt_eq, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
      exact ⟨pAd, hpAd, pCt, hpCt, ksTag, by simp, rfl⟩
    have hlen_vs : (s1 :: adVs ++ ctVs ++ [s4]).length =
        (specInit :: pAd.2 ++ pCt.2 ++ [specFin]).length := by
      simp [length_of_mem_support_sampleVals hadVs, length_of_mem_support_sampleVals hctVs]
    have hc_all : HasRawCollision iv k st.directs
        (st.rawCalls ++ (specInit :: pAd.2 ++ pCt.2 ++ [specFin]))
        (vals ++ (s1 :: adVs ++ ctVs ++ [s4])) := by
      have h1 := hasRawCollision_append_raw iv k st.directs
        (st.rawCalls ++ [specInit]) (pAd.2 ++ pCt.2 ++ [specFin])
        (vals ++ [s1]) (adVs ++ ctVs ++ [s4]) hclosed1 (by simp [hmatch.len_eq]) hc1
      simpa [List.append_assoc] using h1
    exact hzero _ _ _ hmem hlen_vs hc_all
  · intro s1 hmatch1 hgood1
    have hs1_get : (vals ++ [s1]).getD baseIdx (zeroBytes 64, zeroBytes 64) = s1 := by
      rw [list_getD_eq_getElem _ _ _ (by simp [hmatch.len_eq, baseIdx]),
        List.getElem_append_right (by rw [hmatch.len_eq])]
      simp [hmatch.len_eq, baseIdx]
    have hstepAd := step_absorbAD iv k (splitPadBlocks ad) hne_ad baseIdx (st.appendRaw specInit)
      (vals ++ [s1]) ((evalInputRaw iv k vals specInit.input, s1) :: realCache)
      (by simp [baseIdx]) hclosed1 hdir1 hmatch1 hgood1
      (fun ks0 adSpecs adVs ↦
        (shadowEncryptStream (baseIdx + adSpecs.length) pt ks0).bind fun (ct, ctSpecs) ↦
          (sampleVals ctSpecs).bind fun ctVs ↦
            (PMF.uniformOfFintype Rate).bind fun ksTag ↦
              (PMF.uniformOfFintype State).bind fun u4 ↦
                K_shadow (FixedBytes.ofListExact ct.1 ct.2, tagFromRate ksTag)
                  (specInit :: adSpecs ++ ctSpecs ++
                    [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length)
                      (zeroBytes 64) dsTAG, some ksTag⟩])
                  (s1 :: adVs ++ ctVs ++ [(outputTransformInv u4.2 ksTag, u4.2)]))
      (fun s2 adVs c2 ↦
        ((OracleComp.interpret forgetfulAnswer (queryEncryptStreamLogged s2 pt)).run c2).bind
          fun ((ct, s3, ctVs), c3) ↦
            (forgetfulAnswer (.forward (s3.1, applyDS dsTAG s3.2)) c3).bind
              fun (s4, c4) ↦
                K_real (FixedBytes.ofListExact ct.1 ct.2, tagFromRate (outputTransform s4))
                  (s1 :: adVs ++ ctVs ++ [s4]) c4) P
      (fun ks0 adSpecs adVs hpAd hlen_adVs hc2 ↦ by
        have hclosed2 : CallsClosed ((st.appendRaw specInit).rawCalls ++ adSpecs) :=
          callsClosed_append_shadowAbsorbAD hclosed1 (by simp [baseIdx]) hpAd
        refine toOuterMeasure_bind_eq_zero _ _ _ fun pCt hpCt ↦
          toOuterMeasure_bind_eq_zero _ _ _ fun ctVs hctVs ↦
            toOuterMeasure_bind_eq_zero _ _ _ fun ksTag _ ↦
              toOuterMeasure_bind_eq_zero _ _ _ fun u4 _ ↦ ?_
        let s4 := (outputTransformInv u4.2 ksTag, u4.2)
        let specFin : RawCallSpec :=
          ⟨.chain (baseIdx + adSpecs.length + pCt.2.length) (zeroBytes 64) dsTAG, some ksTag⟩
        have hmem :
            ((FixedBytes.ofListExact pCt.1.1 pCt.1.2, tagFromRate ksTag),
              specInit :: adSpecs ++ pCt.2 ++ [specFin]) ∈
            (shadowSymfrogEncrypt baseIdx n ad pt).support := by
          simp only [shadowSymfrogEncrypt_eq, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
          exact ⟨(ks0, adSpecs), hpAd, pCt, hpCt, ksTag, by simp, rfl⟩
        have hlen_vs : (s1 :: adVs ++ ctVs ++ [s4]).length =
            (specInit :: adSpecs ++ pCt.2 ++ [specFin]).length := by
          simp [hlen_adVs, length_of_mem_support_sampleVals hctVs]
        have hc_all : HasRawCollision iv k st.directs
            (st.rawCalls ++ (specInit :: adSpecs ++ pCt.2 ++ [specFin]))
            (vals ++ (s1 :: adVs ++ ctVs ++ [s4])) := by
          have h1 := hasRawCollision_append_raw iv k st.directs
            ((st.appendRaw specInit).rawCalls ++ adSpecs) (pCt.2 ++ [specFin])
            ((vals ++ [s1]) ++ adVs) (ctVs ++ [s4])
            hclosed2 (by simp [hmatch.len_eq, hlen_adVs]) hc2
          simpa [List.append_assoc] using h1
        exact hzero _ _ _ hmem hlen_vs hc_all)
      (fun ks0 adSpecs adVs s2 c2 hpAd hlen_ad hlen_adVs hs2 hout2 hmatch2 hgood2 ↦ by
        have hclosed2 : CallsClosed (((st.appendRaw specInit).appendRaws adSpecs).rawCalls) :=
          callsClosed_append_shadowAbsorbAD hclosed1 (by simp [baseIdx]) hpAd
        have hdir2 : DirectsBounded st.directs
            (((st.appendRaw specInit).appendRaws adSpecs).rawCalls).length := fun d hd ↦ by
          have := hdir1 d hd
          simp only [TranscriptState.appendRaw_rawCalls, TranscriptState.appendRaws_rawCalls,
            List.length_append, List.length_singleton] at this ⊢
          omega
        have hs2_eq : s2 = ((vals ++ [s1]) ++ adVs).getD (baseIdx + adSpecs.length)
            (zeroBytes 64, zeroBytes 64) := by
          rw [hs2, hlen_ad]
        rw [hs2_eq]
        refine step_encryptStream_aux iv k pt.length (baseIdx + adSpecs.length) pt ks0
          ((st.appendRaw specInit).appendRaws adSpecs) ((vals ++ [s1]) ++ adVs) c2
          rfl (by simp [baseIdx]; omega)
          (by rw [← hs2_eq]; exact hout2) hclosed2 hdir2 hmatch2 hgood2
          (fun ct ctSpecs ctVs ↦
            (PMF.uniformOfFintype Rate).bind fun ksTag ↦
              (PMF.uniformOfFintype State).bind fun u4 ↦
                K_shadow (FixedBytes.ofListExact ct.1 ct.2, tagFromRate ksTag)
                  (specInit :: adSpecs ++ ctSpecs ++
                    [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length)
                      (zeroBytes 64) dsTAG, some ksTag⟩])
                  (s1 :: adVs ++ ctVs ++ [(outputTransformInv u4.2 ksTag, u4.2)]))
          (fun ct s3 ctVs c3 ↦
            (forgetfulAnswer (.forward (s3.1, applyDS dsTAG s3.2)) c3).bind
              fun (s4, c4) ↦
                K_real (FixedBytes.ofListExact ct.1 ct.2, tagFromRate (outputTransform s4))
                  (s1 :: adVs ++ ctVs ++ [s4]) c4) P ?_ ?_
        · intro ct ctSpecs ctVs hpCt hlen_ctVs hc3
          have hclosed3 : CallsClosed
              ((((st.appendRaw specInit).appendRaws adSpecs).rawCalls) ++ ctSpecs) :=
            callsClosed_append_shadowEncryptStream hclosed2 (by simp [baseIdx]; omega) hpCt
          refine toOuterMeasure_bind_eq_zero _ _ _ fun ksTag _ ↦
            toOuterMeasure_bind_eq_zero _ _ _ fun u4 _ ↦ ?_
          let s4 := (outputTransformInv u4.2 ksTag, u4.2)
          let specFin : RawCallSpec :=
            ⟨.chain (baseIdx + adSpecs.length + ctSpecs.length) (zeroBytes 64) dsTAG, some ksTag⟩
          have hmem :
              ((FixedBytes.ofListExact ct.1 ct.2, tagFromRate ksTag),
                specInit :: adSpecs ++ ctSpecs ++ [specFin]) ∈
              (shadowSymfrogEncrypt baseIdx n ad pt).support := by
            simp only [shadowSymfrogEncrypt_eq, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
            exact ⟨(ks0, adSpecs), hpAd, (ct, ctSpecs), hpCt, ksTag, by simp, rfl⟩
          have hlen_vs : (s1 :: adVs ++ ctVs ++ [s4]).length =
              (specInit :: adSpecs ++ ctSpecs ++ [specFin]).length := by
            simp [hlen_ad, hlen_adVs, hlen_ctVs]
          have hc_all : HasRawCollision iv k st.directs
              (st.rawCalls ++ (specInit :: adSpecs ++ ctSpecs ++ [specFin]))
              (vals ++ (s1 :: adVs ++ ctVs ++ [s4])) := by
            have h1 := hasRawCollision_append_raw iv k st.directs
              ((((st.appendRaw specInit).appendRaws adSpecs).rawCalls) ++ ctSpecs) [specFin]
              (((vals ++ [s1]) ++ adVs) ++ ctVs) [s4]
              hclosed3 (by simp [hmatch.len_eq, hlen_ad, hlen_adVs, hlen_ctVs]) hc3
            simpa [List.append_assoc] using h1
          exact hzero _ _ _ hmem hlen_vs hc_all
        · intro ct ctSpecs ctVs s3 c3 hpCt hlen_ct hlen_ctVs hs3 hmatch3 hgood3
          exact step_symfrogEncrypt_tag iv k n ad pt st vals s1 ks0 adSpecs adVs ct ctSpecs ctVs
            s3 c3 hclosed2 hdir2 hpAd hlen_ad hlen_adVs hpCt hlen_ct hlen_ctVs hs3 hmatch3 hgood3
            K_shadow K_real P hzero hK)
    rw [hs1_get] at hstepAd
    exact hstepAd


end Papers.arxiv_2602_17900
