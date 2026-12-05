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

public import CslibFrontier.Languages.Probabilistic.RandomPermutation
public import Papers.arxiv_2602_17900.AEAD
public import Papers.arxiv_2602_17900.Birthday
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Deferred-Sampling Schedule Collision Bounds for SymFrog-512

This module proves the core combinatorial bad-event probability bound used by both the IND-CPA
(Theorem 1) and INT-CTXT (Theorem 2) ideal-permutation security proofs for SymFrog-512
(`arXiv:2602.17900`, Section 8).

Given a fixed observable transcript consisting of:
* `directs : List DirectLogEntry` (direct forward/inverse queries to the ideal permutation `P`),
* `calls : Fin m → InternalCallSpec m` (internal sponge calls, either `Init(K, N)` or chained
  domain-separated steps with optional revealed `outputTransform` rate `z`),

we evaluate the collision event over independent uniform secret key `k : Key` and uniform
per-call randomness `U : Fin m → State` (where revealed calls reconstruct their rate via
`outputTransformInv (U a).2 z` while preserving uniform independent capacity `(U a).2`).

## Main definitions

* `Papers.arxiv_2602_17900.DirectLogEntry`, `InternalInputSpec`, `InternalCallSpec`:
  transcript-level schedule data for direct and internal permutation calls.
* `Papers.arxiv_2602_17900.ValidCallSchedule`: structural validity (unobserved `Init` outputs,
  distinct nonces across `Init` calls, and distinct `(blk, ds)` for any two chained calls sharing
  a predecessor).
* `Papers.arxiv_2602_17900.HasScheduleCollision`: the exact bad event under which the real
  forgetful permutation cache diverges from the decoupled ideal transcript.

## Main results

* `Papers.arxiv_2602_17900.prob_scheduleCollision_le`: sharp union bound
  `((o.choose 2 + o * p) / 2^512 + i * (p + o) / 2^1024)`.
* `Papers.arxiv_2602_17900.prob_scheduleCollision_le_budget`: budget corollary when `p + m ≤ q`
  and `1 ≤ i`: `Pr[HasScheduleCollision] ≤ (q - 1).choose 2 / 2^512 + q.choose 2 / 2^1024`.
* `Papers.arxiv_2602_17900.prob_coord_tag_eq`: exact `2^-256` tag-matching probability for an
  unobserved finalization state `U a`.
-/

public section

namespace Papers.arxiv_2602_17900

open Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.RandomPermutation
open scoped ENNReal

/-! ### Schedule data structures -/

/-- A logged direct query to the ideal permutation `P` / `P⁻¹`, recording how many internal sponge
calls had already occurred before it (`internalBefore`), the query itself, and the recorded cache
entry `(x, y)`. -/
@[ext] structure DirectLogEntry where
  /-- Number of internal sponge calls that preceded this direct query. -/
  internalBefore : ℕ
  /-- The bidirectional permutation query submitted by the adversary. -/
  query : PermQuery State
  /-- The `(input, output)` cache pair recorded for this query. -/
  entry : State × State

/-- How the 1024-bit input of an internal sponge call is computed from `k` or a prior state. -/
inductive InternalInputSpec (m : ℕ) where
  /-- Keyed initialization call `InitInput(K, nonce)`. -/
  | init (nonce : Nonce)
  /-- Chained sponge absorption/finalization step from call `pred` with `(blk, ds)`. -/
  | chain (pred : Fin m) (blk : Rate) (ds : Byte)

/-- Predicate testing whether an `InternalInputSpec` is an `Init` call. -/
@[expose] def InternalInputSpec.isInit {m : ℕ} : InternalInputSpec m → Bool
  | .init _ => true
  | .chain _ _ _ => false

/-- Specification of one internal sponge call in a fixed transcript. -/
@[ext] structure InternalCallSpec (m : ℕ) where
  /-- Input construction rule (`init` or `chain`). -/
  input : InternalInputSpec m
  /-- Observed `outputTransform` rate if leaked as keystream/tag, or `none` if unobserved. -/
  observedOut : Option Rate

/-- Reconstruct the 1024-bit output state of an internal call from its uniform draw `u : State`:
unobserved calls use `u` directly; observed calls with rate `z` set
`(outputTransformInv u.2 z, u.2)`. -/
@[expose] def evalOutput {m : ℕ} (spec : InternalCallSpec m) (u : State) : State :=
  match spec.observedOut with
  | none => u
  | some z => (outputTransformInv u.2 z, u.2)

/-- `evalOutput` always preserves the capacity coordinate `u.2`. -/
@[simp] theorem evalOutput_snd {m : ℕ} (spec : InternalCallSpec m) (u : State) :
    (evalOutput spec u).2 = u.2 := by
  cases h : spec.observedOut <;> simp [evalOutput, h]

/-- When `spec.observedOut = none`, `evalOutput spec u = u`. -/
@[simp] theorem evalOutput_of_none {m : ℕ} {spec : InternalCallSpec m}
    (h : spec.observedOut = none) (u : State) :
    evalOutput spec u = u := by
  simp [evalOutput, h]

/-- When `spec.observedOut = some z`, `evalOutput spec u = (outputTransformInv u.2 z, u.2)`. -/
theorem evalOutput_of_some {m : ℕ} {spec : InternalCallSpec m} {z : Rate}
    (h : spec.observedOut = some z) (u : State) :
    evalOutput spec u = (outputTransformInv u.2 z, u.2) := by
  simp [evalOutput, h]

/-- Compute the 1024-bit permutation input of internal call `a` under key `k` and draws `U`. -/
@[expose] def evalInput (iv : IV) {m : ℕ} (calls : Fin m → InternalCallSpec m)
    (k : Key) (U : Fin m → State) (a : Fin m) : State :=
  match (calls a).input with
  | .init n => initInput iv k n
  | .chain pred blk ds =>
    let prev := evalOutput (calls pred) (U pred)
    (fixedBytesXor prev.1 blk, applyDS ds prev.2)

/-- Evaluation of `evalInput` at an `Init` call. -/
theorem evalInput_of_init (iv : IV) {m : ℕ} (calls : Fin m → InternalCallSpec m)
    (k : Key) (U : Fin m → State) (a : Fin m) {n : Nonce}
    (h : (calls a).input = .init n) :
    evalInput iv calls k U a = initInput iv k n := by
  simp [evalInput, h]

/-- Evaluation of `evalInput` at a chained absorption call. -/
theorem evalInput_of_chain (iv : IV) {m : ℕ} (calls : Fin m → InternalCallSpec m)
    (k : Key) (U : Fin m → State) (a : Fin m) {pred : Fin m} {blk : Rate} {ds : Byte}
    (h : (calls a).input = .chain pred blk ds) :
    evalInput iv calls k U a =
      let prev := evalOutput (calls pred) (U pred)
      (fixedBytesXor prev.1 blk, applyDS ds prev.2) := by
  simp [evalInput, h]

/-- Validity invariant for an internal call schedule produced by a nonce-respecting AEAD (or
AEAD + fresh forgery verification) transcript. -/
structure ValidCallSchedule {m : ℕ} (calls : Fin m → InternalCallSpec m) : Prop where
  /-- Initialization call outputs are never directly observed via `outputTransform`. -/
  init_unobserved : ∀ a n, (calls a).input = .init n → (calls a).observedOut = none
  /-- Distinct initialization calls use distinct nonces. -/
  init_nonce_distinct : ∀ a b n₁ n₂, a ≠ b →
    (calls a).input = .init n₁ → (calls b).input = .init n₂ → n₁ ≠ n₂
  /-- Any two distinct chained calls sharing the same predecessor have distinct `(blk, ds)`. -/
  chain_same_pred_distinct : ∀ a b p blk₁ ds₁ blk₂ ds₂, a ≠ b →
    (calls a).input = .chain p blk₁ ds₁ → (calls b).input = .chain p blk₂ ds₂ →
    (blk₁, ds₁) ≠ (blk₂, ds₂)

/-- Collision event between a direct query `d` and an internal call `a`:
* if `a.val < d.internalBefore` (`a` preceded `d`), `d` hits `a`'s input (forward) or output
  (inverse);
* if `d.internalBefore ≤ a.val` (`d` preceded `a`), `a`'s input hits `d`'s recorded domain entry. -/
@[expose] def DirectPairEvent (iv : IV) {m : ℕ} (calls : Fin m → InternalCallSpec m)
    (d : DirectLogEntry) (a : Fin m) (ω : Key × (Fin m → State)) : Prop :=
  if a.val < d.internalBefore then
    match d.query with
    | .forward x => evalInput iv calls ω.1 ω.2 a = x
    | .inverse y => evalOutput (calls a) (ω.2 a) = y
  else
    evalInput iv calls ω.1 ω.2 a = d.entry.1

/-- Characterization of `DirectPairEvent`. -/
theorem directPairEvent_iff (iv : IV) {m : ℕ} (calls : Fin m → InternalCallSpec m)
    (d : DirectLogEntry) (a : Fin m) (ω : Key × (Fin m → State)) :
    DirectPairEvent iv calls d a ω ↔
      if a.val < d.internalBefore then
        match d.query with
        | .forward x => evalInput iv calls ω.1 ω.2 a = x
        | .inverse y => evalOutput (calls a) (ω.2 a) = y
      else
        evalInput iv calls ω.1 ω.2 a = d.entry.1 := Iff.rfl

/-- Collision event between two distinct internal calls `a < b`: their inputs collide. -/
@[expose] def InternalPairEvent (iv : IV) {m : ℕ} (calls : Fin m → InternalCallSpec m)
    (a b : Fin m) (ω : Key × (Fin m → State)) : Prop :=
  evalInput iv calls ω.1 ω.2 a = evalInput iv calls ω.1 ω.2 b

/-- Full schedule collision event under `(k, U)`. -/
@[expose] def HasScheduleCollision (iv : IV) {m : ℕ} (calls : Fin m → InternalCallSpec m)
    (directs : List DirectLogEntry) (k : Key) (U : Fin m → State) : Prop :=
  (∃ d ∈ directs, ∃ a : Fin m, DirectPairEvent iv calls d a (k, U)) ∨
    (∃ a b : Fin m, a < b ∧ InternalPairEvent iv calls a b (k, U))

/-! ### Elementary uniform projection lemmas on `Key × (Fin m → State)` -/

private theorem uniform_prod_comm_bind {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    PMF.uniformOfFintype (α × β) =
      (PMF.uniformOfFintype β).bind fun b ↦
        (PMF.uniformOfFintype α).map fun a ↦ (a, b) := by
  rw [uniformOfFintype_bind_map]
  change PMF.uniformOfFintype (α × β) =
    (PMF.uniformOfFintype (β × α)).map (Equiv.prodComm β α)
  exact (uniformOfFintype_map_equiv (Equiv.prodComm β α)).symm

/-- Key-dependent collision probability against any function of `U`: exactly `2^-1024`. -/
theorem prob_key_eq_fun (iv : IV) {m : ℕ} (n : Nonce) (g : (Fin m → State) → State) :
    (PMF.uniformOfFintype (Key × (Fin m → State))).toOuterMeasure
      {ω | initInput iv ω.1 n = g ω.2} = (2 ^ 1024 : ℝ≥0∞)⁻¹ := by
  rw [uniform_prod_comm_bind, PMF.toOuterMeasure_bind_apply]
  have hinner : ∀ U : Fin m → State,
      ((PMF.uniformOfFintype Key).map fun k ↦ (k, U)).toOuterMeasure
        {ω | initInput iv ω.1 n = g ω.2} = (2 ^ 1024 : ℝ≥0∞)⁻¹ := fun U ↦ by
    rw [PMF.toOuterMeasure_map_apply]
    have hset : (fun k : Key ↦ (k, U)) ⁻¹' {ω | initInput iv ω.1 n = g ω.2} =
        {k : Key | initInput iv k n = g U} := rfl
    rw [hset, toOuterMeasure_uniform_bijective_eq (initInput_bijective_key iv n) (g U), card_state]
    norm_cast
  simp only [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem map_coord_uniform {m : ℕ} (a : Fin m) :
    (PMF.uniformOfFintype (Key × (Fin m → State))).map (fun ω ↦ ω.2 a) =
      PMF.uniformOfFintype State := by
  have hcomp : (fun ω : Key × (Fin m → State) ↦ ω.2 a) =
      (fun U : Fin m → State ↦ U a) ∘ Prod.snd := rfl
  rw [hcomp, ← PMF.map_comp, uniformOfFintype_prod_map_snd, ← pi_uniformOfFintype, pi_map_eval]

/-- Single coordinate equality probability on `Key × (Fin m → State)`: `2^-1024`. -/
theorem prob_coord_eq_const {m : ℕ} (a : Fin m) (target : State) :
    (PMF.uniformOfFintype (Key × (Fin m → State))).toOuterMeasure
      {ω | ω.2 a = target} = (2 ^ 1024 : ℝ≥0∞)⁻¹ := by
  have hset : {ω : Key × (Fin m → State) | ω.2 a = target} =
      (fun ω ↦ ω.2 a) ⁻¹' {s : State | s = target} := rfl
  rw [hset, ← PMF.toOuterMeasure_map_apply, map_coord_uniform,
    toOuterMeasure_uniform_eq_singleton, card_state]
  norm_cast

/-- Single coordinate capacity equality probability: `2^-512`. -/
theorem prob_coord_cap_eq_const {m : ℕ} (a : Fin m) (ds : Byte) (target : Capacity) :
    (PMF.uniformOfFintype (Key × (Fin m → State))).toOuterMeasure
      {ω | applyDS ds (ω.2 a).2 = target} = (2 ^ 512 : ℝ≥0∞)⁻¹ := by
  have hset : {ω : Key × (Fin m → State) | applyDS ds (ω.2 a).2 = target} =
      (fun ω ↦ ω.2 a) ⁻¹' {s : State | applyDS ds s.2 = target} := rfl
  rw [hset, ← PMF.toOuterMeasure_map_apply, map_coord_uniform]
  have hset2 : {s : State | applyDS ds s.2 = target} =
      Prod.snd ⁻¹' {c : Capacity | applyDS ds c = target} := rfl
  rw [hset2, ← PMF.toOuterMeasure_map_apply, uniformOfFintype_prod_map_snd,
    toOuterMeasure_uniform_bijective_eq (Function.Involutive.bijective (applyDS_involutive ds))
      target,
    card_capacity]
  norm_cast

/-- Single coordinate raw capacity equality probability: `2^-512`. -/
theorem prob_coord_snd_eq_const {m : ℕ} (a : Fin m) (target : Capacity) :
    (PMF.uniformOfFintype (Key × (Fin m → State))).toOuterMeasure
      {ω | (ω.2 a).2 = target} = (2 ^ 512 : ℝ≥0∞)⁻¹ := by
  have hset : {ω : Key × (Fin m → State) | (ω.2 a).2 = target} =
      (fun ω ↦ ω.2 a) ⁻¹' {s : State | s.2 = target} := rfl
  rw [hset, ← PMF.toOuterMeasure_map_apply, map_coord_uniform, toOuterMeasure_uniform_snd_eq,
    card_capacity]
  norm_cast

/-- Two distinct coordinates have domain-separated capacity collision probability `2^-512`. -/
theorem prob_two_coords_cap_eq {m : ℕ} {a b : Fin m} (hab : a ≠ b) (ds₁ ds₂ : Byte) :
    (PMF.uniformOfFintype (Key × (Fin m → State))).toOuterMeasure
      {ω | applyDS ds₁ (ω.2 a).2 = applyDS ds₂ (ω.2 b).2} = (2 ^ 512 : ℝ≥0∞)⁻¹ := by
  have hproj :
      {ω : Key × (Fin m → State) | applyDS ds₁ (ω.2 a).2 = applyDS ds₂ (ω.2 b).2} =
        Prod.snd ⁻¹' {U : Fin m → State | applyDS ds₁ (U a).2 = applyDS ds₂ (U b).2} := rfl
  rw [hproj, ← PMF.toOuterMeasure_map_apply, uniformOfFintype_prod_map_snd]
  have hupd :
      PMF.uniformOfFintype (Fin m → State) =
        (PMF.uniformOfFintype (Fin m → State)).bind fun U ↦
          (PMF.uniformOfFintype State).map fun v ↦ Function.update U a v := by
    have h := uniformOfFintype_update (ι := Fin m) (γ := State) a
    conv_lhs => rw [← h]
    simp only [PMF.map, Function.comp_def]
    rw [PMF.bind_comm]
  rw [hupd, PMF.toOuterMeasure_bind_apply]
  have hinner : ∀ U : Fin m → State,
      ((PMF.uniformOfFintype State).map fun v ↦ Function.update U a v).toOuterMeasure
        {U' | applyDS ds₁ (U' a).2 = applyDS ds₂ (U' b).2} = (2 ^ 512 : ℝ≥0∞)⁻¹ := fun U ↦ by
    rw [PMF.toOuterMeasure_map_apply]
    have hset :
        (fun v : State ↦ Function.update U a v) ⁻¹'
          {U' | applyDS ds₁ (U' a).2 = applyDS ds₂ (U' b).2} =
        {v : State | applyDS ds₁ v.2 = applyDS ds₂ (U b).2} := by
      ext v
      simp [Function.update_self, Function.update_of_ne hab.symm]
    rw [hset]
    have hset2 :
        {v : State | applyDS ds₁ v.2 = applyDS ds₂ (U b).2} =
          Prod.snd ⁻¹' {c : Capacity | applyDS ds₁ c = applyDS ds₂ (U b).2} := rfl
    rw [hset2, ← PMF.toOuterMeasure_map_apply, uniformOfFintype_prod_map_snd,
      toOuterMeasure_uniform_bijective_eq (Function.Involutive.bijective (applyDS_involutive ds₁))
        _,
      card_capacity]
    norm_cast
  simp only [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Exact `2^-256` tag-matching probability for an unobserved state coordinate `U a`. -/
theorem prob_coord_tag_eq {m : ℕ} (a : Fin m) (t : Tag) :
    (PMF.uniformOfFintype (Key × (Fin m → State))).toOuterMeasure
      {ω | tagFromRate (outputTransform (ω.2 a)) = t} = (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have hset : {ω : Key × (Fin m → State) | tagFromRate (outputTransform (ω.2 a)) = t} =
      (fun ω ↦ ω.2 a) ⁻¹' ((fun s : State ↦ tagFromRate (outputTransform s)) ⁻¹' {x | x = t}) := rfl
  rw [hset, ← PMF.toOuterMeasure_map_apply, map_coord_uniform, ← PMF.toOuterMeasure_map_apply,
    uniform_tagFromRate_outputTransform, toOuterMeasure_uniform_eq_singleton, card_tag]
  norm_cast

/-! ### Pairwise collision bounds under `ValidCallSchedule` -/

private theorem prob_directPair_init_le (iv : IV) {m : ℕ} {calls : Fin m → InternalCallSpec m}
    (hvalid : ValidCallSchedule calls) (d : DirectLogEntry) {a : Fin m} {n : Nonce}
    (ha : (calls a).input = .init n) :
    (PMF.uniformOfFintype (Key × (Fin m → State))).toOuterMeasure
      {ω | DirectPairEvent iv calls d a ω} ≤ (2 ^ 1024 : ℝ≥0∞)⁻¹ := by
  unfold DirectPairEvent
  split_ifs with hlt
  · cases hq : d.query with
    | forward x =>
      have hset : {ω : Key × (Fin m → State) | evalInput iv calls ω.1 ω.2 a = x} =
          {ω | initInput iv ω.1 n = (fun _ ↦ x) ω.2} := by
        ext ω
        simp [evalInput, ha]
      rw [hset]
      exact le_of_eq (prob_key_eq_fun iv n (fun _ ↦ x))
    | inverse y =>
      have hobs := hvalid.init_unobserved a n ha
      have hset : {ω : Key × (Fin m → State) | evalOutput (calls a) (ω.2 a) = y} =
          {ω | ω.2 a = y} := by
        ext ω
        simp [evalOutput_of_none hobs]
      rw [hset]
      exact le_of_eq (prob_coord_eq_const a y)
  · have hset : {ω : Key × (Fin m → State) | evalInput iv calls ω.1 ω.2 a = d.entry.1} =
        {ω | initInput iv ω.1 n = (fun _ ↦ d.entry.1) ω.2} := by
      ext ω
      simp [evalInput, ha]
    rw [hset]
    exact le_of_eq (prob_key_eq_fun iv n (fun _ ↦ d.entry.1))

private theorem prob_directPair_chain_le (iv : IV) {m : ℕ} {calls : Fin m → InternalCallSpec m}
    (d : DirectLogEntry) {a pred : Fin m} {blk : Rate} {ds : Byte}
    (ha : (calls a).input = .chain pred blk ds) :
    (PMF.uniformOfFintype (Key × (Fin m → State))).toOuterMeasure
      {ω | DirectPairEvent iv calls d a ω} ≤ (2 ^ 512 : ℝ≥0∞)⁻¹ := by
  unfold DirectPairEvent
  split_ifs with hlt
  · cases hq : d.query with
    | forward x =>
      refine (MeasureTheory.measure_mono fun ω hω ↦ ?_).trans
        (le_of_eq (prob_coord_cap_eq_const pred ds x.2))
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hsnd := congrArg Prod.snd hω
      simpa only [evalInput, ha, evalOutput_snd] using hsnd
    | inverse y =>
      refine (MeasureTheory.measure_mono fun ω hω ↦ ?_).trans
        (le_of_eq (prob_coord_snd_eq_const a y.2))
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hsnd := congrArg Prod.snd hω
      simpa only [evalOutput_snd] using hsnd
  · refine (MeasureTheory.measure_mono fun ω hω ↦ ?_).trans
      (le_of_eq (prob_coord_cap_eq_const pred ds d.entry.1.2))
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsnd := congrArg Prod.snd hω
    simpa only [evalInput, ha, evalOutput_snd] using hsnd

private theorem prob_internalPair_init_init (iv : IV) {m : ℕ}
    {calls : Fin m → InternalCallSpec m} (hvalid : ValidCallSchedule calls)
    {a b : Fin m} (hab : a ≠ b) {n₁ n₂ : Nonce}
    (ha : (calls a).input = .init n₁) (hb : (calls b).input = .init n₂) :
    (PMF.uniformOfFintype (Key × (Fin m → State))).toOuterMeasure
      {ω | InternalPairEvent iv calls a b ω} = 0 := by
  have hne := hvalid.init_nonce_distinct a b n₁ n₂ hab ha hb
  have hemp : {ω : Key × (Fin m → State) | InternalPairEvent iv calls a b ω} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, InternalPairEvent, evalInput,
      ha, hb]
    intro heq
    exact hne (initInput_injective_nonce iv ω.1 heq)
  rw [hemp, MeasureTheory.measure_empty]

private theorem prob_internalPair_init_chain (iv : IV) {m : ℕ}
    {calls : Fin m → InternalCallSpec m} {a b pred : Fin m} {n : Nonce} {blk : Rate} {ds : Byte}
    (ha : (calls a).input = .init n) (hb : (calls b).input = .chain pred blk ds) :
    (PMF.uniformOfFintype (Key × (Fin m → State))).toOuterMeasure
      {ω | InternalPairEvent iv calls a b ω} = (2 ^ 1024 : ℝ≥0∞)⁻¹ := by
  let g : (Fin m → State) → State := fun U ↦
    let prev := evalOutput (calls pred) (U pred)
    (fixedBytesXor prev.1 blk, applyDS ds prev.2)
  have hset : {ω : Key × (Fin m → State) | InternalPairEvent iv calls a b ω} =
      {ω | initInput iv ω.1 n = g ω.2} := by
    ext ω
    simp [InternalPairEvent, evalInput, ha, hb, g]
  rw [hset]
  exact prob_key_eq_fun iv n g

private theorem prob_internalPair_chain_chain_le (iv : IV) {m : ℕ}
    {calls : Fin m → InternalCallSpec m} (hvalid : ValidCallSchedule calls)
    {a b p₁ p₂ : Fin m} (hab : a ≠ b) {blk₁ blk₂ : Rate} {ds₁ ds₂ : Byte}
    (ha : (calls a).input = .chain p₁ blk₁ ds₁) (hb : (calls b).input = .chain p₂ blk₂ ds₂) :
    (PMF.uniformOfFintype (Key × (Fin m → State))).toOuterMeasure
      {ω | InternalPairEvent iv calls a b ω} ≤ (2 ^ 512 : ℝ≥0∞)⁻¹ := by
  by_cases hp : p₁ = p₂
  · subst hp
    have hdiff := hvalid.chain_same_pred_distinct a b p₁ blk₁ ds₁ blk₂ ds₂ hab ha hb
    have hemp : {ω : Key × (Fin m → State) | InternalPairEvent iv calls a b ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, InternalPairEvent,
        evalInput, ha, hb, Prod.mk.injEq]
      rintro ⟨h1, h2⟩
      apply hdiff
      refine Prod.ext ?_ (applyDS_injective_ds _ h2)
      have hcancel := congrArg (fixedBytesXor (evalOutput (calls p₁) (ω.2 p₁)).1) h1
      simpa only [fixedBytesXor_cancel_left] using hcancel
    rw [hemp, MeasureTheory.measure_empty]
    exact zero_le
  · refine (MeasureTheory.measure_mono fun ω hω ↦ ?_).trans
      (le_of_eq (prob_two_coords_cap_eq hp ds₁ ds₂))
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsnd := congrArg Prod.snd hω
    simpa only [InternalPairEvent, evalInput, ha, hb, evalOutput_snd] using hsnd

/-! ### Master union bound on `HasScheduleCollision` -/

private theorem card_lt_pairs {m : ℕ} (S : Finset (Fin m)) :
    ((S ×ˢ S).filter fun p : Fin m × Fin m ↦ p.1 < p.2).card = S.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 S]
  refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin m))) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair (ne_of_lt hp.2)⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp.1.1
    · exact hp.1.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    have hmin1 : ({p₁.1, p₁.2} : Finset (Fin m)).min' (by simp) = p₁.1 := by
      simp [min_eq_left (le_of_lt hp₁.2)]
    have hmin2 : ({p₂.1, p₂.2} : Finset (Fin m)).min' (by simp) = p₂.1 := by
      simp [min_eq_left (le_of_lt hp₂.2)]
    have hmax1 : ({p₁.1, p₁.2} : Finset (Fin m)).max' (by simp) = p₁.2 := by
      simp [max_eq_right (le_of_lt hp₁.2)]
    have hmax2 : ({p₂.1, p₂.2} : Finset (Fin m)).max' (by simp) = p₂.2 := by
      simp [max_eq_right (le_of_lt hp₂.2)]
    have h1 : p₁.1 = p₂.1 := by
      rw [← hmin1, ← hmin2]
      congr 1
    have h2 : p₁.2 = p₂.2 := by
      rw [← hmax1, ← hmax2]
      congr 1
    exact Prod.ext h1 h2
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.mp ht.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(x, y), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ht.1 (by simp), ht.1 (by simp)⟩, hlt⟩
    · refine ⟨(y, x), ?_, Finset.pair_comm y x⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ht.1 (by simp), ht.1 (by simp)⟩, hgt⟩

/-- **Master deferred-sampling collision bound**: for any valid schedule `calls : Fin m →
InternalCallSpec m` and direct query list `directs`, letting `i` be the count of `Init` calls,
`o = m - i` the count of chained calls, and `p = directs.length`,
`Pr[HasScheduleCollision] ≤ (o.choose 2 + o * p) / 2^512 + (i * (p + o)) / 2^1024`. -/
theorem prob_scheduleCollision_le (iv : IV) {m : ℕ} {calls : Fin m → InternalCallSpec m}
    (hvalid : ValidCallSchedule calls) (directs : List DirectLogEntry) :
    let initSet := Finset.univ.filter fun a : Fin m ↦ (calls a).input.isInit = true
    let chainSet := Finset.univ.filter fun a : Fin m ↦ (calls a).input.isInit = false
    let i := initSet.card
    let o := chainSet.card
    let p := directs.length
    (PMF.uniformOfFintype (Key × (Fin m → State))).toOuterMeasure
      {ω | HasScheduleCollision iv calls directs ω.1 ω.2} ≤
      ((o.choose 2 + o * p : ℕ) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ +
        ((i * (p + o) : ℕ) : ℝ≥0∞) * (2 ^ 1024 : ℝ≥0∞)⁻¹ := by
  classical
  intro initSet chainSet i o p
  set μ := (PMF.uniformOfFintype (Key × (Fin m → State))).toOuterMeasure
  set dirIdx := (Finset.univ : Finset (Fin directs.length))
  set E_dir_init : Set (Key × (Fin m → State)) :=
    ⋃ pair ∈ dirIdx ×ˢ initSet, {ω | DirectPairEvent iv calls (directs[pair.1.val]) pair.2 ω}
  set E_dir_chain : Set (Key × (Fin m → State)) :=
    ⋃ pair ∈ dirIdx ×ˢ chainSet, {ω | DirectPairEvent iv calls (directs[pair.1.val]) pair.2 ω}
  set E_int_io : Set (Key × (Fin m → State)) :=
    ⋃ pair ∈ initSet ×ˢ chainSet, {ω | InternalPairEvent iv calls pair.1 pair.2 ω}
  set E_int_oo : Set (Key × (Fin m → State)) :=
    ⋃ pair ∈ (chainSet ×ˢ chainSet).filter (fun pair ↦ pair.1 < pair.2),
      {ω | InternalPairEvent iv calls pair.1 pair.2 ω}
  set E_int_ii : Set (Key × (Fin m → State)) :=
    ⋃ pair ∈ (initSet ×ˢ initSet).filter (fun pair ↦ pair.1 < pair.2),
      {ω | InternalPairEvent iv calls pair.1 pair.2 ω}
  have hcover : {ω : Key × (Fin m → State) | HasScheduleCollision iv calls directs ω.1 ω.2} ⊆
      E_dir_init ∪ E_dir_chain ∪ E_int_io ∪ E_int_oo ∪ E_int_ii := by
    intro ω hω
    rcases hω with ⟨d, hd, a, hda⟩ | ⟨a, b, hab, hpair⟩
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hd
      cases hinit : (calls a).input.isInit
      · left; left; left; right
        exact Set.mem_iUnion₂.mpr ⟨((⟨idx, hidx⟩ : Fin directs.length), a),
          Finset.mem_product.mpr ⟨Finset.mem_univ (⟨idx, hidx⟩ : Fin directs.length),
            Finset.mem_filter.mpr ⟨Finset.mem_univ a, hinit⟩⟩, hda⟩
      · left; left; left; left
        exact Set.mem_iUnion₂.mpr ⟨((⟨idx, hidx⟩ : Fin directs.length), a),
          Finset.mem_product.mpr ⟨Finset.mem_univ (⟨idx, hidx⟩ : Fin directs.length),
            Finset.mem_filter.mpr ⟨Finset.mem_univ a, hinit⟩⟩, hda⟩
    · cases ha : (calls a).input.isInit <;> cases hb : (calls b).input.isInit
      · left; right
        exact Set.mem_iUnion₂.mpr ⟨(a, b), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩, hab⟩, hpair⟩
      · left; left; right
        have hsym : InternalPairEvent iv calls b a ω := hpair.symm
        exact Set.mem_iUnion₂.mpr ⟨(b, a), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩, hsym⟩
      · left; left; right
        exact Set.mem_iUnion₂.mpr ⟨(a, b), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩, hpair⟩
      · right
        exact Set.mem_iUnion₂.mpr ⟨(a, b), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩, hab⟩, hpair⟩
  have h1 : μ E_dir_init ≤ ((i * p : ℕ) : ℝ≥0∞) * (2 ^ 1024 : ℝ≥0∞)⁻¹ := by
    calc
      μ E_dir_init ≤ ∑ pair ∈ dirIdx ×ˢ initSet,
          μ {ω | DirectPairEvent iv calls (directs[pair.1.val]) pair.2 ω} :=
        MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ _pair ∈ dirIdx ×ˢ initSet, (2 ^ 1024 : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun pair hpair ↦ ?_
        have hinit := (Finset.mem_filter.mp (Finset.mem_product.mp hpair).2).2
        cases hinp : (calls pair.2).input with
        | init n => exact prob_directPair_init_le iv hvalid _ hinp
        | chain _ _ _ => simp [hinp, InternalInputSpec.isInit] at hinit
      _ = ((i * p : ℕ) : ℝ≥0∞) * (2 ^ 1024 : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_univ, Fintype.card_fin]
        rw [Nat.mul_comm]
  have h2 : μ E_dir_chain ≤ ((o * p : ℕ) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ := by
    calc
      μ E_dir_chain ≤ ∑ pair ∈ dirIdx ×ˢ chainSet,
          μ {ω | DirectPairEvent iv calls (directs[pair.1.val]) pair.2 ω} :=
        MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ _pair ∈ dirIdx ×ˢ chainSet, (2 ^ 512 : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun pair hpair ↦ ?_
        have hch := (Finset.mem_filter.mp (Finset.mem_product.mp hpair).2).2
        cases hinp : (calls pair.2).input with
        | init _ => simp [hinp, InternalInputSpec.isInit] at hch
        | chain pred blk ds => exact prob_directPair_chain_le iv _ hinp
      _ = ((o * p : ℕ) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_univ, Fintype.card_fin]
        rw [Nat.mul_comm]
  have h3 : μ E_int_io ≤ ((i * o : ℕ) : ℝ≥0∞) * (2 ^ 1024 : ℝ≥0∞)⁻¹ := by
    calc
      μ E_int_io ≤ ∑ pair ∈ initSet ×ˢ chainSet,
          μ {ω | InternalPairEvent iv calls pair.1 pair.2 ω} :=
        MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ _pair ∈ initSet ×ˢ chainSet, (2 ^ 1024 : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun pair hpair ↦ ?_
        have hinit := (Finset.mem_filter.mp (Finset.mem_product.mp hpair).1).2
        have hch := (Finset.mem_filter.mp (Finset.mem_product.mp hpair).2).2
        cases hinp1 : (calls pair.1).input with
        | chain _ _ _ => simp [hinp1, InternalInputSpec.isInit] at hinit
        | init n =>
          cases hinp2 : (calls pair.2).input with
          | init _ => simp [hinp2, InternalInputSpec.isInit] at hch
          | chain pred blk ds => exact le_of_eq (prob_internalPair_init_chain iv hinp1 hinp2)
      _ = ((i * o : ℕ) : ℝ≥0∞) * (2 ^ 1024 : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product]
  have h4 : μ E_int_oo ≤ ((o.choose 2 : ℕ) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ := by
    calc
      μ E_int_oo ≤ ∑ pair ∈ (chainSet ×ˢ chainSet).filter (fun pair ↦ pair.1 < pair.2),
          μ {ω | InternalPairEvent iv calls pair.1 pair.2 ω} :=
        MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ _pair ∈ (chainSet ×ˢ chainSet).filter (fun pair ↦ pair.1 < pair.2),
          (2 ^ 512 : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun pair hpair ↦ ?_
        have hlt := (Finset.mem_filter.mp hpair).2
        have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hpair).1
        have hch1 := (Finset.mem_filter.mp hmem.1).2
        have hch2 := (Finset.mem_filter.mp hmem.2).2
        cases hinp1 : (calls pair.1).input with
        | init _ => simp [hinp1, InternalInputSpec.isInit] at hch1
        | chain p₁ blk₁ ds₁ =>
          cases hinp2 : (calls pair.2).input with
          | init _ => simp [hinp2, InternalInputSpec.isInit] at hch2
          | chain p₂ blk₂ ds₂ =>
            exact prob_internalPair_chain_chain_le iv hvalid (ne_of_lt hlt) hinp1 hinp2
      _ = ((o.choose 2 : ℕ) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, card_lt_pairs]
  have h5 : μ E_int_ii = 0 := by
    apply le_antisymm _ zero_le
    calc
      μ E_int_ii ≤ ∑ pair ∈ (initSet ×ˢ initSet).filter (fun pair ↦ pair.1 < pair.2),
          μ {ω | InternalPairEvent iv calls pair.1 pair.2 ω} :=
        MeasureTheory.measure_biUnion_finset_le _ _
      _ = 0 := by
        refine Finset.sum_eq_zero fun pair hpair ↦ ?_
        have hlt := (Finset.mem_filter.mp hpair).2
        have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hpair).1
        have hinit1 := (Finset.mem_filter.mp hmem.1).2
        have hinit2 := (Finset.mem_filter.mp hmem.2).2
        cases hinp1 : (calls pair.1).input with
        | chain _ _ _ => simp [hinp1, InternalInputSpec.isInit] at hinit1
        | init n₁ =>
          cases hinp2 : (calls pair.2).input with
          | chain _ _ _ => simp [hinp2, InternalInputSpec.isInit] at hinit2
          | init n₂ =>
            exact prob_internalPair_init_init iv hvalid (ne_of_lt hlt) hinp1 hinp2
  calc
    μ {ω | HasScheduleCollision iv calls directs ω.1 ω.2}
      ≤ μ (E_dir_init ∪ E_dir_chain ∪ E_int_io ∪ E_int_oo ∪ E_int_ii) :=
        MeasureTheory.measure_mono hcover
    _ ≤ μ E_dir_init + μ E_dir_chain + μ E_int_io + μ E_int_oo + μ E_int_ii := by
        exact (MeasureTheory.measure_union_le _ _).trans <|
          add_le_add ((MeasureTheory.measure_union_le _ _).trans <|
            add_le_add ((MeasureTheory.measure_union_le _ _).trans <|
              add_le_add (MeasureTheory.measure_union_le _ _) le_rfl) le_rfl) le_rfl
    _ ≤ ((i * p : ℕ) : ℝ≥0∞) * (2 ^ 1024 : ℝ≥0∞)⁻¹ +
          ((o * p : ℕ) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ +
          ((i * o : ℕ) : ℝ≥0∞) * (2 ^ 1024 : ℝ≥0∞)⁻¹ +
          ((o.choose 2 : ℕ) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ + 0 := by
        rw [h5]
        gcongr
    _ = ((o.choose 2 + o * p : ℕ) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ +
          ((i * (p + o) : ℕ) : ℝ≥0∞) * (2 ^ 1024 : ℝ≥0∞)⁻¹ := by
        simp only [add_zero, Nat.mul_add, Nat.cast_add, add_mul]
        ring

private theorem choose_two_add_mul_le (o p : ℕ) : o.choose 2 + o * p ≤ (o + p).choose 2 := by
  have h : (o + p).choose 2 = o.choose 2 + o * p + p.choose 2 := by
    induction p with
    | zero => simp
    | succ p ih =>
      have hp : (p + 1).choose 2 = p.choose 2 + p := by
        rw [Nat.choose_succ_succ p 1, Nat.choose_one_right, add_comm]
      have hop : (o + (p + 1)).choose 2 = (o + p).choose 2 + (o + p) := by
        rw [show o + (p + 1) = (o + p) + 1 by omega, Nat.choose_succ_succ (o + p) 1,
          Nat.choose_one_right, add_comm]
      rw [hop, hp, ih, Nat.mul_succ]
      omega
  omega

private theorem mul_le_choose_two_add (a b : ℕ) : a * b ≤ (a + b).choose 2 := by
  have h := choose_two_add_mul_le a b
  omega

/-- Budget corollary of `prob_scheduleCollision_le`: if `directs.length + m ≤ q`, and either
`m = 0` or there is at least one `Init` call (`1 ≤ i`), then
`Pr[HasScheduleCollision] ≤ (q - 1).choose 2 / 2^512 + q.choose 2 / 2^1024`. -/
theorem prob_scheduleCollision_le_budget (iv : IV) {m q : ℕ}
    {calls : Fin m → InternalCallSpec m} (hvalid : ValidCallSchedule calls)
    (directs : List DirectLogEntry) (hbudget : directs.length + m ≤ q)
    (hinit : m = 0 ∨ ∃ a : Fin m, (calls a).input.isInit = true) :
    (PMF.uniformOfFintype (Key × (Fin m → State))).toOuterMeasure
      {ω | HasScheduleCollision iv calls directs ω.1 ω.2} ≤
      (((q - 1).choose 2 : ℕ) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ +
        ((q.choose 2 : ℕ) : ℝ≥0∞) * (2 ^ 1024 : ℝ≥0∞)⁻¹ := by
  classical
  have hbase := prob_scheduleCollision_le iv hvalid directs
  dsimp only at hbase
  set initSet := Finset.univ.filter fun a : Fin m ↦ (calls a).input.isInit = true
  set chainSet := Finset.univ.filter fun a : Fin m ↦ (calls a).input.isInit = false
  have hpart : initSet.card + chainSet.card = m := by
    have hdisj : Disjoint initSet chainSet := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [initSet, chainSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
      rw [ha1] at ha2
      exact absurd ha2 (by decide)
    have hunion : initSet ∪ chainSet = Finset.univ := by
      ext a
      simp only [initSet, chainSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      cases (calls a).input.isInit <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rcases hinit with rfl | ⟨a₀, ha₀⟩
  · have hi0 : initSet.card = 0 := by omega
    have ho0 : chainSet.card = 0 := by omega
    rw [hi0, ho0] at hbase
    simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_mul, add_zero] at hbase
    exact hbase.trans zero_le
  · have hi1 : 1 ≤ initSet.card :=
      Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀⟩⟩
    have hop : chainSet.card + directs.length ≤ q - 1 := by omega
    have h1 : chainSet.card.choose 2 + chainSet.card * directs.length ≤ (q - 1).choose 2 :=
      (choose_two_add_mul_le _ _).trans (Nat.choose_le_choose 2 hop)
    have h2 : initSet.card * (directs.length + chainSet.card) ≤ q.choose 2 := by
      refine (mul_le_choose_two_add _ _).trans (Nat.choose_le_choose 2 ?_)
      omega
    exact hbase.trans (add_le_add
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) zero_le)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h2) zero_le))

end Papers.arxiv_2602_17900
