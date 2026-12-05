/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Sheng Wang, "VA-DAR: A PQC-Ready,
   Vendor-Agnostic Deterministic Artifact Resolution for Serverless, Enumeration-Resistant
   Wallet Recovery", arXiv:2603.02690, https://arxiv.org/abs/2603.02690. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02690.Protocol
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison

/-!
# Registry Encodings, Compact State Updates, and Polynomial-Time Certificates

Shared registry infrastructure used across the Mapping-Integrity (Theorem 2, Models R and D),
Option A HMAC-authorization (Remark 3), and Rollback-Safety (Theorem 3) reductions:

* **First-registration atomic binding (`first_registration_atomic_binding`)**:
  Initialize-if-empty semantics from Definition 2 (`main.tex:604-608`).
* **Injective encodings**: `encRegistryRecord`, `encRegistryState`, `encMapView`, `encMapState`.
* **Compact lookup-equivalent state transitions (`registryReplace`, `applyRegistryOpCompact`)**:
  Replaces the prior entry for `did` rather than duplicating `old.pkOwner`/`old.cid`/`old.commit`,
  preserving `registryLookup` at every key while ensuring strictly additive encoded-state growth.
* **Uniform polynomial-time certificates**: `ComputableInPolyTime` for `authMessage`,
  `deleteMessage`, `registryLookup`, `registryReplace`, `applyRegistryOpCompact`, and
  `decodeRegistryOp` metadata, parameterized by any polynomial-time verifier `verify`.

## Main definitions

* `Papers.arxiv_2603_02690.encRegistryRecord`, `encRegistryState`, `encMapView`
* `Papers.arxiv_2603_02690.MapState`, `encMapState`
* `Papers.arxiv_2603_02690.registryReplace`, `applyRegistryOpCompact`

## Main results

* `Papers.arxiv_2603_02690.first_registration_atomic_binding`
* `Papers.arxiv_2603_02690.registryLookup_registryReplace_eq`
* `Papers.arxiv_2603_02690.applyRegistryOpCompact_eq_of_lookup_eq`
* `Papers.arxiv_2603_02690.computableInPolyTime_applyDecodedOp`
* `Papers.arxiv_2603_02690.computableInPolyTime_decodedOpMeta`
-/

public section

namespace Papers.arxiv_2603_02690

open Cslib Turing.MultiTapeTM

/-! ### First-Registration Atomic Binding -/

/-- First-registration initialize-if-empty security (Definition 2, `main.tex:604-608`):
on an initially empty slot `did`, (1) `update` and `delete` are rejected, (2) a `create`
operation is accepted if and only if its authorization verifies under `pkOwner` at version `1`,
and (3) after an accepted `create`, `did` is atomically bound to `pkOwner` at version `1` and
every subsequent `create` overwrite is unconditionally rejected. -/
theorem first_registration_atomic_binding
    (verify : List Bool → List Bool → List Bool → Bool) (state : RegistryState)
    (did cid commit pkOwner auth : List Bool) (hfresh : registryLookup state did = none) :
    (∀ cid' ver' commit' auth',
      applyRegistryOp verify state (.update did cid' ver' commit' auth') = (false, state)) ∧
    (∀ ver' redir' auth',
      applyRegistryOp verify state (.delete did ver' redir' auth') = (false, state)) ∧
    ((applyRegistryOp verify state (.create did cid commit pkOwner auth)).1 = true ↔
      verify pkOwner (authMessage did cid 1 commit) auth = true) ∧
    (verify pkOwner (authMessage did cid 1 commit) auth = true →
      let state₁ := (applyRegistryOp verify state (.create did cid commit pkOwner auth)).2
      ∃ rec, registryLookup state₁ did = some rec ∧ rec.pkOwner = pkOwner ∧ rec.ver = 1 ∧
        ∀ cid' commit' pk' auth',
          applyRegistryOp verify state₁ (.create did cid' commit' pk' auth') =
            (false, state₁)) := by
  refine ⟨fun cid' ver' commit' auth' => by simp [applyRegistryOp_update, hfresh],
    fun ver' redir' auth' => by simp [applyRegistryOp_delete, hfresh], ?_, ?_⟩
  · simp only [applyRegistryOp_create, hfresh]
    cases hv : verify pkOwner (authMessage did cid 1 commit) auth <;> simp
  · intro hv
    simp only [applyRegistryOp_create, hfresh, hv, ↓reduceIte]
    refine ⟨{ cid := cid, ver := 1, commit := commit, pkOwner := pkOwner, auth := auth },
      registryLookup_registrySet_self _ _ _, rfl, rfl, fun cid' commit' pk' auth' => ?_⟩
    exact registry_reject_overwrite verify _ (registryLookup_registrySet_self _ _ _) _ _ _ _

/-! ### Injective Encodings for Registry Records, States, and Views -/

/-- Tuple encoding underlying `encRegistryRecord`. -/
@[expose] def encRegistryRecordTuple :
    (List Bool × ℕ × List Bool × List Bool × List Bool × Bool × Option (List Bool)) ↪
      List Bool :=
  encPair encBits (encPair encNat (encPair encBits (encPair encBits
    (encPair encBits (encPair encBool (encOption encBits))))))

/-- Injective bit-string encoding of `RegistryRecord`. -/
@[expose] def encRegistryRecord : RegistryRecord ↪ List Bool :=
  ⟨fun r => encRegistryRecordTuple
      (r.cid, r.ver, r.commit, r.pkOwner, r.auth, r.tombstoned, r.redirect),
   fun r₁ r₂ h => by
     have h' := encRegistryRecordTuple.injective h
     rcases r₁ with ⟨c1, v1, m1, p1, a1, t1, rd1⟩
     rcases r₂ with ⟨c2, v2, m2, p2, a2, t2, rd2⟩
     simp only [Prod.mk.injEq] at h'
     rcases h' with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
     rfl⟩

/-- Injective bit-string encoding of `RegistryState`. -/
abbrev encRegistryState : RegistryState ↪ List Bool :=
  encList (encPair encBits encRegistryRecord)

/-- Injective bit-string encoding of the adversary's public view
`(didStar, pkStar, initCid, initCommit, initSig)` in `G_map`. -/
abbrev encMapView :
    (List Bool × List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
  encPair encBits (encPair encBits (encPair encBits (encPair encBits encBits)))

/-- `encMapView` encodes the 5-tuple view via nested framed bit pairs. -/
theorem encMapView_apply (t : List Bool × List Bool × List Bool × List Bool × List Bool) :
    encMapView t =
      encPair encBits (encPair encBits (encPair encBits (encPair encBits encBits))) t := rfl

/-- State maintained during `G_map`: the public registry state and the first accepted adversarial
forgery `(authPayload, authProof)` targeting `didStar` (if any). -/
abbrev MapState := RegistryState × Option (List Bool × List Bool)

/-- Injective bit-string encoding of `MapState`. -/
abbrev encMapState : MapState ↪ List Bool :=
  encPair encRegistryState (encOption (encPair encBits encBits))

/-! ### Compact Lookup-Equivalent Registry Transitions -/

/-- Compact registry update that replaces any prior entry for `did` rather than accumulating
stale shadows, preserving `registryLookup` at every key while keeping additive state growth
bounded by the new request alone. -/
@[expose] def registryReplace (state : RegistryState) (did : List Bool) (rec : RegistryRecord) :
    RegistryState :=
  (did, rec) :: state.filter (fun e => e.1 != did)

/-- `registryReplace` prepends `(did, rec)` after filtering out existing entries for `did`. -/
theorem registryReplace_eq (state : RegistryState) (did : List Bool) (rec : RegistryRecord) :
    registryReplace state did rec = (did, rec) :: state.filter (fun e => e.1 != did) := rfl

private lemma lookup_filter_ne_key {α : Type} (l : List (List Bool × α)) {k d : List Bool}
    (hne : k ≠ d) :
    (l.filter (fun e => e.1 != k)).lookup d = l.lookup d := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      by_cases hhd : hd.1 = k
      · have hne' : (d == k) = false := beq_false_of_ne hne.symm
        simp [List.filter, List.lookup, hhd, hne', ih]
      · have hkeep : (hd.1 != k) = true := bne_iff_ne.mpr hhd
        simp only [List.filter, hkeep, List.lookup]
        cases hbeq : (d == hd.1)
        · exact ih
        · rfl

/-- `registryReplace` yields the exact same lookup table as `registrySet` at every key. -/
theorem registryLookup_registryReplace_eq (state : RegistryState) (did : List Bool)
    (rec : RegistryRecord) (d : List Bool) :
    registryLookup (registryReplace state did rec) d =
      registryLookup (registrySet state did rec) d := by
  by_cases h : d = did
  · subst h
    simp [registryLookup_eq_lookup, registryReplace, registrySet_eq_cons]
  · simp only [registryLookup_eq_lookup, registryReplace, registrySet_eq_cons, List.lookup,
      beq_false_of_ne h]
    exact lookup_filter_ne_key state (Ne.symm h)

/-- Compact counterpart of `applyRegistryOp` using `registryReplace` so that updating or deleting
an existing record does not duplicate `old.pkOwner`, `old.cid`, or `old.commit`. -/
@[expose] def applyRegistryOpCompact (verify : List Bool → List Bool → List Bool → Bool)
    (state : RegistryState) (op : RegistryOp) : Bool × RegistryState :=
  match op with
  | .create did cid commit pkOwner auth =>
      match registryLookup state did with
      | none =>
          if verify pkOwner (authMessage did cid 1 commit) auth then
            (true, registryReplace state did
              { cid := cid, ver := 1, commit := commit, pkOwner := pkOwner, auth := auth })
          else
            (false, state)
      | some _ => (false, state)
  | .update did cid ver commit auth =>
      match registryLookup state did with
      | some old =>
          if !old.tombstoned && decide (old.ver < ver) &&
              verify old.pkOwner (authMessage did cid ver commit) auth then
            (true, registryReplace state did
              { cid := cid, ver := ver, commit := commit, pkOwner := old.pkOwner, auth := auth,
                tombstoned := false, redirect := none })
          else
            (false, state)
      | none => (false, state)
  | .delete did ver redirect auth =>
      match registryLookup state did with
      | some old =>
          if decide (old.ver < ver) &&
              verify old.pkOwner (deleteMessage did ver redirect) auth then
            (true, registryReplace state did
              { cid := old.cid, ver := ver, commit := old.commit, pkOwner := old.pkOwner,
                auth := auth, tombstoned := true, redirect := redirect })
          else
            (false, state)
      | none => (false, state)

/-- Semantics of `applyRegistryOpCompact` on a `create` operation. -/
theorem applyRegistryOpCompact_create (verify : List Bool → List Bool → List Bool → Bool)
    (state : RegistryState) (did cid commit pkOwner auth : List Bool) :
    applyRegistryOpCompact verify state (.create did cid commit pkOwner auth) =
      match registryLookup state did with
      | none =>
          if verify pkOwner (authMessage did cid 1 commit) auth then
            (true, registryReplace state did
              { cid := cid, ver := 1, commit := commit, pkOwner := pkOwner, auth := auth })
          else
            (false, state)
      | some _ => (false, state) := rfl

/-- Semantics of `applyRegistryOpCompact` on an `update` operation. -/
theorem applyRegistryOpCompact_update (verify : List Bool → List Bool → List Bool → Bool)
    (state : RegistryState) (did cid : List Bool) (ver : ℕ) (commit auth : List Bool) :
    applyRegistryOpCompact verify state (.update did cid ver commit auth) =
      match registryLookup state did with
      | some old =>
          if !old.tombstoned && decide (old.ver < ver) &&
              verify old.pkOwner (authMessage did cid ver commit) auth then
            (true, registryReplace state did
              { cid := cid, ver := ver, commit := commit, pkOwner := old.pkOwner, auth := auth,
                tombstoned := false, redirect := none })
          else
            (false, state)
      | none => (false, state) := rfl

/-- Semantics of `applyRegistryOpCompact` on a `delete` operation. -/
theorem applyRegistryOpCompact_delete (verify : List Bool → List Bool → List Bool → Bool)
    (state : RegistryState) (did : List Bool) (ver : ℕ) (redirect : Option (List Bool))
    (auth : List Bool) :
    applyRegistryOpCompact verify state (.delete did ver redirect auth) =
      match registryLookup state did with
      | some old =>
          if decide (old.ver < ver) &&
              verify old.pkOwner (deleteMessage did ver redirect) auth then
            (true, registryReplace state did
              { cid := old.cid, ver := ver, commit := old.commit, pkOwner := old.pkOwner,
                auth := auth, tombstoned := true, redirect := redirect })
          else
            (false, state)
      | none => (false, state) := rfl

/-- `applyRegistryOpCompact` agrees with `applyRegistryOp` on acceptance and every key lookup
whenever their input states have identical lookup tables. -/
theorem applyRegistryOpCompact_eq_of_lookup_eq
    (verify : List Bool → List Bool → List Bool → Bool)
    {s₁ s₂ : RegistryState} (hlook : ∀ d, registryLookup s₁ d = registryLookup s₂ d)
    (op : RegistryOp) :
    (applyRegistryOpCompact verify s₂ op).1 = (applyRegistryOp verify s₁ op).1 ∧
    ∀ d, registryLookup (applyRegistryOpCompact verify s₂ op).2 d =
      registryLookup (applyRegistryOp verify s₁ op).2 d := by
  cases op with
  | create did cid commit pkOwner auth =>
      simp only [applyRegistryOpCompact, applyRegistryOp_create, ← hlook did]
      cases registryLookup s₁ did with
      | none =>
          by_cases hv : verify pkOwner (authMessage did cid 1 commit) auth = true
          · simp only [hv, ↓reduceIte]
            refine ⟨trivial, fun d => ?_⟩
            rw [registryLookup_registryReplace_eq]
            by_cases hd : d = did
            · subst hd; simp
            · rw [registryLookup_registrySet_of_ne s₂ (Ne.symm hd),
                registryLookup_registrySet_of_ne s₁ (Ne.symm hd), hlook d]
          · simp [hv, hlook]
      | some _ => exact ⟨rfl, fun d => (hlook d).symm⟩
  | update did cid ver commit auth =>
      simp only [applyRegistryOpCompact, applyRegistryOp_update, ← hlook did]
      cases hold : registryLookup s₁ did with
      | none => exact ⟨rfl, fun d => (hlook d).symm⟩
      | some old =>
          by_cases hv : (!old.tombstoned && decide (old.ver < ver) &&
              verify old.pkOwner (authMessage did cid ver commit) auth) = true
          · simp only [hv, ↓reduceIte]
            refine ⟨trivial, fun d => ?_⟩
            rw [registryLookup_registryReplace_eq]
            by_cases hd : d = did
            · subst hd; simp
            · rw [registryLookup_registrySet_of_ne s₂ (Ne.symm hd),
                registryLookup_registrySet_of_ne s₁ (Ne.symm hd), hlook d]
          · simp [hv, hlook]
  | delete did ver redirect auth =>
      simp only [applyRegistryOpCompact, applyRegistryOp_delete, ← hlook did]
      cases hold : registryLookup s₁ did with
      | none => exact ⟨rfl, fun d => (hlook d).symm⟩
      | some old =>
          by_cases hv : (decide (old.ver < ver) &&
              verify old.pkOwner (deleteMessage did ver redirect) auth) = true
          · simp only [hv, ↓reduceIte]
            refine ⟨trivial, fun d => ?_⟩
            rw [registryLookup_registryReplace_eq]
            by_cases hd : d = did
            · subst hd; simp
            · rw [registryLookup_registrySet_of_ne s₂ (Ne.symm hd),
                registryLookup_registrySet_of_ne s₁ (Ne.symm hd), hlook d]
          · simp [hv, hlook]

/-! ### Encoded Length Lemmas for Compact Registry Operations -/

/-- Exact encoded bit-length of a `RegistryRecord`. -/
theorem length_encRegistryRecord (r : RegistryRecord) :
    (encRegistryRecord r).length =
      2 * r.cid.length + 2 * (encNat r.ver).length + 2 * r.commit.length +
      2 * r.pkOwner.length + 2 * r.auth.length + (encOption encBits r.redirect).length + 8 := by
  change (encRegistryRecordTuple
    (r.cid, r.ver, r.commit, r.pkOwner, r.auth, r.tombstoned, r.redirect)).length = _
  simp only [encRegistryRecordTuple, length_encPair, encBits_apply, encBool_apply,
    List.length_singleton]
  omega

private lemma length_encList_filter_le {α : Type} (enc : α ↪ List Bool)
    (p : α → Bool) (l : List α) :
    (encList enc (l.filter p)).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.filter]
      cases p a <;> simp only [length_encList, List.map_cons, List.sum_cons] at ih ⊢ <;> omega

private lemma length_encList_filter_add_mem {α : Type} (enc : α ↪ List Bool)
    (p : α → Bool) (l : List α) {x : α} (hx : x ∈ l) (hpx : p x = false) :
    (encList enc (l.filter p)).length + (2 * (enc x).length + 1) ≤ (encList enc l).length := by
  induction l with
  | nil => cases hx
  | cons a tl ih =>
      rcases List.mem_cons.mp hx with rfl | htl
      · simp only [List.filter, hpx, length_encList, List.map_cons, List.sum_cons]
        have hle := length_encList_filter_le enc p tl
        rw [length_encList, length_encList] at hle
        omega
      · have ih' := ih htl
        simp only [List.filter]
        cases p a <;> simp only [length_encList, List.map_cons, List.sum_cons] at ih' ⊢ <;> omega

/-- If `registryLookup state did = some rec`, then `(did, rec)` belongs to `state`. -/
theorem mem_of_registryLookup_eq_some {state : RegistryState} {did : List Bool}
    {rec : RegistryRecord} (h : registryLookup state did = some rec) :
    (did, rec) ∈ state := by
  induction state with
  | nil => simp at h
  | cons hd tl ih =>
      rw [registryLookup_eq_lookup] at h
      simp only [List.lookup] at h
      cases hbeq : (did == hd.1)
      · rw [hbeq] at h
        exact List.mem_cons_of_mem hd (ih h)
      · rw [hbeq] at h
        have h1 : did = hd.1 := eq_of_beq hbeq
        have h2 : hd.2 = rec := Option.some.inj h
        rcases hd with ⟨k, v⟩
        dsimp only at h1 h2
        subst h1; subst h2
        exact List.mem_cons_self

/-- Replacing an existing entry `(did, old)` cancels `2 * (encRegistryRecord old).length`. -/
theorem length_registryReplace_of_lookup_some (state : RegistryState) {did : List Bool}
    {old : RegistryRecord} (h : registryLookup state did = some old) (newRec : RegistryRecord) :
    (encRegistryState (registryReplace state did newRec)).length +
      2 * (encRegistryRecord old).length ≤
    (encRegistryState state).length + 2 * (encRegistryRecord newRec).length := by
  have hmem : (did, old) ∈ state := mem_of_registryLookup_eq_some h
  have hf := length_encList_filter_add_mem (encPair encBits encRegistryRecord)
    (fun e => e.1 != did) state hmem (by simp)
  have hrep : (encRegistryState (registryReplace state did newRec)).length =
      2 * (encPair encBits encRegistryRecord (did, newRec)).length + 1 +
      (encRegistryState (state.filter (fun e => e.1 != did))).length := by
    simp [registryReplace, encRegistryState, length_encList]
  rw [length_encPair (did, newRec)] at hrep
  rw [length_encPair (did, old)] at hf
  dsimp only [encRegistryState] at hrep ⊢
  dsimp only at hrep hf
  omega

/-- General additive encoded-length bound for `registryReplace`. -/
theorem length_registryReplace_le (state : RegistryState) (did : List Bool)
    (newRec : RegistryRecord) :
    (encRegistryState (registryReplace state did newRec)).length ≤
      (encRegistryState state).length + 4 * did.length + 2 * (encRegistryRecord newRec).length +
        3 := by
  have hrep : (encRegistryState (registryReplace state did newRec)).length =
      2 * (encPair encBits encRegistryRecord (did, newRec)).length + 1 +
      (encRegistryState (state.filter (fun e => e.1 != did))).length := by
    simp [registryReplace, encRegistryState, length_encList]
  have hle := length_encList_filter_le (encPair encBits encRegistryRecord)
    (fun e => e.1 != did) state
  rw [length_encPair (did, newRec)] at hrep
  simp only [encBits_apply] at hrep
  dsimp only [encRegistryState] at hrep ⊢
  omega

/-- Every field of a decoded `RegistryOp` tuple is bounded in encoded length by the tuple length. -/
theorem length_encRegistryOpTuple_fields (t : ℕ × List Bool × List Bool × ℕ ×
    List Bool × List Bool × List Bool × Option (List Bool)) :
    let L := (encRegistryOpTuple t).length
    t.2.1.length ≤ L ∧ t.2.2.1.length ≤ L ∧ (encNat t.2.2.2.1).length ≤ L ∧
    t.2.2.2.2.1.length ≤ L ∧ t.2.2.2.2.2.1.length ≤ L ∧ t.2.2.2.2.2.2.1.length ≤ L ∧
    (encOption encBits t.2.2.2.2.2.2.2).length ≤ L := by
  simp only [encRegistryOpTuple_apply, length_encPair, encBits_apply]
  omega

/-- Encoded bit-length bound for the authorization payload of a decoded `RegistryOp`. -/
theorem length_decodedOp_authPayload_le (arg : List Bool) :
    (decodeRegistryOp arg).authPayload.length ≤
      8 * (encRegistryOpTuple (decRegistryOpTuple.decode arg)).length + 16 := by
  rw [decodeRegistryOp_eq]
  rcases decRegistryOpTuple.decode arg with ⟨tag, d0, c0, v0, m0, p0, a0, rd0⟩
  have hf := length_encRegistryOpTuple_fields (tag, d0, c0, v0, m0, p0, a0, rd0)
  dsimp only at hf ⊢
  obtain ⟨_, _, _, _, _, _, _⟩ := hf
  have hone : (encNat 1).length ≤ 1 := by decide
  split_ifs <;>
    simp only [RegistryOp.authPayload_create, RegistryOp.authPayload_update,
      RegistryOp.authPayload_delete, authMessage_eq_encPair, deleteMessage_eq_encPair,
      length_encPair, encBits_apply, encBool_apply, List.length_singleton] <;>
    omega

/-- Encoded bit-length bound for the authorization proof of a decoded `RegistryOp`. -/
theorem length_decodedOp_authProof_le (arg : List Bool) :
    (decodeRegistryOp arg).authProof.length ≤
      (encRegistryOpTuple (decRegistryOpTuple.decode arg)).length := by
  rw [decodeRegistryOp_eq]
  rcases decRegistryOpTuple.decode arg with ⟨tag, d0, c0, v0, m0, p0, a0, rd0⟩
  have hf := length_encRegistryOpTuple_fields (tag, d0, c0, v0, m0, p0, a0, rd0)
  dsimp only at hf ⊢
  split_ifs <;>
    simp only [RegistryOp.authProof_create, RegistryOp.authProof_update,
      RegistryOp.authProof_delete] <;>
    omega

/-- Additive encoded-length bound for `applyRegistryOpCompact` on any decoded word `arg`. -/
theorem length_applyRegistryOpCompact_decode_le
    (verify : List Bool → List Bool → List Bool → Bool)
    (reg : RegistryState) (arg : List Bool) :
    let L := (encRegistryOpTuple (decRegistryOpTuple.decode arg)).length
    (encRegistryState (applyRegistryOpCompact verify reg (decodeRegistryOp arg)).2).length ≤
      (encRegistryState reg).length + 24 * L + 30 := by
  intro L
  have hfields := length_encRegistryOpTuple_fields (decRegistryOpTuple.decode arg)
  rcases ht : decRegistryOpTuple.decode arg with
    ⟨tag, did, cid, ver, commit, pkOwner, auth, redirect⟩
  dsimp only [L]
  rw [ht] at hfields ⊢
  dsimp only at hfields
  obtain ⟨hdidL, hcidL, hverL, hcomL, hpkL, hauthL, hredL⟩ := hfields
  rw [decodeRegistryOp_eq, ht]
  dsimp only
  split_ifs
  · simp only [applyRegistryOpCompact]
    cases registryLookup reg did with
    | some _ => dsimp only; omega
    | none =>
        dsimp only
        split_ifs
        · dsimp only
          have hr := length_registryReplace_le reg did
            { cid := cid, ver := 1, commit := commit, pkOwner := pkOwner, auth := auth }
          rw [length_encRegistryRecord] at hr
          have h1 : (encNat 1).length ≤ 1 := by decide
          have hnone : (encOption encBits none).length = 0 := by simp
          simp only [hnone] at hr
          omega
        · dsimp only; omega
  · simp only [applyRegistryOpCompact]
    cases hl : registryLookup reg did with
    | none => dsimp only; omega
    | some old =>
        dsimp only
        split_ifs
        · dsimp only
          have hr := length_registryReplace_of_lookup_some reg hl
            { cid := cid, ver := ver, commit := commit, pkOwner := old.pkOwner,
              auth := auth, tombstoned := false, redirect := none }
          rw [length_encRegistryRecord, length_encRegistryRecord] at hr
          have hnone : (encOption encBits none).length = 0 := by simp
          simp only [hnone] at hr
          omega
        · dsimp only; omega
  · simp only [applyRegistryOpCompact]
    cases hl : registryLookup reg did with
    | none => dsimp only; omega
    | some old =>
        dsimp only
        split_ifs
        · dsimp only
          have hr := length_registryReplace_of_lookup_some reg hl
            { cid := old.cid, ver := ver, commit := old.commit, pkOwner := old.pkOwner,
              auth := auth, tombstoned := true, redirect := redirect }
          rw [length_encRegistryRecord, length_encRegistryRecord] at hr
          dsimp only at hr
          omega
        · dsimp only; omega

/-! ### Uniform Polynomial-Time Certificates for Registry Operations -/

/-- `authMessage` is uniformly computable in polynomial time. -/
theorem computableInPolyTime_authMessage {γ : Type} {encIn : γ ↪ List Bool}
    {did cid commit : γ → List Bool} {ver : γ → ℕ}
    (hdid : ComputableInPolyTime did encIn encBits)
    (hcid : ComputableInPolyTime cid encIn encBits)
    (hver : ComputableInPolyTime ver encIn encNat)
    (hcom : ComputableInPolyTime commit encIn encBits) :
    ComputableInPolyTime (fun x => authMessage (did x) (cid x) (ver x) (commit x))
      encIn encBits :=
  ((ComputableInPolyTime.const (encOut := encBool) false).prod
    (hdid.prod (hcid.prod (hver.prod hcom)))).of_enc_eq fun _ => rfl

/-- `deleteMessage` is uniformly computable in polynomial time. -/
theorem computableInPolyTime_deleteMessage {γ : Type} {encIn : γ ↪ List Bool}
    {did : γ → List Bool} {ver : γ → ℕ} {redir : γ → Option (List Bool)}
    (hdid : ComputableInPolyTime did encIn encBits)
    (hver : ComputableInPolyTime ver encIn encNat)
    (hred : ComputableInPolyTime redir encIn (encOption encBits)) :
    ComputableInPolyTime (fun x => deleteMessage (did x) (ver x) (redir x))
      encIn encBits :=
  ((ComputableInPolyTime.const (encOut := encBool) true).prod
    (hdid.prod (hver.prod hred))).of_enc_eq fun _ => rfl

/-- Constructing a `RegistryRecord` from polynomial-time fields is polynomial-time. -/
theorem computableInPolyTime_mkRegistryRecord {γ : Type} {encIn : γ ↪ List Bool}
    {cid commit pkOwner auth : γ → List Bool} {ver : γ → ℕ}
    {tomb : γ → Bool} {redir : γ → Option (List Bool)}
    (hcid : ComputableInPolyTime cid encIn encBits)
    (hver : ComputableInPolyTime ver encIn encNat)
    (hcom : ComputableInPolyTime commit encIn encBits)
    (hpk : ComputableInPolyTime pkOwner encIn encBits)
    (hauth : ComputableInPolyTime auth encIn encBits)
    (htomb : ComputableInPolyTime tomb encIn encBool)
    (hred : ComputableInPolyTime redir encIn (encOption encBits)) :
    ComputableInPolyTime
      (fun x => RegistryRecord.mk (cid x) (ver x) (commit x) (pkOwner x)
        (auth x) (tomb x) (redir x))
      encIn encRegistryRecord :=
  (hcid.prod (hver.prod (hcom.prod (hpk.prod (hauth.prod (htomb.prod hred)))))).of_enc_eq
    fun _ => rfl

/-- Field projections of `RegistryRecord` are computable in polynomial time. -/
theorem computableInPolyTime_registryRecord_fields :
    ComputableInPolyTime RegistryRecord.cid encRegistryRecord encBits ∧
    ComputableInPolyTime RegistryRecord.ver encRegistryRecord encNat ∧
    ComputableInPolyTime RegistryRecord.commit encRegistryRecord encBits ∧
    ComputableInPolyTime RegistryRecord.pkOwner encRegistryRecord encBits ∧
    ComputableInPolyTime RegistryRecord.auth encRegistryRecord encBits ∧
    ComputableInPolyTime RegistryRecord.tombstoned encRegistryRecord encBool ∧
    ComputableInPolyTime RegistryRecord.redirect encRegistryRecord (encOption encBits) := by
  have htup : ComputableInPolyTime
      (fun r : RegistryRecord =>
        (r.cid, r.ver, r.commit, r.pkOwner, r.auth, r.tombstoned, r.redirect))
      encRegistryRecord encRegistryRecordTuple :=
    ComputableInPolyTime.of_eq fun _ => rfl
  refine ⟨(ComputableInPolyTime.fst _ _).comp htup,
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp htup),
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp htup)),
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp htup))),
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp htup)))),
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp htup))))),
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp htup)))))⟩

/-- `registryLookup` is uniformly computable in polynomial time. -/
theorem computableInPolyTime_registryLookup {γ : Type} {encIn : γ ↪ List Bool}
    {st : γ → RegistryState} {did : γ → List Bool}
    (hst : ComputableInPolyTime st encIn encRegistryState)
    (hdid : ComputableInPolyTime did encIn encBits) :
    ComputableInPolyTime (fun x => registryLookup (st x) (did x))
      encIn (encOption encRegistryRecord) := by
  have hfind : ComputableInPolyTime
      (fun x => (st x).find? (fun e => did x == e.1))
      encIn (encOption (encPair encBits encRegistryRecord)) :=
    ComputableInPolyTime.findWithInput hst
      (ComputableInPolyTime.beq (hdid.comp (ComputableInPolyTime.fst _ _))
        ((ComputableInPolyTime.fst encBits encRegistryRecord).comp
          (ComputableInPolyTime.snd _ _)))
  have hmap : ComputableInPolyTime
      (fun x => ((st x).find? (fun e => did x == e.1)).map Prod.snd)
      encIn (encOption encRegistryRecord) :=
    ComputableInPolyTime.optionMapWithInput hfind
      ((ComputableInPolyTime.snd encBits encRegistryRecord).comp
        (ComputableInPolyTime.snd _ _))
  refine hmap.of_enc_eq fun x => ?_
  have hlu : ∀ (l : RegistryState) (d : List Bool),
      l.lookup d = (l.find? (fun e => d == e.1)).map Prod.snd := by
    intro l d
    induction l with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.lookup, List.find?]
        cases d == hd.1 <;> simp [ih]
  simp only [registryLookup_eq_lookup, hlu]

/-- `registryReplace` is uniformly computable in polynomial time. -/
theorem computableInPolyTime_registryReplace {γ : Type} {encIn : γ ↪ List Bool}
    {st : γ → RegistryState} {did : γ → List Bool} {rec : γ → RegistryRecord}
    (hst : ComputableInPolyTime st encIn encRegistryState)
    (hdid : ComputableInPolyTime did encIn encBits)
    (hrec : ComputableInPolyTime rec encIn encRegistryRecord) :
    ComputableInPolyTime (fun x => registryReplace (st x) (did x) (rec x))
      encIn encRegistryState := by
  have hfilt : ComputableInPolyTime
      (fun x => (st x).filter (fun e => e.1 != did x)) encIn encRegistryState :=
    ComputableInPolyTime.filterWithInput hst
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.beq
          ((ComputableInPolyTime.fst encBits encRegistryRecord).comp
            (ComputableInPolyTime.snd _ _))
          (hdid.comp (ComputableInPolyTime.fst _ _))))
  exact ComputableInPolyTime.cons' (hdid.prod hrec) hfilt

/-- `applyRegistryOpCompact` composed with `decodeRegistryOp` is uniformly computable in
polynomial time for any polynomial-time verifier `verify`. -/
theorem computableInPolyTime_applyDecodedOp
    {γ : Type} {encIn : γ ↪ List Bool}
    {verify : γ → List Bool → List Bool → List Bool → Bool}
    (hverify : ∀ {pk msg auth : γ → List Bool},
      ComputableInPolyTime pk encIn encBits →
      ComputableInPolyTime msg encIn encBits →
      ComputableInPolyTime auth encIn encBits →
      ComputableInPolyTime (fun x => verify x (pk x) (msg x) (auth x)) encIn encBool)
    {st : γ → RegistryState} {word : γ → List Bool}
    (hst : ComputableInPolyTime st encIn encRegistryState)
    (hword : ComputableInPolyTime word encIn encBits) :
    ComputableInPolyTime
      (fun x => applyRegistryOpCompact (verify x) (st x) (decodeRegistryOp (word x)))
      encIn (encPair encBool encRegistryState) := by
  have hdec := decRegistryOpTuple.computableInPolyTime.comp hword
  have htag := (ComputableInPolyTime.fst _ _).comp hdec
  have hdid := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)
  have hcid := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp hdec))
  have hver := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)))
  have hcom := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hdec))))
  have hpk := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)))))
  have hauth := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp hdec))))))
  have hred := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp hdec))))))
  have hlook := computableInPolyTime_registryLookup hst hdid
  have hlt := ComputableInDegree.natLt.computableInPolyTime
  obtain ⟨hfcid, hfver, hfcom, hfpk, _, hftomb, _⟩ := computableInPolyTime_registryRecord_fields
  let defaultRec : RegistryRecord :=
    { cid := [], ver := 0, commit := [], pkOwner := [], auth := [] }
  have hold := ComputableInPolyTime.optionGetDWithInput hlook (.const defaultRec)
  have hisSome := ComputableInPolyTime.optionIsSome hlook
  have hmsg1 := computableInPolyTime_authMessage hdid hcid (.const 1) hcom
  have hmsgV := computableInPolyTime_authMessage hdid hcid hver hcom
  have hmsgD := computableInPolyTime_deleteMessage hdid hver hred
  have htrue : ComputableInPolyTime (fun _ : γ => true) encIn encBool := .const true
  have hfalse : ComputableInPolyTime (fun _ : γ => false) encIn encBool := .const false
  have hcreateCond :=
    (ComputableInPolyTime.bool_not.comp hisSome).bool_and'
      (hverify hpk hmsg1 hauth)
  have hcreateRec := computableInPolyTime_mkRegistryRecord
    hcid (.const 1) hcom hpk hauth (.const false) (.const none)
  have hcreateRes := ComputableInPolyTime.ite' hcreateCond
    (htrue.prod (computableInPolyTime_registryReplace hst hdid hcreateRec))
    (hfalse.prod hst)
  have hupdCond :=
    ((hisSome.bool_and' (ComputableInPolyTime.bool_not.comp (hftomb.comp hold))).bool_and'
      (hlt.comp ((hfver.comp hold).prod hver))).bool_and'
      (hverify (hfpk.comp hold) hmsgV hauth)
  have hupdRec := computableInPolyTime_mkRegistryRecord
    hcid hver hcom (hfpk.comp hold) hauth (.const false) (.const none)
  have hupdRes := ComputableInPolyTime.ite' hupdCond
    (htrue.prod (computableInPolyTime_registryReplace hst hdid hupdRec))
    (hfalse.prod hst)
  have hdelCond :=
    (hisSome.bool_and' (hlt.comp ((hfver.comp hold).prod hver))).bool_and'
      (hverify (hfpk.comp hold) hmsgD hauth)
  have hdelRec := computableInPolyTime_mkRegistryRecord
    (hfcid.comp hold) hver (hfcom.comp hold) (hfpk.comp hold) hauth (.const true) hred
  have hdelRes := ComputableInPolyTime.ite' hdelCond
    (htrue.prod (computableInPolyTime_registryReplace hst hdid hdelRec))
    (hfalse.prod hst)
  have hcomb := ComputableInPolyTime.ite' (ComputableInPolyTime.beq htag (.const 0)) hcreateRes
    (ComputableInPolyTime.ite' (ComputableInPolyTime.beq htag (.const 1)) hupdRes hdelRes)
  refine hcomb.of_enc_eq fun x => congrArg (encPair encBool encRegistryState) ?_
  have hpure : ∀ (v : List Bool → List Bool → List Bool → Bool) (s : RegistryState)
      (t : ℕ × List Bool × List Bool × ℕ × List Bool × List Bool × List Bool × Option (List Bool)),
      applyRegistryOpCompact v s
        (if (t.1 == 0) = true then
          RegistryOp.create t.2.1 t.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1
        else if (t.1 == 1) = true then
          RegistryOp.update t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.2.1
        else
          RegistryOp.delete t.2.1 t.2.2.2.1 t.2.2.2.2.2.2.2 t.2.2.2.2.2.2.1) =
      (if (t.1 == 0) = true then
        if (!(registryLookup s t.2.1).isSome &&
            v t.2.2.2.2.2.1 (authMessage t.2.1 t.2.2.1 1 t.2.2.2.2.1) t.2.2.2.2.2.2.1) = true
        then (true, registryReplace s t.2.1
          (RegistryRecord.mk t.2.2.1 1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 false none))
        else (false, s)
      else if (t.1 == 1) = true then
        if ((((registryLookup s t.2.1).isSome &&
            !((registryLookup s t.2.1).getD defaultRec).tombstoned) &&
            decide (((registryLookup s t.2.1).getD defaultRec).ver < t.2.2.2.1)) &&
            v ((registryLookup s t.2.1).getD defaultRec).pkOwner
              (authMessage t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1) t.2.2.2.2.2.2.1) = true
        then (true, registryReplace s t.2.1
          (RegistryRecord.mk t.2.2.1 t.2.2.2.1 t.2.2.2.2.1
            ((registryLookup s t.2.1).getD defaultRec).pkOwner t.2.2.2.2.2.2.1 false none))
        else (false, s)
      else
        if (((registryLookup s t.2.1).isSome &&
            decide (((registryLookup s t.2.1).getD defaultRec).ver < t.2.2.2.1)) &&
            v ((registryLookup s t.2.1).getD defaultRec).pkOwner
              (deleteMessage t.2.1 t.2.2.2.1 t.2.2.2.2.2.2.2) t.2.2.2.2.2.2.1) = true
        then (true, registryReplace s t.2.1
          (RegistryRecord.mk ((registryLookup s t.2.1).getD defaultRec).cid t.2.2.2.1
            ((registryLookup s t.2.1).getD defaultRec).commit
            ((registryLookup s t.2.1).getD defaultRec).pkOwner
            t.2.2.2.2.2.2.1 true t.2.2.2.2.2.2.2))
        else (false, s)) := by
    intro v s t
    rcases t with ⟨tag, did, cid, ver, commit, pkOwner, auth, redirect⟩
    by_cases h0 : (tag == 0) = true
    · simp only [h0, ↓reduceIte, applyRegistryOpCompact]
      cases registryLookup s did <;> simp
    · by_cases h1 : (tag == 1) = true
      · simp only [Bool.eq_false_iff.mpr h0, h1, Bool.false_eq_true, ↓reduceIte,
          applyRegistryOpCompact]
        cases registryLookup s did <;> simp
      · simp only [Bool.eq_false_iff.mpr h0, Bool.eq_false_iff.mpr h1, Bool.false_eq_true,
          ↓reduceIte, applyRegistryOpCompact]
        cases registryLookup s did <;> simp
  exact hpure (verify x) (st x) (decRegistryOpTuple.decode (word x))

/-- Extracting `targetDid`, `authPayload`, and `authProof` from `decodeRegistryOp` is uniformly
computable in polynomial time. -/
theorem computableInPolyTime_decodedOpMeta
    {γ : Type} {encIn : γ ↪ List Bool} {word : γ → List Bool}
    (hword : ComputableInPolyTime word encIn encBits) :
    ComputableInPolyTime (fun x => (decodeRegistryOp (word x)).targetDid) encIn encBits ∧
    ComputableInPolyTime (fun x => (decodeRegistryOp (word x)).authPayload) encIn encBits ∧
    ComputableInPolyTime (fun x => (decodeRegistryOp (word x)).authProof) encIn encBits := by
  have hdec := decRegistryOpTuple.computableInPolyTime.comp hword
  have htag := (ComputableInPolyTime.fst _ _).comp hdec
  have hdid := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)
  have hcid := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp hdec))
  have hver := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)))
  have hcom := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hdec))))
  have hauth := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp hdec))))))
  have hred := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp hdec))))))
  refine ⟨?_, ?_, ?_⟩
  · refine hdid.of_enc_eq fun x => ?_
    rw [decodeRegistryOp_eq]
    dsimp only
    split_ifs <;> rfl
  · have hpay := ComputableInPolyTime.ite' (ComputableInPolyTime.beq htag (.const 0))
      (computableInPolyTime_authMessage hdid hcid (.const 1) hcom)
      (ComputableInPolyTime.ite' (ComputableInPolyTime.beq htag (.const 1))
        (computableInPolyTime_authMessage hdid hcid hver hcom)
        (computableInPolyTime_deleteMessage hdid hver hred))
    refine hpay.of_enc_eq fun x => congrArg encBits ?_
    have hpure : ∀ (t : ℕ × List Bool × List Bool × ℕ ×
        List Bool × List Bool × List Bool × Option (List Bool)),
        (if (t.1 == 0) = true then
          RegistryOp.create t.2.1 t.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1
        else if (t.1 == 1) = true then
          RegistryOp.update t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.2.1
        else
          RegistryOp.delete t.2.1 t.2.2.2.1 t.2.2.2.2.2.2.2 t.2.2.2.2.2.2.1).authPayload =
        (if (t.1 == 0) = true then authMessage t.2.1 t.2.2.1 1 t.2.2.2.2.1
        else if (t.1 == 1) = true then authMessage t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1
        else deleteMessage t.2.1 t.2.2.2.1 t.2.2.2.2.2.2.2) := by
      intro t
      rcases t with ⟨tag, did, cid, ver, commit, pkOwner, auth, redirect⟩
      by_cases h0 : (tag == 0) = true
      · simp [h0]
      · by_cases h1 : (tag == 1) = true <;>
          simp [Bool.eq_false_iff.mpr h0, h1]
    exact hpure (decRegistryOpTuple.decode (word x))
  · refine hauth.of_enc_eq fun x => ?_
    rw [decodeRegistryOp_eq]
    dsimp only
    split_ifs <;> rfl

end Papers.arxiv_2603_02690
