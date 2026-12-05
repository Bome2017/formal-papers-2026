module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiharu Minematsu, Shunsuke Inenaga,
   "Efficient LCE Queries and Lexicographic Minimizers on Sliding Suffix Trees",
   arXiv:2607.00389, https://arxiv.org/abs/2607.00389. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Amortized
public import CslibFrontier.DataStructure.StateTransition.Refinement
public import Papers.arxiv_2607_00389.Defs
public import Papers.arxiv_2607_00389.GenericDeque
public import Papers.arxiv_2607_00389.TokenLifecycle
import Papers.arxiv_2607_00389.TokenLifecycleShift

/-!
# LCE-Free Lexicographic Minimizers via Frontier Tokens

Formalization of Section 5 (Theorem 2 `theo:lcefree-min`, Lemma 7 `lem:token-lifecycle`) and
Algorithm 2 (`alg:minimizer`, Appendix A) from Minematsu and Inenaga, *Efficient LCE Queries and
Lexicographic Minimizers on Sliding Suffix Trees* (`arXiv:2607.00389`).

Using the balanced-parenthesis sliding suffix tree with dynamic order maintenance
(`bpLinkedTreeOMSpec`, containing zero LCE or dynamic LCA operations) together with the Appendix A
token-lifecycle engine (`tokenStoreSpec`), we implement the key-comparison oracle
`keyedWindowSpec α ℕ d k` in amortized `cShift + O(1)` time per shift and `O(1)` worst-case time
per comparison (Lemma 7). Composing directly with the generic monotone deque layer
(`genericDequeRefinement`, Lemma 4) yields Theorem 2 (`theo:lcefree-min`).

## Main definitions

* `ShiftBatch`, `BPLinkedOMState`, `ValidBPEvent`, `ValidBPEventSeq`, `ValidBPShiftBatch`:
  decoupled specification of the BP-linked sliding suffix tree and dynamic OM handle layer.
* `BPLinkedOMOp`, `bpLinkedTreeOMSpec`: LCE-free, LCA-free state-transition specification of the
  BP-linked sliding suffix tree and dynamic order-maintenance structure.
* `TokenStoreOp`, `tokenStoreSpec`: deterministic state-transition specification executing
  Algorithms 2–5 (`tokenShiftStep`) with exact step-work charging.
* `tokenLifecycleMethods`, `tokenLifecycleRefinement`: Lemma 7 (`lem:token-lifecycle`) refinement
  implementing `keyedWindowSpec α ℕ d k` without LCE or dynamic LCA.
* `lceFreeMinimizerLower`, `lceFreeMinimizerRefinement`: Theorem 2 (`theo:lcefree-min`) end-to-end
  refinement composing Lemma 4 (`genericDequeRefinement`) with Lemma 7 (`tokenLifecycleRefinement`).

## Main results

* `lem_token_lifecycle_amortized`, `lem_token_lifecycle_realized`: Lemma 7 (`lem:token-lifecycle`,
  `main.tex:659-663`), amortized `cShift + 18 * cTok` per shift and `2 * cTok + cOM` per key
  comparison under the joint potential `6 * cTok * numImplicit + cTok * totalHandles`.
* `theo_lcefree_min_amortized`, `theo_lcefree_min_realized`, `theo_lcefree_min_space`: Theorem 2
  (`theo:lcefree-min`, `main.tex:397-401`), maintaining the exact leftmost lexicographic `k`-mer
  minimizer in `O(d)` space, `cShift + O(1)` amortized shift time, and `O(1)` worst-case query
  time, without LCE or dynamic LCA queries.
-/

public section

namespace Papers.arxiv_2607_00389

open Cslib.DataStructure

universe v

/-! ## Decoupled BP-linked suffix-tree and dynamic OM layer (zero LCE, zero LCA) -/

/-- Outputs emitted by `UpdateBPLinkedTree` during a single character shift (Algorithm 2
L765–773): leaf-event batch, descendant active leaf `activeLeafL` below `firstImplicit`,
leaf-handle lookup `leafHandleAt`, and frontier-leaf pointer `frontierLeafPtr`. -/
structure ShiftBatch (α : Type) where
  /-- Sequence of suffix-leaf delete/retarget/insert events during this shift. -/
  events : List LeafEvent
  /-- Active descendant leaf below `firstImplicit (currentWindow d T')` (when one exists). -/
  activeLeafL : ℕ
  /-- Lookup returning the live handle sitting at active suffix leaf position `p`. -/
  leafHandleAt : ℕ → ℕ
  /-- Frontier-node leaf pointer returning a live handle in the `k`-mer class `w`. -/
  frontierLeafPtr : List α → ℕ

/-- Position-only effect of a single `LeafEvent` on a live handle-to-position map. -/
@[expose] def applyLeafEventPos (ev : LeafEvent) (hp : ℕ → Option ℕ) : ℕ → Option ℕ :=
  match ev with
  | .delete h => Function.update hp h none
  | .retarget h newPos _ => Function.update hp h (some newPos)
  | .insert h pos _ => Function.update hp h (some pos)

/-- Position-only effect of a sequence of `LeafEvent`s on a live handle-to-position map. -/
@[expose] def applyLeafEventsPos : List LeafEvent → (ℕ → Option ℕ) → (ℕ → Option ℕ)
  | [], hp => hp
  | ev :: rest, hp => applyLeafEventsPos rest (applyLeafEventPos ev hp)

/-- Position effect of `.delete` removes handle `h`. -/
@[simp] theorem applyLeafEventPos_delete (h : ℕ) (hp : ℕ → Option ℕ) :
    applyLeafEventPos (.delete h) hp = Function.update hp h none := by
  rfl

/-- Position effect of `.retarget` updates handle `h` to `newPos`. -/
@[simp] theorem applyLeafEventPos_retarget (h newPos : ℕ) (anchor : Option ℕ)
    (hp : ℕ → Option ℕ) :
    applyLeafEventPos (.retarget h newPos anchor) hp = Function.update hp h (some newPos) := by
  rfl

/-- Position effect of `.insert` registers handle `h` at `pos`. -/
@[simp] theorem applyLeafEventPos_insert (h pos : ℕ) (anchor : Option ℕ)
    (hp : ℕ → Option ℕ) :
    applyLeafEventPos (.insert h pos anchor) hp = Function.update hp h (some pos) := by
  rfl

/-- Position effect of an empty event batch is the identity. -/
@[simp] theorem applyLeafEventsPos_nil (hp : ℕ → Option ℕ) :
    applyLeafEventsPos [] hp = hp := by
  rfl

/-- Position effect of a cons event batch composes head then tail. -/
@[simp] theorem applyLeafEventsPos_cons (ev : LeafEvent) (rest : List LeafEvent)
    (hp : ℕ → Option ℕ) :
    applyLeafEventsPos (ev :: rest) hp = applyLeafEventsPos rest (applyLeafEventPos ev hp) := by
  rfl

/-- State of the BP-linked sliding suffix tree + dynamic order-maintenance structure:
current character stream `stream` and map `handlePos` from live OM leaf handles to their absolute
suffix starting positions in `stream`. Contains no LCE or dynamic LCA structures. -/
structure BPLinkedOMState (α : Type) where
  /-- Full stream seen so far; the active window is `currentWindow d stream`. -/
  stream : List α
  /-- Map from live suffix-leaf handle IDs to their absolute suffix starting positions. -/
  handlePos : ℕ → Option ℕ

/-- Empty initial state of the BP-linked sliding suffix tree + OM structure. -/
@[expose] def BPLinkedOMState.empty {α : Type} : BPLinkedOMState α where
  stream := []
  handlePos _ := none

/-- Exact leaf-handle bijection invariant on `BPLinkedOMState`: live handles correspond bijectively
to active suffix leaves of `currentWindow d bp.stream`. -/
@[expose] def BPLinkedOMState.Valid {α : Type} (d : ℕ)
    (bp : BPLinkedOMState α) : Prop :=
  (∀ h p, bp.handlePos h = some p →
    winStart d bp.stream ≤ p ∧
    IsLeafRepresented (currentWindow d bp.stream) (p - winStart d bp.stream)) ∧
  (∀ p, winStart d bp.stream ≤ p →
    IsLeafRepresented (currentWindow d bp.stream) (p - winStart d bp.stream) →
    ∃ h, bp.handlePos h = some p) ∧
  (∀ h₁ h₂ p, bp.handlePos h₁ = some p → bp.handlePos h₂ = some p → h₁ = h₂)

/-- `BPLinkedOMState.empty` satisfies `BPLinkedOMState.Valid d`. -/
theorem bpLinkedOMState_empty_valid {α : Type} (d : ℕ) :
    (BPLinkedOMState.empty (α := α)).Valid d := by
  refine ⟨(fun _ _ h => by cases h), fun p _ hleaf => ?_, (fun _ _ _ h _ => by cases h)⟩
  have := hleaf.1
  simp [BPLinkedOMState.empty, currentWindow_nil] at this

/-- Position-level validity of a single `LeafEvent` emitted by `UpdateBPLinkedTree`. -/
@[expose] def ValidBPEvent {α : Type} (d k : ℕ) (T : List α) (c : α)
    (hp : ℕ → Option ℕ) : LeafEvent → Prop
  | .delete h => ∃ p, hp h = some p
  | .retarget h newPos anchor =>
    (∃ p, hp h = some p) ∧
    winStart d (T ++ [c]) ≤ newPos ∧
    IsLeafRepresented (currentWindow d (T ++ [c])) (newPos - winStart d (T ++ [c])) ∧
    (∀ h' p', h' ≠ h → hp h' = some p' → p' ≠ newPos) ∧
    (∀ h₀, anchor = some h₀ → h₀ ≠ h ∧ ∃ p₀, hp h₀ = some p₀ ∧
      IsActiveKmerPos d k (T ++ [c]) p₀ ∧ IsActiveKmerPos d k (T ++ [c]) newPos ∧
      kmer (T ++ [c]) k p₀ = kmer (T ++ [c]) k newPos ∧
      p₀ ≠ (T ++ [c]).length - k)
  | .insert h pos anchor =>
    hp h = none ∧
    winStart d (T ++ [c]) ≤ pos ∧
    IsLeafRepresented (currentWindow d (T ++ [c])) (pos - winStart d (T ++ [c])) ∧
    (∀ h' p', hp h' = some p' → p' ≠ pos) ∧
    (∀ h₀, anchor = some h₀ → ∃ p₀, hp h₀ = some p₀ ∧
      IsActiveKmerPos d k (T ++ [c]) p₀ ∧ IsActiveKmerPos d k (T ++ [c]) pos ∧
      kmer (T ++ [c]) k p₀ = kmer (T ++ [c]) k pos ∧
      p₀ ≠ (T ++ [c]).length - k)

/-- Step-by-step position-level validity of a sequence of leaf events. -/
@[expose] def ValidBPEventSeq {α : Type} (d k : ℕ) (T : List α) (c : α) :
    (ℕ → Option ℕ) → List LeafEvent → Prop
  | _, [] => True
  | hp, ev :: rest =>
    ValidBPEvent d k T c hp ev ∧ ValidBPEventSeq d k T c (applyLeafEventPos ev hp) rest

/-- Complete contract on a `ShiftBatch` emitted by the BP-linked sliding suffix tree during a
single character shift `T → T' = T ++ [c]`, including the exact combinatorial leaf-event count
bound from `leafEvent_amortized_budget`. -/
structure ValidBPShiftBatch {α : Type} [DecidableEq α] (d k : ℕ) (T : List α) (c : α)
    (hp : ℕ → Option ℕ) (batch : ShiftBatch α) : Prop where
  /-- Each leaf event is step-valid at the handle-position level. -/
  events_valid : ValidBPEventSeq d k T c hp batch.events
  /-- Number of leaf events is bounded by at most one expiry plus the newly leaf-represented
  suffixes (`main.tex:659-663`, `leafEvent_amortized_budget`). -/
  events_budget :
    batch.events.length ≤
      (if (currentWindow d T).length < d then 0 else 1) +
      (firstImplicit (currentWindow d (T ++ [c])) -
        (firstImplicit (currentWindow d T) -
          (if (currentWindow d T).length < d then 0 else 1)))
  /-- Every post-event live handle sits at an active suffix leaf of `currentWindow d T'`. -/
  post_handle_is_leaf : ∀ h p,
    applyLeafEventsPos batch.events hp h = some p →
      winStart d (T ++ [c]) ≤ p ∧
      IsLeafRepresented (currentWindow d (T ++ [c])) (p - winStart d (T ++ [c]))
  /-- Every active suffix leaf of `currentWindow d T'` has a post-event live handle. -/
  post_leaf_has_handle : ∀ p, winStart d (T ++ [c]) ≤ p →
    IsLeafRepresented (currentWindow d (T ++ [c])) (p - winStart d (T ++ [c])) →
    ∃ h, applyLeafEventsPos batch.events hp h = some p
  /-- `activeLeafL` is a valid descendant leaf below `firstImplicit (currentWindow d T')`. -/
  activeLeafL_spec :
    firstImplicit (currentWindow d (T ++ [c])) < (currentWindow d (T ++ [c])).length →
      batch.activeLeafL < firstImplicit (currentWindow d (T ++ [c])) ∧
      (currentWindow d (T ++ [c])).drop (firstImplicit (currentWindow d (T ++ [c]))) <+:
        (currentWindow d (T ++ [c])).drop batch.activeLeafL
  /-- `leafHandleAt p` returns the live handle sitting at active suffix leaf `p`. -/
  leafHandleAt_spec : ∀ p, winStart d (T ++ [c]) ≤ p →
    IsLeafRepresented (currentWindow d (T ++ [c])) (p - winStart d (T ++ [c])) →
    applyLeafEventsPos batch.events hp (batch.leafHandleAt p) = some p
  /-- `frontierLeafPtr w` returns a live handle at an active leaf in the `k`-mer class `w`. -/
  frontierLeafPtr_spec : ∀ w,
    (∃ p, IsActiveKmerPos d k (T ++ [c]) p ∧ kmer (T ++ [c]) k p = w) →
    ∃ p, applyLeafEventsPos batch.events hp (batch.frontierLeafPtr w) = some p ∧
      IsActiveKmerPos d k (T ++ [c]) p ∧ kmer (T ++ [c]) k p = w

/-- Dynamic order-maintenance comparison of two live suffix-leaf handles in `bp` (`O(1)`):
compares the corresponding real suffixes in `currentWindow d bp.stream`. -/
@[expose] def bpOmCmp {α : Type} [LinearOrder α] (d : ℕ) (bp : BPLinkedOMState α)
    (h₁ h₂ : ℕ) : Ordering :=
  match bp.handlePos h₁, bp.handlePos h₂ with
  | some p₁, some p₂ =>
    compareOfLessAndEq
      ((currentWindow d bp.stream).drop (p₁ - winStart d bp.stream))
      ((currentWindow d bp.stream).drop (p₂ - winStart d bp.stream))
  | _, _ => .eq

/-- Operations of the LCE-free, LCA-free BP-linked sliding suffix tree + OM interface
(Sections 2.2 and 5.1, `main.tex:659-663`). -/
inductive BPLinkedOMOp (α : Type) : Type where
  /-- Advance the sliding suffix tree by character `c` and emit the resulting `ShiftBatch`. -/
  | shift (c : α)
  /-- Query the total stream length `|T|` (yielding `winStart d T = |T| - d`). -/
  | streamLen
  /-- Compare two live suffix-leaf handles in `O(1)` via the dynamic OM structure. -/
  | omCompare (h₁ h₂ : ℕ)
  deriving DecidableEq

/-- Result types of `BPLinkedOMOp`. -/
abbrev BPLinkedOMOp.Result {α : Type} : BPLinkedOMOp α → Type
  | .shift _ => ShiftBatch α
  | .streamLen => ℕ
  | .omCompare _ _ => Ordering

/-- State-transition specification of the BP-linked sliding suffix tree and dynamic OM structure
(`main.tex:659-663`). Notice there are zero LCE or dynamic LCA operations. -/
abbrev bpLinkedTreeOMSpec (α : Type) [LinearOrder α] (d k : ℕ) :
    StateTransitionSpec.{0, 0, 0} where
  State := BPLinkedOMState α
  Op := BPLinkedOMOp α
  Result := BPLinkedOMOp.Result
  step bp o bp' a :=
    match o with
    | .shift c =>
      ValidBPShiftBatch d k bp.stream c bp.handlePos a ∧
        bp' = ⟨bp.stream ++ [c], applyLeafEventsPos a.events bp.handlePos⟩
    | .streamLen => bp' = bp ∧ a = bp.stream.length
    | .omCompare h₁ h₂ => bp' = bp ∧ a = bpOmCmp d bp h₁ h₂
  valid bp o :=
    bp.Valid d ∧
      match o with
      | .shift _ => True
      | .streamLen => True
      | .omCompare h₁ h₂ => (∃ p₁, bp.handlePos h₁ = some p₁) ∧ (∃ p₂, bp.handlePos h₂ = some p₂)

/-- Cost profile on `bpLinkedTreeOMSpec`: `cShift` for advancing the BP-linked sliding suffix tree
and `cOM` (`O(1)`) for `streamLen` and dynamic OM handle comparisons. -/
@[expose] def bpLinkedOMCharge {α : Type} [LinearOrder α] (d k cShift cOM : ℕ)
    (_ : (bpLinkedTreeOMSpec α d k).State) : (bpLinkedTreeOMSpec α d k).Op → ℕ
  | .shift _ => cShift
  | .streamLen => cOM
  | .omCompare _ _ => cOM

/-- Shift cost under `bpLinkedOMCharge`. -/
@[simp] theorem bpLinkedOMCharge_shift {α : Type} [LinearOrder α] (d k cShift cOM : ℕ)
    (s : (bpLinkedTreeOMSpec α d k).State) (c : α) :
    bpLinkedOMCharge d k cShift cOM s (.shift c) = cShift := by
  rfl

/-- Stream-length query cost under `bpLinkedOMCharge`. -/
@[simp] theorem bpLinkedOMCharge_streamLen {α : Type} [LinearOrder α] (d k cShift cOM : ℕ)
    (s : (bpLinkedTreeOMSpec α d k).State) :
    bpLinkedOMCharge d k cShift cOM s .streamLen = cOM := by
  rfl

/-- Dynamic OM comparison cost under `bpLinkedOMCharge`. -/
@[simp] theorem bpLinkedOMCharge_omCompare {α : Type} [LinearOrder α] (d k cShift cOM : ℕ)
    (s : (bpLinkedTreeOMSpec α d k).State) (h₁ h₂ : ℕ) :
    bpLinkedOMCharge d k cShift cOM s (.omCompare h₁ h₂) = cOM := by
  rfl

/-! ## Token-table state-transition specification (Algorithms 2–5 with exact work charging) -/

/-- Operations of the frontier-token lifecycle store executing Algorithms 2–5. -/
inductive TokenStoreOp (α : Type) : Type where
  /-- Execute one full Appendix A shift (`tokenShiftStep`) on character `c` and `batch`. -/
  | applyShift (c : α) (batch : ShiftBatch α)
  /-- Query the token assigned to active position `p` (`occToken p`). -/
  | occTokenAt (p : ℕ)
  /-- Query the representative handle of active token `τ` (`repHandle τ`). -/
  | repHandleOf (τ : ℕ)

/-- Result types of `TokenStoreOp`. -/
abbrev TokenStoreOp.Result {α : Type} : TokenStoreOp α → Type
  | .applyShift _ _ => Unit
  | .occTokenAt _ => Option ℕ
  | .repHandleOf _ => Option ℕ

/-- Deterministic specification of the frontier-token store executing `tokenShiftStep`
(Algorithms 2–5). -/
abbrev tokenStoreSpec (α : Type) [DecidableEq α] (d k : ℕ) : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (State := List α × TokenState α) (Op := TokenStoreOp α)
    (Result := TokenStoreOp.Result)
    fun s o => match o with
      | .applyShift c batch =>
        let res := tokenShiftStep d k s.1 c batch.events batch.activeLeafL
          batch.leafHandleAt batch.frontierLeafPtr s.2
        ((s.1 ++ [c], res.1), ())
      | .occTokenAt p => (s, s.2.occToken p)
      | .repHandleOf τ => (s, (s.2.tokenOf τ).bind TokenRec.repHandle)

/-- Exact step-work charge profile on `tokenStoreSpec`: each `applyShift` is charged `cTok * w`
where `w` is the exact step work returned by `tokenShiftStep` (including every handle attach/detach,
`DeleteToken` handle-clearing loop iteration, `RepairRepresentatives` step, `GetToken`,
`InsertOccurrence`, and `DeleteOccurrence`), while lookups cost `cTok`. -/
@[expose] def tokenStoreCharge {α : Type} [DecidableEq α] (d k cTok : ℕ)
    (s : (tokenStoreSpec α d k).State) : (tokenStoreSpec α d k).Op → ℕ
  | .applyShift c batch =>
    cTok * (tokenShiftStep d k s.1 c batch.events batch.activeLeafL
      batch.leafHandleAt batch.frontierLeafPtr s.2).2
  | .occTokenAt _ => cTok
  | .repHandleOf _ => cTok

/-! ## Handle-position preservation across Algorithms 2–5 -/

private theorem applyLeafEvent_handlePos {α : Type} [DecidableEq α] (d k : ℕ) (T' : List α)
    (ev : LeafEvent) (st : TokenState α) (x : ℕ) :
    ((applyLeafEvent d k T' ev st).1.handleOf x).map HandleRec.pos =
      applyLeafEventPos ev (fun y => (st.handleOf y).map HandleRec.pos) x := by
  cases ev with
  | delete h =>
    rw [applyLeafEvent_delete, applyLeafEventPos_delete]
    dsimp only
    by_cases hxh : x = h
    · subst x; simp [Function.update_self]
    · rw [Function.update_of_ne hxh, Function.update_of_ne hxh]
      exact detachHandle_handlePos h st x
  | retarget h newPos anchor =>
    rw [applyLeafEvent_retarget, applyLeafEventPos_retarget]
    dsimp only
    rw [processHandle_handlePos]
    dsimp only
    by_cases hxh : x = h
    · subst x; simp [Function.update_self]
    · rw [Function.update_of_ne hxh, Function.update_of_ne hxh]
      exact detachHandle_handlePos h st x
  | insert h pos anchor =>
    rw [applyLeafEvent_insert, applyLeafEventPos_insert]
    dsimp only
    rw [processHandle_handlePos]
    dsimp only
    by_cases hxh : x = h
    · subst x; simp [Function.update_self]
    · rw [Function.update_of_ne hxh, Function.update_of_ne hxh]

private theorem applyLeafEvents_handlePos {α : Type} [DecidableEq α] (d k : ℕ) (T' : List α) :
    ∀ (events : List LeafEvent) (st : TokenState α) (hp : ℕ → Option ℕ),
      (∀ y, hp y = (st.handleOf y).map HandleRec.pos) →
      ∀ x, ((applyLeafEvents d k T' events st).1.handleOf x).map HandleRec.pos =
        applyLeafEventsPos events hp x
  | [], _, _, hmap, x => (hmap x).symm
  | ev :: rest, st, hp, hmap, x => by
    rw [applyLeafEvents_cons, applyLeafEventsPos_cons]
    dsimp only
    apply applyLeafEvents_handlePos d k T' rest
    intro y
    rw [applyLeafEvent_handlePos]
    have hfun : (fun z => (st.handleOf z).map HandleRec.pos) = hp := funext fun z => (hmap z).symm
    rw [hfun]

/-- Executing `tokenShiftStep` preserves the exact handle-position map produced by
`applyLeafEventsPos` across all four phases (Algorithms 2–5). -/
theorem tokenShiftStep_handlePos {α : Type} [DecidableEq α] (d k : ℕ) (T : List α) (c : α)
    (events : List LeafEvent) (activeLeafL : ℕ) (leafHandleAt : ℕ → ℕ)
    (frontierLeafPtr : List α → ℕ) (st : TokenState α) (hp : ℕ → Option ℕ)
    (hmap : ∀ y, hp y = (st.handleOf y).map HandleRec.pos) (x : ℕ) :
    ((tokenShiftStep d k T c events activeLeafL leafHandleAt frontierLeafPtr st).1.handleOf x).map
        HandleRec.pos =
      applyLeafEventsPos events hp x := by
  rw [tokenShiftStep_decompose]
  dsimp only
  set st₁ := (applyLeafEvents d k (T ++ [c]) events st).1
  set st₂ := (if winStart d T < winStart d (T ++ [c]) ∧ IsActiveKmerPos d k T (winStart d T) then
      deleteOccurrence (winStart d T) st₁ else (st₁, 0)).1
  set st₃ := (repairRepresentatives frontierLeafPtr st₂).1
  have h123 : (st₃.handleOf x).map HandleRec.pos = applyLeafEventsPos events hp x := by
    dsimp only [st₃]
    rw [repairRepresentatives_handlePos]
    have h2 : (st₂.handleOf x).map HandleRec.pos = (st₁.handleOf x).map HandleRec.pos := by
      dsimp only [st₂]
      split_ifs
      · exact deleteOccurrence_handlePos (winStart d T) st₁ x
      · rfl
    rw [h2]
    exact applyLeafEvents_handlePos d k (T ++ [c]) events st hp hmap x
  split_ifs
  · have hgt := getToken_handlePos d k (T ++ [c]) activeLeafL leafHandleAt
      ((T ++ [c]).length - k) st₃ x
    cases hopt : (getToken d k (T ++ [c]) activeLeafL leafHandleAt
        ((T ++ [c]).length - k) st₃).2.1 with
    | none => exact hgt.trans h123
    | some τ =>
      dsimp only
      exact (insertOccurrence_handlePos _ τ _ x).trans (hgt.trans h123)
  · exact h123

private theorem validBPEvent_to_validLeafEvent {α : Type} {d k : ℕ}
    {T : List α} {c : α} {st : TokenState α} {hp : ℕ → Option ℕ} {ev : LeafEvent}
    (hmap : ∀ y, hp y = (st.handleOf y).map HandleRec.pos)
    (hv : ValidBPEvent d k T c hp ev) :
    ValidLeafEvent d k T c st ev := by
  have hsome : ∀ h p, hp h = some p ↔ ∃ hr, st.handleOf h = some hr ∧ hr.pos = p := fun h p => by
    rw [hmap h]; cases st.handleOf h <;> simp
  have hnone : ∀ h, hp h = none ↔ st.handleOf h = none := fun h => by
    rw [hmap h]; cases st.handleOf h <;> simp
  cases ev with
  | delete h =>
    obtain ⟨p, hp'⟩ := hv
    obtain ⟨hr, hfh, _⟩ := (hsome h p).mp hp'
    exact ⟨hr, hfh⟩
  | retarget h newPos anchor =>
    obtain ⟨⟨p, hp'⟩, hwin, hleaf, huniq, hanc⟩ := hv
    obtain ⟨hr, hfh, _⟩ := (hsome h p).mp hp'
    refine ⟨⟨hr, hfh⟩, hwin, hleaf, fun h' hr' hne hfh' =>
        huniq h' hr'.pos hne ((hsome h' hr'.pos).mpr ⟨hr', hfh', rfl⟩), fun h₀ ha => ?_⟩
    obtain ⟨hne, p₀, hp₀, hact0, hactn, hkm, hneL⟩ := hanc h₀ ha
    obtain ⟨hr₀, hfh₀, rfl⟩ := (hsome h₀ p₀).mp hp₀
    exact ⟨hne, hr₀, hfh₀, hact0, hactn, hkm, hneL⟩
  | insert h pos anchor =>
    obtain ⟨hn, hwin, hleaf, huniq, hanc⟩ := hv
    refine ⟨(hnone h).mp hn, hwin, hleaf, fun h' hr' hfh' =>
        huniq h' hr'.pos ((hsome h' hr'.pos).mpr ⟨hr', hfh', rfl⟩), fun h₀ ha => ?_⟩
    obtain ⟨p₀, hp₀, hact0, hactn, hkm, hneL⟩ := hanc h₀ ha
    obtain ⟨hr₀, hfh₀, rfl⟩ := (hsome h₀ p₀).mp hp₀
    exact ⟨hr₀, hfh₀, hact0, hactn, hkm, hneL⟩

private theorem validBPEventSeq_to_validLeafEventSeq {α : Type} [DecidableEq α] {d k : ℕ}
    {T : List α} {c : α} :
    ∀ (events : List LeafEvent) (st : TokenState α) (hp : ℕ → Option ℕ),
      (∀ y, hp y = (st.handleOf y).map HandleRec.pos) →
      ValidBPEventSeq d k T c hp events →
      ValidLeafEventSeq d k T c st events
  | [], _, _, _, _ => trivial
  | ev :: rest, st, hp, hmap, ⟨hv, hrest⟩ => by
    refine ⟨validBPEvent_to_validLeafEvent hmap hv, ?_⟩
    apply validBPEventSeq_to_validLeafEventSeq rest _ (applyLeafEventPos ev hp) _ hrest
    intro y
    rw [applyLeafEvent_handlePos]
    have hfun : (fun z => (st.handleOf z).map HandleRec.pos) = hp := funext fun z => (hmap z).symm
    rw [hfun]

/-- Any position-level `ValidBPShiftBatch` lifts to a `ValidShiftBatch` for `TokenState` whenever
`hp` agrees with `st.handleOf` on handle positions. -/
theorem validBPShiftBatch_to_validShiftBatch {α : Type} [DecidableEq α] {d k : ℕ}
    {T : List α} {c : α} {st : TokenState α} {hp : ℕ → Option ℕ} {batch : ShiftBatch α}
    (hmap : ∀ y, hp y = (st.handleOf y).map HandleRec.pos)
    (hbp : ValidBPShiftBatch d k T c hp batch) :
    ValidShiftBatch d k T c st batch.events batch.activeLeafL
      batch.leafHandleAt batch.frontierLeafPtr := by
  have hpost : ∀ h, ((applyLeafEvents d k (T ++ [c]) batch.events st).1.handleOf h).map
      HandleRec.pos = applyLeafEventsPos batch.events hp h :=
    applyLeafEvents_handlePos d k (T ++ [c]) batch.events st hp hmap
  refine
    { events_valid := validBPEventSeq_to_validLeafEventSeq batch.events st hp hmap hbp.events_valid
      post_handle_is_leaf := fun h hr hfh => by
        apply hbp.post_handle_is_leaf h hr.pos
        rw [← hpost h, hfh]; rfl
      post_leaf_has_handle := fun p hwin hleaf => by
        obtain ⟨h, hh⟩ := hbp.post_leaf_has_handle p hwin hleaf
        rw [← hpost h] at hh
        cases hfh : (applyLeafEvents d k (T ++ [c]) batch.events st).1.handleOf h with
        | none => rw [hfh] at hh; simp at hh
        | some hr =>
          rw [hfh] at hh; simp only [Option.map_some, Option.some.injEq] at hh
          exact ⟨h, hr, hfh, hh⟩
      activeLeafL_spec := hbp.activeLeafL_spec
      leafHandleAt_spec := fun p hwin hleaf => by
        have hh := hbp.leafHandleAt_spec p hwin hleaf
        rw [← hpost _] at hh
        cases hfh : (applyLeafEvents d k (T ++ [c]) batch.events st).1.handleOf
            (batch.leafHandleAt p) with
        | none => rw [hfh] at hh; simp at hh
        | some hr =>
          rw [hfh] at hh; simp only [Option.map_some, Option.some.injEq] at hh
          exact ⟨hr, rfl, hh⟩
      frontierLeafPtr_spec := fun w hw => by
        obtain ⟨p, hh, hact, hkm⟩ := hbp.frontierLeafPtr_spec w hw
        rw [← hpost _] at hh
        cases hfh : (applyLeafEvents d k (T ++ [c]) batch.events st).1.handleOf
            (batch.frontierLeafPtr w) with
        | none => rw [hfh] at hh; simp at hh
        | some hr =>
          rw [hfh] at hh; simp only [Option.map_some, Option.some.injEq] at hh
          exact ⟨hr, rfl, hh ▸ hact, hh ▸ hkm⟩ }

/-! ## Lemma 7 (`lem:token-lifecycle`): LCE-free key-comparison oracle refinement -/

/-- Lower specification for Lemma 7 (`lem:token-lifecycle`): BP-linked sliding suffix tree + OM
paired with the Appendix A token store (zero LCE, zero LCA). -/
abbrev tokenLifecycleLower (α : Type) [LinearOrder α] (d k : ℕ) : StateTransitionSpec.{0, 0, 0} :=
  product (bpLinkedTreeOMSpec α d k) (tokenStoreSpec α d k)

/-- Abstract `KeyedWindowState` determined by `(bp, st)`: each active `k`-mer position `p` is keyed
by its active frontier token `(st.occToken p).getD 0`, compared in `O(1)` via Lemma 6
(`compareTokens` + `bpOmCmp`). -/
@[expose] def tokenKeyedState {α : Type} [LinearOrder α] (d : ℕ)
    (bp : BPLinkedOMState α) (st : TokenState α) : KeyedWindowState α ℕ where
  stream := bp.stream
  keyOf p := (st.occToken p).getD 0
  cmpKey τ₁ τ₂ :=
    compareTokens (fun τ => (st.tokenOf τ).bind TokenRec.repHandle) (bpOmCmp d bp) τ₁ τ₂

/-- Under `TokenInv d k T st` and matching handle positions, `tokenKeyedState d bp st` satisfies
`KeyedWindowState.Valid d k` via Lemma 6 (`TokenInv.compareTokens_eq`). -/
theorem tokenKeyedState_valid {α : Type} [LinearOrder α] {d k : ℕ}
    {bp : BPLinkedOMState α} {st : TokenState α}
    (htok : TokenInv d k bp.stream st)
    (hmap : ∀ h, bp.handlePos h = (st.handleOf h).map HandleRec.pos) :
    (tokenKeyedState d bp st).Valid d k := by
  intro p q hp hq
  obtain ⟨τ₁, _, hocc₁, _, _, _⟩ := htok.occ_of_active p hp
  obtain ⟨τ₂, _, hocc₂, _, _, _⟩ := htok.occ_of_active q hq
  dsimp only [tokenKeyedState]
  rw [hocc₁, hocc₂]
  dsimp only [Option.getD_some]
  refine htok.compareTokens_eq (fun h₁ h₂ hr₁ hr₂ hf1 hf2 => ?_) hp hq hocc₁ hocc₂
  unfold bpOmCmp
  rw [hmap h₁, hmap h₂, hf1, hf2]
  rfl

/-- Methods implementing `keyedWindowSpec α ℕ d k` via `bpLinkedTreeOMSpec` and `tokenStoreSpec`
without any LCE or dynamic LCA queries (`main.tex:659-663`, Algorithms 2–5). -/
def tokenLifecycleMethods {α : Type} [LinearOrder α] (d k : ℕ) :
    Methods (keyedWindowSpec α ℕ d k) (tokenLifecycleLower α d k)
  | .shift c =>
    .liftBind (.inl (.shift c)) fun batch =>
    .liftBind (.inr (.applyShift c batch)) fun _ =>
    .pure ()
  | .windowStart =>
    .liftBind (.inl .streamLen) fun len =>
    let n : ℕ := len
    .pure (n - d)
  | .newestValidKey =>
    .liftBind (.inl .streamLen) fun len =>
    let n : ℕ := len
    if 0 < k ∧ n - d ≤ n - k ∧ (n - k) + k ≤ n then
      .liftBind (.inr (.occTokenAt (n - k))) fun opt =>
      let o : Option ℕ := opt
      .pure (some (n - k, o.getD 0))
    else
      .pure none
  | .cmpKeys τ₁ τ₂ =>
    if τ₁ = τ₂ then
      .pure .eq
    else
      .liftBind (.inr (.repHandleOf τ₁)) fun opt₁ =>
      let o₁ : Option ℕ := opt₁
      .liftBind (.inr (.repHandleOf τ₂)) fun opt₂ =>
      let o₂ : Option ℕ := opt₂
      match o₁, o₂ with
      | some h₁, some h₂ =>
        .liftBind (.inl (.omCompare h₁ h₂)) fun ord =>
        .pure ord
      | _, _ => .pure .eq

/-- Upper amortized charge profile on `keyedWindowSpec α ℕ d k` achieved by Lemma 7
(`lem:token-lifecycle`, `main.tex:659-663`): `cShift + 18 * cTok` amortized per shift,
`cOM + cTok` per metadata query, and `2 * cTok + cOM` worst-case per `k`-mer comparison. -/
@[expose] def tokenLifecycleUpperCharge {α : Type} [LinearOrder α]
    (d k cShift cOM cTok : ℕ)
    (_ : (keyedWindowSpec α ℕ d k).State) : (keyedWindowSpec α ℕ d k).Op → ℕ
  | .shift _ => cShift + 18 * cTok
  | .windowStart => cOM
  | .newestValidKey => cOM + cTok
  | .cmpKeys _ _ => 2 * cTok + cOM

/-- Joint potential function for Lemma 7 (`lem:token-lifecycle`):
`6 * cTok * numImplicit (currentWindow d T) + cTok * totalHandles st`.
The `numImplicit` term amortizes all sliding suffix-tree leaf events (`leafEvent_amortized_budget`),
while `totalHandles` amortizes handle detaches and `DeleteToken` handle-list clearings. -/
@[expose] def tokenLifecyclePotential {α : Type} [DecidableEq α] (d cTok : ℕ)
    (e : BPLinkedOMState α × (List α × TokenState α)) : ℕ :=
  6 * cTok * numImplicit (currentWindow d e.2.1) + cTok * totalHandles e.2.2

/-- **Lemma 7 — Functional refinement (`lem:token-lifecycle`, `main.tex:659-663`)**:
the BP-linked sliding suffix tree + dynamic OM + Appendix A token store faithfully implements
`keyedWindowSpec α ℕ d k` without LCE or dynamic LCA queries. -/
def tokenLifecycleRefinement {α : Type} [LinearOrder α] (d k : ℕ) :
    Refinement (keyedWindowSpec α ℕ d k) (tokenLifecycleLower α d k) where
  methods := tokenLifecycleMethods d k
  inv e :=
    e.1.stream = e.2.1 ∧
      TokenInv d k e.2.1 e.2.2 ∧
      (∀ h, e.1.handlePos h = (e.2.2.handleOf h).map HandleRec.pos)
  abs e := tokenKeyedState d e.1 e.2.2
  valid {e} o hinv hv := by
    rcases e with ⟨bp, T, st⟩
    dsimp only at hinv hv
    rcases hinv with ⟨hstream, htok, hmap⟩
    have hbp_valid : bp.Valid d := by
      refine ⟨fun h p hp => ?_, fun p hwin hleaf => ?_, fun h₁ h₂ p hp1 hp2 => ?_⟩
      · rw [hmap h] at hp
        cases hfh : st.handleOf h with
        | none => rw [hfh] at hp; simp at hp
        | some hr =>
          rw [hfh] at hp; simp only [Option.map_some, Option.some.injEq] at hp
          rw [hstream, ← hp]; exact htok.handle_is_leaf h hr hfh
      · rw [hstream] at hwin hleaf
        obtain ⟨h, hr, hfh, hpos⟩ := htok.leaf_has_handle p hwin hleaf
        exact ⟨h, by rw [hmap h, hfh]; simp [hpos]⟩
      · rw [hmap h₁] at hp1; rw [hmap h₂] at hp2
        cases hf1 : st.handleOf h₁ with
        | none => rw [hf1] at hp1; simp at hp1
        | some hr₁ =>
          cases hf2 : st.handleOf h₂ with
          | none => rw [hf2] at hp2; simp at hp2
          | some hr₂ =>
            rw [hf1] at hp1; rw [hf2] at hp2
            simp only [Option.map_some, Option.some.injEq] at hp1 hp2
            exact htok.handle_pos_inj h₁ h₂ hr₁ hr₂ hf1 hf2 (hp1.trans hp2.symm)
    cases o with
    | shift c =>
      simp only [tokenLifecycleMethods]
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      refine ⟨⟨hbp_valid, trivial⟩, fun _ _ _ => ?_⟩
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      exact ⟨trivial, fun _ _ _ => .pure _ _⟩
    | windowStart =>
      simp only [tokenLifecycleMethods]
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      exact ⟨⟨hbp_valid, trivial⟩, fun _ _ _ => .pure _ _⟩
    | newestValidKey =>
      simp only [tokenLifecycleMethods]
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      refine ⟨⟨hbp_valid, trivial⟩, fun e₁ len h1 => ?_⟩
      rcases e₁ with ⟨bp₁, T₁, st₁⟩
      dsimp only at h1
      rcases h1 with ⟨⟨rfl, rfl⟩, hst1⟩
      cases hst1
      split_ifs
      · rw [StateTransitionSpec.demonicValid_liftBind_iff]
        exact ⟨trivial, fun _ _ _ => .pure _ _⟩
      · exact .pure _ _
    | cmpKeys τ₁ τ₂ =>
      rcases hv with ⟨_, ⟨p, hp, hp_eq⟩, ⟨q, hq, hq_eq⟩⟩
      dsimp only [tokenKeyedState] at hp hq hp_eq hq_eq
      rw [hstream] at hp hq
      obtain ⟨τ₁', rec₁, h1o, h1t, _, _⟩ := htok.occ_of_active p hp
      obtain ⟨τ₂', rec₂, h2o, h2t, _, _⟩ := htok.occ_of_active q hq
      rw [h1o] at hp_eq; dsimp only [Option.getD_some] at hp_eq; subst hp_eq
      rw [h2o] at hq_eq; dsimp only [Option.getD_some] at hq_eq; subst hq_eq
      obtain ⟨h₁, hr₁, hrep₁, hfh₁, _, _, _, _⟩ := htok.repHandle_spec h1t
      obtain ⟨h₂, hr₂, hrep₂, hfh₂, _, _, _, _⟩ := htok.repHandle_spec h2t
      simp only [tokenLifecycleMethods]
      split_ifs
      · exact .pure _ _
      · rw [StateTransitionSpec.demonicValid_liftBind_iff]
        refine ⟨trivial, fun e₁ opt₁ h1 => ?_⟩
        rcases e₁ with ⟨bp₁, T₁, st₁⟩
        dsimp only [tokenStoreSpec, StateTransitionSpec.ofFn] at h1
        rcases h1 with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
        rw [StateTransitionSpec.demonicValid_liftBind_iff]
        refine ⟨trivial, fun e₂ opt₂ h2 => ?_⟩
        rcases e₂ with ⟨bp₂, T₂, st₂⟩
        dsimp only [tokenStoreSpec, StateTransitionSpec.ofFn] at h2
        rcases h2 with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
        dsimp only
        rw [h1t, h2t]
        dsimp only [Option.bind_some]
        rw [hrep₁, hrep₂]
        rw [StateTransitionSpec.demonicValid_liftBind_iff]
        refine ⟨⟨hbp_valid, ⟨hr₁.pos, by rw [hmap h₁, hfh₁]; rfl⟩,
          ⟨hr₂.pos, by rw [hmap h₂, hfh₂]; rfl⟩⟩, fun _ _ _ => .pure _ _⟩
  correct {e} o {ans e' tr} hinv hv hrun := by
    rcases e with ⟨bp, T, st⟩
    dsimp only at hinv hv
    rcases hinv with ⟨hstream, htok, hmap⟩
    cases o with
    | shift c =>
      dsimp only [tokenLifecycleMethods] at hrun
      obtain ⟨_, batch, e₁, tr₁, h1, hrun1, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
      rcases e₁ with ⟨bp₁, T₁, st₁⟩
      dsimp only at h1
      rcases h1 with ⟨⟨hbp_batch, rfl⟩, hst1⟩
      cases hst1
      obtain ⟨_, _, e₂, tr₂, h2, hrun2, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun1
      rcases e₂ with ⟨bp₂, T₂, st₂⟩
      dsimp only [tokenStoreSpec, StateTransitionSpec.ofFn] at h2
      rcases h2 with ⟨rfl, ⟨rfl, rfl⟩, _⟩
      obtain ⟨rfl, rfl, _⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun2
      rw [hstream] at hbp_batch
      have hbatch := validBPShiftBatch_to_validShiftBatch hmap hbp_batch
      obtain ⟨htok', hpersist, _⟩ := tokenShiftStep_inv htok hbatch
      have hmap' : ∀ h, applyLeafEventsPos batch.events bp.handlePos h =
          ((tokenShiftStep d k T c batch.events batch.activeLeafL
              batch.leafHandleAt batch.frontierLeafPtr st).1.handleOf h).map HandleRec.pos :=
        fun h => (tokenShiftStep_handlePos d k T c batch.events batch.activeLeafL
          batch.leafHandleAt batch.frontierLeafPtr st bp.handlePos hmap h).symm
      have hstr' : (⟨bp.stream ++ [c], applyLeafEventsPos batch.events bp.handlePos⟩ :
          BPLinkedOMState α).stream = T ++ [c] := by
        dsimp only; rw [hstream]
      have hval' : (tokenKeyedState d
          ⟨bp.stream ++ [c], applyLeafEventsPos batch.events bp.handlePos⟩
          (tokenShiftStep d k T c batch.events batch.activeLeafL
            batch.leafHandleAt batch.frontierLeafPtr st).1).Valid d k := by
        apply tokenKeyedState_valid
        · rwa [hstr']
        · exact hmap'
      refine ⟨⟨rfl, hval', fun p hp hp' => ?_, rfl⟩, hstr', htok', hmap'⟩
      dsimp only [tokenKeyedState] at hp hp' ⊢
      rw [hstream] at hp hp'
      rw [hpersist p hp hp']
    | windowStart =>
      dsimp only [tokenLifecycleMethods] at hrun
      obtain ⟨_, len, e₁, tr₁, h1, hrun1, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
      rcases e₁ with ⟨bp₁, T₁, st₁⟩
      dsimp only at h1
      rcases h1 with ⟨⟨rfl, rfl⟩, hst1⟩
      cases hst1
      obtain ⟨rfl, rfl, _⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun1
      exact ⟨⟨rfl, rfl⟩, hstream, htok, hmap⟩
    | newestValidKey =>
      dsimp only [tokenLifecycleMethods] at hrun
      obtain ⟨_, len, e₁, tr₁, h1, hrun1, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
      rcases e₁ with ⟨bp₁, T₁, st₁⟩
      dsimp only at h1
      rcases h1 with ⟨⟨rfl, rfl⟩, hst1⟩
      cases hst1
      dsimp only at hrun1
      split_ifs at hrun1 with hcond
      · obtain ⟨_, opt, e₂, tr₂, h2, hrun2, _⟩ :=
          (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun1
        rcases e₂ with ⟨bp₂, T₂, st₂⟩
        dsimp only [tokenStoreSpec, StateTransitionSpec.ofFn] at h2
        rcases h2 with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
        obtain ⟨rfl, rfl, _⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun2
        have hact : IsActiveKmerPos d k bp₂.stream (bp₂.stream.length - k) := hcond
        refine ⟨⟨rfl, ?_⟩, hstream, htok, hmap⟩
        simp only [tokenKeyedState, hact, ↓reduceIte]
      · obtain ⟨rfl, rfl, _⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun1
        have hact : ¬ IsActiveKmerPos d k bp₁.stream (bp₁.stream.length - k) := hcond
        refine ⟨⟨rfl, ?_⟩, hstream, htok, hmap⟩
        simp only [tokenKeyedState, hact, ↓reduceIte]
    | cmpKeys τ₁ τ₂ =>
      rcases hv with ⟨_, ⟨p, hp, hp_eq⟩, ⟨q, hq, hq_eq⟩⟩
      dsimp only [tokenKeyedState] at hp hq hp_eq hq_eq
      rw [hstream] at hp hq
      obtain ⟨τ₁', rec₁, h1o, h1t, _, _⟩ := htok.occ_of_active p hp
      obtain ⟨τ₂', rec₂, h2o, h2t, _, _⟩ := htok.occ_of_active q hq
      rw [h1o] at hp_eq; dsimp only [Option.getD_some] at hp_eq; subst hp_eq
      rw [h2o] at hq_eq; dsimp only [Option.getD_some] at hq_eq; subst hq_eq
      obtain ⟨h₁, hr₁, hrep₁, hfh₁, _, _, _, _⟩ := htok.repHandle_spec h1t
      obtain ⟨h₂, hr₂, hrep₂, hfh₂, _, _, _, _⟩ := htok.repHandle_spec h2t
      dsimp only [tokenLifecycleMethods] at hrun
      split_ifs at hrun with hteq
      · obtain ⟨rfl, rfl, _⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun
        refine ⟨⟨rfl, ?_⟩, hstream, htok, hmap⟩
        simp only [tokenKeyedState, hteq, compareTokens_self]
      · obtain ⟨_, opt₁, e₁, tr₁, h1, hrun1, _⟩ :=
          (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
        rcases e₁ with ⟨bp₁, T₁, st₁⟩
        dsimp only [tokenStoreSpec, StateTransitionSpec.ofFn] at h1
        rcases h1 with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
        obtain ⟨_, opt₂, e₂, tr₂, h2, hrun2, _⟩ :=
          (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun1
        rcases e₂ with ⟨bp₂, T₂, st₂⟩
        dsimp only [tokenStoreSpec, StateTransitionSpec.ofFn] at h2
        rcases h2 with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
        dsimp only at hrun2
        rw [h1t, h2t] at hrun2
        dsimp only [Option.bind_some] at hrun2
        rw [hrep₁, hrep₂] at hrun2
        obtain ⟨_, ord, e₃, tr₃, h3, hrun3, _⟩ :=
          (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun2
        rcases e₃ with ⟨bp₃, T₃, st₃⟩
        dsimp only at h3
        rcases h3 with ⟨⟨rfl, rfl⟩, hst3⟩
        cases hst3
        obtain ⟨rfl, rfl, _⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun3
        refine ⟨⟨rfl, ?_⟩, hstream, htok, hmap⟩
        simp only [tokenKeyedState, compareTokens_of_ne _ _ hteq, h1t, h2t,
          Option.bind_some, hrep₁, hrep₂]

/-- Characterization of the invariant of `tokenLifecycleRefinement`. -/
theorem tokenLifecycleRefinement_inv {α : Type} [LinearOrder α] (d k : ℕ)
    (e : (tokenLifecycleLower α d k).State) :
    (tokenLifecycleRefinement (α := α) d k).inv e ↔
      e.1.stream = e.2.1 ∧
        TokenInv d k e.2.1 e.2.2 ∧
        (∀ h, e.1.handlePos h = (e.2.2.handleOf h).map HandleRec.pos) := by
  rfl

/-- **Lemma 7 — Amortized cost refinement (`lem:token-lifecycle`, `main.tex:659-663`)**:
under the joint potential `tokenLifecyclePotential d cTok` (`6 * cTok * numImplicit +
cTok * totalHandles`), every character shift pays amortized `cShift + 18 * cTok`, every metadata
query pays `≤ cOM + cTok`, and every key comparison pays worst-case `≤ 2 * cTok + cOM`, with zero
LCE or dynamic LCA queries. -/
theorem lem_token_lifecycle_amortized {α : Type} [LinearOrder α] (d k cShift cOM cTok : ℕ) :
    (tokenLifecycleRefinement (α := α) d k).Amortized
      (productCharge (bpLinkedOMCharge d k cShift cOM) (tokenStoreCharge d k cTok))
      (tokenLifecycleUpperCharge d k cShift cOM cTok)
      (tokenLifecyclePotential d cTok) := by
  refine ⟨fun {e} o {ans e' tr} hinv hv hrun => ?_⟩
  rcases e with ⟨bp, T, st⟩
  dsimp only [tokenLifecycleRefinement] at hinv hv hrun
  rcases hinv with ⟨hstream, htok, hmap⟩
  cases o with
  | shift c =>
    dsimp only [tokenLifecycleMethods] at hrun
    obtain ⟨_, batch, e₁, tr₁, h1, hrun1, rfl⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
    rcases e₁ with ⟨bp₁, T₁, st₁⟩
    dsimp only at h1
    rcases h1 with ⟨⟨hbp_batch, rfl⟩, hst1⟩
    cases hst1
    obtain ⟨_, _, e₂, tr₂, h2, hrun2, rfl⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun1
    rcases e₂ with ⟨bp₂, T₂, st₂⟩
    dsimp only [tokenStoreSpec, StateTransitionSpec.ofFn] at h2
    rcases h2 with ⟨rfl, ⟨rfl, rfl⟩, _⟩
    obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun2
    rw [hstream] at hbp_batch
    have hbatch := validBPShiftBatch_to_validShiftBatch hmap hbp_batch
    have hwork := (tokenShiftStep_inv htok hbatch).2.2
    have hlenS : (currentWindow d T).length ≤ d := by
      rw [length_currentWindow]; exact Nat.min_le_right _ _
    have hbud := leafEvent_amortized_budget hlenS c
      (by simpa only [currentWindow_append_singleton] using hbp_batch.events_budget)
    rw [← currentWindow_append_singleton] at hbud
    have hmul1 : cTok * ((tokenShiftStep d k T c batch.events batch.activeLeafL
          batch.leafHandleAt batch.frontierLeafPtr st).2 +
        totalHandles (tokenShiftStep d k T c batch.events batch.activeLeafL
          batch.leafHandleAt batch.frontierLeafPtr st).1) ≤
        cTok * (totalHandles st + 6 + 6 * batch.events.length) :=
      Nat.mul_le_mul_left cTok hwork
    have hmul2 : (6 * cTok) * (batch.events.length + numImplicit (currentWindow d (T ++ [c]))) ≤
        (6 * cTok) * (numImplicit (currentWindow d T) + 2) :=
      Nat.mul_le_mul_left (6 * cTok) hbud
    simp only [StateTransitionSpec.totalCostTranscript_cons,
      StateTransitionSpec.totalCostTranscript_nil, productCharge, bpLinkedOMCharge,
      tokenStoreCharge, tokenLifecycleUpperCharge, tokenLifecyclePotential]
    have hm1 : cTok * (tokenShiftStep d k T c batch.events batch.activeLeafL
          batch.leafHandleAt batch.frontierLeafPtr st).2 +
        cTok * totalHandles (tokenShiftStep d k T c batch.events batch.activeLeafL
          batch.leafHandleAt batch.frontierLeafPtr st).1 ≤
        cTok * totalHandles st + 6 * cTok + 6 * cTok * batch.events.length := by
      calc cTok * _ + cTok * _
          = cTok * (_ + _) := (Nat.mul_add _ _ _).symm
        _ ≤ cTok * (totalHandles st + 6 + 6 * batch.events.length) := hmul1
        _ = cTok * totalHandles st + 6 * cTok + 6 * cTok * batch.events.length := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm cTok 6, ← Nat.mul_assoc, Nat.mul_comm cTok 6]
    have hm2 : 6 * cTok * batch.events.length +
        6 * cTok * numImplicit (currentWindow d (T ++ [c])) ≤
        6 * cTok * numImplicit (currentWindow d T) + 12 * cTok := by
      calc 6 * cTok * _ + 6 * cTok * _
          = (6 * cTok) * (_ + _) := (Nat.mul_add _ _ _).symm
        _ ≤ (6 * cTok) * (numImplicit (currentWindow d T) + 2) := hmul2
        _ = 6 * cTok * numImplicit (currentWindow d T) + 12 * cTok := by
            rw [Nat.mul_add]; omega
    omega
  | windowStart =>
    dsimp only [tokenLifecycleMethods] at hrun
    obtain ⟨_, len, e₁, tr₁, h1, hrun1, rfl⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
    rcases e₁ with ⟨bp₁, T₁, st₁⟩
    dsimp only at h1
    rcases h1 with ⟨⟨rfl, rfl⟩, hst1⟩
    cases hst1
    obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun1
    simp only [StateTransitionSpec.totalCostTranscript_cons,
      StateTransitionSpec.totalCostTranscript_nil, productCharge, bpLinkedOMCharge,
      tokenLifecycleUpperCharge, tokenLifecyclePotential]
    omega
  | newestValidKey =>
    dsimp only [tokenLifecycleMethods] at hrun
    obtain ⟨_, len, e₁, tr₁, h1, hrun1, rfl⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
    rcases e₁ with ⟨bp₁, T₁, st₁⟩
    dsimp only at h1
    rcases h1 with ⟨⟨rfl, rfl⟩, hst1⟩
    cases hst1
    dsimp only at hrun1
    split_ifs at hrun1
    · obtain ⟨_, opt, e₂, tr₂, h2, hrun2, rfl⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun1
      rcases e₂ with ⟨bp₂, T₂, st₂⟩
      dsimp only [tokenStoreSpec, StateTransitionSpec.ofFn] at h2
      rcases h2 with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
      obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun2
      simp only [StateTransitionSpec.totalCostTranscript_cons,
        StateTransitionSpec.totalCostTranscript_nil, productCharge, bpLinkedOMCharge,
        tokenStoreCharge, tokenLifecycleUpperCharge, tokenLifecyclePotential]
      omega
    · obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun1
      simp only [StateTransitionSpec.totalCostTranscript_cons,
        StateTransitionSpec.totalCostTranscript_nil, productCharge, bpLinkedOMCharge,
        tokenLifecycleUpperCharge, tokenLifecyclePotential]
      omega
  | cmpKeys τ₁ τ₂ =>
    dsimp only [tokenLifecycleMethods] at hrun
    split_ifs at hrun
    · obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun
      simp only [StateTransitionSpec.totalCostTranscript_nil, tokenLifecycleUpperCharge,
        tokenLifecyclePotential]
      omega
    · obtain ⟨_, opt₁, e₁, tr₁, h1, hrun1, rfl⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
      rcases e₁ with ⟨bp₁, T₁, st₁⟩
      dsimp only [tokenStoreSpec, StateTransitionSpec.ofFn] at h1
      rcases h1 with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
      obtain ⟨_, opt₂, e₂, tr₂, h2, hrun2, rfl⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun1
      rcases e₂ with ⟨bp₂, T₂, st₂⟩
      dsimp only [tokenStoreSpec, StateTransitionSpec.ofFn] at h2
      rcases h2 with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
      dsimp only at hrun2
      cases h1r : (st.tokenOf τ₁).bind TokenRec.repHandle with
      | none =>
        rw [h1r] at hrun2
        obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun2
        simp only [StateTransitionSpec.totalCostTranscript_cons,
          StateTransitionSpec.totalCostTranscript_nil, productCharge, tokenStoreCharge,
          tokenLifecycleUpperCharge, tokenLifecyclePotential]
        omega
      | some h₁ =>
        rw [h1r] at hrun2
        cases h2r : (st.tokenOf τ₂).bind TokenRec.repHandle with
        | none =>
          rw [h2r] at hrun2
          obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun2
          simp only [StateTransitionSpec.totalCostTranscript_cons,
            StateTransitionSpec.totalCostTranscript_nil, productCharge, tokenStoreCharge,
            tokenLifecycleUpperCharge, tokenLifecyclePotential]
          omega
        | some h₂ =>
          rw [h2r] at hrun2
          obtain ⟨_, ord, e₃, tr₃, h3, hrun3, rfl⟩ :=
            (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun2
          rcases e₃ with ⟨bp₃, T₃, st₃⟩
          dsimp only at h3
          rcases h3 with ⟨⟨rfl, rfl⟩, hst3⟩
          cases hst3
          obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun3
          simp only [StateTransitionSpec.totalCostTranscript_cons,
            StateTransitionSpec.totalCostTranscript_nil, productCharge, bpLinkedOMCharge,
            tokenStoreCharge, tokenLifecycleUpperCharge, tokenLifecyclePotential]
          omega

/-- **Lemma 7 — Realized client certificate (`lem:token-lifecycle`, `main.tex:659-663`)**:
lifts `lem_token_lifecycle_amortized` to any native `StateTransitionImpl` realizing
`tokenLifecycleLower α d k`. -/
theorem lem_token_lifecycle_realized {α : Type} [LinearOrder α]
    {d k cShift cOM cTok : ℕ}
    {C τ : Type v} {exec : Execution (tokenLifecycleLower α d k) C τ}
    (R : StateTransitionImpl (tokenLifecycleLower α d k) exec)
    {weight : τ → ℕ} {ψ : (tokenLifecycleLower α d k).State → C → ℕ}
    (hB : Amortized R weight ψ
      (productCharge (bpLinkedOMCharge d k cShift cOM) (tokenStoreCharge d k cTok)))
    (absR : C → (tokenLifecycleLower α d k).State) (hR : ∀ {e c}, R.rep e c → e = absR c) :
    Amortized ((tokenLifecycleRefinement (α := α) d k).toModule.realize R)
      (total weight)
      (fun _ c => tokenLifecyclePotential d cTok (absR c) + ψ (absR c) c)
      (tokenLifecycleUpperCharge d k cShift cOM cTok) :=
  (lem_token_lifecycle_amortized d k cShift cOM cTok).realize hB absR hR

/-! ## Theorem 2 (`theo:lcefree-min`): End-to-end LCE-free lexicographic minimizer -/

/-- Full lower specification for Theorem 2 (`theo:lcefree-min`): the BP-linked sliding suffix tree
with dynamic order maintenance (`bpLinkedTreeOMSpec`), the Appendix A frontier-token store
(`tokenStoreSpec`), and a doubly-ended queue (`dequeSpec`). Contains zero LCE or dynamic LCA
operations. -/
abbrev lceFreeMinimizerLower (α : Type) [LinearOrder α] (d k : ℕ) :
    StateTransitionSpec.{0, 0, 0} :=
  product (tokenLifecycleLower α d k) (dequeSpec (ℕ × ℕ))

/-- Lower charge profile for Theorem 2 (`theo:lcefree-min`). -/
@[expose] def lceFreeMinimizerLowerCharge {α : Type} [LinearOrder α]
    (d k cShift cOM cTok cDeq : ℕ) :
    (lceFreeMinimizerLower α d k).State → (lceFreeMinimizerLower α d k).Op → ℕ :=
  productCharge
    (productCharge (bpLinkedOMCharge d k cShift cOM) (tokenStoreCharge d k cTok))
    (fun _ _ => cDeq)

/-- Upper amortized charge profile for Theorem 2 (`theo:lcefree-min`, `main.tex:397-401`):
`cShift + 24 * cTok + 4 * cOM + 7 * cDeq` per shift (`cShift + O(1)` amortized, i.e., `O(1)`
amortized over constant-size alphabets or `O(log σ)` over general alphabets of size `σ`) and
`cDeq` (`O(1)` worst-case) per `queryMin`. -/
@[expose] def lceFreeMinimizerUpperCharge {α : Type} [LinearOrder α]
    (d k cShift cOM cTok cDeq : ℕ) :
    (slidingMinimizerSpec (α := α) d k).State → (slidingMinimizerSpec (α := α) d k).Op → ℕ :=
  genericDequeUpperCharge d k (cShift + 18 * cTok) (cOM + cTok) (2 * cTok + cOM) cDeq

/-- Combined potential function for Theorem 2 (`theo:lcefree-min`):
the generic monotone deque potential plus Lemma 7's `numImplicit` and `totalHandles` potentials. -/
@[expose] def lceFreeMinimizerPotential {α : Type} [DecidableEq α] (d cOM cTok cDeq : ℕ)
    (e : (BPLinkedOMState α × (List α × TokenState α)) × List (ℕ × ℕ)) : ℕ :=
  (2 * cDeq + (2 * cTok + cOM)) * e.2.length + tokenLifecyclePotential d cTok e.1

/-- **Theorem 2 — Full LCE-free refinement (`theo:lcefree-min`, `main.tex:397-401`)**:
direct algebraic composition of Lemma 4 (`genericDequeRefinement`) with Lemma 7
(`tokenLifecycleRefinement`), maintaining exact leftmost lexicographic `k`-mer minimizers without
LCE or dynamic LCA queries. -/
def lceFreeMinimizerRefinement {α : Type} [LinearOrder α] (d k : ℕ) :
    Refinement (slidingMinimizerSpec (α := α) d k) (lceFreeMinimizerLower α d k) :=
  (genericDequeRefinement (α := α) (Key := ℕ) d k).comp
    (refinementProdLeft (tokenLifecycleRefinement (α := α) d k))

/-- **Theorem 2 — `O(d)` linear space bound (`theo:lcefree-min`, `main.tex:397-401`)**:
every invariant state of `lceFreeMinimizerRefinement` satisfies:
window length `≤ d`, active token count `≤ d`, total queued occurrences `≤ d`, total attached
handles `≤ d`, and deque size `≤ d`. -/
theorem theo_lcefree_min_space {α : Type} [LinearOrder α] {d k : ℕ}
    {e : (lceFreeMinimizerLower α d k).State}
    (hinv : (lceFreeMinimizerRefinement (α := α) d k).inv e) :
    (currentWindow d e.1.2.1).length ≤ d ∧
      activeTokenCount e.1.2.2 ≤ d ∧
      totalOccs e.1.2.2 ≤ d ∧
      totalHandles e.1.2.2 ≤ d ∧
      e.2.length ≤ d := by
  rcases e with ⟨⟨bp, T, st⟩, D⟩
  dsimp only [lceFreeMinimizerRefinement, Refinement.comp] at hinv
  rw [refinementProdLeft_inv, refinementProdLeft_abs, genericDequeRefinement_inv,
    tokenLifecycleRefinement_inv] at hinv
  rcases hinv with ⟨⟨hstream, htok, _⟩, _, hD⟩
  obtain ⟨hT, hO, hH⟩ := htok.space_bounds
  have hW : (currentWindow d T).length ≤ d := by
    rw [length_currentWindow]; exact Nat.min_le_right _ _
  have hDlen : D.length ≤ d := hD.length_le
  exact ⟨hW, hT, hO, hH, hDlen⟩

/-- The empty state `((BPLinkedOMState.empty, [], TokenState.empty), [])` satisfies
`(lceFreeMinimizerRefinement d k).inv`. -/
theorem lceFreeMinimizerRefinement_inv_init {α : Type} [LinearOrder α] (d k : ℕ) :
    (lceFreeMinimizerRefinement (α := α) d k).inv
      ((BPLinkedOMState.empty, [], TokenState.empty), []) := by
  dsimp only [lceFreeMinimizerRefinement, Refinement.comp]
  rw [refinementProdLeft_inv, refinementProdLeft_abs, genericDequeRefinement_inv,
    tokenLifecycleRefinement_inv]
  refine ⟨⟨rfl, tokenInv_empty d k, fun _ => rfl⟩, ?_, dequeInv_empty d k _⟩
  exact tokenKeyedState_valid (tokenInv_empty d k) (fun _ => rfl)

/-- **Theorem 2 — Amortized cost refinement (`theo:lcefree-min`, `main.tex:397-401`)**:
maintains the exact leftmost lexicographic `k`-mer minimizer in `O(d)` space,
`cShift + 24 * cTok + 4 * cOM + 7 * cDeq` amortized time per shift, and `cDeq` (`O(1)`)
worst-case time per minimizer query, with zero LCE or dynamic LCA queries. -/
theorem theo_lcefree_min_amortized {α : Type} [LinearOrder α]
    (d k cShift cOM cTok cDeq : ℕ) :
    (lceFreeMinimizerRefinement (α := α) d k).Amortized
      (lceFreeMinimizerLowerCharge d k cShift cOM cTok cDeq)
      (lceFreeMinimizerUpperCharge d k cShift cOM cTok cDeq)
      (lceFreeMinimizerPotential d cOM cTok cDeq) := by
  have h1 := refinementProdLeft_amortized (F := dequeSpec (ℕ × ℕ))
    (chargeF := fun _ _ => cDeq)
    (lem_token_lifecycle_amortized (α := α) d k cShift cOM cTok)
  have h2 := (genericDequeRefinement_amortized (α := α) (Key := ℕ)
    d k (cShift + 18 * cTok) (cOM + cTok) (2 * cTok + cOM) cDeq).mono
      (lower' := productCharge (tokenLifecycleUpperCharge d k cShift cOM cTok) (fun _ _ => cDeq))
      (fun _ o => by
        cases o with
        | inl o =>
          cases o with
          | shift _ =>
            rw [keyedDequeLowerCharge_inl_shift]; simp [productCharge, tokenLifecycleUpperCharge]
          | windowStart =>
            rw [keyedDequeLowerCharge_inl_windowStart]
            simp [productCharge, tokenLifecycleUpperCharge]
          | newestValidKey =>
            rw [keyedDequeLowerCharge_inl_newestValidKey]
            simp [productCharge, tokenLifecycleUpperCharge]
          | cmpKeys _ _ =>
            rw [keyedDequeLowerCharge_inl_cmpKeys]
            simp [productCharge, tokenLifecycleUpperCharge]
        | inr o => rw [keyedDequeLowerCharge_inr]; simp [productCharge])
      (fun _ _ _ => le_rfl)
  have hcomp := h2.comp h1
  refine ⟨fun {e} o {ans e' tr} hinv hv hrun => ?_⟩
  have hstep := hcomp.step o hinv hv hrun
  simpa only [lceFreeMinimizerRefinement, lceFreeMinimizerLowerCharge,
    lceFreeMinimizerUpperCharge, lceFreeMinimizerPotential, genericDequePotential_eq,
    refinementProdLeft_abs, Refinement.comp] using hstep

/-- **Theorem 2 — Realized client certificate (`theo:lcefree-min`, `main.tex:397-401`)**:
for any native realization `R` of `lceFreeMinimizerLower α d k`, the realized LCE-free minimizer
maintains the exact leftmost lexicographic `k`-mer minimizer in amortized `cShift + O(1)` time per
shift and worst-case `O(1)` time per query, without LCE or dynamic LCA queries. -/
theorem theo_lcefree_min_realized {α : Type} [LinearOrder α]
    {d k cShift cOM cTok cDeq : ℕ}
    {C τ : Type v} {exec : Execution (lceFreeMinimizerLower α d k) C τ}
    (R : StateTransitionImpl (lceFreeMinimizerLower α d k) exec)
    {weight : τ → ℕ} {ψ : (lceFreeMinimizerLower α d k).State → C → ℕ}
    (hB : Amortized R weight ψ (lceFreeMinimizerLowerCharge d k cShift cOM cTok cDeq))
    (absR : C → (lceFreeMinimizerLower α d k).State) (hR : ∀ {e c}, R.rep e c → e = absR c) :
    Amortized ((lceFreeMinimizerRefinement (α := α) d k).toModule.realize R)
      (total weight)
      (fun _ c => lceFreeMinimizerPotential d cOM cTok cDeq (absR c) + ψ (absR c) c)
      (lceFreeMinimizerUpperCharge d k cShift cOM cTok cDeq) :=
  (theo_lcefree_min_amortized d k cShift cOM cTok cDeq).realize hB absR hR

end Papers.arxiv_2607_00389
