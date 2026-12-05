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

public import Papers.arxiv_2607_00389.Defs
public import Papers.arxiv_2607_00389.FrontierTokens

/-!
# Frontier Token Lifecycle Engine (Algorithms 2–5 & Lemma 7 Core)

Formalization of the dynamic frontier-token lifecycle and Appendix A pseudocode (Algorithms 2–5)
from Minematsu and Inenaga, *Efficient LCE Queries and Lexicographic Minimizers on Sliding Suffix
Trees* (`arXiv:2607.00389`, Section 5.1 `lem:token-lifecycle` and Appendix A
`app:minimizer-pseudocode`).

This module implements every token-lifecycle operation from Algorithms 2–5 without LCE queries or
dynamic LCA:
* Leaf-event handlers: `detachHandle`, `locateFrontierNode`, `processHandle`, `onNewLeaf`,
  `onDeleteLeaf`, `onRetargetLeaf` (Algorithm 3, `alg:token-leaf-events`).
* Token deletion and representative repair: `deleteToken`, `repairRepresentatives`
  (Algorithm 4, `alg:token-repair`).
* Occurrence and token queries: `getToken`, `insertOccurrence`, `deleteOccurrence`
  (Algorithm 5, `alg:token-deque`), and the full per-shift token update `tokenShiftStep`
  (Algorithm 2, `alg:minimizer`).

We prove unconditionally under standard Lean axioms:
1. **Order-maintenance comparison (`TokenInv.compareTokens_eq`)**: by Lemma 6
   (`lem_token_order_cmp`), comparing active tokens via their representative handles reproduces
   exact lexicographic `k`-mer order.
2. **Linear space `O(d)` (`TokenInv.space_bounds`)**: active tokens, total occurrences, and total
   attached handles are each bounded by `d`.
3. **Per-operation potential bounds (`detachHandle_work`, `processHandle_work`,
   `deleteToken_work`)**: exact handle-set potential `totalHandles st = ∑_τ |H(τ)|` accounting.

Full multi-phase shift preservation is proved in `TokenLifecycleShift`.

## Main definitions

* `LeafEvent`, `HandleRec`, `TokenRec`, `TokenState`: data structures for Appendix A.
* `detachHandle`, `locateFrontierNode`, `processHandle`, `onNewLeaf`, `onDeleteLeaf`,
  `onRetargetLeaf`, `applyLeafEvent`, `applyLeafEvents`: Algorithm 3 routines.
* `deleteToken`, `repairRepresentatives`: Algorithm 4 routines.
* `getToken`, `insertOccurrence`, `deleteOccurrence`, `tokenShiftStep`: Algorithm 5 & Algorithm 2
  token-layer routines.
* `totalHandles`, `activeTokenCount`, `totalOccs`: exact space and potential accounting.
* `TokenInv`, `ValidLeafEvent`, `ValidLeafEventSeq`, `ValidShiftBatch`: steady-state invariant
  and valid BP-linked leaf-event batch contract.

## Main results

* `tokenInv_empty`: the empty initial state satisfies `TokenInv d k []`.
* `TokenInv.compareTokens_eq`: token comparison matches `k`-mer lexicographic order.
* `TokenInv.space_bounds`: `activeTokenCount st ≤ d`, `totalOccs st ≤ d`, `totalHandles st ≤ d`.
-/

public section

namespace Papers.arxiv_2607_00389

/-! ## Appendix A data structures: leaf events, handles, tokens, and state -/

/-- Leaf events reported by `UpdateBPLinkedTree` during a single shift (Algorithm 2 L765–773 and
Algorithm 3 `alg:token-leaf-events`). -/
inductive LeafEvent : Type where
  /-- Delete an active suffix leaf with handle `h` (`OnDeleteLeaf`). -/
  | delete (h : ℕ)
  /-- Retarget an existing suffix leaf handle `h` to absolute position `newPos`, with optional
  local anchor leaf handle `anchor` (`some h₀` when `strdepth(z) ≥ k`, else `none`)
  (`OnRetargetLeaf`). -/
  | retarget (h newPos : ℕ) (anchor : Option ℕ)
  /-- Insert a fresh suffix leaf handle `h` at absolute position `pos`, with optional local anchor
  leaf handle `anchor` (`OnNewLeaf`). -/
  | insert (h pos : ℕ) (anchor : Option ℕ)
  deriving DecidableEq

/-- Per-handle metadata stored for each live real suffix-leaf order-maintenance handle
(`main.tex:520-539`). -/
@[ext] structure HandleRec where
  /-- Absolute stream starting position of the suffix represented by this leaf handle. -/
  pos : ℕ
  /-- Active frontier token currently attached to this handle, or `none` if inactive/detached. -/
  token : Option ℕ
  deriving DecidableEq

/-- Per-token record representing one nonempty depth-`k` frontier class (`main.tex:546-548`). -/
@[ext] structure TokenRec (α : Type) where
  /-- Length-`k` frontier string identifying the depth-`k` locus of this token. -/
  frontierKmer : List α
  /-- Designated representative handle `repHandle(τ)`, or `none` while awaiting repair. -/
  repHandle : Option ℕ
  /-- List of leaf-order handles `H(τ)` currently attached to this frontier token. -/
  handles : List ℕ
  /-- Occurrence queue of active absolute `k`-mer positions belonging to this frontier class. -/
  occQueue : List ℕ
  deriving DecidableEq

/-- Complete state of the frontier-token lifecycle layer (Algorithms 2–5). -/
@[ext] structure TokenState (α : Type) where
  /-- Live leaf-order handles keyed by handle ID. -/
  handleOf : ℕ → Option HandleRec
  /-- Active frontier token records keyed by token ID. -/
  tokenOf : ℕ → Option (TokenRec α)
  /-- Frontier record at each materialized depth-`k` locus `w`, pointing to its active token ID. -/
  nodeToken : List α → Option ℕ
  /-- Occurrence pointer mapping each active `k`-mer position `p` to its active token ID. -/
  occToken : ℕ → Option ℕ
  /-- Pending repair list `R` of tokens whose representative handle became `none`. -/
  repairList : List ℕ
  /-- Next fresh token ID allocator (all active token IDs satisfy `τ < nextTokenId`). -/
  nextTokenId : ℕ

/-- Initial empty token state for an empty stream `[]`. -/
@[expose] def TokenState.empty {α : Type} : TokenState α where
  handleOf _ := none
  tokenOf _ := none
  nodeToken _ := none
  occToken _ := none
  repairList := []
  nextTokenId := 0

/-- Every handle entry in `TokenState.empty` is `none`. -/
@[simp] theorem TokenState.empty_handleOf {α : Type} (h : ℕ) :
    (TokenState.empty (α := α)).handleOf h = none := by
  rfl

/-! ## Potential and space accounting helpers -/

/-- Total number of attached handles `∑_τ |H(τ)|` across all active tokens (the potential paying
for `DeleteToken`'s handle-pointer cleanup in Algorithm 4 L849). -/
@[expose] def totalHandles {α : Type} (st : TokenState α) : ℕ :=
  ((List.range st.nextTokenId).map fun τ =>
    match st.tokenOf τ with
    | some rec => rec.handles.length
    | none => 0).sum

/-- Number of currently active frontier tokens (`τ < nextTokenId` with `tokenOf τ ≠ none`). -/
@[expose] def activeTokenCount {α : Type} (st : TokenState α) : ℕ :=
  ((List.range st.nextTokenId).map fun τ =>
    if (st.tokenOf τ).isSome then 1 else 0).sum

/-- Total number of entries across all active token occurrence queues. -/
@[expose] def totalOccs {α : Type} (st : TokenState α) : ℕ :=
  ((List.range st.nextTokenId).map fun τ =>
    match st.tokenOf τ with
    | some rec => rec.occQueue.length
    | none => 0).sum

private theorem sum_map_update_of_mem {β : Type*} [DecidableEq β] (l : List β) (hn : l.Nodup)
    (f : β → ℕ) (x : β) (v : ℕ) (hx : x ∈ l) :
    (l.map (Function.update f x v)).sum + f x = (l.map f).sum + v := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · have hrest : t.map (Function.update f x v) = t.map f :=
        List.map_congr_left fun y hy =>
          Function.update_of_ne (show y ≠ x from fun h => hn.1 (h ▸ hy)) v f
      rw [Function.update_self, hrest]
      omega
    · have hne : a ≠ x := fun h => hn.1 (h ▸ hxt)
      rw [Function.update_of_ne hne]
      have := ih hn.2 hxt
      omega

/-- Updating a single entry `τ₀ < n` shifts a range sum by `v - f τ₀`. -/
theorem sum_range_update (n τ₀ v : ℕ) (f : ℕ → ℕ) (hτ : τ₀ < n) :
    ((List.range n).map (Function.update f τ₀ v)).sum + f τ₀ =
      ((List.range n).map f).sum + v :=
  sum_map_update_of_mem (List.range n) List.nodup_range f τ₀ v (List.mem_range.mpr hτ)

/-- Extending a range by one and setting the new index `n` to `v` adds `v` to the sum. -/
theorem sum_range_succ_update (n v : ℕ) (f : ℕ → ℕ) :
    ((List.range (n + 1)).map (Function.update f n v)).sum =
      ((List.range n).map f).sum + v := by
  rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
    Function.update_self]
  have hrest : (List.range n).map (Function.update f n v) = (List.range n).map f :=
    List.map_congr_left fun y hy => by
      have hlt := List.mem_range.mp hy
      exact Function.update_of_ne (show y ≠ n by omega) v f
  rw [hrest]

/-- Updating a single active token entry `τ < st.nextTokenId` shifts `totalHandles` by the
change in its handle-list length. -/
theorem totalHandles_update_token {α : Type} {st st' : TokenState α} {τ : ℕ}
    {rec : TokenRec α} {v : Option (TokenRec α)}
    (hft : st.tokenOf τ = some rec) (hτ : τ < st.nextTokenId)
    (htok' : st'.tokenOf = Function.update st.tokenOf τ v)
    (hnxt : st'.nextTokenId = st.nextTokenId) :
    totalHandles st' + rec.handles.length =
      totalHandles st + (v.map fun r => r.handles.length).getD 0 := by
  unfold totalHandles
  rw [htok', hnxt]
  let f : ℕ → ℕ := fun t => match st.tokenOf t with | some r => r.handles.length | none => 0
  let vlen : ℕ := (v.map fun r => r.handles.length).getD 0
  have heq : (fun t => match Function.update st.tokenOf τ v t with
      | some r => r.handles.length | none => 0) = Function.update f τ vlen := by
    funext t
    by_cases ht : t = τ
    · subst t; cases v <;> simp [f, vlen]
    · simp [f, Function.update_of_ne ht]
  rw [heq]
  have hsum := sum_range_update st.nextTokenId τ vlen f hτ
  have hfτ : f τ = rec.handles.length := by simp [f, hft]
  rw [hfτ] at hsum
  exact hsum

/-! ## Algorithm 3 (`alg:token-leaf-events`): Leaf-event handlers -/

/-- **Algorithm 3 — `DetachHandle(h, R)` (`main.tex:801-811`)**:
detaches handle `h` from its attached token `τ` (if any), removes `h` from `H(τ)`, clears `h`'s
token pointer, and either picks another handle in `H(τ)` as `repHandle(τ)` or sets
`repHandle(τ) := none` and appends `τ` to the repair list `R`. Returns `(st', work)`. -/
@[expose] def detachHandle {α : Type} (h : ℕ) (st : TokenState α) : TokenState α × ℕ :=
  match st.handleOf h with
  | none => (st, 1)
  | some hr =>
    match hr.token with
    | none => (st, 1)
    | some τ =>
      let handleOf' := Function.update st.handleOf h (some { hr with token := none })
      match st.tokenOf τ with
      | none => ({ st with handleOf := handleOf' }, 1)
      | some rec =>
        let hs' := rec.handles.erase h
        if rec.repHandle = some h then
          match hs' with
          | h' :: _ =>
            let rec' := { rec with handles := hs', repHandle := some h' }
            ({ st with
                handleOf := handleOf'
                tokenOf := Function.update st.tokenOf τ (some rec') }, 1)
          | [] =>
            let rec' := { rec with handles := [], repHandle := none }
            ({ st with
                handleOf := handleOf'
                tokenOf := Function.update st.tokenOf τ (some rec')
                repairList := τ :: st.repairList }, 1)
        else
          let rec' := { rec with handles := hs' }
          ({ st with
              handleOf := handleOf'
              tokenOf := Function.update st.tokenOf τ (some rec') }, 1)

/-- `detachHandle` is a no-op with work `1` when handle `h` is absent. -/
theorem detachHandle_of_handleOf_none {α : Type} {h : ℕ} {st : TokenState α}
    (hfh : st.handleOf h = none) : detachHandle h st = (st, 1) := by
  simp [detachHandle, hfh]

/-- `detachHandle` is a no-op with work `1` when handle `h` is already detached. -/
theorem detachHandle_of_token_none {α : Type} {h : ℕ} {hr : HandleRec} {st : TokenState α}
    (hfh : st.handleOf h = some hr) (htok : hr.token = none) : detachHandle h st = (st, 1) := by
  simp [detachHandle, hfh, htok]

/-- Exact update performed by `detachHandle` on an attached live handle. -/
theorem detachHandle_of_attached {α : Type} {h τ : ℕ} {hr : HandleRec} {rec : TokenRec α}
    {st : TokenState α} (hfh : st.handleOf h = some hr) (htok : hr.token = some τ)
    (hft : st.tokenOf τ = some rec) :
    detachHandle h st =
      let handleOf' := Function.update st.handleOf h (some { hr with token := none })
      let hs' := rec.handles.erase h
      if rec.repHandle = some h then
        match hs' with
        | h' :: _ =>
          ({ st with
              handleOf := handleOf'
              tokenOf := Function.update st.tokenOf τ
                (some { rec with handles := hs', repHandle := some h' }) }, 1)
        | [] =>
          ({ st with
              handleOf := handleOf'
              tokenOf := Function.update st.tokenOf τ
                (some { rec with handles := [], repHandle := none })
              repairList := τ :: st.repairList }, 1)
      else
        ({ st with
            handleOf := handleOf'
            tokenOf := Function.update st.tokenOf τ (some { rec with handles := hs' }) }, 1) := by
  simp only [detachHandle, hfh, htok, hft]

/-- `detachHandle` preserves live handle positions. -/
theorem detachHandle_handlePos {α : Type} (h : ℕ) (st : TokenState α) (x : ℕ) :
    ((detachHandle h st).1.handleOf x).map HandleRec.pos = (st.handleOf x).map HandleRec.pos := by
  unfold detachHandle
  cases hfh : st.handleOf h with
  | none => rfl
  | some hr =>
    dsimp only
    cases hr.token with
    | none => rfl
    | some τ =>
      dsimp only
      have hupd : (Function.update st.handleOf h (some { hr with token := none }) x).map
          HandleRec.pos = (st.handleOf x).map HandleRec.pos := by
        by_cases hxh : x = h
        · subst x; rw [Function.update_self, hfh]; rfl
        · rw [Function.update_of_ne hxh]
      cases st.tokenOf τ with
      | none => exact hupd
      | some rec =>
        dsimp only
        split_ifs
        · cases rec.handles.erase h <;> exact hupd
        · exact hupd

/-- **Algorithm 3 — `LocateFrontierNode(h, z)` (`main.tex:813-820`)**:
when the local anchor `z` has string depth `≥ k` and yields existing leaf handle `anchor = some h₀`,
reads the frontier node of the token attached to `h₀`; otherwise materializes the depth-`k` locus
`kmer T' k pos` on `h`'s leaf path. -/
@[expose] def locateFrontierNode {α : Type} (T' : List α) (k pos : ℕ) (anchor : Option ℕ)
    (st : TokenState α) : List α :=
  match anchor with
  | some h₀ =>
    match st.handleOf h₀ with
    | some hr₀ =>
      match hr₀.token with
      | some τ₀ =>
        match st.tokenOf τ₀ with
        | some rec₀ => rec₀.frontierKmer
        | none => kmer T' k pos
      | none => kmer T' k pos
    | none => kmer T' k pos
  | none => kmer T' k pos

/-- Without an anchor handle, `locateFrontierNode` returns `kmer T' k pos`. -/
@[simp] theorem locateFrontierNode_none {α : Type} (T' : List α) (k pos : ℕ)
    (st : TokenState α) : locateFrontierNode T' k pos none st = kmer T' k pos := by
  rfl

/-- With an attached anchor handle `h₀`, `locateFrontierNode` reads its token's `frontierKmer`. -/
theorem locateFrontierNode_some_attached {α : Type} {T' : List α} {k pos h₀ τ₀ : ℕ}
    {hr₀ : HandleRec} {rec₀ : TokenRec α} {st : TokenState α}
    (hfh : st.handleOf h₀ = some hr₀) (htok : hr₀.token = some τ₀)
    (hft : st.tokenOf τ₀ = some rec₀) :
    locateFrontierNode T' k pos (some h₀) st = rec₀.frontierKmer := by
  simp [locateFrontierNode, hfh, htok, hft]

/-- **Algorithm 3 — `ProcessHandle(h, z)` (`main.tex:822-839`)**:
marks `h` inactive if its suffix has length `< k` (not an active `k`-mer position); otherwise
locates its depth-`k` frontier node `v`, attaches `h` to the existing token at `v` (restoring
`repHandle` if `none`), or creates a fresh active token at `v`. Returns `(st', optToken, work)`. -/
@[expose] def processHandle {α : Type} [DecidableEq α] (d k : ℕ) (T' : List α) (h : ℕ)
    (anchor : Option ℕ) (st : TokenState α) : TokenState α × Option ℕ × ℕ :=
  match st.handleOf h with
  | none => (st, none, 1)
  | some hr =>
    if IsActiveKmerPos d k T' hr.pos then
      let w := locateFrontierNode T' k hr.pos anchor st
      match st.nodeToken w with
      | some τ =>
        match st.tokenOf τ with
        | some rec =>
          let hs' := if h ∈ rec.handles then rec.handles else h :: rec.handles
          let rep' := match rec.repHandle with | none => some h | some r => some r
          let rec' := { rec with handles := hs', repHandle := rep' }
          let st' := { st with
            handleOf := Function.update st.handleOf h (some { hr with token := some τ })
            tokenOf := Function.update st.tokenOf τ (some rec') }
          (st', some τ, 1)
        | none => (st, none, 1)
      | none =>
        let τ := st.nextTokenId
        let newRec : TokenRec α :=
          { frontierKmer := w, repHandle := some h, handles := [h], occQueue := [] }
        let st' := { st with
          handleOf := Function.update st.handleOf h (some { hr with token := some τ })
          tokenOf := Function.update st.tokenOf τ (some newRec)
          nodeToken := Function.update st.nodeToken w (some τ)
          nextTokenId := τ + 1 }
        (st', some τ, 1)
    else
      let st' := { st with
        handleOf := Function.update st.handleOf h (some { hr with token := none }) }
      (st', none, 1)

/-- `processHandle` attaching an active handle to an existing frontier token `τ`. -/
theorem processHandle_of_active_some {α : Type} [DecidableEq α] {d k h τ : ℕ} {T' : List α}
    {hr : HandleRec} {anchor : Option ℕ} {rec : TokenRec α} {st : TokenState α}
    (hfh : st.handleOf h = some hr) (hact : IsActiveKmerPos d k T' hr.pos)
    (hnt : st.nodeToken (locateFrontierNode T' k hr.pos anchor st) = some τ)
    (hft : st.tokenOf τ = some rec) :
    processHandle d k T' h anchor st =
      (let hs' := if h ∈ rec.handles then rec.handles else h :: rec.handles
       let rep' := match rec.repHandle with | none => some h | some r => some r
       let rec' := { rec with handles := hs', repHandle := rep' }
       ({ st with
          handleOf := Function.update st.handleOf h (some { hr with token := some τ })
          tokenOf := Function.update st.tokenOf τ (some rec') }, some τ, 1)) := by
  simp only [processHandle, hfh, hact, ↓reduceIte, hnt, hft]

/-- `processHandle` creating a fresh frontier token for an active handle. -/
theorem processHandle_of_active_none {α : Type} [DecidableEq α] {d k h : ℕ} {T' : List α}
    {hr : HandleRec} {anchor : Option ℕ} {st : TokenState α}
    (hfh : st.handleOf h = some hr) (hact : IsActiveKmerPos d k T' hr.pos)
    (hnt : st.nodeToken (locateFrontierNode T' k hr.pos anchor st) = none) :
    processHandle d k T' h anchor st =
      (let w := locateFrontierNode T' k hr.pos anchor st
       let τ := st.nextTokenId
       let newRec : TokenRec α :=
         { frontierKmer := w, repHandle := some h, handles := [h], occQueue := [] }
       ({ st with
          handleOf := Function.update st.handleOf h (some { hr with token := some τ })
          tokenOf := Function.update st.tokenOf τ (some newRec)
          nodeToken := Function.update st.nodeToken w (some τ)
          nextTokenId := τ + 1 }, some τ, 1)) := by
  simp only [processHandle, hfh, hact, ↓reduceIte, hnt]

/-- `processHandle` marking an inactive handle detached (`token := none`). -/
theorem processHandle_of_not_active {α : Type} [DecidableEq α] {d k h : ℕ} {T' : List α}
    {hr : HandleRec} {anchor : Option ℕ} {st : TokenState α}
    (hfh : st.handleOf h = some hr) (hact : ¬ IsActiveKmerPos d k T' hr.pos) :
    processHandle d k T' h anchor st =
      ({ st with handleOf := Function.update st.handleOf h (some { hr with token := none }) },
        none, 1) := by
  simp only [processHandle, hfh, hact, ↓reduceIte]

/-- `processHandle` preserves live handle positions. -/
theorem processHandle_handlePos {α : Type} [DecidableEq α] (d k : ℕ) (T' : List α)
    (h : ℕ) (anchor : Option ℕ) (st : TokenState α) (x : ℕ) :
    ((processHandle d k T' h anchor st).1.handleOf x).map HandleRec.pos =
      (st.handleOf x).map HandleRec.pos := by
  unfold processHandle
  cases hfh : st.handleOf h with
  | none => rfl
  | some hr =>
    dsimp only
    have hupd : ∀ t', (Function.update st.handleOf h (some { hr with token := t' }) x).map
        HandleRec.pos = (st.handleOf x).map HandleRec.pos := fun t' => by
      by_cases hxh : x = h
      · subst x; rw [Function.update_self, hfh]; rfl
      · rw [Function.update_of_ne hxh]
    split_ifs
    · cases st.nodeToken (locateFrontierNode T' k hr.pos anchor st) with
      | none => exact hupd _
      | some τ =>
        dsimp only
        cases st.tokenOf τ with
        | none => rfl
        | some rec => exact hupd _
    · exact hupd none

/-- **Algorithm 3 — `OnNewLeaf(ℓ, z)` (`main.tex:783-786`)**:
registers fresh leaf handle `h` at `pos` and calls `processHandle`. -/
@[expose] def onNewLeaf {α : Type} [DecidableEq α] (d k : ℕ) (T' : List α) (h pos : ℕ)
    (anchor : Option ℕ) (st : TokenState α) : TokenState α × ℕ :=
  let st₁ := { st with handleOf := Function.update st.handleOf h (some ⟨pos, none⟩) }
  let (st₂, _, w) := processHandle d k T' h anchor st₁
  (st₂, w + 1)

/-- **Algorithm 3 — `OnDeleteLeaf(ℓ, R)` (`main.tex:788-792`)**:
detaches handle `h` from its token and deletes `h` from the live handle map. -/
@[expose] def onDeleteLeaf {α : Type} (h : ℕ) (st : TokenState α) : TokenState α × ℕ :=
  let (st₁, w) := detachHandle h st
  ({ st₁ with handleOf := Function.update st₁.handleOf h none }, w + 1)

/-- **Algorithm 3 — `OnRetargetLeaf(ℓ, z, R)` (`main.tex:794-799`)**:
detaches handle `h` from its old token, updates its suffix position metadata to `newPos` while
keeping the same handle ID / OM position, and runs `processHandle`. -/
@[expose] def onRetargetLeaf {α : Type} [DecidableEq α] (d k : ℕ) (T' : List α) (h newPos : ℕ)
    (anchor : Option ℕ) (st : TokenState α) : TokenState α × ℕ :=
  let (st₁, w₁) := detachHandle h st
  let st₂ := { st₁ with handleOf := Function.update st₁.handleOf h (some ⟨newPos, none⟩) }
  let (st₃, _, w₂) := processHandle d k T' h anchor st₂
  (st₃, w₁ + w₂ + 1)

/-- Dispatch a single `LeafEvent` (Algorithm 2 L765–773). -/
@[expose] def applyLeafEvent {α : Type} [DecidableEq α] (d k : ℕ) (T' : List α)
    (ev : LeafEvent) (st : TokenState α) : TokenState α × ℕ :=
  match ev with
  | .delete h => onDeleteLeaf h st
  | .retarget h newPos anchor => onRetargetLeaf d k T' h newPos anchor st
  | .insert h pos anchor => onNewLeaf d k T' h pos anchor st

/-- Apply a batch of leaf events in sequence, accumulating step work. -/
@[expose] def applyLeafEvents {α : Type} [DecidableEq α] (d k : ℕ) (T' : List α) :
    List LeafEvent → TokenState α → TokenState α × ℕ
  | [], st => (st, 0)
  | ev :: rest, st =>
    let (st₁, w₁) := applyLeafEvent d k T' ev st
    let (st₂, w₂) := applyLeafEvents d k T' rest st₁
    (st₂, w₁ + w₂)

/-- `applyLeafEvent` on `.delete` dispatches to `detachHandle` followed by handle removal. -/
theorem applyLeafEvent_delete {α : Type} [DecidableEq α] (d k : ℕ) (T' : List α) (h : ℕ)
    (st : TokenState α) :
    applyLeafEvent d k T' (.delete h) st =
      let r := detachHandle h st
      ({ r.1 with handleOf := Function.update r.1.handleOf h none }, r.2 + 1) := by
  rfl

/-- `applyLeafEvent` on `.insert` registers handle `h` at `pos` and runs `processHandle`. -/
theorem applyLeafEvent_insert {α : Type} [DecidableEq α] (d k : ℕ) (T' : List α) (h pos : ℕ)
    (anchor : Option ℕ) (st : TokenState α) :
    applyLeafEvent d k T' (.insert h pos anchor) st =
      let st₁ := { st with handleOf := Function.update st.handleOf h (some ⟨pos, none⟩) }
      let r := processHandle d k T' h anchor st₁
      (r.1, r.2.2 + 1) := by
  rfl

/-- `applyLeafEvent` on `.retarget` detaches `h`, updates its position, and runs `processHandle`. -/
theorem applyLeafEvent_retarget {α : Type} [DecidableEq α] (d k : ℕ) (T' : List α) (h newPos : ℕ)
    (anchor : Option ℕ) (st : TokenState α) :
    applyLeafEvent d k T' (.retarget h newPos anchor) st =
      let r₁ := detachHandle h st
      let st₂ := { r₁.1 with handleOf := Function.update r₁.1.handleOf h (some ⟨newPos, none⟩) }
      let r₂ := processHandle d k T' h anchor st₂
      (r₂.1, r₁.2 + r₂.2.2 + 1) := by
  rfl

/-- Applying an empty leaf-event list leaves state unchanged with zero work. -/
@[simp] theorem applyLeafEvents_nil {α : Type} [DecidableEq α] (d k : ℕ) (T' : List α)
    (st : TokenState α) : applyLeafEvents d k T' [] st = (st, 0) := by
  rfl

/-- Cons step equation for `applyLeafEvents`. -/
theorem applyLeafEvents_cons {α : Type} [DecidableEq α] (d k : ℕ) (T' : List α)
    (ev : LeafEvent) (rest : List LeafEvent) (st : TokenState α) :
    applyLeafEvents d k T' (ev :: rest) st =
      let r₁ := applyLeafEvent d k T' ev st
      let r₂ := applyLeafEvents d k T' rest r₁.1
      (r₂.1, r₁.2 + r₂.2) := by
  rfl

/-! ## Algorithm 4 (`alg:token-repair`): Token deletion and representative repair -/

/-- Clear the token pointer on every handle in `hs` (Algorithm 4 L849). -/
@[expose] def clearHandleTokens : List ℕ → (ℕ → Option HandleRec) → (ℕ → Option HandleRec)
  | [], f => f
  | h :: hs, f =>
    let f' := match f h with
      | some hr => Function.update f h (some { hr with token := none })
      | none => f
    clearHandleTokens hs f'

/-- `clearHandleTokens` preserves `none` entries. -/
theorem clearHandleTokens_none (hs : List ℕ) (f : ℕ → Option HandleRec) (x : ℕ)
    (hx : f x = none) : clearHandleTokens hs f x = none := by
  induction hs generalizing f with
  | nil => exact hx
  | cons h hs ih =>
    simp only [clearHandleTokens]
    apply ih
    cases hfh : f h with
    | none => exact hx
    | some hr =>
      dsimp only
      by_cases hxh : x = h
      · subst hxh; rw [hx] at hfh; cases hfh
      · rw [Function.update_of_ne hxh]; exact hx

/-- `clearHandleTokens` does not modify handles outside `hs`. -/
theorem clearHandleTokens_not_mem (hs : List ℕ) (f : ℕ → Option HandleRec) (x : ℕ)
    (hx : x ∉ hs) : clearHandleTokens hs f x = f x := by
  induction hs generalizing f with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.mem_cons, not_or] at hx
    simp only [clearHandleTokens]
    rw [ih _ hx.2]
    cases f h with
    | none => rfl
    | some hr => exact Function.update_of_ne hx.1 _ f

/-- `clearHandleTokens` clears the `token` field of every live handle in `hs`. -/
theorem clearHandleTokens_mem (hs : List ℕ) (f : ℕ → Option HandleRec) (x : ℕ)
    (hr : HandleRec) (hfx : f x = some hr) (hx : x ∈ hs) :
    clearHandleTokens hs f x = some { hr with token := none } := by
  induction hs generalizing f hr with
  | nil => simp at hx
  | cons h hs ih =>
    simp only [clearHandleTokens]
    rcases List.mem_cons.mp hx with rfl | hxt
    · rw [hfx]
      dsimp only
      by_cases hx2 : x ∈ hs
      · exact ih _ { hr with token := none } (Function.update_self _ _ _) hx2
      · rw [clearHandleTokens_not_mem hs _ x hx2, Function.update_self]
    · cases hfh : f h with
      | none => exact ih f hr hfx hxt
      | some hrh =>
        dsimp only
        by_cases hxh : x = h
        · subst hxh
          rw [hfx] at hfh
          cases Option.some.inj hfh
          exact ih _ { hr with token := none } (Function.update_self _ _ _) hxt
        · exact ih _ hr (by rw [Function.update_of_ne hxh]; exact hfx) hxt

/-- `clearHandleTokens` preserves handle liveness and stream positions. -/
theorem clearHandleTokens_pos (hs : List ℕ) (f : ℕ → Option HandleRec) (x : ℕ) :
    (clearHandleTokens hs f x).map HandleRec.pos = (f x).map HandleRec.pos := by
  cases hfx : f x with
  | none => rw [clearHandleTokens_none hs f x hfx]
  | some hr =>
    by_cases hx : x ∈ hs
    · rw [clearHandleTokens_mem hs f x hr hfx hx]; rfl
    · rw [clearHandleTokens_not_mem hs f x hx, hfx]

/-- **Algorithm 4 — `DeleteToken(τ)` (`main.tex:847-851`)**:
clears the frontier record at `rec.frontierKmer`, clears token pointers on all handles in `H(τ)`
(taking `1 + |H(τ)|` work, paid for by `Δ(totalHandles) = -|H(τ)|`), and removes `τ`. -/
@[expose] def deleteToken {α : Type} [DecidableEq α] (τ : ℕ) (st : TokenState α) :
    TokenState α × ℕ :=
  match st.tokenOf τ with
  | none => (st, 1)
  | some rec =>
    let st' := { st with
      handleOf := clearHandleTokens rec.handles st.handleOf
      nodeToken := Function.update st.nodeToken rec.frontierKmer none
      tokenOf := Function.update st.tokenOf τ none }
    (st', 1 + rec.handles.length)

/-- Exact state and work produced by `deleteToken` on an active token `τ`. -/
theorem deleteToken_of_some {α : Type} [DecidableEq α] {τ : ℕ} {rec : TokenRec α}
    {st : TokenState α} (hft : st.tokenOf τ = some rec) :
    deleteToken τ st =
      ({ st with
          handleOf := clearHandleTokens rec.handles st.handleOf
          nodeToken := Function.update st.nodeToken rec.frontierKmer none
          tokenOf := Function.update st.tokenOf τ none }, 1 + rec.handles.length) := by
  simp only [deleteToken, hft]

/-- After `deleteToken τ st`, token `τ` is removed from `tokenOf`. -/
@[simp] theorem deleteToken_tokenOf_self {α : Type} [DecidableEq α] (τ : ℕ) (st : TokenState α) :
    (deleteToken τ st).1.tokenOf τ = none := by
  unfold deleteToken
  cases hft : st.tokenOf τ with
  | none => exact hft
  | some rec => exact Function.update_self _ _ _

/-- `deleteToken` preserves live handle positions. -/
theorem deleteToken_handlePos {α : Type} [DecidableEq α] (τ : ℕ) (st : TokenState α) (x : ℕ) :
    ((deleteToken τ st).1.handleOf x).map HandleRec.pos = (st.handleOf x).map HandleRec.pos := by
  unfold deleteToken
  cases st.tokenOf τ with
  | none => rfl
  | some rec => exact clearHandleTokens_pos rec.handles st.handleOf x

/-- Loop body of Algorithm 4 `RepairRepresentatives(R)` (`main.tex:853-865`).
`frontierLeafPtr w` returns the live leaf-order handle stored in the frontier node `w`'s active
descendant leaf pointer (`main.tex:861`). -/
@[expose] def repairListLoop {α : Type} [DecidableEq α] (frontierLeafPtr : List α → ℕ) :
    List ℕ → TokenState α → TokenState α × ℕ
  | [], st => (st, 0)
  | τ :: rest, st =>
    let (st₁, w₁) :=
      match st.tokenOf τ with
      | some rec =>
        if rec.repHandle = none then
          if rec.occQueue = [] then
            deleteToken τ st
          else
            match rec.handles with
            | h :: _ =>
              let rec' := { rec with repHandle := some h }
              ({ st with tokenOf := Function.update st.tokenOf τ (some rec') }, 1)
            | [] =>
              let h := frontierLeafPtr rec.frontierKmer
              match st.handleOf h with
              | some hr =>
                let rec' := { rec with handles := [h], repHandle := some h }
                ({ st with
                    handleOf := Function.update st.handleOf h (some { hr with token := some τ })
                    tokenOf := Function.update st.tokenOf τ (some rec') }, 1)
              | none => (st, 1)
        else
          (st, 1)
      | none => (st, 1)
    let (st₂, w₂) := repairListLoop frontierLeafPtr rest st₁
    (st₂, w₁ + w₂)

/-- Base case for `repairListLoop` on an empty repair list. -/
@[simp] theorem repairListLoop_nil {α : Type} [DecidableEq α] (flp : List α → ℕ)
    (st : TokenState α) : repairListLoop flp [] st = (st, 0) := by
  rfl

/-- Cons step equation for `repairListLoop`. -/
theorem repairListLoop_cons {α : Type} [DecidableEq α] (flp : List α → ℕ) (τ : ℕ)
    (rest : List ℕ) (st : TokenState α) :
    repairListLoop flp (τ :: rest) st =
      let r₁ :=
        match st.tokenOf τ with
        | some rec =>
          if rec.repHandle = none then
            if rec.occQueue = [] then deleteToken τ st
            else
              match rec.handles with
              | h :: _ =>
                ({ st with
                    tokenOf := Function.update st.tokenOf τ
                      (some { rec with repHandle := some h }) }, 1)
              | [] =>
                let h := flp rec.frontierKmer
                match st.handleOf h with
                | some hr =>
                  ({ st with
                      handleOf := Function.update st.handleOf h (some { hr with token := some τ })
                      tokenOf := Function.update st.tokenOf τ
                        (some { rec with handles := [h], repHandle := some h }) }, 1)
                | none => (st, 1)
          else (st, 1)
        | none => (st, 1)
      let r₂ := repairListLoop flp rest r₁.1
      (r₂.1, r₁.2 + r₂.2) := by
  rfl

/-- `repairListLoop` preserves live handle positions. -/
theorem repairListLoop_handlePos {α : Type} [DecidableEq α] (flp : List α → ℕ) :
    ∀ (pend : List ℕ) (st : TokenState α) (x : ℕ),
      ((repairListLoop flp pend st).1.handleOf x).map HandleRec.pos =
        (st.handleOf x).map HandleRec.pos
  | [], _, _ => rfl
  | τ :: rest, st, x => by
    unfold repairListLoop
    dsimp only
    rw [repairListLoop_handlePos flp rest]
    cases st.tokenOf τ with
    | none => rfl
    | some rec =>
      dsimp only
      split_ifs
      · exact deleteToken_handlePos τ st x
      · cases rec.handles with
        | cons h hs => rfl
        | nil =>
          dsimp only
          cases hfh : st.handleOf (flp rec.frontierKmer) with
          | none => rfl
          | some hr =>
            dsimp only
            by_cases hxh : x = flp rec.frontierKmer
            · subst x; rw [Function.update_self, hfh]; rfl
            · rw [Function.update_of_ne hxh]
      · rfl

/-- **Algorithm 4 — `RepairRepresentatives(R)` (`main.tex:853-865`)**:
processes every token in `st.repairList`, deleting empty tokens or restoring `repHandle`, and
clears `repairList`. -/
@[expose] def repairRepresentatives {α : Type} [DecidableEq α] (frontierLeafPtr : List α → ℕ)
    (st : TokenState α) : TokenState α × ℕ :=
  let (st', w) := repairListLoop frontierLeafPtr st.repairList st
  ({ st' with repairList := [] }, w)

/-- `repairRepresentatives` preserves live handle positions. -/
theorem repairRepresentatives_handlePos {α : Type} [DecidableEq α] (flp : List α → ℕ)
    (st : TokenState α) (x : ℕ) :
    ((repairRepresentatives flp st).1.handleOf x).map HandleRec.pos =
      (st.handleOf x).map HandleRec.pos :=
  repairListLoop_handlePos flp st.repairList st x

/-! ## Algorithm 5 (`alg:token-deque`) & Algorithm 2 (`alg:minimizer`) token-layer steps -/

/-- **Algorithm 5 — `GetToken(p)` (`main.tex:873-890`)**:
returns `none` if `p` is not an active `k`-mer position; otherwise folds implicit suffixes via
Lemma 2 (`repMap`), looks up the active leaf handle `h` via `leafHandleAt`, returns `h`'s
attached token if present, and otherwise activates `h` via `processHandle d k T' h none`
(creating a new frontier token when a short leaf reaches length `k`, Lemma 5). -/
@[expose] def getToken {α : Type} [DecidableEq α] (d k : ℕ) (T' : List α)
    (activeLeafL : ℕ) (leafHandleAt : ℕ → ℕ) (p : ℕ) (st : TokenState α) :
    TokenState α × Option ℕ × ℕ :=
  if IsActiveKmerPos d k T' p then
    let w₀ := winStart d T'
    let S' := currentWindow d T'
    let a := firstImplicit S'
    let r := repMap a activeLeafL (p - w₀)
    let h := leafHandleAt (w₀ + r)
    match st.handleOf h with
    | some hr =>
      match hr.token with
      | some τ => (st, some τ, 1)
      | none =>
        let (st', opt, w) := processHandle d k T' h none st
        (st', opt, w + 1)
    | none => (st, none, 1)
  else
    (st, none, 1)

/-- **Algorithm 5 — `InsertOccurrence(p, τ)` (`main.tex:892-894`)**:
appends `p` to `occQueue(τ)` and records `occToken p := some τ`. -/
@[expose] def insertOccurrence {α : Type} (p τ : ℕ) (st : TokenState α) : TokenState α × ℕ :=
  match st.tokenOf τ with
  | none => (st, 1)
  | some rec =>
    let rec' := { rec with occQueue := rec.occQueue ++ [p] }
    ({ st with
        tokenOf := Function.update st.tokenOf τ (some rec')
        occToken := Function.update st.occToken p (some τ) }, 1)

/-- **Algorithm 5 — `DeleteOccurrence(q)` (`main.tex:901-907`)**:
removes expired occurrence `q` from its token's occurrence queue, clears `occToken q`, and calls
`DeleteToken` if the occurrence queue becomes empty. -/
@[expose] def deleteOccurrence {α : Type} [DecidableEq α] (q : ℕ) (st : TokenState α) :
    TokenState α × ℕ :=
  match st.occToken q with
  | none => (st, 1)
  | some τ =>
    let st₁ := { st with occToken := Function.update st.occToken q none }
    match st₁.tokenOf τ with
    | none => (st₁, 1)
    | some rec =>
      let q' := rec.occQueue.erase q
      if q' = [] then
        let (st₂, w) := deleteToken τ st₁
        (st₂, w + 1)
      else
        let rec' := { rec with occQueue := q' }
        ({ st₁ with tokenOf := Function.update st₁.tokenOf τ (some rec') }, 1)

/-- **Algorithm 2 — Token-lifecycle shift step (`alg:minimizer`, `main.tex:740-755`)**:
executes all token-lifecycle phases for appending `c` to stream `T` (forming `T' = T ++ [c]`):
1. Apply BP-linked leaf events (`UpdateBPLinkedTree` / Algorithm 3).
2. Delete the expired occurrence `q = winStart d T` if one expired (`DeleteOccurrence`).
3. Repair cleared representatives and delete orphaned tokens (`RepairRepresentatives`).
4. Obtain/create the token for the newly valid `k`-mer position `p = T'.length - k` (`GetToken`)
   and insert its occurrence (`InsertOccurrence`). -/
@[expose] def tokenShiftStep {α : Type} [DecidableEq α] (d k : ℕ) (T : List α) (c : α)
    (events : List LeafEvent) (activeLeafL : ℕ) (leafHandleAt : ℕ → ℕ)
    (frontierLeafPtr : List α → ℕ) (st : TokenState α) : TokenState α × ℕ :=
  let T' := T ++ [c]
  let (st₁, w₁) := applyLeafEvents d k T' events st
  let (st₂, w₂) :=
    if winStart d T < winStart d T' ∧ IsActiveKmerPos d k T (winStart d T) then
      deleteOccurrence (winStart d T) st₁
    else
      (st₁, 0)
  let (st₃, w₃) := repairRepresentatives frontierLeafPtr st₂
  let p := T'.length - k
  let (st₄, w₄) :=
    if IsActiveKmerPos d k T' p then
      let (st₃', opt, w_get) := getToken d k T' activeLeafL leafHandleAt p st₃
      match opt with
      | some τ =>
        let (st₄', w_ins) := insertOccurrence p τ st₃'
        (st₄', w_get + w_ins)
      | none => (st₃', w_get)
    else
      (st₃, 0)
  (st₄, w₁ + w₂ + w₃ + w₄)

/-- `getToken` returns an already-attached handle's token in one step. -/
theorem getToken_of_attached {α : Type} [DecidableEq α] {d k activeLeafL p τ : ℕ} {T' : List α}
    {leafHandleAt : ℕ → ℕ} {hr : HandleRec} {st : TokenState α}
    (hact : IsActiveKmerPos d k T' p)
    (hfh : st.handleOf (leafHandleAt (winStart d T' +
        repMap (firstImplicit (currentWindow d T')) activeLeafL (p - winStart d T'))) = some hr)
    (htok : hr.token = some τ) :
    getToken d k T' activeLeafL leafHandleAt p st = (st, some τ, 1) := by
  simp only [getToken, hact, ↓reduceIte, hfh, htok]

/-- `getToken` activates a detached handle via `processHandle`. -/
theorem getToken_of_detached {α : Type} [DecidableEq α] {d k activeLeafL p : ℕ} {T' : List α}
    {leafHandleAt : ℕ → ℕ} {hr : HandleRec} {st : TokenState α}
    (hact : IsActiveKmerPos d k T' p)
    (hfh : st.handleOf (leafHandleAt (winStart d T' +
        repMap (firstImplicit (currentWindow d T')) activeLeafL (p - winStart d T'))) = some hr)
    (htok : hr.token = none) :
    getToken d k T' activeLeafL leafHandleAt p st =
      let h := leafHandleAt (winStart d T' +
        repMap (firstImplicit (currentWindow d T')) activeLeafL (p - winStart d T'))
      let r := processHandle d k T' h none st
      (r.1, r.2.1, r.2.2 + 1) := by
  simp only [getToken, hact, ↓reduceIte, hfh, htok]

/-- `getToken` preserves live handle positions. -/
theorem getToken_handlePos {α : Type} [DecidableEq α] (d k : ℕ) (T' : List α)
    (activeLeafL : ℕ) (leafHandleAt : ℕ → ℕ) (p : ℕ) (st : TokenState α) (x : ℕ) :
    ((getToken d k T' activeLeafL leafHandleAt p st).1.handleOf x).map HandleRec.pos =
      (st.handleOf x).map HandleRec.pos := by
  unfold getToken
  split_ifs
  · dsimp only
    cases st.handleOf (leafHandleAt (winStart d T' +
        repMap (firstImplicit (currentWindow d T')) activeLeafL (p - winStart d T'))) with
    | none => rfl
    | some hr =>
      dsimp only
      cases hr.token with
      | some _ => rfl
      | none => exact processHandle_handlePos d k T' _ none st x
  · rfl

/-- Exact state and work produced by `insertOccurrence` on an active token `τ`. -/
theorem insertOccurrence_of_some {α : Type} {p τ : ℕ} {rec : TokenRec α} {st : TokenState α}
    (hft : st.tokenOf τ = some rec) :
    insertOccurrence p τ st =
      ({ st with
          tokenOf := Function.update st.tokenOf τ (some { rec with occQueue :=
            rec.occQueue ++ [p] })
          occToken := Function.update st.occToken p (some τ) }, 1) := by
  simp only [insertOccurrence, hft]

/-- `insertOccurrence` preserves live handle positions. -/
theorem insertOccurrence_handlePos {α : Type} (p τ : ℕ) (st : TokenState α) (x : ℕ) :
    ((insertOccurrence p τ st).1.handleOf x).map HandleRec.pos =
      (st.handleOf x).map HandleRec.pos := by
  unfold insertOccurrence; cases st.tokenOf τ <;> rfl

/-- Exact branch behavior of `deleteOccurrence` on an active occurrence `q` with token `τ`. -/
theorem deleteOccurrence_of_some {α : Type} [DecidableEq α] {q τ : ℕ} {rec : TokenRec α}
    {st : TokenState α} (hoq : st.occToken q = some τ) (hft : st.tokenOf τ = some rec) :
    deleteOccurrence q st =
      let st₁ := { st with occToken := Function.update st.occToken q none }
      let q' := rec.occQueue.erase q
      if q' = [] then
        let r := deleteToken τ st₁
        (r.1, r.2 + 1)
      else
        ({ st₁ with tokenOf := Function.update st₁.tokenOf τ (some { rec with occQueue := q' }) },
          1) := by
  simp only [deleteOccurrence, hoq, hft]

/-- `deleteOccurrence` preserves live handle positions. -/
theorem deleteOccurrence_handlePos {α : Type} [DecidableEq α] (q : ℕ) (st : TokenState α) (x : ℕ) :
    ((deleteOccurrence q st).1.handleOf x).map HandleRec.pos =
      (st.handleOf x).map HandleRec.pos := by
  unfold deleteOccurrence
  cases st.occToken q with
  | none => rfl
  | some τ =>
    dsimp only
    cases st.tokenOf τ with
    | none => rfl
    | some rec =>
      dsimp only
      split_ifs
      · exact deleteToken_handlePos τ _ x
      · rfl

/-- Four-phase decomposition of `tokenShiftStep` (Algorithms 2–5). -/
theorem tokenShiftStep_decompose {α : Type} [DecidableEq α] (d k : ℕ) (T : List α) (c : α)
    (events : List LeafEvent) (activeLeafL : ℕ) (leafHandleAt : ℕ → ℕ)
    (frontierLeafPtr : List α → ℕ) (st : TokenState α) :
    tokenShiftStep d k T c events activeLeafL leafHandleAt frontierLeafPtr st =
      let T' := T ++ [c]
      let r₁ := applyLeafEvents d k T' events st
      let r₂ :=
        if winStart d T < winStart d T' ∧ IsActiveKmerPos d k T (winStart d T) then
          deleteOccurrence (winStart d T) r₁.1
        else (r₁.1, 0)
      let r₃ := repairRepresentatives frontierLeafPtr r₂.1
      let p := T'.length - k
      let r₄ :=
        if IsActiveKmerPos d k T' p then
          let rg := getToken d k T' activeLeafL leafHandleAt p r₃.1
          match rg.2.1 with
          | some τ =>
            let ri := insertOccurrence p τ rg.1
            (ri.1, rg.2.2 + ri.2)
          | none => (rg.1, rg.2.2)
        else (r₃.1, 0)
      (r₄.1, r₁.2 + r₂.2 + r₃.2 + r₄.2) := by
  rfl

/-! ## Amortized work accounting (`totalHandles` potential) -/

/-- Amortized handle-potential bound for `detachHandle`. -/
theorem detachHandle_work {α : Type} (h : ℕ) (st : TokenState α)
    (hfresh : ∀ τ rec, st.tokenOf τ = some rec → τ < st.nextTokenId)
    (hmem : ∀ hr τ rec, st.handleOf h = some hr → hr.token = some τ →
      st.tokenOf τ = some rec → h ∈ rec.handles) :
    let r := detachHandle h st
    r.2 + totalHandles r.1 ≤ totalHandles st + 1 ∧
      r.1.repairList.length ≤ st.repairList.length + 1 ∧
      r.1.nextTokenId = st.nextTokenId := by
  dsimp only [detachHandle]
  cases hfh : st.handleOf h with
  | none => dsimp only; exact ⟨by omega, Nat.le_succ _, rfl⟩
  | some hr =>
    dsimp only
    cases htok : hr.token with
    | none => dsimp only; exact ⟨by omega, Nat.le_succ _, rfl⟩
    | some τ =>
      dsimp only
      cases hft : st.tokenOf τ with
      | none =>
        dsimp only
        exact ⟨by unfold totalHandles; dsimp only; omega, Nat.le_succ _, rfl⟩
      | some rec =>
        dsimp only
        have hτ : τ < st.nextTokenId := hfresh τ rec hft
        have hh : h ∈ rec.handles := hmem hr τ rec hfh htok hft
        have herase : (rec.handles.erase h).length + 1 = rec.handles.length := by
          have hpos : 0 < rec.handles.length := List.length_pos_of_mem hh
          have := List.length_erase_of_mem hh
          omega
        have hupdate : ∀ (rec' : TokenRec α), rec'.handles = rec.handles.erase h →
            totalHandles { st with
              handleOf := Function.update st.handleOf h (some { hr with token := none })
              tokenOf := Function.update st.tokenOf τ (some rec') } + 1 = totalHandles st := by
          intro rec' hhs
          have hsum := totalHandles_update_token (st := st)
            (st' := { st with
              handleOf := Function.update st.handleOf h (some { hr with token := none })
              tokenOf := Function.update st.tokenOf τ (some rec') })
            hft hτ rfl rfl
          simp only [Option.map_some, Option.getD_some, hhs] at hsum
          omega
        split_ifs with hrep
        · cases hhs : rec.handles.erase h with
          | nil =>
            dsimp only
            have hu := hupdate { rec with handles := [], repHandle := none } hhs.symm
            exact ⟨by
              have : totalHandles { st with
                handleOf := Function.update st.handleOf h (some { hr with token := none })
                tokenOf := Function.update st.tokenOf τ
                  (some { rec with handles := [], repHandle := none })
                repairList := τ :: st.repairList } =
                totalHandles { st with
                handleOf := Function.update st.handleOf h (some { hr with token := none })
                tokenOf := Function.update st.tokenOf τ
                  (some { rec with handles := [], repHandle := none }) } := rfl
              omega, by simp, rfl⟩
          | cons h' hs' =>
            dsimp only
            have hu := hupdate { rec with handles := h' :: hs', repHandle := some h' } hhs.symm
            exact ⟨by omega, Nat.le_succ _, rfl⟩
        · dsimp only
          have hu := hupdate { rec with handles := rec.handles.erase h } rfl
          exact ⟨by omega, Nat.le_succ _, rfl⟩

/-- Amortized handle-potential bound for `processHandle`. -/
theorem processHandle_work {α : Type} [DecidableEq α] (d k : ℕ) (T' : List α)
    (h : ℕ) (anchor : Option ℕ) (st : TokenState α)
    (hfresh : ∀ τ rec, st.tokenOf τ = some rec → τ < st.nextTokenId) :
    let r := processHandle d k T' h anchor st
    r.2.2 + totalHandles r.1 ≤ totalHandles st + 2 ∧
      r.1.repairList = st.repairList ∧
      st.nextTokenId ≤ r.1.nextTokenId := by
  dsimp only [processHandle]
  cases hfh : st.handleOf h with
  | none => dsimp only; exact ⟨by omega, rfl, le_rfl⟩
  | some hr =>
    dsimp only
    split_ifs with hact
    · cases hnt : st.nodeToken (locateFrontierNode T' k hr.pos anchor st) with
      | none =>
        dsimp only
        have hu : totalHandles { st with
            handleOf :=
              Function.update st.handleOf h (some { hr with token := some st.nextTokenId })
            tokenOf := Function.update st.tokenOf st.nextTokenId
              (some { frontierKmer := locateFrontierNode T' k hr.pos anchor st,
                      repHandle := some h, handles := [h], occQueue := [] })
            nodeToken := Function.update st.nodeToken (locateFrontierNode T' k hr.pos anchor st)
              (some st.nextTokenId)
            nextTokenId := st.nextTokenId + 1 } = totalHandles st + 1 := by
          unfold totalHandles
          dsimp only
          let f : ℕ → ℕ :=
            fun t => match st.tokenOf t with | some r => r.handles.length | none => 0
          have heq : (fun t => match Function.update st.tokenOf st.nextTokenId
              (some { frontierKmer := locateFrontierNode T' k hr.pos anchor st,
                      repHandle := some h, handles := [h], occQueue := [] }) t with
              | some r => r.handles.length | none => 0) =
              Function.update f st.nextTokenId 1 := by
            funext t
            by_cases ht : t = st.nextTokenId
            · subst ht; simp [f]
            · simp [f, Function.update_of_ne ht]
          rw [heq]
          exact sum_range_succ_update st.nextTokenId 1 f
        exact ⟨by omega, rfl, Nat.le_succ _⟩
      | some τ =>
        dsimp only
        cases hft : st.tokenOf τ with
        | none => dsimp only; exact ⟨by omega, rfl, le_rfl⟩
        | some rec =>
          dsimp only
          have hτ : τ < st.nextTokenId := hfresh τ rec hft
          let hs' := if h ∈ rec.handles then rec.handles else h :: rec.handles
          let rep' := match rec.repHandle with | none => some h | some r => some r
          have hlen_le : hs'.length ≤ rec.handles.length + 1 := by
            dsimp only [hs']; split_ifs <;> simp
          have hu : totalHandles { st with
              handleOf := Function.update st.handleOf h (some { hr with token := some τ })
              tokenOf := Function.update st.tokenOf τ
                (some { rec with handles := hs', repHandle := rep' }) } +
              rec.handles.length = totalHandles st + hs'.length :=
            totalHandles_update_token (st := st)
              (st' := { st with
                handleOf := Function.update st.handleOf h (some { hr with token := some τ })
                tokenOf := Function.update st.tokenOf τ
                  (some { rec with handles := hs', repHandle := rep' }) })
              hft hτ rfl rfl
          exact ⟨by dsimp only [hs', rep'] at hu hlen_le; omega, rfl, le_rfl⟩
    · exact ⟨by unfold totalHandles; dsimp only; omega, rfl, le_rfl⟩

/-- Amortized handle-potential bound for `deleteToken`: clearing `H(τ)` is paid by
`Δ(totalHandles) = -|H(τ)|`. -/
theorem deleteToken_work {α : Type} [DecidableEq α] (τ : ℕ) (st : TokenState α)
    (hfresh : ∀ t rec, st.tokenOf t = some rec → t < st.nextTokenId) :
    let r := deleteToken τ st
    r.2 + totalHandles r.1 = totalHandles st + 1 ∧
      r.1.repairList = st.repairList ∧
      r.1.nextTokenId = st.nextTokenId := by
  dsimp only [deleteToken]
  cases hft : st.tokenOf τ with
  | none => dsimp only; exact ⟨by omega, rfl, rfl⟩
  | some rec =>
    dsimp only
    have hτ : τ < st.nextTokenId := hfresh τ rec hft
    have hu := totalHandles_update_token (st := st)
      (st' := { st with
        handleOf := clearHandleTokens rec.handles st.handleOf
        nodeToken := Function.update st.nodeToken rec.frontierKmer none
        tokenOf := Function.update st.tokenOf τ none })
      hft hτ rfl rfl
    simp only [Option.map_none, Option.getD_none] at hu
    exact ⟨by omega, rfl, rfl⟩

/-! ## Steady-state and mid-shift invariants -/

/-- Full steady-state invariant of the frontier-token lifecycle layer for window capacity `d`,
substring length `k`, and stream `T` (`main.tex:506-565, 659-686`). -/
structure TokenInv {α : Type} [DecidableEq α] (d k : ℕ) (T : List α)
    (st : TokenState α) : Prop where
  /-- All active token IDs are strictly below `st.nextTokenId`. -/
  tok_fresh : ∀ τ rec, st.tokenOf τ = some rec → τ < st.nextTokenId
  /-- `nodeToken` is a bijection between active frontier strings and active token IDs. -/
  nodeToken_iff : ∀ w τ, st.nodeToken w = some τ ↔
    ∃ rec, st.tokenOf τ = some rec ∧ rec.frontierKmer = w
  /-- Every live handle lies at an active suffix leaf of `currentWindow d T`. -/
  handle_is_leaf : ∀ h hr, st.handleOf h = some hr →
    winStart d T ≤ hr.pos ∧ IsLeafRepresented (currentWindow d T) (hr.pos - winStart d T)
  /-- Every active suffix leaf of `currentWindow d T` has a live handle. -/
  leaf_has_handle : ∀ p, winStart d T ≤ p →
    IsLeafRepresented (currentWindow d T) (p - winStart d T) →
    ∃ h hr, st.handleOf h = some hr ∧ hr.pos = p
  /-- Distinct live handles sit at distinct stream positions. -/
  handle_pos_inj : ∀ h₁ h₂ hr₁ hr₂,
    st.handleOf h₁ = some hr₁ → st.handleOf h₂ = some hr₂ → hr₁.pos = hr₂.pos → h₁ = h₂
  /-- Handle-to-token consistency: an attached handle belongs to its token's `H(τ)` and matches
  the token's `k`-mer. -/
  handle_tok_sound : ∀ h hr τ, st.handleOf h = some hr → hr.token = some τ →
    ∃ rec, st.tokenOf τ = some rec ∧ h ∈ rec.handles ∧
      IsActiveKmerPos d k T hr.pos ∧ kmer T k hr.pos = rec.frontierKmer
  /-- Every live handle whose suffix has length `≥ k` (an active `k`-mer position) is attached. -/
  handle_attached_of_active : ∀ h hr, st.handleOf h = some hr →
    IsActiveKmerPos d k T hr.pos → hr.token.isSome
  /-- Token handle-set invariants: `H(τ)` is duplicate-free, every member points back to `τ`, and
  `repHandle(τ)` is a valid element of `H(τ)`. -/
  tok_handles_valid : ∀ τ rec, st.tokenOf τ = some rec →
    rec.handles.Nodup ∧
      (∀ h ∈ rec.handles, ∃ hr, st.handleOf h = some hr ∧ hr.token = some τ) ∧
      ∃ h, rec.repHandle = some h ∧ h ∈ rec.handles
  /-- Occurrence invariants: active `k`-mer positions are partitioned across active tokens'
  nonempty duplicate-free `occQueue`s, indexed by `occToken`. -/
  occ_of_active : ∀ p, IsActiveKmerPos d k T p →
    ∃ τ rec, st.occToken p = some τ ∧ st.tokenOf τ = some rec ∧
      p ∈ rec.occQueue ∧ rec.frontierKmer = kmer T k p
  /-- `occToken` is `none` outside active `k`-mer positions. -/
  occToken_none_of_inactive : ∀ p, ¬ IsActiveKmerPos d k T p → st.occToken p = none
  /-- Every active token has a nonempty duplicate-free `occQueue` of active positions. -/
  tok_occ_valid : ∀ τ rec, st.tokenOf τ = some rec →
    rec.occQueue.Nodup ∧ rec.occQueue ≠ [] ∧
      ∀ p ∈ rec.occQueue, IsActiveKmerPos d k T p ∧ st.occToken p = some τ ∧
        kmer T k p = rec.frontierKmer
  /-- Outside a shift, the pending repair list `R` is empty. -/
  repairList_empty : st.repairList = []

/-- The empty state `TokenState.empty` satisfies `TokenInv d k []`. -/
theorem tokenInv_empty {α : Type} [DecidableEq α] (d k : ℕ) :
    TokenInv d k ([] : List α) TokenState.empty where
  tok_fresh _ _ h := by simp [TokenState.empty] at h
  nodeToken_iff _ _ := by simp [TokenState.empty]
  handle_is_leaf _ _ h := by simp [TokenState.empty] at h
  leaf_has_handle _ _ hleaf := by
    have := hleaf.1
    simp [currentWindow_nil] at this
  handle_pos_inj _ _ _ _ h := by simp [TokenState.empty] at h
  handle_tok_sound _ _ _ h := by simp [TokenState.empty] at h
  handle_attached_of_active _ _ h := by simp [TokenState.empty] at h
  tok_handles_valid _ _ h := by simp [TokenState.empty] at h
  occ_of_active p hp := by
    have := hp.1; have := hp.2.2; simp at this; omega
  occToken_none_of_inactive _ _ := rfl
  tok_occ_valid _ _ h := by simp [TokenState.empty] at h
  repairList_empty := rfl

/-! ## Steady-state corollaries: Lemma 6 order comparison & `O(d)` space bounds -/

/-- Distinct active tokens have distinct frontier `k`-mers. -/
theorem TokenInv.frontierKmer_inj {α : Type} [DecidableEq α] {d k : ℕ} {T : List α}
    {st : TokenState α} (hinv : TokenInv d k T st)
    {τ₁ τ₂ : ℕ} {rec₁ rec₂ : TokenRec α}
    (h1 : st.tokenOf τ₁ = some rec₁) (h2 : st.tokenOf τ₂ = some rec₂)
    (heq : rec₁.frontierKmer = rec₂.frontierKmer) : τ₁ = τ₂ := by
  have hn1 : st.nodeToken rec₁.frontierKmer = some τ₁ :=
    (hinv.nodeToken_iff _ _).mpr ⟨rec₁, h1, rfl⟩
  have hn2 : st.nodeToken rec₁.frontierKmer = some τ₂ :=
    (hinv.nodeToken_iff _ _).mpr ⟨rec₂, h2, heq.symm⟩
  exact Option.some.inj (hn1.symm.trans hn2)

/-- Every active token's `repHandle` points to a live active suffix leaf in the same `k`-mer
class. -/
theorem TokenInv.repHandle_spec {α : Type} [DecidableEq α] {d k : ℕ} {T : List α}
    {st : TokenState α} (hinv : TokenInv d k T st)
    {τ : ℕ} {rec : TokenRec α} (hτ : st.tokenOf τ = some rec) :
    ∃ h hr, rec.repHandle = some h ∧ st.handleOf h = some hr ∧
      winStart d T ≤ hr.pos ∧
      IsLeafRepresented (currentWindow d T) (hr.pos - winStart d T) ∧
      IsActiveKmerPos d k T hr.pos ∧
      kmer T k hr.pos = rec.frontierKmer := by
  obtain ⟨_, hmem, h, hrep, hh⟩ := hinv.tok_handles_valid τ rec hτ
  obtain ⟨hr, hfh, hhtok⟩ := hmem h hh
  obtain ⟨hwin, hleaf⟩ := hinv.handle_is_leaf h hr hfh
  obtain ⟨rec', hτ', _, hact, hkmer⟩ := hinv.handle_tok_sound h hr τ hfh hhtok
  rw [hτ] at hτ'
  cases Option.some.inj hτ'
  exact ⟨h, hr, hrep, hfh, hwin, hleaf, hact, hkmer⟩

/-- **Token comparison via Lemma 6 (`lem:token-order`)**:
under `TokenInv d k T st`, if `omCmp` compares live handles according to the lexicographic order of
their real suffix leaves in `currentWindow d T`, then comparing any two active tokens via
`compareTokens` gives the exact lexicographic order of their `k`-mers! -/
theorem TokenInv.compareTokens_eq {α : Type} [LinearOrder α] {d k : ℕ} {T : List α}
    {st : TokenState α} (hinv : TokenInv d k T st)
    {omCmp : ℕ → ℕ → Ordering}
    (hom : ∀ h₁ h₂ hr₁ hr₂,
      st.handleOf h₁ = some hr₁ → st.handleOf h₂ = some hr₂ →
      omCmp h₁ h₂ = compareOfLessAndEq
        ((currentWindow d T).drop (hr₁.pos - winStart d T))
        ((currentWindow d T).drop (hr₂.pos - winStart d T)))
    {p q : ℕ} (hp : IsActiveKmerPos d k T p) (hq : IsActiveKmerPos d k T q)
    {τ₁ τ₂ : ℕ} (hτ₁ : st.occToken p = some τ₁) (hτ₂ : st.occToken q = some τ₂) :
    compareTokens (fun τ => (st.tokenOf τ).bind TokenRec.repHandle) omCmp τ₁ τ₂ =
      compareOfLessAndEq (kmer T k p) (kmer T k q) := by
  obtain ⟨τ₁', rec₁, h1o, h1t, _, h1k⟩ := hinv.occ_of_active p hp
  obtain ⟨τ₂', rec₂, h2o, h2t, _, h2k⟩ := hinv.occ_of_active q hq
  rw [hτ₁] at h1o; cases Option.some.inj h1o
  rw [hτ₂] at h2o; cases Option.some.inj h2o
  obtain ⟨h₁, hr₁, hrep₁, hfh₁, hwin₁, hleaf₁, hact₁, hk₁⟩ := hinv.repHandle_spec h1t
  obtain ⟨h₂, hr₂, hrep₂, hfh₂, hwin₂, hleaf₂, hact₂, hk₂⟩ := hinv.repHandle_spec h2t
  by_cases hteq : τ₁ = τ₂
  · subst hteq
    rw [h1t] at h2t; cases Option.some.inj h2t
    have hkeq : kmer T k p = kmer T k q := h1k.symm.trans h2k
    simp only [compareTokens_self, hkeq, compareOfLessAndEq, lt_irrefl, ↓reduceIte]
  · rw [compareTokens_of_ne _ _ hteq]
    simp only [h1t, h2t, Option.bind_some, hrep₁, hrep₂]
    have hkne_rec : rec₁.frontierKmer ≠ rec₂.frontierKmer := fun heq =>
      hteq (hinv.frontierKmer_inj h1t h2t heq)
    have hkne_h : kmer (currentWindow d T) k (hr₁.pos - winStart d T) ≠
        kmer (currentWindow d T) k (hr₂.pos - winStart d T) := by
      rw [kmer_currentWindow d k T hwin₁, kmer_currentWindow d k T hwin₂, hk₁, hk₂]
      exact hkne_rec
    obtain ⟨_, hv₁⟩ := (isActiveKmerPos_iff_valid d k T).mp hact₁
    obtain ⟨_, hv₂⟩ := (isActiveKmerPos_iff_valid d k T).mp hact₂
    rw [hom h₁ h₂ hr₁ hr₂ hfh₁ hfh₂,
      ← compare_kmer_eq_compare_suffix_of_ne hv₁ hv₂ hkne_h,
      kmer_currentWindow d k T hwin₁, kmer_currentWindow d k T hwin₂,
      hk₁, hk₂, h1k, h2k]

private theorem sum_length_le_of_nodup_range {l : List (List ℕ)} {w₀ n : ℕ}
    (hnodup : ∀ xs ∈ l, xs.Nodup)
    (hdisj : l.Pairwise fun xs ys => ∀ x, x ∈ xs → x ∉ ys)
    (hbound : ∀ xs ∈ l, ∀ x ∈ xs, w₀ ≤ x ∧ x < w₀ + n) :
    (l.map List.length).sum ≤ n := by
  have hflat_nodup : l.flatten.Nodup := by
    rw [List.nodup_flatten]
    exact ⟨hnodup, hdisj⟩
  have hsub : ∀ x ∈ l.flatten, x ∈ (List.range n).map (· + w₀) := by
    intro x hx
    obtain ⟨xs, hxs, hxxs⟩ := List.mem_flatten.mp hx
    obtain ⟨h1, h2⟩ := hbound xs hxs x hxxs
    exact List.mem_map.mpr ⟨x - w₀, List.mem_range.mpr (by omega), by omega⟩
  have hle := List.Subperm.length_le (List.subperm_of_subset hflat_nodup hsub)
  simpa only [List.length_flatten, List.length_map, List.length_range] using hle

/-- **Linear space `O(d)` (`lem:token-lifecycle`, `main.tex:661, 684`)**:
under `TokenInv d k T st`, the number of active tokens, total occurrence-queue entries, and total
attached handles are each at most `min T.length d ≤ d`. -/
theorem TokenInv.space_bounds {α : Type} [DecidableEq α] {d k : ℕ} {T : List α}
    {st : TokenState α} (hinv : TokenInv d k T st) :
    activeTokenCount st ≤ d ∧ totalOccs st ≤ d ∧ totalHandles st ≤ d := by
  have hwin_len : (currentWindow d T).length ≤ d := by
    rw [length_currentWindow]; exact Nat.min_le_right _ _
  have hwin_add : winStart d T + (currentWindow d T).length = T.length := by
    simp only [winStart_eq_sub, length_currentWindow]; omega
  -- 1. totalOccs st ≤ (currentWindow d T).length ≤ d
  have htotOcc : totalOccs st ≤ (currentWindow d T).length := by
    let lists := (List.range st.nextTokenId).map fun τ =>
      match st.tokenOf τ with | some rec => rec.occQueue | none => []
    have hsum : totalOccs st = (lists.map List.length).sum := by
      unfold totalOccs
      simp only [lists, List.map_map]
      congr 1
      apply List.map_congr_left
      intro τ _
      cases h : st.tokenOf τ <;> simp [h]
    rw [hsum]
    apply sum_length_le_of_nodup_range (w₀ := winStart d T)
    · intro xs hxs
      obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hxs
      cases hft : st.tokenOf τ with
      | none => exact List.nodup_nil
      | some rec => exact (hinv.tok_occ_valid τ rec hft).1
    · rw [List.pairwise_map]
      refine List.nodup_range.imp_of_mem fun {τ₁ τ₂} _ _ hne x hx₁ hx₂ => ?_
      cases h1 : st.tokenOf τ₁ with
      | none => simp [h1] at hx₁
      | some rec₁ =>
        cases h2 : st.tokenOf τ₂ with
        | none => simp [h2] at hx₂
        | some rec₂ =>
          simp only [h1] at hx₁
          simp only [h2] at hx₂
          have ho1 := ((hinv.tok_occ_valid τ₁ rec₁ h1).2.2 x hx₁).2.1
          have ho2 := ((hinv.tok_occ_valid τ₂ rec₂ h2).2.2 x hx₂).2.1
          exact hne (Option.some.inj (ho1.symm.trans ho2))
    · intro xs hxs x hx
      obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hxs
      cases hft : st.tokenOf τ with
      | none => simp [hft] at hx
      | some rec =>
        simp only [hft] at hx
        have hact := ((hinv.tok_occ_valid τ rec hft).2.2 x hx).1
        have := hact.1; have := hact.2.1; have := hact.2.2
        omega
  -- 2. activeTokenCount st ≤ totalOccs st ≤ d
  have hactTok : activeTokenCount st ≤ totalOccs st := by
    unfold activeTokenCount totalOccs
    have hle_map : ∀ l : List ℕ,
        (l.map fun τ => if (st.tokenOf τ).isSome then 1 else 0).sum ≤
        (l.map fun τ =>
          match st.tokenOf τ with | some rec => rec.occQueue.length | none => 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons τ rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : (if (st.tokenOf τ).isSome then 1 else 0) ≤
            match st.tokenOf τ with | some rec => rec.occQueue.length | none => 0 := by
          cases hft : st.tokenOf τ with
          | none => simp
          | some rec =>
            have hne := (hinv.tok_occ_valid τ rec hft).2.1
            have hpos : 0 < rec.occQueue.length := List.length_pos_of_ne_nil hne
            simp; omega
        omega
    exact hle_map (List.range st.nextTokenId)
  -- 3. totalHandles st ≤ (currentWindow d T).length ≤ d
  have htotH : totalHandles st ≤ (currentWindow d T).length := by
    let posOf : ℕ → ℕ := fun h => match st.handleOf h with | some hr => hr.pos | none => 0
    let lists := (List.range st.nextTokenId).map fun τ =>
      match st.tokenOf τ with | some rec => rec.handles.map posOf | none => []
    have hsum : totalHandles st = (lists.map List.length).sum := by
      unfold totalHandles
      simp only [lists, List.map_map]
      congr 1
      apply List.map_congr_left
      intro τ _
      cases h : st.tokenOf τ <;> simp [h]
    rw [hsum]
    apply sum_length_le_of_nodup_range (w₀ := winStart d T)
    · intro xs hxs
      obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hxs
      cases hft : st.tokenOf τ with
      | none => exact List.nodup_nil
      | some rec =>
        obtain ⟨hnod, hmem, _⟩ := hinv.tok_handles_valid τ rec hft
        exact List.Nodup.map_on (fun h₁ hh₁ h₂ hh₂ heq => by
          obtain ⟨hr₁, hf1, _⟩ := hmem h₁ hh₁
          obtain ⟨hr₂, hf2, _⟩ := hmem h₂ hh₂
          simp only [posOf, hf1, hf2] at heq
          exact hinv.handle_pos_inj h₁ h₂ hr₁ hr₂ hf1 hf2 heq) hnod
    · rw [List.pairwise_map]
      refine List.nodup_range.imp_of_mem fun {τ₁ τ₂} _ _ hne x hx₁ hx₂ => ?_
      cases h1 : st.tokenOf τ₁ with
      | none => simp [h1] at hx₁
      | some rec₁ =>
        cases h2 : st.tokenOf τ₂ with
        | none => simp [h2] at hx₂
        | some rec₂ =>
          simp only [h1] at hx₁
          simp only [h2] at hx₂
          obtain ⟨h₁, hh₁, hp1⟩ := List.mem_map.mp hx₁
          obtain ⟨h₂, hh₂, hp2⟩ := List.mem_map.mp hx₂
          obtain ⟨hr₁, hf1, ht1⟩ := (hinv.tok_handles_valid τ₁ rec₁ h1).2.1 h₁ hh₁
          obtain ⟨hr₂, hf2, ht2⟩ := (hinv.tok_handles_valid τ₂ rec₂ h2).2.1 h₂ hh₂
          simp only [posOf, hf1] at hp1
          simp only [posOf, hf2] at hp2
          have hh_eq := hinv.handle_pos_inj h₁ h₂ hr₁ hr₂ hf1 hf2 (hp1.trans hp2.symm)
          subst hh_eq
          rw [hf1] at hf2; cases Option.some.inj hf2
          rw [ht1] at ht2; exact hne (Option.some.inj ht2)
    · intro xs hxs x hx
      obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hxs
      cases hft : st.tokenOf τ with
      | none => simp [hft] at hx
      | some rec =>
        simp only [hft] at hx
        obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
        obtain ⟨hr, hfh, _⟩ := (hinv.tok_handles_valid τ rec hft).2.1 h hh
        obtain ⟨hwin, hleaf⟩ := hinv.handle_is_leaf h hr hfh
        simp only [posOf, hfh]
        have := hleaf.1
        omega
  exact ⟨by omega, by omega, by omega⟩

/-! ## Mid-shift invariant, valid leaf-event batches, and shift preservation -/

/-- Valid single leaf event relative to a mid-shift state `st` during `T → T' = T ++ [c]`. -/
@[expose] def ValidLeafEvent {α : Type} (d k : ℕ) (T : List α) (c : α)
    (st : TokenState α) : LeafEvent → Prop
  | .delete h => ∃ hr, st.handleOf h = some hr
  | .retarget h newPos anchor =>
    (∃ hr, st.handleOf h = some hr) ∧
    winStart d (T ++ [c]) ≤ newPos ∧
    IsLeafRepresented (currentWindow d (T ++ [c])) (newPos - winStart d (T ++ [c])) ∧
    (∀ h' hr', h' ≠ h → st.handleOf h' = some hr' → hr'.pos ≠ newPos) ∧
    (∀ h₀, anchor = some h₀ → h₀ ≠ h ∧ ∃ hr₀, st.handleOf h₀ = some hr₀ ∧
      IsActiveKmerPos d k (T ++ [c]) hr₀.pos ∧ IsActiveKmerPos d k (T ++ [c]) newPos ∧
      kmer (T ++ [c]) k hr₀.pos = kmer (T ++ [c]) k newPos ∧
      hr₀.pos ≠ (T ++ [c]).length - k)
  | .insert h pos anchor =>
    st.handleOf h = none ∧
    winStart d (T ++ [c]) ≤ pos ∧
    IsLeafRepresented (currentWindow d (T ++ [c])) (pos - winStart d (T ++ [c])) ∧
    (∀ h' hr', st.handleOf h' = some hr' → hr'.pos ≠ pos) ∧
    (∀ h₀, anchor = some h₀ → ∃ hr₀, st.handleOf h₀ = some hr₀ ∧
      IsActiveKmerPos d k (T ++ [c]) hr₀.pos ∧ IsActiveKmerPos d k (T ++ [c]) pos ∧
      kmer (T ++ [c]) k hr₀.pos = kmer (T ++ [c]) k pos ∧
      hr₀.pos ≠ (T ++ [c]).length - k)

/-- Step-by-step validity of a leaf-event sequence emitted during one shift. -/
@[expose] def ValidLeafEventSeq {α : Type} [DecidableEq α] (d k : ℕ) (T : List α) (c : α) :
    TokenState α → List LeafEvent → Prop
  | _, [] => True
  | st, ev :: rest =>
    ValidLeafEvent d k T c st ev ∧
      ValidLeafEventSeq d k T c (applyLeafEvent d k (T ++ [c]) ev st).1 rest

/-- Complete contract on the BP-linked suffix-tree shift outputs for `T → T' = T ++ [c]`:
the leaf-event sequence is step-valid, leaves live handles in exact bijection with active suffix
leaves of `currentWindow d T'`, supplies a valid active descendant leaf `activeLeafL`, a valid
`leafHandleAt` lookup, and a valid `frontierLeafPtr` oracle. -/
structure ValidShiftBatch {α : Type} [DecidableEq α] (d k : ℕ) (T : List α) (c : α)
    (st : TokenState α) (events : List LeafEvent) (activeLeafL : ℕ)
    (leafHandleAt : ℕ → ℕ) (frontierLeafPtr : List α → ℕ) : Prop where
  /-- Each leaf event in `events` satisfies `ValidLeafEvent` when applied in order. -/
  events_valid : ValidLeafEventSeq d k T c st events
  /-- After `events`, every live handle is an active suffix leaf of `currentWindow d T'`. -/
  post_handle_is_leaf : ∀ h hr,
    (applyLeafEvents d k (T ++ [c]) events st).1.handleOf h = some hr →
      winStart d (T ++ [c]) ≤ hr.pos ∧
      IsLeafRepresented (currentWindow d (T ++ [c])) (hr.pos - winStart d (T ++ [c]))
  /-- After `events`, every active suffix leaf of `currentWindow d T'` has a live handle. -/
  post_leaf_has_handle : ∀ p, winStart d (T ++ [c]) ≤ p →
    IsLeafRepresented (currentWindow d (T ++ [c])) (p - winStart d (T ++ [c])) →
    ∃ h hr, (applyLeafEvents d k (T ++ [c]) events st).1.handleOf h = some hr ∧ hr.pos = p
  /-- `activeLeafL` is a valid descendant leaf below `firstImplicit (currentWindow d T')`. -/
  activeLeafL_spec :
    firstImplicit (currentWindow d (T ++ [c])) < (currentWindow d (T ++ [c])).length →
      activeLeafL < firstImplicit (currentWindow d (T ++ [c])) ∧
      (currentWindow d (T ++ [c])).drop (firstImplicit (currentWindow d (T ++ [c]))) <+:
        (currentWindow d (T ++ [c])).drop activeLeafL
  /-- `leafHandleAt p` returns the live handle sitting at active suffix leaf `p`. -/
  leafHandleAt_spec : ∀ p, winStart d (T ++ [c]) ≤ p →
    IsLeafRepresented (currentWindow d (T ++ [c])) (p - winStart d (T ++ [c])) →
    ∃ hr, (applyLeafEvents d k (T ++ [c]) events st).1.handleOf (leafHandleAt p) = some hr ∧
      hr.pos = p
  /-- `frontierLeafPtr w` returns a live handle at an active leaf with `k`-mer `w` whenever `w`
  occurs as an active `k`-mer in `T'`. -/
  frontierLeafPtr_spec : ∀ w,
    (∃ p, IsActiveKmerPos d k (T ++ [c]) p ∧ kmer (T ++ [c]) k p = w) →
    ∃ hr, (applyLeafEvents d k (T ++ [c]) events st).1.handleOf (frontierLeafPtr w) = some hr ∧
      IsActiveKmerPos d k (T ++ [c]) hr.pos ∧ kmer (T ++ [c]) k hr.pos = w


end Papers.arxiv_2607_00389
