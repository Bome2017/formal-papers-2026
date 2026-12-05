module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvio G. Amparore, "Range-Based Set
   Reconciliation via Range-Summarizable Order-Statistics Stores", arXiv:2603.19820,
   https://arxiv.org/abs/2603.19820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19820.Protocol

/-!
# Reconciliation Trees, Termination, and RBSR Protocol Correctness

Formalization of the reconciliation tree (Definition B.1, `def:reconciliation-tree`), basic tree
inequalities (Equation `eq:tree-basic`), protocol termination (`main.tex:675-679`), and
Proposition 4.1 (`prop:correctness`) of Elvio G. Amparore,
*"Range-Based Set Reconciliation via Range-Summarizable Order-Statistics Stores"*
(`arXiv:2603.19820`).

## Main definitions

- `Peer`, `ReconTree`: reconciliation tree recording queried ranges and responder decisions.
- `ReconTree.numQueries`, `ReconTree.numInternal`, `ReconTree.numLeaves`,
  `ReconTree.numSkipLeaves`, `ReconTree.numIdListLeaves`, `ReconTree.totalEnumerated`:
  combinatorial tree counts `Q`, `I`, `L`, `L_skip`, `L_id`, `K`.
- `ReconTree.Valid`, `ReconTree.SoundSkips`, `ReconTree.resolvedDiff`: validity, sound skips,
  and resolved symmetric difference of a reconciliation tree.
- `runRBSR`: terminating two-peer RBSR protocol execution for `b ≥ 2`, `t ≥ 1`.

## Main results

- `ReconTree.numLeaves_le_of_branching`, `ReconTree.numQueries_le_of_branching`: Equation (1)
  (`eq:tree-basic`), `L ≤ 1 + (b - 1) I` and `Q = I + L ≤ 1 + b I`.
- `ReconTree.totalEnumerated_le_mul_idListLeaves`, `ReconTree.totalEnumerated_le_mul_queries`:
  `K ≤ t L_id ≤ t Q`.
- `reconTree_correct`, `runRBSR_correct`: Proposition 4.1 (`prop:correctness`) — under sound skip
  decisions, RBSR terminates and computes the exact symmetric difference `Δ(X, Y)`.
-/

public section

universe u v w

namespace Papers.arxiv_2603_19820

/-! ### Reconciliation tree (Definition B.1) and basic tree inequalities (`eq:tree-basic`) -/

/-- Identifies which of the two peers `(X, Y)` acts as responder at a reconciliation node. -/
inductive Peer : Type where
  /-- Peer holding replica state `X`. -/
  | x : Peer
  /-- Peer holding replica state `Y`. -/
  | y : Peer
  deriving DecidableEq, Repr

/-- Swap active responder between peer `X` and peer `Y`. -/
@[expose] def Peer.flip : Peer → Peer
  | .x => .y
  | .y => .x

/-- Reconciliation tree recording one finite execution of RBSR on an outer range
(Definition B.1, `def:reconciliation-tree`). -/
inductive ReconTree (α : Type u) : Type u where
  /-- Leaf resolved immediately via `Skip`. -/
  | skip (responder : Peer) (l u : Bound α) : ReconTree α
  /-- Leaf resolved via explicit enumeration `IdList`. -/
  | idList (responder : Peer) (l u : Bound α) (items : List α) : ReconTree α
  /-- Internal node refined via `Split` into child reconciliation subtrees. -/
  | split (responder : Peer) (l u : Bound α) (children : List (ReconTree α)) : ReconTree α

namespace ReconTree

variable {α : Type u}

/-- Responder peer at the root of the reconciliation tree. -/
@[expose] def responder : ReconTree α → Peer
  | .skip p _ _ => p
  | .idList p _ _ _ => p
  | .split p _ _ _ => p

/-- Lower bound of the root queried range. -/
@[expose] def lower : ReconTree α → Bound α
  | .skip _ l _ => l
  | .idList _ l _ _ => l
  | .split _ l _ _ => l

/-- Upper bound of the root queried range. -/
@[expose] def upper : ReconTree α → Bound α
  | .skip _ _ u => u
  | .idList _ _ u _ => u
  | .split _ _ u _ => u

/-- Total number of queried ranges `Q = |𝒯|` (Appendix B.2, `main.tex:1666`). -/
def numQueries : ReconTree α → ℕ
  | .skip _ _ _ => 1
  | .idList _ _ _ _ => 1
  | .split _ _ _ cs => 1 + (cs.map numQueries).sum

/-- Number of internal (`Split`) nodes `I` (Appendix B.2, `main.tex:1667`). -/
def numInternal : ReconTree α → ℕ
  | .skip _ _ _ => 0
  | .idList _ _ _ _ => 0
  | .split _ _ _ cs => 1 + (cs.map numInternal).sum

/-- Number of `Skip` leaves `L_skip` (Appendix B.4, `main.tex:1736`). -/
def numSkipLeaves : ReconTree α → ℕ
  | .skip _ _ _ => 1
  | .idList _ _ _ _ => 0
  | .split _ _ _ cs => (cs.map numSkipLeaves).sum

/-- Number of `IdList` leaves `L_id` (Appendix B.4, `main.tex:1737`). -/
def numIdListLeaves : ReconTree α → ℕ
  | .skip _ _ _ => 0
  | .idList _ _ _ _ => 1
  | .split _ _ _ cs => (cs.map numIdListLeaves).sum

/-- Total number of leaves `L = L_skip + L_id` (Appendix B.2, `main.tex:1668`). -/
def numLeaves (T : ReconTree α) : ℕ :=
  T.numSkipLeaves + T.numIdListLeaves

/-- Total number of explicitly enumerated items `K` returned across all `IdList` leaves
(Appendix B.4, `main.tex:1738-1739`). -/
def totalEnumerated : ReconTree α → ℕ
  | .skip _ _ _ => 0
  | .idList _ _ _ items => items.length
  | .split _ _ _ cs => (cs.map totalEnumerated).sum

@[simp] theorem numQueries_skip (p : Peer) (l u : Bound α) :
    (skip p l u).numQueries = 1 := by simp [numQueries]

@[simp] theorem numQueries_idList (p : Peer) (l u : Bound α) (items : List α) :
    (idList p l u items).numQueries = 1 := by simp [numQueries]

@[simp] theorem numQueries_split (p : Peer) (l u : Bound α) (cs : List (ReconTree α)) :
    (split p l u cs).numQueries = 1 + (cs.map numQueries).sum := by simp [numQueries]

@[simp] theorem numInternal_skip (p : Peer) (l u : Bound α) :
    (skip p l u).numInternal = 0 := by simp [numInternal]

@[simp] theorem numInternal_idList (p : Peer) (l u : Bound α) (items : List α) :
    (idList p l u items).numInternal = 0 := by simp [numInternal]

@[simp] theorem numInternal_split (p : Peer) (l u : Bound α) (cs : List (ReconTree α)) :
    (split p l u cs).numInternal = 1 + (cs.map numInternal).sum := by simp [numInternal]

@[simp] theorem numSkipLeaves_skip (p : Peer) (l u : Bound α) :
    (skip p l u).numSkipLeaves = 1 := by simp [numSkipLeaves]

@[simp] theorem numSkipLeaves_idList (p : Peer) (l u : Bound α) (items : List α) :
    (idList p l u items).numSkipLeaves = 0 := by simp [numSkipLeaves]

@[simp] theorem numSkipLeaves_split (p : Peer) (l u : Bound α) (cs : List (ReconTree α)) :
    (split p l u cs).numSkipLeaves = (cs.map numSkipLeaves).sum := by simp [numSkipLeaves]

@[simp] theorem numIdListLeaves_skip (p : Peer) (l u : Bound α) :
    (skip p l u).numIdListLeaves = 0 := by simp [numIdListLeaves]

@[simp] theorem numIdListLeaves_idList (p : Peer) (l u : Bound α) (items : List α) :
    (idList p l u items).numIdListLeaves = 1 := by simp [numIdListLeaves]

@[simp] theorem numIdListLeaves_split (p : Peer) (l u : Bound α) (cs : List (ReconTree α)) :
    (split p l u cs).numIdListLeaves = (cs.map numIdListLeaves).sum := by simp [numIdListLeaves]

@[simp] theorem totalEnumerated_skip (p : Peer) (l u : Bound α) :
    (skip p l u).totalEnumerated = 0 := by simp [totalEnumerated]

@[simp] theorem totalEnumerated_idList (p : Peer) (l u : Bound α) (items : List α) :
    (idList p l u items).totalEnumerated = items.length := by simp [totalEnumerated]

@[simp] theorem totalEnumerated_split (p : Peer) (l u : Bound α) (cs : List (ReconTree α)) :
    (split p l u cs).totalEnumerated = (cs.map totalEnumerated).sum := by simp [totalEnumerated]

/-- Helper: sum of pointwise sums on a list equals sum of the two sums. -/
private theorem list_sum_map_add {β : Type*} (f g : β → ℕ) (l : List β) :
    (l.map fun x ↦ f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- `L = L_skip + L_id` (Appendix B.4, `main.tex:1743`). -/
theorem numLeaves_eq_add (T : ReconTree α) :
    T.numLeaves = T.numSkipLeaves + T.numIdListLeaves := by
  simp [numLeaves]

/-- `Q = I + L` (Appendix B.2, `main.tex:1668`). -/
theorem numQueries_eq_add (T : ReconTree α) :
    T.numQueries = T.numInternal + T.numLeaves := by
  match T with
  | .skip _ _ _ => simp [numLeaves]
  | .idList _ _ _ _ => simp [numLeaves]
  | .split _ _ _ cs =>
    have ih : ∀ c ∈ cs, c.numQueries = c.numInternal + c.numLeaves := fun c _ ↦ numQueries_eq_add c
    have hsum : (cs.map numQueries).sum = (cs.map numInternal).sum + (cs.map numLeaves).sum := by
      rw [← list_sum_map_add]
      congr 1
      exact List.map_congr_left ih
    have hleaves : (cs.map numLeaves).sum =
        (cs.map numSkipLeaves).sum + (cs.map numIdListLeaves).sum := by
      rw [← list_sum_map_add]
      rfl
    simp only [numQueries_split, numInternal_split, numLeaves, numSkipLeaves_split,
      numIdListLeaves_split]
    omega

/-- `L ≤ Q`. -/
theorem numLeaves_le_numQueries (T : ReconTree α) : T.numLeaves ≤ T.numQueries := by
  have := T.numQueries_eq_add; omega

/-- `I ≤ Q`. -/
theorem numInternal_le_numQueries (T : ReconTree α) : T.numInternal ≤ T.numQueries := by
  have := T.numQueries_eq_add; omega

/-- `L_id ≤ L`. -/
theorem numIdListLeaves_le_numLeaves (T : ReconTree α) : T.numIdListLeaves ≤ T.numLeaves := by
  simp [numLeaves]

/-- Every internal `Split` node has at most `b` children. -/
inductive BranchingLe (b : ℕ) : ReconTree α → Prop where
  | skip (p : Peer) (l u : Bound α) : BranchingLe b (.skip p l u)
  | idList (p : Peer) (l u : Bound α) (items : List α) : BranchingLe b (.idList p l u items)
  | split (p : Peer) (l u : Bound α) (cs : List (ReconTree α))
      (hlen : cs.length ≤ b) (hcs : ∀ c ∈ cs, BranchingLe b c) :
      BranchingLe b (.split p l u cs)

/-- Every `IdList` leaf returns at most `t` items. -/
inductive ThresholdLe (t : ℕ) : ReconTree α → Prop where
  | skip (p : Peer) (l u : Bound α) : ThresholdLe t (.skip p l u)
  | idList (p : Peer) (l u : Bound α) (items : List α) (hlen : items.length ≤ t) :
      ThresholdLe t (.idList p l u items)
  | split (p : Peer) (l u : Bound α) (cs : List (ReconTree α))
      (hcs : ∀ c ∈ cs, ThresholdLe t c) :
      ThresholdLe t (.split p l u cs)

/-- Equation (1), first part (`eq:tree-basic`, `main.tex:1675`):
for a reconciliation tree with branching at most `b ≥ 1`, `L ≤ 1 + (b - 1) I`. -/
theorem numLeaves_le_of_branching {b : ℕ} (hb : 1 ≤ b) {T : ReconTree α}
    (hbr : T.BranchingLe b) :
    T.numLeaves ≤ 1 + (b - 1) * T.numInternal := by
  induction hbr with
  | skip _ _ _ => simp [numLeaves]
  | idList _ _ _ _ => simp [numLeaves]
  | split p l u cs hlen _ ih =>
    have hsum_le :
        ∀ (ls : List (ReconTree α)),
          (∀ c ∈ ls, c.numLeaves ≤ 1 + (b - 1) * c.numInternal) →
          (ls.map numLeaves).sum ≤ ls.length + (b - 1) * (ls.map numInternal).sum := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons c tail iht =>
        have hc := hls c (List.mem_cons_self ..)
        have htail := iht fun d hd ↦ hls d (List.mem_cons_of_mem _ hd)
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
        omega
    have h1 := hsum_le cs ih
    have hleaves_split : (split p l u cs).numLeaves = (cs.map numLeaves).sum := by
      simp only [numLeaves, numSkipLeaves_split, numIdListLeaves_split, ← list_sum_map_add]
      rfl
    rw [hleaves_split, numInternal_split, Nat.mul_add, Nat.mul_one]
    omega

/-- Equation (1), second part (`eq:tree-basic`, `main.tex:1677`):
`Q = I + L ≤ 1 + b I`. -/
theorem numQueries_le_of_branching {b : ℕ} (hb : 1 ≤ b) {T : ReconTree α}
    (hbr : T.BranchingLe b) :
    T.numQueries ≤ 1 + b * T.numInternal := by
  have h1 := T.numQueries_eq_add
  have h2 := numLeaves_le_of_branching hb hbr
  have h3 : (b - 1) * T.numInternal + T.numInternal = b * T.numInternal := by
    have : b - 1 + 1 = b := Nat.sub_add_cancel hb
    calc (b - 1) * T.numInternal + T.numInternal
        = (b - 1 + 1) * T.numInternal := by rw [Nat.add_mul, Nat.one_mul]
      _ = b * T.numInternal := by rw [this]
  omega

/-- Bounded-threshold inequality (`main.tex:1852`): `K ≤ t * L_id`. -/
theorem totalEnumerated_le_mul_idListLeaves {t : ℕ} {T : ReconTree α}
    (hthr : T.ThresholdLe t) :
    T.totalEnumerated ≤ t * T.numIdListLeaves := by
  induction hthr with
  | skip _ _ _ => simp
  | idList _ _ _ items hlen => simpa using hlen
  | split _ _ _ cs _ ih =>
    have hsum :
        ∀ (ls : List (ReconTree α)),
          (∀ c ∈ ls, c.totalEnumerated ≤ t * c.numIdListLeaves) →
          (ls.map totalEnumerated).sum ≤ t * (ls.map numIdListLeaves).sum := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons c tail iht =>
        have hc := hls c (List.mem_cons_self ..)
        have htail := iht fun d hd ↦ hls d (List.mem_cons_of_mem _ hd)
        simp only [List.map_cons, List.sum_cons, Nat.mul_add]
        omega
    simp only [totalEnumerated_split, numIdListLeaves_split]
    exact hsum cs ih

/-- Bounded-threshold inequality (`main.tex:1852`): `K ≤ t * Q`. -/
theorem totalEnumerated_le_mul_queries {t : ℕ} {T : ReconTree α}
    (hthr : T.ThresholdLe t) :
    T.totalEnumerated ≤ t * T.numQueries := by
  have h1 := totalEnumerated_le_mul_idListLeaves hthr
  have h2 : T.numIdListLeaves ≤ T.numQueries :=
    T.numIdListLeaves_le_numLeaves.trans T.numLeaves_le_numQueries
  exact h1.trans (Nat.mul_le_mul_left t h2)

end ReconTree

/-! ### Protocol validity, termination, and correctness (Proposition 4.1) -/

section Correctness

variable {α : Type u} {M : Type v} {F : Type w} [LinearOrder α] [AddMonoid M] [DecidableEq F]
  {φ : α → M}

/-- Symmetric difference resolved by a reconciliation tree (`main.tex:666-674`): `Skip` resolves
to `∅`, `IdList` compares the received list against the receiving peer's local `Enumerate`,
and `Split` takes the union of child results. -/
def ReconTree.resolvedDiff (OX OY : RSOS α M φ) (sX : OX.State) (sY : OY.State) :
    ReconTree α → Finset α
  | .skip _ _ _ => ∅
  | .idList .x l u items => symmDiff items.toFinset (OY.enumerate sY l u).toFinset
  | .idList .y l u items => symmDiff (OX.enumerate sX l u).toFinset items.toFinset
  | .split _ _ _ cs => cs.foldr (fun c acc ↦ ReconTree.resolvedDiff OX OY sX sY c ∪ acc) ∅

@[simp] theorem ReconTree.resolvedDiff_skip (OX OY : RSOS α M φ) (sX : OX.State) (sY : OY.State)
    (p : Peer) (l u : Bound α) :
    (ReconTree.skip p l u).resolvedDiff OX OY sX sY = ∅ := by
  simp [ReconTree.resolvedDiff]

@[simp] theorem ReconTree.resolvedDiff_split (OX OY : RSOS α M φ) (sX : OX.State) (sY : OY.State)
    (p : Peer) (l u : Bound α) (cs : List (ReconTree α)) :
    (ReconTree.split p l u cs).resolvedDiff OX OY sX sY =
      cs.foldr (fun c acc ↦ c.resolvedDiff OX OY sX sY ∪ acc) ∅ := by
  simp [ReconTree.resolvedDiff]

/-- Every `Skip` leaf in a reconciliation tree satisfies the sound-skip condition
`X ∩ [l, u) = Y ∩ [l, u)` (hypothesis of Proposition 4.1, `prop:correctness`). -/
inductive ReconTree.SoundSkips (X Y : Finset α) : ReconTree α → Prop where
  | skip (p : Peer) (l u : Bound α) (heq : rangeSlice X l u = rangeSlice Y l u) :
      ReconTree.SoundSkips X Y (.skip p l u)
  | idList (p : Peer) (l u : Bound α) (items : List α) :
      ReconTree.SoundSkips X Y (.idList p l u items)
  | split (p : Peer) (l u : Bound α) (cs : List (ReconTree α))
      (hcs : ∀ c ∈ cs, ReconTree.SoundSkips X Y c) :
      ReconTree.SoundSkips X Y (.split p l u cs)

/-- Structural validity of a reconciliation tree with respect to two RSOS peers `(OX, sX)` and
`(OY, sY)`, comparison map `fp`, branching factor `b`, and threshold `t`: every node reflects
an actual call to Algorithm 1 (`respond`) by its designated responder peer. -/
inductive ReconTree.Valid (OX OY : RSOS α M φ) (sX : OX.State) (sY : OY.State)
    (fp : RangeAggregate M → F) (b t : ℕ) : ReconTree α → Prop where
  | skipX (l u : Bound α) (hlu : l ≤ u)
      (hresp : respond OX sX fp l u (fp (OY.aggregate sY l u)) b t = Response.skip l u) :
      ReconTree.Valid OX OY sX sY fp b t (.skip .x l u)
  | skipY (l u : Bound α) (hlu : l ≤ u)
      (hresp : respond OY sY fp l u (fp (OX.aggregate sX l u)) b t = Response.skip l u) :
      ReconTree.Valid OX OY sX sY fp b t (.skip .y l u)
  | idListX (l u : Bound α) (hlu : l ≤ u) (items : List α)
      (hresp : respond OX sX fp l u (fp (OY.aggregate sY l u)) b t = Response.idList l u items) :
      ReconTree.Valid OX OY sX sY fp b t (.idList .x l u items)
  | idListY (l u : Bound α) (hlu : l ≤ u) (items : List α)
      (hresp : respond OY sY fp l u (fp (OX.aggregate sX l u)) b t = Response.idList l u items) :
      ReconTree.Valid OX OY sX sY fp b t (.idList .y l u items)
  | splitX (l u : Bound α) (hlu : l ≤ u) (childSummaries : List (Bound α × Bound α × F))
      (cs : List (ReconTree α))
      (hresp : respond OX sX fp l u (fp (OY.aggregate sY l u)) b t = Response.split childSummaries)
      (hranges : cs.map (fun c ↦ (c.lower, c.upper)) =
        childSummaries.map (fun r ↦ (r.1, r.2.1)))
      (hcs : ∀ c ∈ cs, ReconTree.Valid OX OY sX sY fp b t c) :
      ReconTree.Valid OX OY sX sY fp b t (.split .x l u cs)
  | splitY (l u : Bound α) (hlu : l ≤ u) (childSummaries : List (Bound α × Bound α × F))
      (cs : List (ReconTree α))
      (hresp : respond OY sY fp l u (fp (OX.aggregate sX l u)) b t = Response.split childSummaries)
      (hranges : cs.map (fun c ↦ (c.lower, c.upper)) =
        childSummaries.map (fun r ↦ (r.1, r.2.1)))
      (hcs : ∀ c ∈ cs, ReconTree.Valid OX OY sX sY fp b t c) :
      ReconTree.Valid OX OY sX sY fp b t (.split .y l u cs)

/-- Global sound-skip assumption on `fp` implies `SoundSkips` on every valid reconciliation tree. -/
theorem ReconTree.Valid.soundSkips {OX OY : RSOS α M φ} {sX : OX.State} {sY : OY.State}
    (hsX : OX.Inv sX) (hsY : OY.Inv sY) {fp : RangeAggregate M → F} {b t : ℕ}
    {T : ReconTree α} (hv : T.Valid OX OY sX sY fp b t)
    (hsound : ∀ l u, SoundSkip φ fp (OX.toFinset sX) (OY.toFinset sY) l u) :
    T.SoundSkips (OX.toFinset sX) (OY.toFinset sY) := by
  induction hv with
  | skipX l u _ hresp =>
    have heq := respond_eq_skip_spec OX sX fp l u _ b t hresp
    rw [OX.aggregate_spec sX hsX l u, OY.aggregate_spec sY hsY l u] at heq
    exact .skip .x l u ((hsound l u).eq_of_fp_eq heq)
  | skipY l u _ hresp =>
    have heq := respond_eq_skip_spec OY sY fp l u _ b t hresp
    rw [OX.aggregate_spec sX hsX l u, OY.aggregate_spec sY hsY l u] at heq
    exact .skip .y l u ((hsound l u).eq_of_fp_eq heq.symm)
  | idListX l u _ items _ => exact .idList .x l u items
  | idListY l u _ items _ => exact .idList .y l u items
  | splitX l u _ _ cs _ _ _ ih => exact .split .x l u cs ih
  | splitY l u _ _ cs _ _ _ ih => exact .split .y l u cs ih

/-- Every valid reconciliation tree for `b ≥ 1` has branching factor at most `b`. -/
theorem ReconTree.Valid.branchingLe {OX OY : RSOS α M φ} {sX : OX.State} {sY : OY.State}
    (hsX : OX.Inv sX) (hsY : OY.Inv sY) {fp : RangeAggregate M → F} {b t : ℕ} (hb : 1 ≤ b)
    {T : ReconTree α} (hv : T.Valid OX OY sX sY fp b t) :
    T.BranchingLe b := by
  induction hv with
  | skipX l u _ _ => exact .skip .x l u
  | skipY l u _ _ => exact .skip .y l u
  | idListX l u _ items _ => exact .idList .x l u items
  | idListY l u _ items _ => exact .idList .y l u items
  | splitX l u hlu childSummaries cs hresp hranges _ ih =>
    obtain ⟨hcs_eq, hcard⟩ := respond_eq_split_spec OX hsX fp l u _ b t hresp
    have hspec := splitByRank_spec OX hsX hlu hb (by omega)
    have hlen : cs.length ≤ b := by
      have h1 := congrArg List.length hranges
      rw [List.length_map, List.length_map, hcs_eq, length_summarizeRanges,
        length_consecutiveRanges] at h1
      have := hspec.2.2.2.2
      omega
    exact .split .x l u cs hlen ih
  | splitY l u hlu childSummaries cs hresp hranges _ ih =>
    obtain ⟨hcs_eq, hcard⟩ := respond_eq_split_spec OY hsY fp l u _ b t hresp
    have hspec := splitByRank_spec OY hsY hlu hb (by omega)
    have hlen : cs.length ≤ b := by
      have h1 := congrArg List.length hranges
      rw [List.length_map, List.length_map, hcs_eq, length_summarizeRanges,
        length_consecutiveRanges] at h1
      have := hspec.2.2.2.2
      omega
    exact .split .y l u cs hlen ih

/-- Every valid reconciliation tree has `IdList` leaves bounded by threshold `t`. -/
theorem ReconTree.Valid.thresholdLe {OX OY : RSOS α M φ} {sX : OX.State} {sY : OY.State}
    (hsX : OX.Inv sX) (hsY : OY.Inv sY) {fp : RangeAggregate M → F} {b t : ℕ}
    {T : ReconTree α} (hv : T.Valid OX OY sX sY fp b t) :
    T.ThresholdLe t := by
  induction hv with
  | skipX l u _ _ => exact .skip .x l u
  | skipY l u _ _ => exact .skip .y l u
  | idListX l u _ items hresp =>
    obtain ⟨hitems, hle⟩ := respond_eq_idList_spec OX hsX fp l u _ b t hresp
    refine .idList .x l u items ?_
    simpa [hitems] using hle
  | idListY l u _ items hresp =>
    obtain ⟨hitems, hle⟩ := respond_eq_idList_spec OY hsY fp l u _ b t hresp
    refine .idList .y l u items ?_
    simpa [hitems] using hle
  | splitX l u _ _ cs _ _ _ ih => exact .split .x l u cs ih
  | splitY l u _ _ cs _ _ _ ih => exact .split .y l u cs ih

/-- Helper: folding union over a list of child trees whose ranges match `rs` equals folding
`localSymmDiff` over `rs`. -/
private theorem foldr_union_resolvedDiff_eq {OX OY : RSOS α M φ} {sX : OX.State} {sY : OY.State}
    {cs : List (ReconTree α)} {rs : List (Bound α × Bound α)}
    (hranges : cs.map (fun c ↦ (c.lower, c.upper)) = rs)
    (hih : ∀ c ∈ cs, c.resolvedDiff OX OY sX sY =
      localSymmDiff (OX.toFinset sX) (OY.toFinset sY) c.lower c.upper) :
    cs.foldr (fun c acc ↦ c.resolvedDiff OX OY sX sY ∪ acc) ∅ =
      rs.foldr (fun r acc ↦ localSymmDiff (OX.toFinset sX) (OY.toFinset sY) r.1 r.2 ∪ acc) ∅ := by
  induction cs generalizing rs with
  | nil =>
    cases hranges
    rfl
  | cons c tail ih =>
    cases rs with
    | nil => simp at hranges
    | cons r rs' =>
      simp only [List.map_cons, List.cons.injEq] at hranges
      rcases hranges with ⟨hr1, htail⟩
      have hc := hih c (List.mem_cons_self ..)
      have hrest := ih htail fun d hd ↦ hih d (List.mem_cons_of_mem _ hd)
      simp only [List.foldr_cons, hc, hrest]
      rw [← hr1]

/-- **Proposition 4.1 (`prop:correctness`) — Reconciliation-tree correctness**:
Under sound skip decisions on every `Skip` leaf of a valid reconciliation tree `T` for `b ≥ 1`,
the resolved symmetric difference equals the exact range-local symmetric difference
`Δ_{l,u}(X, Y)` on the root range `[l, u)`. -/
theorem reconTree_correct {OX OY : RSOS α M φ} {sX : OX.State} {sY : OY.State}
    (hsX : OX.Inv sX) (hsY : OY.Inv sY) {fp : RangeAggregate M → F} {b t : ℕ} (hb : 1 ≤ b)
    {T : ReconTree α} (hv : T.Valid OX OY sX sY fp b t)
    (hskip : T.SoundSkips (OX.toFinset sX) (OY.toFinset sY)) :
    T.resolvedDiff OX OY sX sY =
      localSymmDiff (OX.toFinset sX) (OY.toFinset sY) T.lower T.upper := by
  induction hv with
  | skipX l u _ _ =>
    cases hskip with
    | skip _ _ _ heq =>
      simp [ReconTree.lower, ReconTree.upper, localSymmDiff_eq_empty_of_eq heq]
  | skipY l u _ _ =>
    cases hskip with
    | skip _ _ _ heq =>
      simp [ReconTree.lower, ReconTree.upper, localSymmDiff_eq_empty_of_eq heq]
  | idListX l u _ items hresp =>
    obtain ⟨hitems, -⟩ := respond_eq_idList_spec OX hsX fp l u _ b t hresp
    simp only [ReconTree.resolvedDiff, ReconTree.lower, ReconTree.upper, hitems,
      OY.enumerate_spec sY hsY l u, localSymmDiff_eq_symmDiff]
    congr 1 <;> (ext x; simp)
  | idListY l u _ items hresp =>
    obtain ⟨hitems, -⟩ := respond_eq_idList_spec OY hsY fp l u _ b t hresp
    simp only [ReconTree.resolvedDiff, ReconTree.lower, ReconTree.upper, hitems,
      OX.enumerate_spec sX hsX l u, localSymmDiff_eq_symmDiff]
    congr 1 <;> (ext x; simp)
  | splitX l u hlu childSummaries cs hresp hranges _ ih =>
    cases hskip with
    | split _ _ _ _ hskip_cs =>
      obtain ⟨hcs_eq, hcard⟩ := respond_eq_split_spec OX hsX fp l u _ b t hresp
      have hspec := splitByRank_spec OX hsX hlu hb (by omega)
      have hmap : cs.map (fun c ↦ (c.lower, c.upper)) =
          consecutiveRanges (splitByRank OX sX l u b) := by
        rw [hranges, hcs_eq, map_ranges_summarizeRanges]
      have hih : ∀ c ∈ cs, c.resolvedDiff OX OY sX sY =
          localSymmDiff (OX.toFinset sX) (OY.toFinset sY) c.lower c.upper :=
        fun c hc ↦ ih c hc (hskip_cs c hc)
      simp only [ReconTree.resolvedDiff, ReconTree.lower, ReconTree.upper]
      rw [foldr_union_resolvedDiff_eq hmap hih]
      exact foldr_union_localSymmDiff_consecutiveRanges (OX.toFinset sX) (OY.toFinset sY)
        (hspec.1.imp fun h ↦ h.le) hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
  | splitY l u hlu childSummaries cs hresp hranges _ ih =>
    cases hskip with
    | split _ _ _ _ hskip_cs =>
      obtain ⟨hcs_eq, hcard⟩ := respond_eq_split_spec OY hsY fp l u _ b t hresp
      have hspec := splitByRank_spec OY hsY hlu hb (by omega)
      have hmap : cs.map (fun c ↦ (c.lower, c.upper)) =
          consecutiveRanges (splitByRank OY sY l u b) := by
        rw [hranges, hcs_eq, map_ranges_summarizeRanges]
      have hih : ∀ c ∈ cs, c.resolvedDiff OX OY sX sY =
          localSymmDiff (OX.toFinset sX) (OY.toFinset sY) c.lower c.upper :=
        fun c hc ↦ ih c hc (hskip_cs c hc)
      simp only [ReconTree.resolvedDiff, ReconTree.lower, ReconTree.upper]
      rw [foldr_union_resolvedDiff_eq hmap hih]
      exact foldr_union_localSymmDiff_consecutiveRanges (OX.toFinset sX) (OY.toFinset sY)
        (hspec.1.imp fun h ↦ h.le) hspec.2.1 hspec.2.2.1 hspec.2.2.2.1

omit [LinearOrder α] in
/-- Helper showing that `attach.map` projecting out the underlying tuple agrees with `List.map`. -/
private theorem map_attach_ranges {β : Type*} (ls : List (Bound α × Bound α × β)) :
    ls.attach.map (fun x ↦ (x.1.1, x.1.2.1)) = ls.map (fun r ↦ (r.1, r.2.1)) := by
  induction ls with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    exact congrArg _ ih

/-- Executable complete RBSR protocol over two RSOS oracles (`main.tex:664-679`), proven to
terminate for any `b ≥ 2` and `t ≥ 1` via well-founded recursion on
`|X ∩ [l, u)| + |Y ∩ [l, u)|`. -/
def runRBSR (OX OY : RSOS α M φ) (sX : OX.State) (sY : OY.State)
    (hsX : OX.Inv sX) (hsY : OY.Inv sY) (fp : RangeAggregate M → F)
    (b t : ℕ) (hb : 2 ≤ b) (ht : 1 ≤ t) (who : Peer) (l u : Bound α) (hlu : l ≤ u) :
    ReconTree α :=
  match who with
  | .x =>
    match hresp : respond OX sX fp l u (fp (OY.aggregate sY l u)) b t with
    | .skip _ _ => .skip .x l u
    | .idList _ _ items => .idList .x l u items
    | .split childSummaries =>
      let cs := childSummaries.attach.map fun ⟨r, hr⟩ ↦
        have hspec_split := respond_eq_split_spec OX hsX fp l u _ b t hresp
        have hr_mem : (r.1, r.2.1) ∈ consecutiveRanges (splitByRank OX sX l u b) := by
          have h1 : (r.1, r.2.1) ∈ childSummaries.map (fun q ↦ (q.1, q.2.1)) :=
            List.mem_map.mpr ⟨r, hr, rfl⟩
          rwa [hspec_split.1, map_ranges_summarizeRanges] at h1
        have hspec := splitByRank_spec OX hsX hlu (b := b) (by omega) (by omega)
        have hlt_r : r.1 < r.2.1 := lt_of_mem_consecutiveRanges hspec.1 hr_mem
        have hbnd := bounds_of_mem_consecutiveRanges (hspec.1.imp fun h ↦ h.le)
          hspec.2.1 hspec.2.2.1 hr_mem
        have hcardX :
            (rangeSlice (OX.toFinset sX) r.1 r.2.1).card <
              (rangeSlice (OX.toFinset sX) l u).card :=
          splitByRank_child_card_lt OX hsX hlu hb (by omega) hr_mem
        have hcardY :
            (rangeSlice (OY.toFinset sY) r.1 r.2.1).card ≤
              (rangeSlice (OY.toFinset sY) l u).card :=
          Finset.card_le_card (rangeSlice_subset_of_le hbnd.1 hbnd.2.2)
        runRBSR OX OY sX sY hsX hsY fp b t hb ht .y r.1 r.2.1 hlt_r.le
      .split .x l u cs
  | .y =>
    match hresp : respond OY sY fp l u (fp (OX.aggregate sX l u)) b t with
    | .skip _ _ => .skip .y l u
    | .idList _ _ items => .idList .y l u items
    | .split childSummaries =>
      let cs := childSummaries.attach.map fun ⟨r, hr⟩ ↦
        have hspec_split := respond_eq_split_spec OY hsY fp l u _ b t hresp
        have hr_mem : (r.1, r.2.1) ∈ consecutiveRanges (splitByRank OY sY l u b) := by
          have h1 : (r.1, r.2.1) ∈ childSummaries.map (fun q ↦ (q.1, q.2.1)) :=
            List.mem_map.mpr ⟨r, hr, rfl⟩
          rwa [hspec_split.1, map_ranges_summarizeRanges] at h1
        have hspec := splitByRank_spec OY hsY hlu (by omega) (by omega)
        have hlt_r : r.1 < r.2.1 := lt_of_mem_consecutiveRanges hspec.1 hr_mem
        have hbnd := bounds_of_mem_consecutiveRanges (hspec.1.imp fun h ↦ h.le)
          hspec.2.1 hspec.2.2.1 hr_mem
        have hcardY :
            (rangeSlice (OY.toFinset sY) r.1 r.2.1).card <
              (rangeSlice (OY.toFinset sY) l u).card :=
          splitByRank_child_card_lt OY hsY hlu hb (by omega) hr_mem
        have hcardX :
            (rangeSlice (OX.toFinset sX) r.1 r.2.1).card ≤
              (rangeSlice (OX.toFinset sX) l u).card :=
          Finset.card_le_card (rangeSlice_subset_of_le hbnd.1 hbnd.2.2)
        runRBSR OX OY sX sY hsX hsY fp b t hb ht .x r.1 r.2.1 hlt_r.le
      .split .y l u cs
termination_by (rangeSlice (OX.toFinset sX) l u).card + (rangeSlice (OY.toFinset sY) l u).card
decreasing_by all_goals omega

/-- The root range of `runRBSR` is `(l, u)`. -/
theorem runRBSR_bounds (OX OY : RSOS α M φ) (sX : OX.State) (sY : OY.State)
    (hsX : OX.Inv sX) (hsY : OY.Inv sY) (fp : RangeAggregate M → F)
    (b t : ℕ) (hb : 2 ≤ b) (ht : 1 ≤ t) (who : Peer) (l u : Bound α) (hlu : l ≤ u) :
    (runRBSR OX OY sX sY hsX hsY fp b t hb ht who l u hlu).lower = l ∧
      (runRBSR OX OY sX sY hsX hsY fp b t hb ht who l u hlu).upper = u := by
  cases who with
  | x =>
    rw [runRBSR]
    split <;> exact ⟨rfl, rfl⟩
  | y =>
    rw [runRBSR]
    split <;> exact ⟨rfl, rfl⟩

/-- Every tree produced by `runRBSR` is a valid reconciliation tree. -/
theorem runRBSR_valid (OX OY : RSOS α M φ) (sX : OX.State) (sY : OY.State)
    (hsX : OX.Inv sX) (hsY : OY.Inv sY) (fp : RangeAggregate M → F)
    (b t : ℕ) (hb : 2 ≤ b) (ht : 1 ≤ t) (who : Peer) (l u : Bound α) (hlu : l ≤ u) :
    (runRBSR OX OY sX sY hsX hsY fp b t hb ht who l u hlu).Valid OX OY sX sY fp b t := by
  cases who with
  | x =>
    rw [runRBSR]
    split
    · next l' u' hresp =>
      exact .skipX l u hlu (respond_skip_bounds OX sX fp l u l' u' _ b t hresp)
    · next l' u' items hresp =>
      exact .idListX l u hlu items (respond_idList_bounds OX sX fp l u l' u' _ b t items hresp)
    · next childSummaries hresp =>
      refine .splitX l u hlu childSummaries _ hresp ?_ ?_
      · rw [List.map_map]
        refine (List.map_congr_left fun ⟨r, hr⟩ _ ↦ ?_).trans (map_attach_ranges childSummaries)
        exact Prod.ext (runRBSR_bounds ..).1 (runRBSR_bounds ..).2
      · intro c hc
        rw [List.mem_map] at hc
        obtain ⟨⟨r, hr⟩, -, rfl⟩ := hc
        have hspec_split := respond_eq_split_spec OX hsX fp l u _ b t hresp
        have hr_mem : (r.1, r.2.1) ∈ consecutiveRanges (splitByRank OX sX l u b) := by
          have h1 : (r.1, r.2.1) ∈ childSummaries.map (fun q ↦ (q.1, q.2.1)) :=
            List.mem_map.mpr ⟨r, hr, rfl⟩
          rwa [hspec_split.1, map_ranges_summarizeRanges] at h1
        have hspec := splitByRank_spec OX hsX hlu (b := b) (by omega) (by omega)
        have hlt_r : r.1 < r.2.1 :=
          lt_of_mem_consecutiveRanges hspec.1 (p := (r.1, r.2.1)) hr_mem
        have hbnd := bounds_of_mem_consecutiveRanges (hspec.1.imp fun h ↦ h.le)
          hspec.2.1 hspec.2.2.1 (p := (r.1, r.2.1)) hr_mem
        have hcardX :
            (rangeSlice (OX.toFinset sX) r.1 r.2.1).card <
              (rangeSlice (OX.toFinset sX) l u).card :=
          splitByRank_child_card_lt OX hsX hlu hb (by omega) (p := (r.1, r.2.1)) hr_mem
        have hcardY :
            (rangeSlice (OY.toFinset sY) r.1 r.2.1).card ≤
              (rangeSlice (OY.toFinset sY) l u).card :=
          Finset.card_le_card (rangeSlice_subset_of_le hbnd.1 hbnd.2.2)
        exact runRBSR_valid OX OY sX sY hsX hsY fp b t hb ht .y r.1 r.2.1 hlt_r.le
  | y =>
    rw [runRBSR]
    split
    · next l' u' hresp =>
      exact .skipY l u hlu (respond_skip_bounds OY sY fp l u l' u' _ b t hresp)
    · next l' u' items hresp =>
      exact .idListY l u hlu items (respond_idList_bounds OY sY fp l u l' u' _ b t items hresp)
    · next childSummaries hresp =>
      refine .splitY l u hlu childSummaries _ hresp ?_ ?_
      · rw [List.map_map]
        refine (List.map_congr_left fun ⟨r, hr⟩ _ ↦ ?_).trans (map_attach_ranges childSummaries)
        exact Prod.ext (runRBSR_bounds ..).1 (runRBSR_bounds ..).2
      · intro c hc
        rw [List.mem_map] at hc
        obtain ⟨⟨r, hr⟩, -, rfl⟩ := hc
        have hspec_split := respond_eq_split_spec OY hsY fp l u _ b t hresp
        have hr_mem : (r.1, r.2.1) ∈ consecutiveRanges (splitByRank OY sY l u b) := by
          have h1 : (r.1, r.2.1) ∈ childSummaries.map (fun q ↦ (q.1, q.2.1)) :=
            List.mem_map.mpr ⟨r, hr, rfl⟩
          rwa [hspec_split.1, map_ranges_summarizeRanges] at h1
        have hspec := splitByRank_spec OY hsY hlu (b := b) (by omega) (by omega)
        have hlt_r : r.1 < r.2.1 :=
          lt_of_mem_consecutiveRanges hspec.1 (p := (r.1, r.2.1)) hr_mem
        have hbnd := bounds_of_mem_consecutiveRanges (hspec.1.imp fun h ↦ h.le)
          hspec.2.1 hspec.2.2.1 (p := (r.1, r.2.1)) hr_mem
        have hcardY :
            (rangeSlice (OY.toFinset sY) r.1 r.2.1).card <
              (rangeSlice (OY.toFinset sY) l u).card :=
          splitByRank_child_card_lt OY hsY hlu hb (by omega) (p := (r.1, r.2.1)) hr_mem
        have hcardX :
            (rangeSlice (OX.toFinset sX) r.1 r.2.1).card ≤
              (rangeSlice (OX.toFinset sX) l u).card :=
          Finset.card_le_card (rangeSlice_subset_of_le hbnd.1 hbnd.2.2)
        exact runRBSR_valid OX OY sX sY hsX hsY fp b t hb ht .x r.1 r.2.1 hlt_r.le
termination_by (rangeSlice (OX.toFinset sX) l u).card + (rangeSlice (OY.toFinset sY) l u).card
decreasing_by all_goals omega

/-- Unfolding `runRBSR` at peer `Y` when `respond` returns `Skip`. -/
theorem runRBSR_eq_skip_y (OX OY : RSOS α M φ) (sX : OX.State) (sY : OY.State)
    (hsX : OX.Inv sX) (hsY : OY.Inv sY) (fp : RangeAggregate M → F)
    (b t : ℕ) (hb : 2 ≤ b) (ht : 1 ≤ t) (l u : Bound α) (hlu : l ≤ u)
    (hresp : respond OY sY fp l u (fp (OX.aggregate sX l u)) b t = Response.skip l u) :
    runRBSR OX OY sX sY hsX hsY fp b t hb ht .y l u hlu = .skip .y l u := by
  rw [runRBSR]
  split
  · rfl
  · next _ _ _ h => rw [hresp] at h; cases h
  · next _ h => rw [hresp] at h; cases h

/-- Unfolding `runRBSR` at peer `X` when `respond` returns `Split`: yields a `split` node whose
children correspond 1:1 with `childSummaries` and are produced by `runRBSR` at peer `Y`. -/
theorem runRBSR_split_x (OX OY : RSOS α M φ) (sX : OX.State) (sY : OY.State)
    (hsX : OX.Inv sX) (hsY : OY.Inv sY) (fp : RangeAggregate M → F)
    (b t : ℕ) (hb : 2 ≤ b) (ht : 1 ≤ t) (l u : Bound α) (hlu : l ≤ u)
    {childSummaries : List (Bound α × Bound α × F)}
    (hresp : respond OX sX fp l u (fp (OY.aggregate sY l u)) b t =
      Response.split childSummaries) :
    ∃ cs : List (ReconTree α),
      runRBSR OX OY sX sY hsX hsY fp b t hb ht .x l u hlu = .split .x l u cs ∧
      ∀ r ∈ childSummaries, ∃ (hr : r.1 ≤ r.2.1),
        runRBSR OX OY sX sY hsX hsY fp b t hb ht .y r.1 r.2.1 hr ∈ cs := by
  rw [runRBSR]
  split
  · next _ _ h => rw [hresp] at h; cases h
  · next _ _ _ h => rw [hresp] at h; cases h
  · next cs' h =>
    rw [hresp] at h
    cases h
    refine ⟨_, rfl, fun r hr ↦ ?_⟩
    have hspec_split := respond_eq_split_spec OX hsX fp l u _ b t hresp
    have hr_mem : (r.1, r.2.1) ∈ consecutiveRanges (splitByRank OX sX l u b) := by
      have h1 : (r.1, r.2.1) ∈ childSummaries.map (fun q ↦ (q.1, q.2.1)) :=
        List.mem_map.mpr ⟨r, hr, rfl⟩
      rwa [hspec_split.1, map_ranges_summarizeRanges] at h1
    have hspec := splitByRank_spec OX hsX hlu (b := b) (by omega) (by omega)
    have hlt_r : r.1 < r.2.1 := lt_of_mem_consecutiveRanges hspec.1 (p := (r.1, r.2.1)) hr_mem
    refine ⟨hlt_r.le, List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_attach _ _, rfl⟩⟩

/-- **Proposition 4.1 (`prop:correctness`) — End-to-end RBSR correctness**:
Under sound skip decisions, executing RBSR on the full range `[⊥, ⊤)` with parameters `b ≥ 2`
and `t ≥ 1` terminates and computes the exact global symmetric difference `Δ(X, Y)`. -/
theorem runRBSR_correct (OX OY : RSOS α M φ) (sX : OX.State) (sY : OY.State)
    (hsX : OX.Inv sX) (hsY : OY.Inv sY) (fp : RangeAggregate M → F)
    (b t : ℕ) (hb : 2 ≤ b) (ht : 1 ≤ t) (who : Peer)
    (hsound : ∀ l u, SoundSkip φ fp (OX.toFinset sX) (OY.toFinset sY) l u) :
    (runRBSR OX OY sX sY hsX hsY fp b t hb ht who ⊥ ⊤ bot_le).resolvedDiff OX OY sX sY =
      symmDiff (OX.toFinset sX) (OY.toFinset sY) := by
  have hv := runRBSR_valid OX OY sX sY hsX hsY fp b t hb ht who ⊥ ⊤ bot_le
  have hsk := hv.soundSkips hsX hsY hsound
  have hbnds := runRBSR_bounds OX OY sX sY hsX hsY fp b t hb ht who ⊥ ⊤ bot_le
  rw [reconTree_correct hsX hsY (by omega) hv hsk, hbnds.1, hbnds.2, localSymmDiff_bot_top]

end Correctness

end Papers.arxiv_2603_19820
