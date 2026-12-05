module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, John Iacono, Eva
   Rotenberg, Daniel Rutschmann, "Near-Optimal Working-Set Heaps and Dijkstra on Pointer
   Machines", arXiv:2604.24134, https://arxiv.org/abs/2604.24134. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24134.UnionFindModel
import Mathlib.Tactic.Linarith

/-!
# Set-Size-Sensitive Pointer-Machine Union-Find Verification (Lemma 9)

Heap representation `UFRep`, weakest-precondition proofs (`wp_ufMakeSetCode`, `wp_ufLinkCode`,
`wp_ufFindCode`), flat halting `Executes` packaging (`lemma_fast_find`, Lemma 9 `lemm:fast_find`,
`main.tex:529-532`), and a non-degenerate witness (`unionFind_nondegenerate_witness`).

## Main definitions

* `Papers.arxiv_2604_24134.UFRep`: pointer-machine heap invariant for `UFModel`.

## Main results

* `Papers.arxiv_2604_24134.wp_ufMakeSetCode`, `wp_ufLinkCode`, `wp_ufFindCode`: `WP`
  specifications and amortized potential bounds.
* `Papers.arxiv_2604_24134.lemma_fast_find`: Lemma 9 (`lemm:fast_find`, `main.tex:529-532`).
* `Papers.arxiv_2604_24134.unionFind_nondegenerate_witness`: non-degenerate witness.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine UFPM

section UFVerification

variable {α : Type} [LinearOrder α]

/-- `MakeSet()`: allocates a fresh singleton set record in `rUfOut` (`3` instructions). -/
@[expose] def ufMakeSetCode : Code (cmpModel α) pmLayout := pm[
  rUfOut ← new;
  rUfOut[fUfPar] ← rUfOut;
  rUfOut[fUfRank] ← rUfNull ]

/-- `Link(u, v)`: links two distinct roots `rUfX` and `rUfY` by union-by-rank via lockstep walks
over their unary rank lists, storing the surviving root in `rUfOut`. -/
@[expose] def ufLinkCode : Code (cmpModel α) pmLayout := pm[
  rUfA ← rUfX[fUfRank];
  rUfB ← rUfY[fUfRank];
  rUfFlag ← null;
  while rUfA ≠ rUfNull do [
    if rUfB = rUfNull then [
      rUfFlag ← rUfX;
      rUfA ← null ]
    else [
      rUfA ← rUfA[fUfRankNext];
      rUfB ← rUfB[fUfRankNext] ] ];
  if rUfFlag ≠ rUfNull then [
    rUfY[fUfPar] ← rUfX;
    rUfOut ← rUfX ]
  else [
    if rUfB ≠ rUfNull then [
      rUfX[fUfPar] ← rUfY;
      rUfOut ← rUfY ]
    else [
      rUfX[fUfPar] ← rUfY;
      rUfTmp ← new;
      rUfA ← rUfY[fUfRank];
      rUfTmp[fUfRankNext] ← rUfA;
      rUfY[fUfRank] ← rUfTmp;
      rUfOut ← rUfY ] ] ]

/-- `Find(x)`: two-pass path compression from `rUfX`, returning the root in `rUfOut`. -/
@[expose] def ufFindCode : Code (cmpModel α) pmLayout := pm[
  rUfA ← rUfX;
  rUfB ← rUfA[fUfPar];
  while rUfA ≠ rUfB do [
    rUfA ← rUfB;
    rUfB ← rUfA[fUfPar] ];
  rUfOut ← rUfA;
  rUfA ← rUfX;
  while rUfA ≠ rUfOut do [
    rUfB ← rUfA[fUfPar];
    rUfA[fUfPar] ← rUfOut;
    rUfA ← rUfB ] ]

/-- `ufLinkCode` never writes pointer fields other than `fUfPar, fUfRank, fUfRankNext`. -/
theorem notMem_ptrFieldsWritten_ufLink {f : Fin pmLayout.ptrFields}
    (hf : f ≠ UFPM.fUfPar ∧ f ≠ UFPM.fUfRank ∧ f ≠ UFPM.fUfRankNext) :
    f ∉ codePtrFieldsWritten (ufLinkCode (α := α)) := by
  simp [ufLinkCode, hf.1, hf.2.1, hf.2.2]

/-- `ufLinkCode` never writes any data field. -/
theorem notMem_dataFieldsWritten_ufLink (df : Fin pmLayout.dataFields) :
    df ∉ codeDataFieldsWritten (ufLinkCode (α := α)) := by
  simp [ufLinkCode]

/-! ### Pointer-machine heap invariant `UFRep` and `WP` verification -/

/-- Pointer-machine heap representation of a union-find forest `uf : UFModel` on heap `h`. -/
structure UFRep (uf : UFModel) (rankNodes : Finset ℕ)
    (h : List (Record (cmpModel α) pmLayout)) : Prop where
  /-- Size invariant `2 ^ (rank r - 1) ≤ |S(r)|`. -/
  sizeInv : uf.SizeInv
  /-- All element addresses are allocated in `h`. -/
  elems_lt : ∀ x ∈ uf.elems, x < h.length
  /-- All unary rank-list nodes are allocated in `h`. -/
  rankNodes_lt : ∀ w ∈ rankNodes, w < h.length
  /-- Element records and rank-list records are disjoint. -/
  disj : Disjoint uf.elems rankNodes
  /-- Every element's `fUfPar` field matches `uf.par`. -/
  heap_par : ∀ x ∈ uf.elems, heapPtr h x fUfPar = some (uf.par x)
  /-- Every element's `fUfRank` field heads a unary `fUfRankNext` list of length `uf.rank x - 1`
  stored inside `rankNodes`. -/
  heap_rank : ∀ x ∈ uf.elems, ∃ rs : List ℕ,
    rs.length = uf.rank x - 1 ∧
    (∀ w ∈ rs, w ∈ rankNodes) ∧
    LinkedList h fUfRankNext (heapPtr h x fUfRank) rs

/-- `ufMakeSetCode` allocates a fresh singleton set in `3` instructions, adding `52` to
`uf.potential` (amortized `55`), and only appends one record to the heap. -/
theorem wp_ufMakeSetCode {uf : UFModel} {rankNodes : Finset ℕ}
    {x0 : State (cmpModel α) pmLayout}
    (hrep : UFRep uf rankNodes x0.heap) (hnull : x0.ptr rUfNull = none) :
    WP (ufMakeSetCode (α := α)) x0 fun y t =>
      let x := x0.heap.length
      ∃ (hx : x ∉ uf.elems),
        t = 3 ∧
        y.ptr rUfOut = some x ∧
        (∀ r, r ≠ rUfOut → y.ptr r = x0.ptr r) ∧
        UFRep (uf.makeSet x hx) rankNodes y.heap ∧
        t + (uf.makeSet x hx).potential ≤ uf.potential + 55 ∧
        HeapExtendsOutside ∅ x0.heap y.heap := by
  set x := x0.heap.length
  have hx : x ∉ uf.elems := fun hm => Nat.lt_irrefl x (hrep.elems_lt x hm)
  have hx_rn : x ∉ rankNodes := fun hm => Nat.lt_irrefl x (hrep.rankNodes_lt x hm)
  unfold ufMakeSetCode
  refine WP_seq_create ?_
  refine WP_seq_storePtr_val (a := x) (v := some x)
    (by dsimp only; exact ptr_setPtr_self) (by dsimp only; exact ptr_setPtr_self) ?_
  refine WP_storePtr_val (a := x) (v := none)
    (by dsimp only; exact ptr_setPtr_self)
    (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hnull) ?_
  set h0 := x0.heap ++ [Record.blank]
  set h1 := setHeapPtr h0 x fUfPar (some x)
  set h2 := setHeapPtr h1 x fUfRank none
  have hlen2 : h2.length = x + 1 := by simp [h2, h1, h0, x]
  have h2_get_lt (b : ℕ) (hb : b < x) : h2[b]? = x0.heap[b]? := by
    rw [getElem?_setHeapPtr_ne _ (by omega), getElem?_setHeapPtr_ne _ (by omega),
      List.getElem?_append_left hb]
  refine ⟨hx, rfl, by dsimp only; exact ptr_setPtr_self,
    fun r hr => by dsimp only; exact ptr_setPtr_ne hr, ?_,
    by rw [UFModel.potential_makeSet hx]; omega,
    ⟨by rw [hlen2]; omega, fun b hb _ => h2_get_lt b hb⟩⟩
  refine {
    sizeInv := uf.sizeInv_makeSet hrep.sizeInv hx
    elems_lt := fun y hy => by
      rw [hlen2]; rcases Finset.mem_insert.mp hy with rfl | hy'
      · omega
      · exact lt_trans (hrep.elems_lt y hy') (by omega)
    rankNodes_lt := fun w hw => by rw [hlen2]; exact lt_trans (hrep.rankNodes_lt w hw) (by omega)
    disj := Finset.disjoint_insert_left.mpr ⟨hx_rn, hrep.disj⟩
    heap_par := fun y hy => by
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · simp only [UFModel.makeSet_par, Function.update_self, h2]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_setHeapPtr_self h0 (by simp [h0, x]) _ _
      · have hne : y ≠ x := fun h => hx (h ▸ hy')
        simp only [UFModel.makeSet_par, Function.update_of_ne hne]
        rw [heapPtr_congr (h2_get_lt y (hrep.elems_lt y hy'))]
        exact hrep.heap_par y hy'
    heap_rank := fun y hy => by
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · refine ⟨[], by simp, (fun _ h => by cases h), ?_⟩
        have hrk : heapPtr h2 x fUfRank = none :=
          heapPtr_setHeapPtr_self h1 (by simp [h1, h0, x]) _ _
        rw [hrk]; exact LinkedList.nil_none _ _
      · have hne : y ≠ x := fun h => hx (h ▸ hy')
        obtain ⟨rs, hrs_len, hrs_rn, hrs_ll⟩ := hrep.heap_rank y hy'
        refine ⟨rs, by simpa [hne] using hrs_len, hrs_rn, ?_⟩
        rw [heapPtr_congr (h2_get_lt y (hrep.elems_lt y hy'))]
        exact hrs_ll.transport (fun w hw => h2_get_lt w (hrep.rankNodes_lt w (hrs_rn w hw)))
          (by rw [hlen2]; omega) }

/-- Lockstep comparison loop of `ufLinkCode` comparing unary rank lists `as` and `bs` in
`≤ 7 * min as.length bs.length + 7` instructions without modifying the heap. -/
private theorem wp_ufRankCompareLoop {u : ℕ} :
    ∀ (as bs : List ℕ) (x : State (cmpModel α) pmLayout),
      x.ptr rUfNull = none →
      x.ptr rUfX = some u →
      x.ptr rUfFlag = none →
      x.ptr rUfA = as.head? →
      x.ptr rUfB = bs.head? →
      LinkedList x.heap fUfRankNext as.head? as →
      LinkedList x.heap fUfRankNext bs.head? bs →
      WP (.loopUntil (.ptrEq rUfA rUfNull)
          (pm[ if rUfB = rUfNull then [ rUfFlag ← rUfX; rUfA ← null ]
               else [ rUfA ← rUfA[fUfRankNext]; rUfB ← rUfB[fUfRankNext] ] ])) x fun y t =>
        t ≤ 7 * min as.length bs.length + 7 ∧
        y.heap = x.heap ∧
        (∀ r, r ≠ rUfA → r ≠ rUfB → r ≠ rUfFlag → y.ptr r = x.ptr r) ∧
        (bs.length < as.length → y.ptr rUfFlag = some u) ∧
        (as.length < bs.length → y.ptr rUfFlag = none ∧ ∃ b, y.ptr rUfB = some b) ∧
        (as.length = bs.length → y.ptr rUfFlag = none ∧ y.ptr rUfB = none) := by
  intro as
  induction as with
  | nil =>
    intro bs x hnull _ hflag ha hb _ _
    refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, ha, hnull]) ?_
    refine ⟨by omega, rfl, fun _ _ _ _ => rfl, fun h => by simp at h, ?_, ?_⟩
    · intro hlt
      cases bs with
      | nil => simp at hlt
      | cons b bs' => exact ⟨hflag, b, hb⟩
    · intro heq
      cases bs with
      | nil => exact ⟨hflag, hb⟩
      | cons _ _ => simp at heq
  | cons a as' ih =>
    intro bs x hnull hx hflag ha hb hlla hllb
    obtain ⟨_, ha_lt, ha_rest⟩ := hlla.uncons
    have ha_next : heapPtr x.heap a fUfRankNext = as'.head? := ha_rest.head?_eq
    refine Cslib.Program.WP.loopUntil_iter (by simp [pm_simps, ha, hnull]) ?_
    cases bs with
    | nil =>
      refine Cslib.Program.WP.branch_pos (by simp [pm_simps, hb, hnull]) ?_
      refine WP_seq_movePtr_val (v := some u) hx ?_
      refine WP_null ?_
      refine Cslib.Program.WP.loopUntil_exit (by
        simp only [Test.holds_ptrEq, ptr_setPtr_self,
          ptr_setPtr_ne (by decide : rUfNull ≠ rUfA),
          ptr_setPtr_ne (by decide : rUfNull ≠ rUfFlag), hnull]) ?_
      refine ⟨by omega, by simp [State.heap_setPtr],
        fun r h1 h2 h3 => by rw [ptr_setPtr_ne h1, ptr_setPtr_ne h3],
        fun _ => by rw [ptr_setPtr_ne (by decide), ptr_setPtr_self],
        fun h => by simp at h, fun h => by simp at h⟩
    | cons b bs' =>
      obtain ⟨_, hb_lt, hb_rest⟩ := hllb.uncons
      have hb_next : heapPtr x.heap b fUfRankNext = bs'.head? := hb_rest.head?_eq
      refine Cslib.Program.WP.branch_neg (by simp [pm_simps, hb, hnull]) ?_
      refine WP_seq_loadPtr_val (a := a) (v := as'.head?) ha ha_lt ha_next ?_
      refine WP_loadPtr_val (a := b) (v := bs'.head?)
        ((ptr_setPtr_ne (by decide)).trans hb)
        (by simp [State.heap_setPtr, hb_lt]) (by simp [State.heap_setPtr, hb_next]) ?_
      have ha_ll' : LinkedList x.heap fUfRankNext as'.head? as' := by rwa [← ha_rest.head?_eq]
      have hb_ll' : LinkedList x.heap fUfRankNext bs'.head? bs' := by rwa [← hb_rest.head?_eq]
      refine (ih bs' ((x.setPtr rUfA as'.head?).setPtr rUfB bs'.head?)
        (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hnull)
        (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hx)
        (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hflag)
        (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_self])
        ptr_setPtr_self
        (by simp only [State.heap_setPtr]; exact ha_ll')
        (by simp only [State.heap_setPtr]; exact hb_ll')).mono ?_
      rintro y t1 ⟨ht1, hy_heap, hy_reg, hgt, hlt, heq⟩
      simp only [State.heap_setPtr] at hy_heap
      have hmin : min (a :: as').length (b :: bs').length = min as'.length bs'.length + 1 := by
        simp only [List.length_cons]; omega
      refine ⟨by rw [hmin]; omega, hy_heap,
        fun r h1 h2 h3 => by
          rw [hy_reg r h1 h2 h3, ptr_setPtr_ne h2, ptr_setPtr_ne h1],
        fun h => hgt (by simp only [List.length_cons] at h; omega),
        fun h => hlt (by simp only [List.length_cons] at h; omega),
        fun h => heq (by simp only [List.length_cons] at h; omega)⟩

/-- `ufLinkCode` links two distinct roots `u, v ∈ uf.elems` in `≤ 7 * min(r(u), r(v)) + 15`
instructions and amortized `≤ 67 = O(1)` time, returning the surviving root in `rUfOut` and
preserving all records outside `{u, v}`. -/
theorem wp_ufLinkCode {uf : UFModel} {rankNodes : Finset ℕ}
    {x0 : State (cmpModel α) pmLayout} {u v : ℕ}
    (hrep : UFRep uf rankNodes x0.heap) (hnull : x0.ptr rUfNull = none)
    (hu : u ∈ uf.elems) (hv : v ∈ uf.elems) (hru : uf.par u = u) (hrv : uf.par v = v)
    (hne : u ≠ v) (hux : x0.ptr rUfX = some u) (hvy : x0.ptr rUfY = some v) :
    WP (ufLinkCode (α := α)) x0 fun y t =>
      let uf' := uf.link hu hv hru hrv hne
      t ≤ 7 * min (uf.rank u) (uf.rank v) + 15 ∧
      y.ptr rUfOut = some (if uf.rank u > uf.rank v then u else v) ∧
      (∀ r, r ≠ rUfOut → r ≠ rUfA → r ≠ rUfB → r ≠ rUfFlag → r ≠ rUfTmp → y.ptr r = x0.ptr r) ∧
      (∃ rankNodes', UFRep uf' rankNodes' y.heap ∧ rankNodes ⊆ rankNodes' ∧
        ∀ w ∈ rankNodes', w ∈ rankNodes ∨ x0.heap.length ≤ w) ∧
      t + uf'.potential ≤ uf.potential + 67 ∧
      HeapExtendsOutside {u, v} x0.heap y.heap := by
  set uf' := uf.link hu hv hru hrv hne
  obtain ⟨asu, hasu_len, hasu_rn, hasu_ll⟩ := hrep.heap_rank u hu
  obtain ⟨asv, hasv_len, hasv_rn, hasv_ll⟩ := hrep.heap_rank v hv
  have hu_lt := hrep.elems_lt u hu
  have hv_lt := hrep.elems_lt v hv
  have hru_pos := uf.rank_pos u hu
  have hrv_pos := uf.rank_pos v hv
  have hpot : 7 * min (uf.rank u) (uf.rank v) + uf'.potential ≤ uf.potential + 52 :=
    uf.potential_link hu hv hru hrv hne
  unfold ufLinkCode
  refine WP_seq_loadPtr_val (a := u) (v := heapPtr x0.heap u fUfRank) hux hu_lt rfl ?_
  refine WP_seq_loadPtr_val (a := v) (v := heapPtr x0.heap v fUfRank)
    ((ptr_setPtr_ne (by decide)).trans hvy)
    (by simp [State.heap_setPtr, hv_lt]) (by simp [State.heap_setPtr]) ?_
  refine WP_seq_null ?_
  have hasu_ll' : LinkedList x0.heap fUfRankNext asu.head? asu := by rwa [← hasu_ll.head?_eq]
  have hasv_ll' : LinkedList x0.heap fUfRankNext asv.head? asv := by rwa [← hasv_ll.head?_eq]
  refine WP_seq_bind (wp_ufRankCompareLoop (α := α) (u := u) asu asv
    (((x0.setPtr rUfA (heapPtr x0.heap u fUfRank)).setPtr rUfB (heapPtr x0.heap v fUfRank)).setPtr
      rUfFlag none)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
        exact hnull)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
        exact hux)
    ptr_setPtr_self
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_self]
        exact hasu_ll.head?_eq)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_self]; exact hasv_ll.head?_eq)
    (by simp only [State.heap_setPtr]; exact hasu_ll')
    (by simp only [State.heap_setPtr]; exact hasv_ll')) ?_
  rintro x1 t1 ⟨ht1, hx1_heap, hx1_reg, hx1_gt, hx1_lt, hx1_eq⟩
  simp only [State.heap_setPtr] at hx1_heap
  have hx1_null : x1.ptr rUfNull = none := by
    rw [hx1_reg rUfNull (by decide) (by decide) (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hnull
  have hx1_ux : x1.ptr rUfX = some u := by
    rw [hx1_reg rUfX (by decide) (by decide) (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hux
  have hx1_vy : x1.ptr rUfY = some v := by
    rw [hx1_reg rUfY (by decide) (by decide) (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hvy
  have hreg_x1 : ∀ r, r ≠ rUfA → r ≠ rUfB → r ≠ rUfFlag → x1.ptr r = x0.ptr r :=
    fun r h1 h2 h3 => by
    rw [hx1_reg r h1 h2 h3, ptr_setPtr_ne h3, ptr_setPtr_ne h2, ptr_setPtr_ne h1]
  have hmin_eq : min asu.length asv.length = min (uf.rank u) (uf.rank v) - 1 := by omega
  by_cases hgt : uf.rank u > uf.rank v
  · have hflag_u : x1.ptr rUfFlag = some u := hx1_gt (by omega)
    refine Cslib.Program.WP.branch_neg (by simp [pm_simps, hflag_u, hx1_null]) ?_
    refine WP_seq_storePtr_val (a := v) (v := some u) hx1_vy hx1_ux ?_
    refine WP_movePtr_val (v := some u) (by dsimp only; exact hx1_ux) ?_
    set h2 := setHeapPtr x1.heap v fUfPar (some u)
    have hlen2 : h2.length = x0.heap.length := by simp [h2, hx1_heap]
    have ht_bd : 1 + 1 + 2 + (t1 + 1 + 1 + 1) ≤ 7 * min (uf.rank u) (uf.rank v) + 15 := by omega
    refine ⟨ht_bd, by rw [ptr_setPtr_self]; simp only [hgt, ↓reduceIte],
      fun r h1 h2r h3 h4 _ => by rw [ptr_setPtr_ne h1]; dsimp only; exact hreg_x1 r h2r h3 h4,
      ⟨rankNodes, ?_, Finset.Subset.refl _, fun _ hw => Or.inl hw⟩, by omega,
      ⟨by rw [State.heap_setPtr, hlen2], fun b hb hnb => by
        simp only [State.heap_setPtr]
        have hbv : b ≠ v := fun h => hnb (by simp [h])
        rw [getElem?_setHeapPtr_ne _ hbv.symm, hx1_heap]⟩⟩
    have hne_r : uf.rank u ≠ uf.rank v := by omega
    refine {
      sizeInv := uf.sizeInv_link hrep.sizeInv hu hv hru hrv hne
      elems_lt := fun y hy => by rw [State.heap_setPtr, hlen2]; exact hrep.elems_lt y hy
      rankNodes_lt := fun w hw => by rw [State.heap_setPtr, hlen2]; exact hrep.rankNodes_lt w hw
      disj := hrep.disj
      heap_par := fun y hy => by
        simp only [State.heap_setPtr, h2, uf', UFModel.link_par, hgt, ↓reduceIte]
        by_cases hyv : y = v
        · subst hyv; rw [Function.update_self]
          exact heapPtr_setHeapPtr_self x1.heap (by rw [hx1_heap]; exact hv_lt) _ _
        · rw [Function.update_of_ne hyv, heapPtr_setHeapPtr_ne_addr _ hyv, hx1_heap]
          exact hrep.heap_par y hy
      heap_rank := fun y hy => by
        obtain ⟨rs, hlen, hrn, hll⟩ := hrep.heap_rank y hy
        refine ⟨rs, by simpa [uf', hne_r] using hlen, hrn, ?_⟩
        simp only [State.heap_setPtr, h2]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide), hx1_heap]
        exact hll.transport_field (by simp) (fun w _ =>
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _) }
  · by_cases heq : uf.rank u = uf.rank v
    · obtain ⟨hflag_n, hb_n⟩ := hx1_eq (by omega)
      refine Cslib.Program.WP.branch_pos (by simp [pm_simps, hflag_n, hx1_null]) ?_
      refine Cslib.Program.WP.branch_pos (by simp [pm_simps, hb_n, hx1_null]) ?_
      refine WP_seq_storePtr_val (a := u) (v := some v) hx1_ux hx1_vy ?_
      set ha := setHeapPtr x1.heap u fUfPar (some v)
      have hlena : ha.length = x0.heap.length := by simp [ha, hx1_heap]
      refine WP_seq_create ?_
      set nw := x0.heap.length
      have hnw_eq : ha.length = nw := hlena
      have hnw_ne_elem : nw ∉ uf.elems := fun hm => Nat.lt_irrefl nw (hrep.elems_lt nw hm)
      have hnw_ne_rn : nw ∉ rankNodes := fun hm => Nat.lt_irrefl nw (hrep.rankNodes_lt nw hm)
      have hv_rk_a : heapPtr (ha ++ [Record.blank]) v fUfRank = heapPtr x0.heap v fUfRank := by
        rw [heapPtr_append_blank_lt ha (by rw [hlena]; exact hv_lt)]
        simp only [ha]; rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide), hx1_heap]
      refine WP_seq_loadPtr_val (a := v) (v := heapPtr x0.heap v fUfRank)
        (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hx1_vy)
        (by simp [hlena]; omega) hv_rk_a ?_
      refine WP_seq_storePtr_val (a := nw) (v := heapPtr x0.heap v fUfRank)
        (by rw [ptr_setPtr_ne (by decide)]; dsimp only; rw [ptr_setPtr_self, hnw_eq])
        ptr_setPtr_self ?_
      refine WP_seq_storePtr_val (a := v) (v := some nw)
        (by dsimp only; rw [ptr_setPtr_ne (by decide)]; dsimp only
            exact (ptr_setPtr_ne (by decide)).trans hx1_vy)
        (by dsimp only; rw [ptr_setPtr_ne (by decide)]; dsimp only; rw [ptr_setPtr_self, hnw_eq]) ?_
      refine WP_movePtr_val (v := some v)
        (by dsimp only; rw [ptr_setPtr_ne (by decide)]; dsimp only
            exact (ptr_setPtr_ne (by decide)).trans hx1_vy) ?_
      simp only [State.heap_setPtr]
      set hb := setHeapPtr (ha ++ [Record.blank]) nw fUfRankNext (heapPtr x0.heap v fUfRank)
      set hc := setHeapPtr hb v fUfRank (some nw)
      have hlenc : hc.length = nw + 1 := by simp [hc, hb, hlena, nw]
      have ht_bd : 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (t1 + 1 + 1 + 1) ≤
          7 * min (uf.rank u) (uf.rank v) + 15 := by omega
      refine ⟨ht_bd, by rw [ptr_setPtr_self]; simp only [hgt, ↓reduceIte],
        fun r h1 h2r h3 h4 h5 => by
          rw [ptr_setPtr_ne h1]; dsimp only
          rw [ptr_setPtr_ne h2r]; dsimp only; rw [ptr_setPtr_ne h5]; exact hreg_x1 r h2r h3 h4,
        ⟨insert nw rankNodes, ?_, Finset.subset_insert ..,
          fun w hw => (Finset.mem_insert.mp hw).elim (fun h => Or.inr (by omega)) Or.inl⟩, by omega,
        ⟨by rw [hlenc]; omega, fun b hb_lt hnb => by
          have hbu : b ≠ u := fun h => hnb (by simp [h])
          have hbv : b ≠ v := fun h => hnb (by simp [h])
          have hbnw : b ≠ nw := by omega
          rw [getElem?_setHeapPtr_ne _ hbv.symm, getElem?_setHeapPtr_ne _ hbnw.symm,
            List.getElem?_append_left (by rw [hlena]; exact hb_lt),
            getElem?_setHeapPtr_ne _ hbu.symm, hx1_heap]⟩⟩
      refine {
        sizeInv := uf.sizeInv_link hrep.sizeInv hu hv hru hrv hne
        elems_lt := fun y hy => by
          rw [hlenc]; exact lt_trans (hrep.elems_lt y hy) (by omega)
        rankNodes_lt := fun w hw => by
          rw [hlenc]
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · omega
          · exact lt_trans (hrep.rankNodes_lt w hw') (by omega)
        disj := Finset.disjoint_insert_right.mpr ⟨hnw_ne_elem, hrep.disj⟩
        heap_par := fun y hy => by
          simp only [hc, hb, uf', UFModel.link_par, hgt, ↓reduceIte]
          rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
            heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
            heapPtr_append_blank_lt ha (by rw [hlena]; exact hrep.elems_lt y hy)]
          simp only [ha]
          by_cases hyu : y = u
          · subst hyu; rw [Function.update_self]
            exact heapPtr_setHeapPtr_self x1.heap (by rw [hx1_heap]; exact hu_lt) _ _
          · rw [Function.update_of_ne hyu, heapPtr_setHeapPtr_ne_addr _ hyu, hx1_heap]
            exact hrep.heap_par y hy
        heap_rank := fun y hy => by
          have hnext_old (w : ℕ) (hw : w ∈ rankNodes) :
              heapPtr hc w fUfRankNext = heapPtr x0.heap w fUfRankNext := by
            have hw_lt := hrep.rankNodes_lt w hw
            simp only [hc, hb]
            rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
              heapPtr_setHeapPtr_ne_addr _ (by omega),
              heapPtr_append_blank_lt ha (by rw [hlena]; exact hw_lt)]
            simp only [ha]
            rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide), hx1_heap]
          by_cases hyv : y = v
          · subst hyv
            refine ⟨nw :: asv, by simp [uf', heq, hasv_len]; omega,
              fun w hw => by
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact Finset.mem_insert_self ..
                · exact Finset.mem_insert_of_mem (hasv_rn w hw'), ?_⟩
            rw [show heapPtr hc y fUfRank = some nw from
              heapPtr_setHeapPtr_self hb (by simp [hb, hlena]; omega) _ _]
            refine LinkedList.cons (by rw [hlenc]; omega) ?_
            rw [show heapPtr hc nw fUfRankNext = heapPtr x0.heap y fUfRank by
              simp only [hc, hb]
              rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
              exact heapPtr_setHeapPtr_self (ha ++ [Record.blank]) (by simp [hlena, nw]) _ _]
            exact hasv_ll.transport_field (by rw [hlenc]; omega)
              (fun w hw => hnext_old w (hasv_rn w hw))
          · obtain ⟨rs, hlen, hrn, hll⟩ := hrep.heap_rank y hy
            refine ⟨rs, by simp [uf', heq, hyv, hlen],
              fun w hw => Finset.mem_insert_of_mem (hrn w hw), ?_⟩
            have hrk_y : heapPtr hc y fUfRank = heapPtr x0.heap y fUfRank := by
              simp only [hc, hb]
              rw [heapPtr_setHeapPtr_ne_addr _ hyv,
                heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                heapPtr_append_blank_lt ha (by rw [hlena]; exact hrep.elems_lt y hy)]
              simp only [ha]
              rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide), hx1_heap]
            rw [hrk_y]
            exact hll.transport_field (by rw [hlenc]; omega) (fun w hw => hnext_old w (hrn w hw)) }
    · obtain ⟨hflag_n, b, hb_some⟩ := hx1_lt (by omega)
      refine Cslib.Program.WP.branch_pos (by simp [pm_simps, hflag_n, hx1_null]) ?_
      refine Cslib.Program.WP.branch_neg (by simp [pm_simps, hb_some, hx1_null]) ?_
      refine WP_seq_storePtr_val (a := u) (v := some v) hx1_ux hx1_vy ?_
      refine WP_movePtr_val (v := some v) (by dsimp only; exact hx1_vy) ?_
      set h2 := setHeapPtr x1.heap u fUfPar (some v)
      have hlen2 : h2.length = x0.heap.length := by simp [h2, hx1_heap]
      have ht_bd : 1 + 1 + 2 + 1 + (t1 + 1 + 1 + 1) ≤ 7 * min (uf.rank u) (uf.rank v) + 15 := by
        omega
      refine ⟨ht_bd, by rw [ptr_setPtr_self]; simp only [hgt, ↓reduceIte],
        fun r h1 h2r h3 h4 _ => by rw [ptr_setPtr_ne h1]; dsimp only; exact hreg_x1 r h2r h3 h4,
        ⟨rankNodes, ?_, Finset.Subset.refl _, fun _ hw => Or.inl hw⟩, by omega,
        ⟨by rw [State.heap_setPtr, hlen2], fun b' hb' hnb => by
          simp only [State.heap_setPtr]
          have hbu : b' ≠ u := fun h => hnb (by simp [h])
          rw [getElem?_setHeapPtr_ne _ hbu.symm, hx1_heap]⟩⟩
      refine {
        sizeInv := uf.sizeInv_link hrep.sizeInv hu hv hru hrv hne
        elems_lt := fun y hy => by rw [State.heap_setPtr, hlen2]; exact hrep.elems_lt y hy
        rankNodes_lt := fun w hw => by rw [State.heap_setPtr, hlen2]; exact hrep.rankNodes_lt w hw
        disj := hrep.disj
        heap_par := fun y hy => by
          simp only [State.heap_setPtr, h2, uf', UFModel.link_par, hgt, ↓reduceIte]
          by_cases hyu : y = u
          · subst hyu; rw [Function.update_self]
            exact heapPtr_setHeapPtr_self x1.heap (by rw [hx1_heap]; exact hu_lt) _ _
          · rw [Function.update_of_ne hyu, heapPtr_setHeapPtr_ne_addr _ hyu, hx1_heap]
            exact hrep.heap_par y hy
        heap_rank := fun y hy => by
          obtain ⟨rs, hlen, hrn, hll⟩ := hrep.heap_rank y hy
          refine ⟨rs, by simpa [uf', heq] using hlen, hrn, ?_⟩
          simp only [State.heap_setPtr, h2]
          rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide), hx1_heap]
          exact hll.transport_field (by simp) (fun w _ =>
            heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _) }

/-- Pass 1 of `ufFindCode`: follows `fUfPar` along `ps` to `root` in `≤ 4 * ps.length + 1`
instructions without modifying the heap. -/
private theorem wp_ufFindPass1 {uf : UFModel} {rankNodes : Finset ℕ} {root : ℕ}
    (hrt : uf.par root = root) :
    ∀ (ps : List ℕ) (cur : ℕ) (x : State (cmpModel α) pmLayout),
      UFRep uf rankNodes x.heap →
      (∀ v ∈ ps, v ∈ uf.elems ∧ uf.par v ≠ v) →
      (∀ i (hi : i < ps.length),
        uf.par (ps[i]'hi) = if h : i + 1 < ps.length then ps[i + 1]'h else root) →
      (ps = [] → cur = root) →
      (∀ hne : ps ≠ [], ps[0]'(List.length_pos_of_ne_nil hne) = cur) →
      x.ptr rUfA = some cur →
      x.ptr rUfB = some (uf.par cur) →
      WP (.loopUntil (.ptrEq rUfA rUfB) (pm[ rUfA ← rUfB; rUfB ← rUfA[fUfPar] ])) x fun y t =>
        t ≤ 4 * ps.length + 1 ∧
        y.heap = x.heap ∧
        y.ptr rUfA = some root ∧
        (∀ r, r ≠ rUfA → r ≠ rUfB → y.ptr r = x.ptr r) := by
  intro ps
  induction ps with
  | nil =>
    intro cur x _ _ _ hnil _ ha hb
    have hcr := hnil rfl; subst hcr
    refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, ha, hb, hrt]) ?_
    exact ⟨by omega, rfl, ha, fun _ _ _ => rfl⟩
  | cons v vs ih =>
    intro cur x hrep hmem hstep _ hhd ha hb
    have hvc : v = cur := hhd (List.cons_ne_nil v vs)
    subst hvc
    have hv_m := hmem v (List.mem_cons_self ..)
    refine Cslib.Program.WP.loopUntil_iter (by
      simp only [Test.holds_ptrEq, ha, hb, Option.some.injEq]
      exact hv_m.2.symm) ?_
    have hv_next : uf.par v = if h : 0 < vs.length then vs[0]'h else root := by
      have hs := hstep 0 (by simp)
      simpa using hs
    set nxt := uf.par v
    have hnxt_mem : nxt ∈ uf.elems := uf.par_mem v hv_m.1
    refine WP_seq_movePtr_val (v := some nxt) hb ?_
    refine WP_loadPtr_val (a := nxt) (v := some (uf.par nxt)) ptr_setPtr_self
      (by simp [State.heap_setPtr, hrep.elems_lt nxt hnxt_mem])
      (by simp only [State.heap_setPtr]; exact hrep.heap_par nxt hnxt_mem) ?_
    refine (ih nxt ((x.setPtr rUfA (some nxt)).setPtr rUfB (some (uf.par nxt)))
      (by simp only [State.heap_setPtr]; exact hrep)
      (fun w hw => hmem w (List.mem_cons_of_mem v hw))
      (fun i hi => by
        have hs := hstep (i + 1) (by simp only [List.length_cons]; omega)
        simpa [List.getElem_cons_succ] using hs)
      (fun hvs => by rw [hv_next]; simp [hvs])
      (fun hne => by
        have hpos : 0 < vs.length := List.length_pos_of_ne_nil hne
        rw [hv_next]; simp only [hpos, ↓reduceDIte])
      (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_self])
      ptr_setPtr_self).mono ?_
    rintro y t1 ⟨ht1, hy_heap, hy_a, hy_reg⟩
    simp only [State.heap_setPtr] at hy_heap
    exact ⟨by simp only [List.length_cons]; omega, hy_heap, hy_a,
      fun r h1 h2 => by rw [hy_reg r h1 h2, ptr_setPtr_ne h2, ptr_setPtr_ne h1]⟩

/-- Pass 2 of `ufFindCode`: compresses `fUfPar := some root` along every node of `ps` in
`≤ 5 * ps.length + 1` instructions without allocating or touching any non-`fUfPar` field. -/
private theorem wp_ufFindPass2 {root : ℕ} :
    ∀ (ps : List ℕ) (cur : ℕ) (x : State (cmpModel α) pmLayout),
      ps.Nodup →
      (∀ v ∈ ps, v < x.heap.length ∧ v ≠ root) →
      (∀ i (hi : i < ps.length),
        heapPtr x.heap (ps[i]'hi) fUfPar =
          some (if h : i + 1 < ps.length then ps[i + 1]'h else root)) →
      (ps = [] → cur = root) →
      (∀ hne : ps ≠ [], ps[0]'(List.length_pos_of_ne_nil hne) = cur) →
      x.ptr rUfOut = some root →
      x.ptr rUfA = some cur →
      WP (.loopUntil (.ptrEq rUfA rUfOut)
          (pm[ rUfB ← rUfA[fUfPar]; rUfA[fUfPar] ← rUfOut; rUfA ← rUfB ])) x fun y t =>
        t ≤ 5 * ps.length + 1 ∧
        y.heap.length = x.heap.length ∧
        (∀ r, r ≠ rUfA → r ≠ rUfB → y.ptr r = x.ptr r) ∧
        (∀ v ∈ ps, heapPtr y.heap v fUfPar = some root) ∧
        (∀ b, b ∉ ps → y.heap[b]? = x.heap[b]?) ∧
        (∀ b f, f ≠ fUfPar → heapPtr y.heap b f = heapPtr x.heap b f) ∧
        (∀ b df, heapData y.heap b df = heapData x.heap b df) := by
  intro ps
  induction ps with
  | nil =>
    intro cur x _ _ _ hnil _ hout ha
    have hcr := hnil rfl; subst hcr
    refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, ha, hout]) ?_
    exact ⟨by omega, rfl, fun _ _ _ => rfl, (fun _ h => by cases h), fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ => rfl⟩
  | cons v vs ih =>
    intro cur x hnd hlt hstep _ hhd hout ha
    have hvc : v = cur := hhd (List.cons_ne_nil v vs)
    subst hvc
    have ⟨hv_lt, hv_ne_r⟩ := hlt v (List.mem_cons_self ..)
    have hv_not_vs : v ∉ vs := (List.nodup_cons.mp hnd).1
    have hvs_nd : vs.Nodup := (List.nodup_cons.mp hnd).2
    have hv_par : heapPtr x.heap v fUfPar =
        some (if h : 0 < vs.length then vs[0]'h else root) := by
      have hs := hstep 0 (by simp); simpa using hs
    set nxt := if h : 0 < vs.length then vs[0]'h else root
    refine Cslib.Program.WP.loopUntil_iter (by
      simp only [Test.holds_ptrEq, ha, hout, Option.some.injEq]; exact hv_ne_r) ?_
    refine WP_seq_loadPtr_val (a := v) (v := some nxt) ha hv_lt hv_par ?_
    refine WP_seq_storePtr_val (a := v) (v := some root)
      ((ptr_setPtr_ne (by decide)).trans ha) ((ptr_setPtr_ne (by decide)).trans hout) ?_
    refine WP_movePtr_val (v := some nxt) (by dsimp only; exact ptr_setPtr_self) ?_
    set h1 := setHeapPtr x.heap v fUfPar (some root)
    have hlen1 : h1.length = x.heap.length := by simp [h1]
    refine (ih nxt ({ (x.setPtr rUfB (some nxt)) with heap := h1 }.setPtr rUfA (some nxt))
      hvs_nd
      (fun w hw => by
        simp only [State.heap_setPtr, hlen1]; exact hlt w (List.mem_cons_of_mem v hw))
      (fun i hi => by
        simp only [State.heap_setPtr, h1]
        have hne_v : vs[i]'hi ≠ v := fun h => hv_not_vs (h ▸ List.getElem_mem hi)
        rw [heapPtr_setHeapPtr_ne_addr _ hne_v]
        have hs := hstep (i + 1) (by simp only [List.length_cons]; omega)
        simpa [List.getElem_cons_succ] using hs)
      (fun hvs => by simp [nxt, hvs])
      (fun hne => by simp [nxt, List.length_pos_of_ne_nil hne])
      (by rw [ptr_setPtr_ne (by decide)]; dsimp only; exact (ptr_setPtr_ne (by decide)).trans hout)
      ptr_setPtr_self).mono ?_
    rintro y t1 ⟨ht1, hylen, hyreg, hypar, hyoth, hyfld, hydat⟩
    simp only [State.heap_setPtr] at hylen hyoth hyfld hydat
    refine ⟨by simp only [List.length_cons]; omega, hylen.trans hlen1,
      fun r h1r h2r => by
        rw [hyreg r h1r h2r, ptr_setPtr_ne h1r]; dsimp only; exact ptr_setPtr_ne h2r,
      fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw'
        · rw [heapPtr_congr (hyoth w hv_not_vs)]
          exact heapPtr_setHeapPtr_self x.heap hv_lt _ _
        · exact hypar w hw',
      fun b hb => by
        have hbv : b ≠ v := fun h => hb (h ▸ List.mem_cons_self ..)
        have hbvs : b ∉ vs := fun h => hb (List.mem_cons_of_mem v h)
        exact (hyoth b hbvs).trans (getElem?_setHeapPtr_ne _ hbv.symm _ _),
      fun b f hf =>
        (hyfld b f hf).trans (by simp only [h1]; exact heapPtr_setHeapPtr_ne_field _ _ _ hf _),
      fun b df => (hydat b df).trans (by simp [h1])⟩

/-- `ufFindCode` finds `uf.rootOf x` in `rUfOut`, compresses the path to the root
(`findCompressed`), preserves `UFRep` and all set classes `classOf`, runs in amortized
`≤ 30 * Nat.inverseAckermann (uf.classOf x).card + 30 = O(α(|S|))` time, and only modifies
`fUfPar` inside `uf.classOf x`. -/
theorem wp_ufFindCode {uf : UFModel} {rankNodes : Finset ℕ}
    {x0 : State (cmpModel α) pmLayout} {x : ℕ}
    (hrep : UFRep uf rankNodes x0.heap) (hx : x ∈ uf.elems) (hxr : x0.ptr rUfX = some x) :
    WP (ufFindCode (α := α)) x0 fun y t =>
      let uf' := uf.findCompressed hx
      y.ptr rUfOut = some (uf.rootOf x) ∧
      y.heap.length = x0.heap.length ∧
      (∀ r, r ≠ rUfOut → r ≠ rUfA → r ≠ rUfB → y.ptr r = x0.ptr r) ∧
      UFRep uf' rankNodes y.heap ∧
      uf'.elems = uf.elems ∧
      (∀ z ∈ uf.elems, uf'.rootOf z = uf.rootOf z) ∧
      t + uf'.potential ≤ uf.potential + 30 * Nat.inverseAckermann (uf.classOf x).card + 30 ∧
      (∀ b f, f ≠ fUfPar → heapPtr y.heap b f = heapPtr x0.heap b f) ∧
      (∀ b df, heapData y.heap b df = heapData x0.heap b df) ∧
      HeapExtendsOutside {v | v ∈ uf.classOf x} x0.heap y.heap := by
  set ps := Classical.choose (uf.exists_findPath hx)
  obtain ⟨hnd, hmem, hstep, hnil, hhd⟩ := Classical.choose_spec (uf.exists_findPath hx)
  have hrt_x := uf.rootOf_is_root hx
  set uf' := uf.findCompressed hx
  have hpot : 15 * (ps.length + 1) + uf'.potential ≤
      uf.potential + 30 * Nat.inverseAckermann (uf.classOf x).card + 30 :=
    uf.potential_compress hrep.sizeInv hx hnd hmem hstep
  unfold ufFindCode
  refine WP_seq_movePtr_val (v := some x) hxr ?_
  refine WP_seq_loadPtr_val (a := x) (v := some (uf.par x)) ptr_setPtr_self
    (by simp [State.heap_setPtr, hrep.elems_lt x hx])
    (by simp only [State.heap_setPtr]; exact hrep.heap_par x hx) ?_
  refine WP_seq_bind (wp_ufFindPass1 (α := α) hrt_x.2 ps x
    ((x0.setPtr rUfA (some x)).setPtr rUfB (some (uf.par x)))
    (by simp only [State.heap_setPtr]; exact hrep)
    (fun v hv => ⟨(hmem v hv).1, (hmem v hv).2.1⟩)
    hstep
    (fun h0 => by rw [uf.rootOf_self (hnil h0)])
    hhd
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_self])
    ptr_setPtr_self) ?_
  rintro x1 t1 ⟨ht1, hx1_heap, hx1_a, hx1_reg⟩
  simp only [State.heap_setPtr] at hx1_heap
  have hx1_x : x1.ptr rUfX = some x :=
    (hx1_reg rUfX (by decide) (by decide)).trans
      ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hxr))
  refine WP_seq_movePtr_val (v := some (uf.rootOf x)) hx1_a ?_
  refine WP_seq_movePtr_val (v := some x) ((ptr_setPtr_ne (by decide)).trans hx1_x) ?_
  refine (wp_ufFindPass2 (α := α) (root := uf.rootOf x) ps x
    ((x1.setPtr rUfOut (some (uf.rootOf x))).setPtr rUfA (some x))
    hnd
    (fun v hv => by
      simp only [State.heap_setPtr, hx1_heap]
      refine ⟨hrep.elems_lt v (hmem v hv).1, fun h => (hmem v hv).2.1 (h ▸ hrt_x.2)⟩)
    (fun i hi => by
      simp only [State.heap_setPtr, hx1_heap]
      rw [hrep.heap_par _ (hmem _ (List.getElem_mem hi)).1, hstep i hi])
    (fun h0 => by rw [uf.rootOf_self (hnil h0)])
    hhd
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_self])
    ptr_setPtr_self).mono ?_
  rintro y t2 ⟨ht2, hylen, hyreg, hypar, hyoth, hyfld, hydat⟩
  simp only [State.heap_setPtr, hx1_heap] at hylen hyoth hyfld hydat
  refine ⟨(hyreg rUfOut (by decide) (by decide)).trans
      ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self),
    hylen,
    fun r h1 h2 h3 => by
      rw [hyreg r h2 h3, ptr_setPtr_ne h2, ptr_setPtr_ne h1, hx1_reg r h2 h3,
        ptr_setPtr_ne h3, ptr_setPtr_ne h2],
    ?_, rfl, uf.rootOf_findCompressed hx, by omega,
    hyfld, hydat,
    ⟨by omega, fun b _ hnb => hyoth b (fun hm =>
      hnb (Finset.mem_filter.mpr ⟨(hmem b hm).1, (hmem b hm).2.2⟩))⟩⟩
  refine {
    sizeInv := uf.sizeInv_findCompressed hrep.sizeInv hx
    elems_lt := fun v hv => by rw [hylen]; exact hrep.elems_lt v hv
    rankNodes_lt := fun w hw => by rw [hylen]; exact hrep.rankNodes_lt w hw
    disj := hrep.disj
    heap_par := fun v hv => by
      by_cases hvps : v ∈ ps
      · have hvps' : v ∈ Classical.choose (uf.exists_findPath hx) := hvps
        rw [UFModel.par_findCompressed_of_mem hx hvps']
        exact hypar v hvps
      · have hvps' : v ∉ Classical.choose (uf.exists_findPath hx) := hvps
        rw [UFModel.par_findCompressed_of_notMem hx hvps', heapPtr_congr (hyoth v hvps)]
        exact hrep.heap_par v hv
    heap_rank := fun v hv => by
      obtain ⟨rs, hlen, hrn, hll⟩ := hrep.heap_rank v hv
      refine ⟨rs, hlen, hrn, ?_⟩
      rw [hyfld v fUfRank (by decide)]
      exact hll.transport_field (by omega) (fun w _ => hyfld w fUfRankNext (by decide)) }

/-! ### Lemma 9 (`lemm:fast_find`, `main.tex:529-532`) -/

/-- **Lemma 9 (`lemm:fast_find`, `main.tex:529-532`)**: on a comparison-only pointer machine
(`cmpModel α`, `pmLayout`), `ufMakeSetCode`, `ufLinkCode`, and `ufFindCode` maintain a dynamic
disjoint-set partition under local non-negative potential `uf.potential : ℕ` (starting at `0` on
the empty forest) with:

1. `MakeSet`: allocates a fresh singleton set in amortized `≤ 56 = O(1)` instructions.
2. `Link(u, v)`: merges two distinct sets in amortized `≤ 68 = O(1)` instructions.
3. `Find(x)`: returns the current representative `uf.rootOf x` in amortized
   `≤ 30 * Nat.inverseAckermann (uf.classOf x).card + 31 = O(α(|S|))` instructions, where
   `S = uf.classOf x` is the set currently containing `x`. -/
theorem lemma_fast_find :
    -- 0. Empty forest has zero potential
    (∃ (uf0 : UFModel), uf0.elems = ∅ ∧ uf0.potential = 0 ∧
      ∀ h : List (Record (cmpModel α) pmLayout), UFRep uf0 ∅ h) ∧
    -- 1. MakeSet in amortized O(1)
    (∀ (uf : UFModel) (rn : Finset ℕ) (x0 : State (cmpModel α) pmLayout),
      x0.pc = 0 → UFRep uf rn x0.heap → x0.ptr rUfNull = none →
      ∃ (y : State (cmpModel α) pmLayout) (time : ℕ) (hx : x0.heap.length ∉ uf.elems),
        Executes (ufMakeSetCode (α := α)).program x0
          { y with pc := (ufMakeSetCode (α := α)).size } time ∧
        y.ptr rUfOut = some x0.heap.length ∧
        UFRep (uf.makeSet x0.heap.length hx) rn y.heap ∧
        time + (uf.makeSet x0.heap.length hx).potential ≤ uf.potential + 56) ∧
    -- 2. Link(u, v) in amortized O(1)
    (∀ (uf : UFModel) (rn : Finset ℕ) (x0 : State (cmpModel α) pmLayout) (u v : ℕ)
      (hu : u ∈ uf.elems) (hv : v ∈ uf.elems) (hru : uf.par u = u) (hrv : uf.par v = v)
      (hne : u ≠ v),
      x0.pc = 0 → UFRep uf rn x0.heap → x0.ptr rUfNull = none →
      x0.ptr rUfX = some u → x0.ptr rUfY = some v →
      ∃ (y : State (cmpModel α) pmLayout) (time : ℕ) (rn' : Finset ℕ),
        Executes (ufLinkCode (α := α)).program x0
          { y with pc := (ufLinkCode (α := α)).size } time ∧
        y.ptr rUfOut = some (if uf.rank u > uf.rank v then u else v) ∧
        UFRep (uf.link hu hv hru hrv hne) rn' y.heap ∧
        time + (uf.link hu hv hru hrv hne).potential ≤ uf.potential + 68) ∧
    -- 3. Find(x) in amortized O(α(|S|))
    (∀ (uf : UFModel) (rn : Finset ℕ) (x0 : State (cmpModel α) pmLayout) (x : ℕ),
      x0.pc = 0 → UFRep uf rn x0.heap → x ∈ uf.elems → x0.ptr rUfX = some x →
      ∃ (y : State (cmpModel α) pmLayout) (time : ℕ) (uf' : UFModel),
        Executes (ufFindCode (α := α)).program x0
          { y with pc := (ufFindCode (α := α)).size } time ∧
        y.ptr rUfOut = some (uf.rootOf x) ∧
        UFRep uf' rn y.heap ∧
        uf'.elems = uf.elems ∧
        (∀ z ∈ uf.elems, uf'.rootOf z = uf.rootOf z) ∧
        time + uf'.potential ≤
          uf.potential + 30 * Nat.inverseAckermann (uf.classOf x).card + 31) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let uf0 : UFModel := {
      elems := ∅, par := id, rank := fun _ => 1
      par_mem := fun _ h => by simp at h
      rank_pos := fun _ h => by simp at h
      rank_strict := fun _ h => by simp at h }
    refine ⟨uf0, rfl, UFModel.potential_of_elems_empty rfl, fun h => ?_⟩
    exact {
      sizeInv := fun _ h => by simp [uf0] at h
      elems_lt := fun _ h => by simp [uf0] at h
      rankNodes_lt := fun _ h => by simp at h
      disj := Finset.disjoint_empty_left _
      heap_par := fun _ h => by simp [uf0] at h
      heap_rank := fun _ h => by simp [uf0] at h }
  · intro uf rn x0 hpc hrep hnull
    have hwp : WP (ufMakeSetCode (α := α)) x0 fun y t =>
        t ≤ 3 ∧ ∃ (hx : x0.heap.length ∉ uf.elems),
          y.ptr rUfOut = some x0.heap.length ∧
          UFRep (uf.makeSet x0.heap.length hx) rn y.heap ∧
          3 + (uf.makeSet x0.heap.length hx).potential ≤ uf.potential + 55 :=
      (wp_ufMakeSetCode hrep hnull).mono fun y t ⟨hx, ht, hout, _, hrep', hpot, _⟩ =>
        ⟨by omega, hx, hout, hrep', by omega⟩
    obtain ⟨y, hexec, hx, hout, hrep', hpot⟩ := Cslib.Program.WP.exists_execWithin hwp
    obtain ⟨time, htime, hrun⟩ := ExecWithin.executes hexec hpc
    exact ⟨y, time, hx, hrun, hout, hrep', by omega⟩
  · intro uf rn x0 u v hu hv hru hrv hne hpc hrep hnull hux hvy
    let uf' := uf.link hu hv hru hrv hne
    have hwp : WP (ufLinkCode (α := α)) x0 fun y t =>
        t ≤ min (7 * min (uf.rank u) (uf.rank v) + 15) (uf.potential + 67 - uf'.potential) ∧
        y.ptr rUfOut = some (if uf.rank u > uf.rank v then u else v) ∧
        (∃ rn', UFRep uf' rn' y.heap) ∧
        uf'.potential ≤ uf.potential + 67 :=
      (wp_ufLinkCode hrep hnull hu hv hru hrv hne hux hvy).mono
        fun y t ⟨ht, hout, _, ⟨rn', hrep', _, _⟩, hpot, _⟩ => by
          dsimp only [uf'] at hpot ⊢
          exact ⟨by omega, hout, ⟨rn', hrep'⟩, by omega⟩
    obtain ⟨y, hexec, hout, ⟨rn', hrep'⟩, hple⟩ := Cslib.Program.WP.exists_execWithin hwp
    obtain ⟨time, htime, hrun⟩ := ExecWithin.executes hexec hpc
    dsimp only [uf'] at htime hple
    exact ⟨y, time, rn', hrun, hout, hrep', by omega⟩
  · intro uf rn x0 x hpc hrep hx hxr
    let uf' := uf.findCompressed hx
    let B := uf.potential + 30 * Nat.inverseAckermann (uf.classOf x).card + 30
    have hwp : WP (ufFindCode (α := α)) x0 fun y t =>
        t ≤ B - uf'.potential ∧
        y.ptr rUfOut = some (uf.rootOf x) ∧
        UFRep uf' rn y.heap ∧
        uf'.elems = uf.elems ∧
        (∀ z ∈ uf.elems, uf'.rootOf z = uf.rootOf z) ∧
        uf'.potential ≤ B :=
      (wp_ufFindCode hrep hx hxr).mono
        fun y t ⟨hout, _, _, hrep', hel, hrt, hpot, _, _, _⟩ => by
          dsimp only [uf', B] at hpot ⊢
          exact ⟨by omega, hout, hrep', hel, hrt, by omega⟩
    obtain ⟨y, hexec, hout, hrep', hel, hrt, hple⟩ := Cslib.Program.WP.exists_execWithin hwp
    obtain ⟨time, htime, hex⟩ := ExecWithin.executes hexec hpc
    exact ⟨y, time, uf', hex, hout, hrep', hel, hrt, by omega⟩

/-- Non-degenerate joint-hypothesis witness for `lemma_fast_find`: constructs a 2-element merged
set `{u, v}` via `MakeSet`, `MakeSet`, `Link`, and queries `Find(u)` returning `v`. -/
theorem unionFind_nondegenerate_witness :
    ∃ (u v : ℕ) (uf : UFModel) (rn : Finset ℕ) (x : State (cmpModel ℕ) pmLayout),
      u ≠ v ∧ u ∈ uf.elems ∧ v ∈ uf.elems ∧ uf.rootOf u = uf.rootOf v ∧
      UFRep uf rn x.heap := by
  obtain ⟨uf0, _, _, hrep0⟩ := (lemma_fast_find (α := ℕ)).1
  let s0 : State (cmpModel ℕ) pmLayout := ⟨0, fun _ => none, fun _ => ⊤, []⟩
  obtain ⟨s1, _, hu, _, hout1, hrep1, _⟩ :=
    (lemma_fast_find (α := ℕ)).2.1 uf0 ∅ s0 rfl (hrep0 []) rfl
  set u := s0.heap.length
  let s1' : State (cmpModel ℕ) pmLayout :=
    { s1 with pc := 0, ptr := Function.update s1.ptr rUfNull none }
  have hrep1' : UFRep (uf0.makeSet u hu) ∅ s1'.heap := hrep1
  obtain ⟨s2, _, hv, _, hout2, hrep2, _⟩ :=
    (lemma_fast_find (α := ℕ)).2.1 (uf0.makeSet u hu) ∅ s1' rfl hrep1' (by simp [s1'])
  set v := s1'.heap.length
  set uf2 := (uf0.makeSet u hu).makeSet v hv
  have huv : u ≠ v := fun h => hv (h ▸ Finset.mem_insert_self u uf0.elems)
  have hu2 : u ∈ uf2.elems := Finset.mem_insert_of_mem (Finset.mem_insert_self u uf0.elems)
  have hv2 : v ∈ uf2.elems := Finset.mem_insert_self v _
  have hru2 : uf2.par u = u := by simp [uf2, huv]
  have hrv2 : uf2.par v = v := by simp [uf2]
  let s2' : State (cmpModel ℕ) pmLayout :=
    { s2 with pc := 0
              ptr := Function.update (Function.update (Function.update s2.ptr rUfNull none)
                rUfX (some u)) rUfY (some v) }
  obtain ⟨s3, _, rn3, _, _, hrep3, _⟩ :=
    (lemma_fast_find (α := ℕ)).2.2.1 uf2 ∅ s2' u v hu2 hv2 hru2 hrv2 huv rfl hrep2
      (by simp [s2', rUfNull, rUfX, rUfY]) (by simp [s2', rUfX, rUfY]) (by simp [s2', rUfY])
  set uf3 := uf2.link hu2 hv2 hru2 hrv2 huv
  refine ⟨u, v, uf3, rn3, s3, huv, hu2, hv2, ?_, hrep3⟩
  have hfn := uf2.rootOf_link hu2 hv2 hru2 hrv2 huv
  rw [hfn u hu2, hfn v hv2, uf2.rootOf_self hru2, uf2.rootOf_self hrv2]
  simp

/-- `ufMakeSetCode` never writes any data register. -/
theorem notMem_dataDests_ufMakeSet (s : Fin pmLayout.dataRegs) :
    s ∉ (ufMakeSetCode (α := α)).dataDests := by
  simp [ufMakeSetCode, Code.dataDests, Cslib.Program.Code.ops, Op.dataDest]

end UFVerification

end Papers.arxiv_2604_24134
