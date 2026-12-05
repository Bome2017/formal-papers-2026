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

public import Papers.arxiv_2604_24134.IndexTreeWeakFinal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Node Triangular Subdivision & Subtree-Minimum Helper (Lemma 6)

Implements the pointer-machine programs for Lemma 6 (`lemm:tree`, `main.tex:399-406`, subdivision
proof `main.tex:512-513`) of arXiv:2604.24134 and proves the exact `WP` specifications for:
* `updateMinCode`: `O(1)` comparison-only minimum-leaf pointer update (`wp_updateMinCode`).
* `subdivideNodeCode`: `O(deg(u))` in-place triangular subdivision of one internal node `u` into
  `s ≤ Nat.sqrt (2 * deg(u)) + 1` mid-nodes of sizes `1, 2, …, s - 1, r` — using `u[fChild]`
  itself as the unary counter of length `k` — together with `fMinLeaf` computation on every
  mid-node and on `u` (`wp_subdivideNodeCode`).

## Main definitions

* `Papers.arxiv_2604_24134.updateMinCode`: comparison-only `O(1)` minimum-leaf pointer update.
* `Papers.arxiv_2604_24134.subdivideNodeCode`: `O(deg(u))` triangular subdivision & `fMinLeaf`
  pass for one internal node.
* `Papers.arxiv_2604_24134.subdivideAndMinCode`: full `O(m)` bottom-up subdivision & `fMinLeaf`
  pass.
* `Papers.arxiv_2604_24134.buildSubdividedTreeCode`: complete `O(m)` pointer-machine program
  for Lemma 6.
* `Papers.arxiv_2604_24134.MinWitness`: minimum-`dVal` leaf witness over a set `S : Set ℕ`.

## Main results

* `Papers.arxiv_2604_24134.wp_updateMinCode`: `≤ 9`-step `WP` specification of `updateMinCode`.
* `Papers.arxiv_2604_24134.wp_subdivideNodeCode`: `≤ 50 * deg(u) + 6`-step `WP` specification
  of `subdivideNodeCode`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine IndexTreePM

/-! ### Pointer-machine programs for triangular subdivision and bottom-up `fMinLeaf` -/

section Program

variable {α : Type} [LinearOrder α]

/-- Comparison-only minimum-leaf accumulator: updates `rAcc` to `rCand` iff `rCand ≠ null` and
either `rAcc = null` or `rCand[dVal] < rAcc[dVal]`. -/
@[expose] def updateMinCode (rAcc rCand : Fin pmLayout.ptrRegs) :
    Code (cmpModel α) pmLayout := pm[
  if rCand ≠ rNull then [
    if rAcc = rNull then [
      rAcc ← rCand ]
    else [
      d0 := rCand[dVal];
      d1 := rAcc[dVal];
      if cmpLt d0 d1 then [
        rAcc ← rCand ] ] ] ]

/-- Pop one old child `c` from `rChildRem`, attach it to mid-node `rNewChunk`, update `rPrevChunk`
(`midMin`), and advance the unary counter cursor `rScan` along `u[fChild]`. -/
@[expose] def attachSubdivChildCode : Code (cmpModel α) pmLayout := pm[
  rChild ← rChildRem;
  rChildRem ← rChild[fNextSib];
  rChild[fPar] ← rNewChunk;
  rTmp ← rNewChunk[fChild];
  rChild[fNextSib] ← rTmp;
  rNewChunk[fChild] ← rChild;
  rMinCand ← rChild[fMinLeaf];
  ⟪updateMinCode rPrevChunk rMinCand⟫;
  rScan ← rScan[fNextSib];
  if rChildRem = rNull then [ rScan ← null ] ]

/-- Allocate one mid-node `v_k`, prepend it to `rNode[fChild]` (making `rNode[fChild]` have length
`k`), attach up to `k` children from `rChildRem` using `rNode[fChild]` as unary counter, store
`v_k[fMinLeaf]`, and update `rTarget` (`nodeMin`). -/
@[expose] def subdivideChunkCode : Code (cmpModel α) pmLayout := pm[
  rNewChunk ← new;
  rNewChunk[fPar] ← rNode;
  rTmp ← rNode[fChild];
  rNewChunk[fNextSib] ← rTmp;
  rNode[fChild] ← rNewChunk;
  rPrevChunk ← null;
  rScan ← rNode[fChild];
  while rScan ≠ rNull do [ ⟪attachSubdivChildCode (α := α)⟫ ];
  rNewChunk[fMinLeaf] ← rPrevChunk;
  ⟪updateMinCode rTarget rPrevChunk⟫ ]

/-- Triangularly subdivide the child list of internal node `rNode` and compute `rNode[fMinLeaf]`. -/
@[expose] def subdivideNodeCode : Code (cmpModel α) pmLayout := pm[
  rChildRem ← rNode[fChild];
  rNode[fChild] ← rNull;
  rTarget ← null;
  while rChildRem ≠ rNull do [ ⟪subdivideChunkCode (α := α)⟫ ];
  rNode[fMinLeaf] ← rTarget ]

/-- Bottom-up subdivision and `fMinLeaf` pass over `nonSpine` (via `fAux`) then `spine` (via
`fSpinePrev`). -/
@[expose] def subdivideAndMinCode : Code (cmpModel α) pmLayout := pm[
  rRem ← rNonSpineHead;
  while rRem ≠ rNull do [
    rNode ← rRem;
    rRem ← rNode[fAux];
    ⟪subdivideNodeCode (α := α)⟫ ];
  rRem ← rSpineTail;
  while rRem ≠ rNull do [
    rNode ← rRem;
    rRem ← rNode[fSpinePrev];
    ⟪subdivideNodeCode (α := α)⟫ ] ]

/-- Complete `O(m)` pointer-machine program for Lemma 6 (`lemm:tree`) with `MinLeafInv`. -/
@[expose] def buildSubdividedTreeCode : Code (cmpModel α) pmLayout :=
  .seq buildWeakTreeCode subdivideAndMinCode

end Program

/-! ### Semantic minimum-witness helpers and `updateMinCode` specification -/

section SubdivProof

variable {α : Type} [LinearOrder α]

/-- Pure pointer-selection semantics of `updateMinCode`: chooses the smaller `dVal` among two
optional leaf pointers. -/
@[expose] def minOpt (h : List (Record (cmpModel α) pmLayout)) : Pointer → Pointer → Pointer
  | acc, none => acc
  | none, some c => some c
  | some a, some c => if heapData h c dVal < heapData h a dVal then some c else some a

/-- `minOpt` with `none` on the right returns the accumulator. -/
@[simp] theorem minOpt_none_right (h : List (Record (cmpModel α) pmLayout)) (acc : Pointer) :
    minOpt h acc none = acc := rfl

/-- `minOpt` with `none` on the left and `some c` on the right returns `some c`. -/
@[simp] theorem minOpt_none_left (h : List (Record (cmpModel α) pmLayout)) (c : ℕ) :
    minOpt h none (some c) = some c := rfl

/-- `minOpt` on two `some` pointers compares their `dVal` keys. -/
@[simp] theorem minOpt_some_some (h : List (Record (cmpModel α) pmLayout)) (a c : ℕ) :
    minOpt h (some a) (some c) =
      if heapData h c dVal < heapData h a dVal then some c else some a := rfl

/-- `p` witnesses the minimum `dVal` over leaf set `S` in heap `h`. -/
@[expose] def MinWitness (h : List (Record (cmpModel α) pmLayout)) (S : Set ℕ) (p : Pointer) :
    Prop :=
  (S = ∅ → p = none) ∧
  (S.Nonempty → ∃ a, p = some a ∧ a ∈ S ∧ ∀ b ∈ S, heapData h a dVal ≤ heapData h b dVal)

lemma minWitness_empty (h : List (Record (cmpModel α) pmLayout)) : MinWitness h ∅ none :=
  ⟨fun _ => rfl, fun ⟨_, ha⟩ => ha.elim⟩

lemma minWitness_singleton (h : List (Record (cmpModel α) pmLayout)) (a : ℕ) :
    MinWitness h {a} (some a) :=
  ⟨fun hne => absurd (Set.mem_singleton a) (hne ▸ Set.notMem_empty a),
    fun _ => ⟨a, rfl, rfl, fun _ hb => by rw [Set.mem_singleton_iff.mp hb]⟩⟩

lemma minWitness_union {h : List (Record (cmpModel α) pmLayout)} {S₁ S₂ : Set ℕ}
    {p₁ p₂ : Pointer} (h1 : MinWitness h S₁ p₁) (h2 : MinWitness h S₂ p₂) :
    MinWitness h (S₁ ∪ S₂) (minOpt h p₁ p₂) := by
  constructor
  · intro hem
    have h1e : S₁ = ∅ := Set.eq_empty_of_subset Set.subset_union_left hem
    have h2e : S₂ = ∅ := Set.eq_empty_of_subset Set.subset_union_right hem
    rw [h1.1 h1e, h2.1 h2e]; rfl
  · rintro ⟨x, hx⟩
    by_cases hs2 : S₂.Nonempty
    · obtain ⟨a₂, hp₂, ha₂S, hmin₂⟩ := h2.2 hs2
      by_cases hs1 : S₁.Nonempty
      · obtain ⟨a₁, hp₁, ha₁S, hmin₁⟩ := h1.2 hs1
        rw [hp₁, hp₂]; simp only [minOpt]
        split_ifs with hlt
        · refine ⟨a₂, rfl, Or.inr ha₂S, fun b hb => ?_⟩
          rcases hb with hb1 | hb2
          · exact le_trans (le_of_lt hlt) (hmin₁ b hb1)
          · exact hmin₂ b hb2
        · refine ⟨a₁, rfl, Or.inl ha₁S, fun b hb => ?_⟩
          rcases hb with hb1 | hb2
          · exact hmin₁ b hb1
          · exact le_trans (le_of_not_gt hlt) (hmin₂ b hb2)
      · have h1e : S₁ = ∅ := Set.not_nonempty_iff_eq_empty.mp hs1
        rw [h1.1 h1e, hp₂]; simp only [minOpt]
        refine ⟨a₂, rfl, Or.inr ha₂S, fun b hb => ?_⟩
        rcases hb with hb1 | hb2
        · rw [h1e] at hb1; exact hb1.elim
        · exact hmin₂ b hb2
    · have h2e : S₂ = ∅ := Set.not_nonempty_iff_eq_empty.mp hs2
      have hs1 : S₁.Nonempty := by
        rcases hx with hx1 | hx2
        · exact ⟨x, hx1⟩
        · rw [h2e] at hx2; exact hx2.elim
      obtain ⟨a₁, hp₁, ha₁S, hmin₁⟩ := h1.2 hs1
      rw [h2.1 h2e, hp₁]; simp only [minOpt]
      refine ⟨a₁, rfl, Or.inl ha₁S, fun b hb => ?_⟩
      rcases hb with hb1 | hb2
      · exact hmin₁ b hb1
      · rw [h2e] at hb2; exact hb2.elim

lemma minWitness_transport {h₁ h₂ : List (Record (cmpModel α) pmLayout)} {S : Set ℕ} {p : Pointer}
    (hw : MinWitness h₁ S p) (hdat : ∀ a ∈ S, heapData h₂ a dVal = heapData h₁ a dVal) :
    MinWitness h₂ S p :=
  ⟨hw.1, fun hne => by
    obtain ⟨a, hp, haS, hmin⟩ := hw.2 hne
    exact ⟨a, hp, haS, fun b hb => by rw [hdat a haS, hdat b hb]; exact hmin b hb⟩⟩

/-- Exact `WP` specification of `updateMinCode rAcc rCand` in `≤ 9` instructions. -/
theorem wp_updateMinCode {rAcc rCand : Fin pmLayout.ptrRegs}
    {x : State (cmpModel α) pmLayout} (hnull : x.ptr rNull = none)
    (hacc_lt : ∀ a, x.ptr rAcc = some a → a < x.heap.length)
    (hcand_lt : ∀ c, x.ptr rCand = some c → c < x.heap.length) :
    WP (updateMinCode (α := α) rAcc rCand) x fun y t =>
      t ≤ 9 ∧ y.heap = x.heap ∧
      y.ptr rAcc = minOpt x.heap (x.ptr rAcc) (x.ptr rCand) ∧
      ∀ r, r ≠ rAcc → y.ptr r = x.ptr r := by
  unfold updateMinCode
  cases hcand : x.ptr rCand with
  | none =>
    refine Cslib.Program.WP.branch_pos (by simp [pm_simps, hcand, hnull]) ?_
    exact Cslib.Program.WP.skip ⟨by omega, rfl, by simp [minOpt], fun _ _ => rfl⟩
  | some c =>
    have hclt : c < x.heap.length := hcand_lt c hcand
    refine Cslib.Program.WP.branch_neg (by simp [pm_simps, hcand, hnull]) ?_
    cases hacc : x.ptr rAcc with
    | none =>
      refine Cslib.Program.WP.branch_pos (by simp [pm_simps, hacc, hnull]) ?_
      refine WP_movePtr_val (v := some c) hcand ?_
      exact ⟨by omega, rfl, by simp [minOpt], fun r hr => ptr_setPtr_ne hr⟩
    | some a =>
      have halt : a < x.heap.length := hacc_lt a hacc
      refine Cslib.Program.WP.branch_neg (by simp [pm_simps, hacc, hnull]) ?_
      refine WP_seq_loadData_val (v := heapData x.heap c dVal) hcand hclt rfl ?_
      refine WP_seq_loadData_val (v := heapData x.heap a dVal)
        (by rw [State.ptr_setData]; exact hacc)
        (by rw [State.heap_setData]; exact halt)
        (by rw [State.heap_setData]) ?_
      by_cases hlt : heapData x.heap c dVal < heapData x.heap a dVal
      · refine Cslib.Program.WP.branch_pos (by
          simp only [pm_simps, data_setData_ne (by decide : d0 ≠ d1), data_setData_self,
            decide_eq_true_eq]
          exact hlt) ?_
        refine WP_movePtr_val (v := some c) (by simp [State.ptr_setData, hcand]) ?_
        exact ⟨by omega, by simp [State.heap_setPtr, State.heap_setData],
          by simp [minOpt, hlt],
          fun r hr => by simp [ptr_setPtr_ne hr, State.ptr_setData]⟩
      · refine Cslib.Program.WP.branch_neg (by
          simp only [pm_simps, data_setData_ne (by decide : d0 ≠ d1), data_setData_self,
            decide_eq_true_eq]
          exact hlt) ?_
        refine Cslib.Program.WP.skip ?_
        exact ⟨by omega, by simp [State.heap_setData],
          by simp [State.ptr_setData, hacc, minOpt, hlt],
          fun r _ => by simp [State.ptr_setData]⟩

/-! ### Inner loop of `subdivideChunkCode` (`attachSubdivChildCode`) -/

/-- Specification of `while rScan ≠ rNull do [ attachSubdivChildCode ]`: pops
`min scan.length rem.length` children from `rem` (`rChildRem`), prepends them to `mid`
(`rNewChunk`), and folds their `fMinLeaf` into `rPrevChunk`. -/
private theorem wp_attachSubdivLoop {mid : ℕ}
    {subLeaves : ℕ → Set ℕ} :
    ∀ (scan rem acc : List ℕ) (S_acc : Set ℕ) (x0 : State (cmpModel α) pmLayout),
      (rem = [] → scan = []) →
      x0.ptr rNull = none →
      x0.ptr rNewChunk = some mid →
      x0.ptr rChildRem = rem.head? →
      x0.ptr rScan = scan.head? →
      mid < x0.heap.length →
      (∀ c ∈ rem, c ≠ mid ∧ c ∉ scan ∧ c ∉ acc) →
      rem.Nodup →
      LinkedList x0.heap fNextSib rem.head? rem →
      LinkedList x0.heap fNextSib scan.head? scan →
      LinkedList x0.heap fNextSib (heapPtr x0.heap mid fChild) acc →
      MinWitness x0.heap S_acc (x0.ptr rPrevChunk) →
      (∀ a ∈ S_acc, a < x0.heap.length) →
      (∀ c ∈ rem, MinWitness x0.heap (subLeaves c) (heapPtr x0.heap c fMinLeaf)) →
      (∀ c ∈ rem, ∀ a ∈ subLeaves c, a < x0.heap.length) →
      WP (.loopUntil (.ptrEq rScan rNull) (attachSubdivChildCode (α := α))) x0 fun y t =>
        let taken := rem.take scan.length
        let rest := rem.drop scan.length
        t ≤ 22 * taken.length + 2 ∧
        y.heap.length = x0.heap.length ∧
        y.ptr rChildRem = rest.head? ∧
        (∀ r, r ≠ rChild → r ≠ rChildRem → r ≠ rTmp → r ≠ rMinCand → r ≠ rPrevChunk →
          r ≠ rScan → y.ptr r = x0.ptr r) ∧
        LinkedList y.heap fNextSib (heapPtr y.heap mid fChild) (taken.reverse ++ acc) ∧
        (∀ c ∈ taken, heapPtr y.heap c fPar = some mid) ∧
        MinWitness y.heap (S_acc ∪ ⋃ c ∈ taken, subLeaves c) (y.ptr rPrevChunk) ∧
        (∀ b < x0.heap.length, b ≠ mid → b ∉ taken → y.heap[b]? = x0.heap[b]?) ∧
        (∀ b f, f ≠ fPar → f ≠ fChild → f ≠ fNextSib → heapPtr y.heap b f = heapPtr x0.heap b f) ∧
        (∀ b, b ≠ mid → heapPtr y.heap b fChild = heapPtr x0.heap b fChild) ∧
        (∀ f, f ≠ fChild → heapPtr y.heap mid f = heapPtr x0.heap mid f) ∧
        (∀ b df, heapData y.heap b df = heapData x0.heap b df) := by
  intro scan
  induction scan with
  | nil =>
    intro rem acc S_acc x0 _ hnull _ hrem hsc _ _ _ _ _ hch hmin _ _ _
    refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hsc, hnull]) ?_
    refine ⟨by omega, rfl, hrem, fun _ _ _ _ _ _ _ => rfl, by simpa using hch,
      fun _ hc => by simp at hc, by simpa using hmin,
      fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons sc scs ih =>
    intro rem acc S_acc x0 hnil hnull hmid hrem hsc hmid_lt hdisj hrem_nd hrem_ch hsc_ch hch
      hmin hS_lt hrem_min hrem_Slt
    cases rem with
    | nil => exact absurd (hnil rfl) (List.cons_ne_nil _ _)
    | cons c cs =>
      obtain ⟨_, hc_lt, hcs_ch⟩ := hrem_ch.uncons
      have hc_next : heapPtr x0.heap c fNextSib = cs.head? := hcs_ch.head?_eq
      obtain ⟨_, hsc_lt, hscs_ch⟩ := hsc_ch.uncons
      have hsc_next : heapPtr x0.heap sc fNextSib = scs.head? := hscs_ch.head?_eq
      have hc_ne_mid : c ≠ mid := (hdisj c (List.mem_cons_self ..)).1
      have hc_not_scan : c ∉ sc :: scs := (hdisj c (List.mem_cons_self ..)).2.1
      have hc_ne_sc : c ≠ sc := fun heq => hc_not_scan (heq ▸ List.mem_cons_self ..)
      have hc_not_acc : c ∉ acc := (hdisj c (List.mem_cons_self ..)).2.2
      have hc_not_cs : c ∉ cs := (List.nodup_cons.mp hrem_nd).1
      have hcs_nd : cs.Nodup := (List.nodup_cons.mp hrem_nd).2
      refine Cslib.Program.WP.loopUntil_iter (by simp [pm_simps, hsc, hnull]) ?_
      unfold attachSubdivChildCode
      refine WP_seq_movePtr_val (v := some c) hrem ?_
      refine WP_seq_loadPtr_val (v := cs.head?) ptr_setPtr_self
        (by simp [State.heap_setPtr, hc_lt]) (by simp [State.heap_setPtr, hc_next]) ?_
      refine WP_seq_storePtr_val (v := some mid)
        ((ptr_setPtr_ne (by decide : rChild ≠ rChildRem)).trans ptr_setPtr_self)
        ((ptr_setPtr_ne (by decide : rNewChunk ≠ rChildRem)).trans
          ((ptr_setPtr_ne (by decide : rNewChunk ≠ rChild)).trans hmid)) ?_
      refine WP_seq_loadPtr_val (v := heapPtr x0.heap mid fChild)
        (by
          dsimp only
          exact (ptr_setPtr_ne (by decide : rNewChunk ≠ rChildRem)).trans
            ((ptr_setPtr_ne (by decide : rNewChunk ≠ rChild)).trans hmid))
        (by simp [State.heap_setPtr, hmid_lt])
        (by simp only [State.heap_setPtr]
            exact heapPtr_setHeapPtr_ne_addr x0.heap hc_ne_mid.symm _ _ _) ?_
      refine WP_seq_storePtr_val (v := heapPtr x0.heap mid fChild)
        (by rw [ptr_setPtr_ne (by decide : rChild ≠ rTmp)]; dsimp only
            exact (ptr_setPtr_ne (by decide : rChild ≠ rChildRem)).trans ptr_setPtr_self)
        ptr_setPtr_self ?_
      refine WP_seq_storePtr_val (v := some c)
        (by dsimp only; rw [ptr_setPtr_ne (by decide : rNewChunk ≠ rTmp)]; dsimp only
            exact (ptr_setPtr_ne (by decide : rNewChunk ≠ rChildRem)).trans
              ((ptr_setPtr_ne (by decide : rNewChunk ≠ rChild)).trans hmid))
        (by dsimp only; rw [ptr_setPtr_ne (by decide : rChild ≠ rTmp)]; dsimp only
            exact (ptr_setPtr_ne (by decide : rChild ≠ rChildRem)).trans ptr_setPtr_self) ?_
      set h1 := setHeapPtr x0.heap c fPar (some mid)
      set h2 := setHeapPtr h1 c fNextSib (heapPtr x0.heap mid fChild)
      set h3 := setHeapPtr h2 mid fChild (some c)
      have hlen3 : h3.length = x0.heap.length := by simp [h3, h2, h1]
      have h3_other (b : ℕ) (f : Fin pmLayout.ptrFields) (hf1 : f ≠ fPar) (hf2 : f ≠ fChild)
          (hf3 : f ≠ fNextSib) : heapPtr h3 b f = heapPtr x0.heap b f := by
        simp only [h3, h2, h1]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ hf2, heapPtr_setHeapPtr_ne_field _ _ _ hf3,
          heapPtr_setHeapPtr_ne_field _ _ _ hf1]
      have h3_get_ne (b : ℕ) (hbm : b ≠ mid) (hbc : b ≠ c) : h3[b]? = x0.heap[b]? := by
        rw [getElem?_setHeapPtr_ne _ hbm.symm, getElem?_setHeapPtr_ne _ hbc.symm,
          getElem?_setHeapPtr_ne _ hbc.symm]
      have h3_c_par : heapPtr h3 c fPar = some mid := by
        simp only [h3, h2, h1]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_setHeapPtr_self x0.heap hc_lt _ _
      have h3_mid_ch : heapPtr h3 mid fChild = some c :=
        heapPtr_setHeapPtr_self h2 (by simp [h2, h1, hmid_lt]) _ _
      have h3_c_sib : heapPtr h3 c fNextSib = heapPtr x0.heap mid fChild := by
        simp only [h3, h2]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_setHeapPtr_self h1 (by simp [h1, hc_lt]) _ _
      have h3_ch_ne (b : ℕ) (hbm : b ≠ mid) : heapPtr h3 b fChild = heapPtr x0.heap b fChild := by
        simp only [h3, h2, h1]
        rw [heapPtr_setHeapPtr_ne_addr _ hbm, heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
      have h3_mid_other (f : Fin pmLayout.ptrFields) (hf : f ≠ fChild) :
          heapPtr h3 mid f = heapPtr x0.heap mid f := by
        simp only [h3, h2, h1]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ hf, heapPtr_setHeapPtr_ne_addr _ hc_ne_mid.symm,
          heapPtr_setHeapPtr_ne_addr _ hc_ne_mid.symm]
      have h3_sib_ne (b : ℕ) (hbc : b ≠ c) : heapPtr h3 b fNextSib =
        heapPtr x0.heap b fNextSib := by
        simp only [h3, h2, h1]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide), heapPtr_setHeapPtr_ne_addr _ hbc,
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
      have h3_dat (b : ℕ) (df : Fin pmLayout.dataFields) :
          heapData h3 b df = heapData x0.heap b df := by
        simp only [h3, h2, h1, heapData_setHeapPtr]
      -- Load `rMinCand ← rChild[fMinLeaf]`
      refine WP_seq_loadPtr_val (v := heapPtr x0.heap c fMinLeaf)
        (by dsimp only; rw [ptr_setPtr_ne (by decide : rChild ≠ rTmp)]; dsimp only
            exact (ptr_setPtr_ne (by decide : rChild ≠ rChildRem)).trans ptr_setPtr_self)
        (by simp only [State.heap_setPtr, length_setHeapPtr]; exact hc_lt)
        (by simp only [State.heap_setPtr]
            exact h3_other c fMinLeaf (by decide) (by decide) (by decide)) ?_
      -- Run `updateMinCode rPrevChunk rMinCand`
      have hmin_c := hrem_min c (List.mem_cons_self ..)
      have hmin_acc_lt : ∀ a, x0.ptr rPrevChunk = some a → a < x0.heap.length := fun a ha => by
        by_cases hne : S_acc.Nonempty
        · obtain ⟨a', ha', ha'S, _⟩ := hmin.2 hne
          rw [ha, Option.some.injEq] at ha'; subst ha'; exact hS_lt a ha'S
        · have hem := Set.not_nonempty_iff_eq_empty.mp hne
          rw [hmin.1 hem] at ha; cases ha
      have hmin_cand_lt : ∀ a, heapPtr x0.heap c fMinLeaf = some a → a < x0.heap.length :=
        fun a ha => by
          by_cases hne : (subLeaves c).Nonempty
          · obtain ⟨a', ha', ha'S, _⟩ := hmin_c.2 hne
            rw [ha, Option.some.injEq] at ha'; subst ha'
            exact hrem_Slt c (List.mem_cons_self ..) a ha'S
          · have hem := Set.not_nonempty_iff_eq_empty.mp hne
            rw [hmin_c.1 hem] at ha; cases ha
      refine WP_seq_bind (wp_updateMinCode (α := α) (rAcc := rPrevChunk) (rCand := rMinCand)
        (by rw [ptr_setPtr_ne (by decide)]; dsimp only; rw [ptr_setPtr_ne (by decide)]; dsimp only
            rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hnull)
        (fun a ha => by
          rw [ptr_setPtr_ne (by decide)] at ha; dsimp only at ha
          rw [ptr_setPtr_ne (by decide)] at ha; dsimp only at ha
          rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)] at ha
          simp only [State.heap_setPtr, length_setHeapPtr]; exact hmin_acc_lt a ha)
        (fun a ha => by
          rw [ptr_setPtr_self] at ha
          simp only [State.heap_setPtr, length_setHeapPtr]; exact hmin_cand_lt a ha)) ?_
      rintro x1 t1 ⟨ht1, hx1_heap, hx1_prev, hx1_reg⟩
      have hx1_h3 : x1.heap = h3 := by
        rw [hx1_heap]; simp only [State.heap_setPtr, h3, h2, h1]
      have hx1_prev_eq : x1.ptr rPrevChunk =
          minOpt h3 (x0.ptr rPrevChunk) (heapPtr x0.heap c fMinLeaf) := by
        rw [hx1_prev, ← hx1_heap, hx1_h3]; rfl
      have hx1_other (r : Fin pmLayout.ptrRegs) (h1r : r ≠ rPrevChunk) (h2r : r ≠ rMinCand)
          (h3r : r ≠ rTmp) (h4r : r ≠ rChildRem) (h5r : r ≠ rChild) : x1.ptr r = x0.ptr r := by
        rw [hx1_reg r h1r, ptr_setPtr_ne h2r]; dsimp only
        rw [ptr_setPtr_ne h3r]; dsimp only; rw [ptr_setPtr_ne h4r, ptr_setPtr_ne h5r]
      have hx1_rem : x1.ptr rChildRem = cs.head? := by
        rw [hx1_reg rChildRem (by decide), ptr_setPtr_ne (by decide)]; dsimp only
        rw [ptr_setPtr_ne (by decide)]; dsimp only; exact ptr_setPtr_self
      have hx1_sc : x1.ptr rScan = some sc := by
        rw [hx1_other rScan (by decide) (by decide) (by decide) (by decide) (by decide), hsc]; rfl
      -- `rScan ← rScan[fNextSib]`
      refine WP_seq_loadPtr_val (v := scs.head?) hx1_sc (by rw [hx1_h3, hlen3]; exact hsc_lt)
        (by rw [hx1_h3, h3_sib_ne sc hc_ne_sc.symm, hsc_next]) ?_
      -- Build `hch3`, `hmin3`, etc.
      have hch3 : LinkedList h3 fNextSib (heapPtr h3 mid fChild) (c :: acc) := by
        rw [h3_mid_ch]; refine LinkedList.cons (hlen3 ▸ hc_lt) ?_
        rw [h3_c_sib]
        exact hch.transport_field (by rw [hlen3]) (fun b hb =>
          h3_sib_ne b (fun heq => hc_not_acc (heq ▸ hb)))
      have hmin3 : MinWitness h3 (S_acc ∪ subLeaves c) (x1.ptr rPrevChunk) := by
        rw [hx1_prev_eq]
        exact minWitness_union
          (minWitness_transport hmin (fun a _ => h3_dat a dVal))
          (minWitness_transport hmin_c (fun a _ => h3_dat a dVal))
      cases hcs : cs with
      | nil =>
        refine Cslib.Program.WP.branch_pos (by
          simp only [Test.holds_ptrEq, ptr_setPtr_ne (by decide : rChildRem ≠ rScan),
            ptr_setPtr_ne (by decide : rNull ≠ rScan), hx1_rem, hcs,
            hx1_other rNull (by decide) (by decide) (by decide) (by decide) (by decide),
              hnull]; rfl) ?_
        refine WP_null ?_
        refine Cslib.Program.WP.loopUntil_exit (by
          simp only [Test.holds_ptrEq, ptr_setPtr_self,
            ptr_setPtr_ne (by decide : rNull ≠ rScan),
            hx1_other rNull (by decide) (by decide) (by decide) (by decide) (by decide), hnull]) ?_
        simp only [State.heap_setPtr, hx1_h3, List.length_cons, List.take_succ_cons, List.take_nil,
          List.drop_succ_cons, List.drop_nil, List.reverse_singleton, List.singleton_append]
        refine ⟨by omega, hlen3,
          by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), hx1_rem, hcs],
          fun r h1r h2r h3r h4r h5r h6r => by
            rw [ptr_setPtr_ne h6r, ptr_setPtr_ne h6r]
            exact hx1_other r h5r h4r h3r h2r h1r,
          hch3,
          fun b hb => by rw [List.mem_singleton.mp hb]; exact h3_c_par,
          by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
             simpa [Set.biUnion_singleton] using hmin3,
          fun b _ hbm hbc => h3_get_ne b hbm (fun heq => hbc (by simp [heq])),
          h3_other, h3_ch_ne, h3_mid_other, h3_dat⟩
      | cons c2 cs2 =>
        refine Cslib.Program.WP.branch_neg (by
          simp only [Test.holds_ptrEq, ptr_setPtr_ne (by decide : rChildRem ≠ rScan),
            ptr_setPtr_ne (by decide : rNull ≠ rScan), hx1_rem, hcs,
            hx1_other rNull (by decide) (by decide) (by decide) (by decide) (by decide),
              hnull]; simp) ?_
        refine Cslib.Program.WP.skip ?_
        refine (ih (c2 :: cs2) (c :: acc) (S_acc ∪ subLeaves c) (x1.setPtr rScan scs.head?)
          (fun h => nomatch h)
          ((ptr_setPtr_ne (by decide)).trans
            (hx1_other rNull (by decide) (by decide) (by decide) (by decide)
              (by decide) |>.trans hnull))
          ((ptr_setPtr_ne (by decide)).trans
            (hx1_other rNewChunk (by decide) (by decide) (by decide) (by decide)
              (by decide) |>.trans hmid))
          ((ptr_setPtr_ne (by decide)).trans (hx1_rem.trans (by simp [hcs])))
          ptr_setPtr_self
          (by simp only [State.heap_setPtr, hx1_h3, hlen3]; exact hmid_lt)
          (fun w hw => by
            have hw' : w ∈ c :: c2 :: cs2 := List.mem_cons_of_mem c hw
            have hd := hdisj w (hcs ▸ hw')
            refine ⟨hd.1, fun hm => hd.2.1 (List.mem_cons_of_mem sc hm), fun hm => ?_⟩
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact hc_not_cs (hcs ▸ hw)
            · exact hd.2.2 hm')
          (hcs ▸ hcs_nd)
          (by simp only [State.heap_setPtr, hx1_h3]
              have hch2 : LinkedList x0.heap fNextSib (c2 :: cs2).head? (c2 :: cs2) := by
                rw [← hcs, ← hc_next]; exact hcs_ch
              exact hch2.transport_field (by rw [hlen3]) (fun b hb =>
                h3_sib_ne b (fun heq => hc_not_cs (hcs ▸ (heq ▸ hb)))))
          (by simp only [State.heap_setPtr, hx1_h3]
              have hsc2 : LinkedList x0.heap fNextSib scs.head? scs := by
                rw [← hsc_next]; exact hscs_ch
              exact hsc2.transport_field (by rw [hlen3]) (fun b hb =>
                h3_sib_ne b (fun heq => hc_not_scan (heq ▸ List.mem_cons_of_mem sc hb))))
          (by simp only [State.heap_setPtr, hx1_h3]; exact hch3)
          (by simp only [State.heap_setPtr, hx1_h3, ptr_setPtr_ne (by decide : rPrevChunk ≠ rScan)]
              exact hmin3)
          (fun a ha => by
            simp only [State.heap_setPtr, hx1_h3, hlen3]
            rcases ha with ha1 | ha2
            · exact hS_lt a ha1
            · exact hrem_Slt c (List.mem_cons_self ..) a ha2)
          (fun w hw => by
            simp only [State.heap_setPtr, hx1_h3,
              h3_other w fMinLeaf (by decide) (by decide) (by decide)]
            exact minWitness_transport (hrem_min w (List.mem_cons_of_mem c (hcs ▸ hw)))
              (fun a _ => h3_dat a dVal))
          (fun w hw a ha => by
            simp only [State.heap_setPtr, hx1_h3, hlen3]
            exact hrem_Slt w (List.mem_cons_of_mem c (hcs ▸ hw)) a ha)).mono ?_
        rintro y t2 ⟨ht2, hylen, hyrem, hyreg, hych, hypar, hymin, hyheap, hyoth, hychne, hynode,
          hydat⟩
        simp only [State.heap_setPtr, hx1_h3] at hylen hych hyheap hyoth hychne hynode hydat
        simp only [List.length_cons, List.take_succ_cons, List.drop_succ_cons,
          List.reverse_cons, List.append_assoc, List.singleton_append]
        have hunion_eq : (S_acc ∪ subLeaves c) ∪ ⋃ x ∈ (c2 :: cs2).take scs.length, subLeaves x =
            S_acc ∪ ⋃ x ∈ c :: (c2 :: cs2).take scs.length, subLeaves x := by
          ext a; simp [or_assoc]
        refine ⟨by omega, hylen.trans hlen3, hyrem,
          fun r h1r h2r h3r h4r h5r h6r =>
            (hyreg r h1r h2r h3r h4r h5r h6r).trans
              ((ptr_setPtr_ne h6r).trans (hx1_other r h5r h4r h3r h2r h1r)),
          hych,
          fun w hw => by
            rcases List.mem_cons.mp hw with rfl | hw'
            · have hw_nt : w ∉ (c2 :: cs2).take scs.length := fun hm =>
                hc_not_cs (hcs ▸ List.mem_of_mem_take hm)
              have hstep : y.heap[w]? = h3[w]? := hyheap w (hlen3 ▸ hc_lt) hc_ne_mid hw_nt
              rw [heapPtr_congr hstep]; exact h3_c_par
            · exact hypar w hw',
          hunion_eq ▸ hymin,
          fun b hb hbm hbt => by
            have hbc : b ≠ c := fun heq => hbt (by simp [heq])
            have hbnt : b ∉ (c2 :: cs2).take scs.length := fun hm => hbt (List.mem_cons_of_mem c hm)
            exact (hyheap b (hlen3 ▸ hb) hbm hbnt).trans (h3_get_ne b hbm hbc),
          fun b f hf1 hf2 hf3 => (hyoth b f hf1 hf2 hf3).trans (h3_other b f hf1 hf2 hf3),
          fun b hbm => (hychne b hbm).trans (h3_ch_ne b hbm),
          fun f hf => (hynode f hf).trans (h3_mid_other f hf),
          fun b df => (hydat b df).trans (h3_dat b df)⟩

/-! ### Subdivision of one internal node (`subdivideNodeCode`) -/

/-- State invariant during the `while rChildRem ≠ rNull` loop of `subdivideNodeCode` on node `u`:
after `k = mids.length` chunks of sizes `1, 2, …, k` (total `consumed = k * (k + 1) / 2` children
from `cs`), `u[fChild]` stores `mids` and `rChildRem` points to `rem = cs.drop consumed`. -/
private structure SubdivNodeInv (h0 : List (Record (cmpModel α) pmLayout)) (u : ℕ)
    (cs : List ℕ) (subLeaves : ℕ → Set ℕ) (mids : List ℕ) (chunkOf : ℕ → List ℕ)
    (consumed : ℕ) (x : State (cmpModel α) pmLayout) : Prop where
  u_lt : u < h0.length
  h_len_ge : h0.length ≤ x.heap.length
  consumed_le : consumed ≤ cs.length
  mids_nil_of_empty : cs = [] → mids = []
  tri_eq : consumed < cs.length → 2 * consumed = mids.length * (mids.length + 1)
  tri_done : consumed = cs.length → cs ≠ [] →
    ∃ r, 1 ≤ r ∧ r ≤ mids.length ∧ 2 * cs.length = (mids.length - 1) * mids.length + 2 * r
  null_reg : x.ptr rNull = none
  node_reg : x.ptr rNode = some u
  rem_reg : x.ptr rChildRem = (cs.drop consumed).head?
  mids_nodup : mids.Nodup
  mids_fresh : ∀ v ∈ mids, h0.length ≤ v ∧ v < x.heap.length
  u_children : LinkedList x.heap fNextSib (heapPtr x.heap u fChild) mids
  rem_chain : LinkedList x.heap fNextSib (cs.drop consumed).head? (cs.drop consumed)
  mid_par : ∀ v ∈ mids, heapPtr x.heap v fPar = some u
  mid_children : ∀ v ∈ mids, LinkedList x.heap fNextSib (heapPtr x.heap v fChild) (chunkOf v)
  mid_nodup : ∀ v ∈ mids, (chunkOf v).Nodup
  mid_deg : ∀ v ∈ mids, (chunkOf v).length ≤ mids.length
  mid_child_par : ∀ v ∈ mids, ∀ c ∈ chunkOf v, c ∈ cs.take consumed ∧ heapPtr x.heap c fPar = some v
  mid_min : ∀ v ∈ mids, MinWitness x.heap (⋃ c ∈ chunkOf v, subLeaves c) (heapPtr x.heap v fMinLeaf)
  partition : ∀ c ∈ cs.take consumed, ∃! v, v ∈ mids ∧ c ∈ chunkOf v
  target_min : MinWitness x.heap (⋃ c ∈ cs.take consumed, subLeaves c) (x.ptr rTarget)
  rem_min : ∀ c ∈ cs.drop consumed,
    MinWitness x.heap (subLeaves c) (heapPtr x.heap c fMinLeaf)
  other_heap : ∀ b < h0.length, b ≠ u → b ∉ cs.take consumed → x.heap[b]? = h0[b]?
  other_fields : ∀ b < h0.length, ∀ f, f ≠ fPar → f ≠ fChild → f ≠ fNextSib → f ≠ fMinLeaf →
    heapPtr x.heap b f = heapPtr h0 b f
  other_child : ∀ b < h0.length, b ≠ u → heapPtr x.heap b fChild = heapPtr h0 b fChild
  other_minLeaf : ∀ b < h0.length, b ≠ u → heapPtr x.heap b fMinLeaf = heapPtr h0 b fMinLeaf
  u_other_fields : ∀ f, f ≠ fChild → heapPtr x.heap u f = heapPtr h0 u f
  data_eq : ∀ b df, heapData x.heap b df = heapData h0 b df

/-- One iteration of `subdivideChunkCode` on internal node `u`. -/
private theorem wp_subdivideChunkCode {h0 : List (Record (cmpModel α) pmLayout)} {u : ℕ}
    {cs mids : List ℕ} {subLeaves : ℕ → Set ℕ} {chunkOf : ℕ → List ℕ} {consumed : ℕ}
    {x0 : State (cmpModel α) pmLayout}
    (hcs_nd : cs.Nodup) (hcs_lt : ∀ c ∈ cs, c < h0.length) (hu_not_cs : u ∉ cs)
    (hS_lt : ∀ c ∈ cs, ∀ a ∈ subLeaves c, a < h0.length)
    (inv : SubdivNodeInv h0 u cs subLeaves mids chunkOf consumed x0)
    (hlt : consumed < cs.length) :
    WP (subdivideChunkCode (α := α)) x0 fun y t =>
      let k := mids.length + 1
      let taken := (cs.drop consumed).take k
      t ≤ 22 * taken.length + 25 ∧
      (∀ r, r ≠ rNewChunk → r ≠ rTmp → r ≠ rPrevChunk → r ≠ rScan → r ≠ rChild →
        r ≠ rChildRem → r ≠ rMinCand → r ≠ rTarget → y.ptr r = x0.ptr r) ∧
      ∃ chunkOf', SubdivNodeInv h0 u cs subLeaves (x0.heap.length :: mids) chunkOf'
        (consumed + taken.length) y := by
  set k := mids.length + 1
  set rem := cs.drop consumed
  set taken := rem.take k
  set rest := rem.drop k
  set v := x0.heap.length
  have hrem_ne : rem ≠ [] := by
    intro h; have := List.drop_eq_nil_iff.mp h; omega
  have htaken_pos : 1 ≤ taken.length := by
    rw [List.length_take, List.length_drop]; omega
  have htaken_le_k : taken.length ≤ k := List.length_take_le _ _
  have hcons_next : consumed + taken.length ≤ cs.length := by
    rw [List.length_take, List.length_drop]; omega
  have htri0 := inv.tri_eq hlt
  have hu_lt_x : u < x0.heap.length := lt_of_lt_of_le inv.u_lt inv.h_len_ge
  have hu_ne_v : u ≠ v := Nat.ne_of_lt hu_lt_x
  have hv_not_mids : v ∉ mids := fun hm => Nat.lt_irrefl v (inv.mids_fresh v hm).2
  have hv_not_cs : v ∉ cs := fun hm => by
    have := hcs_lt v hm; have := inv.h_len_ge; omega
  -- Step 1: allocate `v`, prepend to `u[fChild]`, initialize `rPrevChunk` and `rScan`
  unfold subdivideChunkCode
  refine WP_seq_create ?_
  refine WP_seq_storePtr_val (v := some u) (by dsimp only; exact ptr_setPtr_self)
    (by dsimp only; exact (ptr_setPtr_ne (by decide : rNode ≠ rNewChunk)).trans inv.node_reg) ?_
  refine WP_seq_loadPtr_val (v := heapPtr x0.heap u fChild)
    (by dsimp only; exact (ptr_setPtr_ne (by decide : rNode ≠ rNewChunk)).trans inv.node_reg)
    (by simp only [length_setHeapPtr, List.length_append, List.length_singleton]; omega)
    (by rw [heapPtr_setHeapPtr_ne_addr _ hu_ne_v]
        exact heapPtr_append_blank_lt x0.heap hu_lt_x fChild) ?_
  refine WP_seq_storePtr_val (v := heapPtr x0.heap u fChild)
    (by rw [ptr_setPtr_ne (by decide : rNewChunk ≠ rTmp)]; dsimp only; exact ptr_setPtr_self)
    ptr_setPtr_self ?_
  refine WP_seq_storePtr_val (v := some v)
    (by dsimp only; rw [ptr_setPtr_ne (by decide : rNode ≠ rTmp)]; dsimp only
        exact (ptr_setPtr_ne (by decide : rNode ≠ rNewChunk)).trans inv.node_reg)
    (by dsimp only; rw [ptr_setPtr_ne (by decide : rNewChunk ≠ rTmp)]; dsimp only
        exact ptr_setPtr_self) ?_
  refine WP_seq_null ?_
  set ha0 := x0.heap ++ [Record.blank]
  set ha1 := setHeapPtr ha0 v fPar (some u)
  set ha2 := setHeapPtr ha1 v fNextSib (heapPtr x0.heap u fChild)
  set ha3 := setHeapPtr ha2 u fChild (some v)
  have hlen3 : ha3.length = v + 1 := by simp [ha3, ha2, ha1, ha0, v]
  have ha3_u_ch : heapPtr ha3 u fChild = some v :=
    heapPtr_setHeapPtr_self ha2 (by simp [ha2, ha1, ha0]; omega) _ _
  have ha3_v_par : heapPtr ha3 v fPar = some u := by
    simp only [ha3, ha2, ha1]
    rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
      heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    exact heapPtr_setHeapPtr_self ha0 (by simp [ha0, v]) _ _
  have ha3_v_sib : heapPtr ha3 v fNextSib = heapPtr x0.heap u fChild := by
    simp only [ha3, ha2]
    rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    exact heapPtr_setHeapPtr_self ha1 (by simp [ha1, ha0, v]) _ _
  have ha3_v_ch : heapPtr ha3 v fChild = none := by
    simp only [ha3, ha2, ha1]
    rw [heapPtr_setHeapPtr_ne_addr _ hu_ne_v.symm,
      heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
      heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    exact heapPtr_append_blank_self x0.heap fChild
  have ha3_get_ne (b : ℕ) (hblt : b < v) (hbu : b ≠ u) : ha3[b]? = x0.heap[b]? := by
    rw [getElem?_setHeapPtr_ne _ hbu.symm, getElem?_setHeapPtr_ne _ (Nat.ne_of_lt hblt).symm,
      getElem?_setHeapPtr_ne _ (Nat.ne_of_lt hblt).symm, List.getElem?_append_left hblt]
  have ha3_ptr_ne (b : ℕ) (hbv : b ≠ v) (f : Fin pmLayout.ptrFields) (hf : b = u → f ≠ fChild) :
      heapPtr ha3 b f = heapPtr x0.heap b f := by
    simp only [ha3, ha2, ha1]
    have hstep1 : heapPtr (setHeapPtr ha2 u fChild (some v)) b f = heapPtr ha2 b f := by
      by_cases hbu : b = u
      · exact heapPtr_setHeapPtr_ne_field ha2 u b (hf hbu) _
      · exact heapPtr_setHeapPtr_ne_addr ha2 hbu _ _ _
    rw [hstep1, heapPtr_setHeapPtr_ne_addr ha1 hbv, heapPtr_setHeapPtr_ne_addr ha0 hbv]
    by_cases hblt : b < v
    · exact heapPtr_append_blank_lt x0.heap hblt f
    · have hb1 : ha0.length ≤ b := by simp [ha0]; omega
      have hb2 : x0.heap.length ≤ b := by omega
      rw [heapPtr_of_getElem?_none (List.getElem?_eq_none hb1),
        heapPtr_of_getElem?_none (List.getElem?_eq_none hb2)]
  have ha3_dat (b : ℕ) (df : Fin pmLayout.dataFields) :
      heapData ha3 b df = if b < v then heapData x0.heap b df else ⊤ := by
    simp only [ha3, ha2, ha1, ha0, heapData_setHeapPtr]
    split_ifs with hlt
    · exact heapData_append_blank_lt x0.heap hlt df
    · by_cases heq : b = v
      · subst heq; exact heapData_append_blank_self x0.heap df
      · have hge : (x0.heap ++ [Record.blank]).length ≤ b := by simp; omega
        exact heapData_of_getElem?_none (List.getElem?_eq_none hge) df
  refine WP_seq_loadPtr_val (v := some v)
    (by rw [ptr_setPtr_ne (by decide : rNode ≠ rPrevChunk)]; dsimp only
        rw [ptr_setPtr_ne (by decide : rNode ≠ rTmp)]; dsimp only
        exact (ptr_setPtr_ne (by decide : rNode ≠ rNewChunk)).trans inv.node_reg)
    (by simp only [State.heap_setPtr]; rw [hlen3]; omega)
    (by simp only [State.heap_setPtr]; exact ha3_u_ch) ?_
  -- Step 2: run `wp_attachSubdivLoop` on `scan = v :: mids` and `rem`
  have hsc_chain : LinkedList ha3 fNextSib (some v) (v :: mids) := by
    refine LinkedList.cons (by rw [hlen3]; omega) ?_
    rw [ha3_v_sib]
    exact inv.u_children.transport_field (by rw [hlen3]; omega) (fun b hb =>
      ha3_ptr_ne b (fun heq => hv_not_mids (heq ▸ hb)) fNextSib (fun _ => by decide))
  have hrem_chain3 : LinkedList ha3 fNextSib rem.head? rem :=
    inv.rem_chain.transport_field (by rw [hlen3]; omega) (fun b hb =>
      ha3_ptr_ne b (fun heq => hv_not_cs (heq ▸ List.mem_of_mem_drop hb)) fNextSib
        (fun _ => by decide))
  have hrem_nd : rem.Nodup := hcs_nd.sublist (List.drop_sublist _ _)
  refine WP_seq_bind (wp_attachSubdivLoop (α := α) (mid := v) (subLeaves := subLeaves)
    (v :: mids) rem [] ∅ _ (fun h => absurd h hrem_ne)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; dsimp only
        rw [ptr_setPtr_ne (by decide)]; dsimp only
        exact (ptr_setPtr_ne (by decide)).trans inv.null_reg)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; dsimp only
        rw [ptr_setPtr_ne (by decide)]; dsimp only; exact ptr_setPtr_self)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; dsimp only
        rw [ptr_setPtr_ne (by decide)]; dsimp only
        exact (ptr_setPtr_ne (by decide)).trans inv.rem_reg)
    ptr_setPtr_self
    (by simp only [State.heap_setPtr]; rw [hlen3]; omega)
    (fun c hc => by
      have hcm := List.mem_of_mem_drop hc
      have hclt := hcs_lt c hcm
      refine ⟨by have := inv.h_len_ge; omega, fun hm => ?_, fun hm => nomatch hm⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · have := inv.h_len_ge; omega
      · have := (inv.mids_fresh c hm').1; omega)
    hrem_nd
    (by simp only [State.heap_setPtr]; exact hrem_chain3)
    (by simp only [State.heap_setPtr]; exact hsc_chain)
    (by simp only [State.heap_setPtr]
        change LinkedList ha3 fNextSib (heapPtr ha3 v fChild) []
        rw [ha3_v_ch]; exact LinkedList.nil_none _ _)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_self]; exact minWitness_empty _)
    (fun _ ha => ha.elim)
    (fun c hc => by
      simp only [State.heap_setPtr]
      change MinWitness ha3 (subLeaves c) (heapPtr ha3 c fMinLeaf)
      rw [ha3_ptr_ne c (fun heq => hv_not_cs (heq ▸ List.mem_of_mem_drop hc)) fMinLeaf
        (fun _ => by decide)]
      exact minWitness_transport (inv.rem_min c hc) (fun a ha => by
        have halt : a < v := lt_of_lt_of_le (hS_lt c (List.mem_of_mem_drop hc) a ha) inv.h_len_ge
        simp [ha3_dat a dVal, halt]))
    (fun c hc a ha => by
      simp only [State.heap_setPtr]; rw [hlen3]
      have := hS_lt c (List.mem_of_mem_drop hc) a ha; have := inv.h_len_ge; omega)) ?_
  rintro x1 t1 ⟨ht1, hx1_len, hx1_rem, hx1_reg, hx1_ch, hx1_par, hx1_min, hx1_heap, hx1_oth,
    hx1_chne, hx1_voth, hx1_dat⟩
  simp only [List.length_cons] at ht1 hx1_rem hx1_par
  simp only [State.heap_setPtr] at hx1_len hx1_oth hx1_chne hx1_voth hx1_dat
  simp only [State.heap_setPtr, List.length_cons] at hx1_heap
  simp only [List.length_cons, List.append_nil] at hx1_ch
  simp only [List.length_cons, Set.empty_union] at hx1_min
  have hx1_len_eq : x1.heap.length = v + 1 := hx1_len.trans hlen3
  have hx1_v_reg : x1.ptr rNewChunk = some v := by
    rw [hx1_reg rNewChunk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; dsimp only
    rw [ptr_setPtr_ne (by decide)]; dsimp only; exact ptr_setPtr_self
  have hx1_null : x1.ptr rNull = none := by
    rw [hx1_reg rNull (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; dsimp only
    rw [ptr_setPtr_ne (by decide)]; dsimp only; exact (ptr_setPtr_ne (by decide)).trans inv.null_reg
  have hx1_targ : x1.ptr rTarget = x0.ptr rTarget := by
    rw [hx1_reg rTarget (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; dsimp only
    rw [ptr_setPtr_ne (by decide)]; dsimp only; exact ptr_setPtr_ne (by decide)
  -- Step 3: `rNewChunk[fMinLeaf] ← rPrevChunk; updateMinCode rTarget rPrevChunk`
  refine WP_seq_storePtr_val (v := x1.ptr rPrevChunk) hx1_v_reg rfl ?_
  set h4 := setHeapPtr x1.heap v fMinLeaf (x1.ptr rPrevChunk)
  have hlen4 : h4.length = v + 1 := by simp [h4, hx1_len_eq]
  have hx1_prev_lt : ∀ a, x1.ptr rPrevChunk = some a → a < h4.length := fun a ha => by
    by_cases hne : (⋃ c ∈ taken, subLeaves c).Nonempty
    · obtain ⟨a', ha', ha'S, _⟩ := hx1_min.2 hne
      rw [ha, Option.some.injEq] at ha'; subst ha'
      simp only [Set.mem_iUnion, exists_prop] at ha'S
      obtain ⟨c, hc, haS⟩ := ha'S
      have := hS_lt c (List.mem_of_mem_drop (List.mem_of_mem_take hc)) a haS
      have := inv.h_len_ge; omega
    · rw [hx1_min.1 (Set.not_nonempty_iff_eq_empty.mp hne)] at ha; cases ha
  have hx1_targ_lt : ∀ a, x1.ptr rTarget = some a → a < h4.length := fun a ha => by
    rw [hx1_targ] at ha
    by_cases hne : (⋃ c ∈ cs.take consumed, subLeaves c).Nonempty
    · obtain ⟨a', ha', ha'S, _⟩ := inv.target_min.2 hne
      rw [ha, Option.some.injEq] at ha'; subst ha'
      simp only [Set.mem_iUnion, exists_prop] at ha'S
      obtain ⟨c, hc, haS⟩ := ha'S
      have := hS_lt c (List.mem_of_mem_take hc) a haS
      have := inv.h_len_ge; omega
    · rw [inv.target_min.1 (Set.not_nonempty_iff_eq_empty.mp hne)] at ha; cases ha
  refine (wp_updateMinCode (α := α) (rAcc := rTarget) (rCand := rPrevChunk)
    (x := { x1 with heap := h4 }) hx1_null hx1_targ_lt hx1_prev_lt).mono ?_
  rintro y t2 ⟨ht2, hy_heap, hy_targ, hy_reg⟩
  have h4_eq : y.heap = h4 := hy_heap
  have htake_eq : cs.take (consumed + taken.length) = cs.take consumed ++ taken := by
    rw [List.take_add]; congr 1
    change rem.take (rem.take k).length = rem.take k
    rw [List.length_take]
    rcases le_or_gt k rem.length with hle | hgt
    · rw [min_eq_left hle]
    · rw [min_eq_right (le_of_lt hgt), List.take_length, List.take_of_length_le (le_of_lt hgt)]
  have hdrop_eq : cs.drop (consumed + taken.length) = rest := by
    rw [← List.drop_drop]
    have hlen_t : taken.length = min k rem.length := List.length_take
    rcases le_or_gt k rem.length with hle | hgt
    · rw [hlen_t, min_eq_left hle]
    · have h1 : rem.drop taken.length = [] :=
        List.drop_eq_nil_iff.mpr (by rw [hlen_t, min_eq_right (le_of_lt hgt)])
      have h2 : rest = [] := List.drop_eq_nil_iff.mpr (le_of_lt hgt)
      exact h1.trans h2.symm
  have htaken_nd : taken.Nodup := hrem_nd.sublist (List.take_sublist _ _)
  have htaken_disj_prev : ∀ c ∈ taken, c ∉ cs.take consumed := fun c hc hm => by
    have hnd := hcs_nd; rw [← List.take_append_drop consumed cs] at hnd
    exact (List.nodup_append.mp hnd).2.2 c hm c (List.mem_of_mem_take hc) rfl
  have htaken_disj_rest : ∀ c ∈ taken, c ∉ rest := fun c hc hm => by
    have hnd := hrem_nd; rw [← List.take_append_drop k rem] at hnd
    exact (List.nodup_append.mp hnd).2.2 c hc c hm rfl
  let chunkOf' := Function.update chunkOf v taken.reverse
  have h4_dat (b : ℕ) (df : Fin pmLayout.dataFields) :
      heapData h4 b df = if b < v then heapData x0.heap b df else ⊤ := by
    simp only [h4, heapData_setHeapPtr]; rw [hx1_dat, ha3_dat]
  have hy_dat_h0 (b : ℕ) (df : Fin pmLayout.dataFields) :
      heapData y.heap b df = if b < v then heapData h0 b df else ⊤ := by
    rw [h4_eq, h4_dat]; split_ifs <;> simp [inv.data_eq]
  have hy_get_old (b : ℕ) (hb : b < h0.length) (hbu : b ≠ u)
      (hb_nt : b ∉ cs.take (consumed + taken.length)) : y.heap[b]? = h0[b]? := by
    have hbv : b ≠ v := by have := inv.h_len_ge; omega
    have hb_prev : b ∉ cs.take consumed := fun hm => hb_nt (by rw [htake_eq]; simp [hm])
    have hb_tk : b ∉ taken := fun hm => hb_nt (by rw [htake_eq]; simp [hm])
    rw [h4_eq]
    have h1 : h4[b]? = x1.heap[b]? := getElem?_setHeapPtr_ne _ hbv.symm _ _
    have h2 : x1.heap[b]? = ha3[b]? :=
      hx1_heap b (by rw [hlen3]; have := inv.h_len_ge; omega) hbv hb_tk
    have h3 : ha3[b]? = x0.heap[b]? := ha3_get_ne b (lt_of_lt_of_le hb inv.h_len_ge) hbu
    exact h1.trans (h2.trans (h3.trans (inv.other_heap b hb hbu hb_prev)))
  refine ⟨by change t1 ≤ 22 * taken.length + 2 at ht1
             change t2 + 1 + t1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≤ 22 * taken.length + 25; omega,
    fun r h1r h2r h3r h4r h5r h6r h7r h8r => by
      rw [hy_reg r h8r, hx1_reg r h5r h6r h2r h7r h3r h4r,
        ptr_setPtr_ne h4r, ptr_setPtr_ne h3r]; dsimp only
      rw [ptr_setPtr_ne h2r]; dsimp only; exact ptr_setPtr_ne h1r,
    chunkOf', {
      u_lt := inv.u_lt, h_len_ge := by rw [h4_eq, hlen4]; have := inv.h_len_ge; omega
      consumed_le := hcons_next
      mids_nil_of_empty := fun hcs0 => by rw [hcs0, List.length_nil] at hlt; omega
      tri_eq := fun hlt' => by
        change consumed + taken.length < cs.length at hlt'
        have hk_le : k ≤ rem.length := by
          by_contra hgt; push Not at hgt
          have : taken.length = rem.length := by rw [List.length_take, min_eq_right (le_of_lt hgt)]
          simp only [rem, List.length_drop] at this; omega
        have htl : taken.length = k := by rw [List.length_take, min_eq_left hk_le]
        rw [List.length_cons, htl]
        have : 2 * (consumed + k) = 2 * consumed + 2 * k := by ring
        rw [this, htri0]; dsimp only [k]; ring
      tri_done := fun heq _ => by
        refine ⟨taken.length, htaken_pos, by simp only [List.length_cons]; exact htaken_le_k, ?_⟩
        rw [← heq, List.length_cons, Nat.add_sub_cancel]
        have : 2 * (consumed + taken.length) = 2 * consumed + 2 * taken.length := by ring
        rw [this, htri0]
      null_reg := by rw [hy_reg rNull (by decide)]; exact hx1_null
      node_reg := by
        rw [hy_reg rNode (by decide),
          hx1_reg rNode (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; dsimp only
        rw [ptr_setPtr_ne (by decide)]; dsimp only
        exact (ptr_setPtr_ne (by decide)).trans inv.node_reg
      rem_reg := by rw [hy_reg rChildRem (by decide), hx1_rem, hdrop_eq]
      mids_nodup := List.nodup_cons.mpr ⟨hv_not_mids, inv.mids_nodup⟩
      mids_fresh := fun w hw => by
        rw [h4_eq, hlen4]
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact ⟨inv.h_len_ge, by omega⟩
        · have := inv.mids_fresh w hw'; exact ⟨this.1, by omega⟩
      u_children := by
        rw [h4_eq]
        have huch : heapPtr h4 u fChild = some v := by
          rw [heapPtr_setHeapPtr_ne_field x1.heap v u (by decide), hx1_chne u hu_ne_v, ha3_u_ch]
        rw [huch]
        refine LinkedList.cons (by rw [hlen4]; omega) ?_
        have hvsib : heapPtr h4 v fNextSib = heapPtr x0.heap u fChild := by
          rw [heapPtr_setHeapPtr_ne_field x1.heap v v (by decide),
            hx1_voth fNextSib (by decide), ha3_v_sib]
        rw [hvsib]
        exact inv.u_children.transport_field (by rw [hlen4]; omega) (fun w hw => by
          have hwv : w ≠ v := fun heq => hv_not_mids (heq ▸ hw)
          have hw_nt : w ∉ taken := fun hm => by
            have := hcs_lt w (List.mem_of_mem_drop (List.mem_of_mem_take hm))
            have := (inv.mids_fresh w hw).1; omega
          have h1 : heapPtr h4 w fNextSib = heapPtr x1.heap w fNextSib :=
            heapPtr_setHeapPtr_ne_field x1.heap v w (by decide) _
          have h2 : heapPtr x1.heap w fNextSib = heapPtr ha3 w fNextSib := by
            have hw_lt3 : w < ha3.length := by rw [hlen3]; have := (inv.mids_fresh w hw).2; omega
            have hstep : x1.heap[w]? = ha3[w]? := hx1_heap w hw_lt3 hwv hw_nt
            exact heapPtr_congr hstep
          rw [h1, h2]
          exact ha3_ptr_ne w hwv fNextSib (fun _ => by decide))
      rem_chain := by
        rw [h4_eq, hdrop_eq]
        have hrc : LinkedList x0.heap fNextSib rest.head? rest := by
          have hgo : ∀ (l : List ℕ) (n : ℕ), LinkedList x0.heap fNextSib l.head? l →
              LinkedList x0.heap fNextSib (l.drop n).head? (l.drop n) := by
            intro l n; induction n generalizing l with
            | zero => intro h; simpa using h
            | succ m ih =>
              cases l with
              | nil => intro _; simp
              | cons hd tl =>
                intro h; obtain ⟨_, _, htl⟩ := h.uncons
                simpa [htl.head?_eq] using ih tl (by rwa [← htl.head?_eq])
          exact hgo rem k inv.rem_chain
        exact hrc.transport_field (by rw [hlen4]; omega) (fun b hb => by
          have hbm : b ∈ cs := List.mem_of_mem_drop (List.mem_of_mem_drop hb)
          have hbv : b ≠ v := fun heq => hv_not_cs (heq ▸ hbm)
          have hbu : b ≠ u := fun heq => hu_not_cs (heq ▸ hbm)
          have hb_nt : b ∉ taken := fun hm => htaken_disj_rest b hm hb
          have h1 : heapPtr h4 b fNextSib = heapPtr x1.heap b fNextSib :=
            heapPtr_setHeapPtr_ne_field x1.heap v b (by decide) _
          have h2 : heapPtr x1.heap b fNextSib = heapPtr ha3 b fNextSib := by
            have hb_lt3 : b < ha3.length := by
              rw [hlen3]; have := hcs_lt b hbm; have := inv.h_len_ge; omega
            have hstep : x1.heap[b]? = ha3[b]? := hx1_heap b hb_lt3 hbv hb_nt
            exact heapPtr_congr hstep
          rw [h1, h2]
          exact ha3_ptr_ne b hbv fNextSib (fun _ => by decide))
      mid_par := fun w hw => by
        rw [h4_eq, heapPtr_setHeapPtr_ne_field x1.heap v w (by decide)]
        rcases List.mem_cons.mp hw with rfl | hw'
        · rw [hx1_voth fPar (by decide), ha3_v_par]
        · have hwv : w ≠ v := fun heq => hv_not_mids (heq ▸ hw')
          have hw_nt : w ∉ taken := fun hm => by
            have := hcs_lt w (List.mem_of_mem_drop (List.mem_of_mem_take hm))
            have := (inv.mids_fresh w hw').1; omega
          have hstep : x1.heap[w]? = ha3[w]? :=
            hx1_heap w (by rw [hlen3]; have := (inv.mids_fresh w hw').2; omega) hwv hw_nt
          rw [heapPtr_congr hstep, ha3_ptr_ne w hwv fPar (fun _ => by decide), inv.mid_par w hw']
      mid_children := fun w hw => by
        rw [h4_eq]
        rcases List.mem_cons.mp hw with rfl | hw'
        · simp only [chunkOf', Function.update_self]
          rw [show heapPtr h4 v fChild = heapPtr x1.heap v fChild from
            heapPtr_setHeapPtr_ne_field x1.heap v v (by decide) _]
          exact hx1_ch.transport_field (by rw [hlen4, hx1_len_eq]) (fun _ _ =>
            heapPtr_setHeapPtr_ne_field x1.heap v _ (by decide) _)
        · have hwv : w ≠ v := fun heq => hv_not_mids (heq ▸ hw')
          simp only [chunkOf', Function.update_of_ne hwv]
          rw [show heapPtr h4 w fChild = heapPtr x1.heap w fChild from
              heapPtr_setHeapPtr_ne_field x1.heap v w (by decide) _,
            hx1_chne w hwv,
            ha3_ptr_ne w hwv fChild (fun hwu => by
              have := inv.u_lt; have := (inv.mids_fresh w hw').1; omega)]
          exact (inv.mid_children w hw').transport_field (by rw [hlen4]; omega) (fun c hc => by
            have hc_prev := (inv.mid_child_par w hw' c hc).1
            have hc_m := List.mem_of_mem_take hc_prev
            have hcv : c ≠ v := fun heq => hv_not_cs (heq ▸ hc_m)
            have hc_nt : c ∉ taken := fun hm => htaken_disj_prev c hm hc_prev
            have hstep : x1.heap[c]? = ha3[c]? :=
              hx1_heap c (by rw [hlen3]; have := hcs_lt c hc_m; have := inv.h_len_ge; omega)
                hcv hc_nt
            rw [heapPtr_setHeapPtr_ne_field x1.heap v c (by decide), heapPtr_congr hstep,
              ha3_ptr_ne c hcv fNextSib (fun _ => by decide)])
      mid_nodup := fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw'
        · simp [chunkOf', List.nodup_reverse.mpr htaken_nd]
        · have hwv : w ≠ v := fun heq => hv_not_mids (heq ▸ hw')
          simp [chunkOf', Function.update_of_ne hwv, inv.mid_nodup w hw']
      mid_deg := fun w hw => by
        rw [List.length_cons]
        rcases List.mem_cons.mp hw with rfl | hw'
        · simp only [chunkOf', Function.update_self, List.length_reverse]; exact htaken_le_k
        · have hwv : w ≠ v := fun heq => hv_not_mids (heq ▸ hw')
          simp only [chunkOf', Function.update_of_ne hwv]
          have := inv.mid_deg w hw'; omega
      mid_child_par := fun w hw c hc => by
        rw [h4_eq, heapPtr_setHeapPtr_ne_field x1.heap v c (by decide)]
        rcases List.mem_cons.mp hw with rfl | hw'
        · simp only [chunkOf', Function.update_self, List.mem_reverse] at hc
          exact ⟨by rw [htake_eq]; exact List.mem_append_right _ hc, hx1_par c hc⟩
        · have hwv : w ≠ v := fun heq => hv_not_mids (heq ▸ hw')
          simp only [chunkOf', Function.update_of_ne hwv] at hc
          obtain ⟨hc_prev, hc_par⟩ := inv.mid_child_par w hw' c hc
          have hc_m := List.mem_of_mem_take hc_prev
          have hcv : c ≠ v := fun heq => hv_not_cs (heq ▸ hc_m)
          have hc_nt : c ∉ taken := fun hm => htaken_disj_prev c hm hc_prev
          refine ⟨by rw [htake_eq]; exact List.mem_append_left _ hc_prev, ?_⟩
          have hstep : x1.heap[c]? = ha3[c]? :=
            hx1_heap c (by rw [hlen3]; have := hcs_lt c hc_m; have := inv.h_len_ge; omega) hcv hc_nt
          rw [heapPtr_congr hstep, ha3_ptr_ne c hcv fPar (fun _ => by decide), hc_par]
      mid_min := fun w hw => by
        rw [h4_eq]
        rcases List.mem_cons.mp hw with rfl | hw'
        · simp only [chunkOf', Function.update_self, List.mem_reverse]
          rw [show heapPtr h4 v fMinLeaf = x1.ptr rPrevChunk from
            heapPtr_setHeapPtr_self x1.heap (by rw [hx1_len_eq]; omega) _ _]
          exact minWitness_transport hx1_min (fun _ _ => by simp [h4])
        · have hwv : w ≠ v := fun heq => hv_not_mids (heq ▸ hw')
          simp only [chunkOf', Function.update_of_ne hwv]
          rw [show heapPtr h4 w fMinLeaf = heapPtr x1.heap w fMinLeaf from
              heapPtr_setHeapPtr_ne_addr x1.heap hwv _ _ _,
            hx1_oth w fMinLeaf (by decide) (by decide) (by decide),
            ha3_ptr_ne w hwv fMinLeaf (fun _ => by decide)]
          exact minWitness_transport (inv.mid_min w hw') (fun a ha => by
            simp only [Set.mem_iUnion, exists_prop] at ha
            obtain ⟨c, hc, haS⟩ := ha
            have halt : a < v := lt_of_lt_of_le
              (hS_lt c (List.mem_of_mem_take (inv.mid_child_par w hw' c hc).1) a haS) inv.h_len_ge
            simp [h4_dat a dVal, halt])
      partition := fun c hc => by
        rw [htake_eq, List.mem_append] at hc
        rcases hc with hc_prev | hc_tk
        · obtain ⟨w, ⟨hwm, hcw⟩, huniq⟩ := inv.partition c hc_prev
          have hwv : w ≠ v := fun heq => hv_not_mids (heq ▸ hwm)
          refine ⟨w, ⟨List.mem_cons_of_mem v hwm, by simpa [chunkOf', Function.update_of_ne hwv]⟩,
            fun w' ⟨hw'm, hcw'⟩ => ?_⟩
          rcases List.mem_cons.mp hw'm with rfl | hw''
          · simp only [chunkOf', Function.update_self, List.mem_reverse] at hcw'
            exact absurd hc_prev (htaken_disj_prev c hcw')
          · have hw'v : w' ≠ v := fun heq => hv_not_mids (heq ▸ hw'')
            simp only [chunkOf', Function.update_of_ne hw'v] at hcw'
            exact huniq w' ⟨hw'', hcw'⟩
        · refine ⟨v, ⟨List.mem_cons_self .., by simp [chunkOf', hc_tk]⟩, fun w' ⟨hw'm, hcw'⟩ => ?_⟩
          rcases List.mem_cons.mp hw'm with rfl | hw''
          · rfl
          · have hw'v : w' ≠ v := fun heq => hv_not_mids (heq ▸ hw'')
            simp only [chunkOf', Function.update_of_ne hw'v] at hcw'
            exact absurd (inv.mid_child_par w' hw'' c hcw').1 (htaken_disj_prev c hc_tk)
      target_min := by
        have hunion : (⋃ c ∈ cs.take (consumed + taken.length), subLeaves c) =
            (⋃ c ∈ cs.take consumed, subLeaves c) ∪ (⋃ c ∈ taken, subLeaves c) := by
          rw [htake_eq]; ext a; simp [or_and_right, exists_or]
        rw [hunion, hy_targ, h4_eq, hx1_targ]
        exact minWitness_union
          (minWitness_transport inv.target_min (fun a ha => by
            simp only [Set.mem_iUnion, exists_prop] at ha
            obtain ⟨c, hc, haS⟩ := ha
            have halt : a < v :=
              lt_of_lt_of_le (hS_lt c (List.mem_of_mem_take hc) a haS) inv.h_len_ge
            simp [h4_dat a dVal, halt]))
          (minWitness_transport hx1_min (fun _ _ => by simp [h4]))
      rem_min := fun c hc => by
        have hcm : c ∈ cs := List.mem_of_mem_drop hc
        have hcv : c ≠ v := fun heq => hv_not_cs (heq ▸ hcm)
        rw [h4_eq, heapPtr_setHeapPtr_ne_addr x1.heap hcv,
          hx1_oth c fMinLeaf (by decide) (by decide) (by decide),
          ha3_ptr_ne c hcv fMinLeaf (fun _ => by decide)]
        exact minWitness_transport (inv.rem_min c (List.mem_of_mem_drop (by rwa [hdrop_eq] at hc)))
          (fun a ha => by
            have halt : a < v := lt_of_lt_of_le (hS_lt c hcm a ha) inv.h_len_ge
            simp [h4_dat a dVal, halt])
      other_heap := hy_get_old
      other_fields := fun b hb f hf1 hf2 hf3 hf4 => by
        have hbv : b ≠ v := by have := inv.h_len_ge; omega
        rw [h4_eq, heapPtr_setHeapPtr_ne_field x1.heap v b hf4, hx1_oth b f hf1 hf2 hf3,
          ha3_ptr_ne b hbv f (fun _ => hf2), inv.other_fields b hb f hf1 hf2 hf3 hf4]
      other_child := fun b hb hbu => by
        have hbv : b ≠ v := by have := inv.h_len_ge; omega
        rw [h4_eq, heapPtr_setHeapPtr_ne_field x1.heap v b (by decide), hx1_chne b hbv,
          ha3_ptr_ne b hbv fChild (fun h => absurd h hbu), inv.other_child b hb hbu]
      other_minLeaf := fun b hb hbu => by
        have hbv : b ≠ v := by have := inv.h_len_ge; omega
        rw [h4_eq, heapPtr_setHeapPtr_ne_addr x1.heap hbv,
          hx1_oth b fMinLeaf (by decide) (by decide) (by decide),
          ha3_ptr_ne b hbv fMinLeaf (fun _ => by decide), inv.other_minLeaf b hb hbu]
      u_other_fields := fun f hf => by
        rw [h4_eq, heapPtr_setHeapPtr_ne_addr x1.heap hu_ne_v]
        have hstep : x1.heap[u]? = ha3[u]? :=
          hx1_heap u (by rw [hlen3]; omega) hu_ne_v (fun hm => hu_not_cs
            (List.mem_of_mem_drop (List.mem_of_mem_take hm)))
        rw [heapPtr_congr hstep, ha3_ptr_ne u hu_ne_v f (fun _ => hf), inv.u_other_fields f hf]
      data_eq := fun b df => by
        -- Wait: `data_eq` on `b ≥ v` is `⊤ = heapData h0 b df` since `h0.length ≤ v ≤ b`!
        rw [hy_dat_h0]
        split_ifs with hblt
        · rfl
        · have hge : h0.length ≤ b := by have := inv.h_len_ge; omega
          exact (heapData_of_getElem?_none (List.getElem?_eq_none hge) df).symm }⟩

/-- Full `while rChildRem ≠ rNull` loop of `subdivideNodeCode`. -/
private theorem wp_subdivideWhile {h0 : List (Record (cmpModel α) pmLayout)} {u : ℕ}
    {cs : List ℕ} {subLeaves : ℕ → Set ℕ}
    (hcs_nd : cs.Nodup) (hcs_lt : ∀ c ∈ cs, c < h0.length) (hu_not_cs : u ∉ cs)
    (hS_lt : ∀ c ∈ cs, ∀ a ∈ subLeaves c, a < h0.length) :
    ∀ (fuel : ℕ) (mids : List ℕ) (chunkOf : ℕ → List ℕ) (consumed : ℕ)
      (x : State (cmpModel α) pmLayout),
      cs.length - consumed ≤ fuel →
      SubdivNodeInv h0 u cs subLeaves mids chunkOf consumed x →
      WP (.loopUntil (.ptrEq rChildRem rNull) (subdivideChunkCode (α := α))) x fun y t =>
        t ≤ 50 * (cs.length - consumed) + 2 ∧
        (∀ r, r ≠ rNewChunk → r ≠ rTmp → r ≠ rPrevChunk → r ≠ rScan → r ≠ rChild →
          r ≠ rChildRem → r ≠ rMinCand → r ≠ rTarget → y.ptr r = x.ptr r) ∧
        ∃ midsFin chunkOfFin,
          SubdivNodeInv h0 u cs subLeaves midsFin chunkOfFin cs.length y := by
  intro fuel
  induction fuel with
  | zero =>
    intro mids chunkOf consumed x hfuel inv
    have heq : consumed = cs.length := by have := inv.consumed_le; omega
    subst heq
    have hrem : x.ptr rChildRem = none := by rw [inv.rem_reg, List.drop_length]; rfl
    refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hrem, inv.null_reg]) ?_
    exact ⟨by omega, fun _ _ _ _ _ _ _ _ _ => rfl, mids, chunkOf, inv⟩
  | succ fuel ih =>
    intro mids chunkOf consumed x hfuel inv
    by_cases hlt : consumed < cs.length
    · have hrem_ne : cs.drop consumed ≠ [] := by
        intro h; have := List.drop_eq_nil_iff.mp h; omega
      have hrem_some : x.ptr rChildRem = some (cs[consumed]'hlt) := by
        rw [inv.rem_reg, List.head?_drop, List.getElem?_eq_getElem hlt]
      refine Cslib.Program.WP.loopUntil_iter (by simp [pm_simps, hrem_some, inv.null_reg]) ?_
      refine (wp_subdivideChunkCode hcs_nd hcs_lt hu_not_cs hS_lt inv hlt).mono ?_
      rintro y t1 ⟨ht1, hreg1, chunkOf1, inv1⟩
      set taken := (cs.drop consumed).take (mids.length + 1)
      have htk_pos : 1 ≤ taken.length := by
        rw [List.length_take, List.length_drop]; omega
      have htk_le : taken.length ≤ cs.length - consumed := by
        rw [List.length_take, List.length_drop]; omega
      refine (ih (x.heap.length :: mids) chunkOf1 (consumed +
        taken.length) y (by omega) inv1).mono ?_
      rintro z t2 ⟨ht2, hreg2, midsFin, chunkOfFin, invFin⟩
      exact ⟨by omega,
        fun r h1 h2 h3 h4 h5 h6 h7 h8 =>
          (hreg2 r h1 h2 h3 h4 h5 h6 h7 h8).trans (hreg1 r h1 h2 h3 h4 h5 h6 h7 h8),
        midsFin, chunkOfFin, invFin⟩
    · have heq : consumed = cs.length := by have := inv.consumed_le; omega
      subst heq
      have hrem : x.ptr rChildRem = none := by rw [inv.rem_reg, List.drop_length]; rfl
      refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hrem, inv.null_reg]) ?_
      exact ⟨by omega, fun _ _ _ _ _ _ _ _ _ => rfl, mids, chunkOf, inv⟩

/-- Complete `WP` specification of `subdivideNodeCode` on one internal node `u`. -/
theorem wp_subdivideNodeCode {u : ℕ} {cs : List ℕ} {subLeaves : ℕ → Set ℕ}
    {x0 : State (cmpModel α) pmLayout}
    (hnull : x0.ptr rNull = none) (hnode : x0.ptr rNode = some u) (hu_lt : u < x0.heap.length)
    (hcs_nd : cs.Nodup) (hcs_lt : ∀ c ∈ cs, c < x0.heap.length) (hu_not_cs : u ∉ cs)
    (hch : LinkedList x0.heap fNextSib (heapPtr x0.heap u fChild) cs)
    (hmin : ∀ c ∈ cs, MinWitness x0.heap (subLeaves c) (heapPtr x0.heap c fMinLeaf))
    (hS_lt : ∀ c ∈ cs, ∀ a ∈ subLeaves c, a < x0.heap.length) :
    WP (subdivideNodeCode (α := α)) x0 fun y t =>
      t ≤ 50 * cs.length + 6 ∧
      x0.heap.length ≤ y.heap.length ∧
      (∀ r, r ≠ rNewChunk → r ≠ rTmp → r ≠ rPrevChunk → r ≠ rScan → r ≠ rChild →
        r ≠ rChildRem → r ≠ rMinCand → r ≠ rTarget → y.ptr r = x0.ptr r) ∧
      ∃ (mids : List ℕ) (chunkOf : ℕ → List ℕ),
        mids.Nodup ∧
        (∀ v ∈ mids, x0.heap.length ≤ v ∧ v < y.heap.length) ∧
        mids.length ≤ (if cs = [] then 0 else Nat.sqrt (2 * cs.length) + 1) ∧
        LinkedList y.heap fNextSib (heapPtr y.heap u fChild) mids ∧
        (∀ v ∈ mids, heapPtr y.heap v fPar = some u) ∧
        (∀ v ∈ mids, LinkedList y.heap fNextSib (heapPtr y.heap v fChild) (chunkOf v)) ∧
        (∀ v ∈ mids, (chunkOf v).Nodup) ∧
        (∀ v ∈ mids, (chunkOf v).length ≤ mids.length) ∧
        (∀ v ∈ mids, ∀ c ∈ chunkOf v, c ∈ cs ∧ heapPtr y.heap c fPar = some v) ∧
        (∀ v ∈ mids, MinWitness y.heap (⋃ c ∈ chunkOf v, subLeaves c) (heapPtr y.heap v fMinLeaf)) ∧
        (∀ c ∈ cs, ∃! v, v ∈ mids ∧ c ∈ chunkOf v) ∧
        MinWitness y.heap (⋃ c ∈ cs, subLeaves c) (heapPtr y.heap u fMinLeaf) ∧
        (∀ b < x0.heap.length, b ≠ u → b ∉ cs → y.heap[b]? = x0.heap[b]?) ∧
        (∀ b < x0.heap.length, ∀ f, f ≠ fPar → f ≠ fChild → f ≠ fNextSib → f ≠ fMinLeaf →
          heapPtr y.heap b f = heapPtr x0.heap b f) ∧
        (∀ b < x0.heap.length, b ≠ u → heapPtr y.heap b fChild = heapPtr x0.heap b fChild) ∧
        (∀ b < x0.heap.length, b ≠ u → heapPtr y.heap b fMinLeaf = heapPtr x0.heap b fMinLeaf) ∧
        (∀ f, f ≠ fChild → f ≠ fMinLeaf → heapPtr y.heap u f = heapPtr x0.heap u f) ∧
        (∀ b df, heapData y.heap b df = heapData x0.heap b df) := by
  unfold subdivideNodeCode
  refine WP_seq_loadPtr_val (v := heapPtr x0.heap u fChild) hnode hu_lt rfl ?_
  refine WP_seq_storePtr_val (v := none)
    ((ptr_setPtr_ne (by decide : rNode ≠ rChildRem)).trans hnode)
    ((ptr_setPtr_ne (by decide : rNull ≠ rChildRem)).trans hnull) ?_
  refine WP_seq_null ?_
  refine WP_seq_bind (wp_subdivideWhile hcs_nd hcs_lt hu_not_cs hS_lt cs.length [] (fun _ => []) 0 _
    (by omega) {
      u_lt := hu_lt, h_len_ge := by simp [State.heap_setPtr]
      consumed_le := Nat.zero_le _
      mids_nil_of_empty := fun _ => rfl
      tri_eq := fun _ => rfl
      tri_done := fun heq hne => absurd (List.eq_nil_of_length_eq_zero heq.symm) hne
      null_reg := by
        rw [ptr_setPtr_ne (by decide)]; dsimp only; exact (ptr_setPtr_ne (by decide)).trans hnull
      node_reg := by
        rw [ptr_setPtr_ne (by decide)]; dsimp only; exact (ptr_setPtr_ne (by decide)).trans hnode
      rem_reg := by
        rw [ptr_setPtr_ne (by decide)]; dsimp only; rw [ptr_setPtr_self, List.drop_zero]
        exact hch.head?_eq
      mids_nodup := List.nodup_nil
      mids_fresh := fun _ h => nomatch h
      u_children := by
        simp only [State.heap_setPtr]
        rw [heapPtr_setHeapPtr_self x0.heap hu_lt]; exact LinkedList.nil_none _ _
      rem_chain := by
        simp only [State.heap_setPtr, List.drop_zero]
        have hc0 := hch; rw [hc0.head?_eq] at hc0
        exact hc0.transport_field (by simp) (fun b _ =>
          heapPtr_setHeapPtr_ne_field x0.heap u b (by decide) _)
      mid_par := fun _ h => nomatch h
      mid_children := fun _ h => nomatch h
      mid_nodup := fun _ h => nomatch h
      mid_deg := fun _ h => nomatch h
      mid_child_par := fun _ h => nomatch h
      mid_min := fun _ h => nomatch h
      partition := fun _ h => by simp at h
      target_min := by rw [ptr_setPtr_self]; simpa using minWitness_empty _
      rem_min := fun c hc => by
        simp only [List.drop_zero] at hc
        simp only [State.heap_setPtr]
        rw [heapPtr_setHeapPtr_ne_field x0.heap u c (by decide)]
        exact minWitness_transport (hmin c hc) (fun _ _ => by simp)
      other_heap := fun b _ hbu _ => by
        simp only [State.heap_setPtr]; exact getElem?_setHeapPtr_ne _ hbu.symm _ _
      other_fields := fun b _ f _ hf2 _ _ => by
        simp only [State.heap_setPtr]; exact heapPtr_setHeapPtr_ne_field x0.heap u b hf2 _
      other_child := fun b _ hbu => by
        simp only [State.heap_setPtr]; exact heapPtr_setHeapPtr_ne_addr x0.heap hbu _ _ _
      other_minLeaf := fun b _ _ => by
        simp only [State.heap_setPtr]; exact heapPtr_setHeapPtr_ne_field x0.heap u b (by decide) _
      u_other_fields := fun f hf => by
        simp only [State.heap_setPtr]; exact heapPtr_setHeapPtr_ne_field x0.heap u u hf _
      data_eq := fun _ _ => by simp only [State.heap_setPtr, heapData_setHeapPtr] }) ?_
  rintro x1 t1 ⟨ht1, hreg1, midsFin, chunkOfFin, invFin⟩
  refine WP_storePtr_val (v := x1.ptr rTarget) invFin.node_reg rfl ?_
  set hf := setHeapPtr x1.heap u fMinLeaf (x1.ptr rTarget)
  have hlenf : hf.length = x1.heap.length := by simp [hf]
  have hu_lt_x1 : u < x1.heap.length := lt_of_lt_of_le invFin.u_lt invFin.h_len_ge
  have hu_not_mids : u ∉ midsFin := fun hm => by
    have := (invFin.mids_fresh u hm).1; omega
  have hmids_bound : midsFin.length ≤ (if cs = [] then 0 else Nat.sqrt (2 * cs.length) + 1) := by
    split_ifs with hcs0
    · rw [invFin.mids_nil_of_empty hcs0]; simp
    · obtain ⟨r, hr1, hrs, htri⟩ := invFin.tri_done rfl hcs0
      exact triangular_chunk_bound (by omega) hr1 htri
  refine ⟨by omega, by rw [hlenf]; exact invFin.h_len_ge,
    fun r h1 h2 h3 h4 h5 h6 h7 h8 => by
      dsimp only
      rw [hreg1 r h1 h2 h3 h4 h5 h6 h7 h8, ptr_setPtr_ne h8]; dsimp only
      exact ptr_setPtr_ne h6,
    midsFin, chunkOfFin, invFin.mids_nodup,
    fun v hv => by rw [hlenf]; exact invFin.mids_fresh v hv,
    hmids_bound,
    by rw [heapPtr_setHeapPtr_ne_field x1.heap u u (by decide)]
       exact invFin.u_children.transport_field (by rw [hlenf]) (fun b _ =>
         heapPtr_setHeapPtr_ne_field x1.heap u b (by decide) _),
    fun v hv => (heapPtr_setHeapPtr_ne_field x1.heap u v (by decide) _).trans (invFin.mid_par v hv),
    fun v hv => by
      rw [heapPtr_setHeapPtr_ne_field x1.heap u v (by decide)]
      exact (invFin.mid_children v hv).transport_field (by rw [hlenf]) (fun b _ =>
        heapPtr_setHeapPtr_ne_field x1.heap u b (by decide) _),
    invFin.mid_nodup, invFin.mid_deg,
    fun v hv c hc => by
      obtain ⟨hct, hcp⟩ := invFin.mid_child_par v hv c hc
      rw [List.take_length] at hct
      exact ⟨hct, (heapPtr_setHeapPtr_ne_field x1.heap u c (by decide) _).trans hcp⟩,
    fun v hv => by
      have hvu : v ≠ u := fun heq => hu_not_mids (heq ▸ hv)
      rw [heapPtr_setHeapPtr_ne_addr x1.heap hvu]
      exact minWitness_transport (invFin.mid_min v hv) (fun _ _ => by simp [hf]),
    fun c hc => invFin.partition c (by simpa using hc),
    by rw [heapPtr_setHeapPtr_self x1.heap hu_lt_x1]
       have htm := invFin.target_min; rw [List.take_length] at htm
       exact minWitness_transport htm (fun _ _ => by simp [hf]),
    fun b hb hbu hbncs =>
      (getElem?_setHeapPtr_ne _ hbu.symm _ _).trans
        (invFin.other_heap b hb hbu (by simpa using hbncs)),
    fun b hb f hf1 hf2 hf3 hf4 =>
      (heapPtr_setHeapPtr_ne_field x1.heap u b hf4 _).trans
        (invFin.other_fields b hb f hf1 hf2 hf3 hf4),
    fun b hb hbu =>
      (heapPtr_setHeapPtr_ne_field x1.heap u b (by decide) _).trans (invFin.other_child b hb hbu),
    fun b hb hbu =>
      (heapPtr_setHeapPtr_ne_addr x1.heap hbu _ _ _).trans (invFin.other_minLeaf b hb hbu),
    fun f hf1 hf2 =>
      (heapPtr_setHeapPtr_ne_field x1.heap u u hf2 _).trans (invFin.u_other_fields f hf1),
    fun b df => by simp only [hf, heapData_setHeapPtr]; exact invFin.data_eq b df⟩

/-- Unpack `WP` for `subdivideAndMinCode` into its `nonSpine` and `spine` loops. -/
theorem wp_subdivideAndMinCode_intro {x : State (cmpModel α) pmLayout}
    {Q : State (cmpModel α) pmLayout → ℕ → Prop}
    (h : WP (.seq (.op (.movePtr rRem rNonSpineHead))
      (.seq (.loopUntil (.ptrEq rRem rNull)
          (.seq (.op (.movePtr rNode rRem))
            (.seq (.op (.loadPtr rRem fAux rNode)) (subdivideNodeCode (α := α)))))
        (.seq (.op (.movePtr rRem rSpineTail))
          (.loopUntil (.ptrEq rRem rNull)
            (.seq (.op (.movePtr rNode rRem))
              (.seq (.op (.loadPtr rRem fSpinePrev rNode)) (subdivideNodeCode (α := α)))))))) x Q) :
    WP (subdivideAndMinCode (α := α)) x Q := h

/-- Unpack `WP` for `buildSubdividedTreeCode` into weak tree build followed by subdivision. -/
theorem wp_buildSubdividedTreeCode_intro {x : State (cmpModel α) pmLayout}
    {Q : State (cmpModel α) pmLayout → ℕ → Prop}
    (h : WP (.seq (buildWeakTreeCode (α := α)) (subdivideAndMinCode (α := α))) x Q) :
    WP (buildSubdividedTreeCode (α := α)) x Q := h

/-- `updateMinCode` writes no pointer fields. -/
theorem notMem_ptrFieldsWritten_updateMinCode (rAcc rCand : Fin pmLayout.ptrRegs)
    (f : Fin pmLayout.ptrFields) :
    f ∉ codePtrFieldsWritten (updateMinCode (α := α) rAcc rCand) := by
  simp [updateMinCode]

/-- `buildSubdividedTreeCode` never writes registers outside its own working set. -/
theorem notMem_ptrDests_buildSubdividedTreeCode {r : Fin pmLayout.ptrRegs}
    (hr : r ≠ rNull ∧ r ≠ rRoot ∧ r ≠ rCurLeaf ∧ r ≠ rLeaf3 ∧ r ≠ rPrevHead ∧
      r ≠ rLvlTail ∧ r ≠ rRem ∧ r ≠ rCurLvlHead ∧ r ≠ rTarget ∧ r ≠ rLeafCur ∧ r ≠ rNode ∧
      r ≠ rChild ∧ r ≠ rTmp ∧ r ≠ rPrevChunk ∧ r ≠ rNewChunk ∧ r ≠ rScan ∧
      r ≠ rNonSpineHead ∧ r ≠ rNonSpineTail ∧ r ≠ rSpineTail ∧ r ≠ rChildRem ∧
      r ≠ rMinCand) :
    r ∉ (buildSubdividedTreeCode (α := α)).ptrDests := by
  obtain ⟨hn0, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12, hn13, hn14, hn15,
    hn16, hn17, hn18, hn19, hn20, hn21⟩ := hr
  have hw := notMem_ptrDests_buildWeakTreeCode (α := α)
    ⟨hn0, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12, hn13, hn14, hn15,
      hn16, hn17, hn18, hn19⟩
  have h3a : ∀ (rAcc rCand : Fin pmLayout.ptrRegs), r ≠ rAcc →
      r ∉ (updateMinCode (α := α) rAcc rCand).ptrDests := fun rAcc rCand hne => by
    simp [updateMinCode, Code.ptrDests_skip, Code.ptrDests_op, Code.ptrDests_seq,
      Code.ptrDests_branch, Op.ptrDest, hne]
  simp [buildSubdividedTreeCode, subdivideAndMinCode, subdivideNodeCode, subdivideChunkCode,
    attachSubdivChildCode, Code.ptrDests_skip, Code.ptrDests_op, Code.ptrDests_seq,
    Code.ptrDests_branch, Code.ptrDests_loopUntil, Op.ptrDest, hw, hn7, hn9, hn11, hn12,
    hn13, hn14, hn15, hn16, hn20, hn21, h3a rPrevChunk rMinCand hn14,
    h3a rTarget rPrevChunk hn9]

/-- `buildSubdividedTreeCode` only writes pointer fields `< 9` (never `9, 10, 11`). -/
theorem notMem_ptrFieldsWritten_buildSubdividedTreeCode {f : Fin pmLayout.ptrFields}
    (hf : 9 ≤ f.1) : f ∉ codePtrFieldsWritten (buildSubdividedTreeCode (α := α)) := by
  have hne : f ≠ fPar ∧ f ≠ fChild ∧ f ≠ fNextSib ∧ f ≠ fMinLeaf := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hf)
  obtain ⟨h0, h1, h2, h3⟩ := hne
  have hw := notMem_ptrFieldsWritten_buildWeakTreeCode (α := α) hf
  simp [buildSubdividedTreeCode, subdivideAndMinCode, subdivideNodeCode, subdivideChunkCode,
    attachSubdivChildCode, updateMinCode, hw, h0, h1, h2, h3]

end SubdivProof

end Papers.arxiv_2604_24134
