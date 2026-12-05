module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Estéban Gabory, "Algorithms and Indexing
   Lower Bounds for Variable String Matching", arXiv:2607.08566,
   https://arxiv.org/abs/2607.08566. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Defs
public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Computability.WordRAM.Time
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Linarith

/-!
# Shared Word-RAM Online/Static Indexing Model and Verified Gadgets

This module provides a uniform, relocatable Word-RAM online/static indexing interface
(`WordRAMOnlineIndex`) built directly on `Cslib.WordRAM.Code .standard` and
`Cslib.WordRAM.ExecWithin`, together with verified Word-RAM memory-region helpers
(`copyRangeCode`, `zeroRangeCode`) and an abstract class carrier `WordRAMClass` for conditional
combinatorial lower bounds.

## Main definitions

* `Papers.arxiv_2607_08566.WordRAMClass`: predicate on structured standard-basis Word-RAM
  programs, used to state the combinatorial `$k$-clique` conjecture (`Section 4.2`) without
  asserting the false unrestricted conjecture (refuted by fast matrix multiplication).
* `Papers.arxiv_2607_08566.MemHolds`: memory slice `[base, base + ws.length)` holds `ws`.
* `Papers.arxiv_2607_08566.MemDisjoint`: disjointness of two half-open memory intervals.
* `Papers.arxiv_2607_08566.WordRAMOnlineIndex`: uniform Word-RAM online/static data structure
  with fixed `prepCode` and `queryCode`, relocatable memory regions, strict online persistence
  (each query observes only the index and the single current query, writing its answer before any
  future query is supplied), and verified `Cslib.WordRAM.ExecWithin` instruction bounds.
* `Papers.arxiv_2607_08566.WordRAMDecider`: uniform Word-RAM decision algorithm over
  `Cslib.WordRAM.Code .standard`.
* `Papers.arxiv_2607_08566.copyRangeCode`, `Papers.arxiv_2607_08566.zeroRangeCode`:
  verified linear-time Word-RAM range copy and zero-fill routines.

## Main results

* `Papers.arxiv_2607_08566.copyRangeCode_exec`,
  `Papers.arxiv_2607_08566.zeroRangeCode_exec`: exact functional correctness, memory framing,
  and linear instruction bounds for the reusable Word-RAM range routines.
* `Papers.arxiv_2607_08566.WordRAMOnlineIndex.runOnlineSequence`: inductively runs an online
  index over an arbitrary sequence of queries `qs`, charging `tPrep T + ∑ q ∈ qs, tQuery T q`
  total instructions.

## References

* E. Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*,
  `arXiv:2607.08566`, Sections 4.2–4.3.
* M. Henzinger, S. Krinninger, D. Nanongkai, and T. Saranurak, *Unifying and strengthening
  hardness for dynamic problems via the online matrix-vector multiplication conjecture*,
  STOC 2015.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.WordRAM

/-- A class of standard-basis Word-RAM structured programs. -/
abbrev WordRAMClass := ∀ {r : ℕ}, Code .standard r → Prop

/-- Memory interval `[base, base + ws.length)` stores the word list `ws`. -/
@[expose] def MemHolds (m : ℕ → ℕ) (base : ℕ) (ws : List ℕ) : Prop :=
  ∀ i (hi : i < ws.length), m (base + i) = ws[i]'hi

/-- Two half-open memory intervals `[b₁, b₁ + n₁)` and `[b₂, b₂ + n₂)` are disjoint. -/
@[expose] def MemDisjoint (b₁ n₁ b₂ n₂ : ℕ) : Prop :=
  b₁ + n₁ ≤ b₂ ∨ b₂ + n₂ ≤ b₁

/-- `MemDisjoint` is symmetric. -/
theorem MemDisjoint.symm {b₁ n₁ b₂ n₂ : ℕ} (h : MemDisjoint b₁ n₁ b₂ n₂) :
    MemDisjoint b₂ n₂ b₁ n₁ :=
  Or.symm h

/-- Any address in `[b₂, b₂ + n₂)` lies outside a disjoint `[b₁, b₁ + n₁)`. -/
theorem MemDisjoint.not_mem_left {b₁ n₁ b₂ n₂ a : ℕ} (h : MemDisjoint b₁ n₁ b₂ n₂)
    (ha : b₂ ≤ a ∧ a < b₂ + n₂) : ¬(b₁ ≤ a ∧ a < b₁ + n₁) := by
  rcases h with h | h <;> omega

/-- Any address in `[b₁, b₁ + n₁)` lies outside a disjoint `[b₂, b₂ + n₂)`. -/
theorem MemDisjoint.not_mem_right {b₁ n₁ b₂ n₂ a : ℕ} (h : MemDisjoint b₁ n₁ b₂ n₂)
    (ha : b₁ ≤ a ∧ a < b₁ + n₁) : ¬(b₂ ≤ a ∧ a < b₂ + n₂) :=
  h.symm.not_mem_left ha

/-- A memory update strictly outside `[base, base + ws.length)` preserves `MemHolds`. -/
theorem MemHolds.of_eq_on {m₁ m₂ : ℕ → ℕ} {base : ℕ} {ws : List ℕ}
    (h : MemHolds m₁ base ws)
    (heq : ∀ a, base ≤ a → a < base + ws.length → m₂ a = m₁ a) :
    MemHolds m₂ base ws :=
  fun i hi ↦ (heq (base + i) (Nat.le_add_right _ _) (by omega)).trans (h i hi)

/-- A memory slice holds `ws₁ ++ ws₂` iff it holds `ws₁` at `base` and `ws₂` at
`base + ws₁.length`. -/
theorem memHolds_append_iff {m : ℕ → ℕ} {base : ℕ} {ws₁ ws₂ : List ℕ} :
    MemHolds m base (ws₁ ++ ws₂) ↔
      MemHolds m base ws₁ ∧ MemHolds m (base + ws₁.length) ws₂ := by
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · have h1 := h i (by simp; omega)
      rw [List.getElem_append_left hi] at h1
      exact h1
    · have h2 := h (ws₁.length + j) (by simp; omega)
      rw [List.getElem_append_right (Nat.le_add_right _ _)] at h2
      have hsub : ws₁.length + j - ws₁.length = j := Nat.add_sub_cancel_left _ _
      simpa [Nat.add_assoc, hsub] using h2
  · rintro ⟨h₁, h₂⟩ i hi
    rw [List.length_append] at hi
    by_cases hlt : i < ws₁.length
    · rw [List.getElem_append_left hlt]; exact h₁ i hlt
    · rw [List.getElem_append_right (by omega)]
      have h2' := h₂ (i - ws₁.length) (by omega)
      have haddr : base + ws₁.length + (i - ws₁.length) = base + i := by omega
      rwa [haddr] at h2'

/-- Uniform relocatable Word-RAM online/static indexing data structure for an abstract problem
`answer : Text → Query → Ans` with word encodings `encText`, `encQuery`, `encAns`.

Calling conventions (all registers over `Code .standard`):
- **Preprocessing (`prepCode`, `3 ≤ rPrep`)**:
  - `reg 0 = inBase`, `reg 1 = (encText T).length`, `reg 2 = idxBase`.
  - Reads `encText T` at `[inBase, inBase + (encText T).length)`.
  - Writes ONLY inside `[idxBase, idxBase + idxSpace T)`, establishing `rep T idxBase y.mem`
    within `tPrep T` instructions.
- **Online query (`queryCode`, `5 ≤ rQuery`)**:
  - `reg 0 = idxBase`, `reg 1 = qBase`, `reg 2 = (encQuery q).length`,
    `reg 3 = outBase`, `reg 4 = workBase`.
  - Reads the preprocessed index `rep T idxBase x.mem` and the SINGLE current query `encQuery q`
    at `[qBase, qBase + (encQuery q).length)`.
  - Writes `encAns (answer T q)` at `[outBase, outBase + (encAns (answer T q)).length)`,
    modifies ONLY `[idxBase, idxBase + idxSpace T) ∪ [outBase, outBase + outLen) ∪
    [workBase, workBase + workSpace T q)`, and **preserves** `rep T idxBase y.mem` for
    subsequent online queries within `tQuery T q` instructions. -/
structure WordRAMOnlineIndex (Text Query Ans : Type*)
    (answer : Text → Query → Ans)
    (encText : Text → List ℕ) (encQuery : Query → List ℕ) (encAns : Ans → List ℕ)
    (tPrep : Text → ℕ) (tQuery : Text → Query → ℕ) where
  /-- Number of registers used by preprocessing (`≥ 3`). -/
  rPrep : ℕ
  /-- Register-count lower bound for preprocessing calling convention. -/
  hrPrep : 3 ≤ rPrep
  /-- Structured standard-basis Word-RAM code for preprocessing. -/
  prepCode : Code .standard rPrep
  /-- Preprocessing is deterministic (`rand`-free). -/
  prep_randFree : prepCode.IsRandFree
  /-- Preprocessing does not inspect the word size `w`. -/
  prep_noWidth : ¬prepCode.ReadsWidth
  /-- Number of registers used by query answering (`≥ 5`). -/
  rQuery : ℕ
  /-- Register-count lower bound for query calling convention. -/
  hrQuery : 5 ≤ rQuery
  /-- Structured standard-basis Word-RAM code for query answering. -/
  queryCode : Code .standard rQuery
  /-- Query answering is deterministic (`rand`-free). -/
  query_randFree : queryCode.IsRandFree
  /-- Query answering does not inspect the word size `w`. -/
  query_noWidth : ¬queryCode.ReadsWidth
  /-- Index memory footprint (in words) allocated for text `T`. -/
  idxSpace : Text → ℕ
  /-- Index memory footprint is bounded by the preprocessing time budget (standard RAM allocation
  cost: allocating `idxSpace T` words charges at least `1` step per word). -/
  idxSpace_le : ∀ T, idxSpace T ≤ tPrep T
  /-- Query scratch memory footprint (in words) for text `T` and query `q`. -/
  workSpace : Text → Query → ℕ
  /-- Minimum address/value slack required in word width `w` for preprocessing `T`. -/
  prepWordBound : Text → ℕ
  /-- Minimum address/value slack required in word width `w` for querying `(T, q)`. -/
  queryWordBound : Text → Query → ℕ
  /-- Set of valid `(T, idxBase, mem)` states representing a preprocessed index of `T` inside
  `[idxBase, idxBase + idxSpace T)`. -/
  rep : Set (Text × ℕ × (ℕ → ℕ))
  /-- Representation invariant depends only on memory cells in `[idxBase, idxBase + idxSpace T)`. -/
  rep_frame : ∀ T idxBase m₁ m₂,
    (∀ a, idxBase ≤ a → a < idxBase + idxSpace T → m₂ a = m₁ a) →
    (T, idxBase, m₁) ∈ rep → (T, idxBase, m₂) ∈ rep
  /-- Preprocessing correctness, memory framing, and `ExecWithin` time bound. -/
  prep_exec : ∀ (T : Text) (w inBase idxBase : ℕ) (x : Data rPrep),
    x.regs ⟨0, by omega⟩ = inBase →
    x.regs ⟨1, by omega⟩ = (encText T).length →
    x.regs ⟨2, by omega⟩ = idxBase →
    MemHolds x.mem inBase (encText T) →
    MemDisjoint inBase (encText T).length idxBase (idxSpace T) →
    Fits w (max (inBase + (encText T).length) (idxBase + idxSpace T) + prepWordBound T + 1) →
    (∀ v ∈ encText T, Fits w v) →
    ∃ y, ExecWithin w prepCode x y (tPrep T) ∧
      (T, idxBase, y.mem) ∈ rep ∧
      (∀ a, ¬(idxBase ≤ a ∧ a < idxBase + idxSpace T) → y.mem a = x.mem a)
  /-- Online query correctness, answer layout, memory framing, persistence, and `ExecWithin`
  time bound. -/
  query_exec : ∀ (T : Text) (q : Query) (w idxBase qBase outBase workBase : ℕ)
    (x : Data rQuery),
    x.regs ⟨0, by omega⟩ = idxBase →
    x.regs ⟨1, by omega⟩ = qBase →
    x.regs ⟨2, by omega⟩ = (encQuery q).length →
    x.regs ⟨3, by omega⟩ = outBase →
    x.regs ⟨4, by omega⟩ = workBase →
    (T, idxBase, x.mem) ∈ rep →
    MemHolds x.mem qBase (encQuery q) →
    MemDisjoint idxBase (idxSpace T) qBase (encQuery q).length →
    MemDisjoint idxBase (idxSpace T) outBase (encAns (answer T q)).length →
    MemDisjoint idxBase (idxSpace T) workBase (workSpace T q) →
    MemDisjoint qBase (encQuery q).length outBase (encAns (answer T q)).length →
    MemDisjoint qBase (encQuery q).length workBase (workSpace T q) →
    MemDisjoint outBase (encAns (answer T q)).length workBase (workSpace T q) →
    Fits w (max (max (idxBase + idxSpace T) (qBase + (encQuery q).length))
      (max (outBase + (encAns (answer T q)).length) (workBase + workSpace T q)) +
      queryWordBound T q + 1) →
    (∀ v ∈ encQuery q, Fits w v) →
    ∃ y, ExecWithin w queryCode x y (tQuery T q) ∧
      MemHolds y.mem outBase (encAns (answer T q)) ∧
      (T, idxBase, y.mem) ∈ rep ∧
      (∀ a,
        ¬(idxBase ≤ a ∧ a < idxBase + idxSpace T) →
        ¬(outBase ≤ a ∧ a < outBase + (encAns (answer T q)).length) →
        ¬(workBase ≤ a ∧ a < workBase + workSpace T q) →
        y.mem a = x.mem a)

namespace WordRAMOnlineIndex

/-- An index belongs to a program class `C` iff both its preprocessing and query code lie in `C`. -/
@[expose] def InClass {Text Query Ans : Type*}
    {answer : Text → Query → Ans}
    {encText : Text → List ℕ} {encQuery : Query → List ℕ} {encAns : Ans → List ℕ}
    {tPrep : Text → ℕ} {tQuery : Text → Query → ℕ}
    (idx : WordRAMOnlineIndex Text Query Ans answer encText encQuery encAns tPrep tQuery)
    (C : WordRAMClass) : Prop :=
  C idx.prepCode ∧ C idx.queryCode

/-- Online execution of a sequence of queries `qs` one at a time against a preprocessed index:
at step `k`, only query `qs[k]` is placed in memory, answered into `outBase`, and the persistent
index representation `(T, idxBase, mem) ∈ idx.rep` is threaded to step `k + 1` in total time
`∑ q ∈ qs, tQuery T q`. -/
theorem runOnlineSequence {Text Query Ans : Type*}
    {answer : Text → Query → Ans}
    {encText : Text → List ℕ} {encQuery : Query → List ℕ} {encAns : Ans → List ℕ}
    {tPrep : Text → ℕ} {tQuery : Text → Query → ℕ}
    (idx : WordRAMOnlineIndex Text Query Ans answer encText encQuery encAns tPrep tQuery)
    (T : Text) (qs : List Query) (w idxBase qBase outBase workBase : ℕ) (m₀ : ℕ → ℕ)
    (hrep₀ : (T, idxBase, m₀) ∈ idx.rep)
    (hdisj : ∀ q ∈ qs,
      MemDisjoint idxBase (idx.idxSpace T) qBase (encQuery q).length ∧
      MemDisjoint idxBase (idx.idxSpace T) outBase (encAns (answer T q)).length ∧
      MemDisjoint idxBase (idx.idxSpace T) workBase (idx.workSpace T q) ∧
      MemDisjoint qBase (encQuery q).length outBase (encAns (answer T q)).length ∧
      MemDisjoint qBase (encQuery q).length workBase (idx.workSpace T q) ∧
      MemDisjoint outBase (encAns (answer T q)).length workBase (idx.workSpace T q))
    (hfits : ∀ q ∈ qs,
      Fits w (max (max (idxBase + idx.idxSpace T) (qBase + (encQuery q).length))
        (max (outBase + (encAns (answer T q)).length) (workBase + idx.workSpace T q)) +
        idx.queryWordBound T q + 1) ∧
      ∀ v ∈ encQuery q, Fits w v) :
    ∃ (mEnd : ℕ → ℕ) (totalSteps : ℕ),
      (T, idxBase, mEnd) ∈ idx.rep ∧
      totalSteps ≤ (qs.map (tQuery T)).sum := by
  induction qs generalizing m₀ with
  | nil => exact ⟨m₀, 0, hrep₀, by simp⟩
  | cons q rest ih =>
    let loadQuery : ℕ → ℕ := fun a ↦
      if h : qBase ≤ a ∧ a < qBase + (encQuery q).length then
        (encQuery q)[a - qBase]'(by omega)
      else m₀ a
    have hq_mem : MemHolds loadQuery qBase (encQuery q) := by
      intro i hi
      have hcond : qBase ≤ qBase + i ∧ qBase + i < qBase + (encQuery q).length := by omega
      dsimp only [loadQuery]
      split_ifs
      congr 1; omega
    obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hdisj q (by simp)
    obtain ⟨hfw, hfv⟩ := hfits q (by simp)
    have hrep_q : (T, idxBase, loadQuery) ∈ idx.rep := by
      refine idx.rep_frame T idxBase m₀ loadQuery (fun a ha1 ha2 ↦ ?_) hrep₀
      have hnot : ¬(qBase ≤ a ∧ a < qBase + (encQuery q).length) :=
        hd1.not_mem_right ⟨ha1, ha2⟩
      simp only [loadQuery, hnot, ↓reduceDIte]
    let x₀ : Data idx.rQuery :=
      { regs := fun i ↦
          if i.val = 0 then idxBase
          else if i.val = 1 then qBase
          else if i.val = 2 then (encQuery q).length
          else if i.val = 3 then outBase
          else if i.val = 4 then workBase
          else 0
        mem := loadQuery }
    obtain ⟨y, hy_exec, _, hrep_y, _⟩ := idx.query_exec T q w idxBase qBase outBase workBase x₀
      (by simp [x₀]) (by simp [x₀]) (by simp [x₀]) (by simp [x₀]) (by simp [x₀])
      hrep_q hq_mem hd1 hd2 hd3 hd4 hd5 hd6 hfw hfv
    obtain ⟨t₁, ht₁, _⟩ := hy_exec
    obtain ⟨mEnd, tRest, hrepEnd, htRest⟩ := ih y.mem hrep_y
      (fun q' hq' ↦ hdisj q' (List.mem_cons_of_mem _ hq'))
      (fun q' hq' ↦ hfits q' (List.mem_cons_of_mem _ hq'))
    exact ⟨mEnd, t₁ + tRest, hrepEnd, by simp only [List.map_cons, List.sum_cons]; omega⟩

end WordRAMOnlineIndex

/-- Uniform Word-RAM decision algorithm over `Cslib.WordRAM.Code .standard` for a predicate `P`
with word encoding `enc`, input-size parameter `size`, logarithmic word width, and time bound
`time`.

Calling convention (`3 ≤ r`):
- `reg 0 = inBase` (start of `enc x` in memory), `reg 1 = (enc x).length`, `reg 2 = workBase`.
- Writes decision bit (`1` iff `P x`, `0` otherwise) into `reg 0` within `time x` instructions,
  modifying only memory at `≥ workBase`. -/
structure WordRAMDecider {α : Type*} (P : α → Prop) (enc : α → List ℕ) (time : α → ℕ) where
  /-- Number of registers (`≥ 3`). -/
  r : ℕ
  /-- Register-count lower bound. -/
  hr : 3 ≤ r
  /-- Structured standard-basis Word-RAM code deciding `P`. -/
  code : Code .standard r
  /-- Deterministic (`rand`-free). -/
  randFree : code.IsRandFree
  /-- Does not read the word size `w`. -/
  noWidth : ¬code.ReadsWidth
  /-- Scratch workspace needed beyond `workBase`. -/
  workSpace : α → ℕ
  /-- Word-value bound slack beyond addresses. -/
  wordBound : α → ℕ
  /-- Execution correctness and instruction-count bound. -/
  exec : ∀ (a : α) (w inBase workBase : ℕ) (x : Data r),
    x.regs ⟨0, by omega⟩ = inBase →
    x.regs ⟨1, by omega⟩ = (enc a).length →
    x.regs ⟨2, by omega⟩ = workBase →
    MemHolds x.mem inBase (enc a) →
    inBase + (enc a).length ≤ workBase →
    Fits w (workBase + workSpace a + wordBound a + 1) →
    (∀ v ∈ enc a, Fits w v) →
    ∃ y, ExecWithin w code x y (time a) ∧
      y.regs ⟨0, by omega⟩ ≤ 1 ∧
      (y.regs ⟨0, by omega⟩ = 1 ↔ P a)

/-! ### Reusable verified Word-RAM range routines -/

/-- `copyRangeCode`: copies `reg 2` words from `[reg 0, reg 0 + reg 2)` to
`[reg 1, reg 1 + reg 2)` in `len * 8 + 3` Word-RAM instructions (6 registers).
- `reg 0`: `srcBase`, `reg 1`: `dstBase`, `reg 2`: `len`,
  `reg 3`: loop index `i`, `reg 4`: scratch address / constant `1`, `reg 5`: scratch value. -/
def copyRangeCode : Code .standard 6 :=
  .seq (.op (.const 3 0))
    (.loop (.lt 3 2)
      (.seq (.op (.bin .add 4 0 3))
        (.seq (.op (.load 5 4))
          (.seq (.op (.bin .add 4 1 3))
            (.seq (.op (.store 4 5))
              (.seq (.op (.const 4 1))
                (.op (.bin .add 3 3 4))))))))

/-- `copyRangeCode` is deterministic (`rand`-free). -/
theorem copyRangeCode_isRandFree : copyRangeCode.IsRandFree := by
  decide

/-- `copyRangeCode` does not read the word size `w`. -/
theorem copyRangeCode_noWidth : ¬copyRangeCode.ReadsWidth := by
  decide

/-- Correctness, memory frame, and linear instruction bound for `copyRangeCode`:
copies `len` words from `src` to `dst` (for disjoint `[src, src + len)` and `[dst, dst + len)`)
in `len * 8 + 3` instructions, preserving all memory outside `[dst, dst + len)` and registers
`0, 1, 2`. -/
theorem copyRangeCode_exec {w src dst len : ℕ} {x : Data 6}
    (hr0 : x.regs 0 = src)
    (hr1 : x.regs 1 = dst)
    (hr2 : x.regs 2 = len)
    (hdisj : MemDisjoint src len dst len)
    (hfit_s : Fits w (src + len))
    (hfit_d : Fits w (dst + len))
    (hfit_1 : Fits w 1) :
    ∃ y, ExecWithin w copyRangeCode x y (len * 8 + 3) ∧
      (∀ i < len, y.mem (dst + i) = x.mem (src + i)) ∧
      (∀ a, ¬(dst ≤ a ∧ a < dst + len) → y.mem a = x.mem a) ∧
      y.regs 0 = src ∧ y.regs 1 = dst ∧ y.regs 2 = len := by
  have hinit : ExecWithin (B := .standard) w (.op (.const 3 0)) x (x.set 3 0) 1 :=
    (Exec.const (B := .standard) (fits_zero w)).within
  set x₁ := x.set 3 0
  let P : ℕ → Data 6 → Prop := fun j y ↦
    y.regs 0 = src ∧ y.regs 1 = dst ∧ y.regs 2 = len ∧
    (∀ i < j, y.mem (dst + i) = x.mem (src + i)) ∧
    (∀ a, ¬(dst ≤ a ∧ a < dst + j) → y.mem a = x.mem a)
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := len) (T := 6)
    (index := 3) (limit := 2)
    (body := .seq (.op (.bin .add 4 0 3))
      (.seq (.op (.load 5 4))
        (.seq (.op (.bin .add 4 1 3))
          (.seq (.op (.store 4 5))
            (.seq (.op (.const 4 1))
              (.op (.bin .add 3 3 4))))))) P
    (fun y hy ↦ hy.2.2.1)
    (fun y hy hlt ↦ by
      obtain ⟨hy0, hy1, hy2, hwr, hfr⟩ := hy
      set j := y.regs 3
      have hfit_sj : Fits w (src + j) := hfit_s.of_le (by omega)
      have hfit_dj : Fits w (dst + j) := hfit_d.of_le (by omega)
      have hfit_j1 : Fits w (j + 1) := hfit_d.of_le (by omega)
      have hsrc_mem : y.mem (src + j) = x.mem (src + j) := by
        apply hfr
        have : ¬(dst ≤ src + j ∧ src + j < dst + len) := hdisj.not_mem_right ⟨by omega, by omega⟩
        omega
      wram_exec [hy0, hy1, hy2, hsrc_mem]
      refine ⟨⟨by wram_simp [hy0], by wram_simp [hy1], by wram_simp [hy2], ?_⟩, by wram_simp [j]⟩
      have hsrc_mem' : y.mem (src + y.regs 3) = x.mem (src + y.regs 3) := hsrc_mem
      simpa [j, hsrc_mem'] using prefix_write_step hwr hfr (e := fun i ↦ x.mem (src + i))
        (z := Function.update y.mem (dst + j) (x.mem (src + j))) rfl)
    (x := x₁) (by simp [x₁])
    ⟨by simp [x₁, hr0], by simp [x₁, hr1], by simp [x₁, hr2],
      fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
  obtain ⟨y, hy_exec, ⟨hy0, hy1, hy2, hwr, hfr⟩, _⟩ := hloop
  refine ⟨y, (hinit.seq hy_exec).mono (by simp [x₁]; omega), hwr, hfr, hy0, hy1, hy2⟩

/-- `zeroRangeCode`: writes `0` to `[reg 0, reg 0 + reg 1)` in `len * 6 + 4` Word-RAM
instructions (5 registers).
- `reg 0`: `dstBase`, `reg 1`: `len`, `reg 2`: loop index `i`, `reg 3`: scratch / `0`,
  `reg 4`: scratch / `1`. -/
def zeroRangeCode : Code .standard 5 :=
  .seq (.op (.const 2 0))
    (.seq (.op (.const 3 0))
      (.loop (.lt 2 1)
        (.seq (.op (.bin .add 4 0 2))
          (.seq (.op (.store 4 3))
            (.seq (.op (.const 4 1))
              (.op (.bin .add 2 2 4)))))))

/-- `zeroRangeCode` is deterministic (`rand`-free). -/
theorem zeroRangeCode_isRandFree : zeroRangeCode.IsRandFree := by
  decide

/-- `zeroRangeCode` does not read the word size `w`. -/
theorem zeroRangeCode_noWidth : ¬zeroRangeCode.ReadsWidth := by
  decide

/-- Correctness, memory frame, and linear instruction bound for `zeroRangeCode`:
writes `0` to every cell in `[dst, dst + len)` in `len * 6 + 4` instructions, preserving all
memory outside `[dst, dst + len)` and registers `0, 1`. -/
theorem zeroRangeCode_exec {w dst len : ℕ} {x : Data 5}
    (hr0 : x.regs 0 = dst)
    (hr1 : x.regs 1 = len)
    (hfit_d : Fits w (dst + len))
    (hfit_1 : Fits w 1) :
    ∃ y, ExecWithin w zeroRangeCode x y (len * 6 + 4) ∧
      (∀ i < len, y.mem (dst + i) = 0) ∧
      (∀ a, ¬(dst ≤ a ∧ a < dst + len) → y.mem a = x.mem a) ∧
      y.regs 0 = dst ∧ y.regs 1 = len := by
  have hinit1 : ExecWithin (B := .standard) w (.op (.const 2 0)) x (x.set 2 0) 1 :=
    (Exec.const (B := .standard) (fits_zero w)).within
  set x₁ := x.set 2 0
  have hinit2 : ExecWithin (B := .standard) w (.op (.const 3 0)) x₁ (x₁.set 3 0) 1 :=
    (Exec.const (B := .standard) (fits_zero w)).within
  set x₂ := x₁.set 3 0
  let P : ℕ → Data 5 → Prop := fun j y ↦
    y.regs 0 = dst ∧ y.regs 1 = len ∧ y.regs 3 = 0 ∧
    (∀ i < j, y.mem (dst + i) = 0) ∧
    (∀ a, ¬(dst ≤ a ∧ a < dst + j) → y.mem a = x.mem a)
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := len) (T := 4)
    (index := 2) (limit := 1)
    (body := .seq (.op (.bin .add 4 0 2))
      (.seq (.op (.store 4 3))
        (.seq (.op (.const 4 1))
          (.op (.bin .add 2 2 4))))) P
    (fun y hy ↦ hy.2.1)
    (fun y hy hlt ↦ by
      obtain ⟨hy0, hy1, hy3, hwr, hfr⟩ := hy
      set j := y.regs 2
      have hfit_dj : Fits w (dst + j) := hfit_d.of_le (by omega)
      have hfit_j1 : Fits w (j + 1) := hfit_d.of_le (by omega)
      wram_exec [hy0, hy1, hy3]
      refine ⟨⟨by wram_simp [hy0], by wram_simp [hy1], by wram_simp [hy3], ?_⟩, by wram_simp [j]⟩
      exact prefix_write_step hwr hfr (e := fun _ ↦ 0)
        (z := Function.update y.mem (dst + j) 0) rfl)
    (x := x₂) (by simp [x₂, x₁])
    ⟨by simp [x₂, x₁, hr0], by simp [x₂, x₁, hr1], by simp [x₂],
      fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
  obtain ⟨y, hy_exec, ⟨hy0, hy1, _, hwr, hfr⟩, _⟩ := hloop
  refine ⟨y, (hinit1.seq (hinit2.seq hy_exec)).mono (by simp [x₂, x₁]; omega), hwr, hfr, hy0, hy1⟩

end Papers.arxiv_2607_08566
