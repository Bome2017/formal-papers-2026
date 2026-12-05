module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Ergezer, "Witness-split +
   window-cardinality refinement for $r_3(N)$: Architecture, empirical results, and a structural
   hard pocket", arXiv:2606.04016, https://arxiv.org/abs/2606.04016. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04016.Model

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

/-!
# Witness-variable splitting, AP-prefix pruning, reorder invariance, and recursive refinement

This module formalizes the search-space decomposition and proof-tree soundness results from
Sections 2.2, 2.4, 2.5, 3.5, and 5.3 of Mehmet Ergezer, *"Witness-split + window-cardinality
refinement for $r_3(N)$: Architecture, empirical results, and a structural hard pocket"*
(`arXiv:2606.04016`).

## Main definitions

* `Papers.arxiv_2606_04016.Chunk`: a subproblem specified by pinned-IN (`forcedIn`) and
  pinned-OUT (`forcedOut`) variable sets, with `Chunk.Satisfies`, `Chunk.Feasible`, and
  `Chunk.APFree`.
* `Papers.arxiv_2606_04016.maskOfId`, `Papers.arxiv_2606_04016.idOfMask`,
  `Papers.arxiv_2606_04016.chunkIdEquiv`: canonical binary bijection between `d`-bit chunk IDs
  `Fin (2 ^ d)` and Boolean prefix assignments `Fin d → Bool` (§2.2).
* `Papers.arxiv_2606_04016.chunkFromId`, `Papers.arxiv_2606_04016.survivingChunkIds`:
  depth-`d` chunk generation and AP-prefix pruning (§2.2).
* `Papers.arxiv_2606_04016.RefinementTree`,
  `Papers.arxiv_2606_04016.RefinementTree.AllLeavesInfeasible`: inductive recursive refinement
  proof tree (§2.4, §2.5, §5.3).

## Main results

* `Papers.arxiv_2606_04016.existsUnique_chunkId_satisfies`: exact partition of assignments across
  the `2 ^ d` chunk IDs (§2.2).
* `Papers.arxiv_2606_04016.Chunk.not_feasible_of_not_apFree` and
  `Papers.arxiv_2606_04016.chunk_feasible_iff_exists_surviving`: soundness and completeness of
  AP-prefix pruning (§2.2).
* `Papers.arxiv_2606_04016.card_survivingChunkIds_of_single_forbidden_pair`: exact `3 * 2^(d-2)`
  survival count (`12,582,912` at depth `24`, §2.2).
* `Papers.arxiv_2606_04016.survivingChunks_perm_eq` and
  `Papers.arxiv_2606_04016.card_survivingChunkIds_perm_eq`: invariance of surviving chunks under
  within-prefix variable reordering (§3.5).
* `Papers.arxiv_2606_04016.not_feasible_of_refinementTree` and
  `Papers.arxiv_2606_04016.rothNumberNat_le_pred_of_refinementTree`: recursive refinement
  soundness and end-to-end upper-bound certification (§2.4, §5.3).
-/

public section

namespace Papers.arxiv_2606_04016

open Finset Cslib.Logic.PL

/-! ### 1. Chunks and AP-prefix pruning (§2.2) -/

/-- A search-space subproblem (**chunk**) defined by finite sets of variables pinned IN (`1`) and
pinned OUT (`0`) (`main.tex:371-375`). -/
@[ext]
public structure Chunk where
  /-- Variables forced into the 3-AP-free subset (`x_v = 1`). -/
  forcedIn : Finset ℕ
  /-- Variables excluded from the 3-AP-free subset (`x_v = 0`). -/
  forcedOut : Finset ℕ
  deriving DecidableEq

/-- An assignment `x : ℕ → Bool` satisfies chunk `c` if it sets every variable in `c.forcedIn`
to `true` and every variable in `c.forcedOut` to `false`. -/
public def Chunk.Satisfies (c : Chunk) (x : ℕ → Bool) : Prop :=
  (∀ v ∈ c.forcedIn, x v = true) ∧ (∀ v ∈ c.forcedOut, x v = false)

/-- Chunk `c` is consistent if its pinned-IN and pinned-OUT sets are disjoint. -/
public def Chunk.Consistent (c : Chunk) : Prop :=
  Disjoint c.forcedIn c.forcedOut

/-- Chunk `c` passes AP-prefix pruning if its pinned-IN set is 3-AP-free (`main.tex:377-381`). -/
public def Chunk.APFree (c : Chunk) : Prop :=
  ThreeAPFree (c.forcedIn : Set ℕ)

/-- Chunk `c` is feasible for `(N, K)` if some assignment satisfies both the decision-form model
and the chunk's variable pins. -/
public def Chunk.Feasible (N K : ℕ) (c : Chunk) : Prop :=
  ∃ x, SatisfiesPB (decisionFormModel N K) x ∧ c.Satisfies x

/-- Semantic characterization of `Chunk.Satisfies`. -/
public theorem Chunk.satisfies_iff (c : Chunk) (x : ℕ → Bool) :
    c.Satisfies x ↔ (∀ v ∈ c.forcedIn, x v = true) ∧ (∀ v ∈ c.forcedOut, x v = false) :=
  Iff.rfl

/-- Semantic characterization of `Chunk.Feasible`. -/
public theorem Chunk.feasible_iff (N K : ℕ) (c : Chunk) :
    c.Feasible N K ↔ ∃ x, SatisfiesPB (decisionFormModel N K) x ∧ c.Satisfies x :=
  Iff.rfl

/-- Semantic equivalence between `Chunk.Satisfies` and unit pseudo-Boolean pin constraints
(`pinInPBConstr` and `pinOutPBConstr`). -/
public theorem Chunk.satisfies_iff_holds_pins (c : Chunk) (x : ℕ → Bool) :
    c.Satisfies x ↔
      (∀ v ∈ c.forcedIn, (pinInPBConstr v).Holds x) ∧
      (∀ v ∈ c.forcedOut, (pinOutPBConstr v).Holds x) := by
  simp only [Chunk.Satisfies, holds_pinInPBConstr_iff, holds_pinOutPBConstr_iff]

/-- Set-level characterization of chunk feasibility. -/
public theorem Chunk.feasible_iff_exists_set (N K : ℕ) (c : Chunk)
    (hIn : c.forcedIn ⊆ Finset.Icc 1 N) :
    c.Feasible N K ↔
      ∃ A ⊆ Finset.Icc 1 N, ThreeAPFree (A : Set ℕ) ∧ #A = K ∧
        c.forcedIn ⊆ A ∧ Disjoint c.forcedOut A := by
  constructor
  · rintro ⟨x, hmod, hin, hout⟩
    obtain ⟨hfree, hcard⟩ := (satisfies_decisionFormModel_iff N K x).mp hmod
    refine ⟨supportOn N x, supportOn_subset N x, hfree, hcard, ?_, ?_⟩
    · intro v hv
      have hvI := Finset.mem_Icc.mp (hIn hv)
      exact mem_supportOn.mpr ⟨hvI.1, hvI.2, hin v hv⟩
    · rw [Finset.disjoint_left]
      intro v hvOut hvSup
      have hT := (mem_supportOn.mp hvSup).2.2
      have hF := hout v hvOut
      rw [hT] at hF
      exact Bool.noConfusion hF
  · rintro ⟨A, hAsub, hfree, hcard, hsubIn, hdisjOut⟩
    refine ⟨charAssign A, (satisfies_decisionFormModel_iff N K _).mpr ?_, ?_, ?_⟩
    · rw [supportOn_charAssign hAsub]
      exact ⟨hfree, hcard⟩
    · intro v hv
      exact charAssign_eq_true.mpr (hsubIn hv)
    · intro v hv
      exact charAssign_eq_false.mpr (Finset.disjoint_left.mp hdisjOut hv)

/-- An inconsistent chunk (overlapping `forcedIn` and `forcedOut`) is infeasible. -/
public theorem Chunk.not_feasible_of_not_consistent {N K : ℕ} {c : Chunk}
    (h : ¬ c.Consistent) : ¬ c.Feasible N K := by
  rintro ⟨x, -, hin, hout⟩
  apply h
  rw [Chunk.Consistent, Finset.disjoint_left]
  intro v hvIn hvOut
  have hT := hin v hvIn
  have hF := hout v hvOut
  rw [hT] at hF
  exact Bool.noConfusion hF

/-- **Soundness of AP-prefix pruning** (`main.tex:377-381`): if the pinned-IN set
`c.forcedIn ⊆ [1, N]` already contains a 3-AP, then chunk `c` has no feasible 3-AP-free
completion. -/
public theorem Chunk.not_feasible_of_not_apFree {N K : ℕ} {c : Chunk}
    (hIn : c.forcedIn ⊆ Finset.Icc 1 N) (hnot : ¬ c.APFree) :
    ¬ c.Feasible N K := by
  rintro ⟨x, hmod, hin, -⟩
  obtain ⟨hfree, -⟩ := (satisfies_decisionFormModel_iff N K x).mp hmod
  apply hnot
  refine hfree.mono ?_
  intro v hv
  have hv' : v ∈ c.forcedIn := Finset.mem_coe.mp hv
  have hvI := Finset.mem_Icc.mp (hIn hv')
  exact Finset.mem_coe.mpr (mem_supportOn.mpr ⟨hvI.1, hvI.2, hin v hv'⟩)

/-! ### 2. Binary chunk IDs and depth-$d$ witness-variable splitting (§2.2) -/

/-- Decode a `d`-bit chunk ID `cid : Fin (2 ^ d)` into a Boolean prefix assignment
`Fin d → Bool` (`main.tex:371-375`). -/
public def maskOfId (d : ℕ) (cid : Fin (2 ^ d)) (k : Fin d) : Bool :=
  cid.1.testBit k.1

/-- Helper computing the integer value of a Boolean mask `m : Fin d → Bool`. -/
private def natOfMask : ∀ d : ℕ, (Fin d → Bool) → ℕ
  | 0, _ => 0
  | d + 1, m => (if m 0 then 1 else 0) + 2 * natOfMask d (fun k ↦ m k.succ)

private lemma natOfMask_lt (d : ℕ) (m : Fin d → Bool) : natOfMask d m < 2 ^ d := by
  induction d with
  | zero => simp [natOfMask]
  | succ d ih =>
    simp only [natOfMask, pow_succ']
    have h := ih (fun k ↦ m k.succ)
    cases m 0 <;> simp <;> omega

private lemma testBit_natOfMask (d : ℕ) (m : Fin d → Bool) (k : Fin d) :
    (natOfMask d m).testBit k.1 = m k := by
  induction d with
  | zero => exact k.elim0
  | succ d ih =>
    refine Fin.cases ?_ ?_ k
    · simp only [natOfMask, Fin.val_zero, Nat.testBit_zero]
      cases m 0 <;> simp [Nat.add_mod]
    · intro j
      simp only [natOfMask, Fin.val_succ]
      have hdiv : ((if m 0 then 1 else 0) + 2 * natOfMask d (fun k ↦ m k.succ)) / 2 =
          natOfMask d (fun k ↦ m k.succ) := by
        cases m 0
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          omega
        · simp only [↓reduceIte]
          omega
      rw [Nat.testBit_succ, hdiv, ih]

private lemma natOfMask_testBit (d : ℕ) (n : ℕ) (hn : n < 2 ^ d) :
    natOfMask d (fun k : Fin d ↦ n.testBit k.1) = n := by
  induction d generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    simp only [natOfMask]
    omega
  | succ d ih =>
    simp only [natOfMask, Fin.val_zero, Fin.val_succ, Nat.testBit_succ]
    have hlt : n / 2 < 2 ^ d := by
      rw [pow_succ'] at hn
      omega
    rw [ih (n / 2) hlt]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · have hb : (2 * k).testBit 0 = false := by
        rw [Nat.testBit_zero]
        simp
      simp only [hb, Bool.false_eq_true, ↓reduceIte, zero_add]
      omega
    · have hb : (2 * k + 1).testBit 0 = true := by
        rw [Nat.testBit_zero]
        simp [Nat.add_mod]
      simp only [hb, ↓reduceIte]
      omega

/-- Encode a Boolean prefix assignment `m : Fin d → Bool` as a `d`-bit chunk ID `Fin (2 ^ d)`. -/
public def idOfMask (d : ℕ) (m : Fin d → Bool) : Fin (2 ^ d) :=
  ⟨natOfMask d m, natOfMask_lt d m⟩

/-- Decoding the chunk ID of a mask recovers the mask. -/
@[simp]
public theorem maskOfId_idOfMask (d : ℕ) (m : Fin d → Bool) :
    maskOfId d (idOfMask d m) = m :=
  funext (testBit_natOfMask d m)

/-- Encoding the mask of a chunk ID recovers the chunk ID. -/
@[simp]
public theorem idOfMask_maskOfId (d : ℕ) (cid : Fin (2 ^ d)) :
    idOfMask d (maskOfId d cid) = cid :=
  Fin.ext (natOfMask_testBit d cid.1 cid.2)

/-- Canonical equivalence `Fin (2 ^ d) ≃ (Fin d → Bool)` between `d`-bit chunk IDs and
IN/OUT prefix assignments (`main.tex:371-375`). -/
public def chunkIdEquiv (d : ℕ) : Fin (2 ^ d) ≃ (Fin d → Bool) where
  toFun := maskOfId d
  invFun := idOfMask d
  left_inv := idOfMask_maskOfId d
  right_inv := maskOfId_idOfMask d

/-- The chunk determined by assigning prefix `P` according to Boolean mask `m`. -/
public def splitPins (P : List ℕ) (m : Fin P.length → Bool) : Chunk where
  forcedIn := (Finset.univ.filter (fun k : Fin P.length ↦ m k = true)).image (fun k ↦ P[k])
  forcedOut := (Finset.univ.filter (fun k : Fin P.length ↦ m k = false)).image (fun k ↦ P[k])

/-- Extend a base chunk `c` with IN/OUT assignments on split prefix `P`. -/
public def extendChunk (c : Chunk) (P : List ℕ) (m : Fin P.length → Bool) : Chunk where
  forcedIn := c.forcedIn ∪ (splitPins P m).forcedIn
  forcedOut := c.forcedOut ∪ (splitPins P m).forcedOut

/-- The chunk generated from base chunk `c`, split prefix `P`, and `d`-bit chunk ID `cid`
(`main.tex:371-375`). -/
public def chunkFromId (c : Chunk) (P : List ℕ) (cid : Fin (2 ^ P.length)) : Chunk :=
  extendChunk c P (maskOfId P.length cid)

/-- Membership in `(splitPins P m).forcedIn`. -/
public theorem mem_splitPins_forcedIn {P : List ℕ} {m : Fin P.length → Bool} {v : ℕ} :
    v ∈ (splitPins P m).forcedIn ↔ ∃ k : Fin P.length, m k = true ∧ P[k] = v := by
  simp [splitPins]

/-- Membership in `(splitPins P m).forcedOut`. -/
public theorem mem_splitPins_forcedOut {P : List ℕ} {m : Fin P.length → Bool} {v : ℕ} :
    v ∈ (splitPins P m).forcedOut ↔ ∃ k : Fin P.length, m k = false ∧ P[k] = v := by
  simp [splitPins]

/-- `x` satisfies `extendChunk c P m` iff `x` satisfies `c` and agrees with `m` on `P`. -/
public theorem satisfies_extendChunk_iff (c : Chunk) (P : List ℕ) (m : Fin P.length → Bool)
    (x : ℕ → Bool) :
    (extendChunk c P m).Satisfies x ↔ c.Satisfies x ∧ ∀ k : Fin P.length, x P[k] = m k := by
  simp only [Chunk.Satisfies, extendChunk, Finset.mem_union, mem_splitPins_forcedIn,
    mem_splitPins_forcedOut]
  constructor
  · rintro ⟨hin, hout⟩
    refine ⟨⟨fun v hv ↦ hin v (Or.inl hv), fun v hv ↦ hout v (Or.inl hv)⟩, fun k ↦ ?_⟩
    cases hmk : m k
    · exact hout P[k] (Or.inr ⟨k, hmk, rfl⟩)
    · exact hin P[k] (Or.inr ⟨k, hmk, rfl⟩)
  · rintro ⟨⟨hin, hout⟩, hagree⟩
    refine ⟨?_, ?_⟩
    · rintro v (hv | ⟨k, hmk, rfl⟩)
      · exact hin v hv
      · rw [hagree k, hmk]
    · rintro v (hv | ⟨k, hmk, rfl⟩)
      · exact hout v hv
      · rw [hagree k, hmk]

/-- `(extendChunk c P m).forcedIn ⊆ Finset.Icc 1 N` whenever both `c.forcedIn` and `P` lie in
`[1, N]`. -/
public theorem forcedIn_extendChunk_subset {N : ℕ} {c : Chunk} {P : List ℕ}
    (hc : c.forcedIn ⊆ Finset.Icc 1 N) (hP : ∀ v ∈ P, v ∈ Finset.Icc 1 N)
    (m : Fin P.length → Bool) :
    (extendChunk c P m).forcedIn ⊆ Finset.Icc 1 N := by
  intro v hv
  simp only [extendChunk, Finset.mem_union, mem_splitPins_forcedIn] at hv
  rcases hv with hv | ⟨k, -, rfl⟩
  · exact hc hv
  · exact hP P[k] (List.getElem_mem k.2)

/-- **Exact partition across chunk IDs** (`main.tex:371-375`): every assignment `x` satisfying
base chunk `c` satisfies `chunkFromId c P cid` for a unique `cid : Fin (2 ^ P.length)`. -/
public theorem existsUnique_chunkId_satisfies (c : Chunk) (P : List ℕ) {x : ℕ → Bool}
    (hx : c.Satisfies x) :
    ∃! cid : Fin (2 ^ P.length), (chunkFromId c P cid).Satisfies x := by
  refine ⟨idOfMask P.length (fun k ↦ x P[k]), ?_, ?_⟩
  · change (extendChunk c P (maskOfId P.length (idOfMask P.length fun k ↦ x P[k]))).Satisfies x
    rw [maskOfId_idOfMask, satisfies_extendChunk_iff]
    exact ⟨hx, fun _ ↦ rfl⟩
  · intro cid hcid
    rw [chunkFromId, satisfies_extendChunk_iff] at hcid
    apply (chunkIdEquiv P.length).injective
    funext k
    change maskOfId P.length cid k = maskOfId P.length (idOfMask P.length (fun j ↦ x P[j])) k
    rw [maskOfId_idOfMask, ← hcid.2 k]

/-- The finset of chunk IDs surviving AP-prefix pruning (`main.tex:377-383`). -/
public def survivingChunkIds (c : Chunk) (P : List ℕ) : Finset (Fin (2 ^ P.length)) :=
  Finset.univ.filter fun cid ↦ ThreeAPFree ((chunkFromId c P cid).forcedIn : Set ℕ)

/-- Membership characterization for `survivingChunkIds`. -/
public theorem mem_survivingChunkIds {c : Chunk} {P : List ℕ} {cid : Fin (2 ^ P.length)} :
    cid ∈ survivingChunkIds c P ↔ (chunkFromId c P cid).APFree := by
  simp [survivingChunkIds, Chunk.APFree]

/-- **Completeness and soundness of AP-pruned witness-variable splitting** (`main.tex:371-383`):
a base chunk `c` is feasible iff at least one surviving AP-pruned child chunk is feasible. -/
public theorem chunk_feasible_iff_exists_surviving {N K : ℕ} {c : Chunk} {P : List ℕ}
    (hc : c.forcedIn ⊆ Finset.Icc 1 N) (hP : ∀ v ∈ P, v ∈ Finset.Icc 1 N) :
    c.Feasible N K ↔
      ∃ cid ∈ survivingChunkIds c P, (chunkFromId c P cid).Feasible N K := by
  constructor
  · rintro ⟨x, hmod, hsat⟩
    obtain ⟨cid, hcidSat, -⟩ := existsUnique_chunkId_satisfies c P hsat
    have hfeas : (chunkFromId c P cid).Feasible N K := ⟨x, hmod, hcidSat⟩
    have hap : (chunkFromId c P cid).APFree := by
      by_contra hnot
      exact Chunk.not_feasible_of_not_apFree (forcedIn_extendChunk_subset hc hP _) hnot hfeas
    exact ⟨cid, mem_survivingChunkIds.mpr hap, hfeas⟩
  · rintro ⟨cid, -, x, hmod, hsat⟩
    rw [chunkFromId, satisfies_extendChunk_iff] at hsat
    exact ⟨x, hmod, hsat.1⟩

/-- Infeasibility equivalence for AP-pruned splitting: `c` is infeasible iff every surviving
AP-pruned chunk is infeasible. -/
public theorem chunk_infeasible_iff_forall_surviving {N K : ℕ} {c : Chunk} {P : List ℕ}
    (hc : c.forcedIn ⊆ Finset.Icc 1 N) (hP : ∀ v ∈ P, v ∈ Finset.Icc 1 N) :
    ¬ c.Feasible N K ↔
      ∀ cid ∈ survivingChunkIds c P, ¬ (chunkFromId c P cid).Feasible N K := by
  rw [chunk_feasible_iff_exists_surviving hc hP]
  push Not
  rfl

/-! ### 3. Survival counts under AP-prefix pruning (§2.2, `12,582,912` at depth 24) -/

/-- When `c.forcedIn ∪ P.toFinset` is itself 3-AP-free, all `2 ^ P.length` chunks survive
AP-prefix pruning. -/
public theorem card_survivingChunkIds_of_threeAPFree {c : Chunk} {P : List ℕ}
    (hfree : ThreeAPFree ((c.forcedIn ∪ P.toFinset : Finset ℕ) : Set ℕ)) :
    #(survivingChunkIds c P) = 2 ^ P.length := by
  have hall : survivingChunkIds c P = Finset.univ := by
    ext cid
    simp only [mem_survivingChunkIds, Finset.mem_univ, iff_true, Chunk.APFree]
    refine hfree.mono ?_
    intro v hv
    have hv' : v ∈ (chunkFromId c P cid).forcedIn := Finset.mem_coe.mp hv
    simp only [chunkFromId, extendChunk, Finset.mem_union, mem_splitPins_forcedIn] at hv'
    refine Finset.mem_coe.mpr (Finset.mem_union.mpr ?_)
    rcases hv' with h | ⟨k, -, rfl⟩
    · exact Or.inl h
    · exact Or.inr (List.mem_toFinset.mpr (List.getElem_mem k.2))
  rw [hall, Finset.card_univ, Fintype.card_fin]

/-- **Exact `3/4` survival count theorem** (`main.tex:381-383`): if AP-prefix pruning eliminates
precisely those assignments that pin two distinct prefix indices `i₀ ≠ j₀` simultaneously IN
(e.g., forming a 3-AP with a forced endpoint), then exactly `3 * 2 ^ (d - 2)` chunks survive. -/
public theorem card_survivingChunkIds_of_single_forbidden_pair {c : Chunk} {P : List ℕ}
    {i₀ j₀ : Fin P.length} (hne : i₀ ≠ j₀)
    (hchar : ∀ m : Fin P.length → Bool,
      ThreeAPFree ((extendChunk c P m).forcedIn : Set ℕ) ↔ ¬ (m i₀ = true ∧ m j₀ = true)) :
    #(survivingChunkIds c P) = 3 * 2 ^ (P.length - 2) := by
  have hge2 : 2 ≤ P.length := by
    by_contra hlt
    have : i₀.1 = j₀.1 := by omega
    exact hne (Fin.ext this)
  have hbij : #(survivingChunkIds c P) =
      #(Finset.univ.filter fun m : Fin P.length → Bool ↦ ¬ (m i₀ = true ∧ m j₀ = true)) := by
    refine Finset.card_bij (fun cid _ ↦ maskOfId P.length cid) ?_ ?_ ?_
    · intro cid hcid
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hchar (maskOfId P.length cid)).mp (mem_survivingChunkIds.mp hcid)
    · intro cid₁ _ cid₂ _ hEq
      exact (chunkIdEquiv P.length).injective hEq
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      refine ⟨idOfMask P.length m, ?_, (chunkIdEquiv P.length).apply_symm_apply m⟩
      rw [mem_survivingChunkIds, Chunk.APFree, chunkFromId,
        show maskOfId P.length (idOfMask P.length m) = m from
          (chunkIdEquiv P.length).apply_symm_apply m]
      exact (hchar m).mpr hm
  rw [hbij]
  have hbad : #(Finset.univ.filter fun m : Fin P.length → Bool ↦ m i₀ = true ∧ m j₀ = true) =
      2 ^ (P.length - 2) := by
    let S : Finset (Fin P.length) := Finset.univ.erase i₀ |>.erase j₀
    have hcardS : #S = P.length - 2 := by
      have hj : j₀ ∈ Finset.univ.erase i₀ :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₀⟩
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]
      omega
    have heq : #(Finset.univ.filter fun m : Fin P.length → Bool ↦ m i₀ = true ∧ m j₀ = true) =
        Fintype.card (S → Bool) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun m _ k ↦ m k.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro m₁ hm₁ m₂ hm₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
        funext k
        by_cases hk1 : k = i₀
        · rw [hk1, hm₁.1, hm₂.1]
        · by_cases hk2 : k = j₀
          · rw [hk2, hm₁.2, hm₂.2]
          · have hkS : k ∈ S :=
              Finset.mem_erase.mpr ⟨hk2, Finset.mem_erase.mpr ⟨hk1, Finset.mem_univ k⟩⟩
            exact congrFun hEq ⟨k, hkS⟩
      · intro f _
        refine ⟨fun k ↦ if hk : k ∈ S then f ⟨k, hk⟩ else true, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hi : i₀ ∉ S := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
          have hj : j₀ ∉ S := fun h ↦ (Finset.mem_erase.mp h).1 rfl
          simp [hi, hj]
        · funext ⟨k, hk⟩
          simp [hk]
    rw [heq, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hcardS]
  have hcompl :
      #(Finset.univ.filter fun m : Fin P.length → Bool ↦ ¬ (m i₀ = true ∧ m j₀ = true)) +
      #(Finset.univ.filter fun m : Fin P.length → Bool ↦ m i₀ = true ∧ m j₀ = true) =
      #(Finset.univ : Finset (Fin P.length → Bool)) := by
    have hd : Disjoint
        (Finset.univ.filter fun m : Fin P.length → Bool ↦ ¬ (m i₀ = true ∧ m j₀ = true))
        (Finset.univ.filter fun m : Fin P.length → Bool ↦ m i₀ = true ∧ m j₀ = true) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact h1.2 h2.2
    have hu :
        (Finset.univ.filter fun m : Fin P.length → Bool ↦ ¬ (m i₀ = true ∧ m j₀ = true)) ∪
        (Finset.univ.filter fun m : Fin P.length → Bool ↦ m i₀ = true ∧ m j₀ = true) =
        Finset.univ := by
      ext m
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _ |> Or.symm
    rw [← Finset.card_union_of_disjoint hd, hu]
  have htot : #(Finset.univ : Finset (Fin P.length → Bool)) = 4 * 2 ^ (P.length - 2) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpow : 2 ^ P.length = 2 ^ (2 + (P.length - 2)) := by congr 1; omega
    rw [hpow, pow_add]
    norm_num
  omega

/-- Numerical instantiation of the `3/4` survival count at depth `24`:
`3 * 2 ^ (24 - 2) = 12,582,912` (`main.tex:382`, `main.tex:277`). -/
public theorem depth24_three_quarters_count : 3 * 2 ^ (24 - 2) = 12582912 := by
  norm_num

/-! ### 4. Within-prefix reorder invariance (§3.5) -/

/-- Helper: a permutation between duplicate-free lists induces an index equivalence preserving
entries. -/
private lemma exists_index_equiv_of_perm {P P' : List ℕ} (hnd : P.Nodup) (hperm : P'.Perm P) :
    ∃ e : Fin P.length ≃ Fin P'.length, ∀ k : Fin P.length, P'[e k] = P[k] := by
  classical
  have hnd' : P'.Nodup := hperm.nodup_iff.mpr hnd
  have hlen : P'.length = P.length := hperm.length_eq
  have hmem : ∀ k : Fin P.length, P[k] ∈ P' := fun k ↦ hperm.mem_iff.mpr (List.getElem_mem k.2)
  let f : Fin P.length → Fin P'.length := fun k ↦
    ⟨P'.idxOf P[k], List.idxOf_lt_length_iff.mpr (hmem k)⟩
  have hf_eq : ∀ k : Fin P.length, P'[f k] = P[k] := fun k ↦
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem k))
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have hval : P[k₁] = P[k₂] := by rw [← hf_eq k₁, ← hf_eq k₂, h]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hlen]⟩
  exact ⟨Equiv.ofBijective f hf_bij, hf_eq⟩

/-- **Within-prefix variable reorder invariance** (`main.tex:829-834`): permuting the order of
variables in a duplicate-free split prefix `P` leaves the exact finset of surviving AP-pruned
chunks invariant. -/
public theorem survivingChunks_perm_eq (c : Chunk) {P P' : List ℕ} (hnd : P.Nodup)
    (hperm : P'.Perm P) :
    (survivingChunkIds c P').image (chunkFromId c P') =
      (survivingChunkIds c P).image (chunkFromId c P) := by
  obtain ⟨e, he⟩ := exists_index_equiv_of_perm hnd hperm
  have heSymm : ∀ j : Fin P'.length, P[e.symm j] = P'[j] := fun j ↦ by
    simpa using (he (e.symm j)).symm
  have hchunk : ∀ m : Fin P.length → Bool,
      extendChunk c P' (m ∘ e.symm) = extendChunk c P m := by
    intro m
    ext v
    · simp only [extendChunk, Finset.mem_union, mem_splitPins_forcedIn, Function.comp_apply]
      constructor
      · rintro (hv | ⟨j, hmj, rfl⟩)
        · exact Or.inl hv
        · exact Or.inr ⟨e.symm j, hmj, heSymm j⟩
      · rintro (hv | ⟨k, hmk, rfl⟩)
        · exact Or.inl hv
        · refine Or.inr ⟨e k, ?_, he k⟩
          rwa [e.symm_apply_apply]
    · simp only [extendChunk, Finset.mem_union, mem_splitPins_forcedOut, Function.comp_apply]
      constructor
      · rintro (hv | ⟨j, hmj, rfl⟩)
        · exact Or.inl hv
        · exact Or.inr ⟨e.symm j, hmj, heSymm j⟩
      · rintro (hv | ⟨k, hmk, rfl⟩)
        · exact Or.inl hv
        · refine Or.inr ⟨e k, ?_, he k⟩
          rwa [e.symm_apply_apply]
  ext ch
  simp only [Finset.mem_image, mem_survivingChunkIds, Chunk.APFree, chunkFromId]
  constructor
  · rintro ⟨cid', hfree', rfl⟩
    let m : Fin P.length → Bool := maskOfId P'.length cid' ∘ e
    let cid : Fin (2 ^ P.length) := idOfMask P.length m
    have hm : maskOfId P.length cid = m := maskOfId_idOfMask P.length m
    have hcomp : m ∘ e.symm = maskOfId P'.length cid' := by
      funext j
      simp [m]
    have hEq : extendChunk c P (maskOfId P.length cid) =
        extendChunk c P' (maskOfId P'.length cid') := by
      rw [hm, ← hchunk m, hcomp]
    exact ⟨cid, by rwa [hEq], hEq⟩
  · rintro ⟨cid, hfree, rfl⟩
    let m' : Fin P'.length → Bool := maskOfId P.length cid ∘ e.symm
    let cid' : Fin (2 ^ P'.length) := idOfMask P'.length m'
    have hm' : maskOfId P'.length cid' = m' := maskOfId_idOfMask P'.length m'
    have hEq : extendChunk c P' (maskOfId P'.length cid') =
        extendChunk c P (maskOfId P.length cid) := by
      rw [hm']
      exact hchunk (maskOfId P.length cid)
    exact ⟨cid', by rwa [hEq], hEq⟩

/-- **Invariant surviving chunk count under prefix reordering** (`main.tex:829-834`): permuting
a duplicate-free split prefix disjoint from `c.forcedIn` and `c.forcedOut` preserves the exact
number of surviving AP-pruned chunk IDs. -/
public theorem card_survivingChunkIds_perm_eq (c : Chunk) {P P' : List ℕ} (hnd : P.Nodup)
    (hperm : P'.Perm P) :
    #(survivingChunkIds c P') = #(survivingChunkIds c P) := by
  obtain ⟨e, he⟩ := exists_index_equiv_of_perm hnd hperm
  have heSymm : ∀ j : Fin P'.length, P[e.symm j] = P'[j] := fun j ↦ by
    simpa using (he (e.symm j)).symm
  have hchunk : ∀ m : Fin P.length → Bool,
      (extendChunk c P' (m ∘ e.symm)).forcedIn = (extendChunk c P m).forcedIn := by
    intro m
    ext v
    simp only [extendChunk, Finset.mem_union, mem_splitPins_forcedIn, Function.comp_apply]
    constructor
    · rintro (hv | ⟨j, hmj, rfl⟩)
      · exact Or.inl hv
      · exact Or.inr ⟨e.symm j, hmj, heSymm j⟩
    · rintro (hv | ⟨k, hmk, rfl⟩)
      · exact Or.inl hv
      · refine Or.inr ⟨e k, ?_, he k⟩
        rwa [e.symm_apply_apply]
  refine Finset.card_bij
    (fun cid' _ ↦ idOfMask P.length (maskOfId P'.length cid' ∘ e)) ?_ ?_ ?_
  · intro cid' hcid'
    rw [mem_survivingChunkIds, Chunk.APFree, chunkFromId, maskOfId_idOfMask]
    have hEq := hchunk (maskOfId P'.length cid' ∘ e)
    have hcomp : (maskOfId P'.length cid' ∘ e) ∘ e.symm = maskOfId P'.length cid' := by
      funext j; simp
    rw [hcomp] at hEq
    rw [← hEq]
    exact mem_survivingChunkIds.mp hcid'
  · intro cid₁' _ cid₂' _ hEq
    have hm := congrArg (maskOfId P.length) hEq
    rw [maskOfId_idOfMask, maskOfId_idOfMask] at hm
    apply (chunkIdEquiv P'.length).injective
    funext j
    change maskOfId P'.length cid₁' j = maskOfId P'.length cid₂' j
    have h := congrFun hm (e.symm j)
    simpa [Function.comp_apply] using h
  · intro cid hcid
    refine ⟨idOfMask P'.length (maskOfId P.length cid ∘ e.symm), ?_, ?_⟩
    · rw [mem_survivingChunkIds, Chunk.APFree, chunkFromId, maskOfId_idOfMask, hchunk]
      exact mem_survivingChunkIds.mp hcid
    · apply (chunkIdEquiv P.length).injective
      change maskOfId P.length (idOfMask P.length _) = maskOfId P.length cid
      rw [maskOfId_idOfMask]
      funext k
      simp [Function.comp_apply]

/-! ### 5. Recursive refinement trees and end-to-end proof completeness (§2.4, §2.5, §5.3) -/

/-- Inductive proof-state refinement tree (`main.tex:421-458`, `main.tex:488-490`): each internal
node refines a chunk `c` by splitting on a variable list `Q` and recursively refining every
surviving AP-pruned subchunk. -/
public inductive RefinementTree : Chunk → Type
  /-- A terminal leaf chunk (to be closed directly by a solver or certificate). -/
  | leaf (c : Chunk) : RefinementTree c
  /-- An internal refinement step splitting `c` on variable list `Q` across all AP-pruned
  surviving subchunks. -/
  | split (c : Chunk) (Q : List ℕ)
      (children : ∀ cid ∈ survivingChunkIds c Q, RefinementTree (chunkFromId c Q cid)) :
      RefinementTree c

/-- Predicate stating that every split variable in a refinement tree lies in `[1, N]` and every
leaf chunk is infeasible for `(N, K)`. -/
public def RefinementTree.AllLeavesInfeasible (N K : ℕ) :
    {c : Chunk} → RefinementTree c → Prop
  | c, .leaf _ => ¬ c.Feasible N K
  | _, .split _ Q children =>
      (∀ v ∈ Q, v ∈ Finset.Icc 1 N) ∧
        ∀ cid (h : cid ∈ survivingChunkIds _ Q), (children cid h).AllLeavesInfeasible N K

/-- Equation lemma for `RefinementTree.AllLeavesInfeasible` on a leaf node. -/
@[simp]
public theorem RefinementTree.allLeavesInfeasible_leaf (N K : ℕ) (c : Chunk) :
    (RefinementTree.leaf c).AllLeavesInfeasible N K ↔ ¬ c.Feasible N K :=
  Iff.rfl

/-- Equation lemma for `RefinementTree.AllLeavesInfeasible` on a split node. -/
public theorem RefinementTree.allLeavesInfeasible_split (N K : ℕ) (c : Chunk) (Q : List ℕ)
    (children : ∀ cid ∈ survivingChunkIds c Q, RefinementTree (chunkFromId c Q cid)) :
    (RefinementTree.split c Q children).AllLeavesInfeasible N K ↔
      (∀ v ∈ Q, v ∈ Finset.Icc 1 N) ∧
        ∀ cid (h : cid ∈ survivingChunkIds c Q), (children cid h).AllLeavesInfeasible N K :=
  Iff.rfl

/-- **Soundness of recursive refinement** (`main.tex:421-458`, `main.tex:1243-1251`):
if `c.forcedIn ⊆ [1, N]` and a refinement tree rooted at `c` has all leaves infeasible for `(N, K)`,
then `c` itself is infeasible for `(N, K)`. -/
public theorem not_feasible_of_refinementTree {N K : ℕ} {c : Chunk}
    (hc : c.forcedIn ⊆ Finset.Icc 1 N) (t : RefinementTree c)
    (hclosed : t.AllLeavesInfeasible N K) :
    ¬ c.Feasible N K := by
  induction t with
  | leaf c => exact hclosed
  | split c Q children ih =>
    obtain ⟨hQ, hchildren⟩ := hclosed
    rw [chunk_infeasible_iff_forall_surviving hc hQ]
    intro cid hcid
    exact ih cid hcid (forcedIn_extendChunk_subset hc hQ _) (hchildren cid hcid)

/-- **End-to-end upper-bound certification theorem** (`main.tex:1243-1265`):
assuming `1 ≤ N`, `1 ≤ K`, and `r_3(N - 1) < K`, if a recursive refinement tree rooted at the
endpoint-forced chunk `⟨{1, N}, ∅⟩` closes every leaf as infeasible for `(N, K)`, then
`r_3(N) ≤ K - 1`. -/
public theorem rothNumberNat_le_pred_of_refinementTree {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hprev : rothNumberNat (N - 1) < K)
    (t : RefinementTree ⟨{1, N}, ∅⟩)
    (hclosed : t.AllLeavesInfeasible N K) :
    rothNumberNat N ≤ K - 1 := by
  have hendSub : ({1, N} : Finset ℕ) ⊆ Finset.Icc 1 N := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hrootInfeas : ¬ (Chunk.mk {1, N} ∅).Feasible N K :=
    not_feasible_of_refinementTree hendSub t hclosed
  rw [rothNumberNat_le_pred_iff_decisionForm_infeasible hK]
  rintro ⟨x, hmod⟩
  obtain ⟨hfree, hcard⟩ := (satisfies_decisionFormModel_iff N K x).mp hmod
  have hend := endpoint_forcing hN hprev (supportOn_subset N x) hfree hcard
  apply hrootInfeas
  refine ⟨x, hmod, ?_, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact (mem_supportOn.mp hend.1).2.2
  · exact (mem_supportOn.mp hend.2).2.2

/-- **Single-layer depth-`d` sweep certification** (`main.tex:1249-1251`):
closing every surviving AP-pruned chunk of a split prefix `P ⊆ [1, N]` over the endpoint-forced
root chunk certifies `r_3(N) ≤ K - 1`. -/
public theorem rothNumberNat_le_pred_of_depth_sweep {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hprev : rothNumberNat (N - 1) < K) {P : List ℕ} (hP : ∀ v ∈ P, v ∈ Finset.Icc 1 N)
    (hsweep : ∀ cid ∈ survivingChunkIds ⟨{1, N}, ∅⟩ P,
      ¬ (chunkFromId ⟨{1, N}, ∅⟩ P cid).Feasible N K) :
    rothNumberNat N ≤ K - 1 :=
  rothNumberNat_le_pred_of_refinementTree hN hK hprev
    (RefinementTree.split ⟨{1, N}, ∅⟩ P fun _ _ ↦ RefinementTree.leaf _)
    ⟨hP, hsweep⟩

end Papers.arxiv_2606_04016
