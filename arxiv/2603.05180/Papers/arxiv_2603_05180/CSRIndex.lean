module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Dimitropoulos, Achilleas
   Michalopoulos, Dimitrios Tsitsigkos, Nikos Mamoulis, "CRISP: Correlation-Resilient Indexing
   via Subspace Partitioning", arXiv:2603.05180, https://arxiv.org/abs/2603.05180. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05180.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Cache-Coherent CSR Indexing, Dual-Mode Query Engine, and Complexity (`arXiv:2603.05180`)

Formalization of Sections 4.2, 4.3 (Algorithm 1, `alg:dual_query`), and 4.4 of
*CRISP: Correlation-Resilient Indexing via Subspace Partitioning*
(`main.tex`, `arXiv:2603.05180`):

## Main definitions

- `Papers.arxiv_2603_05180.SubspaceCSR`, `SubspaceCSR.Represents`, `buildSubspaceCSR`:
  Per-subspace Compressed Sparse Row (CSR) layout (`Offsets` of length `C + 1`, contiguous
  `ids` of length `N`), faithful representation predicate, and constructive builder
  (`main.tex:412-418`).
- `Papers.arxiv_2603_05180.CrispCSRIndex`, `CrispCSRIndex.Represents`,
  `buildCrispCSRIndex`: Multi-subspace CSR index across `M` subspaces with `K × K` IMI cells
  (`main.tex:412-423`).
- `Papers.arxiv_2603_05180.accumulateScores`, `exactVerifyNearest`: Algorithm 1's dual-mode
  CSR collision score accumulator (`main.tex:336-374`) and Stage 3 exact `L²` nearest-neighbor
  verifier for Guaranteed Mode (`main.tex:367-372`, `499-504`).
- `Papers.arxiv_2603_05180.crispSpaceUsage`, `inPlacePeakMemory`, `decoupledPeakMemory`,
  `verificationCost`: Exact space and verification cost formulas from Section 4.4
  (`main.tex:506-518`).

## Main results

- `Papers.arxiv_2603_05180.buildSubspaceCSR_represents`, `SubspaceCSR.mem_bucketList_iff`,
  `SubspaceCSR.bucketList_nodup`, `SubspaceCSR.bucketList_length`: Exact correctness and
  contiguity of CSR posting lists (`main.tex:412-423`).
- `Papers.arxiv_2603_05180.accumulateScores_guaranteed_eq_collisionCount`: Algorithm 1 in
  Guaranteed Mode (`φ = 0`) computes the exact subspace collision count `S_col` of Eq. (1).
- `Papers.arxiv_2603_05180.collisionCount_le_accumulateScores_optimized`,
  `accumulateScores_optimized_le_two_mul`, `candidateSet_guaranteed_subset_optimized`:
  Weighted-scoring dominance bounds in Optimized Mode (`φ = 1`, `main.tex:456-467`).
- `Papers.arxiv_2603_05180.guaranteed_exactVerify_of_mem_candidateSet`,
  `guaranteed_exactVerify_eq_of_unique`: Exactness of Stage 3 verification in Guaranteed Mode
  whenever the true nearest neighbor enters the candidate set (`main.tex:367-372`, `503`).
- `Papers.arxiv_2603_05180.inPlacePeakMemory_le_decoupled`,
  `crispSpaceUsage_le_linear`, `crispSpaceUsage_isBigO_fixedK`: Memory-footprint bounds
  matching Section 4.4 (`main.tex:509-515`).
-/

public section

namespace Papers.arxiv_2603_05180

/-! ### Per-Subspace CSR Index Structure (Section 4.2) -/

/-- Per-subspace Compressed Sparse Row (CSR) inverted index for `N` data points partitioned
across `C` cells (`C = K²` for a `K × K` IMI grid, `main.tex:412-418`). -/
@[ext]
structure SubspaceCSR (N C : ℕ) where
  /-- Offset array of length `C + 1` delimiting the start and end of each cell's contiguous
  posting list (`main.tex:415`). -/
  offsets : Fin (C + 1) → ℕ
  /-- Contiguous array of `N` point identifiers grouped by cell (`main.tex:417`). -/
  ids : Fin N → Fin N

/-- Posting list of cell `c` streamed from the contiguous segment
`ids[offsets c .. offsets (c + 1))` (`main.tex:415-423`). -/
def SubspaceCSR.bucketList {N C : ℕ} (csr : SubspaceCSR N C) (c : Fin C) : List (Fin N) :=
  ((List.finRange N).filter fun j ↦
    decide (csr.offsets c.castSucc ≤ j.val ∧ j.val < csr.offsets c.succ)).map csr.ids

/-- Faithful CSR representation invariant for a point-to-cell assignment `assign : Fin N → Fin C`
(`main.tex:412-418`). -/
structure SubspaceCSR.Represents {N C : ℕ} (csr : SubspaceCSR N C)
    (assign : Fin N → Fin C) : Prop where
  /-- The offset array starts at `0`. -/
  offsets_zero : csr.offsets 0 = 0
  /-- The final offset equals the dataset size `N`. -/
  offsets_last : csr.offsets (Fin.last C) = N
  /-- Offsets are nondecreasing across cells. -/
  offsets_mono : Monotone csr.offsets
  /-- The contiguous ID array is a bijection (permutation) of `Fin N`. -/
  ids_bijective : Function.Bijective csr.ids
  /-- Every slot in cell `c`'s contiguous range stores a point assigned to cell `c`. -/
  slot_cell : ∀ (c : Fin C) (j : Fin N),
    csr.offsets c.castSucc ≤ j.val → j.val < csr.offsets c.succ →
      assign (csr.ids j) = c

/-- Every valid slot index `j : Fin N` falls into a unique cell interval
`[offsets c, offsets (c + 1))`. -/
theorem SubspaceCSR.exists_slot_interval {N C : ℕ} {csr : SubspaceCSR N C}
    {assign : Fin N → Fin C} (h : csr.Represents assign) (j : Fin N) :
    ∃ c : Fin C, csr.offsets c.castSucc ≤ j.val ∧ j.val < csr.offsets c.succ := by
  have hlt_last : j.val < csr.offsets (Fin.last C) := by
    rw [h.offsets_last]
    exact j.isLt
  have hle_zero : csr.offsets 0 ≤ j.val := by
    rw [h.offsets_zero]
    exact Nat.zero_le _
  let P : ℕ → Prop := fun k ↦ ∃ hk : k ≤ C, j.val < csr.offsets ⟨k, Nat.lt_succ_of_le hk⟩
  have hex : ∃ k, P k := ⟨C, le_rfl, hlt_last⟩
  classical
  let m := Nat.find hex
  have hm : P m := Nat.find_spec hex
  obtain ⟨hm_le, hm_lt⟩ := hm
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    have h0 : (⟨m, Nat.lt_succ_of_le hm_le⟩ : Fin (C + 1)) = 0 := Fin.ext hm_eq
    rw [h0] at hm_lt
    exact not_lt_of_ge hle_zero hm_lt
  have hpred_lt : m - 1 < C := by omega
  let c : Fin C := ⟨m - 1, hpred_lt⟩
  have hc_succ : c.succ = ⟨m, Nat.lt_succ_of_le hm_le⟩ := by
    ext
    change (m - 1) + 1 = m
    omega
  have hnot : ¬ P (m - 1) := Nat.find_min hex (by omega)
  have hge : csr.offsets c.castSucc ≤ j.val := by
    by_contra hlt
    exact hnot ⟨by omega, lt_of_not_ge hlt⟩
  refine ⟨c, hge, ?_⟩
  rwa [hc_succ]

/-- Contiguous bucket membership equivalence: `x` lies in `csr.bucketList c` iff `assign x = c`
(`main.tex:412-423`). -/
theorem SubspaceCSR.mem_bucketList_iff {N C : ℕ} {csr : SubspaceCSR N C}
    {assign : Fin N → Fin C} (h : csr.Represents assign) (c : Fin C) (x : Fin N) :
    x ∈ csr.bucketList c ↔ assign x = c := by
  simp only [SubspaceCSR.bucketList, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
    exact h.slot_cell c j hj1 hj2
  · intro hx
    obtain ⟨j, hj⟩ := h.ids_bijective.surjective x
    obtain ⟨c', hc'1, hc'2⟩ := SubspaceCSR.exists_slot_interval h j
    have hcell : assign (csr.ids j) = c' := h.slot_cell c' j hc'1 hc'2
    rw [hj, hx] at hcell
    subst hcell
    exact ⟨j, ⟨hc'1, hc'2⟩, hj⟩

/-- Each CSR bucket list contains no duplicate point identifiers. -/
theorem SubspaceCSR.bucketList_nodup {N C : ℕ} {csr : SubspaceCSR N C}
    {assign : Fin N → Fin C} (h : csr.Represents assign) (c : Fin C) :
    (csr.bucketList c).Nodup := by
  unfold SubspaceCSR.bucketList
  exact ((List.nodup_finRange N).filter _).map h.ids_bijective.injective

/-- The length of cell `c`'s CSR posting list equals `offsets (c + 1) - offsets c` and matches
the cardinality of points assigned to cell `c`. -/
theorem SubspaceCSR.bucketList_length {N C : ℕ} {csr : SubspaceCSR N C}
    {assign : Fin N → Fin C} (h : csr.Represents assign) (c : Fin C) :
    (csr.bucketList c).length = csr.offsets c.succ - csr.offsets c.castSucc := by
  unfold SubspaceCSR.bucketList
  rw [List.length_map]
  have hle2 : csr.offsets c.succ ≤ N :=
    le_trans (h.offsets_mono (Fin.le_last _)) (le_of_eq h.offsets_last)
  have hlen :
      ((List.finRange N).filter fun j ↦
          decide (csr.offsets c.castSucc ≤ j.val ∧ j.val < csr.offsets c.succ)).length =
        (Finset.Ico (csr.offsets c.castSucc) (csr.offsets c.succ)).card := by
    have hnodup :
        ((List.finRange N).filter fun j ↦
          decide (csr.offsets c.castSucc ≤ j.val ∧ j.val < csr.offsets c.succ)).Nodup :=
      (List.nodup_finRange N).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
    · intro j hj
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hj
      exact Finset.mem_Ico.mpr hj
    · intro j₁ _ j₂ _ heq
      exact Fin.ext heq
    · intro m hm
      rw [Finset.mem_Ico] at hm
      refine ⟨⟨m, lt_of_lt_of_le hm.2 hle2⟩, ?_, rfl⟩
      simp [hm.1, hm.2]
  rw [hlen, Nat.card_Ico]

/-! ### Constructive CSR Builder -/

private def cellBucket {N C : ℕ} (assign : Fin N → Fin C) (c : Fin C) : List (Fin N) :=
  (List.finRange N).filter fun i ↦ decide (assign i = c)

private def flatIds {N C : ℕ} (assign : Fin N → Fin C) : List (Fin N) :=
  (List.finRange C).flatMap (cellBucket assign)

private theorem count_flatMap_eq_sum {α β : Type*} [DecidableEq β]
    (l : List α) (f : α → List β) (b : β) :
    List.count b (l.flatMap f) = (l.map fun a ↦ List.count b (f a)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.count_append, ih]

private theorem list_sum_map_eq_finset_sum {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (f : α → ℕ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    obtain ⟨ha, htl⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using ha), ih htl]

private theorem count_cellBucket {N C : ℕ} (assign : Fin N → Fin C) (c : Fin C) (i : Fin N) :
    List.count i (cellBucket assign c) = if assign i = c then 1 else 0 := by
  have hcount : List.count i (List.finRange N) = 1 := by
    rw [List.Nodup.count (List.nodup_finRange N)]
    simp
  unfold cellBucket
  by_cases h : assign i = c
  · simp [List.count_filter, h, hcount]
  · simp only [h, ↓reduceIte]
    exact List.count_eq_zero.mpr (by simp [h])

private theorem flatIds_perm {N C : ℕ} (assign : Fin N → Fin C) :
    List.Perm (flatIds assign) (List.finRange N) := by
  rw [List.perm_iff_count]
  intro i
  rw [flatIds, count_flatMap_eq_sum]
  have hcount_rhs : List.count i (List.finRange N) = 1 := by
    rw [List.Nodup.count (List.nodup_finRange N)]
    simp
  rw [hcount_rhs]
  have hmap :
      ((List.finRange C).map fun c ↦ List.count i (cellBucket assign c)) =
        (List.finRange C).map fun c ↦ if assign i = c then 1 else 0 := by
    refine List.map_congr_left fun c _ ↦ count_cellBucket assign c i
  rw [hmap]
  rw [list_sum_map_eq_finset_sum (List.finRange C) (List.nodup_finRange C)]
  simp [List.toFinset_finRange]

private theorem flatIds_length {N C : ℕ} (assign : Fin N → Fin C) :
    (flatIds assign).length = N := by
  rw [(flatIds_perm assign).length_eq, List.length_finRange]

private theorem flatIds_nodup {N C : ℕ} (assign : Fin N → Fin C) :
    (flatIds assign).Nodup :=
  (flatIds_perm assign).nodup_iff.mpr (List.nodup_finRange N)

private theorem length_flatMap_take_finRange {N C : ℕ} (assign : Fin N → Fin C) (k : ℕ)
    (hk : k ≤ C) :
    (((List.finRange C).take k).flatMap (cellBucket assign)).length =
      ∑ c : Fin C with c.val < k, (cellBucket assign c).length := by
  rw [List.length_flatMap]
  have hnodup : ((List.finRange C).take k).Nodup := (List.nodup_finRange C).take
  rw [list_sum_map_eq_finset_sum _ hnodup]
  congr 1
  ext c
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hc
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hc
    rw [List.length_take, List.length_finRange, Nat.min_eq_left hk] at hidx
    rw [List.getElem_take, List.getElem_finRange] at hget
    rw [← hget]
    exact hidx
  · intro hc
    refine List.mem_iff_getElem.mpr ⟨c.val, ?_, ?_⟩
    · rw [List.length_take, List.length_finRange, Nat.min_eq_left hk]
      exact hc
    · rw [List.getElem_take, List.getElem_finRange]
      simp

/-- Constructive builder producing a cache-coherent `SubspaceCSR` from any cell assignment
`assign : Fin N → Fin C` by grouping identifiers contiguously by cell (`main.tex:412-418`). -/
def buildSubspaceCSR {N C : ℕ} (assign : Fin N → Fin C) : SubspaceCSR N C where
  offsets k := ∑ c : Fin C with c.val < k.val, (cellBucket assign c).length
  ids j := (flatIds assign)[j.val]'(by rw [flatIds_length]; exact j.isLt)

/-- The constructively built `buildSubspaceCSR assign` faithfully represents `assign`
(`main.tex:412-418`). -/
theorem buildSubspaceCSR_represents {N C : ℕ} (assign : Fin N → Fin C) :
    (buildSubspaceCSR assign).Represents assign where
  offsets_zero := by
    simp [buildSubspaceCSR]
  offsets_last := by
    change ∑ c : Fin C with c.val < C, (cellBucket assign c).length = N
    rw [← length_flatMap_take_finRange assign C le_rfl]
    have htake : (List.finRange C).take C = List.finRange C := by
      rw [List.take_of_length_le (by simp)]
    rw [htake]
    exact flatIds_length assign
  offsets_mono := by
    intro a b hab
    change ∑ c : Fin C with c.val < a.val, (cellBucket assign c).length ≤
      ∑ c : Fin C with c.val < b.val, (cellBucket assign c).length
    refine Finset.sum_le_sum_of_subset fun c hc ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact lt_of_lt_of_le hc hab
  ids_bijective := by
    refine (Finite.injective_iff_bijective).mp ?_
    intro j₁ j₂ heq
    have hnodup := flatIds_nodup assign
    have hval : j₁.val = j₂.val :=
      (List.Nodup.getElem_inj_iff hnodup).mp heq
    exact Fin.ext hval
  slot_cell := by
    intro c j hj1 hj2
    have hsplit :
        List.finRange C =
          (List.finRange C).take c.val ++ [c] ++ (List.finRange C).drop (c.val + 1) := by
      have h1 : (List.finRange C).take c.val ++ (List.finRange C).drop c.val = List.finRange C :=
        List.take_append_drop c.val (List.finRange C)
      have hdrop : (List.finRange C).drop c.val = c :: (List.finRange C).drop (c.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [c.isLt])]
        simp
      conv_lhs => rw [← h1, hdrop]
      simp [List.append_assoc]
    have hflat :
        flatIds assign =
          (((List.finRange C).take c.val).flatMap (cellBucket assign) ++ cellBucket assign c) ++
            ((List.finRange C).drop (c.val + 1)).flatMap (cellBucket assign) := by
      unfold flatIds
      conv_lhs => rw [hsplit]
      simp [List.flatMap_append]
    have hpre_len :
        (((List.finRange C).take c.val).flatMap (cellBucket assign)).length =
          (buildSubspaceCSR assign).offsets c.castSucc :=
      length_flatMap_take_finRange assign c.val (le_of_lt c.isLt)
    have hmid_len :
        (((List.finRange C).take c.val).flatMap (cellBucket assign) ++
            cellBucket assign c).length =
          (buildSubspaceCSR assign).offsets c.succ := by
      rw [List.length_append, hpre_len]
      change (∑ d : Fin C with d.val < c.val, (cellBucket assign d).length) +
          (cellBucket assign c).length =
        ∑ d : Fin C with d.val < c.val + 1, (cellBucket assign d).length
      have hset :
          (Finset.univ.filter fun d : Fin C ↦ d.val < c.val + 1) =
            insert c (Finset.univ.filter fun d : Fin C ↦ d.val < c.val) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hset, Finset.sum_insert]
      · omega
      · simp
    have hget_mem :
        (buildSubspaceCSR assign).ids j ∈ cellBucket assign c := by
      have hj_lt : j.val < (flatIds assign).length := by
        rw [flatIds_length]; exact j.isLt
      have h1 : (flatIds assign)[j.val]'hj_lt =
          ((((List.finRange C).take c.val).flatMap (cellBucket assign) ++
              cellBucket assign c) ++
            ((List.finRange C).drop (c.val + 1)).flatMap (cellBucket assign))[j.val]'(by
              rw [← hflat]; exact hj_lt) := by
        congr 1
      have hj_mid : j.val <
          (((List.finRange C).take c.val).flatMap (cellBucket assign) ++
            cellBucket assign c).length := by
        rw [hmid_len]; exact hj2
      have hj_pre :
          (((List.finRange C).take c.val).flatMap (cellBucket assign)).length ≤ j.val := by
        rw [hpre_len]; exact hj1
      change (flatIds assign)[j.val]'hj_lt ∈ cellBucket assign c
      rw [h1, List.getElem_append_left hj_mid, List.getElem_append_right hj_pre]
      exact List.getElem_mem _
    unfold cellBucket at hget_mem
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hget_mem
    exact hget_mem

/-! ### Multi-Subspace CSR Index and Algorithm 1 (`alg:dual_query`) -/

/-- Multi-subspace CRISP CSR index storing one `SubspaceCSR` per subspace `m ∈ Fin M`, each
partitioned into `K × K` IMI grid cells (`main.tex:412-423`). -/
@[ext]
structure CrispCSRIndex (M N K : ℕ) where
  /-- Per-subspace CSR inverted lists. -/
  subspaces : Fin M → SubspaceCSR N (K * K)

/-- Representation invariant for a multi-subspace CRISP CSR index. -/
def CrispCSRIndex.Represents {M N K : ℕ} (idx : CrispCSRIndex M N K)
    (assign : Fin M → Fin N → Fin (K * K)) : Prop :=
  ∀ m : Fin M, (idx.subspaces m).Represents (assign m)

/-- Constructive multi-subspace CRISP CSR index builder. -/
def buildCrispCSRIndex {M N K : ℕ} (assign : Fin M → Fin N → Fin (K * K)) :
    CrispCSRIndex M N K where
  subspaces m := buildSubspaceCSR (assign m)

/-- `buildCrispCSRIndex assign` faithfully represents `assign` across all `M` subspaces. -/
theorem buildCrispCSRIndex_represents {M N K : ℕ} (assign : Fin M → Fin N → Fin (K * K)) :
    (buildCrispCSRIndex assign).Represents assign :=
  fun m ↦ buildSubspaceCSR_represents (assign m)

/-- Single-subspace score update matching lines 9--19 of Algorithm 1 (`main.tex:349-361`):
iterates over the activated cell sequence `cells` in priority-queue visit order (1-indexed ranks
starting at `rank + 1`) and increments `score[id]` by `cellWeight mode kSize r` for every
`id ∈ csr.bucketList cell`. -/
def subspaceAccumulate {N C : ℕ} (csr : SubspaceCSR N C) (mode : ExecutionMode) (kSize : ℕ) :
    ℕ → List (Fin C) → (Fin N → ℕ) → (Fin N → ℕ)
  | _, [], score => score
  | rank, c :: cs, score =>
    let r := rank + 1
    let w := cellWeight mode kSize r
    let score' := (csr.bucketList c).foldl
      (fun acc id y ↦ if y = id then acc y + w else acc y) score
    subspaceAccumulate csr mode kSize r cs score'

private theorem foldl_add_weight_apply {N : ℕ} (l : List (Fin N)) (w : ℕ)
    (score : Fin N → ℕ) (x : Fin N) :
    l.foldl (fun acc id y ↦ if y = id then acc y + w else acc y) score x =
      score x + List.count x l * w := by
  induction l generalizing score with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, ih, List.count_cons]
    by_cases h : x = a
    · subst h
      simp only [↓reduceIte, beq_self_eq_true]
      ring
    · have hne : (a == x) = false := beq_false_of_ne (Ne.symm h)
      simp only [h, ↓reduceIte, hne, Bool.false_eq_true, add_zero]

/-- Exact point-wise recurrence for `subspaceAccumulate` when `csr` faithfully represents
`assign` and `cells` has no duplicate cells: `x` receives weight `cellWeight mode kSize r`
from the unique cell `c = assign x` if it appears in `cells` at rank `r`, and `0` otherwise. -/
private theorem subspaceAccumulate_apply_of_nodup {N C : ℕ} {csr : SubspaceCSR N C}
    {assign : Fin N → Fin C} (hrep : csr.Represents assign) (mode : ExecutionMode) (kSize : ℕ)
    (rank : ℕ) (cells : List (Fin C)) (hnodup : cells.Nodup) (score : Fin N → ℕ) (x : Fin N) :
    subspaceAccumulate csr mode kSize rank cells score x =
      score x +
        if assign x ∈ cells then
          cellWeight mode kSize (rank + 1 + cells.idxOf (assign x))
        else 0 := by
  induction cells generalizing rank score with
  | nil => simp [subspaceAccumulate]
  | cons c cs ih =>
    obtain ⟨hc_not_mem, hcs_nodup⟩ := List.nodup_cons.mp hnodup
    simp only [subspaceAccumulate]
    rw [ih (rank + 1) hcs_nodup]
    rw [foldl_add_weight_apply]
    have hcount_bucket : List.count x (csr.bucketList c) = if assign x = c then 1 else 0 := by
      simp only [(SubspaceCSR.bucketList_nodup hrep c).count,
        SubspaceCSR.mem_bucketList_iff hrep c x]
    rw [hcount_bucket]
    by_cases hx : assign x = c
    · simp only [hx, ↓reduceIte, one_mul, hc_not_mem, List.mem_cons, true_or,
        List.idxOf_cons_self, add_zero]
    · simp only [hx, ↓reduceIte, zero_mul, add_zero, List.mem_cons, false_or,
        List.idxOf_cons_ne _ (Ne.symm hx)]
      by_cases hmem : assign x ∈ cs
      · simp only [hmem, ↓reduceIte]
        have hidx : rank + 1 + 1 + cs.idxOf (assign x) = rank + 1 + (cs.idxOf (assign x) + 1) := by
          omega
        rw [hidx]
      · simp [hmem]

/-- Dual-mode collision score accumulator implementing lines 1--20 of Algorithm 1
(`alg:dual_query`, `main.tex:343-362`): sums the CSR-streamed weighted votes across all `M`
subspaces. -/
def accumulateScores {M N K : ℕ} (idx : CrispCSRIndex M N K) (mode : ExecutionMode)
    (kSize : ℕ) (activated : Fin M → List (Fin (K * K))) (x : Fin N) : ℕ :=
  ∑ m : Fin M, subspaceAccumulate (idx.subspaces m) mode kSize 0 (activated m) (fun _ ↦ 0) x

/-- Exactness of Algorithm 1 in Guaranteed Mode (`φ = 0`): CSR score accumulation computes the
exact subspace collision count `S_col(q, x)` of Equation (1) (`main.tex:261-263`, `343-362`,
`454`). -/
theorem accumulateScores_guaranteed_eq_collisionCount {M N K : ℕ}
    {idx : CrispCSRIndex M N K} {assign : Fin M → Fin N → Fin (K * K)}
    (hrep : idx.Represents assign) (kSize : ℕ)
    {activated : Fin M → List (Fin (K * K))} (hnodup : ∀ m, (activated m).Nodup) (x : Fin N) :
    accumulateScores idx .guaranteed kSize activated x =
      collisionCount (fun m ↦ assign m x) (fun m ↦ (activated m).toFinset) := by
  unfold accumulateScores
  rw [collisionCount_eq_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [subspaceAccumulate_apply_of_nodup (hrep m) .guaranteed kSize 0 (activated m) (hnodup m)]
  simp only [zero_add, cellWeight_guaranteed, List.mem_toFinset]

/-- In Optimized Mode (`φ = 1`), rank-based weighted scores are always at least the binary
collision count `S_col` (`main.tex:456-467`). -/
theorem collisionCount_le_accumulateScores_optimized {M N K : ℕ}
    {idx : CrispCSRIndex M N K} {assign : Fin M → Fin N → Fin (K * K)}
    (hrep : idx.Represents assign) (kSize : ℕ)
    {activated : Fin M → List (Fin (K * K))} (hnodup : ∀ m, (activated m).Nodup) (x : Fin N) :
    collisionCount (fun m ↦ assign m x) (fun m ↦ (activated m).toFinset) ≤
      accumulateScores idx .optimized kSize activated x := by
  unfold accumulateScores
  rw [collisionCount_eq_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [subspaceAccumulate_apply_of_nodup (hrep m) .optimized kSize 0 (activated m) (hnodup m)]
  simp only [zero_add, List.mem_toFinset]
  split_ifs
  · exact one_le_cellWeight .optimized kSize _
  · exact le_rfl

/-- In Optimized Mode (`φ = 1`), rank-based weighted scores are at most twice the binary
collision count `2 · S_col` (`main.tex:461-467`). -/
theorem accumulateScores_optimized_le_two_mul {M N K : ℕ}
    {idx : CrispCSRIndex M N K} {assign : Fin M → Fin N → Fin (K * K)}
    (hrep : idx.Represents assign) (kSize : ℕ)
    {activated : Fin M → List (Fin (K * K))} (hnodup : ∀ m, (activated m).Nodup) (x : Fin N) :
    accumulateScores idx .optimized kSize activated x ≤
      2 * collisionCount (fun m ↦ assign m x) (fun m ↦ (activated m).toFinset) := by
  unfold accumulateScores
  rw [collisionCount_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [subspaceAccumulate_apply_of_nodup (hrep m) .optimized kSize 0 (activated m) (hnodup m)]
  simp only [zero_add, List.mem_toFinset]
  split_ifs
  · simpa using cellWeight_le_two .optimized kSize _
  · simp

/-- Under the same activated cells and threshold `τ`, Optimized Mode retains every candidate
retained by Guaranteed Mode (`main.tex:457`). -/
theorem candidateSet_guaranteed_subset_optimized {M N K : ℕ}
    {idx : CrispCSRIndex M N K} {assign : Fin M → Fin N → Fin (K * K)}
    (hrep : idx.Represents assign) (kSize : ℕ)
    {activated : Fin M → List (Fin (K * K))} (hnodup : ∀ m, (activated m).Nodup) (τ : ℝ) :
    candidateSet (accumulateScores idx .guaranteed kSize activated) τ ⊆
      candidateSet (accumulateScores idx .optimized kSize activated) τ := by
  refine candidateSet_mono_score fun x ↦ ?_
  rw [accumulateScores_guaranteed_eq_collisionCount hrep kSize hnodup x]
  exact collisionCount_le_accumulateScores_optimized hrep kSize hnodup x

/-! ### Stage 3 Exact `L²` Verification (Guaranteed Mode, `φ = 0`) -/

/-- Exhaustive exact `L²` nearest-neighbor verification over a nonempty candidate set `C`
(Algorithm 1, lines 25--30, `φ = 0`, `main.tex:367-372`, `503`). -/
noncomputable def exactVerifyNearest {N D : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin D)) (q : EuclideanSpace ℝ (Fin D))
    (C : Finset (Fin N)) (hC : C.Nonempty) : Fin N :=
  (Finset.exists_min_image C (fun i ↦ dist q (X i)) hC).choose

/-- The verified nearest neighbor returned by `exactVerifyNearest` belongs to `C`. -/
theorem exactVerifyNearest_mem {N D : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin D)) (q : EuclideanSpace ℝ (Fin D))
    (C : Finset (Fin N)) (hC : C.Nonempty) :
    exactVerifyNearest X q C hC ∈ C :=
  (Finset.exists_min_image C (fun i ↦ dist q (X i)) hC).choose_spec.1

/-- `exactVerifyNearest` minimizes exact Euclidean distance over all candidates in `C`. -/
theorem exactVerifyNearest_dist_le {N D : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin D)) (q : EuclideanSpace ℝ (Fin D))
    (C : Finset (Fin N)) (hC : C.Nonempty) {i : Fin N} (hi : i ∈ C) :
    dist q (X (exactVerifyNearest X q C hC)) ≤ dist q (X i) :=
  (Finset.exists_min_image C (fun j ↦ dist q (X j)) hC).choose_spec.2 i hi

/-- Guaranteed Mode exactness: whenever a true nearest neighbor `iStar` enters the candidate set
`C`, exhaustive exact `L²` verification returns a candidate achieving the exact minimum distance
(`main.tex:367-372`, `503`). -/
theorem guaranteed_exactVerify_of_mem_candidateSet {N D : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)} {iStar : Fin N}
    (hnn : IsNearestNeighbor X q iStar) {C : Finset (Fin N)} (hmem : iStar ∈ C) :
    dist q (X (exactVerifyNearest X q C ⟨iStar, hmem⟩)) = dist q (X iStar) :=
  hnn.dist_eq_of_le (exactVerifyNearest_dist_le X q C ⟨iStar, hmem⟩ hmem)

/-- If `iStar` is the unique nearest neighbor and enters `C`, Guaranteed Mode returns `iStar`
itself. -/
theorem guaranteed_exactVerify_eq_of_unique {N D : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)} {iStar : Fin N}
    (huniq : IsUniqueNearestNeighbor X q iStar) {C : Finset (Fin N)} (hmem : iStar ∈ C) :
    exactVerifyNearest X q C ⟨iStar, hmem⟩ = iStar :=
  huniq.eq_of_dist_le (exactVerifyNearest_dist_le X q C ⟨iStar, hmem⟩ hmem)

/-! ### Complexity Analysis (Section 4.4) -/

/-- Exact total memory elements stored by CRISP: `N · D` raw coordinates plus `M` per-subspace
CSR arrays of size `N` (`ids`) and `K² + 1` (`offsets`) (`main.tex:415-417`, `510`). -/
def crispSpaceUsage (N D M K : ℕ) : ℕ :=
  N * D + M * (N + (K * K + 1))

/-- Peak in-place rotation memory: raw dataset `N · D` plus a thread-local buffer of size `D`
(`main.tex:333`, `514`). -/
def inPlacePeakMemory (N D : ℕ) : ℕ :=
  N * D + D

/-- Peak memory of decoupled rotation pipelines materializing two copies of the dataset
(`main.tex:333`, `514`). -/
def decoupledPeakMemory (N D : ℕ) : ℕ :=
  2 * (N * D)

/-- Candidate verification arithmetic cost `|C| · D` (`main.tex:517`). -/
def verificationCost (cardC D : ℕ) : ℕ :=
  cardC * D

/-- For any nonempty dataset (`1 ≤ N`), CRISP's in-place rotation peak memory `N · D + D` never
exceeds the decoupled peak memory `2 · N · D` (`main.tex:333`, `514`). -/
theorem inPlacePeakMemory_le_decoupled {N D : ℕ} (hN : 1 ≤ N) :
    inPlacePeakMemory N D ≤ decoupledPeakMemory N D := by
  unfold inPlacePeakMemory decoupledPeakMemory
  have hD : D ≤ N * D := Nat.le_mul_of_pos_left D hN
  omega

/-- Explicit linear upper bound showing CRISP's total space usage is at most
`(K² + 2) · (N · D + N · M)` whenever `1 ≤ N` (`main.tex:510`). -/
theorem crispSpaceUsage_le_linear {N D M K : ℕ} (hN : 1 ≤ N) :
    crispSpaceUsage N D M K ≤ (K * K + 2) * (N * D + N * M) := by
  unfold crispSpaceUsage
  have h1 : M * (K * K + 1) ≤ (K * K + 1) * (N * M) := by
    calc
      M * (K * K + 1) = (K * K + 1) * (1 * M) := by ring
      _ ≤ (K * K + 1) * (N * M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right M hN)
  have h2 : N * D ≤ (K * K + 2) * (N * D) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h3 : M * (N + (K * K + 1)) ≤ (K * K + 2) * (N * M) := by
    calc
      M * (N + (K * K + 1)) = N * M + M * (K * K + 1) := by ring
      _ ≤ N * M + (K * K + 1) * (N * M) := Nat.add_le_add_left h1 _
      _ = (K * K + 2) * (N * M) := by ring
  calc
    N * D + M * (N + (K * K + 1))
        ≤ (K * K + 2) * (N * D) + (K * K + 2) * (N * M) := Nat.add_le_add h2 h3
    _ = (K * K + 2) * (N * D + N * M) := by ring

/-- Asymptotic space complexity `O(N · D + N · M)` for fixed codebook size `K` (e.g. `K = 50`,
`main.tex:412`, `510`) along any growth schedule `(N t, D t, M t)` with `N t ≥ 1`. -/
theorem crispSpaceUsage_isBigO_fixedK (K : ℕ) (N D M : ℕ → ℕ)
    (hN : ∀ᶠ t in Filter.atTop, 1 ≤ N t) :
    (fun t ↦ (crispSpaceUsage (N t) (D t) (M t) K : ℝ)) =O[Filter.atTop]
      (fun t ↦ ((N t * D t + N t * M t : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(K * K + 2 : ℝ), ?_⟩
  filter_upwards [hN] with t ht
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hle := crispSpaceUsage_le_linear (D := D t) (M := M t) (K := K) ht
  exact_mod_cast hle

end Papers.arxiv_2603_05180

end
