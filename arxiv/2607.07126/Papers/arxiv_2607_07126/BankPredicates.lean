module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeonseok Lee, "Separation Logic for Memory
   Conflict Detection in High-Level Synthesis", arXiv:2607.07126,
   https://arxiv.org/abs/2607.07126. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2607_07126.Syntax

import Mathlib.Tactic.Basic

/-!
# Polymorphic Memory Bank Predicates and Array Composition

Formalizes Section 3.2 (`main.tex:416-472`) and the bank-mapping function `B(expr, N)` of
Section 4.1 (`main.tex:587-595`) of Yeonseok Lee, *Separation Logic for Memory Conflict
Detection in High-Level Synthesis* (`arXiv:2607.07126`):

- Ceiling block size `blockSize M N = ⌈M / N⌉` and partition validity `ValidPartition`.
- Cyclic (`bankPredCyc`), block (`bankPredBlk`), complete (`bankPredComp`), and polymorphic
  (`bankPred`) memory bank spatial predicates, proved equivalent to exact integer-bound index
  ranges (`mem_bankOffsetsCyc_iff`, `mem_bankOffsetsBlk_iff`).
- Complete partitioning as the exact `N = M` boundary case of both cyclic and block partitioning
  (`bankPredCyc_eq_bankPredComp`, `bankPredBlk_eq_bankPredComp`).
- Pairwise bank-domain disjointness (`bankAddrs_disjoint`), the Array Composition Rule
  `arr(A) ↔ ⊛_{k=0}^{N-1} bank(k, A, N)` (`arrayCompositionRule`), and bank self-separation
  contradiction (`bankPred_sep_self_false`).
- Full semantics `Spatial.Sat` of the `Spatial` grammar (including SSA monotonicity, non-aliasing,
  and equivalence between syntactic `Spatial.bigSepFin` and semantic `bigSep`).
- Symbolic and semantic bank mapping `bankMapExpr` / `bankMapVal`, with their exact syntactic-to-
  semantic correspondence (`bankMapExpr_evalNat`) and in-bounds non-emptiness guarantees.
-/

public section

namespace Papers.arxiv_2607_07126

universe u v w

/-! ## Block Size and Partition Validity -/

/-- Block size `B = ⌈M / N⌉` for block partitioning (`main.tex:438, 592`). -/
def blockSize (M N : ℕ) : ℕ :=
  (M + N - 1) / N

/-- Explicit formula for `blockSize M N`. -/
theorem blockSize_eq (M N : ℕ) : blockSize M N = (M + N - 1) / N := by rfl

/-- `blockSize M N` is strictly positive whenever `0 < M` and `0 < N`. -/
theorem blockSize_pos {M N : ℕ} (hM : 0 < M) (hN : 0 < N) : 0 < blockSize M N := by
  unfold blockSize
  exact Nat.div_pos (by omega) hN

/-- Universal property of ceiling division: `⌈M / N⌉ ≤ B ↔ M ≤ N * B` for `0 < N`. -/
theorem blockSize_le_iff {M N B : ℕ} (hN : 0 < N) :
    blockSize M N ≤ B ↔ M ≤ N * B := by
  unfold blockSize
  rw [Nat.div_le_iff_le_mul_add_pred hN]
  have h1 : 1 ≤ N := hN
  omega

/-- Every element index in `[0, M)` is covered by `N` blocks of size `⌈M / N⌉`:
`M ≤ N * ⌈M / N⌉`. -/
theorem le_mul_blockSize {M N : ℕ} (hN : 0 < N) : M ≤ N * blockSize M N :=
  (blockSize_le_iff hN).mp (le_refl _)

/-- When `N = M > 0`, the block size collapses to `1`. -/
theorem blockSize_self {M : ℕ} (hM : 0 < M) : blockSize M M = 1 := by
  unfold blockSize
  have hle : M ≤ M + M - 1 := by omega
  have hge : 1 ≤ (M + M - 1) / M := Nat.div_pos hle hM
  have hle1 : (M + M - 1) / M < 2 := (Nat.div_lt_iff_lt_mul hM).mpr (by omega)
  omega

/-- Standing hardware validity condition for partitioning an array of capacity `M` into `N` banks
under partitioning scheme `scheme` (`main.tex:420, 442-444`): `0 < N`, `0 < M`, and `N = M` under
complete partitioning. -/
structure ValidPartition (N M : ℕ) (scheme : PartitionScheme) : Prop where
  /-- The array is partitioned into at least one physical memory bank (`0 < N`). -/
  banks_pos : 0 < N
  /-- The array has positive element capacity (`0 < M`). -/
  capacity_pos : 0 < M
  /-- Complete partitioning requires one register per array element (`N = M`). -/
  complete_eq : scheme = .complete → N = M

/-! ## Cyclic, Block, Complete, and Polymorphic Bank Predicates (`main.tex:432-462`) -/

/-- Valid iteration offsets `j` belonging to cyclic bank `k` (`j * N + k < M`, `main.tex:434`). -/
def bankOffsetsCyc (M N k : ℕ) : Finset ℕ :=
  (Finset.range M).filter fun j ↦ j * N + k < M

/-- Membership in `bankOffsetsCyc M N k` matches `j * N + k < M` when `0 < N`. -/
theorem mem_bankOffsetsCyc_lt {M N k j : ℕ} (hN : 0 < N) :
    j ∈ bankOffsetsCyc M N k ↔ j * N + k < M := by
  simp only [bankOffsetsCyc, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro hlt
  have h1 : j ≤ j * N := Nat.le_mul_of_pos_right j hN
  omega

/-- Exact equivalence with the paper's integer floor bound `j ≤ ⌊(M - 1 - k) / N⌋`
(`main.tex:434`). -/
theorem mem_bankOffsetsCyc_iff {M N k j : ℕ} (hN : 0 < N) :
    j ∈ bankOffsetsCyc M N k ↔ (j : ℤ) ≤ ((M : ℤ) - 1 - (k : ℤ)) / (N : ℤ) := by
  rw [mem_bankOffsetsCyc_lt hN]
  have hNz : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  rw [Int.le_ediv_iff_mul_le hNz]
  omega

/-- Physical SRAM addresses owned by cyclic bank `k` (`main.tex:434`). -/
def bankAddrsCyc (α M N k : ℕ) : Finset Loc :=
  (bankOffsetsCyc M N k).image fun j ↦ α + j * N + k

/-- Spatial ownership predicate for cyclic bank `k` (`main.tex:434`):
`bank_cyc(k, A, N) = ⊛_{j=0}^{⌊(M-1-k)/N⌋} (α + j · N + k ↦ v_{j,k})`. -/
def bankPredCyc (α M N k : ℕ) : HeapPred :=
  bigSep (bankOffsetsCyc M N k) fun j ↦ pointsToAnyPred (α + j * N + k)

/-- Domain characterization of `bankPredCyc`. -/
theorem bankPredCyc_iff_keys {α M N k : ℕ} (hN : 0 < N) (h : Heap) :
    bankPredCyc α M N k h ↔ h.keys = bankAddrsCyc α M N k := by
  have hchar : ∀ j ∈ bankOffsetsCyc M N k, ∀ h' : Heap,
      pointsToAnyPred (α + j * N + k) h' ↔ h'.keys = ({α + j * N + k} : Finset Loc) :=
    fun j _ h' ↦ pointsToAnyPred_iff_keys (α + j * N + k) h'
  rw [bankPredCyc, bigSep_iff_of_keys hchar h]
  have hpw : ((bankOffsetsCyc M N k : Set ℕ)).PairwiseDisjoint
      (fun j ↦ ({α + j * N + k} : Finset Loc)) := by
    intro j₁ _ j₂ _ hne
    change Disjoint ({α + j₁ * N + k} : Finset Loc) {α + j₂ * N + k}
    rw [Finset.disjoint_singleton]
    intro heq
    have hmul : j₁ * N = j₂ * N := by omega
    exact hne (Nat.eq_of_mul_eq_mul_right hN hmul)
  have hbi : (bankOffsetsCyc M N k).biUnion (fun j ↦ ({α + j * N + k} : Finset Loc)) =
      bankAddrsCyc α M N k := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_singleton, bankAddrsCyc, Finset.mem_image, eq_comm]
  rw [hbi]
  exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hpw, h'⟩⟩

/-- Valid intra-block offsets `j` belonging to block bank `k` (`main.tex:439`). -/
def bankOffsetsBlk (M N k : ℕ) : Finset ℕ :=
  let B := blockSize M N
  (Finset.range B).filter fun j ↦ k * B + j < M

/-- Membership in `bankOffsetsBlk M N k`. -/
theorem mem_bankOffsetsBlk_lt {M N k j : ℕ} :
    j ∈ bankOffsetsBlk M N k ↔ j < blockSize M N ∧ k * blockSize M N + j < M := by
  simp [bankOffsetsBlk]

/-- Exact equivalence with the paper's integer bound `j ≤ min(B - 1, M - 1 - k · B)`
(`main.tex:439`). -/
theorem mem_bankOffsetsBlk_iff {M N k j : ℕ} :
    j ∈ bankOffsetsBlk M N k ↔
      (j : ℤ) ≤ min ((blockSize M N : ℤ) - 1) ((M : ℤ) - 1 - (k : ℤ) * (blockSize M N : ℤ)) := by
  rw [mem_bankOffsetsBlk_lt, le_min_iff]
  omega

/-- Physical SRAM addresses owned by block bank `k` (`main.tex:439`). -/
def bankAddrsBlk (α M N k : ℕ) : Finset Loc :=
  (bankOffsetsBlk M N k).image fun j ↦ α + k * blockSize M N + j

/-- Spatial ownership predicate for block bank `k` (`main.tex:439`):
`bank_blk(k, A, N) = ⊛_{j=0}^{min(B-1, M-1-k·B)} (α + k · B + j ↦ v_{j,k})`. -/
def bankPredBlk (α M N k : ℕ) : HeapPred :=
  bigSep (bankOffsetsBlk M N k) fun j ↦ pointsToAnyPred (α + k * blockSize M N + j)

/-- Domain characterization of `bankPredBlk`. -/
theorem bankPredBlk_iff_keys (α M N k : ℕ) (h : Heap) :
    bankPredBlk α M N k h ↔ h.keys = bankAddrsBlk α M N k := by
  have hchar : ∀ j ∈ bankOffsetsBlk M N k, ∀ h' : Heap,
      pointsToAnyPred (α + k * blockSize M N + j) h' ↔
        h'.keys = ({α + k * blockSize M N + j} : Finset Loc) :=
    fun j _ h' ↦ pointsToAnyPred_iff_keys (α + k * blockSize M N + j) h'
  rw [bankPredBlk, bigSep_iff_of_keys hchar h]
  have hpw : ((bankOffsetsBlk M N k : Set ℕ)).PairwiseDisjoint
      (fun j ↦ ({α + k * blockSize M N + j} : Finset Loc)) := by
    intro j₁ _ j₂ _ hne
    change Disjoint ({α + k * blockSize M N + j₁} : Finset Loc) {α + k * blockSize M N + j₂}
    rw [Finset.disjoint_singleton]
    omega
  have hbi : (bankOffsetsBlk M N k).biUnion
      (fun j ↦ ({α + k * blockSize M N + j} : Finset Loc)) = bankAddrsBlk α M N k := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_singleton, bankAddrsBlk, Finset.mem_image, eq_comm]
  rw [hbi]
  exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hpw, h'⟩⟩

/-- Physical SRAM address owned by complete-partitioned register `k` (`main.tex:443`). -/
def bankAddrsComp (α k : ℕ) : Finset Loc := {α + k}

/-- Spatial ownership predicate for complete partitioning (`main.tex:443`):
`bank_comp(k, A, M) = (α + k ↦ v_k)`. -/
def bankPredComp (α k : ℕ) : HeapPred := pointsToAnyPred (α + k)

/-- Domain characterization of `bankPredComp`. -/
theorem bankPredComp_iff_keys (α k : ℕ) (h : Heap) :
    bankPredComp α k h ↔ h.keys = bankAddrsComp α k :=
  pointsToAnyPred_iff_keys (α + k) h

/-- Complete partitioning is the exact `N = M` boundary case of cyclic partitioning
(`main.tex:442-444`). -/
theorem bankPredCyc_eq_bankPredComp {α M k : ℕ} (hk : k < M) (h : Heap) :
    bankPredCyc α M M k h ↔ bankPredComp α k h := by
  have hM : 0 < M := Nat.zero_lt_of_lt hk
  rw [bankPredCyc_iff_keys hM, bankPredComp_iff_keys]
  have haddrs : bankAddrsCyc α M M k = bankAddrsComp α k := by
    ext l
    simp only [bankAddrsCyc, bankAddrsComp, Finset.mem_image, Finset.mem_singleton,
      mem_bankOffsetsCyc_lt hM]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj0 : j = 0 := by
        by_contra hne
        have h1 : 1 ≤ j := Nat.pos_of_ne_zero hne
        have hMle : M ≤ j * M := Nat.le_mul_of_pos_left M h1
        omega
      subst hj0
      simp
    · rintro rfl
      exact ⟨0, by simpa using hk, by simp⟩
  rw [haddrs]

/-- Complete partitioning is the exact `N = M` boundary case of block partitioning
(`main.tex:442-444`). -/
theorem bankPredBlk_eq_bankPredComp {α M k : ℕ} (hk : k < M) (h : Heap) :
    bankPredBlk α M M k h ↔ bankPredComp α k h := by
  have hM : 0 < M := Nat.zero_lt_of_lt hk
  rw [bankPredBlk_iff_keys, bankPredComp_iff_keys]
  have hB : blockSize M M = 1 := blockSize_self hM
  have haddrs : bankAddrsBlk α M M k = bankAddrsComp α k := by
    ext l
    simp only [bankAddrsBlk, bankAddrsComp, Finset.mem_image, Finset.mem_singleton,
      mem_bankOffsetsBlk_lt, hB]
    constructor
    · rintro ⟨j, ⟨hj1, _⟩, rfl⟩
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj1
      subst hj0
      simp
    · rintro rfl
      refine ⟨0, ⟨Nat.zero_lt_one, ?_⟩, ?_⟩
      · simpa using hk
      · simp
  rw [haddrs]

/-- Polymorphic bank physical address domain (`main.tex:451-456`). -/
def bankAddrs {ArrID : Type w} (Γ : HardwareEnv ArrID) (A : ArrID) (N k : ℕ) : Finset Loc :=
  match (Γ A).scheme with
  | .cyclic => bankAddrsCyc (Γ A).base (Γ A).capacity N k
  | .block => bankAddrsBlk (Γ A).base (Γ A).capacity N k
  | .complete => bankAddrsComp (Γ A).base k

/-- Polymorphic spatial memory bank predicate `bank(k, A, N)` (`main.tex:451-456`). -/
def bankPred {ArrID : Type w} (Γ : HardwareEnv ArrID) (A : ArrID) (N k : ℕ) : HeapPred :=
  match (Γ A).scheme with
  | .cyclic => bankPredCyc (Γ A).base (Γ A).capacity N k
  | .block => bankPredBlk (Γ A).base (Γ A).capacity N k
  | .complete => bankPredComp (Γ A).base k

/-- Domain characterization of the polymorphic bank predicate `bank(k, A, N)`. -/
theorem bankPred_iff_keys {ArrID : Type w} (Γ : HardwareEnv ArrID) (A : ArrID) {N : ℕ}
    (hN : 0 < N) (k : ℕ) (h : Heap) :
    bankPred Γ A N k h ↔ h.keys = bankAddrs Γ A N k := by
  unfold bankPred bankAddrs
  cases (Γ A).scheme with
  | cyclic => exact bankPredCyc_iff_keys hN h
  | block => exact bankPredBlk_iff_keys (Γ A).base (Γ A).capacity N k h
  | complete => exact bankPredComp_iff_keys (Γ A).base k h

/-- Under complete partitioning, bank `k` owns the singleton physical address `{(Γ A).base + k}`. -/
theorem bankAddrs_complete {ArrID : Type w} {Γ : HardwareEnv ArrID} {A : ArrID}
    (h : (Γ A).scheme = .complete) (N k : ℕ) :
    bankAddrs Γ A N k = {(Γ A).base + k} := by
  simp [bankAddrs, bankAddrsComp, h]

/-! ## Bank Disjointness, Array Composition Rule, and Self-Collapse (`main.tex:463-471`) -/

/-- Distinct cyclic banks `k₁ ≠ k₂ < N` own strictly disjoint physical address sets. -/
theorem bankAddrsCyc_disjoint {α M N k₁ k₂ : ℕ}
    (hk₁ : k₁ < N) (hk₂ : k₂ < N) (hne : k₁ ≠ k₂) :
    Disjoint (bankAddrsCyc α M N k₁) (bankAddrsCyc α M N k₂) := by
  rw [Finset.disjoint_left]
  intro l hl₁ hl₂
  rcases Finset.mem_image.mp hl₁ with ⟨j₁, _, rfl⟩
  rcases Finset.mem_image.mp hl₂ with ⟨j₂, _, heq⟩
  change α + j₂ * N + k₂ = α + j₁ * N + k₁ at heq
  have hlin : j₂ * N + k₂ = j₁ * N + k₁ := by
    rw [Nat.add_assoc, Nat.add_assoc] at heq
    exact Nat.add_left_cancel heq
  have hmod := congrArg (· % N) hlin
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] at hmod
  exact hne hmod.symm

/-- Distinct block banks `k₁ ≠ k₂` own strictly disjoint physical address sets. -/
theorem bankAddrsBlk_disjoint {α M N k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (bankAddrsBlk α M N k₁) (bankAddrsBlk α M N k₂) := by
  rw [Finset.disjoint_left]
  intro l hl₁ hl₂
  rcases Finset.mem_image.mp hl₁ with ⟨j₁, hj₁, rfl⟩
  rcases Finset.mem_image.mp hl₂ with ⟨j₂, hj₂, heq⟩
  change α + k₂ * blockSize M N + j₂ = α + k₁ * blockSize M N + j₁ at heq
  have h1 : j₁ < blockSize M N := (mem_bankOffsetsBlk_lt.mp hj₁).1
  have h2 : j₂ < blockSize M N := (mem_bankOffsetsBlk_lt.mp hj₂).1
  have hB : 0 < blockSize M N := Nat.zero_lt_of_lt h1
  have hlin : blockSize M N * k₂ + j₂ = blockSize M N * k₁ + j₁ := by
    have hmul₁ : k₁ * blockSize M N = blockSize M N * k₁ := Nat.mul_comm _ _
    have hmul₂ : k₂ * blockSize M N = blockSize M N * k₂ := Nat.mul_comm _ _
    omega
  have hdiv := congrArg (· / blockSize M N) hlin
  rw [Nat.mul_add_div hB, Nat.mul_add_div hB, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2,
    Nat.add_zero, Nat.add_zero] at hdiv
  exact hne hdiv.symm

/-- Distinct complete-partitioned banks `k₁ ≠ k₂` own strictly disjoint physical addresses. -/
theorem bankAddrsComp_disjoint {α k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (bankAddrsComp α k₁) (bankAddrsComp α k₂) := by
  rw [bankAddrsComp, bankAddrsComp, Finset.disjoint_singleton]
  omega

/-- Polymorphic bank disjointness (`dom(bank_{k₁}) ∩ dom(bank_{k₂}) = ∅`, `main.tex:469`):
under any partitioning strategy, distinct bank indices `k₁ ≠ k₂ < N` own disjoint SRAM regions. -/
theorem bankAddrs_disjoint {ArrID : Type w} (Γ : HardwareEnv ArrID) (A : ArrID)
    {N k₁ k₂ : ℕ} (hk₁ : k₁ < N) (hk₂ : k₂ < N) (hne : k₁ ≠ k₂) :
    Disjoint (bankAddrs Γ A N k₁) (bankAddrs Γ A N k₂) := by
  unfold bankAddrs
  cases (Γ A).scheme with
  | cyclic => exact bankAddrsCyc_disjoint hk₁ hk₂ hne
  | block => exact bankAddrsBlk_disjoint hne
  | complete => exact bankAddrsComp_disjoint hne

/-- Physical SRAM addresses of the entire contiguous array `A`: `{α + i | 0 ≤ i < M}`. -/
def arrAddrs {ArrID : Type w} (Γ : HardwareEnv ArrID) (A : ArrID) : Finset Loc :=
  (Finset.range (Γ A).capacity).image fun i ↦ (Γ A).base + i

/-- The contiguous array footprint has cardinality equal to `(Γ A).capacity`. -/
theorem arrAddrs_card {ArrID : Type w} (Γ : HardwareEnv ArrID) (A : ArrID) :
    (arrAddrs Γ A).card = (Γ A).capacity := by
  unfold arrAddrs
  rw [Finset.card_image_of_injective _ (fun a b h ↦ Nat.add_left_cancel h), Finset.card_range]

/-- Complete array spatial ownership predicate `arr(A)` over all `M` contiguous elements of `A`. -/
def arrPred {ArrID : Type w} (Γ : HardwareEnv ArrID) (A : ArrID) : HeapPred :=
  bigSep (Finset.range (Γ A).capacity) fun i ↦ pointsToAnyPred ((Γ A).base + i)

/-- Domain characterization of `arrPred Γ A`. -/
theorem arrPred_iff_keys {ArrID : Type w} (Γ : HardwareEnv ArrID) (A : ArrID) (h : Heap) :
    arrPred Γ A h ↔ h.keys = arrAddrs Γ A := by
  have hchar : ∀ i ∈ Finset.range (Γ A).capacity, ∀ h' : Heap,
      pointsToAnyPred ((Γ A).base + i) h' ↔ h'.keys = ({(Γ A).base + i} : Finset Loc) :=
    fun i _ h' ↦ pointsToAnyPred_iff_keys ((Γ A).base + i) h'
  rw [arrPred, bigSep_iff_of_keys hchar h]
  have hpw : ((Finset.range (Γ A).capacity : Set ℕ)).PairwiseDisjoint
      (fun i ↦ ({(Γ A).base + i} : Finset Loc)) := by
    intro i₁ _ i₂ _ hne
    change Disjoint ({(Γ A).base + i₁} : Finset Loc) {(Γ A).base + i₂}
    rw [Finset.disjoint_singleton]
    intro heq
    exact hne (Nat.add_left_cancel heq)
  have hbi : (Finset.range (Γ A).capacity).biUnion (fun i ↦ ({(Γ A).base + i} : Finset Loc)) =
      arrAddrs Γ A := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_singleton, arrAddrs, Finset.mem_image, eq_comm]
  rw [hbi]
  exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hpw, h'⟩⟩

/-- The union of all `N` bank address domains equals the complete contiguous array footprint
under every partitioning strategy (`Cyclic`, `Block`, `Complete`). -/
theorem biUnion_bankAddrs_eq_arrAddrs {ArrID : Type w} (Γ : HardwareEnv ArrID) (A : ArrID)
    {N : ℕ} (hv : ValidPartition N (Γ A).capacity (Γ A).scheme) :
    (Finset.range N).biUnion (bankAddrs Γ A N) = arrAddrs Γ A := by
  rcases hv with ⟨hN, hM, hComp⟩
  unfold bankAddrs arrAddrs
  cases hs : (Γ A).scheme with
  | cyclic =>
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_range, bankAddrsCyc, Finset.mem_image,
      mem_bankOffsetsCyc_lt hN]
    constructor
    · rintro ⟨k, _, j, hj, rfl⟩
      exact ⟨j * N + k, hj, by rw [Nat.add_assoc]⟩
    · rintro ⟨i, hi, rfl⟩
      have hdiv : i / N * N + i % N = i := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod i N
      refine ⟨i % N, Nat.mod_lt i hN, i / N, ?_, ?_⟩
      · rw [hdiv]; exact hi
      · rw [Nat.add_assoc, hdiv]
  | block =>
    have hB : 0 < blockSize (Γ A).capacity N := blockSize_pos hM hN
    have hcov : (Γ A).capacity ≤ N * blockSize (Γ A).capacity N := le_mul_blockSize hN
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_range, bankAddrsBlk, Finset.mem_image,
      mem_bankOffsetsBlk_lt]
    constructor
    · rintro ⟨k, _, j, ⟨_, hlt⟩, rfl⟩
      exact ⟨k * blockSize (Γ A).capacity N + j, hlt, by rw [Nat.add_assoc]⟩
    · rintro ⟨i, hi, rfl⟩
      have hdiv : i / blockSize (Γ A).capacity N * blockSize (Γ A).capacity N +
          i % blockSize (Γ A).capacity N = i := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod i (blockSize (Γ A).capacity N)
      refine ⟨i / blockSize (Γ A).capacity N, ?_, i % blockSize (Γ A).capacity N, ?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hB).mpr (lt_of_lt_of_le hi hcov)
      · exact ⟨Nat.mod_lt i hB, by rw [hdiv]; exact hi⟩
      · rw [Nat.add_assoc, hdiv]
  | complete =>
    have hNM : N = (Γ A).capacity := hComp hs
    subst hNM
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_range, bankAddrsComp, Finset.mem_singleton,
      Finset.mem_image, eq_comm]

/-- **Array Composition Rule** (`main.tex:467`): for any valid partitioning of array `A` into `N`
banks (`Cyclic`, `Block`, or `Complete`), complete array ownership `arr(A)` is strictly equivalent
to the iterated separating conjunction `⊛_{k=0}^{N-1} bank(k, A, N)` of all `N` banks. -/
theorem arrayCompositionRule {ArrID : Type w} (Γ : HardwareEnv ArrID) (A : ArrID)
    {N : ℕ} (hv : ValidPartition N (Γ A).capacity (Γ A).scheme) (h : Heap) :
    arrPred Γ A h ↔ bigSep (Finset.range N) (fun k ↦ bankPred Γ A N k) h := by
  have hN : 0 < N := hv.banks_pos
  rw [arrPred_iff_keys,
    bigSep_iff_of_keys (fun k _ h' ↦ bankPred_iff_keys Γ A hN k h') h,
    biUnion_bankAddrs_eq_arrAddrs Γ A hv]
  have hpw : ((Finset.range N : Set ℕ)).PairwiseDisjoint (bankAddrs Γ A N) := by
    intro k₁ hk₁ k₂ hk₂ hne
    exact bankAddrs_disjoint Γ A (Finset.mem_range.mp hk₁) (Finset.mem_range.mp hk₂) hne
  exact ⟨fun h' ↦ ⟨hpw, h'⟩, fun h' ↦ h'.2⟩

/-- Self-separation contradiction for any non-empty memory bank (`bank(k) * bank(k) ⇒ ⊥`,
`main.tex:471, 628`). -/
theorem bankPred_sep_self_false {ArrID : Type w} (Γ : HardwareEnv ArrID) (A : ArrID)
    {N k : ℕ} (hN : 0 < N) (hne : (bankAddrs Γ A N k).Nonempty) (h : Heap) :
    ¬ sepPred (bankPred Γ A N k) (bankPred Γ A N k) h := by
  rcases hne with ⟨l, hl⟩
  refine sepPred_self_false_of_mem (l := l) ?_ h
  intro h' hb
  have hkeys := (bankPred_iff_keys Γ A hN k h').mp hb
  exact Finmap.mem_keys.mp (hkeys ▸ hl)

/-! ## Full Semantics of `Spatial` Assertions (`main.tex:248, 402-472`) -/

/-- Semantics of syntactic `Spatial` assertions with respect to hardware environment `Γ`,
monotonic store `s`, and finite heap `h`. -/
def Spatial.Sat {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    (Γ : HardwareEnv ArrID) (s : Store Reg Reg') :
    Spatial Reg Reg' ArrID → Heap → Prop
  | .emp, h => empPred h
  | .pointsTo e₁ e₂, h =>
    ∃ l : Loc, ∃ v : Val, e₁.eval s = some (.addr l) ∧ e₂.eval s = some v ∧ pointsToPred l v h
  | .bank eK A eN, h =>
    ∃ k N : ℕ, eK.evalNat s = some k ∧ eN.evalNat s = some N ∧ bankPred Γ A N k h
  | .arr A, h => arrPred Γ A h
  | .sep σ₁ σ₂, h => sepPred (σ₁.Sat Γ s) (σ₂.Sat Γ s) h

/-- Characterization of `Spatial.bank` satisfaction. -/
theorem Spatial.sat_bank_iff {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    (Γ : HardwareEnv ArrID) (s : Store Reg Reg')
    (eK : Expr Reg Reg') (A : ArrID) (eN : Expr Reg Reg') (h : Heap) :
    (Spatial.bank eK A eN).Sat Γ s h ↔
      ∃ k N : ℕ, eK.evalNat s = some k ∧ eN.evalNat s = some N ∧ bankPred Γ A N k h := Iff.rfl

/-- Characterization of `Spatial.arr` satisfaction. -/
theorem Spatial.sat_arr_iff {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    (Γ : HardwareEnv ArrID) (s : Store Reg Reg') (A : ArrID) (h : Heap) :
    (Spatial.arr A : Spatial Reg Reg' ArrID).Sat Γ s h ↔ arrPred Γ A h := Iff.rfl

/-- Spatial satisfaction is monotonic under SSA store extension (`s₁ ⊑ s₂`). -/
theorem Spatial.sat_mono {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    (Γ : HardwareEnv ArrID) {s₁ s₂ : Store Reg Reg'} (hs : s₁.Extends s₂) :
    ∀ {σ : Spatial Reg Reg' ArrID} {h : Heap}, σ.Sat Γ s₁ h → σ.Sat Γ s₂ h
  | .emp, _, h => h
  | .pointsTo e₁ e₂, _, ⟨l, v, h₁, h₂, hp⟩ =>
    ⟨l, v, Expr.eval_mono hs e₁ h₁, Expr.eval_mono hs e₂ h₂, hp⟩
  | .bank _ _ _, _, ⟨k, N, hk, hN, hb⟩ =>
    ⟨k, N, Expr.evalNat_mono hs hk, Expr.evalNat_mono hs hN, hb⟩
  | .arr _, _, h => h
  | .sep _ _, _, hsat =>
    sepPred_mono (fun _ h₁ ↦ Spatial.sat_mono Γ hs h₁)
      (fun _ h₂ ↦ Spatial.sat_mono Γ hs h₂) hsat

/-- Syntactic pointer non-aliasing (`E ↦ F₁ * G ↦ F₂ ⇒ E ≠ G`, `main.tex:413`). -/
theorem Spatial.pointsTo_sep_ne {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    {Γ : HardwareEnv ArrID} {s : Store Reg Reg'} {e₁ f₁ e₂ f₂ : Expr Reg Reg'} {h : Heap}
    (hsat : (Spatial.sep (.pointsTo e₁ f₁) (.pointsTo e₂ f₂)).Sat Γ s h) :
    (Pure.ne e₁ e₂).Sat s := by
  rcases (sepPred_iff _ _ _).mp hsat with
    ⟨h₁, h₂, hdisj, rfl, ⟨l₁, v₁, he₁, _, hp₁⟩, ⟨l₂, v₂, he₂, _, hp₂⟩⟩
  have hne : l₁ ≠ l₂ :=
    pointsToPred_sep_ne ((sepPred_iff _ _ _).mpr ⟨h₁, h₂, hdisj, rfl, hp₁, hp₂⟩)
  refine (Pure.sat_ne_iff s e₁ e₂).mpr ⟨.addr l₁, .addr l₂, he₁, he₂, ?_⟩
  intro heq
  exact hne (Val.addr_injective heq)

private theorem bigSepList_sat_iff_aux {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    (Γ : HardwareEnv ArrID) (s : Store Reg Reg') :
    ∀ {U : ℕ} (f : Fin U → Spatial Reg Reg' ArrID) (h : Heap),
      (Spatial.bigSepFin f).Sat Γ s h ↔ bigSep Finset.univ (fun i ↦ (f i).Sat Γ s) h
  | 0, f, h => by
    rw [Spatial.bigSepFin_zero]
    have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := by
      ext i
      exact Fin.elim0 i
    rw [hempty]
    exact (bigSep_empty (fun i ↦ (f i).Sat Γ s) h).symm
  | U + 1, f, h => by
    rw [Spatial.bigSepFin_succ]
    change sepPred ((f 0).Sat Γ s) ((Spatial.bigSepFin fun i ↦ f i.succ).Sat Γ s) h ↔ _
    have ih : ∀ h', (Spatial.bigSepFin (fun i : Fin U ↦ f i.succ)).Sat Γ s h' ↔
        bigSep Finset.univ (fun i : Fin U ↦ (f i.succ).Sat Γ s) h' :=
      bigSepList_sat_iff_aux Γ s (fun i : Fin U ↦ f i.succ)
    refine (sepPred_congr (fun _ ↦ Iff.rfl) ih h).trans ?_
    have hsucc : ∀ h', bigSep Finset.univ (fun i : Fin U ↦ (f i.succ).Sat Γ s) h' ↔
        bigSep (Finset.univ.image Fin.succ) (fun i : Fin (U + 1) ↦ (f i).Sat Γ s) h' := by
      intro h'
      rw [bigSep_iff, bigSep_iff]
      constructor
      · rintro ⟨g, hP, hdisj, hdom, hlu⟩
        let g' : Fin (U + 1) → Heap := fun i ↦ Fin.cases ∅ g i
        refine ⟨g', ?_, ?_, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
          exact hP j (Finset.mem_univ j)
        · intro i hi j hj hij
          rcases Finset.mem_image.mp hi with ⟨i', _, rfl⟩
          rcases Finset.mem_image.mp hj with ⟨j', _, rfl⟩
          exact hdisj i' (Finset.mem_univ i') j' (Finset.mem_univ j') (fun h'' ↦ hij (by rw [h'']))
        · intro l
          rw [hdom l]
          constructor
          · rintro ⟨j, _, hlj⟩
            exact ⟨j.succ, Finset.mem_image_of_mem Fin.succ (Finset.mem_univ j), hlj⟩
          · rintro ⟨i, hi, hli⟩
            rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
            exact ⟨j, Finset.mem_univ j, hli⟩
        · intro i hi l hli
          rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
          exact hlu j (Finset.mem_univ j) l hli
      · rintro ⟨g', hP, hdisj, hdom, hlu⟩
        refine ⟨fun j ↦ g' j.succ, ?_, ?_, ?_, ?_⟩
        · intro j _
          exact hP j.succ (Finset.mem_image_of_mem Fin.succ (Finset.mem_univ j))
        · intro j₁ _ j₂ _ hne
          exact hdisj j₁.succ (Finset.mem_image_of_mem Fin.succ (Finset.mem_univ j₁))
            j₂.succ (Finset.mem_image_of_mem Fin.succ (Finset.mem_univ j₂))
            (Fin.succ_injective U |>.ne hne)
        · intro l
          rw [hdom l]
          constructor
          · rintro ⟨i, hi, hli⟩
            rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
            exact ⟨j, Finset.mem_univ j, hli⟩
          · rintro ⟨j, _, hlj⟩
            exact ⟨j.succ, Finset.mem_image_of_mem Fin.succ (Finset.mem_univ j), hlj⟩
        · intro j _ l hlj
          exact hlu j.succ (Finset.mem_image_of_mem Fin.succ (Finset.mem_univ j)) l hlj
    refine (sepPred_congr (fun _ ↦ Iff.rfl) hsucc h).trans ?_
    have h0 : (0 : Fin (U + 1)) ∉ (Finset.univ.image Fin.succ) := by
      simp
    have huniv : insert (0 : Fin (U + 1)) (Finset.univ.image Fin.succ) = Finset.univ := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact Fin.cases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i
    refine (bigSep_insert h0 (fun i ↦ (f i).Sat Γ s) h).symm.trans ?_
    rw [huniv]

/-- Syntactic iterated separating conjunction `Spatial.bigSepFin` coincides exactly with
semantic `bigSep` over `Finset.univ`. -/
theorem Spatial.bigSepFin_sat_iff {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    (Γ : HardwareEnv ArrID) (s : Store Reg Reg') {U : ℕ}
    (f : Fin U → Spatial Reg Reg' ArrID) (h : Heap) :
    (Spatial.bigSepFin f).Sat Γ s h ↔ bigSep Finset.univ (fun i ↦ (f i).Sat Γ s) h :=
  bigSepList_sat_iff_aux Γ s f h

/-! ## Hardware Bank Mapping Function `B(expr, N)` (`main.tex:587-595`) -/

/-- Semantic bank mapping function `B(offset, N)` determined by partitioning scheme `scheme` and
array capacity `M` (`main.tex:589-595`). -/
def bankMapVal (scheme : PartitionScheme) (M offset N : ℕ) : ℕ :=
  match scheme with
  | .cyclic => offset % N
  | .block => offset / blockSize M N
  | .complete => offset

@[simp]
theorem bankMapVal_cyclic (M offset N : ℕ) :
    bankMapVal .cyclic M offset N = offset % N := by rfl

@[simp]
theorem bankMapVal_block (M offset N : ℕ) :
    bankMapVal .block M offset N = offset / blockSize M N := by rfl

@[simp]
theorem bankMapVal_complete (M offset N : ℕ) :
    bankMapVal .complete M offset N = offset := by rfl

/-- Symbolic bank mapping function `B(expr, N)` constructing an LLVM IR expression `Expr`
(`main.tex:589-595`). -/
def bankMapExpr {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    (Γ : HardwareEnv ArrID) (A : ArrID) (e : Expr Reg Reg') (N : ℕ) : Expr Reg Reg' :=
  match (Γ A).scheme with
  | .cyclic => .mod e (.const N)
  | .block => .div e (.const (blockSize (Γ A).capacity N))
  | .complete => e

/-- Symbolic bank mapping simplifies to modulo under cyclic partitioning. -/
theorem bankMapExpr_cyclic {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    {Γ : HardwareEnv ArrID} {A : ArrID} (h : (Γ A).scheme = .cyclic)
    (e : Expr Reg Reg') (N : ℕ) :
    bankMapExpr Γ A e N = .mod e (.const N) := by
  simp [bankMapExpr, h]

/-- Symbolic bank mapping simplifies to floor division by block size under block partitioning. -/
theorem bankMapExpr_block {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    {Γ : HardwareEnv ArrID} {A : ArrID} (h : (Γ A).scheme = .block)
    (e : Expr Reg Reg') (N : ℕ) :
    bankMapExpr Γ A e N = .div e (.const (blockSize (Γ A).capacity N)) := by
  simp [bankMapExpr, h]

/-- Symbolic bank mapping is the identity under complete partitioning. -/
theorem bankMapExpr_complete {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    {Γ : HardwareEnv ArrID} {A : ArrID} (h : (Γ A).scheme = .complete)
    (e : Expr Reg Reg') (N : ℕ) :
    bankMapExpr Γ A e N = e := by
  simp [bankMapExpr, h]

/-- Exact syntactic-to-semantic bridge: evaluating `bankMapExpr Γ A e N` in store `s` yields
`bankMapVal` applied to the evaluated offset `idx`. -/
theorem bankMapExpr_evalNat {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    (Γ : HardwareEnv ArrID) (A : ArrID) {s : Store Reg Reg'} {e : Expr Reg Reg'} {N idx : ℕ}
    (hv : ValidPartition N (Γ A).capacity (Γ A).scheme) (he : e.evalNat s = some idx) :
    (bankMapExpr Γ A e N).evalNat s =
      some (bankMapVal (Γ A).scheme (Γ A).capacity idx N) := by
  unfold bankMapExpr bankMapVal
  cases hs : (Γ A).scheme with
  | cyclic =>
    exact Expr.evalNat_mod he (Expr.evalNat_const s N) hv.banks_pos
  | block =>
    have hB : 0 < blockSize (Γ A).capacity N := blockSize_pos hv.capacity_pos hv.banks_pos
    exact Expr.evalNat_div he (Expr.evalNat_const s (blockSize (Γ A).capacity N)) hB
  | complete =>
    exact he

/-- Any in-bounds array offset `idx < M` maps to a valid bank index `< N`. -/
theorem bankMapVal_lt {scheme : PartitionScheme} {M N idx : ℕ}
    (hv : ValidPartition N M scheme) (hidx : idx < M) :
    bankMapVal scheme M idx N < N := by
  rcases hv with ⟨hN, hM, hComp⟩
  unfold bankMapVal
  cases scheme with
  | cyclic => exact Nat.mod_lt idx hN
  | block =>
    have hB : 0 < blockSize M N := blockSize_pos hM hN
    have hcov : M ≤ N * blockSize M N := le_mul_blockSize hN
    exact (Nat.div_lt_iff_lt_mul hB).mpr (lt_of_lt_of_le hidx hcov)
  | complete =>
    rw [hComp rfl]
    exact hidx

/-- Every in-bounds array offset `idx < M` targets physical address `α + idx` inside the domain
of its mapped bank `B(idx, N)`. -/
theorem mem_bankAddrs_bankMapVal {ArrID : Type w} (Γ : HardwareEnv ArrID) (A : ArrID)
    {N idx : ℕ} (hv : ValidPartition N (Γ A).capacity (Γ A).scheme)
    (hidx : idx < (Γ A).capacity) :
    (Γ A).base + idx ∈
      bankAddrs Γ A N (bankMapVal (Γ A).scheme (Γ A).capacity idx N) := by
  rcases hv with ⟨hN, hM, _⟩
  unfold bankAddrs bankMapVal
  cases (Γ A).scheme with
  | cyclic =>
    simp only [bankAddrsCyc, Finset.mem_image, mem_bankOffsetsCyc_lt hN]
    have hdiv : idx / N * N + idx % N = idx := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod idx N
    exact ⟨idx / N, by rw [hdiv]; exact hidx, by rw [Nat.add_assoc, hdiv]⟩
  | block =>
    have hB : 0 < blockSize (Γ A).capacity N := blockSize_pos hM hN
    simp only [bankAddrsBlk, Finset.mem_image, mem_bankOffsetsBlk_lt]
    have hdiv : idx / blockSize (Γ A).capacity N * blockSize (Γ A).capacity N +
        idx % blockSize (Γ A).capacity N = idx := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod idx (blockSize (Γ A).capacity N)
    exact ⟨idx % blockSize (Γ A).capacity N, ⟨Nat.mod_lt idx hB, by rw [hdiv]; exact hidx⟩,
      by rw [Nat.add_assoc, hdiv]⟩
  | complete =>
    simp [bankAddrsComp]

/-- Any bank targeted by an in-bounds array access `idx < M` owns a non-empty address set. -/
theorem bankAddrs_nonempty_of_bankMapVal {ArrID : Type w} (Γ : HardwareEnv ArrID) (A : ArrID)
    {N idx : ℕ} (hv : ValidPartition N (Γ A).capacity (Γ A).scheme)
    (hidx : idx < (Γ A).capacity) :
    (bankAddrs Γ A N (bankMapVal (Γ A).scheme (Γ A).capacity idx N)).Nonempty :=
  ⟨(Γ A).base + idx, mem_bankAddrs_bankMapVal Γ A hv hidx⟩

/-- Distinct mapped bank indices `B(idx₁, N) ≠ B(idx₂, N)` always own strictly disjoint physical
address sets (without requiring an upper bound on `idx₁, idx₂`, since cyclic modulo automatically
lands in `[0, N)`). -/
theorem bankAddrs_disjoint_of_bankMapVal {ArrID : Type w} (Γ : HardwareEnv ArrID) (A : ArrID)
    {N idx₁ idx₂ : ℕ} (hv : ValidPartition N (Γ A).capacity (Γ A).scheme)
    (hne : bankMapVal (Γ A).scheme (Γ A).capacity idx₁ N ≠
      bankMapVal (Γ A).scheme (Γ A).capacity idx₂ N) :
    Disjoint (bankAddrs Γ A N (bankMapVal (Γ A).scheme (Γ A).capacity idx₁ N))
      (bankAddrs Γ A N (bankMapVal (Γ A).scheme (Γ A).capacity idx₂ N)) := by
  unfold bankAddrs
  unfold bankMapVal at hne ⊢
  cases hsch : (Γ A).scheme with
  | cyclic =>
    rw [hsch] at hne
    exact bankAddrsCyc_disjoint (Nat.mod_lt idx₁ hv.banks_pos) (Nat.mod_lt idx₂ hv.banks_pos) hne
  | block =>
    rw [hsch] at hne
    exact bankAddrsBlk_disjoint hne
  | complete =>
    rw [hsch] at hne
    exact bankAddrsComp_disjoint hne

end Papers.arxiv_2607_07126
