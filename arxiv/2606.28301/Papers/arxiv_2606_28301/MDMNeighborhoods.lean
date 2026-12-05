module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Jeon, Thuy-Duong Vuong, Molei Tao,
   "VGB for Masked Diffusion Model: Efficient Test-time Scaling for Reward Satisfaction and
   Sample Editing", arXiv:2606.28301 (v1), https://arxiv.org/abs/2606.28301. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28301.MaskedStates

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block Neighborhoods and Local Base Weights for Parallel MDM-VGB

Admissible forward and backward reveal/re-mask block neighborhoods (`mdmForwardBlocks`,
`mdmBackwardBlocks`, `mdmChildren`, `mdmParents`, `mdmNeighbors`, `mdmBlockEdge`), leaf-degree
multiplier `mdmLeafMultiplier`, and base local weights (`mdmLocalFwdWeight`, `mdmLocalBwdWeight`).

## Source correspondence

From `appendix/balanced_parallel_mdms.tex` (`arXiv:2606.28301v1`).
-/

public section

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_28301

/-! ### Block Neighborhoods and Directed Parent-Child Block Edges -/

section BlockNeighborhoods

/-- Forward candidate blocks `B_r^+(z) = {A ⊆ [n] \ R(z) | |A| = r}` of size `r` at `z`. -/
def mdmForwardBlocks {n : ℕ} {V : Type*} (z : MaskedState n V) (r : ℕ) :
    Finset (Finset (Fin n)) :=
  (Finset.univ \ revealedSet z).powersetCard r

theorem mdmForwardBlocks_def {n : ℕ} {V : Type*} (z : MaskedState n V) (r : ℕ) :
    mdmForwardBlocks z r = (Finset.univ \ revealedSet z).powersetCard r := by rfl

@[simp] theorem mem_mdmForwardBlocks_iff {n : ℕ} {V : Type*} {z : MaskedState n V}
    {r : ℕ} {A : Finset (Fin n)} :
    A ∈ mdmForwardBlocks z r ↔ Disjoint (revealedSet z) A ∧ A.card = r := by
  rw [mdmForwardBlocks_def, Finset.mem_powersetCard, Finset.subset_sdiff, disjoint_comm]
  simp [Finset.subset_univ, and_comm]

theorem card_mdmForwardBlocks {n : ℕ} {V : Type*} (z : MaskedState n V) (r : ℕ) :
    (mdmForwardBlocks z r).card = Nat.choose (n - depth z) r := by
  rw [mdmForwardBlocks_def, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    depth_def]

/-- Backward candidate blocks `B_r^-(z) = {A ⊆ R(z) | |A| = r}` of size `r` at `z`. -/
def mdmBackwardBlocks {n : ℕ} {V : Type*} (z : MaskedState n V) (r : ℕ) :
    Finset (Finset (Fin n)) :=
  (revealedSet z).powersetCard r

theorem mdmBackwardBlocks_def {n : ℕ} {V : Type*} (z : MaskedState n V) (r : ℕ) :
    mdmBackwardBlocks z r = (revealedSet z).powersetCard r := by rfl

@[simp] theorem mem_mdmBackwardBlocks_iff {n : ℕ} {V : Type*} {z : MaskedState n V}
    {r : ℕ} {A : Finset (Fin n)} :
    A ∈ mdmBackwardBlocks z r ↔ A ⊆ revealedSet z ∧ A.card = r := by
  rw [mdmBackwardBlocks_def, Finset.mem_powersetCard]

theorem card_mdmBackwardBlocks {n : ℕ} {V : Type*} (z : MaskedState n V) (r : ℕ) :
    (mdmBackwardBlocks z r).card = Nat.choose (depth z) r := by
  rw [mdmBackwardBlocks_def, Finset.card_powersetCard, depth_def]

theorem sdiff_revealedSet_remaskBlock {n : ℕ} {V : Type*} {z : MaskedState n V}
    {A : Finset (Fin n)} (hsub : A ⊆ revealedSet z) :
    revealedSet z \ revealedSet (remaskBlock z A) = A := by
  rw [revealedSet_remaskBlock, Finset.sdiff_sdiff_eq_self hsub]

/-- Directed parent-to-child block transition relation `p → c` with block size
`(R(c) \ R(p)).card ∈ blockSizes` and `c` agreeing with `p` on all coordinates in `R(p)`. -/
def mdmBlockEdge {n : ℕ} {V : Type*} (blockSizes : Finset ℕ) (p c : MaskedState n V) : Prop :=
  (revealedSet c \ revealedSet p).card ∈ blockSizes ∧ ∀ i ∈ revealedSet p, c i = p i

theorem mdmBlockEdge_def {n : ℕ} {V : Type*} (blockSizes : Finset ℕ)
    (p c : MaskedState n V) :
    mdmBlockEdge blockSizes p c ↔
      (revealedSet c \ revealedSet p).card ∈ blockSizes ∧ ∀ i ∈ revealedSet p, c i = p i := by
  rfl

instance instDecidableMdmBlockEdge {n : ℕ} {V : Type*} [DecidableEq V]
    (blockSizes : Finset ℕ) (p c : MaskedState n V) : Decidable (mdmBlockEdge blockSizes p c) :=
  inferInstanceAs (Decidable ((revealedSet c \ revealedSet p).card ∈ blockSizes ∧
    ∀ i ∈ revealedSet p, c i = p i))

theorem revealedSet_subset_of_mdmBlockEdge {n : ℕ} {V : Type*} {blockSizes : Finset ℕ}
    {p c : MaskedState n V} (h : mdmBlockEdge blockSizes p c) :
    revealedSet p ⊆ revealedSet c := fun i hi ↦ by
  rw [mem_revealedSet_iff, h.2 i hi]; exact mem_revealedSet_iff.mp hi

theorem depth_add_sdiff_of_mdmBlockEdge {n : ℕ} {V : Type*} {blockSizes : Finset ℕ}
    {p c : MaskedState n V} (h : mdmBlockEdge blockSizes p c) :
    depth p + (revealedSet c \ revealedSet p).card = depth c := by
  rw [depth_def, depth_def, add_comm]
  exact Finset.card_sdiff_add_card_eq_card (revealedSet_subset_of_mdmBlockEdge h)

theorem depth_lt_of_mdmBlockEdge {n : ℕ} {V : Type*} {blockSizes : Finset ℕ}
    (hpos : ∀ r ∈ blockSizes, 1 ≤ r) {p c : MaskedState n V}
    (h : mdmBlockEdge blockSizes p c) : depth p < depth c := by
  have hr := hpos _ h.1; have hadd := depth_add_sdiff_of_mdmBlockEdge h; omega

theorem ne_of_mdmBlockEdge {n : ℕ} {V : Type*} {blockSizes : Finset ℕ}
    (hpos : ∀ r ∈ blockSizes, 1 ≤ r) {p c : MaskedState n V}
    (h : mdmBlockEdge blockSizes p c) : p ≠ c := fun heq ↦
  (depth_lt_of_mdmBlockEdge hpos h).ne (congrArg depth heq)

theorem mdmBlockEdge_eq_of_both {n : ℕ} {V : Type*} {blockSizes : Finset ℕ}
    {p c : MaskedState n V} (hpc : mdmBlockEdge blockSizes p c)
    (hcp : mdmBlockEdge blockSizes c p) : p = c := by
  funext i
  by_cases hp : i ∈ revealedSet p
  · exact (hpc.2 i hp).symm
  · by_cases hc : i ∈ revealedSet c
    · exact hcp.2 i hc
    · rw [notMem_revealedSet_iff.mp hp, notMem_revealedSet_iff.mp hc]

theorem mdmBlockEdge_asymm {n : ℕ} {V : Type*} {blockSizes : Finset ℕ}
    (hpos : ∀ r ∈ blockSizes, 1 ≤ r) {p c : MaskedState n V}
    (h : mdmBlockEdge blockSizes p c) : ¬ mdmBlockEdge blockSizes c p := fun hrev ↦
  (depth_lt_of_mdmBlockEdge hpos h).asymm (depth_lt_of_mdmBlockEdge hpos hrev)

theorem mdmBlockEdge_revealBlock {n : ℕ} {V : Type*} {blockSizes : Finset ℕ}
    {p : MaskedState n V} {A : Finset (Fin n)} (hdisj : Disjoint (revealedSet p) A)
    (hA : A.card ∈ blockSizes) (aA : A → V) : mdmBlockEdge blockSizes p (revealBlock p A aA) := by
  have hsdiff : revealedSet (revealBlock p A aA) \ revealedSet p = A := by
    rw [revealedSet_revealBlock, Finset.union_sdiff_cancel_left hdisj]
  exact ⟨by simpa [hsdiff] using hA,
    fun i hi ↦ revealBlock_apply_notMem p aA (Finset.disjoint_left.mp hdisj hi)⟩

theorem mdmBlockEdge_remaskBlock {n : ℕ} {V : Type*} {blockSizes : Finset ℕ}
    {c : MaskedState n V} {A : Finset (Fin n)} (hsub : A ⊆ revealedSet c)
    (hA : A.card ∈ blockSizes) : mdmBlockEdge blockSizes (remaskBlock c A) c := by
  refine ⟨by simpa [sdiff_revealedSet_remaskBlock hsub] using hA, fun i hi ↦ ?_⟩
  rw [revealedSet_remaskBlock, Finset.mem_sdiff] at hi
  exact (remaskBlock_apply_notMem c hi.2).symm

theorem mdmBlockEdge_iff_exists_revealBlock {n : ℕ} {V : Type*} {blockSizes : Finset ℕ}
    {p c : MaskedState n V} :
    mdmBlockEdge blockSizes p c ↔
      ∃ r ∈ blockSizes, ∃ A ∈ mdmForwardBlocks p r, ∃ aA : A → V, revealBlock p A aA = c := by
  constructor
  · intro h
    let A := revealedSet c \ revealedSet p
    let aA : A → V :=
      fun i ↦ Option.get (c i.1) (mem_revealedSet_iff.mp (Finset.mem_sdiff.mp i.2).1)
    refine ⟨A.card, h.1, A, mem_mdmForwardBlocks_iff.mpr ⟨disjoint_sdiff_self_right, rfl⟩, aA, ?_⟩
    funext i
    by_cases hiA : i ∈ A
    · rw [revealBlock_apply_mem p aA hiA]; simp [aA]
    · rw [revealBlock_apply_notMem p aA hiA]
      by_cases hip : i ∈ revealedSet p
      · exact (h.2 i hip).symm
      · rw [notMem_revealedSet_iff.mp hip, notMem_revealedSet_iff.mp
          (fun hc ↦ hiA (Finset.mem_sdiff.mpr ⟨hc, hip⟩))]
  · rintro ⟨r, hr, A, hA, aA, rfl⟩
    rw [mem_mdmForwardBlocks_iff] at hA
    exact mdmBlockEdge_revealBlock hA.1 (hA.2 ▸ hr) aA

theorem mdmBlockEdge_iff_exists_remaskBlock {n : ℕ} {V : Type*} {blockSizes : Finset ℕ}
    {p c : MaskedState n V} :
    mdmBlockEdge blockSizes p c ↔
      ∃ r ∈ blockSizes, ∃ A ∈ mdmBackwardBlocks c r, remaskBlock c A = p := by
  constructor
  · intro h
    let A := revealedSet c \ revealedSet p
    refine ⟨A.card, h.1, A, mem_mdmBackwardBlocks_iff.mpr ⟨Finset.sdiff_subset, rfl⟩, ?_⟩
    funext i
    by_cases hiA : i ∈ A
    · rw [remaskBlock_apply_mem c hiA]
      exact (notMem_revealedSet_iff.mp (Finset.mem_sdiff.mp hiA).2).symm
    · rw [remaskBlock_apply_notMem c hiA]
      by_cases hip : i ∈ revealedSet p
      · exact h.2 i hip
      · rw [notMem_revealedSet_iff.mp (fun hc ↦ hiA (Finset.mem_sdiff.mpr ⟨hc, hip⟩)),
          notMem_revealedSet_iff.mp hip]
  · rintro ⟨r, hr, A, hA, rfl⟩
    rw [mem_mdmBackwardBlocks_iff] at hA
    exact mdmBlockEdge_remaskBlock hA.1 (hA.2 ▸ hr)

/-- Depth-`n` leaf specialization `s_{n - r, r} = 1`. -/
theorem sCoeff_leaf_eq_one (n r : ℕ) : sCoeff n (n - r) r = 1 := by
  rw [sCoeff_def, Nat.choose_self, Nat.cast_one, inv_one]

/-- Leaf degree multiplier `∑_{r ∈ blockSizes, r ≤ n} C(n, r) s_{n - r, r}`. -/
noncomputable def mdmLeafMultiplier (n : ℕ) (blockSizes : Finset ℕ) : ℝ :=
  ∑ r ∈ blockSizes.filter (· ≤ n), (Nat.choose n r : ℝ) * sCoeff n (n - r) r

theorem mdmLeafMultiplier_def (n : ℕ) (blockSizes : Finset ℕ) :
    mdmLeafMultiplier n blockSizes =
      ∑ r ∈ blockSizes.filter (· ≤ n), (Nat.choose n r : ℝ) * sCoeff n (n - r) r := by rfl

theorem mdmLeafMultiplier_eq_sum_all (n : ℕ) (blockSizes : Finset ℕ) :
    ∑ r ∈ blockSizes, (Nat.choose n r : ℝ) * sCoeff n (n - r) r =
      mdmLeafMultiplier n blockSizes := by
  rw [mdmLeafMultiplier_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs with hr
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hr), Nat.cast_zero, zero_mul]

theorem mdmLeafMultiplier_pos {n : ℕ} {blockSizes : Finset ℕ} (hn : 0 < n)
    (h1 : 1 ∈ blockSizes) : 0 < mdmLeafMultiplier n blockSizes := by
  rw [mdmLeafMultiplier_def]
  have hle : (Nat.choose n 1 : ℝ) * sCoeff n (n - 1) 1 ≤
      ∑ r ∈ blockSizes.filter (· ≤ n), (Nat.choose n r : ℝ) * sCoeff n (n - r) r :=
    Finset.single_le_sum (f := fun r ↦ (Nat.choose n r : ℝ) * sCoeff n (n - r) r)
      (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sCoeff_nonneg _ _ _))
      (Finset.mem_filter.mpr ⟨h1, hn⟩)
  have h1pos : (0 : ℝ) < (Nat.choose n 1 : ℝ) * sCoeff n (n - 1) 1 := by
    rw [sCoeff_leaf_eq_one, mul_one, Nat.choose_one_right]; exact Nat.cast_pos.mpr hn
  exact lt_of_lt_of_le h1pos hle

section Parents

variable {n : ℕ} {V : Type*} [DecidableEq V]

/-- Backward block parents `P_MDM(z)` for admissible block sizes `blockSizes`. -/
def mdmParents (blockSizes : Finset ℕ) (z : MaskedState n V) : Finset (MaskedState n V) :=
  blockSizes.biUnion fun r ↦ (mdmBackwardBlocks z r).image (remaskBlock z)

theorem mdmParents_def (blockSizes : Finset ℕ) (z : MaskedState n V) :
    mdmParents blockSizes z =
      blockSizes.biUnion fun r ↦ (mdmBackwardBlocks z r).image (remaskBlock z) := by rfl

@[simp] theorem mem_mdmParents_iff {blockSizes : Finset ℕ} {z u : MaskedState n V} :
    u ∈ mdmParents blockSizes z ↔ mdmBlockEdge blockSizes u z := by
  rw [mdmParents_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨r, hr, hu⟩; rcases Finset.mem_image.mp hu with ⟨A, hA, rfl⟩
    exact mdmBlockEdge_iff_exists_remaskBlock.mpr ⟨r, hr, A, hA, rfl⟩
  · intro hedge; rcases mdmBlockEdge_iff_exists_remaskBlock.mp hedge with ⟨r, hr, A, hA, rfl⟩
    exact ⟨r, hr, Finset.mem_image.mpr ⟨A, hA, rfl⟩⟩

theorem not_mem_mdmParents_self {blockSizes : Finset ℕ}
    (hpos : ∀ r ∈ blockSizes, 1 ≤ r) (z : MaskedState n V) :
    z ∉ mdmParents blockSizes z := fun hz ↦ ne_of_mdmBlockEdge hpos (mem_mdmParents_iff.mp hz) rfl

theorem sum_mdmParents {M : Type*} [AddCommMonoid M] (blockSizes : Finset ℕ)
    (z : MaskedState n V) (g : MaskedState n V → M) :
    ∑ u ∈ mdmParents blockSizes z, g u =
      ∑ r ∈ blockSizes, ∑ A ∈ mdmBackwardBlocks z r, g (remaskBlock z A) := by
  rw [mdmParents_def]
  have houter : (blockSizes : Set ℕ).PairwiseDisjoint
      (fun r ↦ (mdmBackwardBlocks z r).image (remaskBlock z)) := by
    intro r₁ _ r₂ _ hrne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases Finset.mem_image.mp hu₁ with ⟨A₁, hA₁, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨A₂, hA₂, heq⟩
    rw [mem_mdmBackwardBlocks_iff] at hA₁ hA₂
    exact hrne (hA₁.2.symm.trans ((remaskBlock_inj_of_subset hA₁.1 hA₂.1 heq.symm) ▸ hA₂.2))
  rw [Finset.sum_biUnion houter]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_image fun A₁ hA₁ A₂ hA₂ heq ↦ ?_
  rw [Finset.mem_coe, mem_mdmBackwardBlocks_iff] at hA₁ hA₂
  exact remaskBlock_inj_of_subset hA₁.1 hA₂.1 heq

end Parents

section ChildrenAndNeighbors

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Reachable forward block children `C_MDM(z)` for admissible block sizes `blockSizes`. -/
noncomputable def mdmChildren (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (z : MaskedState n V) : Finset (MaskedState n V) :=
  blockSizes.biUnion fun r ↦ (mdmForwardBlocks z r).biUnion fun A ↦
    ((Finset.univ : Finset (A → V)).image (revealBlock z A)).filter (· ∈ reachableStates piRef)

theorem mdmChildren_def (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (z : MaskedState n V) :
    mdmChildren piRef blockSizes z =
      blockSizes.biUnion fun r ↦ (mdmForwardBlocks z r).biUnion fun A ↦
        ((Finset.univ : Finset (A → V)).image (revealBlock z A)).filter
          (· ∈ reachableStates piRef) := by rfl

@[simp] theorem mem_mdmChildren_iff {piRef : LeafSeq n V → ℝ} {blockSizes : Finset ℕ}
    {z u : MaskedState n V} :
    u ∈ mdmChildren piRef blockSizes z ↔
      u ∈ reachableStates piRef ∧ mdmBlockEdge blockSizes z u := by
  rw [mdmChildren_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨r, hr, hu⟩
    rcases Finset.mem_biUnion.mp hu with ⟨A, hA, hu⟩
    rcases Finset.mem_filter.mp hu with ⟨huimg, hreach⟩
    rcases Finset.mem_image.mp huimg with ⟨aA, _, rfl⟩
    exact ⟨hreach, mdmBlockEdge_iff_exists_revealBlock.mpr ⟨r, hr, A, hA, aA, rfl⟩⟩
  · rintro ⟨hreach, hedge⟩
    rcases mdmBlockEdge_iff_exists_revealBlock.mp hedge with ⟨r, hr, A, hA, aA, rfl⟩
    exact ⟨r, hr, Finset.mem_biUnion.mpr ⟨A, hA,
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨aA, Finset.mem_univ _, rfl⟩, hreach⟩⟩⟩

theorem not_mem_mdmChildren_self {piRef : LeafSeq n V → ℝ} {blockSizes : Finset ℕ}
    (hpos : ∀ r ∈ blockSizes, 1 ≤ r) (z : MaskedState n V) :
    z ∉ mdmChildren piRef blockSizes z := fun hz ↦
  ne_of_mdmBlockEdge hpos (mem_mdmChildren_iff.mp hz).2 rfl

theorem mem_reachableStates_of_mem_mdmParents {piRef : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) {blockSizes : Finset ℕ} {z u : MaskedState n V}
    (hz : z ∈ reachableStates piRef) (hu : u ∈ mdmParents blockSizes z) :
    u ∈ reachableStates piRef := by
  rcases mdmBlockEdge_iff_exists_remaskBlock.mp (mem_mdmParents_iff.mp hu) with ⟨_, _, A, _, rfl⟩
  exact remaskBlock_mem_reachableStates hpi hz A

/-- Full MDM neighbor set `N_MDM(z) = C_MDM(z) ∪ P_MDM(z)`. -/
noncomputable def mdmNeighbors (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (z : MaskedState n V) : Finset (MaskedState n V) :=
  mdmChildren piRef blockSizes z ∪ mdmParents blockSizes z

theorem mdmNeighbors_def (piRef : LeafSeq n V → ℝ) (blockSizes : Finset ℕ)
    (z : MaskedState n V) :
    mdmNeighbors piRef blockSizes z =
      mdmChildren piRef blockSizes z ∪ mdmParents blockSizes z := by rfl

@[simp] theorem mem_mdmNeighbors_iff {piRef : LeafSeq n V → ℝ} {blockSizes : Finset ℕ}
    {z u : MaskedState n V} :
    u ∈ mdmNeighbors piRef blockSizes z ↔
      u ∈ mdmChildren piRef blockSizes z ∨ u ∈ mdmParents blockSizes z := by
  rw [mdmNeighbors_def, Finset.mem_union]

theorem disjoint_mdmChildren_mdmParents (piRef : LeafSeq n V → ℝ) {blockSizes : Finset ℕ}
    (hpos : ∀ r ∈ blockSizes, 1 ≤ r) (z : MaskedState n V) :
    Disjoint (mdmChildren piRef blockSizes z) (mdmParents blockSizes z) :=
  Finset.disjoint_left.mpr fun _ huc hup ↦
    mdmBlockEdge_asymm hpos (mem_mdmChildren_iff.mp huc).2 (mem_mdmParents_iff.mp hup)

theorem not_mem_mdmNeighbors_self {piRef : LeafSeq n V → ℝ} {blockSizes : Finset ℕ}
    (hpos : ∀ r ∈ blockSizes, 1 ≤ r) (z : MaskedState n V) :
    z ∉ mdmNeighbors piRef blockSizes z := by
  rw [mem_mdmNeighbors_iff, not_or]
  exact ⟨not_mem_mdmChildren_self hpos z, not_mem_mdmParents_self hpos z⟩

private lemma childBlockStates_disjoint_blocks (piRef : LeafSeq n V → ℝ)
    (z : MaskedState n V) {A₁ A₂ : Finset (Fin n)} (h₁ : Disjoint (revealedSet z) A₁)
    (h₂ : Disjoint (revealedSet z) A₂) (hne : A₁ ≠ A₂) :
    Disjoint (((Finset.univ : Finset (A₁ → V)).image (revealBlock z A₁)).filter
        (· ∈ reachableStates piRef))
      (((Finset.univ : Finset (A₂ → V)).image (revealBlock z A₂)).filter
        (· ∈ reachableStates piRef)) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  simp only [Finset.mem_filter, Finset.mem_image] at hu₁ hu₂
  rcases hu₁.1 with ⟨a₁, _, rfl⟩; rcases hu₂.1 with ⟨a₂, _, heq⟩
  exact hne (revealBlock_inj_of_disjoint h₁.symm h₂.symm heq.symm).1

theorem sum_mdmChildren {M : Type*} [AddCommMonoid M] (piRef : LeafSeq n V → ℝ)
    (blockSizes : Finset ℕ) (z : MaskedState n V) (g : MaskedState n V → M) :
    ∑ u ∈ mdmChildren piRef blockSizes z, g u =
      ∑ r ∈ blockSizes, ∑ A ∈ mdmForwardBlocks z r, ∑ aA : A → V,
        if revealBlock z A aA ∈ reachableStates piRef then g (revealBlock z A aA) else 0 := by
  rw [mdmChildren_def]
  have houter : (blockSizes : Set ℕ).PairwiseDisjoint (fun r ↦ (mdmForwardBlocks z r).biUnion
      fun A ↦ ((Finset.univ : Finset (A → V)).image (revealBlock z A)).filter
        (· ∈ reachableStates piRef)) := by
    intro r₁ _ r₂ _ hrne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases Finset.mem_biUnion.mp hu₁ with ⟨A₁, hA₁, hu₁⟩
    rcases Finset.mem_biUnion.mp hu₂ with ⟨A₂, hA₂, hu₂⟩
    rw [mem_mdmForwardBlocks_iff] at hA₁ hA₂
    exact Finset.disjoint_left.mp (childBlockStates_disjoint_blocks piRef z hA₁.1 hA₂.1
      (fun hAeq ↦ hrne (hA₁.2.symm.trans (hAeq ▸ hA₂.2)))) hu₁ hu₂
  rw [Finset.sum_biUnion houter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hmid : (mdmForwardBlocks z r : Set (Finset (Fin n))).PairwiseDisjoint
      fun A ↦ ((Finset.univ : Finset (A → V)).image (revealBlock z A)).filter
        (· ∈ reachableStates piRef) := fun A₁ hA₁ A₂ hA₂ hAne ↦ by
    rw [Finset.mem_coe, mem_mdmForwardBlocks_iff] at hA₁ hA₂
    exact childBlockStates_disjoint_blocks piRef z hA₁.1 hA₂.1 hAne
  rw [Finset.sum_biUnion hmid]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [mem_mdmForwardBlocks_iff] at hA
  let S : Finset (A → V) := Finset.univ.filter fun aA ↦ revealBlock z A aA ∈ reachableStates piRef
  have hcs : ((Finset.univ : Finset (A → V)).image (revealBlock z A)).filter
      (· ∈ reachableStates piRef) = S.image (revealBlock z A) := by
    ext u
    simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨a, ha⟩, hr⟩ ↦ ⟨a, ha ▸ hr, ha⟩, fun ⟨a, hr, ha⟩ ↦ ⟨⟨a, ha⟩, ha ▸ hr⟩⟩
  rw [hcs, Finset.sum_image]
  · simp only [S, Finset.sum_filter]
  · intro a₁ _ a₂ _ heq; ext i
    exact (revealBlock_inj_of_disjoint hA.1.symm hA.1.symm heq).2 i.1 i.2

end ChildrenAndNeighbors

end BlockNeighborhoods

/-! ### Local Base Forward and Backward Weights -/

section LocalBaseWeights

/-- Backward local weight `w_{MDM,bwd}(z → u)` for balanced MDM-VGB. -/
noncomputable def mdmLocalBwdWeight {n : ℕ} {V : Type*} (vHat : MaskedState n V → ℝ)
    (z u : MaskedState n V) : ℝ :=
  sCoeff n (depth z - (revealedSet z \ revealedSet u).card)
    (revealedSet z \ revealedSet u).card * vHat z

theorem mdmLocalBwdWeight_def {n : ℕ} {V : Type*} (vHat : MaskedState n V → ℝ)
    (z u : MaskedState n V) :
    mdmLocalBwdWeight vHat z u =
      sCoeff n (depth z - (revealedSet z \ revealedSet u).card)
        (revealedSet z \ revealedSet u).card * vHat z := by rfl

theorem mdmLocalBwdWeight_remaskBlock {n : ℕ} {V : Type*} (vHat : MaskedState n V → ℝ)
    {z : MaskedState n V} {A : Finset (Fin n)} (hsub : A ⊆ revealedSet z) :
    mdmLocalBwdWeight vHat z (remaskBlock z A) = sCoeff n (depth z - A.card) A.card * vHat z := by
  rw [mdmLocalBwdWeight_def, sdiff_revealedSet_remaskBlock hsub]

theorem mdmLocalBwdWeight_nonneg {n : ℕ} {V : Type*} {vHat : MaskedState n V → ℝ}
    (hv : ∀ z, 0 ≤ vHat z) (z u : MaskedState n V) : 0 ≤ mdmLocalBwdWeight vHat z u :=
  mul_nonneg (sCoeff_nonneg _ _ _) (hv z)

/-- Forward local weight `w_{MDM,fwd}(z → u)` for balanced MDM-VGB. -/
noncomputable def mdmLocalFwdWeight {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (z u : MaskedState n V) : ℝ :=
  sCoeff n (depth z) (revealedSet u \ revealedSet z).card *
    (if refMass piRef z = 0 then 0 else refMass piRef u / refMass piRef z) * vHat u

theorem mdmLocalFwdWeight_def {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ) (z u : MaskedState n V) :
    mdmLocalFwdWeight piRef vHat z u =
      sCoeff n (depth z) (revealedSet u \ revealedSet z).card *
        (if refMass piRef z = 0 then 0 else refMass piRef u / refMass piRef z) * vHat u := by rfl

theorem mdmLocalFwdWeight_revealBlock {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (piRef : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ)
    {z : MaskedState n V} {A : Finset (Fin n)} (hdisj : Disjoint (revealedSet z) A)
    (aA : A → V) :
    mdmLocalFwdWeight piRef vHat z (revealBlock z A aA) =
      sCoeff n (depth z) A.card * condRefBlock piRef z A aA * vHat (revealBlock z A aA) := by
  have hsdiff : revealedSet (revealBlock z A aA) \ revealedSet z = A := by
    rw [revealedSet_revealBlock, Finset.union_sdiff_cancel_left hdisj]
  rw [mdmLocalFwdWeight_def, condRefBlock_def, hsdiff]

theorem mdmLocalFwdWeight_nonneg {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {piRef : LeafSeq n V → ℝ} {vHat : MaskedState n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (hv : ∀ z, 0 ≤ vHat z) (z u : MaskedState n V) :
    0 ≤ mdmLocalFwdWeight piRef vHat z u := by
  rw [mdmLocalFwdWeight_def]
  refine mul_nonneg (mul_nonneg (sCoeff_nonneg _ _ _) ?_) (hv u)
  split_ifs
  · exact le_refl 0
  · exact div_nonneg (refMass_nonneg hpi u) (refMass_nonneg hpi z)

end LocalBaseWeights


end Papers.arxiv_2606_28301
