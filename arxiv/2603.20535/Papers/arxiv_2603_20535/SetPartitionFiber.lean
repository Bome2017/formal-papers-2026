module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Beerbower, Jennifer Elder, Pamela
   E. Harris, Ilana Lavene, Lucy Martinez, Adam Martinson, Molly Oldham, "Lehmer Parking
   Functions and Their Outcomes", arXiv:2603.20535, https://arxiv.org/abs/2603.20535. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20535.SetPartitionNestedPairs

import TauCeti.Order.Partition.Finpartition

/-!
# Set Partition Fiber Enumeration and Witnesses

This module formalizes the stepwise open-block fiber bijection, exact fiber product formula, and
concrete witnesses from Section 3.2 of Melissa Beerbower, Jennifer
Elder, Pamela E. Harris, Ilana Lavene, Lucy Martinez, Adam Martinson, and Molly Oldham, *Lehmer
Parking Functions and Their Outcomes* (`arXiv:2603.20535v1`,
`Final_Article_August_2025.tex`). Set partitions of `[n]` are
modeled canonically on zero-indexed `Fin n` via `Finpartition (Finset.univ : Finset (Fin n))`,
and all declarations rely only on standard Lean axioms.

## Main declarations

- **Stepwise fiber bijection and cardinality formula**:
  `Papers.arxiv_2603_20535.finpartitionFiberEquiv`,
  `Papers.arxiv_2603_20535.card_filter_blockMins_blockMaxs_eq`,
  `Papers.arxiv_2603_20535.exists_finpartition_blockMins_blockMaxs_eq`.
- **Non-vacuity witnesses**:
  `Papers.arxiv_2603_20535.setPartition_witness_fin6`,
  `Papers.arxiv_2603_20535.setPartition_fiber_witness_fin6`,
  `Papers.arxiv_2603_20535.card_finpartition_univ_three`.

## Source correspondence

Anchored to Section 3 intro and Section 3.2 of
`Final_Article_August_2025.tex` (`arXiv:2603.20535v1`):

- `\label{lem:BSP to SP}`: `exists_finpartition_blockMins_blockMaxs_eq`.
- Fiber cardinality corollary & `\label{lem:Pi <-> BSP}`: `finpartitionFiberEquiv`,
  `card_filter_blockMins_blockMaxs_eq`.
- Running example and Bell-number witness: `setPartition_witness_fin6`,
  `setPartition_fiber_witness_fin6`, `card_finpartition_univ_three`.

## Formalization Notes

None for the formalized theorem statements. Note that the remark after `\label{lem:BSP to SP}`
describes the endpoint `4` in the example `(\{1, 2, 5\}, \{4, 5, 6\})` as having a single choice
once matching pairs are fixed, whereas sequentially closing one of the `d_4 = 2` open blocks
yields all `\prod_{i \notin F} d_i = 4` partitions in the fiber.
-/

public section

open scoped Finset

namespace Papers.arxiv_2603_20535

section SetPartitionFiber

/-! ### Stepwise Open-Block Placement and Exact Fiber Bijection -/

private def prefixSet (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ j.1 < k

private theorem mem_prefixSet {n k : ℕ} {j : Fin n} : j ∈ prefixSet n k ↔ j.1 < k := by
  simp [prefixSet]

private theorem prefixSet_zero (n : ℕ) : prefixSet n 0 = ∅ := by ext j; simp [prefixSet]

private theorem prefixSet_eq_univ {n k : ℕ} (hk : n ≤ k) : prefixSet n k = Finset.univ := by
  ext j; simp [prefixSet, j.2.trans_le hk]

private theorem prefixSet_succ {n k : ℕ} (hk : k < n) :
    prefixSet n (k + 1) = insert ⟨k, hk⟩ (prefixSet n k) := by
  ext j
  simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]
  omega

private theorem notMem_prefixSet_self {n k : ℕ} (hk : k < n) : ⟨k, hk⟩ ∉ prefixSet n k := by
  simp [prefixSet]

private theorem prefixSet_subset_succ (n k : ℕ) : prefixSet n k ⊆ prefixSet n (k + 1) := by
  intro j hj
  rw [mem_prefixSet] at hj ⊢
  exact Nat.lt_succ_of_lt hj

private theorem part_copy {α : Type*} [DecidableEq α] {a b : Finset α}
    (P : Finpartition a) (h : a = b) (x : α) : (P.copy h).part x = P.part x := by
  by_cases hx : x ∈ a
  · exact Finpartition.part_eq_of_mem _
      (by rw [Finpartition.copy_parts]; exact P.part_mem.2 hx) (P.mem_part hx)
  · have hxb : x ∉ b := h ▸ hx
    rw [(P.copy h).part_eq_empty.2 hxb, P.part_eq_empty.2 hx]

private def IsPrefixPartition {n : ℕ} (F L : Finset (Fin n)) (k : ℕ)
    (Q : Finpartition (prefixSet n k)) : Prop :=
  (∀ x ∈ prefixSet n k, (∀ y ∈ Q.part x, x ≤ y) ↔ x ∈ F) ∧
  (∀ x ∈ prefixSet n k, x ∈ L → ∀ y ∈ Q.part x, y ≤ x)

private theorem isPrefixPartition_iff_blockMins_blockMaxs {n : ℕ} {F L : Finset (Fin n)}
    (hcard : F.card = L.card) (P : Finpartition (Finset.univ : Finset (Fin n))) :
    IsPrefixPartition F L n (P.copy (prefixSet_eq_univ le_rfl).symm) ↔
      blockMins P = F ∧ blockMaxs P = L := by
  constructor
  · rintro ⟨hmin, hmax⟩
    have hF : blockMins P = F := by
      ext x
      rw [mem_blockMins_iff_forall_le]
      have h1 := hmin x (by rw [prefixSet_eq_univ le_rfl]; exact Finset.mem_univ x)
      simpa only [part_copy] using h1
    have hsub : L ⊆ blockMaxs P := fun x hxL ↦ by
      rw [mem_blockMaxs_iff_forall_ge]
      have h1 := hmax x (by rw [prefixSet_eq_univ le_rfl]; exact Finset.mem_univ x) hxL
      simpa only [part_copy] using h1
    have hLcard : (blockMaxs P).card ≤ L.card := by
      rw [← blockMins_card_eq_blockMaxs_card P, hF, hcard]
    exact ⟨hF, (Finset.eq_of_subset_of_card_le hsub hLcard).symm⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun x _ ↦ ?_, fun x _ hxL y hy ↦ ?_⟩
    · simp only [part_copy, mem_blockMins_iff_forall_le]
    · rw [part_copy] at hy
      rw [mem_blockMaxs_iff_forall_ge] at hxL
      exact hxL y hy

private def openParts {n : ℕ} (L : Finset (Fin n)) {k : ℕ}
    (Q : Finpartition (prefixSet n k)) : Finset (Finset (Fin n)) :=
  Q.parts.filter fun B ↦ Disjoint B L

private def openMins {n : ℕ} (L : Finset (Fin n)) {k : ℕ}
    (Q : Finpartition (prefixSet n k)) : Finset (Fin n) :=
  (openParts L Q).attach.image fun B ↦
    B.1.min' (Q.nonempty_of_mem_parts (Finset.mem_filter.1 B.2).1)

private theorem card_parts_of_isPrefixPartition {n : ℕ} {F L : Finset (Fin n)} {k : ℕ}
    {Q : Finpartition (prefixSet n k)} (hQ : IsPrefixPartition F L k Q) :
    Q.parts.card = (F.filter fun x ↦ x.1 < k).card := by
  symm
  refine Finset.card_bij (fun x _ ↦ Q.part x) ?_ ?_ ?_
  · intro x hx
    exact Q.part_mem.2 (mem_prefixSet.2 (Finset.mem_filter.1 hx).2)
  · intro x₁ hx₁ x₂ hx₂ hEq
    have hx₁p : x₁ ∈ prefixSet n k := mem_prefixSet.2 (Finset.mem_filter.1 hx₁).2
    have hx₂p : x₂ ∈ prefixSet n k := mem_prefixSet.2 (Finset.mem_filter.1 hx₂).2
    have h1 := (hQ.1 x₁ hx₁p).2 (Finset.mem_filter.1 hx₁).1 x₂ (hEq ▸ Q.mem_part hx₂p)
    have h2 := (hQ.1 x₂ hx₂p).2 (Finset.mem_filter.1 hx₂).1 x₁ (hEq.symm ▸ Q.mem_part hx₁p)
    exact le_antisymm h1 h2
  · intro B hB
    let m := B.min' (Q.nonempty_of_mem_parts hB)
    have hmB : m ∈ B := Finset.min'_mem _ _
    have hmp : m ∈ prefixSet n k := Q.le hB hmB
    have hBm : Q.part m = B := Q.part_eq_of_mem hB hmB
    have hmF : m ∈ F := (hQ.1 m hmp).1 fun y hy ↦ Finset.min'_le _ _ (hBm ▸ hy)
    exact ⟨m, Finset.mem_filter.2 ⟨hmF, mem_prefixSet.1 hmp⟩, hBm⟩

private theorem card_closedParts_of_isPrefixPartition {n : ℕ} {F L : Finset (Fin n)} {k : ℕ}
    {Q : Finpartition (prefixSet n k)} (hQ : IsPrefixPartition F L k Q) :
    (Q.parts.filter fun B ↦ ¬ Disjoint B L).card = (L.filter fun x ↦ x.1 < k).card := by
  symm
  refine Finset.card_bij (fun x _ ↦ Q.part x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxL, hxk⟩ := Finset.mem_filter.1 hx
    have hxp : x ∈ prefixSet n k := mem_prefixSet.2 hxk
    exact Finset.mem_filter.2
      ⟨Q.part_mem.2 hxp, Finset.not_disjoint_iff.2 ⟨x, Q.mem_part hxp, hxL⟩⟩
  · intro x₁ hx₁ x₂ hx₂ hEq
    obtain ⟨hx₁L, hxk₁⟩ := Finset.mem_filter.1 hx₁
    obtain ⟨hx₂L, hxk₂⟩ := Finset.mem_filter.1 hx₂
    have h1 := hQ.2 x₁ (mem_prefixSet.2 hxk₁) hx₁L x₂ (hEq ▸ Q.mem_part (mem_prefixSet.2 hxk₂))
    have h2 :=
      hQ.2 x₂ (mem_prefixSet.2 hxk₂) hx₂L x₁ (hEq.symm ▸ Q.mem_part (mem_prefixSet.2 hxk₁))
    exact le_antisymm h2 h1
  · intro B hB
    obtain ⟨hBP, hnot⟩ := Finset.mem_filter.1 hB
    obtain ⟨x, hxB, hxL⟩ := Finset.not_disjoint_iff.1 hnot
    exact ⟨x, Finset.mem_filter.2 ⟨hxL, mem_prefixSet.1 (Q.le hBP hxB)⟩, Q.part_eq_of_mem hBP hxB⟩

private theorem card_openParts_of_isPrefixPartition {n : ℕ} {F L : Finset (Fin n)} {k : ℕ}
    (hk : k < n) (hi : (⟨k, hk⟩ : Fin n) ∉ F)
    {Q : Finpartition (prefixSet n k)} (hQ : IsPrefixPartition F L k Q) :
    (openParts L Q).card = openBlockCount F L ⟨k, hk⟩ := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := Q.parts) (fun B ↦ Disjoint B L)
  change (openParts L Q).card + (Q.parts.filter fun B ↦ ¬ Disjoint B L).card =
      Q.parts.card at hsplit
  rw [card_closedParts_of_isPrefixPartition hQ, card_parts_of_isPrefixPartition hQ] at hsplit
  have hF : (F.filter fun x ↦ x.1 < k) = F.filter (· ≤ ⟨k, hk⟩) := by
    ext x
    simp only [Finset.mem_filter, Fin.le_def]
    constructor
    · rintro ⟨hxF, hxk⟩
      exact ⟨hxF, Nat.le_of_lt hxk⟩
    · rintro ⟨hxF, hxk⟩
      refine ⟨hxF, lt_of_le_of_ne hxk fun heq ↦ hi ?_⟩
      have hx_eq : x = ⟨k, hk⟩ := Fin.ext heq
      exact hx_eq ▸ hxF
  have hL : (L.filter fun x ↦ x.1 < k) = L.filter (· < ⟨k, hk⟩) := by
    ext x
    simp [Fin.lt_def]
  rw [hF, hL] at hsplit
  rw [openBlockCount_def]
  omega

private theorem card_openMins_eq {n : ℕ} (L : Finset (Fin n)) {k : ℕ}
    (Q : Finpartition (prefixSet n k)) :
    (openMins L Q).card = (openParts L Q).card := by
  rw [openMins, Finset.card_image_of_injective, Finset.card_attach]
  intro B₁ B₂ hEq
  dsimp only at hEq
  have hm₁ := Finset.min'_mem B₁.1 (Q.nonempty_of_mem_parts (Finset.mem_filter.1 B₁.2).1)
  have hm₂ : B₁.1.min' (Q.nonempty_of_mem_parts (Finset.mem_filter.1 B₁.2).1) ∈ B₂.1 :=
    hEq ▸ Finset.min'_mem B₂.1 (Q.nonempty_of_mem_parts (Finset.mem_filter.1 B₂.2).1)
  exact Subtype.ext (Q.eq_of_mem_parts (Finset.mem_filter.1 B₁.2).1
    (Finset.mem_filter.1 B₂.2).1 hm₁ hm₂)

private noncomputable def openPartsEquivFin {n : ℕ} {F L : Finset (Fin n)} {k : ℕ}
    (hk : k < n) (hi : (⟨k, hk⟩ : Fin n) ∉ F)
    {Q : Finpartition (prefixSet n k)} (hQ : IsPrefixPartition F L k Q) :
    {B : Finset (Fin n) // B ∈ openParts L Q} ≃ Fin (openBlockCount F L ⟨k, hk⟩) :=
  let hcard : (openMins L Q).card = openBlockCount F L ⟨k, hk⟩ :=
    (card_openMins_eq L Q).trans (card_openParts_of_isPrefixPartition hk hi hQ)
  let e : {B : Finset (Fin n) // B ∈ openParts L Q} ≃ {m : Fin n // m ∈ openMins L Q} :=
    { toFun := fun B ↦ ⟨B.1.min' (Q.nonempty_of_mem_parts (Finset.mem_filter.1 B.2).1), by
        dsimp only [openMins]
        exact Finset.mem_image.2 ⟨B, Finset.mem_attach _ _, rfl⟩⟩
      invFun := fun m ↦ ⟨Q.part m.1, by
        have hm := m.2
        dsimp only [openMins] at hm
        rw [Finset.mem_image] at hm
        obtain ⟨B, -, hBm⟩ := hm
        have hBP := (Finset.mem_filter.1 B.2).1
        have hmB : m.1 ∈ B.1 := hBm ▸ Finset.min'_mem _ _
        rw [Q.part_eq_of_mem hBP hmB]
        exact B.2⟩
      left_inv := fun B ↦ by
        apply Subtype.ext
        dsimp only
        have hBP := (Finset.mem_filter.1 B.2).1
        exact Q.part_eq_of_mem hBP (Finset.min'_mem _ _)
      right_inv := fun m ↦ by
        apply Subtype.ext
        have hm := m.2
        dsimp only [openMins] at hm
        rw [Finset.mem_image] at hm
        obtain ⟨B, -, hBm⟩ := hm
        have hBP := (Finset.mem_filter.1 B.2).1
        have hpart : Q.part m.1 = B.1 := Q.part_eq_of_mem hBP (hBm ▸ Finset.min'_mem _ _)
        dsimp only
        have hmin : (Q.part m.1).min' (Q.nonempty_of_mem_parts (Finset.mem_filter.1
            (by rw [hpart]; exact B.2)).1) = m.1 := by
          trans B.1.min' (Q.nonempty_of_mem_parts hBP)
          · congr 1
          · exact hBm
        exact hmin }
  e.trans ((Finset.orderIsoOfFin (openMins L Q) hcard).toEquiv.symm)

private def extendPrefixPart {n k : ℕ} (hk : k < n) (Q : Finpartition (prefixSet n k)) :
    Finpartition (prefixSet n (k + 1)) :=
  Q.extend (Finset.singleton_ne_empty ⟨k, hk⟩)
    (Finset.disjoint_singleton_right.2 (notMem_prefixSet_self hk))
    (by ext x; simp [prefixSet_succ hk])

private theorem isPrefixPartition_extend {n : ℕ} {F L : Finset (Fin n)} {k : ℕ}
    (hk : k < n) (hi : (⟨k, hk⟩ : Fin n) ∈ F)
    {Q : Finpartition (prefixSet n k)} (hQ : IsPrefixPartition F L k Q) :
    IsPrefixPartition F L (k + 1) (extendPrefixPart hk Q) := by
  let i : Fin n := ⟨k, hk⟩
  have hpart_i : (extendPrefixPart hk Q).part i = {i} :=
    Finpartition.part_eq_of_mem _
      (by
        dsimp [extendPrefixPart]
        rw [Finpartition.extend_parts]
        exact Finset.mem_insert_self _ _)
      (Finset.mem_singleton_self i)
  have hpart_lt : ∀ x ∈ prefixSet n k, (extendPrefixPart hk Q).part x = Q.part x := fun x hx ↦
    Finpartition.part_eq_of_mem _
      (by
        dsimp [extendPrefixPart]; rw [Finpartition.extend_parts]
        exact Finset.mem_insert_of_mem (Q.part_mem.2 hx))
      (Q.mem_part hx)
  refine ⟨fun x hx ↦ ?_, fun x hx hxL y hy ↦ ?_⟩
  · rw [prefixSet_succ hk, Finset.mem_insert] at hx
    rcases hx with rfl | hxk
    · rw [hpart_i]
      exact ⟨fun _ ↦ hi, fun _ _ h ↦ (Finset.mem_singleton.1 h).ge⟩
    · rw [hpart_lt x hxk]
      exact hQ.1 x hxk
  · rw [prefixSet_succ hk, Finset.mem_insert] at hx
    rcases hx with rfl | hxk
    · rw [hpart_i, Finset.mem_singleton] at hy
      exact hy.le
    · rw [hpart_lt x hxk] at hy
      exact hQ.2 x hxk hxL y hy

private def adjoinPrefixPart {n k : ℕ} (hk : k < n) (Q : Finpartition (prefixSet n k))
    (B : Finset (Fin n)) (hB : B ∈ Q.parts) : Finpartition (prefixSet n (k + 1)) where
  parts := insert (insert ⟨k, hk⟩ B) (Q.parts.erase B)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_insert, Set.pairwiseDisjoint_insert]
    refine ⟨Q.disjoint.subset (Finset.coe_subset.2 (Finset.erase_subset B Q.parts)), ?_⟩
    intro D hD _
    obtain ⟨hDB, hDQ⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hD)
    exact Finset.disjoint_insert_left.2
      ⟨fun hkD ↦ notMem_prefixSet_self hk (Q.le hDQ hkD), Q.disjoint hB hDQ hDB.symm⟩
  sup_parts := calc
    (insert (insert ⟨k, hk⟩ B) (Q.parts.erase B)).sup id
        = insert ⟨k, hk⟩ B ⊔ (Q.parts.erase B).sup id := Finset.sup_insert
    _ = insert ⟨k, hk⟩ (B ⊔ (Q.parts.erase B).sup id) := Finset.insert_union _ _ _
    _ = insert ⟨k, hk⟩ ((insert B (Q.parts.erase B)).sup id) := by rw [Finset.sup_insert]; rfl
    _ = insert ⟨k, hk⟩ (prefixSet n k) := by rw [Finset.insert_erase hB, Q.sup_parts]
    _ = prefixSet n (k + 1) := (prefixSet_succ hk).symm
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_insert]
    rintro (h | h)
    · exact Finset.insert_ne_empty _ _ h.symm
    · exact Q.bot_notMem (Finset.mem_of_mem_erase h)

private theorem isPrefixPartition_adjoin {n : ℕ} {F L : Finset (Fin n)} {k : ℕ}
    (hk : k < n) (hi : (⟨k, hk⟩ : Fin n) ∉ F)
    {Q : Finpartition (prefixSet n k)} (hQ : IsPrefixPartition F L k Q)
    {B : Finset (Fin n)} (hB : B ∈ openParts L Q) :
    IsPrefixPartition F L (k + 1)
      (adjoinPrefixPart hk Q B (Finset.mem_filter.1 hB).1) := by
  let i : Fin n := ⟨k, hk⟩
  obtain ⟨hBP, hBdisj⟩ := Finset.mem_filter.1 hB
  let Q' := adjoinPrefixPart hk Q B hBP
  have hpart_i : Q'.part i = insert i B := Finpartition.part_eq_of_mem _
    (by dsimp [Q', adjoinPrefixPart, i]; exact Finset.mem_insert_self _ _)
    (Finset.mem_insert_self i B)
  have hpart_B : ∀ x ∈ B, Q'.part x = insert i B := fun x hx ↦ Finpartition.part_eq_of_mem _
    (by dsimp [Q', adjoinPrefixPart, i]; exact Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem hx)
  have hpart_other : ∀ x ∈ prefixSet n k, x ∉ B → Q'.part x = Q.part x := fun x hx hxnB ↦ by
    have hne : Q.part x ≠ B := fun h ↦ hxnB (h ▸ Q.mem_part hx)
    exact Finpartition.part_eq_of_mem _
      (by
        dsimp [Q', adjoinPrefixPart]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, Q.part_mem.2 hx⟩))
      (Q.mem_part hx)
  refine ⟨fun x hx ↦ ?_, fun x hx hxL y hy ↦ ?_⟩
  · rw [prefixSet_succ hk, Finset.mem_insert] at hx
    rcases hx with rfl | hxk
    · rw [hpart_i]
      refine ⟨fun hall ↦ ?_, fun hmem ↦ (hi hmem).elim⟩
      obtain ⟨z, hzB⟩ := Q.nonempty_of_mem_parts hBP
      have hzi : z < i := mem_prefixSet.1 (Q.le hBP hzB)
      exact absurd (hall z (Finset.mem_insert_of_mem hzB)) (not_le_of_gt hzi)
    · by_cases hxB : x ∈ B
      · rw [hpart_B x hxB]
        have hxlt : x ≤ i := (mem_prefixSet.1 hxk).le
        have hQx := hQ.1 x hxk
        rw [Q.part_eq_of_mem hBP hxB] at hQx
        simpa [hxlt] using hQx
      · rw [hpart_other x hxk hxB]
        exact hQ.1 x hxk
  · rw [prefixSet_succ hk, Finset.mem_insert] at hx
    rcases hx with rfl | hxk
    · rw [hpart_i, Finset.mem_insert] at hy
      rcases hy with rfl | hyB
      · exact le_rfl
      · exact (mem_prefixSet.1 (Q.le hBP hyB)).le
    · by_cases hxB : x ∈ B
      · exact (Finset.disjoint_left.1 hBdisj hxB hxL).elim
      · rw [hpart_other x hxk hxB] at hy
        exact hQ.2 x hxk hxL y hy

private theorem isPrefixPartition_restrict {n : ℕ} {F L : Finset (Fin n)} {k : ℕ}
    {Q' : Finpartition (prefixSet n (k + 1))}
    (hQ' : IsPrefixPartition F L (k + 1) Q') :
    IsPrefixPartition F L k (Q'.restrict (prefixSet_subset_succ n k)) := by
  refine ⟨fun x hx ↦ ?_, fun x hx hxL y hy ↦ ?_⟩
  · rw [Finpartition.part_restrict _ _ hx]
    have hxk := mem_prefixSet.1 hx
    have hsucc : x ∈ prefixSet n (k + 1) := prefixSet_subset_succ n k hx
    rw [← hQ'.1 x hsucc]
    refine ⟨fun hall y hy ↦ ?_, fun hall y hy ↦ hall y (Finset.mem_inter.1 hy).1⟩
    by_cases hylt : y.1 < k
    · exact hall y (Finset.mem_inter.2 ⟨hy, mem_prefixSet.2 hylt⟩)
    · have hys : y ∈ prefixSet n (k + 1) := Q'.part_subset x hy
      rw [mem_prefixSet] at hys
      exact le_of_lt (show x < y from by simp only [Fin.lt_def]; omega)
  · rw [Finpartition.part_restrict _ _ hx, Finset.mem_inter] at hy
    exact hQ'.2 x (prefixSet_subset_succ n k hx) hxL y hy.1

private theorem restrict_adjoinPrefixPart {n k : ℕ} (hk : k < n)
    (Q : Finpartition (prefixSet n k)) (B : Finset (Fin n)) (hB : B ∈ Q.parts) :
    (adjoinPrefixPart hk Q B hB).restrict (prefixSet_subset_succ n k) = Q := by
  apply Finpartition.ext
  ext C
  rw [Finpartition.parts_restrict]
  dsimp only [adjoinPrefixPart]
  simp only [Finset.mem_erase, Finset.bot_eq_empty, Finset.mem_image, Finset.mem_insert]
  have hB_inter : insert ⟨k, hk⟩ B ∩ prefixSet n k = B := Finset.ext fun x ↦ by
    simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hxs⟩ ↦ hx.resolve_left (fun hxk ↦ notMem_prefixSet_self hk (hxk ▸ hxs)),
      fun hxB ↦ ⟨Or.inr hxB, Q.le hB hxB⟩⟩
  constructor
  · rintro ⟨_, D, rfl | ⟨_, hDQ⟩, rfl⟩
    · rwa [hB_inter]
    · rwa [Finset.inter_eq_left.2 (Q.le hDQ)]
  · intro hC
    by_cases hCB : C = B
    · exact ⟨Q.ne_empty hC, insert ⟨k, hk⟩ B, Or.inl rfl, hB_inter.trans hCB.symm⟩
    · exact ⟨Q.ne_empty hC, C, Or.inr ⟨hCB, hC⟩, Finset.inter_eq_left.2 (Q.le hC)⟩

private theorem restrict_extendPrefixPart {n k : ℕ} (hk : k < n)
    (Q : Finpartition (prefixSet n k)) :
    (extendPrefixPart hk Q).restrict (prefixSet_subset_succ n k) = Q := by
  apply Finpartition.ext
  ext C
  rw [Finpartition.parts_restrict]
  dsimp only [extendPrefixPart]
  rw [Finpartition.extend_parts]
  simp only [Finset.mem_erase, Finset.bot_eq_empty, Finset.mem_image, Finset.mem_insert]
  constructor
  · rintro ⟨hCne, D, rfl | hDQ, rfl⟩
    · exfalso
      apply hCne
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact notMem_prefixSet_self hk
    · rwa [Finset.inter_eq_left.2 (Q.le hDQ)]
  · intro hC
    exact ⟨Q.ne_empty hC, C, Or.inr hC, Finset.inter_eq_left.2 (Q.le hC)⟩

private theorem prefixStep_ofMem_left_inv {n : ℕ} {F L : Finset (Fin n)} {k : ℕ}
    (hk : k < n) (hi : (⟨k, hk⟩ : Fin n) ∈ F)
    (Q' : Finpartition (prefixSet n (k + 1))) (hQ' : IsPrefixPartition F L (k + 1) Q') :
    extendPrefixPart hk (Q'.restrict (prefixSet_subset_succ n k)) = Q' := by
  apply Finpartition.ext
  let i : Fin n := ⟨k, hk⟩
  have hik : i.1 = k := rfl
  have hsucc : i ∈ prefixSet n (k + 1) := by
    rw [prefixSet_succ hk]; exact Finset.mem_insert_self _ _
  have hmin_i : ∀ y ∈ Q'.part i, i ≤ y := (hQ'.1 i hsucc).2 hi
  have hpart_i : Q'.part i = {i} := Finset.ext fun y ↦ by
    simp only [Finset.mem_singleton]
    refine ⟨fun hy ↦ le_antisymm ?_ (hmin_i y hy), by rintro rfl; exact Q'.mem_part hsucc⟩
    have hys := mem_prefixSet.1 (Q'.part_subset i hy)
    simp only [Fin.le_def]
    omega
  have hsing_mem : ({i} : Finset (Fin n)) ∈ Q'.parts := hpart_i ▸ Q'.part_mem.2 hsucc
  have hrest_sub : ∀ D ∈ Q'.parts, D ≠ {i} → D ⊆ prefixSet n k := fun D hD hDne x hx ↦ by
    have hxsucc := mem_prefixSet.1 (Q'.le hD hx)
    have hxi : x ≠ i := fun h ↦ hDne (Q'.eq_of_mem_parts hD hsing_mem (h ▸ hx)
      (Finset.mem_singleton_self i))
    rw [mem_prefixSet]
    have hxne : x.1 ≠ k := fun h ↦ hxi (Fin.ext h)
    omega
  ext C
  dsimp only [extendPrefixPart]
  rw [Finpartition.extend_parts, Finset.mem_insert, Finpartition.parts_restrict,
    Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨hCne, D, hD, rfl⟩)
    · exact hsing_mem
    · by_cases hDeq : D = {i}
      · subst hDeq
        have hemp : ({i} : Finset (Fin n)) ∩ prefixSet n k = ⊥ :=
          Finset.eq_empty_iff_forall_notMem.2 fun x hx ↦ by
            have hxi : x = i := Finset.mem_singleton.1 (Finset.mem_inter.1 hx).1
            rw [hxi] at hx
            exact notMem_prefixSet_self hk (Finset.mem_inter.1 hx).2
        exact absurd hemp hCne
      · change D ∩ prefixSet n k ∈ Q'.parts
        rwa [Finset.inter_eq_left.2 (hrest_sub D hD hDeq)]
  · intro hC
    by_cases hCeq : C = {i}
    · exact Or.inl hCeq
    · exact Or.inr ⟨Q'.ne_empty hC, C, hC, Finset.inter_eq_left.2 (hrest_sub C hC hCeq)⟩

private noncomputable def prefixStepEquivOfMem {n : ℕ} (F L : Finset (Fin n)) {k : ℕ}
    (hk : k < n) (hi : (⟨k, hk⟩ : Fin n) ∈ F) :
    {Q' : Finpartition (prefixSet n (k + 1)) // IsPrefixPartition F L (k + 1) Q'} ≃
      {Q : Finpartition (prefixSet n k) // IsPrefixPartition F L k Q} where
  toFun Q' := ⟨Q'.1.restrict (prefixSet_subset_succ n k), isPrefixPartition_restrict Q'.2⟩
  invFun Q := ⟨extendPrefixPart hk Q.1, isPrefixPartition_extend hk hi Q.2⟩
  left_inv Q' := Subtype.ext (prefixStep_ofMem_left_inv hk hi Q'.1 Q'.2)
  right_inv Q := Subtype.ext (restrict_extendPrefixPart hk Q.1)

private theorem prefixStep_ofNotMem_left_inv {n : ℕ} {F L : Finset (Fin n)} {k : ℕ}
    (hk : k < n) (hi : (⟨k, hk⟩ : Fin n) ∉ F)
    (Q' : Finpartition (prefixSet n (k + 1))) (hQ' : IsPrefixPartition F L (k + 1) Q')
    (hB : Q'.part ⟨k, hk⟩ ∩ prefixSet n k ∈
      (Q'.restrict (prefixSet_subset_succ n k)).parts) :
    adjoinPrefixPart hk (Q'.restrict (prefixSet_subset_succ n k))
      (Q'.part ⟨k, hk⟩ ∩ prefixSet n k) hB = Q' := by
  apply Finpartition.ext
  let i : Fin n := ⟨k, hk⟩
  have hsucc : i ∈ prefixSet n (k + 1) := by
    rw [prefixSet_succ hk]; exact Finset.mem_insert_self _ _
  let Q := Q'.restrict (prefixSet_subset_succ n k)
  let B := Q'.part i ∩ prefixSet n k
  have hPi_mem : Q'.part i ∈ Q'.parts := Q'.part_mem.2 hsucc
  have hB_ins : insert i B = Q'.part i := Finset.ext fun x ↦ by
    simp only [B, Finset.mem_insert, Finset.mem_inter]
    refine ⟨by rintro (rfl | ⟨hx, _⟩); exacts [Q'.mem_part hsucc, hx], fun hx ↦ ?_⟩
    have hxs := mem_prefixSet.1 (Q'.part_subset i hx)
    by_cases hxk : x.1 = k
    · exact Or.inl (Fin.ext hxk)
    · exact Or.inr ⟨hx, mem_prefixSet.2 (by omega)⟩
  have hsubD : ∀ D ∈ Q'.parts, D ≠ Q'.part i → D ⊆ prefixSet n k := fun D hD hDne x hx ↦ by
    have hxs := mem_prefixSet.1 (Q'.le hD hx)
    have hxi : x ≠ i := fun h ↦ hDne (Q'.eq_of_mem_parts hD hPi_mem (h ▸ hx) (Q'.mem_part hsucc))
    exact mem_prefixSet.2 (by have : x.1 ≠ k := fun h ↦ hxi (Fin.ext h); omega)
  have hne_sing : Q'.part i ≠ {i} := fun heq ↦ hi ((hQ'.1 i hsucc).1 fun y hy ↦ by
    rw [heq, Finset.mem_singleton] at hy; exact hy.ge)
  have hB_ne : B ≠ ∅ := fun hemp ↦ hne_sing (Finset.ext fun y ↦ by
    simp only [Finset.mem_singleton]
    refine ⟨fun hy ↦ ?_, by rintro rfl; exact Q'.mem_part hsucc⟩
    by_contra hyn
    have hys := mem_prefixSet.1 (Q'.part_subset i hy)
    exact Finset.notMem_empty y (hemp ▸ Finset.mem_inter.2 ⟨hy, mem_prefixSet.2 (by
      have : y.1 ≠ k := fun h ↦ hyn (Fin.ext h); omega)⟩))
  have hQparts : Q.parts = insert B (Q'.parts.erase (Q'.part i)) := by
    ext D
    simp only [Q, Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image,
      Finset.bot_eq_empty, Finset.mem_insert]
    constructor
    · rintro ⟨hDne, C, hC, rfl⟩
      rcases eq_or_ne C (Q'.part i) with rfl | hCne
      · exact Or.inl rfl
      · change C ∩ prefixSet n k = B ∨ C ∩ prefixSet n k ≠ Q'.part i ∧ C ∩ prefixSet n k ∈ Q'.parts
        rw [Finset.inter_eq_left.2 (hsubD C hC hCne)]
        exact Or.inr ⟨hCne, hC⟩
    · rintro (rfl | ⟨hDne, hD⟩)
      · exact ⟨hB_ne, Q'.part i, hPi_mem, rfl⟩
      · exact ⟨Q'.ne_empty hD, D, hD, Finset.inter_eq_left.2 (hsubD D hD hDne)⟩
  have hB_notMem : B ∉ Q'.parts.erase (Q'.part i) := fun hBm ↦ by
    obtain ⟨hBne, hBP⟩ := Finset.mem_erase.1 hBm
    obtain ⟨x, hxB⟩ := Finset.nonempty_iff_ne_empty.2 hB_ne
    exact hBne (Q'.eq_of_mem_parts hBP hPi_mem hxB (Finset.inter_subset_left hxB))
  dsimp only [adjoinPrefixPart]
  rw [show (⟨k, hk⟩ : Fin n) = i from rfl, hB_ins, hQparts, Finset.erase_insert hB_notMem,
    Finset.insert_erase hPi_mem]

private theorem prefixStep_ofNotMem_mem_parts {n : ℕ} {F L : Finset (Fin n)} {k : ℕ}
    (hk : k < n) (hi : (⟨k, hk⟩ : Fin n) ∉ F)
    (Q' : Finpartition (prefixSet n (k + 1))) (hQ' : IsPrefixPartition F L (k + 1) Q') :
    Q'.part ⟨k, hk⟩ ∩ prefixSet n k ∈ (Q'.restrict (prefixSet_subset_succ n k)).parts := by
  let i : Fin n := ⟨k, hk⟩
  have hsucc : i ∈ prefixSet n (k + 1) := by
    rw [prefixSet_succ hk]; exact Finset.mem_insert_self _ _
  have hne_sing : Q'.part i ≠ {i} := fun heq ↦ hi ((hQ'.1 i hsucc).1 fun y hy ↦ by
    rw [heq, Finset.mem_singleton] at hy; exact hy.ge)
  have hB_ne : Q'.part i ∩ prefixSet n k ≠ ∅ := fun hemp ↦ hne_sing (Finset.ext fun y ↦ by
    simp only [Finset.mem_singleton]
    refine ⟨fun hy ↦ ?_, by rintro rfl; exact Q'.mem_part hsucc⟩
    by_contra hyn
    have hys := mem_prefixSet.1 (Q'.part_subset i hy)
    have hynk : y ∈ prefixSet n k := mem_prefixSet.2 (by
      have : y.1 ≠ k := fun h ↦ hyn (Fin.ext h); omega)
    exact Finset.notMem_empty y (hemp ▸ Finset.mem_inter.2 ⟨hy, hynk⟩))
  rw [Finpartition.parts_restrict, Finset.mem_erase]
  exact ⟨hB_ne, Finset.mem_image_of_mem _ (Q'.part_mem.2 hsucc)⟩

private noncomputable def prefixStepEquivOfNotMem {n : ℕ} (F L : Finset (Fin n)) {k : ℕ}
    (hk : k < n) (hi : (⟨k, hk⟩ : Fin n) ∉ F) :
    {Q' : Finpartition (prefixSet n (k + 1)) // IsPrefixPartition F L (k + 1) Q'} ≃
      {Q : Finpartition (prefixSet n k) // IsPrefixPartition F L k Q} ×
        Fin (openBlockCount F L ⟨k, hk⟩) :=
  let e1 : {Q' : Finpartition (prefixSet n (k + 1)) // IsPrefixPartition F L (k + 1) Q'} ≃
      (Σ Q : {Q : Finpartition (prefixSet n k) // IsPrefixPartition F L k Q},
        {B : Finset (Fin n) // B ∈ openParts L Q.1}) :=
    { toFun := fun Q' ↦
        let Q := Q'.1.restrict (prefixSet_subset_succ n k)
        let hQ := isPrefixPartition_restrict Q'.2
        let i : Fin n := ⟨k, hk⟩
        have hsucc : i ∈ prefixSet n (k + 1) := by
          rw [prefixSet_succ hk]; exact Finset.mem_insert_self _ _
        let B := Q'.1.part i ∩ prefixSet n k
        have hBQ : B ∈ Q.parts := prefixStep_ofNotMem_mem_parts hk hi Q'.1 Q'.2
        have hBdisj : Disjoint B L := Finset.disjoint_left.2 fun x hx hxL ↦ by
          rw [Finset.mem_inter] at hx
          have hxi : x < i := mem_prefixSet.1 hx.2
          have hpart_x : Q'.1.part x = Q'.1.part i :=
            Q'.1.part_eq_of_mem (Q'.1.part_mem.2 hsucc) hx.1
          have hle := Q'.2.2 x (prefixSet_subset_succ n k hx.2) hxL i
            (hpart_x ▸ Q'.1.mem_part hsucc)
          exact not_le_of_gt hxi hle
        ⟨⟨Q, hQ⟩, ⟨B, Finset.mem_filter.2 ⟨hBQ, hBdisj⟩⟩⟩
      invFun := fun ⟨Q, B⟩ ↦
        ⟨adjoinPrefixPart hk Q.1 B.1 (Finset.mem_filter.1 B.2).1,
          isPrefixPartition_adjoin hk hi Q.2 B.2⟩
      left_inv := fun Q' ↦ Subtype.ext
        (prefixStep_ofNotMem_left_inv hk hi Q'.1 Q'.2
          (prefixStep_ofNotMem_mem_parts hk hi Q'.1 Q'.2))
      right_inv := fun ⟨⟨Q, hQ⟩, ⟨B, hB⟩⟩ ↦ by
        have hBP : B ∈ Q.parts := (Finset.mem_filter.1 hB).1
        have hQeq : (adjoinPrefixPart hk Q B hBP).restrict (prefixSet_subset_succ n k) = Q :=
          restrict_adjoinPrefixPart hk Q B hBP
        have hpart : (adjoinPrefixPart hk Q B hBP).part ⟨k, hk⟩ = insert ⟨k, hk⟩ B :=
          Finpartition.part_eq_of_mem _
            (by dsimp [adjoinPrefixPart]; exact Finset.mem_insert_self _ _)
            (Finset.mem_insert_self _ _)
        have hBeq : (adjoinPrefixPart hk Q B hBP).part ⟨k, hk⟩ ∩ prefixSet n k = B := by
          rw [hpart]
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hxs⟩ ↦
            hx.resolve_left (fun hxk ↦ notMem_prefixSet_self hk (hxk ▸ hxs)),
            fun hxB ↦ ⟨Or.inr hxB, Q.le hBP hxB⟩⟩
        have hheq : ∀ (Q₁ : {Q // IsPrefixPartition F L k Q}) (_ : Q₁ = ⟨Q, hQ⟩)
            (B₁ : {B // B ∈ openParts L Q₁.1}),
            B₁.1 = B → HEq B₁ (⟨B, hB⟩ : {B // B ∈ openParts L Q}) := by
          rintro _ rfl ⟨B₁, _⟩ rfl
          rfl
        exact Sigma.ext (Subtype.ext hQeq) (hheq _ (Subtype.ext hQeq) _ hBeq) }
  e1.trans
    ((Equiv.sigmaCongrRight fun Q ↦ openPartsEquivFin hk hi Q.2).trans (Equiv.sigmaEquivProd _ _))

private def PrefixChoices {n : ℕ} (F L : Finset (Fin n)) (k : ℕ) : Type :=
  (i : {i : Fin n // i.1 < k ∧ i ∉ F}) → Fin (openBlockCount F L i.1)

private def prefixChoicesSuccEquivOfMem {n : ℕ} (F L : Finset (Fin n)) {k : ℕ}
    (hk : k < n) (hi : (⟨k, hk⟩ : Fin n) ∈ F) :
    PrefixChoices F L (k + 1) ≃ PrefixChoices F L k where
  toFun f j := f ⟨j.1, Nat.lt_succ_of_lt j.2.1, j.2.2⟩
  invFun g j :=
    have hj1 : j.1.1 < k + 1 := j.2.1
    have hjF : j.1 ∉ F := j.2.2
    have hne : j.1.1 ≠ k := fun heq ↦ hjF ((Fin.ext heq : j.1 = ⟨k, hk⟩) ▸ hi)
    g ⟨j.1, by omega, hjF⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def prefixChoicesSuccEquivOfNotMem {n : ℕ} (F L : Finset (Fin n)) {k : ℕ}
    (hk : k < n) (hi : (⟨k, hk⟩ : Fin n) ∉ F) :
    PrefixChoices F L (k + 1) ≃ PrefixChoices F L k × Fin (openBlockCount F L ⟨k, hk⟩) where
  toFun f := (fun j ↦ f ⟨j.1, Nat.lt_succ_of_lt j.2.1, j.2.2⟩,
    f ⟨⟨k, hk⟩, Nat.lt_succ_self k, hi⟩)
  invFun p j :=
    if hjk : j.1.1 < k then p.1 ⟨j.1, hjk, j.2.2⟩
    else
      have hj1 : j.1.1 < k + 1 := j.2.1
      have hik : (⟨k, hk⟩ : Fin n).1 = k := rfl
      have heq : j.1 = ⟨k, hk⟩ := Fin.ext (by rw [hik]; omega)
      cast (congrArg (fun x ↦ Fin (openBlockCount F L x)) heq.symm) p.2
  left_inv f := by
    funext j
    dsimp only
    split_ifs with hjk
    · rfl
    · have hj1 : j.1.1 < k + 1 := j.2.1
      have hik : (⟨k, hk⟩ : Fin n).1 = k := rfl
      have heq : j.1 = ⟨k, hk⟩ := Fin.ext (by rw [hik]; omega)
      have hj_eq : j = ⟨⟨k, hk⟩, Nat.lt_succ_self k, hi⟩ := Subtype.ext heq
      subst hj_eq
      rfl
  right_inv p := by
    apply Prod.ext
    · funext j
      simp [j.2.1]
    · simp only [lt_irrefl, dite_false]
      rfl

private noncomputable def prefixPartitionEquiv {n : ℕ} (F L : Finset (Fin n)) :
    ∀ k : ℕ, k ≤ n →
      {Q : Finpartition (prefixSet n k) // IsPrefixPartition F L k Q} ≃ PrefixChoices F L k
  | 0, _ =>
    have : Unique {Q : Finpartition (prefixSet n 0) // IsPrefixPartition F L 0 Q} :=
      { default := ⟨(Finpartition.empty _).copy (prefixSet_zero n).symm,
          fun x hx ↦ by rw [prefixSet_zero] at hx; exact (Finset.notMem_empty x hx).elim,
          fun x hx ↦ by rw [prefixSet_zero] at hx; exact (Finset.notMem_empty x hx).elim⟩
        uniq := fun Q ↦ Subtype.ext <| Finpartition.ext <| by
          have : Q.1.parts = ∅ := Finpartition.parts_eq_empty_iff.2 (prefixSet_zero n)
          rw [this]
          simp [Finpartition.empty_parts] }
    have : IsEmpty {i : Fin n // i.1 < 0 ∧ i ∉ F} := ⟨fun i ↦ Nat.not_lt_zero _ i.2.1⟩
    have : Unique (PrefixChoices F L 0) :=
      Pi.uniqueOfIsEmpty (fun i : {i : Fin n // i.1 < 0 ∧ i ∉ F} ↦ Fin (openBlockCount F L i.1))
    ⟨fun _ ↦ default, fun _ ↦ default, fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ Subsingleton.elim _ _⟩
  | k + 1, hk =>
    let hk' : k < n := Nat.lt_of_succ_le hk
    let i : Fin n := ⟨k, hk'⟩
    let ih := prefixPartitionEquiv F L k (Nat.le_of_succ_le hk)
    if hi : i ∈ F then
      (prefixStepEquivOfMem F L hk' hi).trans
        (ih.trans (prefixChoicesSuccEquivOfMem F L hk' hi).symm)
    else
      (prefixStepEquivOfNotMem F L hk' hi).trans
        ((ih.prodCongr (Equiv.refl _)).trans (prefixChoicesSuccEquivOfNotMem F L hk' hi).symm)

/-- Explicit bijection between the fiber of set partitions of `Fin n` with block extrema
`(blockMins P, blockMaxs P) = (F, L)` and choice tuples `g_i : Fin (openBlockCount F L i)` over
non-minimal elements `i ∉ F` (when `|F| = |L|`). -/
noncomputable def finpartitionFiberEquiv {n : ℕ} (F L : Finset (Fin n))
    (hcard : F.card = L.card) :
    {P : Finpartition (Finset.univ : Finset (Fin n)) // blockMins P = F ∧ blockMaxs P = L} ≃
      ((i : {i : Fin n // i ∉ F}) → Fin (openBlockCount F L i.1)) :=
  let eCopy :
      {P : Finpartition (Finset.univ : Finset (Fin n)) // blockMins P = F ∧ blockMaxs P = L} ≃
        {Q : Finpartition (prefixSet n n) // IsPrefixPartition F L n Q} :=
    { toFun := fun P ↦
        ⟨P.1.copy (prefixSet_eq_univ le_rfl).symm,
          (isPrefixPartition_iff_blockMins_blockMaxs hcard P.1).2 P.2⟩
      invFun := fun Q ↦
        ⟨Q.1.copy (prefixSet_eq_univ le_rfl), by
          rw [← isPrefixPartition_iff_blockMins_blockMaxs hcard]
          exact Q.2⟩
      left_inv := fun P ↦ Subtype.ext (Finpartition.ext rfl)
      right_inv := fun Q ↦ Subtype.ext (Finpartition.ext rfl) }
  let eDom : PrefixChoices F L n ≃
      ((i : {i : Fin n // i ∉ F}) → Fin (openBlockCount F L i.1)) :=
    { toFun := fun f i ↦ f ⟨i.1, i.1.2, i.2⟩
      invFun := fun g i ↦ g ⟨i.1, i.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  eCopy.trans ((prefixPartitionEquiv F L n le_rfl).trans eDom)

/-- Exact fiber cardinality formula: for any `F, L : Finset (Fin n)` with `|F| = |L|`, the number
of set partitions of `Fin n` with `blockMins P = F` and `blockMaxs P = L` equals
`∏ i ∉ F, openBlockCount F L i`. -/
theorem card_filter_blockMins_blockMaxs_eq {n : ℕ} (F L : Finset (Fin n))
    (hcard : F.card = L.card) :
    #{P : Finpartition (Finset.univ : Finset (Fin n)) | blockMins P = F ∧ blockMaxs P = L} =
      ∏ i ∈ Finset.univ.filter (· ∉ F), openBlockCount F L i := by
  classical
  rw [← Fintype.card_subtype, Fintype.card_congr (finpartitionFiberEquiv F L hcard),
    Fintype.card_pi]
  simp only [Fintype.card_fin]
  have hprod :
      (∏ i : {i : Fin n // i ∉ F}, openBlockCount F L i.1) =
        ∏ i : {i : Fin n // i ∈ Finset.univ.filter (· ∉ F)}, openBlockCount F L i.1 :=
    Fintype.prod_equiv (Equiv.subtypeEquivRight fun i ↦ by simp) _ _ fun _ ↦ rfl
  rw [hprod, Finset.prod_coe_sort (Finset.univ.filter (· ∉ F)) (openBlockCount F L)]

/-- Every pair `(F, L)` with `|F| = |L|` and positive open-block depth
`0 < openBlockCount F L i` at every `i : Fin n` is realized as `(blockMins P, blockMaxs P)` for
some set partition `P` of `Fin n`. -/
theorem exists_finpartition_blockMins_blockMaxs_eq {n : ℕ} (F L : Finset (Fin n))
    (hcard : F.card = L.card)
    (hbal : ∀ i : Fin n, (L.filter (· < i)).card < (F.filter (· ≤ i)).card) :
    ∃ P : Finpartition (Finset.univ : Finset (Fin n)), blockMins P = F ∧ blockMaxs P = L := by
  let g : (i : {i : Fin n // i ∉ F}) → Fin (openBlockCount F L i.1) := fun i ↦
    ⟨0, Nat.sub_pos_of_lt (hbal i.1)⟩
  let P := (finpartitionFiberEquiv F L hcard).symm g
  exact ⟨P.1, P.2⟩

/-! ### Non-Vacuity Witnesses -/

/-- Concrete witness on `Fin 6` corresponding to `{{1, 4}, {2, 3, 6}, {5}}` (zero-indexed
`{{0, 3}, {1, 2, 5}, {4}}`): verifies `blockMins = {0, 1, 4}`, `blockMaxs = {3, 4, 5}`, and the
active-block depth values `d_2 = 2`, `d_3 = 2`, `d_5 = 1`. -/
theorem setPartition_witness_fin6 :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 6)),
      P.parts = ({({0, 3} : Finset (Fin 6)), {1, 2, 5}, {4}} : Finset (Finset (Fin 6))) ∧
      blockMins P = ({0, 1, 4} : Finset (Fin 6)) ∧
      blockMaxs P = ({3, 4, 5} : Finset (Fin 6)) ∧
      openBlockCount (blockMins P) (blockMaxs P) 2 = 2 ∧
      openBlockCount (blockMins P) (blockMaxs P) 3 = 2 ∧
      openBlockCount (blockMins P) (blockMaxs P) 5 = 1 := by
  let parts6 : Finset (Finset (Fin 6)) := {({0, 3} : Finset (Fin 6)), {1, 2, 5}, {4}}
  let P : Finpartition (Finset.univ : Finset (Fin 6)) :=
    { parts := parts6
      supIndep := Finset.supIndep_iff_disjoint_erase.2 (by decide)
      sup_parts := by decide
      bot_notMem := by decide }
  refine ⟨P, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [blockMins_def]; decide
  · rw [blockMaxs_def]; decide
  · rw [openBlockCount_def, blockMins_def, blockMaxs_def]; decide
  · rw [openBlockCount_def, blockMins_def, blockMaxs_def]; decide
  · rw [openBlockCount_def, blockMins_def, blockMaxs_def]; decide

/-- Concrete fiber-cardinality witness on `Fin 6`: for `F = {0, 1, 4}` and `L = {3, 4, 5}`, the
fiber of set partitions with `blockMins = F` and `blockMaxs = L` has exact cardinality
`d_2 * d_3 * d_5 = 2 * 2 * 1 = 4`. -/
theorem setPartition_fiber_witness_fin6 :
    #{P : Finpartition (Finset.univ : Finset (Fin 6)) |
        blockMins P = ({0, 1, 4} : Finset (Fin 6)) ∧
          blockMaxs P = ({3, 4, 5} : Finset (Fin 6))} = 4 := by
  rw [card_filter_blockMins_blockMaxs_eq _ _ (by decide)]
  decide

/-- Concrete Bell-number witness on `Fin 3`: `Fin 3` has exactly `3.bell = 5` set partitions. -/
theorem card_finpartition_univ_three :
    Fintype.card (Finpartition (Finset.univ : Finset (Fin 3))) = 5 := by
  rw [card_finpartition_univ, Nat.bell_succ]
  have hsum : ∑ i ≤ 2, Nat.choose 2 i * (2 - i).bell =
      Nat.choose 2 0 * (2 - 0).bell + Nat.choose 2 1 * (2 - 1).bell +
        Nat.choose 2 2 * (2 - 2).bell := by
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
  rw [hsum]
  simp

end SetPartitionFiber

end Papers.arxiv_2603_20535
