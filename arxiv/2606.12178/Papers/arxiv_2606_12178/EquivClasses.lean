module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Lobatskii, Yakov Shubin, "On the
   maximum number of vectors in $\{0,\pm1\}^n$ with forbidden inner products", arXiv:2606.12178,
   https://arxiv.org/abs/2606.12178. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12178.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Classification and Partition of Equivalence Classes

Formalizes Section 4.1 of Lobatskii and Shubin (`arXiv:2606.12178`) under standard Lean axioms:
the trichotomy classifying every equivalence class in `M / ~` as a singleton, a snake, or a
5-cluster, the disjoint partition of `quotClasses M` into `snakeClasses M`,
`fiveClusterClasses M`, and `singleClasses M` (in bijection with `singleVectors M`), injectivity
of `snakeHead` on snake equivalence classes, and position-set cardinality bounds on classes.

## Main declarations

- `quotClass_classification`, `lem22_trichotomy`: every class in `M / ~` satisfies exactly one
  of `F.card = 1`, `IsSnake M F`, or `IsFiveCluster M F`.
- `snakeClasses`, `fiveClusterClasses`, `singleClasses`, `singleVectors`: the partition of
  `M / ~` into snakes, 5-clusters, and single vectors.
- `card_singleClasses_eq_card_singleVectors`, `card_quotClasses_eq_split`,
  `sum_quotClasses_eq_split`: cardinality and sum decomposition over the three class types.
- `IsSuitable.eq_of_snakeHead_eq`: distinct snake classes in `M / ~` have distinct heads.
- `card_familyPosSet_of_card_eq_one`, `card_familyPosSet_of_isSnake`,
  `card_familyPosSet_of_isFiveCluster`, `card_le_card_familyPosSet`: bounds on `|p(F)|`.

## Source correspondence

`eng_main.tex`, Section 4.1 (`\label{ss31}`, lines 197–231):
- `\label{lem22}`: `quotClass_classification`, `not_isSnake_of_card_eq_one`,
  `not_isFiveCluster_of_card_eq_one`, `IsSnake.not_isFiveCluster`, `lem22_trichotomy`.
- Line 219 partition: `snakeClasses`, `fiveClusterClasses`, `singleClasses`, `singleVectors`,
  `card_singleClasses_eq_card_singleVectors`, `card_quotClasses_eq_split`,
  `sum_quotClasses_eq_split`.
- `\label{cla23}`: `card_familyPosSet_of_card_eq_one`, `card_familyPosSet_of_isSnake`,
  `card_familyPosSet_of_isFiveCluster`, `card_le_card_familyPosSet`.

## Formalization Notes

None for Section 4.1.
-/

public section

namespace Papers.arxiv_2606_12178

/-! ### Auxiliary position-set and vector-reconstruction lemmas -/

private theorem dotProduct_vecOfPositions_eq_card_of_subset {n : ℕ}
    {P' : Finset (Fin n → ℤ)} {v : Fin n → ℤ} (hsub : P' ⊆ posSet v) :
    v ⬝ᵥ vecOfPositions P' = (P'.card : ℤ) := by
  rw [dotProduct_vecOfPositions_right]
  have hterm : ∀ a ∈ P', v ⬝ᵥ a = 1 := fun a ha ↦ (mem_posSet_iff.mp (hsub ha)).2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem dotProduct_vecOfPositions_mem {n : ℕ} {P' : Finset (Fin n → ℤ)}
    (hP' : P' ⊆ positions n) (hno : ∀ a ∈ P', -a ∉ P') {a : Fin n → ℤ} (ha : a ∈ P') :
    a ⬝ᵥ vecOfPositions P' = 1 := by
  rw [dotProduct_vecOfPositions_right]
  have hsum : ∑ b ∈ P', a ⬝ᵥ b = ∑ b ∈ P', (if b = a then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    by_cases hba : b = a
    · subst hba; simp [dotProduct_self_of_mem_positions (hP' ha)]
    · have hne_neg : a ≠ -b := fun heq ↦ hno b hb (heq ▸ ha)
      simp [hba, (dotProduct_eq_zero_iff_of_mem_positions (hP' ha) (hP' hb)).mpr
        ⟨Ne.symm hba, hne_neg⟩]
  rw [hsum, Finset.sum_ite_eq']
  simp [ha]

private theorem dotProduct_self_vecOfPositions_of_no_neg {n : ℕ}
    {P' : Finset (Fin n → ℤ)} (hP' : P' ⊆ positions n) (hno : ∀ a ∈ P', -a ∉ P') :
    vecOfPositions P' ⬝ᵥ vecOfPositions P' = (P'.card : ℤ) := by
  rw [vecOfPositions_dotProduct_left]
  have hterm : ∀ a ∈ P', a ⬝ᵥ vecOfPositions P' = 1 :=
    fun _ ha ↦ dotProduct_vecOfPositions_mem hP' hno ha
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem posSet_vecOfPositions_of_no_neg {n : ℕ}
    {P' : Finset (Fin n → ℤ)} (hP' : P' ⊆ positions n) (hno : ∀ a ∈ P', -a ∉ P') :
    posSet (vecOfPositions P') = P' := by
  have hsub : P' ⊆ posSet (vecOfPositions P') := fun a ha ↦
    mem_posSet_iff.mpr
      ⟨hP' ha, by rw [dotProduct_comm]; exact dotProduct_vecOfPositions_mem hP' hno ha⟩
  have hcard := card_posSet_int_of_isTernarySeq (isTernarySeq_vecOfPositions hP')
  rw [dotProduct_self_vecOfPositions_of_no_neg hP' hno] at hcard
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private theorem abs_dotProduct_le_one_of_mem_positions {n : ℕ} {v a : Fin n → ℤ}
    (hv : Combinatorics.IsTernarySeq v) (ha : a ∈ positions n) :
    -1 ≤ v ⬝ᵥ a ∧ v ⬝ᵥ a ≤ 1 := by
  rcases mem_positions_iff_exists.mp ha with ⟨i, rfl | rfl⟩
  · rw [dotProduct_unitPos_right]
    rcases Combinatorics.isTernarySeq_iff.mp hv i with hi | hi | hi <;> omega
  · rw [dotProduct_neg_unitPos_right]
    rcases Combinatorics.isTernarySeq_iff.mp hv i with hi | hi | hi <;> omega

private theorem eq_add_pos_of_dot_three {n : ℕ} {M : Finset (Fin n → ℤ)} (hM : IsSuitable M)
    {w h : Fin n → ℤ} (hw : w ∈ M) (hh : Combinatorics.IsTernarySeq h) (hh3 : h ⬝ᵥ h = 3)
    (hwh : w ⬝ᵥ h = 3) :
    ∃ a ∈ positions n, a ∉ posSet h ∧ -a ∉ posSet h ∧
      w = h + a ∧ posSet w = insert a (posSet h) := by
  have hwT := hM.isTernarySeq hw
  have hsub : posSet h ⊆ posSet w :=
    card_inter_posSet_eq_of_dot_eq_self_of_isTernarySeq hh hwT (by rw [dotProduct_comm, hwh, hh3])
  have hcw := hM.card_posSet hw
  have hch : (posSet h).card = 3 := by have := card_posSet_int_of_isTernarySeq hh; omega
  have hsdiff : (posSet w \ posSet h).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]; omega
  rcases Finset.card_eq_one.mp hsdiff with ⟨a, ha⟩
  rcases Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a) with ⟨haw, hah⟩
  have haneg : -a ∉ posSet h := fun hmem ↦ neg_not_mem_posSet haw (hsub hmem)
  have hadd := add_pos_of_isTernarySeq hh (posSet_subset_positions w haw) hah haneg
  have hpos_eq : posSet w = insert a (posSet h) := by
    rw [← Finset.singleton_union, ← ha, Finset.sdiff_union_of_subset hsub]
  have hw_eq : w = h + a := eq_of_posSet_subset_of_card_eq_of_isTernarySeq hwT hadd.1
    (le_of_eq (hpos_eq.trans hadd.2.2.symm)) (by rw [hpos_eq, hadd.2.2])
  exact ⟨a, posSet_subset_positions w haw, hah, haneg, hw_eq, hpos_eq⟩

private theorem exists_third_mem_of_three_le {α : Type*} {F : Finset α}
    {v₁ v₂ : α} (h3 : 3 ≤ F.card) (hv₁ : v₁ ∈ F) (hv₂ : v₂ ∈ F) (hne : v₁ ≠ v₂) :
    ∃ v₃ ∈ F, v₃ ≠ v₁ ∧ v₃ ≠ v₂ := by
  classical
  have hne' : ((F.erase v₁).erase v₂).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hv₂⟩),
      Finset.card_erase_of_mem hv₁]
    omega
  rcases hne' with ⟨v₃, hv₃⟩
  have hv₃' := Finset.mem_of_mem_erase hv₃
  exact ⟨v₃, Finset.mem_of_mem_erase hv₃', Finset.ne_of_mem_erase hv₃',
    Finset.ne_of_mem_erase hv₃⟩

private theorem posSet_snake_mem {n : ℕ} {M S : Finset (Fin n → ℤ)} (hM : IsSuitable M)
    (hS : IsSnake M S) {v : Fin n → ℤ} (hv : v ∈ S) :
    v - snakeHead S ∈ positions n ∧ v - snakeHead S ∉ posSet (snakeHead S) ∧
      posSet v = insert (v - snakeHead S) (posSet (snakeHead S)) := by
  obtain ⟨b, hbP, hbh, hbnh, hv_eq⟩ := hS.mem_eq_head_add hM hv
  have hpos := (add_pos_of_isTernarySeq (snakeHead_spec hS).1 hbP hbh hbnh).2.2
  have hdiff : v - snakeHead S = b := by rw [hv_eq]; simp
  rw [← hv_eq] at hpos
  rw [hdiff]
  exact ⟨hbP, hbh, hpos⟩

/-! ### 5-cluster position structure and Lemma `lem22` -/

/-- Every vector `v` in a 5-cluster `C` with head `h` satisfies `p(v) ⊆ p(h)`. -/
theorem IsFiveCluster.posSet_subset_head {n : ℕ} {M C : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hC : IsFiveCluster M C) {h : Fin n → ℤ}
    (hh : Combinatorics.IsTernarySeq h) (hvh : ∀ v ∈ C, v ⬝ᵥ h = 4)
    {v : Fin n → ℤ} (hv : v ∈ C) :
    posSet v ⊆ posSet h := by
  have hvM := (isFiveCluster_iff.mp hC).1 hv
  refine card_inter_posSet_eq_of_dot_eq_self_of_isTernarySeq (hM.isTernarySeq hvM) hh ?_
  rw [hvh v hv, hM.dotProduct_self hvM]

/-- The position set `p(C)` of a 5-cluster `C` equals `p(h)` for any witness head `h`. -/
theorem IsFiveCluster.familyPosSet_eq {n : ℕ} {M C : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hC : IsFiveCluster M C) {h : Fin n → ℤ}
    (hh : Combinatorics.IsTernarySeq h) (hh5 : h ⬝ᵥ h = 5) (hvh : ∀ v ∈ C, v ⬝ᵥ h = 4) :
    familyPosSet C = posSet h := by
  have hsub : familyPosSet C ⊆ posSet h := fun a ha ↦ by
    rcases mem_familyPosSet_iff.mp ha with ⟨v, hv, hav⟩
    exact hC.posSet_subset_head hM hh hvh hv hav
  have hcardC := (isFiveCluster_iff.mp hC).2.1
  obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  have hc1 := hM.card_posSet ((isFiveCluster_iff.mp hC).1 hv₁)
  have hc2 := hM.card_posSet ((isFiveCluster_iff.mp hC).1 hv₂)
  have hc_h : (posSet h).card = 5 := by have := card_posSet_int_of_isTernarySeq hh; omega
  have hneq_pos : posSet v₁ ≠ posSet v₂ := fun heq ↦ hne
    (eq_of_posSet_subset_of_card_eq_of_isTernarySeq
      (hM.isTernarySeq ((isFiveCluster_iff.mp hC).1 hv₁))
      (hM.isTernarySeq ((isFiveCluster_iff.mp hC).1 hv₂)) (le_of_eq heq) (by omega))
  have hlt_union : (posSet v₁).card < (posSet v₁ ∪ posSet v₂).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦
      hneq_pos (Finset.eq_of_subset_of_card_le
        (heq ▸ Finset.subset_union_right) (by omega)).symm⟩)
  have hle1 := Finset.card_le_card (Finset.union_subset
    (posSet_subset_familyPosSet hv₁) (posSet_subset_familyPosSet hv₂))
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- Every 5-cluster in a suitable family has at most `5` vectors. -/
theorem IsFiveCluster.card_le_five {n : ℕ} {M C : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hC : IsFiveCluster M C) : C.card ≤ 5 := by
  rcases (isFiveCluster_iff.mp hC).2.2 with ⟨h, hh, hh5, hvh⟩
  have hch : (posSet h).card = 5 := by have := card_posSet_int_of_isTernarySeq hh; omega
  have hinj : Set.InjOn posSet (C : Set (Fin n → ℤ)) := fun u hu v hv heq ↦
    eq_of_posSet_subset_of_card_eq_of_isTernarySeq
      (hM.isTernarySeq ((isFiveCluster_iff.mp hC).1 hu))
      (hM.isTernarySeq ((isFiveCluster_iff.mp hC).1 hv)) (le_of_eq heq)
      (by rw [hM.card_posSet ((isFiveCluster_iff.mp hC).1 hu),
        hM.card_posSet ((isFiveCluster_iff.mp hC).1 hv)])
  have himg_sub : C.image posSet ⊆ (posSet h).powersetCard 4 := fun s hs ↦ by
    rcases Finset.mem_image.mp hs with ⟨v, hv, rfl⟩
    exact Finset.mem_powersetCard.mpr
      ⟨hC.posSet_subset_head hM hh hvh hv, hM.card_posSet ((isFiveCluster_iff.mp hC).1 hv)⟩
  calc
    C.card = (C.image posSet).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((posSet h).powersetCard 4).card := Finset.card_le_card himg_sub
    _ = (posSet h).card.choose 4 := Finset.card_powersetCard 4 (posSet h)
    _ = 5 := by rw [hch]; decide

private theorem quotClass_ge_two_head_setup {n : ℕ} {M F : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hF : F ∈ quotClasses M) {v₁ v₂ : Fin n → ℤ}
    (hv₁ : v₁ ∈ F) (hv₂ : v₂ ∈ F) (hne : v₁ ≠ v₂) :
    let h := vecOfPositions (posSet v₁ ∩ posSet v₂)
    Combinatorics.IsTernarySeq h ∧ h ⬝ᵥ h = 3 ∧ posSet h = posSet v₁ ∩ posSet v₂ ∧
      v₁ ⬝ᵥ h = 3 ∧ v₂ ⬝ᵥ h = 3 := by
  have h12 := quotClasses_pairwise_dot_three hM hF hv₁ hv₂ hne
  obtain ⟨hcard12, _⟩ := hM.card_inter_posSet_eq_three_of_dot_eq_three
    (quotClasses_subset hF hv₁) (quotClasses_subset hF hv₂) hne h12
  have hsub_pos : posSet v₁ ∩ posSet v₂ ⊆ positions n :=
    Finset.inter_subset_left.trans (posSet_subset_positions v₁)
  have hno : ∀ a ∈ posSet v₁ ∩ posSet v₂, -a ∉ posSet v₁ ∩ posSet v₂ := fun a ha hneg ↦
    neg_not_mem_posSet (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hneg).1
  refine ⟨isTernarySeq_vecOfPositions hsub_pos, ?_, ?_, ?_, ?_⟩
  · rw [dotProduct_self_vecOfPositions_of_no_neg hsub_pos hno, hcard12]; rfl
  · exact posSet_vecOfPositions_of_no_neg hsub_pos hno
  · rw [dotProduct_vecOfPositions_eq_card_of_subset Finset.inter_subset_left, hcard12]; rfl
  · rw [dotProduct_vecOfPositions_eq_card_of_subset Finset.inter_subset_right, hcard12]; rfl

private theorem mem_posSet_sdiff_of_add {n : ℕ} {M F : Finset (Fin n → ℤ)} (hM : IsSuitable M)
    (hF : F ∈ quotClasses M) {v w h a : Fin n → ℤ} (hv : v ∈ F) (hw : w ∈ F) (hne : v ≠ w)
    (haP : a ∈ positions n) (hah : a ∉ posSet h) (hw_eq : w = h + a) (hv2 : v ⬝ᵥ h = 2) :
    a ∈ posSet v \ posSet h := by
  refine Finset.mem_sdiff.mpr ⟨mem_posSet_iff.mpr ⟨haP, ?_⟩, hah⟩
  have hd := quotClasses_pairwise_dot_three hM hF hv hw hne
  rw [hw_eq, dotProduct_add] at hd
  omega

private theorem quotClass_ge_three_classification {n : ℕ} {M F : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hF : F ∈ quotClasses M) (h3 : 3 ≤ F.card) :
    IsSnake M F ∨ IsFiveCluster M F := by
  obtain ⟨v₁, hv₁, v₂, hv₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
  obtain ⟨hh, hh3, hpos_h, hv₁h, hv₂h⟩ :=
    quotClass_ge_two_head_setup hM hF hv₁ hv₂ hne12
  set h := vecOfPositions (posSet v₁ ∩ posSet v₂)
  have hv₁M := quotClasses_subset hF hv₁
  have hv₂M := quotClasses_subset hF hv₂
  obtain ⟨a₁, ha₁P, ha₁h, _, hv₁_eq, hpos₁⟩ := eq_add_pos_of_dot_three hM hv₁M hh hh3 hv₁h
  obtain ⟨a₂, ha₂P, ha₂h, _, hv₂_eq, hpos₂⟩ := eq_add_pos_of_dot_three hM hv₂M hh hh3 hv₂h
  have hne_a12 : a₁ ≠ a₂ := fun heq ↦ hne12 (by rw [hv₁_eq, hv₂_eq, heq])
  have hvh_cases : ∀ v ∈ F, v ⬝ᵥ h = 2 ∨ v ⬝ᵥ h = 3 := by
    intro v hv
    by_cases hvv₁ : v = v₁
    · subst hvv₁; exact Or.inr hv₁h
    · have hvv₁_dot := quotClasses_pairwise_dot_three hM hF hv hv₁ hvv₁
      have hbd := abs_dotProduct_le_one_of_mem_positions
        (hM.isTernarySeq (quotClasses_subset hF hv)) ha₁P
      rw [hv₁_eq, dotProduct_add] at hvv₁_dot
      have hle_inter := dotProduct_le_card_inter_posSet_of_isTernarySeq
        (hM.isTernarySeq (quotClasses_subset hF hv)) hh
      have hle_h : (posSet v ∩ posSet h).card ≤ (posSet h).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hch : (posSet h).card = 3 := by have := card_posSet_int_of_isTernarySeq hh; omega
      omega
  by_cases hcase : ∃ v₃ ∈ F, v₃ ≠ v₁ ∧ v₃ ≠ v₂ ∧ v₃ ⬝ᵥ h = 3
  · rcases hcase with ⟨v₃, hv₃, hne31, hne32, hv₃h⟩
    obtain ⟨a₃, ha₃P, ha₃h, _, hv₃_eq, _⟩ :=
      eq_add_pos_of_dot_three hM (quotClasses_subset hF hv₃) hh hh3 hv₃h
    have hne_a13 : a₁ ≠ a₃ := fun heq ↦ hne31.symm (by rw [hv₁_eq, hv₃_eq, heq])
    have hne_a23 : a₂ ≠ a₃ := fun heq ↦ hne32.symm (by rw [hv₂_eq, hv₃_eq, heq])
    refine Or.inl (isSnake_iff.mpr ⟨quotClasses_subset hF, by omega, h, hh, hh3, ?_⟩)
    intro v hv
    by_contra hne3
    have hv2 : v ⬝ᵥ h = 2 := (hvh_cases v hv).resolve_right hne3
    have hva₁ := mem_posSet_sdiff_of_add hM hF hv hv₁
      (fun heq ↦ by rw [heq, hv₁h] at hv2; omega) ha₁P ha₁h hv₁_eq hv2
    have hva₂ := mem_posSet_sdiff_of_add hM hF hv hv₂
      (fun heq ↦ by rw [heq, hv₂h] at hv2; omega) ha₂P ha₂h hv₂_eq hv2
    have hva₃ := mem_posSet_sdiff_of_add hM hF hv hv₃
      (fun heq ↦ by rw [heq, hv₃h] at hv2; omega) ha₃P ha₃h hv₃_eq hv2
    have hsub3 : ({a₁, a₂, a₃} : Finset (Fin n → ℤ)) ⊆ posSet v \ posSet h := by
      simp [Finset.insert_subset_iff, hva₁, hva₂, hva₃]
    have hc3 : ({a₁, a₂, a₃} : Finset (Fin n → ℤ)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne_a12, hne_a13]), Finset.card_pair hne_a23]
    have h3_le := hc3 ▸ Finset.card_le_card hsub3
    have h2_le : 2 ≤ (posSet v ∩ posSet h).card := by
      have := dotProduct_le_card_inter_posSet_of_isTernarySeq
        (hM.isTernarySeq (quotClasses_subset hF hv)) hh
      omega
    have hsplit := Finset.card_sdiff_add_card_inter (posSet v) (posSet h)
    have hcv := hM.card_posSet (quotClasses_subset hF hv)
    omega
  · push Not at hcase
    have hpos_sub_pair : ∀ v ∈ F, v ≠ v₁ → v ≠ v₂ → posSet v ⊆ posSet v₁ ∪ posSet v₂ := by
      intro v hv hne_v1 hne_v2
      have hv2 : v ⬝ᵥ h = 2 := (hvh_cases v hv).resolve_right (hcase v hv hne_v1 hne_v2)
      have hva₁ := mem_posSet_sdiff_of_add hM hF hv hv₁ hne_v1 ha₁P ha₁h hv₁_eq hv2
      have hva₂ := mem_posSet_sdiff_of_add hM hF hv hv₂ hne_v2 ha₂P ha₂h hv₂_eq hv2
      have hsub2 : ({a₁, a₂} : Finset (Fin n → ℤ)) ⊆ posSet v \ posSet h := by
        simp [Finset.insert_subset_iff, hva₁, hva₂]
      have hc2 : ({a₁, a₂} : Finset (Fin n → ℤ)).card = 2 := Finset.card_pair hne_a12
      have hle_sdiff := Finset.card_le_card hsub2
      have h2_le_inter : 2 ≤ (posSet v ∩ posSet h).card := by
        have := dotProduct_le_card_inter_posSet_of_isTernarySeq
          (hM.isTernarySeq (quotClasses_subset hF hv)) hh
        omega
      have hsplit := Finset.card_sdiff_add_card_inter (posSet v) (posSet h)
      have hcv := hM.card_posSet (quotClasses_subset hF hv)
      have hsdiff_eq : posSet v \ posSet h = {a₁, a₂} :=
        (Finset.eq_of_subset_of_card_le hsub2 (by omega)).symm
      intro x hx
      by_cases hxh : x ∈ posSet h
      · rw [hpos_h] at hxh
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hxh).1)
      · have hxs : x ∈ posSet v \ posSet h := Finset.mem_sdiff.mpr ⟨hx, hxh⟩
        rw [hsdiff_eq, Finset.mem_insert, Finset.mem_singleton] at hxs
        rcases hxs with rfl | rfl
        · rw [hpos₁]; exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_self x _))
        · rw [hpos₂]; exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self x _))
    obtain ⟨v₃, hv₃, hne31, hne32⟩ := exists_third_mem_of_three_le h3 hv₁ hv₂ hne12
    set P₃ := posSet v₁ ∪ posSet v₂ ∪ posSet v₃
    have hP₃_eq : P₃ = posSet v₁ ∪ posSet v₂ :=
      Finset.union_eq_left.mpr (hpos_sub_pair v₃ hv₃ hne31 hne32)
    have hP₃_pos : P₃ ⊆ positions n := hP₃_eq ▸
      Finset.union_subset (posSet_subset_positions v₁) (posSet_subset_positions v₂)
    have hP₃_no_neg : ∀ a ∈ P₃, -a ∉ P₃ := by
      have hno12 := (hM.card_inter_posSet_eq_three_of_dot_eq_three hv₁M hv₂M hne12
        (quotClasses_pairwise_dot_three hM hF hv₁ hv₂ hne12)).2
      have hno21 := (hM.card_inter_posSet_eq_three_of_dot_eq_three hv₂M hv₁M hne12.symm
        (quotClasses_pairwise_dot_three hM hF hv₂ hv₁ hne12.symm)).2
      rw [hP₃_eq]
      intro a ha hneg
      rcases Finset.mem_union.mp ha with ha1 | ha2 <;>
        rcases Finset.mem_union.mp hneg with hn1 | hn2
      · exact neg_not_mem_posSet ha1 hn1
      · exact hno12 a ha1 hn2
      · exact hno21 a ha2 hn1
      · exact neg_not_mem_posSet ha2 hn2
    have hP₃_insert : P₃ = insert a₁ (insert a₂ (posSet h)) := by
      rw [hP₃_eq, hpos₁, hpos₂]; ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hP₃_card : P₃.card = 5 := by
      have hch : (posSet h).card = 3 := by have := card_posSet_int_of_isTernarySeq hh; omega
      rw [hP₃_insert, Finset.card_insert_of_notMem (by simp [hne_a12, ha₁h]),
        Finset.card_insert_of_notMem ha₂h, hch]
    set g := vecOfPositions P₃
    have hgT : Combinatorics.IsTernarySeq g := isTernarySeq_vecOfPositions hP₃_pos
    have hg5 : g ⬝ᵥ g = 5 := by
      rw [dotProduct_self_vecOfPositions_of_no_neg hP₃_pos hP₃_no_neg, hP₃_card]; rfl
    have hpos_g : posSet g = P₃ := posSet_vecOfPositions_of_no_neg hP₃_pos hP₃_no_neg
    refine Or.inr (isFiveCluster_iff.mpr ⟨quotClasses_subset hF, h3, g, hgT, hg5, ?_⟩)
    intro v hv
    have hvM := quotClasses_subset hF hv
    have hsub_g : posSet v ⊆ posSet g := by
      rw [hpos_g, hP₃_eq]
      by_cases h1 : v = v₁
      · subst h1; exact Finset.subset_union_left
      · by_cases h2 : v = v₂
        · subst h2; exact Finset.subset_union_right
        · exact hpos_sub_pair v hv h1 h2
    have hdot := dotProduct_eq_card_posSet_sub_of_isTernarySeq (hM.isTernarySeq hvM) hgT
    have hfilt : (posSet v).filter (fun a ↦ -a ∈ posSet g) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a ha hneg
      rw [hpos_g] at hsub_g hneg
      exact hP₃_no_neg a (hsub_g ha) hneg
    rw [Finset.inter_eq_left.mpr hsub_g, hfilt, Finset.card_empty, hM.card_posSet hvM] at hdot
    omega

/-- Every equivalence class in `M / ~` of a suitable family `M` has cardinality `1`, is a snake,
or is a 5-cluster. -/
theorem quotClass_classification {n : ℕ} {M F : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hF : F ∈ quotClasses M) :
    F.card = 1 ∨ IsSnake M F ∨ IsFiveCluster M F := by
  have hpos : 1 ≤ F.card := Finset.Nonempty.card_pos (quotClasses_nonempty hM hF)
  rcases Nat.lt_trichotomy F.card 2 with h1 | h2 | h3
  · exact Or.inl (by omega)
  · refine Or.inr (Or.inl ?_)
    obtain ⟨v₁, hv₁, v₂, hv₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
    obtain ⟨hh, hh3, _, hv₁h, hv₂h⟩ := quotClass_ge_two_head_setup hM hF hv₁ hv₂ hne12
    have hsub : {v₁, v₂} ⊆ F := by simp [Finset.insert_subset_iff, hv₁, hv₂]
    have hF_eq : F = {v₁, v₂} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne12]; omega)).symm
    refine isSnake_iff.mpr ⟨quotClasses_subset hF, by omega,
      vecOfPositions (posSet v₁ ∩ posSet v₂), hh, hh3, ?_⟩
    intro v hv
    rw [hF_eq, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  · exact Or.inr (quotClass_ge_three_classification hM hF h3)

/-- A singleton set cannot be a snake. -/
theorem not_isSnake_of_card_eq_one {n : ℕ} {M F : Finset (Fin n → ℤ)}
    (hcard : F.card = 1) : ¬ IsSnake M F := by
  intro hS; have := (isSnake_iff.mp hS).2.1; omega

/-- A singleton set cannot be a 5-cluster. -/
theorem not_isFiveCluster_of_card_eq_one {n : ℕ} {M F : Finset (Fin n → ℤ)}
    (hcard : F.card = 1) : ¬ IsFiveCluster M F := by
  intro hC; have := (isFiveCluster_iff.mp hC).2.1; omega

/-- No snake in a suitable family can simultaneously be a 5-cluster. -/
theorem IsSnake.not_isFiveCluster {n : ℕ} {M F : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hS : IsSnake M F) : ¬ IsFiveCluster M F := by
  intro hC
  rcases isFiveCluster_iff.mp hC with ⟨_, h3, g, hgT, _, hvg⟩
  obtain ⟨v₁, hv₁, v₂, hv₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
  obtain ⟨v₃, hv₃, hne31, hne32⟩ := exists_third_mem_of_three_le h3 hv₁ hv₂ hne12
  obtain ⟨_, ha₁h, hpos₁⟩ := posSet_snake_mem hM hS hv₁
  obtain ⟨_, ha₂h, hpos₂⟩ := posSet_snake_mem hM hS hv₂
  obtain ⟨_, ha₃h, hpos₃⟩ := posSet_snake_mem hM hS hv₃
  let b₁ := v₁ - snakeHead F
  let b₂ := v₂ - snakeHead F
  let b₃ := v₃ - snakeHead F
  have hb₁h : b₁ ∉ posSet (snakeHead F) := ha₁h
  have hb₂h : b₂ ∉ posSet (snakeHead F) := ha₂h
  have hb₃h : b₃ ∉ posSet (snakeHead F) := ha₃h
  have hsub_union : insert b₁ (insert b₂ (insert b₃ (posSet (snakeHead F)))) ⊆ posSet g := by
    intro a ha; simp only [Finset.mem_insert] at ha
    rcases ha with rfl | rfl | rfl | hah
    · exact hC.posSet_subset_head hM hgT hvg hv₁ (hpos₁ ▸ Finset.mem_insert_self _ _)
    · exact hC.posSet_subset_head hM hgT hvg hv₂ (hpos₂ ▸ Finset.mem_insert_self _ _)
    · exact hC.posSet_subset_head hM hgT hvg hv₃ (hpos₃ ▸ Finset.mem_insert_self _ _)
    · exact hC.posSet_subset_head hM hgT hvg hv₁ (hpos₁ ▸ Finset.mem_insert_of_mem hah)
  have hne_12 : b₁ ≠ b₂ := fun h ↦ hne12 (sub_left_inj.mp h)
  have hne_13 : b₁ ≠ b₃ := fun h ↦ hne31.symm (sub_left_inj.mp h)
  have hne_23 : b₂ ≠ b₃ := fun h ↦ hne32.symm (sub_left_inj.mp h)
  have hc_lhs : (insert b₁ (insert b₂ (insert b₃ (posSet (snakeHead F))))).card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_12, hne_13, hb₁h]),
      Finset.card_insert_of_notMem (by simp [hne_23, hb₂h]),
      Finset.card_insert_of_notMem hb₃h, hS.card_posSet_snakeHead]
  have hc_g : (posSet g).card = 5 := by have := card_posSet_int_of_isTernarySeq hgT; omega
  have hle := Finset.card_le_card hsub_union
  omega

/-- Every equivalence class in `M / ~` satisfies exactly one of `|F| = 1`, `IsSnake M F`, or
`IsFiveCluster M F`. -/
theorem lem22_trichotomy {n : ℕ} {M F : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hF : F ∈ quotClasses M) :
    (F.card = 1 ∧ ¬ IsSnake M F ∧ ¬ IsFiveCluster M F) ∨
      (F.card ≠ 1 ∧ IsSnake M F ∧ ¬ IsFiveCluster M F) ∨
      (F.card ≠ 1 ∧ ¬ IsSnake M F ∧ IsFiveCluster M F) := by
  rcases quotClass_classification hM hF with h1 | hS | hC
  · exact Or.inl ⟨h1, not_isSnake_of_card_eq_one h1, not_isFiveCluster_of_card_eq_one h1⟩
  · refine Or.inr (Or.inl ⟨?_, hS, hS.not_isFiveCluster hM⟩)
    have := (isSnake_iff.mp hS).2.1; omega
  · refine Or.inr (Or.inr ⟨?_, fun hS ↦ hS.not_isFiveCluster hM hC, hC⟩)
    have := (isFiveCluster_iff.mp hC).2.1; omega

/-! ### Partition of equivalence classes and injectivity of snake heads -/

/-- The equivalence classes in `M / ~` of cardinality `1`. -/
def singleClasses {n : ℕ} (M : Finset (Fin n → ℤ)) : Finset (Finset (Fin n → ℤ)) :=
  (quotClasses M).filter fun F ↦ F.card = 1

theorem singleClasses_def {n : ℕ} (M : Finset (Fin n → ℤ)) :
    singleClasses M = (quotClasses M).filter fun F ↦ F.card = 1 := by
  rfl

@[simp]
theorem mem_singleClasses_iff {n : ℕ} {M F : Finset (Fin n → ℤ)} :
    F ∈ singleClasses M ↔ F ∈ quotClasses M ∧ F.card = 1 := by
  simp [singleClasses_def]

/-- The set of single vectors `v ∈ M` having no vector `u ∈ M` with `(u, v) = 3`. -/
def singleVectors {n : ℕ} (M : Finset (Fin n → ℤ)) : Finset (Fin n → ℤ) :=
  M.filter fun v ↦ ¬ ∃ u ∈ M, u ⬝ᵥ v = 3

theorem singleVectors_def {n : ℕ} (M : Finset (Fin n → ℤ)) :
    singleVectors M = M.filter fun v ↦ ¬ ∃ u ∈ M, u ⬝ᵥ v = 3 := by
  rfl

@[simp]
theorem mem_singleVectors_iff {n : ℕ} {M : Finset (Fin n → ℤ)} {v : Fin n → ℤ} :
    v ∈ singleVectors M ↔ v ∈ M ∧ ¬ ∃ u ∈ M, u ⬝ᵥ v = 3 := by
  simp [singleVectors_def]

/-- The equivalence classes in `M / ~` that are snakes. -/
noncomputable def snakeClasses {n : ℕ} (M : Finset (Fin n → ℤ)) :
    Finset (Finset (Fin n → ℤ)) := by
  classical
  exact (quotClasses M).filter (IsSnake M)

theorem snakeClasses_def {n : ℕ} (M : Finset (Fin n → ℤ)) :
    snakeClasses M = @Finset.filter _ (IsSnake M) (Classical.decPred _) (quotClasses M) := by
  rfl

@[simp]
theorem mem_snakeClasses_iff {n : ℕ} {M F : Finset (Fin n → ℤ)} :
    F ∈ snakeClasses M ↔ F ∈ quotClasses M ∧ IsSnake M F := by
  classical
  rw [snakeClasses_def, Finset.mem_filter]

/-- The equivalence classes in `M / ~` that are 5-clusters. -/
noncomputable def fiveClusterClasses {n : ℕ} (M : Finset (Fin n → ℤ)) :
    Finset (Finset (Fin n → ℤ)) := by
  classical
  exact (quotClasses M).filter (IsFiveCluster M)

theorem fiveClusterClasses_def {n : ℕ} (M : Finset (Fin n → ℤ)) :
    fiveClusterClasses M =
      @Finset.filter _ (IsFiveCluster M) (Classical.decPred _) (quotClasses M) := by
  rfl

@[simp]
theorem mem_fiveClusterClasses_iff {n : ℕ} {M F : Finset (Fin n → ℤ)} :
    F ∈ fiveClusterClasses M ↔ F ∈ quotClasses M ∧ IsFiveCluster M F := by
  classical
  rw [fiveClusterClasses_def, Finset.mem_filter]

theorem disjoint_snakeClasses_fiveClusterClasses {n : ℕ} {M : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) : Disjoint (snakeClasses M) (fiveClusterClasses M) :=
  Finset.disjoint_left.mpr fun _ hFS hFC ↦
    (mem_snakeClasses_iff.mp hFS).2.not_isFiveCluster hM (mem_fiveClusterClasses_iff.mp hFC).2

theorem disjoint_snakeClasses_singleClasses {n : ℕ} (M : Finset (Fin n → ℤ)) :
    Disjoint (snakeClasses M) (singleClasses M) :=
  Finset.disjoint_left.mpr fun _ hFS hF1 ↦
    not_isSnake_of_card_eq_one (mem_singleClasses_iff.mp hF1).2 (mem_snakeClasses_iff.mp hFS).2

theorem disjoint_fiveClusterClasses_singleClasses {n : ℕ} (M : Finset (Fin n → ℤ)) :
    Disjoint (fiveClusterClasses M) (singleClasses M) :=
  Finset.disjoint_left.mpr fun _ hFC hF1 ↦
    not_isFiveCluster_of_card_eq_one (mem_singleClasses_iff.mp hF1).2
      (mem_fiveClusterClasses_iff.mp hFC).2

theorem snakeClasses_union_fiveClusterClasses_union_singleClasses {n : ℕ}
    {M : Finset (Fin n → ℤ)} (hM : IsSuitable M) :
    snakeClasses M ∪ fiveClusterClasses M ∪ singleClasses M = quotClasses M := by
  ext F
  simp only [Finset.mem_union, mem_snakeClasses_iff, mem_fiveClusterClasses_iff,
    mem_singleClasses_iff]
  constructor
  · rintro ((⟨hF, _⟩ | ⟨hF, _⟩) | ⟨hF, _⟩) <;> exact hF
  · intro hF
    rcases quotClass_classification hM hF with h1 | hS | hC
    · exact Or.inr ⟨hF, h1⟩
    · exact Or.inl (Or.inl ⟨hF, hS⟩)
    · exact Or.inl (Or.inr ⟨hF, hC⟩)

/-- The singleton equivalence classes of `M` are precisely `{{v} | v ∈ singleVectors M}`. -/
theorem singleClasses_eq_image_singleton {n : ℕ} {M : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) :
    singleClasses M = (singleVectors M).image fun v ↦ ({v} : Finset (Fin n → ℤ)) := by
  ext F
  simp only [mem_singleClasses_iff, Finset.mem_image, mem_singleVectors_iff]
  constructor
  · rintro ⟨hF, hcard⟩
    rcases Finset.card_eq_one.mp hcard with ⟨v, rfl⟩
    have hvM : v ∈ M := quotClasses_subset hF (Finset.mem_singleton_self v)
    refine ⟨v, ⟨hvM, ?_⟩, rfl⟩
    rintro ⟨u, huM, huv⟩
    have hclass : ({v} : Finset (Fin n → ℤ)) = classOf M v :=
      quotClasses_eq_classOf hM hF (Finset.mem_singleton_self v)
    have hu_mem : u ∈ classOf M v := mem_classOf_iff.mpr ⟨huM, by rw [dotProduct_comm]; omega⟩
    rw [← hclass, Finset.mem_singleton] at hu_mem
    subst hu_mem
    have := hM.dotProduct_self hvM; omega
  · rintro ⟨v, ⟨hvM, hno⟩, rfl⟩
    have hclass : classOf M v = {v} := by
      ext w; simp only [mem_classOf_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hwM, hvw⟩
        by_contra hne
        have hdot := hM.dotProduct_eq_three_of_pos hvM hwM (Ne.symm hne) (by omega)
        exact hno ⟨w, hwM, by rw [dotProduct_comm]; exact hdot⟩
      · rintro rfl; exact ⟨hvM, by rw [hM.dotProduct_self hvM]; omega⟩
    exact ⟨hclass ▸ classOf_mem_quotClasses hvM, Finset.card_singleton v⟩

/-- The number of singleton equivalence classes equals the number of single vectors. -/
theorem card_singleClasses_eq_card_singleVectors {n : ℕ} {M : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) : (singleClasses M).card = (singleVectors M).card := by
  rw [singleClasses_eq_image_singleton hM,
    Finset.card_image_of_injective _ Finset.singleton_injective]

/-- The total number of equivalence classes in `M / ~` splits as `k + l + m`. -/
theorem card_quotClasses_eq_split {n : ℕ} {M : Finset (Fin n → ℤ)} (hM : IsSuitable M) :
    (quotClasses M).card =
      (snakeClasses M).card + (fiveClusterClasses M).card + (singleVectors M).card := by
  have hd2 : Disjoint (snakeClasses M ∪ fiveClusterClasses M) (singleClasses M) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_snakeClasses_singleClasses M, disjoint_fiveClusterClasses_singleClasses M⟩
  rw [← snakeClasses_union_fiveClusterClasses_union_singleClasses hM,
    Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint (disjoint_snakeClasses_fiveClusterClasses hM),
    card_singleClasses_eq_card_singleVectors hM]

/-- Any sum over `quotClasses M` decomposes into sums over snakes, 5-clusters, and single
vectors. -/
theorem sum_quotClasses_eq_split {n : ℕ} {M : Finset (Fin n → ℤ)} (hM : IsSuitable M)
    {α : Type*} [AddCommMonoid α] (φ : Finset (Fin n → ℤ) → α) :
    ∑ F ∈ quotClasses M, φ F =
      (∑ S ∈ snakeClasses M, φ S) + (∑ C ∈ fiveClusterClasses M, φ C) +
        ∑ v ∈ singleVectors M, φ {v} := by
  have hd2 : Disjoint (snakeClasses M ∪ fiveClusterClasses M) (singleClasses M) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_snakeClasses_singleClasses M, disjoint_fiveClusterClasses_singleClasses M⟩
  rw [← snakeClasses_union_fiveClusterClasses_union_singleClasses hM,
    Finset.sum_union hd2, Finset.sum_union (disjoint_snakeClasses_fiveClusterClasses hM),
    singleClasses_eq_image_singleton hM,
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]

/-- Distinct snake equivalence classes in `M / ~` have distinct snake heads. -/
theorem IsSuitable.eq_of_snakeHead_eq {n : ℕ} {M S₁ S₂ : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hS₁ : S₁ ∈ snakeClasses M) (hS₂ : S₂ ∈ snakeClasses M)
    (hh : snakeHead S₁ = snakeHead S₂) : S₁ = S₂ := by
  rw [mem_snakeClasses_iff] at hS₁ hS₂
  rcases quotClasses_nonempty hM hS₁.1 with ⟨v₁, hv₁⟩
  rcases quotClasses_nonempty hM hS₂.1 with ⟨v₂, hv₂⟩
  obtain ⟨a₁, ha₁P, ha₁h, ha₁nh, hv₁_eq⟩ := hS₁.2.mem_eq_head_add hM hv₁
  obtain ⟨a₂, ha₂P, ha₂h, ha₂nh, hv₂_eq⟩ := hS₂.2.mem_eq_head_add hM hv₂
  have hha : ∀ {S : Finset (Fin n → ℤ)} (hS : IsSnake M S) {a : Fin n → ℤ},
      a ∈ positions n → a ∉ posSet (snakeHead S) → -a ∉ posSet (snakeHead S) →
      snakeHead S ⬝ᵥ a = 0 := fun {S} hS {a} haP hah hanh ↦ by
    have hadd := (add_pos_of_isTernarySeq (snakeHead_spec hS).1 haP hah hanh).2.1
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm a (snakeHead S),
      dotProduct_self_of_mem_positions haP, (snakeHead_spec hS).2.1] at hadd
    omega
  have hha₁ := hha hS₁.2 ha₁P ha₁h ha₁nh
  have hha₂ : snakeHead S₁ ⬝ᵥ a₂ = 0 := hh ▸ hha hS₂.2 ha₂P ha₂h ha₂nh
  have hbd :=
    (abs_dotProduct_le_one_of_mem_positions (isTernarySeq_of_mem_positions ha₁P) ha₂P).1
  have hv₁₂_pos : 1 ≤ v₁ ⬝ᵥ v₂ := by
    rw [hv₁_eq, hv₂_eq, ← hh, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm a₁ (snakeHead S₁), (snakeHead_spec hS₁.2).2.1, hha₁, hha₂]
    omega
  by_contra hne
  have hle := quotClasses_dot_le_zero_of_ne hM hS₁.1 hS₂.1 hne hv₁ hv₂
  omega

/-! ### Position counts of equivalence classes (Claim `cla23`) -/

/-- The position set `p(S)` of a snake `S` is the disjoint union of `p(snakeHead S)` and the
unique extra positions `{v - snakeHead S | v ∈ S}`. -/
theorem IsSnake.familyPosSet_eq {n : ℕ} {M S : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hS : IsSnake M S) :
    familyPosSet S = posSet (snakeHead S) ∪ S.image fun v ↦ v - snakeHead S := by
  ext a
  simp only [mem_familyPosSet_iff, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, hav⟩
    rw [(posSet_snake_mem hM hS hv).2.2, Finset.mem_insert] at hav
    rcases hav with rfl | hmem
    · exact Or.inr ⟨v, hv, rfl⟩
    · exact Or.inl hmem
  · rintro (hah | ⟨v, hv, rfl⟩)
    · obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.mp (by have := (isSnake_iff.mp hS).2.1; omega)
      have hs := snakeHead_spec hS
      exact ⟨v, hv, hS.posSet_head_subset hM hs.1 hs.2.1 hs.2.2 hv hah⟩
    · exact ⟨v, hv, (posSet_snake_mem hM hS hv).2.2 ▸ Finset.mem_insert_self _ _⟩

/-- Every singleton equivalence class `F ∈ M / ~` satisfies `|p(F)| = |F| + 3`. -/
theorem card_familyPosSet_of_card_eq_one {n : ℕ} {M F : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hF : F ∈ quotClasses M) (hcard : F.card = 1) :
    (familyPosSet F).card = F.card + 3 := by
  rcases Finset.card_eq_one.mp hcard with ⟨v, rfl⟩
  rw [show familyPosSet ({v} : Finset (Fin n → ℤ)) = posSet v by ext; simp, hcard,
    hM.card_posSet (quotClasses_subset hF (Finset.mem_singleton_self v))]

/-- Every snake `F` in a suitable family `M` satisfies `|p(F)| = |F| + 3`. -/
theorem card_familyPosSet_of_isSnake {n : ℕ} {M F : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hS : IsSnake M F) :
    (familyPosSet F).card = F.card + 3 := by
  have hdisj : Disjoint (posSet (snakeHead F)) (F.image fun v ↦ v - snakeHead F) :=
    Finset.disjoint_left.mpr fun _ hah himg ↦ by
      rcases Finset.mem_image.mp himg with ⟨v, hv, rfl⟩
      exact (posSet_snake_mem hM hS hv).2.1 hah
  rw [hS.familyPosSet_eq hM, Finset.card_union_of_disjoint hdisj, hS.card_posSet_snakeHead,
    Finset.card_image_of_injective F (fun _ _ h ↦ sub_left_inj.mp h)]
  omega

/-- Every 5-cluster `F` in a suitable family `M` satisfies `|F| ≤ |p(F)|` and `|p(F)| = 5`. -/
theorem card_familyPosSet_of_isFiveCluster {n : ℕ} {M F : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hC : IsFiveCluster M F) :
    F.card ≤ (familyPosSet F).card ∧ (familyPosSet F).card = 5 := by
  rcases (isFiveCluster_iff.mp hC).2.2 with ⟨h, hh, hh5, hvh⟩
  have hc5 : (familyPosSet F).card = 5 := by
    rw [hC.familyPosSet_eq hM hh hh5 hvh]
    have := card_posSet_int_of_isTernarySeq hh; omega
  exact ⟨hc5 ▸ hC.card_le_five hM, hc5⟩

/-- Every equivalence class `F ∈ M / ~` of a suitable family `M` satisfies `|F| ≤ |p(F)|`. -/
theorem card_le_card_familyPosSet {n : ℕ} {M F : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hF : F ∈ quotClasses M) :
    F.card ≤ (familyPosSet F).card := by
  rcases quotClass_classification hM hF with h1 | hS | hC
  · rw [card_familyPosSet_of_card_eq_one hM hF h1]; omega
  · rw [card_familyPosSet_of_isSnake hM hS]; omega
  · exact (card_familyPosSet_of_isFiveCluster hM hC).1

end Papers.arxiv_2606_12178
