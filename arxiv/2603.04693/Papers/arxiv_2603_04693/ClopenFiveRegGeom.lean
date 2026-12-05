module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.ClopenGamma

import Mathlib.Tactic.Linarith

/-!
# Three-Dimensional Troublesome Points and Local Structure

This module formalizes the orthant-cell characterization of `partitionNum` in $\mathbb{Z}^3$ and
the local geometric analysis of troublesome points (points of partition number $6$) in the
three-dimensional recursive-division partition `divPartition D` from Section 7 of Su Gao and Steve
Jackson, *On regulated partitions* (`arXiv:2603.04693v1`). All results hold under standard Lean
axioms.

## Main declarations

- Orthant-cell counting for integer rectangular partitions in $\mathbb{Z}^3$:
  `Papers.arxiv_2603_04693.realCorner`,
  `Papers.arxiv_2603_04693.cornerCell`,
  `Papers.arxiv_2603_04693.cellOf`,
  `Papers.arxiv_2603_04693.mem_boxIcc_intRectCube_iff_exists_cellOf`,
  `Papers.arxiv_2603_04693.partitionNum_eq_card_image_cellOf`,
  `Papers.arxiv_2603_04693.exists_realCorner_of_four_lt_partitionNum`.
- Troublesome-point characterization and separation for `divPartition D`:
  `Papers.arxiv_2603_04693.IsTroublesome`,
  `Papers.arxiv_2603_04693.otherHoriz`,
  `Papers.arxiv_2603_04693.TroublesomeGeom`,
  `Papers.arxiv_2603_04693.divPartition_troublesome_existsUnique_geom`,
  `Papers.arxiv_2603_04693.divPartition_troublesome_edge_dist`,
  `Papers.arxiv_2603_04693.divPartition_troublesome_same_edge_sep`.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`),
  Section 7: troublesome-point characterization and edge separation for the
  $3$-dimensional partition of Section 6.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set
open Combinatorics.Grid (GenIntRect)
open Descriptive (intVecSupNorm intVecSupDist)

/-! ### 1. Orthant-Cell Counting for $\mathbb{Z}^3$ Rectangular Partitions -/

section OrthantCells

/-- The real half-integer grid corner `(v 0 - 1/2, v 1 - 1/2, v 2 - 1/2)` indexed by
`v : Fin 3 → ℤ`. -/
noncomputable def realCorner (v : Fin 3 → ℤ) : Fin 3 → ℝ := fun c ↦ (v c : ℝ) - 1 / 2

lemma realCorner_def (v : Fin 3 → ℤ) : realCorner v = fun c ↦ (v c : ℝ) - 1 / 2 := by rfl

@[simp] lemma realCorner_apply (v : Fin 3 → ℤ) (c : Fin 3) :
    realCorner v c = (v c : ℝ) - 1 / 2 := by rfl

/-- The integer cell immediately adjacent to `realCorner v` in orthant `σ : Fin 3 → Bool`. -/
def cornerCell (v : Fin 3 → ℤ) (σ : Fin 3 → Bool) : Fin 3 → ℤ :=
  fun c ↦ if σ c then v c else v c - 1

lemma cornerCell_def (v : Fin 3 → ℤ) (σ : Fin 3 → Bool) :
    cornerCell v σ = fun c ↦ if σ c then v c else v c - 1 := by rfl

@[simp] lemma cornerCell_apply (v : Fin 3 → ℤ) (σ : Fin 3 → Bool) (c : Fin 3) :
    cornerCell v σ c = if σ c then v c else v c - 1 := by rfl

/-- Orthant cell map for an arbitrary point `y : Fin 3 → ℝ`: on coordinates equal to a half-integer
`k - 1/2`, `σ c` selects `k` or `k - 1`; on all other coordinates it returns `⌊y c + 1/2⌋`. -/
noncomputable def cellOf (y : Fin 3 → ℝ) (σ : Fin 3 → Bool) : Fin 3 → ℤ := fun c ↦
  let k : ℤ := ⌊y c + 1 / 2⌋; if y c = (k : ℝ) - 1 / 2 then (if σ c then k else k - 1) else k

lemma cellOf_def (y : Fin 3 → ℝ) (σ : Fin 3 → Bool) :
    cellOf y σ = fun c ↦
      let k : ℤ := ⌊y c + 1 / 2⌋
      if y c = (k : ℝ) - 1 / 2 then (if σ c then k else k - 1) else k := by rfl

@[simp] lemma cellOf_apply (y : Fin 3 → ℝ) (σ : Fin 3 → Bool) (c : Fin 3) :
    cellOf y σ c =
      let k : ℤ := ⌊y c + 1 / 2⌋
      if y c = (k : ℝ) - 1 / 2 then (if σ c then k else k - 1) else k := by rfl

lemma floor_realCorner_add_half (v : Fin 3 → ℤ) (c : Fin 3) : ⌊realCorner v c + 1 / 2⌋ = v c := by
  simp [realCorner_apply]

@[simp] lemma cellOf_realCorner (v : Fin 3 → ℤ) (σ : Fin 3 → Bool) :
    cellOf (realCorner v) σ = cornerCell v σ :=
  funext fun c ↦ by simp [cellOf_apply, cornerCell_apply, realCorner_apply]

/-- Membership of `y` in `Box.Icc (intRectCube R)` is equivalent to some orthant cell `cellOf y σ`
lying in `R.toSet`. -/
theorem mem_boxIcc_intRectCube_iff_exists_cellOf {R : GenIntRect 3} {y : Fin 3 → ℝ} :
    y ∈ Box.Icc (intRectCube R) ↔ ∃ σ : Fin 3 → Bool, cellOf y σ ∈ R.toSet := by
  constructor
  · intro hy
    have hcoord : ∀ c : Fin 3, ∃ b : Bool,
        R.lower c ≤ (let k := ⌊y c + 1 / 2⌋;
          if y c = (k : ℝ) - 1 / 2 then (if b then k else k - 1) else k) ∧
        (let k := ⌊y c + 1 / 2⌋;
          if y c = (k : ℝ) - 1 / 2 then (if b then k else k - 1) else k) ≤ R.upper c := by
      intro c; have hyc := mem_boxIcc_iff.mp hy c
      simp only [intRectCube_lower, intRectCube_upper] at hyc
      set k : ℤ := ⌊y c + 1 / 2⌋
      have hfl1 : (k : ℝ) ≤ y c + 1 / 2 := Int.floor_le _
      have hfl2 : y c + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
      by_cases heq : y c = (k : ℝ) - 1 / 2
      · have h1 : R.lower c ≤ k := by exact_mod_cast (show (R.lower c : ℝ) ≤ (k : ℝ) by linarith)
        have h2 : k ≤ R.upper c + 1 := by
          exact_mod_cast (show (k : ℝ) ≤ (R.upper c : ℝ) + 1 by linarith)
        by_cases hku : k ≤ R.upper c
        · exact ⟨true, by simp [heq, h1, hku]⟩
        · have := R.le c; exact ⟨false, by simp [heq]; omega⟩
      · have h1 : R.lower c < k + 1 := by
          exact_mod_cast (show (R.lower c : ℝ) < (k : ℝ) + 1 by linarith)
        have hlt : (k : ℝ) < y c + 1 / 2 := lt_of_le_of_ne hfl1 fun h ↦ heq (by linarith)
        have h2 : k < R.upper c + 1 := by
          exact_mod_cast (show (k : ℝ) < (R.upper c : ℝ) + 1 by linarith)
        exact ⟨true, by simp; omega⟩
    choose σ hσ using hcoord; exact ⟨σ, fun c ↦ hσ c⟩
  · rintro ⟨σ, hσ⟩; refine mem_boxIcc_iff.mpr fun c ↦ ?_
    simp only [intRectCube_lower, intRectCube_upper]
    have hc := hσ c; simp only [cellOf_apply] at hc
    set k : ℤ := ⌊y c + 1 / 2⌋
    have hfl1 : (k : ℝ) ≤ y c + 1 / 2 := Int.floor_le _
    have hfl2 : y c + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    split_ifs at hc with heq hσc
    · have : (R.lower c : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hc.1
      have : (k : ℝ) ≤ (R.upper c : ℝ) := Int.cast_le.mpr hc.2; constructor <;> linarith
    · have : (R.lower c : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast hc.1
      have : (k : ℝ) - 1 ≤ (R.upper c : ℝ) := by exact_mod_cast hc.2
      constructor <;> linarith
    · have : (R.lower c : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hc.1
      have : (k : ℝ) ≤ (R.upper c : ℝ) := Int.cast_le.mpr hc.2; constructor <;> linarith

/-- Membership of `realCorner v` in `Box.Icc (intRectCube R)` coordinatewise. -/
lemma mem_boxIcc_intRectCube_realCorner_iff {R : GenIntRect 3} {v : Fin 3 → ℤ} :
    realCorner v ∈ Box.Icc (intRectCube R) ↔
      ∀ c : Fin 3, R.lower c ≤ v c ∧ v c ≤ R.upper c + 1 := by
  simp only [mem_boxIcc_iff, intRectCube_lower, intRectCube_upper, realCorner_apply]
  refine forall_congr' fun c ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · exact_mod_cast (show (R.lower c : ℝ) ≤ (v c : ℝ) by linarith)
  · exact_mod_cast (show (v c : ℝ) ≤ (R.upper c : ℝ) + 1 by linarith)
  · linarith [Int.cast_le (R := ℝ).mpr h1]
  · have : (v c : ℝ) ≤ (R.upper c : ℝ) + 1 := by exact_mod_cast h2
    linarith

/-- For any integer rectangular partition `P` of $\mathbb{Z}^3$ with piece selector `piece`,
`partitionNum (inducedRealPartition P) y` equals the number of distinct pieces visited by the
$8$ orthant cells `cellOf y σ`. -/
theorem partitionNum_eq_card_image_cellOf {P : Set (GenIntRect 3)} (hP : IsIntRectPartition P)
    (piece : (Fin 3 → ℤ) → GenIntRect 3)
    (hpiece : ∀ w : Fin 3 → ℤ, piece w ∈ P ∧ w ∈ (piece w).toSet) (y : Fin 3 → ℝ) :
    partitionNum (inducedRealPartition P) y =
      (by classical exact (Finset.univ.image fun σ : Fin 3 → Bool ↦ piece (cellOf y σ)).card) := by
  classical
  rw [isIntRectPartition_def] at hP
  have huniq : ∀ {R : GenIntRect 3} {w : Fin 3 → ℤ}, R ∈ P → w ∈ R.toSet → R = piece w := by
    intro R w hRP hwR; by_contra hne
    exact Set.disjoint_left.mp (hP.2 hRP (hpiece w).1 hne) hwR (hpiece w).2
  set S : Finset (GenIntRect 3) := Finset.univ.image fun σ : Fin 3 → Bool ↦ piece (cellOf y σ)
  have hset : containingBoxes (inducedRealPartition P) y =
      (S.image intRectCube : Set (Box (Fin 3))) := by
    ext B; simp only [mem_containingBoxes_iff, inducedRealPartition_def, Set.mem_image,
      Finset.coe_image, Finset.mem_coe, S, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨R, hRP, hB⟩, hyR⟩ ↦ by
        obtain ⟨σ, hσ⟩ := mem_boxIcc_intRectCube_iff_exists_cellOf.mp (hB ▸ hyR)
        exact ⟨R, ⟨σ, (huniq hRP hσ).symm⟩, hB⟩,
      fun ⟨R, ⟨σ, hR⟩, hB⟩ ↦ ⟨⟨piece (cellOf y σ), (hpiece _).1, hR ▸ hB⟩,
        hB ▸ hR ▸ mem_boxIcc_intRectCube_iff_exists_cellOf.mpr ⟨σ, (hpiece _).2⟩⟩⟩
  rw [partitionNum_def, hset, Set.ncard_coe_finset,
    Finset.card_image_of_injective S intRectCube_injective]

/-- If `f : (Fin 3 → Bool) → α` is independent of some coordinate `c : Fin 3`, its image has
cardinality at most `4`. -/
lemma card_image_fin3_bool_le_four_of_indep {α : Type*} [DecidableEq α]
    (f : (Fin 3 → Bool) → α) (c : Fin 3)
    (hind : ∀ σ : Fin 3 → Bool, f (Function.update σ c true) = f (Function.update σ c false)) :
    (Finset.univ.image f).card ≤ 4 := by
  set T : Finset (Fin 3 → Bool) := Finset.univ.filter fun σ ↦ σ c = false
  have hsub : Finset.univ.image f ⊆ T.image f := fun a ha ↦ by
    rcases Finset.mem_image.mp ha with ⟨σ, _, rfl⟩
    refine Finset.mem_image.mpr ⟨Function.update σ c false,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
    cases hσ : σ c
    · rw [← hσ, Function.update_eq_self]
    · rw [← hind σ, ← hσ, Function.update_eq_self]
  have hTcard : T.card = 4 := by fin_cases c <;> decide
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hTcard.le)

/-- If `partitionNum (inducedRealPartition P) y > 4`, then `y = realCorner v` for a unique
`v : Fin 3 → ℤ`. -/
theorem exists_realCorner_of_four_lt_partitionNum {P : Set (GenIntRect 3)}
    (hP : IsIntRectPartition P) {y : Fin 3 → ℝ}
    (hgt : 4 < partitionNum (inducedRealPartition P) y) :
    ∃ v : Fin 3 → ℤ, y = realCorner v := by
  classical
  choose piece hpiece using (isIntRectPartition_def P ▸ hP).1
  rw [partitionNum_eq_card_image_cellOf hP piece hpiece y] at hgt
  refine ⟨fun c ↦ ⌊y c + 1 / 2⌋, funext fun c ↦ ?_⟩
  by_contra hne
  have hind : ∀ σ : Fin 3 → Bool, piece (cellOf y (Function.update σ c true)) =
      piece (cellOf y (Function.update σ c false)) := fun σ ↦ congr_arg piece <| funext fun d ↦ by
    by_cases hdc : d = c
    · subst hdc; simp [cellOf_apply, realCorner_apply] at hne ⊢; simp [hne]
    · simp [cellOf_apply, Function.update_of_ne hdc]
  have := card_image_fin3_bool_le_four_of_indep (fun σ ↦ piece (cellOf y σ)) c hind; omega

end OrthantCells

/-! ### 2. Troublesome Points of `divPartition D` in Dimension $3$ -/

section TroublesomePoints

/-- A grid corner `v : Fin 3 → ℤ` is *troublesome* for an integer rectangular partition `P` of
$\mathbb{Z}^3$ if more than $5$ rectangles of `inducedRealPartition P` contain `realCorner v`. -/
def IsTroublesome (P : Set (GenIntRect 3)) (v : Fin 3 → ℤ) : Prop :=
  5 < partitionNum (inducedRealPartition P) (realCorner v)

lemma isTroublesome_def (P : Set (GenIntRect 3)) (v : Fin 3 → ℤ) :
    IsTroublesome P v = (5 < partitionNum (inducedRealPartition P) (realCorner v)) := by
  rfl

/-- The other horizontal coordinate in `{0, 1}` when `c₁ ∈ {0, 1}`. -/
def otherHoriz (c₁ : Fin 3) : Fin 3 :=
  if c₁ = 0 then 1 else 0

lemma otherHoriz_def (c₁ : Fin 3) : otherHoriz c₁ = if c₁ = 0 then 1 else 0 := by rfl

@[simp] lemma otherHoriz_zero : otherHoriz 0 = 1 := by decide
@[simp] lemma otherHoriz_one : otherHoriz 1 = 0 := by decide

/-- Exact local geometry of a troublesome point `v` with horizontal straddling coordinate `c₁ ≠ 2`,
horizontal separating coordinate `c₂ = otherHoriz c₁`, and straddling side `s₂ : Bool`:
- on side `s₂` of `c₂`, the $4$ orthant cells collapse along `c₁` into $2$ distinct boxes (indexed
  by `σ 2`), each strictly straddling `v c₁` and meeting `v` along `c₂` and `2`;
- on side `!s₂` of `c₂`, all $4$ orthant cells belong to $4$ pairwise distinct boxes (also distinct
  from the $2$ boxes on side `s₂`). -/
def TroublesomeGeom (P : Set (GenIntRect 3)) (v : Fin 3 → ℤ) (c₁ : Fin 3) (s₂ : Bool) : Prop :=
  c₁ ≠ 2 ∧
  ∃ piece : (Fin 3 → ℤ) → GenIntRect 3,
    (∀ w : Fin 3 → ℤ, piece w ∈ P ∧ w ∈ (piece w).toSet) ∧
    (∀ σ : Fin 3 → Bool, σ (otherHoriz c₁) = s₂ →
      piece (cornerCell v (Function.update σ c₁ true)) =
        piece (cornerCell v (Function.update σ c₁ false))) ∧
    (∀ σ₁ σ₂ : Fin 3 → Bool,
      piece (cornerCell v σ₁) = piece (cornerCell v σ₂) ↔
        σ₁ (otherHoriz c₁) = σ₂ (otherHoriz c₁) ∧ σ₁ 2 = σ₂ 2 ∧
        (σ₁ (otherHoriz c₁) = !s₂ → σ₁ c₁ = σ₂ c₁))

lemma troublesomeGeom_def (P : Set (GenIntRect 3)) (v : Fin 3 → ℤ) (c₁ : Fin 3) (s₂ : Bool) :
    TroublesomeGeom P v c₁ s₂ =
      (c₁ ≠ 2 ∧
      ∃ piece : (Fin 3 → ℤ) → GenIntRect 3,
        (∀ w : Fin 3 → ℤ, piece w ∈ P ∧ w ∈ (piece w).toSet) ∧
        (∀ σ : Fin 3 → Bool, σ (otherHoriz c₁) = s₂ →
          piece (cornerCell v (Function.update σ c₁ true)) =
            piece (cornerCell v (Function.update σ c₁ false))) ∧
        (∀ σ₁ σ₂ : Fin 3 → Bool,
          piece (cornerCell v σ₁) = piece (cornerCell v σ₂) ↔
            σ₁ (otherHoriz c₁) = σ₂ (otherHoriz c₁) ∧ σ₁ 2 = σ₂ 2 ∧
            (σ₁ (otherHoriz c₁) = !s₂ → σ₁ c₁ = σ₂ c₁))) := by
  rfl

private lemma orthant_card_eq_six_structure {P : Set (GenIntRect 3)} (hP : IsIntRectPartition P)
    (piece : (Fin 3 → ℤ) → GenIntRect 3)
    (hpiece : ∀ w : Fin 3 → ℤ, piece w ∈ P ∧ w ∈ (piece w).toSet)
    {v : Fin 3 → ℤ} {c₁ c₂ c₃ : Fin 3} (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hgt : 5 < partitionNum (inducedRealPartition P) (realCorner v))
    (hnc : ¬ IsCrossingAt (inducedRealPartition P) (realCorner v) c₁ c₂) :
    ∃ s₂ : Bool, ∀ σ₁ σ₂ : Fin 3 → Bool, piece (cornerCell v σ₁) = piece (cornerCell v σ₂) ↔
      σ₁ c₂ = σ₂ c₂ ∧ σ₁ c₃ = σ₂ c₃ ∧ (σ₁ c₂ = !s₂ → σ₁ c₁ = σ₂ c₁) := by
  classical
  have hPdisj : P.PairwiseDisjoint GenIntRect.toSet := (isIntRectPartition_def P ▸ hP).2
  have hcard : (Finset.univ.image fun σ : Fin 3 → Bool ↦ piece (cornerCell v σ)).card > 5 := by
    have h := partitionNum_eq_card_image_cellOf hP piece hpiece (realCorner v)
    simp only [cellOf_realCorner] at h; omega
  have hside : ∃ s₂ : Bool, ∀ σ : Fin 3 → Bool, σ c₂ = s₂ →
      piece (cornerCell v (Function.update σ c₁ true)) =
        piece (cornerCell v (Function.update σ c₁ false)) := by
    rw [isCrossingAt_def] at hnc
    have hneg_imp : ∀ b : Bool,
        (∃ Q ∈ inducedRealPartition P, realCorner v ∈ Box.Icc Q ∧
          boundaryIncidence Q (realCorner v) c₁ ≠ 0 ∧
          (if b then realCorner v c₂ < Q.upper c₂ else Q.lower c₂ < realCorner v c₂)) ∨
        (∀ σ : Fin 3 → Bool, σ c₂ = b →
          boundaryIncidence (intRectCube (piece (cornerCell v σ))) (realCorner v) c₁ = 0) := by
      intro b; by_cases h : ∀ σ : Fin 3 → Bool, σ c₂ = b →
          boundaryIncidence (intRectCube (piece (cornerCell v σ))) (realCorner v) c₁ = 0
      · exact Or.inr h
      · left; push Not at h; obtain ⟨σ, hσb, hbi⟩ := h
        refine ⟨intRectCube (piece (cornerCell v σ)),
          (inducedRealPartition_def P).symm ▸ ⟨_, (hpiece _).1, rfl⟩,
          mem_boxIcc_intRectCube_iff_exists_cellOf.mpr
            ⟨σ, by rw [cellOf_realCorner]; exact (hpiece _).2⟩, hbi, ?_⟩
        have hc2 := (hpiece (cornerCell v σ)).2 c₂; simp only [cornerCell_apply, hσb] at hc2
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, intRectCube_lower,
          intRectCube_upper, realCorner_apply] at hc2 ⊢
        · have : ((piece (cornerCell v σ)).lower c₂ : ℝ) ≤ (v c₂ : ℝ) - 1 := by exact_mod_cast hc2.1
          linarith
        · linarith [Int.cast_le (R := ℝ).mpr hc2.2]
    obtain ⟨s₂, hs₂⟩ : ∃ s₂ : Bool, ∀ σ : Fin 3 → Bool, σ c₂ = s₂ →
        boundaryIncidence (intRectCube (piece (cornerCell v σ))) (realCorner v) c₁ = 0 := by
      rcases hneg_imp false with hf | hf
      · rcases hneg_imp true with ht | ht
        · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at hf; simp only [↓reduceIte] at ht
          exact hnc ⟨hf, ht⟩
        · exact ⟨true, ht⟩
      · exact ⟨false, hf⟩
    refine ⟨s₂, fun σ hσ ↦ ?_⟩
    set σt := Function.update σ c₁ true; set σf := Function.update σ c₁ false
    have hbi := boundaryIncidence_eq_zero_iff.mp
      (hs₂ σt (by simp [σt, Function.update_of_ne h12.symm, hσ]))
    have hmem_t := (hpiece (cornerCell v σt)).2
    have hmem_f : cornerCell v σf ∈ (piece (cornerCell v σt)).toSet := fun c ↦ by
      by_cases hcc : c = c₁
      · subst hcc
        have hlo_ne : (piece (cornerCell v σt)).lower c ≠ v c := fun e ↦
          hbi.1 (by simp [realCorner_apply, intRectCube_lower, e])
        have ht' : (piece (cornerCell v σt)).lower c ≤ v c ∧
            v c ≤ (piece (cornerCell v σt)).upper c := by
          simpa [cornerCell_apply, σt] using hmem_t c
        simp only [cornerCell_apply, σf, Function.update_self, Bool.false_eq_true, ↓reduceIte]
        omega
      · rw [show cornerCell v σf c = cornerCell v σt c by
          simp [cornerCell_apply, σt, σf, Function.update_of_ne hcc]]; exact hmem_t c
    by_contra hne
    exact Set.disjoint_left.mp (hPdisj (hpiece _).1 (hpiece _).1 hne) hmem_f (hpiece _).2
  obtain ⟨s₂, hs₂⟩ := hside
  let T : Finset (Fin 3 → Bool) := Finset.univ.filter fun σ ↦ σ c₂ = !s₂ ∨ σ c₁ = false
  have hTcard : T.card = 6 := by
    fin_cases c₁ <;> fin_cases c₂ <;> cases s₂ <;> first | exact absurd rfl h12 | decide
  let proj : (Fin 3 → Bool) → (Fin 3 → Bool) := fun σ ↦
    if σ c₂ = s₂ then Function.update σ c₁ false else σ
  have hproj_mem : ∀ σ : Fin 3 → Bool, proj σ ∈ T := fun σ ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by dsimp only [proj]; split_ifs with h
                           · exact Or.inr (by simp)
                           · left; cases s₂ <;> cases h2 : σ c₂ <;> simp_all⟩
  have hproj_eq : ∀ σ : Fin 3 → Bool, piece (cornerCell v (proj σ)) = piece (cornerCell v σ) := by
    intro σ; dsimp only [proj]; split_ifs with h
    · cases h1 : σ c₁
      · rw [← h1, Function.update_eq_self]
      · rw [← hs₂ σ h, ← h1, Function.update_eq_self]
    · rfl
  have himg : (Finset.univ.image fun σ ↦ piece (cornerCell v σ)) =
      T.image (fun σ ↦ piece (cornerCell v σ)) := by
    ext R; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨proj σ, hproj_mem σ, (hproj_eq σ).trans hσ⟩, fun ⟨σ, _, hσ⟩ ↦ ⟨σ, hσ⟩⟩
  rw [himg] at hcard
  have hinj : Set.InjOn (fun σ ↦ piece (cornerCell v σ)) (T : Set (Fin 3 → Bool)) :=
    Finset.injOn_of_card_image_eq (le_antisymm Finset.card_image_le (by omega))
  have hall3 : ∀ c : Fin 3, c = c₁ ∨ c = c₂ ∨ c = c₃ := fun c ↦ by
    fin_cases c₁ <;> fin_cases c₂ <;> fin_cases c₃ <;> fin_cases c <;> simp_all
  refine ⟨s₂, fun σ₁ σ₂ ↦ ?_⟩
  rw [← hproj_eq σ₁, ← hproj_eq σ₂, hinj.eq_iff (hproj_mem σ₁) (hproj_mem σ₂)]
  constructor
  · intro heq
    have h2 : σ₁ c₂ = σ₂ c₂ := by
      have := congr_fun heq c₂; dsimp only [proj] at this
      split_ifs at this with h1 h2 <;> simp_all [Function.update_of_ne h12.symm]
    have h3 : σ₁ c₃ = σ₂ c₃ := by
      have := congr_fun heq c₃; dsimp only [proj] at this
      split_ifs at this with h1 h2 <;> simpa [Function.update_of_ne h13.symm] using this
    refine ⟨h2, h3, fun hne ↦ ?_⟩
    have hnot1 : σ₁ c₂ ≠ s₂ := by rw [hne]; cases s₂ <;> decide
    simpa [proj, hnot1, h2 ▸ hnot1] using congr_fun heq c₁
  · rintro ⟨h2, h3, h1⟩; funext c; rcases hall3 c with rfl | rfl | rfl
    · dsimp only [proj]; rw [h2]; split_ifs with hs
      · simp
      · exact h1 (by cases s₂ <;> cases h2' : σ₁ c₂ <;> simp_all)
    · dsimp only [proj]; rw [h2]; split_ifs with hs <;> simp [Function.update_of_ne h12.symm, h2]
    · dsimp only [proj]; rw [h2]; split_ifs with hs <;> simp [Function.update_of_ne h13.symm, h3]

private lemma face_at_realCorner_of_ne_flip {P : Set (GenIntRect 3)} (hP : IsIntRectPartition P)
    (piece : (Fin 3 → ℤ) → GenIntRect 3)
    (hpiece : ∀ w : Fin 3 → ℤ, piece w ∈ P ∧ w ∈ (piece w).toSet)
    {v : Fin 3 → ℤ} (σ : Fin 3 → Bool) (d : Fin 3)
    (hne : piece (cornerCell v σ) ≠ piece (cornerCell v (Function.update σ d !(σ d)))) :
    boundaryIncidence (intRectCube (piece (cornerCell v σ))) (realCorner v) d ≠ 0 ∧
      (if σ d then (intRectCube (piece (cornerCell v σ))).lower d = realCorner v d
        else (intRectCube (piece (cornerCell v σ))).upper d = realCorner v d) := by
  have hPdisj : P.PairwiseDisjoint GenIntRect.toSet := (isIntRectPartition_def P ▸ hP).2
  have hbi : boundaryIncidence (intRectCube (piece (cornerCell v σ))) (realCorner v) d ≠ 0 := by
    intro h0; have hbi0 := boundaryIncidence_eq_zero_iff.mp h0
    simp only [realCorner_apply, intRectCube_lower, intRectCube_upper] at hbi0
    have hlo_ne : (piece (cornerCell v σ)).lower d ≠ v d := fun e ↦ hbi0.1 (by simp [e])
    have hhi_ne : (piece (cornerCell v σ)).upper d + 1 ≠ v d := fun e ↦ hbi0.2 (by
      have : (v d : ℝ) = ((piece (cornerCell v σ)).upper d : ℝ) + 1 := by exact_mod_cast e.symm
      linarith)
    have hmem : cornerCell v (Function.update σ d !(σ d)) ∈ (piece (cornerCell v σ)).toSet := by
      intro c; by_cases hcd : c = d
      · subst hcd; have hc := (hpiece (cornerCell v σ)).2 c
        simp only [cornerCell_apply, Function.update_self] at hc ⊢
        cases hσ : σ c <;> simp only [hσ, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] at hc ⊢ <;> omega
      · rw [show cornerCell v (Function.update σ d !(σ d)) c = cornerCell v σ c by
          simp [cornerCell_apply, Function.update_of_ne hcd]]; exact (hpiece (cornerCell v σ)).2 c
    exact Set.disjoint_left.mp (hPdisj (hpiece _).1 (hpiece _).1 hne) hmem (hpiece _).2
  refine ⟨hbi, ?_⟩
  have hc := (hpiece (cornerCell v σ)).2 d; simp only [cornerCell_apply] at hc
  have hface : realCorner v d = (intRectCube (piece (cornerCell v σ))).lower d ∨
      realCorner v d = (intRectCube (piece (cornerCell v σ))).upper d := by
    by_contra hnot; push Not at hnot; exact hbi (boundaryIncidence_eq_zero_iff.mpr hnot)
  simp only [realCorner_apply, intRectCube_lower, intRectCube_upper] at hface ⊢
  cases hσ : σ d <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hc ⊢
  · rcases hface with hlo | hhi
    · exfalso; have : ((piece (cornerCell v σ)).lower d : ℝ) ≤ (v d : ℝ) - 1 := by
        exact_mod_cast hc.1
      linarith
    · exact hhi.symm
  · rcases hface with hlo | hhi
    · exact hlo.symm
    · exfalso; linarith [Int.cast_le (R := ℝ).mpr hc.2]

private lemma crossing_of_troublesome_structure {P : Set (GenIntRect 3)} (hP : IsIntRectPartition P)
    (piece : (Fin 3 → ℤ) → GenIntRect 3)
    (hpiece : ∀ w : Fin 3 → ℤ, piece w ∈ P ∧ w ∈ (piece w).toSet)
    {v : Fin 3 → ℤ} {c₁ c₂ c₃ : Fin 3} (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) {s₂ : Bool}
    (hstruct : ∀ σ₁ σ₂ : Fin 3 → Bool, piece (cornerCell v σ₁) = piece (cornerCell v σ₂) ↔
      σ₁ c₂ = σ₂ c₂ ∧ σ₁ c₃ = σ₂ c₃ ∧ (σ₁ c₂ = !s₂ → σ₁ c₁ = σ₂ c₁)) :
    (∀ d : Fin 3, d ≠ c₁ → ∀ σ : Fin 3 → Bool,
      boundaryIncidence (intRectCube (piece (cornerCell v σ))) (realCorner v) d ≠ 0) ∧
    (∀ e₁ e₂ : Fin 3, e₁ ≠ e₂ → ¬ (e₁ = c₁ ∧ e₂ = c₂) →
      IsCrossingAt (inducedRealPartition P) (realCorner v) e₁ e₂) := by
  have hall3 : ∀ c : Fin 3, c = c₁ ∨ c = c₂ ∨ c = c₃ := fun c ↦ by
    fin_cases c₁ <;> fin_cases c₂ <;> fin_cases c₃ <;> fin_cases c <;> simp_all
  have hne_flip : ∀ (σ : Fin 3 → Bool) (d : Fin 3), (d ≠ c₁ ∨ σ c₂ = !s₂) →
      piece (cornerCell v σ) ≠ piece (cornerCell v (Function.update σ d !(σ d))) := by
    intro σ d hd heq; have hs := (hstruct σ (Function.update σ d !(σ d))).mp heq
    rcases hall3 d with rfl | rfl | rfl
    · rcases hd with h | h; · exact h rfl
      · have := hs.2.2 h; simp at this
    · have := hs.1; simp at this
    · have := hs.2.1; simp at this
  have hside_lt : ∀ (σ : Fin 3 → Bool) (e : Fin 3),
      (if σ e then realCorner v e < (intRectCube (piece (cornerCell v σ))).upper e
        else (intRectCube (piece (cornerCell v σ))).lower e < realCorner v e) := fun σ e ↦ by
    have hc := (hpiece (cornerCell v σ)).2 e; simp only [cornerCell_apply] at hc
    cases hσ : σ e <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte, realCorner_apply,
      intRectCube_lower, intRectCube_upper] at hc ⊢
    · have : ((piece (cornerCell v σ)).lower e : ℝ) ≤ (v e : ℝ) - 1 := by exact_mod_cast hc.1
      linarith
    · linarith [Int.cast_le (R := ℝ).mpr hc.2]
  refine ⟨fun d hd σ ↦ (face_at_realCorner_of_ne_flip hP piece hpiece σ d
      (hne_flip σ d (Or.inl hd))).1, fun e₁ e₂ hne hnot ↦ ?_⟩
  rw [isCrossingAt_def]
  have hmk : ∀ b : Bool, ∃ σ : Fin 3 → Bool, σ e₂ = b ∧ (e₁ ≠ c₁ ∨ σ c₂ = !s₂) := fun b ↦ by
    by_cases he : e₁ = c₁
    · subst he; have he2 : e₂ ≠ c₂ := fun h ↦ hnot ⟨rfl, h⟩
      exact ⟨fun c ↦ if c = e₂ then b else !s₂, by simp, Or.inr (by simp [he2.symm])⟩
    · exact ⟨fun _ ↦ b, rfl, Or.inl he⟩
  obtain ⟨σf, hσf, hcondf⟩ := hmk false; obtain ⟨σt, hσt, hcondt⟩ := hmk true
  exact ⟨⟨intRectCube (piece (cornerCell v σf)),
      (inducedRealPartition_def P).symm ▸ ⟨_, (hpiece _).1, rfl⟩,
      mem_boxIcc_intRectCube_iff_exists_cellOf.mpr
        ⟨σf, by rw [cellOf_realCorner]; exact (hpiece _).2⟩,
      (face_at_realCorner_of_ne_flip hP piece hpiece σf e₁ (hne_flip σf e₁ hcondf)).1,
      by simpa [hσf] using hside_lt σf e₂⟩,
    ⟨intRectCube (piece (cornerCell v σt)),
      (inducedRealPartition_def P).symm ▸ ⟨_, (hpiece _).1, rfl⟩,
      mem_boxIcc_intRectCube_iff_exists_cellOf.mpr
        ⟨σt, by rw [cellOf_realCorner]; exact (hpiece _).2⟩,
      (face_at_realCorner_of_ne_flip hP piece hpiece σt e₁ (hne_flip σt e₁ hcondt)).1,
      by simpa [hσt] using hside_lt σt e₂⟩⟩

private lemma divPartition_active_one_of_two_sides {ℓ K : ℕ} (hℓ : 1 ≤ ℓ)
    {X : Type*} [AddAction (Fin 3 → ℤ) X] (hfree : IsFreeAddAction 3 X)
    (D : OrthogonalBoxData 3 ℓ K (X := X)) (x : X) (y : Fin 3 → ℝ) {Q₁ Q₂ : GenIntRect 3}
    (hQ₁ : Q₁ ∈ orbitIntPartition 3 x (divPartition D)) (hy₁ : y ∈ Box.Icc (intRectCube Q₁))
    (hbc₁ : boundaryIncidence (intRectCube Q₁) y 1 ≠ 0) (hup₁ : (intRectCube Q₁).upper 0 ≤ y 0)
    (hQ₂ : Q₂ ∈ orbitIntPartition 3 x (divPartition D)) (hy₂ : y ∈ Box.Icc (intRectCube Q₂))
    (hbc₂ : boundaryIncidence (intRectCube Q₂) y 1 ≠ 0) (hlo₂ : y 0 ≤ (intRectCube Q₂).lower 0) :
    ∃ (g₁ : Fin 3 → ℤ) (j₁ : Fin K) (R₁ : GenIntRect 3),
      HasMarkerFaceAt D x y 1 g₁ j₁ R₁ ∧ y ∈ Box.Icc (intRectCube (rectShift g₁ R₁)) := by
  have hsub_box : ∀ {Q B : GenIntRect 3}, Q.toSet ⊆ B.toSet → y ∈ Box.Icc (intRectCube Q) →
      y ∈ Box.Icc (intRectCube B) := fun hsub hyQ ↦ by
    obtain ⟨σ, hσ⟩ := mem_boxIcc_intRectCube_iff_exists_cellOf.mp hyQ
    exact mem_boxIcc_intRectCube_iff_exists_cellOf.mpr ⟨σ, hsub hσ⟩
  obtain ⟨g₁, j₁, R₁, _, hsub₁, _, hprov₁⟩ :=
    divPartition_piece_owner_and_provenance hℓ hfree D x y hQ₁ hy₁
  obtain ⟨g₂, j₂, R₂, _, hsub₂, _, hprov₂⟩ :=
    divPartition_piece_owner_and_provenance hℓ hfree D x y hQ₂ hy₂
  rcases hprov₁ 1 hbc₁ with hown₁ | ⟨g₁', j₁', R₁', _, hmf₁, hgt₁, _, hc1₁⟩
  · exact ⟨g₁, j₁, R₁, hown₁, hsub_box hsub₁ hy₁⟩
  · rcases hprov₂ 1 hbc₂ with hown₂ | ⟨g₂', j₂', R₂', _, hmf₂, _, _, hc1₂⟩
    · exact ⟨g₂, j₂, R₂, hown₂, hsub_box hsub₂ hy₂⟩
    · obtain ⟨rfl, rfl, rfl⟩ := divPartition_real_face_unique hℓ D x y 1 hmf₁ hmf₂
      have hmf₁' := (hasMarkerFaceAt_def D x y 1 g₁' j₁' R₁') ▸ hmf₁
      refine ⟨g₁', j₁', R₁', hmf₁, mem_boxIcc_iff.mpr fun d ↦ ?_⟩
      fin_cases d
      · exact ⟨(hc1₁ rfl (by omega)).1.trans hup₁, hlo₂.trans (hc1₂ rfl (by omega)).2⟩
      · rcases hmf₁'.2.2 with hlo | hhi
        · exact ⟨hlo.ge, hlo.le.trans ((intRectCube (rectShift g₁' R₁')).lower_lt_upper 1).le⟩
        · exact ⟨((intRectCube (rectShift g₁' R₁')).lower_lt_upper 1).le.trans hhi.ge, hhi.le⟩
      · exact ⟨(hgt₁ 2 (by decide)).1.trans (mem_boxIcc_iff.mp hy₁ 2).1,
          (mem_boxIcc_iff.mp hy₁ 2).2.trans (hgt₁ 2 (by decide)).2⟩

private lemma divPartition_disjoint_marker_has_other_face {ℓ K : ℕ} (hℓ : 1 ≤ ℓ)
    {X : Type*} [AddAction (Fin 3 → ℤ) X] (hfree : IsFreeAddAction 3 X)
    (D : OrthogonalBoxData 3 ℓ K (X := X)) (x : X) (y : Fin 3 → ℝ) {c_act c_cut : Fin 3}
    {g_a : Fin 3 → ℤ} {j_a : Fin K} {R_a : GenIntRect 3}
    (hmf_a : HasMarkerFaceAt D x y c_act g_a j_a R_a)
    (hy_a : y ∈ Box.Icc (intRectCube (rectShift g_a R_a)))
    {g_b : Fin 3 → ℤ} {j_b : Fin K} {R_b : GenIntRect 3}
    (hmf_b : HasMarkerFaceAt D x y c_cut g_b j_b R_b) (hjlt : j_a < j_b)
    {Q : GenIntRect 3} (hQ : Q ∈ orbitIntPartition 3 x (divPartition D))
    (hyQ : y ∈ Box.Icc (intRectCube Q)) (hbc : boundaryIncidence (intRectCube Q) y c_cut ≠ 0)
    (hside : (y c_act = (intRectCube (rectShift g_a R_a)).lower c_act →
        y c_act < (intRectCube Q).upper c_act) ∧
      (y c_act = (intRectCube (rectShift g_a R_a)).upper c_act →
        (intRectCube Q).lower c_act < y c_act)) :
    ∃ d : Fin 3, d ≠ c_act ∧ d ≠ c_cut ∧ HasMarkerFaceAt D x y d g_a j_a R_a := by
  have hmf_a' := (hasMarkerFaceAt_def D x y c_act g_a j_a R_a) ▸ hmf_a
  obtain ⟨gq, jq, Rq, _, _, hdisj, hprov⟩ :=
    divPartition_piece_owner_and_provenance hℓ hfree D x y hQ hyQ
  have hjq : j_a < jq := (hprov c_cut hbc).elim
    (fun hown ↦ (divPartition_real_face_unique hℓ D x y c_cut hown hmf_b).2.1 ▸ hjlt)
    (fun ⟨_, _, _, hlt', hmf', _, _, _⟩ ↦
      ((divPartition_real_face_unique hℓ D x y c_cut hmf' hmf_b).2.1 ▸ hjlt).trans hlt')
  have hdisj_ba : Disjoint Q.toSet (rectShift g_a R_a).toSet := hdisj g_a j_a R_a hmf_a'.1 hjq
  obtain ⟨d, hd⟩ : ∃ d : Fin 3,
      (intRectCube Q).upper d ≤ (intRectCube (rectShift g_a R_a)).lower d ∨
      (intRectCube (rectShift g_a R_a)).upper d ≤ (intRectCube Q).lower d := by
    by_contra hno; push Not at hno
    exact Set.disjoint_left.mp hdisj_ba
      (fun c ↦ ⟨le_max_left _ _, by
        have hc := (hno c).1; simp only [intRectCube_lower, intRectCube_upper] at hc
        have : (rectShift g_a R_a).lower c < Q.upper c + 1 := by
          exact_mod_cast (show ((rectShift g_a R_a).lower c : ℝ) < (Q.upper c : ℝ) + 1 by linarith)
        exact max_le (Q.le c) (by omega)⟩)
      (fun c ↦ ⟨le_max_right _ _, by
        have hc := (hno c).2; simp only [intRectCube_lower, intRectCube_upper] at hc
        have : Q.lower c < (rectShift g_a R_a).upper c + 1 := by
          exact_mod_cast (show (Q.lower c : ℝ) < ((rectShift g_a R_a).upper c : ℝ) + 1 by linarith)
        exact max_le (by omega) ((rectShift g_a R_a).le c)⟩)
  have hd_face : HasMarkerFaceAt D x y d g_a j_a R_a := by
    rw [hasMarkerFaceAt_def]; refine ⟨hmf_a'.1, hmf_a'.2.1, ?_⟩
    have hyQ_d := mem_boxIcc_iff.mp hyQ d; have hya_d := mem_boxIcc_iff.mp hy_a d
    exact hd.elim (fun h1 ↦ Or.inl (le_antisymm (hyQ_d.2.trans h1) hya_d.1))
      (fun h2 ↦ Or.inr (le_antisymm hya_d.2 (h2.trans hyQ_d.1)))
  have hd_ne_act : d ≠ c_act := fun heq ↦ by
    subst heq; rcases hmf_a'.2.2 with hlo | hhi
    · have := hside.1 hlo
      rcases hd with h1 | h2 <;>
        linarith [(intRectCube (rectShift g_a R_a)).lower_lt_upper d, (mem_boxIcc_iff.mp hyQ d).1]
    · have := hside.2 hhi
      rcases hd with h1 | h2 <;>
        linarith [(intRectCube (rectShift g_a R_a)).lower_lt_upper d, (mem_boxIcc_iff.mp hyQ d).2]
  have hd_ne_cut : d ≠ c_cut := fun heq ↦ by
    subst heq
    exact (ne_of_lt hjlt) (divPartition_real_face_unique hℓ D x y d hd_face hmf_b).2.1
  exact ⟨d, hd_ne_act, hd_ne_cut, hd_face⟩

private lemma fin3_mem_triple {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (d : Fin 3) : d = a ∨ d = b ∨ d = c := by omega

/-- Every troublesome point `v` of `divPartition D` in dimension $3$ has a unique horizontal
straddling coordinate `c₁ ≠ 2` and side `s₂ : Bool` satisfying `TroublesomeGeom`. -/
theorem divPartition_troublesome_existsUnique_geom {ℓ K : ℕ} (hℓ : 1 ≤ ℓ)
    {X : Type*} [AddAction (Fin 3 → ℤ) X] (hfree : IsFreeAddAction 3 X)
    (D : OrthogonalBoxData 3 ℓ K (X := X)) (x : X) {v : Fin 3 → ℤ}
    (htr : IsTroublesome (orbitIntPartition 3 x (divPartition D)) v) :
    ∃! p : Fin 3 × Bool, TroublesomeGeom (orbitIntPartition 3 x (divPartition D)) v p.1 p.2 := by
  classical
  set P := orbitIntPartition 3 x (divPartition D) with hP_def
  have hP : IsIntRectPartition P :=
    isIntRectPartition_orbitIntPartition hfree (isActionRegulatedPartition_divPartition hfree D) x
  have hreg := isRegulatedPartition_inducedRealPartition hP
  have hP' := isIntRectPartition_def _ ▸ hP; choose piece hpiece using hP'.1
  have hgt : 5 < partitionNum (inducedRealPartition P) (realCorner v) := htr
  have hall_bv : ∀ c : Fin 3, IsBoundaryVec (inducedRealPartition P) (realCorner v) c := fun c ↦ by
    by_contra hnc
    have := partitionNum_le_two_pow_sub_one_of_not_isBoundaryVec hreg (realCorner v) hnc
    norm_num at this; omega
  obtain ⟨c₁, c₂, h12, hnc⟩ :=
    divPartition_exists_noncrossing_of_all_boundary (by omega) hℓ hfree D x (realCorner v) hall_bv
  obtain ⟨c₃, h13, h23⟩ : ∃ c₃ : Fin 3, c₁ ≠ c₃ ∧ c₂ ≠ c₃ :=
    ⟨⟨3 - c₁.val - c₂.val, by omega⟩, fun e ↦ by have := congr_arg Fin.val e; dsimp at this; omega,
      fun e ↦ by have := congr_arg Fin.val e; dsimp at this; omega⟩
  obtain ⟨s₂, hstruct⟩ := orthant_card_eq_six_structure hP piece hpiece h12 h13 h23 hgt hnc
  obtain ⟨hnostrad, hcross⟩ := crossing_of_troublesome_structure hP piece hpiece h12 h13 h23 hstruct
  have hc₃_eq : c₃ = 2 := by
    by_contra hc3_ne
    obtain ⟨g₀, j₀, R₀, hmf₀, hy₀⟩ :=
      divPartition_zero_active hℓ (by omega) hfree D x (realCorner v) (hall_bv 0)
    have hact1 : ∃ g₁ j₁ R₁, HasMarkerFaceAt D x (realCorner v) 1 g₁ j₁ R₁ ∧
        realCorner v ∈ Box.Icc (intRectCube (rectShift g₁ R₁)) := by
      have hmk_side : ∀ b : Bool, ∃ σ : Fin 3 → Bool,
          σ 0 = b ∧ (0 ≠ c₁ ∨ σ c₂ = !s₂) ∧ (1 ≠ c₁ ∨ σ c₂ = !s₂) := fun b ↦ by
        by_cases hc20 : c₂ = 0
        · refine ⟨fun c ↦ if c = 0 then b else !s₂, by simp, Or.inl (by omega), Or.inl ?_⟩
          intro h1; exact hc3_ne (Fin.ext (by omega))
        · exact ⟨fun c ↦ if c = 0 then b else !s₂, by simp, Or.inr (by simp [hc20]),
            Or.inr (by simp [hc20])⟩
      obtain ⟨σf, hσf0, hσf_ok0, hσf_ok1⟩ := hmk_side false
      obtain ⟨σt, hσt0, hσt_ok0, hσt_ok1⟩ := hmk_side true
      have hne_flip : ∀ (σ : Fin 3 → Bool) (d : Fin 3), (d ≠ c₁ ∨ σ c₂ = !s₂) →
          piece (cornerCell v σ) ≠ piece (cornerCell v (Function.update σ d !(σ d))) := by
        intro σ d hd heq; have hs := (hstruct σ (Function.update σ d !(σ d))).mp heq
        rcases fin3_mem_triple h12 h13 h23 d with rfl | rfl | rfl
        · rcases hd with h | h; · exact h rfl
          · have := hs.2.2 h; simp at this
        · have := hs.1; simp at this
        · have := hs.2.1; simp at this
      have h0f := (face_at_realCorner_of_ne_flip hP piece hpiece σf 0 (hne_flip σf 0 hσf_ok0)).2
      have h0t := (face_at_realCorner_of_ne_flip hP piece hpiece σt 0 (hne_flip σt 0 hσt_ok0)).2
      have h1f := (face_at_realCorner_of_ne_flip hP piece hpiece σf 1 (hne_flip σf 1 hσf_ok1)).1
      have h1t := (face_at_realCorner_of_ne_flip hP piece hpiece σt 1 (hne_flip σt 1 hσt_ok1)).1
      simp only [hσf0, hσt0, Bool.false_eq_true, ↓reduceIte] at h0f h0t
      exact divPartition_active_one_of_two_sides hℓ hfree D x (realCorner v) (hpiece _).1
        (mem_boxIcc_intRectCube_iff_exists_cellOf.mpr
          ⟨σf, by rw [cellOf_realCorner]; exact (hpiece _).2⟩) h1f h0f.le (hpiece _).1
        (mem_boxIcc_intRectCube_iff_exists_cellOf.mpr
          ⟨σt, by rw [cellOf_realCorner]; exact (hpiece _).2⟩) h1t h0t.ge
    obtain ⟨g₁, j₁, R₁, hmf₁, hy₁⟩ := hact1
    have hcr01 := hcross 0 1 (by decide) (by rintro ⟨rfl, rfl⟩; exact hc3_ne (Fin.ext (by omega)))
    have hcr10 := hcross 1 0 (by decide) (by rintro ⟨rfl, rfl⟩; exact hc3_ne (Fin.ext (by omega)))
    have hlt_contra : ∀ (a b : Fin 3) (ga : Fin 3 → ℤ) (ja jb : Fin K) (Ra : GenIntRect 3)
        (gb : Fin 3 → ℤ) (Rb : GenIntRect 3), a ≠ 2 → b ≠ 2 → a ≠ b → ja < jb →
        HasMarkerFaceAt D x (realCorner v) a ga ja Ra →
        realCorner v ∈ Box.Icc (intRectCube (rectShift ga Ra)) →
        HasMarkerFaceAt D x (realCorner v) b gb jb Rb →
        IsCrossingAt (inducedRealPartition P) (realCorner v) b a → False := by
      intro a b ga ja jb Ra gb Rb ha2 hb2 hab hlt hmfa hya hmfb hcr_ba
      have hmfa' := (hasMarkerFaceAt_def D x (realCorner v) a ga ja Ra) ▸ hmfa
      rw [isCrossingAt_def, inducedRealPartition_def] at hcr_ba
      have hmf2 : HasMarkerFaceAt D x (realCorner v) 2 ga ja Ra := by
        have hstep : ∀ (Q : GenIntRect 3), Q ∈ P → realCorner v ∈ Box.Icc (intRectCube Q) →
            boundaryIncidence (intRectCube Q) (realCorner v) b ≠ 0 →
            ((realCorner v a = (intRectCube (rectShift ga Ra)).lower a →
                realCorner v a < (intRectCube Q).upper a) ∧
              (realCorner v a = (intRectCube (rectShift ga Ra)).upper a →
                (intRectCube Q).lower a < realCorner v a)) →
            HasMarkerFaceAt D x (realCorner v) 2 ga ja Ra := fun Q hQ hyQ hbc hs ↦ by
          obtain ⟨d, hda, hdb, hmfd⟩ := divPartition_disjoint_marker_has_other_face hℓ hfree D x
            (realCorner v) hmfa hya hmfb hlt hQ hyQ hbc hs
          exact (show d = 2 from Fin.ext (by omega)) ▸ hmfd
        rcases hmfa'.2.2 with hlo | hhi
        · rcases hcr_ba.2 with ⟨_, ⟨Q, hQ, rfl⟩, hyQ, hbc, hltQ⟩
          exact hstep Q hQ hyQ hbc ⟨fun _ ↦ hltQ, fun h ↦ absurd (hlo.symm.trans h)
            ((intRectCube (rectShift ga Ra)).lower_lt_upper a).ne⟩
        · rcases hcr_ba.1 with ⟨_, ⟨Q, hQ, rfl⟩, hyQ, hbc, hltQ⟩
          exact hstep Q hQ hyQ hbc ⟨fun h ↦ absurd (h.symm.trans hhi)
            ((intRectCube (rectShift ga Ra)).lower_lt_upper a).ne, fun _ ↦ hltQ⟩
      by_cases hbc1 : b = c₁
      · exact divPartition_sameBox_noncrossing hℓ hfree D x (realCorner v)
          (by change a.val < 2; omega) hmfa hmf2
          (hcross a 2 ha2 (by rintro ⟨rfl, _⟩; exact hab hbc1.symm))
      · have hmf2' := (hasMarkerFaceAt_def D x (realCorner v) 2 ga ja Ra) ▸ hmf2
        set sa := decide (realCorner v a = (intRectCube (rectShift ga Ra)).lower a)
        set s2a := decide (realCorner v 2 = (intRectCube (rectShift ga Ra)).lower 2)
        let σ : Fin 3 → Bool := fun c ↦ if c = a then sa else if c = 2 then s2a else true
        have hcell_face : ∀ (e : Fin 3), (realCorner v e = (intRectCube (rectShift ga Ra)).lower e ∨
            realCorner v e = (intRectCube (rectShift ga Ra)).upper e) →
            let se := decide (realCorner v e = (intRectCube (rectShift ga Ra)).lower e)
            (rectShift ga Ra).lower e ≤ (if se then v e else v e - 1) ∧
            (if se then v e else v e - 1) ≤ (rectShift ga Ra).upper e := fun e hfe ↦ by
          dsimp only; have hle_e := (rectShift ga Ra).le e
          rcases hfe with hlo | hhi
          · have heq : v e = (rectShift ga Ra).lower e := by
              simp only [realCorner_apply, intRectCube_lower] at hlo
              exact_mod_cast (show (v e : ℝ) = ((rectShift ga Ra).lower e : ℝ) by linarith)
            simp only [decide_eq_true hlo, ↓reduceIte, heq]; exact ⟨le_rfl, hle_e⟩
          · have hne_lo : realCorner v e ≠ (intRectCube (rectShift ga Ra)).lower e := by
              have := (intRectCube (rectShift ga Ra)).lower_lt_upper e; linarith
            have heq : v e = (rectShift ga Ra).upper e + 1 := by
              simp only [realCorner_apply, intRectCube_upper] at hhi
              exact_mod_cast (show (v e : ℝ) = ((rectShift ga Ra).upper e : ℝ) + 1 by linarith)
            simp only [decide_eq_false hne_lo, Bool.false_eq_true, ↓reduceIte, heq]; omega
        have hcell_in : cornerCell v σ ∈ (rectShift ga Ra).toSet := fun c ↦ by
          by_cases hca : c = a
          · subst hca; simpa [cornerCell_apply, σ, sa] using hcell_face c hmfa'.2.2
          · by_cases hc2 : c = 2
            · subst hc2; simpa [cornerCell_apply, σ, hca, s2a] using hcell_face 2 hmf2'.2.2
            · have hcb : c = b := Fin.ext (by omega); subst hcb
              have hya_c := mem_boxIcc_intRectCube_realCorner_iff.mp hya c
              have hne_f : realCorner v c ≠ (intRectCube (rectShift ga Ra)).lower c ∧
                  realCorner v c ≠ (intRectCube (rectShift ga Ra)).upper c := by
                have hmk : ∀ h : realCorner v c = (intRectCube (rectShift ga Ra)).lower c ∨
                    realCorner v c = (intRectCube (rectShift ga Ra)).upper c, False := fun h ↦ by
                  have hmf_c : HasMarkerFaceAt D x (realCorner v) c ga ja Ra := by
                    rw [hasMarkerFaceAt_def]; exact ⟨hmfa'.1, hmfa'.2.1, h⟩
                  exact (ne_of_lt hlt)
                    (divPartition_real_face_unique hℓ D x (realCorner v) c hmf_c hmfb).2.1
                exact ⟨fun e ↦ hmk (Or.inl e), fun e ↦ hmk (Or.inr e)⟩
              have hlo_lt : (rectShift ga Ra).lower c < v c := lt_of_le_of_ne hya_c.1 fun e ↦
                hne_f.1 (by simp only [realCorner_apply, intRectCube_lower, ← e])
              have hne' : v c ≠ (rectShift ga Ra).upper c + 1 := fun e ↦ hne_f.2 (by
                simp only [realCorner_apply, intRectCube_upper]
                have : (v c : ℝ) = ((rectShift ga Ra).upper c : ℝ) + 1 := by exact_mod_cast e
                linarith)
              simp only [cornerCell_apply, σ, hca, hc2, ↓reduceIte]; omega
        have hQb := hnostrad b hbc1 σ
        obtain ⟨gq, jq, Rq, _, _, hdisj, hprov⟩ := divPartition_piece_owner_and_provenance hℓ hfree
          D x (realCorner v) (hpiece _).1 (mem_boxIcc_intRectCube_iff_exists_cellOf.mpr
            ⟨σ, by rw [cellOf_realCorner]; exact (hpiece _).2⟩)
        have hjq : ja < jq := (hprov b hQb).elim
          (fun hown ↦ (divPartition_real_face_unique hℓ D x (realCorner v) b hown hmfb).2.1 ▸ hlt)
          (fun ⟨_, _, _, hlt', hmf', _, _, _⟩ ↦
            ((divPartition_real_face_unique hℓ D x (realCorner v) b hmf' hmfb).2.1 ▸
              hlt).trans hlt')
        exact Set.disjoint_left.mp (hdisj ga ja Ra hmfa'.1 hjq) (hpiece _).2 hcell_in
    rcases lt_trichotomy j₀ j₁ with hlt | rfl | hgt
    · exact hlt_contra 0 1 g₀ j₀ j₁ R₀ g₁ R₁ (by decide) (by decide) (by decide) hlt
        hmf₀ hy₀ hmf₁ hcr10
    · have hmf₀' := (hasMarkerFaceAt_def D x (realCorner v) 0 g₀ j₀ R₀) ▸ hmf₀
      have hmf₁' := (hasMarkerFaceAt_def D x (realCorner v) 1 g₁ j₀ R₁) ▸ hmf₁
      have hgeq : g₀ = g₁ := by
        by_contra hne
        have ht := intVecSupDist_triangle g₀ (fun d ↦ ⌊realCorner v d + 1 / 2⌋) g₁
        rw [Descriptive.intVecSupDist_comm (fun d ↦ ⌊realCorner v d + 1 / 2⌋) g₁] at ht
        have := six_mul_radius_add_margin_add_two_le (n := 3) hℓ
        have := hmf₀'.2.1; have := hmf₁'.2.1
        exact (D.faceSep x g₀ g₁ j₀ j₀ R₀ R₁ hne (by omega) hmf₀'.1 hmf₁'.1).1 rfl
      subst hgeq; have hReq : R₀ = R₁ := by have := hmf₀'.1.symm.trans hmf₁'.1; cases this; rfl
      subst hReq
      exact divPartition_sameBox_noncrossing hℓ hfree D x (realCorner v)
        (by decide : (0 : Fin 3) < 1) hmf₀ hmf₁ hcr01
    · exact hlt_contra 1 0 g₁ j₁ j₀ R₁ g₀ R₀ (by decide) (by decide) (by decide) hgt
        hmf₁ hy₁ hmf₀ hcr01
  subst hc₃_eq
  have hc2_eq : c₂ = otherHoriz c₁ := by
    rw [otherHoriz_def]; split_ifs with h0 <;> exact Fin.ext (by omega)
  subst hc2_eq
  refine ⟨(c₁, s₂), ⟨h13, piece, hpiece, fun σ hσ ↦ (hstruct _ _).mpr
    ⟨by simp [Function.update_of_ne h12.symm], by simp [Function.update_of_ne h13.symm],
      fun h ↦ by simp only [Function.update_of_ne h12.symm, hσ] at h; cases s₂ <;> simp at h⟩,
    hstruct⟩, ?_⟩
  rintro ⟨c₁', s₂'⟩ ⟨hc1', piece', hpiece', _, hstruct'⟩
  dsimp only at hc1' hstruct'
  have hpeq : ∀ w, piece' w = piece w := fun w ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hP'.2 (hpiece' w).1 (hpiece w).1 hne) (hpiece' w).2 (hpiece w).2
  have hiff : ∀ σ₁ σ₂ : Fin 3 → Bool,
      (σ₁ (otherHoriz c₁') = σ₂ (otherHoriz c₁') ∧ σ₁ 2 = σ₂ 2 ∧
        (σ₁ (otherHoriz c₁') = !s₂' → σ₁ c₁' = σ₂ c₁')) ↔
      (σ₁ (otherHoriz c₁) = σ₂ (otherHoriz c₁) ∧ σ₁ 2 = σ₂ 2 ∧
        (σ₁ (otherHoriz c₁) = !s₂ → σ₁ c₁ = σ₂ c₁)) := fun σ₁ σ₂ ↦ by
    rw [← hstruct' σ₁ σ₂, ← hstruct σ₁ σ₂, hpeq, hpeq]
  have h1 : c₁' = c₁ := by
    by_contra hne
    have hc1'01 : c₁' = otherHoriz c₁ := by
      rw [otherHoriz_def]; split_ifs with h0 <;> exact Fin.ext (by omega)
    have hc101 : otherHoriz c₁' = c₁ := by
      rw [otherHoriz_def]; split_ifs with h0 <;> exact Fin.ext (by omega)
    let σ₁ : Fin 3 → Bool := fun c ↦ if c = c₁' then s₂ else if c = c₁ then s₂' else false
    let σ₂ : Fin 3 → Bool := Function.update σ₁ c₁' (!s₂)
    have hrhs := ((hiff σ₁ σ₂).mp ⟨by simp [σ₂, Function.update_of_ne (Ne.symm (hc101 ▸ hne))],
      by simp [σ₂, Function.update_of_ne hc1'.symm], fun h ↦ by
        simp only [σ₁, hc101, Ne.symm hne, ↓reduceIte] at h; cases s₂' <;> simp at h⟩).1
    simp only [← hc1'01, σ₁, σ₂, Function.update_self, ↓reduceIte] at hrhs
    cases s₂ <;> simp at hrhs
  subst h1
  have h2 : s₂' = s₂ := by
    by_contra hne
    let σ₁ : Fin 3 → Bool := fun c ↦ if c = otherHoriz c₁' then s₂' else false
    let σ₂ : Fin 3 → Bool := Function.update σ₁ c₁' true
    have hrhs := ((hiff σ₁ σ₂).mp ⟨by simp [σ₂, Function.update_of_ne h12.symm],
      by simp [σ₂, Function.update_of_ne h13.symm], fun h ↦ by
        simp only [σ₁, ↓reduceIte] at h; cases s₂' <;> simp at h⟩).2.2
      (by simp only [σ₁, ↓reduceIte]; cases s₂ <;> cases s₂' <;> simp_all)
    simp only [σ₁, σ₂, h12, ↓reduceIte, Function.update_self, Bool.false_eq_true] at hrhs
  subst h2; rfl

/-- Any straddling partner box `R` at a troublesome point `v` of `divPartition D` has both
`c₁`-faces separated from `v c₁` by at least `ℓ`. -/
theorem divPartition_troublesome_edge_dist {ℓ K : ℕ} (hℓ : 1 ≤ ℓ)
    {X : Type*} [AddAction (Fin 3 → ℤ) X] (hfree : IsFreeAddAction 3 X)
    (D : OrthogonalBoxData 3 ℓ K (X := X)) (x : X) {v : Fin 3 → ℤ} {c₁ : Fin 3} {s₂ : Bool}
    (hgeom : TroublesomeGeom (orbitIntPartition 3 x (divPartition D)) v c₁ s₂)
    {R : GenIntRect 3} (hR : R ∈ orbitIntPartition 3 x (divPartition D))
    (hvR : realCorner v ∈ Box.Icc (intRectCube R))
    (hstrad : R.lower c₁ < v c₁ ∧ v c₁ < R.upper c₁ + 1) :
    R.lower c₁ + ℓ ≤ v c₁ ∧ v c₁ + ℓ ≤ R.upper c₁ + 1 := by
  classical
  have hP := isIntRectPartition_orbitIntPartition hfree
    (isActionRegulatedPartition_divPartition hfree D) x
  rcases hgeom with ⟨hc1_ne2, piece, hpiece, _, hstruct⟩
  let σ₀ : Fin 3 → Bool := fun c ↦ if c = otherHoriz c₁ then !s₂ else false
  have hQ_bi : boundaryIncidence (intRectCube (piece (cornerCell v σ₀))) (realCorner v) c₁ ≠ 0 := by
    refine (face_at_realCorner_of_ne_flip hP piece hpiece σ₀ c₁ fun heq ↦ ?_).1
    have h1 := ((hstruct σ₀ (Function.update σ₀ c₁ !(σ₀ c₁))).mp heq).2.2 (by simp [σ₀])
    simp at h1
  obtain ⟨gq, jq, Rq, _, _, _, hprovq⟩ := divPartition_piece_owner_and_provenance hℓ hfree D x
    (realCorner v) (hpiece (cornerCell v σ₀)).1 (mem_boxIcc_intRectCube_iff_exists_cellOf.mpr
      ⟨σ₀, by rw [cellOf_realCorner]; exact (hpiece _).2⟩)
  obtain ⟨gv, jv, Rv, hmf_v⟩ : ∃ gv jv Rv, HasMarkerFaceAt D x (realCorner v) c₁ gv jv Rv :=
    (hprovq c₁ hQ_bi).elim (fun h ↦ ⟨gq, jq, Rq, h⟩)
      fun ⟨g', j', R', _, h, _, _, _⟩ ↦ ⟨g', j', R', h⟩
  have hmf_v' := (hasMarkerFaceAt_def D x (realCorner v) c₁ gv jv Rv) ▸ hmf_v
  obtain ⟨gR0, jR0, RR0, hboxR0, hsubR0, _, _⟩ :=
    divPartition_piece_owner_and_provenance hℓ hfree D x (realCorner v) hR hvR
  have hR_diam : ∀ c : Fin 3, R.upper c - R.lower c ≤ 2 * (adjRadius 3 ℓ + adjMargin 3 ℓ) := by
    intro c; have h1 := (hsubR0 (fun d ↦ ⟨le_rfl, R.le d⟩) c).1
    have h2 := (hsubR0 (fun d ↦ ⟨R.le d, le_rfl⟩) c).2
    have hb := D.bounds _ _ _ hboxR0 c; simp only [rectShift_lower, rectShift_upper] at h1 h2; omega
  have hv_in_R := mem_boxIcc_intRectCube_realCorner_iff.mp hvR
  have hR_face_dist : ∀ (lvl : ℤ), (lvl = R.lower c₁ ∨ lvl = R.upper c₁ + 1) → lvl ≠ v c₁ →
      (ℓ : ℤ) ≤ |lvl - v c₁| := by
    intro lvl hlvl hne_lvl
    let u : Fin 3 → ℤ := Function.update v c₁ lvl
    have huR : realCorner u ∈ Box.Icc (intRectCube R) :=
      mem_boxIcc_intRectCube_realCorner_iff.mpr fun c ↦ by
        by_cases hcc : c = c₁
        · subst hcc; simp only [u, Function.update_self]; have := R.le c
          rcases hlvl with rfl | rfl <;> omega
        · simp only [u, Function.update_of_ne hcc]; exact hv_in_R c
    have hbiR : boundaryIncidence (intRectCube R) (realCorner u) c₁ ≠ 0 := fun h0 ↦ by
      have h := boundaryIncidence_eq_zero_iff.mp h0
      simp only [realCorner_apply, u, Function.update_self, intRectCube_lower,
        intRectCube_upper] at h
      rcases hlvl with rfl | rfl
      · exact h.1 rfl
      · exact h.2 (by push_cast; ring)
    obtain ⟨g0, j0, R0, hbox0, hsub0, _, hprovR⟩ :=
      divPartition_piece_owner_and_provenance hℓ hfree D x (realCorner u) hR huR
    have hface_int : ∀ {g : Fin 3 → ℤ} {RR : GenIntRect 3},
        (realCorner u c₁ = (intRectCube (rectShift g RR)).lower c₁ ∨
          realCorner u c₁ = (intRectCube (rectShift g RR)).upper c₁) →
        lvl ∈ ({(rectShift g RR).lower c₁, (rectShift g RR).upper c₁ + 1} : Set ℤ) := by
      intro g RR hf
      simp only [realCorner_apply, u, Function.update_self, intRectCube_lower,
        intRectCube_upper] at hf
      rcases hf with hlo | hhi
      · left; exact_mod_cast (show (lvl : ℝ) = ((rectShift g RR).lower c₁ : ℝ) by linarith)
      · right; exact_mod_cast (show (lvl : ℝ) = ((rectShift g RR).upper c₁ : ℝ) + 1 by linarith)
    have hcoord_close : ∀ {g : Fin 3 → ℤ} {j : Fin K} {RR : GenIntRect 3} (c : Fin 3),
        D.boxAt (g +ᵥ x) = some (j, RR) →
        ((rectShift g RR).lower c ≤ R.upper c + 1 ∧ R.lower c - 1 ≤ (rectShift g RR).upper c) →
        (g c - v c).natAbs ≤ 3 * (adjRadius 3 ℓ + adjMargin 3 ℓ) + 2 := fun c hbx hlap ↦ by
      have hb := D.bounds _ _ _ hbx c; have hd := hR_diam c; have hvc := hv_in_R c
      simp only [rectShift_lower, rectShift_upper] at hlap
      exact natAbs_le_of_bounds (by omega) (by omega)
    obtain ⟨gR, jR, RR, hboxR, hdR, hmemR⟩ : ∃ gR jR RR, D.boxAt (gR +ᵥ x) = some (jR, RR) ∧
        intVecSupDist gR v ≤ 3 * (adjRadius 3 ℓ + adjMargin 3 ℓ) + 2 ∧
        lvl ∈ ({(rectShift gR RR).lower c₁, (rectShift gR RR).upper c₁ + 1} : Set ℤ) := by
      rcases hprovR c₁ hbiR with hown | ⟨g', j', R', _, hmf', hgt', _, hc1'⟩
      · have hown' := (hasMarkerFaceAt_def D x (realCorner u) c₁ g0 j0 R0) ▸ hown
        refine ⟨g0, j0, R0, hbox0, ?_, hface_int hown'.2.2⟩
        rw [Descriptive.intVecSupDist_def, Descriptive.intVecSupNorm_le_iff]; intro c
        exact hcoord_close c hbox0
          ⟨(hsub0 (fun d ↦ ⟨le_rfl, R.le d⟩) c).1.trans (by have := R.le c; omega),
           (by have := R.le c; omega : R.lower c - 1 ≤ R.upper c).trans
             (hsub0 (fun d ↦ ⟨R.le d, le_rfl⟩) c).2⟩
      · have hmf'' := (hasMarkerFaceAt_def D x (realCorner u) c₁ g' j' R') ▸ hmf'
        refine ⟨g', j', R', hmf''.1, ?_, hface_int hmf''.2.2⟩
        rw [Descriptive.intVecSupDist_def, Descriptive.intVecSupNorm_le_iff]; intro c
        by_cases hcc : c = c₁
        · subst hcc; have hmf_lvl := hface_int hmf''.2.2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmf_lvl
          refine hcoord_close c hmf''.1 ?_
          have := (rectShift g' R').le c; have := R.le c
          rcases hlvl with rfl | rfl <;> rcases hmf_lvl with h | h <;> omega
        · by_cases hc_gt : c₁ < c
          · have hbd := hgt' c hc_gt; simp only [intRectCube_lower, intRectCube_upper] at hbd
            have h1 : (rectShift g' R').lower c ≤ R.lower c := by
              exact_mod_cast (show ((rectShift g' R').lower c : ℝ) ≤ (R.lower c : ℝ) by linarith)
            have h2 : R.upper c ≤ (rectShift g' R').upper c := by
              exact_mod_cast (show (R.upper c : ℝ) ≤ ((rectShift g' R').upper c : ℝ) by linarith)
            have := R.le c; exact hcoord_close c hmf''.1 ⟨by omega, by omega⟩
          · have hc1_eq : c₁.val = 1 := by
              have : c.val ≠ c₁.val := fun e ↦ hcc (Fin.ext e)
              have : c₁.val ≠ 2 := fun e ↦ hc1_ne2 (Fin.ext e)
              have : ¬ c₁.val < c.val := hc_gt; omega
            have hc0_eq : c = 0 := Fin.ext (by
              have : c.val ≠ c₁.val := fun e ↦ hcc (Fin.ext e)
              have : ¬ c₁.val < c.val := hc_gt; change c.val = 0; omega)
            subst hc0_eq; have hbd := hc1' hc1_eq (by omega)
            simp only [intRectCube_lower, intRectCube_upper] at hbd
            change ((rectShift g' R').lower 0 : ℝ) - 1 / 2 ≤ (R.upper 0 : ℝ) + 1 / 2 ∧
              (R.lower 0 : ℝ) - 1 / 2 ≤ ((rectShift g' R').upper 0 : ℝ) + 1 / 2 at hbd
            have h1 : (rectShift g' R').lower 0 ≤ R.upper 0 + 1 := by
              exact_mod_cast
                (show ((rectShift g' R').lower 0 : ℝ) ≤ (R.upper 0 : ℝ) + 1 by linarith)
            have h2 : R.lower 0 - 1 ≤ (rectShift g' R').upper 0 := by
              exact_mod_cast
                (show (R.lower 0 : ℝ) - 1 ≤ ((rectShift g' R').upper 0 : ℝ) by linarith)
            exact hcoord_close 0 hmf''.1 ⟨h1, h2⟩
    have hmem_v :
        v c₁ ∈ ({(rectShift gv Rv).lower c₁, (rectShift gv Rv).upper c₁ + 1} : Set ℤ) := by
      rcases hmf_v'.2.2 with hlo | hhi
      · left; simp only [realCorner_apply, intRectCube_lower] at hlo
        exact_mod_cast (show (v c₁ : ℝ) = ((rectShift gv Rv).lower c₁ : ℝ) by linarith)
      · right; simp only [realCorner_apply, intRectCube_upper] at hhi
        exact_mod_cast (show (v c₁ : ℝ) = ((rectShift gv Rv).upper c₁ : ℝ) + 1 by linarith)
    by_cases hge : gR = gv
    · subst hge; have hReq : RR = Rv := by have := hboxR.symm.trans hmf_v'.1; cases this; rfl
      subst hReq; have hb := D.bounds _ _ _ hboxR c₁
      have hrad : (ℓ : ℤ) ≤ 2 * (adjRadius 3 ℓ : ℤ) + 1 := by rw [adjRadius_def]; omega
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, rectShift_lower, rectShift_upper]
        at hmemR hmem_v
      rcases hmemR with h1 | h1 <;> rcases hmem_v with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_lvl
      · rw [h1, h2, abs_sub_comm, abs_of_nonneg (by omega)]; omega
      · rw [h1, h2, abs_of_nonneg (by omega)]; omega
      · exact absurd (h1.trans h2.symm) hne_lvl
    · have hdv : intVecSupDist gv v ≤ 3 * (adjRadius 3 ℓ + adjMargin 3 ℓ) + 1 := by
        have h1 := hmf_v'.2.1; rwa [show (fun d ↦ ⌊realCorner v d + 1 / 2⌋) = v from
          funext (floor_realCorner_add_half v)] at h1
      have hd12 : intVecSupDist gR gv ≤ 8 * adjRadius 3 ℓ := by
        have ht := intVecSupDist_triangle gR v gv; rw [Descriptive.intVecSupDist_comm v gv] at ht
        rw [adjRadius_def, adjMargin_def] at hdR hdv ⊢; omega
      exact (D.faceSep x gR gv jR jv RR Rv hge hd12 hboxR hmf_v'.1).2 c₁ lvl hmemR (v c₁) hmem_v
  have h1 := hR_face_dist (R.lower c₁) (Or.inl rfl) (by omega)
  have h2 := hR_face_dist (R.upper c₁ + 1) (Or.inr rfl) (by omega)
  rw [abs_sub_comm, abs_of_nonneg (by omega)] at h1; rw [abs_of_nonneg (by omega)] at h2; omega

/-- Two distinct troublesome points `v ≠ v'` on the same horizontal edge of a box `R` in
`divPartition D` satisfy `ℓ - 1 ≤ |v c₁ - v' c₁|`. -/
theorem divPartition_troublesome_same_edge_sep {ℓ K : ℕ} (hℓ : 1 ≤ ℓ)
    {X : Type*} [AddAction (Fin 3 → ℤ) X] (hfree : IsFreeAddAction 3 X)
    (D : OrthogonalBoxData 3 ℓ K (X := X)) (x : X)
    {v v' : Fin 3 → ℤ} {c₁ : Fin 3} {s₂ : Bool}
    (hgeom : TroublesomeGeom (orbitIntPartition 3 x (divPartition D)) v c₁ s₂)
    (hgeom' : TroublesomeGeom (orbitIntPartition 3 x (divPartition D)) v' c₁ s₂)
    (hne : v ≠ v') (h2eq : v (otherHoriz c₁) = v' (otherHoriz c₁)) (h3eq : v 2 = v' 2) :
    ((ℓ - 1 : ℕ) : ℤ) ≤ |v c₁ - v' c₁| := by
  classical
  have hP := isIntRectPartition_orbitIntPartition hfree
    (isActionRegulatedPartition_divPartition hfree D) x
  have hP' := isIntRectPartition_def _ ▸ hP
  rcases hgeom with ⟨hc1_ne2, piece, hpiece, _, hstruct⟩
  rcases hgeom' with ⟨_, piece', hpiece', _, hstruct'⟩
  have hpeq : ∀ w, piece' w = piece w := fun w ↦ by
    by_contra hne_p
    exact Set.disjoint_left.mp (hP'.2 (hpiece' w).1 (hpiece w).1 hne_p) (hpiece' w).2 (hpiece w).2
  have h12 : c₁ ≠ otherHoriz c₁ := by rw [otherHoriz_def]; split_ifs with h <;> omega
  have h23 : otherHoriz c₁ ≠ 2 := by rw [otherHoriz_def]; split_ifs with h <;> omega
  have hne1 : v c₁ ≠ v' c₁ := fun h ↦ hne (funext fun c ↦ by
    rcases fin3_mem_triple h12 hc1_ne2 h23 c with rfl | rfl | rfl <;> assumption)
  have hstep : ∀ {u w : Fin 3 → ℤ},
      (∀ σ₁ σ₂ : Fin 3 → Bool, piece (cornerCell u σ₁) = piece (cornerCell u σ₂) ↔
        σ₁ (otherHoriz c₁) = σ₂ (otherHoriz c₁) ∧ σ₁ 2 = σ₂ 2 ∧
        (σ₁ (otherHoriz c₁) = !s₂ → σ₁ c₁ = σ₂ c₁)) →
      (∀ σ₁ σ₂ : Fin 3 → Bool, piece (cornerCell w σ₁) = piece (cornerCell w σ₂) ↔
        σ₁ (otherHoriz c₁) = σ₂ (otherHoriz c₁) ∧ σ₁ 2 = σ₂ 2 ∧
        (σ₁ (otherHoriz c₁) = !s₂ → σ₁ c₁ = σ₂ c₁)) →
      u (otherHoriz c₁) = w (otherHoriz c₁) → u 2 = w 2 → u c₁ < w c₁ →
      ((ℓ - 1 : ℕ) : ℤ) ≤ w c₁ - u c₁ := by
    intro u w hu hw h2e h3e hlt
    let σt : Fin 3 → Bool := fun c ↦ if c = otherHoriz c₁ then !s₂ else true
    set Q := piece (cornerCell u σt)
    have hQ_len : ℓ - 1 ≤ Q.sideLen c₁ := by
      have horb := (isActionRegulatedPartition_of_regionMap hfree (divRegionMap D)
        (divRegionMap_zero_mem D) (fun a _ hg ↦ divRegionMap_shift D a hg)).2.2.1 x
      have hQP := (hpiece (cornerCell u σt)).1; rw [divPartition_def, horb] at hQP
      rcases hQP with ⟨h, hQeq⟩; dsimp only [Q]; rw [hQeq, rectShift_sideLen]
      exact divRegionMap_sideLen_ge hℓ D (h +ᵥ x) c₁
    have hQ_lo : Q.lower c₁ = u c₁ := by
      have hf := (face_at_realCorner_of_ne_flip hP piece hpiece σt c₁ fun heq ↦ by
        have := ((hu _ _).mp heq).2.2 (by simp [σt]); simp at this).2
      simp only [show σt c₁ = true by simp [σt, h12], ↓reduceIte, intRectCube_lower,
        realCorner_apply] at hf
      exact_mod_cast (show (Q.lower c₁ : ℝ) = (u c₁ : ℝ) by linarith)
    have hQ_up : u c₁ + ((ℓ - 1 : ℕ) : ℤ) ≤ Q.upper c₁ := by
      have := Q.natCast_sideLen c₁
      have : ((ℓ - 1 : ℕ) : ℤ) ≤ (Q.sideLen c₁ : ℤ) := Int.ofNat_le.mpr hQ_len; omega
    by_contra hlt_len; push Not at hlt_len
    have hmem_both : ∀ b : Bool, cornerCell w (Function.update σt c₁ b) ∈ Q.toSet := fun b c ↦ by
      rcases fin3_mem_triple h12 hc1_ne2 h23 c with rfl | rfl | rfl
      · simp only [cornerCell_apply, Function.update_self]; cases b <;> simp <;> omega
      · rw [show cornerCell w (Function.update σt c₁ b) (otherHoriz c₁) =
          cornerCell u σt (otherHoriz c₁) by
            simp [cornerCell_apply, Function.update_of_ne h12.symm, h2e]]
        exact (hpiece _).2 _
      · rw [show cornerCell w (Function.update σt c₁ b) 2 = cornerCell u σt 2 by
          simp [cornerCell_apply, Function.update_of_ne hc1_ne2.symm, h3e]]
        exact (hpiece _).2 _
    have heq_b : ∀ b : Bool, piece (cornerCell w (Function.update σt c₁ b)) = Q := fun b ↦ by
      by_contra hne_p
      exact Set.disjoint_left.mp (hP'.2 (hpiece _).1 (hpiece _).1 hne_p) (hpiece _).2 (hmem_both b)
    have hcontra := ((hw _ _).mp ((heq_b true).trans (heq_b false).symm)).2.2
      (by simp [Function.update_of_ne h12.symm, σt])
    simp at hcontra
  have hstruct'' : ∀ σ₁ σ₂ : Fin 3 → Bool, piece (cornerCell v' σ₁) = piece (cornerCell v' σ₂) ↔
      σ₁ (otherHoriz c₁) = σ₂ (otherHoriz c₁) ∧ σ₁ 2 = σ₂ 2 ∧
      (σ₁ (otherHoriz c₁) = !s₂ → σ₁ c₁ = σ₂ c₁) := fun σ₁ σ₂ ↦ by
    rw [← hpeq, ← hpeq]; exact hstruct' σ₁ σ₂
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · rw [abs_sub_comm, abs_of_nonneg (by omega)]; exact hstep hstruct hstruct'' h2eq h3eq hlt
  · rw [abs_of_nonneg (by omega)]; exact hstep hstruct'' hstruct h2eq.symm h3eq.symm hgt

end TroublesomePoints

lemma fin3_cases_horiz {c₁ : Fin 3} (h : c₁ ≠ 2) (c : Fin 3) :
    c = c₁ ∨ c = otherHoriz c₁ ∨ c = 2 := by
  fin_cases c₁ <;> fin_cases c <;> simp_all [otherHoriz_def]

lemma otherHoriz_ne_self {c₁ : Fin 3} (h : c₁ ≠ 2) : otherHoriz c₁ ≠ c₁ := by
  fin_cases c₁ <;> simp_all [otherHoriz_def]

lemma otherHoriz_ne_two (c₁ : Fin 3) : otherHoriz c₁ ≠ 2 := by fin_cases c₁ <;> decide

lemma otherHoriz_otherHoriz {c₁ : Fin 3} (h : c₁ ≠ 2) : otherHoriz (otherHoriz c₁) = c₁ := by
  fin_cases c₁ <;> simp_all [otherHoriz_def]

end Papers.arxiv_2603_04693
