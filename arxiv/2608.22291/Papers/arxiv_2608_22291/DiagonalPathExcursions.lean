module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Andrews, Manosij Ghosh Dastidar,
   "The Partition Pairing Theorems I", arXiv:2608.22291, https://arxiv.org/abs/2608.22291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2608_22291.DiagonalBlocks

import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.RingTheory.PowerSeries.CoeffProd

/-!
# Frobenius Lattice Paths, Primitive Positive Excursions, and the Reflection Principle

Develops the lattice-path and Jacobi triple product machinery for `InPPlus` integer partitions:
1. **Frobenius characterization of `P^+`**: `inPPlusYD_iff_forall_frobeniusLeg_le_frobeniusArm` and
   `inPPlusYD_iff_isNonnegPath`.
2. **Primitive positive excursions and diagonal blocks**: `pathHeight`, `IsNonnegPath`,
   `IsBridgePath`, `excursionEnds`, and `componentEquivExcursionEnds` (`eq:blocks-excursions`).
3. **Excursion-reversal bijection**: `excursionReversalEquiv` pairing `InPPlus` bridges with `m`
   chosen excursions and nonnegative paths of height `2 * m`.
4. **Jacobi triple product and reflection principle**: `triple_path_tprod` (`eq:triple-path`),
   `card_unrestrictedPaths`, and `reflectionEquiv` proving `sum_inPPlus_choose_kappa_eq_sub`.

## Main declarations

- `inPPlusYD_iff_forall_frobeniusLeg_le_frobeniusArm`, `wingLevel`, `pathHeight`, `IsNonnegPath`,
  `IsBridgePath`, `excursionEnds`, `componentEquivExcursionEnds`,
  `diagramKappa_eq_card_excursionEnds`, `kappa_eq_card_excursionEnds`.
- `pathWeight`, `unrestrictedPaths`, `nonnegPaths`, `dippingPaths`,
  `inPPlusBridgesEquivNonnegPaths`, `excursionReversalEquiv`, `card_nonnegPaths_eq_sum_choose`.
- `triple_path_tprod`, `triple_path_single_tprod`, `card_unrestrictedPaths`, `reflectionEquiv`,
  `card_dippingPaths_eq`, `sum_inPPlus_choose_kappa_eq_sub_int`, `sum_inPPlus_choose_kappa_eq_sub`.

## Source correspondence

Formalizes the lattice-path, excursion-reversal, Jacobi triple product, and reflection-principle
proof of `thm:refined-diagonal-pairing` (`eq:blocks-excursions`, `eq:triple-path`) in Section
"Diagonal pairings" of `main.tex`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2608_22291

/-! ### Frobenius Symbol Characterization of `P^+` -/

private theorem durfee_le_rowLen_lt {μ : YoungDiagram} {i : ℕ} (hi : i < μ.durfee) :
    μ.durfee ≤ μ.rowLen i := by
  have h := YoungDiagram.mem_iff_lt_rowLen.mp
    (YoungDiagram.le_durfee_iff_subset.mp le_rfl i hi (μ.durfee - 1) (by omega))
  omega

private theorem durfee_le_colLen_lt {μ : YoungDiagram} {i : ℕ} (hi : i < μ.durfee) :
    μ.durfee ≤ μ.colLen i := by
  rw [← YoungDiagram.durfee_transpose] at hi
  rw [← YoungDiagram.rowLen_transpose, ← YoungDiagram.durfee_transpose]
  exact durfee_le_rowLen_lt hi

/-- A Young diagram `μ` lies in `InPPlusYD` iff `μ.frobeniusLeg i ≤ μ.frobeniusArm i` for every
`i < μ.durfee`. -/
theorem inPPlusYD_iff_forall_frobeniusLeg_le_frobeniusArm {μ : YoungDiagram} :
    InPPlusYD μ ↔ ∀ i < μ.durfee, μ.frobeniusLeg i ≤ μ.frobeniusArm i := by
  rw [inPPlusYD_def]; refine forall₂_congr fun i hi ↦ ?_
  have hr := durfee_le_rowLen_lt hi; have hc := durfee_le_colLen_lt hi
  rw [successiveRank_def, YoungDiagram.frobeniusArm_eq_rowLen_sub,
    YoungDiagram.frobeniusLeg_eq_colLen_sub]; omega

/-- The shifted antidiagonal level `c.2 + (d - 1 - c.1)` of a wing cell `c` at Durfee size `d`. -/
@[expose] def wingLevel (d : ℕ) (c : ℕ × ℕ) : ℕ := c.2 + (d - 1 - c.1)
/-- Definitional unfolding of `wingLevel`. -/
theorem wingLevel_def (d : ℕ) (c : ℕ × ℕ) : wingLevel d c = c.2 + (d - 1 - c.1) := rfl
/-- Evaluation formula for `wingLevel`. -/
@[simp, grind =] theorem wingLevel_apply (d i j : ℕ) : wingLevel d (i, j) = j + (d - 1 - i) := rfl

/-- For `i < μ.durfee`, `(i, j) ∈ wingAlpha μ` iff `wingLevel μ.durfee (i, j) < μ.frobeniusArm i`.
-/
theorem mem_wingAlpha_iff_wingLevel_lt {μ : YoungDiagram} {i j : ℕ} (hi : i < μ.durfee) :
    (i, j) ∈ wingAlpha μ ↔ wingLevel μ.durfee (i, j) < μ.frobeniusArm i := by
  have hr := durfee_le_rowLen_lt hi
  rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_wingAlpha, YoungDiagram.frobeniusArm_eq_rowLen_sub,
    wingLevel_apply]; omega

/-- For `i < μ.durfee`, `(i, j) ∈ wingBeta μ` iff `wingLevel μ.durfee (i, j) < μ.frobeniusLeg i`.
-/
theorem mem_wingBeta_iff_wingLevel_lt {μ : YoungDiagram} {i j : ℕ} (hi : i < μ.durfee) :
    (i, j) ∈ wingBeta μ ↔ wingLevel μ.durfee (i, j) < μ.frobeniusLeg i := by
  have hc := durfee_le_colLen_lt hi
  rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_wingBeta, YoungDiagram.frobeniusLeg_eq_colLen_sub,
    wingLevel_apply]; omega

/-- For `μ` with `InPPlusYD μ`, membership in `skewDiffCells (wingInter μ) (wingUnion μ)` in terms
of `wingLevel` and the Frobenius arm/leg lengths. -/
theorem mem_skewDiffCells_of_inPPlusYD {μ : YoungDiagram} (hμ : InPPlusYD μ) {c : ℕ × ℕ} :
    c ∈ skewDiffCells (wingInter μ) (wingUnion μ) ↔
      c.1 < μ.durfee ∧ μ.frobeniusLeg c.1 ≤ wingLevel μ.durfee c ∧
        wingLevel μ.durfee c < μ.frobeniusArm c.1 := by
  rw [mem_skewDiffCells, (inPPlusYD_iff_wingBeta_eq_wingInter.mp hμ).symm,
    (inPPlusYD_iff_wingAlpha_eq_wingUnion.mp hμ).symm]
  rcases c with ⟨i, j⟩; dsimp only; constructor
  · rintro ⟨ha, hb⟩
    have hi : i < μ.durfee :=
      (YoungDiagram.lt_colLen_zero_of_mem ha).trans_le (wingAlpha_colLen_zero_le μ)
    exact ⟨hi, not_lt.mp fun hblt ↦ hb ((mem_wingBeta_iff_wingLevel_lt hi).mpr hblt),
      (mem_wingAlpha_iff_wingLevel_lt hi).mp ha⟩
  · rintro ⟨hi, hle, hlt⟩
    exact ⟨(mem_wingAlpha_iff_wingLevel_lt hi).mpr hlt,
      fun hb ↦ ((mem_wingBeta_iff_wingLevel_lt hi).mp hb).not_ge hle⟩

private theorem frobeniusArm_ofFrobeniusSets_eq {A B : Finset ℕ} (hAB : A.card = B.card) {i : ℕ}
    (hi : i < A.card) :
    (YoungDiagram.ofFrobeniusSets A B hAB).frobeniusArm i =
      YoungDiagram.betaDescElem A ⟨i, hi⟩ := by
  let μ := YoungDiagram.ofFrobeniusSets A B hAB
  have hd : μ.durfee = A.card := YoungDiagram.durfee_ofFrobeniusSets A B hAB
  have htop : μ.frobeniusTop = A := YoungDiagram.frobeniusTop_ofFrobeniusSets A B hAB
  have hfun : (fun k : Fin A.card ↦ μ.frobeniusArm (Fin.rev k)) = ⇑(A.orderEmbOfFin rfl) := by
    refine Finset.orderEmbOfFin_unique rfl (fun k ↦ ?_) (fun k₁ k₂ hlt ↦ ?_)
    · have hm : μ.frobeniusArm (Fin.rev k) ∈ μ.frobeniusTop :=
        YoungDiagram.mem_frobeniusTop_iff.mpr ⟨Fin.rev k, hd.symm ▸ (Fin.rev k).isLt, rfl⟩
      rwa [htop] at hm
    · exact μ.strictAntiOn_frobeniusArm (lt_of_lt_of_eq (Fin.rev k₂).isLt hd.symm)
        (lt_of_lt_of_eq (Fin.rev k₁).isLt hd.symm) (Fin.rev_lt_rev.mpr hlt)
  have hcongr := congrFun hfun (Fin.rev ⟨i, hi⟩); rw [Fin.rev_rev] at hcongr
  simpa [YoungDiagram.betaDescElem_apply] using hcongr

private theorem exists_betaDescElem_eq_of_mem {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) :
    ∃ k : Fin A.card, YoungDiagram.betaDescElem A k = a := by
  have ha' : a ∈ Set.range (A.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact ha
  obtain ⟨r, hr⟩ := ha'
  exact ⟨Fin.rev r, by simpa [YoungDiagram.betaDescElem_apply] using hr⟩

private theorem card_filter_le_eq_betaDescElem {A : Finset ℕ} (j : ℕ) :
    (A.filter (j ≤ ·)).card =
      ((Finset.univ : Finset (Fin A.card)).filter
        fun i ↦ j ≤ YoungDiagram.betaDescElem A i).card := by
  refine (Finset.card_nbij (YoungDiagram.betaDescElem A) (fun i hi ↦ ?_)
    (YoungDiagram.strictAnti_betaDescElem A).injective.injOn (fun a ha ↦ ?_)).symm
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨YoungDiagram.betaDescElem_mem A i, hi⟩
  · simp only [Finset.mem_coe, Finset.mem_filter] at ha
    obtain ⟨k, rfl⟩ := exists_betaDescElem_eq_of_mem ha.1
    exact ⟨k, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩), rfl⟩

/-- For equal-cardinality finite sets `A` and `B`, `#{b ∈ B | j ≤ b} ≤ #{a ∈ A | j ≤ a}` for all
`j` iff the decreasing orderings satisfy `b_i ≤ a_i` for every index `i < A.card`. -/
theorem forall_card_filter_le_iff_betaDescElem_le {A B : Finset ℕ} (hAB : A.card = B.card) :
    (∀ j : ℕ, (B.filter (j ≤ ·)).card ≤ (A.filter (j ≤ ·)).card) ↔
      ∀ i : Fin A.card,
        YoungDiagram.betaDescElem B ⟨i.1, hAB ▸ i.2⟩ ≤ YoungDiagram.betaDescElem A i := by
  constructor
  · intro hall i
    let ib : Fin B.card := ⟨i.1, hAB ▸ i.2⟩
    let b := YoungDiagram.betaDescElem B ib
    have hB_sub : (Finset.Iic ib).image (YoungDiagram.betaDescElem B) ⊆ B.filter (b ≤ ·) :=
      fun x hx ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨YoungDiagram.betaDescElem_mem B k,
          (YoungDiagram.strictAnti_betaDescElem B).antitone (Finset.mem_Iic.mp hk)⟩
    have hB_card := Finset.card_le_card hB_sub
    rw [Finset.card_image_of_injective _ (YoungDiagram.strictAnti_betaDescElem B).injective,
      Fin.card_Iic] at hB_card
    by_contra! hlt
    have hA_sub : A.filter (b ≤ ·) ⊆ (Finset.Iio i).image (YoungDiagram.betaDescElem A) := by
      intro a ha; rw [Finset.mem_filter] at ha
      obtain ⟨k, rfl⟩ := exists_betaDescElem_eq_of_mem ha.1
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Iio.mpr (not_le.mp fun hik ↦ ?_), rfl⟩
      exact (lt_of_le_of_lt ((YoungDiagram.strictAnti_betaDescElem A).antitone hik) hlt).not_ge
        ha.2
    have hle := (hB_card.trans (hall b)).trans ((Finset.card_le_card hA_sub).trans
      Finset.card_image_le)
    rw [Fin.card_Iio] at hle; dsimp only [ib] at hle; omega
  · intro hle j; rw [card_filter_le_eq_betaDescElem, card_filter_le_eq_betaDescElem]
    refine Finset.card_le_card_of_injOn (Fin.cast hAB.symm) (fun i hi ↦ ?_)
      (Fin.cast_injective _).injOn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans (hle (Fin.cast hAB.symm i))

/-- Characterization of `InPPlusYD (ofFrobeniusSets A B hAB)` via
`∀ j, #{b ∈ B | j ≤ b} ≤ #{a ∈ A | j ≤ a}`. -/
theorem inPPlusYD_ofFrobeniusSets_iff_forall_card_filter_le {A B : Finset ℕ}
    (hAB : A.card = B.card) :
    InPPlusYD (YoungDiagram.ofFrobeniusSets A B hAB) ↔
      ∀ j : ℕ, (B.filter (j ≤ ·)).card ≤ (A.filter (j ≤ ·)).card := by
  rw [inPPlusYD_iff_forall_frobeniusLeg_le_frobeniusArm,
    forall_card_filter_le_iff_betaDescElem_le hAB]
  simp only [YoungDiagram.durfee_ofFrobeniusSets]
  have hleg (i : ℕ) (hi : i < B.card) :
      (YoungDiagram.ofFrobeniusSets A B hAB).frobeniusLeg i =
        YoungDiagram.betaDescElem B ⟨i, hi⟩ := by
    rw [← YoungDiagram.frobeniusArm_transpose, YoungDiagram.ofFrobeniusSets_transpose]
    exact frobeniusArm_ofFrobeniusSets_eq hAB.symm hi
  constructor
  · intro h i; have h' := h i.1 i.2
    rwa [frobeniusArm_ofFrobeniusSets_eq hAB i.2, hleg i.1 (hAB ▸ i.2)] at h'
  · intro h i hi; have h' := h ⟨i, hi⟩
    rwa [← frobeniusArm_ofFrobeniusSets_eq hAB hi, ← hleg i (hAB ▸ hi)] at h'

/-! ### Lattice Path Height, Nonnegative Paths, and Primitive Positive Excursions -/

/-- Height of the Frobenius lattice path `(A, B)` after scanning levels `≥ j` from large to small:
`#{a ∈ A | j ≤ a} - #{b ∈ B | j ≤ b}`. -/
@[expose] def pathHeight (A B : Finset ℕ) (j : ℕ) : ℤ :=
  ((A.filter (j ≤ ·)).card : ℤ) - ((B.filter (j ≤ ·)).card : ℤ)
/-- Definitional unfolding of `pathHeight`. -/
theorem pathHeight_def (A B : Finset ℕ) (j : ℕ) :
    pathHeight A B j = ((A.filter (j ≤ ·)).card : ℤ) - ((B.filter (j ≤ ·)).card : ℤ) := rfl
/-- Evaluation formula for `pathHeight`. -/
@[simp, grind =] theorem pathHeight_apply (A B : Finset ℕ) (j : ℕ) :
    pathHeight A B j = ((A.filter (j ≤ ·)).card : ℤ) - ((B.filter (j ≤ ·)).card : ℤ) := rfl
/-- At `j = 0`, `pathHeight A B 0` equals `(A.card : ℤ) - B.card`. -/
theorem pathHeight_zero (A B : Finset ℕ) :
    pathHeight A B 0 = (A.card : ℤ) - (B.card : ℤ) := by simp

/-- Beyond all elements of `A ∪ B`, `pathHeight A B j = 0`. -/
theorem pathHeight_eq_zero_of_forall_lt {A B : Finset ℕ} {j : ℕ} (hA : ∀ a ∈ A, a < j)
    (hB : ∀ b ∈ B, b < j) : pathHeight A B j = 0 := by
  have hAf := Finset.filter_eq_empty_iff.mpr fun a ha hle ↦ (hA a ha).not_ge hle
  have hBf := Finset.filter_eq_empty_iff.mpr fun b hb hle ↦ (hB b hb).not_ge hle
  simp [hAf, hBf]

/-- Above `(A ∪ B).sup id`, `pathHeight A B j = 0`. -/
theorem pathHeight_eq_zero_of_sup_lt {A B : Finset ℕ} {j : ℕ} (hj : (A ∪ B).sup id < j) :
    pathHeight A B j = 0 :=
  pathHeight_eq_zero_of_forall_lt
    (fun _ ha ↦ (Finset.le_sup (f := id) (Finset.mem_union_left B ha)).trans_lt hj)
    (fun _ hb ↦ (Finset.le_sup (f := id) (Finset.mem_union_right A hb)).trans_lt hj)

/-- Single-step recurrence for `pathHeight` from level `j + 1` to level `j`. -/
theorem pathHeight_step (A B : Finset ℕ) (j : ℕ) :
    pathHeight A B j = pathHeight A B (j + 1) + (if j ∈ A then (1 : ℤ) else 0) -
      (if j ∈ B then (1 : ℤ) else 0) := by
  have hfilter (S : Finset ℕ) :
      (S.filter (j ≤ ·)).card = (S.filter (j + 1 ≤ ·)).card + if j ∈ S then 1 else 0 := by
    by_cases hj : j ∈ S
    · have heq : S.filter (j ≤ ·) = insert j (S.filter (j + 1 ≤ ·)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
        · rintro ⟨hx, hle⟩; rcases eq_or_lt_of_le hle with rfl | hlt
          exacts [Or.inl rfl, Or.inr ⟨hx, hlt⟩]
        · rintro (rfl | ⟨hx, hle⟩); exacts [⟨hj, le_rfl⟩, ⟨hx, by omega⟩]
      rw [heq, Finset.card_insert_of_notMem (by simp)]; simp [hj]
    · have heq : S.filter (j ≤ ·) = S.filter (j + 1 ≤ ·) := by
        ext x; simp only [Finset.mem_filter]; constructor
        · rintro ⟨hx, hle⟩; rcases eq_or_lt_of_le hle with rfl | hlt
          exacts [absurd hx hj, ⟨hx, hlt⟩]
        · rintro ⟨hx, hle⟩; exact ⟨hx, by omega⟩
      rw [heq]; simp [hj]
  rw [pathHeight_def, pathHeight_def, hfilter A, hfilter B]; split_ifs <;> push_cast <;> omega

/-- Each scanned level changes `pathHeight` by at most `1`. -/
theorem pathHeight_step_bounds (A B : Finset ℕ) (j : ℕ) :
    pathHeight A B (j + 1) - 1 ≤ pathHeight A B j ∧
      pathHeight A B j ≤ pathHeight A B (j + 1) + 1 := by
  rw [pathHeight_step A B j]; split_ifs <;> omega

/-- Predicate that the Frobenius lattice path `(A, B)` stays at height `≥ 0` at every level `j`. -/
@[expose] def IsNonnegPath (A B : Finset ℕ) : Prop := ∀ j : ℕ, 0 ≤ pathHeight A B j
/-- Definitional unfolding of `IsNonnegPath`. -/
theorem isNonnegPath_def (A B : Finset ℕ) :
    IsNonnegPath A B ↔ ∀ j : ℕ, 0 ≤ pathHeight A B j := Iff.rfl
/-- Characterization of `IsNonnegPath`. -/
@[simp, grind =] theorem isNonnegPath_iff {A B : Finset ℕ} :
    IsNonnegPath A B ↔ ∀ j : ℕ, 0 ≤ pathHeight A B j := Iff.rfl
/-- Constructive decidability of `IsNonnegPath`. -/
instance instDecidableIsNonnegPath (A B : Finset ℕ) : Decidable (IsNonnegPath A B) :=
  decidable_of_iff (∀ j < (A ∪ B).sup id + 1, 0 ≤ pathHeight A B j)
    ⟨fun h j ↦ if hj : j < (A ∪ B).sup id + 1 then h j hj
      else by rw [pathHeight_eq_zero_of_sup_lt (by omega)], fun h j _ ↦ h j⟩

/-- Predicate that `(A, B)` is a nonnegative lattice bridge (nonnegative everywhere and ending at
height `0`, i.e., `A.card = B.card`). -/
@[expose] def IsBridgePath (A B : Finset ℕ) : Prop := IsNonnegPath A B ∧ A.card = B.card
/-- Definitional unfolding of `IsBridgePath`. -/
theorem isBridgePath_def (A B : Finset ℕ) :
    IsBridgePath A B ↔ IsNonnegPath A B ∧ A.card = B.card := Iff.rfl
/-- Characterization of `IsBridgePath`. -/
@[simp, grind =] theorem isBridgePath_iff {A B : Finset ℕ} :
    IsBridgePath A B ↔ IsNonnegPath A B ∧ A.card = B.card := Iff.rfl
/-- Constructive decidability of `IsBridgePath`. -/
instance instDecidableIsBridgePath (A B : Finset ℕ) : Decidable (IsBridgePath A B) :=
  inferInstanceAs (Decidable (IsNonnegPath A B ∧ A.card = B.card))

/-- Characterization of `InPPlusYD (ofFrobeniusSets A B hAB)` as `IsNonnegPath A B`. -/
theorem inPPlusYD_ofFrobeniusSets_iff_isNonnegPath {A B : Finset ℕ} (hAB : A.card = B.card) :
    InPPlusYD (YoungDiagram.ofFrobeniusSets A B hAB) ↔ IsNonnegPath A B := by
  rw [inPPlusYD_ofFrobeniusSets_iff_forall_card_filter_le, isNonnegPath_iff]
  refine forall_congr' fun j ↦ ?_; rw [pathHeight_def]; omega

/-- A Young diagram `μ` lies in `InPPlusYD` iff `(μ.frobeniusTop, μ.frobeniusBot)` is a
nonnegative lattice path. -/
theorem inPPlusYD_iff_isNonnegPath {μ : YoungDiagram} :
    InPPlusYD μ ↔ IsNonnegPath μ.frobeniusTop μ.frobeniusBot := by
  have h := inPPlusYD_ofFrobeniusSets_iff_isNonnegPath
    (show μ.frobeniusTop.card = μ.frobeniusBot.card by simp)
  simpa using h

/-- The set of closing levels `k` of primitive positive excursions of `(A, B)`. -/
@[expose] def excursionEnds (A B : Finset ℕ) : Finset ℕ :=
  B.filter fun k ↦ pathHeight A B k = 0 ∧ 0 < pathHeight A B (k + 1)
/-- Definitional unfolding of `excursionEnds`. -/
theorem excursionEnds_def (A B : Finset ℕ) :
    excursionEnds A B =
      B.filter fun k ↦ pathHeight A B k = 0 ∧ 0 < pathHeight A B (k + 1) := rfl
/-- Membership characterization for `excursionEnds A B`. -/
@[simp, grind =] theorem mem_excursionEnds_iff {A B : Finset ℕ} {k : ℕ} :
    k ∈ excursionEnds A B ↔ pathHeight A B k = 0 ∧ 0 < pathHeight A B (k + 1) := by
  rw [excursionEnds_def, Finset.mem_filter]; refine ⟨And.right, fun ⟨h0, h1⟩ ↦ ⟨?_, h0, h1⟩⟩
  rw [pathHeight_step A B k] at h0; by_contra hkB
  simp only [hkB, ↓reduceIte, sub_zero] at h0; split_ifs at h0 <;> omega

/-- Every level `k ∈ excursionEnds A B` lies in `B \ A` and enters at height `1`. -/
theorem mem_sdiff_of_mem_excursionEnds {A B : Finset ℕ} {k : ℕ} (hk : k ∈ excursionEnds A B) :
    k ∈ B ∧ k ∉ A ∧ pathHeight A B (k + 1) = 1 := by
  obtain ⟨h0, h1⟩ := mem_excursionEnds_iff.mp hk; rw [pathHeight_step A B k] at h0
  by_cases hkA : k ∈ A <;> by_cases hkB : k ∈ B <;>
    simp only [hkA, hkB, ↓reduceIte, add_zero, sub_zero] at h0
  all_goals try omega
  exact ⟨hkB, hkA, by omega⟩

/-! ### Diagonal Blocks as Primitive Positive Excursions (`eq:blocks-excursions`) -/

private theorem card_frobeniusTop_filter_eq (μ : YoungDiagram) (m : ℕ) :
    (μ.frobeniusTop.filter (m ≤ ·)).card =
      ((Finset.range μ.durfee).filter fun i ↦ m ≤ μ.frobeniusArm i).card := by
  refine (Finset.card_nbij μ.frobeniusArm (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
    (fun a ha ↦ ?_)).symm
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
      YoungDiagram.mem_frobeniusTop_iff] at hi ⊢; exact ⟨⟨i, hi.1, rfl⟩, hi.2⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
    exact μ.strictAntiOn_frobeniusArm.injOn hi₁.1 hi₂.1 h
  · simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_frobeniusTop_iff] at ha
    obtain ⟨⟨i, hi, rfl⟩, hla⟩ := ha
    exact ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hla⟩), rfl⟩

/-- For `μ` with `InPPlusYD μ`, the number of cells of `skewDiffCells (wingInter μ) (wingUnion μ)`
at level `ℓ` equals `pathHeight μ.frobeniusTop μ.frobeniusBot (ℓ + 1)`. -/
theorem card_filter_wingLevel_skewDiffCells {μ : YoungDiagram} (hμ : InPPlusYD μ) (ℓ : ℕ) :
    (((skewDiffCells (wingInter μ) (wingUnion μ)).filter
        fun c ↦ wingLevel μ.durfee c = ℓ).card : ℤ) =
      pathHeight μ.frobeniusTop μ.frobeniusBot (ℓ + 1) := by
  have hsub : ((skewDiffCells (wingInter μ) (wingUnion μ)).filter
        fun c ↦ wingLevel μ.durfee c = ℓ).card =
      ((Finset.range μ.durfee).filter
        fun i ↦ μ.frobeniusLeg i ≤ ℓ ∧ ℓ < μ.frobeniusArm i).card := by
    refine Finset.card_nbij Prod.fst (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ h ↦ ?_) (fun i hi ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, mem_skewDiffCells_of_inPPlusYD hμ,
        Finset.mem_range] at hc ⊢; rcases hc with ⟨⟨hi, hle, hlt⟩, rfl⟩; exact ⟨hi, hle, hlt⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, mem_skewDiffCells_of_inPPlusYD hμ] at hc₁ hc₂
      rcases c₁ with ⟨i₁, j₁⟩; rcases c₂ with ⟨i₂, j₂⟩; dsimp only at h; subst h
      have h1 := hc₁.2; have h2 := hc₂.2; rw [wingLevel_apply] at h1 h2
      exact Prod.ext rfl (by omega)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      rcases hi with ⟨hid, hle, hlt⟩; have hcol := durfee_le_colLen_lt hid
      have hleg : μ.durfee - 1 - i ≤ μ.frobeniusLeg i := by
        rw [YoungDiagram.frobeniusLeg_eq_colLen_sub]; omega
      refine ⟨(i, ℓ - (μ.durfee - 1 - i)), ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, mem_skewDiffCells_of_inPPlusYD hμ,
        wingLevel_apply]
      rw [show ℓ - (μ.durfee - 1 - i) + (μ.durfee - 1 - i) = ℓ by omega]
      exact ⟨⟨hid, hle, hlt⟩, rfl⟩
  have hpart : ((Finset.range μ.durfee).filter fun i ↦ ℓ + 1 ≤ μ.frobeniusArm i).card =
      ((Finset.range μ.durfee).filter fun i ↦ ℓ + 1 ≤ μ.frobeniusLeg i).card +
        ((Finset.range μ.durfee).filter
          fun i ↦ μ.frobeniusLeg i ≤ ℓ ∧ ℓ < μ.frobeniusArm i).card := by
    have hdisj : Disjoint ((Finset.range μ.durfee).filter fun i ↦ ℓ + 1 ≤ μ.frobeniusLeg i)
        ((Finset.range μ.durfee).filter
          fun i ↦ μ.frobeniusLeg i ≤ ℓ ∧ ℓ < μ.frobeniusArm i) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp only [Finset.mem_filter] at h1 h2; omega
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]; constructor
    · rintro ⟨hi, hia⟩; rcases le_or_gt (ℓ + 1) (μ.frobeniusLeg i) with h | h
      exacts [Or.inl ⟨hi, h⟩, Or.inr ⟨hi, by omega, by omega⟩]
    · rintro (⟨hi, hil⟩ | ⟨hi, _, hia⟩)
      exacts [⟨hi, hil.trans (inPPlusYD_iff_forall_frobeniusLeg_le_frobeniusArm.mp hμ i hi)⟩,
        ⟨hi, hia⟩]
  have hbot : (μ.frobeniusBot.filter (ℓ + 1 ≤ ·)).card =
      ((Finset.range μ.durfee).filter fun i ↦ ℓ + 1 ≤ μ.frobeniusLeg i).card := by
    simpa [YoungDiagram.frobeniusTop_transpose, YoungDiagram.durfee_transpose,
      YoungDiagram.frobeniusArm_transpose] using card_frobeniusTop_filter_eq μ.transpose (ℓ + 1)
  rw [hsub, pathHeight_def, card_frobeniusTop_filter_eq, hbot, hpart]; push_cast; omega

private theorem exists_skewDiffCell_wingLevel_iff {μ : YoungDiagram} (hμ : InPPlusYD μ) (ℓ : ℕ) :
    (∃ c ∈ skewDiffCells (wingInter μ) (wingUnion μ), wingLevel μ.durfee c = ℓ) ↔
      0 < pathHeight μ.frobeniusTop μ.frobeniusBot (ℓ + 1) := by
  rw [← card_filter_wingLevel_skewDiffCells hμ ℓ]; constructor
  · rintro ⟨c, hc, hℓ⟩
    exact Int.natCast_pos.mpr (Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hℓ⟩⟩)
  · intro hpos; obtain ⟨c, hc⟩ := Finset.card_pos.mp (Int.natCast_pos.mp hpos)
    exact ⟨c, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2⟩

private theorem reachable_of_wingLevel_diff_le_one {μ : YoungDiagram} (hμ : InPPlusYD μ)
    {c₁ c₂ : ℕ × ℕ} (hc₁ : c₁ ∈ skewDiffCells (wingInter μ) (wingUnion μ))
    (hc₂ : c₂ ∈ skewDiffCells (wingInter μ) (wingUnion μ))
    (h1 : wingLevel μ.durfee c₁ ≤ wingLevel μ.durfee c₂)
    (h2 : wingLevel μ.durfee c₂ ≤ wingLevel μ.durfee c₁ + 1) :
    (skewAdjGraph (wingInter μ) (wingUnion μ)).Reachable ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ := by
  have hd₁ := ((mem_skewDiffCells_of_inPPlusYD hμ).mp hc₁).1
  have hd₂ := ((mem_skewDiffCells_of_inPPlusYD hμ).mp hc₂).1
  rcases c₁ with ⟨i₁, j₁⟩; rcases c₂ with ⟨i₂, j₂⟩; simp only [wingLevel_apply] at h1 h2
  rcases le_or_gt i₁ i₂ with hi | hi
  · exact reachable_of_le_in_skewDiffCells hc₁ hc₂ (Prod.mk_le_mk.mpr ⟨hi, by omega⟩)
  · exact (reachable_of_le_in_skewDiffCells hc₂ hc₁ (Prod.mk_le_mk.mpr ⟨hi.le, by omega⟩)).symm

private theorem walk_wingLevel_ivt {μ : YoungDiagram} (hμ : InPPlusYD μ)
    {u v : {c : ℕ × ℕ // c ∈ skewDiffCells (wingInter μ) (wingUnion μ)}}
    (w : (skewAdjGraph (wingInter μ) (wingUnion μ)).Walk u v) {k : ℕ}
    (hk1 : wingLevel μ.durfee u.1 ≤ k) (hk2 : k ≤ wingLevel μ.durfee v.1) :
    ∃ x : {c : ℕ × ℕ // c ∈ skewDiffCells (wingInter μ) (wingUnion μ)},
      wingLevel μ.durfee x.1 = k := by
  induction w with
  | nil => exact ⟨_, le_antisymm hk1 hk2⟩
  | @cons a b _ hadj _ ih =>
    rcases a with ⟨⟨i₁, j₁⟩, ha_mem⟩; rcases b with ⟨⟨i₂, j₂⟩, hb_mem⟩
    have ha := ((mem_skewDiffCells_of_inPPlusYD hμ).mp ha_mem).1
    have hb := ((mem_skewDiffCells_of_inPPlusYD hμ).mp hb_mem).1
    have hadj' := skewAdjGraph_adj.mp hadj; rw [cellEdgeAdj_def] at hadj'
    dsimp only at hk1 hk2 hadj'; rw [wingLevel_apply] at hk1
    rcases eq_or_lt_of_le hk1 with rfl | hklt
    · exact ⟨⟨(i₁, j₁), ha_mem⟩, rfl⟩
    · rcases le_or_gt (wingLevel μ.durfee (i₂, j₂)) k with hbk | hbk
      · exact ih hbk hk2
      · rw [wingLevel_apply] at hbk; rcases hadj' with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;> omega

private noncomputable def componentMinLevel (μ : YoungDiagram)
    (C : (skewAdjGraph (wingInter μ) (wingUnion μ)).ConnectedComponent) : ℕ :=
  ((blockCells C).image (wingLevel μ.durfee)).min' ((blockCells_nonempty C).image _)

private theorem componentMinLevel_mem_excursionEnds {μ : YoungDiagram} (hμ : InPPlusYD μ)
    (C : (skewAdjGraph (wingInter μ) (wingUnion μ)).ConnectedComponent) :
    componentMinLevel μ C ∈ excursionEnds μ.frobeniusTop μ.frobeniusBot := by
  set k := componentMinLevel μ C
  obtain ⟨c, hc_mem, hck⟩ := Finset.mem_image.mp
    (Finset.min'_mem ((blockCells C).image (wingLevel μ.durfee)) ((blockCells_nonempty C).image _))
  change wingLevel μ.durfee c = k at hck
  have hc_diff := blockCells_subset_skewDiffCells C hc_mem
  refine mem_excursionEnds_iff.mpr ⟨?_, (exists_skewDiffCell_wingLevel_iff hμ k).mp
    ⟨c, hc_diff, hck⟩⟩
  by_contra hne
  have hpos0 : 0 < pathHeight μ.frobeniusTop μ.frobeniusBot k :=
    lt_of_le_of_ne ((inPPlusYD_iff_isNonnegPath.mp hμ) k) (Ne.symm hne)
  have hk_ne : k ≠ 0 := fun h0 ↦ by
    rw [h0, pathHeight_zero, YoungDiagram.card_frobeniusTop,
      YoungDiagram.card_frobeniusBot] at hpos0; omega
  have hpos_pred : 0 < pathHeight μ.frobeniusTop μ.frobeniusBot ((k - 1) + 1) := by
    rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk_ne)]
  obtain ⟨c', hc'_diff, hc'k⟩ := (exists_skewDiffCell_wingLevel_iff hμ (k - 1)).mpr hpos_pred
  have hreach := reachable_of_wingLevel_diff_le_one hμ hc'_diff hc_diff (by omega) (by omega)
  obtain ⟨_, hC⟩ := mem_blockCells_iff.mp hc_mem
  have hle_min : k ≤ k - 1 := by
    rw [← hc'k]; exact Finset.min'_le _ _ (Finset.mem_image.mpr
      ⟨c', mem_blockCells_iff.mpr ⟨hc'_diff,
        (SimpleGraph.ConnectedComponent.sound hreach).trans hC⟩, rfl⟩)
  omega

/-- Canonical bijection (`eq:blocks-excursions`) between the diagonal blocks of `μ ∈ InPPlusYD`
and the closing levels `excursionEnds` of primitive positive excursions of its Frobenius lattice
path. -/
noncomputable def componentEquivExcursionEnds {μ : YoungDiagram} (hμ : InPPlusYD μ) :
    (skewAdjGraph (wingInter μ) (wingUnion μ)).ConnectedComponent ≃
      ↥(excursionEnds μ.frobeniusTop μ.frobeniusBot) where
  toFun C := ⟨componentMinLevel μ C, componentMinLevel_mem_excursionEnds hμ C⟩
  invFun k :=
    let hex := (exists_skewDiffCell_wingLevel_iff hμ k.1).mpr (mem_excursionEnds_iff.mp k.2).2
    (skewAdjGraph (wingInter μ) (wingUnion μ)).connectedComponentMk
      ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  left_inv C := by
    dsimp only
    set k := componentMinLevel μ C
    set hex := (exists_skewDiffCell_wingLevel_iff hμ k).mpr
      (mem_excursionEnds_iff.mp (componentMinLevel_mem_excursionEnds hμ C)).2
    obtain ⟨c₀, hc₀_mem, hc₀_lvl⟩ := Finset.mem_image.mp (Finset.min'_mem
      ((blockCells C).image (wingLevel μ.durfee)) ((blockCells_nonempty C).image _))
    change wingLevel μ.durfee c₀ = k at hc₀_lvl
    obtain ⟨hc₀_diff, hC⟩ := mem_blockCells_iff.mp hc₀_mem
    have hc₁_lvl : wingLevel μ.durfee (Classical.choose hex) = k := (Classical.choose_spec hex).2
    exact (SimpleGraph.ConnectedComponent.sound
      (reachable_of_wingLevel_diff_le_one hμ (Classical.choose_spec hex).1 hc₀_diff
        (by omega) (by omega))).trans hC
  right_inv := by
    rintro ⟨k, hk⟩; ext1; dsimp only
    set hex := (exists_skewDiffCell_wingLevel_iff hμ k).mpr (mem_excursionEnds_iff.mp hk).2
    let c₁ := Classical.choose hex; have hc₁_diff := (Classical.choose_spec hex).1
    have hc₁_lvl : wingLevel μ.durfee c₁ = k := (Classical.choose_spec hex).2
    set C := (skewAdjGraph (wingInter μ) (wingUnion μ)).connectedComponentMk ⟨c₁, hc₁_diff⟩
    have hle : componentMinLevel μ C ≤ k := by
      rw [← hc₁_lvl]; exact Finset.min'_le _ _ (Finset.mem_image.mpr
        ⟨c₁, mem_blockCells_iff.mpr ⟨hc₁_diff, rfl⟩, rfl⟩)
    by_contra hne
    obtain ⟨c', hc'_mem, hc'_lvl⟩ := Finset.mem_image.mp (Finset.min'_mem
      ((blockCells C).image (wingLevel μ.durfee)) ((blockCells_nonempty C).image _))
    change wingLevel μ.durfee c' = componentMinLevel μ C at hc'_lvl
    obtain ⟨hc'_diff, hC'⟩ := mem_blockCells_iff.mp hc'_mem
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hC'
    obtain ⟨x, hx⟩ := walk_wingLevel_ivt hμ w (by omega : wingLevel μ.durfee c' ≤ k - 1)
      (by omega : k - 1 ≤ wingLevel μ.durfee c₁)
    have hpos_k := (exists_skewDiffCell_wingLevel_iff hμ (k - 1)).mp ⟨x.1, x.2, hx⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hpos_k
    have hzero := (mem_excursionEnds_iff.mp hk).1; omega

/-- **Blocks-excursions identity (`eq:blocks-excursions`)**: for `μ ∈ InPPlusYD`, the number of
diagonal blocks `diagramKappa μ` equals the number of primitive positive excursions of its Frobenius
lattice path. -/
theorem diagramKappa_eq_card_excursionEnds {μ : YoungDiagram} (hμ : InPPlusYD μ) :
    diagramKappa μ = (excursionEnds μ.frobeniusTop μ.frobeniusBot).card := by
  rw [diagramKappa_def, diagonalBlockCount_def,
    Fintype.card_congr (componentEquivExcursionEnds hμ), Fintype.card_coe]

/-- Partition form of `diagramKappa_eq_card_excursionEnds`. -/
theorem kappa_eq_card_excursionEnds {n : ℕ} {p : Nat.Partition n} (hp : InPPlus p) :
    kappa p = (excursionEnds (YoungDiagram.ofPartition p).frobeniusTop
      (YoungDiagram.ofPartition p).frobeniusBot).card :=
  diagramKappa_eq_card_excursionEnds ((inPPlus_def p).mp hp)

/-! ### Path Weight, Excursion-Reversal Bijection, and Bounded Path Sets -/

/-- The `q`-weight exponent `∑ A + ∑ B + (|A| + |B|) / 2` of a Frobenius lattice path `(A, B)`. -/
@[expose] def pathWeight (A B : Finset ℕ) : ℕ :=
  (∑ a ∈ A, a) + (∑ b ∈ B, b) + (A.card + B.card) / 2
/-- Definitional unfolding of `pathWeight`. -/
theorem pathWeight_def (A B : Finset ℕ) :
    pathWeight A B = (∑ a ∈ A, a) + (∑ b ∈ B, b) + (A.card + B.card) / 2 := rfl

/-- When `(A.card : ℤ) - B.card = 2 * h`, `2 * pathWeight A B = 2 * (∑ A + ∑ B) + |A| + |B|`. -/
theorem two_mul_pathWeight_of_sub_eq {A B : Finset ℕ} {h : ℤ}
    (hAB : (A.card : ℤ) - (B.card : ℤ) = 2 * h) :
    2 * pathWeight A B = 2 * ((∑ a ∈ A, a) + (∑ b ∈ B, b)) + A.card + B.card := by
  rw [pathWeight_def]; omega

/-- For equal-cardinality sets `A` and `B`, `pathWeight A B` equals the size of
`YoungDiagram.ofFrobeniusSets A B hAB`. -/
theorem card_ofFrobeniusSets_eq_pathWeight {A B : Finset ℕ} (hAB : A.card = B.card) :
    (YoungDiagram.ofFrobeniusSets A B hAB).card = pathWeight A B := by
  rw [YoungDiagram.card_ofFrobeniusSets, pathWeight_def, ← hAB]; omega

/-- Every element of `A ∪ B` is strictly bounded by `pathWeight A B + 1`. -/
theorem lt_pathWeight_add_one {A B : Finset ℕ} :
    (∀ a ∈ A, a < pathWeight A B + 1) ∧ (∀ b ∈ B, b < pathWeight A B + 1) := by
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have h := Finset.single_le_sum (f := fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _) ha
    rw [pathWeight_def]; omega
  · have h := Finset.single_le_sum (f := fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _) hb
    rw [pathWeight_def]; omega

/-- Finite set of all unrestricted lattice paths `(A, B)` of `pathWeight` equal to `k` and final
height `(A.card : ℤ) - B.card = h`. -/
@[expose] def unrestrictedPaths (k : ℕ) (h : ℤ) : Finset (Finset ℕ × Finset ℕ) :=
  ((Finset.range (k + 1)).powerset ×ˢ (Finset.range (k + 1)).powerset).filter
    fun p ↦ (p.1.card : ℤ) - (p.2.card : ℤ) = h ∧ pathWeight p.1 p.2 = k
/-- Definitional unfolding of `unrestrictedPaths`. -/
theorem unrestrictedPaths_def (k : ℕ) (h : ℤ) :
    unrestrictedPaths k h =
      ((Finset.range (k + 1)).powerset ×ˢ (Finset.range (k + 1)).powerset).filter
        fun p ↦ (p.1.card : ℤ) - (p.2.card : ℤ) = h ∧ pathWeight p.1 p.2 = k := rfl
/-- Membership characterization for `unrestrictedPaths k h`. -/
@[simp, grind =] theorem mem_unrestrictedPaths_iff {k : ℕ} {h : ℤ} {p : Finset ℕ × Finset ℕ} :
    p ∈ unrestrictedPaths k h ↔ (p.1.card : ℤ) - (p.2.card : ℤ) = h ∧ pathWeight p.1 p.2 = k := by
  rw [unrestrictedPaths_def, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
    Finset.mem_powerset]
  exact ⟨And.right, fun ⟨hc, hw⟩ ↦ ⟨⟨fun a ha ↦ Finset.mem_range.mpr (hw ▸ lt_pathWeight_add_one.1
    a ha), fun b hb ↦ Finset.mem_range.mpr (hw ▸ lt_pathWeight_add_one.2 b hb)⟩, hc, hw⟩⟩

/-- Nonnegative lattice paths of weight `k` and final height `h`. -/
@[expose] def nonnegPaths (k : ℕ) (h : ℤ) : Finset (Finset ℕ × Finset ℕ) :=
  (unrestrictedPaths k h).filter fun p ↦ IsNonnegPath p.1 p.2
/-- Definitional unfolding of `nonnegPaths`. -/
theorem nonnegPaths_def (k : ℕ) (h : ℤ) :
    nonnegPaths k h = (unrestrictedPaths k h).filter fun p ↦ IsNonnegPath p.1 p.2 := rfl
/-- Membership characterization for `nonnegPaths k h`. -/
@[simp, grind =] theorem mem_nonnegPaths_iff {k : ℕ} {h : ℤ} {p : Finset ℕ × Finset ℕ} :
    p ∈ nonnegPaths k h ↔
      IsNonnegPath p.1 p.2 ∧ (p.1.card : ℤ) - (p.2.card : ℤ) = h ∧ pathWeight p.1 p.2 = k := by
  rw [nonnegPaths_def, Finset.mem_filter, mem_unrestrictedPaths_iff]; tauto

/-- Dipping (not everywhere nonnegative) lattice paths of weight `k` and final height `h`. -/
@[expose] def dippingPaths (k : ℕ) (h : ℤ) : Finset (Finset ℕ × Finset ℕ) :=
  (unrestrictedPaths k h).filter fun p ↦ ¬ IsNonnegPath p.1 p.2
/-- Definitional unfolding of `dippingPaths`. -/
theorem dippingPaths_def (k : ℕ) (h : ℤ) :
    dippingPaths k h = (unrestrictedPaths k h).filter fun p ↦ ¬ IsNonnegPath p.1 p.2 := rfl
/-- Membership characterization for `dippingPaths k h`. -/
@[simp, grind =] theorem mem_dippingPaths_iff {k : ℕ} {h : ℤ} {p : Finset ℕ × Finset ℕ} :
    p ∈ dippingPaths k h ↔
      ¬ IsNonnegPath p.1 p.2 ∧ (p.1.card : ℤ) - (p.2.card : ℤ) = h ∧ pathWeight p.1 p.2 = k := by
  rw [dippingPaths_def, Finset.mem_filter, mem_unrestrictedPaths_iff]; tauto

/-- Every unrestricted path is either nonnegative or dipping. -/
theorem card_nonnegPaths_add_card_dippingPaths (k : ℕ) (h : ℤ) :
    (nonnegPaths k h).card + (dippingPaths k h).card = (unrestrictedPaths k h).card := by
  rw [nonnegPaths_def, dippingPaths_def]
  convert Finset.card_filter_add_card_filter_not
    (fun p : Finset ℕ × Finset ℕ ↦ IsNonnegPath p.1 p.2) (s := unrestrictedPaths k h)

/-- Equivalence between `InPPlus` partitions of `k` and nonnegative bridges of weight `k`. -/
noncomputable def inPPlusBridgesEquivNonnegPaths (k : ℕ) :
    {p : Nat.Partition k // InPPlus p} ≃ ↥(nonnegPaths k 0) where
  toFun p :=
    let μ := YoungDiagram.ofPartition p.1
    ⟨(μ.frobeniusTop, μ.frobeniusBot), by
      rw [mem_nonnegPaths_iff]
      refine ⟨inPPlusYD_iff_isNonnegPath.mp ((inPPlus_def p.1).mp p.2), by simp, ?_⟩
      have hcard : μ.frobeniusTop.card = μ.frobeniusBot.card := by simp
      rw [← card_ofFrobeniusSets_eq_pathWeight hcard, YoungDiagram.ofFrobeniusSets_frobenius]
      exact YoungDiagram.card_ofPartition p.1⟩
  invFun q :=
    have hcard : q.1.1.card = q.1.2.card := by have := (mem_nonnegPaths_iff.mp q.2).2.1; omega
    let μ := YoungDiagram.ofFrobeniusSets q.1.1 q.1.2 hcard
    have hμcard : μ.card = k := by
      rw [card_ofFrobeniusSets_eq_pathWeight]; exact (mem_nonnegPaths_iff.mp q.2).2.2
    ⟨μ.toPartition hμcard, by
      rw [inPPlus_def, YoungDiagram.ofPartition_toPartition]
      exact (inPPlusYD_ofFrobeniusSets_iff_isNonnegPath hcard).mpr (mem_nonnegPaths_iff.mp q.2).1⟩
  left_inv p := by ext1; apply YoungDiagram.ofPartition_injective; simp
  right_inv q := by ext1; simp

private theorem frobenius_inPPlusBridgesEquiv_symm {k : ℕ} (q : ↥(nonnegPaths k 0)) :
    (YoungDiagram.ofPartition ((inPPlusBridgesEquivNonnegPaths k).symm q).1).frobeniusTop = q.1.1 ∧
      (YoungDiagram.ofPartition ((inPPlusBridgesEquivNonnegPaths k).symm q).1).frobeniusBot =
        q.1.2 :=
  Prod.ext_iff.mp (congrArg Subtype.val ((inPPlusBridgesEquivNonnegPaths k).apply_symm_apply q))

private theorem pathHeight_reverse_excursions {A B S : Finset ℕ} (hSA : Disjoint S A)
    (hSB : S ⊆ B) (r : ℕ) :
    pathHeight (A ∪ S) (B \ S) r = pathHeight A B r + 2 * ((S.filter (r ≤ ·)).card : ℤ) := by
  have h1 : (A ∪ S).filter (r ≤ ·) = A.filter (r ≤ ·) ∪ S.filter (r ≤ ·) :=
    Finset.filter_union _ _ _
  have h2 : (B \ S).filter (r ≤ ·) = B.filter (r ≤ ·) \ S.filter (r ≤ ·) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  have hs : S.filter (r ≤ ·) ⊆ B.filter (r ≤ ·) := Finset.filter_subset_filter _ hSB
  rw [pathHeight_def, h1, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hSA.symm),
    h2, Finset.card_sdiff_of_subset hs, pathHeight_def]
  have := Finset.card_le_card hs; omega

private theorem pathWeight_reverse_excursions {A B S : Finset ℕ} (hSA : Disjoint S A)
    (hSB : S ⊆ B) : pathWeight (A ∪ S) (B \ S) = pathWeight A B := by
  rw [pathWeight_def, pathWeight_def, Finset.sum_union hSA.symm,
    Finset.card_union_of_disjoint hSA.symm, Finset.card_sdiff_of_subset hSB]
  have hBsum : ∑ x ∈ B \ S, x + ∑ x ∈ S, x = ∑ x ∈ B, x := Finset.sum_sdiff hSB
  have := Finset.card_le_card hSB; omega

private noncomputable def lastStepIdx (A B : Finset ℕ) (j : ℕ) : ℕ :=
  sInf {s : ℕ | pathHeight A B (s + 1) < 2 * (j : ℤ)}

private theorem lastStepIdx_spec {A B : Finset ℕ} {m j : ℕ}
    (hm : (A.card : ℤ) - (B.card : ℤ) = 2 * (m : ℤ)) (hj : 1 ≤ j) (hjm : j ≤ m) :
    let s := lastStepIdx A B j
    pathHeight A B (s + 1) = 2 * (j : ℤ) - 1 ∧ pathHeight A B s = 2 * (j : ℤ) ∧
      s ∈ A ∧ s ∉ B ∧ ∀ r : ℕ, r ≤ s → 2 * (j : ℤ) ≤ pathHeight A B r := by
  have hne : {s : ℕ | pathHeight A B (s + 1) < 2 * (j : ℤ)}.Nonempty := by
    refine ⟨(A ∪ B).sup id, ?_⟩
    change pathHeight A B ((A ∪ B).sup id + 1) < 2 * (j : ℤ)
    rw [pathHeight_eq_zero_of_sup_lt (Nat.lt_succ_self _)]; omega
  set s := lastStepIdx A B j
  have hs_lt : pathHeight A B (s + 1) < 2 * (j : ℤ) := Nat.sInf_mem hne
  have hr_ge : ∀ r < s, 2 * (j : ℤ) ≤ pathHeight A B (r + 1) := fun r hr ↦
    not_lt.mp fun hlt ↦ (Nat.sInf_le hlt).not_gt hr
  have hs_ge : 2 * (j : ℤ) ≤ pathHeight A B s := by
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · rw [h0, pathHeight_zero, hm]; omega
    · have h := hr_ge (s - 1) (by omega); rwa [Nat.sub_add_cancel hpos] at h
  have hstep := pathHeight_step A B s; have hbd := pathHeight_step_bounds A B s
  have h1 : pathHeight A B (s + 1) = 2 * (j : ℤ) - 1 := by omega
  have h2 : pathHeight A B s = 2 * (j : ℤ) := by omega
  have hAB : s ∈ A ∧ s ∉ B := by
    rw [h1, h2] at hstep; split_ifs at hstep with hsA hsB
    all_goals try omega
    exact ⟨hsA, hsB⟩
  refine ⟨h1, h2, hAB.1, hAB.2, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact hs_ge
  · rcases eq_or_ne r 0 with rfl | hr0
    · rw [pathHeight_zero, hm]; omega
    · have h'' := hr_ge (r - 1) (by omega); rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0)] at h''

private theorem lastStepIdx_strictAnti {A B : Finset ℕ} {m : ℕ}
    (hm : (A.card : ℤ) - (B.card : ℤ) = 2 * (m : ℤ)) {j₁ j₂ : ℕ} (h1 : 1 ≤ j₁) (h12 : j₁ < j₂)
    (h2m : j₂ ≤ m) : lastStepIdx A B j₂ < lastStepIdx A B j₁ := by
  have hsp₁ := lastStepIdx_spec hm h1 (by omega); have hsp₂ := lastStepIdx_spec hm (by omega) h2m
  have hle : lastStepIdx A B j₂ ≤ lastStepIdx A B j₁ :=
    Nat.sInf_le (show pathHeight A B (lastStepIdx A B j₁ + 1) < 2 * (j₂ : ℤ) by
      have := hsp₁.1; omega)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hs1 := hsp₁.1; have hs2 := hsp₂.1; rw [heq] at hs2; omega

private noncomputable def recoverFlippedSet (A B : Finset ℕ) (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 m).image (lastStepIdx A B)

private theorem recoverFlippedSet_props {A B : Finset ℕ} (hnn : IsNonnegPath A B) {m : ℕ}
    (hm : (A.card : ℤ) - (B.card : ℤ) = 2 * (m : ℤ)) :
    let S := recoverFlippedSet A B m
    S.card = m ∧ S ⊆ A ∧ Disjoint S B ∧ IsNonnegPath (A \ S) (B ∪ S) ∧
      ((A \ S).card : ℤ) = ((B ∪ S).card : ℤ) ∧ pathWeight (A \ S) (B ∪ S) = pathWeight A B ∧
      S ⊆ excursionEnds (A \ S) (B ∪ S) := by
  set S := recoverFlippedSet A B m
  have hinj : Set.InjOn (lastStepIdx A B) (Finset.Icc 1 m : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hlt
    · exact absurd heq.symm (lastStepIdx_strictAnti hm hj₁.1 hlt hj₂.2).ne
    · rfl
    · exact absurd heq (lastStepIdx_strictAnti hm hj₂.1 hlt hj₁.2).ne
  have hanti : ∀ {j₁ j₂}, 1 ≤ j₁ → j₁ ≤ m → 1 ≤ j₂ → j₂ ≤ m →
      (lastStepIdx A B j₁ ≤ lastStepIdx A B j₂ ↔ j₂ ≤ j₁) := fun hj₁1 hj₁m hj₂1 hj₂m ↦
    ⟨fun hle ↦ not_lt.mp fun hlt ↦ (lastStepIdx_strictAnti hm hj₁1 hlt hj₂m).not_ge hle, fun hle ↦
      (eq_or_lt_of_le hle).elim (fun h ↦ h ▸ le_rfl) fun h ↦
        (lastStepIdx_strictAnti hm hj₂1 h hj₁m).le⟩
  have hcard : S.card = m := by
    dsimp only [S, recoverFlippedSet]; rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
  have hSA : S ⊆ A := fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact (lastStepIdx_spec hm (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).2.2.1
  have hSB : Disjoint S B := Finset.disjoint_left.mpr fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact (lastStepIdx_spec hm (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).2.2.2.1
  have hcardEq : ((A \ S).card : ℤ) = ((B ∪ S).card : ℤ) := by
    rw [Finset.card_sdiff_of_subset hSA, Finset.card_union_of_disjoint hSB.symm]
    have := Finset.card_le_card hSA; omega
  have hw : pathWeight (A \ S) (B ∪ S) = pathWeight A B := by
    have h := pathWeight_reverse_excursions (A := A \ S) (B := B ∪ S) (S := S)
      disjoint_sdiff_self_right Finset.subset_union_right
    rw [Finset.sdiff_union_of_subset hSA, Finset.union_sdiff_cancel_right hSB.symm] at h
    exact h.symm
  have hph (r : ℕ) :
      pathHeight (A \ S) (B ∪ S) r = pathHeight A B r - 2 * ((S.filter (r ≤ ·)).card : ℤ) := by
    have h := pathHeight_reverse_excursions (A := A \ S) (B := B ∪ S) (S := S)
      disjoint_sdiff_self_right Finset.subset_union_right r
    rw [Finset.sdiff_union_of_subset hSA, Finset.union_sdiff_cancel_right hSB.symm] at h; omega
  have hnonneg : IsNonnegPath (A \ S) (B ∪ S) := fun r ↦ by
    rw [hph]; set c := (S.filter (r ≤ ·)).card
    rcases Nat.eq_zero_or_pos c with hc0 | hcpos
    · rw [hc0]; have := hnn r; omega
    · have hc_le : c ≤ m := (Finset.card_le_card (Finset.filter_subset _ _)).trans hcard.le
      have hrc : r ≤ lastStepIdx A B c := by
        by_contra! hlt
        have hsub : S.filter (r ≤ ·) ⊆ (Finset.Ico 1 c).image (lastStepIdx A B) := by
          intro x hx; rw [Finset.mem_filter] at hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx.1
          rw [Finset.mem_Icc] at hi
          refine Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨hi.1, not_le.mp fun hci ↦ ?_⟩, rfl⟩
          exact (lt_of_le_of_lt ((hanti hi.1 hi.2 hcpos hc_le).mpr hci) hlt).not_ge hx.2
        have hcle := (Finset.card_le_card hsub).trans Finset.card_image_le
        rw [Nat.card_Ico] at hcle; omega
      have hge := (lastStepIdx_spec hm hcpos hc_le).2.2.2.2 r hrc; omega
  have hS_exc : S ⊆ excursionEnds (A \ S) (B ∪ S) := fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    set sj := lastStepIdx A B j; have hsp := lastStepIdx_spec hm hj1 hjm
    have hfilt_eq : S.filter (sj ≤ ·) = (Finset.Icc 1 j).image (lastStepIdx A B) := by
      dsimp only [S, recoverFlippedSet]; rw [Finset.filter_image]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_Icc]; constructor
      · rintro ⟨⟨hi1, him⟩, hle⟩; exact ⟨hi1, (hanti hj1 hjm hi1 him).mp hle⟩
      · rintro ⟨hi1, hij⟩
        exact ⟨⟨hi1, hij.trans hjm⟩, (hanti hj1 hjm hi1 (hij.trans hjm)).mpr hij⟩
    have hfilt_succ : S.filter (sj + 1 ≤ ·) = (Finset.Ico 1 j).image (lastStepIdx A B) := by
      dsimp only [S, recoverFlippedSet]; rw [Finset.filter_image]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; constructor
      · rintro ⟨⟨hi1, him⟩, hle⟩
        refine ⟨hi1, not_le.mp fun hij ↦ ?_⟩
        have hle' : lastStepIdx A B i ≤ sj := (hanti hi1 him hj1 hjm).mpr hij
        omega
      · rintro ⟨hi1, hij⟩
        exact ⟨⟨hi1, hij.le.trans hjm⟩, lastStepIdx_strictAnti hm hi1 hij hjm⟩
    have hcard_eq : (S.filter (sj ≤ ·)).card = j := by
      rw [hfilt_eq, Finset.card_image_of_injOn (hinj.mono (Finset.Icc_subset_Icc_right hjm)),
        Nat.card_Icc]; omega
    have hcard_succ : (S.filter (sj + 1 ≤ ·)).card = j - 1 := by
      have hsub_ico : (Finset.Ico 1 j : Set ℕ) ⊆ (Finset.Icc 1 m : Set ℕ) := by
        intro z hz; simp only [Finset.mem_coe, Finset.mem_Ico, Finset.mem_Icc] at hz ⊢; omega
      rw [hfilt_succ, Finset.card_image_of_injOn (hinj.mono hsub_ico), Nat.card_Ico]
    rw [mem_excursionEnds_iff, hph (lastStepIdx A B j), hph (lastStepIdx A B j + 1), hcard_eq,
      hcard_succ]
    have h1 : pathHeight A B (lastStepIdx A B j + 1) = 2 * (j : ℤ) - 1 := hsp.1
    have h2 : pathHeight A B (lastStepIdx A B j) = 2 * (j : ℤ) := hsp.2.1
    omega
  exact ⟨hcard, hSA, hSB, hnonneg, hcardEq, hw, hS_exc⟩

private theorem recoverFlippedSet_reverse {A B S : Finset ℕ} (hnn : IsNonnegPath A B)
    (hcardEq : A.card = B.card) (hS : S ⊆ excursionEnds A B) {m : ℕ} (hm : S.card = m) :
    recoverFlippedSet (A ∪ S) (B \ S) m = S := by
  have hDisj := Finset.disjoint_left.mpr fun s hs ↦ (mem_sdiff_of_mem_excursionEnds (hS hs)).2.1
  have hSub : S ⊆ B := fun s hs ↦ (mem_sdiff_of_mem_excursionEnds (hS hs)).1
  have hnn' : IsNonnegPath (A ∪ S) (B \ S) := fun r ↦ by
    rw [pathHeight_reverse_excursions hDisj hSub]; have := hnn r; omega
  have hm' : ((A ∪ S).card : ℤ) - ((B \ S).card : ℤ) = 2 * (m : ℤ) := by
    rw [Finset.card_union_of_disjoint hDisj.symm, Finset.card_sdiff_of_subset hSub]
    have hle := Finset.card_le_card hSub; rw [hm] at hle ⊢; omega
  have hcard_rec := (recoverFlippedSet_props hnn' hm').1
  refine (Finset.eq_of_subset_of_card_le (fun s hs ↦ ?_) (by omega)).symm
  set j := (S.filter (s ≤ ·)).card
  have hj1 : 1 ≤ j := Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, le_rfl⟩⟩
  have hjm : j ≤ m := hm ▸ Finset.card_le_card (Finset.filter_subset _ _)
  have hs_one := (mem_sdiff_of_mem_excursionEnds (hS hs)).2.2
  have hfilter_succ : (S.filter (s + 1 ≤ ·)).card + 1 = j := by
    have heq : insert s (S.filter (s + 1 ≤ ·)) = S.filter (s ≤ ·) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_filter]; constructor
      · rintro (rfl | ⟨hx, hle⟩); exacts [⟨hs, le_rfl⟩, ⟨hx, by omega⟩]
      · rintro ⟨hx, hle⟩; rcases eq_or_lt_of_le hle with rfl | hlt
        exacts [Or.inl rfl, Or.inr ⟨hx, hlt⟩]
    rw [← Finset.card_insert_of_notMem (by simp : s ∉ S.filter (s + 1 ≤ ·)), heq]
  have hs_lt : pathHeight (A ∪ S) (B \ S) (s + 1) < 2 * (j : ℤ) := by
    rw [pathHeight_reverse_excursions hDisj hSub, hs_one]; omega
  have hfind : lastStepIdx (A ∪ S) (B \ S) j = s := by
    refine le_antisymm (Nat.sInf_le hs_lt) (not_lt.mp fun hlt ↦ ?_)
    have hr_ge :
        2 * (j : ℤ) ≤ pathHeight (A ∪ S) (B \ S) (lastStepIdx (A ∪ S) (B \ S) j + 1) := by
      rw [pathHeight_reverse_excursions hDisj hSub]
      have hle := Finset.card_le_card (Finset.monotone_filter_right S fun x _ hx ↦ by
        omega : S.filter (s ≤ ·) ⊆ S.filter (lastStepIdx (A ∪ S) (B \ S) j + 1 ≤ ·))
      have := hnn (lastStepIdx (A ∪ S) (B \ S) j + 1); omega
    have hinf_lt :
        pathHeight (A ∪ S) (B \ S) (lastStepIdx (A ∪ S) (B \ S) j + 1) < 2 * (j : ℤ) :=
      Nat.sInf_mem (s := {r : ℕ | pathHeight (A ∪ S) (B \ S) (r + 1) < 2 * (j : ℤ)}) ⟨s, hs_lt⟩
    exact hr_ge.not_gt hinf_lt
  exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjm⟩, hfind⟩

private noncomputable def bridgeExcursionToFun (k m : ℕ)
    (x : Σ b : ↥(nonnegPaths k 0), ↥((excursionEnds b.1.1 b.1.2).powersetCard m)) :
    ↥(nonnegPaths k (2 * (m : ℤ))) :=
  have hS_sub := (Finset.mem_powersetCard.mp x.2.2).1
  have hDisj : Disjoint x.2.1 x.1.1.1 :=
    Finset.disjoint_left.mpr fun s hs ↦ (mem_sdiff_of_mem_excursionEnds (hS_sub hs)).2.1
  have hSub : x.2.1 ⊆ x.1.1.2 := fun s hs ↦ (mem_sdiff_of_mem_excursionEnds (hS_sub hs)).1
  have hb := mem_nonnegPaths_iff.mp x.1.2
  have hS_card : x.2.1.card = m := (Finset.mem_powersetCard.mp x.2.2).2
  have hS_le : x.2.1.card ≤ x.1.1.2.card := Finset.card_le_card hSub
  ⟨(x.1.1.1 ∪ x.2.1, x.1.1.2 \ x.2.1), by
    rw [mem_nonnegPaths_iff]
    refine ⟨fun r ↦ ?_, ?_, (pathWeight_reverse_excursions hDisj hSub).trans hb.2.2⟩
    · dsimp only; rw [pathHeight_reverse_excursions hDisj hSub]; have := hb.1 r; omega
    · dsimp only; rw [Finset.card_union_of_disjoint hDisj.symm, Finset.card_sdiff_of_subset hSub]
      have := hb.2.1; omega⟩

private noncomputable def bridgeExcursionInvFun (k m : ℕ)
    (q : ↥(nonnegPaths k (2 * (m : ℤ)))) :
    Σ b : ↥(nonnegPaths k 0), ↥((excursionEnds b.1.1 b.1.2).powersetCard m) :=
  have hq := mem_nonnegPaths_iff.mp q.2
  have hprops := recoverFlippedSet_props hq.1 hq.2.1
  ⟨⟨(q.1.1 \ recoverFlippedSet q.1.1 q.1.2 m, q.1.2 ∪ recoverFlippedSet q.1.1 q.1.2 m), by
    rw [mem_nonnegPaths_iff]
    have hc : ((q.1.1 \ recoverFlippedSet q.1.1 q.1.2 m).card : ℤ) =
        ((q.1.2 ∪ recoverFlippedSet q.1.1 q.1.2 m).card : ℤ) := hprops.2.2.2.2.1
    exact ⟨hprops.2.2.2.1, by dsimp only; omega, hprops.2.2.2.2.2.1.trans hq.2.2⟩⟩,
    ⟨recoverFlippedSet q.1.1 q.1.2 m,
      Finset.mem_powersetCard.mpr ⟨hprops.2.2.2.2.2.2, hprops.1⟩⟩⟩

private theorem bridgeExcursion_left_inv (k m : ℕ) :
    Function.LeftInverse (bridgeExcursionInvFun k m) (bridgeExcursionToFun k m) := by
  rintro ⟨b, ⟨S, hS⟩⟩; obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hS
  have hb := mem_nonnegPaths_iff.mp b.2
  have hrec : recoverFlippedSet (b.1.1 ∪ S) (b.1.2 \ S) m = S :=
    recoverFlippedSet_reverse hb.1 (by have := hb.2.1; omega) hS_sub hS_card
  have hDisj : Disjoint S b.1.1 :=
    Finset.disjoint_left.mpr fun s hs ↦ (mem_sdiff_of_mem_excursionEnds (hS_sub hs)).2.1
  have hSub : S ⊆ b.1.2 := fun s hs ↦ (mem_sdiff_of_mem_excursionEnds (hS_sub hs)).1
  have hb_eq : (bridgeExcursionInvFun k m (bridgeExcursionToFun k m ⟨b, ⟨S, hS⟩⟩)).1 = b := by
    apply Subtype.ext; dsimp only [bridgeExcursionInvFun, bridgeExcursionToFun]
    rw [hrec]
    exact Prod.ext (Finset.union_sdiff_cancel_right hDisj.symm)
      (Finset.sdiff_union_of_subset hSub)
  refine Sigma.ext hb_eq ?_
  rw [Subtype.heq_iff_coe_eq (fun _ ↦ by rw [hb_eq])]
  dsimp only [bridgeExcursionInvFun, bridgeExcursionToFun]; exact hrec

private theorem bridgeExcursion_right_inv (k m : ℕ) :
    Function.RightInverse (bridgeExcursionInvFun k m) (bridgeExcursionToFun k m) := by
  intro q; have hq := mem_nonnegPaths_iff.mp q.2
  have hprops := recoverFlippedSet_props hq.1 hq.2.1
  apply Subtype.ext; dsimp only [bridgeExcursionInvFun, bridgeExcursionToFun]
  exact Prod.ext (Finset.sdiff_union_of_subset hprops.2.1)
    (Finset.union_sdiff_cancel_right hprops.2.2.1.symm)

private noncomputable def bridgeExcursionReversalEquiv (k m : ℕ) :
    (Σ b : ↥(nonnegPaths k 0), ↥((excursionEnds b.1.1 b.1.2).powersetCard m)) ≃
      ↥(nonnegPaths k (2 * (m : ℤ))) where
  toFun := bridgeExcursionToFun k m
  invFun := bridgeExcursionInvFun k m
  left_inv := bridgeExcursion_left_inv k m
  right_inv := bridgeExcursion_right_inv k m

/-- Weight-preserving **excursion-reversal bijection**: choosing `m` primitive positive
excursions of a `InPPlus` partition of `k` and reversing their final down-steps corresponds
bijectively to nonnegative lattice paths of weight `k` ending at height `2 * m`. -/
noncomputable def excursionReversalEquiv (k m : ℕ) :
    (Σ p : {p : Nat.Partition k // InPPlus p},
        ↥((excursionEnds (YoungDiagram.ofPartition p.1).frobeniusTop
          (YoungDiagram.ofPartition p.1).frobeniusBot).powersetCard m)) ≃
      ↥(nonnegPaths k (2 * (m : ℤ))) :=
  (Equiv.sigmaCongr (inPPlusBridgesEquivNonnegPaths k) fun _ ↦ Equiv.refl _).trans
    (bridgeExcursionReversalEquiv k m)

/-- Counting nonnegative lattice paths of weight `k` ending at height `2 * m` via `InPPlus`
partitions and binomial moments of `kappa`. -/
theorem card_nonnegPaths_eq_sum_choose (k m : ℕ) :
    (nonnegPaths k (2 * (m : ℤ))).card =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition k)).filter InPPlus, (kappa p).choose m := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (excursionReversalEquiv k m), Fintype.card_sigma]
  refine Finset.sum_bij (fun p _ ↦ p.1) (by simp) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩) fun p _ ↦ ?_
  rw [Fintype.card_coe, Finset.card_powersetCard, kappa_eq_card_excursionEnds p.2]

/-! ### Jacobi Triple Product Enumeration (`eq:triple-path`) and Reflection Principle -/

private theorem tri_add_pred (n : ℕ) : n * (n - 1) / 2 + n = n * (n + 1) / 2 := by
  cases n with | zero => rfl | succ k =>
    rw [show k + 1 - 1 = k by omega, show (k + 1) * (k + 2) = (k + 1) * k + 2 * (k + 1) by ring]
    omega

private theorem tri_add_tri_pred (n : ℕ) : n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
  cases n with | zero => rfl | succ k =>
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
    rw [show k + 1 - 1 = k by omega, show (k + 1) * k = t + t by linarith,
      show (k + 1) * (k + 2) = (t + k + 1) + (t + k + 1) by linarith]
    have : (k + 1) ^ 2 = t + t + k + 1 := by nlinarith
    omega

private theorem jacobiTerm_laurent_X (R : Type*) [CommRing R] (r : ℤ) :
    QAnalogue.jacobiTerm
        (PowerSeries.C (LaurentPolynomial.T 1 : LaurentPolynomial R) * PowerSeries.X)
        (PowerSeries.C (LaurentPolynomial.T (-1) : LaurentPolynomial R) * PowerSeries.X) r =
      PowerSeries.C (LaurentPolynomial.T r : LaurentPolynomial R) *
        PowerSeries.X ^ (r.natAbs ^ 2) := by
  have hCmul (u v : ℤ) (e1 e2 : ℕ) :
      (PowerSeries.C (LaurentPolynomial.T u : LaurentPolynomial R) * PowerSeries.X ^ e1) *
        (PowerSeries.C (LaurentPolynomial.T v : LaurentPolynomial R) * PowerSeries.X ^ e2) =
      PowerSeries.C (LaurentPolynomial.T (u + v) : LaurentPolynomial R) *
        PowerSeries.X ^ (e1 + e2) := by
    rw [LaurentPolynomial.T_add, map_mul]; ring
  cases r with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, Int.natAbs_natCast, mul_pow, mul_pow,
      ← map_pow, ← map_pow, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, hCmul,
      tri_add_tri_pred]
    congr 3; have := tri_add_pred n; omega
  | negSucc n =>
    rw [QAnalogue.jacobiTerm_negSucc, Int.natAbs_negSucc, mul_pow, mul_pow, ← map_pow, ← map_pow,
      LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, hCmul]
    have h1 := tri_add_pred (n + 1); have h2 := tri_add_tri_pred (n + 1)
    rw [show n + 1 - 1 = n by omega, show n + 1 + 1 = n + 2 by ring,
      Nat.mul_comm (n + 1) n] at h1 h2
    rw [show n * (n + 1) / 2 + (n + 1) * (n + 2) / 2 = (n + 1) ^ 2 by omega]
    congr 3; change ((n * (n + 1) / 2 : ℕ) : ℤ) * 1 +
      (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) * (-1) = -((n + 1 : ℕ) : ℤ); omega

/-- **Jacobi triple product enumeration of Frobenius lattice paths (`eq:triple-path`)** in
`(LaurentPolynomial R)⟦X⟧` (`X` marks `q^{1/2}`, `T 1` marks `x`). -/
theorem triple_path_tprod (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)] :
    (∏' j : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T 1 : LaurentPolynomial R) *
        PowerSeries.X ^ (2 * j + 1))) *
      (∏' j : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T (-1) : LaurentPolynomial R) *
        PowerSeries.X ^ (2 * j + 1))) =
    PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries (LaurentPolynomial R)) *
      ∑' r : ℤ, PowerSeries.C (LaurentPolynomial.T r : LaurentPolynomial R) *
        PowerSeries.X ^ (r.natAbs ^ 2) := by
  let a : (LaurentPolynomial R)⟦X⟧ := PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X
  let b : (LaurentPolynomial R)⟦X⟧ := PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X
  have hab : a * b = PowerSeries.X ^ 2 := by
    calc a * b = PowerSeries.C (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) *
          PowerSeries.X ^ 2 := by simp only [a, b, map_mul]; ring
      _ = PowerSeries.X ^ 2 := by rw [← LaurentPolynomial.T_add]; simp
  have hjtp := PowerSeries.jacobi_triple_product (a := a) (b := b) (by simp [a]) (by simp [b])
  have hexp : PowerSeries.expand 2 (NeZero.ne 2)
      (PowerSeries.pentagonalSeries (LaurentPolynomial R)) =
      ∏' j : ℕ, (1 - (a * b) ^ (j + 1)) := by
    rw [← PowerSeries.WithPiTopology.tprod_one_sub_X_pow (R := LaurentPolynomial R),
      PowerSeries.expand_tprod
        (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow (LaurentPolynomial R)) 2
        (NeZero.ne 2)]
    congr 1; ext1 j; rw [map_sub, map_one, map_pow, PowerSeries.expand_X, hab]
  have hL : (∏' j : ℕ, (1 + a * (a * b) ^ j)) = ∏' j : ℕ, (1 + PowerSeries.C
      (LaurentPolynomial.T 1 : LaurentPolynomial R) * PowerSeries.X ^ (2 * j + 1)) := by
    congr 1; ext1 j; rw [hab]; simp only [a]; ring
  have hR : (∏' j : ℕ, (1 + b * (a * b) ^ j)) = ∏' j : ℕ, (1 + PowerSeries.C
      (LaurentPolynomial.T (-1) : LaurentPolynomial R) * PowerSeries.X ^ (2 * j + 1)) := by
    congr 1; ext1 j; rw [hab]; simp only [b]; ring
  rw [← hexp, hL, hR, tsum_congr fun r ↦ jacobiTerm_laurent_X R r] at hjtp
  set P := PowerSeries.expand 2 (NeZero.ne 2)
    (Nat.Partition.partitionSeries (LaurentPolynomial R))
  set E := PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries (LaurentPolynomial R))
  set L := ∏' j : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T 1 : LaurentPolynomial R) *
    PowerSeries.X ^ (2 * j + 1))
  set Rprod := ∏' j : ℕ, (1 + PowerSeries.C (LaurentPolynomial.T (-1) : LaurentPolynomial R) *
    PowerSeries.X ^ (2 * j + 1))
  have hinv : P * E = 1 := by
    dsimp only [P, E]; rw [← map_mul, Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one]
  calc L * Rprod = (P * E) * (L * Rprod) := by rw [hinv, one_mul]
    _ = P * (E * L * Rprod) := by ring
    _ = _ := by rw [hjtp]

private lemma hasProd_one_add_T_X_pow (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] (c : ℤ) :
    let g : ℕ → (LaurentPolynomial R)⟦X⟧ := fun j ↦
      1 + PowerSeries.C (LaurentPolynomial.T c : LaurentPolynomial R) * PowerSeries.X ^ (2 * j + 1)
    HasProd g (PowerSeries.mk fun n ↦ PowerSeries.coeff n (∏ i ∈ Finset.range (n + 1), g i)) := by
  intro g; refine PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun n ↦ Finset.range (n + 1)) fun n i hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi; rw [add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by omega)) _

private lemma coeff_tprod_one_add_T_X_pow (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)] (c : ℤ)
    {r N : ℕ} (hr : r ≤ 2 * N) :
    PowerSeries.coeff r (∏' j : ℕ,
        (1 + PowerSeries.C (LaurentPolynomial.T c : LaurentPolynomial R) *
          PowerSeries.X ^ (2 * j + 1))) =
      PowerSeries.coeff r (∏ j ∈ Finset.range N,
        (1 + PowerSeries.C (LaurentPolynomial.T c : LaurentPolynomial R) *
          PowerSeries.X ^ (2 * j + 1))) := by
  let g : ℕ → (LaurentPolynomial R)⟦X⟧ := fun j ↦
    1 + PowerSeries.C (LaurentPolynomial.T c : LaurentPolynomial R) * PowerSeries.X ^ (2 * j + 1)
  change PowerSeries.coeff r (∏' j : ℕ, g j) = PowerSeries.coeff r (∏ j ∈ Finset.range N, g j)
  rw [(hasProd_one_add_T_X_pow R c).tprod_eq, PowerSeries.coeff_mk]
  rcases le_or_gt (r + 1) N with hle | hgt
  · refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (g := g)
      (Finset.range_mono hle) fun i hi ↦ ?_).symm
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
    dsimp only [g]; rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by omega)) _
  · refine PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (g := g)
      (Finset.range_mono hgt.le) fun i hi ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
    dsimp only [g]; rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by omega)) _

/-- Combined single-product form of `triple_path_tprod`. -/
theorem triple_path_single_tprod (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)] :
    (∏' j : ℕ,
        (1 + PowerSeries.C (LaurentPolynomial.T 1 : LaurentPolynomial R) *
          PowerSeries.X ^ (2 * j + 1)) *
        (1 + PowerSeries.C (LaurentPolynomial.T (-1) : LaurentPolynomial R) *
          PowerSeries.X ^ (2 * j + 1))) =
      PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries (LaurentPolynomial R)) *
        ∑' r : ℤ, PowerSeries.C (LaurentPolynomial.T r : LaurentPolynomial R) *
          PowerSeries.X ^ (r.natAbs ^ 2) := by
  let g1 : ℕ → (LaurentPolynomial R)⟦X⟧ := fun j ↦
    1 + PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X ^ (2 * j + 1)
  let g2 : ℕ → (LaurentPolynomial R)⟦X⟧ := fun j ↦
    1 + PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X ^ (2 * j + 1)
  have h12 : HasProd (fun j ↦ g1 j * g2 j)
      (PowerSeries.mk fun n ↦ PowerSeries.coeff n (∏ i ∈ Finset.range (n + 1), (g1 i * g2 i))) := by
    refine PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
      (fun n ↦ Finset.range (n + 1)) fun n i hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [show g1 i * g2 i - 1 = (PowerSeries.C (LaurentPolynomial.T 1 : LaurentPolynomial R) +
        PowerSeries.C (LaurentPolynomial.T (-1))) * PowerSeries.X ^ (2 * i + 1) +
      (PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.C (LaurentPolynomial.T (-1))) *
        PowerSeries.X ^ (4 * i + 2) by simp only [g1, g2]; ring]
    exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by omega)) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by omega)) _)
  have heq : (∏' j : ℕ, g1 j * g2 j) = (∏' j : ℕ, g1 j) * (∏' j : ℕ, g2 j) := by
    rw [h12.tprod_eq]; refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_mk, Finset.prod_mul_distrib]
    simp only [PowerSeries.coeff_mul]; refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij; congr 1
    · exact (coeff_tprod_one_add_T_X_pow R 1 (by omega : ij.1 ≤ 2 * (n + 1))).symm
    · exact (coeff_tprod_one_add_T_X_pow R (-1) (by omega : ij.2 ≤ 2 * (n + 1))).symm
  rw [heq]; exact triple_path_tprod R

private lemma prod_one_add_C_T_mul_X_pow (N : ℕ) (m : ℤ) :
    ∏ j ∈ Finset.range N, (1 + PowerSeries.C (LaurentPolynomial.T m : LaurentPolynomial ℤ) *
        PowerSeries.X ^ (2 * j + 1)) =
      ∑ A ∈ (Finset.range N).powerset,
        PowerSeries.C (LaurentPolynomial.T ((A.card : ℤ) * m) : LaurentPolynomial ℤ) *
          PowerSeries.X ^ (2 * (∑ a ∈ A, a) + A.card) := by
  rw [Finset.prod_one_add]; refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← map_pow,
    LaurentPolynomial.T_pow]
  congr 2; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]

private lemma coeff_jacobi_laurent_X_tsum (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)] {j B : ℕ}
    (hj : j ≤ B) :
    PowerSeries.coeff j (∑' r : ℤ, PowerSeries.C (LaurentPolynomial.T r : LaurentPolynomial R) *
        PowerSeries.X ^ (r.natAbs ^ 2)) =
      PowerSeries.coeff j (∑ r ∈ Finset.Icc (-(B : ℤ)) B,
        PowerSeries.C (LaurentPolynomial.T r : LaurentPolynomial R) *
          PowerSeries.X ^ (r.natAbs ^ 2)) := by
  have hj_eq : (∑' r : ℤ, PowerSeries.C (LaurentPolynomial.T r : LaurentPolynomial R) *
      PowerSeries.X ^ (r.natAbs ^ 2)) = ∑' r : ℤ, QAnalogue.jacobiTerm
      (PowerSeries.C (LaurentPolynomial.T 1 : LaurentPolynomial R) * PowerSeries.X)
      (PowerSeries.C (LaurentPolynomial.T (-1) : LaurentPolynomial R) * PowerSeries.X) r :=
    tsum_congr fun r ↦ (jacobiTerm_laurent_X R r).symm
  rw [hj_eq, PowerSeries.coeff_tsum_jacobiTerm (by simp) (by simp),
    Finset.sum_congr rfl fun r _ ↦ jacobiTerm_laurent_X R r, map_sum, map_sum]
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun r _ hrj ↦ ?_
  rw [Finset.mem_Icc] at hrj
  have hsq : j < r.natAbs ^ 2 := lt_of_lt_of_le (by omega) (Nat.le_self_pow two_ne_zero _)
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]

private lemma coeff_sum_apply {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial ℤ) (a : ℤ) :
    (∑ i ∈ s, f i).coeff a = ∑ i ∈ s, (f i).coeff a := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

/-- Exact enumeration of `unrestrictedPaths k (2 * m)` via the Jacobi triple product. -/
theorem card_unrestrictedPaths (k m : ℕ) :
    (unrestrictedPaths k (2 * (m : ℤ))).card =
      if 2 * m ^ 2 ≤ k then Fintype.card (Nat.Partition (k - 2 * m ^ 2)) else 0 := by
  let _ : TopologicalSpace (LaurentPolynomial ℤ) := ⊥
  have _ : DiscreteTopology (LaurentPolynomial ℤ) := ⟨rfl⟩
  let g (c : ℤ) (j : ℕ) : (LaurentPolynomial ℤ)⟦X⟧ :=
    1 + PowerSeries.C (LaurentPolynomial.T c) * PowerSeries.X ^ (2 * j + 1)
  let P2 : (LaurentPolynomial ℤ)⟦X⟧ :=
    PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries (LaurentPolynomial ℤ))
  let Jt (r : ℤ) : (LaurentPolynomial ℤ)⟦X⟧ :=
    PowerSeries.C (LaurentPolynomial.T r) * PowerSeries.X ^ (r.natAbs ^ 2)
  have htp := congrArg (fun f : (LaurentPolynomial ℤ)⟦X⟧ ↦
    (PowerSeries.coeff (2 * k) f).coeff (2 * (m : ℤ))) (triple_path_tprod ℤ)
  have hLHS : (PowerSeries.coeff (2 * k) ((∏' j : ℕ, g 1 j) * (∏' j : ℕ, g (-1) j))).coeff
      (2 * (m : ℤ)) = ((unrestrictedPaths k (2 * (m : ℤ))).card : ℤ) := by
    have hprod : PowerSeries.coeff (2 * k) ((∏' j : ℕ, g 1 j) * (∏' j : ℕ, g (-1) j)) =
        PowerSeries.coeff (2 * k)
          ((∏ j ∈ Finset.range (k + 1), g 1 j) * (∏ j ∈ Finset.range (k + 1), g (-1) j)) := by
      simp only [PowerSeries.coeff_mul]; refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      rw [coeff_tprod_one_add_T_X_pow ℤ 1 (by omega : ij.1 ≤ 2 * (k + 1)),
        coeff_tprod_one_add_T_X_pow ℤ (-1) (by omega : ij.2 ≤ 2 * (k + 1))]
    rw [hprod, prod_one_add_C_T_mul_X_pow (k + 1) 1, prod_one_add_C_T_mul_X_pow (k + 1) (-1),
      Finset.sum_mul_sum, ← Finset.sum_product', map_sum]
    have hct : ∀ p ∈ (Finset.range (k + 1)).powerset ×ˢ (Finset.range (k + 1)).powerset,
        PowerSeries.coeff (2 * k)
          ((PowerSeries.C (LaurentPolynomial.T ((p.1.card : ℤ) * 1) : LaurentPolynomial ℤ) *
              PowerSeries.X ^ (2 * (∑ a ∈ p.1, a) + p.1.card)) *
            (PowerSeries.C (LaurentPolynomial.T ((p.2.card : ℤ) * (-1)) : LaurentPolynomial ℤ) *
              PowerSeries.X ^ (2 * (∑ b ∈ p.2, b) + p.2.card))) =
          if 2 * k = 2 * (∑ a ∈ p.1, a + ∑ b ∈ p.2, b) + p.1.card + p.2.card then
            LaurentPolynomial.T ((p.1.card : ℤ) - (p.2.card : ℤ)) else 0 := fun p _ ↦ by
      have hmul :
          (PowerSeries.C (LaurentPolynomial.T ((p.1.card : ℤ) * 1) : LaurentPolynomial ℤ) *
              PowerSeries.X ^ (2 * (∑ a ∈ p.1, a) + p.1.card)) *
            (PowerSeries.C (LaurentPolynomial.T ((p.2.card : ℤ) * (-1)) : LaurentPolynomial ℤ) *
              PowerSeries.X ^ (2 * (∑ b ∈ p.2, b) + p.2.card)) =
          PowerSeries.C (LaurentPolynomial.T ((p.1.card : ℤ) - (p.2.card : ℤ)) :
            LaurentPolynomial ℤ) *
            PowerSeries.X ^ (2 * (∑ a ∈ p.1, a + ∑ b ∈ p.2, b) + p.1.card + p.2.card) := by
        rw [show (p.1.card : ℤ) - (p.2.card : ℤ) = (p.1.card : ℤ) * 1 + (p.2.card : ℤ) * (-1) by
          ring, LaurentPolynomial.T_add, map_mul,
          show 2 * (∑ a ∈ p.1, a + ∑ b ∈ p.2, b) + p.1.card + p.2.card =
            (2 * (∑ a ∈ p.1, a) + p.1.card) + (2 * (∑ b ∈ p.2, b) + p.2.card) by ring, pow_add]
        ring
      rw [hmul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hct, coeff_sum_apply]
    have hev : (∑ p ∈ (Finset.range (k + 1)).powerset ×ˢ (Finset.range (k + 1)).powerset,
          (if 2 * k = 2 * (∑ a ∈ p.1, a + ∑ b ∈ p.2, b) + p.1.card + p.2.card then
            (LaurentPolynomial.T ((p.1.card : ℤ) - (p.2.card : ℤ)) : LaurentPolynomial ℤ)
          else 0).coeff (2 * (m : ℤ))) = ∑ _p ∈ unrestrictedPaths k (2 * (m : ℤ)), (1 : ℤ) := by
      rw [unrestrictedPaths_def, Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hw : 2 * k = 2 * (∑ a ∈ p.1, a + ∑ b ∈ p.2, b) + p.1.card + p.2.card
      · simp only [hw, ↓reduceIte, LaurentPolynomial.T_apply]
        by_cases hm_eq : (p.1.card : ℤ) - (p.2.card : ℤ) = 2 * (m : ℤ)
        · have hpw : pathWeight p.1 p.2 = k := by
            have := two_mul_pathWeight_of_sub_eq hm_eq; omega
          simp [hm_eq, hpw]
        · simp [hm_eq]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw), AddMonoidAlgebra.coeff_zero,
          Finsupp.zero_apply, eq_comm, ite_eq_right_iff]
        rintro ⟨hm_eq, rfl⟩; exact absurd (two_mul_pathWeight_of_sub_eq hm_eq) hw
    rw [hev]; simp
  have hRHS : (PowerSeries.coeff (2 * k) (P2 * ∑' r : ℤ, Jt r)).coeff (2 * (m : ℤ)) =
      if 2 * m ^ 2 ≤ k then (Fintype.card (Nat.Partition (k - 2 * m ^ 2)) : ℤ) else 0 := by
    let B : ℕ := 2 * k + 2 * m
    have hmul_eq : PowerSeries.coeff (2 * k) (P2 * ∑' r : ℤ, Jt r) =
        PowerSeries.coeff (2 * k) (P2 * ∑ r ∈ Finset.Icc (-(B : ℤ)) B, Jt r) := by
      simp only [PowerSeries.coeff_mul]; refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      exact congrArg _ (coeff_jacobi_laurent_X_tsum ℤ (by omega))
    rw [hmul_eq, Finset.mul_sum, map_sum]
    have hexp_coeff (r : ℤ) : PowerSeries.coeff (2 * k) (P2 * Jt r) = LaurentPolynomial.T r *
          if r.natAbs ^ 2 ≤ 2 * k ∧ 2 ∣ (2 * k - r.natAbs ^ 2) then
            LaurentPolynomial.C (Fintype.card (Nat.Partition ((2 * k - r.natAbs ^ 2) / 2)) : ℤ)
          else 0 := by
      dsimp only [P2, Jt]
      rw [mul_left_comm _ (PowerSeries.C (LaurentPolynomial.T r : LaurentPolynomial ℤ)),
        PowerSeries.coeff_C_mul, mul_comm _ (PowerSeries.X ^ (r.natAbs ^ 2)),
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_expand]
      congr 1
      by_cases hle : r.natAbs ^ 2 ≤ 2 * k <;> by_cases hdvd : 2 ∣ (2 * k - r.natAbs ^ 2) <;>
        simp [hle, hdvd, Nat.Partition.coeff_partitionSeries]
    rw [Finset.sum_congr rfl fun r _ ↦ hexp_coeff r, coeff_sum_apply]
    have hcoeff_T : ∀ r ∈ Finset.Icc (-(B : ℤ)) B, (LaurentPolynomial.T r *
          (if r.natAbs ^ 2 ≤ 2 * k ∧ 2 ∣ (2 * k - r.natAbs ^ 2) then
            LaurentPolynomial.C (Fintype.card (Nat.Partition ((2 * k - r.natAbs ^ 2) / 2)) : ℤ)
          else 0 : LaurentPolynomial ℤ)).coeff (2 * (m : ℤ)) =
          if r = 2 * (m : ℤ) then
            if 2 * m ^ 2 ≤ k then (Fintype.card (Nat.Partition (k - 2 * m ^ 2)) : ℤ) else 0
          else 0 := fun r _ ↦ by
      have hsq : ((2 * (m : ℤ)).natAbs) ^ 2 = 4 * m ^ 2 := by
        rw [show (2 * (m : ℤ)).natAbs = 2 * m by omega]; ring
      by_cases hr : r = 2 * (m : ℤ)
      · subst hr; simp only [↓reduceIte, hsq]; by_cases hle : 2 * m ^ 2 ≤ k
        · have hcond : 4 * m ^ 2 ≤ 2 * k ∧ 2 ∣ (2 * k - 4 * m ^ 2) :=
            ⟨by omega, ⟨k - 2 * m ^ 2, by omega⟩⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hle h), mul_comm (LaurentPolynomial.T _),
            ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
            Finsupp.single_eq_same, show (2 * k - 4 * m ^ 2) / 2 = k - 2 * m ^ 2 by omega]
        · have hnot : ¬ (4 * m ^ 2 ≤ 2 * k ∧ 2 ∣ (2 * k - 4 * m ^ 2)) := fun h ↦ hle (by omega)
          simp [hnot, hle]
      · simp only [hr, ↓reduceIte]
        by_cases hcond : r.natAbs ^ 2 ≤ 2 * k ∧ 2 ∣ (2 * k - r.natAbs ^ 2)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), mul_comm (LaurentPolynomial.T _),
            ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
            Finsupp.single_eq_of_ne (Ne.symm hr)]
        · simp [hcond]
    rw [Finset.sum_congr rfl hcoeff_T, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h]
  have htp' : (PowerSeries.coeff (2 * k) ((∏' j : ℕ, g 1 j) * (∏' j : ℕ, g (-1) j))).coeff
      (2 * (m : ℤ)) = (PowerSeries.coeff (2 * k) (P2 * ∑' r : ℤ, Jt r)).coeff (2 * (m : ℤ)) :=
    htp
  rw [hLHS, hRHS] at htp'
  exact Nat.cast_injective (R := ℤ) (by rw [htp']; split_ifs <;> simp)

/-! ### Reflection Principle and Binomial-Moment Counting Formula -/

private def tailSwap (j₀ : ℕ) (A B : Finset ℕ) : Finset ℕ × Finset ℕ :=
  (A.filter (· < j₀) ∪ B.filter (j₀ ≤ ·), B.filter (· < j₀) ∪ A.filter (j₀ ≤ ·))

private theorem tailSwap_involutive (j₀ : ℕ) (A B : Finset ℕ) :
    tailSwap j₀ (tailSwap j₀ A B).1 (tailSwap j₀ A B).2 = (A, B) := by
  ext x <;> simp only [tailSwap, Finset.mem_union, Finset.mem_filter] <;> by_cases hx : x < j₀
  · simp [hx, hx.not_ge]
  · simp [hx, not_lt.mp hx]
  · simp [hx, hx.not_ge]
  · simp [hx, not_lt.mp hx]

private theorem pathWeight_tailSwap (j₀ : ℕ) (A B : Finset ℕ) :
    pathWeight (tailSwap j₀ A B).1 (tailSwap j₀ A B).2 = pathWeight A B := by
  have hd (X Y : Finset ℕ) : Disjoint (X.filter (· < j₀)) (Y.filter (j₀ ≤ ·)) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by simp only [Finset.mem_filter] at h1 h2; omega
  have hsumA := Finset.sum_filter_add_sum_filter_not (· < j₀) (fun x ↦ x) (s := A)
  have hsumB := Finset.sum_filter_add_sum_filter_not (· < j₀) (fun x ↦ x) (s := B)
  have hcardA := Finset.card_filter_add_card_filter_not (· < j₀) (s := A)
  have hcardB := Finset.card_filter_add_card_filter_not (· < j₀) (s := B)
  have hnot (S : Finset ℕ) : S.filter (fun a ↦ ¬ a < j₀) = S.filter (j₀ ≤ ·) := by
    ext x; simp [not_lt]
  rw [hnot] at hsumA hsumB hcardA hcardB
  rw [pathWeight_def, pathWeight_def, tailSwap, Finset.sum_union (hd A B),
    Finset.sum_union (hd B A), Finset.card_union_of_disjoint (hd A B),
    Finset.card_union_of_disjoint (hd B A)]; omega

private theorem pathHeight_tailSwap_ge (j₀ : ℕ) (A B : Finset ℕ) {r : ℕ} (hr : j₀ ≤ r) :
    pathHeight (tailSwap j₀ A B).1 (tailSwap j₀ A B).2 r = -pathHeight A B r := by
  have hf (X Y : Finset ℕ) :
      (X.filter (· < j₀) ∪ Y.filter (j₀ ≤ ·)).filter (r ≤ ·) = Y.filter (r ≤ ·) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union]
    by_cases hx : x < j₀
    · simp [hx, (hx.trans_le hr).not_ge]
    · simp [hx, not_lt.mp hx]
  rw [pathHeight_def, tailSwap, hf A B, hf B A, pathHeight_def]; ring

private theorem pathHeight_tailSwap_lt (j₀ : ℕ) (A B : Finset ℕ) {r : ℕ} (hr : r < j₀) :
    pathHeight (tailSwap j₀ A B).1 (tailSwap j₀ A B).2 r =
      pathHeight A B r - 2 * pathHeight A B j₀ := by
  have hsplit (X Y : Finset ℕ) :
      ((X.filter (· < j₀) ∪ Y.filter (j₀ ≤ ·)).filter (r ≤ ·)).card =
        (X.filter (r ≤ ·)).card - (X.filter (j₀ ≤ ·)).card + (Y.filter (j₀ ≤ ·)).card := by
    have hd1 : Disjoint (X.filter (fun x ↦ r ≤ x ∧ x < j₀)) (Y.filter (j₀ ≤ ·)) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ by simp only [Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (X.filter (fun x ↦ r ≤ x ∧ x < j₀)) (X.filter (j₀ ≤ ·)) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ by simp only [Finset.mem_filter] at h1 h2; omega
    have heq1 : (X.filter (· < j₀) ∪ Y.filter (j₀ ≤ ·)).filter (r ≤ ·) =
        X.filter (fun x ↦ r ≤ x ∧ x < j₀) ∪ Y.filter (j₀ ≤ ·) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hrx⟩
        · exact Or.inl ⟨h.1, hrx, h.2⟩
        · exact Or.inr h
      · rintro (⟨hx, hrx, hxj⟩ | ⟨hx, hxj⟩)
        · exact ⟨Or.inl ⟨hx, hxj⟩, hrx⟩
        · exact ⟨Or.inr ⟨hx, hxj⟩, hr.le.trans hxj⟩
    have heq2 : X.filter (r ≤ ·) =
        X.filter (fun x ↦ r ≤ x ∧ x < j₀) ∪ X.filter (j₀ ≤ ·) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_union]; constructor
      · rintro ⟨hx, hrx⟩; exact (lt_or_ge x j₀).elim
          (fun h ↦ Or.inl ⟨hx, hrx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)
      · rintro (⟨hx, hrx, _⟩ | ⟨hx, hxj⟩)
        · exact ⟨hx, hrx⟩
        · exact ⟨hx, hr.le.trans hxj⟩
    rw [heq1, Finset.card_union_of_disjoint hd1, heq2, Finset.card_union_of_disjoint hd2]; omega
  have hleA : (A.filter (j₀ ≤ ·)).card ≤ (A.filter (r ≤ ·)).card :=
    Finset.card_le_card (Finset.monotone_filter_right A fun _ _ h ↦ hr.le.trans h)
  have hleB : (B.filter (j₀ ≤ ·)).card ≤ (B.filter (r ≤ ·)).card :=
    Finset.card_le_card (Finset.monotone_filter_right B fun _ _ h ↦ hr.le.trans h)
  rw [pathHeight_def, tailSwap]; dsimp only
  rw [hsplit A B, hsplit B A, pathHeight_def, pathHeight_def]; omega

private theorem dip_filter_nonempty {A B : Finset ℕ} (hdip : ¬ IsNonnegPath A B) :
    ((Finset.range ((A ∪ B).sup id + 1)).filter fun j ↦ pathHeight A B j < 0).Nonempty := by
  rw [isNonnegPath_iff, not_forall] at hdip; obtain ⟨j, hj⟩ := hdip
  have hj_lt : j < (A ∪ B).sup id + 1 := by
    by_contra! hge; rw [pathHeight_eq_zero_of_sup_lt (by omega)] at hj; exact hj le_rfl
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, not_le.mp hj⟩⟩

private def maxDipIndex {A B : Finset ℕ} (hdip : ¬ IsNonnegPath A B) : ℕ :=
  ((Finset.range ((A ∪ B).sup id + 1)).filter fun j ↦ pathHeight A B j < 0).max'
    (dip_filter_nonempty hdip)

private theorem maxDipIndex_spec {A B : Finset ℕ} (hdip : ¬ IsNonnegPath A B)
    (h0 : 0 ≤ pathHeight A B 0) :
    0 < maxDipIndex hdip ∧ pathHeight A B (maxDipIndex hdip) = -1 ∧
      ∀ r : ℕ, maxDipIndex hdip < r → 0 ≤ pathHeight A B r := by
  set S := (Finset.range ((A ∪ B).sup id + 1)).filter fun j ↦ pathHeight A B j < 0
  set j₀ := maxDipIndex hdip
  have hj₀_neg : pathHeight A B j₀ < 0 :=
    (Finset.mem_filter.mp (Finset.max'_mem S (dip_filter_nonempty hdip))).2
  have hj₀_pos : 0 < j₀ := by
    by_contra! hle; rw [show j₀ = 0 by omega] at hj₀_neg; omega
  have hr_ge (r : ℕ) (hr : j₀ < r) : 0 ≤ pathHeight A B r := by
    by_cases hr_lt : r < (A ∪ B).sup id + 1
    · by_contra! hneg
      have hmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hneg⟩
      exact (Finset.le_max' S r hmem).not_gt hr
    · rw [pathHeight_eq_zero_of_sup_lt (by omega)]
  have hsucc := hr_ge (j₀ + 1) (Nat.lt_succ_self j₀); have hbd := pathHeight_step_bounds A B j₀
  exact ⟨hj₀_pos, by omega, hr_ge⟩

private def maxPosIndex {A B : Finset ℕ} (h0 : 2 ≤ pathHeight A B 0) : ℕ :=
  ((Finset.range ((A ∪ B).sup id + 1)).filter fun j ↦ 0 < pathHeight A B j).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩

private theorem maxPosIndex_spec {A B : Finset ℕ} (h0 : 2 ≤ pathHeight A B 0) :
    0 < maxPosIndex h0 ∧ pathHeight A B (maxPosIndex h0) = 1 ∧
      ∀ r : ℕ, maxPosIndex h0 < r → pathHeight A B r ≤ 0 := by
  set S := (Finset.range ((A ∪ B).sup id + 1)).filter fun j ↦ 0 < pathHeight A B j
  set j₁ := maxPosIndex h0
  have hj₁_pos_ht : 0 < pathHeight A B j₁ := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
  have hr_le (r : ℕ) (hr : j₁ < r) : pathHeight A B r ≤ 0 := by
    by_cases hr_lt : r < (A ∪ B).sup id + 1
    · by_contra! hpos
      have hmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hpos⟩
      exact (Finset.le_max' S r hmem).not_gt hr
    · rw [pathHeight_eq_zero_of_sup_lt (by omega)]
  have hsucc := hr_le (j₁ + 1) (Nat.lt_succ_self j₁); have hbd := pathHeight_step_bounds A B j₁
  have hj₁_val : pathHeight A B j₁ = 1 := by omega
  have hj₁_pos : 0 < j₁ := by
    by_contra! hle; rw [show j₁ = 0 by omega] at hj₁_val; omega
  exact ⟨hj₁_pos, hj₁_val, hr_le⟩

private theorem maxPosIndex_tailSwap_eq {A B : Finset ℕ} (hdip : ¬ IsNonnegPath A B)
    (h0 : 0 ≤ pathHeight A B 0) :
    let j₀ := maxDipIndex hdip; let p' := tailSwap j₀ A B
    have h0' : 2 ≤ pathHeight p'.1 p'.2 0 := by
      have hsp := maxDipIndex_spec hdip h0; rw [pathHeight_tailSwap_lt j₀ A B hsp.1, hsp.2.1]; omega
    maxPosIndex h0' = j₀ := by
  intro j₀ p' h0'; have hsp := maxDipIndex_spec hdip h0; have hsp' := maxPosIndex_spec h0'
  have hj₀_pos : 0 < pathHeight p'.1 p'.2 j₀ := by
    rw [pathHeight_tailSwap_ge j₀ A B le_rfl, hsp.2.1]; norm_num
  refine le_antisymm (not_lt.mp fun hlt ↦ ?_)
    (not_lt.mp fun hlt ↦ (hsp'.2.2 j₀ hlt).not_gt hj₀_pos)
  have hneg : pathHeight p'.1 p'.2 (maxPosIndex h0') ≤ 0 := by
    rw [pathHeight_tailSwap_ge j₀ A B hlt.le]; have := hsp.2.2 _ hlt; omega
  have hpos : pathHeight p'.1 p'.2 (maxPosIndex h0') = 1 := hsp'.2.1; omega

private theorem maxDipIndex_tailSwap_eq {A B : Finset ℕ} (h0 : 2 ≤ pathHeight A B 0) :
    let j₁ := maxPosIndex h0; let p := tailSwap j₁ A B
    have hdip : ¬ IsNonnegPath p.1 p.2 := fun hnn ↦ by
      have h1 := hnn j₁
      rw [pathHeight_tailSwap_ge j₁ A B le_rfl, (maxPosIndex_spec h0).2.1] at h1; omega
    maxDipIndex hdip = j₁ := by
  intro j₁ p hdip; have hsp := maxPosIndex_spec h0
  have h0_p : 0 ≤ pathHeight p.1 p.2 0 := by
    rw [pathHeight_tailSwap_lt j₁ A B hsp.1, hsp.2.1]; omega
  have hsp' := maxDipIndex_spec hdip h0_p
  have hj₁_neg : pathHeight p.1 p.2 j₁ < 0 := by
    rw [pathHeight_tailSwap_ge j₁ A B le_rfl, hsp.2.1]; norm_num
  refine le_antisymm (not_lt.mp fun hlt ↦ ?_)
    (not_lt.mp fun hlt ↦ (hsp'.2.2 j₁ hlt).not_gt hj₁_neg)
  have hpos : 0 ≤ pathHeight p.1 p.2 (maxDipIndex hdip) := by
    rw [pathHeight_tailSwap_ge j₁ A B hlt.le]; have := hsp.2.2 _ hlt; omega
  have hneg : pathHeight p.1 p.2 (maxDipIndex hdip) = -1 := hsp'.2.1; omega

/-- **Reflection-principle bijection**: dipping lattice paths of weight `k` ending at height `2 * m`
correspond bijectively to unrestricted lattice paths of weight `k` ending at height `2 * (m + 1)`.
-/
def reflectionEquiv (k m : ℕ) :
    ↥(dippingPaths k (2 * (m : ℤ))) ≃ ↥(unrestrictedPaths k (2 * ((m : ℤ) + 1))) where
  toFun p :=
    have hp := mem_dippingPaths_iff.mp p.2
    have h0 : 0 ≤ pathHeight p.1.1 p.1.2 0 := by rw [pathHeight_zero, hp.2.1]; omega
    let hsp := maxDipIndex_spec hp.1 h0
    have hcard : (p.1.1.card : ℤ) - (p.1.2.card : ℤ) = 2 * (m : ℤ) := hp.2.1
    ⟨tailSwap (maxDipIndex hp.1) p.1.1 p.1.2, by
      rw [mem_unrestrictedPaths_iff]
      refine ⟨?_, (pathWeight_tailSwap _ p.1.1 p.1.2).trans hp.2.2⟩
      rw [← pathHeight_zero, pathHeight_tailSwap_lt _ p.1.1 p.1.2 hsp.1, pathHeight_zero,
        hsp.2.1, hcard]; ring⟩
  invFun q :=
    have hq := mem_unrestrictedPaths_iff.mp q.2
    have h0 : 2 ≤ pathHeight q.1.1 q.1.2 0 := by rw [pathHeight_zero, hq.1]; omega
    let hsp := maxPosIndex_spec h0
    ⟨tailSwap (maxPosIndex h0) q.1.1 q.1.2, by
      rw [mem_dippingPaths_iff]
      refine ⟨fun hnn ↦ ?_, ?_, (pathWeight_tailSwap _ q.1.1 q.1.2).trans hq.2⟩
      · have hj := hnn (maxPosIndex h0)
        rw [pathHeight_tailSwap_ge _ q.1.1 q.1.2 le_rfl, hsp.2.1] at hj; omega
      · rw [← pathHeight_zero, pathHeight_tailSwap_lt _ q.1.1 q.1.2 hsp.1, pathHeight_zero,
          hq.1, hsp.2.1]; ring⟩
  left_inv p := by
    ext1; have hp := mem_dippingPaths_iff.mp p.2
    have h0 : 0 ≤ pathHeight p.1.1 p.1.2 0 := by rw [pathHeight_zero, hp.2.1]; omega
    dsimp only; rw [maxPosIndex_tailSwap_eq hp.1 h0, tailSwap_involutive]
  right_inv q := by
    ext1; have hq := mem_unrestrictedPaths_iff.mp q.2
    have h0 : 2 ≤ pathHeight q.1.1 q.1.2 0 := by rw [pathHeight_zero, hq.1]; omega
    dsimp only; rw [maxDipIndex_tailSwap_eq h0, tailSwap_involutive]

/-- Number of dipping paths of weight `k` ending at height `2 * m` equals the number of
unrestricted paths of weight `k` ending at height `2 * (m + 1)`. -/
theorem card_dippingPaths_eq (k m : ℕ) :
    (dippingPaths k (2 * (m : ℤ))).card = (unrestrictedPaths k (2 * ((m : ℤ) + 1))).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe, Fintype.card_congr (reflectionEquiv k m)]

/-- Binomial-moment identity (`eq:block-moment-coeff` in integer form):
`∑_{p ∈ P^+, p ⊢ n} \binom{κ(p)}{m} = p(n - 2m^2) - p(n - 2(m + 1)^2)`. -/
theorem sum_inPPlus_choose_kappa_eq_sub_int (n m : ℕ) :
    (∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus,
        ((kappa p).choose m : ℤ)) =
      (if 2 * m ^ 2 ≤ n then (Fintype.card (Nat.Partition (n - 2 * m ^ 2)) : ℤ) else 0) -
        (if 2 * (m + 1) ^ 2 ≤ n then
          (Fintype.card (Nat.Partition (n - 2 * (m + 1) ^ 2)) : ℤ) else 0) := by
  have h1 := congrArg (Nat.cast : ℕ → ℤ)
    (card_nonnegPaths_add_card_dippingPaths n (2 * (m : ℤ)))
  push_cast at h1
  rw [card_nonnegPaths_eq_sum_choose, card_dippingPaths_eq, card_unrestrictedPaths,
    show 2 * ((m : ℤ) + 1) = 2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring,
    card_unrestrictedPaths] at h1
  push_cast at h1 ⊢; omega

/-- Natural-number conditional subtraction form of `sum_inPPlus_choose_kappa_eq_sub_int`. -/
theorem sum_inPPlus_choose_kappa_eq_sub (n m : ℕ) :
    ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus, (kappa p).choose m =
      (if 2 * m ^ 2 ≤ n then Fintype.card (Nat.Partition (n - 2 * m ^ 2)) else 0) -
        (if 2 * (m + 1) ^ 2 ≤ n then
          Fintype.card (Nat.Partition (n - 2 * (m + 1) ^ 2)) else 0) := by
  have hz := sum_inPPlus_choose_kappa_eq_sub_int n m
  have h0 : (0 : ℤ) ≤ ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter InPPlus,
      ((kappa p).choose m : ℤ) := Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
  have hle_z : (if 2 * (m + 1) ^ 2 ≤ n then
        (Fintype.card (Nat.Partition (n - 2 * (m + 1) ^ 2)) : ℤ) else 0) ≤
      (if 2 * m ^ 2 ≤ n then (Fintype.card (Nat.Partition (n - 2 * m ^ 2)) : ℤ) else 0) := by
    linarith
  have hle : (if 2 * (m + 1) ^ 2 ≤ n then Fintype.card (Nat.Partition (n - 2 * (m + 1) ^ 2))
      else 0) ≤
      (if 2 * m ^ 2 ≤ n then Fintype.card (Nat.Partition (n - 2 * m ^ 2)) else 0) := by
    exact_mod_cast hle_z
  exact Nat.cast_injective (R := ℤ) (by rw [Nat.cast_sub hle]; push_cast; exact hz)

end Papers.arxiv_2608_22291
