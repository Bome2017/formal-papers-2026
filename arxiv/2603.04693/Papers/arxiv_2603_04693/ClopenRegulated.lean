module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.ClopenDivision

import Mathlib.Tactic.Linarith

/-!
# Global Regulated Partition, Real-Face Provenance, and Non-Crossing

This module builds the global shift-equivariant regulated partition `divPartition D` from an
orthogonal layered box system `D : OrthogonalBoxData n ℓ K`, proving that it is nondegenerate
(for `2 ≤ ℓ`) and preserves shift-closed measurability (hence clopen or Borel), and establishes
the real-face provenance and non-crossing theorems of Section 6 of Su Gao and Steve Jackson,
*On regulated partitions* (`arXiv:2603.04693v1`). All results hold under standard Lean axioms.

## Main declarations

- Global shift-equivariant region map and regulated partition:
  `Papers.arxiv_2603_04693.ownerAt`,
  `Papers.arxiv_2603_04693.obstaclesAt`,
  `Papers.arxiv_2603_04693.divRegionMap`,
  `Papers.arxiv_2603_04693.divPartition`,
  `Papers.arxiv_2603_04693.isActionRegulatedPartition_divPartition`,
  `Papers.arxiv_2603_04693.isNondegenerateActionPartition_divPartition`,
  `Papers.arxiv_2603_04693.divPartition_fiber_mem_shiftClosed`,
  `Papers.arxiv_2603_04693.isClopenRegulatedPartition_divPartition`,
  `Papers.arxiv_2603_04693.isBorelRegulatedPartition_divPartition`.
- Real-face provenance and crossing invariants:
  `Papers.arxiv_2603_04693.HasMarkerFaceAt`,
  `Papers.arxiv_2603_04693.IsCrossingAt`,
  `Papers.arxiv_2603_04693.divPartition_real_face_unique`,
  `Papers.arxiv_2603_04693.divPartition_piece_owner_and_provenance`,
  `Papers.arxiv_2603_04693.divPartition_zero_active`,
  `Papers.arxiv_2603_04693.divPartition_sameBox_noncrossing`,
  `Papers.arxiv_2603_04693.divPartition_passive_crossing_contradiction`,
  `Papers.arxiv_2603_04693.divPartition_exists_noncrossing_of_all_boundary`.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`),
  Section 6: global partition from recursive slicing and `\label{lem:crossing}`.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set
open Combinatorics.Grid (GenIntRect)
open Descriptive (intVecSupNorm intVecSupDist supBallFinset)

/-! ### 3. Global Shift-Equivariant Region Map and Regulated Partition -/

section GlobalPartition

private lemma dist_le_radius_add_margin_of_mem_rectShift {n ℓ K : ℕ}
    {X : Type*} [AddAction (Fin n → ℤ) X] (D : OrthogonalBoxData n ℓ K (X := X))
    {x : X} {g z : Fin n → ℤ} {j : Fin K} {R : GenIntRect n}
    (hbox : D.boxAt (g +ᵥ x) = some (j, R)) (hz : z ∈ (rectShift g R).toSet) :
    intVecSupDist z g ≤ adjRadius n ℓ + adjMargin n ℓ := by
  rw [Descriptive.intVecSupDist_def, Descriptive.intVecSupNorm_le_iff]
  intro c
  have hb := D.bounds _ j R hbox c
  have hzc := hz c
  simp only [rectShift_lower, rectShift_upper] at hzc
  exact natAbs_le_of_bounds (by simp only [Pi.sub_apply]; omega)
    (by simp only [Pi.sub_apply]; omega)

private lemma exists_covering_marker {n ℓ K : ℕ}
    {X : Type*} [AddAction (Fin n → ℤ) X] (D : OrthogonalBoxData n ℓ K (X := X)) (x : X) :
    ∃ (g : Fin n → ℤ) (j : Fin K) (R : GenIntRect n),
      D.boxAt (g +ᵥ x) = some (j, R) ∧ (0 : Fin n → ℤ) ∈ (rectShift g R).toSet := by
  obtain ⟨g, hg, j, R, hbox⟩ := D.cover x
  have hgn := Descriptive.mem_supBallFinset_iff.mp hg
  rw [Descriptive.intVecSupNorm_le_iff] at hgn
  refine ⟨g, j, R, hbox, fun c ↦ ?_⟩
  have hb := D.bounds _ j R hbox c
  have hgcZ : |(g c : ℤ)| ≤ (adjRadius n ℓ : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hgn c
  have habs := abs_le.mp hgcZ
  simp only [rectShift_lower, rectShift_upper, Pi.zero_apply]
  omega

private def IsOwnerAt {n ℓ K : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (D : OrthogonalBoxData n ℓ K (X := X)) (x : X)
    (p : (Fin n → ℤ) × Fin K × GenIntRect n) : Prop :=
  D.boxAt (p.1 +ᵥ x) = some (p.2.1, p.2.2) ∧
    (0 : Fin n → ℤ) ∈ (rectShift p.1 p.2.2).toSet ∧
    ∀ (g' : Fin n → ℤ) (j' : Fin K) (R' : GenIntRect n),
      D.boxAt (g' +ᵥ x) = some (j', R') → (0 : Fin n → ℤ) ∈ (rectShift g' R').toSet → p.2.1 ≤ j'

private lemma existsUnique_isOwnerAt {n ℓ K : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (D : OrthogonalBoxData n ℓ K (X := X)) (x : X) :
    ∃! p : (Fin n → ℤ) × Fin K × GenIntRect n, IsOwnerAt D x p := by
  classical
  set B := supBallFinset n (adjRadius n ℓ + adjMargin n ℓ)
  let layers : Finset (Fin K) := B.biUnion fun g ↦
    match D.boxAt (g +ᵥ x) with
    | some (j, R) => if (0 : Fin n → ℤ) ∈ (rectShift g R).toSet then {j} else ∅
    | none => ∅
  have hne : layers.Nonempty := by
    obtain ⟨g, j, R, hbox, h0⟩ := exists_covering_marker D x
    have hgB : g ∈ B := by
      rw [Descriptive.mem_supBallFinset_iff]
      have hd := dist_le_radius_add_margin_of_mem_rectShift D hbox h0
      rw [Descriptive.intVecSupDist_def, zero_sub, Descriptive.intVecSupNorm_neg] at hd; exact hd
    exact ⟨j, Finset.mem_biUnion.mpr ⟨g, hgB, by rw [hbox]; simp [h0]⟩⟩
  set j₀ := layers.min' hne
  rcases Finset.mem_biUnion.mp (Finset.min'_mem layers hne) with ⟨g₀, _, hg₀⟩
  cases hbox₀ : D.boxAt (g₀ +ᵥ x) with
  | none => rw [hbox₀] at hg₀; simp at hg₀
  | some p₀ =>
    rcases p₀ with ⟨j₁, R₀⟩
    rw [hbox₀] at hg₀; dsimp only at hg₀
    split_ifs at hg₀ with h0
    · have hj_eq : j₀ = j₁ := Finset.mem_singleton.mp hg₀
      subst hj_eq
      refine ⟨(g₀, j₀, R₀), ⟨hbox₀, h0, fun g' j' R' hbox' h0' ↦ ?_⟩, ?_⟩
      · have hg'B : g' ∈ B := by
          rw [Descriptive.mem_supBallFinset_iff]
          have hd := dist_le_radius_add_margin_of_mem_rectShift D hbox' h0'
          rw [Descriptive.intVecSupDist_def, zero_sub, Descriptive.intVecSupNorm_neg] at hd
          exact hd
        exact Finset.min'_le layers j'
          (Finset.mem_biUnion.mpr ⟨g', hg'B, by rw [hbox']; simp [h0']⟩)
      · rintro ⟨g', j', R'⟩ ⟨hbox', h0', hmin'⟩
        dsimp only at hbox' h0' hmin'
        have hjeq : j' = j₀ := le_antisymm (hmin' g₀ j₀ R₀ hbox₀ h0) (by
          have hg'B : g' ∈ B := by
            rw [Descriptive.mem_supBallFinset_iff]
            have hd := dist_le_radius_add_margin_of_mem_rectShift D hbox' h0'
            rw [Descriptive.intVecSupDist_def, zero_sub, Descriptive.intVecSupNorm_neg] at hd
            exact hd
          exact Finset.min'_le layers j'
            (Finset.mem_biUnion.mpr ⟨g', hg'B, by rw [hbox']; simp [h0']⟩))
        subst hjeq
        have hg_eq : g' = g₀ := by
          by_contra hne_g
          have hd1 := dist_le_radius_add_margin_of_mem_rectShift D hbox' h0'
          have hd2 := dist_le_radius_add_margin_of_mem_rectShift D hbox₀ h0
          have hd12 : intVecSupDist g' g₀ ≤ 8 * adjRadius n ℓ := by
            have ht := intVecSupDist_triangle g' 0 g₀
            rw [Descriptive.intVecSupDist_comm g' 0] at ht
            have h2 := two_mul_radius_add_margin_le n ℓ; omega
          exact (D.faceSep x g' g₀ j₀ j₀ R' R₀ hne_g hd12 hbox' hbox₀).1 rfl
        subst hg_eq
        rw [hbox₀] at hbox'
        have hReq : R' = R₀ := by cases hbox'; rfl
        subst hReq; rfl
    · simp at hg₀

/-- The unique lowest-layer marker `(g, j, R)` whose shifted box `rectShift g R` covers `0` at
basepoint `x`. -/
noncomputable def ownerAt {n ℓ K : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (D : OrthogonalBoxData n ℓ K (X := X)) (x : X) : (Fin n → ℤ) × Fin K × GenIntRect n :=
  (existsUnique_isOwnerAt D x).choose

lemma ownerAt_spec {n ℓ K : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (D : OrthogonalBoxData n ℓ K (X := X)) (x : X) :
    D.boxAt ((ownerAt D x).1 +ᵥ x) = some ((ownerAt D x).2.1, (ownerAt D x).2.2) ∧
      (0 : Fin n → ℤ) ∈ (rectShift (ownerAt D x).1 (ownerAt D x).2.2).toSet ∧
      ∀ (g' : Fin n → ℤ) (j' : Fin K) (R' : GenIntRect n),
        D.boxAt (g' +ᵥ x) = some (j', R') → (0 : Fin n → ℤ) ∈ (rectShift g' R').toSet →
        (ownerAt D x).2.1 ≤ j' :=
  (existsUnique_isOwnerAt D x).choose_spec.1

private lemma ownerAt_eq_of_isOwnerAt {n ℓ K : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (D : OrthogonalBoxData n ℓ K (X := X)) (x : X) {p : (Fin n → ℤ) × Fin K × GenIntRect n}
    (hp : IsOwnerAt D x p) :
    ownerAt D x = p :=
  ((existsUnique_isOwnerAt D x).choose_spec.2 p hp).symm

/-- Finite set of lower-layer shifted obstacle boxes intersecting the owner's box at `x`. -/
noncomputable def obstaclesAt {n ℓ K : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (D : OrthogonalBoxData n ℓ K (X := X)) (x : X) : Finset (GenIntRect n) :=
  let p := ownerAt D x
  nearObs (rectShift p.1 p.2.2)
    (by classical exact (supBallFinset n (2 * (adjRadius n ℓ + adjMargin n ℓ))).biUnion fun h ↦
      match D.boxAt ((p.1 + h) +ᵥ x) with
      | some (j', R') => if j' < p.2.1 then {rectShift (p.1 + h) R'} else ∅
      | none => ∅)

lemma mem_obstaclesAt_iff {n ℓ K : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (D : OrthogonalBoxData n ℓ K (X := X)) (x : X) (O : GenIntRect n) :
    O ∈ obstaclesAt D x ↔
      ∃ (g' : Fin n → ℤ) (j' : Fin K) (R' : GenIntRect n),
        D.boxAt (g' +ᵥ x) = some (j', R') ∧ j' < (ownerAt D x).2.1 ∧
          ((rectShift (ownerAt D x).1 (ownerAt D x).2.2).toSet ∩ (rectShift g' R').toSet).Nonempty ∧
          O = rectShift g' R' := by
  classical
  dsimp only [obstaclesAt]
  rw [mem_nearObs_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨h, _, hO⟩, hinter⟩
    cases hbox : D.boxAt (((ownerAt D x).1 + h) +ᵥ x) with
    | none => rw [hbox] at hO; simp at hO
    | some q =>
      rcases q with ⟨j', R'⟩
      rw [hbox] at hO; dsimp only at hO
      split_ifs at hO with hlt
      · rcases Finset.mem_singleton.mp hO with rfl
        exact ⟨(ownerAt D x).1 + h, j', R', hbox, hlt, hinter, rfl⟩
      · simp at hO
  · rintro ⟨g', j', R', hbox, hlt, ⟨w, hw1, hw2⟩, rfl⟩
    refine ⟨⟨g' - (ownerAt D x).1, ?_, ?_⟩, ⟨w, hw1, hw2⟩⟩
    · rw [Descriptive.mem_supBallFinset_iff, ← Descriptive.intVecSupDist_def]
      have hd1 := dist_le_radius_add_margin_of_mem_rectShift D (ownerAt_spec D x).1 hw1
      have hd2 := dist_le_radius_add_margin_of_mem_rectShift D hbox hw2
      have ht := intVecSupDist_triangle g' w (ownerAt D x).1
      rw [Descriptive.intVecSupDist_comm g' w] at ht; omega
    · have hadd : (ownerAt D x).1 + (g' - (ownerAt D x).1) = g' := by abel
      rw [hadd, hbox]; simp [hlt]

/-- The local region map assigning to each `x : X` its sliced integer rectangle containing `0`. -/
noncomputable def divRegionMap {n ℓ K : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (D : OrthogonalBoxData n ℓ K (X := X)) (x : X) : GenIntRect n :=
  divRectLocal (rectShift (ownerAt D x).1 (ownerAt D x).2.2) (obstaclesAt D x) 0

private lemma inHole_divRegionMap {n ℓ K : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (D : OrthogonalBoxData n ℓ K (X := X)) (x : X) :
    inHole (rectShift (ownerAt D x).1 (ownerAt D x).2.2) (obstaclesAt D x) 0 := by
  refine inHole_iff.mpr ⟨(ownerAt_spec D x).2.1, fun O hO h0O ↦ ?_⟩
  rcases (mem_obstaclesAt_iff D x O).mp hO with ⟨g', j', R', hbox, hlt, _, rfl⟩
  exact not_lt.mpr ((ownerAt_spec D x).2.2 g' j' R' hbox h0O) hlt

/-- Zero belongs to `divRegionMap D x` for every `x`. -/
theorem divRegionMap_zero_mem {n ℓ K : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (D : OrthogonalBoxData n ℓ K (X := X)) (x : X) :
    (0 : Fin n → ℤ) ∈ (divRegionMap D x).toSet :=
  divRectLocal_mem (inHole_divRegionMap D x)

/-- Shift-coherence of `divRegionMap`: moving by any `v ∈ divRegionMap D x` translates the region
by `-v`. -/
theorem divRegionMap_shift {n ℓ K : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (D : OrthogonalBoxData n ℓ K (X := X)) (x : X) {v : Fin n → ℤ}
    (hv : v ∈ (divRegionMap D x).toSet) :
    divRegionMap D (v +ᵥ x) = rectShift (-v) (divRegionMap D x) := by
  have hhole := inHole_divRegionMap D x
  have hsub := divRectLocal_subset hhole
  set p := ownerAt D x
  have hvR : v ∈ (rectShift p.1 p.2.2).toSet := hsub.1 hv
  have hown_v : ownerAt D (v +ᵥ x) = (p.1 - v, p.2.1, p.2.2) := by
    refine ownerAt_eq_of_isOwnerAt D (v +ᵥ x) ⟨?_, ?_, ?_⟩
    · rw [← add_vadd, sub_add_cancel]; exact (ownerAt_spec D x).1
    · rw [mem_rectShift_toSet_iff] at hvR ⊢; rwa [zero_sub, neg_sub]
    · intro g' j' R' hbox' h0'
      by_contra hlt; push Not at hlt
      have hbox_x : D.boxAt ((g' + v) +ᵥ x) = some (j', R') := by rwa [add_vadd]
      have hv_in : v ∈ (rectShift (g' + v) R').toSet := by
        rw [mem_rectShift_toSet_iff] at h0' ⊢; convert h0' using 1; abel
      have hmem_obs : rectShift (g' + v) R' ∈ obstaclesAt D x :=
        (mem_obstaclesAt_iff D x _).mpr ⟨g' + v, j', R', hbox_x, hlt, ⟨v, hvR, hv_in⟩, rfl⟩
      exact Set.disjoint_left.mp (hsub.2 _ hmem_obs) hv hv_in
  have hobs_v : obstaclesAt D (v +ᵥ x) = (obstaclesAt D x).image (rectShift (-v)) := by
    classical
    ext O
    simp only [mem_obstaclesAt_iff, Finset.mem_image, hown_v]
    constructor
    · rintro ⟨g', j', R', hbox', hlt', ⟨w, hw1, hw2⟩, rfl⟩
      refine ⟨rectShift (g' + v) R', ⟨g' + v, j', R', by rwa [add_vadd], hlt',
        ⟨w + v, ?_, ?_⟩, rfl⟩, ?_⟩
      · rw [mem_rectShift_toSet_iff] at hw1 ⊢; convert hw1 using 1; abel
      · rw [mem_rectShift_toSet_iff] at hw2 ⊢; convert hw2 using 1; abel
      · rw [← rectShift_add]; congr 1; abel
    · rintro ⟨_, ⟨g', j', R', hbox', hlt', ⟨w, hw1, hw2⟩, rfl⟩, rfl⟩
      refine ⟨g' - v, j', R', by rw [← add_vadd, sub_add_cancel]; exact hbox', hlt',
        ⟨w - v, ?_, ?_⟩, ?_⟩
      · rw [mem_rectShift_toSet_iff] at hw1 ⊢; convert hw1 using 1; abel
      · rw [mem_rectShift_toSet_iff] at hw2 ⊢; convert hw2 using 1; abel
      · rw [← rectShift_add]; congr 1; abel
  dsimp only [divRegionMap]
  rw [hown_v, hobs_v]
  have hshift_R : rectShift (p.1 - v) p.2.2 = rectShift (-v) (rectShift p.1 p.2.2) := by
    rw [← rectShift_add]; congr 1; abel
  rw [hshift_R]
  have h0_eq : divRectLocal (rectShift (-v) (rectShift p.1 p.2.2))
      ((obstaclesAt D x).image (rectShift (-v))) 0 =
      divRectLocal (rectShift (-v) (rectShift p.1 p.2.2))
        ((obstaclesAt D x).image (rectShift (-v))) (v + -v) := by
    congr 1; abel
  rw [h0_eq, divRectLocal_rectShift (R := rectShift p.1 p.2.2) (obs := obstaclesAt D x) (g := -v)
      (inHole_iff.mpr ⟨hvR, fun O hO ↦ Set.disjoint_left.mp (hsub.2 O hO) hv⟩),
    divRectLocal_eq_of_mem hhole hv]

/-- Side-length lower bound: every piece of `divRegionMap D x` has side length at least `ℓ - 1`
(hence at least `1` when `2 ≤ ℓ`). -/
theorem divRegionMap_sideLen_ge {n ℓ K : ℕ} (hℓ : 1 ≤ ℓ)
    {X : Type*} [AddAction (Fin n → ℤ) X] (D : OrthogonalBoxData n ℓ K (X := X))
    (x : X) (c : Fin n) :
    ℓ - 1 ≤ (divRegionMap D x).sideLen c := by
  have hhole := inHole_divRegionMap D x
  set p := ownerAt D x
  set Q := divRegionMap D x
  have hQ_def : Q = divRectLocal (rectShift p.1 p.2.2) (obstaclesAt D x) 0 := rfl
  have hlo_prov := divRectLocal_face_provenance hhole c false
  have hhi_prov := divRectLocal_face_provenance hhole c true
  simp only [Bool.false_eq_true, ↓reduceIte, ← hQ_def] at hlo_prov hhi_prov
  have hface_src : ∀ (lvl : ℤ),
      (lvl = (rectShift p.1 p.2.2).lower c ∨ lvl = (rectShift p.1 p.2.2).upper c + 1) ∨
        (∃ O ∈ obstaclesAt D x, lvl = O.lower c ∨ lvl = O.upper c + 1) →
      ∃ g j R, D.boxAt (g +ᵥ x) = some (j, R) ∧
        intVecSupDist g p.1 ≤ 2 * (adjRadius n ℓ + adjMargin n ℓ) ∧
        lvl ∈ ({(rectShift g R).lower c, (rectShift g R).upper c + 1} : Set ℤ) := by
    rintro lvl (hown | ⟨O, hO, hOf⟩)
    · exact ⟨p.1, p.2.1, p.2.2, (ownerAt_spec D x).1, by simp, hown⟩
    · rcases (mem_obstaclesAt_iff D x O).mp hO with ⟨g', j', R', hbox', _, ⟨w, hw1, hw2⟩, rfl⟩
      have hd1 := dist_le_radius_add_margin_of_mem_rectShift D (ownerAt_spec D x).1 hw1
      have hd2 := dist_le_radius_add_margin_of_mem_rectShift D hbox' hw2
      have ht := intVecSupDist_triangle g' w p.1
      rw [Descriptive.intVecSupDist_comm g' w] at ht
      change intVecSupDist w p.1 ≤ _ at hd1
      exact ⟨g', j', R', hbox', by omega, hOf⟩
  obtain ⟨g₁, j₁, R₁, hbox₁, hd₁, hf₁⟩ := hface_src (Q.lower c) (by
    rcases hlo_prov with h | ⟨O, hO, hf, _⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨O, hO, hf⟩)
  obtain ⟨g₂, j₂, R₂, hbox₂, hd₂, hf₂⟩ := hface_src (Q.upper c + 1) (by
    rcases hhi_prov with h | ⟨O, hO, hf, _⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨O, hO, hf⟩)
  have hdiff : (ℓ : ℤ) ≤ (Q.upper c + 1) - Q.lower c := by
    by_cases hge : g₁ = g₂
    · subst hge
      rw [hbox₁] at hbox₂; cases hbox₂
      have hb := D.bounds _ j₁ R₁ hbox₁ c
      have hQle := Q.le c
      have hrad : (ℓ : ℤ) ≤ 2 * (adjRadius n ℓ : ℤ) + 1 := by
        rw [adjRadius_def, adjMargin_def]
        have h16 : 1 ≤ 16 ^ n := Nat.one_le_pow n 16 (by decide)
        omega
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, rectShift_lower, rectShift_upper]
        at hf₁ hf₂
      rcases hf₁ with h1 | h1 <;> rcases hf₂ with h2 | h2 <;> omega
    · have hd12 : intVecSupDist g₁ g₂ ≤ 8 * adjRadius n ℓ := by
        have ht := intVecSupDist_triangle g₁ p.1 g₂
        rw [Descriptive.intVecSupDist_comm p.1 g₂] at ht
        have h4 := four_mul_radius_add_margin_le n ℓ; omega
      have hsep := (D.faceSep x g₁ g₂ j₁ j₂ R₁ R₂ hge hd12 hbox₁ hbox₂).2 c _ hf₁ _ hf₂
      have hQle := Q.le c
      rw [abs_sub_comm, abs_of_nonneg (by omega)] at hsep
      exact hsep
  have hnat := Q.natCast_sideLen c
  omega

/-- The global regulated partition of `X` induced by the recursive division of `D`. -/
def divPartition {n ℓ K : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (D : OrthogonalBoxData n ℓ K (X := X)) : Set (Set X) :=
  {A : Set X | ∃ x : X, A = (fun g : Fin n → ℤ ↦ g +ᵥ x) '' (divRegionMap D x).toSet}

lemma divPartition_def {n ℓ K : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (D : OrthogonalBoxData n ℓ K (X := X)) :
    divPartition D =
      {A : Set X | ∃ x : X, A = (fun g : Fin n → ℤ ↦ g +ᵥ x) '' (divRegionMap D x).toSet} := by
  rfl

/-- `divPartition D` is an action regulated partition of `X`. -/
theorem isActionRegulatedPartition_divPartition {n ℓ K : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (hfree : IsFreeAddAction n X) (D : OrthogonalBoxData n ℓ K (X := X)) :
    IsActionRegulatedPartition n (divPartition D) :=
  (isActionRegulatedPartition_of_regionMap hfree (divRegionMap D)
    (divRegionMap_zero_mem D) (fun x _ hg ↦ divRegionMap_shift D x hg)).1

/-- For `2 ≤ ℓ`, `divPartition D` is a nondegenerate regulated partition of `X`. -/
theorem isNondegenerateActionPartition_divPartition {n ℓ K : ℕ} (hℓ : 2 ≤ ℓ)
    {X : Type*} [AddAction (Fin n → ℤ) X] (hfree : IsFreeAddAction n X)
    (D : OrthogonalBoxData n ℓ K (X := X)) :
    IsNondegenerateActionPartition n (divPartition D) :=
  (isActionRegulatedPartition_of_regionMap hfree (divRegionMap D)
    (divRegionMap_zero_mem D) (fun x _ hg ↦ divRegionMap_shift D x hg)).2.2.2
    fun x i ↦ by have := divRegionMap_sideLen_ge (by omega : 1 ≤ ℓ) D x i; omega

private lemma divRegionMap_local_eq {n ℓ K : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (D : OrthogonalBoxData n ℓ K (X := X)) {x₁ x₂ : X}
    (hloc : ∀ u ∈ supBallFinset n (3 * (adjRadius n ℓ + adjMargin n ℓ)),
      D.boxAt (u +ᵥ x₁) = D.boxAt (u +ᵥ x₂)) :
    divRegionMap D x₁ = divRegionMap D x₂ := by
  have hown_eq : ownerAt D x₁ = ownerAt D x₂ := by
    refine (ownerAt_eq_of_isOwnerAt D x₂ ⟨?_, (ownerAt_spec D x₁).2.1, ?_⟩).symm
    · have hd := dist_le_radius_add_margin_of_mem_rectShift D (ownerAt_spec D x₁).1
        (ownerAt_spec D x₁).2.1
      rw [Descriptive.intVecSupDist_def, zero_sub, Descriptive.intVecSupNorm_neg] at hd
      rw [← hloc _ (Descriptive.mem_supBallFinset_iff.mpr (by omega))]
      exact (ownerAt_spec D x₁).1
    · intro g' j' R' hbox' h0'
      have hd := dist_le_radius_add_margin_of_mem_rectShift D hbox' h0'
      rw [Descriptive.intVecSupDist_def, zero_sub, Descriptive.intVecSupNorm_neg] at hd
      exact (ownerAt_spec D x₁).2.2 g' j' R'
        (by rwa [hloc _ (Descriptive.mem_supBallFinset_iff.mpr (by omega))]) h0'
  have hobs_eq : obstaclesAt D x₁ = obstaclesAt D x₂ := by
    classical
    dsimp only [obstaclesAt]; rw [hown_eq]
    congr 1
    refine Finset.biUnion_congr rfl fun h hh ↦ ?_
    have hd1 := dist_le_radius_add_margin_of_mem_rectShift D (ownerAt_spec D x₂).1
      (ownerAt_spec D x₂).2.1
    rw [Descriptive.intVecSupDist_def, zero_sub, Descriptive.intVecSupNorm_neg] at hd1
    have hd2 := Descriptive.mem_supBallFinset_iff.mp hh
    have hd12 : intVecSupNorm ((ownerAt D x₂).1 + h) ≤ 3 * (adjRadius n ℓ + adjMargin n ℓ) :=
      (Descriptive.intVecSupNorm_add_le _ _).trans (by omega)
    rw [hloc _ (Descriptive.mem_supBallFinset_iff.mpr hd12)]
  dsimp only [divRegionMap]; rw [hown_eq, hobs_eq]

/-- If `D.boxAt` has fibers in a shift-closed family `ℱ`, then every same-piece relation fiber of
`divPartition D` lies in `ℱ`. -/
theorem divPartition_fiber_mem_shiftClosed {n ℓ K : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (hfree : IsFreeAddAction n X) {ℱ : Set (Set X)} (hℱ : IsShiftClosed n ℱ)
    (D : OrthogonalBoxData n ℓ K (X := X))
    (hmeas : ∀ v : Option (Fin K × GenIntRect n), {x : X | D.boxAt x = v} ∈ ℱ)
    (g : Fin n → ℤ) :
    {u : X | ∃ A ∈ divPartition D, u ∈ A ∧ g +ᵥ u ∈ A} ∈ ℱ := by
  classical
  have hrel := (isActionRegulatedPartition_of_regionMap hfree (divRegionMap D)
    (divRegionMap_zero_mem D) (fun x _ hg ↦ divRegionMap_shift D x hg)).2.1 g
  rw [divPartition_def, hrel]
  set M := adjRadius n ℓ + adjMargin n ℓ
  set B := supBallFinset n (3 * M)
  let rectFin : Finset (GenIntRect n) :=
    ((supBallFinset n M ×ˢ supBallFinset n M).filter fun p ↦ ∀ c, p.1 c ≤ p.2 c).attach.image
      fun p ↦ ⟨p.1.1, p.1.2, (Finset.mem_filter.mp p.2).2⟩
  let S : Finset (Option (Fin K × GenIntRect n)) :=
    insert none (((Finset.univ : Finset (Fin K)) ×ˢ rectFin).image Option.some)
  have hS_mem : ∀ x : X, D.boxAt x ∈ S := fun x ↦ by
    cases h : D.boxAt x with
    | none => exact Finset.mem_insert_self _ _
    | some p =>
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
      refine Finset.mem_image.mpr ⟨⟨(p.2.lower, p.2.upper), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Descriptive.mem_supBallFinset_iff.mpr (by
            rw [Descriptive.intVecSupNorm_le_iff]
            exact fun c ↦ natAbs_le_of_bounds (D.bounds x p.1 p.2 h c).1
              (by have := D.bounds x p.1 p.2 h c; dsimp only; omega)),
          Descriptive.mem_supBallFinset_iff.mpr (by
            rw [Descriptive.intVecSupNorm_le_iff]
            exact fun c ↦ natAbs_le_of_bounds
              (by have := D.bounds x p.1 p.2 h c; dsimp only; omega)
              (D.bounds x p.1 p.2 h c).2.2.2)⟩,
          p.2.le⟩⟩, Finset.mem_attach _ _, rfl⟩
  let φ : (B → Option (Fin K × GenIntRect n)) → Bool := fun cfg ↦
    if h : ∃ x : X, (fun u : B ↦ D.boxAt (u.1 +ᵥ x)) = cfg then
      decide (g ∈ (divRegionMap D h.choose).toSet)
    else false
  have heq : {u : X | g ∈ (divRegionMap D u).toSet} =
      {u : X | φ (fun v : B ↦ D.boxAt (v.1 +ᵥ u)) = true} := by
    ext u
    change g ∈ (divRegionMap D u).toSet ↔ φ (fun v : B ↦ D.boxAt (v.1 +ᵥ u)) = true
    have hex : ∃ x : X, (fun v : B ↦ D.boxAt (v.1 +ᵥ x)) = fun v : B ↦ D.boxAt (v.1 +ᵥ u) :=
      ⟨u, rfl⟩
    dsimp only [φ]
    rw [dite_eq_left_of_eq_true (eq_true hex),
      divRegionMap_local_eq D fun v hv ↦ congr_fun hex.choose_spec ⟨v, hv⟩]
    simp
  rw [heq]
  exact hℱ.fiber_mem_of_local_rule hS_mem (fun a _ ↦ hmeas a) B φ true

/-- If `D.boxAt` has clopen fibers under a continuous free action, then `divPartition D` is a
clopen regulated partition. -/
theorem isClopenRegulatedPartition_divPartition {n ℓ K : ℕ} {X : Type*} [TopologicalSpace X]
    [AddAction (Fin n → ℤ) X] (hfree : IsFreeAddAction n X) (hcont : IsContinuousAddAction n X)
    (D : OrthogonalBoxData n ℓ K (X := X))
    (hclop : ∀ v : Option (Fin K × GenIntRect n), IsClopen {x : X | D.boxAt x = v}) :
    IsClopenRegulatedPartition n (divPartition D) := by
  rw [isClopenRegulatedPartition_def]
  exact ⟨isActionRegulatedPartition_divPartition hfree D,
    fun g ↦ divPartition_fiber_mem_shiftClosed hfree (isShiftClosed_isClopen hcont) D hclop g⟩

/-- If `D.boxAt` has Borel measurable fibers under a Borel free action, then `divPartition D` is a
Borel regulated partition. -/
theorem isBorelRegulatedPartition_divPartition {n ℓ K : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] (hfree : IsFreeAddAction n X) (hborel : IsBorelAddAction n X)
    (D : OrthogonalBoxData n ℓ K (X := X))
    (hmeas : ∀ v : Option (Fin K × GenIntRect n), MeasurableSet {x : X | D.boxAt x = v}) :
    IsBorelRegulatedPartition n (divPartition D) := by
  rw [isBorelRegulatedPartition_def]
  exact ⟨isActionRegulatedPartition_divPartition hfree D,
    fun g ↦ divPartition_fiber_mem_shiftClosed hfree (isShiftClosed_measurableSet hborel) D hmeas g⟩

end GlobalPartition

/-! ### 4. Real-Face Provenance and Crossing Invariants -/

section RealFaceProvenance

/-- Marker `(g, j, R)` at orbit basepoint `x` lies in the local provenance neighborhood of `y` and
has a coordinate-`c` face on the hyperplane `z c = y c`. -/
def HasMarkerFaceAt {n ℓ K : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (D : OrthogonalBoxData n ℓ K (X := X)) (x : X) (y : Fin n → ℝ) (c : Fin n)
    (g : Fin n → ℤ) (j : Fin K) (R : GenIntRect n) : Prop :=
  D.boxAt (g +ᵥ x) = some (j, R) ∧
    intVecSupDist g (fun d ↦ ⌊y d + 1 / 2⌋) ≤ 3 * (adjRadius n ℓ + adjMargin n ℓ) + 1 ∧
    (y c = (intRectCube (rectShift g R)).lower c ∨
      y c = (intRectCube (rectShift g R)).upper c)

lemma hasMarkerFaceAt_def {n ℓ K : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (D : OrthogonalBoxData n ℓ K (X := X)) (x : X) (y : Fin n → ℝ) (c : Fin n)
    (g : Fin n → ℤ) (j : Fin K) (R : GenIntRect n) :
    HasMarkerFaceAt D x y c g j R =
      (D.boxAt (g +ᵥ x) = some (j, R) ∧
        intVecSupDist g (fun d ↦ ⌊y d + 1 / 2⌋) ≤ 3 * (adjRadius n ℓ + adjMargin n ℓ) + 1 ∧
        (y c = (intRectCube (rectShift g R)).lower c ∨
          y c = (intRectCube (rectShift g R)).upper c)) := by
  rfl

/-- Coordinate `c₁` crosses coordinate `c₂` at `y` with respect to `P` (Section 6): on both sides
of the hyperplane `z c₂ = y c₂`, some box `Q ∈ P` containing `y` has a `c₁`-face at `y`. -/
def IsCrossingAt {n : ℕ} (P : Set (Box (Fin n))) (y : Fin n → ℝ) (c₁ c₂ : Fin n) : Prop :=
  (∃ Q ∈ P, y ∈ Box.Icc Q ∧ boundaryIncidence Q y c₁ ≠ 0 ∧ Q.lower c₂ < y c₂) ∧
    (∃ Q ∈ P, y ∈ Box.Icc Q ∧ boundaryIncidence Q y c₁ ≠ 0 ∧ y c₂ < Q.upper c₂)

lemma isCrossingAt_def {n : ℕ} (P : Set (Box (Fin n))) (y : Fin n → ℝ) (c₁ c₂ : Fin n) :
    IsCrossingAt P y c₁ c₂ =
      ((∃ Q ∈ P, y ∈ Box.Icc Q ∧ boundaryIncidence Q y c₁ ≠ 0 ∧ Q.lower c₂ < y c₂) ∧
        (∃ Q ∈ P, y ∈ Box.Icc Q ∧ boundaryIncidence Q y c₁ ≠ 0 ∧ y c₂ < Q.upper c₂)) := by
  rfl

private lemma exists_snap_near_of_mem_intRectCube {n : ℕ} {Q : GenIntRect n} {y : Fin n → ℝ}
    (hy : y ∈ Box.Icc (intRectCube Q)) :
    ∃ z ∈ Q.toSet, intVecSupDist z (fun d ↦ ⌊y d + 1 / 2⌋) ≤ 1 := by
  rw [boxIcc_intRectCube_eq_biUnion] at hy
  rcases Set.mem_iUnion₂.mp hy with ⟨z, hzQ, hyz⟩
  refine ⟨z, hzQ, ?_⟩
  rw [Descriptive.intVecSupDist_def, Descriptive.intVecSupNorm_le_iff]
  intro d
  have hzd := mem_boxIcc_iff.mp hyz d
  simp only [intPointCube_lower, intPointCube_upper] at hzd
  have hfl1 : (⌊y d + 1 / 2⌋ : ℝ) ≤ y d + 1 / 2 := Int.floor_le _
  have hfl2 : y d + 1 / 2 < (⌊y d + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : z d ≤ ⌊y d + 1 / 2⌋ := by
    have : (z d : ℝ) < (⌊y d + 1 / 2⌋ : ℝ) + 1 := by linarith
    have : z d < ⌊y d + 1 / 2⌋ + 1 := by exact_mod_cast this
    omega
  have h2 : ⌊y d + 1 / 2⌋ ≤ z d + 1 := by
    have : (⌊y d + 1 / 2⌋ : ℝ) ≤ (z d : ℝ) + 1 := by linarith
    exact_mod_cast this
  exact natAbs_le_of_bounds (by simp only [Pi.sub_apply]; omega)
    (by simp only [Pi.sub_apply]; omega)

private lemma intRectCube_bounds_of_subset {n : ℕ} {A B : GenIntRect n} (h : A.toSet ⊆ B.toSet)
    (c : Fin n) :
    (intRectCube B).lower c ≤ (intRectCube A).lower c ∧
      (intRectCube A).upper c ≤ (intRectCube B).upper c := by
  have hlo : B.lower c ≤ A.lower c := (h (fun d ↦ ⟨le_rfl, A.le d⟩) c).1
  have hhi : A.upper c ≤ B.upper c := (h (fun d ↦ ⟨A.le d, le_rfl⟩) c).2
  simp only [intRectCube_lower, intRectCube_upper]
  constructor <;> linarith [Int.cast_le (R := ℝ).mpr hlo, Int.cast_le (R := ℝ).mpr hhi]

private lemma exists_sep_coord_of_disjoint {n : ℕ} {A B : GenIntRect n}
    (h : Disjoint A.toSet B.toSet) :
    ∃ c : Fin n, (intRectCube A).upper c ≤ (intRectCube B).lower c ∨
      (intRectCube B).upper c ≤ (intRectCube A).lower c := by
  by_contra hno; push Not at hno
  have hw : (fun c ↦ max (A.lower c) (B.lower c)) ∈ A.toSet ∩ B.toSet := by
    refine ⟨fun c ↦ ⟨le_max_left _ _, ?_⟩, fun c ↦ ⟨le_max_right _ _, ?_⟩⟩
    · have hc := (hno c).1
      simp only [intRectCube_lower, intRectCube_upper] at hc
      have : (B.lower c : ℝ) < (A.upper c : ℝ) + 1 := by linarith
      have : B.lower c < A.upper c + 1 := by exact_mod_cast this
      exact max_le (A.le c) (by omega)
    · have hc := (hno c).2
      simp only [intRectCube_lower, intRectCube_upper] at hc
      have : (A.lower c : ℝ) < (B.upper c : ℝ) + 1 := by linarith
      have : A.lower c < B.upper c + 1 := by exact_mod_cast this
      exact max_le (by omega) (B.le c)
  exact Set.disjoint_left.mp h hw.1 hw.2

/-- Uniqueness of the marker box generating a real coordinate face at `y` (when `1 ≤ ℓ`). -/
theorem divPartition_real_face_unique {n ℓ K : ℕ} (hℓ : 1 ≤ ℓ)
    {X : Type*} [AddAction (Fin n → ℤ) X] (D : OrthogonalBoxData n ℓ K (X := X))
    (x : X) (y : Fin n → ℝ) (c : Fin n)
    {g₁ g₂ : Fin n → ℤ} {j₁ j₂ : Fin K} {R₁ R₂ : GenIntRect n}
    (h₁ : HasMarkerFaceAt D x y c g₁ j₁ R₁) (h₂ : HasMarkerFaceAt D x y c g₂ j₂ R₂) :
    g₁ = g₂ ∧ j₁ = j₂ ∧ R₁ = R₂ := by
  have hg : g₁ = g₂ := by
    by_contra hne
    have hd12 : intVecSupDist g₁ g₂ ≤ 8 * adjRadius n ℓ := by
      have ht := intVecSupDist_triangle g₁ (fun d ↦ ⌊y d + 1 / 2⌋) g₂
      rw [Descriptive.intVecSupDist_comm (fun d ↦ ⌊y d + 1 / 2⌋) g₂] at ht
      have h6 := six_mul_radius_add_margin_add_two_le (n := n) hℓ
      have := h₁.2.1; have := h₂.2.1; omega
    have hface_int : ∀ {g : Fin n → ℤ} {R : GenIntRect n},
        (y c = (intRectCube (rectShift g R)).lower c ∨
          y c = (intRectCube (rectShift g R)).upper c) →
        ∃ a ∈ ({(rectShift g R).lower c, (rectShift g R).upper c + 1} : Set ℤ),
          y c = (a : ℝ) - 1 / 2 := fun {g R} hf ↦ by
      rcases hf with hlo | hhi
      · exact ⟨(rectShift g R).lower c, Set.mem_insert _ _, by simpa [intRectCube_lower] using hlo⟩
      · exact ⟨(rectShift g R).upper c + 1, Set.mem_insert_of_mem _ rfl,
          by simp only [intRectCube_upper] at hhi; push_cast; linarith⟩
    obtain ⟨a₁, ha₁, hya₁⟩ := hface_int h₁.2.2
    obtain ⟨a₂, ha₂, hya₂⟩ := hface_int h₂.2.2
    have haeq : a₁ = a₂ := by exact_mod_cast (show (a₁ : ℝ) = (a₂ : ℝ) by linarith)
    have hsep := (D.faceSep x g₁ g₂ j₁ j₂ R₁ R₂ hne hd12 h₁.1 h₂.1).2 c a₁ ha₁ a₂ ha₂
    rw [haeq, sub_self, abs_zero] at hsep; omega
  subst hg
  have hbox := h₁.1.symm.trans h₂.1
  cases hbox; exact ⟨rfl, rfl, rfl⟩

/-- Owner and real-face provenance for any piece `Q ∈ orbitIntPartition n x (divPartition D)`
containing `y`: every boundary face of `intRectCube Q` at `y` comes either from `Q`'s owner box
or from a unique lower-layer obstacle box satisfying the Section 6 containment invariants. -/
theorem divPartition_piece_owner_and_provenance {n ℓ K : ℕ} (hℓ : 1 ≤ ℓ)
    {X : Type*} [AddAction (Fin n → ℤ) X] (hfree : IsFreeAddAction n X)
    (D : OrthogonalBoxData n ℓ K (X := X)) (x : X) (y : Fin n → ℝ)
    {Q : GenIntRect n} (hQ : Q ∈ orbitIntPartition n x (divPartition D))
    (hy : y ∈ Box.Icc (intRectCube Q)) :
    ∃ (g₀ : Fin n → ℤ) (j₀ : Fin K) (R₀ : GenIntRect n),
      D.boxAt (g₀ +ᵥ x) = some (j₀, R₀) ∧
      Q.toSet ⊆ (rectShift g₀ R₀).toSet ∧
      (∀ (g' : Fin n → ℤ) (j' : Fin K) (R' : GenIntRect n),
        D.boxAt (g' +ᵥ x) = some (j', R') → j' < j₀ → Disjoint Q.toSet (rectShift g' R').toSet) ∧
      ∀ c : Fin n, boundaryIncidence (intRectCube Q) y c ≠ 0 →
        HasMarkerFaceAt D x y c g₀ j₀ R₀ ∨
        ∃ (g' : Fin n → ℤ) (j' : Fin K) (R' : GenIntRect n),
          j' < j₀ ∧ HasMarkerFaceAt D x y c g' j' R' ∧
          (∀ d : Fin n, c < d →
            (intRectCube (rectShift g' R')).lower d ≤ (intRectCube Q).lower d ∧
            (intRectCube Q).upper d ≤ (intRectCube (rectShift g' R')).upper d) ∧
          (c.val = 0 → y ∈ Box.Icc (intRectCube (rectShift g' R'))) ∧
          (c.val = 1 → ∀ h0 : 0 < n,
            (intRectCube (rectShift g' R')).lower ⟨0, h0⟩ ≤ (intRectCube Q).upper ⟨0, h0⟩ ∧
            (intRectCube Q).lower ⟨0, h0⟩ ≤ (intRectCube (rectShift g' R')).upper ⟨0, h0⟩) := by
  classical
  have horb := (isActionRegulatedPartition_of_regionMap hfree (divRegionMap D)
    (divRegionMap_zero_mem D) (fun u _ hg ↦ divRegionMap_shift D u hg)).2.2.1 x
  rw [divPartition_def] at hQ; rw [horb] at hQ
  rcases hQ with ⟨h, rfl⟩
  set p := ownerAt D (h +ᵥ x)
  set g₀ := h + p.1
  set obs₀ := (obstaclesAt D (h +ᵥ x)).image (rectShift h)
  have hbox₀ : D.boxAt (g₀ +ᵥ x) = some (p.2.1, p.2.2) := by
    have : g₀ +ᵥ x = p.1 +ᵥ (h +ᵥ x) := by rw [← add_vadd, add_comm]
    rw [this]; exact (ownerAt_spec D (h +ᵥ x)).1
  have hQ_eq :
      rectShift h (divRegionMap D (h +ᵥ x)) = divRectLocal (rectShift g₀ p.2.2) obs₀ h := by
    dsimp only [divRegionMap, obs₀]
    rw [← divRectLocal_rectShift (inHole_divRegionMap D (h +ᵥ x)), ← rectShift_add, zero_add]
  have hhole : inHole (rectShift g₀ p.2.2) obs₀ h := by
    have h0 := inHole_rectShift_iff (g := h).mpr (inHole_divRegionMap D (h +ᵥ x))
    rwa [← rectShift_add, zero_add] at h0
  set Q := rectShift h (divRegionMap D (h +ᵥ x))
  have hsub := divRectLocal_subset hhole
  rw [← hQ_eq] at hsub
  obtain ⟨zy, hzyQ, hzy_snap⟩ := exists_snap_near_of_mem_intRectCube hy
  have hg₀_snap : intVecSupDist g₀ (fun d ↦ ⌊y d + 1 / 2⌋) ≤
      adjRadius n ℓ + adjMargin n ℓ + 1 := by
    have hd1 := dist_le_radius_add_margin_of_mem_rectShift D hbox₀ (hsub.1 hzyQ)
    have ht := intVecSupDist_triangle g₀ zy (fun d ↦ ⌊y d + 1 / 2⌋)
    rw [Descriptive.intVecSupDist_comm g₀ zy] at ht; omega
  refine ⟨g₀, p.2.1, p.2.2, hbox₀, hsub.1, ?_, ?_⟩
  · intro g' j' R' hbox' hlt
    refine Set.disjoint_left.mpr fun w hwQ hw' ↦ ?_
    have hmem_obs : rectShift (g' - h) R' ∈ obstaclesAt D (h +ᵥ x) := by
      rw [mem_obstaclesAt_iff]
      refine ⟨g' - h, j', R', by rw [← add_vadd, sub_add_cancel]; exact hbox', hlt,
        ⟨w - h, ?_, ?_⟩, rfl⟩
      · have hw0 := hsub.1 hwQ
        rw [mem_rectShift_toSet_iff] at hw0 ⊢; convert hw0 using 1; dsimp only [g₀]; abel
      · rw [mem_rectShift_toSet_iff] at hw' ⊢; convert hw' using 1; abel
    have hO : rectShift g' R' ∈ obs₀ := Finset.mem_image.mpr
      ⟨rectShift (g' - h) R', hmem_obs, by rw [← rectShift_add, add_sub_cancel]⟩
    exact Set.disjoint_left.mp (hsub.2 _ hO) hwQ hw'
  · intro c hbc
    have hmem_obs₀ : ∀ O ∈ obs₀, ∃ g' j' R', D.boxAt (g' +ᵥ x) = some (j', R') ∧ j' < p.2.1 ∧
        intVecSupDist g' (fun d ↦ ⌊y d + 1 / 2⌋) ≤ 3 * (adjRadius n ℓ + adjMargin n ℓ) + 1 ∧
        O = rectShift g' R' := by
      intro O hO
      rcases Finset.mem_image.mp hO with ⟨O', hO', rfl⟩
      rcases (mem_obstaclesAt_iff D (h +ᵥ x) O').mp hO' with
        ⟨g1, j', R', hbox1, hlt', ⟨w, hw1, hw2⟩, rfl⟩
      have hbox' : D.boxAt ((h + g1) +ᵥ x) = some (j', R') := by
        rw [add_comm, add_vadd]; exact hbox1
      have hw1' : w + h ∈ (rectShift g₀ p.2.2).toSet := by
        rw [mem_rectShift_toSet_iff] at hw1 ⊢; convert hw1 using 1; dsimp only [g₀]; abel
      have hw2' : w + h ∈ (rectShift (h + g1) R').toSet := by
        rw [mem_rectShift_toSet_iff] at hw2 ⊢; convert hw2 using 1; abel
      have hd1 := dist_le_radius_add_margin_of_mem_rectShift D hbox₀ hw1'
      have hd2 := dist_le_radius_add_margin_of_mem_rectShift D hbox' hw2'
      have ht1 := intVecSupDist_triangle (h + g1) (w + h) g₀
      rw [Descriptive.intVecSupDist_comm (h + g1) (w + h)] at ht1
      have ht2 := intVecSupDist_triangle (h + g1) g₀ (fun d ↦ ⌊y d + 1 / 2⌋)
      exact ⟨h + g1, j', R', hbox', hlt', by omega, (rectShift_add h g1 R').symm⟩
    have hface_y : y c = (intRectCube Q).lower c ∨ y c = (intRectCube Q).upper c := by
      by_contra hnot; push Not at hnot
      exact hbc (boundaryIncidence_eq_zero_iff.mpr hnot)
    let b : Bool := decide (y c = (intRectCube Q).upper c)
    have hyl : y c = ((if b then Q.upper c + 1 else Q.lower c : ℤ) : ℝ) - 1 / 2 := by
      rcases hface_y with hlo | hhi
      · have hne : y c ≠ (intRectCube Q).upper c := by
          have := (intRectCube Q).lower_lt_upper c; linarith
        simp only [b, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
        simpa [intRectCube_lower] using hlo
      · simp only [b, decide_eq_true hhi, ↓reduceIte]
        simp only [intRectCube_upper] at hhi; push_cast; linarith
    have hlo_mem : Q.lower ∈ Q.toSet := fun d ↦ ⟨le_rfl, Q.le d⟩
    have hhi_mem : Q.upper ∈ Q.toSet := fun d ↦ ⟨Q.le d, le_rfl⟩
    have hlo_hole : inHole (rectShift g₀ p.2.2) obs₀ Q.lower :=
      inHole_iff.mpr ⟨hsub.1 hlo_mem, fun O hO ↦ Set.disjoint_left.mp (hsub.2 O hO) hlo_mem⟩
    have hhi_hole : inHole (rectShift g₀ p.2.2) obs₀ Q.upper :=
      inHole_iff.mpr ⟨hsub.1 hhi_mem, fun O hO ↦ Set.disjoint_left.mp (hsub.2 O hO) hhi_mem⟩
    have hQ_lo : divRectLocal (rectShift g₀ p.2.2) obs₀ Q.lower = Q := by
      rw [hQ_eq]; exact divRectLocal_eq_of_mem hhole (hQ_eq ▸ hlo_mem)
    have hQ_hi : divRectLocal (rectShift g₀ p.2.2) obs₀ Q.upper = Q := by
      rw [hQ_eq]; exact divRectLocal_eq_of_mem hhole (hQ_eq ▸ hhi_mem)
    have hprov1 := divRectLocal_face_provenance hlo_hole c b
    have hprov2 := divRectLocal_face_provenance hhi_hole c b
    simp only [hQ_lo, hQ_hi] at hprov1 hprov2
    have hown_mk : (if b then Q.upper c + 1 else Q.lower c) =
        (if b then (rectShift g₀ p.2.2).upper c + 1 else (rectShift g₀ p.2.2).lower c) →
        HasMarkerFaceAt D x y c g₀ p.2.1 p.2.2 := fun hlvl ↦ by
      refine ⟨hbox₀, by omega, ?_⟩
      rw [hyl, hlvl]
      cases b
      · left; simp [intRectCube_lower]
      · right; simp [intRectCube_upper]; ring
    rcases hprov1 with h1 | ⟨O₁, hO₁, hf₁, hgt₁, _, hc1₁⟩
    · exact Or.inl (hown_mk h1)
    · rcases hprov2 with h2 | ⟨O₂, hO₂, hf₂, hgt₂, _, _⟩
      · exact Or.inl (hown_mk h2)
      · obtain ⟨g₁, j₁, R₁, hbox₁, hlt₁, hd₁, rfl⟩ := hmem_obs₀ O₁ hO₁
        obtain ⟨g₂, j₂, R₂, hbox₂, hlt₂, hd₂, rfl⟩ := hmem_obs₀ O₂ hO₂
        have hmf₁ : HasMarkerFaceAt D x y c g₁ j₁ R₁ := ⟨hbox₁, hd₁, by
          rcases hf₁ with hlo | hhi
          · left; rw [hyl, hlo, intRectCube_lower]
          · right; rw [hyl, hhi, intRectCube_upper]; push_cast; ring⟩
        have hmf₂ : HasMarkerFaceAt D x y c g₂ j₂ R₂ := ⟨hbox₂, hd₂, by
          rcases hf₂ with hlo | hhi
          · left; rw [hyl, hlo, intRectCube_lower]
          · right; rw [hyl, hhi, intRectCube_upper]; push_cast; ring⟩
        obtain ⟨rfl, rfl, rfl⟩ := divPartition_real_face_unique hℓ D x y c hmf₁ hmf₂
        have hgt : ∀ d : Fin n, c < d →
            (intRectCube (rectShift g₁ R₁)).lower d ≤ (intRectCube Q).lower d ∧
            (intRectCube Q).upper d ≤ (intRectCube (rectShift g₁ R₁)).upper d := fun d hd ↦ by
          simp only [intRectCube_lower, intRectCube_upper]
          exact ⟨by linarith [Int.cast_le (R := ℝ).mpr (hgt₁ d hd).1],
            by linarith [Int.cast_le (R := ℝ).mpr (hgt₂ d hd).2]⟩
        refine Or.inr ⟨g₁, j₁, R₁, hlt₁, hmf₁, hgt, fun hc0 ↦ ?_, fun hc1 h0 ↦ ?_⟩
        · refine mem_boxIcc_iff.mpr fun d ↦ ?_
          rcases eq_or_ne d c with rfl | hne
          · rcases hmf₁.2.2 with hlo | hhi
            · exact ⟨hlo.ge, hlo.le.trans ((intRectCube (rectShift g₁ R₁)).lower_lt_upper d).le⟩
            · exact ⟨((intRectCube (rectShift g₁ R₁)).lower_lt_upper d).le.trans hhi.ge, hhi.le⟩
          · have hd : c < d := by
              change c.val < d.val; have : d.val ≠ c.val := fun e ↦ hne (Fin.ext e); omega
            have hQyd := mem_boxIcc_iff.mp hy d
            exact ⟨(hgt d hd).1.trans hQyd.1, hQyd.2.trans (hgt d hd).2⟩
        · have hb1 := hc1₁ hc1 h0
          simp only [intRectCube_lower, intRectCube_upper]
          have h1 : ((rectShift g₁ R₁).lower ⟨0, h0⟩ : ℝ) ≤ (Q.upper ⟨0, h0⟩ : ℝ) + 1 := by
            exact_mod_cast hb1.1
          have h2 : (Q.lower ⟨0, h0⟩ : ℝ) - 1 ≤ ((rectShift g₁ R₁).upper ⟨0, h0⟩ : ℝ) := by
            exact_mod_cast hb1.2
          exact ⟨by linarith, by linarith⟩

/-- Coordinate `0` ($e_1$) is never passive: whenever `0` is a boundary vector of `y`, its unique
marker box contains `y`. -/
theorem divPartition_zero_active {n ℓ K : ℕ} (hℓ : 1 ≤ ℓ) (h0 : 0 < n)
    {X : Type*} [AddAction (Fin n → ℤ) X] (hfree : IsFreeAddAction n X)
    (D : OrthogonalBoxData n ℓ K (X := X)) (x : X) (y : Fin n → ℝ)
    (hb : IsBoundaryVec (inducedRealPartition (orbitIntPartition n x (divPartition D))) y
      ⟨0, h0⟩) :
    ∃ (g : Fin n → ℤ) (j : Fin K) (R : GenIntRect n),
      HasMarkerFaceAt D x y ⟨0, h0⟩ g j R ∧ y ∈ Box.Icc (intRectCube (rectShift g R)) := by
  rw [isBoundaryVec_def, inducedRealPartition_def] at hb
  rcases hb with ⟨B, ⟨Q, hQ, rfl⟩, hyQ, hbc⟩
  obtain ⟨g₀, j₀, R₀, _, hsub, _, hprov⟩ :=
    divPartition_piece_owner_and_provenance hℓ hfree D x y hQ hyQ
  rcases hprov ⟨0, h0⟩ hbc with hown | ⟨g', j', R', _, hmf, _, hc0, _⟩
  · refine ⟨g₀, j₀, R₀, hown, mem_boxIcc_iff.mpr fun d ↦ ?_⟩
    have hbd := intRectCube_bounds_of_subset hsub d
    have hyd := mem_boxIcc_iff.mp hyQ d
    exact ⟨hbd.1.trans hyd.1, hyd.2.trans hbd.2⟩
  · exact ⟨g', j', R', hmf, hc0 rfl⟩

/-- Non-crossing for two faces of the same marker box: if `c₁ < c₂` and both hyperplanes come from
the same marker `(g, j, R)`, then `c₁` does not cross `c₂` at `y`. -/
theorem divPartition_sameBox_noncrossing {n ℓ K : ℕ} (hℓ : 1 ≤ ℓ)
    {X : Type*} [AddAction (Fin n → ℤ) X] (hfree : IsFreeAddAction n X)
    (D : OrthogonalBoxData n ℓ K (X := X)) (x : X) (y : Fin n → ℝ)
    {c₁ c₂ : Fin n} (hlt : c₁ < c₂) {g : Fin n → ℤ} {j : Fin K} {R : GenIntRect n}
    (h₁ : HasMarkerFaceAt D x y c₁ g j R) (h₂ : HasMarkerFaceAt D x y c₂ g j R) :
    ¬ IsCrossingAt (inducedRealPartition (orbitIntPartition n x (divPartition D))) y c₁ c₂ := by
  have hbound : ∀ Q ∈ orbitIntPartition n x (divPartition D), y ∈ Box.Icc (intRectCube Q) →
      boundaryIncidence (intRectCube Q) y c₁ ≠ 0 →
      (intRectCube (rectShift g R)).lower c₂ ≤ (intRectCube Q).lower c₂ ∧
      (intRectCube Q).upper c₂ ≤ (intRectCube (rectShift g R)).upper c₂ := by
    intro Q hQ hyQ hbc
    obtain ⟨g₀, j₀, R₀, _, hsub, _, hprov⟩ :=
      divPartition_piece_owner_and_provenance hℓ hfree D x y hQ hyQ
    rcases hprov c₁ hbc with hown | ⟨g', j', R', _, hmf, hgt, _, _⟩
    · obtain ⟨rfl, rfl, rfl⟩ := divPartition_real_face_unique hℓ D x y c₁ hown h₁
      exact intRectCube_bounds_of_subset hsub c₂
    · obtain ⟨rfl, rfl, rfl⟩ := divPartition_real_face_unique hℓ D x y c₁ hmf h₁
      exact hgt c₂ hlt
  rw [isCrossingAt_def, inducedRealPartition_def]
  rintro ⟨⟨_, ⟨Q₁, hQ₁, rfl⟩, hy₁, hbc₁, hlo₁⟩, ⟨_, ⟨Q₂, hQ₂, rfl⟩, hy₂, hbc₂, hhi₂⟩⟩
  rcases h₂.2.2 with hlo | hhi
  · linarith [(hbound Q₁ hQ₁ hy₁ hbc₁).1]
  · linarith [(hbound Q₂ hQ₂ hy₂ hbc₂).2]

/-- Crossing contradiction when only coordinate `0` is active (Lemma `lem:crossing`): for `2 ≤ n`,
if `0` is a boundary vector at `y` and every coordinate `c > 0` is passive, then `1` does not
cross `0` at `y`. -/
theorem divPartition_passive_crossing_contradiction {n ℓ K : ℕ} (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ)
    {X : Type*} [AddAction (Fin n → ℤ) X] (hfree : IsFreeAddAction n X)
    (D : OrthogonalBoxData n ℓ K (X := X)) (x : X) (y : Fin n → ℝ)
    (hb0 : IsBoundaryVec (inducedRealPartition (orbitIntPartition n x (divPartition D))) y
      ⟨0, by omega⟩)
    (hpass : ∀ c : Fin n, 0 < c.val → ∀ g j R,
      HasMarkerFaceAt D x y c g j R → y ∉ Box.Icc (intRectCube (rectShift g R))) :
    ¬ IsCrossingAt (inducedRealPartition (orbitIntPartition n x (divPartition D))) y
      ⟨1, by omega⟩ ⟨0, by omega⟩ := by
  set c0 : Fin n := ⟨0, by omega⟩
  set c1 : Fin n := ⟨1, by omega⟩
  obtain ⟨g₀, j₀, R₀, hmf₀, hy₀⟩ := divPartition_zero_active hℓ (by omega) hfree D x y hb0
  have hno_straddle : ∀ Q ∈ orbitIntPartition n x (divPartition D), y ∈ Box.Icc (intRectCube Q) →
      ((intRectCube Q).lower c0 < y c0 → (intRectCube Q).upper c0 ≤ y c0) ∧
      (y c0 < (intRectCube Q).upper c0 → y c0 ≤ (intRectCube Q).lower c0) := by
    intro Q hQ hyQ
    obtain ⟨gq, jq, Rq, hboxq, hsubq, hdisjq, _⟩ :=
      divPartition_piece_owner_and_provenance hℓ hfree D x y hQ hyQ
    have hyq : y ∈ Box.Icc (intRectCube (rectShift gq Rq)) := mem_boxIcc_iff.mpr fun d ↦ by
      have hbd := intRectCube_bounds_of_subset hsubq d
      have hyd := mem_boxIcc_iff.mp hyQ d
      exact ⟨hbd.1.trans hyd.1, hyd.2.trans hbd.2⟩
    obtain ⟨zy, hzyQ, hzy_snap⟩ := exists_snap_near_of_mem_intRectCube hyQ
    have hgq_snap : intVecSupDist gq (fun d ↦ ⌊y d + 1 / 2⌋) ≤
        3 * (adjRadius n ℓ + adjMargin n ℓ) + 1 := by
      have hd1 := dist_le_radius_add_margin_of_mem_rectShift D hboxq (hsubq hzyQ)
      have ht := intVecSupDist_triangle gq zy (fun d ↦ ⌊y d + 1 / 2⌋)
      rw [Descriptive.intVecSupDist_comm gq zy] at ht; omega
    rcases lt_trichotomy jq j₀ with hlt | rfl | hgt
    · exfalso
      have hy_ioo : y ∈ Box.Ioo (intRectCube (rectShift gq Rq)) := mem_boxIoo_iff.mpr fun d ↦ by
        have hyd := mem_boxIcc_iff.mp hyq d
        have hne_lo : y d ≠ (intRectCube (rectShift gq Rq)).lower d := fun heq ↦ by
          by_cases hd0 : d = c0
          · subst hd0
            obtain ⟨_, hj, _⟩ := divPartition_real_face_unique hℓ D x y c0
              ⟨hboxq, hgq_snap, Or.inl heq⟩ hmf₀
            exact (ne_of_lt hlt) hj
          · exact hpass d (by have : d.val ≠ 0 := fun e ↦ hd0 (Fin.ext e); omega) gq jq Rq
              ⟨hboxq, hgq_snap, Or.inl heq⟩ hyq
        have hne_hi : y d ≠ (intRectCube (rectShift gq Rq)).upper d := fun heq ↦ by
          by_cases hd0 : d = c0
          · subst hd0
            obtain ⟨_, hj, _⟩ := divPartition_real_face_unique hℓ D x y c0
              ⟨hboxq, hgq_snap, Or.inr heq⟩ hmf₀
            exact (ne_of_lt hlt) hj
          · exact hpass d (by have : d.val ≠ 0 := fun e ↦ hd0 (Fin.ext e); omega) gq jq Rq
              ⟨hboxq, hgq_snap, Or.inr heq⟩ hyq
        exact ⟨lt_of_le_of_ne hyd.1 hne_lo.symm, lt_of_le_of_ne hyd.2 hne_hi⟩
      have hb0' := hb0
      rw [isBoundaryVec_def, inducedRealPartition_def] at hb0'
      rcases hb0' with ⟨_, ⟨Q', hQ', rfl⟩, hyQ', hbc'⟩
      obtain ⟨g', j', R', _, _, hdisj', hprov'⟩ :=
        divPartition_piece_owner_and_provenance hℓ hfree D x y hQ' hyQ'
      have hjlt : jq < j' := by
        rcases hprov' c0 hbc' with hown' | ⟨g'', j'', R'', hlt'', hmf'', _, _, _⟩
        · obtain ⟨_, rfl, _⟩ := divPartition_real_face_unique hℓ D x y c0 hown' hmf₀; exact hlt
        · obtain ⟨_, rfl, _⟩ := divPartition_real_face_unique hℓ D x y c0 hmf'' hmf₀
          exact hlt.trans hlt''
      obtain ⟨d, hd | hd⟩ := exists_sep_coord_of_disjoint (hdisj' gq jq Rq hboxq hjlt) <;>
        linarith [(mem_boxIcc_iff.mp hyQ' d).1, (mem_boxIcc_iff.mp hyQ' d).2,
          (mem_boxIoo_iff.mp hy_ioo d).1, (mem_boxIoo_iff.mp hy_ioo d).2]
    · have hgeq : gq = g₀ := by
        by_contra hne
        have hd12 : intVecSupDist gq g₀ ≤ 8 * adjRadius n ℓ := by
          have ht := intVecSupDist_triangle gq (fun d ↦ ⌊y d + 1 / 2⌋) g₀
          rw [Descriptive.intVecSupDist_comm (fun d ↦ ⌊y d + 1 / 2⌋) g₀] at ht
          have h6 := six_mul_radius_add_margin_add_two_le (n := n) hℓ
          have := hmf₀.2.1; omega
        exact (D.faceSep x gq g₀ jq jq Rq R₀ hne hd12 hboxq hmf₀.1).1 rfl
      subst hgeq; have hReq : Rq = R₀ := by have := hboxq.symm.trans hmf₀.1; cases this; rfl
      subst hReq
      have hbd := intRectCube_bounds_of_subset hsubq c0
      rcases hmf₀.2.2 with hlo | hhi
      · exact ⟨fun h ↦ absurd h (by linarith), fun _ ↦ by linarith⟩
      · exact ⟨fun _ ↦ by linarith, fun h ↦ absurd h (by linarith)⟩
    · obtain ⟨d, hd⟩ := exists_sep_coord_of_disjoint (hdisjq g₀ j₀ R₀ hmf₀.1 hgt)
      have hdc0 : d = c0 := by
        by_contra hne
        have hyd0 := mem_boxIcc_iff.mp hy₀ d
        have hpos : 0 < d.val := by have : d.val ≠ 0 := fun e ↦ hne (Fin.ext e); omega
        have hlt1 : (intRectCube (rectShift g₀ R₀)).lower d < y d :=
          lt_of_le_of_ne hyd0.1 fun e ↦ hpass d hpos g₀ j₀ R₀ ⟨hmf₀.1, hmf₀.2.1, Or.inl e.symm⟩ hy₀
        have hlt2 : y d < (intRectCube (rectShift g₀ R₀)).upper d :=
          lt_of_le_of_ne hyd0.2 fun e ↦ hpass d hpos g₀ j₀ R₀ ⟨hmf₀.1, hmf₀.2.1, Or.inr e⟩ hy₀
        rcases hd with h1 | h2 <;>
          linarith [(mem_boxIcc_iff.mp hyQ d).1, (mem_boxIcc_iff.mp hyQ d).2]
      subst hdc0
      rcases hd with h1 | h2 <;> rcases hmf₀.2.2 with hlo | hhi
      · exact ⟨fun _ ↦ by linarith, fun h ↦ absurd h (by linarith)⟩
      · exfalso; linarith [(intRectCube (rectShift g₀ R₀)).lower_lt_upper c0,
          (mem_boxIcc_iff.mp hyQ c0).2]
      · exfalso; linarith [(intRectCube (rectShift g₀ R₀)).lower_lt_upper c0,
          (mem_boxIcc_iff.mp hyQ c0).1]
      · exact ⟨fun h ↦ absurd h (by linarith), fun _ ↦ by linarith⟩
  rw [isCrossingAt_def, inducedRealPartition_def]
  rintro ⟨⟨_, ⟨Q₁, hQ₁, rfl⟩, hy₁, hbc₁, hlo₁⟩, ⟨_, ⟨Q₂, hQ₂, rfl⟩, hy₂, hbc₂, hhi₂⟩⟩
  have hex_obs : ∀ Q ∈ orbitIntPartition n x (divPartition D), y ∈ Box.Icc (intRectCube Q) →
      boundaryIncidence (intRectCube Q) y c1 ≠ 0 →
      ∃ g₁ j₁ R₁, HasMarkerFaceAt D x y c1 g₁ j₁ R₁ ∧
        (∀ d : Fin n, c1 < d →
          (intRectCube (rectShift g₁ R₁)).lower d ≤ y d ∧
          y d ≤ (intRectCube (rectShift g₁ R₁)).upper d) ∧
        (intRectCube (rectShift g₁ R₁)).lower c0 ≤ (intRectCube Q).upper c0 ∧
        (intRectCube Q).lower c0 ≤ (intRectCube (rectShift g₁ R₁)).upper c0 := by
    intro Q hQ hyQ hbc
    obtain ⟨g', j', R', _, hsub', _, hprov'⟩ :=
      divPartition_piece_owner_and_provenance hℓ hfree D x y hQ hyQ
    rcases hprov' c1 hbc with hown' | ⟨g₁, j₁, R₁, _, hmf₁, hgt₁, _, hc1₁⟩
    · exfalso; refine hpass c1 (by simp [c1]) g' j' R' hown' (mem_boxIcc_iff.mpr fun d ↦ ?_)
      have hbd := intRectCube_bounds_of_subset hsub' d
      have hyd := mem_boxIcc_iff.mp hyQ d
      exact ⟨hbd.1.trans hyd.1, hyd.2.trans hbd.2⟩
    · exact ⟨g₁, j₁, R₁, hmf₁, fun d hd ↦
        ⟨(hgt₁ d hd).1.trans (mem_boxIcc_iff.mp hyQ d).1,
          (mem_boxIcc_iff.mp hyQ d).2.trans (hgt₁ d hd).2⟩, hc1₁ rfl (by omega)⟩
  obtain ⟨g₁, j₁, R₁, hmf₁, hgt₁, hlo_c0, _⟩ := hex_obs Q₁ hQ₁ hy₁ hbc₁
  obtain ⟨g₂, j₂, R₂, hmf₂, _, _, hhi_c0⟩ := hex_obs Q₂ hQ₂ hy₂ hbc₂
  obtain ⟨rfl, rfl, rfl⟩ := divPartition_real_face_unique hℓ D x y c1 hmf₁ hmf₂
  have hy_in : y ∈ Box.Icc (intRectCube (rectShift g₁ R₁)) := mem_boxIcc_iff.mpr fun d ↦ by
    rcases lt_trichotomy d c1 with hlt | rfl | hgt
    · have hdc0 : d = c0 := Fin.ext (by change d.val < 1 at hlt; change d.val = 0; omega)
      subst hdc0
      exact ⟨hlo_c0.trans ((hno_straddle Q₁ hQ₁ hy₁).1 hlo₁),
        ((hno_straddle Q₂ hQ₂ hy₂).2 hhi₂).trans hhi_c0⟩
    · rcases hmf₁.2.2 with hlo | hhi
      · exact ⟨hlo.ge, hlo.le.trans ((intRectCube (rectShift g₁ R₁)).lower_lt_upper c1).le⟩
      · exact ⟨((intRectCube (rectShift g₁ R₁)).lower_lt_upper c1).le.trans hhi.ge, hhi.le⟩
    · exact hgt₁ d hgt
  exact hpass c1 (by simp [c1]) g₁ j₁ R₁ hmf₁ hy_in

/-- Whenever every coordinate is a boundary vector of `y` (for `2 ≤ n` and `1 ≤ ℓ`), there exist
two distinct coordinates `c₁ ≠ c₂` such that `c₁` does not cross `c₂` at `y`. -/
theorem divPartition_exists_noncrossing_of_all_boundary {n ℓ K : ℕ} (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ)
    {X : Type*} [AddAction (Fin n → ℤ) X] (hfree : IsFreeAddAction n X)
    (D : OrthogonalBoxData n ℓ K (X := X)) (x : X) (y : Fin n → ℝ)
    (hb : ∀ c : Fin n, IsBoundaryVec (inducedRealPartition (orbitIntPartition n x (divPartition D)))
      y c) :
    ∃ c₁ c₂ : Fin n, c₁ ≠ c₂ ∧
      ¬ IsCrossingAt (inducedRealPartition (orbitIntPartition n x (divPartition D))) y c₁ c₂ := by
  classical
  by_cases hpass : ∀ c : Fin n, 0 < c.val → ∀ g j R,
      HasMarkerFaceAt D x y c g j R → y ∉ Box.Icc (intRectCube (rectShift g R))
  · exact ⟨⟨1, by omega⟩, ⟨0, by omega⟩, by simp [Fin.ext_iff],
      divPartition_passive_crossing_contradiction hn hℓ hfree D x y (hb ⟨0, by omega⟩) hpass⟩
  · push Not at hpass
    obtain ⟨c_pos, hc_pos, g_pos, j_pos, R_pos, hmf_pos, hy_pos⟩ := hpass
    obtain ⟨g_0, j_0, R_0, hmf_0, hy_0⟩ :=
      divPartition_zero_active hℓ (by omega) hfree D x y (hb ⟨0, by omega⟩)
    let isAct (c : Fin n) (j : Fin K) : Prop :=
      ∃ g R, HasMarkerFaceAt D x y c g j R ∧ y ∈ Box.Icc (intRectCube (rectShift g R))
    let actLayers : Finset (Fin K) :=
      Finset.univ.filter fun j : Fin K ↦ ∃ c : Fin n, isAct c j
    have hne : actLayers.Nonempty :=
      ⟨j_0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨0, by omega⟩, g_0, R_0, hmf_0, hy_0⟩⟩⟩
    set j₁ := actLayers.min' hne
    obtain ⟨c₁, g₁, R₁, hmf₁, hy₁⟩ := (Finset.mem_filter.mp (Finset.min'_mem actLayers hne)).2
    by_cases htwo : ∃ d : Fin n, d ≠ c₁ ∧ HasMarkerFaceAt D x y d g₁ j₁ R₁
    · obtain ⟨d, hne_d, hmf_d⟩ := htwo
      rcases lt_or_gt_of_ne hne_d with hlt | hgt
      · exact ⟨d, c₁, hne_d, divPartition_sameBox_noncrossing hℓ hfree D x y hlt hmf_d hmf₁⟩
      · exact ⟨c₁, d, hne_d.symm, divPartition_sameBox_noncrossing hℓ hfree D x y hgt hmf₁ hmf_d⟩
    · push Not at htwo
      have hlt_of_ne : ∀ c' g' j' R', c' ≠ c₁ → HasMarkerFaceAt D x y c' g' j' R' →
          y ∈ Box.Icc (intRectCube (rectShift g' R')) → j₁ < j' :=
        fun c' g' j' R' hne' hmf' hy' ↦ by
        have hjle : j₁ ≤ j' := Finset.min'_le actLayers j'
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c', g', R', hmf', hy'⟩)
        refine lt_of_le_of_ne hjle fun heq ↦ ?_
        have hge : g₁ = g' := by
          by_contra hne_g
          have hd12 : intVecSupDist g₁ g' ≤ 8 * adjRadius n ℓ := by
            have ht := intVecSupDist_triangle g₁ (fun d ↦ ⌊y d + 1 / 2⌋) g'
            rw [Descriptive.intVecSupDist_comm (fun d ↦ ⌊y d + 1 / 2⌋) g'] at ht
            have h6 := six_mul_radius_add_margin_add_two_le (n := n) hℓ
            have := hmf₁.2.1; have := hmf'.2.1; omega
          exact (D.faceSep x g₁ g' j₁ j' R₁ R' hne_g hd12 hmf₁.1 hmf'.1).1 heq
        subst hge; subst heq
        have hReq : R₁ = R' := by have := hmf₁.1.symm.trans hmf'.1; cases this; rfl
        subst hReq; exact htwo c' hne' hmf'
      have hex2 : ∃ c₂ g₂ j₂ R₂, c₂ ≠ c₁ ∧ j₁ < j₂ ∧ HasMarkerFaceAt D x y c₂ g₂ j₂ R₂ := by
        by_cases hc10 : c₁ = ⟨0, by omega⟩
        · have hne_c : c_pos ≠ c₁ := by
            rw [hc10]; exact fun e ↦ by have := congr_arg Fin.val e; dsimp at this; omega
          exact ⟨c_pos, g_pos, j_pos, R_pos, hne_c,
            hlt_of_ne c_pos g_pos j_pos R_pos hne_c hmf_pos hy_pos, hmf_pos⟩
        · exact ⟨⟨0, by omega⟩, g_0, j_0, R_0, Ne.symm hc10,
            hlt_of_ne ⟨0, by omega⟩ g_0 j_0 R_0 (Ne.symm hc10) hmf_0 hy_0, hmf_0⟩
      obtain ⟨c₂, g₂, j₂, R₂, hne12, hjlt, hmf₂⟩ := hex2
      refine ⟨c₂, c₁, hne12, ?_⟩
      rw [isCrossingAt_def, inducedRealPartition_def]
      rintro ⟨⟨_, ⟨Q₁, hQ₁, rfl⟩, hyQ₁, hbc₁, hlo₁⟩, ⟨_, ⟨Q₂, hQ₂, rfl⟩, hyQ₂, hbc₂, hhi₂⟩⟩
      have hsep_c1 : ∀ Q ∈ orbitIntPartition n x (divPartition D), y ∈ Box.Icc (intRectCube Q) →
          boundaryIncidence (intRectCube Q) y c₂ ≠ 0 →
          (intRectCube Q).upper c₁ ≤ (intRectCube (rectShift g₁ R₁)).lower c₁ ∨
          (intRectCube (rectShift g₁ R₁)).upper c₁ ≤ (intRectCube Q).lower c₁ := by
        intro Q hQ hyQ hbc
        obtain ⟨gq, jq, Rq, _, _, hdisj, hprov⟩ :=
          divPartition_piece_owner_and_provenance hℓ hfree D x y hQ hyQ
        have hjq : j₁ < jq := by
          rcases hprov c₂ hbc with hown | ⟨g', j', R', hlt', hmf', _, _, _⟩
          · obtain ⟨_, rfl, _⟩ := divPartition_real_face_unique hℓ D x y c₂ hown hmf₂; exact hjlt
          · obtain ⟨_, rfl, _⟩ := divPartition_real_face_unique hℓ D x y c₂ hmf' hmf₂
            exact hjlt.trans hlt'
        obtain ⟨d, hd⟩ := exists_sep_coord_of_disjoint (hdisj g₁ j₁ R₁ hmf₁.1 hjq)
        have hdc1 : d = c₁ := by
          by_contra hne_d
          have hyd := mem_boxIcc_iff.mp hy₁ d
          have h1 : (intRectCube (rectShift g₁ R₁)).lower d < y d := lt_of_le_of_ne hyd.1 fun e ↦
            htwo d hne_d ⟨hmf₁.1, hmf₁.2.1, Or.inl e.symm⟩
          have h2 : y d < (intRectCube (rectShift g₁ R₁)).upper d := lt_of_le_of_ne hyd.2 fun e ↦
            htwo d hne_d ⟨hmf₁.1, hmf₁.2.1, Or.inr e⟩
          rcases hd with h | h <;>
            linarith [(mem_boxIcc_iff.mp hyQ d).1, (mem_boxIcc_iff.mp hyQ d).2]
        exact hdc1 ▸ hd
      rcases hmf₁.2.2 with hlo | hhi
      · rcases hsep_c1 Q₂ hQ₂ hyQ₂ hbc₂ with h | h
        · linarith
        · linarith [(intRectCube (rectShift g₁ R₁)).lower_lt_upper c₁,
            (mem_boxIcc_iff.mp hyQ₂ c₁).1]
      · rcases hsep_c1 Q₁ hQ₁ hyQ₁ hbc₁ with h | h
        · linarith [(intRectCube (rectShift g₁ R₁)).lower_lt_upper c₁,
            (mem_boxIcc_iff.mp hyQ₁ c₁).2]
        · linarith

end RealFaceProvenance

end Papers.arxiv_2603_04693

