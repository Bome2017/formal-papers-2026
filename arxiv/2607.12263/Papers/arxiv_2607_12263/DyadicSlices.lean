module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Roman Vershynin, "Random sets
   are close to low-discrepancy sets", arXiv:2607.12263v1, https://arxiv.org/abs/2607.12263v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12263.Uniformization
import Papers.arxiv_2607_12263.BinomialCoupling

/-!
# Dyadic Boxes, Lattice Boxes, Thin Slices, and Expected Maximum Slice Count

This module formalizes the dyadic-box, lattice-box, and thin-slice decomposition on `[0, 1]^d`
together with the multiplicity bound (`L^d` dyadic boxes per non-grid point), lattice-box dyadic
expansion (`≤ L^d` dyadic boxes), anchored-box approximation by a lattice box and `d` slices, and
the expected maximum slice sample count bound `4 * (N * 2^(-L) + log (d * 2^L))`.

## Main declarations

* `Papers.arxiv_2607_12263.dyadicInterval`, `Papers.arxiv_2607_12263.dyadicBox`,
  `Papers.arxiv_2607_12263.dyadicBoxIndices`, `Papers.arxiv_2607_12263.dyadicBoxes`:
  dyadic intervals `[j * 2^(-l), (j + 1) * 2^(-l)]` and product dyadic boxes of coordinate
  levels `< L`.
* `Papers.arxiv_2607_12263.card_dyadicBoxes_mem_le_of_not_dyadic`,
  `Papers.arxiv_2607_12263.ae_not_mem_dyadicGrid`: any point avoiding dyadic grid points lies in
  at most `L^d` dyadic boxes, and i.i.d. uniform-marginal samples avoid dyadic grid points a.s.
* `Papers.arxiv_2607_12263.latticeInterval`, `Papers.arxiv_2607_12263.latticeBox`,
  `Papers.arxiv_2607_12263.exists_dyadicBoxes_latticeBox_indicator_eq`: every lattice box
  `∏_{k} [0, j_k * 2^(-(L-1))]` decomposes on non-grid samples as a sum of indicators of at most
  `L^d` dyadic boxes of levels `< L`.
* `Papers.arxiv_2607_12263.sliceBox`, `Papers.arxiv_2607_12263.maxSliceCount`,
  `Papers.arxiv_2607_12263.anchoredBox_approx_latticeBox_slices`,
  `Papers.arxiv_2607_12263.expected_max_slice_count_le`: thin slices, anchored-box approximation
  by a lattice box and `d` slices, and the expected maximum slice sample count bound.

## Source correspondence

* `main.tex`:
  `\eqref{eq: slice}`, `\eqref{eq: slice count}`, and Steps 1–4 of `\label{prop_sparse_2}`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_12263

section DyadicSliceDecomposition

/-- Dyadic interval `[j * 2^(-l), (j + 1) * 2^(-l)] ⊆ ℝ`. -/
@[expose] noncomputable def dyadicInterval (l j : ℕ) : Set ℝ :=
  Set.Icc ((j : ℝ) * (1 / 2 : ℝ) ^ l) (((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ l)

/-- Definitional expansion of `dyadicInterval`. -/
lemma dyadicInterval_def (l j : ℕ) :
    dyadicInterval l j =
      Set.Icc ((j : ℝ) * (1 / 2 : ℝ) ^ l) (((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ l) := rfl

/-- Membership characterization for `dyadicInterval`. -/
@[grind =] theorem mem_dyadicInterval_iff {l j : ℕ} {y : ℝ} :
    y ∈ dyadicInterval l j ↔
      (j : ℝ) * (1 / 2 : ℝ) ^ l ≤ y ∧ y ≤ ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ l := by
  simp only [dyadicInterval_def, Set.mem_Icc]

/-- Every `dyadicInterval l j` is Borel measurable. -/
theorem measurableSet_dyadicInterval (l j : ℕ) : MeasurableSet (dyadicInterval l j) :=
  isClosed_Icc.measurableSet

/-- For `j < 2 ^ l`, `dyadicInterval l j ⊆ Set.Icc 0 1`. -/
theorem dyadicInterval_subset_Icc {l j : ℕ} (hj : j < 2 ^ l) :
    dyadicInterval l j ⊆ Set.Icc (0 : ℝ) 1 := by
  intro y hy; rw [mem_dyadicInterval_iff] at hy
  refine ⟨le_trans (by positivity) hy.1, hy.2.trans ?_⟩
  have hle : ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hj)
  calc ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ l
      ≤ ((2 ^ l : ℕ) : ℝ) * (1 / 2 : ℝ) ^ l := by gcongr
    _ = 1 := by push_cast; rw [← mul_pow]; norm_num

/-- Lebesgue measure of `dyadicInterval l j` is `(1 / 2 : ℝ) ^ l`. -/
theorem volume_real_dyadicInterval (l j : ℕ) :
    volume.real (dyadicInterval l j) = (1 / 2 : ℝ) ^ l := by
  rw [dyadicInterval_def, measureReal_def, Real.volume_Icc]
  have hlen : ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ l - (j : ℝ) * (1 / 2 : ℝ) ^ l =
      (1 / 2 : ℝ) ^ l := by push_cast; ring
  rw [hlen, ENNReal.toReal_ofReal (by positivity)]

/-- Product dyadic box `∏_{k : Fin d} dyadicInterval (l k) (j k)` in `Fin d → ℝ`. -/
@[expose] noncomputable def dyadicBox {d : ℕ} (l j : Fin d → ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun k ↦ dyadicInterval (l k) (j k)

/-- Definitional expansion of `dyadicBox`. -/
lemma dyadicBox_def {d : ℕ} (l j : Fin d → ℕ) :
    dyadicBox l j = Set.univ.pi fun k ↦ dyadicInterval (l k) (j k) := rfl

/-- Coordinatewise membership characterization for `dyadicBox`. -/
@[grind =] theorem mem_dyadicBox_iff {d : ℕ} {l j : Fin d → ℕ} {x : Fin d → ℝ} :
    x ∈ dyadicBox l j ↔ ∀ k : Fin d, x k ∈ dyadicInterval (l k) (j k) := by
  simp only [dyadicBox_def, Set.mem_univ_pi]

/-- Every `dyadicBox l j` is Borel measurable. -/
theorem measurableSet_dyadicBox {d : ℕ} (l j : Fin d → ℕ) : MeasurableSet (dyadicBox l j) :=
  (isClosed_set_pi fun _ _ ↦ isClosed_Icc).measurableSet

/-- When `∀ k, j k < 2 ^ l k`, `dyadicBox l j` is a subset of `unitCube d`. -/
theorem dyadicBox_subset_unitCube {d : ℕ} {l j : Fin d → ℕ} (hj : ∀ k : Fin d, j k < 2 ^ l k) :
    dyadicBox l j ⊆ unitCube d := fun _ hx ↦
  mem_unitCube_iff.mpr fun k ↦ dyadicInterval_subset_Icc (hj k) (mem_dyadicBox_iff.mp hx k)

/-- Finite index set of dyadic box parameters `(l, j)` with `l k < L` and `j k < 2 ^ l k`. -/
@[expose] def dyadicBoxIndices (d L : ℕ) : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
  (Finset.univ : Finset (Fin d → Fin L)).biUnion fun l ↦
    (Fintype.piFinset fun k : Fin d ↦ Finset.range (2 ^ (l k).1)).image fun j ↦
      (fun k ↦ (l k).1, j)

/-- Membership characterization for `dyadicBoxIndices`. -/
@[grind =] theorem mem_dyadicBoxIndices_iff {d L : ℕ} {p : (Fin d → ℕ) × (Fin d → ℕ)} :
    p ∈ dyadicBoxIndices d L ↔ (∀ k : Fin d, p.1 k < L) ∧ (∀ k : Fin d, p.2 k < 2 ^ p.1 k) := by
  simp only [dyadicBoxIndices, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨?_, fun ⟨hl, hj⟩ ↦ ⟨fun k ↦ ⟨p.1 k, hl k⟩, p.2, hj, rfl⟩⟩
  rintro ⟨l, j, hj, rfl⟩
  exact ⟨fun k ↦ (l k).2, hj⟩

/-- Finite family of all dyadic boxes in `[0, 1]^d` of coordinate levels `< L`. -/
@[expose] noncomputable def dyadicBoxes (d L : ℕ) : Finset (Set (Fin d → ℝ)) :=
  (dyadicBoxIndices d L).image fun p ↦ dyadicBox p.1 p.2

/-- Membership characterization for `dyadicBoxes`. -/
theorem mem_dyadicBoxes_iff {d L : ℕ} {B : Set (Fin d → ℝ)} :
    B ∈ dyadicBoxes d L ↔
      ∃ l j : Fin d → ℕ, (∀ k : Fin d, l k < L) ∧ (∀ k : Fin d, j k < 2 ^ l k) ∧
        dyadicBox l j = B := by
  simp only [dyadicBoxes, Finset.mem_image, mem_dyadicBoxIndices_iff, Prod.exists]
  tauto

private lemma card_filter_mem_dyadicInterval_le_one {l : ℕ} {y : ℝ}
    (hy : ∀ j : ℕ, y ≠ (j : ℝ) * (1 / 2 : ℝ) ^ l) :
    by classical exact ((Finset.range (2 ^ l)).filter fun j ↦ y ∈ dyadicInterval l j).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro j₁ hj₁ j₂ hj₂
  rw [Finset.mem_filter, mem_dyadicInterval_iff] at hj₁ hj₂
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have hsucc : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
    have hmid : ((j₁ + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ l ≤ (j₂ : ℝ) * (1 / 2 : ℝ) ^ l := by gcongr
    have hy_eq : y = (j₂ : ℝ) * (1 / 2 : ℝ) ^ l :=
      le_antisymm (hj₁.2.2.trans hmid) hj₂.2.1
    exact absurd hy_eq (hy j₂)
  · rfl
  · have hsucc : ((j₂ + 1 : ℕ) : ℝ) ≤ (j₁ : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)
    have hmid : ((j₂ + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ l ≤ (j₁ : ℝ) * (1 / 2 : ℝ) ^ l := by gcongr
    have hy_eq : y = (j₁ : ℝ) * (1 / 2 : ℝ) ^ l :=
      le_antisymm (hj₂.2.2.trans hmid) hj₁.2.1
    exact absurd hy_eq (hy j₁)

private def dyadicIntervalIndices1D (L : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range L).biUnion fun l ↦ (Finset.range (2 ^ l)).image fun j ↦ (l, j)

private lemma card_filter_mem_dyadicIntervalIndices1D_le (L : ℕ) {y : ℝ}
    (hy : ∀ l < L, ∀ j : ℕ, y ≠ (j : ℝ) * (1 / 2 : ℝ) ^ l) :
    by classical exact
      ((dyadicIntervalIndices1D L).filter fun p ↦ y ∈ dyadicInterval p.1 p.2).card ≤ L := by
  classical
  let S := (dyadicIntervalIndices1D L).filter fun p ↦ y ∈ dyadicInterval p.1 p.2
  have hmaps : ∀ p ∈ S, p.1 ∈ Finset.range L := by
    intro p hp
    simp only [S, dyadicIntervalIndices1D, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_image] at hp
    rcases hp with ⟨⟨l, hl, j, _, rfl⟩, _⟩
    exact Finset.mem_range.mpr hl
  have hfib : ∀ l ∈ Finset.range L, (S.filter fun p ↦ p.1 = l).card ≤ 1 := by
    intro l hl
    rw [Finset.mem_range] at hl
    have hsub : (S.filter fun p ↦ p.1 = l) ⊆
        ((Finset.range (2 ^ l)).filter fun j ↦ y ∈ dyadicInterval l j).image fun j ↦ (l, j) := by
      intro p hp
      simp only [S, dyadicIntervalIndices1D, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_image] at hp ⊢
      rcases hp with ⟨⟨⟨l', _, j, hj, rfl⟩, hym⟩, rfl⟩
      exact ⟨j, ⟨hj, hym⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (card_filter_mem_dyadicInterval_le_one (hy l hl)))
  calc S.card = ∑ l ∈ Finset.range L, (S.filter fun p ↦ p.1 = l).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _ ∈ Finset.range L, 1 := Finset.sum_le_sum hfib
    _ = L := by simp

/-- **Multiplicity bound (index level)**: any `x : Fin d → ℝ` avoiding dyadic grid points belongs
to at most `L ^ d` dyadic boxes of coordinate levels `< L`. -/
theorem card_dyadicBoxIndices_mem_le_of_not_dyadic {d : ℕ} (L : ℕ) {x : Fin d → ℝ}
    (hx : ∀ k : Fin d, ∀ l < L, ∀ j : ℕ, x k ≠ (j : ℝ) * (1 / 2 : ℝ) ^ l)
    [DecidablePred fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦ x ∈ dyadicBox p.1 p.2] :
    ((dyadicBoxIndices d L).filter fun p ↦ x ∈ dyadicBox p.1 p.2).card ≤ L ^ d := by
  classical
  let S₁ : Fin d → Finset (ℕ × ℕ) := fun k ↦
    (dyadicIntervalIndices1D L).filter fun q ↦ x k ∈ dyadicInterval q.1 q.2
  let emb : (Fin d → ℕ) × (Fin d → ℕ) → Fin d → ℕ × ℕ := fun p k ↦ (p.1 k, p.2 k)
  have hinj : Set.InjOn emb ↑((dyadicBoxIndices d L).filter fun p ↦ x ∈ dyadicBox p.1 p.2) := by
    intro p₁ _ p₂ _ heq
    ext k
    · exact congrArg Prod.fst (congrFun heq k)
    · exact congrArg Prod.snd (congrFun heq k)
  have hmaps : Set.MapsTo emb ↑((dyadicBoxIndices d L).filter fun p ↦ x ∈ dyadicBox p.1 p.2)
      ↑(Fintype.piFinset S₁) := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, mem_dyadicBoxIndices_iff, mem_dyadicBox_iff] at hp
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro k
    simp only [S₁, dyadicIntervalIndices1D, emb, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_image]
    exact ⟨⟨p.1 k, hp.1.1 k, p.2 k, hp.1.2 k, rfl⟩, hp.2 k⟩
  calc ((dyadicBoxIndices d L).filter fun p ↦ x ∈ dyadicBox p.1 p.2).card
      ≤ (Fintype.piFinset S₁).card := Finset.card_le_card_of_injOn emb hmaps hinj
    _ = ∏ k : Fin d, (S₁ k).card := Fintype.card_piFinset S₁
    _ ≤ ∏ _ : Fin d, L :=
        Finset.prod_le_prod fun k _ ↦ card_filter_mem_dyadicIntervalIndices1D_le L (hx k)
    _ = L ^ d := by simp

/-- **Multiplicity bound (set level)**: any `x : Fin d → ℝ` avoiding dyadic grid points belongs
to at most `L ^ d` sets in `dyadicBoxes d L`. -/
theorem card_dyadicBoxes_mem_le_of_not_dyadic {d : ℕ} (L : ℕ) {x : Fin d → ℝ}
    (hx : ∀ k : Fin d, ∀ l < L, ∀ j : ℕ, x k ≠ (j : ℝ) * (1 / 2 : ℝ) ^ l)
    [DecidablePred fun B : Set (Fin d → ℝ) ↦ x ∈ B] :
    ((dyadicBoxes d L).filter fun B ↦ x ∈ B).card ≤ L ^ d := by
  classical
  have hsub : ((dyadicBoxes d L).filter fun B ↦ x ∈ B) ⊆
      ((dyadicBoxIndices d L).filter fun p ↦ x ∈ dyadicBox p.1 p.2).image
        fun p ↦ dyadicBox p.1 p.2 := by
    intro B hB
    rw [Finset.mem_filter, dyadicBoxes, Finset.mem_image] at hB
    rcases hB with ⟨⟨p, hp, rfl⟩, hxB⟩
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hxB⟩, rfl⟩
  have hcard_eq : ((dyadicBoxIndices d L).filter fun p ↦ x ∈ dyadicBox p.1 p.2).card ≤ L ^ d := by
    convert card_dyadicBoxIndices_mem_le_of_not_dyadic L hx
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcard_eq)

/-- Under i.i.d. sampling from a law `μ` with uniform `[0, 1]` marginals, almost surely no
sample coordinate lies on any dyadic grid point `j * 2^(-l)`. -/
theorem ae_not_mem_dyadicGrid {d N : ℕ} {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ]
    (hmarg : ∀ k : Fin d, μ.map (fun z : Fin d → ℝ ↦ z k) = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    ∀ᵐ Z : Fin N → Fin d → ℝ ∂(Measure.pi fun _ : Fin N ↦ μ),
      ∀ (i : Fin N) (k : Fin d) (l j : ℕ), Z i k ≠ (j : ℝ) * (1 / 2 : ℝ) ^ l := by
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro k
  rw [ae_all_iff]; intro l; rw [ae_all_iff]; intro j
  let P := Measure.pi fun _ : Fin N ↦ μ
  have hcomp : (fun Z : Fin N → Fin d → ℝ ↦ Z i k) =
      (fun z : Fin d → ℝ ↦ z k) ∘ (fun Z : Fin N → Fin d → ℝ ↦ Z i) := rfl
  have hproj_ik : P.map (fun Z : Fin N → Fin d → ℝ ↦ Z i k) =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
    rw [hcomp, ← Measure.map_map (measurable_pi_apply k) (measurable_pi_apply i),
      (measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq, hmarg k]
  rw [ae_iff]
  have hpre : {Z : Fin N → Fin d → ℝ | ¬ Z i k ≠ (j : ℝ) * (1 / 2 : ℝ) ^ l} =
      (fun Z : Fin N → Fin d → ℝ ↦ Z i k) ⁻¹' {((j : ℝ) * (1 / 2 : ℝ) ^ l)} := by ext Z; simp
  have hmeas_ik : Measurable fun Z : Fin N → Fin d → ℝ ↦ Z i k :=
    (measurable_pi_apply k).comp (measurable_pi_apply i)
  rw [hpre, ← Measure.map_apply hmeas_ik (measurableSet_singleton _), hproj_ik,
    Measure.restrict_apply (measurableSet_singleton _)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton _)

/-- Lattice interval `[0, j * 2^(-(L - 1))] ⊆ ℝ`. -/
@[expose] noncomputable def latticeInterval (L j : ℕ) : Set ℝ :=
  Set.Icc 0 ((j : ℝ) * (1 / 2 : ℝ) ^ (L - 1))

/-- Definitional expansion of `latticeInterval`. -/
lemma latticeInterval_def (L j : ℕ) :
    latticeInterval L j = Set.Icc 0 ((j : ℝ) * (1 / 2 : ℝ) ^ (L - 1)) := rfl

/-- Membership characterization for `latticeInterval`. -/
@[grind =] theorem mem_latticeInterval_iff {L j : ℕ} {y : ℝ} :
    y ∈ latticeInterval L j ↔ 0 ≤ y ∧ y ≤ (j : ℝ) * (1 / 2 : ℝ) ^ (L - 1) := by
  simp only [latticeInterval_def, Set.mem_Icc]

/-- Every `latticeInterval L j` is Borel measurable. -/
theorem measurableSet_latticeInterval (L j : ℕ) : MeasurableSet (latticeInterval L j) :=
  isClosed_Icc.measurableSet

/-- Product lattice box `∏_{k : Fin d} latticeInterval L (j k)` in `Fin d → ℝ`. -/
@[expose] noncomputable def latticeBox {d : ℕ} (L : ℕ) (j : Fin d → ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun k ↦ latticeInterval L (j k)

/-- Definitional expansion of `latticeBox`. -/
lemma latticeBox_def {d : ℕ} (L : ℕ) (j : Fin d → ℕ) :
    latticeBox L j = Set.univ.pi fun k ↦ latticeInterval L (j k) := rfl

/-- Coordinatewise membership characterization for `latticeBox`. -/
@[grind =] theorem mem_latticeBox_iff {d : ℕ} {L : ℕ} {j : Fin d → ℕ} {x : Fin d → ℝ} :
    x ∈ latticeBox L j ↔ ∀ k : Fin d, x k ∈ latticeInterval L (j k) := by
  simp only [latticeBox_def, Set.mem_univ_pi]

/-- Every `latticeBox L j` is Borel measurable. -/
theorem measurableSet_latticeBox {d : ℕ} (L : ℕ) (j : Fin d → ℕ) :
    MeasurableSet (latticeBox L j) :=
  (isClosed_set_pi fun _ _ ↦ isClosed_Icc).measurableSet

/-- When `∀ k, j k ≤ 2 ^ (L - 1)`, `latticeBox L j` is a subset of `unitCube d`. -/
theorem latticeBox_subset_unitCube {d : ℕ} {L : ℕ} {j : Fin d → ℕ}
    (hj : ∀ k : Fin d, j k ≤ 2 ^ (L - 1)) :
    latticeBox L j ⊆ unitCube d := by
  intro x hx; rw [mem_latticeBox_iff] at hx; rw [mem_unitCube_iff]
  intro k
  obtain ⟨hx0, hxj⟩ := mem_latticeInterval_iff.mp (hx k)
  refine ⟨hx0, hxj.trans ?_⟩
  have hcast : ((j k : ℕ) : ℝ) ≤ ((2 ^ (L - 1) : ℕ) : ℝ) := Nat.cast_le.mpr (hj k)
  calc ((j k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (L - 1)
      ≤ ((2 ^ (L - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (L - 1) := by gcongr
    _ = 1 := by push_cast; rw [← mul_pow]; norm_num

private lemma two_pow_mul_half_pow_div_two (l : ℕ) :
    (2 : ℝ) ^ l * ((1 / 2 : ℝ) ^ l / 2) = 1 / 2 := by
  have h1 : (2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
  linarith

private lemma mem_dyadicInterval_succ_left_iff {l idx : ℕ} {y : ℝ} :
    y ∈ dyadicInterval (l + 1) idx ↔ 2 * y ∈ dyadicInterval l idx := by
  simp only [mem_dyadicInterval_iff]
  have hpow : (1 / 2 : ℝ) ^ (l + 1) = (1 / 2 : ℝ) ^ l / 2 := by ring
  rw [hpow]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma mem_dyadicInterval_succ_right_iff {l idx : ℕ} {y : ℝ} :
    y ∈ dyadicInterval (l + 1) (2 ^ l + idx) ↔ 2 * y - 1 ∈ dyadicInterval l idx := by
  simp only [mem_dyadicInterval_iff]
  have hpow : (1 / 2 : ℝ) ^ (l + 1) = (1 / 2 : ℝ) ^ l / 2 := by ring
  have h2pow := two_pow_mul_half_pow_div_two l
  rw [hpow]; push_cast
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

private lemma exists_dyadicIntervals_Icc_dyadic :
    ∀ (M j : ℕ), j ≤ 2 ^ M →
      ∃ I : Finset (ℕ × ℕ), I.card ≤ M + 1 ∧ (∀ p ∈ I, p.1 ≤ M ∧ p.2 < 2 ^ p.1) ∧
        ∀ y : ℝ, (∀ l ≤ M, ∀ a : ℕ, y ≠ (a : ℝ) * (1 / 2 : ℝ) ^ l) →
          (Set.Icc (0 : ℝ) ((j : ℝ) * (1 / 2 : ℝ) ^ M)).indicator (1 : ℝ → ℝ) y =
            ∑ p ∈ I, (dyadicInterval p.1 p.2).indicator (1 : ℝ → ℝ) y
  | 0, j, hj => by
      classical
      have hj01 : j = 0 ∨ j = 1 := by omega
      rcases hj01 with rfl | rfl
      · refine ⟨∅, by simp, by simp, fun y hy ↦ ?_⟩
        have hy0 : y ≠ 0 := by simpa using hy 0 le_rfl 0
        have hnot : y ∉ Set.Icc (0 : ℝ) (((0 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 0) := by
          simp only [Nat.cast_zero, pow_zero, zero_mul, Set.mem_Icc, not_and_or, not_le]
          rcases lt_or_gt_of_ne hy0 with hlt | hgt
          · exact Or.inl hlt
          · exact Or.inr hgt
        simp only [Set.indicator_apply, hnot, ↓reduceIte, Finset.sum_empty]
      · refine ⟨{(0, 0)}, by simp, by simp, fun y _ ↦ ?_⟩
        have hset : dyadicInterval 0 0 = Set.Icc (0 : ℝ) (((1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 0) := by
          simp [dyadicInterval]
        simp [hset]
  | M + 1, j, hj => by
      classical
      rcases eq_or_lt_of_le hj with rfl | hj_lt
      · refine ⟨{(0, 0)}, by simp, by simp, fun y _ ↦ ?_⟩
        have hset : dyadicInterval 0 0 =
            Set.Icc (0 : ℝ) (((2 ^ (M + 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1)) := by
          have h1 : (((2 ^ (M + 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1)) = 1 := by
            push_cast; rw [← mul_pow]; norm_num
          rw [dyadicInterval_def, h1]; simp
        simp [hset]
      · rcases le_or_gt j (2 ^ M) with hj_half | hj_gt
        · obtain ⟨I₀, hcard, hbnd, hsum⟩ := exists_dyadicIntervals_Icc_dyadic M j hj_half
          let shift : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 + 1, p.2)
          have hinj : Function.Injective shift := by
            intro p q h; rcases Prod.mk.inj h with ⟨h1, h2⟩
            exact Prod.ext (Nat.succ.inj h1) h2
          refine ⟨I₀.image shift, ?_, ?_, ?_⟩
          · rw [Finset.card_image_of_injective _ hinj]; omega
          · intro p hp
            rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
            obtain ⟨hq1, hq2⟩ := hbnd q hq
            exact ⟨Nat.succ_le_succ hq1,
              hq2.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))⟩
          · intro y hy
            rw [Finset.sum_image (fun p _ q _ h ↦ hinj h)]
            have hy2 : ∀ l ≤ M, ∀ a : ℕ, 2 * y ≠ (a : ℝ) * (1 / 2 : ℝ) ^ l := by
              intro l hl a heq
              apply hy (l + 1) (Nat.succ_le_succ hl) a
              have hpow : (1 / 2 : ℝ) ^ (l + 1) = (1 / 2 : ℝ) ^ l / 2 := by ring
              rw [hpow]; linarith
            have hmem_iff : y ∈ Set.Icc (0 : ℝ) ((j : ℝ) * (1 / 2 : ℝ) ^ (M + 1)) ↔
                2 * y ∈ Set.Icc (0 : ℝ) ((j : ℝ) * (1 / 2 : ℝ) ^ M) := by
              have hpow : (1 / 2 : ℝ) ^ (M + 1) = (1 / 2 : ℝ) ^ M / 2 := by ring
              rw [hpow]; simp only [Set.mem_Icc]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
                fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
            have hind_lhs : (Set.Icc (0 : ℝ) ((j : ℝ) * (1 / 2 : ℝ) ^ (M + 1))).indicator
                (1 : ℝ → ℝ) y =
                (Set.Icc (0 : ℝ) ((j : ℝ) * (1 / 2 : ℝ) ^ M)).indicator (1 : ℝ → ℝ) (2 * y) := by
              simp only [Set.indicator_apply, Pi.one_apply]
              exact if_congr hmem_iff rfl rfl
            rw [hind_lhs, hsum (2 * y) hy2]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            dsimp only [shift]
            rw [Set.indicator_apply, Set.indicator_apply]
            exact if_congr mem_dyadicInterval_succ_left_iff.symm rfl rfl
        · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_lt hj_gt
          have hj'_le : j' + 1 ≤ 2 ^ M := by
            have h2 : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by ring
            omega
          obtain ⟨I₀, hcard, hbnd, hsum⟩ :=
            exists_dyadicIntervals_Icc_dyadic M (j' + 1) hj'_le
          let shiftR : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 + 1, 2 ^ p.1 + p.2)
          have hinjR : Function.Injective shiftR := by
            intro p q h; rcases Prod.mk.inj h with ⟨h1, h2⟩
            have h1' : p.1 = q.1 := Nat.succ.inj h1
            rw [h1'] at h2; exact Prod.ext h1' (Nat.add_left_cancel h2)
          have hnot_mem : (1, 0) ∉ I₀.image shiftR := by
            intro hmem; rcases Finset.mem_image.mp hmem with ⟨q, _, hq⟩
            rcases Prod.mk.inj hq with ⟨h1, h2⟩
            have h1' : q.1 = 0 := Nat.succ.inj h1
            rw [h1'] at h2; simp at h2
          refine ⟨insert (1, 0) (I₀.image shiftR), ?_, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injective _ hinjR]
            omega
          · intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hp'
            · exact ⟨by omega, by norm_num⟩
            · rcases Finset.mem_image.mp hp' with ⟨q, hq, rfl⟩
              obtain ⟨hq1, hq2⟩ := hbnd q hq
              have hpow : 2 ^ (q.1 + 1) = 2 ^ q.1 + 2 ^ q.1 := by ring
              exact ⟨Nat.succ_le_succ hq1, by dsimp [shiftR]; omega⟩
          · intro y hy
            rw [Finset.sum_insert hnot_mem, Finset.sum_image (fun p _ q _ h ↦ hinjR h)]
            have hy_half : y ≠ 1 / 2 := by simpa using hy 1 (by omega) 1
            have hy2 : ∀ l ≤ M, ∀ a : ℕ, 2 * y - 1 ≠ (a : ℝ) * (1 / 2 : ℝ) ^ l := by
              intro l hl a heq
              apply hy (l + 1) (Nat.succ_le_succ hl) (2 ^ l + a)
              have hpow : (1 / 2 : ℝ) ^ (l + 1) = (1 / 2 : ℝ) ^ l / 2 := by ring
              have h2pow := two_pow_mul_half_pow_div_two l
              rw [hpow]; push_cast; nlinarith
            have hdy10 : dyadicInterval 1 0 = Set.Icc (0 : ℝ) (1 / 2) := by
              rw [dyadicInterval_def]; norm_num
            have hright_iff : 2 * y - 1 ∈ Set.Icc (0 : ℝ) (((j' + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ M) ↔
                y ∈ Set.Ioc (1 / 2 : ℝ) (((2 ^ M + j' + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1)) := by
              have hpow : (1 / 2 : ℝ) ^ (M + 1) = (1 / 2 : ℝ) ^ M / 2 := by ring
              have h2pow := two_pow_mul_half_pow_div_two M
              rw [hpow]; push_cast; simp only [Set.mem_Icc, Set.mem_Ioc]
              refine ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne (by nlinarith) hy_half.symm, by nlinarith⟩,
                fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
            have hrhs_eq : ∑ p ∈ I₀, (dyadicInterval (shiftR p).1 (shiftR p).2).indicator
                (1 : ℝ → ℝ) y =
                (Set.Ioc (1 / 2 : ℝ) (((2 ^ M + j' + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1))).indicator
                  (1 : ℝ → ℝ) y := by
              have hterm : ∑ p ∈ I₀, (dyadicInterval (shiftR p).1 (shiftR p).2).indicator
                  (1 : ℝ → ℝ) y =
                  ∑ p ∈ I₀, (dyadicInterval p.1 p.2).indicator (1 : ℝ → ℝ) (2 * y - 1) := by
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                dsimp only [shiftR]
                rw [Set.indicator_apply, Set.indicator_apply]
                exact if_congr mem_dyadicInterval_succ_right_iff rfl rfl
              rw [hterm, ← hsum (2 * y - 1) hy2]
              simp only [Set.indicator_apply, Pi.one_apply]
              exact if_congr hright_iff rfl rfl
            rw [hdy10, hrhs_eq]
            have hhalf_le : (1 / 2 : ℝ) ≤ (((2 ^ M + j' + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1)) := by
              have hpow : (1 / 2 : ℝ) ^ (M + 1) = (1 / 2 : ℝ) ^ M / 2 := by ring
              have h2pow := two_pow_mul_half_pow_div_two M
              rw [hpow]; push_cast
              have hpos : 0 ≤ ((j' : ℝ) + 1) * ((1 / 2 : ℝ) ^ M / 2) := by positivity
              nlinarith
            have hunion : Set.Icc (0 : ℝ) (((2 ^ M + j' + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1)) =
                Set.Icc (0 : ℝ) (1 / 2) ∪
                  Set.Ioc (1 / 2 : ℝ) (((2 ^ M + j' + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1)) :=
              (Set.Icc_union_Ioc_eq_Icc (by norm_num) hhalf_le).symm
            have hdisj : Disjoint (Set.Icc (0 : ℝ) (1 / 2))
                (Set.Ioc (1 / 2 : ℝ) (((2 ^ M + j' + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1))) :=
              Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt_of_ge hz1.2 hz2.1
            rw [hunion]
            exact congrFun (Set.indicator_union_of_disjoint hdisj _) y

/-- **Lattice-box decomposition into at most `L ^ d` dyadic boxes**: for `1 ≤ L`, any lattice box
`latticeBox L j` (`∀ k, j k ≤ 2 ^ (L - 1)`), and any sample `Z : Fin N → Fin d → ℝ` avoiding
dyadic grid points, there exists a subfamily `ℱ ⊆ dyadicBoxes d L` of cardinality at most `L ^ d`
whose indicator sum agrees with `(latticeBox L j).indicator 1` at every sample point `Z i`. -/
theorem exists_dyadicBoxes_latticeBox_indicator_eq {d N : ℕ} {L : ℕ} (hL : 1 ≤ L)
    {j : Fin d → ℕ} (hj : ∀ k : Fin d, j k ≤ 2 ^ (L - 1))
    {Z : Fin N → Fin d → ℝ}
    (hZ : ∀ (i : Fin N) (k : Fin d) (l a : ℕ), Z i k ≠ (a : ℝ) * (1 / 2 : ℝ) ^ l) :
    ∃ ℱ : Finset (Set (Fin d → ℝ)), ℱ ⊆ dyadicBoxes d L ∧ ℱ.card ≤ L ^ d ∧
      ∀ i : Fin N,
        (latticeBox L j).indicator (1 : (Fin d → ℝ) → ℝ) (Z i) =
          ∑ B ∈ ℱ, B.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) := by
  classical
  have h1d : ∀ k : Fin d, ∃ I : Finset (ℕ × ℕ), I.card ≤ L ∧
      (∀ p ∈ I, p.1 < L ∧ p.2 < 2 ^ p.1) ∧
      ∀ y : ℝ, (∀ l < L, ∀ a : ℕ, y ≠ (a : ℝ) * (1 / 2 : ℝ) ^ l) →
        (latticeInterval L (j k)).indicator (1 : ℝ → ℝ) y =
          ∑ p ∈ I, (dyadicInterval p.1 p.2).indicator (1 : ℝ → ℝ) y := by
    intro k
    obtain ⟨I, hcard, hbnd, hsum⟩ := exists_dyadicIntervals_Icc_dyadic (L - 1) (j k) (hj k)
    refine ⟨I, by omega, fun p hp ↦ ?_, fun y hy ↦ hsum y fun l hl a ↦ hy l (by omega) a⟩
    have hp1 := (hbnd p hp).1
    exact ⟨by omega, (hbnd p hp).2⟩
  choose I hI_card hI_bnd hI_sum using h1d
  let piI : Finset (∀ _ : Fin d, ℕ × ℕ) := Fintype.piFinset I
  let toBox : (∀ _ : Fin d, ℕ × ℕ) → Set (Fin d → ℝ) :=
    fun f ↦ dyadicBox (fun k ↦ (f k).1) (fun k ↦ (f k).2)
  refine ⟨piI.image toBox, ?_, ?_, ?_⟩
  · intro B hB
    rcases Finset.mem_image.mp hB with ⟨f, hf, rfl⟩
    rw [mem_dyadicBoxes_iff]
    rw [Fintype.mem_piFinset] at hf
    exact ⟨fun k ↦ (f k).1, fun k ↦ (f k).2,
      fun k ↦ (hI_bnd k (f k) (hf k)).1, fun k ↦ (hI_bnd k (f k) (hf k)).2, rfl⟩
  · calc (piI.image toBox).card ≤ piI.card := Finset.card_image_le
      _ = ∏ k : Fin d, (I k).card := Fintype.card_piFinset I
      _ ≤ ∏ _ : Fin d, L := Finset.prod_le_prod fun k _ ↦ hI_card k
      _ = L ^ d := by simp
  · intro i
    have huniq_box : ∀ f ∈ piI, ∀ g ∈ piI, Z i ∈ toBox f → Z i ∈ toBox g → f = g := by
      intro f hf g hg hZf hZg
      ext k
      · by_contra hne_fst
        have hne_pair : f k ≠ g k := fun h ↦ hne_fst (congrArg Prod.fst h)
        have hsum_le : ∑ p ∈ I k, (dyadicInterval p.1 p.2).indicator (1 : ℝ → ℝ) (Z i k) ≤ 1 := by
          rw [← hI_sum k (Z i k) (fun l _ a ↦ hZ i k l a)]
          exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
        have hpair_le :
            (dyadicInterval (f k).1 (f k).2).indicator (1 : ℝ → ℝ) (Z i k) +
              (dyadicInterval (g k).1 (g k).2).indicator (1 : ℝ → ℝ) (Z i k) ≤
            ∑ p ∈ I k, (dyadicInterval p.1 p.2).indicator (1 : ℝ → ℝ) (Z i k) :=
          Finset.add_le_sum
            (f := fun p : ℕ × ℕ ↦ (dyadicInterval p.1 p.2).indicator (1 : ℝ → ℝ) (Z i k))
            (fun p _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            (Fintype.mem_piFinset.mp hf k) (Fintype.mem_piFinset.mp hg k) hne_pair
        rw [Set.indicator_of_mem ((mem_dyadicBox_iff.mp hZf) k),
          Set.indicator_of_mem ((mem_dyadicBox_iff.mp hZg) k)] at hpair_le
        norm_num at hpair_le; linarith
      · by_contra hne_snd
        have hne_pair : f k ≠ g k := fun h ↦ hne_snd (congrArg Prod.snd h)
        have hsum_le : ∑ p ∈ I k, (dyadicInterval p.1 p.2).indicator (1 : ℝ → ℝ) (Z i k) ≤ 1 := by
          rw [← hI_sum k (Z i k) (fun l _ a ↦ hZ i k l a)]
          exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
        have hpair_le :
            (dyadicInterval (f k).1 (f k).2).indicator (1 : ℝ → ℝ) (Z i k) +
              (dyadicInterval (g k).1 (g k).2).indicator (1 : ℝ → ℝ) (Z i k) ≤
            ∑ p ∈ I k, (dyadicInterval p.1 p.2).indicator (1 : ℝ → ℝ) (Z i k) :=
          Finset.add_le_sum
            (f := fun p : ℕ × ℕ ↦ (dyadicInterval p.1 p.2).indicator (1 : ℝ → ℝ) (Z i k))
            (fun p _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            (Fintype.mem_piFinset.mp hf k) (Fintype.mem_piFinset.mp hg k) hne_pair
        rw [Set.indicator_of_mem ((mem_dyadicBox_iff.mp hZf) k),
          Set.indicator_of_mem ((mem_dyadicBox_iff.mp hZg) k)] at hpair_le
        norm_num at hpair_le; linarith
    have hprod_ind : (latticeBox L j).indicator (1 : (Fin d → ℝ) → ℝ) (Z i) =
        ∏ k : Fin d, (latticeInterval L (j k)).indicator (1 : ℝ → ℝ) (Z i k) := by
      by_cases hZi : Z i ∈ latticeBox L j
      · have hZi_k := mem_latticeBox_iff.mp hZi; simp [hZi, hZi_k]
      · rw [mem_latticeBox_iff, not_forall] at hZi
        obtain ⟨k₀, hk₀⟩ := hZi
        rw [Set.indicator_of_notMem]
        · exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (Set.indicator_of_notMem hk₀ _)).symm
        · rw [mem_latticeBox_iff, not_forall]; exact ⟨k₀, hk₀⟩
    have hbox_ind : ∀ f : ∀ _ : Fin d, ℕ × ℕ,
        (toBox f).indicator (1 : (Fin d → ℝ) → ℝ) (Z i) =
          ∏ k : Fin d, (dyadicInterval (f k).1 (f k).2).indicator (1 : ℝ → ℝ) (Z i k) := by
      intro f
      by_cases hZf : Z i ∈ toBox f
      · have hZf_k := mem_dyadicBox_iff.mp hZf; simp [hZf, hZf_k]
      · dsimp only [toBox] at hZf ⊢
        rw [mem_dyadicBox_iff, not_forall] at hZf
        obtain ⟨k₀, hk₀⟩ := hZf
        rw [Set.indicator_of_notMem]
        · exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (Set.indicator_of_notMem hk₀ _)).symm
        · rw [mem_dyadicBox_iff, not_forall]; exact ⟨k₀, hk₀⟩
    have hprod_sum : (∏ k : Fin d, ∑ p ∈ I k,
        (dyadicInterval p.1 p.2).indicator (1 : ℝ → ℝ) (Z i k)) =
        ∑ f ∈ piI, (toBox f).indicator (1 : (Fin d → ℝ) → ℝ) (Z i) := by
      rw [Finset.prod_univ_sum]
      exact Finset.sum_congr rfl fun f _ ↦ (hbox_ind f).symm
    rw [hprod_ind]
    simp_rw [fun k ↦ hI_sum k (Z i k) (fun l _ a ↦ hZ i k l a)]
    rw [hprod_sum]
    by_cases hex : ∃ f ∈ piI, Z i ∈ toBox f
    · obtain ⟨f₀, hf₀, hZf₀⟩ := hex
      have hlhs : ∑ f ∈ piI, (toBox f).indicator (1 : (Fin d → ℝ) → ℝ) (Z i) = 1 := by
        rw [Finset.sum_eq_single f₀]
        · exact Set.indicator_of_mem hZf₀ _
        · intro f hf hne
          exact Set.indicator_of_notMem (fun hZf ↦ hne (huniq_box f hf f₀ hf₀ hZf hZf₀)) _
        · intro hnot; exact absurd hf₀ hnot
      have hrhs : ∑ B ∈ piI.image toBox, B.indicator (1 : (Fin d → ℝ) → ℝ) (Z i) = 1 := by
        rw [Finset.sum_eq_single (toBox f₀)]
        · exact Set.indicator_of_mem hZf₀ _
        · intro B hB hne
          refine Set.indicator_of_notMem (fun hZB ↦ ?_) _
          rcases Finset.mem_image.mp hB with ⟨f, hf, rfl⟩
          exact hne (congrArg toBox (huniq_box f hf f₀ hf₀ hZB hZf₀))
        · intro hnot; exact absurd (Finset.mem_image_of_mem toBox hf₀) hnot
      rw [hlhs, hrhs]
    · push Not at hex
      rw [Finset.sum_eq_zero fun f hf ↦ Set.indicator_of_notMem (hex f hf) _,
        Finset.sum_eq_zero fun B hB ↦ ?_]
      rcases Finset.mem_image.mp hB with ⟨f, hf, rfl⟩
      exact Set.indicator_of_notMem (hex f hf) _

/-- Thin slice `∏_{i : Fin d} (if i = k then dyadicInterval (L - 1) j else Set.Icc 0 1)`
in `Fin d → ℝ`. -/
@[expose] noncomputable def sliceBox {d : ℕ} (L : ℕ) (k : Fin d) (j : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ if i = k then dyadicInterval (L - 1) j else Set.Icc 0 1

/-- Definitional expansion of `sliceBox`. -/
lemma sliceBox_def {d : ℕ} (L : ℕ) (k : Fin d) (j : ℕ) :
    sliceBox L k j =
      Set.univ.pi fun i ↦ if i = k then dyadicInterval (L - 1) j else Set.Icc 0 1 := rfl

/-- Coordinatewise membership characterization for `sliceBox`. -/
@[grind =] theorem mem_sliceBox_iff {d : ℕ} {L : ℕ} {k : Fin d} {j : ℕ} {x : Fin d → ℝ} :
    x ∈ sliceBox L k j ↔
      x k ∈ dyadicInterval (L - 1) j ∧ ∀ i : Fin d, i ≠ k → x i ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [sliceBox_def, Set.mem_univ_pi]
  refine ⟨fun hx ↦ ⟨by simpa using hx k, fun i hi ↦ by have h := hx i; rwa [ite_eq_right hi] at h⟩,
    fun ⟨hxk, hxi⟩ i ↦ ?_⟩
  by_cases hik : i = k
  · subst hik; simpa using hxk
  · rw [ite_eq_right hik]; exact hxi i hik

/-- Every `sliceBox L k j` is Borel measurable. -/
theorem measurableSet_sliceBox {d : ℕ} (L : ℕ) (k : Fin d) (j : ℕ) :
    MeasurableSet (sliceBox L k j) := by
  refine (isClosed_set_pi fun i _ ↦ ?_).measurableSet
  by_cases hik : i = k <;> simp [hik, dyadicInterval, isClosed_Icc]

/-- When `j < 2 ^ (L - 1)`, `sliceBox L k j` is a subset of `unitCube d`. -/
theorem sliceBox_subset_unitCube {d : ℕ} {L : ℕ} {k : Fin d} {j : ℕ} (hj : j < 2 ^ (L - 1)) :
    sliceBox L k j ⊆ unitCube d := by
  intro x hx; rw [mem_sliceBox_iff] at hx; rw [mem_unitCube_iff]
  intro i
  by_cases hik : i = k
  · subst hik; exact dyadicInterval_subset_Icc hj hx.1
  · exact hx.2 i hik

/-- Every `sliceBox L k j` is a dyadic box (`dyadicBox` with level `L - 1` at coordinate `k` and
level `0` at all other coordinates). -/
theorem sliceBox_eq_dyadicBox {d : ℕ} (L : ℕ) (k : Fin d) (j : ℕ) :
    sliceBox L k j =
      dyadicBox (fun i ↦ if i = k then L - 1 else 0) (fun i ↦ if i = k then j else 0) := by
  ext x
  simp only [sliceBox_def, dyadicBox_def, Set.mem_univ_pi]
  refine forall_congr' fun i ↦ ?_
  split_ifs
  · rfl
  · simp [dyadicInterval]

/-- When `1 ≤ L` and `j < 2 ^ (L - 1)`, `sliceBox L k j` belongs to `dyadicBoxes d L`. -/
theorem sliceBox_mem_dyadicBoxes {d : ℕ} {L : ℕ} (hL : 1 ≤ L) (k : Fin d) {j : ℕ}
    (hj : j < 2 ^ (L - 1)) :
    sliceBox L k j ∈ dyadicBoxes d L := by
  rw [sliceBox_eq_dyadicBox, mem_dyadicBoxes_iff]
  refine ⟨fun i ↦ if i = k then L - 1 else 0, fun i ↦ if i = k then j else 0, ?_, ?_, rfl⟩
  · intro i; dsimp only; split_ifs <;> omega
  · intro i; dsimp only; split_ifs
    · exact hj
    · norm_num

/-- **Step 4 (Anchored-box approximation by a lattice box and `d` slices)**: for `1 ≤ L` and any
corner `t : Fin d → ℝ` with `∀ k, t k ∈ Set.Icc 0 1`, there exist lattice grid indices
`j : Fin d → ℕ` (`j k ≤ 2 ^ (L - 1)`) and slice indices `s : Fin d → ℕ` (`s k < 2 ^ (L - 1)`)
such that `latticeBox L j ⊆ anchoredBox t` and
`anchoredBox t \ latticeBox L j ⊆ ⋃ k : Fin d, sliceBox L k (s k)`. -/
theorem anchoredBox_approx_latticeBox_slices {d : ℕ} {L : ℕ} (_hL : 1 ≤ L) {t : Fin d → ℝ}
    (ht : ∀ k : Fin d, t k ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (j s : Fin d → ℕ),
      (∀ k : Fin d, j k ≤ 2 ^ (L - 1)) ∧
      (∀ k : Fin d, s k < 2 ^ (L - 1)) ∧
      latticeBox L j ⊆ anchoredBox t ∧
      anchoredBox t \ latticeBox L j ⊆ ⋃ k : Fin d, sliceBox L k (s k) := by
  have h1d : ∀ k : Fin d, ∃ (jk sk : ℕ),
      jk ≤ 2 ^ (L - 1) ∧ sk < 2 ^ (L - 1) ∧
      latticeInterval L jk ⊆ Set.Icc (0 : ℝ) (t k) ∧
      Set.Icc (0 : ℝ) (t k) \ latticeInterval L jk ⊆ dyadicInterval (L - 1) sk := by
    intro k
    obtain ⟨ht0, ht1⟩ := ht k
    let m : ℕ := 2 ^ (L - 1)
    let h : ℝ := (1 / 2 : ℝ) ^ (L - 1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hmh : (m : ℝ) * h = 1 := by
      dsimp [m, h]; push_cast; rw [← mul_pow]; norm_num
    rcases eq_or_lt_of_le ht1 with hteq | htlt
    · refine ⟨m, 0, le_rfl, Nat.two_pow_pos (L - 1), ?_, ?_⟩
      · rw [latticeInterval_def, hteq]; dsimp [m, h] at hmh ⊢; rw [hmh]
      · rw [latticeInterval_def, hteq]; dsimp [m, h] at hmh ⊢; rw [hmh, Set.sdiff_self]
        exact Set.empty_subset _
    · let jk : ℕ := ⌊t k * (m : ℝ)⌋₊
      have hjk_lt : jk < m := by
        rw [Nat.floor_lt (mul_nonneg ht0 hm_pos.le)]
        calc t k * (m : ℝ) < 1 * (m : ℝ) := by nlinarith
          _ = (m : ℝ) := one_mul _
      have hjk_le_t : (jk : ℝ) * h ≤ t k := by
        have hfl : (jk : ℝ) ≤ t k * (m : ℝ) := Nat.floor_le (mul_nonneg ht0 hm_pos.le)
        calc (jk : ℝ) * h ≤ (t k * (m : ℝ)) * h := by gcongr
          _ = t k * ((m : ℝ) * h) := by ring
          _ = t k := by rw [hmh, mul_one]
      have ht_le_succ : t k ≤ ((jk + 1 : ℕ) : ℝ) * h := by
        have hfl : t k * (m : ℝ) < (jk : ℝ) + 1 := Nat.lt_floor_add_one (t k * (m : ℝ))
        have hpos_h : 0 < h := by positivity
        calc t k = (t k * (m : ℝ)) * h := by rw [mul_assoc, hmh, mul_one]
          _ ≤ ((jk : ℝ) + 1) * h := by gcongr
          _ = ((jk + 1 : ℕ) : ℝ) * h := by push_cast; rfl
      refine ⟨jk, jk, le_of_lt hjk_lt, hjk_lt, ?_, ?_⟩
      · intro y hy; rw [mem_latticeInterval_iff] at hy; exact ⟨hy.1, hy.2.trans hjk_le_t⟩
      · intro y hy
        simp only [Set.mem_sdiff, Set.mem_Icc, mem_latticeInterval_iff, not_and_or, not_le] at hy
        rw [mem_dyadicInterval_iff]
        rcases hy.2 with hy0 | hygt
        · exact absurd hy.1.1 (not_le_of_gt hy0)
        · exact ⟨hygt.le, hy.1.2.trans ht_le_succ⟩
  choose j s hj hs hsub_lat hsub_slice using h1d
  refine ⟨j, s, hj, hs, ?_, ?_⟩
  · intro x hx
    rw [mem_latticeBox_iff] at hx
    rw [mem_anchoredBox_iff]
    exact fun k ↦ hsub_lat k (hx k)
  · intro x hx
    rw [Set.mem_sdiff, mem_anchoredBox_iff, mem_latticeBox_iff, not_forall] at hx
    obtain ⟨k, hxk_not⟩ := hx.2
    rw [Set.mem_iUnion]
    refine ⟨k, mem_sliceBox_iff.mpr ⟨hsub_slice k ⟨hx.1 k, hxk_not⟩,
      fun i _ ↦ ⟨(hx.1 i).1, (hx.1 i).2.trans (ht i).2⟩⟩⟩

/-- Maximum sample count across all `d * 2 ^ (L - 1)` thin slices `sliceBox L k j`
(`k : Fin d`, `j < 2 ^ (L - 1)`). -/
@[expose] noncomputable def maxSliceCount {d N : ℕ} (L : ℕ) (Z : Fin N → Fin d → ℝ) : ℕ := by
  classical
  exact Finset.univ.sup fun p : Fin d × Fin (2 ^ (L - 1)) ↦
    (Finset.univ.filter fun i : Fin N ↦ Z i ∈ sliceBox L p.1 p.2.1).card

/-- Definitional expansion of `maxSliceCount`. -/
lemma maxSliceCount_def {d N : ℕ} (L : ℕ) (Z : Fin N → Fin d → ℝ) :
    maxSliceCount L Z = by
      classical
      exact Finset.univ.sup fun p : Fin d × Fin (2 ^ (L - 1)) ↦
        (Finset.univ.filter fun i : Fin N ↦ Z i ∈ sliceBox L p.1 p.2.1).card := rfl

/-- For every coordinate `k : Fin d` and slice index `j < 2 ^ (L - 1)`, the number of sample points
`Z i` falling into `sliceBox L k j` is at most `maxSliceCount L Z`. -/
theorem card_filter_mem_sliceBox_le_maxSliceCount {d N : ℕ} (L : ℕ) (Z : Fin N → Fin d → ℝ)
    (k : Fin d) {j : ℕ} (hj : j < 2 ^ (L - 1))
    [DecidablePred fun i : Fin N ↦ Z i ∈ sliceBox L k j] :
    (Finset.univ.filter fun i : Fin N ↦ Z i ∈ sliceBox L k j).card ≤ maxSliceCount L Z := by
  classical
  rw [maxSliceCount_def]
  let f : Fin d × Fin (2 ^ (L - 1)) → ℕ := fun p ↦
    (Finset.univ.filter fun i : Fin N ↦ Z i ∈ sliceBox L p.1 p.2.1).card
  have h1 : (Finset.univ.filter fun i : Fin N ↦ Z i ∈ sliceBox L k j).card =
      f (k, (⟨j, hj⟩ : Fin (2 ^ (L - 1)))) := by
    dsimp only [f]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h1]
  exact Finset.le_sup (f := f) (Finset.mem_univ (k, (⟨j, hj⟩ : Fin (2 ^ (L - 1)))))

/-- **Step 3 (`\eqref{eq: slice count}`): expected maximum slice count bound**: for `1 ≤ d`,
`1 ≤ L`, `1 ≤ N`, and an i.i.d. sample `Z : Fin N → Fin d → ℝ` drawn from a probability measure `μ`
with uniform `[0, 1]` marginals,
`∫ Z, (maxSliceCount L Z : ℝ) ∂(Measure.pi fun _ : Fin N ↦ μ) ≤`
`4 * ((N : ℝ) * (1 / 2 : ℝ) ^ L + Real.log ((d : ℝ) * (2 : ℝ) ^ L))`. -/
theorem expected_max_slice_count_le {d L N : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (_hN : 1 ≤ N)
    {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ]
    (hmarg : ∀ k : Fin d, μ.map (fun z : Fin d → ℝ ↦ z k) = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    ∫ Z : Fin N → Fin d → ℝ, (maxSliceCount L Z : ℝ) ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
      4 * ((N : ℝ) * (1 / 2 : ℝ) ^ L + Real.log ((d : ℝ) * (2 : ℝ) ^ L)) := by
  classical
  let P : Measure (Fin N → Fin d → ℝ) := Measure.pi fun _ : Fin N ↦ μ
  let M : ℕ := d * 2 ^ (L - 1)
  have hM : 1 ≤ M := Nat.mul_pos hd (Nat.two_pow_pos (L - 1))
  let p : ℝ := (1 / 2 : ℝ) ^ (L - 1)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let eqv : Fin d × Fin (2 ^ (L - 1)) ≃ Fin M := finProdFinEquiv
  let E : Fin M → Fin N → Set (Fin N → Fin d → ℝ) := fun m i ↦
    {Z : Fin N → Fin d → ℝ | Z i ∈ sliceBox L (eqv.symm m).1 (eqv.symm m).2.1}
  have hE : ∀ m i, MeasurableSet (E m i) := fun m i ↦
    measurableSet_sliceBox L (eqv.symm m).1 (eqv.symm m).2.1 |>.preimage (measurable_pi_apply i)
  have hindep : ∀ m : Fin M, ProbabilityTheory.iIndepFun
      (fun i : Fin N ↦ (E m i).indicator (1 : (Fin N → Fin d → ℝ) → ℝ)) P := by
    intro m
    have hpi : ProbabilityTheory.iIndepFun
        (fun (i : Fin N) (Z : Fin N → Fin d → ℝ) ↦ Z i) P :=
      ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    let g : (Fin d → ℝ) → ℝ :=
      (sliceBox L (eqv.symm m).1 (eqv.symm m).2.1).indicator (1 : (Fin d → ℝ) → ℝ)
    have hg : Measurable g :=
      measurable_one.indicator (measurableSet_sliceBox L (eqv.symm m).1 (eqv.symm m).2.1)
    have hfun : (fun i : Fin N ↦ (E m i).indicator (1 : (Fin N → Fin d → ℝ) → ℝ)) =
        (fun i : Fin N ↦ g ∘ fun Z : Fin N → Fin d → ℝ ↦ Z i) := by
      ext i Z
      simp only [E, g, Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq, Function.comp_apply]
    rw [hfun]
    exact hpi.comp (fun _ ↦ g) (fun _ ↦ hg)
  have hμ_cube : μ (unitCube d)ᶜ = 0 := by
    have hcompl : (unitCube d)ᶜ = ⋃ k : Fin d, {z : Fin d → ℝ | z k ∉ Set.Icc (0 : ℝ) 1} := by
      ext z
      simp only [Set.mem_compl_iff, mem_unitCube_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
        Set.mem_Icc, not_forall]
    rw [hcompl, measure_iUnion_null_iff]
    intro k
    have hpre : {z : Fin d → ℝ | z k ∉ Set.Icc (0 : ℝ) 1} =
        (fun z : Fin d → ℝ ↦ z k) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply k) measurableSet_Icc.compl, hmarg k]
    simp
  have hprob : ∀ m : Fin M, ∀ i : Fin N, P.real (E m i) = p := by
    intro m i
    let k := (eqv.symm m).1
    let j := (eqv.symm m).2
    have hpre_i : E m i = (fun Z : Fin N → Fin d → ℝ ↦ Z i) ⁻¹' sliceBox L k j.1 := rfl
    rw [hpre_i, measureReal_def, ← Measure.map_apply (measurable_pi_apply i)
      (measurableSet_sliceBox L k j.1),
      (measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq, ← measureReal_def]
    have hslice_eq : sliceBox L k j.1 =
        ((fun z : Fin d → ℝ ↦ z k) ⁻¹' dyadicInterval (L - 1) j.1) ∩ unitCube d := by
      ext z
      simp only [mem_sliceBox_iff, Set.mem_inter_iff, mem_unitCube_iff, Set.mem_preimage]
      refine ⟨fun ⟨hzk, hzi⟩ ↦ ⟨hzk, fun r ↦ ?_⟩, fun ⟨hzk, hcube⟩ ↦ ⟨hzk, fun r _ ↦ hcube r⟩⟩
      by_cases hrk : r = k
      · subst hrk; exact dyadicInterval_subset_Icc j.2 hzk
      · exact hzi r hrk
    have hae_eq : (sliceBox L k j.1 : Set (Fin d → ℝ)) =ᵐ[μ]
        ((fun z : Fin d → ℝ ↦ z k) ⁻¹' dyadicInterval (L - 1) j.1) := by
      filter_upwards [compl_mem_ae_iff.mpr hμ_cube] with z hz
      rw [compl_compl] at hz
      simp [hslice_eq, hz]
    rw [measureReal_congr hae_eq, measureReal_def,
      ← Measure.map_apply (measurable_pi_apply k) (measurableSet_dyadicInterval (L - 1) j.1),
      hmarg k, Measure.restrict_apply (measurableSet_dyadicInterval (L - 1) j.1),
      Set.inter_eq_left.mpr (dyadicInterval_subset_Icc j.2), ← measureReal_def,
      volume_real_dyadicInterval]
  have hbound := integral_sup'_binomial_count_le (P := P) hM hp0 hp1 hE hindep hprob
  have hne_M : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)
  have hne_pair : (Finset.univ : Finset (Fin d × Fin (2 ^ (L - 1)))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨⟨0, hd⟩, ⟨0, Nat.two_pow_pos (L - 1)⟩⟩⟩
  have hsup_eq : ∀ Z : Fin N → Fin d → ℝ,
      (maxSliceCount L Z : ℝ) =
        Finset.univ.sup' hne_M fun m : Fin M ↦
          ((Finset.univ.filter fun i : Fin N ↦ Z ∈ E m i).card : ℝ) := by
    intro Z
    let f : Fin d × Fin (2 ^ (L - 1)) → ℕ := fun q ↦
      (Finset.univ.filter fun i : Fin N ↦ Z i ∈ sliceBox L q.1 q.2.1).card
    have hcast : ((Finset.univ.sup f : ℕ) : ℝ) = Finset.univ.sup' hne_pair fun q ↦ (f q : ℝ) := by
      refine le_antisymm ?_ ?_
      · obtain ⟨q₀, hq₀, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ hne_pair f
        rw [hmax]
        exact Finset.le_sup' (fun q ↦ (f q : ℝ)) hq₀
      · exact Finset.sup'_le hne_pair _ fun q _ ↦
          Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ q))
    rw [maxSliceCount_def]
    change ((Finset.univ.sup f : ℕ) : ℝ) = Finset.univ.sup' hne_M fun m : Fin M ↦
      ((Finset.univ.filter fun i : Fin N ↦ Z ∈ E m i).card : ℝ)
    rw [hcast]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hne_pair _ fun q _ ↦ ?_
      have hterm : (f q : ℝ) = ((Finset.univ.filter fun i : Fin N ↦ Z ∈ E (eqv q) i).card : ℝ) := by
        simp [f, E, eqv.symm_apply_apply]
      rw [hterm]
      exact Finset.le_sup' (fun m : Fin M ↦
        ((Finset.univ.filter fun i : Fin N ↦ Z ∈ E m i).card : ℝ)) (Finset.mem_univ (eqv q))
    · refine Finset.sup'_le hne_M _ fun m _ ↦ ?_
      have hterm : ((Finset.univ.filter fun i : Fin N ↦ Z ∈ E m i).card : ℝ) =
          (f (eqv.symm m) : ℝ) := by
        simp [f, E]
      rw [hterm]
      exact Finset.le_sup' (fun q ↦ (f q : ℝ)) (Finset.mem_univ (eqv.symm m))
  simp_rw [hsup_eq]
  refine hbound.trans ?_
  have hL_eq : L = (L - 1) + 1 := (Nat.sub_add_cancel hL).symm
  have hp_alg : 2 * (N : ℝ) * p = 4 * ((N : ℝ) * (1 / 2 : ℝ) ^ L) := by
    dsimp [p]; rw [hL_eq]; simp [pow_succ]; ring
  have hM_le : (M : ℝ) ≤ (d : ℝ) * (2 : ℝ) ^ L := by
    dsimp [M]; push_cast
    have hpow_le : (2 : ℝ) ^ (L - 1) ≤ (2 : ℝ) ^ L :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le L 1)
    gcongr
  have hM_ge_one : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hlog_nonneg : 0 ≤ Real.log ((d : ℝ) * (2 : ℝ) ^ L) :=
    Real.log_nonneg (hM_ge_one.trans hM_le)
  have hlog_le : Real.log (M : ℝ) ≤ 4 * Real.log ((d : ℝ) * (2 : ℝ) ^ L) := by
    calc Real.log (M : ℝ) ≤ Real.log ((d : ℝ) * (2 : ℝ) ^ L) :=
          Real.log_le_log (by positivity) hM_le
      _ ≤ 4 * Real.log ((d : ℝ) * (2 : ℝ) ^ L) := by linarith
  linarith

end DyadicSliceDecomposition

end Papers.arxiv_2607_12263
