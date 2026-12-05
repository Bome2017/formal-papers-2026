module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Shay Moran, Shlomo Moran,
   "Sorting from Counterexamples", arXiv:2608.21579 (v1), https://arxiv.org/abs/2608.21579.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.IsotropicConvex.LogConcaveDensity
public import Papers.arxiv_2608_21579.Defs
import PaperLib.Geometry.IsotropicConvex.LogConcaveIsotropic

/-!
# Ranking Cells, Order-Statistic Spacings, and Grünbaum's Inequality

This module formalizes the geometric representation of rankings on the Euclidean unit cube,
the volume and uniform probability measure of each ranking cell, the exact distribution and
linear upper bound for spacings of uniform order statistics, and Grünbaum's halfspace inequality
for arbitrary log-concave probability densities for Noga Alon, Shay Moran, and Shlomo Moran,
*Sorting from Counterexamples* (`arXiv:2608.21579v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_21579.unitCube`: the closed unit cube `[0, 1]^n` in
  `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2608_21579.rankingCell`: the open ranking cell
  `{x ∈ (0, 1)^n | x_{π(0)} < x_{π(1)} < ⋯ < x_{π(n-1)}}` associated with `π : Equiv.Perm (Fin n)`.
* `Papers.arxiv_2608_21579.coordPermIsometry`: coordinate-permutation linear isometry
  equivalence on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2608_21579.volume_rankingCell`,
  `Papers.arxiv_2608_21579.volume_real_rankingCell`: every ranking cell has Lebesgue volume
  `(n!)⁻¹`, and the `n!` cells partition `unitCube n` up to measure zero.
* `Papers.arxiv_2608_21579.cellUniformMeasure`: the uniform probability measure on
  `rankingCell π`.
* `Papers.arxiv_2608_21579.cellUniformMeasure_adjacent_gap_le`,
  `Papers.arxiv_2608_21579.cellUniformMeasure_diff_le`: exact distribution `1 - (1 - s)^n` of
  adjacent order-statistic spacings and pairwise gap tail bound `≤ n * s`.
* `Papers.arxiv_2608_21579.IsHalfspace`, `Papers.arxiv_2608_21579.grunbaum_inequality`,
  `Papers.arxiv_2608_21579.grunbaum_closed_halfspace`,
  `Papers.arxiv_2608_21579.grunbaum_coord_le`: Grünbaum's inequality `e⁻¹ ≤ ∫ x in H, p x` for
  any halfspace `H` containing the barycenter of a log-concave probability density `p`.

## Source correspondence

* Ranking cells and partition of `[0, 1]^n`: `main.tex`
  (Section 4.1, lines 1189–1202).
* Grünbaum's inequality: `main.tex`
  (Section 4.1, Theorem 4.1, , lines 1222–1229).
* Uniform order-statistic spacings on a ranking cell: `main.tex`
  (Section 4.1, proof of Lemma 4.4, `\eqref{eq:spacing}`, lines 1433–1478).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_21579

open MeasureTheory Set
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### Unit cube on `EuclideanSpace ℝ (Fin n)` -/

/-- The closed unit cube `[0, 1]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def unitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc 0 1}

theorem unitCube_def (n : ℕ) :
    unitCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc 0 1} := by rfl

@[simp, grind =]
theorem mem_unitCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCube n ↔ ∀ i : Fin n, x i ∈ Set.Icc 0 1 := by rfl

theorem isClosed_unitCube (n : ℕ) : IsClosed (unitCube n) := by
  have heq : unitCube n = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Icc 0 1 := by
    ext x; simp
  exact heq ▸ isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

theorem measurableSet_unitCube (n : ℕ) : MeasurableSet (unitCube n) :=
  (isClosed_unitCube n).measurableSet

theorem isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) := by
  have heq : unitCube n =
      (EuclideanSpace.equiv (Fin n) ℝ).symm '' (Set.pi univ fun _ ↦ Icc (0 : ℝ) 1) := by
    ext x
    exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩, fun ⟨_, hy, rfl⟩ i ↦ hy i trivial⟩
  exact heq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

theorem convex_unitCube (n : ℕ) : Convex ℝ (unitCube n) := by
  intro x hx y hy a b ha hb hab i
  change a * x i + b * y i ∈ Icc (0 : ℝ) 1
  exact convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab

theorem volume_unitCube (n : ℕ) : volume (unitCube n) = 1 := by
  have hpre : unitCube n = (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' Icc (0 : Fin n → ℝ) 1 := by
    ext x
    simp only [mem_unitCube_iff, mem_preimage, mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
    exact forall_and
  rw [hpre, (PiLp.volume_preserving_ofLp (ι := Fin n)).measure_preimage
    isClosed_Icc.measurableSet.nullMeasurableSet, Real.volume_Icc_pi]
  simp

theorem volume_real_unitCube (n : ℕ) : volume.real (unitCube n) = 1 := by
  simp [Measure.real_def, volume_unitCube]

private def openUnitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Ioo 0 1}

private lemma isOpen_openUnitCube (n : ℕ) : IsOpen (openUnitCube n) := by
  have heq :
      openUnitCube n = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Ioo 0 1 := by
    ext x; simp [openUnitCube]
  exact heq ▸ isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

private lemma volume_openUnitCube (n : ℕ) : volume (openUnitCube n) = 1 := by
  have hpre :
      openUnitCube n = (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' (Set.pi univ fun _ ↦ Ioo (0 : ℝ) 1) := by
    ext x; simp [openUnitCube]
  have hmeas : MeasurableSet (Set.pi univ fun _ : Fin n ↦ Ioo (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [hpre, (PiLp.volume_preserving_ofLp (ι := Fin n)).measure_preimage hmeas.nullMeasurableSet,
    Real.volume_pi_Ioo]
  simp

/-! ### Ranking cells and coordinate-permutation symmetry -/

/-- The open ranking cell `𝒞_π = {x ∈ (0, 1)^n | x_{π(0)} < x_{π(1)} < ⋯ < x_{π(n-1)}}`
corresponding to a ranking `π : Equiv.Perm (Fin n)`. -/
def rankingCell {n : ℕ} (π : Equiv.Perm (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i : Fin n, x i ∈ Set.Ioo 0 1) ∧ StrictMono (fun r : Fin n ↦ x (π r))}

theorem rankingCell_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    rankingCell π =
      {x : EuclideanSpace ℝ (Fin n) |
        (∀ i : Fin n, x i ∈ Set.Ioo 0 1) ∧ StrictMono (fun r : Fin n ↦ x (π r))} := by rfl

@[simp, grind =]
theorem mem_rankingCell_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rankingCell π ↔
      (∀ i : Fin n, x i ∈ Set.Ioo 0 1) ∧ StrictMono (fun r : Fin n ↦ x (π r)) := by rfl

theorem mem_rankingCell_iff_precedes {n : ℕ} {π : Equiv.Perm (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rankingCell π ↔
      (∀ i : Fin n, x i ∈ Set.Ioo 0 1) ∧ ∀ ⦃i j : Fin n⦄, Precedes π i j → x i < x j := by
  rw [mem_rankingCell_iff]
  refine and_congr_right' ⟨fun hmono i j hij ↦ ?_, fun hprec r s hrs ↦ ?_⟩
  · simpa using hmono (precedes_iff.mp hij)
  · exact hprec (by simpa [precedes_iff] using hrs)

theorem isOpen_rankingCell {n : ℕ} (π : Equiv.Perm (Fin n)) : IsOpen (rankingCell π) := by
  have heq : rankingCell π = openUnitCube n ∩ ⋂ p : {p : Fin n × Fin n // p.1 < p.2},
      {x : EuclideanSpace ℝ (Fin n) | x (π p.1.1) < x (π p.1.2)} := by
    ext x
    simp only [mem_rankingCell_iff, openUnitCube, mem_inter_iff, mem_iInter, Subtype.forall,
      Prod.forall, StrictMono]; rfl
  exact heq ▸ (isOpen_openUnitCube n).inter (isOpen_iInter_of_finite fun p ↦
    isOpen_lt (PiLp.continuous_apply 2 _ (π p.1.1)) (PiLp.continuous_apply 2 _ (π p.1.2)))

theorem measurableSet_rankingCell {n : ℕ} (π : Equiv.Perm (Fin n)) :
    MeasurableSet (rankingCell π) :=
  (isOpen_rankingCell π).measurableSet

theorem convex_rankingCell {n : ℕ} (π : Equiv.Perm (Fin n)) : Convex ℝ (rankingCell π) := by
  intro x hx y hy a b ha hb hab
  rw [mem_rankingCell_iff] at hx hy ⊢
  refine ⟨fun i ↦ convex_Ioo (0 : ℝ) 1 (hx.1 i) (hy.1 i) ha hb hab, fun r s hrs ↦ ?_⟩
  change a * x (π r) + b * y (π r) < a * x (π s) + b * y (π s)
  have hxr : x (π r) < x (π s) := hx.2 hrs
  have hyr : y (π r) < y (π s) := hy.2 hrs
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, zero_add] at hab ⊢; subst hab; simpa using hyr
  · nlinarith

theorem rankingCell_subset_unitCube {n : ℕ} (π : Equiv.Perm (Fin n)) :
    rankingCell π ⊆ unitCube n :=
  fun _ hx i ↦ Ioo_subset_Icc_self ((mem_rankingCell_iff.mp hx).1 i)

theorem disjoint_rankingCell_of_ne {n : ℕ} {π σ : Equiv.Perm (Fin n)} (hne : π ≠ σ) :
    Disjoint (rankingCell π) (rankingCell σ) := by
  rw [Set.disjoint_left]
  intro x hxπ hxσ
  rw [mem_rankingCell_iff_precedes] at hxπ hxσ
  refine hne (eq_of_forall_precedes_iff fun i j ↦ ⟨fun hij ↦ ?_, fun hij ↦ ?_⟩)
  · by_contra hnot
    exact lt_asymm (hxπ.2 hij) (hxσ.2 ((not_precedes_iff_of_ne (ne_of_precedes hij)).mp hnot))
  · by_contra hnot
    exact lt_asymm (hxσ.2 hij) (hxπ.2 ((not_precedes_iff_of_ne (ne_of_precedes hij)).mp hnot))

/-- Coordinate-permutation linear isometry equivalence on `EuclideanSpace ℝ (Fin n)` sending
`x` to `i ↦ x (π.symm i)`. -/
noncomputable def coordPermIsometry {n : ℕ} (π : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π

theorem coordPermIsometry_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    coordPermIsometry π = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π := by rfl

@[simp]
theorem coordPermIsometry_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordPermIsometry π x i = x (π.symm i) := by simp [coordPermIsometry]

@[simp]
theorem coordPermIsometry_symm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (coordPermIsometry π).symm = coordPermIsometry π.symm := by
  simp [coordPermIsometry, LinearIsometryEquiv.piLpCongrLeft_symm]

theorem measurePreserving_coordPermIsometry {n : ℕ} (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (coordPermIsometry π) volume volume :=
  (coordPermIsometry π).measurePreserving

@[simp]
theorem preimage_coordPermIsometry_symm_rankingCell_one {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (coordPermIsometry π.symm) ⁻¹' rankingCell (1 : Equiv.Perm (Fin n)) = rankingCell π := by
  ext x
  simp only [mem_preimage, mem_rankingCell_iff, coordPermIsometry_apply, Equiv.symm_symm,
    Equiv.Perm.one_apply]
  exact and_congr_left' ⟨fun h i ↦ by simpa using h (π.symm i), fun h i ↦ h (π i)⟩

private lemma volume_rankingCell_eq_one_cell {n : ℕ} (π : Equiv.Perm (Fin n)) :
    volume (rankingCell π) = volume (rankingCell (1 : Equiv.Perm (Fin n))) := by
  rw [← preimage_coordPermIsometry_symm_rankingCell_one π]
  exact (measurePreserving_coordPermIsometry π.symm).measure_preimage
    (measurableSet_rankingCell 1).nullMeasurableSet

private lemma volume_coord_eq_hyperplane_zero {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    volume {x : EuclideanSpace ℝ (Fin n) | x i = x j} = 0 := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj i - EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toLinearMap
  have hset : {x : EuclideanSpace ℝ (Fin n) | x i = x j} = (LinearMap.ker L : Set _) := by
    ext x; simp [L, sub_eq_zero]
  have hproper : LinearMap.ker L ≠ ⊤ := fun htop ↦ by
    have hval : L (EuclideanSpace.single i (1 : ℝ)) = 0 := by
      rw [← LinearMap.mem_ker, htop]; trivial
    simp [L, hne.symm] at hval
  exact hset ▸ Measure.addHaar_submodule volume (LinearMap.ker L) hproper

/-- The `n!` open ranking cells cover the closed unit cube up to a Lebesgue null set. -/
theorem volume_unitCube_diff_iUnion_rankingCell (n : ℕ) :
    volume (unitCube n \ ⋃ π : Equiv.Perm (Fin n), rankingCell π) = 0 := by
  have hsub :
      unitCube n \ ⋃ π : Equiv.Perm (Fin n), rankingCell π ⊆
        (unitCube n \ openUnitCube n) ∪
          ⋃ p : {p : Fin n × Fin n // p.1 ≠ p.2},
            {x : EuclideanSpace ℝ (Fin n) | x p.1.1 = x p.1.2} := by
    intro x ⟨hx_cube, hx_not⟩
    by_cases hx_open : x ∈ openUnitCube n
    · right
      by_contra hdiag
      have hinj : Function.Injective (fun i : Fin n ↦ x i) := by
        intro i j hij
        by_contra hne
        exact hdiag (mem_iUnion.mpr ⟨⟨(i, j), hne⟩, hij⟩)
      let π : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n ↦ x i)
      have hmono : Monotone (fun r : Fin n ↦ x (π r)) := Tuple.monotone_sort (fun i : Fin n ↦ x i)
      have hstrict : StrictMono (fun r : Fin n ↦ x (π r)) :=
        hmono.strictMono_of_injective (hinj.comp π.injective)
      exact hx_not (mem_iUnion.mpr ⟨π, hx_open, hstrict⟩)
    · exact Or.inl ⟨hx_cube, hx_open⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · have hopen_sub : openUnitCube n ⊆ unitCube n := fun x hx i ↦ Ioo_subset_Icc_self (hx i)
    rw [measure_sdiff hopen_sub (isOpen_openUnitCube n).measurableSet.nullMeasurableSet,
      volume_unitCube, volume_openUnitCube]
    · simp
    · simp [volume_openUnitCube]
  · exact measure_iUnion_null fun p ↦ volume_coord_eq_hyperplane_zero p.2

theorem volume_iUnion_rankingCell (n : ℕ) :
    volume (⋃ π : Equiv.Perm (Fin n), rankingCell π) = 1 := by
  have hsub : (⋃ π : Equiv.Perm (Fin n), rankingCell π) ⊆ unitCube n :=
    iUnion_subset rankingCell_subset_unitCube
  have hunion :
      unitCube n =
        (⋃ π : Equiv.Perm (Fin n), rankingCell π) ∪
          (unitCube n \ ⋃ π : Equiv.Perm (Fin n), rankingCell π) :=
    (union_sdiff_cancel hsub).symm
  have hle1 : volume (⋃ π : Equiv.Perm (Fin n), rankingCell π) ≤ 1 :=
    (measure_mono hsub).trans_eq (volume_unitCube n)
  refine le_antisymm hle1 ?_
  calc
    (1 : ℝ≥0∞) = volume (unitCube n) := (volume_unitCube n).symm
    _ ≤ volume (⋃ π : Equiv.Perm (Fin n), rankingCell π) +
          volume (unitCube n \ ⋃ π : Equiv.Perm (Fin n), rankingCell π) := by
      simpa [← hunion] using measure_union_le (⋃ π : Equiv.Perm (Fin n), rankingCell π)
        (unitCube n \ ⋃ π : Equiv.Perm (Fin n), rankingCell π)
    _ = volume (⋃ π : Equiv.Perm (Fin n), rankingCell π) := by
      rw [volume_unitCube_diff_iUnion_rankingCell, add_zero]

theorem volume_rankingCell {n : ℕ} (π : Equiv.Perm (Fin n)) :
    volume (rankingCell π) = ((n.factorial : ℝ≥0∞))⁻¹ := by
  rw [volume_rankingCell_eq_one_cell π]
  have hdisj : Pairwise fun σ τ : Equiv.Perm (Fin n) ↦ Disjoint (rankingCell σ) (rankingCell τ) :=
    fun _ _ hne ↦ disjoint_rankingCell_of_ne hne
  have hsum :
      (1 : ℝ≥0∞) = (n.factorial : ℝ≥0∞) * volume (rankingCell (1 : Equiv.Perm (Fin n))) := by
    rw [← volume_iUnion_rankingCell n, measure_iUnion hdisj measurableSet_rankingCell, tsum_fintype]
    simp [volume_rankingCell_eq_one_cell, Fintype.card_perm]
  have hne0 : (n.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have htop : (n.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc
    volume (rankingCell (1 : Equiv.Perm (Fin n))) =
        ((n.factorial : ℝ≥0∞))⁻¹ *
          ((n.factorial : ℝ≥0∞) * volume (rankingCell (1 : Equiv.Perm (Fin n)))) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 htop, one_mul]
    _ = ((n.factorial : ℝ≥0∞))⁻¹ := by rw [← hsum, mul_one]

theorem volume_real_rankingCell {n : ℕ} (π : Equiv.Perm (Fin n)) :
    volume.real (rankingCell π) = ((n.factorial : ℝ))⁻¹ := by
  simp [Measure.real_def, volume_rankingCell]

/-! ### Uniform distribution on a ranking cell and order-statistic spacings -/

/-- The uniform probability measure `(n!) • volume.restrict (rankingCell π)` on `rankingCell π`. -/
noncomputable def cellUniformMeasure {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (n.factorial : ℝ≥0∞) • volume.restrict (rankingCell π)

theorem cellUniformMeasure_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    cellUniformMeasure π = (n.factorial : ℝ≥0∞) • volume.restrict (rankingCell π) := by rfl

theorem isProbabilityMeasure_cellUniformMeasure {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsProbabilityMeasure (cellUniformMeasure π) := by
  refine ⟨?_⟩
  simp only [cellUniformMeasure_def, smul_apply, Measure.restrict_apply_univ,
    volume_rankingCell, smul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    (ENNReal.natCast_ne_top _)

instance instIsProbabilityMeasureCellUniformMeasure {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsProbabilityMeasure (cellUniformMeasure π) :=
  isProbabilityMeasure_cellUniformMeasure π

theorem integral_cellUniformMeasure {n : ℕ} (π : Equiv.Perm (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x, f x ∂(cellUniformMeasure π) = (n.factorial : ℝ) * ∫ x in rankingCell π, f x := by
  rw [cellUniformMeasure_def, integral_smul_measure]
  simp

theorem cellUniformMeasure_real_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    (cellUniformMeasure π).real s =
      (n.factorial : ℝ) * (volume (s ∩ rankingCell π)).toReal := by
  rw [Measure.real_def, cellUniformMeasure_def, smul_apply,
    Measure.restrict_apply' (measurableSet_rankingCell π), smul_eq_mul, ENNReal.toReal_mul]
  simp

private lemma preimage_gap_shift_eq_smul_rankingCell {n r : ℕ} (hr : r + 1 < n) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    let v : EuclideanSpace ℝ (Fin n) :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm (fun k : Fin n ↦ if r < k.1 then s else 0)
    (fun y : EuclideanSpace ℝ (Fin n) ↦ y + v) ⁻¹'
        ({x : EuclideanSpace ℝ (Fin n) |
            s < x ⟨r + 1, hr⟩ - x ⟨r, Nat.lt_of_succ_lt hr⟩} ∩
          rankingCell (1 : Equiv.Perm (Fin n))) =
      (1 - s) • rankingCell (1 : Equiv.Perm (Fin n)) := by
  intro v
  have hr' : r < n := Nat.lt_of_succ_lt hr
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  ext y
  constructor
  · rintro ⟨hgap, hy_open, hy_mono⟩
    refine ⟨(1 - s)⁻¹ • y, ?_, smul_inv_smul₀ h1s.ne' y⟩
    rw [mem_rankingCell_iff]
    refine ⟨fun k ↦ ?_, fun a b hab ↦ ?_⟩
    · change (1 - s)⁻¹ * y k ∈ Ioo (0 : ℝ) 1
      have hgap' : s < (y ⟨r + 1, hr⟩ + s) - (y ⟨r, hr'⟩ + 0) := by simpa [v] using hgap
      have hy01_r1 : y ⟨r + 1, hr⟩ + s ∈ Ioo (0 : ℝ) 1 := by simpa [v] using hy_open ⟨r + 1, hr⟩
      have hy01_r0 : y ⟨r, hr'⟩ + 0 ∈ Ioo (0 : ℝ) 1 := by simpa [v] using hy_open ⟨r, hr'⟩
      have hyk : 0 < y k ∧ y k < 1 - s := by
        by_cases hk : r < k.1
        · have hle : (⟨r + 1, hr⟩ : Fin n) ≤ k := Fin.le_iff_val_le_val.mpr hk
          have hmono_k : y ⟨r + 1, hr⟩ + s ≤ y k + s := by
            simpa [v, hk] using hy_mono.monotone hle
          have hyk_open : y k + s ∈ Ioo (0 : ℝ) 1 := by simpa [v, hk] using hy_open k
          exact ⟨by linarith [hy01_r0.1], by linarith [hyk_open.2]⟩
        · have hle : k ≤ (⟨r, hr'⟩ : Fin n) := Fin.le_iff_val_le_val.mpr (Nat.le_of_not_lt hk)
          have hmono_k : y k + 0 ≤ y ⟨r, hr'⟩ + 0 := by
            simpa [v, hk] using hy_mono.monotone hle
          have hyk_open : y k + 0 ∈ Ioo (0 : ℝ) 1 := by simpa [v, hk] using hy_open k
          exact ⟨by linarith [hyk_open.1], by linarith [hy01_r1.2]⟩
      exact ⟨mul_pos (inv_pos.mpr h1s) hyk.1, (inv_mul_lt_iff₀ h1s).mpr (by linarith [hyk.2])⟩
    · change (1 - s)⁻¹ * y a < (1 - s)⁻¹ * y b
      refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr h1s)
      have hlt_ab : (y + v) a < (y + v) b := hy_mono hab
      by_cases hb : r < b.1
      · by_cases ha : r < a.1
        · have hlt' : y a + s < y b + s := by simpa [v, ha, hb] using hlt_ab
          linarith
        · have hale : a ≤ (⟨r, hr'⟩ : Fin n) := Fin.le_iff_val_le_val.mpr (Nat.le_of_not_lt ha)
          have hble : (⟨r + 1, hr⟩ : Fin n) ≤ b := Fin.le_iff_val_le_val.mpr hb
          have h1 : y a + 0 ≤ y ⟨r, hr'⟩ + 0 := by simpa [v, ha] using hy_mono.monotone hale
          have h2 : y ⟨r + 1, hr⟩ + s ≤ y b + s := by simpa [v, hb] using hy_mono.monotone hble
          have hgap' : s < (y ⟨r + 1, hr⟩ + s) - (y ⟨r, hr'⟩ + 0) := by simpa [v] using hgap
          linarith
      · have ha : ¬ r < a.1 := fun ha ↦ hb (lt_trans ha (Fin.lt_def.mp hab))
        have hlt' : y a + 0 < y b + 0 := by simpa [v, ha, hb] using hlt_ab
        linarith
  · rintro ⟨z, hz, rfl⟩
    rw [mem_rankingCell_iff] at hz
    refine ⟨?_, ⟨fun k ↦ ?_, fun a b hab ↦ ?_⟩⟩
    · have hlt : z ⟨r, hr'⟩ < z ⟨r + 1, hr⟩ := hz.2 (Fin.lt_def.mpr (Nat.lt_succ_self r))
      change s < ((1 - s) * z ⟨r + 1, hr⟩ + if r < r + 1 then s else 0) -
        ((1 - s) * z ⟨r, hr'⟩ + if r < r then s else 0)
      simp only [Nat.lt_succ_self, ↓reduceIte, lt_irrefl]
      nlinarith
    · have hzk : z k ∈ Ioo (0 : ℝ) 1 := hz.1 k
      change (1 - s) * z k + (if r < k.1 then s else 0) ∈ Ioo (0 : ℝ) 1
      split_ifs <;> exact ⟨by nlinarith [hzk.1], by nlinarith [hzk.2]⟩
    · have hzab : z a < z b := hz.2 hab
      change (1 - s) * z a + (if r < a.1 then s else 0) <
        (1 - s) * z b + (if r < b.1 then s else 0)
      have hv_le : (if r < a.1 then s else 0) ≤ (if r < b.1 then s else 0) := by
        split_ifs with ha hb
        · exact le_rfl
        · exact absurd (lt_trans ha (Fin.lt_def.mp hab)) hb
        · exact hs0
        · exact le_rfl
      nlinarith

/-- Exact marginal distribution of every adjacent order-statistic spacing on `rankingCell π`:
for `r + 1 < n` and `0 ≤ s ≤ 1`, the uniform probability that `x_{π(r+1)} - x_{π(r)} ≤ s`
equals `1 - (1 - s)^n`. -/
theorem cellUniformMeasure_adjacent_gap_le {n : ℕ} (π : Equiv.Perm (Fin n)) {r : ℕ}
    (hr : r + 1 < n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (cellUniformMeasure π).real
      {x | x (π ⟨r + 1, hr⟩) - x (π ⟨r, Nat.lt_of_succ_lt hr⟩) ≤ s} = 1 - (1 - s) ^ n := by
  let r0 : Fin n := ⟨r, Nat.lt_of_succ_lt hr⟩
  let r1 : Fin n := ⟨r + 1, hr⟩
  let Eπ : Set (EuclideanSpace ℝ (Fin n)) := {x | x (π r1) - x (π r0) ≤ s}
  let E1 : Set (EuclideanSpace ℝ (Fin n)) := {x | x r1 - x r0 ≤ s}
  have hE1_meas : MeasurableSet E1 :=
    (isClosed_le ((PiLp.continuous_apply 2 _ r1).sub (PiLp.continuous_apply 2 _ r0))
      continuous_const).measurableSet
  have hperm : (cellUniformMeasure π).real Eπ =
      (cellUniformMeasure (1 : Equiv.Perm (Fin n))).real E1 := by
    rw [cellUniformMeasure_real_apply, cellUniformMeasure_real_apply]
    congr 2
    have hpre : (coordPermIsometry π.symm) ⁻¹' (E1 ∩ rankingCell 1) = Eπ ∩ rankingCell π := by
      ext x
      simp only [Eπ, E1, mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_rankingCell_iff,
        coordPermIsometry_apply, Equiv.symm_symm, Equiv.Perm.one_apply]
      refine and_congr_right' (and_congr_left' ⟨fun h i ↦ ?_, fun h i ↦ h (π i)⟩)
      simpa using h (π.symm i)
    rw [← hpre]
    exact (measurePreserving_coordPermIsometry π.symm).measure_preimage
      (hE1_meas.inter (measurableSet_rankingCell 1)).nullMeasurableSet
  rw [show {x : EuclideanSpace ℝ (Fin n) | x (π r1) - x (π r0) ≤ s} = Eπ from rfl, hperm]
  have hcompl :
      (cellUniformMeasure (1 : Equiv.Perm (Fin n))).real E1 =
        1 - (cellUniformMeasure (1 : Equiv.Perm (Fin n))).real E1ᶜ := by
    have hc := measureReal_compl (μ := cellUniformMeasure (1 : Equiv.Perm (Fin n))) hE1_meas
    have huniv : (cellUniformMeasure (1 : Equiv.Perm (Fin n))).real univ = 1 := by simp
    linarith
  rw [hcompl]
  suffices hgt : (cellUniformMeasure (1 : Equiv.Perm (Fin n))).real E1ᶜ = (1 - s) ^ n by rw [hgt]
  have hE1c : E1ᶜ = {x : EuclideanSpace ℝ (Fin n) | s < x r1 - x r0} := by
    ext x; simp only [E1, mem_compl_iff, mem_ofPred_eq, not_le]
  rw [hE1c, cellUniformMeasure_real_apply]
  rcases eq_or_lt_of_le hs1 with rfl | hs_lt
  · have hempty :
        {x : EuclideanSpace ℝ (Fin n) | 1 < x r1 - x r0} ∩
          rankingCell (1 : Equiv.Perm (Fin n)) = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_rankingCell_iff, mem_empty_iff_false,
        iff_false, not_and]
      intro hgt hx _
      linarith [(hx r1).2, (hx r0).1]
    rw [hempty, measure_empty, ENNReal.toReal_zero, mul_zero, sub_self, zero_pow (by omega)]
  · let v : EuclideanSpace ℝ (Fin n) :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm (fun k : Fin n ↦ if r < k.1 then s else 0)
    let A : Set (EuclideanSpace ℝ (Fin n)) :=
      {x : EuclideanSpace ℝ (Fin n) | s < x r1 - x r0} ∩ rankingCell (1 : Equiv.Perm (Fin n))
    have hA_meas : MeasurableSet A :=
      (isOpen_lt continuous_const
        ((PiLp.continuous_apply 2 _ r1).sub
          (PiLp.continuous_apply 2 _ r0))).measurableSet.inter (measurableSet_rankingCell 1)
    have hvolA : volume A = ENNReal.ofReal ((1 - s) ^ n) * ((n.factorial : ℝ≥0∞))⁻¹ := by
      rw [← (measurePreserving_add_right volume v).measure_preimage hA_meas.nullMeasurableSet,
        preimage_gap_shift_eq_smul_rankingCell hr hs0 hs_lt,
        Measure.addHaar_smul_of_nonneg volume (sub_nonneg.mpr hs_lt.le),
        finrank_euclideanSpace_fin, volume_rankingCell]
    change (n.factorial : ℝ) * (volume A).toReal = (1 - s) ^ n
    rw [hvolA, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hs_lt.le) _),
      ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_comm ((1 - s) ^ n), ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

private lemma one_sub_pow_le_mul (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1 - (1 - s) ^ n ≤ (n : ℝ) * s := by
  suffices 1 - (n : ℝ) * s ≤ (1 - s) ^ n by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hns : 0 ≤ (n : ℝ) * s * s := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hs0) hs0
    push_cast
    calc
      1 - ((n : ℝ) + 1) * s ≤ (1 - (n : ℝ) * s) * (1 - s) := by linarith
      _ ≤ (1 - s) ^ n * (1 - s) := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hs1)
      _ = (1 - s) ^ (n + 1) := (pow_succ _ _).symm

theorem cellUniformMeasure_adjacent_gap_le_mul {n : ℕ} (π : Equiv.Perm (Fin n)) {r : ℕ}
    (hr : r + 1 < n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (cellUniformMeasure π).real
      {x | x (π ⟨r + 1, hr⟩) - x (π ⟨r, Nat.lt_of_succ_lt hr⟩) ≤ s} ≤ (n : ℝ) * s := by
  rw [cellUniformMeasure_adjacent_gap_le π hr hs0 hs1]
  exact one_sub_pow_le_mul n hs0 hs1

/-- If `j` precedes `i` in `π`, then under `cellUniformMeasure π` the gap `x_i - x_j` satisfies
`ℙ(x_i - x_j ≤ s) ≤ n * s` for every `s ≥ 0`. -/
theorem cellUniformMeasure_diff_le {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hji : Precedes π j i) {s : ℝ} (hs0 : 0 ≤ s) :
    (cellUniformMeasure π).real {x | x i - x j ≤ s} ≤ (n : ℝ) * s := by
  have hlt : π.symm j < π.symm i := precedes_iff.mp hji
  let r : ℕ := (π.symm j).1
  have hr : r + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)) (π.symm i).2
  have hr' : r < n := Nat.lt_of_succ_lt hr
  rcases le_or_gt s 1 with hs1 | hs_gt
  · have hsub :
        {x : EuclideanSpace ℝ (Fin n) | x i - x j ≤ s} ∩ rankingCell π ⊆
          {x : EuclideanSpace ℝ (Fin n) |
            x (π ⟨r + 1, hr⟩) - x (π ⟨r, hr'⟩) ≤ s} ∩ rankingCell π := by
      rintro x ⟨hxs, hx_open, hx_mono⟩
      refine ⟨?_, hx_open, hx_mono⟩
      have h_rj : (⟨r, hr'⟩ : Fin n) = π.symm j := Fin.ext rfl
      have h_ri : (⟨r + 1, hr⟩ : Fin n) ≤ π.symm i :=
        Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
      have hmono_i : x (π ⟨r + 1, hr⟩) ≤ x i := by simpa using hx_mono.monotone h_ri
      have h_xj : x (π ⟨r, hr'⟩) = x j := by simp [h_rj]
      change x (π ⟨r + 1, hr⟩) - x (π ⟨r, hr'⟩) ≤ s
      change x i - x j ≤ s at hxs
      linarith
    have hvol_le :
        (cellUniformMeasure π).real {x | x i - x j ≤ s} ≤
          (cellUniformMeasure π).real {x | x (π ⟨r + 1, hr⟩) - x (π ⟨r, hr'⟩) ≤ s} := by
      rw [cellUniformMeasure_real_apply, cellUniformMeasure_real_apply]
      refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ?_ (measure_mono hsub))
        (Nat.cast_nonneg _)
      exact ne_of_lt ((measure_mono inter_subset_right).trans_lt
        (by simp [volume_rankingCell, ENNReal.inv_lt_top, Nat.factorial_pos]))
    exact hvol_le.trans (cellUniformMeasure_adjacent_gap_le_mul π hr hs0 hs1)
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hprob_le : (cellUniformMeasure π).real {x | x i - x j ≤ s} ≤ 1 :=
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))).trans_eq (by simp)
    exact hprob_le.trans (by nlinarith)

/-! ### Grünbaum's inequality for arbitrary log-concave probability densities -/

/-- A closed or open affine halfspace in a real inner product space `E`, defined by a nonzero
normal vector `v ≠ 0` and threshold `α : ℝ`. Both orientations `⟪v, x⟫ ≥ α` and `⟪v, x⟫ ≤ β`
are included via negation of `v` and `α`. -/
def IsHalfspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (H : Set E) : Prop :=
  ∃ (v : E) (α : ℝ), v ≠ 0 ∧ (H = {x : E | α ≤ ⟪v, x⟫} ∨ H = {x : E | α < ⟪v, x⟫})

theorem isHalfspace_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (H : Set E) :
    IsHalfspace H ↔
      ∃ (v : E) (α : ℝ), v ≠ 0 ∧ (H = {x : E | α ≤ ⟪v, x⟫} ∨ H = {x : E | α < ⟪v, x⟫}) := by rfl

theorem isHalfspace_closed_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : v ≠ 0) (α : ℝ) : IsHalfspace {x : E | α ≤ ⟪v, x⟫} :=
  ⟨v, α, hv, Or.inl rfl⟩

theorem isHalfspace_closed_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : v ≠ 0) (β : ℝ) : IsHalfspace {x : E | ⟪v, x⟫ ≤ β} := by
  refine ⟨-v, -β, neg_ne_zero.mpr hv, Or.inl ?_⟩
  ext x; simp [inner_neg_left, neg_le_neg_iff]

theorem isHalfspace_open_gt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : v ≠ 0) (α : ℝ) : IsHalfspace {x : E | α < ⟪v, x⟫} :=
  ⟨v, α, hv, Or.inr rfl⟩

theorem isHalfspace_open_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : v ≠ 0) (β : ℝ) : IsHalfspace {x : E | ⟪v, x⟫ < β} := by
  refine ⟨-v, -β, neg_ne_zero.mpr hv, Or.inr ?_⟩
  ext x; simp [inner_neg_left, neg_lt_neg_iff]

/-- Every log-concave probability density `p` on a finite-dimensional Euclidean space has an
integrable first moment `x ↦ p x • x`. -/
theorem isLogConcaveDensity_integrable_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : E → ℝ} (hp : MeasureTheory.IsLogConcaveDensity p) :
    Integrable (fun x : E ↦ p x • x) volume := by
  let p' : E → ℝ := (interior (Function.support p)).indicator p
  have hp' : MeasureTheory.IsLogConcaveDensity p' := hp.indicator_interior_support
  have hmeas : Measurable (fun x : E ↦ ENNReal.ofReal (p' x)) :=
    hp.measurable_indicator_interior_support.ennreal_ofReal
  have hμ :
      MeasureTheory.IsLogConcaveMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p' x)) :=
    (MeasureTheory.isLogConcaveMeasure_def _).mpr
      ⟨hp'.isProbabilityDensity.isProbabilityMeasure_withDensity, _, hmeas, hp'.logConcave, rfl⟩
  have hid : Integrable (id : E → E) (volume.withDensity fun x ↦ ENNReal.ofReal (p' x)) :=
    hμ.integrable_id
  have hlt : ∀ᵐ x ∂(volume : Measure E), ENNReal.ofReal (p' x) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [MeasureTheory.integrable_withDensity_iff_integrable_smul' hmeas hlt] at hid
  refine hid.congr (hp.indicator_interior_support_ae_eq.mono fun x hx ↦ ?_)
  change (ENNReal.ofReal (p' x)).toReal • x = p x • x
  dsimp only [p']
  rw [hx, ENNReal.toReal_ofReal (hp.isProbabilityDensity.nonneg x)]

/-- Translating a log-concave probability density `p` by its barycenter preserves
`MeasureTheory.IsLogConcaveDensity`. -/
theorem isLogConcaveDensity_translate_barycenter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : E → ℝ} (hp : MeasureTheory.IsLogConcaveDensity p) :
    MeasureTheory.IsLogConcaveDensity (fun y ↦ p (y + InformationTheory.densityFirstMoment p)) := by
  set c := InformationTheory.densityFirstMoment p
  rw [MeasureTheory.isLogConcaveDensity_iff]
  refine ⟨?_, ?_⟩
  · rw [InformationTheory.isProbabilityDensity_iff]
    refine ⟨fun y ↦ hp.isProbabilityDensity.nonneg (y + c),
      hp.isProbabilityDensity.integrable.comp_add_right c, ?_⟩
    rw [integral_add_right_eq_self p c]
    exact hp.isProbabilityDensity.integral_eq_one
  · rw [TauCeti.logConcave_def]
    intro x y a b ha hb hab
    have hconv : a • x + b • y + c = a • (x + c) + b • (y + c) := by
      calc
        a • x + b • y + c = a • x + b • y + (a + b) • c := by rw [hab, one_smul]
        _ = a • (x + c) + b • (y + c) := by simp [add_smul, smul_add]; abel
    rw [hconv]
    exact TauCeti.logConcave_def.mp hp.logConcave ha hb hab

/-- Translating a log-concave probability density `p` by its barycenter produces a centered
probability density (`MeasureTheory.IsCenteredDensity`). -/
theorem isCenteredDensity_translate_barycenter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : E → ℝ} (hp : MeasureTheory.IsLogConcaveDensity p) :
    MeasureTheory.IsCenteredDensity (fun y ↦ p (y + InformationTheory.densityFirstMoment p)) := by
  set c := InformationTheory.densityFirstMoment p
  have hlc := isLogConcaveDensity_translate_barycenter hp
  have hint_xc : Integrable (fun y : E ↦ p (y + c) • (y + c)) volume :=
    (isLogConcaveDensity_integrable_smul hp).comp_add_right c
  have hint_c : Integrable (fun y : E ↦ p (y + c) • c) volume :=
    (hp.isProbabilityDensity.integrable.comp_add_right c).smul_const c
  have hsub_eq : (fun y : E ↦ p (y + c) • y) =
      fun y : E ↦ p (y + c) • (y + c) - p (y + c) • c := by
    ext y; simp [smul_add]
  rw [MeasureTheory.isCenteredDensity_iff]
  refine ⟨hlc.isProbabilityDensity, hsub_eq ▸ hint_xc.sub hint_c, ?_⟩
  rw [InformationTheory.densityFirstMoment_def, hsub_eq, integral_sub hint_xc hint_c,
    integral_add_right_eq_self (fun x : E ↦ p x • x) c, integral_smul_const,
    integral_add_right_eq_self p c, hp.isProbabilityDensity.integral_eq_one, one_smul,
    ← InformationTheory.densityFirstMoment_def]
  exact sub_self c

private lemma setIntegral_preimage_add_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : E → ℝ) (c : E) {H : Set E} (hH : MeasurableSet H) :
    ∫ y in (fun y : E ↦ y + c) ⁻¹' H, p (y + c) = ∫ x in H, p x := by
  have hpre_meas : MeasurableSet ((fun y : E ↦ y + c) ⁻¹' H) :=
    hH.preimage (measurable_id.add_const c)
  rw [← integral_indicator hpre_meas, ← integral_indicator hH]
  have hind : ((fun y : E ↦ y + c) ⁻¹' H).indicator (fun y ↦ p (y + c)) =
      fun y ↦ H.indicator p (y + c) := by
    ext y
    by_cases hy : y + c ∈ H <;> simp [hy]
  rw [hind, integral_add_right_eq_self (H.indicator p) c]

/-- Closed-halfspace form of Grünbaum's inequality (valid for every `v : E`, including `v = 0`):
if `p` is a log-concave probability density and `α ≤ ⟪v, barycenter(p)⟫`, then
`e⁻¹ ≤ ∫ x in {x | α ≤ ⟪v, x⟫}, p x`. -/
theorem grunbaum_closed_halfspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : E → ℝ} (hp : MeasureTheory.IsLogConcaveDensity p) (v : E) {α : ℝ}
    (hc : α ≤ ⟪v, InformationTheory.densityFirstMoment p⟫) :
    Real.exp (-1) ≤ ∫ x in {x : E | α ≤ ⟪v, x⟫}, p x := by
  set c := InformationTheory.densityFirstMoment p
  have hH_meas : MeasurableSet {x : E | α ≤ ⟪v, x⟫} :=
    (isClosed_le continuous_const (continuous_const.inner continuous_id)).measurableSet
  rw [← setIntegral_preimage_add_right p c hH_meas]
  have hpre : (fun y : E ↦ y + c) ⁻¹' {x : E | α ≤ ⟪v, x⟫} = {y : E | α - ⟪v, c⟫ ≤ ⟪v, y⟫} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, inner_add_right]
    constructor <;> intro h <;> linarith
  rw [hpre]
  exact MeasureTheory.grunbaum_centered_logConcave (isCenteredDensity_translate_barycenter hp)
    (isLogConcaveDensity_translate_barycenter hp) v (sub_nonpos.mpr hc)

/-- Grünbaum's inequality: for every log-concave probability density `p` on a finite-dimensional
Euclidean space `E` and every (closed or open) halfspace `H` containing the barycenter
`InformationTheory.densityFirstMoment p`, the probability mass of `H` under `p` is at least
`e⁻¹`. -/
theorem grunbaum_inequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : E → ℝ} (hp : MeasureTheory.IsLogConcaveDensity p) {H : Set E} (hH : IsHalfspace H)
    (hc : InformationTheory.densityFirstMoment p ∈ H) :
    Real.exp (-1) ≤ ∫ x in H, p x := by
  rcases hH with ⟨v, α, hv, rfl | rfl⟩
  · exact grunbaum_closed_halfspace hp v hc
  · set c := InformationTheory.densityFirstMoment p
    let φ : E → ℝ := fun y ↦ p (y + c)
    have hlc := isLogConcaveDensity_translate_barycenter hp
    have hcent := isCenteredDensity_translate_barycenter hp
    have hH_meas : MeasurableSet {x : E | α < ⟪v, x⟫} :=
      (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet
    rw [← setIntegral_preimage_add_right p c hH_meas]
    have hpre : (fun y : E ↦ y + c) ⁻¹' {x : E | α < ⟪v, x⟫} = {y : E | α - ⟪v, c⟫ < ⟪v, y⟫} := by
      ext y
      simp only [mem_preimage, mem_ofPred_eq, inner_add_right]
      constructor <;> intro h <;> linarith
    rw [hpre]
    have hc_lt : α - ⟪v, c⟫ < 0 := sub_neg.mpr hc
    have hmono :
        ∫ y in {y : E | 0 < ⟪v, y⟫}, φ y ≤ ∫ y in {y : E | α - ⟪v, c⟫ < ⟪v, y⟫}, φ y := by
      refine setIntegral_mono_set hlc.isProbabilityDensity.integrable.integrableOn
        (Filter.Eventually.of_forall fun y ↦ hlc.isProbabilityDensity.nonneg y)
        (Filter.Eventually.of_forall fun y hy ↦ ?_)
      change 0 < ⟪v, y⟫ at hy
      change α - ⟪v, c⟫ < ⟪v, y⟫
      linarith
    exact (MeasureTheory.grunbaum_centered_logConcave_lt hcent hlc hv).trans hmono

/-- Coordinate-halfspace specialization of Grünbaum's inequality on `EuclideanSpace ℝ (Fin n)`:
if the barycenter `c` of a log-concave probability density `p` satisfies `c i ≤ c j`, then
`e⁻¹ ≤ ∫ x in {x | x i ≤ x j}, p x`. -/
theorem grunbaum_coord_le {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : MeasureTheory.IsLogConcaveDensity p) {i j : Fin n}
    (hij : (InformationTheory.densityFirstMoment p) i ≤
      (InformationTheory.densityFirstMoment p) j) :
    Real.exp (-1) ≤ ∫ x in {x : EuclideanSpace ℝ (Fin n) | x i ≤ x j}, p x := by
  let v : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single i (1 : ℝ)
  have hinner : ∀ x : EuclideanSpace ℝ (Fin n), ⟪v, x⟫ = x j - x i := fun x ↦ by
    simp [v, inner_sub_left, EuclideanSpace.inner_single_left]
  have hset : {x : EuclideanSpace ℝ (Fin n) | x i ≤ x j} =
      {x : EuclideanSpace ℝ (Fin n) | (0 : ℝ) ≤ ⟪v, x⟫} := by
    ext x
    simp only [mem_ofPred_eq, hinner, sub_nonneg]
  rw [hset]
  exact grunbaum_closed_halfspace hp v (by rw [hinner]; linarith)

end Papers.arxiv_2608_21579
