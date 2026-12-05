module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marek Balcerzak and Michał Popławski,
"Extending theorems of Boros and Menzer", arXiv:2603.25609 (v1),
https://arxiv.org/abs/2603.25609. Original paper copyright (c) 2026 Marek Balcerzak and
Michał Popławski, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2603_25609/README.md.
-/

public import PaperLib.Topology.Baire.CategoryQuantifier
public import Papers.arxiv_2603_25609.PolynomialFoundations

import TauCeti.Topology.Baire.KuratowskiUlam

/-!
# Baire-Category Vanishing, Section Reductions, and Pure Measure-Category Rigidity

This module establishes the Baire-category zero-set rigidity, Borel-kernel reductions, reusable
horizontal-section dichotomy and trichotomy engines, and the pure measure-or-category alternative
equation and conditional inequality theorems in Marek Balcerzak and Michał Popławski,
*Extending theorems of Boros and Menzer* (`arXiv:2603.25609v1`):

1. **Baire-category and combined zero-set vanishing for generalized polynomials (Section 3)**:
   Vanishing identically on any Baire topological real vector space `E` of a group polynomial
   `f : E → B` into a `ℚ`-module `B` that vanishes on a non-meagre Baire-measurable subset, plus
   unified positive-measure or non-meagre vanishing on finite-dimensional real normed spaces and on
   `f : ℝ → ℂ`.
2. **Closed positive-measure kernels and Borel horizontal-section extraction (Sections 1, 3, 5)**:
   Existence of a closed positive-measure subset inside any null-measurable set of positive measure
   (paired with `BaireMeasurableSet.exists_isGδ_subset_not_isMeagre`), Borel measurability and
   non-negligibility of positive-measure and non-meagre horizontal-section loci via Tonelli/Fubini
   and Kuratowski–Ulam, and unified reduction of measure-large or category-large product sets to
   Borel subsets with Borel-large horizontal sections.
3. **Reusable Borel-section dichotomy and trichotomy engines (Sections 3–4)**:
   Section-by-section dichotomy for the alternative equation `f x * f y = 0` on `E × E` for group
   polynomials `f : E → K` into torsion-free `ℚ`-module rings without zero divisors, and
   three-way sign trichotomy `(∀ x, 0 ≤ f x) ∨ (∀ x, f x ≤ 0)` for the conditional inequality
   `0 ≤ f x * f y` on `ℝ × ℝ` for even-degree real homogeneous monomials, designed to apply
   uniformly to both pure and mixed (Mendez-ideal) section largeness.
4. **Pure measure-or-category alternative equation, cylinder lifting, and conditional inequality
   (Sections 1 and 3)**:
   Full proofs of the alternative-equation vanishing theorem on `E × E` and `ℝ × ℝ`, explicit
   cylinder largeness on `E ×ˢ Set.univ` recovering one-variable zero-set rigidity from the planar
   alternative equation, and global nonnegativity `0 ≤ f x * f y` for even-degree real generalized
   monomials satisfying `0 ≤ f x * f y` on a positive-measure or Baire non-meagre planar set.

## Main declarations

- `eq_zero_of_baireMeasurableSet_not_isMeagre`,
  `eq_zero_of_measurableSet_not_isMeagre`,
  `eq_zero_of_volume_pos_or_not_isMeagre`,
  `eq_zero_of_measurableSet_volume_pos_or_not_isMeagre`,
  `eq_zero_real_complex_of_baireMeasurableSet_not_isMeagre`,
  `eq_zero_real_complex_of_measurableSet_not_isMeagre`,
  `eq_zero_real_complex_of_volume_pos_or_not_isMeagre`,
  `eq_zero_real_complex_of_measurableSet_volume_pos_or_not_isMeagre`: Baire-category
  and unified measure-or-category zero-set rigidity for generalized polynomials.
- `exists_isClosed_subset_volume_pos`,
  `exists_isClosed_subset_volume_pos_of_measurableSet`,
  `measurableSet_volume_prodMk_left_ne_zero`,
  `measurableSet_volume_setOf_volume_prodMk_left_ne_zero_ne_zero`,
  `baireMeasurableSet_not_isMeagre_setOf_not_isMeagre_prodMk_left`,
  `exists_measurableSet_subset_and_section_large`: closed positive-measure kernels and
  Borel horizontal-section extraction.
- `eq_zero_of_mul_eq_zero_of_section_volume_pos_or_not_isMeagre`,
  `eq_zero_of_mul_eq_zero_of_measurableSet_section`,
  `isHomogeneousMonomial_nonneg_or_nonpos_of_measurableSet_section`,
  `isHomogeneousMonomial_mul_nonneg_of_measurableSet_section`,
  `isMonomialOfDegree_nonneg_or_nonpos_of_measurableSet_section`,
  `isMonomialOfDegree_mul_nonneg_of_measurableSet_section`: reusable section
  dichotomy and trichotomy engines for pure and mixed largeness.
- `eq_zero_of_mul_eq_zero_of_volume_pos_or_not_isMeagre`,
  `eq_zero_of_mul_eq_zero_of_measurableSet_or_not_isMeagre`,
  `eq_zero_of_mul_eq_zero_of_measurableSet`,
  `eq_zero_of_mul_eq_zero_on_volume_pos_or_not_isMeagre`,
  `eq_zero_of_mul_eq_zero_on_measurableSet_or_not_isMeagre`,
  `eq_zero_real_complex_of_mul_eq_zero_of_measurableSet`: planar and
  finite-dimensional alternative equation under positive measure or non-meagre Baire category.
- `nullMeasurableSet_prod_univ_and_volume_pos`,
  `measurableSet_prod_univ_and_volume_pos`,
  `nullMeasurableSet_prod_univ_real_and_volume_pos`,
  `baireMeasurableSet_prod_univ_and_not_isMeagre`,
  `baireMeasurableSet_prod_univ_real_and_not_isMeagre`,
  `exists_mul_eq_zero_on_volume_pos_or_not_isMeagre_iff`: cylinder largeness of
  `E ×ˢ Set.univ` and deduction of one-dimensional vanishing from the planar alternative equation.
- `isMonomialOfDegree_two_le_of_even`,
  `isHomogeneousMonomial_nonneg_or_nonpos_of_volume_pos_or_not_isMeagre`,
  `isHomogeneousMonomial_mul_nonneg_of_volume_pos_or_not_isMeagre`,
  `isHomogeneousMonomial_mul_nonneg_prod_of_volume_pos_or_not_isMeagre`,
  `isHomogeneousMonomial_mul_nonneg_of_measurableSet_or_not_isMeagre`,
  `isHomogeneousMonomial_mul_nonneg_prod_of_measurableSet_or_not_isMeagre`,
  `isHomogeneousMonomial_mul_nonneg_of_measurableSet`,
  `isMonomialOfDegree_nonneg_or_nonpos_of_volume_pos_or_not_isMeagre`,
  `isMonomialOfDegree_mul_nonneg_of_volume_pos_or_not_isMeagre`,
  `isMonomialOfDegree_mul_nonneg_prod_of_volume_pos_or_not_isMeagre`,
  `isMonomialOfDegree_mul_nonneg_of_measurableSet_or_not_isMeagre`,
  `isMonomialOfDegree_mul_nonneg_prod_of_measurableSet_or_not_isMeagre`: conditional
  inequality rigidity for even-degree homogeneous and nonzero generalized monomials on `ℝ`.

## Source correspondence

- `New_Boros_Menzer_20.03__1_.tex` (`arXiv:2603.25609v1`):
  - Theorem 1.1 (`\label{alt}`, lines 130–137) and Section 5 Borel-reduction remark (lines 350–355):
    `eq_zero_of_mul_eq_zero_of_volume_pos_or_not_isMeagre`,
    `eq_zero_of_mul_eq_zero_of_measurableSet_or_not_isMeagre`,
    `eq_zero_of_mul_eq_zero_of_measurableSet`,
    `eq_zero_of_mul_eq_zero_on_volume_pos_or_not_isMeagre`,
    `eq_zero_of_mul_eq_zero_on_measurableSet_or_not_isMeagre`,
    `eq_zero_real_complex_of_mul_eq_zero_of_measurableSet`.
  - Borel-kernel observations following Theorems 1.1 and 1.2 (lines 139–140, 153–154) and Borel
    section-locus measurability (lines 280–281, 353–354):
    `exists_isClosed_subset_volume_pos`,
    `exists_isClosed_subset_volume_pos_of_measurableSet`,
    `MeasureTheory.measurableSet_volume_prodMk_left_ne_zero`,
    `MeasureTheory.measurableSet_volume_setOf_volume_prodMk_left_ne_zero_ne_zero`,
    `baireMeasurableSet_not_isMeagre_setOf_not_isMeagre_prodMk_left`,
    `exists_measurableSet_subset_and_section_large`
    (together with `BaireMeasurableSet.exists_isGδ_subset_not_isMeagre` and
    `MeasurableSet.not_isMeagre_prodMk_left` from `PaperLib.Topology.Baire.CategoryQuantifier`).
  - Theorem 1.2 (`\label{cond}`, lines 143–154):
    `isMonomialOfDegree_two_le_of_even`,
    `isHomogeneousMonomial_nonneg_or_nonpos_of_volume_pos_or_not_isMeagre`,
    `isHomogeneousMonomial_mul_nonneg_of_volume_pos_or_not_isMeagre`,
    `isHomogeneousMonomial_mul_nonneg_prod_of_volume_pos_or_not_isMeagre`,
    `isHomogeneousMonomial_mul_nonneg_of_measurableSet_or_not_isMeagre`,
    `isHomogeneousMonomial_mul_nonneg_prod_of_measurableSet_or_not_isMeagre`,
    `isHomogeneousMonomial_mul_nonneg_of_measurableSet`,
    `isMonomialOfDegree_nonneg_or_nonpos_of_volume_pos_or_not_isMeagre`,
    `isMonomialOfDegree_mul_nonneg_of_volume_pos_or_not_isMeagre`,
    `isMonomialOfDegree_mul_nonneg_prod_of_volume_pos_or_not_isMeagre`,
    `isMonomialOfDegree_mul_nonneg_of_measurableSet_or_not_isMeagre`,
    `isMonomialOfDegree_mul_nonneg_prod_of_measurableSet_or_not_isMeagre`.
  - Theorem 3.1 (`\label{TT1}`, lines 196–204, 247–248):
    `eq_zero_of_baireMeasurableSet_not_isMeagre`,
    `eq_zero_of_measurableSet_not_isMeagre`,
    `eq_zero_of_volume_pos_or_not_isMeagre`,
    `eq_zero_of_measurableSet_volume_pos_or_not_isMeagre`,
    `eq_zero_real_complex_of_baireMeasurableSet_not_isMeagre`,
    `eq_zero_real_complex_of_measurableSet_not_isMeagre`,
    `eq_zero_real_complex_of_volume_pos_or_not_isMeagre`,
    `eq_zero_real_complex_of_measurableSet_volume_pos_or_not_isMeagre`.
  - Remark 3.4 (`\label{Rem}`, lines 260–263):
    `nullMeasurableSet_prod_univ_and_volume_pos`,
    `measurableSet_prod_univ_and_volume_pos`,
    `nullMeasurableSet_prod_univ_real_and_volume_pos`,
    `baireMeasurableSet_prod_univ_and_not_isMeagre`,
    `baireMeasurableSet_prod_univ_real_and_not_isMeagre`,
    `exists_mul_eq_zero_on_volume_pos_or_not_isMeagre_iff`.
  - Section-dichotomy and section-trichotomy engines underlying Theorems 1.1, 1.2, 3.5
    (`\label{twu}`, lines 268–290), and 4.3 (`\label{tww}`, lines 314–346):
    `eq_zero_of_mul_eq_zero_of_section_volume_pos_or_not_isMeagre`,
    `eq_zero_of_mul_eq_zero_of_measurableSet_section`,
    `isHomogeneousMonomial_nonneg_or_nonpos_of_measurableSet_section`,
    `isHomogeneousMonomial_mul_nonneg_of_measurableSet_section`,
    `isMonomialOfDegree_nonneg_or_nonpos_of_measurableSet_section`,
    `isMonomialOfDegree_mul_nonneg_of_measurableSet_section`.
-/

public section

namespace Papers.arxiv_2603_25609

open Filter GroupPolynomial PaperLib.GroupPolynomial MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal

/-! ### 1. Baire-category and unified zero-set rigidity for generalized polynomials -/

section BaireCategoryVanishing

/-- Any group polynomial `f : E → B` from a Baire topological real vector space `E` (with continuous
addition, negation, and real scalar multiplication) into a `ℚ`-module `B` that vanishes on a
non-meagre Baire-measurable subset `S ⊆ E` vanishes everywhere on `E`. -/
theorem eq_zero_of_baireMeasurableSet_not_isMeagre {E B : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [BaireSpace E] [AddCommGroup B] [Module ℚ B]
    {f : E → B} (hf : IsGroupPolynomial f) {S : Set E} (hSb : BaireMeasurableSet S)
    (hSnm : ¬ IsMeagre S) (hS0 : ∀ x ∈ S, f x = 0) :
    ∀ x : E, f x = 0 :=
  eq_zero_of_isGroupPolynomial_of_nhds_zero_progression hf (nonempty_of_not_isMeagre hSnm) hS0
    fun n _ ↦ hSb.exists_mem_nhds_zero_forall_exists_mem_add_nsmul hSnm n

/-- Borel specialization of `eq_zero_of_baireMeasurableSet_not_isMeagre`: any group
polynomial `f : E → B` from a Baire Borel topological real vector space `E` into a `ℚ`-module `B`
that vanishes on a non-meagre Borel-measurable subset `S ⊆ E` vanishes everywhere on `E`. -/
theorem eq_zero_of_measurableSet_not_isMeagre {E B : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [BaireSpace E] [MeasurableSpace E] [BorelSpace E]
    [AddCommGroup B] [Module ℚ B]
    {f : E → B} (hf : IsGroupPolynomial f) {S : Set E} (hSm : MeasurableSet S)
    (hSnm : ¬ IsMeagre S) (hS0 : ∀ x ∈ S, f x = 0) :
    ∀ x : E, f x = 0 :=
  eq_zero_of_baireMeasurableSet_not_isMeagre hf hSm.baireMeasurableSet hSnm hS0

/-- Any group polynomial `f : E → B` from a finite-dimensional normed real vector space `E` equipped
with an additive Haar Borel `volume` into a `ℚ`-module `B` that vanishes on a subset `S ⊆ E` which
is either `volume`-null-measurable of positive measure or Baire-measurable and non-meagre vanishes
everywhere on `E`. -/
theorem eq_zero_of_volume_pos_or_not_isMeagre {E B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    [AddCommGroup B] [Module ℚ B]
    {f : E → B} (hf : IsGroupPolynomial f) {S : Set E}
    (hS : (NullMeasurableSet S volume ∧ 0 < volume S) ∨ (BaireMeasurableSet S ∧ ¬ IsMeagre S))
    (hS0 : ∀ x ∈ S, f x = 0) :
    ∀ x : E, f x = 0 := by
  rcases hS with ⟨hSm, hSpos⟩ | ⟨hSb, hSnm⟩
  · exact eq_zero_of_nullMeasurableSet_volume_pos hf hSm hSpos hS0
  · exact eq_zero_of_baireMeasurableSet_not_isMeagre hf hSb hSnm hS0

/-- Measurable-set specialization of `eq_zero_of_volume_pos_or_not_isMeagre`: any
group polynomial `f : E → B` on a finite-dimensional normed real vector space `E` with additive Haar
Borel `volume` into a `ℚ`-module `B` that vanishes on a subset `S ⊆ E` which is either measurable of
positive measure or Baire-measurable and non-meagre vanishes everywhere on `E`. -/
theorem eq_zero_of_measurableSet_volume_pos_or_not_isMeagre {E B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    [AddCommGroup B] [Module ℚ B]
    {f : E → B} (hf : IsGroupPolynomial f) {S : Set E}
    (hS : (MeasurableSet S ∧ 0 < volume S) ∨ (BaireMeasurableSet S ∧ ¬ IsMeagre S))
    (hS0 : ∀ x ∈ S, f x = 0) :
    ∀ x : E, f x = 0 :=
  eq_zero_of_volume_pos_or_not_isMeagre hf
    (hS.imp_left fun ⟨hSm, hSpos⟩ ↦ ⟨hSm.nullMeasurableSet, hSpos⟩) hS0

/-- Any generalized polynomial `f : ℝ → ℂ` vanishing on a non-meagre Baire-measurable subset
`E ⊆ ℝ` vanishes identically on `ℝ`. -/
theorem eq_zero_real_complex_of_baireMeasurableSet_not_isMeagre {f : ℝ → ℂ}
    (hf : IsGroupPolynomial f) {E : Set ℝ} (hEb : BaireMeasurableSet E) (hEnm : ¬ IsMeagre E)
    (hE0 : ∀ x ∈ E, f x = 0) :
    ∀ x : ℝ, f x = 0 :=
  eq_zero_of_baireMeasurableSet_not_isMeagre hf hEb hEnm hE0

/-- Any generalized polynomial `f : ℝ → ℂ` vanishing on a non-meagre Borel-measurable subset
`E ⊆ ℝ` vanishes identically on `ℝ`. -/
theorem eq_zero_real_complex_of_measurableSet_not_isMeagre {f : ℝ → ℂ}
    (hf : IsGroupPolynomial f) {E : Set ℝ} (hEm : MeasurableSet E) (hEnm : ¬ IsMeagre E)
    (hE0 : ∀ x ∈ E, f x = 0) :
    ∀ x : ℝ, f x = 0 :=
  eq_zero_of_measurableSet_not_isMeagre hf hEm hEnm hE0

/-- Any generalized polynomial `f : ℝ → ℂ` vanishing on a subset `E ⊆ ℝ` that is either Lebesgue
null-measurable of positive measure or Baire-measurable and non-meagre vanishes identically on
`ℝ`. -/
theorem eq_zero_real_complex_of_volume_pos_or_not_isMeagre {f : ℝ → ℂ}
    (hf : IsGroupPolynomial f) {E : Set ℝ}
    (hE : (NullMeasurableSet E volume ∧ 0 < volume E) ∨ (BaireMeasurableSet E ∧ ¬ IsMeagre E))
    (hE0 : ∀ x ∈ E, f x = 0) :
    ∀ x : ℝ, f x = 0 :=
  eq_zero_of_volume_pos_or_not_isMeagre hf hE hE0

/-- Any generalized polynomial `f : ℝ → ℂ` vanishing on a subset `E ⊆ ℝ` that is either Borel
measurable of positive Lebesgue measure or Baire-measurable and non-meagre vanishes identically on
`ℝ`. -/
theorem eq_zero_real_complex_of_measurableSet_volume_pos_or_not_isMeagre {f : ℝ → ℂ}
    (hf : IsGroupPolynomial f) {E : Set ℝ}
    (hE : (MeasurableSet E ∧ 0 < volume E) ∨ (BaireMeasurableSet E ∧ ¬ IsMeagre E))
    (hE0 : ∀ x ∈ E, f x = 0) :
    ∀ x : ℝ, f x = 0 :=
  eq_zero_of_measurableSet_volume_pos_or_not_isMeagre hf hE hE0

end BaireCategoryVanishing


/-! ### 2. Closed positive-measure kernels and Borel horizontal-section extraction -/

section ClosedPositiveMeasureKernel

/-- On any topological measure space whose `volume` is `σ`-finite and weakly regular (in particular
on `ℝ`, `ℝ × ℝ`, and any finite-dimensional real normed space or product thereof with additive Haar
Borel `volume`), every `volume`-null-measurable set `D` of positive measure contains a closed subset
`F ⊆ D` of positive measure. -/
theorem exists_isClosed_subset_volume_pos {X : Type*} [TopologicalSpace X] [MeasureSpace X]
    [(volume : Measure X).WeaklyRegular] [SigmaFinite (volume : Measure X)] {D : Set X}
    (hDm : NullMeasurableSet D volume) (hDpos : 0 < volume D) :
    ∃ F ⊆ D, IsClosed F ∧ 0 < volume F := by
  obtain ⟨D₀, hD₀sub, hD₀m, hD₀ae⟩ := hDm.exists_measurable_subset_ae_eq
  have hD₀pos : 0 < volume D₀ := by rwa [measure_congr hD₀ae]
  let S : ℕ → Set X := fun n ↦
    toMeasurable (volume : Measure X) (spanningSets (volume : Measure X) n)
  have hex : ∃ n : ℕ, 0 < volume (D₀ ∩ S n) := by
    by_contra! hzero
    have hcov : D₀ = ⋃ n : ℕ, D₀ ∩ S n := by
      ext x
      simp only [mem_iUnion, mem_inter_iff]
      refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
      rcases mem_iUnion.mp (iUnion_spanningSets (volume : Measure X) ▸ mem_univ x) with ⟨n, hxn⟩
      exact ⟨n, hx, subset_toMeasurable (volume : Measure X) _ hxn⟩
    exact hD₀pos.ne'
      (hcov ▸ measure_iUnion_null_iff.mpr fun n ↦ nonpos_iff_eq_zero.mp (hzero n))
  obtain ⟨n, hn_pos⟩ := hex
  have hAm : MeasurableSet (D₀ ∩ S n) := hD₀m.inter (measurableSet_toMeasurable _ _)
  have hAfin : volume (D₀ ∩ S n) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt
      ((measure_toMeasurable _).trans_lt (measure_spanningSets_lt_top _ n))).ne
  obtain ⟨F, hFA, hFc, hFpos⟩ := hAm.exists_lt_isClosed_of_ne_top hAfin hn_pos
  exact ⟨F, hFA.trans (inter_subset_left.trans hD₀sub), hFc, hFpos⟩

/-- Measurable-set specialization of `exists_isClosed_subset_volume_pos`: every
measurable set `D` of positive `volume` contains a closed subset `F ⊆ D` of positive `volume`. -/
theorem exists_isClosed_subset_volume_pos_of_measurableSet {X : Type*} [TopologicalSpace X]
    [MeasureSpace X] [(volume : Measure X).WeaklyRegular] [SigmaFinite (volume : Measure X)]
    {D : Set X} (hDm : MeasurableSet D) (hDpos : 0 < volume D) :
    ∃ F ⊆ D, IsClosed F ∧ 0 < volume F :=
  exists_isClosed_subset_volume_pos hDm.nullMeasurableSet hDpos

/-- For any measurable subset `D ⊆ X × Y` where `Y` has `s`-finite `volume`, the locus of `x : X`
whose horizontal section `Prod.mk x ⁻¹' D` has nonzero `volume` is measurable in `X`. -/
theorem measurableSet_volume_prodMk_left_ne_zero {X Y : Type*} [MeasurableSpace X] [MeasureSpace Y]
    [SFinite (volume : Measure Y)] {D : Set (X × Y)} (hDm : MeasurableSet D) :
    MeasurableSet {x : X | volume (Prod.mk x ⁻¹' D) ≠ 0} :=
  ((measurable_measure_prodMk_left hDm) (measurableSet_singleton 0)).compl

/-- For any measurable subset `D ⊆ X × Y` of positive product `volume` where `Y` has `s`-finite
`volume`, the locus `{x : X | volume (Prod.mk x ⁻¹' D) ≠ 0}` has nonzero `volume` in `X`. -/
theorem measurableSet_volume_setOf_volume_prodMk_left_ne_zero_ne_zero {X Y : Type*}
    [MeasureSpace X] [MeasureSpace Y] [SFinite (volume : Measure Y)] {D : Set (X × Y)}
    (hDm : MeasurableSet D) (hDpos : 0 < volume D) :
    volume {x : X | volume (Prod.mk x ⁻¹' D) ≠ 0} ≠ 0 := by
  intro hB0
  apply hDpos.ne'
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hDm]
  exact ae_iff.mpr hB0

end ClosedPositiveMeasureKernel


/-- By the Kuratowski–Ulam theorem, if `Y` is second countable and `D ⊆ X × Y` is a non-meagre
Baire-measurable set, then `{x : X | ¬ IsMeagre (Prod.mk x ⁻¹' D)}` is non-meagre in `X`. -/
theorem baireMeasurableSet_not_isMeagre_setOf_not_isMeagre_prodMk_left {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology Y] {D : Set (X × Y)}
    (hDb : BaireMeasurableSet D) (hDnm : ¬ IsMeagre D) :
    ¬ IsMeagre {x : X | ¬ IsMeagre (Prod.mk x ⁻¹' D)} := by
  intro hm
  apply hDnm
  rw [← hDb.eventually_isMeagre_curry_left_iff_isMeagre]
  have hres : {x : X | ¬ IsMeagre (Prod.mk x ⁻¹' D)}ᶜ ∈ residual X := hm
  filter_upwards [hres] with x hx
  exact not_not.mp hx

/-- Unified Borel-kernel and horizontal-section reduction: on a product `X × Y` of second-countable
pseudometrizable Borel spaces with locally finite `volume` and `Y` a Baire space, any subset
`D ⊆ X × Y` that is either `volume`-null-measurable of positive measure or Baire-measurable and
non-meagre contains a Borel subset `D' ⊆ D` admitting a Borel base set `B ⊆ X` with
`volume B ≠ 0 ∨ ¬ IsMeagre B` such that `Prod.mk x ⁻¹' D'` satisfies
`volume (Prod.mk x ⁻¹' D') ≠ 0 ∨ ¬ IsMeagre (Prod.mk x ⁻¹' D')` for every `x ∈ B`. -/
theorem exists_measurableSet_subset_and_section_large {X Y : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SecondCountableTopology X]
    [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [SecondCountableTopology Y] [BaireSpace Y]
    [MeasureSpace Y] [BorelSpace Y] [IsLocallyFiniteMeasure (volume : Measure Y)]
    {D : Set (X × Y)}
    (hD : (NullMeasurableSet D volume ∧ 0 < volume D) ∨ (BaireMeasurableSet D ∧ ¬ IsMeagre D)) :
    ∃ D' ⊆ D, ∃ B : Set X, MeasurableSet D' ∧ MeasurableSet B ∧
      (volume B ≠ 0 ∨ ¬ IsMeagre B) ∧
      ∀ x ∈ B, volume (Prod.mk x ⁻¹' D') ≠ 0 ∨ ¬ IsMeagre (Prod.mk x ⁻¹' D') := by
  rcases hD with ⟨hDm, hDpos⟩ | ⟨hDb, hDnm⟩
  · obtain ⟨F, hFD, hFc, hFpos⟩ := exists_isClosed_subset_volume_pos hDm hDpos
    have hFm : MeasurableSet F := hFc.measurableSet
    refine ⟨F, hFD, {x : X | volume (Prod.mk x ⁻¹' F) ≠ 0}, hFm,
      measurableSet_volume_prodMk_left_ne_zero hFm,
      Or.inl (measurableSet_volume_setOf_volume_prodMk_left_ne_zero_ne_zero hFm hFpos),
      fun x hx ↦ Or.inl hx⟩
  · obtain ⟨G, hGgδ, hGD, hGnm⟩ := hDb.exists_isGδ_subset_not_isMeagre hDnm
    have hGm : MeasurableSet G := hGgδ.measurableSet
    refine ⟨G, hGD, {x : X | ¬ IsMeagre (Prod.mk x ⁻¹' G)}, hGm,
      hGm.not_isMeagre_prodMk_left,
      Or.inr
        (baireMeasurableSet_not_isMeagre_setOf_not_isMeagre_prodMk_left
          hGm.baireMeasurableSet hGnm),
      fun x hx ↦ Or.inr hx⟩


/-! ### 3. Reusable Borel-section dichotomy and trichotomy engines -/

section AlternativeSectionDichotomy

/-- Horizontal-section dichotomy engine for the alternative equation `f x * f y = 0`: if `E` is a
finite-dimensional normed real vector space with additive Haar Borel `volume`, `K` is a ring without
zero divisors that is a `ℚ`-module, `f : E → K` is a group polynomial satisfying
`f p.1 * f p.2 = 0` on `D ⊆ E × E`, and `B ⊆ E` together with every horizontal section
`Prod.mk x ⁻¹' D` (`x ∈ B`) is either `volume`-null-measurable of positive measure or
Baire-measurable and non-meagre, then `f` vanishes everywhere on `E`. -/
theorem eq_zero_of_mul_eq_zero_of_section_volume_pos_or_not_isMeagre {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    [Ring K] [NoZeroDivisors K] [Module ℚ K]
    {f : E → K} (hf : IsGroupPolynomial f) {D : Set (E × E)} (hD0 : ∀ p ∈ D, f p.1 * f p.2 = 0)
    {B : Set E}
    (hB : (NullMeasurableSet B volume ∧ 0 < volume B) ∨ (BaireMeasurableSet B ∧ ¬ IsMeagre B))
    (hsec : ∀ x ∈ B,
      (NullMeasurableSet (Prod.mk x ⁻¹' D) volume ∧ 0 < volume (Prod.mk x ⁻¹' D)) ∨
        (BaireMeasurableSet (Prod.mk x ⁻¹' D) ∧ ¬ IsMeagre (Prod.mk x ⁻¹' D))) :
    ∀ x : E, f x = 0 := by
  by_cases hex : ∃ x ∈ B, ∀ y ∈ Prod.mk x ⁻¹' D, f y = 0
  · obtain ⟨x, hxB, hx0⟩ := hex
    exact eq_zero_of_volume_pos_or_not_isMeagre hf (hsec x hxB) hx0
  · push Not at hex
    refine eq_zero_of_volume_pos_or_not_isMeagre hf hB fun x hxB ↦ ?_
    obtain ⟨y, hxy, hfy⟩ := hex x hxB
    exact (mul_eq_zero.mp (hD0 (x, y) hxy)).resolve_right hfy

/-- Borel specialization of
`eq_zero_of_mul_eq_zero_of_section_volume_pos_or_not_isMeagre`: if `D ⊆ E × E` and
`B ⊆ E` are Borel measurable, `f p.1 * f p.2 = 0` on `D`, `volume B ≠ 0 ∨ ¬ IsMeagre B`, and
`volume (Prod.mk x ⁻¹' D) ≠ 0 ∨ ¬ IsMeagre (Prod.mk x ⁻¹' D)` for every `x ∈ B`, then the group
polynomial `f : E → K` vanishes everywhere on `E`. -/
theorem eq_zero_of_mul_eq_zero_of_measurableSet_section {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    [Ring K] [NoZeroDivisors K] [Module ℚ K]
    {f : E → K} (hf : IsGroupPolynomial f) {D : Set (E × E)} (hDm : MeasurableSet D)
    (hD0 : ∀ p ∈ D, f p.1 * f p.2 = 0) {B : Set E} (hBm : MeasurableSet B)
    (hBlarge : volume B ≠ 0 ∨ ¬ IsMeagre B)
    (hseclarge : ∀ x ∈ B, volume (Prod.mk x ⁻¹' D) ≠ 0 ∨ ¬ IsMeagre (Prod.mk x ⁻¹' D)) :
    ∀ x : E, f x = 0 := by
  refine eq_zero_of_mul_eq_zero_of_section_volume_pos_or_not_isMeagre (B := B) hf hD0 ?_
    fun x hxB ↦ ?_
  · exact hBlarge.imp (fun hBvol ↦ ⟨hBm.nullMeasurableSet, pos_iff_ne_zero.mpr hBvol⟩)
      fun hBnm ↦ ⟨hBm.baireMeasurableSet, hBnm⟩
  · have hDx : MeasurableSet (Prod.mk x ⁻¹' D) := measurable_prodMk_left hDm
    exact (hseclarge x hxB).imp (fun hvol ↦ ⟨hDx.nullMeasurableSet, pos_iff_ne_zero.mpr hvol⟩)
      fun hnm ↦ ⟨hDx.baireMeasurableSet, hnm⟩

end AlternativeSectionDichotomy

section ConditionalSectionTrichotomy

private lemma mem_isClosed_of_rat_mul_mem_of_measurableSet_subset {m : ℕ} {f : ℝ → ℝ}
    (hf : IsHomogeneousMonomial m f) {H : Set ℝ} (hH : IsClosed H)
    (hP : ∀ (r : ℚ) (x : ℝ), f x ∈ H → f ((r : ℝ) * x) ∈ H) {A : Set ℝ} (hAm : MeasurableSet A)
    (hAH : ∀ x ∈ A, f x ∈ H) (hAlarge : volume A ≠ 0 ∨ ¬ IsMeagre A) :
    ∀ z : ℝ, f z ∈ H := by
  let P : Set ℝ := {x : ℝ | f x ∈ H}
  have hcompl : {x : ℝ | f x ∉ H} = Set.univ \ P := by
    ext x
    simp [P]
  rcases hAlarge with hAvol | hAnm
  · have hnull : volume {x : ℝ | f x ∉ H} = 0 := by
      rw [hcompl]
      exact volume_compl_eq_zero_of_rat_mul_mem hP ⟨A, hAH, hAm, hAvol⟩
    exact fun z ↦ mem_isClosed_of_volume_setOf_notMem_eq_zero hf hH hnull z
  · have hmeagre : IsMeagre {x : ℝ | f x ∉ H} := by
      rw [hcompl]
      exact isMeagre_compl_of_rat_mul_mem hP ⟨A, hAH, hAm, hAnm⟩
    exact fun z ↦ mem_isClosed_of_isMeagre_setOf_notMem hf hH hmeagre z

/-- Horizontal-section sign-trichotomy engine for the conditional inequality `0 ≤ f x * f y`: if
`f : ℝ → ℝ` is a homogeneous monomial of even degree `m` satisfying `0 ≤ f p.1 * f p.2` on
`D ⊆ ℝ × ℝ`, and `B ⊆ ℝ` is a Borel set with `volume B ≠ 0 ∨ ¬ IsMeagre B` such that every
horizontal section `Prod.mk x ⁻¹' D` (`x ∈ B`) is Borel and satisfies
`volume (Prod.mk x ⁻¹' D) ≠ 0 ∨ ¬ IsMeagre (Prod.mk x ⁻¹' D)`, then either `0 ≤ f x` for all
`x : ℝ` or `f x ≤ 0` for all `x : ℝ`. -/
theorem isHomogeneousMonomial_nonneg_or_nonpos_of_measurableSet_section {m : ℕ} {f : ℝ → ℝ}
    (hf : IsHomogeneousMonomial m f) (hm : Even m) {D : Set (ℝ × ℝ)}
    (hD : ∀ p ∈ D, 0 ≤ f p.1 * f p.2) {B : Set ℝ} (hBm : MeasurableSet B)
    (hBlarge : volume B ≠ 0 ∨ ¬ IsMeagre B)
    (hsecm : ∀ x ∈ B, MeasurableSet (Prod.mk x ⁻¹' D))
    (hseclarge : ∀ x ∈ B, volume (Prod.mk x ⁻¹' D) ≠ 0 ∨ ¬ IsMeagre (Prod.mk x ⁻¹' D)) :
    (∀ x : ℝ, 0 ≤ f x) ∨ (∀ x : ℝ, f x ≤ 0) := by
  by_cases hcase1 : ∃ x ∈ B, ∀ y ∈ Prod.mk x ⁻¹' D, 0 ≤ f y
  · obtain ⟨x, hxB, hxP⟩ := hcase1
    refine Or.inl (mem_isClosed_of_rat_mul_mem_of_measurableSet_subset hf isClosed_Ici
      (fun r z hz ↦ ?_) (hsecm x hxB) hxP (hseclarge x hxB))
    change 0 ≤ f ((r : ℝ) * z)
    rw [isHomogeneousMonomial_map_ratCast_mul hf]
    exact mul_nonneg (hm.pow_nonneg (r : ℝ)) hz
  · by_cases hcase2 : ∃ x ∈ B, ∀ y ∈ Prod.mk x ⁻¹' D, f y ≤ 0
    · obtain ⟨x, hxB, hxN⟩ := hcase2
      refine Or.inr (mem_isClosed_of_rat_mul_mem_of_measurableSet_subset hf isClosed_Iic
        (fun r z hz ↦ ?_) (hsecm x hxB) hxN (hseclarge x hxB))
      change f ((r : ℝ) * z) ≤ 0
      rw [isHomogeneousMonomial_map_ratCast_mul hf]
      exact mul_nonpos_of_nonneg_of_nonpos (hm.pow_nonneg (r : ℝ)) hz
    · push Not at hcase1 hcase2
      have hB0 : ∀ x ∈ B, f x ∈ ({0} : Set ℝ) := by
        intro x hxB
        obtain ⟨y₁, hy₁, hfy₁⟩ := hcase1 x hxB
        obtain ⟨y₂, hy₂, hfy₂⟩ := hcase2 x hxB
        have hmul₁ : 0 ≤ f x * f y₁ := hD (x, y₁) hy₁
        have hmul₂ : 0 ≤ f x * f y₂ := hD (x, y₂) hy₂
        exact mem_singleton_iff.mpr (by nlinarith)
      have hall0 : ∀ z : ℝ, f z ∈ ({0} : Set ℝ) :=
        mem_isClosed_of_rat_mul_mem_of_measurableSet_subset hf isClosed_singleton
          (fun r z hz ↦ by
            rw [mem_singleton_iff] at hz ⊢
            rw [isHomogeneousMonomial_map_ratCast_mul hf, hz, mul_zero])
          hBm hB0 hBlarge
      exact Or.inl fun z ↦ (mem_singleton_iff.mp (hall0 z)).ge

/-- Horizontal-section engine for the conditional inequality `0 ≤ f x * f y` on even-degree real
homogeneous monomials: under the Borel section-largeness hypotheses of
`isHomogeneousMonomial_nonneg_or_nonpos_of_measurableSet_section`,
`0 ≤ f x * f y` holds for all `x, y : ℝ`. -/
theorem isHomogeneousMonomial_mul_nonneg_of_measurableSet_section {m : ℕ} {f : ℝ → ℝ}
    (hf : IsHomogeneousMonomial m f) (hm : Even m) {D : Set (ℝ × ℝ)}
    (hD : ∀ p ∈ D, 0 ≤ f p.1 * f p.2) {B : Set ℝ} (hBm : MeasurableSet B)
    (hBlarge : volume B ≠ 0 ∨ ¬ IsMeagre B)
    (hsecm : ∀ x ∈ B, MeasurableSet (Prod.mk x ⁻¹' D))
    (hseclarge : ∀ x ∈ B, volume (Prod.mk x ⁻¹' D) ≠ 0 ∨ ¬ IsMeagre (Prod.mk x ⁻¹' D))
    (x y : ℝ) :
    0 ≤ f x * f y := by
  rcases isHomogeneousMonomial_nonneg_or_nonpos_of_measurableSet_section hf hm hD hBm hBlarge hsecm
    hseclarge with
    hpos | hneg
  · exact mul_nonneg (hpos x) (hpos y)
  · exact mul_nonneg_of_nonpos_of_nonpos (hneg x) (hneg y)

/-- Nonzero generalized-monomial specialization (`IsMonomialOfDegree m f`, even `m ≥ 2`) of
`isHomogeneousMonomial_nonneg_or_nonpos_of_measurableSet_section`. -/
theorem isMonomialOfDegree_nonneg_or_nonpos_of_measurableSet_section {m : ℕ} {f : ℝ → ℝ}
    (hf : IsMonomialOfDegree m f) (hm : Even m) {D : Set (ℝ × ℝ)}
    (hD : ∀ p ∈ D, 0 ≤ f p.1 * f p.2) {B : Set ℝ} (hBm : MeasurableSet B)
    (hBlarge : volume B ≠ 0 ∨ ¬ IsMeagre B)
    (hsecm : ∀ x ∈ B, MeasurableSet (Prod.mk x ⁻¹' D))
    (hseclarge : ∀ x ∈ B, volume (Prod.mk x ⁻¹' D) ≠ 0 ∨ ¬ IsMeagre (Prod.mk x ⁻¹' D)) :
    (∀ x : ℝ, 0 ≤ f x) ∨ (∀ x : ℝ, f x ≤ 0) :=
  isHomogeneousMonomial_nonneg_or_nonpos_of_measurableSet_section hf.isHomogeneousMonomial hm hD hBm
    hBlarge hsecm
    hseclarge

/-- Nonzero generalized-monomial specialization (`IsMonomialOfDegree m f`, even `m ≥ 2`) of
`isHomogeneousMonomial_mul_nonneg_of_measurableSet_section`. -/
theorem isMonomialOfDegree_mul_nonneg_of_measurableSet_section {m : ℕ} {f : ℝ → ℝ}
    (hf : IsMonomialOfDegree m f) (hm : Even m) {D : Set (ℝ × ℝ)}
    (hD : ∀ p ∈ D, 0 ≤ f p.1 * f p.2) {B : Set ℝ} (hBm : MeasurableSet B)
    (hBlarge : volume B ≠ 0 ∨ ¬ IsMeagre B)
    (hsecm : ∀ x ∈ B, MeasurableSet (Prod.mk x ⁻¹' D))
    (hseclarge : ∀ x ∈ B, volume (Prod.mk x ⁻¹' D) ≠ 0 ∨ ¬ IsMeagre (Prod.mk x ⁻¹' D))
    (x y : ℝ) :
    0 ≤ f x * f y :=
  isHomogeneousMonomial_mul_nonneg_of_measurableSet_section hf.isHomogeneousMonomial hm hD hBm
    hBlarge hsecm hseclarge x y

end ConditionalSectionTrichotomy

/-! ### 4. Pure measure-or-category alternative equation and conditional inequality -/

section AlternativeEquation

/-- If `E` is a finite-dimensional normed real vector space equipped with an additive Haar Borel
`volume`, `K` is a ring without zero divisors that is a `ℚ`-module, and `f : E → K` is a group
polynomial satisfying `f p.1 * f p.2 = 0` for all `p ∈ D` where `D ⊆ E × E` is either
`volume`-null-measurable of positive measure or Baire-measurable and non-meagre, then `f x = 0` for
every `x : E`. -/
theorem eq_zero_of_mul_eq_zero_of_volume_pos_or_not_isMeagre {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    [Ring K] [NoZeroDivisors K] [Module ℚ K]
    {f : E → K} (hf : IsGroupPolynomial f) {D : Set (E × E)} (hD0 : ∀ p ∈ D, f p.1 * f p.2 = 0)
    (hD : (NullMeasurableSet D volume ∧ 0 < volume D) ∨ (BaireMeasurableSet D ∧ ¬ IsMeagre D)) :
    ∀ x : E, f x = 0 := by
  obtain ⟨D', hD'sub, B, hD'm, hBm, hBlarge, hseclarge⟩ :=
    exists_measurableSet_subset_and_section_large hD
  exact eq_zero_of_mul_eq_zero_of_measurableSet_section hf hD'm (fun p hp ↦ hD0 p (hD'sub hp))
    hBm hBlarge hseclarge

/-- Measurable-set specialization of
`eq_zero_of_mul_eq_zero_of_volume_pos_or_not_isMeagre` when the measure-large case
assumes `MeasurableSet D ∧ 0 < volume D`. -/
theorem eq_zero_of_mul_eq_zero_of_measurableSet_or_not_isMeagre {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    [Ring K] [NoZeroDivisors K] [Module ℚ K]
    {f : E → K} (hf : IsGroupPolynomial f) {D : Set (E × E)} (hD0 : ∀ p ∈ D, f p.1 * f p.2 = 0)
    (hD : (MeasurableSet D ∧ 0 < volume D) ∨ (BaireMeasurableSet D ∧ ¬ IsMeagre D)) :
    ∀ x : E, f x = 0 :=
  eq_zero_of_mul_eq_zero_of_volume_pos_or_not_isMeagre hf hD0
    (hD.imp_left fun ⟨hDm, hDpos⟩ ↦ ⟨hDm.nullMeasurableSet, hDpos⟩)

/-- Borel-set form of the alternative equation on `E × E`: if `f : E → K` is a group polynomial into
a domain/`ℚ`-module ring `K` and `(x, y) ↦ f x * f y` vanishes on a Borel set `D ⊆ E × E` with
`0 < volume D ∨ ¬ IsMeagre D`, then `f` vanishes everywhere on `E`. -/
theorem eq_zero_of_mul_eq_zero_of_measurableSet {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    [Ring K] [NoZeroDivisors K] [Module ℚ K]
    {f : E → K} (hf : IsGroupPolynomial f) {D : Set (E × E)} (hDm : MeasurableSet D)
    (hD : 0 < volume D ∨ ¬ IsMeagre D) (hD0 : ∀ p ∈ D, f p.1 * f p.2 = 0) :
    ∀ x : E, f x = 0 :=
  eq_zero_of_mul_eq_zero_of_volume_pos_or_not_isMeagre hf hD0
    (hD.imp (fun hpos ↦ ⟨hDm.nullMeasurableSet, hpos⟩) fun hnm ↦ ⟨hDm.baireMeasurableSet, hnm⟩)

/-- Let `f : ℝ → ℂ` be a generalized polynomial such that `f p.1 * f p.2 = 0` for all `p ∈ D` where
`D ⊆ ℝ × ℝ` is either Lebesgue null-measurable of positive measure or Baire-measurable and
non-meagre; then `f x = 0` for every `x : ℝ`. -/
theorem eq_zero_of_mul_eq_zero_on_volume_pos_or_not_isMeagre {f : ℝ → ℂ}
    (hf : IsGroupPolynomial f) {D : Set (ℝ × ℝ)} (hD0 : ∀ p ∈ D, f p.1 * f p.2 = 0)
    (hD : (NullMeasurableSet D volume ∧ 0 < volume D) ∨ (BaireMeasurableSet D ∧ ¬ IsMeagre D)) :
    ∀ x : ℝ, f x = 0 :=
  eq_zero_of_mul_eq_zero_of_volume_pos_or_not_isMeagre hf hD0 hD

/-- Borel-measure specialization of
`eq_zero_of_mul_eq_zero_on_volume_pos_or_not_isMeagre` for `f : ℝ → ℂ` when `D` is
either Borel measurable of positive plane measure or Baire-measurable and non-meagre. -/
theorem eq_zero_of_mul_eq_zero_on_measurableSet_or_not_isMeagre {f : ℝ → ℂ}
    (hf : IsGroupPolynomial f) {D : Set (ℝ × ℝ)} (hD0 : ∀ p ∈ D, f p.1 * f p.2 = 0)
    (hD : (MeasurableSet D ∧ 0 < volume D) ∨ (BaireMeasurableSet D ∧ ¬ IsMeagre D)) :
    ∀ x : ℝ, f x = 0 :=
  eq_zero_of_mul_eq_zero_of_measurableSet_or_not_isMeagre hf hD0 hD

/-- Borel-set planar specialization for `f : ℝ → ℂ`: if `(x, y) ↦ f x * f y` vanishes on a Borel
subset `D ⊆ ℝ × ℝ` with `0 < volume D ∨ ¬ IsMeagre D`, then `f` vanishes everywhere on `ℝ`. -/
theorem eq_zero_real_complex_of_mul_eq_zero_of_measurableSet {f : ℝ → ℂ}
    (hf : IsGroupPolynomial f) {D : Set (ℝ × ℝ)} (hDm : MeasurableSet D)
    (hD : 0 < volume D ∨ ¬ IsMeagre D) (hD0 : ∀ p ∈ D, f p.1 * f p.2 = 0) :
    ∀ x : ℝ, f x = 0 :=
  eq_zero_of_mul_eq_zero_of_measurableSet hf hDm hD hD0

end AlternativeEquation


section CylinderLifting

/-- If `E ⊆ X` is `volume`-null-measurable of positive measure and `Y` has nonzero `s`-finite
`volume`, then the cylinder `E ×ˢ (Set.univ : Set Y)` is `volume`-null-measurable of positive
product measure in `X × Y`. -/
theorem nullMeasurableSet_prod_univ_and_volume_pos {X Y : Type*}
    [MeasureSpace X] [MeasureSpace Y] [SFinite (volume : Measure Y)] (hY : (volume : Measure Y) ≠ 0)
    {E : Set X} (hEm : NullMeasurableSet E volume) (hEpos : 0 < volume E) :
    NullMeasurableSet (E ×ˢ (Set.univ : Set Y)) volume ∧ 0 < volume (E ×ˢ (Set.univ : Set Y)) := by
  rw [Measure.volume_eq_prod]
  refine ⟨hEm.prod nullMeasurableSet_univ, ?_⟩
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos hEpos.ne' (Measure.measure_univ_ne_zero.mpr hY)

/-- Measurable-set counterpart of `nullMeasurableSet_prod_univ_and_volume_pos`: if
`E ⊆ X` is measurable of positive `volume` and `Y` has nonzero `s`-finite `volume`, then
`E ×ˢ (Set.univ : Set Y)` is measurable of positive product `volume`. -/
theorem measurableSet_prod_univ_and_volume_pos {X Y : Type*}
    [MeasureSpace X] [MeasureSpace Y] [SFinite (volume : Measure Y)] (hY : (volume : Measure Y) ≠ 0)
    {E : Set X} (hEm : MeasurableSet E) (hEpos : 0 < volume E) :
    MeasurableSet (E ×ˢ (Set.univ : Set Y)) ∧ 0 < volume (E ×ˢ (Set.univ : Set Y)) :=
  ⟨hEm.prod MeasurableSet.univ,
    (nullMeasurableSet_prod_univ_and_volume_pos hY hEm.nullMeasurableSet hEpos).2⟩

/-- Planar specialization on `ℝ × ℝ`: if `E ⊆ ℝ` is Lebesgue null-measurable of positive measure,
then `E ×ˢ (Set.univ : Set ℝ)` is plane Lebesgue null-measurable of positive measure. -/
theorem nullMeasurableSet_prod_univ_real_and_volume_pos {E : Set ℝ}
    (hEm : NullMeasurableSet E volume) (hEpos : 0 < volume E) :
    NullMeasurableSet (E ×ˢ (Set.univ : Set ℝ)) volume ∧ 0 < volume (E ×ˢ (Set.univ : Set ℝ)) :=
  nullMeasurableSet_prod_univ_and_volume_pos (NeZero.ne volume) hEm hEpos

/-- If `E ⊆ X` is a non-meagre Baire-measurable set and `Y` is a nonempty second-countable Baire
space, then the cylinder `E ×ˢ (Set.univ : Set Y)` is Baire-measurable and non-meagre in `X × Y`. -/
theorem baireMeasurableSet_prod_univ_and_not_isMeagre {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology Y] [BaireSpace Y]
    [Nonempty Y] {E : Set X} (hEb : BaireMeasurableSet E) (hEnm : ¬ IsMeagre E) :
    BaireMeasurableSet (E ×ˢ (Set.univ : Set Y)) ∧ ¬ IsMeagre (E ×ˢ (Set.univ : Set Y)) := by
  have hpre : E ×ˢ (Set.univ : Set Y) = Prod.fst ⁻¹' E := by
    ext ⟨x, _⟩
    simp
  refine ⟨hpre ▸ hEb.preimage continuous_fst isOpenMap_fst, fun hm ↦ hEnm ?_⟩
  have hres := hm.eventually_isMeagre_curry_left
  have huniv_nm : ¬ IsMeagre (Set.univ : Set Y) :=
    not_isMeagre_of_isOpen isOpen_univ univ_nonempty
  change Eᶜ ∈ residual X
  filter_upwards [hres] with x hx hxE
  have hsec : (x, ·) ⁻¹' (E ×ˢ (Set.univ : Set Y)) = Set.univ := by
    ext y
    simp [hxE]
  exact huniv_nm (hsec ▸ hx)

/-- Planar specialization on `ℝ × ℝ`: if `E ⊆ ℝ` is Baire-measurable and non-meagre in `ℝ`, then
`E ×ˢ (Set.univ : Set ℝ)` is Baire-measurable and non-meagre in `ℝ × ℝ`. -/
theorem baireMeasurableSet_prod_univ_real_and_not_isMeagre {E : Set ℝ}
    (hEb : BaireMeasurableSet E) (hEnm : ¬ IsMeagre E) :
    BaireMeasurableSet (E ×ˢ (Set.univ : Set ℝ)) ∧ ¬ IsMeagre (E ×ˢ (Set.univ : Set ℝ)) :=
  baireMeasurableSet_prod_univ_and_not_isMeagre hEb hEnm

/-- Cylinder-lifting equivalence for generalized polynomials `f : ℝ → ℂ`: vanishing on a subset
`E ⊆ ℝ` of positive Lebesgue measure or non-meagre Baire category lifts via `D = E ×ˢ Set.univ` to
vanishing of `f p.1 * f p.2` on a plane subset `D ⊆ ℝ × ℝ` of positive measure or non-meagre Baire
category, and both conditions are equivalent to `∀ x : ℝ, f x = 0`. -/
theorem exists_mul_eq_zero_on_volume_pos_or_not_isMeagre_iff {f : ℝ → ℂ}
    (hf : IsGroupPolynomial f) :
    (∃ E : Set ℝ,
      ((NullMeasurableSet E volume ∧ 0 < volume E) ∨ (BaireMeasurableSet E ∧ ¬ IsMeagre E)) ∧
        ∀ x ∈ E, f x = 0) ↔
      (∃ D : Set (ℝ × ℝ),
        ((NullMeasurableSet D volume ∧ 0 < volume D) ∨ (BaireMeasurableSet D ∧ ¬ IsMeagre D)) ∧
          ∀ p ∈ D, f p.1 * f p.2 = 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨E, hElarge, hE0⟩
    refine ⟨E ×ˢ (Set.univ : Set ℝ), ?_, fun p hp ↦ by simp [hE0 p.1 hp.1]⟩
    exact hElarge.imp
      (fun ⟨hEm, hEpos⟩ ↦ nullMeasurableSet_prod_univ_real_and_volume_pos hEm hEpos)
      fun ⟨hEb, hEnm⟩ ↦ baireMeasurableSet_prod_univ_real_and_not_isMeagre hEb hEnm
  · rintro ⟨D, hDlarge, hD0⟩
    have hall := eq_zero_of_mul_eq_zero_on_volume_pos_or_not_isMeagre hf hD0 hDlarge
    refine ⟨Set.univ, Or.inr ⟨MeasurableSet.univ.baireMeasurableSet, ?_⟩, fun x _ ↦ hall x⟩
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty

end CylinderLifting

section ConditionalInequality

/-- Every nonzero generalized monomial `f : V → B` of even degree `m` (`IsMonomialOfDegree m f`) has
degree `2 ≤ m`. -/
theorem isMonomialOfDegree_two_le_of_even {V B : Type*} [AddCommGroup V] [AddCommGroup B] {m : ℕ}
    {f : V → B} (hf : IsMonomialOfDegree m f) (hm : Even m) :
    2 ≤ m := by
  obtain ⟨k, rfl⟩ := hm
  have h1 : 1 ≤ k + k := hf.one_le
  omega

/-- If `f : ℝ → ℝ` is a homogeneous monomial of even degree `m` satisfying `0 ≤ f p.1 * f p.2` for
all `p ∈ D` where `D ⊆ ℝ × ℝ` is either Lebesgue null-measurable of positive measure or
Baire-measurable and non-meagre, then either `0 ≤ f x` for all `x : ℝ` or `f x ≤ 0` for all
`x : ℝ`. -/
theorem isHomogeneousMonomial_nonneg_or_nonpos_of_volume_pos_or_not_isMeagre {m : ℕ} {f : ℝ → ℝ}
    (hf : IsHomogeneousMonomial m f) (hm : Even m) {D : Set (ℝ × ℝ)}
    (hD0 : ∀ p ∈ D, 0 ≤ f p.1 * f p.2)
    (hD : (NullMeasurableSet D volume ∧ 0 < volume D) ∨ (BaireMeasurableSet D ∧ ¬ IsMeagre D)) :
    (∀ x : ℝ, 0 ≤ f x) ∨ (∀ x : ℝ, f x ≤ 0) := by
  obtain ⟨D', hD'sub, B, hD'm, hBm, hBlarge, hseclarge⟩ :=
    exists_measurableSet_subset_and_section_large hD
  exact isHomogeneousMonomial_nonneg_or_nonpos_of_measurableSet_section hf hm
    (fun p hp ↦ hD0 p (hD'sub hp)) hBm hBlarge
    (fun _ _ ↦ measurable_prodMk_left hD'm) hseclarge

/-- Let `f : ℝ → ℝ` be a homogeneous monomial of even degree `m` satisfying `0 ≤ f p.1 * f p.2` for
all `p ∈ D` where `D ⊆ ℝ × ℝ` is either Lebesgue null-measurable of positive measure or
Baire-measurable and non-meagre; then `0 ≤ f x * f y` for all `x, y : ℝ`. -/
theorem isHomogeneousMonomial_mul_nonneg_of_volume_pos_or_not_isMeagre {m : ℕ} {f : ℝ → ℝ}
    (hf : IsHomogeneousMonomial m f) (hm : Even m) {D : Set (ℝ × ℝ)}
    (hD0 : ∀ p ∈ D, 0 ≤ f p.1 * f p.2)
    (hD : (NullMeasurableSet D volume ∧ 0 < volume D) ∨ (BaireMeasurableSet D ∧ ¬ IsMeagre D))
    (x y : ℝ) :
    0 ≤ f x * f y := by
  rcases isHomogeneousMonomial_nonneg_or_nonpos_of_volume_pos_or_not_isMeagre hf hm hD0 hD with
    hpos | hneg
  · exact mul_nonneg (hpos x) (hpos y)
  · exact mul_nonneg_of_nonpos_of_nonpos (hneg x) (hneg y)

/-- Product-point form (`p : ℝ × ℝ`) of
`isHomogeneousMonomial_mul_nonneg_of_volume_pos_or_not_isMeagre`. -/
theorem isHomogeneousMonomial_mul_nonneg_prod_of_volume_pos_or_not_isMeagre {m : ℕ} {f : ℝ → ℝ}
    (hf : IsHomogeneousMonomial m f) (hm : Even m) {D : Set (ℝ × ℝ)}
    (hD0 : ∀ p ∈ D, 0 ≤ f p.1 * f p.2)
    (hD : (NullMeasurableSet D volume ∧ 0 < volume D) ∨ (BaireMeasurableSet D ∧ ¬ IsMeagre D))
    (p : ℝ × ℝ) :
    0 ≤ f p.1 * f p.2 :=
  isHomogeneousMonomial_mul_nonneg_of_volume_pos_or_not_isMeagre hf hm hD0 hD p.1 p.2

/-- Borel-measure specialization of
`isHomogeneousMonomial_mul_nonneg_of_volume_pos_or_not_isMeagre` when `D ⊆ ℝ × ℝ` is
either Borel measurable of positive Lebesgue measure or Baire-measurable and non-meagre. -/
theorem isHomogeneousMonomial_mul_nonneg_of_measurableSet_or_not_isMeagre {m : ℕ} {f : ℝ → ℝ}
    (hf : IsHomogeneousMonomial m f) (hm : Even m) {D : Set (ℝ × ℝ)}
    (hD0 : ∀ p ∈ D, 0 ≤ f p.1 * f p.2)
    (hD : (MeasurableSet D ∧ 0 < volume D) ∨ (BaireMeasurableSet D ∧ ¬ IsMeagre D))
    (x y : ℝ) :
    0 ≤ f x * f y :=
  isHomogeneousMonomial_mul_nonneg_of_volume_pos_or_not_isMeagre hf hm hD0
    (hD.imp_left fun ⟨hDm, hDpos⟩ ↦ ⟨hDm.nullMeasurableSet, hDpos⟩) x y

/-- Product-point form (`p : ℝ × ℝ`) of
`isHomogeneousMonomial_mul_nonneg_of_measurableSet_or_not_isMeagre`. -/
theorem isHomogeneousMonomial_mul_nonneg_prod_of_measurableSet_or_not_isMeagre {m : ℕ} {f : ℝ → ℝ}
    (hf : IsHomogeneousMonomial m f) (hm : Even m) {D : Set (ℝ × ℝ)}
    (hD0 : ∀ p ∈ D, 0 ≤ f p.1 * f p.2)
    (hD : (MeasurableSet D ∧ 0 < volume D) ∨ (BaireMeasurableSet D ∧ ¬ IsMeagre D))
    (p : ℝ × ℝ) :
    0 ≤ f p.1 * f p.2 :=
  isHomogeneousMonomial_mul_nonneg_of_measurableSet_or_not_isMeagre hf hm hD0 hD p.1 p.2

/-- Borel-set form of the conditional inequality for even-degree homogeneous monomials `f : ℝ → ℝ`:
if `(x, y) ↦ f x * f y` is nonnegative on a Borel subset `D ⊆ ℝ × ℝ` with
`0 < volume D ∨ ¬ IsMeagre D`, then `0 ≤ f x * f y` for all `x, y : ℝ`. -/
theorem isHomogeneousMonomial_mul_nonneg_of_measurableSet {m : ℕ} {f : ℝ → ℝ}
    (hf : IsHomogeneousMonomial m f) (hm : Even m) {D : Set (ℝ × ℝ)} (hDm : MeasurableSet D)
    (hD : 0 < volume D ∨ ¬ IsMeagre D) (hD0 : ∀ p ∈ D, 0 ≤ f p.1 * f p.2) (x y : ℝ) :
    0 ≤ f x * f y :=
  isHomogeneousMonomial_mul_nonneg_of_volume_pos_or_not_isMeagre hf hm hD0
    (hD.imp (fun hpos ↦ ⟨hDm.nullMeasurableSet, hpos⟩) fun hnm ↦ ⟨hDm.baireMeasurableSet, hnm⟩) x y

/-- Sign dichotomy `(∀ x, 0 ≤ f x) ∨ (∀ x, f x ≤ 0)` for a nonzero generalized monomial `f : ℝ → ℝ`
of even degree `m` (`IsMonomialOfDegree m f`, hence `2 ≤ m`) satisfying `0 ≤ f p.1 * f p.2` on a
subset `D ⊆ ℝ × ℝ` that is either Lebesgue null-measurable of positive measure or Baire-measurable
and non-meagre. -/
theorem isMonomialOfDegree_nonneg_or_nonpos_of_volume_pos_or_not_isMeagre {m : ℕ} {f : ℝ → ℝ}
    (hf : IsMonomialOfDegree m f) (hm : Even m) {D : Set (ℝ × ℝ)}
    (hD0 : ∀ p ∈ D, 0 ≤ f p.1 * f p.2)
    (hD : (NullMeasurableSet D volume ∧ 0 < volume D) ∨ (BaireMeasurableSet D ∧ ¬ IsMeagre D)) :
    (∀ x : ℝ, 0 ≤ f x) ∨ (∀ x : ℝ, f x ≤ 0) :=
  isHomogeneousMonomial_nonneg_or_nonpos_of_volume_pos_or_not_isMeagre hf.isHomogeneousMonomial hm
    hD0 hD

/-- Let `f : ℝ → ℝ` be a nonzero generalized monomial of even degree `m` (`IsMonomialOfDegree m f`,
hence `2 ≤ m`) satisfying `0 ≤ f p.1 * f p.2` for all `p ∈ D` where `D ⊆ ℝ × ℝ` is either Lebesgue
null-measurable of positive measure or Baire-measurable and non-meagre; then `0 ≤ f x * f y` for all
`x, y : ℝ`. -/
theorem isMonomialOfDegree_mul_nonneg_of_volume_pos_or_not_isMeagre {m : ℕ} {f : ℝ → ℝ}
    (hf : IsMonomialOfDegree m f) (hm : Even m) {D : Set (ℝ × ℝ)}
    (hD0 : ∀ p ∈ D, 0 ≤ f p.1 * f p.2)
    (hD : (NullMeasurableSet D volume ∧ 0 < volume D) ∨ (BaireMeasurableSet D ∧ ¬ IsMeagre D))
    (x y : ℝ) :
    0 ≤ f x * f y :=
  isHomogeneousMonomial_mul_nonneg_of_volume_pos_or_not_isMeagre hf.isHomogeneousMonomial hm hD0
    hD x y

/-- Product-point form (`p : ℝ × ℝ`) of
`isMonomialOfDegree_mul_nonneg_of_volume_pos_or_not_isMeagre`. -/
theorem isMonomialOfDegree_mul_nonneg_prod_of_volume_pos_or_not_isMeagre {m : ℕ} {f : ℝ → ℝ}
    (hf : IsMonomialOfDegree m f) (hm : Even m) {D : Set (ℝ × ℝ)}
    (hD0 : ∀ p ∈ D, 0 ≤ f p.1 * f p.2)
    (hD : (NullMeasurableSet D volume ∧ 0 < volume D) ∨ (BaireMeasurableSet D ∧ ¬ IsMeagre D))
    (p : ℝ × ℝ) :
    0 ≤ f p.1 * f p.2 :=
  isMonomialOfDegree_mul_nonneg_of_volume_pos_or_not_isMeagre hf hm hD0 hD p.1 p.2

/-- Borel-measure specialization of
`isMonomialOfDegree_mul_nonneg_of_volume_pos_or_not_isMeagre` when `D ⊆ ℝ × ℝ` is
either Borel measurable of positive Lebesgue measure or Baire-measurable and non-meagre. -/
theorem isMonomialOfDegree_mul_nonneg_of_measurableSet_or_not_isMeagre {m : ℕ} {f : ℝ → ℝ}
    (hf : IsMonomialOfDegree m f) (hm : Even m) {D : Set (ℝ × ℝ)}
    (hD0 : ∀ p ∈ D, 0 ≤ f p.1 * f p.2)
    (hD : (MeasurableSet D ∧ 0 < volume D) ∨ (BaireMeasurableSet D ∧ ¬ IsMeagre D))
    (x y : ℝ) :
    0 ≤ f x * f y :=
  isHomogeneousMonomial_mul_nonneg_of_measurableSet_or_not_isMeagre hf.isHomogeneousMonomial hm
    hD0 hD x y

/-- Product-point form (`p : ℝ × ℝ`) of
`isMonomialOfDegree_mul_nonneg_of_measurableSet_or_not_isMeagre`. -/
theorem isMonomialOfDegree_mul_nonneg_prod_of_measurableSet_or_not_isMeagre {m : ℕ} {f : ℝ → ℝ}
    (hf : IsMonomialOfDegree m f) (hm : Even m) {D : Set (ℝ × ℝ)}
    (hD0 : ∀ p ∈ D, 0 ≤ f p.1 * f p.2)
    (hD : (MeasurableSet D ∧ 0 < volume D) ∨ (BaireMeasurableSet D ∧ ¬ IsMeagre D))
    (p : ℝ × ℝ) :
    0 ≤ f p.1 * f p.2 :=
  isMonomialOfDegree_mul_nonneg_of_measurableSet_or_not_isMeagre hf hm hD0 hD p.1 p.2

end ConditionalInequality


end Papers.arxiv_2603_25609
