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

public import PaperLib.SetTheory.Descriptive.FubiniIdeal
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2603_25609.CategoryRigidity

import Mathlib.NumberTheory.Real.Irrational

/-!
# Mixed Measure-Category Rigidity, TFAE Summaries, and Higher-Dimensional Counterexamples

This module completes the formalization of Marek Balcerzak and Michał Popławski,
*Extending theorems of Boros and Menzer* (`arXiv:2603.25609v1`), covering `f̃(x, y) = f(x) f(y)`,
discontinuous generalized monomials on `ℝ`, the mixed measure-category alternative equation and its
`ℝ^k` generalization, the mixed conditional inequality for even-degree generalized monomials, the
`7`-way and `5`-way `List.TFAE` corollaries, the minimal good zero-test set problem, intended-domain
pure-small / mixed-large witnesses, and statement-discrepancy counterexamples with sharp repairs:

1. **Tensor-product map and discontinuous generalized monomials (Sections 1 and 5)**:
   `tensorMul` (`f̃(x, y) = f(x) f(y)`) and Choice-based discontinuous degree-`2`
   generalized monomials on `ℝ` and `ℝ → ℂ`.
2. **Mendez section extraction, cylinder lifting, and mixed alternative equation (Sections 2–5)**:
   Borel horizontal-section and zero-set extraction outside `mendezMeagreNull` and
   `mendezNullMeagre`, cylinder lifting to complements of dual Mendez ideals, and vanishing
   everywhere of group polynomials `f : E → K`, `f : EuclideanSpace ℝ (Fin k) → ℂ`, and `f : ℝ → ℂ`
   when `f(x) f(y) = 0` on a Borel set outside `M ⊗ N` or `N ⊗ M`.
3. **Mixed conditional inequality for even-degree generalized monomials (Section 4)**:
   Sign dichotomy `(∀ x, 0 ≤ f x) ∨ (∀ x, f x ≤ 0)` and global nonnegativity `0 ≤ f x * f y` for
   even-degree homogeneous and nonzero generalized monomials `f : ℝ → ℝ` outside `M ⊗ N` or `N ⊗ M`.
4. **Summary equivalences and minimal good zero-test sets (Section 5)**:
   The `7`-way `List.TFAE` vanishing characterization for generalized polynomials `f : ℝ → ℂ`, the
   `5`-way `List.TFAE` nonnegativity characterization for even-degree real generalized monomials,
   and `IsGoodZeroTestSet` / `MinimalUniquenessSetQuestion`.
5. **Higher-dimensional and coordinate-axis counterexamples with sharp repairs (Sections 4 and 5)**:
   Refutation of the `f : ℝ^k → ℝ` conditional inequality for every `k ≥ 2` via `x_i^2 - x_j^2` on
   an open cone rectangle, paired with the exact dimension criterion `k ≤ 1` (`finrank ℝ E ≤ 1`)
   and the arbitrary-dimension co-negligible (`Dᶜ ∈ M ⊗ N ∨ Dᶜ ∈ N ⊗ M`) repair; smallness of
   `{0} × ℝ` and `ℝ × {0}` paired with the `f(x) = x` counterexample and sharp slice / diagonal
   repairs.
6. **Intended-domain joint non-vacuity witnesses (Sections 2, 3, and 4)**:
   Borel plane sets `D ⊆ ℝ × ℝ` that are both meagre and planar Lebesgue null yet outside both
   `realMeagreNull` and `realNullMeagre`, paired with smooth and discontinuous degree-`2` monomials.

## Main declarations

- `tensorMul`, `exists_not_continuous_monomialOfDegree_two_real`,
  `exists_not_continuous_isGroupPolynomial_real_complex`
- `measurableSet_exists_measurableSet_section_large_of_notMem_mendez`,
  `exists_measurableSet_subset_zero_volume_pos_or_not_isMeagre_of_notMem_mendez`,
  `measurableSet_prod_univ_and_notMem_mendezNullMeagre`,
  `measurableSet_prod_univ_and_notMem_mendezMeagreNull`,
  `eq_zero_of_mul_eq_zero_of_notMem_mendez`,
  `eq_zero_euclidean_complex_of_mul_eq_zero_of_notMem_mendez`,
  `eq_zero_real_complex_of_mul_eq_zero_of_notMem_mendez`,
  `eq_zero_real_complex_of_tensorMul_eq_zero_of_notMem_mendez`
- `isHomogeneousMonomial_nonneg_or_nonpos_of_notMem_mendez`,
  `isHomogeneousMonomial_mul_nonneg_of_notMem_mendez`,
  `isHomogeneousMonomial_tensorMul_nonneg_of_notMem_mendez`,
  `isMonomialOfDegree_nonneg_or_nonpos_of_notMem_mendez`,
  `isMonomialOfDegree_mul_nonneg_of_notMem_mendez`,
  `isMonomialOfDegree_tensorMul_nonneg_of_notMem_mendez`
- `vanishing_real_complex_tfae`,
  `isHomogeneousMonomial_tensorMul_nonneg_tfae`,
  `isMonomialOfDegree_tensorMul_nonneg_tfae`,
  `IsGoodZeroTestSet`, `MinimalUniquenessSetQuestion`,
  `isGoodZeroTestSet_of_volume_pos_or_not_isMeagre`,
  `not_isGoodZeroTestSet_of_finite`
- `euclideanDiffSq`,
  `exists_monomialOfDegree_two_euclidean_not_forall_tensorMul_nonneg`,
  `isHomogeneousMonomial_tensorMul_nonneg_of_finrank_le_one_of_notMem_mendez`,
  `forall_monomialOfDegree_even_euclidean_tensorMul_nonneg_iff_le_one`,
  `isGroupPolynomial_tensorMul_nonneg_of_compl_mem_mendez`,
  `singleton_prod_univ_and_univ_prod_singleton_mem_realPlaneIdeals`,
  `exists_monomialOfDegree_one_tensorMul_eq_zero_on_axes_ne_zero`,
  `forall_mem_singleton_prod_univ_tensorMul_eq_zero_iff`,
  `diagonal_mem_realPlaneIdeals`,
  `forall_mem_diagonal_tensorMul_eq_zero_iff`
- `exists_measurableSet_meagre_volume_zero_notMem_mendez`,
  `exists_monomialOfDegree_two_and_meagre_null_notMem_mendez`,
  `exists_discontinuous_monomial_two_and_meagre_null_notMem_mendez`

## Source correspondence

- `New_Boros_Menzer_20.03__1_.tex` (`arXiv:2603.25609v1`):
  - Section 1, lines 123, 153 and Section 5, line 357: `tensorMul`,
    `tensorMul_def`, `tensorMul_apply`,
    `tensorMul_mk`,
    `exists_not_continuous_monomialOfDegree_two_real`,
    `exists_not_continuous_isGroupPolynomial_real_complex`.
  - Section 2, lines 167–187:
    `exists_measurableSet_meagre_volume_zero_notMem_mendez`,
    `exists_monomialOfDegree_two_and_meagre_null_notMem_mendez`,
    `exists_discontinuous_monomial_two_and_meagre_null_notMem_mendez`.
  - Theorem 3.5 (`\label{twu}`, lines 268–290):
    `measurableSet_exists_measurableSet_section_large_of_notMem_mendez`,
    `exists_measurableSet_subset_zero_volume_pos_or_not_isMeagre_of_notMem_mendez`,
    `eq_zero_of_mul_eq_zero_of_notMem_mendez`,
    `eq_zero_euclidean_complex_of_mul_eq_zero_of_notMem_mendez`,
    `eq_zero_real_complex_of_mul_eq_zero_of_notMem_mendez`,
    `eq_zero_real_complex_of_tensorMul_eq_zero_of_notMem_mendez`.
  - Theorem 4.3 (`\label{tww}`, lines 314–346):
    `isHomogeneousMonomial_nonneg_or_nonpos_of_notMem_mendez`,
    `isHomogeneousMonomial_mul_nonneg_of_notMem_mendez`,
    `isHomogeneousMonomial_tensorMul_nonneg_of_notMem_mendez`,
    `isMonomialOfDegree_nonneg_or_nonpos_of_notMem_mendez`,
    `isMonomialOfDegree_mul_nonneg_of_notMem_mendez`,
    `isMonomialOfDegree_tensorMul_nonneg_of_notMem_mendez`,
    `euclideanDiffSq`, `isMonomialOfDegree_two_euclideanDiffSq`,
    `exists_monomialOfDegree_two_euclidean_not_forall_tensorMul_nonneg`,
    `isHomogeneousMonomial_tensorMul_nonneg_of_finrank_le_one_of_notMem_mendez`,
    `forall_monomialOfDegree_even_euclidean_tensorMul_nonneg_iff_le_one`,
    `isGroupPolynomial_tensorMul_nonneg_of_compl_mem_mendez`.
  - Corollary 5.1 (`\label{C1}`, lines 359–380), Remark 5.2 (`\label{remi}`, lines 382–384),
    Problem 5.3 (lines 388–390), and Corollary 5.4 (`\label{C2}`, lines 392–407):
    `vanishing_real_complex_tfae`,
    `measurableSet_prod_univ_and_notMem_mendezNullMeagre`,
    `measurableSet_prod_univ_and_notMem_mendezMeagreNull`,
    `singleton_prod_univ_and_univ_prod_singleton_mem_realPlaneIdeals`,
    `zero_prod_univ_and_univ_prod_zero_mem_realPlaneIdeals`,
    `exists_monomialOfDegree_one_tensorMul_eq_zero_on_axes_ne_zero`,
    `forall_mem_singleton_prod_univ_tensorMul_eq_zero_iff`,
    `forall_mem_univ_prod_singleton_tensorMul_eq_zero_iff`,
    `eq_zero_of_tensorMul_eq_zero_on_singleton_prod_univ_of_ne_zero`,
    `diagonal_mem_realPlaneIdeals`,
    `forall_mem_diagonal_tensorMul_eq_zero_iff`,
    `IsGoodZeroTestSet`, `MinimalUniquenessSetQuestion`,
    `isGoodZeroTestSet_mono`,
    `isGoodZeroTestSet_of_volume_pos_or_not_isMeagre`,
    `isGoodZeroTestSet_univ`, `not_isGoodZeroTestSet_of_finite`,
    `isGoodZeroTestSet_infinite`,
    `isHomogeneousMonomial_tensorMul_nonneg_tfae`,
    `isMonomialOfDegree_tensorMul_nonneg_tfae`.

## Formalization notes

1. **Section 4, post-Theorem 4.3 remark (line 346, `f : ℝ^k → ℝ`)**: For every `k ≥ 2`, the
   degree-`2` monomial `f(x) = x_0^2 - x_1^2` (`euclideanDiffSq`) satisfies `f(x) f(y) ≥ 0` on the
   nonempty open cone rectangle `{f > 0} × {f > 0}` (Borel, positive measure, Baire non-meagre, and
   outside both `mendezMeagreNull` and `mendezNullMeagre`), while `f(e_0) f(e_1) = -1 < 0`
   (`exists_monomialOfDegree_two_euclidean_not_forall_tensorMul_nonneg`). The generalization holds
   precisely for `k ≤ 1` (`forall_monomialOfDegree_even_euclidean_tensorMul_nonneg_iff_le_one`,
   `isHomogeneousMonomial_tensorMul_nonneg_of_finrank_le_one_of_notMem_mendez`), and holds in
   arbitrary finite dimension when `D` has negligible complement in `M ⊗ N` or `N ⊗ M`
   (`isGroupPolynomial_tensorMul_nonneg_of_compl_mem_mendez`).
2. **Section 5, Remark 5.2 (line 383, vanishing on `{0} × ℝ` or `ℝ × {0}`)**: Both
   `{0} × ℝ` and `ℝ × {0}` are Borel, meagre, planar Lebesgue null, and in both Mendez ideals
   (`zero_prod_univ_and_univ_prod_zero_mem_realPlaneIdeals`), yet any generalized polynomial with
   `f(0) = 0` — such as `f(x) = x` — satisfies `f̃ = 0` on `({0} × ℝ) ∪ (ℝ × {0})` without vanishing
   everywhere (`exists_monomialOfDegree_one_tensorMul_eq_zero_on_axes_ne_zero`). Vanishing of `f̃`
   on `{c} × ℝ` or `ℝ × {c}` is equivalent to `f c = 0 ∨ ∀ x, f x = 0`
   (`forall_mem_singleton_prod_univ_tensorMul_eq_zero_iff`), whereas vanishing on `Set.diagonal ℝ`
   (likewise Borel, meagre, planar-null, and in both Mendez ideals) unconditionally forces `f = 0`
   (`diagonal_mem_realPlaneIdeals`, `forall_mem_diagonal_tensorMul_eq_zero_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2603_25609

open Descriptive Filter Function GroupPolynomial PaperLib.GroupPolynomial MeasureTheory Set
  TopologicalSpace Topology
open scoped ENNReal NNReal fwdDiff

/-! ### 1. Tensor-product map `f̃(x, y) = f(x) f(y)` and discontinuous generalized monomials -/

section TensorMul

/-- Given a map `f : α → β` into a type with multiplication, `tensorMul f : α × α → β` is the
separable product map `p ↦ f p.1 * f p.2` (denoted `f̃(x, y) := f(x) f(y)`). -/
def tensorMul {α β : Type*} [Mul β] (f : α → β) (p : α × α) : β := f p.1 * f p.2

/-- Function-level unfolding of `tensorMul`. -/
theorem tensorMul_def {α β : Type*} [Mul β] (f : α → β) :
    tensorMul f = fun p : α × α ↦ f p.1 * f p.2 := rfl

@[simp, grind =] theorem tensorMul_apply {α β : Type*} [Mul β] (f : α → β) (p : α × α) :
    tensorMul f p = f p.1 * f p.2 := rfl

@[simp, grind =] theorem tensorMul_mk {α β : Type*} [Mul β] (f : α → β) (x y : α) :
    tensorMul f (x, y) = f x * f y := rfl

end TensorMul

section DiscontinuousMonomials

/-- By choosing a `ℚ`-Hamel basis of `ℝ`, there exists a discontinuous generalized monomial
`f : ℝ → ℝ` of even degree `2` (`IsMonomialOfDegree 2 f`) satisfying `0 ≤ f x` for all `x : ℝ`. -/
theorem exists_not_continuous_monomialOfDegree_two_real :
    ∃ f : ℝ → ℝ, IsMonomialOfDegree 2 f ∧ (∀ x : ℝ, 0 ≤ f x) ∧ ¬ Continuous f := by
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  have hne : Nonempty (Module.Basis.ofVectorSpaceIndex ℚ ℝ) := by
    by_contra! hempty
    exact zero_ne_one (b.repr.toEquiv.subsingleton.elim (0 : ℝ) 1)
  obtain ⟨i⟩ := hne
  let φ : ℝ →ₗ[ℚ] ℚ := b.coord i
  let g : ℝ → ℝ := fun x ↦ (φ x : ℝ)
  let f : ℝ → ℝ := fun x ↦ (g x) ^ 2
  have hg_bi : g (b i) = 1 := by simp [g, φ]
  have hg_add : ∀ x y : ℝ, g (x + y) = g x + g y := fun x y ↦ by simp [g, map_add]
  have hf_ne : f ≠ 0 := fun h0 ↦ by have h1 := congr_fun h0 (b i); simp [f, hg_bi] at h1
  have hf_mon : IsMonomialOfDegree 2 f := by
    rw [isMonomialOfDegree_iff_forall_fwdDiff_iter_eq_factorial_smul]
    refine ⟨by decide, hf_ne, fun x y ↦ ?_⟩
    simp only [iterate_succ_apply', iterate_zero_apply, fwdDiff_apply, f, hg_add,
      Nat.factorial_two, two_nsmul]
    ring
  refine ⟨f, hf_mon, fun x ↦ sq_nonneg (g x), fun hcont ↦ ?_⟩
  have habs_cont : Continuous (fun t : ℝ ↦ |g (t * b i)|) := by
    have hcomp : (fun t : ℝ ↦ |g (t * b i)|) = fun t : ℝ ↦ Real.sqrt (f (t * b i)) := by
      ext t; simp [f, Real.sqrt_sq_eq_abs]
    exact hcomp ▸ Real.continuous_sqrt.comp (hcont.comp (continuous_id.mul continuous_const))
  have hrat_eq : ∀ q : ℚ, |g ((q : ℝ) * b i)| = |(q : ℝ)| := fun q ↦ by
    have hq : g ((q : ℝ) * b i) = (q : ℝ) := by
      change (φ (q • b i) : ℝ) = (q : ℝ); simp [φ, b.repr_self]
    rw [hq]
  have hall_eq : (fun t : ℝ ↦ |g (t * b i)|) = fun t : ℝ ↦ |t| :=
    Rat.denseRange_cast.equalizer habs_cont continuous_abs (funext hrat_eq)
  have hsqrt2 : |g (Real.sqrt 2 * b i)| = Real.sqrt 2 := by
    simpa [abs_of_nonneg (Real.sqrt_nonneg 2)] using congr_fun hall_eq (Real.sqrt 2)
  refine absurd irrational_sqrt_two fun hirr ↦ ?_
  have hroot : Real.sqrt 2 = |(φ (Real.sqrt 2 * b i) : ℝ)| := hsqrt2.symm
  rcases abs_cases ((φ (Real.sqrt 2 * b i) : ℚ) : ℝ) with ⟨hval, _⟩ | ⟨hval, _⟩
  · exact hirr ⟨φ (Real.sqrt 2 * b i), hval.symm.trans hroot.symm⟩
  · exact hirr ⟨-φ (Real.sqrt 2 * b i), by push_cast; linarith⟩

/-- There exists a discontinuous generalized monomial (and hence generalized polynomial)
`f : ℝ → ℂ` of degree `2`. -/
theorem exists_not_continuous_isGroupPolynomial_real_complex :
    ∃ f : ℝ → ℂ, IsMonomialOfDegree 2 f ∧ IsGroupPolynomial f ∧ ¬ Continuous f := by
  obtain ⟨f₀, hf₀_mon, _, hf₀_nc⟩ := exists_not_continuous_monomialOfDegree_two_real
  let f : ℝ → ℂ := fun x ↦ (f₀ x : ℂ)
  have hf_ne : f ≠ 0 := fun h0 ↦ hf₀_mon.ne_zero <| funext fun x ↦
    Complex.ofReal_injective (by simpa [f] using congr_fun h0 x)
  have hf_mon : IsMonomialOfDegree 2 f := by
    rw [isMonomialOfDegree_iff_forall_fwdDiff_iter_eq_factorial_smul]
    have hbase := (isMonomialOfDegree_iff_forall_fwdDiff_iter_eq_factorial_smul.mp hf₀_mon).2.2
    refine ⟨by decide, hf_ne, fun x y ↦ ?_⟩
    simpa [f, iterate_succ_apply', iterate_zero_apply, fwdDiff_apply, two_nsmul] using
      congr_arg (Complex.ofRealHom : ℝ →+* ℂ) (hbase x y)
  refine ⟨f, hf_mon, hf_mon.isHomogeneousMonomial.isGroupPolynomialOfDegLe.isGroupPolynomial,
    fun hcont ↦ hf₀_nc ?_⟩
  exact (show f₀ = Complex.re ∘ f by ext x; simp [f]) ▸ Complex.continuous_re.comp hcont

end DiscontinuousMonomials


/-! ### 2. Mendez section extraction, cylinder lifting, and mixed alternative equation -/

section MendezSectionAndCylinder

/-- For any Borel measurable set `D ⊆ E × E` on a finite-dimensional normed real vector space `E`
equipped with an additive Haar Borel `volume`, if `D` lies outside `mendezMeagreNull E volume` or
`mendezNullMeagre volume E`, then there exists a Borel base set `B ⊆ E` with
`volume B ≠ 0 ∨ ¬ IsMeagre B` whose horizontal sections `Prod.mk x ⁻¹' D` (`x ∈ B`) satisfy
`volume (Prod.mk x ⁻¹' D) ≠ 0 ∨ ¬ IsMeagre (Prod.mk x ⁻¹' D)`. -/
theorem measurableSet_exists_measurableSet_section_large_of_notMem_mendez {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {D : Set (E × E)}
    (hDm : MeasurableSet D) (hDl : D ∉ SigmaIdeal.mendezMeagreNull E (volume : Measure E) ∨
      D ∉ SigmaIdeal.mendezNullMeagre (volume : Measure E) E) :
    ∃ B : Set E, MeasurableSet B ∧ (volume B ≠ 0 ∨ ¬ IsMeagre B) ∧
      ∀ x ∈ B, volume (Prod.mk x ⁻¹' D) ≠ 0 ∨ ¬ IsMeagre (Prod.mk x ⁻¹' D) := by
  rcases hDl with hMN | hNM
  · rw [SigmaIdeal.mendezMeagreNull_def, hDm.notMem_fubiniProd_iff,
      SigmaIdeal.mem_meagre_iff] at hMN
    refine ⟨(SigmaIdeal.measureNull (volume : Measure E)).nonIdealSections D,
      hDm.nonIdealSections_measureNull (volume : Measure E), Or.inr hMN, fun x hx ↦ Or.inl ?_⟩
    simpa only [SigmaIdeal.mem_nonIdealSections_iff, SigmaIdeal.mem_measureNull_iff] using hx
  · rw [SigmaIdeal.mendezNullMeagre_def, hDm.notMem_fubiniProd_iff,
      SigmaIdeal.mem_measureNull_iff] at hNM
    refine ⟨(SigmaIdeal.meagre E).nonIdealSections D, hDm.nonIdealSections_meagre, Or.inl hNM,
      fun x hx ↦ Or.inr ?_⟩
    simpa only [SigmaIdeal.mem_nonIdealSections_iff, SigmaIdeal.mem_meagre_iff] using hx

/-- If `E ⊆ X` is Borel measurable of positive `volume` and `Y` is a nonempty Baire Borel space,
then the vertical cylinder `E ×ˢ (Set.univ : Set Y)` is Borel measurable and does not belong to
`mendezNullMeagre volume Y`. -/
theorem measurableSet_prod_univ_and_notMem_mendezNullMeagre {X Y : Type*}
    [MeasureSpace X] [TopologicalSpace Y] [BaireSpace Y] [Nonempty Y] [MeasurableSpace Y]
    {E : Set X} (hEm : MeasurableSet E) (hEpos : 0 < volume E) :
    MeasurableSet (E ×ˢ (Set.univ : Set Y)) ∧
      E ×ˢ (Set.univ : Set Y) ∉ SigmaIdeal.mendezNullMeagre (volume : Measure X) Y := by
  refine ⟨hEm.prod MeasurableSet.univ, ?_⟩
  rw [SigmaIdeal.mendezNullMeagre_def, SigmaIdeal.mem_fubiniProd_prod_iff hEm MeasurableSet.univ,
    not_or, SigmaIdeal.mem_measureNull_iff]
  exact ⟨hEpos.ne', SigmaIdeal.isProper_meagre Y⟩

/-- If `E ⊆ X` is a non-meagre Borel set and `Y` has nonzero `volume`, then the vertical cylinder
`E ×ˢ (Set.univ : Set Y)` is Borel measurable and does not belong to
`mendezMeagreNull X volume`. -/
theorem measurableSet_prod_univ_and_notMem_mendezMeagreNull {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [MeasureSpace Y]
    (hY : (volume : Measure Y) Set.univ ≠ 0) {E : Set X} (hEm : MeasurableSet E)
    (hEnm : ¬ IsMeagre E) :
    MeasurableSet (E ×ˢ (Set.univ : Set Y)) ∧
      E ×ˢ (Set.univ : Set Y) ∉ SigmaIdeal.mendezMeagreNull X (volume : Measure Y) := by
  refine ⟨hEm.prod MeasurableSet.univ, ?_⟩
  rw [SigmaIdeal.mendezMeagreNull_def, SigmaIdeal.mem_fubiniProd_prod_iff hEm MeasurableSet.univ,
    not_or, SigmaIdeal.mem_meagre_iff, SigmaIdeal.mem_measureNull_iff]
  exact ⟨hEnm, hY⟩

end MendezSectionAndCylinder

section MixedAlternativeEquation

/-- Borel zero-set reduction outside Mendez ideals (requiring no polynomial assumption on `f`): if
`K` has no zero divisors and `f p.1 * f p.2 = 0` for all `p ∈ D` where `D ⊆ E × E` is Borel and
lies outside `mendezMeagreNull E volume` or `mendezNullMeagre volume E`, then there exists a Borel
subset `A ⊆ E` with `0 < volume A ∨ ¬ IsMeagre A` on which `f` vanishes identically. -/
theorem exists_measurableSet_subset_zero_volume_pos_or_not_isMeagre_of_notMem_mendez {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    [MulZeroClass K] [NoZeroDivisors K] {f : E → K} {D : Set (E × E)} (hDm : MeasurableSet D)
    (hDl : D ∉ SigmaIdeal.mendezMeagreNull E (volume : Measure E) ∨
      D ∉ SigmaIdeal.mendezNullMeagre (volume : Measure E) E)
    (hD0 : ∀ p ∈ D, f p.1 * f p.2 = 0) :
    ∃ A : Set E, MeasurableSet A ∧ (0 < volume A ∨ ¬ IsMeagre A) ∧ ∀ x ∈ A, f x = 0 := by
  obtain ⟨B, hBm, hBlarge, hseclarge⟩ :=
    measurableSet_exists_measurableSet_section_large_of_notMem_mendez hDm hDl
  by_cases hex : ∃ x ∈ B, ∀ y ∈ Prod.mk x ⁻¹' D, f y = 0
  · obtain ⟨x, hxB, hx0⟩ := hex
    exact ⟨Prod.mk x ⁻¹' D, measurable_prodMk_left hDm,
      (hseclarge x hxB).imp_left pos_iff_ne_zero.mpr, hx0⟩
  · push Not at hex
    refine ⟨B, hBm, hBlarge.imp_left pos_iff_ne_zero.mpr, fun x hxB ↦ ?_⟩
    obtain ⟨y, hxy, hfy⟩ := hex x hxB
    exact (mul_eq_zero.mp (hD0 (x, y) hxy)).resolve_right hfy

/-- Mixed measure-category alternative equation on a finite-dimensional real normed space `E`: if
`K` is a ring without zero divisors that is a `ℚ`-module, `f : E → K` is a group polynomial, and
`f p.1 * f p.2 = 0` for all `p ∈ D` where `D ⊆ E × E` is Borel and lies outside
`mendezMeagreNull E volume` or `mendezNullMeagre volume E`, then `f` vanishes everywhere on `E`. -/
theorem eq_zero_of_mul_eq_zero_of_notMem_mendez {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    [Ring K] [NoZeroDivisors K] [Module ℚ K] {f : E → K} (hf : IsGroupPolynomial f)
    {D : Set (E × E)} (hDm : MeasurableSet D)
    (hDl : D ∉ SigmaIdeal.mendezMeagreNull E (volume : Measure E) ∨
      D ∉ SigmaIdeal.mendezNullMeagre (volume : Measure E) E)
    (hD0 : ∀ p ∈ D, f p.1 * f p.2 = 0) : ∀ x : E, f x = 0 := by
  obtain ⟨B, hBm, hBlarge, hseclarge⟩ :=
    measurableSet_exists_measurableSet_section_large_of_notMem_mendez hDm hDl
  exact eq_zero_of_mul_eq_zero_of_measurableSet_section hf hDm hD0 hBm hBlarge hseclarge

/-- Euclidean-space specialization (`f : EuclideanSpace ℝ (Fin k) → ℂ`) of the mixed
measure-category alternative equation: if `f` is a generalized polynomial and `f p.1 * f p.2 = 0`
on a Borel subset `D` of `ℝ^k × ℝ^k` outside `mendezMeagreNull` or `mendezNullMeagre`, then `f`
vanishes everywhere on `EuclideanSpace ℝ (Fin k)`. -/
theorem eq_zero_euclidean_complex_of_mul_eq_zero_of_notMem_mendez {k : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → ℂ} (hf : IsGroupPolynomial f)
    {D : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))} (hDm : MeasurableSet D)
    (hDl : D ∉ SigmaIdeal.mendezMeagreNull (EuclideanSpace ℝ (Fin k)) volume ∨
      D ∉ SigmaIdeal.mendezNullMeagre volume (EuclideanSpace ℝ (Fin k)))
    (hD0 : ∀ p ∈ D, f p.1 * f p.2 = 0) : ∀ x : EuclideanSpace ℝ (Fin k), f x = 0 :=
  eq_zero_of_mul_eq_zero_of_notMem_mendez hf hDm hDl hD0

/-- Let `f : ℝ → ℂ` be a generalized polynomial such that `f x * f y = 0` for all `(x, y) ∈ D`,
where `D ⊆ ℝ × ℝ` is a Borel set with `D ∉ realMeagreNull ∨ D ∉ realNullMeagre`; then `f x = 0` for
every `x : ℝ`. -/
theorem eq_zero_real_complex_of_mul_eq_zero_of_notMem_mendez {f : ℝ → ℂ}
    (hf : IsGroupPolynomial f) {D : Set (ℝ × ℝ)} (hDm : MeasurableSet D)
    (hDl : D ∉ SigmaIdeal.realMeagreNull ∨ D ∉ SigmaIdeal.realNullMeagre)
    (hD0 : ∀ x y : ℝ, (x, y) ∈ D → f x * f y = 0) : ∀ x : ℝ, f x = 0 :=
  eq_zero_of_mul_eq_zero_of_notMem_mendez hf hDm
    (by simpa only [SigmaIdeal.mem_realMeagreNull_iff, SigmaIdeal.mem_realNullMeagre_iff] using hDl)
    fun p hp ↦ hD0 p.1 p.2 hp

/-- Uncurried `tensorMul` formulation of
`eq_zero_real_complex_of_mul_eq_zero_of_notMem_mendez`. -/
theorem eq_zero_real_complex_of_tensorMul_eq_zero_of_notMem_mendez {f : ℝ → ℂ}
    (hf : IsGroupPolynomial f) {D : Set (ℝ × ℝ)} (hDm : MeasurableSet D)
    (hDl : D ∉ SigmaIdeal.realMeagreNull ∨ D ∉ SigmaIdeal.realNullMeagre)
    (hD0 : ∀ p ∈ D, tensorMul f p = 0) : ∀ x : ℝ, f x = 0 :=
  eq_zero_real_complex_of_mul_eq_zero_of_notMem_mendez hf hDm hDl fun x y hxy ↦ hD0 (x, y) hxy

end MixedAlternativeEquation

/-! ### 3. Mixed conditional inequality for even-degree generalized monomials -/

section MixedConditionalInequality

/-- If `f : ℝ → ℝ` is a homogeneous monomial of even degree `m` satisfying `0 ≤ f x * f y` for all
`(x, y) ∈ D` where `D ⊆ ℝ × ℝ` is Borel with `D ∉ realMeagreNull ∨ D ∉ realNullMeagre`, then either
`0 ≤ f x` for all `x : ℝ` or `f x ≤ 0` for all `x : ℝ`. -/
theorem isHomogeneousMonomial_nonneg_or_nonpos_of_notMem_mendez {m : ℕ} {f : ℝ → ℝ}
    (hf : IsHomogeneousMonomial m f) (hm : Even m) {D : Set (ℝ × ℝ)} (hDm : MeasurableSet D)
    (hDl : D ∉ SigmaIdeal.realMeagreNull ∨ D ∉ SigmaIdeal.realNullMeagre)
    (hD : ∀ x y : ℝ, (x, y) ∈ D → 0 ≤ f x * f y) :
    (∀ x : ℝ, 0 ≤ f x) ∨ (∀ x : ℝ, f x ≤ 0) := by
  have hDl' : D ∉ SigmaIdeal.mendezMeagreNull ℝ (volume : Measure ℝ) ∨
      D ∉ SigmaIdeal.mendezNullMeagre (volume : Measure ℝ) ℝ := by
    simpa only [SigmaIdeal.mem_realMeagreNull_iff, SigmaIdeal.mem_realNullMeagre_iff] using hDl
  obtain ⟨B, hBm, hBlarge, hseclarge⟩ :=
    measurableSet_exists_measurableSet_section_large_of_notMem_mendez hDm hDl'
  exact isHomogeneousMonomial_nonneg_or_nonpos_of_measurableSet_section hf hm
    (fun p hp ↦ hD p.1 p.2 hp) hBm hBlarge
    (fun _ _ ↦ measurable_prodMk_left hDm) hseclarge

/-- Let `f : ℝ → ℝ` be a homogeneous monomial of even degree `m` satisfying `0 ≤ f x * f y` for all
`(x, y) ∈ D`, where `D ⊆ ℝ × ℝ` is a Borel set with `D ∉ realMeagreNull ∨ D ∉ realNullMeagre`; then
`0 ≤ f x * f y` holds for all `x, y : ℝ`. -/
theorem isHomogeneousMonomial_mul_nonneg_of_notMem_mendez {m : ℕ} {f : ℝ → ℝ}
    (hf : IsHomogeneousMonomial m f) (hm : Even m) {D : Set (ℝ × ℝ)} (hDm : MeasurableSet D)
    (hDl : D ∉ SigmaIdeal.realMeagreNull ∨ D ∉ SigmaIdeal.realNullMeagre)
    (hD : ∀ x y : ℝ, (x, y) ∈ D → 0 ≤ f x * f y) (x y : ℝ) : 0 ≤ f x * f y := by
  rcases isHomogeneousMonomial_nonneg_or_nonpos_of_notMem_mendez hf hm hDm hDl hD with hpos | hneg
  · exact mul_nonneg (hpos x) (hpos y)
  · exact mul_nonneg_of_nonpos_of_nonpos (hneg x) (hneg y)

/-- Uncurried `tensorMul` formulation of
`isHomogeneousMonomial_mul_nonneg_of_notMem_mendez`. -/
theorem isHomogeneousMonomial_tensorMul_nonneg_of_notMem_mendez {m : ℕ} {f : ℝ → ℝ}
    (hf : IsHomogeneousMonomial m f) (hm : Even m) {D : Set (ℝ × ℝ)} (hDm : MeasurableSet D)
    (hDl : D ∉ SigmaIdeal.realMeagreNull ∨ D ∉ SigmaIdeal.realNullMeagre)
    (hD : ∀ p ∈ D, 0 ≤ tensorMul f p) (p : ℝ × ℝ) : 0 ≤ tensorMul f p :=
  isHomogeneousMonomial_mul_nonneg_of_notMem_mendez hf hm hDm hDl
    (fun x y hxy ↦ hD (x, y) hxy) p.1 p.2

/-- Nonzero generalized-monomial specialization (`IsMonomialOfDegree m f`, even `m ≥ 2`) of
`isHomogeneousMonomial_nonneg_or_nonpos_of_notMem_mendez`. -/
theorem isMonomialOfDegree_nonneg_or_nonpos_of_notMem_mendez {m : ℕ} {f : ℝ → ℝ}
    (hf : IsMonomialOfDegree m f) (hm : Even m) {D : Set (ℝ × ℝ)} (hDm : MeasurableSet D)
    (hDl : D ∉ SigmaIdeal.realMeagreNull ∨ D ∉ SigmaIdeal.realNullMeagre)
    (hD : ∀ x y : ℝ, (x, y) ∈ D → 0 ≤ f x * f y) :
    (∀ x : ℝ, 0 ≤ f x) ∨ (∀ x : ℝ, f x ≤ 0) :=
  isHomogeneousMonomial_nonneg_or_nonpos_of_notMem_mendez hf.isHomogeneousMonomial hm hDm hDl hD

/-- Let `f : ℝ → ℝ` be a nonzero generalized monomial of even degree `m` (`IsMonomialOfDegree m f`,
hence `2 ≤ m`) satisfying `0 ≤ f x * f y` for all `(x, y) ∈ D`, where `D ⊆ ℝ × ℝ` is Borel with
`D ∉ realMeagreNull ∨ D ∉ realNullMeagre`; then `0 ≤ f x * f y` holds for all `x, y : ℝ`. -/
theorem isMonomialOfDegree_mul_nonneg_of_notMem_mendez {m : ℕ} {f : ℝ → ℝ}
    (hf : IsMonomialOfDegree m f) (hm : Even m) {D : Set (ℝ × ℝ)} (hDm : MeasurableSet D)
    (hDl : D ∉ SigmaIdeal.realMeagreNull ∨ D ∉ SigmaIdeal.realNullMeagre)
    (hD : ∀ x y : ℝ, (x, y) ∈ D → 0 ≤ f x * f y) (x y : ℝ) : 0 ≤ f x * f y :=
  isHomogeneousMonomial_mul_nonneg_of_notMem_mendez hf.isHomogeneousMonomial hm hDm hDl hD x y

/-- Uncurried `tensorMul` formulation of
`isMonomialOfDegree_mul_nonneg_of_notMem_mendez`. -/
theorem isMonomialOfDegree_tensorMul_nonneg_of_notMem_mendez {m : ℕ} {f : ℝ → ℝ}
    (hf : IsMonomialOfDegree m f) (hm : Even m) {D : Set (ℝ × ℝ)} (hDm : MeasurableSet D)
    (hDl : D ∉ SigmaIdeal.realMeagreNull ∨ D ∉ SigmaIdeal.realNullMeagre)
    (hD : ∀ p ∈ D, 0 ≤ tensorMul f p) (p : ℝ × ℝ) : 0 ≤ tensorMul f p :=
  isHomogeneousMonomial_tensorMul_nonneg_of_notMem_mendez hf.isHomogeneousMonomial hm hDm hDl hD p

end MixedConditionalInequality

/-! ### 4. Summary `List.TFAE` equivalences and minimal good zero-test sets -/

section SummaryTFAEAndOpenProblem

private lemma volume_real_univ_pos : 0 < (volume : Measure ℝ) Set.univ :=
  pos_iff_ne_zero.mpr SigmaIdeal.isProper_measureNull_real_volume

private lemma volume_real_prod_univ_pos : 0 < (volume : Measure (ℝ × ℝ)) Set.univ := by
  have h := SigmaIdeal.isProper_realNullNull
  rw [SigmaIdeal.isProper_iff, SigmaIdeal.mem_realNullNull_iff] at h
  exact pos_iff_ne_zero.mpr h

/-- Seven-way vanishing equivalence for generalized polynomials `f : ℝ → ℂ`: vanishing of `f` on a
Borel set of positive measure or a Borel non-meagre set in `ℝ`, vanishing of `tensorMul f` on a
Borel plane set of positive measure, a Borel non-meagre plane set, a Borel set outside
`realMeagreNull`, or a Borel set outside `realNullMeagre`, and identical vanishing of `f` on `ℝ`
are all equivalent. -/
theorem vanishing_real_complex_tfae {f : ℝ → ℂ} (hf : IsGroupPolynomial f) :
    List.TFAE
      [∃ E : Set ℝ, MeasurableSet E ∧ 0 < volume E ∧ ∀ x ∈ E, f x = 0,
       ∃ E : Set ℝ, MeasurableSet E ∧ ¬ IsMeagre E ∧ ∀ x ∈ E, f x = 0,
       ∃ D : Set (ℝ × ℝ), MeasurableSet D ∧ 0 < volume D ∧ ∀ p ∈ D, tensorMul f p = 0,
       ∃ D : Set (ℝ × ℝ), MeasurableSet D ∧ ¬ IsMeagre D ∧ ∀ p ∈ D, tensorMul f p = 0,
       ∃ D : Set (ℝ × ℝ), MeasurableSet D ∧ D ∉ SigmaIdeal.realMeagreNull ∧
         ∀ p ∈ D, tensorMul f p = 0,
       ∃ D : Set (ℝ × ℝ), MeasurableSet D ∧ D ∉ SigmaIdeal.realNullMeagre ∧
         ∀ p ∈ D, tensorMul f p = 0,
       ∀ x : ℝ, f x = 0] := by
  tfae_have 1 → 7 := fun ⟨E, hEm, hEpos, hE0⟩ ↦
    eq_zero_real_complex_of_measurableSet_volume_pos hf hEm hEpos hE0
  tfae_have 2 → 7 := fun ⟨E, hEm, hEnm, hE0⟩ ↦
    eq_zero_real_complex_of_measurableSet_not_isMeagre hf hEm hEnm hE0
  tfae_have 3 → 7 := fun ⟨D, hDm, hDpos, hD0⟩ ↦
    eq_zero_real_complex_of_mul_eq_zero_of_measurableSet hf hDm (Or.inl hDpos) hD0
  tfae_have 4 → 7 := fun ⟨D, hDm, hDnm, hD0⟩ ↦
    eq_zero_real_complex_of_mul_eq_zero_of_measurableSet hf hDm (Or.inr hDnm) hD0
  tfae_have 5 → 7 := fun ⟨D, hDm, hDl, hD0⟩ ↦
    eq_zero_real_complex_of_tensorMul_eq_zero_of_notMem_mendez hf hDm (Or.inl hDl) hD0
  tfae_have 6 → 7 := fun ⟨D, hDm, hDl, hD0⟩ ↦
    eq_zero_real_complex_of_tensorMul_eq_zero_of_notMem_mendez hf hDm (Or.inr hDl) hD0
  tfae_have 7 → 1 := fun h0 ↦ ⟨Set.univ, MeasurableSet.univ, volume_real_univ_pos, fun x _ ↦ h0 x⟩
  tfae_have 7 → 2 := fun h0 ↦
    ⟨Set.univ, MeasurableSet.univ, SigmaIdeal.isProper_meagre ℝ, fun x _ ↦ h0 x⟩
  tfae_have 7 → 3 := fun h0 ↦
    ⟨Set.univ, MeasurableSet.univ, volume_real_prod_univ_pos, fun p _ ↦ by simp [h0]⟩
  tfae_have 7 → 4 := fun h0 ↦
    ⟨Set.univ, MeasurableSet.univ, SigmaIdeal.isProper_meagre (ℝ × ℝ), fun p _ ↦ by simp [h0]⟩
  tfae_have 7 → 5 := fun h0 ↦
    ⟨Set.univ, MeasurableSet.univ, SigmaIdeal.isProper_realMeagreNull, fun p _ ↦ by simp [h0]⟩
  tfae_have 7 → 6 := fun h0 ↦
    ⟨Set.univ, MeasurableSet.univ, SigmaIdeal.isProper_realNullMeagre, fun p _ ↦ by simp [h0]⟩
  tfae_finish

/-- Five-way nonnegativity equivalence for even-degree homogeneous monomials `f : ℝ → ℝ`:
nonnegativity of `tensorMul f` on a Borel plane set of positive measure, on a Borel non-meagre plane
set, on a Borel set outside `realMeagreNull`, on a Borel set outside `realNullMeagre`, and
everywhere on `ℝ × ℝ` are all equivalent. -/
theorem isHomogeneousMonomial_tensorMul_nonneg_tfae {m : ℕ} {f : ℝ → ℝ}
    (hf : IsHomogeneousMonomial m f) (hm : Even m) :
    List.TFAE
      [∃ D : Set (ℝ × ℝ), MeasurableSet D ∧ 0 < volume D ∧ ∀ p ∈ D, 0 ≤ tensorMul f p,
       ∃ D : Set (ℝ × ℝ), MeasurableSet D ∧ ¬ IsMeagre D ∧ ∀ p ∈ D, 0 ≤ tensorMul f p,
       ∃ D : Set (ℝ × ℝ), MeasurableSet D ∧ D ∉ SigmaIdeal.realMeagreNull ∧
         ∀ p ∈ D, 0 ≤ tensorMul f p,
       ∃ D : Set (ℝ × ℝ), MeasurableSet D ∧ D ∉ SigmaIdeal.realNullMeagre ∧
         ∀ p ∈ D, 0 ≤ tensorMul f p,
       ∀ p : ℝ × ℝ, 0 ≤ tensorMul f p] := by
  tfae_have 1 → 5 := fun ⟨D, hDm, hDpos, hD0⟩ p ↦
    isHomogeneousMonomial_mul_nonneg_of_measurableSet hf hm hDm (Or.inl hDpos) hD0 p.1 p.2
  tfae_have 2 → 5 := fun ⟨D, hDm, hDnm, hD0⟩ p ↦
    isHomogeneousMonomial_mul_nonneg_of_measurableSet hf hm hDm (Or.inr hDnm) hD0 p.1 p.2
  tfae_have 3 → 5 := fun ⟨D, hDm, hDl, hD0⟩ p ↦
    isHomogeneousMonomial_tensorMul_nonneg_of_notMem_mendez hf hm hDm (Or.inl hDl) hD0 p
  tfae_have 4 → 5 := fun ⟨D, hDm, hDl, hD0⟩ p ↦
    isHomogeneousMonomial_tensorMul_nonneg_of_notMem_mendez hf hm hDm (Or.inr hDl) hD0 p
  tfae_have 5 → 1 := fun h ↦
    ⟨Set.univ, MeasurableSet.univ, volume_real_prod_univ_pos, fun p _ ↦ h p⟩
  tfae_have 5 → 2 := fun h ↦
    ⟨Set.univ, MeasurableSet.univ, SigmaIdeal.isProper_meagre (ℝ × ℝ), fun p _ ↦ h p⟩
  tfae_have 5 → 3 := fun h ↦
    ⟨Set.univ, MeasurableSet.univ, SigmaIdeal.isProper_realMeagreNull, fun p _ ↦ h p⟩
  tfae_have 5 → 4 := fun h ↦
    ⟨Set.univ, MeasurableSet.univ, SigmaIdeal.isProper_realNullMeagre, fun p _ ↦ h p⟩
  tfae_finish

/-- Five-way nonnegativity equivalence (`List.TFAE`) specialized to nonzero generalized monomials
`f : ℝ → ℝ` of even degree `m` (`IsMonomialOfDegree m f`, hence `2 ≤ m`). -/
theorem isMonomialOfDegree_tensorMul_nonneg_tfae {m : ℕ} {f : ℝ → ℝ}
    (hf : IsMonomialOfDegree m f) (hm : Even m) :
    List.TFAE
      [∃ D : Set (ℝ × ℝ), MeasurableSet D ∧ 0 < volume D ∧ ∀ p ∈ D, 0 ≤ tensorMul f p,
       ∃ D : Set (ℝ × ℝ), MeasurableSet D ∧ ¬ IsMeagre D ∧ ∀ p ∈ D, 0 ≤ tensorMul f p,
       ∃ D : Set (ℝ × ℝ), MeasurableSet D ∧ D ∉ SigmaIdeal.realMeagreNull ∧
         ∀ p ∈ D, 0 ≤ tensorMul f p,
       ∃ D : Set (ℝ × ℝ), MeasurableSet D ∧ D ∉ SigmaIdeal.realNullMeagre ∧
         ∀ p ∈ D, 0 ≤ tensorMul f p,
       ∀ p : ℝ × ℝ, 0 ≤ tensorMul f p] :=
  isHomogeneousMonomial_tensorMul_nonneg_tfae hf.isHomogeneousMonomial hm

/-- A subset `E ⊆ ℝ` is a *good* zero-test (uniqueness) set for generalized polynomials if every
generalized polynomial `f : ℝ → ℂ` vanishing on `E` vanishes identically on `ℝ`. -/
def IsGoodZeroTestSet (E : Set ℝ) : Prop :=
  ∀ f : ℝ → ℂ, IsGroupPolynomial f → (∀ x ∈ E, f x = 0) → ∀ x : ℝ, f x = 0

/-- Explicit unfolding of `IsGoodZeroTestSet`. -/
theorem isGoodZeroTestSet_def (E : Set ℝ) :
    IsGoodZeroTestSet E =
      (∀ f : ℝ → ℂ, IsGroupPolynomial f → (∀ x ∈ E, f x = 0) → ∀ x : ℝ, f x = 0) := rfl

@[simp, grind =] theorem isGoodZeroTestSet_iff {E : Set ℝ} :
    IsGoodZeroTestSet E ↔
      ∀ f : ℝ → ℂ, IsGroupPolynomial f → (∀ x ∈ E, f x = 0) → ∀ x : ℝ, f x = 0 := Iff.rfl

/-- Open question of Balcerzak and Popławski (`arXiv:2603.25609v1`): does every good zero-test
subset `E ⊆ ℝ` for generalized polynomials contain an inclusion-minimal good subset `M ⊆ E`? -/
def MinimalUniquenessSetQuestion : Prop :=
  ∀ E : Set ℝ, IsGoodZeroTestSet E → ∃ M ⊆ E, Minimal IsGoodZeroTestSet M

/-- Explicit unfolding of `MinimalUniquenessSetQuestion`. -/
theorem minimalUniquenessSetQuestion_def :
    MinimalUniquenessSetQuestion =
      (∀ E : Set ℝ, IsGoodZeroTestSet E → ∃ M ⊆ E, Minimal IsGoodZeroTestSet M) := rfl

@[simp, grind =] theorem minimalUniquenessSetQuestion_iff :
    MinimalUniquenessSetQuestion ↔
      ∀ E : Set ℝ, IsGoodZeroTestSet E → ∃ M ⊆ E, Minimal IsGoodZeroTestSet M := Iff.rfl

/-- Any superset of a good zero-test set in `ℝ` is again a good zero-test set. -/
theorem isGoodZeroTestSet_mono {E F : Set ℝ} (hEF : E ⊆ F) (hE : IsGoodZeroTestSet E) :
    IsGoodZeroTestSet F := fun f hf hF0 ↦ hE f hf fun x hxE ↦ hF0 x (hEF hxE)

/-- Every subset `E ⊆ ℝ` that is either Lebesgue null-measurable of positive measure or
Baire-measurable and non-meagre is a good zero-test set. -/
theorem isGoodZeroTestSet_of_volume_pos_or_not_isMeagre {E : Set ℝ}
    (hE : (NullMeasurableSet E volume ∧ 0 < volume E) ∨ (BaireMeasurableSet E ∧ ¬ IsMeagre E)) :
    IsGoodZeroTestSet E :=
  fun _ hf hE0 ↦ eq_zero_real_complex_of_volume_pos_or_not_isMeagre hf hE hE0

/-- The whole line `Set.univ : Set ℝ` is a good zero-test set. -/
theorem isGoodZeroTestSet_univ : IsGoodZeroTestSet Set.univ := fun _ _ h0 x ↦ h0 x (mem_univ x)

/-- No finite subset `E ⊆ ℝ` is a good zero-test set, since a monic polynomial vanishing on `E`
remains nonzero outside `E`. -/
theorem not_isGoodZeroTestSet_of_finite {E : Set ℝ} (hE : E.Finite) : ¬ IsGoodZeroTestSet E := by
  intro hgood
  let P : Polynomial ℂ := ∏ a ∈ hE.toFinset, (Polynomial.X - Polynomial.C (a : ℂ))
  let f : ℝ → ℂ := fun x ↦ P.eval (x : ℂ)
  have hpow_gp : ∀ n : ℕ, IsGroupPolynomial (fun x : ℝ ↦ (x : ℂ) ^ n) := fun n ↦ by
    have heq : (fun x : ℝ ↦ (x : ℂ) ^ n) =
        (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).evalDiag ∘ Complex.ofRealHom.toAddMonoidHom := by
      ext x; simp
    have hdeg := (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).isGroupPolynomialOfDegLe_evalDiag
    exact heq ▸ (hdeg.comp_addMonoidHom Complex.ofRealHom.toAddMonoidHom).isGroupPolynomial
  have hsum_gp : ∀ s : Finset ℕ,
      IsGroupPolynomial (fun x : ℝ ↦ ∑ n ∈ s, P.coeff n * (x : ℂ) ^ n) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp_rw [Finset.sum_empty]; exact isGroupPolynomial_const 0
    | insert n t hnt ih =>
      have hins : (fun x : ℝ ↦ ∑ k ∈ insert n t, P.coeff k * (x : ℂ) ^ k) =
          P.coeff n • (fun x : ℝ ↦ (x : ℂ) ^ n) +
            fun x : ℝ ↦ ∑ k ∈ t, P.coeff k * (x : ℂ) ^ k := by ext x; simp [Finset.sum_insert hnt]
      exact hins ▸ ((hpow_gp n).smul (P.coeff n)).add ih
  have hf_eq : f = fun x : ℝ ↦ ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n * (x : ℂ) ^ n := by
    ext x; simp [f, Polynomial.eval_eq_sum_range]
  have hf_gp : IsGroupPolynomial f := hf_eq ▸ hsum_gp (Finset.range (P.natDegree + 1))
  have hf_E : ∀ x ∈ E, f x = 0 := fun x hxE ↦ by
    dsimp [f]; rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (hE.mem_toFinset.mpr hxE) (by simp)
  let M : ℝ := 1 + ∑ a ∈ hE.toFinset, |a|
  have hM_gt : ∀ a ∈ hE.toFinset, a < M := fun a ha ↦ by
    have hle := Finset.single_le_sum (fun b _ ↦ abs_nonneg b) ha
    have ha_le : a ≤ |a| := le_abs_self a; dsimp [M]; linarith
  have hf_M_ne : f M ≠ 0 := by
    dsimp [f]; rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun a ha ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact mod_cast (hM_gt a ha).ne'
  exact hf_M_ne (hgood f hf_gp hf_E M)

/-- Every good zero-test set `E ⊆ ℝ` is infinite. -/
theorem isGoodZeroTestSet_infinite {E : Set ℝ} (hE : IsGoodZeroTestSet E) : E.Infinite :=
  fun hfin ↦ not_isGoodZeroTestSet_of_finite hfin hE

end SummaryTFAEAndOpenProblem

/-! ### 5. Statement-discrepancy counterexamples and sharp repaired theorems -/

section HigherDimensionalCounterexampleAndRepairs

/-- Indefinite quadratic form `x ↦ x i ^ 2 - x j ^ 2` on `EuclideanSpace ℝ (Fin k)`. -/
def euclideanDiffSq {k : ℕ} (i j : Fin k) (x : EuclideanSpace ℝ (Fin k)) : ℝ := x i ^ 2 - x j ^ 2

/-- Function-level unfolding of `euclideanDiffSq`. -/
theorem euclideanDiffSq_def {k : ℕ} (i j : Fin k) :
    euclideanDiffSq i j = fun x : EuclideanSpace ℝ (Fin k) ↦ x i ^ 2 - x j ^ 2 := rfl

@[simp, grind =]
theorem euclideanDiffSq_apply {k : ℕ} (i j : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    euclideanDiffSq i j x = x i ^ 2 - x j ^ 2 := rfl

/-- For any two distinct coordinates `i ≠ j` in `Fin k`, `euclideanDiffSq i j` is a continuous
generalized monomial of degree `2` on `EuclideanSpace ℝ (Fin k)`. -/
theorem isMonomialOfDegree_two_euclideanDiffSq {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    IsMonomialOfDegree 2 (euclideanDiffSq i j) ∧ Continuous (euclideanDiffSq i j) := by
  refine ⟨?_, ((PiLp.continuous_apply 2 _ i).pow 2).sub ((PiLp.continuous_apply 2 _ j).pow 2)⟩
  rw [isMonomialOfDegree_iff_forall_fwdDiff_iter_eq_factorial_smul]
  refine ⟨by decide, fun h0 ↦ ?_, fun x y ↦ ?_⟩
  · have hval := congr_fun h0 (EuclideanSpace.single i 1); simp [hij] at hval
  · simp only [iterate_succ_apply', iterate_zero_apply, fwdDiff_apply,
      euclideanDiffSq_apply, PiLp.add_apply, Nat.factorial_two, two_nsmul]
    ring

/-- Counterexample in every dimension `k ≥ 2` to extending the even-degree conditional inequality
theorem from `ℝ` to `EuclideanSpace ℝ (Fin k)`: the continuous degree-`2` monomial
`f(x) = x_0^2 - x_1^2` satisfies `0 ≤ tensorMul f p` on an open nonempty cone rectangle `D` (which
is Borel, of positive Lebesgue measure, Baire non-meagre, and outside both `mendezMeagreNull` and
`mendezNullMeagre`), yet `tensorMul f` takes the value `-1 < 0` at `(e_0, e_1)`. -/
theorem exists_monomialOfDegree_two_euclidean_not_forall_tensorMul_nonneg {k : ℕ} (hk : 2 ≤ k) :
    ∃ (f : EuclideanSpace ℝ (Fin k) → ℝ)
      (D : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))),
      IsMonomialOfDegree 2 f ∧ Continuous f ∧ IsOpen D ∧ MeasurableSet D ∧
        0 < volume D ∧ ¬ IsMeagre D ∧
        D ∉ SigmaIdeal.mendezMeagreNull (EuclideanSpace ℝ (Fin k)) volume ∧
        D ∉ SigmaIdeal.mendezNullMeagre volume (EuclideanSpace ℝ (Fin k)) ∧
        (∀ p ∈ D, 0 ≤ tensorMul f p) ∧ ∃ p, tensorMul f p < 0 := by
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have hij : i ≠ j := Fin.ne_of_val_ne (by simp [i, j])
  obtain ⟨hf_mon, hf_cont⟩ := isMonomialOfDegree_two_euclideanDiffSq hij
  let U : Set (EuclideanSpace ℝ (Fin k)) := {x | 0 < euclideanDiffSq i j x}
  have hUo : IsOpen U := isOpen_Ioi.preimage hf_cont
  have hUm : MeasurableSet U := hUo.measurableSet
  have he_i : EuclideanSpace.single i (1 : ℝ) ∈ U := by
    change 0 < euclideanDiffSq i j (EuclideanSpace.single i 1); simp [hij]
  have hUne : U.Nonempty := ⟨EuclideanSpace.single i 1, he_i⟩
  have hUpos : 0 < volume U := hUo.measure_pos volume hUne
  have hUnm : ¬ IsMeagre U := not_isMeagre_of_isOpen hUo hUne
  let D : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) := U ×ˢ U
  have hDo : IsOpen D := hUo.prod hUo
  have hDne : D.Nonempty := hUne.prod hUne
  refine ⟨euclideanDiffSq i j, D, hf_mon, hf_cont, hDo, hDo.measurableSet,
    hDo.measure_pos volume hDne, not_isMeagre_of_isOpen hDo hDne, ?_, ?_,
    fun p hp ↦ le_of_lt (mul_pos hp.1 hp.2),
    ⟨(EuclideanSpace.single i 1, EuclideanSpace.single j 1), by simp [hij, hij.symm]⟩⟩
  · rw [SigmaIdeal.mendezMeagreNull_def, SigmaIdeal.mem_fubiniProd_prod_iff hUm hUm, not_or,
      SigmaIdeal.mem_meagre_iff, SigmaIdeal.mem_measureNull_iff]
    exact ⟨hUnm, hUpos.ne'⟩
  · rw [SigmaIdeal.mendezNullMeagre_def, SigmaIdeal.mem_fubiniProd_prod_iff hUm hUm, not_or,
      SigmaIdeal.mem_measureNull_iff, SigmaIdeal.mem_meagre_iff]
    exact ⟨hUpos.ne', hUnm⟩

private lemma preimage_continuousLinearEquiv_null_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (S : Set F) : volume (e ⁻¹' S) = 0 ↔ volume S = 0 := by
  let μ : Measure F := Measure.map e (volume : Measure E)
  have hhaar : μ.IsAddHaarMeasure :=
    e.toAddEquiv.isAddHaarMeasure_map volume e.continuous e.symm.continuous
  let K₀ : PositiveCompacts F :=
    ⟨⟨Metric.closedBall (0 : F) 1, ProperSpace.isCompact_closedBall 0 1⟩,
      ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
        (Metric.mem_ball_self zero_lt_one)⟩⟩
  have hμK : μ K₀ ≠ 0 := (Measure.measure_pos_of_nonempty_interior μ K₀.interior_nonempty).ne'
  have hvK : (volume : Measure F) K₀ ≠ 0 :=
    (Measure.measure_pos_of_nonempty_interior volume K₀.interior_nonempty).ne'
  have hpre : volume (e ⁻¹' S) = μ S := (e.toHomeomorph.toMeasurableEquiv.map_apply S).symm
  have hμ_eq : μ S = μ K₀ * Measure.addHaarMeasure K₀ S := by
    conv_lhs => rw [Measure.addHaarMeasure_unique μ K₀]
    simp [smul_apply]
  have hv_eq : (volume : Measure F) S = (volume : Measure F) K₀ * Measure.addHaarMeasure K₀ S := by
    conv_lhs => rw [Measure.addHaarMeasure_unique (volume : Measure F) K₀]
    simp [smul_apply]
  rw [hpre, hμ_eq, hv_eq, mul_eq_zero, mul_eq_zero, or_iff_right hμK, or_iff_right hvK]

/-- Sharp dimension-`≤ 1` repair: on any finite-dimensional normed real vector space `E` with
`Module.finrank ℝ E ≤ 1` and additive Haar Borel `volume`, if `f : E → ℝ` is a homogeneous monomial
of even degree `m` and `0 ≤ tensorMul f p` on a Borel set `D ⊆ E × E` outside
`mendezMeagreNull E volume` or `mendezNullMeagre volume E`, then `0 ≤ tensorMul f p` holds for all
`p : E × E`. -/
theorem isHomogeneousMonomial_tensorMul_nonneg_of_finrank_le_one_of_notMem_mendez {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (hdim : Module.finrank ℝ E ≤ 1) {m : ℕ} {f : E → ℝ} (hf : IsHomogeneousMonomial m f)
    (hm : Even m) {D : Set (E × E)} (hDm : MeasurableSet D)
    (hDl : D ∉ SigmaIdeal.mendezMeagreNull E (volume : Measure E) ∨
      D ∉ SigmaIdeal.mendezNullMeagre (volume : Measure E) E)
    (hD : ∀ p ∈ D, 0 ≤ tensorMul f p) (p : E × E) : 0 ≤ tensorMul f p := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdim with h0 | h1
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp h0
    rw [tensorMul_apply, hsub.elim p.1 0, hsub.elim p.2 0]; exact mul_self_nonneg (f 0)
  · let e : ℝ ≃L[ℝ] E :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [h1] : Module.finrank ℝ ℝ = Module.finrank ℝ E)
    let g : ℝ → ℝ := f ∘ e
    have hg : IsHomogeneousMonomial m g :=
      isHomogeneousMonomial_iff_forall_fwdDiff_iter_eq_factorial_smul.mpr fun x y ↦ by
        have hiter :=
          congr_fun (fwdDiff_iter_comp_addMonoidHom y m f e.toLinearMap.toAddMonoidHom) x
        simpa [g] using hiter.trans
          (isHomogeneousMonomial_iff_forall_fwdDiff_iter_eq_factorial_smul.mp hf (e x) (e y))
    obtain ⟨B, hBm, hBlarge, hseclarge⟩ :=
      measurableSet_exists_measurableSet_section_large_of_notMem_mendez hDm hDl
    have hpull : ∀ S : Set E, volume S ≠ 0 ∨ ¬ IsMeagre S →
        volume (e ⁻¹' S) ≠ 0 ∨ ¬ IsMeagre (e ⁻¹' S) := fun S hS ↦
      hS.imp (mt (preimage_continuousLinearEquiv_null_iff e S).mp)
        (mt (e.toHomeomorph.isMeagre_preimage (s := S)).mp)
    have heval := isHomogeneousMonomial_mul_nonneg_of_measurableSet_section hg hm
      (D := (Prod.map e e) ⁻¹' D)
      (fun q hq ↦ hD (e q.1, e q.2) hq) (hBm.preimage e.continuous.measurable) (hpull B hBlarge)
      (fun x _ ↦ (measurable_prodMk_left hDm).preimage e.continuous.measurable)
      (fun x hx ↦ hpull (Prod.mk (e x) ⁻¹' D) (hseclarge (e x) hx)) (e.symm p.1) (e.symm p.2)
    simpa [g, tensorMul_apply] using heval

/-- Exact dimension characterization on `EuclideanSpace ℝ (Fin k)`: the mixed-ideal conditional
inequality implication holds for all even-degree generalized monomials on `EuclideanSpace ℝ (Fin k)`
if and only if `k ≤ 1`. -/
theorem forall_monomialOfDegree_even_euclidean_tensorMul_nonneg_iff_le_one {k : ℕ} :
    (∀ (m : ℕ) (f : EuclideanSpace ℝ (Fin k) → ℝ), IsMonomialOfDegree m f → Even m →
      ∀ D : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)), MeasurableSet D →
        (D ∉ SigmaIdeal.mendezMeagreNull (EuclideanSpace ℝ (Fin k)) volume ∨
          D ∉ SigmaIdeal.mendezNullMeagre volume (EuclideanSpace ℝ (Fin k))) →
        (∀ p ∈ D, 0 ≤ tensorMul f p) → ∀ p, 0 ≤ tensorMul f p) ↔ k ≤ 1 := by
  refine ⟨fun hall ↦ ?_, fun hk m f hf hm D hDm hDl hD p ↦
    isHomogeneousMonomial_tensorMul_nonneg_of_finrank_le_one_of_notMem_mendez
      (by simpa using hk) hf.isHomogeneousMonomial hm hDm hDl hD p⟩
  by_contra! hgt
  obtain ⟨f, D, hf_mon, _, _, hDm, _, _, hMN, _, hD, ⟨p₀, hp₀⟩⟩ :=
    exists_monomialOfDegree_two_euclidean_not_forall_tensorMul_nonneg (Nat.succ_le_of_lt hgt)
  exact hp₀.not_ge (hall 2 f hf_mon (by decide) D hDm (Or.inl hMN) hD p₀)

private lemma tendsto_sum_finset_zero {α : Type*} (s : Finset α) {f : α → ℕ → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ a ∈ s, f a n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    simpa using (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_apply_add_inv_succ_smul_of_isGroupPolynomial {E : Type*}
    [AddCommGroup E] [Module ℝ E] {f : E → ℝ} (hf : IsGroupPolynomial f) (x u : E) :
    Tendsto (fun n : ℕ ↦ f (x + ((n : ℝ) + 1)⁻¹ • u)) atTop (𝓝 (f x)) := by
  let L : ℝ →+ E :=
    { toFun := fun t ↦ t • u, map_zero' := zero_smul ℝ u, map_add' := fun s t ↦ add_smul s t u }
  let ψ : ℝ → ℝ := (fun y : E ↦ f (y + x)) ∘ L
  have hψ_gp : IsGroupPolynomial ψ := (hf.shift x).comp_addMonoidHom L
  obtain ⟨d, hd⟩ := isGroupPolynomial_iff_exists_isGeneralizedPolynomialOfDegLe.mp hψ_gp
  obtain ⟨a₀, a, ha, hψeq⟩ := isGeneralizedPolynomialOfDegLe_iff.mp hd
  have hψ0 : ψ 0 = a₀ := by
    rw [hψeq 0, Finset.sum_eq_zero (fun j _ ↦ (a j).evalDiag_zero_of_pos (Nat.succ_pos j.1)),
      add_zero]
  have hfx : f x = a₀ := by simpa [ψ, L] using hψ0
  have hrew : (fun n : ℕ ↦ f (x + ((n : ℝ) + 1)⁻¹ • u)) =
      fun n : ℕ ↦ a₀ + ∑ j : Fin d, (a j).evalDiag (((n : ℝ) + 1)⁻¹) := by
    ext n; simpa [ψ, L, add_comm] using hψeq (((n : ℝ) + 1)⁻¹)
  rw [hrew, hfx]
  suffices hsum : Tendsto (fun n : ℕ ↦ ∑ j : Fin d, (a j).evalDiag (((n : ℝ) + 1)⁻¹))
      atTop (𝓝 0) by simpa using tendsto_const_nhds.add hsum
  refine tendsto_sum_finset_zero Finset.univ fun j _ ↦ ?_
  have hmon : IsHomogeneousMonomial (j.1 + 1) (a j).evalDiag :=
    isHomogeneousMonomial_iff.mpr ⟨a j, ha j, rfl⟩
  have hlim := isHomogeneousMonomial_tendsto_apply_add_inv_succ_mul hmon 0 1
  rw [(a j).evalDiag_zero_of_pos (Nat.succ_pos j.1)] at hlim
  simpa using hlim

/-- Closed-range rigidity for arbitrary (possibly discontinuous) group polynomials `f : E → ℝ` on a
finite-dimensional normed real vector space `E` with additive Haar Borel `volume`: if `H ⊆ ℝ` is
closed and `{x : E | f x ∉ H}` is either `volume`-null or meagre in `E`, then `f x ∈ H` for every
`x : E`. -/
theorem mem_isClosed_of_volume_setOf_notMem_eq_zero_or_isMeagre {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {f : E → ℝ} (hf : IsGroupPolynomial f) {H : Set ℝ} (hH : IsClosed H)
    (hsmall : volume {x : E | f x ∉ H} = 0 ∨ IsMeagre {x : E | f x ∉ H}) (x : E) : f x ∈ H := by
  let S : ℕ → E → E := fun n y ↦ x + ((n : ℝ) + 1)⁻¹ • y
  let A : Set E := {z : E | f z ∉ H}
  have huniv_ne : (volume : Measure E) Set.univ ≠ 0 :=
    Measure.measure_univ_ne_zero.mpr (NeZero.ne (volume : Measure E))
  rcases hsmall with hnull | hmeagre
  · by_cases hsub : Subsingleton E
    · by_contra hxA
      have huniv : A = Set.univ := eq_univ_of_forall fun w ↦ hsub.elim x w ▸ hxA
      exact huniv_ne (huniv ▸ hnull)
    · have _ : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
      have hSn : ∀ n : ℕ, volume (S n ⁻¹' A) = 0 := fun n ↦ by
        have hc : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
        have hpre : S n ⁻¹' A = (((n : ℝ) + 1)⁻¹ • ·) ⁻¹' ((x + ·) ⁻¹' A) := rfl
        rw [hpre, Measure.addHaar_preimage_smul volume hc, measure_preimage_add, hnull, mul_zero]
      obtain ⟨u, -, hu⟩ := nonempty_of_measure_ne_zero (s := Set.univ \ ⋃ n : ℕ, S n ⁻¹' A)
        (by rwa [measure_sdiff_null (measure_iUnion_null hSn)])
      refine hH.mem_of_tendsto (tendsto_apply_add_inv_succ_smul_of_isGroupPolynomial hf x u)
        (Eventually.of_forall fun n ↦ not_not.mp fun hnot ↦ hu (mem_iUnion.mpr ⟨n, hnot⟩))
  · have hSn : ∀ n : ℕ, IsMeagre (S n ⁻¹' A) := fun n ↦ by
      have hc : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
      exact ((Homeomorph.smulOfNeZero (((n : ℝ) + 1)⁻¹) hc).trans
        (Homeomorph.addLeft x)).isMeagre_preimage.mpr hmeagre
    have hUmeagre : IsMeagre (⋃ n : ℕ, S n ⁻¹' A) := isMeagre_iUnion hSn
    obtain ⟨u, hu⟩ := nonempty_of_not_isMeagre (s := (⋃ n : ℕ, S n ⁻¹' A)ᶜ) fun hcompl ↦
      SigmaIdeal.isProper_meagre E ((hUmeagre.union hcompl).mono fun _ _ ↦ em _)
    refine hH.mem_of_tendsto (tendsto_apply_add_inv_succ_smul_of_isGroupPolynomial hf x u)
      (Eventually.of_forall fun n ↦ not_not.mp fun hnot ↦ hu (mem_iUnion.mpr ⟨n, hnot⟩))

/-- Sharp arbitrary-dimension co-negligible repair: on any finite-dimensional normed real vector
space `E` with additive Haar Borel `volume` (of arbitrary dimension), if `f : E → ℝ` is a group
polynomial and `0 ≤ tensorMul f p` holds on a set `D ⊆ E × E` whose complement `Dᶜ` belongs to
`mendezMeagreNull E volume` or `mendezNullMeagre volume E`, then `0 ≤ tensorMul f p` holds for every
`p : E × E`. -/
theorem isGroupPolynomial_tensorMul_nonneg_of_compl_mem_mendez {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {f : E → ℝ} (hf : IsGroupPolynomial f) {D : Set (E × E)}
    (hDc : Dᶜ ∈ SigmaIdeal.mendezMeagreNull E (volume : Measure E) ∨
      Dᶜ ∈ SigmaIdeal.mendezNullMeagre (volume : Measure E) E)
    (hD : ∀ p ∈ D, 0 ≤ tensorMul f p) (p : E × E) : 0 ≤ tensorMul f p := by
  have hhp : IsGroupPolynomial (fun x : E ↦ f x * f p.2) := by
    have hrew : (fun x : E ↦ f x * f p.2) = f p.2 • f := by ext x; simp [mul_comm]
    exact hrew ▸ hf.smul (f p.2)
  rcases hDc with hMN | hNM
  · obtain ⟨B, _, hDcB, hBmeagre⟩ := SigmaIdeal.mem_mendezMeagreNull_iff.mp hMN
    have hx_good : ∀ x : E, volume (Prod.mk x ⁻¹' B) = 0 → 0 ≤ f x * f p.2 := fun x hx0 ↦ by
      have hsub : {y : E | (fun z : E ↦ f x * f z) y ∉ Set.Ici (0 : ℝ)} ⊆ Prod.mk x ⁻¹' B :=
        fun y hy ↦ by_contra fun hyB ↦ hy (hD (x, y) (by_contra fun hnot ↦ hyB (hDcB hnot)))
      exact mem_isClosed_of_volume_setOf_notMem_eq_zero_or_isMeagre (hf.smul (f x)) isClosed_Ici
        (Or.inl (measure_mono_null hsub hx0)) p.2
    have hsub_x : {x : E | (fun z : E ↦ f z * f p.2) x ∉ Set.Ici (0 : ℝ)} ⊆
        {x : E | volume (Prod.mk x ⁻¹' B) ≠ 0} := fun x hx h0 ↦ hx (hx_good x h0)
    exact mem_isClosed_of_volume_setOf_notMem_eq_zero_or_isMeagre hhp isClosed_Ici
      (Or.inr (hBmeagre.mono hsub_x)) p.1
  · obtain ⟨B, _, hDcB, hBnull⟩ := SigmaIdeal.mem_mendezNullMeagre_iff.mp hNM
    have hx_good : ∀ x : E, IsMeagre (Prod.mk x ⁻¹' B) → 0 ≤ f x * f p.2 := fun x hxm ↦ by
      have hsub : {y : E | (fun z : E ↦ f x * f z) y ∉ Set.Ici (0 : ℝ)} ⊆ Prod.mk x ⁻¹' B :=
        fun y hy ↦ by_contra fun hyB ↦ hy (hD (x, y) (by_contra fun hnot ↦ hyB (hDcB hnot)))
      exact mem_isClosed_of_volume_setOf_notMem_eq_zero_or_isMeagre (hf.smul (f x)) isClosed_Ici
        (Or.inr (hxm.mono hsub)) p.2
    have hsub_x : {x : E | (fun z : E ↦ f z * f p.2) x ∉ Set.Ici (0 : ℝ)} ⊆
        {x : E | ¬ IsMeagre (Prod.mk x ⁻¹' B)} := fun x hx hnm ↦ hx (hx_good x hnm)
    exact mem_isClosed_of_volume_setOf_notMem_eq_zero_or_isMeagre hhp isClosed_Ici
      (Or.inl (measure_mono_null hsub_x hBnull)) p.1

end HigherDimensionalCounterexampleAndRepairs


section CoordinateAxesAndDiagonal

open Descriptive.SigmaIdeal in
/-- For any `c : ℝ`, both `{c} × ℝ` and `ℝ × {c}` are Borel, meagre in `ℝ × ℝ`, of planar Lebesgue
measure zero, and belong to both `realMeagreNull` and `realNullMeagre`. -/
theorem singleton_prod_univ_and_univ_prod_singleton_mem_realPlaneIdeals (c : ℝ) :
    (MeasurableSet (({c} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) ∧
      IsMeagre (({c} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) ∧
      volume (({c} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = 0 ∧
      ({c} : Set ℝ) ×ˢ (Set.univ : Set ℝ) ∈ realMeagreNull ∧
      ({c} : Set ℝ) ×ˢ (Set.univ : Set ℝ) ∈ realNullMeagre) ∧
    (MeasurableSet ((Set.univ : Set ℝ) ×ˢ ({c} : Set ℝ)) ∧
      IsMeagre ((Set.univ : Set ℝ) ×ˢ ({c} : Set ℝ)) ∧
      volume ((Set.univ : Set ℝ) ×ˢ ({c} : Set ℝ)) = 0 ∧
      (Set.univ : Set ℝ) ×ˢ ({c} : Set ℝ) ∈ realMeagreNull ∧
      (Set.univ : Set ℝ) ×ˢ ({c} : Set ℝ) ∈ realNullMeagre) := by
  have hcm : MeasurableSet ({c} : Set ℝ) := measurableSet_singleton c
  have hcM : ({c} : Set ℝ) ∈ meagre ℝ :=
    (isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton c)).isMeagre
  have hcN : ({c} : Set ℝ) ∈ measureNull (volume : Measure ℝ) := measure_singleton c
  refine ⟨⟨hcm.prod MeasurableSet.univ,
      mem_realMeagreMeagre_iff.mp (prod_mem_fubiniProd_left (meagre ℝ) hcm hcM Set.univ),
      mem_realNullNull_iff.mp (prod_mem_fubiniProd_left _ hcm hcN Set.univ),
      prod_mem_fubiniProd_left _ hcm hcM Set.univ,
      by rw [mem_realNullMeagre_iff, mendezNullMeagre_def]
         exact prod_mem_fubiniProd_left (meagre ℝ) hcm hcN Set.univ⟩,
    ⟨MeasurableSet.univ.prod hcm,
      mem_realMeagreMeagre_iff.mp (prod_mem_fubiniProd_right (meagre ℝ) Set.univ hcm hcM),
      mem_realNullNull_iff.mp (prod_mem_fubiniProd_right _ Set.univ hcm hcN),
      prod_mem_fubiniProd_right (meagre ℝ) Set.univ hcm hcN,
      by rw [mem_realNullMeagre_iff, mendezNullMeagre_def]
         exact prod_mem_fubiniProd_right _ Set.univ hcm hcM⟩⟩

open Descriptive.SigmaIdeal in
/-- Specialization of `singleton_prod_univ_and_univ_prod_singleton_mem_realPlaneIdeals` to the
coordinate axes `{0} × ℝ` and `ℝ × {0}`: both are Borel, meagre, of planar Lebesgue measure zero,
and members of `realMeagreNull` and `realNullMeagre`. -/
theorem zero_prod_univ_and_univ_prod_zero_mem_realPlaneIdeals :
    (MeasurableSet (({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) ∧
      IsMeagre (({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) ∧
      volume (({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = 0 ∧
      ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ) ∈ realMeagreNull ∧
      ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ) ∈ realNullMeagre) ∧
    (MeasurableSet ((Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ)) ∧
      IsMeagre ((Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ)) ∧
      volume ((Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ)) = 0 ∧
      (Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ) ∈ realMeagreNull ∧
      (Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ) ∈ realNullMeagre) :=
  singleton_prod_univ_and_univ_prod_singleton_mem_realPlaneIdeals 0

open Descriptive.SigmaIdeal in
/-- The diagonal `Set.diagonal ℝ` is Borel measurable, meagre in `ℝ × ℝ`, of planar Lebesgue
measure zero, and belongs to both `realMeagreNull` and `realNullMeagre`. -/
theorem diagonal_mem_realPlaneIdeals :
    MeasurableSet (Set.diagonal ℝ) ∧ IsMeagre (Set.diagonal ℝ) ∧
      volume (Set.diagonal ℝ) = 0 ∧ Set.diagonal ℝ ∈ realMeagreNull ∧
      Set.diagonal ℝ ∈ realNullMeagre := by
  have heq : Set.diagonal ℝ = shearedDiffSet ({0} : Set ℝ) := by
    ext ⟨x, y⟩; simp [mem_diagonal_iff, mem_shearedDiffSet_iff, sub_eq_zero, eq_comm]
  have h0m : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  have hdm : MeasurableSet (Set.diagonal ℝ) := heq ▸ measurableSet_shearedDiffSet h0m
  obtain ⟨hMN, hNN⟩ := heq ▸ shearedDiffSet_mem_mendezMeagreNull h0m (measure_singleton 0)
  have hsecM : (meagre ℝ).nonIdealSections (Set.diagonal ℝ) = ∅ := by
    ext x
    simp only [mem_nonIdealSections_iff, mem_meagre_iff, mem_empty_iff_false, iff_false, not_not]
    have hpre : Prod.mk x ⁻¹' Set.diagonal ℝ = {x} := by ext y; simp [eq_comm]
    exact hpre ▸ (isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton x)).isMeagre
  have hMM : Set.diagonal ℝ ∈ realMeagreMeagre := by
    rw [realMeagreMeagre_def, hdm.mem_fubiniProd_iff, hsecM]; exact (meagre ℝ).empty_mem
  have hNM : Set.diagonal ℝ ∈ realNullMeagre := by
    rw [mem_realNullMeagre_iff, mendezNullMeagre_def, hdm.mem_fubiniProd_iff, hsecM]
    exact (measureNull (volume : Measure ℝ)).empty_mem
  exact ⟨hdm, mem_realMeagreMeagre_iff.mp hMM, mem_realNullNull_iff.mp hNN, hMN, hNM⟩


/-- Counterexample to the coordinate-axis vanishing claim on `{0} × ℝ` and `ℝ × {0}`: the
continuous degree-`1` generalized monomial `f : ℝ → ℂ := fun x ↦ (x : ℂ)` has `tensorMul f = 0`
identically on `({0} × ℝ) ∪ (ℝ × {0})`, yet `f 1 = 1 ≠ 0`. -/
theorem exists_monomialOfDegree_one_tensorMul_eq_zero_on_axes_ne_zero :
    ∃ f : ℝ → ℂ, IsMonomialOfDegree 1 f ∧ IsContinuousGroupPolynomial f ∧ IsGroupPolynomial f ∧
      (∀ p ∈ (({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) ∪ ((Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ)),
        tensorMul f p = 0) ∧ f 1 ≠ 0 := by
  let f : ℝ → ℂ := fun x ↦ (x : ℂ)
  have hf_gp : IsGroupPolynomial f :=
    isGroupPolynomial_of_addMonoidHomClass Complex.ofRealHom.toAddMonoidHom
  have hf_mon : IsMonomialOfDegree 1 f := by
    rw [isMonomialOfDegree_iff_forall_fwdDiff_iter_eq_factorial_smul]
    refine ⟨le_rfl, fun h0 ↦ ?_, fun x y ↦ by simp [f, fwdDiff_apply]⟩
    have h1 := congr_fun h0 1; simp [f] at h1
  refine ⟨f, hf_mon, ⟨Complex.continuous_ofReal, hf_gp⟩, hf_gp, ?_, by simp [f]⟩
  rintro ⟨x, y⟩ (⟨hx, -⟩ | ⟨-, hy⟩)
  · rcases hx with rfl; simp [f]
  · rcases hy with rfl; simp [f]

/-- Sharp slice characterization on `{c} × α`: for `f : α → K` into a type with zero and no zero
divisors, `tensorMul f` vanishes on `{c} ×ˢ Set.univ` if and only if `f c = 0` or `f` vanishes
identically on `α`. -/
theorem forall_mem_singleton_prod_univ_tensorMul_eq_zero_iff {α K : Type*}
    [MulZeroClass K] [NoZeroDivisors K] (f : α → K) (c : α) :
    (∀ p ∈ ({c} : Set α) ×ˢ (Set.univ : Set α), tensorMul f p = 0) ↔
      f c = 0 ∨ ∀ x : α, f x = 0 := by
  refine ⟨fun h ↦ or_iff_not_imp_left.mpr fun hfc x ↦
    (mul_eq_zero.mp (h (c, x) ⟨mem_singleton c, mem_univ x⟩)).resolve_left hfc, ?_⟩
  rintro (hfc | hall) ⟨x, y⟩ ⟨hx, -⟩
  · rcases hx with rfl; simp [hfc]
  · simp [hall x]

/-- Symmetric sharp slice characterization on `α × {c}`: `tensorMul f` vanishes on
`Set.univ ×ˢ {c}` if and only if `f c = 0` or `f` vanishes identically on `α`. -/
theorem forall_mem_univ_prod_singleton_tensorMul_eq_zero_iff {α K : Type*}
    [MulZeroClass K] [NoZeroDivisors K] (f : α → K) (c : α) :
    (∀ p ∈ (Set.univ : Set α) ×ˢ ({c} : Set α), tensorMul f p = 0) ↔
      f c = 0 ∨ ∀ x : α, f x = 0 := by
  refine ⟨fun h ↦ or_iff_not_imp_left.mpr fun hfc x ↦
    (mul_eq_zero.mp (h (x, c) ⟨mem_univ x, mem_singleton c⟩)).resolve_right hfc, ?_⟩
  rintro (hfc | hall) ⟨x, y⟩ ⟨-, hy⟩
  · rcases hy with rfl; simp [hfc]
  · simp [hall x]

/-- When `f c ≠ 0`, vanishing of `tensorMul f` on `{c} ×ˢ Set.univ` or `Set.univ ×ˢ {c}` forces `f`
to vanish identically (producing a contradiction at `c`). -/
theorem eq_zero_of_tensorMul_eq_zero_on_singleton_prod_univ_of_ne_zero {α K : Type*}
    [MulZeroClass K] [NoZeroDivisors K] {f : α → K} {c : α} (hfc : f c ≠ 0)
    (h : (∀ p ∈ ({c} : Set α) ×ˢ (Set.univ : Set α), tensorMul f p = 0) ∨
      (∀ p ∈ (Set.univ : Set α) ×ˢ ({c} : Set α), tensorMul f p = 0)) : ∀ x : α, f x = 0 :=
  h.elim
    (fun h1 ↦ ((forall_mem_singleton_prod_univ_tensorMul_eq_zero_iff f c).mp h1).resolve_left hfc)
    fun h2 ↦ ((forall_mem_univ_prod_singleton_tensorMul_eq_zero_iff f c).mp h2).resolve_left hfc

/-- Sharp meagre / measure-zero planar zero-test repair on `Set.diagonal α`: for `f : α → K` into a
type with zero and no zero divisors, `tensorMul f` vanishes on `Set.diagonal α` if and only if `f`
vanishes everywhere on `α`. -/
theorem forall_mem_diagonal_tensorMul_eq_zero_iff {α K : Type*}
    [MulZeroClass K] [NoZeroDivisors K] (f : α → K) :
    (∀ p ∈ Set.diagonal α, tensorMul f p = 0) ↔ ∀ x : α, f x = 0 := by
  refine ⟨fun h x ↦ ?_, fun h ⟨x, _⟩ _ ↦ by simp [h x]⟩
  rcases mul_eq_zero.mp (h (x, x) (mem_diagonal x)) with hx | hx <;> exact hx


end CoordinateAxesAndDiagonal

/-! ### 6. Intended-domain pure-small / mixed-large non-vacuity witnesses -/

section IntendedDomainWitnesses

/-- Explicit separation of mixed measure-category largeness from pure measure and Baire category
largeness on `ℝ × ℝ`: there exists a Borel plane set `D` that is simultaneously meagre in `ℝ × ℝ`
and of planar Lebesgue measure zero (so neither positive-measure nor non-meagre plane theorems
apply to `D` or any subset of `D`), yet satisfies both `D ∉ realMeagreNull` and
`D ∉ realNullMeagre`. -/
theorem exists_measurableSet_meagre_volume_zero_notMem_mendez :
    ∃ D : Set (ℝ × ℝ), MeasurableSet D ∧ IsMeagre D ∧ volume D = 0 ∧
      D ∉ SigmaIdeal.realMeagreNull ∧ D ∉ SigmaIdeal.realNullMeagre := by
  obtain ⟨C, H, hCm, -, -, hunion, hCpure, hHmixed⟩ :=
    SigmaIdeal.exists_disjoint_borel_pure_and_mendez_univ
  refine ⟨C, hCm, SigmaIdeal.mem_realMeagreMeagre_iff.mp hCpure.1,
    SigmaIdeal.mem_realNullNull_iff.mp hCpure.2, fun hCMN ↦ ?_, fun hCNM ↦ ?_⟩
  · exact SigmaIdeal.isProper_realMeagreNull
      (hunion ▸ SigmaIdeal.realMeagreNull.union_mem hCMN hHmixed.1)
  · exact SigmaIdeal.isProper_realNullMeagre
      (hunion ▸ SigmaIdeal.realNullMeagre.union_mem hCNM hHmixed.2)

/-- Smooth intended-domain joint non-vacuity witness `(f, D)` for the mixed conditional inequality:
`f(x) = x ^ 2` (`IsMonomialOfDegree 2 f`, `Even 2`) paired with a meagre, planar-null Borel set `D`
outside both `realMeagreNull` and `realNullMeagre` satisfies all hypotheses simultaneously while
escaping both pure measure and pure category hypotheses. -/
theorem exists_monomialOfDegree_two_and_meagre_null_notMem_mendez :
    ∃ (f : ℝ → ℝ) (D : Set (ℝ × ℝ)),
      IsMonomialOfDegree 2 f ∧ Continuous f ∧ MeasurableSet D ∧ IsMeagre D ∧ volume D = 0 ∧
        D ∉ SigmaIdeal.realMeagreNull ∧ D ∉ SigmaIdeal.realNullMeagre ∧
        ∀ p ∈ D, 0 ≤ tensorMul f p := by
  obtain ⟨D, hDm, hDmeagre, hDnull, hDMN, hDNM⟩ :=
    exists_measurableSet_meagre_volume_zero_notMem_mendez
  have hf_mon : IsMonomialOfDegree 2 (fun x : ℝ ↦ x ^ 2) := by
    rw [isMonomialOfDegree_iff_forall_fwdDiff_iter_eq_factorial_smul]
    refine ⟨by decide, fun h0 ↦ by have h1 := congr_fun h0 1; norm_num at h1, fun x y ↦ ?_⟩
    simp only [iterate_succ_apply', iterate_zero_apply, fwdDiff_apply,
      Nat.factorial_two, two_nsmul]
    ring
  exact ⟨fun x : ℝ ↦ x ^ 2, D, hf_mon, continuous_pow 2, hDm, hDmeagre, hDnull, hDMN, hDNM,
    fun p _ ↦ mul_nonneg (sq_nonneg p.1) (sq_nonneg p.2)⟩

/-- Full-generality intended-domain joint non-vacuity witness `(f, D)`: there exist a genuinely
discontinuous nonzero generalized monomial `f : ℝ → ℝ` of even degree `2` and a meagre, planar-null
Borel set `D ⊆ ℝ × ℝ` outside both `realMeagreNull` and `realNullMeagre` such that
`0 ≤ tensorMul f p` holds on `D`. -/
theorem exists_discontinuous_monomial_two_and_meagre_null_notMem_mendez :
    ∃ (f : ℝ → ℝ) (D : Set (ℝ × ℝ)),
      IsMonomialOfDegree 2 f ∧ ¬ Continuous f ∧ MeasurableSet D ∧ IsMeagre D ∧ volume D = 0 ∧
        D ∉ SigmaIdeal.realMeagreNull ∧ D ∉ SigmaIdeal.realNullMeagre ∧
        ∀ p ∈ D, 0 ≤ tensorMul f p := by
  obtain ⟨f, hf_mon, hf_nonneg, hf_nc⟩ := exists_not_continuous_monomialOfDegree_two_real
  obtain ⟨D, hDm, hDmeagre, hDnull, hDMN, hDNM⟩ :=
    exists_measurableSet_meagre_volume_zero_notMem_mendez
  exact ⟨f, D, hf_mon, hf_nc, hDm, hDmeagre, hDnull, hDMN, hDNM,
    fun p _ ↦ mul_nonneg (hf_nonneg p.1) (hf_nonneg p.2)⟩


end IntendedDomainWitnesses

end Papers.arxiv_2603_25609
