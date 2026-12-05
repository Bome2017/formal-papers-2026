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

public import PaperLib.Algebra.Group.DjokovicPolynomial
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.MeasureTheory.Group.MultiTranslate
import PaperLib.Topology.Baire.Pettis
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Generalized Monomials, Progression Neighborhoods, and Measure-Category Rigidity

This module establishes the algebraic, measure-theoretic, and Baire-category foundations for
generalized monomials and generalized polynomials in Marek Balcerzak and Michał Popławski,
*Extending theorems of Boros and Menzer* (`arXiv:2603.25609v1`):

1. **Generalized monomial and polynomial characterizations (Section 1)**:
   Characterization of degree-`0` homogeneous monomials as constant maps, the iterated
   forward-difference characterization `Δ_[y]^[m] f x = m! • f y` of homogeneous monomials and
   nonzero degree-`m` monomials into `ℚ`-modules, rational scalar homogeneity (`ℚ`, `(r : ℝ) • x`,
   and `(r : ℝ) * x`), equivalence of `IsGroupPolynomial` with bounded-degree
   generalized polynomial decompositions and iterated difference vanishing, and the abstract
   progression-neighborhood vanishing engine on topological real vector spaces.
2. **Multi-translate measure continuity and positive-measure zero-set rigidity (Section 3)**:
   Continuity at `0` of the Lebesgue measure (both `volume` and `volume.real`) of finite arithmetic
   progression intersections `A ∩ ⋂ k ∈ Icc 1 n, (A + k * h)` for bounded positive-measure sets
   `A ⊆ ℝ`, existence of a neighborhood of zero witnessing progressions inside `A`, and vanishing
   everywhere of any group polynomial vanishing on a set of positive Haar / Lebesgue measure (both
   on general finite-dimensional real normed spaces and on `f : ℝ → ℂ`).
3. **Rational-cone largeness and closed-range rigidity of generalized monomials (Section 4)**:
   Conullity and comeagreness of subsets `P ⊆ ℝ` closed under rational multiplication that contain a
   Borel non-null or non-meagre subset, convergence `f (y₀ + (n + 1)⁻¹ * x) → f y₀` for arbitrary
   (possibly discontinuous) real homogeneous monomials, and closed-set membership `f x ∈ H`
   whenever `{x : ℝ | f x ∉ H}` is Lebesgue null or meagre.

## Main declarations

- `isHomogeneousMonomial_zero_iff`,
  `isHomogeneousMonomial_iff_forall_fwdDiff_iter_eq_factorial_smul`,
  `isMonomialOfDegree_iff_forall_fwdDiff_iter_eq_factorial_smul`: characterizations
  of generalized monomials via constant maps and `Δ_[y]^[m] f x = m! • f y`.
- `isHomogeneousMonomial_map_rat_smul`,
  `isHomogeneousMonomial_map_ratCast_smul`,
  `isHomogeneousMonomial_map_ratCast_mul`,
  `isMonomialOfDegree_map_rat_smul`,
  `isMonomialOfDegree_map_ratCast_smul`,
  `isMonomialOfDegree_map_ratCast_mul`: rational homogeneity of generalized
  monomials.
- `isGroupPolynomial_iff_exists_isGeneralizedPolynomialOfDegLe`,
  `isGroupPolynomial_iff_exists_forall_fwdDiff_iter_eq_zero`,
  `eq_zero_of_isGroupPolynomial_of_nhds_zero_progression`: generalized polynomial
  characterizations and progression-neighborhood vanishing engine.
- `tendsto_volume_inter_iInter_add_mul_nhds_zero`,
  `tendsto_volume_inter_iInter_add_mul_nhds_zero_of_measurableSet`,
  `tendsto_volume_real_inter_iInter_add_mul_nhds_zero`,
  `tendsto_volume_real_inter_iInter_add_mul_nhds_zero_of_measurableSet`,
  `exists_mem_nhds_zero_forall_exists_mem_add_mul`,
  `exists_mem_nhds_zero_forall_exists_mem_add_mul_of_measurableSet`: continuity of
  progression-intersection measure and progression neighborhoods around `0`.
- `eq_zero_of_nullMeasurableSet_volume_pos`,
  `eq_zero_of_measurableSet_volume_pos`,
  `eq_zero_real_complex_of_nullMeasurableSet_volume_pos`,
  `eq_zero_real_complex_of_measurableSet_volume_pos`: positive-measure vanishing
  rigidity for generalized polynomials on finite-dimensional real normed spaces and on `ℝ → ℂ`.
- `volume_compl_eq_zero_of_rat_mul_mem`, `isMeagre_compl_of_rat_mul_mem`: rational
  scaling upgrades Borel positive-measure or non-meagre subsets to conull or comeagre supersets.
- `isHomogeneousMonomial_tendsto_apply_add_inv_succ_mul`,
  `mem_isClosed_of_volume_setOf_notMem_eq_zero`,
  `mem_isClosed_of_isMeagre_setOf_notMem`,
  `isMonomialOfDegree_mem_isClosed_of_volume_setOf_notMem_eq_zero`,
  `isMonomialOfDegree_mem_isClosed_of_isMeagre_setOf_notMem`: rational-ray limits
  and closed-set range rigidity for generalized monomials on `ℝ`.

## Source correspondence

- `New_Boros_Menzer_20.03__1_.tex` (`arXiv:2603.25609v1`):
  - Section 1, lines 86–95 (degree-zero monomials and rational homogeneity):
    `isHomogeneousMonomial_zero_iff`,
    `isHomogeneousMonomial_map_rat_smul`,
    `isHomogeneousMonomial_map_ratCast_smul`,
    `isHomogeneousMonomial_map_ratCast_mul`,
    `isMonomialOfDegree_map_rat_smul`,
    `isMonomialOfDegree_map_ratCast_smul`,
    `isMonomialOfDegree_map_ratCast_mul`.
  - Equation `\label{EE1}` (lines 101–107):
    `isHomogeneousMonomial_iff_forall_fwdDiff_iter_eq_factorial_smul`,
    `isMonomialOfDegree_iff_forall_fwdDiff_iter_eq_factorial_smul`.
  - Equations `\label{EE2}` and `\label{EE3}` (lines 109–121):
    `isGroupPolynomial_iff_exists_isGeneralizedPolynomialOfDegLe`,
    `isGroupPolynomial_iff_exists_forall_fwdDiff_iter_eq_zero`.
  - Fact 3.2 (`\label{fa}`, lines 209–234):
    `tendsto_volume_inter_iInter_add_mul_nhds_zero`,
    `tendsto_volume_inter_iInter_add_mul_nhds_zero_of_measurableSet`,
    `tendsto_volume_real_inter_iInter_add_mul_nhds_zero`,
    `tendsto_volume_real_inter_iInter_add_mul_nhds_zero_of_measurableSet`.
  - Corollary 3.3 (`\label{cor}`, lines 236–245):
    `exists_mem_nhds_zero_forall_exists_mem_add_mul`,
    `exists_mem_nhds_zero_forall_exists_mem_add_mul_of_measurableSet`.
  - Theorem 3.1(i) (`\label{TT1}`, lines 196–199, 252–259):
    `eq_zero_of_isGroupPolynomial_of_nhds_zero_progression`,
    `eq_zero_of_nullMeasurableSet_volume_pos`,
    `eq_zero_of_measurableSet_volume_pos`,
    `eq_zero_real_complex_of_nullMeasurableSet_volume_pos`,
    `eq_zero_real_complex_of_measurableSet_volume_pos`.
  - Lemma 4.1 (`\label{LL1}`, lines 298–305):
    `volume_compl_eq_zero_of_rat_mul_mem`, `isMeagre_compl_of_rat_mul_mem`.
  - Lemma 4.2 (`\label{LL2}`, lines 307–310):
    `isHomogeneousMonomial_tendsto_apply_add_inv_succ_mul`,
    `mem_isClosed_of_volume_setOf_notMem_eq_zero`,
    `mem_isClosed_of_isMeagre_setOf_notMem`,
    `isMonomialOfDegree_mem_isClosed_of_volume_setOf_notMem_eq_zero`,
    `isMonomialOfDegree_mem_isClosed_of_isMeagre_setOf_notMem`.
-/

public section

namespace Papers.arxiv_2603_25609

open Filter Function GroupPolynomial PaperLib.GroupPolynomial MeasureTheory
open scoped ENNReal NNReal Pointwise Topology fwdDiff

/-! ### 1. Generalized monomials, generalized polynomials, and progression vanishing -/

section AlgebraicCharacterizations

/-- A map between additive commutative groups is a homogeneous monomial of degree `0` if and only if
it is constant. -/
theorem isHomogeneousMonomial_zero_iff {V B : Type*} [AddCommGroup V] [AddCommGroup B]
    {f : V → B} :
    IsHomogeneousMonomial 0 f ↔ ∃ c : B, ∀ x, f x = c := by
  rw [isHomogeneousMonomial_iff]
  constructor
  · rintro ⟨a, _, rfl⟩
    refine ⟨a 0, fun x ↦ ?_⟩
    rw [MultilinearMap.evalDiag_apply]
    exact congr_arg a (Subsingleton.elim _ _)
  · rintro ⟨c, hf⟩
    let a : MultilinearMap (RingHom.id ℤ) (fun _ : Fin 0 ↦ V) B :=
      { toFun := fun _ ↦ c
        map_update_add' := fun _ i _ _ ↦ i.elim0
        map_update_smul' := fun _ i _ _ ↦ i.elim0 }
    refine ⟨a, MultilinearMap.isSymmetric_iff.mpr fun _ _ ↦ rfl, ?_⟩
    ext x
    rw [hf x, MultilinearMap.evalDiag_apply]
    rfl

private lemma fwdDiff_iter_eq_factorial_smul_of_isHomogeneousMonomial {V B : Type*}
    [AddCommGroup V] [AddCommGroup B] {m : ℕ} {f : V → B} (hf : IsHomogeneousMonomial m f)
    (x y : V) :
    Δ_[y]^[m] f x = m.factorial • f y := by
  obtain ⟨a, ha, rfl⟩ := isHomogeneousMonomial_iff.mp hf
  have hrep : List.replicate m y = List.ofFn (fun _ : Fin m ↦ y) := (List.ofFn_const m y).symm
  rw [← TauCeti.fwdDiffList_replicate, hrep, ha.fwdDiffList_ofFn_evalDiag,
    MultilinearMap.evalDiag_apply]

/-- A map `f : V → B` from an additive commutative group into a `ℚ`-module is a homogeneous monomial
of degree `m` if and only if `Δ_[y]^[m] f x = m! • f y` for all `x, y : V`. -/
theorem isHomogeneousMonomial_iff_forall_fwdDiff_iter_eq_factorial_smul {V B : Type*}
    [AddCommGroup V] [AddCommGroup B] [Module ℚ B] {m : ℕ} {f : V → B} :
    IsHomogeneousMonomial m f ↔ ∀ x y : V, Δ_[y]^[m] f x = m.factorial • f y := by
  refine ⟨fun hf x y ↦ fwdDiff_iter_eq_factorial_smul_of_isHomogeneousMonomial hf x y, fun h ↦ ?_⟩
  cases m with
  | zero =>
    refine isHomogeneousMonomial_zero_iff.mpr ⟨f 0, fun x ↦ ?_⟩
    simpa using h x 0
  | succ d =>
    have hvan : ∀ x y : V, Δ_[y]^[d + 2] f x = 0 := by
      intro x y
      have hconst : Δ_[y]^[d + 1] f = fun _ : V ↦ (d + 1).factorial • f y :=
        funext fun z ↦ h z y
      rw [Nat.add_succ, iterate_succ_apply', hconst, fwdDiff_const]
    have hpoly : IsGeneralizedPolynomialOfDegLe (d + 1) f :=
      isGeneralizedPolynomialOfDegLe_iff_forall_fwdDiff_iter_eq_zero.mpr hvan
    obtain ⟨a₀, a, ha, hfeq⟩ := isGeneralizedPolynomialOfDegLe_iff.mp hpoly
    have hfun : f = (fun _ : V ↦ a₀) + ∑ j : Fin (d + 1), (a j).evalDiag := by ext z; simp [hfeq z]
    have htop_eq : ∀ y : V, f y = (a (Fin.last d)).evalDiag y := by
      intro y
      have h0 := h 0 y
      nth_rw 1 [hfun] at h0
      rw [fwdDiff_iter_add, Pi.add_apply, fwdDiff_iter_const_succ, Pi.zero_apply, zero_add,
        fwdDiff_iter_finsetSum, Finset.sum_apply, Finset.sum_eq_single (Fin.last d)] at h0
      · have hlast : IsHomogeneousMonomial (d + 1) (a (Fin.last d)).evalDiag :=
          isHomogeneousMonomial_iff.mpr ⟨a (Fin.last d), ha (Fin.last d), rfl⟩
        rw [fwdDiff_iter_eq_factorial_smul_of_isHomogeneousMonomial hlast 0 y] at h0
        have hfac : ((d + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hrat : ((d + 1).factorial : ℚ) • (a (Fin.last d)).evalDiag y =
            ((d + 1).factorial : ℚ) • f y := by simpa [← Nat.cast_smul_eq_nsmul ℚ] using h0
        have hfy : (a (Fin.last d)).evalDiag y = f y := by
          simpa [inv_smul_smul₀ hfac] using congr_arg (((d + 1).factorial : ℚ)⁻¹ • ·) hrat
        exact hfy.symm
      · intro j _ hjne
        have hjlt : j.1 < d := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) fun heq ↦ hjne (Fin.ext heq)
        exact ((a j).isGroupPolynomialOfDegLe_evalDiag.mono (by omega)).fwdDiff_iter_apply_eq_zero
          0 y
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    exact isHomogeneousMonomial_iff.mpr ⟨a (Fin.last d), ha (Fin.last d), funext htop_eq⟩

/-- A map `f : V → B` from an additive commutative group into a `ℚ`-module is a nonzero monomial
function of positive degree `m` if and only if `1 ≤ m`, `f ≠ 0`, and `Δ_[y]^[m] f x = m! • f y` for
all `x, y : V`. -/
theorem isMonomialOfDegree_iff_forall_fwdDiff_iter_eq_factorial_smul {V B : Type*}
    [AddCommGroup V] [AddCommGroup B] [Module ℚ B] {m : ℕ} {f : V → B} :
    IsMonomialOfDegree m f ↔ 1 ≤ m ∧ f ≠ 0 ∧ ∀ x y : V, Δ_[y]^[m] f x = m.factorial • f y := by
  rw [isMonomialOfDegree_iff, isHomogeneousMonomial_iff_forall_fwdDiff_iter_eq_factorial_smul]

/-- Every homogeneous monomial `f : V → B` of degree `m` between `ℚ`-vector spaces satisfies
`f (r • x) = r ^ m • f x` for all `r : ℚ` and `x : V`. -/
theorem isHomogeneousMonomial_map_rat_smul {V B : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup B] [Module ℚ B] {m : ℕ} {f : V → B} (hf : IsHomogeneousMonomial m f)
    (r : ℚ) (x : V) :
    f (r • x) = r ^ m • f x := by
  obtain ⟨a, _, rfl⟩ := isHomogeneousMonomial_iff.mp hf
  exact a.evalDiag_rat_smul r x

/-- Every homogeneous monomial `f : V → B` of degree `m` between `ℝ`-vector spaces satisfies
`f ((r : ℝ) • x) = (r : ℝ) ^ m • f x` for all `r : ℚ` and `x : V`. -/
theorem isHomogeneousMonomial_map_ratCast_smul {V B : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup B] [Module ℝ B] {m : ℕ} {f : V → B} (hf : IsHomogeneousMonomial m f)
    (r : ℚ) (x : V) :
    f ((r : ℝ) • x) = (r : ℝ) ^ m • f x := by
  let _ : Module ℚ V := Module.compHom V (Rat.castHom ℝ)
  let _ : Module ℚ B := Module.compHom B (Rat.castHom ℝ)
  have h := isHomogeneousMonomial_map_rat_smul hf r x
  change f ((r : ℝ) • x) = ((r ^ m : ℚ) : ℝ) • f x at h
  rwa [Rat.cast_pow] at h

/-- Every homogeneous monomial `f : ℝ → ℝ` of degree `m` satisfies
`f ((r : ℝ) * x) = (r : ℝ) ^ m * f x` for all `r : ℚ` and `x : ℝ`. -/
theorem isHomogeneousMonomial_map_ratCast_mul {m : ℕ} {f : ℝ → ℝ}
    (hf : IsHomogeneousMonomial m f) (r : ℚ) (x : ℝ) :
    f ((r : ℝ) * x) = (r : ℝ) ^ m * f x := by
  simpa [smul_eq_mul] using isHomogeneousMonomial_map_ratCast_smul hf r x

/-- Every monomial function `f : V → B` of degree `m` between `ℚ`-vector spaces satisfies
`f (r • x) = r ^ m • f x` for all `r : ℚ` and `x : V`. -/
theorem isMonomialOfDegree_map_rat_smul {V B : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup B] [Module ℚ B] {m : ℕ} {f : V → B} (hf : IsMonomialOfDegree m f)
    (r : ℚ) (x : V) :
    f (r • x) = r ^ m • f x :=
  isHomogeneousMonomial_map_rat_smul hf.isHomogeneousMonomial r x

/-- Every monomial function `f : V → B` of degree `m` between `ℝ`-vector spaces satisfies
`f ((r : ℝ) • x) = (r : ℝ) ^ m • f x` for all `r : ℚ` and `x : V`. -/
theorem isMonomialOfDegree_map_ratCast_smul {V B : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup B] [Module ℝ B] {m : ℕ} {f : V → B} (hf : IsMonomialOfDegree m f)
    (r : ℚ) (x : V) :
    f ((r : ℝ) • x) = (r : ℝ) ^ m • f x :=
  isHomogeneousMonomial_map_ratCast_smul hf.isHomogeneousMonomial r x

/-- Every monomial function `f : ℝ → ℝ` of degree `m` satisfies
`f ((r : ℝ) * x) = (r : ℝ) ^ m * f x` for all `r : ℚ` and `x : ℝ`. -/
theorem isMonomialOfDegree_map_ratCast_mul {m : ℕ} {f : ℝ → ℝ}
    (hf : IsMonomialOfDegree m f) (r : ℚ) (x : ℝ) :
    f ((r : ℝ) * x) = (r : ℝ) ^ m * f x :=
  isHomogeneousMonomial_map_ratCast_mul hf.isHomogeneousMonomial r x

/-- Between an additive commutative group `V` and a `ℚ`-module `B`, `f : V → B` is a group
polynomial if and only if it admits a generalized polynomial decomposition of degree at most `p` for
some `p : ℕ`. -/
theorem isGroupPolynomial_iff_exists_isGeneralizedPolynomialOfDegLe {V B : Type*}
    [AddCommGroup V] [AddCommGroup B] [Module ℚ B] {f : V → B} :
    IsGroupPolynomial f ↔ ∃ p : ℕ, IsGeneralizedPolynomialOfDegLe p f := by
  rw [isGroupPolynomial_iff]
  exact exists_congr fun _ ↦ isGeneralizedPolynomialOfDegLe_iff_isGroupPolynomialOfDegLe.symm

/-- Between an additive commutative group `V` and a `ℚ`-module `B`, `f : V → B` is a group
polynomial if and only if there exists `p : ℕ` such that `Δ_[y]^[p + 1] f x = 0` for all
`x, y : V`. -/
theorem isGroupPolynomial_iff_exists_forall_fwdDiff_iter_eq_zero {V B : Type*}
    [AddCommGroup V] [AddCommGroup B] [Module ℚ B] {f : V → B} :
    IsGroupPolynomial f ↔ ∃ p : ℕ, ∀ x y : V, Δ_[y]^[p + 1] f x = 0 := by
  rw [isGroupPolynomial_iff]
  exact exists_congr fun _ ↦ isGroupPolynomialOfDegLe_iff_forall_fwdDiff_iter_eq_zero

end AlgebraicCharacterizations

section ProgressionVanishingEngine

private lemma eq_zero_of_isHomogeneousMonomial_of_nhds_zero {E B : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    [AddCommGroup B] [Module ℚ B] {m : ℕ} {g : E → B} (hg : IsHomogeneousMonomial m g)
    {V : Set E} (hV : V ∈ 𝓝 (0 : E)) (hV0 : ∀ h ∈ V, g h = 0) (u : E) :
    g u = 0 := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hsc : Tendsto (fun n : ℕ ↦ ((((n : ℚ) + 1)⁻¹ : ℚ) : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    hinv.congr fun n ↦ by simp
  have hlim : Tendsto (fun n : ℕ ↦ ((((n : ℚ) + 1)⁻¹ : ℚ) : ℝ) • u) atTop (𝓝 (0 : E)) := by
    simpa only [zero_smul] using hsc.smul_const u
  obtain ⟨n, hn⟩ := (hlim.eventually hV).exists
  let r : ℚ := ((n : ℚ) + 1)⁻¹
  have hr0 : r ≠ 0 := inv_ne_zero (by positivity)
  have hpow0 : r ^ m ≠ 0 := pow_ne_zero m hr0
  let _ : Module ℚ E := Module.compHom E (Rat.castHom ℝ)
  have hscaled : r ^ m • g u = 0 := by
    rw [← isHomogeneousMonomial_map_rat_smul hg r u]
    exact hV0 ((r : ℝ) • u) hn
  simpa [inv_smul_smul₀ hpow0] using congr_arg ((r ^ m)⁻¹ • ·) hscaled

/-- If `f : E → B` is a group polynomial from a topological real vector space `E` (with continuous
scalar multiplication) into a `ℚ`-module `B` that vanishes on a nonempty subset `A ⊆ E`, and for
every `n ≥ 1` there is a neighborhood `V` of `0` in `E` whose elements step `(n + 1)`-term
progressions `x, x + h, …, x + n • h` inside `A`, then `f` vanishes identically on `E`. -/
theorem eq_zero_of_isGroupPolynomial_of_nhds_zero_progression {E B : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    [AddCommGroup B] [Module ℚ B] {f : E → B} (hf : IsGroupPolynomial f) {A : Set E}
    (hAne : A.Nonempty) (hA0 : ∀ x ∈ A, f x = 0)
    (hprog : ∀ n : ℕ, 1 ≤ n →
      ∃ V ∈ 𝓝 (0 : E), ∀ h ∈ V, ∃ x ∈ A, ∀ k : ℕ, k ≤ n → x + k • h ∈ A) :
    ∀ x : E, f x = 0 := by
  suffices hdeg : ∀ (p : ℕ) (g : E → B),
      IsGeneralizedPolynomialOfDegLe p g → (∀ x ∈ A, g x = 0) → ∀ x : E, g x = 0 by
    obtain ⟨p, hp⟩ := isGroupPolynomial_iff_exists_isGeneralizedPolynomialOfDegLe.mp hf
    exact hdeg p f hp hA0
  intro p
  induction p with
  | zero =>
    intro g hg hgA x
    obtain ⟨a₀, ha₀⟩ := isGeneralizedPolynomialOfDegLe_zero_iff.mp hg
    obtain ⟨x₀, hx₀⟩ := hAne
    rw [ha₀ x, ← ha₀ x₀, hgA x₀ hx₀]
  | succ d ih =>
    intro g hg hgA
    obtain ⟨a₀, a, ha, hgeq⟩ := isGeneralizedPolynomialOfDegLe_iff.mp hg
    let g_top : E → B := (a (Fin.last d)).evalDiag
    have htop_mon : IsHomogeneousMonomial (d + 1) g_top :=
      isHomogeneousMonomial_iff.mpr ⟨a (Fin.last d), ha (Fin.last d), rfl⟩
    have hg_sub : IsGeneralizedPolynomialOfDegLe d (g - g_top) := by
      refine isGeneralizedPolynomialOfDegLe_iff.mpr
        ⟨a₀, fun j ↦ a j.castSucc, fun j ↦ ha j.castSucc, fun z ↦ ?_⟩
      have hz := hgeq z; rw [Fin.sum_univ_castSucc] at hz; simp only [Pi.sub_apply, hz, g_top]; abel
    obtain ⟨V, hV, hVprog⟩ := hprog (d + 1) (Nat.succ_pos d)
    have htop_V : ∀ h ∈ V, g_top h = 0 := by
      intro h hhV
      obtain ⟨x, _, hxk⟩ := hVprog h hhV
      have hdiff_g : Δ_[h]^[d + 1] g x = 0 := by
        rw [fwdDiff_iter_eq_sum_shift]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [hgA (x + k • h) (hxk k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))), smul_zero]
      have hdecomp : g = (g - g_top) + g_top := by ext z; simp
      have hsub_zero : Δ_[h]^[d + 1] (g - g_top) x = 0 :=
        hg_sub.isGroupPolynomialOfDegLe.fwdDiff_iter_apply_eq_zero x h
      have htop_diff : Δ_[h]^[d + 1] g_top x = (d + 1).factorial • g_top h :=
        isHomogeneousMonomial_iff_forall_fwdDiff_iter_eq_factorial_smul.mp htop_mon x h
      rw [hdecomp, fwdDiff_iter_add, Pi.add_apply, hsub_zero, zero_add, htop_diff] at hdiff_g
      have hfac : ((d + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hrat : ((d + 1).factorial : ℚ) • g_top h = 0 := by
        simpa [← Nat.cast_smul_eq_nsmul ℚ] using hdiff_g
      simpa [inv_smul_smul₀ hfac] using congr_arg (((d + 1).factorial : ℚ)⁻¹ • ·) hrat
    have htop_zero : g_top = 0 :=
      funext fun u ↦ eq_zero_of_isHomogeneousMonomial_of_nhds_zero htop_mon hV htop_V u
    exact ih g (by simpa [htop_zero] using hg_sub) hgA

end ProgressionVanishingEngine


/-! ### 2. Multi-translate measure continuity and positive-measure zero-set rigidity -/

section ProgressionMeasureContinuity

private lemma image_add_right_eq_vadd (A : Set ℝ) (c : ℝ) :
    (· + c) '' A = c +ᵥ A := by
  ext y
  simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by linarith⟩⟩

private lemma image_add_right_eq_preimage (A : Set ℝ) (c : ℝ) :
    (· + c) '' A = (· + -c) ⁻¹' A := by
  ext y
  simp

private lemma nullMeasurableSet_inter_iInter_add_mul {A : Set ℝ}
    (hAm : NullMeasurableSet A volume) (n : ℕ) (h : ℝ) :
    NullMeasurableSet (A ∩ ⋂ k ∈ Finset.Icc 1 n, (· + (k : ℝ) * h) '' A) volume := by
  refine hAm.inter (NullMeasurableSet.biInter (Finset.Icc 1 n).countable_toSet fun k _ ↦ ?_)
  rw [image_add_right_eq_preimage]
  exact hAm.preimage (measurePreserving_add_right volume (-((k : ℝ) * h))).quasiMeasurePreserving

/-- For any bounded Lebesgue null-measurable set `A ⊆ ℝ` of positive measure and any positive
integer `n`, the Lebesgue measure `volume (A ∩ ⋂ k ∈ Finset.Icc 1 n, (· + k * h) '' A)` converges
to `volume A` as `h → 0`. -/
theorem tendsto_volume_inter_iInter_add_mul_nhds_zero {A : Set ℝ} (hAb : Bornology.IsBounded A)
    (hAm : NullMeasurableSet A volume) (hApos : 0 < volume A) {n : ℕ} (hn : 0 < n) :
    Filter.Tendsto
      (fun h : ℝ ↦ volume (A ∩ ⋂ k ∈ Finset.Icc 1 n, (· + (k : ℝ) * h) '' A))
      (𝓝 0) (𝓝 (volume A)) := by
  have hAfin : volume A ≠ ∞ := hAb.measure_lt_top.ne
  let B : ℝ → Set ℝ := fun h ↦ A ∩ ⋂ k ∈ Finset.Icc 1 n, (· + (k : ℝ) * h) '' A
  have hsdiff : Tendsto (fun h : ℝ ↦ volume (A \ B h)) (𝓝 0) (𝓝 0) := by
    refine ENNReal.nhds_zero_basis.tendsto_right_iff.mpr fun ε hε ↦ ?_
    by_cases hεtop : ε = ∞
    · subst hεtop
      exact Eventually.of_forall fun _ ↦ (measure_mono Set.sdiff_subset).trans_lt hAfin.lt_top
    have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hn_top : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
    set η : ℝ≥0∞ := (ε / 2) / (2 * (n : ℝ≥0∞))
    have h2n_ne : 2 * (n : ℝ≥0∞) ≠ 0 := mul_ne_zero two_ne_zero hn_ne
    have h2n_top : 2 * (n : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top (by simp) hn_top
    have hε2_ne : ε / 2 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε.ne', by simp⟩
    have hε2_top : ε / 2 ≠ ∞ := ENNReal.div_ne_top hεtop two_ne_zero
    have hη0 : η ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε2_ne, h2n_top⟩
    have hηtop : η ≠ ∞ := ENNReal.div_ne_top hε2_top h2n_ne
    obtain ⟨A₀, hA₀sub, hA₀m, hA₀ae⟩ := hAm.exists_measurable_subset_ae_eq
    have hvolA₀ : volume A₀ = volume A := measure_congr hA₀ae
    have hA₀fin : volume A₀ ≠ ∞ := hvolA₀.trans_ne hAfin
    have hA₀ne : volume A₀ ≠ 0 := hvolA₀.trans_ne hApos.ne'
    obtain ⟨F, hFA₀, hFc, hFlt⟩ := hA₀m.exists_lt_isCompact_of_ne_top hA₀fin
      (ENNReal.sub_lt_self hA₀fin hA₀ne hη0)
    obtain ⟨U, hAU, hUo, hUlt⟩ := A.exists_isOpen_lt_of_lt (volume A + η)
      (ENNReal.lt_add_right hAfin hη0)
    have hFA : F ⊆ A := hFA₀.trans hA₀sub
    have hFU : F ⊆ U := hFA.trans hAU
    obtain ⟨δ₀, hδ₀pos, hthick⟩ := hFc.exists_thickening_subset_open hUo hFU
    have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    set δ : ℝ := δ₀ / n
    have hδpos : 0 < δ := div_pos hδ₀pos hnr_pos
    have hA_lt_F : volume A + η < volume F + 2 * η := by
      by_cases hle : η ≤ volume A₀
      · calc
          volume A + η = (volume A₀ - η + η) + η := by rw [← hvolA₀, tsub_add_cancel_of_le hle]
          _ < (volume F + η) + η :=
            ENNReal.add_lt_add_right hηtop (ENNReal.add_lt_add_right hηtop hFlt)
          _ = volume F + 2 * η := by rw [add_assoc, two_mul]
      · push Not at hle
        calc
          volume A + η < η + η := hvolA₀ ▸ ENNReal.add_lt_add_right hηtop hle
          _ = 2 * η := (two_mul η).symm
          _ ≤ volume F + 2 * η := le_add_self
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδpos] with h hh
    have hh_lt : |h| < δ := by simpa [Real.dist_eq] using hh
    have hterm_le : ∀ k ∈ Finset.Icc 1 n, volume (A \ (· + (k : ℝ) * h) '' A) ≤ 2 * η := by
      intro k hk
      have hinc : (· + (k : ℝ) * h) '' F ⊆ U := by
        rintro _ ⟨x, hxF, rfl⟩
        refine hthick (Metric.mem_thickening_iff.mpr ⟨x, hxF, ?_⟩)
        have hkle : (k : ℝ) ≤ n := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
        rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        calc
          (k : ℝ) * |h| ≤ (n : ℝ) * |h| := mul_le_mul_of_nonneg_right hkle (abs_nonneg h)
          _ < (n : ℝ) * δ := mul_lt_mul_of_pos_left hh_lt hnr_pos
          _ = δ₀ := mul_div_cancel₀ δ₀ hnr_pos.ne'
      have hFk_meas : NullMeasurableSet ((· + (k : ℝ) * h) '' F) volume := by
        rw [image_add_right_eq_preimage]
        exact hFc.isClosed.measurableSet.nullMeasurableSet.preimage
          (measurePreserving_add_right volume _).quasiMeasurePreserving
      have hFk_vol : volume ((· + (k : ℝ) * h) '' F) = volume F := by
        rw [image_add_right_eq_vadd, measure_vadd]
      refine le_of_lt ?_
      calc
        volume (A \ (· + (k : ℝ) * h) '' A)
            ≤ volume (U \ (· + (k : ℝ) * h) '' F) :=
              measure_mono (Set.sdiff_subset_sdiff hAU (Set.image_mono hFA))
        _ = volume U - volume F := by
              rw [measure_sdiff hinc hFk_meas (hFk_vol.trans_ne hFc.measure_lt_top.ne), hFk_vol]
        _ < 2 * η := ENNReal.sub_lt_of_lt_add (hFk_vol ▸ measure_mono hinc)
              (by rw [add_comm]; exact hUlt.trans hA_lt_F)
    have hcov : A \ B h ⊆ ⋃ k ∈ Finset.Icc 1 n, (A \ (· + (k : ℝ) * h) '' A) := by
      rintro x ⟨hxA, hxB⟩
      have hnot : ¬ ∀ k ∈ Finset.Icc 1 n, x ∈ (· + (k : ℝ) * h) '' A := fun hall ↦
        hxB ⟨hxA, Set.mem_iInter₂.mpr hall⟩
      push Not at hnot
      rcases hnot with ⟨k, hk, hxk⟩
      exact Set.mem_biUnion hk ⟨hxA, hxk⟩
    calc
      volume (A \ B h)
          ≤ volume (⋃ k ∈ Finset.Icc 1 n, (A \ (· + (k : ℝ) * h) '' A)) := measure_mono hcov
      _ ≤ ∑ k ∈ Finset.Icc 1 n, volume (A \ (· + (k : ℝ) * h) '' A) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 n, 2 * η := Finset.sum_le_sum hterm_le
      _ = (2 * (n : ℝ≥0∞)) * η := by simp [Nat.card_Icc, ← mul_assoc, mul_comm (n : ℝ≥0∞) 2]
      _ = ε / 2 := ENNReal.mul_div_cancel h2n_ne h2n_top
      _ < ε := ENNReal.half_lt_self hε.ne' hεtop
  have hB_eq : ∀ h : ℝ, volume (B h) = volume A - volume (A \ B h) := by
    intro h
    have hBm : NullMeasurableSet (B h) volume := nullMeasurableSet_inter_iInter_add_mul hAm n h
    have hBle : volume (B h) ≤ volume A := measure_mono Set.inter_subset_left
    have hBfin : volume (B h) ≠ ∞ := (hBle.trans_lt hAfin.lt_top).ne
    rw [measure_sdiff Set.inter_subset_left hBm hBfin, ENNReal.sub_sub_cancel hAfin hBle]
  have hsub_tend : Tendsto (fun h : ℝ ↦ volume A - volume (A \ B h)) (𝓝 0)
      (𝓝 (volume A - 0)) :=
    (ENNReal.continuous_sub_left hAfin).continuousAt.tendsto.comp hsdiff
  simpa only [tsub_zero, ← hB_eq] using hsub_tend

/-- Measurable-set specialization of `tendsto_volume_inter_iInter_add_mul_nhds_zero`:
for any bounded measurable set `A ⊆ ℝ` of positive measure and `0 < n`, the Lebesgue measure of
`A ∩ ⋂ k ∈ Finset.Icc 1 n, (· + k * h) '' A` tends to `volume A` as `h → 0`. -/
theorem tendsto_volume_inter_iInter_add_mul_nhds_zero_of_measurableSet {A : Set ℝ}
    (hAb : Bornology.IsBounded A) (hAm : MeasurableSet A) (hApos : 0 < volume A) {n : ℕ}
    (hn : 0 < n) :
    Filter.Tendsto
      (fun h : ℝ ↦ volume (A ∩ ⋂ k ∈ Finset.Icc 1 n, (· + (k : ℝ) * h) '' A))
      (𝓝 0) (𝓝 (volume A)) :=
  tendsto_volume_inter_iInter_add_mul_nhds_zero hAb hAm.nullMeasurableSet hApos hn

/-- Real-valued Lebesgue measure (`volume.real`) version of
`tendsto_volume_inter_iInter_add_mul_nhds_zero` for bounded Lebesgue null-measurable
sets `A ⊆ ℝ` of positive measure and `0 < n`. -/
theorem tendsto_volume_real_inter_iInter_add_mul_nhds_zero {A : Set ℝ}
    (hAb : Bornology.IsBounded A) (hAm : NullMeasurableSet A volume) (hApos : 0 < volume A)
    {n : ℕ} (hn : 0 < n) :
    Filter.Tendsto
      (fun h : ℝ ↦ volume.real (A ∩ ⋂ k ∈ Finset.Icc 1 n, (· + (k : ℝ) * h) '' A))
      (𝓝 0) (𝓝 (volume.real A)) := by
  simp only [measureReal_def]
  exact (ENNReal.tendsto_toReal hAb.measure_lt_top.ne).comp
    (tendsto_volume_inter_iInter_add_mul_nhds_zero hAb hAm hApos hn)

/-- Real-valued Lebesgue measure (`volume.real`) version of
`tendsto_volume_inter_iInter_add_mul_nhds_zero_of_measurableSet` for bounded
measurable sets `A ⊆ ℝ` of positive measure and `0 < n`. -/
theorem tendsto_volume_real_inter_iInter_add_mul_nhds_zero_of_measurableSet {A : Set ℝ}
    (hAb : Bornology.IsBounded A) (hAm : MeasurableSet A) (hApos : 0 < volume A) {n : ℕ}
    (hn : 0 < n) :
    Filter.Tendsto
      (fun h : ℝ ↦ volume.real (A ∩ ⋂ k ∈ Finset.Icc 1 n, (· + (k : ℝ) * h) '' A))
      (𝓝 0) (𝓝 (volume.real A)) :=
  tendsto_volume_real_inter_iInter_add_mul_nhds_zero hAb hAm.nullMeasurableSet hApos hn

/-- For any bounded Lebesgue null-measurable set `A ⊆ ℝ` of positive measure and any positive
integer `n`, there exists a neighborhood `V` of `0` in `ℝ` such that for every `h ∈ V` there is
`x ∈ A` with `x + k * h ∈ A` for all `k ∈ Finset.Icc 1 n`. -/
theorem exists_mem_nhds_zero_forall_exists_mem_add_mul {A : Set ℝ} (hAb : Bornology.IsBounded A)
    (hAm : NullMeasurableSet A volume) (hApos : 0 < volume A) {n : ℕ} (hn : 0 < n) :
    ∃ V ∈ 𝓝 (0 : ℝ), ∀ h ∈ V, ∃ x ∈ A, ∀ k ∈ Finset.Icc 1 n, x + (k : ℝ) * h ∈ A := by
  have htend := tendsto_volume_inter_iInter_add_mul_nhds_zero hAb hAm hApos hn
  have hW : {h : ℝ | 0 < volume (A ∩ ⋂ k ∈ Finset.Icc 1 n, (· + (k : ℝ) * h) '' A)} ∈
      𝓝 (0 : ℝ) := htend.eventually (isOpen_Ioi.mem_nhds hApos)
  refine ⟨Neg.neg ⁻¹' {h : ℝ | 0 < volume (A ∩ ⋂ k ∈ Finset.Icc 1 n, (· + (k : ℝ) * h) '' A)},
    continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hW), fun h hh ↦ ?_⟩
  obtain ⟨x, hxA, hxI⟩ := nonempty_of_measure_ne_zero (ne_of_gt hh)
  refine ⟨x, hxA, fun k hk ↦ ?_⟩
  rcases Set.mem_iInter₂.mp hxI k hk with ⟨a, haA, hax⟩
  have heq : x + (k : ℝ) * h = a := by linarith
  rwa [heq]

/-- Measurable-set specialization of `exists_mem_nhds_zero_forall_exists_mem_add_mul`:
for any bounded measurable set `A ⊆ ℝ` of positive measure and `0 < n`, some neighborhood `V` of
`0` witnesses progressions `x + k * h ∈ A` (`1 ≤ k ≤ n`) with `x ∈ A` for every `h ∈ V`. -/
theorem exists_mem_nhds_zero_forall_exists_mem_add_mul_of_measurableSet {A : Set ℝ}
    (hAb : Bornology.IsBounded A) (hAm : MeasurableSet A) (hApos : 0 < volume A) {n : ℕ}
    (hn : 0 < n) :
    ∃ V ∈ 𝓝 (0 : ℝ), ∀ h ∈ V, ∃ x ∈ A, ∀ k ∈ Finset.Icc 1 n, x + (k : ℝ) * h ∈ A :=
  exists_mem_nhds_zero_forall_exists_mem_add_mul hAb hAm.nullMeasurableSet hApos hn

end ProgressionMeasureContinuity


section PositiveMeasureVanishing

/-- Any group polynomial `f : E → B` from a finite-dimensional normed real vector space `E`
equipped with an additive Haar Borel `volume` into a `ℚ`-module `B` that vanishes on a
`volume`-null-measurable set `S ⊆ E` of positive measure vanishes everywhere on `E`. -/
theorem eq_zero_of_nullMeasurableSet_volume_pos {E B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [AddCommGroup B] [Module ℚ B]
    {f : E → B} (hf : IsGroupPolynomial f) {S : Set E} (hSm : NullMeasurableSet S volume)
    (hSpos : 0 < volume S) (hS0 : ∀ x ∈ S, f x = 0) :
    ∀ x : E, f x = 0 := by
  have hexR : ∃ R : ℕ, 0 < volume (S ∩ Metric.closedBall (0 : E) R) := by
    by_contra! hzero
    have hcov : S = ⋃ R : ℕ, S ∩ Metric.closedBall (0 : E) R := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
      exact ⟨fun hx ↦ ⟨⌈‖x‖⌉₊, hx, Nat.le_ceil ‖x‖⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    exact hSpos.ne' (hcov ▸ measure_iUnion_null_iff.mpr fun R ↦ nonpos_iff_eq_zero.mp (hzero R))
  obtain ⟨R, hApos⟩ := hexR
  let A : Set E := S ∩ Metric.closedBall (0 : E) R
  have hAne : A.Nonempty := nonempty_of_measure_ne_zero hApos.ne'
  have hAm : NullMeasurableSet A volume :=
    hSm.inter Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
  have hAfin : volume A ≠ ∞ := ((measure_mono Set.inter_subset_right).trans_lt
    (ProperSpace.isCompact_closedBall (0 : E) R).measure_lt_top).ne
  refine eq_zero_of_isGroupPolynomial_of_nhds_zero_progression hf hAne
    (fun x hx ↦ hS0 x hx.1) fun n _ ↦ ?_
  obtain ⟨U, h0U, hUo, _, hUpos⟩ :=
    MeasureTheory.exists_isOpen_symm_measure_inter_iInter_vadd_pos (volume : Measure E)
      hAm hApos hAfin n
  let V : Set E := ⋂ i : Fin n, (fun h : E ↦ -((i.1 + 1) • h)) ⁻¹' U
  have hV_nhds : V ∈ 𝓝 (0 : E) := iInter_mem.mpr fun i ↦
    (hUo.preimage ((continuous_const_smul (i.1 + 1)).neg)).mem_nhds (by simpa using h0U)
  refine ⟨V, hV_nhds, fun h hhV ↦ ?_⟩
  obtain ⟨x, hxA, hxI⟩ := nonempty_of_measure_ne_zero
    (hUpos _ fun i ↦ Set.mem_iInter.mp hhV i).ne'
  refine ⟨x, hxA, fun k hk ↦ ?_⟩
  cases k with
  | zero => simpa using hxA
  | succ m =>
    let i : Fin n := ⟨m, Nat.lt_of_succ_le hk⟩
    rcases Set.mem_vadd_set.mp (Set.mem_iInter.mp hxI i) with ⟨a, haA, hax⟩
    have heq : x + (m + 1) • h = a := by dsimp [i] at hax; rw [← hax]; abel
    rwa [heq]

/-- Any group polynomial `f : E → B` from a finite-dimensional normed real vector space `E`
equipped with an additive Haar Borel `volume` into a `ℚ`-module `B` that vanishes on a measurable
set `S ⊆ E` of positive measure vanishes everywhere on `E`. -/
theorem eq_zero_of_measurableSet_volume_pos {E B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [AddCommGroup B] [Module ℚ B]
    {f : E → B} (hf : IsGroupPolynomial f) {S : Set E} (hSm : MeasurableSet S)
    (hSpos : 0 < volume S) (hS0 : ∀ x ∈ S, f x = 0) :
    ∀ x : E, f x = 0 :=
  eq_zero_of_nullMeasurableSet_volume_pos hf hSm.nullMeasurableSet hSpos hS0

/-- Any generalized polynomial `f : ℝ → ℂ` vanishing on a Lebesgue null-measurable subset
`E ⊆ ℝ` of positive Lebesgue measure vanishes identically on `ℝ`. -/
theorem eq_zero_real_complex_of_nullMeasurableSet_volume_pos {f : ℝ → ℂ}
    (hf : IsGroupPolynomial f) {E : Set ℝ} (hEm : NullMeasurableSet E volume)
    (hEpos : 0 < volume E) (hE0 : ∀ x ∈ E, f x = 0) :
    ∀ x : ℝ, f x = 0 :=
  eq_zero_of_nullMeasurableSet_volume_pos hf hEm hEpos hE0

/-- Any generalized polynomial `f : ℝ → ℂ` vanishing on a measurable subset `E ⊆ ℝ` of positive
Lebesgue measure vanishes identically on `ℝ`. -/
theorem eq_zero_real_complex_of_measurableSet_volume_pos {f : ℝ → ℂ}
    (hf : IsGroupPolynomial f) {E : Set ℝ} (hEm : MeasurableSet E)
    (hEpos : 0 < volume E) (hE0 : ∀ x ∈ E, f x = 0) :
    ∀ x : ℝ, f x = 0 :=
  eq_zero_of_measurableSet_volume_pos hf hEm hEpos hE0

end PositiveMeasureVanishing


/-! ### 3. Rational-cone largeness and closed-range rigidity of generalized monomials -/

section RationalConeLargeness

private lemma volume_compl_eq_zero_of_measurableSet_rat_mul_mem {Q : Set ℝ} (hQm : MeasurableSet Q)
    (hQ_ne : volume Q ≠ 0) (hQmul : ∀ (r : ℚ) (x : ℝ), x ∈ Q → (r : ℝ) * x ∈ Q) :
    volume Qᶜ = 0 := by
  by_contra hQc_ne
  have hQ0_ne : volume (Q \ {0}) ≠ 0 := by rwa [measure_sdiff_null (measure_singleton (0 : ℝ))]
  have hQc0_ne : volume (Qᶜ \ {0}) ≠ 0 := by rwa [measure_sdiff_null (measure_singleton (0 : ℝ))]
  have hdens := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet (volume : Measure ℝ) hQm
  have hex_x : ∃ x₀ ∈ Q \ {0},
      Tendsto (fun δ ↦ volume (Q ∩ Metric.closedBall x₀ δ) / volume (Metric.closedBall x₀ δ))
        (𝓝[>] 0) (𝓝 1) := by
    by_contra! hall
    apply hQ0_ne
    refine measure_mono_null (fun x hx ↦ ?_) hdens
    intro hlim
    change Tendsto _ _ (𝓝 (Q.indicator 1 x)) at hlim
    rw [Set.indicator_of_mem hx.1, Pi.one_apply] at hlim
    exact hall x hx hlim
  have hex_y : ∃ y₀ ∈ Qᶜ \ {0},
      Tendsto (fun R ↦ volume (Q ∩ Metric.closedBall y₀ R) / volume (Metric.closedBall y₀ R))
        (𝓝[>] 0) (𝓝 0) := by
    by_contra! hall
    apply hQc0_ne
    refine measure_mono_null (fun y hy ↦ ?_) hdens
    intro hlim
    change Tendsto _ _ (𝓝 (Q.indicator 1 y)) at hlim
    rw [Set.indicator_of_notMem hy.1] at hlim
    exact hall y hy hlim
  obtain ⟨x₀, ⟨_, hx₀0⟩, hx_lim⟩ := hex_x
  obtain ⟨y₀, ⟨_, hy₀0⟩, hy_lim⟩ := hex_y
  have hy_ev : {R : ℝ | volume (Q ∩ Metric.closedBall y₀ R) / volume (Metric.closedBall y₀ R) <
      ENNReal.ofReal (1 / 4)} ∈ 𝓝[>] (0 : ℝ) :=
    hy_lim.eventually (isOpen_Iio.mem_nhds (by simp))
  obtain ⟨R₀, hR₀_mem, hR₀sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hy_ev
  have hx_ev : {δ : ℝ | ENNReal.ofReal (3 / 4) <
      volume (Q ∩ Metric.closedBall x₀ δ) / volume (Metric.closedBall x₀ δ)} ∈ 𝓝[>] (0 : ℝ) :=
    hx_lim.eventually (isOpen_Ioi.mem_nhds (by rw [← ENNReal.ofReal_one]; norm_num))
  obtain ⟨δ₁, hδ₁_mem, hδ₁sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hx_ev
  have hR₀pos : 0 < R₀ := hR₀_mem
  have hδ₁pos : 0 < δ₁ := hδ₁_mem
  have hx₀_ne : x₀ ≠ 0 := hx₀0
  have hy₀_ne : y₀ ≠ 0 := hy₀0
  have hx₀abs : 0 < |x₀| := abs_pos.mpr hx₀_ne
  have hy₀abs : 0 < |y₀| := abs_pos.mpr hy₀_ne
  set δ : ℝ := min (δ₁ / 2) (R₀ * |x₀| / (8 * |y₀|))
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_δ₁ : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁pos)
  have hδ_bound : 4 * (|y₀| / |x₀|) * δ < R₀ := by
    calc
      4 * (|y₀| / |x₀|) * δ
          ≤ 4 * (|y₀| / |x₀|) * (R₀ * |x₀| / (8 * |y₀|)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = R₀ / 2 := by field_simp [hx₀abs.ne', hy₀abs.ne']; ring
      _ < R₀ := half_lt_self hR₀pos
  set t : ℝ := y₀ / x₀
  have htabs : |t| = |y₀| / |x₀| := abs_div y₀ x₀
  have htpos : 0 < |t| := htabs ▸ div_pos hy₀abs hx₀abs
  set η : ℝ := min (|t| / 2) (|t| * δ / (2 * |x₀|))
  have hηpos : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn (show t - η < t + η by linarith)
  have hr_dist : |(r : ℝ) - t| < η := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hr_lb : |t| / 2 < |(r : ℝ)| := by
    have htri := abs_sub_comm (r : ℝ) t ▸ abs_sub_abs_le_abs_sub t (r : ℝ)
    have hη1 : η ≤ |t| / 2 := min_le_left _ _
    linarith
  have hr_ub : |(r : ℝ)| < 2 * |t| := by
    have htri := abs_sub_abs_le_abs_sub (r : ℝ) t
    have hη1 : η ≤ |t| / 2 := min_le_left _ _
    linarith
  have hr_pos : 0 < |(r : ℝ)| := lt_trans (half_pos htpos) hr_lb
  have hr0 : r ≠ 0 := fun h ↦ by simp [h] at hr_pos
  have hrR0 : (r : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hr0
  set s : ℝ := |(r : ℝ)| * δ
  have hs_pos : 0 < s := mul_pos hr_pos hδpos
  have hcenter : |(r : ℝ) * x₀ - y₀| < s := by
    have hrew : (r : ℝ) * x₀ - y₀ = ((r : ℝ) - t) * x₀ := by dsimp [t]; field_simp [hx₀_ne]
    calc
      |(r : ℝ) * x₀ - y₀| = |(r : ℝ) - t| * |x₀| := by rw [hrew, abs_mul]
      _ < η * |x₀| := mul_lt_mul_of_pos_right hr_dist hx₀abs
      _ ≤ (|t| * δ / (2 * |x₀|)) * |x₀| := mul_le_mul_of_nonneg_right (min_le_right _ _) hx₀abs.le
      _ = (|t| / 2) * δ := by field_simp [hx₀abs.ne']
      _ < |(r : ℝ)| * δ := mul_lt_mul_of_pos_right hr_lb hδpos
  set R : ℝ := 2 * s
  have hR_mem : R ∈ Set.Ioo 0 R₀ := ⟨by positivity, by
    calc
      R = 2 * |(r : ℝ)| * δ := by ring
      _ < 2 * (2 * |t|) * δ := by nlinarith
      _ = 4 * (|y₀| / |x₀|) * δ := by rw [htabs]; ring
      _ < R₀ := hδ_bound⟩
  have hball_sub : Metric.closedBall ((r : ℝ) * x₀) s ⊆ Metric.closedBall y₀ R := fun z hz ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq] at hz ⊢
    have htri := abs_add_le (z - (r : ℝ) * x₀) ((r : ℝ) * x₀ - y₀)
    have hsum : (z - (r : ℝ) * x₀) + ((r : ℝ) * x₀ - y₀) = z - y₀ := by ring
    rw [hsum] at htri
    linarith
  have hsmul_eq : (r : ℝ) • (Q ∩ Metric.closedBall x₀ δ) =
      Q ∩ Metric.closedBall ((r : ℝ) * x₀) s := by
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hrR0]
    simp only [smul_eq_mul, Set.mem_inter_iff, Metric.mem_closedBall, Real.dist_eq]
    refine and_congr ⟨fun hz ↦ ?_, fun hz ↦ by simpa [Rat.cast_inv] using hQmul r⁻¹ z hz⟩ ?_
    · have h1 := hQmul r ((r : ℝ)⁻¹ * z) hz
      rwa [mul_inv_cancel_left₀ hrR0] at h1
    · have hdist : |z - (r : ℝ) * x₀| = |(r : ℝ)| * |(r : ℝ)⁻¹ * z - x₀| := by
        rw [← abs_mul]; congr 1; field_simp [hrR0]
      rw [hdist]
      exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hr_pos.le, fun h ↦ le_of_mul_le_mul_left h hr_pos⟩
  have hvol_smul : volume (Q ∩ Metric.closedBall ((r : ℝ) * x₀) s) =
      ENNReal.ofReal |(r : ℝ)| * volume (Q ∩ Metric.closedBall x₀ δ) := by
    rw [← hsmul_eq, Measure.addHaar_smul, Module.finrank_self, pow_one]
  have hx_ineq : ENNReal.ofReal (3 / 4) <
      volume (Q ∩ Metric.closedBall x₀ δ) / volume (Metric.closedBall x₀ δ) :=
    hδ₁sub ⟨hδpos, hδ_lt_δ₁⟩
  rw [Real.volume_closedBall] at hx_ineq
  have hx_vol : ENNReal.ofReal (3 / 2 * δ) < volume (Q ∩ Metric.closedBall x₀ δ) := by
    have hmul := (ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity))
      (Or.inl ENNReal.ofReal_ne_top)).mp hx_ineq
    rwa [← ENNReal.ofReal_mul (by positivity), show (3 / 4 : ℝ) * (2 * δ) = 3 / 2 * δ by ring]
      at hmul
  have hy_ineq : volume (Q ∩ Metric.closedBall y₀ R) / volume (Metric.closedBall y₀ R) <
      ENNReal.ofReal (1 / 4) := hR₀sub hR_mem
  rw [Real.volume_closedBall] at hy_ineq
  have hy_vol : volume (Q ∩ Metric.closedBall y₀ R) < ENNReal.ofReal s := by
    have hmul := (ENNReal.div_lt_iff (Or.inl (by positivity))
      (Or.inl ENNReal.ofReal_ne_top)).mp hy_ineq
    rwa [← ENNReal.ofReal_mul (by positivity), show (1 / 4 : ℝ) * (2 * R) = s by dsimp [R]; ring]
      at hmul
  have hlow : ENNReal.ofReal (3 / 2 * s) < volume (Q ∩ Metric.closedBall y₀ R) := by
    calc
      ENNReal.ofReal (3 / 2 * s)
          = ENNReal.ofReal (3 / 2 * δ) * ENNReal.ofReal |(r : ℝ)| := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [s]; ring
      _ < volume (Q ∩ Metric.closedBall x₀ δ) * ENNReal.ofReal |(r : ℝ)| :=
          ENNReal.mul_lt_mul_left (by positivity) ENNReal.ofReal_ne_top hx_vol
      _ = volume (Q ∩ Metric.closedBall ((r : ℝ) * x₀) s) := by rw [mul_comm, hvol_smul]
      _ ≤ volume (Q ∩ Metric.closedBall y₀ R) :=
          measure_mono (Set.inter_subset_inter_right Q hball_sub)
  have hcontra : 3 / 2 * s < s := (ENNReal.ofReal_lt_ofReal_iff hs_pos).mp (hlow.trans hy_vol)
  linarith

/-- If `P ⊆ ℝ` is closed under multiplication by rational numbers and contains a Borel measurable
subset `A ⊆ P` of nonzero Lebesgue measure, then `ℝ \ P` has Lebesgue measure zero. -/
theorem volume_compl_eq_zero_of_rat_mul_mem {P : Set ℝ}
    (hP : ∀ (r : ℚ) (x : ℝ), x ∈ P → (r : ℝ) * x ∈ P)
    (hA : ∃ A ⊆ P, MeasurableSet A ∧ volume A ≠ 0) :
    volume (Set.univ \ P) = 0 := by
  obtain ⟨A, hAP, hAm, hAne⟩ := hA
  let Q : Set ℝ := ⋃ r : ℚ, (fun x : ℝ ↦ (r : ℝ) * x) '' A
  have hQP : Q ⊆ P := by rintro _ ⟨_, ⟨r, rfl⟩, x, hxA, rfl⟩; exact hP r x (hAP hxA)
  have hAQ : A ⊆ Q := fun x hx ↦ Set.mem_iUnion.mpr ⟨1, x, hx, by simp⟩
  have hQm : MeasurableSet Q := by
    refine MeasurableSet.iUnion fun r ↦ ?_
    by_cases hr : r = 0
    · subst hr
      rcases A.eq_empty_or_nonempty with rfl | hne
      · simp
      · have himg : (fun x : ℝ ↦ ((0 : ℚ) : ℝ) * x) '' A = {0} := by
          ext y; simp only [Rat.cast_zero, zero_mul, Set.mem_image, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨hne.some, hne.some_mem, hy.symm⟩⟩
        exact himg ▸ measurableSet_singleton 0
    · have hrR : (r : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hr
      have himg : (fun x : ℝ ↦ (r : ℝ) * x) '' A = (fun x : ℝ ↦ (r : ℝ)⁻¹ * x) ⁻¹' A := by
        ext y; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, inv_mul_cancel_left₀ hrR],
          fun hy ↦ ⟨(r : ℝ)⁻¹ * y, hy, mul_inv_cancel_left₀ hrR y⟩⟩
      exact himg ▸ hAm.preimage (measurable_const_mul _)
  have hQmul : ∀ (r : ℚ) (x : ℝ), x ∈ Q → (r : ℝ) * x ∈ Q := fun r x hx ↦ by
    rcases Set.mem_iUnion.mp hx with ⟨q, a, haA, rfl⟩
    exact Set.mem_iUnion.mpr ⟨r * q, a, haA, by push_cast; ring⟩
  have hQ_ne : volume Q ≠ 0 := fun h0 ↦ hAne (measure_mono_null hAQ h0)
  have hQc := volume_compl_eq_zero_of_measurableSet_rat_mul_mem hQm hQ_ne hQmul
  refine measure_mono_null (fun x hx ↦ ?_) hQc
  exact fun hxQ ↦ hx.2 (hQP hxQ)

/-- If `P ⊆ ℝ` is closed under multiplication by rational numbers and contains a Borel measurable
non-meagre subset `A ⊆ P`, then `ℝ \ P` is meagre in `ℝ`. -/
theorem isMeagre_compl_of_rat_mul_mem {P : Set ℝ}
    (hP : ∀ (r : ℚ) (x : ℝ), x ∈ P → (r : ℝ) * x ∈ P)
    (hA : ∃ A ⊆ P, MeasurableSet A ∧ ¬ IsMeagre A) :
    IsMeagre (Set.univ \ P) := by
  obtain ⟨A, hAP, hAm, hAnM⟩ := hA
  obtain ⟨U, hUo, hAU⟩ := hAm.baireMeasurableSet.residualEq_isOpen
  have hM_meagre : IsMeagre (U \ A) := by
    rw [IsMeagre]
    filter_upwards [Filter.eventuallyEqSet_iff.mp hAU] with x hx ⟨hxU, hxA⟩ using hxA (hx.mpr hxU)
  have hUnM : ¬ IsMeagre U := fun hUm ↦ hAnM <| by
    have hAM_meagre : IsMeagre (A \ U) := by
      rw [IsMeagre]
      filter_upwards [Filter.eventuallyEqSet_iff.mp hAU] with x hx ⟨hxA, hxU⟩ using hxU (hx.mp hxA)
    refine (hUm.union hAM_meagre).mono fun x hxA ↦ ?_
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · exact Or.inr ⟨hxA, hxU⟩
  obtain ⟨u₀, hu₀U⟩ := nonempty_of_not_isMeagre hUnM
  obtain ⟨x₀, hx₀U, hx₀0⟩ : ∃ x₀ ∈ U, x₀ ≠ (0 : ℝ) := by
    by_cases hu0 : u₀ = 0
    · subst hu0
      obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hUo 0 hu₀U
      refine ⟨δ / 2, hball ?_, by positivity⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδpos)]
      exact half_lt_self hδpos
    · exact ⟨u₀, hu₀U, hu0⟩
  let E : Set ℝ := {0} ∪ ⋃ (r : ℚ) (_ : r ≠ 0), (fun x : ℝ ↦ (r : ℝ) * x) '' (U \ A)
  have h0_meagre : IsMeagre ({0} : Set ℝ) :=
    (isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton (0 : ℝ))).isMeagre
  have hE_meagre : IsMeagre E := h0_meagre.union <| isMeagre_iUnion fun r ↦
    isMeagre_iUnion fun hr ↦
      (Homeomorph.mulLeft₀ (r : ℝ) (Rat.cast_ne_zero.mpr hr)).isMeagre_image.mpr hM_meagre
  refine hE_meagre.mono fun y hy ↦ ?_
  by_cases hy0 : y = 0
  · exact Or.inl (Set.mem_singleton_iff.mpr hy0)
  · right
    let W : Set ℝ := (fun t : ℝ ↦ t * y) ⁻¹' (U \ {0})
    have hWo : IsOpen W := (hUo.sdiff isClosed_singleton).preimage (by fun_prop)
    have hWne : W.Nonempty := ⟨x₀ / y, by simp [W, div_mul_cancel₀ x₀ hy0, hx₀U, hx₀0]⟩
    obtain ⟨q, hqyU, hqy0⟩ := DenseRange.exists_mem_open Rat.denseRange_cast hWo hWne
    have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hqy0
    have hqR0 : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq0
    have hnotA : (q : ℝ) * y ∉ A := fun hmemA ↦ hy.2 <| by
      simpa [Rat.cast_inv, inv_mul_cancel_left₀ hqR0] using hP q⁻¹ ((q : ℝ) * y) (hAP hmemA)
    refine Set.mem_iUnion.mpr
      ⟨q⁻¹, Set.mem_iUnion.mpr ⟨inv_ne_zero hq0, (q : ℝ) * y, ⟨hqyU, hnotA⟩, ?_⟩⟩
    simp [Rat.cast_inv, inv_mul_cancel_left₀ hqR0]

end RationalConeLargeness

section ClosedRangeRigidity

private lemma tendsto_sum_finset {α : Type*} (s : Finset α) {f : α → ℕ → ℝ} {c : α → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (c a))) :
    Tendsto (fun n : ℕ ↦ ∑ a ∈ s, f a n) atTop (𝓝 (∑ a ∈ s, c a)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- For any homogeneous monomial `f : ℝ → ℝ` of degree `m` (without any continuity assumption) and
any `y₀, x : ℝ`, `f (y₀ + (n + 1)⁻¹ * x)` converges to `f y₀` as `n → ∞`. -/
theorem isHomogeneousMonomial_tendsto_apply_add_inv_succ_mul {m : ℕ} {f : ℝ → ℝ}
    (hf : IsHomogeneousMonomial m f) (y₀ x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ f (y₀ + ((n : ℝ) + 1)⁻¹ * x)) Filter.atTop (𝓝 (f y₀)) := by
  obtain ⟨a, _, rfl⟩ := isHomogeneousMonomial_iff.mp hf
  let A : MultilinearMap (RingHom.id ℚ) (fun _ : Fin m ↦ ℝ) ℝ := a.toRatMultilinearMap
  let u : Fin m → ℝ := fun _ ↦ x
  let v : Fin m → ℝ := fun _ ↦ y₀
  have hexpand : ∀ n : ℕ, a.evalDiag (y₀ + ((n : ℝ) + 1)⁻¹ * x) =
      ∑ s : Finset (Fin m), (((n : ℝ) + 1)⁻¹ ^ s.card) * A (s.piecewise u v) := by
    intro n
    let q : ℚ := ((n : ℚ) + 1)⁻¹
    have hq_cast : (q : ℝ) = ((n : ℝ) + 1)⁻¹ := by simp [q]
    have harg : (fun _ : Fin m ↦ y₀ + ((n : ℝ) + 1)⁻¹ * x) = (fun _ : Fin m ↦ q • x) + v := by
      ext i
      simp [v, Rat.smul_def, hq_cast, add_comm]
    change A (fun _ : Fin m ↦ y₀ + ((n : ℝ) + 1)⁻¹ * x) = _
    rw [harg, A.map_add_univ]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hpw : s.piecewise (fun _ : Fin m ↦ q • x) v =
        fun i : Fin m ↦ (if i ∈ s then q else 1) • s.piecewise u v i := by
      ext i; by_cases hi : i ∈ s <;> simp [hi, u, v]
    rw [hpw, A.map_smul_univ]
    have hprod : (∏ i : Fin m, if i ∈ s then q else 1) = q ^ s.card := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ s)]
      have h1 : (∏ i ∈ Finset.univ.filter (· ∈ s), if i ∈ s then q else 1) = q ^ s.card := by
        have hflt : Finset.univ.filter (· ∈ s) = s := by ext i; simp
        rw [hflt, Finset.prod_congr rfl (g := fun _ ↦ q) fun i hi ↦ by simp [hi], Finset.prod_const]
      have h2 : (∏ i ∈ Finset.univ.filter (· ∉ s), if i ∈ s then q else 1) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      rw [h1, h2, mul_one]
    simp only [RingHom.id_apply]
    rw [hprod, Rat.smul_def, Rat.cast_pow, hq_cast]
  simp_rw [hexpand]
  have hinv_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hlim_sum : Tendsto
      (fun n : ℕ ↦ ∑ s : Finset (Fin m), (((n : ℝ) + 1)⁻¹ ^ s.card) * A (s.piecewise u v))
      atTop (𝓝 (∑ s : Finset (Fin m), (if s = ∅ then (1 : ℝ) else 0) * A (s.piecewise u v))) := by
    refine tendsto_sum_finset Finset.univ fun s _ ↦ ?_
    by_cases hs : s = ∅
    · subst hs; simp
    · have hcard : s.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      simpa [hs, zero_pow hcard] using (hinv_lim.pow s.card).mul_const (A (s.piecewise u v))
  have htarget : (∑ s : Finset (Fin m), (if s = ∅ then (1 : ℝ) else 0) * A (s.piecewise u v)) =
      a.evalDiag y₀ := by
    rw [Finset.sum_eq_single ∅]
    · simp [A, v]
    · exact fun s _ hs ↦ by simp [hs]
    · exact fun hmem ↦ absurd (Finset.mem_univ ∅) hmem
  rwa [htarget] at hlim_sum

/-- If `f : ℝ → ℝ` is a homogeneous monomial of degree `m`, `H ⊆ ℝ` is closed, and
`{x : ℝ | f x ∉ H}` has Lebesgue measure zero, then `f x ∈ H` for every `x : ℝ`. -/
theorem mem_isClosed_of_volume_setOf_notMem_eq_zero {m : ℕ} {f : ℝ → ℝ}
    (hf : IsHomogeneousMonomial m f) {H : Set ℝ} (hH : IsClosed H)
    (hnull : volume {x : ℝ | f x ∉ H} = 0) (x : ℝ) :
    f x ∈ H := by
  let S : ℕ → ℝ → ℝ := fun n y ↦ x + ((n : ℝ) + 1)⁻¹ * y
  let E : Set ℝ := {z : ℝ | f z ∉ H}
  have hSn_null : ∀ n : ℕ, volume (S n ⁻¹' E) = 0 := fun n ↦ by
    have hc : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    have hpre : S n ⁻¹' E = (((n : ℝ) + 1)⁻¹ • ·) ⁻¹' ((x + ·) ⁻¹' E) := rfl
    rw [hpre, Measure.addHaar_preimage_smul volume hc, measure_preimage_add, hnull, mul_zero]
  have hU_null : volume (⋃ n : ℕ, S n ⁻¹' E) = 0 := measure_iUnion_null hSn_null
  have hne : (Set.univ \ ⋃ n : ℕ, S n ⁻¹' E).Nonempty :=
    nonempty_of_measure_ne_zero (by rw [measure_sdiff_null hU_null]; simp)
  obtain ⟨y₀, -, hy₀⟩ := hne
  refine hH.mem_of_tendsto (isHomogeneousMonomial_tendsto_apply_add_inv_succ_mul hf x y₀)
    (Eventually.of_forall fun n ↦ ?_)
  exact not_not.mp fun hnot ↦ hy₀ (Set.mem_iUnion.mpr ⟨n, hnot⟩)

/-- If `f : ℝ → ℝ` is a homogeneous monomial of degree `m`, `H ⊆ ℝ` is closed, and
`{x : ℝ | f x ∉ H}` is meagre in `ℝ`, then `f x ∈ H` for every `x : ℝ`. -/
theorem mem_isClosed_of_isMeagre_setOf_notMem {m : ℕ} {f : ℝ → ℝ}
    (hf : IsHomogeneousMonomial m f) {H : Set ℝ} (hH : IsClosed H)
    (hmeagre : IsMeagre {x : ℝ | f x ∉ H}) (x : ℝ) :
    f x ∈ H := by
  let S : ℕ → ℝ → ℝ := fun n y ↦ x + ((n : ℝ) + 1)⁻¹ * y
  let E : Set ℝ := {z : ℝ | f z ∉ H}
  have hSn_meagre : ∀ n : ℕ, IsMeagre (S n ⁻¹' E) := fun n ↦ by
    have hc : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ (((n : ℝ) + 1)⁻¹) hc).trans (Homeomorph.addLeft x)
    exact e.isMeagre_preimage.mpr hmeagre
  have hU_meagre : IsMeagre (⋃ n : ℕ, S n ⁻¹' E) := isMeagre_iUnion hSn_meagre
  obtain ⟨y₀, hy₀⟩ := nonempty_of_not_isMeagre (s := (⋃ n : ℕ, S n ⁻¹' E)ᶜ) fun hcompl ↦
    not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty
      ((hU_meagre.union hcompl).mono fun _ _ ↦ em _)
  refine hH.mem_of_tendsto (isHomogeneousMonomial_tendsto_apply_add_inv_succ_mul hf x y₀)
    (Eventually.of_forall fun n ↦ ?_)
  exact not_not.mp fun hnot ↦ hy₀ (Set.mem_iUnion.mpr ⟨n, hnot⟩)

/-- If `f : ℝ → ℝ` is a generalized monomial of degree `m ≥ 1` (`IsMonomialOfDegree m f`), `H ⊆ ℝ`
is closed, and `{x : ℝ | f x ∉ H}` has Lebesgue measure zero, then `f x ∈ H` for every `x : ℝ`. -/
theorem isMonomialOfDegree_mem_isClosed_of_volume_setOf_notMem_eq_zero {m : ℕ} {f : ℝ → ℝ}
    (hf : IsMonomialOfDegree m f) {H : Set ℝ} (hH : IsClosed H)
    (hnull : volume {x : ℝ | f x ∉ H} = 0) (x : ℝ) :
    f x ∈ H :=
  mem_isClosed_of_volume_setOf_notMem_eq_zero hf.isHomogeneousMonomial hH hnull x

/-- If `f : ℝ → ℝ` is a generalized monomial of degree `m ≥ 1` (`IsMonomialOfDegree m f`), `H ⊆ ℝ`
is closed, and `{x : ℝ | f x ∉ H}` is meagre in `ℝ`, then `f x ∈ H` for every `x : ℝ`. -/
theorem isMonomialOfDegree_mem_isClosed_of_isMeagre_setOf_notMem {m : ℕ} {f : ℝ → ℝ}
    (hf : IsMonomialOfDegree m f) {H : Set ℝ} (hH : IsClosed H)
    (hmeagre : IsMeagre {x : ℝ | f x ∉ H}) (x : ℝ) :
    f x ∈ H :=
  mem_isClosed_of_isMeagre_setOf_notMem hf.isHomogeneousMonomial hH hmeagre x

end ClosedRangeRigidity


end Papers.arxiv_2603_25609
