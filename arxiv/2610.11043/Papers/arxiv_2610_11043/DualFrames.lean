module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deguang Han, Shankhadeep Mondal, Kai Liu,
   Omar Nour, "Vanishing Moment Dilations and Applications to Balanced and Graph Frames",
   arXiv:2610.11043, https://arxiv.org/abs/2610.11043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Dual Frames, Vanishing `A`-Moments, Frame Equivalence, and Algebraic Helpers

Foundational APIs for normalized finite frames, span-subspace frames, analysis and synthesis map
rank-nullity identities, dual frame pairs and the parametrization/infinitude of all dual frames,
vanishing `A`-moment conditions and dilations, finite frame equivalence, linear map factoring via
kernel inclusion, and simultaneous non-vanishing of finitely many nonzero multivariate polynomials
over an infinite integral domain.

## Main declarations

* **Normalized and span frames**:
  `FiniteFrame.IsNormalized`, `FiniteFrame.isNormalized_def`, `FiniteFrame.isNormalized_iff`,
  `FiniteFrame.IsNormalized.norm_eq_one`, `FiniteFrame.IsNormalized.ne_zero`,
  `FiniteFrame.isNormalized_iff_norm_sq`, `FiniteFrame.isNormalized_comp_equiv_iff`,
  `FiniteFrame.isFrame_coe_span`, `FiniteFrame.isFrame_span_range`,
  `FiniteFrame.isFrame_of_mem_of_span_range_eq`,
  `FiniteFrame.IsFrame.injective_analysisMap`, `FiniteFrame.IsFrame.finrank_range_analysisMap`,
  `FiniteFrame.IsFrame.surjective_synthesisMap`,
  `FiniteFrame.isFrame_iff_injective_analysisMap`,
  `FiniteFrame.isFrame_iff_surjective_synthesisMap`,
  `FiniteFrame.IsFrame.finrank_ker_synthesisMap`.
* **Dual frame pairs and parametrization**:
  `FiniteFrame.IsDualFrame`, `FiniteFrame.isDualFrame_def`, `FiniteFrame.isDualFrame_iff`,
  `FiniteFrame.IsDualFrame.isFrame_right`, `FiniteFrame.IsDualFrame.sum_inner_smul_left`,
  `FiniteFrame.IsDualFrame.sum_inner_smul_right`, `FiniteFrame.IsDualFrame.isFrame_left`,
  `FiniteFrame.IsDualFrame.symm`, `FiniteFrame.isDualFrame_comm`,
  `FiniteFrame.IsDualFrame.synthesis_comp_analysis_eq_id`,
  `FiniteFrame.IsDualFrame.synthesis_left_comp_analysis_right_eq_id`,
  `FiniteFrame.IsDualFrame.map_linearIsometryEquiv`,
  `FiniteFrame.isDualFrame_of_forall_sum_inner_smul`,
  `FiniteFrame.isDualFrame_iff_synthesis_comp_analysis`,
  `FiniteFrame.isDualFrame_canonicalDual`, `FiniteFrame.IsFrame.exists_isDualFrame`,
  `FiniteFrame.synthesis_comp_analysis_eq_zero_comm`,
  `FiniteFrame.synthesis_comp_analysis_eq_zero_iff_forall_sum`,
  `FiniteFrame.isDualFrame_iff_canonicalDual_add`,
  `FiniteFrame.isDualFrame_iff_canonicalDual_add_sum`,
  `FiniteFrame.infinite_dualFrames_of_card_gt_finrank`,
  `FiniteFrame.IsFrame.infinite_dualFrames`.
* **Vanishing `A`-moments and dilations**:
  `FiniteFrame.HasVanishingAMoment`, `FiniteFrame.hasVanishingAMoment_def`,
  `FiniteFrame.hasVanishingAMoment_iff`, `FiniteFrame.hasVanishingAMoment_zero`,
  `FiniteFrame.HasVanishingAMoment.mul_left`,
  `FiniteFrame.hasVanishingAMoment_iff_synthesisMap`,
  `FiniteFrame.hasVanishingAMoment_iff_analysisMap_map_star`,
  `FiniteFrame.hasVanishingAMoment_map_linearMap`,
  `FiniteFrame.HasVanishingAMomentLiteral`, `FiniteFrame.hasVanishingAMomentLiteral_def`,
  `FiniteFrame.hasVanishingAMomentLiteral_iff`,
  `FiniteFrame.hasVanishingAMomentLiteral_iff_conj`,
  `FiniteFrame.hasVanishingAMomentLiteral_iff_hasVanishingAMoment_of_isReal`,
  `FiniteFrame.hasVanishingAMomentLiteral_real_iff`,
  `FiniteFrame.HasVanishingAMomentDilation`, `FiniteFrame.hasVanishingAMomentDilation_def`,
  `FiniteFrame.hasVanishingAMomentDilation_iff`,
  `FiniteFrame.HasVanishingAMoment.hasVanishingAMomentDilation`.
* **Frame equivalence**:
  `FiniteFrame.AreEquivalentFrames`, `FiniteFrame.areEquivalentFrames_def`,
  `FiniteFrame.areEquivalentFrames_iff`, `FiniteFrame.AreEquivalentFrames.refl`,
  `FiniteFrame.AreEquivalentFrames.symm`, `FiniteFrame.AreEquivalentFrames.trans`,
  `FiniteFrame.AreSelfEquivalentFrames`, `FiniteFrame.areSelfEquivalentFrames_def`,
  `FiniteFrame.areSelfEquivalentFrames_iff`,
  `FiniteFrame.areSelfEquivalentFrames_iff_areEquivalentFrames`,
  `FiniteFrame.areEquivalentFrames_iff_exists_selfLinearEquiv`,
  `FiniteFrame.areEquivalentFrames_iff_exists_linearMap_of_span`,
  `FiniteFrame.areEquivalentFrames_iff_ker_synthesisMap_eq`,
  `FiniteFrame.IsFrame.areEquivalentFrames_iff_ker_synthesisMap_eq`,
  `FiniteFrame.gram_eq_of_linearIsometryEquiv`,
  `FiniteFrame.exists_linearIsometryEquiv_of_gram_eq`,
  `FiniteFrame.areEquivalentFrames_of_gram_eq`,
  `FiniteFrame.IsFrame.map_linearEquiv`, `FiniteFrame.isFrame_map_linearEquiv_iff`.
* **Algebraic helpers**:
  `LinearMap.exists_comp_eq_iff_ker_le`, `MvPolynomial.exists_eval_ne_zero_of_ne_zero`,
  `MvPolynomial.exists_forall_mem_eval_ne_zero`, `MvPolynomial.exists_forall_eval_ne_zero`.

## Source correspondence

Corresponds to preliminaries and helper results in Sections 2–4 of
`main.tex` (`arXiv:2610.11043`):
* Section 2 preliminaries: `FiniteFrame.IsNormalized`, `FiniteFrame.isFrame_span_range`,
  `FiniteFrame.IsDualFrame`, `FiniteFrame.isDualFrame_iff_canonicalDual_add`,
  `FiniteFrame.infinite_dualFrames_of_card_gt_finrank`,
  `FiniteFrame.HasVanishingAMoment`, `FiniteFrame.HasVanishingAMomentLiteral`,
  `FiniteFrame.HasVanishingAMomentDilation`.
* Section 3 kernel-factorization lemma: `LinearMap.exists_comp_eq_iff_ker_le`.
* `\label{lem3point5}`: `MvPolynomial.exists_eval_ne_zero_of_ne_zero`,
  `MvPolynomial.exists_forall_eval_ne_zero`.
* Section 4 synthesis-kernel characterization of frame equivalence:
  `FiniteFrame.AreEquivalentFrames`, `FiniteFrame.areEquivalentFrames_iff_ker_synthesisMap_eq`.

## Formalization Notes

In `main.tex` Section 2, the literal matrix-vector vanishing
moment condition writes `A [⟨f, g₁⟩, ..., ⟨f, g_N⟩]^t = 0` while subsequent statements use
`∑ j, A i j • g j = 0`. Over `ℂ`, taking adjoints conjugates the matrix entries, so the literal
condition coincides with `HasVanishingAMoment 𝕜 (A.map star) g`
(`FiniteFrame.hasVanishingAMomentLiteral_iff_conj`) and agrees with `HasVanishingAMoment 𝕜 A g`
when `A` has real entries
(`FiniteFrame.hasVanishingAMomentLiteral_iff_hasVanishingAMoment_of_isReal`).
Also, the infinitude of dual frames when `finrank 𝕜 E < Fintype.card ι` requires `0 < finrank 𝕜 E`
(`Nontrivial E`), since the zero-dimensional space admits only the unique zero family.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2610_11043

open Module (finrank)
open FiniteFrame
open scoped InnerProductSpace InnerProduct Matrix

/-! ### Normalized Families -/

section Normalized

variable {E ι : Type*} [NormedAddCommGroup E]

/-- A family `F : ι → E` is normalized if every vector has unit norm `‖F i‖ = 1`. -/
def IsNormalized (F : ι → E) : Prop :=
  ∀ i : ι, ‖F i‖ = 1

/-- Definitional equation for `FiniteFrame.IsNormalized`. -/
theorem isNormalized_def (F : ι → E) :
    IsNormalized F = (∀ i : ι, ‖F i‖ = 1) := rfl

/-- Characterization of `FiniteFrame.IsNormalized`. -/
@[simp, grind =]
theorem isNormalized_iff {F : ι → E} :
    IsNormalized F ↔ ∀ i : ι, ‖F i‖ = 1 := Iff.rfl

/-- Every vector in a normalized family has norm `1`. -/
theorem IsNormalized.norm_eq_one {F : ι → E} (h : IsNormalized F) (i : ι) : ‖F i‖ = 1 :=
  h i

/-- Every vector in a normalized family is nonzero. -/
theorem IsNormalized.ne_zero {F : ι → E} (h : IsNormalized F) (i : ι) : F i ≠ 0 :=
  fun h0 ↦ by simpa [h0] using h.norm_eq_one i

/-- Squared-norm characterization of `FiniteFrame.IsNormalized`. -/
theorem isNormalized_iff_norm_sq {F : ι → E} :
    IsNormalized F ↔ ∀ i : ι, ‖F i‖ ^ 2 = 1 := by
  simp only [isNormalized_iff]
  refine ⟨fun h i ↦ by rw [h i, one_pow], fun h i ↦ ?_⟩
  have hi : ‖F i‖ ^ 2 = 1 ^ 2 := by simpa using h i
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp hi

/-- Normalization is invariant under index reparametrization along an equivalence `σ : ι' ≃ ι`. -/
theorem isNormalized_comp_equiv_iff {ι' : Type*} (σ : ι' ≃ ι) (F : ι → E) :
    IsNormalized (F ∘ σ) ↔ IsNormalized F := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ h (σ i)⟩
  simpa using h (σ.symm i)

end Normalized

/-! ### Span Frames and Analysis/Synthesis Map Characterizations -/

section SpanAndMaps

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

private lemma isFrame_of_span_range_eq_top_aux [FiniteDimensional 𝕜 E] {Φ : ι → E}
    (hspan : Submodule.span 𝕜 (Set.range Φ) = ⊤) : IsFrame 𝕜 Φ := by
  rw [isFrame_iff]
  by_cases h0 : finrank 𝕜 E = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp h0
    refine ⟨1, 1, zero_lt_one, le_rfl, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0, norm_zero]
    simp
  have hpos : 0 < finrank 𝕜 E := Nat.pos_of_ne_zero h0
  set hsym := TauCeti.isSymmetric_frameOperator (𝕜 := 𝕜) Φ
  set b := hsym.eigenvectorBasis (rfl : finrank 𝕜 E = finrank 𝕜 E)
  set evals := hsym.eigenvalues (rfl : finrank 𝕜 E = finrank 𝕜 E)
  have heig_pos : ∀ j : Fin (finrank 𝕜 E), 0 < evals j := by
    intro j
    set v := b j
    have hv_norm : ‖v‖ = 1 := b.orthonormal.norm_eq_one j
    have hv_eig : RCLike.re ⟪TauCeti.frameOperator 𝕜 Φ v, v⟫_𝕜 = evals j := by
      have hbi : TauCeti.frameOperator 𝕜 Φ v = (evals j : 𝕜) • v :=
        hsym.apply_eigenvectorBasis rfl j
      rw [hbi, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
        inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    have hnonneg : 0 ≤ evals j := by
      rw [← hv_eig, TauCeti.re_inner_frameOperator_apply_self]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
    have hsum0 : ∑ i, ‖⟪Φ i, v⟫_𝕜‖ ^ 2 = 0 := by
      rw [← TauCeti.re_inner_frameOperator_apply_self, hv_eig, ← hzero]
    have horth : ∀ i, ⟪Φ i, v⟫_𝕜 = 0 := fun i ↦ by
      have hi : ‖⟪Φ i, v⟫_𝕜‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    have hmem : v ∈ Submodule.span 𝕜 (Set.range Φ) := by rw [hspan]; trivial
    have hvv : ⟪v, v⟫_𝕜 = 0 := by
      refine Submodule.span_induction (p := fun w _ ↦ ⟪w, v⟫_𝕜 = 0) ?_ (by simp)
        (fun a c _ _ ha hc ↦ by rw [inner_add_left, ha, hc, add_zero])
        (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hmem
      rintro z ⟨i, rfl⟩
      exact horth i
    rw [inner_self_eq_zero.mp hvv, norm_zero] at hv_norm
    exact zero_ne_one hv_norm
  have hne : (Finset.univ : Finset (Fin (finrank 𝕜 E))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨(⟨0, hpos⟩ : Fin (finrank 𝕜 E))⟩
  set A : ℝ := Finset.univ.inf' hne evals
  set B : ℝ := Finset.univ.sup' hne evals
  have hA : 0 < A := (Finset.lt_inf'_iff _).mpr fun j _ ↦ heig_pos j
  have hAB : A ≤ B :=
    (Finset.inf'_le _ (Finset.mem_univ (⟨0, hpos⟩ : Fin (finrank 𝕜 E)))).trans
      (Finset.le_sup' _ (Finset.mem_univ (⟨0, hpos⟩ : Fin (finrank 𝕜 E))))
  refine ⟨A, B, hA, hAB, fun x ↦ ?_⟩
  have hform : ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = ∑ j : Fin (finrank 𝕜 E), evals j * ‖⟪b j, x⟫_𝕜‖ ^ 2 := by
    rw [← TauCeti.re_inner_frameOperator_apply_self]
    have hx : x = ∑ j : Fin (finrank 𝕜 E), ⟪b j, x⟫_𝕜 • b j := (b.sum_repr' x).symm
    have hTx : TauCeti.frameOperator 𝕜 Φ x =
        ∑ j : Fin (finrank 𝕜 E), (⟪b j, x⟫_𝕜 * (evals j : 𝕜)) • b j := by
      conv_lhs => rw [hx, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hsym.apply_eigenvectorBasis rfl j, smul_smul]
    rw [hTx, sum_inner, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : ⟪(⟪b j, x⟫_𝕜 * (evals j : 𝕜)) • b j, x⟫_𝕜 =
        ((evals j * ‖⟪b j, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      rw [inner_smul_left, map_mul, RCLike.conj_ofReal, mul_assoc,
        mul_comm (evals j : 𝕜) ⟪b j, x⟫_𝕜, ← mul_assoc, RCLike.conj_mul,
        ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, mul_comm]
    rw [hj, RCLike.ofReal_re]
  have hnorm : ∑ j : Fin (finrank 𝕜 E), ‖⟪b j, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2 :=
    b.sum_sq_norm_inner_right x
  rw [hform]
  refine ⟨?_, ?_⟩
  · calc A * ‖x‖ ^ 2 = ∑ j : Fin (finrank 𝕜 E), A * ‖⟪b j, x⟫_𝕜‖ ^ 2 := by
          rw [← Finset.mul_sum, hnorm]
      _ ≤ ∑ j : Fin (finrank 𝕜 E), evals j * ‖⟪b j, x⟫_𝕜‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) (sq_nonneg _)
  · calc ∑ j : Fin (finrank 𝕜 E), evals j * ‖⟪b j, x⟫_𝕜‖ ^ 2
        ≤ ∑ j : Fin (finrank 𝕜 E), B * ‖⟪b j, x⟫_𝕜‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ j)) (sq_nonneg _)
      _ = B * ‖x‖ ^ 2 := by rw [← Finset.mul_sum, hnorm]

private lemma span_range_eq_top_of_isFrame_aux [FiniteDimensional 𝕜 E] {Φ : ι → E}
    (hΦ : IsFrame 𝕜 Φ) : Submodule.span 𝕜 (Set.range Φ) = ⊤ := by
  obtain ⟨A, _, hAB⟩ := isFrame_iff.mp hΦ
  set W := Submodule.span 𝕜 (Set.range Φ)
  have horth : Wᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h0 : ∀ i, ⟪Φ i, x⟫_𝕜 = 0 := fun i ↦
      (Submodule.mem_orthogonal W x).mp hx (Φ i) (Submodule.subset_span ⟨i, rfl⟩)
    have hlo := hAB.lower_bound x
    simp_rw [h0, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero] at hlo
    have hnx : ‖x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hlo hAB.pos_lower
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnx (sq_nonneg _)))
  calc W = Wᗮᗮ := W.orthogonal_orthogonal.symm
    _ = (⊥ : Submodule 𝕜 E)ᗮ := by rw [horth]
    _ = ⊤ := Submodule.bot_orthogonal_eq_top

/-- Any finite family `F : ι → W` into a submodule `W ≤ E` whose coerced range spans `W` is a
frame for `W`. -/
theorem isFrame_coe_span {W : Submodule 𝕜 E} {F : ι → W}
    (hspan : Submodule.span 𝕜 (Set.range (fun i ↦ (F i : E))) = W) :
    IsFrame 𝕜 F := by
  have : Module.Finite 𝕜 W := by
    rw [← hspan]
    exact FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  refine isFrame_of_span_range_eq_top_aux ?_
  refine Submodule.map_injective_of_injective W.injective_subtype ?_
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
  exact hspan

/-- Any finite sequence `F : ι → E` is a frame for the finite-dimensional inner product space
`Submodule.span 𝕜 (Set.range F)`. -/
theorem isFrame_span_range (F : ι → E) :
    IsFrame 𝕜 (fun i ↦ (⟨F i, Submodule.subset_span ⟨i, rfl⟩⟩ : Submodule.span 𝕜 (Set.range F))) :=
  isFrame_coe_span rfl

/-- A finite family `F : ι → E` valued in a submodule `W` and spanning `W` forms a frame for
`W`. -/
theorem isFrame_of_mem_of_span_range_eq {W : Submodule 𝕜 E} {F : ι → E}
    (hF : ∀ i, F i ∈ W) (hspan : Submodule.span 𝕜 (Set.range F) = W) :
    IsFrame 𝕜 (fun i ↦ (⟨F i, hF i⟩ : W)) :=
  isFrame_coe_span hspan

/-- The analysis map of any finite frame is injective. -/
theorem IsFrame.injective_analysisMap {F : ι → E} (hF : IsFrame 𝕜 F) :
    Function.Injective (TauCeti.analysisMap 𝕜 F) := by
  obtain ⟨A, _, hAB⟩ := isFrame_iff.mp hF
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hlo := hAB.lower_bound x
  rw [← TauCeti.norm_analysisMap_sq, hx, norm_zero, zero_pow two_ne_zero] at hlo
  have hnx : ‖x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hlo hAB.pos_lower
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnx (sq_nonneg _)))

/-- For any finite frame `F`, the range of its analysis map has dimension `finrank 𝕜 E`. -/
theorem IsFrame.finrank_range_analysisMap {F : ι → E} (hF : IsFrame 𝕜 F) :
    finrank 𝕜 (LinearMap.range (TauCeti.analysisMap 𝕜 F)) = finrank 𝕜 E :=
  LinearMap.finrank_range_of_inj (IsFrame.injective_analysisMap hF)

section FiniteDimensionalMaps

variable [FiniteDimensional 𝕜 E]

/-- In finite dimension, a finite family is a frame if and only if its analysis map is injective. -/
theorem isFrame_iff_injective_analysisMap {F : ι → E} :
    IsFrame 𝕜 F ↔ Function.Injective (TauCeti.analysisMap 𝕜 F) := by
  refine ⟨IsFrame.injective_analysisMap, fun hinj ↦ ?_⟩
  refine isFrame_of_span_range_eq_top_aux ?_
  set W := Submodule.span 𝕜 (Set.range F)
  have horth : Wᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply hinj
    rw [map_zero]
    ext i
    rw [TauCeti.analysisMap_apply]
    exact (Submodule.mem_orthogonal W x).mp hx (F i) (Submodule.subset_span ⟨i, rfl⟩)
  calc W = Wᗮᗮ := W.orthogonal_orthogonal.symm
    _ = (⊥ : Submodule 𝕜 E)ᗮ := by rw [horth]
    _ = ⊤ := Submodule.bot_orthogonal_eq_top

/-- In finite dimension, a finite family is a frame if and only if its synthesis map is
surjective. -/
theorem isFrame_iff_surjective_synthesisMap {F : ι → E} :
    IsFrame 𝕜 F ↔ Function.Surjective (TauCeti.synthesisMap 𝕜 F) := by
  rw [← LinearMap.range_eq_top, TauCeti.range_synthesisMap]
  exact ⟨span_range_eq_top_of_isFrame_aux, isFrame_of_span_range_eq_top_aux⟩

/-- In finite dimension, the synthesis map of a finite frame is surjective. -/
theorem IsFrame.surjective_synthesisMap {F : ι → E} (hF : IsFrame 𝕜 F) :
    Function.Surjective (TauCeti.synthesisMap 𝕜 F) :=
  isFrame_iff_surjective_synthesisMap.mp hF

/-- For a finite frame `F` in a finite-dimensional space `E`, the kernel of the synthesis map has
dimension `Fintype.card ι - finrank 𝕜 E`. -/
theorem IsFrame.finrank_ker_synthesisMap {F : ι → E} (hF : IsFrame 𝕜 F) :
    finrank 𝕜 (LinearMap.ker (TauCeti.synthesisMap 𝕜 F)) = Fintype.card ι - finrank 𝕜 E := by
  have hnull := LinearMap.finrank_range_add_finrank_ker (TauCeti.synthesisMap 𝕜 F)
  have hrange : LinearMap.range (TauCeti.synthesisMap 𝕜 F) = ⊤ :=
    LinearMap.range_eq_top.mpr (IsFrame.surjective_synthesisMap hF)
  rw [hrange, finrank_top, finrank_euclideanSpace] at hnull
  omega

end FiniteDimensionalMaps

end SpanAndMaps

/-! ### Dual Frame Pairs and Parametrization of All Dual Frames -/

section DualFrames

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

private lemma upper_bound_finite_family (Φ : ι → E) (c : ℝ) (hc : 0 < c) :
    0 < max c (∑ i : ι, ‖Φ i‖ ^ 2) ∧
      ∀ x : E, ∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 ≤ max c (∑ i : ι, ‖Φ i‖ ^ 2) * ‖x‖ ^ 2 := by
  refine ⟨lt_of_lt_of_le hc (le_max_left _ _), fun x ↦ ?_⟩
  calc ∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ ^ 2
      ≤ ∑ i : ι, (‖Φ i‖ * ‖x‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (Φ i) x) 2
    _ = (∑ i : ι, ‖Φ i‖ ^ 2) * ‖x‖ ^ 2 := by
        simp_rw [mul_pow, ← Finset.sum_mul]
    _ ≤ max c (∑ i : ι, ‖Φ i‖ ^ 2) * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

private lemma isFrame_of_dual_pair_bounds {F G : ι → E} {B : ℝ} (hB : 0 < B)
    (hF_upper : ∀ x : E, ∑ i : ι, ‖⟪F i, x⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2)
    (hrec : ∀ x : E, ∑ i : ι, ⟪F i, x⟫_𝕜 • G i = x) :
    IsFrame 𝕜 G := by
  have hup := upper_bound_finite_family (𝕜 := 𝕜) G B⁻¹ (inv_pos.mpr hB)
  refine isFrame_iff.mpr ⟨B⁻¹, max B⁻¹ (∑ i : ι, ‖G i‖ ^ 2), inv_pos.mpr hB,
    le_max_left _ _, fun x ↦ ⟨?_, hup.2 x⟩⟩
  by_cases hx : x = 0
  · subst hx; simp
  have hx_pos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  have hnorm_sq : ‖x‖ ^ 2 ≤ ∑ i : ι, ‖⟪F i, x⟫_𝕜‖ * ‖⟪G i, x⟫_𝕜‖ := by
    calc ‖x‖ ^ 2 = RCLike.re ⟪x, x⟫_𝕜 := (inner_self_eq_norm_sq x).symm
      _ = RCLike.re ⟪∑ i : ι, ⟪F i, x⟫_𝕜 • G i, x⟫_𝕜 := by rw [hrec x]
      _ = ∑ i : ι, RCLike.re (starRingEnd 𝕜 ⟪F i, x⟫_𝕜 * ⟪G i, x⟫_𝕜) := by
          simp_rw [sum_inner, inner_smul_left, map_sum]
      _ ≤ ∑ i : ι, ‖starRingEnd 𝕜 ⟪F i, x⟫_𝕜 * ⟪G i, x⟫_𝕜‖ :=
          Finset.sum_le_sum fun i _ ↦ RCLike.re_le_norm _
      _ = ∑ i : ι, ‖⟪F i, x⟫_𝕜‖ * ‖⟪G i, x⟫_𝕜‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, RCLike.norm_conj]
  have hcs : (‖x‖ ^ 2) ^ 2 ≤ (∑ i : ι, ‖⟪F i, x⟫_𝕜‖ ^ 2) * (∑ i : ι, ‖⟪G i, x⟫_𝕜‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ (sq_nonneg ‖x‖) hnorm_sq 2
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ ‖⟪F i, x⟫_𝕜‖) (fun i ↦ ‖⟪G i, x⟫_𝕜‖))
  have hprod : ‖x‖ ^ 2 * ‖x‖ ^ 2 ≤ (B * ‖x‖ ^ 2) * (∑ i : ι, ‖⟪G i, x⟫_𝕜‖ ^ 2) := by
    calc ‖x‖ ^ 2 * ‖x‖ ^ 2 = (‖x‖ ^ 2) ^ 2 := (sq _).symm
      _ ≤ (∑ i : ι, ‖⟪F i, x⟫_𝕜‖ ^ 2) * (∑ i : ι, ‖⟪G i, x⟫_𝕜‖ ^ 2) := hcs
      _ ≤ (B * ‖x‖ ^ 2) * (∑ i : ι, ‖⟪G i, x⟫_𝕜‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (hF_upper x) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hle : ‖x‖ ^ 2 ≤ B * ∑ i : ι, ‖⟪G i, x⟫_𝕜‖ ^ 2 := by
    have h1 : ‖x‖ ^ 2 * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 * (B * ∑ i : ι, ‖⟪G i, x⟫_𝕜‖ ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left h1 hx_pos
  exact (inv_mul_le_iff₀ hB).mpr hle

private lemma forall_sum_inner_smul_comm {F G : ι → E}
    (hrec : ∀ x : E, ∑ i : ι, ⟪F i, x⟫_𝕜 • G i = x) :
    ∀ x : E, ∑ i : ι, ⟪G i, x⟫_𝕜 • F i = x := by
  intro x
  refine ext_inner_right 𝕜 fun y ↦ ?_
  calc ⟪∑ i : ι, ⟪G i, x⟫_𝕜 • F i, y⟫_𝕜
      = ∑ i : ι, starRingEnd 𝕜 ⟪G i, x⟫_𝕜 * ⟪F i, y⟫_𝕜 := by
        simp_rw [sum_inner, inner_smul_left]
    _ = ∑ i : ι, ⟪F i, y⟫_𝕜 * ⟪x, G i⟫_𝕜 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_conj_symm, mul_comm]
    _ = ⟪x, ∑ i : ι, ⟪F i, y⟫_𝕜 • G i⟫_𝕜 := by
        simp_rw [inner_sum, inner_smul_right]
    _ = ⟪x, y⟫_𝕜 := by rw [hrec y]

variable (𝕜) in
/-- Two finite families `F, G : ι → E` form a dual frame pair if `G` is a frame and both mixed
reconstruction identities `∑ i, ⟪F i, x⟫_𝕜 • G i = x` and `∑ i, ⟪G i, x⟫_𝕜 • F i = x` hold for
every `x : E`. -/
def IsDualFrame (F G : ι → E) : Prop :=
  IsFrame 𝕜 G ∧ (∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • G i = x) ∧ (∀ x : E, ∑ i, ⟪G i, x⟫_𝕜 • F i = x)

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.IsDualFrame`. -/
theorem isDualFrame_def (F G : ι → E) :
    IsDualFrame 𝕜 F G =
      (IsFrame 𝕜 G ∧ (∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • G i = x) ∧
        (∀ x : E, ∑ i, ⟪G i, x⟫_𝕜 • F i = x)) := rfl

/-- Characterization of `FiniteFrame.IsDualFrame`. -/
@[simp, grind =]
theorem isDualFrame_iff {F G : ι → E} :
    IsDualFrame 𝕜 F G ↔
      IsFrame 𝕜 G ∧ (∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • G i = x) ∧
        (∀ x : E, ∑ i, ⟪G i, x⟫_𝕜 • F i = x) := Iff.rfl

/-- The second family in a dual frame pair is a frame. -/
theorem IsDualFrame.isFrame_right {F G : ι → E} (h : IsDualFrame 𝕜 F G) : IsFrame 𝕜 G := h.1

/-- First mixed reconstruction formula `∑ i, ⟪F i, x⟫_𝕜 • G i = x` for a dual frame pair. -/
theorem IsDualFrame.sum_inner_smul_left {F G : ι → E} (h : IsDualFrame 𝕜 F G) (x : E) :
    ∑ i, ⟪F i, x⟫_𝕜 • G i = x := h.2.1 x

/-- Second mixed reconstruction formula `∑ i, ⟪G i, x⟫_𝕜 • F i = x` for a dual frame pair. -/
theorem IsDualFrame.sum_inner_smul_right {F G : ι → E} (h : IsDualFrame 𝕜 F G) (x : E) :
    ∑ i, ⟪G i, x⟫_𝕜 • F i = x := h.2.2 x

/-- The first family in a dual frame pair is automatically a frame. -/
theorem IsDualFrame.isFrame_left {F G : ι → E} (h : IsDualFrame 𝕜 F G) : IsFrame 𝕜 F := by
  obtain ⟨_, B, hBG⟩ := isFrame_iff.mp h.isFrame_right
  exact isFrame_of_dual_pair_bounds hBG.pos_upper hBG.upper_bound h.sum_inner_smul_right

/-- Symmetry of dual frame pairs: if `G` is a dual frame of `F`, then `F` is a dual frame of `G`. -/
theorem IsDualFrame.symm {F G : ι → E} (h : IsDualFrame 𝕜 F G) : IsDualFrame 𝕜 G F :=
  ⟨h.isFrame_left, h.sum_inner_smul_right, h.sum_inner_smul_left⟩

/-- Commutativity of `FiniteFrame.IsDualFrame`. -/
theorem isDualFrame_comm {F G : ι → E} : IsDualFrame 𝕜 F G ↔ IsDualFrame 𝕜 G F :=
  ⟨IsDualFrame.symm, IsDualFrame.symm⟩

/-- Operator form `TauCeti.synthesisMap 𝕜 G ∘ₗ TauCeti.analysisMap 𝕜 F = LinearMap.id` of a dual
frame pair. -/
theorem IsDualFrame.synthesis_comp_analysis_eq_id {F G : ι → E} (h : IsDualFrame 𝕜 F G) :
    TauCeti.synthesisMap 𝕜 G ∘ₗ TauCeti.analysisMap 𝕜 F = LinearMap.id := by
  ext x
  simpa [TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply] using h.sum_inner_smul_left x

/-- Transposed operator form `TauCeti.synthesisMap 𝕜 F ∘ₗ TauCeti.analysisMap 𝕜 G = LinearMap.id`
of a dual frame pair. -/
theorem IsDualFrame.synthesis_left_comp_analysis_right_eq_id {F G : ι → E}
    (h : IsDualFrame 𝕜 F G) :
    TauCeti.synthesisMap 𝕜 F ∘ₗ TauCeti.analysisMap 𝕜 G = LinearMap.id :=
  h.symm.synthesis_comp_analysis_eq_id

/-- If `F` is a frame and `∑ i, ⟪F i, x⟫_𝕜 • G i = x` for every `x : E`, then `G` is automatically
a dual frame of `F`. -/
theorem isDualFrame_of_forall_sum_inner_smul {F G : ι → E} (hF : IsFrame 𝕜 F)
    (hrec : ∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • G i = x) : IsDualFrame 𝕜 F G := by
  obtain ⟨_, B, hBF⟩ := isFrame_iff.mp hF
  exact ⟨isFrame_of_dual_pair_bounds hBF.pos_upper hBF.upper_bound hrec, hrec,
    forall_sum_inner_smul_comm hrec⟩

/-- Operator characterization of dual frame pairs: `IsDualFrame 𝕜 F G` holds if and only if
`TauCeti.synthesisMap 𝕜 G ∘ₗ TauCeti.analysisMap 𝕜 F = LinearMap.id`. -/
theorem isDualFrame_iff_synthesis_comp_analysis {F G : ι → E} :
    IsDualFrame 𝕜 F G ↔ TauCeti.synthesisMap 𝕜 G ∘ₗ TauCeti.analysisMap 𝕜 F = LinearMap.id := by
  refine ⟨IsDualFrame.synthesis_comp_analysis_eq_id, fun hcomp ↦ ?_⟩
  have hrec : ∀ x : E, ∑ i : ι, ⟪F i, x⟫_𝕜 • G i = x := fun x ↦ by
    have hx := LinearMap.congr_fun hcomp x
    simpa [TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply] using hx
  have hup := upper_bound_finite_family (𝕜 := 𝕜) F 1 zero_lt_one
  exact ⟨isFrame_of_dual_pair_bounds hup.1 hup.2 hrec, hrec, forall_sum_inner_smul_comm hrec⟩

/-- Dual frame pairs are preserved by any linear isometric equivalence `U : E ≃ₗᵢ[𝕜] E'`. -/
theorem IsDualFrame.map_linearIsometryEquiv {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace 𝕜 E'] {F G : ι → E} (h : IsDualFrame 𝕜 F G) (U : E ≃ₗᵢ[𝕜] E') :
    IsDualFrame 𝕜 (fun i ↦ U (F i)) (fun i ↦ U (G i)) := by
  rw [isDualFrame_iff_synthesis_comp_analysis]
  ext y
  simp only [LinearMap.comp_apply, LinearMap.id_apply, TauCeti.synthesisMap_apply,
    TauCeti.analysisMap_apply]
  calc ∑ i : ι, ⟪U (F i), y⟫_𝕜 • U (G i)
      = U (∑ i : ι, ⟪F i, U.symm y⟫_𝕜 • G i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, ← U.inner_map_map (F i) (U.symm y), U.apply_symm_apply]
    _ = U (U.symm y) := by rw [h.sum_inner_smul_left]
    _ = y := U.apply_symm_apply y

/-- For any finite frame `F`, its canonical dual `FiniteFrame.canonicalDual 𝕜 F` is a dual frame
of `F`. -/
theorem isDualFrame_canonicalDual [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] {F : ι → E} (hF : IsFrame 𝕜 F) :
    IsDualFrame 𝕜 F (canonicalDual 𝕜 F) :=
  ⟨hF.isFrame_canonicalDual, hF.sum_inner_smul_canonicalDual, hF.sum_canonicalDual_inner_smul⟩

/-- Every finite frame in a finite-dimensional inner product space admits a dual frame. -/
theorem IsFrame.exists_isDualFrame [FiniteDimensional 𝕜 E] {F : ι → E} (hF : IsFrame 𝕜 F) :
    ∃ G : ι → E, IsDualFrame 𝕜 F G := by
  have hinj : Function.Injective (TauCeti.frameOperator 𝕜 F) := by
    intro x y hxy
    have h0 : TauCeti.frameOperator 𝕜 F (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have h1 : RCLike.re ⟪TauCeti.frameOperator 𝕜 F (x - y), x - y⟫_𝕜 = 0 := by
      rw [h0, inner_zero_left, map_zero]
    rw [TauCeti.re_inner_frameOperator_apply_self, ← TauCeti.norm_analysisMap_sq,
      sq_eq_zero_iff, norm_eq_zero] at h1
    exact sub_eq_zero.mp (IsFrame.injective_analysisMap hF (by rw [h1, map_zero]))
  have hbij : Function.Bijective (TauCeti.frameOperator 𝕜 F) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let S_eq : E ≃ₗ[𝕜] E := LinearEquiv.ofBijective (TauCeti.frameOperator 𝕜 F) hbij
  refine ⟨fun i ↦ S_eq.symm (F i), isDualFrame_of_forall_sum_inner_smul hF fun x ↦ ?_⟩
  calc ∑ i : ι, ⟪F i, x⟫_𝕜 • S_eq.symm (F i)
      = S_eq.symm (∑ i : ι, ⟪F i, x⟫_𝕜 • F i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul]
    _ = S_eq.symm (S_eq x) := by
        congr 1
        exact (TauCeti.frameOperator_apply F x).symm
    _ = x := S_eq.symm_apply_apply x

/-- Symmetry of vanishing mixed synthesis-analysis composition:
`TauCeti.synthesisMap 𝕜 U ∘ₗ TauCeti.analysisMap 𝕜 F = 0 ↔
  TauCeti.synthesisMap 𝕜 F ∘ₗ TauCeti.analysisMap 𝕜 U = 0`. -/
theorem synthesis_comp_analysis_eq_zero_comm {F U : ι → E} :
    TauCeti.synthesisMap 𝕜 U ∘ₗ TauCeti.analysisMap 𝕜 F = 0 ↔
      TauCeti.synthesisMap 𝕜 F ∘ₗ TauCeti.analysisMap 𝕜 U = 0 := by
  have hdir : ∀ {A B : ι → E},
      TauCeti.synthesisMap 𝕜 B ∘ₗ TauCeti.analysisMap 𝕜 A = 0 →
        TauCeti.synthesisMap 𝕜 A ∘ₗ TauCeti.analysisMap 𝕜 B = 0 := by
    intro A B hAB
    ext x
    rw [LinearMap.zero_apply]
    refine ext_inner_right 𝕜 fun y ↦ ?_
    rw [inner_zero_left, LinearMap.comp_apply, TauCeti.synthesisMap_apply]
    simp_rw [TauCeti.analysisMap_apply, sum_inner, inner_smul_left]
    have hABy : ∑ i : ι, ⟪A i, y⟫_𝕜 • B i = 0 := by
      have hy := LinearMap.congr_fun hAB y
      simpa [TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply] using hy
    calc ∑ i : ι, starRingEnd 𝕜 ⟪B i, x⟫_𝕜 * ⟪A i, y⟫_𝕜
        = ∑ i : ι, ⟪A i, y⟫_𝕜 * ⟪x, B i⟫_𝕜 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_conj_symm, mul_comm]
      _ = ⟪x, ∑ i : ι, ⟪A i, y⟫_𝕜 • B i⟫_𝕜 := by
          simp_rw [inner_sum, inner_smul_right]
      _ = 0 := by rw [hABy, inner_zero_right]
  exact ⟨hdir, hdir⟩

/-- Pointwise sum characterization of `TauCeti.synthesisMap 𝕜 U ∘ₗ TauCeti.analysisMap 𝕜 F = 0`.
-/
theorem synthesis_comp_analysis_eq_zero_iff_forall_sum {F U : ι → E} :
    TauCeti.synthesisMap 𝕜 U ∘ₗ TauCeti.analysisMap 𝕜 F = 0 ↔
      ∀ f : E, ∑ i : ι, ⟪F i, f⟫_𝕜 • U i = 0 ∧ ∑ i : ι, ⟪U i, f⟫_𝕜 • F i = 0 := by
  refine ⟨fun h f ↦ ⟨?_, ?_⟩, fun h ↦ ?_⟩
  · have hf := LinearMap.congr_fun h f
    simpa [TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply] using hf
  · have hf := LinearMap.congr_fun (synthesis_comp_analysis_eq_zero_comm.mp h) f
    simpa [TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply] using hf
  · ext f
    simpa [TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply] using (h f).1

section Parametrization

variable [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- Characterization of all dual frames of `F`: `G` is a dual frame of `F` if and only if
`G = canonicalDual 𝕜 F + U` for some family `U` satisfying
`TauCeti.synthesisMap 𝕜 U ∘ₗ TauCeti.analysisMap 𝕜 F = 0`. -/
theorem isDualFrame_iff_canonicalDual_add {F G : ι → E} (hF : IsFrame 𝕜 F) :
    IsDualFrame 𝕜 F G ↔
      ∃ U : ι → E, G = canonicalDual 𝕜 F + U ∧
        TauCeti.synthesisMap 𝕜 U ∘ₗ TauCeti.analysisMap 𝕜 F = 0 := by
  refine ⟨fun hG ↦ ⟨G - canonicalDual 𝕜 F, (add_sub_cancel _ _).symm, ?_⟩, ?_⟩
  · ext x
    simp only [LinearMap.comp_apply, TauCeti.synthesisMap_apply, TauCeti.analysisMap_apply,
      Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, hG.sum_inner_smul_left x,
      hF.sum_inner_smul_canonicalDual x, sub_self, LinearMap.zero_apply]
  · rintro ⟨U, rfl, hU⟩
    refine isDualFrame_of_forall_sum_inner_smul hF fun x ↦ ?_
    have hUx : ∑ i : ι, ⟪F i, x⟫_𝕜 • U i = 0 :=
      (synthesis_comp_analysis_eq_zero_iff_forall_sum.mp hU x).1
    simp_rw [Pi.add_apply, smul_add, Finset.sum_add_distrib,
      hF.sum_inner_smul_canonicalDual x, hUx, add_zero]

/-- Sum-form characterization of all dual frames of `F`: `G` is a dual frame of `F` if and only if
`G = canonicalDual 𝕜 F + U` where `∑ i, ⟪F i, f⟫_𝕜 • U i = 0` and
`∑ i, ⟪U i, f⟫_𝕜 • F i = 0` for all `f : E`. -/
theorem isDualFrame_iff_canonicalDual_add_sum {F G : ι → E} (hF : IsFrame 𝕜 F) :
    IsDualFrame 𝕜 F G ↔
      ∃ U : ι → E, G = canonicalDual 𝕜 F + U ∧
        ∀ f : E, ∑ i : ι, ⟪F i, f⟫_𝕜 • U i = 0 ∧ ∑ i : ι, ⟪U i, f⟫_𝕜 • F i = 0 := by
  simp_rw [isDualFrame_iff_canonicalDual_add hF, synthesis_comp_analysis_eq_zero_iff_forall_sum]

end Parametrization

/-- When `0 < finrank 𝕜 E < Fintype.card ι`, a finite frame `F : ι → E` admits infinitely many
distinct dual frames. -/
theorem infinite_dualFrames_of_card_gt_finrank [FiniteDimensional 𝕜 E] {F : ι → E}
    (hF : IsFrame 𝕜 F) (hpos : 0 < finrank 𝕜 E) (hlt : finrank 𝕜 E < Fintype.card ι) :
    {G : ι → E | IsDualFrame 𝕜 F G}.Infinite := by
  obtain ⟨G₀, hG₀⟩ := IsFrame.exists_isDualFrame hF
  set R := LinearMap.range (TauCeti.analysisMap 𝕜 F)
  have hR_lt : R < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hrk := IsFrame.finrank_range_analysisMap hF
    change finrank 𝕜 R = finrank 𝕜 E at hrk
    rw [htop, finrank_top, finrank_euclideanSpace] at hrk
    omega
  have hR_orth : Rᗮ ≠ ⊥ := by
    intro hbot
    have htop : R = ⊤ := by
      calc R = Rᗮᗮ := R.orthogonal_orthogonal.symm
        _ = (⊥ : Submodule 𝕜 (EuclideanSpace 𝕜 ι))ᗮ := by rw [hbot]
        _ = ⊤ := Submodule.bot_orthogonal_eq_top
    exact hR_lt.ne htop
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR_orth
  have hv_coord : ∃ i₀ : ι, v i₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hv_ne (PiLp.ext hzero)
  obtain ⟨i₀, hi₀⟩ := hv_coord
  have hnt : Nontrivial E := Module.finrank_pos_iff.mp hpos
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  let U : 𝕜 → ι → E := fun c i ↦ (c * star (v i)) • e₀
  have hU_zero : ∀ c : 𝕜, ∀ x : E, ∑ i : ι, ⟪F i, x⟫_𝕜 • U c i = 0 := by
    intro c x
    have hvx : ⟪v, TauCeti.analysisMap 𝕜 F x⟫_𝕜 = 0 := by
      rw [← inner_conj_symm,
        (Submodule.mem_orthogonal R v).mp hv_mem (TauCeti.analysisMap 𝕜 F x) ⟨x, rfl⟩,
        map_zero]
    have hsum_coef : ∑ i : ι, ⟪F i, x⟫_𝕜 * star (v i) = 0 := by
      simpa [PiLp.inner_apply, TauCeti.analysisMap_apply, RCLike.inner_apply, mul_comm] using hvx
    calc ∑ i : ι, ⟪F i, x⟫_𝕜 • U c i
        = (c * ∑ i : ι, ⟪F i, x⟫_𝕜 * star (v i)) • e₀ := by
          rw [Finset.mul_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [U, smul_smul]
          congr 1
          ring
      _ = 0 := by rw [hsum_coef, mul_zero, zero_smul]
  refine Set.infinite_of_injective_forall_mem (f := fun c ↦ G₀ + U c) ?_ fun c ↦ ?_
  · intro c₁ c₂ heq
    have hUeq : U c₁ = U c₂ := add_left_cancel heq
    have hi := congrFun hUeq i₀
    have hcoef := smul_left_injective 𝕜 he₀ hi
    exact mul_right_cancel₀ (star_ne_zero.mpr hi₀) hcoef
  · refine isDualFrame_of_forall_sum_inner_smul hF fun x ↦ ?_
    simp_rw [Pi.add_apply, smul_add, Finset.sum_add_distrib, hG₀.sum_inner_smul_left x,
      hU_zero c x, add_zero]

/-- Nontrivial-space variant of `FiniteFrame.infinite_dualFrames_of_card_gt_finrank`. -/
theorem IsFrame.infinite_dualFrames [FiniteDimensional 𝕜 E] [Nontrivial E] {F : ι → E}
    (hF : IsFrame 𝕜 F) (hlt : finrank 𝕜 E < Fintype.card ι) :
    {G : ι → E | IsDualFrame 𝕜 F G}.Infinite :=
  infinite_dualFrames_of_card_gt_finrank hF Module.finrank_pos hlt

end DualFrames

/-! ### Vanishing `A`-Moments and Dilations -/

section VanishingMoments

section Algebraic

variable {𝕜 E ι κ : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- A finite family `g : ι → E` has vanishing `A`-moment for a matrix `A : Matrix κ ι 𝕜` if every
`A`-weighted linear combination `∑ j, A i j • g j` vanishes. -/
def HasVanishingAMoment (A : Matrix κ ι 𝕜) (g : ι → E) : Prop :=
  ∀ i : κ, ∑ j : ι, A i j • g j = 0

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.HasVanishingAMoment`. -/
theorem hasVanishingAMoment_def (A : Matrix κ ι 𝕜) (g : ι → E) :
    HasVanishingAMoment 𝕜 A g = (∀ i : κ, ∑ j : ι, A i j • g j = 0) := rfl

/-- Characterization of `FiniteFrame.HasVanishingAMoment`. -/
@[simp, grind =]
theorem hasVanishingAMoment_iff {A : Matrix κ ι 𝕜} {g : ι → E} :
    HasVanishingAMoment 𝕜 A g ↔ ∀ i : κ, ∑ j : ι, A i j • g j = 0 := Iff.rfl

/-- The zero family has vanishing `A`-moment for every matrix `A`. -/
theorem hasVanishingAMoment_zero (A : Matrix κ ι 𝕜) :
    HasVanishingAMoment 𝕜 A (0 : ι → E) := fun _ ↦ by simp

/-- Vanishing `A`-moments are preserved by left multiplication of `A` by any matrix `B`. -/
theorem HasVanishingAMoment.mul_left {κ' : Type*} {B : Matrix κ' κ 𝕜} {A : Matrix κ ι 𝕜}
    {g : ι → E} [Fintype κ] (hg : HasVanishingAMoment 𝕜 A g) :
    HasVanishingAMoment 𝕜 (B * A) g := by
  intro i'
  simp_rw [Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  calc ∑ j : ι, (B i' k * A k j) • g j
      = B i' k • ∑ j : ι, A k j • g j := by simp_rw [mul_smul, Finset.smul_sum]
    _ = 0 := by rw [hg k, smul_zero]

/-- Vanishing `A`-moments are preserved by any `𝕜`-linear map. -/
theorem hasVanishingAMoment_map_linearMap {F : Type*} [AddCommMonoid F] [Module 𝕜 F]
    {A : Matrix κ ι 𝕜} {g : ι → E} (hg : HasVanishingAMoment 𝕜 A g) (T : E →ₗ[𝕜] F) :
    HasVanishingAMoment 𝕜 A (fun j ↦ T (g j)) := by
  intro i
  calc ∑ j : ι, A i j • T (g j)
      = T (∑ j : ι, A i j • g j) := by rw [map_sum]; simp only [map_smul]
    _ = 0 := by rw [hg i, map_zero]

end Algebraic

section InnerProductMoments

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- Synthesis-map characterization of vanishing `A`-moments: `g` has vanishing `A`-moment if and
only if every row of `A` lies in the kernel of `TauCeti.synthesisMap 𝕜 g`. -/
theorem hasVanishingAMoment_iff_synthesisMap {A : Matrix κ ι 𝕜} {g : ι → E} :
    HasVanishingAMoment 𝕜 A g ↔
      ∀ i : κ, TauCeti.synthesisMap 𝕜 g (WithLp.toLp 2 (A i)) = 0 := by
  simp only [hasVanishingAMoment_iff, TauCeti.synthesisMap_apply]

/-- Analysis-map characterization of vanishing `A`-moments: `g` has vanishing `A`-moment if and
only if `(A.map star) *ᵥ (TauCeti.analysisMap 𝕜 g x) = 0` for all `x : E`. -/
theorem hasVanishingAMoment_iff_analysisMap_map_star {A : Matrix κ ι 𝕜} {g : ι → E} :
    HasVanishingAMoment 𝕜 A g ↔
      ∀ x : E, (A.map star) *ᵥ (TauCeti.analysisMap 𝕜 g x) = 0 := by
  have hid : ∀ (i : κ) (x : E),
      ((A.map star) *ᵥ (TauCeti.analysisMap 𝕜 g x)) i = ⟪∑ j : ι, A i j • g j, x⟫_𝕜 := by
    intro i x
    rw [Matrix.mulVec, dotProduct, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.map_apply, TauCeti.analysisMap_apply, inner_smul_left, RCLike.star_def]
  refine ⟨fun hg x ↦ ?_, fun h i ↦ ?_⟩
  · ext i
    rw [hid i x, hg i, inner_zero_left, Pi.zero_apply]
  · refine ext_inner_right 𝕜 fun x ↦ ?_
    rw [← hid i x, h x, Pi.zero_apply, inner_zero_left]

variable (𝕜) in
/-- Literal matrix-vector vanishing `A`-moment condition: `A *ᵥ (fun j ↦ ⟪g j, f⟫_𝕜) = 0` for
every `f : E`. -/
def HasVanishingAMomentLiteral (A : Matrix κ ι 𝕜) (g : ι → E) : Prop :=
  ∀ f : E, A *ᵥ (fun j ↦ ⟪g j, f⟫_𝕜) = 0

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.HasVanishingAMomentLiteral`. -/
theorem hasVanishingAMomentLiteral_def (A : Matrix κ ι 𝕜) (g : ι → E) :
    HasVanishingAMomentLiteral 𝕜 A g = (∀ f : E, A *ᵥ (fun j ↦ ⟪g j, f⟫_𝕜) = 0) := rfl

/-- Characterization of `FiniteFrame.HasVanishingAMomentLiteral`. -/
@[simp, grind =]
theorem hasVanishingAMomentLiteral_iff {A : Matrix κ ι 𝕜} {g : ι → E} :
    HasVanishingAMomentLiteral 𝕜 A g ↔ ∀ f : E, A *ᵥ (fun j ↦ ⟪g j, f⟫_𝕜) = 0 := Iff.rfl

/-- Over `RCLike 𝕜`, the literal matrix-vector condition `A *ᵥ (fun j ↦ ⟪g j, f⟫_𝕜) = 0` is
equivalent to `HasVanishingAMoment 𝕜 (A.map star) g`. -/
theorem hasVanishingAMomentLiteral_iff_conj {A : Matrix κ ι 𝕜} {g : ι → E} :
    HasVanishingAMomentLiteral 𝕜 A g ↔ HasVanishingAMoment 𝕜 (A.map star) g := by
  have hstar : (A.map star).map star = A := by
    ext i j
    simp
  rw [hasVanishingAMomentLiteral_iff, hasVanishingAMoment_iff_analysisMap_map_star, hstar]
  have hfun : ∀ x : E, (TauCeti.analysisMap 𝕜 g x).ofLp = fun j ↦ ⟪g j, x⟫_𝕜 := fun x ↦
    funext (TauCeti.analysisMap_apply g x)
  simp_rw [hfun]

/-- When `A` is real-valued (`A.map star = A`), the literal matrix-vector condition coincides with
`HasVanishingAMoment 𝕜 A g`. -/
theorem hasVanishingAMomentLiteral_iff_hasVanishingAMoment_of_isReal {A : Matrix κ ι 𝕜}
    (hA : A.map star = A) {g : ι → E} :
    HasVanishingAMomentLiteral 𝕜 A g ↔ HasVanishingAMoment 𝕜 A g := by
  rw [hasVanishingAMomentLiteral_iff_conj, hA]

/-- Over `ℝ`, the literal matrix-vector vanishing moment condition always coincides with
`HasVanishingAMoment ℝ A g`. -/
theorem hasVanishingAMomentLiteral_real_iff {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] {A : Matrix κ ι ℝ} {g : ι → E'} :
    HasVanishingAMomentLiteral ℝ A g ↔ HasVanishingAMoment ℝ A g :=
  hasVanishingAMomentLiteral_iff_hasVanishingAMoment_of_isReal (by ext i j; simp)

variable (𝕜) in
/-- A family `F : ι → E` has the vanishing `A`-moment dilation property if there exists a family
`H : ι → E` orthogonal to `F` in the sense `TauCeti.synthesisMap 𝕜 F ∘ₗ TauCeti.analysisMap 𝕜 H = 0`
such that `F + H` has vanishing `A`-moment. -/
def HasVanishingAMomentDilation (A : Matrix κ ι 𝕜) (F : ι → E) : Prop :=
  ∃ H : ι → E, TauCeti.synthesisMap 𝕜 F ∘ₗ TauCeti.analysisMap 𝕜 H = 0 ∧
    HasVanishingAMoment 𝕜 A (F + H)

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.HasVanishingAMomentDilation`. -/
theorem hasVanishingAMomentDilation_def (A : Matrix κ ι 𝕜) (F : ι → E) :
    HasVanishingAMomentDilation 𝕜 A F =
      (∃ H : ι → E, TauCeti.synthesisMap 𝕜 F ∘ₗ TauCeti.analysisMap 𝕜 H = 0 ∧
        HasVanishingAMoment 𝕜 A (F + H)) := rfl

/-- Characterization of `FiniteFrame.HasVanishingAMomentDilation`. -/
@[simp, grind =]
theorem hasVanishingAMomentDilation_iff {A : Matrix κ ι 𝕜} {F : ι → E} :
    HasVanishingAMomentDilation 𝕜 A F ↔
      ∃ H : ι → E, TauCeti.synthesisMap 𝕜 F ∘ₗ TauCeti.analysisMap 𝕜 H = 0 ∧
        HasVanishingAMoment 𝕜 A (F + H) := Iff.rfl

/-- Any family that already has vanishing `A`-moment trivially admits a vanishing `A`-moment
dilation (with `H = 0`). -/
theorem HasVanishingAMoment.hasVanishingAMomentDilation {A : Matrix κ ι 𝕜} {F : ι → E}
    (hF : HasVanishingAMoment 𝕜 A F) : HasVanishingAMomentDilation 𝕜 A F := by
  refine ⟨0, ?_, by simpa using hF⟩
  ext x
  simp [TauCeti.analysisMap_apply]

/-- Concrete counterexample over `ℂ` (`N = 2`, `ℋ₁ = ℂ`): for `g = ![1, I]` and
`A = !![I, 1]`, `g` is a frame satisfying the literal matrix-vector condition
`A *ᵥ (fun j ↦ ⟪g j, f⟫_ℂ) = 0` for all `f : ℂ` (`HasVanishingAMomentLiteral ℂ A g`), yet
`I • 1 + 1 • I = 2 * I ≠ 0`, so `¬ HasVanishingAMoment ℂ A g`. -/
theorem hasVanishingAMomentLiteral_complex_counterexample :
    let g : Fin 2 → ℂ := ![(1 : ℂ), Complex.I]
    let A : Matrix (Fin 1) (Fin 2) ℂ := ![![Complex.I, (1 : ℂ)]]
    IsFrame ℂ g ∧ HasVanishingAMomentLiteral ℂ A g ∧ ¬ HasVanishingAMoment ℂ A g := by
  dsimp only
  refine ⟨⟨2, 2, by norm_num, by norm_num, fun f ↦ ?_⟩, fun f ↦ ?_, fun h ↦ ?_⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      map_one, mul_one, norm_one, Complex.conj_I, norm_mul, norm_neg, Complex.norm_I]
    constructor <;> linarith [sq_nonneg ‖f‖]
  · ext i
    fin_cases i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, map_one,
      Complex.conj_I, Pi.zero_apply]
    ring
  · have h0 := h 0
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, mul_one, one_mul] at h0
    have hI : Complex.I = 0 := by
      have : (2 : ℂ) * Complex.I = 0 := by linear_combination h0
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    exact Complex.I_ne_zero hI

end InnerProductMoments

end VanishingMoments

/-! ### Frame Equivalence -/

section Equivalence

section GeneralEquivalence

variable {𝕜 E E' ι : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [AddCommMonoid E'] [Module 𝕜 E']

variable (𝕜) in
/-- Two indexed families `F : ι → E` and `G : ι → E'` are equivalent frames if there exists a
`𝕜`-linear equivalence `T : E ≃ₗ[𝕜] E'` satisfying `T (F i) = G i` for every `i`. -/
def AreEquivalentFrames (F : ι → E) (G : ι → E') : Prop :=
  ∃ T : E ≃ₗ[𝕜] E', ∀ i : ι, T (F i) = G i

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.AreEquivalentFrames`. -/
theorem areEquivalentFrames_def (F : ι → E) (G : ι → E') :
    AreEquivalentFrames 𝕜 F G = (∃ T : E ≃ₗ[𝕜] E', ∀ i : ι, T (F i) = G i) := rfl

/-- Characterization of `FiniteFrame.AreEquivalentFrames`. -/
@[simp, grind =]
theorem areEquivalentFrames_iff {F : ι → E} {G : ι → E'} :
    AreEquivalentFrames 𝕜 F G ↔ ∃ T : E ≃ₗ[𝕜] E', ∀ i : ι, T (F i) = G i := Iff.rfl

variable (𝕜) in
/-- Same-space specialization of `FiniteFrame.AreEquivalentFrames`. -/
def AreSelfEquivalentFrames (F G : ι → E) : Prop :=
  AreEquivalentFrames 𝕜 F G

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.AreSelfEquivalentFrames`. -/
theorem areSelfEquivalentFrames_def (F G : ι → E) :
    AreSelfEquivalentFrames 𝕜 F G = AreEquivalentFrames 𝕜 F G := rfl

/-- Characterization of `FiniteFrame.AreSelfEquivalentFrames`. -/
@[simp, grind =]
theorem areSelfEquivalentFrames_iff {F G : ι → E} :
    AreSelfEquivalentFrames 𝕜 F G ↔ ∃ T : E ≃ₗ[𝕜] E, ∀ i : ι, T (F i) = G i := Iff.rfl

/-- Equivalence between `AreSelfEquivalentFrames` and `AreEquivalentFrames` on the same space. -/
theorem areSelfEquivalentFrames_iff_areEquivalentFrames {F G : ι → E} :
    AreSelfEquivalentFrames 𝕜 F G ↔ AreEquivalentFrames 𝕜 F G := Iff.rfl

end GeneralEquivalence

section EquivalenceProperties

variable {𝕜 E E' E'' ι : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [AddCommMonoid E'] [Module 𝕜 E'] [AddCommMonoid E''] [Module 𝕜 E'']

/-- Reflexivity of `FiniteFrame.AreEquivalentFrames`. -/
theorem AreEquivalentFrames.refl (F : ι → E) : AreEquivalentFrames 𝕜 F F :=
  ⟨LinearEquiv.refl 𝕜 E, fun _ ↦ rfl⟩

/-- Symmetry of `FiniteFrame.AreEquivalentFrames`. -/
theorem AreEquivalentFrames.symm {F : ι → E} {G : ι → E'}
    (h : AreEquivalentFrames 𝕜 F G) : AreEquivalentFrames 𝕜 G F := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T.symm, fun i ↦ T.symm_apply_eq.mpr (hT i).symm⟩

/-- Transitivity of `FiniteFrame.AreEquivalentFrames`. -/
theorem AreEquivalentFrames.trans {F : ι → E} {G : ι → E'} {H : ι → E''}
    (h₁ : AreEquivalentFrames 𝕜 F G) (h₂ : AreEquivalentFrames 𝕜 G H) :
    AreEquivalentFrames 𝕜 F H := by
  obtain ⟨T₁, hT₁⟩ := h₁
  obtain ⟨T₂, hT₂⟩ := h₂
  exact ⟨T₁.trans T₂, fun i ↦ by simp [hT₁ i, hT₂ i]⟩

/-- Specialization of `AreEquivalentFrames` on a single space `E` to linear automorphisms
`E ≃ₗ[𝕜] E`. -/
theorem areEquivalentFrames_iff_exists_selfLinearEquiv {F G : ι → E} :
    AreEquivalentFrames 𝕜 F G ↔ ∃ T : E ≃ₗ[𝕜] E, ∀ i : ι, T (F i) = G i := Iff.rfl

end EquivalenceProperties

section FrameEquivalenceHilbert

variable {𝕜 E E' ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']

/-- In a finite-dimensional space `E`, two spanning families `F, G : ι → E` are equivalent if and
only if some `𝕜`-linear endomorphism `T : E →ₗ[𝕜] E` maps `F i` to `G i` for all `i`. -/
theorem areEquivalentFrames_iff_exists_linearMap_of_span [FiniteDimensional 𝕜 E] {F G : ι → E}
    (hG : Submodule.span 𝕜 (Set.range G) = ⊤) :
    AreEquivalentFrames 𝕜 F G ↔ ∃ T : E →ₗ[𝕜] E, ∀ i : ι, T (F i) = G i := by
  refine ⟨fun ⟨T, hT⟩ ↦ ⟨T.toLinearMap, hT⟩, fun ⟨T, hT⟩ ↦ ?_⟩
  have hrange : LinearMap.range T = ⊤ := by
    rw [eq_top_iff, ← hG, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨F i, hT i⟩
  have hsurj : Function.Surjective T := LinearMap.range_eq_top.mp hrange
  have hbij : Function.Bijective T :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
  exact ⟨LinearEquiv.ofBijective T hbij, hT⟩

/-- A linear isometric equivalence preserves the Gram matrix. -/
theorem gram_eq_of_linearIsometryEquiv {F : ι → E} {G : ι → E'} (U : E ≃ₗᵢ[𝕜] E')
    (hU : ∀ i : ι, U (F i) = G i) :
    Matrix.gram 𝕜 F = Matrix.gram 𝕜 G := by
  ext i j
  rw [Matrix.gram_apply, Matrix.gram_apply, ← hU i, ← hU j, U.inner_map_map]

/-- Two spanning families with equal Gram matrices are linearly isometrically equivalent. -/
theorem exists_linearIsometryEquiv_of_gram_eq {F : ι → E} {G : ι → E'}
    (hF : Submodule.span 𝕜 (Set.range F) = ⊤) (hG : Submodule.span 𝕜 (Set.range G) = ⊤)
    (hgram : Matrix.gram 𝕜 F = Matrix.gram 𝕜 G) :
    ∃ U : E ≃ₗᵢ[𝕜] E', ∀ i : ι, U (F i) = G i := by
  classical
  let sF : (ι →₀ 𝕜) →ₗ[𝕜] E := Finsupp.linearCombination 𝕜 F
  let sG : (ι →₀ 𝕜) →ₗ[𝕜] E' := Finsupp.linearCombination 𝕜 G
  have hsF : Function.Surjective sF := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, hF]
  have hsG : Function.Surjective sG := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, hG]
  have hnorm_eq : ∀ c : ι →₀ 𝕜, ‖sG c‖ = ‖sF c‖ := by
    intro c
    have hnormF : (‖sF c‖ ^ 2 : 𝕜) =
        ∑ i ∈ c.support, ∑ j ∈ c.support, starRingEnd 𝕜 (c i) * Matrix.gram 𝕜 F i j * c j := by
      rw [← inner_self_eq_norm_sq_to_K, Finsupp.linearCombination_apply, Finsupp.sum]
      simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Matrix.gram_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hnormG : (‖sG c‖ ^ 2 : 𝕜) =
        ∑ i ∈ c.support, ∑ j ∈ c.support, starRingEnd 𝕜 (c i) * Matrix.gram 𝕜 G i j * c j := by
      rw [← inner_self_eq_norm_sq_to_K, Finsupp.linearCombination_apply, Finsupp.sum]
      simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Matrix.gram_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hsq : (‖sG c‖ ^ 2 : 𝕜) = (‖sF c‖ ^ 2 : 𝕜) := by rw [hnormG, hnormF, hgram]
    have hsqR : ‖sG c‖ ^ 2 = ‖sF c‖ ^ 2 := by exact_mod_cast hsq
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsqR
  have hker : LinearMap.ker sF = LinearMap.ker sG := by
    ext c
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    have hc : ‖sF c‖ = 0 ↔ ‖sG c‖ = 0 := by rw [hnorm_eq c]
    simpa only [norm_eq_zero] using hc
  let eF : ((ι →₀ 𝕜) ⧸ LinearMap.ker sF) ≃ₗ[𝕜] E := sF.quotKerEquivOfSurjective hsF
  let eG : ((ι →₀ 𝕜) ⧸ LinearMap.ker sG) ≃ₗ[𝕜] E' := sG.quotKerEquivOfSurjective hsG
  let qEq : ((ι →₀ 𝕜) ⧸ LinearMap.ker sF) ≃ₗ[𝕜] ((ι →₀ 𝕜) ⧸ LinearMap.ker sG) :=
    Submodule.quotEquivOfEq _ _ hker
  let T : E ≃ₗ[𝕜] E' := eF.symm.trans (qEq.trans eG)
  have hT_iso : ∀ x : E, ‖T x‖ = ‖x‖ := by
    intro x
    obtain ⟨c, rfl⟩ := hsF x
    have hcF : eF.symm (sF c) = Submodule.Quotient.mk c :=
      LinearMap.quotKerEquivOfSurjective_symm_apply sF hsF c
    have hcG : eG (Submodule.Quotient.mk c) = sG c :=
      LinearMap.quotKerEquivOfSurjective_apply_mk sG hsG c
    change ‖eG (qEq (eF.symm (sF c)))‖ = ‖sF c‖
    rw [hcF]
    change ‖eG (Submodule.Quotient.mk c)‖ = ‖sF c‖
    rw [hcG, hnorm_eq c]
  refine ⟨{ T with norm_map' := hT_iso }, fun i ↦ ?_⟩
  change T (F i) = G i
  have hFi : F i = sF (Finsupp.single i (1 : 𝕜)) := by
    simp [sF, Finsupp.linearCombination_single]
  have hGi : G i = sG (Finsupp.single i (1 : 𝕜)) := by
    simp [sG, Finsupp.linearCombination_single]
  rw [hFi, hGi]
  change eG (qEq (eF.symm (sF (Finsupp.single i (1 : 𝕜))))) = sG (Finsupp.single i (1 : 𝕜))
  dsimp only [eF, eG, qEq]
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply sF hsF]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk sG hsG _

/-- Two spanning families with equal Gram matrices are equivalent frames. -/
theorem areEquivalentFrames_of_gram_eq {F : ι → E} {G : ι → E'}
    (hF : Submodule.span 𝕜 (Set.range F) = ⊤) (hG : Submodule.span 𝕜 (Set.range G) = ⊤)
    (hgram : Matrix.gram 𝕜 F = Matrix.gram 𝕜 G) :
    AreEquivalentFrames 𝕜 F G := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_gram_eq hF hG hgram
  exact ⟨U.toLinearEquiv, hU⟩

section FintypeEquivalence

variable [Fintype ι]

/-- Two spanning finite families `F : ι → E` and `G : ι → E'` are equivalent if and only if
their synthesis maps have identical kernels. -/
theorem areEquivalentFrames_iff_ker_synthesisMap_eq {F : ι → E} {G : ι → E'}
    (hF : Submodule.span 𝕜 (Set.range F) = ⊤) (hG : Submodule.span 𝕜 (Set.range G) = ⊤) :
    AreEquivalentFrames 𝕜 F G ↔
      LinearMap.ker (TauCeti.synthesisMap 𝕜 F) = LinearMap.ker (TauCeti.synthesisMap 𝕜 G) := by
  classical
  refine ⟨fun ⟨T, hT⟩ ↦ ?_, fun hker ↦ ?_⟩
  · have hcomp : TauCeti.synthesisMap 𝕜 G = T.toLinearMap ∘ₗ TauCeti.synthesisMap 𝕜 F := by
      ext a
      simp only [TauCeti.synthesisMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_sum,
        map_smul, hT]
    ext a
    simp only [LinearMap.mem_ker, hcomp, LinearMap.comp_apply, LinearEquiv.coe_coe,
      EmbeddingLike.map_eq_zero_iff]
  · have hsF : Function.Surjective (TauCeti.synthesisMap 𝕜 F) := by
      rw [← LinearMap.range_eq_top, TauCeti.range_synthesisMap, hF]
    have hsG : Function.Surjective (TauCeti.synthesisMap 𝕜 G) := by
      rw [← LinearMap.range_eq_top, TauCeti.range_synthesisMap, hG]
    let eF : (EuclideanSpace 𝕜 ι ⧸ LinearMap.ker (TauCeti.synthesisMap 𝕜 F)) ≃ₗ[𝕜] E :=
      (TauCeti.synthesisMap 𝕜 F).quotKerEquivOfSurjective hsF
    let eG : (EuclideanSpace 𝕜 ι ⧸ LinearMap.ker (TauCeti.synthesisMap 𝕜 G)) ≃ₗ[𝕜] E' :=
      (TauCeti.synthesisMap 𝕜 G).quotKerEquivOfSurjective hsG
    let qEq : (EuclideanSpace 𝕜 ι ⧸ LinearMap.ker (TauCeti.synthesisMap 𝕜 F)) ≃ₗ[𝕜]
        (EuclideanSpace 𝕜 ι ⧸ LinearMap.ker (TauCeti.synthesisMap 𝕜 G)) :=
      Submodule.quotEquivOfEq _ _ hker
    refine ⟨eF.symm.trans (qEq.trans eG), fun i ↦ ?_⟩
    have hFi : TauCeti.synthesisMap 𝕜 F (EuclideanSpace.single i (1 : 𝕜)) = F i := by
      simp
    have hGi : TauCeti.synthesisMap 𝕜 G (EuclideanSpace.single i (1 : 𝕜)) = G i := by
      simp
    rw [← hFi, ← hGi]
    change eG (qEq (eF.symm (TauCeti.synthesisMap 𝕜 F (EuclideanSpace.single i (1 : 𝕜))))) =
      TauCeti.synthesisMap 𝕜 G (EuclideanSpace.single i (1 : 𝕜))
    dsimp only [eF, eG, qEq]
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply _ hsF]
    exact LinearMap.quotKerEquivOfSurjective_apply_mk _ hsG _

/-- Frame-hypothesis version of `areEquivalentFrames_iff_ker_synthesisMap_eq` in
finite dimensions. -/
theorem isFrame_areEquivalentFrames_iff_ker_synthesisMap_eq [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 E'] {F : ι → E} {G : ι → E'} (hF : IsFrame 𝕜 F) (hG : IsFrame 𝕜 G) :
    AreEquivalentFrames 𝕜 F G ↔
      LinearMap.ker (TauCeti.synthesisMap 𝕜 F) = LinearMap.ker (TauCeti.synthesisMap 𝕜 G) :=
  areEquivalentFrames_iff_ker_synthesisMap_eq (span_range_eq_top_of_isFrame_aux hF)
    (span_range_eq_top_of_isFrame_aux hG)

/-- In finite dimension, the image of a frame under a `𝕜`-linear equivalence `T : E ≃ₗ[𝕜] E'` is
again a frame. -/
theorem IsFrame.map_linearEquiv [FiniteDimensional 𝕜 E] {F : ι → E} (hF : IsFrame 𝕜 F)
    (T : E ≃ₗ[𝕜] E') :
    IsFrame 𝕜 (fun i ↦ T (F i)) := by
  have : FiniteDimensional 𝕜 E' := T.finiteDimensional
  refine isFrame_of_span_range_eq_top_aux ?_
  have hspan : Submodule.span 𝕜 (Set.range F) = ⊤ := span_range_eq_top_of_isFrame_aux hF
  have hmap : Submodule.span 𝕜 (Set.range (fun i ↦ T (F i))) =
      Submodule.map T.toLinearMap (Submodule.span 𝕜 (Set.range F)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hmap, hspan, Submodule.map_top, LinearEquiv.range]

/-- In finite dimension, a `𝕜`-linear equivalence `T : E ≃ₗ[𝕜] E'` preserves and reflects the
finite frame property. -/
theorem isFrame_map_linearEquiv_iff [FiniteDimensional 𝕜 E] (T : E ≃ₗ[𝕜] E') (F : ι → E) :
    IsFrame 𝕜 (fun i ↦ T (F i)) ↔ IsFrame 𝕜 F := by
  have : FiniteDimensional 𝕜 E' := T.finiteDimensional
  refine ⟨fun hTF ↦ ?_, fun hF ↦ IsFrame.map_linearEquiv hF T⟩
  simpa using IsFrame.map_linearEquiv hTF T.symm

end FintypeEquivalence

end FrameEquivalenceHilbert

end Equivalence

/-! ### Section 3 Algebraic Helpers (`LinearMap` Factoring and `MvPolynomial` Non-Vanishing) -/

section ExistsCompEq

variable {𝕜 X Y Z : Type*} [DivisionRing 𝕜]
  [AddCommGroup X] [Module 𝕜 X]
  [AddCommGroup Y] [Module 𝕜 Y]
  [AddCommGroup Z] [Module 𝕜 Z]

/-- Given `𝕜`-linear maps `S : X →ₗ[𝕜] Y` and `T : X →ₗ[𝕜] Z` between vector spaces over a
division ring `𝕜`, there exists a `𝕜`-linear map `M : Y →ₗ[𝕜] Z` satisfying `M ∘ₗ S = T` if and
only if `LinearMap.ker S ≤ LinearMap.ker T`. -/
theorem exists_comp_eq_iff_ker_le (S : X →ₗ[𝕜] Y) (T : X →ₗ[𝕜] Z) :
    (∃ M : Y →ₗ[𝕜] Z, M ∘ₗ S = T) ↔ LinearMap.ker S ≤ LinearMap.ker T := by
  refine ⟨?_, fun hker ↦ ?_⟩
  · rintro ⟨M, rfl⟩ x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [LinearMap.comp_apply, hx, map_zero]
  · let Q : (X ⧸ LinearMap.ker S) →ₗ[𝕜] Z := (LinearMap.ker S).liftQ T hker
    let M₀ : LinearMap.range S →ₗ[𝕜] Z := Q ∘ₗ S.quotKerEquivRange.symm.toLinearMap
    obtain ⟨M, hM⟩ := LinearMap.exists_extend M₀
    refine ⟨M, ?_⟩
    ext x
    have hcomp := LinearMap.congr_fun hM ⟨S x, x, rfl⟩
    change M (S x) = M₀ ⟨S x, x, rfl⟩ at hcomp
    have hmk : S.quotKerEquivRange (Submodule.Quotient.mk x) = ⟨S x, x, rfl⟩ := rfl
    have hsymm : S.quotKerEquivRange.symm ⟨S x, x, rfl⟩ = Submodule.Quotient.mk x :=
      S.quotKerEquivRange.symm_apply_eq.mpr hmk.symm
    rw [LinearMap.comp_apply, hcomp]
    change Q (S.quotKerEquivRange.symm ⟨S x, x, rfl⟩) = T x
    rw [hsymm, Submodule.liftQ_apply]

end ExistsCompEq

section Nonvanishing

variable {R σ : Type*} [CommRing R] [IsDomain R] [Infinite R]

/-- Over an infinite integral domain `R`, every nonzero multivariate polynomial `p` takes a
nonzero value at some point `x : σ → R`. -/
theorem exists_eval_ne_zero_of_ne_zero {p : MvPolynomial σ R} (hp : p ≠ 0) :
    ∃ x : σ → R, MvPolynomial.eval x p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun x ↦ (h x).trans (map_zero _).symm)

/-- A `Finset`-indexed family of nonzero multivariate polynomials over an infinite integral domain
`R` admits a simultaneous non-vanishing point `x : σ → R`. -/
theorem exists_forall_mem_eval_ne_zero {α : Type*} (s : Finset α) (p : α → MvPolynomial σ R)
    (hp : ∀ a ∈ s, p a ≠ 0) :
    ∃ x : σ → R, ∀ a ∈ s, MvPolynomial.eval x (p a) ≠ 0 := by
  classical
  have hprod : (∏ a ∈ s, p a) ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
  obtain ⟨x, hx⟩ := exists_eval_ne_zero_of_ne_zero hprod
  rw [map_prod, Finset.prod_ne_zero_iff] at hx
  exact ⟨x, hx⟩

/-- Finitely many nonzero multivariate polynomials over an infinite integral domain `R` admit a
simultaneous non-vanishing point `x : σ → R`. -/
theorem exists_forall_eval_ne_zero {α : Type*} [Finite α] (p : α → MvPolynomial σ R)
    (hp : ∀ a : α, p a ≠ 0) :
    ∃ x : σ → R, ∀ a : α, MvPolynomial.eval x (p a) ≠ 0 := by
  classical
  cases nonempty_fintype α
  obtain ⟨x, hx⟩ := exists_forall_mem_eval_ne_zero Finset.univ p fun a _ ↦ hp a
  exact ⟨x, fun a ↦ hx a (Finset.mem_univ a)⟩

end Nonvanishing

end Papers.arxiv_2610_11043
