module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoxing Sun, Jinchuan Hou, Xiaofei Qi,
   "Orthograph related to mutual (strong) numerical radius orthogonality on operator algebra",
   arXiv:2610.33422, https://arxiv.org/abs/2610.33422. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33422.Defs

import Papers.arxiv_2610_33422.Properties
import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.Characterizations
import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.TwoDimNum
import PaperLib.Analysis.Matrix.NumericalRange
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# High-Dimensional Matrix Strong Numerical Radius Orthograph (`arXiv:2610.33422`, Section 4)

This module formalizes Section 4 (`n ≥ 3`) of Shaoxing Sun, Jinchuan Hou, and Xiaofei Qi,
*Orthograph related to mutual (strong) numerical radius orthogonality on operator algebra*
(`arXiv:2610.33422`), establishing that every nonzero singular `n × n` matrix (`n ≥ 3`) is
mutually strong numerical radius orthogonal to a rank-one nilpotent matrix, characterizing the
isolated vertices and connected components of `matStrongNumRadiusGraph n`, proving connectedness of
`matStrongNINumRadiusGraph n`, and bounding its diameter by `4`.

## Main declarations

- `Papers.arxiv_2610_33422.prop_4_3`: every nonzero singular `n × n` matrix (`n ≥ 3`) is
  mutually strong numerical radius orthogonal to `Matrix.rankOne ℂ x y` for some orthonormal pair
  `x, y`.
- `Papers.arxiv_2610_33422.thm_4_2_isolated_iff`: characterization of isolated vertices of
  `matStrongNumRadiusGraph n` (`n ≥ 3`) as invertible matrices.
- `Papers.arxiv_2610_33422.thm_4_2_connected`: connectedness of `matStrongNINumRadiusGraph n`
  for `n ≥ 3`.
- `Papers.arxiv_2610_33422.thm_4_2_components`: connected components of
  `matStrongNumRadiusGraph n` (`n ≥ 3`) are singletons `{p}` with `IsUnit p.rep` and the full
  singular vertex set `Matrix.nonInvertibleProjSet ℂ (Fin n)`.
- `Papers.arxiv_2610_33422.thm_4_3_diam_le_four`:
  `SimpleGraph.ediam (matStrongNINumRadiusGraph n) ≤ 4` for `n ≥ 3`.

## Source correspondence

- `orthograph-SQH.tex`, Section 4 (lines 615–677):
  - `\label{prop4.3}` (lines 618–645): `prop_4_3`.
  - `\label{prop4.5}` (lines 654–663): `thm_4_2_isolated_iff`, `thm_4_2_connected`,
    `thm_4_2_components`.
  - `\label{prop4.4}` (lines 669–677): `thm_4_3_diam_le_four`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization Matrix ComplexConjugate
open Filter

namespace Papers.arxiv_2610_33422

/-! ### Auxiliary Helpers for Euclidean Vectors, Rank-One Matrices, and Walks -/

section Helpers

private lemma norm_inv_norm_smul_euclidean {n : ℕ} {v : EuclideanSpace ℂ (Fin n)} (hv : v ≠ 0) :
    ‖((‖v‖ : ℂ)⁻¹) • v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']

private lemma exists_unit_orthogonal_of_finrank_lt {n : ℕ}
    (F : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (hlt : Module.finrank ℂ F < n) :
    ∃ y : EuclideanSpace ℂ (Fin n), ‖y‖ = 1 ∧ y ∈ Fᗮ := by
  have hne_top : F ≠ ⊤ := fun htop ↦ by
    have hfr : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n :=
      finrank_euclideanSpace_fin (𝕜 := ℂ)
    rw [htop, finrank_top, hfr] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℂ (Fin n), v ∉ F := by
    by_contra hall
    push Not at hall
    exact hne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  let r : EuclideanSpace ℂ (Fin n) := v - F.starProjection v
  have hr_ne : r ≠ 0 := fun hr0 ↦ hv (F.starProjection_eq_self_iff.mp (sub_eq_zero.mp hr0).symm)
  have hr_orth : r ∈ Fᗮ := F.sub_starProjection_mem_orthogonal v
  refine ⟨((‖r‖ : ℂ)⁻¹) • r, norm_inv_norm_smul_euclidean hr_ne, Fᗮ.smul_mem _ hr_orth⟩

private lemma mem_orthogonal_span_iff_euclidean {n : ℕ} {s : Set (EuclideanSpace ℂ (Fin n))}
    {w : EuclideanSpace ℂ (Fin n)} :
    w ∈ (Submodule.span ℂ s)ᗮ ↔ ∀ x ∈ s, ⟪x, w⟫_ℂ = 0 := by
  refine ⟨fun hw x hx ↦ (Submodule.mem_orthogonal _ _).mp hw x (Submodule.subset_span hx),
    fun h ↦ (Submodule.mem_orthogonal _ _).mpr fun u hu ↦ ?_⟩
  induction hu using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add _ _ _ _ ha hb => simp [inner_add_left, ha, hb]
  | smul c _ _ ha => simp [inner_smul_left, ha]

private lemma finrank_span_singleton_le {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    Module.finrank ℂ (Submodule.span ℂ ({x} : Set (EuclideanSpace ℂ (Fin n)))) ≤ 1 := by
  classical
  simpa using (finrank_span_le_card ({x} : Set (EuclideanSpace ℂ (Fin n)))).trans
    (Finset.card_singleton x).le

private lemma finrank_span_pair_le_two {n : ℕ} (x u : EuclideanSpace ℂ (Fin n)) :
    Module.finrank ℂ (Submodule.span ℂ ({x, u} : Set (EuclideanSpace ℂ (Fin n)))) ≤ 2 := by
  classical
  refine (finrank_span_le_card ({x, u} : Set (EuclideanSpace ℂ (Fin n)))).trans ?_
  have h1 := Finset.card_insert_le x ({u} : Finset (EuclideanSpace ℂ (Fin n)))
  simp only [Finset.card_singleton] at h1
  simpa [Set.toFinset_insert] using h1

private lemma twoByTwo_isometric_col_eq {n : ℕ} {y u : EuclideanSpace ℂ (Fin n)}
    (hy : ‖y‖ = 1) (hu : ‖u‖ = 1) (hyu : ⟪y, u⟫_ℂ = 0) :
    let V : Matrix (Fin n) (Fin 2) ℂ := Matrix.of fun i j ↦ if j = 0 then y i else u i
    Vᴴ * V = 1 := by
  intro V
  have hyy : ⟪y, y⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hy, RCLike.ofReal_one, one_pow]
  have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow]
  have huy : ⟪u, y⟫_ℂ = 0 := inner_eq_zero_symm.mpr hyu
  have inner_sum : ∀ a b : EuclideanSpace ℂ (Fin n),
      (∑ i : Fin n, (starRingEnd ℂ) (a.ofLp i) * b.ofLp i) = ⟪a, b⟫_ℂ := fun a b ↦ by
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  ext j k
  rw [Matrix.mul_apply]
  fin_cases j <;> fin_cases k
  · simp only [Fin.isValue, Fin.zero_eta, Matrix.conjTranspose_apply, Matrix.of_apply, ↓reduceIte,
      RCLike.star_def, Matrix.one_apply_eq, V]
    rw [inner_sum, hyy]
  · simp only [Fin.isValue, Fin.zero_eta, Matrix.conjTranspose_apply, Matrix.of_apply, ↓reduceIte,
      RCLike.star_def, Fin.mk_one, one_ne_zero, ne_eq, zero_ne_one, not_false_eq_true,
      Matrix.one_apply_ne, V]
    rw [inner_sum, hyu]
  · simp only [Fin.isValue, Fin.mk_one, Matrix.conjTranspose_apply, Matrix.of_apply, one_ne_zero,
      ↓reduceIte, RCLike.star_def, Fin.zero_eta, ne_eq, not_false_eq_true, Matrix.one_apply_ne, V]
    rw [inner_sum, huy]
  · simp only [Fin.isValue, Fin.mk_one, Matrix.conjTranspose_apply, Matrix.of_apply, one_ne_zero,
      ↓reduceIte, RCLike.star_def, Matrix.one_apply_eq, V]
    rw [inner_sum, huu]

private lemma twoByTwo_compression_col0 {n : ℕ} (A : ComplexMat n)
    {y u : EuclideanSpace ℂ (Fin n)} :
    let V : Matrix (Fin n) (Fin 2) ℂ := Matrix.of fun i j ↦ if j = 0 then y i else u i
    (Vᴴ * A * V) 0 0 = ⟪y, A.toEuclideanLin y⟫_ℂ ∧
      (Vᴴ * A * V) 1 0 = ⟪u, A.toEuclideanLin y⟫_ℂ := by
  intro V
  have hrow : ∀ w : EuclideanSpace ℂ (Fin n),
      (∑ x, (∑ x_1, star (w x_1) * A x_1 x) * y x) = ⟪w, A.toEuclideanLin y⟫_ℂ := by
    intro w
    calc (∑ x, (∑ x_1, star (w x_1) * A x_1 x) * y x)
        = ∑ x, ∑ x_1, star (w x_1) * (A x_1 x * y x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x_1 _ ↦ by ring
      _ = ∑ x_1, ∑ x, star (w x_1) * (A x_1 x * y x) := Finset.sum_comm
      _ = ∑ x_1, star (w x_1) * (A.toEuclideanLin y) x_1 := by
          refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
          rw [← Finset.mul_sum]
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      _ = ⟪w, A.toEuclideanLin y⟫_ℂ := by
          simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  constructor
  · simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply] using hrow y
  · simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply] using hrow u

private lemma rankOne_ne_zero_of_unit {n : ℕ} {x y : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : Matrix.rankOne ℂ x y ≠ 0 := by
  intro h0
  rw [Matrix.rankOne_eq_zero_iff] at h0
  rcases h0 with rfl | rfl
  · rw [norm_zero] at hx; exact zero_ne_one hx
  · rw [norm_zero] at hy; exact zero_ne_one hy

private lemma rankOne_not_isUnit_of_orth {n : ℕ} {x y : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0) : ¬ IsUnit (Matrix.rankOne ℂ x y) := by
  intro hu
  have hclm : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.rankOne ℂ x y)) :=
    hu.map (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toMonoidHom
  obtain ⟨u, hu_eq⟩ := hclm
  have happly : (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.rankOne ℂ x y)) x = 0 := by
    rw [Matrix.toEuclideanCLM_rankOne, InnerProductSpace.rankOne_apply,
      inner_eq_zero_symm.mp hxy, zero_smul]
  rw [← hu_eq] at happly
  have hx0 : x = 0 := by
    have hinv := congrArg (fun S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) ↦ S x)
      u.inv_mul
    change (((u⁻¹ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))ˣ) :
      EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (u.1 x)) = x at hinv
    rw [happly, map_zero] at hinv
    exact hinv.symm
  rw [hx0, norm_zero] at hx
  exact zero_ne_one hx

private lemma toEuclideanCLM_rankOne_adjoint_apply {n : ℕ} (x y z : EuclideanSpace ℂ (Fin n)) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.rankOne ℂ x y)).adjoint z = ⟪x, z⟫_ℂ • y := by
  rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_rankOne, Matrix.toEuclideanCLM_rankOne,
    InnerProductSpace.rankOne_apply]

private lemma matStrongNumRadiusOrth_rankOne_of_adjoint_eq_smul {n : ℕ}
    {x y : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0)
    {A : ComplexMat n} {c : ℂ} (hc : ‖c‖ ≤ 1)
    (heq : (Matrix.toEuclideanCLM (𝕜 := ℂ) A).adjoint x =
      c • (Matrix.toEuclideanCLM (𝕜 := ℂ) A).adjoint y) :
    matStrongNumRadiusOrth (Matrix.rankOne ℂ x y) A := by
  rw [prop_4_1 hx hy hxy]
  set u := (Matrix.toEuclideanCLM (𝕜 := ℂ) A).adjoint x
  set v := (Matrix.toEuclideanCLM (𝕜 := ℂ) A).adjoint y
  refine ⟨fun hli ↦ ?_, ?_⟩
  · have hsum : ∑ i : Fin 2, (![1, -c] i) • (![u, v] i) = 0 := by
      simp [Fin.sum_univ_two, heq, neg_smul]
    have h0 := Fintype.linearIndependent_iff.mp hli ![1, -c] hsum 0
    simp at h0
  · rw [heq, norm_smul]
    calc ‖c‖ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg v)
      _ = ‖v‖ := one_mul _

private lemma matStrongNumRadiusOrth_of_attaining_ker_rankOne {n : ℕ} (A : ComplexMat n)
    {x y : EuclideanSpace ℂ (Fin n)} (hy : ‖y‖ = 1)
    (hmax : ‖⟪y, A.toEuclideanLin y⟫_ℂ‖ = A.numericalRadius) (hxy : ⟪x, y⟫_ℂ = 0) :
    matStrongNumRadiusOrth A (Matrix.rankOne ℂ x y) := by
  have horth :
      strongNumRadiusOrth (Matrix.toEuclideanCLM (𝕜 := ℂ) A)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.rankOne ℂ x y)) := by
    refine prop_2_0 (fun _ ↦ hy) ?_ ?_
    · have hconst :
          (fun _ : ℕ ↦ ‖⟪y, (Matrix.toEuclideanCLM (𝕜 := ℂ) A) y⟫_ℂ‖) =
            fun _ ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ) A).numericalRadius := by
        ext _
        rw [Matrix.toEuclideanCLM_apply, Matrix.numericalRadius_toEuclideanCLM, hmax]
      rw [hconst]
      exact tendsto_const_nhds
    · have hconst :
          (fun _ : ℕ ↦
            ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.rankOne ℂ x y)).adjoint y‖) =
            fun _ ↦ (0 : ℝ) := by
        ext _
        rw [toEuclideanCLM_rankOne_adjoint_apply, hxy, zero_smul, norm_zero]
      rw [hconst]
      exact tendsto_const_nhds
  rw [strongNumRadiusOrth_iff, Matrix.isStrongNumericalRadiusOrthogonal_toEuclideanCLM_iff] at horth
  exact matStrongNumRadiusOrth_iff.mpr horth

private lemma matMutualStrongNumRadiusOrth_rankOne_of_inner_eq_zero {n : ℕ}
    {a b c d : EuclideanSpace ℂ (Fin n)}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (hcd : ⟪c, d⟫_ℂ = 0)
    (hac : ⟪a, c⟫_ℂ = 0) :
    matMutualStrongNumRadiusOrth (Matrix.rankOne ℂ a b) (Matrix.rankOne ℂ c d) := by
  have horth : ∀ {u₁ v₁ u₂ v₂ : EuclideanSpace ℂ (Fin n)},
      ‖u₁‖ = 1 → ‖v₁‖ = 1 → ⟪u₁, v₁⟫_ℂ = 0 → ⟪u₁, u₂⟫_ℂ = 0 →
      matStrongNumRadiusOrth (Matrix.rankOne ℂ u₁ v₁) (Matrix.rankOne ℂ u₂ v₂) := by
    intro u₁ v₁ u₂ v₂ hu₁ hv₁ huv₁ hu₁₂
    refine matStrongNumRadiusOrth_rankOne_of_adjoint_eq_smul hu₁ hv₁ huv₁ (c := 0)
      (by norm_num) ?_
    rw [toEuclideanCLM_rankOne_adjoint_apply, inner_eq_zero_symm.mp hu₁₂, zero_smul, zero_smul]
  exact matMutualStrongNumRadiusOrth_iff.mpr
    ⟨matStrongNumRadiusOrth_iff.mp (horth ha hb hab hac),
      matStrongNumRadiusOrth_iff.mp (horth hc hd hcd (inner_eq_zero_symm.mp hac))⟩

private noncomputable def rankOneNIVertex {n : ℕ} {x y : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0) :
    Matrix.nonInvertibleProjSet ℂ (Fin n) :=
  ⟨Projectivization.mk ℂ (Matrix.rankOne ℂ x y) (rankOne_ne_zero_of_unit hx hy),
    (Matrix.mem_nonInvertibleProjSet_mk _).mpr (rankOne_not_isUnit_of_orth hx hxy)⟩

private lemma matNI_proj_mk_rep_eq_self {n : ℕ} (p : Matrix.nonInvertibleProjSet ℂ (Fin n)) :
    (⟨Projectivization.mk ℂ p.1.rep p.1.rep_ne_zero,
      (Matrix.mem_nonInvertibleProjSet_mk _).mpr
        (Matrix.mem_nonInvertibleProjSet_iff_rep.mp p.2)⟩ :
      Matrix.nonInvertibleProjSet ℂ (Fin n)) = p :=
  Subtype.ext p.1.mk_rep

private lemma matNI_eq_or_adj_of_mats {n : ℕ} {A B : ComplexMat n}
    (hA : A ≠ 0) (hB : B ≠ 0) (hAnot : ¬ IsUnit A) (hBnot : ¬ IsUnit B)
    (horth : matMutualStrongNumRadiusOrth A B) :
    let u : Matrix.nonInvertibleProjSet ℂ (Fin n) :=
      ⟨Projectivization.mk ℂ A hA, (Matrix.mem_nonInvertibleProjSet_mk _).mpr hAnot⟩
    let v : Matrix.nonInvertibleProjSet ℂ (Fin n) :=
      ⟨Projectivization.mk ℂ B hB, (Matrix.mem_nonInvertibleProjSet_mk _).mpr hBnot⟩
    u = v ∨ (matStrongNINumRadiusGraph n).Adj u v := by
  intro u v
  by_cases heq : u = v
  · exact Or.inl heq
  · refine Or.inr ?_
    rw [matStrongNINumRadiusGraph_eq, SimpleGraph.comap_adj]
    dsimp only [Function.Embedding.coe_subtype, u, v]
    rw [Matrix.strongNumRadiusOrthograph_adj_mk]
    rw [matMutualStrongNumRadiusOrth_iff] at horth
    exact ⟨fun h ↦ heq (Subtype.ext h), horth.1, horth.2⟩

private lemma matNI_edist_le_one_of_eq_or_adj {n : ℕ}
    {u v : Matrix.nonInvertibleProjSet ℂ (Fin n)}
    (h : u = v ∨ (matStrongNINumRadiusGraph n).Adj u v) :
    (matStrongNINumRadiusGraph n).edist u v ≤ 1 := by
  rcases h with rfl | hadj
  · simp
  · exact (matStrongNINumRadiusGraph n).edist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)

private lemma matNI_edist_le_four_of_refl_adj4 {n : ℕ}
    {p r₁ r₂ r₃ q : Matrix.nonInvertibleProjSet ℂ (Fin n)}
    (h1 : p = r₁ ∨ (matStrongNINumRadiusGraph n).Adj p r₁)
    (h2 : r₁ = r₂ ∨ (matStrongNINumRadiusGraph n).Adj r₁ r₂)
    (h3 : r₂ = r₃ ∨ (matStrongNINumRadiusGraph n).Adj r₂ r₃)
    (h4 : r₃ = q ∨ (matStrongNINumRadiusGraph n).Adj r₃ q) :
    (matStrongNINumRadiusGraph n).edist p q ≤ 4 := by
  calc (matStrongNINumRadiusGraph n).edist p q
      ≤ (matStrongNINumRadiusGraph n).edist p r₁ +
          (matStrongNINumRadiusGraph n).edist r₁ q :=
        (matStrongNINumRadiusGraph n).edist_triangle
    _ ≤ (matStrongNINumRadiusGraph n).edist p r₁ +
          ((matStrongNINumRadiusGraph n).edist r₁ r₂ +
            (matStrongNINumRadiusGraph n).edist r₂ q) :=
        add_le_add le_rfl (matStrongNINumRadiusGraph n).edist_triangle
    _ ≤ (matStrongNINumRadiusGraph n).edist p r₁ +
          ((matStrongNINumRadiusGraph n).edist r₁ r₂ +
            ((matStrongNINumRadiusGraph n).edist r₂ r₃ +
              (matStrongNINumRadiusGraph n).edist r₃ q)) :=
        add_le_add le_rfl (add_le_add le_rfl (matStrongNINumRadiusGraph n).edist_triangle)
    _ ≤ 1 + (1 + (1 + 1)) :=
        add_le_add (matNI_edist_le_one_of_eq_or_adj h1)
          (add_le_add (matNI_edist_le_one_of_eq_or_adj h2)
            (add_le_add (matNI_edist_le_one_of_eq_or_adj h3)
              (matNI_edist_le_one_of_eq_or_adj h4)))
    _ = 4 := by norm_num

private lemma eq_of_reachable_of_isolated {V : Type*} {G : SimpleGraph V} {u v : V}
    (hiso : ∀ w : V, ¬ G.Adj u w) (hr : G.Reachable u v) : u = v := by
  obtain ⟨w⟩ := hr
  cases w with
  | nil => rfl
  | cons hadj _ => exact False.elim (hiso _ hadj)

end Helpers

/-! ### Rank-One Mutual Orthogonality Witness for Singular Matrices -/

section Prop4_3

/-- **Proposition**: for `3 ≤ n` and any nonzero singular matrix
`A : ComplexMat n`, there exist orthonormal vectors `x, y : EuclideanSpace ℂ (Fin n)` such that
`Matrix.rankOne ℂ x y` and `A` are mutually strong numerical radius orthogonal. -/
theorem prop_4_3 {n : ℕ} (hn : 3 ≤ n) {A : ComplexMat n} (hnot : ¬ IsUnit A) (hAne : A ≠ 0) :
    ∃ x y : EuclideanSpace ℂ (Fin n),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 ∧
        matMutualStrongNumRadiusOrth (Matrix.rankOne ℂ x y) A := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨z, hz_mem, hz_norm⟩ := Matrix.exists_mem_numericalRange_norm_eq_numericalRadius A
  obtain ⟨y, hy, hy_eq⟩ := Matrix.mem_numericalRange_iff.mp hz_mem
  have hy_max : ‖⟪y, A.toEuclideanLin y⟫_ℂ‖ = A.numericalRadius := by rw [hy_eq, hz_norm]
  have hdet0 : A.det = 0 :=
    by_contra fun hd ↦ hnot ((Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hd))
  have hdet0' : Aᴴ.det = 0 := by rw [Matrix.det_conjTranspose, hdet0, star_zero]
  obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0'
  let v₁ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v₀
  have hv₁_ne : v₁ ≠ 0 := fun h ↦ hv₀_ne (congrArg WithLp.ofLp h)
  let v : EuclideanSpace ℂ (Fin n) := ((‖v₁‖ : ℂ)⁻¹) • v₁
  have hv : ‖v‖ = 1 := norm_inv_norm_smul_euclidean hv₁_ne
  have hv_ker : (Matrix.toEuclideanCLM (𝕜 := ℂ) A).adjoint v = 0 := by
    rw [toEuclideanCLM_adjoint_apply]
    have hv_mul : Aᴴ *ᵥ v.ofLp = 0 := by
      change Aᴴ *ᵥ (((‖v₁‖ : ℂ)⁻¹) • v₀) = 0
      rw [Matrix.mulVec_smul, hv₀_ker, smul_zero]
    rw [hv_mul]
    rfl
  let α : ℂ := ⟪y, A.toEuclideanLin y⟫_ℂ
  let d : EuclideanSpace ℂ (Fin n) := A.toEuclideanLin y - α • y
  have hyd : ⟪y, d⟫_ℂ = 0 := by
    dsimp only [d, α]
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hy, RCLike.ofReal_one,
      one_pow, mul_one, sub_self]
  have hu_ex : ∃ (u : EuclideanSpace ℂ (Fin n)) (β : ℂ),
      ‖u‖ = 1 ∧ ⟪y, u⟫_ℂ = 0 ∧ d = β • u := by
    by_cases hd0 : d = 0
    · have hfr :
          Module.finrank ℂ (Submodule.span ℂ ({y} : Set (EuclideanSpace ℂ (Fin n)))) < n :=
        lt_of_le_of_lt (finrank_span_singleton_le y) (by omega)
      obtain ⟨u, hu, hu_orth⟩ := exists_unit_orthogonal_of_finrank_lt _ hfr
      exact ⟨u, 0, hu, mem_orthogonal_span_iff_euclidean.mp hu_orth y (Set.mem_singleton y),
        by simp [hd0]⟩
    · refine ⟨((‖d‖ : ℂ)⁻¹) • d, (‖d‖ : ℂ), norm_inv_norm_smul_euclidean hd0, ?_, ?_⟩
      · rw [inner_smul_right, hyd, mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd0)),
          one_smul]
  obtain ⟨u, β, hu, hyu, hd_eq⟩ := hu_ex
  have hAy : A.toEuclideanLin y = α • y + β • u := by
    rw [← hd_eq]
    simp [d]
  let V : Matrix (Fin n) (Fin 2) ℂ := Matrix.of fun i j ↦ if j = 0 then y i else u i
  have hV : Vᴴ * V = 1 := twoByTwo_isometric_col_eq hy hu hyu
  obtain ⟨hA'00, hA'10⟩ := twoByTwo_compression_col0 A (y := y) (u := u)
  have hA'00' : (Vᴴ * A * V) 0 0 = α := hA'00
  have hA'10' : (Vᴴ * A * V) 1 0 = β := by
    rw [hA'10, hAy, inner_add_right, inner_smul_right, inner_smul_right,
      inner_eq_zero_symm.mp hyu, mul_zero, zero_add, inner_self_eq_norm_sq_to_K, hu,
      RCLike.ofReal_one, one_pow, mul_one]
  have hdiag : ‖(Vᴴ * A * V) 0 0‖ = (Vᴴ * A * V).numericalRadius := by
    refine le_antisymm (Matrix.norm_diag_le_numericalRadius _ 0) ?_
    exact (Matrix.numericalRadius_conjTranspose_mul_mul_le hV A).trans (by
      rw [← hy_max, hA'00])
  have hoff := Matrix.norm_offDiag_le_of_norm_diag_eq_numericalRadius (Vᴴ * A * V) hdiag
  have hβ_le_α : ‖β‖ ≤ ‖α‖ := by
    rw [← hA'10', ← hA'00', ← hoff.1]
    exact hoff.2
  let a : ℂ := ⟪y, v⟫_ℂ
  let b : ℂ := ⟪u, v⟫_ℂ
  let r : EuclideanSpace ℂ (Fin n) := v - a • y
  let w₀ : EuclideanSpace ℂ (Fin n) := r - b • u
  have hyr : ⟪y, r⟫_ℂ = 0 := by
    have hsmul : ⟪y, a • y⟫_ℂ = a * ⟪y, y⟫_ℂ := inner_smul_right y y a
    calc ⟪y, r⟫_ℂ = ⟪y, v - a • y⟫_ℂ := rfl
      _ = ⟪y, v⟫_ℂ - ⟪y, a • y⟫_ℂ := inner_sub_right y v (a • y)
      _ = a - a * 1 := by rw [hsmul, inner_self_eq_norm_sq_to_K, hy, RCLike.ofReal_one, one_pow]
      _ = 0 := by ring
  have hur : ⟪u, r⟫_ℂ = b := by
    have hsmul : ⟪u, a • y⟫_ℂ = a * ⟪u, y⟫_ℂ := inner_smul_right u y a
    calc ⟪u, r⟫_ℂ = ⟪u, v - a • y⟫_ℂ := rfl
      _ = ⟪u, v⟫_ℂ - ⟪u, a • y⟫_ℂ := inner_sub_right u v (a • y)
      _ = b - a * 0 := by rw [hsmul, inner_eq_zero_symm.mp hyu]
      _ = b := by ring
  have huw₀ : ⟪u, w₀⟫_ℂ = 0 := by
    have hsmul : ⟪u, b • u⟫_ℂ = b * ⟪u, u⟫_ℂ := inner_smul_right u u b
    calc ⟪u, w₀⟫_ℂ = ⟪u, r - b • u⟫_ℂ := rfl
      _ = ⟪u, r⟫_ℂ - ⟪u, b • u⟫_ℂ := inner_sub_right u r (b • u)
      _ = b - b * 1 := by
        rw [hsmul, hur, inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow]
      _ = 0 := by ring
  have hpyth_vr : ‖a‖ ^ 2 + ‖r‖ ^ 2 = 1 := by
    have hv_eq : v = a • y + r := by simp [r]
    have horth : ⟪a • y, r⟫_ℂ = 0 := by rw [inner_smul_left, hyr, mul_zero]
    have hsq : ‖v‖ ^ 2 = ‖a • y‖ ^ 2 + ‖r‖ ^ 2 := by
      conv_lhs => rw [hv_eq, sq]
      rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
      simp [sq]
    rw [hv, one_pow, norm_smul, hy, mul_one] at hsq
    exact hsq.symm
  have hpyth_rw₀ : ‖b‖ ^ 2 + ‖w₀‖ ^ 2 = ‖r‖ ^ 2 := by
    have hr_eq : r = b • u + w₀ := by simp [w₀]
    have horth : ⟪b • u, w₀⟫_ℂ = 0 := by rw [inner_smul_left, huw₀, mul_zero]
    have hsq : ‖r‖ ^ 2 = ‖b • u‖ ^ 2 + ‖w₀‖ ^ 2 := by
      conv_lhs => rw [hr_eq, sq]
      rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
      simp [sq]
    rw [norm_smul, hu, mul_one] at hsq
    exact hsq.symm
  have hinner_zero : star α * a + star β * b = 0 := by
    have h0 : ⟪y, (Matrix.toEuclideanCLM (𝕜 := ℂ) A).adjoint v⟫_ℂ = 0 := by
      rw [hv_ker, inner_zero_right]
    rw [ContinuousLinearMap.adjoint_inner_right, Matrix.toEuclideanCLM_apply, hAy,
      inner_add_left, inner_smul_left, inner_smul_left] at h0
    simpa [a, b] using h0
  have hnorm_prod : ‖α‖ * ‖a‖ = ‖β‖ * ‖b‖ := by
    have heq : star α * a = -(star β * b) := eq_neg_of_add_eq_zero_left hinner_zero
    have hnorm := congrArg norm heq
    simpa [norm_mul, norm_neg, norm_star] using hnorm
  have hα_pos : 0 < ‖α‖ := by
    rw [show ‖α‖ = A.numericalRadius from hy_max]
    exact lt_of_le_of_ne A.numericalRadius_nonneg
      (Ne.symm (mt Matrix.numericalRadius_eq_zero_iff.mp hAne))
  have ha_le_b : ‖a‖ ≤ ‖b‖ := by
    have hmul : ‖α‖ * ‖a‖ ≤ ‖α‖ * ‖b‖ :=
      hnorm_prod ▸ mul_le_mul_of_nonneg_right hβ_le_α (norm_nonneg b)
    exact le_of_mul_le_mul_left hmul hα_pos
  have ha_sq_le_r_sq : ‖a‖ ^ 2 ≤ ‖r‖ ^ 2 := by
    have ha_sq_le_b_sq : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg a) ha_le_b 2
    nlinarith [sq_nonneg ‖w₀‖]
  have hr_pos : 0 < ‖r‖ := by nlinarith [norm_nonneg r]
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
  have ha_le_r : ‖a‖ ≤ ‖r‖ := by nlinarith [norm_nonneg a, norm_nonneg r]
  let x : EuclideanSpace ℂ (Fin n) := ((‖r‖ : ℂ)⁻¹) • r
  have hx : ‖x‖ = 1 := norm_inv_norm_smul_euclidean hr_ne
  have hxy : ⟪x, y⟫_ℂ = 0 := by
    dsimp only [x]
    rw [inner_smul_left, inner_eq_zero_symm.mp hyr, mul_zero]
  have hv_decomp : v = a • y + (‖r‖ : ℂ) • x := by
    have hrx : (‖r‖ : ℂ) • x = r := by
      dsimp only [x]
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_smul]
    rw [hrx]
    simp [r]
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) A
  have hAdj_v : a • T.adjoint y + (‖r‖ : ℂ) • T.adjoint x = 0 := by
    calc a • T.adjoint y + (‖r‖ : ℂ) • T.adjoint x
        = T.adjoint (a • y + (‖r‖ : ℂ) • x) := by simp [map_add, map_smul]
      _ = T.adjoint v := by rw [hv_decomp]
      _ = 0 := hv_ker
  let c : ℂ := -((‖r‖ : ℂ)⁻¹) * a
  have hAdj_x : T.adjoint x = c • T.adjoint y := by
    have h1 : (‖r‖ : ℂ) • T.adjoint x = (-a) • T.adjoint y := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_right hAdj_v
    calc T.adjoint x = ((‖r‖ : ℂ)⁻¹ * (‖r‖ : ℂ)) • T.adjoint x := by
          rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_smul]
      _ = ((‖r‖ : ℂ)⁻¹) • ((‖r‖ : ℂ) • T.adjoint x) := (smul_smul _ _ _).symm
      _ = ((‖r‖ : ℂ)⁻¹) • ((-a) • T.adjoint y) := by rw [h1]
      _ = c • T.adjoint y := by rw [smul_smul]; congr 1; ring
  have hc_le : ‖c‖ ≤ 1 := by
    dsimp only [c]
    rw [norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      ← div_eq_inv_mul]
    exact (div_le_one hr_pos).mpr ha_le_r
  refine ⟨x, y, hx, hy, hxy, matMutualStrongNumRadiusOrth_iff.mpr ⟨?_, ?_⟩⟩
  · exact matStrongNumRadiusOrth_iff.mp
      (matStrongNumRadiusOrth_rankOne_of_adjoint_eq_smul hx hy hxy hc_le hAdj_x)
  · exact matStrongNumRadiusOrth_iff.mp
      (matStrongNumRadiusOrth_of_attaining_ker_rankOne A hy hy_max hxy)

end Prop4_3

/-!
### Isolated Vertices, Connectedness, Components, and Diameter
-/

section GraphResults

private lemma mat_isolated_of_isUnit {n : ℕ} {p : ℙ ℂ (ComplexMat n)} (hunit : IsUnit p.rep) :
    ∀ q : ℙ ℂ (ComplexMat n), ¬ (matStrongNumRadiusGraph n).Adj p q := by
  intro q hadj
  rw [matStrongNumRadiusGraph_eq, ← p.mk_rep, ← q.mk_rep,
    Matrix.strongNumRadiusOrthograph_adj_mk] at hadj
  have hclm : Matrix.IsStrongNumericalRadiusOrthogonal q.rep p.rep := hadj.2.2
  rw [← Matrix.isStrongNumericalRadiusOrthogonal_toEuclideanCLM_iff] at hclm
  have hunit_clm : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℂ) p.rep) :=
    hunit.map (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toMonoidHom
  obtain ⟨u, hu⟩ := hunit_clm
  have hright : ∃ R : BoundedOp (EuclideanSpace ℂ (Fin n)),
      (Matrix.toEuclideanCLM (𝕜 := ℂ) p.rep) * R = 1 :=
    ⟨(u⁻¹ : _), by rw [← hu]; exact u.mul_inv⟩
  have hq0_clm : Matrix.toEuclideanCLM (𝕜 := ℂ) q.rep = 0 :=
    ((prop_2_3 (Matrix.toEuclideanCLM (𝕜 := ℂ) p.rep)).mpr hright)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) q.rep) (strongNumRadiusOrth_iff.mpr hclm)
  exact q.rep_ne_zero
    ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).injective (by simpa using hq0_clm))

/-- **Theorem**: for `3 ≤ n`, the singular strong numerical radius orthograph
`matStrongNINumRadiusGraph n` has diameter at most `4`. -/
theorem thm_4_3_diam_le_four {n : ℕ} (hn : 3 ≤ n) :
    (matStrongNINumRadiusGraph n).ediam ≤ 4 := by
  change (matStrongNINumRadiusGraph n).ediam ≤ ((4 : ℕ) : ℕ∞)
  rw [SimpleGraph.ediam_le_iff]
  intro p q
  have hp_not : ¬ IsUnit p.1.rep := Matrix.mem_nonInvertibleProjSet_iff_rep.mp p.2
  have hq_not : ¬ IsUnit q.1.rep := Matrix.mem_nonInvertibleProjSet_iff_rep.mp q.2
  obtain ⟨x, y, hx, hy, hxy, horth1⟩ := prop_4_3 hn hp_not p.1.rep_ne_zero
  obtain ⟨u, v, hu, hv, huv, horth2⟩ := prop_4_3 hn hq_not q.1.rep_ne_zero
  let F₁ : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := Submodule.span ℂ ({x, u} : Set _)
  obtain ⟨e₁, he₁, he₁_orth⟩ := exists_unit_orthogonal_of_finrank_lt F₁
    (lt_of_le_of_lt (finrank_span_pair_le_two x u) (by omega))
  have hxe₁ : ⟪x, e₁⟫_ℂ = 0 := mem_orthogonal_span_iff_euclidean.mp he₁_orth x (by simp)
  have hue₁ : ⟪u, e₁⟫_ℂ = 0 := mem_orthogonal_span_iff_euclidean.mp he₁_orth u (by simp)
  let F₂ : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := Submodule.span ℂ ({e₁} : Set _)
  obtain ⟨e₂, he₂, he₂_orth⟩ := exists_unit_orthogonal_of_finrank_lt F₂
    (lt_of_le_of_lt (finrank_span_singleton_le e₁) (by omega))
  have he₁₂ : ⟪e₁, e₂⟫_ℂ = 0 := mem_orthogonal_span_iff_euclidean.mp he₂_orth e₁ (by simp)
  let r₁ := rankOneNIVertex hx hy hxy
  let r₂ := rankOneNIVertex he₁ he₂ he₁₂
  let r₃ := rankOneNIVertex hu hv huv
  have horth1' : matMutualStrongNumRadiusOrth p.1.rep (Matrix.rankOne ℂ x y) := by
    rw [matMutualStrongNumRadiusOrth_iff] at horth1 ⊢
    exact ⟨horth1.2, horth1.1⟩
  have hstep1 := matNI_eq_or_adj_of_mats p.1.rep_ne_zero (rankOne_ne_zero_of_unit hx hy) hp_not
    (rankOne_not_isUnit_of_orth hx hxy) horth1'
  have hstep2 := matNI_eq_or_adj_of_mats (rankOne_ne_zero_of_unit hx hy)
    (rankOne_ne_zero_of_unit he₁ he₂) (rankOne_not_isUnit_of_orth hx hxy)
    (rankOne_not_isUnit_of_orth he₁ he₁₂)
    (matMutualStrongNumRadiusOrth_rankOne_of_inner_eq_zero hx hy hxy he₁ he₂ he₁₂ hxe₁)
  have hstep3 := matNI_eq_or_adj_of_mats (rankOne_ne_zero_of_unit he₁ he₂)
    (rankOne_ne_zero_of_unit hu hv) (rankOne_not_isUnit_of_orth he₁ he₁₂)
    (rankOne_not_isUnit_of_orth hu huv)
    (matMutualStrongNumRadiusOrth_rankOne_of_inner_eq_zero he₁ he₂ he₁₂ hu hv huv
      (inner_eq_zero_symm.mp hue₁))
  have hstep4 := matNI_eq_or_adj_of_mats (rankOne_ne_zero_of_unit hu hv) q.1.rep_ne_zero
    (rankOne_not_isUnit_of_orth hu huv) hq_not horth2
  rw [matNI_proj_mk_rep_eq_self p] at hstep1
  rw [matNI_proj_mk_rep_eq_self q] at hstep4
  exact matNI_edist_le_four_of_refl_adj4 hstep1 hstep2 hstep3 hstep4

/-- **Theorem (`\label{prop4.5}`, connectedness)**: for `3 ≤ n`, the induced subgraph
`matStrongNINumRadiusGraph n` on singular matrices is connected. -/
theorem thm_4_2_connected {n : ℕ} (hn : 3 ≤ n) :
    (matStrongNINumRadiusGraph n).Connected := by
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  let e₀ := b ⟨0, by omega⟩
  let e₁ := b ⟨1, by omega⟩
  have he₀ : ‖e₀‖ = 1 := b.orthonormal.1 _
  have he₁ : ‖e₁‖ = 1 := b.orthonormal.1 _
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := b.orthonormal.2 (by simp)
  have : Nonempty (Matrix.nonInvertibleProjSet ℂ (Fin n)) := ⟨rankOneNIVertex he₀ he₁ he₀₁⟩
  refine SimpleGraph.Connected.mk fun p q ↦ ?_
  have hle : (matStrongNINumRadiusGraph n).edist p q ≤ 4 := by
    have h1 : (matStrongNINumRadiusGraph n).edist p q ≤
        (matStrongNINumRadiusGraph n).ediam := SimpleGraph.edist_le_ediam
    exact h1.trans (thm_4_3_diam_le_four hn)
  have hlt_top : (matStrongNINumRadiusGraph n).edist p q ≠ ⊤ :=
    ne_top_of_le_ne_top (by decide) hle
  obtain ⟨w⟩ := (matStrongNINumRadiusGraph n).exists_walk_of_edist_ne_top hlt_top
  exact ⟨w⟩

/-- **Theorem (`\label{prop4.5}`, isolated vertices)**: for `3 ≤ n`, a vertex `p` of
`matStrongNumRadiusGraph n` is isolated if and only if `IsUnit p.rep`. -/
theorem thm_4_2_isolated_iff {n : ℕ} (hn : 3 ≤ n) (p : ℙ ℂ (ComplexMat n)) :
    (∀ q : ℙ ℂ (ComplexMat n), ¬ (matStrongNumRadiusGraph n).Adj p q) ↔ IsUnit p.rep := by
  refine ⟨fun hiso ↦ ?_, mat_isolated_of_isUnit⟩
  by_contra hnot
  obtain ⟨x, y, hx, hy, hxy, horth⟩ := prop_4_3 hn hnot p.rep_ne_zero
  let r₁ : ℙ ℂ (ComplexMat n) :=
    Projectivization.mk ℂ (Matrix.rankOne ℂ x y) (rankOne_ne_zero_of_unit hx hy)
  by_cases hp : p = r₁
  · let r₂ : ℙ ℂ (ComplexMat n) :=
      Projectivization.mk ℂ (Matrix.rankOne ℂ y x) (rankOne_ne_zero_of_unit hy hx)
    have hne : r₁ ≠ r₂ := by
      intro heq
      rw [Projectivization.mk_eq_mk_iff] at heq
      obtain ⟨c, hc⟩ := heq
      have happly := congrArg
        (fun M : ComplexMat n ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ) M) x) hc
      simp only [Units.smul_def, map_smul, smul_apply, Matrix.toEuclideanCLM_rankOne,
        InnerProductSpace.rankOne_apply, inner_eq_zero_symm.mp hxy, zero_smul,
        inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow, one_smul] at happly
      have hy0 : y = 0 := (smul_eq_zero.mp happly).resolve_left c.ne_zero
      rw [hy0, norm_zero] at hy
      exact zero_ne_one hy
    have horth12 := matMutualStrongNumRadiusOrth_rankOne_of_inner_eq_zero hx hy hxy hy hx
      (inner_eq_zero_symm.mp hxy) hxy
    rw [matMutualStrongNumRadiusOrth_iff] at horth12
    refine hiso r₂ ?_
    rw [hp, matStrongNumRadiusGraph_eq, Matrix.strongNumRadiusOrthograph_adj_mk]
    exact ⟨hne, horth12.1, horth12.2⟩
  · rw [matMutualStrongNumRadiusOrth_iff] at horth
    refine hiso r₁ ?_
    rw [matStrongNumRadiusGraph_eq, ← p.mk_rep, Matrix.strongNumRadiusOrthograph_adj_mk]
    exact ⟨fun h ↦ hp (by rw [← p.mk_rep, h]), horth.2, horth.1⟩

/-- **Theorem (`\label{prop4.5}`, connected components)**: for `3 ≤ n`, every connected component
of `matStrongNumRadiusGraph n` is either a singleton `{p}` with `IsUnit p.rep` or the full
singular vertex set `Matrix.nonInvertibleProjSet ℂ (Fin n)`. -/
theorem thm_4_2_components {n : ℕ} (hn : 3 ≤ n)
    (c : (matStrongNumRadiusGraph n).ConnectedComponent) :
    (∃ p : ℙ ℂ (ComplexMat n), IsUnit p.rep ∧ c.supp = {p}) ∨
      c.supp = Matrix.nonInvertibleProjSet ℂ (Fin n) := by
  let p := c.out
  have hc : c = (matStrongNumRadiusGraph n).connectedComponentMk p := c.out_eq.symm
  by_cases hunit : IsUnit p.rep
  · left
    refine ⟨p, hunit, ?_⟩
    ext q
    rw [hc, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq, Set.mem_singleton_iff]
    exact ⟨fun hr ↦ (eq_of_reachable_of_isolated (mat_isolated_of_isUnit hunit) hr.symm).symm,
      fun hq ↦ hq ▸ SimpleGraph.Reachable.refl q⟩
  · right
    ext q
    rw [hc, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq, Matrix.mem_nonInvertibleProjSet_iff_rep]
    refine ⟨fun hr hqunit ↦ hunit ?_, fun hqnot ↦ ?_⟩
    · have heq := eq_of_reachable_of_isolated (mat_isolated_of_isUnit hqunit) hr
      rw [heq] at hqunit
      exact hqunit
    · let up : Matrix.nonInvertibleProjSet ℂ (Fin n) :=
        ⟨p, Matrix.mem_nonInvertibleProjSet_iff_rep.mpr hunit⟩
      let uq : Matrix.nonInvertibleProjSet ℂ (Fin n) :=
        ⟨q, Matrix.mem_nonInvertibleProjSet_iff_rep.mpr hqnot⟩
      obtain ⟨w⟩ := (thm_4_2_connected hn).preconnected up uq
      let f : matStrongNINumRadiusGraph n →g matStrongNumRadiusGraph n :=
        { toFun := Subtype.val
          map_rel' := fun h ↦ by
            rw [matStrongNINumRadiusGraph_eq, SimpleGraph.comap_adj] at h
            exact h }
      exact ⟨(w.map f).reverse⟩

end GraphResults

end Papers.arxiv_2610_33422
