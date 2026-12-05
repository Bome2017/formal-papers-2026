module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Taghavi, "Zero-divisor graphs and
   zero-divisor real rank of $C^*$-algebras", arXiv:2610.15160,
   https://arxiv.org/abs/2610.15160. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Calkin
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Papers.arxiv_2610_15160.Defs

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Positive Zero-Divisor Graphs of the Calkin Algebra and $\mathcal{B}(H)$

This module formalizes Section 2 (Lemmas 2.1--2.3 and Theorem 2.1) of Ali Taghavi,
*"Zero-divisor graphs and zero-divisor real rank of $C^*$-algebras"* (`arXiv:2610.15160`,
`Positive_Graph-ZDRR.tex`, lines 166--595):

1. **Lemma 2.1 (`exists_infiniteDimensional_orthogonal_closedSubspaces`)**: Any two
   infinite-dimensional closed subspaces $H_1, H_2 \le H$ of a complex Hilbert space contain
   infinite-dimensional orthogonal closed subspaces $L \le H_1$ and $F \le H_2$ with $L \perp F$.
2. **Lemma 2.2 (`isPositiveZeroDivisor_calkinMk_starProjection`)**: For a closed subspace
   $H_0 \le H$ with both $H_0$ and $H_0^\perp$ infinite-dimensional, the Calkin class
   $\pi(p_{H_0})$ of its orthogonal projection is a positive zero divisor in
   $\mathcal{B}(H)/\mathcal{K}(H)$.
3. **Lemma 2.3 (`quotient_posPart_negPart_lift`, `exists_orthogonal_nonneg_lifts`)**: Lifting
   orthogonal positive elements $e, f \in (A/J)_+$ ($e f = 0$) along a $C^*$-algebra quotient
   $\pi : A \to A/J$ via $(x - y)^+$ and $(x - y)^-$, preserving positivity, orthogonality, and
   operator norms.
4. **Theorem 2.1 (`connected_posZeroDivisorGraph_calkinAlgebra`,
   `ediam_posZeroDivisorGraph_calkinAlgebra`, `diam_posZeroDivisorGraph_calkinAlgebra`,
   `connected_posZeroDivisorGraph_clm_of_three_le_rank`,
   `ediam_posZeroDivisorGraph_clm_of_three_le_rank`,
   `diam_posZeroDivisorGraph_clm_of_three_le_rank`, `posZeroDivisorGraph_bounded_and_calkin`)**:
   - For any infinite-dimensional complex Hilbert space $H$,
     $\Gamma_+(\mathcal{B}(H)/\mathcal{K}(H))$ is connected with diameter $3$.
   - For any complex Hilbert space $H$ with $\dim H \ge 3$ (in particular, any infinite-dimensional
     $H$), $\Gamma_+(\mathcal{B}(H))$ is connected with diameter $4$.
-/

public section

namespace Papers.arxiv_2610_15160

open scoped CStarAlgebra InnerProductSpace Cardinal

/-! ### Section 1: Lemma 2.1 — Orthogonal Infinite-Dimensional Closed Subspaces -/

section Lemma2_1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma exists_unit_mem_inf_orthogonal_of_not_finiteDimensional
    {M S : Submodule ℂ H} (hM : ¬ FiniteDimensional ℂ M) [FiniteDimensional ℂ S] :
    ∃ v : H, v ∈ M ∧ v ∈ Sᗮ ∧ ‖v‖ = 1 := by
  have hne : M ⊓ Sᗮ ≠ ⊥ := by
    intro hbot
    let f : M →ₗ[ℂ] S := S.orthogonalProjectionOnto.toLinearMap.comp M.subtype
    have hker : LinearMap.ker f = ⊥ := by
      ext ⟨x, hxM⟩
      simp only [LinearMap.mem_ker, Submodule.mem_bot, f, LinearMap.comp_apply,
        Submodule.subtype_apply, ContinuousLinearMap.coe_coe,
        Submodule.orthogonalProjectionOnto_eq_zero_iff]
      refine ⟨fun hxS ↦ ?_, fun h0 ↦ ?_⟩
      · have hmem : x ∈ M ⊓ Sᗮ := ⟨hxM, hxS⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact Subtype.ext hmem
      · have hx0 : x = 0 := congrArg Subtype.val h0
        rw [hx0]
        exact Sᗮ.zero_mem
    have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hker
    exact hM (FiniteDimensional.of_injective f hinj)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨(‖w‖⁻¹ : ℂ) • w, (M ⊓ Sᗮ).smul_mem _ hw |>.1, (M ⊓ Sᗮ).smul_mem _ hw |>.2, ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]

private noncomputable def alternatingOrthoSeq {H₁ H₂ : Submodule ℂ H}
    (h₁ : ¬ FiniteDimensional ℂ H₁) (h₂ : ¬ FiniteDimensional ℂ H₂) :
    ℕ → H
  | 0 =>
    (exists_unit_mem_inf_orthogonal_of_not_finiteDimensional (S := (⊥ : Submodule ℂ H)) h₁).choose
  | n + 1 =>
    let prev : Fin (n + 1) → H := fun i ↦ alternatingOrthoSeq h₁ h₂ i.1
    let S : Submodule ℂ H := Submodule.span ℂ (Set.range prev)
    have _ : FiniteDimensional ℂ S :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range prev)
    if Even (n + 1) then
      (exists_unit_mem_inf_orthogonal_of_not_finiteDimensional (S := S) h₁).choose
    else
      (exists_unit_mem_inf_orthogonal_of_not_finiteDimensional (S := S) h₂).choose

private lemma alternatingOrthoSeq_spec {H₁ H₂ : Submodule ℂ H}
    (h₁ : ¬ FiniteDimensional ℂ H₁) (h₂ : ¬ FiniteDimensional ℂ H₂) (k : ℕ) :
    (Even k → alternatingOrthoSeq h₁ h₂ k ∈ H₁) ∧
    (¬ Even k → alternatingOrthoSeq h₁ h₂ k ∈ H₂) ∧
    (∀ j < k, ⟪alternatingOrthoSeq h₁ h₂ j, alternatingOrthoSeq h₁ h₂ k⟫_ℂ = 0) ∧
    ‖alternatingOrthoSeq h₁ h₂ k‖ = 1 := by
  cases k with
  | zero =>
    have heq : alternatingOrthoSeq h₁ h₂ 0 =
        (exists_unit_mem_inf_orthogonal_of_not_finiteDimensional
          (S := (⊥ : Submodule ℂ H)) h₁).choose := by
      simp only [alternatingOrthoSeq]
    rw [heq]
    have hspec :=
      (exists_unit_mem_inf_orthogonal_of_not_finiteDimensional
        (S := (⊥ : Submodule ℂ H)) h₁).choose_spec
    exact ⟨fun _ ↦ hspec.1, fun hne ↦ absurd Even.zero hne, fun j hj ↦ by omega, hspec.2.2⟩
  | succ n =>
    let prev : Fin (n + 1) → H := fun i ↦ alternatingOrthoSeq h₁ h₂ i.1
    let S : Submodule ℂ H := Submodule.span ℂ (Set.range prev)
    have _ : FiniteDimensional ℂ S :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range prev)
    by_cases he : Even (n + 1)
    · have hspec :=
        (exists_unit_mem_inf_orthogonal_of_not_finiteDimensional (S := S) h₁).choose_spec
      have heq : alternatingOrthoSeq h₁ h₂ (n + 1) =
          (exists_unit_mem_inf_orthogonal_of_not_finiteDimensional (S := S) h₁).choose := by
        simp only [alternatingOrthoSeq, he, ↓reduceIte]
      rw [heq]
      refine ⟨fun _ ↦ hspec.1, fun hne ↦ absurd he hne, fun j hj ↦ ?_, hspec.2.2⟩
      have hmem : alternatingOrthoSeq h₁ h₂ j ∈ S :=
        Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      exact hspec.2.1 _ hmem
    · have hspec :=
        (exists_unit_mem_inf_orthogonal_of_not_finiteDimensional (S := S) h₂).choose_spec
      have heq : alternatingOrthoSeq h₁ h₂ (n + 1) =
          (exists_unit_mem_inf_orthogonal_of_not_finiteDimensional (S := S) h₂).choose := by
        simp only [alternatingOrthoSeq, he, ↓reduceIte]
      rw [heq]
      refine ⟨fun h ↦ absurd h he, fun _ ↦ hspec.1, fun j hj ↦ ?_, hspec.2.2⟩
      have hmem : alternatingOrthoSeq h₁ h₂ j ∈ S :=
        Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      exact hspec.2.1 _ hmem

private lemma orthonormal_alternatingOrthoSeq {H₁ H₂ : Submodule ℂ H}
    (h₁ : ¬ FiniteDimensional ℂ H₁) (h₂ : ¬ FiniteDimensional ℂ H₂) :
    Orthonormal ℂ (alternatingOrthoSeq h₁ h₂) := by
  refine ⟨fun k ↦ (alternatingOrthoSeq_spec h₁ h₂ k).2.2.2, fun {i j} hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (alternatingOrthoSeq_spec h₁ h₂ j).2.2.1 i hlt
  · rw [← inner_conj_symm, (alternatingOrthoSeq_spec h₁ h₂ i).2.2.1 j hgt, map_zero]

private lemma not_finiteDimensional_topologicalClosure_span_of_orthonormal
    {v : ℕ → H} (hv : Orthonormal ℂ v) :
    ¬ FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
  intro hfin
  let M : Submodule ℂ H := (Submodule.span ℂ (Set.range v)).topologicalClosure
  let w : ℕ → M :=
    fun n ↦ ⟨v n, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)⟩
  have hw_li : LinearIndependent ℂ w := by
    have hcomp : (M.subtype : M → H) ∘ w = v := rfl
    exact LinearIndependent.of_comp M.subtype (hcomp.symm ▸ hv.linearIndependent)
  have hrank : ℵ₀ ≤ Module.rank ℂ M := hw_li.aleph0_le_rank
  have hlt : Module.rank ℂ M < ℵ₀ := Module.rank_lt_aleph0 ℂ M
  exact not_lt_of_ge hrank hlt

/-- **Lemma 2.1** (`Positive_Graph-ZDRR.tex`, lines 168--228): Let $H_1$ and $H_2$ be
infinite-dimensional closed subspaces of a complex Hilbert space $H$. Then there exist
infinite-dimensional closed subspaces $L \le H_1$ and $F \le H_2$ such that $L \perp F$. -/
theorem exists_infiniteDimensional_orthogonal_closedSubspaces
    {H₁ H₂ : Submodule ℂ H} (h₁_closed : IsClosed (H₁ : Set H))
    (h₂_closed : IsClosed (H₂ : Set H)) (h₁ : ¬ FiniteDimensional ℂ H₁)
    (h₂ : ¬ FiniteDimensional ℂ H₂) :
    ∃ L F : Submodule ℂ H,
      IsClosed (L : Set H) ∧ IsClosed (F : Set H) ∧
      L ≤ H₁ ∧ F ≤ H₂ ∧ ¬ FiniteDimensional ℂ L ∧ ¬ FiniteDimensional ℂ F ∧ L ⟂ F := by
  let v := alternatingOrthoSeq h₁ h₂
  have hv : Orthonormal ℂ v := orthonormal_alternatingOrthoSeq h₁ h₂
  let e : ℕ → H := fun n ↦ v (2 * n)
  let f : ℕ → H := fun n ↦ v (2 * n + 1)
  have he_ortho : Orthonormal ℂ e := hv.comp (fun n ↦ 2 * n) (fun m n h ↦ by dsimp at h; omega)
  have hf_ortho : Orthonormal ℂ f := hv.comp (fun n ↦ 2 * n + 1) (fun m n h ↦ by dsimp at h; omega)
  let L : Submodule ℂ H := (Submodule.span ℂ (Set.range e)).topologicalClosure
  let F : Submodule ℂ H := (Submodule.span ℂ (Set.range f)).topologicalClosure
  have hL_closed : IsClosed (L : Set H) := Submodule.isClosed_topologicalClosure _
  have hF_closed : IsClosed (F : Set H) := Submodule.isClosed_topologicalClosure _
  have hL_le : L ≤ H₁ := by
    refine Submodule.topologicalClosure_minimal _ ?_ h₁_closed
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact (alternatingOrthoSeq_spec h₁ h₂ (2 * n)).1 ⟨n, by omega⟩
  have hF_le : F ≤ H₂ := by
    refine Submodule.topologicalClosure_minimal _ ?_ h₂_closed
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact (alternatingOrthoSeq_spec h₁ h₂ (2 * n + 1)).2.1 (by intro ⟨k, hk⟩; omega)
  have hL_inf : ¬ FiniteDimensional ℂ L :=
    not_finiteDimensional_topologicalClosure_span_of_orthonormal he_ortho
  have hF_inf : ¬ FiniteDimensional ℂ F :=
    not_finiteDimensional_topologicalClosure_span_of_orthonormal hf_ortho
  have hLF_ortho : L ⟂ F := by
    rw [Submodule.isOrtho_iff_le]
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal']
    have hF_le_orth : F ≤ (ℂ ∙ e m)ᗮ := by
      refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hv.2 (show 2 * m ≠ 2 * n + 1 by omega)
    intro y hyF
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hF_le_orth hyF)
  exact ⟨L, F, hL_closed, hF_closed, hL_le, hF_le, hL_inf, hF_inf, hLF_ortho⟩

end Lemma2_1

/-! ### Section 2: Lemma 2.2 — Calkin Projections as Positive Zero Divisors -/

section Lemma2_2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma isCompactOperator_starProjection_iff_finiteDimensional
    (H₀ : Submodule ℂ H) [H₀.HasOrthogonalProjection] :
    IsCompactOperator (H₀.starProjection : H → H) ↔ FiniteDimensional ℂ H₀ := by
  refine ⟨fun hK ↦ ?_, fun hfin ↦ ?_⟩
  · have hid : IsCompactOperator (id : H₀ → H₀) := by
      have hcomp : IsCompactOperator
          ((H₀.orthogonalProjectionOnto.comp H₀.subtypeL : H₀ →L[ℂ] H₀) : H₀ → H₀) := by
        have h1 : IsCompactOperator (H₀.starProjection ∘ H₀.subtypeL) :=
          hK.comp_clm H₀.subtypeL
        have h2 : IsCompactOperator
            (H₀.orthogonalProjectionOnto ∘ (H₀.starProjection ∘ H₀.subtypeL)) :=
          h1.clm_comp H₀.orthogonalProjectionOnto
        have heq : (H₀.orthogonalProjectionOnto ∘ (H₀.starProjection ∘ H₀.subtypeL)) =
            (H₀.orthogonalProjectionOnto.comp H₀.subtypeL : H₀ → H₀) := by
          ext x
          simp [Submodule.starProjection_mem_subspace_eq_self]
        rwa [heq] at h2
      have hid_eq : (H₀.orthogonalProjectionOnto.comp H₀.subtypeL : H₀ → H₀) = id := by
        ext x
        simp
      rwa [hid_eq] at hcomp
    exact FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ) hid
  · have hfr : (H₀.starProjection : H →ₗ[ℂ] H).HasFiniteRange := by
      have hrange : LinearMap.range (H₀.starProjection : H →ₗ[ℂ] H) = H₀ :=
        Submodule.range_starProjection H₀
      rw [LinearMap.HasFiniteRange, hrange]
      exact (Submodule.fg_iff_finiteDimensional H₀).mpr hfin
    exact hfr.isCompactOperator

private lemma calkinMk_nonneg_of_nonneg {T : H →L[ℂ] H} (hT : 0 ≤ T) :
    0 ≤ ContinuousLinearMap.calkinMk ℂ H T := by
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT
  rw [map_mul, ← ContinuousLinearMap.star_calkinMk]
  exact star_mul_self_nonneg _

/-- **Lemma 2.2** (`Positive_Graph-ZDRR.tex`, lines 230--270): Let $H_0$ be an infinite-dimensional
closed subspace of a complex Hilbert space $H$ such that $H_0^\perp$ is also infinite-dimensional.
Then the image $\pi(p_{H_0})$ of its orthogonal projection $p_{H_0}$ in the Calkin algebra
$\mathcal{B}(H)/\mathcal{K}(H)$ is a positive zero divisor. -/
theorem isPositiveZeroDivisor_calkinMk_starProjection
    (H₀ : Submodule ℂ H) [H₀.HasOrthogonalProjection]
    (h₀ : ¬ FiniteDimensional ℂ H₀) (h₀_perp : ¬ FiniteDimensional ℂ H₀ᗮ) :
    IsPositiveZeroDivisor (ContinuousLinearMap.calkinMk ℂ H H₀.starProjection) := by
  have hp_nonneg : 0 ≤ H₀.starProjection :=
    (isStarProjection_starProjection (U := H₀)).nonneg
  have hq_nonneg : 0 ≤ H₀ᗮ.starProjection :=
    (isStarProjection_starProjection (U := H₀ᗮ)).nonneg
  have hp_ne : ContinuousLinearMap.calkinMk ℂ H H₀.starProjection ≠ 0 := by
    rw [ne_eq, ContinuousLinearMap.calkinMk_eq_zero_iff,
      isCompactOperator_starProjection_iff_finiteDimensional]
    exact h₀
  have hq_ne : ContinuousLinearMap.calkinMk ℂ H H₀ᗮ.starProjection ≠ 0 := by
    rw [ne_eq, ContinuousLinearMap.calkinMk_eq_zero_iff,
      isCompactOperator_starProjection_iff_finiteDimensional]
    exact h₀_perp
  have hpq : ContinuousLinearMap.calkinMk ℂ H H₀.starProjection *
      ContinuousLinearMap.calkinMk ℂ H H₀ᗮ.starProjection = 0 := by
    rw [← map_mul]
    have hmul : H₀.starProjection * H₀ᗮ.starProjection = 0 :=
      Submodule.IsOrtho.starProjection_comp_starProjection (Submodule.isOrtho_orthogonal_right H₀)
    rw [hmul, map_zero]
  exact isPositiveZeroDivisor_iff.mpr
    ⟨calkinMk_nonneg_of_nonneg hp_nonneg, hp_ne,
      ContinuousLinearMap.calkinMk ℂ H H₀ᗮ.starProjection,
      calkinMk_nonneg_of_nonneg hq_nonneg, hq_ne, hpq⟩

end Lemma2_2

/-! ### Section 3: Lemma 2.3 — Lifting Orthogonal Positive Elements Across $C^*$-Quotients -/

section Lemma2_3

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Lemma 2.3** (, `Positive_Graph-ZDRR.tex`, lines 277--298): Let $A$ be a
(possibly non-unital) $C^*$-algebra, $J$ a closed two-sided ideal of $A$, and $\pi : A \to A/J$ the
quotient map. Let $e, f \in (A/J)_+$ satisfy $e f = 0$, and let $x, y \in A_+$ satisfy
$\pi(x) = e$ and $\pi(y) = f$. Then $z = (x - y)^+$ and $w = (x - y)^-$ satisfy $z, w \ge 0$,
$z w = 0$, $\pi(z) = e$, $\pi(w) = f$, $\|z\| \le \|x\|$, and $\|w\| \le \|y\|$. -/
theorem quotient_posPart_negPart_lift (J : TwoSidedIdeal A) [IsClosed (J : Set A)]
    {e f : A ⧸ J} (he : 0 ≤ e) (hf : 0 ≤ f) (hef : e * f = 0)
    {x y : A} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hπx : TwoSidedIdeal.Quotient.mk J x = e) (hπy : TwoSidedIdeal.Quotient.mk J y = f) :
    0 ≤ (x - y)⁺ ∧ 0 ≤ (x - y)⁻ ∧ (x - y)⁺ * (x - y)⁻ = 0 ∧
    TwoSidedIdeal.Quotient.mk J (x - y)⁺ = e ∧
    TwoSidedIdeal.Quotient.mk J (x - y)⁻ = f ∧
    ‖(x - y)⁺‖ ≤ ‖x‖ ∧ ‖(x - y)⁻‖ ≤ ‖y‖ := by
  let π := TwoSidedIdeal.Quotient.mkStarAlgHom J
  have hπ_nonneg : ∀ a : A, 0 ≤ a → 0 ≤ π a := fun a ha ↦ by
    obtain ⟨c, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    rw [map_mul, map_star]
    exact star_mul_self_nonneg _
  have hxy_sa : IsSelfAdjoint (x - y) :=
    (IsSelfAdjoint.of_nonneg hx).sub (IsSelfAdjoint.of_nonneg hy)
  have hπ_sub : π (x - y)⁺ - π (x - y)⁻ = e - f := by
    rw [← map_sub, CFC.posPart_sub_negPart (x - y) hxy_sa, map_sub,
      TwoSidedIdeal.Quotient.mkStarAlgHom_apply,
      TwoSidedIdeal.Quotient.mkStarAlgHom_apply, hπx, hπy]
  have hπ_mul : π (x - y)⁺ * π (x - y)⁻ = 0 := by
    rw [← map_mul, CFC.posPart_mul_negPart, map_zero]
  have huniq_ef := CFC.posPart_negPart_unique (a := e - f) (b := e) (c := f) rfl hef he hf
  have huniq_zw := CFC.posPart_negPart_unique (a := e - f) (b := π (x - y)⁺) (c := π (x - y)⁻)
    hπ_sub.symm hπ_mul (hπ_nonneg _ (CFC.posPart_nonneg _)) (hπ_nonneg _ (CFC.negPart_nonneg _))
  have hπ_pos : TwoSidedIdeal.Quotient.mk J (x - y)⁺ = e := by
    rw [← TwoSidedIdeal.Quotient.mkStarAlgHom_apply J (x - y)⁺]
    exact huniq_zw.1.symm.trans huniq_ef.1
  have hπ_neg : TwoSidedIdeal.Quotient.mk J (x - y)⁻ = f := by
    rw [← TwoSidedIdeal.Quotient.mkStarAlgHom_apply J (x - y)⁻]
    exact huniq_zw.2.symm.trans huniq_ef.2
  have hnorm_pos : ‖(x - y)⁺‖ ≤ ‖x‖ := by
    have hle : x - y ≤ x := sub_le_self x hy
    calc ‖(x - y)⁺‖ ≤ ‖x⁺‖ := CStarAlgebra.norm_posPart_mono hle
      _ = ‖x‖ := by rw [(CFC.posPart_eq_self x).mpr hx]
  have hnorm_neg : ‖(x - y)⁻‖ ≤ ‖y‖ := by
    have hle : y - x ≤ y := sub_le_self y hx
    calc ‖(x - y)⁻‖ = ‖(y - x)⁺‖ := by rw [← CFC.posPart_neg, neg_sub]
      _ ≤ ‖y⁺‖ := CStarAlgebra.norm_posPart_mono hle
      _ = ‖y‖ := by rw [(CFC.posPart_eq_self y).mpr hy]
  exact ⟨CFC.posPart_nonneg (x - y), CFC.negPart_nonneg (x - y),
    CFC.posPart_mul_negPart (x - y), hπ_pos, hπ_neg, hnorm_pos, hnorm_neg⟩

/-- Lifting any positive element of $A/J$ to a positive element of $A$: if $0 \le e \in A/J$, write
$e = c^* c$ and lift $c$ to $a \in A$, then $a^* a \ge 0$ lifts $e$. -/
theorem exists_nonneg_lift (J : TwoSidedIdeal A) [IsClosed (J : Set A)]
    {e : A ⧸ J} (he : 0 ≤ e) :
    ∃ x : A, 0 ≤ x ∧ TwoSidedIdeal.Quotient.mk J x = e := by
  obtain ⟨c, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp he
  obtain ⟨a, ha⟩ := TwoSidedIdeal.Quotient.mkStarAlgHom_surjective J c
  refine ⟨star a * a, star_mul_self_nonneg a, ?_⟩
  rw [← TwoSidedIdeal.Quotient.mkStarAlgHom_apply, map_mul, map_star, ha]

/-- Corollary of Lemma 2.3: any two orthogonal positive elements $e, f \in (A/J)_+$ ($e f = 0$)
admit orthogonal positive lifts $z, w \in A_+$ ($z w = 0$). -/
theorem exists_orthogonal_nonneg_lifts (J : TwoSidedIdeal A) [IsClosed (J : Set A)]
    {e f : A ⧸ J} (he : 0 ≤ e) (hf : 0 ≤ f) (hef : e * f = 0) :
    ∃ z w : A, 0 ≤ z ∧ 0 ≤ w ∧ z * w = 0 ∧
      TwoSidedIdeal.Quotient.mk J z = e ∧ TwoSidedIdeal.Quotient.mk J w = f := by
  obtain ⟨x, hx, hπx⟩ := exists_nonneg_lift J he
  obtain ⟨y, hy, hπy⟩ := exists_nonneg_lift J hf
  have h := quotient_posPart_negPart_lift J he hf hef hx hy hπx hπy
  exact ⟨(x - y)⁺, (x - y)⁻, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

end Lemma2_3

/-! ### Section 4: Theorem 2.1 (Calkin Algebra Part) -/

section Theorem2_1_Calkin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma not_finiteDimensional_ker_of_mul_eq_zero_of_not_compact
    {S S₁ : H →L[ℂ] H} (hSS₁ : S * S₁ = 0) (hS₁ : ¬ IsCompactOperator (S₁ : H → H)) :
    ¬ FiniteDimensional ℂ (LinearMap.ker (S : H →ₗ[ℂ] H)) := by
  intro hfin
  have hle : LinearMap.range (S₁ : H →ₗ[ℂ] H) ≤ LinearMap.ker (S : H →ₗ[ℂ] H) := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    have hx := ContinuousLinearMap.ext_iff.mp hSS₁ x
    simpa [ContinuousLinearMap.mul_def] using hx
  have hfin_range : FiniteDimensional ℂ (LinearMap.range (S₁ : H →ₗ[ℂ] H)) :=
    Submodule.finiteDimensional_of_le hle
  have hfr : (S₁ : H →ₗ[ℂ] H).HasFiniteRange :=
    (Submodule.fg_iff_finiteDimensional _).mpr hfin_range
  exact hS₁ hfr.isCompactOperator

omit [CompleteSpace H] in
private lemma clm_mul_starProjection_eq_zero_of_le_ker
    {S : H →L[ℂ] H} {L : Submodule ℂ H} [L.HasOrthogonalProjection]
    (hL : L ≤ LinearMap.ker (S : H →ₗ[ℂ] H)) :
    S * L.starProjection = 0 := by
  ext x
  change S (L.starProjection x) = 0
  exact hL (Submodule.starProjection_apply_mem L x)

private lemma starProjection_mul_clm_eq_zero_of_le_ker_of_nonneg
    {T : H →L[ℂ] H} (hT : 0 ≤ T) {F : Submodule ℂ H} [F.HasOrthogonalProjection]
    (hF : F ≤ LinearMap.ker (T : H →ₗ[ℂ] H)) :
    F.starProjection * T = 0 := by
  have hmul : T * F.starProjection = 0 := clm_mul_starProjection_eq_zero_of_le_ker hF
  exact (mul_eq_zero_comm_of_nonneg hT
    (isStarProjection_starProjection (U := F)).nonneg).mp hmul

private lemma edist_posZeroDivisorGraph_calkinAlgebra_le_three
    (S T : PositiveZeroDivisor (ContinuousLinearMap.CalkinAlgebra ℂ H)) :
    (posZeroDivisorGraph (ContinuousLinearMap.CalkinAlgebra ℂ H)).edist S T ≤ 3 := by
  obtain ⟨hS_pos, hS_ne, S₁, hS₁_pos, hS₁_ne, hSS₁⟩ := isPositiveZeroDivisor_iff.mp S.2
  obtain ⟨hT_pos, hT_ne, T₁, hT₁_pos, hT₁_ne, hTT₁⟩ := isPositiveZeroDivisor_iff.mp T.2
  obtain ⟨S', S₁', hS'_pos, hS₁'_pos, hS'S₁', hπS', hπS₁'⟩ :=
    exists_orthogonal_nonneg_lifts (ContinuousLinearMap.compactTwoSidedIdeal ℂ H)
      hS_pos hS₁_pos hSS₁
  obtain ⟨T', T₁', hT'_pos, hT₁'_pos, hT'T₁', hπT', hπT₁'⟩ :=
    exists_orthogonal_nonneg_lifts (ContinuousLinearMap.compactTwoSidedIdeal ℂ H)
      hT_pos hT₁_pos hTT₁
  rw [← ContinuousLinearMap.calkinMk_eq_quotientMk] at hπS' hπS₁' hπT' hπT₁'
  have hS₁'_nc : ¬ IsCompactOperator (S₁' : H → H) := by
    rw [← ContinuousLinearMap.calkinMk_eq_zero_iff (𝕜 := ℂ), hπS₁']
    exact hS₁_ne
  have hT₁'_nc : ¬ IsCompactOperator (T₁' : H → H) := by
    rw [← ContinuousLinearMap.calkinMk_eq_zero_iff (𝕜 := ℂ), hπT₁']
    exact hT₁_ne
  have hkerS_inf : ¬ FiniteDimensional ℂ (LinearMap.ker (S' : H →ₗ[ℂ] H)) :=
    not_finiteDimensional_ker_of_mul_eq_zero_of_not_compact hS'S₁' hS₁'_nc
  have hkerT_inf : ¬ FiniteDimensional ℂ (LinearMap.ker (T' : H →ₗ[ℂ] H)) :=
    not_finiteDimensional_ker_of_mul_eq_zero_of_not_compact hT'T₁' hT₁'_nc
  have hkerS_closed : IsClosed ((LinearMap.ker (S' : H →ₗ[ℂ] H)) : Set H) :=
    S'.isClosed_ker
  have hkerT_closed : IsClosed ((LinearMap.ker (T' : H →ₗ[ℂ] H)) : Set H) :=
    T'.isClosed_ker
  obtain ⟨L, F, hL_closed, hF_closed, hL_le, hF_le, hL_inf, hF_inf, hLF_ortho⟩ :=
    exists_infiniteDimensional_orthogonal_closedSubspaces
      hkerS_closed hkerT_closed hkerS_inf hkerT_inf
  have : L.HasOrthogonalProjection :=
    (Submodule.hasOrthogonalProjection_iff_isClosed (U := L)).mpr hL_closed
  have : F.HasOrthogonalProjection :=
    (Submodule.hasOrthogonalProjection_iff_isClosed (U := F)).mpr hF_closed
  have hL_perp_inf : ¬ FiniteDimensional ℂ Lᗮ := fun hfin ↦
    hF_inf (Submodule.finiteDimensional_of_le (Submodule.isOrtho_iff_le.mp hLF_ortho.symm))
  have hF_perp_inf : ¬ FiniteDimensional ℂ Fᗮ := fun hfin ↦
    hL_inf (Submodule.finiteDimensional_of_le (Submodule.isOrtho_iff_le.mp hLF_ortho))
  let πL : PositiveZeroDivisor (ContinuousLinearMap.CalkinAlgebra ℂ H) :=
    ⟨ContinuousLinearMap.calkinMk ℂ H L.starProjection,
      isPositiveZeroDivisor_calkinMk_starProjection L hL_inf hL_perp_inf⟩
  let πF : PositiveZeroDivisor (ContinuousLinearMap.CalkinAlgebra ℂ H) :=
    ⟨ContinuousLinearMap.calkinMk ℂ H F.starProjection,
      isPositiveZeroDivisor_calkinMk_starProjection F hF_inf hF_perp_inf⟩
  have hAdj1 : (posZeroDivisorGraph (ContinuousLinearMap.CalkinAlgebra ℂ H)).Adj S πL := by
    rw [posZeroDivisorGraph_adj]
    change (S : ContinuousLinearMap.CalkinAlgebra ℂ H) *
      ContinuousLinearMap.calkinMk ℂ H L.starProjection = 0
    rw [← hπS', ← map_mul, clm_mul_starProjection_eq_zero_of_le_ker hL_le, map_zero]
  have hAdj2 : (posZeroDivisorGraph (ContinuousLinearMap.CalkinAlgebra ℂ H)).Adj πL πF := by
    rw [posZeroDivisorGraph_adj]
    change ContinuousLinearMap.calkinMk ℂ H L.starProjection *
      ContinuousLinearMap.calkinMk ℂ H F.starProjection = 0
    rw [← map_mul]
    have hmul : L.starProjection * F.starProjection = 0 :=
      Submodule.IsOrtho.starProjection_comp_starProjection hLF_ortho
    rw [hmul, map_zero]
  have hAdj3 : (posZeroDivisorGraph (ContinuousLinearMap.CalkinAlgebra ℂ H)).Adj πF T := by
    rw [posZeroDivisorGraph_adj]
    change ContinuousLinearMap.calkinMk ℂ H F.starProjection *
      (T : ContinuousLinearMap.CalkinAlgebra ℂ H) = 0
    rw [← hπT', ← map_mul,
      starProjection_mul_clm_eq_zero_of_le_ker_of_nonneg hT'_pos hF_le, map_zero]
  let w : (posZeroDivisorGraph (ContinuousLinearMap.CalkinAlgebra ℂ H)).Walk S T :=
    SimpleGraph.Walk.cons hAdj1 (SimpleGraph.Walk.cons hAdj2 (SimpleGraph.Walk.cons hAdj3 .nil))
  exact (SimpleGraph.edist_le w).trans_eq (by simp [w])

private lemma exists_three_orthogonal_infiniteDimensional_closedSubspaces
    (hH : ¬ FiniteDimensional ℂ H) :
    ∃ E F G : Submodule ℂ H,
      IsClosed (E : Set H) ∧ IsClosed (F : Set H) ∧ IsClosed (G : Set H) ∧
      ¬ FiniteDimensional ℂ E ∧ ¬ FiniteDimensional ℂ F ∧ ¬ FiniteDimensional ℂ G ∧
      E ⟂ F ∧ E ⟂ G ∧ F ⟂ G ∧ E ⊔ F ⊔ G = ⊤ := by
  have htop_closed : IsClosed ((⊤ : Submodule ℂ H) : Set H) := isClosed_univ
  have htop_inf : ¬ FiniteDimensional ℂ (⊤ : Submodule ℂ H) := fun hfin ↦
    hH (Module.Finite.equiv Submodule.topEquiv)
  obtain ⟨E, K, hE_cl, hK_cl, _, _, hE_inf, hK_inf, hEK_ortho⟩ :=
    exists_infiniteDimensional_orthogonal_closedSubspaces
      htop_closed htop_closed htop_inf htop_inf
  have : E.HasOrthogonalProjection :=
    (Submodule.hasOrthogonalProjection_iff_isClosed (U := E)).mpr hE_cl
  have hE_perp_cl : IsClosed (Eᗮ : Set H) := Submodule.isClosed_orthogonal E
  have hE_perp_inf : ¬ FiniteDimensional ℂ Eᗮ := fun hfin ↦
    hK_inf (Submodule.finiteDimensional_of_le (Submodule.isOrtho_iff_le.mp hEK_ortho.symm))
  obtain ⟨F, G₀, hF_cl, hG₀_cl, hF_le, hG₀_le, hF_inf, hG₀_inf, hFG₀_ortho⟩ :=
    exists_infiniteDimensional_orthogonal_closedSubspaces
      hE_perp_cl hE_perp_cl hE_perp_inf hE_perp_inf
  have : F.HasOrthogonalProjection :=
    (Submodule.hasOrthogonalProjection_iff_isClosed (U := F)).mpr hF_cl
  let G : Submodule ℂ H := Eᗮ ⊓ Fᗮ
  have hG_cl : IsClosed (G : Set H) :=
    hE_perp_cl.inter (Submodule.isClosed_orthogonal F)
  have hG₀_le_G : G₀ ≤ G :=
    le_inf hG₀_le (Submodule.isOrtho_iff_le.mp hFG₀_ortho.symm)
  have hG_inf : ¬ FiniteDimensional ℂ G := fun hfin ↦
    hG₀_inf (Submodule.finiteDimensional_of_le hG₀_le_G)
  have hEF : E ⟂ F := (Submodule.isOrtho_iff_le.mpr hF_le).symm
  have hEG : E ⟂ G := (Submodule.isOrtho_iff_le.mpr inf_le_left).symm
  have hFG : F ⟂ G := (Submodule.isOrtho_iff_le.mpr inf_le_right).symm
  have hsup : E ⊔ F ⊔ G = ⊤ := by
    have hFG_eq : F ⊔ G = Eᗮ := by
      dsimp only [G]
      rw [inf_comm]
      exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hF_le
    rw [sup_assoc, hFG_eq]
    exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
  exact ⟨E, F, G, hE_cl, hF_cl, hG_cl, hE_inf, hF_inf, hG_inf, hEF, hEG, hFG, hsup⟩

private lemma exists_calkin_pair_edist_gt_two (hH : ¬ FiniteDimensional ℂ H) :
    ∃ S T : PositiveZeroDivisor (ContinuousLinearMap.CalkinAlgebra ℂ H),
      2 < (posZeroDivisorGraph (ContinuousLinearMap.CalkinAlgebra ℂ H)).edist S T := by
  obtain ⟨E, F, G, hE_cl, hF_cl, hG_cl, hE_inf, hF_inf, hG_inf, hEF, hEG, hFG, hsup⟩ :=
    exists_three_orthogonal_infiniteDimensional_closedSubspaces hH
  have : E.HasOrthogonalProjection :=
    (Submodule.hasOrthogonalProjection_iff_isClosed (U := E)).mpr hE_cl
  have : F.HasOrthogonalProjection :=
    (Submodule.hasOrthogonalProjection_iff_isClosed (U := F)).mpr hF_cl
  have : G.HasOrthogonalProjection :=
    (Submodule.hasOrthogonalProjection_iff_isClosed (U := G)).mpr hG_cl
  let H₀ : Submodule ℂ H := Gᗮ
  let H₁ : Submodule ℂ H := Fᗮ
  have hH₀_inf : ¬ FiniteDimensional ℂ H₀ := fun hfin ↦
    hE_inf (Submodule.finiteDimensional_of_le (Submodule.isOrtho_iff_le.mp hEG))
  have hH₀_perp_inf : ¬ FiniteDimensional ℂ H₀ᗮ := by
    dsimp only [H₀]
    rw [Submodule.orthogonal_orthogonal (K := G)]
    exact hG_inf
  have hH₁_inf : ¬ FiniteDimensional ℂ H₁ := fun hfin ↦
    hE_inf (Submodule.finiteDimensional_of_le (Submodule.isOrtho_iff_le.mp hEF))
  have hH₁_perp_inf : ¬ FiniteDimensional ℂ H₁ᗮ := by
    dsimp only [H₁]
    rw [Submodule.orthogonal_orthogonal (K := F)]
    exact hF_inf
  let p₀ : H →L[ℂ] H := H₀.starProjection
  let p₁ : H →L[ℂ] H := H₁.starProjection
  let p₂ : H →L[ℂ] H := G.starProjection
  have hp₀_add_p₂ : p₀ + p₂ = 1 := by
    dsimp only [p₀, p₂, H₀]
    rw [Submodule.starProjection_orthogonal' G, sub_add_cancel]
  have hG_le_H₁ : G ≤ H₁ := Submodule.isOrtho_iff_le.mp hFG.symm
  have hp₁p₂ : p₁ * p₂ = p₂ := by
    have hcomp : p₂ ∘L p₁ = p₂ := Submodule.starProjection_comp_starProjection_of_le hG_le_H₁
    have hp₁_sa : star p₁ = p₁ := (isStarProjection_starProjection (U := H₁)).isSelfAdjoint.star_eq
    have hp₂_sa : star p₂ = p₂ := (isStarProjection_starProjection (U := G)).isSelfAdjoint.star_eq
    have hmul : p₂ * p₁ = p₂ := hcomp
    have hst := congrArg star hmul
    rwa [star_mul, hp₁_sa, hp₂_sa] at hst
  have hp₀p₁_eq : p₀ * p₁ = E.starProjection := by
    ext x
    change H₀.starProjection (H₁.starProjection x) = E.starProjection x
    have hmem : x ∈ E ⊔ F ⊔ G := by rw [hsup]; trivial
    rw [Submodule.mem_sup] at hmem
    obtain ⟨ef, hef, g, hg, rfl⟩ := hmem
    rw [Submodule.mem_sup] at hef
    obtain ⟨e, he, f, hf, rfl⟩ := hef
    have he_H₀ : e ∈ H₀ := Submodule.isOrtho_iff_le.mp hEG he
    have he_H₁ : e ∈ H₁ := Submodule.isOrtho_iff_le.mp hEF he
    have hf_H₁_perp : f ∈ H₁ᗮ := by
      dsimp only [H₁]
      rwa [Submodule.orthogonal_orthogonal (K := F)]
    have hg_H₀_perp : g ∈ H₀ᗮ := by
      dsimp only [H₀]
      rwa [Submodule.orthogonal_orthogonal (K := G)]
    have hg_H₁ : g ∈ H₁ := hG_le_H₁ hg
    have hf_E_perp : f ∈ Eᗮ := Submodule.isOrtho_iff_le.mp hEF.symm hf
    have hg_E_perp : g ∈ Eᗮ := Submodule.isOrtho_iff_le.mp hEG.symm hg
    simp only [map_add, Submodule.starProjection_eq_self_iff.mpr he_H₁,
      Submodule.starProjection_eq_self_iff.mpr hg_H₁,
      Submodule.starProjection_eq_self_iff.mpr he_H₀,
      Submodule.starProjection_eq_self_iff.mpr he,
      show H₁.starProjection f = 0 from
        (Submodule.ker_starProjection H₁ ▸ hf_H₁_perp : f ∈ H₁.starProjection.ker),
      show H₀.starProjection g = 0 from
        (Submodule.ker_starProjection H₀ ▸ hg_H₀_perp : g ∈ H₀.starProjection.ker),
      show E.starProjection f = 0 from
        (Submodule.ker_starProjection E ▸ hf_E_perp : f ∈ E.starProjection.ker),
      show E.starProjection g = 0 from
        (Submodule.ker_starProjection E ▸ hg_E_perp : g ∈ E.starProjection.ker),
      add_zero]
  let S : PositiveZeroDivisor (ContinuousLinearMap.CalkinAlgebra ℂ H) :=
    ⟨ContinuousLinearMap.calkinMk ℂ H p₀,
      isPositiveZeroDivisor_calkinMk_starProjection H₀ hH₀_inf hH₀_perp_inf⟩
  let T : PositiveZeroDivisor (ContinuousLinearMap.CalkinAlgebra ℂ H) :=
    ⟨ContinuousLinearMap.calkinMk ℂ H p₁,
      isPositiveZeroDivisor_calkinMk_starProjection H₁ hH₁_inf hH₁_perp_inf⟩
  refine ⟨S, T, SimpleGraph.two_lt_edist_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro hST
    have hdiff : ContinuousLinearMap.calkinMk ℂ H p₀ = ContinuousLinearMap.calkinMk ℂ H p₁ :=
      congrArg Subtype.val hST
    have hcomp_diff : IsCompactOperator ((p₀ - p₁ : H →L[ℂ] H) : H → H) :=
      ContinuousLinearMap.calkinMk_eq_iff.mp hdiff
    have hmul_comp : IsCompactOperator (((p₀ - p₁) * p₂ : H →L[ℂ] H) : H → H) := by
      have hmem := (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_right (p₀ - p₁) p₂
        (ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr hcomp_diff)
      exact ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp hmem
    have hp₀p₂ : p₀ * p₂ = 0 :=
      Submodule.IsOrtho.starProjection_comp_starProjection (Submodule.isOrtho_orthogonal_left G)
    have heq : (p₀ - p₁) * p₂ = -p₂ := by
      rw [sub_mul, hp₀p₂, hp₁p₂, zero_sub]
    rw [heq] at hmul_comp
    have hp₂_comp : IsCompactOperator (p₂ : H → H) := by
      simpa using hmul_comp.neg
    exact hG_inf ((isCompactOperator_starProjection_iff_finiteDimensional G).mp hp₂_comp)
  · rw [posZeroDivisorGraph_adj]
    change ContinuousLinearMap.calkinMk ℂ H p₀ * ContinuousLinearMap.calkinMk ℂ H p₁ ≠ 0
    rw [← map_mul, hp₀p₁_eq, ne_eq, ContinuousLinearMap.calkinMk_eq_zero_iff,
      isCompactOperator_starProjection_iff_finiteDimensional]
    exact hE_inf
  · ext G₀
    simp only [SimpleGraph.mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
    intro hGS hGT
    rw [posZeroDivisorGraph_adj] at hGS hGT
    obtain ⟨G₀', hG₀'⟩ := ContinuousLinearMap.calkinMk_surjective (𝕜 := ℂ) (E := H) (G₀ : _)
    have hGp₀ : IsCompactOperator ((G₀' * p₀ : H →L[ℂ] H) : H → H) := by
      rw [← ContinuousLinearMap.calkinMk_eq_zero_iff (𝕜 := ℂ), map_mul, hG₀']
      exact (mul_eq_zero_comm_of_nonneg S.coe_nonneg G₀.coe_nonneg).mp hGS
    have hGp₁ : IsCompactOperator ((G₀' * p₁ : H →L[ℂ] H) : H → H) := by
      rw [← ContinuousLinearMap.calkinMk_eq_zero_iff (𝕜 := ℂ), map_mul, hG₀']
      exact (mul_eq_zero_comm_of_nonneg T.coe_nonneg G₀.coe_nonneg).mp hGT
    have hGp₂ : IsCompactOperator ((G₀' * p₂ : H →L[ℂ] H) : H → H) := by
      have hmem := (ContinuousLinearMap.compactTwoSidedIdeal ℂ H).mul_mem_right (G₀' * p₁) p₂
        (ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr hGp₁)
      have heq : (G₀' * p₁) * p₂ = G₀' * p₂ := by rw [mul_assoc, hp₁p₂]
      rw [heq] at hmem
      exact ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp hmem
    have hG₀'_comp : IsCompactOperator (G₀' : H → H) := by
      have heq : G₀' = G₀' * p₀ + G₀' * p₂ := by
        rw [← mul_add, hp₀_add_p₂, mul_one]
      rw [heq]
      exact hGp₀.add hGp₂
    have hG₀_zero : (G₀ : ContinuousLinearMap.CalkinAlgebra ℂ H) = 0 := by
      rw [← hG₀', ContinuousLinearMap.calkinMk_eq_zero_iff]
      exact hG₀'_comp
    exact G₀.coe_ne_zero hG₀_zero

/-- **Theorem 2.1 (Calkin algebra extended diameter)** (,
`Positive_Graph-ZDRR.tex`, lines 300--527): For an infinite-dimensional complex Hilbert space $H$,
$\mathrm{ediam}\Gamma_+(\mathcal{B}(H)/\mathcal{K}(H)) = 3$. -/
theorem ediam_posZeroDivisorGraph_calkinAlgebra (hH : ¬ FiniteDimensional ℂ H) :
    (posZeroDivisorGraph (ContinuousLinearMap.CalkinAlgebra ℂ H)).ediam = 3 := by
  refine le_antisymm ?_ ?_
  · exact SimpleGraph.ediam_le_of_edist_le edist_posZeroDivisorGraph_calkinAlgebra_le_three
  · obtain ⟨S, T, hgt⟩ := exists_calkin_pair_edist_gt_two hH
    have h3 : (3 : ℕ∞) ≤
        (posZeroDivisorGraph (ContinuousLinearMap.CalkinAlgebra ℂ H)).edist S T :=
      Order.add_one_le_of_lt hgt
    exact h3.trans SimpleGraph.edist_le_ediam

/-- **Theorem 2.1 (Calkin algebra connectedness)** (,
`Positive_Graph-ZDRR.tex`, lines 300--527): For an infinite-dimensional complex Hilbert space $H$,
$\Gamma_+(\mathcal{B}(H)/\mathcal{K}(H))$ is connected. -/
theorem connected_posZeroDivisorGraph_calkinAlgebra (hH : ¬ FiniteDimensional ℂ H) :
    (posZeroDivisorGraph (ContinuousLinearMap.CalkinAlgebra ℂ H)).Connected := by
  obtain ⟨S, _, _⟩ := exists_calkin_pair_edist_gt_two hH
  have : Nonempty (PositiveZeroDivisor (ContinuousLinearMap.CalkinAlgebra ℂ H)) := ⟨S⟩
  have hne : (posZeroDivisorGraph (ContinuousLinearMap.CalkinAlgebra ℂ H)).ediam ≠ ⊤ := by
    rw [ediam_posZeroDivisorGraph_calkinAlgebra hH]
    decide
  exact SimpleGraph.connected_of_ediam_ne_top hne

/-- **Theorem 2.1 (Calkin algebra diameter)** (,
`Positive_Graph-ZDRR.tex`, lines 300--527): For an infinite-dimensional complex Hilbert space $H$,
$\mathrm{diam}\Gamma_+(\mathcal{B}(H)/\mathcal{K}(H)) = 3$. -/
theorem diam_posZeroDivisorGraph_calkinAlgebra (hH : ¬ FiniteDimensional ℂ H) :
    (posZeroDivisorGraph (ContinuousLinearMap.CalkinAlgebra ℂ H)).diam = 3 := by
  rw [SimpleGraph.diam, ediam_posZeroDivisorGraph_calkinAlgebra hH]
  rfl

end Theorem2_1_Calkin

/-! ### Section 5: Theorem 2.1 (Bounded Operators $\mathcal{B}(H)$ Part, $\dim H \ge 3$) -/

section Theorem2_1_Bounded

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma starProjection_ne_zero_of_ne_bot {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    (hK : K ≠ ⊥) : K.starProjection ≠ 0 := by
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  intro hzero
  have hx := ContinuousLinearMap.ext_iff.mp hzero x
  rw [Submodule.starProjection_eq_self_iff.mpr hxK, zero_apply] at hx
  exact hx0 hx

private lemma isPositiveZeroDivisor_starProjection_of_ne_bot_of_ne_top
    {K : Submodule ℂ H} [K.HasOrthogonalProjection] (hK : K ≠ ⊥) (hK_top : K ≠ ⊤) :
    IsPositiveZeroDivisor K.starProjection := by
  have hK_perp : Kᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hK_top
  refine isPositiveZeroDivisor_iff.mpr
    ⟨(isStarProjection_starProjection (U := K)).nonneg,
      starProjection_ne_zero_of_ne_bot hK,
      Kᗮ.starProjection,
      (isStarProjection_starProjection (U := Kᗮ)).nonneg,
      starProjection_ne_zero_of_ne_bot hK_perp, ?_⟩
  exact Submodule.IsOrtho.starProjection_comp_starProjection (Submodule.isOrtho_orthogonal_right K)

/-- Characterization of positive zero divisors in $\mathcal{B}(H)$ (`Positive_Graph-ZDRR.tex`,
lines 531--537): a nonzero positive operator $S \in \mathcal{B}(H)$ is a positive zero divisor if
and only if $\ker S \neq \{0\}$. -/
theorem isPositiveZeroDivisor_clm_iff_ker_ne_bot {S : H →L[ℂ] H} (hS : 0 ≤ S) (hS_ne : S ≠ 0) :
    IsPositiveZeroDivisor S ↔ LinearMap.ker (S : H →ₗ[ℂ] H) ≠ ⊥ := by
  rw [isPositiveZeroDivisor_iff]
  refine ⟨fun ⟨_, _, R, _, hR_ne, hSR⟩ hker ↦ hR_ne ?_, fun hker ↦ ?_⟩
  · ext x
    have hmem : R x ∈ LinearMap.ker (S : H →ₗ[ℂ] H) := by
      rw [LinearMap.mem_ker]
      have hx := ContinuousLinearMap.ext_iff.mp hSR x
      simpa [ContinuousLinearMap.mul_def] using hx
    rw [hker, Submodule.mem_bot] at hmem
    exact hmem
  · obtain ⟨ξ, hξ_ker, hξ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    let K : Submodule ℂ H := ℂ ∙ ξ
    have hK_ne : K ≠ ⊥ := by
      intro hbot
      have hmem : ξ ∈ K := Submodule.mem_span_singleton_self ξ
      rw [hbot, Submodule.mem_bot] at hmem
      exact hξ_ne hmem
    have hK_le : K ≤ LinearMap.ker (S : H →ₗ[ℂ] H) :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hξ_ker)
    refine ⟨hS, hS_ne, K.starProjection,
      (isStarProjection_starProjection (U := K)).nonneg,
      starProjection_ne_zero_of_ne_bot hK_ne,
      clm_mul_starProjection_eq_zero_of_le_ker hK_le⟩

omit [CompleteSpace H] in
private lemma ker_ne_top_of_ne_zero {S : H →L[ℂ] H} (hS : S ≠ 0) :
    LinearMap.ker (S : H →ₗ[ℂ] H) ≠ ⊤ := by
  intro htop
  apply hS
  ext x
  have hx : x ∈ LinearMap.ker (S : H →ₗ[ℂ] H) := by rw [htop]; trivial
  exact hx

omit [CompleteSpace H] in
private lemma span_pair_hasOrthogonalProjection (u v : H) :
    (Submodule.span ℂ ({u, v} : Set H)).HasOrthogonalProjection := by
  have hfin : ({u, v} : Set H).Finite := Set.toFinite _
  have : FiniteDimensional ℂ (Submodule.span ℂ ({u, v} : Set H)) :=
    FiniteDimensional.span_of_finite ℂ hfin
  infer_instance

omit [CompleteSpace H] in
private lemma span_pair_orthogonal_ne_bot (h3 : (3 : Cardinal) ≤ Module.rank ℂ H) (u v : H) :
    (Submodule.span ℂ ({u, v} : Set H))ᗮ ≠ ⊥ := by
  let S : Submodule ℂ H := Submodule.span ℂ ({u, v} : Set H)
  have : S.HasOrthogonalProjection := span_pair_hasOrthogonalProjection u v
  intro hbot
  have htop : S = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hbot
  have hrank : Module.rank ℂ H = Module.rank ℂ S := by rw [htop, rank_top]
  have hle : Module.rank ℂ S ≤ #({u, v} : Set H) := rank_span_le _
  have hcard : #({u, v} : Set H) ≤ 2 := by
    calc #({u, v} : Set H) ≤ #({u} : Set H) + #({v} : Set H) := Cardinal.mk_union_le _ _
      _ = 1 + 1 := by simp
      _ = 2 := by norm_num
  have h32 : (3 : Cardinal) ≤ 2 := h3.trans (hrank.le.trans (hle.trans hcard))
  norm_num at h32

omit [CompleteSpace H] in
private lemma exists_three_orthonormal_of_three_le_rank (h3 : (3 : Cardinal) ≤ Module.rank ℂ H) :
    ∃ u₁ u₂ u₃ : H,
      ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ‖u₃‖ = 1 ∧
      ⟪u₁, u₂⟫_ℂ = 0 ∧ ⟪u₁, u₃⟫_ℂ = 0 ∧ ⟪u₂, u₃⟫_ℂ = 0 := by
  have : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [rank_subsingleton' ℂ H] at h3
    norm_num at h3
  obtain ⟨x₁, hx₁⟩ := exists_ne (0 : H)
  let u₁ : H := (‖x₁‖⁻¹ : ℂ) • x₁
  have hu₁ : ‖u₁‖ = 1 := by
    dsimp only [u₁]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x₁),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₁)]
  have hS₁_perp_ne : (Submodule.span ℂ ({u₁, u₁} : Set H))ᗮ ≠ ⊥ :=
    span_pair_orthogonal_ne_bot h3 u₁ u₁
  obtain ⟨x₂, hx₂_mem, hx₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS₁_perp_ne
  let u₂ : H := (‖x₂‖⁻¹ : ℂ) • x₂
  have hu₂ : ‖u₂‖ = 1 := by
    dsimp only [u₂]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x₂),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₂_ne)]
  have hu₂_mem : u₂ ∈ (Submodule.span ℂ ({u₁, u₁} : Set H))ᗮ :=
    (Submodule.span ℂ ({u₁, u₁} : Set H))ᗮ.smul_mem _ hx₂_mem
  have hu₁₂ : ⟪u₁, u₂⟫_ℂ = 0 :=
    hu₂_mem u₁ (Submodule.subset_span (by simp))
  have hS₂_perp_ne : (Submodule.span ℂ ({u₁, u₂} : Set H))ᗮ ≠ ⊥ :=
    span_pair_orthogonal_ne_bot h3 u₁ u₂
  obtain ⟨x₃, hx₃_mem, hx₃_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS₂_perp_ne
  let u₃ : H := (‖x₃‖⁻¹ : ℂ) • x₃
  have hu₃ : ‖u₃‖ = 1 := by
    dsimp only [u₃]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x₃),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₃_ne)]
  have hu₃_mem : u₃ ∈ (Submodule.span ℂ ({u₁, u₂} : Set H))ᗮ :=
    (Submodule.span ℂ ({u₁, u₂} : Set H))ᗮ.smul_mem _ hx₃_mem
  have hu₁₃ : ⟪u₁, u₃⟫_ℂ = 0 :=
    hu₃_mem u₁ (Submodule.subset_span (by simp))
  have hu₂₃ : ⟪u₂, u₃⟫_ℂ = 0 :=
    hu₃_mem u₂ (Submodule.subset_span (by simp))
  exact ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, hu₁₂, hu₁₃, hu₂₃⟩

private lemma edist_posZeroDivisorGraph_clm_le_four (h3 : (3 : Cardinal) ≤ Module.rank ℂ H)
    (S T : PositiveZeroDivisor (H →L[ℂ] H)) :
    (posZeroDivisorGraph (H →L[ℂ] H)).edist S T ≤ 4 := by
  let M : Submodule ℂ H := LinearMap.ker (S.1 : H →ₗ[ℂ] H)
  let N : Submodule ℂ H := LinearMap.ker (T.1 : H →ₗ[ℂ] H)
  have hM_ne : M ≠ ⊥ := (isPositiveZeroDivisor_clm_iff_ker_ne_bot S.coe_nonneg S.coe_ne_zero).mp S.2
  have hN_ne : N ≠ ⊥ := (isPositiveZeroDivisor_clm_iff_ker_ne_bot T.coe_nonneg T.coe_ne_zero).mp T.2
  have hM_top : M ≠ ⊤ := ker_ne_top_of_ne_zero S.coe_ne_zero
  have hN_top : N ≠ ⊤ := ker_ne_top_of_ne_zero T.coe_ne_zero
  by_cases hMN : M ⊓ N ≠ ⊥
  · have hMN_cl : IsClosed ((M ⊓ N : Submodule ℂ H) : Set H) :=
      S.1.isClosed_ker.inter T.1.isClosed_ker
    have : (M ⊓ N).HasOrthogonalProjection :=
      (Submodule.hasOrthogonalProjection_iff_isClosed (U := M ⊓ N)).mpr hMN_cl
    have hMN_top : M ⊓ N ≠ ⊤ := fun htop ↦ hM_top (top_unique (htop ▸ inf_le_left))
    let p : PositiveZeroDivisor (H →L[ℂ] H) :=
      ⟨(M ⊓ N).starProjection,
        isPositiveZeroDivisor_starProjection_of_ne_bot_of_ne_top hMN hMN_top⟩
    have h1 : (posZeroDivisorGraph (H →L[ℂ] H)).Adj S p := by
      rw [posZeroDivisorGraph_adj]
      exact clm_mul_starProjection_eq_zero_of_le_ker inf_le_left
    have h2 : (posZeroDivisorGraph (H →L[ℂ] H)).Adj p T := by
      rw [posZeroDivisorGraph_adj]
      exact starProjection_mul_clm_eq_zero_of_le_ker_of_nonneg T.coe_nonneg inf_le_right
    let w : (posZeroDivisorGraph (H →L[ℂ] H)).Walk S T :=
      SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil)
    have hlen : (w.length : ℕ∞) ≤ 4 := by
      have hw : w.length = 2 := rfl
      rw [hw]
      decide
    exact (SimpleGraph.edist_le w).trans hlen
  · by_cases horth : ∃ e ∈ M, ∃ f ∈ N, e ≠ 0 ∧ f ≠ 0 ∧ ⟪e, f⟫_ℂ = 0
    · obtain ⟨e, heM, f, hfN, he0, hf0, hef⟩ := horth
      let Ke : Submodule ℂ H := ℂ ∙ e
      let Kf : Submodule ℂ H := ℂ ∙ f
      have hKe_ne : Ke ≠ ⊥ := fun hbot ↦ he0 (by
        have hm : e ∈ Ke := Submodule.mem_span_singleton_self e
        rwa [hbot, Submodule.mem_bot] at hm)
      have hKf_ne : Kf ≠ ⊥ := fun hbot ↦ hf0 (by
        have hm : f ∈ Kf := Submodule.mem_span_singleton_self f
        rwa [hbot, Submodule.mem_bot] at hm)
      have hKe_le : Ke ≤ M := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr heM)
      have hKf_le : Kf ≤ N := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hfN)
      have hKe_top : Ke ≠ ⊤ := fun htop ↦ hM_top (top_unique (htop ▸ hKe_le))
      have hKf_top : Kf ≠ ⊤ := fun htop ↦ hN_top (top_unique (htop ▸ hKf_le))
      let pe : PositiveZeroDivisor (H →L[ℂ] H) :=
        ⟨Ke.starProjection,
          isPositiveZeroDivisor_starProjection_of_ne_bot_of_ne_top hKe_ne hKe_top⟩
      let pf : PositiveZeroDivisor (H →L[ℂ] H) :=
        ⟨Kf.starProjection,
          isPositiveZeroDivisor_starProjection_of_ne_bot_of_ne_top hKf_ne hKf_top⟩
      have h1 : (posZeroDivisorGraph (H →L[ℂ] H)).Adj S pe := by
        rw [posZeroDivisorGraph_adj]
        exact clm_mul_starProjection_eq_zero_of_le_ker hKe_le
      have h2 : (posZeroDivisorGraph (H →L[ℂ] H)).Adj pe pf := by
        rw [posZeroDivisorGraph_adj]
        have hKo : Ke ⟂ Kf := by
          rw [Submodule.isOrtho_iff_le, Submodule.span_le, Set.singleton_subset_iff,
            SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
          exact hef
        exact Submodule.IsOrtho.starProjection_comp_starProjection hKo
      have h3' : (posZeroDivisorGraph (H →L[ℂ] H)).Adj pf T := by
        rw [posZeroDivisorGraph_adj]
        exact starProjection_mul_clm_eq_zero_of_le_ker_of_nonneg T.coe_nonneg hKf_le
      let w : (posZeroDivisorGraph (H →L[ℂ] H)).Walk S T :=
        SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3' .nil))
      have hlen : (w.length : ℕ∞) ≤ 4 := by
        have hw : w.length = 3 := rfl
        rw [hw]
        decide
      exact (SimpleGraph.edist_le w).trans hlen
    · obtain ⟨e, heM, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_ne
      obtain ⟨f, hfN, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN_ne
      let Ke : Submodule ℂ H := ℂ ∙ e
      let Kf : Submodule ℂ H := ℂ ∙ f
      let K : Submodule ℂ H := Submodule.span ℂ ({e, f} : Set H)
      have : K.HasOrthogonalProjection := span_pair_hasOrthogonalProjection e f
      have hK_perp_ne : Kᗮ ≠ ⊥ := span_pair_orthogonal_ne_bot h3 e f
      have hK_perp_top : Kᗮ ≠ ⊤ := by
        intro htop
        have hbot : K = ⊥ := by
          rw [← Submodule.orthogonal_orthogonal (K := K), htop, Submodule.top_orthogonal_eq_bot]
        have hm : e ∈ K := Submodule.subset_span (by simp)
        rw [hbot, Submodule.mem_bot] at hm
        exact he0 hm
      have hKe_ne : Ke ≠ ⊥ := fun hbot ↦ he0 (by
        have hm : e ∈ Ke := Submodule.mem_span_singleton_self e
        rwa [hbot, Submodule.mem_bot] at hm)
      have hKf_ne : Kf ≠ ⊥ := fun hbot ↦ hf0 (by
        have hm : f ∈ Kf := Submodule.mem_span_singleton_self f
        rwa [hbot, Submodule.mem_bot] at hm)
      have hKe_le : Ke ≤ M := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr heM)
      have hKf_le : Kf ≤ N := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hfN)
      have hKe_top : Ke ≠ ⊤ := fun htop ↦ hM_top (top_unique (htop ▸ hKe_le))
      have hKf_top : Kf ≠ ⊤ := fun htop ↦ hN_top (top_unique (htop ▸ hKf_le))
      let pe : PositiveZeroDivisor (H →L[ℂ] H) :=
        ⟨Ke.starProjection,
          isPositiveZeroDivisor_starProjection_of_ne_bot_of_ne_top hKe_ne hKe_top⟩
      let q : PositiveZeroDivisor (H →L[ℂ] H) :=
        ⟨Kᗮ.starProjection,
          isPositiveZeroDivisor_starProjection_of_ne_bot_of_ne_top hK_perp_ne hK_perp_top⟩
      let pf : PositiveZeroDivisor (H →L[ℂ] H) :=
        ⟨Kf.starProjection,
          isPositiveZeroDivisor_starProjection_of_ne_bot_of_ne_top hKf_ne hKf_top⟩
      have hKe_le_K : Ke ≤ K :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span (by simp)))
      have hKf_le_K : Kf ≤ K :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span (by simp)))
      have h1 : (posZeroDivisorGraph (H →L[ℂ] H)).Adj S pe := by
        rw [posZeroDivisorGraph_adj]
        exact clm_mul_starProjection_eq_zero_of_le_ker hKe_le
      have h2 : (posZeroDivisorGraph (H →L[ℂ] H)).Adj pe q := by
        rw [posZeroDivisorGraph_adj]
        have hKo : Ke ⟂ Kᗮ := Submodule.isOrtho_iff_le.mpr (by
          rw [Submodule.orthogonal_orthogonal (K := K)]
          exact hKe_le_K)
        exact Submodule.IsOrtho.starProjection_comp_starProjection hKo
      have h3' : (posZeroDivisorGraph (H →L[ℂ] H)).Adj q pf := by
        rw [posZeroDivisorGraph_adj]
        have hKo : Kᗮ ⟂ Kf := (Submodule.isOrtho_iff_le.mpr (by
          rw [Submodule.orthogonal_orthogonal (K := K)]
          exact hKf_le_K)).symm
        exact Submodule.IsOrtho.starProjection_comp_starProjection hKo
      have h4 : (posZeroDivisorGraph (H →L[ℂ] H)).Adj pf T := by
        rw [posZeroDivisorGraph_adj]
        exact starProjection_mul_clm_eq_zero_of_le_ker_of_nonneg T.coe_nonneg hKf_le
      let w : (posZeroDivisorGraph (H →L[ℂ] H)).Walk S T :=
        SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
          (SimpleGraph.Walk.cons h3' (SimpleGraph.Walk.cons h4 .nil)))
      exact (SimpleGraph.edist_le w).trans_eq (by simp [w])

private lemma eq_smul_starProjection_singleton_of_mul_one_sub_eq_zero
    {e : H} (he : ‖e‖ = 1) {G : H →L[ℂ] H} (hG_pos : 0 ≤ G) (hG_ne : G ≠ 0)
    (hG_mul : G * (1 - (ℂ ∙ e).starProjection) = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ G = c • (ℂ ∙ e).starProjection := by
  have hp_sa : star (ℂ ∙ e).starProjection = (ℂ ∙ e).starProjection :=
    (isStarProjection_starProjection (U := (ℂ ∙ e : Submodule ℂ H))).isSelfAdjoint.star_eq
  have hG_sa : star G = G := (IsSelfAdjoint.of_nonneg hG_pos).star_eq
  have hGp : G * (ℂ ∙ e).starProjection = G := by
    have hsub : G - G * (ℂ ∙ e).starProjection = 0 := by
      simpa [mul_sub, mul_one] using hG_mul
    exact (sub_eq_zero.mp hsub).symm
  have hpG : (ℂ ∙ e).starProjection * G = G := by
    have hst := congrArg star hGp
    rwa [star_mul, hp_sa, hG_sa] at hst
  have hcomp_apply : ∀ x : H, G x = ⟪e, G e⟫_ℂ • (ℂ ∙ e).starProjection x := fun x ↦ by
    have hGx : G x = ((ℂ ∙ e).starProjection * G * (ℂ ∙ e).starProjection) x := by
      rw [hpG, hGp]
    rw [hGx]
    change (ℂ ∙ e).starProjection (G ((ℂ ∙ e).starProjection x)) =
      ⟪e, G e⟫_ℂ • (ℂ ∙ e).starProjection x
    rw [Submodule.starProjection_unit_singleton (𝕜 := ℂ) (hv := he) x,
      Submodule.starProjection_unit_singleton (𝕜 := ℂ) (hv := he),
      map_smul, inner_smul_right, smul_smul, mul_comm]
  refine ⟨⟪e, G e⟫_ℂ, ?_, ContinuousLinearMap.ext hcomp_apply⟩
  intro hzero
  apply hG_ne
  ext x
  rw [hcomp_apply x, hzero, zero_smul, zero_apply]

private lemma four_le_edist_of_no_short_walk {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (h2 : ∀ x : V, ¬ (G.Adj u x ∧ G.Adj x v))
    (h3 : ∀ x y : V, ¬ (G.Adj u x ∧ G.Adj x y ∧ G.Adj y v)) :
    4 ≤ G.edist u v := by
  by_contra! hlt
  have hne_top : G.edist u v ≠ ⊤ :=
    ne_top_of_lt (hlt.trans (by decide : (4 : ℕ∞) < ⊤))
  obtain ⟨p, hp_len⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
  have hp_lt : p.length < 4 := by
    have : (p.length : ℕ∞) < (4 : ℕ∞) := hp_len ▸ hlt
    exact Nat.cast_lt.mp this
  cases p with
  | nil => exact hne rfl
  | @cons _ x _ hux p₁ =>
    cases p₁ with
    | nil => exact hnadj hux
    | @cons _ y _ hxy p₂ =>
      cases p₂ with
      | nil => exact h2 x ⟨hux, hxy⟩
      | @cons _ z _ hyz p₃ =>
        cases p₃ with
        | nil => exact h3 x y ⟨hux, hxy, hyz⟩
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons] at hp_lt
          omega

private lemma exists_clm_pair_edist_ge_four (h3 : (3 : Cardinal) ≤ Module.rank ℂ H) :
    ∃ S T : PositiveZeroDivisor (H →L[ℂ] H),
      4 ≤ (posZeroDivisorGraph (H →L[ℂ] H)).edist S T := by
  obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, hu₁₂, hu₁₃, hu₂₃⟩ :=
    exists_three_orthonormal_of_three_le_rank h3
  have hu₂₁ : ⟪u₂, u₁⟫_ℂ = 0 := by rw [← inner_conj_symm, hu₁₂, map_zero]
  let e : H := u₁
  let f : H := ((Real.sqrt 2)⁻¹ : ℂ) • (u₁ + u₂)
  have he_norm : ‖e‖ = 1 := hu₁
  have hf_norm : ‖f‖ = 1 := by
    have hsum_sq : ‖u₁ + u₂‖ ^ 2 = 2 := by
      rw [@norm_add_sq ℂ, hu₁, hu₂, hu₁₂, RCLike.zero_re]
      norm_num
    have hsum_norm : ‖u₁ + u₂‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg (u₁ + u₂)), hsum_sq]
    dsimp only [f]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      hsum_norm, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have hef_inner : ⟪e, f⟫_ℂ ≠ 0 := by
    dsimp only [e, f]
    rw [inner_smul_right, inner_add_right, inner_self_eq_norm_sq_to_K, hu₁, hu₁₂]
    have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num) : Real.sqrt 2 ≠ 0)
    simp [hsq]
  have hef_not_prop : ∀ c : ℂ, f ≠ c • e := by
    intro c hfc
    have hinner := congrArg (fun v ↦ ⟪u₂, v⟫_ℂ) hfc
    dsimp only [e, f] at hinner
    rw [inner_smul_right, inner_add_right, inner_smul_right, hu₂₁,
      inner_self_eq_norm_sq_to_K, hu₂] at hinner
    have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num) : Real.sqrt 2 ≠ 0)
    simp [hsq] at hinner
  have hfu₃ : ⟪f, u₃⟫_ℂ = 0 := by
    dsimp only [f]
    rw [inner_smul_left, inner_add_left, hu₁₃, hu₂₃]
    simp
  let Ke : Submodule ℂ H := ℂ ∙ e
  let Kf : Submodule ℂ H := ℂ ∙ f
  have hKe_perp_ne : Keᗮ ≠ ⊥ := by
    intro hbot
    have hmem : u₂ ∈ Keᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hu₁₂
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 : ‖u₂‖ = 0 := by rw [hmem, norm_zero]
    linarith
  have hKe_perp_top : Keᗮ ≠ ⊤ := by
    intro htop
    have hmem : e ∈ Keᗮ := by rw [htop]; trivial
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_norm_sq_to_K,
      he_norm] at hmem
    norm_num at hmem
  have hKf_perp_ne : Kfᗮ ≠ ⊥ := by
    intro hbot
    have hmem : u₃ ∈ Kfᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hfu₃
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 : ‖u₃‖ = 0 := by rw [hmem, norm_zero]
    linarith
  have hKf_perp_top : Kfᗮ ≠ ⊤ := by
    intro htop
    have hmem : f ∈ Kfᗮ := by rw [htop]; trivial
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_norm_sq_to_K,
      hf_norm] at hmem
    norm_num at hmem
  let S : PositiveZeroDivisor (H →L[ℂ] H) :=
    ⟨Keᗮ.starProjection,
      isPositiveZeroDivisor_starProjection_of_ne_bot_of_ne_top hKe_perp_ne hKe_perp_top⟩
  let T : PositiveZeroDivisor (H →L[ℂ] H) :=
    ⟨Kfᗮ.starProjection,
      isPositiveZeroDivisor_starProjection_of_ne_bot_of_ne_top hKf_perp_ne hKf_perp_top⟩
  have hS_eq : (S : H →L[ℂ] H) = 1 - Ke.starProjection := Submodule.starProjection_orthogonal' Ke
  have hT_eq : (T : H →L[ℂ] H) = 1 - Kf.starProjection := Submodule.starProjection_orthogonal' Kf
  have hS_nbr : ∀ x : PositiveZeroDivisor (H →L[ℂ] H),
      (posZeroDivisorGraph (H →L[ℂ] H)).Adj S x →
      ∃ c : ℂ, c ≠ 0 ∧ (x : H →L[ℂ] H) = c • Ke.starProjection := by
    intro x hx
    rw [posZeroDivisorGraph_adj] at hx
    have hmul : (x : H →L[ℂ] H) * (1 - Ke.starProjection) = 0 := by
      rw [← hS_eq]
      exact (mul_eq_zero_comm_of_nonneg S.coe_nonneg x.coe_nonneg).mp hx
    exact eq_smul_starProjection_singleton_of_mul_one_sub_eq_zero he_norm x.coe_nonneg
      x.coe_ne_zero hmul
  have hT_nbr : ∀ y : PositiveZeroDivisor (H →L[ℂ] H),
      (posZeroDivisorGraph (H →L[ℂ] H)).Adj y T →
      ∃ d : ℂ, d ≠ 0 ∧ (y : H →L[ℂ] H) = d • Kf.starProjection := by
    intro y hy
    rw [posZeroDivisorGraph_adj] at hy
    have hmul : (y : H →L[ℂ] H) * (1 - Kf.starProjection) = 0 := by
      rw [← hT_eq]; exact hy
    exact eq_smul_starProjection_singleton_of_mul_one_sub_eq_zero hf_norm y.coe_nonneg
      y.coe_ne_zero hmul
  have hKf_f : Kf.starProjection f = f :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self f)
  have hKe_f : Ke.starProjection f = ⟪e, f⟫_ℂ • e :=
    Submodule.starProjection_unit_singleton (𝕜 := ℂ) (hv := he_norm) f
  have hpe_pf_ne_zero : Ke.starProjection * Kf.starProjection ≠ 0 := by
    intro hzero
    have hx := ContinuousLinearMap.ext_iff.mp hzero f
    change Ke.starProjection (Kf.starProjection f) = 0 at hx
    rw [hKf_f, hKe_f] at hx
    have h0 := smul_eq_zero.mp hx
    rcases h0 with hc | he0
    · exact hef_inner hc
    · have : ‖e‖ = 0 := by rw [he0, norm_zero]
      linarith
  have hST_ne : S ≠ T := by
    intro hST
    have hval : Keᗮ.starProjection = Kfᗮ.starProjection := congrArg Subtype.val hST
    have hfe := ContinuousLinearMap.ext_iff.mp hval f
    have hTf : Kfᗮ.starProjection f = 0 :=
      Submodule.starProjection_orthogonalComplement_singleton_eq_zero f
    rw [hTf, Submodule.starProjection_orthogonal_val, sub_eq_zero, hKe_f] at hfe
    exact hef_not_prop ⟪e, f⟫_ℂ hfe
  have hST_not_adj : ¬ (posZeroDivisorGraph (H →L[ℂ] H)).Adj S T := by
    intro hadj
    obtain ⟨c, _, hc⟩ := hS_nbr T hadj
    have hTu₃ := ContinuousLinearMap.ext_iff.mp hc u₃
    have hu₃_Ke : Ke.starProjection u₃ = 0 := by
      rw [Submodule.starProjection_unit_singleton (𝕜 := ℂ) (hv := he_norm)]
      change ⟪u₁, u₃⟫_ℂ • u₁ = 0
      rw [hu₁₃, zero_smul]
    have hu₃_Kf : Kfᗮ.starProjection u₃ = u₃ := by
      rw [Submodule.starProjection_eq_self_iff, Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hfu₃
    change Kfᗮ.starProjection u₃ = c • Ke.starProjection u₃ at hTu₃
    rw [hu₃_Kf, hu₃_Ke, smul_zero] at hTu₃
    have : ‖u₃‖ = 0 := by rw [hTu₃, norm_zero]
    linarith
  refine ⟨S, T, four_le_edist_of_no_short_walk hST_ne hST_not_adj ?_ ?_⟩
  · rintro x ⟨hSx, hxT⟩
    obtain ⟨c, _, hx⟩ := hS_nbr x hSx
    obtain ⟨d, hd0, hy⟩ := hT_nbr x hxT
    have hcd : c • Ke.starProjection = d • Kf.starProjection := hx.symm.trans hy
    have hfe := ContinuousLinearMap.ext_iff.mp hcd f
    change c • Ke.starProjection f = d • Kf.starProjection f at hfe
    rw [hKe_f, hKf_f] at hfe
    have hfc : f = (d⁻¹ * (c * ⟪e, f⟫_ℂ)) • e := by
      calc f = d⁻¹ • (d • f) := by rw [inv_smul_smul₀ hd0]
        _ = d⁻¹ • (c • (⟪e, f⟫_ℂ • e)) := by rw [← hfe]
        _ = (d⁻¹ * (c * ⟪e, f⟫_ℂ)) • e := by rw [smul_smul, smul_smul, mul_assoc]
    exact hef_not_prop _ hfc
  · rintro x y ⟨hSx, hxy, hyT⟩
    obtain ⟨c, hc0, hx⟩ := hS_nbr x hSx
    obtain ⟨d, hd0, hy⟩ := hT_nbr y hyT
    rw [posZeroDivisorGraph_adj] at hxy
    rw [hx, hy, smul_mul_smul_comm] at hxy
    have h0 := smul_eq_zero.mp hxy
    rcases h0 with hcd | hmul
    · exact mul_ne_zero hc0 hd0 hcd
    · exact hpe_pf_ne_zero hmul

/-- **Theorem 2.1 ($\mathcal{B}(H)$ extended diameter for $\dim H \ge 3$)** (,
`Positive_Graph-ZDRR.tex`, lines 529--595): For any complex Hilbert space $H$ with
$\dim H \ge 3$ (finite or infinite), $\mathrm{ediam}\Gamma_+(\mathcal{B}(H)) = 4$. -/
theorem ediam_posZeroDivisorGraph_clm_of_three_le_rank (h3 : (3 : Cardinal) ≤ Module.rank ℂ H) :
    (posZeroDivisorGraph (H →L[ℂ] H)).ediam = 4 := by
  refine le_antisymm ?_ ?_
  · exact SimpleGraph.ediam_le_of_edist_le (edist_posZeroDivisorGraph_clm_le_four h3)
  · obtain ⟨S, T, hge⟩ := exists_clm_pair_edist_ge_four h3
    exact hge.trans SimpleGraph.edist_le_ediam

/-- **Theorem 2.1 ($\mathcal{B}(H)$ connectedness for $\dim H \ge 3$)** (,
`Positive_Graph-ZDRR.tex`, lines 529--595): For any complex Hilbert space $H$ with
$\dim H \ge 3$ (finite or infinite), $\Gamma_+(\mathcal{B}(H))$ is connected. -/
theorem connected_posZeroDivisorGraph_clm_of_three_le_rank
    (h3 : (3 : Cardinal) ≤ Module.rank ℂ H) :
    (posZeroDivisorGraph (H →L[ℂ] H)).Connected := by
  obtain ⟨S, _, _⟩ := exists_clm_pair_edist_ge_four h3
  have : Nonempty (PositiveZeroDivisor (H →L[ℂ] H)) := ⟨S⟩
  have hne : (posZeroDivisorGraph (H →L[ℂ] H)).ediam ≠ ⊤ := by
    rw [ediam_posZeroDivisorGraph_clm_of_three_le_rank h3]
    decide
  exact SimpleGraph.connected_of_ediam_ne_top hne

/-- **Theorem 2.1 ($\mathcal{B}(H)$ diameter for $\dim H \ge 3$)** (,
`Positive_Graph-ZDRR.tex`, lines 529--595): For any complex Hilbert space $H$ with
$\dim H \ge 3$ (finite or infinite), $\mathrm{diam}\Gamma_+(\mathcal{B}(H)) = 4$. -/
theorem diam_posZeroDivisorGraph_clm_of_three_le_rank (h3 : (3 : Cardinal) ≤ Module.rank ℂ H) :
    (posZeroDivisorGraph (H →L[ℂ] H)).diam = 4 := by
  rw [SimpleGraph.diam, ediam_posZeroDivisorGraph_clm_of_three_le_rank h3]
  rfl

omit [CompleteSpace H] in
private lemma three_le_rank_of_not_finiteDimensional (hH : ¬ FiniteDimensional ℂ H) :
    (3 : Cardinal) ≤ Module.rank ℂ H := by
  have haleph : ℵ₀ ≤ Module.rank ℂ H := by
    by_contra! hlt
    exact hH (Module.rank_lt_aleph0_iff.mp hlt)
  exact (le_of_lt (Cardinal.ofNat_lt_aleph0 (n := 3) : (3 : Cardinal) < ℵ₀)).trans haleph

/-- **Theorem 2.1 ($\mathcal{B}(H)$ extended diameter for infinite-dimensional $H$)**
(, `Positive_Graph-ZDRR.tex`, lines 300--313). -/
theorem ediam_posZeroDivisorGraph_clm (hH : ¬ FiniteDimensional ℂ H) :
    (posZeroDivisorGraph (H →L[ℂ] H)).ediam = 4 :=
  ediam_posZeroDivisorGraph_clm_of_three_le_rank (three_le_rank_of_not_finiteDimensional hH)

/-- **Theorem 2.1 ($\mathcal{B}(H)$ connectedness for infinite-dimensional $H$)**
(, `Positive_Graph-ZDRR.tex`, lines 300--313). -/
theorem connected_posZeroDivisorGraph_clm (hH : ¬ FiniteDimensional ℂ H) :
    (posZeroDivisorGraph (H →L[ℂ] H)).Connected :=
  connected_posZeroDivisorGraph_clm_of_three_le_rank (three_le_rank_of_not_finiteDimensional hH)

/-- **Theorem 2.1 ($\mathcal{B}(H)$ diameter for infinite-dimensional $H$)**
(, `Positive_Graph-ZDRR.tex`, lines 300--313). -/
theorem diam_posZeroDivisorGraph_clm (hH : ¬ FiniteDimensional ℂ H) :
    (posZeroDivisorGraph (H →L[ℂ] H)).diam = 4 :=
  diam_posZeroDivisorGraph_clm_of_three_le_rank (three_le_rank_of_not_finiteDimensional hH)

/-- **Theorem 2.1** (, `Positive_Graph-ZDRR.tex`, lines 300--313): For any
infinite-dimensional complex Hilbert space $H$, both $\Gamma_+(\mathcal{B}(H))$ and
$\Gamma_+(\mathcal{B}(H)/\mathcal{K}(H))$ are connected, with
$\mathrm{diam}\Gamma_+(\mathcal{B}(H)) = 4$ and
$\mathrm{diam}\Gamma_+(\mathcal{B}(H)/\mathcal{K}(H)) = 3$. -/
theorem posZeroDivisorGraph_bounded_and_calkin (hH : ¬ FiniteDimensional ℂ H) :
    (posZeroDivisorGraph (H →L[ℂ] H)).Connected ∧
    (posZeroDivisorGraph (ContinuousLinearMap.CalkinAlgebra ℂ H)).Connected ∧
    (posZeroDivisorGraph (H →L[ℂ] H)).diam = 4 ∧
    (posZeroDivisorGraph (ContinuousLinearMap.CalkinAlgebra ℂ H)).diam = 3 :=
  ⟨connected_posZeroDivisorGraph_clm hH,
    connected_posZeroDivisorGraph_calkinAlgebra hH,
    diam_posZeroDivisorGraph_clm hH,
    diam_posZeroDivisorGraph_calkinAlgebra hH⟩

end Theorem2_1_Bounded

end Papers.arxiv_2610_15160
