module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Dritschel, Alejandra
   Maestripieri, James Rovnyak, "Hermitian indices and factorization of selfadjoint operators on
   a Kreĭn space", arXiv:2601.22366, https://arxiv.org/abs/2601.22366. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22366.HermitianIndices
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Projection

/-!
# Sylvester's Inertia Theorem and $C$-Fundamental Decompositions

This module formalizes Sylvester's inertia theorem on finite-dimensional Kreĭn spaces and the
existence, Hilbert-space invariance remark, and converse characterization of $C$-fundamental
decompositions of Kreĭn self-adjoint operators from Section 2 of Dritschel, Maestripieri, and
Rovnyak (`arXiv:2601.22366v1`) under standard Lean axioms.

## Main declarations

- **Sylvester's inertia theorem**:
  `Papers.arxiv_2601_22366.krein_sylvester_theorem`.
- **Existence and Hilbert-space invariance of $C$-fundamental decompositions**:
  `Papers.arxiv_2601_22366.exists_cFundamental_decomposition`,
  `Papers.arxiv_2601_22366.exists_cFundamental_decomposition_invariant_of_hilbert`.
- **Converse characterization of $C$-fundamental decompositions**:
  `Papers.arxiv_2601_22366.cFundamental_decomposition_converse`.

## Source correspondence

From `bk-2026-01-26.tex` (`arXiv:2601.22366v1`):

- `\label{sylvesterth}` (Theorem 2.6): `krein_sylvester_theorem`.
- `\label{decomp-exist}` / `\label{decomp1}` (Theorem 2.7): `exists_cFundamental_decomposition`.
- Remark 2.8 (lines 366–373): `exists_cFundamental_decomposition_invariant_of_hilbert`.
- `\label{decomp-converse}` (Theorem 2.9): `cFundamental_decomposition_converse`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2601_22366

open Cardinal MeasureTheory Submodule TauCeti FundamentalSymmetry
open scoped InnerProductSpace

/-! ### Sylvester's inertia theorem on finite-dimensional Kreĭn spaces -/

section SylvesterTheorem

universe u

private lemma re_inner_eigenvectorBasis
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] {A : E →L[ℂ] E} (hA : _root_.IsSelfAdjoint A)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (x : E) :
    let hAsymm : (A : E →ₗ[ℂ] E).IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
    let b : OrthonormalBasis (Fin n) ℂ E := hAsymm.eigenvectorBasis hn
    (⟪A x, x⟫_ℂ).re = ∑ i : Fin n, hAsymm.eigenvalues hn i * ‖b.repr x i‖ ^ 2 := by
  intro hAsymm b
  let μ : Fin n → ℝ := hAsymm.eigenvalues hn
  have hx : x = ∑ i : Fin n, b.repr x i • b i := (b.sum_repr x).symm
  have hAx : A x = ∑ i : Fin n, (b.repr x i * (μ i : ℂ)) • b i := by
    conv_lhs => arg 2; rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    change b.repr x i • (A : E →ₗ[ℂ] E) (b i) = _
    dsimp only [b, μ]
    rw [hAsymm.apply_eigenvectorBasis hn i, smul_smul]
    rfl
  have hinner : ⟪A x, x⟫_ℂ =
      ∑ i : Fin n, starRingEnd ℂ (b.repr x i * (μ i : ℂ)) * b.repr x i := by
    calc
      ⟪A x, x⟫_ℂ = ⟪∑ i : Fin n, (b.repr x i * (μ i : ℂ)) • b i,
          ∑ j : Fin n, b.repr x j • b j⟫_ℂ := by
        rw [hAx]
        congr 1
      _ = ∑ i : Fin n, ∑ j : Fin n,
            starRingEnd ℂ (b.repr x i * (μ i : ℂ)) * (b.repr x j * ⟪b i, b j⟫_ℂ) := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_left, inner_smul_right]
      _ = ∑ i : Fin n, starRingEnd ℂ (b.repr x i * (μ i : ℂ)) * b.repr x i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; norm_num
        · intro j _ hji
          rw [b.orthonormal.2 hji.symm, mul_zero, mul_zero]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
  rw [hinner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, mul_comm (starRingEnd ℂ (b.repr x i)), mul_assoc,
    mul_comm (starRingEnd ℂ (b.repr x i)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private def subspaceSubtypeEquivMap {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (e : E₁ ≃L[ℂ] E₂) (M : Submodule ℂ E₁) : M ≃L[ℂ] M.map e.toLinearMap where
  toLinearEquiv := e.toLinearEquiv.submoduleMap M
  continuous_toFun := Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _

private lemma ofHilbertSpace_subspaceDim_eq_local {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M : Submodule ℂ E) (hM : IsClosed (M : Set E)) :
    let _inst : CompleteSpace M := hM.completeSpace_coe
    (KreinSpace.ofHilbertSpace E).subspaceDim M hM = InnerProductSpace.hilbertDim ℂ M := by
  let _inst : CompleteSpace M := hM.completeSpace_coe
  let K₀ := KreinSpace.ofHilbertSpace E
  let A := K₀.associatedHilbertSpace
  let _instMap : CompleteSpace (M.map A.toCarrier.toLinearMap) :=
    (A.toCarrier.toHomeomorph.isClosed_image.mpr hM).completeSpace_coe
  rw [K₀.subspaceDim_eq_hilbertDim_map A M hM]
  exact (subspaceSubtypeEquivMap A.toCarrier M).symm.hilbertDim_eq'

private lemma card_pos_eigenvalues_eq_posHermitianIndex
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] {A : E →L[ℂ] E} (hA : _root_.IsSelfAdjoint A)
    {n : ℕ} (hn : Module.finrank ℂ E = n) :
    let hAsymm : (A : E →ₗ[ℂ] E).IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
    posHermitianIndex (KreinSpace.ofHilbertSpace E) A =
      (Fintype.card { i : Fin n // 0 < hAsymm.eigenvalues hn i } : Cardinal.{u}) := by
  intro hAsymm
  let b : OrthonormalBasis (Fin n) ℂ E := hAsymm.eigenvectorBasis hn
  let μ : Fin n → ℝ := hAsymm.eigenvalues hn
  let S_pos : Finset (Fin n) := Finset.univ.filter (fun i ↦ 0 < μ i)
  let V_pos : Submodule ℂ E := Submodule.span ℂ (Set.range fun i : S_pos ↦ b i.1)
  have hVclosed : IsClosed (V_pos : Set E) := Submodule.isClosed_of_finiteDimensional V_pos
  have hrepr_zero : ∀ {x : E}, x ∈ V_pos → ∀ i : Fin n, i ∉ S_pos → b.repr x i = 0 := by
    intro x hx i hi
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun y z _ _ hy hz ↦ by simp [hy, hz]) (fun a y _ hy ↦ by simp [hy]) hx
    rcases hy with ⟨j, rfl⟩
    have hij : i ≠ j.1 := fun h ↦ hi (h ▸ j.2)
    rw [b.repr_self, PiLp.ofLp_single, Pi.single_eq_of_ne hij]
  have hVpos_strict : IsCStrictlyPos (KreinSpace.ofHilbertSpace E) A V_pos := by
    intro x hx hxne
    rw [KreinSpace.ofHilbertSpace_inner_apply, re_inner_eigenvectorBasis hA hn x]
    have hsum_eq : ∑ i : Fin n, μ i * ‖b.repr x i‖ ^ 2 =
        ∑ i ∈ S_pos, μ i * ‖b.repr x i‖ ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ S_pos)]
      intro i _ hi
      rw [hrepr_zero hx i hi]; simp
    rw [hsum_eq]
    have hex : ∃ i ∈ S_pos, b.repr x i ≠ 0 := by
      by_contra hall
      push Not at hall
      have hrepr0 : b.repr x = 0 := by
        ext i
        by_cases hi : i ∈ S_pos
        · exact hall i hi
        · exact hrepr_zero hx i hi
      exact hxne (b.repr.map_eq_zero_iff.mp hrepr0)
    rcases hex with ⟨i₀, hi₀, hi₀ne⟩
    refine Finset.sum_pos' (fun i hi ↦ ?_) ⟨i₀, hi₀, ?_⟩
    · exact mul_nonneg (Finset.mem_filter.mp hi).2.le (sq_nonneg _)
    · exact mul_pos (Finset.mem_filter.mp hi₀).2 (sq_pos_of_pos (norm_pos_iff.mpr hi₀ne))
  have hfinrank_Vpos : Module.finrank ℂ V_pos = Fintype.card { i : Fin n // 0 < μ i } := by
    have hlin : LinearIndependent ℂ (fun i : S_pos ↦ b i.1) :=
      b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hlin, Fintype.card_coe]
    exact (Fintype.card_subtype _).symm
  let K₀ := KreinSpace.ofHilbertSpace E
  have hdim_sub : ∀ (M : Submodule ℂ E) (hM : IsClosed (M : Set E)),
      K₀.subspaceDim M hM = (Module.finrank ℂ M : Cardinal.{u}) := fun M hM ↦ by
    let _instM : CompleteSpace M := hM.completeSpace_coe
    rw [ofHilbertSpace_subspaceDim_eq_local M hM, InnerProductSpace.hilbertDim_eq_finrank]
  refine le_antisymm ?_ ?_
  · refine posHermitianIndex_le_of_forall fun M hM hpos ↦ ?_
    rw [hdim_sub M hM, ← hfinrank_Vpos, Nat.cast_le]
    let Q : E →ₗ[ℂ] E :=
      { toFun := fun x ↦ ∑ i ∈ S_pos, b.repr x i • b i
        map_add' := fun x y ↦ by simp [map_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by simp [map_smul, smul_smul, Finset.smul_sum] }
    have hQ_range : ∀ x : E, Q x ∈ V_pos := fun x ↦
      Submodule.sum_mem V_pos fun i hi ↦
        Submodule.smul_mem V_pos _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    let Q' : M →ₗ[ℂ] V_pos :=
      { toFun := fun f ↦ ⟨Q f.1, hQ_range f.1⟩
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
    refine LinearMap.finrank_le_finrank_of_injective (f := Q') fun f₁ f₂ hf ↦ ?_
    suffices hzero : f₁ - f₂ = 0 from sub_eq_zero.mp hzero
    set f := f₁ - f₂
    have hQf : Q f.1 = 0 := congrArg Subtype.val (by rw [map_sub, hf, sub_self] : Q' f = 0)
    have hrepr_pos_zero : ∀ i ∈ S_pos, b.repr f.1 i = 0 := fun i hi ↦ by
      rw [b.repr_apply_apply]
      have h0 := congrArg (fun v ↦ ⟪b i, v⟫_ℂ) hQf
      simp only [Q, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_smul_right,
        inner_zero_right] at h0
      rw [Finset.sum_eq_single i] at h0
      · rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h0
        simpa [b.repr_apply_apply] using h0
      · intro j _ hji
        rw [b.orthonormal.2 (Ne.symm hji), mul_zero]
      · intro hnot
        exact False.elim (hnot hi)
    have hre : (K₀.inner (A f.1) f.1).re ≤ 0 := by
      rw [KreinSpace.ofHilbertSpace_inner_apply, re_inner_eigenvectorBasis hA hn f.1]
      refine Finset.sum_nonpos fun i _ ↦ ?_
      by_cases hi : i ∈ S_pos
      · rw [hrepr_pos_zero i hi]; simp
      · exact mul_nonpos_of_nonpos_of_nonneg
          (not_lt.mp fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)) (sq_nonneg _)
    exact Subtype.ext (hpos.eq_zero_of_re_nonpos f.2 hre)
  · rw [← hfinrank_Vpos, ← hdim_sub V_pos hVclosed]
    exact subspaceDim_le_posHermitianIndex hVclosed hVpos_strict

private lemma card_neg_eigenvalues_eq_negHermitianIndex
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] {A : E →L[ℂ] E} (hA : _root_.IsSelfAdjoint A)
    {n : ℕ} (hn : Module.finrank ℂ E = n) :
    let hAsymm : (A : E →ₗ[ℂ] E).IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
    negHermitianIndex (KreinSpace.ofHilbertSpace E) A =
      (Fintype.card { i : Fin n // hAsymm.eigenvalues hn i < 0 } : Cardinal.{u}) := by
  intro hAsymm
  let b : OrthonormalBasis (Fin n) ℂ E := hAsymm.eigenvectorBasis hn
  let μ : Fin n → ℝ := hAsymm.eigenvalues hn
  let S_neg : Finset (Fin n) := Finset.univ.filter (fun i ↦ μ i < 0)
  let V_neg : Submodule ℂ E := Submodule.span ℂ (Set.range fun i : S_neg ↦ b i.1)
  have hVclosed : IsClosed (V_neg : Set E) := Submodule.isClosed_of_finiteDimensional V_neg
  have hrepr_zero : ∀ {x : E}, x ∈ V_neg → ∀ i : Fin n, i ∉ S_neg → b.repr x i = 0 := by
    intro x hx i hi
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun y z _ _ hy hz ↦ by simp [hy, hz]) (fun a y _ hy ↦ by simp [hy]) hx
    rcases hy with ⟨j, rfl⟩
    have hij : i ≠ j.1 := fun h ↦ hi (h ▸ j.2)
    rw [b.repr_self, PiLp.ofLp_single, Pi.single_eq_of_ne hij]
  have hVneg_strict : IsCStrictlyNeg (KreinSpace.ofHilbertSpace E) A V_neg := by
    intro x hx hxne
    rw [KreinSpace.ofHilbertSpace_inner_apply, re_inner_eigenvectorBasis hA hn x]
    have hsum_eq : ∑ i : Fin n, μ i * ‖b.repr x i‖ ^ 2 =
        ∑ i ∈ S_neg, μ i * ‖b.repr x i‖ ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ S_neg)]
      intro i _ hi
      rw [hrepr_zero hx i hi]; simp
    rw [hsum_eq]
    have hex : ∃ i ∈ S_neg, b.repr x i ≠ 0 := by
      by_contra hall
      push Not at hall
      have hrepr0 : b.repr x = 0 := by
        ext i
        by_cases hi : i ∈ S_neg
        · exact hall i hi
        · exact hrepr_zero hx i hi
      exact hxne (b.repr.map_eq_zero_iff.mp hrepr0)
    rcases hex with ⟨i₀, hi₀, hi₀ne⟩
    rw [← Left.neg_pos_iff, ← Finset.sum_neg_distrib]
    refine Finset.sum_pos' (fun i hi ↦ ?_) ⟨i₀, hi₀, ?_⟩
    · rw [← neg_mul]
      exact mul_nonneg (neg_nonneg.mpr (Finset.mem_filter.mp hi).2.le) (sq_nonneg _)
    · rw [← neg_mul]
      exact mul_pos (neg_pos.mpr (Finset.mem_filter.mp hi₀).2)
        (sq_pos_of_pos (norm_pos_iff.mpr hi₀ne))
  have hfinrank_Vneg : Module.finrank ℂ V_neg = Fintype.card { i : Fin n // μ i < 0 } := by
    have hlin : LinearIndependent ℂ (fun i : S_neg ↦ b i.1) :=
      b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hlin, Fintype.card_coe]
    exact (Fintype.card_subtype _).symm
  let K₀ := KreinSpace.ofHilbertSpace E
  have hdim_sub : ∀ (M : Submodule ℂ E) (hM : IsClosed (M : Set E)),
      K₀.subspaceDim M hM = (Module.finrank ℂ M : Cardinal.{u}) := fun M hM ↦ by
    let _instM : CompleteSpace M := hM.completeSpace_coe
    rw [ofHilbertSpace_subspaceDim_eq_local M hM, InnerProductSpace.hilbertDim_eq_finrank]
  refine le_antisymm ?_ ?_
  · refine negHermitianIndex_le_of_forall fun M hM hneg ↦ ?_
    rw [hdim_sub M hM, ← hfinrank_Vneg, Nat.cast_le]
    let Q : E →ₗ[ℂ] E :=
      { toFun := fun x ↦ ∑ i ∈ S_neg, b.repr x i • b i
        map_add' := fun x y ↦ by simp [map_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by simp [map_smul, smul_smul, Finset.smul_sum] }
    have hQ_range : ∀ x : E, Q x ∈ V_neg := fun x ↦
      Submodule.sum_mem V_neg fun i hi ↦
        Submodule.smul_mem V_neg _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    let Q' : M →ₗ[ℂ] V_neg :=
      { toFun := fun f ↦ ⟨Q f.1, hQ_range f.1⟩
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
    refine LinearMap.finrank_le_finrank_of_injective (f := Q') fun f₁ f₂ hf ↦ ?_
    suffices hzero : f₁ - f₂ = 0 from sub_eq_zero.mp hzero
    set f := f₁ - f₂
    have hQf : Q f.1 = 0 := congrArg Subtype.val (by rw [map_sub, hf, sub_self] : Q' f = 0)
    have hrepr_neg_zero : ∀ i ∈ S_neg, b.repr f.1 i = 0 := fun i hi ↦ by
      rw [b.repr_apply_apply]
      have h0 := congrArg (fun v ↦ ⟪b i, v⟫_ℂ) hQf
      simp only [Q, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_smul_right,
        inner_zero_right] at h0
      rw [Finset.sum_eq_single i] at h0
      · rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h0
        simpa [b.repr_apply_apply] using h0
      · intro j _ hji
        rw [b.orthonormal.2 (Ne.symm hji), mul_zero]
      · intro hnot
        exact False.elim (hnot hi)
    have hre : 0 ≤ (K₀.inner (A f.1) f.1).re := by
      rw [KreinSpace.ofHilbertSpace_inner_apply, re_inner_eigenvectorBasis hA hn f.1]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      by_cases hi : i ∈ S_neg
      · rw [hrepr_neg_zero i hi]; simp
      · exact mul_nonneg
          (not_lt.mp fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)) (sq_nonneg _)
    exact Subtype.ext (hneg.eq_zero_of_re_nonneg f.2 hre)
  · rw [← hfinrank_Vneg, ← hdim_sub V_neg hVclosed]
    exact subspaceDim_le_negHermitianIndex hVclosed hVneg_strict

private def trichotomyEquiv {n : ℕ} (μ : Fin n → ℝ) :
    Fin n ≃ ({ i : Fin n // 0 < μ i } ⊕ { i : Fin n // μ i < 0 }) ⊕ { i : Fin n // μ i = 0 } where
  toFun i :=
    if hpos : 0 < μ i then Sum.inl (Sum.inl ⟨i, hpos⟩)
    else if hneg : μ i < 0 then Sum.inl (Sum.inr ⟨i, hneg⟩)
    else Sum.inr ⟨i, le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)⟩
  invFun s := match s with
    | Sum.inl (Sum.inl i) => i.1
    | Sum.inl (Sum.inr i) => i.1
    | Sum.inr i => i.1
  left_inv i := by
    by_cases hpos : 0 < μ i
    · simp [hpos]
    · by_cases hneg : μ i < 0
      · simp [hpos, hneg]
      · simp [hpos, hneg]
  right_inv s := by
    rcases s with (⟨i, hi⟩ | ⟨i, hi⟩) | ⟨i, hi⟩
    · simp [hi]
    · have hnot : ¬ 0 < μ i := not_lt_of_gt hi
      simp [hnot, hi]
    · have hnot1 : ¬ 0 < μ i := by simp [hi]
      have hnot2 : ¬ μ i < 0 := by simp [hi]
      simp [hnot1, hnot2]

private lemma hilbert_finite_sylvester
    {E₁ E₂ : Type u} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [FiniteDimensional ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [FiniteDimensional ℂ E₂] (hdim : Module.finrank ℂ E₁ = Module.finrank ℂ E₂)
    {A : E₁ →L[ℂ] E₁} {B : E₂ →L[ℂ] E₂}
    (hA : _root_.IsSelfAdjoint A) (hB : _root_.IsSelfAdjoint B)
    (hpos : posHermitianIndex (KreinSpace.ofHilbertSpace E₁) A =
      posHermitianIndex (KreinSpace.ofHilbertSpace E₂) B)
    (hneg : negHermitianIndex (KreinSpace.ofHilbertSpace E₁) A =
      negHermitianIndex (KreinSpace.ofHilbertSpace E₂) B) :
    IsKreinCongruent (KreinSpace.ofHilbertSpace E₁) (KreinSpace.ofHilbertSpace E₂) A B := by
  set n := Module.finrank ℂ E₁
  have hn₁ : Module.finrank ℂ E₁ = n := rfl
  have hn₂ : Module.finrank ℂ E₂ = n := hdim.symm
  let hAsymm : (A : E₁ →ₗ[ℂ] E₁).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
  let hBsymm : (B : E₂ →ₗ[ℂ] E₂).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB
  let b₁ : OrthonormalBasis (Fin n) ℂ E₁ := hAsymm.eigenvectorBasis hn₁
  let b₂ : OrthonormalBasis (Fin n) ℂ E₂ := hBsymm.eigenvectorBasis hn₂
  let μ₁ : Fin n → ℝ := hAsymm.eigenvalues hn₁
  let μ₂ : Fin n → ℝ := hBsymm.eigenvalues hn₂
  have hcard_pos : Fintype.card { i : Fin n // 0 < μ₁ i } =
      Fintype.card { i : Fin n // 0 < μ₂ i } :=
    Nat.cast_injective ((card_pos_eigenvalues_eq_posHermitianIndex hA hn₁).symm.trans
      (hpos.trans (card_pos_eigenvalues_eq_posHermitianIndex hB hn₂)))
  have hcard_neg : Fintype.card { i : Fin n // μ₁ i < 0 } =
      Fintype.card { i : Fin n // μ₂ i < 0 } :=
    Nat.cast_injective ((card_neg_eigenvalues_eq_negHermitianIndex hA hn₁).symm.trans
      (hneg.trans (card_neg_eigenvalues_eq_negHermitianIndex hB hn₂)))
  have hcard_zero : Fintype.card { i : Fin n // μ₁ i = 0 } =
      Fintype.card { i : Fin n // μ₂ i = 0 } := by
    have ht₁ := Fintype.card_congr (trichotomyEquiv μ₁)
    have ht₂ := Fintype.card_congr (trichotomyEquiv μ₂)
    simp only [Fintype.card_sum, Fintype.card_fin] at ht₁ ht₂
    omega
  let σ : Equiv.Perm (Fin n) :=
    (trichotomyEquiv μ₁).trans
      (((Fintype.equivOfCardEq hcard_pos).sumCongr (Fintype.equivOfCardEq hcard_neg)).sumCongr
        (Fintype.equivOfCardEq hcard_zero) |>.trans (trichotomyEquiv μ₂).symm)
  have hσ_pos : ∀ i : Fin n, 0 < μ₁ i ↔ 0 < μ₂ (σ i) := fun i ↦ by
    by_cases hpos1 : 0 < μ₁ i
    · have h2 := (Fintype.equivOfCardEq hcard_pos ⟨i, hpos1⟩).2
      have hσi : σ i = ((Fintype.equivOfCardEq hcard_pos ⟨i, hpos1⟩) : Fin n) := by
        simp [σ, trichotomyEquiv, hpos1]
      rw [hσi]; exact ⟨fun _ ↦ h2, fun _ ↦ hpos1⟩
    · by_cases hneg1 : μ₁ i < 0
      · have h2 := (Fintype.equivOfCardEq hcard_neg ⟨i, hneg1⟩).2
        have hσi : σ i = ((Fintype.equivOfCardEq hcard_neg ⟨i, hneg1⟩) : Fin n) := by
          simp [σ, trichotomyEquiv, hpos1, hneg1]
        rw [hσi]; exact ⟨fun h ↦ absurd h hpos1, fun h ↦ absurd h (not_lt_of_gt h2)⟩
      · have hzero1 : μ₁ i = 0 := le_antisymm (not_lt.mp hpos1) (not_lt.mp hneg1)
        have h2 := (Fintype.equivOfCardEq hcard_zero ⟨i, hzero1⟩).2
        have hσi : σ i = ((Fintype.equivOfCardEq hcard_zero ⟨i, hzero1⟩) : Fin n) := by
          simp [σ, trichotomyEquiv, hpos1, hneg1]
        rw [hσi]; simp [hpos1, h2]
  have hσ_neg : ∀ i : Fin n, μ₁ i < 0 ↔ μ₂ (σ i) < 0 := fun i ↦ by
    by_cases hpos1 : 0 < μ₁ i
    · have h2 := (Fintype.equivOfCardEq hcard_pos ⟨i, hpos1⟩).2
      have hσi : σ i = ((Fintype.equivOfCardEq hcard_pos ⟨i, hpos1⟩) : Fin n) := by
        simp [σ, trichotomyEquiv, hpos1]
      rw [hσi]; exact ⟨fun h ↦ absurd h (not_lt_of_gt hpos1), fun h ↦ absurd h (not_lt_of_gt h2)⟩
    · by_cases hneg1 : μ₁ i < 0
      · have h2 := (Fintype.equivOfCardEq hcard_neg ⟨i, hneg1⟩).2
        have hσi : σ i = ((Fintype.equivOfCardEq hcard_neg ⟨i, hneg1⟩) : Fin n) := by
          simp [σ, trichotomyEquiv, hpos1, hneg1]
        rw [hσi]; exact ⟨fun _ ↦ h2, fun _ ↦ hneg1⟩
      · have hzero1 : μ₁ i = 0 := le_antisymm (not_lt.mp hpos1) (not_lt.mp hneg1)
        have h2 := (Fintype.equivOfCardEq hcard_zero ⟨i, hzero1⟩).2
        have hσi : σ i = ((Fintype.equivOfCardEq hcard_zero ⟨i, hzero1⟩) : Fin n) := by
          simp [σ, trichotomyEquiv, hpos1, hneg1]
        rw [hσi]; simp [hneg1, h2]
  have hσ_zero : ∀ i : Fin n, μ₁ i = 0 ↔ μ₂ (σ i) = 0 := fun i ↦
    ⟨fun h ↦ le_antisymm (not_lt.mp fun hlt ↦ by linarith [(hσ_pos i).mpr hlt])
        (not_lt.mp fun hlt ↦ by linarith [(hσ_neg i).mpr hlt]),
     fun h ↦ le_antisymm (not_lt.mp fun hlt ↦ by linarith [(hσ_pos i).mp hlt])
        (not_lt.mp fun hlt ↦ by linarith [(hσ_neg i).mp hlt])⟩
  let s : Fin n → ℝ := fun i ↦ if μ₁ i = 0 then 1 else Real.sqrt (|μ₁ i| / |μ₂ (σ i)|)
  have hs_pos : ∀ i : Fin n, 0 < s i := fun i ↦ by
    by_cases h0 : μ₁ i = 0
    · simp [s, h0]
    · simp only [s, h0, ↓reduceIte]
      exact Real.sqrt_pos.mpr
        (div_pos (abs_pos.mpr h0) (abs_pos.mpr fun h ↦ h0 ((hσ_zero i).mpr h)))
  have hs_sq : ∀ i : Fin n, (s i) ^ 2 * μ₂ (σ i) = μ₁ i := fun i ↦ by
    rcases lt_trichotomy 0 (μ₁ i) with hpos1 | hzero1 | hneg1
    · have hpos2 : 0 < μ₂ (σ i) := (hσ_pos i).mp hpos1
      simp only [s, ne_of_gt hpos1, ↓reduceIte, abs_of_pos hpos1, abs_of_pos hpos2]
      rw [Real.sq_sqrt (div_nonneg hpos1.le hpos2.le), div_mul_cancel₀ _ (ne_of_gt hpos2)]
    · simp [s, hzero1.symm, (hσ_zero i).mp hzero1.symm]
    · have hneg2 : μ₂ (σ i) < 0 := (hσ_neg i).mp hneg1
      simp only [s, ne_of_lt hneg1, ↓reduceIte, abs_of_neg hneg1, abs_of_neg hneg2, neg_div_neg_eq]
      rw [Real.sq_sqrt (div_nonneg_of_nonpos hneg1.le hneg2.le), div_mul_cancel₀ _ (ne_of_lt hneg2)]
  let U : E₁ ≃ₗᵢ[ℂ] E₂ :=
    b₁.repr.trans ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ).trans b₂.repr.symm)
  have hU_apply : ∀ i : Fin n, U (b₁ i) = b₂ (σ i) := fun i ↦ by
    apply b₂.repr.injective
    simp only [U, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
      b₁.repr_self, EuclideanSpace.piLpCongrLeft_single, b₂.repr_self]
  let u : Fin n → ℂˣ := fun i ↦
    Units.mk0 (s i : ℂ) (Complex.ofReal_ne_zero.mpr (ne_of_gt (hs_pos i)))
  let S : E₁ ≃ₗ[ℂ] E₁ := b₁.toBasis.equiv (b₁.toBasis.unitsSMul u) (Equiv.refl (Fin n))
  let X : E₁ ≃L[ℂ] E₂ := (S.trans U.toLinearEquiv).toContinuousLinearEquiv
  have hX_apply : ∀ i : Fin n, X (b₁ i) = (s i : ℂ) • b₂ (σ i) := fun i ↦ by
    change U (S (b₁ i)) = _
    have hSi : S (b₁ i) = (s i : ℂ) • b₁ i := by
      have hbi : b₁.toBasis i = b₁ i := congrFun (OrthonormalBasis.coe_toBasis b₁) i
      rw [← hbi]
      dsimp only [S]
      rw [Module.Basis.equiv_apply]
      simp [Module.Basis.unitsSMul_apply, u, hbi]
    rw [hSi, map_smul, hU_apply]
  have hXadj_apply : ∀ i : Fin n, (X : E₁ →L[ℂ] E₂).adjoint (b₂ (σ i)) = (s i : ℂ) • b₁ i :=
    fun i ↦ by
      apply b₁.repr.injective
      ext j
      rw [b₁.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearEquiv.coe_coe, hX_apply j, inner_smul_left, Complex.conj_ofReal,
        map_smul, b₁.repr_self]
      change (s j : ℂ) * ⟪b₂ (σ j), b₂ (σ i)⟫_ℂ =
        (s i : ℂ) * (EuclideanSpace.single i (1 : ℂ)).ofLp j
      rw [PiLp.ofLp_single]
      by_cases hij : i = j
      · subst hij
        rw [inner_self_eq_norm_sq_to_K, b₂.orthonormal.1 (σ i), Pi.single_eq_same]
        norm_num
      · have hσji : σ j ≠ σ i := fun h ↦ hij (σ.injective h).symm
        rw [b₂.orthonormal.2 hσji, mul_zero, Pi.single_eq_of_ne (Ne.symm hij), mul_zero]
  refine ⟨X, ?_⟩
  rw [KreinSpace.adjoint_ofHilbertSpace]
  apply ContinuousLinearMap.coe_inj.mp
  apply b₁.toBasis.ext
  intro i
  change (A : E₁ →ₗ[ℂ] E₁) (b₁ i) = (X : E₁ →L[ℂ] E₂).adjoint (B (X (b₁ i)))
  rw [hAsymm.apply_eigenvectorBasis hn₁ i, hX_apply i, map_smul]
  change _ = (X : E₁ →L[ℂ] E₂).adjoint ((s i : ℂ) • (B : E₂ →ₗ[ℂ] E₂) (b₂ (σ i)))
  rw [hBsymm.apply_eigenvectorBasis hn₂ (σ i), map_smul, map_smul, hXadj_apply i,
    smul_smul, smul_smul]
  congr 1
  calc
    (μ₁ i : ℂ) = (((s i) ^ 2 * μ₂ (σ i) : ℝ) : ℂ) := by rw [hs_sq i]
    _ = (s i : ℂ) * ((μ₂ (σ i) : ℂ) * (s i : ℂ)) := by push_cast; ring
    _ = (s i : ℂ) * (hBsymm.eigenvalues hn₂ (σ i) : ℂ) * (s i : ℂ) := by
      dsimp only [μ₂]; ring

/-- Sylvester's theorem on finite-dimensional Kreĭn spaces: two Kreĭn self-adjoint operators on
finite-dimensional Kreĭn spaces of the same dimension are congruent if and only if their positive
and negative Hermitian indices coincide. -/
theorem krein_sylvester_theorem
    {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [FiniteDimensional ℂ H]
    {K : Type u} [AddCommGroup K] [Module ℂ K] [TopologicalSpace K] [FiniteDimensional ℂ K]
    (K₁ : KreinSpace H) (K₂ : KreinSpace K) (hdim : Module.finrank ℂ H = Module.finrank ℂ K)
    {A : H →L[ℂ] H} {B : K →L[ℂ] K}
    (hA : K₁.IsSelfAdjoint A) (hB : K₂.IsSelfAdjoint B) :
    IsKreinCongruent K₁ K₂ A B ↔
      posHermitianIndex K₁ A = posHermitianIndex K₂ B ∧
      negHermitianIndex K₁ A = negHermitianIndex K₂ B := by
  refine ⟨fun h ↦ ⟨h.posHermitianIndex_eq', h.negHermitianIndex_eq'⟩, ?_⟩
  rintro ⟨hpos, hneg⟩
  obtain ⟨E₁, _, _, _, A₁, hA₁, hcongA, hposA, hnegA⟩ :=
    exists_hilbert_congruent_same_indices K₁ hA
  obtain ⟨E₂, _, _, _, B₁, hB₁, hcongB, hposB, hnegB⟩ :=
    exists_hilbert_congruent_same_indices K₂ hB
  rcases hcongA with ⟨XA, hXA⟩
  rcases hcongB with ⟨XB, hXB⟩
  have : FiniteDimensional ℂ E₁ := Module.Finite.equiv XA.toLinearEquiv
  have : FiniteDimensional ℂ E₂ := Module.Finite.equiv XB.toLinearEquiv
  have hdimE : Module.finrank ℂ E₁ = Module.finrank ℂ E₂ := by
    rw [← XA.toLinearEquiv.finrank_eq, hdim, XB.toLinearEquiv.finrank_eq]
  have hcongAB : IsKreinCongruent (KreinSpace.ofHilbertSpace E₁)
      (KreinSpace.ofHilbertSpace E₂) A₁ B₁ :=
    hilbert_finite_sylvester hdimE hA₁ hB₁
      (hposA.symm.trans (hpos.trans hposB))
      (hnegA.symm.trans (hneg.trans hnegB))
  exact (IsKreinCongruent.trans ⟨XA, hXA⟩ hcongAB).trans (IsKreinCongruent.symm ⟨XB, hXB⟩)

end SylvesterTheorem

/-! ### $C$-fundamental decompositions and converse (Theorems 2.7, Remark 2.8, Theorem 2.9) -/

section Decompositions

universe u

private lemma isClosed_range_pvm_proj_local {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (C : E →L[ℂ] E) [IsStarNormal C] (B : Set (spectrum ℂ C)) (hB : MeasurableSet B) :
    IsClosed ((LinearMap.range (C.spectralPVM.proj B hB).toLinearMap : Submodule ℂ E) : Set E) := by
  have heq : LinearMap.range (C.spectralPVM.proj B hB).toLinearMap =
      LinearMap.ker (ContinuousLinearMap.id ℂ E - C.spectralPVM.proj B hB).toLinearMap := by
    ext x
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker,
      sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    refine ⟨?_, fun hx ↦ ⟨x, hx.symm⟩⟩
    rintro ⟨y, rfl⟩
    exact (C.spectralPVM.proj_apply_proj B hB y).symm
  rw [heq]
  exact (ContinuousLinearMap.id ℂ E - C.spectralPVM.proj B hB).isClosed_ker

private lemma isClosed_hilbertSpectralSup {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (C : E →L[ℂ] E) [IsStarNormal C] {B₁ B₂ : Set (spectrum ℂ C)}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hdisj : Disjoint B₁ B₂) :
    IsClosed (((LinearMap.range (C.spectralPVM.proj B₁ hB₁).toLinearMap ⊔
      LinearMap.range (C.spectralPVM.proj B₂ hB₂).toLinearMap : Submodule ℂ E)) : Set E) := by
  have hsup_eq : LinearMap.range (C.spectralPVM.proj B₁ hB₁).toLinearMap ⊔
      LinearMap.range (C.spectralPVM.proj B₂ hB₂).toLinearMap =
      LinearMap.range (C.spectralPVM.proj (B₁ ∪ B₂) (hB₁.union hB₂)).toLinearMap := by
    refine le_antisymm ?_ ?_
    · exact sup_le (C.spectralPVM.range_proj_mono Set.subset_union_left hB₁ (hB₁.union hB₂))
        (C.spectralPVM.range_proj_mono Set.subset_union_right hB₂ (hB₁.union hB₂))
    · rintro _ ⟨u, rfl⟩
      rw [ContinuousLinearMap.coe_coe, C.spectralPVM.proj_union hB₁ hB₂ hdisj, add_apply]
      exact Submodule.add_mem_sup ⟨u, rfl⟩ ⟨u, rfl⟩
  rw [hsup_eq]
  exact isClosed_range_pvm_proj_local C (B₁ ∪ B₂) (hB₁.union hB₂)

private lemma isOrtho_hilbertSpectralMap {H E : Type u}
    [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (K : KreinSpace H) {C : H →L[ℂ] H} {D : E →L[ℂ] E} [IsStarNormal D]
    (X : H ≃L[ℂ] E)
    (hCX : C = K.adjoint (KreinSpace.ofHilbertSpace E) (X : H →L[ℂ] E) ∘L D ∘L (X : H →L[ℂ] E))
    {B₁ B₂ : Set (spectrum ℂ D)} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hdisj : Disjoint B₁ B₂) :
    IsCSubmoduleOrtho K C
      ((LinearMap.range (D.spectralPVM.proj B₁ hB₁).toLinearMap).map X.symm.toLinearMap)
      ((LinearMap.range (D.spectralPVM.proj B₂ hB₂).toLinearMap).map X.symm.toLinearMap) := by
  intro f hf g hg
  rcases Submodule.mem_map.mp hf with ⟨_, ⟨u, rfl⟩, rfl⟩
  rcases Submodule.mem_map.mp hg with ⟨_, ⟨v, rfl⟩, rfl⟩
  rw [← isCOrtho_iff, congruent_isCOrtho_iff hCX]
  simp only [LinearEquiv.coe_coe, isCOrtho_iff, KreinSpace.ofHilbertSpace_inner_apply]
  have hXsymm : ∀ w : E, X (X.symm.toLinearEquiv w) = w := X.apply_symm_apply
  rw [hXsymm, hXsymm]
  have hcomm : Commute D (D.spectralPVM.proj B₁ hB₁) :=
    (D.forall_commute_spectralPVM_proj_iff D).mpr (Commute.refl D) B₁ hB₁
  have hDu : D ((D.spectralPVM.proj B₁ hB₁ : E →ₗ[ℂ] E) u) =
      (D.spectralPVM.proj B₁ hB₁ : E →ₗ[ℂ] E) (D u) :=
    DFunLike.congr_fun hcomm.eq u
  rw [hDu, (D.spectralPVM.isSelfAdjoint_proj B₁ hB₁).isSymmetric]
  change ⟪D u, (D.spectralPVM.proj B₁ hB₁ * D.spectralPVM.proj B₂ hB₂) v⟫_ℂ = 0
  rw [D.spectralPVM.proj_mul_eq_zero_of_disjoint hB₁ hB₂ hdisj, zero_apply, inner_zero_right]

/-- Every Kreĭn self-adjoint operator `C` on a Kreĭn space `(H, K)` admits a $C$-fundamental
decomposition `H = M_+ + M_- + M_0`. -/
theorem exists_cFundamental_decomposition
    {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    (K : KreinSpace H) {C : H →L[ℂ] H} (hC : K.IsSelfAdjoint C) :
    ∃ (M_pos M_neg M_zero : Submodule ℂ H)
      (hM_pos : IsClosed (M_pos : Set H)) (hM_neg : IsClosed (M_neg : Set H)),
      M_pos ⊔ M_neg ⊔ M_zero = ⊤ ∧
      IsCStrictlyPos K C M_pos ∧
      IsCStrictlyNeg K C M_neg ∧
      M_zero = LinearMap.ker C.toLinearMap ∧
      IsClosed ((M_pos ⊔ M_neg : Submodule ℂ H) : Set H) ∧
      IsClosed ((M_pos ⊔ M_zero : Submodule ℂ H) : Set H) ∧
      IsClosed ((M_neg ⊔ M_zero : Submodule ℂ H) : Set H) ∧
      IsCSubmoduleOrtho K C M_pos M_neg ∧
      IsCSubmoduleOrtho K C M_pos M_zero ∧
      IsCSubmoduleOrtho K C M_neg M_zero ∧
      K.subspaceDim M_pos hM_pos = posHermitianIndex K C ∧
      K.subspaceDim M_neg hM_neg = negHermitianIndex K C := by
  obtain ⟨E, _, _, _, D, hD, X, hCX⟩ := exists_hilbert_congruent K hC
  have : IsStarNormal D := hD.isStarNormal
  have hcong : IsKreinCongruent K (KreinSpace.ofHilbertSpace E) C D := ⟨X, hCX⟩
  let E_pos := hilbertPosSpectralSubspace D
  let E_neg := hilbertNegSpectralSubspace D
  let E_zero := hilbertZeroSpectralSubspace D
  let M_pos : Submodule ℂ H := E_pos.map X.symm.toLinearMap
  let M_neg : Submodule ℂ H := E_neg.map X.symm.toLinearMap
  let M_zero : Submodule ℂ H := E_zero.map X.symm.toLinearMap
  have hM_pos : IsClosed (M_pos : Set H) :=
    X.symm.toHomeomorph.isClosed_image.mpr (isClosed_hilbertPosSpectralSubspace D)
  have hM_neg : IsClosed (M_neg : Set H) :=
    X.symm.toHomeomorph.isClosed_image.mpr (isClosed_hilbertNegSpectralSubspace D)
  have hspan : M_pos ⊔ M_neg ⊔ M_zero = ⊤ := by
    dsimp only [M_pos, M_neg, M_zero]
    rw [← Submodule.map_sup, ← Submodule.map_sup, sup_hilbertSpectralSubspaces_eq_top D,
      Submodule.map_top, LinearEquiv.range]
  have hpos : IsCStrictlyPos K C M_pos :=
    (isCStrictlyPos_map_iff_of_eq_adjoint_comp hCX M_pos).mpr
      (by rw [submodule_map_map_symm]; exact isCStrictlyPos_hilbertPosSpectralSubspace D)
  have hneg : IsCStrictlyNeg K C M_neg :=
    (isCStrictlyNeg_map_iff_of_eq_adjoint_comp hCX M_neg).mpr
      (by rw [submodule_map_map_symm]; exact isCStrictlyNeg_hilbertNegSpectralSubspace D)
  have hzero : M_zero = LinearMap.ker C.toLinearMap := by
    ext f
    simp only [M_zero, E_zero, hilbertZeroSpectralSubspace_eq_ker D hD, Submodule.mem_map,
      LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine ⟨?_, fun hf ↦ ?_⟩
    · rintro ⟨u, hu, rfl⟩
      rw [hCX]; simp [hu]
    · refine ⟨X f, ?_, X.symm_apply_apply f⟩
      have hadj_inj :
          Function.Injective (K.adjoint (KreinSpace.ofHilbertSpace E) (X : H →L[ℂ] E)) :=
        (K.adjointEquiv (KreinSpace.ofHilbertSpace E) X).injective
      apply hadj_inj
      rw [map_zero, ← hf, hCX]; rfl
  have hclosed_pn : IsClosed ((M_pos ⊔ M_neg : Submodule ℂ H) : Set H) := by
    dsimp only [M_pos, M_neg]; rw [← Submodule.map_sup]
    exact X.symm.toHomeomorph.isClosed_image.mpr
      (isClosed_hilbertSpectralSup D _ _ (disjoint_posSpecSet_negSpecSet D))
  have hclosed_pz : IsClosed ((M_pos ⊔ M_zero : Submodule ℂ H) : Set H) := by
    dsimp only [M_pos, M_zero]; rw [← Submodule.map_sup]
    exact X.symm.toHomeomorph.isClosed_image.mpr
      (isClosed_hilbertSpectralSup D _ _ (disjoint_posSpecSet_zeroSpecSet D))
  have hclosed_nz : IsClosed ((M_neg ⊔ M_zero : Submodule ℂ H) : Set H) := by
    dsimp only [M_neg, M_zero]; rw [← Submodule.map_sup]
    exact X.symm.toHomeomorph.isClosed_image.mpr
      (isClosed_hilbertSpectralSup D _ _ (disjoint_negSpecSet_zeroSpecSet D))
  let K₀ := KreinSpace.ofHilbertSpace E
  have hsubdim_eq : ∀ {U V : Submodule ℂ E} (hU : IsClosed (U : Set E)) (hV : IsClosed (V : Set E)),
      U = V → K₀.subspaceDim U hU = K₀.subspaceDim V hV := by
    rintro U _ hU _ rfl; rfl
  have hM_pos_map : M_pos.map X.toLinearMap = E_pos := by ext u; simp [M_pos]
  have hM_neg_map : M_neg.map X.toLinearMap = E_neg := by ext u; simp [M_neg]
  have hdim_pos : K.subspaceDim M_pos hM_pos = posHermitianIndex K C := by
    have h1 : K.subspaceDim M_pos hM_pos =
        K₀.subspaceDim E_pos (isClosed_hilbertPosSpectralSubspace D) :=
      Cardinal.lift_inj.mp ((congruent_subspaceDim_eq K K₀ X M_pos hM_pos).trans
        (Cardinal.lift_inj.mpr (hsubdim_eq _ _ hM_pos_map)))
    have h2 : K₀.subspaceDim E_pos (isClosed_hilbertPosSpectralSubspace D) =
        posHermitianIndex K₀ D := by
      rw [posHermitianIndex_ofHilbertSpace_eq D hD,
        ofHilbertSpace_subspaceDim_eq_local E_pos (isClosed_hilbertPosSpectralSubspace D)]
    exact h1.trans (h2.trans hcong.posHermitianIndex_eq'.symm)
  have hdim_neg : K.subspaceDim M_neg hM_neg = negHermitianIndex K C := by
    have h1 : K.subspaceDim M_neg hM_neg =
        K₀.subspaceDim E_neg (isClosed_hilbertNegSpectralSubspace D) :=
      Cardinal.lift_inj.mp ((congruent_subspaceDim_eq K K₀ X M_neg hM_neg).trans
        (Cardinal.lift_inj.mpr (hsubdim_eq _ _ hM_neg_map)))
    have h2 : K₀.subspaceDim E_neg (isClosed_hilbertNegSpectralSubspace D) =
        negHermitianIndex K₀ D := by
      rw [negHermitianIndex_ofHilbertSpace_eq D hD,
        ofHilbertSpace_subspaceDim_eq_local E_neg (isClosed_hilbertNegSpectralSubspace D)]
    exact h1.trans (h2.trans hcong.negHermitianIndex_eq'.symm)
  exact ⟨M_pos, M_neg, M_zero, hM_pos, hM_neg, hspan, hpos, hneg, hzero,
    hclosed_pn, hclosed_pz, hclosed_nz,
    isOrtho_hilbertSpectralMap K X hCX _ _ (disjoint_posSpecSet_negSpecSet D),
    isOrtho_hilbertSpectralMap K X hCX _ _ (disjoint_posSpecSet_zeroSpecSet D),
    isOrtho_hilbertSpectralMap K X hCX _ _ (disjoint_negSpecSet_zeroSpecSet D),
    hdim_pos, hdim_neg⟩

/-- Remark 2.8 (Hilbert-space case): when `H` is a Hilbert space and `C` is self-adjoint, the
spectral subspaces `M_+`, `M_-`, `M_0` provide a $C$-fundamental decomposition whose summands are
additionally invariant under `C`. -/
theorem exists_cFundamental_decomposition_invariant_of_hilbert
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : E →L[ℂ] E} (hC : _root_.IsSelfAdjoint C) :
    let K := KreinSpace.ofHilbertSpace E
    ∃ (M_pos M_neg M_zero : Submodule ℂ E)
      (hM_pos : IsClosed (M_pos : Set E)) (hM_neg : IsClosed (M_neg : Set E)),
      M_pos ⊔ M_neg ⊔ M_zero = ⊤ ∧
      IsCStrictlyPos K C M_pos ∧
      IsCStrictlyNeg K C M_neg ∧
      M_zero = LinearMap.ker C.toLinearMap ∧
      IsClosed ((M_pos ⊔ M_neg : Submodule ℂ E) : Set E) ∧
      IsClosed ((M_pos ⊔ M_zero : Submodule ℂ E) : Set E) ∧
      IsClosed ((M_neg ⊔ M_zero : Submodule ℂ E) : Set E) ∧
      IsCSubmoduleOrtho K C M_pos M_neg ∧
      IsCSubmoduleOrtho K C M_pos M_zero ∧
      IsCSubmoduleOrtho K C M_neg M_zero ∧
      K.subspaceDim M_pos hM_pos = posHermitianIndex K C ∧
      K.subspaceDim M_neg hM_neg = negHermitianIndex K C ∧
      (∀ f ∈ M_pos, C f ∈ M_pos) ∧
      (∀ f ∈ M_neg, C f ∈ M_neg) ∧
      (∀ f ∈ M_zero, C f ∈ M_zero) := by
  intro K
  have : IsStarNormal C := hC.isStarNormal
  let M_pos := hilbertPosSpectralSubspace C
  let M_neg := hilbertNegSpectralSubspace C
  let M_zero := hilbertZeroSpectralSubspace C
  have hM_pos : IsClosed (M_pos : Set E) := isClosed_hilbertPosSpectralSubspace C
  have hM_neg : IsClosed (M_neg : Set E) := isClosed_hilbertNegSpectralSubspace C
  have hinv_pvm : ∀ {B : Set (spectrum ℂ C)} (hB : MeasurableSet B),
      ∀ f ∈ LinearMap.range (C.spectralPVM.proj B hB).toLinearMap,
        C f ∈ LinearMap.range (C.spectralPVM.proj B hB).toLinearMap := by
    intro B hB f ⟨u, hu⟩
    have hcomm : Commute C (C.spectralPVM.proj B hB) :=
      (C.forall_commute_spectralPVM_proj_iff C).mpr (Commute.refl C) B hB
    refine ⟨C u, ?_⟩
    change (C.spectralPVM.proj B hB) (C u) = C f
    rw [← hu]
    exact (DFunLike.congr_fun hcomm.eq u).symm
  have hdim_pos : K.subspaceDim M_pos hM_pos = posHermitianIndex K C := by
    rw [posHermitianIndex_ofHilbertSpace_eq C hC, ofHilbertSpace_subspaceDim_eq_local M_pos hM_pos]
  have hdim_neg : K.subspaceDim M_neg hM_neg = negHermitianIndex K C := by
    rw [negHermitianIndex_ofHilbertSpace_eq C hC, ofHilbertSpace_subspaceDim_eq_local M_neg hM_neg]
  have hCX : C = K.adjoint K (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) ∘L C ∘L
      (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) := by
    change C = K.adjoint K (ContinuousLinearMap.id ℂ E) ∘L C ∘L ContinuousLinearMap.id ℂ E
    rw [K.adjoint_id, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  have hortho_map : ∀ {B₁ B₂ : Set (spectrum ℂ C)} (hB₁ : MeasurableSet B₁)
      (hB₂ : MeasurableSet B₂) (hdisj : Disjoint B₁ B₂),
      IsCSubmoduleOrtho K C
        (LinearMap.range (C.spectralPVM.proj B₁ hB₁).toLinearMap)
        (LinearMap.range (C.spectralPVM.proj B₂ hB₂).toLinearMap) := by
    intro B₁ B₂ hB₁ hB₂ hdisj
    have h := isOrtho_hilbertSpectralMap K (ContinuousLinearEquiv.refl ℂ E) hCX hB₁ hB₂ hdisj
    have hid : ∀ M : Submodule ℂ E,
        M.map (ContinuousLinearEquiv.refl ℂ E).symm.toLinearEquiv.toLinearMap = M := fun M ↦ by
      ext x; simp
    rwa [hid, hid] at h
  exact ⟨M_pos, M_neg, M_zero, hM_pos, hM_neg,
    sup_hilbertSpectralSubspaces_eq_top C,
    isCStrictlyPos_hilbertPosSpectralSubspace C,
    isCStrictlyNeg_hilbertNegSpectralSubspace C,
    hilbertZeroSpectralSubspace_eq_ker C hC,
    isClosed_hilbertSpectralSup C _ _ (disjoint_posSpecSet_negSpecSet C),
    isClosed_hilbertSpectralSup C _ _ (disjoint_posSpecSet_zeroSpecSet C),
    isClosed_hilbertSpectralSup C _ _ (disjoint_negSpecSet_zeroSpecSet C),
    hortho_map _ _ (disjoint_posSpecSet_negSpecSet C),
    hortho_map _ _ (disjoint_posSpecSet_zeroSpecSet C),
    hortho_map _ _ (disjoint_negSpecSet_zeroSpecSet C),
    hdim_pos, hdim_neg,
    hinv_pvm (isOpen_posSpecSet C).measurableSet,
    hinv_pvm (isOpen_negSpecSet C).measurableSet,
    hinv_pvm (isClosed_zeroSpecSet C).measurableSet⟩

private lemma exists_closed_complement_proj
    {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    (K : KreinSpace H) {U V : Submodule ℂ H} (hU : IsClosed (U : Set H)) (hV : IsClosed (V : Set H))
    (hUV : IsCompl U V) :
    ∃ Q : H →L[ℂ] H,
      Q ∘L Q = Q ∧ LinearMap.range Q.toLinearMap = U ∧ LinearMap.ker Q.toLinearMap = V ∧
      ∀ (u v : H), u ∈ U → v ∈ V → Q (u + v) = u := by
  let A := K.associatedHilbertSpace
  let U' : Submodule ℂ A.Carrier := U.map A.toCarrier.toLinearMap
  let V' : Submodule ℂ A.Carrier := V.map A.toCarrier.toLinearMap
  have hU' : IsClosed (U' : Set A.Carrier) := A.toCarrier.toHomeomorph.isClosed_image.mpr hU
  have hV' : IsClosed (V' : Set A.Carrier) := A.toCarrier.toHomeomorph.isClosed_image.mpr hV
  have hUV' : IsCompl U' V' := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · ext z
      simp only [Submodule.mem_inf, U', V', Submodule.mem_map, Submodule.mem_bot]
      refine ⟨?_, fun h ↦ by
        subst h; exact ⟨⟨0, U.zero_mem, map_zero _⟩, ⟨0, V.zero_mem, map_zero _⟩⟩⟩
      rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, hvu⟩⟩
      have huV : u ∈ U ⊓ V := ⟨hu, A.toCarrier.injective hvu.symm ▸ hv⟩
      rw [hUV.inf_eq_bot, Submodule.mem_bot] at huV
      simp [huV]
    · rw [← Submodule.map_sup, hUV.sup_eq_top, Submodule.map_top, LinearEquiv.range]
  have hrange_sub : LinearMap.range U'.subtype = U' := Submodule.range_subtype U'
  let p : A.Carrier →ₗ[ℂ] U' :=
    LinearMap.linearProjOfIsCompl V' U'.subtype U'.injective_subtype (hrange_sub.symm ▸ hUV')
  let q : A.Carrier →ₗ[ℂ] A.Carrier := U'.subtype.comp p
  have hq_apply_left : ∀ z ∈ U', q z = z := fun z hz ↦
    congrArg Subtype.val (LinearMap.linearProjOfIsCompl_apply_left (q := V') (i := U'.subtype)
      U'.injective_subtype (hrange_sub.symm ▸ hUV') ⟨z, hz⟩)
  have hq_apply_right : ∀ z ∈ V', q z = 0 := fun z hz ↦ by
    have h := LinearMap.linearProjOfIsCompl_apply_right' (q := V') (i := U'.subtype)
      U'.injective_subtype (hrange_sub.symm ▸ hUV') z hz
    simp only [q, LinearMap.comp_apply, p, h, map_zero]
  have hq_range : LinearMap.range q = U' :=
    le_antisymm (by rintro _ ⟨z, rfl⟩; exact (p z).2) (fun z hz ↦ ⟨z, hq_apply_left z hz⟩)
  have hq_ker : LinearMap.ker q = V' := by
    ext z
    simp only [LinearMap.mem_ker, q, LinearMap.comp_apply, Submodule.coe_subtype,
      ZeroMemClass.coe_eq_zero]
    rw [← LinearMap.mem_ker, LinearMap.ker_linearProjOfIsCompl]
  have hgraph : IsClosed (q.graph : Set (A.Carrier × A.Carrier)) := by
    have heq : (q.graph : Set (A.Carrier × A.Carrier)) =
        { w : A.Carrier × A.Carrier | w.2 ∈ U' ∧ w.1 - w.2 ∈ V' } := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq]
      change y = q x ↔ y ∈ U' ∧ x - y ∈ V'
      refine ⟨?_, ?_⟩
      · rintro rfl
        refine ⟨hq_range ▸ LinearMap.mem_range_self q x, ?_⟩
        rw [← hq_ker, LinearMap.mem_ker, map_sub, hq_apply_left (q x)
          (hq_range ▸ LinearMap.mem_range_self q x), sub_self]
      · rintro ⟨hyU, hxyV⟩
        have h1 : q (x - y) = 0 := hq_apply_right (x - y) hxyV
        rw [map_sub, hq_apply_left y hyU, sub_eq_zero] at h1
        exact h1.symm
    rw [heq]
    exact (hU'.preimage continuous_snd).inter (hV'.preimage (continuous_fst.sub continuous_snd))
  let Q' : A.Carrier →L[ℂ] A.Carrier :=
    { toLinearMap := q, cont := q.continuous_of_isClosed_graph hgraph }
  let Q : H →L[ℂ] H :=
    (A.toCarrier.symm : A.Carrier →L[ℂ] H) ∘L Q' ∘L (A.toCarrier : H →L[ℂ] A.Carrier)
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Q, Q', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.coe_mk', A.toCarrier.apply_symm_apply]
    congr 1
    exact hq_apply_left (q (A.toCarrier x)) (hq_range ▸ LinearMap.mem_range_self q _)
  · ext x
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Q, Q',
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_mk']
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨y, rfl⟩
      rcases Submodule.mem_map.mp (hq_range ▸ LinearMap.mem_range_self q (A.toCarrier y))
        with ⟨u, hu, huq⟩
      simp only [LinearEquiv.coe_coe] at huq
      have heq : A.toCarrier.symm (q (A.toCarrier y)) = u := by
        rw [← huq]
        exact A.toCarrier.symm_apply_apply u
      rwa [heq]
    · refine ⟨x, ?_⟩
      have hmem : (A.toCarrier : H →ₗ[ℂ] A.Carrier) x ∈ U' := Submodule.mem_map_of_mem hx
      simp only [LinearEquiv.coe_coe] at hmem ⊢
      rw [hq_apply_left (A.toCarrier x) hmem, A.toCarrier.symm_apply_apply]
  · ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Q, Q',
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_mk',
      A.toCarrier.symm.map_eq_zero_iff]
    rw [← LinearMap.mem_ker, hq_ker]
    simp only [V', Submodule.mem_map, LinearEquiv.coe_coe]
    refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rintro ⟨v, hv, hvx⟩
    rwa [← A.toCarrier.injective hvx]
  · intro u v hu hv
    have hu' : A.toCarrier u ∈ U' := Submodule.mem_map_of_mem hu
    have hv' : A.toCarrier v ∈ V' := Submodule.mem_map_of_mem hv
    simp only [Q, Q', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.coe_mk', map_add, hq_apply_left (A.toCarrier u) hu',
      hq_apply_right (A.toCarrier v) hv', map_zero, A.toCarrier.symm_apply_apply, add_zero]

/-- Converse to the $C$-fundamental decomposition theorem: any triple `(M_+, M_-, M_0)` spanning
`H` and satisfying conditions (i)–(iii) is a direct sum (1), admits bounded complementary
projections `Q_+, Q_-, Q_0` (2), and attains `dim M_± = h_±(C)` (iv). -/
theorem cFundamental_decomposition_converse
    {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    (K : KreinSpace H) {C : H →L[ℂ] H}
    (M_pos M_neg M_zero : Submodule ℂ H)
    (hM_pos : IsClosed (M_pos : Set H)) (hM_neg : IsClosed (M_neg : Set H))
    (hspan : M_pos ⊔ M_neg ⊔ M_zero = ⊤)
    (hpos : IsCStrictlyPos K C M_pos) (hneg : IsCStrictlyNeg K C M_neg)
    (hzero : M_zero = LinearMap.ker C.toLinearMap)
    (hclosed_pn : IsClosed ((M_pos ⊔ M_neg : Submodule ℂ H) : Set H))
    (hclosed_pz : IsClosed ((M_pos ⊔ M_zero : Submodule ℂ H) : Set H))
    (hclosed_nz : IsClosed ((M_neg ⊔ M_zero : Submodule ℂ H) : Set H))
    (hortho_pz : IsCSubmoduleOrtho K C M_pos M_zero)
    (hortho_nz : IsCSubmoduleOrtho K C M_neg M_zero) :
    (∀ (f_pos f_neg f_zero : H),
      f_pos ∈ M_pos → f_neg ∈ M_neg → f_zero ∈ M_zero →
      f_pos + f_neg + f_zero = 0 → f_pos = 0 ∧ f_neg = 0 ∧ f_zero = 0) ∧
    (∃ (Q_pos Q_neg Q_zero : H →L[ℂ] H),
      Q_pos ∘L Q_pos = Q_pos ∧
      LinearMap.range Q_pos.toLinearMap = M_pos ∧
      LinearMap.ker Q_pos.toLinearMap = M_neg ⊔ M_zero ∧
      Q_neg ∘L Q_neg = Q_neg ∧
      LinearMap.range Q_neg.toLinearMap = M_neg ∧
      LinearMap.ker Q_neg.toLinearMap = M_pos ⊔ M_zero ∧
      Q_zero ∘L Q_zero = Q_zero ∧
      LinearMap.range Q_zero.toLinearMap = M_zero ∧
      LinearMap.ker Q_zero.toLinearMap = M_pos ⊔ M_neg ∧
      ∀ (f f_pos f_neg f_zero : H),
        f_pos ∈ M_pos → f_neg ∈ M_neg → f_zero ∈ M_zero →
        f = f_pos + f_neg + f_zero →
        Q_pos f = f_pos ∧ Q_neg f = f_neg ∧ Q_zero f = f_zero) ∧
    K.subspaceDim M_pos hM_pos = posHermitianIndex K C ∧
    K.subspaceDim M_neg hM_neg = negHermitianIndex K C := by
  have : T2Space H := K.t2Space
  have hCzero : ∀ f_zero ∈ M_zero, C f_zero = 0 := fun f_zero hf ↦ by
    rw [hzero, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
    exact hf
  have hinner_add_zero : ∀ {M : Submodule ℂ H}, IsCSubmoduleOrtho K C M M_zero →
      ∀ {u z : H}, u ∈ M → z ∈ M_zero →
        K.inner (C (u + z)) (u + z) = K.inner (C u) u := fun hortho u z hu hz ↦ by
    have h12 : K.inner (C u) z = 0 := hortho u hu z hz
    have hCz : C z = 0 := hCzero z hz
    simp [map_add, h12, hCz]
  have hdirect : ∀ (f_pos f_neg f_zero : H),
      f_pos ∈ M_pos → f_neg ∈ M_neg → f_zero ∈ M_zero →
      f_pos + f_neg + f_zero = 0 → f_pos = 0 ∧ f_neg = 0 ∧ f_zero = 0 := by
    intro f_pos f_neg f_zero hf_pos hf_neg hf_zero hsum
    have hpos_eq : f_pos = -(f_neg + f_zero) :=
      eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hsum)
    have hre_pos : (K.inner (C f_pos) f_pos).re ≤ 0 := by
      simp only [hpos_eq, map_neg, LinearMap.neg_apply, neg_neg]
      rw [hinner_add_zero hortho_nz hf_neg hf_zero]
      exact hneg.re_nonpos hf_neg
    have hf_pos0 : f_pos = 0 := hpos.eq_zero_of_re_nonpos hf_pos hre_pos
    have hneg_eq : f_neg = -f_zero :=
      eq_neg_of_add_eq_zero_left (by simpa [hf_pos0] using hsum)
    have hre_neg : 0 ≤ (K.inner (C f_neg) f_neg).re := by
      simp only [hneg_eq, map_neg, hCzero f_zero hf_zero, neg_zero, map_zero,
        LinearMap.zero_apply, Complex.zero_re, le_refl]
    have hf_neg0 : f_neg = 0 := hneg.eq_zero_of_re_nonneg hf_neg hre_neg
    exact ⟨hf_pos0, hf_neg0, by simpa [hf_pos0, hf_neg0] using hsum⟩
  have hcompl_pos : IsCompl M_pos (M_neg ⊔ M_zero) := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr (by rw [← sup_assoc, hspan])⟩
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨?_, fun h ↦ by subst h; exact ⟨M_pos.zero_mem, (M_neg ⊔ M_zero).zero_mem⟩⟩
    rintro ⟨hxpos, hxnz⟩
    rcases Submodule.mem_sup.mp hxnz with ⟨y, hy, z, hz, rfl⟩
    exact (hdirect (y + z) (-y) (-z) hxpos (M_neg.neg_mem hy) (M_zero.neg_mem hz) (by abel)).1
  have hcompl_neg : IsCompl M_neg (M_pos ⊔ M_zero) := by
    refine ⟨disjoint_iff.mpr ?_,
      codisjoint_iff.mpr (by rw [← sup_assoc, sup_comm M_neg M_pos, hspan])⟩
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨?_, fun h ↦ by subst h; exact ⟨M_neg.zero_mem, (M_pos ⊔ M_zero).zero_mem⟩⟩
    rintro ⟨hxneg, hxpz⟩
    rcases Submodule.mem_sup.mp hxpz with ⟨y, hy, z, hz, rfl⟩
    exact (hdirect (-y) (y + z) (-z) (M_pos.neg_mem hy) hxneg (M_zero.neg_mem hz) (by abel)).2.1
  have hcompl_zero : IsCompl M_zero (M_pos ⊔ M_neg) := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr (by rw [sup_comm, hspan])⟩
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨?_, fun h ↦ by subst h; exact ⟨M_zero.zero_mem, (M_pos ⊔ M_neg).zero_mem⟩⟩
    rintro ⟨hxzero, hxpn⟩
    rcases Submodule.mem_sup.mp hxpn with ⟨y, hy, z, hz, rfl⟩
    exact (hdirect (-y) (-z) (y + z) (M_pos.neg_mem hy) (M_neg.neg_mem hz) hxzero (by abel)).2.2
  have hM_zero : IsClosed (M_zero : Set H) := hzero ▸ C.isClosed_ker
  obtain ⟨Q_pos, hQp_idem, hQp_range, hQp_ker, hQp_add⟩ :=
    exists_closed_complement_proj K hM_pos hclosed_nz hcompl_pos
  obtain ⟨Q_neg, hQn_idem, hQn_range, hQn_ker, hQn_add⟩ :=
    exists_closed_complement_proj K hM_neg hclosed_pz hcompl_neg
  obtain ⟨Q_zero, hQz_idem, hQz_range, hQz_ker, hQz_add⟩ :=
    exists_closed_complement_proj K hM_zero hclosed_pn hcompl_zero
  have hQ_apply : ∀ (f f_pos f_neg f_zero : H),
      f_pos ∈ M_pos → f_neg ∈ M_neg → f_zero ∈ M_zero →
      f = f_pos + f_neg + f_zero →
      Q_pos f = f_pos ∧ Q_neg f = f_neg ∧ Q_zero f = f_zero := by
    intro f f_pos f_neg f_zero hf_pos hf_neg hf_zero rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [add_assoc]
      exact hQp_add f_pos (f_neg + f_zero) hf_pos (Submodule.add_mem_sup hf_neg hf_zero)
    · have h2 : f_pos + f_neg + f_zero = f_neg + (f_pos + f_zero) := by abel
      rw [h2]; exact hQn_add f_neg (f_pos + f_zero) hf_neg (Submodule.add_mem_sup hf_pos hf_zero)
    · have h3 : f_pos + f_neg + f_zero = f_zero + (f_pos + f_neg) := by abel
      rw [h3]; exact hQz_add f_zero (f_pos + f_neg) hf_zero (Submodule.add_mem_sup hf_pos hf_neg)
  let A := K.associatedHilbertSpace
  have hdim_proj_le : ∀ {M W : Submodule ℂ H} (hM : IsClosed (M : Set H))
      (Q : H →L[ℂ] H) (hQ_range : LinearMap.range Q.toLinearMap = M)
      (hQ_ker : LinearMap.ker Q.toLinearMap = W ⊔ M_zero)
      {N : Submodule ℂ H} (hN : IsClosed (N : Set H))
      (hinj : ∀ f ∈ N, f ∈ W ⊔ M_zero → f = 0),
      K.subspaceDim N hN ≤ K.subspaceDim M hM := by
    intro M W hM Q hQ_range hQ_ker N hN hinj
    rw [K.subspaceDim_eq_hilbertDim_map A N hN, K.subspaceDim_eq_hilbertDim_map A M hM]
    let N' : Submodule ℂ A.Carrier := N.map A.toCarrier.toLinearMap
    let M' : Submodule ℂ A.Carrier := M.map A.toCarrier.toLinearMap
    let _instN : CompleteSpace N' :=
      (A.toCarrier.toHomeomorph.isClosed_image.mpr hN).completeSpace_coe
    let _instM : CompleteSpace M' :=
      (A.toCarrier.toHomeomorph.isClosed_image.mpr hM).completeSpace_coe
    have hmap_mem : ∀ z ∈ N', A.toCarrier (Q (A.toCarrier.symm z)) ∈ M' := fun z _ ↦
      Submodule.mem_map_of_mem (hQ_range ▸ LinearMap.mem_range_self Q.toLinearMap _)
    let T : N' →L[ℂ] M' :=
      { toLinearMap :=
          { toFun := fun z ↦ ⟨A.toCarrier (Q (A.toCarrier.symm z.1)), hmap_mem z.1 z.2⟩
            map_add' := fun _ _ ↦ by ext; simp [map_add]
            map_smul' := fun _ _ ↦ by ext; simp [map_smul] }
        cont := Continuous.subtype_mk
          (A.toCarrier.continuous.comp
            (Q.continuous.comp (A.toCarrier.symm.continuous.comp continuous_subtype_val))) _ }
    refine T.hilbertDim_le_of_injective' fun z₁ z₂ hz ↦ ?_
    suffices hzero : z₁ - z₂ = 0 from sub_eq_zero.mp hzero
    set z := z₁ - z₂
    have hTz : Q (A.toCarrier.symm z.1) = 0 := by
      have h0 : A.toCarrier (Q (A.toCarrier.symm z.1)) = 0 :=
        congrArg Subtype.val (by rw [map_sub, hz, sub_self] : T z = 0)
      exact A.toCarrier.map_eq_zero_iff.mp h0
    set f := A.toCarrier.symm z.1
    have hfN : f ∈ N := by
      rcases Submodule.mem_map.mp z.2 with ⟨g, hg, hgz⟩
      simp only [LinearEquiv.coe_coe] at hgz
      have hfg : f = g := by
        dsimp only [f]
        rw [← hgz]
        exact A.toCarrier.symm_apply_apply g
      rwa [hfg]
    have hfW : f ∈ W ⊔ M_zero := by
      rw [← hQ_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; exact hTz
    exact Subtype.ext (A.toCarrier.symm.map_eq_zero_iff.mp (hinj f hfN hfW))
  have hdim_pos : K.subspaceDim M_pos hM_pos = posHermitianIndex K C := by
    refine le_antisymm (subspaceDim_le_posHermitianIndex hM_pos hpos) ?_
    refine posHermitianIndex_le_of_forall fun N hN hNpos ↦ ?_
    refine hdim_proj_le hM_pos Q_pos hQp_range hQp_ker hN fun f hfN hfnz ↦ ?_
    rcases Submodule.mem_sup.mp hfnz with ⟨f_neg, hf_neg, f_zero, hf_zero, rfl⟩
    refine hNpos.eq_zero_of_re_nonpos hfN ?_
    rw [hinner_add_zero hortho_nz hf_neg hf_zero]
    exact hneg.re_nonpos hf_neg
  have hdim_neg : K.subspaceDim M_neg hM_neg = negHermitianIndex K C := by
    refine le_antisymm (subspaceDim_le_negHermitianIndex hM_neg hneg) ?_
    refine negHermitianIndex_le_of_forall fun N hN hNneg ↦ ?_
    refine hdim_proj_le hM_neg Q_neg hQn_range hQn_ker hN fun f hfN hfpz ↦ ?_
    rcases Submodule.mem_sup.mp hfpz with ⟨f_pos, hf_pos, f_zero, hf_zero, rfl⟩
    refine hNneg.eq_zero_of_re_nonneg hfN ?_
    rw [hinner_add_zero hortho_pz hf_pos hf_zero]
    exact hpos.re_nonneg hf_pos
  exact ⟨hdirect,
    ⟨Q_pos, Q_neg, Q_zero, hQp_idem, hQp_range, hQp_ker, hQn_idem, hQn_range, hQn_ker,
      hQz_idem, hQz_range, hQz_ker, hQ_apply⟩,
    hdim_pos, hdim_neg⟩

end Decompositions

end Papers.arxiv_2601_22366
