module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haripada Sau, "On de Branges--Rovnyak
   Kernels Admitting a Complete Pick Factor", arXiv:2606.09680,
   https://arxiv.org/abs/2606.09680. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_09680/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Ring.Units

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Lurking Isometry Extensions, Block Operators, and Operator Resolvents

This module develops the contractive and unitary lurking isometry arguments on Hilbert spaces,
2-by-2 block operator decompositions on `WithLp 2` direct sums, diagonal block operators, and
Neumann-series resolvent identities for `Ring.inverse (1 - T)`.

## Main declarations

- `exists_isometryEquiv_closure_span`: isometric equivalence between the closed linear spans of
  two Hilbert-space maps with identical Gram kernels.
- `exists_contractive_lurking_isometry`: contractive operator extension `V : H₁ →L[ℂ] H₂`
  (`‖V‖ ≤ 1`) mapping `u x ↦ v x` whenever `⟪u y, u x⟫_ℂ = ⟪v y, v x⟫_ℂ`.
- `exists_unitary_lurking_isometry`: unitary dilation
  `W : WithLp 2 (H₁ × E) ≃ₗᵢ[ℂ] WithLp 2 (H₂ × E)` via the Eilenberg swindle mapping
  `(u x, 0) ↦ (v x, 0)`.
- `blockOp`, `block11`, `block12`, `block21`, `block22`, `scalarBlockOp`, `diagOp`: `2 × 2` block
  operator calculus on `WithLp 2` direct sums.
- `isUnit_one_sub_of_norm_lt_one`, `eq_inverse_one_sub_iff`: invertibility and fixed-point
  resolvent characterization for `Ring.inverse (1 - T)` when `‖T‖ < 1`.

## Source correspondence

In `deBR.tex` (`arXiv:2606.09680v1`):

- Section 2 (`\label{Mspace}`, block matrix `V` and
  resolvent `(I - φ(x) D)⁻¹`): `exists_contractive_lurking_isometry`, `blockOp`,
  `eq_inverse_one_sub_iff`.
- Section 3.1 (`\label{Mspace'}`, unitary dilation on
  `ℂ ⊕ (V ⊕ U)`): `exists_unitary_lurking_isometry`, `diagOp`,
  `scalarBlockOp`.
- Section 3.2 (block operator `[[A, B], [C, D]]` and Example 3.5 lurking isometry): `blockOp`,
  `exists_contractive_lurking_isometry`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2606_09680

universe u

/-! ### Lurking isometry extensions -/

section LurkingIsometry

private noncomputable def finsuppCombo {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : X → H) : (X →₀ ℂ) →ₗ[ℂ] H :=
  Finsupp.lsum ℂ fun x ↦ LinearMap.toSpanSingleton ℂ H (u x)

private lemma finsuppCombo_single_one {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : X → H) (x : X) : finsuppCombo u (Finsupp.single x 1) = u x := by
  simp [finsuppCombo]

private lemma inner_finsuppCombo_eq {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {u : X → H₁} {v : X → H₂} (h : ∀ x y : X, ⟪u y, u x⟫_ℂ = ⟪v y, v x⟫_ℂ)
    (c d : X →₀ ℂ) :
    ⟪finsuppCombo u c, finsuppCombo u d⟫_ℂ = ⟪finsuppCombo v c, finsuppCombo v d⟫_ℂ := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ => simp [map_add, inner_add_left, ih₁, ih₂]
  | single y b =>
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add d₁ d₂ ihd₁ ihd₂ => simp [map_add, inner_add_right, ihd₁, ihd₂]
    | single x a =>
      have hu : ∀ z (r : ℂ), finsuppCombo u (Finsupp.single z r) = r • u z := fun z r ↦ by
        simp [finsuppCombo]
      have hv : ∀ z (r : ℂ), finsuppCombo v (Finsupp.single z r) = r • v z := fun z r ↦ by
        simp [finsuppCombo]
      rw [hu, hu, hv, hv, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        h x y]

private lemma norm_finsuppCombo_eq {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {u : X → H₁} {v : X → H₂} (h : ∀ x y : X, ⟪u y, u x⟫_ℂ = ⟪v y, v x⟫_ℂ)
    (c : X →₀ ℂ) :
    ‖finsuppCombo u c‖ = ‖finsuppCombo v c‖ := by
  have hin := congr_arg Complex.re (inner_finsuppCombo_eq h c c)
  have h1 : (⟪finsuppCombo u c, finsuppCombo u c⟫_ℂ).re = ‖finsuppCombo u c‖ ^ 2 := by
    have h' : ⟪finsuppCombo u c, finsuppCombo u c⟫_ℂ = ((‖finsuppCombo u c‖ ^ 2 : ℝ) : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [h', Complex.ofReal_re]
  have h2 : (⟪finsuppCombo v c, finsuppCombo v c⟫_ℂ).re = ‖finsuppCombo v c‖ ^ 2 := by
    have h' : ⟪finsuppCombo v c, finsuppCombo v c⟫_ℂ = ((‖finsuppCombo v c‖ ^ 2 : ℝ) : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [h', Complex.ofReal_re]
  rw [h1, h2] at hin
  nlinarith [norm_nonneg (finsuppCombo u c), norm_nonneg (finsuppCombo v c)]

private lemma ker_finsuppCombo_le {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {u : X → H₁} {v : X → H₂} (h : ∀ x y : X, ⟪u y, u x⟫_ℂ = ⟪v y, v x⟫_ℂ) :
    LinearMap.ker (finsuppCombo u) ≤ LinearMap.ker (finsuppCombo v) := by
  intro c hc
  rw [LinearMap.mem_ker] at hc ⊢
  have hnorm := norm_finsuppCombo_eq h c
  rw [hc, norm_zero] at hnorm
  exact norm_eq_zero.mp hnorm.symm

private noncomputable def spanIsometryRaw {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {u : X → H₁} {v : X → H₂} (h : ∀ x y : X, ⟪u y, u x⟫_ℂ = ⟪v y, v x⟫_ℂ) :
    ↥(LinearMap.range (finsuppCombo u)) →ₗᵢ[ℂ] H₂ where
  toLinearMap :=
    (LinearMap.ker (finsuppCombo u)).liftQ (finsuppCombo v) (ker_finsuppCombo_le h) ∘ₗ
      (finsuppCombo u).quotKerEquivRange.symm
  norm_map' := by
    rintro ⟨_, ⟨c, rfl⟩⟩
    have heQ : (finsuppCombo u).quotKerEquivRange (Submodule.Quotient.mk c) =
        ⟨finsuppCombo u c, ⟨c, rfl⟩⟩ := rfl
    change ‖(LinearMap.ker (finsuppCombo u)).liftQ (finsuppCombo v) (ker_finsuppCombo_le h)
      ((finsuppCombo u).quotKerEquivRange.symm ⟨finsuppCombo u c, ⟨c, rfl⟩⟩)‖ = _
    rw [← heQ, LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
    exact (norm_finsuppCombo_eq h c).symm

private lemma spanIsometryRaw_apply {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {u : X → H₁} {v : X → H₂} (h : ∀ x y : X, ⟪u y, u x⟫_ℂ = ⟪v y, v x⟫_ℂ) (c : X →₀ ℂ) :
    spanIsometryRaw h ⟨finsuppCombo u c, ⟨c, rfl⟩⟩ = finsuppCombo v c := by
  let x₀ : ↥(LinearMap.range (finsuppCombo u)) := ⟨finsuppCombo u c, ⟨c, rfl⟩⟩
  have heQ : (finsuppCombo u).quotKerEquivRange (Submodule.Quotient.mk c) = x₀ := rfl
  change ((LinearMap.ker (finsuppCombo u)).liftQ (finsuppCombo v) (ker_finsuppCombo_le h)
    ((finsuppCombo u).quotKerEquivRange.symm x₀)) = finsuppCombo v c
  rw [← heQ, LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]

private noncomputable def spanInclusionIsometry (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M₀ : Submodule ℂ H) :
    ↥M₀ →ₗᵢ[ℂ] ↥M₀.topologicalClosure where
  toLinearMap := Submodule.inclusion M₀.le_topologicalClosure
  norm_map' _ := rfl

private lemma denseRange_spanInclusionIsometry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M₀ : Submodule ℂ H) :
    DenseRange ((spanInclusionIsometry H M₀).toContinuousLinearMap) := by
  rw [Metric.denseRange_iff]
  rintro ⟨y, hy⟩ ε hε
  have hy' : y ∈ closure (M₀ : Set H) := by rwa [← M₀.topologicalClosure_coe]
  rw [Metric.mem_closure_iff] at hy'
  obtain ⟨z, hz, hdist⟩ := hy' ε hε
  exact ⟨⟨z, hz⟩, hdist⟩

private noncomputable def spanIsometryTo {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {u : X → H₁} {v : X → H₂} (h : ∀ x y : X, ⟪u y, u x⟫_ℂ = ⟪v y, v x⟫_ℂ) :
    ↥(LinearMap.range (finsuppCombo u)).topologicalClosure →ₗᵢ[ℂ] H₂ := by
  let M₀ : Submodule ℂ H₁ := LinearMap.range (finsuppCombo u)
  let ι := spanInclusionIsometry H₁ M₀
  have hdense := denseRange_spanInclusionIsometry M₀
  have hunif : IsUniformInducing ι.toContinuousLinearMap := ι.isometry.isUniformInducing
  let extCLM := (spanIsometryRaw h).toContinuousLinearMap.extend ι.toContinuousLinearMap
  have hnorm_ext : ∀ m : ↥M₀.topologicalClosure, ‖extCLM m‖ = ‖m‖ := by
    refine fun m ↦ hdense.induction_on m ?_ ?_
    · exact isClosed_eq (continuous_norm.comp extCLM.continuous) continuous_norm
    · intro x
      change ‖(spanIsometryRaw h).toContinuousLinearMap.extend ι.toContinuousLinearMap
        (ι.toContinuousLinearMap x)‖ = ‖ι.toContinuousLinearMap x‖
      rw [ContinuousLinearMap.extend_eq _ hdense hunif]
      simp [LinearIsometry.coe_toContinuousLinearMap]
  exact
    { toLinearMap := extCLM.toLinearMap
      norm_map' := hnorm_ext }

private lemma spanIsometryTo_apply {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {u : X → H₁} {v : X → H₂} (h : ∀ x y : X, ⟪u y, u x⟫_ℂ = ⟪v y, v x⟫_ℂ) (x : X) :
    spanIsometryTo h
        ⟨u x, Submodule.le_topologicalClosure _ ⟨Finsupp.single x 1, finsuppCombo_single_one u x⟩⟩ =
      v x := by
  let M₀ : Submodule ℂ H₁ := LinearMap.range (finsuppCombo u)
  let ι := spanInclusionIsometry H₁ M₀
  have hdense := denseRange_spanInclusionIsometry M₀
  have hunif : IsUniformInducing ι.toContinuousLinearMap := ι.isometry.isUniformInducing
  let x₀ : ↥M₀ := ⟨finsuppCombo u (Finsupp.single x 1), ⟨Finsupp.single x 1, rfl⟩⟩
  have hx : (⟨u x, Submodule.le_topologicalClosure _
      ⟨Finsupp.single x 1, finsuppCombo_single_one u x⟩⟩ : ↥M₀.topologicalClosure) =
      ι.toContinuousLinearMap x₀ := by
    ext
    exact (finsuppCombo_single_one u x).symm
  change ((spanIsometryRaw h).toContinuousLinearMap.extend ι.toContinuousLinearMap) _ = v x
  rw [hx, ContinuousLinearMap.extend_eq _ hdense hunif]
  change spanIsometryRaw h x₀ = v x
  rw [spanIsometryRaw_apply h (Finsupp.single x 1), finsuppCombo_single_one]

private lemma range_finsuppCombo_eq_span {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u : X → H) :
    LinearMap.range (finsuppCombo u) = Submodule.span ℂ (Set.range u) := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c₁ c₂ ih₁ ih₂ =>
      rw [map_add]
      exact Submodule.add_mem _ ih₁ ih₂
    | single x a =>
      have hsa : finsuppCombo u (Finsupp.single x a) = a • u x := by simp [finsuppCombo]
      rw [hsa]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨x, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨Finsupp.single x 1, finsuppCombo_single_one u x⟩

/-- **Lurking isometry on closed spans**: if `u : X → H₁` and `v : X → H₂` have identical Gram
kernels `⟪u y, u x⟫_ℂ = ⟪v y, v x⟫_ℂ`, there is a unitary equivalence `T₀` from the closed span of
`range u` onto the closed span of `range v` sending `u x ↦ v x` for every `x : X`. -/
theorem exists_isometryEquiv_closure_span {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {u : X → H₁} {v : X → H₂} (h : ∀ x y : X, ⟪u y, u x⟫_ℂ = ⟪v y, v x⟫_ℂ) :
    ∃ T₀ : ↥(Submodule.span ℂ (Set.range u)).topologicalClosure ≃ₗᵢ[ℂ]
        ↥(Submodule.span ℂ (Set.range v)).topologicalClosure,
      ∀ x : X,
        T₀ ⟨u x, (Submodule.span ℂ (Set.range u)).le_topologicalClosure
            (Submodule.subset_span ⟨x, rfl⟩)⟩ =
          ⟨v x, (Submodule.span ℂ (Set.range v)).le_topologicalClosure
            (Submodule.subset_span ⟨x, rfl⟩)⟩ := by
  let M₀ := LinearMap.range (finsuppCombo u)
  let N₀ := LinearMap.range (finsuppCombo v)
  let M := M₀.topologicalClosure
  let N := N₀.topologicalClosure
  have hsymm : ∀ x y : X, ⟪v y, v x⟫_ℂ = ⟪u y, u x⟫_ℂ := fun x y ↦ (h x y).symm
  let J_uv : ↥M →ₗᵢ[ℂ] H₂ := spanIsometryTo h
  let J_vu : ↥N →ₗᵢ[ℂ] H₁ := spanIsometryTo hsymm
  have hmem_N : ∀ m : ↥M, J_uv m ∈ N := by
    have hsub : ∀ c : X →₀ ℂ,
        J_uv ⟨finsuppCombo u c, M₀.le_topologicalClosure ⟨c, rfl⟩⟩ ∈ N := by
      intro c
      induction c using Finsupp.induction_linear with
      | zero =>
        have h0 : (⟨finsuppCombo u 0, M₀.le_topologicalClosure ⟨0, rfl⟩⟩ : ↥M) = 0 := by
          ext; simp
        rw [h0, map_zero]
        exact N.zero_mem
      | add c₁ c₂ ih₁ ih₂ =>
        have hadd : (⟨finsuppCombo u (c₁ + c₂), M₀.le_topologicalClosure ⟨c₁ + c₂, rfl⟩⟩ : ↥M) =
            ⟨finsuppCombo u c₁, M₀.le_topologicalClosure ⟨c₁, rfl⟩⟩ +
              ⟨finsuppCombo u c₂, M₀.le_topologicalClosure ⟨c₂, rfl⟩⟩ := by
          ext; simp [map_add]
        rw [hadd, map_add]
        exact N.add_mem ih₁ ih₂
      | single x a =>
        have hsmul : (⟨finsuppCombo u (Finsupp.single x a),
            M₀.le_topologicalClosure ⟨Finsupp.single x a, rfl⟩⟩ : ↥M) =
            a • ⟨u x, M₀.le_topologicalClosure
              ⟨Finsupp.single x 1, finsuppCombo_single_one u x⟩⟩ := by
          ext; simp [finsuppCombo]
        rw [hsmul, map_smul, spanIsometryTo_apply h x]
        exact N.smul_mem a
          (N₀.le_topologicalClosure ⟨Finsupp.single x 1, finsuppCombo_single_one v x⟩)
    rintro ⟨m, hm⟩
    have hm' : m ∈ closure (M₀ : Set H₁) := by rwa [← M₀.topologicalClosure_coe]
    rw [Metric.mem_closure_iff] at hm'
    refine (Metric.mem_of_closed' N₀.isClosed_topologicalClosure).mpr fun ε hε ↦ ?_
    obtain ⟨z, ⟨c, rfl⟩, hdist⟩ := hm' ε hε
    refine ⟨J_uv ⟨finsuppCombo u c, M₀.le_topologicalClosure ⟨c, rfl⟩⟩, hsub c, ?_⟩
    rw [J_uv.isometry.dist_eq]
    exact hdist
  have hmem_M : ∀ n : ↥N, J_vu n ∈ M := by
    have hsub : ∀ c : X →₀ ℂ,
        J_vu ⟨finsuppCombo v c, N₀.le_topologicalClosure ⟨c, rfl⟩⟩ ∈ M := by
      intro c
      induction c using Finsupp.induction_linear with
      | zero =>
        have h0 : (⟨finsuppCombo v 0, N₀.le_topologicalClosure ⟨0, rfl⟩⟩ : ↥N) = 0 := by
          ext; simp
        rw [h0, map_zero]
        exact M.zero_mem
      | add c₁ c₂ ih₁ ih₂ =>
        have hadd : (⟨finsuppCombo v (c₁ + c₂), N₀.le_topologicalClosure ⟨c₁ + c₂, rfl⟩⟩ : ↥N) =
            ⟨finsuppCombo v c₁, N₀.le_topologicalClosure ⟨c₁, rfl⟩⟩ +
              ⟨finsuppCombo v c₂, N₀.le_topologicalClosure ⟨c₂, rfl⟩⟩ := by
          ext; simp [map_add]
        rw [hadd, map_add]
        exact M.add_mem ih₁ ih₂
      | single x a =>
        have hsmul : (⟨finsuppCombo v (Finsupp.single x a),
            N₀.le_topologicalClosure ⟨Finsupp.single x a, rfl⟩⟩ : ↥N) =
            a • ⟨v x, N₀.le_topologicalClosure
              ⟨Finsupp.single x 1, finsuppCombo_single_one v x⟩⟩ := by
          ext; simp [finsuppCombo]
        rw [hsmul, map_smul, spanIsometryTo_apply hsymm x]
        exact M.smul_mem a
          (M₀.le_topologicalClosure ⟨Finsupp.single x 1, finsuppCombo_single_one u x⟩)
    rintro ⟨n, hn⟩
    have hn' : n ∈ closure (N₀ : Set H₂) := by rwa [← N₀.topologicalClosure_coe]
    rw [Metric.mem_closure_iff] at hn'
    refine (Metric.mem_of_closed' M₀.isClosed_topologicalClosure).mpr fun ε hε ↦ ?_
    obtain ⟨z, ⟨c, rfl⟩, hdist⟩ := hn' ε hε
    refine ⟨J_vu ⟨finsuppCombo v c, N₀.le_topologicalClosure ⟨c, rfl⟩⟩, hsub c, ?_⟩
    rw [J_vu.isometry.dist_eq]
    exact hdist
  let F : ↥M →ₗ[ℂ] ↥N := J_uv.toLinearMap.codRestrict N hmem_N
  let G : ↥N →ₗ[ℂ] ↥M := J_vu.toLinearMap.codRestrict M hmem_M
  have hGF : ∀ m : ↥M, G (F m) = m := by
    have hcont_F : Continuous F := J_uv.continuous.subtype_mk hmem_N
    have hcont_G : Continuous G := J_vu.continuous.subtype_mk hmem_M
    have hgen : ∀ c : X →₀ ℂ,
        G (F ⟨finsuppCombo u c, M₀.le_topologicalClosure ⟨c, rfl⟩⟩) =
          ⟨finsuppCombo u c, M₀.le_topologicalClosure ⟨c, rfl⟩⟩ := by
      intro c
      induction c using Finsupp.induction_linear with
      | zero =>
        have h0 : (⟨finsuppCombo u 0, M₀.le_topologicalClosure ⟨0, rfl⟩⟩ : ↥M) = 0 := by
          ext; simp
        rw [h0, map_zero, map_zero]
      | add c₁ c₂ ih₁ ih₂ =>
        have hadd : (⟨finsuppCombo u (c₁ + c₂), M₀.le_topologicalClosure ⟨c₁ + c₂, rfl⟩⟩ : ↥M) =
            ⟨finsuppCombo u c₁, M₀.le_topologicalClosure ⟨c₁, rfl⟩⟩ +
              ⟨finsuppCombo u c₂, M₀.le_topologicalClosure ⟨c₂, rfl⟩⟩ := by
          ext; simp [map_add]
        rw [hadd, map_add, map_add, ih₁, ih₂]
      | single x a =>
        have hsmul : (⟨finsuppCombo u (Finsupp.single x a),
            M₀.le_topologicalClosure ⟨Finsupp.single x a, rfl⟩⟩ : ↥M) =
            a • ⟨u x, M₀.le_topologicalClosure
              ⟨Finsupp.single x 1, finsuppCombo_single_one u x⟩⟩ := by
          ext; simp [finsuppCombo]
        rw [hsmul, map_smul, map_smul]
        congr 1
        ext
        have hFu : F ⟨u x, M₀.le_topologicalClosure
            ⟨Finsupp.single x 1, finsuppCombo_single_one u x⟩⟩ =
            ⟨v x, N₀.le_topologicalClosure ⟨Finsupp.single x 1, finsuppCombo_single_one v x⟩⟩ := by
          ext
          exact spanIsometryTo_apply h x
        rw [hFu]
        exact spanIsometryTo_apply hsymm x
    rintro m
    refine (denseRange_spanInclusionIsometry M₀).induction_on m ?_ ?_
    · exact isClosed_eq (hcont_G.comp hcont_F) continuous_id
    · rintro ⟨_, ⟨c, rfl⟩⟩
      exact hgen c
  have hFG : ∀ n : ↥N, F (G n) = n := by
    have hcont_F : Continuous F := J_uv.continuous.subtype_mk hmem_N
    have hcont_G : Continuous G := J_vu.continuous.subtype_mk hmem_M
    have hgen : ∀ c : X →₀ ℂ,
        F (G ⟨finsuppCombo v c, N₀.le_topologicalClosure ⟨c, rfl⟩⟩) =
          ⟨finsuppCombo v c, N₀.le_topologicalClosure ⟨c, rfl⟩⟩ := by
      intro c
      induction c using Finsupp.induction_linear with
      | zero =>
        have h0 : (⟨finsuppCombo v 0, N₀.le_topologicalClosure ⟨0, rfl⟩⟩ : ↥N) = 0 := by
          ext; simp
        rw [h0, map_zero, map_zero]
      | add c₁ c₂ ih₁ ih₂ =>
        have hadd : (⟨finsuppCombo v (c₁ + c₂), N₀.le_topologicalClosure ⟨c₁ + c₂, rfl⟩⟩ : ↥N) =
            ⟨finsuppCombo v c₁, N₀.le_topologicalClosure ⟨c₁, rfl⟩⟩ +
              ⟨finsuppCombo v c₂, N₀.le_topologicalClosure ⟨c₂, rfl⟩⟩ := by
          ext; simp [map_add]
        rw [hadd, map_add, map_add, ih₁, ih₂]
      | single x a =>
        have hsmul : (⟨finsuppCombo v (Finsupp.single x a),
            N₀.le_topologicalClosure ⟨Finsupp.single x a, rfl⟩⟩ : ↥N) =
            a • ⟨v x, N₀.le_topologicalClosure
              ⟨Finsupp.single x 1, finsuppCombo_single_one v x⟩⟩ := by
          ext; simp [finsuppCombo]
        rw [hsmul, map_smul, map_smul]
        congr 1
        ext
        have hGv : G ⟨v x, N₀.le_topologicalClosure
            ⟨Finsupp.single x 1, finsuppCombo_single_one v x⟩⟩ =
            ⟨u x, M₀.le_topologicalClosure ⟨Finsupp.single x 1, finsuppCombo_single_one u x⟩⟩ := by
          ext
          exact spanIsometryTo_apply hsymm x
        rw [hGv]
        exact spanIsometryTo_apply h x
    rintro n
    refine (denseRange_spanInclusionIsometry N₀).induction_on n ?_ ?_
    · exact isClosed_eq (hcont_F.comp hcont_G) continuous_id
    · rintro ⟨_, ⟨c, rfl⟩⟩
      exact hgen c
  let T₀' : ↥M ≃ₗᵢ[ℂ] ↥N :=
    { toLinearEquiv := LinearEquiv.ofLinearMap F G (LinearMap.ext hFG) (LinearMap.ext hGF)
      norm_map' := fun m ↦ J_uv.norm_map m }
  have hM_eq : M = (Submodule.span ℂ (Set.range u)).topologicalClosure := by
    dsimp [M, M₀]
    rw [range_finsuppCombo_eq_span]
  have hN_eq : N = (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    dsimp [N, N₀]
    rw [range_finsuppCombo_eq_span]
  let eM : ↥(Submodule.span ℂ (Set.range u)).topologicalClosure ≃ₗᵢ[ℂ] ↥M :=
    LinearIsometryEquiv.ofEq _ _ hM_eq.symm
  let eN : ↥N ≃ₗᵢ[ℂ] ↥(Submodule.span ℂ (Set.range v)).topologicalClosure :=
    LinearIsometryEquiv.ofEq _ _ hN_eq
  refine ⟨eM.trans (T₀'.trans eN), fun x ↦ ?_⟩
  ext
  change J_uv ⟨u x, M₀.le_topologicalClosure
    ⟨Finsupp.single x 1, finsuppCombo_single_one u x⟩⟩ = v x
  exact spanIsometryTo_apply h x

/-- **Contractive lurking isometry**: if `u : X → H₁` and `v : X → H₂` satisfy
`⟪u y, u x⟫_ℂ = ⟪v y, v x⟫_ℂ` for all `x, y : X`, there exists a continuous linear contraction
`V : H₁ →L[ℂ] H₂` (`‖V‖ ≤ 1`) such that `V (u x) = v x` for every `x : X`. -/
theorem exists_contractive_lurking_isometry {X H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {u : X → H₁} {v : X → H₂} (h : ∀ x y : X, ⟪u y, u x⟫_ℂ = ⟪v y, v x⟫_ℂ) :
    ∃ V : H₁ →L[ℂ] H₂, ‖V‖ ≤ 1 ∧ ∀ x : X, V (u x) = v x := by
  let M : Submodule ℂ H₁ := (Submodule.span ℂ (Set.range u)).topologicalClosure
  let N : Submodule ℂ H₂ := (Submodule.span ℂ (Set.range v)).topologicalClosure
  have : CompleteSpace ↥M :=
    (Submodule.span ℂ (Set.range u)).isClosed_topologicalClosure.completeSpace_coe
  have : M.HasOrthogonalProjection := inferInstance
  obtain ⟨T₀, hT₀⟩ := exists_isometryEquiv_closure_span h
  let V : H₁ →L[ℂ] H₂ :=
    N.subtypeL ∘L T₀.toLinearIsometry.toContinuousLinearMap ∘L M.orthogonalProjectionOnto
  refine ⟨V, ContinuousLinearMap.opNorm_le_bound V zero_le_one fun z ↦ ?_, fun x ↦ ?_⟩
  · have hVz : ‖V z‖ = ‖T₀ (M.orthogonalProjectionOnto z)‖ := rfl
    rw [hVz, T₀.norm_map, one_mul]
    have hdec := M.orthogonalDecomposition.norm_map z
    have hsq : ‖M.orthogonalDecomposition z‖ ^ 2 =
        ‖M.orthogonalProjectionOnto z‖ ^ 2 + ‖Mᗮ.orthogonalProjectionOnto z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, Submodule.fst_orthogonalDecomposition_apply,
        Submodule.snd_orthogonalDecomposition_apply]
    nlinarith [norm_nonneg (M.orthogonalProjectionOnto z), norm_nonneg z,
      sq_nonneg ‖Mᗮ.orthogonalProjectionOnto z‖]
  · have hux : u x ∈ M :=
      (Submodule.span ℂ (Set.range u)).le_topologicalClosure (Submodule.subset_span ⟨x, rfl⟩)
    have hVx : V (u x) = ↑(T₀ (M.orthogonalProjectionOnto (u x))) := rfl
    rw [hVx]
    have hproj : M.orthogonalProjectionOnto (u x) = ⟨u x, hux⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u x, hux⟩
    rw [hproj, hT₀ x]

private def consStream {T : Type*} (t₀ : T) (s : ℕ → T) : ℕ → T
  | 0 => t₀
  | k + 1 => s k

private noncomputable def eilenbergShift {A B : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] :
    WithLp 2 (A × lp (fun _ : ℕ ↦ WithLp 2 (A × B)) 2) ≃ₗᵢ[ℂ]
      WithLp 2 (B × lp (fun _ : ℕ ↦ WithLp 2 (A × B)) 2) := by
  let E : Type _ := lp (fun _ : ℕ ↦ WithLp 2 (A × B)) 2
  have hmem_fwd : ∀ (a₀ : A) (f : E),
      Memℓp (fun n : ℕ ↦ WithLp.toLp 2 (consStream a₀ (fun k ↦ (f k).fst) n, (f (n + 1)).snd))
        2 := by
    intro a₀ f
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hf : Summable fun n : ℕ ↦ ‖f n‖ ^ 2 := by
      simpa using f.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hfst : Summable fun k : ℕ ↦ ‖(f k).fst‖ ^ 2 :=
      hf.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        linarith [sq_nonneg ‖(f k).snd‖]
    have hsnd : Summable fun n : ℕ ↦ ‖(f (n + 1)).snd‖ ^ 2 := by
      have hsnd0 : Summable fun n : ℕ ↦ ‖(f n).snd‖ ^ 2 :=
        hf.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          linarith [sq_nonneg ‖(f k).fst‖]
      exact (summable_nat_add_iff 1).mpr hsnd0
    have hshift : Summable fun n : ℕ ↦ ‖consStream a₀ (fun k ↦ (f k).fst) n‖ ^ 2 := by
      rw [← summable_nat_add_iff 1]
      exact hfst
    simpa [WithLp.prod_norm_sq_eq_of_L2] using hshift.add hsnd
  have hmem_bwd : ∀ (b₀ : B) (g : E),
      Memℓp (fun n : ℕ ↦ WithLp.toLp 2 ((g (n + 1)).fst, consStream b₀ (fun k ↦ (g k).snd) n))
        2 := by
    intro b₀ g
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hg : Summable fun n : ℕ ↦ ‖g n‖ ^ 2 := by
      simpa using g.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hfst0 : Summable fun n : ℕ ↦ ‖(g n).fst‖ ^ 2 :=
      hg.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        linarith [sq_nonneg ‖(g k).snd‖]
    have hsnd0 : Summable fun n : ℕ ↦ ‖(g n).snd‖ ^ 2 :=
      hg.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        linarith [sq_nonneg ‖(g k).fst‖]
    have hfst : Summable fun n : ℕ ↦ ‖(g (n + 1)).fst‖ ^ 2 := (summable_nat_add_iff 1).mpr hfst0
    have hsnd : Summable fun n : ℕ ↦ ‖consStream b₀ (fun k ↦ (g k).snd) n‖ ^ 2 := by
      rw [← summable_nat_add_iff 1]
      exact hsnd0
    simpa [WithLp.prod_norm_sq_eq_of_L2] using hfst.add hsnd
  let fwd : WithLp 2 (A × E) →ₗ[ℂ] WithLp 2 (B × E) :=
    { toFun := fun p ↦ WithLp.toLp 2 ((p.snd 0).snd,
        ⟨fun n ↦ WithLp.toLp 2 (consStream p.fst (fun k ↦ (p.snd k).fst) n,
          (p.snd (n + 1)).snd), hmem_fwd p.fst p.snd⟩)
      map_add' := fun p q ↦
        (WithLp.equiv 2 _).injective
          (Prod.ext rfl (Subtype.ext (funext fun n ↦ by cases n <;> rfl)))
      map_smul' := fun c p ↦
        (WithLp.equiv 2 _).injective
          (Prod.ext rfl (Subtype.ext (funext fun n ↦ by cases n <;> rfl))) }
  let bwd : WithLp 2 (B × E) →ₗ[ℂ] WithLp 2 (A × E) :=
    { toFun := fun q ↦ WithLp.toLp 2 ((q.snd 0).fst,
        ⟨fun n ↦ WithLp.toLp 2 ((q.snd (n + 1)).fst,
          consStream q.fst (fun k ↦ (q.snd k).snd) n), hmem_bwd q.fst q.snd⟩)
      map_add' := fun p q ↦
        (WithLp.equiv 2 _).injective
          (Prod.ext rfl (Subtype.ext (funext fun n ↦ by cases n <;> rfl)))
      map_smul' := fun c p ↦
        (WithLp.equiv 2 _).injective
          (Prod.ext rfl (Subtype.ext (funext fun n ↦ by cases n <;> rfl))) }
  refine
    { toLinearEquiv := LinearEquiv.ofLinearMap fwd bwd
        (LinearMap.ext fun q ↦
          (WithLp.equiv 2 _).injective
            (Prod.ext rfl (Subtype.ext (funext fun n ↦ by cases n <;> rfl))))
        (LinearMap.ext fun p ↦
          (WithLp.equiv 2 _).injective
            (Prod.ext rfl (Subtype.ext (funext fun n ↦ by cases n <;> rfl))))
      norm_map' := fun p ↦ ?_ }
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  have hnorm_lp : ∀ g : E, ‖g‖ ^ 2 = ∑' n : ℕ, ‖g n‖ ^ 2 := fun g ↦ by
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) g
  change ‖(p.snd 0).snd‖ ^ 2 + ‖(fwd p).snd‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2
  rw [hnorm_lp, hnorm_lp]
  have hf : Summable fun n : ℕ ↦ ‖p.snd n‖ ^ 2 := by
    simpa using p.snd.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hfst : Summable fun k : ℕ ↦ ‖(p.snd k).fst‖ ^ 2 :=
    hf.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      linarith [sq_nonneg ‖(p.snd k).snd‖]
  have hsnd : Summable fun k : ℕ ↦ ‖(p.snd k).snd‖ ^ 2 :=
    hf.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      linarith [sq_nonneg ‖(p.snd k).fst‖]
  have hsnd_shift : Summable fun n : ℕ ↦ ‖(p.snd (n + 1)).snd‖ ^ 2 :=
    (summable_nat_add_iff 1).mpr hsnd
  let aSeq : ℕ → ℝ := fun n ↦ ‖consStream p.fst (fun k ↦ (p.snd k).fst) n‖ ^ 2
  have haSeq : Summable aSeq := by
    rw [← summable_nat_add_iff 1]
    exact hfst
  have hlhs : (∑' n : ℕ, ‖(fwd p).snd n‖ ^ 2) =
      (∑' n : ℕ, aSeq n) + ∑' n : ℕ, ‖(p.snd (n + 1)).snd‖ ^ 2 := by
    have hterm : (fun n : ℕ ↦ ‖(fwd p).snd n‖ ^ 2) =
        fun n : ℕ ↦ aSeq n + ‖(p.snd (n + 1)).snd‖ ^ 2 := by
      ext n
      exact WithLp.prod_norm_sq_eq_of_L2 _
    rw [hterm, haSeq.tsum_add hsnd_shift]
  have hrhs : (∑' n : ℕ, ‖p.snd n‖ ^ 2) =
      (∑' k : ℕ, ‖(p.snd k).fst‖ ^ 2) + ∑' k : ℕ, ‖(p.snd k).snd‖ ^ 2 := by
    have hterm : (fun k : ℕ ↦ ‖p.snd k‖ ^ 2) =
        fun k : ℕ ↦ ‖(p.snd k).fst‖ ^ 2 + ‖(p.snd k).snd‖ ^ 2 := by
      ext k
      exact WithLp.prod_norm_sq_eq_of_L2 _
    rw [hterm, hfst.tsum_add hsnd]
  rw [hlhs, hrhs, haSeq.tsum_eq_zero_add, hsnd.tsum_eq_zero_add]
  have haSeq_shift : (∑' n : ℕ, aSeq (n + 1)) = ∑' k : ℕ, ‖(p.snd k).fst‖ ^ 2 := rfl
  have haSeq0 : aSeq 0 = ‖p.fst‖ ^ 2 := rfl
  rw [haSeq_shift, haSeq0]
  ring

private noncomputable def withLpAssoc (E₁ E₂ E₃ : Type*)
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃] :
    WithLp 2 (WithLp 2 (E₁ × E₂) × E₃) ≃ₗᵢ[ℂ] WithLp 2 (E₁ × WithLp 2 (E₂ × E₃)) where
  toLinearEquiv :=
    { toFun := fun p ↦ WithLp.toLp 2 (p.fst.fst, WithLp.toLp 2 (p.fst.snd, p.snd))
      invFun := fun q ↦ WithLp.toLp 2 (WithLp.toLp 2 (q.fst, q.snd.fst), q.snd.snd)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖p.fst.fst‖ ^ 2 + (‖p.fst.snd‖ ^ 2 + ‖p.snd‖ ^ 2) =
      (‖p.fst.fst‖ ^ 2 + ‖p.fst.snd‖ ^ 2) + ‖p.snd‖ ^ 2
    ring

private noncomputable def withLpCongr {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
    (e₁ : E₁ ≃ₗᵢ[ℂ] E₂) (e₂ : F₁ ≃ₗᵢ[ℂ] F₂) :
    WithLp 2 (E₁ × F₁) ≃ₗᵢ[ℂ] WithLp 2 (E₂ × F₂) where
  toLinearEquiv :=
    { toFun := fun p ↦ WithLp.toLp 2 (e₁ p.fst, e₂ p.snd)
      invFun := fun q ↦ WithLp.toLp 2 (e₁.symm q.fst, e₂.symm q.snd)
      left_inv := fun p ↦ (WithLp.equiv 2 _).injective (by ext <;> simp)
      right_inv := fun q ↦ (WithLp.equiv 2 _).injective (by ext <;> simp)
      map_add' := fun p q ↦ (WithLp.equiv 2 _).injective (by ext <;> simp)
      map_smul' := fun c p ↦ (WithLp.equiv 2 _).injective (by ext <;> simp) }
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp

/-- **Unitary lurking isometry dilation**: if `u : X → H₁` and `v : X → H₂` (`H₁, H₂ : Type u`)
satisfy `⟪u y, u x⟫_ℂ = ⟪v y, v x⟫_ℂ` for all `x, y : X`, there exist an auxiliary Hilbert space
`E : Type u` and a unitary equivalence `W : WithLp 2 (H₁ × E) ≃ₗᵢ[ℂ] WithLp 2 (H₂ × E)` mapping
`(u x, 0) ↦ (v x, 0)` for every `x : X`. -/
theorem exists_unitary_lurking_isometry {X : Type*} {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {u : X → H₁} {v : X → H₂} (h : ∀ x y : X, ⟪u y, u x⟫_ℂ = ⟪v y, v x⟫_ℂ) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (W : WithLp 2 (H₁ × E) ≃ₗᵢ[ℂ] WithLp 2 (H₂ × E)),
      ∀ x : X, W (WithLp.toLp 2 (u x, 0)) = WithLp.toLp 2 (v x, 0) := by
  let M : Submodule ℂ H₁ := (Submodule.span ℂ (Set.range u)).topologicalClosure
  let N : Submodule ℂ H₂ := (Submodule.span ℂ (Set.range v)).topologicalClosure
  have : CompleteSpace ↥M :=
    (Submodule.span ℂ (Set.range u)).isClosed_topologicalClosure.completeSpace_coe
  have : CompleteSpace ↥N :=
    (Submodule.span ℂ (Set.range v)).isClosed_topologicalClosure.completeSpace_coe
  have : M.HasOrthogonalProjection := inferInstance
  have : N.HasOrthogonalProjection := inferInstance
  obtain ⟨T₀, hT₀⟩ := exists_isometryEquiv_closure_span h
  let E : Type u := lp (fun _ : ℕ ↦ WithLp 2 (↥Mᗮ × ↥Nᗮ)) 2
  let W : WithLp 2 (H₁ × E) ≃ₗᵢ[ℂ] WithLp 2 (H₂ × E) :=
    (withLpCongr M.orthogonalDecomposition (.refl ℂ E)).trans <|
      (withLpAssoc ↥M ↥Mᗮ E).trans <|
        (withLpCongr T₀ eilenbergShift).trans <|
          (withLpAssoc ↥N ↥Nᗮ E).symm.trans <|
            withLpCongr N.orthogonalDecomposition.symm (.refl ℂ E)
  refine ⟨E, inferInstance, inferInstance, inferInstance, W, fun x ↦ ?_⟩
  have hux : u x ∈ M :=
    (Submodule.span ℂ (Set.range u)).le_topologicalClosure (Submodule.subset_span ⟨x, rfl⟩)
  have hvx : v x ∈ N :=
    (Submodule.span ℂ (Set.range v)).le_topologicalClosure (Submodule.subset_span ⟨x, rfl⟩)
  have hproj_M : M.orthogonalProjectionOnto (u x) = ⟨u x, hux⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u x, hux⟩
  have hproj_M_orth : Mᗮ.orthogonalProjectionOnto (u x) = 0 :=
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (M.le_orthogonal_orthogonal hux)
  have hdec_M : M.orthogonalDecomposition (u x) = WithLp.toLp 2 (⟨u x, hux⟩, (0 : ↥Mᗮ)) := by
    rw [Submodule.orthogonalDecomposition_apply, hproj_M, hproj_M_orth]
  have hshift0 : eilenbergShift (WithLp.toLp 2 ((0 : ↥Mᗮ), (0 : E))) =
      WithLp.toLp 2 ((0 : ↥Nᗮ), (0 : E)) :=
    map_zero eilenbergShift
  have hstep1 : withLpCongr M.orthogonalDecomposition (.refl ℂ E) (WithLp.toLp 2 (u x, 0)) =
      WithLp.toLp 2 (WithLp.toLp 2 (⟨u x, hux⟩, (0 : ↥Mᗮ)), (0 : E)) := by
    change WithLp.toLp 2 (M.orthogonalDecomposition (u x), (0 : E)) = _
    rw [hdec_M]
  have hstep2 : withLpAssoc ↥M ↥Mᗮ E
      (WithLp.toLp 2 (WithLp.toLp 2 (⟨u x, hux⟩, (0 : ↥Mᗮ)), (0 : E))) =
      WithLp.toLp 2 (⟨u x, hux⟩, WithLp.toLp 2 ((0 : ↥Mᗮ), (0 : E))) := rfl
  have hstep3 : withLpCongr T₀ eilenbergShift
      (WithLp.toLp 2 (⟨u x, hux⟩, WithLp.toLp 2 ((0 : ↥Mᗮ), (0 : E)))) =
      WithLp.toLp 2 (⟨v x, hvx⟩, WithLp.toLp 2 ((0 : ↥Nᗮ), (0 : E))) := by
    change WithLp.toLp 2 (T₀ ⟨u x, hux⟩, eilenbergShift (WithLp.toLp 2 ((0 : ↥Mᗮ), (0 : E)))) = _
    rw [hT₀ x, hshift0]
  have hstep4 : (withLpAssoc ↥N ↥Nᗮ E).symm
      (WithLp.toLp 2 (⟨v x, hvx⟩, WithLp.toLp 2 ((0 : ↥Nᗮ), (0 : E)))) =
      WithLp.toLp 2 (WithLp.toLp 2 (⟨v x, hvx⟩, (0 : ↥Nᗮ)), (0 : E)) := rfl
  have hstep5 : withLpCongr N.orthogonalDecomposition.symm (.refl ℂ E)
      (WithLp.toLp 2 (WithLp.toLp 2 (⟨v x, hvx⟩, (0 : ↥Nᗮ)), (0 : E))) =
      WithLp.toLp 2 (v x, 0) := by
    change WithLp.toLp 2
      (N.orthogonalDecomposition.symm (WithLp.toLp 2 (⟨v x, hvx⟩, (0 : ↥Nᗮ))), (0 : E)) = _
    apply (WithLp.equiv 2 _).injective
    ext
    · change ↑(⟨v x, hvx⟩ : ↥N) + ↑(0 : ↥Nᗮ) = v x
      simp
    · rfl
  dsimp [W]
  rw [hstep1, hstep2, hstep3, hstep4, hstep5]

end LurkingIsometry

/-! ### `2 × 2` block operators on `WithLp 2` direct sums -/

section BlockOperators

/-- Left continuous linear inclusion `E₁ →L[ℂ] WithLp 2 (E₁ × E₂)`. -/
noncomputable def lpInlL (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] : E₁ →L[ℂ] WithLp 2 (E₁ × E₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℂ E₁ E₂

/-- Right continuous linear inclusion `E₂ →L[ℂ] WithLp 2 (E₁ × E₂)`. -/
noncomputable def lpInrL (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] : E₂ →L[ℂ] WithLp 2 (E₁ × E₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℂ E₁ E₂

@[simp, grind =]
lemma lpInlL_apply {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (x : E₁) :
    lpInlL E₁ E₂ x = WithLp.toLp 2 (x, 0) := by rfl

@[simp, grind =]
lemma lpInrL_apply {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (y : E₂) :
    lpInrL E₁ E₂ y = WithLp.toLp 2 (0, y) := by rfl

/-- Assembles four operator blocks `(A, B; C, D)` into a continuous linear operator
`WithLp 2 (E₁ × F₁) →L[ℂ] WithLp 2 (E₂ × F₂)`. -/
noncomputable def blockOp {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (A : E₁ →L[ℂ] E₂) (B : F₁ →L[ℂ] E₂) (C : E₁ →L[ℂ] F₂) (D : F₁ →L[ℂ] F₂) :
    WithLp 2 (E₁ × F₁) →L[ℂ] WithLp 2 (E₂ × F₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E₂ F₂).symm.toContinuousLinearMap ∘L
    ((A ∘L WithLp.fstL 2 ℂ E₁ F₁ + B ∘L WithLp.sndL 2 ℂ E₁ F₁).prod
      (C ∘L WithLp.fstL 2 ℂ E₁ F₁ + D ∘L WithLp.sndL 2 ℂ E₁ F₁))

lemma blockOp_def {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (A : E₁ →L[ℂ] E₂) (B : F₁ →L[ℂ] E₂) (C : E₁ →L[ℂ] F₂) (D : F₁ →L[ℂ] F₂) :
    blockOp A B C D =
      (WithLp.prodContinuousLinearEquiv 2 ℂ E₂ F₂).symm.toContinuousLinearMap ∘L
        ((A ∘L WithLp.fstL 2 ℂ E₁ F₁ + B ∘L WithLp.sndL 2 ℂ E₁ F₁).prod
          (C ∘L WithLp.fstL 2 ℂ E₁ F₁ + D ∘L WithLp.sndL 2 ℂ E₁ F₁)) := by rfl

@[simp, grind =]
lemma blockOp_apply {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (A : E₁ →L[ℂ] E₂) (B : F₁ →L[ℂ] E₂) (C : E₁ →L[ℂ] F₂) (D : F₁ →L[ℂ] F₂)
    (x : E₁) (y : F₁) :
    blockOp A B C D (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (A x + B y, C x + D y) := by rfl

/-- `(1, 1)`-block of `V : WithLp 2 (E₁ × F₁) →L[ℂ] WithLp 2 (E₂ × F₂)`. -/
noncomputable def block11 {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (V : WithLp 2 (E₁ × F₁) →L[ℂ] WithLp 2 (E₂ × F₂)) : E₁ →L[ℂ] E₂ :=
  WithLp.fstL 2 ℂ E₂ F₂ ∘L V ∘L lpInlL E₁ F₁

/-- `(1, 2)`-block of `V : WithLp 2 (E₁ × F₁) →L[ℂ] WithLp 2 (E₂ × F₂)`. -/
noncomputable def block12 {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (V : WithLp 2 (E₁ × F₁) →L[ℂ] WithLp 2 (E₂ × F₂)) : F₁ →L[ℂ] E₂ :=
  WithLp.fstL 2 ℂ E₂ F₂ ∘L V ∘L lpInrL E₁ F₁

/-- `(2, 1)`-block of `V : WithLp 2 (E₁ × F₁) →L[ℂ] WithLp 2 (E₂ × F₂)`. -/
noncomputable def block21 {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (V : WithLp 2 (E₁ × F₁) →L[ℂ] WithLp 2 (E₂ × F₂)) : E₁ →L[ℂ] F₂ :=
  WithLp.sndL 2 ℂ E₂ F₂ ∘L V ∘L lpInlL E₁ F₁

/-- `(2, 2)`-block of `V : WithLp 2 (E₁ × F₁) →L[ℂ] WithLp 2 (E₂ × F₂)`. -/
noncomputable def block22 {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (V : WithLp 2 (E₁ × F₁) →L[ℂ] WithLp 2 (E₂ × F₂)) : F₁ →L[ℂ] F₂ :=
  WithLp.sndL 2 ℂ E₂ F₂ ∘L V ∘L lpInrL E₁ F₁

@[simp]
lemma blockOp_blocks {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (V : WithLp 2 (E₁ × F₁) →L[ℂ] WithLp 2 (E₂ × F₂)) :
    blockOp (block11 V) (block12 V) (block21 V) (block22 V) = V := by
  ext p
  have hp : p = WithLp.toLp 2 (p.fst, 0) + WithLp.toLp 2 (0, p.snd) :=
    (WithLp.equiv 2 _).injective (by ext <;> simp)
  conv_rhs => rw [hp, map_add]
  rfl

lemma norm_sq_block_col1_le {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    {A : E₁ →L[ℂ] E₂} {B : F₁ →L[ℂ] E₂} {C : E₁ →L[ℂ] F₂} {D : F₁ →L[ℂ] F₂}
    (hV : ‖blockOp A B C D‖ ≤ 1) (x : E₁) :
    ‖A x‖ ^ 2 + ‖C x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h1 : ‖blockOp A B C D (WithLp.toLp 2 (x, 0))‖ ≤ ‖WithLp.toLp 2 (x, (0 : F₁))‖ := by
    calc ‖blockOp A B C D (WithLp.toLp 2 (x, 0))‖
        ≤ ‖blockOp A B C D‖ * ‖WithLp.toLp 2 (x, (0 : F₁))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖WithLp.toLp 2 (x, (0 : F₁))‖ :=
          mul_le_mul_of_nonneg_right hV (norm_nonneg _)
      _ = ‖WithLp.toLp 2 (x, (0 : F₁))‖ := one_mul _
  have h2 : ‖blockOp A B C D (WithLp.toLp 2 (x, 0))‖ ^ 2 ≤ ‖WithLp.toLp 2 (x, (0 : F₁))‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  simpa [WithLp.prod_norm_sq_eq_of_L2] using h2

lemma norm_sq_block_col2_le {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    {A : E₁ →L[ℂ] E₂} {B : F₁ →L[ℂ] E₂} {C : E₁ →L[ℂ] F₂} {D : F₁ →L[ℂ] F₂}
    (hV : ‖blockOp A B C D‖ ≤ 1) (y : F₁) :
    ‖B y‖ ^ 2 + ‖D y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  have h1 : ‖blockOp A B C D (WithLp.toLp 2 ((0 : E₁), y))‖ ≤
      ‖WithLp.toLp 2 ((0 : E₁), y)‖ := by
    calc ‖blockOp A B C D (WithLp.toLp 2 (0, y))‖
        ≤ ‖blockOp A B C D‖ * ‖WithLp.toLp 2 ((0 : E₁), y)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖WithLp.toLp 2 ((0 : E₁), y)‖ :=
          mul_le_mul_of_nonneg_right hV (norm_nonneg _)
      _ = ‖WithLp.toLp 2 ((0 : E₁), y)‖ := one_mul _
  have h2 : ‖blockOp A B C D (WithLp.toLp 2 ((0 : E₁), y))‖ ^ 2 ≤
      ‖WithLp.toLp 2 ((0 : E₁), y)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  simpa [WithLp.prod_norm_sq_eq_of_L2] using h2

lemma norm_block22_le_one {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    {A : E₁ →L[ℂ] E₂} {B : F₁ →L[ℂ] E₂} {C : E₁ →L[ℂ] F₂} {D : F₁ →L[ℂ] F₂}
    (hV : ‖blockOp A B C D‖ ≤ 1) : ‖D‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound D zero_le_one fun y ↦ ?_
  have h := norm_sq_block_col2_le hV y
  nlinarith [norm_nonneg (D y), norm_nonneg y, sq_nonneg ‖B y‖]

/-- Block operator `[[α, b^*], [c, D]]` on `WithLp 2 (ℂ × X)` sending
`(z, x) ↦ (α * z + ⟪b, x⟫_ℂ, z • c + D x)`. -/
noncomputable def scalarBlockOp {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (α : ℂ) (b c : X) (D : X →L[ℂ] X) : WithLp 2 (ℂ × X) →L[ℂ] WithLp 2 (ℂ × X) :=
  blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) α) (innerSL ℂ b)
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) D

lemma scalarBlockOp_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (α : ℂ) (b c : X) (D : X →L[ℂ] X) :
    scalarBlockOp α b c D =
      blockOp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) α) (innerSL ℂ b)
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) D := by rfl

@[simp, grind =]
lemma scalarBlockOp_apply {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (α : ℂ) (b c : X) (D : X →L[ℂ] X) (z : ℂ) (x : X) :
    scalarBlockOp α b c D (WithLp.toLp 2 (z, x)) =
      WithLp.toLp 2 (α * z + ⟪b, x⟫_ℂ, z • c + D x) := by
  simp [scalarBlockOp, mul_comm]

/-- Every continuous linear operator on `WithLp 2 (ℂ × X)` for a Hilbert space `X` has the form
`scalarBlockOp α b c D`. -/
theorem exists_eq_scalarBlockOp {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] (V : WithLp 2 (ℂ × X) →L[ℂ] WithLp 2 (ℂ × X)) :
    ∃ (α : ℂ) (b c : X) (D : X →L[ℂ] X), V = scalarBlockOp α b c D := by
  refine ⟨block11 V 1, (InnerProductSpace.toDual ℂ X).symm (block12 V), block21 V 1, block22 V, ?_⟩
  have h11 : block11 V = ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (block11 V 1) := by
    apply ContinuousLinearMap.ext_ring
    simp
  have h12 : block12 V = innerSL ℂ ((InnerProductSpace.toDual ℂ X).symm (block12 V)) := by
    ext x
    simp
  have h21 : block21 V = ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (block21 V 1) := by
    apply ContinuousLinearMap.ext_ring
    simp
  conv_lhs => rw [← blockOp_blocks V, h11, h12, h21]
  rfl

/-- Diagonal block operator `diag(z₁ I_{X₁}, z₂ I_{X₂})` on `WithLp 2 (X₁ × X₂)`. -/
noncomputable def diagOp {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (z₁ z₂ : ℂ) : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂) :=
  blockOp (z₁ • ContinuousLinearMap.id ℂ X₁) 0 0 (z₂ • ContinuousLinearMap.id ℂ X₂)

lemma diagOp_def {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (z₁ z₂ : ℂ) :
    diagOp (X₁ := X₁) (X₂ := X₂) z₁ z₂ =
      blockOp (z₁ • ContinuousLinearMap.id ℂ X₁) 0 0 (z₂ • ContinuousLinearMap.id ℂ X₂) := by rfl

@[simp, grind =]
lemma diagOp_apply {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (z₁ z₂ : ℂ) (x₁ : X₁) (x₂ : X₂) :
    diagOp z₁ z₂ (WithLp.toLp 2 (x₁, x₂)) = WithLp.toLp 2 (z₁ • x₁, z₂ • x₂) := by
  simp [diagOp]

lemma norm_diagOp_le {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (z₁ z₂ : ℂ) : ‖diagOp (X₁ := X₁) (X₂ := X₂) z₁ z₂‖ ≤ max ‖z₁‖ ‖z₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg z₁)) fun p ↦ ?_
  set M := max ‖z₁‖ ‖z₂‖
  have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg z₁)
  have h1 : ‖z₁‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
  have h2 : ‖z₂‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  have hsq : ‖diagOp z₁ z₂ p‖ ^ 2 ≤ (M * ‖p‖) ^ 2 := by
    have hp : p = WithLp.toLp 2 (p.fst, p.snd) := rfl
    rw [hp, diagOp_apply, WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    change ‖z₁ • p.fst‖ ^ 2 + ‖z₂ • p.snd‖ ^ 2 ≤ M ^ 2 * (‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2)
    rw [norm_smul, norm_smul, mul_pow, mul_pow]
    nlinarith [sq_nonneg ‖p.fst‖, sq_nonneg ‖p.snd‖]
  nlinarith [norm_nonneg (diagOp z₁ z₂ p), mul_nonneg hM (norm_nonneg p)]

end BlockOperators

/-! ### Operator resolvent `(1 - T)⁻¹` -/

section Resolvent

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]

lemma isUnit_one_sub_of_norm_lt_one {T : U →L[ℂ] U} (hT : ‖T‖ < 1) : IsUnit (1 - T) :=
  (Units.oneSub T hT).isUnit

private lemma comp_inverse_one_sub {T : U →L[ℂ] U} (hT : ‖T‖ < 1) :
    (1 - T) ∘L Ring.inverse (1 - T) = ContinuousLinearMap.id ℂ U :=
  Ring.mul_inverse_cancel (1 - T) (isUnit_one_sub_of_norm_lt_one hT)

private lemma inverse_one_sub_comp {T : U →L[ℂ] U} (hT : ‖T‖ < 1) :
    Ring.inverse (1 - T) ∘L (1 - T) = ContinuousLinearMap.id ℂ U :=
  Ring.inverse_mul_cancel (1 - T) (isUnit_one_sub_of_norm_lt_one hT)

private lemma sub_apply_inverse_one_sub {T : U →L[ℂ] U} (hT : ‖T‖ < 1) (c : U) :
    Ring.inverse (1 - T) c - T (Ring.inverse (1 - T) c) = c := by
  have h := DFunLike.congr_fun (comp_inverse_one_sub hT) c
  simpa using h

lemma eq_inverse_one_sub_iff {T : U →L[ℂ] U} (hT : ‖T‖ < 1) {u c : U} :
    c + T u = u ↔ u = Ring.inverse (1 - T) c := by
  let R : U →L[ℂ] U := Ring.inverse (1 - T)
  constructor
  · intro h
    have h1 : ((1 : U →L[ℂ] U) - T) u = c := by
      change u - T u = c
      conv_lhs =>
        arg 1
        rw [← h]
      exact add_sub_cancel_right c (T u)
    have h2 : R (((1 : U →L[ℂ] U) - T) u) = R c := congr_arg R h1
    have h3 : (R ∘L (1 - T)) u = u := DFunLike.congr_fun (inverse_one_sub_comp hT) u
    exact h3.symm.trans h2
  · rintro rfl
    have h := sub_apply_inverse_one_sub hT c
    change c + T (R c) = R c
    change R c - T (R c) = c at h
    conv_lhs =>
      arg 1
      rw [← h]
    exact sub_add_cancel (R c) (T (R c))

end Resolvent

end Papers.arxiv_2606_09680
