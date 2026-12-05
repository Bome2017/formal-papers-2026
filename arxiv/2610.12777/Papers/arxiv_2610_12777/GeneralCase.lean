module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson Porto, Marcelo Veloso, "On the
   Isotropy Groups of Locally Finite Derivations of Laurent Polynomial Algebras",
   arXiv:2610.12777, https://arxiv.org/abs/2610.12777v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12777.Automorphisms
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Matrix.Block
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases

/-!
# Section 3: The General Case

Formalization of Section 3 of Anderson Porto and Marcelo Veloso, *"On the Isotropy Groups of
Locally Finite Derivations of Laurent Polynomial Algebras"* (`arXiv:2610.12777`, 2026-10-08),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_12777.weightLinearMap`, `Papers.arxiv_2610_12777.weightRatRank`,
  `Papers.arxiv_2610_12777.isotropyMatrixSubgroup`,
  `Papers.arxiv_2610_12777.prop_isotropy_condition_An`,
  `Papers.arxiv_2610_12777.prop_isotropy_condition_An_vecMul`,
  `Papers.arxiv_2610_12777.prop_isotropy_condition_An_col_sub_mem_kernel`: weight linear map,
  rational rank, isotropy matrix subgroup `G_μ`, and general isotropy criteria.
- `Papers.arxiv_2610_12777.lem_adapted_basis`,
  `Papers.arxiv_2610_12777.adaptedBasisKernelBasis`,
  `Papers.arxiv_2610_12777.finrank_laurentWeightKernel`: adapted integral basis of `ℤ^n` and
  `rank_ℤ L_μ = n - r`.
- `Papers.arxiv_2610_12777.adaptedBlockMat`, `Papers.arxiv_2610_12777.adaptedBasisMatrix`,
  `Papers.arxiv_2610_12777.prop_structure_Gmu_matrix`,
  `Papers.arxiv_2610_12777.prop_structure_Gmu`: block-matrix parametrization of `G_μ`.
- `Papers.arxiv_2610_12777.thm_isotropy_LFD_An_kernel`,
  `Papers.arxiv_2610_12777.thm_isotropy_LFD_An_block`,
  `Papers.arxiv_2610_12777.cor_independent_An`: classification of `Aut_{D_μ}(A_n)` and the
  `ℚ`-linearly independent diagonal corollary.
- `Papers.arxiv_2610_12777.isotropyMatrixSubgroupEquivSemidirect`,
  `Papers.arxiv_2610_12777.isotropySubgroupEquivSemidirect`,
  `Papers.arxiv_2610_12777.isotropyMatrixSubgroupEquivDihedralZero`,
  `Papers.arxiv_2610_12777.isotropySubgroupEquivTorusOfFullRank`: abstract semidirect product
  identifications, `D_∞` specialization (`n = 2, r = 1`), and full-rank torus specialization.

## Source correspondence

- `Iso-LFD-Laurent.tex` (`arXiv:2610.12777`), Section 3:
  - Proposition `\label{isotropy-condition-An}` (`lines 423–435`): `weightLinearMap`,
    `weightRatRank`, `isotropyMatrixSubgroup`, `prop_isotropy_condition_An`,
    `prop_isotropy_condition_An_vecMul`, `prop_isotropy_condition_An_mem_subgroup`,
    `prop_isotropy_condition_An_col_sub_mem_kernel`.
  - Lemma `\label{lem:adapted-basis}` (`lines 459–464`): `lem_adapted_basis`,
    `adaptedBasisKernelBasis`, `finrank_laurentWeightKernel`.
  - Proposition `\label{prop:structure-Gmu}` & `s = 0` remark (`lines 487–525`):
    `adaptedBlockMat`, `adaptedBasisMatrix`, `prop_structure_Gmu_matrix`, `prop_structure_Gmu`,
    `eq_one_of_fin_zero`, `adaptedBlockMat_eq_one_of_zero`.
  - Theorem `\label{th:isotropy-LFD-An}` (`lines 527–550`): `thm_isotropy_LFD_An_kernel`,
    `thm_isotropy_LFD_An_block`, `thm_isotropy_LFD_An_block_eq` (generalized to all `μ`).
  - Corollary `\label{cor:independent-An}` (`lines 560–567`): `cor_independent_An`,
    `cor_independent_An_eq`.
  - Remark `\label{rem:group-structure}` (`lines 574–607`): `blockMatrixAction`,
    `matrixAddEquivFinProd`, `adaptedBlockMatMulEquiv`, `isotropyMatrixSubgroupEquivSemidirect`,
    `isotropyTorusAction`, `isotropyMatrixProj`, `isotropyMatrixSplit`, `isotropyTorusEmbed`,
    `isotropyMatrixSplit_conj_torus`, `isotropySubgroupEquivSemidirect`,
    `semidirectFinOneEquivDihedralZero`, `isotropyMatrixSubgroupEquivDihedralZero`,
    `isotropySubgroupEquivTorusOfFullRank`, `isotropySubgroup_zero_compatible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_12777

open AddMonoidAlgebra
open scoped Matrix

/-! ### 3.1 Weight linear map, rational rank, and isotropy condition -/

section IsotropyCondition

variable {k : Type*} [Field k] {n : ℕ}

private theorem map_intCast_mul {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℤ) (B : Matrix β γ ℤ) :
    (A * B).map (Int.cast : ℤ → k) = A.map Int.cast * B.map Int.cast := by
  ext i j; simp [Matrix.mul_apply]

private theorem map_intCast_one {α : Type*} [DecidableEq α] :
    (1 : Matrix α α ℤ).map (Int.cast : ℤ → k) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem gl_val_mul_inv {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.GeneralLinearGroup α ℤ) : U.val * U⁻¹.val = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

private theorem gl_inv_mul_val {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.GeneralLinearGroup α ℤ) : U⁻¹.val * U.val = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

private theorem gl_one_col {α : Type*} [Fintype α] [DecidableEq α] (i : α) :
    (1 : Matrix.GeneralLinearGroup α ℤ).val.col i = Pi.single i (1 : ℤ) := by
  ext j; simp [Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm]

/-- The `ℤ`-linear evaluation map `φ_μ : ℤⁿ → k` sending `a ↦ ∑ i, μ_i a_i`. -/
def weightLinearMap (μ : Fin n → k) : (Fin n → ℤ) →ₗ[ℤ] k where
  toFun a := ∑ i : Fin n, μ i * (a i : k)
  map_add' _ _ := by simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Definitional unfolding of `weightLinearMap`. -/
theorem weightLinearMap_def (μ : Fin n → k) :
    (weightLinearMap μ : (Fin n → ℤ) → k) = fun a ↦ ∑ i : Fin n, μ i * (a i : k) := by rfl

@[simp, grind =]
theorem weightLinearMap_apply (μ : Fin n → k) (a : Fin n → ℤ) :
    weightLinearMap μ a = ∑ i : Fin n, μ i * (a i : k) := by rfl

/-- Evaluation of `φ_μ` on a standard basis vector `e_i` recovers `μ_i`. -/
theorem weightLinearMap_pi_single (μ : Fin n → k) (i : Fin n) :
    weightLinearMap μ (Pi.single i (1 : ℤ)) = μ i := by
  rw [weightLinearMap_apply, Finset.sum_eq_single i] <;> simp +contextual

/-- The kernel of `φ_μ` coincides with `laurentWeightKernel k μ`. -/
theorem ker_weightLinearMap (μ : Fin n → k) :
    LinearMap.ker (weightLinearMap μ) = laurentWeightKernel k μ := by
  ext ℓ; rw [LinearMap.mem_ker, weightLinearMap_apply, mem_laurentWeightKernel_iff]

private theorem weightLinearMap_eq_zero_of_mem {μ : Fin n → k} {ℓ : Fin n → ℤ}
    (h : ℓ ∈ laurentWeightKernel k μ) : weightLinearMap μ ℓ = 0 :=
  LinearMap.mem_ker.mp (by rw [ker_weightLinearMap]; exact h)

private theorem sum_weightLinearMap_ker_eq_zero {ι : Type*} [Fintype ι] {μ : Fin n → k}
    (c : ι → ℤ) (f : ι → Fin n → ℤ) (hf : ∀ j, f j ∈ laurentWeightKernel k μ) :
    ∑ j : ι, weightLinearMap μ (c j • f j) = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, weightLinearMap_eq_zero_of_mem (hf j), smul_zero]

/-- The image of `φ_μ` is the `ℤ`-span of `{μ_0, …, μ_{n-1}}`. -/
theorem range_weightLinearMap (μ : Fin n → k) :
    LinearMap.range (weightLinearMap μ) = Submodule.span ℤ (Set.range μ) :=
  le_antisymm (by
    rintro _ ⟨a, rfl⟩; rw [weightLinearMap_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [show μ i * (a i : k) = a i • μ i by rw [zsmul_eq_mul, mul_comm]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    (Submodule.span_le.mpr <| by
      rintro _ ⟨i, rfl⟩; exact ⟨Pi.single i 1, weightLinearMap_pi_single μ i⟩)

/-- Rational rank `r = dim_ℚ Span_ℚ {μ_0, …, μ_{n-1}}` of a weight vector `μ : Fin n → k`. -/
noncomputable def weightRatRank [CharZero k] (μ : Fin n → k) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range μ))

/-- Definitional unfolding of `weightRatRank`. -/
theorem weightRatRank_def [CharZero k] (μ : Fin n → k) :
    weightRatRank μ = Module.finrank ℚ (Submodule.span ℚ (Set.range μ)) := by rfl

/-- The rational rank `weightRatRank μ` never exceeds `n`. -/
theorem weightRatRank_le [CharZero k] (μ : Fin n → k) : weightRatRank μ ≤ n := by
  classical
  rw [weightRatRank_def]
  exact (finrank_span_le_card (Set.range μ)).trans <|
    (Finset.card_le_card fun x hx ↦ by
      obtain ⟨i, rfl⟩ := Set.mem_toFinset.mp hx
      exact Finset.mem_image_of_mem μ (Finset.mem_univ i)
    ).trans (Finset.card_image_le.trans (Fintype.card_fin n).le)

/-- The zero weight vector has rational rank `0`. -/
@[simp]
theorem weightRatRank_zero [CharZero k] : weightRatRank (0 : Fin n → k) = 0 := by
  rw [weightRatRank_def, show Submodule.span ℚ (Set.range (0 : Fin n → k)) = ⊥ from
    Submodule.span_eq_bot.mpr (by rintro _ ⟨_, rfl⟩; rfl), finrank_bot]

/-- The isotropy matrix subgroup `G_μ = {M ∈ GL_n(ℤ) | μᵀ M = μᵀ}`. -/
def isotropyMatrixSubgroup (μ : Fin n → k) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ) where
  carrier := {M | Matrix.vecMul μ (M.val.map Int.cast) = μ}
  one_mem' := by
    change Matrix.vecMul μ ((1 : Matrix (Fin n) (Fin n) ℤ).map Int.cast) = μ
    rw [map_intCast_one, Matrix.vecMul_one]
  mul_mem' {M N} hM hN := by
    change Matrix.vecMul μ ((M.val * N.val).map Int.cast) = μ
    rw [map_intCast_mul, ← Matrix.vecMul_vecMul, hM, hN]
  inv_mem' {M} hM := by
    change Matrix.vecMul μ ((M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ).val.map Int.cast) = μ
    have hinv : M.val.map (Int.cast : ℤ → k) *
        (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ).val.map Int.cast = 1 := by
      rw [← map_intCast_mul, gl_val_mul_inv, map_intCast_one]
    have hM' : Matrix.vecMul μ (M.val.map Int.cast) = μ := hM
    conv_lhs => rw [← hM', Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]

/-- Definitional unfolding of `isotropyMatrixSubgroup`. -/
theorem isotropyMatrixSubgroup_def (μ : Fin n → k) :
    (isotropyMatrixSubgroup μ : Set (Matrix.GeneralLinearGroup (Fin n) ℤ)) =
      {M | Matrix.vecMul μ (M.val.map Int.cast) = μ} := by rfl

@[simp, grind =]
theorem mem_isotropyMatrixSubgroup_iff {μ : Fin n → k}
    {M : Matrix.GeneralLinearGroup (Fin n) ℤ} :
    M ∈ isotropyMatrixSubgroup μ ↔ Matrix.vecMul μ (M.val.map Int.cast) = μ := by rfl

/-- Column-sum characterization of membership in `G_μ`. -/
theorem mem_isotropyMatrixSubgroup_iff_forall_sum {μ : Fin n → k}
    {M : Matrix.GeneralLinearGroup (Fin n) ℤ} :
    M ∈ isotropyMatrixSubgroup μ ↔
      ∀ i : Fin n, ∑ j : Fin n, μ j * (M.val j i : k) = μ i := by
  rw [mem_isotropyMatrixSubgroup_iff, funext_iff]
  exact forall_congr' fun i ↦ by simp [Matrix.vecMul, dotProduct]

/-- Membership in `G_μ` is equivalent to every shifted column `M e_i - e_i` lying in `L_μ`. -/
theorem mem_isotropyMatrixSubgroup_iff_col_sub_mem_kernel {μ : Fin n → k}
    {M : Matrix.GeneralLinearGroup (Fin n) ℤ} :
    M ∈ isotropyMatrixSubgroup μ ↔
      ∀ i : Fin n, M.val.col i - Pi.single i (1 : ℤ) ∈ laurentWeightKernel k μ := by
  rw [mem_isotropyMatrixSubgroup_iff_forall_sum]
  refine forall_congr' fun i ↦ ?_
  rw [mem_laurentWeightKernel_iff, ← sub_eq_zero, ← weightLinearMap_pi_single μ i,
    weightLinearMap_apply, ← Finset.sum_sub_distrib]
  exact Eq.congr_left (Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.col_apply, mul_sub])

/-- For `μ = 0`, the isotropy matrix subgroup is the full unimodular group `GL_n(ℤ)`. -/
@[simp]
theorem isotropyMatrixSubgroup_zero : isotropyMatrixSubgroup (0 : Fin n → k) = ⊤ := by
  ext M; simp

/-- Column-sum isotropy criterion: `ρ ∈ Aut_k(A_n)` commutes with `D_μ` if and only if
`μᵀ m_i = μ_i` for every column `m_i` of `M_ρ`. -/
theorem prop_isotropy_condition_An (μ : Fin n → k)
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ)) :
    ρ ∈ (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ↔
      ∀ i : Fin n, ∑ j : Fin n, μ j * ((laurentAutMatrixHom k (Fin n) ρ).val j i : k) = μ i := by
  conv_lhs => rw [eq_laurentAut_scale_matrix k (Fin n) ρ]
  exact laurentAut_mem_autIsotropySubgroup_iff k _ _ μ

/-- Matrix isotropy criterion: `ρ ∈ Aut_k(A_n)` commutes with `D_μ` if and only if
`μᵀ M_ρ = μᵀ`. -/
theorem prop_isotropy_condition_An_vecMul (μ : Fin n → k)
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ)) :
    ρ ∈ (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ↔
      Matrix.vecMul μ ((laurentAutMatrixHom k (Fin n) ρ).val.map Int.cast) = μ := by
  conv_lhs => rw [eq_laurentAut_scale_matrix k (Fin n) ρ]
  exact laurentAut_mem_autIsotropySubgroup_iff_vecMul k _ _ μ

/-- Membership of `ρ` in the isotropy subgroup of `D_μ` is equivalent to `M_ρ ∈ G_μ`. -/
theorem prop_isotropy_condition_An_mem_subgroup (μ : Fin n → k)
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ)) :
    ρ ∈ (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ↔
      laurentAutMatrixHom k (Fin n) ρ ∈ isotropyMatrixSubgroup μ :=
  prop_isotropy_condition_An_vecMul μ ρ

/-- Kernel-shift isotropy criterion: `ρ ∈ Aut_k(A_n)` commutes with `D_μ` if and only if
`M_ρ e_i - e_i ∈ L_μ` for every coordinate `i`. -/
theorem prop_isotropy_condition_An_col_sub_mem_kernel (μ : Fin n → k)
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ)) :
    ρ ∈ (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ↔
      ∀ i : Fin n, (laurentAutMatrixHom k (Fin n) ρ).val.col i - Pi.single i (1 : ℤ) ∈
        laurentWeightKernel k μ := by
  rw [prop_isotropy_condition_An_mem_subgroup, mem_isotropyMatrixSubgroup_iff_col_sub_mem_kernel]

end IsotropyCondition

/-! ### 3.2 Adapted integral basis (Lemma `lem:adapted-basis`) -/

section AdaptedBasis

variable {k : Type*} [Field k] [CharZero k] {n : ℕ}

private theorem weightLinearMap_mem_rat_span (μ : Fin n → k) (a : Fin n → ℤ) :
    weightLinearMap μ a ∈ Submodule.span ℚ (Set.range μ) := by
  rw [weightLinearMap_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [show μ j * (a j : k) = (a j : ℚ) • μ j by rw [Algebra.smul_def, map_intCast, mul_comm]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private theorem linearIndependent_rat_of_int {m : ℕ} {γ : Fin m → k}
    (hγ : LinearIndependent ℤ γ) : LinearIndependent ℚ γ := by
  rw [Fintype.linearIndependent_iff] at hγ ⊢
  intro g hg
  let d : ℕ := ∏ i : Fin m, (g i).den
  have hd_ne : (d : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.prod_pos fun i _ ↦ (g i).pos))
  let c : Fin m → ℤ := fun i ↦ (∏ j ∈ Finset.univ.erase i, ((g j).den : ℤ)) * (g i).num
  have hc : ∀ i, (c i : ℚ) = (d : ℚ) * g i := fun i ↦ by
    have hprod : (d : ℚ) = (∏ j ∈ Finset.univ.erase i, ((g j).den : ℚ)) * ((g i).den : ℚ) := by
      dsimp only [d]; rw [Nat.cast_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    rw [show (c i : ℚ) = (∏ j ∈ Finset.univ.erase i, ((g j).den : ℚ)) * ((g i).num : ℚ) by
      dsimp only [c]; push_cast; rfl,
      ← Rat.mul_den_eq_num, mul_comm (g i), ← mul_assoc, ← hprod]
  have hsum : ∑ i : Fin m, c i • γ i = 0 := by
    have hs : (d : ℚ) • ∑ i : Fin m, g i • γ i = 0 := by rw [hg, smul_zero]
    rw [Finset.smul_sum] at hs; convert hs using 2 with i
    rw [smul_smul, ← hc i, zsmul_eq_mul, Algebra.smul_def, map_intCast]
  exact fun i ↦ (mul_eq_zero.mp (by rw [← hc i, hγ c hsum i, Int.cast_zero])).resolve_left hd_ne

private theorem nonempty_basis_range_weightLinearMap (μ : Fin n → k) :
    Nonempty (Module.Basis (Fin (weightRatRank μ)) ℤ (LinearMap.range (weightLinearMap μ))) := by
  have hfin : Module.Finite ℤ (LinearMap.range (weightLinearMap μ)) :=
    Module.Finite.of_surjective (weightLinearMap μ).rangeRestrict
      (fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩)
  have hfree : Module.Free ℤ (LinearMap.range (weightLinearMap μ)) :=
    Module.free_of_finite_type_torsion_free'
  let r' := Module.finrank ℤ (LinearMap.range (weightLinearMap μ))
  let γ : Module.Basis (Fin r') ℤ (LinearMap.range (weightLinearMap μ)) :=
    Module.finBasis ℤ (LinearMap.range (weightLinearMap μ))
  have hspan : Submodule.span ℚ (Set.range fun i : Fin r' ↦ (γ i : k)) =
      Submodule.span ℚ (Set.range μ) :=
    le_antisymm (Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩; dsimp only; obtain ⟨a, ha⟩ := (γ i).property
      rw [← ha]; exact weightLinearMap_mem_rat_span μ a))
      (Submodule.span_le.mpr (by
        rintro _ ⟨j, rfl⟩
        have hmem : μ j ∈ LinearMap.range (weightLinearMap μ) :=
          ⟨Pi.single j 1, weightLinearMap_pi_single μ j⟩
        have hcoe := congrArg (LinearMap.range (weightLinearMap μ)).subtype
          (γ.sum_repr ⟨μ j, hmem⟩)
        rw [map_sum] at hcoe
        change (∑ i : Fin r', (LinearMap.range (weightLinearMap μ)).subtype
          (γ.repr ⟨μ j, hmem⟩ i • γ i)) = μ j at hcoe
        rw [← hcoe]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        have hsmul : (LinearMap.range (weightLinearMap μ)).subtype
            (γ.repr ⟨μ j, hmem⟩ i • γ i) = (γ.repr ⟨μ j, hmem⟩ i : ℚ) • (γ i : k) := by
          rw [map_zsmul, zsmul_eq_mul, Algebra.smul_def, map_intCast]; rfl
        rw [hsmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  have hr' : r' = weightRatRank μ := by
    have hli : LinearIndependent ℤ (fun i : Fin r' ↦ (γ i : k)) :=
      γ.linearIndependent.map' (LinearMap.range (weightLinearMap μ)).subtype
        (Submodule.ker_subtype _)
    rw [weightRatRank_def, ← hspan, finrank_span_eq_card (linearIndependent_rat_of_int hli),
      Fintype.card_fin]
  exact ⟨γ.reindex (finCongr hr')⟩

/-- Existence of an adapted integral basis: there exists a `ℤ`-basis `b` of `ℤⁿ` indexed by
`Fin r ⊕ Fin (n - r)` (with `r = weightRatRank μ`) whose second block `b (Sum.inr j)` spans
`laurentWeightKernel k μ` (hence forms a `ℤ`-basis of `L_μ`). -/
theorem lem_adapted_basis (μ : Fin n → k) :
    ∃ b : Module.Basis (Fin (weightRatRank μ) ⊕ Fin (n - weightRatRank μ)) ℤ (Fin n → ℤ),
      (∀ j : Fin (n - weightRatRank μ), b (Sum.inr j) ∈ laurentWeightKernel k μ) ∧
      Submodule.span ℤ (Set.range fun j : Fin (n - weightRatRank μ) ↦ b (Sum.inr j)) =
        laurentWeightKernel k μ := by
  obtain ⟨γ⟩ := nonempty_basis_range_weightLinearMap μ
  choose u hu using fun i : Fin (weightRatRank μ) ↦ (γ i).property
  obtain ⟨s', ⟨v⟩⟩ :=
    Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ (Fin n)) (laurentWeightKernel k μ)
  let w : Fin (weightRatRank μ) ⊕ Fin s' → (Fin n → ℤ) := Sum.elim u (fun j ↦ (v j : Fin n → ℤ))
  have hli : LinearIndependent ℤ w := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    rw [Fintype.sum_sum_type] at hc
    have hφ := congrArg (weightLinearMap μ) hc
    rw [map_zero, map_add, map_sum, map_sum,
      sum_weightLinearMap_ker_eq_zero _ (fun j ↦ w (Sum.inr j)) (fun j ↦ (v j).property),
      add_zero] at hφ
    have hc_l : ∀ i, c (Sum.inl i) = 0 :=
      (Fintype.linearIndependent_iff.mp γ.linearIndependent) (fun i ↦ c (Sum.inl i)) <|
        Subtype.ext <| by
          change (LinearMap.range (weightLinearMap μ)).subtype (∑ i, _) = 0
          rw [map_sum]; convert hφ using 2 with i
          change c (Sum.inl i) • (γ i : k) = weightLinearMap μ (c (Sum.inl i) • u i)
          rw [map_smul, hu i]
    have hc_r : ∀ j, c (Sum.inr j) = 0 :=
      (Fintype.linearIndependent_iff.mp v.linearIndependent) (fun j ↦ c (Sum.inr j)) <|
        Subtype.ext <| by
          change (laurentWeightKernel k μ).subtype (∑ j, _) = 0
          rw [map_sum]
          rw [Finset.sum_eq_zero (fun i _ ↦ by rw [hc_l i, zero_smul]), zero_add] at hc
          simpa [w] using hc
    rintro (i | j)
    · exact hc_l i
    · exact hc_r j
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range w) := fun z _ ↦ by
    let a := γ.repr ⟨weightLinearMap μ z, ⟨z, rfl⟩⟩
    have hz_ker : z - ∑ i : Fin (weightRatRank μ), a i • u i ∈ laurentWeightKernel k μ := by
      rw [← ker_weightLinearMap, LinearMap.mem_ker, map_sub, map_sum, sub_eq_zero]
      have hrepr := congrArg (LinearMap.range (weightLinearMap μ)).subtype
        (γ.sum_repr ⟨weightLinearMap μ z, ⟨z, rfl⟩⟩)
      rw [map_sum] at hrepr
      exact hrepr.symm.trans (Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, map_smul, hu i]; rfl)
    let d := v.repr ⟨z - ∑ i : Fin (weightRatRank μ), a i • u i, hz_ker⟩
    have hv := congrArg (laurentWeightKernel k μ).subtype
      (v.sum_repr ⟨z - ∑ i : Fin (weightRatRank μ), a i • u i, hz_ker⟩)
    rw [map_sum] at hv
    change (∑ j : Fin s', d j • (v j : Fin n → ℤ)) =
      z - ∑ i : Fin (weightRatRank μ), a i • u i at hv
    have hz_eq : z = (∑ i : Fin (weightRatRank μ), a i • w (Sum.inl i)) +
        ∑ j : Fin s', d j • w (Sum.inr j) :=
      eq_add_of_sub_eq' (by simpa [w, add_comm] using hv.symm)
    rw [hz_eq]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
      (Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩))
  let b₀ := Module.Basis.mk hli hspan
  have hs' : s' = n - weightRatRank μ := by
    have h1 := Module.finrank_eq_card_basis b₀
    rw [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1; omega
  let b := b₀.reindex (Equiv.sumCongr (Equiv.refl (Fin (weightRatRank μ))) (finCongr hs'))
  have hb_inr : ∀ j : Fin (n - weightRatRank μ),
      b (Sum.inr j) = (v ((finCongr hs').symm j) : Fin n → ℤ) := fun j ↦ by simp [b, b₀, w]
  refine ⟨b, fun j ↦ by rw [hb_inr]; exact (v _).property, le_antisymm
    (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; dsimp only; rw [hb_inr]; exact (v _).property))
    fun x hx ↦ ?_⟩
  have hvx := congrArg (laurentWeightKernel k μ).subtype (v.sum_repr ⟨x, hx⟩)
  rw [map_sum] at hvx
  change (∑ j : Fin s', v.repr ⟨x, hx⟩ j • (v j : Fin n → ℤ)) = x at hvx
  rw [← hvx]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨finCongr hs' j, by simp [hb_inr]⟩)

/-- Induced `ℤ`-basis of `laurentWeightKernel k μ` from an adapted basis `b` of `ℤⁿ`. -/
noncomputable def adaptedBasisKernelBasis {μ : Fin n → k}
    (b : Module.Basis (Fin (weightRatRank μ) ⊕ Fin (n - weightRatRank μ)) ℤ (Fin n → ℤ))
    (hb : Submodule.span ℤ (Set.range fun j : Fin (n - weightRatRank μ) ↦ b (Sum.inr j)) =
      laurentWeightKernel k μ) :
    Module.Basis (Fin (n - weightRatRank μ)) ℤ (laurentWeightKernel k μ) :=
  Module.Basis.mk (v := fun j ↦ ⟨b (Sum.inr j), hb ▸ Submodule.subset_span ⟨j, rfl⟩⟩)
    (Fintype.linearIndependent_iff.mpr fun c hc ↦ fun j ↦
      (Fintype.linearIndependent_iff.mp b.linearIndependent) (Sum.elim (fun _ ↦ 0) c) (by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, zero_smul, Finset.sum_const_zero, zero_add, Sum.elim_inr]
        have hcoe := congrArg (laurentWeightKernel k μ).subtype hc
        rw [map_sum, map_zero] at hcoe; simpa using hcoe) (Sum.inr j))
    (fun ⟨_, hx⟩ _ ↦ Submodule.span_induction
      (p := fun y hy ↦ (⟨y, hb ▸ hy⟩ : laurentWeightKernel k μ) ∈
        Submodule.span ℤ (Set.range fun j : Fin (n - weightRatRank μ) ↦
          (⟨b (Sum.inr j), hb ▸ Submodule.subset_span ⟨j, rfl⟩⟩ : laurentWeightKernel k μ)))
      (by rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩)
      (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
      (fun a _ _ ↦ Submodule.smul_mem _ a) (hb.symm ▸ hx))

/-- Over a characteristic-zero field, the weight kernel lattice satisfies
`rank_ℤ L_μ = n - r`, where `r = weightRatRank μ`. -/
theorem finrank_laurentWeightKernel (μ : Fin n → k) :
    Module.finrank ℤ (laurentWeightKernel k μ) = n - weightRatRank μ := by
  obtain ⟨b, -, hb⟩ := lem_adapted_basis μ
  rw [Module.finrank_eq_card_basis (adaptedBasisKernelBasis b hb), Fintype.card_fin]

/-- For any basis `b` of `ℤⁿ` indexed by `Fin r ⊕ Fin (n - r)` whose second block lies in `L_μ`,
the images `φ_μ(b (Sum.inl i))` are linearly independent over `ℚ`. -/
theorem adaptedBasis_weightLinearMap_linearIndependent_rat {μ : Fin n → k}
    (b : Module.Basis (Fin (weightRatRank μ) ⊕ Fin (n - weightRatRank μ)) ℤ (Fin n → ℤ))
    (hb : ∀ j : Fin (n - weightRatRank μ), b (Sum.inr j) ∈ laurentWeightKernel k μ) :
    LinearIndependent ℚ (fun i : Fin (weightRatRank μ) ↦ weightLinearMap μ (b (Sum.inl i))) := by
  let V := Submodule.span ℚ (Set.range μ)
  let γ : Fin (weightRatRank μ) → V := fun i ↦
    ⟨weightLinearMap μ (b (Sum.inl i)), weightLinearMap_mem_rat_span μ (b (Sum.inl i))⟩
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range γ) := fun ⟨_, hx⟩ _ ↦
    Submodule.span_induction (p := fun y hy ↦ (⟨y, hy⟩ : V) ∈ Submodule.span ℚ (Set.range γ))
      (by
        rintro _ ⟨j, rfl⟩
        have hφ := congrArg (weightLinearMap μ) (b.sum_repr (Pi.single j (1 : ℤ)))
        rw [weightLinearMap_pi_single, map_sum, Fintype.sum_sum_type,
          sum_weightLinearMap_ker_eq_zero _ (fun t ↦ b (Sum.inr t)) hb, add_zero] at hφ
        have heq : (⟨μ j, Submodule.subset_span ⟨j, rfl⟩⟩ : V) =
            ∑ i : Fin (weightRatRank μ), (b.repr (Pi.single j 1) (Sum.inl i) : ℚ) • γ i :=
          Subtype.ext <| by
            change μ j = V.subtype (∑ i, _); rw [map_sum, ← hφ]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, map_smul, zsmul_eq_mul, Algebra.smul_def, map_intCast]; rfl
        rw [heq]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
      (fun c _ _ ↦ Submodule.smul_mem _ c) hx
  exact (linearIndependent_of_top_le_span_of_card_eq_finrank htop
    (by rw [Fintype.card_fin, ← weightRatRank_def])).map' V.subtype (Submodule.ker_subtype V)

/-- A `ℤ`-basis `b` of `ℤⁿ` indexed by `Fin r ⊕ Fin (n - r)` has second block spanning `L_μ` iff
every second-block vector lies in `L_μ`. -/
theorem adaptedBasis_span_eq_kernel_iff {μ : Fin n → k}
    (b : Module.Basis (Fin (weightRatRank μ) ⊕ Fin (n - weightRatRank μ)) ℤ (Fin n → ℤ)) :
    Submodule.span ℤ (Set.range fun j : Fin (n - weightRatRank μ) ↦ b (Sum.inr j)) =
        laurentWeightKernel k μ ↔
      ∀ j : Fin (n - weightRatRank μ), b (Sum.inr j) ∈ laurentWeightKernel k μ := by
  refine ⟨fun h j ↦ h ▸ Submodule.subset_span ⟨j, rfl⟩, fun hb ↦
    le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hb j)) fun z hz ↦ ?_⟩
  have hφ := congrArg (weightLinearMap μ) (b.sum_repr z)
  rw [weightLinearMap_eq_zero_of_mem hz, map_sum, Fintype.sum_sum_type,
    sum_weightLinearMap_ker_eq_zero _ (fun j ↦ b (Sum.inr j)) hb, add_zero] at hφ
  have hcoef0 : ∀ i, b.repr z (Sum.inl i) = 0 := fun i ↦
    Int.cast_eq_zero.mp ((Fintype.linearIndependent_iff.mp
      (adaptedBasis_weightLinearMap_linearIndependent_rat b hb)) _ (by
        convert hφ using 2 with t; rw [map_smul, zsmul_eq_mul, Algebra.smul_def, map_intCast]) i)
  rw [← b.sum_repr z, Fintype.sum_sum_type,
    Finset.sum_eq_zero (fun i _ ↦ by rw [hcoef0 i, zero_smul]), zero_add]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Canonical equivalence `Fin (weightRatRank μ) ⊕ Fin (n - weightRatRank μ) ≃ Fin n`. -/
noncomputable def adaptedSumEquiv (μ : Fin n → k) :
    Fin (weightRatRank μ) ⊕ Fin (n - weightRatRank μ) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (weightRatRank_le μ)))

end AdaptedBasis

/-! ### 3.3 Block matrices and Proposition `prop:structure-Gmu` -/

section BlockStructure

private def blockGL {r s : ℕ} (B : Matrix (Fin s) (Fin r) ℤ)
    (C : Matrix.GeneralLinearGroup (Fin s) ℤ) :
    Matrix.GeneralLinearGroup (Fin r ⊕ Fin s) ℤ where
  val := Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) 0 B C.val
  inv := Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) 0 (-(C⁻¹.val * B)) C⁻¹.val
  val_inv := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  inv_val := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]

/-- Conjugated lower-triangular block unimodular matrix
`U * reindex e e (fromBlocks 1 0 B C) * U⁻¹ ∈ GL_n(ℤ)`. -/
def adaptedBlockMat {r s n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (e : Fin r ⊕ Fin s ≃ Fin n) (B : Matrix (Fin s) (Fin r) ℤ)
    (C : Matrix.GeneralLinearGroup (Fin s) ℤ) : Matrix.GeneralLinearGroup (Fin n) ℤ :=
  U * Units.mapEquiv (Matrix.reindexAlgEquiv ℤ ℤ e).toMulEquiv (blockGL B C) * U⁻¹

/-- Explicit matrix entry formula for `adaptedBlockMat`. -/
theorem adaptedBlockMat_val {r s n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (e : Fin r ⊕ Fin s ≃ Fin n) (B : Matrix (Fin s) (Fin r) ℤ)
    (C : Matrix.GeneralLinearGroup (Fin s) ℤ) :
    (adaptedBlockMat U e B C).val =
      U.val * Matrix.reindex e e (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) 0 B C.val) *
        U⁻¹.val := by simp [adaptedBlockMat, blockGL]

/-- The block matrix with `B = 0` and `C = 1` is the identity in `GL_n(ℤ)`. -/
@[simp]
theorem adaptedBlockMat_zero_one {r s n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (e : Fin r ⊕ Fin s ≃ Fin n) : adaptedBlockMat U e 0 1 = 1 := by
  have hb1 : blockGL (0 : Matrix (Fin s) (Fin r) ℤ) 1 = 1 :=
    Units.ext (by simp [blockGL, Matrix.fromBlocks_one])
  simp [adaptedBlockMat, hb1]

/-- Semidirect multiplication law `(B, C) * (B', C') = (B + C B', C C')`. -/
@[simp]
theorem adaptedBlockMat_mul {r s n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (e : Fin r ⊕ Fin s ≃ Fin n) (B B' : Matrix (Fin s) (Fin r) ℤ)
    (C C' : Matrix.GeneralLinearGroup (Fin s) ℤ) :
    adaptedBlockMat U e B C * adaptedBlockMat U e B' C' =
      adaptedBlockMat U e (B + C.val * B') (C * C') := by
  have hmul : blockGL B C * blockGL B' C' = blockGL (B + C.val * B') (C * C') := Units.ext <| by
    change Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) 0 B C.val *
        Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) 0 B' C'.val =
      Matrix.fromBlocks 1 0 (B + C.val * B') (C.val * C'.val)
    rw [Matrix.fromBlocks_multiply]; simp
  simp only [adaptedBlockMat, ← hmul, map_mul, mul_assoc, inv_mul_cancel_left]

/-- The determinant of `adaptedBlockMat U e B C` equals `det C`. -/
theorem adaptedBlockMat_det {r s n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (e : Fin r ⊕ Fin s ≃ Fin n) (B : Matrix (Fin s) (Fin r) ℤ)
    (C : Matrix.GeneralLinearGroup (Fin s) ℤ) :
    (adaptedBlockMat U e B C).val.det = C.val.det := by
  rw [adaptedBlockMat_val, Matrix.det_mul, Matrix.det_mul, Matrix.det_reindex_self,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, mul_comm U.val.det, mul_assoc,
    ← Matrix.det_mul, gl_val_mul_inv, Matrix.det_one, mul_one]

/-- Equality of adapted block matrices is equivalent to equality of the `(B, C)` blocks. -/
theorem adaptedBlockMat_eq_iff {r s n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (e : Fin r ⊕ Fin s ≃ Fin n) {B B' : Matrix (Fin s) (Fin r) ℤ}
    {C C' : Matrix.GeneralLinearGroup (Fin s) ℤ} :
    adaptedBlockMat U e B C = adaptedBlockMat U e B' C' ↔ B = B' ∧ C = C' := by
  refine ⟨fun h ↦ ?_, fun ⟨hB, hC⟩ ↦ by rw [hB, hC]⟩
  have h1 : Units.mapEquiv (Matrix.reindexAlgEquiv ℤ ℤ e).toMulEquiv (blockGL B C) =
      Units.mapEquiv (Matrix.reindexAlgEquiv ℤ ℤ e).toMulEquiv (blockGL B' C') := by
    simpa [adaptedBlockMat, mul_assoc] using congrArg (fun X ↦ U⁻¹ * X * U) h
  have hval := congrArg Units.val ((Units.mapEquiv _).injective h1)
  change Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) 0 B C.val =
    Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) 0 B' C'.val at hval
  exact ⟨by ext i j; simpa using congrFun (congrFun hval (Sum.inr i)) (Sum.inl j),
    Units.ext (by ext i j; simpa using congrFun (congrFun hval (Sum.inr i)) (Sum.inr j))⟩

/-- The parametrization `(B, C) ↦ adaptedBlockMat U e B C` is injective. -/
theorem adaptedBlockMat_injective {r s n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (e : Fin r ⊕ Fin s ≃ Fin n) :
    Function.Injective
      (fun p : Matrix (Fin s) (Fin r) ℤ × Matrix.GeneralLinearGroup (Fin s) ℤ ↦
        adaptedBlockMat U e p.1 p.2) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
  let ⟨hB, hC⟩ := (adaptedBlockMat_eq_iff U e).mp h; Prod.ext hB hC

/-- Convention `GL_0(ℤ) = {1}`: every element of `GL (Fin 0) ℤ` equals `1`. -/
theorem eq_one_of_fin_zero (C : Matrix.GeneralLinearGroup (Fin 0) ℤ) : C = 1 :=
  Units.ext (by ext i; exact Fin.elim0 i)

/-- Boundary case `s = 0`: every `adaptedBlockMat` with `s = 0` collapses to `1` (`I_n`). -/
theorem adaptedBlockMat_eq_one_of_zero {r n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (e : Fin r ⊕ Fin 0 ≃ Fin n) (B : Matrix (Fin 0) (Fin r) ℤ)
    (C : Matrix.GeneralLinearGroup (Fin 0) ℤ) : adaptedBlockMat U e B C = 1 := by
  rw [show B = 0 by ext i; exact Fin.elim0 i, eq_one_of_fin_zero C, adaptedBlockMat_zero_one]

/-- Change-of-basis unimodular matrix `U ∈ GL_n(ℤ)` whose `e x`-th column is `b x`. -/
noncomputable def adaptedBasisMatrix {r s n : ℕ}
    (b : Module.Basis (Fin r ⊕ Fin s) ℤ (Fin n → ℤ)) (e : Fin r ⊕ Fin s ≃ Fin n) :
    Matrix.GeneralLinearGroup (Fin n) ℤ where
  val := (Pi.basisFun ℤ (Fin n)).toMatrix (b.reindex e)
  inv := (b.reindex e).toMatrix (Pi.basisFun ℤ (Fin n))
  val_inv := (Pi.basisFun ℤ (Fin n)).toMatrix_mul_toMatrix_flip (b.reindex e)
  inv_val := (b.reindex e).toMatrix_mul_toMatrix_flip (Pi.basisFun ℤ (Fin n))

/-- Entry formula `(adaptedBasisMatrix b e).val i j = b (e.symm j) i`. -/
@[simp]
theorem adaptedBasisMatrix_val_apply {r s n : ℕ}
    (b : Module.Basis (Fin r ⊕ Fin s) ℤ (Fin n → ℤ)) (e : Fin r ⊕ Fin s ≃ Fin n) (i j : Fin n) :
    (adaptedBasisMatrix b e).val i j = b (e.symm j) i := by
  simp [adaptedBasisMatrix, Module.Basis.toMatrix_apply, Pi.basisFun_repr]

/-- The `(e x)`-th column of `adaptedBasisMatrix b e` is the basis vector `b x`. -/
@[simp]
theorem adaptedBasisMatrix_col {r s n : ℕ}
    (b : Module.Basis (Fin r ⊕ Fin s) ℤ (Fin n → ℤ)) (e : Fin r ⊕ Fin s ≃ Fin n)
    (x : Fin r ⊕ Fin s) : (adaptedBasisMatrix b e).val.col (e x) = b x := by
  ext i; simp [Matrix.col_apply]

/-- Action of `adaptedBasisMatrix b e` on coordinate vectors: `U e_{e x} = b x`. -/
theorem adaptedBasisMatrix_mulVec_single {r s n : ℕ}
    (b : Module.Basis (Fin r ⊕ Fin s) ℤ (Fin n → ℤ)) (e : Fin r ⊕ Fin s ≃ Fin n)
    (x : Fin r ⊕ Fin s) :
    (adaptedBasisMatrix b e).val *ᵥ Pi.single (e x) (1 : ℤ) = b x := by
  rw [Matrix.mulVec_single_one, adaptedBasisMatrix_col]

section PropStructureGmu

variable {k : Type*} [Field k] [CharZero k] {n : ℕ}

/-- Block-matrix characterization (matrix form): relative to the change-of-basis matrix `U` of an
adapted basis `b`, an integer matrix `M` is unimodular and satisfies `μᵀ M = μᵀ` if and only if
`M = U [I_r, 0; B, C] U⁻¹` for some `B ∈ M_{s × r}(ℤ)` and `C ∈ GL_s(ℤ)`. -/
theorem prop_structure_Gmu_matrix (μ : Fin n → k)
    (b : Module.Basis (Fin (weightRatRank μ) ⊕ Fin (n - weightRatRank μ)) ℤ (Fin n → ℤ))
    (hb : Submodule.span ℤ (Set.range fun j : Fin (n - weightRatRank μ) ↦ b (Sum.inr j)) =
      laurentWeightKernel k μ)
    (e : Fin (weightRatRank μ) ⊕ Fin (n - weightRatRank μ) ≃ Fin n)
    (M : Matrix (Fin n) (Fin n) ℤ) :
    (IsUnit M.det ∧ Matrix.vecMul μ (M.map Int.cast) = μ) ↔
      ∃ (B : Matrix (Fin (n - weightRatRank μ)) (Fin (weightRatRank μ)) ℤ)
        (C : Matrix.GeneralLinearGroup (Fin (n - weightRatRank μ)) ℤ),
        M = (adaptedBlockMat (adaptedBasisMatrix b e) e B C).val := by
  set U := adaptedBasisMatrix b e
  have hb_mem := (adaptedBasis_span_eq_kernel_iff b).mp hb
  let γ : Fin (weightRatRank μ) → k := fun i ↦ weightLinearMap μ (b (Sum.inl i))
  have hγ_rat := adaptedBasis_weightLinearMap_linearIndependent_rat b hb_mem
  have hμU : ∀ x, Matrix.vecMul μ (U.val.map Int.cast) (e x) = Sum.elim γ 0 x := fun x ↦ by
    rw [show Matrix.vecMul μ (U.val.map Int.cast) (e x) = weightLinearMap μ (b x) by
      simp [Matrix.vecMul, dotProduct, weightLinearMap_apply, U]]
    cases x with
    | inl i => rfl
    | inr j => exact mem_laurentWeightKernel_iff.mp (hb_mem j)
  have hU_inv_map : U.val.map (Int.cast : ℤ → k) * U⁻¹.val.map Int.cast = 1 := by
    rw [← map_intCast_mul, gl_val_mul_inv, map_intCast_one]
  have hvec_reindex : ∀ (A : Matrix (Fin (weightRatRank μ) ⊕ Fin (n - weightRatRank μ))
      (Fin (weightRatRank μ) ⊕ Fin (n - weightRatRank μ)) ℤ) y,
      Matrix.vecMul μ ((U.val * Matrix.reindex e e A).map Int.cast) (e y) =
        ∑ t : Fin (weightRatRank μ), γ t * (A (Sum.inl t) y : k) := fun A y ↦ by
    rw [map_intCast_mul, ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct, ← Equiv.sum_comp e,
      Fintype.sum_sum_type]
    simp [hμU, Matrix.reindex_apply, Matrix.submatrix_apply]
  constructor
  · rintro ⟨hdet, hμM⟩
    let N := Matrix.reindex e.symm e.symm (U⁻¹.val * M * U.val)
    have hM_eq : M = U.val * Matrix.reindex e e N * U⁻¹.val := by
      rw [show Matrix.reindex e e N = U⁻¹.val * M * U.val by simp [N], ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, gl_val_mul_inv, Matrix.one_mul, Matrix.mul_assoc, gl_val_mul_inv,
        Matrix.mul_one]
    have hvecN : ∀ y, ∑ t : Fin (weightRatRank μ), γ t * (N (Sum.inl t) y : k) =
        Sum.elim γ 0 y := fun y ↦ by
      rw [← hvec_reindex N y,
        show U.val * Matrix.reindex e e N = M * U.val by
          rw [hM_eq, Matrix.mul_assoc, gl_inv_mul_val, Matrix.mul_one],
        map_intCast_mul, ← Matrix.vecMul_vecMul, hμM, hμU y]
    have hN_inl_inl : ∀ i j,
        N (Sum.inl i) (Sum.inl j) = (1 : Matrix (Fin (weightRatRank μ)) _ ℤ) i j := fun i j ↦ by
      have h1sum : ∑ t : Fin (weightRatRank μ),
          (((1 : Matrix (Fin (weightRatRank μ)) _ ℤ) t j : ℤ) : k) * γ t = γ j := by
        rw [Finset.sum_eq_single j] <;> simp +contextual
      have hdiff : ∑ t : Fin (weightRatRank μ),
          (((N (Sum.inl t) (Sum.inl j) -
            (1 : Matrix (Fin (weightRatRank μ)) _ ℤ) t j : ℤ) : ℚ)) • γ t = 0 := by
        have hcalc : (∑ t : Fin (weightRatRank μ),
            (((N (Sum.inl t) (Sum.inl j) -
              (1 : Matrix (Fin (weightRatRank μ)) _ ℤ) t j : ℤ) : ℚ)) • γ t) =
            (∑ t, γ t * (N (Sum.inl t) (Sum.inl j) : k)) -
              ∑ t, (((1 : Matrix (Fin (weightRatRank μ)) _ ℤ) t j : ℤ) : k) * γ t := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun t _ ↦ by
            rw [Algebra.smul_def, map_intCast, Int.cast_sub, sub_mul, mul_comm (γ t)]
        rw [hcalc, hvecN (Sum.inl j), Sum.elim_inl, h1sum, sub_self]
      have h0 := (Fintype.linearIndependent_iff.mp hγ_rat) _ hdiff i
      exact sub_eq_zero.mp (Int.cast_eq_zero.mp h0)
    have hN_inl_inr : ∀ i j, N (Sum.inl i) (Sum.inr j) = 0 := fun i j ↦ by
      have hsum : ∑ t : Fin (weightRatRank μ), (N (Sum.inl t) (Sum.inr j) : ℚ) • γ t = 0 := by
        have hsum' : ∑ t : Fin (weightRatRank μ), (N (Sum.inl t) (Sum.inr j) : ℚ) • γ t =
            ∑ t : Fin (weightRatRank μ), γ t * (N (Sum.inl t) (Sum.inr j) : k) :=
          Finset.sum_congr rfl fun t _ ↦ by rw [Algebra.smul_def, map_intCast, mul_comm]
        rw [hsum', hvecN (Sum.inr j), Sum.elim_inr, Pi.zero_apply]
      exact Int.cast_eq_zero.mp ((Fintype.linearIndependent_iff.mp hγ_rat) _ hsum i)
    let B := Matrix.toBlocks₂₁ N; let C₀ := Matrix.toBlocks₂₂ N
    have hN_blocks : N = Matrix.fromBlocks 1 0 B C₀ := by
      ext (i | i) (j | j)
      · simp [hN_inl_inl]
      · simp [hN_inl_inr]
      · rfl
      · rfl
    have hdetC₀ : IsUnit C₀.det := by
      have hdetM : M.det = C₀.det := by
        rw [hM_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_reindex_self, hN_blocks,
          Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, mul_comm U.val.det, mul_assoc,
          ← Matrix.det_mul, gl_val_mul_inv, Matrix.det_one, mul_one]
      rwa [← hdetM]
    obtain ⟨C, hC⟩ := (Matrix.isUnit_iff_isUnit_det C₀).mpr hdetC₀
    exact ⟨B, C, by rw [adaptedBlockMat_val, hM_eq, hN_blocks, ← hC]⟩
  · rintro ⟨B, C, rfl⟩
    refine ⟨by rw [adaptedBlockMat_det]; exact (Matrix.GeneralLinearGroup.det C).isUnit, ?_⟩
    let blk := Matrix.fromBlocks (1 : Matrix (Fin (weightRatRank μ)) _ ℤ) 0 B C.val
    have hright : Matrix.vecMul μ (((adaptedBlockMat U e B C).val * U.val).map Int.cast) =
        Matrix.vecMul μ (U.val.map Int.cast) := by
      ext z; obtain ⟨y, rfl⟩ := e.surjective z
      rw [show (adaptedBlockMat U e B C).val * U.val = U.val * Matrix.reindex e e blk by
        rw [adaptedBlockMat_val, Matrix.mul_assoc, gl_inv_mul_val, Matrix.mul_one],
        hvec_reindex blk y, hμU y]
      cases y with
      | inl j =>
        simp only [Sum.elim_inl, blk, Matrix.fromBlocks_apply₁₁]
        rw [Finset.sum_eq_single j] <;> simp +contextual
      | inr j => simp [blk]
    calc
      Matrix.vecMul μ ((adaptedBlockMat U e B C).val.map Int.cast)
        = Matrix.vecMul (Matrix.vecMul μ ((adaptedBlockMat U e B C).val.map Int.cast))
            (U.val.map Int.cast * U⁻¹.val.map Int.cast) := by rw [hU_inv_map, Matrix.vecMul_one]
      _ = Matrix.vecMul (Matrix.vecMul μ (((adaptedBlockMat U e B C).val * U.val).map Int.cast))
            (U⁻¹.val.map Int.cast) := by
          rw [map_intCast_mul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc]
      _ = μ := by rw [hright, Matrix.vecMul_vecMul, hU_inv_map, Matrix.vecMul_one]

/-- Block-matrix characterization in `GL_n(ℤ)`: `M ∈ G_μ` iff `M = adaptedBlockMat U e B C`. -/
theorem prop_structure_Gmu (μ : Fin n → k)
    (b : Module.Basis (Fin (weightRatRank μ) ⊕ Fin (n - weightRatRank μ)) ℤ (Fin n → ℤ))
    (hb : Submodule.span ℤ (Set.range fun j : Fin (n - weightRatRank μ) ↦ b (Sum.inr j)) =
      laurentWeightKernel k μ)
    (e : Fin (weightRatRank μ) ⊕ Fin (n - weightRatRank μ) ≃ Fin n)
    (M : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    M ∈ isotropyMatrixSubgroup μ ↔
      ∃ (B : Matrix (Fin (n - weightRatRank μ)) (Fin (weightRatRank μ)) ℤ)
        (C : Matrix.GeneralLinearGroup (Fin (n - weightRatRank μ)) ℤ),
        M = adaptedBlockMat (adaptedBasisMatrix b e) e B C := by
  have hmat := prop_structure_Gmu_matrix μ b hb e M.val
  rw [mem_isotropyMatrixSubgroup_iff]
  exact ⟨fun hμM ↦ let ⟨B, C, hEq⟩ := hmat.mp ⟨(Matrix.GeneralLinearGroup.det M).isUnit, hμM⟩
      ⟨B, C, Units.ext hEq⟩,
    fun ⟨B, C, hEq⟩ ↦ (hmat.mpr ⟨B, C, congrArg Units.val hEq⟩).2⟩

end PropStructureGmu

end BlockStructure

/-! ### 3.4 Main isotropy classification and independent weights -/

section MainClassification

variable {k : Type*} [Field k] {n : ℕ}

/-- Kernel-shift isotropy classification (all `μ`): `ρ ∈ Aut_k(A_n)` commutes with `D_μ` if and
only if `ρ(x_j) = λ_j x^{e_j + ℓ_j}` with `λ_j ∈ kˣ`, `ℓ_j ∈ L_μ`, and
`(e_1 + ℓ_1, …, e_n + ℓ_n) ∈ GL_n(ℤ)`. -/
theorem thm_isotropy_LFD_An_kernel (μ : Fin n → k)
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ)) :
    ρ ∈ (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ↔
      ∃ (scale : Fin n → kˣ) (ℓ : Fin n → laurentWeightKernel k μ),
        IsUnit (Matrix.of fun i j : Fin n ↦
          (Pi.single j (1 : ℤ) : Fin n → ℤ) i + (ℓ j : Fin n → ℤ) i).det ∧
        ∀ j : Fin n,
          ρ (laurentX k j) = (scale j : k) • single (Pi.single j 1 + (ℓ j : Fin n → ℤ)) 1 := by
  constructor
  · intro hρ
    let M := laurentAutMatrixHom k (Fin n) ρ
    let ℓ : Fin n → laurentWeightKernel k μ := fun j ↦
      ⟨M.val.col j - Pi.single j (1 : ℤ),
        (prop_isotropy_condition_An_col_sub_mem_kernel μ ρ).mp hρ j⟩
    have hcol : ∀ j, Pi.single j (1 : ℤ) + (ℓ j : Fin n → ℤ) = M.val.col j := fun j ↦ by
      dsimp only [ℓ]; abel
    have hMat : Matrix.of (fun i j : Fin n ↦
        (Pi.single j (1 : ℤ) : Fin n → ℤ) i + (ℓ j : Fin n → ℤ) i) = M.val := by
      ext i j; simpa [Matrix.col_apply] using congrFun (hcol j) i
    refine ⟨laurentAutScale k (Fin n) ρ, ℓ, hMat ▸ (Matrix.GeneralLinearGroup.det M).isUnit,
      fun j ↦ ?_⟩
    conv_lhs => rw [eq_laurentAut_scale_matrix k (Fin n) ρ, laurentAut_laurentX]
    rw [hcol j]
  · rintro ⟨scale, ℓ, hdet, hρ⟩
    obtain ⟨M, hM⟩ := (Matrix.isUnit_iff_isUnit_det
      (Matrix.of fun i j : Fin n ↦
        (Pi.single j (1 : ℤ) : Fin n → ℤ) i + (ℓ j : Fin n → ℤ) i)).mpr hdet
    have hcol : ∀ j, M.val.col j = Pi.single j (1 : ℤ) + (ℓ j : Fin n → ℤ) := fun j ↦ by
      ext i; rw [Matrix.col_apply, hM]; rfl
    have hρ_eq := (laurentAut_eq_iff_on_laurentX k n ρ scale M).mpr fun j ↦ (hcol j).symm ▸ hρ j
    rw [hρ_eq, prop_isotropy_condition_An_col_sub_mem_kernel, laurentAutMatrixHom_laurentAut]
    intro j; rw [hcol j, add_sub_cancel_left]; exact (ℓ j).property

/-- Adapted-basis block isotropy classification (all `μ`): fixing an adapted basis `b` with
change-of-basis matrix `U`, the automorphisms commuting with `D_μ` are precisely
`ρ(x_j) = λ_j x^{M e_j}` with `M = U [I_r, 0; B, C] U⁻¹`. -/
theorem thm_isotropy_LFD_An_block [CharZero k] (μ : Fin n → k)
    (b : Module.Basis (Fin (weightRatRank μ) ⊕ Fin (n - weightRatRank μ)) ℤ (Fin n → ℤ))
    (hb : Submodule.span ℤ (Set.range fun j : Fin (n - weightRatRank μ) ↦ b (Sum.inr j)) =
      laurentWeightKernel k μ)
    (e : Fin (weightRatRank μ) ⊕ Fin (n - weightRatRank μ) ≃ Fin n)
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ)) :
    ρ ∈ (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ↔
      ∃ (scale : Fin n → kˣ)
        (B : Matrix (Fin (n - weightRatRank μ)) (Fin (weightRatRank μ)) ℤ)
        (C : Matrix.GeneralLinearGroup (Fin (n - weightRatRank μ)) ℤ),
        ∀ j : Fin n,
          ρ (laurentX k j) = (scale j : k) •
            single ((adaptedBlockMat (adaptedBasisMatrix b e) e B C).val *ᵥ Pi.single j 1) 1 := by
  constructor
  · intro hρ
    obtain ⟨B, C, hBC⟩ := (prop_structure_Gmu μ b hb e (laurentAutMatrixHom k (Fin n) ρ)).mp
      ((prop_isotropy_condition_An_mem_subgroup μ ρ).mp hρ)
    refine ⟨laurentAutScale k (Fin n) ρ, B, C, fun j ↦ ?_⟩
    conv_lhs => rw [eq_laurentAut_scale_matrix k (Fin n) ρ, hBC, laurentAut_laurentX]
    rw [Matrix.mulVec_single_one]
  · rintro ⟨scale, B, C, hρ⟩
    have hρ_eq := (laurentAut_eq_iff_on_laurentX k n ρ scale
      (adaptedBlockMat (adaptedBasisMatrix b e) e B C)).mpr fun j ↦ by
        rw [← Matrix.mulVec_single_one]; exact hρ j
    rw [hρ_eq, prop_isotropy_condition_An_mem_subgroup, laurentAutMatrixHom_laurentAut]
    exact (prop_structure_Gmu μ b hb e _).mpr ⟨B, C, rfl⟩

/-- Automorphism-equality formulation of the adapted-basis block isotropy classification. -/
theorem thm_isotropy_LFD_An_block_eq [CharZero k] (μ : Fin n → k)
    (b : Module.Basis (Fin (weightRatRank μ) ⊕ Fin (n - weightRatRank μ)) ℤ (Fin n → ℤ))
    (hb : Submodule.span ℤ (Set.range fun j : Fin (n - weightRatRank μ) ↦ b (Sum.inr j)) =
      laurentWeightKernel k μ)
    (e : Fin (weightRatRank μ) ⊕ Fin (n - weightRatRank μ) ≃ Fin n)
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ)) :
    ρ ∈ (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ↔
      ∃ (scale : Fin n → kˣ)
        (B : Matrix (Fin (n - weightRatRank μ)) (Fin (weightRatRank μ)) ℤ)
        (C : Matrix.GeneralLinearGroup (Fin (n - weightRatRank μ)) ℤ),
        ρ = laurentAut scale (adaptedBlockMat (adaptedBasisMatrix b e) e B C) := by
  rw [thm_isotropy_LFD_An_block μ b hb e ρ]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ by
    rw [laurentAut_eq_iff_on_laurentX]
    exact forall_congr' fun _ ↦ by rw [Matrix.mulVec_single_one]

/-- When `μ` is linearly independent over `ℚ`, the weight lattice `L_μ` is trivial. -/
theorem laurentWeightKernel_eq_bot_of_linearIndependent [CharZero k] {μ : Fin n → k}
    (hμ : LinearIndependent ℚ μ) : laurentWeightKernel k μ = ⊥ :=
  eq_bot_iff.mpr fun ℓ hℓ ↦ by
    rw [Submodule.mem_bot]
    have hsum : ∑ j : Fin n, (ℓ j : ℚ) • μ j = 0 := by
      convert mem_laurentWeightKernel_iff.mp hℓ using 2 with j
      rw [Algebra.smul_def, map_intCast, mul_comm]
    exact funext fun i ↦ Int.cast_eq_zero.mp ((Fintype.linearIndependent_iff.mp hμ) _ hsum i)

/-- When `μ` is linearly independent over `ℚ`, `weightRatRank μ = n`. -/
theorem weightRatRank_eq_of_linearIndependent [CharZero k] {μ : Fin n → k}
    (hμ : LinearIndependent ℚ μ) : weightRatRank μ = n := by
  rw [weightRatRank_def, finrank_span_eq_card hμ, Fintype.card_fin]

/-- When `weightRatRank μ = n`, the isotropy matrix subgroup `G_μ` is trivial (`{1}`). -/
theorem isotropyMatrixSubgroup_eq_bot_of_weightRatRank_eq [CharZero k] {μ : Fin n → k}
    (hr : weightRatRank μ = n) : isotropyMatrixSubgroup μ = ⊥ :=
  eq_bot_iff.mpr fun M hM ↦ Subgroup.mem_bot.mpr <| by
    obtain ⟨b, -, hb⟩ := lem_adapted_basis μ
    obtain ⟨B, C, rfl⟩ := (prop_structure_Gmu μ b hb (adaptedSumEquiv μ) M).mp hM
    have hs0 : n - weightRatRank μ = 0 := by omega
    rw [show B = 0 by ext i; exact Fin.elim0 (finCongr hs0 i),
      show C = 1 from Units.ext (by ext i; exact Fin.elim0 (finCongr hs0 i)),
      adaptedBlockMat_zero_one]

/-- If `μ_0, …, μ_{n-1}` are linearly independent over `ℚ`, the automorphisms commuting with `D_μ`
are precisely the diagonal scalings `ρ(x_i) = λ_i x_i`. -/
theorem cor_independent_An [CharZero k] {μ : Fin n → k} (hμ : LinearIndependent ℚ μ)
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ)) :
    ρ ∈ (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ↔
      ∃ scale : Fin n → kˣ, ∀ i : Fin n, ρ (laurentX k i) = (scale i : k) • laurentX k i := by
  have hG := isotropyMatrixSubgroup_eq_bot_of_weightRatRank_eq
    (weightRatRank_eq_of_linearIndependent hμ)
  refine ⟨fun hρ ↦ ⟨laurentAutScale k (Fin n) ρ, fun i ↦ ?_⟩, fun ⟨scale, hρ⟩ ↦ ?_⟩
  · have hM : laurentAutMatrixHom k (Fin n) ρ = 1 :=
      Subgroup.mem_bot.mp (hG ▸ (prop_isotropy_condition_An_mem_subgroup μ ρ).mp hρ)
    conv_lhs => rw [eq_laurentAut_scale_matrix k (Fin n) ρ, hM, laurentAut_laurentX]
    rw [gl_one_col, laurentX_def]
  · have hρ_eq := (laurentAut_eq_iff_on_laurentX k n ρ scale 1).mpr fun i ↦ by
      rw [gl_one_col, ← laurentX_def, hρ i]
    rw [hρ_eq, prop_isotropy_condition_An_mem_subgroup, laurentAutMatrixHom_laurentAut]
    exact one_mem _

/-- Automorphism-equality form of diagonal isotropy for `ℚ`-linearly independent weights. -/
theorem cor_independent_An_eq [CharZero k] {μ : Fin n → k} (hμ : LinearIndependent ℚ μ)
    (ρ : AddMonoidAlgebra k (Fin n → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin n → ℤ)) :
    ρ ∈ (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ↔
      ∃ scale : Fin n → kˣ, ρ = laurentAut scale 1 := by
  rw [cor_independent_An hμ ρ]
  exact exists_congr fun _ ↦ by
    rw [laurentAut_eq_iff_on_laurentX]
    exact forall_congr' fun i ↦ by rw [gl_one_col, laurentX_def]

end MainClassification

/-! ### 3.5 Abstract group structure (Remark `rem:group-structure`) -/

section GroupStructure

/-- Left-multiplication action of `GL_s(ℤ)` on `Multiplicative (Matrix (Fin s) (Fin r) ℤ)`
sending `C ↦ (B ↦ C B)`. -/
def blockMatrixAction (r s : ℕ) :
    Matrix.GeneralLinearGroup (Fin s) ℤ →*
      MulAut (Multiplicative (Matrix (Fin s) (Fin r) ℤ)) where
  toFun C :=
    { toFun := fun B ↦ Multiplicative.ofAdd (C.val * Multiplicative.toAdd B)
      invFun := fun B ↦ Multiplicative.ofAdd (C⁻¹.val * Multiplicative.toAdd B)
      left_inv := fun _ ↦ by simp [← Matrix.mul_assoc]
      right_inv := fun _ ↦ by simp [← Matrix.mul_assoc]
      map_mul' := fun B₁ B₂ ↦ congrArg Multiplicative.ofAdd
        (Matrix.mul_add C.val (Multiplicative.toAdd B₁) (Multiplicative.toAdd B₂)) }
  map_one' := MulEquiv.ext fun _ ↦ by simp
  map_mul' C₁ C₂ := MulEquiv.ext fun B ↦
    congrArg Multiplicative.ofAdd (Matrix.mul_assoc C₁.val C₂.val (Multiplicative.toAdd B))

@[simp, grind =]
theorem blockMatrixAction_apply (r s : ℕ) (C : Matrix.GeneralLinearGroup (Fin s) ℤ)
    (B : Matrix (Fin s) (Fin r) ℤ) :
    blockMatrixAction r s C (Multiplicative.ofAdd B) = Multiplicative.ofAdd (C.val * B) := by rfl

/-- Additive isomorphism identifying `Matrix (Fin s) (Fin r) ℤ` with `ℤ^{r s}`. -/
def matrixAddEquivFinProd (r s : ℕ) : Matrix (Fin s) (Fin r) ℤ ≃+ (Fin (r * s) → ℤ) where
  toFun B idx := B (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1
  invFun f := Matrix.of fun i j ↦ f (finProdFinEquiv (j, i))
  left_inv B := by ext i j; simp
  right_inv f := by ext idx; exact congrArg f (finProdFinEquiv.apply_symm_apply idx)
  map_add' _ _ := rfl

private noncomputable def blockSemidirectEquiv {r s n : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin n) ℤ) (e : Fin r ⊕ Fin s ≃ Fin n)
    (S : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ))
    (hS : ∀ M, M ∈ S ↔ ∃ B C, M = adaptedBlockMat U e B C) :
    (Multiplicative (Matrix (Fin s) (Fin r) ℤ) ⋊[blockMatrixAction r s]
      Matrix.GeneralLinearGroup (Fin s) ℤ) ≃* S :=
  MulEquiv.ofBijective
    ({ toFun := fun p ↦ ⟨adaptedBlockMat U e (Multiplicative.toAdd p.left) p.right,
          (hS _).mpr ⟨Multiplicative.toAdd p.left, p.right, rfl⟩⟩
       map_one' := Subtype.ext (adaptedBlockMat_zero_one U e)
       map_mul' := fun p q ↦ Subtype.ext <| by
          have hact : Multiplicative.toAdd (blockMatrixAction r s p.right q.left) =
              p.right.val * Multiplicative.toAdd q.left := by
            conv_lhs => rw [← ofAdd_toAdd q.left]
            rw [blockMatrixAction_apply, toAdd_ofAdd]
          change adaptedBlockMat U e (Multiplicative.toAdd (p * q).left) (p * q).right =
            adaptedBlockMat U e (Multiplicative.toAdd p.left) p.right *
              adaptedBlockMat U e (Multiplicative.toAdd q.left) q.right
          rw [adaptedBlockMat_mul, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
            toAdd_mul, hact] } :
      (Multiplicative (Matrix (Fin s) (Fin r) ℤ) ⋊[blockMatrixAction r s]
        Matrix.GeneralLinearGroup (Fin s) ℤ) →* S)
    ⟨fun p q hpq ↦ by
        obtain ⟨hB, hC⟩ := (adaptedBlockMat_eq_iff U e).mp (congrArg Subtype.val hpq)
        have hL : p.left = q.left := Multiplicative.toAdd.injective hB
        cases p; cases q; congr 1,
      fun ⟨M, hM⟩ ↦ let ⟨B, C, hEq⟩ := (hS M).mp hM
        ⟨⟨Multiplicative.ofAdd B, C⟩, Subtype.ext (by simp [toAdd_ofAdd, hEq])⟩⟩

section GeneralSemidirect

variable {k : Type*} [Field k] {n : ℕ}

/-- Given an adapted basis `b` and index equivalence `e`, the explicit group isomorphism
`M_{s × r}(ℤ) ⋊ GL_s(ℤ) ≃* G_μ`. -/
noncomputable def adaptedBlockMatMulEquiv [CharZero k] (μ : Fin n → k)
    (b : Module.Basis (Fin (weightRatRank μ) ⊕ Fin (n - weightRatRank μ)) ℤ (Fin n → ℤ))
    (hb : Submodule.span ℤ (Set.range fun j : Fin (n - weightRatRank μ) ↦ b (Sum.inr j)) =
      laurentWeightKernel k μ)
    (e : Fin (weightRatRank μ) ⊕ Fin (n - weightRatRank μ) ≃ Fin n) :
    (Multiplicative (Matrix (Fin (n - weightRatRank μ)) (Fin (weightRatRank μ)) ℤ) ⋊[
        blockMatrixAction (weightRatRank μ) (n - weightRatRank μ)]
      Matrix.GeneralLinearGroup (Fin (n - weightRatRank μ)) ℤ) ≃*
      isotropyMatrixSubgroup μ :=
  blockSemidirectEquiv (adaptedBasisMatrix b e) e (isotropyMatrixSubgroup μ)
    (prop_structure_Gmu μ b hb e)

/-- Abstract semidirect product decomposition `G_μ ≃* M_{(n-r) × r}(ℤ) ⋊ GL_{n-r}(ℤ)` where
`GL_{n-r}(ℤ)` acts on `M_{(n-r) × r}(ℤ)` by left multiplication. -/
noncomputable def isotropyMatrixSubgroupEquivSemidirect [CharZero k] (μ : Fin n → k) :
    isotropyMatrixSubgroup μ ≃*
      Multiplicative (Matrix (Fin (n - weightRatRank μ)) (Fin (weightRatRank μ)) ℤ) ⋊[
          blockMatrixAction (weightRatRank μ) (n - weightRatRank μ)]
        Matrix.GeneralLinearGroup (Fin (n - weightRatRank μ)) ℤ :=
  (adaptedBlockMatMulEquiv μ (Classical.choose (lem_adapted_basis μ))
    (Classical.choose_spec (lem_adapted_basis μ)).2 (adaptedSumEquiv μ)).symm

/-- Action of `G_μ` on the torus `(Fin n → kˣ)` obtained by restricting `laurentAutAction`. -/
noncomputable def isotropyTorusAction (μ : Fin n → k) :
    isotropyMatrixSubgroup μ →* MulAut (Fin n → kˣ) :=
  (laurentAutAction k (Fin n)).comp (isotropyMatrixSubgroup μ).subtype

/-- Definitional unfolding of `isotropyTorusAction`. -/
theorem isotropyTorusAction_def (μ : Fin n → k) :
    isotropyTorusAction μ =
      (laurentAutAction k (Fin n)).comp (isotropyMatrixSubgroup μ).subtype := by rfl

/-- Explicit action formula `(M · λ)_i = ∏ j, λ_j^{(M⁻¹)_{j i}} = λ^{M⁻¹ e_i}`. -/
theorem isotropyTorusAction_apply (μ : Fin n → k) (M : isotropyMatrixSubgroup μ)
    (scale : Fin n → kˣ) (i : Fin n) :
    isotropyTorusAction μ M scale i =
      ∏ j : Fin n, scale j ^ ((M.1⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ).val j i) := by
  rw [isotropyTorusAction_def, MonoidHom.comp_apply, Subgroup.coe_subtype,
    laurentAutAction_apply, pullbackScale_def]

/-- Equivalent `scalePow` form of the torus action: `(M · λ)_i = scalePow λ (M⁻¹ e_i)`. -/
theorem isotropyTorusAction_apply_scalePow (μ : Fin n → k) (M : isotropyMatrixSubgroup μ)
    (scale : Fin n → kˣ) (i : Fin n) :
    isotropyTorusAction μ M scale i =
      scalePow scale ((M.1⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ).val *ᵥ Pi.single i 1) := by
  rw [isotropyTorusAction_apply, scalePow_def, Matrix.mulVec_single_one]; rfl

/-- Surjective homomorphism `Aut_{D_μ}(A_n) →* G_μ` sending `ρ ↦ M_ρ`. -/
noncomputable def isotropyMatrixProj (μ : Fin n → k) :
    (laurentWeightedEulerDeriv k μ).autIsotropySubgroup →* isotropyMatrixSubgroup μ where
  toFun ρ := ⟨laurentAutMatrixHom k (Fin n) ρ.1,
    (prop_isotropy_condition_An_mem_subgroup μ ρ.1).mp ρ.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- Splitting `G_μ →* Aut_{D_μ}(A_n)` sending `M ↦ σ_M = laurentAut 1 M`. -/
noncomputable def isotropyMatrixSplit (μ : Fin n → k) :
    isotropyMatrixSubgroup μ →* (laurentWeightedEulerDeriv k μ).autIsotropySubgroup where
  toFun M := ⟨laurentAut 1 M.1, by
    rw [prop_isotropy_condition_An_mem_subgroup, laurentAutMatrixHom_laurentAut]; exact M.2⟩
  map_one' := Subtype.ext laurentAut_one
  map_mul' M₁ M₂ := Subtype.ext (by
    change laurentAut 1 (M₁.1 * M₂.1) = laurentAut 1 M₁.1 * laurentAut 1 M₂.1
    rw [laurentAut_mul, pullbackScale_scale_one, mul_one])

/-- Diagonal torus embedding `(kˣ)ⁿ →* Aut_{D_μ}(A_n)` sending `λ ↦ τ_λ = laurentAut λ 1`. -/
noncomputable def isotropyTorusEmbed (μ : Fin n → k) :
    (Fin n → kˣ) →* (laurentWeightedEulerDeriv k μ).autIsotropySubgroup where
  toFun scale := ⟨laurentAut scale 1, by
    rw [prop_isotropy_condition_An_mem_subgroup, laurentAutMatrixHom_laurentAut]; exact one_mem _⟩
  map_one' := Subtype.ext laurentAut_one
  map_mul' s₁ s₂ := Subtype.ext (by
    change laurentAut (s₁ * s₂) 1 = laurentAut s₁ 1 * laurentAut s₂ 1
    rw [laurentAut_mul, Units.val_one, pullbackScale_one, mul_one, mul_comm s₁ s₂])

/-- `isotropyMatrixSplit` is a right inverse to `isotropyMatrixProj`. -/
theorem isotropyMatrixProj_comp_split (μ : Fin n → k) :
    (isotropyMatrixProj μ).comp (isotropyMatrixSplit μ) = MonoidHom.id _ :=
  MonoidHom.ext fun M ↦ Subtype.ext (laurentAutMatrixHom_laurentAut k (Fin n) 1 M.1)

/-- The projection `ρ ↦ M_ρ` from `Aut_{D_μ}(A_n)` onto `G_μ` is surjective. -/
theorem isotropyMatrixProj_surjective (μ : Fin n → k) :
    Function.Surjective (isotropyMatrixProj μ) := fun M ↦
  ⟨isotropyMatrixSplit μ M, by simpa using DFunLike.congr_fun (isotropyMatrixProj_comp_split μ) M⟩

/-- The diagonal torus embedding `(kˣ)ⁿ →* Aut_{D_μ}(A_n)` is injective. -/
theorem isotropyTorusEmbed_injective (μ : Fin n → k) :
    Function.Injective (isotropyTorusEmbed μ) := fun _ _ h ↦
  (laurentAut_injective (congrArg Subtype.val h)).1

/-- The kernel of `isotropyMatrixProj μ` is precisely the image of `isotropyTorusEmbed μ`. -/
theorem ker_isotropyMatrixProj_eq_range_torus (μ : Fin n → k) :
    (isotropyMatrixProj μ).ker = (isotropyTorusEmbed μ).range := by
  ext ⟨ρ, hρ⟩
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  refine ⟨fun hker ↦ ⟨laurentAutScale k (Fin n) ρ, Subtype.ext ?_⟩, fun ⟨scale, hscale⟩ ↦ ?_⟩
  · have hM : laurentAutMatrixHom k (Fin n) ρ = 1 := congrArg Subtype.val hker
    change laurentAut (laurentAutScale k (Fin n) ρ) 1 = ρ
    rw [← hM, ← eq_laurentAut_scale_matrix k (Fin n) ρ]
  · have hρeq : laurentAut scale 1 = ρ := congrArg Subtype.val hscale
    apply Subtype.ext; change laurentAutMatrixHom k (Fin n) ρ = 1
    rw [← hρeq, laurentAutMatrixHom_laurentAut]

/-- Conjugation law `σ_M τ_λ σ_M⁻¹ = τ_{M · λ}` inside `Aut_{D_μ}(A_n)`. -/
theorem isotropyMatrixSplit_conj_torus (μ : Fin n → k) (M : isotropyMatrixSubgroup μ)
    (scale : Fin n → kˣ) :
    isotropyMatrixSplit μ M * isotropyTorusEmbed μ scale * (isotropyMatrixSplit μ M)⁻¹ =
      isotropyTorusEmbed μ (isotropyTorusAction μ M scale) := by
  apply Subtype.ext
  change laurentAut 1 M.1 * laurentAut scale 1 * (laurentAut 1 M.1)⁻¹ =
    laurentAut (isotropyTorusAction μ M scale) 1
  have hinv : (laurentAut (R := k) 1 M.1)⁻¹ = laurentAut 1 M.1⁻¹ := by
    change (laurentAut 1 M.1).symm = laurentAut 1 M.1⁻¹
    rw [laurentAut_symm, inv_one, pullbackScale_scale_one]
  rw [hinv, laurentAut_mul, Units.val_one, pullbackScale_scale_one, mul_one, mul_one,
    laurentAut_mul, one_mul, mul_inv_cancel, isotropyTorusAction_def, MonoidHom.comp_apply,
    Subgroup.coe_subtype, laurentAutAction_apply]

/-- Canonical semidirect product isomorphism `Aut_{D_μ}(A_n) ≃* (kˣ)ⁿ ⋊ G_μ` with the diagonal
torus `(kˣ)ⁿ` as the normal factor. -/
noncomputable def isotropySubgroupEquivSemidirect (μ : Fin n → k) :
    (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ≃*
      (Fin n → kˣ) ⋊[isotropyTorusAction μ] isotropyMatrixSubgroup μ :=
  ({ toFun := fun p ↦
        ⟨laurentAutMulEquivSemidirect k (Fin n) ⟨p.left, p.right.1⟩, by
          rw [laurentAutMulEquivSemidirect_apply, prop_isotropy_condition_An_mem_subgroup,
            laurentAutMatrixHom_laurentAut]; exact p.right.2⟩
     invFun := fun ⟨ρ, hρ⟩ ↦
        let q := (laurentAutMulEquivSemidirect k (Fin n)).symm ρ
        ⟨q.left, ⟨q.right, by
          have hq := (laurentAutMulEquivSemidirect k (Fin n)).apply_symm_apply ρ
          have hmat : laurentAutMatrixHom k (Fin n) ρ = q.right := by
            rw [← hq, laurentAutMulEquivSemidirect_apply, laurentAutMatrixHom_laurentAut]
          rw [← hmat]; exact (prop_isotropy_condition_An_mem_subgroup μ ρ).mp hρ⟩⟩
     left_inv := fun p ↦ by
        have h := (laurentAutMulEquivSemidirect k (Fin n)).symm_apply_apply ⟨p.left, p.right.1⟩
        cases p; dsimp only; congr 1
        · exact congrArg SemidirectProduct.left h
        · exact Subtype.ext (congrArg SemidirectProduct.right h)
     right_inv := fun ⟨ρ, _⟩ ↦ Subtype.ext
        ((laurentAutMulEquivSemidirect k (Fin n)).apply_symm_apply ρ)
     map_mul' := fun p q ↦ Subtype.ext <| by
        have hpair : (⟨(p * q).left, (p * q).right.1⟩ :
            (Fin n → kˣ) ⋊[laurentAutAction k (Fin n)] Matrix.GeneralLinearGroup (Fin n) ℤ) =
            ⟨p.left, p.right.1⟩ * ⟨q.left, q.right.1⟩ := by
          cases p; cases q; rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right]; congr 1
        change laurentAutMulEquivSemidirect k (Fin n) ⟨(p * q).left, (p * q).right.1⟩ = _
        rw [hpair, map_mul]; rfl } :
      ((Fin n → kˣ) ⋊[isotropyTorusAction μ] isotropyMatrixSubgroup μ) ≃*
        (laurentWeightedEulerDeriv k μ).autIsotropySubgroup).symm

/-- For `μ = 0`, both the isotropy matrix subgroup and the derivation isotropy subgroup are top. -/
theorem isotropySubgroup_zero_compatible :
    isotropyMatrixSubgroup (0 : Fin n → k) = ⊤ ∧
      (laurentWeightedEulerDeriv k (0 : Fin n → k)).autIsotropySubgroup = ⊤ :=
  ⟨isotropyMatrixSubgroup_zero, (isotropySubgroup_zero_weight k n).1⟩

/-- Full-rank specialization (`r = n`): when `weightRatRank μ = n`, the isotropy group is
isomorphic to the diagonal torus `(kˣ)ⁿ`. -/
noncomputable def isotropySubgroupEquivTorusOfFullRank [CharZero k] {μ : Fin n → k}
    (hr : weightRatRank μ = n) :
    (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ≃* (Fin n → kˣ) :=
  (MulEquiv.ofBijective (isotropyTorusEmbed μ)
    ⟨isotropyTorusEmbed_injective μ, fun ⟨ρ, hρ⟩ ↦ by
      have hM : laurentAutMatrixHom k (Fin n) ρ = 1 := Subgroup.mem_bot.mp
        (isotropyMatrixSubgroup_eq_bot_of_weightRatRank_eq hr ▸
          (prop_isotropy_condition_An_mem_subgroup μ ρ).mp hρ)
      refine ⟨laurentAutScale k (Fin n) ρ, Subtype.ext ?_⟩
      change laurentAut (laurentAutScale k (Fin n) ρ) 1 = ρ
      rw [← hM, ← eq_laurentAut_scale_matrix k (Fin n) ρ]⟩).symm

/-- When `μ` is linearly independent over `ℚ`, the isotropy group is isomorphic to `(kˣ)ⁿ`. -/
noncomputable def isotropySubgroupEquivTorusOfLinearIndependent [CharZero k] {μ : Fin n → k}
    (hμ : LinearIndependent ℚ μ) :
    (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ≃* (Fin n → kˣ) :=
  isotropySubgroupEquivTorusOfFullRank (weightRatRank_eq_of_linearIndependent hμ)

end GeneralSemidirect

section InfiniteDihedral

private def negOneGLFinOne : Matrix.GeneralLinearGroup (Fin 1) ℤ where
  val := -1
  inv := -1
  val_inv := by simp
  inv_val := by simp

private theorem gl_fin_one_eq_one_or_neg_one (C : Matrix.GeneralLinearGroup (Fin 1) ℤ) :
    C = 1 ∨ C = negOneGLFinOne := by
  have hunit : IsUnit (C.val 0 0) := by
    have hdet : IsUnit C.val.det := (Matrix.GeneralLinearGroup.det C).isUnit
    rwa [Matrix.det_fin_one] at hdet
  rcases Int.isUnit_iff.mp hunit with h1 | hm1
  · exact Or.inl <| Units.ext (by ext i j; fin_cases i; fin_cases j; simpa using h1)
  · exact Or.inr <| Units.ext (by
      ext i j; fin_cases i; fin_cases j; simpa [negOneGLFinOne] using hm1)

private def zmodZeroToInt (a : ZMod 0) : ℤ := a
private def intToZModZero (a : ℤ) : ZMod 0 := a

private theorem intToZModZero_add (a b : ℤ) :
    intToZModZero a + intToZModZero b = intToZModZero (a + b) := rfl

private theorem intToZModZero_sub (a b : ℤ) :
    intToZModZero a - intToZModZero b = intToZModZero (a - b) := rfl

private def finOneToDihedral (a : ℤ) (C : Matrix.GeneralLinearGroup (Fin 1) ℤ) :
    DihedralGroup 0 :=
  if C.val 0 0 = 1 then DihedralGroup.r (intToZModZero a)
  else DihedralGroup.sr (intToZModZero (-a))

private theorem finOneToDihedral_one (a : ℤ) :
    finOneToDihedral a 1 = DihedralGroup.r (intToZModZero a) := by simp [finOneToDihedral]

private theorem finOneToDihedral_negOne (a : ℤ) :
    finOneToDihedral a negOneGLFinOne = DihedralGroup.sr (intToZModZero (-a)) := by
  have h0 : negOneGLFinOne.val 0 0 ≠ 1 := by simp [negOneGLFinOne]
  simp [finOneToDihedral, h0]

/-- Explicit group isomorphism `M_{1 × 1}(ℤ) ⋊ GL_1(ℤ) ≃* DihedralGroup 0` identifying
`ℤ ⋊ {±1}` (with `-1` acting by negation) with the infinite dihedral group `D_∞`. -/
def semidirectFinOneEquivDihedralZero :
    Multiplicative (Matrix (Fin 1) (Fin 1) ℤ) ⋊[blockMatrixAction 1 1]
      Matrix.GeneralLinearGroup (Fin 1) ℤ ≃* DihedralGroup 0 where
  toFun p := finOneToDihedral (Multiplicative.toAdd p.left 0 0) p.right
  invFun
    | DihedralGroup.r a => ⟨Multiplicative.ofAdd (Matrix.of fun _ _ ↦ zmodZeroToInt a), 1⟩
    | DihedralGroup.sr a =>
        ⟨Multiplicative.ofAdd (Matrix.of fun _ _ ↦ -(zmodZeroToInt a)), negOneGLFinOne⟩
  left_inv
    | ⟨pL, pR⟩ => by
      rcases gl_fin_one_eq_one_or_neg_one pR with rfl | rfl
      · dsimp only
        rw [finOneToDihedral_one]
        exact SemidirectProduct.ext
          (Multiplicative.toAdd.injective (by ext i j; fin_cases i; fin_cases j; rfl)) rfl
      · dsimp only
        rw [finOneToDihedral_negOne]
        exact SemidirectProduct.ext
          (Multiplicative.toAdd.injective (by ext i j; fin_cases i; fin_cases j; exact neg_neg _))
          rfl
  right_inv
    | DihedralGroup.r a => by dsimp only; rw [finOneToDihedral_one]; rfl
    | DihedralGroup.sr a => by
        dsimp only
        rw [finOneToDihedral_negOne]
        exact congrArg DihedralGroup.sr (neg_neg (zmodZeroToInt a))
  map_mul'
    | ⟨pL, pR⟩, ⟨qL, qR⟩ => by
      have hleft : Multiplicative.toAdd (⟨pL, pR⟩ * ⟨qL, qR⟩ :
          Multiplicative (Matrix (Fin 1) (Fin 1) ℤ) ⋊[blockMatrixAction 1 1]
            Matrix.GeneralLinearGroup (Fin 1) ℤ).left 0 0 =
          Multiplicative.toAdd pL 0 0 + pR.val 0 0 * Multiplicative.toAdd qL 0 0 := by
        change (Multiplicative.toAdd pL + pR.val * Multiplicative.toAdd qL) 0 0 = _
        simp [Matrix.mul_apply]
      have hmm : negOneGLFinOne * negOneGLFinOne = 1 :=
        Units.ext (by change (-1 : Matrix (Fin 1) (Fin 1) ℤ) * (-1) = 1; simp)
      rcases gl_fin_one_eq_one_or_neg_one pR with rfl | rfl <;>
        rcases gl_fin_one_eq_one_or_neg_one qR with rfl | rfl <;>
        simp only [SemidirectProduct.mul_right, one_mul, mul_one, hmm, finOneToDihedral_one,
          finOneToDihedral_negOne, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
          DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, intToZModZero_add, intToZModZero_sub]
      · exact congrArg (DihedralGroup.r ∘ intToZModZero) (by rw [hleft]; simp)
      · exact congrArg (DihedralGroup.sr ∘ intToZModZero) (by rw [hleft]; simp; ring)
      · exact congrArg (DihedralGroup.sr ∘ intToZModZero)
          (by rw [hleft]; simp [negOneGLFinOne]; ring)
      · exact congrArg (DihedralGroup.r ∘ intToZModZero)
          (by rw [hleft]; simp [negOneGLFinOne]; ring)

/-- Rank-one planar specialization (`n = 2, r = 1`): when `weightRatRank μ = 1` in dimension two,
the isotropy matrix subgroup `G_μ` is isomorphic to the infinite dihedral group `D_∞`
(`DihedralGroup 0`). -/
noncomputable def isotropyMatrixSubgroupEquivDihedralZero {k : Type*} [Field k] [CharZero k]
    {μ : Fin 2 → k} (hr : weightRatRank μ = 1) :
    isotropyMatrixSubgroup μ ≃* DihedralGroup 0 := by
  let eMat :
      (Multiplicative (Matrix (Fin (2 - weightRatRank μ)) (Fin (weightRatRank μ)) ℤ) ⋊[
          blockMatrixAction (weightRatRank μ) (2 - weightRatRank μ)]
        Matrix.GeneralLinearGroup (Fin (2 - weightRatRank μ)) ℤ) ≃*
      (Multiplicative (Matrix (Fin 1) (Fin 1) ℤ) ⋊[blockMatrixAction 1 1]
        Matrix.GeneralLinearGroup (Fin 1) ℤ) := by rw [hr]
  exact (isotropyMatrixSubgroupEquivSemidirect μ).trans
    (eMat.trans semidirectFinOneEquivDihedralZero)

end InfiniteDihedral

end GroupStructure

/-! ### 3.6 Domain witnesses -/

section Witnesses

private theorem weightRatRank_eq_one_of_rat_ne_zero {n : ℕ} {μ : Fin n → ℚ} {i : Fin n}
    (h : μ i ≠ 0) : weightRatRank μ = 1 := by
  rw [weightRatRank_def, show Submodule.span ℚ (Set.range μ) = ⊤ from
    eq_top_iff.mpr fun x _ ↦ by
      rw [show x = (x * (μ i)⁻¹) • μ i by rw [smul_eq_mul]; field_simp [h]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
    finrank_top, Module.finrank_self]

/-- Concrete witness in dimension `n = 3` over `ℚ` with `μ = ![1, 2, 0]`:
`weightRatRank μ = 1`, `rank_ℤ L_μ = 2`, and `G_μ` contains non-diagonal unimodular matrices of
both determinants `+1` and `-1`. -/
theorem witness_finThree_rankOne_rat :
    let μ : Fin 3 → ℚ := ![1, 2, 0]
    let M₁ : Matrix.GeneralLinearGroup (Fin 3) ℤ :=
      ⟨![![-1, -4, 0], ![1, 3, 0], ![0, 0, 1]], ![![3, 4, 0], ![-1, -1, 0], ![0, 0, 1]],
        by ext i j; fin_cases i <;> fin_cases j <;> decide,
        by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
    let M₂ : Matrix.GeneralLinearGroup (Fin 3) ℤ :=
      ⟨![![1, 0, 0], ![0, 1, 0], ![1, 2, -1]], ![![1, 0, 0], ![0, 1, 0], ![1, 2, -1]],
        by ext i j; fin_cases i <;> fin_cases j <;> decide,
        by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
    weightRatRank μ = 1 ∧ Module.finrank ℤ (laurentWeightKernel ℚ μ) = 2 ∧
      M₁ ∈ isotropyMatrixSubgroup μ ∧ M₂ ∈ isotropyMatrixSubgroup μ ∧
      M₁.val.det = 1 ∧ M₂.val.det = -1 := by
  intro μ M₁ M₂
  have hrank : weightRatRank μ = 1 :=
    weightRatRank_eq_one_of_rat_ne_zero (i := 0) (by norm_num [μ])
  refine ⟨hrank, by rw [finrank_laurentWeightKernel, hrank], ?_, ?_, by decide, by decide⟩
  · rw [mem_isotropyMatrixSubgroup_iff_forall_sum]
    intro i; fin_cases i <;> norm_num [μ, M₁, Fin.sum_univ_three]
  · rw [mem_isotropyMatrixSubgroup_iff_forall_sum]
    intro i; fin_cases i <;> norm_num [μ, M₂, Fin.sum_univ_three]

/-- Concrete witness in dimension `n = 2` over `ℚ` with `μ = ![2, 3]` (`r = 1`):
`G_μ ≃* DihedralGroup 0` and `G_μ` contains both a determinant `-1` involution and a non-identity
determinant `+1` element. -/
theorem witness_finTwo_dihedral_rat :
    let μ : Fin 2 → ℚ := ![2, 3]
    let S := laurentAutFinTwoMat (-5) (-6) 4 5 (Or.inr rfl)
    let T := laurentAutFinTwoMat (-5) (-9) 4 7 (Or.inl rfl)
    weightRatRank μ = 1 ∧ Nonempty (isotropyMatrixSubgroup μ ≃* DihedralGroup 0) ∧
      S ∈ isotropyMatrixSubgroup μ ∧ T ∈ isotropyMatrixSubgroup μ ∧ S * S = 1 ∧ T ≠ 1 := by
  intro μ S T
  have hrank : weightRatRank μ = 1 :=
    weightRatRank_eq_one_of_rat_ne_zero (i := 0) (by norm_num [μ])
  refine ⟨hrank, ⟨isotropyMatrixSubgroupEquivDihedralZero hrank⟩, ?_, ?_, ?_, ?_⟩
  · rw [mem_isotropyMatrixSubgroup_iff_forall_sum]
    intro i; fin_cases i <;> norm_num [μ, S, Fin.sum_univ_two]
  · rw [mem_isotropyMatrixSubgroup_iff_forall_sum]
    intro i; fin_cases i <;> norm_num [μ, T, Fin.sum_univ_two]
  · apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h00 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) ℤ ↦ M.val 0 0) h
    simp [T] at h00

/-- Concrete witness for the rationally independent full-rank case (`n = 1`, `μ = ![1]` over `ℚ`):
`L_μ = ⊥`, `weightRatRank μ = 1`, and `G_μ = ⊥`. -/
theorem witness_finOne_independent_rat :
    let μ : Fin 1 → ℚ := ![1]
    LinearIndependent ℚ μ ∧ weightRatRank μ = 1 ∧
      laurentWeightKernel ℚ μ = ⊥ ∧ isotropyMatrixSubgroup μ = ⊥ := by
  intro μ
  have hli : LinearIndependent ℚ μ :=
    Fintype.linearIndependent_iff.mpr fun g hg i ↦ by fin_cases i; simpa [μ] using hg
  exact ⟨hli, weightRatRank_eq_of_linearIndependent hli,
    laurentWeightKernel_eq_bot_of_linearIndependent hli,
    isotropyMatrixSubgroup_eq_bot_of_weightRatRank_eq (weightRatRank_eq_of_linearIndependent hli)⟩

end Witnesses

end Papers.arxiv_2610_12777
end
