module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofía Garzón Mora, Christian Haase,
   "Containments of Tensor Network Varieties", arXiv:2601.19805v1,
   https://arxiv.org/abs/2601.19805. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2601_19805.Defs
public import TauCeti.LinearAlgebra.TensorProduct.Basic

import PaperLib.LinearAlgebra.TensorProduct.DualContraction
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Contraction

/-!
# Tensor Contractions, Flattening Ranks, and the Outer Description of TNS Varieties

This module formalizes the tensor contraction theory of Sections 2.2 and 2.4 of Sofía Garzón Mora
and Christian Haase, *Containments of Tensor Network Varieties* (`arXiv:2601.19805v1`): binary
tensor contractions, contraction subspaces ($V_1^* \mathbin{\llcorner} t \subseteq V_2$), transpose
rank equality, subset bipartition flattening ranks on $\bigotimes_{\ell \in L} V_\ell$, disjoint
union submultiplicativity, Proposition 2.7 (`mem_tns_iff_flatteningRank_le`), root-dimension
irrelevance, zero-coordinate vanishing, and the two-leaf matrix rank identity.

## Main declarations

* `Papers.arxiv_2601_19805.tensorContraction`, `Papers.arxiv_2601_19805.contractApply`,
  `Papers.arxiv_2601_19805.contractionSubspace`,
  `Papers.arxiv_2601_19805.finrank_contractionSubspace_comm`,
  `Papers.arxiv_2601_19805.mem_range_mapIncl_iff_contractionSubspace_le`.
* `Papers.arxiv_2601_19805.subsetContractionSubspace`, `Papers.arxiv_2601_19805.flatteningRank`,
  `Papers.arxiv_2601_19805.flatteningRank_compl`,
  `Papers.arxiv_2601_19805.flatteningRank_union_le_mul`,
  `Papers.arxiv_2601_19805.flatteningRank_iUnion_le_prod`.
* `Papers.arxiv_2601_19805.mem_tns_iff_flatteningRank_le`,
  `Papers.arxiv_2601_19805.mem_tns_iff_flatteningRank_le_of_ne_root`,
  `Papers.arxiv_2601_19805.tns_eq_scaleNetwork_min_of_card_two`.

## Source correspondence

* Section 2.2 (`main.tex` lines 387–394): `tns_eq_scaleNetwork_min_of_card_two`.
* Section 2.4 (`main.tex` lines 476–524, 605–616): `tensorContraction`, `contractApply`,
  `contractionSubspace`, `finrank_contractionSubspace_comm`, `subsetContractionSubspace`,
  `flatteningRank`, `flatteningRank_compl`, `flatteningRank_union_le_mul`,
  `flatteningRank_iUnion_le_prod`, `mem_tns_iff_flatteningRank_le`,
  `mem_tns_iff_flatteningRank_le_of_ne_root`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide notes.
-/

public section

namespace Papers.arxiv_2601_19805

open Function
open scoped TensorProduct

universe u u' v w w' w₁ w₂ w₃

/-! ### Contraction Map of Tensors and Transpose Rank Equality -/

section BinaryContraction

variable {𝕜 : Type v} [Field 𝕜] {V₁ : Type w₁} {V₂ : Type w₂}
  [AddCommGroup V₁] [Module 𝕜 V₁] [AddCommGroup V₂] [Module 𝕜 V₂]

variable (𝕜 V₁ V₂) in
/-- Contraction map of tensors `V₁* ⊗ (V₁ ⊗ V₂) →ₗ[𝕜] V₂` sending `g ⊗ₜ (v₁ ⊗ₜ v₂)` to `g v₁ • v₂`
(`main.tex` lines 476–483). -/
noncomputable def tensorContraction : Module.Dual 𝕜 V₁ ⊗[𝕜] (V₁ ⊗[𝕜] V₂) →ₗ[𝕜] V₂ :=
  TensorProduct.lift (LinearMap.compl₂ (LinearMap.tensorComponent (R := 𝕜) (M := V₂) (N := V₁))
    (TensorProduct.comm 𝕜 V₁ V₂).toLinearMap)

variable (𝕜 V₁ V₂) in
theorem tensorContraction_def : tensorContraction 𝕜 V₁ V₂ =
    TensorProduct.lift (LinearMap.compl₂ (LinearMap.tensorComponent (R := 𝕜) (M := V₂) (N := V₁))
      (TensorProduct.comm 𝕜 V₁ V₂).toLinearMap) := by rfl

theorem tensorContraction_tmul (g : Module.Dual 𝕜 V₁) (t : V₁ ⊗[𝕜] V₂) :
    tensorContraction 𝕜 V₁ V₂ (g ⊗ₜ[𝕜] t) =
      LinearMap.tensorComponent g (TensorProduct.comm 𝕜 V₁ V₂ t) := by simp [tensorContraction]

@[simp]
theorem tensorContraction_tmul_tmul (g : Module.Dual 𝕜 V₁) (v₁ : V₁) (v₂ : V₂) :
    tensorContraction 𝕜 V₁ V₂ (g ⊗ₜ[𝕜] (v₁ ⊗ₜ[𝕜] v₂)) = g v₁ • v₂ := by
  simp [tensorContraction_tmul]

variable (𝕜 V₁ V₂) in
/-- Contraction linear map `V₁* →ₗ[𝕜] V₂` sending `g ↦ g ⌞ t` (`main.tex` lines 485–490). -/
noncomputable def contractApply (t : V₁ ⊗[𝕜] V₂) : Module.Dual 𝕜 V₁ →ₗ[𝕜] V₂ :=
  tensorContraction 𝕜 V₁ V₂ ∘ₗ (TensorProduct.mk 𝕜 (Module.Dual 𝕜 V₁) (V₁ ⊗[𝕜] V₂)).flip t

variable (𝕜 V₁ V₂) in
theorem contractApply_def (t : V₁ ⊗[𝕜] V₂) : contractApply 𝕜 V₁ V₂ t =
    tensorContraction 𝕜 V₁ V₂ ∘ₗ (TensorProduct.mk 𝕜 (Module.Dual 𝕜 V₁) (V₁ ⊗[𝕜] V₂)).flip t := by
  rfl

@[simp]
theorem contractApply_apply (t : V₁ ⊗[𝕜] V₂) (g : Module.Dual 𝕜 V₁) :
    contractApply 𝕜 V₁ V₂ t g = tensorContraction 𝕜 V₁ V₂ (g ⊗ₜ[𝕜] t) := by rfl

variable (𝕜 V₁ V₂) in
/-- Contraction subspace `V₁* ⌞ t ⊆ V₂`, defined as `LinearMap.range (contractApply 𝕜 V₁ V₂ t)`
(`main.tex` lines 485–490). -/
noncomputable def contractionSubspace (t : V₁ ⊗[𝕜] V₂) : Submodule 𝕜 V₂ :=
  LinearMap.range (contractApply 𝕜 V₁ V₂ t)

variable (𝕜 V₁ V₂) in
theorem contractionSubspace_def (t : V₁ ⊗[𝕜] V₂) :
    contractionSubspace 𝕜 V₁ V₂ t = LinearMap.range (contractApply 𝕜 V₁ V₂ t) := by rfl

theorem mem_contractionSubspace_iff (t : V₁ ⊗[𝕜] V₂) (v₂ : V₂) :
    v₂ ∈ contractionSubspace 𝕜 V₁ V₂ t ↔ ∃ g : Module.Dual 𝕜 V₁, contractApply 𝕜 V₁ V₂ t g = v₂ :=
  LinearMap.mem_range

private theorem exists_fin_sum_tmul_eq (t : V₁ ⊗[𝕜] V₂) :
    ∃ (m : ℕ) (x : Fin m → V₁) (y : Fin m → V₂), t = ∑ i : Fin m, x i ⊗ₜ[𝕜] y i := by
  induction t using TensorProduct.inductionOn with
  | tmul v₁ v₂ => exact ⟨1, fun _ ↦ v₁, fun _ ↦ v₂, by simp⟩
  | add _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨m₁, x₁, y₁, rfl⟩; rcases ih₂ with ⟨m₂, x₂, y₂, rfl⟩
    exact ⟨m₁ + m₂, Fin.addCases x₁ x₂, Fin.addCases y₁ y₂, by rw [Fin.sum_univ_add]; simp⟩

private theorem contractionSubspace_sum_tmul_le_span {ι : Type*} [Fintype ι]
    (x : ι → V₁) (y : ι → V₂) :
    contractionSubspace 𝕜 V₁ V₂ (∑ i : ι, x i ⊗ₜ[𝕜] y i) ≤ Submodule.span 𝕜 (Set.range y) := by
  rintro _ ⟨g, rfl⟩; rw [contractApply_apply, TensorProduct.tmul_sum, map_sum]
  exact Submodule.sum_mem _ fun i _ ↦
    tensorContraction_tmul_tmul g (x i) (y i) ▸
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

variable (𝕜) in
private theorem finite_and_finrank_le_of_le {M : Type*} [AddCommGroup M]
    [Module 𝕜 M] {U S : Submodule 𝕜 M} [Module.Finite 𝕜 S] (hUS : U ≤ S) :
    Module.Finite 𝕜 U ∧ Module.finrank 𝕜 U ≤ Module.finrank 𝕜 S :=
  ⟨Module.Finite.of_injective (Submodule.inclusion hUS) (Submodule.inclusion_injective hUS),
    LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hUS)⟩

/-- Every contraction subspace `V₁* ⌞ t` is finite-dimensional over `𝕜`, even when `V₁` and `V₂`
are infinite-dimensional. -/
instance instFiniteContractionSubspace (t : V₁ ⊗[𝕜] V₂) :
    Module.Finite 𝕜 (contractionSubspace 𝕜 V₁ V₂ t) := by
  obtain ⟨m, x, y, rfl⟩ := exists_fin_sum_tmul_eq t
  have : Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range y)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range y)
  exact (finite_and_finrank_le_of_le 𝕜 (contractionSubspace_sum_tmul_le_span x y)).1

private theorem finrank_contractionSubspace_sum_tmul_le {ι : Type*} [Fintype ι]
    (x : ι → V₁) (y : ι → V₂) :
    Module.finrank 𝕜 (contractionSubspace 𝕜 V₁ V₂ (∑ i : ι, x i ⊗ₜ[𝕜] y i)) ≤ Fintype.card ι := by
  classical
  have : Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range y)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range y)
  have hle := (finite_and_finrank_le_of_le 𝕜 (contractionSubspace_sum_tmul_le_span x y)).2
  refine le_trans hle (le_trans (finrank_span_le_card (Set.range y)) ?_)
  rw [Set.toFinset_range]; exact Finset.card_image_le

/-- `Module.rank` of `contractionSubspace 𝕜 V₁ V₂ t` equals its `Module.finrank`. -/
theorem rank_contractionSubspace_eq_finrank (t : V₁ ⊗[𝕜] V₂) :
    Module.rank 𝕜 (contractionSubspace 𝕜 V₁ V₂ t) =
      (Module.finrank 𝕜 (contractionSubspace 𝕜 V₁ V₂ t) : Cardinal) :=
  (Module.finrank_eq_rank 𝕜 (contractionSubspace 𝕜 V₁ V₂ t)).symm

/-- Equivariance of `contractionSubspace` under `TensorProduct.congr e₁ e₂`. -/
theorem contractionSubspace_congr {W₁ : Type w'} {W₂ : Type w₃}
    [AddCommGroup W₁] [Module 𝕜 W₁] [AddCommGroup W₂] [Module 𝕜 W₂]
    (e₁ : V₁ ≃ₗ[𝕜] W₁) (e₂ : V₂ ≃ₗ[𝕜] W₂) (t : V₁ ⊗[𝕜] V₂) :
    contractionSubspace 𝕜 W₁ W₂ (TensorProduct.congr e₁ e₂ t) =
      (contractionSubspace 𝕜 V₁ V₂ t).map e₂.toLinearMap := by
  have hcomm : TensorProduct.comm 𝕜 W₁ W₂ (TensorProduct.congr e₁ e₂ t) =
      TensorProduct.map e₂.toLinearMap e₁.toLinearMap (TensorProduct.comm 𝕜 V₁ V₂ t) := by
    induction t using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add x y hx hy => simp [map_add, hx, hy]
  ext w₂; simp only [mem_contractionSubspace_iff, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨g', rfl⟩
    refine ⟨contractApply 𝕜 V₁ V₂ t (g' ∘ₗ e₁.toLinearMap), ⟨g' ∘ₗ e₁.toLinearMap, rfl⟩, ?_⟩
    rw [contractApply_apply, contractApply_apply, tensorContraction_tmul, tensorContraction_tmul,
      hcomm, LinearMap.tensorComponent_map]; rfl
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    have hcomp : (g ∘ₗ e₁.symm.toLinearMap) ∘ₗ e₁.toLinearMap = g := by ext x; simp
    refine ⟨g ∘ₗ e₁.symm.toLinearMap, ?_⟩
    rw [contractApply_apply, contractApply_apply, tensorContraction_tmul, tensorContraction_tmul,
      hcomm, LinearMap.tensorComponent_map, hcomp]; rfl

/-- Invariance of `Module.finrank` of `contractionSubspace` under `TensorProduct.congr`. -/
theorem finrank_contractionSubspace_congr {W₁ : Type w'} {W₂ : Type w₃}
    [AddCommGroup W₁] [Module 𝕜 W₁] [AddCommGroup W₂] [Module 𝕜 W₂]
    (e₁ : V₁ ≃ₗ[𝕜] W₁) (e₂ : V₂ ≃ₗ[𝕜] W₂) (t : V₁ ⊗[𝕜] V₂) :
    Module.finrank 𝕜 (contractionSubspace 𝕜 W₁ W₂ (TensorProduct.congr e₁ e₂ t)) =
      Module.finrank 𝕜 (contractionSubspace 𝕜 V₁ V₂ t) := by
  rw [contractionSubspace_congr]; exact e₂.finrank_map_eq _

/-- Subspace-tensor membership criterion: `t ∈ range (mapIncl U₁ U₂)` iff `V₂* ⌞ t ≤ U₁` and
`V₁* ⌞ t ≤ U₂`. -/
theorem mem_range_mapIncl_iff_contractionSubspace_le
    (U₁ : Submodule 𝕜 V₁) (U₂ : Submodule 𝕜 V₂) (t : V₁ ⊗[𝕜] V₂) :
    t ∈ LinearMap.range (TensorProduct.mapIncl U₁ U₂) ↔
      contractionSubspace 𝕜 V₂ V₁ (TensorProduct.comm 𝕜 V₁ V₂ t) ≤ U₁ ∧
        contractionSubspace 𝕜 V₁ V₂ t ≤ U₂ := by
  constructor
  · rintro ⟨w, rfl⟩; refine ⟨?_, ?_⟩
    · rintro _ ⟨h, rfl⟩
      rw [contractApply_apply, tensorContraction_tmul, TensorProduct.comm_comm,
        TensorProduct.mapIncl, LinearMap.tensorComponent_map]
      exact (LinearMap.tensorComponent (h ∘ₗ U₂.subtype) w).2
    · rintro _ ⟨g, rfl⟩
      have hcomm : TensorProduct.comm 𝕜 V₁ V₂ (TensorProduct.mapIncl U₁ U₂ w) =
          TensorProduct.map U₂.subtype U₁.subtype (TensorProduct.comm 𝕜 U₁ U₂ w) := by
        induction w using TensorProduct.inductionOn with
        | tmul x y => rfl
        | add x y hx hy => simp [map_add, hx, hy]
      rw [contractApply_apply, tensorContraction_tmul, hcomm, LinearMap.tensorComponent_map]
      exact (LinearMap.tensorComponent (g ∘ₗ U₁.subtype) (TensorProduct.comm 𝕜 U₁ U₂ w)).2
  · rintro ⟨h₁, h₂⟩
    let b₁ := Module.Basis.ofVectorSpace 𝕜 V₁
    let b₂ := Module.Basis.ofVectorSpace 𝕜 V₂
    have htfae := (TensorProduct.tfae_mem_range_mapIncl U₁ U₂ b₁ b₂ t).out 1 4
    rw [htfae]
    refine ⟨fun j ↦ h₁ ⟨b₂.coord j, ?_⟩, fun i ↦ h₂ ⟨b₁.coord i, ?_⟩⟩
    · rw [contractApply_apply, tensorContraction_tmul, TensorProduct.comm_comm]
    · rw [contractApply_apply, tensorContraction_tmul]

/-- Left-contraction criterion for membership in `LinearMap.range (U₂.subtype.lTensor V₁)`. -/
theorem mem_range_lTensor_subtype_iff_contractionSubspace_le
    (U₂ : Submodule 𝕜 V₂) (t : V₁ ⊗[𝕜] V₂) :
    t ∈ LinearMap.range (U₂.subtype.lTensor V₁) ↔ contractionSubspace 𝕜 V₁ V₂ t ≤ U₂ := by
  have hcomp : U₂.subtype.lTensor V₁ ∘ₗ (Submodule.topEquiv.rTensor U₂).toLinearMap =
      TensorProduct.mapIncl (⊤ : Submodule 𝕜 V₁) U₂ := by ext x y; rfl
  rw [← LinearMap.range_comp_of_range_eq_top (U₂.subtype.lTensor V₁)
    (LinearMap.range_eq_top.mpr (Submodule.topEquiv.rTensor U₂).surjective), hcomp,
    mem_range_mapIncl_iff_contractionSubspace_le]; simp

private theorem finrank_contractionSubspace_comm_le (t : V₁ ⊗[𝕜] V₂) :
    Module.finrank 𝕜 (contractionSubspace 𝕜 V₂ V₁ (TensorProduct.comm 𝕜 V₁ V₂ t)) ≤
      Module.finrank 𝕜 (contractionSubspace 𝕜 V₁ V₂ t) := by
  let U₂ := contractionSubspace 𝕜 V₁ V₂ t
  let b : Module.Basis (Fin (Module.finrank 𝕜 U₂)) 𝕜 U₂ := Module.finBasis 𝕜 U₂
  obtain ⟨w, hw⟩ :=
    (mem_range_lTensor_subtype_iff_contractionSubspace_le U₂ t).mpr (le_rfl : U₂ ≤ U₂)
  have hw_exp : ∑ j, LinearMap.tensorComponent (b.coord j) w ⊗ₜ[𝕜] b j = w :=
    LinearMap.sum_tensorComponent_tmul b b.coord (fun u ↦ by simp [b.sum_repr]) w
  have ht_exp : TensorProduct.comm 𝕜 V₁ V₂ t =
      ∑ j, (b j : V₂) ⊗ₜ[𝕜] LinearMap.tensorComponent (b.coord j) w := by
    calc TensorProduct.comm 𝕜 V₁ V₂ t
        = TensorProduct.comm 𝕜 V₁ V₂ (U₂.subtype.lTensor V₁
            (∑ j, LinearMap.tensorComponent (b.coord j) w ⊗ₜ[𝕜] b j)) := by rw [hw_exp, hw]
      _ = ∑ j, (b j : V₂) ⊗ₜ[𝕜] LinearMap.tensorComponent (b.coord j) w := by simp [map_sum]
  rw [ht_exp]
  simpa [U₂] using finrank_contractionSubspace_sum_tmul_le (fun j ↦ (b j : V₂))
    (fun j ↦ LinearMap.tensorComponent (b.coord j) w)

/-- Transpose rank equality (`main.tex` lines 493–498, 509–516): `V₁* ⌞ t` and `V₂* ⌞ (comm t)`
have the same dimension. -/
theorem finrank_contractionSubspace_comm (t : V₁ ⊗[𝕜] V₂) :
    Module.finrank 𝕜 (contractionSubspace 𝕜 V₁ V₂ t) =
      Module.finrank 𝕜 (contractionSubspace 𝕜 V₂ V₁ (TensorProduct.comm 𝕜 V₁ V₂ t)) := by
  refine le_antisymm ?_ (finrank_contractionSubspace_comm_le t)
  have h := finrank_contractionSubspace_comm_le (TensorProduct.comm 𝕜 V₁ V₂ t)
  rwa [TensorProduct.comm_comm] at h

/-- A tensor `t : V₁ ⊗[𝕜] V₂` has trivial contraction subspace `V₁* ⌞ t = ⊥` iff `t = 0`. -/
@[simp]
theorem contractionSubspace_eq_bot_iff (t : V₁ ⊗[𝕜] V₂) :
    contractionSubspace 𝕜 V₁ V₂ t = ⊥ ↔ t = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, contractionSubspace, contractApply]⟩
  obtain ⟨w, rfl⟩ := (mem_range_lTensor_subtype_iff_contractionSubspace_le ⊥ t).mpr h.le
  have hzero : ((⊥ : Submodule 𝕜 V₂).subtype).lTensor V₁ = 0 := by
    ext x y; simp [(Submodule.mem_bot 𝕜).mp y.2]
  simp [hzero]

end BinaryContraction

/-- `Cardinal`-valued `Module.rank` form of transpose rank equality. -/
theorem rank_contractionSubspace_comm {𝕜 : Type v} [Field 𝕜] {V₁ V₂ : Type w}
    [AddCommGroup V₁] [Module 𝕜 V₁] [AddCommGroup V₂] [Module 𝕜 V₂] (t : V₁ ⊗[𝕜] V₂) :
    Module.rank 𝕜 (contractionSubspace 𝕜 V₁ V₂ t) =
      Module.rank 𝕜 (contractionSubspace 𝕜 V₂ V₁ (TensorProduct.comm 𝕜 V₁ V₂ t)) := by
  rw [rank_contractionSubspace_eq_finrank, rank_contractionSubspace_eq_finrank,
    finrank_contractionSubspace_comm]

private theorem tensorComponent_tensorComponent_eq_assoc {𝕜 : Type v} [Field 𝕜]
    {M₁ : Type w₁} {M₂ : Type w₂} {M₃ : Type w₃}
    [AddCommGroup M₁] [Module 𝕜 M₁] [AddCommGroup M₂] [Module 𝕜 M₂] [AddCommGroup M₃] [Module 𝕜 M₃]
    (β : Module.Dual 𝕜 M₂) (γ : Module.Dual 𝕜 M₃) (u : (M₁ ⊗[𝕜] M₂) ⊗[𝕜] M₃) :
    LinearMap.tensorComponent β (LinearMap.tensorComponent γ u) =
      LinearMap.tensorComponent (TensorProduct.dualDistrib 𝕜 M₂ M₃ (β ⊗ₜ[𝕜] γ))
        (TensorProduct.assoc 𝕜 M₁ M₂ M₃ u) := by
  induction u using TensorProduct.inductionOn with
  | tmul xy m₃ =>
    induction xy using TensorProduct.inductionOn with
    | tmul m₁ m₂ =>
      simp only [LinearMap.tensorComponent_tmul, map_smul, TensorProduct.assoc_tmul,
        TensorProduct.dualDistrib_apply, smul_smul, mul_comm]
    | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hx, hy]
  | add x y hx hy => simp [map_add, hx, hy]

private theorem contractionSubspace_three_le_range_mapIncl {𝕜 : Type v} [Field 𝕜]
    {M₁ : Type w₁} {M₂ : Type w₂} {M₃ : Type w₃}
    [AddCommGroup M₁] [Module 𝕜 M₁] [AddCommGroup M₂] [Module 𝕜 M₂] [AddCommGroup M₃] [Module 𝕜 M₃]
    (u : (M₁ ⊗[𝕜] M₂) ⊗[𝕜] M₃) :
    contractionSubspace 𝕜 M₃ (M₁ ⊗[𝕜] M₂) (TensorProduct.comm 𝕜 (M₁ ⊗[𝕜] M₂) M₃ u) ≤
      LinearMap.range (TensorProduct.mapIncl
        (contractionSubspace 𝕜 (M₂ ⊗[𝕜] M₃) M₁
          (TensorProduct.comm 𝕜 M₁ (M₂ ⊗[𝕜] M₃) (TensorProduct.assoc 𝕜 M₁ M₂ M₃ u)))
        (contractionSubspace 𝕜 (M₁ ⊗[𝕜] M₃) M₂
          (TensorProduct.comm 𝕜 M₂ (M₁ ⊗[𝕜] M₃)
            (TensorProduct.assoc 𝕜 M₂ M₁ M₃
              ((TensorProduct.comm 𝕜 M₁ M₂).toLinearMap.rTensor M₃ u))))) := by
  rintro _ ⟨γ, rfl⟩
  rw [contractApply_apply, tensorContraction_tmul, TensorProduct.comm_comm,
    mem_range_mapIncl_iff_contractionSubspace_le]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨β, rfl⟩
    rw [contractApply_apply, tensorContraction_tmul, TensorProduct.comm_comm,
      tensorComponent_tensorComponent_eq_assoc]
    exact ⟨TensorProduct.dualDistrib 𝕜 M₂ M₃ (β ⊗ₜ[𝕜] γ), by
      rw [contractApply_apply, tensorContraction_tmul, TensorProduct.comm_comm]⟩
  · rintro _ ⟨α, rfl⟩
    have hcomm : TensorProduct.comm 𝕜 M₁ M₂ (LinearMap.tensorComponent γ u) =
        LinearMap.tensorComponent γ ((TensorProduct.comm 𝕜 M₁ M₂).toLinearMap.rTensor M₃ u) :=
      (LinearMap.tensorComponent_rTensor γ (TensorProduct.comm 𝕜 M₁ M₂).toLinearMap u).symm
    rw [contractApply_apply, tensorContraction_tmul, hcomm,
      tensorComponent_tensorComponent_eq_assoc]
    exact ⟨TensorProduct.dualDistrib 𝕜 M₁ M₃ (α ⊗ₜ[𝕜] γ), by
      rw [contractApply_apply, tensorContraction_tmul, TensorProduct.comm_comm]⟩

/-! ### Subset Bipartition Contractions and Flattening Ranks -/

section SubsetFlattening

variable {𝕜 : Type v} [Field 𝕜] {L : Type u}
  {V : L → Type w} [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]

variable (𝕜 V) in
/-- Subset contraction subspace $(\bigotimes_{\ell \in S} V_\ell)^* \mathbin{\llcorner} t \subseteq
\bigotimes_{\ell \in S^c} V_\ell$ associated to `S ⊆ L` (`main.tex` lines 508–520). -/
noncomputable def subsetContractionSubspace (S : Set L) (t : ⨂[𝕜] ℓ : L, V ℓ) :
    Submodule 𝕜 (⨂[𝕜] ℓ : (Sᶜ : Set L), V ℓ.1) :=
  contractionSubspace 𝕜 (⨂[𝕜] ℓ : S, V ℓ.1) (⨂[𝕜] ℓ : (Sᶜ : Set L), V ℓ.1)
    ((@PiTensorProduct.subsetInsertEquiv 𝕜 _ L V _ _ S (Classical.decPred (· ∈ S))).symm t)

variable (𝕜 V) in
theorem subsetContractionSubspace_def (S : Set L) [DecidablePred (· ∈ S)] (t : ⨂[𝕜] ℓ : L, V ℓ) :
    subsetContractionSubspace 𝕜 V S t =
      contractionSubspace 𝕜 (⨂[𝕜] ℓ : S, V ℓ.1) (⨂[𝕜] ℓ : (Sᶜ : Set L), V ℓ.1)
        ((PiTensorProduct.subsetInsertEquiv 𝕜 V S).symm t) := by
  have hdec : Classical.decPred (· ∈ S) = ‹DecidablePred (· ∈ S)› := Subsingleton.elim _ _
  unfold subsetContractionSubspace; rw [hdec]

/-- Every subset contraction subspace `(⨂_{\ell ∈ S} V_\ell)^* ⌞ t` is finite-dimensional over
`𝕜`, even when the leaf spaces `V ℓ` are infinite-dimensional. -/
instance instFiniteSubsetContractionSubspace (S : Set L) (t : ⨂[𝕜] ℓ : L, V ℓ) :
    Module.Finite 𝕜 (subsetContractionSubspace 𝕜 V S t) := by
  classical rw [subsetContractionSubspace_def]; infer_instance

variable (𝕜 V) in
/-- Flattening rank $\dim((\bigotimes_{\ell \in S} V_\ell)^* \mathbin{\llcorner} t)$ of `t` with
respect to `(S | Sᶜ)` (`main.tex` lines 508–520). -/
noncomputable def flatteningRank (S : Set L) (t : ⨂[𝕜] ℓ : L, V ℓ) : ℕ :=
  Module.finrank 𝕜 (subsetContractionSubspace 𝕜 V S t)

variable (𝕜 V) in
theorem flatteningRank_def (S : Set L) (t : ⨂[𝕜] ℓ : L, V ℓ) :
    flatteningRank 𝕜 V S t = Module.finrank 𝕜 (subsetContractionSubspace 𝕜 V S t) := by rfl

variable (𝕜 V) in
theorem rank_subsetContractionSubspace_eq_flatteningRank (S : Set L) (t : ⨂[𝕜] ℓ : L, V ℓ) :
    Module.rank 𝕜 (subsetContractionSubspace 𝕜 V S t) = (flatteningRank 𝕜 V S t : Cardinal) := by
  classical rw [flatteningRank_def, subsetContractionSubspace_def]
  exact rank_contractionSubspace_eq_finrank _

/-- Complement symmetry of flattening rank (`main.tex` lines 509–516). -/
@[simp]
theorem flatteningRank_compl (S : Set L) (t : ⨂[𝕜] ℓ : L, V ℓ) :
    flatteningRank 𝕜 V Sᶜ t = flatteningRank 𝕜 V S t := by
  classical
  rw [flatteningRank_def, flatteningRank_def, subsetContractionSubspace_def,
    subsetContractionSubspace_def]
  let eCC : (Sᶜᶜ : Set L) ≃ S :=
    ⟨fun x ↦ ⟨x.1, not_not.mp x.2⟩, fun x ↦ ⟨x.1, not_not.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let bCC : (⨂[𝕜] ℓ : S, V ℓ.1) ≃ₗ[𝕜] (⨂[𝕜] ℓ : (Sᶜᶜ : Set L), V ℓ.1) :=
    PiTensorProduct.braidCongr 𝕜 _ _ eCC (fun _ ↦ LinearEquiv.refl 𝕜 _)
  have hrel : (PiTensorProduct.subsetInsertEquiv 𝕜 V Sᶜ).symm t =
      TensorProduct.congr (LinearEquiv.refl 𝕜 _) bCC
        (TensorProduct.comm 𝕜 _ _ ((PiTensorProduct.subsetInsertEquiv 𝕜 V S).symm t)) :=
    t.induction_on (fun r m ↦ by simp [map_smul, bCC, eCC])
      (fun x y hx hy ↦ by simp [map_add, hx, hy])
  rw [hrel, finrank_contractionSubspace_congr, ← finrank_contractionSubspace_comm]

/-- For every subset `S ⊆ L`, `flatteningRank 𝕜 V S t = 0` iff `t = 0`. -/
@[simp]
theorem flatteningRank_eq_zero_iff (S : Set L) (t : ⨂[𝕜] ℓ : L, V ℓ) :
    flatteningRank 𝕜 V S t = 0 ↔ t = 0 := by
  classical
  rw [flatteningRank_def, Submodule.finrank_eq_zero, subsetContractionSubspace_def,
    contractionSubspace_eq_bot_iff, (PiTensorProduct.subsetInsertEquiv 𝕜 V S).symm.map_eq_zero_iff]

variable (𝕜 V) in
private noncomputable def emptySubsetEquiv {E : Set L} (hE : ∀ ℓ, ℓ ∉ E) :
    (⨂[𝕜] ℓ : E, V ℓ.1) ≃ₗ[𝕜] 𝕜 :=
  let e : (∅ : Set L) ≃ E :=
    ⟨fun x ↦ False.elim x.2, fun x ↦ False.elim (hE x.1 x.2),
      fun x ↦ False.elim x.2, fun x ↦ False.elim (hE x.1 x.2)⟩
  (PiTensorProduct.braidCongr 𝕜 (fun ℓ : E ↦ V ℓ.1) (fun ℓ : (∅ : Set L) ↦ V ℓ.1)
    e (fun x ↦ False.elim x.2)).trans (PiTensorProduct.isEmptyEquiv (∅ : Set L))

/-- At `S = Set.univ`, the flattening rank is at most `1` (`main.tex` lines 522–524). -/
theorem flatteningRank_univ_le_one (t : ⨂[𝕜] ℓ : L, V ℓ) : flatteningRank 𝕜 V Set.univ t ≤ 1 := by
  let eEmpty := emptySubsetEquiv 𝕜 V (E := Set.univᶜ) (fun _ h ↦ h trivial)
  have htop : Module.Finite 𝕜 (⊤ : Submodule 𝕜 (⨂[𝕜] ℓ : (Set.univᶜ : Set L), V ℓ.1)) :=
    Module.Finite.equiv (Submodule.topEquiv.trans eEmpty).symm
  have hle := (@finite_and_finrank_le_of_le 𝕜 _ _ _ _
    (subsetContractionSubspace 𝕜 V Set.univ t) ⊤ htop le_top).2
  rwa [(Submodule.topEquiv.trans eEmpty).finrank_eq, Module.finrank_self] at hle

/-- At `S = ∅`, the flattening rank is at most `1`. -/
theorem flatteningRank_empty_le_one (t : ⨂[𝕜] ℓ : L, V ℓ) : flatteningRank 𝕜 V ∅ t ≤ 1 := by
  rw [← flatteningRank_compl, Set.compl_empty]; exact flatteningRank_univ_le_one t

theorem flatteningRank_empty_eq_zero_iff (t : ⨂[𝕜] ℓ : L, V ℓ) :
    flatteningRank 𝕜 V ∅ t = 0 ↔ t = 0 :=
  flatteningRank_eq_zero_iff ∅ t

theorem flatteningRank_empty_eq_one_iff (t : ⨂[𝕜] ℓ : L, V ℓ) :
    flatteningRank 𝕜 V ∅ t = 1 ↔ t ≠ 0 := by
  by_cases ht : t = 0
  · subst ht; simp [(flatteningRank_eq_zero_iff ∅ 0).mpr rfl]
  · have hle := flatteningRank_empty_le_one t
    have hne : flatteningRank 𝕜 V ∅ t ≠ 0 := mt (flatteningRank_empty_eq_zero_iff t).mp ht
    exact iff_of_true (by omega) ht

private theorem right_union_compl_eq {P Q R : Set L} (hPQ : Disjoint P Q) (hPQR : P ∪ Q = R) :
    Disjoint Q Rᶜ ∧ Q ∪ Rᶜ = Pᶜ := by
  refine ⟨Disjoint.mono_left (hPQR ▸ Set.subset_union_right) disjoint_compl_right, ?_⟩
  ext x; simp only [← hPQR, Set.mem_union, Set.mem_compl_iff]
  exact ⟨fun h hp ↦ h.elim (Set.disjoint_left.mp hPQ hp) (fun hn ↦ hn (Or.inl hp)),
    fun hnp ↦ (Classical.em (x ∈ Q)).elim Or.inl (fun hq ↦ Or.inr (by simp [hnp, hq]))⟩

variable (𝕜 V) in
private noncomputable def disjointSplitEquiv {P Q R : Set L} (hPQ : Disjoint P Q)
    (hPQR : P ∪ Q = R) :
    (⨂[𝕜] ℓ : P, V ℓ.1) ⊗[𝕜] (⨂[𝕜] ℓ : Q, V ℓ.1) ≃ₗ[𝕜] ⨂[𝕜] ℓ : R, V ℓ.1 := by
  classical
  let SP : Set R := {x | x.1 ∈ P}
  let eL : P ≃ SP :=
    ⟨fun x ↦ ⟨⟨x.1, hPQR ▸ Or.inl x.2⟩, x.2⟩, fun x ↦ ⟨x.1.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eR : Q ≃ (SPᶜ : Set R) :=
    ⟨fun x ↦ ⟨⟨x.1, hPQR ▸ Or.inr x.2⟩, Set.disjoint_right.mp hPQ x.2⟩,
      fun x ↦ ⟨x.1.1, (hPQR.symm.subset x.1.2).resolve_left x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (TensorProduct.congr
      (PiTensorProduct.braidCongr 𝕜 _ _ eL.symm (fun _ ↦ LinearEquiv.refl 𝕜 _))
      (PiTensorProduct.braidCongr 𝕜 _ _ eR.symm (fun _ ↦ LinearEquiv.refl 𝕜 _))).trans
    (PiTensorProduct.subsetInsertEquiv 𝕜 (fun x : R ↦ V x.1) SP)

private theorem disjointSplitEquiv_symm_tprod {P Q R : Set L} (hPQ : Disjoint P Q)
    (hPQR : P ∪ Q = R) (m : ∀ ℓ : L, V ℓ) :
    (disjointSplitEquiv 𝕜 V hPQ hPQR).symm (⨂ₜ[𝕜] ℓ : R, m ℓ.1) =
      (⨂ₜ[𝕜] ℓ : P, m ℓ.1) ⊗ₜ[𝕜] (⨂ₜ[𝕜] ℓ : Q, m ℓ.1) := by
  apply (disjointSplitEquiv 𝕜 V hPQ hPQR).injective; rw [LinearEquiv.apply_symm_apply]
  classical
  simp only [disjointSplitEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    PiTensorProduct.braidCongr_tprod, LinearEquiv.refl_apply,
    PiTensorProduct.subsetInsertEquiv_tmul_tprod]
  congr 1; funext ⟨ℓ, _⟩; by_cases h : ℓ ∈ P <;> simp [h]

private theorem disjointSplitEquiv_tmul_tprod {P Q R : Set L} (hPQ : Disjoint P Q)
    (hPQR : P ∪ Q = R) (m : ∀ ℓ : L, V ℓ) :
    disjointSplitEquiv 𝕜 V hPQ hPQR ((⨂ₜ[𝕜] ℓ : P, m ℓ.1) ⊗ₜ[𝕜] (⨂ₜ[𝕜] ℓ : Q, m ℓ.1)) =
      ⨂ₜ[𝕜] ℓ : R, m ℓ.1 := by
  rw [← disjointSplitEquiv_symm_tprod hPQ hPQR m, LinearEquiv.apply_symm_apply]

variable (𝕜 V) in
private noncomputable def rightSubsetContractionSubspace (S : Set L) (t : ⨂[𝕜] ℓ : L, V ℓ) :
    Submodule 𝕜 (⨂[𝕜] ℓ : S, V ℓ.1) :=
  contractionSubspace 𝕜 (⨂[𝕜] ℓ : (Sᶜ : Set L), V ℓ.1) (⨂[𝕜] ℓ : S, V ℓ.1)
    (TensorProduct.comm 𝕜 _ _
      ((@PiTensorProduct.subsetInsertEquiv 𝕜 _ L V _ _ S (Classical.decPred (· ∈ S))).symm t))

private instance instFiniteRightSubsetContractionSubspace (S : Set L) (t : ⨂[𝕜] ℓ : L, V ℓ) :
    Module.Finite 𝕜 (rightSubsetContractionSubspace 𝕜 V S t) := by
  unfold rightSubsetContractionSubspace; infer_instance

private theorem rightSubsetContractionSubspace_def (S : Set L) [DecidablePred (· ∈ S)]
    (t : ⨂[𝕜] ℓ : L, V ℓ) :
    rightSubsetContractionSubspace 𝕜 V S t =
      contractionSubspace 𝕜 (⨂[𝕜] ℓ : (Sᶜ : Set L), V ℓ.1) (⨂[𝕜] ℓ : S, V ℓ.1)
        (TensorProduct.comm 𝕜 _ _ ((PiTensorProduct.subsetInsertEquiv 𝕜 V S).symm t)) := by
  have hdec : Classical.decPred (· ∈ S) = ‹DecidablePred (· ∈ S)› := Subsingleton.elim _ _
  unfold rightSubsetContractionSubspace; rw [hdec]

private theorem finrank_rightSubsetContractionSubspace (S : Set L) (t : ⨂[𝕜] ℓ : L, V ℓ) :
    Module.finrank 𝕜 (rightSubsetContractionSubspace 𝕜 V S t) = flatteningRank 𝕜 V S t := by
  classical
  rw [rightSubsetContractionSubspace_def, ← finrank_contractionSubspace_comm, flatteningRank_def,
    subsetContractionSubspace_def]

private theorem rightSubsetContractionSubspace_le_map_range_mapIncl
    {P Q R : Set L} (hPQ : Disjoint P Q) (hPQR : P ∪ Q = R)
    (ePQ : (⨂[𝕜] ℓ : P, V ℓ.1) ⊗[𝕜] (⨂[𝕜] ℓ : Q, V ℓ.1) ≃ₗ[𝕜] ⨂[𝕜] ℓ : R, V ℓ.1)
    (hePQ : ∀ m : ∀ ℓ : L, V ℓ,
      ePQ.symm (⨂ₜ[𝕜] ℓ : R, m ℓ.1) = (⨂ₜ[𝕜] ℓ : P, m ℓ.1) ⊗ₜ[𝕜] (⨂ₜ[𝕜] ℓ : Q, m ℓ.1))
    (t : ⨂[𝕜] ℓ : L, V ℓ) :
    rightSubsetContractionSubspace 𝕜 V R t ≤
      (LinearMap.range (TensorProduct.mapIncl
        (rightSubsetContractionSubspace 𝕜 V P t)
        (rightSubsetContractionSubspace 𝕜 V Q t))).map ePQ.toLinearMap := by
  classical
  rw [rightSubsetContractionSubspace_def, rightSubsetContractionSubspace_def,
    rightSubsetContractionSubspace_def]
  obtain ⟨hQRC, hQRC_eq⟩ := right_union_compl_eq hPQ hPQR
  obtain ⟨hPRC, hPRC_eq⟩ := right_union_compl_eq hPQ.symm (Set.union_comm P Q ▸ hPQR)
  let eQR := disjointSplitEquiv 𝕜 V hQRC hQRC_eq
  let ePR := disjointSplitEquiv 𝕜 V hPRC hPRC_eq
  let uOf : (⨂[𝕜] ℓ : L, V ℓ) →ₗ[𝕜]
      ((⨂[𝕜] ℓ : P, V ℓ.1) ⊗[𝕜] (⨂[𝕜] ℓ : Q, V ℓ.1)) ⊗[𝕜] (⨂[𝕜] ℓ : (Rᶜ : Set L), V ℓ.1) :=
    ePQ.symm.toLinearMap.rTensor _ ∘ₗ (PiTensorProduct.subsetInsertEquiv 𝕜 V R).symm.toLinearMap
  let vP : (⨂[𝕜] ℓ : L, V ℓ) →ₗ[𝕜] _ :=
    (TensorProduct.comm 𝕜 _ _).toLinearMap ∘ₗ
      (TensorProduct.assoc 𝕜 _ _ _).toLinearMap ∘ₗ uOf
  let vQ : (⨂[𝕜] ℓ : L, V ℓ) →ₗ[𝕜] _ :=
    (TensorProduct.comm 𝕜 _ _).toLinearMap ∘ₗ
      (TensorProduct.assoc 𝕜 _ _ _).toLinearMap ∘ₗ
      (TensorProduct.comm 𝕜 _ _).toLinearMap.rTensor _ ∘ₗ uOf
  have huP : TensorProduct.comm 𝕜 _ _ ((PiTensorProduct.subsetInsertEquiv 𝕜 V P).symm t) =
      TensorProduct.congr eQR (LinearEquiv.refl 𝕜 _) (vP t) :=
    t.induction_on
      (fun r m ↦ by simp [vP, uOf, eQR, map_smul, hePQ, disjointSplitEquiv_tmul_tprod])
      (fun x y hx hy ↦ by simp [map_add, hx, hy])
  have huQ : TensorProduct.comm 𝕜 _ _ ((PiTensorProduct.subsetInsertEquiv 𝕜 V Q).symm t) =
      TensorProduct.congr ePR (LinearEquiv.refl 𝕜 _) (vQ t) :=
    t.induction_on
      (fun r m ↦ by simp [vQ, uOf, ePR, map_smul, hePQ, disjointSplitEquiv_tmul_tprod])
      (fun x y hx hy ↦ by simp [map_add, hx, hy])
  have hSP : contractionSubspace 𝕜 _ _ (vP t) = contractionSubspace 𝕜 _ _
      (TensorProduct.comm 𝕜 _ _ ((PiTensorProduct.subsetInsertEquiv 𝕜 V P).symm t)) := by
    simpa using (contractionSubspace_congr eQR (LinearEquiv.refl 𝕜 _) (vP t)).symm.trans
      (congrArg (contractionSubspace 𝕜 _ _) huP.symm)
  have hSQ : contractionSubspace 𝕜 _ _ (vQ t) = contractionSubspace 𝕜 _ _
      (TensorProduct.comm 𝕜 _ _ ((PiTensorProduct.subsetInsertEquiv 𝕜 V Q).symm t)) := by
    simpa using (contractionSubspace_congr ePR (LinearEquiv.refl 𝕜 _) (vQ t)).symm.trans
      (congrArg (contractionSubspace 𝕜 _ _) huQ.symm)
  rintro _ ⟨γ, rfl⟩
  have hmem := contractionSubspace_three_le_range_mapIncl (uOf t) ⟨γ, rfl⟩
  rw [show contractionSubspace 𝕜 _ _ (TensorProduct.comm 𝕜 _ _ (TensorProduct.assoc 𝕜 _ _ _
    (uOf t))) = _ from hSP, show contractionSubspace 𝕜 _ _ (TensorProduct.comm 𝕜 _ _
    (TensorProduct.assoc 𝕜 _ _ _ ((TensorProduct.comm 𝕜 _ _).toLinearMap.rTensor _ (uOf t)))) = _
    from hSQ] at hmem
  refine Submodule.mem_map.mpr
    ⟨contractApply 𝕜 _ _ (TensorProduct.comm 𝕜 _ _ (uOf t)) γ, hmem, ?_⟩
  apply ePQ.symm.injective
  have hr := (LinearMap.tensorComponent_rTensor γ ePQ.symm.toLinearMap
    ((PiTensorProduct.subsetInsertEquiv 𝕜 V R).symm t)).symm
  simp [uOf, contractApply_apply, tensorContraction_tmul, ← hr]

/-- Binary disjoint-union submultiplicativity of flattening rank (`main.tex` lines 605–616). -/
theorem flatteningRank_union_le_mul {A B : Set L} (hAB : Disjoint A B) (t : ⨂[𝕜] ℓ : L, V ℓ) :
    flatteningRank 𝕜 V (A ∪ B) t ≤ flatteningRank 𝕜 V A t * flatteningRank 𝕜 V B t := by
  let eAB := disjointSplitEquiv 𝕜 V hAB rfl
  let WA := rightSubsetContractionSubspace 𝕜 V A t
  let WB := rightSubsetContractionSubspace 𝕜 V B t
  have hsub := rightSubsetContractionSubspace_le_map_range_mapIncl hAB rfl eAB
    (disjointSplitEquiv_symm_tprod hAB rfl) t
  have hle1 := (finite_and_finrank_le_of_le 𝕜 hsub).2
  have hle2 : Module.finrank 𝕜 ((LinearMap.range (TensorProduct.mapIncl WA WB)).map
      eAB.toLinearMap) ≤ Module.finrank 𝕜 WA * Module.finrank 𝕜 WB := by
    rw [eAB.finrank_map_eq]
    exact (LinearMap.finrank_range_le _).trans Module.finrank_tensorProduct.le
  rw [← finrank_rightSubsetContractionSubspace (A ∪ B) t,
    ← finrank_rightSubsetContractionSubspace A t, ← finrank_rightSubsetContractionSubspace B t]
  exact le_trans hle1 hle2

/-- `Finset`-indexed pairwise-disjoint union submultiplicativity of flattening rank. -/
theorem flatteningRank_biUnion_le_prod {ι : Type*} (I : Finset ι) (S : ι → Set L)
    (hS : (I : Set ι).PairwiseDisjoint S) (t : ⨂[𝕜] ℓ : L, V ℓ) :
    flatteningRank 𝕜 V (⋃ i ∈ I, S i) t ≤ ∏ i ∈ I, flatteningRank 𝕜 V (S i) t := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using flatteningRank_empty_le_one t
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.prod_insert ha]
    have hdisj : Disjoint (S a) (⋃ i ∈ s, S i) := Set.disjoint_left.mpr fun x hxa hxU ↦ by
      rcases Set.mem_iUnion₂.mp hxU with ⟨i, hi, hxi⟩
      exact Set.disjoint_left.mp
        (hS (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (by rintro rfl; exact ha hi))
        hxa hxi
    exact le_trans (flatteningRank_union_le_mul hdisj t)
      (Nat.mul_le_mul_left _ (ih (hS.subset (Finset.subset_insert a s))))

/-- Finite indexed pairwise-disjoint union submultiplicativity of flattening rank
(`main.tex` lines 605–616). -/
theorem flatteningRank_iUnion_le_prod {ι : Type*} [Fintype ι] (S : ι → Set L)
    (hS : Pairwise (Disjoint on S)) (t : ⨂[𝕜] ℓ : L, V ℓ) :
    flatteningRank 𝕜 V (⋃ i, S i) t ≤ ∏ i, flatteningRank 𝕜 V (S i) t := by
  simpa using flatteningRank_biUnion_le_prod Finset.univ S (fun i _ j _ hij ↦ hS hij) t

end SubsetFlattening

/-- Leaf-bijection and slotwise linear-equivalence invariance of `flatteningRank`
(`main.tex` lines 405–408). -/
theorem flatteningRank_braidCongr {𝕜 : Type v} [Field 𝕜] {L : Type u} {L' : Type u'}
    (V : L → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    (V' : L' → Type w') [∀ ℓ', AddCommGroup (V' ℓ')] [∀ ℓ', Module 𝕜 (V' ℓ')]
    (π : L ≃ L') (ϕ : ∀ ℓ' : L', V (π.symm ℓ') ≃ₗ[𝕜] V' ℓ')
    (S : Set L) (t : ⨂[𝕜] ℓ : L, V ℓ) :
    flatteningRank 𝕜 V' (π '' S) (PiTensorProduct.braidCongr 𝕜 V V' π.symm ϕ t) =
      flatteningRank 𝕜 V S t := by
  classical
  rw [flatteningRank_def, flatteningRank_def, subsetContractionSubspace_def,
    subsetContractionSubspace_def]
  let eS : (π '' S : Set L') ≃ S :=
    ⟨fun x ↦ ⟨π.symm x.1, by rcases x.2 with ⟨a, ha, hax⟩; simpa [← hax] using ha⟩,
      fun y ↦ ⟨π y.1, ⟨y.1, y.2, rfl⟩⟩, fun x ↦ Subtype.ext (π.apply_symm_apply x.1),
      fun y ↦ Subtype.ext (π.symm_apply_apply y.1)⟩
  let eSc : ((π '' S)ᶜ : Set L') ≃ (Sᶜ : Set L) :=
    ⟨fun x ↦ ⟨π.symm x.1, fun hs ↦ x.2 ⟨π.symm x.1, hs, π.apply_symm_apply x.1⟩⟩,
      fun y ↦ ⟨π y.1, by rintro ⟨a, ha, hax⟩; exact y.2 (by simpa [π.injective hax] using ha)⟩,
      fun x ↦ Subtype.ext (π.apply_symm_apply x.1), fun y ↦ Subtype.ext (π.symm_apply_apply y.1)⟩
  let b₁ := PiTensorProduct.braidCongr 𝕜 (fun ℓ : S ↦ V ℓ.1)
    (fun ℓ' : (π '' S : Set L') ↦ V' ℓ'.1) eS (fun ℓ' ↦ ϕ ℓ'.1)
  let b₂ := PiTensorProduct.braidCongr 𝕜 (fun ℓ : (Sᶜ : Set L) ↦ V ℓ.1)
    (fun ℓ' : ((π '' S)ᶜ : Set L') ↦ V' ℓ'.1) eSc (fun ℓ' ↦ ϕ ℓ'.1)
  have hrel : (PiTensorProduct.subsetInsertEquiv 𝕜 V' (π '' S)).symm
        (PiTensorProduct.braidCongr 𝕜 V V' π.symm ϕ t) =
      TensorProduct.congr b₁ b₂ ((PiTensorProduct.subsetInsertEquiv 𝕜 V S).symm t) :=
    t.induction_on (fun r m ↦ by simp [map_smul, b₁, b₂, eS, eSc])
      (fun x y hx hy ↦ by simp [map_add, hx, hy])
  rw [hrel, finrank_contractionSubspace_congr]

/-- Reindexing invariance of `flatteningRank` along a leaf bijection `π : L ≃ L'`. -/
theorem flatteningRank_reindex {𝕜 : Type v} [Field 𝕜] {L : Type u} {L' : Type u'}
    (V : L → Type w) [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]
    (π : L ≃ L') (S : Set L) (t : ⨂[𝕜] ℓ : L, V ℓ) :
    flatteningRank 𝕜 (fun ℓ' ↦ V (π.symm ℓ')) (π '' S) (PiTensorProduct.reindex 𝕜 V π t) =
      flatteningRank 𝕜 V S t := by
  have hbraid : PiTensorProduct.reindex 𝕜 V π t =
      PiTensorProduct.braidCongr 𝕜 V (fun ℓ' ↦ V (π.symm ℓ')) π.symm
        (fun _ ↦ LinearEquiv.refl 𝕜 _) t :=
    t.induction_on (fun r m ↦ by simp [map_smul]) (fun x y hx hy ↦ by simp [map_add, hx, hy])
  rw [hbraid, flatteningRank_braidCongr]

/-! ### Proposition 2.7: Outer Characterization of `tns` and Consequences -/

section TNSOuter

variable {𝕜 : Type v} [Field 𝕜] {L : Type u} {T : FullBinaryTree L}
  {V : L → Type w} [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module 𝕜 (V ℓ)]

/-- Flattening rank at anti-descendant leaves `↑v` equals flattening rank at descendant leaves `↓v`
(`main.tex` lines 509–516). -/
@[simp]
theorem flatteningRank_antiDescendantLeaves (v : T.Vertex) (t : ⨂[𝕜] ℓ : L, V ℓ) :
    flatteningRank 𝕜 V (T.antiDescendantLeaves v) t =
      flatteningRank 𝕜 V (T.descendantLeaves v) t := by
  rw [T.antiDescendantLeaves_def, flatteningRank_compl]

private theorem childSplitEquiv_symm_tprod {v c₁ c₂ : T.Vertex}
    (hc₁ : c₁ ∈ T.children v) (hc₂ : c₂ ∈ T.children v) (hne : c₁ ≠ c₂) (m : ∀ ℓ : L, V ℓ) :
    (childSplitEquiv 𝕜 T V hc₁ hc₂ hne).symm (⨂ₜ[𝕜] ℓ : T.descendantLeaves v, m ℓ.1) =
      (⨂ₜ[𝕜] ℓ : T.descendantLeaves c₁, m ℓ.1) ⊗ₜ[𝕜]
        (⨂ₜ[𝕜] ℓ : T.descendantLeaves c₂, m ℓ.1) := by
  apply (childSplitEquiv 𝕜 T V hc₁ hc₂ hne).injective
  rw [LinearEquiv.apply_symm_apply, childSplitEquiv_tmul_tprod]
  congr 1; funext ℓ; by_cases h : ℓ.1 ∈ T.descendantLeaves c₁ <;> simp [h]

variable (𝕜 T V) in
private noncomputable def rootComplEquiv :
    (⨂[𝕜] ℓ : ((T.descendantLeaves T.root)ᶜ : Set L), V ℓ.1) ≃ₗ[𝕜] 𝕜 :=
  emptySubsetEquiv 𝕜 V (fun _ h ↦ h (by simp))

private theorem subsetInsertEquiv_root_symm_eq
    [DecidablePred (· ∈ T.descendantLeaves T.root)] (t : ⨂[𝕜] ℓ : L, V ℓ) :
    (PiTensorProduct.subsetInsertEquiv 𝕜 V (T.descendantLeaves T.root)).symm t =
      ((rootSpaceEquiv 𝕜 T V).symm t) ⊗ₜ[𝕜] (rootComplEquiv 𝕜 T V).symm 1 := by
  refine t.induction_on (fun r m ↦ ?_)
    (fun x y hx hy ↦ by simp [map_add, TensorProduct.add_tmul, hx, hy])
  have hroot : (rootSpaceEquiv 𝕜 T V).symm (⨂ₜ[𝕜] ℓ, m ℓ) =
      ⨂ₜ[𝕜] ℓ : T.descendantLeaves T.root, m ℓ.1 :=
    (rootSpaceEquiv 𝕜 T V).injective (by rw [LinearEquiv.apply_symm_apply, rootSpaceEquiv_tprod])
  have hone : (⨂ₜ[𝕜] ℓ : ((T.descendantLeaves T.root)ᶜ : Set L), m ℓ.1) =
      (rootComplEquiv 𝕜 T V).symm 1 :=
    (rootComplEquiv 𝕜 T V).injective (by simp [rootComplEquiv, emptySubsetEquiv])
  simp only [map_smul, PiTensorProduct.subsetInsertEquiv_symm_tprod, TensorProduct.smul_tmul',
    hroot, hone]

private theorem exists_other_child {v c₁ : T.Vertex} (hc₁ : c₁ ∈ T.children v) :
    ∃ c₂ ∈ T.children v, c₁ ≠ c₂ := by
  have hcard : (T.children v).card = 2 :=
    (T.card_children v).resolve_left fun h0 ↦ by simp [Finset.card_eq_zero.mp h0] at hc₁
  by_contra! hall
  have hle := Finset.card_le_card (s := T.children v) (t := {c₁})
    (fun x hx ↦ Finset.mem_singleton.mpr (hall x hx).symm)
  rw [hcard, Finset.card_singleton] at hle; omega

/-- Proposition 2.7 (`prop: equivalentdef`, `main.tex` lines 502–517): outer characterization of
`tns N` via vertex flattening ranks. -/
theorem mem_tns_iff_flatteningRank_le (N : TensorNetwork 𝕜 T V) (t : ⨂[𝕜] ℓ : L, V ℓ) :
    t ∈ tns N ↔
      ∀ v : T.Vertex, flatteningRank 𝕜 V (T.descendantLeaves v) t ≤ N.dimensionVec v := by
  classical
  rw [mem_tns_iff]; constructor
  · rintro ⟨U, hrank, hroot, hnest⟩ v
    have hsplit_mem : ∀ w : T.Vertex,
        TensorProduct.comm 𝕜 _ _
          ((PiTensorProduct.subsetInsertEquiv 𝕜 V (T.descendantLeaves w)).symm t) ∈
          LinearMap.range ((U w).subtype.lTensor _) := by
      intro w
      refine Relation.ReflTransGen.head_induction_on (T.reaches_root w) ?_ ?_
      · rw [subsetInsertEquiv_root_symm_eq t]
        exact ⟨(rootComplEquiv 𝕜 T V).symm 1 ⊗ₜ[𝕜] ⟨(rootSpaceEquiv 𝕜 T V).symm t, hroot⟩, rfl⟩
      · intro c₁ p hc₁ _ ih
        obtain ⟨c₂, hc₂, hne⟩ := exists_other_child hc₁
        have hunion := T.descendantLeaves_eq_union_children hc₁ hc₂ hne
        obtain ⟨hdisj, heq⟩ := right_union_compl_eq hunion.2 hunion.1.symm
        let eUp := disjointSplitEquiv 𝕜 V hdisj heq
        have hpent : TensorProduct.comm 𝕜 _ _
              ((PiTensorProduct.subsetInsertEquiv 𝕜 V (T.descendantLeaves c₁)).symm t) =
            TensorProduct.congr eUp (LinearEquiv.refl 𝕜 _)
              (TensorProduct.comm 𝕜 _ _ (TensorProduct.assoc 𝕜 _ _ _
                ((childSplitEquiv 𝕜 T V hc₁ hc₂ hne).symm.toLinearMap.rTensor _
                  (TensorProduct.comm 𝕜 _ _ (TensorProduct.comm 𝕜 _ _
                    ((PiTensorProduct.subsetInsertEquiv 𝕜 V (T.descendantLeaves p)).symm t)))))) :=
          t.induction_on
            (fun r m ↦ by simp [eUp, map_smul, childSplitEquiv_symm_tprod,
              disjointSplitEquiv_tmul_tprod])
            (fun x y hx hy ↦ by simp [map_add, hx, hy])
        rcases ih with ⟨z, hz⟩; rw [hpent, ← hz]; clear hz
        induction z using TensorProduct.inductionOn with
        | tmul y up =>
          obtain ⟨_, ⟨z₁₂, rfl⟩, hq⟩ := Submodule.mem_map.mp (hnest p c₁ c₂ hc₁ hc₂ hne up.2)
          have hup : (childSplitEquiv 𝕜 T V hc₁ hc₂ hne).symm (up : _) =
              TensorProduct.mapIncl (U c₁) (U c₂) z₁₂ :=
            (childSplitEquiv 𝕜 T V hc₁ hc₂ hne).injective (by simpa using hq.symm)
          change TensorProduct.congr eUp (LinearEquiv.refl 𝕜 _)
              (TensorProduct.comm 𝕜 _ _ (TensorProduct.assoc 𝕜 _ _ _
                (((childSplitEquiv 𝕜 T V hc₁ hc₂ hne).symm (up : _)) ⊗ₜ[𝕜] y))) ∈ _
          rw [hup]; clear hq hup
          induction z₁₂ using TensorProduct.inductionOn with
          | tmul u₁ u₂ => exact ⟨eUp ((u₂ : _) ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] u₁, rfl⟩
          | add a b ha hb =>
            simp only [map_add, TensorProduct.add_tmul]; exact Submodule.add_mem _ ha hb
        | add a b ha hb => simp only [map_add]; exact Submodule.add_mem _ ha hb
    have hW_le : rightSubsetContractionSubspace 𝕜 V (T.descendantLeaves v) t ≤ U v := by
      rw [rightSubsetContractionSubspace_def]
      exact (mem_range_lTensor_subtype_iff_contractionSubspace_le (U v) _).mp (hsplit_mem v)
    have hcard_le : (flatteningRank 𝕜 V (T.descendantLeaves v) t : Cardinal) ≤
        (N.dimensionVec v : Cardinal) := by
      rw [← finrank_rightSubsetContractionSubspace (T.descendantLeaves v) t,
        Module.finrank_eq_rank 𝕜 _]
      exact le_trans (LinearMap.rank_le_of_injective _ (Submodule.inclusion_injective hW_le))
        (hrank v)
    exact Nat.cast_le.mp hcard_le
  · intro hbound
    refine ⟨fun v ↦ rightSubsetContractionSubspace 𝕜 V (T.descendantLeaves v) t, ?_, ?_, ?_⟩
    · intro v
      rw [← Module.finrank_eq_rank 𝕜 _,
        finrank_rightSubsetContractionSubspace (T.descendantLeaves v) t]
      exact Nat.cast_le.mpr (hbound v)
    · dsimp only
      rw [rightSubsetContractionSubspace_def, subsetInsertEquiv_root_symm_eq t]
      exact ⟨(rootComplEquiv 𝕜 T V).toLinearMap, by simp⟩
    · intro v c₁ c₂ hc₁ hc₂ hne
      have hunion := T.descendantLeaves_eq_union_children hc₁ hc₂ hne
      exact rightSubsetContractionSubspace_le_map_range_mapIncl hunion.2 hunion.1.symm
        (childSplitEquiv 𝕜 T V hc₁ hc₂ hne) (childSplitEquiv_symm_tprod hc₁ hc₂ hne) t

/-- For `t ∈ tns N` and `S` equal to `↓v` or `↑v`, `flatteningRank 𝕜 V S t ≤ N.dimensionVec v`. -/
theorem flatteningRank_le_of_mem_tns_of_doad {N : TensorNetwork 𝕜 T V} {t : ⨂[𝕜] ℓ : L, V ℓ}
    (ht : t ∈ tns N) {v : T.Vertex}
    {S : Set L} (hS : S = T.descendantLeaves v ∨ S = T.antiDescendantLeaves v) :
    flatteningRank 𝕜 V S t ≤ N.dimensionVec v := by
  have hv := (mem_tns_iff_flatteningRank_le N t).mp ht v
  rcases hS with rfl | rfl <;> simpa using hv

/-- Root irrelevance (`main.tex` lines 522–524): when `0 < N.dimensionVec T.root`, membership in
`tns N` depends only on non-root vertices. -/
theorem mem_tns_iff_flatteningRank_le_of_ne_root {N : TensorNetwork 𝕜 T V}
    (hroot : 0 < N.dimensionVec T.root) (t : ⨂[𝕜] ℓ : L, V ℓ) :
    t ∈ tns N ↔ ∀ v : T.Vertex, v ≠ T.root →
      flatteningRank 𝕜 V (T.descendantLeaves v) t ≤ N.dimensionVec v := by
  rw [mem_tns_iff_flatteningRank_le]; refine ⟨fun h v _ ↦ h v, fun h v ↦ ?_⟩
  by_cases hv : v = T.root
  · subst hv; rw [T.descendantLeaves_root]; exact le_trans (flatteningRank_univ_le_one t) hroot
  · exact h v hv

/-- Zero-coordinate vanishing: if `N.dimensionVec v = 0` at some vertex `v`, then `tns N = {0}`. -/
theorem tns_eq_singleton_zero_of_exists_dimensionVec_eq_zero {N : TensorNetwork 𝕜 T V}
    (hzero : ∃ v : T.Vertex, N.dimensionVec v = 0) : tns N = {0} := by
  rcases hzero with ⟨v, hv⟩; ext t
  refine ⟨fun ht ↦ ?_, fun ht ↦ ht.symm ▸ zero_mem_tns N⟩
  have hle := (mem_tns_iff_flatteningRank_le N t).mp ht v
  rwa [hv, Nat.le_zero, flatteningRank_eq_zero_iff] at hle

/-- Two-leaf matrix rank identity (`main.tex` lines 387–394): on a tree with `|L| = 2` and distinct
leaves `ℓ₁ ≠ ℓ₂`, if `0 < N.dimensionVec T.root`, then `tns N` coincides with
`tns (scaleNetwork (min (f (leafVertex ℓ₁)) (f (leafVertex ℓ₂))) (unitNetwork 𝕜 T V))`. -/
theorem tns_eq_scaleNetwork_min_of_card_two [Fintype L] (hcard : Fintype.card L = 2)
    {ℓ₁ ℓ₂ : L} (hne : ℓ₁ ≠ ℓ₂) {N : TensorNetwork 𝕜 T V} (hroot : 0 < N.dimensionVec T.root) :
    tns N = tns (scaleNetwork
      (min (N.dimensionVec (T.leafVertex ℓ₁)) (N.dimensionVec (T.leafVertex ℓ₂)))
      (unitNetwork 𝕜 T V)) := by
  classical
  let r := min (N.dimensionVec (T.leafVertex ℓ₁)) (N.dimensionVec (T.leafVertex ℓ₂))
  by_cases hr : r = 0
  · have hzero : ∃ v : T.Vertex, N.dimensionVec v = 0 :=
      (Nat.min_eq_zero_iff.mp hr).elim (⟨T.leafVertex ℓ₁, ·⟩) (⟨T.leafVertex ℓ₂, ·⟩)
    rw [tns_eq_singleton_zero_of_exists_dimensionVec_eq_zero hzero,
      tns_eq_singleton_zero_of_exists_dimensionVec_eq_zero ⟨T.root, by simp [r, hr]⟩]
  · have huniv : (Finset.univ : Finset L) = {ℓ₁, ℓ₂} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, hcard, Finset.card_pair hne])).symm
    have hall : ∀ x : L, x = ℓ₁ ∨ x = ℓ₂ := fun x ↦ by
      simpa using (huniv ▸ Finset.mem_univ x : x ∈ ({ℓ₁, ℓ₂} : Finset L))
    have hcompl₁ : ({ℓ₁} : Set L)ᶜ = {ℓ₂} := by
      ext x; rcases hall x with rfl | rfl <;> simp [hne, hne.symm]
    have hleaf_ne_root : ∀ {a b : L}, a ≠ b → T.leafVertex a ≠ T.root := fun {a b} hab h ↦ by
      have hmem : b ∈ (Set.univ : Set L) := trivial
      rw [← T.descendantLeaves_root, ← h, T.descendantLeaves_leafVertex] at hmem
      exact hab.symm (Set.mem_singleton_iff.mp hmem)
    have heq_leaf : ∀ {a b : L}, a ≠ b → (∀ z : L, z = a ∨ z = b) →
        ∀ v ≠ T.root, a ∈ T.descendantLeaves v → v = T.leafVertex a := by
      intro a b hab hab_all v hv ha; apply T.descendantLeaves_injective
      rw [T.descendantLeaves_leafVertex]; ext y; rcases hab_all y with rfl | rfl
      · simp [ha]
      · exact iff_of_false (fun hb ↦ T.descendantLeaves_ne_univ_of_ne_root hv
          (by ext z; rcases hab_all z with rfl | rfl <;> simp [ha, hb])) hab.symm
    have hv_cases : ∀ v ≠ T.root, v = T.leafVertex ℓ₁ ∨ v = T.leafVertex ℓ₂ := fun v hv ↦ by
      obtain ⟨x, hx⟩ := T.descendantLeaves_nonempty v
      rcases hall x with rfl | rfl
      · exact Or.inl (heq_leaf hne hall v hv hx)
      · exact Or.inr (heq_leaf hne.symm (fun z ↦ (hall z).symm) v hv hx)
    have hrank_eq : ∀ s : ⨂[𝕜] ℓ : L, V ℓ,
        flatteningRank 𝕜 V {ℓ₂} s = flatteningRank 𝕜 V {ℓ₁} s := fun s ↦ by
      rw [← hcompl₁, flatteningRank_compl]
    have hroot' : 0 < (scaleNetwork r (unitNetwork 𝕜 T V)).dimensionVec T.root := by
      simpa using Nat.pos_of_ne_zero hr
    ext t; rw [mem_tns_iff_flatteningRank_le_of_ne_root hroot,
      mem_tns_iff_flatteningRank_le_of_ne_root hroot']
    refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
    · have h1 := h (T.leafVertex ℓ₁) (hleaf_ne_root hne)
      have h2 := h (T.leafVertex ℓ₂) (hleaf_ne_root hne.symm)
      rw [T.descendantLeaves_leafVertex] at h1 h2; rw [hrank_eq] at h2
      have hmin : flatteningRank 𝕜 V {ℓ₁} t ≤ r := le_min h1 h2
      rcases hv_cases v hv with rfl | rfl <;>
        simpa [T.descendantLeaves_leafVertex, hrank_eq] using hmin
    · rcases hv_cases v hv with rfl | rfl
      · have h1 := h (T.leafVertex ℓ₁) (hleaf_ne_root hne)
        simp only [T.descendantLeaves_leafVertex, scaleNetwork_dimensionVec,
          unitNetwork_dimensionVec, mul_one] at h1
        rw [T.descendantLeaves_leafVertex]; exact le_trans h1 (min_le_left _ _)
      · have h2 := h (T.leafVertex ℓ₂) (hleaf_ne_root hne.symm)
        simp only [T.descendantLeaves_leafVertex, scaleNetwork_dimensionVec,
          unitNetwork_dimensionVec, mul_one] at h2
        rw [T.descendantLeaves_leafVertex]; exact le_trans h2 (min_le_right _ _)

end TNSOuter

end Papers.arxiv_2601_19805
