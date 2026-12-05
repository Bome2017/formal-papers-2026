module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Müller, "A note about Jordan's bound
   on the size of finite linear groups", arXiv:2603.15813 (v1), https://arxiv.org/abs/2603.15813v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.LinearAlgebra.End.FiniteOrder

import Papers.arxiv_2603_15813.InvariantNorm
import Mathlib.Algebra.Module.Submodule.EqLocus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Trace Non-Vanishing and Commuting Isometries Near the Identity

This module formalizes Section 3 ("Commuting elements") of Peter Müller, *A note about Jordan's
bound on the size of finite linear groups* (`arXiv:2603.15813v1`), under standard Lean axioms.

First, for any endomorphism `x` of a nontrivial finite-dimensional complex normed space `V`
satisfying `‖id_V - x‖_op < 1`, every eigenvalue `μ` satisfies `|1 - μ| < 1`, so summing over the
`n = dim V` roots of the characteristic polynomial forces `trace x ≠ 0`. Second, if two linear
isometries `x, y ∈ Isom(V)` generate a finite group and both satisfy `‖id_V - x‖_op < 1 / 2` and
`‖id_V - y‖_op < 1 / 2`, then `x * y = y * x`: choosing a non-scalar element `z` in the generated
group minimizing `‖id_V - z‖_op`, commutator norm bounds and the non-vanishing trace show that `z`
commutes with `x` and `y`, reducing the problem by induction on `dim V` to the eigenspaces of `z`.

## Main declarations

* `Papers.arxiv_2603_15813.trace_ne_zero_of_opNorm_id_sub_lt_one`: non-vanishing trace for a
  linear endomorphism `x` with `‖id - x‖_op < 1`.
* `Papers.arxiv_2603_15813.trace_toLinearMap_ne_zero_of_opNorm_id_sub_lt_one`: continuous linear
  endomorphism variant of trace non-vanishing.
* `Papers.arxiv_2603_15813.isSemisimple_of_isOfFinOrder`: finite-order complex linear isometries
  are semisimple.
* `Papers.arxiv_2603_15813.iSup_eigenspace_eq_top_of_isOfFinOrder` and
  `Papers.arxiv_2603_15813.isInternal_eigenspace_of_isOfFinOrder`: eigenspaces of a
  finite-order complex linear isometry decompose the ambient space as a direct sum.
* `Papers.arxiv_2603_15813.eigenspace_lt_top_of_not_scalar` and
  `Papers.arxiv_2603_15813.finrank_eigenspace_lt_of_not_scalar`: eigenspaces of non-scalar
  endomorphisms are proper subspaces of strictly smaller dimension.
* `Papers.arxiv_2603_15813.restrictLinearIsometryEquiv` and
  `Papers.arxiv_2603_15813.opNorm_restrict_id_sub_le`: restriction of an invariant linear
  isometry to a subspace and monotonicity of `‖id - ·‖_op`.
* `Papers.arxiv_2603_15813.commute_of_finite_closure_of_opNorm_id_sub_lt_half`: elements in a
  finite group of linear isometries within operator-norm distance `1 / 2` of the identity commute.

## Source correspondence

* Section 3, Lemma `\label{l:xy=yx}`, part (a) (lines 217–218 and 225–237):
  `trace_ne_zero_of_opNorm_id_sub_lt_one`, `trace_toLinearMap_ne_zero_of_opNorm_id_sub_lt_one`.
* Section 3, Lemma `\label{l:xy=yx}`, part (b), eigenspace decomposition and restriction
  (lines 267–289): `isSemisimple_of_isOfFinOrder`, `iSup_eigenspace_eq_top_of_isOfFinOrder`,
  `isInternal_eigenspace_of_isOfFinOrder`, `eigenspace_lt_top_of_not_scalar`,
  `finrank_eigenspace_lt_of_not_scalar`, `restrictLinearIsometryEquiv`,
  `opNorm_restrict_id_sub_le`.
* Section 3, Lemma `\label{l:xy=yx}`, part (b) (lines 219–221 and 238–292):
  `commute_of_finite_closure_of_opNorm_id_sub_lt_half`.
-/

public section

namespace Papers.arxiv_2603_15813

section TraceNonVanishing

private theorem multiset_sum_one_sub (s : Multiset ℂ) :
    (s.map fun μ : ℂ ↦ (1 : ℂ) - μ).sum = (s.card : ℂ) - s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons μ s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]
    ring

private theorem multiset_norm_sum_le (s : Multiset ℂ) :
    ‖s.sum‖ ≤ (s.map fun μ : ℂ ↦ ‖μ‖).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons μ s ih =>
    simp only [Multiset.sum_cons, Multiset.map_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem multiset_sum_le_card {s : Multiset ℝ} (hs : ∀ r ∈ s, r ≤ 1) :
    s.sum ≤ (s.card : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have hr : r ≤ 1 := hs r (Multiset.mem_cons_self r s)
    have hs' : s.sum ≤ (s.card : ℝ) := ih fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy)
    linarith

private theorem multiset_sum_lt_card {s : Multiset ℝ} (hne : s ≠ 0) (hs : ∀ r ∈ s, r < 1) :
    s.sum < (s.card : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons r t _ =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have hr : r < 1 := hs r (Multiset.mem_cons_self r t)
    have ht : t.sum ≤ (t.card : ℝ) :=
      multiset_sum_le_card fun y hy ↦ (hs y (Multiset.mem_cons_of_mem hy)).le
    linarith

/-- If a linear endomorphism `x` on a nontrivial finite-dimensional complex normed space `V`
satisfies `‖\mathrm{id}_V - x‖_{\mathrm{op}} < 1`, then `\mathrm{trace}(x) ≠ 0`. -/
theorem trace_ne_zero_of_opNorm_id_sub_lt_one
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    {x : Module.End ℂ V}
    (hx : ‖ContinuousLinearMap.id ℂ V - LinearMap.toContinuousLinearMap x‖ < 1) :
    LinearMap.trace ℂ V x ≠ 0 := by
  let n : ℕ := Module.finrank ℂ V
  have hn_pos : 0 < n := Module.finrank_pos
  have hsplit : x.charpoly.Splits := IsAlgClosed.splits x.charpoly
  have htrace : LinearMap.trace ℂ V x = x.charpoly.roots.sum :=
    Module.End.trace_eq_sum_roots_charpoly_of_splits hsplit
  have hcard : x.charpoly.roots.card = n := by
    rw [← hsplit.natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
  have hroots_ne : x.charpoly.roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    exact hn_pos.ne hcard
  have hroot_bound : ∀ μ ∈ x.charpoly.roots, ‖1 - μ‖ < 1 := by
    intro μ hμ
    have hroot : x.charpoly.IsRoot μ :=
      (Polynomial.mem_roots (LinearMap.charpoly_monic x).ne_zero).mp hμ
    have heig : x.HasEigenvalue μ := (Module.End.hasEigenvalue_iff_isRoot_charpoly x μ).mpr hroot
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    let subMap : Module.End ℂ V := (LinearMap.id : Module.End ℂ V) - x
    have hv_sub : subMap v = (1 - μ) • v := by
      simp only [subMap, LinearMap.sub_apply, LinearMap.id_apply, hv.apply_eq_smul, sub_smul,
        one_smul]
    have heig_sub : subMap.HasEigenvalue (1 - μ) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv.2⟩
      exact Module.End.mem_eigenspace_iff.mpr hv_sub
    have hle : ‖1 - μ‖ ≤ ‖LinearMap.toContinuousLinearMap subMap‖ :=
      norm_eigenvalue_le_opNorm heig_sub
    have hclm_eq :
        LinearMap.toContinuousLinearMap subMap =
          ContinuousLinearMap.id ℂ V - LinearMap.toContinuousLinearMap x := by
      ext w
      simp [subMap]
    rw [hclm_eq] at hle
    exact hle.trans_lt hx
  have hnorm_lt : ‖(n : ℂ) - LinearMap.trace ℂ V x‖ < (n : ℝ) := by
    calc
      ‖(n : ℂ) - LinearMap.trace ℂ V x‖
        = ‖(x.charpoly.roots.card : ℂ) - x.charpoly.roots.sum‖ := by rw [hcard, htrace]
      _ = ‖(x.charpoly.roots.map fun μ : ℂ ↦ (1 : ℂ) - μ).sum‖ := by
        rw [multiset_sum_one_sub]
      _ ≤ ((x.charpoly.roots.map fun μ : ℂ ↦ (1 : ℂ) - μ).map fun z : ℂ ↦ ‖z‖).sum :=
        multiset_norm_sum_le _
      _ = (x.charpoly.roots.map fun μ : ℂ ↦ ‖1 - μ‖).sum := by
        rw [Multiset.map_map]
        rfl
      _ < ((x.charpoly.roots.map fun μ : ℂ ↦ ‖1 - μ‖).card : ℝ) := by
        refine multiset_sum_lt_card (by simpa using hroots_ne) fun r hr ↦ ?_
        rw [Multiset.mem_map] at hr
        obtain ⟨μ, hμ, rfl⟩ := hr
        exact hroot_bound μ hμ
      _ = (n : ℝ) := by rw [Multiset.card_map, hcard]
  intro hzero
  rw [hzero, sub_zero] at hnorm_lt
  have hn_norm : ‖(n : ℂ)‖ = (n : ℝ) := by
    rw [Complex.norm_natCast]
  rw [hn_norm] at hnorm_lt
  exact lt_irrefl (n : ℝ) hnorm_lt

/-- If a continuous linear endomorphism `x` on a nontrivial finite-dimensional complex normed
space `V` satisfies `‖\mathrm{id}_V - x‖_{\mathrm{op}} < 1`, then `\mathrm{trace}(x) ≠ 0`. -/
theorem trace_toLinearMap_ne_zero_of_opNorm_id_sub_lt_one
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    {x : V →L[ℂ] V}
    (hx : ‖ContinuousLinearMap.id ℂ V - x‖ < 1) :
    LinearMap.trace ℂ V x.toLinearMap ≠ 0 := by
  refine trace_ne_zero_of_opNorm_id_sub_lt_one (V := V) ?_
  have hclm : LinearMap.toContinuousLinearMap x.toLinearMap = x := by
    ext v
    rfl
  rwa [hclm]

end TraceNonVanishing

section EigenspaceHelpers

private theorem toLinearEquiv_pow_eq
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (z : V ≃ₗᵢ[ℂ] V) (k : ℕ) :
    ((z ^ k : V ≃ₗᵢ[ℂ] V).toLinearEquiv : Module.End ℂ V) =
      (z.toLinearEquiv : Module.End ℂ V) ^ k := by
  induction k with
  | zero =>
    ext v
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    ext v
    have hstep :
        ((z ^ k * z : V ≃ₗᵢ[ℂ] V).toLinearEquiv : Module.End ℂ V) v =
          ((z ^ k : V ≃ₗᵢ[ℂ] V).toLinearEquiv : Module.End ℂ V) (z v) := rfl
    rw [hstep, ih]
    rfl

/-- Every complex linear isometry of finite order is semisimple as an endomorphism. -/
theorem isSemisimple_of_isOfFinOrder
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (z : V ≃ₗᵢ[ℂ] V) (hz : IsOfFinOrder z) :
    Module.End.IsSemisimple (z.toLinearEquiv : Module.End ℂ V) := by
  have hm_ne : ((orderOf z : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hz.orderOf_pos.ne'
  have hpow : (z.toLinearEquiv : Module.End ℂ V) ^ orderOf z = 1 := by
    rw [← toLinearEquiv_pow_eq, pow_orderOf_eq_one]
    ext v
    rfl
  exact Module.End.isSemisimple_of_pow_eq_one hm_ne hpow

/-- The eigenspaces of a finite-order linear isometry on a finite-dimensional complex normed space
span the whole space. -/
theorem iSup_eigenspace_eq_top_of_isOfFinOrder
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (z : V ≃ₗᵢ[ℂ] V) (hz : IsOfFinOrder z) :
    ⨆ μ : ℂ, Module.End.eigenspace (z.toLinearEquiv : Module.End ℂ V) μ = ⊤ :=
  (isSemisimple_of_isOfFinOrder z hz).iSup_eigenspace_eq_top

/-- A finite-dimensional complex normed space is the internal direct sum of the eigenspaces of any
finite-order linear isometry. -/
theorem isInternal_eigenspace_of_isOfFinOrder
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (z : V ≃ₗᵢ[ℂ] V) (hz : IsOfFinOrder z) :
    DirectSum.IsInternal (Module.End.eigenspace (z.toLinearEquiv : Module.End ℂ V)) := by
  have hm_ne : ((orderOf z : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hz.orderOf_pos.ne'
  have hpow : (z.toLinearEquiv : Module.End ℂ V) ^ orderOf z = 1 := by
    rw [← toLinearEquiv_pow_eq, pow_orderOf_eq_one]
    ext v
    rfl
  exact Module.End.isInternal_eigenspace_of_pow_eq_one hm_ne hpow

/-- Every eigenspace of a non-scalar complex endomorphism is a proper subspace. -/
theorem eigenspace_lt_top_of_not_scalar
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Module.End ℂ V) (hf : ¬ ∃ c : ℂ, f = c • LinearMap.id) (μ : ℂ) :
    Module.End.eigenspace f μ < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  apply hf
  refine ⟨μ, ?_⟩
  ext v
  have hv : v ∈ Module.End.eigenspace f μ := htop ▸ Submodule.mem_top
  exact Module.End.mem_eigenspace_iff.mp hv

/-- Every eigenspace of a non-scalar endomorphism of a finite-dimensional complex vector space has
dimension strictly smaller than the ambient space. -/
theorem finrank_eigenspace_lt_of_not_scalar
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (hf : ¬ ∃ c : ℂ, f = c • LinearMap.id) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace f μ) < Module.finrank ℂ V :=
  Submodule.finrank_lt (eigenspace_lt_top_of_not_scalar f hf μ).ne

/-- Restriction of a linear isometry `x` to a submodule `U` invariant under both `x` and `x⁻¹`. -/
def restrictLinearIsometryEquiv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (U : Submodule ℂ V) (x : V ≃ₗᵢ[ℂ] V)
    (hx : ∀ u ∈ U, x u ∈ U) (hx_inv : ∀ u ∈ U, x⁻¹ u ∈ U) :
    U ≃ₗᵢ[ℂ] U where
  toFun u := ⟨x u.1, hx u.1 u.2⟩
  invFun u := ⟨x⁻¹ u.1, hx_inv u.1 u.2⟩
  map_add' u v := by exact Subtype.ext (x.map_add u.1 v.1)
  map_smul' c u := by exact Subtype.ext (x.map_smul c u.1)
  left_inv u := by exact Subtype.ext (x.symm_apply_apply u.1)
  right_inv u := by exact Subtype.ext (x.apply_symm_apply u.1)
  norm_map' u := by exact x.norm_map u.1

/-- Evaluating `restrictLinearIsometryEquiv U x hx hx_inv` on `u : U` agrees with `x` on the
ambient space `V`. -/
@[simp]
theorem restrictLinearIsometryEquiv_coe_apply
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (U : Submodule ℂ V) (x : V ≃ₗᵢ[ℂ] V)
    (hx : ∀ u ∈ U, x u ∈ U) (hx_inv : ∀ u ∈ U, x⁻¹ u ∈ U) (u : U) :
    ((restrictLinearIsometryEquiv U x hx hx_inv u : U) : V) = x (u : V) := by
  rfl

/-- Evaluating the inverse of `restrictLinearIsometryEquiv U x hx hx_inv` on `u : U` agrees with
`x⁻¹` on the ambient space `V`. -/
theorem restrictLinearIsometryEquiv_coe_inv_apply
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (U : Submodule ℂ V) (x : V ≃ₗᵢ[ℂ] V)
    (hx : ∀ u ∈ U, x u ∈ U) (hx_inv : ∀ u ∈ U, x⁻¹ u ∈ U) (u : U) :
    (((restrictLinearIsometryEquiv U x hx hx_inv)⁻¹ u : U) : V) = x⁻¹ (u : V) := by
  rfl

/-- Restricting a linear isometry `x` to an invariant submodule `U` does not increase the operator
norm distance `‖\mathrm{id} - x‖_{\mathrm{op}}`. -/
theorem opNorm_restrict_id_sub_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (U : Submodule ℂ V) (x : V ≃ₗᵢ[ℂ] V)
    (hx : ∀ u ∈ U, x u ∈ U) (hx_inv : ∀ u ∈ U, x⁻¹ u ∈ U) :
    ‖ContinuousLinearMap.id ℂ U -
      ((restrictLinearIsometryEquiv U x hx hx_inv).toContinuousLinearEquiv : U →L[ℂ] U)‖ ≤
      ‖ContinuousLinearMap.id ℂ V - (x.toContinuousLinearEquiv : V →L[ℂ] V)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  have hsub :
      ‖(ContinuousLinearMap.id ℂ U -
        ((restrictLinearIsometryEquiv U x hx hx_inv).toContinuousLinearEquiv : U →L[ℂ] U)) u‖ =
        ‖(ContinuousLinearMap.id ℂ V - (x.toContinuousLinearEquiv : V →L[ℂ] V)) (u : V)‖ := by
    rfl
  rw [hsub]
  simpa using
    (ContinuousLinearMap.id ℂ V - (x.toContinuousLinearEquiv : V →L[ℂ] V)).le_opNorm (u : V)

end EigenspaceHelpers

section CommutingElements

private def isScalarIso
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (g : V ≃ₗᵢ[ℂ] V) : Prop :=
  ∃ c : ℂ, (g.toLinearEquiv : Module.End ℂ V) = c • LinearMap.id

private theorem opNorm_id_sub_pos_of_not_isScalarIso
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {z : V ≃ₗᵢ[ℂ] V} (hz : ¬ isScalarIso z) :
    0 < ‖ContinuousLinearMap.id ℂ V - (z.toContinuousLinearEquiv : V →L[ℂ] V)‖ := by
  rw [norm_pos_iff]
  intro h0
  apply hz
  refine ⟨1, ?_⟩
  ext v
  have hv :
      (ContinuousLinearMap.id ℂ V - (z.toContinuousLinearEquiv : V →L[ℂ] V)) v = 0 := by
    rw [h0, zero_apply]
  have hv' : v - z v = 0 := by
    simpa using hv
  have hzv : z v = v := (sub_eq_zero.mp hv').symm
  simpa using hzv

private theorem commutator_id_sub_identity
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (a z : V ≃ₗᵢ[ℂ] V) :
    ContinuousLinearMap.id ℂ V -
      (((a⁻¹ * z⁻¹ * a * z).toContinuousLinearEquiv : V →L[ℂ] V)) =
      (a⁻¹.toContinuousLinearEquiv : V →L[ℂ] V).comp
        ((z⁻¹.toContinuousLinearEquiv : V →L[ℂ] V).comp
          ((ContinuousLinearMap.id ℂ V - (z.toContinuousLinearEquiv : V →L[ℂ] V)).comp
            (ContinuousLinearMap.id ℂ V - (a.toContinuousLinearEquiv : V →L[ℂ] V)) -
           (ContinuousLinearMap.id ℂ V - (a.toContinuousLinearEquiv : V →L[ℂ] V)).comp
            (ContinuousLinearMap.id ℂ V - (z.toContinuousLinearEquiv : V →L[ℂ] V)))) := by
  ext v
  have hcomm :
      ((ContinuousLinearMap.id ℂ V - (z.toContinuousLinearEquiv : V →L[ℂ] V)).comp
          (ContinuousLinearMap.id ℂ V - (a.toContinuousLinearEquiv : V →L[ℂ] V)) -
        (ContinuousLinearMap.id ℂ V - (a.toContinuousLinearEquiv : V →L[ℂ] V)).comp
          (ContinuousLinearMap.id ℂ V - (z.toContinuousLinearEquiv : V →L[ℂ] V))) v =
        z (a v) - a (z v) := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, map_sub]
    abel
  simp only [sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hcomm ⊢
  rw [hcomm, map_sub, map_sub]
  have hz_inv : z⁻¹ (z (a v)) = a v := z.symm_apply_apply (a v)
  have ha_inv : a⁻¹ (a v) = v := a.symm_apply_apply v
  have hmul : (a⁻¹ * z⁻¹ * a * z) v = a⁻¹ (z⁻¹ (a (z v))) := rfl
  rw [hz_inv, ha_inv, hmul]

private theorem commutes_with_minimal_nonscalar
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    {H : Subgroup (V ≃ₗᵢ[ℂ] V)} {a z : V ≃ₗᵢ[ℂ] V}
    (haH : a ∈ H) (hzH : z ∈ H)
    (hz_ns : ¬ isScalarIso z)
    (hz_min : ∀ g ∈ H, ¬ isScalarIso g →
      ‖ContinuousLinearMap.id ℂ V - (z.toContinuousLinearEquiv : V →L[ℂ] V)‖ ≤
        ‖ContinuousLinearMap.id ℂ V - (g.toContinuousLinearEquiv : V →L[ℂ] V)‖)
    (ha : ‖ContinuousLinearMap.id ℂ V - (a.toContinuousLinearEquiv : V →L[ℂ] V)‖ < 1 / 2) :
    a * z = z * a := by
  let c : V ≃ₗᵢ[ℂ] V := a⁻¹ * z⁻¹ * a * z
  have hcH : c ∈ H :=
    H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem haH) (H.inv_mem hzH)) haH) hzH
  let I : V →L[ℂ] V := ContinuousLinearMap.id ℂ V
  let A : V →L[ℂ] V := (a.toContinuousLinearEquiv : V →L[ℂ] V)
  let Z : V →L[ℂ] V := (z.toContinuousLinearEquiv : V →L[ℂ] V)
  have hz_pos : 0 < ‖I - Z‖ := opNorm_id_sub_pos_of_not_isScalarIso hz_ns
  have hc_lt : ‖I - (c.toContinuousLinearEquiv : V →L[ℂ] V)‖ < ‖I - Z‖ := by
    calc
      ‖I - (c.toContinuousLinearEquiv : V →L[ℂ] V)‖
        = ‖(a⁻¹.toContinuousLinearEquiv : V →L[ℂ] V).comp
            ((z⁻¹.toContinuousLinearEquiv : V →L[ℂ] V).comp
              ((I - Z).comp (I - A) - (I - A).comp (I - Z)))‖ := by
          rw [commutator_id_sub_identity a z]
      _ = ‖(I - Z).comp (I - A) - (I - A).comp (I - Z)‖ := by
          rw [opNorm_left_comp_linearIsometryEquiv, opNorm_left_comp_linearIsometryEquiv]
      _ ≤ ‖(I - Z).comp (I - A)‖ + ‖(I - A).comp (I - Z)‖ := norm_sub_le _ _
      _ ≤ ‖I - Z‖ * ‖I - A‖ + ‖I - A‖ * ‖I - Z‖ :=
          add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
      _ = (2 * ‖I - A‖) * ‖I - Z‖ := by ring
      _ < (2 * (1 / 2 : ℝ)) * ‖I - Z‖ := by
          refine mul_lt_mul_of_pos_right ?_ hz_pos
          linarith
      _ = ‖I - Z‖ := by norm_num
  have hc_scalar : isScalarIso c := by
    by_contra hc_ns
    exact hc_lt.not_ge (hz_min c hcH hc_ns)
  obtain ⟨μ, hμ⟩ := hc_scalar
  have hconj :
      ((z⁻¹ * a * z : V ≃ₗᵢ[ℂ] V).toLinearEquiv : Module.End ℂ V) =
        μ • (a.toLinearEquiv : Module.End ℂ V) := by
    have hgroup : z⁻¹ * a * z = a * c := by
      simp only [c]
      group
    rw [hgroup]
    have hmul_end :
        ((a * c : V ≃ₗᵢ[ℂ] V).toLinearEquiv : Module.End ℂ V) =
          (a.toLinearEquiv : Module.End ℂ V) ∘ₗ (c.toLinearEquiv : Module.End ℂ V) :=
      rfl
    rw [hmul_end, hμ]
    ext v
    simp
  have htrace_conj :
      LinearMap.trace ℂ V ((z⁻¹ * a * z : V ≃ₗᵢ[ℂ] V).toLinearEquiv : Module.End ℂ V) =
        LinearMap.trace ℂ V (a.toLinearEquiv : Module.End ℂ V) := by
    have hconj_eq :
        ((z⁻¹ * a * z : V ≃ₗᵢ[ℂ] V).toLinearEquiv : Module.End ℂ V) =
          z.symm.toLinearEquiv.conj (a.toLinearEquiv : Module.End ℂ V) := by
      ext v
      rfl
    rw [hconj_eq, LinearMap.trace_conj']
  have htrace_rhs :
      LinearMap.trace ℂ V (μ • (a.toLinearEquiv : Module.End ℂ V)) =
        μ * LinearMap.trace ℂ V (a.toLinearEquiv : Module.End ℂ V) := by
    rw [map_smul, smul_eq_mul]
  have htrace_eq :
      LinearMap.trace ℂ V (a.toLinearEquiv : Module.End ℂ V) =
        μ * LinearMap.trace ℂ V (a.toLinearEquiv : Module.End ℂ V) := by
    calc
      LinearMap.trace ℂ V (a.toLinearEquiv : Module.End ℂ V)
        = LinearMap.trace ℂ V ((z⁻¹ * a * z : V ≃ₗᵢ[ℂ] V).toLinearEquiv : Module.End ℂ V) :=
            htrace_conj.symm
      _ = LinearMap.trace ℂ V (μ • (a.toLinearEquiv : Module.End ℂ V)) := by rw [hconj]
      _ = μ * LinearMap.trace ℂ V (a.toLinearEquiv : Module.End ℂ V) := htrace_rhs
  have htrace_ne : LinearMap.trace ℂ V (a.toLinearEquiv : Module.End ℂ V) ≠ 0 := by
    refine trace_ne_zero_of_opNorm_id_sub_lt_one ?_
    have hclm :
        LinearMap.toContinuousLinearMap (a.toLinearEquiv : Module.End ℂ V) = A := by
      ext v
      rfl
    rw [hclm]
    exact ha.trans (by norm_num)
  have hμ_one : μ = 1 := by
    have hsub :
        (1 - μ) * LinearMap.trace ℂ V (a.toLinearEquiv : Module.End ℂ V) = 0 := by
      linear_combination htrace_eq
    have h1μ : 1 - μ = 0 := (mul_eq_zero.mp hsub).resolve_right htrace_ne
    exact (sub_eq_zero.mp h1μ).symm
  have hconj_eq_a : z⁻¹ * a * z = a := by
    apply LinearIsometryEquiv.ext
    intro v
    have hfun :
        ((z⁻¹ * a * z : V ≃ₗᵢ[ℂ] V).toLinearEquiv : Module.End ℂ V) v =
          (μ • (a.toLinearEquiv : Module.End ℂ V)) v :=
      LinearMap.congr_fun hconj v
    simpa [hμ_one] using hfun
  calc
    a * z = z * (z⁻¹ * a * z) := by group
    _ = z * a := by rw [hconj_eq_a]

private theorem eigenspace_invariant_of_commute
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {a z : V ≃ₗᵢ[ℂ] V} (haz : a * z = z * a) (μ : ℂ) :
    ∀ u ∈ Module.End.eigenspace (z.toLinearEquiv : Module.End ℂ V) μ,
      a u ∈ Module.End.eigenspace (z.toLinearEquiv : Module.End ℂ V) μ := by
  intro u hu
  rw [Module.End.mem_eigenspace_iff] at hu ⊢
  have hmul : z (a u) = a (z u) := by
    change (z * a) u = (a * z) u
    rw [haz]
  have hzu : z u = μ • u := hu
  change z (a u) = μ • a u
  rw [hmul, hzu, a.map_smul]

private def invSubgroup
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (U : Submodule ℂ V) :
    Subgroup (V ≃ₗᵢ[ℂ] V) where
  carrier := { g : V ≃ₗᵢ[ℂ] V | (∀ u ∈ U, g u ∈ U) ∧ (∀ u ∈ U, g⁻¹ u ∈ U) }
  one_mem' := ⟨fun _ hu ↦ hu, fun _ hu ↦ hu⟩
  mul_mem' {g h} hg hh := by
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · exact hg.1 (h u) (hh.1 u hu)
    · have hinv : (g * h)⁻¹ u = h⁻¹ (g⁻¹ u) := rfl
      rw [hinv]
      exact hh.2 (g⁻¹ u) (hg.2 u hu)
  inv_mem' {g} hg := ⟨hg.2, fun u hu ↦ by simpa using hg.1 u hu⟩

private def restrictMonoidHom
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (U : Submodule ℂ V) :
    invSubgroup U →* (U ≃ₗᵢ[ℂ] U) where
  toFun g := restrictLinearIsometryEquiv U g.1 g.2.1 g.2.2
  map_one' := by
    ext u
    rfl
  map_mul' g h := by
    ext u
    rfl

private theorem finite_closure_restrict_of_commute
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {x y : V ≃ₗᵢ[ℂ] V}
    (hfin : Finite ↥(Subgroup.closure ({x, y} : Set (V ≃ₗᵢ[ℂ] V))))
    (U : Submodule ℂ V)
    (hxU : ∀ u ∈ U, x u ∈ U) (hxU_inv : ∀ u ∈ U, x⁻¹ u ∈ U)
    (hyU : ∀ u ∈ U, y u ∈ U) (hyU_inv : ∀ u ∈ U, y⁻¹ u ∈ U) :
    Finite ↥(Subgroup.closure
      ({restrictLinearIsometryEquiv U x hxU hxU_inv,
        restrictLinearIsometryEquiv U y hyU hyU_inv} : Set (U ≃ₗᵢ[ℂ] U))) := by
  have hx_inv_sub : x ∈ invSubgroup U := ⟨hxU, hxU_inv⟩
  have hy_inv_sub : y ∈ invSubgroup U := ⟨hyU, hyU_inv⟩
  have hle : Subgroup.closure ({x, y} : Set (V ≃ₗᵢ[ℂ] V)) ≤ invSubgroup U := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact hx_inv_sub
    · exact hy_inv_sub
  let ψ : Subgroup.closure ({x, y} : Set (V ≃ₗᵢ[ℂ] V)) →* (U ≃ₗᵢ[ℂ] U) :=
    (restrictMonoidHom U).comp (Subgroup.inclusion hle)
  have hrange_fin : Finite ↥ψ.range := by
    let _ : Finite ↥(Subgroup.closure ({x, y} : Set (V ≃ₗᵢ[ℂ] V))) := hfin
    exact Finite.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  have hx_mem :
      restrictLinearIsometryEquiv U x hxU hxU_inv ∈ ψ.range := by
    refine ⟨⟨x, Subgroup.subset_closure (by simp)⟩, ?_⟩
    ext u
    rfl
  have hy_mem :
      restrictLinearIsometryEquiv U y hyU hyU_inv ∈ ψ.range := by
    refine ⟨⟨y, Subgroup.subset_closure (by simp)⟩, ?_⟩
    ext u
    rfl
  have hsub_range :
      Subgroup.closure
        ({restrictLinearIsometryEquiv U x hxU hxU_inv,
          restrictLinearIsometryEquiv U y hyU hyU_inv} : Set (U ≃ₗᵢ[ℂ] U)) ≤ ψ.range := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact hx_mem
    · exact hy_mem
  exact Finite.of_injective (Subgroup.inclusion hsub_range)
    (Subgroup.inclusion_injective hsub_range)

/-- If two linear isometries `x, y` of a finite-dimensional complex normed space `V` generate a
finite group and satisfy `‖\mathrm{id}_V - x‖_{\mathrm{op}} < 1 / 2` and
`‖\mathrm{id}_V - y‖_{\mathrm{op}} < 1 / 2`, then `x * y = y * x`. -/
theorem commute_of_finite_closure_of_opNorm_id_sub_lt_half
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {x y : V ≃ₗᵢ[ℂ] V}
    (hfin : Finite ↥(Subgroup.closure ({x, y} : Set (V ≃ₗᵢ[ℂ] V))))
    (hx : ‖ContinuousLinearMap.id ℂ V - (x.toContinuousLinearEquiv : V →L[ℂ] V)‖ < 1 / 2)
    (hy : ‖ContinuousLinearMap.id ℂ V - (y.toContinuousLinearEquiv : V →L[ℂ] V)‖ < 1 / 2) :
    x * y = y * x := by
  classical
  have hind :
      ∀ (n : ℕ) {W : Type _} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W],
        Module.finrank ℂ W = n →
        ∀ {x' y' : W ≃ₗᵢ[ℂ] W},
          Finite ↥(Subgroup.closure ({x', y'} : Set (W ≃ₗᵢ[ℂ] W))) →
          ‖ContinuousLinearMap.id ℂ W - (x'.toContinuousLinearEquiv : W →L[ℂ] W)‖ < 1 / 2 →
          ‖ContinuousLinearMap.id ℂ W - (y'.toContinuousLinearEquiv : W →L[ℂ] W)‖ < 1 / 2 →
          x' * y' = y' * x' := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ _ _ hdim x' y' hfin' hx' hy'
      by_cases hsub : Subsingleton W
      · ext w
        exact Subsingleton.elim _ _
      · have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub
        by_cases hx_sc : isScalarIso x'
        · obtain ⟨c, hc⟩ := hx_sc
          ext w
          have hxw : ∀ u : W, x' u = c • u := fun u ↦ by
            simpa using LinearMap.congr_fun hc u
          change x' (y' w) = y' (x' w)
          rw [hxw (y' w), hxw w, y'.map_smul]
        · let H : Subgroup (W ≃ₗᵢ[ℂ] W) := Subgroup.closure ({x', y'} : Set (W ≃ₗᵢ[ℂ] W))
          let _ : Fintype H := Fintype.ofFinite H
          let S : Finset H := Finset.univ.filter (fun g : H ↦ ¬ isScalarIso g.1)
          have hxH : x' ∈ H := Subgroup.subset_closure (by simp)
          have hyH : y' ∈ H := Subgroup.subset_closure (by simp)
          have hS_ne : S.Nonempty := ⟨⟨x', hxH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_sc⟩⟩
          let distId : H → ℝ := fun g ↦
            ‖ContinuousLinearMap.id ℂ W - (g.1.toContinuousLinearEquiv : W →L[ℂ] W)‖
          obtain ⟨z_mem, hz_mem, hz_min⟩ := Finset.exists_min_image S distId hS_ne
          let z : W ≃ₗᵢ[ℂ] W := z_mem.1
          have hzH : z ∈ H := z_mem.2
          have hz_ns : ¬ isScalarIso z := (Finset.mem_filter.mp hz_mem).2
          have hz_min' :
              ∀ g ∈ H, ¬ isScalarIso g →
                ‖ContinuousLinearMap.id ℂ W - (z.toContinuousLinearEquiv : W →L[ℂ] W)‖ ≤
                  ‖ContinuousLinearMap.id ℂ W - (g.toContinuousLinearEquiv : W →L[ℂ] W)‖ := by
            intro g hgH hg_ns
            exact hz_min ⟨g, hgH⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_ns⟩)
          have hxz : x' * z = z * x' :=
            commutes_with_minimal_nonscalar hxH hzH hz_ns hz_min' hx'
          have hyz : y' * z = z * y' :=
            commutes_with_minimal_nonscalar hyH hzH hz_ns hz_min' hy'
          have hz_fin : IsOfFinOrder z := by
            have hz_mem_fin : IsOfFinOrder z_mem := isOfFinOrder_of_finite z_mem
            exact MonoidHom.isOfFinOrder H.subtype hz_mem_fin
          have hspan :
              ⨆ μ : ℂ, Module.End.eigenspace (z.toLinearEquiv : Module.End ℂ W) μ = ⊤ :=
            iSup_eigenspace_eq_top_of_isOfFinOrder z hz_fin
          have heq_locus :
              LinearMap.eqLocus
                ((x' * y' : W ≃ₗᵢ[ℂ] W).toLinearEquiv : Module.End ℂ W)
                ((y' * x' : W ≃ₗᵢ[ℂ] W).toLinearEquiv : Module.End ℂ W) = ⊤ := by
            rw [eq_top_iff, ← hspan]
            refine iSup_le fun μ ↦ ?_
            let U : Submodule ℂ W := Module.End.eigenspace (z.toLinearEquiv : Module.End ℂ W) μ
            have hxU : ∀ u ∈ U, x' u ∈ U := eigenspace_invariant_of_commute hxz μ
            have hxU_inv : ∀ u ∈ U, x'⁻¹ u ∈ U :=
              eigenspace_invariant_of_commute (Commute.inv_left hxz).eq μ
            have hyU : ∀ u ∈ U, y' u ∈ U := eigenspace_invariant_of_commute hyz μ
            have hyU_inv : ∀ u ∈ U, y'⁻¹ u ∈ U :=
              eigenspace_invariant_of_commute (Commute.inv_left hyz).eq μ
            let x_U : U ≃ₗᵢ[ℂ] U := restrictLinearIsometryEquiv U x' hxU hxU_inv
            let y_U : U ≃ₗᵢ[ℂ] U := restrictLinearIsometryEquiv U y' hyU hyU_inv
            have hdim_lt : Module.finrank ℂ U < n := by
              rw [← hdim]
              exact finrank_eigenspace_lt_of_not_scalar _ hz_ns μ
            have hfin_U :
                Finite ↥(Subgroup.closure ({x_U, y_U} : Set (U ≃ₗᵢ[ℂ] U))) :=
              finite_closure_restrict_of_commute hfin' U hxU hxU_inv hyU hyU_inv
            have hx_U :
                ‖ContinuousLinearMap.id ℂ U - (x_U.toContinuousLinearEquiv : U →L[ℂ] U)‖ < 1 / 2 :=
              (opNorm_restrict_id_sub_le U x' hxU hxU_inv).trans_lt hx'
            have hy_U :
                ‖ContinuousLinearMap.id ℂ U - (y_U.toContinuousLinearEquiv : U →L[ℂ] U)‖ < 1 / 2 :=
              (opNorm_restrict_id_sub_le U y' hyU hyU_inv).trans_lt hy'
            have hcomm_U : x_U * y_U = y_U * x_U :=
              ih (Module.finrank ℂ U) hdim_lt rfl hfin_U hx_U hy_U
            intro u hu
            rw [LinearMap.mem_eqLocus]
            have hval :
                (((x_U * y_U) ⟨u, hu⟩ : U) : W) = (((y_U * x_U) ⟨u, hu⟩ : U) : W) := by
              rw [hcomm_U]
            simpa [x_U, y_U] using hval
          ext w
          have hw : w ∈ LinearMap.eqLocus
              ((x' * y' : W ≃ₗᵢ[ℂ] W).toLinearEquiv : Module.End ℂ W)
              ((y' * x' : W ≃ₗᵢ[ℂ] W).toLinearEquiv : Module.End ℂ W) := by
            rw [heq_locus]
            exact Submodule.mem_top
          exact LinearMap.mem_eqLocus.mp hw
  exact hind (Module.finrank ℂ V) rfl hfin hx hy

end CommutingElements

end Papers.arxiv_2603_15813
