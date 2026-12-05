module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Luhao Xue, Xiaoming Yuan, and
   Hangrui Yue, "Optimization on Affine-Transversal Hilbert Submanifolds: Part I -- Theoretical
   Foundations", arXiv:2607.10861, https://arxiv.org/abs/2607.10861. Original paper copyright
   (c) 2026 Yongcun Song, Luhao Xue, Xiaoming Yuan, and Hangrui Yue, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2607_10861.Operators
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Calculus.TangentCone.Chart
import TauCeti.Analysis.Calculus.TransverseIntersection

/-!
# Transversality, Submersion, and Feasible Manifold Structure

Formalization of Section 3.1 of Yongcun Song, Luhao Xue, Xiaoming Yuan, and Hangrui Yue,
*Optimization on Affine-Transversal Hilbert Submanifolds: Part I -- Theoretical Foundations*
(`arXiv:2607.10861`, `Part_I_Final.tex`):

1. Transversality of `M` and the affine slice `B x = c` and its equivalence with the submersion
   property of `B|_M` (`IsTransversalAt`, `IsSubmersionAt`, `isTransversalAt_iff_isSubmersionAt`).
2. Constructive right inverse `R_x = P_x B^* L_x⁻¹` and tangent splitting under invertibility of
   `L_x = B P_x B^*` (Proposition 3.1), yielding the `C^2` Hilbert-submanifold slice-chart
   structure and tangent space `T_x M^B = T_x M ∩ ker B` of `M^B` (Corollary 3.1), together with
   Remark 3.2 in the orthogonal-projection case.

## Main declarations

- `Papers.arxiv_2607_10861.IsTransversalAt`
- `Papers.arxiv_2607_10861.IsSubmersionAt`
- `Papers.arxiv_2607_10861.tangentSpace_sup_ker_eq_top_iff_surjective`
- `Papers.arxiv_2607_10861.isTransversalAt_iff_isSubmersionAt`
- `Papers.arxiv_2607_10861.submersionRightInverse`
- `Papers.arxiv_2607_10861.restrictedTangentOp_comp_submersionRightInverse`
- `Papers.arxiv_2607_10861.isSubmersionAt_of_isInvertible`
- `Papers.arxiv_2607_10861.isSubmersionAt_of_isCouplingInvertible`
- `Papers.arxiv_2607_10861.feasibleSet_exists_sliceChart`
- `Papers.arxiv_2607_10861.feasibleSubmanifold`
- `Papers.arxiv_2607_10861.span_tangentConeAt_feasibleSet_eq`
- `Papers.arxiv_2607_10861.couplingOp_eq_restrictedTangentOp_comp_adjoint`
- `Papers.arxiv_2607_10861.inner_couplingOp_self_eq_norm_adjoint_sq`
- `Papers.arxiv_2607_10861.isInvertible_couplingOp_tfae_of_isSelfAdjoint`

## Source correspondence

- Transversality `(3.2)` vs submersion `(3.4)`: `IsTransversalAt`, `IsSubmersionAt`,
  `tangentSpace_sup_ker_eq_top_iff_surjective`, `isTransversalAt_iff_isSubmersionAt`.
- Proposition 3.1 (`prop:submersion-induced-by-Lx`): `submersionRightInverse`,
  `restrictedTangentOp_comp_submersionRightInverse`, `isSubmersionAt_of_isInvertible`,
  `isSubmersionAt_of_isCouplingInvertible`.
- Corollary 3.1 (`cor:MB manifold`): `feasibleSet_exists_sliceChart`, `feasibleSubmanifold`,
  `span_tangentConeAt_feasibleSet_eq`.
- Remark 3.2 (`rem:equivalence of transversal and invertible`):
  `couplingOp_eq_restrictedTangentOp_comp_adjoint`,
  `inner_couplingOp_self_eq_norm_adjoint_sq`,
  `isInvertible_couplingOp_tfae_of_isSelfAdjoint`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10861

open Filter Topology
open scoped InnerProductSpace ContDiff

section TransversalitySubmersion

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Condition `(3.2)`: transversality of `M` and the affine slice `{x | B x = c}` at `x`, meaning
`T_x M + ker B = E` and `T_x M ∩ ker B` is topologically complemented (splits) in `T_x M`. -/
def IsTransversalAt (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y) (x : E) :
    Prop :=
  M.tangentSpace x ⊔ LinearMap.ker (B.op : E →ₗ[ℝ] Y) = ⊤ ∧
    ((feasibleTangent M B x).comap (M.tangentSpace x).subtype).ClosedComplemented

/-- Unfolding lemma for `IsTransversalAt`. -/
theorem isTransversalAt_def (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y)
    (x : E) :
    IsTransversalAt M B x ↔
      M.tangentSpace x ⊔ LinearMap.ker (B.op : E →ₗ[ℝ] Y) = ⊤ ∧
        ((feasibleTangent M B x).comap (M.tangentSpace x).subtype).ClosedComplemented :=
  Iff.rfl

/-- Condition `(3.4)`: `B|_M` is a submersion at `x`, meaning the restricted tangent map
`S_x : (M.tangentSpace x).topologicalClosure →L[ℝ] Y` is surjective and its kernel splits. -/
def IsSubmersionAt (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y) (x : E) :
    Prop :=
  Function.Surjective (restrictedTangentOp M B x) ∧
    (LinearMap.ker (restrictedTangentOp M B x :
      (M.tangentSpace x).topologicalClosure →ₗ[ℝ] Y)).ClosedComplemented

/-- Unfolding lemma for `IsSubmersionAt`. -/
theorem isSubmersionAt_def (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y)
    (x : E) :
    IsSubmersionAt M B x ↔
      Function.Surjective (restrictedTangentOp M B x) ∧
        (LinearMap.ker (restrictedTangentOp M B x :
          (M.tangentSpace x).topologicalClosure →ₗ[ℝ] Y)).ClosedComplemented :=
  Iff.rfl

/-- At `x ∈ M.carrier`, surjectivity of `S_x = B|_{T_x M}` is equivalent to `T_x M + ker B = E`. -/
theorem tangentSpace_sup_ker_eq_top_iff_surjective {M : EmbeddedHilbertSubmanifold E}
    {B : AffineConstraint E Y} {x : E} (hx : x ∈ M.carrier) :
    M.tangentSpace x ⊔ LinearMap.ker (B.op : E →ₗ[ℝ] Y) = ⊤ ↔
      Function.Surjective (restrictedTangentOp M B x) := by
  constructor
  · intro hsup y
    obtain ⟨e, he⟩ := B.surjective y
    have hemem : e ∈ M.tangentSpace x ⊔ LinearMap.ker (B.op : E →ₗ[ℝ] Y) := by
      rw [hsup]
      exact Submodule.mem_top
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hemem
    refine ⟨⟨v, Submodule.le_topologicalClosure _ hv⟩, ?_⟩
    change B.op v = y
    rw [← he, map_add, show B.op w = 0 from LinearMap.mem_ker.mp hw, add_zero]
  · intro hsurj
    rw [eq_top_iff]
    intro e _
    obtain ⟨⟨v, hv⟩, hBv⟩ := hsurj (B.op e)
    have hv' : v ∈ M.tangentSpace x := (M.topologicalClosure_tangentSpace hx).le hv
    have hker : e - v ∈ LinearMap.ker (B.op : E →ₗ[ℝ] Y) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, restrictedTangentOp_apply] at *
      rw [hBv, sub_self]
    have heq : v + (e - v) = e := add_sub_cancel v e
    rw [← heq]
    exact Submodule.add_mem_sup hv' hker

/-- Equivalence between the transversality condition `(3.2)` and the submersion condition `(3.4)`
at any `x ∈ M.carrier`. -/
theorem isTransversalAt_iff_isSubmersionAt {M : EmbeddedHilbertSubmanifold E}
    {B : AffineConstraint E Y} {x : E} (hx : x ∈ M.carrier) :
    IsTransversalAt M B x ↔ IsSubmersionAt M B x := by
  have hkerClosed : IsClosed (((restrictedTangentOp M B x).ker) :
      Set (M.tangentSpace x).topologicalClosure) :=
    (restrictedTangentOp M B x).isClosed_ker
  have hkerComp : (LinearMap.ker (restrictedTangentOp M B x :
      (M.tangentSpace x).topologicalClosure →ₗ[ℝ] Y)).ClosedComplemented := by
    have : CompleteSpace (LinearMap.ker (restrictedTangentOp M B x :
        (M.tangentSpace x).topologicalClosure →ₗ[ℝ] Y)) := hkerClosed.completeSpace_coe
    exact (LinearMap.ker (restrictedTangentOp M B x :
      (M.tangentSpace x).topologicalClosure →ₗ[ℝ] Y)).isTopCompl_orthogonal.closedComplemented
  have hfeqClosed :
      IsClosed (((feasibleTangent M B x).comap (M.tangentSpace x).subtype) :
        Set (M.tangentSpace x)) :=
    (isClosed_feasibleTangent B hx).preimage continuous_subtype_val
  have hfeqComp :
      ((feasibleTangent M B x).comap (M.tangentSpace x).subtype).ClosedComplemented := by
    have : CompleteSpace (M.tangentSpace x) := M.completeSpace_tangentSpace hx
    have : CompleteSpace ((feasibleTangent M B x).comap (M.tangentSpace x).subtype) :=
      hfeqClosed.completeSpace_coe
    exact ((feasibleTangent M B x).comap
      (M.tangentSpace x).subtype).isTopCompl_orthogonal.closedComplemented
  constructor
  · rintro ⟨hsup, _⟩
    exact ⟨(tangentSpace_sup_ker_eq_top_iff_surjective hx).mp hsup, hkerComp⟩
  · rintro ⟨hsurj, _⟩
    exact ⟨(tangentSpace_sup_ker_eq_top_iff_surjective hx).mpr hsurj, hfeqComp⟩

/-- Constructive right inverse `R_x = P_x B^* L_x⁻¹ : Y →L[ℝ] (M.tangentSpace x).topologicalClosure`
to `S_x = B|_{T_x M}` when `x ∈ M.carrier`. -/
noncomputable def submersionRightInverse {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) (x : E) :
    Y →L[ℝ] (M.tangentSpace x).topologicalClosure :=
  ((M.tangentSpace x).topologicalClosure.orthogonalProjectionOnto).comp
    ((P.proj x).comp (B.op.adjoint.comp (couplingOp P B x).inverse))

/-- Defining formula for `submersionRightInverse`. -/
theorem submersionRightInverse_def {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) (x : E) :
    submersionRightInverse P B x =
      ((M.tangentSpace x).topologicalClosure.orthogonalProjectionOnto).comp
        ((P.proj x).comp (B.op.adjoint.comp (couplingOp P B x).inverse)) :=
  rfl

/-- Evaluation of `submersionRightInverse` at `x ∈ M.carrier` as a vector in `E`. -/
@[simp]
theorem coe_submersionRightInverse_apply {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier)
    (η : Y) :
    (submersionRightInverse P B x η : E) =
      P.proj x (B.op.adjoint ((couplingOp P B x).inverse η)) := by
  have hmem : P.proj x (B.op.adjoint ((couplingOp P B x).inverse η)) ∈
      (M.tangentSpace x).topologicalClosure :=
    Submodule.le_topologicalClosure _ (P.proj_mem x hx _)
  change ((M.tangentSpace x).topologicalClosure.orthogonalProjectionOnto
    (P.proj x (B.op.adjoint ((couplingOp P B x).inverse η))) : E) = _
  rw [Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.starProjection_eq_self_iff.mpr hmem]

/-- When `L_x` is invertible at `x ∈ M.carrier`, `submersionRightInverse P B x` is a bounded right
inverse to `restrictedTangentOp M B x`. -/
theorem restrictedTangentOp_comp_submersionRightInverse {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) :
    (restrictedTangentOp M B x).comp (submersionRightInverse P B x) =
      ContinuousLinearMap.id ℝ Y := by
  ext η
  simp only [ContinuousLinearMap.comp_apply, restrictedTangentOp_apply,
    coe_submersionRightInverse_apply P B hx, ContinuousLinearMap.id_apply]
  change (couplingOp P B x) ((couplingOp P B x).inverse η) = η
  exact hL.self_apply_inverse η

/-- Proposition 3.1 (`prop:submersion-induced-by-Lx`), pointwise form: if `x ∈ M.carrier` and
`L_x` is invertible, then `S_x = B|_{T_x M}` is surjective, its kernel splits directly as
`ker S_x ⊕ range R_x = ⊤`, and `IsSubmersionAt M B x` holds. -/
theorem isSubmersionAt_of_isInvertible {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) :
    IsSubmersionAt M B x ∧
      IsCompl
        (LinearMap.ker (restrictedTangentOp M B x :
          (M.tangentSpace x).topologicalClosure →ₗ[ℝ] Y))
        (LinearMap.range (submersionRightInverse P B x :
          Y →ₗ[ℝ] (M.tangentSpace x).topologicalClosure)) := by
  have hcomp := restrictedTangentOp_comp_submersionRightInverse P B hx hL
  have hsurj : Function.Surjective (restrictedTangentOp M B x) := by
    intro η
    refine ⟨submersionRightInverse P B x η, ?_⟩
    exact DFunLike.congr_fun hcomp η
  have hcompl : IsCompl
      (LinearMap.ker (restrictedTangentOp M B x :
        (M.tangentSpace x).topologicalClosure →ₗ[ℝ] Y))
      (LinearMap.range (submersionRightInverse P B x :
        Y →ₗ[ℝ] (M.tangentSpace x).topologicalClosure)) := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]
      ext v
      simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_range,
        Submodule.mem_bot, ContinuousLinearMap.coe_coe]
      constructor
      · rintro ⟨hSv, ⟨η, rfl⟩⟩
        have hη : η = 0 := by
          have := DFunLike.congr_fun hcomp η
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
          rw [hSv] at this
          exact this.symm
        rw [hη, map_zero]
      · rintro rfl
        exact ⟨map_zero _, ⟨0, map_zero _⟩⟩
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hdecomp : v = (v - submersionRightInverse P B x (restrictedTangentOp M B x v)) +
          submersionRightInverse P B x (restrictedTangentOp M B x v) := by
        abel
      rw [hdecomp]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
        have := DFunLike.congr_fun hcomp (restrictedTangentOp M B x v)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
        rw [this, sub_self]
      · exact LinearMap.mem_range_self _ _
  have hkerClosed : IsClosed (((restrictedTangentOp M B x).ker) :
      Set (M.tangentSpace x).topologicalClosure) :=
    (restrictedTangentOp M B x).isClosed_ker
  have hkerComp : (LinearMap.ker (restrictedTangentOp M B x :
      (M.tangentSpace x).topologicalClosure →ₗ[ℝ] Y)).ClosedComplemented := by
    have : CompleteSpace (LinearMap.ker (restrictedTangentOp M B x :
        (M.tangentSpace x).topologicalClosure →ₗ[ℝ] Y)) := hkerClosed.completeSpace_coe
    exact (LinearMap.ker (restrictedTangentOp M B x :
      (M.tangentSpace x).topologicalClosure →ₗ[ℝ] Y)).isTopCompl_orthogonal.closedComplemented
  exact ⟨⟨hsurj, hkerComp⟩, hcompl⟩

/-- Proposition 3.1 (`prop:submersion-induced-by-Lx`), global form under Assumption 3.1. -/
theorem isSubmersionAt_of_isCouplingInvertible {M : EmbeddedHilbertSubmanifold E}
    {P : SubmanifoldProjection M} {B : AffineConstraint E Y} (hInv : IsCouplingInvertible P B)
    {x : E} (hx : x ∈ feasibleSet M B) : IsSubmersionAt M B x :=
  (isSubmersionAt_of_isInvertible P B hx.1 (hInv x hx)).1

/-- Corollary 3.1 (`cor:MB manifold`), slice-chart form: at every `x ∈ feasibleSet M B` where
`L_x` is invertible, there exists a `C^2` ambient slice chart flattening `feasibleSet M B` onto
`feasibleTangent M B x`. -/
theorem feasibleSet_exists_sliceChart {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {x : E}
    (hx : x ∈ feasibleSet M B) (hL : (couplingOp P B x).IsInvertible) :
    ∃ e : OpenPartialHomeomorph E E,
      x ∈ e.source ∧
      (∀ z ∈ e.source, ContDiffAt ℝ 2 (e : E → E) z) ∧
      (∀ z ∈ e.target, ContDiffAt ℝ 2 (e.symm : E → E) z) ∧
      TauCeti.IsSliceChart e ((feasibleTangent M B x : Submodule ℝ E) : Set E)
        (feasibleSet M B) := by
  obtain ⟨L, e₁, hLclosed, hxe₁, he₁, he₁s, hslice₁⟩ := M.exists_sliceChart x hx.1
  have hLcomp : L.ClosedComplemented := by
    have : CompleteSpace L := hLclosed.completeSpace_coe
    exact L.isTopCompl_orthogonal.closedComplemented
  have hkerComp : (B.op.ker).ClosedComplemented := by
    have : CompleteSpace B.op.ker := B.isClosed_ker_op.completeSpace_coe
    exact B.op.ker.isTopCompl_orthogonal.closedComplemented
  have hIcomp : (Submodule.span ℝ (tangentConeAt ℝ M.carrier x) ⊓
      (B.op : E →L[ℝ] Y).ker).ClosedComplemented := by
    change (feasibleTangent M B x).ClosedComplemented
    exact closedComplemented_feasibleTangent B hx.1
  have hsub := (isSubmersionAt_of_isInvertible P B hx.1 hL).1
  have htrans := (isTransversalAt_iff_isSubmersionAt hx.1).mpr hsub
  have htr : Submodule.span ℝ (tangentConeAt ℝ M.carrier x) ⊔ (B.op : E →L[ℝ] Y).ker = ⊤ :=
    htrans.1
  let g : E → Y := fun z ↦ B.op z - B.rhs
  have hgStrict : HasStrictFDerivAt g B.op x :=
    B.op.hasStrictFDerivAt.sub_const B.rhs
  have hgCont : ∀ z ∈ (Set.univ : Set E), ContDiffAt ℝ 2 g z := fun z _ ↦
    (B.op.contDiff.sub contDiff_const).contDiffAt
  have hgy : g x = 0 := sub_eq_zero.mpr hx.2
  have hpre : M.carrier ∩ g ⁻¹' {0} = feasibleSet M B := by
    ext z
    simp [g, sub_eq_zero]
  have hs₁ : DifferentiableAt ℝ (e₁.symm : E → E) (e₁ x) :=
    (he₁s (e₁ x) (e₁.map_source hxe₁)).differentiableAt (by norm_num)
  obtain ⟨e, hxe, he, hes, hslice⟩ :=
    TauCeti.exists_isSliceChart_inter_preimage_zero (n := (2 : ℕ∞ω)) (by decide) hslice₁ hxe₁
      he₁ hs₁ hgStrict B.range_op_eq_top hgy isOpen_univ (Set.mem_univ x) hgCont htr hLcomp
      hkerComp hIcomp
  rw [hpre] at hslice
  exact ⟨e, hxe, he, hes, hslice⟩

/-- Corollary 3.1 (`cor:MB manifold`), bundled form: under Assumption 3.1
(`IsCouplingInvertible P B`), `feasibleSet M B` is an `EmbeddedHilbertSubmanifold E`. -/
noncomputable def feasibleSubmanifold {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (hInv : IsCouplingInvertible P B) : EmbeddedHilbertSubmanifold E where
  carrier := feasibleSet M B
  exists_sliceChart x hx := by
    obtain ⟨e, hxe, he, hes, hslice⟩ :=
      feasibleSet_exists_sliceChart P B hx (hInv x hx)
    exact ⟨feasibleTangent M B x, e, isClosed_feasibleTangent B hx.1, hxe, he, hes, hslice⟩

/-- The carrier of `feasibleSubmanifold P B hInv` is `feasibleSet M B`. -/
@[simp]
theorem feasibleSubmanifold_carrier {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (hInv : IsCouplingInvertible P B) :
    (feasibleSubmanifold P B hInv).carrier = feasibleSet M B :=
  rfl

/-- Corollary 3.1 (`cor:MB manifold`), equation `(3.6)`: the intrinsic tangent space
`Submodule.span ℝ (tangentConeAt ℝ (feasibleSet M B) x)` equals
`feasibleTangent M B x = T_x M ∩ ker B`. -/
theorem span_tangentConeAt_feasibleSet_eq {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {x : E}
    (hx : x ∈ feasibleSet M B) (hL : (couplingOp P B x).IsInvertible) :
    Submodule.span ℝ (tangentConeAt ℝ (feasibleSet M B) x) = feasibleTangent M B x := by
  obtain ⟨L, e₁, hLclosed, hxe₁, he₁, he₁s, hslice₁⟩ := M.exists_sliceChart x hx.1
  have hLcomp : L.ClosedComplemented := by
    have : CompleteSpace L := hLclosed.completeSpace_coe
    exact L.isTopCompl_orthogonal.closedComplemented
  have hkerComp : (B.op.ker).ClosedComplemented := by
    have : CompleteSpace B.op.ker := B.isClosed_ker_op.completeSpace_coe
    exact B.op.ker.isTopCompl_orthogonal.closedComplemented
  have hIcomp : (Submodule.span ℝ (tangentConeAt ℝ M.carrier x) ⊓
      (B.op : E →L[ℝ] Y).ker).ClosedComplemented :=
    closedComplemented_feasibleTangent B hx.1
  have htr : Submodule.span ℝ (tangentConeAt ℝ M.carrier x) ⊔ (B.op : E →L[ℝ] Y).ker = ⊤ :=
    ((isTransversalAt_iff_isSubmersionAt hx.1).mpr
      (isSubmersionAt_of_isInvertible P B hx.1 hL).1).1
  let g : E → Y := fun z ↦ B.op z - B.rhs
  have hgStrict : HasStrictFDerivAt g B.op x :=
    B.op.hasStrictFDerivAt.sub_const B.rhs
  have hgCont : ∀ z ∈ (Set.univ : Set E), ContDiffAt ℝ 2 g z := fun z _ ↦
    (B.op.contDiff.sub contDiff_const).contDiffAt
  have hgy : g x = 0 := sub_eq_zero.mpr hx.2
  have hpre : M.carrier ∩ g ⁻¹' {0} = feasibleSet M B := by
    ext z
    simp [g, sub_eq_zero]
  have hs₁ : DifferentiableAt ℝ (e₁.symm : E → E) (e₁ x) :=
    (he₁s (e₁ x) (e₁.map_source hxe₁)).differentiableAt (by norm_num)
  rw [← hpre]
  exact TauCeti.span_tangentConeAt_inter_preimage_zero (n := (2 : ℕ∞ω)) (by decide) hslice₁ hxe₁
    he₁ hs₁ hgStrict B.range_op_eq_top hgy isOpen_univ (Set.mem_univ x) hgCont htr hLcomp
    hkerComp hIcomp

/-- When `P.proj x` is self-adjoint (orthogonal projection onto `T_x M`),
`L_x = S_x ∘L S_x.adjoint`. -/
theorem couplingOp_eq_restrictedTangentOp_comp_adjoint {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier)
    (hSA : IsSelfAdjoint (P.proj x)) :
    couplingOp P B x = (restrictedTangentOp M B x).comp (restrictedTangentOp M B x).adjoint := by
  have : CompleteSpace (M.tangentSpace x).topologicalClosure :=
    (M.topologicalClosure_tangentSpace hx).symm ▸ M.completeSpace_tangentSpace hx
  have hPx : P.proj x = (M.tangentSpace x).topologicalClosure.starProjection :=
    (P.isSelfAdjoint_proj_iff hx).mp hSA
  have hadj : ∀ η : Y,
      ((restrictedTangentOp M B x).adjoint η : E) = P.proj x (B.op.adjoint η) := by
    intro η
    rw [hPx]
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      ((restrictedTangentOp M B x).adjoint η).2 fun w hw ↦ ?_
    rw [inner_sub_left]
    have hw1 : ⟪B.op.adjoint η, w⟫_ℝ = ⟪η, B.op w⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_left B.op w η
    have hw2 : ⟪((restrictedTangentOp M B x).adjoint η : E), w⟫_ℝ =
        ⟪η, B.op w⟫_ℝ := by
      change ⟪(restrictedTangentOp M B x).adjoint η, (⟨w, hw⟩ :
        (M.tangentSpace x).topologicalClosure)⟫_ℝ = _
      rw [ContinuousLinearMap.adjoint_inner_left]
      rfl
    rw [hw1, hw2, sub_self]
  ext η
  simp only [couplingOp_apply, ContinuousLinearMap.comp_apply, restrictedTangentOp_apply,
    hadj η]

/-- In the orthogonal-projection case at `x ∈ M.carrier`, the quadratic form of `L_x` equals
`‖S_x^* δ‖^2`. -/
theorem inner_couplingOp_self_eq_norm_adjoint_sq {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier)
    (hSA : IsSelfAdjoint (P.proj x)) (δ : Y) :
    ⟪couplingOp P B x δ, δ⟫_ℝ = ‖(restrictedTangentOp M B x).adjoint δ‖ ^ 2 := by
  have : CompleteSpace (M.tangentSpace x).topologicalClosure :=
    (M.topologicalClosure_tangentSpace hx).symm ▸ M.completeSpace_tangentSpace hx
  rw [couplingOp_eq_restrictedTangentOp_comp_adjoint P B hx hSA,
    ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right (restrictedTangentOp M B x),
    real_inner_self_eq_norm_sq]

/-- Remark 3.2 (`rem:equivalence of transversal and invertible`): when `P.proj x` is orthogonal at
`x ∈ M.carrier`, the invertibility of `L_x`, the submersion/transversality of `B|_M` at `x`, and
coercivity `(L_x δ, δ) ≥ C_x ‖δ‖^2` are pairwise equivalent. -/
theorem isInvertible_couplingOp_tfae_of_isSelfAdjoint {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier)
    (hSA : IsSelfAdjoint (P.proj x)) :
    [ (couplingOp P B x).IsInvertible,
      IsSubmersionAt M B x,
      IsTransversalAt M B x,
      ∃ C > 0, ∀ δ : Y, C * ‖δ‖ ^ 2 ≤ ⟪couplingOp P B x δ, δ⟫_ℝ ].TFAE := by
  have : CompleteSpace (M.tangentSpace x).topologicalClosure :=
    (M.topologicalClosure_tangentSpace hx).symm ▸ M.completeSpace_tangentSpace hx
  tfae_have 1 → 2 := fun hL ↦ (isSubmersionAt_of_isInvertible P B hx hL).1
  tfae_have 2 ↔ 3 := (isTransversalAt_iff_isSubmersionAt hx).symm
  tfae_have 2 → 4 := by
    rintro ⟨hsurj, _⟩
    obtain ⟨K, hK, hpre⟩ := (restrictedTangentOp M B x).exists_preimage_norm_le hsurj
    refine ⟨(K⁻¹) ^ 2, sq_pos_of_pos (inv_pos.mpr hK), fun δ ↦ ?_⟩
    rw [inner_couplingOp_self_eq_norm_adjoint_sq P B hx hSA δ]
    have hlow : K⁻¹ * ‖δ‖ ≤ ‖(restrictedTangentOp M B x).adjoint δ‖ := by
      by_cases hδ : δ = 0
      · simp [hδ]
      · obtain ⟨v, hv, hvn⟩ := hpre δ
        have hnorm : 0 < ‖δ‖ := norm_pos_iff.mpr hδ
        have hsq : ‖δ‖ * ‖δ‖ ≤ ‖(restrictedTangentOp M B x).adjoint δ‖ * (K * ‖δ‖) := by
          calc
            ‖δ‖ * ‖δ‖ = ⟪δ, δ⟫_ℝ := (real_inner_self_eq_norm_mul_norm δ).symm
            _ = ⟪δ, restrictedTangentOp M B x v⟫_ℝ := by rw [hv]
            _ = ⟪(restrictedTangentOp M B x).adjoint δ, v⟫_ℝ :=
                (ContinuousLinearMap.adjoint_inner_left _ v δ).symm
            _ ≤ ‖(restrictedTangentOp M B x).adjoint δ‖ * ‖v‖ := real_inner_le_norm _ _
            _ ≤ ‖(restrictedTangentOp M B x).adjoint δ‖ * (K * ‖δ‖) := by gcongr
        have hle : ‖δ‖ ≤ ‖(restrictedTangentOp M B x).adjoint δ‖ * K := by
          nlinarith [norm_nonneg ((restrictedTangentOp M B x).adjoint δ)]
        exact (inv_mul_le_iff₀ hK).mpr (by linarith)
    have hsq : (K⁻¹ * ‖δ‖) ^ 2 ≤ ‖(restrictedTangentOp M B x).adjoint δ‖ ^ 2 := by
      have h0 : 0 ≤ K⁻¹ * ‖δ‖ := by positivity
      nlinarith
    simpa [mul_pow] using hsq
  tfae_have 4 → 1 := by
    rintro ⟨C, hC, hcoer⟩
    let Bform : Y →L[ℝ] Y →L[ℝ] ℝ :=
      (innerSL ℝ : Y →L[ℝ] Y →L[ℝ] ℝ).bilinearComp (couplingOp P B x) (ContinuousLinearMap.id ℝ Y)
    have hBcoer : IsCoercive Bform := by
      refine ⟨C, hC, fun δ ↦ ?_⟩
      change C * ‖δ‖ * ‖δ‖ ≤ ⟪couplingOp P B x δ, δ⟫_ℝ
      simpa [mul_assoc, sq] using hcoer δ
    let e := hBcoer.continuousLinearEquivOfBilin
    have heq : (e : Y →L[ℝ] Y) = couplingOp P B x := by
      ext1 u
      refine ext_inner_right ℝ fun v ↦ ?_
      change ⟪hBcoer.continuousLinearEquivOfBilin u, v⟫_ℝ = ⟪couplingOp P B x u, v⟫_ℝ
      rw [hBcoer.continuousLinearEquivOfBilin_apply]
      rfl
    exact ⟨e, heq⟩
  tfae_finish

end TransversalitySubmersion

end Papers.arxiv_2607_10861
