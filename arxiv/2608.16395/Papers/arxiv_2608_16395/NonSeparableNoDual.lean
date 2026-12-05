module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Dannemüller, Tim Netzer, "Operator
   Systems in Duality", arXiv:2608.16395, https://arxiv.org/abs/2608.16395. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16395.BoundedOperatorsDuality

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.HilbertSum

/-!
# Faithful States and Non-Separable Obstructions to Operator System Duality

Formalization of Section 3.7 (Lemma 3.10 `\label{lem:state}` and Corollary 3.11) from Markus
Dannemüller and Tim Netzer, *Operator Systems in Duality* (`arXiv:2608.16395`), building on
`Papers.arxiv_2608_16395.BoundedOperatorsDuality`:
- `IsFaithfulState`: predicate that a real linear functional `φ : V →ₗ[ℝ] ℝ` is a faithful state on
  an order-unit cone `(C, e)`.
- `exists_faithful_state_of_isConicPairing` (**Lemma 3.10**, lines 858–882):
  any order-unit cone `C ⊆ V` in conic duality with an order-unit cone `D ⊆ W` admits a faithful
  state (obtained by normalizing `v ↦ B v e_W`).
- `not_exists_faithful_state_boundedOperators` and
  `not_exists_operatorSystemDuality_boundedOperators_of_not_separableSpace`
  (**Corollary 3.11**, lines 884–892): for a non-separable complex Hilbert space `H`, `B(H)`
  admits no faithful state and hence no dual operator system.

## Source correspondence

- `duality.tex`, Section 3.7 (`\label{lem:state}`, lines 856–892).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder

namespace Papers.arxiv_2608_16395

section NonSeparableNoDual

/-- Predicate that a real linear functional `φ : V →ₗ[ℝ] ℝ` is a faithful state on an
order-unit cone `(C, e)` (Section 3.7, lines 858–882). -/
def IsFaithfulState {V : Type*} [AddCommGroup V] [Module ℝ V] (C : PointedCone ℝ V) (e : V)
    (φ : V →ₗ[ℝ] ℝ) : Prop :=
  φ e = 1 ∧ (∀ v ∈ C, 0 ≤ φ v) ∧ (∀ v ∈ C, φ v = 0 → v = 0)

/-- **Lemma 3.10 (`\label{lem:state}`, lines 858–882)**: if order-unit cones `C ⊆ V` and `D ⊆ W`
are in conic duality with order units `e_V` and `e_W`, then `C` admits a faithful state. -/
theorem exists_faithful_state_of_isConicPairing {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [Nontrivial V] [AddCommGroup W] [Module ℝ W] {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    {C : PointedCone ℝ V} {D : PointedCone ℝ W} (hCD : IsConicPairing B C D)
    {e_V : V} (he_V : IsOrderUnit C e_V) {e_W : W} (he_W : IsOrderUnit D e_W) :
    ∃ φ : V →ₗ[ℝ] ℝ, IsFaithfulState C e_V φ := by
  let ψ : V →ₗ[ℝ] ℝ := B.flip e_W
  have hψ_nonneg : ∀ v ∈ C, 0 ≤ ψ v := fun v hv ↦ by
    have heD : e_W ∈ (PointedCone.dual B (C : Set V) : Set W) := by rw [← hCD.1]; exact he_W.1
    exact heD hv
  have hψ_faith : ∀ c ∈ C, ψ c = 0 → c = 0 := fun c hc hc0 ↦ by
    refine hB.1 c fun w ↦ ?_
    obtain ⟨r, _, hrw⟩ := he_W.2 w; obtain ⟨s, _, hsw⟩ := he_W.2 (-w)
    rw [← sub_eq_add_neg] at hsw
    have h1 : 0 ≤ B c (r • e_W + w) := by
      have : r • e_W + w ∈ PointedCone.dual B (C : Set V) := by rw [← hCD.1]; exact hrw
      exact this hc
    have h2 : 0 ≤ B c (s • e_W - w) := by
      have : s • e_W - w ∈ PointedCone.dual B (C : Set V) := by rw [← hCD.1]; exact hsw
      exact this hc
    simp only [map_add, map_sub, map_smul, smul_eq_mul] at h1 h2
    have hce : B c e_W = 0 := hc0
    rw [hce, mul_zero, zero_add] at h1; rw [hce, mul_zero, zero_sub] at h2; linarith
  have he_ne0 : e_V ≠ 0 := fun h0 ↦ by
    have hsal := salient_of_isConicPairing_of_orderUnit hB.symm hCD.symm he_W
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨r, _, hrv⟩ := he_V.2 v; obtain ⟨s, _, hsv⟩ := he_V.2 (-v)
    rw [h0, smul_zero, zero_add] at hrv hsv; exact hv (hsal v hrv hsv)
  have hψ_pos : 0 < ψ e_V := lt_of_le_of_ne (hψ_nonneg e_V he_V.1)
    (Ne.symm fun h0 ↦ he_ne0 (hψ_faith e_V he_V.1 h0))
  refine ⟨(ψ e_V)⁻¹ • ψ, by simp [inv_mul_cancel₀ hψ_pos.ne'],
    fun v hv ↦ mul_nonneg (inv_nonneg.mpr hψ_pos.le) (hψ_nonneg v hv),
    fun v hv hv0 ↦ ?_⟩
  simp only [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero, hψ_pos.ne',
    false_or] at hv0
  exact hψ_faith v hv hv0

/-- **Corollary 3.11 (first part, line 889)**: for a non-separable Hilbert space `H`, `B(H)`
admits no faithful state. -/
theorem not_exists_faithful_state_boundedOperators (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hsep : ¬ TopologicalSpace.SeparableSpace H) :
    ¬ ∃ φ : HerSpace 1 (selfAdjoint (H →L[ℂ] H)) →ₗ[ℝ] ℝ,
      IsFaithfulState ((boundedOperatorsOpSys H).cone 1)
        (herUnit 1 (boundedOperatorsOpSys H).unit) φ := by
  rintro ⟨φ, hφ1, hφ_nn, hφ_faith⟩
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  have hw_uncountable : ¬ Countable w := fun hw ↦ by
    have : Countable w := hw
    have : TopologicalSpace.SeparableSpace (lp (fun _ : w ↦ ℂ) 2) :=
      lp.separableSpace (by norm_num)
    exact hsep (b.repr.symm.surjective.denseRange.separableSpace b.repr.symm.continuous)
  have hmem1 : ∀ T : selfAdjoint (H →L[ℂ] H), (T : H →L[ℂ] H).IsPositive →
      herUnit 1 T ∈ (boundedOperatorsOpSys H).cone 1 := fun T hT ↦ by
    change herSpaceToBoundedMatrix H 1 (1 ⊗ₜ[ℝ] T) ∈ boundedMatrixPosCone H 1
    intro ξ
    have hsum : (∑ i : Fin 1, ∑ j : Fin 1,
        ContinuousLinearMap.adjoint (ξ i) * herSpaceToBoundedMatrix H 1 (1 ⊗ₜ[ℝ] T) i j * ξ j) =
        ContinuousLinearMap.adjoint (ξ 0) * (T : H →L[ℂ] H) * ξ 0 := by
      simp [Finset.univ_unique, Fin.default_eq_zero, herSpaceToBoundedMatrix_tmul_apply]
    rw [hsum, ContinuousLinearMap.isPositive_iff']
    refine ⟨?_, fun u ↦ ?_⟩
    · rw [isSelfAdjoint_iff, star_mul, star_mul, T.2.star_eq,
        ContinuousLinearMap.star_eq_adjoint (ξ 0),
        ContinuousLinearMap.star_eq_adjoint (ContinuousLinearMap.adjoint (ξ 0)),
        ContinuousLinearMap.adjoint_adjoint, mul_assoc]
    · simpa [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_left] using
        ((ContinuousLinearMap.isPositive_iff' _).mp hT).2 (ξ 0 u)
  let P : w → selfAdjoint (H →L[ℂ] H) := fun i ↦
    ⟨InnerProductSpace.rankOne ℂ (b i) (b i),
      ((ContinuousLinearMap.isPositive_iff' _).mp
        (InnerProductSpace.isPositive_rankOne_self (b i))).1⟩
  have hP_mem : ∀ i : w, herUnit 1 (P i) ∈ (boundedOperatorsOpSys H).cone 1 := fun i ↦
    hmem1 (P i) (InnerProductSpace.isPositive_rankOne_self (b i))
  have hP_ne0 : ∀ i : w, herUnit 1 (P i) ≠ 0 := fun i h0 ↦ by
    have hPi0 : (P i : H →L[ℂ] H) = 0 := by
      simpa [herUnit_def, herSpaceToBoundedMatrix_tmul_apply] using
        congrFun (congrFun (congrArg (herSpaceToBoundedMatrix H 1) h0) 0) 0
    have hbi : (b i : H) = 0 := by
      simpa [P, InnerProductSpace.rankOne_apply, b.orthonormal.1 i] using
        congrArg (fun T : H →L[ℂ] H ↦ T (b i)) hPi0
    have hnorm := b.orthonormal.1 i; simp [hbi] at hnorm
  have hsum_le : ∀ F : Finset w, ∑ i ∈ F, φ (herUnit 1 (P i)) ≤ 1 := fun F ↦ by
    let unitSA : selfAdjoint (H →L[ℂ] H) := (boundedOperatorsOpSys H).unit
    have hsub_pos : ((unitSA - ∑ i ∈ F, P i : selfAdjoint (H →L[ℂ] H)) :
        H →L[ℂ] H).IsPositive := by
      rw [ContinuousLinearMap.isPositive_iff']
      refine ⟨(unitSA - ∑ i ∈ F, P i).2, fun x ↦ ?_⟩
      have hcoe_sum : ((∑ i ∈ F, P i : selfAdjoint (H →L[ℂ] H)) : H →L[ℂ] H) =
          ∑ i ∈ F, (P i : H →L[ℂ] H) := by
        induction F using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih => rw [Finset.sum_cons, AddSubgroup.coe_add, ih, Finset.sum_cons]
      rw [AddSubgroup.coe_sub, hcoe_sum]
      change 0 ≤ inner ℂ (((1 : H →L[ℂ] H) - ∑ i ∈ F, (P i : H →L[ℂ] H)) x) x
      simp only [sub_apply, one_apply_eq_self, sum_apply,
        P, InnerProductSpace.rankOne_apply, inner_sub_left, sum_inner, inner_smul_left,
        RCLike.conj_mul, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow]
      rw [Complex.nonneg_iff]
      exact ⟨by
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
        have hbessel := b.orthonormal.sum_inner_products_le x (s := F)
        linarith, by simp [Complex.sub_im, Complex.im_sum, sq]⟩
    have hnn_sub := hφ_nn _ (hmem1 (unitSA - ∑ i ∈ F, P i) hsub_pos)
    rw [herUnit_def, TensorProduct.tmul_sub, TensorProduct.tmul_sum, map_sub, map_sum,
      ← herUnit_def 1 unitSA, hφ1] at hnn_sub
    simp_rw [← herUnit_def 1] at hnn_sub
    linarith
  have hsupp : {i : w | φ (herUnit 1 (P i)) ≠ 0}.Countable :=
    (summable_of_sum_le (fun i ↦ hφ_nn _ (hP_mem i)) hsum_le).countable_support
  have huniv : ({i : w | φ (herUnit 1 (P i)) ≠ 0} : Set w) = Set.univ := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact fun h0 ↦ hP_ne0 i (hφ_faith _ (hP_mem i) h0)
  rw [huniv, Set.countable_univ_iff] at hsupp
  exact hw_uncountable hsupp

/-- **Corollary 3.11 (lines 884–892)**: if `H` is a non-separable complex Hilbert space, then
`B(H)` admits no dual operator system. -/
theorem not_exists_operatorSystemDuality_boundedOperators_of_not_separableSpace (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hsep : ¬ TopologicalSpace.SeparableSpace H) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (D : OperatorSystem W) :
    IsEmpty (OperatorSystemDuality (boundedOperatorsOpSys H) D) := by
  refine ⟨fun d ↦ ?_⟩
  have hntH : Nontrivial H := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub; exact hsep inferInstance
  have hnt1 : Nontrivial (HerSpace 1 (selfAdjoint (H →L[ℂ] H))) := by
    refine ⟨⟨0, herUnit 1 ⟨1, IsSelfAdjoint.one _⟩, fun h0 ↦ ?_⟩⟩
    have h10 : (1 : H →L[ℂ] H) = 0 := by
      simpa [herUnit_def, herSpaceToBoundedMatrix_tmul_apply] using
        congrFun (congrFun (congrArg (herSpaceToBoundedMatrix H 1) h0.symm) 0) 0
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact hx (by simpa using congrArg (fun T : H →L[ℂ] H ↦ T x) h10)
  obtain ⟨ψ, hψ1, hψ_nn, hψ_faith⟩ := exists_faithful_state_of_isConicPairing
    (isDualPair_matrixDualPairing d.isDualPair 1) (d.levelwise_conic 1)
    (e_V := herUnit 1 (boundedOperatorsOpSys H).unit)
    ⟨by rw [← (boundedOperatorsOpSys H).aous_unit, ← (boundedOperatorsOpSys H).aous_cone]
        exact ((boundedOperatorsOpSys H).aous 1).unit_mem,
      fun x ↦ by
        rw [← (boundedOperatorsOpSys H).aous_unit, ← (boundedOperatorsOpSys H).aous_cone]
        exact ((boundedOperatorsOpSys H).aous 1).orderUnit x⟩
    (e_W := herUnit 1 D.unit)
    ⟨by rw [← D.aous_unit, ← D.aous_cone]; exact (D.aous 1).unit_mem,
      fun y ↦ by rw [← D.aous_unit, ← D.aous_cone]; exact (D.aous 1).orderUnit y⟩
  exact not_exists_faithful_state_boundedOperators H hsep ⟨ψ, hψ1, hψ_nn, hψ_faith⟩

end NonSeparableNoDual

end Papers.arxiv_2608_16395
