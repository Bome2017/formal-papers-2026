module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakshmi Kanta Dey, Subhadip Pal, "On the
   geometry of $G$-norm", arXiv:2603.20796, https://arxiv.org/abs/2603.20796. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20796.Preliminaries
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Hilbert Space Applications of the $G$-Norm and Relative Spear Operators

This module formalizes Subsection 3.2 (up to the Hilbert space characterization of `M_G`) of
Lakshmi Kanta Dey and Subhadip Pal, *On the geometry of $G$-norm* (`arXiv:2603.20796`), under
standard Lean axioms, together with concrete intended-domain witnesses on
`EuclideanSpace 𝕜 (Fin 2)`.

## Main declarations

* `IsRelativeSpearOperator.isPartialIsometry`: every relative spear operator between
  finite-dimensional Hilbert spaces is a partial isometry.
* `adjoint_apply_apply_eq_of_mem_normAttainingSet`,
  `adjoint_apply_apply_eq_of_mem_span_closure`, `norm_apply_eq_of_mem_span_closure`,
  `inner_apply_eq_zero_of_mem_orthogonal`, `norm_sq_apply_eq_add_orthogonal`: isometric behavior
  of a norm-one operator `G` on `E = \overline{\mathrm{span}}(M_G)` and orthogonal splitting of
  `‖G x‖^2`.
* `tfae_normAttaining_gNorm_eq_sSup` and its pairwise equivalences: for a norm-attaining operator
  `G : H →L[𝕜] H` with `‖G‖ = 1` on a Hilbert space `H`, equivalence of
  `sup {‖G x‖ : x ∈ S_H ∩ Eᗮ} < 1`, closeness to `E` for near-norm-attaining unit vectors, and
  `‖T‖_G = sup_{x ∈ M_G} ‖T x‖` for all `T : H →L[𝕜] H`.
* Concrete non-vacuity witnesses on `EuclideanSpace 𝕜 (Fin 2)`.

## Source correspondence

* Subsection 3.2 (`arXiv:2603.20796`, Hilbert space applications and further properties):
  - Theorem 3.12: `IsRelativeSpearOperator.isPartialIsometry`.
  - Distance and structural lemmas: `infDist_coe_submodule_eq_norm_sub_starProjection`,
    `norm_apply_eq_of_mem_span_closure`, `inner_apply_eq_zero_of_mem_orthogonal`,
    `norm_sq_apply_eq_add_orthogonal`.
  - Theorem 3.13: `tfae_normAttaining_gNorm_eq_sSup`.
-/

@[expose] public section
noncomputable section

open Filter Metric Set Topology
open scoped ComplexOrder InnerProduct InnerProductSpace

namespace Papers.arxiv_2603_20796

/-! ### Finite-dimensional relative spear operators are partial isometries -/

section FiniteDimHilbert

private lemma singularValues_le_one_of_opNorm_eq_one
    {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [FiniteDimensional 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [FiniteDimensional 𝕜 H₂]
    {G : H₁ →L[𝕜] H₂} (hG : ‖G‖ = 1) (i : ℕ) :
    (G : H₁ →ₗ[𝕜] H₂).singularValues i ≤ 1 := by
  refine LinearMap.singularValues_le_of_norm_apply_le zero_le_one (fun x ↦ ?_) i
  simpa [hG] using G.le_opNorm x

private lemma norm_sq_apply_eq_sum_singularValues_sq
    {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [FiniteDimensional 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [FiniteDimensional 𝕜 H₂]
    (G : H₁ →L[𝕜] H₂) (x : H₁) :
    ‖G x‖ ^ 2 = ∑ j : Fin (Module.finrank 𝕜 H₁),
      (G : H₁ →ₗ[𝕜] H₂).singularValues j ^ 2 *
        ‖⟪(G : H₁ →ₗ[𝕜] H₂).rightSingularBasis j, x⟫_𝕜‖ ^ 2 := by
  let A : H₁ →ₗ[𝕜] H₂ := G
  let v := A.rightSingularBasis
  have hinner : ⟪G x, G x⟫_𝕜 = ∑ j : Fin (Module.finrank 𝕜 H₁),
      (((A.singularValues j ^ 2 * ‖⟪v j, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)) := by
    calc ⟪G x, G x⟫_𝕜
        = ⟪A (∑ j : Fin (Module.finrank 𝕜 H₁), ⟪v j, x⟫_𝕜 • v j), A x⟫_𝕜 := by
          rw [v.sum_repr' x]; rfl
      _ = ∑ j : Fin (Module.finrank 𝕜 H₁), starRingEnd 𝕜 ⟪v j, x⟫_𝕜 * ⟪A (v j), A x⟫_𝕜 := by
          simp only [map_sum, map_smul, sum_inner, inner_smul_left]
      _ = ∑ j : Fin (Module.finrank 𝕜 H₁),
            starRingEnd 𝕜 ⟪v j, x⟫_𝕜 * (((A.singularValues j ^ 2 : ℝ) : 𝕜) * ⟪v j, x⟫_𝕜) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [A.inner_apply_rightSingularBasis j x]
      _ = ∑ j : Fin (Module.finrank 𝕜 H₁),
            (((A.singularValues j ^ 2 * ‖⟪v j, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hmul : starRingEnd 𝕜 ⟪v j, x⟫_𝕜 * ⟪v j, x⟫_𝕜 =
              ((‖⟪v j, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
            rw [RCLike.conj_mul]; norm_cast
          rw [mul_left_comm, hmul]; norm_cast
  have hre := congrArg RCLike.re hinner
  rw [inner_self_eq_norm_sq, map_sum] at hre
  simpa only [RCLike.ofReal_re] using hre

private lemma singularValue_zero_eq_one_of_opNorm_eq_one
    {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [FiniteDimensional 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [FiniteDimensional 𝕜 H₂]
    {G : H₁ →L[𝕜] H₂} (hG : ‖G‖ = 1) :
    (G : H₁ →ₗ[𝕜] H₂).singularValues 0 = 1 := by
  have hN : Nontrivial H₁ := nontrivial_domain_of_norm_eq_one hG
  have hpos : 0 < Module.finrank 𝕜 H₁ := Module.finrank_pos
  let A : H₁ →ₗ[𝕜] H₂ := G
  refine le_antisymm (singularValues_le_one_of_opNorm_eq_one hG 0) ?_
  have hbound : ‖G‖ ≤ A.singularValues 0 := by
    refine G.opNorm_le_bound (A.singularValues_nonneg 0) fun x ↦ ?_
    have hsq : ‖G x‖ ^ 2 ≤ (A.singularValues 0 * ‖x‖) ^ 2 := by
      rw [norm_sq_apply_eq_sum_singularValues_sq G x, mul_pow]
      calc ∑ j : Fin (Module.finrank 𝕜 H₁),
              A.singularValues j ^ 2 * ‖⟪A.rightSingularBasis j, x⟫_𝕜‖ ^ 2
          ≤ ∑ j : Fin (Module.finrank 𝕜 H₁),
              A.singularValues 0 ^ 2 * ‖⟪A.rightSingularBasis j, x⟫_𝕜‖ ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (A.sq_singularValues_antitone (Nat.zero_le j)) (sq_nonneg _)
        _ = A.singularValues 0 ^ 2 *
              ∑ j : Fin (Module.finrank 𝕜 H₁), ‖⟪A.rightSingularBasis j, x⟫_𝕜‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = A.singularValues 0 ^ 2 * ‖x‖ ^ 2 := by
            congr 1
            exact A.rightSingularBasis.sum_sq_norm_inner_right x
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (A.singularValues_nonneg 0) (norm_nonneg _)) two_ne_zero).mp hsq
  simpa [hG] using hbound

private lemma isPartialIsometry_of_singularValues_zero_or_one
    {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [FiniteDimensional 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] [FiniteDimensional 𝕜 H₂]
    {G : H₁ →L[𝕜] H₂}
    (hσ : ∀ i : Fin (Module.finrank 𝕜 H₁),
      (G : H₁ →ₗ[𝕜] H₂).singularValues i = 0 ∨
        (G : H₁ →ₗ[𝕜] H₂).singularValues i = 1) :
    G.IsPartialIsometry := by
  rw [ContinuousLinearMap.isPartialIsometry_iff_isStarProjection_adjoint_comp_self]
  let A : H₁ →ₗ[𝕜] H₂ := G
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.coe_inj]
    refine A.rightSingularBasis.toBasis.ext fun i ↦ ?_
    have hadj : ((G† ∘L G : H₁ →L[𝕜] H₁) : H₁ →ₗ[𝕜] H₁) = A.adjoint ∘ₗ A := by
      ext x
      refine ext_inner_right 𝕜 fun y ↦ ?_
      simp [A, ContinuousLinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left]
    simp only [OrthonormalBasis.coe_toBasis]
    change ((G† ∘L G : H₁ →L[𝕜] H₁) : H₁ →ₗ[𝕜] H₁)
        (((G† ∘L G : H₁ →L[𝕜] H₁) : H₁ →ₗ[𝕜] H₁) (A.rightSingularBasis i)) =
      ((G† ∘L G : H₁ →L[𝕜] H₁) : H₁ →ₗ[𝕜] H₁) (A.rightSingularBasis i)
    rw [hadj, A.adjoint_comp_self_rightSingularBasis i, map_smul,
      A.adjoint_comp_self_rightSingularBasis i, smul_smul]
    have hi : A.singularValues i = 0 ∨ A.singularValues i = 1 := hσ i
    rcases hi with h0 | h1
    · simp [h0]
    · simp [h1]
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- Every relative spear operator between finite-dimensional Hilbert spaces is a partial
isometry. -/
theorem IsRelativeSpearOperator.isPartialIsometry
    {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [FiniteDimensional 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] [FiniteDimensional 𝕜 H₂]
    {G : H₁ →L[𝕜] H₂} (hG_spear : IsRelativeSpearOperator G) :
    G.IsPartialIsometry := by
  have hG : ‖G‖ = 1 := hG_spear.1
  have hN₁ : Nontrivial H₁ := nontrivial_domain_of_norm_eq_one hG
  have hpos : 0 < Module.finrank 𝕜 H₁ := Module.finrank_pos
  let A : H₁ →ₗ[𝕜] H₂ := G
  by_contra hnot
  have hex : ∃ i : Fin (Module.finrank 𝕜 H₁),
      0 < A.singularValues i ∧ A.singularValues i < 1 := by
    by_contra! hall
    refine hnot (isPartialIsometry_of_singularValues_zero_or_one fun i ↦ ?_)
    have h0 : 0 ≤ A.singularValues i := A.singularValues_nonneg i
    have h1 : A.singularValues i ≤ 1 := singularValues_le_one_of_opNorm_eq_one hG i
    rcases eq_or_lt_of_le h0 with h0' | h0'
    · exact Or.inl h0'.symm
    · exact Or.inr (le_antisymm h1 (hall i h0'))
  classical
  let P : ℕ → Prop := fun k ↦ ∃ hk : k < Module.finrank 𝕜 H₁, A.singularValues k < 1
  have hP_ex : ∃ k, P k := by
    rcases hex with ⟨i, -, hi1⟩
    exact ⟨i, i.isLt, hi1⟩
  let k₀ := Nat.find hP_ex
  have hk₀_spec : P k₀ := Nat.find_spec hP_ex
  let i₀ : Fin (Module.finrank 𝕜 H₁) := ⟨k₀, hk₀_spec.1⟩
  have hi₀_lt : A.singularValues i₀ < 1 := hk₀_spec.2
  have hi₀_pos : 0 < A.singularValues i₀ := by
    rcases hex with ⟨i, hi0, hi1⟩
    have hle : k₀ ≤ i := Nat.find_min' hP_ex ⟨i.isLt, hi1⟩
    exact hi0.trans_le (A.singularValues_antitone hle)
  let v₀ : H₁ := A.rightSingularBasis ⟨0, hpos⟩
  let u₀ : H₂ := A.leftSingularVector i₀
  have hv₀_norm : ‖v₀‖ = 1 := A.rightSingularBasis.norm_eq_one ⟨0, hpos⟩
  have hu₀_norm : ‖u₀‖ = 1 := by
    simpa [u₀] using A.orthonormal_leftSingularVector.1 ⟨i₀, hi₀_pos.ne'⟩
  let T : H₁ →L[𝕜] H₂ :=
    ContinuousLinearMap.smulRight (InnerProductSpace.toDual 𝕜 H₁ v₀) u₀
  have hT_norm_le : ‖T‖ ≤ 1 := by
    refine T.opNorm_le_bound zero_le_one fun x ↦ ?_
    simp only [T, ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
      norm_smul, hu₀_norm, mul_one, one_mul]
    exact (norm_inner_le_norm v₀ x).trans_eq (by rw [hv₀_norm, one_mul])
  have hGv₀ : ‖G v₀‖ = 1 := by
    simpa [A, v₀, singularValue_zero_eq_one_of_opNorm_eq_one hG] using
      A.norm_apply_rightSingularBasis ⟨0, hpos⟩
  have hTv₀ : ‖T v₀‖ = 1 := by
    simp [T, InnerProductSpace.toDual_apply_apply, hv₀_norm, hu₀_norm]
  have hgNorm_T : gNorm G T = 1 := by
    refine le_antisymm ((gNorm_le_opNorm G T).trans hT_norm_le) ?_
    rw [gNorm_eq_sSup_of_finiteDimensional hG T]
    refine le_csSup ?_ ⟨v₀, hv₀_norm, hGv₀, hTv₀⟩
    exact ⟨‖T‖, by rintro _ ⟨x, hx, -, rfl⟩; exact (T.le_opNorm x).trans_eq (by rw [hx, mul_one])⟩
  have hrelRange_zero : ∀ z ∈ relNumericalRange G T, z = 0 := by
    intro z hz
    rw [relNumericalRange_eq_of_finiteDimensional hG T] at hz
    rcases hz with ⟨x, y', hx, hy', hy'Gx, rfl⟩
    let y : H₂ := (InnerProductSpace.toDual 𝕜 H₂).symm y'
    have hy_norm : ‖y‖ = 1 := by
      simpa [y] using hy'
    have hy_apply (w : H₂) : y' w = ⟪y, w⟫_𝕜 := by
      rw [← (InnerProductSpace.toDual 𝕜 H₂).apply_symm_apply y']
      rfl
    have hyGx : ⟪y, G x⟫_𝕜 = 1 := by simpa [hy_apply] using hy'Gx
    have hGx_le : ‖G x‖ ≤ 1 := (G.le_opNorm x).trans_eq (by rw [hG, hx, mul_one])
    have hdiff_sq : ‖y - G x‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq (𝕜 := 𝕜), hy_norm, hyGx, RCLike.one_re]
      nlinarith [hGx_le, norm_nonneg (G x)]
    have hdiff_zero : y - G x = 0 := by
      rw [← norm_eq_zero]
      exact sq_eq_zero_iff.mp (le_antisymm hdiff_sq (sq_nonneg _))
    have hy_eq : y = G x := sub_eq_zero.mp hdiff_zero
    have hGx_norm : ‖G x‖ = 1 := by rw [← hy_eq, hy_norm]
    have hsum_zero : ∑ j : Fin (Module.finrank 𝕜 H₁),
        (1 - A.singularValues j ^ 2) * ‖⟪A.rightSingularBasis j, x⟫_𝕜‖ ^ 2 = 0 := by
      have hparseval := A.rightSingularBasis.sum_sq_norm_inner_right x
      have hGnorm := norm_sq_apply_eq_sum_singularValues_sq G x
      rw [hx, one_pow] at hparseval
      rw [hGx_norm, one_pow] at hGnorm
      calc ∑ j : Fin (Module.finrank 𝕜 H₁),
              (1 - A.singularValues j ^ 2) * ‖⟪A.rightSingularBasis j, x⟫_𝕜‖ ^ 2
          = ∑ j : Fin (Module.finrank 𝕜 H₁),
              (‖⟪A.rightSingularBasis j, x⟫_𝕜‖ ^ 2 -
                A.singularValues j ^ 2 * ‖⟪A.rightSingularBasis j, x⟫_𝕜‖ ^ 2) := by
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ j : Fin (Module.finrank 𝕜 H₁), ‖⟪A.rightSingularBasis j, x⟫_𝕜‖ ^ 2) -
              (∑ j : Fin (Module.finrank 𝕜 H₁),
                A.singularValues j ^ 2 * ‖⟪A.rightSingularBasis j, x⟫_𝕜‖ ^ 2) := by
            rw [Finset.sum_sub_distrib]
        _ = 1 - 1 := by rw [hparseval, hGnorm]
        _ = 0 := sub_self 1
    have hterm_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin (Module.finrank 𝕜 H₁))),
        0 ≤ (1 - A.singularValues j ^ 2) * ‖⟪A.rightSingularBasis j, x⟫_𝕜‖ ^ 2 := by
      intro j _
      have hj_le : A.singularValues j ≤ 1 := singularValues_le_one_of_opNorm_eq_one hG j
      have hj_sq : A.singularValues j ^ 2 ≤ 1 := by
        nlinarith [A.singularValues_nonneg j]
      exact mul_nonneg (sub_nonneg.mpr hj_sq) (sq_nonneg _)
    have hi₀_term := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero i₀
      (Finset.mem_univ i₀)
    have hfactor_pos : 0 < 1 - A.singularValues i₀ ^ 2 := by
      have : A.singularValues i₀ ^ 2 < 1 := by nlinarith [hi₀_pos.le, hi₀_lt]
      linarith
    have hinner_zero : ⟪A.rightSingularBasis i₀, x⟫_𝕜 = 0 := by
      rcases mul_eq_zero.mp hi₀_term with h1 | h2
      · linarith
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
    have hyu₀ : ⟪y, u₀⟫_𝕜 = 0 := by
      have hu₀y : ⟪u₀, y⟫_𝕜 = 0 := by
        rw [hy_eq]
        change ⟪A.leftSingularVector i₀, A x⟫_𝕜 = 0
        rw [← LinearMap.adjoint_inner_left, A.adjoint_leftSingularVector i₀,
          inner_smul_left, RCLike.conj_ofReal, hinner_zero, mul_zero]
      rw [← inner_conj_symm, hu₀y, map_zero]
    rw [hy_apply]
    simp [T, InnerProductSpace.toDual_apply_apply, inner_smul_right, hyu₀]
  have hrelRad_zero : relNumericalRadius G T = 0 := by
    refine le_antisymm ?_ (relNumericalRadius_nonneg G T)
    rw [relNumericalRadius_def]
    rcases (relNumericalRange G T).eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      simp [hrelRange_zero z hz]
  have heq := hG_spear.2 T
  linarith

end FiniteDimHilbert

/-! ### Norm-attaining characterization in Hilbert spaces -/

section NormAttainingHilbert

/-- The metric distance from `x` to a submodule `E` admitting an orthogonal projection equals
`‖x - E.starProjection x‖`. -/
theorem infDist_coe_submodule_eq_norm_sub_starProjection
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (E : Submodule 𝕜 H) [E.HasOrthogonalProjection] (x : H) :
    Metric.infDist x (E : Set H) = ‖x - E.starProjection x‖ := by
  let p := E.starProjection x
  refine le_antisymm ?_ ?_
  · exact (Metric.infDist_le_dist_of_mem (E.starProjection_apply_mem x)).trans_eq (dist_eq_norm x p)
  · refine (Metric.le_infDist ⟨(0 : H), E.zero_mem⟩).mpr fun y hy ↦ ?_
    have hpy : p - y ∈ E := sub_mem (E.starProjection_apply_mem x) hy
    have hxp : x - p ∈ Eᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have horth : ⟪x - p, p - y⟫_𝕜 = 0 := (Submodule.mem_orthogonal' E (x - p)).mp hxp (p - y) hpy
    have hsq : ‖x - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hadd : x - y = (x - p) + (p - y) := by abel
      have hpyth : ‖(x - p) + (p - y)‖ ^ 2 = ‖x - p‖ ^ 2 + ‖p - y‖ ^ 2 := by
        simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
      rw [hadd, hpyth]
      linarith [sq_nonneg ‖p - y‖]
    rw [dist_eq_norm]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- If `‖G‖ = 1` and `x ∈ normAttainingSet G`, then `(G†) (G x) = x`. -/
theorem adjoint_apply_apply_eq_of_mem_normAttainingSet
    {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    {G : H₁ →L[𝕜] H₂} (hG : ‖G‖ = 1) {x : H₁} (hx : x ∈ normAttainingSet G) :
    (G†) (G x) = x := by
  have hx1 : ‖x‖ = 1 := hx.1
  have hGx1 : ‖G x‖ = 1 := hx.2.trans hG
  have hadj_le : ‖(G†) (G x)‖ ≤ 1 := by
    calc ‖(G†) (G x)‖ ≤ ‖G†‖ * ‖G x‖ := (G†).le_opNorm (G x)
      _ = ‖G‖ * ‖G x‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ = 1 := by rw [hG, hGx1, mul_one]
  have hinner : ⟪x, (G†) (G x)⟫_𝕜 = 1 := by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, hGx1,
      RCLike.ofReal_one, one_pow]
  have hsq : ‖x - (G†) (G x)‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq (𝕜 := 𝕜), hx1, hinner, RCLike.one_re]
    nlinarith [hadj_le, norm_nonneg ((G†) (G x))]
  have hzero : ‖x - (G†) (G x)‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

/-- If `‖G‖ = 1`, then `(G†) (G u) = u` for every `u ∈ \overline{\mathrm{span}}(M_G)`. -/
theorem adjoint_apply_apply_eq_of_mem_span_closure
    {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    {G : H₁ →L[𝕜] H₂} (hG : ‖G‖ = 1) {u : H₁}
    (hu : u ∈ (Submodule.span 𝕜 (normAttainingSet G)).topologicalClosure) :
    (G†) (G u) = u := by
  let L : Submodule 𝕜 H₁ := LinearMap.eqLocus ((G† ∘L G : H₁ →L[𝕜] H₁) : H₁ →ₗ[𝕜] H₁)
    (LinearMap.id : H₁ →ₗ[𝕜] H₁)
  have hL_closed : IsClosed (L : Set H₁) :=
    isClosed_eq ((G† ∘L G).continuous) continuous_id
  have hspan : Submodule.span 𝕜 (normAttainingSet G) ≤ L :=
    Submodule.span_le.mpr fun x hx ↦ adjoint_apply_apply_eq_of_mem_normAttainingSet hG hx
  have hclosure : (Submodule.span 𝕜 (normAttainingSet G)).topologicalClosure ≤ L :=
    Submodule.topologicalClosure_minimal _ hspan hL_closed
  exact hclosure hu

/-- If `‖G‖ = 1`, then `G` acts isometrically on `\overline{\mathrm{span}}(M_G)`. -/
theorem norm_apply_eq_of_mem_span_closure
    {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    {G : H₁ →L[𝕜] H₂} (hG : ‖G‖ = 1) {u : H₁}
    (hu : u ∈ (Submodule.span 𝕜 (normAttainingSet G)).topologicalClosure) :
    ‖G u‖ = ‖u‖ := by
  have hinner : ⟪G u, G u⟫_𝕜 = ⟪u, u⟫_𝕜 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_apply_apply_eq_of_mem_span_closure hG hu]
  have hre := congrArg RCLike.re hinner
  simp only [inner_self_eq_norm_sq] at hre
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre

/-- If `‖G‖ = 1`, then `G` maps `E = \overline{\mathrm{span}}(M_G)` and `Eᗮ` into orthogonal
vectors: `⟪G u, G v⟫_𝕜 = 0`. -/
theorem inner_apply_eq_zero_of_mem_orthogonal
    {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    {G : H₁ →L[𝕜] H₂} (hG : ‖G‖ = 1) {u v : H₁}
    (hu : u ∈ (Submodule.span 𝕜 (normAttainingSet G)).topologicalClosure)
    (hv : v ∈ ((Submodule.span 𝕜 (normAttainingSet G)).topologicalClosure)ᗮ) :
    ⟪G u, G v⟫_𝕜 = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_apply_apply_eq_of_mem_span_closure hG hu]
  exact (Submodule.mem_orthogonal _ v).mp hv u hu

/-- Orthogonal splitting of `‖G x‖ ^ 2` along `E = \overline{\mathrm{span}}(M_G)` and `Eᗮ`. -/
theorem norm_sq_apply_eq_add_orthogonal
    {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    {G : H₁ →L[𝕜] H₂} (hG : ‖G‖ = 1) (x : H₁) :
    let E := (Submodule.span 𝕜 (normAttainingSet G)).topologicalClosure
    ‖G x‖ ^ 2 = ‖E.starProjection x‖ ^ 2 + ‖G (x - E.starProjection x)‖ ^ 2 := by
  intro E
  have : CompleteSpace E := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let u := E.starProjection x
  let v := x - E.starProjection x
  have hu : u ∈ E := E.starProjection_apply_mem x
  have hv : v ∈ Eᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hsplit : x = u + v := by simp [u, v]
  have horth : ⟪G u, G v⟫_𝕜 = 0 := inner_apply_eq_zero_of_mem_orthogonal hG hu hv
  have hpyth : ‖G u + G v‖ ^ 2 = ‖G u‖ ^ 2 + ‖G v‖ ^ 2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  calc ‖G x‖ ^ 2 = ‖G u + G v‖ ^ 2 := by rw [hsplit, map_add]
    _ = ‖G u‖ ^ 2 + ‖G v‖ ^ 2 := hpyth
    _ = ‖u‖ ^ 2 + ‖G v‖ ^ 2 := by rw [norm_apply_eq_of_mem_span_closure hG hu]

/-- Characterization of when the `G`-norm of every bounded operator on a Hilbert space `H` is
given by its supremum on the norm-attaining set `M_G`, assuming `M_G` is nonempty and
`‖G‖ = 1`. -/
theorem tfae_normAttaining_gNorm_eq_sSup
    {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {G : H →L[𝕜] H} (hG : ‖G‖ = 1) (hM : (normAttainingSet G).Nonempty) :
    let E : Submodule 𝕜 H := (Submodule.span 𝕜 (normAttainingSet G)).topologicalClosure
    [ sSup ((fun x : H ↦ ‖G x‖) '' (Metric.sphere (0 : H) 1 ∩ (Eᗮ : Set H))) < 1,
      ∀ ε > 0, ∃ δ > 0, ∀ x : H, ‖x‖ = 1 → 1 - δ < ‖G x‖ →
        Metric.infDist x (E : Set H) < ε,
      ∀ T : H →L[𝕜] H, gNorm G T = sSup ((fun x : H ↦ ‖T x‖) '' normAttainingSet G)
    ].TFAE := by
  intro E
  have : CompleteSpace E := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  tfae_have 1 → 2 := by
    intro h1 ε hε
    set γ := sSup ((fun x : H ↦ ‖G x‖) '' (Metric.sphere (0 : H) 1 ∩ (Eᗮ : Set H)))
    have hγ_nonneg : 0 ≤ γ := by
      rcases (Metric.sphere (0 : H) 1 ∩ (Eᗮ : Set H)).eq_empty_or_nonempty with hemp | _
      · simp [γ, hemp]
      · exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
    have hγ_bdd : BddAbove ((fun x : H ↦ ‖G x‖) '' (Metric.sphere (0 : H) 1 ∩ (Eᗮ : Set H))) :=
      ⟨1, by rintro _ ⟨x, hx, rfl⟩
             exact (G.le_opNorm x).trans_eq (by rw [hG, mem_sphere_zero_iff_norm.mp hx.1, mul_one])⟩
    have hGv_bound : ∀ v ∈ Eᗮ, ‖G v‖ ≤ γ * ‖v‖ := by
      intro v hv
      rcases eq_or_ne v 0 with rfl | hv0
      · simp
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let w : H := (‖v‖ : 𝕜)⁻¹ • v
        have hw_norm : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hv_pos.ne']
        have hw_mem : w ∈ Metric.sphere (0 : H) 1 ∩ (Eᗮ : Set H) :=
          ⟨mem_sphere_zero_iff_norm.mpr hw_norm, Eᗮ.smul_mem _ hv⟩
        have hGw_le : ‖G w‖ ≤ γ := le_csSup hγ_bdd ⟨w, hw_mem, rfl⟩
        have hGw : ‖G v‖ = ‖v‖ * ‖G w‖ := by
          simp only [w, map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv_pos]
          rw [← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul]
        rw [hGw, mul_comm]
        exact mul_le_mul_of_nonneg_right hGw_le hv_pos.le
    have h1mγ_pos : 0 < 1 - γ ^ 2 := by nlinarith
    set ε' := min ε 1
    have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
    set δ := min (1 / 2 : ℝ) ((1 - γ ^ 2) * ε' ^ 2 / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    refine ⟨δ, hδ_pos, fun x hx hGx ↦ ?_⟩
    rw [infDist_coe_submodule_eq_norm_sub_starProjection]
    set u := E.starProjection x
    set v := x - E.starProjection x
    have hu : u ∈ E := E.starProjection_apply_mem x
    have hv : v ∈ Eᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have horth : ⟪u, v⟫_𝕜 = 0 := (Submodule.mem_orthogonal E v).mp hv u hu
    have hnorm_split : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := by
      have hadd : x = u + v := by simp [u, v]
      have hpyth : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
        simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
      rw [← hadd, hx, one_pow] at hpyth
      exact hpyth.symm
    have hGx_sq : ‖G x‖ ^ 2 ≤ 1 - (1 - γ ^ 2) * ‖v‖ ^ 2 := by
      have hsplit := norm_sq_apply_eq_add_orthogonal hG x
      change ‖G x‖ ^ 2 = ‖u‖ ^ 2 + ‖G v‖ ^ 2 at hsplit
      have hGv_sq : ‖G v‖ ^ 2 ≤ γ ^ 2 * ‖v‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (hGv_bound v hv) 2
        rwa [mul_pow] at this
      nlinarith
    have h1mδ_pos : 0 < 1 - δ := by linarith
    have h1mδ_sq : (1 - δ) ^ 2 < ‖G x‖ ^ 2 := by
      nlinarith [hGx, h1mδ_pos]
    have hv_sq_lt : ‖v‖ ^ 2 < ε' ^ 2 := by
      have h2δ : (1 - γ ^ 2) * ‖v‖ ^ 2 < 2 * δ - δ ^ 2 := by linarith
      have h2δ_le : 2 * δ ≤ (1 - γ ^ 2) * ε' ^ 2 := by
        have := min_le_right (1 / 2 : ℝ) ((1 - γ ^ 2) * ε' ^ 2 / 2)
        change δ ≤ (1 - γ ^ 2) * ε' ^ 2 / 2 at this
        linarith
      have hprod : (1 - γ ^ 2) * ‖v‖ ^ 2 < (1 - γ ^ 2) * ε' ^ 2 := by
        linarith [sq_nonneg δ]
      exact lt_of_mul_lt_mul_left hprod h1mγ_pos.le
    have hv_lt : ‖v‖ < ε' := by
      nlinarith [norm_nonneg v, hε'_pos]
    exact hv_lt.trans_le (min_le_left _ _)
  tfae_have 2 → 3 := by
    intro h2 T
    have hbdd_M : BddAbove ((fun x : H ↦ ‖T x‖) '' normAttainingSet G) :=
      ⟨‖T‖, by rintro _ ⟨x, hx, rfl⟩; exact (T.le_opNorm x).trans_eq (by rw [hx.1, mul_one])⟩
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_lt_add fun η hη ↦ ?_
      set ε := min (1 / 2 : ℝ) (η / (4 * (‖T‖ + 1)))
      have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε_half : ε ≤ 1 / 2 := min_le_left _ _
      obtain ⟨δ, hδ, hdist⟩ := h2 ε hε_pos
      have hne_slice : {‖T x‖ | (x : H) (_ : ‖x‖ = 1) (_ : 1 - δ < ‖G x‖)}.Nonempty := by
        obtain ⟨x₀, hx₀⟩ := hM
        exact ⟨‖T x₀‖, x₀, hx₀.1, by rw [hx₀.2, hG]; linarith, rfl⟩
      have hslice_le : sSup {‖T x‖ | (x : H) (_ : ‖x‖ = 1) (_ : 1 - δ < ‖G x‖)} ≤
          sSup ((fun x : H ↦ ‖T x‖) '' normAttainingSet G) + 2 * ‖T‖ * ε := by
        refine csSup_le hne_slice ?_
        rintro _ ⟨x, hx, hGx, rfl⟩
        have hinf := hdist x hx hGx
        rw [infDist_coe_submodule_eq_norm_sub_starProjection] at hinf
        set z := E.starProjection x
        have hz_mem : z ∈ E := E.starProjection_apply_mem x
        have hz_norm_gt : 1 / 2 < ‖z‖ := by
          have htri : ‖x‖ - ‖x - z‖ ≤ ‖z‖ := by
            linarith [norm_sub_norm_le x z]
          linarith
        have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        let y : H := (‖z‖ : 𝕜)⁻¹ • z
        have hy_norm : ‖y‖ = 1 := by simp [y, norm_smul, inv_mul_cancel₀ (by linarith : ‖z‖ ≠ 0)]
        have hy_E : y ∈ E := E.smul_mem _ hz_mem
        have hGy : ‖G y‖ = ‖G‖ := by
          rw [norm_apply_eq_of_mem_span_closure hG hy_E, hy_norm, hG]
        have hy_M : y ∈ normAttainingSet G := ⟨hy_norm, hGy⟩
        have hzy : z - y = ((‖z‖ : 𝕜) - 1) • y := by
          have hznz : (‖z‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (by linarith)
          calc z - y = (‖z‖ : 𝕜) • y - (1 : 𝕜) • y := by
                simp [y, smul_smul, mul_inv_cancel₀ hznz]
            _ = ((‖z‖ : 𝕜) - 1) • y := (sub_smul _ _ _).symm
        have hzy_norm : ‖z - y‖ < ε := by
          rw [hzy, show (‖z‖ : 𝕜) - 1 = ((‖z‖ - 1 : ℝ) : 𝕜) by push_cast; rfl,
            norm_smul, RCLike.norm_ofReal, hy_norm, mul_one]
          have htri : |‖z‖ - 1| ≤ ‖x - z‖ := by
            rw [← hx, abs_sub_comm]
            simpa only [norm_sub_rev] using abs_norm_sub_norm_le x z
          exact htri.trans_lt hinf
        have hxy_norm : ‖x - y‖ < 2 * ε := by
          calc ‖x - y‖ = ‖(x - z) + (z - y)‖ := by abel_nf
            _ ≤ ‖x - z‖ + ‖z - y‖ := norm_add_le _ _
            _ < ε + ε := add_lt_add hinf hzy_norm
            _ = 2 * ε := by ring
        have hTy_le : ‖T y‖ ≤ sSup ((fun x : H ↦ ‖T x‖) '' normAttainingSet G) :=
          le_csSup hbdd_M ⟨y, hy_M, rfl⟩
        calc ‖T x‖ = ‖T y + T (x - y)‖ := by rw [← map_add, add_sub_cancel]
          _ ≤ ‖T y‖ + ‖T (x - y)‖ := norm_add_le _ _
          _ ≤ ‖T y‖ + ‖T‖ * ‖x - y‖ := add_le_add le_rfl (T.le_opNorm _)
          _ ≤ sSup ((fun x : H ↦ ‖T x‖) '' normAttainingSet G) + ‖T‖ * (2 * ε) := by
              gcongr
          _ = sSup ((fun x : H ↦ ‖T x‖) '' normAttainingSet G) + 2 * ‖T‖ * ε := by ring
      have hg_le : gNorm G T ≤
          sSup ((fun x : H ↦ ‖T x‖) '' normAttainingSet G) + 2 * ‖T‖ * ε := by
        have hbdd_inf : BddBelow ((fun δ' : ℝ ↦
            sSup {‖T x‖ | (x : H) (_ : ‖x‖ = 1) (_ : 1 - δ' < ‖G x‖)}) '' Set.Ioi 0) :=
          ⟨0, by rintro _ ⟨_, _, rfl⟩
                 exact Real.sSup_nonneg (by rintro _ ⟨x, -, -, rfl⟩; exact norm_nonneg _)⟩
        exact (csInf_le hbdd_inf ⟨δ, hδ, rfl⟩).trans hslice_le
      have h2Tε : 2 * ‖T‖ * ε < η := by
        have hε_le : ε ≤ η / (4 * (‖T‖ + 1)) := min_le_right _ _
        calc 2 * ‖T‖ * ε ≤ 2 * ‖T‖ * (η / (4 * (‖T‖ + 1))) := by gcongr
          _ < η := by
            have hpos : 0 < 4 * (‖T‖ + 1) := by positivity
            rw [← mul_div_assoc, div_lt_iff₀ hpos]
            nlinarith [norm_nonneg T]
      linarith
    · rw [gNorm_def]
      refine le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) ?_
      rintro _ ⟨δ, (hδ : 0 < δ), rfl⟩
      refine csSup_le (hM.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      refine le_csSup ?_ ⟨x, hx.1, by rw [hx.2, hG]; linarith, rfl⟩
      exact ⟨‖T‖, by rintro _ ⟨y, hy, -, rfl⟩; exact (T.le_opNorm y).trans_eq (by rw [hy, mul_one])⟩
  tfae_have 3 → 1 := by
    intro h3
    by_contra! hge
    have hS_ne : (Metric.sphere (0 : H) 1 ∩ (Eᗮ : Set H)).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.image_empty, Real.sSup_empty] at hge
      linarith
    have hstep (n : ℕ) : ∃ v : H, ‖v‖ = 1 ∧ v ∈ Eᗮ ∧ 1 - 1 / ((n : ℝ) + 1) < ‖G v‖ := by
      have hlt : 1 - 1 / ((n : ℝ) + 1) <
          sSup ((fun x : H ↦ ‖G x‖) '' (Metric.sphere (0 : H) 1 ∩ (Eᗮ : Set H))) := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      obtain ⟨_, ⟨v, hv, rfl⟩, hv_gt⟩ := exists_lt_of_lt_csSup (hS_ne.image _) hlt
      exact ⟨v, mem_sphere_zero_iff_norm.mp hv.1, hv.2, hv_gt⟩
    choose v hv_norm hv_perp hv_gt using hstep
    have hGv_tend : Tendsto (fun n ↦ ‖G (v n)‖) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
        (Eventually.of_forall fun n ↦ (hv_gt n).le)
        (Eventually.of_forall fun n ↦ (G.le_opNorm _).trans_eq (by rw [hG, hv_norm n, mul_one]))
      have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using htend
    let X : Submodule 𝕜 H := (Submodule.span 𝕜 (Set.range v)).topologicalClosure
    have : CompleteSpace X := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let P_X : H →L[𝕜] H := X.starProjection
    have hPX_apply (n : ℕ) : P_X (v n) = v n :=
      Submodule.starProjection_eq_self_iff.mpr
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
    have hPX_norm (n : ℕ) : ‖P_X (v n)‖ = 1 := by rw [hPX_apply n, hv_norm n]
    have h1_mem : (1 : ℝ) ∈ gNormSet G P_X := by
      rw [gNormSet_eq_seqLimits hG P_X]
      exact ⟨v, hv_norm, hGv_tend, by simp [hPX_norm]⟩
    have h1_le : 1 ≤ gNorm G P_X := by
      rw [gNorm_eq_sSup_gNormSet hG P_X]
      exact le_csSup (isCompact_gNormSet G P_X).bddAbove h1_mem
    have hX_le : X ≤ Eᗮ := Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact hv_perp n)) E.isClosed_orthogonal
    have hPX_zero : ∀ x ∈ normAttainingSet G, P_X x = 0 := by
      intro x hx
      have hxE : x ∈ E := Submodule.le_topologicalClosure _ (Submodule.subset_span hx)
      have hx_perp : x ∈ Xᗮ := fun w hw ↦ (Submodule.mem_orthogonal' E w).mp (hX_le hw) x hxE
      exact (Submodule.starProjection_apply_eq_zero_iff X).mpr hx_perp
    have hsSup_zero : sSup ((fun x : H ↦ ‖P_X x‖) '' normAttainingSet G) = 0 := by
      refine le_antisymm ?_ ?_
      · refine csSup_le (hM.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        simp [hPX_zero x hx]
      · exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _)
    have hg0 : gNorm G P_X = 0 := (h3 P_X).trans hsSup_zero
    linarith
  tfae_finish

/-- Equivalence between `(i)` and `(iii)` in the norm-attaining `G`-norm theorem on Hilbert
spaces. -/
theorem gNorm_eq_sSup_normAttainingSet_iff_sSup_orthogonal_lt_one
    {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {G : H →L[𝕜] H} (hG : ‖G‖ = 1) (hM : (normAttainingSet G).Nonempty) :
    (∀ T : H →L[𝕜] H, gNorm G T = sSup ((fun x : H ↦ ‖T x‖) '' normAttainingSet G)) ↔
      sSup ((fun x : H ↦ ‖G x‖) '' (Metric.sphere (0 : H) 1 ∩
        (((Submodule.span 𝕜 (normAttainingSet G)).topologicalClosure)ᗮ : Set H))) < 1 :=
  (tfae_normAttaining_gNorm_eq_sSup hG hM).out 3 1

/-- Equivalence between `(ii)` and `(iii)` in the norm-attaining `G`-norm theorem on Hilbert
spaces. -/
theorem gNorm_eq_sSup_normAttainingSet_iff_forall_infDist_lt
    {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {G : H →L[𝕜] H} (hG : ‖G‖ = 1) (hM : (normAttainingSet G).Nonempty) :
    (∀ T : H →L[𝕜] H, gNorm G T = sSup ((fun x : H ↦ ‖T x‖) '' normAttainingSet G)) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : H, ‖x‖ = 1 → 1 - δ < ‖G x‖ →
        Metric.infDist x
          ((Submodule.span 𝕜 (normAttainingSet G)).topologicalClosure : Set H) < ε :=
  (tfae_normAttaining_gNorm_eq_sSup hG hM).out 3 2

/-- Equivalence between `(i)` and `(ii)` in the norm-attaining `G`-norm theorem on Hilbert
spaces. -/
theorem sSup_orthogonal_lt_one_iff_forall_infDist_lt
    {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {G : H →L[𝕜] H} (hG : ‖G‖ = 1) (hM : (normAttainingSet G).Nonempty) :
    sSup ((fun x : H ↦ ‖G x‖) '' (Metric.sphere (0 : H) 1 ∩
      (((Submodule.span 𝕜 (normAttainingSet G)).topologicalClosure)ᗮ : Set H))) < 1 ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : H, ‖x‖ = 1 → 1 - δ < ‖G x‖ →
        Metric.infDist x
          ((Submodule.span 𝕜 (normAttainingSet G)).topologicalClosure : Set H) < ε :=
  (tfae_normAttaining_gNorm_eq_sSup hG hM).out 1 2

end NormAttainingHilbert

/-! ### Concrete intended-domain witnesses on `EuclideanSpace 𝕜 (Fin 2)` -/

section ConcreteWitnesses

private def basisVec0 (𝕜 : Type*) [RCLike 𝕜] : EuclideanSpace 𝕜 (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : 𝕜) else 0)

private def basisVec1 (𝕜 : Type*) [RCLike 𝕜] : EuclideanSpace 𝕜 (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 1 then (1 : 𝕜) else 0)

private lemma norm_sq_fin2 {𝕜 : Type*} [RCLike 𝕜] (x : EuclideanSpace 𝕜 (Fin 2)) :
    ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma norm_basisVec0 {𝕜 : Type*} [RCLike 𝕜] : ‖basisVec0 𝕜‖ = 1 := by
  have hsq : ‖basisVec0 𝕜‖ ^ 2 = 1 := by
    rw [norm_sq_fin2]
    simp [basisVec0]
  nlinarith [norm_nonneg (basisVec0 𝕜)]

private lemma norm_basisVec1 {𝕜 : Type*} [RCLike 𝕜] : ‖basisVec1 𝕜‖ = 1 := by
  have hsq : ‖basisVec1 𝕜‖ ^ 2 = 1 := by
    rw [norm_sq_fin2]
    simp [basisVec1]
  nlinarith [norm_nonneg (basisVec1 𝕜)]

private lemma inner_basisVec0 {𝕜 : Type*} [RCLike 𝕜] (x : EuclideanSpace 𝕜 (Fin 2)) :
    ⟪basisVec0 𝕜, x⟫_𝕜 = x 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [basisVec0]

/-- Diagonal operator `(x₀, x₁) ↦ (a x₀, b x₁)` on `EuclideanSpace 𝕜 (Fin 2)` with real
entries `a, b : ℝ`. -/
def diagFin2 (𝕜 : Type*) [RCLike 𝕜] (a b : ℝ) :
    EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        WithLp.toLp 2 (fun i : Fin 2 ↦ (if i = 0 then (a : 𝕜) else (b : 𝕜)) * x i)
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] }

/-- Definitional unfolding lemma for `diagFin2`. -/
theorem diagFin2_def (𝕜 : Type*) [RCLike 𝕜] (a b : ℝ) :
    diagFin2 𝕜 a b = LinearMap.toContinuousLinearMap
      { toFun := fun x ↦
          WithLp.toLp 2 (fun i : Fin 2 ↦ (if i = 0 then (a : 𝕜) else (b : 𝕜)) * x i)
        map_add' := fun x y ↦ by ext i; simp [mul_add]
        map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] } := rfl

/-- Coordinate evaluation of the diagonal operator `diagFin2`. -/
@[simp, grind =]
theorem diagFin2_apply {𝕜 : Type*} [RCLike 𝕜] (a b : ℝ)
    (x : EuclideanSpace 𝕜 (Fin 2)) (i : Fin 2) :
    diagFin2 𝕜 a b x i = (if i = 0 then (a : 𝕜) else (b : 𝕜)) * x i :=
  rfl

/-- Squared Euclidean norm of `diagFin2 𝕜 a b x`. -/
theorem diagFin2_norm_sq {𝕜 : Type*} [RCLike 𝕜] (a b : ℝ)
    (x : EuclideanSpace 𝕜 (Fin 2)) :
    ‖diagFin2 𝕜 a b x‖ ^ 2 = a ^ 2 * ‖x 0‖ ^ 2 + b ^ 2 * ‖x 1‖ ^ 2 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [norm_sq_fin2]
  simp only [diagFin2_apply, ↓reduceIte, h10, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]

/-- `diagFin2 𝕜 a b` is self-adjoint when `a, b : ℝ`. -/
@[simp]
theorem adjoint_diagFin2 {𝕜 : Type*} [RCLike 𝕜] (a b : ℝ) :
    (diagFin2 𝕜 a b)† = diagFin2 𝕜 a b := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left 𝕜 fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, diagFin2_apply, ↓reduceIte, h10,
    RCLike.inner_apply, map_mul, RCLike.conj_ofReal]
  ring

/-- Operator norm of `diagFin2 𝕜 1 b` is `1` whenever `|b| ≤ 1`. -/
theorem norm_diagFin2_of_one_abs_le {𝕜 : Type*} [RCLike 𝕜] {b : ℝ} (hb : |b| ≤ 1) :
    ‖diagFin2 𝕜 1 b‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have hsq : ‖diagFin2 𝕜 1 b x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [diagFin2_norm_sq, norm_sq_fin2]
      have hb2 : b ^ 2 ≤ 1 := by nlinarith [abs_le.mp hb]
      nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
    have hle : ‖diagFin2 𝕜 1 b x‖ ≤ ‖x‖ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
    simpa [one_mul] using hle
  · have h1 : ‖diagFin2 𝕜 1 b (basisVec0 𝕜)‖ = 1 := by
      have hsq : ‖diagFin2 𝕜 1 b (basisVec0 𝕜)‖ ^ 2 = 1 := by
        rw [diagFin2_norm_sq]
        simp [basisVec0]
      nlinarith [norm_nonneg (diagFin2 𝕜 1 b (basisVec0 𝕜))]
    calc (1 : ℝ) = ‖diagFin2 𝕜 1 b (basisVec0 𝕜)‖ := h1.symm
      _ ≤ ‖diagFin2 𝕜 1 b‖ * ‖basisVec0 𝕜‖ := (diagFin2 𝕜 1 b).le_opNorm _
      _ = ‖diagFin2 𝕜 1 b‖ := by rw [norm_basisVec0, mul_one]

/-- Non-degenerate relative spear operator witness on a two-dimensional domain: the unit linear
functional `x ↦ x₀` on `EuclideanSpace 𝕜 (Fin 2)` is a relative spear operator and hence a
partial isometry. -/
theorem witnessRankOne_isRelativeSpearOperator_and_isPartialIsometry (𝕜 : Type*) [RCLike 𝕜] :
    let G : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] 𝕜 :=
      InnerProductSpace.toDual 𝕜 (EuclideanSpace 𝕜 (Fin 2))
        (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : 𝕜) else 0))
    ‖G‖ = 1 ∧ IsRelativeSpearOperator G ∧ G.IsPartialIsometry := by
  intro G
  have hG_eq : G = InnerProductSpace.toDual 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (basisVec0 𝕜) := rfl
  have hG : ‖G‖ = 1 := by
    rw [hG_eq]
    simpa using norm_basisVec0 (𝕜 := 𝕜)
  have hspear : IsRelativeSpearOperator G := by
    refine ⟨hG, fun T ↦ le_antisymm (relNumericalRadius_le_gNorm G T) ?_⟩
    rw [gNorm_eq_sSup_of_finiteDimensional hG T]
    have hG0 : ‖G (basisVec0 𝕜)‖ = 1 := by
      rw [hG_eq, InnerProductSpace.toDual_apply_apply, inner_basisVec0]
      simp [basisVec0]
    have hne : {‖T x‖ | (x : EuclideanSpace 𝕜 (Fin 2)) (_ : ‖x‖ = 1) (_ : ‖G x‖ = 1)}.Nonempty :=
      ⟨‖T (basisVec0 𝕜)‖, basisVec0 𝕜, norm_basisVec0, hG0, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨x, hx, hGx, rfl⟩
    let ω : 𝕜 := star (G x)
    have hω : ‖ω‖ = 1 := by simpa [ω] using hGx
    let y' : StrongDual 𝕜 𝕜 := ω • ContinuousLinearMap.id 𝕜 𝕜
    have hy' : ‖y'‖ = 1 := by
      rw [norm_smul, ContinuousLinearMap.norm_id, hω, mul_one]
    have hy'Gx : y' (G x) = 1 := by
      change ω * G x = 1
      calc star (G x) * G x = G x * starRingEnd 𝕜 (G x) := by rw [mul_comm, RCLike.star_def]
        _ = 1 := by rw [RCLike.mul_conj]; simp [hGx]
    have hmem : y' (T x) ∈ relNumericalRange G T := by
      rw [relNumericalRange_eq_of_finiteDimensional hG T]
      exact ⟨x, y', hx, hy', hy'Gx, rfl⟩
    have hnorm : ‖y' (T x)‖ = ‖T x‖ := by
      simp [y', hω]
    exact hnorm ▸ norm_le_relNumericalRadius hmem
  exact ⟨hG, hspear, hspear.isPartialIsometry⟩

/-- Concrete Hilbert-space witness on `EuclideanSpace 𝕜 (Fin 2)` for `diag(1, 0)`: it is a
partial isometry with nonempty `M_G` satisfying all three equivalent conditions of the
norm-attaining `G`-norm characterization with `γ = 0`. -/
theorem witnessProjFin2_normAttaining_and_partialIsometry (𝕜 : Type*) [RCLike 𝕜] :
    let G := diagFin2 𝕜 1 0
    let E := (Submodule.span 𝕜 (normAttainingSet G)).topologicalClosure
    ‖G‖ = 1 ∧ (normAttainingSet G).Nonempty ∧ G.IsPartialIsometry ∧
      sSup ((fun x : EuclideanSpace 𝕜 (Fin 2) ↦ ‖G x‖) ''
        (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin 2)) 1 ∩ (Eᗮ : Set _))) < 1 ∧
      (∀ T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
        gNorm G T = sSup ((fun x ↦ ‖T x‖) '' normAttainingSet G)) := by
  intro G E
  have hG : ‖G‖ = 1 := norm_diagFin2_of_one_abs_le (by norm_num)
  have he0_mem : basisVec0 𝕜 ∈ normAttainingSet G := by
    refine ⟨norm_basisVec0, ?_⟩
    rw [hG]
    have hsq : ‖G (basisVec0 𝕜)‖ ^ 2 = 1 := by
      rw [diagFin2_norm_sq]
      simp [basisVec0]
    nlinarith [norm_nonneg (G (basisVec0 𝕜))]
  have hM : (normAttainingSet G).Nonempty := ⟨basisVec0 𝕜, he0_mem⟩
  have hpi : G.IsPartialIsometry := by
    rw [ContinuousLinearMap.isPartialIsometry_iff]
    ext x i
    simp only [G, ContinuousLinearMap.comp_apply, adjoint_diagFin2, diagFin2_apply]
    fin_cases i <;> simp
  have he0_E : basisVec0 𝕜 ∈ E := Submodule.le_topologicalClosure _ (Submodule.subset_span he0_mem)
  have hcond_i : sSup ((fun x : EuclideanSpace 𝕜 (Fin 2) ↦ ‖G x‖) ''
      (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin 2)) 1 ∩ (Eᗮ : Set _))) < 1 := by
    have hle0 : sSup ((fun x : EuclideanSpace 𝕜 (Fin 2) ↦ ‖G x‖) ''
        (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin 2)) 1 ∩ (Eᗮ : Set _))) ≤ 0 := by
      rcases (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin 2)) 1 ∩ (Eᗮ : Set _)).eq_empty_or_nonempty
        with hemp | hne
      · simp [hemp]
      · refine csSup_le (hne.image _) ?_
        rintro _ ⟨v, ⟨-, hv_perp⟩, rfl⟩
        have hv0 : v 0 = 0 := by
          have := (Submodule.mem_orthogonal E v).mp hv_perp (basisVec0 𝕜) he0_E
          simpa [inner_basisVec0] using this
        have hsq : ‖G v‖ ^ 2 = 0 := by
          rw [diagFin2_norm_sq, hv0]
          simp
        simp [sq_eq_zero_iff.mp hsq]
    linarith
  have hcond_iii :=
    (gNorm_eq_sSup_normAttainingSet_iff_sSup_orthogonal_lt_one hG hM).mpr hcond_i
  exact ⟨hG, hM, hpi, hcond_i, hcond_iii⟩

/-- Concrete non-partial-isometry witness on `EuclideanSpace 𝕜 (Fin 2)`: `diag(1, 1/2)` fails to
be a partial isometry and hence cannot be a relative spear operator, while still satisfying
the norm-attaining `G`-norm characterization with `γ ≤ 1/2`. -/
theorem witnessHalfFin2_not_spear_and_normAttaining (𝕜 : Type*) [RCLike 𝕜] :
    let G := diagFin2 𝕜 1 (1 / 2)
    let E := (Submodule.span 𝕜 (normAttainingSet G)).topologicalClosure
    ‖G‖ = 1 ∧ (normAttainingSet G).Nonempty ∧ ¬ G.IsPartialIsometry ∧
      ¬ IsRelativeSpearOperator G ∧
      sSup ((fun x : EuclideanSpace 𝕜 (Fin 2) ↦ ‖G x‖) ''
        (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin 2)) 1 ∩ (Eᗮ : Set _))) < 1 ∧
      (∀ T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
        gNorm G T = sSup ((fun x ↦ ‖T x‖) '' normAttainingSet G)) := by
  intro G E
  have hG : ‖G‖ = 1 := norm_diagFin2_of_one_abs_le (by norm_num)
  have he0_mem : basisVec0 𝕜 ∈ normAttainingSet G := by
    refine ⟨norm_basisVec0, ?_⟩
    rw [hG]
    have hsq : ‖G (basisVec0 𝕜)‖ ^ 2 = 1 := by
      rw [diagFin2_norm_sq]
      simp [basisVec0]
    nlinarith [norm_nonneg (G (basisVec0 𝕜))]
  have hM : (normAttainingSet G).Nonempty := ⟨basisVec0 𝕜, he0_mem⟩
  have hnot_pi : ¬ G.IsPartialIsometry := by
    intro hpi
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hcomp := congrArg (fun f : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) ↦
      f (basisVec1 𝕜) 1) hpi.comp_adjoint_comp
    change (G ((G†) (G (basisVec1 𝕜)))) 1 = (G (basisVec1 𝕜)) 1 at hcomp
    have hbv1 : (basisVec1 𝕜) 1 = 1 := rfl
    simp only [G, adjoint_diagFin2, diagFin2_apply, h10, ↓reduceIte, hbv1, mul_one] at hcomp
    rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, RCLike.ofReal_inj] at hcomp
    norm_num at hcomp
  have hnot_spear : ¬ IsRelativeSpearOperator G := fun hs ↦ hnot_pi hs.isPartialIsometry
  have he0_E : basisVec0 𝕜 ∈ E := Submodule.le_topologicalClosure _ (Submodule.subset_span he0_mem)
  have hcond_i : sSup ((fun x : EuclideanSpace 𝕜 (Fin 2) ↦ ‖G x‖) ''
      (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin 2)) 1 ∩ (Eᗮ : Set _))) < 1 := by
    have hle_half : sSup ((fun x : EuclideanSpace 𝕜 (Fin 2) ↦ ‖G x‖) ''
        (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin 2)) 1 ∩ (Eᗮ : Set _))) ≤ 1 / 2 := by
      rcases (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin 2)) 1 ∩ (Eᗮ : Set _)).eq_empty_or_nonempty
        with hemp | hne
      · simp [hemp]
      · refine csSup_le (hne.image _) ?_
        rintro _ ⟨v, ⟨hv_sph, hv_perp⟩, rfl⟩
        have hv0 : v 0 = 0 := by
          have := (Submodule.mem_orthogonal E v).mp hv_perp (basisVec0 𝕜) he0_E
          simpa [inner_basisVec0] using this
        have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv_sph
        have hv1_sq : ‖v 1‖ ^ 2 = 1 := by
          have hsq := norm_sq_fin2 v
          rw [hv_norm, one_pow, hv0, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
          exact hsq.symm
        have hsq : ‖G v‖ ^ 2 = (1 / 2) ^ 2 := by
          rw [diagFin2_norm_sq, hv0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add,
            hv1_sq, mul_one]
        have : (‖G v‖ - 1 / 2) * (‖G v‖ + 1 / 2) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2
        · linarith
        · linarith [norm_nonneg (G v)]
    linarith
  have hcond_iii :=
    (gNorm_eq_sSup_normAttainingSet_iff_sSup_orthogonal_lt_one hG hM).mpr hcond_i
  exact ⟨hG, hM, hnot_pi, hnot_spear, hcond_i, hcond_iii⟩

/-- Concrete identity-operator witness on `EuclideanSpace 𝕜 (Fin 2)`: `M_id = S_H` spans the
whole space, so the norm-attaining `G`-norm characterization holds with `E = ⊤`. -/
theorem witnessIdFin2_normAttaining (𝕜 : Type*) [RCLike 𝕜] :
    let G := ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2))
    let E := (Submodule.span 𝕜 (normAttainingSet G)).topologicalClosure
    ‖G‖ = 1 ∧ (normAttainingSet G).Nonempty ∧
      sSup ((fun x : EuclideanSpace 𝕜 (Fin 2) ↦ ‖G x‖) ''
        (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin 2)) 1 ∩ (Eᗮ : Set _))) < 1 ∧
      (∀ T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
        gNorm G T = sSup ((fun x ↦ ‖T x‖) '' normAttainingSet G)) := by
  intro G E
  have hG : ‖G‖ = 1 := ContinuousLinearMap.norm_id
  have he0_mem : basisVec0 𝕜 ∈ normAttainingSet G := by
    refine ⟨norm_basisVec0, ?_⟩
    simp [G, hG, norm_basisVec0]
  have hM : (normAttainingSet G).Nonempty := ⟨basisVec0 𝕜, he0_mem⟩
  have hE_top : E = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rcases eq_or_ne x 0 with rfl | hx
    · exact E.zero_mem
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let w : EuclideanSpace 𝕜 (Fin 2) := (‖x‖ : 𝕜)⁻¹ • x
      have hw_norm : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hx_pos.ne']
      have hw_mem : w ∈ normAttainingSet G := ⟨hw_norm, by simp [G, hG, hw_norm]⟩
      have hw_E : w ∈ E := Submodule.le_topologicalClosure _ (Submodule.subset_span hw_mem)
      have hne : (‖x‖ : 𝕜) ≠ 0 := by exact_mod_cast hx_pos.ne'
      have hxw : x = (‖x‖ : 𝕜) • w := by
        simp [w, smul_smul, mul_inv_cancel₀ hne]
      rw [hxw]
      exact E.smul_mem _ hw_E
  have hcond_i : sSup ((fun x : EuclideanSpace 𝕜 (Fin 2) ↦ ‖G x‖) ''
      (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin 2)) 1 ∩ (Eᗮ : Set _))) < 1 := by
    have hbot : Eᗮ = ⊥ := by rw [hE_top, Submodule.top_orthogonal_eq_bot]
    have hemp : Metric.sphere (0 : EuclideanSpace 𝕜 (Fin 2)) 1 ∩ (Eᗮ : Set _) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, mem_sphere_zero_iff_norm, SetLike.mem_coe, hbot,
        Submodule.mem_bot, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hx rfl
      norm_num at hx
    simp [hemp]
  have hcond_iii :=
    (gNorm_eq_sSup_normAttainingSet_iff_sSup_orthogonal_lt_one hG hM).mpr hcond_i
  exact ⟨hG, hM, hcond_i, hcond_iii⟩

end ConcreteWitnesses

end Papers.arxiv_2603_20796
