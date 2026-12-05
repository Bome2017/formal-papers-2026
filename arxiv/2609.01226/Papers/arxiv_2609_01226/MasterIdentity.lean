module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Hung Tran, "A Projection Identity for
   Simplices: Sharp Inequalities, Converse Results, and Affine Projections", arXiv:2609.01226
   (v1), https://arxiv.org/abs/2609.01226. Original paper copyright (c) 2026 Quang Hung Tran,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2609_01226.StandingNotation
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius

import PaperLib.Analysis.InnerProductSpace.RayleighTrace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Operator Form, Master Projection Identity, and Ambient Dimension

This module formalizes Section 2.2 of Quang Hung Tran, *A Projection Identity for Simplices:
Sharp Inequalities, Converse Results, and Affine Projections* (`arXiv:2609.01226v1`): the
Hilbert–Schmidt operator identity and Cauchy–Schwarz inequality on finite-dimensional real inner
product spaces, the trace lemma for projections, the master projection identity, and the ambient
dimension remark (including the principal-angle trace formula).

## Main declarations

* `Papers.«arxiv-2609.01226».hilbertSchmidtNorm`,
  `Papers.«arxiv-2609.01226».operator_hilbertSchmidt_identity`,
  `Papers.«arxiv-2609.01226».operator_hilbertSchmidt_inequality`,
  `Papers.«arxiv-2609.01226».operator_hilbertSchmidt_eq_iff`: general finite-dimensional
  Hilbert–Schmidt operator identity and Cauchy–Schwarz inequality with equality characterization.
* `Papers.«arxiv-2609.01226».sum_norm_starProjection_unitEdge_sq`: trace identity for projection
  sums.
* `Papers.«arxiv-2609.01226».master_projection_identity`,
  `Papers.«arxiv-2609.01226».sum_dist_scaledEdgePt_starProjection_sq_div_sq`: the master projection
  identity.
* `Papers.«arxiv-2609.01226».ambient_frame_eq_starProjection`,
  `Papers.«arxiv-2609.01226».ambient_trace_starProjection_eq_sum_principalCosines_sq`,
  `Papers.«arxiv-2609.01226».ambient_trace_starProjection_eq_sum_cos_sq`,
  `Papers.«arxiv-2609.01226».ambient_trace_starProjection_eq_sum_cos_sq_principalAngles`,
  `Papers.«arxiv-2609.01226».ambient_trace_starProjection_le_finrank`,
  `Papers.«arxiv-2609.01226».ambient_trace_starProjection_eq_finrank_iff`: ambient-dimension
  principal-angle formula and subspace inclusion criterion.

## Source correspondence

`projection_identity_simplices.tex` (Section 2.2,
`arXiv:2609.01226v1`):
* `\label{thm:operator}` (`\eqref{eq:HS}`, `\eqref{eq:HSCS}`, lines 147–179) →
  `hilbertSchmidtNorm`, `operator_hilbertSchmidt_identity`, `operator_hilbertSchmidt_inequality`,
  `operator_hilbertSchmidt_eq_iff`.
* `\label{lem:trace}` (lines 181–198) → `sum_norm_starProjection_unitEdge_sq`.
* `\label{prop:master}` (`\eqref{eq:master}`, lines 200–221) → `master_projection_identity`,
  `sum_dist_scaledEdgePt_starProjection_sq_div_sq`.
* `\label{rem:ambient}` (lines 223–234) → `ambient_frame_eq_starProjection`,
  `ambient_trace_starProjection_eq_sum_principalCosines_sq`,
  `ambient_trace_starProjection_eq_sum_cos_sq`,
  `ambient_trace_starProjection_eq_sum_cos_sq_principalAngles`,
  `ambient_trace_starProjection_le_finrank`, `ambient_trace_starProjection_eq_finrank_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2609_01226

open Module Finset
open scoped InnerProductSpace Matrix

/-! ### Hilbert–Schmidt Operator Identity and Inequality -/

section OperatorForm

section HilbertSchmidtDef

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The Hilbert–Schmidt norm `‖T‖_HS = √(tr(T* ∘ₗ T))` of a linear map between finite-dimensional
real inner product spaces. -/
noncomputable def hilbertSchmidtNorm (T : V →ₗ[ℝ] W) : ℝ :=
  √(LinearMap.trace ℝ V (LinearMap.adjoint T ∘ₗ T))

theorem hilbertSchmidtNorm_def (T : V →ₗ[ℝ] W) :
    hilbertSchmidtNorm T = √(LinearMap.trace ℝ V (LinearMap.adjoint T ∘ₗ T)) :=
  rfl

theorem hilbertSchmidtNorm_nonneg (T : V →ₗ[ℝ] W) : 0 ≤ hilbertSchmidtNorm T :=
  Real.sqrt_nonneg _

theorem hilbertSchmidtNorm_eq_frobenius (T : V →ₗ[ℝ] W) :
    hilbertSchmidtNorm T = TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ V W T := by
  rw [hilbertSchmidtNorm_def,
    TauCeti.UnitarilyInvariantSeminorm.frobenius_apply (stdOrthonormalBasis ℝ V) T]
  congr 1
  exact_mod_cast T.trace_adjoint_comp_self_eq_sum_norm_apply_sq (stdOrthonormalBasis ℝ V)

@[simp]
theorem hilbertSchmidtNorm_sq (T : V →ₗ[ℝ] W) :
    hilbertSchmidtNorm T ^ 2 = LinearMap.trace ℝ V (LinearMap.adjoint T ∘ₗ T) := by
  rw [hilbertSchmidtNorm_eq_frobenius,
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply (stdOrthonormalBasis ℝ V) T]
  exact_mod_cast (T.trace_adjoint_comp_self_eq_sum_norm_apply_sq (stdOrthonormalBasis ℝ V)).symm

end HilbertSchmidtDef

private lemma sum_mul_sq_eq_sq_mul_sq_iff_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ i ∈ s, f i * g i) ^ 2 = (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) ↔
      (∑ i ∈ s, g i ^ 2 = 0 ∨ ∃ c ≥ 0, ∀ i ∈ s, f i = c * g i) := by
  have hlag : 2 * ((∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) - (∑ i ∈ s, f i * g i) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 := by
    have hs1 : (∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) =
        ∑ i ∈ s, ∑ j ∈ s, (f i * g j) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hs2 : (∑ i ∈ s, f i * g i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (f i * g i) * (f j * g j) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    have hdiag : ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 =
        2 * ∑ i ∈ s, ∑ j ∈ s, (f i * g j) ^ 2 -
          2 * ∑ i ∈ s, ∑ j ∈ s, (f i * g i) * (f j * g j) := by
      calc
        ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2
            = ∑ i ∈ s, ∑ j ∈ s, ((f i * g j) ^ 2 + (f j * g i) ^ 2 -
                2 * ((f i * g i) * (f j * g j))) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              ring
        _ = (∑ i ∈ s, ∑ j ∈ s, (f i * g j) ^ 2) + (∑ i ∈ s, ∑ j ∈ s, (f j * g i) ^ 2) -
              2 * ∑ i ∈ s, ∑ j ∈ s, (f i * g i) * (f j * g j) := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
        _ = 2 * ∑ i ∈ s, ∑ j ∈ s, (f i * g j) ^ 2 -
              2 * ∑ i ∈ s, ∑ j ∈ s, (f i * g i) * (f j * g j) := by
              rw [Finset.sum_comm (s := s) (t := s) (f := fun i j ↦ (f j * g i) ^ 2)]
              ring
    rw [hs1, hs2, hdiag]
    ring
  constructor
  · intro heq
    by_cases hg0 : ∑ i ∈ s, g i ^ 2 = 0
    · exact Or.inl hg0
    · right
      obtain ⟨j, hj, hgj_ne⟩ : ∃ j ∈ s, g j ≠ 0 := by
        by_contra hnone
        push Not at hnone
        exact hg0 (Finset.sum_eq_zero fun j hj ↦ by simp [hnone j hj])
      have hgj_pos : 0 < g j := lt_of_le_of_ne (hg j hj) (Ne.symm hgj_ne)
      have hzero : ∑ i ∈ s, ∑ j' ∈ s, (f i * g j' - f j' * g i) ^ 2 = 0 := by
        rw [← hlag, heq, sub_self, mul_zero]
      have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j' _ ↦ sq_nonneg _).mp hzero
      refine ⟨f j / g j, div_nonneg (hf j hj) hgj_pos.le, fun i hi ↦ ?_⟩
      have hij : (f i * g j - f j * g i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ sq_nonneg _).mp (hrow i hi) j hj
      have hij' : f i * g j = f j * g i := sub_eq_zero.mp (sq_eq_zero_iff.mp hij)
      rw [div_mul_eq_mul_div, eq_div_iff hgj_pos.ne']
      exact hij'
  · rintro (hg0 | ⟨c, _, hc⟩)
    · have hgi : ∀ i ∈ s, g i = 0 := fun i hi ↦ sq_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hg0 i hi
      have hfg0 : ∑ i ∈ s, f i * g i = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [hgi i hi]
      rw [hfg0, hg0, zero_pow two_ne_zero, mul_zero]
    · have hminors : ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
          rw [hc i hi, hc j hj]
          ring
      rw [hminors] at hlag
      linarith

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- **Operator identity (Hilbert–Schmidt form)**: for any nonzero orthogonal basis `u` of `V` and
any linear map `T : V →ₗ[ℝ] W`, `∑ i, ‖T (u i)‖ ^ 2 / ‖u i‖ ^ 2 = ‖T‖_HS ^ 2`. -/
theorem operator_hilbertSchmidt_identity (hV : Module.finrank ℝ V = n) {u : Fin n → V}
    (hu_ne : ∀ i, u i ≠ 0) (hu_orth : Pairwise fun i j ↦ ⟪u i, u j⟫_ℝ = 0) (T : V →ₗ[ℝ] W) :
    ∑ i, ‖T (u i)‖ ^ 2 / ‖u i‖ ^ 2 = hilbertSchmidtNorm T ^ 2 := by
  let e : Fin n → V := fun i ↦ ‖u i‖⁻¹ • u i
  have he_orth : Orthonormal ℝ e := by
    refine ⟨fun i ↦ norm_smul_inv_norm (hu_ne i), fun i j hij ↦ ?_⟩
    change ⟪‖u i‖⁻¹ • u i, ‖u j‖⁻¹ • u j⟫_ℝ = 0
    rw [real_inner_smul_left, real_inner_smul_right, hu_orth hij, mul_zero, mul_zero]
  let b : OrthonormalBasis (Fin n) ℝ V :=
    (basisOfLinearIndependentOfCardEqFinrank' e he_orth.linearIndependent
      (by simp [hV])).toOrthonormalBasis
      (by
        rw [coe_basisOfLinearIndependentOfCardEqFinrank']
        exact he_orth)
  have hb_coe : ∀ i, b i = e i := fun i ↦ by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank']
  have hhs : hilbertSchmidtNorm T ^ 2 = ∑ i, ‖T (b i)‖ ^ 2 := by
    rw [hilbertSchmidtNorm_sq]
    exact_mod_cast T.trace_adjoint_comp_self_eq_sum_norm_apply_sq b
  rw [hhs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hb_coe i]
  dsimp only [e]
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    mul_pow, inv_pow, div_eq_mul_inv, mul_comm]

/-- **Operator Hilbert–Schmidt Cauchy–Schwarz inequality**: for any nonzero orthogonal basis `u` of
`V` and any linear map `T : V →ₗ[ℝ] W`, `∑ i, ‖T (u i)‖ ≤ ‖T‖_HS * √(∑ i, ‖u i‖ ^ 2)`. -/
theorem operator_hilbertSchmidt_inequality (hV : Module.finrank ℝ V = n) {u : Fin n → V}
    (hu_ne : ∀ i, u i ≠ 0) (hu_orth : Pairwise fun i j ↦ ⟪u i, u j⟫_ℝ = 0) (T : V →ₗ[ℝ] W) :
    ∑ i, ‖T (u i)‖ ≤ hilbertSchmidtNorm T * √(∑ i, ‖u i‖ ^ 2) := by
  have hid := operator_hilbertSchmidt_identity hV hu_ne hu_orth T
  have hsum : ∑ i, ‖T (u i)‖ = ∑ i, (‖T (u i)‖ / ‖u i‖) * ‖u i‖ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hu_ne i))]
  rw [hsum]
  calc
    ∑ i, (‖T (u i)‖ / ‖u i‖) * ‖u i‖
        ≤ √(∑ i, (‖T (u i)‖ / ‖u i‖) ^ 2) * √(∑ i, ‖u i‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖T (u i)‖ / ‖u i‖) (fun i ↦ ‖u i‖)
    _ = hilbertSchmidtNorm T * √(∑ i, ‖u i‖ ^ 2) := by
          congr 1
          simp_rw [div_pow]
          rw [hid, Real.sqrt_sq (hilbertSchmidtNorm_nonneg T)]

/-- **Equality case in the Hilbert–Schmidt Cauchy–Schwarz inequality**: equality holds in
`operator_hilbertSchmidt_inequality` if and only if there exists `c ≥ 0` with
`‖T (u i)‖ = c * ‖u i‖ ^ 2` for all `i`. -/
theorem operator_hilbertSchmidt_eq_iff (hV : Module.finrank ℝ V = n) {u : Fin n → V}
    (hu_ne : ∀ i, u i ≠ 0) (hu_orth : Pairwise fun i j ↦ ⟪u i, u j⟫_ℝ = 0) (T : V →ₗ[ℝ] W) :
    ∑ i, ‖T (u i)‖ = hilbertSchmidtNorm T * √(∑ i, ‖u i‖ ^ 2) ↔
      ∃ c ≥ 0, ∀ i, ‖T (u i)‖ = c * ‖u i‖ ^ 2 := by
  have hid := operator_hilbertSchmidt_identity hV hu_ne hu_orth T
  have hsum : ∑ i, ‖T (u i)‖ = ∑ i, (‖T (u i)‖ / ‖u i‖) * ‖u i‖ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hu_ne i))]
  have hhs : hilbertSchmidtNorm T = √(∑ i, (‖T (u i)‖ / ‖u i‖) ^ 2) := by
    simp_rw [div_pow]
    rw [hid, Real.sqrt_sq (hilbertSchmidtNorm_nonneg T)]
  rw [hsum, hhs, ← Real.sqrt_mul (sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← Real.sqrt_sq (sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (norm_nonneg _)
      (norm_nonneg _)) (norm_nonneg _)),
    Real.sqrt_inj (sq_nonneg _)
      (mul_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _))]
  rw [sum_mul_sq_eq_sq_mul_sq_iff_nonneg Finset.univ
    (fun i _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) (fun i _ ↦ norm_nonneg _)]
  rcases eq_or_ne n 0 with rfl | hn
  · constructor
    · rintro _
      exact ⟨0, le_rfl, fun i ↦ Fin.elim0 i⟩
    · rintro _
      left
      simp
  · have hpos : ∑ i : Fin n, ‖u i‖ ^ 2 ≠ 0 := by
      have hi0 : (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
      exact ne_of_gt (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨⟨0, Nat.pos_of_ne_zero hn⟩, hi0,
        sq_pos_iff.mpr (norm_ne_zero_iff.mpr (hu_ne _))⟩)
    simp only [hpos, false_or, Finset.mem_univ, forall_true_left]
    refine exists_congr fun c ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
    rw [div_eq_iff (norm_ne_zero_iff.mpr (hu_ne i)), sq, mul_assoc]

end OperatorForm

/-! ### Trace Lemma, Master Identity, and Ambient Dimension Remark -/

section MasterIdentity

/-- **Trace lemma**: for arbitrary edge vectors `u_i`, `∑ i, ‖Q e_i‖ ^ 2 = tr(Q M)`. -/
theorem sum_norm_starProjection_unitEdge_sq {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∑ i, ‖L.starProjection (unitEdge u i)‖ ^ 2 = subspaceProjTrace u L := by
  have hQ_norm (x : EuclideanSpace ℝ (Fin n)) :
      ‖L.starProjection x‖ ^ 2 = ⟪x, L.starProjection x⟫_ℝ := by
    have h := L.re_inner_starProjection_eq_normSq x
    rw [RCLike.re_to_real, Submodule.starProjection_apply, real_inner_comm] at h
    exact h.symm
  have htr : subspaceProjTrace u L =
      ∑ j : Fin n, ⟪EuclideanSpace.basisFun (Fin n) ℝ j,
        L.starProjection (frameEnd u (EuclideanSpace.basisFun (Fin n) ℝ j))⟫_ℝ := by
    rw [subspaceProjTrace_def, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
    rfl
  rw [htr]
  simp_rw [frameEnd_apply, map_sum, map_smul, inner_sum, real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hQ_norm]
  calc
    ⟪unitEdge u i, L.starProjection (unitEdge u i)⟫_ℝ
        = ⟪L.starProjection (unitEdge u i), unitEdge u i⟫_ℝ := real_inner_comm _ _
    _ = ∑ j, ⟪EuclideanSpace.basisFun (Fin n) ℝ j, L.starProjection (unitEdge u i)⟫_ℝ *
          ⟪EuclideanSpace.basisFun (Fin n) ℝ j, unitEdge u i⟫_ℝ := by
        conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr'
          (L.starProjection (unitEdge u i))]
        simp [sum_inner, real_inner_smul_left]
    _ = ∑ j, ⟪unitEdge u i, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ *
          ⟪EuclideanSpace.basisFun (Fin n) ℝ j, L.starProjection (unitEdge u i)⟫_ℝ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_comm (unitEdge u i), mul_comm]

/-- **Master projection identity**: for arbitrary nonzero edge vectors `u_1, ..., u_n ∈ ℝ^n`,
any subspace `L`, and any real `λ`,
`∑ i, dist (λ u_i) (Q u_i) ^ 2 / dist 0 (u_i) ^ 2 = n λ^2 + (1 - 2 λ) tr(Q M)`. -/
theorem master_projection_identity {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i, u i ≠ 0) (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (lam : ℝ) :
    normalizedProjDistSqSum u L lam =
      (n : ℝ) * lam ^ 2 + (1 - 2 * lam) * subspaceProjTrace u L := by
  rw [normalizedProjDistSqSum_def, ← sum_norm_starProjection_unitEdge_sq u L]
  have hterm : ∀ i, dist (scaledEdgePt u lam i) (L.starProjection (u i)) ^ 2 / dist 0 (u i) ^ 2 =
      lam ^ 2 + (1 - 2 * lam) * ‖L.starProjection (unitEdge u i)‖ ^ 2 := by
    intro i
    have hnorm : ‖u i‖ ≠ 0 := norm_ne_zero_iff.mpr (hu i)
    have hproj_u : L.starProjection (u i) = ‖u i‖ • L.starProjection (unitEdge u i) := by
      conv_lhs => rw [← smul_unitEdge (hu i)]
      exact map_smul L.starProjection ‖u i‖ (unitEdge u i)
    have hdiff : scaledEdgePt u lam i - L.starProjection (u i) =
        ‖u i‖ • (lam • unitEdge u i - L.starProjection (unitEdge u i)) := by
      rw [scaledEdgePt_def, hproj_u, smul_sub, smul_comm]
      conv_lhs => rw [← smul_unitEdge (hu i)]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_unitEdge (hu i),
        mul_one]
    rw [dist_eq_norm, dist_zero_left, hdiff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hnorm)]
    have hsub : ‖lam • unitEdge u i - L.starProjection (unitEdge u i)‖ ^ 2 =
        ‖lam • unitEdge u i‖ ^ 2 -
          2 * ⟪lam • unitEdge u i, L.starProjection (unitEdge u i)⟫_ℝ +
          ‖L.starProjection (unitEdge u i)‖ ^ 2 := norm_sub_sq_real _ _
    have hinn : ⟪lam • unitEdge u i, L.starProjection (unitEdge u i)⟫_ℝ =
        lam * ‖L.starProjection (unitEdge u i)‖ ^ 2 := by
      rw [real_inner_smul_left]
      congr 1
      have hid : L.starProjection (L.starProjection (unitEdge u i)) =
          L.starProjection (unitEdge u i) :=
        Submodule.starProjection_eq_self_iff.mpr (L.starProjection_apply_mem _)
      calc
        ⟪unitEdge u i, L.starProjection (unitEdge u i)⟫_ℝ
            = ⟪L.starProjection (unitEdge u i), unitEdge u i⟫_ℝ := real_inner_comm _ _
        _ = ⟪L.starProjection (unitEdge u i), L.starProjection (unitEdge u i)⟫_ℝ := by
            conv_lhs => rw [← hid, L.inner_starProjection_left_eq_right]
        _ = ‖L.starProjection (unitEdge u i)‖ ^ 2 := real_inner_self_eq_norm_sq _
    have hlam : ‖lam • unitEdge u i‖ ^ 2 = lam ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, norm_unitEdge (hu i), mul_one, sq_abs]
    rw [hsub, hinn, hlam]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]

/-- Expanded distance form of the master projection identity. -/
theorem sum_dist_scaledEdgePt_starProjection_sq_div_sq {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ≠ 0)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (lam : ℝ) :
    ∑ i, dist (scaledEdgePt u lam i) (L.starProjection (u i)) ^ 2 / dist 0 (u i) ^ 2 =
      (n : ℝ) * lam ^ 2 + (1 - 2 * lam) * subspaceProjTrace u L :=
  master_projection_identity hu L lam

/-- **Ambient dimension remark (frame operator = subspace projection)**: if `n` nonzero mutually
orthogonal vectors `u_i` lie in `ℝ^N` and span `V = span ℝ (range u)`, then the ambient frame
operator `x ↦ ∑ i, ⟪‖u i‖⁻¹ • u i, x⟫ • (‖u i‖⁻¹ • u i)` equals the orthogonal projection
`V.starProjection.toLinearMap`. -/
theorem ambient_frame_eq_starProjection {n N : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin N)}
    (hu_ne : ∀ i, u i ≠ 0) (hu_orth : Pairwise fun i j ↦ ⟪u i, u j⟫_ℝ = 0) :
    let V := Submodule.span ℝ (Set.range u)
    (LinearMap.mk (AddHom.mk (fun x ↦ ∑ i, ⟪‖u i‖⁻¹ • u i, x⟫_ℝ • (‖u i‖⁻¹ • u i))
      (fun x y ↦ by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]))
      (fun c x ↦ by
        simp only [real_inner_smul_right, Finset.smul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, smul_smul, smul_smul, mul_assoc])) =
      V.starProjection.toLinearMap := by
  intro V
  let e : Fin n → EuclideanSpace ℝ (Fin N) := fun i ↦ ‖u i‖⁻¹ • u i
  have he_orth : Orthonormal ℝ e := by
    refine ⟨fun i ↦ norm_smul_inv_norm (hu_ne i), fun i j hij ↦ ?_⟩
    change ⟪‖u i‖⁻¹ • u i, ‖u j‖⁻¹ • u j⟫_ℝ = 0
    rw [real_inner_smul_left, real_inner_smul_right, hu_orth hij, mul_zero, mul_zero]
  have hspan : Submodule.span ℝ (Set.range e) = V := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hu_eq : u i = ‖u i‖ • e i := by
        dsimp [e]
        rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr (hu_ne i))]
      rw [hu_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  ext1 x
  exact (he_orth.starProjection_apply_eq_sum hspan x).symm

/-- **Ambient dimension remark (principal-cosine trace identity)**: for any `k`-dimensional
subspace `L` and `n`-dimensional subspace `V` of `ℝ^N`,
`tr(P_L ∘ₗ P_V) = ∑ j : Fin (min k n), (L.principalCosines V j) ^ 2`. -/
theorem ambient_trace_starProjection_eq_sum_principalCosines_sq {N k n : ℕ}
    {L V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (hL : Module.finrank ℝ L = k) (hV : Module.finrank ℝ V = n) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (L.starProjection.toLinearMap ∘ₗ V.starProjection.toLinearMap) =
      ∑ j : Fin (min k n), L.principalCosines V j ^ 2 := by
  let C : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (L.cosThetaMap V : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
  have hC_adj : LinearMap.adjoint C ∘ₗ C =
      L.starProjection.toLinearMap ∘ₗ V.starProjection.toLinearMap ∘ₗ
        L.starProjection.toLinearMap := by
    ext1 x
    change (LinearMap.adjoint C ∘ₗ C) x =
      L.starProjection (V.starProjection (L.starProjection x))
    dsimp [C]
    rw [Submodule.cosThetaMap_def, ContinuousLinearMap.toLinearMap_comp, LinearMap.adjoint_comp,
      V.starProjection_isSymmetric.adjoint_eq, L.starProjection_isSymmetric.adjoint_eq]
    change L.starProjection (V.starProjection (V.starProjection (L.starProjection x))) =
      L.starProjection (V.starProjection (L.starProjection x))
    rw [V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem _)]
  have htr :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
          (L.starProjection.toLinearMap ∘ₗ V.starProjection.toLinearMap) =
        (L.principalCosines V).sum fun _ s ↦ s ^ 2 := by
    rw [← LinearMap.trace_starProjection_comp_starProjection V.starProjection.toLinearMap L,
      ← hC_adj]
    simpa only [Submodule.principalCosines_def, RCLike.ofReal_real_eq_id, id_eq] using
      C.trace_adjoint_comp_self_eq_sum_sq_singularValues
  have hzero : ∀ i : ℕ, min k n ≤ i → L.principalCosines V i = 0 := by
    intro i hi
    rcases le_total k n with hkn | hnk
    · rw [min_eq_left hkn] at hi
      exact L.principalCosines_of_finrank_le V (hL.symm ▸ hi)
    · rw [min_eq_right hnk] at hi
      rw [L.principalCosines_comm V]
      exact V.principalCosines_of_finrank_le L (hV.symm ▸ hi)
  have hsupp : (L.principalCosines V).support ⊆ Finset.range (min k n) := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi
    rw [Finset.mem_range]
    by_contra hnot
    exact hi (hzero i (not_lt.mp hnot))
  rw [htr, Finsupp.sum_of_support_subset _ hsupp (fun _ s ↦ s ^ 2)
    (fun _ _ ↦ zero_pow two_ne_zero), ← Fin.sum_univ_eq_sum_range]

/-- **Ambient dimension remark (Björck–Golub principal-angle trace identity)**: with ascending
principal angles `ϑ_j = Real.arccos (L.principalCosines V j)` in `[0, π / 2]`,
`tr(P_L ∘ₗ P_V) = ∑ j : Fin (min k n), Real.cos (ϑ_j) ^ 2`. -/
theorem ambient_trace_starProjection_eq_sum_cos_sq {N k n : ℕ}
    {L V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (hL : Module.finrank ℝ L = k) (hV : Module.finrank ℝ V = n) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (L.starProjection.toLinearMap ∘ₗ V.starProjection.toLinearMap) =
      ∑ j : Fin (min k n), Real.cos (Real.arccos (L.principalCosines V j)) ^ 2 := by
  rw [ambient_trace_starProjection_eq_sum_principalCosines_sq hL hV]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.cos_arccos (by linarith [L.principalCosines_nonneg V j])
    (L.principalCosines_le_one V j)]

/-- **Ambient dimension remark (principal-angles cosine identity)**: in terms of the
`TauCeti` principal angles `L.principalAngles V`, for `k = finrank ℝ L`,
`tr(P_L ∘ₗ P_V) = ∑ j : Fin k, Real.cos (L.principalAngles V j) ^ 2`. -/
theorem ambient_trace_starProjection_eq_sum_cos_sq_principalAngles {N k : ℕ}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hL : Module.finrank ℝ L = k)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (L.starProjection.toLinearMap ∘ₗ V.starProjection.toLinearMap) =
      ∑ j : Fin k, Real.cos (L.principalAngles V j) ^ 2 := by
  let S : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (L.sinThetaMap V : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
  have hS_adj : LinearMap.adjoint S ∘ₗ S =
      L.starProjection.toLinearMap -
        L.starProjection.toLinearMap ∘ₗ V.starProjection.toLinearMap ∘ₗ
          L.starProjection.toLinearMap := by
    ext1 x
    change (LinearMap.adjoint S ∘ₗ S) x =
      L.starProjection x - L.starProjection (V.starProjection (L.starProjection x))
    dsimp [S]
    rw [Submodule.sinThetaMap_def, ContinuousLinearMap.toLinearMap_comp, LinearMap.adjoint_comp,
      Vᗮ.starProjection_isSymmetric.adjoint_eq, L.starProjection_isSymmetric.adjoint_eq]
    change L.starProjection (Vᗮ.starProjection (Vᗮ.starProjection (L.starProjection x))) =
      L.starProjection x - L.starProjection (V.starProjection (L.starProjection x))
    rw [Vᗮ.starProjection_eq_self_iff.mpr (Vᗮ.starProjection_apply_mem _),
      Submodule.starProjection_orthogonal_val, map_sub,
      L.starProjection_eq_self_iff.mpr (L.starProjection_apply_mem x)]
  have htrL : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) L.starProjection.toLinearMap =
      (k : ℝ) := by
    have h := TauCeti.LinearMap.trace_eq_mul_finrank_range
      (f := (L.starProjection.toLinearMap : Module.End ℝ (EuclideanSpace ℝ (Fin N)))) (a := (1 : ℝ))
      (by
        ext1 x
        change L.starProjection (L.starProjection x) = (1 : ℝ) • L.starProjection x
        rw [one_smul]
        exact Submodule.starProjection_eq_self_iff.mpr (L.starProjection_apply_mem x))
    rw [one_mul, L.range_starProjection, hL] at h
    exact h
  have hsin_sum :
      ∑ j : Fin k, L.principalSines V j ^ 2 =
        (k : ℝ) -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
            (L.starProjection.toLinearMap ∘ₗ V.starProjection.toLinearMap) := by
    have htrS :
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) (LinearMap.adjoint S ∘ₗ S) =
          (L.principalSines V).sum fun _ s ↦ s ^ 2 := by
      simpa only [S, Submodule.principalSines_def, RCLike.ofReal_real_eq_id, id_eq] using
        S.trace_adjoint_comp_self_eq_sum_sq_singularValues
    rw [hS_adj, map_sub, LinearMap.trace_starProjection_comp_starProjection, htrL] at htrS
    have hsupp : (L.principalSines V).support ⊆ Finset.range k := by
      intro i hi
      rw [Finsupp.mem_support_iff] at hi
      rw [Finset.mem_range]
      by_contra hnot
      exact hi (L.principalSines_of_finrank_le V (hL.symm ▸ not_lt.mp hnot))
    rw [Finsupp.sum_of_support_subset _ hsupp (fun _ s ↦ s ^ 2)
      (fun _ _ ↦ zero_pow two_ne_zero), ← Fin.sum_univ_eq_sum_range] at htrS
    exact htrS.symm
  have hcos_sq :
      ∑ j : Fin k, Real.cos (L.principalAngles V j) ^ 2 =
        ∑ j : Fin k, (1 - L.principalSines V j ^ 2) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← L.sin_principalAngles V j]
    exact Real.cos_sq' (L.principalAngles V j)
  rw [hcos_sq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    hsin_sum]
  ring

private lemma trace_starProjection_comp_eq_sum_norm_sq {N : ℕ}
    (L V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (L.starProjection.toLinearMap ∘ₗ V.starProjection.toLinearMap) =
      ∑ i : Fin (Module.finrank ℝ L),
        ‖V.starProjection ((stdOrthonormalBasis ℝ L i : EuclideanSpace ℝ (Fin N)))‖ ^ 2 := by
  let bL := stdOrthonormalBasis ℝ L
  let T := V.starProjection.toLinearMap
  have hsplit : L.starProjection.toLinearMap =
      L.subtype ∘ₗ L.orthogonalProjectionOnto.toLinearMap := by
    ext1 x
    rfl
  calc
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) (L.starProjection.toLinearMap ∘ₗ T)
        = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
            (L.subtype ∘ₗ (L.orthogonalProjectionOnto.toLinearMap ∘ₗ T)) := by
          rw [hsplit, LinearMap.comp_assoc]
    _ = LinearMap.trace ℝ L (L.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ L.subtype) := by
          rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
    _ = ∑ i, ⟪bL i, (L.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ L.subtype) (bL i)⟫_ℝ :=
          LinearMap.trace_eq_sum_inner _ bL
    _ = ∑ i, ‖V.starProjection (bL i : EuclideanSpace ℝ (Fin N))‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
            ContinuousLinearMap.coe_coe,
            L.inner_orthogonalProjectionOnto_eq_of_mem_left]
          have h := V.re_inner_starProjection_eq_normSq (bL i : EuclideanSpace ℝ (Fin N))
          rw [RCLike.re_to_real, real_inner_comm] at h
          rw [Submodule.starProjection_apply, Submodule.norm_coe, ← h]
          rfl

/-- **Ambient dimension remark (trace upper bound)**: for any two subspaces `L` and `V` of
`ℝ^N`, `tr(P_L ∘ₗ P_V) ≤ dim L`. -/
theorem ambient_trace_starProjection_le_finrank {N : ℕ}
    (L V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (L.starProjection.toLinearMap ∘ₗ V.starProjection.toLinearMap) ≤
      (Module.finrank ℝ L : ℝ) := by
  let bL := stdOrthonormalBasis ℝ L
  let v : Fin (Module.finrank ℝ L) → EuclideanSpace ℝ (Fin N) :=
    fun i ↦ (bL i : EuclideanSpace ℝ (Fin N))
  have hv : Orthonormal ℝ v := bL.orthonormal.comp_linearIsometry L.subtypeₗᵢ
  rw [trace_starProjection_comp_eq_sum_norm_sq]
  calc
    ∑ i, ‖V.starProjection (v i)‖ ^ 2
        ≤ ∑ i : Fin (Module.finrank ℝ L), ‖v i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (V.norm_starProjection_apply_le (v i)) 2
    _ = (Module.finrank ℝ L : ℝ) := by
          simp [hv.1]

/-- **Ambient dimension remark (equality criterion)**: for any subspaces `L` and `V` of `ℝ^N`,
`tr(P_L ∘ₗ P_V) = dim L` if and only if `L ≤ V`. -/
theorem ambient_trace_starProjection_eq_finrank_iff {N : ℕ}
    (L V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (L.starProjection.toLinearMap ∘ₗ V.starProjection.toLinearMap) =
      (Module.finrank ℝ L : ℝ) ↔ L ≤ V := by
  let bL := stdOrthonormalBasis ℝ L
  let v : Fin (Module.finrank ℝ L) → EuclideanSpace ℝ (Fin N) :=
    fun i ↦ (bL i : EuclideanSpace ℝ (Fin N))
  have hv : Orthonormal ℝ v := bL.orthonormal.comp_linearIsometry L.subtypeₗᵢ
  rw [trace_starProjection_comp_eq_sum_norm_sq]
  constructor
  · intro heq
    have hdiff : ∑ i, (1 - ‖V.starProjection (v i)‖ ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      change (Module.finrank ℝ L : ℝ) - ∑ i, ‖V.starProjection (v i)‖ ^ 2 = 0
      rw [heq, sub_self]
    have hnonneg : ∀ i, 0 ≤ 1 - ‖V.starProjection (v i)‖ ^ 2 := fun i ↦ by
      have hle : ‖V.starProjection (v i)‖ ≤ 1 := by
        simpa [hv.1 i] using V.norm_starProjection_apply_le (v i)
      nlinarith [norm_nonneg (V.starProjection (v i))]
    have hmem : ∀ i, v i ∈ V := fun i ↦ by
      have hi : 1 - ‖V.starProjection (v i)‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg j).mp hdiff i (Finset.mem_univ i)
      have hnorm_eq : ‖V.starProjection (v i)‖ = ‖v i‖ := by
        rw [hv.1 i]
        nlinarith [norm_nonneg (V.starProjection (v i))]
      exact (V.mem_iff_norm_starProjection (v i)).mpr hnorm_eq
    intro x hx
    have hx' : x = ∑ i, bL.repr ⟨x, hx⟩ i • v i := by
      have hs := congrArg (Subtype.val : L → EuclideanSpace ℝ (Fin N)) (bL.sum_repr ⟨x, hx⟩)
      simpa [v] using hs.symm
    rw [hx']
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hmem i)
  · intro hLV
    have hsum : ∑ i, ‖V.starProjection (v i)‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [V.norm_starProjection_apply (hLV (bL i).2)]
    rw [hsum]
    simp [hv.1]

end MasterIdentity

end Papers.arxiv_2609_01226

end
