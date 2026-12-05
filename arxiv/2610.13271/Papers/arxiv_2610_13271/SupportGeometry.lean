module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenwen Zhang, Qi Liu, "On Surjective
   Max-Phase Isometries of Schatten p-Classes (0<p<1)", arXiv:2610.13271v1,
   https://arxiv.org/abs/2610.13271v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13271.SchattenQuasiClass

import PaperLib.Analysis.InnerProductSpace.HolderMcCarthy
import PaperLib.Analysis.Matrix.SchattenDuhamel
import PaperLib.Analysis.OperatorIdeal.FiniteRank
import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import PaperLib.Analysis.OperatorIdeal.SchattenHolder
import TauCeti.Analysis.InnerProductSpace.Frame
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Rotfel'd–McCarthy Subadditivity and Support-Orthogonality Equality

This module proves Rotfel'd–McCarthy $p$-power subadditivity `schattenQuasiNorm_add_rpow_le` and
the two-sided support-orthogonality equality characterization
`schattenQuasiNorm_add_rpow_eq_iff_supportOrthogonal` for $0 < p < 1$ in Lean with standard axioms.
-/

public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped BigOperators ENNReal NNReal InnerProduct InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2610_13271

section SupportOrthogonalProps

variable {p : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma synthesisCLM_rankOne_sum {m : ℕ} (σ : Fin m → ℝ) (hσ : ∀ j, 0 ≤ σ j)
    (u v : Fin m → H) :
    let W : EuclideanSpace ℂ (Fin m) →L[ℂ] H :=
      LinearMap.toContinuousLinearMap
        (TauCeti.synthesisMap ℂ (fun j ↦ (Real.sqrt (σ j) : ℂ) • v j))
    let Z : EuclideanSpace ℂ (Fin m) →L[ℂ] H :=
      LinearMap.toContinuousLinearMap
        (TauCeti.synthesisMap ℂ (fun j ↦ (Real.sqrt (σ j) : ℂ) • u j))
    (∑ j : Fin m, (σ j : ℂ) • rankOne ℂ (v j) (u j)) = W ∘L Z† := by
  intro W Z
  have hZadj (x : H) (j : Fin m) :
      ((Z†) x) j = (Real.sqrt (σ j) : ℂ) * ⟪u j, x⟫_ℂ := by
    have h := EuclideanSpace.inner_single_left j (1 : ℂ) ((Z†) x)
    rw [map_one, one_mul, ContinuousLinearMap.adjoint_inner_right] at h
    have hZ_single : Z (EuclideanSpace.single j (1 : ℂ)) = (Real.sqrt (σ j) : ℂ) • u j := by
      simp [Z, one_smul]
    rw [← h, hZ_single, inner_smul_left, Complex.conj_ofReal]
  ext x
  rw [ContinuousLinearMap.comp_apply, sum_apply]
  change ∑ j : Fin m, ((σ j : ℂ) • rankOne ℂ (v j) (u j)) x =
    TauCeti.synthesisMap ℂ (fun j ↦ (Real.sqrt (σ j) : ℂ) • v j) ((Z†) x)
  rw [TauCeti.synthesisMap_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hZadj x j, smul_apply, rankOne_apply, smul_smul, smul_smul]
  congr 1
  calc (σ j : ℂ) * ⟪u j, x⟫_ℂ
      = ((Real.sqrt (σ j) * Real.sqrt (σ j) : ℝ) : ℂ) * ⟪u j, x⟫_ℂ := by
          rw [Real.mul_self_sqrt (hσ j)]
    _ = (Real.sqrt (σ j) : ℂ) * ⟪u j, x⟫_ℂ * (Real.sqrt (σ j) : ℂ) := by
          push_cast; ring

omit [CompleteSpace H] in
private lemma rpow_le_concave_tangent {c t q : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    t ^ q ≤ (1 - q) * c ^ q + q * c ^ (q - 1) * t := by
  rcases hq1.eq_or_lt with rfl | hlt
  · simp
  · have hamgm := Real.geom_mean_le_arith_mean2_weighted hq0.le (sub_nonneg.mpr hlt.le)
      ht hc.le (by ring)
    have hmul := mul_le_mul_of_nonneg_left hamgm (Real.rpow_nonneg hc.le (q - 1))
    have hlhs : c ^ (q - 1) * (t ^ q * c ^ (1 - q)) = t ^ q := by
      calc c ^ (q - 1) * (t ^ q * c ^ (1 - q))
          = t ^ q * (c ^ (q - 1) * c ^ (1 - q)) := by ring
        _ = t ^ q * 1 := by
            rw [← Real.rpow_add hc, show q - 1 + (1 - q) = 0 by ring, Real.rpow_zero]
        _ = t ^ q := mul_one _
    have hrhs : c ^ (q - 1) * (q * t + (1 - q) * c) =
        (1 - q) * c ^ q + q * c ^ (q - 1) * t := by
      have hc1 : c ^ (q - 1) * c = c ^ q := by rw [← Real.rpow_add_one hc.ne', sub_add_cancel]
      calc c ^ (q - 1) * (q * t + (1 - q) * c)
          = (1 - q) * (c ^ (q - 1) * c) + q * c ^ (q - 1) * t := by ring
        _ = (1 - q) * c ^ q + q * c ^ (q - 1) * t := by rw [hc1]
    linarith

omit [CompleteSpace H] in
private lemma weighted_sum_rpow_le {m : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {w x : Fin m → ℝ} (hw : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : Fin m, w k = 1)
    (hx : ∀ k, 0 ≤ x k) :
    ∑ k : Fin m, w k * x k ^ q ≤ (∑ k : Fin m, w k * x k) ^ q := by
  set c : ℝ := ∑ k : Fin m, w k * x k
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (hx k) : 0 ≤ c) with
    hc0 | hc_pos
  · have hterm0 (k : Fin m) : w k * x k ^ q = 0 := by
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ mul_nonneg (hw l) (hx l)).mp
        hc0.symm k (Finset.mem_univ k)
      rcases mul_eq_zero.mp hk0 with h1 | h2
      · simp [h1]
      · rw [h2, Real.zero_rpow hq0.ne', mul_zero]
    rw [Finset.sum_eq_zero (fun k _ ↦ hterm0 k), show c = 0 from hc0.symm, Real.zero_rpow hq0.ne']
  · calc ∑ k : Fin m, w k * x k ^ q
        ≤ ∑ k : Fin m, w k * ((1 - q) * c ^ q + q * c ^ (q - 1) * x k) :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (rpow_le_concave_tangent hc_pos (hx k) hq0 hq1) (hw k)
      _ = (∑ k : Fin m, w k) * ((1 - q) * c ^ q) +
            q * c ^ (q - 1) * ∑ k : Fin m, w k * x k := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = c ^ q := by
          rw [hw_sum, one_mul]
          have hc1 : c ^ (q - 1) * c = c ^ q := by
            rw [← Real.rpow_add_one hc_pos.ne', sub_add_cancel]
          calc (1 - q) * c ^ q + q * c ^ (q - 1) * c
              = (1 - q) * c ^ q + q * (c ^ (q - 1) * c) := by ring
            _ = (1 - q) * c ^ q + q * c ^ q := by rw [hc1]
            _ = c ^ q := by ring

omit [CompleteSpace H] in
private lemma eq_of_concave_rpow_sum_eq {m : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {w x : Fin m → ℝ} (hw : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : Fin m, w k = 1)
    (hx : ∀ k, 0 ≤ x k)
    (heq : ∑ k : Fin m, w k * x k ^ q = (∑ k : Fin m, w k * x k) ^ q) :
    ∀ k, 0 < w k → x k = ∑ l : Fin m, w l * x l := by
  set c : ℝ := ∑ l : Fin m, w l * x l
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hw l) (hx l) : 0 ≤ c) with
    hc0 | hc_pos
  · intro k hwk
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ mul_nonneg (hw l) (hx l)).mp
      hc0.symm k (Finset.mem_univ k)
    rw [show c = 0 from hc0.symm]
    exact (mul_eq_zero.mp hk0).resolve_left hwk.ne'
  · have hsum_rhs : ∑ k : Fin m, w k * ((1 - q) * c ^ q + q * c ^ (q - 1) * x k) = c ^ q := by
      have hc1 : c ^ (q - 1) * c = c ^ q := by rw [← Real.rpow_add_one hc_pos.ne', sub_add_cancel]
      calc ∑ k : Fin m, w k * ((1 - q) * c ^ q + q * c ^ (q - 1) * x k)
          = (∑ k : Fin m, w k) * ((1 - q) * c ^ q) +
              q * c ^ (q - 1) * ∑ k : Fin m, w k * x k := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
              congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (1 - q) * c ^ q + q * (c ^ (q - 1) * c) := by rw [hw_sum, one_mul]; ring
        _ = c ^ q := by rw [hc1]; ring
    have hdiff_zero : ∑ k : Fin m,
        w k * (((1 - q) * c ^ q + q * c ^ (q - 1) * x k) - x k ^ q) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hsum_rhs, heq, sub_self]
    intro k hwk
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
      mul_nonneg (hw l) (sub_nonneg.mpr (rpow_le_concave_tangent hc_pos (hx l) hq0 hq1.le))).mp
        hdiff_zero k (Finset.mem_univ k)
    have hpt_eq : x k ^ q = (1 - q) * c ^ q + q * c ^ (q - 1) * x k := by
      linarith [(mul_eq_zero.mp hterm_zero).resolve_left hwk.ne']
    have hamgm_eq : x k ^ q * c ^ (1 - q) = q * x k + (1 - q) * c := by
      have hc1 : c ^ q * c ^ (1 - q) = c := by
        rw [← Real.rpow_add hc_pos, show q + (1 - q) = 1 by ring, Real.rpow_one]
      have hc2 : c ^ (q - 1) * c ^ (1 - q) = 1 := by
        rw [← Real.rpow_add hc_pos, show q - 1 + (1 - q) = 0 by ring, Real.rpow_zero]
      calc x k ^ q * c ^ (1 - q)
          = ((1 - q) * c ^ q + q * c ^ (q - 1) * x k) * c ^ (1 - q) := by rw [hpt_eq]
        _ = (1 - q) * (c ^ q * c ^ (1 - q)) + q * x k * (c ^ (q - 1) * c ^ (1 - q)) := by ring
        _ = q * x k + (1 - q) * c := by rw [hc1, hc2]; ring
    exact (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hq0 (sub_pos.mpr hq1)
      (hx k) hc_pos.le (by ring)).mp hamgm_eq

omit [CompleteSpace H] in
/-- Shared finite-dimensional SVD Gram expansion for a synthesis operator
`W : EuclideanSpace ℂ (Fin m) →L[ℂ] H`. -/
private lemma synthesis_rightSingularBasis_decomp {m : ℕ} (w : Fin m → H) :
    let W : EuclideanSpace ℂ (Fin m) →L[ℂ] H :=
      LinearMap.toContinuousLinearMap (TauCeti.synthesisMap ℂ w)
    let e := EuclideanSpace.basisFun (Fin m) ℂ
    ∃ v' : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)),
      (∀ n ≥ m, W.singularValue n = 0) ∧
      (∀ j : Fin m, ∑ k : Fin m, ‖⟪v' k, e j⟫_ℂ‖ ^ 2 * (W.singularValue k : ℝ) ^ 2 = ‖w j‖ ^ 2) ∧
      (∀ (j₁ j₂ : Fin m),
        (∀ k : Fin m, 0 < ‖⟪v' k, e j₁⟫_ℂ‖ ^ 2 → (W.singularValue k : ℝ) ^ 2 = ‖w j₁‖ ^ 2) →
        j₁ ≠ j₂ → ⟪w j₁, w j₂⟫_ℂ = 0) := by
  intro W e
  set R : Submodule ℂ H := LinearMap.range (W : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] H)
  have : FiniteDimensional ℂ R := inferInstance
  have hsv_eq (n : ℕ) : W.singularValue n = W.rangeRestrict.singularValue n := by
    refine le_antisymm ?_ ?_
    · have hWR_eq : W = R.subtypeL ∘L W.rangeRestrict := by ext x; rfl
      calc W.singularValue n = (R.subtypeL ∘L W.rangeRestrict).singularValue n := by rw [← hWR_eq]
        _ ≤ ‖R.subtypeL‖₊ * W.rangeRestrict.singularValue n :=
            ContinuousLinearMap.singularValue_comp_le_left R.subtypeL W.rangeRestrict n
        _ ≤ 1 * W.rangeRestrict.singularValue n :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast R.norm_subtypeL_le) zero_le
        _ = W.rangeRestrict.singularValue n := one_mul _
    · have hproj : W.rangeRestrict = R.orthogonalProjectionOnto ∘L W := by
        ext x; change W x = R.starProjection (W x)
        exact (R.starProjection_eq_self_iff.mpr
          (LinearMap.mem_range_self (W : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] H) x)).symm
      calc W.rangeRestrict.singularValue n
          = (R.orthogonalProjectionOnto ∘L W).singularValue n := by rw [← hproj]
        _ ≤ ‖R.orthogonalProjectionOnto‖₊ * W.singularValue n :=
            ContinuousLinearMap.singularValue_comp_le_left R.orthogonalProjectionOnto W n
        _ ≤ 1 * W.singularValue n := mul_le_mul_of_nonneg_right
            (by exact_mod_cast Submodule.orthogonalProjectionOnto_norm_le R) zero_le
        _ = W.singularValue n := one_mul _
  let A : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] R :=
    (W.rangeRestrict : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] R)
  let G : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m) := LinearMap.adjoint A ∘ₗ A
  let v' : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)) :=
    A.rightSingularBasis.reindex (finCongr (by rw [finrank_euclideanSpace, Fintype.card_fin]))
  have hGv' (k : Fin m) : G (v' k) = (((W.singularValue k : ℝ) ^ 2 : ℝ) : ℂ) • v' k := by
    have hidx : (W.singularValue k : ℝ) = A.singularValues k := by
      rw [hsv_eq k, W.rangeRestrict.singularValue_eq_linearMap_singularValues k]
    rw [hidx]
    simpa [G, v'] using A.adjoint_comp_self_rightSingularBasis
      ((finCongr (by rw [finrank_euclideanSpace, Fintype.card_fin])).symm k)
  have hAej (j : Fin m) : (A (e j) : H) = w j := by change W (e j) = w j; simp [W, e, one_smul]
  have hinner_G (k j : Fin m) :
      ⟪v' k, G (e j)⟫_ℂ = (((W.singularValue k : ℝ) ^ 2 : ℝ) : ℂ) * ⟪v' k, e j⟫_ℂ := by
    have hs : ⟪v' k, G (e j)⟫_ℂ = ⟪G (v' k), e j⟫_ℂ := by
      simp [G, LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
    rw [hs, hGv' k, inner_smul_left, Complex.conj_ofReal]
  refine ⟨v', fun n hn ↦ W.singularValue_eq_zero_of_rank_domain_le
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
        exact_mod_cast hn), fun j ↦ ?_, fun j₁ j₂ hconst hne ↦ ?_⟩
  · have hGe : RCLike.re ⟪e j, G (e j)⟫_ℂ = ‖w j‖ ^ 2 := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, Submodule.coe_inner, hAej j,
        inner_self_eq_norm_sq]
    have htr : ⟪e j, G (e j)⟫_ℂ = ∑ k : Fin m, ⟪e j, v' k⟫_ℂ * ⟪v' k, G (e j)⟫_ℂ := by
      conv_lhs => rw [(v'.sum_repr' (G (e j))).symm]
      rw [inner_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right, mul_comm]
    have hre : ‖w j‖ ^ 2 = ∑ k : Fin m, RCLike.re (⟪e j, v' k⟫_ℂ * ⟪v' k, G (e j)⟫_ℂ) := by
      rw [← hGe, htr, map_sum]
    rw [hre]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hinner_G k j, ← inner_conj_symm (e j) (v' k)]
    set z : ℂ := ⟪v' k, e j⟫_ℂ
    have hz : starRingEnd ℂ z * ((((W.singularValue k : ℝ) ^ 2 : ℝ) : ℂ) * z) =
        ((‖z‖ ^ 2 * (W.singularValue k : ℝ) ^ 2 : ℝ) : ℂ) := by
      calc starRingEnd ℂ z * ((((W.singularValue k : ℝ) ^ 2 : ℝ) : ℂ) * z)
          = (starRingEnd ℂ z * z) * (((W.singularValue k : ℝ) ^ 2 : ℝ) : ℂ) := by ring
        _ = ((‖z‖ ^ 2 : ℝ) : ℂ) * (((W.singularValue k : ℝ) ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm (starRingEnd ℂ z) z, RCLike.mul_conj]; push_cast; rfl
        _ = ((‖z‖ ^ 2 * (W.singularValue k : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hz]; exact (Complex.ofReal_re _).symm
  · have hGej : G (e j₁) = ((‖w j₁‖ ^ 2 : ℝ) : ℂ) • e j₁ := by
      rw [← v'.sum_repr' (G (e j₁)), ← v'.sum_repr' (((‖w j₁‖ ^ 2 : ℝ) : ℂ) • e j₁)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [hinner_G k j₁, inner_smul_right]
      by_cases hzk : ⟪v' k, e j₁⟫_ℂ = 0
      · simp [hzk]
      · rw [hconst k (sq_pos_of_pos (norm_pos_iff.mpr hzk))]
    have h0 : ⟪e j₂, G (e j₁)⟫_ℂ = 0 := by
      rw [hGej, inner_smul_right, e.orthonormal.2 hne.symm, mul_zero]
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, Submodule.coe_inner,
      hAej j₂, hAej j₁] at h0
    exact inner_eq_zero_symm.mp h0

omit [CompleteSpace H] in
private lemma sum_singularValue_synthesis_rpow_le {m : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (w : Fin m → H) :
    let W : EuclideanSpace ℂ (Fin m) →L[ℂ] H :=
      LinearMap.toContinuousLinearMap (TauCeti.synthesisMap ℂ w)
    ∑' n : ℕ, (W.singularValue n : ℝ) ^ (2 * q) ≤ ∑ j : Fin m, (‖w j‖ ^ 2) ^ q := by
  intro W
  let e := EuclideanSpace.basisFun (Fin m) ℂ
  obtain ⟨v', hsv0, hcol, -⟩ := synthesis_rightSingularBasis_decomp w
  have htsum_eq : ∑' n : ℕ, (W.singularValue n : ℝ) ^ (2 * q) =
      ∑ k : Fin m, ((W.singularValue k : ℝ) ^ 2) ^ q := by
    rw [tsum_eq_sum (s := Finset.range m) fun n hn ↦ by
      rw [hsv0 n (not_lt.mp (Finset.mem_range.not.mp hn)), NNReal.coe_zero,
        Real.zero_rpow (mul_pos two_pos hq0).ne'],
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.rpow_natCast (W.singularValue k : ℝ) 2,
      ← Real.rpow_mul (NNReal.coe_nonneg _), Nat.cast_ofNat]
  have hrow_sum (k : Fin m) : ∑ j : Fin m, ‖⟪v' k, e j⟫_ℂ‖ ^ 2 = 1 := by
    simpa [v'.orthonormal.1 k] using e.sum_sq_norm_inner_left (v' k)
  have hcol_sum (j : Fin m) : ∑ k : Fin m, ‖⟪v' k, e j⟫_ℂ‖ ^ 2 = 1 := by
    have h := v'.sum_sq_norm_inner_right (e j)
    rw [e.orthonormal.1 j, one_pow] at h
    exact (Finset.sum_congr rfl fun k _ ↦ by rw [norm_inner_symm]).trans h
  rw [htsum_eq]
  calc ∑ k : Fin m, ((W.singularValue k : ℝ) ^ 2) ^ q
      = ∑ k : Fin m, (∑ j : Fin m, ‖⟪v' k, e j⟫_ℂ‖ ^ 2) * ((W.singularValue k : ℝ) ^ 2) ^ q :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hrow_sum k, one_mul]
    _ = ∑ j : Fin m, ∑ k : Fin m, ‖⟪v' k, e j⟫_ℂ‖ ^ 2 * ((W.singularValue k : ℝ) ^ 2) ^ q := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    _ ≤ ∑ j : Fin m, (‖w j‖ ^ 2) ^ q := Finset.sum_le_sum fun j _ ↦ by
          rw [← hcol j]
          exact weighted_sum_rpow_le hq0 hq1 (fun _ ↦ sq_nonneg _) (hcol_sum j)
            (fun _ ↦ sq_nonneg _)

private lemma tsum_singularValue_rankOne_sum_rpow_le {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (σ : Fin m → ℝ) (hσ : ∀ j, 0 ≤ σ j) (u v : Fin m → H)
    (hu : ∀ j, ‖u j‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ∑' n : ℕ, ((∑ j : Fin m, (σ j : ℂ) • rankOne ℂ (v j) (u j)).singularValue n : ℝ≥0∞) ^ p ≤
      ENNReal.ofReal (∑ j : Fin m, σ j ^ p) := by
  let W : EuclideanSpace ℂ (Fin m) →L[ℂ] H :=
    LinearMap.toContinuousLinearMap
      (TauCeti.synthesisMap ℂ (fun j ↦ (Real.sqrt (σ j) : ℂ) • v j))
  let Z : EuclideanSpace ℂ (Fin m) →L[ℂ] H :=
    LinearMap.toContinuousLinearMap
      (TauCeti.synthesisMap ℂ (fun j ↦ (Real.sqrt (σ j) : ℂ) • u j))
  have hfac : (∑ j : Fin m, (σ j : ℂ) • rankOne ℂ (v j) (u j)) = W ∘L Z† :=
    synthesisCLM_rankOne_sum σ hσ u v
  have h2p : 0 < 2 * p := mul_pos two_pos hp0
  have hrec : 1 / p = 1 / (2 * p) + 1 / (2 * p) := by field_simp [hp0.ne']; ring
  have hhold := ContinuousLinearMap.tsum_singularValue_comp_rpow_le W (Z†) h2p h2p hp0 hrec
  have hbound ( y : Fin m → H ) (hy : ∀ j, ‖y j‖ ≤ 1) :
      ∑' n : ℕ,
        ((LinearMap.toContinuousLinearMap
          (TauCeti.synthesisMap ℂ (fun j ↦ (Real.sqrt (σ j) : ℂ) • y j))).singularValue n :
          ℝ≥0∞) ^ (2 * p) ≤ ENNReal.ofReal (∑ j : Fin m, σ j ^ p) := by
    let Y := LinearMap.toContinuousLinearMap
      (TauCeti.synthesisMap ℂ (fun j ↦ (Real.sqrt (σ j) : ℂ) • y j))
    have hreal := sum_singularValue_synthesis_rpow_le hp0 hp1
      (fun j ↦ (Real.sqrt (σ j) : ℂ) • y j)
    have hrhs : ∑ j : Fin m, (‖(Real.sqrt (σ j) : ℂ) • y j‖ ^ 2) ^ p ≤ ∑ j : Fin m, σ j ^ p :=
      Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (sq_nonneg _)
        (by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hσ j)]
            exact mul_le_of_le_one_right (hσ j) (by nlinarith [norm_nonneg (y j), hy j])) hp0.le
    have hsumm : Summable fun n : ℕ ↦ (Y.singularValue n : ℝ) ^ (2 * p) :=
      summable_of_ne_finset_zero (s := Finset.range m) fun n hn ↦ by
        rw [Y.singularValue_eq_zero_of_rank_domain_le
          (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
              exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hn)),
          NNReal.coe_zero, Real.zero_rpow h2p.ne']
    have hcoe : (fun n : ℕ ↦ (Y.singularValue n : ℝ≥0∞) ^ (2 * p)) =
        fun n : ℕ ↦ ENNReal.ofReal ((Y.singularValue n : ℝ) ^ (2 * p)) := funext fun n ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) h2p.le, ENNReal.ofReal_coe_nnreal]
    rw [hcoe, ← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) _) hsumm]
    exact ENNReal.ofReal_le_ofReal (hreal.trans hrhs)
  have hW_le : ∑' n : ℕ, (W.singularValue n : ℝ≥0∞) ^ (2 * p) ≤
      ENNReal.ofReal (∑ j : Fin m, σ j ^ p) := hbound v hv
  have hZ_le : ∑' n : ℕ, ((Z†).singularValue n : ℝ≥0∞) ^ (2 * p) ≤
      ENNReal.ofReal (∑ j : Fin m, σ j ^ p) := by
    simp_rw [ContinuousLinearMap.singularValue_adjoint]
    exact hbound u hu
  rw [hfac]
  have hrpow_le := hhold.trans (mul_le_mul'
    (ENNReal.rpow_le_rpow hW_le (one_div_nonneg.mpr h2p.le))
    (ENNReal.rpow_le_rpow hZ_le (one_div_nonneg.mpr h2p.le)))
  rw [← ENNReal.rpow_add_of_nonneg _ _ (one_div_nonneg.mpr h2p.le)
    (one_div_nonneg.mpr h2p.le), ← hrec] at hrpow_le
  have hpow := ENNReal.rpow_le_rpow hrpow_le hp0.le
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at hpow

private lemma hasSum_sum_elim {α β E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {f : α → E} {g : β → E} {a b : E}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (Sum.elim f g) (a + b) := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter] at hf hg ⊢
  let π₁ : Finset (α ⊕ β) → Finset α := fun s ↦ s.preimage Sum.inl Sum.inl_injective.injOn
  let π₂ : Finset (α ⊕ β) → Finset β := fun s ↦ s.preimage Sum.inr Sum.inr_injective.injOn
  have hπ₁ : Tendsto π₁ atTop atTop := tendsto_atTop_atTop.mpr fun t ↦
    ⟨t.map ⟨Sum.inl, Sum.inl_injective⟩, fun s hs x hx ↦
      Finset.mem_preimage.mpr (hs (Finset.mem_map.mpr ⟨x, hx, rfl⟩))⟩
  have hπ₂ : Tendsto π₂ atTop atTop := tendsto_atTop_atTop.mpr fun t ↦
    ⟨t.map ⟨Sum.inr, Sum.inr_injective⟩, fun s hs x hx ↦
      Finset.mem_preimage.mpr (hs (Finset.mem_map.mpr ⟨x, hx, rfl⟩))⟩
  refine ((hf.comp hπ₁).add (hg.comp hπ₂)).congr fun s ↦ ?_
  have hs : s = (π₁ s).disjSum (π₂ s) := by ext x; cases x <;> simp [π₁, π₂]
  conv_rhs => rw [hs, Finset.sum_disjSum]
  rfl

/-- **Rotfel'd–McCarthy Schatten $p$-quasi-triangle inequality** ($0 < p \le 1$):
$\|A + B\|_p^p \le \|A\|_p^p + \|B\|_p^p$. -/
theorem schattenQuasiNorm_add_rpow_le (hp0 : 0 < p) (hp1 : p ≤ 1)
    (A B : SchattenClass p H) :
    schattenQuasiNorm (A + B) ^ p ≤ schattenQuasiNorm A ^ p + schattenQuasiNorm B ^ p := by
  classical
  obtain ⟨ιA, eA, fA, σA, _, heA, hfA, hσA_pos, hσA_null, hsumA, hsvA⟩ :=
    A.isCompactOperator.exists_orthonormal_hasSum_rankOne
  obtain ⟨ιB, eB, fB, σB, _, heB, hfB, hσB_pos, hσB_null, hsumB, hsvB⟩ :=
    B.isCompactOperator.exists_orthonormal_hasSum_rankOne
  let ι := ιA ⊕ ιB
  let e : ι → H := Sum.elim eA eB
  let f : ι → H := Sum.elim fA fB
  let σ : ι → ℝ := Sum.elim σA σB
  have hσ_nonneg (i : ι) : 0 ≤ σ i := by cases i <;> [exact (hσA_pos _).le; exact (hσB_pos _).le]
  have he_norm (i : ι) : ‖e i‖ ≤ 1 := by cases i <;> [exact (heA.1 _).le; exact (heB.1 _).le]
  have hf_norm (i : ι) : ‖f i‖ ≤ 1 := by cases i <;> [exact (hfA.1 _).le; exact (hfB.1 _).le]
  have hsumAB : HasSum (fun i : ι ↦ (σ i : ℂ) • rankOne ℂ (f i) (e i)) (A + B).op := by
    rw [SchattenClass.op_add]
    exact (hasSum_sum_elim hsumA hsumB).congr_fun fun i ↦ by cases i <;> rfl
  have htsumA :
      ∑' k : ιA, ENNReal.ofReal (σA k ^ p) = ENNReal.ofReal (schattenQuasiNorm A ^ p) := by
    rw [ofReal_schattenQuasiNorm_rpow hp0 A,
      show (∑' n : ℕ, (A.op.singularValue n : ℝ≥0∞) ^ p) =
        ∑' n : ℕ, ENNReal.ofReal (TauCeti.decreasingRearrangement σA n) ^ p from
        tsum_congr fun n ↦ by rw [← hsvA n, ENNReal.ofReal_coe_nnreal],
      TauCeti.tsum_ofReal_decreasingRearrangement_rpow (fun k ↦ (hσA_pos k).le) hσA_null hp0]
    exact tsum_congr fun k ↦ (ENNReal.ofReal_rpow_of_nonneg (hσA_pos k).le hp0.le).symm
  have htsumB :
      ∑' k : ιB, ENNReal.ofReal (σB k ^ p) = ENNReal.ofReal (schattenQuasiNorm B ^ p) := by
    rw [ofReal_schattenQuasiNorm_rpow hp0 B,
      show (∑' n : ℕ, (B.op.singularValue n : ℝ≥0∞) ^ p) =
        ∑' n : ℕ, ENNReal.ofReal (TauCeti.decreasingRearrangement σB n) ^ p from
        tsum_congr fun n ↦ by rw [← hsvB n, ENNReal.ofReal_coe_nnreal],
      TauCeti.tsum_ofReal_decreasingRearrangement_rpow (fun k ↦ (hσB_pos k).le) hσB_null hp0]
    exact tsum_congr fun k ↦ (ENNReal.ofReal_rpow_of_nonneg (hσB_pos k).le hp0.le).symm
  have htsum_total : ∑' i : ι, ENNReal.ofReal (σ i ^ p) =
      ENNReal.ofReal (schattenQuasiNorm A ^ p + schattenQuasiNorm B ^ p) := by
    rw [ENNReal.ofReal_add (Real.rpow_nonneg (schattenQuasiNorm_nonneg A) p)
      (Real.rpow_nonneg (schattenQuasiNorm_nonneg B) p)]
    have ha := htsumA ▸ (CompleteLattice.summable (f := fun k ↦ ENNReal.ofReal (σA k ^ p))).hasSum
    have hb := htsumB ▸ (CompleteLattice.summable (f := fun k ↦ ENNReal.ofReal (σB k ^ p))).hasSum
    exact ((hasSum_sum_elim ha hb).congr_fun fun i ↦ by cases i <;> rfl).tsum_eq
  have hfin_bound (s : Finset ι) :
      ((∑ i ∈ s, (σ i : ℂ) • rankOne ℂ (f i) (e i)).schattenQuasiGauge p) ≤
        ENNReal.ofReal (schattenQuasiNorm A ^ p + schattenQuasiNorm B ^ p) ^ (1 / p) := by
    let eqv : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    have hsum_reindex : (∑ i ∈ s, (σ i : ℂ) • rankOne ℂ (f i) (e i)) =
        ∑ j : Fin s.card, (σ (eqv j).1 : ℂ) • rankOne ℂ (f (eqv j).1) (e (eqv j).1) := by
      rw [← Finset.sum_coe_sort s]
      exact (eqv.sum_comp (fun x : s ↦ (σ x.1 : ℂ) • rankOne ℂ (f x.1) (e x.1))).symm
    have hstep := tsum_singularValue_rankOne_sum_rpow_le hp0 hp1
      (fun j ↦ σ (eqv j).1) (fun _ ↦ hσ_nonneg _)
      (fun j ↦ e (eqv j).1) (fun j ↦ f (eqv j).1) (fun _ ↦ he_norm _) (fun _ ↦ hf_norm _)
    have hsum_le : ENNReal.ofReal (∑ j : Fin s.card, σ (eqv j).1 ^ p) ≤
        ENNReal.ofReal (schattenQuasiNorm A ^ p + schattenQuasiNorm B ^ p) := by
      rw [← htsum_total, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (hσ_nonneg _) p,
        show (∑ j : Fin s.card, ENNReal.ofReal (σ (eqv j).1 ^ p)) =
          ∑ i ∈ s, ENNReal.ofReal (σ i ^ p) by
          rw [← Finset.sum_coe_sort s]; exact eqv.sum_comp (fun x : s ↦ ENNReal.ofReal (σ x.1 ^ p))]
      exact _root_.sum_le_tsum s
    rw [ContinuousLinearMap.schattenQuasiGauge_of_pos hp0, hsum_reindex]
    exact ENNReal.rpow_le_rpow (hstep.trans hsum_le) (one_div_nonneg.mpr hp0.le)
  have hlsc : (A + B).op.schattenQuasiGauge p ≤
      ENNReal.ofReal (schattenQuasiNorm A ^ p + schattenQuasiNorm B ^ p) ^ (1 / p) := by
    by_contra! hlt
    obtain ⟨s, hs⟩ := (hsumAB.eventually
      (ContinuousLinearMap.lowerSemicontinuous_schattenQuasiGauge
        (𝕜 := ℂ) (E := H) (F := H) hp0 (A + B).op _ hlt)).exists
    exact hs.not_ge (hfin_bound s)
  have hpow := ENNReal.rpow_le_rpow hlsc hp0.le
  rw [ContinuousLinearMap.schattenQuasiGauge_of_pos hp0, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one,
    ← ofReal_schattenQuasiNorm_rpow hp0 (A + B)] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (Real.rpow_nonneg (schattenQuasiNorm_nonneg A) p)
      (Real.rpow_nonneg (schattenQuasiNorm_nonneg B) p))).mp hpow

theorem schattenQuasiNorm_sub_rpow_le (hp0 : 0 < p) (hp1 : p ≤ 1)
    (A B : SchattenClass p H) :
    schattenQuasiNorm (A - B) ^ p ≤ schattenQuasiNorm A ^ p + schattenQuasiNorm B ^ p := by
  simpa only [sub_eq_add_neg, schattenQuasiNorm_neg] using
    schattenQuasiNorm_add_rpow_le hp0 hp1 A (-B)

omit [CompleteSpace H] in
private lemma sum_singularValue_synthesis_finTwo_lt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (w : Fin 2 → H) (hinner : ⟪w 0, w 1⟫_ℂ ≠ 0) :
    let W : EuclideanSpace ℂ (Fin 2) →L[ℂ] H :=
      LinearMap.toContinuousLinearMap (TauCeti.synthesisMap ℂ w)
    ∑' n : ℕ, (W.singularValue n : ℝ) ^ (2 * q) < (‖w 0‖ ^ 2) ^ q + (‖w 1‖ ^ 2) ^ q := by
  intro W
  have hle := sum_singularValue_synthesis_rpow_le hq0 hq1.le w
  rw [Fin.sum_univ_two] at hle
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  obtain ⟨v', hsv0, hcol, horth⟩ := synthesis_rightSingularBasis_decomp w
  have htsum_eq : ∑' n : ℕ, (W.singularValue n : ℝ) ^ (2 * q) =
      ∑ k : Fin 2, ((W.singularValue k : ℝ) ^ 2) ^ q := by
    rw [tsum_eq_sum (s := Finset.range 2) fun n hn ↦ by
      rw [hsv0 n (not_lt.mp (Finset.mem_range.not.mp hn)), NNReal.coe_zero,
        Real.zero_rpow (mul_pos two_pos hq0).ne'],
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.rpow_natCast (W.singularValue k : ℝ) 2,
      ← Real.rpow_mul (NNReal.coe_nonneg _), Nat.cast_ofNat]
  have hrow_sum (k : Fin 2) : ∑ j : Fin 2, ‖⟪v' k, e j⟫_ℂ‖ ^ 2 = 1 := by
    simpa [v'.orthonormal.1 k] using e.sum_sq_norm_inner_left (v' k)
  have hcol_sum (j : Fin 2) : ∑ k : Fin 2, ‖⟪v' k, e j⟫_ℂ‖ ^ 2 = 1 := by
    have h := v'.sum_sq_norm_inner_right (e j)
    rw [e.orthonormal.1 j, one_pow] at h
    exact (Finset.sum_congr rfl fun k _ ↦ by rw [norm_inner_symm]).trans h
  have hjensen (j : Fin 2) :
      ∑ k : Fin 2, ‖⟪v' k, e j⟫_ℂ‖ ^ 2 * ((W.singularValue k : ℝ) ^ 2) ^ q ≤
        (‖w j‖ ^ 2) ^ q := by
    rw [← hcol j]
    exact weighted_sum_rpow_le hq0 hq1.le (fun _ ↦ sq_nonneg _) (hcol_sum j) (fun _ ↦ sq_nonneg _)
  have hsum_jensen :
      (∑ k : Fin 2, ‖⟪v' k, e 0⟫_ℂ‖ ^ 2 * ((W.singularValue k : ℝ) ^ 2) ^ q) +
        (∑ k : Fin 2, ‖⟪v' k, e 1⟫_ℂ‖ ^ 2 * ((W.singularValue k : ℝ) ^ 2) ^ q) =
        (‖w 0‖ ^ 2) ^ q + (‖w 1‖ ^ 2) ^ q := by
    rw [← Fin.sum_univ_two (f := fun j : Fin 2 ↦
      ∑ k : Fin 2, ‖⟪v' k, e j⟫_ℂ‖ ^ 2 * ((W.singularValue k : ℝ) ^ 2) ^ q),
      ← heq, htsum_eq, ← Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul, hrow_sum k, one_mul]
  have hjensen0 :
      ∑ k : Fin 2, ‖⟪v' k, e 0⟫_ℂ‖ ^ 2 * ((W.singularValue k : ℝ) ^ 2) ^ q =
        (∑ k : Fin 2, ‖⟪v' k, e 0⟫_ℂ‖ ^ 2 * (W.singularValue k : ℝ) ^ 2) ^ q := by
    rw [hcol 0]; linarith [hjensen 0, hjensen 1]
  have hconst0 := eq_of_concave_rpow_sum_eq hq0 hq1 (fun _ ↦ sq_nonneg _) (hcol_sum 0)
    (fun _ ↦ sq_nonneg _) hjensen0
  exact hinner (horth 0 1 (fun k hk ↦ by rw [hconst0 k hk, hcol 0]) (by decide))

private lemma schattenQuasiNorm_add_rankOne_rpow_lt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (σ₀ σ₁ : ℝ) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (u₀ u₁ v₀ v₁ : H) (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (hv₀ : ‖v₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hinner : ⟪v₀, v₁⟫_ℂ ≠ 0) :
    schattenQuasiNorm ((σ₀ • mkRankOne hp0 v₀ u₀) + (σ₁ • mkRankOne hp0 v₁ u₁)) ^ p <
      σ₀ ^ p + σ₁ ^ p := by
  let σ : Fin 2 → ℝ := ![σ₀, σ₁]
  let u : Fin 2 → H := ![u₀, u₁]
  let v : Fin 2 → H := ![v₀, v₁]
  have hσ (j : Fin 2) : 0 ≤ σ j := by fin_cases j <;> [exact hσ₀.le; exact hσ₁.le]
  let W : EuclideanSpace ℂ (Fin 2) →L[ℂ] H :=
    LinearMap.toContinuousLinearMap
      (TauCeti.synthesisMap ℂ (fun j ↦ (Real.sqrt (σ j) : ℂ) • v j))
  let Z : EuclideanSpace ℂ (Fin 2) →L[ℂ] H :=
    LinearMap.toContinuousLinearMap
      (TauCeti.synthesisMap ℂ (fun j ↦ (Real.sqrt (σ j) : ℂ) • u j))
  have hfac : ((σ₀ • mkRankOne hp0 v₀ u₀) + (σ₁ • mkRankOne hp0 v₁ u₁)).op = W ∘L Z† := by
    have hs := synthesisCLM_rankOne_sum σ hσ u v
    rw [Fin.sum_univ_two] at hs
    simpa [W, Z, σ, u, v, SchattenClass.op_real_smul, Complex.real_smul] using hs
  have h2p : 0 < 2 * p := mul_pos two_pos hp0
  have hrec : 1 / p = 1 / (2 * p) + 1 / (2 * p) := by field_simp [hp0.ne']; ring
  have hhold := ContinuousLinearMap.tsum_singularValue_comp_rpow_le W (Z†) h2p h2p hp0 hrec
  let wv : Fin 2 → H := fun j ↦ (Real.sqrt (σ j) : ℂ) • v j
  have hwv_in : ⟪wv 0, wv 1⟫_ℂ ≠ 0 := by
    simp only [wv, σ, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hσ₁).ne')
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hσ₀).ne') hinner)
  have hW_lt_real : ∑' n : ℕ, (W.singularValue n : ℝ) ^ (2 * p) < σ₀ ^ p + σ₁ ^ p := by
    have hlt := sum_singularValue_synthesis_finTwo_lt hp0 hp1 wv hwv_in
    have hn0 : ‖wv 0‖ ^ 2 = σ₀ := by
      simp [wv, σ, v, norm_smul, abs_of_nonneg (Real.sqrt_nonneg _), hv₀, Real.sq_sqrt hσ₀.le]
    have hn1 : ‖wv 1‖ ^ 2 = σ₁ := by
      simp [wv, σ, v, norm_smul, abs_of_nonneg (Real.sqrt_nonneg _), hv₁, Real.sq_sqrt hσ₁.le]
    rwa [hn0, hn1] at hlt
  have hZ_le_real : ∑' n : ℕ, ((Z†).singularValue n : ℝ) ^ (2 * p) ≤ σ₀ ^ p + σ₁ ^ p := by
    simp_rw [ContinuousLinearMap.singularValue_adjoint]
    have hle := sum_singularValue_synthesis_rpow_le hp0 hp1.le
      (fun j ↦ (Real.sqrt (σ j) : ℂ) • u j)
    rw [Fin.sum_univ_two] at hle
    have hn0 : ‖(Real.sqrt (σ 0) : ℂ) • u 0‖ ^ 2 = σ₀ := by
      simp [σ, u, norm_smul, abs_of_nonneg (Real.sqrt_nonneg _), hu₀, Real.sq_sqrt hσ₀.le]
    have hn1 : ‖(Real.sqrt (σ 1) : ℂ) • u 1‖ ^ 2 = σ₁ := by
      simp [σ, u, norm_smul, abs_of_nonneg (Real.sqrt_nonneg _), hu₁, Real.sq_sqrt hσ₁.le]
    rwa [hn0, hn1] at hle
  -- Lift `hhold` to reals:
  set S := (σ₀ • mkRankOne hp0 v₀ u₀) + (σ₁ • mkRankOne hp0 v₁ u₁)
  have hsummW : Summable fun n : ℕ ↦ (W.singularValue n : ℝ) ^ (2 * p) :=
    summable_of_ne_finset_zero (s := Finset.range 2) fun n hn ↦ by
      rw [W.singularValue_eq_zero_of_rank_domain_le
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
            exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hn)),
        NNReal.coe_zero, Real.zero_rpow h2p.ne']
  have hsummZ : Summable fun n : ℕ ↦ ((Z†).singularValue n : ℝ) ^ (2 * p) :=
    summable_of_ne_finset_zero (s := Finset.range 2) fun n hn ↦ by
      rw [ContinuousLinearMap.singularValue_adjoint, Z.singularValue_eq_zero_of_rank_domain_le
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
            exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hn)),
        NNReal.coe_zero, Real.zero_rpow h2p.ne']
  have hW_enn : ∑' n : ℕ, (W.singularValue n : ℝ≥0∞) ^ (2 * p) =
      ENNReal.ofReal (∑' n : ℕ, (W.singularValue n : ℝ) ^ (2 * p)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) _) hsummW]
    exact tsum_congr fun n ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) h2p.le, ENNReal.ofReal_coe_nnreal]
  have hZ_enn : ∑' n : ℕ, ((Z†).singularValue n : ℝ≥0∞) ^ (2 * p) =
      ENNReal.ofReal (∑' n : ℕ, ((Z†).singularValue n : ℝ) ^ (2 * p)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) _) hsummZ]
    exact tsum_congr fun n ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) h2p.le, ENNReal.ofReal_coe_nnreal]
  have hW_pow : ENNReal.ofReal (∑' n : ℕ, (W.singularValue n : ℝ) ^ (2 * p)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ((∑' n : ℕ, (W.singularValue n : ℝ) ^ (2 * p)) ^ (1 / 2 : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg
      (tsum_nonneg fun n ↦ Real.rpow_nonneg (NNReal.coe_nonneg (W.singularValue n)) _)
      (by norm_num)
  have hZ_pow : ENNReal.ofReal (∑' n : ℕ, ((Z†).singularValue n : ℝ) ^ (2 * p)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ((∑' n : ℕ, ((Z†).singularValue n : ℝ) ^ (2 * p)) ^ (1 / 2 : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg
      (tsum_nonneg fun n ↦ Real.rpow_nonneg (NNReal.coe_nonneg ((Z†).singularValue n)) _)
      (by norm_num)
  have hpow := ENNReal.rpow_le_rpow hhold hp0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show 1 / (2 * p) * p = (1 / 2 : ℝ) by field_simp [hp0.ne'],
    ← hfac, ← ofReal_schattenQuasiNorm_rpow hp0 S, hW_enn, hZ_enn, hW_pow, hZ_pow,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg
      (tsum_nonneg fun _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) _) _)] at hpow
  have hreal_hold : schattenQuasiNorm S ^ p ≤
      (∑' n : ℕ, (W.singularValue n : ℝ) ^ (2 * p)) ^ (1 / 2 : ℝ) *
        (∑' n : ℕ, ((Z†).singularValue n : ℝ) ^ (2 * p)) ^ (1 / 2 : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
      (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) _) _)
      (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) _) _))).mp hpow
  set C := σ₀ ^ p + σ₁ ^ p
  have hC_pos : 0 < C := add_pos (Real.rpow_pos_of_pos hσ₀ p) (Real.rpow_pos_of_pos hσ₁ p)
  have hW_half_lt : (∑' n : ℕ, (W.singularValue n : ℝ) ^ (2 * p)) ^ (1 / 2 : ℝ) <
      C ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) _)
      hW_lt_real (by norm_num)
  have hZ_half_le : (∑' n : ℕ, ((Z†).singularValue n : ℝ) ^ (2 * p)) ^ (1 / 2 : ℝ) ≤
      C ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) _)
      hZ_le_real (by norm_num)
  have hprod_lt :
      (∑' n : ℕ, (W.singularValue n : ℝ) ^ (2 * p)) ^ (1 / 2 : ℝ) *
        (∑' n : ℕ, ((Z†).singularValue n : ℝ) ^ (2 * p)) ^ (1 / 2 : ℝ) < C := by
    rcases eq_or_lt_of_le
      (Real.rpow_nonneg (tsum_nonneg fun n ↦ Real.rpow_nonneg
        (NNReal.coe_nonneg ((Z†).singularValue n)) (2 * p)) (1 / 2 : ℝ)) with hZ0 | hZ_pos
    · rw [← hZ0, mul_zero]; exact hC_pos
    · calc (∑' n : ℕ, (W.singularValue n : ℝ) ^ (2 * p)) ^ (1 / 2 : ℝ) *
              (∑' n : ℕ, ((Z†).singularValue n : ℝ) ^ (2 * p)) ^ (1 / 2 : ℝ)
          < C ^ (1 / 2 : ℝ) *
              (∑' n : ℕ, ((Z†).singularValue n : ℝ) ^ (2 * p)) ^ (1 / 2 : ℝ) :=
            mul_lt_mul_of_pos_right hW_half_lt hZ_pos
        _ ≤ C ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hZ_half_le (Real.rpow_nonneg hC_pos.le _)
        _ = C := by rw [← Real.rpow_add hC_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
            Real.rpow_one]
  exact hreal_hold.trans_lt hprod_lt

/-- Singular values of an operator given by an orthonormal Schmidt `HasSum` equal the decreasing
rearrangement of its nonnegative singular weights. -/
private lemma singularValue_eq_decreasingRearrangement_of_orthonormal_hasSum
    {ι : Type*} {T : H →L[ℂ] H} {e f : ι → H} {σ : ι → ℝ}
    (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f) (hσ : ∀ i, 0 ≤ σ i)
    (hnull : Tendsto σ cofinite (𝓝 0))
    (hsum : HasSum (fun i ↦ (σ i : ℂ) • rankOne ℂ (f i) (e i)) T) (n : ℕ) :
    (T.singularValue n : ℝ) = TauCeti.decreasingRearrangement σ n := by
  classical
  have he_inj : Function.Injective e := he.linearIndependent.injective
  have hs_ortho : Orthonormal ℂ ((↑) : Set.range e → H) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    by_cases hij : i = j
    · subst hij; simp [he.1 i]
    · have hne : (⟨e i, i, rfl⟩ : Set.range e) ≠ ⟨e j, j, rfl⟩ :=
        fun h ↦ hij (he_inj (Subtype.ext_iff.mp h))
      simp [hne, he.2 hij]
  obtain ⟨w, b, hsub, hb_coe⟩ := hs_ortho.exists_hilbertBasis_extension
  have hTe (i : ι) : T (e i) = (σ i : ℂ) • f i := by
    have happ := (ContinuousLinearMap.apply ℂ H (e i)).hasSum hsum
    have hsingle : HasSum (fun j : ι ↦ ((σ j : ℂ) • rankOne ℂ (f j) (e j)) (e i))
        ((σ i : ℂ) • f i) := by
      have h0 : ∀ j : ι, j ≠ i → ((σ j : ℂ) • rankOne ℂ (f j) (e j)) (e i) = 0 := fun j hj ↦ by
        rw [smul_apply, rankOne_apply, he.2 hj, zero_smul, smul_zero]
      refine (hasSum_ite_eq i ((σ i : ℂ) • f i)).congr_fun fun j ↦ ?_
      by_cases hji : j = i
      · subst hji; simp [smul_apply, rankOne_apply, he.1 j]
      · simp only [hji, ↓reduceIte]; exact h0 j hji
    exact happ.unique hsingle
  have hTb_zero (x : w) (hx : (x : H) ∉ Set.range e) : T (b x) = 0 := by
    rw [hb_coe]
    have happ := (ContinuousLinearMap.apply ℂ H (x : H)).hasSum hsum
    have hzero : (fun j : ι ↦ (ContinuousLinearMap.apply ℂ H (x : H))
        ((σ j : ℂ) • rankOne ℂ (f j) (e j))) = fun _ ↦ 0 := funext fun j ↦ by
      have hne : (⟨e j, hsub ⟨j, rfl⟩⟩ : w) ≠ x :=
        fun h ↦ hx (by rw [← Subtype.ext_iff.mp h]; exact ⟨j, rfl⟩)
      have horth : ⟪e j, (x : H)⟫_ℂ = 0 := by simpa [hb_coe] using b.orthonormal.2 hne
      simp only [ContinuousLinearMap.apply_apply, smul_apply, rankOne_apply, horth, zero_smul,
        smul_zero]
    rw [hzero] at happ
    exact happ.unique hasSum_zero
  have hpair : Pairwise fun x y : w ↦ ⟪T (b x), T (b y)⟫_ℂ = 0 := by
    intro x y hxy
    by_cases hx : (x : H) ∈ Set.range e
    · by_cases hy : (y : H) ∈ Set.range e
      · obtain ⟨i, hi⟩ := hx
        obtain ⟨j, hj⟩ := hy
        have hij : i ≠ j := fun h ↦ hxy (Subtype.ext (by rw [← hi, ← hj, h]))
        rw [hb_coe, ← hi, ← hj, hTe i, hTe j, inner_smul_left, inner_smul_right, hf.2 hij]
        simp
      · rw [hTb_zero y hy, inner_zero_right]
    · rw [hTb_zero x hx, inner_zero_left]
  rw [b.singularValue_eq_decreasingRearrangement hpair n]
  let S : Set w := {x : w | (x : H) ∈ Set.range e}
  have hbdd_w : BddAbove (Set.range fun x : w ↦ ‖T (b x)‖) :=
    ⟨‖T‖, by rintro _ ⟨x, rfl⟩; simpa [b.orthonormal.1 x] using T.le_opNorm (b x)⟩
  have hS_pos : ∀ x : w, 0 < ‖T (b x)‖ → x ∈ S := fun x hx ↦ by
    by_contra hnot; rw [hTb_zero x hnot, norm_zero] at hx; exact lt_irrefl 0 hx
  have x_eq_spec {i : ι} :
      e ((⟨⟨e i, hsub ⟨i, rfl⟩⟩, ⟨i, rfl⟩⟩ : S).2.choose) = e i :=
    (⟨⟨e i, hsub ⟨i, rfl⟩⟩, ⟨i, rfl⟩⟩ : S).2.choose_spec
  let eqv : ι ≃ S :=
    { toFun := fun i ↦ ⟨⟨e i, hsub ⟨i, rfl⟩⟩, ⟨i, rfl⟩⟩
      invFun := fun x ↦ x.2.choose
      left_inv := fun i ↦ he_inj x_eq_spec
      right_inv := fun x ↦ Subtype.ext (Subtype.ext x.2.choose_spec) }
  have hval (i : ι) : ‖T (b (eqv i).1)‖ = σ i := by
    have hbi : b (eqv i).1 = e i := by rw [hb_coe]; rfl
    rw [hbi, hTe i, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hσ i),
      hf.1 i, mul_one]
  have hbdd_σ : BddAbove (Set.range σ) := hnull.bddAbove_range_of_cofinite
  have key (a : ℝ) (ha : 0 ≤ a) :
      a < TauCeti.decreasingRearrangement (fun x : w ↦ ‖T (b x)‖) n ↔
        a < TauCeti.decreasingRearrangement σ n := by
    rw [TauCeti.lt_decreasingRearrangement_iff hbdd_w ha,
      TauCeti.lt_decreasingRearrangement_iff hbdd_σ ha]
    constructor
    · rintro ⟨t, ht, hta⟩
      let φ : t → ι := fun x ↦ eqv.symm ⟨x.1, hS_pos x.1 (ha.trans_lt (hta x.1 x.2))⟩
      have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
        have h1 : (⟨x.1, hS_pos x.1 (ha.trans_lt (hta x.1 x.2))⟩ : S) =
            ⟨y.1, hS_pos y.1 (ha.trans_lt (hta y.1 y.2))⟩ := eqv.symm.injective hxy
        exact Subtype.ext (congrArg (Subtype.val : S → w) h1)
      refine ⟨t.attach.map ⟨φ, hφ_inj⟩, by rw [Finset.card_map, Finset.card_attach, ht],
        fun i hi ↦ ?_⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hi
      simp only [Function.Embedding.coeFn_mk, φ]
      have heq_x : (eqv (eqv.symm ⟨x.1, hS_pos x.1 (ha.trans_lt (hta x.1 x.2))⟩)).1 = x.1 :=
        congrArg Subtype.val
          (eqv.apply_symm_apply ⟨x.1, hS_pos x.1 (ha.trans_lt (hta x.1 x.2))⟩)
      rw [← hval _, heq_x]
      exact hta x.1 x.2
    · rintro ⟨t, ht, hta⟩
      let ψ : ι → w := fun i ↦ (eqv i).1
      have hψ_inj : Function.Injective ψ := fun i j hij ↦ eqv.injective (Subtype.ext hij)
      refine ⟨t.map ⟨ψ, hψ_inj⟩, by rw [Finset.card_map, ht], fun x hx ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      simp only [Function.Embedding.coeFn_mk, ψ]
      rw [hval i]
      exact hta i hi
  have h0 : 0 ≤ TauCeti.decreasingRearrangement (fun x : w ↦ ‖T (b x)‖) n :=
    TauCeti.decreasingRearrangement_nonneg n
  have h1 : 0 ≤ TauCeti.decreasingRearrangement σ n :=
    TauCeti.decreasingRearrangement_nonneg n
  rcases lt_trichotomy (TauCeti.decreasingRearrangement (fun x : w ↦ ‖T (b x)‖) n)
    (TauCeti.decreasingRearrangement σ n) with h | h | h
  · exact absurd ((key _ h0).mpr h) (lt_irrefl _)
  · exact h
  · exact absurd ((key _ h1).mp h) (lt_irrefl _)

/-- **Equality case of the Schatten $p$-quasi-triangle inequality** ($0 < p < 1$):
$\|A + B\|_p^p = \|A\|_p^p + \|B\|_p^p \iff A \perp_s B$. -/
theorem schattenQuasiNorm_add_rpow_eq_iff_supportOrthogonal
    (hp0 : 0 < p) (hp1 : p < 1) (A B : SchattenClass p H) :
    schattenQuasiNorm (A + B) ^ p = schattenQuasiNorm A ^ p + schattenQuasiNorm B ^ p ↔
      SupportOrthogonal A B := by
  classical
  constructor
  · intro heq
    suffices key : ∀ X Y : SchattenClass p H,
        schattenQuasiNorm (X + Y) ^ p = schattenQuasiNorm X ^ p + schattenQuasiNorm Y ^ p →
        X.op† ∘L Y.op = 0 by
      refine ⟨key A B heq, ?_⟩
      have hadj_eq : schattenQuasiNorm (A.adjoint + B.adjoint) ^ p =
          schattenQuasiNorm A.adjoint ^ p + schattenQuasiNorm B.adjoint ^ p := by
        rwa [← SchattenClass.adjoint_add, schattenQuasiNorm_adjoint,
          schattenQuasiNorm_adjoint, schattenQuasiNorm_adjoint]
      simpa only [SchattenClass.op_adjoint, ContinuousLinearMap.adjoint_adjoint] using
        key A.adjoint B.adjoint hadj_eq
    intro X Y hXY
    by_contra hne
    obtain ⟨ιX, eX, fX, σX, _, heX, hfX, hσX_pos, hσX_null, hsumX, hsvX⟩ :=
      X.isCompactOperator.exists_orthonormal_hasSum_rankOne
    obtain ⟨ιY, eY, fY, σY, _, heY, hfY, hσY_pos, hσY_null, hsumY, hsvY⟩ :=
      Y.isCompactOperator.exists_orthonormal_hasSum_rankOne
    have hex_pair : ∃ (i₀ : ιX) (j₀ : ιY), ⟪fX i₀, fY j₀⟫_ℂ ≠ 0 := by
      by_contra! hall
      apply hne
      ext x
      apply ext_inner_left ℂ fun z ↦ ?_
      rw [zero_apply, inner_zero_right, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right]
      have hXz : HasSum (fun i : ιX ↦ σX i • ⟪eX i, z⟫_ℂ • fX i) (X.op z) := by
        simpa [rankOne_apply] using (ContinuousLinearMap.apply ℂ H z).hasSum hsumX
      have hYx : HasSum (fun j : ιY ↦ σY j • ⟪eY j, x⟫_ℂ • fY j) (Y.op x) := by
        simpa [rankOne_apply] using (ContinuousLinearMap.apply ℂ H x).hasSum hsumY
      have hinner_z (i : ιX) : ⟪fX i, Y.op x⟫_ℂ = 0 := by
        have hi := (innerSL ℂ (fX i)).hasSum hYx
        have hzero : (fun j : ιY ↦ (innerSL ℂ (fX i)) (σY j • ⟪eY j, x⟫_ℂ • fY j)) = 0 :=
          funext fun j ↦ by simp [hall i j]
        rw [hzero] at hi
        exact hi.unique hasSum_zero
      have hfinal : ⟪Y.op x, X.op z⟫_ℂ = 0 := by
        have hi := (innerSL ℂ (Y.op x)).hasSum hXz
        have hzero : (fun i : ιX ↦ (innerSL ℂ (Y.op x)) (σX i • ⟪eX i, z⟫_ℂ • fX i)) = 0 :=
          funext fun i ↦ by
            change ⟪Y.op x, σX i • ⟪eX i, z⟫_ℂ • fX i⟫_ℂ = 0
            simp only [← Complex.coe_smul, inner_smul_right,
              inner_eq_zero_symm.mp (hinner_z i), mul_zero]
        rw [hzero] at hi
        exact hi.unique hasSum_zero
      rw [← inner_conj_symm, hfinal, map_zero]
    obtain ⟨i₀, j₀, hinner_ne⟩ := hex_pair
    let X₀ : SchattenClass p H := (σX i₀ : ℝ) • mkRankOne hp0 (fX i₀) (eX i₀)
    let Y₀ : SchattenClass p H := (σY j₀ : ℝ) • mkRankOne hp0 (fY j₀) (eY j₀)
    let X' : SchattenClass p H := X - X₀
    let Y' : SchattenClass p H := Y - Y₀
    have hsplit_norm {κ : Type _} (S : SchattenClass p H) (eS fS : κ → H) (σS : κ → ℝ)
        (heS : Orthonormal ℂ eS) (hfS : Orthonormal ℂ fS)
        (hσS_pos : ∀ k, 0 < σS k) (hσS_null : Tendsto σS cofinite (𝓝 0))
        (hsumS : HasSum (fun k : κ ↦ (σS k : ℂ) • rankOne ℂ (fS k) (eS k)) S.op)
        (hsvS : ∀ n, (S.op.singularValue n : ℝ) = TauCeti.decreasingRearrangement σS n)
        (k₀ : κ) :
        let S₀ : SchattenClass p H := (σS k₀ : ℝ) • mkRankOne hp0 (fS k₀) (eS k₀)
        schattenQuasiNorm S ^ p = σS k₀ ^ p + schattenQuasiNorm (S - S₀) ^ p := by
      intro S₀
      let JS := {k : κ // k ∉ ({k₀} : Set κ)}
      have hinjJS : Function.Injective (Subtype.val : JS → κ) := Subtype.val_injective
      let eqv : ({k₀} : Set κ) ⊕ JS ≃ κ := Equiv.sumCompl (· ∈ ({k₀} : Set κ))
      let eSingle : ({k₀} : Set κ) ≃ Unit :=
        ⟨fun _ ↦ (), fun _ ↦ ⟨k₀, rfl⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (show x = k₀ from hx).symm,
          fun () ↦ rfl⟩
      have hsumS' : HasSum (fun k : JS ↦ (σS k.1 : ℂ) • rankOne ℂ (fS k.1) (eS k.1))
          (S - S₀).op := by
        have h1 := eqv.hasSum_iff.mpr hsumS
        rw [HasSum, SummationFilter.unconditional_filter] at h1 ⊢
        let emb : Finset JS → Finset (({k₀} : Set κ) ⊕ JS) := fun t ↦ Finset.univ.disjSum t
        have hemb : Tendsto emb atTop atTop := tendsto_atTop_atTop.mpr fun W ↦
          ⟨W.preimage Sum.inr Sum.inr_injective.injOn, fun t ht x hx ↦ by
            cases x with
            | inl a => exact Finset.mem_disjSum.mpr (Or.inl ⟨a, Finset.mem_univ a, rfl⟩)
            | inr b =>
                exact Finset.mem_disjSum.mpr (Or.inr ⟨b, ht (Finset.mem_preimage.mpr hx), rfl⟩)⟩
        have hcomp := (h1.comp hemb).sub_const S₀.op
        change Tendsto _ _ (𝓝 (S - S₀).op) at hcomp
        refine hcomp.congr fun t ↦ ?_
        simp only [Function.comp_def, emb, Finset.sum_disjSum]
        have hleft : (∑ a : ({k₀} : Set κ),
            (σS (eqv (Sum.inl a)) : ℂ) •
              rankOne ℂ (fS (eqv (Sum.inl a))) (eS (eqv (Sum.inl a)))) = S₀.op := by
          rw [Fintype.sum_equiv eSingle _
            (fun _ : Unit ↦ (σS k₀ : ℂ) • rankOne ℂ (fS k₀) (eS k₀))
            fun a ↦ by obtain ⟨x, hx⟩ := a; obtain rfl : x = k₀ := hx; rfl]
          simp [S₀]
        rw [hleft, add_sub_cancel_left]; rfl
      have hsvS' (n : ℕ) :
          ((S - S₀).op.singularValue n : ℝ) =
            TauCeti.decreasingRearrangement (fun k : JS ↦ σS k.1) n :=
        singularValue_eq_decreasingRearrangement_of_orthonormal_hasSum
          (heS.comp _ hinjJS) (hfS.comp _ hinjJS)
          (fun k : JS ↦ (hσS_pos k.1).le) (hσS_null.comp hinjJS.tendsto_cofinite)
          hsumS' n
      have htsumS : ENNReal.ofReal (schattenQuasiNorm S ^ p) =
          ∑' k : κ, ENNReal.ofReal (σS k ^ p) := by
        rw [ofReal_schattenQuasiNorm_rpow hp0 S,
          show (∑' n : ℕ, (S.op.singularValue n : ℝ≥0∞) ^ p) =
            ∑' n : ℕ, ENNReal.ofReal (TauCeti.decreasingRearrangement σS n) ^ p from
            tsum_congr fun n ↦ by rw [← hsvS n, ENNReal.ofReal_coe_nnreal],
          TauCeti.tsum_ofReal_decreasingRearrangement_rpow (fun k ↦ (hσS_pos k).le) hσS_null hp0]
        exact tsum_congr fun k ↦ ENNReal.ofReal_rpow_of_nonneg (hσS_pos k).le hp0.le
      have htsumS' : ENNReal.ofReal (schattenQuasiNorm (S - S₀) ^ p) =
          ∑' k : JS, ENNReal.ofReal (σS k.1 ^ p) := by
        rw [ofReal_schattenQuasiNorm_rpow hp0 (S - S₀),
          show (∑' n : ℕ, ((S - S₀).op.singularValue n : ℝ≥0∞) ^ p) =
            ∑' n : ℕ, ENNReal.ofReal (TauCeti.decreasingRearrangement (fun k : JS ↦ σS k.1) n) ^ p
            from tsum_congr fun n ↦ by rw [← hsvS' n, ENNReal.ofReal_coe_nnreal],
          TauCeti.tsum_ofReal_decreasingRearrangement_rpow (fun k : JS ↦ (hσS_pos k.1).le)
            (hσS_null.comp hinjJS.tendsto_cofinite) hp0]
        exact tsum_congr fun k : JS ↦ ENNReal.ofReal_rpow_of_nonneg (hσS_pos k.1).le hp0.le
      have hsplit_enn : ENNReal.ofReal (schattenQuasiNorm S ^ p) =
          ENNReal.ofReal (σS k₀ ^ p + schattenQuasiNorm (S - S₀) ^ p) := by
        rw [ENNReal.ofReal_add (Real.rpow_nonneg (hσS_pos k₀).le p)
          (Real.rpow_nonneg (schattenQuasiNorm_nonneg _) p), htsumS, htsumS']
        have ha : HasSum (fun a : ({k₀} : Set κ) ↦ ENNReal.ofReal (σS a.1 ^ p))
            (ENNReal.ofReal (σS k₀ ^ p)) := by
          have hsum_a : ∑ a : ({k₀} : Set κ), ENNReal.ofReal (σS a.1 ^ p) =
              ENNReal.ofReal (σS k₀ ^ p) := by
            rw [Fintype.sum_equiv eSingle _ (fun _ : Unit ↦ ENNReal.ofReal (σS k₀ ^ p))
              fun a ↦ by obtain ⟨x, hx⟩ := a; obtain rfl : x = k₀ := hx; rfl]
            simp
          exact hsum_a ▸ hasSum_fintype _
        have hb : HasSum (fun k : JS ↦ ENNReal.ofReal (σS k.1 ^ p))
            (∑' k : JS, ENNReal.ofReal (σS k.1 ^ p)) := CompleteLattice.summable.hasSum
        have hab := (eqv.hasSum_iff (f := fun k : κ ↦ ENNReal.ofReal (σS k ^ p))).mp
          ((hasSum_sum_elim ha hb).congr_fun fun x ↦ by cases x <;> rfl)
        exact hab.tsum_eq
      exact (ENNReal.ofReal_eq_ofReal_iff
        (Real.rpow_nonneg (schattenQuasiNorm_nonneg _) p)
        (add_nonneg (Real.rpow_nonneg (hσS_pos k₀).le p)
          (Real.rpow_nonneg (schattenQuasiNorm_nonneg _) p))).mp hsplit_enn
    have hX_eq := hsplit_norm X eX fX σX heX hfX hσX_pos hσX_null hsumX hsvX i₀
    have hY_eq := hsplit_norm Y eY fY σY heY hfY hσY_pos hσY_null hsumY hsvY j₀
    have hstrict := schattenQuasiNorm_add_rankOne_rpow_lt hp0 hp1 (σX i₀) (σY j₀)
      (hσX_pos i₀) (hσY_pos j₀) (eX i₀) (eY j₀) (fX i₀) (fY j₀)
      (heX.1 i₀) (heY.1 j₀) (hfX.1 i₀) (hfY.1 j₀) hinner_ne
    have hdecomp : X + Y = (X₀ + Y₀) + (X' + Y') := by
      simp only [X', Y']
      abel
    have hsub1 := schattenQuasiNorm_add_rpow_le hp0 hp1.le (X₀ + Y₀) (X' + Y')
    have hsub2 := schattenQuasiNorm_add_rpow_le hp0 hp1.le X' Y'
    rw [hdecomp] at hXY
    linarith
  · -- Converse: `SupportOrthogonal A B → ‖A + B‖_p^p = ‖A‖_p^p + ‖B‖_p^p`
    intro horth
    obtain ⟨ιA, eA, fA, σA, _, heA, hfA, hσA_pos, hσA_null, hsumA, hsvA⟩ :=
      A.isCompactOperator.exists_orthonormal_hasSum_rankOne
    obtain ⟨ιB, eB, fB, σB, _, heB, hfB, hσB_pos, hσB_null, hsumB, hsvB⟩ :=
      B.isCompactOperator.exists_orthonormal_hasSum_rankOne
    -- Show `⟪fA i, fB j⟫_ℂ = 0` and `⟪eA i, eB j⟫_ℂ = 0` from `A.op† ∘L B.op = 0` and
    -- `A.op ∘L B.op† = 0`:
    have hfA_im (i : ιA) : A.op (eA i) = (σA i : ℂ) • fA i := by
      have happ := (ContinuousLinearMap.apply ℂ H (eA i)).hasSum hsumA
      have hsingle : HasSum (fun i' : ιA ↦ ((σA i' : ℂ) • rankOne ℂ (fA i') (eA i')) (eA i))
          ((σA i : ℂ) • fA i) := by
        refine (hasSum_ite_eq i ((σA i : ℂ) • fA i)).congr_fun fun i' ↦ ?_
        by_cases h : i' = i
        · subst h; simp [smul_apply, rankOne_apply, heA.1 i']
        · have horth_e : ⟪eA i', eA i⟫_ℂ = 0 := heA.2 h
          simp [h, smul_apply, rankOne_apply, horth_e]
      exact happ.unique hsingle
    have hfB_im (j : ιB) : B.op (eB j) = (σB j : ℂ) • fB j := by
      have happ := (ContinuousLinearMap.apply ℂ H (eB j)).hasSum hsumB
      have hsingle : HasSum (fun j' : ιB ↦ ((σB j' : ℂ) • rankOne ℂ (fB j') (eB j')) (eB j))
          ((σB j : ℂ) • fB j) := by
        refine (hasSum_ite_eq j ((σB j : ℂ) • fB j)).congr_fun fun j' ↦ ?_
        by_cases h : j' = j
        · subst h; simp [smul_apply, rankOne_apply, heB.1 j']
        · have horth_e : ⟪eB j', eB j⟫_ℂ = 0 := heB.2 h
          simp [h, smul_apply, rankOne_apply, horth_e]
      exact happ.unique hsingle
    have heA_im (i : ιA) : (A.op†) (fA i) = (σA i : ℂ) • eA i := by
      have hadj : HasSum (fun i' : ιA ↦ (σA i' : ℂ) • rankOne ℂ (eA i') (fA i')) (A.op†) := by
        have h := ContinuousLinearMap.adjoint.continuous.tendsto A.op
        rw [HasSum] at hsumA ⊢
        refine (h.comp hsumA).congr fun s ↦ ?_
        simp only [Function.comp_def, map_sum, ContinuousLinearMap.adjoint.map_smulₛₗ]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        ext x; apply ext_inner_right ℂ fun y ↦ ?_
        simp [rankOne_apply]
      have happ := (ContinuousLinearMap.apply ℂ H (fA i)).hasSum hadj
      have hsingle : HasSum (fun i' : ιA ↦ ((σA i' : ℂ) • rankOne ℂ (eA i') (fA i')) (fA i))
          ((σA i : ℂ) • eA i) := by
        refine (hasSum_ite_eq i ((σA i : ℂ) • eA i)).congr_fun fun i' ↦ ?_
        by_cases h : i' = i
        · subst h; simp [smul_apply, rankOne_apply, hfA.1 i']
        · have horth_f : ⟪fA i', fA i⟫_ℂ = 0 := hfA.2 h
          simp [h, smul_apply, rankOne_apply, horth_f]
      exact happ.unique hsingle
    have heB_im (j : ιB) : (B.op†) (fB j) = (σB j : ℂ) • eB j := by
      have hadj : HasSum (fun j' : ιB ↦ (σB j' : ℂ) • rankOne ℂ (eB j') (fB j')) (B.op†) := by
        have h := ContinuousLinearMap.adjoint.continuous.tendsto B.op
        rw [HasSum] at hsumB ⊢
        refine (h.comp hsumB).congr fun s ↦ ?_
        simp only [Function.comp_def, map_sum, ContinuousLinearMap.adjoint.map_smulₛₗ]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        ext x; apply ext_inner_right ℂ fun y ↦ ?_
        simp [rankOne_apply]
      have happ := (ContinuousLinearMap.apply ℂ H (fB j)).hasSum hadj
      have hsingle : HasSum (fun j' : ιB ↦ ((σB j' : ℂ) • rankOne ℂ (eB j') (fB j')) (fB j))
          ((σB j : ℂ) • eB j) := by
        refine (hasSum_ite_eq j ((σB j : ℂ) • eB j)).congr_fun fun j' ↦ ?_
        by_cases h : j' = j
        · subst h; simp [smul_apply, rankOne_apply, hfB.1 j']
        · have horth_f : ⟪fB j', fB j⟫_ℂ = 0 := hfB.2 h
          simp [h, smul_apply, rankOne_apply, horth_f]
      exact happ.unique hsingle
    have hf_orth (i : ιA) (j : ιB) : ⟪fA i, fB j⟫_ℂ = 0 := by
      have h0 : ⟪A.op (eA i), B.op (eB j)⟫_ℂ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
          horth.1, zero_apply, inner_zero_right]
      rw [hfA_im i, hfB_im j, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
        (Complex.ofReal_ne_zero.mpr (hσA_pos i).ne'))).resolve_left
        (Complex.ofReal_ne_zero.mpr (hσB_pos j).ne')
    have he_orth (i : ιA) (j : ιB) : ⟪eA i, eB j⟫_ℂ = 0 := by
      have h0 : ⟪(A.op†) (fA i), (B.op†) (fB j)⟫_ℂ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_adjoint,
          ← ContinuousLinearMap.comp_apply, horth.2, zero_apply, inner_zero_right]
      rw [heA_im i, heB_im j, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
        (Complex.ofReal_ne_zero.mpr (hσA_pos i).ne'))).resolve_left
        (Complex.ofReal_ne_zero.mpr (hσB_pos j).ne')
    let ι := ιA ⊕ ιB
    let e : ι → H := Sum.elim eA eB
    let f : ι → H := Sum.elim fA fB
    let σ : ι → ℝ := Sum.elim σA σB
    have he : Orthonormal ℂ e := by
      rw [orthonormal_iff_ite]
      rintro (i₁ | j₁) (i₂ | j₂)
      · by_cases h12 : i₁ = i₂
        · subst h12; simp [e, heA.1 i₁]
        · have h12' : (Sum.inl i₁ : ι) ≠ Sum.inl i₂ := Sum.inl_injective.ne h12
          simp [e, h12', heA.2 h12]
      · simp [e, he_orth i₁ j₂]
      · simp [e, inner_eq_zero_symm.mp (he_orth i₂ j₁)]
      · by_cases h12 : j₁ = j₂
        · subst h12; simp [e, heB.1 j₁]
        · have h12' : (Sum.inr j₁ : ι) ≠ Sum.inr j₂ := Sum.inr_injective.ne h12
          simp [e, h12', heB.2 h12]
    have hf : Orthonormal ℂ f := by
      rw [orthonormal_iff_ite]
      rintro (i₁ | j₁) (i₂ | j₂)
      · by_cases h12 : i₁ = i₂
        · subst h12; simp [f, hfA.1 i₁]
        · have h12' : (Sum.inl i₁ : ι) ≠ Sum.inl i₂ := Sum.inl_injective.ne h12
          simp [f, h12', hfA.2 h12]
      · simp [f, hf_orth i₁ j₂]
      · simp [f, inner_eq_zero_symm.mp (hf_orth i₂ j₁)]
      · by_cases h12 : j₁ = j₂
        · subst h12; simp [f, hfB.1 j₁]
        · have h12' : (Sum.inr j₁ : ι) ≠ Sum.inr j₂ := Sum.inr_injective.ne h12
          simp [f, h12', hfB.2 h12]
    have hσ_nonneg (x : ι) : 0 ≤ σ x := by cases x <;> [exact (hσA_pos _).le; exact (hσB_pos _).le]
    have hσ_null : Tendsto σ cofinite (𝓝 0) := by
      intro U hU
      rw [mem_map, mem_cofinite]
      have hfinA : {i : ιA | σA i ∉ U}.Finite := hσA_null hU
      have hfinB : {j : ιB | σB j ∉ U}.Finite := hσB_null hU
      refine ((hfinA.image Sum.inl).union (hfinB.image Sum.inr)).subset ?_
      rintro (i | j) hx
      · exact Or.inl ⟨i, hx, rfl⟩
      · exact Or.inr ⟨j, hx, rfl⟩
    have hsumAB : HasSum (fun x : ι ↦ (σ x : ℂ) • rankOne ℂ (f x) (e x)) (A + B).op := by
      rw [SchattenClass.op_add]
      exact (hasSum_sum_elim hsumA hsumB).congr_fun fun x ↦ by cases x <;> rfl
    have hsvAB (n : ℕ) :
        ((A + B).op.singularValue n : ℝ) = TauCeti.decreasingRearrangement σ n :=
      singularValue_eq_decreasingRearrangement_of_orthonormal_hasSum
        he hf hσ_nonneg hσ_null hsumAB n
    have htsumA : ∑' i : ιA, ENNReal.ofReal (σA i ^ p) =
        ENNReal.ofReal (schattenQuasiNorm A ^ p) := by
      rw [ofReal_schattenQuasiNorm_rpow hp0 A,
        show (∑' n : ℕ, (A.op.singularValue n : ℝ≥0∞) ^ p) =
          ∑' n : ℕ, ENNReal.ofReal (TauCeti.decreasingRearrangement σA n) ^ p from
          tsum_congr fun n ↦ by rw [← hsvA n, ENNReal.ofReal_coe_nnreal],
        TauCeti.tsum_ofReal_decreasingRearrangement_rpow (fun i ↦ (hσA_pos i).le) hσA_null hp0]
      exact tsum_congr fun i ↦ (ENNReal.ofReal_rpow_of_nonneg (hσA_pos i).le hp0.le).symm
    have htsumB : ∑' j : ιB, ENNReal.ofReal (σB j ^ p) =
        ENNReal.ofReal (schattenQuasiNorm B ^ p) := by
      rw [ofReal_schattenQuasiNorm_rpow hp0 B,
        show (∑' n : ℕ, (B.op.singularValue n : ℝ≥0∞) ^ p) =
          ∑' n : ℕ, ENNReal.ofReal (TauCeti.decreasingRearrangement σB n) ^ p from
          tsum_congr fun n ↦ by rw [← hsvB n, ENNReal.ofReal_coe_nnreal],
        TauCeti.tsum_ofReal_decreasingRearrangement_rpow (fun j ↦ (hσB_pos j).le) hσB_null hp0]
      exact tsum_congr fun j ↦ (ENNReal.ofReal_rpow_of_nonneg (hσB_pos j).le hp0.le).symm
    have htsumAB : ENNReal.ofReal (schattenQuasiNorm (A + B) ^ p) =
        ∑' x : ι, ENNReal.ofReal (σ x ^ p) := by
      rw [ofReal_schattenQuasiNorm_rpow hp0 (A + B),
        show (∑' n : ℕ, ((A + B).op.singularValue n : ℝ≥0∞) ^ p) =
          ∑' n : ℕ, ENNReal.ofReal (TauCeti.decreasingRearrangement σ n) ^ p from
          tsum_congr fun n ↦ by rw [← hsvAB n, ENNReal.ofReal_coe_nnreal],
        TauCeti.tsum_ofReal_decreasingRearrangement_rpow hσ_nonneg hσ_null hp0]
      exact tsum_congr fun x ↦ ENNReal.ofReal_rpow_of_nonneg (hσ_nonneg x) hp0.le
    have heq_enn : ENNReal.ofReal (schattenQuasiNorm (A + B) ^ p) =
        ENNReal.ofReal (schattenQuasiNorm A ^ p + schattenQuasiNorm B ^ p) := by
      rw [htsumAB, ENNReal.ofReal_add (Real.rpow_nonneg (schattenQuasiNorm_nonneg A) p)
        (Real.rpow_nonneg (schattenQuasiNorm_nonneg B) p)]
      have ha : HasSum (fun i : ιA ↦ ENNReal.ofReal (σA i ^ p))
          (ENNReal.ofReal (schattenQuasiNorm A ^ p)) := htsumA ▸ CompleteLattice.summable.hasSum
      have hb : HasSum (fun j : ιB ↦ ENNReal.ofReal (σB j ^ p))
          (ENNReal.ofReal (schattenQuasiNorm B ^ p)) := htsumB ▸ CompleteLattice.summable.hasSum
      exact ((hasSum_sum_elim ha hb).congr_fun fun x ↦ by cases x <;> rfl).tsum_eq
    exact (ENNReal.ofReal_eq_ofReal_iff
      (Real.rpow_nonneg (schattenQuasiNorm_nonneg _) p)
      (add_nonneg (Real.rpow_nonneg (schattenQuasiNorm_nonneg _) p)
        (Real.rpow_nonneg (schattenQuasiNorm_nonneg _) p))).mp heq_enn

/-- Equality in the Schatten $p$-quasi-triangle inequality for $A - B$ ($0 < p < 1$) holds if and
only if $A \perp_s B$. -/
theorem schattenQuasiNorm_sub_rpow_eq_iff_supportOrthogonal
    (hp0 : 0 < p) (hp1 : p < 1) (A B : SchattenClass p H) :
    schattenQuasiNorm (A - B) ^ p = schattenQuasiNorm A ^ p + schattenQuasiNorm B ^ p ↔
      SupportOrthogonal A B := by
  simpa only [sub_eq_add_neg, schattenQuasiNorm_neg, supportOrthogonal_neg_right] using
    schattenQuasiNorm_add_rpow_eq_iff_supportOrthogonal hp0 hp1 A (-B)

end SupportOrthogonalProps

end Papers.arxiv_2610_13271
