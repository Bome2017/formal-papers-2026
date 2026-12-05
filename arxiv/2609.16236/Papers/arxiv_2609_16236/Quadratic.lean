module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amine Aouichaoui, Fuad Kittaneh,
   Yicen Ma, "A proof of the Fong--Tsui conjecture", arXiv:2609.16236,
   https://arxiv.org/abs/2609.16236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Papers.arxiv_2609_16236.Inequality

/-!
# Quadratic Operator Modulus Inequality on Complex Hilbert Spaces

Formalizes the quadratic operator modulus inequality for bounded linear operators on a complete
complex Hilbert space: if `A, B : E →L[ℂ] E` are self-adjoint, `K : E →L[ℂ] E` is nonnegative,
`0 < α < 2`, `K ≤ α • CFC.abs A`, and
`B ^ 2 + Complex.I • (A * B - B * A) + CFC.abs A * K + K * CFC.abs A ≤ K ^ 2`, then both `B = 0`
and `K = 0`.

## Main declarations

- `Papers.arxiv_2609_16236.quadratic_modulus_eq_zero`: vanishing `B = 0 ∧ K = 0` from the
  quadratic operator modulus inequality.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2609_16236

section OrderAndInnerHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma isSelfAdjoint_algebraMap_real (r : ℝ) :
    IsSelfAdjoint (algebraMap ℝ (E →L[ℂ] E) r) := by
  rw [Algebra.algebraMap_eq_smul_one, ← algebraMap_smul ℂ r (1 : E →L[ℂ] E), IsSelfAdjoint,
    star_smul, star_one, RCLike.star_def, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal]

omit [CompleteSpace E] in
private lemma re_inner_algebraMap_apply (r : ℝ) (x : E) :
    RCLike.re ⟪(algebraMap ℝ (E →L[ℂ] E) r) x, x⟫_ℂ = r * ‖x‖ ^ 2 := by
  rw [Algebra.algebraMap_eq_smul_one, ← algebraMap_smul ℂ r (1 : E →L[ℂ] E),
    smul_apply, one_apply_eq_self, inner_smul_left,
    RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq,
    mul_comm]

private lemma algebraMap_le_of_re_inner_ge {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) {r : ℝ}
    (h : ∀ x : E, r * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_ℂ) :
    algebraMap ℝ (E →L[ℂ] E) r ≤ T := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨hT.sub (isSelfAdjoint_algebraMap_real r), fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf, sub_apply, inner_sub_left,
    map_sub, re_inner_algebraMap_apply]
  linarith [h x]

private lemma le_algebraMap_of_re_inner_le {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) {r : ℝ}
    (h : ∀ x : E, RCLike.re ⟪T x, x⟫_ℂ ≤ r * ‖x‖ ^ 2) :
    T ≤ algebraMap ℝ (E →L[ℂ] E) r := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(isSelfAdjoint_algebraMap_real r).sub hT, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf, sub_apply, inner_sub_left,
    map_sub, re_inner_algebraMap_apply]
  linarith [h x]

private lemma norm_le_of_isSelfAdjoint_of_re_inner_bounds {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    {a : ℝ} (ha : 0 ≤ a) (hlow : ∀ x : E, -a * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_ℂ)
    (hhigh : ∀ x : E, RCLike.re ⟪T x, x⟫_ℂ ≤ a * ‖x‖ ^ 2) :
    ‖T‖ ≤ a := by
  have h1 : -(algebraMap ℝ (E →L[ℂ] E) a) ≤ T := by
    rw [← map_neg]
    exact algebraMap_le_of_re_inner_ge hT hlow
  have h2 : T ≤ algebraMap ℝ (E →L[ℂ] E) a := le_algebraMap_of_re_inner_le hT hhigh
  have hnorm_a : ‖algebraMap ℝ (E →L[ℂ] E) a‖ ≤ a := by
    rw [Algebra.algebraMap_eq_smul_one, norm_smul, Real.norm_of_nonneg ha]
    exact mul_le_of_le_one_right ha ContinuousLinearMap.norm_id_le
  have hmax : max ‖-(algebraMap ℝ (E →L[ℂ] E) a)‖ ‖algebraMap ℝ (E →L[ℂ] E) a‖ ≤ a := by
    rw [norm_neg, max_self]
    exact hnorm_a
  exact le_trans (hT.norm_le_max_of_le_of_le h1 h2) hmax

private lemma sq_le_norm_smul_of_nonneg {K : E →L[ℂ] E} (hK : 0 ≤ K) :
    K ^ 2 ≤ ‖K‖ • K := by
  let S : E →L[ℂ] E := CFC.sqrt K
  have hS_sa : IsSelfAdjoint S := (CFC.sqrt_nonneg K).isSelfAdjoint
  have hS_sq : S * S = K := CFC.sqrt_mul_sqrt_self K hK
  have hK_sa : IsSelfAdjoint K := hK.isSelfAdjoint
  have hconj := CStarAlgebra.star_left_conjugate_le_norm_smul S K hK_sa
  have hlhs : star S * K * S = K ^ 2 := by
    rw [hS_sa.star_eq, ← hS_sq, ← mul_assoc, sq]
    exact mul_assoc _ _ _
  have hrhs : ‖K‖ • (star S * S) = ‖K‖ • K := by
    rw [hS_sa.star_eq, hS_sq]
  rwa [hlhs, hrhs] at hconj

private lemma apply_eq_zero_of_nonneg_of_re_inner_eq_zero {K : E →L[ℂ] E} (hK : 0 ≤ K) {x : E}
    (hx : RCLike.re ⟪K x, x⟫_ℂ = 0) :
    K x = 0 := by
  let S : E →L[ℂ] E := CFC.sqrt K
  have hS_sa : IsSelfAdjoint S := (CFC.sqrt_nonneg K).isSelfAdjoint
  have hS_sq : S * S = K := CFC.sqrt_mul_sqrt_self K hK
  have hnorm_sq : ‖S x‖ ^ 2 = 0 := by
    have hinner : ⟪S x, S x⟫_ℂ = ⟪K x, x⟫_ℂ := by
      calc
        ⟪S x, S x⟫_ℂ = ⟪S (S x), x⟫_ℂ := (hS_sa.isSymmetric (S x) x).symm
        _ = ⟪(S * S) x, x⟫_ℂ := rfl
        _ = ⟪K x, x⟫_ℂ := by rw [hS_sq]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hinner, hx]
  have hSx_zero : S x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
  calc
    K x = (S * S) x := by rw [hS_sq]
    _ = S (S x) := rfl
    _ = 0 := by rw [hSx_zero, map_zero]

end OrderAndInnerHelpers

section SpectralSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A closed subspace `U` reduces an operator `T` if both `U` and `Uᗮ` are `T`-invariant. -/
private def Reduces (U : Submodule ℂ E) (T : E →L[ℂ] E) : Prop :=
  (∀ x ∈ U, T x ∈ U) ∧ (∀ x ∈ Uᗮ, T x ∈ Uᗮ)

private lemma reduces_of_commute_selfAdjoint {P T : E →L[ℂ] E} (hT_sa : IsSelfAdjoint T)
    (hcomm : Commute T P) :
    Reduces (LinearMap.range P.toLinearMap).topologicalClosure T := by
  let M : Submodule ℂ E := (LinearMap.range P.toLinearMap).topologicalClosure
  have hM_inv : ∀ x ∈ M, T x ∈ M := by
    have hle : LinearMap.range P.toLinearMap ≤ M.comap T.toLinearMap := by
      rintro _ ⟨y, rfl⟩
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
      have hTP : T (P y) = P (T y) := congrFun (congrArg DFunLike.coe hcomm.eq) y
      rw [hTP]
      exact Submodule.le_topologicalClosure _ ⟨T y, rfl⟩
    have hclosed : IsClosed (M.comap T.toLinearMap : Set E) :=
      (Submodule.isClosed_topologicalClosure _).preimage T.continuous
    exact fun x hx ↦ (LinearMap.range P.toLinearMap).topologicalClosure_minimal hle hclosed hx
  refine ⟨hM_inv, fun x hx y hy ↦ ?_⟩
  rw [Submodule.mem_orthogonal] at hx
  calc
    ⟪y, T x⟫_ℂ = ⟪T y, x⟫_ℂ := (hT_sa.isSymmetric y x).symm
    _ = 0 := hx (T y) (hM_inv y hy)

private lemma spectral_subspace_properties {A : E →L[ℂ] E} (hA_sa : IsSelfAdjoint A)
    (s a : ℝ) :
    let R : E →L[ℂ] E := s • A - algebraMap ℝ (E →L[ℂ] E) a
    let M : Submodule ℂ E := (LinearMap.range (CFC.abs R + R).toLinearMap).topologicalClosure
    (∀ x ∈ M, a * ‖x‖ ^ 2 ≤ RCLike.re ⟪(s • A) x, x⟫_ℂ) ∧
      (∀ x ∈ Mᗮ, RCLike.re ⟪(s • A) x, x⟫_ℂ ≤ a * ‖x‖ ^ 2) ∧
      Reduces M A ∧ Reduces M (CFC.abs A) := by
  intro R M
  have hsA_sa : IsSelfAdjoint (s • A) := by
    rw [← algebraMap_smul ℂ s A, IsSelfAdjoint, star_smul, hA_sa.star_eq, RCLike.star_def,
      RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal]
  have hR_sa : IsSelfAdjoint R := hsA_sa.sub (isSelfAdjoint_algebraMap_real a)
  let P : E →L[ℂ] E := CFC.abs R + R
  have hP_sa : IsSelfAdjoint P := (CFC.abs_nonneg R).isSelfAdjoint.add hR_sa
  have hprod_zero : (R - CFC.abs R) * P = 0 := by
    have h1 : P = (2 : ℕ) • R⁺ := CFC.abs_add_self R hR_sa
    have h2 : R - CFC.abs R = -((2 : ℕ) • R⁻) := by
      have hsub := CFC.abs_sub_self R hR_sa
      calc
        R - CFC.abs R = -(CFC.abs R - R) := (neg_sub _ _).symm
        _ = -((2 : ℕ) • R⁻) := by rw [hsub]
    rw [h1, h2, neg_mul, smul_mul_assoc, mul_smul_comm, CFC.negPart_mul_posPart R, smul_zero,
      smul_zero, neg_zero]
  have hM_eq : ∀ x ∈ M, R x = CFC.abs R x := by
    have hle : LinearMap.range P.toLinearMap ≤
        LinearMap.eqLocus R.toLinearMap (CFC.abs R).toLinearMap := by
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_eqLocus, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
      have h0 : (R - CFC.abs R) (P y) = 0 := by
        change ((R - CFC.abs R) * P) y = 0
        rw [hprod_zero, zero_apply]
      rw [sub_apply, sub_eq_zero] at h0
      exact h0
    have hclosed : IsClosed (LinearMap.eqLocus R.toLinearMap (CFC.abs R).toLinearMap : Set E) :=
      isClosed_eq R.continuous (CFC.abs R).continuous
    exact fun x hx ↦ (LinearMap.range P.toLinearMap).topologicalClosure_minimal hle hclosed hx
  have hM_low : ∀ x ∈ M, a * ‖x‖ ^ 2 ≤ RCLike.re ⟪(s • A) x, x⟫_ℂ := by
    intro x hx
    have hRx : R x = CFC.abs R x := hM_eq x hx
    have hnonneg : 0 ≤ RCLike.re ⟪CFC.abs R x, x⟫_ℂ :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.abs_nonneg R)).re_inner_nonneg_left x
    have hre : RCLike.re ⟪R x, x⟫_ℂ =
        RCLike.re ⟪(s • A) x, x⟫_ℂ - a * ‖x‖ ^ 2 := by
      dsimp [R]
      rw [sub_apply, inner_sub_left, Complex.sub_re]
      congr 1
      exact re_inner_algebraMap_apply a x
    linarith [show RCLike.re ⟪R x, x⟫_ℂ = RCLike.re ⟪CFC.abs R x, x⟫_ℂ by rw [hRx]]
  have hM_perp_zero : ∀ x ∈ Mᗮ, P x = 0 := by
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    have horth : ∀ y : E, ⟪y, P x⟫_ℂ = 0 := by
      intro y
      have hPy : P y ∈ M := Submodule.le_topologicalClosure _ ⟨y, rfl⟩
      calc
        ⟪y, P x⟫_ℂ = ⟪P y, x⟫_ℂ := (hP_sa.isSymmetric y x).symm
        _ = 0 := hx (P y) hPy
    exact inner_self_eq_zero.mp (horth (P x))
  have hM_high : ∀ x ∈ Mᗮ, RCLike.re ⟪(s • A) x, x⟫_ℂ ≤ a * ‖x‖ ^ 2 := by
    intro x hx
    have hPx : P x = 0 := hM_perp_zero x hx
    have hRx : R x = -(CFC.abs R x) := by
      have hadd : CFC.abs R x + R x = 0 := hPx
      exact eq_neg_of_add_eq_zero_right hadd
    have hnonneg : 0 ≤ RCLike.re ⟪CFC.abs R x, x⟫_ℂ :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.abs_nonneg R)).re_inner_nonneg_left x
    have hre : RCLike.re ⟪R x, x⟫_ℂ =
        RCLike.re ⟪(s • A) x, x⟫_ℂ - a * ‖x‖ ^ 2 := by
      dsimp [R]
      rw [sub_apply, inner_sub_left, Complex.sub_re]
      congr 1
      exact re_inner_algebraMap_apply a x
    have hRx_re : RCLike.re ⟪R x, x⟫_ℂ = -RCLike.re ⟪CFC.abs R x, x⟫_ℂ := by
      rw [hRx, inner_neg_left, map_neg]
    linarith
  have hcomm_AR : Commute A R := by
    dsimp [R]
    refine Commute.sub_right ?_ (Algebra.commutes a A).symm
    exact (Commute.refl A).smul_right s
  have hcomm_absRA : Commute (CFC.abs R) A :=
    hcomm_AR.symm.cfcAbs_left (by rw [hA_sa.star_eq]; exact hcomm_AR.symm)
  have hcomm_DR : Commute (CFC.abs A) R :=
    hcomm_AR.cfcAbs_left (by rwa [hR_sa.star_eq])
  have hcomm_DR_abs : Commute (CFC.abs A) (CFC.abs R) :=
    hcomm_AR.cfcAbs_cfcAbs (by rwa [hR_sa.star_eq])
  refine ⟨hM_low, hM_high, ?_, ?_⟩
  · exact reduces_of_commute_selfAdjoint hA_sa (hcomm_absRA.symm.add_right hcomm_AR)
  · exact reduces_of_commute_selfAdjoint (CFC.abs_nonneg A).isSelfAdjoint
      (hcomm_DR_abs.add_right hcomm_DR)

end SpectralSubspace

section Compression

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Compression `P_U S|_U : U →L[ℂ] U` of a bounded operator `S` to a closed subspace `U`. -/
private noncomputable def compress (U : Submodule ℂ E) [U.HasOrthogonalProjection]
    (S : E →L[ℂ] E) : U →L[ℂ] U :=
  U.orthogonalProjectionOnto ∘L S ∘L U.subtypeL

omit [CompleteSpace E] in
private lemma compress_apply (U : Submodule ℂ E) [U.HasOrthogonalProjection]
    (S : E →L[ℂ] E) (x : U) :
    compress U S x = U.orthogonalProjectionOnto (S x) :=
  rfl

omit [CompleteSpace E] in
private lemma inner_compress_eq (U : Submodule ℂ E) [U.HasOrthogonalProjection]
    (S : E →L[ℂ] E) (x y : U) :
    ⟪compress U S x, y⟫_ℂ = ⟪S x, y⟫_ℂ :=
  U.inner_orthogonalProjectionOnto_eq_of_mem_right y (S x)

omit [CompleteSpace E] in
private lemma re_inner_compress_eq (U : Submodule ℂ E) [U.HasOrthogonalProjection]
    (S : E →L[ℂ] E) (x : U) :
    RCLike.re ⟪compress U S x, x⟫_ℂ = RCLike.re ⟪S x, x⟫_ℂ := by
  rw [inner_compress_eq]

omit [CompleteSpace E] in
private lemma compress_add (U : Submodule ℂ E) [U.HasOrthogonalProjection]
    (S T : E →L[ℂ] E) :
    compress U (S + T) = compress U S + compress U T := by
  ext x
  simp [compress_apply]

omit [CompleteSpace E] in
private lemma compress_sub (U : Submodule ℂ E) [U.HasOrthogonalProjection]
    (S T : E →L[ℂ] E) :
    compress U (S - T) = compress U S - compress U T := by
  ext x
  simp [compress_apply]

omit [CompleteSpace E] in
private lemma compress_smul (U : Submodule ℂ E) [U.HasOrthogonalProjection]
    (c : ℂ) (S : E →L[ℂ] E) :
    compress U (c • S) = c • compress U S := by
  ext x
  simp [compress_apply]

omit [CompleteSpace E] in
private lemma compress_real_smul (U : Submodule ℂ E) [U.HasOrthogonalProjection]
    (r : ℝ) (S : E →L[ℂ] E) :
    compress U (r • S) = r • compress U S := by
  ext x
  simp [compress_apply]

private lemma isSelfAdjoint_compress (U : Submodule ℂ E) [U.HasOrthogonalProjection]
    [CompleteSpace U] {S : E →L[ℂ] E} (hS : IsSelfAdjoint S) :
    IsSelfAdjoint (compress U S) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_compress_eq, compress_apply, U.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact hS.isSymmetric x y

omit [CompleteSpace E] in
private lemma compress_nonneg (U : Submodule ℂ E) [U.HasOrthogonalProjection]
    {S : E →L[ℂ] E} (hS : 0 ≤ S) :
    0 ≤ compress U S := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hS ⊢
  exact hS.orthogonalProjectionOnto_comp U

omit [CompleteSpace E] in
private lemma compress_mono (U : Submodule ℂ E) [U.HasOrthogonalProjection]
    {S T : E →L[ℂ] E} (hST : S ≤ T) :
    compress U S ≤ compress U T := by
  rw [← sub_nonneg, ← compress_sub]
  exact compress_nonneg U (sub_nonneg.mpr hST)

omit [CompleteSpace E] in
private lemma coe_compress_apply_of_mem (U : Submodule ℂ E) [U.HasOrthogonalProjection]
    {S : E →L[ℂ] E} (hS : ∀ x ∈ U, S x ∈ U) (x : U) :
    ((compress U S x : U) : E) = S x :=
  U.starProjection_eq_self_iff.mpr (hS x x.2)

omit [CompleteSpace E] in
private lemma compress_mul_of_mapsTo (U : Submodule ℂ E) [U.HasOrthogonalProjection]
    {S : E →L[ℂ] E} (hS : ∀ x ∈ U, S x ∈ U) (T : E →L[ℂ] E) :
    compress U (T * S) = compress U T * compress U S := by
  ext x
  simp only [compress_apply, mul_apply_eq_comp, Submodule.coe_orthogonalProjectionOnto_apply]
  rw [U.starProjection_eq_self_iff.mpr (hS x x.2)]

private lemma mul_compress_of_mapsTo (U : Submodule ℂ E) [U.HasOrthogonalProjection]
    [CompleteSpace U] {S : E →L[ℂ] E} (hS_sa : IsSelfAdjoint S) (hS : ∀ x ∈ U, S x ∈ U)
    (T : E →L[ℂ] E) :
    compress U (S * T) = compress U S * compress U T := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  have hcomp_sa := (isSelfAdjoint_compress U hS_sa).isSymmetric
  calc
    ⟪compress U (S * T) x, y⟫_ℂ = ⟪S (T x), y⟫_ℂ := inner_compress_eq U (S * T) x y
    _ = ⟪T x, S y⟫_ℂ := hS_sa.isSymmetric (T x) y
    _ = ⟪T x, ((compress U S y : U) : E)⟫_ℂ := by rw [coe_compress_apply_of_mem U hS y]
    _ = ⟪compress U T x, compress U S y⟫_ℂ :=
        (U.inner_orthogonalProjectionOnto_eq_of_mem_right (compress U S y) (T x)).symm
    _ = ⟪compress U S (compress U T x), y⟫_ℂ := (hcomp_sa (compress U T x) y).symm

private lemma sq_compress_le_compress_sq (U : Submodule ℂ E) [U.HasOrthogonalProjection]
    [CompleteSpace U] {B : E →L[ℂ] E} (hB : IsSelfAdjoint B) :
    (compress U B) ^ 2 ≤ compress U (B ^ 2) := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(isSelfAdjoint_compress U (hB.pow 2)).sub ((isSelfAdjoint_compress U hB).pow 2), ?_⟩
  intro x
  rw [ContinuousLinearMap.reApplyInnerSelf, sub_apply, inner_sub_left,
    map_sub, sub_nonneg, re_inner_compress_eq]
  have hB0_sa := isSelfAdjoint_compress U hB
  have hlhs : RCLike.re ⟪((compress U B) ^ 2) x, x⟫_ℂ = ‖compress U B x‖ ^ 2 := by
    have hinner : ⟪((compress U B) ^ 2) x, x⟫_ℂ = ⟪compress U B x, compress U B x⟫_ℂ := by
      calc
        ⟪((compress U B) ^ 2) x, x⟫_ℂ = ⟪compress U B (compress U B x), x⟫_ℂ := by simp [sq]
        _ = ⟪compress U B x, compress U B x⟫_ℂ := hB0_sa.isSymmetric (compress U B x) x
    rw [hinner, inner_self_eq_norm_sq]
  have hrhs : RCLike.re ⟪(B ^ 2) x, x⟫_ℂ = ‖B x‖ ^ 2 := by
    have hinner : ⟪(B ^ 2) x, x⟫_ℂ = ⟪B x, B x⟫_ℂ := by
      calc
        ⟪(B ^ 2) x, x⟫_ℂ = ⟪B (B x), x⟫_ℂ := by simp [sq]
        _ = ⟪B x, B x⟫_ℂ := hB.isSymmetric (B x) x
    rw [hinner, inner_self_eq_norm_sq]
  rw [hlhs, hrhs]
  exact sq_le_sq.mpr (by
    rw [abs_norm, abs_norm]
    exact U.norm_orthogonalProjectionOnto_apply_le (B x))

private lemma quadratic_modulus_vanish_on_spectral_subspace
    {A B K : E →L[ℂ] E} (hA_sa : IsSelfAdjoint A) (hB_sa : IsSelfAdjoint B)
    (hK_nonneg : 0 ≤ K) {a s : ℝ} (ha_pos : 0 < a) (ha_gt : ‖K‖ / 2 < a)
    (hs : s = 1 ∨ s = -1)
    (hineq : B ^ 2 + Complex.I • (A * B - B * A) + CFC.abs A * K + K * CFC.abs A ≤ K ^ 2) :
    ∀ x ∈ (LinearMap.range (CFC.abs (s • A - algebraMap ℝ (E →L[ℂ] E) a) +
      (s • A - algebraMap ℝ (E →L[ℂ] E) a)).toLinearMap).topologicalClosure, K x = 0 := by
  obtain ⟨hM_low, _, hM_red_A, hM_red_D⟩ := spectral_subspace_properties hA_sa s a
  generalize hM_def : (LinearMap.range (CFC.abs (s • A - algebraMap ℝ (E →L[ℂ] E) a) +
    (s • A - algebraMap ℝ (E →L[ℂ] E) a)).toLinearMap).topologicalClosure = M
  rw [hM_def] at hM_low hM_red_A hM_red_D
  have hM_closed : IsClosed (M : Set E) := hM_def ▸ Submodule.isClosed_topologicalClosure _
  have : CompleteSpace M := hM_closed.completeSpace_coe
  let D : E →L[ℂ] E := CFC.abs A
  have hD_sa : IsSelfAdjoint D := (CFC.abs_nonneg A).isSelfAdjoint
  have hA0_sa : IsSelfAdjoint (compress M A) := isSelfAdjoint_compress M hA_sa
  have hB0_sa : IsSelfAdjoint (compress M B) := isSelfAdjoint_compress M hB_sa
  have hD0_sa : IsSelfAdjoint (compress M D) := isSelfAdjoint_compress M hD_sa
  have hD0_nonneg : 0 ≤ compress M D := compress_nonneg M (CFC.abs_nonneg A)
  have hK0_nonneg : 0 ≤ compress M K := compress_nonneg M hK_nonneg
  generalize hA0_def : compress M A = A₀
  generalize hB0_def : compress M B = B₀
  generalize hD0_def : compress M D = D₀
  generalize hK0_def : compress M K = K₀
  rw [hA0_def] at hA0_sa
  rw [hB0_def] at hB0_sa
  rw [hD0_def] at hD0_sa hD0_nonneg
  rw [hK0_def] at hK0_nonneg
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsA0_sa : IsSelfAdjoint (s • A₀) := by
    rw [← algebraMap_smul ℂ s A₀, IsSelfAdjoint, star_smul, hA0_sa.star_eq, RCLike.star_def,
      RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal]
  have hsA0_nonneg : 0 ≤ s • A₀ := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨hsA0_sa, fun u ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf, ← hA0_def, ← compress_real_smul, re_inner_compress_eq]
    exact le_trans (mul_nonneg ha_pos.le (sq_nonneg _)) (hM_low u u.2)
  have hsq_eq : (s • A₀) * (s • A₀) = D₀ * D₀ := by
    have hDD : D * D = A * A := by
      have habs := CFC.abs_mul_abs A
      rwa [hA_sa.star_eq] at habs
    have hA0_sq : A₀ * A₀ = compress M (A * A) := by
      rw [← hA0_def, compress_mul_of_mapsTo M hM_red_A.1 A]
    have hD0_sq : D₀ * D₀ = compress M (D * D) := by
      rw [← hD0_def, compress_mul_of_mapsTo M hM_red_D.1 D]
    calc
      (s • A₀) * (s • A₀) = (s * s) • (A₀ * A₀) := by rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = A₀ * A₀ := by rw [hss, one_smul]
      _ = compress M (A * A) := hA0_sq
      _ = compress M (D * D) := by rw [hDD]
      _ = D₀ * D₀ := hD0_sq.symm
  have hsA0_eq_D0 : s • A₀ = D₀ :=
    (CFC.mul_self_eq_mul_self_iff (s • A₀) D₀ hsA0_nonneg hD0_nonneg).mp hsq_eq
  have hA0_eq_sD0 : A₀ = s • D₀ := by
    calc
      A₀ = (1 : ℝ) • A₀ := (one_smul ℝ A₀).symm
      _ = (s * s) • A₀ := by rw [hss]
      _ = s • (s • A₀) := by rw [smul_smul]
      _ = s • D₀ := by rw [hsA0_eq_D0]
  have hD0_ge_a : algebraMap ℝ (M →L[ℂ] M) a ≤ D₀ := by
    refine algebraMap_le_of_re_inner_ge hD0_sa fun u ↦ ?_
    rw [← hsA0_eq_D0, ← hA0_def, ← compress_real_smul, re_inner_compress_eq]
    exact hM_low u u.2
  have hcomp_ineq :
      B₀ ^ 2 + Complex.I • (A₀ * B₀ - B₀ * A₀) + D₀ * K₀ + K₀ * D₀ ≤ ‖K‖ • K₀ := by
    have h1 := compress_mono M hineq
    rw [compress_add, compress_add, compress_add, compress_smul, compress_sub,
      mul_compress_of_mapsTo M hA_sa hM_red_A.1 B,
      compress_mul_of_mapsTo M hM_red_A.1 B,
      mul_compress_of_mapsTo M hD_sa hM_red_D.1 K,
      compress_mul_of_mapsTo M hM_red_D.1 K,
      hA0_def, hB0_def, hD0_def, hK0_def] at h1
    have hB0_sq : B₀ ^ 2 ≤ compress M (B ^ 2) := by
      rw [← hB0_def]
      exact sq_compress_le_compress_sq M hB_sa
    have h2 :
        B₀ ^ 2 + Complex.I • (A₀ * B₀ - B₀ * A₀) + D₀ * K₀ + K₀ * D₀ ≤ compress M (K ^ 2) := by
      calc
        B₀ ^ 2 + Complex.I • (A₀ * B₀ - B₀ * A₀) + D₀ * K₀ + K₀ * D₀
            ≤ compress M (B ^ 2) + Complex.I • (A₀ * B₀ - B₀ * A₀) + D₀ * K₀ + K₀ * D₀ := by
              gcongr
        _ ≤ compress M (K ^ 2) := h1
    have h3 : compress M (K ^ 2) ≤ ‖K‖ • K₀ := by
      rw [← hK0_def, ← compress_real_smul]
      exact compress_mono M (sq_le_norm_smul_of_nonneg hK_nonneg)
    exact le_trans h2 h3
  let k : ℝ := ‖K‖
  let H₀ : M →L[ℂ] M := D₀ - algebraMap ℝ (M →L[ℂ] M) (k / 2)
  let X₀ : M →L[ℂ] M := s • B₀
  let δ : ℝ := a - k / 2
  have hδ : 0 < δ := sub_pos.mpr ha_gt
  have hH0_sa : IsSelfAdjoint H₀ := hD0_sa.sub (isSelfAdjoint_algebraMap_real (k / 2))
  have hH0_ge : algebraMap ℝ (M →L[ℂ] M) δ ≤ H₀ := by
    dsimp [δ, H₀]
    rw [map_sub]
    exact sub_le_sub_right hD0_ge_a _
  have hX0_sa : IsSelfAdjoint X₀ := by
    dsimp [X₀]
    rw [← algebraMap_smul ℂ s B₀, IsSelfAdjoint, star_smul, hB0_sa.star_eq, RCLike.star_def,
      RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal]
  have h_lyap_ineq :
      X₀ ^ 2 + Complex.I • (H₀ * X₀ - X₀ * H₀) + H₀ * K₀ + K₀ * H₀ ≤ 0 := by
    have hX0_sq : X₀ ^ 2 = B₀ ^ 2 := by
      dsimp [X₀]
      rw [sq, sq, smul_mul_assoc, mul_smul_comm, smul_smul, hss, one_smul]
    have hcomm_HX : H₀ * X₀ - X₀ * H₀ = A₀ * B₀ - B₀ * A₀ := by
      dsimp [H₀, X₀]
      rw [hA0_eq_sD0, sub_mul, mul_sub, Algebra.commutes (k / 2) (s • B₀),
        sub_sub_sub_cancel_right, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
        mul_smul_comm, ← smul_sub]
    have hanti_HK : H₀ * K₀ + K₀ * H₀ = D₀ * K₀ + K₀ * D₀ - k • K₀ := by
      dsimp [H₀]
      rw [sub_mul, mul_sub, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        mul_smul_comm, mul_one, ← add_sub_assoc, add_sub_right_comm, sub_sub, ← two_smul ℝ,
        smul_smul]
      module
    rw [hX0_sq, hcomm_HX, add_assoc (B₀ ^ 2 + _), hanti_HK]
    have hrew :
        B₀ ^ 2 + Complex.I • (A₀ * B₀ - B₀ * A₀) + (D₀ * K₀ + K₀ * D₀ - k • K₀) =
          (B₀ ^ 2 + Complex.I • (A₀ * B₀ - B₀ * A₀) + D₀ * K₀ + K₀ * D₀) - k • K₀ := by
      abel
    rw [hrew, sub_nonpos]
    exact hcomp_ineq
  have hK0_zero : K₀ = 0 :=
    (quadratic_commutator_eq_zero hδ hH0_sa hH0_ge hX0_sa hK0_nonneg h_lyap_ineq).2
  intro x hx
  have hre_zero : RCLike.re ⟪K x, x⟫_ℂ = 0 := by
    have h1 := re_inner_compress_eq M K ⟨x, hx⟩
    rw [hK0_def] at h1
    rw [← h1, hK0_zero, zero_apply, inner_zero_left, map_zero]
  exact apply_eq_zero_of_nonneg_of_re_inner_eq_zero hK_nonneg hre_zero

end Compression

section MainTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma quadratic_modulus_ker_eq_zero
    {A B K : E →L[ℂ] E} (hA_sa : IsSelfAdjoint A) (hB_sa : IsSelfAdjoint B)
    (hK_nonneg : 0 ≤ K) {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 2)
    (hK_le : K ≤ α • CFC.abs A)
    (hineq : B ^ 2 + Complex.I • (A * B - B * A) + CFC.abs A * K + K * CFC.abs A ≤ K ^ 2) :
    K = 0 := by
  by_contra hK_ne
  let k : ℝ := ‖K‖
  have hk_pos : 0 < k := norm_pos_iff.mpr hK_ne
  have hk_half_lt : k / 2 < k / α := div_lt_div_of_pos_left hk_pos hα_pos hα_lt
  let a : ℝ := (k / 2 + k / α) / 2
  have ha_gt : k / 2 < a := by dsimp [a]; linarith
  have ha_lt : a < k / α := by dsimp [a]; linarith
  have ha_pos : 0 < a := lt_trans (half_pos hk_pos) ha_gt
  have hK_M₁_raw := quadratic_modulus_vanish_on_spectral_subspace hA_sa hB_sa hK_nonneg
    ha_pos ha_gt (Or.inl rfl) hineq
  have hK_M₂_raw := quadratic_modulus_vanish_on_spectral_subspace hA_sa hB_sa hK_nonneg
    ha_pos ha_gt (Or.inr rfl) hineq
  obtain ⟨_, hM₁_high, hM₁_red_A, hM₁_red_D⟩ := spectral_subspace_properties hA_sa 1 a
  obtain ⟨_, hM₂_high, hM₂_red_A, hM₂_red_D⟩ := spectral_subspace_properties hA_sa (-1) a
  generalize hM₁_def :
    (LinearMap.range (CFC.abs ((1 : ℝ) • A - algebraMap ℝ (E →L[ℂ] E) a) +
      ((1 : ℝ) • A - algebraMap ℝ (E →L[ℂ] E) a)).toLinearMap).topologicalClosure = M₁
  generalize hM₂_def :
    (LinearMap.range (CFC.abs ((-1 : ℝ) • A - algebraMap ℝ (E →L[ℂ] E) a) +
      ((-1 : ℝ) • A - algebraMap ℝ (E →L[ℂ] E) a)).toLinearMap).topologicalClosure = M₂
  rw [hM₁_def] at hK_M₁_raw hM₁_high hM₁_red_A hM₁_red_D
  rw [hM₂_def] at hK_M₂_raw hM₂_high hM₂_red_A hM₂_red_D
  generalize hN_def : (M₁ ⊔ M₂)ᗮ = N
  have hN_closed : IsClosed (N : Set E) := hN_def ▸ Submodule.isClosed_orthogonal _
  have : CompleteSpace N := hN_closed.completeSpace_coe
  have hK_N_perp : ∀ z ∈ Nᗮ, K z = 0 := by
    have hle : M₁ ⊔ M₂ ≤ LinearMap.ker K.toLinearMap :=
      sup_le (fun x hx ↦ hK_M₁_raw x hx) (fun x hx ↦ hK_M₂_raw x hx)
    have hclosed : IsClosed (LinearMap.ker K.toLinearMap : Set E) :=
      isClosed_singleton.preimage K.continuous
    have hclos_le : (M₁ ⊔ M₂).topologicalClosure ≤ LinearMap.ker K.toLinearMap :=
      (M₁ ⊔ M₂).topologicalClosure_minimal hle hclosed
    intro z hz
    rw [← hN_def, Submodule.orthogonal_orthogonal_eq_closure] at hz
    exact hclos_le hz
  have hK_N_mapsTo : ∀ y ∈ N, K y ∈ N := by
    intro y hy
    rw [← hN_def]
    intro z hz
    have hz_perp : z ∈ Nᗮ := by
      rw [← hN_def, Submodule.orthogonal_orthogonal_eq_closure]
      exact Submodule.le_topologicalClosure _ hz
    have hK_sa : IsSelfAdjoint K := hK_nonneg.isSelfAdjoint
    calc
      ⟪z, K y⟫_ℂ = ⟪K z, y⟫_ℂ := (hK_sa.isSymmetric z y).symm
      _ = ⟪(0 : E), y⟫_ℂ := by rw [hK_N_perp z hz_perp]
      _ = 0 := inner_zero_left y
  let D : E →L[ℂ] E := CFC.abs A
  have hD_sa : IsSelfAdjoint D := (CFC.abs_nonneg A).isSelfAdjoint
  have hN_mapsTo_A : ∀ y ∈ N, A y ∈ N := by
    rw [← hN_def]
    intro y hy w hw
    have hAw : A w ∈ M₁ ⊔ M₂ := by
      have hsup_le : M₁ ⊔ M₂ ≤ (M₁ ⊔ M₂).comap A.toLinearMap :=
        sup_le (fun x hx ↦ Submodule.mem_sup_left (hM₁_red_A.1 x hx))
          (fun x hx ↦ Submodule.mem_sup_right (hM₂_red_A.1 x hx))
      exact hsup_le hw
    calc
      ⟪w, A y⟫_ℂ = ⟪A w, y⟫_ℂ := (hA_sa.isSymmetric w y).symm
      _ = 0 := hy (A w) hAw
  have hN_mapsTo_D : ∀ y ∈ N, D y ∈ N := by
    rw [← hN_def]
    intro y hy w hw
    have hDw : D w ∈ M₁ ⊔ M₂ := by
      have hsup_le : M₁ ⊔ M₂ ≤ (M₁ ⊔ M₂).comap D.toLinearMap :=
        sup_le (fun x hx ↦ Submodule.mem_sup_left (hM₁_red_D.1 x hx))
          (fun x hx ↦ Submodule.mem_sup_right (hM₂_red_D.1 x hx))
      exact hsup_le hw
    calc
      ⟪w, D y⟫_ℂ = ⟪D w, y⟫_ℂ := (hD_sa.isSymmetric w y).symm
      _ = 0 := hy (D w) hDw
  have hAN_norm : ‖compress N A‖ ≤ a := by
    refine norm_le_of_isSelfAdjoint_of_re_inner_bounds (isSelfAdjoint_compress N hA_sa) ha_pos.le
      ?_ ?_
    · intro u
      have huN : (u : E) ∈ (M₁ ⊔ M₂)ᗮ := hN_def ▸ u.2
      have huM₂ : (u : E) ∈ M₂ᗮ := Submodule.orthogonal_le le_sup_right huN
      have h2 := hM₂_high u huM₂
      rw [neg_smul, one_smul, neg_apply, inner_neg_left, map_neg, neg_le,
        Submodule.norm_coe] at h2
      rw [re_inner_compress_eq]
      linarith
    · intro u
      have huN : (u : E) ∈ (M₁ ⊔ M₂)ᗮ := hN_def ▸ u.2
      have huM₁ : (u : E) ∈ M₁ᗮ := Submodule.orthogonal_le le_sup_left huN
      have h1 := hM₁_high u huM₁
      rw [one_smul] at h1
      rw [re_inner_compress_eq]
      exact h1
  have hDN_le : compress N D ≤ algebraMap ℝ (N →L[ℂ] N) a := by
    have hDN_nonneg : 0 ≤ compress N D := compress_nonneg N (CFC.abs_nonneg A)
    have hDN_sa : IsSelfAdjoint (compress N D) := isSelfAdjoint_compress N hD_sa
    have hsq_eq : (compress N D) ^ 2 = (compress N A) ^ 2 := by
      have hDD : D * D = A * A := by
        have habs := CFC.abs_mul_abs A
        rwa [hA_sa.star_eq] at habs
      rw [sq, sq, ← compress_mul_of_mapsTo N hN_mapsTo_D D,
        ← compress_mul_of_mapsTo N hN_mapsTo_A A, hDD]
    have hsq_le : (compress N D) ^ 2 ≤ algebraMap ℝ (N →L[ℂ] N) (a ^ 2) := by
      rw [hsq_eq]
      have h1 : (compress N A) ^ 2 ≤ algebraMap ℝ (N →L[ℂ] N) (‖compress N A‖ ^ 2) := by
        have hstar := CStarAlgebra.star_mul_le_algebraMap_norm_sq (compress N A)
        rwa [(isSelfAdjoint_compress N hA_sa).star_eq, ← sq] at hstar
      have h2 : algebraMap ℝ (N →L[ℂ] N) (‖compress N A‖ ^ 2) ≤
          algebraMap ℝ (N →L[ℂ] N) (a ^ 2) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact smul_le_smul_of_nonneg_right
          (sq_le_sq.mpr (by rw [abs_norm, abs_of_nonneg ha_pos.le]; exact hAN_norm))
          zero_le_one
      exact le_trans h1 h2
    have hDN_sq_nonneg : 0 ≤ (compress N D) ^ 2 := by
      rw [sq]
      nth_rw 1 [← hDN_sa.star_eq]
      exact star_mul_self_nonneg _
    have hnorm_sq : ‖compress N D‖ ^ 2 ≤ a ^ 2 := by
      have hnorm_eq : ‖(compress N D) ^ 2‖ = ‖compress N D‖ ^ 2 := by
        rw [sq]
        nth_rw 1 [← hDN_sa.star_eq]
        rw [CStarRing.norm_star_mul_self, ← sq]
      rw [← hnorm_eq]
      exact (CStarAlgebra.norm_le_iff_le_algebraMap ((compress N D) ^ 2) (sq_nonneg a)
        hDN_sq_nonneg).mpr hsq_le
    have hnorm_le : ‖compress N D‖ ≤ a := by
      nlinarith [norm_nonneg (compress N D)]
    exact (CStarAlgebra.norm_le_iff_le_algebraMap (compress N D) ha_pos.le hDN_nonneg).mp hnorm_le
  have hK_le_global : K ≤ algebraMap ℝ (E →L[ℂ] E) (α * a) := by
    refine le_algebraMap_of_re_inner_le hK_nonneg.isSelfAdjoint fun x ↦ ?_
    let y : E := N.starProjection x
    let z : E := Nᗮ.starProjection x
    have hxyz : y + z = x := N.starProjection_add_starProjection_orthogonal x
    have hy_mem : y ∈ N := N.starProjection_apply_mem x
    have hz_mem : z ∈ Nᗮ := Nᗮ.starProjection_apply_mem x
    have hKz : K z = 0 := hK_N_perp z hz_mem
    have hKy_z : ⟪K y, z⟫_ℂ = 0 := hz_mem (K y) (hK_N_mapsTo y hy_mem)
    have hinner_eq : ⟪K x, x⟫_ℂ = ⟪K y, y⟫_ℂ := by
      calc
        ⟪K x, x⟫_ℂ = ⟪K (y + z), y + z⟫_ℂ := by rw [hxyz]
        _ = ⟪K y + K z, y + z⟫_ℂ := by rw [map_add]
        _ = ⟪K y, y + z⟫_ℂ := by rw [hKz, add_zero]
        _ = ⟪K y, y⟫_ℂ + ⟪K y, z⟫_ℂ := inner_add_right _ _ _
        _ = ⟪K y, y⟫_ℂ := by rw [hKy_z, add_zero]
    let u : N := N.orthogonalProjectionOnto x
    have hu_coe : (u : E) = y := rfl
    have hKN_le : compress N K ≤ algebraMap ℝ (N →L[ℂ] N) (α * a) := by
      have h1 : compress N K ≤ α • compress N D := by
        rw [← compress_real_smul]
        exact compress_mono N hK_le
      have h2 : α • compress N D ≤ α • algebraMap ℝ (N →L[ℂ] N) a :=
        smul_le_smul_of_nonneg_left hDN_le hα_pos.le
      have h3 : α • algebraMap ℝ (N →L[ℂ] N) a = algebraMap ℝ (N →L[ℂ] N) (α * a) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]
      exact le_trans h1 (h3 ▸ h2)
    have hu_bound : RCLike.re ⟪compress N K u, u⟫_ℂ ≤ (α * a) * ‖u‖ ^ 2 := by
      have hop := hKN_le
      rw [ContinuousLinearMap.le_def] at hop
      have hpos := hop.re_inner_nonneg_left u
      rw [sub_apply, inner_sub_left, map_sub, re_inner_algebraMap_apply] at hpos
      linarith
    have hnorm_pythag : ‖x‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 :=
      N.norm_sq_eq_add_norm_sq_starProjection x
    have hαa_nonneg : 0 ≤ α * a := mul_nonneg hα_pos.le ha_pos.le
    calc
      RCLike.re ⟪K x, x⟫_ℂ = RCLike.re ⟪K y, y⟫_ℂ := by rw [hinner_eq]
      _ = RCLike.re ⟪compress N K u, u⟫_ℂ := by rw [re_inner_compress_eq, hu_coe]
      _ ≤ (α * a) * ‖u‖ ^ 2 := hu_bound
      _ = (α * a) * ‖y‖ ^ 2 := by rw [← Submodule.norm_coe u, hu_coe]
      _ ≤ (α * a) * (‖y‖ ^ 2 + ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg ‖z‖)) hαa_nonneg
      _ = (α * a) * ‖x‖ ^ 2 := by rw [← hnorm_pythag]
  have hk_le : k ≤ α * a :=
    (CStarAlgebra.norm_le_iff_le_algebraMap K (mul_nonneg hα_pos.le ha_pos.le)
      hK_nonneg).mpr hK_le_global
  have hαa_lt_k : α * a < k := (lt_div_iff₀' hα_pos).mp ha_lt
  linarith

/-- For self-adjoint operators `A, B : E →L[ℂ] E`, a nonnegative operator `K : E →L[ℂ] E`, and
`0 < α < 2` satisfying `K ≤ α • CFC.abs A` and
`B ^ 2 + Complex.I • (A * B - B * A) + CFC.abs A * K + K * CFC.abs A ≤ K ^ 2`, both `B = 0` and
`K = 0`. -/
theorem quadratic_modulus_eq_zero {A B K : E →L[ℂ] E} (hA_sa : IsSelfAdjoint A)
    (hB_sa : IsSelfAdjoint B) (hK_nonneg : 0 ≤ K) {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 2)
    (hK_le : K ≤ α • CFC.abs A)
    (hineq : B ^ 2 + Complex.I • (A * B - B * A) + CFC.abs A * K + K * CFC.abs A ≤ K ^ 2) :
    B = 0 ∧ K = 0 := by
  have hK_zero : K = 0 :=
    quadratic_modulus_ker_eq_zero hA_sa hB_sa hK_nonneg hα_pos hα_lt hK_le hineq
  have hineq_B : B ^ 2 + Complex.I • (A * B - B * A) ≤ 0 := by
    simpa [hK_zero] using hineq
  let H : E →L[ℂ] E := A + algebraMap ℝ (E →L[ℂ] E) (‖A‖ + 1)
  have hH_sa : IsSelfAdjoint H := hA_sa.add (isSelfAdjoint_algebraMap_real (‖A‖ + 1))
  have hH_ge : algebraMap ℝ (E →L[ℂ] E) 1 ≤ H := by
    have h1 : -(algebraMap ℝ (E →L[ℂ] E) ‖A‖) ≤ A := hA_sa.neg_algebraMap_norm_le_self
    have h2 : algebraMap ℝ (E →L[ℂ] E) 1 =
        -(algebraMap ℝ (E →L[ℂ] E) ‖A‖) + algebraMap ℝ (E →L[ℂ] E) (‖A‖ + 1) := by
      rw [map_add, map_one]
      abel
    rw [h2]
    dsimp [H]
    gcongr
  have hcomm_HB : H * B - B * H = A * B - B * A := by
    dsimp [H]
    rw [add_mul, mul_add, Algebra.commutes (‖A‖ + 1) B]
    abel
  have hB_ineq :
      B ^ 2 + Complex.I • (H * B - B * H) + H * (0 : E →L[ℂ] E) + (0 : E →L[ℂ] E) * H ≤ 0 := by
    simpa [hcomm_HB] using hineq_B
  have hB_zero : B = 0 :=
    (quadratic_commutator_eq_zero zero_lt_one hH_sa hH_ge hB_sa le_rfl hB_ineq).1
  exact ⟨hB_zero, hK_zero⟩

end MainTheorem

end Papers.arxiv_2609_16236
