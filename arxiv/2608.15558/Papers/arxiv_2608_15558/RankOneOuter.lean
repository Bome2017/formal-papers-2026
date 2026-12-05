module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zeng, Houde Liu, Kurunathan
   Ratnavelu, "A Counterexample to the Tang Zhang Schatten Norm Conjecture and Sharp Positive
   Results", arXiv:2608.15558, https://arxiv.org/abs/2608.15558. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Papers.arxiv_2608_15558.Defs

import PaperLib.Analysis.Matrix.UnitarySVD
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Rank-One Outer Products, Real-to-Complex Bridges, and Equiangular Frames

This module develops the rank-one outer-product calculus `u v*`, the factorization equivalence for
matrices of rank at most one, real-to-complex matrix embedding preservation for `rank`, `CFC.abs`,
and `Matrix.schattenNorm`, and explicit equiangular unit-vector frames for `arXiv:2608.15558`.

## Main declarations

- **Rank-one outer-product calculus**: `Papers.arxiv_2608_15558.rankOneOuter` (`_def`,
  `_apply`, `conjTranspose_rankOneOuter`, `rankOneOuter_mul_rankOneOuter`, `trace_rankOneOuter`,
  `rank_rankOneOuter_le_one`, `abs_smul_rankOneOuter`, `toEuclideanLin_rankOneOuter`,
  `l2_opNorm_rankOneOuter`, `schattenNorm_rankOneOuter`, `rank_smul_rankOneOuter_eq_one`,
  `rank_le_one_iff_exists_rankOneOuter`).
- **Real-to-complex embedding bridges**: `Papers.arxiv_2608_15558.rank_map_ofReal`,
  `Papers.arxiv_2608_15558.abs_map_ofReal`, `Papers.arxiv_2608_15558.schattenNorm_map_ofReal`.
- **Equiangular unit-vector frames**: `Papers.arxiv_2608_15558.exists_equiangular_unit_vectors`.

## Source correspondence

Supports Sections 1–4 of `paper.tex` (`arXiv:2608.15558`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15558

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder

/-! ### Rank-One Outer Product Calculus -/

section RankOneOuter

/-- The **rank-one outer-product matrix** `u v*` associated with Euclidean vectors
`u, v : EuclideanSpace 𝕜 ι`, with `(i, j)` entry `uᵢ * star vⱼ`. -/
def rankOneOuter {𝕜 ι : Type*} [RCLike 𝕜] (u v : EuclideanSpace 𝕜 ι) : Matrix ι ι 𝕜 :=
  Matrix.vecMulVec u.ofLp (star v.ofLp)

section Basic

variable {𝕜 ι : Type*} [RCLike 𝕜]

/-- Definitional expansion of `rankOneOuter`. -/
theorem rankOneOuter_def (u v : EuclideanSpace 𝕜 ι) :
    rankOneOuter u v = Matrix.vecMulVec u.ofLp (star v.ofLp) := by
  delta rankOneOuter; rfl

/-- Entrywise formula `(rankOneOuter u v) i j = uᵢ * star vⱼ`. -/
@[simp, grind =]
theorem rankOneOuter_apply (u v : EuclideanSpace 𝕜 ι) (i j : ι) :
    rankOneOuter u v i j = u.ofLp i * star (v.ofLp j) := by
  simp [rankOneOuter_def, vecMulVec_apply]

/-- Conjugate transpose `(u v*)ᴴ = v u*` of a rank-one outer product. -/
@[simp]
theorem conjTranspose_rankOneOuter (u v : EuclideanSpace 𝕜 ι) :
    (rankOneOuter u v)ᴴ = rankOneOuter v u := by
  simp [rankOneOuter_def, conjTranspose_vecMulVec]

end Basic

section Finite

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- Multiplicative law `(u₁ v₁*) (u₂ v₂*) = ⟪v₁, u₂⟫ • (u₁ v₂*)` for rank-one outer products. -/
theorem rankOneOuter_mul_rankOneOuter (u₁ v₁ u₂ v₂ : EuclideanSpace 𝕜 ι) :
    rankOneOuter u₁ v₁ * rankOneOuter u₂ v₂ = ⟪v₁, u₂⟫_𝕜 • rankOneOuter u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, rankOneOuter_apply, Matrix.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Trace formula `trace (u v*) = ⟪v, u⟫` for rank-one outer products. -/
theorem trace_rankOneOuter (u v : EuclideanSpace 𝕜 ι) :
    (rankOneOuter u v).trace = ⟪v, u⟫_𝕜 := by
  simp only [Matrix.trace, diag_apply, rankOneOuter_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]

/-- Every outer-product matrix `rankOneOuter u v` has rank at most one. -/
theorem rank_rankOneOuter_le_one (u v : EuclideanSpace 𝕜 ι) :
    (rankOneOuter u v).rank ≤ 1 :=
  rank_vecMulVec_le _ _

section AbsRankOneOuter

attribute [local instance] Classical.decEq

/-- Modulus of a scaled unit-vector outer product: for `0 ≤ r`, `‖u‖ = 1`, and `‖v‖ = 1`,
`CFC.abs ((r : 𝕜) • rankOneOuter u v) = (r : 𝕜) • rankOneOuter v v`. -/
theorem abs_smul_rankOneOuter {r : ℝ} {u v : EuclideanSpace 𝕜 ι}
    (hr : 0 ≤ r) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    CFC.abs ((r : 𝕜) • rankOneOuter u v) = (r : 𝕜) • rankOneOuter v v := by
  let P : Matrix ι ι 𝕜 := (r : 𝕜) • rankOneOuter v v
  have hP_psd : P.PosSemidef := by
    have hreal : r • vecMulVec v.ofLp (star v.ofLp) = P := by
      simpa only [P, rankOneOuter_def] using
        RCLike.real_smul_eq_coe_smul (K := 𝕜) r (vecMulVec v.ofLp (star v.ofLp))
    exact hreal ▸ (posSemidef_vecMulVec_self_star v.ofLp).smul hr
  have huu : ⟪u, u⟫_𝕜 = 1 := by simp [inner_self_eq_norm_sq_to_K, hu]
  have hvv : ⟪v, v⟫_𝕜 = 1 := by simp [inner_self_eq_norm_sq_to_K, hv]
  have hsq : ((r : 𝕜) • rankOneOuter u v)ᴴ * ((r : 𝕜) • rankOneOuter u v) = P * P := by
    simp only [P, conjTranspose_smul, conjTranspose_rankOneOuter, RCLike.star_def,
      RCLike.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, rankOneOuter_mul_rankOneOuter,
      huu, hvv, one_smul]
  rw [CFC.abs, star_eq_conjTranspose, hsq]
  exact CFC.sqrt_mul_self P hP_psd.nonneg

end AbsRankOneOuter

section Decidable

variable [DecidableEq ι]

/-- Action of `rankOneOuter u v` as a Euclidean linear map: `(u v*) x = ⟪v, x⟫ • u`. -/
@[simp]
theorem toEuclideanLin_rankOneOuter (u v x : EuclideanSpace 𝕜 ι) :
    (rankOneOuter u v).toEuclideanLin x = ⟪v, x⟫_𝕜 • u := by
  apply WithLp.ofLp_injective 2
  ext i
  simp only [toLpLin_apply, mulVec, dotProduct, rankOneOuter_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The Euclidean operator norm of `rankOneOuter u v` equals `‖u‖ * ‖v‖`. -/
theorem l2_opNorm_rankOneOuter (u v : EuclideanSpace 𝕜 ι) :
    ‖rankOneOuter u v‖ = ‖u‖ * ‖v‖ := by
  rw [cstar_norm_def]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [show (toEuclideanCLM (n := ι) (𝕜 := 𝕜) (rankOneOuter u v)) x =
        (rankOneOuter u v).toEuclideanLin x from rfl,
      toEuclideanLin_rankOneOuter, norm_smul]
    calc ‖⟪v, x⟫_𝕜‖ * ‖u‖ ≤ (‖v‖ * ‖x‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm v x) (norm_nonneg u)
      _ = ‖u‖ * ‖v‖ * ‖x‖ := by ring
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hle := ContinuousLinearMap.le_opNorm (toEuclideanCLM (n := ι) (𝕜 := 𝕜)
        (rankOneOuter u v)) v
      rw [show (toEuclideanCLM (n := ι) (𝕜 := 𝕜) (rankOneOuter u v)) v =
          (rankOneOuter u v).toEuclideanLin v from rfl,
        toEuclideanLin_rankOneOuter, inner_self_eq_norm_sq_to_K, norm_smul, norm_pow,
        RCLike.norm_ofReal, _root_.abs_of_nonneg (norm_nonneg v)] at hle
      nlinarith

/-- For `0 < p`, the Schatten `p`-quasinorm of `rankOneOuter u v` equals `‖u‖ * ‖v‖`. -/
theorem schattenNorm_rankOneOuter {p : ℝ} (hp : 0 < p) (u v : EuclideanSpace 𝕜 ι) :
    schattenNorm p (rankOneOuter u v) = ‖u‖ * ‖v‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Subsingleton.elim (rankOneOuter u v) 0, Subsingleton.elim u 0, norm_zero, zero_mul,
      schattenNorm_zero hp]
  · let T := (rankOneOuter u v).toEuclideanLin
    have hrk : Module.finrank 𝕜 (LinearMap.range T) ≤ 1 := by
      have heq : (rankOneOuter u v).rank = Module.finrank 𝕜 (LinearMap.range T) := by
        rw [rank_eq_finrank_range_toLin _ (EuclideanSpace.basisFun ι 𝕜).toBasis
          (EuclideanSpace.basisFun ι 𝕜).toBasis, ← toEuclideanLin_eq_toLin_orthonormal]
      exact heq ▸ rank_rankOneOuter_le_one u v
    let i₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
    have hsum : ∑ i : Fin (Fintype.card ι), (T.singularValues i) ^ p = (T.singularValues i₀) ^ p :=
      Finset.sum_eq_single i₀ (fun i _ hi ↦ by
        have hi1 : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0)
        have hσ0 : T.singularValues i = 0 :=
          T.singularValues_eq_zero_iff_le_finrank_range.mpr (hrk.trans hi1)
        rw [hσ0, Real.zero_rpow hp.ne']) (fun h ↦ absurd (Finset.mem_univ i₀) h)
    have hσ0_eq : T.singularValues i₀ = ‖rankOneOuter u v‖ := by
      simpa only [i₀, l2_opNorm_def, LinearEquiv.trans_apply] using
        T.norm_toContinuousLinearMap_eq_singularValues_zero.symm
    rw [schattenNorm_def, hsum, hσ0_eq, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne',
      Real.rpow_one, l2_opNorm_rankOneOuter]

end Decidable

/-- Whenever `r ≠ 0`, `u ≠ 0`, and `v ≠ 0`, the matrix `(r : 𝕜) • rankOneOuter u v` has rank
equal to `1`. -/
theorem rank_smul_rankOneOuter_eq_one {r : ℝ} {u v : EuclideanSpace 𝕜 ι}
    (hr : r ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    ((r : 𝕜) • rankOneOuter u v).rank = 1 := by
  classical
  have hr_k : (r : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hr
  have hrk_le : ((r : 𝕜) • rankOneOuter u v).rank ≤ 1 := by
    rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hr_k)]
    exact rank_rankOneOuter_le_one u v
  have hne : (r : 𝕜) • rankOneOuter u v ≠ 0 := by
    intro h0
    have hnorm : ‖(r : 𝕜) • rankOneOuter u v‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, l2_opNorm_rankOneOuter, mul_eq_zero, mul_eq_zero] at hnorm
    rcases hnorm with hnorm | (hnorm | hnorm)
    · exact hr_k (norm_eq_zero.mp hnorm)
    · exact hu (norm_eq_zero.mp hnorm)
    · exact hv (norm_eq_zero.mp hnorm)
  have hrk_ne : ((r : 𝕜) • rankOneOuter u v).rank ≠ 0 := by
    intro h0
    have hbot : LinearMap.range ((r : 𝕜) • rankOneOuter u v).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp h0
    have hzero_lin := LinearMap.range_eq_bot.mp hbot
    refine hne (Matrix.ext fun i j ↦ ?_)
    rw [Matrix.zero_apply]
    have hj := congrFun (DFunLike.congr_fun hzero_lin (Pi.single j 1)) i
    simpa only [mulVecLin_apply, mulVec_single, MulOpposite.op_one, one_smul, col_apply,
      LinearMap.zero_apply, Pi.zero_apply] using hj
  omega

/-- **Rank-at-most-one outer-product factorization**: a square matrix `A : Matrix ι ι 𝕜` has rank
at most one if and only if `A = (r : 𝕜) • rankOneOuter u v` for some `r ≥ 0` and vectors `u, v`
that have unit Euclidean norm whenever `r > 0`. -/
theorem rank_le_one_iff_exists_rankOneOuter (A : Matrix ι ι 𝕜) :
    A.rank ≤ 1 ↔
      ∃ (r : ℝ) (u v : EuclideanSpace 𝕜 ι),
        0 ≤ r ∧ (0 < r → ‖u‖ = 1 ∧ ‖v‖ = 1) ∧ A = (r : 𝕜) • rankOneOuter u v := by
  classical
  refine ⟨fun hA ↦ ?_, ?_⟩
  · let T := A.toEuclideanLin
    let d := Module.finrank 𝕜 (EuclideanSpace 𝕜 ι)
    rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
    · have hcard0 : Fintype.card ι = 0 := by
        simpa only [d, finrank_euclideanSpace] using hd0
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
      exact ⟨0, 0, 0, le_rfl, fun h ↦ absurd h (lt_irrefl 0), Subsingleton.elim _ _⟩
    · let i₀ : Fin d := ⟨0, hd_pos⟩
      let r : ℝ := T.singularValues i₀
      let u : EuclideanSpace 𝕜 ι := T.leftSingularVector i₀
      let v : EuclideanSpace 𝕜 ι := T.rightSingularBasis i₀
      have hrk : Module.finrank 𝕜 (LinearMap.range T) ≤ 1 := by
        have heq : A.rank = Module.finrank 𝕜 (LinearMap.range T) := by
          rw [rank_eq_finrank_range_toLin _ (EuclideanSpace.basisFun ι 𝕜).toBasis
            (EuclideanSpace.basisFun ι 𝕜).toBasis, ← toEuclideanLin_eq_toLin_orthonormal]
        exact heq ▸ hA
      refine ⟨r, u, v, T.singularValues_nonneg i₀, fun hr ↦ ?_, ?_⟩
      · exact ⟨T.orthonormal_leftSingularVector.1 ⟨i₀, hr.ne'⟩,
          T.rightSingularBasis.norm_eq_one i₀⟩
      · apply (toEuclideanLin (n := ι) (m := ι) (𝕜 := 𝕜)).injective
        ext x : 1
        rw [show toEuclideanLin A x = T x from rfl, T.apply_eq_sum_singularValues_smul x,
          map_smul, LinearMap.smul_apply, toEuclideanLin_rankOneOuter]
        exact Finset.sum_eq_single i₀
          (fun i _ hi ↦ by
            have hi1 : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0)
            have hσ0 : T.singularValues i = 0 :=
              T.singularValues_eq_zero_iff_le_finrank_range.mpr (hrk.trans hi1)
            simp [hσ0])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)
  · rintro ⟨r, u, v, -, -, rfl⟩
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · rw [rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero (RCLike.ofReal_ne_zero.mpr hr))]
      exact rank_rankOneOuter_le_one u v

end Finite

end RankOneOuter

/-! ### Real-to-Complex Matrix Embedding Bridges -/

section RealToComplex

/-- Embedding a real square matrix into `ℂ` via `Complex.ofReal` preserves its matrix rank. -/
theorem rank_map_ofReal {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    (A.map Complex.ofReal).rank = A.rank := by
  classical
  obtain ⟨V, U, e, hV, hU, hVAU⟩ := exists_rank_normal_form A
  let φ : Matrix ι ι ℝ →+* Matrix ι ι ℂ := RingHom.mapMatrix Complex.ofRealHom
  have hcoe (M : Matrix ι ι ℝ) : φ M = M.map Complex.ofReal := rfl
  have hV' : IsUnit (φ V).det := (isUnit_iff_isUnit_det _).mp (hV.map φ)
  have hU' : IsUnit (φ U).det := (isUnit_iff_isUnit_det _).mp (hU.map φ)
  have hmul : φ V * A.map Complex.ofReal * φ U =
      (fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) ℂ)
        (0 : Matrix (Fin A.rank) (Fin (Fintype.card ι - A.rank)) ℂ) 0 0).submatrix e e := by
    have hm := congrArg φ hVAU
    rw [map_mul, map_mul, hcoe A] at hm
    rw [hm]
    ext i j
    simp only [hcoe, map_apply, submatrix_apply]
    rcases e i with i' | i' <;> rcases e j with j' | j'
    · by_cases hij : i' = j' <;> simp [hij]
    · simp
    · simp
    · simp
  calc (A.map Complex.ofReal).rank
      = (φ V * A.map Complex.ofReal * φ U).rank := by
        rw [rank_mul_eq_left_of_isUnit_det (φ U) _ hU',
          rank_mul_eq_right_of_isUnit_det (φ V) _ hV']
    _ = (fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) ℂ)
          (0 : Matrix (Fin A.rank) (Fin (Fintype.card ι - A.rank)) ℂ) 0 0).rank := by
        rw [hmul, rank_submatrix]
    _ = (diagonal (Sum.elim (fun _ : Fin A.rank ↦ (1 : ℂ))
          (fun _ : Fin (Fintype.card ι - A.rank) ↦ (0 : ℂ)))).rank := by
        rw [← diagonal_one, ← diagonal_zero, fromBlocks_diagonal]
    _ = A.rank := by
        rw [rank_diagonal]
        let s : Finset (Fin A.rank ⊕ Fin (Fintype.card ι - A.rank)) :=
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
        have hcard : Fintype.card {i : Fin A.rank ⊕ Fin (Fintype.card ι - A.rank) //
            Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ (0 : ℂ)) i ≠ 0} = s.card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr ⟨fun x ↦ ⟨x.1, ?_⟩, fun x ↦ ⟨x.1, ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
          · rcases x with ⟨k | k, hk⟩
            · exact Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
            · simp at hk
          · rcases Finset.mem_map.mp x.2 with ⟨k, -, hk⟩
            simp [← hk]
        rw [hcard, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private def orthogonalToUnitaryComplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : orthogonalGroup ι ℝ) : unitaryGroup ι ℂ :=
  ⟨(Q : Matrix ι ι ℝ).map Complex.ofReal, by
    have hQ := (mem_orthogonalGroup_iff _ _).mp Q.property
    have hconj : ((Q : Matrix ι ι ℝ).map Complex.ofReal)ᴴ =
        ((Q : Matrix ι ι ℝ)ᵀ).map Complex.ofReal := by
      ext i j; simp
    have hmul (X Y : Matrix ι ι ℝ) :
        X.map Complex.ofReal * Y.map Complex.ofReal = (X * Y).map Complex.ofReal :=
      (RingHom.mapMatrix Complex.ofRealHom).map_mul X Y |>.symm
    have hone : (1 : Matrix ι ι ℝ).map Complex.ofReal = (1 : Matrix ι ι ℂ) :=
      (RingHom.mapMatrix Complex.ofRealHom).map_one
    exact mem_unitaryGroup_iff.mpr (by rw [star_eq_conjTranspose, hconj, hmul, hQ, hone])⟩

private lemma posSemidef_map_ofReal {ι : Type*} [Finite ι] {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) : (P.map Complex.ofReal).PosSemidef := by
  cases nonempty_fintype ι
  classical
  obtain ⟨Q, d, hd, hPeq⟩ := hP.exists_orthogonal_mul_diagonal_mul_transpose
  let U : unitaryGroup ι ℂ := orthogonalToUnitaryComplex Q
  have hmap : P.map Complex.ofReal =
      (U : Matrix ι ι ℂ) * diagonal (fun i ↦ (d i : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
    have h1 := congrArg (fun M : Matrix ι ι ℝ ↦ M.map Complex.ofReal) hPeq
    have hmul (X Y : Matrix ι ι ℝ) :
        (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal :=
      (RingHom.mapMatrix Complex.ofRealHom).map_mul X Y
    rw [hmul, hmul] at h1
    rw [h1]
    congr 1
    · congr 1
      ext i j; by_cases hij : i = j <;> simp [hij]
    · ext i j; simp [U, orthogonalToUnitaryComplex]
  rw [hmap]
  exact (posSemidef_unitary_mul_diagonal_mul_conjTranspose_iff U d).mpr hd

section AbsMapOfReal

attribute [local instance] Classical.decEq

/-- Embedding a real square matrix into `ℂ` via `Complex.ofReal` commutes with `CFC.abs`. -/
theorem abs_map_ofReal {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    CFC.abs (A.map Complex.ofReal) = (CFC.abs A).map Complex.ofReal := by
  let Q : Matrix ι ι ℂ := (CFC.abs A).map Complex.ofReal
  have hQ_psd : Q.PosSemidef := posSemidef_map_ofReal (posSemidef_abs A)
  have hsq : (A.map Complex.ofReal)ᴴ * A.map Complex.ofReal = Q * Q := by
    have hmul (X Y : Matrix ι ι ℝ) :
        X.map Complex.ofReal * Y.map Complex.ofReal = (X * Y).map Complex.ofReal :=
      ((RingHom.mapMatrix Complex.ofRealHom).map_mul X Y).symm
    have hconj : (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by ext i j; simp
    have hAA : CFC.abs A * CFC.abs A = Aᵀ * A := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using abs_mul_self A
    rw [hconj, hmul, ← hAA, ← hmul]
  rw [CFC.abs, star_eq_conjTranspose, hsq]
  exact CFC.sqrt_mul_self Q hQ_psd.nonneg

end AbsMapOfReal

section Decidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma schattenNorm_diagonal_of_nonneg {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    schattenNorm p (diagonal fun i ↦ (d i : 𝕜)) = (∑ i : ι, (d i) ^ p) ^ (1 / p) := by
  let D : Matrix ι ι 𝕜 := diagonal fun i ↦ (d i : 𝕜)
  have hD_psd : D.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by simpa using hd i
  let p₀ : NNReal := ⟨p, hp.le⟩
  have hp₀ : 0 < p₀ := hp
  have hf0 : (0 : ℝ) ^ (p₀ : ℝ) = 0 := Real.zero_rpow hp.ne'
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (p₀ : ℝ)) (quasispectrum ℝ D) :=
    (Real.continuous_rpow_const hp.le).continuousOn
  have hDrpow : D ^ p = diagonal fun i ↦ (((d i) ^ p : ℝ) : 𝕜) := by
    change D ^ (p₀ : ℝ) = _
    rw [← CFC.nnrpow_eq_rpow hp₀, CFC.nnrpow_eq_cfcₙ_real D p₀ hD_psd.nonneg,
      cfcₙ_eq_cfc (p := IsSelfAdjoint) hcont hf0, show (p₀ : ℝ) = p from rfl]
    apply (toEuclideanLin (n := ι) (m := ι) (𝕜 := 𝕜)).injective
    refine (EuclideanSpace.basisFun ι 𝕜).toBasis.ext fun i ↦ ?_
    rw [OrthonormalBasis.coe_toBasis]
    have heig : D.toEuclideanLin (EuclideanSpace.basisFun ι 𝕜 i) =
        (d i : 𝕜) • EuclideanSpace.basisFun ι 𝕜 i := by
      apply WithLp.ofLp_injective 2
      ext j
      by_cases hij : j = i <;>
        simp [D, EuclideanSpace.basisFun_apply, mulVec, dotProduct, diagonal_apply,
          RCLike.real_smul_eq_coe_mul, hij]
    rw [Matrix.IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul hD_psd.isHermitian _ heig]
    apply WithLp.ofLp_injective 2
    ext j
    by_cases hij : j = i <;>
      simp [EuclideanSpace.basisFun_apply, mulVec, dotProduct, diagonal_apply,
        RCLike.real_smul_eq_coe_mul, hij]
  rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hD_psd, hDrpow, trace_diagonal, map_sum]
  simp

/-- For `0 < p`, embedding a real square matrix into `ℂ` via `Complex.ofReal` preserves its
Schatten `p`-quasinorm. -/
theorem schattenNorm_map_ofReal {p : ℝ} (hp : 0 < p) (A : Matrix ι ι ℝ) :
    schattenNorm p (A.map Complex.ofReal) = schattenNorm p A := by
  rw [← schattenNorm_abs p (A.map Complex.ofReal), abs_map_ofReal, ← schattenNorm_abs p A]
  obtain ⟨Q, d, hd, hPeq⟩ := (posSemidef_abs A).exists_orthogonal_mul_diagonal_mul_transpose
  let Uℝ : unitaryGroup ι ℝ := ⟨Q, mem_unitaryGroup_iff.mpr <| by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_orthogonalGroup_iff _ _).mp Q.property⟩
  let Uℂ : unitaryGroup ι ℂ := orthogonalToUnitaryComplex Q
  have hP_real : CFC.abs A = (Uℝ : Matrix ι ι ℝ) * diagonal d *
      ((star Uℝ : unitaryGroup ι ℝ) : Matrix ι ι ℝ) := by
    simpa [Uℝ, star_eq_conjTranspose] using hPeq
  have hP_cplx : (CFC.abs A).map Complex.ofReal = (Uℂ : Matrix ι ι ℂ) *
      diagonal (fun i ↦ (d i : ℂ)) * ((star Uℂ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) := by
    have h1 := congrArg (fun M : Matrix ι ι ℝ ↦ M.map Complex.ofReal) hPeq
    have hmul (X Y : Matrix ι ι ℝ) :
        (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal :=
      (RingHom.mapMatrix Complex.ofRealHom).map_mul X Y
    rw [hmul, hmul] at h1
    rw [h1]
    congr 1
    · congr 1
      ext i j; by_cases hij : i = j <;> simp [hij]
    · ext i j; simp [Uℂ, orthogonalToUnitaryComplex]
  have hC : schattenNorm p (diagonal fun i ↦ (d i : ℂ)) = (∑ i : ι, (d i) ^ p) ^ (1 / p) := by
    simpa only [RCLike.ofReal_eq_complex_ofReal] using
      schattenNorm_diagonal_of_nonneg (𝕜 := ℂ) hp hd
  have hR : schattenNorm p (diagonal d) = (∑ i : ι, (d i) ^ p) ^ (1 / p) := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      schattenNorm_diagonal_of_nonneg (𝕜 := ℝ) hp hd
  rw [hP_cplx, schattenNorm_mul_unitary, schattenNorm_unitary_mul,
    hP_real, schattenNorm_mul_unitary, schattenNorm_unitary_mul, hC, hR]

end Decidable

end RealToComplex

/-! ### Equiangular Unit-Vector Frames -/

section EquiangularFrames

/-- For `1 ≤ m ≤ n` and `0 ≤ s < 1`, there exist `m` unit vectors `v₁, ..., vₘ` in
`EuclideanSpace ℂ (Fin n)` with pairwise inner products `⟪v j, v k⟫_ℂ = (s : ℂ)` for `j ≠ k`. -/
theorem exists_equiangular_unit_vectors {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ v : Fin m → EuclideanSpace ℂ (Fin n),
      (∀ k, ‖v k‖ = 1) ∧ ∀ j k, j ≠ k → ⟪v j, v k⟫_ℂ = (s : ℂ) := by
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  let e : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ b ⟨k.1, k.2.trans_le hmn⟩
  have he_ortho : Orthonormal ℂ e :=
    b.orthonormal.comp (fun k : Fin m ↦ ⟨k.1, k.2.trans_le hmn⟩) fun j k h ↦
      Fin.ext (by simpa using congrArg Fin.val h)
  let a : ℝ := √(1 - s)
  let S : EuclideanSpace ℂ (Fin n) := ∑ l : Fin m, e l
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have h1ms : 0 ≤ 1 + ((m : ℝ) - 1) * s := by
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      linarith
    nlinarith
  let c : ℝ := (√(1 + ((m : ℝ) - 1) * s) - a) / (m : ℝ)
  let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ (a : ℂ) • e k + (c : ℂ) • S
  have hinner_S (k : Fin m) : ⟪e k, S⟫_ℂ = 1 := by
    simp only [S, inner_sum]
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ he_ortho.2 hlk.symm)
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp [inner_self_eq_norm_sq_to_K, he_ortho.1 k]
  have hS_inner (k : Fin m) : ⟪S, e k⟫_ℂ = 1 := by
    rw [← inner_conj_symm, hinner_S k, map_one]
  have hSS : ⟪S, S⟫_ℂ = (m : ℂ) := by
    calc ⟪S, S⟫_ℂ = ∑ l : Fin m, ⟪e l, S⟫_ℂ := by simp only [S, sum_inner]
      _ = ∑ _l : Fin m, (1 : ℂ) := Finset.sum_congr rfl fun l _ ↦ hinner_S l
      _ = (m : ℂ) := by simp
  have hac : 2 * a * c + (m : ℝ) * c ^ 2 = s := by
    have hdiff : √(1 + ((m : ℝ) - 1) * s) ^ 2 - a ^ 2 = (m : ℝ) * s := by
      rw [Real.sq_sqrt h1ms, Real.sq_sqrt h1s.le]; ring
    dsimp only [c]
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    calc 2 * a * ((√(1 + ((m : ℝ) - 1) * s) - a) / m) +
          m * ((√(1 + ((m : ℝ) - 1) * s) - a) / m) ^ 2
        = (√(1 + ((m : ℝ) - 1) * s) ^ 2 - a ^ 2) / m := by field_simp; ring
      _ = ((m : ℝ) * s) / m := by rw [hdiff]
      _ = s := mul_div_cancel_left₀ s hm_ne
  have hinner_eq (j k : Fin m) :
      ⟪v j, v k⟫_ℂ = ((if j = k then 1 else 0 : ℝ) : ℂ) * (a ^ 2 : ℝ) + (s : ℂ) := by
    dsimp only [v]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hinner_S j, hS_inner k, hSS]
    have hjk : ⟪e j, e k⟫_ℂ = if j = k then 1 else 0 := by
      split_ifs with h
      · subst h; simp [inner_self_eq_norm_sq_to_K, he_ortho.1 j]
      · exact he_ortho.2 h
    rw [hjk]
    have hacℂ : (2 * a * c + (m : ℝ) * c ^ 2 : ℂ) = (s : ℂ) := by exact_mod_cast hac
    split_ifs with h <;> simp <;>
      linear_combination hacℂ
  refine ⟨v, fun k ↦ ?_, fun j k hjk ↦ ?_⟩
  · have hk := hinner_eq k k
    simp only [↓reduceIte, Complex.ofReal_one, one_mul] at hk
    have ha2 : (a ^ 2 : ℝ) = 1 - s := Real.sq_sqrt h1s.le
    have h1 : ⟪v k, v k⟫_ℂ = 1 := by rw [hk, ← Complex.ofReal_add, ha2]; norm_num
    have hsq : ‖v k‖ ^ 2 = 1 := Complex.ofReal_injective <| by
      have hvk := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (v k)
      rw [h1] at hvk
      simpa using hvk.symm
    nlinarith [norm_nonneg (v k)]
  · simpa [hjk] using hinner_eq j k

end EquiangularFrames

end Papers.arxiv_2608_15558
