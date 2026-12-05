module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiril Bangachev, Guy Bresler, Jonathan
   Kogan, Yury Polyanskiy, "Is Dimensionality a Barrier for Retrieval Models?", arXiv:2605.23556
   (v1), https://arxiv.org/abs/2605.23556v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_23556.Defs

import PaperLib.Analysis.Approximation.BarronRidge
import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Measure.Real

/-!
# Low-Dimensional Margin Saturation via Johnson–Lindenstrauss and Maurey's Lemma

Formalization of `thm:JL`, `thm:Murrayslemma`, and `thm:main` from Bangachev, Bresler, Kogan,
and Polyanskiy ("Is Dimensionality a Barrier for Retrieval Models?", `arXiv:2605.23556v1`), proved
under standard Lean axioms:

1. `exists_matrix_johnsonLindenstrauss` and `exists_matrix_johnsonLindenstrauss_finset`: matrix
   Johnson–Lindenstrauss embedding (`32 * log n / ε ^ 2` target dimension, `n ≥ 2`) with exact
   upper bound `≤ ‖x‖ ^ 2` and lower bound `(1 - ε) * ‖x‖ ^ 2 ≤ ‖P x‖ ^ 2`, together with
   `not_exists_matrix_johnsonLindenstrauss_fin1` showing the literal `n = 1` failure.
2. `exists_empirical_avg_convexHull_le`: Maurey's empirical convex-hull approximation lemma in
   `EuclideanSpace ℝ (Fin D)`.
3. `mainDimConst`, `restrictedMargin_ge_one_sub_mul_unrestrictedMargin`, and
   `restrictedMargin_ceil_ge_one_sub_mul_unrestrictedMargin`: low-rank margin saturation
   (`thm:main`), showing margin `(1 - ε) * unrestrictedMargin A` is achieved in dimension
   `O(ε⁻⁴ * (unrestrictedMargin A)⁻² * log (min n N))` for `min n N ≥ 2`, together with
   `not_restrictedMargin_ge_one_sub_mul_unrestrictedMargin_fin1` showing the `min n N = 1` failure.
-/

public section

namespace Papers.arxiv_2605_23556

open scoped InnerProductSpace Matrix

/-! ## 1. Matrix Johnson–Lindenstrauss Lemma (`thm:JL`) -/

section JohnsonLindenstrauss

private noncomputable def matrixOfLinearMap {D d : ℕ}
    (T : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin D) ℝ :=
  fun r c ↦ (T (EuclideanSpace.single c 1)).ofLp r

private lemma toLp_mulVec_matrixOfLinearMap {D d : ℕ}
    (T : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin D)) :
    WithLp.toLp 2 (matrixOfLinearMap T *ᵥ x.ofLp) = T x := by
  have hx_eq : x = ∑ c : Fin D, x.ofLp c • EuclideanSpace.single c (1 : ℝ) := by
    ext j
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp
  have hTx : T x = ∑ c : Fin D, x.ofLp c • T (EuclideanSpace.single c 1) := by
    conv_lhs => rw [hx_eq]
    rw [map_sum]
    exact Finset.sum_congr rfl fun c _ ↦ map_smul T (x.ofLp c) _
  ext r
  rw [hTx, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, matrixOfLinearMap,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _

/-- **Johnson–Lindenstrauss Lemma (`thm:JL`, `JL.tex:5-9`)**: for `n ≥ 2` vectors in `ℝ^D` and
`ε > 0`, any dimension `d ≥ 32 * log n / ε ^ 2` admits a projection matrix `P : Matrix (Fin d)
(Fin D) ℝ` satisfying `(1 - ε) * ‖X i‖ ^ 2 ≤ ‖P (X i)‖ ^ 2 ≤ ‖X i‖ ^ 2` for all `i`. -/
theorem exists_matrix_johnsonLindenstrauss {D n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin D)) {ε : ℝ} (hε : 0 < ε) (hn : 2 ≤ n)
    (hd : 32 * Real.log (n : ℝ) / ε ^ 2 ≤ (d : ℝ)) :
    ∃ P : Matrix (Fin d) (Fin D) ℝ,
      ∀ i : Fin n,
        (1 - ε) * ‖X i‖ ^ 2 ≤ ‖WithLp.toLp 2 (P *ᵥ (X i).ofLp)‖ ^ 2 ∧
          ‖WithLp.toLp 2 (P *ᵥ (X i).ofLp)‖ ^ 2 ≤ ‖X i‖ ^ 2 := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨0, fun i ↦ ?_⟩
    have hzero : WithLp.toLp 2 ((0 : Matrix (Fin d) (Fin D) ℝ) *ᵥ (X i).ofLp) = 0 := by
      ext r; simp
    rw [hzero, norm_zero, zero_pow two_ne_zero]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hε1) (sq_nonneg _), sq_nonneg _⟩
  · have hε_lt : ε < 1 := lt_of_not_ge hε1
    by_cases hnd : n ≤ d
    · let W : Submodule ℝ (EuclideanSpace ℝ (Fin D)) := Submodule.span ℝ (Set.range X)
      have hW_fin : FiniteDimensional ℝ W :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
      have hW_comp : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
      have hW_proj : W.HasOrthogonalProjection :=
        Submodule.HasOrthogonalProjection.ofCompleteSpace W
      have hr_le : Module.finrank ℝ W ≤ d := by
        have hr_n : Module.finrank ℝ W ≤ n := by
          simpa only [Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := ℝ) X
        exact hr_n.trans hnd
      let Φ : W →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
        (castLELinearIsometry hr_le).comp (stdOrthonormalBasis ℝ W).repr.toLinearIsometry
      let T : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
        Φ.toLinearMap.comp W.orthogonalProjectionOnto.toLinearMap
      refine ⟨matrixOfLinearMap T, fun i ↦ ?_⟩
      have hXi_mem : X i ∈ W := Submodule.subset_span ⟨i, rfl⟩
      have hproj_eq : W.orthogonalProjectionOnto (X i) = ⟨X i, hXi_mem⟩ :=
        W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨X i, hXi_mem⟩
      have hnorm : ‖WithLp.toLp 2 (matrixOfLinearMap T *ᵥ (X i).ofLp)‖ = ‖X i‖ := by
        rw [toLp_mulVec_matrixOfLinearMap]
        change ‖Φ (W.orthogonalProjectionOnto (X i))‖ = ‖X i‖
        rw [hproj_eq, Φ.norm_map]
        rfl
      rw [hnorm]
      refine ⟨?_, le_rfl⟩
      nlinarith [sq_nonneg ‖X i‖]
    · have hdn : d < n := lt_of_not_ge hnd
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2_le_n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h2_le_n
      have hε_sq_lt : ε ^ 2 < 1 := by nlinarith
      have h32_lt_d : 32 * Real.log (n : ℝ) < (d : ℝ) := by
        have hnum_pos : 0 < 32 * Real.log (n : ℝ) :=
          mul_pos (by norm_num) (lt_of_lt_of_le hlog2_pos hlogn_ge)
        have hlt : 32 * Real.log (n : ℝ) < 32 * Real.log (n : ℝ) / ε ^ 2 :=
          (lt_div_iff₀ (sq_pos_of_pos hε)).mpr (by nlinarith)
        exact lt_of_lt_of_le hlt hd
      have hn_gt_eight : (8 : ℝ) < (n : ℝ) := by
        have h1 : (8 : ℝ) < 32 * Real.log 2 := by linarith [Real.log_two_gt_d9]
        have h2 : 32 * Real.log 2 ≤ 32 * Real.log (n : ℝ) := by linarith
        have hdn_real : (d : ℝ) < (n : ℝ) := by exact_mod_cast hdn
        linarith
      have hn_gt_pow : (2 : ℝ) ^ (3 : ℕ) < (n : ℝ) := by
        calc (2 : ℝ) ^ (3 : ℕ) = 8 := by norm_num
          _ < (n : ℝ) := hn_gt_eight
      have hlogn_gt : 3 * Real.log 2 < Real.log (n : ℝ) := by
        have h := Real.log_lt_log (by positivity) hn_gt_pow
        rwa [Real.log_pow, Nat.cast_ofNat] at h
      have hfour_thirds : Real.log (2 * (n : ℝ)) < (4 / 3 : ℝ) * Real.log (n : ℝ) := by
        rw [Real.log_mul (by norm_num) hn_pos.ne']
        linarith
      have hd_ge_one : 1 ≤ d := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_le_of_lt (by positivity) h32_lt_d
        exact Nat.succ_le_of_lt (Nat.cast_pos.mp hd_pos)
      let η : ℝ := ε / 2
      have hη0 : 0 < η := by dsimp [η]; linarith
      have hη_half : η < 1 / 2 := by dsimp [η]; linarith
      have hη1 : η < 1 := by linarith
      have hη_poly : ε ^ 2 / 12 ≤ η ^ 2 / 2 - η ^ 3 / 3 := by
        have hsub : 1 / 3 ≤ 1 / 2 - η / 3 := by linarith
        have hη_sq_eq : η ^ 2 = ε ^ 2 / 4 := by dsimp [η]; ring
        calc ε ^ 2 / 12 = η ^ 2 * (1 / 3) := by rw [hη_sq_eq]; ring
          _ ≤ η ^ 2 * (1 / 2 - η / 3) := mul_le_mul_of_nonneg_left hsub (sq_nonneg η)
          _ = η ^ 2 / 2 - η ^ 3 / 3 := by ring
      have hexp_arg : Real.log (2 * (n : ℝ)) < (d : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2 := by
        have hmul : (4 / 3 : ℝ) * Real.log (n : ℝ) ≤ (d : ℝ) * (ε ^ 2 / 12) / 2 := by
          have hd_mul : 32 * Real.log (n : ℝ) ≤ (d : ℝ) * ε ^ 2 :=
            (div_le_iff₀ (sq_pos_of_pos hε)).mp hd
          linarith
        have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        have hstep : (d : ℝ) * (ε ^ 2 / 12) / 2 ≤ (d : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2 := by
          gcongr
        linarith
      have hexp_lt : Real.exp (-(d : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) < (2 * (n : ℝ))⁻¹ := by
        have hneg : -(d : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2 < -Real.log (2 * (n : ℝ)) := by
          linarith
        have hlt := Real.exp_lt_exp.mpr hneg
        rwa [Real.exp_neg, Real.exp_log (by positivity)] at hlt
      let bad : Fin n → Set (Fin d → Fin D → ℝ) := fun i ↦
        {G | ‖ProbabilityTheory.gaussianProjectionLinearMap G (X i)‖ ^ 2 < (1 - η) * ‖X i‖ ^ 2 ∨
          (1 + η) * ‖X i‖ ^ 2 < ‖ProbabilityTheory.gaussianProjectionLinearMap G (X i)‖ ^ 2}
      let badAll : Set (Fin d → Fin D → ℝ) := ⋃ i : Fin n, bad i
      have hbad_lt : (ProbabilityTheory.jlGaussianMatrixMeasure d D).real badAll < 1 := by
        have hsum_le :
            (ProbabilityTheory.jlGaussianMatrixMeasure d D).real badAll ≤
              ∑ _i : Fin n, 2 * Real.exp (-(d : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) := by
          refine (MeasureTheory.measureReal_iUnion_fintype_le bad).trans ?_
          exact Finset.sum_le_sum fun i _ ↦
            ProbabilityTheory.measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le
              hd_ge_one hη0.le hη1 (X i)
        have hconst :
            (∑ _i : Fin n, 2 * Real.exp (-(d : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2)) =
              (n : ℝ) * (2 * Real.exp (-(d : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        have hlt1 :
            (n : ℝ) * (2 * Real.exp (-(d : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2)) <
              (n : ℝ) * (2 * (2 * (n : ℝ))⁻¹) := by
          gcongr
        have hone : (n : ℝ) * (2 * (2 * (n : ℝ))⁻¹) = 1 := by field_simp
        linarith
      have hne_univ : badAll ≠ Set.univ := by
        intro hEq
        rw [hEq, MeasureTheory.probReal_univ] at hbad_lt
        exact lt_irrefl 1 hbad_lt
      obtain ⟨G, hG⟩ : ∃ G : Fin d → Fin D → ℝ, G ∉ badAll := by
        by_contra h
        push Not at h
        exact hne_univ (Set.eq_univ_of_forall h)
      have hG_good : ∀ i : Fin n,
          (1 - η) * ‖X i‖ ^ 2 ≤ ‖ProbabilityTheory.gaussianProjectionLinearMap G (X i)‖ ^ 2 ∧
            ‖ProbabilityTheory.gaussianProjectionLinearMap G (X i)‖ ^ 2 ≤
              (1 + η) * ‖X i‖ ^ 2 := by
        intro i
        have hi : G ∉ bad i := fun hmem ↦ hG (Set.mem_iUnion.mpr ⟨i, hmem⟩)
        simpa [bad] using hi
      have h1η_pos : 0 < 1 + η := by linarith
      let T : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
        (1 / Real.sqrt (1 + η)) • ProbabilityTheory.gaussianProjectionLinearMap G
      refine ⟨matrixOfLinearMap T, fun i ↦ ?_⟩
      rw [toLp_mulVec_matrixOfLinearMap]
      have hnorm_sq :
          ‖T (X i)‖ ^ 2 =
            (1 + η)⁻¹ * ‖ProbabilityTheory.gaussianProjectionLinearMap G (X i)‖ ^ 2 := by
        dsimp only [T]
        rw [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
          abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr h1η_pos)), mul_pow, one_div, inv_pow,
          Real.sq_sqrt h1η_pos.le]
      rw [hnorm_sq]
      rcases hG_good i with ⟨hlo, hhi⟩
      refine ⟨?_, ?_⟩
      · have hratio : 1 - ε ≤ (1 + η)⁻¹ * (1 - η) := by
          rw [← div_eq_inv_mul, le_div_iff₀ h1η_pos]
          dsimp [η]
          nlinarith [sq_nonneg ε]
        calc (1 - ε) * ‖X i‖ ^ 2 ≤ ((1 + η)⁻¹ * (1 - η)) * ‖X i‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
          _ = (1 + η)⁻¹ * ((1 - η) * ‖X i‖ ^ 2) := by ring
          _ ≤ (1 + η)⁻¹ * ‖ProbabilityTheory.gaussianProjectionLinearMap G (X i)‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr h1η_pos.le)
      · calc (1 + η)⁻¹ * ‖ProbabilityTheory.gaussianProjectionLinearMap G (X i)‖ ^ 2
            ≤ (1 + η)⁻¹ * ((1 + η) * ‖X i‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr h1η_pos.le)
          _ = ‖X i‖ ^ 2 := by field_simp [h1η_pos.ne']

/-- Finset version of `exists_matrix_johnsonLindenstrauss`. -/
theorem exists_matrix_johnsonLindenstrauss_finset {D d : ℕ}
    (𝒮 : Finset (EuclideanSpace ℝ (Fin D))) {ε : ℝ} (hε : 0 < ε) (h𝒮 : 2 ≤ 𝒮.card)
    (hd : 32 * Real.log (𝒮.card : ℝ) / ε ^ 2 ≤ (d : ℝ)) :
    ∃ P : Matrix (Fin d) (Fin D) ℝ,
      ∀ x ∈ 𝒮,
        (1 - ε) * ‖x‖ ^ 2 ≤ ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 ∧
          ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let e := 𝒮.equivFin
  let X : Fin 𝒮.card → EuclideanSpace ℝ (Fin D) := fun i ↦ (e.symm i).1
  obtain ⟨P, hP⟩ := exists_matrix_johnsonLindenstrauss X hε h𝒮 hd
  refine ⟨P, fun x hx ↦ ?_⟩
  have h := hP (e ⟨x, hx⟩)
  simpa [X] using h

/-- **Counterexample to literal `thm:JL` (`JL.tex:5-9`) at `n = 1`**: for `D = 1`, the `1`-point
family `X = ![EuclideanSpace.single 0 1]`, and `ε = 1 / 2`, the literal dimension bound gives
`d = ⌈32 * Real.log 1 / ε ^ 2⌉ = 0`, where every `0 × 1` matrix maps `X 0` to `0` and fails
`(1 - ε) * ‖X 0‖ ^ 2 ≤ ‖P (X 0)‖ ^ 2`. -/
theorem not_exists_matrix_johnsonLindenstrauss_fin1 :
    let X : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    let ε : ℝ := 1 / 2
    let d : ℕ := Nat.ceil (32 * Real.log (1 : ℝ) / ε ^ 2)
    0 < ε ∧
      32 * Real.log (1 : ℝ) / ε ^ 2 ≤ (d : ℝ) ∧
      ¬ ∃ P : Matrix (Fin d) (Fin 1) ℝ,
          ∀ i : Fin 1,
            (1 - ε) * ‖X i‖ ^ 2 ≤ ‖WithLp.toLp 2 (P *ᵥ (X i).ofLp)‖ ^ 2 ∧
              ‖WithLp.toLp 2 (P *ᵥ (X i).ofLp)‖ ^ 2 ≤ ‖X i‖ ^ 2 := by
  dsimp only
  have hd0 : Nat.ceil (32 * Real.log (1 : ℝ) / (1 / 2 : ℝ) ^ 2) = 0 := by simp
  refine ⟨by norm_num, by rw [hd0]; simp, ?_⟩
  rintro ⟨P, hP⟩
  have h0 := (hP 0).1
  have hnormX : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 :=
    EuclideanSpace.orthonormal_single.1 0
  have hzero : WithLp.toLp 2 (P *ᵥ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp) = 0 := by
    ext r
    exact Fin.elim0 (hd0 ▸ r)
  rw [hnormX, hzero, norm_zero] at h0
  norm_num at h0

end JohnsonLindenstrauss

/-! ## 2. Maurey's Empirical Convex-Hull Lemma (`thm:Murrayslemma`) -/

section MaureysLemma

/-- **Maurey's Lemma (`thm:Murrayslemma`, `JL.tex:10-16`)**: any `x ∈ convexHull ℝ (Set.range Y)`
with `∀ i, ‖Y i‖ ≤ 1` lies within distance `1 / √T` of a `T`-term empirical average of `Y`. -/
theorem exists_empirical_avg_convexHull_le {D n : ℕ}
    (Y : Fin n → EuclideanSpace ℝ (Fin D)) (hY : ∀ i, ‖Y i‖ ≤ 1)
    {x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ convexHull ℝ (Set.range Y))
    {T : ℕ} (hT : 0 < T) :
    ∃ idx : Fin T → Fin n,
      ‖x - (T : ℝ)⁻¹ • ∑ j : Fin T, Y (idx j)‖ ≤ 1 / Real.sqrt (T : ℝ) := by
  have hbd : ∀ g ∈ Set.range Y, ‖g‖ ≤ 1 := by
    rintro g ⟨i, rfl⟩
    exact hY i
  obtain ⟨g, hg_mem, hg_dist⟩ :=
    InnerProductSpace.exists_avg_dist_le_div_sqrt_of_mem_convexHull hbd hx hT
  choose idx hidx using fun j : Fin T ↦ hg_mem j
  refine ⟨idx, ?_⟩
  simpa only [hidx] using hg_dist

end MaureysLemma

/-! ## 3. Low-Rank Margin Saturation (`thm:main`) -/

section MainTheorem

/-- Constant `C_ε = 2048 * ε ^ (-4 : ℤ)` in the dimension bound of `thm:main`. -/
noncomputable def mainDimConst (ε : ℝ) : ℝ := 2048 * ε ^ (-4 : ℤ)

/-- Definitional unfolding of `mainDimConst`. -/
theorem mainDimConst_def (ε : ℝ) : mainDimConst ε = 2048 * ε ^ (-4 : ℤ) := by rfl

/-- Positivity of `mainDimConst ε` for `0 < ε`. -/
theorem mainDimConst_pos {ε : ℝ} (hε : 0 < ε) : 0 < mainDimConst ε := by
  rw [mainDimConst_def]
  positivity

/-- Asymptotic `O(ε⁻⁴)` bound for `mainDimConst`. -/
theorem exists_mainDimConst_le :
    ∃ C₀ > (0 : ℝ), ∀ ε > (0 : ℝ), mainDimConst ε ≤ C₀ * ε ^ (-4 : ℤ) :=
  ⟨2048, by norm_num, fun ε _ ↦ (mainDimConst_def ε).le⟩

private noncomputable def mulVecLinearMap {D d : ℕ} (P : Matrix (Fin d) (Fin D) ℝ) :
    EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (P *ᵥ x.ofLp)
  map_add' x y := by ext r; simp [Matrix.mulVec_add]
  map_smul' c x := by ext r; simp [Matrix.mulVec_smul]

private lemma restrictedMargin_ge_one_sub_mul_unrestrictedMargin_of_le {N n d : ℕ}
    {A : Matrix (Fin N) (Fin n) ℝ} (hn2 : 2 ≤ n) (hnN : n ≤ N) (hA : IsBinaryMatrix A)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hd : mainDimConst ε * (unrestrictedMargin A)⁻¹ ^ 2 * Real.log (n : ℝ) ≤ (d : ℝ)) :
    (1 - ε) * unrestrictedMargin A ≤ restrictedMargin d A := by
  have hN1 : 1 ≤ N := by omega
  have hn1 : 1 ≤ n := by omega
  set m : ℝ := unrestrictedMargin A
  have hm_pos : 0 < m := unrestrictedMargin_pos hN1 hn1 hA
  have hm_le : m ≤ 1 := unrestrictedMargin_le_one hN1 hn1 hA
  have hUV_ex := exists_isMarginEmbedding_unrestrictedMargin hN1 hn1 hA
  rw [hasMarginEmbedding_iff] at hUV_ex
  rcases hUV_ex with ⟨U, V, hUV⟩
  have hUV_props := (isMarginEmbedding_iff A m 0 U V).mp hUV
  have hA_props := (isBinaryMatrix_iff A).mp hA
  let x_T : ℝ := 4 / (m ^ 2 * ε ^ 2)
  have hxT_gt4 : 4 < x_T := by
    have hme_pos : 0 < m ^ 2 * ε ^ 2 := by positivity
    have hm_sq : m ^ 2 ≤ 1 := by nlinarith
    have hε_sq : ε ^ 2 < 1 := by nlinarith
    have hme_lt1 : m ^ 2 * ε ^ 2 < 1 := by nlinarith
    dsimp [x_T]
    rw [lt_div_iff₀ hme_pos]
    linarith
  let T : ℕ := Nat.ceil x_T
  have hT_pos : 0 < T := Nat.ceil_pos.mpr (by linarith)
  have hT_ge : x_T ≤ (T : ℝ) := Nat.le_ceil x_T
  have hT_le : (T : ℝ) ≤ 2 * x_T := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ x_T)
    linarith
  have hinv_sqrt_T : 1 / Real.sqrt (T : ℝ) ≤ m * ε / 2 := by
    have hme_pos : 0 < m * ε := mul_pos hm_pos hε
    have hsq : 4 / (m * ε) ^ 2 ≤ (T : ℝ) := by
      calc 4 / (m * ε) ^ 2 = x_T := by dsimp [x_T]; ring
        _ ≤ (T : ℝ) := hT_ge
    have hsqrt_ge : 2 / (m * ε) ≤ Real.sqrt (T : ℝ) := by
      have h := Real.sqrt_le_sqrt hsq
      have heq : Real.sqrt (4 / (m * ε) ^ 2) = 2 / (m * ε) := by
        rw [show (4 : ℝ) / (m * ε) ^ 2 = (2 / (m * ε)) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      linarith
    have h1 : 1 / Real.sqrt (T : ℝ) ≤ 1 / (2 / (m * ε)) :=
      one_div_le_one_div_of_le (by positivity) hsqrt_ge
    have h2 : 1 / (2 / (m * ε)) = m * ε / 2 := by simp [div_eq_mul_inv, mul_comm]
    linarith
  let mkAvg : (Fin T → Bool × Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun f ↦ (T : ℝ)⁻¹ • ∑ ℓ : Fin T, (if (f ℓ).1 then (1 : ℝ) else -1) • V (f ℓ).2
  let 𝒲 : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image mkAvg
  let i0 : Fin n := ⟨0, by omega⟩
  have hmk_true : ∀ i : Fin n, mkAvg (fun _ ↦ (true, i)) = V i := fun i ↦ by
    dsimp [mkAvg]
    simp only [one_smul, Finset.sum_const, Finset.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hT_pos.ne')]
  have hmk_false : ∀ i : Fin n, mkAvg (fun _ ↦ (false, i)) = -V i := fun i ↦ by
    dsimp [mkAvg]
    simp only [neg_smul, one_smul, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_fin, smul_neg]
    rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hT_pos.ne')]
  have hV0_mem : V i0 ∈ 𝒲 :=
    Finset.mem_image.mpr ⟨fun _ ↦ (true, i0), Finset.mem_univ _, hmk_true i0⟩
  have hnegV0_mem : -V i0 ∈ 𝒲 :=
    Finset.mem_image.mpr ⟨fun _ ↦ (false, i0), Finset.mem_univ _, hmk_false i0⟩
  have hV0_ne : V i0 ≠ -V i0 := by
    intro h
    have hzero : (2 : ℝ) • V i0 = 0 := by
      calc (2 : ℝ) • V i0 = V i0 + V i0 := two_smul ℝ (V i0)
        _ = V i0 - (-V i0) := by rw [sub_neg_eq_add]
        _ = V i0 - V i0 := by rw [← h]
        _ = 0 := sub_self _
    have hnorm := congrArg norm hzero
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hUV_props.2.2.1 i0, mul_one,
      norm_zero] at hnorm
    norm_num at hnorm
  have h𝒲_card_ge : 2 ≤ 𝒲.card := by
    have hsub : ({V i0, -V i0} : Finset (EuclideanSpace ℝ (Fin n))) ⊆ 𝒲 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpair : ({V i0, -V i0} : Finset (EuclideanSpace ℝ (Fin n))).card = 2 :=
      Finset.card_pair hV0_ne
    linarith [Finset.card_le_card hsub]
  have h𝒲_card_le : 𝒲.card ≤ (2 * n) ^ T := by
    refine Finset.card_image_le.trans_eq ?_
    simp [Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]
  let ε' : ℝ := ε - ε ^ 2 / 4
  have hε'_pos : 0 < ε' := by dsimp [ε']; nlinarith
  have hε'_sq_ge : (9 / 16 : ℝ) * ε ^ 2 ≤ ε' ^ 2 := by
    have hlin : (3 / 4 : ℝ) * ε ≤ ε' := by dsimp [ε']; nlinarith
    have hpow := pow_le_pow_left₀ (by positivity) hlin 2
    linarith
  have h1_sub_ε' : 1 - ε' = (1 - ε / 2) ^ 2 := by dsimp [ε']; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog_𝒲 : Real.log (𝒲.card : ℝ) ≤ (T : ℝ) * (2 * Real.log (n : ℝ)) := by
    have hle1 : (𝒲.card : ℝ) ≤ ((2 * n : ℝ) ^ T) := by exact_mod_cast h𝒲_card_le
    have h𝒲_pos : (0 : ℝ) < (𝒲.card : ℝ) := by exact_mod_cast (by omega : 0 < 𝒲.card)
    have hlog1 : Real.log (𝒲.card : ℝ) ≤ (T : ℝ) * Real.log (2 * (n : ℝ)) := by
      calc Real.log (𝒲.card : ℝ) ≤ Real.log ((2 * (n : ℝ)) ^ T) := Real.log_le_log h𝒲_pos hle1
        _ = (T : ℝ) * Real.log (2 * (n : ℝ)) := Real.log_pow _ _
    have h2n_le : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith
    have hlog2n : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      calc Real.log (2 * (n : ℝ)) ≤ Real.log ((n : ℝ) ^ (2 : ℕ)) :=
            Real.log_le_log (by positivity) h2n_le
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow, Nat.cast_ofNat]
    calc Real.log (𝒲.card : ℝ) ≤ (T : ℝ) * Real.log (2 * (n : ℝ)) := hlog1
      _ ≤ (T : ℝ) * (2 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog2n (Nat.cast_nonneg T)
  have hdim_jl : 32 * Real.log (𝒲.card : ℝ) / ε' ^ 2 ≤ (d : ℝ) := by
    have hε'_sq_pos : 0 < ε' ^ 2 := sq_pos_of_pos hε'_pos
    have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h1 : 32 * Real.log (𝒲.card : ℝ) / ε' ^ 2 ≤
        32 * ((T : ℝ) * (2 * Real.log (n : ℝ))) / ((9 / 16 : ℝ) * ε ^ 2) := by
      gcongr
    have h2 : 32 * ((T : ℝ) * (2 * Real.log (n : ℝ))) / ((9 / 16 : ℝ) * ε ^ 2) ≤
        32 * ((2 * x_T) * (2 * Real.log (n : ℝ))) / ((9 / 16 : ℝ) * ε ^ 2) := by
      gcongr
    have h3 : 32 * ((2 * x_T) * (2 * Real.log (n : ℝ))) / ((9 / 16 : ℝ) * ε ^ 2) =
        (512 / (9 / 16 : ℝ)) * (m⁻¹ ^ 2 * ε ^ (-4 : ℤ) * Real.log (n : ℝ)) := by
      dsimp [x_T]
      rw [show ε ^ (-4 : ℤ) = (ε ^ 4)⁻¹ by simp [zpow_neg], inv_pow]
      ring
    have hconst_le : (512 / (9 / 16 : ℝ)) ≤ 2048 := by norm_num
    have h4 : (512 / (9 / 16 : ℝ)) * (m⁻¹ ^ 2 * ε ^ (-4 : ℤ) * Real.log (n : ℝ)) ≤
        mainDimConst ε * m⁻¹ ^ 2 * Real.log (n : ℝ) := by
      rw [mainDimConst_def]
      have hmε_nonneg : 0 ≤ m⁻¹ ^ 2 * ε ^ (-4 : ℤ) * Real.log (n : ℝ) := by positivity
      calc (512 / (9 / 16 : ℝ)) * (m⁻¹ ^ 2 * ε ^ (-4 : ℤ) * Real.log (n : ℝ))
          ≤ 2048 * (m⁻¹ ^ 2 * ε ^ (-4 : ℤ) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hconst_le hmε_nonneg
        _ = (2048 * ε ^ (-4 : ℤ)) * m⁻¹ ^ 2 * Real.log (n : ℝ) := by ring
    linarith
  obtain ⟨P, hP⟩ := exists_matrix_johnsonLindenstrauss_finset 𝒲 hε'_pos h𝒲_card_ge hdim_jl
  let proj := mulVecLinearMap P
  have hproj_norm : ∀ x ∈ 𝒲, (1 - ε / 2) * ‖x‖ ≤ ‖proj x‖ ∧ ‖proj x‖ ≤ ‖x‖ := by
    intro x hx
    rcases hP x hx with ⟨hlo, hhi⟩
    have hlo' : ((1 - ε / 2) * ‖x‖) ^ 2 ≤ ‖proj x‖ ^ 2 := by
      rw [mul_pow, ← h1_sub_ε']
      exact hlo
    have hhi' : ‖proj x‖ ^ 2 ≤ ‖x‖ ^ 2 := hhi
    have hsqrt_lo := Real.sqrt_le_sqrt hlo'
    have hsqrt_hi := Real.sqrt_le_sqrt hhi'
    rw [Real.sqrt_sq (mul_nonneg (by linarith) (norm_nonneg x)),
      Real.sqrt_sq (norm_nonneg (proj x))] at hsqrt_lo
    rw [Real.sqrt_sq (norm_nonneg (proj x)), Real.sqrt_sq (norm_nonneg x)] at hsqrt_hi
    exact ⟨hsqrt_lo, hsqrt_hi⟩
  let Vtilde : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ proj (V i)
  have hVi_mem : ∀ i : Fin n, V i ∈ 𝒲 := fun i ↦
    Finset.mem_image.mpr ⟨fun _ ↦ (true, i), Finset.mem_univ _, hmk_true i⟩
  have hVtilde_bounds : ∀ i : Fin n, 1 - ε / 2 ≤ ‖Vtilde i‖ ∧ ‖Vtilde i‖ ≤ 1 := fun i ↦ by
    have h := hproj_norm (V i) (hVi_mem i)
    rwa [hUV_props.2.2.1 i, mul_one] at h
  have hVtilde_pos : ∀ i : Fin n, 0 < ‖Vtilde i‖ := fun i ↦ by
    linarith [(hVtilde_bounds i).1]
  let V' : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ ‖Vtilde i‖⁻¹ • Vtilde i
  have hV'_norm : ∀ i : Fin n, ‖V' i‖ = 1 := fun i ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (hVtilde_pos i).ne']
  have hU'_exists : ∀ j : Fin N,
      ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
        ∀ i : Fin n, (entrySign A j i = 1 → (1 - ε) * m ≤ ⟪u, Vtilde i⟫_ℝ) ∧
          (entrySign A j i = -1 → ⟪u, Vtilde i⟫_ℝ ≤ -((1 - ε) * m)) := by
    intro j
    refine exists_unit_inner_ge_of_convexHull_norm_ge hn1 Vtilde (entrySign A j)
      (entrySign_eq_one_or_neg_one A j) (mul_pos (by linarith) hm_pos) ?_
    intro xtilde hxtilde
    let Y : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ entrySign A j i • Vtilde i
    have hY_norm : ∀ i, ‖Y i‖ ≤ 1 := fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_entrySign, one_mul]
      exact (hVtilde_bounds i).2
    obtain ⟨idx, hidx_dist⟩ := exists_empirical_avg_convexHull_le Y hY_norm hxtilde hT_pos
    let f_idx : Fin T → Bool × Fin n := fun ℓ ↦ (decide (A j (idx ℓ) = 1), idx ℓ)
    have havg_eq : (T : ℝ)⁻¹ • ∑ ℓ : Fin T, Y (idx ℓ) = proj (mkAvg f_idx) := by
      dsimp only [Y, Vtilde, mkAvg, f_idx]
      rw [map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [map_smul]
      congr 1
      by_cases h1 : A j (idx ℓ) = 1
      · simp [h1]
      · have h0 : A j (idx ℓ) = 0 := (hA_props j (idx ℓ)).resolve_right h1
        simp [h1, entrySign_of_eq_zero h0]
    have hmkAvg_mem_𝒲 : mkAvg f_idx ∈ 𝒲 :=
      Finset.mem_image.mpr ⟨f_idx, Finset.mem_univ _, rfl⟩
    have hmkAvg_mem_hull :
        mkAvg f_idx ∈ convexHull ℝ (Set.range fun i ↦ entrySign A j i • V i) := by
      let w : Fin T → ℝ := fun _ ↦ (T : ℝ)⁻¹
      have hws : ∑ _ℓ : Fin T, w _ℓ = 1 := by
        simp [w, Finset.sum_const, nsmul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hT_pos.ne' : (T : ℝ) ≠ 0)]
      have hcm : Finset.univ.centerMass w (fun ℓ ↦ entrySign A j (idx ℓ) • V (idx ℓ)) =
          mkAvg f_idx := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hws]
        dsimp [w, mkAvg, f_idx]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        by_cases h1 : A j (idx ℓ) = 1
        · simp [h1]
        · have h0 : A j (idx ℓ) = 0 := (hA_props j (idx ℓ)).resolve_right h1
          simp [h1, entrySign_of_eq_zero h0]
      rw [← hcm]
      refine Finset.centerMass_mem_convexHull Finset.univ
        (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg T)) (by linarith) fun ℓ _ ↦ ⟨idx ℓ, rfl⟩
    have hmkAvg_norm : m ≤ ‖mkAvg f_idx‖ :=
      norm_ge_of_mem_convexHull_signed V (entrySign A j)
        (entrySign_eq_one_or_neg_one A j) (hUV_props.2.1 j)
        (fun i ↦ ⟨fun h1 ↦ by
            have := hUV.entrySign_mul_inner_ge hA j i
            rwa [h1, one_mul] at this,
          fun hm1 ↦ by
            have := hUV.entrySign_mul_inner_ge hA j i
            rw [hm1] at this
            linarith⟩)
        hmkAvg_mem_hull
    have hproj_ge : (1 - ε / 2) * m ≤ ‖proj (mkAvg f_idx)‖ :=
      calc (1 - ε / 2) * m ≤ (1 - ε / 2) * ‖mkAvg f_idx‖ :=
            mul_le_mul_of_nonneg_left hmkAvg_norm (by linarith)
        _ ≤ ‖proj (mkAvg f_idx)‖ := (hproj_norm (mkAvg f_idx) hmkAvg_mem_𝒲).1
    have htri : ‖proj (mkAvg f_idx)‖ ≤ ‖xtilde - proj (mkAvg f_idx)‖ + ‖xtilde‖ := by
      calc ‖proj (mkAvg f_idx)‖ = ‖xtilde - (xtilde - proj (mkAvg f_idx))‖ := by
            rw [sub_sub_cancel]
        _ ≤ ‖xtilde‖ + ‖xtilde - proj (mkAvg f_idx)‖ := norm_sub_le _ _
        _ = ‖xtilde - proj (mkAvg f_idx)‖ + ‖xtilde‖ := add_comm _ _
    have hdist_le : ‖xtilde - proj (mkAvg f_idx)‖ ≤ m * ε / 2 := by
      rw [← havg_eq]
      exact hidx_dist.trans hinv_sqrt_T
    linarith
  choose U' hU'_norm hU'_sep using hU'_exists
  refine le_restrictedMargin_of_hasMarginEmbedding hN1 hn1 hA ?_
  rw [hasMarginEmbedding_iff]
  refine ⟨U', V', (isMarginEmbedding_zero_iff_entrySign hA U' V').2
      ⟨mul_nonneg (by linarith) hm_pos.le, hU'_norm, hV'_norm, fun j i ↦ ?_⟩⟩
  have hinv_ge : 1 ≤ ‖Vtilde i‖⁻¹ := (one_le_inv₀ (hVtilde_pos i)).mpr (hVtilde_bounds i).2
  have hinn : ⟪U' j, V' i⟫_ℝ = ‖Vtilde i‖⁻¹ * ⟪U' j, Vtilde i⟫_ℝ := by
    dsimp [V']; rw [real_inner_smul_right]
  have hsign_tilde : (1 - ε) * m ≤ entrySign A j i * ⟪U' j, Vtilde i⟫_ℝ := by
    rcases entrySign_eq_one_or_neg_one A j i with h1 | hm1
    · rw [h1, one_mul]; exact (hU'_sep j i).1 h1
    · rw [hm1]; linarith [(hU'_sep j i).2 hm1]
  rw [hinn, show entrySign A j i * (‖Vtilde i‖⁻¹ * ⟪U' j, Vtilde i⟫_ℝ) =
      ‖Vtilde i‖⁻¹ * (entrySign A j i * ⟪U' j, Vtilde i⟫_ℝ) by ring]
  calc (1 - ε) * m = 1 * ((1 - ε) * m) := (one_mul _).symm
    _ ≤ ‖Vtilde i‖⁻¹ * ((1 - ε) * m) :=
        mul_le_mul_of_nonneg_right hinv_ge (mul_nonneg (by linarith) hm_pos.le)
    _ ≤ ‖Vtilde i‖⁻¹ * (entrySign A j i * ⟪U' j, Vtilde i⟫_ℝ) :=
        mul_le_mul_of_nonneg_left hsign_tilde (inv_nonneg.mpr (hVtilde_pos i).le)

/-- **Main Theorem (`thm:main`, `Introduction.tex:215-222`, `JL.tex:18-62`)**: for every binary
matrix `A ∈ {0, 1}^{N × n}` with `min n N ≥ 2` and every `ε > 0`, margin
`(1 - ε) * unrestrictedMargin A` is already attained in dimension
`d ≥ mainDimConst ε * (unrestrictedMargin A)⁻¹ ^ 2 * Real.log (min n N)`. -/
theorem restrictedMargin_ge_one_sub_mul_unrestrictedMargin {N n d : ℕ}
    {A : Matrix (Fin N) (Fin n) ℝ} (hmin : 2 ≤ min n N) (hA : IsBinaryMatrix A)
    {ε : ℝ} (hε : 0 < ε)
    (hd : mainDimConst ε * (unrestrictedMargin A)⁻¹ ^ 2 * Real.log (min n N : ℝ) ≤ (d : ℝ)) :
    (1 - ε) * unrestrictedMargin A ≤ restrictedMargin d A := by
  have hn1 : 1 ≤ n := by omega
  have hN1 : 1 ≤ N := by omega
  by_cases hε1 : 1 ≤ ε
  · have hm_nonneg : 0 ≤ unrestrictedMargin A := (unrestrictedMargin_pos hN1 hn1 hA).le
    have hle0 : (1 - ε) * unrestrictedMargin A ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hε1) hm_nonneg
    exact hle0.trans (restrictedMargin_nonneg A)
  · have hε_lt : ε < 1 := lt_of_not_ge hε1
    by_cases hnN : n ≤ N
    · have hmin_eq : min n N = n := min_eq_left hnN
      have hmin_eq_r : min (n : ℝ) (N : ℝ) = (n : ℝ) := min_eq_left (by exact_mod_cast hnN)
      rw [hmin_eq] at hmin
      rw [hmin_eq_r] at hd
      exact restrictedMargin_ge_one_sub_mul_unrestrictedMargin_of_le hmin hnN hA hε hε_lt hd
    · have hNn : N ≤ n := (lt_of_not_ge hnN).le
      have hmin_eq : min n N = N := min_eq_right hNn
      have hmin_eq_r : min (n : ℝ) (N : ℝ) = (N : ℝ) := min_eq_right (by exact_mod_cast hNn)
      rw [hmin_eq] at hmin
      rw [hmin_eq_r] at hd
      rw [← unrestrictedMargin_transpose hN1 hn1 hA] at hd ⊢
      rw [← restrictedMargin_transpose hN1 hn1 hA]
      exact restrictedMargin_ge_one_sub_mul_unrestrictedMargin_of_le
        hmin hNn hA.transpose hε hε_lt hd

/-- `Nat.ceil` corollary of `restrictedMargin_ge_one_sub_mul_unrestrictedMargin`. -/
theorem restrictedMargin_ceil_ge_one_sub_mul_unrestrictedMargin {N n : ℕ}
    {A : Matrix (Fin N) (Fin n) ℝ} (hmin : 2 ≤ min n N) (hA : IsBinaryMatrix A)
    {ε : ℝ} (hε : 0 < ε) :
    (1 - ε) * unrestrictedMargin A ≤
      restrictedMargin
        (Nat.ceil
          (mainDimConst ε * (unrestrictedMargin A)⁻¹ ^ 2 * Real.log (min n N : ℝ))) A :=
  restrictedMargin_ge_one_sub_mul_unrestrictedMargin hmin hA hε (Nat.le_ceil _)

/-- **Counterexample to literal `thm:main` (`Introduction.tex:215-222`) at `min n N = 1`**: for
`N = n = 1`, `A = (1 : Matrix (Fin 1) (Fin 1) ℝ)`, `ε = 1 / 2`, and every constant `Cε : ℝ`,
`Real.log (min 1 1) = 0` collapses the literal dimension formula to `d = 0`, where
`restrictedMargin 0 A = 0 < (1 - ε) * unrestrictedMargin A = 1 / 2`. -/
theorem not_restrictedMargin_ge_one_sub_mul_unrestrictedMargin_fin1 :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ε : ℝ := 1 / 2
    IsBinaryMatrix A ∧
      0 < ε ∧
      unrestrictedMargin A = 1 ∧
      ∀ Cε : ℝ,
        let d : ℕ :=
          Nat.ceil (Cε * (unrestrictedMargin A)⁻¹ ^ 2 * Real.log (min 1 1 : ℝ))
        Cε * (unrestrictedMargin A)⁻¹ ^ 2 * Real.log (min 1 1 : ℝ) ≤ (d : ℝ) ∧
          ¬ ((1 - ε) * unrestrictedMargin A ≤ restrictedMargin d A) := by
  dsimp only
  have hbin : IsBinaryMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) := isBinaryMatrix_one 1
  have hum : unrestrictedMargin (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    apply le_antisymm (unrestrictedMargin_le_one le_rfl le_rfl hbin)
    have hlow := inv_sqrt_le_restrictedMargin le_rfl le_rfl hbin
    rw [← unrestrictedMargin_eq_restrictedMargin le_rfl le_rfl hbin] at hlow
    simpa using hlow
  have hrm0 : restrictedMargin 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    rw [restrictedMargin_def]
    have hempty : {m : ℝ | HasMarginEmbedding 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) m 0} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        hasMarginEmbedding_iff, isMarginEmbedding_iff]
      rintro ⟨U, _, _, hU, _⟩
      have hnorm := hU 0
      rw [Subsingleton.elim (U 0) 0, norm_zero] at hnorm
      norm_num at hnorm
    rw [hempty, Real.sSup_empty]
  refine ⟨hbin, by norm_num, hum, fun Cε ↦ ?_⟩
  have hlog0 : Real.log (min 1 1 : ℝ) = 0 := by simp
  have hd0 :
      Nat.ceil (Cε * (unrestrictedMargin (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ ^ 2 *
        Real.log (min 1 1 : ℝ)) = 0 := by
    simp
  refine ⟨?_, ?_⟩
  · rw [hd0, hlog0]; simp
  · rw [hd0, hum, hrm0]
    norm_num

end MainTheorem

end Papers.arxiv_2605_23556
