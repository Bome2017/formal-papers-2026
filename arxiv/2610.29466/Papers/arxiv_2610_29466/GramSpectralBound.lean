module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neophytos Charalambides, Mert Pilanci,
   Alfred O. Hero, "Approximate Matrix Multiplication through Joint Leverage Score Sampling",
   arXiv:2610.29466 (v1), https://arxiv.org/abs/2610.29466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29466.RademacherMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Gram Spectral-Norm Concentration for `CR-MM`

This module establishes, under standard Lean axioms, the Rademacher moment bootstrap and
spectral-norm tail bound `sp_bd_thm` (`\label{sp_bd_thm}`, `\eqref{samples_AAt}`, `\eqref{bd_AAt}`)
for approximating the Gram product `Aᵀ * A` via `CR-MM` row-norm subsampling from Section 2.1 of
Charalambides, Pilanci, and Hero (`arXiv:2610.29466v1`), together with the sample-complexity
comparison inequality `samples_AAt_lower_bound` and a concrete rank-2 non-vacuity witness
`sp_bd_thm_nonvacuous_witness`.

## Main declarations

- `Papers.arxiv_2610_29466.samples_AAt_lower_bound`: sample-complexity lower bound
  `(4 / ε^2) * log (4 / (ε^2 * √δ)) ≤ (96 * ‖A‖_F^2 / ε^2) * log (96 * ‖A‖_F^2 / (ε^2 * √δ))`
  from `\eqref{samples_AAt}` whenever `1 / 24 ≤ frobeniusNormSq A`, `ε ∈ (0, 1)`, and `δ ∈ (0, 1]`.
- `Papers.arxiv_2610_29466.sp_bd_thm`: spectral-norm concentration bound
  `1 - δ ≤ P[‖Aᵀ * A - crEstimator A A p ω‖ ≤ ε]` (`\label{sp_bd_thm}`, `\eqref{bd_AAt}`).
- `Papers.arxiv_2610_29466.sp_bd_thm_nonvacuous_witness`: explicit rank-2 matrix on
  `Fin 8192 × Fin 2` jointly satisfying `‖A‖ ≤ 1`, `1 / 24 ≤ frobeniusNormSq A`, `r ≤ N`, and the
  sample-complexity condition of `sp_bd_thm` at `ε = 1 / 2`, `δ = 1 / 4`.

## Source correspondence

- `latex_version.tex`, Section 2.1, Theorem `\label{sp_bd_thm}`,
  `\eqref{samples_AAt}`, `\eqref{bd_AAt}` (lines 358–372).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_29466

open Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder

section SpectralBound

private lemma sp_bd_numeric_ineq {X r : ℝ} {δ ε : ℝ} (hX : 1 / 24 ≤ X) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hr : (96 * X / ε ^ 2) * Real.log (96 * X / (ε ^ 2 * Real.sqrt δ)) ≤ r) :
    let k : ℕ := Nat.floor (Real.log (r / δ)) + 1
    let αsq : ℝ := (((2 * k + 1 : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ))) * Real.exp 1 *
      (r ^ (1 / (k : ℝ))) * (X / r)
    let u0 : ℝ := ε * δ ^ (1 / (2 * (k : ℝ)))
    2 ≤ k ∧ αsq * (1 + u0) ≤ u0 ^ 2 := by
  intro k αsq u0
  set A0 : ℝ := 96 * X / ε ^ 2
  have hA0_ge4 : 4 ≤ A0 := by
    have h1 : 4 ≤ 96 * X := by linarith
    have h2 : ε ^ 2 < 1 := by nlinarith
    rw [show A0 = 96 * X / ε ^ 2 from rfl, le_div_iff₀ (sq_pos_of_pos hε0)]
    nlinarith
  have hA0_pos : 0 < A0 := by linarith
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlogA0 : 2 * Real.log 2 ≤ Real.log A0 := by
    rw [← hlog4]
    exact Real.log_le_log (by norm_num) hA0_ge4
  have hsqd_lt1 : Real.sqrt δ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith)
  have hsqd_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hr_ge5 : 5 < r := by
    have h1 : 4 < A0 / Real.sqrt δ := by rw [lt_div_iff₀ hsqd_pos]; nlinarith
    have hlog_ge : Real.log 4 < Real.log (A0 / Real.sqrt δ) := Real.log_lt_log (by norm_num) h1
    have harg : 96 * X / (ε ^ 2 * Real.sqrt δ) = A0 / Real.sqrt δ := by simp only [A0]; ring
    rw [harg] at hr
    have hr1 : 4 * Real.log 4 < r := by
      nlinarith [mul_le_mul_of_nonneg_left hlog_ge.le hA0_pos.le]
    linarith [hlog4, hlog2_gt]
  have hr_pos : 0 < r := by linarith
  have hexp1_lt : Real.exp 1 < 2.7183 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog_rd_gt1 : 1 < Real.log (r / δ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by rw [lt_div_iff₀ hδ0]; nlinarith [hexp1_lt])
  have hk_ge2 : 2 ≤ k := by
    have h1 : 1 ≤ Nat.floor (Real.log (r / δ)) := Nat.le_floor (by exact_mod_cast hlog_rd_gt1.le)
    omega
  refine ⟨hk_ge2, ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk_ge_log : Real.log (r / δ) ≤ k := by
    have h1 := (Nat.lt_floor_add_one (Real.log (r / δ))).le
    simpa [k] using h1
  have hk_le_log1 : (k : ℝ) ≤ Real.log (r / δ) + 1 := by
    have hfl : (Nat.floor (Real.log (r / δ)) : ℝ) ≤ Real.log (r / δ) :=
      Nat.floor_le (by linarith)
    push_cast [k]
    linarith
  have hrd_rpow : (r / δ) ^ (1 / (k : ℝ)) ≤ Real.exp 1 := by
    rw [← Real.exp_log (div_pos hr_pos hδ0), ← Real.exp_mul, Real.exp_le_exp, mul_one_div]
    exact (div_le_one hk_pos).mpr hk_ge_log
  have hu0_pos : 0 < u0 := mul_pos hε0 (Real.rpow_pos_of_pos hδ0 _)
  have harg : 96 * X / (ε ^ 2 * Real.sqrt δ) = A0 / Real.sqrt δ := by simp only [A0]; ring
  have h1_u0 : u0 < 1 := by
    have hδ_le1 : δ ^ (1 / (2 * (k : ℝ))) ≤ 1 := Real.rpow_le_one hδ0.le hδ1.le (by positivity)
    nlinarith
  have h_u0_sq : u0 ^ 2 = ε ^ 2 * δ ^ (1 / (k : ℝ)) := by
    have hrw : (δ ^ (1 / (2 * (k : ℝ)))) ^ 2 = δ ^ (1 / (k : ℝ)) := by
      rw [← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ0.le]
      congr 1
      push_cast
      field_simp [hk_pos.ne']
    simp only [u0, mul_pow, hrw]
  have hcoeff : (((2 * k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)) ≤ 4 * (k : ℝ) + 4.5 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
    push_cast
    rw [div_le_iff₀ hk_pos]
    nlinarith
  set u : ℝ := r / A0
  have hu_ge : Real.log A0 + (1 / 2 : ℝ) * Real.log (1 / δ) ≤ u := by
    rw [harg] at hr
    have hr_div : Real.log (A0 / Real.sqrt δ) ≤ u := by
      rw [le_div_iff₀ hA0_pos, mul_comm]
      simpa [u] using hr
    have hlog_split :
        Real.log (A0 / Real.sqrt δ) = Real.log A0 + (1 / 2 : ℝ) * Real.log (1 / δ) := by
      rw [Real.log_div hA0_pos.ne' hsqd_pos.ne', Real.sqrt_eq_rpow,
        Real.log_rpow hδ0, one_div, one_div, Real.log_inv]
      ring
    rwa [hlog_split] at hr_div
  have hu_ge_log4 : 2 * Real.log 2 ≤ u := by
    have hlog1d : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
    linarith
  have hlog_rd_split : Real.log (r / δ) = Real.log A0 + Real.log u + Real.log (1 / δ) := by
    have hu_pos : 0 < u := by positivity
    rw [show r / δ = A0 * u * (1 / δ) by simp only [u]; field_simp [hA0_pos.ne', hδ0.ne'],
      Real.log_mul (mul_pos hA0_pos hu_pos).ne' (one_div_pos.mpr hδ0).ne',
      Real.log_mul hA0_pos.ne' hu_pos.ne']
  have hlog_u_le : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h4k_bound : 4 * (k : ℝ) + 4.5 ≤ 12 * u - 8 * Real.log 2 + 4.5 := by linarith
  have hexp2_le : Real.exp 1 * Real.exp 1 * (12 * u - 8 * Real.log 2 + 4.5) ≤ 96 * u := by
    have he2 : Real.exp 1 * Real.exp 1 ≤ 2.7183 ^ 2 := by nlinarith [Real.exp_pos 1, hexp1_lt]
    refine (mul_le_mul_of_nonneg_right he2 (by linarith)).trans ?_
    nlinarith
  have hmain_num :
      (((2 * k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)) * Real.exp 1 * (r / δ) ^ (1 / (k : ℝ)) ≤
        96 * u := by
    calc
      (((2 * k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)) * Real.exp 1 * (r / δ) ^ (1 / (k : ℝ))
          = (((2 * k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)) *
              (Real.exp 1 * (r / δ) ^ (1 / (k : ℝ))) := by ring
      _ ≤ (4 * (k : ℝ) + 4.5) * (Real.exp 1 * Real.exp 1) :=
            mul_le_mul hcoeff (mul_le_mul_of_nonneg_left hrd_rpow (Real.exp_pos 1).le)
              (by positivity) (by positivity)
      _ ≤ (12 * u - 8 * Real.log 2 + 4.5) * (Real.exp 1 * Real.exp 1) :=
            mul_le_mul_of_nonneg_right h4k_bound (by positivity)
      _ = Real.exp 1 * Real.exp 1 * (12 * u - 8 * Real.log 2 + 4.5) := by ring
      _ ≤ 96 * u := hexp2_le
  have h2_alpha : 2 * αsq ≤ u0 ^ 2 := by
    rw [h_u0_sq]
    have hX_pos : 0 < X := by linarith
    have hrdiv : (r / δ) ^ (1 / (k : ℝ)) = r ^ (1 / (k : ℝ)) / δ ^ (1 / (k : ℝ)) :=
      Real.div_rpow hr_pos.le hδ0.le _
    have h96u : 96 * u = r * ε ^ 2 / X := by simp only [u, A0]; field_simp [hX_pos.ne', hε0.ne']
    rw [h96u, hrdiv] at hmain_num
    have hδ_pow_pos : 0 < δ ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hδ0 _
    have h1 : (((2 * k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)) * Real.exp 1 * r ^ (1 / (k : ℝ)) ≤
        (r * ε ^ 2 / X) * δ ^ (1 / (k : ℝ)) := by
      have hmn : (((2 * k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)) * Real.exp 1 * r ^ (1 / (k : ℝ)) /
          δ ^ (1 / (k : ℝ)) ≤ r * ε ^ 2 / X := hmain_num.trans_eq' (by ring)
      rwa [div_le_iff₀ hδ_pow_pos] at hmn
    have h2 : (((2 * k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)) * Real.exp 1 * r ^ (1 / (k : ℝ)) *
        (X / r) ≤ ε ^ 2 * δ ^ (1 / (k : ℝ)) :=
      (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ X / r)).trans_eq
        (by field_simp [hX_pos.ne', hr_pos.ne'])
    exact (by simp only [αsq]; ring : 2 * αsq = _).le.trans h2
  calc
    αsq * (1 + u0) ≤ αsq * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * αsq := mul_comm _ _
    _ ≤ u0 ^ 2 := h2_alpha

private lemma cr_inner_rad_bound {N L r : ℕ} (hr : 0 < r) (A : Matrix (Fin N) (Fin L) ℝ)
    (hφ : 0 < rowNormProdSum A A) (k : ℕ) (hk : 1 ≤ k) (ω : Fin r → Fin N) :
    let p : Fin N → ℝ := fun i ↦ (crPMF hφ i).toReal
    let ν : Measure (Fin r → Bool) := Measure.pi fun _ : Fin r ↦ boolUnifPMF.toMeasure
    let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
    let X_mat : Fin N → Matrix (Fin L) (Fin L) ℝ := fun i ↦
      ((p i)⁻¹ : ℝ) • Matrix.vecMulVec (A i) (A i)
    ∫ σ, ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • X_mat (ω t)‖ ^ (2 * k) ∂ν ≤
      ((Nat.factorial (2 * k) : ℕ) : ℝ) * (r : ℝ) * Real.exp (k : ℝ) *
        ((frobeniusNormSq A / (2 * (k : ℝ) * (r : ℝ))) ^ k * ‖crEstimator A A p ω‖ ^ k) := by
  intro p ν sgn X_mat
  have hr_pos_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hX_frob_pos : 0 < frobeniusNormSq A := by rwa [← rowNormProdSum_self]
  let b_vec : Fin r → Fin L → ℝ := fun t j ↦ (Real.sqrt ((r : ℝ) * p (ω t)))⁻¹ * A (ω t) j
  let B : Matrix (Fin L) (Fin r) ℝ := Matrix.of fun j t ↦ b_vec t j
  let G : Matrix (Fin r) (Fin r) ℝ := Bᵀ * B
  let H : Matrix (Fin r) (Fin r) ℝ := CFC.sqrt G
  have hG_psd : G.PosSemidef := by
    simpa [G, conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B
  have hH_psd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hH_symm : H.IsSymm := isHermitian_iff_isSymm.mp hH_psd.isHermitian
  have hH_sq : H * H = G := CFC.sqrt_mul_sqrt_self G hG_psd.nonneg
  have hb_sum (t : Fin r) : ∑ j : Fin L, b_vec t j ^ 2 ≤ frobeniusNormSq A / (r : ℝ) := by
    by_cases hAt : A (ω t) = 0
    · simp only [b_vec, hAt, Pi.zero_apply, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero]
      exact div_nonneg (frobeniusNormSq_nonneg _) hr_pos_real.le
    · have hpt_eq : p (ω t) = rowNormSq (A (ω t)) / frobeniusNormSq A := by
        simp only [p, crPMF_toReal, rowNormProdSum_self]
        rw [Real.mul_self_sqrt (rowNormSq_nonneg _)]
      have hsq_rt : Real.sqrt ((r : ℝ) * p (ω t)) ^ 2 = (r : ℝ) * p (ω t) :=
        Real.sq_sqrt (mul_nonneg hr_pos_real.le ENNReal.toReal_nonneg)
      have hsq : ∑ j : Fin L, b_vec t j ^ 2 = ((r : ℝ) * p (ω t))⁻¹ * rowNormSq (A (ω t)) := by
        simp only [b_vec, mul_pow, inv_pow, hsq_rt, ← Finset.mul_sum, rowNormSq_def]
      rw [hsq, hpt_eq]
      have hrw : rowNormSq (A (ω t)) ≠ 0 := by rw [ne_eq, rowNormSq_eq_zero_iff]; exact hAt
      have hcalc : ((r : ℝ) * (rowNormSq (A (ω t)) / frobeniusNormSq A))⁻¹ *
          rowNormSq (A (ω t)) = frobeniusNormSq A / (r : ℝ) := by
        field_simp [hr_pos_real.ne', hX_frob_pos.ne', hrw]
      exact hcalc.le
  have hsqrt_sq (t : Fin r) : (Real.sqrt ((r : ℝ) * p (ω t)))⁻¹ *
      (Real.sqrt ((r : ℝ) * p (ω t)))⁻¹ = ((r : ℝ) * p (ω t))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (mul_nonneg hr_pos_real.le ENNReal.toReal_nonneg)]
  have hBBT : B * Bᵀ = crEstimator A A p ω := by
    ext a b'
    rw [crEstimator_eq_sum A A (fun _ ↦ ENNReal.toReal_nonneg) ω]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply, b_vec]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    calc
      (Real.sqrt ((r : ℝ) * p (ω t)))⁻¹ * A (ω t) a *
          ((Real.sqrt ((r : ℝ) * p (ω t)))⁻¹ * A (ω t) b')
          = ((Real.sqrt ((r : ℝ) * p (ω t)))⁻¹ * (Real.sqrt ((r : ℝ) * p (ω t)))⁻¹) *
              (A (ω t) a * A (ω t) b') := by ring
      _ = ((r : ℝ) * p (ω t))⁻¹ * (A (ω t) a * A (ω t) b') := by rw [hsqrt_sq]
  have hB_diag (σ : Fin r → Bool) :
      B * diagonal (fun t ↦ sgn (σ t)) * Bᵀ =
        (r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • X_mat (ω t) := by
    ext a b'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, X_mat, B, Matrix.of_apply, b_vec]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hrow : (∑ j : Fin r, (Real.sqrt ((r : ℝ) * p (ω j)))⁻¹ * A (ω j) a *
        diagonal (fun t ↦ sgn (σ t)) j t) =
        (Real.sqrt ((r : ℝ) * p (ω t)))⁻¹ * A (ω t) a * sgn (σ t) := by
      rw [Finset.sum_eq_single t (fun j _ hne ↦ by simp [diagonal_apply_ne _ hne])
        (fun h ↦ absurd (Finset.mem_univ t) h)]
      simp [diagonal_apply_eq]
    rw [hrow]
    have hlin : (Real.sqrt ((r : ℝ) * p (ω t)))⁻¹ * A (ω t) a * sgn (σ t) *
        ((Real.sqrt ((r : ℝ) * p (ω t)))⁻¹ * A (ω t) b') =
        sgn (σ t) * (((Real.sqrt ((r : ℝ) * p (ω t)))⁻¹ *
          (Real.sqrt ((r : ℝ) * p (ω t)))⁻¹) * (A (ω t) a * A (ω t) b')) := by ring
    rw [hlin, hsqrt_sq, mul_inv]
    simp only [p]
    ring
  let M_mat : Fin r → Matrix (Fin r) (Fin r) ℝ := fun t ↦ Matrix.vecMulVec (H.col t) (H.col t)
  have hM_symm (t : Fin r) : (M_mat t).IsSymm := by
    ext a b'
    simp [M_mat, Matrix.vecMulVec_apply, mul_comm]
  have hH_diag (σ : Fin r → Bool) :
      H * diagonal (fun t ↦ sgn (σ t)) * H = ∑ t : Fin r, sgn (σ t) • M_mat t := by
    ext a b'
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, M_mat,
      Matrix.vecMulVec_apply, Matrix.col_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hrow : (∑ j : Fin r, H a j * diagonal (fun t ↦ sgn (σ t)) j t) =
        H a t * sgn (σ t) := by
      rw [Finset.sum_eq_single t (fun j _ hne ↦ by simp [diagonal_apply_ne _ hne])
        (fun h ↦ absurd (Finset.mem_univ t) h)]
      simp [diagonal_apply_eq]
    rw [hrow, hH_symm.apply b' t]
    ring
  have hM_sum : ∑ t : Fin r, M_mat t = G := by
    ext a b'
    simp only [Matrix.sum_apply, M_mat, Matrix.vecMulVec_apply, Matrix.col_apply]
    change ∑ x, H a x * H b' x = G a b'
    rw [← hH_sq, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [hH_symm.apply b' t]
  have hM_col_sq (t : Fin r) : ∑ a : Fin r, H a t ^ 2 ≤ frobeniusNormSq A / (r : ℝ) := by
    have hdiag_G : ∑ a : Fin r, H a t ^ 2 = G t t := by
      rw [← hH_sq, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hH_symm.apply t a, sq]
    have hGtt : G t t = ∑ j : Fin L, b_vec t j ^ 2 := by
      simp only [G, Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply, sq]
    rw [hdiag_G, hGtt]
    exact hb_sum t
  let V : Matrix (Fin r) (Fin r) ℝ := (frobeniusNormSq A / (r : ℝ)) • G
  have hV_psd : V.PosSemidef := hG_psd.smul (div_nonneg hX_frob_pos.le hr_pos_real.le)
  have hV_le : ∑ t : Fin r, (M_mat t) ^ 2 ≤ V := by
    have hterm_le (t : Fin r) : (M_mat t) ^ 2 ≤ (frobeniusNormSq A / (r : ℝ)) • M_mat t := by
      have hsq_eq : (M_mat t) ^ 2 = (∑ a : Fin r, H a t ^ 2) • M_mat t := by
        ext a b'
        simp only [sq, Matrix.mul_apply, Matrix.smul_apply, M_mat, Matrix.vecMulVec_apply,
          Matrix.col_apply, smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsq_eq, Matrix.le_iff, ← sub_smul]
      have hM_psd : (M_mat t).PosSemidef := by
        refine PosSemidef.of_dotProduct_mulVec_nonneg
          (isHermitian_iff_isSymm.mpr (hM_symm t)) fun x ↦ ?_
        have hdot : star x ⬝ᵥ M_mat t *ᵥ x = (∑ a : Fin r, H a t * x a) ^ 2 := by
          simp only [star_trivial, dotProduct, mulVec, M_mat, Matrix.vecMulVec_apply,
            Matrix.col_apply, Finset.mul_sum, sq, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
        rw [hdot, RCLike.nonneg_iff]
        exact ⟨sq_nonneg _, by simp⟩
      exact hM_psd.smul (sub_nonneg.mpr (hM_col_sq t))
    exact (Finset.sum_le_sum fun t _ ↦ hterm_le t).trans_eq (by rw [← Finset.smul_sum, hM_sum])
  have hV_norm : ‖V‖ = (frobeniusNormSq A / (r : ℝ)) * ‖crEstimator A A p ω‖ := by
    have h1 : ‖G‖ = ‖B‖ ^ 2 := by
      rw [show G = Bᵀ * B from rfl, ← conjTranspose_eq_transpose_of_trivial,
        l2_opNorm_conjTranspose_mul_self, sq]
    have h2 : ‖crEstimator A A p ω‖ = ‖B‖ ^ 2 := by
      have hBT : ‖Bᵀ‖ = ‖B‖ := by
        rw [← conjTranspose_eq_transpose_of_trivial (A := B), l2_opNorm_conjTranspose]
      rw [← hBBT, show B * Bᵀ = (Bᵀ)ᵀ * Bᵀ by rw [transpose_transpose],
        ← conjTranspose_eq_transpose_of_trivial (A := Bᵀ), l2_opNorm_conjTranspose_mul_self,
        hBT, sq]
    rw [show V = (frobeniusNormSq A / (r : ℝ)) • G from rfl, norm_smul,
      Real.norm_of_nonneg (div_nonneg hX_frob_pos.le hr_pos_real.le), h1, h2]
  have hpt_rad (σ : Fin r → Bool) :
      ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • X_mat (ω t)‖ ^ (2 * k) ≤
        ‖∑ t : Fin r, sgn (σ t) • M_mat t‖ ^ (2 * k) := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ (2 * k)
    rw [← hB_diag σ, ← hH_diag σ]
    exact opNorm_mul_diagonal_mul_transpose_le B (fun t ↦ sgn (σ t))
  have hint_rad := integral_mono (Integrable.of_finite (μ := ν))
    (Integrable.of_finite (μ := ν)) hpt_rad
  have hmom := rademacher_even_moment_bound M_mat hM_symm hV_psd hV_le hk
  have hV_pow : (‖V‖ / (2 * (k : ℝ))) ^ k =
      (frobeniusNormSq A / (2 * (k : ℝ) * (r : ℝ))) ^ k * ‖crEstimator A A p ω‖ ^ k := by
    rw [hV_norm, ← mul_pow]
    congr 1
    field_simp [hr_pos_real.ne', hk]
  refine (hint_rad.trans hmom).trans_eq ?_
  rw [hV_pow, mul_assoc]

private lemma cr_one_add_norm_moment_le {N L r : ℕ} (A : Matrix (Fin N) (Fin L) ℝ)
    (hφ : 0 < rowNormProdSum A A) (k : ℕ) (hk : 1 ≤ k) :
    let μ : Measure (Fin r → Fin N) := crProductMeasure A A hφ r
    let p : Fin N → ℝ := fun i ↦ (crPMF hφ i).toReal
    let Z_err : (Fin r → Fin N) → ℝ := fun ω ↦ ‖Aᵀ * A - crEstimator A A p ω‖
    let Zk2 : ℝ := (∫ ω, Z_err ω ^ (2 * k) ∂μ) ^ (1 / (2 * (k : ℝ)))
    ∫ ω, (1 + Z_err ω) ^ k ∂μ ≤ (1 + Zk2) ^ k := by
  intro μ p Z_err Zk2
  have hμ_def : μ = Measure.pi fun _ : Fin r ↦ (crPMF hφ).toMeasure :=
    crProductMeasure_def A A hφ r
  let w : (Fin r → Fin N) → ℝ := fun ω ↦ ∏ t : Fin r, (crPMF hφ (ω t)).toReal
  have hw_nn : ∀ ω ∈ (Finset.univ : Finset (Fin r → Fin N)), 0 ≤ w ω :=
    fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hw_sum : ∑ ω : Fin r → Fin N, w ω = 1 := sum_prod_cr_weights (crPMF hφ)
  have hZk2_pow : Zk2 ^ (2 * k) = ∑ ω : Fin r → Fin N, w ω * Z_err ω ^ (2 * k) := by
    rw [show Zk2 = (∫ ω, Z_err ω ^ (2 * k) ∂μ) ^ (1 / (2 * (k : ℝ))) from rfl,
      ← Real.rpow_natCast _ (2 * k),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _),
      show (1 / (2 * (k : ℝ))) * ((2 * k : ℕ) : ℝ) = 1 by
        push_cast; exact one_div_mul_cancel (by positivity),
      Real.rpow_one, hμ_def, probMeasure_cr_integral_eq_sum]
  have hmom_j (j : ℕ) (hj : j ≤ 2 * k) :
      ∑ ω : Fin r → Fin N, w ω * Z_err ω ^ j ≤ Zk2 ^ j := by
    by_cases hj0 : j = 0
    · subst hj0; simp [hw_sum]
    · have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
      have hp_ge1 : (1 : ℝ) ≤ (2 * (k : ℝ)) / (j : ℝ) :=
        (one_le_div hj_pos).mpr (by exact_mod_cast hj)
      have hrpow := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w
        (fun ω ↦ Z_err ω ^ j) hw_nn hw_sum (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) hp_ge1
      have hrhs_eq : (∑ ω : Fin r → Fin N, w ω * (Z_err ω ^ j) ^ ((2 * (k : ℝ)) / (j : ℝ))) =
          Zk2 ^ (2 * k) := by
        rw [hZk2_pow]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        congr 1
        dsimp only [Z_err]
        rw [← Real.rpow_natCast _ j, ← Real.rpow_mul (norm_nonneg _),
          mul_div_cancel₀ _ hj_pos.ne', show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      rw [hrhs_eq] at hrpow
      have hinv := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun ω _ ↦
        mul_nonneg (hw_nn ω (Finset.mem_univ _)) (pow_nonneg (norm_nonneg _) _)) _) hrpow
        (by positivity : 0 ≤ (j : ℝ) / (2 * (k : ℝ)))
      have hsum_nn : 0 ≤ ∑ ω : Fin r → Fin N, w ω * Z_err ω ^ j :=
        Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hw_nn ω (Finset.mem_univ _))
          (pow_nonneg (norm_nonneg _) _)
      have hL : ((∑ ω : Fin r → Fin N, w ω * Z_err ω ^ j) ^ ((2 * (k : ℝ)) / (j : ℝ))) ^
          ((j : ℝ) / (2 * (k : ℝ))) = ∑ ω : Fin r → Fin N, w ω * Z_err ω ^ j := by
        rw [← Real.rpow_mul hsum_nn,
          show ((2 * (k : ℝ)) / (j : ℝ)) * ((j : ℝ) / (2 * (k : ℝ))) = 1 by
            field_simp [hj_pos.ne', hk],
          Real.rpow_one]
      have hZk2_nn : 0 ≤ Zk2 :=
        Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _) _
      have hR : (Zk2 ^ (2 * k)) ^ ((j : ℝ) / (2 * (k : ℝ))) = Zk2 ^ j := by
        rw [← Real.rpow_natCast Zk2 (2 * k), ← Real.rpow_mul hZk2_nn,
          show ((2 * k : ℕ) : ℝ) * ((j : ℝ) / (2 * (k : ℝ))) = (j : ℝ) by
            push_cast; field_simp [hk],
          Real.rpow_natCast]
      rwa [hL, hR] at hinv
  have hjensen_k : (∫ ω, (1 + Z_err ω) ^ k ∂μ) ^ 2 ≤ ∫ ω, (1 + Z_err ω) ^ (2 * k) ∂μ := by
    rw [hμ_def, probMeasure_cr_integral_eq_sum (crPMF hφ) (fun ω ↦ (1 + Z_err ω) ^ k),
      probMeasure_cr_integral_eq_sum (crPMF hφ) (fun ω ↦ (1 + Z_err ω) ^ (2 * k))]
    have hconv := Real.pow_arith_mean_le_arith_mean_pow Finset.univ w
      (fun ω ↦ (1 + Z_err ω) ^ k) hw_nn hw_sum (fun _ _ ↦ pow_nonneg (by positivity) k) 2
    exact hconv.trans_eq (Finset.sum_congr rfl fun ω _ ↦ by rw [← pow_mul, mul_comm k 2])
  have hmink : ∫ ω, (1 + Z_err ω) ^ (2 * k) ∂μ ≤ (1 + Zk2) ^ (2 * k) := by
    rw [hμ_def, probMeasure_cr_integral_eq_sum (crPMF hφ) (fun ω ↦ (1 + Z_err ω) ^ (2 * k))]
    simp_rw [add_comm (1 : ℝ), add_pow, one_pow, mul_one, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum_step :
        ∑ j ∈ Finset.range (2 * k + 1),
            ∑ ω : Fin r → Fin N, w ω * (Z_err ω ^ j * ↑((2 * k).choose j)) ≤
          ∑ j ∈ Finset.range (2 * k + 1), ↑((2 * k).choose j) * Zk2 ^ j := by
      have heq :
          ∑ j ∈ Finset.range (2 * k + 1),
              ∑ ω : Fin r → Fin N, w ω * (Z_err ω ^ j * ↑((2 * k).choose j)) =
            ∑ j ∈ Finset.range (2 * k + 1),
              ↑((2 * k).choose j) * ∑ ω : Fin r → Fin N, w ω * Z_err ω ^ j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ ↦ by ring
      rw [heq]
      exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
        (hmom_j j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (Nat.cast_nonneg _)
    refine hsum_step.trans_eq ?_
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  exact (sq_le_sq₀ (integral_nonneg fun _ ↦ pow_nonneg (by positivity) _)
    (pow_nonneg (by positivity) _)).mp
    (hjensen_k.trans (hmink.trans_eq (by rw [← pow_mul, mul_comm k 2])))

/-- **Sample-complexity lower bound**: whenever `1 / 24 ≤ frobeniusNormSq A`, `0 < ε < 1`, and
`0 < δ ≤ 1`,
`(4 / ε ^ 2) * Real.log (4 / (ε ^ 2 * Real.sqrt δ)) ≤
  (96 * frobeniusNormSq A / ε ^ 2) * Real.log (96 * frobeniusNormSq A / (ε ^ 2 * Real.sqrt δ))`. -/
theorem samples_AAt_lower_bound {N L : ℕ} (A : Matrix (Fin N) (Fin L) ℝ)
    (hA_frob : (1 / 24 : ℝ) ≤ frobeniusNormSq A) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (4 / ε ^ 2) * Real.log (4 / (ε ^ 2 * Real.sqrt δ)) ≤
      (96 * frobeniusNormSq A / ε ^ 2) *
        Real.log (96 * frobeniusNormSq A / (ε ^ 2 * Real.sqrt δ)) := by
  have h96 : (4 : ℝ) ≤ 96 * frobeniusNormSq A := by linarith
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε2_lt1 : ε ^ 2 < 1 := by nlinarith
  have hsqd_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hsqd_le1 : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr hδ1
  have hden_pos : 0 < ε ^ 2 * Real.sqrt δ := mul_pos hε2_pos hsqd_pos
  have hden_lt1 : ε ^ 2 * Real.sqrt δ < 1 := by nlinarith
  have h1 : 4 / ε ^ 2 ≤ 96 * frobeniusNormSq A / ε ^ 2 :=
    div_le_div_of_nonneg_right h96 hε2_pos.le
  have harg_ge4 : 4 < 4 / (ε ^ 2 * Real.sqrt δ) := by
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  have harg_le : 4 / (ε ^ 2 * Real.sqrt δ) ≤ 96 * frobeniusNormSq A / (ε ^ 2 * Real.sqrt δ) :=
    div_le_div_of_nonneg_right h96 hden_pos.le
  have hlog_nn : 0 ≤ Real.log (4 / (ε ^ 2 * Real.sqrt δ)) :=
    Real.log_nonneg (by linarith)
  have hlog_le :
      Real.log (4 / (ε ^ 2 * Real.sqrt δ)) ≤
        Real.log (96 * frobeniusNormSq A / (ε ^ 2 * Real.sqrt δ)) :=
    Real.log_le_log (by linarith) harg_le
  exact mul_le_mul h1 hlog_le hlog_nn (by positivity)

/-- **Spectral-norm concentration bound for `CR-MM` on `Aᵀ * A`**: for
`A : Matrix (Fin N) (Fin L) ℝ` with `‖A‖ ≤ 1` and `1 / 24 ≤ frobeniusNormSq A`, `ε ∈ (0, 1)`,
`δ > 0`, and `(96 * frobeniusNormSq A / ε^2) * log (96 * frobeniusNormSq A / (ε^2 * √δ)) ≤ r`,
the `CR-MM` estimator `crEstimator A A p ω` satisfies
`P[‖Aᵀ * A - crEstimator A A p ω‖ ≤ ε] ≥ 1 - δ`. -/
theorem sp_bd_thm {N L r : ℕ} (A : Matrix (Fin N) (Fin L) ℝ) (hA_norm : ‖A‖ ≤ 1)
    (hA_frob : (1 / 24 : ℝ) ≤ frobeniusNormSq A) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ)
    (hr_bound : (96 * frobeniusNormSq A / ε ^ 2) *
      Real.log (96 * frobeniusNormSq A / (ε ^ 2 * Real.sqrt δ)) ≤ r) :
    let hφ : 0 < rowNormProdSum A A := by rw [rowNormProdSum_self]; linarith
    let p : Fin N → ℝ := fun i ↦ (crPMF hφ i).toReal
    1 - δ ≤ (crProductMeasure A A hφ r).real
      {ω | ‖Aᵀ * A - crEstimator A A p ω‖ ≤ ε} := by
  intro hφ p
  by_cases hδ1 : 1 ≤ δ
  · exact le_trans (by linarith) measureReal_nonneg
  · have hδ_lt1 : δ < 1 := lt_of_not_ge hδ1
    obtain ⟨hk_ge2, hboot⟩ := sp_bd_numeric_ineq hA_frob hε0 hε1 hδ0 hδ_lt1 hr_bound
    set k : ℕ := Nat.floor (Real.log ((r : ℝ) / δ)) + 1
    have hk_ge1 : 1 ≤ k := by omega
    have hr_pos_real : (0 : ℝ) < r := by
      have hA0 : 4 ≤ 96 * frobeniusNormSq A / ε ^ 2 := by
        have h1 : 4 ≤ 96 * frobeniusNormSq A := by linarith
        have h2 : ε ^ 2 < 1 := by nlinarith
        rw [le_div_iff₀ (sq_pos_of_pos hε0)]
        nlinarith
      have hsqd : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
      have hsqd1 : Real.sqrt δ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith)
      have hlog : 0 < Real.log (96 * frobeniusNormSq A / (ε ^ 2 * Real.sqrt δ)) := by
        apply Real.log_pos
        rw [lt_div_iff₀ (mul_pos (sq_pos_of_pos hε0) hsqd)]
        nlinarith
      exact lt_of_lt_of_le (mul_pos (by linarith) hlog) hr_bound
    have hr_pos : 0 < r := Nat.cast_pos.mp hr_pos_real
    have hp_pos : ∀ i : Fin N, A i ≠ 0 → 0 < (crPMF hφ i).toReal :=
      fun i hAi ↦ crPMF_pos_of_ne_zero hφ i hAi hAi
    let μ : Measure (Fin r → Fin N) := crProductMeasure A A hφ r
    have hμ_def : μ = Measure.pi fun _ : Fin r ↦ (crPMF hφ).toMeasure :=
      crProductMeasure_def A A hφ r
    let ν : Measure (Fin r → Bool) := Measure.pi fun _ : Fin r ↦ boolUnifPMF.toMeasure
    let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
    let X_mat : Fin N → Matrix (Fin L) (Fin L) ℝ := fun i ↦
      (((crPMF hφ i).toReal)⁻¹ : ℝ) • Matrix.vecMulVec (A i) (A i)
    have hsym := rademacher_symmetrization_pow_le hr_pos A hp_pos k
    rw [← hμ_def] at hsym
    let X_frob : ℝ := frobeniusNormSq A
    have hAA_norm : ‖Aᵀ * A‖ ≤ 1 := by
      rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose_mul_self]
      nlinarith [norm_nonneg A]
    let Z_err : (Fin r → Fin N) → ℝ := fun ω ↦ ‖Aᵀ * A - crEstimator A A p ω‖
    have hY_norm_le (ω : Fin r → Fin N) : ‖crEstimator A A p ω‖ ≤ 1 + Z_err ω := by
      rw [show crEstimator A A p ω = Aᵀ * A - (Aᵀ * A - crEstimator A A p ω) by abel]
      exact (norm_sub_le _ _).trans (add_le_add hAA_norm le_rfl)
    have hinner_bound (ω : Fin r → Fin N) :
        ∫ σ, ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • X_mat (ω t)‖ ^ (2 * k) ∂ν ≤
          ((Nat.factorial (2 * k) : ℕ) : ℝ) * (r : ℝ) * Real.exp (k : ℝ) *
            ((X_frob / (2 * (k : ℝ) * (r : ℝ))) ^ k * (1 + Z_err ω) ^ k) :=
      (cr_inner_rad_bound hr_pos A hφ k hk_ge1 ω).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hY_norm_le ω) k) (by positivity)) (by positivity))
    have houter_rad :
        ∫ ω, (∫ σ, ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • X_mat (ω t)‖ ^ (2 * k) ∂ν) ∂μ ≤
          ((Nat.factorial (2 * k) : ℕ) : ℝ) * (r : ℝ) * Real.exp (k : ℝ) *
            (X_frob / (2 * (k : ℝ) * (r : ℝ))) ^ k * ∫ ω, (1 + Z_err ω) ^ k ∂μ := by
      have hi := integral_mono (Integrable.of_finite (μ := μ))
        (Integrable.of_finite (μ := μ)) hinner_bound
      rw [show (fun ω ↦ ((Nat.factorial (2 * k) : ℕ) : ℝ) * (r : ℝ) * Real.exp (k : ℝ) *
            ((X_frob / (2 * (k : ℝ) * (r : ℝ))) ^ k * (1 + Z_err ω) ^ k)) =
          fun ω ↦ (((Nat.factorial (2 * k) : ℕ) : ℝ) * (r : ℝ) * Real.exp (k : ℝ) *
            (X_frob / (2 * (k : ℝ) * (r : ℝ))) ^ k) * (1 + Z_err ω) ^ k by ext ω; ring,
        integral_const_mul] at hi
      exact hi
    let Zk2 : ℝ := (∫ ω, Z_err ω ^ (2 * k) ∂μ) ^ (1 / (2 * (k : ℝ)))
    have hZk2_nn : 0 ≤ Zk2 :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _) _
    have hCS_1Z : ∫ ω, (1 + Z_err ω) ^ k ∂μ ≤ (1 + Zk2) ^ k :=
      cr_one_add_norm_moment_le A hφ k hk_ge1
    have hZ_pow_le :
        ∫ ω, Z_err ω ^ (2 * k) ∂μ ≤
          (2 : ℝ) ^ (2 * k) * ((Nat.factorial (2 * k) : ℕ) : ℝ) * (r : ℝ) * Real.exp (k : ℝ) *
            (X_frob / (2 * (k : ℝ) * (r : ℝ))) ^ k * (1 + Zk2) ^ k := by
      have h1 := hsym.trans (mul_le_mul_of_nonneg_left houter_rad (by positivity))
      have h2 : (2 : ℝ) ^ (2 * k) * (((Nat.factorial (2 * k) : ℕ) : ℝ) * (r : ℝ) *
          Real.exp (k : ℝ) * (X_frob / (2 * (k : ℝ) * (r : ℝ))) ^ k *
          ∫ ω, (1 + Z_err ω) ^ k ∂μ) ≤
          (2 : ℝ) ^ (2 * k) * (((Nat.factorial (2 * k) : ℕ) : ℝ) * (r : ℝ) * Real.exp (k : ℝ) *
            (X_frob / (2 * (k : ℝ) * (r : ℝ))) ^ k * (1 + Zk2) ^ k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCS_1Z (by positivity))
          (by positivity)
      exact (h1.trans h2).trans_eq (by ring)
    let αsq : ℝ := (((2 * k + 1 : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ))) * Real.exp 1 *
      ((r : ℝ) ^ (1 / (k : ℝ))) * (X_frob / (r : ℝ))
    have hZk2_quad : Zk2 ^ 2 ≤ αsq * (1 + Zk2) := by
      have hfac_mul :
          (2 : ℝ) ^ (2 * k) * ((Nat.factorial (2 * k) : ℕ) : ℝ) ≤
            (((2 * k + 1 : ℕ) : ℝ) ^ 2) ^ k := by
        refine (mul_le_mul_of_nonneg_left (factorial_two_mul_le k) (by positivity)).trans_eq ?_
        rw [div_pow, mul_div_cancel₀ _ (by positivity), pow_mul]
      have hr_pow : (r : ℝ) = ((r : ℝ) ^ (1 / (k : ℝ))) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos_real.le,
          one_div_mul_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one]
      have hexp_pow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
      have hm1 := mul_le_mul_of_nonneg_right hfac_mul (by positivity : 0 ≤ (r : ℝ) *
        Real.exp (k : ℝ) * (X_frob / (2 * (k : ℝ) * (r : ℝ))) ^ k * (1 + Zk2) ^ k)
      have hcomb :
          (2 : ℝ) ^ (2 * k) * ((Nat.factorial (2 * k) : ℕ) : ℝ) * (r : ℝ) * Real.exp (k : ℝ) *
              (X_frob / (2 * (k : ℝ) * (r : ℝ))) ^ k * (1 + Zk2) ^ k ≤
            (αsq * (1 + Zk2)) ^ k := by
        calc
          _ ≤ (((2 * k + 1 : ℕ) : ℝ) ^ 2) ^ k * ((r : ℝ) ^ (1 / (k : ℝ))) ^ k *
                (Real.exp 1) ^ k * (X_frob / (2 * (k : ℝ) * (r : ℝ))) ^ k * (1 + Zk2) ^ k := by
                  refine (le_of_eq_of_le (by ring) hm1).trans_eq ?_
                  conv_lhs => arg 2; arg 1; arg 1; arg 1; rw [hr_pow]
                  conv_lhs => arg 2; arg 1; arg 1; arg 2; rw [hexp_pow]
                  ring
          _ = ((((2 * k + 1 : ℕ) : ℝ) ^ 2) * (r : ℝ) ^ (1 / (k : ℝ)) * Real.exp 1 *
                (X_frob / (2 * (k : ℝ) * (r : ℝ))) * (1 + Zk2)) ^ k := by simp only [mul_pow]
          _ = (αsq * (1 + Zk2)) ^ k := by
                congr 1; simp only [αsq]; field_simp [hk_ge1, hr_pos_real.ne']
      have hrpow_le := Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
        (hZ_pow_le.trans hcomb) (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      rw [← Real.rpow_natCast (αsq * (1 + Zk2)) k,
        ← Real.rpow_mul (by positivity : 0 ≤ αsq * (1 + Zk2)),
        mul_one_div_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one] at hrpow_le
      have hZk2_sq_eq : Zk2 ^ 2 = (∫ ω, Z_err ω ^ (2 * k) ∂μ) ^ (1 / (k : ℝ)) := by
        rw [← Real.rpow_natCast Zk2 2]
        dsimp only [Zk2]
        rw [← Real.rpow_mul (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)]
        congr 1
        push_cast
        field_simp
      rwa [← hZk2_sq_eq] at hrpow_le
    let u0 : ℝ := ε * δ ^ (1 / (2 * (k : ℝ)))
    have hu0_pos : 0 < u0 := mul_pos hε0 (Real.rpow_pos_of_pos hδ0 _)
    have hZk2_le_u0 : Zk2 ≤ u0 := by
      by_contra hlt
      push Not at hlt
      have h1 : (1 + u0) * Zk2 ^ 2 ≤ (1 + u0) * (αsq * (1 + Zk2)) :=
        mul_le_mul_of_nonneg_left hZk2_quad (by linarith)
      have h2 : (1 + u0) * (αsq * (1 + Zk2)) ≤ u0 ^ 2 * (1 + Zk2) := by
        have := mul_le_mul_of_nonneg_right hboot (by linarith : 0 ≤ 1 + Zk2)
        linarith
      have h3 : 0 < (Zk2 - u0) * (Zk2 + u0 + u0 * Zk2) := mul_pos (by linarith) (by nlinarith)
      linarith
    have hZ_pow_ub : ∫ ω, Z_err ω ^ (2 * k) ∂μ ≤ δ * ε ^ (2 * k) := by
      have hp1 := pow_le_pow_left₀ hZk2_nn hZk2_le_u0 (2 * k)
      have hZk2_pow : Zk2 ^ (2 * k) = ∫ ω, Z_err ω ^ (2 * k) ∂μ := by
        rw [← Real.rpow_natCast Zk2 (2 * k)]
        dsimp only [Zk2]
        rw [← Real.rpow_mul (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _),
          show (1 / (2 * (k : ℝ))) * ((2 * k : ℕ) : ℝ) = 1 by
            push_cast; exact one_div_mul_cancel (by positivity), Real.rpow_one]
      have hu0_pow : u0 ^ (2 * k) = δ * ε ^ (2 * k) := by
        have hδ_pow : (δ ^ (1 / (2 * (k : ℝ)))) ^ (2 * k) = δ := by
          rw [← Real.rpow_natCast _ (2 * k), ← Real.rpow_mul hδ0.le]
          rw [show (1 / (2 * (k : ℝ))) * ((2 * k : ℕ) : ℝ) = 1 by
            push_cast; exact one_div_mul_cancel (by positivity), Real.rpow_one]
        simp only [u0, mul_pow, hδ_pow, mul_comm (ε ^ (2 * k)) δ]
      rwa [hZk2_pow, hu0_pow] at hp1
    have hmarkov : ε ^ (2 * k) * μ.real {ω | ε ^ (2 * k) ≤ Z_err ω ^ (2 * k)} ≤
        ∫ ω, Z_err ω ^ (2 * k) ∂μ :=
      mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)
        Integrable.of_finite (ε ^ (2 * k))
    have hgt_le : μ.real {ω | ε < Z_err ω} ≤ δ := by
      have hsub : {ω | ε < Z_err ω} ⊆ {ω | ε ^ (2 * k) ≤ Z_err ω ^ (2 * k)} := fun _ hω ↦
        (pow_lt_pow_left₀ (Set.mem_ofPred_eq.mp hω) hε0.le (by omega : 2 * k ≠ 0)).le
      have hprod : ε ^ (2 * k) * μ.real {ω | ε < Z_err ω} ≤ δ * ε ^ (2 * k) :=
        (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsub) (by positivity)).trans
          (hmarkov.trans hZ_pow_ub)
      exact le_of_mul_le_mul_left (hprod.trans_eq (mul_comm δ _)) (pow_pos hε0 _)
    have hcompl : {ω | Z_err ω ≤ ε} = {ω | ε < Z_err ω}ᶜ := by ext ω; simp [not_lt]
    rw [show {ω | ‖Aᵀ * A - crEstimator A A p ω‖ ≤ ε} = {ω | Z_err ω ≤ ε} from rfl,
      hcompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    linarith

/-- **Non-vacuity witness for `sp_bd_thm`**: an explicit `8192 × 2` rank-2 orthonormal-column
matrix `A` jointly satisfying `‖A‖ = 1 ≤ 1`, `frobeniusNormSq A = 2 ≥ 1 / 24`, `r = 8192 ≤ N`,
and the sample-complexity condition at `ε = 1 / 2`, `δ = 1 / 4`, yielding
`3 / 4 ≤ P[‖Aᵀ * A - crEstimator A A p ω‖ ≤ 1 / 2]`. -/
theorem sp_bd_thm_nonvacuous_witness :
    ∃ (A : Matrix (Fin 8192) (Fin 2) ℝ) (r : ℕ) (hφ : 0 < rowNormProdSum A A),
      r ≤ 8192 ∧ ‖A‖ ≤ 1 ∧ (1 / 24 : ℝ) ≤ frobeniusNormSq A ∧ A.rank = 2 ∧
        (96 * frobeniusNormSq A / (1 / 2 : ℝ) ^ 2) *
          Real.log (96 * frobeniusNormSq A / ((1 / 2 : ℝ) ^ 2 * Real.sqrt (1 / 4 : ℝ))) ≤ r ∧
        (3 / 4 : ℝ) ≤ (crProductMeasure A A hφ r).real
          {ω | ‖Aᵀ * A - crEstimator A A (fun i ↦ (crPMF hφ i).toReal) ω‖ ≤ (1 / 2 : ℝ)} := by
  let A : Matrix (Fin 8192) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0
  have hATA : Aᵀ * A = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsub : (Finset.univ : Finset (Fin 8192)).filter (fun i : Fin 8192 ↦ i.1 = j.1) =
        {⟨j.1, by omega⟩} := by
      ext i
      simp [Fin.ext_iff]
    have hsum : (∑ i : Fin 8192, Aᵀ j i * A i k) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin 8192 ↦ i.1 = j.1), Aᵀ j i * A i k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i.1 = j.1
      · simp [hij]
      · simp [A, hij]
    rw [hsum, hsub, Finset.sum_singleton]
    simp [A, Fin.ext_iff]
  have hAnorm : ‖A‖ ≤ 1 := by
    have hsq : ‖A‖ ^ 2 ≤ 1 := by
      rw [sq, ← l2_opNorm_conjTranspose_mul_self A, conjTranspose_eq_transpose_of_trivial, hATA]
      exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg A]
  have hAfrob : frobeniusNormSq A = 2 := by
    rw [frobeniusNormSq_def, Finset.sum_comm]
    have hcol (j : Fin 2) : ∑ i : Fin 8192, A i j ^ 2 = 1 := by
      rw [Finset.sum_eq_single ⟨j.1, by omega⟩
        (fun i _ hne ↦ by
          have hij : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
          simp [A, hij])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [A]
    simp [hcol]
  have hrank : A.rank = 2 := by
    have hle : A.rank ≤ 2 := (A.rank_le_width).trans_eq (Fintype.card_fin 2)
    have hge : 2 ≤ A.rank := by
      have h1 : (Aᵀ * A).rank ≤ A.rank := Matrix.rank_mul_le_right Aᵀ A
      rwa [hATA, Matrix.rank_one, Fintype.card_fin] at h1
    omega
  have hr_bound :
      (96 * frobeniusNormSq A / (1 / 2 : ℝ) ^ 2) *
        Real.log (96 * frobeniusNormSq A / ((1 / 2 : ℝ) ^ 2 * Real.sqrt (1 / 4 : ℝ))) ≤
          (8192 : ℕ) := by
    have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hAfrob, hsq]
    have h1 : 96 * (2 : ℝ) / (1 / 2 : ℝ) ^ 2 = 768 := by norm_num
    have h2 : 96 * (2 : ℝ) / ((1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ)) = 1536 := by norm_num
    rw [h1, h2]
    have hlog2 : Real.log 2 < 0.6932 := Real.log_two_lt_d9.trans (by norm_num)
    have hlog1536 : Real.log 1536 < 11 * Real.log 2 := by
      have hlt : (1536 : ℝ) < (2 : ℝ) ^ 11 := by norm_num
      exact (Real.log_lt_log (by norm_num) hlt).trans_eq (by rw [Real.log_pow]; norm_num)
    push_cast
    linarith
  have hφ : 0 < rowNormProdSum A A := by rw [rowNormProdSum_self, hAfrob]; norm_num
  have hprob := sp_bd_thm (r := 8192) A hAnorm (by linarith [hAfrob])
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 4) hr_bound
  exact ⟨A, 8192, hφ, le_rfl, hAnorm, by linarith [hAfrob], hrank, hr_bound,
    by linarith [hprob]⟩

end SpectralBound

end Papers.arxiv_2610_29466

end
