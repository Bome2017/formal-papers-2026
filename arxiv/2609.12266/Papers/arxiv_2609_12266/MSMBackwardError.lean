module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behnam Hashemi, Yuji Nakatsukasa, "Error
   bounds for the Sherman-Morrison formula and its modification with improved stability",
   arXiv:2609.12266, https://arxiv.org/abs/2609.12266. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12266.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Backward Error Analysis for Modified Sherman–Morrison (MSM)

This module formalizes the floating-point backward error representation and Rigal–Gaches normwise
backward error bounds for the Modified Sherman–Morrison algorithm (`MSM:alg`) from Section 4.1 of
`arXiv:2609.12266`:

1. **Theorem 4.1 (`MSM-back-err:thm`, `eq:BE`, `eq:DeltaA-bound`–`eq:Delta-g-bound`)**:
   - `msm_backward_error_exact_sharp`: exact algebraic identity `(eq:BE)` and non-asymptotic
     bounds for all `n : ℕ` under `((n + 3 : ℕ) : ℝ) * epsM < 1` (without requiring `5 * epsM < 1`
     when `n ≤ 1`).
   - `msm_backward_error_exact`, `msm_backward_error_exact_of_two_le`: exact non-asymptotic bounds
     with `FloatingPoint.gammaConst 5 epsM` matching the proof of Theorem 4.1.
   - `msm_backward_error_quad`: first-order bounds with explicit quadratic `C * epsM ^ 2`
     remainders when `epsM ≤ 1 / 2` and `((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2`.
   - `msm_backward_error_isBigO`, `msm_backward_error_isBigO_of_bounded`: asymptotic
     `=O[𝓝[≥] (0 : ℝ)] fun ε ↦ ε ^ 2` remainder versions for `ε`-parameterized families.
2. **Rank-one update perturbation `ΔB` bounds**:
   - `rankOnePerturbed_add_perturbation_eq`, `l2_opNorm_msmDeltaB_exact_le`,
     `l2_opNorm_msmDeltaB_quad_le`: algebraic decomposition and spectral norm bounds for
     `ΔB = ΔA + u Δv^T + Δu v^T + Δu Δv^T`.
3. **Theorem 4.2 (`MSM_BackErrBnd:eq`)**:
   - `msm_residual_and_backward_error_exact_sharp`, `msm_residual_and_backward_error_exact`,
     `msm_residual_and_backward_error_quad`, `msm_residual_and_backward_error_isBigO`,
     `msm_residual_and_backward_error_isBigO_of_bounded`: residual and Rigal–Gaches normwise
     backward error bounds under `[NeZero n]`.

## Main declarations

- `Papers.arxiv_2609_12266.msm_backward_error_exact_sharp`
- `Papers.arxiv_2609_12266.msm_backward_error_exact`
- `Papers.arxiv_2609_12266.msm_backward_error_exact_of_two_le`
- `Papers.arxiv_2609_12266.msm_backward_error_quad`
- `Papers.arxiv_2609_12266.msm_backward_error_isBigO`
- `Papers.arxiv_2609_12266.msm_backward_error_isBigO_of_bounded`
- `Papers.arxiv_2609_12266.rankOnePerturbed_add_perturbation_eq`
- `Papers.arxiv_2609_12266.l2_opNorm_msmDeltaB_exact_le`
- `Papers.arxiv_2609_12266.l2_opNorm_msmDeltaB_quad_le`
- `Papers.arxiv_2609_12266.msm_residual_and_backward_error_exact_sharp`
- `Papers.arxiv_2609_12266.msm_residual_and_backward_error_exact`
- `Papers.arxiv_2609_12266.msm_residual_and_backward_error_quad`
- `Papers.arxiv_2609_12266.msm_residual_and_backward_error_isBigO`
- `Papers.arxiv_2609_12266.msm_residual_and_backward_error_isBigO_of_bounded`

## Source correspondence

- `MSM.tex`:
  - Section 4.1 (`MSM-back-err:thm`, `eq:BE`, `eq:DeltaA-bound`–`eq:Delta-g-bound`,
    `eq:DeltaA-def`–`eq:Hmat-def`, L1477, L1499–1694): `msm_backward_error_exact_sharp`,
    `msm_backward_error_exact`, `msm_backward_error_quad`, `msm_backward_error_isBigO`.
  - Section 4.1 (`MSM_BackErrBnd:eq`, L1700–1739): `msm_residual_and_backward_error_exact`,
    `msm_residual_and_backward_error_quad`, `msm_residual_and_backward_error_isBigO`.

## Source notes

None in Theorems 4.1–4.2; the implicit conditions `(n + 3) * epsM < 1` (and `5 * epsM < 1` when
`n = 1` for `γ₅`), `n ≥ 1` (`[NeZero n]`) in Theorem 4.2, and explicit quadratic remainders are
made explicit. See `## Formalization Notes` in `Papers/arxiv_2609_12266/README.md` for notes on
Sections 2, 4.2, and Appendix A.
-/

public section

open Filter Topology

namespace Papers.arxiv_2609_12266

open scoped Matrix.Norms.L2Operator

/-! ### Private Euclidean linear-map and diagonal-perturbation helpers -/

section Helpers
variable {n : ℕ}

private lemma toEuclideanLin_mul (M N : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  apply WithLp.ofLp_injective 2
  change Matrix.mulVec (M * N) x.ofLp = Matrix.mulVec M (Matrix.mulVec N x.ofLp)
  rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  apply WithLp.ofLp_injective 2
  change Matrix.mulVec (1 : Matrix (Fin n) (Fin n) ℝ) x.ofLp = x.ofLp
  rw [Matrix.one_mulVec]

private lemma toEuclideanLin_sub_one (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (M - 1).toEuclideanLin x = M.toEuclideanLin x - x := by
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one]

private lemma toEuclideanLin_inv_mul {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M)
    (x : EuclideanSpace ℝ (Fin n)) : M⁻¹.toEuclideanLin (M.toEuclideanLin x) = x := by
  rw [← toEuclideanLin_mul, Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM),
    toEuclideanLin_one]

private lemma dotProduct_transpose_toEuclideanLin (M : Matrix (Fin n) (Fin n) ℝ)
    (v x : EuclideanSpace ℝ (Fin n)) :
    dotProduct ((Matrix.transpose M).toEuclideanLin v).ofLp x.ofLp =
      dotProduct v.ofLp (Matrix.mulVec M x.ofLp) := by
  change dotProduct (Matrix.mulVec (Matrix.transpose M) v.ofLp) x.ofLp =
    dotProduct v.ofLp (Matrix.mulVec M x.ofLp)
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

private lemma diagPertMatrix_isUnit_of_abs_le {d : Fin n → ℝ} {epsM : ℝ}
    (heps1 : epsM < 1) (hd : ∀ i, |d i| ≤ epsM) : IsUnit (diagPertMatrix d) :=
  diagPertMatrix_isUnit fun i ↦ by linarith [(abs_le.mp (hd i)).1]

private lemma l2_opNorm_prod5_sub_one_le {k : ℝ} {d4 d3 : Fin n → ℝ} {epsM : ℝ}
    (heps0 : 0 ≤ epsM) (hk : FloatingPoint.IsThetaProd epsM 3 k)
    (h3 : (3 : ℝ) * epsM < 1) (hd4 : ∀ i, |d4 i| ≤ epsM) (hd3 : ∀ i, |d3 i| ≤ epsM) :
    ‖(1 + k) • (diagPertMatrix d4 * diagPertMatrix d3) - 1‖ ≤
        (1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2 - 1 ∧
      ‖(1 + k) • (diagPertMatrix d4 * diagPertMatrix d3)‖ ≤
        (1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2 := by
  have hk_bnd : |k| ≤ FloatingPoint.gammaConst 3 epsM := by
    simpa [FloatingPoint.highamGamma_def, FloatingPoint.gammaConst_def] using
      hk.abs_le_highamGamma heps0 h3
  have hg3_nn : 0 ≤ FloatingPoint.gammaConst 3 epsM :=
    FloatingPoint.gammaConst_nonneg 3 heps0 h3
  set d : Fin n → ℝ := fun i ↦ (1 + k) * ((1 + d4 i) * (1 + d3 i)) - 1
  have hmat : (1 + k) • (diagPertMatrix d4 * diagPertMatrix d3) = diagPertMatrix d := by
    rw [diagPertMatrix_mul, smul_diagPertMatrix]
    congr 1; funext i; dsimp only [d]; ring
  have hbnd : ∀ i, |d i| ≤ (1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2 - 1 := by
    intro i
    set x := (1 + d4 i) * (1 + d3 i) - 1
    have hx_le : |x| ≤ (1 + epsM) ^ 2 - 1 := by
      have hx_id : x = d4 i + d3 i + d4 i * d3 i := by dsimp only [x]; ring
      rw [hx_id]
      have h1 : |d4 i + d3 i| ≤ |d4 i| + |d3 i| := abs_add_le _ _
      have h2 : |d4 i * d3 i| ≤ epsM * epsM := by
        rw [abs_mul]; exact mul_le_mul (hd4 i) (hd3 i) (abs_nonneg _) heps0
      have htri : |d4 i + d3 i + d4 i * d3 i| ≤ |d4 i + d3 i| + |d4 i * d3 i| := abs_add_le _ _
      linarith [hd4 i, hd3 i, show epsM + epsM + epsM * epsM = (1 + epsM) ^ 2 - 1 by ring]
    have hd_id : d i = k + x + k * x := by dsimp only [d, x]; ring
    rw [hd_id]
    have htri : |k + x + k * x| ≤ |k + x| + |k * x| := abs_add_le _ _
    have hk_x : |k * x| ≤ FloatingPoint.gammaConst 3 epsM * ((1 + epsM) ^ 2 - 1) := by
      rw [abs_mul]
      exact mul_le_mul hk_bnd hx_le (abs_nonneg _) hg3_nn
    have hsum : (1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2 - 1 =
        FloatingPoint.gammaConst 3 epsM + ((1 + epsM) ^ 2 - 1) +
          FloatingPoint.gammaConst 3 epsM * ((1 + epsM) ^ 2 - 1) := by ring
    linarith [abs_add_le k x]
  have hr_nn : 0 ≤ (1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2 - 1 := by
    have h1 : 1 ≤ (1 + epsM) ^ 2 := by nlinarith
    nlinarith
  rw [hmat]
  refine ⟨l2_opNorm_diagPertMatrix_sub_one_le hr_nn hbnd, ?_⟩
  linarith [l2_opNorm_diagPertMatrix_le hr_nn hbnd]

private lemma gamma3_mul_one_add_sq_sub_one_le_gamma5 {epsM : ℝ}
    (heps0 : 0 ≤ epsM) (h5 : (5 : ℝ) * epsM < 1) :
    (1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2 - 1 ≤
      FloatingPoint.gammaConst 5 epsM := by
  have heps1 : epsM < 1 := by linarith
  have h1 : epsM ≤ FloatingPoint.gammaConst 1 epsM := FloatingPoint.le_gammaConst_one heps0 heps1
  have h3 : ((3 : ℕ) : ℝ) * epsM < 1 := by norm_num; linarith
  have h4 : ((4 : ℕ) : ℝ) * epsM < 1 := by norm_num; linarith
  have h5' : ((5 : ℕ) : ℝ) * epsM < 1 := by norm_num; linarith
  have hg3 : 0 ≤ FloatingPoint.gammaConst 3 epsM := FloatingPoint.gammaConst_nonneg 3 heps0 h3
  have h31 : (1 + FloatingPoint.gammaConst 3 epsM) * (1 + FloatingPoint.gammaConst 1 epsM) ≤
      1 + FloatingPoint.gammaConst 4 epsM := by
    linarith [FloatingPoint.gammaConst_add_mul_le (j := 3) (k := 1) heps0 h4]
  have h41 : (1 + FloatingPoint.gammaConst 4 epsM) * (1 + FloatingPoint.gammaConst 1 epsM) ≤
      1 + FloatingPoint.gammaConst 5 epsM := by
    linarith [FloatingPoint.gammaConst_add_mul_le (j := 4) (k := 1) heps0 h5']
  have hsq : (1 + epsM) ^ 2 ≤ (1 + FloatingPoint.gammaConst 1 epsM) ^ 2 := by nlinarith
  have hg1 : 0 ≤ FloatingPoint.gammaConst 1 epsM :=
    FloatingPoint.gammaConst_nonneg 1 heps0 (by simpa using heps1)
  calc (1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2 - 1
      ≤ (1 + FloatingPoint.gammaConst 3 epsM) * (1 + FloatingPoint.gammaConst 1 epsM) ^ 2 - 1 := by
        nlinarith
    _ = ((1 + FloatingPoint.gammaConst 3 epsM) * (1 + FloatingPoint.gammaConst 1 epsM)) *
          (1 + FloatingPoint.gammaConst 1 epsM) - 1 := by ring
    _ ≤ (1 + FloatingPoint.gammaConst 4 epsM) * (1 + FloatingPoint.gammaConst 1 epsM) - 1 := by
        nlinarith
    _ ≤ FloatingPoint.gammaConst 5 epsM := by linarith

private lemma gammaConst_le_add_two_sq {k : ℕ} {epsM : ℝ} (hk : (k : ℝ) * epsM ≤ 1 / 2) :
    FloatingPoint.gammaConst k epsM ≤ (k : ℝ) * epsM + 2 * (k : ℝ) ^ 2 * epsM ^ 2 := by
  have hsub := FloatingPoint.gammaConst_sub_mul k (u := epsM) (by linarith)
  have hdiv : ((k : ℝ) * epsM) ^ 2 / (1 - (k : ℝ) * epsM) ≤ ((k : ℝ) * epsM) ^ 2 / (1 / 2) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
  have h2 : ((k : ℝ) * epsM) ^ 2 / (1 / 2) = 2 * (k : ℝ) ^ 2 * epsM ^ 2 := by ring
  linarith

private lemma gammaConst_five_bounds {epsM : ℝ} (heps0 : 0 ≤ epsM)
    (h3 : (3 : ℝ) * epsM ≤ 1 / 2) :
    FloatingPoint.gammaConst 5 epsM ≤ 5 * epsM + 150 * epsM ^ 2 ∧
      FloatingPoint.gammaConst 5 epsM ≤ 30 * epsM := by
  have hsub := FloatingPoint.gammaConst_sub_mul 5 (u := epsM) (by norm_num; linarith)
  rw [show ((5 : ℕ) : ℝ) * epsM = 5 * epsM by norm_num] at hsub
  have h1 : FloatingPoint.gammaConst 5 epsM - 5 * epsM ≤ (5 * epsM) ^ 2 / (1 / 6) := by
    rw [hsub]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
  have h2 : FloatingPoint.gammaConst 5 epsM ≤ (5 * epsM) / (1 / 6) := by
    rw [FloatingPoint.gammaConst_def, show ((5 : ℕ) : ℝ) * epsM = 5 * epsM by norm_num]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma one_div_one_sub_le_one_add_two_mul {epsM : ℝ}
    (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2) :
    1 / (1 - epsM) ≤ 1 + 2 * epsM := by
  have h1 := FloatingPoint.one_add_gammaConst (n := 1) (u := epsM) (by simp; linarith)
  have hg1 : FloatingPoint.gammaConst 1 epsM ≤ 2 * epsM := by
    simpa using FloatingPoint.gammaConst_le_two_mul 1 heps0 (by simpa using heps_half)
  simp only [Nat.cast_one, one_mul] at h1
  linarith

private lemma msm_deltaG_quad_coeff_A {c_s epsM : ℝ}
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2)
    (h3 : (3 : ℝ) * epsM ≤ 1 / 2) :
    ((epsM + FloatingPoint.gammaConst 5 epsM) + c_s * epsM * (1 + epsM) +
        c_s * epsM * (1 + FloatingPoint.gammaConst 5 epsM)) * (1 / (1 - epsM)) ≤
      (6 + 2 * c_s) * epsM + (212 + 47 * c_s) * epsM ^ 2 := by
  obtain ⟨hg5_q, hg5_l⟩ := gammaConst_five_bounds heps0 h3
  have hinv_l := one_div_one_sub_le_one_add_two_mul heps0 heps_half
  set A_c := (epsM + FloatingPoint.gammaConst 5 epsM) + c_s * epsM * (1 + epsM) +
    c_s * epsM * (1 + FloatingPoint.gammaConst 5 epsM)
  have hg5_nn : 0 ≤ FloatingPoint.gammaConst 5 epsM :=
    FloatingPoint.gammaConst_nonneg 5 heps0 (by norm_num; linarith)
  have hA_nn : 0 ≤ A_c := by positivity
  have hA_q : A_c ≤ (6 + 2 * c_s) * epsM + (150 + 31 * c_s) * epsM ^ 2 := by
    have hm1 : c_s * epsM * FloatingPoint.gammaConst 5 epsM ≤ c_s * epsM * (30 * epsM) :=
      mul_le_mul_of_nonneg_left hg5_l (by positivity)
    nlinarith
  have hA_lin : A_c ≤ (31 + 8 * c_s) * epsM := by
    have h6 : epsM ≤ 1 / 6 := by linarith
    have he1 : 150 * epsM ^ 2 ≤ 25 * epsM := by nlinarith
    have he2 : 31 * c_s * epsM ^ 2 ≤ 6 * c_s * epsM := by
      have : 31 * epsM ^ 2 ≤ 6 * epsM := by nlinarith
      nlinarith
    linarith
  have hmul : A_c * (2 * epsM) ≤ ((31 + 8 * c_s) * epsM) * (2 * epsM) :=
    mul_le_mul_of_nonneg_right hA_lin (by positivity)
  calc A_c * (1 / (1 - epsM))
      ≤ A_c * (1 + 2 * epsM) := mul_le_mul_of_nonneg_left hinv_l hA_nn
    _ = A_c + A_c * (2 * epsM) := by ring
    _ ≤ (6 + 2 * c_s) * epsM + (212 + 47 * c_s) * epsM ^ 2 := by linarith

private lemma msm_deltaG_quad_coeff_uv {n : ℕ} {epsM : ℝ}
    (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2)
    (hn_half : ((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2) :
    ((1 + FloatingPoint.gammaConst 2 epsM) *
        (FloatingPoint.gammaConst (n + 1) epsM + FloatingPoint.gammaConst (n + 3) epsM)) *
        (1 / (1 - epsM)) ≤
      (2 * (n : ℝ) + 4) * epsM + (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 84) * epsM ^ 2 := by
  have h2_half : ((2 : ℕ) : ℝ) * epsM ≤ 1 / 2 := by
    have hle : ((2 : ℕ) : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 3)
    exact le_trans (mul_le_mul_of_nonneg_right hle heps0) hn_half
  have hn1_half : ((n + 1 : ℕ) : ℝ) * epsM ≤ 1 / 2 := by
    have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 1 ≤ n + 3)
    exact le_trans (mul_le_mul_of_nonneg_right hle heps0) hn_half
  have h2_lt : ((2 : ℕ) : ℝ) * epsM < 1 := lt_of_le_of_lt h2_half (by norm_num)
  have hn1_lt : ((n + 1 : ℕ) : ℝ) * epsM < 1 := lt_of_le_of_lt hn1_half (by norm_num)
  have hn3_lt : ((n + 3 : ℕ) : ℝ) * epsM < 1 := lt_of_le_of_lt hn_half (by norm_num)
  have hg2_l : FloatingPoint.gammaConst 2 epsM ≤ 4 * epsM := by
    have h := FloatingPoint.gammaConst_le_two_mul 2 heps0 h2_half
    norm_num at h
    linarith
  have hg2_le1 : FloatingPoint.gammaConst 2 epsM ≤ 1 := by
    norm_num at h2_half
    linarith
  have hg2_nn : 0 ≤ FloatingPoint.gammaConst 2 epsM :=
    FloatingPoint.gammaConst_nonneg 2 heps0 h2_lt
  have hgn1_q : FloatingPoint.gammaConst (n + 1) epsM ≤
      ((n : ℝ) + 1) * epsM + 2 * ((n : ℝ) + 1) ^ 2 * epsM ^ 2 := by
    simpa [Nat.cast_add, Nat.cast_one] using gammaConst_le_add_two_sq hn1_half
  have hgn3_q : FloatingPoint.gammaConst (n + 3) epsM ≤
      ((n : ℝ) + 3) * epsM + 2 * ((n : ℝ) + 3) ^ 2 * epsM ^ 2 := by
    simpa [Nat.cast_add] using gammaConst_le_add_two_sq hn_half
  have hgn1_l : FloatingPoint.gammaConst (n + 1) epsM ≤ 2 * ((n : ℝ) + 1) * epsM := by
    simpa [Nat.cast_add, Nat.cast_one, mul_assoc] using
      FloatingPoint.gammaConst_le_two_mul (n + 1) heps0 hn1_half
  have hgn3_l : FloatingPoint.gammaConst (n + 3) epsM ≤ 2 * ((n : ℝ) + 3) * epsM := by
    simpa [Nat.cast_add, mul_assoc] using
      FloatingPoint.gammaConst_le_two_mul (n + 3) heps0 hn_half
  have hgn1_nn : 0 ≤ FloatingPoint.gammaConst (n + 1) epsM :=
    FloatingPoint.gammaConst_nonneg (n + 1) heps0 hn1_lt
  have hgn3_nn : 0 ≤ FloatingPoint.gammaConst (n + 3) epsM :=
    FloatingPoint.gammaConst_nonneg (n + 3) heps0 hn3_lt
  set S := FloatingPoint.gammaConst (n + 1) epsM + FloatingPoint.gammaConst (n + 3) epsM
  have hS_nn : 0 ≤ S := add_nonneg hgn1_nn hgn3_nn
  have hS_l : S ≤ (4 * (n : ℝ) + 8) * epsM := by dsimp only [S]; linarith
  have hS_q : S ≤ (2 * (n : ℝ) + 4) * epsM +
      (2 * ((n : ℝ) + 1) ^ 2 + 2 * ((n : ℝ) + 3) ^ 2) * epsM ^ 2 := by
    dsimp only [S]; linarith
  have hinv_l := one_div_one_sub_le_one_add_two_mul heps0 heps_half
  set UV := (1 + FloatingPoint.gammaConst 2 epsM) * S
  have hUV_nn : 0 ≤ UV := mul_nonneg (by linarith) hS_nn
  have hUV_l : UV ≤ (8 * (n : ℝ) + 16) * epsM := by
    have : (1 + FloatingPoint.gammaConst 2 epsM) * S ≤ 2 * ((4 * (n : ℝ) + 8) * epsM) :=
      mul_le_mul (by linarith) hS_l hS_nn (by norm_num)
    linarith
  have hUV_q : UV ≤ (2 * (n : ℝ) + 4) * epsM +
      (2 * ((n : ℝ) + 1) ^ 2 + 2 * ((n : ℝ) + 3) ^ 2 + 16 * (n : ℝ) + 32) * epsM ^ 2 := by
    have hm : FloatingPoint.gammaConst 2 epsM * S ≤ (4 * epsM) * ((4 * (n : ℝ) + 8) * epsM) :=
      mul_le_mul hg2_l hS_l hS_nn (by positivity)
    have hid : UV = S + FloatingPoint.gammaConst 2 epsM * S := by dsimp only [UV]; ring
    linarith
  have hm2 : UV * (2 * epsM) ≤ ((8 * (n : ℝ) + 16) * epsM) * (2 * epsM) :=
    mul_le_mul_of_nonneg_right hUV_l (by positivity)
  calc UV * (1 / (1 - epsM))
      ≤ UV * (1 + 2 * epsM) := mul_le_mul_of_nonneg_left hinv_l hUV_nn
    _ = UV + UV * (2 * epsM) := by ring
    _ ≤ (2 * (n : ℝ) + 4) * epsM + (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 84) * epsM ^ 2 := by
        linarith

private lemma eventually_half_nhdsWithin (n : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[≥] (0 : ℝ), 0 ≤ ε ∧ ε ≤ 1 / 2 ∧ ((n + 3 : ℕ) : ℝ) * ε ≤ 1 / 2 := by
  have hopen : IsOpen {ε : ℝ | ε < 1 / 2 ∧ ((n + 3 : ℕ) : ℝ) * ε < 1 / 2} :=
    (isOpen_lt continuous_id continuous_const).inter
      (isOpen_lt (continuous_const.mul continuous_id) continuous_const)
  change {ε : ℝ | 0 ≤ ε ∧ ε ≤ 1 / 2 ∧ ((n + 3 : ℕ) : ℝ) * ε ≤ 1 / 2} ∈ 𝓝[≥] (0 : ℝ)
  rw [mem_nhdsWithin]
  refine ⟨{ε : ℝ | ε < 1 / 2 ∧ ((n + 3 : ℕ) : ℝ) * ε < 1 / 2}, hopen, by norm_num, ?_⟩
  rintro ε ⟨⟨h1, h2⟩, h0⟩
  exact ⟨h0, h1.le, h2.le⟩

private lemma msm_be_vec_combine (B0 D0 X U U1 : EuclideanSpace ℝ (Fin n)) (θ θ1 k s : ℝ) :
    B0 - θ • U + D0 - θ1 • X + (θ + (1 + k) * θ1 - s * θ1) • U =
      B0 + θ1 • (-X + (1 + k) • (U + U1) - s • U) + (D0 - ((1 + k) * θ1) • U1) := by
  simp only [add_mul, one_mul, smul_add, smul_sub, smul_neg, add_smul, sub_smul, smul_smul,
    one_smul]
  rw [mul_comm θ1 k, mul_comm θ1 s]
  abel

private lemma msm_deltaG1_A_bound {A Δ₂A Δ₃A Θ₃ Θ₄ Θ₆ : Matrix (Fin n) (Fin n) ℝ}
    {k c_s epsM c5 : ℝ} (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (hc5 : 0 ≤ c5)
    (hΘ₆_sub : ‖1 - Θ₆‖ ≤ epsM) (hΘ₆_norm : ‖Θ₆‖ ≤ 1 + epsM)
    (h5_sub : ‖(1 + k) • (Θ₄ * Θ₃) - 1‖ ≤ c5 - 1)
    (h5_norm : ‖(1 + k) • (Θ₄ * Θ₃)‖ ≤ c5)
    (hΔ₃A : ‖Δ₃A‖ ≤ c_s * epsM * ‖A‖) (hΔ₂A : ‖Δ₂A‖ ≤ c_s * epsM * ‖A‖) :
    ‖-(A + Δ₃A) * Θ₆ + (1 + k) • (Θ₄ * Θ₃ * (A + Δ₂A))‖ ≤
      ((epsM + (c5 - 1)) + c_s * epsM * (1 + epsM) + c_s * epsM * c5) * ‖A‖ := by
  have hfirst_eq : -(A + Δ₃A) * Θ₆ + (1 + k) • (Θ₄ * Θ₃ * (A + Δ₂A)) =
      A * (1 - Θ₆) + ((1 + k) • (Θ₄ * Θ₃) - 1) * A - Δ₃A * Θ₆ +
        ((1 + k) • (Θ₄ * Θ₃)) * Δ₂A := by
    rw [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, Matrix.one_mul, smul_add, smul_mul_assoc, smul_mul_assoc]
    abel
  rw [hfirst_eq]
  have h1a : ‖A * (1 - Θ₆)‖ ≤ epsM * ‖A‖ :=
    ((norm_mul_le A (1 - Θ₆)).trans (mul_le_mul_of_nonneg_left hΘ₆_sub (norm_nonneg A))).trans_eq
      (mul_comm _ _)
  have h1b : ‖((1 + k) • (Θ₄ * Θ₃) - 1) * A‖ ≤ (c5 - 1) * ‖A‖ :=
    (norm_mul_le _ A).trans (mul_le_mul_of_nonneg_right h5_sub (norm_nonneg A))
  have h2 : ‖Δ₃A * Θ₆‖ ≤ c_s * epsM * (1 + epsM) * ‖A‖ :=
    ((norm_mul_le Δ₃A Θ₆).trans
      (mul_le_mul hΔ₃A hΘ₆_norm (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have h3 : ‖((1 + k) • (Θ₄ * Θ₃)) * Δ₂A‖ ≤ c_s * epsM * c5 * ‖A‖ :=
    ((norm_mul_le ((1 + k) • (Θ₄ * Θ₃)) Δ₂A).trans
      (mul_le_mul h5_norm hΔ₂A (norm_nonneg _) hc5)).trans_eq (by ring)
  have ht1 := norm_add_le (A * (1 - Θ₆) + ((1 + k) • (Θ₄ * Θ₃) - 1) * A - Δ₃A * Θ₆)
    (((1 + k) • (Θ₄ * Θ₃)) * Δ₂A)
  have ht2 := norm_sub_le (A * (1 - Θ₆) + ((1 + k) • (Θ₄ * Θ₃) - 1) * A) (Δ₃A * Θ₆)
  have ht3 := norm_add_le (A * (1 - Θ₆)) (((1 + k) • (Θ₄ * Θ₃) - 1) * A)
  linarith only [ht1, ht2, ht3, h1a, h1b, h2, h3,
    show ((epsM + (c5 - 1)) + c_s * epsM * (1 + epsM) + c_s * epsM * c5) * ‖A‖ =
      epsM * ‖A‖ + (c5 - 1) * ‖A‖ + c_s * epsM * (1 + epsM) * ‖A‖ + c_s * epsM * c5 * ‖A‖ by
      ring]

private lemma msm_deltaG1_uv_bound {Θ₄₃ sMat : Matrix (Fin n) (Fin n) ℝ}
    {u v : EuclideanSpace ℝ (Fin n)} {c2 cs : ℝ} (hc2 : 0 ≤ c2)
    (hΘ₄₃ : ‖Θ₄₃‖ ≤ c2) (hsMat : ‖sMat‖ ≤ cs) :
    ‖Matrix.vecMulVec (Θ₄₃.toEuclideanLin u).ofLp
        ((Matrix.transpose sMat).toEuclideanLin v).ofLp‖ ≤
      c2 * cs * (‖u‖ * ‖v‖) := by
  have hu_n : ‖Θ₄₃.toEuclideanLin u‖ ≤ c2 * ‖u‖ :=
    (l2_opNorm_toEuclideanLin_le _ u).trans (mul_le_mul_of_nonneg_right hΘ₄₃ (norm_nonneg u))
  have hv_n : ‖(Matrix.transpose sMat).toEuclideanLin v‖ ≤ cs * ‖v‖ := by
    refine (l2_opNorm_toEuclideanLin_le _ v).trans ?_
    rw [l2_opNorm_transpose]
    exact mul_le_mul_of_nonneg_right hsMat (norm_nonneg v)
  exact ((l2_opNorm_vecMulVec_le (Θ₄₃.toEuclideanLin u)
      ((Matrix.transpose sMat).toEuclideanLin v)).trans
    (mul_le_mul hu_n hv_n (norm_nonneg _) (mul_nonneg hc2 (norm_nonneg u)))).trans_eq (by ring)

private lemma msm_deltag_bound {Θ₃ Θ₄ : Matrix (Fin n) (Fin n) ℝ}
    {b u d_hat Δd Δ₁u : EuclideanSpace ℝ (Fin n)} {k θ_hat θ1_hat c_s epsM c5 : ℝ}
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (hc5 : 0 ≤ c5)
    (hd_lin : d_hat = Θ₄.toEuclideanLin b - θ_hat • (Θ₄ * Θ₃).toEuclideanLin u)
    (hΘ₃_norm : ‖Θ₃‖ ≤ 1 + epsM) (hΘ₄_norm : ‖Θ₄‖ ≤ 1 + epsM)
    (h5_norm : ‖(1 + k) • (Θ₄ * Θ₃)‖ ≤ c5)
    (hΔd : ‖Δd‖ ≤ c_s * epsM * ‖d_hat‖) (hΔ₁u : ‖Δ₁u‖ ≤ c_s * epsM * ‖u‖) :
    ‖Δd - ((1 + k) * θ1_hat) • (Θ₄ * Θ₃).toEuclideanLin Δ₁u‖ ≤
      c_s * epsM * (1 + epsM) * (‖b‖ + (1 + epsM) * ‖u‖ * |θ_hat|) +
        c_s * epsM * c5 * ‖u‖ * |θ1_hat| := by
  have hd_hat_norm : ‖d_hat‖ ≤ (1 + epsM) * (‖b‖ + (1 + epsM) * ‖u‖ * |θ_hat|) := by
    rw [hd_lin]
    have htri := norm_sub_le (Θ₄.toEuclideanLin b) (θ_hat • (Θ₄ * Θ₃).toEuclideanLin u)
    have hb_n : ‖Θ₄.toEuclideanLin b‖ ≤ (1 + epsM) * ‖b‖ :=
      (l2_opNorm_toEuclideanLin_le _ b).trans (mul_le_mul_of_nonneg_right hΘ₄_norm (norm_nonneg b))
    have hu_n : ‖θ_hat • (Θ₄ * Θ₃).toEuclideanLin u‖ ≤
        (1 + epsM) * ((1 + epsM) * ‖u‖) * |θ_hat| := by
      rw [norm_smul, Real.norm_eq_abs, toEuclideanLin_mul]
      have h3u : ‖Θ₃.toEuclideanLin u‖ ≤ (1 + epsM) * ‖u‖ :=
        (l2_opNorm_toEuclideanLin_le _ u).trans
          (mul_le_mul_of_nonneg_right hΘ₃_norm (norm_nonneg u))
      have h43u : ‖Θ₄.toEuclideanLin (Θ₃.toEuclideanLin u)‖ ≤
          (1 + epsM) * ((1 + epsM) * ‖u‖) :=
        (l2_opNorm_toEuclideanLin_le _ _).trans
          ((mul_le_mul_of_nonneg_right hΘ₄_norm (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left h3u (by positivity)))
      exact (mul_le_mul_of_nonneg_left h43u (abs_nonneg θ_hat)).trans_eq (by ring)
    linarith only [htri, hb_n, hu_n,
      show (1 + epsM) * (‖b‖ + (1 + epsM) * ‖u‖ * |θ_hat|) =
        (1 + epsM) * ‖b‖ + (1 + epsM) * ((1 + epsM) * ‖u‖) * |θ_hat| by ring]
  have hΔd_bnd : ‖Δd‖ ≤ c_s * epsM * (1 + epsM) * (‖b‖ + (1 + epsM) * ‖u‖ * |θ_hat|) :=
    (hΔd.trans (mul_le_mul_of_nonneg_left hd_hat_norm (by positivity))).trans_eq (by ring)
  have hsmul_eq : ((1 + k) * θ1_hat) • (Θ₄ * Θ₃).toEuclideanLin Δ₁u =
      θ1_hat • ((1 + k) • (Θ₄ * Θ₃)).toEuclideanLin Δ₁u := by
    apply WithLp.ofLp_injective 2
    change ((1 + k) * θ1_hat) • Matrix.mulVec (Θ₄ * Θ₃) Δ₁u.ofLp =
      θ1_hat • Matrix.mulVec ((1 + k) • (Θ₄ * Θ₃)) Δ₁u.ofLp
    rw [Matrix.smul_mulVec, smul_smul, mul_comm θ1_hat (1 + k)]
  have h2_bnd : ‖((1 + k) * θ1_hat) • (Θ₄ * Θ₃).toEuclideanLin Δ₁u‖ ≤
      c_s * epsM * c5 * ‖u‖ * |θ1_hat| := by
    rw [hsmul_eq, norm_smul, Real.norm_eq_abs]
    have hm1 : ‖((1 + k) • (Θ₄ * Θ₃)).toEuclideanLin Δ₁u‖ ≤ c5 * (c_s * epsM * ‖u‖) :=
      (l2_opNorm_toEuclideanLin_le _ _).trans (mul_le_mul h5_norm hΔ₁u (norm_nonneg _) hc5)
    exact (mul_le_mul_of_nonneg_left hm1 (abs_nonneg θ1_hat)).trans_eq (by ring)
  exact (norm_sub_le _ _).trans (add_le_add hΔd_bnd h2_bnd)

private lemma res_div_split (e k1 p1 k2 p2 q d : ℝ) :
    (e * k1 * p1 + e * k2 * p2 + q) / d =
      e * k1 * (p1 / d) + e * k2 * (p2 / d) + q / d := by ring

private lemma isBigO_res_rearrange (e k1 k2 c p1 u0 b0 : ℝ) :
    e * k1 * p1 + e * k2 * (u0 + b0) + c * (p1 + b0 + u0) * e ^ 2 =
      (e * k1 + c * e ^ 2) * p1 + (e * k2 + c * e ^ 2) * (u0 + b0) := by ring

private lemma isBigO_bw_rearrange (e k1 k2 c p1 u0 b0 d : ℝ) :
    e * k1 * (p1 / d) + e * k2 * ((u0 + b0) / d) + (c * (p1 + b0 + u0) * e ^ 2) / d =
      (e * k1 + c * e ^ 2) * (p1 / d) + (e * k2 + c * e ^ 2) * ((u0 + b0) / d) := by ring

end Helpers

/-! ### Theorem 4.1 (`MSM-back-err:thm`): Exact, quadratic-remainder, and `IsBigO` bounds -/

section Theorem41
variable {n : ℕ}

/-- **Theorem 4.1 (`MSM-back-err:thm`, universal exact non-asymptotic form)**: for any `n : ℕ`
with `((n + 3 : ℕ) : ℝ) * epsM < 1` and `β_hat ≠ 0`, an MSM floating-point execution satisfies
`(eq:BE)` with explicit perturbations `ΔA, Δu, Δv, Δb, ΔG, Δg` and exact non-asymptotic bounds
(using `(1 + γ₃) * (1 + epsM)^2 - 1` in place of `γ₅` so the bound holds even when `n ≤ 1`). -/
theorem msm_backward_error_exact_sharp
    {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat d_hat w_hat p_hat x_hat : EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ}
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1)
    (hn_eps : ((n + 3 : ℕ) : ℝ) * epsM < 1) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM) :
    ∃ (ΔA ΔG : Matrix (Fin n) (Fin n) ℝ) (Δu Δv Δb Δg : EuclideanSpace ℝ (Fin n)),
      ((A + ΔA) + Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp).toEuclideanLin x_hat =
        b + Δb + ΔG.toEuclideanLin p_hat + Δg ∧
      ‖ΔA‖ ≤ (c_s * epsM + (1 + c_s * epsM) * FloatingPoint.gammaConst 1 epsM) * ‖A‖ ∧
      ‖Δu‖ ≤ FloatingPoint.gammaConst 2 epsM * ‖u‖ ∧
      ‖Δv‖ ≤ FloatingPoint.gammaConst (n + 1) epsM * ‖v‖ ∧
      ‖Δb‖ ≤ epsM * ‖b‖ ∧
      ‖ΔG‖ ≤ (((epsM + ((1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2 - 1)) +
          c_s * epsM * (1 + epsM) +
          c_s * epsM * ((1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2)) * ‖A‖ +
          (1 + FloatingPoint.gammaConst 2 epsM) *
            (FloatingPoint.gammaConst (n + 1) epsM + FloatingPoint.gammaConst (n + 3) epsM) *
            (‖u‖ * ‖v‖)) * (1 / (1 - epsM)) ∧
      ‖Δg‖ ≤ c_s * epsM * (1 + epsM) * (‖b‖ + (1 + epsM) * ‖u‖ * |θ_hat|) +
        c_s * epsM * ((1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2) *
          ‖u‖ * |θ1_hat| := by
  obtain ⟨_, Δ₂A, Δ₃A, _, Δ₁u, Δd, _, d_z, d_w, d_3, d_4, d_6, d_7, _, k₃,
    _, _, _, hz_eq, hΔ₂A, hΔ₁u, hw_eq, hΔ₃A, hΔd, _, hdz, hdw, hd3, hd4, hd6, hd7, _, hk₃,
    hden_ne, _, hd_vec, hθ1_eq, hp_vec, hx_vec⟩ := hmsm.exists_diag_pert heps0 hβ
  set Θ₂ := diagPertMatrix d_z
  set Θ₃ := diagPertMatrix d_3
  set Θ₄ := diagPertMatrix d_4
  set Θ₅ := diagPertMatrix d_w
  set Θ₆ := diagPertMatrix d_6
  set Θ₇ := diagPertMatrix d_7
  have hΘ₆_unit : IsUnit Θ₆ := diagPertMatrix_isUnit_of_abs_le heps1 hd6
  have hΘ₇_unit : IsUnit Θ₇ := diagPertMatrix_isUnit_of_abs_le heps1 hd7
  have hk₃_pos : 0 < 1 + k₃ := hk₃.one_add_pos heps1
  set k₃' : ℝ := (1 + k₃)⁻¹ - 1
  have hk₃' : FloatingPoint.IsThetaProd epsM 3 k₃' := hk₃.inv
  have h1k₃' : 1 + k₃' = (1 + k₃)⁻¹ := by dsimp only [k₃']; ring
  have hx_lin : x_hat = Θ₇.toEuclideanLin (w_hat - p_hat) := WithLp.ofLp_injective 2 hx_vec
  have hp_lin : p_hat = Θ₆.toEuclideanLin (θ1_hat • z_hat) := WithLp.ofLp_injective 2 hp_vec
  have hw_eq_xp : w_hat = Θ₇⁻¹.toEuclideanLin x_hat + Θ₆.toEuclideanLin (θ1_hat • z_hat) := by
    have hinv7 := congrArg Θ₇⁻¹.toEuclideanLin hx_lin
    rw [toEuclideanLin_inv_mul hΘ₇_unit] at hinv7
    rw [← hp_lin, hinv7, sub_add_cancel]
  have hp_inv : Θ₆⁻¹.toEuclideanLin p_hat = θ1_hat • z_hat := by
    rw [hp_lin, toEuclideanLin_inv_mul hΘ₆_unit]
  set sMat : Matrix (Fin n) (Fin n) ℝ := Θ₅ * Θ₆ - (1 + k₃') • Θ₂
  set s : ℝ := dotProduct v.ofLp (Matrix.mulVec sMat z_hat.ofLp)
  have hlam_theta :
      dotProduct v.ofLp (Matrix.mulVec Θ₅ w_hat.ofLp) - θ_hat =
        (1 + k₃') * (1 + dotProduct v.ofLp (Matrix.mulVec Θ₂ z_hat.ofLp)) * θ1_hat := by
    have hmul : θ1_hat * (1 + k₃)⁻¹ *
        (1 + dotProduct v.ofLp (Matrix.mulVec Θ₂ z_hat.ofLp)) =
        dotProduct v.ofLp (Matrix.mulVec Θ₅ w_hat.ofLp) - θ_hat := by
      rw [hθ1_eq]; field_simp [hden_ne, hk₃_pos.ne']
    rw [h1k₃']; linarith only [hmul]
  have hw_mulVec : w_hat.ofLp =
      Matrix.mulVec Θ₇⁻¹ x_hat.ofLp + θ1_hat • Matrix.mulVec Θ₆ z_hat.ofLp := by
    simpa [LinearMap.map_smul] using congrArg (WithLp.ofLp (p := 2)) hw_eq_xp
  have htheta_id :
      θ_hat + (1 + k₃') * θ1_hat =
        dotProduct v.ofLp (Matrix.mulVec (Θ₅ * Θ₇⁻¹) x_hat.ofLp) + s * θ1_hat := by
    have hdot_w : dotProduct v.ofLp (Matrix.mulVec Θ₅ w_hat.ofLp) =
        dotProduct v.ofLp (Matrix.mulVec (Θ₅ * Θ₇⁻¹) x_hat.ofLp) +
          dotProduct v.ofLp (Matrix.mulVec (Θ₅ * Θ₆) z_hat.ofLp) * θ1_hat := by
      rw [hw_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
        smul_eq_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      ring
    have hs_eq : s = dotProduct v.ofLp (Matrix.mulVec (Θ₅ * Θ₆) z_hat.ofLp) -
        (1 + k₃') * dotProduct v.ofLp (Matrix.mulVec Θ₂ z_hat.ofLp) := by
      dsimp only [s, sMat]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linear_combination -hlam_theta + hdot_w - hs_eq * θ1_hat
  set ΔA : Matrix (Fin n) (Fin n) ℝ := Δ₃A + (A + Δ₃A) * (Θ₇⁻¹ - 1)
  set Δu : EuclideanSpace ℝ (Fin n) := (Θ₄ * Θ₃ - 1).toEuclideanLin u
  set Δv : EuclideanSpace ℝ (Fin n) := (Matrix.transpose (Θ₅ * Θ₇⁻¹) - 1).toEuclideanLin v
  set Δb : EuclideanSpace ℝ (Fin n) := (Θ₄ - 1).toEuclideanLin b
  set ΔG₁ : Matrix (Fin n) (Fin n) ℝ :=
    -(A + Δ₃A) * Θ₆ + (1 + k₃') • (Θ₄ * Θ₃ * (A + Δ₂A)) -
      Matrix.vecMulVec ((Θ₄ * Θ₃).toEuclideanLin u).ofLp
        ((Matrix.transpose sMat).toEuclideanLin v).ofLp
  set ΔG : Matrix (Fin n) (Fin n) ℝ := ΔG₁ * Θ₆⁻¹
  set Δg : EuclideanSpace ℝ (Fin n) :=
    Δd - ((1 + k₃') * θ1_hat) • (Θ₄ * Θ₃).toEuclideanLin Δ₁u
  have hA_eq : A + ΔA = (A + Δ₃A) * Θ₇⁻¹ := by
    dsimp only [ΔA]; rw [mul_sub, mul_one]; abel
  have hu_eq : u + Δu = (Θ₄ * Θ₃).toEuclideanLin u := by
    dsimp only [Δu]; rw [toEuclideanLin_sub_one, add_sub_cancel]
  have hv_eq : v + Δv = (Matrix.transpose (Θ₅ * Θ₇⁻¹)).toEuclideanLin v := by
    dsimp only [Δv]; rw [toEuclideanLin_sub_one, add_sub_cancel]
  have hb_eq : b + Δb = Θ₄.toEuclideanLin b := by
    dsimp only [Δb]; rw [toEuclideanLin_sub_one, add_sub_cancel]
  have hd_lin : d_hat = Θ₄.toEuclideanLin b - θ_hat • (Θ₄ * Θ₃).toEuclideanLin u := by
    have hd' : d_hat = Θ₄.toEuclideanLin (b - Θ₃.toEuclideanLin (θ_hat • u)) :=
      WithLp.ofLp_injective 2 hd_vec
    rw [hd', map_sub, LinearMap.map_smul, LinearMap.map_smul, toEuclideanLin_mul]
  have hBE :
      ((A + ΔA) + Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp).toEuclideanLin x_hat =
        b + Δb + ΔG.toEuclideanLin p_hat + Δg := by
    have hlhs1 : (A + ΔA).toEuclideanLin x_hat =
        (A + Δ₃A).toEuclideanLin w_hat - θ1_hat • ((A + Δ₃A) * Θ₆).toEuclideanLin z_hat := by
      rw [hA_eq, toEuclideanLin_mul, hw_eq_xp, LinearMap.map_add, LinearMap.map_smul,
        LinearMap.map_smul, toEuclideanLin_mul]
      abel
    have hlhs2 : (Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp).toEuclideanLin x_hat =
        (θ_hat + (1 + k₃') * θ1_hat - s * θ1_hat) • (Θ₄ * Θ₃).toEuclideanLin u := by
      rw [toEuclideanLin_vecMulVec, hv_eq, dotProduct_transpose_toEuclideanLin, hu_eq]
      congr 1; linarith only [htheta_id]
    have hΔG_p : ΔG.toEuclideanLin p_hat = θ1_hat • ΔG₁.toEuclideanLin z_hat := by
      dsimp only [ΔG]; rw [toEuclideanLin_mul, hp_inv, LinearMap.map_smul]
    have hΔG₁_z : ΔG₁.toEuclideanLin z_hat =
        -((A + Δ₃A) * Θ₆).toEuclideanLin z_hat +
          (1 + k₃') • ((Θ₄ * Θ₃).toEuclideanLin u + (Θ₄ * Θ₃).toEuclideanLin Δ₁u) -
          s • (Θ₄ * Θ₃).toEuclideanLin u := by
      dsimp only [ΔG₁]
      rw [Matrix.neg_mul, map_sub, map_add, map_neg, map_smul,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
        toEuclideanLin_mul (Θ₄ * Θ₃) (A + Δ₂A), hz_eq, LinearMap.map_add,
        toEuclideanLin_vecMulVec, dotProduct_transpose_toEuclideanLin]
    have hw_exp : (A + Δ₃A).toEuclideanLin w_hat =
        b + Δb - θ_hat • (Θ₄ * Θ₃).toEuclideanLin u + Δd := by
      rw [hw_eq, hd_lin, hb_eq]
    rw [map_add, LinearMap.add_apply, hlhs1, hlhs2, hw_exp, hΔG_p, hΔG₁_z]
    dsimp only [Δg]
    exact msm_be_vec_combine (b + Δb) Δd (((A + Δ₃A) * Θ₆).toEuclideanLin z_hat)
      ((Θ₄ * Θ₃).toEuclideanLin u) ((Θ₄ * Θ₃).toEuclideanLin Δ₁u) θ_hat θ1_hat k₃' s
  have h2_lt : ((2 : ℕ) : ℝ) * epsM < 1 := by
    have hle : ((2 : ℕ) : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 3)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle heps0) hn_eps
  have h3_lt : ((3 : ℕ) : ℝ) * epsM < 1 := by
    have hle : ((3 : ℕ) : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle heps0) hn_eps
  have hn1_lt : ((n + 1 : ℕ) : ℝ) * epsM < 1 := by
    have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 1 ≤ n + 3)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle heps0) hn_eps
  have hΘ₇_inv_sub : ‖Θ₇⁻¹ - 1‖ ≤ FloatingPoint.gammaConst 1 epsM :=
    l2_opNorm_diagPertMatrix_inv_sub_one_le_gammaConst_one heps0 heps1 hd7
  have hg1_nn : 0 ≤ FloatingPoint.gammaConst 1 epsM :=
    FloatingPoint.gammaConst_nonneg 1 heps0 (by simpa using heps1)
  have hg2_nn : 0 ≤ FloatingPoint.gammaConst 2 epsM :=
    FloatingPoint.gammaConst_nonneg 2 heps0 h2_lt
  have hg3_nn : 0 ≤ FloatingPoint.gammaConst 3 epsM :=
    FloatingPoint.gammaConst_nonneg 3 heps0 h3_lt
  have hgn1_nn : 0 ≤ FloatingPoint.gammaConst (n + 1) epsM :=
    FloatingPoint.gammaConst_nonneg (n + 1) heps0 hn1_lt
  have hgn3_nn : 0 ≤ FloatingPoint.gammaConst (n + 3) epsM :=
    FloatingPoint.gammaConst_nonneg (n + 3) heps0 hn_eps
  have hΔA_bnd :
      ‖ΔA‖ ≤ (c_s * epsM + (1 + c_s * epsM) * FloatingPoint.gammaConst 1 epsM) * ‖A‖ := by
    have h1 : ‖ΔA‖ ≤ ‖Δ₃A‖ + (‖A‖ + ‖Δ₃A‖) * ‖Θ₇⁻¹ - 1‖ := by
      dsimp only [ΔA]
      have ha := norm_add_le Δ₃A ((A + Δ₃A) * (Θ₇⁻¹ - 1))
      have hm := norm_mul_le (A + Δ₃A) (Θ₇⁻¹ - 1)
      have hb := mul_le_mul_of_nonneg_right (norm_add_le A Δ₃A) (norm_nonneg (Θ₇⁻¹ - 1))
      linarith only [ha, hm, hb]
    have hm2 : (‖A‖ + ‖Δ₃A‖) * ‖Θ₇⁻¹ - 1‖ ≤
        (‖A‖ + c_s * epsM * ‖A‖) * FloatingPoint.gammaConst 1 epsM :=
      mul_le_mul (add_le_add le_rfl hΔ₃A) hΘ₇_inv_sub (norm_nonneg _) (by positivity)
    have hring : c_s * epsM * ‖A‖ + (‖A‖ + c_s * epsM * ‖A‖) * FloatingPoint.gammaConst 1 epsM =
        (c_s * epsM + (1 + c_s * epsM) * FloatingPoint.gammaConst 1 epsM) * ‖A‖ := by ring
    linarith only [h1, hΔ₃A, hm2, hring]
  obtain ⟨d43, hΘ₄₃_eq, hd43⟩ : ∃ d43 : Fin n → ℝ,
      Θ₄ * Θ₃ = diagPertMatrix d43 ∧ ∀ i, FloatingPoint.IsThetaProd epsM 2 (d43 i) :=
    ⟨fun i ↦ (1 + d_4 i) * (1 + d_3 i) - 1, diagPertMatrix_mul d_4 d_3, fun i ↦
      (FloatingPoint.isThetaProd_of_abs_le (hd4 i)).mul
        (FloatingPoint.isThetaProd_of_abs_le (hd3 i))⟩
  have hΘ₄₃_sub : ‖Θ₄ * Θ₃ - 1‖ ≤ FloatingPoint.gammaConst 2 epsM := by
    rw [hΘ₄₃_eq]; exact l2_opNorm_diagPertMatrix_sub_one_le_gammaConst heps0 h2_lt hd43
  have hΘ₄₃_norm : ‖Θ₄ * Θ₃‖ ≤ 1 + FloatingPoint.gammaConst 2 epsM := by
    rw [hΘ₄₃_eq]; exact l2_opNorm_diagPertMatrix_le_one_add_gammaConst heps0 h2_lt hd43
  have hΔu_bnd : ‖Δu‖ ≤ FloatingPoint.gammaConst 2 epsM * ‖u‖ :=
    (l2_opNorm_toEuclideanLin_le _ u).trans (mul_le_mul_of_nonneg_right hΘ₄₃_sub (norm_nonneg u))
  obtain ⟨d57, hΘ₅₇_eq, hd57⟩ : ∃ d57 : Fin n → ℝ,
      Θ₅ * Θ₇⁻¹ = diagPertMatrix d57 ∧ ∀ i, FloatingPoint.IsThetaProd epsM (n + 1) (d57 i) := by
    have h7inv : Θ₇⁻¹ = diagPertMatrix (fun i ↦ (1 + d_7 i)⁻¹ - 1) :=
      diagPertMatrix_inv_eq fun i ↦ by linarith [(abs_le.mp (hd7 i)).1]
    exact ⟨fun i ↦ (1 + d_w i) * (1 + ((1 + d_7 i)⁻¹ - 1)) - 1,
      by rw [h7inv, diagPertMatrix_mul],
      fun i ↦ (hdw i).mul (FloatingPoint.isThetaProd_inv_of_abs_le (hd7 i))⟩
  have hΘ₅₇_sub :
      ‖Matrix.transpose (Θ₅ * Θ₇⁻¹) - 1‖ ≤ FloatingPoint.gammaConst (n + 1) epsM := by
    rw [← Matrix.transpose_one, ← Matrix.transpose_sub, l2_opNorm_transpose, hΘ₅₇_eq]
    exact l2_opNorm_diagPertMatrix_sub_one_le_gammaConst heps0 hn1_lt hd57
  have hΔv_bnd : ‖Δv‖ ≤ FloatingPoint.gammaConst (n + 1) epsM * ‖v‖ :=
    (l2_opNorm_toEuclideanLin_le _ v).trans (mul_le_mul_of_nonneg_right hΘ₅₇_sub (norm_nonneg v))
  have hΘ₄_sub : ‖Θ₄ - 1‖ ≤ epsM := l2_opNorm_diagPertMatrix_sub_one_le heps0 hd4
  have hΘ₄_norm : ‖Θ₄‖ ≤ 1 + epsM := l2_opNorm_diagPertMatrix_le heps0 hd4
  have hΘ₃_norm : ‖Θ₃‖ ≤ 1 + epsM := l2_opNorm_diagPertMatrix_le heps0 hd3
  have hΘ₆_sub : ‖1 - Θ₆‖ ≤ epsM := by
    rw [← norm_neg, neg_sub]; exact l2_opNorm_diagPertMatrix_sub_one_le heps0 hd6
  have hΘ₆_norm : ‖Θ₆‖ ≤ 1 + epsM := l2_opNorm_diagPertMatrix_le heps0 hd6
  have hΘ₆_inv : ‖Θ₆⁻¹‖ ≤ 1 / (1 - epsM) := l2_opNorm_diagPertMatrix_inv_le heps0 heps1 hd6
  have hΔb_bnd : ‖Δb‖ ≤ epsM * ‖b‖ :=
    (l2_opNorm_toEuclideanLin_le _ b).trans (mul_le_mul_of_nonneg_right hΘ₄_sub (norm_nonneg b))
  obtain ⟨h5_sub, h5_norm⟩ := l2_opNorm_prod5_sub_one_le heps0 hk₃' h3_lt hd4 hd3
  have hsMat_norm :
      ‖sMat‖ ≤ FloatingPoint.gammaConst (n + 1) epsM + FloatingPoint.gammaConst (n + 3) epsM := by
    obtain ⟨d56, hΘ₅₆_eq, hd56⟩ : ∃ d56 : Fin n → ℝ,
        Θ₅ * Θ₆ = diagPertMatrix d56 ∧ ∀ i, FloatingPoint.IsThetaProd epsM (n + 1) (d56 i) :=
      ⟨fun i ↦ (1 + d_w i) * (1 + d_6 i) - 1, diagPertMatrix_mul d_w d_6,
        fun i ↦ (hdw i).mul (FloatingPoint.isThetaProd_of_abs_le (hd6 i))⟩
    have h56_sub : ‖Θ₅ * Θ₆ - 1‖ ≤ FloatingPoint.gammaConst (n + 1) epsM := by
      rw [hΘ₅₆_eq]; exact l2_opNorm_diagPertMatrix_sub_one_le_gammaConst heps0 hn1_lt hd56
    obtain ⟨dk2, hdk2_eq, hdk2⟩ : ∃ dk2 : Fin n → ℝ, (1 + k₃') • Θ₂ = diagPertMatrix dk2 ∧
        ∀ i, FloatingPoint.IsThetaProd epsM (n + 3) (dk2 i) :=
      ⟨fun i ↦ (1 + k₃') * (1 + d_z i) - 1, smul_diagPertMatrix (1 + k₃') d_z,
        fun i ↦ by simpa [Nat.add_comm 3 n] using hk₃'.mul (hdz i)⟩
    have hk32_sub : ‖(1 + k₃') • Θ₂ - 1‖ ≤ FloatingPoint.gammaConst (n + 3) epsM := by
      rw [hdk2_eq]; exact l2_opNorm_diagPertMatrix_sub_one_le_gammaConst heps0 hn_eps hdk2
    have hsplit : sMat = (Θ₅ * Θ₆ - 1) - ((1 + k₃') • Θ₂ - 1) := by dsimp only [sMat]; abel
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add h56_sub hk32_sub)
  have hc5_nn : 0 ≤ (1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2 := by positivity
  have hc5_sub_nn : 0 ≤ (1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2 - 1 :=
    le_trans (norm_nonneg _) h5_sub
  have hΔG₁_bnd : ‖ΔG₁‖ ≤
      ((epsM + ((1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2 - 1)) +
        c_s * epsM * (1 + epsM) +
        c_s * epsM * ((1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2)) * ‖A‖ +
      (1 + FloatingPoint.gammaConst 2 epsM) *
        (FloatingPoint.gammaConst (n + 1) epsM + FloatingPoint.gammaConst (n + 3) epsM) *
        (‖u‖ * ‖v‖) := by
    have hA_term := msm_deltaG1_A_bound hc_s heps0 hc5_nn hΘ₆_sub hΘ₆_norm h5_sub h5_norm
      hΔ₃A hΔ₂A
    have huv_term := msm_deltaG1_uv_bound (u := u) (v := v)
      (by linarith only [hg2_nn]) hΘ₄₃_norm hsMat_norm
    exact (norm_sub_le _ _).trans (add_le_add hA_term huv_term)
  have hΔG_bnd : ‖ΔG‖ ≤
      (((epsM + ((1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2 - 1)) +
        c_s * epsM * (1 + epsM) +
        c_s * epsM * ((1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2)) * ‖A‖ +
        (1 + FloatingPoint.gammaConst 2 epsM) *
          (FloatingPoint.gammaConst (n + 1) epsM + FloatingPoint.gammaConst (n + 3) epsM) *
          (‖u‖ * ‖v‖)) * (1 / (1 - epsM)) :=
    (norm_mul_le ΔG₁ Θ₆⁻¹).trans (mul_le_mul hΔG₁_bnd hΘ₆_inv (norm_nonneg _) (by positivity))
  have hΔg_bnd : ‖Δg‖ ≤
      c_s * epsM * (1 + epsM) * (‖b‖ + (1 + epsM) * ‖u‖ * |θ_hat|) +
        c_s * epsM * ((1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2) *
          ‖u‖ * |θ1_hat| :=
    msm_deltag_bound hc_s heps0 hc5_nn hd_lin hΘ₃_norm hΘ₄_norm h5_norm hΔd hΔ₁u
  exact ⟨ΔA, ΔG, Δu, Δv, Δb, Δg, hBE, hΔA_bnd, hΔu_bnd, hΔv_bnd, hΔb_bnd, hΔG_bnd, hΔg_bnd⟩

/-- **Theorem 4.1 (`MSM-back-err:thm`, exact non-asymptotic form with `γ₅`)**: under
`((n + 3 : ℕ) : ℝ) * epsM < 1` and `(5 : ℝ) * epsM < 1`, establishes `(eq:BE)` together with the
exact non-asymptotic bounds of `MSM.tex` lines 1499, 1513, 1528, 1534, 1630–1642, and
1686–1694. -/
theorem msm_backward_error_exact
    {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat d_hat w_hat p_hat x_hat : EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ}
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1)
    (hn_eps : ((n + 3 : ℕ) : ℝ) * epsM < 1) (h5_eps : (5 : ℝ) * epsM < 1) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM) :
    ∃ (ΔA ΔG : Matrix (Fin n) (Fin n) ℝ) (Δu Δv Δb Δg : EuclideanSpace ℝ (Fin n)),
      ((A + ΔA) + Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp).toEuclideanLin x_hat =
        b + Δb + ΔG.toEuclideanLin p_hat + Δg ∧
      ‖ΔA‖ ≤ (c_s * epsM + (1 + c_s * epsM) * FloatingPoint.gammaConst 1 epsM) * ‖A‖ ∧
      ‖Δu‖ ≤ FloatingPoint.gammaConst 2 epsM * ‖u‖ ∧
      ‖Δv‖ ≤ FloatingPoint.gammaConst (n + 1) epsM * ‖v‖ ∧
      ‖Δb‖ ≤ epsM * ‖b‖ ∧
      ‖ΔG‖ ≤ (((epsM + FloatingPoint.gammaConst 5 epsM) + c_s * epsM * (1 + epsM) +
          c_s * epsM * (1 + FloatingPoint.gammaConst 5 epsM)) * ‖A‖ +
          (1 + FloatingPoint.gammaConst 2 epsM) *
            (FloatingPoint.gammaConst (n + 1) epsM + FloatingPoint.gammaConst (n + 3) epsM) *
            (‖u‖ * ‖v‖)) * (1 / (1 - epsM)) ∧
      ‖Δg‖ ≤ c_s * epsM * (1 + epsM) * (‖b‖ + (1 + epsM) * ‖u‖ * |θ_hat|) +
        c_s * epsM * (1 + FloatingPoint.gammaConst 5 epsM) * ‖u‖ * |θ1_hat| := by
  obtain ⟨ΔA, ΔG, Δu, Δv, Δb, Δg, hBE, hΔA, hΔu, hΔv, hΔb, hΔG, hΔg⟩ :=
    msm_backward_error_exact_sharp hc_s heps0 heps1 hn_eps hβ hmsm
  have h5_le := gamma3_mul_one_add_sq_sub_one_le_gamma5 heps0 h5_eps
  have h5_le1 : (1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2 ≤
      1 + FloatingPoint.gammaConst 5 epsM := by linarith only [h5_le]
  have h1_sub : 0 ≤ 1 / (1 - epsM) := one_div_nonneg.mpr (sub_pos.mpr heps1).le
  refine ⟨ΔA, ΔG, Δu, Δv, Δb, Δg, hBE, hΔA, hΔu, hΔv, hΔb, ?_, ?_⟩
  · have hm1 : c_s * epsM * ((1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2) ≤
        c_s * epsM * (1 + FloatingPoint.gammaConst 5 epsM) :=
      mul_le_mul_of_nonneg_left h5_le1 (by positivity)
    have hA_c : ((epsM + ((1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2 - 1)) +
        c_s * epsM * (1 + epsM) +
        c_s * epsM * ((1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2)) * ‖A‖ ≤
        ((epsM + FloatingPoint.gammaConst 5 epsM) + c_s * epsM * (1 + epsM) +
        c_s * epsM * (1 + FloatingPoint.gammaConst 5 epsM)) * ‖A‖ :=
      mul_le_mul_of_nonneg_right (by linarith only [h5_le, hm1]) (norm_nonneg A)
    exact hΔG.trans (mul_le_mul_of_nonneg_right (add_le_add hA_c le_rfl) h1_sub)
  · have hm2 : c_s * epsM * ((1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2) *
        (‖u‖ * |θ1_hat|) ≤
        c_s * epsM * (1 + FloatingPoint.gammaConst 5 epsM) * (‖u‖ * |θ1_hat|) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5_le1 (by positivity)) (by positivity)
    linarith only [hΔg, hm2]

/-- **Theorem 4.1 (`MSM-back-err:thm`, `n ≥ 2` exact form)**: when `2 ≤ n`, `((n + 3 : ℕ) : ℝ) *
epsM < 1` automatically implies `(5 : ℝ) * epsM < 1`, yielding the exact `γ₅` bounds without a
separate `5 * epsM < 1` hypothesis. -/
theorem msm_backward_error_exact_of_two_le (hn2 : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat d_hat w_hat p_hat x_hat : EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ}
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1)
    (hn_eps : ((n + 3 : ℕ) : ℝ) * epsM < 1) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM) :
    ∃ (ΔA ΔG : Matrix (Fin n) (Fin n) ℝ) (Δu Δv Δb Δg : EuclideanSpace ℝ (Fin n)),
      ((A + ΔA) + Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp).toEuclideanLin x_hat =
        b + Δb + ΔG.toEuclideanLin p_hat + Δg ∧
      ‖ΔA‖ ≤ (c_s * epsM + (1 + c_s * epsM) * FloatingPoint.gammaConst 1 epsM) * ‖A‖ ∧
      ‖Δu‖ ≤ FloatingPoint.gammaConst 2 epsM * ‖u‖ ∧
      ‖Δv‖ ≤ FloatingPoint.gammaConst (n + 1) epsM * ‖v‖ ∧
      ‖Δb‖ ≤ epsM * ‖b‖ ∧
      ‖ΔG‖ ≤ (((epsM + FloatingPoint.gammaConst 5 epsM) + c_s * epsM * (1 + epsM) +
          c_s * epsM * (1 + FloatingPoint.gammaConst 5 epsM)) * ‖A‖ +
          (1 + FloatingPoint.gammaConst 2 epsM) *
            (FloatingPoint.gammaConst (n + 1) epsM + FloatingPoint.gammaConst (n + 3) epsM) *
            (‖u‖ * ‖v‖)) * (1 / (1 - epsM)) ∧
      ‖Δg‖ ≤ c_s * epsM * (1 + epsM) * (‖b‖ + (1 + epsM) * ‖u‖ * |θ_hat|) +
        c_s * epsM * (1 + FloatingPoint.gammaConst 5 epsM) * ‖u‖ * |θ1_hat| := by
  have h5_eps : (5 : ℝ) * epsM < 1 := by
    have hle : (5 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hn2 3
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle heps0) hn_eps
  exact msm_backward_error_exact hc_s heps0 heps1 hn_eps h5_eps hβ hmsm

/-- **Theorem 4.1 (`MSM-back-err:thm`, first-order + explicit `O(epsM ^ 2)` bounds)**: when
`epsM ≤ 1 / 2` and `((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2`, establishes `(eq:BE)` with explicit
linear-plus-quadratic bounds matching `(eq:DeltaA-bound)`–`(eq:Delta-g-bound)`. -/
theorem msm_backward_error_quad
    {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat d_hat w_hat p_hat x_hat : EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ}
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2)
    (hn_half : ((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM) :
    ∃ (ΔA ΔG : Matrix (Fin n) (Fin n) ℝ) (Δu Δv Δb Δg : EuclideanSpace ℝ (Fin n)),
      ((A + ΔA) + Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp).toEuclideanLin x_hat =
        b + Δb + ΔG.toEuclideanLin p_hat + Δg ∧
      ‖ΔA‖ ≤ ((1 + c_s) * epsM + (2 + 2 * c_s) * epsM ^ 2) * ‖A‖ ∧
      ‖Δu‖ ≤ (2 * epsM + 8 * epsM ^ 2) * ‖u‖ ∧
      ‖Δv‖ ≤ (((n : ℝ) + 1) * epsM + 2 * ((n : ℝ) + 1) ^ 2 * epsM ^ 2) * ‖v‖ ∧
      ‖Δb‖ ≤ epsM * ‖b‖ ∧
      ‖ΔG‖ ≤ ((6 + 2 * c_s) * epsM + (212 + 47 * c_s) * epsM ^ 2) * ‖A‖ +
        ((2 * (n : ℝ) + 4) * epsM + (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 84) * epsM ^ 2) *
          (‖u‖ * ‖v‖) ∧
      ‖Δg‖ ≤ c_s * epsM * (‖b‖ + ‖u‖ * (|θ_hat| + |θ1_hat|)) +
        (30 * c_s) * (‖b‖ + ‖u‖ * (|θ_hat| + |θ1_hat|)) * epsM ^ 2 := by
  have heps1 : epsM < 1 := by linarith only [heps_half]
  have hn_eps : ((n + 3 : ℕ) : ℝ) * epsM < 1 := by linarith only [hn_half]
  have h3_half : (3 : ℝ) * epsM ≤ 1 / 2 := by
    have hle : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 n
    exact le_trans (mul_le_mul_of_nonneg_right hle heps0) hn_half
  have h5_eps : (5 : ℝ) * epsM < 1 := by linarith only [h3_half]
  obtain ⟨ΔA, ΔG, Δu, Δv, Δb, Δg, hBE, hΔA, hΔu, hΔv, hΔb, hΔG, hΔg⟩ :=
    msm_backward_error_exact hc_s heps0 heps1 hn_eps h5_eps hβ hmsm
  refine ⟨ΔA, ΔG, Δu, Δv, Δb, Δg, hBE, ?_, ?_, ?_, hΔb, ?_, ?_⟩
  · have hg1_q : FloatingPoint.gammaConst 1 epsM ≤ epsM + 2 * epsM ^ 2 := by
      simpa using gammaConst_le_add_two_sq (k := 1) (by simpa using heps_half)
    have hg1_l : FloatingPoint.gammaConst 1 epsM ≤ 2 * epsM := by
      simpa using FloatingPoint.gammaConst_le_two_mul 1 heps0 (by simpa using heps_half)
    have hmul : c_s * epsM * FloatingPoint.gammaConst 1 epsM ≤ c_s * epsM * (2 * epsM) :=
      mul_le_mul_of_nonneg_left hg1_l (by positivity)
    exact hΔA.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hg1_q, hmul]) (norm_nonneg A))
  · have h2_half : ((2 : ℕ) : ℝ) * epsM ≤ 1 / 2 := by
      have hle : ((2 : ℕ) : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 3)
      exact le_trans (mul_le_mul_of_nonneg_right hle heps0) hn_half
    have hg2_q : FloatingPoint.gammaConst 2 epsM ≤ 2 * epsM + 8 * epsM ^ 2 := by
      have h := gammaConst_le_add_two_sq h2_half
      norm_num at h
      exact h
    exact hΔu.trans (mul_le_mul_of_nonneg_right hg2_q (norm_nonneg u))
  · have hn1_half : ((n + 1 : ℕ) : ℝ) * epsM ≤ 1 / 2 := by
      have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n + 1 ≤ n + 3)
      exact le_trans (mul_le_mul_of_nonneg_right hle heps0) hn_half
    have hgn1_q : FloatingPoint.gammaConst (n + 1) epsM ≤
        ((n : ℝ) + 1) * epsM + 2 * ((n : ℝ) + 1) ^ 2 * epsM ^ 2 := by
      simpa [Nat.cast_add, Nat.cast_one] using gammaConst_le_add_two_sq hn1_half
    exact hΔv.trans (mul_le_mul_of_nonneg_right hgn1_q (norm_nonneg v))
  · have hGA := msm_deltaG_quad_coeff_A hc_s heps0 heps_half h3_half
    have hGuv := msm_deltaG_quad_coeff_uv heps0 heps_half hn_half
    have h1 := mul_le_mul_of_nonneg_right hGA (norm_nonneg A)
    have h2 := mul_le_mul_of_nonneg_right hGuv (by positivity : 0 ≤ ‖u‖ * ‖v‖)
    linarith only [hΔG, h1, h2,
      show (((epsM + FloatingPoint.gammaConst 5 epsM) + c_s * epsM * (1 + epsM) +
          c_s * epsM * (1 + FloatingPoint.gammaConst 5 epsM)) * ‖A‖ +
          (1 + FloatingPoint.gammaConst 2 epsM) *
            (FloatingPoint.gammaConst (n + 1) epsM + FloatingPoint.gammaConst (n + 3) epsM) *
            (‖u‖ * ‖v‖)) * (1 / (1 - epsM)) =
        (((epsM + FloatingPoint.gammaConst 5 epsM) + c_s * epsM * (1 + epsM) +
          c_s * epsM * (1 + FloatingPoint.gammaConst 5 epsM)) * (1 / (1 - epsM))) * ‖A‖ +
        (((1 + FloatingPoint.gammaConst 2 epsM) *
          (FloatingPoint.gammaConst (n + 1) epsM + FloatingPoint.gammaConst (n + 3) epsM)) *
          (1 / (1 - epsM))) * (‖u‖ * ‖v‖) by ring]
  · obtain ⟨_, hg5_l⟩ := gammaConst_five_bounds heps0 h3_half
    have hc1 : c_s * epsM * (1 + epsM) ≤ c_s * epsM + 30 * c_s * epsM ^ 2 := by nlinarith
    have hc2 : c_s * epsM * (1 + epsM) * (1 + epsM) ≤ c_s * epsM + 30 * c_s * epsM ^ 2 := by
      have hsq : (1 + epsM) * (1 + epsM) ≤ 1 + 30 * epsM := by nlinarith
      calc c_s * epsM * (1 + epsM) * (1 + epsM)
          = c_s * epsM * ((1 + epsM) * (1 + epsM)) := by ring
        _ ≤ c_s * epsM * (1 + 30 * epsM) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = c_s * epsM + 30 * c_s * epsM ^ 2 := by ring
    have hc3 : c_s * epsM * (1 + FloatingPoint.gammaConst 5 epsM) ≤
        c_s * epsM + 30 * c_s * epsM ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left (show 1 + FloatingPoint.gammaConst 5 epsM ≤ 1 + 30 * epsM
        by linarith only [hg5_l]) (by positivity : 0 ≤ c_s * epsM)
      linarith only [hm]
    have h1 := mul_le_mul_of_nonneg_right hc1 (norm_nonneg b)
    have h2 := mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ ‖u‖ * |θ_hat|)
    have h3 := mul_le_mul_of_nonneg_right hc3 (by positivity : 0 ≤ ‖u‖ * |θ1_hat|)
    linarith only [hΔg, h1, h2, h3,
      show c_s * epsM * (‖b‖ + ‖u‖ * (|θ_hat| + |θ1_hat|)) +
          (30 * c_s) * (‖b‖ + ‖u‖ * (|θ_hat| + |θ1_hat|)) * epsM ^ 2 =
        (c_s * epsM + 30 * c_s * epsM ^ 2) * ‖b‖ +
        (c_s * epsM + 30 * c_s * epsM ^ 2) * (‖u‖ * |θ_hat|) +
        (c_s * epsM + 30 * c_s * epsM ^ 2) * (‖u‖ * |θ1_hat|) by ring]

/-- **Theorem 4.1 (`MSM-back-err:thm`, `IsBigO` form for `ε`-parameterized executions)**: for any
family of MSM executions parametrized by `ε → 0⁺`, yields perturbation families satisfying
`(eq:BE)` eventually and all remainder factors `=O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2)`. -/
theorem msm_backward_error_isBigO
    {A : Matrix (Fin n) (Fin n) ℝ} {u v b : EuclideanSpace ℝ (Fin n)} {c_s : ℝ}
    (hc_s : 0 ≤ c_s)
    {y_hat z_hat d_hat w_hat p_hat x_hat : ℝ → EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat : ℝ → ℝ}
    (hβ : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), β_hat ε ≠ 0)
    (hmsm : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), IsMSMFloatOutput A u v b (y_hat ε) (z_hat ε) (d_hat ε)
      (w_hat ε) (p_hat ε) (x_hat ε) (α_hat ε) (β_hat ε) (θ_hat ε) (θ1_hat ε) c_s ε) :
    ∃ (ΔA ΔG : ℝ → Matrix (Fin n) (Fin n) ℝ)
      (Δu Δv Δb Δg : ℝ → EuclideanSpace ℝ (Fin n))
      (remA remu remv remGA remGuv remg0 : ℝ → ℝ),
      (∀ᶠ ε in 𝓝[≥] (0 : ℝ),
        ((A + ΔA ε) + Matrix.vecMulVec (u + Δu ε).ofLp (v + Δv ε).ofLp).toEuclideanLin
            (x_hat ε) = b + Δb ε + (ΔG ε).toEuclideanLin (p_hat ε) + Δg ε ∧
        0 ≤ remA ε ∧ ‖ΔA ε‖ ≤ ((1 + c_s) * ε + remA ε) * ‖A‖ ∧
        0 ≤ remu ε ∧ ‖Δu ε‖ ≤ (2 * ε + remu ε) * ‖u‖ ∧
        0 ≤ remv ε ∧ ‖Δv ε‖ ≤ (((n : ℝ) + 1) * ε + remv ε) * ‖v‖ ∧
        ‖Δb ε‖ ≤ ε * ‖b‖ ∧
        0 ≤ remGA ε ∧ 0 ≤ remGuv ε ∧
        ‖ΔG ε‖ ≤ ((6 + 2 * c_s) * ε + remGA ε) * ‖A‖ +
          ((2 * (n : ℝ) + 4) * ε + remGuv ε) * (‖u‖ * ‖v‖) ∧
        0 ≤ remg0 ε ∧
        ‖Δg ε‖ ≤ (c_s * ε + remg0 ε) * (‖b‖ + ‖u‖ * (|θ_hat ε| + |θ1_hat ε|))) ∧
      remA =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
      remu =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
      remv =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
      remGA =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
      remGuv =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
      remg0 =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  classical
  let P (ε : ℝ) (t : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : Prop :=
    ((A + t.1) + Matrix.vecMulVec (u + t.2.2.1).ofLp (v + t.2.2.2.1).ofLp).toEuclideanLin
        (x_hat ε) = b + t.2.2.2.2.1 + t.2.1.toEuclideanLin (p_hat ε) + t.2.2.2.2.2 ∧
      ‖t.1‖ ≤ ((1 + c_s) * ε + (2 + 2 * c_s) * ε ^ 2) * ‖A‖ ∧
      ‖t.2.2.1‖ ≤ (2 * ε + 8 * ε ^ 2) * ‖u‖ ∧
      ‖t.2.2.2.1‖ ≤ (((n : ℝ) + 1) * ε + 2 * ((n : ℝ) + 1) ^ 2 * ε ^ 2) * ‖v‖ ∧
      ‖t.2.2.2.2.1‖ ≤ ε * ‖b‖ ∧
      ‖t.2.1‖ ≤ ((6 + 2 * c_s) * ε + (212 + 47 * c_s) * ε ^ 2) * ‖A‖ +
        ((2 * (n : ℝ) + 4) * ε + (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 84) * ε ^ 2) *
          (‖u‖ * ‖v‖) ∧
      ‖t.2.2.2.2.2‖ ≤ c_s * ε * (‖b‖ + ‖u‖ * (|θ_hat ε| + |θ1_hat ε|)) +
        (30 * c_s) * (‖b‖ + ‖u‖ * (|θ_hat ε| + |θ1_hat ε|)) * ε ^ 2
  have hEx : ∀ ε : ℝ, ∃ t,
      (0 ≤ ε ∧ ε ≤ 1 / 2 ∧ ((n + 3 : ℕ) : ℝ) * ε ≤ 1 / 2 ∧ β_hat ε ≠ 0 ∧
        IsMSMFloatOutput A u v b (y_hat ε) (z_hat ε) (d_hat ε) (w_hat ε)
          (p_hat ε) (x_hat ε) (α_hat ε) (β_hat ε) (θ_hat ε) (θ1_hat ε) c_s ε) → P ε t := by
    intro ε
    by_cases h : 0 ≤ ε ∧ ε ≤ 1 / 2 ∧ ((n + 3 : ℕ) : ℝ) * ε ≤ 1 / 2 ∧ β_hat ε ≠ 0 ∧
        IsMSMFloatOutput A u v b (y_hat ε) (z_hat ε) (d_hat ε) (w_hat ε)
          (p_hat ε) (x_hat ε) (α_hat ε) (β_hat ε) (θ_hat ε) (θ1_hat ε) c_s ε
    · obtain ⟨ΔA, ΔG, Δu, Δv, Δb, Δg, rest⟩ :=
        msm_backward_error_quad hc_s h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      exact ⟨(ΔA, ΔG, Δu, Δv, Δb, Δg), fun _ ↦ rest⟩
    · exact ⟨0, fun h' ↦ False.elim (h h')⟩
  let t := fun ε ↦ Classical.choose (hEx ε)
  refine ⟨fun ε ↦ (t ε).1, fun ε ↦ (t ε).2.1, fun ε ↦ (t ε).2.2.1, fun ε ↦ (t ε).2.2.2.1,
    fun ε ↦ (t ε).2.2.2.2.1, fun ε ↦ (t ε).2.2.2.2.2,
    fun ε ↦ (2 + 2 * c_s) * ε ^ 2, fun ε ↦ 8 * ε ^ 2,
    fun ε ↦ 2 * ((n : ℝ) + 1) ^ 2 * ε ^ 2, fun ε ↦ (212 + 47 * c_s) * ε ^ 2,
    fun ε ↦ (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 84) * ε ^ 2, fun ε ↦ (30 * c_s) * ε ^ 2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_half_nhdsWithin n, hβ, hmsm] with ε hhalf hβε hmsme
    obtain ⟨hBE, hA, hu, hv, hb, hG, hg⟩ :=
      Classical.choose_spec (hEx ε) ⟨hhalf.1, hhalf.2.1, hhalf.2.2, hβε, hmsme⟩
    exact ⟨hBE, by positivity, hA, by positivity, hu, by positivity, hv, hb,
      by positivity, by positivity, hG, by positivity, by linarith only [hg]⟩
  · exact (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) _).const_mul_left _
  · exact (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) _).const_mul_left _
  · exact (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) _).const_mul_left _
  · exact (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) _).const_mul_left _
  · exact (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) _).const_mul_left _
  · exact (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) _).const_mul_left _

/-- **Theorem 4.1 (`MSM-back-err:thm`, bounded-scalar `IsBigO` form)**: when
`|θ_hat ε| + |θ1_hat ε|` is eventually bounded above as `ε → 0⁺`, `‖Δg ε‖` satisfies
`(eq:Delta-g-bound)` with additive remainder `remg =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2)`. -/
theorem msm_backward_error_isBigO_of_bounded
    {A : Matrix (Fin n) (Fin n) ℝ} {u v b : EuclideanSpace ℝ (Fin n)} {c_s : ℝ}
    (hc_s : 0 ≤ c_s)
    {y_hat z_hat d_hat w_hat p_hat x_hat : ℝ → EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat : ℝ → ℝ}
    (hβ : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), β_hat ε ≠ 0)
    (hmsm : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), IsMSMFloatOutput A u v b (y_hat ε) (z_hat ε) (d_hat ε)
      (w_hat ε) (p_hat ε) (x_hat ε) (α_hat ε) (β_hat ε) (θ_hat ε) (θ1_hat ε) c_s ε)
    (hθ_bdd : Filter.IsBoundedUnder (· ≤ ·) (𝓝[≥] (0 : ℝ))
      (fun ε ↦ |θ_hat ε| + |θ1_hat ε|)) :
    ∃ (ΔA ΔG : ℝ → Matrix (Fin n) (Fin n) ℝ)
      (Δu Δv Δb Δg : ℝ → EuclideanSpace ℝ (Fin n))
      (remA remu remv remGA remGuv remg : ℝ → ℝ),
      (∀ᶠ ε in 𝓝[≥] (0 : ℝ),
        ((A + ΔA ε) + Matrix.vecMulVec (u + Δu ε).ofLp (v + Δv ε).ofLp).toEuclideanLin
            (x_hat ε) = b + Δb ε + (ΔG ε).toEuclideanLin (p_hat ε) + Δg ε ∧
        ‖ΔA ε‖ ≤ ((1 + c_s) * ε + remA ε) * ‖A‖ ∧
        ‖Δu ε‖ ≤ (2 * ε + remu ε) * ‖u‖ ∧
        ‖Δv ε‖ ≤ (((n : ℝ) + 1) * ε + remv ε) * ‖v‖ ∧
        ‖Δb ε‖ ≤ ε * ‖b‖ ∧
        ‖ΔG ε‖ ≤ ((6 + 2 * c_s) * ε + remGA ε) * ‖A‖ +
          ((2 * (n : ℝ) + 4) * ε + remGuv ε) * (‖u‖ * ‖v‖) ∧
        ‖Δg ε‖ ≤ c_s * ε * (‖b‖ + ‖u‖ * (|θ_hat ε| + |θ1_hat ε|)) + remg ε) ∧
      remA =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
      remu =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
      remv =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
      remGA =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
      remGuv =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
      remg =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  obtain ⟨ΔA, ΔG, Δu, Δv, Δb, Δg, remA, remu, remv, remGA, remGuv, remg0,
    hev, hA, hu, hv, hGA, hGuv, hg0⟩ := msm_backward_error_isBigO hc_s hβ hmsm
  let remg : ℝ → ℝ := fun ε ↦ remg0 ε * (‖b‖ + ‖u‖ * (|θ_hat ε| + |θ1_hat ε|))
  refine ⟨ΔA, ΔG, Δu, Δv, Δb, Δg, remA, remu, remv, remGA, remGuv, remg,
    ?_, hA, hu, hv, hGA, hGuv, ?_⟩
  · filter_upwards [hev] with ε ⟨hBE, _, hΔA, _, hΔu, _, hΔv, hΔb, _, _, hΔG, _, hΔg⟩
    exact ⟨hBE, hΔA, hΔu, hΔv, hΔb, hΔG, by dsimp only [remg]; linarith only [hΔg]⟩
  · obtain ⟨M, hM⟩ := hθ_bdd
    obtain ⟨C0, hC0⟩ := Asymptotics.isBigO_iff.mp hg0
    refine Asymptotics.isBigO_iff.mpr ⟨max C0 0 * (‖b‖ + ‖u‖ * max M 0), ?_⟩
    filter_upwards [hM, hC0] with ε hMε hC0ε
    have hK_nn : 0 ≤ ‖b‖ + ‖u‖ * (|θ_hat ε| + |θ1_hat ε|) := by positivity
    have hK_le : ‖b‖ + ‖u‖ * (|θ_hat ε| + |θ1_hat ε|) ≤ ‖b‖ + ‖u‖ * max M 0 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_trans hMε (le_max_left M 0)) (norm_nonneg u))
    have hC_le : ‖remg0 ε‖ ≤ max C0 0 * ‖ε ^ 2‖ :=
      hC0ε.trans (mul_le_mul_of_nonneg_right (le_max_left C0 0) (norm_nonneg _))
    rw [show remg ε = remg0 ε * (‖b‖ + ‖u‖ * (|θ_hat ε| + |θ1_hat ε|)) from rfl,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
    exact (mul_le_mul hC_le hK_le hK_nn (by positivity)).trans_eq (by ring)

end Theorem41

/-! ### Rank-one update perturbation `ΔB` bounds -/

section DeltaB
variable {n : ℕ}

/-- Algebraic decomposition of the rank-one update perturbation
`((A + ΔA) + (u + Δu)(v + Δv)^T) = (A + u v^T) + (ΔA + u Δv^T + Δu v^T + Δu Δv^T)`. -/
theorem rankOnePerturbed_add_perturbation_eq (A ΔA : Matrix (Fin n) (Fin n) ℝ)
    (u Δu v Δv : EuclideanSpace ℝ (Fin n)) :
    (A + ΔA) + Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp =
      rankOnePerturbed A u v +
        (ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
          Matrix.vecMulVec Δu.ofLp Δv.ofLp) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, WithLp.ofLp_add, Pi.add_apply,
    rankOnePerturbed_apply]
  ring

private lemma l2_opNorm_deltaB_tri (ΔA : Matrix (Fin n) (Fin n) ℝ)
    (u Δu v Δv : EuclideanSpace ℝ (Fin n)) :
    ‖ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
        Matrix.vecMulVec Δu.ofLp Δv.ofLp‖ ≤
      ‖ΔA‖ + ‖u‖ * ‖Δv‖ + ‖Δu‖ * ‖v‖ + ‖Δu‖ * ‖Δv‖ := by
  have ht1 := norm_add_le
    (ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp)
    (Matrix.vecMulVec Δu.ofLp Δv.ofLp)
  have ht2 := norm_add_le (ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp) (Matrix.vecMulVec Δu.ofLp v.ofLp)
  have ht3 := norm_add_le ΔA (Matrix.vecMulVec u.ofLp Δv.ofLp)
  linarith [l2_opNorm_vecMulVec_le u Δv, l2_opNorm_vecMulVec_le Δu v, l2_opNorm_vecMulVec_le Δu Δv]

/-- Spectral norm bound for `ΔB = ΔA + u Δv^T + Δu v^T + Δu Δv^T` from exact non-asymptotic
perturbation bounds. -/
theorem l2_opNorm_msmDeltaB_exact_le {A ΔA : Matrix (Fin n) (Fin n) ℝ}
    {u Δu v Δv : EuclideanSpace ℝ (Fin n)} {c_s epsM : ℝ}
    (hΔA : ‖ΔA‖ ≤ (c_s * epsM + (1 + c_s * epsM) * FloatingPoint.gammaConst 1 epsM) * ‖A‖)
    (hΔu : ‖Δu‖ ≤ FloatingPoint.gammaConst 2 epsM * ‖u‖)
    (hΔv : ‖Δv‖ ≤ FloatingPoint.gammaConst (n + 1) epsM * ‖v‖) :
    ‖ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
        Matrix.vecMulVec Δu.ofLp Δv.ofLp‖ ≤
      (c_s * epsM + (1 + c_s * epsM) * FloatingPoint.gammaConst 1 epsM) * ‖A‖ +
        (FloatingPoint.gammaConst 2 epsM + FloatingPoint.gammaConst (n + 1) epsM +
          FloatingPoint.gammaConst 2 epsM * FloatingPoint.gammaConst (n + 1) epsM) *
          (‖u‖ * ‖v‖) := by
  have htri := l2_opNorm_deltaB_tri ΔA u Δu v Δv
  have h1 : ‖u‖ * ‖Δv‖ ≤ FloatingPoint.gammaConst (n + 1) epsM * (‖u‖ * ‖v‖) :=
    (mul_le_mul_of_nonneg_left hΔv (norm_nonneg u)).trans_eq (by ring)
  have h2 : ‖Δu‖ * ‖v‖ ≤ FloatingPoint.gammaConst 2 epsM * (‖u‖ * ‖v‖) :=
    (mul_le_mul_of_nonneg_right hΔu (norm_nonneg v)).trans_eq (by ring)
  have h3 : ‖Δu‖ * ‖Δv‖ ≤
      (FloatingPoint.gammaConst 2 epsM * FloatingPoint.gammaConst (n + 1) epsM) *
        (‖u‖ * ‖v‖) :=
    (mul_le_mul hΔu hΔv (norm_nonneg _) (le_trans (norm_nonneg _) hΔu)).trans_eq (by ring)
  linarith only [htri, hΔA, h1, h2, h3]

/-- First-order + explicit quadratic remainder bound for `ΔB = ΔA + u Δv^T + Δu v^T + Δu Δv^T`
when `0 ≤ c_s`, `0 ≤ epsM`, and `((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2`. -/
theorem l2_opNorm_msmDeltaB_quad_le {A ΔA : Matrix (Fin n) (Fin n) ℝ}
    {u Δu v Δv : EuclideanSpace ℝ (Fin n)} {c_s epsM : ℝ}
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (hn_half : ((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2)
    (hΔA : ‖ΔA‖ ≤ ((1 + c_s) * epsM + (2 + 2 * c_s) * epsM ^ 2) * ‖A‖)
    (hΔu : ‖Δu‖ ≤ (2 * epsM + 8 * epsM ^ 2) * ‖u‖)
    (hΔv : ‖Δv‖ ≤ (((n : ℝ) + 1) * epsM + 2 * ((n : ℝ) + 1) ^ 2 * epsM ^ 2) * ‖v‖) :
    ‖ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
        Matrix.vecMulVec Δu.ofLp Δv.ofLp‖ ≤
      (((n : ℝ) + 3 + c_s) * epsM +
          (2 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 2 * c_s + 20) * epsM ^ 2) *
        (‖A‖ + ‖u‖ * ‖v‖) := by
  have htri := l2_opNorm_deltaB_tri ΔA u Δu v Δv
  have h2_half : 2 * epsM ≤ 1 / 2 := by
    have hle : (2 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 3)
    exact le_trans (mul_le_mul_of_nonneg_right hle heps0) hn_half
  have hn1_half : ((n : ℝ) + 1) * epsM ≤ 1 / 2 := by
    have hle : ((n : ℝ) + 1) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 3)
    exact le_trans (mul_le_mul_of_nonneg_right hle heps0) hn_half
  have hu_lin : 2 * epsM + 8 * epsM ^ 2 ≤ 4 * epsM := by
    have h4 : epsM ≤ 1 / 4 := by linarith only [h2_half]
    nlinarith
  have hv_lin : ((n : ℝ) + 1) * epsM + 2 * ((n : ℝ) + 1) ^ 2 * epsM ^ 2 ≤
      2 * ((n : ℝ) + 1) * epsM := by
    have hsq : 2 * ((n : ℝ) + 1) ^ 2 * epsM ^ 2 ≤ ((n : ℝ) + 1) * epsM := by
      calc 2 * ((n : ℝ) + 1) ^ 2 * epsM ^ 2
          = (2 * (((n : ℝ) + 1) * epsM)) * (((n : ℝ) + 1) * epsM) := by ring
        _ ≤ 1 * (((n : ℝ) + 1) * epsM) :=
            mul_le_mul_of_nonneg_right (by linarith only [hn1_half]) (by positivity)
        _ = ((n : ℝ) + 1) * epsM := one_mul _
    linarith only [hsq]
  have hΔuΔv : ‖Δu‖ * ‖Δv‖ ≤ 8 * ((n : ℝ) + 1) * epsM ^ 2 * (‖u‖ * ‖v‖) := by
    have hu1 := hΔu.trans (mul_le_mul_of_nonneg_right hu_lin (norm_nonneg u))
    have hv1 := hΔv.trans (mul_le_mul_of_nonneg_right hv_lin (norm_nonneg v))
    exact (mul_le_mul hu1 hv1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h1 : ‖u‖ * ‖Δv‖ ≤
      (((n : ℝ) + 1) * epsM + 2 * ((n : ℝ) + 1) ^ 2 * epsM ^ 2) * (‖u‖ * ‖v‖) :=
    (mul_le_mul_of_nonneg_left hΔv (norm_nonneg u)).trans_eq (by ring)
  have h2 : ‖Δu‖ * ‖v‖ ≤ (2 * epsM + 8 * epsM ^ 2) * (‖u‖ * ‖v‖) :=
    (mul_le_mul_of_nonneg_right hΔu (norm_nonneg v)).trans_eq (by ring)
  have hA_le : ‖ΔA‖ ≤ (((n : ℝ) + 3 + c_s) * epsM +
      (2 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 2 * c_s + 20) * epsM ^ 2) * ‖A‖ := by
    refine hΔA.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg A))
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have huv_le : ‖u‖ * ‖Δv‖ + ‖Δu‖ * ‖v‖ + ‖Δu‖ * ‖Δv‖ ≤ (((n : ℝ) + 3 + c_s) * epsM +
      (2 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 2 * c_s + 20) * epsM ^ 2) * (‖u‖ * ‖v‖) := by
    have hc : (((n : ℝ) + 3) * epsM + (2 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 18) * epsM ^ 2) *
          (‖u‖ * ‖v‖) ≤
        (((n : ℝ) + 3 + c_s) * epsM +
          (2 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 2 * c_s + 20) * epsM ^ 2) * (‖u‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith only [h1, h2, hΔuΔv, hc,
      show (((n : ℝ) + 1) * epsM + 2 * ((n : ℝ) + 1) ^ 2 * epsM ^ 2) * (‖u‖ * ‖v‖) +
          (2 * epsM + 8 * epsM ^ 2) * (‖u‖ * ‖v‖) +
          8 * ((n : ℝ) + 1) * epsM ^ 2 * (‖u‖ * ‖v‖) =
        (((n : ℝ) + 3) * epsM + (2 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 18) * epsM ^ 2) *
          (‖u‖ * ‖v‖) by ring]
  linarith only [htri, hA_le, huv_le]

end DeltaB

/-! ### Theorem 4.2 (`MSM_BackErrBnd:eq`): Residual and Rigal–Gaches backward error bounds -/

section Theorem42
variable {n : ℕ}

private lemma msm_residual_le_of_eq_BE {A ΔA ΔG : Matrix (Fin n) (Fin n) ℝ}
    {u Δu v Δv b Δb Δg p_hat x_hat : EuclideanSpace ℝ (Fin n)}
    (hBE : ((A + ΔA) + Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp).toEuclideanLin x_hat =
      b + Δb + ΔG.toEuclideanLin p_hat + Δg) :
    let ΔB := ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
      Matrix.vecMulVec Δu.ofLp Δv.ofLp
    ‖(rankOnePerturbed A u v).linearResidual b x_hat‖ ≤
      ‖ΔB‖ * ‖x_hat‖ + ‖Δb‖ + ‖ΔG‖ * ‖p_hat‖ + ‖Δg‖ := by
  dsimp only
  set ΔB := ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
    Matrix.vecMulVec Δu.ofLp Δv.ofLp
  have hB : (A + ΔA) + Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp =
      rankOnePerturbed A u v + ΔB := rankOnePerturbed_add_perturbation_eq A ΔA u Δu v Δv
  rw [hB, map_add, LinearMap.add_apply] at hBE
  have hres : (rankOnePerturbed A u v).linearResidual b x_hat =
      ΔB.toEuclideanLin x_hat - Δb - ΔG.toEuclideanLin p_hat - Δg := by
    rw [Matrix.linearResidual_def]
    exact eq_sub_of_add_eq' (by linear_combination (norm := abel) -hBE)
  rw [hres]
  have ht1 := norm_sub_le (ΔB.toEuclideanLin x_hat - Δb - ΔG.toEuclideanLin p_hat) Δg
  have ht2 := norm_sub_le (ΔB.toEuclideanLin x_hat - Δb) (ΔG.toEuclideanLin p_hat)
  have ht3 := norm_sub_le (ΔB.toEuclideanLin x_hat) Δb
  linarith [l2_opNorm_toEuclideanLin_le ΔB x_hat, l2_opNorm_toEuclideanLin_le ΔG p_hat]

private lemma normwiseBackwardError_le_div_of_residual_le {B : Matrix (Fin n) (Fin n) ℝ}
    {b x_hat : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hres : ‖B.linearResidual b x_hat‖ ≤ R) :
    B.normwiseBackwardError b x_hat ‖B‖ ‖b‖ ≤ R / (‖B‖ * ‖x_hat‖ + ‖b‖) := by
  by_cases hden : 0 < ‖B‖ * ‖x_hat‖ + ‖b‖
  · rw [B.normwiseBackwardError_of_pos b x_hat hden, ← B.linearResidual_def]
    exact div_le_div_of_nonneg_right hres hden.le
  · have hden0 : ‖B‖ * ‖x_hat‖ + ‖b‖ = 0 := le_antisymm (not_lt.mp hden) (by positivity)
    rw [B.normwiseBackwardError_of_not_pos b x_hat hden, hden0, div_zero]

private lemma msm_res_bw_of_bounds {A ΔA ΔG : Matrix (Fin n) (Fin n) ℝ}
    {u Δu v Δv b Δb Δg p_hat x_hat : EuclideanSpace ℝ (Fin n)}
    {cB cb cG cg1 cg2 : ℝ}
    (hBE : ((A + ΔA) + Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp).toEuclideanLin x_hat =
      b + Δb + ΔG.toEuclideanLin p_hat + Δg)
    (hΔB : ‖ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
      Matrix.vecMulVec Δu.ofLp Δv.ofLp‖ ≤ cB)
    (hΔb : ‖Δb‖ ≤ cb) (hΔG : ‖ΔG‖ ≤ cG) (hΔg : ‖Δg‖ ≤ cg1 + cg2) :
    let B := rankOnePerturbed A u v
    let R := cB * ‖x_hat‖ + cb + cG * ‖p_hat‖ + cg1 + cg2
    ‖B.linearResidual b x_hat‖ ≤ R ∧
      B.normwiseBackwardError b x_hat ‖B‖ ‖b‖ ≤ R / (‖B‖ * ‖x_hat‖ + ‖b‖) := by
  dsimp only
  have hres := msm_residual_le_of_eq_BE hBE
  have hx := mul_le_mul_of_nonneg_right hΔB (norm_nonneg x_hat)
  have hp := mul_le_mul_of_nonneg_right hΔG (norm_nonneg p_hat)
  have hres_le : ‖(rankOnePerturbed A u v).linearResidual b x_hat‖ ≤
      cB * ‖x_hat‖ + cb + cG * ‖p_hat‖ + cg1 + cg2 := by linarith only [hres, hx, hΔb, hp, hΔg]
  exact ⟨hres_le, normwiseBackwardError_le_div_of_residual_le hres_le⟩

/-- **Theorem 4.2 (`MSM_BackErrBnd:eq`, universal exact non-asymptotic form)**: establishes exact
non-asymptotic residual and Rigal–Gaches backward error bounds valid for all `n : ℕ` under
`((n + 3 : ℕ) : ℝ) * epsM < 1`. -/
theorem msm_residual_and_backward_error_exact_sharp
    {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat d_hat w_hat p_hat x_hat : EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ}
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1)
    (hn_eps : ((n + 3 : ℕ) : ℝ) * epsM < 1) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM) :
    let B := rankOnePerturbed A u v
    let R :=
      ((c_s * epsM + (1 + c_s * epsM) * FloatingPoint.gammaConst 1 epsM) * ‖A‖ +
          (FloatingPoint.gammaConst 2 epsM + FloatingPoint.gammaConst (n + 1) epsM +
            FloatingPoint.gammaConst 2 epsM * FloatingPoint.gammaConst (n + 1) epsM) *
            (‖u‖ * ‖v‖)) * ‖x_hat‖ +
      epsM * ‖b‖ +
      ((((epsM + ((1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2 - 1)) +
          c_s * epsM * (1 + epsM) +
          c_s * epsM * ((1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2)) * ‖A‖ +
          (1 + FloatingPoint.gammaConst 2 epsM) *
            (FloatingPoint.gammaConst (n + 1) epsM + FloatingPoint.gammaConst (n + 3) epsM) *
            (‖u‖ * ‖v‖)) * (1 / (1 - epsM))) * ‖p_hat‖ +
      c_s * epsM * (1 + epsM) * (‖b‖ + (1 + epsM) * ‖u‖ * |θ_hat|) +
      c_s * epsM * ((1 + FloatingPoint.gammaConst 3 epsM) * (1 + epsM) ^ 2) * ‖u‖ * |θ1_hat|
    ‖B.linearResidual b x_hat‖ ≤ R ∧
      B.normwiseBackwardError b x_hat ‖B‖ ‖b‖ ≤ R / (‖B‖ * ‖x_hat‖ + ‖b‖) := by
  obtain ⟨_, _, _, _, _, _, hBE, hΔA, hΔu, hΔv, hΔb, hΔG, hΔg⟩ :=
    msm_backward_error_exact_sharp hc_s heps0 heps1 hn_eps hβ hmsm
  exact msm_res_bw_of_bounds hBE (l2_opNorm_msmDeltaB_exact_le hΔA hΔu hΔv) hΔb hΔG hΔg

/-- **Theorem 4.2 (`MSM_BackErrBnd:eq`, exact non-asymptotic form with `γ₅`)**: under
`((n + 3 : ℕ) : ℝ) * epsM < 1` and `(5 : ℝ) * epsM < 1`, establishes exact non-asymptotic bounds
on both the residual and `normwiseBackwardError`. -/
theorem msm_residual_and_backward_error_exact
    {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat d_hat w_hat p_hat x_hat : EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ}
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1)
    (hn_eps : ((n + 3 : ℕ) : ℝ) * epsM < 1) (h5_eps : (5 : ℝ) * epsM < 1) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM) :
    let B := rankOnePerturbed A u v
    let R :=
      ((c_s * epsM + (1 + c_s * epsM) * FloatingPoint.gammaConst 1 epsM) * ‖A‖ +
          (FloatingPoint.gammaConst 2 epsM + FloatingPoint.gammaConst (n + 1) epsM +
            FloatingPoint.gammaConst 2 epsM * FloatingPoint.gammaConst (n + 1) epsM) *
            (‖u‖ * ‖v‖)) * ‖x_hat‖ +
      epsM * ‖b‖ +
      ((((epsM + FloatingPoint.gammaConst 5 epsM) + c_s * epsM * (1 + epsM) +
          c_s * epsM * (1 + FloatingPoint.gammaConst 5 epsM)) * ‖A‖ +
          (1 + FloatingPoint.gammaConst 2 epsM) *
            (FloatingPoint.gammaConst (n + 1) epsM + FloatingPoint.gammaConst (n + 3) epsM) *
            (‖u‖ * ‖v‖)) * (1 / (1 - epsM))) * ‖p_hat‖ +
      c_s * epsM * (1 + epsM) * (‖b‖ + (1 + epsM) * ‖u‖ * |θ_hat|) +
      c_s * epsM * (1 + FloatingPoint.gammaConst 5 epsM) * ‖u‖ * |θ1_hat|
    ‖B.linearResidual b x_hat‖ ≤ R ∧
      B.normwiseBackwardError b x_hat ‖B‖ ‖b‖ ≤ R / (‖B‖ * ‖x_hat‖ + ‖b‖) := by
  obtain ⟨_, _, _, _, _, _, hBE, hΔA, hΔu, hΔv, hΔb, hΔG, hΔg⟩ :=
    msm_backward_error_exact hc_s heps0 heps1 hn_eps h5_eps hβ hmsm
  exact msm_res_bw_of_bounds hBE (l2_opNorm_msmDeltaB_exact_le hΔA hΔu hΔv) hΔb hΔG hΔg

/-- **Theorem 4.2 (`MSM_BackErrBnd:eq`, first-order + explicit `O(epsM ^ 2)` bounds)**: under
`[NeZero n]`, `epsM ≤ 1 / 2`, and `((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2`, proves both the residual
bound (`MSM.tex` lines 1734–1736) and the Rigal–Gaches backward error bound `(MSM_BackErrBnd:eq)`
with explicit quadratic remainder. -/
theorem msm_residual_and_backward_error_quad [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat d_hat w_hat p_hat x_hat : EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat c_s epsM : ℝ}
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps_half : epsM ≤ 1 / 2)
    (hn_half : ((n + 3 : ℕ) : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hmsm : IsMSMFloatOutput A u v b y_hat z_hat d_hat w_hat p_hat x_hat
      α_hat β_hat θ_hat θ1_hat c_s epsM) :
    let B := rankOnePerturbed A u v
    let C_res := 4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 296
    let Q := (‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat‖ + ‖p_hat‖) + ‖b‖ + ‖u‖ * (|θ_hat| + |θ1_hat|)
    ‖B.linearResidual b x_hat‖ ≤
        epsM * (2 * (n : ℝ) + 4 + 2 * c_s) * ((‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat‖ + ‖p_hat‖)) +
          epsM * (1 + c_s) * (‖u‖ * (|θ_hat| + |θ1_hat|) + ‖b‖) +
          C_res * Q * epsM ^ 2 ∧
      B.normwiseBackwardError b x_hat ‖B‖ ‖b‖ ≤
        epsM * (2 * (n : ℝ) + 4 + 2 * c_s) *
            (((‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat‖ + ‖p_hat‖)) / (‖B‖ * ‖x_hat‖ + ‖b‖)) +
          epsM * (1 + c_s) * ((‖u‖ * (|θ_hat| + |θ1_hat|) + ‖b‖) / (‖B‖ * ‖x_hat‖ + ‖b‖)) +
          (C_res * Q * epsM ^ 2) / (‖B‖ * ‖x_hat‖ + ‖b‖) := by
  dsimp only
  obtain ⟨ΔA, ΔG, Δu, Δv, Δb, Δg, hBE, hΔA, hΔu, hΔv, hΔb, hΔG, hΔg⟩ :=
    msm_backward_error_quad hc_s heps0 heps_half hn_half hβ hmsm
  have hres := msm_residual_le_of_eq_BE hBE
  have hΔB := l2_opNorm_msmDeltaB_quad_le hc_s heps0 hn_half hΔA hΔu hΔv
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_neZero n
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hGA_le : (6 + 2 * c_s) * epsM + (212 + 47 * c_s) * epsM ^ 2 ≤
      (2 * (n : ℝ) + 4 + 2 * c_s) * epsM +
        (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 296) * epsM ^ 2 := by
    have : 0 ≤ 4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) := by positivity
    nlinarith
  have hGuv_le : (2 * (n : ℝ) + 4) * epsM + (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 84) * epsM ^ 2 ≤
      (2 * (n : ℝ) + 4 + 2 * c_s) * epsM +
        (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 296) * epsM ^ 2 := by
    have : 0 ≤ 47 * c_s * epsM ^ 2 := by positivity
    nlinarith
  have hΔG_comb : ‖ΔG‖ ≤
      ((2 * (n : ℝ) + 4 + 2 * c_s) * epsM +
        (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 296) * epsM ^ 2) * (‖A‖ + ‖u‖ * ‖v‖) := by
    have h1 := mul_le_mul_of_nonneg_right hGA_le (norm_nonneg A)
    have h2 := mul_le_mul_of_nonneg_right hGuv_le (by positivity : 0 ≤ ‖u‖ * ‖v‖)
    linarith only [hΔG, h1, h2,
      show ((2 * (n : ℝ) + 4 + 2 * c_s) * epsM +
          (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 296) * epsM ^ 2) * (‖A‖ + ‖u‖ * ‖v‖) =
        ((2 * (n : ℝ) + 4 + 2 * c_s) * epsM +
          (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 296) * epsM ^ 2) * ‖A‖ +
        ((2 * (n : ℝ) + 4 + 2 * c_s) * epsM +
          (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 296) * epsM ^ 2) * (‖u‖ * ‖v‖) by ring]
  have hΔB_comb :
      ‖ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
          Matrix.vecMulVec Δu.ofLp Δv.ofLp‖ ≤
        ((2 * (n : ℝ) + 4 + 2 * c_s) * epsM +
          (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 296) * epsM ^ 2) * (‖A‖ + ‖u‖ * ‖v‖) := by
    refine hΔB.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : 2 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 2 * c_s + 20 ≤
        4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 296 := by nlinarith
    nlinarith [sq_nonneg epsM]
  have hΔb_Δg : ‖Δb‖ + ‖Δg‖ ≤
      epsM * (1 + c_s) * (‖u‖ * (|θ_hat| + |θ1_hat|) + ‖b‖) +
        (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 296) *
          (‖b‖ + ‖u‖ * (|θ_hat| + |θ1_hat|)) * epsM ^ 2 := by
    have h1 : 0 ≤ epsM * (‖u‖ * (|θ_hat| + |θ1_hat|)) := by positivity
    have h30 : 30 * c_s ≤ 4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 296 := by nlinarith
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h30 (by positivity : 0 ≤ ‖b‖ + ‖u‖ * (|θ_hat| + |θ1_hat|)))
      (sq_nonneg epsM)
    linarith only [hΔb, hΔg, h1, hm,
      show c_s * epsM * (‖b‖ + ‖u‖ * (|θ_hat| + |θ1_hat|)) + epsM * ‖b‖ +
          epsM * (‖u‖ * (|θ_hat| + |θ1_hat|)) =
        epsM * (1 + c_s) * (‖u‖ * (|θ_hat| + |θ1_hat|) + ‖b‖) by ring]
  have hx_term := mul_le_mul_of_nonneg_right hΔB_comb (norm_nonneg x_hat)
  have hp_term := mul_le_mul_of_nonneg_right hΔG_comb (norm_nonneg p_hat)
  have hres_le : ‖(rankOnePerturbed A u v).linearResidual b x_hat‖ ≤
      epsM * (2 * (n : ℝ) + 4 + 2 * c_s) * ((‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat‖ + ‖p_hat‖)) +
        epsM * (1 + c_s) * (‖u‖ * (|θ_hat| + |θ1_hat|) + ‖b‖) +
        (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 296) *
          ((‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat‖ + ‖p_hat‖) + ‖b‖ + ‖u‖ * (|θ_hat| + |θ1_hat|)) *
          epsM ^ 2 := by
    linarith only [hres, hx_term, hp_term, hΔb_Δg,
      show ((2 * (n : ℝ) + 4 + 2 * c_s) * epsM +
            (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 296) * epsM ^ 2) *
            (‖A‖ + ‖u‖ * ‖v‖) * ‖x_hat‖ +
          ((2 * (n : ℝ) + 4 + 2 * c_s) * epsM +
            (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 296) * epsM ^ 2) *
            (‖A‖ + ‖u‖ * ‖v‖) * ‖p_hat‖ +
          (epsM * (1 + c_s) * (‖u‖ * (|θ_hat| + |θ1_hat|) + ‖b‖) +
            (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 296) *
              (‖b‖ + ‖u‖ * (|θ_hat| + |θ1_hat|)) * epsM ^ 2) =
        epsM * (2 * (n : ℝ) + 4 + 2 * c_s) * ((‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat‖ + ‖p_hat‖)) +
        epsM * (1 + c_s) * (‖u‖ * (|θ_hat| + |θ1_hat|) + ‖b‖) +
        (4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 296) *
          ((‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat‖ + ‖p_hat‖) + ‖b‖ + ‖u‖ * (|θ_hat| + |θ1_hat|)) *
          epsM ^ 2 by ring]
  exact ⟨hres_le, (normwiseBackwardError_le_div_of_residual_le hres_le).trans_eq
    (res_div_split _ _ _ _ _ _ _)⟩

/-- **Theorem 4.2 (`MSM_BackErrBnd:eq`, general `IsBigO` form)**: for any `ε`-parameterized family
of MSM executions under `[NeZero n]`, establishes both the residual and backward error bounds with
`=O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2)` relative quadratic remainder factors. -/
theorem msm_residual_and_backward_error_isBigO [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {u v b : EuclideanSpace ℝ (Fin n)} {c_s : ℝ}
    (hc_s : 0 ≤ c_s)
    {y_hat z_hat d_hat w_hat p_hat x_hat : ℝ → EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat : ℝ → ℝ}
    (hβ : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), β_hat ε ≠ 0)
    (hmsm : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), IsMSMFloatOutput A u v b (y_hat ε) (z_hat ε) (d_hat ε)
      (w_hat ε) (p_hat ε) (x_hat ε) (α_hat ε) (β_hat ε) (θ_hat ε) (θ1_hat ε) c_s ε) :
    let B := rankOnePerturbed A u v
    ∃ rem : ℝ → ℝ,
      (∀ᶠ ε in 𝓝[≥] (0 : ℝ),
        0 ≤ rem ε ∧
        ‖B.linearResidual b (x_hat ε)‖ ≤
          (ε * (2 * (n : ℝ) + 4 + 2 * c_s) + rem ε) *
            ((‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat ε‖ + ‖p_hat ε‖)) +
          (ε * (1 + c_s) + rem ε) * (‖u‖ * (|θ_hat ε| + |θ1_hat ε|) + ‖b‖) ∧
        B.normwiseBackwardError b (x_hat ε) ‖B‖ ‖b‖ ≤
          (ε * (2 * (n : ℝ) + 4 + 2 * c_s) + rem ε) *
            (((‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat ε‖ + ‖p_hat ε‖)) / (‖B‖ * ‖x_hat ε‖ + ‖b‖)) +
          (ε * (1 + c_s) + rem ε) *
            ((‖u‖ * (|θ_hat ε| + |θ1_hat ε|) + ‖b‖) / (‖B‖ * ‖x_hat ε‖ + ‖b‖))) ∧
      rem =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  dsimp only
  set C_res : ℝ := 4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 296
  refine ⟨fun ε ↦ C_res * ε ^ 2, ?_,
    (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) _).const_mul_left C_res⟩
  filter_upwards [eventually_half_nhdsWithin n, hβ, hmsm] with ε hhalf hβε hmsme
  obtain ⟨hres, hbw⟩ := msm_residual_and_backward_error_quad hc_s hhalf.1 hhalf.2.1 hhalf.2.2 hβε
    hmsme
  have hC_nn : 0 ≤ C_res := by dsimp only [C_res]; positivity
  exact ⟨by positivity, hres.trans_eq (isBigO_res_rearrange _ _ _ _ _ _ _),
    hbw.trans_eq (isBigO_bw_rearrange _ _ _ _ _ _ _ _)⟩

/-- **Theorem 4.2 (`MSM_BackErrBnd:eq`, bounded-ratio `IsBigO` form)**: when the normalized
magnitudes `((‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat ε‖ + ‖p_hat ε‖) + ‖b‖ + ‖u‖ * (|θ_hat ε| + |θ1_hat ε|))
/ (‖B‖ * ‖x_hat ε‖ + ‖b‖)` are eventually bounded above as `ε → 0⁺`, yields `(MSM_BackErrBnd:eq)`
with an additive remainder `rem =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2)`. -/
theorem msm_residual_and_backward_error_isBigO_of_bounded [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {u v b : EuclideanSpace ℝ (Fin n)} {c_s : ℝ}
    (hc_s : 0 ≤ c_s)
    {y_hat z_hat d_hat w_hat p_hat x_hat : ℝ → EuclideanSpace ℝ (Fin n)}
    {α_hat β_hat θ_hat θ1_hat : ℝ → ℝ}
    (hβ : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), β_hat ε ≠ 0)
    (hmsm : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), IsMSMFloatOutput A u v b (y_hat ε) (z_hat ε) (d_hat ε)
      (w_hat ε) (p_hat ε) (x_hat ε) (α_hat ε) (β_hat ε) (θ_hat ε) (θ1_hat ε) c_s ε)
    (hQ_bdd : Filter.IsBoundedUnder (· ≤ ·) (𝓝[≥] (0 : ℝ)) (fun ε ↦
      ((‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat ε‖ + ‖p_hat ε‖) + ‖b‖ +
        ‖u‖ * (|θ_hat ε| + |θ1_hat ε|)) / (‖rankOnePerturbed A u v‖ * ‖x_hat ε‖ + ‖b‖))) :
    let B := rankOnePerturbed A u v
    ∃ rem : ℝ → ℝ,
      (∀ᶠ ε in 𝓝[≥] (0 : ℝ),
        B.normwiseBackwardError b (x_hat ε) ‖B‖ ‖b‖ ≤
          ε * (2 * (n : ℝ) + 4 + 2 * c_s) *
            (((‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat ε‖ + ‖p_hat ε‖)) / (‖B‖ * ‖x_hat ε‖ + ‖b‖)) +
          ε * (1 + c_s) * ((‖u‖ * (|θ_hat ε| + |θ1_hat ε|) + ‖b‖) / (‖B‖ * ‖x_hat ε‖ + ‖b‖)) +
          rem ε) ∧
      rem =O[𝓝[≥] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  dsimp only
  set B := rankOnePerturbed A u v
  set C_res : ℝ := 4 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 47 * c_s + 296
  let rem : ℝ → ℝ := fun ε ↦
    (C_res * ((‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat ε‖ + ‖p_hat ε‖) + ‖b‖ +
      ‖u‖ * (|θ_hat ε| + |θ1_hat ε|)) * ε ^ 2) / (‖B‖ * ‖x_hat ε‖ + ‖b‖)
  refine ⟨rem, ?_, ?_⟩
  · filter_upwards [eventually_half_nhdsWithin n, hβ, hmsm] with ε hhalf hβε hmsme
    exact (msm_residual_and_backward_error_quad hc_s hhalf.1 hhalf.2.1 hhalf.2.2 hβε hmsme).2
  · obtain ⟨M, hM⟩ := hQ_bdd
    have hC_nn : 0 ≤ C_res := by dsimp only [C_res]; positivity
    refine Asymptotics.isBigO_iff.mpr ⟨C_res * max M 0, ?_⟩
    filter_upwards [hM] with ε hMε
    have hrem_nn : 0 ≤ rem ε := by dsimp only [rem]; positivity
    have hrem_eq : rem ε = C_res * (((‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat ε‖ + ‖p_hat ε‖) + ‖b‖ +
        ‖u‖ * (|θ_hat ε| + |θ1_hat ε|)) / (‖B‖ * ‖x_hat ε‖ + ‖b‖)) * ε ^ 2 := by
      dsimp only [rem]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg hrem_nn, hrem_eq, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ε)]
    have hle : ((‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat ε‖ + ‖p_hat ε‖) + ‖b‖ +
        ‖u‖ * (|θ_hat ε| + |θ1_hat ε|)) / (‖B‖ * ‖x_hat ε‖ + ‖b‖) ≤ max M 0 :=
      le_trans hMε (le_max_left M 0)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hC_nn) (sq_nonneg ε)

end Theorem42

end Papers.arxiv_2609_12266
