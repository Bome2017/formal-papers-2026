module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingxiao Chen, Mark Cannon, "Successive
   convex optimization for transformer encoder model predictive control", arXiv:2605.14846,
   https://arxiv.org/abs/2605.14846v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14846.Convergence

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# First-Order Stationarity of Algorithm 1 Cluster Points & Benchmark Witness (Section 6–7)

Completes Section 6 (`\label{sec:converge}`, `root.tex` lines 765–817, erratum line 816) and
Section 7 (`\label{sec:results}`, `root.tex` lines 818–876) of Chen and Cannon
(`arXiv:2605.14846v2`):

1. **Quadratic surrogate tightness (`ccpSubCost_tightIterate_sub_mpcCost_le_sq`)**: around any
   linearization point `uStar`, the tight-simplex subproblem objective
   `g(u) = ccpSubCost ... (tightIterate θ Xp uStar u)` satisfies the second-order majorization
   gap `0 ≤ g(u) - F(u) ≤ C * ‖u - uStar‖ ^ 2` for all `u ∈ Metric.ball uStar 1`.
2. **First-order stationarity (`CcpTrajectory.fderiv_mpcCost_eq_zero_at_cluster`)**: combining
   fixed-point global subproblem optimality (`F(uStar) ≤ g(u)`) with quadratic surrogate
   tightness shows that `uStar` is a local minimizer of `u ↦ F(u) + C * ‖u - uStar‖ ^ 2`, so
   `fderiv ℝ (mpcCost θ Xp yRef uPrev lam) uStar = 0` at every cluster point `uStar` (`0 < lam`).
3. **Non-degenerate intended-domain witness (`benchmarkWeights`, `benchmarkXp`, `benchmarkYRef`,
   `benchmark_ccp_convergence_inhabited`)**: instantiates a non-trivial `w = 2, p = 2, d_k = 2`
   TFE-MPC problem (`lam = 8`) and verifies that all convergence and stationarity conclusions are
   jointly inhabited.

## Main declarations

- `Papers.arxiv_2605_14846.exists_ccpSubCost_tightIterate_sub_mpcCost_le_sq`: quadratic upper
  bound `g(u) - F(u) ≤ C * ‖u - uStar‖ ^ 2` near `uStar`.
- `Papers.arxiv_2605_14846.CcpTrajectory.fderiv_mpcCost_eq_zero_at_cluster`: first-order
  stationarity `fderiv ℝ (mpcCost θ Xp yRef uPrev lam) uStar = 0` at any cluster point `uStar`.
- `Papers.arxiv_2605_14846.benchmarkWeights`, `Papers.arxiv_2605_14846.benchmarkXp`,
  `Papers.arxiv_2605_14846.benchmarkYRef`,
  `Papers.arxiv_2605_14846.benchmark_ccp_convergence_inhabited`: non-degenerate `w = 2, p = 2,
  d_k = 2` intended-domain witness.

## Source correspondence

- Section 6 (`\label{sec:converge}`, `root.tex` lines 765–817, specifically line 816) and
  Section 7 (`\label{sec:results}`, `root.tex` lines 818–876).

## Formalization Notes

Line 816 claims convergence to a locally optimal solution; `fderiv_mpcCost_eq_zero_at_cluster`
establishes first-order stationarity `fderiv ℝ (mpcCost ...) uStar = 0` at every cluster point
(see `ErrataCounterexamples.errata_stationary_not_localMin`).
-/

@[expose] public section

namespace Papers.arxiv_2605_14846

open Finset Filter Matrix Topology
open scoped InnerProductSpace

section QuadraticGapAndStationarity

variable {w p d_k : ℕ}

private lemma linearMap_bound_of_finiteDimensional {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ₗ[ℝ] F) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : E, ‖f x‖ ≤ L * ‖x‖ :=
  f.toContinuousLinearMap.bound

private lemma exists_lipschitz_embedZ1 (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ u₁ u₂ : Vec p,
      ‖matToVec (embedZ1 θ Xp u₁) - matToVec (embedZ1 θ Xp u₂)‖ ≤ L * ‖u₁ - u₂‖ := by
  obtain ⟨L, hL_pos, hL⟩ := linearMap_bound_of_finiteDimensional (embedZ1Linear θ)
  refine ⟨L, hL_pos, fun u₁ u₂ ↦ ?_⟩
  have hu1 : (u₁ - u₂) +ᵥ u₂ = u₁ := sub_add_cancel u₁ u₂
  rw [← embedZ1Affine_apply, ← embedZ1Affine_apply, ← hu1,
    AffineMap.map_vadd, vadd_eq_add, vadd_eq_add, add_sub_cancel_right, add_sub_cancel_right]
  exact hL (u₁ - u₂)

private lemma norm_matRow_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ‖matRow A i - matRow B i‖ ≤ ‖matToVec A - matToVec B‖ := by
  have hsq : ‖matRow A i - matRow B i‖ ^ 2 ≤ ‖matToVec A - matToVec B‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsub : ∑ j : Fin n, ‖(matRow A i - matRow B i) j‖ ^ 2 =
        ∑ j : Fin n, ‖(matToVec A - matToVec B) (i, j)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [PiLp.sub_apply, matRow_apply, matToVec_apply]
    rw [hsub, Fintype.sum_prod_type]
    exact Finset.single_le_sum
      (f := fun r : Fin m ↦ ∑ c : Fin n, ‖(matToVec A - matToVec B) (r, c)‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (matRow A i - matRow B i), norm_nonneg (matToVec A - matToVec B)]

private lemma exists_lipschitz_attnLogits_row (θ : TfeWeights w p d_k)
    (Xp : Matrix (Fin w) (Fin 2) ℝ) (uStar : Vec p) :
    ∃ L_P : ℝ, 0 ≤ L_P ∧ ∀ u ∈ Metric.ball uStar 1, ∀ i : Fin (w + p),
      ‖matRow (attnLogits θ (embedZ1 θ Xp u)) i -
        matRow (attnLogits θ (embedZ1 θ Xp uStar)) i‖ ≤ L_P * ‖u - uStar‖ := by
  obtain ⟨L_Z, hLZ, hZ⟩ := exists_lipschitz_embedZ1 θ Xp
  let Z₁k := embedZ1 θ Xp uStar
  let L_Q : ℝ := ‖matToVec θ.wQ‖ * L_Z
  let L_K : ℝ := ‖matToVec θ.wK‖ * L_Z
  have hq_lip : ∀ (u : Vec p) (i : Fin (w + p)),
      ‖queryRow θ (embedZ1 θ Xp u) i - queryRow θ Z₁k i‖ ≤ L_Q * ‖u - uStar‖ := by
    intro u i
    have hsq : ‖queryRow θ (embedZ1 θ Xp u) i - queryRow θ Z₁k i‖ ^ 2 ≤
        (L_Q * ‖u - uStar‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ c : Fin d_k, ‖(queryRow θ (embedZ1 θ Xp u) i - queryRow θ Z₁k i) c‖ ^ 2
          = ∑ c : Fin d_k, (∑ l : Fin d_k, θ.wQ c l * (embedZ1 θ Xp u i l - Z₁k i l)) ^ 2 := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs, queryRow_sub]
            simp [Matrix.mulVec, dotProduct]
        _ ≤ ∑ c : Fin d_k,
              (∑ l : Fin d_k, θ.wQ c l ^ 2) * ∑ l : Fin d_k, (embedZ1 θ Xp u i l - Z₁k i l) ^ 2 :=
            Finset.sum_le_sum fun c _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = (∑ c : Fin d_k, ∑ l : Fin d_k, θ.wQ c l ^ 2) *
              ∑ l : Fin d_k, (embedZ1 θ Xp u i l - Z₁k i l) ^ 2 := by
            rw [← Finset.sum_mul]
        _ ≤ ‖matToVec θ.wQ‖ ^ 2 * ‖matToVec (embedZ1 θ Xp u) - matToVec Z₁k‖ ^ 2 := by
            have hwq : ∑ c : Fin d_k, ∑ l : Fin d_k, θ.wQ c l ^ 2 = ‖matToVec θ.wQ‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
              simp [Real.norm_eq_abs, sq_abs]
            have hz_row : ∑ l : Fin d_k, (embedZ1 θ Xp u i l - Z₁k i l) ^ 2 ≤
                ‖matToVec (embedZ1 θ Xp u) - matToVec Z₁k‖ ^ 2 := by
              have h1 := norm_matRow_sub_le (embedZ1 θ Xp u) Z₁k i
              have h2 : ‖matRow (embedZ1 θ Xp u) i - matRow Z₁k i‖ ^ 2 =
                  ∑ l : Fin d_k, (embedZ1 θ Xp u i l - Z₁k i l) ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]
                simp [PiLp.sub_apply, matRow_apply, Real.norm_eq_abs, sq_abs]
              nlinarith [norm_nonneg (matRow (embedZ1 θ Xp u) i - matRow Z₁k i),
                norm_nonneg (matToVec (embedZ1 θ Xp u) - matToVec Z₁k)]
            exact mul_le_mul (le_of_eq hwq) hz_row (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (sq_nonneg _)
        _ ≤ ‖matToVec θ.wQ‖ ^ 2 * (L_Z * ‖u - uStar‖) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have hz := hZ u uStar
            nlinarith [norm_nonneg (matToVec (embedZ1 θ Xp u) - matToVec Z₁k),
              norm_nonneg (u - uStar)]
        _ = (L_Q * ‖u - uStar‖) ^ 2 := by dsimp only [L_Q]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hk_lip : ∀ (u : Vec p) (j : Fin (w + p)),
      ‖keyRow θ (embedZ1 θ Xp u) j - keyRow θ Z₁k j‖ ≤ L_K * ‖u - uStar‖ := by
    intro u j
    have hsq : ‖keyRow θ (embedZ1 θ Xp u) j - keyRow θ Z₁k j‖ ^ 2 ≤
        (L_K * ‖u - uStar‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ c : Fin d_k, ‖(keyRow θ (embedZ1 θ Xp u) j - keyRow θ Z₁k j) c‖ ^ 2
          = ∑ c : Fin d_k, (∑ l : Fin d_k, θ.wK c l * (embedZ1 θ Xp u j l - Z₁k j l)) ^ 2 := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs, keyRow_sub]
            simp [Matrix.mulVec, dotProduct]
        _ ≤ ∑ c : Fin d_k,
              (∑ l : Fin d_k, θ.wK c l ^ 2) * ∑ l : Fin d_k, (embedZ1 θ Xp u j l - Z₁k j l) ^ 2 :=
            Finset.sum_le_sum fun c _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = (∑ c : Fin d_k, ∑ l : Fin d_k, θ.wK c l ^ 2) *
              ∑ l : Fin d_k, (embedZ1 θ Xp u j l - Z₁k j l) ^ 2 := by
            rw [← Finset.sum_mul]
        _ ≤ ‖matToVec θ.wK‖ ^ 2 * ‖matToVec (embedZ1 θ Xp u) - matToVec Z₁k‖ ^ 2 := by
            have hwk : ∑ c : Fin d_k, ∑ l : Fin d_k, θ.wK c l ^ 2 = ‖matToVec θ.wK‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
              simp [Real.norm_eq_abs, sq_abs]
            have hz_row : ∑ l : Fin d_k, (embedZ1 θ Xp u j l - Z₁k j l) ^ 2 ≤
                ‖matToVec (embedZ1 θ Xp u) - matToVec Z₁k‖ ^ 2 := by
              have h1 := norm_matRow_sub_le (embedZ1 θ Xp u) Z₁k j
              have h2 : ‖matRow (embedZ1 θ Xp u) j - matRow Z₁k j‖ ^ 2 =
                  ∑ l : Fin d_k, (embedZ1 θ Xp u j l - Z₁k j l) ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]
                simp [PiLp.sub_apply, matRow_apply, Real.norm_eq_abs, sq_abs]
              nlinarith [norm_nonneg (matRow (embedZ1 θ Xp u) j - matRow Z₁k j),
                norm_nonneg (matToVec (embedZ1 θ Xp u) - matToVec Z₁k)]
            exact mul_le_mul (le_of_eq hwk) hz_row (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (sq_nonneg _)
        _ ≤ ‖matToVec θ.wK‖ ^ 2 * (L_Z * ‖u - uStar‖) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have hz := hZ u uStar
            nlinarith [norm_nonneg (matToVec (embedZ1 θ Xp u) - matToVec Z₁k),
              norm_nonneg (u - uStar)]
        _ = (L_K * ‖u - uStar‖) ^ 2 := by dsimp only [L_K]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  let B_qk : ℝ := (∑ i : Fin (w + p), ‖queryRow θ Z₁k i‖) +
    (∑ j : Fin (w + p), ‖keyRow θ Z₁k j‖) + L_K
  let L_P : ℝ := (w + p : ℝ) * (L_Q * B_qk + B_qk * L_K)
  refine ⟨L_P, by positivity, fun u hu i ↦ ?_⟩
  have hu_lt : ‖u - uStar‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
  have hentry : ∀ j : Fin (w + p),
      |attnLogits θ (embedZ1 θ Xp u) i j - attnLogits θ Z₁k i j| ≤
        (L_Q * B_qk + B_qk * L_K) * ‖u - uStar‖ := by
    intro j
    rw [attnLogits_apply, attnLogits_apply]
    set qi := queryRow θ (embedZ1 θ Xp u) i
    set qik := queryRow θ Z₁k i
    set kj := keyRow θ (embedZ1 θ Xp u) j
    set kjk := keyRow θ Z₁k j
    have hsplit : ⟪qi, kj⟫_ℝ - ⟪qik, kjk⟫_ℝ =
        ⟪qi - qik, kj⟫_ℝ + ⟪qik, kj - kjk⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right]
      ring
    have hkj_le : ‖kj‖ ≤ B_qk := by
      have h1 : ‖kj‖ ≤ ‖kj - kjk‖ + ‖kjk‖ := by
        simpa using norm_add_le (kj - kjk) kjk
      have h2 : ‖kjk‖ ≤ ∑ l : Fin (w + p), ‖keyRow θ Z₁k l‖ :=
        Finset.single_le_sum (f := fun l : Fin (w + p) ↦ ‖keyRow θ Z₁k l‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      have h3 : ‖kj - kjk‖ ≤ L_K :=
        (hk_lip u j).trans
          ((mul_le_mul_of_nonneg_left hu_lt.le (by positivity)).trans_eq (mul_one _))
      dsimp only [B_qk]
      linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ norm_nonneg (queryRow θ Z₁k r)]
    have hqik_le : ‖qik‖ ≤ B_qk := by
      have h1 : ‖qik‖ ≤ ∑ r : Fin (w + p), ‖queryRow θ Z₁k r‖ :=
        Finset.single_le_sum (f := fun r : Fin (w + p) ↦ ‖queryRow θ Z₁k r‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      have hlk_nn : 0 ≤ L_K := by positivity
      dsimp only [B_qk]
      linarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) ↦ norm_nonneg (keyRow θ Z₁k l)]
    calc
      |⟪qi, kj⟫_ℝ - ⟪qik, kjk⟫_ℝ|
        = |⟪qi - qik, kj⟫_ℝ + ⟪qik, kj - kjk⟫_ℝ| := by rw [hsplit]
      _ ≤ |⟪qi - qik, kj⟫_ℝ| + |⟪qik, kj - kjk⟫_ℝ| := abs_add_le _ _
      _ ≤ ‖qi - qik‖ * ‖kj‖ + ‖qik‖ * ‖kj - kjk‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ (L_Q * ‖u - uStar‖) * B_qk + B_qk * (L_K * ‖u - uStar‖) :=
          add_le_add
            (mul_le_mul (hq_lip u i) hkj_le (norm_nonneg _) (by positivity))
            (mul_le_mul hqik_le (hk_lip u j) (norm_nonneg _) (by positivity))
      _ = (L_Q * B_qk + B_qk * L_K) * ‖u - uStar‖ := by ring
  have hnorm1 : ‖matRow (attnLogits θ (embedZ1 θ Xp u)) i - matRow (attnLogits θ Z₁k) i‖ ≤
      ∑ j : Fin (w + p), |attnLogits θ (embedZ1 θ Xp u) i j - attnLogits θ Z₁k i j| := by
    have hsq : ‖matRow (attnLogits θ (embedZ1 θ Xp u)) i - matRow (attnLogits θ Z₁k) i‖ ^ 2 ≤
        (∑ j : Fin (w + p), |attnLogits θ (embedZ1 θ Xp u) i j - attnLogits θ Z₁k i j|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [PiLp.sub_apply, matRow_apply, Real.norm_eq_abs]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith [norm_nonneg (matRow (attnLogits θ (embedZ1 θ Xp u)) i - matRow (attnLogits θ Z₁k) i),
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
        abs_nonneg (attnLogits θ (embedZ1 θ Xp u) i j - attnLogits θ Z₁k i j)]
  calc
    ‖matRow (attnLogits θ (embedZ1 θ Xp u)) i - matRow (attnLogits θ Z₁k) i‖
      ≤ ∑ _j : Fin (w + p), (L_Q * B_qk + B_qk * L_K) * ‖u - uStar‖ :=
        hnorm1.trans (Finset.sum_le_sum fun j _ ↦ hentry j)
    _ = L_P * ‖u - uStar‖ := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, L_P]
        ring

private lemma exists_lipschitz_valueCol (θ : TfeWeights w p d_k) :
    ∃ L : ℝ, 0 < L ∧ ∀ (Z₁ Z₁' : Matrix (Fin (w + p)) (Fin d_k) ℝ) (j : Fin d_k),
      ‖valueCol θ Z₁ j - valueCol θ Z₁' j‖ ≤ L * ‖matToVec Z₁ - matToVec Z₁'‖ := by
  let colLin : Fin d_k → MatVec (w + p) d_k →ₗ[ℝ] Vec (w + p) := fun j ↦
    { toFun := fun z ↦ WithLp.toLp 2 (fun i ↦ (vecToMat z * θ.wVᵀ) i j)
      map_add' := fun A B ↦ by
        ext i
        simp only [PiLp.add_apply, vecToMat_apply, Matrix.mul_apply, Matrix.transpose_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
      map_smul' := fun r A ↦ by
        ext i
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, vecToMat_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by ring }
  have hj : ∀ j : Fin d_k, ∃ L : ℝ, 0 < L ∧ ∀ z : MatVec (w + p) d_k,
      ‖colLin j z‖ ≤ L * ‖z‖ := fun j ↦
    linearMap_bound_of_finiteDimensional (colLin j)
  choose L hL_pos hL using hj
  let Lmax : ℝ := 1 + ∑ j : Fin d_k, L j
  have hLmax_pos : 0 < Lmax := by
    have : 0 ≤ ∑ j : Fin d_k, L j := Finset.sum_nonneg fun j _ ↦ (hL_pos j).le
    linarith
  refine ⟨Lmax, hLmax_pos, fun Z₁ Z₁' j ↦ ?_⟩
  have hdiff : valueCol θ Z₁ j - valueCol θ Z₁' j =
      colLin j (matToVec Z₁ - matToVec Z₁') := by
    ext i
    rw [valueCol_sub]
    simp only [colLin, LinearMap.coe_mk, AddHom.coe_mk, vecToMat_apply, matToVec_apply,
      PiLp.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply]
    exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  rw [hdiff]
  have hle_L : L j ≤ Lmax := by
    have hmem : L j ≤ ∑ l : Fin d_k, L l :=
      Finset.single_le_sum (fun l _ ↦ (hL_pos l).le) (Finset.mem_univ j)
    linarith
  exact (hL j _).trans (mul_le_mul_of_nonneg_right hle_L (norm_nonneg _))

private lemma exists_lipschitz_readoutY (θ : TfeWeights w p d_k) :
    ∃ L : ℝ, 0 < L ∧ ∀ (Z₁ S S' : Matrix (Fin (w + p)) (Fin d_k) ℝ),
      ‖readoutY θ Z₁ S - readoutY θ Z₁ S'‖ ≤ L * ‖matToVec S - matToVec S'‖ := by
  obtain ⟨L, hL_pos, hL⟩ := linearMap_bound_of_finiteDimensional (readoutYLinear θ)
  refine ⟨L, hL_pos, fun Z₁ S S' ↦ ?_⟩
  have hdiff : readoutY θ Z₁ S - readoutY θ Z₁ S' =
      readoutYLinear θ ((0 : MatVec (w + p) d_k), matToVec S - matToVec S') := by
    ext j
    simp only [PiLp.sub_apply, readoutY_def, readoutYLinear_apply, Pi.add_apply, Matrix.mulVec,
      dotProduct, Matrix.add_apply, vecToMat_apply, PiLp.zero_apply, zero_add, matToVec_apply]
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  rw [hdiff]
  have hnorm : ‖((0 : MatVec (w + p) d_k), matToVec S - matToVec S')‖ =
      ‖matToVec S - matToVec S'‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  exact (hL _).trans_eq (by rw [hnorm])

private lemma abs_exp_sub_exp_le {a b B : ℝ} (ha : a ≤ B) (hb : b ≤ B) :
    |Real.exp a - Real.exp b| ≤ Real.exp B * |a - b| := by
  have hmono : ∀ x y : ℝ, x ≤ y → y ≤ B → Real.exp y - Real.exp x ≤ Real.exp B * (y - x) := by
    intro x y hxy hyB
    have h1 : 1 - Real.exp (x - y) ≤ y - x := by linarith [Real.add_one_le_exp (x - y)]
    have h2 : Real.exp y - Real.exp x = Real.exp y * (1 - Real.exp (x - y)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    have h3 : Real.exp y * (1 - Real.exp (x - y)) ≤ Real.exp y * (y - x) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg y)
    have h4 : Real.exp y * (y - x) ≤ Real.exp B * (y - x) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hyB) (sub_nonneg.mpr hxy)
    linarith
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]
    exact hmono a b hab hb
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hmono b a hba ha

private lemma exists_lipschitz_stage2RLower {n : ℕ} (pk : Vec n) {M : ℝ} (_hM : 0 ≤ M) :
    ∃ L : ℝ, 0 < L ∧ ∀ x x' : Vec n, ‖x - pk‖ ≤ M → ‖x' - pk‖ ≤ M →
      ∀ i : Fin n, |stage2RLower pk x i - stage2RLower pk x' i| ≤ L * ‖x - x'‖ := by
  by_cases hn : n = 0
  · subst hn; exact ⟨1, zero_lt_one, fun _ _ _ _ i ↦ Fin.elim0 i⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    let B : ℝ := (Finset.univ.sup' hne fun j : Fin n ↦ pk j) -
      (Finset.univ : Finset (Fin n)).logSumExp pk + 2 * M
    let L : ℝ := (n : ℝ) * (2 * Real.exp B) + 1
    refine ⟨L, by positivity, fun x x' hx hx' i ↦ ?_⟩
    have hbound_arg : ∀ (q : Vec n), ‖q - pk‖ ≤ M → ∀ j : Fin n, q j - lseTangent pk q ≤ B := by
      intro q hq j
      have hqj : q j ≤ pk j + M := by
        have h := PiLp.norm_apply_le (q - pk) j
        rw [PiLp.sub_apply, Real.norm_eq_abs] at h
        linarith [(abs_le.mp (h.trans hq)).2]
      have htan : (Finset.univ : Finset (Fin n)).logSumExp pk - M ≤ lseTangent pk q := by
        rw [lseTangent_def, logSumExpLin_def]
        have hsum : -M ≤
            ∑ l : Fin n, (Finset.univ : Finset (Fin n)).softmax pk l * (q l - pk l) := by
          have h1 : ∑ l : Fin n, (Finset.univ : Finset (Fin n)).softmax pk l * (-M) ≤
              ∑ l : Fin n, (Finset.univ : Finset (Fin n)).softmax pk l * (q l - pk l) := by
            refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_
              (Finset.softmax_nonneg Finset.univ pk l)
            have h := PiLp.norm_apply_le (q - pk) l
            rw [PiLp.sub_apply, Real.norm_eq_abs] at h
            linarith [(abs_le.mp (h.trans hq)).1]
          rw [← Finset.sum_mul, Finset.sum_softmax hne pk, one_mul] at h1
          exact h1
        linarith
      have hpk_le : pk j ≤ Finset.univ.sup' hne fun l : Fin n ↦ pk l :=
        Finset.le_sup' (f := fun l : Fin n ↦ pk l) (Finset.mem_univ j)
      dsimp only [B]
      linarith
    have hdiff_arg : ∀ j : Fin n,
        |(x j - lseTangent pk x) - (x' j - lseTangent pk x')| ≤ 2 * ‖x - x'‖ := by
      intro j
      have h1 : |x j - x' j| ≤ ‖x - x'‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - x') j
      have h2 : |lseTangent pk x - lseTangent pk x'| ≤ ‖x - x'‖ := by
        have hsub : lseTangent pk x - lseTangent pk x' =
            ∑ l : Fin n, (Finset.univ : Finset (Fin n)).softmax pk l * (x l - x' l) := by
          simp only [lseTangent_def, logSumExpLin_def, add_sub_add_left_eq_sub,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring
        rw [hsub]
        calc
          |∑ l : Fin n, (Finset.univ : Finset (Fin n)).softmax pk l * (x l - x' l)|
            ≤ ∑ l : Fin n, |(Finset.univ : Finset (Fin n)).softmax pk l * (x l - x' l)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ l : Fin n, (Finset.univ : Finset (Fin n)).softmax pk l * |x l - x' l| := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (Finset.softmax_nonneg Finset.univ pk l)]
          _ ≤ ∑ l : Fin n, (Finset.univ : Finset (Fin n)).softmax pk l * ‖x - x'‖ := by
              refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_
                (Finset.softmax_nonneg Finset.univ pk l)
              simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - x') l
          _ = ‖x - x'‖ := by
              rw [← Finset.sum_mul, Finset.sum_softmax hne pk, one_mul]
      calc
        |(x j - lseTangent pk x) - (x' j - lseTangent pk x')|
          = |(x j - x' j) - (lseTangent pk x - lseTangent pk x')| := by ring_nf
        _ ≤ |x j - x' j| + |lseTangent pk x - lseTangent pk x'| := abs_sub _ _
        _ ≤ 2 * ‖x - x'‖ := by linarith
    have hsum_diff :
        |stage2RLower pk x i - stage2RLower pk x' i| ≤
          ∑ j ∈ Finset.univ.erase i, (2 * Real.exp B) * ‖x - x'‖ := by
      have heq : stage2RLower pk x i - stage2RLower pk x' i =
          ∑ j ∈ Finset.univ.erase i,
            (Real.exp (x' j - lseTangent pk x') - Real.exp (x j - lseTangent pk x)) := by
        simp only [stage2RLower_def, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      rw [heq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hexp := abs_exp_sub_exp_le (hbound_arg x' hx' j) (hbound_arg x hx j)
      have ha := hdiff_arg j
      rw [abs_sub_comm] at ha
      calc
        |Real.exp (x' j - lseTangent pk x') - Real.exp (x j - lseTangent pk x)|
          ≤ Real.exp B * |(x' j - lseTangent pk x') - (x j - lseTangent pk x)| := hexp
        _ ≤ Real.exp B * (2 * ‖x - x'‖) := mul_le_mul_of_nonneg_left ha (Real.exp_nonneg B)
        _ = (2 * Real.exp B) * ‖x - x'‖ := by ring
    have hcard : (((Finset.univ.erase i).card : ℝ)) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_erase_le.trans (by simp))
    have hconst : ∑ _j ∈ Finset.univ.erase i, (2 * Real.exp B) * ‖x - x'‖ ≤
        (n : ℝ) * (2 * Real.exp B) * ‖x - x'‖ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity))
        (norm_nonneg _)
    exact hsum_diff.trans (hconst.trans (by nlinarith [norm_nonneg (x - x')]))

private lemma sup'_add_sup'_neg_le {α : Type*} (s : Finset α) (hs : s.Nonempty) (h : α → ℝ)
    {D : ℝ} (hD : ∀ v₁ ∈ s, ∀ v₂ ∈ s, h v₁ - h v₂ ≤ D) :
    s.sup' hs h + s.sup' hs (fun v ↦ -h v) ≤ 2 * D := by
  have ⟨v₀, hv₀⟩ := hs
  have h1 : s.sup' hs h ≤ h v₀ + D :=
    Finset.sup'_le hs h fun v hv ↦ by linarith [hD v hv v₀ hv₀]
  have h2 : s.sup' hs (fun v ↦ -h v) ≤ -h v₀ + D :=
    Finset.sup'_le hs (fun v ↦ -h v) fun v hv ↦ by linarith [hD v₀ hv₀ v hv]
  linarith

private lemma exists_tightScale1_le_sq (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uStar : Vec p) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ u : Vec p,
      simplexScale (tightAlpha1 θ Xp uStar u) (tightBeta1 θ Xp uStar u) ≤ K₁ * ‖u - uStar‖ ^ 2 := by
  obtain ⟨L_Z, hLZ, hZ⟩ := exists_lipschitz_embedZ1 θ Xp
  let C_QK : ℝ := (1 / 2 : ℝ) * (‖matToVec θ.wQ‖ ^ 2 + ‖matToVec θ.wK‖ ^ 2)
  let K₁ : ℝ := ((w + p : ℝ) ^ 2) * (C_QK * L_Z ^ 2)
  refine ⟨K₁, by positivity, fun u ↦ ?_⟩
  have hscale : simplexScale (tightAlpha1 θ Xp uStar u) (tightBeta1 θ Xp uStar u) =
      ∑ i : Fin (w + p), ∑ j : Fin (w + p),
        (stage1PUpper θ (embedZ1 θ Xp uStar) (embedZ1 θ Xp u) i j -
          stage1PLower θ (embedZ1 θ Xp uStar) (embedZ1 θ Xp u) i j) := by
    simp only [simplexScale_def, tightAlpha1_apply, tightBeta1_def, Fintype.sum_prod_type,
      sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hscale]
  have hz_sq :
      ‖matToVec (embedZ1 θ Xp u - embedZ1 θ Xp uStar)‖ ^ 2 ≤ L_Z ^ 2 * ‖u - uStar‖ ^ 2 := by
    have hz1 : ‖matToVec (embedZ1 θ Xp u - embedZ1 θ Xp uStar)‖ ≤ L_Z * ‖u - uStar‖ := by
      rw [matToVec_sub]
      exact hZ u uStar
    nlinarith [norm_nonneg (matToVec (embedZ1 θ Xp u - embedZ1 θ Xp uStar)),
      norm_nonneg (u - uStar)]
  have hentry : ∀ i j : Fin (w + p),
      stage1PUpper θ (embedZ1 θ Xp uStar) (embedZ1 θ Xp u) i j -
        stage1PLower θ (embedZ1 θ Xp uStar) (embedZ1 θ Xp u) i j ≤
          C_QK * L_Z ^ 2 * ‖u - uStar‖ ^ 2 := by
    intro i j
    have h1 := stage1PUpper_sub_stage1PLower_le θ (embedZ1 θ Xp uStar) (embedZ1 θ Xp u) i j
    calc
      stage1PUpper θ (embedZ1 θ Xp uStar) (embedZ1 θ Xp u) i j -
          stage1PLower θ (embedZ1 θ Xp uStar) (embedZ1 θ Xp u) i j
        ≤ C_QK * ‖matToVec (embedZ1 θ Xp u - embedZ1 θ Xp uStar)‖ ^ 2 := h1
      _ ≤ C_QK * (L_Z ^ 2 * ‖u - uStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hz_sq (by positivity)
      _ = C_QK * L_Z ^ 2 * ‖u - uStar‖ ^ 2 := by ring
  calc
    ∑ i : Fin (w + p), ∑ j : Fin (w + p),
        (stage1PUpper θ (embedZ1 θ Xp uStar) (embedZ1 θ Xp u) i j -
          stage1PLower θ (embedZ1 θ Xp uStar) (embedZ1 θ Xp u) i j)
      ≤ ∑ _i : Fin (w + p), ∑ _j : Fin (w + p), C_QK * L_Z ^ 2 * ‖u - uStar‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = K₁ * ‖u - uStar‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, K₁]
        ring

private lemma exists_tightScale2_le_sq (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uStar : Vec p) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ u ∈ Metric.ball uStar 1,
      simplexScale (tightAlpha2 θ Xp uStar u) (tightBeta2 θ Xp uStar u) ≤ K₂ * ‖u - uStar‖ ^ 2 := by
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := exists_tightScale1_le_sq θ Xp uStar
  obtain ⟨L_P, hLP_nn, hLP⟩ := exists_lipschitz_attnLogits_row θ Xp uStar
  let s_dk : ℝ := (Real.sqrt d_k)⁻¹
  have hs_dk : 0 ≤ s_dk := by positivity
  let Pk : Matrix (Fin (w + p)) (Fin (w + p)) ℝ := s_dk • attnLogits θ (embedZ1 θ Xp uStar)
  let C₁ : ℝ := 2 * (s_dk * K₁) + s_dk * L_P
  have hi_lip : ∀ i : Fin (w + p), ∃ L : ℝ, 0 < L ∧
      ∀ x x' : Vec (w + p), ‖x - matRow Pk i‖ ≤ C₁ → ‖x' - matRow Pk i‖ ≤ C₁ →
        ∀ j : Fin (w + p),
          |stage2RLower (matRow Pk i) x j - stage2RLower (matRow Pk i) x' j| ≤ L * ‖x - x'‖ :=
    fun i ↦ exists_lipschitz_stage2RLower (matRow Pk i) (by positivity)
  choose L₂ hL₂_pos hL₂ using hi_lip
  let L₂max : ℝ := 1 + ∑ i : Fin (w + p), L₂ i
  have hL₂max_pos : 0 < L₂max := by
    have : 0 ≤ ∑ i : Fin (w + p), L₂ i := Finset.sum_nonneg fun i _ ↦ (hL₂_pos i).le
    linarith
  let N : ℝ := (w + p : ℝ) ^ 2
  let Cgap : ℝ := (1 / 2 : ℝ) * C₁ ^ 2 * Real.exp ((1 / 2 : ℝ) * C₁ ^ 2)
  let K₂ : ℝ := N * (Cgap + 6 * L₂max * (s_dk * K₁))
  refine ⟨K₂, by positivity, fun u hu ↦ ?_⟩
  have hu_lt : ‖u - uStar‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
  have hu_sq_le : ‖u - uStar‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u - uStar)]
  have hs1_nn : 0 ≤ simplexScale (tightAlpha1 θ Xp uStar u) (tightBeta1 θ Xp uStar u) :=
    tightScale1_nonneg θ Xp uStar u
  have hs1_le : simplexScale (tightAlpha1 θ Xp uStar u) (tightBeta1 θ Xp uStar u) ≤
      K₁ * ‖u - uStar‖ ^ 2 := hK₁ u
  let Pu0 := attnLogits θ (embedZ1 θ Xp u)
  let Pu := s_dk • Pu0
  have hPu0_mem : matToVec Pu0 ∈ shiftedSimplex (tightAlpha1 θ Xp uStar u)
      (tightBeta1 θ Xp uStar u) :=
    (tightIterate_feasible θ Xp uStar u).containments.1
  let V := Option (Fin (w + p) × Fin (w + p))
  let Qv0 : V → Matrix (Fin (w + p)) (Fin (w + p)) ℝ := fun v ↦
    vecToMat (simplexVertex (tightAlpha1 θ Xp uStar u) (tightBeta1 θ Xp uStar u) v)
  let Qv : V → Matrix (Fin (w + p)) (Fin (w + p)) ℝ := fun v ↦ s_dk • Qv0 v
  have hQv0_mem : ∀ v : V, matToVec (Qv0 v) ∈
      shiftedSimplex (tightAlpha1 θ Xp uStar u) (tightBeta1 θ Xp uStar u) := fun v ↦ by
    rw [shiftedSimplex_eq_convexHull_vertices hs1_nn]
    exact subset_convexHull ℝ _ ⟨v, rfl⟩
  have hQv_Pu : ∀ (v : V) (i : Fin (w + p)),
      ‖matRow (Qv v) i - matRow Pu i‖ ≤ 2 * (s_dk * K₁) * ‖u - uStar‖ ^ 2 := fun v i ↦ by
    have heq : matRow (Qv v) i - matRow Pu i = s_dk • (matRow (Qv0 v) i - matRow Pu0 i) := by
      simp only [Qv, Pu, matRow_smul, smul_sub]
    rw [heq, norm_smul, Real.norm_of_nonneg hs_dk]
    have h1 := norm_matRow_sub_le (Qv0 v) Pu0 i
    have h2 := norm_sub_le_of_mem_shiftedSimplex (hQv0_mem v) hPu0_mem
    nlinarith
  have hQv_Pk : ∀ (v : V) (i : Fin (w + p)),
      ‖matRow (Qv v) i - matRow Pk i‖ ≤ C₁ * ‖u - uStar‖ := fun v i ↦ by
    have htri : ‖matRow (Qv v) i - matRow Pk i‖ ≤
        ‖matRow (Qv v) i - matRow Pu i‖ + ‖matRow Pu i - matRow Pk i‖ := by
      calc
        ‖matRow (Qv v) i - matRow Pk i‖
          = ‖(matRow (Qv v) i - matRow Pu i) + (matRow Pu i - matRow Pk i)‖ := by congr 1; abel
        _ ≤ ‖matRow (Qv v) i - matRow Pu i‖ + ‖matRow Pu i - matRow Pk i‖ := norm_add_le _ _
    have h1 := hQv_Pu v i
    have h2 : ‖matRow Pu i - matRow Pk i‖ ≤ (s_dk * L_P) * ‖u - uStar‖ := by
      have heq : matRow Pu i - matRow Pk i =
          s_dk • (matRow Pu0 i - matRow (attnLogits θ (embedZ1 θ Xp uStar)) i) := by
        simp only [Pu, Pk, matRow_smul, smul_sub]
      rw [heq, norm_smul, Real.norm_of_nonneg hs_dk]
      have hLPu := hLP u hu i
      nlinarith
    have hsq_u : ‖u - uStar‖ ^ 2 ≤ ‖u - uStar‖ := by nlinarith [norm_nonneg (u - uStar)]
    have h1' : ‖matRow (Qv v) i - matRow Pu i‖ ≤ 2 * (s_dk * K₁) * ‖u - uStar‖ :=
      h1.trans (mul_le_mul_of_nonneg_left hsq_u (by positivity))
    dsimp only [C₁]
    linarith
  have hQv_Qv : ∀ (v₁ v₂ : V) (i : Fin (w + p)),
      ‖matRow (Qv v₁) i - matRow (Qv v₂) i‖ ≤ 2 * (s_dk * K₁) * ‖u - uStar‖ ^ 2 :=
    fun v₁ v₂ i ↦ by
    have heq : matRow (Qv v₁) i - matRow (Qv v₂) i =
        s_dk • (matRow (Qv0 v₁) i - matRow (Qv0 v₂) i) := by
      simp only [Qv, matRow_smul, smul_sub]
    rw [heq, norm_smul, Real.norm_of_nonneg hs_dk]
    have h1 := norm_matRow_sub_le (Qv0 v₁) (Qv0 v₂) i
    have h2 := norm_sub_le_of_mem_shiftedSimplex (hQv0_mem v₁) (hQv0_mem v₂)
    nlinarith
  have hgap_v : ∀ (v : V) (i j : Fin (w + p)),
      stage2MatRUpper Pk (Qv v) i j - stage2MatRLower Pk (Qv v) i j ≤
        Cgap * ‖u - uStar‖ ^ 2 := fun v i j ↦ by
    have h1 := stage2RUpper_sub_stage2RLower_le (matRow Pk i) (matRow (Qv v) i) j
    have hn_le : ‖matRow (Qv v) i - matRow Pk i‖ ≤ C₁ * ‖u - uStar‖ := hQv_Pk v i
    have hsq1 : (1 / 2 : ℝ) * ‖matRow (Qv v) i - matRow Pk i‖ ^ 2 ≤
        (1 / 2 : ℝ) * C₁ ^ 2 * ‖u - uStar‖ ^ 2 := by
      have : ‖matRow (Qv v) i - matRow Pk i‖ ^ 2 ≤ (C₁ * ‖u - uStar‖) ^ 2 := by
        nlinarith [norm_nonneg (matRow (Qv v) i - matRow Pk i), norm_nonneg (u - uStar)]
      nlinarith
    have hsq2 : (1 / 2 : ℝ) * ‖matRow (Qv v) i - matRow Pk i‖ ^ 2 ≤ (1 / 2 : ℝ) * C₁ ^ 2 := by
      nlinarith [sq_nonneg C₁, sq_nonneg ‖u - uStar‖]
    calc
      stage2MatRUpper Pk (Qv v) i j - stage2MatRLower Pk (Qv v) i j
        ≤ ((1 / 2 : ℝ) * ‖matRow (Qv v) i - matRow Pk i‖ ^ 2) *
            Real.exp ((1 / 2 : ℝ) * ‖matRow (Qv v) i - matRow Pk i‖ ^ 2) := h1
      _ ≤ ((1 / 2 : ℝ) * C₁ ^ 2 * ‖u - uStar‖ ^ 2) * Real.exp ((1 / 2 : ℝ) * C₁ ^ 2) :=
          mul_le_mul hsq1 (Real.exp_le_exp.mpr hsq2) (Real.exp_nonneg _) (by positivity)
      _ = Cgap * ‖u - uStar‖ ^ 2 := by dsimp only [Cgap]; ring
  have hosc_v : ∀ (v₁ v₂ : V) (i j : Fin (w + p)),
      stage2MatRLower Pk (Qv v₁) i j - stage2MatRLower Pk (Qv v₂) i j ≤
        2 * L₂max * (s_dk * K₁) * ‖u - uStar‖ ^ 2 := fun v₁ v₂ i j ↦ by
    have hb1 : ‖matRow (Qv v₁) i - matRow Pk i‖ ≤ C₁ :=
      (hQv_Pk v₁ i).trans
        ((mul_le_mul_of_nonneg_left hu_lt.le (by positivity)).trans_eq (mul_one _))
    have hb2 : ‖matRow (Qv v₂) i - matRow Pk i‖ ≤ C₁ :=
      (hQv_Pk v₂ i).trans
        ((mul_le_mul_of_nonneg_left hu_lt.le (by positivity)).trans_eq (mul_one _))
    have hlip := (le_abs_self _).trans
      (hL₂ i (matRow (Qv v₁) i) (matRow (Qv v₂) i) hb1 hb2 j)
    have hL_le : L₂ i ≤ L₂max := by
      have hm : L₂ i ≤ ∑ l : Fin (w + p), L₂ l :=
        Finset.single_le_sum (fun l _ ↦ (hL₂_pos l).le) (Finset.mem_univ i)
      linarith
    have hd := hQv_Qv v₁ v₂ i
    calc
      stage2MatRLower Pk (Qv v₁) i j - stage2MatRLower Pk (Qv v₂) i j
        ≤ L₂ i * ‖matRow (Qv v₁) i - matRow (Qv v₂) i‖ := hlip
      _ ≤ L₂max * (2 * (s_dk * K₁) * ‖u - uStar‖ ^ 2) :=
          mul_le_mul hL_le hd (norm_nonneg _) hL₂max_pos.le
      _ = 2 * L₂max * (s_dk * K₁) * ‖u - uStar‖ ^ 2 := by ring
  have hsum_osc :
      (Finset.univ : Finset V).sup' Finset.univ_nonempty
          (fun v ↦ ∑ i : Fin (w + p), ∑ j : Fin (w + p), stage2MatRLower Pk (Qv v) i j) +
        (Finset.univ : Finset V).sup' Finset.univ_nonempty
          (fun v ↦ -(∑ i : Fin (w + p), ∑ j : Fin (w + p), stage2MatRLower Pk (Qv v) i j)) ≤
        N * (4 * L₂max * (s_dk * K₁)) * ‖u - uStar‖ ^ 2 := by
    refine (sup'_add_sup'_neg_le Finset.univ Finset.univ_nonempty _
      (D := N * (2 * L₂max * (s_dk * K₁)) * ‖u - uStar‖ ^ 2) fun v₁ _ v₂ _ ↦ ?_).trans_eq ?_
    · rw [← Finset.sum_sub_distrib]
      calc
        ∑ i : Fin (w + p), ((∑ j : Fin (w + p), stage2MatRLower Pk (Qv v₁) i j) -
            ∑ j : Fin (w + p), stage2MatRLower Pk (Qv v₂) i j)
          = ∑ i : Fin (w + p), ∑ j : Fin (w + p),
              (stage2MatRLower Pk (Qv v₁) i j - stage2MatRLower Pk (Qv v₂) i j) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_sub_distrib]
        _ ≤ ∑ _i : Fin (w + p), ∑ _j : Fin (w + p),
              2 * L₂max * (s_dk * K₁) * ‖u - uStar‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hosc_v v₁ v₂ i j
        _ = N * (2 * L₂max * (s_dk * K₁)) * ‖u - uStar‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, N]
            ring
    · ring
  have hbeta_le : tightBeta2 θ Xp uStar u ≤
      (Finset.univ : Finset V).sup' Finset.univ_nonempty
        (fun v ↦ ∑ i : Fin (w + p), ∑ j : Fin (w + p), stage2MatRLower Pk (Qv v) i j) +
        N * Cgap * ‖u - uStar‖ ^ 2 := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ ?_
    have hsplit : ∑ i : Fin (w + p), ∑ j : Fin (w + p), stage2MatRUpper Pk (Qv v) i j ≤
        (∑ i : Fin (w + p), ∑ j : Fin (w + p), stage2MatRLower Pk (Qv v) i j) +
          N * Cgap * ‖u - uStar‖ ^ 2 := by
      calc
        ∑ i : Fin (w + p), ∑ j : Fin (w + p), stage2MatRUpper Pk (Qv v) i j
          ≤ ∑ i : Fin (w + p), ∑ j : Fin (w + p),
              (stage2MatRLower Pk (Qv v) i j + Cgap * ‖u - uStar‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by linarith [hgap_v v i j]
        _ = (∑ i : Fin (w + p), ∑ j : Fin (w + p), stage2MatRLower Pk (Qv v) i j) +
              N * Cgap * ‖u - uStar‖ ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              Nat.cast_add, N]
            ring
    have hv_le := Finset.le_sup'
      (f := fun v ↦ ∑ i : Fin (w + p), ∑ j : Fin (w + p), stage2MatRLower Pk (Qv v) i j)
      (Finset.mem_univ v)
    linarith
  have halpha_le : ∑ ij : Fin (w + p) × Fin (w + p), tightAlpha2 θ Xp uStar u ij ≤
      (Finset.univ : Finset V).sup' Finset.univ_nonempty
        (fun v ↦ -(∑ i : Fin (w + p), ∑ j : Fin (w + p), stage2MatRLower Pk (Qv v) i j)) +
        N * (2 * L₂max * (s_dk * K₁)) * ‖u - uStar‖ ^ 2 := by
    obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun v ↦ -(∑ i : Fin (w + p), ∑ j : Fin (w + p), stage2MatRLower Pk (Qv v) i j))
    rw [hv₀, Fintype.sum_prod_type]
    have hterm : ∀ i j : Fin (w + p),
        tightAlpha2 θ Xp uStar u (i, j) ≤
          -stage2MatRLower Pk (Qv v₀) i j + 2 * L₂max * (s_dk * K₁) * ‖u - uStar‖ ^ 2 := by
      intro i j
      rw [tightAlpha2_apply]
      refine Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ ?_
      have ho := hosc_v v₀ v i j
      dsimp only [Pk, Qv, Qv0, s_dk] at ho ⊢
      linarith
    calc
      ∑ i : Fin (w + p), ∑ j : Fin (w + p), tightAlpha2 θ Xp uStar u (i, j)
        ≤ ∑ i : Fin (w + p), ∑ j : Fin (w + p),
            (-stage2MatRLower Pk (Qv v₀) i j + 2 * L₂max * (s_dk * K₁) * ‖u - uStar‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = -(∑ i : Fin (w + p), ∑ j : Fin (w + p), stage2MatRLower Pk (Qv v₀) i j) +
            N * (2 * L₂max * (s_dk * K₁)) * ‖u - uStar‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul, Nat.cast_add, N]
          ring
  change tightBeta2 θ Xp uStar u +
      ∑ ij : Fin (w + p) × Fin (w + p), tightAlpha2 θ Xp uStar u ij ≤ K₂ * ‖u - uStar‖ ^ 2
  calc
    tightBeta2 θ Xp uStar u + ∑ ij : Fin (w + p) × Fin (w + p), tightAlpha2 θ Xp uStar u ij
      ≤ N * Cgap * ‖u - uStar‖ ^ 2 + N * (4 * L₂max * (s_dk * K₁)) * ‖u - uStar‖ ^ 2 +
          N * (2 * L₂max * (s_dk * K₁)) * ‖u - uStar‖ ^ 2 := by
        linarith
    _ = K₂ * ‖u - uStar‖ ^ 2 := by dsimp only [K₂]; ring

private lemma exists_rowSoftmax_ball_bound (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uStar : Vec p) :
    ∃ C_r : ℝ, 0 ≤ C_r ∧ ∀ u ∈ Metric.ball uStar 1,
      ∀ (v : Option (Fin (w + p) × Fin (w + p))) (i : Fin (w + p)),
        ‖matRow (vecToMat (simplexVertex (tightAlpha2 θ Xp uStar u)
            (tightBeta2 θ Xp uStar u) v)) i -
          matRow (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp uStar))) i‖ ≤
            C_r * ‖u - uStar‖ := by
  obtain ⟨L_P, hLP_nn, hLP⟩ := exists_lipschitz_attnLogits_row θ Xp uStar
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := exists_tightScale2_le_sq θ Xp uStar
  let s_dk : ℝ := (Real.sqrt d_k)⁻¹
  have hs_dk : 0 ≤ s_dk := by positivity
  let Z₁k := embedZ1 θ Xp uStar
  let Pk := s_dk • attnLogits θ Z₁k
  let Rk := rowSoftmax Pk
  let L_Ps : ℝ := s_dk * L_P
  have hLPs_nn : 0 ≤ L_Ps := by positivity
  have hi_lip : ∀ i : Fin (w + p), ∃ L : ℝ, 0 < L ∧
      ∀ x x' : Vec (w + p), ‖x - matRow Pk i‖ ≤ L_Ps → ‖x' - matRow Pk i‖ ≤ L_Ps →
        ∀ j : Fin (w + p),
          |stage2RLower (matRow Pk i) x j - stage2RLower (matRow Pk i) x' j| ≤ L * ‖x - x'‖ :=
    fun i ↦ exists_lipschitz_stage2RLower (matRow Pk i) hLPs_nn
  choose L₂ hL₂_pos hL₂ using hi_lip
  let L₂max : ℝ := 1 + ∑ i : Fin (w + p), L₂ i
  have hL₂max_pos : 0 < L₂max := by
    have : 0 ≤ ∑ i : Fin (w + p), L₂ i := Finset.sum_nonneg fun i _ ↦ (hL₂_pos i).le
    linarith
  let C_soft : ℝ :=
    (w + p : ℝ) * ((1 / 2 : ℝ) * L_Ps * Real.exp ((1 / 2 : ℝ) * L_Ps ^ 2) + L₂max)
  let C_r : ℝ := 2 * K₂ + C_soft * L_Ps
  refine ⟨C_r, by positivity, fun u hu v i ↦ ?_⟩
  have hu_lt : ‖u - uStar‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
  have hu_sq_le : ‖u - uStar‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u - uStar)]
  have hs2_nn : 0 ≤ simplexScale (tightAlpha2 θ Xp uStar u) (tightBeta2 θ Xp uStar u) :=
    tightScale2_nonneg θ Xp uStar u
  have hs2_le : simplexScale (tightAlpha2 θ Xp uStar u) (tightBeta2 θ Xp uStar u) ≤
      K₂ * ‖u - uStar‖ ^ 2 := hK₂ u hu
  let Pu := s_dk • attnLogits θ (embedZ1 θ Xp u)
  let Ru := rowSoftmax Pu
  have hRu_mem : matToVec Ru ∈ shiftedSimplex (tightAlpha2 θ Xp uStar u)
      (tightBeta2 θ Xp uStar u) :=
    (tightIterate_feasible θ Xp uStar u).containments.2.1
  have hP_row : ‖matRow Pu i - matRow Pk i‖ ≤ L_Ps * ‖u - uStar‖ := by
    have heq : matRow Pu i - matRow Pk i =
        s_dk • (matRow (attnLogits θ (embedZ1 θ Xp u)) i - matRow (attnLogits θ Z₁k) i) := by
      simp only [Pu, Pk, matRow_smul, smul_sub]
    rw [heq, norm_smul, Real.norm_of_nonneg hs_dk]
    have h1 := hLP u hu i
    dsimp only [L_Ps, Z₁k]
    nlinarith
  have hP_row_bound : ‖matRow Pu i - matRow Pk i‖ ≤ L_Ps :=
    hP_row.trans ((mul_le_mul_of_nonneg_left hu_lt.le hLPs_nn).trans_eq (mul_one _))
  have hentry : ∀ j : Fin (w + p),
      |matRow Ru i j - matRow Rk i j| ≤
        ((1 / 2 : ℝ) * L_Ps * Real.exp ((1 / 2 : ℝ) * L_Ps ^ 2) + L₂max) *
          ‖matRow Pu i - matRow Pk i‖ := by
    intro j
    have hlow : stage2RLower (matRow Pk i) (matRow Pu i) j ≤ matRow Ru i j :=
      stage2RLower_le_softmax (matRow Pk i) (matRow Pu i) j
    have hup : matRow Ru i j ≤ stage2RUpper (matRow Pk i) (matRow Pu i) j :=
      softmax_le_stage2RUpper (matRow Pk i) (matRow Pu i) j
    have hgap := stage2RUpper_sub_stage2RLower_le (matRow Pk i) (matRow Pu i) j
    have hsq1 : (1 / 2 : ℝ) * ‖matRow Pu i - matRow Pk i‖ ^ 2 ≤
        (1 / 2 : ℝ) * L_Ps * ‖matRow Pu i - matRow Pk i‖ := by
      nlinarith [norm_nonneg (matRow Pu i - matRow Pk i)]
    have hsq2 : (1 / 2 : ℝ) * ‖matRow Pu i - matRow Pk i‖ ^ 2 ≤ (1 / 2 : ℝ) * L_Ps ^ 2 := by
      have : ‖matRow Pu i - matRow Pk i‖ ^ 2 ≤ L_Ps ^ 2 := by
        nlinarith [norm_nonneg (matRow Pu i - matRow Pk i)]
      linarith
    have hgap' : stage2RUpper (matRow Pk i) (matRow Pu i) j -
        stage2RLower (matRow Pk i) (matRow Pu i) j ≤
          (1 / 2 : ℝ) * L_Ps * Real.exp ((1 / 2 : ℝ) * L_Ps ^ 2) *
            ‖matRow Pu i - matRow Pk i‖ := by
      calc
        stage2RUpper (matRow Pk i) (matRow Pu i) j -
            stage2RLower (matRow Pk i) (matRow Pu i) j
          ≤ ((1 / 2 : ℝ) * ‖matRow Pu i - matRow Pk i‖ ^ 2) *
              Real.exp ((1 / 2 : ℝ) * ‖matRow Pu i - matRow Pk i‖ ^ 2) := hgap
        _ ≤ ((1 / 2 : ℝ) * L_Ps * ‖matRow Pu i - matRow Pk i‖) *
              Real.exp ((1 / 2 : ℝ) * L_Ps ^ 2) :=
            mul_le_mul hsq1 (Real.exp_le_exp.mpr hsq2) (Real.exp_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) * L_Ps * Real.exp ((1 / 2 : ℝ) * L_Ps ^ 2) *
              ‖matRow Pu i - matRow Pk i‖ := by ring
    have hlip0 := hL₂ i (matRow Pu i) (matRow Pk i) hP_row_bound
      (by simpa only [sub_self, norm_zero] using hLPs_nn) j
    rw [stage2RLower_self] at hlip0
    have hL_le : L₂ i ≤ L₂max := by
      have hm : L₂ i ≤ ∑ l : Fin (w + p), L₂ l :=
        Finset.single_le_sum (fun l _ ↦ (hL₂_pos l).le) (Finset.mem_univ i)
      linarith
    have hlip : |stage2RLower (matRow Pk i) (matRow Pu i) j - matRow Rk i j| ≤
        L₂max * ‖matRow Pu i - matRow Pk i‖ :=
      hlip0.trans (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _))
    have habs_diff : |matRow Ru i j - stage2RLower (matRow Pk i) (matRow Pu i) j| ≤
        (1 / 2 : ℝ) * L_Ps * Real.exp ((1 / 2 : ℝ) * L_Ps ^ 2) *
          ‖matRow Pu i - matRow Pk i‖ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
      linarith
    calc
      |matRow Ru i j - matRow Rk i j|
        = |(matRow Ru i j - stage2RLower (matRow Pk i) (matRow Pu i) j) +
            (stage2RLower (matRow Pk i) (matRow Pu i) j - matRow Rk i j)| := by ring_nf
      _ ≤ |matRow Ru i j - stage2RLower (matRow Pk i) (matRow Pu i) j| +
            |stage2RLower (matRow Pk i) (matRow Pu i) j - matRow Rk i j| := abs_add_le _ _
      _ ≤ ((1 / 2 : ℝ) * L_Ps * Real.exp ((1 / 2 : ℝ) * L_Ps ^ 2) + L₂max) *
            ‖matRow Pu i - matRow Pk i‖ := by linarith
  have hnorm1 :
      ‖matRow Ru i - matRow Rk i‖ ≤ ∑ j : Fin (w + p), |matRow Ru i j - matRow Rk i j| := by
    have hsq : ‖matRow Ru i - matRow Rk i‖ ^ 2 ≤
        (∑ j : Fin (w + p), |matRow Ru i j - matRow Rk i j|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg _
    nlinarith [norm_nonneg (matRow Ru i - matRow Rk i),
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (matRow Ru i j - matRow Rk i j)]
  have hRu_Rk : ‖matRow Ru i - matRow Rk i‖ ≤ C_soft * L_Ps * ‖u - uStar‖ := by
    calc
      ‖matRow Ru i - matRow Rk i‖
        ≤ ∑ _j : Fin (w + p),
            ((1 / 2 : ℝ) * L_Ps * Real.exp ((1 / 2 : ℝ) * L_Ps ^ 2) + L₂max) *
              ‖matRow Pu i - matRow Pk i‖ :=
          hnorm1.trans (Finset.sum_le_sum fun j _ ↦ hentry j)
      _ = C_soft * ‖matRow Pu i - matRow Pk i‖ := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, C_soft]
          ring
      _ ≤ C_soft * (L_Ps * ‖u - uStar‖) :=
          mul_le_mul_of_nonneg_left hP_row (by positivity)
      _ = C_soft * L_Ps * ‖u - uStar‖ := by ring
  let Rv_mat := vecToMat (simplexVertex (tightAlpha2 θ Xp uStar u) (tightBeta2 θ Xp uStar u) v)
  have hRv_mem : matToVec Rv_mat ∈ shiftedSimplex (tightAlpha2 θ Xp uStar u)
      (tightBeta2 θ Xp uStar u) := by
    rw [shiftedSimplex_eq_convexHull_vertices hs2_nn]
    exact subset_convexHull ℝ _ ⟨v, rfl⟩
  have h1 := norm_matRow_sub_le Rv_mat Ru i
  have h2 := norm_sub_le_of_mem_shiftedSimplex hRv_mem hRu_mem
  have htri : ‖matRow Rv_mat i - matRow Rk i‖ ≤
      ‖matRow Rv_mat i - matRow Ru i‖ + ‖matRow Ru i - matRow Rk i‖ := by
    calc
      ‖matRow Rv_mat i - matRow Rk i‖
        = ‖(matRow Rv_mat i - matRow Ru i) + (matRow Ru i - matRow Rk i)‖ := by congr 1; abel
      _ ≤ ‖matRow Rv_mat i - matRow Ru i‖ + ‖matRow Ru i - matRow Rk i‖ := norm_add_le _ _
  have hsq_u : ‖u - uStar‖ ^ 2 ≤ ‖u - uStar‖ := by nlinarith [norm_nonneg (u - uStar)]
  dsimp only [C_r]
  nlinarith [norm_nonneg (u - uStar)]

private lemma stage3SLower_osc_le (θ : TfeWeights w p d_k)
    (Rk : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁k : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (R₁ R₂ : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁u : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (j : Fin d_k) {C_r C_v B_rv K₂ s : ℝ}
    (hCr : 0 ≤ C_r) (hCv : 0 ≤ C_v) (_hK₂ : 0 ≤ K₂) (_hs : 0 ≤ s)
    (hr₁ : ‖matRow R₁ i - matRow Rk i‖ ≤ C_r)
    (hr₂ : ‖matRow R₂ i - matRow Rk i‖ ≤ C_r)
    (hvu : ‖valueCol θ Z₁u j - valueCol θ Z₁k j‖ ≤ C_v)
    (hB : ‖matRow Rk i - valueCol θ Z₁k j‖ + ‖matRow Rk i + valueCol θ Z₁k j‖ ≤ B_rv)
    (hdr : ‖matRow R₁ i - matRow R₂ i‖ ≤ 2 * K₂ * s) :
    stage3SLower θ Rk Z₁k R₁ Z₁u i j - stage3SLower θ Rk Z₁k R₂ Z₁u i j ≤
      (2 * K₂ * ((1 / 4 : ℝ) * (2 * B_rv + 2 * C_r + 2 * C_v) + (1 / 2 : ℝ) * B_rv)) * s := by
  set r₁ := matRow R₁ i
  set r₂ := matRow R₂ i
  set rk := matRow Rk i
  set vu := valueCol θ Z₁u j
  set vk := valueCol θ Z₁k j
  have hdiff_eq :
      stage3SLower θ Rk Z₁k R₁ Z₁u i j - stage3SLower θ Rk Z₁k R₂ Z₁u i j =
        (1 / 4 : ℝ) * (‖r₂ - vu‖ ^ 2 - ‖r₁ - vu‖ ^ 2) +
          (1 / 2 : ℝ) * ⟪rk + vk, r₁ - r₂⟫_ℝ := by
    have hinner : ⟪rk + vk, r₁ - rk⟫_ℝ - ⟪rk + vk, r₂ - rk⟫_ℝ = ⟪rk + vk, r₁ - r₂⟫_ℝ := by
      rw [← inner_sub_right, sub_sub_sub_cancel_right]
    simp only [stage3SLower_def]
    change (1 / 4 : ℝ) * ‖rk + vk‖ ^ 2 - (1 / 4 : ℝ) * ‖r₁ - vu‖ ^ 2 +
        (1 / 2 : ℝ) * ⟪rk + vk, r₁ - rk⟫_ℝ + (1 / 2 : ℝ) * ⟪rk + vk, vu - vk⟫_ℝ -
      ((1 / 4 : ℝ) * ‖rk + vk‖ ^ 2 - (1 / 4 : ℝ) * ‖r₂ - vu‖ ^ 2 +
        (1 / 2 : ℝ) * ⟪rk + vk, r₂ - rk⟫_ℝ + (1 / 2 : ℝ) * ⟪rk + vk, vu - vk⟫_ℝ) = _
    linear_combination (1 / 2 : ℝ) * hinner
  have hsq_diff : ‖r₂ - vu‖ ^ 2 - ‖r₁ - vu‖ ^ 2 ≤ (‖r₂ - vu‖ + ‖r₁ - vu‖) * ‖r₁ - r₂‖ := by
    have h1 : ‖r₂ - vu‖ - ‖r₁ - vu‖ ≤ ‖(r₂ - vu) - (r₁ - vu)‖ := norm_sub_norm_le _ _
    have h2 : (r₂ - vu) - (r₁ - vu) = -(r₁ - r₂) := by abel
    rw [h2, norm_neg] at h1
    nlinarith [norm_nonneg (r₂ - vu), norm_nonneg (r₁ - vu)]
  have hsum_norm : ‖r₂ - vu‖ + ‖r₁ - vu‖ ≤ 2 * ‖rk - vk‖ + 2 * C_r + 2 * C_v := by
    have hb1 : ‖r₁ - vu‖ ≤ ‖r₁ - rk‖ + ‖rk - vk‖ + ‖vk - vu‖ := by
      calc
        ‖r₁ - vu‖ = ‖(r₁ - rk) + (rk - vk) + (vk - vu)‖ := by congr 1; abel
        _ ≤ ‖(r₁ - rk) + (rk - vk)‖ + ‖vk - vu‖ := norm_add_le _ _
        _ ≤ ‖r₁ - rk‖ + ‖rk - vk‖ + ‖vk - vu‖ := by linarith [norm_add_le (r₁ - rk) (rk - vk)]
    have hb2 : ‖r₂ - vu‖ ≤ ‖r₂ - rk‖ + ‖rk - vk‖ + ‖vk - vu‖ := by
      calc
        ‖r₂ - vu‖ = ‖(r₂ - rk) + (rk - vk) + (vk - vu)‖ := by congr 1; abel
        _ ≤ ‖(r₂ - rk) + (rk - vk)‖ + ‖vk - vu‖ := norm_add_le _ _
        _ ≤ ‖r₂ - rk‖ + ‖rk - vk‖ + ‖vk - vu‖ := by linarith [norm_add_le (r₂ - rk) (rk - vk)]
    have hvu_rev : ‖vk - vu‖ ≤ C_v := by rwa [norm_sub_rev]
    linarith
  have hinn : ⟪rk + vk, r₁ - r₂⟫_ℝ ≤ ‖rk + vk‖ * ‖r₁ - r₂‖ := real_inner_le_norm _ _
  have hcoeff_le :
      (1 / 4 : ℝ) * (‖r₂ - vu‖ + ‖r₁ - vu‖) + (1 / 2 : ℝ) * ‖rk + vk‖ ≤
        (1 / 4 : ℝ) * (2 * B_rv + 2 * C_r + 2 * C_v) + (1 / 2 : ℝ) * B_rv := by
    have h1 : ‖rk - vk‖ ≤ B_rv := by linarith [norm_nonneg (rk + vk)]
    have h2 : ‖rk + vk‖ ≤ B_rv := by linarith [norm_nonneg (rk - vk)]
    linarith
  have hB_nn : 0 ≤ B_rv := by linarith [norm_nonneg (rk - vk), norm_nonneg (rk + vk)]
  rw [hdiff_eq]
  calc
    (1 / 4 : ℝ) * (‖r₂ - vu‖ ^ 2 - ‖r₁ - vu‖ ^ 2) + (1 / 2 : ℝ) * ⟪rk + vk, r₁ - r₂⟫_ℝ
      ≤ (1 / 4 : ℝ) * ((‖r₂ - vu‖ + ‖r₁ - vu‖) * ‖r₁ - r₂‖) +
          (1 / 2 : ℝ) * (‖rk + vk‖ * ‖r₁ - r₂‖) := by linarith
    _ = ((1 / 4 : ℝ) * (‖r₂ - vu‖ + ‖r₁ - vu‖) + (1 / 2 : ℝ) * ‖rk + vk‖) * ‖r₁ - r₂‖ := by ring
    _ ≤ ((1 / 4 : ℝ) * (2 * B_rv + 2 * C_r + 2 * C_v) + (1 / 2 : ℝ) * B_rv) * (2 * K₂ * s) :=
        mul_le_mul hcoeff_le hdr (norm_nonneg _) (by positivity)
    _ = (2 * K₂ * ((1 / 4 : ℝ) * (2 * B_rv + 2 * C_r + 2 * C_v) + (1 / 2 : ℝ) * B_rv)) * s := by
        ring

private lemma exists_tightScale3_le_sq (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uStar : Vec p) :
    ∃ K₃ : ℝ, 0 ≤ K₃ ∧ ∀ u ∈ Metric.ball uStar 1,
      simplexScale (tightAlpha3 θ Xp uStar u) (tightBeta3 θ Xp uStar u) ≤ K₃ * ‖u - uStar‖ ^ 2 := by
  obtain ⟨L_Z, hLZ, hZ⟩ := exists_lipschitz_embedZ1 θ Xp
  obtain ⟨L_V, hLV, hV⟩ := exists_lipschitz_valueCol θ
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := exists_tightScale2_le_sq θ Xp uStar
  obtain ⟨C_r, hCr_nn, hCr⟩ := exists_rowSoftmax_ball_bound θ Xp uStar
  let Z₁k := embedZ1 θ Xp uStar
  let Rk := rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ Z₁k)
  let V := Option (Fin (w + p) × Fin (w + p))
  let B_rv : ℝ := 1 + ∑ i : Fin (w + p), ∑ j : Fin d_k,
    (‖matRow Rk i - valueCol θ Z₁k j‖ + ‖matRow Rk i + valueCol θ Z₁k j‖)
  have hB_rv_pos : 0 < B_rv := by
    have hnn : 0 ≤ ∑ i : Fin (w + p), ∑ j : Fin d_k,
        (‖matRow Rk i - valueCol θ Z₁k j‖ + ‖matRow Rk i + valueCol θ Z₁k j‖) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
    linarith
  let N : ℝ := (w + p : ℝ) * (d_k : ℝ)
  let Cgap : ℝ := (1 / 2 : ℝ) * (C_r ^ 2 + L_V ^ 2 * L_Z ^ 2)
  let Cosc : ℝ := 2 * K₂ * ((1 / 4 : ℝ) * (2 * B_rv + 2 * C_r + 2 * L_V * L_Z) + (1 / 2 : ℝ) * B_rv)
  let K₃ : ℝ := N * (Cgap + 3 * Cosc)
  refine ⟨K₃, by positivity, fun u hu ↦ ?_⟩
  have hu_lt : ‖u - uStar‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
  have hu_sq_le : ‖u - uStar‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u - uStar)]
  have hs2_nn : 0 ≤ simplexScale (tightAlpha2 θ Xp uStar u) (tightBeta2 θ Xp uStar u) :=
    tightScale2_nonneg θ Xp uStar u
  have hs2_le : simplexScale (tightAlpha2 θ Xp uStar u) (tightBeta2 θ Xp uStar u) ≤
      K₂ * ‖u - uStar‖ ^ 2 := hK₂ u hu
  let Rv : V → Matrix (Fin (w + p)) (Fin (w + p)) ℝ := fun v ↦
    vecToMat (simplexVertex (tightAlpha2 θ Xp uStar u) (tightBeta2 θ Xp uStar u) v)
  have hRv_mem : ∀ v : V, matToVec (Rv v) ∈
      shiftedSimplex (tightAlpha2 θ Xp uStar u) (tightBeta2 θ Xp uStar u) := fun v ↦ by
    rw [shiftedSimplex_eq_convexHull_vertices hs2_nn]
    exact subset_convexHull ℝ _ ⟨v, rfl⟩
  have hRv_Rk : ∀ (v : V) (i : Fin (w + p)),
      ‖matRow (Rv v) i - matRow Rk i‖ ≤ C_r * ‖u - uStar‖ := fun v i ↦ hCr u hu v i
  have hRv_Rv : ∀ (v₁ v₂ : V) (i : Fin (w + p)),
      ‖matRow (Rv v₁) i - matRow (Rv v₂) i‖ ≤ 2 * K₂ * ‖u - uStar‖ ^ 2 := fun v₁ v₂ i ↦ by
    have h1 := norm_matRow_sub_le (Rv v₁) (Rv v₂) i
    have h2 := norm_sub_le_of_mem_shiftedSimplex (hRv_mem v₁) (hRv_mem v₂)
    nlinarith
  have hv_diff : ∀ j : Fin d_k,
      ‖valueCol θ (embedZ1 θ Xp u) j - valueCol θ Z₁k j‖ ≤ L_V * L_Z * ‖u - uStar‖ := fun j ↦
    (hV (embedZ1 θ Xp u) Z₁k j).trans ((mul_le_mul_of_nonneg_left (hZ u uStar) hLV.le).trans_eq
      (by ring))
  have hgap_v : ∀ (v : V) (i : Fin (w + p)) (j : Fin d_k),
      stage3SUpper θ Rk Z₁k (Rv v) (embedZ1 θ Xp u) i j -
        stage3SLower θ Rk Z₁k (Rv v) (embedZ1 θ Xp u) i j ≤
          Cgap * ‖u - uStar‖ ^ 2 := fun v i j ↦ by
    have h1 := stage3SUpper_sub_stage3SLower θ Rk Z₁k (Rv v) (embedZ1 θ Xp u) i j
    have hr_sq : ‖matRow (Rv v) i - matRow Rk i‖ ^ 2 ≤ C_r ^ 2 * ‖u - uStar‖ ^ 2 := by
      have hn := hRv_Rk v i
      nlinarith [norm_nonneg (matRow (Rv v) i - matRow Rk i), norm_nonneg (u - uStar)]
    have hv_sq : ‖valueCol θ (embedZ1 θ Xp u) j - valueCol θ Z₁k j‖ ^ 2 ≤
        L_V ^ 2 * L_Z ^ 2 * ‖u - uStar‖ ^ 2 := by
      have hn := hv_diff j
      nlinarith [norm_nonneg (valueCol θ (embedZ1 θ Xp u) j - valueCol θ Z₁k j),
        norm_nonneg (u - uStar)]
    dsimp only [Cgap]
    linarith
  have hosc_v : ∀ (v₁ v₂ : V) (i : Fin (w + p)) (j : Fin d_k),
      stage3SLower θ Rk Z₁k (Rv v₁) (embedZ1 θ Xp u) i j -
        stage3SLower θ Rk Z₁k (Rv v₂) (embedZ1 θ Xp u) i j ≤
          Cosc * ‖u - uStar‖ ^ 2 := fun v₁ v₂ i j ↦ by
    have hB_ij : ‖matRow Rk i - valueCol θ Z₁k j‖ + ‖matRow Rk i + valueCol θ Z₁k j‖ ≤ B_rv := by
      have hm1 : ‖matRow Rk i - valueCol θ Z₁k j‖ + ‖matRow Rk i + valueCol θ Z₁k j‖ ≤
          ∑ l : Fin d_k, (‖matRow Rk i - valueCol θ Z₁k l‖ + ‖matRow Rk i + valueCol θ Z₁k l‖) :=
        Finset.single_le_sum
          (f := fun l : Fin d_k ↦
            ‖matRow Rk i - valueCol θ Z₁k l‖ + ‖matRow Rk i + valueCol θ Z₁k l‖)
          (fun _ _ ↦ by positivity) (Finset.mem_univ j)
      have hm2 : (∑ l : Fin d_k,
          (‖matRow Rk i - valueCol θ Z₁k l‖ + ‖matRow Rk i + valueCol θ Z₁k l‖)) ≤
          ∑ i' : Fin (w + p), ∑ l : Fin d_k,
            (‖matRow Rk i' - valueCol θ Z₁k l‖ + ‖matRow Rk i' + valueCol θ Z₁k l‖) :=
        Finset.single_le_sum
          (f := fun i' : Fin (w + p) ↦ ∑ l : Fin d_k,
            (‖matRow Rk i' - valueCol θ Z₁k l‖ + ‖matRow Rk i' + valueCol θ Z₁k l‖))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
          (Finset.mem_univ i)
      dsimp only [B_rv]
      linarith
    have hvu_1 : ‖valueCol θ (embedZ1 θ Xp u) j - valueCol θ Z₁k j‖ ≤ L_V * L_Z :=
      (hv_diff j).trans ((mul_le_mul_of_nonneg_left hu_lt.le (by positivity)).trans_eq (mul_one _))
    have hr1_1 : ‖matRow (Rv v₁) i - matRow Rk i‖ ≤ C_r :=
      (hRv_Rk v₁ i).trans ((mul_le_mul_of_nonneg_left hu_lt.le hCr_nn).trans_eq (mul_one _))
    have hr2_1 : ‖matRow (Rv v₂) i - matRow Rk i‖ ≤ C_r :=
      (hRv_Rk v₂ i).trans ((mul_le_mul_of_nonneg_left hu_lt.le hCr_nn).trans_eq (mul_one _))
    exact (stage3SLower_osc_le θ Rk Z₁k (Rv v₁) (Rv v₂) (embedZ1 θ Xp u) i j
      hCr_nn (by positivity) hK₂_nn (sq_nonneg _)
      hr1_1 hr2_1 hvu_1
      hB_ij (hRv_Rv v₁ v₂ i)).trans_eq (by dsimp only [Cosc]; ring)
  have hsum_osc :
      (Finset.univ : Finset V).sup' Finset.univ_nonempty
          (fun v ↦ ∑ i : Fin (w + p), ∑ j : Fin d_k,
            stage3SLower θ Rk Z₁k (Rv v) (embedZ1 θ Xp u) i j) +
        (Finset.univ : Finset V).sup' Finset.univ_nonempty
          (fun v ↦ -(∑ i : Fin (w + p), ∑ j : Fin d_k,
            stage3SLower θ Rk Z₁k (Rv v) (embedZ1 θ Xp u) i j)) ≤
        N * (2 * Cosc) * ‖u - uStar‖ ^ 2 := by
    refine (sup'_add_sup'_neg_le Finset.univ Finset.univ_nonempty _
      (D := N * Cosc * ‖u - uStar‖ ^ 2) fun v₁ _ v₂ _ ↦ ?_).trans_eq ?_
    · rw [← Finset.sum_sub_distrib]
      calc
        ∑ i : Fin (w + p), ((∑ j : Fin d_k, stage3SLower θ Rk Z₁k (Rv v₁) (embedZ1 θ Xp u) i j) -
            ∑ j : Fin d_k, stage3SLower θ Rk Z₁k (Rv v₂) (embedZ1 θ Xp u) i j)
          = ∑ i : Fin (w + p), ∑ j : Fin d_k,
              (stage3SLower θ Rk Z₁k (Rv v₁) (embedZ1 θ Xp u) i j -
                stage3SLower θ Rk Z₁k (Rv v₂) (embedZ1 θ Xp u) i j) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_sub_distrib]
        _ ≤ ∑ _i : Fin (w + p), ∑ _j : Fin d_k, Cosc * ‖u - uStar‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hosc_v v₁ v₂ i j
        _ = N * Cosc * ‖u - uStar‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, N]
            ring
    · ring
  have hbeta_le : tightBeta3 θ Xp uStar u ≤
      (Finset.univ : Finset V).sup' Finset.univ_nonempty
        (fun v ↦ ∑ i : Fin (w + p), ∑ j : Fin d_k,
          stage3SLower θ Rk Z₁k (Rv v) (embedZ1 θ Xp u) i j) +
        N * Cgap * ‖u - uStar‖ ^ 2 := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ ?_
    have hsplit : ∑ i : Fin (w + p), ∑ j : Fin d_k,
          stage3SUpper θ Rk Z₁k (Rv v) (embedZ1 θ Xp u) i j ≤
        (∑ i : Fin (w + p), ∑ j : Fin d_k, stage3SLower θ Rk Z₁k (Rv v) (embedZ1 θ Xp u) i j) +
          N * Cgap * ‖u - uStar‖ ^ 2 := by
      calc
        ∑ i : Fin (w + p), ∑ j : Fin d_k, stage3SUpper θ Rk Z₁k (Rv v) (embedZ1 θ Xp u) i j
          ≤ ∑ i : Fin (w + p), ∑ j : Fin d_k,
              (stage3SLower θ Rk Z₁k (Rv v) (embedZ1 θ Xp u) i j + Cgap * ‖u - uStar‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by linarith [hgap_v v i j]
        _ = (∑ i : Fin (w + p), ∑ j : Fin d_k,
              stage3SLower θ Rk Z₁k (Rv v) (embedZ1 θ Xp u) i j) + N * Cgap * ‖u - uStar‖ ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              Nat.cast_add, N]
            ring
    have hv_le := Finset.le_sup'
      (f := fun v ↦ ∑ i : Fin (w + p), ∑ j : Fin d_k,
        stage3SLower θ Rk Z₁k (Rv v) (embedZ1 θ Xp u) i j)
      (Finset.mem_univ v)
    linarith
  have halpha_le : ∑ ij : Fin (w + p) × Fin d_k, tightAlpha3 θ Xp uStar u ij ≤
      (Finset.univ : Finset V).sup' Finset.univ_nonempty
        (fun v ↦ -(∑ i : Fin (w + p), ∑ j : Fin d_k,
          stage3SLower θ Rk Z₁k (Rv v) (embedZ1 θ Xp u) i j)) +
        N * Cosc * ‖u - uStar‖ ^ 2 := by
    obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun v ↦ -(∑ i : Fin (w + p), ∑ j : Fin d_k,
        stage3SLower θ Rk Z₁k (Rv v) (embedZ1 θ Xp u) i j))
    rw [hv₀, Fintype.sum_prod_type]
    have hterm : ∀ i : Fin (w + p), ∀ j : Fin d_k,
        tightAlpha3 θ Xp uStar u (i, j) ≤
          -stage3SLower θ Rk Z₁k (Rv v₀) (embedZ1 θ Xp u) i j + Cosc * ‖u - uStar‖ ^ 2 := by
      intro i j
      rw [tightAlpha3_apply]
      refine Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ ?_
      have ho := hosc_v v₀ v i j
      dsimp only [Z₁k, Rk, Rv] at ho ⊢
      linarith
    calc
      ∑ i : Fin (w + p), ∑ j : Fin d_k, tightAlpha3 θ Xp uStar u (i, j)
        ≤ ∑ i : Fin (w + p), ∑ j : Fin d_k,
            (-stage3SLower θ Rk Z₁k (Rv v₀) (embedZ1 θ Xp u) i j + Cosc * ‖u - uStar‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = -(∑ i : Fin (w + p), ∑ j : Fin d_k,
            stage3SLower θ Rk Z₁k (Rv v₀) (embedZ1 θ Xp u) i j) +
            N * Cosc * ‖u - uStar‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul, Nat.cast_add, N]
          ring
  change tightBeta3 θ Xp uStar u +
      ∑ ij : Fin (w + p) × Fin d_k, tightAlpha3 θ Xp uStar u ij ≤ K₃ * ‖u - uStar‖ ^ 2
  calc
    tightBeta3 θ Xp uStar u + ∑ ij : Fin (w + p) × Fin d_k, tightAlpha3 θ Xp uStar u ij
      ≤ N * Cgap * ‖u - uStar‖ ^ 2 + N * (2 * Cosc) * ‖u - uStar‖ ^ 2 +
          N * Cosc * ‖u - uStar‖ ^ 2 := by
        linarith
    _ = K₃ * ‖u - uStar‖ ^ 2 := by dsimp only [K₃]; ring

private lemma differentiable_finset_sum_u {α : Type*}
    (s : Finset α) (f : α → Vec p → ℝ) (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun u ↦ ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using differentiable_const (0 : ℝ)
  | @insert a t ha ih =>
    have ha_d : Differentiable ℝ (f a) := hf a (Finset.mem_insert_self a t)
    have ht_d : Differentiable ℝ (fun u ↦ ∑ i ∈ t, f i u) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun u ↦ ∑ i ∈ insert a t, f i u) = fun u ↦ f a u + ∑ i ∈ t, f i u := by
      ext u; rw [Finset.sum_insert ha]
    rw [heq]
    exact ha_d.add ht_d

private lemma differentiable_affineMap_of_finiteDimensional {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →ᵃ[ℝ] F) :
    Differentiable ℝ A := by
  have heq : (A : E → F) = fun x ↦ A.linear.toContinuousLinearMap x + A 0 := by
    ext x
    have hv := A.map_vadd (0 : E) x
    rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
    exact hv
  rw [heq]
  exact A.linear.toContinuousLinearMap.differentiable.add (differentiable_const _)

private lemma differentiable_queryRow (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (hz : Differentiable ℝ (fun u : Vec p ↦ (matToVec (embedZ1 θ Xp u)).ofLp))
    (i : Fin (w + p)) :
    Differentiable ℝ (fun u : Vec p ↦ queryRow θ (embedZ1 θ Xp u) i) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d_k ↦ ℝ)).symm.differentiable.comp
    (differentiable_pi.mpr fun c ↦ by
      have heq : (fun u : Vec p ↦ queryMat θ (embedZ1 θ Xp u) i c) =
          fun u ↦ (∑ l : Fin d_k, (matToVec (embedZ1 θ Xp u)).ofLp (i, l) * θ.wQ c l) + θ.bQ c := by
        ext u; simp [queryMat_apply, Matrix.mul_apply, Matrix.transpose_apply, matToVec_apply]
      rw [heq]
      exact (differentiable_finset_sum_u Finset.univ _ fun l _ ↦
        ((differentiable_apply (i, l)).comp hz).mul (differentiable_const _)).add
        (differentiable_const _))

private lemma differentiable_keyRow (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (hz : Differentiable ℝ (fun u : Vec p ↦ (matToVec (embedZ1 θ Xp u)).ofLp))
    (j : Fin (w + p)) :
    Differentiable ℝ (fun u : Vec p ↦ keyRow θ (embedZ1 θ Xp u) j) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d_k ↦ ℝ)).symm.differentiable.comp
    (differentiable_pi.mpr fun c ↦ by
      have heq : (fun u : Vec p ↦ keyMat θ (embedZ1 θ Xp u) j c) =
          fun u ↦ (∑ l : Fin d_k, (matToVec (embedZ1 θ Xp u)).ofLp (j, l) * θ.wK c l) + θ.bK c := by
        ext u; simp [keyMat_apply, Matrix.mul_apply, Matrix.transpose_apply, matToVec_apply]
      rw [heq]
      exact (differentiable_finset_sum_u Finset.univ _ fun l _ ↦
        ((differentiable_apply (j, l)).comp hz).mul (differentiable_const _)).add
        (differentiable_const _))

private lemma differentiable_valueCol (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (hz : Differentiable ℝ (fun u : Vec p ↦ (matToVec (embedZ1 θ Xp u)).ofLp))
    (j : Fin d_k) :
    Differentiable ℝ (fun u : Vec p ↦ valueCol θ (embedZ1 θ Xp u) j) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (w + p) ↦ ℝ)).symm.differentiable.comp
    (differentiable_pi.mpr fun i ↦ by
      have heq : (fun u : Vec p ↦ valueMat θ (embedZ1 θ Xp u) i j) =
          fun u ↦ (∑ c : Fin d_k, (matToVec (embedZ1 θ Xp u)).ofLp (i, c) * θ.wV j c) + θ.bV j := by
        ext u; simp [valueMat_apply, Matrix.mul_apply, Matrix.transpose_apply, matToVec_apply]
      rw [heq]
      exact (differentiable_finset_sum_u Finset.univ _ fun c _ ↦
        ((differentiable_apply (i, c)).comp hz).mul (differentiable_const _)).add
        (differentiable_const _))

private lemma differentiable_scaledAttnScore (θ : TfeWeights w p d_k)
    (Xp : Matrix (Fin w) (Fin 2) ℝ) :
    Differentiable ℝ (fun u : Vec p ↦ matToVec (scaledAttnScore θ (embedZ1 θ Xp u))) := by
  have hz : Differentiable ℝ (fun u : Vec p ↦ (matToVec (embedZ1 θ Xp u)).ofLp) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (w + p) × Fin d_k ↦ ℝ)).differentiable.comp
      (differentiable_affineMap_of_finiteDimensional (embedZ1Affine θ Xp))
  have hq := differentiable_queryRow θ Xp hz
  have hk := differentiable_keyRow θ Xp hz
  have hv := differentiable_valueCol θ Xp hz
  have hp : ∀ i j : Fin (w + p),
      Differentiable ℝ (fun u : Vec p ↦
        ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u)) i j) := fun i j ↦ by
    have heq : (fun u : Vec p ↦
          ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u)) i j) =
        fun u ↦ (Real.sqrt d_k)⁻¹ *
          ⟪queryRow θ (embedZ1 θ Xp u) i, keyRow θ (embedZ1 θ Xp u) j⟫_ℝ := by
      ext u; simp [Matrix.smul_apply, smul_eq_mul, attnLogits_apply]
    rw [heq]
    exact (differentiable_const _).mul (Differentiable.inner ℝ (hq i) (hk j))
  have hr : ∀ i j : Fin (w + p),
      Differentiable ℝ (fun u : Vec p ↦
        rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u)) i j) :=
    fun i j ↦ by
      have hne : (Finset.univ : Finset (Fin (w + p))).Nonempty := Finset.univ_nonempty_iff.mpr ⟨i⟩
      have hnum : Differentiable ℝ (fun u : Vec p ↦
          Real.exp (((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u)) i j)) := (hp i j).exp
      have hden : Differentiable ℝ (fun u : Vec p ↦
          ∑ l : Fin (w + p),
            Real.exp (((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u)) i l)) :=
        differentiable_finset_sum_u Finset.univ _ fun l _ ↦ (hp i l).exp
      have heq : (fun u : Vec p ↦
            rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u)) i j) =
          fun u ↦ Real.exp (((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u)) i j) *
            (∑ l : Fin (w + p),
              Real.exp (((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u)) i l))⁻¹ := by
        ext u
        rw [rowSoftmax_apply, Finset.softmax_apply, div_eq_mul_inv]
      rw [heq]
      exact hnum.mul (hden.inv fun u ↦ (Finset.sum_pos (fun l _ ↦ Real.exp_pos _) hne).ne')
  refine (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin (w + p) × Fin d_k ↦ ℝ)).symm.differentiable.comp
    (differentiable_pi.mpr fun ⟨i, j⟩ ↦ ?_)
  have hrr : Differentiable ℝ (fun u : Vec p ↦
      matRow (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u))) i) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (w + p) ↦ ℝ)).symm.differentiable.comp
      (differentiable_pi.mpr fun l ↦ hr i l)
  have heq : (fun u : Vec p ↦ scaledAttnScore θ (embedZ1 θ Xp u) i j) =
      fun u ↦ ⟪matRow (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u))) i,
        valueCol θ (embedZ1 θ Xp u) j⟫_ℝ := by
    ext u; rw [scaledAttnScore_def, attnOutput_apply]
  rw [heq]
  exact Differentiable.inner ℝ hrr (hv j)

private lemma differentiable_tfePredict (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ) :
    Differentiable ℝ (tfePredict θ Xp) := by
  have hpred_eq : tfePredict θ Xp = fun u ↦
      readoutYAffine θ
        (embedZ1Affine θ Xp u, matToVec (scaledAttnScore θ (embedZ1 θ Xp u))) := by
    ext u
    rw [tfePredict_def, readoutYAffine_apply, embedZ1Affine_apply, vecToMat_matToVec,
      vecToMat_matToVec]
  rw [hpred_eq]
  exact (differentiable_affineMap_of_finiteDimensional (readoutYAffine θ)).comp
    ((differentiable_affineMap_of_finiteDimensional (embedZ1Affine θ Xp)).prodMk
      (differentiable_scaledAttnScore θ Xp))

private lemma differentiable_mpcCost (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (yRef : Vec p) (uPrev lam : ℝ) :
    Differentiable ℝ (mpcCost θ Xp yRef uPrev lam) := by
  have hpred : Differentiable ℝ (tfePredict θ Xp) := differentiable_tfePredict θ Xp
  have hdu : Differentiable ℝ (deltaU (p := p) uPrev) :=
    differentiable_affineMap_of_finiteDimensional (deltaUAffine uPrev)
  have heq : mpcCost θ Xp yRef uPrev lam = fun u ↦
      ⟪tfePredict θ Xp u - yRef, tfePredict θ Xp u - yRef⟫_ℝ +
        lam * ⟪deltaU uPrev u, deltaU uPrev u⟫_ℝ := by
    ext u
    rw [mpcCost_def, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [heq]
  have herr := hpred.sub (differentiable_const yRef)
  exact (Differentiable.inner ℝ herr herr).add
    ((differentiable_const lam).mul (Differentiable.inner ℝ hdu hdu))

/-- **Quadratic surrogate majorization gap**: around any linearization point `uStar`, the
tight-simplex subproblem cost `g(u) = ccpSubCost ... (tightIterate θ Xp uStar u)` satisfies
`ccpSubCost ... (tightIterate θ Xp uStar u) - mpcCost ... u ≤ C * ‖u - uStar‖ ^ 2` for all
`u ∈ Metric.ball uStar 1`. -/
theorem exists_ccpSubCost_tightIterate_sub_mpcCost_le_sq (θ : TfeWeights w p d_k)
    (Xp : Matrix (Fin w) (Fin 2) ℝ) (yRef : Vec p) (uPrev lam : ℝ) (uStar : Vec p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Metric.ball uStar 1,
      ccpSubCost θ Xp yRef uPrev lam (tightIterate θ Xp uStar u) -
        mpcCost θ Xp yRef uPrev lam u ≤ C * ‖u - uStar‖ ^ 2 := by
  obtain ⟨L_R, hLR, hR⟩ := exists_lipschitz_readoutY θ
  obtain ⟨K₃, hK₃_nn, hK₃⟩ := exists_tightScale3_le_sq θ Xp uStar
  let V := Option (Fin (w + p) × Fin d_k)
  have hcont_m : Continuous (fun u : Vec p ↦
      (Finset.univ : Finset V).sup' Finset.univ_nonempty (fun v ↦
        ‖readoutY θ (embedZ1 θ Xp u)
          (vecToMat (simplexVertex (tightAlpha3 θ Xp uStar u) (tightBeta3 θ Xp uStar u) v)) -
          yRef‖) + ‖tfePredict θ Xp u - yRef‖) := by
    have htight := continuous_tightIterate θ Xp uStar
    have ha3 : Continuous (tightAlpha3 θ Xp uStar) :=
      continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp htight)))))
    have hb3 : Continuous (tightBeta3 θ Xp uStar) :=
      continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp htight)))))
    have hz : Continuous (fun u : Vec p ↦ matToVec (embedZ1 θ Xp u)) := continuous_embedZ1 θ Xp
    have hread : Continuous (fun r : MatVec (w + p) d_k × MatVec (w + p) d_k ↦
        readoutY θ (vecToMat r.1) (vecToMat r.2)) :=
      AffineMap.continuous_of_finiteDimensional (readoutYAffine θ)
    have hpred : Continuous (tfePredict θ Xp) := (differentiable_tfePredict θ Xp).continuous
    refine Continuous.add (Continuous.finset_sup'_apply Finset.univ_nonempty fun v _ ↦ ?_) ?_
    · have hv : Continuous (fun u : Vec p ↦
          simplexVertex (tightAlpha3 θ Xp uStar u) (tightBeta3 θ Xp uStar u) v) :=
        (AffineMap.continuous_of_finiteDimensional (simplexVertexAffine v)).comp (ha3.prodMk hb3)
      exact ((hread.comp (hz.prodMk hv)).sub continuous_const).norm
    · exact (hpred.sub continuous_const).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall uStar 1).exists_bound_of_continuousOn hcont_m.continuousOn
  let Mpos : ℝ := max 0 M
  let C : ℝ := Mpos * (2 * L_R * K₃)
  refine ⟨C, by positivity, fun u hu ↦ ?_⟩
  have hmem_cb : u ∈ Metric.closedBall uStar 1 := Metric.ball_subset_closedBall hu
  have hM_u :
      (Finset.univ : Finset V).sup' Finset.univ_nonempty (fun v ↦
        ‖readoutY θ (embedZ1 θ Xp u)
          (vecToMat (simplexVertex (tightAlpha3 θ Xp uStar u) (tightBeta3 θ Xp uStar u) v)) -
          yRef‖) + ‖tfePredict θ Xp u - yRef‖ ≤ Mpos := by
    have h1 := hM u hmem_cb
    have hnn : 0 ≤ (Finset.univ : Finset V).sup' Finset.univ_nonempty (fun v ↦
        ‖readoutY θ (embedZ1 θ Xp u)
          (vecToMat (simplexVertex (tightAlpha3 θ Xp uStar u) (tightBeta3 θ Xp uStar u) v)) -
          yRef‖) + ‖tfePredict θ Xp u - yRef‖ := by
      have h0 := Finset.le_sup' (f := fun v : V ↦
        ‖readoutY θ (embedZ1 θ Xp u)
          (vecToMat (simplexVertex (tightAlpha3 θ Xp uStar u) (tightBeta3 θ Xp uStar u) v)) -
          yRef‖) (Finset.mem_univ (none : V))
      linarith [norm_nonneg (readoutY θ (embedZ1 θ Xp u)
        (vecToMat (simplexVertex (tightAlpha3 θ Xp uStar u)
          (tightBeta3 θ Xp uStar u) none)) - yRef),
        norm_nonneg (tfePredict θ Xp u - yRef)]
    rw [Real.norm_of_nonneg hnn] at h1
    exact h1.trans (le_max_right 0 M)
  have hfeas := tightIterate_feasible θ Xp uStar u
  have hs3_nn : 0 ≤ simplexScale (tightAlpha3 θ Xp uStar u) (tightBeta3 θ Xp uStar u) :=
    tightScale3_nonneg θ Xp uStar u
  have hs3_le : simplexScale (tightAlpha3 θ Xp uStar u) (tightBeta3 θ Xp uStar u) ≤
      K₃ * ‖u - uStar‖ ^ 2 := hK₃ u hu
  rw [ccpSubCost_eq_sup'_vertices θ Xp yRef uPrev lam (d := tightIterate θ Xp uStar u) hs3_nn,
    mpcCost_def]
  have hproj :
      ccpU (tightIterate θ Xp uStar u) = u ∧
      ccpAlpha3 (tightIterate θ Xp uStar u) = tightAlpha3 θ Xp uStar u ∧
      ccpBeta3 (tightIterate θ Xp uStar u) = tightBeta3 θ Xp uStar u :=
    ⟨rfl, rfl, rfl⟩
  rw [hproj.1, hproj.2.1, hproj.2.2]
  have hsub_eq :
      ((Finset.univ : Finset V).sup' Finset.univ_nonempty (fun v ↦
        ‖readoutY θ (embedZ1 θ Xp u)
          (vecToMat (simplexVertex (tightAlpha3 θ Xp uStar u) (tightBeta3 θ Xp uStar u) v)) -
          yRef‖ ^ 2) + lam * ‖deltaU uPrev u‖ ^ 2) -
        (‖tfePredict θ Xp u - yRef‖ ^ 2 + lam * ‖deltaU uPrev u‖ ^ 2) =
      (Finset.univ : Finset V).sup' Finset.univ_nonempty (fun v ↦
        ‖readoutY θ (embedZ1 θ Xp u)
          (vecToMat (simplexVertex (tightAlpha3 θ Xp uStar u) (tightBeta3 θ Xp uStar u) v)) -
          yRef‖ ^ 2) - ‖tfePredict θ Xp u - yRef‖ ^ 2 := by ring
  rw [hsub_eq, sub_le_iff_le_add]
  refine Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ ?_
  set a := readoutY θ (embedZ1 θ Xp u)
    (vecToMat (simplexVertex (tightAlpha3 θ Xp uStar u) (tightBeta3 θ Xp uStar u) v)) - yRef
  set b := tfePredict θ Xp u - yRef
  have hab_diff : a - b =
      readoutY θ (embedZ1 θ Xp u)
        (vecToMat (simplexVertex (tightAlpha3 θ Xp uStar u) (tightBeta3 θ Xp uStar u) v)) -
        readoutY θ (embedZ1 θ Xp u) (scaledAttnScore θ (embedZ1 θ Xp u)) := by
    dsimp only [a, b]
    rw [tfePredict_def]
    abel
  have hv_mem : simplexVertex (tightAlpha3 θ Xp uStar u) (tightBeta3 θ Xp uStar u) v ∈
      shiftedSimplex (tightAlpha3 θ Xp uStar u) (tightBeta3 θ Xp uStar u) := by
    rw [shiftedSimplex_eq_convexHull_vertices hs3_nn]
    exact subset_convexHull ℝ _ ⟨v, rfl⟩
  have hs_mem : matToVec (scaledAttnScore θ (embedZ1 θ Xp u)) ∈
      shiftedSimplex (tightAlpha3 θ Xp uStar u) (tightBeta3 θ Xp uStar u) :=
    hfeas.containments.2.2
  have hnorm_ab : ‖a - b‖ ≤ 2 * L_R * K₃ * ‖u - uStar‖ ^ 2 := by
    rw [hab_diff]
    have h1 := hR (embedZ1 θ Xp u)
      (vecToMat (simplexVertex (tightAlpha3 θ Xp uStar u) (tightBeta3 θ Xp uStar u) v))
      (scaledAttnScore θ (embedZ1 θ Xp u))
    rw [matToVec_vecToMat] at h1
    have h2 := norm_sub_le_of_mem_shiftedSimplex hv_mem hs_mem
    calc
      ‖readoutY θ (embedZ1 θ Xp u)
          (vecToMat (simplexVertex (tightAlpha3 θ Xp uStar u) (tightBeta3 θ Xp uStar u) v)) -
          readoutY θ (embedZ1 θ Xp u) (scaledAttnScore θ (embedZ1 θ Xp u))‖
        ≤ L_R * ‖simplexVertex (tightAlpha3 θ Xp uStar u) (tightBeta3 θ Xp uStar u) v -
            matToVec (scaledAttnScore θ (embedZ1 θ Xp u))‖ := h1
      _ ≤ L_R * (2 * simplexScale (tightAlpha3 θ Xp uStar u) (tightBeta3 θ Xp uStar u)) :=
          mul_le_mul_of_nonneg_left h2 hLR.le
      _ ≤ L_R * (2 * (K₃ * ‖u - uStar‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hLR.le
      _ = 2 * L_R * K₃ * ‖u - uStar‖ ^ 2 := by ring
  have hsum_ab : ‖a‖ + ‖b‖ ≤ Mpos := by
    have hv_le := Finset.le_sup' (f := fun v : V ↦
      ‖readoutY θ (embedZ1 θ Xp u)
        (vecToMat (simplexVertex (tightAlpha3 θ Xp uStar u) (tightBeta3 θ Xp uStar u) v)) -
        yRef‖) (Finset.mem_univ v)
    linarith
  have hsq : ‖a‖ ^ 2 - ‖b‖ ^ 2 ≤ C * ‖u - uStar‖ ^ 2 := by
    have hdiff_n : ‖a‖ - ‖b‖ ≤ ‖a - b‖ := norm_sub_norm_le a b
    have hprod : (‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) ≤ C * ‖u - uStar‖ ^ 2 := by
      rcases le_or_gt 0 (‖a‖ - ‖b‖) with hnn | hneg
      · calc
          (‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) ≤ Mpos * (2 * L_R * K₃ * ‖u - uStar‖ ^ 2) :=
            mul_le_mul hsum_ab (hdiff_n.trans hnorm_ab) hnn (by positivity)
          _ = C * ‖u - uStar‖ ^ 2 := by dsimp only [C]; ring
      · have hle0 : (‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) ≤ 0 := by
          nlinarith [norm_nonneg a, norm_nonneg b]
        have hCnn : 0 ≤ C * ‖u - uStar‖ ^ 2 := by positivity
        linarith
    have hfact : ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) := by ring
    linarith
  linarith

/-- **First-order stationarity of Algorithm 1 cluster points (`root.tex` line 816)**: if `0 < lam`
and `uStar` is a cluster point of `traj.uSeq`, then
`fderiv ℝ (mpcCost θ Xp yRef uPrev lam) uStar = 0`. -/
theorem CcpTrajectory.fderiv_mpcCost_eq_zero_at_cluster {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (hlam : 0 < lam)
    {uStar : Vec p} {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (traj.uSeq ∘ φ) atTop (nhds uStar)) :
    fderiv ℝ (mpcCost θ Xp yRef uPrev lam) uStar = 0 := by
  set F : Vec p → ℝ := mpcCost θ Xp yRef uPrev lam
  obtain ⟨C, _, hC⟩ := exists_ccpSubCost_tightIterate_sub_mpcCost_le_sq θ Xp yRef uPrev lam uStar
  have hmin_star := traj.isMinOn_singletonIterate_at_cluster hlam hφ_mono hφ_lim
  have hloc : IsLocalMin (fun u : Vec p ↦ F u + C * ‖u - uStar‖ ^ 2) uStar := by
    rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
    refine ⟨Metric.ball uStar 1, Metric.ball_mem_nhds uStar zero_lt_one, fun u hu ↦ ?_⟩
    have h1 : ccpSubCost θ Xp yRef uPrev lam (singletonIterate θ Xp uStar) ≤
        ccpSubCost θ Xp yRef uPrev lam (tightIterate θ Xp uStar u) :=
      hmin_star (tightIterate_feasible θ Xp uStar u)
    rw [ccpSubCost_singletonIterate] at h1
    have h2 := hC u hu
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero]
    change F uStar ≤ F u + C * ‖u - uStar‖ ^ 2
    linarith
  have hd_F : HasFDerivAt F (fderiv ℝ F uStar) uStar :=
    (differentiable_mpcCost θ Xp yRef uPrev lam uStar).hasFDerivAt
  have hd_q : HasFDerivAt (fun u : Vec p ↦ C * ‖u - uStar‖ ^ 2) (0 : Vec p →L[ℝ] ℝ) uStar := by
    have heq : (fun u : Vec p ↦ C * ‖u - uStar‖ ^ 2) =
        fun u ↦ C * ⟪u - uStar, u - uStar⟫_ℝ := by
      ext u; rw [real_inner_self_eq_norm_sq]
    rw [heq]
    have hsub : HasFDerivAt (fun u : Vec p ↦ u - uStar) (ContinuousLinearMap.id ℝ (Vec p)) uStar :=
      (hasFDerivAt_id uStar).sub_const uStar
    have hinn := HasFDerivAt.inner ℝ hsub hsub
    have hz0 : fderivInnerCLM ℝ (uStar - uStar, uStar - uStar) ∘SL
        ((ContinuousLinearMap.id ℝ (Vec p)).prod (ContinuousLinearMap.id ℝ (Vec p))) = 0 := by
      ext v
      simp [sub_self]
    rw [hz0] at hinn
    simpa only [smul_zero] using hinn.const_mul C
  have hsum_eq : fderiv ℝ F uStar + 0 = 0 := hloc.hasFDerivAt_eq_zero (hd_F.add hd_q)
  rwa [add_zero] at hsum_eq

end QuadraticGapAndStationarity

section BenchmarkWitness

/-- Non-degenerate `w = 2, p = 2, d_k = 2` transformer encoder weights for the two-tank MPC
benchmark (`root.tex` Section 7). -/
def benchmarkWeights : TfeWeights 2 2 2 where
  em1 := ⟨1, 0⟩
  em2 := ⟨Matrix.of fun i _ ↦ if i = 0 then 1 else 0, 0⟩
  attn := ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩
  wL1 := fun _ ↦ 1
  bL1 := 0
  readout2 := ⟨Matrix.of fun _ _ ↦ 1, 0⟩

/-- Initial two-tank state/input history window `Xp ∈ ℝ^{2 × 2}` for `benchmarkWeights`. -/
def benchmarkXp : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Reference trajectory `Yʳ = [1, 1]ᵀ ∈ Vec 2` for the benchmark witness. -/
noncomputable def benchmarkYRef : Vec 2 :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- **Joint intended-domain witness (`w = 2, p = 2, d_k = 2`, `lam = 8`)**: exhibits an actual
Algorithm 1 CCP trajectory from `u₀ = 0` with monotone subproblem descent, vanishing cost and
iterate increments, and a cluster point `uStar` satisfying `fderiv ℝ (mpcCost ...) uStar = 0`. -/
theorem benchmark_ccp_convergence_inhabited :
    ∃ (traj : CcpTrajectory benchmarkWeights benchmarkXp benchmarkYRef 0 8)
      (uStar : Vec 2) (φ : ℕ → ℕ),
      traj.uSeq 0 = 0 ∧
      Antitone traj.subCost ∧
      Tendsto (fun k ↦ traj.subCost (k + 1) - traj.subCost k) atTop (nhds 0) ∧
      Tendsto (fun k ↦ traj.uSeq (k + 1) - traj.uSeq k) atTop (nhds 0) ∧
      StrictMono φ ∧
      Tendsto (traj.uSeq ∘ φ) atTop (nhds uStar) ∧
      fderiv ℝ (mpcCost benchmarkWeights benchmarkXp benchmarkYRef 0 8) uStar = 0 := by
  have hlam : (0 : ℝ) < 8 := by norm_num
  obtain ⟨traj, hu0⟩ := exists_ccpTrajectory benchmarkWeights benchmarkXp benchmarkYRef 0 hlam 0
  obtain ⟨uStar, φ, hφ_mono, hφ_lim⟩ := traj.exists_subseq_tendsto hlam
  exact ⟨traj, uStar, φ, hu0, traj.antitone_subCost, traj.tendsto_subCost_succ_sub hlam.le,
    traj.tendsto_uSeq_succ_sub hlam, hφ_mono, hφ_lim,
    traj.fderiv_mpcCost_eq_zero_at_cluster hlam hφ_mono hφ_lim⟩

end BenchmarkWitness

end Papers.arxiv_2605_14846
